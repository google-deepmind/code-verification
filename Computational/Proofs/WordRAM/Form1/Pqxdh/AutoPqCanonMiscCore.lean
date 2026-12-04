/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.Link -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHoles2 -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Form1.KindFuelSim2

/-!
# Shared Proof-Compression Core (`AutoPqCanonMiscCore`)

**Not trusted.** Untrusted proof module (`Computational/Proofs/`, `std3` axioms only).

Provides shared shard-internal infrastructure deduplicated across the `PqCanonAuth*`, `PqCanonKi*`,
and `CanonKi*` proof stacks:
1. Generic `AllGameQueries` monotonicity and 2-stage `GuardedQueriesWithin` reachability walkers
   (`wireRun1_reachN_queriesWithin`, `wireRunFuel_reachN_queriesWithin`,
   `wireEval1_reachN_queriesWithin`, `wireEval2_reachN_queriesWithin`);
2. Abstract O(1)-`whnf` `(k, rem)`-indexed 2-stage kernel coupling (`isGameKindB`, `MidRelKR`,
   `Stage1RelKR`, `runRAMStage1Loop_coupKR`, `runRAMHandleLoop_coupKR`, `eval12Kernel_coupKR`,
   `kernelSim2Q_withKindFuels2_coupKR`, `kernelSim2_withKindFuels2_coupKR`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscCore

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec GameWireCodec RAMMacros RAMProgram RAMSnapshot RAMTransducerMid
  TwoStageRAMTransducer TwoStageWireSpec WireCodec evalRAMPhase runRAMHandleLoop runRAMStage1Loop
  stepFuel)
open _root_.ReductionDsl (Comp GameCodec Iface Mid Ops Sig TwoStageCostedReduction Ty pqAtomicOps
  pqAtomicSig)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries GuardedQueriesWithin PhaseOKG
  WireQueriesWithin compQFit phaseOKG_coup run_simulateQ_ansGuard_inl)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (AnswersInOpt answersInOpt_liftImpl
  coup_opt_of_implA)
open Computational.Proofs.WordRAM.Compile.Compiled (coup_restrict_map)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ansGuard gsupp numRegs wireEval
  wireSpec)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI reSampR2)
open Computational.Proofs.WordRAM.Compile.Simulation (Coup liftImpl simulateQ_liftImpl)
open Computational.Proofs.WordRAM.Compile.StatefulChal (answersIn_implA implA)
open Computational.Proofs.WordRAM.Compile.TwoStage (PreRel mkTwoStage optionT_lift_inj'
  runRAMHandleLoop_inl' runRAMHandleLoop_inr_succ runRAMHandleLoop_inr_zero runRAMHandleLoop_pure'
  runRAMStage1Loop_inl runRAMStage1Loop_inr_succ runRAMStage1Loop_inr_zero runRAMStage1Loop_pure
  wireChDone wireEval1 wireEval2 wireRun1 wireRun1_inl wireRun1_inr_succ wireRun1_inr_zero
  wireRun1_pure wireRunFuel wireRunFuel_inl wireRunFuel_inr_succ wireRunFuel_inr_zero
  wireRunFuel_pure)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (KernelSim2Q
  wireEval_queriesWithin_zero)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (KernelSim2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHoles2 (arm2T)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (WireSec)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)

/-! ## 1. Generic `AllGameQueries` & 2-Stage `GuardedQueriesWithin` Walkers -/

theorem allGameQueries_mono' {κ : Type} {G : OracleSpec κ} {P₁ P₂ : G.Domain → Prop}
    (h : ∀ q, P₁ q → P₂ q) {α : Type} (oa : OracleComp (unifSpec + G) α) :
    AllGameQueries P₁ oa → AllGameQueries P₂ oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _; trivial
  | query_bind q mx ih =>
    simp only [AllGameQueries, construct_query_bind]
    rcases q with _ | t
    · exact fun h1 u => ih u (h1 u)
    · exact fun h1 => ⟨h t h1.1, fun u => ih u (h1.2 u)⟩

theorem wireRun1_reachN_queriesWithin {O : Ops pqAtomicSig} {ι : Type}
    {T : OracleSpec ι} {J : Iface pqAtomicSig T} {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn ch rIn2 out : Ty pqAtomicSig}
    (encQ : G.Domain → List Bool) (A : AnsPred J)
    (Q : ∀ g : J.Tag, (J.dom g).denote → Prop)
    (R : TwoStageCostedReduction O J G Cd rIn .unit .bool ch rIn2 out)
    (Reach1 : ℕ → R.σ.denote → Prop) (Reach2 : R.σ.denote → Prop)
    (ReachP : R.π.denote → R.σ.denote → Prop) (q₁ nQ : ℕ)
    (hPre : ∀ k s t, k < q₁ → Reach1 (k + 1) s → (encQ t).length ≤ nQ →
      compQFit A Q R.handlePre (.cons s (.cons (Cd.qenc t) .nil)) ∧
        (∀ v ∈ gsupp J A (wireEval R.handlePre (.cons s (.cons (Cd.qenc t) .nil))),
          Sum.elim (fun p => Reach1 k p.2) (fun p => ReachP p.2.1 p.2.2) v))
    (hCD : ∀ k s, k ≤ q₁ → Reach1 k s → Reach2 s)
    (dflt : Bool) (oa : OracleComp (unifSpec + G) Bool) :
    ∀ (k : ℕ) (s : R.σ.denote), k ≤ q₁ → Reach1 k s →
      AllGameQueries (fun t => (encQ t).length ≤ nQ) oa →
      GuardedQueriesWithin J A Q (fun _ => 0) 0 (wireRun1 R dflt oa k s) ∧
      (∀ m ∈ gsupp J A (wireRun1 R dflt oa k s),
        match m with
        | .done _ s' => Reach2 s'
        | .paused _ _ pv s' cont =>
            ReachP pv s' ∧
            ∀ ans, AllGameQueries (fun t₂ => (encQ t₂).length ≤ nQ) (cont ans)) := by
  induction oa using OracleComp.inductionOn with
  | pure _ =>
    intro k s hk hR _
    rw [wireRun1_pure]
    refine ⟨GuardedQueriesWithin.pure 0 _, fun m hm => ?_⟩
    cases mem_gsupp_pure hm
    exact hCD k s hk hR
  | query_bind q mx ih =>
    intro k s hk hR hFit
    simp only [AllGameQueries, construct_query_bind] at hFit
    rcases q with u | t
    · rw [wireRun1_inl]
      refine ⟨?_, ?_⟩
      · unfold GuardedQueriesWithin
        change WireQueriesWithin J Q (fun _ => 0)
          (simulateQ (ansGuard J A)
            (liftM ((unifSpec + wireSpec J).query (.inl u)) >>= fun x =>
              wireRun1 R dflt (mx x) k s)).run 0
        rw [run_simulateQ_ansGuard_inl]
        simp only [WireQueriesWithin, construct_query_bind]
        exact fun v => (ih v k s hk hR (hFit v)).1
      · intro m hm
        simp only [gsupp, Set.mem_ofPred_eq] at hm
        change some m ∈ support (simulateQ (ansGuard J A)
          (liftM ((unifSpec + wireSpec J).query (.inl u)) >>= fun x =>
            wireRun1 R dflt (mx x) k s)).run at hm
        rw [run_simulateQ_ansGuard_inl, mem_support_bind_iff] at hm
        obtain ⟨v, -, hmv⟩ := hm
        exact (ih v k s hk hR (hFit v)).2 m hmv
    · cases k with
      | zero =>
        rw [wireRun1_inr_zero]
        refine ⟨GuardedQueriesWithin.pure 0 _, fun m hm => ?_⟩
        cases mem_gsupp_pure hm
        exact hCD 0 s hk hR
      | succ k =>
        obtain ⟨htLen, hFitK⟩ := hFit
        obtain ⟨hq, hg⟩ := hPre k s t (Nat.lt_of_succ_le hk) hR htLen
        rw [wireRun1_inr_succ]
        have hq0 := wireEval_queriesWithin_zero A Q R.handlePre _ hq
        refine ⟨GuardedQueriesWithin.bind hq0 (n₂ := 0) fun o ho => ?_, fun m hm => ?_⟩
        · have hgo := hg o ho
          rcases o with ⟨v, s'⟩ | ⟨_, _, _⟩
          · exact (ih (Cd.rdec t v) k s' (Nat.le_of_succ_le hk) hgo (hFitK _)).1
          · exact GuardedQueriesWithin.pure 0 _
        · obtain ⟨o, ho, hmo⟩ := mem_gsupp_bind hm
          have hgo := hg o ho
          rcases o with ⟨v, s'⟩ | ⟨_, pv, s'⟩
          · exact (ih (Cd.rdec t v) k s' (Nat.le_of_succ_le hk) hgo (hFitK _)).2 m hmo
          · cases mem_gsupp_pure hmo
            exact ⟨hgo, hFitK⟩

theorem wireRunFuel_reachN_queriesWithin {O : Ops pqAtomicSig} {ι : Type}
    {T : OracleSpec ι} {J : Iface pqAtomicSig T} {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {σ : Ty pqAtomicSig}
    (encQ : G.Domain → List Bool) (A : AnsPred J)
    (Q : ∀ g : J.Tag, (J.dom g).denote → Prop)
    (h : Comp O J [σ, Cd.Q] (.prod Cd.R σ))
    (Reach2 : ℕ → σ.denote → Prop) (q₂ nQ : ℕ)
    (hPost : ∀ k s t, k < q₂ → Reach2 (k + 1) s → (encQ t).length ≤ nQ →
      compQFit A Q h (.cons s (.cons (Cd.qenc t) .nil)) ∧
        (∀ v ∈ gsupp J A (wireEval h (.cons s (.cons (Cd.qenc t) .nil))),
          Reach2 k v.2))
    (dflt : Bool) (oa : OracleComp (unifSpec + G) Bool) :
    ∀ (k : ℕ) (s : σ.denote), k ≤ q₂ → Reach2 k s →
      AllGameQueries (fun t => (encQ t).length ≤ nQ) oa →
      GuardedQueriesWithin J A Q (fun _ => 0) 0 (wireRunFuel h dflt oa k s) := by
  induction oa using OracleComp.inductionOn with
  | pure _ =>
    intro _ _ _ _ _
    rw [wireRunFuel_pure]
    exact GuardedQueriesWithin.pure 0 _
  | query_bind q mx ih =>
    intro k s hk hR hFit
    simp only [AllGameQueries, construct_query_bind] at hFit
    rcases q with u | t
    · rw [wireRunFuel_inl]
      unfold GuardedQueriesWithin
      change WireQueriesWithin J Q (fun _ => 0)
        (simulateQ (ansGuard J A)
          (liftM ((unifSpec + wireSpec J).query (.inl u)) >>= fun x =>
            wireRunFuel h dflt (mx x) k s)).run 0
      rw [run_simulateQ_ansGuard_inl]
      simp only [WireQueriesWithin, construct_query_bind]
      exact fun v => ih v k s hk hR (hFit v)
    · cases k with
      | zero =>
        rw [wireRunFuel_inr_zero]
        exact GuardedQueriesWithin.pure 0 _
      | succ k =>
        obtain ⟨htLen, hFitK⟩ := hFit
        obtain ⟨hq, hg⟩ := hPost k s t (Nat.lt_of_succ_le hk) hR htLen
        rw [wireRunFuel_inr_succ]
        have hq0 := wireEval_queriesWithin_zero A Q h _ hq
        refine GuardedQueriesWithin.bind (GuardedQueriesWithin.map _ hq0) (n₂ := 0) fun r hr => ?_
        simp only [gsupp, Set.mem_ofPred_eq, simulateQ_map, OptionT.run_map, support_map] at hr
        obtain ⟨o, ho, heq⟩ := hr
        rcases o with _ | v
        · simp at heq
        · simp only [Option.map_some, Option.some.injEq] at heq
          subst heq
          exact ih _ k v.2 (Nat.le_of_succ_le hk) (hg v ho) (hFitK _)

theorem wireEval1_reachN_queriesWithin {O : Ops pqAtomicSig} {ι : Type}
    {T : OracleSpec ι} {J : Iface pqAtomicSig T} {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn ch rIn2 out : Ty pqAtomicSig}
    (encQ : G.Domain → List Bool) (A : AnsPred J)
    (Q : ∀ g : J.Tag, (J.dom g).denote → Prop)
    (R : TwoStageCostedReduction O J G Cd rIn .unit .bool ch rIn2 out)
    (Reach1 : ℕ → R.σ.denote → Prop) (Reach2 : R.σ.denote → Prop)
    (ReachP : R.π.denote → R.σ.denote → Prop) (q₁ nQ : ℕ) (x₁ : rIn.denote)
    (hInit : compQFit A Q R.init (.cons x₁ .nil) ∧
      ∀ p ∈ gsupp J A (wireEval R.init (.cons x₁ .nil)), Reach1 q₁ p.2)
    (hPre : ∀ k s t, k < q₁ → Reach1 (k + 1) s → (encQ t).length ≤ nQ →
      compQFit A Q R.handlePre (.cons s (.cons (Cd.qenc t) .nil)) ∧
        (∀ v ∈ gsupp J A (wireEval R.handlePre (.cons s (.cons (Cd.qenc t) .nil))),
          Sum.elim (fun p => Reach1 k p.2) (fun p => ReachP p.2.1 p.2.2) v))
    (hCD : ∀ s bOut, compQFit A Q R.chDone (.cons s (.cons bOut .nil)))
    (rCD : ∀ k s, k ≤ q₁ → Reach1 k s → Reach2 s)
    (dflt : Bool) (oa : OracleComp (unifSpec + G) Bool)
    (hFit : AllGameQueries (fun t => (encQ t).length ≤ nQ) oa) :
    GuardedQueriesWithin J A Q (fun _ => 0) 0 (wireEval1 R (fun _ => oa) x₁ q₁ dflt) ∧
    (∀ cm ∈ gsupp J A (wireEval1 R (fun _ => oa) x₁ q₁ dflt),
      match cm.2 with
      | .done _ s' => Reach2 s'
      | .paused _ _ pv s' cont =>
          ReachP pv s' ∧
          ∀ ans, AllGameQueries (fun t₂ => (encQ t₂).length ≤ nQ) (cont ans)) := by
  have hqInit := wireEval_queriesWithin_zero A Q R.init _ hInit.1
  have hLoop : ∀ p ∈ gsupp J A (wireEval R.init (.cons x₁ .nil)),
      GuardedQueriesWithin J A Q (fun _ => 0) 0 (wireRun1 R dflt oa q₁ p.2) ∧
      (∀ m ∈ gsupp J A (wireRun1 R dflt oa q₁ p.2),
        match m with
        | .done _ s' => Reach2 s'
        | .paused _ _ pv s' cont =>
            ReachP pv s' ∧
            ∀ ans, AllGameQueries (fun t₂ => (encQ t₂).length ≤ nQ) (cont ans)) :=
    fun p hp => wireRun1_reachN_queriesWithin encQ A Q R Reach1 Reach2 ReachP q₁ nQ hPre rCD dflt oa
      q₁ p.2 le_rfl (hInit.2 p hp) hFit
  unfold wireEval1
  refine ⟨GuardedQueriesWithin.bind hqInit (n₂ := 0) fun p hp => ?_, fun cm hcm => ?_⟩
  · refine GuardedQueriesWithin.bind (hLoop p hp).1 (n₂ := 0) fun m _ => ?_
    rcases m with ⟨bOut, s'⟩ | ⟨_, _, _, _, _⟩
    · exact GuardedQueriesWithin.bind (wireEval_queriesWithin_zero A Q R.chDone _ (hCD s' bOut))
        (n₂ := 0) fun _ _ => GuardedQueriesWithin.pure 0 _
    · exact GuardedQueriesWithin.pure 0 _
  · obtain ⟨p, hp, hm1⟩ := mem_gsupp_bind hcm
    obtain ⟨m, hm, hcd⟩ := mem_gsupp_bind hm1
    have hMR := (hLoop p hp).2 m hm
    rcases m with ⟨bOut, s'⟩ | ⟨_, _, _, _, _⟩
    · obtain ⟨_, _, hfin⟩ := mem_gsupp_bind hcd
      cases mem_gsupp_pure hfin
      exact hMR
    · cases mem_gsupp_pure hcd
      exact hMR

theorem wireEval2_reachN_queriesWithin {O : Ops pqAtomicSig} {ι : Type}
    {T : OracleSpec ι} {J : Iface pqAtomicSig T} {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn ch rIn2 out : Ty pqAtomicSig}
    (encQ : G.Domain → List Bool) (A : AnsPred J)
    (Q : ∀ g : J.Tag, (J.dom g).denote → Prop)
    (R : TwoStageCostedReduction O J G Cd rIn .unit .bool ch rIn2 out)
    (Reach2 : ℕ → R.σ.denote → Prop) (ReachP : R.π.denote → R.σ.denote → Prop)
    (q₂ nQ : ℕ) (y : rIn2.denote) (dflt : Bool)
    (hRes : ∀ pv s, ReachP pv s →
      compQFit A Q R.resume (.cons s (.cons pv (.cons y .nil))) ∧
      ∀ v ∈ gsupp J A (wireEval R.resume (.cons s (.cons pv (.cons y .nil)))), Reach2 q₂ v.2)
    (hPost : ∀ k s t, k < q₂ → Reach2 (k + 1) s → (encQ t).length ≤ nQ →
      compQFit A Q R.handlePost (.cons s (.cons (Cd.qenc t) .nil)) ∧
        (∀ v ∈ gsupp J A (wireEval R.handlePost (.cons s (.cons (Cd.qenc t) .nil))),
          Reach2 k v.2))
    (hFin : ∀ s bOut, compQFit A Q R.finish (.cons s (.cons bOut (.cons y .nil))))
    (m : Mid G Bool R.π.denote R.σ.denote ch.denote)
    (hm : match m with
      | .done _ _ => True
      | .paused _ _ pv s cont =>
          ReachP pv s ∧
          ∀ ans, AllGameQueries (fun t₂ => (encQ t₂).length ≤ nQ) (cont ans)) :
    GuardedQueriesWithin J A Q (fun _ => 0) 0 (wireEval2 R m y q₂ dflt) := by
  have hqFin : ∀ s bOut,
      GuardedQueriesWithin J A Q (fun _ => 0) 0
        (wireEval R.finish (.cons s (.cons bOut (.cons y .nil)))) :=
    fun s bOut => wireEval_queriesWithin_zero A Q R.finish _ (hFin s bOut)
  rcases m with ⟨bOut, s⟩ | ⟨t, _, pv, s, cont⟩
  · simp only [wireEval2, pure_bind]
    exact hqFin s bOut
  · obtain ⟨hRP, hFitK⟩ := hm
    obtain ⟨hcRes, hrRes⟩ := hRes pv s hRP
    simp only [wireEval2]
    have hqRes := wireEval_queriesWithin_zero A Q R.resume _ hcRes
    refine GuardedQueriesWithin.bind (GuardedQueriesWithin.map _ hqRes) (n₂ := 0) fun r hr => ?_
    simp only [gsupp, Set.mem_ofPred_eq, simulateQ_map, OptionT.run_map, support_map] at hr
    obtain ⟨o, ho, heq⟩ := hr
    rcases o with _ | v
    · simp at heq
    · simp only [Option.map_some, Option.some.injEq] at heq
      subst heq
      have hqPost := wireRunFuel_reachN_queriesWithin encQ A Q R.handlePost Reach2 q₂ nQ hPost dflt
        (cont (Cd.rdec t v.1)) q₂ v.2 le_rfl (hrRes v ho) (hFitK _)
      exact GuardedQueriesWithin.bind hqPost (n₂ := 0) fun q _ => hqFin q.2 q.1

/-! ## 2. `(k, rem)`-Indexed 2-Stage Kernel Coupling (`eval12Kernel_coupKR`) -/

section AdvGameBoundedCoupling

variable {S_sig : Sig} {O : Ops S_sig} {ι' : Type} {T' : OracleSpec ι'} {J : Iface S_sig T'}
  {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S_sig G} {rIn ch rIn2 out : Ty S_sig}
  [BitCodec (Σ g : J.Tag, (J.dom g).denote)]
  [BitCodec (Σ q : (Σ g : J.Tag, (J.dom g).denote), (wireSpec J).Range q)]

/-- Predicate on `unifSpec + G` testing whether a right-query has `game.kind t = kk.val`. -/
@[expose] def isGameKindB (game : GameWireCodec G) (kk : Fin 2) : (unifSpec + G).Domain → Prop
  | .inl _ => False
  | .inr t => game.kind t = kk.val

instance (game : GameWireCodec G) (kk : Fin 2) : DecidablePred (isGameKindB game kk) := by
  intro q; cases q <;> unfold isGameKindB <;> infer_instance

theorem isQueryBoundP_step_rem {α : Type} (game : GameWireCodec G)
    (hkind_lt : ∀ t : G.Domain, game.kind t < 2)
    (t : G.Domain) (mx : G.Range t → OracleComp (unifSpec + G) α) (rem : Fin 2 → ℕ)
    (hrem : ∀ kk : Fin 2, IsQueryBoundP (liftM ((unifSpec + G).query (.inr t)) >>= mx)
      (isGameKindB game kk) (rem kk)) :
    0 < rem ⟨game.kind t, hkind_lt t⟩ ∧ ∀ ans (kk' : Fin 2),
      IsQueryBoundP (mx ans) (isGameKindB game kk')
        (Function.update rem ⟨game.kind t, hkind_lt t⟩
          (rem ⟨game.kind t, hkind_lt t⟩ - 1) kk') := by
  set kk : Fin 2 := ⟨game.kind t, hkind_lt t⟩
  have hkk := hrem kk
  rw [isQueryBoundP_query_bind_iff] at hkk
  have hP : isGameKindB game kk (.inr t) := rfl
  refine ⟨hkk.1.resolve_left (by simp [hP]), fun ans kk' => ?_⟩
  have hkk' := hrem kk'
  rw [isQueryBoundP_query_bind_iff] at hkk'
  by_cases he : kk' = kk
  · subst he
    rw [Function.update_self]
    simpa [hP] using hkk'.2 ans
  · have hP' : ¬ isGameKindB game kk' (.inr t) := by
      intro h; apply he; ext; exact h.symm
    rw [Function.update_of_ne he]
    simpa [hP'] using hkk'.2 ans

/-- Mid-state coupling relation between `RAMTransducerMid` and `Mid` carrying remaining per-kind
counts `rem : Fin 2 → ℕ` and query-boundedness of the paused adversary continuation. -/
@[expose] def MidRelKR (R : TwoStageCostedReduction O J G Cd rIn .unit .bool ch rIn2 out)
    (game : GameWireCodec G) (n : ℕ)
    (InvD : Bool → RAMSnapshot numRegs → R.σ.denote → Prop)
    (InvP : (Fin 2 → ℕ) → G.Domain → RAMSnapshot numRegs → R.π.denote → R.σ.denote → Prop) :
    RAMTransducerMid G Bool numRegs → Mid G Bool R.π.denote R.σ.denote ch.denote → Prop
  | .done b snap, .done b' s => b = b' ∧ InvD b snap s
  | .paused t snap k, .paused t' _ pv s k' =>
      t = t' ∧ HEq k k' ∧ (game.encQ t).length ≤ n ∧
      ∃ rem : Fin 2 → ℕ,
        InvP rem t snap pv s ∧
        (∀ ans, AllGameQueries (fun t₂ => (game.encQ t₂).length ≤ n) (k ans)) ∧
        (∀ ans (kk : Fin 2), IsQueryBoundP (k ans) (isGameKindB game kk) (rem kk))
  | _, _ => False

/-- Stage-1 `(c, mid)` coupling relation extending `MidRelKR` with challenge equality `c₁ = c₂`. -/
@[expose] def Stage1RelKR (R : TwoStageCostedReduction O J G Cd rIn .unit .bool ch rIn2 out)
    (game : GameWireCodec G) (n : ℕ)
    (InvD : Bool → RAMSnapshot numRegs → R.σ.denote → Prop)
    (InvP : (Fin 2 → ℕ) → G.Domain → RAMSnapshot numRegs → R.π.denote → R.σ.denote → Prop)
    (p : ch.denote × RAMTransducerMid G Bool numRegs)
    (q : ch.denote × Mid G Bool R.π.denote R.σ.denote ch.denote) : Prop :=
  p.1 = q.1 ∧ MidRelKR R game n InvD InvP p.2 q.2

/-- **`(k, rem)`-indexed Stage-1 loop coupling.** -/
theorem runRAMStage1Loop_coupKR (w : ℕ) (M : RAMMacros) (game : GameWireCodec G)
    (hkind_lt : ∀ t : G.Domain, game.kind t < 2) (n : ℕ)
    {ιD : Type} {D : OracleSpec ιD}
    (gd : QueryImpl (unifSpec + wireSpec J) (OptionT (OracleComp D)))
    (R : TwoStageCostedReduction O J G Cd rIn .unit .bool ch rIn2 out)
    (hPre cdP : RAMProgram numRegs) (tPre : G.Domain → ℕ) (tCD : ℕ)
    (cCh : WireCodec ch.denote) (cA : WireCodec Bool)
    (Inv₁ : ℕ → (Fin 2 → ℕ) → RAMSnapshot numRegs → R.σ.denote → Prop)
    (InvD : Bool → RAMSnapshot numRegs → R.σ.denote → Prop)
    (InvP : (Fin 2 → ℕ) → G.Domain → RAMSnapshot numRegs → R.π.denote → R.σ.denote → Prop)
    (hpre : ∀ k rem snap s (t : G.Domain) (kk : Fin 2),
      game.kind t = kk.val → 0 < rem kk → (game.encQ t).length ≤ n → Inv₁ (k + 1) rem snap s →
      Coup (PreRel R t game cCh (Inv₁ k (Function.update rem kk (rem kk - 1)))
          (InvP (Function.update rem kk (rem kk - 1)) t))
        (simulateQ gd (evalRAMPhase (spec := wireSpec J) w M hPre (tPre t) snap (game.encQ t)))
        (simulateQ gd (wireEval R.handlePre (.cons s (.cons (Cd.qenc t) .nil)))))
    (hcd : ∀ k rem snap s (b : Bool),
      Inv₁ k rem snap s →
      Coup (fun (p : List Bool × RAMSnapshot numRegs) (c : ch.denote) =>
          cCh.decodeOut p.1 = c ∧ InvD b p.2 s)
        (simulateQ gd (evalRAMPhase (spec := wireSpec J) w M cdP tCD snap (cA.encode b)))
        (simulateQ gd (wireEval R.chDone (.cons s (.cons b .nil)))))
    (oa : OracleComp (unifSpec + G) Bool)
    (hFit : AllGameQueries (fun t => (game.encQ t).length ≤ n) oa) :
    ∀ (k : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs) (s : R.σ.denote),
      (∀ kk : Fin 2, IsQueryBoundP oa (isGameKindB game kk) (rem kk)) →
      Inv₁ k rem snap s →
      Coup (Stage1RelKR R game n InvD InvP)
        (simulateQ gd (runRAMStage1Loop (W_chal₁ := wireSpec J) w M hPre tPre cdP tCD game cCh cA
          oa k snap))
        (simulateQ gd (wireRun1 R cA.defaultVal oa k s) >>= fun m =>
          simulateQ gd (wireChDone R m)) := by
  induction oa using OracleComp.inductionOn with
  | pure b =>
    intro k rem snap s _ hInv
    rw [runRAMStage1Loop_pure, wireRun1_pure]
    simp only [simulateQ_bind, simulateQ_pure, pure_bind, wireChDone]
    exact (hcd k rem snap s b hInv).bind fun p c h => Coup.pure ⟨h.1, rfl, h.2⟩
  | query_bind q mx ih =>
    simp only [AllGameQueries, construct_query_bind] at hFit
    intro k rem snap s hrem hInv
    rcases q with u | t
    · rw [runRAMStage1Loop_inl, wireRun1_inl]
      simp only [simulateQ_bind, bind_assoc]
      have hrem' : ∀ a (kk : Fin 2), IsQueryBoundP (mx a) (isGameKindB game kk) (rem kk) := by
        intro a kk
        have hk := hrem kk
        rw [isQueryBoundP_query_bind_iff] at hk
        simpa [isGameKindB] using hk.2 a
      exact (Coup.refl _).bind fun a b hab => by
        subst hab
        exact ih a (hFit a) k rem snap s (hrem' a) hInv
    · cases k with
      | zero =>
        rw [runRAMStage1Loop_inr_zero, wireRun1_inr_zero]
        simp only [simulateQ_bind, simulateQ_pure, pure_bind, wireChDone]
        exact (hcd 0 rem snap s _ hInv).bind fun p c h => Coup.pure ⟨h.1, rfl, h.2⟩
      | succ k =>
        rw [runRAMStage1Loop_inr_succ, wireRun1_inr_succ]
        simp only [simulateQ_bind, bind_assoc]
        obtain ⟨hpos, hrem_next⟩ := isQueryBoundP_step_rem game hkind_lt t mx rem hrem
        let kk : Fin 2 := ⟨game.kind t, hkind_lt t⟩
        refine (hpre k rem snap s t kk rfl hpos hFit.1 hInv).bind fun p o hpo => ?_
        rcases o with ⟨v, s'⟩ | ⟨c, pv, s'⟩
        · obtain ⟨resp, hp, hdec, hI⟩ := hpo
          rw [hp]
          dsimp only
          rw [hdec]
          exact ih _ (hFit.2 _) k (Function.update rem kk (rem kk - 1)) p.2 s'
            (hrem_next _) hI
        · obtain ⟨chBits, hp, hc, hI⟩ := hpo
          rw [hp]
          dsimp only
          simp only [simulateQ_pure, pure_bind, wireChDone]
          exact Coup.pure ⟨hc, rfl, HEq.rfl, hFit.1,
            Function.update rem kk (rem kk - 1), hI, hFit.2, hrem_next⟩

/-- **`(k, rem)`-indexed Stage-2 handle loop coupling.** -/
theorem runRAMHandleLoop_coupKR (w : ℕ) (M : RAMMacros) (game : GameWireCodec G)
    (hkind_lt : ∀ t : G.Domain, game.kind t < 2) (n : ℕ)
    {ιD : Type} {D : OracleSpec ιD}
    (gd : QueryImpl (unifSpec + wireSpec J) (OptionT (OracleComp D)))
    {σ : Ty S_sig} (h : Comp O J [σ, Cd.Q] (.prod Cd.R σ))
    (hP : RAMProgram numRegs) (tStep : G.Domain → ℕ) (cA : WireCodec Bool)
    (Inv₂ : ℕ → (Fin 2 → ℕ) → RAMSnapshot numRegs → σ.denote → Prop)
    (hstep : ∀ k rem snap s (t : G.Domain) (kk : Fin 2),
      game.kind t = kk.val → 0 < rem kk → (game.encQ t).length ≤ n → Inv₂ (k + 1) rem snap s →
      Coup (fun (p : List Bool × RAMSnapshot numRegs) (q : G.Range t × σ.denote) =>
          game.decR t p.1 = q.1 ∧ Inv₂ k (Function.update rem kk (rem kk - 1)) p.2 q.2)
        (simulateQ gd (evalRAMPhase (spec := wireSpec J) w M hP (tStep t) snap (game.encQ t)))
        (simulateQ gd ((fun p => (Cd.rdec t p.1, p.2)) <$>
          wireEval h (.cons s (.cons (Cd.qenc t) .nil)))))
    (oa : OracleComp (unifSpec + G) Bool)
    (hFit : AllGameQueries (fun t => (game.encQ t).length ≤ n) oa) :
    ∀ (k : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs) (s : σ.denote),
      (∀ kk : Fin 2, IsQueryBoundP oa (isGameKindB game kk) (rem kk)) →
      Inv₂ k rem snap s →
      Coup (fun (p : Bool × RAMSnapshot numRegs) (q : Bool × σ.denote) =>
          p.1 = q.1 ∧ ∃ k' rem', Inv₂ k' rem' p.2 q.2)
        (simulateQ gd (runRAMHandleLoop (W_chal := wireSpec J) w M hP tStep game cA oa k snap))
        (simulateQ gd (wireRunFuel h cA.defaultVal oa k s)) := by
  induction oa using OracleComp.inductionOn with
  | pure b =>
    intro k rem snap s _ hInv
    rw [runRAMHandleLoop_pure', wireRunFuel_pure]
    simp only [simulateQ_pure]
    exact Coup.pure ⟨rfl, k, rem, hInv⟩
  | query_bind q mx ih =>
    simp only [AllGameQueries, construct_query_bind] at hFit
    intro k rem snap s hrem hInv
    rcases q with u | t
    · rw [runRAMHandleLoop_inl', wireRunFuel_inl]
      simp only [simulateQ_bind]
      have hrem' : ∀ a (kk : Fin 2), IsQueryBoundP (mx a) (isGameKindB game kk) (rem kk) := by
        intro a kk
        have hk := hrem kk
        rw [isQueryBoundP_query_bind_iff] at hk
        simpa [isGameKindB] using hk.2 a
      exact (Coup.refl _).bind fun a b hab => by
        subst hab
        exact ih a (hFit a) k rem snap s (hrem' a) hInv
    · cases k with
      | zero =>
        rw [runRAMHandleLoop_inr_zero, wireRunFuel_inr_zero]
        simp only [simulateQ_pure]
        exact Coup.pure ⟨rfl, 0, rem, hInv⟩
      | succ k =>
        rw [runRAMHandleLoop_inr_succ, wireRunFuel_inr_succ]
        simp only [simulateQ_bind]
        obtain ⟨hpos, hrem_next⟩ := isQueryBoundP_step_rem game hkind_lt t mx rem hrem
        let kk : Fin 2 := ⟨game.kind t, hkind_lt t⟩
        refine (hstep k rem snap s t kk rfl hpos hFit.1 hInv).bind fun p q hpq => ?_
        rw [hpq.1]
        exact ih q.1 (hFit.2 q.1) k (Function.update rem kk (rem kk - 1)) p.2 q.2
          (hrem_next q.1) hpq.2

/-- **Abstract O(1)-`whnf` `(k, rem)`-indexed 2-stage kernel coupling** exposing the concrete
`MidRelKR` relation so `KernelSim2Q` callers can read off `ReachD` / `ReachP` directly. -/
theorem eval12Kernel_coupKR {w q n : ℕ} {M : RAMMacros}
    {enc : (b : S_sig.Base) → S_sig.den b → List Bool} {A : AnsPred J}
    {YOK : rIn2.denote → Prop} (counts : Fin 2 → ℕ)
    (initP handlePreP chDoneP resumeP handlePostP finishP : RAMProgram numRegs)
    (tInit tPre tCD tRes tPost tFin : ℕ) (ksPre ksPost : List ℕ)
    (R : TwoStageCostedReduction O J G Cd rIn .unit .bool ch rIn2 out)
    (ws : TwoStageWireSpec G (wireSpec J) (wireSpec J) T' rIn.denote ch.denote rIn2.denote Unit
      Bool out.denote)
    (hkind_lt : ∀ t : G.Domain, ws.game.kind t < 2)
    (Inv₁ : ℕ → (Fin 2 → ℕ) → RAMSnapshot numRegs → R.σ.denote → Prop)
    (Reach₁ : ℕ → (Fin 2 → ℕ) → R.σ.denote → Prop)
    (InvD : Bool → RAMSnapshot numRegs → R.σ.denote → Prop)
    (ReachD : Bool → R.σ.denote → Prop)
    (InvP : (Fin 2 → ℕ) → G.Domain → RAMSnapshot numRegs → R.π.denote → R.σ.denote → Prop)
    (ReachP : (Fin 2 → ℕ) → G.Domain → R.π.denote → R.σ.denote → Prop)
    (Inv₂ : rIn2.denote → ℕ → (Fin 2 → ℕ) → RAMSnapshot numRegs → R.σ.denote → Prop)
    (Reach₂ : rIn2.denote → ℕ → (Fin 2 → ℕ) → R.σ.denote → Prop)
    (x₁ : rIn.denote)
    (hInit : PhaseOKG w M enc A initP tInit (RAMSnapshot.empty numRegs) (ws.cIn₁.encode x₁)
      R.init (.cons x₁ .nil) id
      (fun (p : List Bool × RAMSnapshot numRegs) (r : Unit × R.σ.denote) =>
        ws.cAIn.decodeOut p.1 = r.1 ∧ Inv₁ q counts p.2 r.2))
    (rInit : ∀ v ∈ gsupp J A (wireEval R.init (.cons x₁ .nil)), Reach₁ q counts v.2)
    (hPre : ∀ k rem snap s (t : G.Domain) (kk : Fin 2),
      ws.game.kind t = kk.val → 0 < rem kk → (ws.game.encQ t).length ≤ n →
      Inv₁ (k + 1) rem snap s → Reach₁ (k + 1) rem s →
      PhaseOKG w M enc A handlePreP (stepFuel w tPre ksPre ws.game t) snap (ws.game.encQ t)
        R.handlePre (.cons s (.cons (Cd.qenc t) .nil)) id
        (PreRel R t ws.game ws.cCh (Inv₁ k (Function.update rem kk (rem kk - 1)))
          (InvP (Function.update rem kk (rem kk - 1)) t)))
    (rPre : ∀ k rem s (t : G.Domain) (kk : Fin 2),
      ws.game.kind t = kk.val → 0 < rem kk → (ws.game.encQ t).length ≤ n →
      Reach₁ (k + 1) rem s →
      ∀ v ∈ gsupp J A (wireEval R.handlePre (.cons s (.cons (Cd.qenc t) .nil))),
        Sum.elim (fun u => Reach₁ k (Function.update rem kk (rem kk - 1)) u.2)
          (fun u => ReachP (Function.update rem kk (rem kk - 1)) t u.2.1 u.2.2) v)
    (hCD : ∀ k rem snap s (b : Bool), Inv₁ k rem snap s → Reach₁ k rem s →
      PhaseOKG w M enc A chDoneP tCD snap (ws.cAOut.encode b)
        R.chDone (.cons s (.cons b .nil)) id
        (fun (p : List Bool × RAMSnapshot numRegs) (c : ch.denote) =>
          ws.cCh.decodeOut p.1 = c ∧ InvD b p.2 s))
    (rCD : ∀ k rem s (b : Bool), Reach₁ k rem s →
      ∀ v ∈ gsupp J A (wireEval R.chDone (.cons s (.cons b .nil))), ReachD b s)
    (hDone : ∀ b snap s, InvD b snap s → ReachD b s → ∀ y, YOK y →
      PhaseOKG w M enc A finishP tFin snap (ws.cAOut.encode b ++ ws.cIn₂.encode y)
        R.finish (.cons s (.cons b (.cons y .nil))) id
        (fun (p : List Bool × RAMSnapshot numRegs) (o : out.denote) => ws.cOut.decodeOut p.1 = o))
    (hRes : ∀ rem t snap pv s, InvP rem t snap pv s → ReachP rem t pv s → ∀ y, YOK y →
      PhaseOKG w M enc A resumeP tRes snap (ws.cIn₂.encode y)
        R.resume (.cons s (.cons pv (.cons y .nil)))
        (fun p => (Cd.rdec t p.1, p.2))
        (fun (p : List Bool × RAMSnapshot numRegs) (r : G.Range t × R.σ.denote) =>
          ws.game.decR t p.1 = r.1 ∧ Inv₂ y q rem p.2 r.2))
    (rRes : ∀ rem t pv s, ReachP rem t pv s → ∀ y, YOK y →
      ∀ v ∈ gsupp J A (wireEval R.resume (.cons s (.cons pv (.cons y .nil)))),
        Reach₂ y q rem v.2)
    (hPost : ∀ y k rem snap s (t : G.Domain) (kk : Fin 2),
      ws.game.kind t = kk.val → 0 < rem kk → (ws.game.encQ t).length ≤ n →
      Inv₂ y (k + 1) rem snap s → Reach₂ y (k + 1) rem s →
      PhaseOKG w M enc A handlePostP (stepFuel w tPost ksPost ws.game t) snap (ws.game.encQ t)
        R.handlePost (.cons s (.cons (Cd.qenc t) .nil))
        (fun p => (Cd.rdec t p.1, p.2))
        (fun (p : List Bool × RAMSnapshot numRegs) (r : G.Range t × R.σ.denote) =>
          ws.game.decR t p.1 = r.1 ∧ Inv₂ y k (Function.update rem kk (rem kk - 1)) p.2 r.2))
    (rPost : ∀ y k rem s (t : G.Domain) (kk : Fin 2),
      ws.game.kind t = kk.val → 0 < rem kk → (ws.game.encQ t).length ≤ n →
      Reach₂ y (k + 1) rem s →
      ∀ v ∈ gsupp J A (wireEval R.handlePost (.cons s (.cons (Cd.qenc t) .nil))),
        Reach₂ y k (Function.update rem kk (rem kk - 1)) v.2)
    (hPostFin : ∀ y k rem snap s, Inv₂ y k rem snap s → Reach₂ y k rem s → ∀ b : Bool,
      PhaseOKG w M enc A finishP tFin snap (ws.cAOut.encode b ++ ws.cIn₂.encode y)
        R.finish (.cons s (.cons b (.cons y .nil))) id
        (fun (p : List Bool × RAMSnapshot numRegs) (o : out.denote) => ws.cOut.decodeOut p.1 = o))
    (oa : OracleComp (unifSpec + G) Bool)
    (hFit : AllGameQueries (fun t => (ws.game.encQ t).length ≤ n) oa)
    (hrem0 : ∀ kk : Fin 2, IsQueryBoundP oa (isGameKindB ws.game kk) (counts kk)) :
    let T := withKindFuels2
      (mkTwoStage initP handlePreP chDoneP resumeP handlePostP finishP
        tInit tPre tCD tRes tPost tFin) ksPre ksPost
    let RelMid := MidRelKR R ws.game n
      (fun c snap s => InvD c snap s ∧ ReachD c s)
      (fun rem t snap pv s => InvP rem t snap pv s ∧ ReachP rem t pv s)
    Coup (fun p r => p.1 = r.1 ∧ RelMid p.2 r.2)
      (simulateQ (liftImpl (implA J A)) (T.eval1Kernel w M ws (fun _ => oa) x₁ q))
      (simulateQ (liftImpl (implA J A)) (wireEval1 R (fun _ => oa) x₁ q ws.cAOut.defaultVal)) ∧
    (∀ mid m, RelMid mid m → ∀ y, YOK y →
      simulateQ (implA J A) (T.eval2Kernel w M ws mid y q) =
        simulateQ (implA J A) (wireEval2 R m y q ws.cAOut.defaultVal)) := by
  let T := withKindFuels2
    (mkTwoStage initP handlePreP chDoneP resumeP handlePostP finishP
      tInit tPre tCD tRes tPost tFin) ksPre ksPost
  let Inv₁' := fun k rem snap s => Inv₁ k rem snap s ∧ Reach₁ k rem s
  let InvD' := fun c snap s => InvD c snap s ∧ ReachD c s
  let InvP' := fun rem t snap pv s => InvP rem t snap pv s ∧ ReachP rem t pv s
  let Inv₂' := fun y k rem snap s => Inv₂ y k rem snap s ∧ Reach₂ y k rem s
  let gd := liftImpl (implA J A)
  have hA_opt : AnswersInOpt gd A := answersInOpt_liftImpl _ A (answersIn_implA A)
  refine ⟨?_, ?_⟩
  · have hcInit : Coup
        (fun (p : List Bool × RAMSnapshot numRegs) (r : Unit × R.σ.denote) =>
          ws.cAIn.decodeOut p.1 = r.1 ∧ Inv₁' q counts p.2 r.2)
        (simulateQ gd (evalRAMPhase (spec := wireSpec J) w M initP tInit
          (RAMSnapshot.empty numRegs) (ws.cIn₁.encode x₁)))
        (simulateQ gd (wireEval R.init (.cons x₁ .nil))) := by
      have hC0 := phaseOKG_coup w M enc A _ _ _ _ _ _ _ _ hInit (implA J A) (answersIn_implA A)
      have hC1 := coup_restrict_map (implA J A) A (answersIn_implA A) _ _ _
        (fun r : Unit × R.σ.denote => Reach₁ q counts r.2) (fun v hv => rInit v hv) hC0
      have hm : (fun v : Unit × R.σ.denote => v) = id := rfl
      rw [hm, id_map] at hC1
      exact coup_opt_of_implA A gd hA_opt (hC1.mono fun _ _ hq => ⟨hq.1.1, hq.1.2, hq.2⟩)
    have hcPre : ∀ k rem snap s (t : G.Domain) (kk : Fin 2),
        ws.game.kind t = kk.val → 0 < rem kk → (ws.game.encQ t).length ≤ n →
        Inv₁' (k + 1) rem snap s →
        Coup (PreRel R t ws.game ws.cCh
            (Inv₁' k (Function.update rem kk (rem kk - 1)))
            (InvP' (Function.update rem kk (rem kk - 1)) t))
          (simulateQ gd (evalRAMPhase (spec := wireSpec J) w M handlePreP
            (stepFuel w tPre ksPre ws.game t) snap (ws.game.encQ t)))
          (simulateQ gd (wireEval R.handlePre (.cons s (.cons (Cd.qenc t) .nil)))) := by
      intro k rem snap s t kk hk hr hqn hInv
      obtain ⟨hI, hR⟩ := hInv
      have hC0 := phaseOKG_coup w M enc A _ _ _ _ _ _ _ _
        (hPre k rem snap s t kk hk hr hqn hI hR) (implA J A) (answersIn_implA A)
      have hC1 := coup_restrict_map (implA J A) A (answersIn_implA A) _ _ _
        (Sum.elim
          (fun u : Cd.R.denote × R.σ.denote => Reach₁ k (Function.update rem kk (rem kk - 1)) u.2)
          (fun u : ch.denote × R.π.denote × R.σ.denote =>
            ReachP (Function.update rem kk (rem kk - 1)) t u.2.1 u.2.2))
        (fun v hv => rPre k rem s t kk hk hr hqn hR v hv) hC0
      have hm : (fun v : (Cd.R.denote × R.σ.denote) ⊕ (ch.denote × R.π.denote × R.σ.denote) => v) =
        id := rfl
      rw [hm, id_map] at hC1
      refine coup_opt_of_implA A gd hA_opt (hC1.mono fun _ o ho => ?_)
      rcases o with ⟨v, s'⟩ | ⟨c, pv, s'⟩
      · obtain ⟨⟨resp, hp, hdec, hI'⟩, hR'⟩ := ho; exact ⟨resp, hp, hdec, hI', hR'⟩
      · obtain ⟨⟨chBits, hp, hc, hI'⟩, hR'⟩ := ho; exact ⟨chBits, hp, hc, hI', hR'⟩
    have hcCD : ∀ k rem snap s (bb : Bool),
        Inv₁' k rem snap s →
        Coup (fun (p : List Bool × RAMSnapshot numRegs) (c : ch.denote) =>
            ws.cCh.decodeOut p.1 = c ∧ InvD' bb p.2 s)
          (simulateQ gd (evalRAMPhase (spec := wireSpec J) w M chDoneP tCD snap
            (ws.cAOut.encode bb)))
          (simulateQ gd (wireEval R.chDone (.cons s (.cons bb .nil)))) := by
      intro k rem snap s bb hInv
      obtain ⟨hI, hR⟩ := hInv
      have hC0 := phaseOKG_coup w M enc A _ _ _ _ _ _ _ _ (hCD k rem snap s bb hI hR)
        (implA J A) (answersIn_implA A)
      have hC1 := coup_restrict_map (implA J A) A (answersIn_implA A) _ _ _
        (fun _ : ch.denote => ReachD bb s) (fun v hv => rCD k rem s bb hR v hv) hC0
      rw [id_map] at hC1
      exact coup_opt_of_implA A gd hA_opt (hC1.mono fun _ _ hq => ⟨hq.1.1, hq.1.2, hq.2⟩)
    simp only [TwoStageRAMTransducer.eval1Kernel, wireEval1, withKindFuels2, mkTwoStage,
      simulateQ_bind]
    refine hcInit.bind fun p r hpq => ?_
    exact runRAMStage1Loop_coupKR w M ws.game hkind_lt n gd R handlePreP chDoneP
      (stepFuel w tPre ksPre ws.game) tCD ws.cCh ws.cAOut
      Inv₁' InvD' InvP' hcPre hcCD oa hFit q counts p.2 r.2 hrem0 hpq.2
  · intro mid m hm y hy
    have hc2 : Coup (· = ·)
        (simulateQ gd (T.eval2Kernel w M ws mid y q))
        (simulateQ gd (wireEval2 R m y q ws.cAOut.defaultVal)) := by
      rcases mid with ⟨bb, snap⟩ | ⟨t, snap, k⟩ <;> rcases m with ⟨bb', s⟩ | ⟨t', c, pv, s, k'⟩
      · simp only [MidRelKR] at hm
        obtain ⟨rfl, hI, hR⟩ := hm
        have hC0 := phaseOKG_coup w M enc A _ _ _ _ _ _ _ _ (hDone bb snap s hI hR y hy)
          (implA J A) (answersIn_implA A)
        rw [id_map] at hC0
        have hcFin := coup_opt_of_implA A gd hA_opt hC0
        simp only [TwoStageRAMTransducer.eval2Kernel, wireEval2, T, withKindFuels2, mkTwoStage,
          simulateQ_bind, simulateQ_pure, pure_bind]
        have := hcFin.bind fun _ _ ho => Coup.pure (R := (· = ·)) ho
        rwa [bind_pure] at this
      · cases hm
      · cases hm
      · simp only [MidRelKR] at hm
        obtain ⟨rfl, hk, _, rem, ⟨hI, hR⟩, hkFit, hkRem⟩ := hm
        obtain rfl := eq_of_heq hk
        have hCR0 := phaseOKG_coup w M enc A _ _ _ _ _ _ _ _ (hRes rem t snap pv s hI hR y hy)
          (implA J A) (answersIn_implA A)
        have hCR1 := coup_restrict_map (implA J A) A (answersIn_implA A) _ _ _
          (fun r : G.Range t × R.σ.denote => Reach₂ y q rem r.2)
          (fun v hv => rRes rem t pv s hR y hy v hv) hCR0
        have hcRes : Coup
            (fun (p : List Bool × RAMSnapshot numRegs) (r : G.Range t × R.σ.denote) =>
              ws.game.decR t p.1 = r.1 ∧ Inv₂' y q rem p.2 r.2)
            (simulateQ gd (evalRAMPhase (spec := wireSpec J) w M resumeP tRes snap
              (ws.cIn₂.encode y)))
            (simulateQ gd ((fun p => (Cd.rdec t p.1, p.2)) <$>
              wireEval R.resume (.cons s (.cons pv (.cons y .nil))))) :=
          coup_opt_of_implA A gd hA_opt (hCR1.mono fun _ _ hq => ⟨hq.1.1, hq.1.2, hq.2⟩)
        have hcPost : ∀ k₀ rem₀ snap₀ s₀ (t₀ : G.Domain) (kk : Fin 2),
            ws.game.kind t₀ = kk.val → 0 < rem₀ kk → (ws.game.encQ t₀).length ≤ n →
            Inv₂' y (k₀ + 1) rem₀ snap₀ s₀ →
            Coup (fun (p : List Bool × RAMSnapshot numRegs) (r : G.Range t₀ × R.σ.denote) =>
                ws.game.decR t₀ p.1 = r.1 ∧
                  Inv₂' y k₀ (Function.update rem₀ kk (rem₀ kk - 1)) p.2 r.2)
              (simulateQ gd (evalRAMPhase (spec := wireSpec J) w M handlePostP
                (stepFuel w tPost ksPost ws.game t₀) snap₀ (ws.game.encQ t₀)))
              (simulateQ gd ((fun p => (Cd.rdec t₀ p.1, p.2)) <$>
                wireEval R.handlePost (.cons s₀ (.cons (Cd.qenc t₀) .nil)))) := by
          intro k₀ rem₀ snap₀ s₀ t₀ kk hk₀ hr₀ hqn₀ hInv₀
          obtain ⟨hI₀, hR₀⟩ := hInv₀
          have hCP0 := phaseOKG_coup w M enc A _ _ _ _ _ _ _ _
            (hPost y k₀ rem₀ snap₀ s₀ t₀ kk hk₀ hr₀ hqn₀ hI₀ hR₀) (implA J A) (answersIn_implA A)
          have hCP1 := coup_restrict_map (implA J A) A (answersIn_implA A) _ _ _
            (fun r : G.Range t₀ × R.σ.denote =>
              Reach₂ y k₀ (Function.update rem₀ kk (rem₀ kk - 1)) r.2)
            (fun v hv => rPost y k₀ rem₀ s₀ t₀ kk hk₀ hr₀ hqn₀ hR₀ v hv) hCP0
          exact coup_opt_of_implA A gd hA_opt
            (hCP1.mono fun _ _ hq => ⟨hq.1.1, hq.1.2, hq.2⟩)
        simp only [TwoStageRAMTransducer.eval2Kernel, wireEval2, T, withKindFuels2, mkTwoStage,
          simulateQ_bind]
        refine hcRes.bind fun p r hpq => ?_
        rw [hpq.1]
        refine (runRAMHandleLoop_coupKR w M ws.game hkind_lt n gd R.handlePost handlePostP
          (stepFuel w tPost ksPost ws.game) ws.cAOut (Inv₂' y) hcPost (k r.1) (hkFit r.1)
          q rem p.2 r.2 (hkRem r.1) hpq.2).bind fun p' r' hpq' => ?_
        rw [hpq'.1]
        simp only [simulateQ_pure]
        obtain ⟨k', rem', hI', hR'⟩ := hpq'.2
        have hCF0 := phaseOKG_coup w M enc A _ _ _ _ _ _ _ _
          (hPostFin y k' rem' p'.2 r'.2 hI' hR' r'.1) (implA J A) (answersIn_implA A)
        rw [id_map] at hCF0
        have hcFin := coup_opt_of_implA A gd hA_opt hCF0
        have := hcFin.bind fun _ _ ho => Coup.pure (R := (· = ·)) ho
        rwa [bind_pure] at this
    have hEq := hc2.eq
    rw [simulateQ_liftImpl, simulateQ_liftImpl] at hEq
    exact optionT_lift_inj' hEq

end AdvGameBoundedCoupling

/-- **Abstract O(1)-`whnf` `(k, rem)`-indexed `arm2T` → `KernelSim2Q` bridge.** -/
theorem kernelSim2Q_withKindFuels2_coupKR {ιG ιW ιT : Type} {G : OracleSpec.{0, 0} ιG}
    {W : OracleSpec.{0, 0} ιW} {T : OracleSpec.{0, 0} ιT}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {I : Iface pqAtomicSig T}
    (B_ws : WireSec W T I) (f : SampFn I) (Ans : AnsPred I)
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    {Cd : GameCodec pqAtomicSig G} {rIn ch rIn2 out : Ty pqAtomicSig}
    (Rd : TwoStageCostedReduction pqAtomicOps I G Cd rIn .unit .bool ch rIn2 out)
    (Rd' : TwoStageCostedReduction pqAtomicOps (reSampI I f) G Cd rIn .unit .bool ch rIn2 out)
    (hRd : Rd' = reSampR2 f Rd)
    (YOK : rIn2.denote → Prop)
    (wire : TwoStageWireSpec G W W T rIn.denote ch.denote rIn2.denote Unit Bool out.denote)
    {Bm w qFuel n : ℕ} (counts : Fin 2 → ℕ)
    {enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool}
    (E : ExtCode pqAtomicOps) (EC : ExtCodeC pqAtomicOps (reSampI I f))
    (rc : RedCode2) (ksPre ksPost : List ℕ)
    (hkind_lt : ∀ t : G.Domain, wire.game.kind t < 2)
    (Inv₁ : ℕ → (Fin 2 → ℕ) → RAMSnapshot numRegs → Rd'.σ.denote → Prop)
    (Reach₁ : ℕ → (Fin 2 → ℕ) → Rd'.σ.denote → Prop)
    (InvD : Bool → RAMSnapshot numRegs → Rd'.σ.denote → Prop)
    (ReachD : Bool → Rd'.σ.denote → Prop)
    (InvP : (Fin 2 → ℕ) → G.Domain → RAMSnapshot numRegs → Rd'.π.denote → Rd'.σ.denote → Prop)
    (ReachP : (Fin 2 → ℕ) → G.Domain → Rd'.π.denote → Rd'.σ.denote → Prop)
    (Inv₂ : rIn2.denote → ℕ → (Fin 2 → ℕ) → RAMSnapshot numRegs → Rd'.σ.denote → Prop)
    (Reach₂ : rIn2.denote → ℕ → (Fin 2 → ℕ) → Rd'.σ.denote → Prop)
    (oa : OracleComp (unifSpec + G) Bool) (x₁ : rIn.denote)
    (hInit : letI := (B_ws.reSamp f).domCodec; letI := (B_ws.reSamp f).pairCodec
      let TR := arm2T Bm w E EC Rd' rc ksPre ksPost
      PhaseOKG (I := reSampI I f) w RAMMacros.none enc Ans
        TR.initP TR.tInit (RAMSnapshot.empty numRegs) (wire.cIn₁.encode x₁)
        Rd'.init (.cons x₁ .nil) id
        (fun (p : List Bool × RAMSnapshot numRegs) (r : Unit × Rd'.σ.denote) =>
          wire.cAIn.decodeOut p.1 = r.1 ∧ Inv₁ qFuel counts p.2 r.2))
    (rInit : ∀ v ∈ gsupp (reSampI I f) Ans (wireEval Rd'.init (.cons x₁ .nil)),
      Reach₁ qFuel counts v.2)
    (hPre : letI := (B_ws.reSamp f).domCodec; letI := (B_ws.reSamp f).pairCodec
      let TR := arm2T Bm w E EC Rd' rc ksPre ksPost
      ∀ k rem snap s (t : G.Domain) (kk : Fin 2),
        wire.game.kind t = kk.val → 0 < rem kk → (wire.game.encQ t).length ≤ n →
        Inv₁ (k + 1) rem snap s → Reach₁ (k + 1) rem s →
        PhaseOKG (I := reSampI I f) w RAMMacros.none enc Ans
          TR.handlePreP (stepFuel w TR.tPre TR.tPreK wire.game t) snap (wire.game.encQ t)
          Rd'.handlePre (.cons s (.cons (Cd.qenc t) .nil)) id
          (PreRel Rd' t wire.game wire.cCh (Inv₁ k (Function.update rem kk (rem kk - 1)))
            (InvP (Function.update rem kk (rem kk - 1)) t)))
    (rPre : ∀ k rem s (t : G.Domain) (kk : Fin 2),
      wire.game.kind t = kk.val → 0 < rem kk → (wire.game.encQ t).length ≤ n →
      Reach₁ (k + 1) rem s →
      ∀ v ∈ gsupp (reSampI I f) Ans (wireEval Rd'.handlePre (.cons s (.cons (Cd.qenc t) .nil))),
        Sum.elim (fun u => Reach₁ k (Function.update rem kk (rem kk - 1)) u.2)
          (fun u => ReachP (Function.update rem kk (rem kk - 1)) t u.2.1 u.2.2) v)
    (hCD : letI := (B_ws.reSamp f).domCodec; letI := (B_ws.reSamp f).pairCodec
      let TR := arm2T Bm w E EC Rd' rc ksPre ksPost
      ∀ k rem snap s (b : Bool), Inv₁ k rem snap s → Reach₁ k rem s →
        PhaseOKG (I := reSampI I f) w RAMMacros.none enc Ans
          TR.chDoneP TR.tCD snap (wire.cAOut.encode b)
          Rd'.chDone (.cons s (.cons b .nil)) id
          (fun (p : List Bool × RAMSnapshot numRegs) (c : ch.denote) =>
            wire.cCh.decodeOut p.1 = c ∧ InvD b p.2 s))
    (rCD : ∀ k rem s (b : Bool), Reach₁ k rem s →
      ∀ v ∈ gsupp (reSampI I f) Ans (wireEval Rd'.chDone (.cons s (.cons b .nil))), ReachD b s)
    (hDone : letI := (B_ws.reSamp f).domCodec; letI := (B_ws.reSamp f).pairCodec
      let TR := arm2T Bm w E EC Rd' rc ksPre ksPost
      ∀ b snap s, InvD b snap s → ReachD b s → ∀ y, YOK y →
        PhaseOKG (I := reSampI I f) w RAMMacros.none enc Ans
          TR.finishP TR.tFin snap (wire.cAOut.encode b ++ wire.cIn₂.encode y)
          Rd'.finish (.cons s (.cons b (.cons y .nil))) id
          (fun (p : List Bool × RAMSnapshot numRegs) (o : out.denote) =>
            wire.cOut.decodeOut p.1 = o))
    (hRes : letI := (B_ws.reSamp f).domCodec; letI := (B_ws.reSamp f).pairCodec
      let TR := arm2T Bm w E EC Rd' rc ksPre ksPost
      ∀ rem t snap pv s, InvP rem t snap pv s → ReachP rem t pv s → ∀ y, YOK y →
        PhaseOKG (I := reSampI I f) w RAMMacros.none enc Ans
          TR.resumeP TR.tRes snap (wire.cIn₂.encode y)
          Rd'.resume (.cons s (.cons pv (.cons y .nil)))
          (fun p => (Cd.rdec t p.1, p.2))
          (fun (p : List Bool × RAMSnapshot numRegs) (r : G.Range t × Rd'.σ.denote) =>
            wire.game.decR t p.1 = r.1 ∧ Inv₂ y qFuel rem p.2 r.2))
    (rRes : ∀ rem t pv s, ReachP rem t pv s → ∀ y, YOK y →
      ∀ v ∈ gsupp (reSampI I f) Ans (wireEval Rd'.resume (.cons s (.cons pv (.cons y .nil)))),
        Reach₂ y qFuel rem v.2)
    (hPost : letI := (B_ws.reSamp f).domCodec; letI := (B_ws.reSamp f).pairCodec
      let TR := arm2T Bm w E EC Rd' rc ksPre ksPost
      ∀ y k rem snap s (t : G.Domain) (kk : Fin 2),
        wire.game.kind t = kk.val → 0 < rem kk → (wire.game.encQ t).length ≤ n →
        Inv₂ y (k + 1) rem snap s → Reach₂ y (k + 1) rem s →
        PhaseOKG (I := reSampI I f) w RAMMacros.none enc Ans
          TR.handlePostP (stepFuel w TR.tPost TR.tPostK wire.game t) snap
          (wire.game.encQ t) Rd'.handlePost (.cons s (.cons (Cd.qenc t) .nil))
          (fun p => (Cd.rdec t p.1, p.2))
          (fun (p : List Bool × RAMSnapshot numRegs) (r : G.Range t × Rd'.σ.denote) =>
            wire.game.decR t p.1 = r.1 ∧
              Inv₂ y k (Function.update rem kk (rem kk - 1)) p.2 r.2))
    (rPost : ∀ y k rem s (t : G.Domain) (kk : Fin 2),
      wire.game.kind t = kk.val → 0 < rem kk → (wire.game.encQ t).length ≤ n →
      Reach₂ y (k + 1) rem s →
      ∀ v ∈ gsupp (reSampI I f) Ans (wireEval Rd'.handlePost (.cons s (.cons (Cd.qenc t) .nil))),
        Reach₂ y k (Function.update rem kk (rem kk - 1)) v.2)
    (hPostFin : letI := (B_ws.reSamp f).domCodec; letI := (B_ws.reSamp f).pairCodec
      let TR := arm2T Bm w E EC Rd' rc ksPre ksPost
      ∀ y k rem snap s, Inv₂ y k rem snap s → Reach₂ y k rem s → ∀ b : Bool,
        PhaseOKG (I := reSampI I f) w RAMMacros.none enc Ans
          TR.finishP TR.tFin snap (wire.cAOut.encode b ++ wire.cIn₂.encode y)
          Rd'.finish (.cons s (.cons b (.cons y .nil))) id
          (fun (p : List Bool × RAMSnapshot numRegs) (o : out.denote) =>
            wire.cOut.decodeOut p.1 = o))
    (hFit : AllGameQueries (fun t => (wire.game.encQ t).length ≤ n) oa)
    (hrem0 : ∀ kk : Fin 2, IsQueryBoundP oa (isGameKindB wire.game kk) (counts kk))
    (hQW1 : GuardedQueriesWithin (reSampI I f) Ans Q (fun _ => 0) 0
      (wireEval1 Rd' (fun _ => oa) x₁ qFuel wire.cAOut.defaultVal))
    (hQW2 : ∀ mid m,
      MidRelKR Rd' wire.game n
        (fun c snap s => InvD c snap s ∧ ReachD c s)
        (fun rem t snap pv s => InvP rem t snap pv s ∧ ReachP rem t pv s) mid m →
      ∀ y, YOK y →
        GuardedQueriesWithin (reSampI I f) Ans Q (fun _ => 0) 0
          (wireEval2 Rd' m y qFuel wire.cAOut.defaultVal)) :
    KernelSim2Q B_ws f Ans Q Rd YOK wire (arm2T Bm w E EC Rd' rc ksPre ksPost) w qFuel oa x₁ := by
  subst hRd
  let _ := (B_ws.reSamp f).domCodec
  let _ := (B_ws.reSamp f).pairCodec
  let J := reSampI I f
  obtain ⟨hK₁, hK₂⟩ := eval12Kernel_coupKR (J := J) (A := Ans) (YOK := YOK) counts _ _ _ _ _ _
    _ _ _ _ _ _ ksPre ksPost (reSampR2 f Rd)
    (wire.withBridges (wireBridgeT J) (wireBridgeT J))
    hkind_lt Inv₁ Reach₁ InvD ReachD InvP ReachP Inv₂ Reach₂ x₁
    hInit rInit hPre rPre hCD rCD hDone hRes rRes hPost rPost hPostFin oa hFit hrem0
  exact ⟨_, hK₁, hQW1, fun mid m hm y hy => ⟨hQW2 mid m hm y hy, hK₂ mid m hm y hy⟩⟩

/-- **Abstract O(1)-`whnf` `(k, rem)`-indexed `arm2T` → `KernelSim2` bridge.** -/
theorem kernelSim2_withKindFuels2_coupKR {ιG ιW ιT : Type} {G : OracleSpec.{0, 0} ιG}
    {W : OracleSpec.{0, 0} ιW} {T : OracleSpec.{0, 0} ιT}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {I : Iface pqAtomicSig T}
    (B_ws : WireSec W T I) (f : SampFn I) (Ans : AnsPred I)
    {Cd : GameCodec pqAtomicSig G} {rIn ch rIn2 out : Ty pqAtomicSig}
    (Rd : TwoStageCostedReduction pqAtomicOps I G Cd rIn .unit .bool ch rIn2 out)
    (Rd' : TwoStageCostedReduction pqAtomicOps (reSampI I f) G Cd rIn .unit .bool ch rIn2 out)
    (hRd : Rd' = reSampR2 f Rd)
    (YOK : rIn2.denote → Prop)
    (wire : TwoStageWireSpec G W W T rIn.denote ch.denote rIn2.denote Unit Bool out.denote)
    {Bm w qFuel n : ℕ} (counts : Fin 2 → ℕ)
    {enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool}
    (E : ExtCode pqAtomicOps) (EC : ExtCodeC pqAtomicOps (reSampI I f))
    (rc : RedCode2) (ksPre ksPost : List ℕ)
    (hkind_lt : ∀ t : G.Domain, wire.game.kind t < 2)
    (Inv₁ : ℕ → (Fin 2 → ℕ) → RAMSnapshot numRegs → Rd'.σ.denote → Prop)
    (Reach₁ : ℕ → (Fin 2 → ℕ) → Rd'.σ.denote → Prop)
    (InvD : Bool → RAMSnapshot numRegs → Rd'.σ.denote → Prop)
    (ReachD : Bool → Rd'.σ.denote → Prop)
    (InvP : (Fin 2 → ℕ) → G.Domain → RAMSnapshot numRegs → Rd'.π.denote → Rd'.σ.denote → Prop)
    (ReachP : (Fin 2 → ℕ) → G.Domain → Rd'.π.denote → Rd'.σ.denote → Prop)
    (Inv₂ : rIn2.denote → ℕ → (Fin 2 → ℕ) → RAMSnapshot numRegs → Rd'.σ.denote → Prop)
    (Reach₂ : rIn2.denote → ℕ → (Fin 2 → ℕ) → Rd'.σ.denote → Prop)
    (oa : OracleComp (unifSpec + G) Bool) (x₁ : rIn.denote)
    (hInit : letI := (B_ws.reSamp f).domCodec; letI := (B_ws.reSamp f).pairCodec
      let TR := arm2T Bm w E EC Rd' rc ksPre ksPost
      PhaseOKG (I := reSampI I f) w RAMMacros.none enc Ans
        TR.initP TR.tInit (RAMSnapshot.empty numRegs) (wire.cIn₁.encode x₁)
        Rd'.init (.cons x₁ .nil) id
        (fun (p : List Bool × RAMSnapshot numRegs) (r : Unit × Rd'.σ.denote) =>
          wire.cAIn.decodeOut p.1 = r.1 ∧ Inv₁ qFuel counts p.2 r.2))
    (rInit : ∀ v ∈ gsupp (reSampI I f) Ans (wireEval Rd'.init (.cons x₁ .nil)),
      Reach₁ qFuel counts v.2)
    (hPre : letI := (B_ws.reSamp f).domCodec; letI := (B_ws.reSamp f).pairCodec
      let TR := arm2T Bm w E EC Rd' rc ksPre ksPost
      ∀ k rem snap s (t : G.Domain) (kk : Fin 2),
        wire.game.kind t = kk.val → 0 < rem kk → (wire.game.encQ t).length ≤ n →
        Inv₁ (k + 1) rem snap s → Reach₁ (k + 1) rem s →
        PhaseOKG (I := reSampI I f) w RAMMacros.none enc Ans
          TR.handlePreP (stepFuel w TR.tPre TR.tPreK wire.game t) snap (wire.game.encQ t)
          Rd'.handlePre (.cons s (.cons (Cd.qenc t) .nil)) id
          (PreRel Rd' t wire.game wire.cCh (Inv₁ k (Function.update rem kk (rem kk - 1)))
            (InvP (Function.update rem kk (rem kk - 1)) t)))
    (rPre : ∀ k rem s (t : G.Domain) (kk : Fin 2),
      wire.game.kind t = kk.val → 0 < rem kk → (wire.game.encQ t).length ≤ n →
      Reach₁ (k + 1) rem s →
      ∀ v ∈ gsupp (reSampI I f) Ans (wireEval Rd'.handlePre (.cons s (.cons (Cd.qenc t) .nil))),
        Sum.elim (fun u => Reach₁ k (Function.update rem kk (rem kk - 1)) u.2)
          (fun u => ReachP (Function.update rem kk (rem kk - 1)) t u.2.1 u.2.2) v)
    (hCD : letI := (B_ws.reSamp f).domCodec; letI := (B_ws.reSamp f).pairCodec
      let TR := arm2T Bm w E EC Rd' rc ksPre ksPost
      ∀ k rem snap s (b : Bool), Inv₁ k rem snap s → Reach₁ k rem s →
        PhaseOKG (I := reSampI I f) w RAMMacros.none enc Ans
          TR.chDoneP TR.tCD snap (wire.cAOut.encode b)
          Rd'.chDone (.cons s (.cons b .nil)) id
          (fun (p : List Bool × RAMSnapshot numRegs) (c : ch.denote) =>
            wire.cCh.decodeOut p.1 = c ∧ InvD b p.2 s))
    (rCD : ∀ k rem s (b : Bool), Reach₁ k rem s →
      ∀ v ∈ gsupp (reSampI I f) Ans (wireEval Rd'.chDone (.cons s (.cons b .nil))), ReachD b s)
    (hDone : letI := (B_ws.reSamp f).domCodec; letI := (B_ws.reSamp f).pairCodec
      let TR := arm2T Bm w E EC Rd' rc ksPre ksPost
      ∀ b snap s, InvD b snap s → ReachD b s → ∀ y, YOK y →
        PhaseOKG (I := reSampI I f) w RAMMacros.none enc Ans
          TR.finishP TR.tFin snap (wire.cAOut.encode b ++ wire.cIn₂.encode y)
          Rd'.finish (.cons s (.cons b (.cons y .nil))) id
          (fun (p : List Bool × RAMSnapshot numRegs) (o : out.denote) =>
            wire.cOut.decodeOut p.1 = o))
    (hRes : letI := (B_ws.reSamp f).domCodec; letI := (B_ws.reSamp f).pairCodec
      let TR := arm2T Bm w E EC Rd' rc ksPre ksPost
      ∀ rem t snap pv s, InvP rem t snap pv s → ReachP rem t pv s → ∀ y, YOK y →
        PhaseOKG (I := reSampI I f) w RAMMacros.none enc Ans
          TR.resumeP TR.tRes snap (wire.cIn₂.encode y)
          Rd'.resume (.cons s (.cons pv (.cons y .nil)))
          (fun p => (Cd.rdec t p.1, p.2))
          (fun (p : List Bool × RAMSnapshot numRegs) (r : G.Range t × Rd'.σ.denote) =>
            wire.game.decR t p.1 = r.1 ∧ Inv₂ y qFuel rem p.2 r.2))
    (rRes : ∀ rem t pv s, ReachP rem t pv s → ∀ y, YOK y →
      ∀ v ∈ gsupp (reSampI I f) Ans (wireEval Rd'.resume (.cons s (.cons pv (.cons y .nil)))),
        Reach₂ y qFuel rem v.2)
    (hPost : letI := (B_ws.reSamp f).domCodec; letI := (B_ws.reSamp f).pairCodec
      let TR := arm2T Bm w E EC Rd' rc ksPre ksPost
      ∀ y k rem snap s (t : G.Domain) (kk : Fin 2),
        wire.game.kind t = kk.val → 0 < rem kk → (wire.game.encQ t).length ≤ n →
        Inv₂ y (k + 1) rem snap s → Reach₂ y (k + 1) rem s →
        PhaseOKG (I := reSampI I f) w RAMMacros.none enc Ans
          TR.handlePostP (stepFuel w TR.tPost TR.tPostK wire.game t) snap
          (wire.game.encQ t) Rd'.handlePost (.cons s (.cons (Cd.qenc t) .nil))
          (fun p => (Cd.rdec t p.1, p.2))
          (fun (p : List Bool × RAMSnapshot numRegs) (r : G.Range t × Rd'.σ.denote) =>
            wire.game.decR t p.1 = r.1 ∧
              Inv₂ y k (Function.update rem kk (rem kk - 1)) p.2 r.2))
    (rPost : ∀ y k rem s (t : G.Domain) (kk : Fin 2),
      wire.game.kind t = kk.val → 0 < rem kk → (wire.game.encQ t).length ≤ n →
      Reach₂ y (k + 1) rem s →
      ∀ v ∈ gsupp (reSampI I f) Ans (wireEval Rd'.handlePost (.cons s (.cons (Cd.qenc t) .nil))),
        Reach₂ y k (Function.update rem kk (rem kk - 1)) v.2)
    (hPostFin : letI := (B_ws.reSamp f).domCodec; letI := (B_ws.reSamp f).pairCodec
      let TR := arm2T Bm w E EC Rd' rc ksPre ksPost
      ∀ y k rem snap s, Inv₂ y k rem snap s → Reach₂ y k rem s → ∀ b : Bool,
        PhaseOKG (I := reSampI I f) w RAMMacros.none enc Ans
          TR.finishP TR.tFin snap (wire.cAOut.encode b ++ wire.cIn₂.encode y)
          Rd'.finish (.cons s (.cons b (.cons y .nil))) id
          (fun (p : List Bool × RAMSnapshot numRegs) (o : out.denote) =>
            wire.cOut.decodeOut p.1 = o))
    (hFit : AllGameQueries (fun t => (wire.game.encQ t).length ≤ n) oa)
    (hrem0 : ∀ kk : Fin 2, IsQueryBoundP oa (isGameKindB wire.game kk) (counts kk)) :
    KernelSim2 B_ws f Ans Rd YOK wire (arm2T Bm w E EC Rd' rc ksPre ksPost) w qFuel oa x₁ := by
  subst hRd
  let _ := (B_ws.reSamp f).domCodec
  let _ := (B_ws.reSamp f).pairCodec
  let J := reSampI I f
  obtain ⟨hK₁, hK₂⟩ := eval12Kernel_coupKR (J := J) (A := Ans) (YOK := YOK) counts _ _ _ _ _ _
    _ _ _ _ _ _ ksPre ksPost (reSampR2 f Rd)
    (wire.withBridges (wireBridgeT J) (wireBridgeT J))
    hkind_lt Inv₁ Reach₁ InvD ReachD InvP ReachP Inv₂ Reach₂ x₁
    hInit rInit hPre rPre hCD rCD hDone hRes rRes hPost rPost hPostFin oa hFit hrem0
  exact ⟨_, hK₁, hK₂⟩

end Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscCore
