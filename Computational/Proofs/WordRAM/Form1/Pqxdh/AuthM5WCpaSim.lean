/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaCore -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaHonest -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaHCost
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscCore
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkIntRes
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthQueryCapsBase
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrSim
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec

/-!
# Audit-M5 `Auth.cpa` `KernelSim2Q`, `Arm2ChainHonest`, & `queryCaps` Assembly (`AuthM5WCpaSim`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).
Combines `AuthM5WCpaCore`, `AuthM5WCpaExactX`, and `AuthM5WCpaHonest` to export all three
simulation/resource certificates needed by `AuthM5WCpaCert`:
1. `auCpaM5_kernelSim2Q_closed`: full 2-stage `KernelSim2Q` simulation for `authM5CpaRed`;
2. `auCpaM5_chainHonest_closed`: worst-case `chain_halts` + honest-run `honestResp` (`Arm2ChainHonest`);
3. `auCpaM5_queryCap_closed`: answer-bounded primitive query-cap (`CanonArm2PhaseOK.queryCaps`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaSim

open Classical (propDecidable)
open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec GameWireCodec RAMCfg RAMMacros RAMSnapshot
  ShortAnsAt TwoStageRAMTransducer ramRunPhase restrictAnsAt stepFuel)
open _root_.ReductionDsl (Comp GameCodec Iface Mid Ops Sig TwoStageCostedReduction Ty pqAtomicOps
  pqAtomicSig)
open _root_.SignalPqxdh (AuthAdversary AuthQuery BoundedAdv Bytes QueryBudget Setup authSpec
  primQueryBudget primSpec)
open _root_.SignalPqxdh.Costed (AuthPTag authCodec pqAuthPrimIface)
open _root_.SignalPqxdh.Security (authKindCounts authPrimIfacePrimQueryWeight
  samplerZeroQueryWeight)
open _root_.SignalPqxdh.Security.RAM (authGame cpaWire)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaH
  (aeadCpaM5_1KeyKindProgH cpaM5KindChDoneHC cpaM5KindFinishHC cpaM5KindHandlePostHC
  cpaM5KindHandlePreHC cpaM5KindInitHC cpaM5KindResumeHC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaHCost
  (aeadCpaM5_1KeyKindProgH_q_prim)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries GuardedQueriesWithin
  WireQueriesWithin compQFit run_simulateQ_ansGuard_inl run_simulateQ_ansGuard_inr)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ansGuard gsupp numRegs wireEval
  wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI reSampR2 totalQueries_reSampR2)
open Computational.Proofs.WordRAM.Compile.TwoStage (wireEval1 wireEval2 wireRun1 wireRun1_inl
  wireRun1_inr_succ wireRun1_inr_zero wireRun1_pure wireRunFuel wireRunFuel_inl
  wireRunFuel_inr_succ wireRunFuel_inr_zero wireRunFuel_pure)
open Computational.Proofs.WordRAM.Form1.PqAuthAnsBg (AuthDomShort)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere supportWhere_mono)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaCore (auCpaM5Hm auCpaM5Hp1 auCpaM5Hp2
  auCpaM5HpCD auCpaM5Hp_le_hm auCpaM5_cd_core auCpaM5_fin_core auCpaM5_init_core auCpaM5_post_core
  auCpaM5_pre_core auCpaM5_res_core authM5CpaTrans_eq_arm2T authM5CpaTrans_fields_eq_arm2T
  canonAuCpaM5R2_chDone_guarded canonAuCpaM5R2_eq_reSamp canonAuCpaM5R2_finish_guarded
  canonAuCpaM5R2_handlePost_kind1_guarded canonAuCpaM5R2_handlePost_queries_le
  canonAuCpaM5R2_handlePre_kind1_guarded canonAuCpaM5R2_handlePre_queries_le
  canonAuCpaM5R2_init_guarded canonAuCpaM5R2_resume_guarded canonAuCpaM5_pre_chOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaExactX (auCpaM5DynReach
  auCpaM5DynReach_reach2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaHonest (CpaM5HonestPause CpaM5HonestSt
  cpaM5Honest_chDone cpaM5Honest_init cpaM5Honest_post cpaM5Honest_pre cpaM5Honest_res)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaIntBase (authM5CpaKs authM5CpaRed
  authM5CpaRed_of_ge64 authM5CpaTrans canonAuCpaM5NatRC2 canonAuCpaM5R2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkIntRes
  (evalRAMPhase_honest_of_phaseOKG_short_wireIso ramPhaseHaltsAt_of_phaseOKG_short_wireIso
  ramPhaseHaltsAt_of_phaseOKG_short_wireIso_out)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscCore (allGameQueries_mono'
  isGameKindB isQueryBoundP_step_rem kernelSim2Q_withKindFuels2_coupKR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonAuthPrimR2
  canonAuthPrimR2_totalQueries pqAuthPrimWireSecW tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (KernelSim2Q
  wireEval_queriesWithin_zero)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (shortAnsAt_wireIso_iff)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArm2Phase (phaseOKG_rel_mono preRel_mono)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCpaV2 (AuCpaPreOut AuCpaShortDom0 auCpaAns
  auCpaAns_eq_nativeAnsAG auCpaJ auCpaShortAns auCpaWS auCpa_shortAnsAt_to_auCpaAns c01_update_eq
  c0Of c1Of cpaIn2Honest_encode_le_authNIO guardedQueriesWithin_of_compQFit_le hw0Of64
  phaseOKG_congr_pt supportWhere_sub_gsupp unitInHonest_cpa_encode_le_authNIO)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntSim (AuIntSide gsupp_mono_ans)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthQueryCapsBase (AuPrimShortY
  auPrimRestrictImpl auPrimRestrictImpl_shortY implAnsOK_of_shortQ reSampAns
  res2_prim_queryCaps_along)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrSim (authAdv_isGameKindB_bounds
  authGame_kind_lt_two)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge (evalRAMPhase_honest_of_haltsAt)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (Arm2ChainHonest)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec (Arm2HonestLeaves Arm2PhaseLeaves
  arm2ChainHonest_of_leaves canonSpace primAnsHonest_shortAnsAt)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (pqCanonQFix pqCanonQKind)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (pqCanonHB
  supportWhere_sub_ans_of_guardedQueriesWithin wireAnsPred)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthPrimCapG nativeAnsAG
  pqECNatAuthPrimG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded AuthAdvOK
  CpaIn₂Honest PrimAnsHonest UnboundedAuthSide UnitInHonest authNIO cpaChOK isGameKind
  isQueryBoundP_mono_pred pqPrimAnsBudget)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge)
open Computational.Proofs.WordRAM.Native.PqPhaseCodecAt (NatInvAt)

attribute [local instance] propDecidable

attribute [local irreducible] cpaM5KindInitHC cpaM5KindChDoneHC cpaM5KindHandlePreHC
  cpaM5KindResumeHC cpaM5KindHandlePostHC cpaM5KindFinishHC

/-! ## §1. `(k, rem)`-Indexed 2-Stage `GuardedQueriesWithin` Walkers & `ShortY ∧ A` Lifting -/

section RemQueriesWithin

private theorem c01_kind_bounds {S : Setup} (b : QueryBudget) (rem : Fin 2 → ℕ)
    (hrem : ∀ j : Fin 2, rem j ≤ authKindCounts b j)
    {t : AuthQuery S} {kk : Fin 2} (hk : (authGame S).kind t = kk.val) (hr : 0 < rem kk) :
    c0Of b rem ≤ authKindCounts b 0 ∧ c1Of b rem ≤ authKindCounts b 1 ∧
    c0Of b rem + c1Of b rem < 2 * b.q_total ∧
    ((authGame S).kind t = 0 → c0Of b rem < authKindCounts b 0) ∧
    ((authGame S).kind t ≠ 0 → c1Of b rem < authKindCounts b 1) := by
  have h0le : authKindCounts b 0 ≤ b.q_total := Nat.min_le_right _ _
  have h1le : authKindCounts b 1 ≤ b.q_total := Nat.min_le_right _ _
  have hc0 : c0Of b rem ≤ authKindCounts b 0 := Nat.sub_le _ _
  have hc1 : c1Of b rem ≤ authKindCounts b 1 := Nat.sub_le _ _
  have hr0 := hrem 0
  have hr1 := hrem 1
  fin_cases kk
  · dsimp only [Fin.zero_eta, Fin.val_zero] at hk hr
    have hlt0 : c0Of b rem < authKindCounts b 0 := by dsimp only [c0Of]; omega
    exact ⟨hc0, hc1, by omega, fun _ => hlt0, fun hne => (hne hk).elim⟩
  · dsimp only [Fin.mk_one, Fin.val_one] at hk hr
    have hlt1 : c1Of b rem < authKindCounts b 1 := by dsimp only [c1Of]; omega
    exact ⟨hc0, hc1, by omega, fun h0 => by omega, fun _ => hlt1⟩

private theorem c01_sum_le (b : QueryBudget) (c0 c1 : ℕ)
    (hc0 : c0 ≤ authKindCounts b 0) (hc1 : c1 ≤ authKindCounts b 1) :
    c0 + c1 ≤ 2 * b.q_total := by
  have h0 : authKindCounts b 0 ≤ b.q_total := Nat.min_le_right _ _
  have h1 : authKindCounts b 1 ≤ b.q_total := Nat.min_le_right _ _
  omega

private theorem c01_sum_lt_of_lt0 (b : QueryBudget) (c0 c1 : ℕ)
    (hc0 : c0 < authKindCounts b 0) (hc1 : c1 ≤ authKindCounts b 1) :
    c0 + c1 < 2 * b.q_total := by
  have h0 : authKindCounts b 0 ≤ b.q_total := Nat.min_le_right _ _
  have h1 : authKindCounts b 1 ≤ b.q_total := Nat.min_le_right _ _
  omega

private theorem guardedQueriesWithin_wt_zero_mono {S_sig : Sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S_sig T} (A : AnsPred I)
    {Q₁ Q₂ : ∀ g : I.Tag, (I.dom g).denote → Prop} (hQ : ∀ g x, Q₁ g x → Q₂ g x)
    {α : Type} (oa : OracleComp (unifSpec + wireSpec I) α) {wt : I.Tag → ℕ} {cap : ℕ}
    (h : GuardedQueriesWithin I A Q₁ wt cap oa) :
    GuardedQueriesWithin I A Q₂ (fun _ => 0) 0 oa := by
  have hAux : ∀ {β : Type} (X : OracleComp (unifSpec + wireSpec I) β) (r : ℕ),
      WireQueriesWithin I Q₁ wt X r → WireQueriesWithin I Q₂ (fun _ => 0) X 0 := by
    intro β X
    induction X using OracleComp.inductionOn with
    | pure _ => intro _ _; trivial
    | query_bind q mx ih =>
      intro r hq
      rcases q with u | ⟨g, x⟩
      · simp only [WireQueriesWithin, construct_query_bind] at hq ⊢
        exact fun v => ih v r (hq v)
      · simp only [WireQueriesWithin, construct_query_bind] at hq ⊢
        exact ⟨Nat.zero_le 0, hQ g x hq.2.1, fun y => ih y (r - wt g) (hq.2.2 y)⟩
  exact hAux _ cap h

private theorem guardedQueriesWithin_of_shortAnd {S_sig : Sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S_sig T} (ShortY A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (hQA : ∀ g x y, Q g x → ShortY g x y → A g x y)
    {α : Type} (Z : OracleComp (unifSpec + wireSpec I) α)
    (h : GuardedQueriesWithin I (fun g x y => ShortY g x y ∧ A g x y) Q (fun _ => 0) 0 Z) :
    GuardedQueriesWithin I ShortY Q (fun _ => 0) 0 Z := by
  induction Z using OracleComp.inductionOn with
  | pure _ => exact GuardedQueriesWithin.pure 0 _
  | query_bind t mx ih =>
    rcases t with u | ⟨g, x⟩
    · unfold GuardedQueriesWithin at h ⊢
      rw [run_simulateQ_ansGuard_inl] at h ⊢
      simp only [WireQueriesWithin, construct_query_bind] at h ⊢
      exact fun v => ih v (h v)
    · unfold GuardedQueriesWithin at h ⊢
      rw [run_simulateQ_ansGuard_inr] at h ⊢
      simp only [WireQueriesWithin, construct_query_bind] at h ⊢
      refine ⟨Nat.zero_le 0, h.2.1, fun y => ?_⟩
      by_cases hSy : ShortY g x y
      · have hAy : A g x y := hQA g x y h.2.1 hSy
        have hcy := h.2.2 y
        simp only [hSy, hAy, and_self, ↓reduceIte] at hcy ⊢
        exact ih y hcy
      · simp only [hSy, ↓reduceIte]
        trivial

private theorem support_simulateQ_subset_gsupp_and {S_sig : Sig} {ι ι' : Type} {T : OracleSpec ι}
    {spec' : OracleSpec ι'} (I : Iface S_sig T)
    (impl : QueryImpl (unifSpec + wireSpec I) (OracleComp spec'))
    (ShortY A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (hShort : ∀ g x y, y ∈ support (impl (.inr ⟨g, x⟩)) → ShortY g x y)
    (hQA : ∀ g x y, Q g x → ShortY g x y → A g x y)
    {α : Type} (Z : OracleComp (unifSpec + wireSpec I) α)
    (hQ : GuardedQueriesWithin I (fun g x y => ShortY g x y ∧ A g x y) Q (fun _ => 0) 0 Z) :
    support (simulateQ impl Z) ⊆ gsupp I (fun g x y => ShortY g x y ∧ A g x y) Z := by
  induction Z using OracleComp.inductionOn with
  | pure a =>
    intro x hx
    simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hx
    subst hx; simp [gsupp]
  | query_bind t mx ih =>
    intro z hz
    rcases t with u | ⟨g, x⟩
    · unfold GuardedQueriesWithin at hQ
      rw [run_simulateQ_ansGuard_inl] at hQ
      simp only [WireQueriesWithin, construct_query_bind] at hQ
      simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
        mem_support_bind_iff] at hz
      obtain ⟨v, _, hz'⟩ := hz
      simp only [gsupp, Set.mem_ofPred_eq]
      rw [run_simulateQ_ansGuard_inl, mem_support_bind_iff]
      exact ⟨v, by simp only [support_liftM]; exact ⟨v, rfl⟩, ih v (hQ v) hz'⟩
    · unfold GuardedQueriesWithin at hQ
      rw [run_simulateQ_ansGuard_inr] at hQ
      simp only [WireQueriesWithin, construct_query_bind] at hQ
      simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
        mem_support_bind_iff] at hz
      obtain ⟨y, hy, hz'⟩ := hz
      have hSy : ShortY g x y := hShort g x y hy
      have hAy : A g x y := hQA g x y hQ.2.1 hSy
      have hcy := hQ.2.2 y
      simp only [hSy, hAy, and_self, ↓reduceIte] at hcy
      simp only [gsupp, Set.mem_ofPred_eq]
      change some z ∈ support (simulateQ (ansGuard I (fun g x y => ShortY g x y ∧ A g x y))
        (liftM ((unifSpec + wireSpec I).query (.inr ⟨g, x⟩)) >>= mx)).run
      rw [run_simulateQ_ansGuard_inr, mem_support_bind_iff]
      refine ⟨y, by simp only [support_liftM]; exact ⟨y, rfl⟩, ?_⟩
      have hih := ih y hcy hz'
      simp only [gsupp, Set.mem_ofPred_eq] at hih
      simpa only [hSy, hAy, and_self, ↓reduceIte] using hih

private theorem isQueryBoundP_inl_step {κ α : Type} {G : OracleSpec κ}
    (game : GameWireCodec G) (u : unifSpec.Domain)
    (mx : unifSpec.Range u → OracleComp (unifSpec + G) α) (rem : Fin 2 → ℕ)
    (hrem : ∀ kk : Fin 2, IsQueryBoundP (liftM ((unifSpec + G).query (.inl u)) >>= mx)
      (isGameKindB game kk) (rem kk)) :
    ∀ v (kk : Fin 2), IsQueryBoundP (mx v) (isGameKindB game kk) (rem kk) := by
  intro v kk
  have hkk := hrem kk
  rw [isQueryBoundP_query_bind_iff] at hkk
  simpa [isGameKindB] using hkk.2 v

private theorem wireRun1_rem_queriesWithin {O : Ops pqAtomicSig} {ι : Type}
    {T : OracleSpec ι} {J : Iface pqAtomicSig T} {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn ch rIn2 out : Ty pqAtomicSig}
    (game : GameWireCodec G) (hkind_lt : ∀ t : G.Domain, game.kind t < 2)
    (A : AnsPred J) (Q : ∀ g : J.Tag, (J.dom g).denote → Prop)
    (R : TwoStageCostedReduction O J G Cd rIn .unit .bool ch rIn2 out)
    (Reach1 : (Fin 2 → ℕ) → R.σ.denote → Prop)
    (ReachP : (Fin 2 → ℕ) → R.π.denote → R.σ.denote → Prop) (nQ : ℕ)
    (hPre : ∀ rem s t (kk : Fin 2), game.kind t = kk.val → 0 < rem kk →
      (game.encQ t).length ≤ nQ → Reach1 rem s →
      GuardedQueriesWithin J A Q (fun _ => 0) 0
          (wireEval R.handlePre (.cons s (.cons (Cd.qenc t) .nil))) ∧
        (∀ v ∈ gsupp J A (wireEval R.handlePre (.cons s (.cons (Cd.qenc t) .nil))),
          Sum.elim (fun p => Reach1 (Function.update rem kk (rem kk - 1)) p.2)
            (fun p => ReachP (Function.update rem kk (rem kk - 1)) p.2.1 p.2.2) v))
    (dflt : Bool) (oa : OracleComp (unifSpec + G) Bool) :
    ∀ (k : ℕ) (rem : Fin 2 → ℕ) (s : R.σ.denote), Reach1 rem s →
      AllGameQueries (fun t => (game.encQ t).length ≤ nQ) oa →
      (∀ kk : Fin 2, IsQueryBoundP oa (isGameKindB game kk) (rem kk)) →
      GuardedQueriesWithin J A Q (fun _ => 0) 0 (wireRun1 R dflt oa k s) ∧
      (∀ m ∈ gsupp J A (wireRun1 R dflt oa k s),
        match m with
        | .done _ s' => ∃ rem', Reach1 rem' s'
        | .paused _ _ pv s' cont =>
            ∃ rem', ReachP rem' pv s' ∧
              (∀ ans, AllGameQueries (fun t₂ => (game.encQ t₂).length ≤ nQ) (cont ans)) ∧
              (∀ ans (kk : Fin 2), IsQueryBoundP (cont ans) (isGameKindB game kk) (rem' kk))) := by
  induction oa using OracleComp.inductionOn with
  | pure _ =>
    intro k rem s hR _ _
    rw [wireRun1_pure]
    refine ⟨GuardedQueriesWithin.pure 0 _, fun m hm => ?_⟩
    cases mem_gsupp_pure hm; exact ⟨rem, hR⟩
  | query_bind q mx ih =>
    intro k rem s hR hFit hrem
    simp only [AllGameQueries, construct_query_bind] at hFit
    rcases q with u | t
    · rw [wireRun1_inl]
      have hrem' := isQueryBoundP_inl_step game u mx rem hrem
      refine ⟨?_, ?_⟩
      · unfold GuardedQueriesWithin
        change WireQueriesWithin J Q (fun _ => 0)
          (simulateQ (ansGuard J A)
            (liftM ((unifSpec + wireSpec J).query (.inl u)) >>= fun x =>
              wireRun1 R dflt (mx x) k s)).run 0
        rw [run_simulateQ_ansGuard_inl]
        simp only [WireQueriesWithin, construct_query_bind]
        exact fun v => (ih v k rem s hR (hFit v) (hrem' v)).1
      · intro m hm
        simp only [gsupp, Set.mem_ofPred_eq] at hm
        change some m ∈ support (simulateQ (ansGuard J A)
          (liftM ((unifSpec + wireSpec J).query (.inl u)) >>= fun x =>
            wireRun1 R dflt (mx x) k s)).run at hm
        rw [run_simulateQ_ansGuard_inl, mem_support_bind_iff] at hm
        obtain ⟨v, -, hmv⟩ := hm
        exact (ih v k rem s hR (hFit v) (hrem' v)).2 m hmv
    · cases k with
      | zero =>
        rw [wireRun1_inr_zero]
        refine ⟨GuardedQueriesWithin.pure 0 _, fun m hm => ?_⟩
        cases mem_gsupp_pure hm; exact ⟨rem, hR⟩
      | succ k =>
        obtain ⟨htLen, hFitK⟩ := hFit
        let kk : Fin 2 := ⟨game.kind t, hkind_lt t⟩
        obtain ⟨hrPos, hrem'⟩ := isQueryBoundP_step_rem game hkind_lt t mx rem hrem
        obtain ⟨hq0, hg⟩ := hPre rem s t kk rfl hrPos htLen hR
        rw [wireRun1_inr_succ]
        refine ⟨GuardedQueriesWithin.bind hq0 (n₂ := 0) fun o ho => ?_, fun m hm => ?_⟩
        · have hgo := hg o ho
          rcases o with ⟨v, s'⟩ | ⟨_, _, _⟩
          · exact (ih (Cd.rdec t v) k _ s' hgo (hFitK _) (hrem' _)).1
          · exact GuardedQueriesWithin.pure 0 _
        · obtain ⟨o, ho, hmo⟩ := mem_gsupp_bind hm
          have hgo := hg o ho
          rcases o with ⟨v, s'⟩ | ⟨_, pv, s'⟩
          · exact (ih (Cd.rdec t v) k _ s' hgo (hFitK _) (hrem' _)).2 m hmo
          · cases mem_gsupp_pure hmo
            exact ⟨Function.update rem kk (rem kk - 1), hgo, hFitK, hrem'⟩

private theorem wireEval1_rem_queriesWithin {O : Ops pqAtomicSig} {ι : Type}
    {T : OracleSpec ι} {J : Iface pqAtomicSig T} {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn ch rIn2 out : Ty pqAtomicSig}
    (game : GameWireCodec G) (hkind_lt : ∀ t : G.Domain, game.kind t < 2)
    (A : AnsPred J) (Q : ∀ g : J.Tag, (J.dom g).denote → Prop)
    (R : TwoStageCostedReduction O J G Cd rIn .unit .bool ch rIn2 out)
    (Reach1 : (Fin 2 → ℕ) → R.σ.denote → Prop)
    (ReachP : (Fin 2 → ℕ) → R.π.denote → R.σ.denote → Prop)
    (q₁ nQ : ℕ) (counts : Fin 2 → ℕ) (x₁ : rIn.denote)
    (hInit : GuardedQueriesWithin J A Q (fun _ => 0) 0 (wireEval R.init (.cons x₁ .nil)) ∧
      ∀ p ∈ gsupp J A (wireEval R.init (.cons x₁ .nil)), Reach1 counts p.2)
    (hPre : ∀ rem s t (kk : Fin 2), game.kind t = kk.val → 0 < rem kk →
      (game.encQ t).length ≤ nQ → Reach1 rem s →
      GuardedQueriesWithin J A Q (fun _ => 0) 0
          (wireEval R.handlePre (.cons s (.cons (Cd.qenc t) .nil))) ∧
        (∀ v ∈ gsupp J A (wireEval R.handlePre (.cons s (.cons (Cd.qenc t) .nil))),
          Sum.elim (fun p => Reach1 (Function.update rem kk (rem kk - 1)) p.2)
            (fun p => ReachP (Function.update rem kk (rem kk - 1)) p.2.1 p.2.2) v))
    (hCD : ∀ rem s bOut, Reach1 rem s →
      GuardedQueriesWithin J A Q (fun _ => 0) 0 (wireEval R.chDone (.cons s (.cons bOut .nil))))
    (dflt : Bool) (oa : OracleComp (unifSpec + G) Bool)
    (hFit : AllGameQueries (fun t => (game.encQ t).length ≤ nQ) oa)
    (hrem0 : ∀ kk : Fin 2, IsQueryBoundP oa (isGameKindB game kk) (counts kk)) :
    GuardedQueriesWithin J A Q (fun _ => 0) 0 (wireEval1 R (fun _ => oa) x₁ q₁ dflt) ∧
    (∀ cm ∈ gsupp J A (wireEval1 R (fun _ => oa) x₁ q₁ dflt),
      match cm.2 with
      | .done _ s' => ∃ rem', Reach1 rem' s'
      | .paused _ _ pv s' cont =>
          ∃ rem', ReachP rem' pv s' ∧
            (∀ ans, AllGameQueries (fun t₂ => (game.encQ t₂).length ≤ nQ) (cont ans)) ∧
            (∀ ans (kk : Fin 2), IsQueryBoundP (cont ans) (isGameKindB game kk) (rem' kk))) := by
  have hLoop : ∀ p ∈ gsupp J A (wireEval R.init (.cons x₁ .nil)),
      GuardedQueriesWithin J A Q (fun _ => 0) 0 (wireRun1 R dflt oa q₁ p.2) ∧
      (∀ m ∈ gsupp J A (wireRun1 R dflt oa q₁ p.2),
        match m with
        | .done _ s' => ∃ rem', Reach1 rem' s'
        | .paused _ _ pv s' cont =>
            ∃ rem', ReachP rem' pv s' ∧
              (∀ ans, AllGameQueries (fun t₂ => (game.encQ t₂).length ≤ nQ) (cont ans)) ∧
              (∀ ans (kk : Fin 2), IsQueryBoundP (cont ans) (isGameKindB game kk) (rem' kk))) :=
    fun p hp => wireRun1_rem_queriesWithin game hkind_lt A Q R Reach1 ReachP nQ hPre
      dflt oa q₁ counts p.2 (hInit.2 p hp) hFit hrem0
  unfold wireEval1
  refine ⟨GuardedQueriesWithin.bind hInit.1 (n₂ := 0) fun p hp => ?_, fun cm hcm => ?_⟩
  · refine GuardedQueriesWithin.bind (hLoop p hp).1 (n₂ := 0) fun m hm => ?_
    have hMR := (hLoop p hp).2 m hm
    rcases m with ⟨bOut, s'⟩ | ⟨_, _, _, _, _⟩
    · obtain ⟨rem', hR'⟩ := hMR
      exact GuardedQueriesWithin.bind (hCD rem' s' bOut hR') (n₂ := 0) fun _ _ =>
        GuardedQueriesWithin.pure 0 _
    · exact GuardedQueriesWithin.pure 0 _
  · obtain ⟨p, hp, hm1⟩ := mem_gsupp_bind hcm
    obtain ⟨m, hm, hcd⟩ := mem_gsupp_bind hm1
    have hMR := (hLoop p hp).2 m hm
    rcases m with ⟨bOut, s'⟩ | ⟨t, c, pv, s', cont⟩
    · obtain ⟨chOut, _, hpure⟩ := mem_gsupp_bind hcd
      cases mem_gsupp_pure hpure; exact hMR
    · cases mem_gsupp_pure hcd; exact hMR

private theorem wireRunFuel_rem_queriesWithin {O : Ops pqAtomicSig} {ι : Type}
    {T : OracleSpec ι} {J : Iface pqAtomicSig T} {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {σ : Ty pqAtomicSig}
    (game : GameWireCodec G) (hkind_lt : ∀ t : G.Domain, game.kind t < 2)
    (A : AnsPred J) (Q : ∀ g : J.Tag, (J.dom g).denote → Prop)
    (h : Comp O J [σ, Cd.Q] (.prod Cd.R σ))
    (Reach2 : (Fin 2 → ℕ) → σ.denote → Prop) (nQ : ℕ)
    (hPost : ∀ rem s t (kk : Fin 2), game.kind t = kk.val → 0 < rem kk →
      (game.encQ t).length ≤ nQ → Reach2 rem s →
      GuardedQueriesWithin J A Q (fun _ => 0) 0 (wireEval h (.cons s (.cons (Cd.qenc t) .nil))) ∧
        (∀ v ∈ gsupp J A (wireEval h (.cons s (.cons (Cd.qenc t) .nil))),
          Reach2 (Function.update rem kk (rem kk - 1)) v.2))
    (dflt : Bool) (oa : OracleComp (unifSpec + G) Bool) :
    ∀ (k : ℕ) (rem : Fin 2 → ℕ) (s : σ.denote), Reach2 rem s →
      AllGameQueries (fun t => (game.encQ t).length ≤ nQ) oa →
      (∀ kk : Fin 2, IsQueryBoundP oa (isGameKindB game kk) (rem kk)) →
      GuardedQueriesWithin J A Q (fun _ => 0) 0 (wireRunFuel h dflt oa k s) ∧
      (∀ p ∈ gsupp J A (wireRunFuel h dflt oa k s), ∃ rem', Reach2 rem' p.2) := by
  induction oa using OracleComp.inductionOn with
  | pure _ =>
    intro _ rem s hR _ _
    rw [wireRunFuel_pure]
    refine ⟨GuardedQueriesWithin.pure 0 _, fun p hp => ?_⟩
    cases mem_gsupp_pure hp; exact ⟨rem, hR⟩
  | query_bind q mx ih =>
    intro k rem s hR hFit hrem
    simp only [AllGameQueries, construct_query_bind] at hFit
    rcases q with u | t
    · rw [wireRunFuel_inl]
      have hrem' := isQueryBoundP_inl_step game u mx rem hrem
      refine ⟨?_, ?_⟩
      · unfold GuardedQueriesWithin
        change WireQueriesWithin J Q (fun _ => 0)
          (simulateQ (ansGuard J A)
            (liftM ((unifSpec + wireSpec J).query (.inl u)) >>= fun x =>
              wireRunFuel h dflt (mx x) k s)).run 0
        rw [run_simulateQ_ansGuard_inl]
        simp only [WireQueriesWithin, construct_query_bind]
        exact fun v => (ih v k rem s hR (hFit v) (hrem' v)).1
      · intro p hp
        simp only [gsupp, Set.mem_ofPred_eq] at hp
        change some p ∈ support (simulateQ (ansGuard J A)
          (liftM ((unifSpec + wireSpec J).query (.inl u)) >>= fun x =>
            wireRunFuel h dflt (mx x) k s)).run at hp
        rw [run_simulateQ_ansGuard_inl, mem_support_bind_iff] at hp
        obtain ⟨v, -, hpv⟩ := hp
        exact (ih v k rem s hR (hFit v) (hrem' v)).2 p hpv
    · cases k with
      | zero =>
        rw [wireRunFuel_inr_zero]
        refine ⟨GuardedQueriesWithin.pure 0 _, fun p hp => ?_⟩
        cases mem_gsupp_pure hp; exact ⟨rem, hR⟩
      | succ k =>
        obtain ⟨htLen, hFitK⟩ := hFit
        let kk : Fin 2 := ⟨game.kind t, hkind_lt t⟩
        obtain ⟨hrPos, hrem'⟩ := isQueryBoundP_step_rem game hkind_lt t mx rem hrem
        obtain ⟨hq0, hg⟩ := hPost rem s t kk rfl hrPos htLen hR
        rw [wireRunFuel_inr_succ]
        refine ⟨GuardedQueriesWithin.bind (GuardedQueriesWithin.map _ hq0) (n₂ := 0) fun r hr => ?_,
          fun p hp => ?_⟩
        · simp only [gsupp, Set.mem_ofPred_eq, simulateQ_map, OptionT.run_map, support_map] at hr
          obtain ⟨o, ho, heq⟩ := hr
          rcases o with _ | v
          · simp at heq
          · simp only [Option.map_some, Option.some.injEq] at heq
            subst heq
            exact (ih _ k _ v.2 (hg v ho) (hFitK _) (hrem' _)).1
        · obtain ⟨r, hr, hpr⟩ := mem_gsupp_bind hp
          simp only [gsupp, Set.mem_ofPred_eq, simulateQ_map, OptionT.run_map, support_map] at hr
          obtain ⟨o, ho, heq⟩ := hr
          rcases o with _ | v
          · simp at heq
          · simp only [Option.map_some, Option.some.injEq] at heq
            subst heq
            exact (ih _ k _ v.2 (hg v ho) (hFitK _) (hrem' _)).2 p hpr

private theorem wireEval2_rem_queriesWithin {O : Ops pqAtomicSig} {ι : Type}
    {T : OracleSpec ι} {J : Iface pqAtomicSig T} {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn ch rIn2 out : Ty pqAtomicSig}
    (game : GameWireCodec G) (hkind_lt : ∀ t : G.Domain, game.kind t < 2)
    (A : AnsPred J) (Q : ∀ g : J.Tag, (J.dom g).denote → Prop)
    (R : TwoStageCostedReduction O J G Cd rIn .unit .bool ch rIn2 out)
    (Reach2 : (Fin 2 → ℕ) → R.σ.denote → Prop)
    (ReachP : (Fin 2 → ℕ) → R.π.denote → R.σ.denote → Prop)
    (q₂ nQ : ℕ) (y : rIn2.denote) (dflt : Bool)
    (hRes : ∀ rem pv s, ReachP rem pv s →
      GuardedQueriesWithin J A Q (fun _ => 0) 0 (wireEval R.resume (.cons s (.cons pv (.cons y .nil)))) ∧
      ∀ v ∈ gsupp J A (wireEval R.resume (.cons s (.cons pv (.cons y .nil)))), Reach2 rem v.2)
    (hPost : ∀ rem s t (kk : Fin 2), game.kind t = kk.val → 0 < rem kk →
      (game.encQ t).length ≤ nQ → Reach2 rem s →
      GuardedQueriesWithin J A Q (fun _ => 0) 0
          (wireEval R.handlePost (.cons s (.cons (Cd.qenc t) .nil))) ∧
        (∀ v ∈ gsupp J A (wireEval R.handlePost (.cons s (.cons (Cd.qenc t) .nil))),
          Reach2 (Function.update rem kk (rem kk - 1)) v.2))
    (hFin : ∀ rem s bOut, Reach2 rem s → GuardedQueriesWithin J A Q (fun _ => 0) 0
      (wireEval R.finish (.cons s (.cons bOut (.cons y .nil)))))
    (m : Mid G Bool R.π.denote R.σ.denote ch.denote)
    (hm : match m with
      | .done _ s => ∃ rem, Reach2 rem s
      | .paused _ _ pv s cont =>
          ∃ rem, ReachP rem pv s ∧
            (∀ ans, AllGameQueries (fun t₂ => (game.encQ t₂).length ≤ nQ) (cont ans)) ∧
            (∀ ans (kk : Fin 2), IsQueryBoundP (cont ans) (isGameKindB game kk) (rem kk))) :
    GuardedQueriesWithin J A Q (fun _ => 0) 0 (wireEval2 R m y q₂ dflt) := by
  rcases m with ⟨bOut, s⟩ | ⟨t, _, pv, s, cont⟩
  · obtain ⟨rem, hR⟩ := hm
    simp only [wireEval2, pure_bind]
    exact hFin rem s bOut hR
  · obtain ⟨rem, hRP, hFitK, hremK⟩ := hm
    obtain ⟨hqRes, hrRes⟩ := hRes rem pv s hRP
    simp only [wireEval2]
    refine GuardedQueriesWithin.bind (GuardedQueriesWithin.map _ hqRes) (n₂ := 0) fun r hr => ?_
    simp only [gsupp, Set.mem_ofPred_eq, simulateQ_map, OptionT.run_map, support_map] at hr
    obtain ⟨o, ho, heq⟩ := hr
    rcases o with _ | v
    · simp at heq
    · simp only [Option.map_some, Option.some.injEq] at heq
      subst heq
      have hqPost := wireRunFuel_rem_queriesWithin game hkind_lt A Q R.handlePost Reach2 nQ hPost
        dflt (cont (Cd.rdec t v.1)) q₂ rem v.2 (hrRes v ho) (hFitK _) (hremK _)
      exact GuardedQueriesWithin.bind hqPost.1 (n₂ := 0) fun q hq =>
        let ⟨rem', hR'⟩ := hqPost.2 q hq
        hFin rem' q.2 q.1 hR'

private theorem allGameQueries_of_fit {S : Setup} {n : ℕ}
    {oa : OracleComp (unifSpec + authSpec S) Bool} (hFit : AllGameQueriesFit n oa) :
    AllGameQueries (fun t => ((authGame S).encQ t).length ≤ n) oa :=
  allGameQueries_mono' (fun _ h => h) oa hFit

end RemQueriesWithin

/-! ## §2. `KernelSim2Q` Closer (`auCpaM5_kernelSim2Q_closed`) -/

section KernelSim2QClose

set_option linter.style.haveILetI false in
set_option linter.constructorNameAsVariable false in
/-- **Closed Audit-M5 `Auth.cpa` 2-stage `KernelSim2Q` simulation** for `authM5CpaRed S b w n`
under `UnboundedAuthSide S b w n`. -/
theorem auCpaM5_kernelSim2Q_closed (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n)
    (A : BoundedAdv (AuthAdversary S) b) (hFit : AllGameQueriesFit n A.1.run) :
    KernelSim2Q (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w (hw0Of64 hs.1.1))
      (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
      (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
      (canonAuthPrimR2 tightWidths (aeadCpaM5_1KeyKindProgH S b))
      (fun c? => ((cpaWire (authGame S)).cIn₂.encode c?).length ≤ authNIO n)
      (cpaWire (authGame S)) (authM5CpaRed S b w n) w b.q_total A.1.run () := by
  have hw64 := hs.1.1
  have hw0 := hw0Of64 hw64
  let hSide := AuIntSide.of_unboundedAuthSide hs
  let D := auCpaM5DynReach S b hs
  let nIO := authNIO n
  let Hm := auCpaM5Hm S b n
  let R := canonAuCpaM5R2 S b w hw0
  let rc := canonAuCpaM5NatRC2 S b hw64 n
  let ks := authM5CpaKs S b n
  let YOK : Option Bytes → Prop := fun c? => ((cpaWire (authGame S)).cIn₂.encode c?).length ≤ nIO
  rw [authM5CpaRed_of_ge64 S b hw64 n, authM5CpaTrans_eq_arm2T S b hw64 n hw0]
  have hTF := authM5CpaTrans_fields_eq_arm2T S b hw64 n hw0
  have hA_eq := auCpaAns_eq_nativeAnsAG w hw0
  have hx1 : ((cpaWire (authGame S)).cIn₁.encode ()).length ≤ nIO := by
    have : ((cpaWire (authGame S)).cIn₁.encode ()).length = 0 := rfl; omega
  have hFitG := allGameQueries_of_fit hFit
  have hrem0 := authAdv_isGameKindB_bounds A
  let Inv₁ : ℕ → (Fin 2 → ℕ) → RAMSnapshot numRegs → R.σ.denote → Prop :=
    fun _ rem snap s =>
      NatInvAt w sEnc (pqCanonHB w nIO) (auCpaM5Hp1 S b w hw0 n (c0Of b rem) (c1Of b rem)) Hm R.σ
        snap s
  let Reach₁ : ℕ → (Fin 2 → ℕ) → R.σ.denote → Prop :=
    fun _ rem s =>
      (∀ j : Fin 2, rem j ≤ authKindCounts b j) ∧ D.Reach2 (c0Of b rem) (c1Of b rem) s
  let InvD : Bool → RAMSnapshot numRegs → R.σ.denote → Prop :=
    fun _ snap s =>
      ∃ c0 c1, c0 ≤ authKindCounts b 0 ∧ c1 ≤ authKindCounts b 1 ∧
        NatInvAt w sEnc (pqCanonHB w nIO) (auCpaM5HpCD S b w hw0 n c0 c1) Hm R.σ snap s ∧
        D.Reach2 c0 c1 s
  let ReachD : Bool → R.σ.denote → Prop := fun _ s =>
    ∃ rem : Fin 2 → ℕ, (∀ j : Fin 2, rem j ≤ authKindCounts b j) ∧
      D.Reach2 (c0Of b rem) (c1Of b rem) s
  let InvP : (Fin 2 → ℕ) → AuthQuery S → RAMSnapshot numRegs → R.π.denote → R.σ.denote → Prop :=
    fun rem _ snap pv s =>
      NatInvAt w sEnc (pqCanonHB w nIO) (auCpaM5Hp1 S b w hw0 n (c0Of b rem) (c1Of b rem)) Hm
        (.prod R.π R.σ) snap (pv, s)
  let ReachP : (Fin 2 → ℕ) → AuthQuery S → R.π.denote → R.σ.denote → Prop :=
    fun rem _ pv s =>
      (∀ j : Fin 2, rem j ≤ authKindCounts b j) ∧ 0 < c0Of b rem ∧
        D.PayOK (c0Of b rem - 1) (c1Of b rem) pv ∧ D.Reach2 (c0Of b rem - 1) (c1Of b rem) s
  let Inv₂ : Option Bytes → ℕ → (Fin 2 → ℕ) → RAMSnapshot numRegs → R.σ.denote → Prop :=
    fun y _ rem snap s =>
      YOK y ∧
        NatInvAt w sEnc (pqCanonHB w nIO) (auCpaM5Hp2 S b w hw0 n (c0Of b rem) (c1Of b rem)) Hm R.σ
          snap s
  let Reach₂ : Option Bytes → ℕ → (Fin 2 → ℕ) → R.σ.denote → Prop :=
    fun _ _ rem s =>
      (∀ j : Fin 2, rem j ≤ authKindCounts b j) ∧ D.Reach2 (c0Of b rem) (c1Of b rem) s
  have hQInit : GuardedQueriesWithin (auCpaJ w hw0) (auCpaAns w hw0)
      (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) (fun _ => 0) 0 (wireEval R.init (.cons () .nil)) :=
    wireEval_queriesWithin_zero _ _ _ _ D.qBareInit
  have hQCD : ∀ rem s bOut,
      ((∀ j : Fin 2, rem j ≤ authKindCounts b j) ∧ D.Reach2 (c0Of b rem) (c1Of b rem) s) →
      GuardedQueriesWithin (auCpaJ w hw0) (auCpaAns w hw0)
        (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) (fun _ => 0) 0
        (wireEval R.chDone (.cons s (.cons bOut .nil))) := fun rem s bOut ⟨_, hR⟩ =>
    wireEval_queriesWithin_zero _ _ _ _
      (D.qBareChDone bOut (Nat.sub_le _ _) (Nat.sub_le _ _)
        (c01_sum_le b _ _ (Nat.sub_le _ _) (Nat.sub_le _ _)) hR)
  have hQFin : ∀ y, YOK y → ∀ rem s bOut,
      ((∀ j : Fin 2, rem j ≤ authKindCounts b j) ∧ D.Reach2 (c0Of b rem) (c1Of b rem) s) →
      GuardedQueriesWithin (auCpaJ w hw0) (auCpaAns w hw0)
        (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) (fun _ => 0) 0
        (wireEval R.finish (.cons s (.cons bOut (.cons y .nil)))) := fun y hy rem s bOut ⟨_, hR⟩ =>
    wireEval_queriesWithin_zero _ _ _ _
      (D.qBareFin bOut y (Nat.sub_le _ _) (Nat.sub_le _ _)
        (c01_sum_le b _ _ (Nat.sub_le _ _) (Nat.sub_le _ _)) hy hR)
  exact kernelSim2Q_withKindFuels2_coupKR
    (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w hw0)
    (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
    (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
    (canonAuthPrimR2 tightWidths (aeadCpaM5_1KeyKindProgH S b))
    R (canonAuCpaM5R2_eq_reSamp S b w hw0)
    YOK (cpaWire (authGame S)) (n := n) (authKindCounts b)
    (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
    rc ks ks (authGame_kind_lt_two S)
    Inv₁ Reach₁ InvD ReachD InvP ReachP Inv₂ Reach₂ A.1.run ()
    (by
      refine phaseOKG_congr_pt hw0 hTF.initP hTF.tInit ?_
      have h0 : c0Of b (authKindCounts b) = 0 := Nat.sub_self _
      have h1 : c1Of b (authKindCounts b) = 0 := Nat.sub_self _
      dsimp only [Inv₁]; rw [h0, h1]
      exact (auCpaM5_init_core hSide D () hx1).1)
    (fun v hv => by
      rw [hA_eq] at hv
      have h0 : c0Of b (authKindCounts b) = 0 := Nat.sub_self _
      have h1 : c1Of b (authKindCounts b) = 0 := Nat.sub_self _
      dsimp only [Reach₁]; rw [h0, h1]
      exact ⟨fun _ => le_rfl, D.reachInit v hv⟩)
    (fun k rem snap s t kk hk hr hlen hI ⟨hrem, hR₁⟩ => by
      letI := (auCpaWS w hw0).domCodec; letI := (auCpaWS w hw0).pairCodec
      refine phaseOKG_congr_pt hw0 hTF.handlePreP
        (congrArg₂ (fun x y => stepFuel w x y (authGame S) t) hTF.tPre hTF.tPreK) ?_
      obtain ⟨hc0, hc1, hsum, hk0, hk1⟩ := c01_kind_bounds b rem hrem hk hr
      have hupd := c01_update_eq b rem hrem hk hr
      have hP := (auCpaM5_pre_core hSide le_rfl D snap s t hc0 hc1 hsum hk0 hk1 hlen hI hR₁).1
      exact phaseOKG_rel_mono
        (preRel_mono R t (authGame S) (cpaWire (authGame S)).cCh
          (fun _ _ hi => by dsimp only [Inv₁]; rw [hupd.1, hupd.2.1]; exact hi)
          (fun _ _ _ hi => by dsimp only [InvP]; rw [hupd.1, hupd.2.1]; exact hi)) hP)
    (fun k rem s t kk hk hr hlen ⟨hrem, hR₁⟩ v hv => by
      rw [hA_eq] at hv
      obtain ⟨hc0, hc1, hsum, hk0, hk1⟩ := c01_kind_bounds b rem hrem hk hr
      have hupd := c01_update_eq b rem hrem hk hr
      have hPre := D.reachPre hc0 hc1 hsum hk0 hk1 hlen hR₁ v hv
      rcases v with ⟨r, s'⟩ | ⟨c, pv, s'⟩
      · refine ⟨hupd.2.2, ?_⟩
        rw [hupd.1, hupd.2.1]
        split_ifs with h0
        · simpa only [h0, ↓reduceIte] using hPre.1
        · simpa only [h0, ↓reduceIte] using hPre.1
      · have h0 : (authGame S).kind t = 0 := hPre.1
        have hc0' : c0Of b (Function.update rem kk (rem kk - 1)) = c0Of b rem + 1 := by
          rw [hupd.1]; simp only [h0, ↓reduceIte]
        have hc1' : c1Of b (Function.update rem kk (rem kk - 1)) = c1Of b rem := by
          rw [hupd.2.1]; simp only [h0, ↓reduceIte]
        refine ⟨hupd.2.2, by omega, ?_, ?_⟩
        · rw [hc0', Nat.add_sub_cancel, hc1']; exact hPre.2.2.1
        · rw [hc0', Nat.add_sub_cancel, hc1']; exact hPre.2.2.2)
    (fun k rem snap s bb hI ⟨hrem, hR₁⟩ => by
      letI := (auCpaWS w hw0).domCodec; letI := (auCpaWS w hw0).pairCodec
      refine phaseOKG_congr_pt hw0 hTF.chDoneP hTF.tCD ?_
      have hc0 : c0Of b rem ≤ authKindCounts b 0 := Nat.sub_le _ _
      have hc1 : c1Of b rem ≤ authKindCounts b 1 := Nat.sub_le _ _
      have hC := (auCpaM5_cd_core hSide D hc0 hc1 (c01_sum_le b _ _ hc0 hc1) snap s bb hI hR₁).1
      exact phaseOKG_rel_mono (fun _ _ ⟨hd, hi⟩ => ⟨hd, c0Of b rem, c1Of b rem, hc0, hc1, hi, hR₁⟩) hC)
    (fun _ rem _ _ hR₁ _ _ => ⟨rem, hR₁⟩)
    (fun bb snap s ⟨c0, c1, hc0, hc1, hI, hRD⟩ _ y hy => by
      refine phaseOKG_congr_pt hw0 hTF.finishP hTF.tFin ?_
      exact (auCpaM5_fin_core hSide D hc0 hc1 (c01_sum_le b _ _ hc0 hc1)
        (auCpaM5Hp_le_hm (hw0 := hw0) hSide hc0 hc1).1 snap s bb y hy hI hRD).1)
    (fun rem t snap pv s hI ⟨hrem, hc0pos, hpay, hRP⟩ y hy => by
      letI := (auCpaWS w hw0).domCodec; letI := (auCpaWS w hw0).pairCodec
      refine phaseOKG_congr_pt hw0 hTF.resumeP hTF.tRes ?_
      have hc0' : c0Of b rem - 1 < authKindCounts b 0 := by
        have := Nat.sub_le (authKindCounts b 0) (rem 0); dsimp only [c0Of] at hc0pos ⊢; omega
      have hc1 : c1Of b rem ≤ authKindCounts b 1 := Nat.sub_le _ _
      have hI' : NatInvAt w sEnc (pqCanonHB w nIO)
          (auCpaM5Hp1 S b w hw0 n (c0Of b rem - 1 + 1) (c1Of b rem)) Hm (.prod R.π R.σ) snap (pv, s) := by
        rw [Nat.sub_add_cancel hc0pos]; exact hI
      have hRes := (auCpaM5_res_core hSide D hc0' hc1 (c01_sum_lt_of_lt0 b _ _ hc0' hc1)
        t snap pv s y hy hI' hRP hpay).1
      exact phaseOKG_rel_mono (fun _ _ ⟨hd, hi⟩ =>
        ⟨hd, hy, by rwa [Nat.sub_add_cancel hc0pos] at hi⟩) hRes)
    (fun rem t pv s ⟨hrem, hc0pos, hpay, hRP⟩ y hy v hv => by
      rw [hA_eq] at hv
      have hc0' : c0Of b rem - 1 < authKindCounts b 0 := by
        have := Nat.sub_le (authKindCounts b 0) (rem 0); dsimp only [c0Of] at hc0pos ⊢; omega
      have hc1 : c1Of b rem ≤ authKindCounts b 1 := Nat.sub_le _ _
      have hR := (D.reachResume y hc0' hc1 (c01_sum_lt_of_lt0 b _ _ hc0' hc1) hy hRP hpay v hv).1
      rw [Nat.sub_add_cancel hc0pos] at hR
      exact ⟨hrem, hR⟩)
    (fun y k rem snap s t kk hk hr hlen ⟨hy, hI⟩ ⟨hrem, hR₂⟩ => by
      letI := (auCpaWS w hw0).domCodec; letI := (auCpaWS w hw0).pairCodec
      refine phaseOKG_congr_pt hw0 hTF.handlePostP
        (congrArg₂ (fun x y => stepFuel w x y (authGame S) t) hTF.tPost hTF.tPostK) ?_
      obtain ⟨hc0, hc1, hsum, hk0, hk1⟩ := c01_kind_bounds b rem hrem hk hr
      have hupd := c01_update_eq b rem hrem hk hr
      have hPost := (auCpaM5_post_core hSide le_rfl D snap s t hc0 hc1 hsum hk0 hk1 hlen hI hR₂).1
      exact phaseOKG_rel_mono
        (fun _ _ ⟨hd, hi⟩ => ⟨hd, hy, by rw [hupd.1, hupd.2.1]; exact hi⟩) hPost)
    (fun _ k rem s t kk hk hr hlen ⟨hrem, hR₂⟩ v hv => by
      rw [hA_eq] at hv
      obtain ⟨hc0, hc1, hsum, hk0, hk1⟩ := c01_kind_bounds b rem hrem hk hr
      have hupd := c01_update_eq b rem hrem hk hr
      have hPost := (D.reachPost hc0 hc1 hsum hk0 hk1 hlen hR₂ v hv).1
      refine ⟨hupd.2.2, ?_⟩
      rw [hupd.1, hupd.2.1]
      split_ifs with h0
      · simpa only [h0, ↓reduceIte] using hPost
      · simpa only [h0, ↓reduceIte] using hPost)
    (fun y k rem snap s ⟨hy, hI⟩ ⟨hrem, hR₂⟩ bb => by
      refine phaseOKG_congr_pt hw0 hTF.finishP hTF.tFin ?_
      have hc0 : c0Of b rem ≤ authKindCounts b 0 := Nat.sub_le _ _
      have hc1 : c1Of b rem ≤ authKindCounts b 1 := Nat.sub_le _ _
      exact (auCpaM5_fin_core hSide D hc0 hc1 (c01_sum_le b _ _ hc0 hc1)
        (auCpaM5Hp_le_hm (hw0 := hw0) hSide hc0 hc1).2 snap s bb y hy hI hR₂).1)
    hFitG hrem0
    (by
      rw [hA_eq]
      exact (wireEval1_rem_queriesWithin (authGame S) (authGame_kind_lt_two S)
        (auCpaAns w hw0) (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) R
        (fun rem s => (∀ j : Fin 2, rem j ≤ authKindCounts b j) ∧ D.Reach2 (c0Of b rem) (c1Of b rem) s)
        (fun rem pv s => (∀ j : Fin 2, rem j ≤ authKindCounts b j) ∧ 0 < c0Of b rem ∧
          D.PayOK (c0Of b rem - 1) (c1Of b rem) pv ∧ D.Reach2 (c0Of b rem - 1) (c1Of b rem) s)
        b.q_total n (authKindCounts b) ()
        ⟨hQInit, fun v hv => by
          have h0 : c0Of b (authKindCounts b) = 0 := Nat.sub_self _
          have h1 : c1Of b (authKindCounts b) = 0 := Nat.sub_self _
          rw [h0, h1]; exact ⟨fun _ => le_rfl, D.reachInit v hv⟩⟩
        (fun rem s t kk hk hr hlen ⟨hrem, hR₁⟩ => by
          obtain ⟨hc0, hc1, hsum, hk0, hk1⟩ := c01_kind_bounds b rem hrem hk hr
          have hupd := c01_update_eq b rem hrem hk hr
          refine ⟨wireEval_queriesWithin_zero _ _ _ _ (D.qBarePre hc0 hc1 hsum hk0 hk1 hlen hR₁),
            fun v hv => ?_⟩
          have hPre := D.reachPre hc0 hc1 hsum hk0 hk1 hlen hR₁ v hv
          rcases v with ⟨r, s'⟩ | ⟨c, pv, s'⟩
          · refine ⟨hupd.2.2, ?_⟩
            rw [hupd.1, hupd.2.1]; split_ifs with h0
            · simpa only [h0, ↓reduceIte] using hPre.1
            · simpa only [h0, ↓reduceIte] using hPre.1
          · have h0 : (authGame S).kind t = 0 := hPre.1
            have hc0' : c0Of b (Function.update rem kk (rem kk - 1)) = c0Of b rem + 1 := by
              rw [hupd.1]; simp only [h0, ↓reduceIte]
            have hc1' : c1Of b (Function.update rem kk (rem kk - 1)) = c1Of b rem := by
              rw [hupd.2.1]; simp only [h0, ↓reduceIte]
            refine ⟨hupd.2.2, by omega, ?_, ?_⟩
            · rw [hc0', Nat.add_sub_cancel, hc1']; exact hPre.2.2.1
            · rw [hc0', Nat.add_sub_cancel, hc1']; exact hPre.2.2.2)
        hQCD (cpaWire (authGame S)).cAOut.defaultVal A.1.run hFitG hrem0).1)
    (fun mid m hm y hy => by
      rw [hA_eq]
      refine wireEval2_rem_queriesWithin (authGame S) (authGame_kind_lt_two S)
        (auCpaAns w hw0) (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) R
        (fun rem s => (∀ j : Fin 2, rem j ≤ authKindCounts b j) ∧ D.Reach2 (c0Of b rem) (c1Of b rem) s)
        (fun rem pv s => (∀ j : Fin 2, rem j ≤ authKindCounts b j) ∧ 0 < c0Of b rem ∧
          D.PayOK (c0Of b rem - 1) (c1Of b rem) pv ∧ D.Reach2 (c0Of b rem - 1) (c1Of b rem) s)
        b.q_total n y (cpaWire (authGame S)).cAOut.defaultVal
        (fun rem pv s ⟨hrem, hc0pos, hpay, hRP⟩ => by
          have hc0' : c0Of b rem - 1 < authKindCounts b 0 := by
            have := Nat.sub_le (authKindCounts b 0) (rem 0); dsimp only [c0Of] at hc0pos ⊢; omega
          have hc1 : c1Of b rem ≤ authKindCounts b 1 := Nat.sub_le _ _
          exact ⟨wireEval_queriesWithin_zero _ _ _ _
              (D.qBareResume y hc0' hc1 (c01_sum_lt_of_lt0 b _ _ hc0' hc1) hy hRP hpay),
            fun v hv => by
              have hR := (D.reachResume y hc0' hc1 (c01_sum_lt_of_lt0 b _ _ hc0' hc1) hy hRP hpay v hv).1
              rw [Nat.sub_add_cancel hc0pos] at hR; exact ⟨hrem, hR⟩⟩)
        (fun rem s t kk hk hr hlen ⟨hrem, hR₂⟩ => by
          obtain ⟨hc0, hc1, hsum, hk0, hk1⟩ := c01_kind_bounds b rem hrem hk hr
          have hupd := c01_update_eq b rem hrem hk hr
          refine ⟨wireEval_queriesWithin_zero _ _ _ _ (D.qBarePost hc0 hc1 hsum hk0 hk1 hlen hR₂),
            fun v hv => ?_⟩
          have hPost := (D.reachPost hc0 hc1 hsum hk0 hk1 hlen hR₂ v hv).1
          refine ⟨hupd.2.2, ?_⟩
          rw [hupd.1, hupd.2.1]; split_ifs with h0
          · simpa only [h0, ↓reduceIte] using hPost
          · simpa only [h0, ↓reduceIte] using hPost)
        (hQFin y hy) m ?_
      cases mid <;> cases m
      · exact hm.2.2
      · exact False.elim hm
      · exact False.elim hm
      · obtain ⟨rfl, hEqK, _, rem, ⟨_, hRP⟩, hFitK, hremK⟩ := hm
        cases eq_of_heq hEqK
        exact ⟨rem, hRP, hFitK, hremK⟩)

end KernelSim2QClose

/-! ## §3. 2-Stage `Arm2ChainHonest` Closer (`auCpaM5_chainHonest_closed`) -/

section ChainHonestClose

private theorem cpaWire_cAIn_decode (S : Setup) (bs : List Bool) :
    ∃ a tail, (cpaWire (authGame S)).cAIn.decode bs = some (a, tail) :=
  ⟨(), bs, rfl⟩

set_option linter.style.haveILetI false in
private theorem auCpa_short_sub_gsupp {w Q : ℕ} (hw : 0 < w)
    {α : Type} {oa : OracleComp (unifSpec + wireSpec (auCpaJ w hw)) α}
    (hGQ : GuardedQueriesWithin (auCpaJ w hw) (auCpaShortAns w hw) AuCpaShortDom0 (fun _ => 1) Q oa)
    {v : α}
    (hvW :
      letI := (auCpaWS w hw).domCodec
      letI := (auCpaWS w hw).pairCodec
      v ∈ supportWhere
        (ShortAnsAt (wireSpec (auCpaJ w hw)) (pqPrimAnsBudget ∘ (auCpaWS w hw).wireIso.toQ)) oa) :
    v ∈ gsupp (auCpaJ w hw) (auCpaShortAns w hw) oa := by
  letI : BitCodec (wireSpec (auCpaJ w hw)).Domain := (auCpaWS w hw).domCodec
  letI : BitCodec (Σ g : (auCpaJ w hw).Tag, ((auCpaJ w hw).dom g).denote) := (auCpaWS w hw).domCodec
  letI : BitCodec (Σ q : (wireSpec (auCpaJ w hw)).Domain, (wireSpec (auCpaJ w hw)).Range q) :=
    (auCpaWS w hw).pairCodec
  letI : BitCodec (Σ q : (Σ g : (auCpaJ w hw).Tag, ((auCpaJ w hw).dom g).denote),
    (wireSpec (auCpaJ w hw)).Range q) := (auCpaWS w hw).pairCodec
  have hPA := auCpa_shortAnsAt_to_auCpaAns w hw
  have hvA := supportWhere_sub_ans_of_guardedQueriesWithin (auCpaShortAns w hw) AuCpaShortDom0
    (fun _ => 1) hGQ
    (ShortAnsAt (wireSpec (auCpaJ w hw)) (pqPrimAnsBudget ∘ (auCpaWS w hw).wireIso.toQ))
    (fun g x y hq hp => ⟨hp, hPA g x y hq hp⟩) hvW
  exact supportWhere_sub_gsupp (I₁ := auCpaJ w hw) (auCpaShortAns w hw) oa hvA

set_option linter.style.haveILetI false in
private theorem auCpa_honest_sub_short_gsupp {w Q : ℕ} (hw : 0 < w)
    {α : Type} {oa : OracleComp (unifSpec + wireSpec (auCpaJ w hw)) α}
    (hGQ : GuardedQueriesWithin (auCpaJ w hw) (auCpaShortAns w hw) AuCpaShortDom0 (fun _ => 1) Q oa)
    {v : α}
    (hvW :
      letI := (auCpaWS w hw).domCodec
      letI := (auCpaWS w hw).pairCodec
      let e := (auCpaWS w hw).wireIso
      v ∈ supportWhere (fun q y => ∃ a, PrimAnsHonest (e.toQ q) a ∧ e.ansBack q a = y) oa) :
    v ∈ gsupp (auCpaJ w hw) (auCpaShortAns w hw) oa := by
  letI : BitCodec (wireSpec (auCpaJ w hw)).Domain := (auCpaWS w hw).domCodec
  letI : BitCodec (Σ g : (auCpaJ w hw).Tag, ((auCpaJ w hw).dom g).denote) := (auCpaWS w hw).domCodec
  letI : BitCodec (Σ q : (wireSpec (auCpaJ w hw)).Domain, (wireSpec (auCpaJ w hw)).Range q) :=
    (auCpaWS w hw).pairCodec
  letI : BitCodec (Σ q : (Σ g : (auCpaJ w hw).Tag, ((auCpaJ w hw).dom g).denote),
    (wireSpec (auCpaJ w hw)).Range q) := (auCpaWS w hw).pairCodec
  let e := (auCpaWS w hw).wireIso
  have hvS : v ∈ supportWhere
      (ShortAnsAt (wireSpec (auCpaJ w hw)) (pqPrimAnsBudget ∘ e.toQ)) oa :=
    supportWhere_mono
      (fun q _ ⟨a, ha, haEq⟩ =>
        haEq ▸ (shortAnsAt_wireIso_iff e pqPrimAnsBudget q a).mp (primAnsHonest_shortAnsAt _ a ha))
      oa hvW
  exact auCpa_short_sub_gsupp hw hGQ hvS

set_option linter.style.haveILetI false in
set_option linter.constructorNameAsVariable false in
/-- **Closed Audit-M5 `Auth.cpa` 2-stage `Arm2ChainHonest`** (discharging both worst-case
`chain_halts` and honest-run `honestResp` for `authM5CpaTrans S b hs.1.1 n`). -/
theorem auCpaM5_chainHonest_closed (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) :
    Arm2ChainHonest S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b)
      UnitInHonest CpaIn₂Honest (cpaWire (authGame S)) (authM5CpaTrans S b hs.1.1 n) (cpaChOK n) := by
  have hw := hs.1.1
  let hw0 : 0 < w := hw0Of64 hw
  let hSide := AuIntSide.of_unboundedAuthSide hs
  let D := auCpaM5DynReach S b hs
  letI : BitCodec (wireSpec (auCpaJ w hw0)).Domain := (auCpaWS w hw0).domCodec
  letI : BitCodec (Σ g : (auCpaJ w hw0).Tag, ((auCpaJ w hw0).dom g).denote) :=
    (auCpaWS w hw0).domCodec
  letI : BitCodec (Σ q : (wireSpec (auCpaJ w hw0)).Domain, (wireSpec (auCpaJ w hw0)).Range q) :=
    (auCpaWS w hw0).pairCodec
  letI : BitCodec (Σ q : (Σ g : (auCpaJ w hw0).Tag, ((auCpaJ w hw0).dom g).denote),
    (wireSpec (auCpaJ w hw0)).Range q) := (auCpaWS w hw0).pairCodec
  let e := (auCpaWS w hw0).wireIso
  let q_off := b.q_ro + b.q_roRoot
  let nIO := authNIO n
  let Sp := canonSpace S b q_off nIO
  let Hm := auCpaM5Hm S b n
  let R := canonAuCpaM5R2 S b w hw0
  let Rcpa := authM5CpaTrans S b hw n
  have hPA := auCpa_shortAnsAt_to_auCpaAns w hw0
  have hShortToAns : ∀ {α : Type} {oa : OracleComp (unifSpec + wireSpec (auCpaJ w hw0)) α} {v : α},
      v ∈ gsupp (auCpaJ w hw0) (auCpaShortAns w hw0) oa →
      v ∈ gsupp (auCpaJ w hw0) (auCpaAns w hw0) oa :=
    fun hv => gsupp_mono_ans (I := auCpaJ w hw0) (fun _ _ _ h => h.2) _ hv
  let Inv₁ : (Fin 2 → ℕ) → RAMSnapshot numRegs → R.σ.denote → Prop :=
    fun rem snap s =>
      NatInvAt w sEnc (pqCanonHB w nIO) (auCpaM5Hp1 S b w hw0 n (c0Of b rem) (c1Of b rem)) Hm R.σ
        snap s
  let Reach₁ : (Fin 2 → ℕ) → R.σ.denote → Prop :=
    fun rem s =>
      (∀ j : Fin 2, rem j ≤ authKindCounts b j) ∧ D.Reach2 (c0Of b rem) (c1Of b rem) s
  let InvD : RAMSnapshot numRegs → R.σ.denote → Prop :=
    fun snap s =>
      ∃ c0 c1, c0 ≤ authKindCounts b 0 ∧ c1 ≤ authKindCounts b 1 ∧
        NatInvAt w sEnc (pqCanonHB w nIO) (auCpaM5HpCD S b w hw0 n c0 c1) Hm R.σ snap s ∧
        D.Reach2 c0 c1 s
  let InvP : (Fin 2 → ℕ) → RAMSnapshot numRegs → R.π.denote → R.σ.denote → Prop :=
    fun rem snap pv s =>
      NatInvAt w sEnc (pqCanonHB w nIO) (auCpaM5Hp1 S b w hw0 n (c0Of b rem) (c1Of b rem)) Hm
        (.prod R.π R.σ) snap (pv, s)
  let ReachP : (Fin 2 → ℕ) → R.π.denote → R.σ.denote → Prop :=
    fun rem pv s =>
      (∀ j : Fin 2, rem j ≤ authKindCounts b j) ∧ 0 < c0Of b rem ∧
        D.PayOK (c0Of b rem - 1) (c1Of b rem) pv ∧ D.Reach2 (c0Of b rem - 1) (c1Of b rem) s
  let Inv₂ : Option Bytes → (Fin 2 → ℕ) → RAMSnapshot numRegs → R.σ.denote → Prop :=
    fun y rem snap s =>
      ((cpaWire (authGame S)).cIn₂.encode y).length ≤ nIO ∧
        NatInvAt w sEnc (pqCanonHB w nIO) (auCpaM5Hp2 S b w hw0 n (c0Of b rem) (c1Of b rem)) Hm R.σ
          snap s
  have hGQ_pre : ∀ rem s (t : AuthQuery S) (kk : Fin 2), (authGame S).kind t = kk.val →
      0 < rem kk → ((authGame S).encQ t).length ≤ n → Reach₁ rem s →
      GuardedQueriesWithin (auCpaJ w hw0) (auCpaShortAns w hw0) AuCpaShortDom0 (fun _ => 1)
        (pqCanonQKind S b q_off kk)
        (wireEval R.handlePre (.cons s (.cons ((authCodec S).qenc t) .nil))) := by
    intro rem s t kk hk hrem hlen ⟨hremLe, hR⟩
    obtain ⟨hc0, hc1, hsum, hk0, _⟩ := c01_kind_bounds b rem hremLe hk hrem
    fin_cases kk
    · exact guardedQueriesWithin_of_compQFit_le (auCpaShortAns w hw0) AuCpaShortDom0 _ _
        (canonAuCpaM5R2_handlePre_queries_le S b w hw0)
        (D.qShortPreOn_shortDom (hk0 hk) hc1 hsum hk hlen hR)
    · exact canonAuCpaM5R2_handlePre_kind1_guarded S b w hw0 (auCpaShortAns w hw0)
        AuCpaShortDom0 _ s t hk
  have hGQ_post : ∀ rem s (t : AuthQuery S) (kk : Fin 2), (authGame S).kind t = kk.val →
      0 < rem kk → ((authGame S).encQ t).length ≤ n → Reach₁ rem s →
      GuardedQueriesWithin (auCpaJ w hw0) (auCpaShortAns w hw0) AuCpaShortDom0 (fun _ => 1)
        (pqCanonQKind S b q_off kk)
        (wireEval R.handlePost (.cons s (.cons ((authCodec S).qenc t) .nil))) := by
    intro rem s t kk hk hrem hlen ⟨hremLe, hR⟩
    obtain ⟨hc0, hc1, hsum, hk0, _⟩ := c01_kind_bounds b rem hremLe hk hrem
    fin_cases kk
    · exact guardedQueriesWithin_of_compQFit_le (auCpaShortAns w hw0) AuCpaShortDom0 _ _
        (canonAuCpaM5R2_handlePost_queries_le S b w hw0)
        (D.qShortPostOn_shortDom (hk0 hk) hc1 hsum hk hlen hR)
    · exact canonAuCpaM5R2_handlePost_kind1_guarded S b w hw0 (auCpaShortAns w hw0)
        AuCpaShortDom0 _ s t hk
  -- 1. Worst-case `Arm2PhaseLeaves`
  let L : Arm2PhaseLeaves S b w n nIO q_off (authKindCounts b)
      (pqCanonQFix S b q_off) (pqCanonQFix S b q_off) (pqCanonQFix S b q_off)
      (pqCanonQFix S b q_off) (pqCanonQKind S b q_off) (pqCanonQKind S b q_off)
      (cpaWire (authGame S)) Rcpa (cpaChOK n) :=
    { Good₁ := fun _ rem snap =>
        (∀ a ∈ snap.touched, a < Sp) ∧ ∃ s, Inv₁ rem snap s ∧ Reach₁ rem s
      Done := fun c snap =>
        (∀ a ∈ snap.touched, a < Sp) ∧ ((cpaWire (authGame S)).cAOut.encode c).length ≤ n ∧
          ∃ s, InvD snap s
      Paused := fun rem _ snap =>
        (∀ a ∈ snap.touched, a < Sp) ∧ ∃ pv s, InvP rem snap pv s ∧ ReachP rem pv s
      Good₂ := fun x₂ _ rem snap =>
        (∀ a ∈ snap.touched, a < Sp) ∧ ∃ s, Inv₂ x₂ rem snap s ∧ Reach₁ rem s
      init := fun x₁ hx₁ => by
        cases x₁
        have hGQ := canonAuCpaM5R2_init_guarded S b w hw0 (auCpaShortAns w hw0) ()
        have hCore := auCpaM5_init_core hSide D () hx₁
        exact ramPhaseHaltsAt_of_phaseOKG_short_wireIso e w RAMMacros.none sEnc (auCpaAns w hw0)
          AuCpaShortDom0 Rcpa.initP Rcpa.tInit (pqCanonQFix S b q_off) Sp pqPrimAnsBudget
          (RAMSnapshot.empty numRegs) ((cpaWire (authGame S)).cIn₁.encode ())
          R.init (.cons () .nil) id _ _
          hCore.1 hPA hGQ hCore.2
          (fun out _ v ht hvW _ ⟨_, hrel⟩ => by
            have h0 : c0Of b (authKindCounts b) = 0 := Nat.sub_self _
            have h1 : c1Of b (authKindCounts b) = 0 := Nat.sub_self _
            refine ⟨ht, cpaWire_cAIn_decode S out, ht, v.2, ?_, ?_⟩
            · dsimp only [Inv₁]; rw [h0, h1]; exact hrel
            · dsimp only [Reach₁]; rw [h0, h1]
              exact ⟨fun _ => le_rfl, D.reachInit v (hShortToAns (auCpa_short_sub_gsupp hw0 hGQ hvW))⟩)
      chDone := fun _ rem snap ⟨hT, s, hI, ⟨hremLe, hR⟩⟩ c hc => by
        have hGQ := canonAuCpaM5R2_chDone_guarded S b w hw0 (auCpaShortAns w hw0) s c
        have hc0 : c0Of b rem ≤ authKindCounts b 0 := Nat.sub_le _ _
        have hc1 : c1Of b rem ≤ authKindCounts b 1 := Nat.sub_le _ _
        have hsum := c01_sum_le b _ _ hc0 hc1
        have hCore := auCpaM5_cd_core hSide D hc0 hc1 hsum snap s c hI hR
        exact ramPhaseHaltsAt_of_phaseOKG_short_wireIso_out e w RAMMacros.none sEnc (auCpaAns w hw0)
          AuCpaShortDom0 Rcpa.chDoneP Rcpa.tCD (pqCanonQFix S b q_off) Sp pqPrimAnsBudget
          snap ((cpaWire (authGame S)).cAOut.encode c)
          R.chDone (.cons s (.cons c .nil)) id _
          (fun out => ∃ ch tail, (cpaWire (authGame S)).cCh.decode out = some (ch, tail)) _
          hCore.1 hPA hGQ (hCore.2 hT)
          (fun out _ v ht ⟨ch, tail, hdec⟩ hvW _ ⟨hdOut, hID⟩ => by
            have hEq : ch = v := by
              have h0 : (cpaWire (authGame S)).cCh.decodeOut out = ch := by
                simp only [_root_.MainSecurity.WireCodec.decodeOut, hdec]
              exact h0.symm.trans hdOut
            subst hEq
            have hEmpty : ch = ([], ([], [])) :=
              D.chDoneOut c hc0 hc1 hsum hR ch (hShortToAns (auCpa_short_sub_gsupp hw0 hGQ hvW))
            have hchOK : cpaChOK n ch := by rw [hEmpty]; exact ⟨Nat.zero_le n, Nat.zero_le n⟩
            exact ⟨ht, ⟨ch, tail, hdec, hchOK⟩, ht, hc, s, c0Of b rem, c1Of b rem, hc0, hc1, hID, hR⟩)
      done := fun c snap ⟨hT, hc, s, c0, c1, hc0, hc1, hI, hR⟩ x₂ hx₂ => by
        have hCore := auCpaM5_fin_core hSide D hc0 hc1 (c01_sum_le b _ _ hc0 hc1)
          (auCpaM5Hp_le_hm (hw0 := hw0) hSide hc0 hc1).1 snap s c x₂ hx₂ hI hR
        exact ramPhaseHaltsAt_of_phaseOKG_short_wireIso_out e w RAMMacros.none sEnc (auCpaAns w hw0)
          AuCpaShortDom0 Rcpa.finishP Rcpa.tFin (pqCanonQFix S b q_off) Sp pqPrimAnsBudget
          snap ((cpaWire (authGame S)).cAOut.encode c ++ (cpaWire (authGame S)).cIn₂.encode x₂)
          R.finish (.cons s (.cons c (.cons x₂ .nil))) id _
          (fun out => ∃ o' tail, (cpaWire (authGame S)).cOut.decode out = some (o', tail)) _
          hCore.1 hPA (canonAuCpaM5R2_finish_guarded S b w hw0 (auCpaShortAns w hw0) s c x₂)
          (hCore.2 hT)
          (fun _ _ _ ht hx _ _ _ => ⟨ht, hx⟩)
      pre := fun _ rem snap ⟨hT, s, hI, ⟨hremLe, hR⟩⟩ t kk hk hrem hlen => by
        have hGQ := hGQ_pre rem s t kk hk hrem hlen ⟨hremLe, hR⟩
        obtain ⟨hc0, hc1, hsum, hk0, hk1⟩ := c01_kind_bounds b rem hremLe hk hrem
        have hupd := c01_update_eq b rem hremLe hk hrem
        have hCore := auCpaM5_pre_core hSide le_rfl D snap s t hc0 hc1 hsum hk0 hk1 hlen hI hR
        exact ramPhaseHaltsAt_of_phaseOKG_short_wireIso_out e w RAMMacros.none sEnc (auCpaAns w hw0)
          AuCpaShortDom0 Rcpa.handlePreP (stepFuel w Rcpa.tPre Rcpa.tPreK (authGame S) t)
          (pqCanonQKind S b q_off kk) Sp pqPrimAnsBudget
          snap ((authGame S).encQ t)
          R.handlePre (.cons s (.cons ((authCodec S).qenc t) .nil)) id _
          (AuCpaPreOut S t) _
          hCore.1 hPA hGQ (hCore.2 hT)
          (fun out _ v ht hx hvW _ hrel => by
            refine ⟨ht, ?_⟩
            have hvAns := hShortToAns (auCpa_short_sub_gsupp hw0 hGQ hvW)
            have hPre := D.reachPre hc0 hc1 hsum hk0 hk1 hlen hR v hvAns
            rcases v with ⟨_, s₁⟩ | ⟨ch0, pv, s₁⟩
            · obtain ⟨resp, hout, _, hI₁⟩ := hrel
              have hout' : out = false :: resp := hout; subst hout'
              refine ⟨hx, ht, s₁, ?_, hupd.2.2, ?_⟩
              · dsimp only [Inv₁]; rw [hupd.1, hupd.2.1]; exact hI₁
              · rw [hupd.1, hupd.2.1]; split_ifs with h0
                · simpa only [h0, ↓reduceIte] using hPre.1
                · simpa only [h0, ↓reduceIte] using hPre.1
            · obtain ⟨chBits, hout, hdOut, hIP⟩ := hrel
              have hout' : out = true :: chBits := hout; subst hout'
              obtain ⟨ch, tail, hdec⟩ := hx
              have hEq : ch = ch0 := by
                have h0 : (cpaWire (authGame S)).cCh.decodeOut chBits = ch := by
                  simp only [_root_.MainSecurity.WireCodec.decodeOut, hdec]
                exact h0.symm.trans hdOut
              subst hEq
              have hR_cpa : Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaReach.CpaM5Reach2
                  S b n (c0Of b rem) (c1Of b rem) s := by
                have hEq := congrFun (congrFun (congrFun (auCpaM5DynReach_reach2 S b hs) (c0Of b rem)) (c1Of b rem)) s
                exact hEq ▸ hR
              have hchOK : cpaChOK n ch :=
                canonAuCpaM5_pre_chOK hSide le_rfl hs.2.2.1 hsum hlen hR_cpa hvAns
              have h0 : (authGame S).kind t = 0 := hPre.1
              have hc0' : c0Of b (Function.update rem kk (rem kk - 1)) = c0Of b rem + 1 := by
                rw [hupd.1]; simp only [h0, ↓reduceIte]
              have hc1' : c1Of b (Function.update rem kk (rem kk - 1)) = c1Of b rem := by
                rw [hupd.2.1]; simp only [h0, ↓reduceIte]
              refine ⟨⟨ch, tail, hdec, hchOK⟩, ht, pv, s₁, ?_, hupd.2.2, by omega, ?_, ?_⟩
              · dsimp only [InvP]; rw [hupd.1, hupd.2.1]; exact hIP
              · rw [hc0', Nat.add_sub_cancel, hc1']; exact hPre.2.2.1
              · rw [hc0', Nat.add_sub_cancel, hc1']; exact hPre.2.2.2)
      res := fun rem t snap ⟨hT, pv, s, hI, ⟨hremLe, hc0pos, hpay, hRP⟩⟩ x₂ hx₂ => by
        have hGQ := canonAuCpaM5R2_resume_guarded S b w hw0 (auCpaShortAns w hw0) s pv x₂
        have hc0' : c0Of b rem - 1 < authKindCounts b 0 := by
          have := Nat.sub_le (authKindCounts b 0) (rem 0); dsimp only [c0Of] at hc0pos ⊢; omega
        have hc1 : c1Of b rem ≤ authKindCounts b 1 := Nat.sub_le _ _
        have hsum := c01_sum_lt_of_lt0 b _ _ hc0' hc1
        have hI' : NatInvAt w sEnc (pqCanonHB w nIO)
            (auCpaM5Hp1 S b w hw0 n (c0Of b rem - 1 + 1) (c1Of b rem)) Hm (.prod R.π R.σ) snap (pv, s) := by
          rw [Nat.sub_add_cancel hc0pos]; exact hI
        have hCore := auCpaM5_res_core hSide D hc0' hc1 hsum t snap pv s x₂ hx₂ hI' hRP hpay
        exact ramPhaseHaltsAt_of_phaseOKG_short_wireIso_out e w RAMMacros.none sEnc (auCpaAns w hw0)
          AuCpaShortDom0 Rcpa.resumeP Rcpa.tRes (pqCanonQFix S b q_off) Sp pqPrimAnsBudget
          snap ((cpaWire (authGame S)).cIn₂.encode x₂)
          R.resume (.cons s (.cons pv (.cons x₂ .nil))) (fun p => ((authCodec S).rdec t p.1, p.2)) _
          (fun out => out = BitCodec.encode ((authGame S).decR t out)) _
          hCore.1 hPA hGQ (hCore.2 hT)
          (fun _ _ v ht hx hvW _ ⟨_, hI₂⟩ => by
            have hRes := (D.reachResume x₂ hc0' hc1 hsum hx₂ hRP hpay v
              (hShortToAns (auCpa_short_sub_gsupp hw0 hGQ hvW))).1
            rw [Nat.sub_add_cancel hc0pos] at hRes
            exact ⟨ht, hx, ht, v.2, ⟨hx₂, by rwa [Nat.sub_add_cancel hc0pos] at hI₂⟩,
              hremLe, hRes⟩)
      postFin := fun x₂ _ rem snap ⟨hT, s, ⟨hx₂, hI⟩, ⟨_, hR⟩⟩ c _ => by
        have hc0 : c0Of b rem ≤ authKindCounts b 0 := Nat.sub_le _ _
        have hc1 : c1Of b rem ≤ authKindCounts b 1 := Nat.sub_le _ _
        have hCore := auCpaM5_fin_core hSide D hc0 hc1 (c01_sum_le b _ _ hc0 hc1)
          (auCpaM5Hp_le_hm (hw0 := hw0) hSide hc0 hc1).2 snap s c x₂ hx₂ hI hR
        exact ramPhaseHaltsAt_of_phaseOKG_short_wireIso_out e w RAMMacros.none sEnc (auCpaAns w hw0)
          AuCpaShortDom0 Rcpa.finishP Rcpa.tFin (pqCanonQFix S b q_off) Sp pqPrimAnsBudget
          snap ((cpaWire (authGame S)).cAOut.encode c ++ (cpaWire (authGame S)).cIn₂.encode x₂)
          R.finish (.cons s (.cons c (.cons x₂ .nil))) id _
          (fun out => ∃ o' tail, (cpaWire (authGame S)).cOut.decode out = some (o', tail)) _
          hCore.1 hPA (canonAuCpaM5R2_finish_guarded S b w hw0 (auCpaShortAns w hw0) s c x₂)
          (hCore.2 hT)
          (fun _ _ _ ht hx _ _ _ => ⟨ht, hx⟩)
      postStep := fun x₂ _ rem snap ⟨hT, s, ⟨hx₂, hI⟩, ⟨hremLe, hR⟩⟩ t kk hk hrem hlen => by
        have hGQ := hGQ_post rem s t kk hk hrem hlen ⟨hremLe, hR⟩
        obtain ⟨hc0, hc1, hsum, hk0, hk1⟩ := c01_kind_bounds b rem hremLe hk hrem
        have hupd := c01_update_eq b rem hremLe hk hrem
        have hCore := auCpaM5_post_core hSide le_rfl D snap s t hc0 hc1 hsum hk0 hk1 hlen hI hR
        exact ramPhaseHaltsAt_of_phaseOKG_short_wireIso_out e w RAMMacros.none sEnc (auCpaAns w hw0)
          AuCpaShortDom0 Rcpa.handlePostP (stepFuel w Rcpa.tPost Rcpa.tPostK (authGame S) t)
          (pqCanonQKind S b q_off kk) Sp pqPrimAnsBudget
          snap ((authGame S).encQ t)
          R.handlePost (.cons s (.cons ((authCodec S).qenc t) .nil)) (fun p => ((authCodec S).rdec t p.1, p.2)) _
          (fun out => out = BitCodec.encode ((authGame S).decR t out)) _
          hCore.1 hPA hGQ (hCore.2 hT)
          (fun _ _ v ht hx hvW _ ⟨_, hI'⟩ => by
            have hPost := (D.reachPost hc0 hc1 hsum hk0 hk1 hlen hR v
              (hShortToAns (auCpa_short_sub_gsupp hw0 hGQ hvW))).1
            refine ⟨ht, hx, ht, v.2, ⟨hx₂, by rw [hupd.1, hupd.2.1]; exact hI'⟩,
              hupd.2.2, ?_⟩
            rw [hupd.1, hupd.2.1]; split_ifs with h0
            · simpa only [h0, ↓reduceIte] using hPost
            · simpa only [h0, ↓reduceIte] using hPost) }
  -- 2. Honest-run `Arm2HonestLeaves`
  let LH : Arm2HonestLeaves b w n (authKindCounts b) UnitInHonest CpaIn₂Honest
      (cpaWire (authGame S)) Rcpa (cpaChOK n) :=
    { H₁ := fun _ rem snap =>
        (∀ a ∈ snap.touched, a < Sp) ∧
          ∃ s, Inv₁ rem snap s ∧ Reach₁ rem s ∧ CpaM5HonestSt n s
      HP := fun rem ch _ snap =>
        (∀ a ∈ snap.touched, a < Sp) ∧ cpaChOK n ch ∧
          ∃ pv s, InvP rem snap pv s ∧ ReachP rem pv s ∧ CpaM5HonestPause n ch pv s
      H₂ := fun _ rem snap =>
        (∀ a ∈ snap.touched, a < Sp) ∧
          ∃ x₂ : Option Bytes, ((cpaWire (authGame S)).cIn₂.encode x₂).length ≤ nIO ∧
            ∃ s, Inv₂ x₂ rem snap s ∧ Reach₁ rem s ∧ CpaM5HonestSt n s
      init := fun x₁ _ p₀ hp₀ => by
        cases x₁
        have hx₁ := unitInHonest_cpa_encode_le_authNIO (S := S) n ()
        have hGQ := canonAuCpaM5R2_init_guarded S b w hw0 (auCpaShortAns w hw0) ()
        have hCore := auCpaM5_init_core hSide D () hx₁
        have hT₀ : ∀ a ∈ p₀.2.touched, a < Sp :=
          (evalRAMPhase_honest_of_haltsAt w RAMMacros.none Rcpa.initP Rcpa.tInit
            (pqCanonQFix S b q_off) Sp pqPrimAnsBudget _ _ PrimAnsHonest primAnsHonest_shortAnsAt
            _ (L.init () hx₁) p₀ hp₀).1
        refine ⟨hT₀, ?_⟩
        exact evalRAMPhase_honest_of_phaseOKG_short_wireIso e w RAMMacros.none sEnc
          (auCpaAns w hw0) AuCpaShortDom0 Rcpa.initP Rcpa.tInit (pqCanonQFix S b q_off)
          pqPrimAnsBudget PrimAnsHonest (RAMSnapshot.empty numRegs)
          ((cpaWire (authGame S)).cIn₁.encode ()) R.init (.cons () .nil) id _
          (fun _ => True)
          (fun _ s₀ => ∃ s, Inv₁ (authKindCounts b) s₀ s ∧ Reach₁ (authKindCounts b) s ∧ CpaM5HonestSt n s)
          hCore.1 primAnsHonest_shortAnsAt hPA hGQ (fun _ => trivial)
          (fun _ _ v _ hvW _ ⟨_, hrel⟩ => by
            have h0 : c0Of b (authKindCounts b) = 0 := Nat.sub_self _
            have h1 : c1Of b (authKindCounts b) = 0 := Nat.sub_self _
            refine ⟨v.2, by dsimp only [Inv₁]; rw [h0, h1]; exact hrel, ?_, cpaM5Honest_init hw0 () v hvW⟩
            dsimp only [Reach₁]; rw [h0, h1]
            exact ⟨fun _ => le_rfl, D.reachInit v (hShortToAns (auCpa_honest_sub_short_gsupp hw0 hGQ hvW))⟩)
          p₀ hp₀
      chDone := fun _ rem snap ⟨_, s, hI, ⟨hremLe, hR⟩, _⟩ c _ p hp => by
        have hc0 : c0Of b rem ≤ authKindCounts b 0 := Nat.sub_le _ _
        have hc1 : c1Of b rem ≤ authKindCounts b 1 := Nat.sub_le _ _
        have hCore := auCpaM5_cd_core hSide D hc0 hc1 (c01_sum_le b _ _ hc0 hc1) snap s c hI hR
        exact evalRAMPhase_honest_of_phaseOKG_short_wireIso e w RAMMacros.none sEnc
          (auCpaAns w hw0) AuCpaShortDom0 Rcpa.chDoneP Rcpa.tCD (pqCanonQFix S b q_off)
          pqPrimAnsBudget PrimAnsHonest snap ((cpaWire (authGame S)).cAOut.encode c)
          R.chDone (.cons s (.cons c .nil)) id _
          (fun _ => True)
          (fun out _ => cpaChOK n ((cpaWire (authGame S)).cCh.decodeOut out))
          hCore.1 primAnsHonest_shortAnsAt hPA
          (canonAuCpaM5R2_chDone_guarded S b w hw0 (auCpaShortAns w hw0) s c)
          (fun _ => trivial)
          (fun _ _ v _ hvW _ ⟨hdOut, _⟩ => hdOut.symm ▸ cpaM5Honest_chDone hw0 s c v hvW)
          p hp
      pre := fun k rem snap ⟨hT, s, hI, ⟨hremLe, hR⟩, hHonSt⟩ t kk hk hrem hlen p hp => by
        have hGQ := hGQ_pre rem s t kk hk hrem hlen ⟨hremLe, hR⟩
        obtain ⟨hc0, hc1, hsum, hk0, hk1⟩ := c01_kind_bounds b rem hremLe hk hrem
        have hupd := c01_update_eq b rem hremLe hk hrem
        have hCoreP := auCpaM5_pre_core hSide le_rfl D snap s t hc0 hc1 hsum hk0 hk1 hlen hI hR
        have hTp : ∀ a ∈ p.2.touched, a < Sp :=
          (evalRAMPhase_honest_of_haltsAt w RAMMacros.none Rcpa.handlePreP
            (stepFuel w Rcpa.tPre Rcpa.tPreK (authGame S) t) (pqCanonQKind S b q_off kk) Sp
            pqPrimAnsBudget _ _ PrimAnsHonest primAnsHonest_shortAnsAt _
            (L.pre k rem snap ⟨hT, s, hI, ⟨hremLe, hR⟩⟩ t kk hk hrem hlen) p hp).1
        have hCore :
            match p.1 with
            | true :: chBits =>
                cpaChOK n ((cpaWire (authGame S)).cCh.decodeOut chBits) ∧
                cpaChOK n ((cpaWire (authGame S)).cCh.decodeOut chBits) ∧
                ∃ pv s₁, InvP (Function.update rem kk (rem kk - 1)) p.2 pv s₁ ∧
                  ReachP (Function.update rem kk (rem kk - 1)) pv s₁ ∧
                  CpaM5HonestPause n ((cpaWire (authGame S)).cCh.decodeOut chBits) pv s₁
            | false :: respBits =>
                respBits = BitCodec.encode ((authGame S).decR t respBits) ∧ respBits.length ≤ n ∧
                ∃ s₁, Inv₁ (Function.update rem kk (rem kk - 1)) p.2 s₁ ∧
                  Reach₁ (Function.update rem kk (rem kk - 1)) s₁ ∧ CpaM5HonestSt n s₁
            | [] => False :=
          evalRAMPhase_honest_of_phaseOKG_short_wireIso e w RAMMacros.none sEnc
            (auCpaAns w hw0) AuCpaShortDom0 Rcpa.handlePreP
            (stepFuel w Rcpa.tPre Rcpa.tPreK (authGame S) t) (pqCanonQKind S b q_off kk)
            pqPrimAnsBudget PrimAnsHonest snap ((authGame S).encQ t)
            R.handlePre (.cons s (.cons ((authCodec S).qenc t) .nil)) id _
            (AuCpaPreOut S t)
            (fun out s' =>
              match out with
              | true :: chBits =>
                  cpaChOK n ((cpaWire (authGame S)).cCh.decodeOut chBits) ∧
                  cpaChOK n ((cpaWire (authGame S)).cCh.decodeOut chBits) ∧
                  ∃ pv s₁, InvP (Function.update rem kk (rem kk - 1)) s' pv s₁ ∧
                    ReachP (Function.update rem kk (rem kk - 1)) pv s₁ ∧
                    CpaM5HonestPause n ((cpaWire (authGame S)).cCh.decodeOut chBits) pv s₁
              | false :: respBits =>
                  respBits = BitCodec.encode ((authGame S).decR t respBits) ∧ respBits.length ≤ n ∧
                  ∃ s₁, Inv₁ (Function.update rem kk (rem kk - 1)) s' s₁ ∧
                    Reach₁ (Function.update rem kk (rem kk - 1)) s₁ ∧ CpaM5HonestSt n s₁
              | [] => False)
            hCoreP.1 primAnsHonest_shortAnsAt hPA hGQ (fun ho => (hCoreP.2 hT ho).2)
            (fun out _ v hx hvW _ hrel => by
              have hHon := cpaM5Honest_pre hw0 hs.2.1 s t hlen hHonSt v hvW
              have hPre := D.reachPre hc0 hc1 hsum hk0 hk1 hlen hR v
                (hShortToAns (auCpa_honest_sub_short_gsupp hw0 hGQ hvW))
              rcases v with ⟨r, s₁⟩ | ⟨ch0, pv, s₁⟩
              · obtain ⟨resp, hout, hdec, hI₁⟩ := hrel
                have hout' : out = false :: resp := hout; subst hout'
                have hhx : resp = BitCodec.encode ((authGame S).decR t resp) := hx
                have hlenR : resp.length ≤ n := by rw [hhx, hdec]; exact hHon.1
                refine ⟨hhx, hlenR, s₁, by dsimp only [Inv₁]; rw [hupd.1, hupd.2.1]; exact hI₁,
                  ⟨hupd.2.2, ?_⟩, hHon.2⟩
                rw [hupd.1, hupd.2.1]; split_ifs with h0
                · simpa only [h0, ↓reduceIte] using hPre.1
                · simpa only [h0, ↓reduceIte] using hPre.1
              · obtain ⟨chBits, hout, hdOut, hIP⟩ := hrel
                have hout' : out = true :: chBits := hout; subst hout'
                dsimp only; rw [hdOut]
                have h0 : (authGame S).kind t = 0 := hPre.1
                have hc0' : c0Of b (Function.update rem kk (rem kk - 1)) = c0Of b rem + 1 := by
                  rw [hupd.1]; simp only [h0, ↓reduceIte]
                have hc1' : c1Of b (Function.update rem kk (rem kk - 1)) = c1Of b rem := by
                  rw [hupd.2.1]; simp only [h0, ↓reduceIte]
                refine ⟨hHon.1, hHon.1, pv, s₁, by dsimp only [InvP]; rw [hupd.1, hupd.2.1]; exact hIP,
                  ⟨hupd.2.2, by omega, ?_, ?_⟩, hHon.2⟩
                · rw [hc0', Nat.add_sub_cancel, hc1']; exact hPre.2.2.1
                · rw [hc0', Nat.add_sub_cancel, hc1']; exact hPre.2.2.2)
            p hp
        rcases hp1 : p.1 with _ | ⟨b0, rest⟩
        · rw [hp1] at hCore; exact hCore
        · cases b0
          · rw [hp1] at hCore; exact ⟨hCore.1, hCore.2.1, hTp, hCore.2.2⟩
          · rw [hp1] at hCore; exact ⟨hCore.1, hTp, hCore.2⟩
      res := fun rem ch t snap ⟨hT, hch, pv, s, hI, ⟨hremLe, hc0pos, hpay, hRP⟩, hHonP⟩ x₂ hx₂ p₁ hp₁ => by
        have hx₂_len := cpaIn2Honest_encode_le_authNIO (S := S) hch hx₂
        have hGQ := canonAuCpaM5R2_resume_guarded S b w hw0 (auCpaShortAns w hw0) s pv x₂
        have hc0' : c0Of b rem - 1 < authKindCounts b 0 := by
          have := Nat.sub_le (authKindCounts b 0) (rem 0); dsimp only [c0Of] at hc0pos ⊢; omega
        have hc1 : c1Of b rem ≤ authKindCounts b 1 := Nat.sub_le _ _
        have hsum := c01_sum_lt_of_lt0 b _ _ hc0' hc1
        have hI' : NatInvAt w sEnc (pqCanonHB w nIO)
            (auCpaM5Hp1 S b w hw0 n (c0Of b rem - 1 + 1) (c1Of b rem)) Hm (.prod R.π R.σ) snap (pv, s) := by
          rw [Nat.sub_add_cancel hc0pos]; exact hI
        have hCoreR := auCpaM5_res_core hSide D hc0' hc1 hsum t snap pv s x₂ hx₂_len hI' hRP hpay
        have hTp₁ : ∀ a ∈ p₁.2.touched, a < Sp :=
          (evalRAMPhase_honest_of_haltsAt w RAMMacros.none Rcpa.resumeP Rcpa.tRes
            (pqCanonQFix S b q_off) Sp pqPrimAnsBudget _ _ PrimAnsHonest primAnsHonest_shortAnsAt
            _ (L.res rem t snap ⟨hT, pv, s, hI, ⟨hremLe, hc0pos, hpay, hRP⟩⟩ x₂ hx₂_len) p₁ hp₁).1
        have hCore :
            p₁.1 = BitCodec.encode ((authGame S).decR t p₁.1) ∧ p₁.1.length ≤ n ∧
              ∃ s₁, Inv₂ x₂ rem p₁.2 s₁ ∧ Reach₁ rem s₁ ∧ CpaM5HonestSt n s₁ :=
          evalRAMPhase_honest_of_phaseOKG_short_wireIso e w RAMMacros.none sEnc
            (auCpaAns w hw0) AuCpaShortDom0 Rcpa.resumeP Rcpa.tRes (pqCanonQFix S b q_off)
            pqPrimAnsBudget PrimAnsHonest snap ((cpaWire (authGame S)).cIn₂.encode x₂)
            R.resume (.cons s (.cons pv (.cons x₂ .nil))) (fun p => ((authCodec S).rdec t p.1, p.2)) _
            (fun out => out = BitCodec.encode ((authGame S).decR t out))
            (fun out s' => out = BitCodec.encode ((authGame S).decR t out) ∧ out.length ≤ n ∧
              ∃ s₁, Inv₂ x₂ rem s' s₁ ∧ Reach₁ rem s₁ ∧ CpaM5HonestSt n s₁)
            hCoreR.1 primAnsHonest_shortAnsAt hPA hGQ (fun ho => (hCoreR.2 hT ho).2)
            (fun out _ v hx hvW _ ⟨hdec, hI₂⟩ => by
              have hHon := cpaM5Honest_res hw0 hs.2.1 t ch pv s hHonP x₂ hx₂ v hvW
              have hlenR : out.length ≤ n := by rw [hx, hdec]; exact hHon.1
              have hRes := (D.reachResume x₂ hc0' hc1 hsum hx₂_len hRP hpay v
                (hShortToAns (auCpa_honest_sub_short_gsupp hw0 hGQ hvW))).1
              rw [Nat.sub_add_cancel hc0pos] at hRes
              exact ⟨hx, hlenR, v.2, ⟨hx₂_len, by rwa [Nat.sub_add_cancel hc0pos] at hI₂⟩,
                ⟨hremLe, hRes⟩, hHon.2⟩)
            p₁ hp₁
        exact ⟨hCore.1, hCore.2.1, hTp₁, x₂, hx₂_len, hCore.2.2⟩
      postStep := fun k rem snap ⟨hT, x₂, hx₂_len, s, ⟨_, hI⟩, ⟨hremLe, hR⟩, hHonSt⟩ t kk hk hrem hlen p hp => by
        have hGQ := hGQ_post rem s t kk hk hrem hlen ⟨hremLe, hR⟩
        obtain ⟨hc0, hc1, hsum, hk0, hk1⟩ := c01_kind_bounds b rem hremLe hk hrem
        have hupd := c01_update_eq b rem hremLe hk hrem
        have hCoreP := auCpaM5_post_core hSide le_rfl D snap s t hc0 hc1 hsum hk0 hk1 hlen hI hR
        have hTp : ∀ a ∈ p.2.touched, a < Sp :=
          (evalRAMPhase_honest_of_haltsAt w RAMMacros.none Rcpa.handlePostP
            (stepFuel w Rcpa.tPost Rcpa.tPostK (authGame S) t) (pqCanonQKind S b q_off kk) Sp
            pqPrimAnsBudget _ _ PrimAnsHonest primAnsHonest_shortAnsAt _
            (L.postStep x₂ k rem snap ⟨hT, s, ⟨hx₂_len, hI⟩, ⟨hremLe, hR⟩⟩ t kk hk hrem hlen) p hp).1
        have hCore :
            p.1 = BitCodec.encode ((authGame S).decR t p.1) ∧ p.1.length ≤ n ∧
              ∃ s₁, Inv₂ x₂ (Function.update rem kk (rem kk - 1)) p.2 s₁ ∧
                Reach₁ (Function.update rem kk (rem kk - 1)) s₁ ∧ CpaM5HonestSt n s₁ :=
          evalRAMPhase_honest_of_phaseOKG_short_wireIso e w RAMMacros.none sEnc
            (auCpaAns w hw0) AuCpaShortDom0 Rcpa.handlePostP
            (stepFuel w Rcpa.tPost Rcpa.tPostK (authGame S) t) (pqCanonQKind S b q_off kk)
            pqPrimAnsBudget PrimAnsHonest snap ((authGame S).encQ t)
            R.handlePost (.cons s (.cons ((authCodec S).qenc t) .nil)) (fun p => ((authCodec S).rdec t p.1, p.2)) _
            (fun out => out = BitCodec.encode ((authGame S).decR t out))
            (fun out s' => out = BitCodec.encode ((authGame S).decR t out) ∧ out.length ≤ n ∧
              ∃ s₁, Inv₂ x₂ (Function.update rem kk (rem kk - 1)) s' s₁ ∧
                Reach₁ (Function.update rem kk (rem kk - 1)) s₁ ∧ CpaM5HonestSt n s₁)
            hCoreP.1 primAnsHonest_shortAnsAt hPA hGQ (fun ho => (hCoreP.2 hT ho).2)
            (fun out _ v hx hvW _ ⟨hdec, hI'⟩ => by
              have hHon := cpaM5Honest_post hw0 hs.2.1 s t hlen hHonSt v hvW
              have hlenR : out.length ≤ n := by rw [hx, hdec]; exact hHon.1
              have hPost := (D.reachPost hc0 hc1 hsum hk0 hk1 hlen hR v
                (hShortToAns (auCpa_honest_sub_short_gsupp hw0 hGQ hvW))).1
              refine ⟨hx, hlenR, v.2, ⟨hx₂_len, by rw [hupd.1, hupd.2.1]; exact hI'⟩,
                ⟨hupd.2.2, ?_⟩, hHon.2⟩
              rw [hupd.1, hupd.2.1]; split_ifs with h0
              · simpa only [h0, ↓reduceIte] using hPost
              · simpa only [h0, ↓reduceIte] using hPost)
            p hp
        exact ⟨hCore.1, hCore.2.1, hTp, x₂, hx₂_len, hCore.2.2⟩ }
  exact arm2ChainHonest_of_leaves L LH

end ChainHonestClose

/-! ## §4. Answer-Bounded `queryCaps` Closer (`auCpaM5_queryCap_closed`) -/

section QueryCapClose

attribute [local irreducible] aeadCpaM5_1KeyKindProgH

set_option linter.style.haveILetI false in
private theorem auPrimShortY_eq_shortAnsAt (w : ℕ) (hw : 0 < w) (g : AuthPTag)
    (x : g.dom.denote) (y : g.cod.denote) :
    letI := (auCpaWS w hw).domCodec
    letI := (auCpaWS w hw).pairCodec
    AuPrimShortY g x y ↔
      ShortAnsAt (wireSpec (auCpaJ w hw)) (pqPrimAnsBudget ∘ (auCpaWS w hw).wireIso.toQ) ⟨g, x⟩ y :=
  Iff.rfl

private theorem reSampR2_canonAuthPrim_totalQueries_le {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}
    {w : ℕ} (hw : 0 < w)
    (R0 : TwoStageCostedReduction pqAtomicOps pqAuthPrimIface G Cd rIn aIn aOut ch rIn2 out)
    {q cap : ℕ}
    (hQ0 : R0.totalQueries authPrimIfacePrimQueryWeight samplerZeroQueryWeight q ≤ cap) :
    (reSampR2 (pqBaseSampFn w hw) (canonAuthPrimR2 tightWidths R0)).totalQueries
      (I := auCpaJ w hw) authPrimIfacePrimQueryWeight samplerZeroQueryWeight q ≤ cap :=
  (totalQueries_reSampR2 (f := pqBaseSampFn w hw) (canonAuthPrimR2 tightWidths R0)
    authPrimIfacePrimQueryWeight samplerZeroQueryWeight q).le.trans
    ((canonAuthPrimR2_totalQueries tightWidths
      (wt := authPrimIfacePrimQueryWeight) (ws := samplerZeroQueryWeight)
      (fun _ => rfl) R0 q).le.trans hQ0)

set_option linter.style.haveILetI false in
private theorem res2_prim_queryCaps_along_eq {ιG : Type} {G : OracleSpec.{0, 0} ιG}
    {Cd : GameCodec pqAtomicSig G} {rIn ch rIn2 out : Ty pqAtomicSig}
    (w : ℕ) (hw : 0 < w)
    (Ans : AnsPred pqAuthPrimIface) (Ans' : AnsPred (auCpaJ w hw))
    (hA : reSampAns (pqBaseSampFn w hw) Ans = Ans')
    (Rd : TwoStageCostedReduction pqAtomicOps pqAuthPrimIface G Cd rIn .unit .bool ch rIn2 out)
    (Rd' : TwoStageCostedReduction pqAtomicOps (auCpaJ w hw) G Cd rIn .unit .bool ch rIn2 out)
    (hR : Rd' = reSampR2 (pqBaseSampFn w hw) Rd)
    {YOK : rIn2.denote → Prop}
    (wire : _root_.MainSecurity.TwoStageWireSpec G primSpec primSpec _root_.SignalPqxdh.PrimBaseSpec
      rIn.denote ch.denote rIn2.denote Unit Bool out.denote)
    (R : TwoStageRAMTransducer) (qFuel q_prim : ℕ)
    (hTot : (reSampR2 (pqBaseSampFn w hw) Rd).totalQueries (I := auCpaJ w hw)
      authPrimIfacePrimQueryWeight samplerZeroQueryWeight qFuel ≤ q_prim)
    (oa : OracleComp (unifSpec + G) Bool)
    (hqOa : oa.IsQueryBoundP (fun q => q.isRight = true) qFuel)
    (x₁ : rIn.denote) (x₂ : rIn2.denote) (hx₂ : YOK x₂)
    (hSim : Computational.Proofs.WordRAM.Form1.Pqxdh.Link.KernelSim2
      (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w hw) Ans Rd YOK wire R w qFuel oa x₁)
    (hOK₁ : letI := (auCpaWS w hw).domCodec; letI := (auCpaWS w hw).pairCodec
      Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthQueryCapsBase.ImplAnsOK (auCpaJ w hw)
        (auPrimRestrictImpl w hw) Ans'
        (wireEval1 Rd' (fun _ => oa) x₁ qFuel wire.cAOut.defaultVal))
    (hOK₂ : letI := (auCpaWS w hw).domCodec; letI := (auCpaWS w hw).pairCodec
      ∀ cm ∈ support (simulateQ (auPrimRestrictImpl w hw)
          (wireEval1 Rd' (fun _ => oa) x₁ qFuel wire.cAOut.defaultVal)),
        Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthQueryCapsBase.ImplAnsOK (auCpaJ w hw)
          (auPrimRestrictImpl w hw) Ans'
          (wireEval2 Rd' cm.2 x₂ qFuel wire.cAOut.defaultVal)) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget) do
        let (_, mid) ← R.eval1Kernel w RAMMacros.none wire (fun _ => oa) x₁ qFuel
        R.eval2Kernel w RAMMacros.none wire mid x₂ qFuel)
      (fun q => q.isRight = true)
      q_prim := by
  subst hR; subst hA
  exact res2_prim_queryCaps_along (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w hw) Ans Rd
    wire R w qFuel q_prim hTot oa hqOa x₁ x₂ hx₂ hSim hOK₁ hOK₂

set_option linter.style.haveILetI false in
set_option linter.constructorNameAsVariable false in
/-- **Closed Audit-M5 `Auth.cpa` 2-stage `CanonArm2PhaseOK.queryCaps`** via
`res2_prim_queryCaps_along` + `implAnsOK_of_shortQ` + `auCpaM5_kernelSim2Q_closed`. -/
theorem auCpaM5_queryCap_closed (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n)
    (x₁ : Unit) (x₂ : Option Bytes)
    (_hx₁ : ((cpaWire (authGame S)).cIn₁.encode x₁).length ≤ authNIO n)
    (hx₂ : ((cpaWire (authGame S)).cIn₂.encode x₂).length ≤ authNIO n)
    (oa : OracleComp (unifSpec + authSpec S) Bool)
    (hAdv : AdvGameBounded (authGame S) b.q_total (authKindCounts b) n oa)
    (hAdvOK : AuthAdvOK S b oa) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget) do
        let (_, mid) ← (authM5CpaTrans S b hs.1.1 n).eval1Kernel w RAMMacros.none
          (cpaWire (authGame S)) (fun _ => oa) x₁ b.q_total
        (authM5CpaTrans S b hs.1.1 n).eval2Kernel w RAMMacros.none
          (cpaWire (authGame S)) mid x₂ b.q_total)
      (fun q => q.isRight = true)
      (primQueryBudget S b) := by
  cases x₁
  have hw := hs.1.1
  let hw0 : 0 < w := hw0Of64 hw
  letI : BitCodec (wireSpec (auCpaJ w hw0)).Domain := (auCpaWS w hw0).domCodec
  letI : BitCodec (Σ g : (auCpaJ w hw0).Tag, ((auCpaJ w hw0).dom g).denote) :=
    (auCpaWS w hw0).domCodec
  letI : BitCodec (Σ q : (wireSpec (auCpaJ w hw0)).Domain, (wireSpec (auCpaJ w hw0)).Range q) :=
    (auCpaWS w hw0).pairCodec
  letI : BitCodec (Σ q : (Σ g : (auCpaJ w hw0).Tag, ((auCpaJ w hw0).dom g).denote),
    (wireSpec (auCpaJ w hw0)).Range q) := (auCpaWS w hw0).pairCodec
  let D := auCpaM5DynReach S b hs
  let R := canonAuCpaM5R2 S b w hw0
  let B_ws := pqAuthPrimWireSecW tightWidths
  let fp := pqBaseSampFn w hw0
  let Ans : AnsPred pqAuthPrimIface := nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap)
  let RdC := canonAuthPrimR2 tightWidths (aeadCpaM5_1KeyKindProgH S b)
  let ShortY : AnsPred (auCpaJ w hw0) :=
    fun g x y => ShortAnsAt (wireSpec (auCpaJ w hw0)) (pqPrimAnsBudget ∘ (auCpaWS w hw0).wireIso.toQ) ⟨g, x⟩ y
  have hShort : ∀ g x y, y ∈ support (auPrimRestrictImpl w hw0 (.inr ⟨g, x⟩)) → ShortY g x y :=
    fun g x y hy => (auPrimShortY_eq_shortAnsAt w hw0 g x y).mp (auPrimRestrictImpl_shortY hw0 g x y hy)
  have hQA : ∀ g x y, AuCpaShortDom0 g x → ShortY g x y → auCpaAns w hw0 g x y :=
    auCpa_shortAnsAt_to_auCpaAns w hw0
  have hShortToAns : ∀ {α : Type} {X : OracleComp (unifSpec + wireSpec (auCpaJ w hw0)) α} {v : α},
      v ∈ gsupp (auCpaJ w hw0) (auCpaShortAns w hw0) X →
      v ∈ gsupp (auCpaJ w hw0) (auCpaAns w hw0) X :=
    fun hv => gsupp_mono_ans (I := auCpaJ w hw0) (fun _ _ _ h => h.2) _ hv
  have hTot := reSampR2_canonAuthPrim_totalQueries_le hw0 (aeadCpaM5_1KeyKindProgH S b)
    (aeadCpaM5_1KeyKindProgH_q_prim S b)
  have hKQ := auCpaM5_kernelSim2Q_closed S b hs ⟨⟨oa⟩, hAdvOK⟩ hAdv.2.2
  rw [authM5CpaRed_of_ge64 S b hw n] at hKQ
  obtain ⟨RelMid, hC, _, h2⟩ := hKQ
  have hFitG := allGameQueries_of_fit hAdv.2.2
  have hrem0 : ∀ kk : Fin 2, IsQueryBoundP oa (isGameKindB (authGame S) kk) (authKindCounts b kk) :=
    fun kk => isQueryBoundP_mono_pred oa (fun q hq => by
      rcases q with _ | t
      · exact False.elim hq
      · simp [isGameKind, isGameKindB] at hq ⊢; exact hq) (hAdv.2.1 kk)
  have hQInit := guardedQueriesWithin_wt_zero_mono (auCpaShortAns w hw0) (fun _ _ h => h) _
    (canonAuCpaM5R2_init_guarded S b w hw0 (auCpaShortAns w hw0) ())
  have hQCD : ∀ (rem : Fin 2 → ℕ) (s : R.σ.denote) (bOut : Bool),
      ((∀ j : Fin 2, rem j ≤ authKindCounts b j) ∧ D.Reach2 (c0Of b rem) (c1Of b rem) s) →
      GuardedQueriesWithin (auCpaJ w hw0) (auCpaShortAns w hw0) AuCpaShortDom0
      (fun _ => 0) 0 (wireEval R.chDone (.cons s (.cons bOut .nil))) := fun _ s bOut _ =>
    guardedQueriesWithin_wt_zero_mono (auCpaShortAns w hw0) (fun _ _ h => h) _
      (canonAuCpaM5R2_chDone_guarded S b w hw0 (auCpaShortAns w hw0) s bOut)
  have hQRes : ∀ s pv, GuardedQueriesWithin (auCpaJ w hw0) (auCpaShortAns w hw0) AuCpaShortDom0
      (fun _ => 0) 0 (wireEval R.resume (.cons s (.cons pv (.cons x₂ .nil)))) := fun s pv =>
    guardedQueriesWithin_wt_zero_mono (auCpaShortAns w hw0) (fun _ _ h => h) _
      (canonAuCpaM5R2_resume_guarded S b w hw0 (auCpaShortAns w hw0) s pv x₂)
  have hQFin : ∀ (rem : Fin 2 → ℕ) (s : R.σ.denote) (bOut : Bool),
      ((∀ j : Fin 2, rem j ≤ authKindCounts b j) ∧ D.Reach2 (c0Of b rem) (c1Of b rem) s) →
      GuardedQueriesWithin (auCpaJ w hw0) (auCpaShortAns w hw0) AuCpaShortDom0
      (fun _ => 0) 0 (wireEval R.finish (.cons s (.cons bOut (.cons x₂ .nil)))) := fun _ s bOut _ =>
    guardedQueriesWithin_wt_zero_mono (auCpaShortAns w hw0) (fun _ _ h => h) _
      (canonAuCpaM5R2_finish_guarded S b w hw0 (auCpaShortAns w hw0) s bOut x₂)
  have hW1 := wireEval1_rem_queriesWithin (authGame S) (authGame_kind_lt_two S)
    (auCpaShortAns w hw0) AuCpaShortDom0 R
    (fun rem s => (∀ j : Fin 2, rem j ≤ authKindCounts b j) ∧ D.Reach2 (c0Of b rem) (c1Of b rem) s)
    (fun rem pv s => (∀ j : Fin 2, rem j ≤ authKindCounts b j) ∧ 0 < c0Of b rem ∧
      D.PayOK (c0Of b rem - 1) (c1Of b rem) pv ∧ D.Reach2 (c0Of b rem - 1) (c1Of b rem) s)
    b.q_total n (authKindCounts b) ()
    ⟨hQInit, fun v hv => by
      have h0 : c0Of b (authKindCounts b) = 0 := Nat.sub_self _
      have h1 : c1Of b (authKindCounts b) = 0 := Nat.sub_self _
      rw [h0, h1]; exact ⟨fun _ => le_rfl, D.reachInit v (hShortToAns hv)⟩⟩
    (fun rem s t kk hk hr hlen ⟨hrem, hR₁⟩ => by
      obtain ⟨hc0, hc1, hsum, hk0, hk1⟩ := c01_kind_bounds b rem hrem hk hr
      have hupd := c01_update_eq b rem hrem hk hr
      have hqPre : GuardedQueriesWithin (auCpaJ w hw0) (auCpaShortAns w hw0) AuCpaShortDom0
          (fun _ => 0) 0 (wireEval R.handlePre (.cons s (.cons ((authCodec S).qenc t) .nil))) := by
        fin_cases kk
        · exact wireEval_queriesWithin_zero _ _ _ _
            (D.qShortPreOn_shortDom (hk0 hk) hc1 hsum hk hlen hR₁)
        · exact guardedQueriesWithin_wt_zero_mono (auCpaShortAns w hw0) (fun _ _ h => h) _
            (canonAuCpaM5R2_handlePre_kind1_guarded S b w hw0 (auCpaShortAns w hw0)
              AuCpaShortDom0 0 s t hk)
      refine ⟨hqPre, fun v hv => ?_⟩
      have hPre := D.reachPre hc0 hc1 hsum hk0 hk1 hlen hR₁ v (hShortToAns hv)
      rcases v with ⟨r, s'⟩ | ⟨c, pv, s'⟩
      · refine ⟨hupd.2.2, ?_⟩
        rw [hupd.1, hupd.2.1]; split_ifs with h0
        · simpa only [h0, ↓reduceIte] using hPre.1
        · simpa only [h0, ↓reduceIte] using hPre.1
      · have h0 : (authGame S).kind t = 0 := hPre.1
        have hc0' : c0Of b (Function.update rem kk (rem kk - 1)) = c0Of b rem + 1 := by
          rw [hupd.1]; simp only [h0, ↓reduceIte]
        have hc1' : c1Of b (Function.update rem kk (rem kk - 1)) = c1Of b rem := by
          rw [hupd.2.1]; simp only [h0, ↓reduceIte]
        refine ⟨hupd.2.2, by omega, ?_, ?_⟩
        · rw [hc0', Nat.add_sub_cancel, hc1']; exact hPre.2.2.1
        · rw [hc0', Nat.add_sub_cancel, hc1']; exact hPre.2.2.2)
    hQCD (cpaWire (authGame S)).cAOut.defaultVal oa hFitG hrem0
  have hR_eq : R = reSampR2 fp RdC := canonAuCpaM5R2_eq_reSamp S b w hw0
  have hOK₁ := implAnsOK_of_shortQ (auCpaJ w hw0) (auPrimRestrictImpl w hw0) ShortY (auCpaAns w hw0)
    AuCpaShortDom0 hShort hQA _ (guardedQueriesWithin_of_shortAnd ShortY (auCpaAns w hw0)
      AuCpaShortDom0 hQA _ hW1.1)
  have hOK₂ : ∀ cm ∈ support (simulateQ (auPrimRestrictImpl w hw0)
      (wireEval1 R (fun _ => oa) () b.q_total (cpaWire (authGame S)).cAOut.defaultVal)),
      Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthQueryCapsBase.ImplAnsOK (auCpaJ w hw0)
        (auPrimRestrictImpl w hw0) (auCpaAns w hw0)
        (wireEval2 R cm.2 x₂ b.q_total (cpaWire (authGame S)).cAOut.defaultVal) := by
    intro cm hcm
    have hcmG := support_simulateQ_subset_gsupp_and (auCpaJ w hw0) (auPrimRestrictImpl w hw0)
      ShortY (auCpaAns w hw0) AuCpaShortDom0 hShort hQA _ hW1.1 hcm
    have hMid := hW1.2 cm hcmG
    have hW2 := wireEval2_rem_queriesWithin (authGame S) (authGame_kind_lt_two S)
      (auCpaShortAns w hw0) AuCpaShortDom0 R
      (fun rem s => (∀ j : Fin 2, rem j ≤ authKindCounts b j) ∧ D.Reach2 (c0Of b rem) (c1Of b rem) s)
      (fun rem pv s => (∀ j : Fin 2, rem j ≤ authKindCounts b j) ∧ 0 < c0Of b rem ∧
        D.PayOK (c0Of b rem - 1) (c1Of b rem) pv ∧ D.Reach2 (c0Of b rem - 1) (c1Of b rem) s)
      b.q_total n x₂ (cpaWire (authGame S)).cAOut.defaultVal
      (fun rem pv s ⟨hrem, hc0pos, hpay, hRP⟩ => by
        have hc0' : c0Of b rem - 1 < authKindCounts b 0 := by
          have := Nat.sub_le (authKindCounts b 0) (rem 0); dsimp only [c0Of] at hc0pos ⊢; omega
        have hc1 : c1Of b rem ≤ authKindCounts b 1 := Nat.sub_le _ _
        exact ⟨hQRes s pv, fun v hv => by
          have hR := (D.reachResume x₂ hc0' hc1 (c01_sum_lt_of_lt0 b _ _ hc0' hc1) hx₂ hRP hpay v
            (hShortToAns hv)).1
          rw [Nat.sub_add_cancel hc0pos] at hR; exact ⟨hrem, hR⟩⟩)
      (fun rem s t kk hk hr hlen ⟨hrem, hR₂⟩ => by
        obtain ⟨hc0, hc1, hsum, hk0, hk1⟩ := c01_kind_bounds b rem hrem hk hr
        have hupd := c01_update_eq b rem hrem hk hr
        have hqPost : GuardedQueriesWithin (auCpaJ w hw0) (auCpaShortAns w hw0) AuCpaShortDom0
            (fun _ => 0) 0 (wireEval R.handlePost (.cons s (.cons ((authCodec S).qenc t) .nil))) := by
          fin_cases kk
          · exact wireEval_queriesWithin_zero _ _ _ _
              (D.qShortPostOn_shortDom (hk0 hk) hc1 hsum hk hlen hR₂)
          · exact guardedQueriesWithin_wt_zero_mono (auCpaShortAns w hw0) (fun _ _ h => h) _
              (canonAuCpaM5R2_handlePost_kind1_guarded S b w hw0 (auCpaShortAns w hw0)
                AuCpaShortDom0 0 s t hk)
        refine ⟨hqPost, fun v hv => ?_⟩
        have hPost := (D.reachPost hc0 hc1 hsum hk0 hk1 hlen hR₂ v (hShortToAns hv)).1
        refine ⟨hupd.2.2, ?_⟩
        rw [hupd.1, hupd.2.1]; split_ifs with h0
        · simpa only [h0, ↓reduceIte] using hPost
        · simpa only [h0, ↓reduceIte] using hPost)
      hQFin cm.2 hMid
    exact implAnsOK_of_shortQ (auCpaJ w hw0) (auPrimRestrictImpl w hw0) ShortY (auCpaAns w hw0)
      AuCpaShortDom0 hShort hQA _ (guardedQueriesWithin_of_shortAnd ShortY (auCpaAns w hw0)
        AuCpaShortDom0 hQA _ hW2)
  exact res2_prim_queryCaps_along_eq w hw0 Ans (auCpaAns w hw0) (auCpaAns_eq_nativeAnsAG w hw0)
    RdC R hR_eq
    (YOK := fun c? => ((cpaWire (authGame S)).cIn₂.encode c?).length ≤ authNIO n)
    (cpaWire (authGame S)) (authM5CpaTrans S b hw n) b.q_total (primQueryBudget S b)
    hTot oa hAdv.1 () x₂ hx₂
    ⟨RelMid, hC, fun mid m hm y hy => (h2 mid m hm y hy).2⟩
    hOK₁ hOK₂

end QueryCapClose

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaSim
