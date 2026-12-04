/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuHeadlineT  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXArms  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGapDhReach  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthChalLeaf  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthC3aRes  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompXBExact  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.GsuppFiniteA  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.Guard
import Computational.Proofs.WordRAM.Compile.StatefulChal
import Computational.Proofs.WordRAM.Compile.CompileCodec2
import Computational.Proofs.WordRAM.Compile.Compiled
import Computational.Proofs.WordRAM.Compile.NatRangeCut
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.PqAuthMFTable
import Computational.Proofs.WordRAM.Compile.PqMFTightAuth
import Computational.Proofs.WordRAM.Compile.PqMFNodesKeyInd
import Computational.Proofs.WordRAM.Compile.PqMFNodesAuth1
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Compile.PqSampR
import Computational.Proofs.WordRAM.Compile.CompXBExactV
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.Touched.NativePhase
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import Computational.Proofs.WordRAM.Form1.Pqxdh.Desc
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonGsuppTransfer
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuthLeafOK
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonTruncE
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTruncFitsW
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiInitFin
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSplitCosts
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSharedArmsReach
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiGdhPhase
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonQueryCaps
import Computational.Proofs.WordRAM.Form1.PqTagCapLeavesClosed
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhBoundsH
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhChalBoundsH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDhProofs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeyGapDhBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostRo

/-!
# Canonical `Auth.gdh` (`a1g2KindProgH`) Static, Phase, & Query-Cap Core (`AuthGdhSimCore`)

Untrusted, proofs only (`Computational/Proofs/`). Closes T-arm leaves `#5` (`PQ-AU-RES-gdh`:
`AuthGdhCHT`, `AuthGdhQCT`, `AuthGdhExecOKT`) and `#16` (`PQ-AU-SIM-gdh`: `KernelSim1` +
`CanonDom1` on `(canonAuthHeadlineRedsT S b w n).gdh`) across `RAMWordWindow w` (`64 ≤ w ≤ 192`)
and both bounded (`Regime A`: `w = 64, n = 2 ^ 20`) and unbounded (`Regime B`: `w = 192,
n = 2 ^ 130`, `ramWireMax`-free) wire regimes, parameterized over `(D : AuTGdhDynReachG,
H : AuTGdhHonestReachG)`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimCore

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMCfg RAMMacros RAMProgram RAMSnapshot ShortAnsAt ramRunPhase)
open _root_.ReductionDsl (Comp CostedReduction Env Expr GameCodec Iface Ops Sig Ty pqAtomicOps
  pqAtomicSig)
open _root_.SignalPqxdh (PrimBaseSpec QueryBudget Setup primSpec sigAndDdhSpec)
open _root_.SignalPqxdh.Costed (authCodec pqAuthSigAndDdhIface sigAndDdhOracle)
open _root_.SignalPqxdh.Security (authChalIfaceDdhQueryWeight authChalIfacePrimQueryWeight
  authChalIfaceSigQueryWeight samplerZeroQueryWeight)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiAuthSigDdh compRename_queries embedTy mapComp
  mapComp_queries_le tlAuthSigDdh tlAuthSigDdh_ddhW tlAuthSigDdh_primW tlAuthSigDdh_sigW)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels wk1)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (a1g2ShadowStTy
  a1gWrapCoreArm liftCs1 liftGdh1 patchWithShadowC rootPatchWithShadowC sampleRootPair64LegC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (a1g2KindProgH
  a1gArm_genSPKH a1gArm_sendH a1gGenSpk2CH a1gGenSpk2LegCH fgCoreArm_genSPKH fgCoreArm_sendH
  fgGenSpk2CH fgSend2ShadowCH)
open Computational.Proofs.WordRAM.RamLib.Run (obind_pure_some)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockSpec)
open Computational.Proofs.WordRAM.Compile.Guard (simulateQ_of_compOK_eq)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred FrameDiscipline ansGuard gsupp guardRun
  numRegs wireBridge wireEval wireEvalA wireSpec)
open Computational.Proofs.WordRAM.Compile.PhaseSim (haltOut ramLoad_pc support_simulateQ_subset)
open Computational.Proofs.WordRAM.Compile.Transducer (blockSpec_supp obind_map_det)
open Computational.Proofs.WordRAM.Compile.CompCompile (compLen compReq)
open Computational.Proofs.WordRAM.Compile.CompileSim (AnswersInQ GuardedQueriesWithin PhaseOKG
  WireQueriesWithin compQFit run_simulateQ_ansGuard_inl run_simulateQ_ansGuard_inr
  wireEval_queriesWithin)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthSigDdhAnsBridge)
open Computational.Proofs.WordRAM.Native.PqQuerySer (pqAuthSigDdhQuerySer)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsAuth)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (implWhere supportWhere
  supportWhere_eq_support_simulateQ supportWhere_mono)
open Computational.Proofs.WordRAM.Form1.PhaseFromSpec (haltCfg ramRunPhase_sim_eq)
open Computational.Proofs.WordRAM.Form1.PhaseOKHalts (answersIn_implWhere mem_support_sim_map_some
  none_mem_support_sim_map phase3_sim_halts)
open Computational.Proofs.WordRAM.Form1.AuthNoDhSecrets (AvoidsDhSecrets containsDhSecretsB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (ansBridgeReSamp pqAuthSigDdhWireSecW
  tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampIn1 clampPhase1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge (ramPhaseHaltsAt_of_where)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthSigDdhCapG nativeAnsAG
  pqECNatAuthSigDdhCapG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (RAMPhaseHaltsAt SigDdhAnsHonest
  UnboundedAuthSide pqChalAnsBudget)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthC3aRes (wirePred)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (RightQueriesWithin
  answersInQ_implWhere ramPhaseHaltsAt_wireIso rightQueriesWithin_map_iff
  rightQueriesWithin_query_inl rightQueriesWithin_query_inr rightQueriesWithin_simulateQ_of_guarded
  simulateQ_of_compOK_eq_q touched_card_le_of_lt)

/-! ## §1. Static Code Bounds, `NoDhSecretsAuth`, Per-Arm Query Counts, & `guardRun` Narrowing -/

section StaticAndPhaseBridges

export Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXArms (AuthGdhSideNoWireMax)

theorem unboundedAuthSide_toNoWireMax {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) : AuthGdhSideNoWireMax S b w n :=
  ⟨hs.1, hs.2.1, hs.2.2.2.1, hs.2.2.2.2⟩

/-! ### 1a. Unconditional `NoDhSecretsAuth` on `(canonAuGdhR S b w hw).handle` -/

theorem noDhSecretsAuth_of_avoids {S : Setup} {r : (authCodec S).R.denote}
    (h : AvoidsDhSecrets (authCodec S).R r) : NoDhSecretsAuth r := by
  rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | dh
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · exact h.1

theorem containsDh_a1g2ShadowStTy : containsDhSecretsB a1g2ShadowStTy = false := by
  decide

theorem containsDh_authQT (S : Setup) : containsDhSecretsB (authCodec S).Q = false := by
  dsimp only [authCodec]
  decide

theorem containsDh_pqAuthSigDdh_smp :
    ∀ s, containsDhSecretsB (pqAuthSigAndDdhIface.smp.sTy s) = false := by
  intro s; cases s <;> rfl

theorem containsDh_pqAuthSigDdh_cod :
    ∀ g, containsDhSecretsB (pqAuthSigAndDdhIface.cod g) = false := by
  rintro (t | (_ | ⟨⟩))
  · rcases t with pt | ft
    · cases pt <;> rfl
    · cases ft <;> rfl
  · rfl
  · rfl

/-! ### 1b. Per-Phase & Per-Kind `.isRight` Query-Count Bounds -/

theorem reSampC_queries_unit {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (f : SampFn I) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t),
      (reSampC f c).queries (fun _ => 1) (fun _ => 0) = c.queries (fun _ => 1) (fun _ => 0)
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k => by
      dsimp only [reSampC, Comp.queries]
      rw [reSampC_queries_unit f c, reSampC_queries_unit f k]
  | _, _, .ite _ c d => by
      dsimp only [reSampC, Comp.queries]
      rw [reSampC_queries_unit f c, reSampC_queries_unit f d]
  | _, _, .caseOpt _ n s => by
      dsimp only [reSampC, Comp.queries]
      rw [reSampC_queries_unit f n, reSampC_queries_unit f s]
  | _, _, .caseSum _ l r => by
      dsimp only [reSampC, Comp.queries]
      rw [reSampC_queries_unit f l, reSampC_queries_unit f r]
  | _, _, .iter _ _ b => by
      dsimp only [reSampC, Comp.queries]
      rw [reSampC_queries_unit f b]
  | _, _, .findM _ _ p => by
      dsimp only [reSampC, Comp.queries]
      rw [reSampC_queries_unit f p]
  | _, _, .anyM _ _ p => by
      dsimp only [reSampC, Comp.queries]
      rw [reSampC_queries_unit f p]
  | _, _, .mapM _ _ g => by
      dsimp only [reSampC, Comp.queries]
      rw [reSampC_queries_unit f g]
  | _, _, .consumeFirstM _ _ p _ => by
      dsimp only [reSampC, Comp.queries]
      rw [reSampC_queries_unit f p]
  | _, _, .foldM _ _ _ g => by
      dsimp only [reSampC, Comp.queries]
      rw [reSampC_queries_unit f g]

theorem clampPhase1_queries_unit {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {rIn out : Ty pqAtomicSig} (c : Comp pqAtomicOps I [rIn] out) :
    (clampPhase1 c).queries (fun _ => 1) (fun _ => 0) = c.queries (fun _ => 1) (fun _ => 0) := by
  unfold clampPhase1
  split_ifs
  · dsimp only [Comp.queries]
    rw [Nat.zero_add, compRename_queries]
  · rfl

theorem pqAuthSigDdh_queries_unit_le :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t),
      Comp.queries (I := pqAuthSigAndDdhIface) (fun _ => 1) (fun _ => 0) c ≤
        Comp.queries (I := pqAuthSigAndDdhIface)
            authChalIfacePrimQueryWeight samplerZeroQueryWeight c +
          Comp.queries (I := pqAuthSigAndDdhIface)
            authChalIfaceSigQueryWeight samplerZeroQueryWeight c +
          Comp.queries (I := pqAuthSigAndDdhIface)
            authChalIfaceDdhQueryWeight samplerZeroQueryWeight c
  | _, _, .ret _ | _, _, .sample _ _ => Nat.zero_le _
  | _, _, .query g _ => by
      rcases g with _ | (_ | ⟨⟩) <;>
        simp [Comp.queries, authChalIfacePrimQueryWeight, authChalIfaceSigQueryWeight,
          authChalIfaceDdhQueryWeight]
  | _, _, .bind c k => by
      have h1 := pqAuthSigDdh_queries_unit_le c
      have h2 := pqAuthSigDdh_queries_unit_le k
      dsimp only [Comp.queries]
      exact (Nat.add_le_add h1 h2).trans (by omega)
  | _, _, .ite _ c d => by
      have h1 := pqAuthSigDdh_queries_unit_le c
      have h2 := pqAuthSigDdh_queries_unit_le d
      dsimp only [Comp.queries]
      exact max_le
        (h1.trans (Nat.add_le_add (Nat.add_le_add (le_max_left _ _) (le_max_left _ _))
          (le_max_left _ _)))
        (h2.trans (Nat.add_le_add (Nat.add_le_add (le_max_right _ _) (le_max_right _ _))
          (le_max_right _ _)))
  | _, _, .caseOpt _ n s => by
      have h1 := pqAuthSigDdh_queries_unit_le n
      have h2 := pqAuthSigDdh_queries_unit_le s
      dsimp only [Comp.queries]
      exact max_le
        (h1.trans (Nat.add_le_add (Nat.add_le_add (le_max_left _ _) (le_max_left _ _))
          (le_max_left _ _)))
        (h2.trans (Nat.add_le_add (Nat.add_le_add (le_max_right _ _) (le_max_right _ _))
          (le_max_right _ _)))
  | _, _, .caseSum _ l r => by
      have h1 := pqAuthSigDdh_queries_unit_le l
      have h2 := pqAuthSigDdh_queries_unit_le r
      dsimp only [Comp.queries]
      exact max_le
        (h1.trans (Nat.add_le_add (Nat.add_le_add (le_max_left _ _) (le_max_left _ _))
          (le_max_left _ _)))
        (h2.trans (Nat.add_le_add (Nat.add_le_add (le_max_right _ _) (le_max_right _ _))
          (le_max_right _ _)))
  | _, _, .iter m _ b => by
      have hb := Nat.mul_le_mul_left m (pqAuthSigDdh_queries_unit_le b)
      dsimp only [Comp.queries]
      rw [Nat.left_distrib, Nat.left_distrib] at hb
      exact hb
  | _, _, .findM m _ p => by
      have hp := Nat.mul_le_mul_left m (pqAuthSigDdh_queries_unit_le p)
      dsimp only [Comp.queries]
      rw [Nat.left_distrib, Nat.left_distrib] at hp
      exact hp
  | _, _, .anyM m _ p => by
      have hp := Nat.mul_le_mul_left m (pqAuthSigDdh_queries_unit_le p)
      dsimp only [Comp.queries]
      rw [Nat.left_distrib, Nat.left_distrib] at hp
      exact hp
  | _, _, .mapM m _ g => by
      have hg := Nat.mul_le_mul_left m (pqAuthSigDdh_queries_unit_le g)
      dsimp only [Comp.queries]
      rw [Nat.left_distrib, Nat.left_distrib] at hg
      exact hg
  | _, _, .consumeFirstM m _ p _ => by
      have hp := Nat.mul_le_mul_left m (pqAuthSigDdh_queries_unit_le p)
      dsimp only [Comp.queries]
      rw [Nat.left_distrib, Nat.left_distrib] at hp
      exact hp
  | _, _, .foldM m _ _ g => by
      have hg := Nat.mul_le_mul_left m (pqAuthSigDdh_queries_unit_le g)
      dsimp only [Comp.queries]
      rw [Nat.left_distrib, Nat.left_distrib] at hg
      exact hg

private theorem comp_queries_ai_eq {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (x : Comp pqAtomicOps aiAuthSigDdh.toIface Γ t) (wq : pqAuthSigAndDdhIface.Tag → ℕ) :
    Comp.queries (I := pqAuthSigAndDdhIface) wq samplerZeroQueryWeight x =
      Comp.queries (I := aiAuthSigDdh.toIface) wq (fun _ => 0) x := rfl

private theorem liftCs1_queries_eq {a out : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    {Γ : List (Ty pqAtomicSig)}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
      _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface [a] out)
    (argE : Expr pqAtomicOps Γ (embedTy a))
    (wq : pqAuthSigAndDdhIface.Tag → ℕ) :
    Comp.queries (I := pqAuthSigAndDdhIface) wq samplerZeroQueryWeight (liftCs1 c argE) =
      (mapComp tlAuthSigDdh c).queries wq (fun _ => 0) :=
  (Nat.zero_add _).trans ((compRename_queries (ξ := fun {_} => wk1 (Γ := Γ))
    wq samplerZeroQueryWeight (mapComp tlAuthSigDdh c)).trans
      (comp_queries_ai_eq (mapComp tlAuthSigDdh c) wq))

theorem liftGdh1_queries_eq {a out : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    {Γ : List (Ty pqAtomicSig)}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
      _root_.SignalPqxdh.LegacyCosted.pqGapDhIface [a] out)
    (argE : Expr pqAtomicOps Γ (embedTy a))
    (wq : pqAuthSigAndDdhIface.Tag → ℕ) :
    Comp.queries (I := pqAuthSigAndDdhIface) wq samplerZeroQueryWeight (liftGdh1 c argE) =
      (mapComp tlAuthSigDdh
        (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp c)).queries
        wq (fun _ => 0) :=
  liftCs1_queries_eq
    (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp c) argE wq

private theorem a1gWrapCoreArm_queries_eq (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    (stE : Expr pqAtomicOps Γ a1g2ShadowStTy)
    (core : Comp pqAtomicOps pqAuthSigAndDdhIface Γ
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.fgCoreOutTy)
    (wq : pqAuthSigAndDdhIface.Tag → ℕ) :
    (a1gWrapCoreArm F stE core).queries wq samplerZeroQueryWeight =
      core.queries wq samplerZeroQueryWeight := by
  simp [a1gWrapCoreArm, Comp.queries, compRename_queries]

theorem wireEval_isQueryBoundP_nq {Sg : Sig} {O : Ops Sg} {ι : Type} {T : OracleSpec ι}
    {I : Iface Sg T} {Γ : List (Ty Sg)} {t : Ty Sg}
    (cm : Comp O I Γ t) (ρ : Env Γ) :
    IsQueryBoundP (wireEval cm ρ) (fun q => q.isRight = true)
      (cm.queries (fun _ => 1) (fun _ => 0)) :=
  PqCanonQueryCaps.wireEval_isRight_queryBound (fun _ => 1) (fun _ => 0) (fun _ => le_rfl) cm ρ

section LegacySendDdh

set_option allowUnsafeReducibility true in
attribute [local implicit_reducible]
  _root_.SignalPqxdh.LegacyCosted.sigAndDdhOracle
  _root_.SignalPqxdh.LegacyCosted.gapDhDdhOracle

local macro "leg_ddh_simp" : tactic => `(tactic|
  simp [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp,
    Comp.liftChal, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftBase,
    patchWithShadowC, rootPatchWithShadowC, sampleRootPair64LegC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.entryMatchesC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.ddhEqOptC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.ddhEqC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.twoSideC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.twoSideOptC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.mkSecretPosC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.mkPairPosC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.lookupSpkSkC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.findHonestHC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.isGameSpkHC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.isGameOpkHC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.koskBundleOkPowsHC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.resolveSigPkHC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.isAdvPowsC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.caseOptV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.caseSumV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.findMV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.mapMV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.anyMV,
    Comp.iteC, Comp.letC, Comp.caseOptC, Comp.caseSumC,
    Comp.findBoundedM, Comp.anyBoundedM, Comp.mapBoundedM,
    Comp.sampleBytes32, Comp.sampleRandom64, Comp.sampleDrKey96,
    Comp.sampleBytes32C, Comp.sampleRandom64C, Comp.sampleDrKey96C,
    Comp.queryPrim, Comp.queryPrimC, Comp.queryChal,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Comp.queryDdh,
    _root_.SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight,
    Comp.queries])

set_option linter.unusedSimpArgs false in
private theorem fgSend2ShadowCH_ddh_le_true (S : Setup) (F : AuthKindFuels) :
    (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp
      (fgSend2ShadowCH S F true)).queries
      _root_.SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight (fun _ => 0) ≤
      5 * F.K_ro + 20 := by
  simp only [fgSend2ShadowCH]; leg_ddh_simp; omega

set_option linter.unusedSimpArgs false in
private theorem fgSend2ShadowCH_ddh_le_false (S : Setup) (F : AuthKindFuels) :
    (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp
      (fgSend2ShadowCH S F false)).queries
      _root_.SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight (fun _ => 0) ≤
      5 * F.K_ro + 20 := by
  simp only [fgSend2ShadowCH]; leg_ddh_simp; omega

theorem a1gArm_sendH_sig_ddh_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (a1gArm_sendH S F opk).queries authChalIfaceSigQueryWeight samplerZeroQueryWeight = 0 ∧
      (a1gArm_sendH S F opk).queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤
        5 * F.K_ro + 20 := by
  have hWrap : ∀ wq, (a1gArm_sendH S F opk).queries wq samplerZeroQueryWeight =
      (mapComp tlAuthSigDdh
        (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp
          (fgSend2ShadowCH S F opk))).queries wq (fun _ => 0) := by
    intro wq
    unfold a1gArm_sendH
    rw [a1gWrapCoreArm_queries_eq]
    unfold fgCoreArm_sendH
    simp only [Comp.queries, Nat.zero_add, Nat.add_zero]
    exact liftGdh1_queries_eq (fgSend2ShadowCH S F opk) _ wq
  refine ⟨?_, ?_⟩
  · rw [hWrap authChalIfaceSigQueryWeight]
    have h0 := mapComp_queries_le tlAuthSigDdh
      _root_.SignalPqxdh.LegacyCosted.chalIfaceSigQueryWeight
      _root_.SignalPqxdh.LegacyCosted.samplerZeroQueryWeight
      authChalIfaceSigQueryWeight tlAuthSigDdh_sigW
      (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp
        (fgSend2ShadowCH S F opk))
    have hW : _root_.SignalPqxdh.LegacyCosted.chalIfaceSigQueryWeight =
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.wSig1Key := by
      funext t; rcases t with _ | (_ | _) <;> rfl
    have hWS : _root_.SignalPqxdh.LegacyCosted.samplerZeroQueryWeight =
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.wsZero1Key := rfl
    rw [hW, hWS,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp_queries_sig] at h0
    exact Nat.eq_zero_of_le_zero h0
  · rw [hWrap authChalIfaceDdhQueryWeight]
    refine (mapComp_queries_le tlAuthSigDdh
      _root_.SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight
      _root_.SignalPqxdh.LegacyCosted.samplerZeroQueryWeight
      authChalIfaceDdhQueryWeight tlAuthSigDdh_ddhW _).trans ?_
    cases opk
    · exact fgSend2ShadowCH_ddh_le_false S F
    · exact fgSend2ShadowCH_ddh_le_true S F

set_option linter.unusedSimpArgs false in
theorem a1gArm_genSPKH_prim_le (F : AuthKindFuels) :
    (a1gArm_genSPKH F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 4 := by
  have hcore : (a1gArm_genSPKH F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight =
      (mapComp tlAuthSigDdh (a1gGenSpk2LegCH F)).queries authChalIfacePrimQueryWeight
        (fun _ => 0) := by
    unfold a1gArm_genSPKH fgCoreArm_genSPKH
    rw [a1gWrapCoreArm_queries_eq]
    simp only [Comp.queries, Nat.zero_add, Nat.add_zero, compRename_queries,
      liftCs1, _root_.SignalPqxdh.LegacyCosted.samplerZeroQueryWeight]
    rfl
  have hp0 : (a1gGenSpk2LegCH F).queries
      _root_.SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight (fun _ => 0) ≤ 4 := by
    simp [a1gGenSpk2LegCH, a1gGenSpk2CH, fgGenSpk2CH,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.sigChalQ_dsl,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp,
      Comp.liftChal,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.caseOptV,
      Comp.iteC, Comp.letC, Comp.caseOptC, Comp.queryPrim, Comp.queryPrimC, Comp.queryChal,
      Comp.sampleBytes32, Comp.sampleBytes32C, Comp.sampleRandom64C,
      _root_.SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.primW,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.primWS,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.gdhWS,
      Comp.queries]
  have hp := mapComp_queries_le tlAuthSigDdh
    _root_.SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight (fun _ => 0)
    authChalIfacePrimQueryWeight tlAuthSigDdh_primW (a1gGenSpk2LegCH F)
  exact (le_of_eq hcore).trans (hp.trans hp0)

end LegacySendDdh

/-! ### 1c. `guardRun` Answer-Predicate Narrowing & Per-Arm `RAMPhaseHaltsAt` Builder -/

private theorem guardRun_eq_map_join' {Sg : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface Sg T}
    (A : AnsPred I) {α : Type} (oa : OracleComp (unifSpec + wireSpec I) (Option α)) :
    guardRun I A oa = Option.join <$> (simulateQ (ansGuard I A) oa).run := by
  unfold guardRun
  rw [map_eq_bind_pure_comp]
  rfl

private theorem run_ansGuard_map' {Sg : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface Sg T}
    (A : AnsPred I) {α β : Type} (fn : α → β) (m : OracleComp (unifSpec + wireSpec I) α) :
    (simulateQ (ansGuard I A) (fn <$> m)).run =
      Option.map fn <$> (simulateQ (ansGuard I A) m).run := by
  rw [simulateQ_map, OptionT.run_map]

private theorem ansGuard_run_narrow {Sg : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface Sg T}
    {A' A : AnsPred I} (hSub : ∀ g x y, A' g x y → A g x y) {α : Type}
    (oa : OracleComp (unifSpec + wireSpec I) α) :
    Option.join <$> (simulateQ (ansGuard I A') (simulateQ (ansGuard I A) oa).run).run =
      (simulateQ (ansGuard I A') oa).run := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t mx ih =>
    rcases t with u | ⟨g, x⟩
    · rw [run_simulateQ_ansGuard_inl, run_simulateQ_ansGuard_inl, run_simulateQ_ansGuard_inl,
        map_bind]
      congr 1; funext v; exact ih v
    · rw [run_simulateQ_ansGuard_inr, run_simulateQ_ansGuard_inr, run_simulateQ_ansGuard_inr,
        map_bind]
      congr 1; funext y
      by_cases h' : A' g x y
      · have h : A g x y := hSub g x y h'
        simp only [h', h, ↓reduceIte]
        exact ih y
      · simp [h']

private theorem guardRun_narrow {Sg : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface Sg T}
    {A' A : AnsPred I} (hSub : ∀ g x y, A' g x y → A g x y) {α : Type}
    (oa : OracleComp (unifSpec + wireSpec I) (Option α)) :
    guardRun I A' (guardRun I A oa) = guardRun I A' oa := by
  rw [guardRun_eq_map_join' A', guardRun_eq_map_join' A, run_ansGuard_map' A' Option.join]
  have hj : Option.join <$> Option.map Option.join <$>
      (simulateQ (ansGuard I A') (simulateQ (ansGuard I A) oa).run).run =
    Option.join <$> (Option.join <$>
      (simulateQ (ansGuard I A') (simulateQ (ansGuard I A) oa).run).run) := by
    rw [Functor.map_map, Functor.map_map]
    congr 1; funext z; rcases z with _ | (_ | (_ | _)) <;> rfl
  rw [hj, ansGuard_run_narrow hSub oa, ← guardRun_eq_map_join' A']

private theorem guardRun_map' {Sg : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface Sg T}
    (A : AnsPred I) {α β : Type} (fn : α → β)
    (oa : OracleComp (unifSpec + wireSpec I) (Option α)) :
    guardRun I A (Option.map fn <$> oa) = Option.map fn <$> guardRun I A oa := by
  rw [guardRun_eq_map_join' A, guardRun_eq_map_join' A, run_ansGuard_map' A (Option.map fn),
    Functor.map_map, Functor.map_map]
  congr 1; funext z
  rcases z with _ | (_ | o) <;> rfl

/-- Narrowing `guardRun I A` to any stronger `A' ≤ A` preserves `CompOK` model equality
`Option.map Prod.fst <$> guardRun I A' Fz = wireEvalA I A' cm ρ`. -/
theorem compOK_eq_narrow {Sg : Sig} {O : Ops Sg} {ι : Type} {T : OracleSpec ι} {I : Iface Sg T}
    {A' A : AnsPred I} (hSub : ∀ g x y, A' g x y → A g x y)
    {Γ : List (Ty Sg)} {t : Ty Sg} (cm : Comp O I Γ t) (ρ : Env Γ) {β : Type}
    (Fz : OracleComp (unifSpec + wireSpec I) (Option (t.denote × β)))
    (hEq : Option.map Prod.fst <$> guardRun I A Fz = wireEvalA I A cm ρ) :
    Option.map Prod.fst <$> guardRun I A' Fz = wireEvalA I A' cm ρ := by
  have h := congrArg (guardRun I A') hEq
  rw [guardRun_map' A' Prod.fst, guardRun_narrow hSub Fz] at h
  refine Eq.trans h ?_
  unfold wireEvalA
  rw [guardRun_eq_map_join' A', ansGuard_run_narrow hSub (wireEval cm ρ)]

private theorem comp_queries_zero {Sg : Sig} {O : Ops Sg} {ι : Type} {T : OracleSpec ι}
    {I : Iface Sg T} :
    ∀ {Γ : List (Ty Sg)} {t : Ty Sg} (c : Comp O I Γ t),
      c.queries (fun _ => 0) (fun _ => 0) = 0
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k => by simp [Comp.queries, comp_queries_zero c, comp_queries_zero k]
  | _, _, .ite _ c d => by simp [Comp.queries, comp_queries_zero c, comp_queries_zero d]
  | _, _, .caseOpt _ n s => by simp [Comp.queries, comp_queries_zero n, comp_queries_zero s]
  | _, _, .caseSum _ l r => by simp [Comp.queries, comp_queries_zero l, comp_queries_zero r]
  | _, _, .iter _ _ b => by simp [Comp.queries, comp_queries_zero b]
  | _, _, .findM _ _ p => by simp [Comp.queries, comp_queries_zero p]
  | _, _, .anyM _ _ p => by simp [Comp.queries, comp_queries_zero p]
  | _, _, .mapM _ _ g => by simp [Comp.queries, comp_queries_zero g]
  | _, _, .consumeFirstM _ _ p _ => by simp [Comp.queries, comp_queries_zero p]
  | _, _, .foldM _ _ _ g => by simp [Comp.queries, comp_queries_zero g]

/-- Combines `compQFit A' Q_dom cm ρ` (`wt = 0`) with runtime `IsQueryBoundP ... Q_cap` to produce
`GuardedQueriesWithin I A' Q_dom (fun _ => 1) Q_cap (wireEval cm ρ)`. -/
theorem guardedQueriesWithin_one_of_qfit_and_bound {Sg : Sig} {O : Ops Sg} {ι : Type}
    {T : OracleSpec ι} {I : Iface Sg T} (A' : AnsPred I)
    (Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop)
    {Γ : List (Ty Sg)} {t : Ty Sg} (cm : Comp O I Γ t) (ρ : Env Γ) {Q_cap : ℕ}
    (hQfit : compQFit A' Q_dom cm ρ)
    (hQB : IsQueryBoundP (wireEval cm ρ) (fun q => q.isRight = true) Q_cap) :
    GuardedQueriesWithin I A' Q_dom (fun _ => 1) Q_cap (wireEval cm ρ) := by
  have h0 : GuardedQueriesWithin I A' Q_dom (fun _ => 0) 0 (wireEval cm ρ) := by
    have h := wireEval_queriesWithin A' Q_dom (fun _ => 0) (fun _ => 0) cm ρ hQfit
    rwa [comp_queries_zero] at h
  generalize wireEval cm ρ = oa at h0 hQB ⊢
  induction oa using OracleComp.inductionOn generalizing Q_cap with
  | pure a => simp [GuardedQueriesWithin, WireQueriesWithin]
  | query_bind q mx ih =>
    rw [isQueryBoundP_query_bind_iff] at hQB
    rcases q with u | ⟨g, x⟩
    · unfold GuardedQueriesWithin at h0 ⊢
      rw [run_simulateQ_ansGuard_inl] at h0 ⊢
      simp only [WireQueriesWithin, construct_query_bind] at h0 ⊢
      intro v
      have hQBv := hQB.2 v
      simp only [Sum.isRight, Bool.false_eq_true, ↓reduceIte] at hQBv
      exact ih v (h0 v) hQBv
    · unfold GuardedQueriesWithin at h0 ⊢
      rw [run_simulateQ_ansGuard_inr] at h0 ⊢
      simp only [WireQueriesWithin, construct_query_bind] at h0 ⊢
      simp only [Sum.isRight, ↓reduceIte, not_true_eq_false, false_or] at hQB
      refine ⟨hQB.1, h0.2.1, fun y => ?_⟩
      by_cases hy : A' g x y
      · simp only [hy, ↓reduceIte]
        have hc := h0.2.2 y
        simp only [hy, ↓reduceIte] at hc
        exact ih y hc (hQB.2 y)
      · simp [hy]

/-- **Per-arm `RAMPhaseHaltsAt` closer from `PhaseOKG` at `Ans` via narrowed `Ans' := Ans ∧ P_short`**:
allows `compQFit Ans' Q_dom cm ρ` to rely on *both* `Ans` and `ShortAnsAt ... ansW` on earlier
oracle answers, and bounds `c.queries ≤ Q_cap` from runtime `IsQueryBoundP (wireEval cm ρ)` rather
than syntactic `cm.queries`! -/
theorem ramPhaseHaltsAt_of_phaseOKG_narrow {Sg : Sig} {O : Ops Sg} {ι ιW : Type}
    {T : OracleSpec.{0, 0} ι} {I : Iface Sg T} {W : OracleSpec.{0, 0} ιW}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (e : WireIso (wireSpec I) W) (w : ℕ) (M : RAMMacros)
    (enc : (b : Sg.Base) → Sg.den b → List Bool) (Ans : AnsPred I)
    (Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (p : RAMProgram numRegs) (fuel Q_cap Sp : ℕ) (ansW : W.Domain → ℕ)
    (snap : RAMSnapshot numRegs) (bs : List Bool)
    {Γ : List (Ty Sg)} {t : Ty Sg} (cm : Comp O I Γ t) (ρ : Env Γ) {β : Type}
    (m : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (post : List Bool → RAMSnapshot numRegs → Prop)
    (hOK : PhaseOKG w M enc Ans p fuel snap bs cm ρ m Rel)
    (hQfit : compQFit (fun g x y => Ans g x y ∧ ShortAnsAt (wireSpec I) (ansW ∘ e.toQ) ⟨g, x⟩ y)
      Q_dom cm ρ)
    (hPA : ∀ g x y, Q_dom g x → ShortAnsAt (wireSpec I) (ansW ∘ e.toQ) ⟨g, x⟩ y → Ans g x y)
    (hQB : IsQueryBoundP (wireEval cm ρ) (fun q => q.isRight = true) Q_cap)
    (hTouch : ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (fun q y => Ans q.1 q.2 y)
        (ramRunPhase (spec := wireSpec I) w M p fuel snap bs) →
      ∀ a ∈ c_end.touched, a < Sp)
    (hPost : ∀ out (s : RAMSnapshot numRegs) v,
      (∀ a ∈ s.touched, a < Sp) →
      v ∈ supportWhere (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) (wireEval cm ρ) →
      v ∈ gsupp I Ans (wireEval cm ρ) →
      Rel (out, s) (m v) → post out s) :
    RAMPhaseHaltsAt W w M p fuel Q_cap Sp ansW post snap bs := by
  let P_sh : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop :=
    ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)
  let Ans' : AnsPred I := fun g x y => Ans g x y ∧ P_sh ⟨g, x⟩ y
  refine ramPhaseHaltsAt_wireIso e ?_
  refine ramPhaseHaltsAt_of_where w M p fuel Q_cap Sp (ansW ∘ e.toQ) post snap bs P_sh
    (fun _ _ h => h) ?_
  obtain ⟨c0, lP, lB, lS, tP, tS, hw, gP, gS, offs, dst, room, time, hb, PreS, ptr, len, hload, hP,
    hpre, hfits, hok, hS, hhalt, hF, hsuf⟩ := hOK
  obtain ⟨F, hEqA, hJ⟩ := hok ρ hb
  have hc0 : c0.pc = 0 := ramLoad_pc hload
  have hP1 : (gP c0).pc = lP := by
    obtain ⟨⟨hpc, -⟩, -⟩ := hP.post c0 ⟨hc0, rfl⟩ (gP c0) (by simp)
    simpa using hpc
  have hB1 : BlockSpec (spec := wireSpec I) w M p lP lB (fun c => c = gP c0) (fun _ _ => True)
      (time ρ) (fun _ => Option.map Prod.snd <$> F (gP c0)) :=
    (hJ.toBlockSpec.mono (fun c hc => ⟨hc.1, by rw [hc.2]; exact ⟨hpre, hfits⟩⟩)
      (fun _ _ _ h => ⟨h.1, trivial⟩) le_rfl).congr_f (fun c hc => by rw [hc.2])
  have hexit : ∀ z, some z ∈ support (F (gP c0)) → z.2.pc = lP + lB ∧
      FrameDiscipline w enc t hb dst room (time ρ) (gP c0) z.1 z.2 ∧
      z.1 ∈ gsupp I Ans (wireEval cm ρ) := fun z hz =>
    let hp := hJ.post (gP c0) hP1 ⟨hpre, hfits⟩ z.1 z.2 hz
    ⟨hp.1, hp.2.2⟩
  have hEqA' : Option.map Prod.fst <$> guardRun I Ans' (F (gP c0)) = wireEvalA I Ans' cm ρ :=
    compOK_eq_narrow (fun _ _ _ h => h.1) cm ρ (F (gP c0)) (hEqA (gP c0))
  have hGQ1 : GuardedQueriesWithin I Ans' Q_dom (fun _ => 1) Q_cap (wireEval cm ρ) :=
    guardedQueriesWithin_one_of_qfit_and_bound Ans' Q_dom cm ρ hQfit hQB
  have hAQ : AnswersInQ (implWhere P_sh) Q_dom Ans' :=
    answersInQ_implWhere Ans' Q_dom P_sh (fun g x y hq hp => ⟨hPA g x y hq hp, hp⟩)
  have hEqSim := simulateQ_of_compOK_eq_q (implWhere P_sh) Q_dom (fun _ => 1) Ans' hAQ cm ρ
    (F (gP c0)) hEqA' hGQ1
  have hnn : none ∉ support (simulateQ (implWhere P_sh) (F (gP c0))) := by
    intro hn
    have h1 : none ∈ support (Option.map Prod.fst <$> simulateQ (implWhere P_sh) (F (gP c0))) := by
      rw [support_map]; exact ⟨none, hn, rfl⟩
    rw [hEqSim, support_map] at h1
    obtain ⟨_, -, he⟩ := h1; cases he
  have hval : ∀ z, some z ∈ support (simulateQ (implWhere P_sh) (F (gP c0))) →
      z.1 ∈ support (simulateQ (implWhere P_sh) (wireEval cm ρ)) := by
    intro z hz
    have h1 : some z.1 ∈ support (Option.map Prod.fst <$> simulateQ (implWhere P_sh)
        (F (gP c0))) := by
      rw [support_map]; exact ⟨some z, hz, rfl⟩
    rw [hEqSim, support_map] at h1
    obtain ⟨v, hv, he⟩ := h1; cases he; exact hv
  have hsufz := fun z (hz : some z ∈ support (F (gP c0))) =>
    hsuf z.1 z.2 (hexit z hz).1 (hexit z hz).2.1 (hexit z hz).2.2
  have hP' := blockSpec_supp hP
  have hB0 : BlockSpec (spec := wireSpec I) w M p (0 + lP) lB (fun c => c = gP c0)
      (fun c c' => True ∧ some c' ∈ support (Option.map Prod.snd <$> F (gP c0))) (time ρ)
      (fun _ => Option.map Prod.snd <$> F (gP c0)) := by
    rw [Nat.zero_add]; exact blockSpec_supp hB1
  have hPB := BlockSpec.seq hP' hB0 (by rintro _ _ - rfl - ⟨-, hs⟩; simpa [eq_comm] using hs)
  have hS0 : BlockSpec (spec := wireSpec I) w M p (0 + (lP + lB)) lS PreS (fun _ _ => True) tS
      (fun c => pure (some (gS c))) := by rw [Nat.zero_add]; exact hS
  have hPBS := (BlockSpec.seq (blockSpec_supp hPB) hS0 (by
    rintro _ c' - rfl hc' ⟨-, hsupp⟩
    simp only [obind_pure_some, support_map, Set.mem_image] at hsupp
    obtain ⟨o, ho, he⟩ := hsupp
    rcases o with _ | z
    · cases he
    · cases he; exact (hsufz z ho).1)).congr_f
    (f' := fun _ => Option.map (gS ∘ Prod.snd) <$> F (gP c0)) (by
      rintro _ -
      simp only [obind_pure_some]
      exact obind_map_det (F (gP c0)) Prod.snd gS)
  have hPhaseEq : simulateQ (implWhere P_sh) (ramRunPhase (spec := wireSpec I) w M p fuel snap bs) =
      Option.map (fun z : t.denote × RAMCfg numRegs =>
        (haltOut w ptr len (gS z.2), haltCfg w ptr len (gS z.2))) <$>
        simulateQ (implWhere P_sh) (F (gP c0)) := by
    have hsim : ∀ c', some c' ∈ support (simulateQ (implWhere P_sh)
          (Option.map (gS ∘ Prod.snd) <$> F (gP c0))) →
        ∃ z, some z ∈ support (simulateQ (implWhere P_sh) (F (gP c0))) ∧ gS z.2 = c' :=
      fun c' hc' => (mem_support_sim_map_some (implWhere P_sh) _ (F (gP c0)) c').mp hc'
    rw [ramRunPhase_sim_eq (implWhere P_sh) w M p fuel snap bs hload hPBS (c0 := c0) rfl ptr len
      hhalt ((none_mem_support_sim_map (implWhere P_sh) _ (F (gP c0))).not.mpr hnn)
      (fun c' hc' => by
        obtain ⟨z, hz, rfl⟩ := hsim c' hc'
        exact (hsufz z (support_simulateQ_subset (implWhere P_sh) _ hz)).2.1)
      (fun c' hc' => by
        obtain ⟨z, hz, rfl⟩ := hsim c' hc'
        exact (hsufz z (support_simulateQ_subset (implWhere P_sh) _ hz)).2.2.1)
      (hw := hw) (by omega)]
    rw [simulateQ_map, simulateQ_map, Functor.map_map]
    congr 1; funext o; cases o <;> rfl
  -- Also prove `supportWhere P_sh (ramRunPhase ...) ⊆ supportWhere (wireAnsPred Ans) (ramRunPhase ...)`
  let P_ans : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop := fun q y => Ans q.1 q.2 y
  have hPhaseEqAns : simulateQ (implWhere (spec := wireSpec I) P_ans)
        (ramRunPhase (spec := wireSpec I) w M p fuel snap bs) =
      Option.map (fun z : t.denote × RAMCfg numRegs =>
        (haltOut w ptr len (gS z.2), haltCfg w ptr len (gS z.2))) <$>
        simulateQ (implWhere (spec := wireSpec I) P_ans) (F (gP c0)) := by
    have hEqAns := simulateQ_of_compOK_eq (implWhere (spec := wireSpec I) P_ans) Ans
      (answersIn_implWhere Ans P_ans (fun _ _ _ hy => hy))
      cm ρ (F (gP c0)) (hEqA (gP c0))
    have hnnAns : none ∉ support (simulateQ (implWhere (spec := wireSpec I) P_ans)
        (F (gP c0))) := by
      intro hn
      have h1 : none ∈ support (Option.map Prod.fst <$>
          simulateQ (implWhere (spec := wireSpec I) P_ans) (F (gP c0))) := by
        rw [support_map]; exact ⟨none, hn, rfl⟩
      rw [hEqAns, support_map] at h1
      obtain ⟨_, -, he⟩ := h1; cases he
    have hsim : ∀ c', some c' ∈ support (simulateQ (implWhere (spec := wireSpec I) P_ans)
          (Option.map (gS ∘ Prod.snd) <$> F (gP c0))) →
        ∃ z, some z ∈ support (simulateQ (implWhere (spec := wireSpec I) P_ans) (F (gP c0))) ∧
          gS z.2 = c' :=
      fun c' hc' =>
        (mem_support_sim_map_some (implWhere (spec := wireSpec I) P_ans) _ (F (gP c0)) c').mp hc'
    rw [ramRunPhase_sim_eq (implWhere (spec := wireSpec I) P_ans) w M p fuel snap bs hload hPBS
      (c0 := c0) rfl ptr len hhalt
      ((none_mem_support_sim_map (implWhere (spec := wireSpec I) P_ans) _
        (F (gP c0))).not.mpr hnnAns)
      (fun c' hc' => by
        obtain ⟨z, hz, rfl⟩ := hsim c' hc'
        exact (hsufz z (support_simulateQ_subset _ _ hz)).2.1)
      (fun c' hc' => by
        obtain ⟨z, hz, rfl⟩ := hsim c' hc'
        exact (hsufz z (support_simulateQ_subset _ _ hz)).2.2.1)
      (hw := hw) (by omega)]
    rw [simulateQ_map, simulateQ_map, Functor.map_map]
    congr 1; funext o; cases o <;> rfl
  have hFzGQ0 : GuardedQueriesWithin I Ans' Q_dom (fun _ => 0) 0 (F (gP c0)) := by
    have h := PhaseQueriesLe.guardedQueriesWithin_of_compOK_eq hEqA'
      (wireEval_queriesWithin Ans' Q_dom (fun _ => 0) (fun _ => 0) cm ρ hQfit)
    rwa [comp_queries_zero] at h
  have hSubFz : supportWhere P_sh (F (gP c0)) ⊆ supportWhere P_ans (F (gP c0)) :=
    (PqCanonTouchedAt.supportWhere_sub_ans_of_guardedQueriesWithin Ans' Q_dom (fun _ => 0) hFzGQ0
      P_sh (fun g x y hq hp => ⟨hPA g x y hq hp, hp⟩)).trans
      (supportWhere_mono (fun _ _ h => h.1) _)
  have hRQ_wire : RightQueriesWithin (simulateQ (implWhere P_sh) (wireEval cm ρ)) Q_cap := by
    refine rightQueriesWithin_simulateQ_of_guarded (implWhere P_sh) ?_ ?_ Q_dom Ans' hAQ _ hGQ1
    · intro u; exact rightQueriesWithin_query_inl u 0
    · intro g x
      simp only [implWhere]
      rw [rightQueriesWithin_map_iff]
      exact rightQueriesWithin_query_inr (spec := RestrictSupport.specWhere (wireSpec I) P_sh)
        ⟨g, x⟩ 0
  have hRQ_F : RightQueriesWithin (simulateQ (implWhere P_sh) (F (gP c0))) Q_cap := by
    rw [← rightQueriesWithin_map_iff (Option.map Prod.fst), hEqSim, rightQueriesWithin_map_iff]
    exact hRQ_wire
  have hRQ_phase : RightQueriesWithin
      (simulateQ (implWhere P_sh) (ramRunPhase (spec := wireSpec I) w M p fuel snap bs)) Q_cap := by
    rw [hPhaseEq, rightQueriesWithin_map_iff]
    exact hRQ_F
  intro o ho
  have ho_sim : o ∈ support (simulateQ (implWhere P_sh)
      (ramRunPhase (spec := wireSpec I) w M p fuel snap bs)) := by
    rwa [← supportWhere_eq_support_simulateQ]
  obtain ⟨z, hz, rfl, htime⟩ := phase3_sim_halts (implWhere P_sh) w M p fuel snap bs hload hP
    (F (gP c0)) hB1 PreS (fun z hz _ => (hsufz z hz).1) hS ptr len hhalt (by omega) hnn
    (fun z hz => (hsufz z hz).2.1) (fun z hz => (hsufz z hz).2.2.1) o ho_sim
  have hzr := support_simulateQ_subset (implWhere P_sh) _ hz
  have hq_le := PhaseQueriesLe.ramRunPhase_where_queries_le P_sh w M p fuel snap bs Q_cap
    hRQ_phase ho
  have ho_ans : some (haltOut w ptr len (gS z.2), haltCfg w ptr len (gS z.2)) ∈
      supportWhere P_ans (ramRunPhase (spec := wireSpec I) w M p fuel snap bs) := by
    rw [supportWhere_eq_support_simulateQ, hPhaseEqAns, support_map]
    refine ⟨some z, ?_, rfl⟩
    rw [← supportWhere_eq_support_simulateQ]
    exact hSubFz (by rwa [supportWhere_eq_support_simulateQ])
  have ht := hTouch ho_ans
  refine ⟨_, _, rfl, by omega, hq_le, touched_card_le_of_lt ht le_rfl,
    hPost _ ⟨(haltCfg w ptr len (gS z.2)).data, (haltCfg w ptr len (gS z.2)).touched⟩ z.1 ht ?_
      (hexit z hzr).2.2 (hsufz z hzr).2.2.2⟩
  rw [supportWhere_eq_support_simulateQ]
  exact hval z hz

/-- Every honest `primSpec + sigAndDdhSpec` answer (`SigDdhAnsHonest`) satisfies
`ShortAnsAt (primSpec + sigAndDdhSpec) pqChalAnsBudget`. -/
theorem sigDdhAnsHonest_shortAnsAt :
    ∀ (q : (primSpec + sigAndDdhSpec).Domain) (a : (primSpec + sigAndDdhSpec).Range q),
      SigDdhAnsHonest q a → ShortAnsAt (primSpec + sigAndDdhSpec) pqChalAnsBudget q a :=
  PqCanonKeyIndExec.sigDdhAnsHonest_shortAnsAt

/-! ### 1d. `KernelSim1` Answer-Predicate Narrowing & Option-(b) `au_gdh` `queryCaps` Transfer -/

section AuGdhQueryCapsOfAns

set_option allowUnsafeReducibility true in
attribute [local implicit_reducible] _root_.SignalPqxdh.Costed.sigAndDdhOracle
  _root_.SignalPqxdh.Costed.pqAuthChalIface
  _root_.SignalPqxdh.Costed.pqAuthSigAndDdhIface

@[expose] def assocSigDdhPred (p : (primSpec + sigAndDdhSpec).Domain → Bool) :
    (PrimBaseSpec + sigAndDdhSpec).Domain → Bool
  | .inl (.inl _) => false
  | .inl (.inr pq) => p (.inl pq)
  | .inr sq => p (.inr sq)

private theorem liftP_sigDdh_support {α : Type} (c : ProbComp α) :
    support (pqAuthSigAndDdhIface.liftP c) = support c := by
  induction c using OracleComp.inductionOn with
  | pure _ => simp [Iface.liftP]
  | query_bind u mx ih =>
      have hs : pqAuthSigAndDdhIface.liftP (liftM (unifSpec.query u) >>= mx) =
          (liftM ((PrimBaseSpec + sigAndDdhSpec).query (.inl (.inl u))) :
            OracleComp (PrimBaseSpec + sigAndDdhSpec) (unifSpec.Range u)) >>=
            fun v => pqAuthSigAndDdhIface.liftP (mx v) := by
        dsimp only [Iface.liftP]
        rw [simulateQ_query_bind]; rfl
      rw [hs]
      ext x
      simp only [mem_support_bind_iff, support_query, Set.mem_univ, true_and]
      exact exists_congr fun v => Set.ext_iff.mp (ih v) x

private theorem isQueryBoundP_liftP_sigDdh_bind
    {P : (PrimBaseSpec + sigAndDdhSpec).Domain → Prop} [DecidablePred P]
    (hInl : ∀ u, ¬ P (.inl (.inl u))) {α β : Type} (c : ProbComp α)
    (ob : α → OracleComp (PrimBaseSpec + sigAndDdhSpec) β) (k : ℕ) :
    IsQueryBoundP (pqAuthSigAndDdhIface.liftP c >>= ob) P k ↔
      ∀ x ∈ support c, IsQueryBoundP (ob x) P k := by
  induction c using OracleComp.inductionOn with
  | pure a => simp [Iface.liftP]
  | query_bind u mx ih =>
      have hs : pqAuthSigAndDdhIface.liftP (liftM (unifSpec.query u) >>= mx) >>= ob =
          (liftM ((PrimBaseSpec + sigAndDdhSpec).query (.inl (.inl u))) :
            OracleComp (PrimBaseSpec + sigAndDdhSpec) (unifSpec.Range u)) >>=
            fun v => pqAuthSigAndDdhIface.liftP (mx v) >>= ob := by
        dsimp only [Iface.liftP]
        rw [simulateQ_query_bind, bind_assoc]; rfl
      rw [hs, isQueryBoundP_query_bind_iff]
      simp only [hInl u, not_false_eq_true, true_or, ↓reduceIte, true_and, mem_support_bind_iff,
        support_query, Set.mem_univ, true_and, ih]
      exact ⟨fun h x ⟨v, hx⟩ => h v x hx, fun h v x hx => h x ⟨v, hx⟩⟩

private theorem isQueryBoundP_eval_reSampC_sigDdh_iff {O : Ops pqAtomicSig}
    (f : SampFn pqAuthSigAndDdhIface)
    (hf : ∀ s x, support (f s x) = support (pqAuthSigAndDdhIface.smp.samp s x))
    (P : (PrimBaseSpec + sigAndDdhSpec).Domain → Prop) [DecidablePred P]
    (hInl : ∀ u, ¬ P (.inl (.inl u))) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (c : Comp O pqAuthSigAndDdhIface Γ t) (ρ : Env Γ) {β : Type}
      (ob₁ ob₂ : t.denote → OracleComp (PrimBaseSpec + sigAndDdhSpec) β),
      (∀ x ∈ support (c.eval ρ), ∀ k', IsQueryBoundP (ob₁ x) P k' ↔ IsQueryBoundP (ob₂ x) P k') →
      ∀ k, (IsQueryBoundP ((reSampC f c).eval ρ >>= ob₁) P k ↔
        IsQueryBoundP (c.eval ρ >>= ob₂) P k) := by
  intro Γ t c ρ β ob₁ ob₂ hob
  induction c generalizing β with
  | ret e =>
      intro k
      simp only [reSampC, Comp.eval, pure_bind]
      exact hob (e.eval ρ) (by simp) k
  | sample s e =>
      intro k
      dsimp only [reSampC, Comp.eval]
      change IsQueryBoundP (pqAuthSigAndDdhIface.liftP (f s (e.eval ρ)) >>= ob₁) P k ↔
        IsQueryBoundP (pqAuthSigAndDdhIface.liftP (pqAuthSigAndDdhIface.smp.samp s (e.eval ρ)) >>= ob₂) P k
      rw [isQueryBoundP_liftP_sigDdh_bind hInl, isQueryBoundP_liftP_sigDdh_bind hInl, hf s (e.eval ρ)]
      exact forall_congr' fun x => imp_congr_right fun hx =>
        hob x (by simpa [Comp.eval, liftP_sigDdh_support] using hx) k
  | query g e =>
      intro k
      dsimp only [reSampC, Comp.eval]
      change IsQueryBoundP ((pqAuthSigAndDdhIface.dec g (e.eval ρ) <$>
          (liftM ((PrimBaseSpec + sigAndDdhSpec).query (pqAuthSigAndDdhIface.enc g (e.eval ρ))) :
            OracleComp (PrimBaseSpec + sigAndDdhSpec) _)) >>= ob₁) P k ↔
        IsQueryBoundP ((pqAuthSigAndDdhIface.dec g (e.eval ρ) <$>
          (liftM ((PrimBaseSpec + sigAndDdhSpec).query (pqAuthSigAndDdhIface.enc g (e.eval ρ))) :
            OracleComp (PrimBaseSpec + sigAndDdhSpec) _)) >>= ob₂) P k
      rw [bind_map_left, bind_map_left, isQueryBoundP_query_bind_iff, isQueryBoundP_query_bind_iff]
      by_cases hp : P (pqAuthSigAndDdhIface.enc g (e.eval ρ))
      · simp only [hp, not_true_eq_false, false_or, ↓reduceIte]
        exact and_congr_right fun _ => forall_congr' fun y =>
          hob (pqAuthSigAndDdhIface.dec g (e.eval ρ) y)
            (by simp only [Comp.eval, support_map, Set.mem_image]
                exact ⟨y, by simp, rfl⟩) (k - 1)
      · simp only [hp, not_false_eq_true, true_or, ↓reduceIte, true_and]
        exact forall_congr' fun y =>
          hob (pqAuthSigAndDdhIface.dec g (e.eval ρ) y)
            (by simp only [Comp.eval, support_map, Set.mem_image]
                exact ⟨y, by simp, rfl⟩) k
  | bind c g ihc ihg =>
      intro k
      simp only [reSampC, Comp.eval, bind_assoc]
      refine ihc ρ _ _ (fun x hx k' => ihg (.cons x ρ) ob₁ ob₂ (fun y hy k'' => hob y ?_ k'') k') k
      dsimp only [Comp.eval]; rw [mem_support_bind_iff]; exact ⟨x, hx, hy⟩
  | ite b c d ihc ihd =>
      intro k
      dsimp only [reSampC, Comp.eval]; split_ifs with hb
      · exact ihc ρ ob₁ ob₂ (fun x hx k' => hob x (by simpa [Comp.eval, hb] using hx) k') k
      · exact ihd ρ ob₁ ob₂ (fun x hx k' => hob x (by simpa [Comp.eval, hb] using hx) k') k
  | caseOpt e n s ihn ihs =>
      intro k
      dsimp only [reSampC, Comp.eval]; cases he : e.eval ρ with
      | none =>
          exact ihn ρ ob₁ ob₂ (fun x hx k' => hob x (by simpa [Comp.eval, he] using hx) k') k
      | some v =>
          exact ihs (.cons v ρ) ob₁ ob₂ (fun x hx k' =>
            hob x (by simpa [Comp.eval, he] using hx) k') k
  | caseSum e l r ihl ihr =>
      intro k
      dsimp only [reSampC, Comp.eval]; cases he : e.eval ρ with
      | inl v =>
          exact ihl (.cons v ρ) ob₁ ob₂ (fun x hx k' =>
            hob x (by simpa [Comp.eval, he] using hx) k') k
      | inr v =>
          exact ihr (.cons v ρ) ob₁ ob₂ (fun x hx k' =>
            hob x (by simpa [Comp.eval, he] using hx) k') k
  | iter n e body ih =>
      dsimp only [reSampC, Comp.eval]
      suffices hL : ∀ m (a0 : _),
          (∀ y ∈ support (ReductionDsl.iterM (fun a => body.eval (.cons a ρ)) m a0),
            ∀ k', IsQueryBoundP (ob₁ y) P k' ↔ IsQueryBoundP (ob₂ y) P k') →
          ∀ k, (IsQueryBoundP (ReductionDsl.iterM (fun a => (reSampC f body).eval (.cons a ρ)) m a0 >>= ob₁) P k ↔
            IsQueryBoundP (ReductionDsl.iterM (fun a => body.eval (.cons a ρ)) m a0 >>= ob₂) P k) from
        hL n (e.eval ρ) hob
      intro m
      induction m with
      | zero =>
          intro a0 h0 k; simp only [ReductionDsl.iterM, pure_bind]
          exact h0 a0 (by simp [ReductionDsl.iterM]) k
      | succ m ihm =>
          intro a0 h0 k
          simp only [ReductionDsl.iterM, bind_assoc]
          exact ih (.cons a0 ρ) _ _ (fun a1 ha1 k' => ihm a1 (fun y hy k'' =>
            h0 y (by simp only [ReductionDsl.iterM, mem_support_bind_iff]; exact ⟨a1, ha1, hy⟩) k'') k') k
  | findM K l g ih =>
      dsimp only [reSampC, Comp.eval]
      suffices hL : ∀ (xs : List _),
          (∀ y ∈ support (ReductionDsl.findML (fun x => g.eval (.cons x ρ)) xs),
            ∀ k', IsQueryBoundP (ob₁ y) P k' ↔ IsQueryBoundP (ob₂ y) P k') →
          ∀ k, (IsQueryBoundP (ReductionDsl.findML (fun x => (reSampC f g).eval (.cons x ρ)) xs >>= ob₁) P k ↔
            IsQueryBoundP (ReductionDsl.findML (fun x => g.eval (.cons x ρ)) xs >>= ob₂) P k) from
        hL ((l.eval ρ).take K) hob
      intro xs
      induction xs with
      | nil =>
          intro h0 k; simp only [ReductionDsl.findML, pure_bind]
          exact h0 none (by simp [ReductionDsl.findML]) k
      | cons x xs ihx =>
          intro h0 k
          simp only [ReductionDsl.findML, bind_assoc]
          refine ih (.cons x ρ) _ _ (fun b hb k' => ?_) k
          cases b with
          | false =>
              exact ihx (fun y hy k'' => h0 y (by
                simp only [ReductionDsl.findML, mem_support_bind_iff]
                exact ⟨false, hb, hy⟩) k'') k'
          | true =>
              simp only [↓reduceIte, pure_bind]
              exact h0 (some x) (by
                simp only [ReductionDsl.findML, mem_support_bind_iff]
                exact ⟨true, hb, by simp⟩) k'
  | anyM K l g ih =>
      dsimp only [reSampC, Comp.eval]
      suffices hL : ∀ (xs : List _),
          (∀ y ∈ support (ReductionDsl.anyML (fun x => g.eval (.cons x ρ)) xs),
            ∀ k', IsQueryBoundP (ob₁ y) P k' ↔ IsQueryBoundP (ob₂ y) P k') →
          ∀ k, (IsQueryBoundP (ReductionDsl.anyML (fun x => (reSampC f g).eval (.cons x ρ)) xs >>= ob₁) P k ↔
            IsQueryBoundP (ReductionDsl.anyML (fun x => g.eval (.cons x ρ)) xs >>= ob₂) P k) from
        hL ((l.eval ρ).take K) hob
      intro xs
      induction xs with
      | nil =>
          intro h0 k; simp only [ReductionDsl.anyML, pure_bind]
          exact h0 false (by simp [ReductionDsl.anyML]) k
      | cons x xs ihx =>
          intro h0 k
          simp only [ReductionDsl.anyML, bind_assoc]
          refine ih (.cons x ρ) _ _ (fun b hb k' => ?_) k
          cases b with
          | false =>
              exact ihx (fun y hy k'' => h0 y (by
                simp only [ReductionDsl.anyML, mem_support_bind_iff]
                exact ⟨false, hb, hy⟩) k'') k'
          | true =>
              simp only [↓reduceIte, pure_bind]
              exact h0 true (by
                simp only [ReductionDsl.anyML, mem_support_bind_iff]
                exact ⟨true, hb, by simp⟩) k'
  | mapM K l g ih =>
      dsimp only [reSampC, Comp.eval]
      suffices hL : ∀ (xs : List _) {β' : Type}
          (ob₁' ob₂' : List _ → OracleComp (PrimBaseSpec + sigAndDdhSpec) β'),
          (∀ y ∈ support (ReductionDsl.mapML (fun x => g.eval (.cons x ρ)) xs),
            ∀ k', IsQueryBoundP (ob₁' y) P k' ↔ IsQueryBoundP (ob₂' y) P k') →
          ∀ k, (IsQueryBoundP (ReductionDsl.mapML (fun x => (reSampC f g).eval (.cons x ρ)) xs >>= ob₁') P k ↔
            IsQueryBoundP (ReductionDsl.mapML (fun x => g.eval (.cons x ρ)) xs >>= ob₂') P k) from
        hL ((l.eval ρ).take K) ob₁ ob₂ hob
      intro xs
      induction xs with
      | nil =>
          intro β' ob₁' ob₂' h0 k; simp only [ReductionDsl.mapML, pure_bind]
          exact h0 [] (by simp [ReductionDsl.mapML]) k
      | cons x xs ihx =>
          intro β' ob₁' ob₂' h0 k
          simp only [ReductionDsl.mapML, bind_assoc]
          refine ih (.cons x ρ) _ _ (fun y hy k' => ihx _ _ (fun ys hys k'' => ?_) k') k
          simp only [pure_bind]
          exact h0 (y :: ys) (by
            simp only [ReductionDsl.mapML, mem_support_bind_iff]
            exact ⟨y, hy, ys, hys, by simp⟩) k''
  | consumeFirstM K l g mk ih =>
      dsimp only [reSampC, Comp.eval]
      suffices hL : ∀ (xs : List _) {β' : Type}
          (ob₁' ob₂' : (Bool × List _) → OracleComp (PrimBaseSpec + sigAndDdhSpec) β'),
          (∀ y ∈ support (ReductionDsl.consumeFirstML (fun x => g.eval (.cons x ρ))
              (fun x => mk.eval (.cons x ρ)) xs),
            ∀ k', IsQueryBoundP (ob₁' y) P k' ↔ IsQueryBoundP (ob₂' y) P k') →
          ∀ k, (IsQueryBoundP (ReductionDsl.consumeFirstML (fun x => (reSampC f g).eval (.cons x ρ))
              (fun x => mk.eval (.cons x ρ)) xs >>= ob₁') P k ↔
            IsQueryBoundP (ReductionDsl.consumeFirstML (fun x => g.eval (.cons x ρ))
              (fun x => mk.eval (.cons x ρ)) xs >>= ob₂') P k) from
        hL ((l.eval ρ).take K) ob₁ ob₂ hob
      intro xs
      induction xs with
      | nil =>
          intro β' ob₁' ob₂' h0 k; simp only [ReductionDsl.consumeFirstML, pure_bind]
          exact h0 (false, []) (by simp [ReductionDsl.consumeFirstML]) k
      | cons x xs ihx =>
          intro β' ob₁' ob₂' h0 k
          simp only [ReductionDsl.consumeFirstML, bind_assoc]
          refine ih (.cons x ρ) _ _ (fun b hb k' => ?_) k
          cases b with
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc]
              refine ihx _ _ (fun p hp k'' => ?_) k'
              simp only [pure_bind]
              exact h0 (p.1, x :: p.2) (by
                simp only [ReductionDsl.consumeFirstML, mem_support_bind_iff]
                exact ⟨false, hb, by
                  simp only [Bool.false_eq_true, ↓reduceIte, mem_support_bind_iff]
                  exact ⟨p, hp, by simp⟩⟩) k''
          | true =>
              simp only [↓reduceIte, pure_bind]
              exact h0 (true, mk.eval (.cons x ρ) :: xs) (by
                simp only [ReductionDsl.consumeFirstML, mem_support_bind_iff]
                exact ⟨true, hb, by simp⟩) k'
  | foldM K l z g ih =>
      dsimp only [reSampC, Comp.eval]
      suffices hL : ∀ (xs : List _) (acc0 : _),
          (∀ y ∈ support (ReductionDsl.foldML (fun x acc => g.eval (.cons x (.cons acc ρ))) acc0 xs),
            ∀ k', IsQueryBoundP (ob₁ y) P k' ↔ IsQueryBoundP (ob₂ y) P k') →
          ∀ k, (IsQueryBoundP (ReductionDsl.foldML (fun x acc => (reSampC f g).eval (.cons x (.cons acc ρ))) acc0 xs >>= ob₁) P k ↔
            IsQueryBoundP (ReductionDsl.foldML (fun x acc => g.eval (.cons x (.cons acc ρ))) acc0 xs >>= ob₂) P k) from
        hL ((l.eval ρ).take K) (z.eval ρ) hob
      intro xs
      induction xs with
      | nil =>
          intro acc0 h0 k; simp only [ReductionDsl.foldML, pure_bind]
          exact h0 acc0 (by simp [ReductionDsl.foldML]) k
      | cons x xs ihx =>
          intro acc0 h0 k
          simp only [ReductionDsl.foldML, bind_assoc]
          exact ih (.cons x (.cons acc0 ρ)) _ _ (fun acc1 hacc1 k' => ihx acc1 (fun y hy k'' =>
            h0 y (by simp only [ReductionDsl.foldML, mem_support_bind_iff]; exact ⟨acc1, hacc1, hy⟩) k'') k') k

theorem isQueryBoundP_eval_reSampR_sigDdh_iff {O : Ops pqAtomicSig} {κ : Type}
    {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig}
    (f : SampFn pqAuthSigAndDdhIface)
    (hf : ∀ s x, support (f s x) = support (pqAuthSigAndDdhIface.smp.samp s x))
    (Rd : CostedReduction O pqAuthSigAndDdhIface G Cd rIn aIn aOut out)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote)
    (P : (PrimBaseSpec + sigAndDdhSpec).Domain → Prop) [DecidablePred P]
    (hInl : ∀ u, ¬ P (.inl (.inl u))) (k : ℕ) :
    IsQueryBoundP ((reSampR f Rd).eval Adv x) P k ↔
      IsQueryBoundP (Rd.eval Adv x) P k := by
  dsimp only [CostedReduction.eval, CostedReduction.impl, reSampR]
  refine isQueryBoundP_eval_reSampC_sigDdh_iff f hf P hInl Rd.init (.cons x .nil) _ _
    (fun p₀ _ k₀ => ?_) k
  suffices hA : ∀ (oa : OracleComp (unifSpec + G) aOut.denote) (s : Rd.σ.denote) (k₀ : ℕ),
      IsQueryBoundP ((simulateQ (ReductionDsl.handlerImpl (reSampC f Rd.handle)) oa).run s >>=
        fun p => (reSampC f Rd.finish).eval (.cons p.2 (.cons p.1 .nil))) P k₀ ↔
      IsQueryBoundP ((simulateQ (ReductionDsl.handlerImpl Rd.handle) oa).run s >>=
        fun p => Rd.finish.eval (.cons p.2 (.cons p.1 .nil))) P k₀ from
    hA (Adv p₀.1) p₀.2 k₀
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure b =>
      intro s k₀
      simp only [simulateQ_pure, StateT.run_pure, pure_bind]
      simpa using isQueryBoundP_eval_reSampC_sigDdh_iff f hf P hInl Rd.finish
        (.cons s (.cons b .nil)) pure pure (fun _ _ _ => Iff.rfl) k₀
  | query_bind q mx ih =>
      intro s k₀
      rcases q with u | t
      · have hs1 : (simulateQ (ReductionDsl.handlerImpl (reSampC f Rd.handle))
              (liftM ((unifSpec + G).query (.inl u)) >>= mx)).run s =
            (liftM ((PrimBaseSpec + sigAndDdhSpec).query (.inl (.inl u))) :
              OracleComp (PrimBaseSpec + sigAndDdhSpec) (unifSpec.Range u)) >>=
              fun v => (simulateQ (ReductionDsl.handlerImpl (reSampC f Rd.handle)) (mx v)).run s := by
          rw [simulateQ_query_bind]; simp [ReductionDsl.handlerImpl, StateT.run_bind, StateT.run_lift]; rfl
        have hs2 : (simulateQ (ReductionDsl.handlerImpl Rd.handle)
              (liftM ((unifSpec + G).query (.inl u)) >>= mx)).run s =
            (liftM ((PrimBaseSpec + sigAndDdhSpec).query (.inl (.inl u))) :
              OracleComp (PrimBaseSpec + sigAndDdhSpec) (unifSpec.Range u)) >>=
              fun v => (simulateQ (ReductionDsl.handlerImpl Rd.handle) (mx v)).run s := by
          rw [simulateQ_query_bind]; simp [ReductionDsl.handlerImpl, StateT.run_bind, StateT.run_lift]; rfl
        rw [hs1, hs2, bind_assoc, bind_assoc, isQueryBoundP_query_bind_iff, isQueryBoundP_query_bind_iff]
        simp only [hInl u, not_false_eq_true, true_or, ↓reduceIte, true_and]
        exact forall_congr' fun v => ih v s k₀
      · have hs1 : (simulateQ (ReductionDsl.handlerImpl (reSampC f Rd.handle))
              (liftM ((unifSpec + G).query (.inr t)) >>= mx)).run s =
            (reSampC f Rd.handle).eval (.cons s (.cons (Cd.qenc t) .nil)) >>=
              fun p => (simulateQ (ReductionDsl.handlerImpl (reSampC f Rd.handle))
                (mx (Cd.rdec t p.1))).run p.2 := by
          rw [simulateQ_query_bind]
          simp [ReductionDsl.handlerImpl, StateT.run_bind, StateT.run_mk, bind_map_left]
        have hs2 : (simulateQ (ReductionDsl.handlerImpl Rd.handle)
              (liftM ((unifSpec + G).query (.inr t)) >>= mx)).run s =
            Rd.handle.eval (.cons s (.cons (Cd.qenc t) .nil)) >>=
              fun p => (simulateQ (ReductionDsl.handlerImpl Rd.handle)
                (mx (Cd.rdec t p.1))).run p.2 := by
          rw [simulateQ_query_bind]
          simp [ReductionDsl.handlerImpl, StateT.run_bind, StateT.run_mk, bind_map_left]
        rw [hs1, hs2, bind_assoc, bind_assoc]
        exact isQueryBoundP_eval_reSampC_sigDdh_iff f hf P hInl Rd.handle
          (.cons s (.cons (Cd.qenc t) .nil)) _ _ (fun p _ k₁ => ih (Cd.rdec t p.1) p.2 k₁) k₀

theorem isQueryBoundP_of_wireBridge_sigDdh
    (f : SampFn pqAuthSigAndDdhIface)
    (p : (primSpec + sigAndDdhSpec).Domain → Bool) {α : Type}
    (oa : OracleComp (unifSpec + wireSpec (reSampI pqAuthSigAndDdhIface f)) α) {m : ℕ}
    (h : IsQueryBoundP (simulateQ (wireBridge (reSampI pqAuthSigAndDdhIface f)) oa)
      (fun q => assocSigDdhPred p q = true) m) :
    IsQueryBoundP oa (fun q => wirePred ((pqAuthSigDdhWireSecW tightWidths).reSamp f) p q = true) m := by
  let J := reSampI pqAuthSigAndDdhIface f
  induction oa using OracleComp.inductionOn generalizing m with
  | pure _ => simp
  | query_bind q mx ih =>
      rcases q with u | ⟨g, x⟩
      · have hsim : simulateQ (wireBridge J)
              (liftM ((unifSpec + wireSpec J).query (.inl u)) >>= mx) =
            (liftM ((PrimBaseSpec + sigAndDdhSpec).query (.inl (.inl u))) :
              OracleComp (PrimBaseSpec + sigAndDdhSpec) (unifSpec.Range u)) >>=
              fun v => simulateQ (wireBridge J) (mx v) := by
          rw [simulateQ_query_bind]; rfl
        rw [hsim, isQueryBoundP_query_bind_iff] at h
        have hf1 : assocSigDdhPred p (.inl (.inl u)) = false := rfl
        have hf2 : wirePred ((pqAuthSigDdhWireSecW tightWidths).reSamp f) p (.inl u) = false := rfl
        simp only [hf1, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte, true_and] at h
        rw [isQueryBoundP_query_bind_iff]
        simp only [hf2, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte, true_and]
        exact fun v => ih v (h v)
      · have hsim : simulateQ (wireBridge J)
              (liftM ((unifSpec + wireSpec J).query (.inr ⟨g, x⟩)) >>= mx) =
            (liftM ((PrimBaseSpec + sigAndDdhSpec).query (pqAuthSigAndDdhIface.enc g x)) :
              OracleComp (PrimBaseSpec + sigAndDdhSpec) _) >>=
              fun a => simulateQ (wireBridge J)
                (mx (pqAuthSigAndDdhIface.dec g x a)) := by
          rw [simulateQ_query_bind]
          simp [wireBridge, wireSpec]
          rfl
        rw [hsim, isQueryBoundP_query_bind_iff] at h
        have hpeq : assocSigDdhPred p (pqAuthSigAndDdhIface.enc g x) =
            wirePred ((pqAuthSigDdhWireSecW tightWidths).reSamp f) p (.inr ⟨g, x⟩) := by
          rcases g with _ | (_ | ⟨⟩) <;> rfl
        have hsurj : ∀ y : (pqAuthSigAndDdhIface.cod g).denote,
            ∃ a, pqAuthSigAndDdhIface.dec g x a = y := by
          intro y
          rcases g with t | (m0 | ⟨⟩)
          · exact ⟨pqAuthSigDdhAnsBridge.ansFwd (.inl t) x y,
              pqAuthSigDdhAnsBridge.back_fwd (.inl t) x y⟩
          · exact ⟨y, rfl⟩
          · exact ⟨y, rfl⟩
        rw [isQueryBoundP_query_bind_iff]
        by_cases hp : wirePred ((pqAuthSigDdhWireSecW tightWidths).reSamp f) p (.inr ⟨g, x⟩) = true
        · rw [hpeq] at h
          simp only [hp, not_true_eq_false, false_or, ↓reduceIte] at h ⊢
          refine ⟨h.1, fun y => ?_⟩
          obtain ⟨a, ha⟩ := hsurj y
          exact ih y (by rw [← ha]; exact h.2 a)
        · have hpf : wirePred ((pqAuthSigDdhWireSecW tightWidths).reSamp f) p (.inr ⟨g, x⟩) = false :=
            Bool.eq_false_iff.mpr hp
          rw [hpeq] at h
          simp only [hpf, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte, true_and] at h ⊢
          intro y
          obtain ⟨a, ha⟩ := hsurj y
          exact ih y (by rw [← ha]; exact h a)

end AuGdhQueryCapsOfAns

end StaticAndPhaseBridges

/-! ## §2a. Truncating `Auth.gdh` Normalizer (`localCanonAuTGdhR`) Static, Cost, & `queryCaps` Bridges -/

section TruncNormalizerBridges

open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT (canonAuTruncC canonAuTruncR)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll gsupp_finite_of_ansFinite)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (compReq_le_nodes)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF_extR)
open Computational.Proofs.WordRAM.Compile.PqMFTightAuth (pqAuthTightCompLen compLen_pqECNatReSamp_le
  of_authPhaseB authPhaseB_clampPhase1 compNB_clampPhase1 a1g2H_init_pb a1g2H_handle_pb
  a1g2H_finish_pb pqAuthTightCompLen_reSampC compNodes_reSampC)
open Computational.Proofs.WordRAM.Compile.PqMFNodesKeyInd (compNodes_le_of_nb)
open Computational.Proofs.WordRAM.Compile.PqMFNodesAuth1 (a1g2H_init_nb a1g2H_handle_nb
  a1g2H_finish_nb)

/-- Canonical truncating `Auth.gdh` reduction (`rfl`-equal to `CanonAuFuelsT.canonAuTGdhR`). -/
@[expose] def localCanonAuTGdhR (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :=
  reSampR (pqBaseSampFn w hw) (canonAuTruncR tightWidths (clampIn1 (a1g2KindProgH S b)))

theorem localCanonAuTGdhR_eq_canonAuTGdhR (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :
    localCanonAuTGdhR S b w hw =
      Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT.canonAuTGdhR S b w hw :=
  rfl

private theorem finite_list_bool_len_le : ∀ n : ℕ, {bs : List Bool | bs.length ≤ n}.Finite
  | 0 => by
      refine (Set.finite_singleton ([] : List Bool)).subset ?_
      intro bs hbs
      have h0 : bs.length ≤ 0 := hbs
      simp [List.length_eq_zero_iff.mp (Nat.le_zero.mp h0)]
  | n + 1 => by
      have ih := finite_list_bool_len_le n
      refine ((Set.finite_singleton ([] : List Bool)).union
        ((ih.image (false :: ·)).union (ih.image (true :: ·)))).subset ?_
      intro bs hbs
      cases bs with
      | nil => exact Or.inl (by simp)
      | cons hd tl =>
          have htl : tl.length ≤ n := by
            have h1 : (hd :: tl).length ≤ n + 1 := hbs
            simp only [List.length_cons] at h1; omega
          cases hd
          · exact Or.inr (Or.inl ⟨tl, htl, rfl⟩)
          · exact Or.inr (Or.inr ⟨tl, htl, rfl⟩)

/-- **`GsuppFiniteAll` for per-tag `nativeAnsAG pqAuthSigDdhAnsBridge capG`** over any re-sampled
`reSampI pqAuthSigAndDdhIface f`. -/
theorem gsuppFiniteAll_authSigDdh_nativeAnsAG (f : SampFn pqAuthSigAndDdhIface)
    (capG : pqAuthSigAndDdhIface.Tag → ℕ) :
    GsuppFiniteAll (reSampI pqAuthSigAndDdhIface f)
      (nativeAnsAG (ansBridgeReSamp pqAuthSigDdhAnsBridge f) capG) := by
  refine gsupp_finite_of_ansFinite (I := reSampI pqAuthSigAndDdhIface f) _ fun g x => ?_
  have hinj : Function.Injective (layEnc sEnc (pqAuthSigDdhAnsBridge.codLay g)) :=
    AuthGapDhReach.pqAuthSigDdh_layEnc_injective g x
  refine Set.Finite.of_finite_image ?_ hinj.injOn
  refine (finite_list_bool_len_le (capG g)).subset ?_
  rintro _ ⟨y, hy, rfl⟩
  exact hy

/-- Compiled `compLen` (`60000 / 2400000 / 400000 < 2 ^ 22`) and `compReq ≤ 2000000` bounds for all
3 phases of `localCanonAuTGdhR` over `(pqAuthEMF w, pqECNatAuthSigDdhCapG w hw cap)`. -/
theorem localCanonAuTGdh_phases_le_cap (S : Setup) (b : QueryBudget) {w : ℕ}
    (hw64 : 64 ≤ w) (cap : ℕ) :
    let hw0 : 0 < w := by omega
    let EC := pqECNatAuthSigDdhCapG w hw0 cap
    let R := localCanonAuTGdhR S b w hw0
    (compLen (pqAuthEMF w) EC R.init ≤ 60000 ∧ compReq (pqAuthEMF w) EC R.init ≤ 2000000) ∧
    (compLen (pqAuthEMF w) EC R.handle ≤ 2400000 ∧ compReq (pqAuthEMF w) EC R.handle ≤ 2000000) ∧
    (compLen (pqAuthEMF w) EC R.finish ≤ 400000 ∧ compReq (pqAuthEMF w) EC R.finish ≤ 2000000) := by
  intro hw0 EC R
  let f := pqBaseSampFn w hw0
  let P0 := clampIn1 (a1g2KindProgH S b)
  have hPh : ∀ {L0 S0 Q0 N0 Lcap : ℕ} {Γ t}
      (c0 : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t),
      Computational.Proofs.WordRAM.Compile.PqMFTightAuth.authPhaseB L0 S0 Q0 c0 = true →
      Computational.Proofs.WordRAM.Compile.PqMFNodesKeyInd.compNB N0 c0 = true →
      L0 + 900 * Q0 ≤ Lcap → 7 * (N0 + 40 * Q0) ≤ 2000000 →
      compLen (pqAuthEMF w) EC (reSampC f (canonAuTruncC tightWidths c0)) ≤ Lcap ∧
        compReq (pqAuthEMF w) EC (reSampC f (canonAuTruncC tightWidths c0)) ≤ 2000000 := by
    intro L0 S0 Q0 N0 Lcap Γ t c0 hPB hNB hLc hRc
    obtain ⟨pL, _, pQ⟩ := of_authPhaseB hPB
    have mN := compNodes_le_of_nb hNB
    obtain ⟨_, _, _, hN, hT⟩ :=
      Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT.canonKiTruncC_auth_stats tightWidths c0
    let EC0 := KernelSimCompile.pqECNatReSamp w hw0 f rfl (pqAuthSigDdhQuerySer (w := w) hw0) cap
    have hLenEq : compLen (pqAuthEMF w) EC (reSampC f (canonAuTruncC tightWidths c0)) =
        compLen (pqAuthEMF w) EC0 (reSampC f (canonAuTruncC tightWidths c0)) :=
      PqCanonKiGdhPhase.compLen_pqECNatReSampG_eq (I := pqAuthSigAndDdhIface) (pqAuthEMF w) w
        hw0 f rfl (pqAuthSigDdhQuerySer (w := w) hw0) (auAuthSigDdhCapG cap) cap _
    have hReqEq : compReq (pqAuthEMF w) EC (reSampC f (canonAuTruncC tightWidths c0)) =
        compReq (pqAuthEMF w) EC0 (reSampC f (canonAuTruncC tightWidths c0)) :=
      PqCanonKiGdhPhase.compReq_pqECNatReSampG_eq (I := pqAuthSigAndDdhIface) (pqAuthEMF w) w
        hw0 f rfl (pqAuthSigDdhQuerySer (w := w) hw0) (auAuthSigDdhCapG cap) cap _
    have cL : compLen (pqAuthEMF w) EC0 (reSampC f (canonAuTruncC tightWidths c0)) ≤
        pqAuthTightCompLen (reSampC f (canonAuTruncC tightWidths c0)) :=
      compLen_pqECNatReSamp_le (cap := cap) hw64 f rfl
        (pqAuthSigDdhQuerySer (w := w) hw0) (reSampC f (canonAuTruncC tightWidths c0))
    have cR : compReq (pqAuthEMF w) EC0 (reSampC f (canonAuTruncC tightWidths c0)) ≤
        7 * compNodes (reSampC f (canonAuTruncC tightWidths c0)) :=
      compReq_le_nodes (pqAuthEMF w) EC0 (by decide) (pqAuthEMF_extR w hw64)
        (KernelSimCompile.pqECNatReSamp_extRC w hw0 f rfl (pqAuthSigDdhQuerySer (w := w) hw0) cap) _
    simp only [pqAuthTightCompLen_reSampC] at cL
    simp only [compNodes_reSampC] at cR
    have h1 : pqAuthTightCompLen (canonAuTruncC tightWidths c0) ≤ L0 + 900 * Q0 :=
      le_trans hT (Nat.add_le_add pL (Nat.mul_le_mul_left _ pQ))
    have h2 : compNodes (canonAuTruncC tightWidths c0) ≤ N0 + 40 * Q0 :=
      le_trans hN (Nat.add_le_add mN (Nat.mul_le_mul_left _ pQ))
    exact ⟨by omega, by omega⟩
  exact ⟨hPh P0.init (authPhaseB_clampPhase1 (a1g2H_init_pb S b))
      (compNB_clampPhase1 (a1g2H_init_nb S b)) (by decide) (by decide),
    hPh P0.handle (a1g2H_handle_pb S b) (a1g2H_handle_nb S b) (by decide) (by decide),
    hPh P0.finish (a1g2H_finish_pb S b) (a1g2H_finish_nb S b) (by decide) (by decide)⟩

end TruncNormalizerBridges

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimCore
