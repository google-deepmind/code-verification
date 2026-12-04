/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidCost  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimCore  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXArms  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonestReach  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuHeadlineT  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGapDhReach  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthChalLeaf  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthC3aRes  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompXBExact  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.GsuppFiniteA  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.ExprCompile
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
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst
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
# Canonical `Auth.gdh` (`canonAuTGdhR`) `NoDhSecretsAuth` & Per-Phase Query Counts (`AuthGdhSimMidNq`)

Untrusted, proofs only (`Computational/Proofs/`). Sub-module of the `AuthGdhSimMid`
`Auth.gdh` (`canonAuTGdhR`) simulation and resource bridge.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidNq

open OracleComp OracleSpec
open _root_.ReductionDsl (Comp Env Expr PB Ty pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery Bytes QueryBudget Setup authMaxWireLen)
open _root_.SignalPqxdh.Costed (AuthPTag FirstMsgPTag authCodec pqAuthSigAndDdhIface
  sigAndDdhOracle)
open _root_.SignalPqxdh.Security (authChalIfaceDdhQueryWeight authChalIfacePrimQueryWeight
  authChalIfaceSigQueryWeight authQueryKind samplerZeroQueryWeight stepCostBudgetRAM
  stepCostBudgetSplitRAM)
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename_queries mapComp_queries_le tlAuthSigDdh
  tlAuthSigDdh_ddhW tlAuthSigDdh_primW)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  dispatchAuthQ)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (a1g2KindFinish
  a1g2KindInit a1g2ShadowStTy a1gArm_corrupt a1gArm_genOPK a1gArm_initPrin a1gArm_recv
  a1gArm_registerKey a1gArm_revealDh a1gArm_roQuery fgExtract2K liftGdh1)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (a1g2KindHandleH
  a1g2KindProgH a1gArm_genSPKH a1gArm_roRootQueryH a1gArm_sendH)
open Computational.Proofs.WordRAM.Compile.Interface (gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthSigDdhAnsBridge)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsAuth)
open Computational.Proofs.WordRAM.Form1.AuthNoDhSecrets (EnvAvoidsDh avoidsDhSecrets_of_not_contains
  compNoDhB_sound)
open Computational.Proofs.WordRAM.Form1.PqTagCapLeavesClosed (a1g2H_noDh_handle)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn pqBaseSampFn_deq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (CanonWidths ansBridgeReSamp
  canonAuthPTagQuery canonAuthSigDdhQuery mapQueryComp tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampIn1 clampPhase1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (pqCanonQFix pqCanonQKind)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthSigDdhCapG nativeAnsAG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimCore (a1gArm_sendH_sig_ddh_le
  clampPhase1_queries_unit containsDh_a1g2ShadowStTy containsDh_authQT containsDh_pqAuthSigDdh_cod
  containsDh_pqAuthSigDdh_smp liftGdh1_queries_eq noDhSecretsAuth_of_avoids
  pqAuthSigDdh_queries_unit_le reSampC_queries_unit wireEval_isQueryBoundP_nq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonTruncE (truncE)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT (canonAuTruncC canonAuTruncQuery
  canonAuTruncR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc (KiTruncTag truncQ canonKiTruncQuery
  canonKiTruncC_queries)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (PBT castPB widenPBE widenSigDom
  widenSpqrRecvDom widenDmkDom widenAeadDom mapQueryComp mapQueryRed)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidCost (localCanonAuTGdhR)

/-- Unconditional `NoDhSecretsAuth` on every guarded-support response of
`(localCanonAuTGdhR S b w hw).handle` at `auAuthSigDdhCapG cap`. -/
theorem localCanonAuTGdh_handle_noDhSecrets (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w)
    (cap : ℕ) (s : a1g2ShadowStTy.denote) (q : (authCodec S).Q.denote) :
    ∀ v ∈ gsupp (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw))
      (nativeAnsAG (ansBridgeReSamp pqAuthSigDdhAnsBridge (pqBaseSampFn w hw))
        (auAuthSigDdhCapG cap))
      (wireEval (localCanonAuTGdhR S b w hw).handle (.cons s (.cons q .nil))),
      NoDhSecretsAuth v.1 := by
  let f : SampFn pqAuthSigAndDdhIface := pqBaseSampFn w hw
  have hfs : ∀ sm x, support (f sm x) ⊆ support (pqAuthSigAndDdhIface.smp.samp sm x) := by
    intro sm x; rw [support_eq_of_evalDistEq (pqBaseSampFn_deq w hw sm x)]
  have hCap : ∀ g, auAuthSigDdhCapG cap (CanonAuthLeafOK.canonAuthSigDdhTag tightWidths g) ≤
      auAuthSigDdhCapG cap g := by
    rintro ((pt | fm) | (_ | ⟨⟩))
    · cases pt <;> exact le_rfl
    · cases fm <;> exact le_rfl
    · exact le_rfl
    · exact le_rfl
  have hEnv : EnvAvoidsDh (.cons s (.cons q .nil)) :=
    ⟨avoidsDhSecrets_of_not_contains _ containsDh_a1g2ShadowStTy s,
     avoidsDhSecrets_of_not_contains _ (containsDh_authQT S) q, trivial⟩
  intro v hv
  have hv0 := AuthGdhDynXArms.gsupp_canonKiTruncReSamp_authG tightWidths (auAuthSigDdhCapG cap) f hfs hCap
    (a1g2KindProgH S b).handle (CanonCompInst.a1g2H_inRange S b).handle (.cons s (.cons q .nil)) hv
  have hav := compNoDhB_sound containsDh_pqAuthSigDdh_smp containsDh_pqAuthSigDdh_cod
    (nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG cap)) (a1g2KindProgH S b).handle
    (.cons s (.cons q .nil)) hEnv (a1g2H_noDh_handle S b) v hv0
  exact noDhSecretsAuth_of_avoids hav.2.1

private theorem canonKiTruncC_queries_unit (W : CanonWidths) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t),
      (canonAuTruncC W c).queries (fun _ => 1) (fun _ => 0) =
        c.queries (fun _ => 1) (fun _ => 0)
  | _, _, .ret _ | _, _, .sample _ _ => rfl
  | _, _, .query g e => by
      rcases g with (pt | fm) | (m | ⟨⟩)
      · cases pt
        case isCanonical => rfl
        all_goals exact canonKiTruncC_queries W (wt := fun _ => 1) (ws := fun _ => 0) (fun _ => rfl) (fun _ => rfl) (.query (Sum.inl (Sum.inl _)) e)
      · exact canonKiTruncC_queries W (wt := fun _ => 1) (ws := fun _ => 0) (fun _ => rfl) (fun _ => rfl) (.query (Sum.inl (Sum.inr fm)) e)
      · exact canonKiTruncC_queries W (wt := fun _ => 1) (ws := fun _ => 0) (fun _ => rfl) (fun _ => rfl) (.query (Sum.inr (Sum.inl m)) e)
      · rfl
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      have ih1 := canonKiTruncC_queries_unit W c; have ih2 := canonKiTruncC_queries_unit W k
      dsimp only [canonAuTruncC] at ih1 ih2 ⊢; simp [mapQueryComp, Comp.queries, ih1, ih2]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      have ih := canonKiTruncC_queries_unit W b
      dsimp only [canonAuTruncC] at ih ⊢; simp [mapQueryComp, Comp.queries, ih]

/-- Unconditional `.isRight` query-count bound (`≤ pqCanonQFix`) on `(localCanonAuTGdhR S b w hw).init`. -/
theorem localCanonAuTGdh_init_nq_le (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w)
    (x : Bytes × Bytes) :
    IsQueryBoundP (wireEval (localCanonAuTGdhR S b w hw).init (.cons x .nil))
      (fun q => q.isRight = true) (pqCanonQFix S b (b.q_ro + b.q_roRoot)) := by
  change IsQueryBoundP
    (wireEval (reSampC (pqBaseSampFn w hw)
      (canonAuTruncC tightWidths (clampPhase1 (a1g2KindInit S b)))) (.cons x .nil))
    (fun q => q.isRight = true) (pqCanonQFix S b (b.q_ro + b.q_roRoot))
  refine (wireEval_isQueryBoundP_nq _ _).mono ?_
  rw [reSampC_queries_unit, canonKiTruncC_queries_unit, clampPhase1_queries_unit]
  have hu := pqAuthSigDdh_queries_unit_le (a1g2KindInit S b)
  have hp := Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCost.a1g2KindInit_prim_eq S b
  have hs := Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCost.a1g2KindInit_sig_eq S b
  have hd := Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCost.a1g2KindInit_ddh_eq S b
  exact (hu.trans (by rw [hp, hs, hd])).trans (Nat.zero_le _)

/-- Unconditional `.isRight` query-count bound (`≤ pqCanonQFix`) on `(localCanonAuTGdhR S b w hw).finish`. -/
theorem localCanonAuTGdh_finish_nq_le (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w)
    (s : a1g2ShadowStTy.denote) (flag : Bool) :
    IsQueryBoundP (wireEval (localCanonAuTGdhR S b w hw).finish (.cons s (.cons flag .nil)))
      (fun q => q.isRight = true) (pqCanonQFix S b (b.q_ro + b.q_roRoot)) := by
  change IsQueryBoundP
    (wireEval (reSampC (pqBaseSampFn w hw)
      (canonAuTruncC tightWidths (a1g2KindFinish S b))) (.cons s (.cons flag .nil)))
    (fun q => q.isRight = true) (pqCanonQFix S b (b.q_ro + b.q_roRoot))
  refine (wireEval_isQueryBoundP_nq _ _).mono ?_
  rw [reSampC_queries_unit, canonKiTruncC_queries_unit]
  let F := AuthKindFuels.ofBudget S b
  have hu := pqAuthSigDdh_queries_unit_le (a1g2KindFinish S b)
  have hSig := Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCost.a1g2KindFinish_sig_eq S b
  have hDdh : (a1g2KindFinish S b).queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤
      F.M_off + F.M_dh + F.M_sess := by
    have hLift := liftGdh1_queries_eq (fgExtract2K S F)
      (.fst (.fst (.v0 : Expr pqAtomicOps [a1g2ShadowStTy, .bool] _))) authChalIfaceDdhQueryWeight
    change (liftGdh1 (fgExtract2K S F) (.fst (.fst .v0))).queries
      authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ _
    rw [hLift]
    refine (mapComp_queries_le tlAuthSigDdh
      _root_.SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight
      _root_.SignalPqxdh.LegacyCosted.samplerZeroQueryWeight
      authChalIfaceDdhQueryWeight tlAuthSigDdh_ddhW _).trans ?_
    have hW : _root_.SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight =
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.wDdh1Key := by
      funext t; rcases t with _ | (_ | _) <;> rfl
    have hWS : _root_.SignalPqxdh.LegacyCosted.samplerZeroQueryWeight =
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.wsZero1Key := rfl
    rw [hW, hWS, _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.a1g_liftGdhComp_queries_ddh]
    simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.queries_queryDdh_chal,
      fgExtract2K, _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.findMap2C,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.logScan2C,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.respCand2C,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.initDh1Cand2C,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.caseOptV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.findMV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.mapMV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.foldMV,
      Comp.iteC, Comp.letC, Comp.queryPrimC,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.gdhChalW, Comp.queries]
    repeat' first
      | simp (discharger := clear *- ; omega) only [Nat.max_eq_right]
      | simp (discharger := clear *- ; omega) only [Nat.max_eq_left]
    omega
  have hPrim : (a1g2KindFinish S b).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      4 * F.M_dh + 2 * F.M_sess := by
    have hLift := liftGdh1_queries_eq (fgExtract2K S F)
      (.fst (.fst (.v0 : Expr pqAtomicOps [a1g2ShadowStTy, .bool] _))) authChalIfacePrimQueryWeight
    change (liftGdh1 (fgExtract2K S F) (.fst (.fst .v0))).queries
      authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ _
    rw [hLift]
    refine (mapComp_queries_le tlAuthSigDdh
      _root_.SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight
      _root_.SignalPqxdh.LegacyCosted.samplerZeroQueryWeight
      authChalIfacePrimQueryWeight tlAuthSigDdh_primW _).trans ?_
    have hW : _root_.SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight =
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.wPrim1Key := by
      funext t; rcases t with _ | _ <;> rfl
    have hWS : _root_.SignalPqxdh.LegacyCosted.samplerZeroQueryWeight =
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.wsZero1Key := rfl
    rw [hW, hWS, _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.a1g_liftGdhComp_queries_prim]
    simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.queries_queryDdh_prim,
      fgExtract2K, _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.findMap2C,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.logScan2C,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.respCand2C,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.initDh1Cand2C,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.caseOptV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.findMV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.mapMV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.foldMV,
      Comp.iteC, Comp.letC, Comp.queryPrimC,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.gdhPrimW, Comp.queries]
    repeat' first
      | simp (discharger := clear *- ; omega) only [Nat.max_eq_right]
      | simp (discharger := clear *- ; omega) only [Nat.max_eq_left]
    omega
  have hfin : Comp.queries (I := pqAuthSigAndDdhIface) (fun _ => 1) (fun _ => 0)
      (a1g2KindFinish S b) ≤ F.M_off + 5 * F.M_dh + 3 * F.M_sess := hu.trans (by omega)
  refine hfin.trans (le_min ?_ ?_)
  · have hOff : F.M_off ≤ b.q_total := Nat.min_le_right _ _
    have hDh : F.M_dh ≤ min b.q_total S.N_dh :=
      le_min (le_trans (Nat.min_le_left _ _) (Nat.min_le_right _ _)) (Nat.min_le_right _ _)
    have hSess : F.M_sess ≤ min b.q_total S.N_sess_tot :=
      le_min (le_trans (Nat.min_le_left _ _) (Nat.min_le_right _ _)) (Nat.min_le_right _ _)
    have hTerm1 : F.M_off ≤
        (2 ^ 16 + 64 * ((authMaxWireLen : ℕ) - 32)) * (b.q_total + 1) * (b.q_total + 1) := by
      have h1 : F.M_off ≤ b.q_total + 1 := by omega
      have h2 : b.q_total + 1 ≤
          (2 ^ 16 + 64 * ((authMaxWireLen : ℕ) - 32)) * (b.q_total + 1) :=
        Nat.le_mul_of_pos_left _ (by decide)
      have h3 : (2 ^ 16 + 64 * ((authMaxWireLen : ℕ) - 32)) * (b.q_total + 1) ≤
          (2 ^ 16 + 64 * ((authMaxWireLen : ℕ) - 32)) * (b.q_total + 1) * (b.q_total + 1) :=
        Nat.le_mul_of_pos_right _ (by omega)
      exact h1.trans (h2.trans h3)
    have hTerm2 : 5 * F.M_dh + 3 * F.M_sess ≤
        2 ^ 15 * (b.q_total + 1) * (min b.q_total S.N_dh + min b.q_total S.N_sess_tot) := by
      have hsum : 5 * F.M_dh + 3 * F.M_sess ≤
          5 * (min b.q_total S.N_dh + min b.q_total S.N_sess_tot) := by omega
      have hmul : 5 * (min b.q_total S.N_dh + min b.q_total S.N_sess_tot) ≤
          (2 ^ 15 * (b.q_total + 1)) * (min b.q_total S.N_dh + min b.q_total S.N_sess_tot) :=
        Nat.mul_le_mul_right _ (by omega)
      exact hsum.trans hmul
    unfold stepCostBudgetRAM
    dsimp only
    rw [Nat.add_assoc]
    exact (Nat.add_le_add hTerm1 hTerm2).trans
      (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
  · unfold stepCostBudgetSplitRAM
    dsimp only [F, AuthKindFuels.ofBudget]
    set mOn := min b.q_on b.q_total
    set mOff := min (b.q_ro + b.q_roRoot) b.q_total
    have h3 : mOff ≤ 2 ^ 13 * (mOff + mOn) * ((Nat.log 2 (mOff + 2 * mOn + 1) + 1) + 4) := by
      have ha : mOff ≤ mOff + mOn := Nat.le_add_right _ _
      have hb : 1 ≤ (Nat.log 2 (mOff + 2 * mOn + 1) + 1) + 4 := by omega
      have hm := Nat.mul_le_mul (Nat.mul_le_mul_left (2 ^ 13) ha) hb
      omega
    have h4 : 5 * min mOn S.N_dh + 3 * min mOn S.N_sess_tot ≤
        2 ^ 15 * (mOn + 1) * (min mOn S.N_dh + min mOn S.N_sess_tot) := by
      have hm : 5 * (min mOn S.N_dh + min mOn S.N_sess_tot) ≤
          2 ^ 15 * (mOn + 1) * (min mOn S.N_dh + min mOn S.N_sess_tot) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    omega

/-- Unconditional per-kind `.isRight` query-count bound (`≤ pqCanonQKind`) on
`(localCanonAuTGdhR S b w hw).handle` for every `t : AuthQuery S`. -/
theorem localCanonAuTGdh_handle_nq_le (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w)
    (s : a1g2ShadowStTy.denote) (t : AuthQuery S) (kk : Fin 2)
    (hkk : authQueryKind t = kk.val) :
    IsQueryBoundP
      (wireEval (localCanonAuTGdhR S b w hw).handle (.cons s (.cons ((authCodec S).qenc t) .nil)))
      (fun q => q.isRight = true)
      (pqCanonQKind S b (b.q_ro + b.q_roRoot) kk) := by
  let f : SampFn pqAuthSigAndDdhIface := pqBaseSampFn w hw
  let F := AuthKindFuels.ofBudget S b
  have hKOn : F.K_on = min b.q_on b.q_total := AuthKindFuels.K_on_eq_M_on S b
  have hMdh : min F.K_on S.N_dh = min (min b.q_on b.q_total) S.N_dh :=
    AuthKindFuels.min_K_on_N_dh S b
  have hKRo : F.K_ro ≤ min (b.q_ro + b.q_roRoot) b.q_total + min b.q_on b.q_total :=
    Nat.min_le_right _ _
  have hArm0 : ∀ {Γ : List (Ty pqAtomicSig)}
      (arm : Comp pqAtomicOps pqAuthSigAndDdhIface Γ
        (.prod (authCodec S).R a1g2ShadowStTy)),
      arm.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
        174 + 30 * min F.K_on S.N_dh →
      arm.queries authChalIfaceSigQueryWeight samplerZeroQueryWeight ≤ 2 →
      arm.queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ 5 * F.K_ro + 20 →
      Comp.queries (I := pqAuthSigAndDdhIface) (fun _ => 1) (fun _ => 0) arm ≤
        pqCanonQKind S b (b.q_ro + b.q_roRoot) 0 := by
    intro _ arm hp hs hd
    refine (pqAuthSigDdh_queries_unit_le arm).trans ?_
    dsimp only [pqCanonQKind, Matrix.cons_val_zero]
    omega
  have hArm1 : ∀ {Γ : List (Ty pqAtomicSig)}
      (arm : Comp pqAtomicOps pqAuthSigAndDdhIface Γ
        (.prod (authCodec S).R a1g2ShadowStTy)),
      arm.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 4 →
      arm.queries authChalIfaceSigQueryWeight samplerZeroQueryWeight = 0 →
      arm.queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ 4 * F.K_on →
      Comp.queries (I := pqAuthSigAndDdhIface) (fun _ => 1) (fun _ => 0) arm ≤
        pqCanonQKind S b (b.q_ro + b.q_roRoot) 1 := by
    intro _ arm hp hs hd
    refine (pqAuthSigDdh_queries_unit_le arm).trans ?_
    dsimp only [pqCanonQKind, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons]
    omega
  change IsQueryBoundP
    (wireEval (reSampC f (canonAuTruncC tightWidths (a1g2KindHandleH S b)))
      (.cons s (.cons ((authCodec S).qenc t) .nil)))
    (fun q => q.isRight = true)
    (pqCanonQKind S b (b.q_ro + b.q_roRoot) kk)
  have hPre : ∀ {Γ : List (Ty pqAtomicSig)} (arm : Comp pqAtomicOps pqAuthSigAndDdhIface Γ (.prod (authCodec S).R a1g2ShadowStTy))
      (ρ : Env Γ) (B : ℕ), arm.queries (fun _ => 1) (fun _ => 0) ≤ B →
      IsQueryBoundP (wireEval (reSampC f (canonAuTruncC tightWidths arm)) ρ) (fun q => q.isRight = true) B := by
    intro _ arm ρ B hB
    exact (wireEval_isQueryBoundP_nq _ _).mono (by rw [reSampC_queries_unit, canonKiTruncC_queries_unit]; exact hB)
  have hPreR : ∀ {Γ Δ : List (Ty pqAtomicSig)} (ξ : ∀ {a}, ReductionDsl.Var Γ a → ReductionDsl.Var Δ a)
      (arm : Comp pqAtomicOps pqAuthSigAndDdhIface Γ (.prod (authCodec S).R a1g2ShadowStTy))
      (ρ : Env Δ) (B : ℕ), arm.queries (fun _ => 1) (fun _ => 0) ≤ B →
      IsQueryBoundP (wireEval (reSampC f (canonAuTruncC tightWidths (Computational.Proofs.SignalPqxdh.AtomicLift.compRename ξ arm))) ρ)
        (fun q => q.isRight = true) B := by
    intro _ _ ξ arm ρ B hB
    exact hPre _ ρ B (by rw [compRename_queries]; exact hB)
  cases t with
  | initPrin u =>
      fin_cases kk; swap; · simp [authQueryKind] at hkk
      exact hPre (a1gArm_initPrin F) _ _ (hArm0 _ (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn.a1gArm_initPrin_prim_le S F)
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn.a1gArm_initPrin_sig_le F)
        ((Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn.a1gArm_initPrin_ddh_le F).trans (by omega)))
  | corruptIK u =>
      fin_cases kk; swap; · simp [authQueryKind] at hkk
      exact hPreR _ (a1gArm_corrupt F) _ _ (hArm0 _ (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn.a1gArm_corrupt_prim_le S F)
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn.a1gArm_corrupt_sig_le F)
        ((Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn.a1gArm_corrupt_ddh_le F).trans (by omega)))
  | genSPK u j =>
      fin_cases kk; swap; · simp [authQueryKind] at hkk
      exact hPreR _ (a1gArm_genSPKH F) _ _ (hArm0 _ ((AuthGdhSimCore.a1gArm_genSPKH_prim_le F).trans (by omega))
        (Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhChalBoundsH.a1gArm_genSPKH_sig_le F)
        ((Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhChalBoundsH.a1gArm_genSPKH_ddh_le F).trans (by omega)))
  | genOPK u j o =>
      fin_cases kk; swap; · simp [authQueryKind] at hkk
      exact hPreR _ (a1gArm_genOPK F) _ _ (hArm0 _ (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn.a1gArm_genOPK_prim_le S F)
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn.a1gArm_genOPK_sig_le F)
        ((Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn.a1gArm_genOPK_ddh_le F).trans (by omega)))
  | sendOPK u i bnd m0 m1 =>
      fin_cases kk; swap; · simp [authQueryKind] at hkk
      obtain ⟨hs, hd⟩ := a1gArm_sendH_sig_ddh_le S F true
      exact hPreR _ (a1gArm_sendH S F true) _ _ (hArm0 _ (Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhBoundsH.a1gArm_sendH_prim_le S F true)
        (Nat.le_trans (le_of_eq hs) (Nat.zero_le 2)) hd)
  | sendNoOPK u i bnd m0 m1 =>
      fin_cases kk; swap; · simp [authQueryKind] at hkk
      obtain ⟨hs, hd⟩ := a1gArm_sendH_sig_ddh_le S F false
      exact hPreR _ (a1gArm_sendH S F false) _ _ (hArm0 _ (Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhBoundsH.a1gArm_sendH_prim_le S F false)
        (Nat.le_trans (le_of_eq hs) (Nat.zero_le 2)) hd)
  | recvOPK k j o msg =>
      fin_cases kk; swap; · simp [authQueryKind] at hkk
      exact hPreR _ (a1gArm_recv S F true) _ _ (hArm0 _ (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn.a1gArm_recv_prim_le S F true)
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn.a1gArm_recv_sig_le S F true)
        ((Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn.a1gArm_recv_ddh_le S F true).trans (by omega)))
  | recvNoOPK k j l msg =>
      fin_cases kk; swap; · simp [authQueryKind] at hkk
      exact hPreR _ (a1gArm_recv S F false) _ _ (hArm0 _ (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn.a1gArm_recv_prim_le S F false)
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn.a1gArm_recv_sig_le S F false)
        ((Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn.a1gArm_recv_ddh_le S F false).trans (by omega)))
  | roQuery sec =>
      fin_cases kk; · simp [authQueryKind] at hkk
      exact hPreR _ (a1gArm_roQuery F) _ _ (hArm1 _ ((Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostRo.a1gArm_roQuery_prim_le F).trans (by decide))
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostRo.a1gArm_roQuery_sig_eq F)
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostRo.a1gArm_roQuery_ddh_le F))
  | roRootQuery rk dh =>
      fin_cases kk; · simp [authQueryKind] at hkk
      exact hPreR _ (a1gArm_roRootQueryH F) _ _ (hArm1 _ ((Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhBoundsH.a1gArm_roRootQueryH_prim_le F).trans (by omega))
        (Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhChalBoundsH.a1gArm_roRootQueryH_sig_eq F)
        ((Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhChalBoundsH.a1gArm_roRootQueryH_ddh_le F).trans (by omega)))
  | revealDhSecrets =>
      fin_cases kk; swap; · simp [authQueryKind] at hkk
      exact hPreR _ (a1gArm_revealDh F) _ _ (hArm0 _ (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn.a1gArm_revealDh_prim_le S F)
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn.a1gArm_revealDh_sig_le F)
        ((Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn.a1gArm_revealDh_ddh_le F).trans (by omega)))
  | registerKey sk =>
      fin_cases kk; swap; · simp [authQueryKind] at hkk
      exact hPreR _ (a1gArm_registerKey F) _ _ (hArm0 _ (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn.a1gArm_registerKey_prim_le S F)
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn.a1gArm_registerKey_sig_le F)
        ((Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn.a1gArm_registerKey_ddh_le F).trans (by omega)))

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidNq
