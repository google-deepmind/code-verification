/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqAuthSigCerts  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqAuthGdhDX  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigTruncCerts  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhQencLev
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhTrunc58
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSplitCosts
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore
import Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn
import Computational.Proofs.WordRAM.Compile.QueriesInTac
import Computational.Proofs.WordRAM.Compile.PqQueriesInLift
import Computational.Proofs.WordRAM.Compile.PqQueriesInLiftAuth
import Computational.Proofs.WordRAM.Form1.GenOKCAt
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels

/-!
# Reflective `dynX` + State Invariant Closer for `Auth.sig` (`AutoPqAuthSigDX`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).

Replaces the 7-module manual `Auth.sig` dynamic-step stack (`AuthSigTruncStep{Base,Core,Close}` +
`AuthSigDynX{Sub,Hom,Query,Arms}`, 15,002 lines) using `#dxhybC` + `#capswalk` certificates from
`AutoPqAuthSigCerts`:
1. `AuSigStShortT s := CShpOK 0 a1s2ShadowStTy sigStShp s` (`init` + all 12 `handle` arms);
2. `AuTSigStepXOK` + `auTSigStepXOK_proved` across all 12 `AuthQuery S` constructors.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqAuthSigDX

open _root_.MainSecurity (ramWireMax)
open _root_.ReductionDsl (AtomicPureOp Comp Env Expr Iface Ops PB Sig Ty Var bits pqAtomicOps
  pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery Bytes PreKeyBundleInput PreKeyMsg QueryBudget Setup)
open _root_.SignalPqxdh.Costed (authCodec pqAuthSigAndDdhIface)
open _root_.SignalPqxdh.LegacyCosted (pqGapDhIface pqPrimIface pqSig pqSigAndDdhIface pqxdhOps)
open _root_.SignalPqxdh.Security (authKindCounts authQueryKind)
open _root_.SignalPqxdh.Security.RAM (authGame)
open _root_.SignalPqxdh.Security.ReductionDsl (fgPatchEntryTy preKeyBundleTy preKeyMsgTy)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (Ext a1gParams2Ty a1sCaseAPa2 a1sDummyPa
  a1sFg a1sInit2Dsl a1sMk a1sRS a1sSendCheckC a1sStTy a1sTp a1sTpk bindV buIkB buPqspkB buPqspkSig
  buSpkB buSpkSig bundleLenOkE caseOptV caseSumV ddhEqC ddhEqOptC eAny eCaseOpt eCaseSum eFind eLet
  eLet2 emptyAuthStE emptySimE entryMatchesC extractHC feP1 feP2 feP3 feP4 feSs fgSimTy findHonestC
  findMV fsBase fsL fsMk hdEkAPk hdIkAPk hdOpkId hdPqspkId hdSpkId koskSenderOkPowsC letV natEq
  optU32Eq pa2Role patchKeyTy pkP1 pkP2 pkP3 pkP4 pkSs pmEphAPk pmHdr recvQTy stMk stPrin stUsedN
  stUsedO v)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (liftGdhComp)
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename embedCtx embedEnv embedTy embedVal
  embedVal_projVal exprRename exprRename_eval liftRen mapComp mapExpr mapExpr_eval mapOpExpr
  projVal projVal_embedVal tlAuthSigDdh)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (aop
  avlHeightCap avlInsertAtPathC avlKvE avlPathItemTy avlRebalanceStepE avlRootE avlSearchB192C
  avlShapeE avlTy mkShapeNodeE)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  authQueryAtomicTy authRecvQAtomicTy authSendQAtomicTy dispatchAuthQ liftExpr1 liftExpr2 wk1)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (a1gHaltGuard2E
  a1s2KindInit a1s2ShadowStTy a1sArm_corrupt a1sArm_genOPK a1sArm_initPrin a1sArm_recv
  a1sArm_registerKey a1sArm_revealDh a1sArm_roQuery a1sCaseAPa2AtomicE a1sDelegateCoreArm
  a1sIsFrozenE a1sSigBAtomicE a1sSimAtomicE a1sWrapNonSendArm auxSessSliceE emptyFgAuthShadowAuxE
  fgAuthShadowAuxTy fgCoreArm_recv fgCoreArm_roQuery fgCoreOutTy fgRecvShadowB fgRecvShadowC
  fgSessScanC liftCs1 liftGdh1 patchWithShadowC roParsedPrePosC seqFgEntryTy sessAuxLegTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (a1s2KindHandleH
  a1s2KindProgH a1sArm_genSPKH a1sArm_roRootQueryH a1sArm_sendH a1sSendCheckLegCH
  fgCoreArm_sendH fgSend2ShadowCH)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (redOps_of_redOpsB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (redOpsB_reSampR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.DynSites (dynX)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF pqAuthMFOpB)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhQencLev (authQuery_wire_bytes_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhTrunc58 (Gdh58Tag canonAuTruncC_costAtS_le58
  gdh58ExtraB queriesIn_and)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval (FuelPoly compLoopCaps)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXSound (CapsOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigTruncCerts (auTSigAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqAuthGdhDX (cShpOK_emptyAux cShpOK_emptySim_mapExpr
  gsupp_canonAuTruncC_bind gsupp_canonAuTruncC_clampPhase1 gsupp_canonAuTruncC_ret)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqAuthSigCerts (cSCorrupt.cert cSGenOPK.cert
  cSGenSPK.cert cSInitPrin.cert cSRecvF.cert cSRecvT.cert cSReg.cert cSReveal.cert cSRoQ.cert
  cSRoRoot.cert cSSendF.cert cSSendT.cert sCorrupt.cert sCorrupt.r sGenOPK.cert sGenOPK.r
  sGenSPK.cert sGenSPK.r sInitPrin.cert sInitPrin.r sRecvF.cert sRecvF.r sRecvT.cert sRecvT.r
  sReg.cert sReg.r sReveal.cert sReveal.r sRoQ.cert sRoQ.r sRoRoot.cert sRoRoot.r sSendF.cert
  sSendF.r sSendT.cert sSendT.r)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqAuthSigGdhDX (CShp CShpOK auSigDdhRawAns
  auSigDdhRawSiteD auSigDdh_exactX_le_dynX dynX_reSampC_eq_sigDdh gsupp_reSampC_sigDdh)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqAuthWalk (auSigDdh_arm_of_cert cShpOK_cW_bytes
  cShpOK_cW_qenc cShpOK_cW_recv cShpOK_cW_send canonAuTruncC_compRename dynX_and_wireEval_dispatch
  sigStShp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT (canonAuTSigR canonAuTruncC
  redOpsB_canonAuTruncR_pqAuthMFOpB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (mapQueryComp tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (a1s2H_tight)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore (wireEval_compRename)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampFixedE clampIn1 clampPhase1
  needsClamp redOpsB_pqAuthMFOpB_clampIn1 renClamp1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (costAtS_reSampC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (canonAuthSplitNums)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiSdJ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps (a1s2H_pqAuthMFOpB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSplitCosts (a1s2KindProgH_splitCert)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (pqECNatAuthSigDdhCapG)

/-! ## §1. State Invariant `AuSigStShortT`, `AuTSigStepXOK`, & `init` Preservation -/

/-- `Auth.sig` state shape invariant (`CShpOK 0 a1s2ShadowStTy sigStShp`). -/
@[expose] def AuSigStShortT (s : a1s2ShadowStTy.denote) : Prop :=
  CShpOK 0 a1s2ShadowStTy sigStShp s

/-- Per-step `exactX` + `costAtS` budget predicate for `canonAuTSigR.handle`. -/
@[expose] def AuTSigStepXOK (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) (n : ℕ)
    (s : a1s2ShadowStTy.denote) (t : AuthQuery S) : Prop :=
  let R := canonAuTSigR S b w hw0
  let ρ : Env [R.σ, (authCodec S).Q] := .cons s (.cons ((authCodec S).qenc t) .nil)
  let xStep := exactX (auTSigAns w hw0) (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap)
    R.handle ρ
  let tB := 35 * costAtS R.handle ρ + xStep
  let sp := (canonAuthSplitNums S b).sig
  xStep ≤ 4000000000 * (b.q_total + 1) + 202 * (n + 1) + 5350000000 ∧
  tB ≤ (if (authGame S).kind t = 0 then
    10850 * sp.cOn + 4000000000 * (authKindCounts b 0 + 1) + 210 * (n + 1) + 5350000000
  else
    10850 * sp.cOff + 160000000 * authKindCounts b 0 + 400000000 + 30 * (n + 1) + 69000)

private theorem sigStShp_mk {pk : Bytes} {k ctr : ℕ}
    {sim : (embedTy fgSimTy).denote} {aux : fgAuthShadowAuxTy.denote}
    (hpk : pk.length ≤ 32)
    (hSim : CShpOK 0 (embedTy fgSimTy) Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqAuthWalk.simShp sim)
    (hAux : CShpOK 0 fgAuthShadowAuxTy Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqAuthWalk.auxShp aux) :
    AuSigStShortT (((((pk, (pk, (true, (k, 0)))), sim), ctr), (k, (pk, none))), aux) :=
  ⟨⟨⟨⟨⟨by show pk.length ≤ 32 + 0 * 0; omega,
    ⟨by show pk.length ≤ 32 + 0 * 0; omega,
      ⟨trivial, ⟨trivial, trivial, fun h => nomatch h⟩, fun h => nomatch h⟩,
      fun h => nomatch h⟩, fun h => nomatch h⟩,
    hSim, fun h => nomatch h⟩, trivial, fun h => nomatch h⟩,
    ⟨trivial, ⟨by show pk.length ≤ 32 + 0 * 0; omega,
      fun _ h => (Option.some_ne_none _ h.symm).elim, fun h => nomatch h⟩,
      fun h => nomatch h⟩, fun h => nomatch h⟩, hAux, fun h => nomatch h⟩

private theorem auTSig_reSamp_gsupp {Γ : List (Ty pqAtomicSig)} {α : Ty pqAtomicSig}
    {w : ℕ} (hw0 : 0 < w) (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ α) (ρ : Env Γ) :
    gsupp (kiSdJ w hw0) (auTSigAns w hw0)
      (wireEval (Computational.Proofs.WordRAM.Compile.ReSamp.reSampC (pqBaseSampFn w hw0) c) ρ) =
      gsupp pqAuthSigAndDdhIface auSigDdhRawAns (wireEval c ρ) :=
  gsupp_reSampC_sigDdh hw0 c ρ

private theorem auTSig_reSamp_gsupp_mem {Γ : List (Ty pqAtomicSig)} {α : Ty pqAtomicSig}
    {w : ℕ} (hw0 : 0 < w) (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ α) (ρ : Env Γ) {v : α.denote}
    (hv : v ∈ gsupp (kiSdJ w hw0) (auTSigAns w hw0)
      (wireEval (Computational.Proofs.WordRAM.Compile.ReSamp.reSampC (pqBaseSampFn w hw0) c) ρ)) :
    v ∈ gsupp pqAuthSigAndDdhIface auSigDdhRawAns (wireEval c ρ) := by
  rwa [auTSig_reSamp_gsupp hw0] at hv

private theorem canonAuTSigR_init_eq (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) :
    (canonAuTSigR S b w hw0).init =
      Computational.Proofs.WordRAM.Compile.ReSamp.reSampC (pqBaseSampFn w hw0)
        (canonAuTruncC tightWidths (clampPhase1 (a1s2KindInit S b))) := rfl

private theorem canonAuTSigR_handle_eq (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) :
    (canonAuTSigR S b w hw0).handle =
      Computational.Proofs.WordRAM.Compile.ReSamp.reSampC (pqBaseSampFn w hw0)
        (canonAuTruncC tightWidths (a1s2KindHandleH S b)) := rfl

/-- `canonAuTSigR.init` establishes `AuSigStShortT`. -/
theorem auSigStShortT_init_canon (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) (pk : Bytes)
    {v : Unit × a1s2ShadowStTy.denote}
    (hv : v ∈ gsupp (kiSdJ w hw0) (auTSigAns w hw0)
      (wireEval (canonAuTSigR S b w hw0).init (.cons pk .nil))) :
    AuSigStShortT v.2 := by
  have hv0 : v ∈ gsupp (kiSdJ w hw0) (auTSigAns w hw0)
      (wireEval (Computational.Proofs.WordRAM.Compile.ReSamp.reSampC (pqBaseSampFn w hw0)
        (canonAuTruncC tightWidths (clampPhase1 (a1s2KindInit S b)))) (.cons pk .nil)) := by
    rwa [← canonAuTSigR_init_eq S b hw0]
  rw [auTSig_reSamp_gsupp hw0] at hv0
  have hv1 := gsupp_canonAuTruncC_clampPhase1 (a1s2KindInit S b) rfl pk hv0
  have hpk32 : ((clampFixedE (PB 32) (.var .zero)).eval (.cons pk .nil)).length ≤ 32 := by
    simp [clampFixedE, Expr.eval, pqAtomicOps, _root_.ReductionDsl.atomicPureOps,
      _root_.ReductionDsl.AtomicPureOp.eval]
  set pk1 := (clampFixedE (PB 32) (.var .zero)).eval (.cons pk .nil)
  unfold a1s2KindInit at hv1
  obtain ⟨r1, hr1, hv2⟩ := gsupp_canonAuTruncC_bind _ _ _ hv1
  have hvEq := gsupp_canonAuTruncC_ret _ _ hv2
  unfold a1sInit2Dsl bindV letV _root_.ReductionDsl.Comp.letC at hr1
  dsimp only [mapComp] at hr1
  obtain ⟨k, _, hr2⟩ := gsupp_canonAuTruncC_bind _ _ _ hr1
  obtain ⟨secb, _, hr3⟩ := gsupp_canonAuTruncC_bind _ _ _ hr2
  obtain ⟨pk2, hpk2, hr4⟩ := gsupp_canonAuTruncC_bind _ _ _ hr3
  have hpk2Eq := gsupp_canonAuTruncC_ret _ _ hpk2
  have hrEq := gsupp_canonAuTruncC_ret _ _ hr4
  have hv2Eq : v.2 = (((((pk1, (pk1, (true, (k, 0)))),
      (mapExpr (emptySimE (.var (.vs .vz) : Expr pqxdhOps
        [_root_.SignalPqxdh.LegacyCosted.B 32, .bool, .nat, _root_.SignalPqxdh.LegacyCosted.B 32] .bool))).eval
        (.cons pk1 (.cons secb (.cons k (.cons pk1 .nil))))),
      min b.q_total (min S.N_spk_tot S.N_recv)), (k, (pk1, none))),
      (emptyFgAuthShadowAuxE (Γ := [])).eval .nil) := by
    rw [hvEq, hrEq, hpk2Eq]; rfl
  rw [hv2Eq]
  exact sigStShp_mk hpk32 (cShpOK_emptySim_mapExpr _ _) cShpOK_emptyAux

/-! ## §2. `×58` `costAtS` & `canonAuthSplitNums.sig` Lower Bounds -/

private theorem a1s2H_handle_extra (S : Setup) (b : QueryBudget) :
    QueriesIn (fun g => gdh58ExtraB g = true) (a1s2KindHandleH S b) := by
  qin_tight

private theorem auSig_handle_costAtS_le58 (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    (s : a1s2ShadowStTy.denote) (t : AuthQuery S) :
    35 * costAtS (canonAuTSigR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
      2030 * costAtS (a1s2KindProgH S b).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) := by
  have h58 := canonAuTruncC_costAtS_le58 (a1s2KindHandleH S b)
    (queriesIn_and (a1s2H_tight S b).handle (a1s2H_handle_extra S b))
    (.cons s (.cons ((authCodec S).qenc t) .nil))
  have hEq : costAtS (canonAuTSigR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) =
      costAtS (canonAuTruncC tightWidths (a1s2KindHandleH S b))
        (.cons s (.cons ((authCodec S).qenc t) .nil)) := by
    rw [canonAuTSigR_handle_eq S b hw0]
    exact costAtS_reSampC (pqBaseSampFn w hw0) (canonAuTruncC tightWidths (a1s2KindHandleH S b))
      (.cons s (.cons ((authCodec S).qenc t) .nil))
  rw [hEq]
  exact (Nat.mul_le_mul_left 35 h58).trans (Nat.le_of_eq (Nat.mul_assoc 35 58 _).symm)

private theorem compRename_pureEval? {S0 : Sig} {O0 : Ops S0} {ι : Type} {T : _root_.OracleSpec ι}
    {I : Iface S0 T} {Γ Δ : List (Ty S0)} {t : Ty S0}
    (c : Comp O0 I Γ t) (ξ : ∀ {u}, Var Γ u → Var Δ u) (ρ : Env Γ) (ρ' : Env Δ)
    (hρ : ∀ {u} (v0 : Var Γ u), ρ'.get (ξ v0) = ρ.get v0) :
    (compRename ξ c).pureEval? ρ' = c.pureEval? ρ := by
  induction c generalizing Δ with
  | ret e => simp [compRename, Comp.pureEval?, exprRename_eval e ξ ρ ρ' hρ]
  | bind c k ihc ihk =>
      simp only [compRename, Comp.pureEval?, ihc ξ ρ ρ' hρ]
      cases c.pureEval? ρ with
      | none => rfl
      | some x => exact ihk (liftRen ξ) (.cons x ρ) (.cons x ρ') fun v0 => by cases v0 <;> [rfl; exact hρ _]
  | ite b c d ihc ihd =>
      simp only [compRename, Comp.pureEval?, exprRename_eval b ξ ρ ρ' hρ]
      cases b.eval ρ <;> [exact ihd ξ ρ ρ' hρ; exact ihc ξ ρ ρ' hρ]
  | caseOpt e n s ihn ihs =>
      simp only [compRename, Comp.pureEval?, exprRename_eval e ξ ρ ρ' hρ]
      cases e.eval ρ with
      | none => exact ihn ξ ρ ρ' hρ
      | some x => exact ihs (liftRen ξ) (.cons x ρ) (.cons x ρ') fun v0 => by cases v0 <;> [rfl; exact hρ _]
  | caseSum e l r ihl ihr =>
      simp only [compRename, Comp.pureEval?, exprRename_eval e ξ ρ ρ' hρ]
      cases e.eval ρ with
      | inl x => exact ihl (liftRen ξ) (.cons x ρ) (.cons x ρ') fun v0 => by cases v0 <;> [rfl; exact hρ _]
      | inr y => exact ihr (liftRen ξ) (.cons y ρ) (.cons y ρ') fun v0 => by cases v0 <;> [rfl; exact hρ _]
  | sample _ _ | query _ _ | iter _ _ _ | findM _ _ _ | anyM _ _ _ | mapM _ _ _
  | consumeFirstM _ _ _ _ | foldM _ _ _ _ => rfl

private theorem costAtS_compRename {S0 : Sig} {O0 : Ops S0} {ι : Type} {T : _root_.OracleSpec ι}
    {I : Iface S0 T} {Γ Δ : List (Ty S0)} {t : Ty S0}
    (c : Comp O0 I Γ t) (ξ : ∀ {u}, Var Γ u → Var Δ u) (ρ : Env Γ) (ρ' : Env Δ)
    (hρ : ∀ {u} (v0 : Var Γ u), ρ'.get (ξ v0) = ρ.get v0) :
    costAtS (compRename ξ c) ρ' = costAtS c ρ := by
  induction c generalizing Δ with
  | ret e => simp [compRename, costAtS, Computational.Proofs.SignalPqxdh.AtomicLift.exprRename_cost]
  | bind c k ihc ihk =>
      simp only [compRename, costAtS, ihc ξ ρ ρ' hρ, compRename_pureEval? c ξ ρ ρ' hρ,
        Computational.Proofs.SignalPqxdh.AtomicLift.compRename_cost]
      cases c.pureEval? ρ with
      | none => rfl
      | some x =>
          dsimp only
          exact congrArg (fun n => costAtS c ρ + n + 1)
            (ihk (liftRen ξ) (.cons x ρ) (.cons x ρ') fun v0 => by cases v0 <;> [rfl; exact hρ _])
  | ite b c d ihc ihd =>
      simp only [compRename, costAtS, Computational.Proofs.SignalPqxdh.AtomicLift.exprRename_cost,
        exprRename_eval b ξ ρ ρ' hρ]
      cases b.eval ρ <;> [exact congrArg (fun n => b.cost + n + 1) (ihd ξ ρ ρ' hρ);
        exact congrArg (fun n => b.cost + n + 1) (ihc ξ ρ ρ' hρ)]
  | caseOpt e n s ihn ihs =>
      simp only [compRename, costAtS, Computational.Proofs.SignalPqxdh.AtomicLift.exprRename_cost,
        exprRename_eval e ξ ρ ρ' hρ]
      cases e.eval ρ with
      | none => exact congrArg (fun m => e.cost + m + 1) (ihn ξ ρ ρ' hρ)
      | some x =>
          exact congrArg (fun m => e.cost + m + 1)
            (ihs (liftRen ξ) (.cons x ρ) (.cons x ρ') fun v0 => by cases v0 <;> [rfl; exact hρ _])
  | caseSum e l r ihl ihr =>
      simp only [compRename, costAtS, Computational.Proofs.SignalPqxdh.AtomicLift.exprRename_cost,
        exprRename_eval e ξ ρ ρ' hρ]
      cases e.eval ρ with
      | inl x =>
          exact congrArg (fun m => e.cost + m + 1)
            (ihl (liftRen ξ) (.cons x ρ) (.cons x ρ') fun v0 => by cases v0 <;> [rfl; exact hρ _])
      | inr y =>
          exact congrArg (fun m => e.cost + m + 1)
            (ihr (liftRen ξ) (.cons y ρ) (.cons y ρ') fun v0 => by cases v0 <;> [rfl; exact hρ _])
  | sample _ _ | query _ _ | iter _ _ _ | findM _ _ _ | anyM _ _ _ | mapM _ _ _
  | consumeFirstM _ _ _ _ | foldM _ _ _ _ =>
      dsimp only [compRename, costAtS]
      simp only [Comp.cost, Computational.Proofs.SignalPqxdh.AtomicLift.exprRename_cost,
        Computational.Proofs.SignalPqxdh.AtomicLift.compRename_cost]

private theorem liftExpr1_eval {a b : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (f : Expr pqxdhOps [a] b) (e : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ) :
    (liftExpr1 f e).eval ρ = embedVal b (f.eval (.cons (projVal a (e.eval ρ)) .nil)) := by
  dsimp only [liftExpr1, Expr.eval]
  rw [exprRename_eval (mapExpr f) wk1 (embedEnv (.cons (projVal a (e.eval ρ)) .nil))
    (.cons (e.eval ρ) ρ) (fun v0 => by cases v0 with | zero => simp [wk1, embedEnv, embedVal_projVal] | succ v1 => nomatch v1)]
  exact mapExpr_eval f _

private theorem liftExpr2_eval {a b c : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (f : Expr pqxdhOps [a, b] c) (e1 : Expr pqAtomicOps Γ (embedTy a))
    (e2 : Expr pqAtomicOps Γ (embedTy b)) (ρ : Env Γ) :
    (liftExpr2 f e1 e2).eval ρ =
      embedVal c (f.eval (.cons (projVal a (e1.eval ρ)) (.cons (projVal b (e2.eval ρ)) .nil))) := by
  dsimp only [liftExpr2, Expr.eval]
  rw [exprRename_eval e1 Var.succ ρ (.cons (e2.eval ρ) ρ) (fun _ => rfl)]
  rw [exprRename_eval (mapExpr f) _
    (embedEnv (.cons (projVal a (e1.eval ρ)) (.cons (projVal b (e2.eval ρ)) .nil)))
    (.cons (e1.eval ρ) (.cons (e2.eval ρ) ρ))
    (fun v0 => by
      cases v0 with
      | zero => simp [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.wk2,
          embedEnv, embedVal_projVal]
      | succ v1 => cases v1 with
          | zero => simp [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.wk2,
              embedEnv, embedVal_projVal]
          | succ v2 => nomatch v2)]
  exact mapExpr_eval f _

private def dfltLegSt : a1sStTy.denote :=
  (a1sMk (.pair (.pair (a1sDummyPa (.litBytes 32 []) (.litNat 0)) (emptySimE (.litBool false)))
    (.litNat 0)) (.litNat 0) (.litBytes 32 []) .noneE : Expr pqxdhOps [] a1sStTy).eval .nil

private def dfltA1sSt : a1s2ShadowStTy.denote :=
  (embedVal a1sStTy dfltLegSt, (emptyFgAuthShadowAuxE : Expr pqAtomicOps [] fgAuthShadowAuxTy).eval .nil)

private theorem dfltA1sSt_isFrozen_false {Γ : List (Ty pqAtomicSig)}
    (stE : Expr pqAtomicOps Γ a1s2ShadowStTy) (ρ : Env Γ) (hst : stE.eval ρ = dfltA1sSt) :
    (a1sIsFrozenE (.fst stE)).eval ρ = false := by
  rw [a1sIsFrozenE, liftExpr1_eval]
  have h1 : projVal a1sStTy ((Expr.fst stE).eval ρ) = dfltLegSt := by
    simp only [Expr.eval, hst, dfltA1sSt, projVal_embedVal]
  rw [h1]; rfl

set_option linter.unusedSimpArgs false in
private theorem dfltA1sSt_haltGuard_false (K_on : ℕ) {Γ : List (Ty pqAtomicSig)}
    (stE : Expr pqAtomicOps Γ a1s2ShadowStTy) (ρ : Env Γ) (hst : stE.eval ρ = dfltA1sSt) :
    (a1gHaltGuard2E K_on (a1sCaseAPa2AtomicE (.fst stE)) (a1sSimAtomicE (.fst stE))).eval ρ = false := by
  rw [a1gHaltGuard2E, liftExpr2_eval]
  have hsim : projVal fgSimTy ((a1sSimAtomicE (.fst stE)).eval ρ) =
      (emptySimE (.litBool false) : Expr pqxdhOps [] fgSimTy).eval .nil := by
    have h1 : (stE.eval ρ).1 = embedVal a1sStTy dfltLegSt := by rw [hst]; rfl
    change projVal fgSimTy (stE.eval ρ).1.1.1.2 = _
    rw [h1]
    exact congrArg (fun s : a1sStTy.denote => s.1.1.2) (projVal_embedVal (t := a1sStTy) dfltLegSt)
  rw [hsim]
  have hpa : projVal a1gParams2Ty ((a1sCaseAPa2AtomicE (.fst stE)).eval ρ) =
      (a1sCaseAPa2 (a1sTpk (.var .vz)) (a1sTp (.var .vz)) :
        Expr pqxdhOps [a1sStTy] a1gParams2Ty).eval (Env.cons dfltLegSt .nil) := by
    rw [a1sCaseAPa2AtomicE, liftExpr1_eval]
    have h1 : projVal a1sStTy ((Expr.fst stE).eval ρ) = dfltLegSt := by
      simp only [Expr.eval, hst, dfltA1sSt, projVal_embedVal]
    rw [h1, projVal_embedVal]
  rw [hpa]
  simp [pa2Role, a1sCaseAPa2, a1sTpk, a1sTp, dfltLegSt, a1sMk, a1sDummyPa,
    eCaseSum, eCaseOpt, eFind, stPrin, fsBase, emptySimE, emptyAuthStE, fsMk, stMk,
    _root_.ReductionDsl.Expr.litBool, _root_.ReductionDsl.Expr.litNat,
    v, Ext.step, Ext.refl, Ext.wk, Var.vs, Var.vz, Expr.eval, Env.get, List.take_nil, embedVal]

private theorem costAtS_a1sWrapNonSendArm_ge (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    (stE : Expr pqAtomicOps Γ a1s2ShadowStTy)
    (core : Comp pqAtomicOps pqAuthSigAndDdhIface Γ fgCoreOutTy)
    (ρ : Env Γ) (hst : stE.eval ρ = dfltA1sSt) :
    costAtS core ρ ≤ costAtS (a1sWrapNonSendArm F stE core) ρ := by
  dsimp only [a1sWrapNonSendArm, a1sDelegateCoreArm]
  simp only [costAtS, dfltA1sSt_isFrozen_false stE ρ hst, dfltA1sSt_haltGuard_false F.K_on stE ρ hst,
    Bool.false_eq_true, ↓reduceIte, Comp.pureEval?]
  dsimp only [Expr.eval]
  rw [costAtS_compRename core Var.succ ρ
    (Env.cons (t := .prod a1s2ShadowStTy .unit) (stE.eval ρ, ()) ρ) fun _ => rfl]
  exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ 1))
    (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_right _ 1)
      (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_right _ 1)
        (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ 1))))))

private theorem costAtS_dispatchAuthQ_ge {S : Setup} {σ out : Ty pqAtomicSig}
    (a0 a1 : Comp pqAtomicOps pqAuthSigAndDdhIface [.nat, σ, authQueryAtomicTy] out)
    (a2 : Comp pqAtomicOps pqAuthSigAndDdhIface [.prod .nat .nat, σ, authQueryAtomicTy] out)
    (a3 : Comp pqAtomicOps pqAuthSigAndDdhIface [.prod .nat (.prod .nat .nat), σ, authQueryAtomicTy] out)
    (a4 a5 : Comp pqAtomicOps pqAuthSigAndDdhIface [authSendQAtomicTy, σ, authQueryAtomicTy] out)
    (a6 a7 : Comp pqAtomicOps pqAuthSigAndDdhIface [authRecvQAtomicTy, σ, authQueryAtomicTy] out)
    (a8 : Comp pqAtomicOps pqAuthSigAndDdhIface [PB 192, σ, authQueryAtomicTy] out)
    (a9 : Comp pqAtomicOps pqAuthSigAndDdhIface [.prod (PB 32) (PB 32), σ, authQueryAtomicTy] out)
    (a10 : Comp pqAtomicOps pqAuthSigAndDdhIface [.unit, σ, authQueryAtomicTy] out)
    (a11 : Comp pqAtomicOps pqAuthSigAndDdhIface [PB 32, σ, authQueryAtomicTy] out)
    (st : σ.denote) (t : AuthQuery S) :
    let q := (authCodec S).qenc t
    let ρ0 : Env [σ, authQueryAtomicTy] := .cons st (.cons q .nil)
    let d := dispatchAuthQ .v1 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
    match t with
    | .sendOPK u i bu m0 m1 =>
        costAtS a4 (.cons (u.val, (i.val, (_root_.ReductionDsl.bundleV (ℓ := 0) (Pt := Empty) bu, (m0, m1)))) ρ0) ≤ costAtS d ρ0
    | .sendNoOPK u i bu m0 m1 =>
        costAtS a5 (.cons (u.val, (i.val, (_root_.ReductionDsl.bundleV (ℓ := 0) (Pt := Empty) bu, (m0, m1)))) ρ0) ≤ costAtS d ρ0
    | .recvOPK k j o m =>
        costAtS a6 (.cons (k.val, (j.val, (o.val, _root_.SignalPqxdh.Costed.preKeyMsgV m))) ρ0) ≤ costAtS d ρ0
    | .recvNoOPK k j l m =>
        costAtS a7 (.cons (k.val, (j.val, (l.val, _root_.SignalPqxdh.Costed.preKeyMsgV m))) ρ0) ≤ costAtS d ρ0
    | .roQuery sec => costAtS a8 (.cons sec ρ0) ≤ costAtS d ρ0
    | _ => True := by
  intro q ρ0 d
  have hren3 : ∀ {α : Ty pqAtomicSig} {Δ : List (Ty pqAtomicSig)}
      (arm : Comp pqAtomicOps pqAuthSigAndDdhIface [α, σ, authQueryAtomicTy] out)
      (ξ : ∀ {u}, Var [α, σ, authQueryAtomicTy] u → Var Δ u) (ρ' : Env Δ),
      costAtS (compRename ξ arm) ρ' =
        costAtS arm (.cons (ρ'.get (ξ .zero))
          (.cons (ρ'.get (ξ (.succ .zero))) (.cons (ρ'.get (ξ (.succ (.succ .zero)))) .nil))) := by
    intro α Δ arm ξ ρ'
    refine costAtS_compRename arm ξ _ ρ' fun v0 => by
      cases v0 with | zero => rfl | succ v1 => cases v1 with | zero => rfl | succ v2 => cases v2 with | zero => rfl | succ v3 => nomatch v3
  cases t with
  | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ | roQuery _ =>
      simp only [d, q, ρ0, dispatchAuthQ, authCodec, _root_.SignalPqxdh.Costed.authQenc, costAtS,
        Expr.v0, Expr.v1, Expr.eval, Env.get]
      repeat refine Nat.le_trans ?_ (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ 1))
      rw [hren3]; exact le_rfl
  | _ => trivial

private theorem pureEval?_liftCs1_eq {a out : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps pqSigAndDdhIface [a] out)
    (argE : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ) :
    (liftCs1 c argE).pureEval? ρ =
      (mapComp tlAuthSigDdh c).pureEval? (embedEnv (.cons (projVal a (argE.eval ρ)) .nil)) := by
  dsimp only [liftCs1, Comp.pureEval?, Option.bind]
  exact compRename_pureEval? (mapComp tlAuthSigDdh c) wk1
    (embedEnv (.cons (projVal a (argE.eval ρ)) .nil)) (.cons (argE.eval ρ) ρ) fun v0 => by
      cases v0 with | zero => simp [wk1, embedEnv, embedVal_projVal] | succ v1 => nomatch v1

private theorem costAtS_liftGdh1_ge {a out : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps pqGapDhIface [a] out)
    (argE : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ) :
    costAtS (mapComp tlAuthSigDdh (liftGdhComp c))
        (embedEnv (.cons (projVal a (argE.eval ρ)) .nil)) ≤ costAtS (liftGdh1 c argE) ρ := by
  let cm : Comp pqAtomicOps pqAuthSigAndDdhIface [embedTy a] (embedTy out) :=
    mapComp tlAuthSigDdh (liftGdhComp c)
  change costAtS cm (embedEnv (.cons (projVal a (argE.eval ρ)) .nil)) ≤
    argE.cost + 1 + costAtS (compRename wk1 cm) (.cons (argE.eval ρ) ρ) + 1
  have hc := costAtS_compRename cm wk1
    (embedEnv (.cons (projVal a (argE.eval ρ)) .nil)) (.cons (argE.eval ρ) ρ) fun v0 => by
      cases v0 with | zero => simp [wk1, embedEnv, embedVal_projVal] | succ v1 => nomatch v1
  omega

private theorem liftGdh1_cost_ge {a out : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps pqGapDhIface [a] out) (argE : Expr pqAtomicOps Γ (embedTy a)) :
    (mapComp tlAuthSigDdh (liftGdhComp c)).cost ≤ (liftGdh1 c argE).cost := by
  let cm : Comp pqAtomicOps pqAuthSigAndDdhIface [embedTy a] (embedTy out) :=
    mapComp tlAuthSigDdh (liftGdhComp c)
  change cm.cost ≤ argE.cost + 1 + (compRename wk1 cm).cost + 1
  rw [Computational.Proofs.SignalPqxdh.AtomicLift.compRename_cost]; omega

private theorem a1sDelegateCoreArm_cost_ge (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    (stE : Expr pqAtomicOps Γ a1s2ShadowStTy)
    (core : Comp pqAtomicOps pqAuthSigAndDdhIface Γ fgCoreOutTy) :
    core.cost ≤ (a1sDelegateCoreArm F stE core).cost := by
  dsimp only [a1sDelegateCoreArm, Comp.cost]
  rw [Computational.Proofs.SignalPqxdh.AtomicLift.compRename_cost]
  simp only [Nat.max_def]; split_ifs <;> omega

set_option linter.unusedSimpArgs false in
private theorem canonAuthSplitNums_sig_cOff_ge (S : Setup) (b : QueryBudget) :
    4420 * bits (AuthKindFuels.ofBudget S b).K_cap + 1359 * (AuthKindFuels.ofBudget S b).K_on ≤
      (canonAuthSplitNums S b).sig.cOff := by
  let F := AuthKindFuels.ofBudget S b
  set sec0 : Bytes := _root_.SignalPqxdh.F_X25519 ++ List.replicate 160 0
  have hoff := (a1s2KindProgH_splitCert S b).off_le dfltA1sSt (.roQuery sec0) rfl
  change costAtS (a1s2KindProgH S b).handle
    (.cons dfltA1sSt (.cons ((authCodec S).qenc (.roQuery sec0)) .nil)) ≤
    (canonAuthSplitNums S b).sig.cOff at hoff
  have hd := costAtS_dispatchAuthQ_ge (S := S) (a1sArm_initPrin F) (a1sArm_corrupt F) (a1sArm_genSPKH F)
    (a1sArm_genOPK F) (a1sArm_sendH S F true) (a1sArm_sendH S F false) (a1sArm_recv S F true)
    (a1sArm_recv S F false) (a1sArm_roQuery F) (a1sArm_roRootQueryH F) (a1sArm_revealDh F)
    (a1sArm_registerKey F) dfltA1sSt (.roQuery sec0)
  let ρArm : Env [PB 192, a1s2ShadowStTy, authQueryAtomicTy] :=
    .cons sec0 (.cons dfltA1sSt (.cons ((authCodec S).qenc (.roQuery sec0)) .nil))
  have hw1 := costAtS_a1sWrapNonSendArm_ge F .v1
    (fgCoreArm_roQuery F (a1sSimAtomicE (.fst .v1)) (a1sSigBAtomicE (.fst .v1)) (.snd .v1) .v0) ρArm rfl
  have hpure : (liftGdh1 roParsedPrePosC (.fst (.snd (.snd (.snd
      (Expr.v0 : Expr pqAtomicOps (_ :: [PB 192, a1s2ShadowStTy, authQueryAtomicTy]) _)))))).pureEval?
      (.cons ((Expr.pair (a1sSimAtomicE (.fst .v1)) (.pair (a1sSigBAtomicE (.fst .v1))
        (.pair (.snd .v1) (.pair .v0 (aop (.pbytesToBytes 192) .v0))))).eval ρArm) ρArm) = none := by
    dsimp only [liftGdh1]; rw [pureEval?_liftCs1_eq]
    change (mapComp tlAuthSigDdh (liftGdhComp roParsedPrePosC)).pureEval?
      (embedEnv (.cons sec0 .nil)) = none
    dsimp only [roParsedPrePosC, liftGdhComp, _root_.ReductionDsl.Comp.iteC, mapComp, Comp.pureEval?]
    rw [mapExpr_eval]
    have hF32 : _root_.SignalPqxdh.F_X25519.length = 32 := by decide
    have hsec_len : sec0.length = 192 := by
      rw [show sec0 = _root_.SignalPqxdh.F_X25519 ++ List.replicate 160 0 from rfl,
        List.length_append, List.length_replicate, hF32]
    have hsec_take : sec0.take 32 = _root_.SignalPqxdh.F_X25519 := List.take_left' hF32
    set f32 : Bytes := _root_.SignalPqxdh.F_X25519
    have hf32_take : f32.take 32 = f32 := List.take_of_length_le (le_of_eq hF32)
    clear_value sec0 f32
    let vz192 : Expr pqxdhOps [_root_.SignalPqxdh.LegacyCosted.B 192]
        (_root_.SignalPqxdh.LegacyCosted.B 192) := v (Γ := [_root_.SignalPqxdh.LegacyCosted.B 192]) .vz
    have hg : embedVal .bool ((Expr.boolAnd (.bytesBeq (.bytesTakeK 32 vz192)
        (_root_.ReductionDsl.Expr.litBytes 32 f32))
        (.boolOr (natEq (.bytesLen vz192) (.litNat 160))
          (natEq (.bytesLen vz192) (.litNat 192)))).eval (.cons sec0 .nil)) = true := by
      simp [vz192, pqxdhOps, _root_.ReductionDsl.Ops.sum, _root_.SignalPqxdh.LegacyCosted.pqBytesOps,
        natEq, _root_.ReductionDsl.Expr.boolAnd, _root_.ReductionDsl.Expr.boolOr,
        _root_.ReductionDsl.Expr.bytesBeq, _root_.ReductionDsl.Expr.bytesTakeK,
        _root_.ReductionDsl.Expr.bytesLen, _root_.ReductionDsl.Expr.litBytes,
        _root_.ReductionDsl.Expr.litNat, _root_.ReductionDsl.Expr.var, v, Ext.refl, Var.vz,
        Expr.eval, Env.get, embedVal, Computational.Proofs.SignalPqxdh.AtomicLift.embedBase,
        hsec_len, hsec_take, hf32_take]
    rw [hg]; simp only [↓reduceIte]; rfl
  have hcore : 4420 * bits F.K_cap + 1359 * F.K_on ≤
      costAtS (fgCoreArm_roQuery F (a1sSimAtomicE (.fst .v1)) (a1sSigBAtomicE (.fst .v1)) (.snd .v1) .v0) ρArm := by
    dsimp only [fgCoreArm_roQuery, costAtS, Comp.pureEval?]; rw [hpure]; dsimp only
    have hsrch : ∀ {Γ0} (tE : Expr pqAtomicOps Γ0 (avlTy (_root_.ReductionDsl.B 192) (.prod (_root_.ReductionDsl.drKeyT (ℓ := 0) (Pt := Empty)) .nat)))
        (kE : Expr pqAtomicOps Γ0 (_root_.ReductionDsl.B 192)),
        1108 * bits F.K_cap ≤ (avlSearchB192C (I := pqAuthSigAndDdhIface) F.K_cap tE kE).cost := by
      intro Γ0 tE kE
      simp only [avlSearchB192C, avlHeightCap, avlRootE, avlKvE, avlShapeE, aop, Comp.cost, Expr.cost,
        Expr.v0, Expr.v1, Expr.v2, pqAtomicOps, _root_.ReductionDsl.atomicPureOps, AtomicPureOp.cost]
      norm_num [Nat.max_def]; omega
    have hins : ∀ {Γ0} (tE : Expr pqAtomicOps Γ0 (avlTy (_root_.ReductionDsl.B 192) (.prod (_root_.ReductionDsl.drKeyT (ℓ := 0) (Pt := Empty)) .nat)))
        (pE : Expr pqAtomicOps Γ0 (.list avlPathItemTy))
        (kE : Expr pqAtomicOps Γ0 (_root_.ReductionDsl.B 192))
        (vE : Expr pqAtomicOps Γ0 (.prod (_root_.ReductionDsl.drKeyT (ℓ := 0) (Pt := Empty)) .nat)),
        3312 * bits F.K_cap ≤ (avlInsertAtPathC (I := pqAuthSigAndDdhIface) F.K_cap tE pE kE vE).cost := by
      intro Γ0 tE pE kE vE
      simp only [avlInsertAtPathC, avlHeightCap, avlRebalanceStepE,
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlCountE,
        avlKvE, avlShapeE,
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlMkE,
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.maxNatE,
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.nodeHeightE,
        mkShapeNodeE,
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.joinHeightE,
        Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2, _root_.ReductionDsl.Expr.v3,
        _root_.ReductionDsl.Expr.v4, _root_.ReductionDsl.Expr.v5]
      norm_num [Nat.max_def]; omega
    have hscan : ∀ {Γ0} (aE : Expr pqAtomicOps Γ0 (embedTy (.prod patchKeyTy (.prod .nat (.list seqFgEntryTy))))),
        1359 * F.K_on ≤ (liftGdh1 (fgSessScanC F.K_on) aE).cost := by
      intro Γ0 aE
      refine le_trans ?_ (liftGdh1_cost_ge (fgSessScanC F.K_on) aE)
      simp only [fgSessScanC, entryMatchesC, ddhEqOptC, ddhEqC, liftGdhComp, findMV, letV, bindV,
        caseOptV, caseSumV, eCaseOpt, v, _root_.ReductionDsl.Comp.iteC, _root_.ReductionDsl.Comp.letC,
        _root_.ReductionDsl.Comp.caseOptC, _root_.ReductionDsl.Comp.findBoundedM,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Comp.queryDdh, _root_.ReductionDsl.Comp.queryChal,
        _root_.ReductionDsl.Expr.bytesBeq, _root_.ReductionDsl.Expr.boolNot, _root_.ReductionDsl.Expr.litBool,
        pkP1, pkP2, pkP3, pkP4, pkSs, feP1, feP2, feP3, feP4, feSs, mapComp, mapExpr, mapOpExpr,
        tlAuthSigDdh, Computational.Proofs.SignalPqxdh.AtomicLift.aiAuthSigDdh,
        Computational.Proofs.SignalPqxdh.AtomicLift.aiOfIface,
        Computational.Proofs.SignalPqxdh.AtomicLift.AtomicIface.toIface, pqAuthSigAndDdhIface,
        _root_.SignalPqxdh.Costed.pqAuthChalIface, _root_.SignalPqxdh.Costed.sigAndDdhOracle,
        pqAtomicOps, _root_.ReductionDsl.atomicPureOps, AtomicPureOp.cost, Comp.cost, Expr.cost]
      norm_num [Nat.max_def]; omega
    have hc_some : ∀ {Γ0} {α β : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ0 (.opt α))
        (n : Comp pqAtomicOps pqAuthSigAndDdhIface Γ0 β) (s : Comp pqAtomicOps pqAuthSigAndDdhIface (α :: Γ0) β),
        s.cost ≤ (Comp.caseOpt e n s).cost := fun _ _ _ =>
      Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ 1))
    have hc_none : ∀ {Γ0} {α β : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ0 (.opt α))
        (n : Comp pqAtomicOps pqAuthSigAndDdhIface Γ0 β) (s : Comp pqAtomicOps pqAuthSigAndDdhIface (α :: Γ0) β),
        n.cost ≤ (Comp.caseOpt e n s).cost := fun _ _ _ =>
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ 1))
    have hb_add : ∀ {Γ0} {α β : Ty pqAtomicSig} {A B : ℕ}
        (c1 : Comp pqAtomicOps pqAuthSigAndDdhIface Γ0 α) (c2 : Comp pqAtomicOps pqAuthSigAndDdhIface (α :: Γ0) β),
        A ≤ c1.cost → B ≤ c2.cost → A + B ≤ (Comp.bind c1 c2).cost := fun _ _ hA hB =>
      Nat.le_trans (Nat.add_le_add hA hB) (Nat.le_add_right _ 1)
    have hb_r : ∀ {Γ0} {α β : Ty pqAtomicSig}
        (c1 : Comp pqAtomicOps pqAuthSigAndDdhIface Γ0 α) (c2 : Comp pqAtomicOps pqAuthSigAndDdhIface (α :: Γ0) β),
        c2.cost ≤ (Comp.bind c1 c2).cost := fun _ _ => Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ 1)
    have hb_l : ∀ {Γ0} {α β : Ty pqAtomicSig}
        (c1 : Comp pqAtomicOps pqAuthSigAndDdhIface Γ0 α) (c2 : Comp pqAtomicOps pqAuthSigAndDdhIface (α :: Γ0) β),
        c1.cost ≤ (Comp.bind c1 c2).cost := fun _ _ => Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ 1)
    refine le_trans ?_ (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ 1))
    refine le_trans ?_ (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ 1))
    refine le_trans (by omega : 4420 * bits F.K_cap + 1359 * F.K_on ≤
      1108 * bits F.K_cap + (1359 * F.K_on + 3312 * bits F.K_cap)) ?_
    refine le_trans ?_ (hc_some _ _ _)
    refine hb_add _ _ (hsrch _ _) ?_
    refine hb_add _ _ (hscan _) ?_
    refine le_trans ?_ (hc_none _ _ _)
    refine le_trans ?_ (hc_none _ _ _)
    refine le_trans ?_ (hb_r _ _)
    exact le_trans (hins _ _ _ _) (hb_l _ _)
  exact hcore.trans (hw1.trans (hd.trans hoff))

set_option linter.unusedSimpArgs false in
private theorem patchWithShadowC_cost_ge (K_ro : ℕ) {Γ₁ Δ : List (Ty pqSig)}
    (k : Var Γ₁ patchKeyTy) [Ext Γ₁ Δ] (fgL : Expr pqxdhOps Δ (.list fgPatchEntryTy))
    (fgSess : Expr pqxdhOps Δ (.list seqFgEntryTy)) (fgCtr : Expr pqxdhOps Δ .nat) :
    50 * K_ro ≤ (mapComp tlAuthSigDdh (liftGdhComp (patchWithShadowC K_ro k fgL fgSess fgCtr))).cost := by
  simp only [patchWithShadowC, entryMatchesC, ddhEqOptC, ddhEqC, liftGdhComp, findMV, letV, bindV,
    caseOptV, caseSumV, eCaseOpt, v, _root_.ReductionDsl.Comp.iteC, _root_.ReductionDsl.Comp.letC,
    _root_.ReductionDsl.Comp.caseOptC, _root_.ReductionDsl.Comp.findBoundedM,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Comp.queryDdh, _root_.ReductionDsl.Comp.queryChal,
    _root_.ReductionDsl.Expr.bytesBeq, _root_.ReductionDsl.Expr.boolNot, _root_.ReductionDsl.Expr.litBool,
    pkP1, pkP2, pkP3, pkP4, pkSs, feP1, feP2, feP3, feP4, feSs, mapComp, mapExpr, mapOpExpr,
    tlAuthSigDdh, Computational.Proofs.SignalPqxdh.AtomicLift.aiAuthSigDdh,
    Computational.Proofs.SignalPqxdh.AtomicLift.aiOfIface,
    Computational.Proofs.SignalPqxdh.AtomicLift.AtomicIface.toIface, pqAuthSigAndDdhIface,
    _root_.SignalPqxdh.Costed.pqAuthChalIface, _root_.SignalPqxdh.Costed.sigAndDdhOracle,
    pqAtomicOps, _root_.ReductionDsl.atomicPureOps, AtomicPureOp.cost, Comp.cost, Expr.cost]
  norm_num [Nat.max_def]; omega

private theorem mapGdh_cost_ge_bind_left {Δ : List (Ty pqSig)} {a b : Ty pqSig}
    (c : Comp pqxdhOps pqGapDhIface Δ a) (k : Comp pqxdhOps pqGapDhIface (a :: Δ) b) :
    (mapComp tlAuthSigDdh (liftGdhComp c)).cost ≤ (mapComp tlAuthSigDdh (liftGdhComp (.bind c k))).cost := by
  dsimp only [liftGdhComp, mapComp, Comp.cost]; omega

private theorem mapGdh_cost_ge_bind_right {Δ : List (Ty pqSig)} {a b : Ty pqSig}
    (c : Comp pqxdhOps pqGapDhIface Δ a) (k : Comp pqxdhOps pqGapDhIface (a :: Δ) b) :
    (mapComp tlAuthSigDdh (liftGdhComp k)).cost ≤ (mapComp tlAuthSigDdh (liftGdhComp (.bind c k))).cost := by
  dsimp only [liftGdhComp, mapComp, Comp.cost]; omega

private theorem mapGdh_cost_ge_ite_right {Δ : List (Ty pqSig)} {b : Ty pqSig}
    (g : Expr pqxdhOps Δ .bool) (c d : Comp pqxdhOps pqGapDhIface Δ b) :
    (mapComp tlAuthSigDdh (liftGdhComp d)).cost ≤ (mapComp tlAuthSigDdh (liftGdhComp (.ite g c d))).cost := by
  dsimp only [liftGdhComp, mapComp, Comp.cost]
  have := Nat.le_max_right (mapComp tlAuthSigDdh (liftGdhComp c)).cost (mapComp tlAuthSigDdh (liftGdhComp d)).cost
  omega

private theorem mapGdh_cost_ge_caseOpt_some {Δ : List (Ty pqSig)} {a b : Ty pqSig}
    (e : Expr pqxdhOps Δ (.opt a)) (n : Comp pqxdhOps pqGapDhIface Δ b) (s : Comp pqxdhOps pqGapDhIface (a :: Δ) b) :
    (mapComp tlAuthSigDdh (liftGdhComp s)).cost ≤ (mapComp tlAuthSigDdh (liftGdhComp (.caseOpt e n s))).cost := by
  dsimp only [liftGdhComp, mapComp, Comp.cost]
  have := Nat.le_max_right (mapComp tlAuthSigDdh (liftGdhComp n)).cost (mapComp tlAuthSigDdh (liftGdhComp s)).cost
  omega

private def buDummy : PreKeyBundleInput :=
  ⟨List.replicate 32 0, 0, List.replicate 32 0, List.replicate 64 0, none, 0,
   List.replicate 1568 0, List.replicate 64 0⟩

private theorem bundleLenOkE_eval {Δ : List (Ty pqSig)} (b : preKeyBundleTy.denote) (tail : Env Δ) :
    (bundleLenOkE (v (Γ := preKeyBundleTy :: Δ) .vz)).eval (Env.cons b tail) =
      (decide (b.1.length = 32) && decide (b.2.2.1.length = 32) &&
        decide (b.2.2.2.2.2.2.1.length = 1568) && decide (b.2.2.2.1.length = 64) &&
        decide (b.2.2.2.2.2.2.2.length = 64)) := rfl

private theorem pureEval?_letV_cs {Δ : List (Ty pqSig)} {a b : Ty pqSig}
    (e : Expr pqxdhOps Δ a) (k : Var (a :: Δ) a → Comp pqxdhOps pqSigAndDdhIface (a :: Δ) b) (ρ : Env Δ) :
    (mapComp tlAuthSigDdh (letV e k)).pureEval? (embedEnv ρ) =
      (mapComp tlAuthSigDdh (k .vz)).pureEval? (embedEnv (.cons (e.eval ρ) ρ)) := by
  dsimp only [letV, _root_.ReductionDsl.Comp.letC, mapComp, Comp.pureEval?, Option.bind]; rw [mapExpr_eval]

private theorem pureEval?_bindV_liftBase_iteC_true {Δ : List (Ty pqSig)} {a b : Ty pqSig}
    (c : Expr pqxdhOps Δ .bool) (t e : Comp pqxdhOps pqPrimIface Δ a)
    (k : Var (a :: Δ) a → Comp pqxdhOps pqSigAndDdhIface (a :: Δ) b) (ρ : Env Δ) (hc : c.eval ρ = true) :
    (mapComp tlAuthSigDdh (bindV (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftBase
        (C := _root_.SignalPqxdh.LegacyCosted.sigAndDdhOracle) (.iteC c t e)) k)).pureEval? (embedEnv ρ) =
      (mapComp tlAuthSigDdh (bindV (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftBase
        (C := _root_.SignalPqxdh.LegacyCosted.sigAndDdhOracle) t) k)).pureEval? (embedEnv ρ) := by
  dsimp only [bindV, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftBase,
    _root_.ReductionDsl.Comp.iteC, mapComp, Comp.pureEval?]
  rw [mapExpr_eval, hc]; rfl

set_option linter.unusedSimpArgs false in
private theorem canonAuthSplitNums_sig_cOn_ge_send (S : Setup) (b : QueryBudget) (t : AuthQuery S)
    (ht : (∃ u i bu m0 m1, t = .sendOPK u i bu m0 m1) ∨ (∃ u i bu m0 m1, t = .sendNoOPK u i bu m0 m1)) :
    50 * (AuthKindFuels.ofBudget S b).K_ro ≤ (canonAuthSplitNums S b).sig.cOn := by
  let F := AuthKindFuels.ofBudget S b
  have hfg : ∀ opk, 50 * F.K_ro ≤ (mapComp tlAuthSigDdh (liftGdhComp (fgSend2ShadowCH S F opk))).cost := by
    intro opk
    dsimp only [fgSend2ShadowCH, letV, bindV, caseOptV, _root_.ReductionDsl.Comp.letC,
      _root_.ReductionDsl.Comp.iteC, _root_.ReductionDsl.Comp.caseOptC]
    repeat (first
      | exact le_trans (patchWithShadowC_cost_ge F.K_ro _ _ _ _) (mapGdh_cost_ge_bind_left _ _)
      | refine le_trans ?_ (mapGdh_cost_ge_bind_right _ _)
      | refine le_trans ?_ (mapGdh_cost_ge_ite_right _ _ _)
      | refine le_trans ?_ (mapGdh_cost_ge_caseOpt_some _ _ _))
  have charm : ∀ (opk : Bool) (u0 i0 : ℕ) (q0 : authQueryAtomicTy.denote),
      let pay : authSendQAtomicTy.denote :=
        (u0, (i0, (_root_.ReductionDsl.bundleV (ℓ := 0) (Pt := Empty) buDummy, ([], []))))
      50 * F.K_ro ≤ costAtS (a1sArm_sendH S F opk) (.cons pay (.cons dfltA1sSt (.cons q0 .nil))) := by
    intro opk u0 i0 q0 pay
    let ρArm : Env [authSendQAtomicTy, a1s2ShadowStTy, authQueryAtomicTy] :=
      .cons pay (.cons dfltA1sSt (.cons q0 .nil))
    change 50 * F.K_ro ≤ costAtS (a1sArm_sendH S F opk) ρArm
    dsimp only [a1sArm_sendH]
    simp only [costAtS, dfltA1sSt_isFrozen_false .v1 ρArm rfl, Bool.false_eq_true, ↓reduceIte]
    have hpure : (liftCs1 (a1sSendCheckLegCH S F) (.pair (.fst .v1) .v0)).pureEval? ρArm = none := by
      rw [pureEval?_liftCs1_eq]; dsimp only [a1sSendCheckLegCH]
      iterate 6 rw [pureEval?_letV_cs]
      dsimp only [extractHC]
      rw [pureEval?_bindV_liftBase_iteC_true _ _ _ _ _ (by
        rw [bundleLenOkE_eval]
        change (decide ((List.replicate 32 (0 : UInt8)).length = 32) &&
          decide ((List.replicate 32 (0 : UInt8)).length = 32) &&
          decide ((List.replicate 1568 (0 : UInt8)).length = 1568) &&
          decide ((List.replicate 64 (0 : UInt8)).length = 64) &&
          decide ((List.replicate 64 (0 : UInt8)).length = 64)) = true
        simp only [List.length_replicate]; decide)]
      dsimp only [bindV, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftBase,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.honestPeerHC,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.findHonestHC,
        _root_.ReductionDsl.Comp.queryPrim, mapComp, Comp.pureEval?]
      rfl
    rw [hpure]
    have hcore : ∀ {Γ0} (paE : Expr pqAtomicOps Γ0 (embedTy a1gParams2Ty))
        (simE : Expr pqAtomicOps Γ0 (embedTy fgSimTy)) (sigBE : Expr pqAtomicOps Γ0 .nat)
        (auxE : Expr pqAtomicOps Γ0 fgAuthShadowAuxTy) (xE : Expr pqAtomicOps Γ0 authSendQAtomicTy),
        50 * F.K_ro ≤ (fgCoreArm_sendH S F opk paE simE sigBE auxE xE).cost := by
      intro Γ0 paE simE sigBE auxE xE
      dsimp only [fgCoreArm_sendH, Comp.cost]
      have h1 := hfg opk
      have h2 := liftGdh1_cost_ge (fgSend2ShadowCH S F opk)
        (.pair (exprRename Var.succ paE) (.pair (exprRename Var.succ simE)
          (.pair (auxSessSliceE (.snd (.v0 : Expr pqAtomicOps (.prod .nat fgAuthShadowAuxTy :: Γ0) _)))
            (exprRename Var.succ xE))))
      omega
    dsimp only [Comp.cost]
    refine le_trans ?_ (Nat.le_trans (Nat.le_max_right _ _)
      (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_right _ 1)
        (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_right _ 1)
          (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ 1)))))))
    exact (hcore _ _ _ _ _).trans (a1sDelegateCoreArm_cost_ge F .v3 _)
  rcases ht with ⟨u, i, _, _, _, rfl⟩ | ⟨u, i, _, _, _, rfl⟩
  · exact (charm true u.val i.val _).trans
      ((costAtS_dispatchAuthQ_ge _ _ _ _ _ _ _ _ _ _ _ _ dfltA1sSt (.sendOPK u i buDummy [] [])).trans
        ((a1s2KindProgH_splitCert S b).on_le dfltA1sSt (.sendOPK u i buDummy [] []) rfl))
  · exact (charm false u.val i.val _).trans
      ((costAtS_dispatchAuthQ_ge _ _ _ _ _ _ _ _ _ _ _ _ dfltA1sSt (.sendNoOPK u i buDummy [] [])).trans
        ((a1s2KindProgH_splitCert S b).on_le dfltA1sSt (.sendNoOPK u i buDummy [] []) rfl))

private def msgDummy (opk : Bool) (j o : ℕ) : PreKeyMsg :=
  ⟨⟨List.replicate 32 0, List.replicate 32 0, UInt32.ofNat j,
    if opk then some (UInt32.ofNat o) else none, UInt32.ofNat j, []⟩,
   List.replicate 32 0, [], []⟩

set_option linter.unusedSimpArgs false in
private theorem canonAuthSplitNums_sig_cOn_ge_recv (S : Setup) (b : QueryBudget)
    (hRecv : (∃ (_ : Fin S.N_id) (_ : Fin S.N_recv) (_ : Fin S.N_opk), True) ∨
      (∃ (_ : Fin S.N_id) (_ : Fin S.N_recv) (_ : Fin S.N_no_opk), True)) :
    50 * (AuthKindFuels.ofBudget S b).K_ro ≤ (canonAuthSplitNums S b).sig.cOn := by
  let F := AuthKindFuels.ofBudget S b
  have hlet : ∀ {Δ : List (Ty pqSig)} {a b : Ty pqSig} (e : Expr pqxdhOps Δ a)
      (k : Var (a :: Δ) a → Comp pqxdhOps pqGapDhIface (a :: Δ) b) (ρ : Env Δ),
      costAtS (mapComp tlAuthSigDdh (liftGdhComp (k .vz))) (embedEnv (.cons (e.eval ρ) ρ)) ≤
        costAtS (mapComp tlAuthSigDdh (liftGdhComp (letV e k))) (embedEnv ρ) := by
    intro Δ a b e k ρ
    dsimp only [letV, _root_.ReductionDsl.Comp.letC, liftGdhComp, mapComp, costAtS, Comp.pureEval?]
    rw [mapExpr_eval]
    change _ ≤ _ + costAtS (mapComp tlAuthSigDdh (liftGdhComp (k .vz))) (embedEnv (.cons (e.eval ρ) ρ)) + 1
    omega
  have hite : ∀ {Δ : List (Ty pqSig)} {b : Ty pqSig} (g : Expr pqxdhOps Δ .bool)
      (c d : Comp pqxdhOps pqGapDhIface Δ b) (ρ : Env Δ), g.eval ρ = false →
      costAtS (mapComp tlAuthSigDdh (liftGdhComp d)) (embedEnv ρ) ≤
        costAtS (mapComp tlAuthSigDdh (liftGdhComp (.ite g c d))) (embedEnv ρ) := by
    intro Δ b g c d ρ hg
    dsimp only [liftGdhComp, mapComp, costAtS]; rw [mapExpr_eval]
    change _ ≤ _ + (if g.eval ρ then _ else _) + 1; rw [hg]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
  have hcore_cost : ∀ (opk : Bool) (k0 j0 o0 : ℕ),
      50 * F.K_ro ≤ costAtS (mapComp tlAuthSigDdh (liftGdhComp (fgRecvShadowB S F opk)))
        (embedEnv (.cons ((emptySimE (.litBool false) : Expr pqxdhOps [] fgSimTy).eval .nil,
          (([], (0, ([], 0))), (k0, (j0, (o0,
            projVal preKeyMsgTy (_root_.SignalPqxdh.Costed.preKeyMsgV (msgDummy opk j0 o0))))))) .nil)) := by
    intro opk k0 j0 o0
    dsimp only [fgRecvShadowB, fgRecvShadowC, _root_.ReductionDsl.Comp.iteC]
    iterate 3 (refine le_trans ?_ (hlet _ _ _))
    refine le_trans ?_ (hite _ _ _ _ (by
      cases opk <;>
        simp [msgDummy, _root_.SignalPqxdh.Costed.preKeyMsgV, _root_.ReductionDsl.hdrV, projVal,
          Computational.Proofs.SignalPqxdh.AtomicLift.projBase, pqxdhOps, _root_.ReductionDsl.Ops.sum,
          _root_.SignalPqxdh.LegacyCosted.pqBytesOps, pmHdr, hdIkAPk, hdEkAPk, natEq,
          _root_.ReductionDsl.Expr.boolNot, _root_.ReductionDsl.Expr.boolAnd,
          _root_.ReductionDsl.Expr.litNat, _root_.ReductionDsl.Expr.bytesLen,
          _root_.ReductionDsl.Expr.fst, _root_.ReductionDsl.Expr.snd, _root_.ReductionDsl.Expr.pair,
          _root_.ReductionDsl.Expr.var, v, Ext.step, Ext.refl, Ext.wk, Var.vs, Var.vz, Expr.eval, Env.get]))
    iterate 6 (refine le_trans ?_ (hlet _ _ _))
    refine le_trans ?_ (hite _ _ _ _ (by
      cases opk <;>
        simp [msgDummy, _root_.SignalPqxdh.Costed.preKeyMsgV, _root_.ReductionDsl.hdrV, projVal,
          Computational.Proofs.SignalPqxdh.AtomicLift.projBase, pqxdhOps, _root_.ReductionDsl.Ops.sum,
          _root_.SignalPqxdh.LegacyCosted.pqBytesOps, _root_.SignalPqxdh.LegacyCosted.pqU32Ops,
          pmHdr, pmEphAPk, hdSpkId, hdPqspkId, hdOpkId, hdIkAPk, hdEkAPk, optU32Eq, eLet2, eLet,
          eCaseOpt, natEq, _root_.ReductionDsl.Expr.boolNot, _root_.ReductionDsl.Expr.boolAnd,
          _root_.ReductionDsl.Expr.u32Beq, _root_.ReductionDsl.Expr.u32OfNat,
          _root_.ReductionDsl.Expr.someE, _root_.ReductionDsl.Expr.noneE,
          _root_.ReductionDsl.Expr.litNat, _root_.ReductionDsl.Expr.litBool,
          _root_.ReductionDsl.Expr.bytesLen, _root_.ReductionDsl.Expr.fst,
          _root_.ReductionDsl.Expr.snd, _root_.ReductionDsl.Expr.pair, _root_.ReductionDsl.Expr.var,
          Expr.v0, v, Ext.step, Ext.refl, Ext.wk, Var.vs, Var.vz, Expr.eval, Env.get]))
    refine le_trans ?_ (hite _ _ _ _ (by
      cases opk <;>
        simp [eAny, stUsedO, stUsedN, fsBase, emptySimE, emptyAuthStE, fsMk, stMk,
          v, Ext.step, Ext.refl, Ext.wk, Var.vs, Var.vz, Expr.eval, Env.get, List.take_nil]))
    dsimp only [bindV, liftGdhComp, mapComp, costAtS]
    have hpure : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} (st : Var Γ₁ _root_.SignalPqxdh.Security.ReductionDsl.authStateTy)
        (pows : Var Γ₂ _) [Ext Γ₁ Δ] [Ext Γ₂ Δ]
        (ik : Expr pqxdhOps Δ (.base (.bytes 32))) (ρ0 : Env (embedCtx Δ)),
        (mapComp tlAuthSigDdh (liftGdhComp (_root_.ReductionDsl.Comp.liftChal
          (C := _root_.SignalPqxdh.LegacyCosted.gapDhDdhOracle) (koskSenderOkPowsC S F.K_on st pows ik)))).pureEval? ρ0 = none := by
      intro Γ₁ Γ₂ Δ st pows _ _ ik ρ0
      dsimp only [koskSenderOkPowsC, findHonestC, findMV, letV, bindV, _root_.ReductionDsl.Comp.letC,
        _root_.ReductionDsl.Comp.findBoundedM, _root_.ReductionDsl.Comp.liftChal,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftBase, liftGdhComp, mapComp, Comp.pureEval?, Option.bind]
    rw [hpure]; dsimp only [Comp.cost]
    refine le_trans ?_ (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ 1))
    refine le_trans ?_ (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ 1)))
    dsimp only [letV, bindV, caseOptV, _root_.ReductionDsl.Comp.letC, _root_.ReductionDsl.Comp.iteC,
      _root_.ReductionDsl.Comp.caseOptC]
    repeat (first
      | exact le_trans (patchWithShadowC_cost_ge F.K_ro _ _ _ _) (mapGdh_cost_ge_bind_left _ _)
      | refine le_trans ?_ (mapGdh_cost_ge_bind_right _ _)
      | refine le_trans ?_ (mapGdh_cost_ge_ite_right _ _ _)
      | refine le_trans ?_ (mapGdh_cost_ge_caseOpt_some _ _ _))
  have charm : ∀ (opk : Bool) (k0 j0 o0 : ℕ) (q0 : authQueryAtomicTy.denote),
      let pay := (k0, (j0, (o0, _root_.SignalPqxdh.Costed.preKeyMsgV (msgDummy opk j0 o0))))
      50 * F.K_ro ≤ costAtS (a1sArm_recv S F opk) (.cons pay (.cons dfltA1sSt (.cons q0 .nil))) := by
    intro opk k0 j0 o0 q0 pay
    let ρArm : Env [authRecvQAtomicTy, a1s2ShadowStTy, authQueryAtomicTy] :=
      .cons pay (.cons dfltA1sSt (.cons q0 .nil))
    refine le_trans ?_ (costAtS_a1sWrapNonSendArm_ge F .v1
      (fgCoreArm_recv S F opk (a1sSimAtomicE (.fst .v1)) (a1sSigBAtomicE (.fst .v1)) (.snd .v1) .v0) ρArm rfl)
    dsimp only [fgCoreArm_recv]
    have hbr : ∀ {Γ0} {a b : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ0 a)
        (k : Comp pqAtomicOps pqAuthSigAndDdhIface (a :: Γ0) b) (ρ : Env Γ0),
        costAtS k (.cons (e.eval ρ) ρ) ≤ costAtS (.bind (.ret e) k) ρ := by
      intro _ _ _ _ _ _; dsimp only [costAtS, Comp.pureEval?]; omega
    have hbl : ∀ {Γ0} {a b : Ty pqAtomicSig} (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ0 a)
        (k : Comp pqAtomicOps pqAuthSigAndDdhIface (a :: Γ0) b) (ρ : Env Γ0),
        costAtS c ρ ≤ costAtS (.bind c k) ρ := by
      intro _ _ _ _ _ _; dsimp only [costAtS]; omega
    refine le_trans ?_ (hbr _ _ ρArm)
    refine le_trans ?_ (hbl _ _ _)
    refine le_trans ?_ (costAtS_liftGdh1_ge (fgRecvShadowB S F opk)
      (.pair (exprRename Var.succ (a1sSimAtomicE (.fst .v1)))
        (.pair (auxSessSliceE (.snd .v0)) (exprRename Var.succ .v0)))
      (.cons ((Expr.pair (a1sSigBAtomicE (.fst .v1)) (.snd .v1)).eval ρArm) ρArm))
    let ρCons := Env.cons ((Expr.pair (a1sSigBAtomicE (.fst .v1)) (.snd .v1)).eval ρArm) ρArm
    have hr1 := exprRename_eval (a1sSimAtomicE (.fst .v1)) Var.succ ρArm ρCons (fun _ => rfl)
    have hr2 := exprRename_eval (.v0 : Expr pqAtomicOps _ authRecvQAtomicTy) Var.succ ρArm ρCons (fun _ => rfl)
    have hsim1 : projVal fgSimTy ((a1sSimAtomicE (.fst .v1)).eval ρArm) =
        (emptySimE (.litBool false) : Expr pqxdhOps [] fgSimTy).eval .nil := by
      change projVal fgSimTy dfltA1sSt.1.1.1.2 = _
      exact congrArg (fun s : a1sStTy.denote => s.1.1.2) (projVal_embedVal (t := a1sStTy) dfltLegSt)
    have harg : projVal (.prod fgSimTy (.prod sessAuxLegTy recvQTy))
        ((Expr.pair (exprRename Var.succ (a1sSimAtomicE (.fst .v1)))
          (.pair (auxSessSliceE (.snd .v0)) (exprRename Var.succ .v0))).eval ρCons) =
        ((emptySimE (.litBool false) : Expr pqxdhOps [] fgSimTy).eval .nil,
          (([], (0, ([], 0))), (k0, (j0, (o0,
            projVal preKeyMsgTy (_root_.SignalPqxdh.Costed.preKeyMsgV (msgDummy opk j0 o0))))))) := by
      change (projVal fgSimTy ((exprRename Var.succ (a1sSimAtomicE (.fst .v1))).eval ρCons),
        (projVal sessAuxLegTy ((auxSessSliceE (.snd .v0)).eval ρCons),
          projVal recvQTy ((exprRename Var.succ (.v0 : Expr pqAtomicOps _ authRecvQAtomicTy)).eval ρCons))) = _
      rw [hr1, hr2, hsim1]; rfl
    rw [harg]; exact hcore_cost opk k0 j0 o0
  rcases hRecv with ⟨k, j, o, _⟩ | ⟨k, j, l, _⟩
  · let t0 : AuthQuery S := .recvOPK k j o (msgDummy true j.val o.val)
    exact (charm true k.val j.val o.val _).trans
      ((costAtS_dispatchAuthQ_ge _ _ _ _ _ _ _ _ _ _ _ _ dfltA1sSt t0).trans
        ((a1s2KindProgH_splitCert S b).on_le dfltA1sSt t0 rfl))
  · let t0 : AuthQuery S := .recvNoOPK k j l (msgDummy false j.val l.val)
    exact (charm false k.val j.val l.val _).trans
      ((costAtS_dispatchAuthQ_ge _ _ _ _ _ _ _ _ _ _ _ _ dfltA1sSt t0).trans
        ((a1s2KindProgH_splitCert S b).on_le dfltA1sSt t0 rfl))

private theorem bits_kcap_le_195 {S : Setup} {b : QueryBudget} (hq : b.q_total ≤ 2 ^ 192) :
    bits (AuthKindFuels.ofBudget S b).K_cap ≤ 195 := by
  let F := AuthKindFuels.ofBudget S b
  have hCapLe : F.K_cap ≤ 3 * b.q_total + 1 := by
    dsimp only [F, AuthKindFuels.ofBudget]
    have := Nat.min_le_right b.q_on b.q_total
    have := Nat.min_le_right (b.q_ro + b.q_roRoot) b.q_total
    omega
  rcases Nat.eq_zero_or_pos F.K_cap with h0 | hp
  · dsimp only [F] at h0; rw [h0]; decide
  · have hlt : F.K_cap < 2 ^ 194 := by omega
    have hlog := Nat.log_lt_of_lt_pow hp.ne' hlt
    dsimp only [F] at hlog; unfold bits; omega

/-! ## §3. Joint `handle` `AuTSigStepXOK` + `AuSigStShortT` Closer Across All 12 Arms -/

private abbrev sigFpNoRo (fp : FuelPoly) : Prop :=
  fp.kRo = 0 ∧ (fp.c ≤ 5000000000 ∧ fp.kOn + fp.kDh + fp.kRo ≤ 4000000000) ∧
  fp.kOn2 = 0 ∧ fp.kDh2 = 0 ∧ fp.kH = 0 ∧ fp.kL = 0 ∧ fp.kHL = 0 ∧ fp.kOnL = 0 ∧ fp.kDhL = 0

private abbrev sigFpRo (fp : FuelPoly) : Prop :=
  fp.kRo ≤ 441000 ∧ (fp.c ≤ 5000000000 ∧ fp.kOn + fp.kDh + fp.kRo ≤ 4000000000) ∧
  fp.kOn2 = 0 ∧ fp.kDh2 = 0 ∧ fp.kH = 0 ∧ fp.kL = 0 ∧ fp.kHL = 0 ∧ fp.kOnL = 0 ∧ fp.kDhL = 0

private abbrev sigFpK1 (fp : FuelPoly) : Prop :=
  (fp.c ≤ 60000000 ∧ fp.kOn ≤ 300000 ∧ fp.kH ≤ 15000000) ∧
  fp.kOn2 = 0 ∧ fp.kDh = 0 ∧ fp.kDh2 = 0 ∧ fp.kRo = 0 ∧ fp.kL = 0 ∧ fp.kHL = 0 ∧ fp.kOnL = 0 ∧ fp.kDhL = 0

private theorem sShp_initPrin (F : AuthKindFuels) :
    CShp.le a1s2ShadowStTy (sInitPrin.r F).2.1.2.1 sigStShp = true ∧ sigFpNoRo (sInitPrin.r F).1 := by
  dsimp only [sInitPrin.r]; decide
private theorem sShp_corrupt (F : AuthKindFuels) :
    CShp.le a1s2ShadowStTy (sCorrupt.r F).2.1.2.1 sigStShp = true ∧ sigFpNoRo (sCorrupt.r F).1 := by
  dsimp only [sCorrupt.r]; decide
private theorem sShp_genSPK (F : AuthKindFuels) :
    CShp.le a1s2ShadowStTy (sGenSPK.r F).2.1.2.1 sigStShp = true ∧ sigFpNoRo (sGenSPK.r F).1 := by
  dsimp only [sGenSPK.r]; decide
private theorem sShp_genOPK (F : AuthKindFuels) :
    CShp.le a1s2ShadowStTy (sGenOPK.r F).2.1.2.1 sigStShp = true ∧ sigFpNoRo (sGenOPK.r F).1 := by
  dsimp only [sGenOPK.r]; decide
private theorem sShp_sendT (S : Setup) (F : AuthKindFuels) :
    CShp.le a1s2ShadowStTy (sSendT.r S F).2.1.2.1 sigStShp = true ∧ sigFpRo (sSendT.r S F).1 := by
  dsimp only [sSendT.r]; decide
private theorem sShp_sendF (S : Setup) (F : AuthKindFuels) :
    CShp.le a1s2ShadowStTy (sSendF.r S F).2.1.2.1 sigStShp = true ∧ sigFpRo (sSendF.r S F).1 := by
  dsimp only [sSendF.r]; decide
private theorem sShp_recvT (S : Setup) (F : AuthKindFuels) :
    CShp.le a1s2ShadowStTy (sRecvT.r S F).2.1.2.1 sigStShp = true ∧ sigFpRo (sRecvT.r S F).1 := by
  dsimp only [sRecvT.r]; decide
private theorem sShp_recvF (S : Setup) (F : AuthKindFuels) :
    CShp.le a1s2ShadowStTy (sRecvF.r S F).2.1.2.1 sigStShp = true ∧ sigFpRo (sRecvF.r S F).1 := by
  dsimp only [sRecvF.r]; decide
private theorem sShp_roQ (F : AuthKindFuels) :
    CShp.le a1s2ShadowStTy (sRoQ.r F).2.1.2.1 sigStShp = true ∧ sigFpK1 (sRoQ.r F).1 := by
  dsimp only [sRoQ.r]; decide
private theorem sShp_roRoot (F : AuthKindFuels) :
    CShp.le a1s2ShadowStTy (sRoRoot.r F).2.1.2.1 sigStShp = true ∧ sigFpK1 (sRoRoot.r F).1 := by
  dsimp only [sRoRoot.r]; decide
private theorem sShp_reveal (F : AuthKindFuels) :
    CShp.le a1s2ShadowStTy (sReveal.r F).2.1.2.1 sigStShp = true ∧ sigFpNoRo (sReveal.r F).1 := by
  dsimp only [sReveal.r]; decide
private theorem sShp_reg (F : AuthKindFuels) :
    CShp.le a1s2ShadowStTy (sReg.r F).2.1.2.1 sigStShp = true ∧ sigFpNoRo (sReg.r F).1 := by
  dsimp only [sReg.r]; decide

private theorem sig_len_le_116508 {n L : ℕ} (hn : n ≤ ramWireMax) (hL : 9 * L ≤ n) : L ≤ 116508 := by
  have hn' : n ≤ 1048576 := hn; omega

private theorem sig_len2_le_116508 {n L1 L2 : ℕ} (hn : n ≤ ramWireMax) (hL : 9 * (L1 + L2) ≤ n) :
    L1 ≤ 116508 ∧ L2 ≤ 116508 := by
  have hn' : n ≤ 1048576 := hn; omega

private theorem sig_fp_k0_le (F : AuthKindFuels) (mDh q m0 cOn n costR xStep : ℕ) (fp : FuelPoly)
    (hKonQ : F.K_on ≤ q) (hKonM : F.K_on ≤ m0) (hDh : mDh ≤ F.K_on) (hKroQ : F.K_ro ≤ q)
    (hCost : costR ≤ 2030 * cOn) (hX : xStep ≤ fp.eval F mDh 0)
    (hRoC : fp.kRo = 0 ∨ (fp.kRo ≤ 441000 ∧ 50 * F.K_ro ≤ cOn))
    (hBnd : fp.c ≤ 5000000000 ∧ fp.kOn + fp.kDh + fp.kRo ≤ 4000000000)
    (hZero : fp.kOn2 = 0 ∧ fp.kDh2 = 0 ∧ fp.kH = 0 ∧ fp.kL = 0 ∧ fp.kHL = 0 ∧ fp.kOnL = 0 ∧ fp.kDhL = 0) :
    xStep ≤ 4000000000 * (q + 1) + 202 * (n + 1) + 5350000000 ∧
    costR + xStep ≤ 10850 * cOn + 4000000000 * (m0 + 1) + 210 * (n + 1) + 5350000000 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hZero
  obtain ⟨hc, hs⟩ := hBnd
  dsimp only [FuelPoly.eval] at hX
  rw [h1, h2, h3, h4, h5, h6, h7] at hX
  simp only [Nat.zero_mul, Nat.add_zero, Nat.mul_zero] at hX
  have hA : fp.kOn * F.K_on + fp.kDh * mDh + fp.kRo * F.K_ro ≤ 4000000000 * q := by
    have hA1 : fp.kOn * F.K_on ≤ fp.kOn * q := Nat.mul_le_mul_left _ hKonQ
    have hA2 : fp.kDh * mDh ≤ fp.kDh * q := Nat.mul_le_mul_left _ (hDh.trans hKonQ)
    have hA3 : fp.kRo * F.K_ro ≤ fp.kRo * q := Nat.mul_le_mul_left _ hKroQ
    have hA4 : (fp.kOn + fp.kDh + fp.kRo) * q ≤ 4000000000 * q := Nat.mul_le_mul_right _ hs
    rw [Nat.add_mul, Nat.add_mul] at hA4; omega
  have hB : fp.kOn * F.K_on + fp.kDh * mDh ≤ 4000000000 * m0 := by
    have hB1 : fp.kOn * F.K_on ≤ fp.kOn * m0 := Nat.mul_le_mul_left _ hKonM
    have hB2 : fp.kDh * mDh ≤ fp.kDh * m0 := Nat.mul_le_mul_left _ (hDh.trans hKonM)
    have hB3 : (fp.kOn + fp.kDh + fp.kRo) * m0 ≤ 4000000000 * m0 := Nat.mul_le_mul_right _ hs
    rw [Nat.add_mul, Nat.add_mul] at hB3; omega
  have hRo : fp.kRo * F.K_ro ≤ 8820 * cOn := by
    rcases hRoC with h0 | ⟨hr, hcOn⟩
    · simp [h0]
    · have : fp.kRo * F.K_ro ≤ 441000 * F.K_ro := Nat.mul_le_mul_right _ hr
      omega
  exact ⟨by omega, by omega⟩

private theorem sig_fp_k1_le (F : AuthKindFuels) (mDh q m0 cOff n costR xStep : ℕ) (fp : FuelPoly)
    (hKonQ : F.K_on ≤ q) (hbCap : bits F.K_cap ≤ 195)
    (hcOff : 4420 * bits F.K_cap + 1359 * F.K_on ≤ cOff)
    (hCost : costR ≤ 2030 * cOff) (hX : xStep ≤ fp.eval F mDh 0)
    (hBnd : fp.c ≤ 60000000 ∧ fp.kOn ≤ 300000 ∧ fp.kH ≤ 15000000)
    (hZero : fp.kOn2 = 0 ∧ fp.kDh = 0 ∧ fp.kDh2 = 0 ∧ fp.kRo = 0 ∧ fp.kL = 0 ∧ fp.kHL = 0 ∧ fp.kOnL = 0 ∧ fp.kDhL = 0) :
    xStep ≤ 4000000000 * (q + 1) + 202 * (n + 1) + 5350000000 ∧
    costR + xStep ≤ 10850 * cOff + 160000000 * m0 + 400000000 + 30 * (n + 1) + 69000 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hZero
  obtain ⟨hc, hon, hh⟩ := hBnd
  dsimp only [FuelPoly.eval] at hX
  rw [h1, h2, h3, h4, h5, h6, h7, h8] at hX
  simp only [Nat.zero_mul, Nat.add_zero, Nat.mul_zero] at hX
  have havl : avlHeightCap F.K_cap = 2 * bits F.K_cap := rfl
  rw [havl] at hX
  have : fp.kOn * F.K_on ≤ 300000 * F.K_on := Nat.mul_le_mul_right _ hon
  have : fp.kH * (2 * bits F.K_cap) ≤ 15000000 * (2 * bits F.K_cap) := Nat.mul_le_mul_right _ hh
  exact ⟨by omega, by omega⟩

private abbrev ArmRes {α σ out : Ty pqAtomicSig} (w : ℕ) (F : AuthKindFuels) (mDh : ℕ)
    (stShp : CShp σ) (arm : Comp pqAtomicOps pqAuthSigAndDdhIface [α, σ, authQueryAtomicTy] (.prod out σ))
    (fp : FuelPoly) (x : α.denote) (s : σ.denote) (q : authQueryAtomicTy.denote) : Prop :=
  dynX auSigDdhRawAns (auSigDdhRawSiteD w) (canonAuTruncC tightWidths arm) (.cons x (.cons s (.cons q .nil))) ≤
    fp.eval F mDh 0 ∧
  ∀ v ∈ gsupp pqAuthSigAndDdhIface auSigDdhRawAns
      (wireEval (canonAuTruncC tightWidths arm) (.cons x (.cons s (.cons q .nil)))),
    CShpOK 0 σ stShp v.2

private theorem sArm_initPrin {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (F : AuthKindFuels)
    (u : ℕ) {s : a1s2ShadowStTy.denote} {q : authQueryAtomicTy.denote}
    (hSt : AuSigStShortT s) (hQ : CShpOK 0 authQueryAtomicTy (AutoPqAuthWalk.cW _) q) :
    ArmRes w F F.M_dh sigStShp (a1sArm_initPrin F) (sInitPrin.r F).1 u s q :=
  auSigDdh_arm_of_cert hw64 hw192 F F.M_dh sigStShp (a1sArm_initPrin F)
    (sInitPrin.cert F) (by rw [cSInitPrin.cert F]; exact ⟨le_rfl, le_rfl, trivial⟩)
    (sShp_initPrin F).1 (x := u) trivial hSt hQ

private theorem sArm_corrupt {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (F : AuthKindFuels)
    (u : ℕ) {s : a1s2ShadowStTy.denote} {q : authQueryAtomicTy.denote}
    (hSt : AuSigStShortT s) (hQ : CShpOK 0 authQueryAtomicTy (AutoPqAuthWalk.cW _) q) :
    ArmRes w F F.M_dh sigStShp (a1sArm_corrupt F) (sCorrupt.r F).1 u s q :=
  auSigDdh_arm_of_cert hw64 hw192 F F.M_dh sigStShp (a1sArm_corrupt F)
    (sCorrupt.cert F) (by rw [cSCorrupt.cert F]; exact ⟨le_rfl, le_rfl, le_rfl, trivial⟩)
    (sShp_corrupt F).1 (x := u) trivial hSt hQ

private theorem sArm_genSPK {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (F : AuthKindFuels)
    (u j : ℕ) {s : a1s2ShadowStTy.denote} {q : authQueryAtomicTy.denote}
    (hSt : AuSigStShortT s) (hQ : CShpOK 0 authQueryAtomicTy (AutoPqAuthWalk.cW _) q) :
    ArmRes w F F.M_dh sigStShp (a1sArm_genSPKH F) (sGenSPK.r F).1 (u, j) s q :=
  auSigDdh_arm_of_cert hw64 hw192 F F.M_dh sigStShp (a1sArm_genSPKH F)
    (sGenSPK.cert F) (by rw [cSGenSPK.cert F]; exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, trivial⟩)
    (sShp_genSPK F).1 (x := (u, j)) ⟨trivial, trivial, fun h => nomatch h⟩ hSt hQ

private theorem sArm_genOPK {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (F : AuthKindFuels)
    (u j o : ℕ) {s : a1s2ShadowStTy.denote} {q : authQueryAtomicTy.denote}
    (hSt : AuSigStShortT s) (hQ : CShpOK 0 authQueryAtomicTy (AutoPqAuthWalk.cW _) q) :
    ArmRes w F F.M_dh sigStShp (a1sArm_genOPK F) (sGenOPK.r F).1 (u, (j, o)) s q :=
  auSigDdh_arm_of_cert hw64 hw192 F F.M_dh sigStShp (a1sArm_genOPK F)
    (sGenOPK.cert F) (by rw [cSGenOPK.cert F]; exact ⟨le_rfl, le_rfl, trivial⟩)
    (sShp_genOPK F).1 (x := (u, (j, o)))
    ⟨trivial, ⟨trivial, trivial, fun h => nomatch h⟩, fun h => nomatch h⟩ hSt hQ

private theorem sArm_sendT (S : Setup) (b : QueryBudget) {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {x : authSendQAtomicTy.denote} (hx : CShpOK 0 authSendQAtomicTy (AutoPqAuthWalk.cW _) x)
    {s : a1s2ShadowStTy.denote} {q : authQueryAtomicTy.denote}
    (hSt : AuSigStShortT s) (hQ : CShpOK 0 authQueryAtomicTy (AutoPqAuthWalk.cW _) q) :
    ArmRes w (AuthKindFuels.ofBudget S b) (AuthKindFuels.ofBudget S b).M_dh sigStShp
      (a1sArm_sendH S (AuthKindFuels.ofBudget S b) true) (sSendT.r S (AuthKindFuels.ofBudget S b)).1 x s q :=
  auSigDdh_arm_of_cert hw64 hw192 (AuthKindFuels.ofBudget S b) (AuthKindFuels.ofBudget S b).M_dh
    sigStShp (a1sArm_sendH S (AuthKindFuels.ofBudget S b) true)
    (sSendT.cert S (AuthKindFuels.ofBudget S b))
    (by rw [cSSendT.cert S _, AuthKindFuels.min_K_on_N_dh S b]
        exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl,
          le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, trivial⟩)
    (sShp_sendT S (AuthKindFuels.ofBudget S b)).1 hx hSt hQ

private theorem sArm_sendF (S : Setup) (b : QueryBudget) {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {x : authSendQAtomicTy.denote} (hx : CShpOK 0 authSendQAtomicTy (AutoPqAuthWalk.cW _) x)
    {s : a1s2ShadowStTy.denote} {q : authQueryAtomicTy.denote}
    (hSt : AuSigStShortT s) (hQ : CShpOK 0 authQueryAtomicTy (AutoPqAuthWalk.cW _) q) :
    ArmRes w (AuthKindFuels.ofBudget S b) (AuthKindFuels.ofBudget S b).M_dh sigStShp
      (a1sArm_sendH S (AuthKindFuels.ofBudget S b) false) (sSendF.r S (AuthKindFuels.ofBudget S b)).1 x s q :=
  auSigDdh_arm_of_cert hw64 hw192 (AuthKindFuels.ofBudget S b) (AuthKindFuels.ofBudget S b).M_dh
    sigStShp (a1sArm_sendH S (AuthKindFuels.ofBudget S b) false)
    (sSendF.cert S (AuthKindFuels.ofBudget S b))
    (by rw [cSSendF.cert S _, AuthKindFuels.min_K_on_N_dh S b]
        exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl,
          le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, trivial⟩)
    (sShp_sendF S (AuthKindFuels.ofBudget S b)).1 hx hSt hQ

private theorem sArm_recvT (S : Setup) (b : QueryBudget) {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {x : authRecvQAtomicTy.denote} (hx : CShpOK 0 authRecvQAtomicTy (AutoPqAuthWalk.cW _) x)
    {s : a1s2ShadowStTy.denote} {q : authQueryAtomicTy.denote}
    (hSt : AuSigStShortT s) (hQ : CShpOK 0 authQueryAtomicTy (AutoPqAuthWalk.cW _) q) :
    ArmRes w (AuthKindFuels.ofBudget S b) (AuthKindFuels.ofBudget S b).M_dh sigStShp
      (a1sArm_recv S (AuthKindFuels.ofBudget S b) true) (sRecvT.r S (AuthKindFuels.ofBudget S b)).1 x s q :=
  auSigDdh_arm_of_cert hw64 hw192 (AuthKindFuels.ofBudget S b) (AuthKindFuels.ofBudget S b).M_dh
    sigStShp (a1sArm_recv S (AuthKindFuels.ofBudget S b) true)
    (sRecvT.cert S (AuthKindFuels.ofBudget S b))
    (by rw [cSRecvT.cert S _, AuthKindFuels.min_K_on_N_dh S b]
        exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl,
          le_rfl, le_rfl, trivial⟩)
    (sShp_recvT S (AuthKindFuels.ofBudget S b)).1 hx hSt hQ

private theorem sArm_recvF (S : Setup) (b : QueryBudget) {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {x : authRecvQAtomicTy.denote} (hx : CShpOK 0 authRecvQAtomicTy (AutoPqAuthWalk.cW _) x)
    {s : a1s2ShadowStTy.denote} {q : authQueryAtomicTy.denote}
    (hSt : AuSigStShortT s) (hQ : CShpOK 0 authQueryAtomicTy (AutoPqAuthWalk.cW _) q) :
    ArmRes w (AuthKindFuels.ofBudget S b) (AuthKindFuels.ofBudget S b).M_dh sigStShp
      (a1sArm_recv S (AuthKindFuels.ofBudget S b) false) (sRecvF.r S (AuthKindFuels.ofBudget S b)).1 x s q :=
  auSigDdh_arm_of_cert hw64 hw192 (AuthKindFuels.ofBudget S b) (AuthKindFuels.ofBudget S b).M_dh
    sigStShp (a1sArm_recv S (AuthKindFuels.ofBudget S b) false)
    (sRecvF.cert S (AuthKindFuels.ofBudget S b))
    (by rw [cSRecvF.cert S _, AuthKindFuels.min_K_on_N_dh S b]
        exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, trivial⟩)
    (sShp_recvF S (AuthKindFuels.ofBudget S b)).1 hx hSt hQ

private theorem sArm_roQ {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (F : AuthKindFuels)
    (sec : Bytes) (hL : sec.length ≤ 116508) {s : a1s2ShadowStTy.denote} {q : authQueryAtomicTy.denote}
    (hSt : AuSigStShortT s) (hQ : CShpOK 0 authQueryAtomicTy (AutoPqAuthWalk.cW _) q) :
    ArmRes w F F.M_dh sigStShp (a1sArm_roQuery F) (sRoQ.r F).1 sec s q :=
  auSigDdh_arm_of_cert hw64 hw192 F F.M_dh sigStShp (a1sArm_roQuery F)
    (sRoQ.cert F) (by rw [cSRoQ.cert F]; exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, trivial⟩)
    (sShp_roQ F).1 (x := sec) (cShpOK_cW_bytes hL) hSt hQ

private theorem sArm_roRoot {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (F : AuthKindFuels)
    (rk dh : Bytes) (hL1 : rk.length ≤ 116508) (hL2 : dh.length ≤ 116508)
    {s : a1s2ShadowStTy.denote} {q : authQueryAtomicTy.denote}
    (hSt : AuSigStShortT s) (hQ : CShpOK 0 authQueryAtomicTy (AutoPqAuthWalk.cW _) q) :
    ArmRes w F F.M_dh sigStShp (a1sArm_roRootQueryH F) (sRoRoot.r F).1 (rk, dh) s q :=
  auSigDdh_arm_of_cert hw64 hw192 F F.M_dh sigStShp (a1sArm_roRootQueryH F)
    (sRoRoot.cert F) (by rw [cSRoRoot.cert F]; exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, trivial⟩)
    (sShp_roRoot F).1 (x := (rk, dh))
    ⟨cShpOK_cW_bytes hL1, cShpOK_cW_bytes hL2, fun h => nomatch h⟩ hSt hQ

private theorem sArm_reveal {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (F : AuthKindFuels)
    {s : a1s2ShadowStTy.denote} {q : authQueryAtomicTy.denote}
    (hSt : AuSigStShortT s) (hQ : CShpOK 0 authQueryAtomicTy (AutoPqAuthWalk.cW _) q) :
    ArmRes w F F.M_dh sigStShp (a1sArm_revealDh F) (sReveal.r F).1 () s q :=
  auSigDdh_arm_of_cert hw64 hw192 F F.M_dh sigStShp (a1sArm_revealDh F)
    (sReveal.cert F) (by rw [cSReveal.cert F]; exact ⟨le_rfl, trivial⟩)
    (sShp_reveal F).1 (x := ()) trivial hSt hQ

private theorem sArm_reg {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (F : AuthKindFuels)
    (sk : Bytes) (hL : sk.length ≤ 116508) {s : a1s2ShadowStTy.denote} {q : authQueryAtomicTy.denote}
    (hSt : AuSigStShortT s) (hQ : CShpOK 0 authQueryAtomicTy (AutoPqAuthWalk.cW _) q) :
    ArmRes w F F.M_dh sigStShp (a1sArm_registerKey F) (sReg.r F).1 sk s q :=
  auSigDdh_arm_of_cert hw64 hw192 F F.M_dh sigStShp (a1sArm_registerKey F)
    (sReg.cert F) (by rw [cSReg.cert F]; exact ⟨le_rfl, trivial⟩)
    (sShp_reg F).1 (x := sk) (cShpOK_cW_bytes hL) hSt hQ

private theorem gsupp_eq_mp {β : Ty pqAtomicSig}
    {oc1 oc2 : _root_.OracleComp (_root_.unifSpec + Computational.Proofs.WordRAM.Compile.Interface.wireSpec pqAuthSigAndDdhIface) β.denote}
    (heq : oc1 = oc2) {v : β.denote}
    (hv : v ∈ gsupp pqAuthSigAndDdhIface auSigDdhRawAns oc1) :
    v ∈ gsupp pqAuthSigAndDdhIface auSigDdhRawAns oc2 :=
  heq ▸ hv

private theorem sig_handle_core (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hw0 : 0 < w) (hn : n ≤ ramWireMax)
    (hq : b.q_total ≤ 2 ^ 192)
    (s : a1s2ShadowStTy.denote) (hSt : AuSigStShortT s)
    (t : AuthQuery S) (hWire : ((authGame S).encQ t).length ≤ n) :
    AuTSigStepXOK S b w hw0 n s t ∧
    ∀ v ∈ gsupp (kiSdJ w hw0) (auTSigAns w hw0)
        (wireEval (canonAuTSigR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil))),
      AuSigStShortT v.2 := by
  let F := AuthKindFuels.ofBudget S b
  have hOps : CompOps (fun o => pqAuthMFOpB o = true) (canonAuTSigR S b w hw0).handle :=
    (redOps_of_redOpsB (O := pqAtomicOps) pqAuthMFOpB _ (by
      rw [canonAuTSigR, redOpsB_reSampR, redOpsB_canonAuTruncR_pqAuthMFOpB, redOpsB_pqAuthMFOpB_clampIn1]
      exact a1s2H_pqAuthMFOpB S b)).2.1
  have hExLe : exactX (auTSigAns w hw0) (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap)
        (canonAuTSigR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
      dynX auSigDdhRawAns (auSigDdhRawSiteD w)
        (canonAuTruncC tightWidths (a1s2KindHandleH S b)) (.cons s (.cons ((authCodec S).qenc t) .nil)) :=
    (auSigDdh_exactX_le_dynX hw0 _ hOps _).trans (dynX_reSampC_eq_sigDdh hw0 _ _).le
  have hGs : ∀ v, v ∈ gsupp (kiSdJ w hw0) (auTSigAns w hw0)
        (wireEval (canonAuTSigR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil))) →
      v ∈ gsupp pqAuthSigAndDdhIface auSigDdhRawAns
        (wireEval (canonAuTruncC tightWidths (a1s2KindHandleH S b)) (.cons s (.cons ((authCodec S).qenc t) .nil))) :=
    fun v hv => auTSig_reSamp_gsupp_mem hw0 (canonAuTruncC tightWidths (a1s2KindHandleH S b))
      (.cons s (.cons ((authCodec S).qenc t) .nil)) hv
  have hDisp := dynX_and_wireEval_dispatch (S := S) (w := w)
    (a1sArm_initPrin F) (a1sArm_corrupt F) (a1sArm_genSPKH F) (a1sArm_genOPK F)
    (a1sArm_sendH S F true) (a1sArm_sendH S F false) (a1sArm_recv S F true) (a1sArm_recv S F false)
    (a1sArm_roQuery F) (a1sArm_roRootQueryH F) (a1sArm_revealDh F) (a1sArm_registerKey F) s
  have hHnd : a1s2KindHandleH S b = dispatchAuthQ .v1
      (a1sArm_initPrin F) (a1sArm_corrupt F) (a1sArm_genSPKH F) (a1sArm_genOPK F)
      (a1sArm_sendH S F true) (a1sArm_sendH S F false) (a1sArm_recv S F true) (a1sArm_recv S F false)
      (a1sArm_roQuery F) (a1sArm_roRootQueryH F) (a1sArm_revealDh F) (a1sArm_registerKey F) := rfl
  rw [hHnd] at hExLe hGs
  generalize canonAuTruncC tightWidths (dispatchAuthQ .v1
    (a1sArm_initPrin F) (a1sArm_corrupt F) (a1sArm_genSPKH F) (a1sArm_genOPK F)
    (a1sArm_sendH S F true) (a1sArm_sendH S F false) (a1sArm_recv S F true) (a1sArm_recv S F false)
    (a1sArm_roQuery F) (a1sArm_roRootQueryH F) (a1sArm_revealDh F) (a1sArm_registerKey F)) = D at hExLe hGs hDisp
  have hCost58 := auSig_handle_costAtS_le58 S b hw0 s t
  have hCert0 : authQueryKind t = 0 →
      35 * costAtS (canonAuTSigR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
        2030 * (canonAuthSplitNums S b).sig.cOn := fun h0 =>
    hCost58.trans (Nat.mul_le_mul_left 2030 ((a1s2KindProgH_splitCert S b).on_le s t h0))
  have hCert1 : authQueryKind t = 1 →
      35 * costAtS (canonAuTSigR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
        2030 * (canonAuthSplitNums S b).sig.cOff := fun h1 =>
    hCost58.trans (Nat.mul_le_mul_left 2030 ((a1s2KindProgH_splitCert S b).off_le s t h1))
  unfold AuTSigStepXOK; dsimp only
  generalize hCr : 35 * costAtS (canonAuTSigR S b w hw0).handle
      (.cons s (.cons ((authCodec S).qenc t) .nil)) = costR at hCert0 hCert1 ⊢
  suffices hD :
      (dynX auSigDdhRawAns (auSigDdhRawSiteD w) D (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
        4000000000 * (b.q_total + 1) + 202 * (n + 1) + 5350000000 ∧
      costR + dynX auSigDdhRawAns (auSigDdhRawSiteD w) D (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
        if (authGame S).kind t = 0 then
          10850 * (canonAuthSplitNums S b).sig.cOn + 4000000000 * (authKindCounts b 0 + 1) +
            210 * (n + 1) + 5350000000
        else
          10850 * (canonAuthSplitNums S b).sig.cOff + 160000000 * authKindCounts b 0 +
            400000000 + 30 * (n + 1) + 69000) ∧
      ∀ v ∈ gsupp pqAuthSigAndDdhIface auSigDdhRawAns
          (wireEval D (.cons s (.cons ((authCodec S).qenc t) .nil))),
        AuSigStShortT v.2 by
    exact ⟨⟨hExLe.trans hD.1.1, (Nat.add_le_add_left hExLe costR).trans hD.1.2⟩,
      fun v hv => hD.2 v (hGs v hv)⟩
  clear hExLe hGs hHnd hOps hCost58 hCr
  dsimp only at hDisp
  have hQ := cShpOK_cW_qenc hn t hWire
  have hwB := authQuery_wire_bytes_le (S := S) (n := n)
  have hKonQ : F.K_on ≤ b.q_total := AuthKindFuels.K_on_le_q_total S b
  have hKonM0 : F.K_on ≤ authKindCounts b 0 := (AuthKindFuels.K_on_eq_M_on S b).le
  have hKroQ : F.K_ro ≤ b.q_total := AuthKindFuels.K_ro_le_q_total S b
  have hDhKon : F.M_dh ≤ F.K_on := by rw [AuthKindFuels.K_on_eq_M_on]; exact Nat.min_le_left _ _
  cases t with
  | initPrin u =>
      have ⟨hdx, hst⟩ := sArm_initPrin hw64 hw192 F u.val hSt hQ
      have ⟨hd1, hd2⟩ := hDisp.1 u
      have hk : (authGame S).kind (.initPrin u) = 0 := rfl; simp only [hk, ↓reduceIte]
      have hC := (sShp_initPrin F).2
      exact ⟨sig_fp_k0_le F F.M_dh b.q_total (authKindCounts b 0) (canonAuthSplitNums S b).sig.cOn n _ _
        (sInitPrin.r F).1 hKonQ hKonM0 hDhKon hKroQ (hCert0 rfl) (hd1.le.trans hdx)
        (Or.inl hC.1) hC.2.1 hC.2.2, fun v hv => hst v (gsupp_eq_mp hd2 hv)⟩
  | corruptIK u =>
      have ⟨hdx, hst⟩ := sArm_corrupt hw64 hw192 F u.val hSt hQ
      have ⟨hd1, hd2⟩ := hDisp.2.1 u
      have hk : (authGame S).kind (.corruptIK u) = 0 := rfl; simp only [hk, ↓reduceIte]
      have hC := (sShp_corrupt F).2
      exact ⟨sig_fp_k0_le F F.M_dh b.q_total (authKindCounts b 0) (canonAuthSplitNums S b).sig.cOn n _ _
        (sCorrupt.r F).1 hKonQ hKonM0 hDhKon hKroQ (hCert0 rfl) (hd1.le.trans hdx)
        (Or.inl hC.1) hC.2.1 hC.2.2, fun v hv => hst v (gsupp_eq_mp hd2 hv)⟩
  | genSPK u j =>
      have ⟨hdx, hst⟩ := sArm_genSPK hw64 hw192 F u.val j.val hSt hQ
      have ⟨hd1, hd2⟩ := hDisp.2.2.1 u j
      have hk : (authGame S).kind (.genSPK u j) = 0 := rfl; simp only [hk, ↓reduceIte]
      have hC := (sShp_genSPK F).2
      exact ⟨sig_fp_k0_le F F.M_dh b.q_total (authKindCounts b 0) (canonAuthSplitNums S b).sig.cOn n _ _
        (sGenSPK.r F).1 hKonQ hKonM0 hDhKon hKroQ (hCert0 rfl) (hd1.le.trans hdx)
        (Or.inl hC.1) hC.2.1 hC.2.2, fun v hv => hst v (gsupp_eq_mp hd2 hv)⟩
  | genOPK u j o =>
      have ⟨hdx, hst⟩ := sArm_genOPK hw64 hw192 F u.val j.val o.val hSt hQ
      have ⟨hd1, hd2⟩ := hDisp.2.2.2.1 u j o
      have hk : (authGame S).kind (.genOPK u j o) = 0 := rfl; simp only [hk, ↓reduceIte]
      have hC := (sShp_genOPK F).2
      exact ⟨sig_fp_k0_le F F.M_dh b.q_total (authKindCounts b 0) (canonAuthSplitNums S b).sig.cOn n _ _
        (sGenOPK.r F).1 hKonQ hKonM0 hDhKon hKroQ (hCert0 rfl) (hd1.le.trans hdx)
        (Or.inl hC.1) hC.2.1 hC.2.2, fun v hv => hst v (gsupp_eq_mp hd2 hv)⟩
  | sendOPK u i bu m0 m1 =>
      have hcOn := canonAuthSplitNums_sig_cOn_ge_send S b _ (Or.inl ⟨u, i, bu, m0, m1, rfl⟩)
      have ⟨hdx, hst⟩ := sArm_sendT S b hw64 hw192
        (cShpOK_cW_send hn u.val i.val bu m0 m1 (hwB.1 u i bu m0 m1 hWire)) hSt hQ
      have ⟨hd1, hd2⟩ := hDisp.2.2.2.2.1 u i bu m0 m1
      have hk : (authGame S).kind (.sendOPK u i bu m0 m1) = 0 := rfl; simp only [hk, ↓reduceIte]
      have hC := (sShp_sendT S F).2
      exact ⟨sig_fp_k0_le F F.M_dh b.q_total (authKindCounts b 0) (canonAuthSplitNums S b).sig.cOn n _ _
        (sSendT.r S F).1 hKonQ hKonM0 hDhKon hKroQ (hCert0 rfl) (hd1.le.trans hdx)
        (Or.inr ⟨hC.1, hcOn⟩) hC.2.1 hC.2.2, fun v hv => hst v (gsupp_eq_mp hd2 hv)⟩
  | sendNoOPK u i bu m0 m1 =>
      have hcOn := canonAuthSplitNums_sig_cOn_ge_send S b _ (Or.inr ⟨u, i, bu, m0, m1, rfl⟩)
      have ⟨hdx, hst⟩ := sArm_sendF S b hw64 hw192
        (cShpOK_cW_send hn u.val i.val bu m0 m1 (hwB.2.1 u i bu m0 m1 hWire)) hSt hQ
      have ⟨hd1, hd2⟩ := hDisp.2.2.2.2.2.1 u i bu m0 m1
      have hk : (authGame S).kind (.sendNoOPK u i bu m0 m1) = 0 := rfl; simp only [hk, ↓reduceIte]
      have hC := (sShp_sendF S F).2
      exact ⟨sig_fp_k0_le F F.M_dh b.q_total (authKindCounts b 0) (canonAuthSplitNums S b).sig.cOn n _ _
        (sSendF.r S F).1 hKonQ hKonM0 hDhKon hKroQ (hCert0 rfl) (hd1.le.trans hdx)
        (Or.inr ⟨hC.1, hcOn⟩) hC.2.1 hC.2.2, fun v hv => hst v (gsupp_eq_mp hd2 hv)⟩
  | recvOPK k j o m =>
      have hcOn := canonAuthSplitNums_sig_cOn_ge_recv S b (Or.inl ⟨k, j, o, trivial⟩)
      have ⟨hdx, hst⟩ := sArm_recvT S b hw64 hw192
        (cShpOK_cW_recv hn k.val j.val o.val m (hwB.2.2.1 k j o m hWire)) hSt hQ
      have ⟨hd1, hd2⟩ := hDisp.2.2.2.2.2.2.1 k j o m
      have hk : (authGame S).kind (.recvOPK k j o m) = 0 := rfl; simp only [hk, ↓reduceIte]
      have hC := (sShp_recvT S F).2
      exact ⟨sig_fp_k0_le F F.M_dh b.q_total (authKindCounts b 0) (canonAuthSplitNums S b).sig.cOn n _ _
        (sRecvT.r S F).1 hKonQ hKonM0 hDhKon hKroQ (hCert0 rfl) (hd1.le.trans hdx)
        (Or.inr ⟨hC.1, hcOn⟩) hC.2.1 hC.2.2, fun v hv => hst v (gsupp_eq_mp hd2 hv)⟩
  | recvNoOPK k j l m =>
      have hcOn := canonAuthSplitNums_sig_cOn_ge_recv S b (Or.inr ⟨k, j, l, trivial⟩)
      have ⟨hdx, hst⟩ := sArm_recvF S b hw64 hw192
        (cShpOK_cW_recv hn k.val j.val l.val m (hwB.2.2.2.1 k j l m hWire)) hSt hQ
      have ⟨hd1, hd2⟩ := hDisp.2.2.2.2.2.2.2.1 k j l m
      have hk : (authGame S).kind (.recvNoOPK k j l m) = 0 := rfl; simp only [hk, ↓reduceIte]
      have hC := (sShp_recvF S F).2
      exact ⟨sig_fp_k0_le F F.M_dh b.q_total (authKindCounts b 0) (canonAuthSplitNums S b).sig.cOn n _ _
        (sRecvF.r S F).1 hKonQ hKonM0 hDhKon hKroQ (hCert0 rfl) (hd1.le.trans hdx)
        (Or.inr ⟨hC.1, hcOn⟩) hC.2.1 hC.2.2, fun v hv => hst v (gsupp_eq_mp hd2 hv)⟩
  | roQuery sec =>
      have hcOff := canonAuthSplitNums_sig_cOff_ge S b
      have hbCap := bits_kcap_le_195 (S := S) hq
      have ⟨hdx, hst⟩ := sArm_roQ hw64 hw192 F sec (sig_len_le_116508 hn (hwB.2.2.2.2.1 sec hWire)) hSt hQ
      have ⟨hd1, hd2⟩ := hDisp.2.2.2.2.2.2.2.2.1 sec
      have hk : (authGame S).kind (.roQuery sec) = 1 := rfl; simp only [hk, Nat.one_ne_zero, ↓reduceIte]
      have hC := (sShp_roQ F).2
      exact ⟨sig_fp_k1_le F F.M_dh b.q_total (authKindCounts b 0) (canonAuthSplitNums S b).sig.cOff n _ _
        (sRoQ.r F).1 hKonQ hbCap hcOff (hCert1 rfl) (hd1.le.trans hdx)
        hC.1 hC.2, fun v hv => hst v (gsupp_eq_mp hd2 hv)⟩
  | roRootQuery rk dh =>
      have hcOff := canonAuthSplitNums_sig_cOff_ge S b
      have hbCap := bits_kcap_le_195 (S := S) hq
      have ⟨hL1, hL2⟩ := sig_len2_le_116508 hn (hwB.2.2.2.2.2.1 rk dh hWire)
      have ⟨hdx, hst⟩ := sArm_roRoot hw64 hw192 F rk dh hL1 hL2 hSt hQ
      have ⟨hd1, hd2⟩ := hDisp.2.2.2.2.2.2.2.2.2.1 rk dh
      have hk : (authGame S).kind (.roRootQuery rk dh) = 1 := rfl; simp only [hk, Nat.one_ne_zero, ↓reduceIte]
      have hC := (sShp_roRoot F).2
      exact ⟨sig_fp_k1_le F F.M_dh b.q_total (authKindCounts b 0) (canonAuthSplitNums S b).sig.cOff n _ _
        (sRoRoot.r F).1 hKonQ hbCap hcOff (hCert1 rfl) (hd1.le.trans hdx)
        hC.1 hC.2, fun v hv => hst v (gsupp_eq_mp hd2 hv)⟩
  | revealDhSecrets =>
      have ⟨hdx, hst⟩ := sArm_reveal hw64 hw192 F hSt hQ
      have ⟨hd1, hd2⟩ := hDisp.2.2.2.2.2.2.2.2.2.2.1
      have hk : (authGame S).kind .revealDhSecrets = 0 := rfl; simp only [hk, ↓reduceIte]
      have hC := (sShp_reveal F).2
      exact ⟨sig_fp_k0_le F F.M_dh b.q_total (authKindCounts b 0) (canonAuthSplitNums S b).sig.cOn n _ _
        (sReveal.r F).1 hKonQ hKonM0 hDhKon hKroQ (hCert0 rfl) (hd1.le.trans hdx)
        (Or.inl hC.1) hC.2.1 hC.2.2, fun v hv => hst v (gsupp_eq_mp hd2 hv)⟩
  | registerKey sk =>
      have ⟨hdx, hst⟩ := sArm_reg hw64 hw192 F sk (sig_len_le_116508 hn (hwB.2.2.2.2.2.2 sk hWire)) hSt hQ
      have ⟨hd1, hd2⟩ := hDisp.2.2.2.2.2.2.2.2.2.2.2 sk
      have hk : (authGame S).kind (.registerKey sk) = 0 := rfl; simp only [hk, ↓reduceIte]
      have hC := (sShp_reg F).2
      exact ⟨sig_fp_k0_le F F.M_dh b.q_total (authKindCounts b 0) (canonAuthSplitNums S b).sig.cOn n _ _
        (sReg.r F).1 hKonQ hKonM0 hDhKon hKroQ (hCert0 rfl) (hd1.le.trans hdx)
        (Or.inl hC.1) hC.2.1 hC.2.2, fun v hv => hst v (gsupp_eq_mp hd2 hv)⟩

/-- Unconditional `AuTSigStepXOK` closer across all 12 `AuthQuery S` constructors. -/
theorem auTSigStepXOK_proved (S : Setup) (b : QueryBudget) {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hw0 : 0 < w) {n : ℕ} (hn : n ≤ ramWireMax) (hq : b.q_total ≤ 2 ^ 192)
    (s : a1s2ShadowStTy.denote) (hSt : AuSigStShortT s)
    (t : AuthQuery S) (hWire : ((authGame S).encQ t).length ≤ n) :
    AuTSigStepXOK S b w hw0 n s t :=
  (sig_handle_core S b hw64 hw192 hw0 hn hq s hSt t hWire).1

/-- `canonAuTSigR.handle` preserves `AuSigStShortT` at `n ≤ ramWireMax`. -/
theorem auSigStShortT_handle_canon (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hw0 : 0 < w) (hn : n ≤ ramWireMax)
    (hq : b.q_total ≤ 2 ^ 192)
    (s : a1s2ShadowStTy.denote) (hSt : AuSigStShortT s) (t : AuthQuery S)
    (hWire : ((authGame S).encQ t).length ≤ n)
    {v : (authCodec S).R.denote × a1s2ShadowStTy.denote}
    (hv : v ∈ gsupp (kiSdJ w hw0) (auTSigAns w hw0)
      (wireEval (canonAuTSigR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil)))) :
    AuSigStShortT v.2 :=
  (sig_handle_core S b hw64 hw192 hw0 hn hq s hSt t hWire).2 v hv

end Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqAuthSigDX
