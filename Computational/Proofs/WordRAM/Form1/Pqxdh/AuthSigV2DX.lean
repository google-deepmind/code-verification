/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.PqQueriesInLift
import Computational.Proofs.WordRAM.Compile.PqQueriesInLiftAuth
import Computational.Proofs.WordRAM.Compile.QueriesInTac
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhQencLev
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhTrunc58
import Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqAuthDomShort
import Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqAuthSigCerts
import Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscRen
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiInitFin

/-!
# Reflective `dynX` & State-Invariant Closer for `Auth.sig` (`AuthSigV2DX`)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigV2DX

open _root_.ReductionDsl (Comp Env Expr PB Ty Var bits bundleV pqAtomicOps)
open _root_.SignalPqxdh (AuthQuery Bytes PreKeyBundleInput PreKeyMsg QueryBudget Setup)
open _root_.SignalPqxdh.Costed (authCodec authQenc preKeyMsgV)
open _root_.SignalPqxdh.LegacyCosted (B gapDhDdhOracle pqGapDhIface pqPrimIface pqSig pqSigAndDdhIface pqxdhOps sigAndDdhOracle)
open _root_.SignalPqxdh.Security (authKindCounts authQueryKind)
open _root_.SignalPqxdh.Security.RAM (authGame)
open _root_.SignalPqxdh.Security.ReductionDsl (authStateTy fgPatchEntryTy)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (Ext a1gParams2Ty a1sCaseAPa2 a1sDummyPa a1sMk
  a1sStTy a1sTp a1sTpk bindV caseOptV eCaseOpt eCaseSum eFind emptyAuthStE emptySimE entryMatchesC
  eval_natEq extractHC fgSimTy findHonestC findMV fsBase fsMk koskSenderOkPowsC
  letV natEq pa2Role patchKeyTy recvQTy sendQTy stMk stPrin v)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (liftBase)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (liftGdhComp)
open SignalPqxdh.AtomicLift (compRename compRename_cost embedCtx embedEnv embedTy embedVal
  embedVal_projVal exprRename exprRename_eval mapComp mapExpr_eval projVal projVal_embedVal tlAuthSigDdh)
open SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels authQueryAtomicTy
  authRecvQAtomicTy authRespAtomicTy authSendQAtomicTy dispatchAuthQ wk1)
open SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (a1gHaltGuard2E a1s2KindInit
  a1s2ShadowStTy a1sArm_corrupt a1sArm_genOPK a1sArm_initPrin a1sArm_recv a1sArm_registerKey
  a1sArm_revealDh a1sArm_roQuery a1sCaseAPa2AtomicE a1sDelegateCoreArm a1sIsFrozenE a1sPutSimSigBE
  a1sSigBAtomicE a1sSimAtomicE a1sWrapNonSendArm auxSessSliceE emptyFgAuthShadowAuxE fgCoreArm_recv
  fgCoreArm_roQuery fgCoreOutTy fgRecvShadowB fgRecvShadowC liftCs1 liftGdh1 patchWithShadowC
  roParsedPrePosC seqFgEntryTy sessAuxLegTy)
open SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (a1s2KindHandleH a1s2KindProgH
  a1sArm_genSPKH a1sArm_roRootQueryH a1sArm_sendH a1sSendCheckLegCH fgCoreArm_sendH fgSend2ShadowCH)
open SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (aop avlHeightCap)
open Compile.CompXBExact (exactX)
open Compile.Interface (gsupp wireEval)
open Compile.PqAuthMFTable (pqAuthEMF pqAuthMFOpB)
open Form1.GenOKCAt (costAtS)
open AuthMkSimDynXEval (FuelPoly LoopCapTag compLoopCaps)
open AutoPqAuthSigCerts (cSCorrupt.cert cSGenOPK.cert cSGenSPK.cert cSInitPrin.cert cSRecvF.cert
  cSRecvT.cert cSReg.cert cSReveal.cert cSRoQ.cert cSRoRoot.cert cSSendF.cert cSSendT.cert
  sCorrupt.cert sCorrupt.r sGenOPK.cert sGenOPK.r sGenSPK.cert sGenSPK.r sInitPrin.cert sInitPrin.r
  sRecvF.cert sRecvF.r sRecvT.cert sRecvT.r sReg.cert sReg.r sReveal.cert sReveal.r sRoQ.cert sRoQ.r
  sRoRoot.cert sRoRoot.r sSendF.cert sSendF.r sSendT.cert sSendT.r)
open AutoPqAuthSigGdhDX (CShp CShpOK auSigDdhRawAns auSigDdhRawSiteD evalCompDXC gsupp_reSampC_sigDdh)
open AutoPqAuthWalk (auSigDdh_arm_of_cert cShpOK_cW_bytes cShpOK_cW_qenc cShpOK_cW_recv
  cShpOK_cW_send cW sigStShp)
open AutoPqCanonMiscRen (compRename_costAtS costAtS_bind_ge_left costAtS_bind_ret_ge)
open CanonAuFuelsT (canonAuTSigR canonAuTruncC)

abbrev IAu := _root_.SignalPqxdh.Costed.pqAuthSigAndDdhIface
abbrev AuComp Γ t := Comp pqAtomicOps IAu Γ t
abbrev AuExpr Γ t := Expr pqAtomicOps Γ t
abbrev auTSigAns (w : ℕ) (hw0 : 0 < w) :=
  PqQuerySerG.nativeAnsAG (CanonComp.ansBridgeReSamp Native.PqAnsBridge.pqAuthSigDdhAnsBridge (Form1.Pqxdh.Link.pqBaseSampFn w hw0))
    (PqQuerySerG.auAuthSigDdhCapG PqCanonSimHoles.authAnsCap)
abbrev SigEC (w : ℕ) (hw0 : 0 < w) := PqQuerySerG.pqECNatAuthSigDdhCapG w hw0 PqCanonSimHoles.authAnsCap
abbrev AuSt := a1s2ShadowStTy
abbrev AuQ := authQueryAtomicTy
abbrev AuR := authRespAtomicTy
abbrev J := PqCanonKeyIndArmLeaves.kiSdJ
abbrev sNums := PqCanonHeadline.canonAuthSplitNums
abbrev xLim (q n : ℕ) : ℕ := 4000000000 * (q + 1) + 202 * (n + 1) + 5350000000
abbrev k0Lim (cOn m0 n : ℕ) : ℕ := 10850 * cOn + 4000000000 * (m0 + 1) + 210 * (n + 1) + 5350000000
abbrev k1Lim (cOff m0 n : ℕ) : ℕ := 10850 * cOff + 160000000 * m0 + 400000000 + 30 * (n + 1) + 69000
private abbrev PExpr := Expr pqxdhOps
private abbrev GComp := Comp pqxdhOps pqGapDhIface
private abbrev SComp := Comp pqxdhOps pqSigAndDdhIface
private abbrev FOf := AuthKindFuels.ofBudget
private abbrev sCert := PqCanonSplitCosts.a1s2KindProgH_splitCert
private abbrev cT {Γ t} (c : AuComp Γ t) := canonAuTruncC CanonComp.tightWidths c
private noncomputable abbrev DX (w : ℕ) {Γ t} := Compile.DynSites.dynX (Γ := Γ) (t := t) auSigDdhRawAns (auSigDdhRawSiteD w)
private abbrev mapGdh {Δ t} (c : GComp Δ t) := mapComp tlAuthSigDdh (liftGdhComp c)
private abbrev bv := bundleV (ℓ := 0) (Pt := Empty)
private abbrev noF : ∀ {P : Prop}, false = true → P := fun h => nomatch h
private abbrev andIff := @Bool.and_eq_true_iff

/-! ## §1. `AuSigStShortT`, `AuTSigStepXOK`, & Reflective `init` Preservation -/

def AuSigStShortT (s : AuSt.denote) : Prop := CShpOK 0 AuSt sigStShp s

@[expose] def AuTSigStepXOK (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) (n : ℕ)
    (s : AuSt.denote) (t : AuthQuery S) : Prop :=
  let R := canonAuTSigR S b w hw0; let ρ : Env [R.σ, (authCodec S).Q] := .cons s (.cons ((authCodec S).qenc t) .nil)
  let xStep := exactX (auTSigAns w hw0) (pqAuthEMF w) (SigEC w hw0) R.handle ρ
  let sp := (sNums S b).sig
  xStep ≤ xLim b.q_total n ∧ 35 * costAtS R.handle ρ + xStep ≤
    if (authGame S).kind t = 0 then k0Lim sp.cOn (authKindCounts b 0) n else k1Lim sp.cOff (authKindCounts b 0) n

private theorem init_dx_certs (S : Setup) (b : QueryBudget) :
    PqCanonKiInitFin.noQB (PqCanonClampIn.clampPhase1 (a1s2KindInit S b)) = true ∧
    PqCanonKiInitFin.noQB (a1s2KindInit S b) = true ∧ compLoopCaps (a1s2KindInit S b) = [] ∧
    ((evalCompDXC [] (.cons ({ c := 32, kq := 0 } : CShp (PB 32)) .nil) (a1s2KindInit S b)).map fun r => CShp.le AuSt r.2.1.2.1 sigStShp) = some true :=
  ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl⟩

section
attribute [local irreducible] a1s2KindInit

theorem auSigStShortT_init_canon (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) (pk : Bytes) {v : Unit × AuSt.denote}
    (hv : v ∈ gsupp (J w hw0) (auTSigAns w hw0) (wireEval (canonAuTSigR S b w hw0).init (.cons pk .nil))) :
    AuSigStShortT v.2 := by
  obtain ⟨hQ1, hQ2, hCaps, hEv⟩ := init_dx_certs S b
  have hv0 : v ∈ gsupp IAu auSigDdhRawAns (wireEval (cT (PqCanonClampIn.clampPhase1 (a1s2KindInit S b))) (.cons pk .nil)) :=
    (congrArg (v ∈ ·) (gsupp_reSampC_sigDdh hw0 _ _)).mp hv
  dsimp only [cT, canonAuTruncC] at hv0; rw [PqCanonKiInitFin.mapQueryComp_eq_self_of_noQB _ _ hQ1] at hv0
  have hwEq : wireEval (PqCanonClampIn.clampPhase1 (a1s2KindInit S b)) (.cons pk .nil) = wireEval (cT (a1s2KindInit S b)) (.cons (pk.take 32) .nil) := by
    dsimp only [cT, canonAuTruncC]; rw [PqCanonKiInitFin.mapQueryComp_eq_self_of_noQB _ _ hQ2]
    simp only [PqCanonClampIn.clampPhase1, PqCanonClampIn.needsClamp, ite_true, wireEval, pure_bind,
      PqCanonClampIn.clampFixedE_eval, PqCanonClampIn.clampFixedVal, Expr.eval, Env.get]
    exact Compile.NatRangeCut.wireEval_rename (a1s2KindInit S b) PqCanonClampIn.renClamp1 (.cons (pk.take 32) .nil) _
      (fun | .zero => rfl | .succ v' => nomatch v')
  rw [hwEq] at hv0
  cases he : evalCompDXC [] (.cons ({ c := 32, kq := 0 } : CShp (PB 32)) .nil) (a1s2KindInit S b) with
  | none => simp [he] at hEv
  | some r =>
      simp only [he, Option.map_some, Option.some.injEq] at hEv
      have hS := (AutoPqAuthSigGdhDX.evalCompDXC_sound (w := 64) (by decide) (by decide) (FOf S b) 0 0 (a1s2KindInit S b)
        [] _ r he [] (by rw [hCaps]; trivial)).2
        (.cons (pk.take 32) .nil) ⟨by show (pk.take 32).length ≤ 32 + 0 * 0; have := List.length_take_le 32 pk; omega, trivial⟩
      exact AutoPqAuthSigGdhDX.CShp.le_ok AuSt r.2.1.2.1 sigStShp v.2 hEv (hS.2 v hv0).2.1
end

/-! ## §2. Boolean `queriesInB` & `canonAuthSplitNums.sig` Lower Bounds -/

@[expose] def queriesInB (p : IAu.Tag → Bool) : ∀ {Γ t}, AuComp Γ t → Bool
  | _, _, .ret _ | _, _, .sample _ _ => true | _, _, .query g _ => p g
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => queriesInB p c && queriesInB p k
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => queriesInB p b

theorem queries_zero_of_B {wt : IAu.Tag → ℕ} {Γ t} {c : AuComp Γ t}
    (h : queriesInB (fun g => wt g == 0) c = true) : c.queries wt _root_.SignalPqxdh.Security.samplerZeroQueryWeight = 0 := by
  induction c with
  | ret _ | sample _ _ => rfl | query _ _ => exact beq_iff_eq.mp h
  | bind _ _ ih1 ih2 => simp only [Comp.queries, ih1 (andIff.mp h).1, ih2 (andIff.mp h).2, Nat.add_zero]
  | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      simp only [Comp.queries, ih1 (andIff.mp h).1, ih2 (andIff.mp h).2, Nat.max_self]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
      simp only [Comp.queries, ih h, Nat.mul_zero]

private def dfltSim : fgSimTy.denote := (emptySimE (.litBool false) : PExpr [] fgSimTy).eval .nil
private def dfltLegSt : a1sStTy.denote :=
  (a1sMk (.pair (.pair (a1sDummyPa (.litBytes 32 []) (.litNat 0)) (emptySimE (.litBool false)))
    (.litNat 0)) (.litNat 0) (.litBytes 32 []) .noneE : PExpr [] a1sStTy).eval .nil
private def dfltA1sSt : AuSt.denote := (embedVal a1sStTy dfltLegSt, (emptyFgAuthShadowAuxE : AuExpr [] _).eval .nil)

private theorem dfltA1sSt_isFrozen_false {Γ} (stE : AuExpr Γ AuSt) (ρ : Env Γ) (hst : stE.eval ρ = dfltA1sSt) :
    (a1sIsFrozenE (.fst stE)).eval ρ = false := by
  rw [a1sIsFrozenE, AutoPqAuthDomShort.liftExpr1_eval, show (Expr.fst stE).eval ρ = embedVal a1sStTy dfltLegSt by simp only [Expr.eval, hst, dfltA1sSt]]
  exact (mapExpr_eval _ (.cons dfltLegSt .nil)).trans rfl

private theorem dfltA1sSt_haltGuard_false (K_on : ℕ) {Γ} (stE : AuExpr Γ AuSt) (ρ : Env Γ) (hst : stE.eval ρ = dfltA1sSt) :
    (a1gHaltGuard2E K_on (a1sCaseAPa2AtomicE (.fst stE)) (a1sSimAtomicE (.fst stE))).eval ρ = false := by
  have h1 : (Expr.fst stE).eval ρ = embedVal a1sStTy dfltLegSt := by simp only [Expr.eval, hst, dfltA1sSt]
  have hsim : (a1sSimAtomicE (.fst stE)).eval ρ = embedVal fgSimTy dfltSim := by change (stE.eval ρ).1.1.1.2 = _; rw [hst]; rfl
  let paV := (a1sCaseAPa2 (a1sTpk (.var .vz)) (a1sTp (.var .vz)) : PExpr [a1sStTy] a1gParams2Ty).eval (.cons dfltLegSt .nil)
  have hpa : (a1sCaseAPa2AtomicE (.fst stE)).eval ρ = embedVal a1gParams2Ty paV := by
    rw [a1sCaseAPa2AtomicE, AutoPqAuthDomShort.liftExpr1_eval, h1]; exact mapExpr_eval _ (.cons dfltLegSt .nil)
  rw [a1gHaltGuard2E, AutoPqAuthDomShort.liftExpr2_eval, hpa, hsim,
    show Env.cons (embedVal a1gParams2Ty paV) (Env.cons (embedVal fgSimTy dfltSim) .nil) = embedEnv (.cons paV (.cons dfltSim .nil)) from rfl, mapExpr_eval]
  simp only [paV, embedVal, eCaseSum, pa2Role, v, Ext.wk, Var.vz, eCaseOpt, eFind, stPrin, fsBase,
    Var.vs, Expr.litBool, Expr.eval, dfltSim, dfltLegSt, Expr.eval_litBytes, emptySimE, fsMk,
    emptyAuthStE, stMk, Env.get, eval_natEq, List.take_nil, List.find?_nil]

private theorem costAtS_a1sWrapNonSendArm_ge (F : AuthKindFuels) {Γ} (stE : AuExpr Γ AuSt)
    (core : AuComp Γ fgCoreOutTy) (ρ : Env Γ) (hst : stE.eval ρ = dfltA1sSt) :
    costAtS core ρ ≤ costAtS (a1sWrapNonSendArm F stE core) ρ := by
  dsimp only [a1sWrapNonSendArm, a1sDelegateCoreArm]
  change costAtS core ρ ≤ _ + (if (a1sIsFrozenE (.fst stE)).eval ρ = true then _ else _) + 1
  rw [dfltA1sSt_isFrozen_false stE ρ hst]; simp only [Bool.false_eq_true, ↓reduceIte]
  change costAtS core ρ ≤ _ + (_ + (if (a1gHaltGuard2E F.K_on _ _).eval ρ = true then _ else _) + 1) + 1
  rw [dfltA1sSt_haltGuard_false F.K_on stE ρ hst]; simp only [Bool.false_eq_true, ↓reduceIte]
  let k : AuComp (fgCoreOutTy :: .prod AuSt .unit :: Γ) (.prod AuR AuSt) :=
    .ret (.pair (.fst .v0) (.pair (a1sPutSimSigBE (.fst (.fst .v1)) (.fst (.snd .v0))) (.snd (.snd .v0))))
  have h1 := costAtS_bind_ret_ge (Expr.pair stE .unit) (.bind (compRename Var.succ core) k) ρ
  have h2 := costAtS_bind_ge_left (compRename Var.succ core) k (.cons ((Expr.pair stE .unit).eval ρ) ρ)
  rw [compRename_costAtS Var.succ core ρ _ fun _ => rfl] at h2; have := h2.trans h1; dsimp only [k] at this; omega

private theorem le_add1 {a b c : ℕ} (h : a ≤ b) : a ≤ c + b + 1 := by omega

section
attribute [local irreducible] a1sArm_initPrin a1sArm_corrupt a1sArm_genSPKH a1sArm_genOPK
  a1sArm_sendH a1sArm_recv a1sArm_roQuery a1sArm_roRootQueryH a1sArm_revealDh a1sArm_registerKey

private theorem cSplit_ge_arm (S : Setup) (b : QueryBudget) (t : AuthQuery S) :
    let F := FOf S b; let cOn := (sNums S b).sig.cOn; let cOff := (sNums S b).sig.cOff
    let ρ0 : Env [AuSt, AuQ] := .cons dfltA1sSt (.cons ((authCodec S).qenc t) .nil)
    match t with
    | .sendOPK u i bu m0 m1 => costAtS (a1sArm_sendH S F true) (.cons (u.val, (i.val, (bv bu, (m0, m1)))) ρ0) ≤ cOn
    | .sendNoOPK u i bu m0 m1 => costAtS (a1sArm_sendH S F false) (.cons (u.val, (i.val, (bv bu, (m0, m1)))) ρ0) ≤ cOn
    | .recvOPK k j o m => costAtS (a1sArm_recv S F true) (.cons (k.val, (j.val, (o.val, preKeyMsgV m))) ρ0) ≤ cOn
    | .recvNoOPK k j l m => costAtS (a1sArm_recv S F false) (.cons (k.val, (j.val, (l.val, preKeyMsgV m))) ρ0) ≤ cOn
    | .roQuery sec => costAtS (a1sArm_roQuery F) (.cons sec ρ0) ≤ cOff
    | _ => True := by
  intro F cOn cOff
  have hren3 {α Δ} (arm : AuComp [α, AuSt, AuQ] (.prod AuR AuSt)) (ξ : ∀ {u}, Var _ u → Var Δ u) (ρ' : Env Δ) :
      costAtS (compRename ξ arm) ρ' = costAtS arm (.cons (ρ'.get (ξ .zero)) (.cons (ρ'.get (ξ (.succ .zero))) (.cons (ρ'.get (ξ (.succ (.succ .zero)))) .nil))) :=
    compRename_costAtS ξ arm _ ρ' fun v => by rcases v with _ | (_ | (_ | v3)) <;> first | rfl | nomatch v3
  have hOn := (sCert S b).on_le dfltA1sSt t; have hOff := (sCert S b).off_le dfltA1sSt t
  cases t <;> first | exact trivial | (
    intro ρ0
    first | (have h := hOff rfl; refine Nat.le_trans ?_ h) | (have h := hOn rfl; refine Nat.le_trans ?_ h)
    change _ ≤ costAtS (a1s2KindHandleH S b) ρ0
    simp only [ρ0, a1s2KindHandleH, dispatchAuthQ, authCodec, authQenc, costAtS, Expr.v0, Expr.v1, Expr.eval, Env.get]
    repeat refine le_add1 ?_
    rw [hren3]; exact le_rfl)
end

private theorem pureEval?_liftCs1_eq {a out : Ty pqSig} {Γ} (c : SComp [a] out) (argE : AuExpr Γ (embedTy a)) (ρ : Env Γ) :
    (liftCs1 c argE).pureEval? ρ = (mapComp tlAuthSigDdh c).pureEval? (embedEnv (.cons (projVal a (argE.eval ρ)) .nil)) :=
  SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase.compRename_pureEval? wk1 _ _ (.cons (argE.eval ρ) ρ)
    fun | .zero => by simp [wk1, embedEnv, embedVal_projVal] | .succ v1 => nomatch v1

private theorem costAtS_liftGdh1_ge {a out : Ty pqSig} {Γ} (c : GComp [a] out) (argE : AuExpr Γ (embedTy a)) (ρ : Env Γ) :
    costAtS (mapGdh c) (embedEnv (.cons (projVal a (argE.eval ρ)) .nil)) ≤ costAtS (liftGdh1 c argE) ρ := by
  change costAtS (mapGdh c) _ ≤ argE.cost + 1 + costAtS (compRename wk1 (mapGdh c)) (.cons (argE.eval ρ) ρ) + 1
  have hc := compRename_costAtS wk1 (mapGdh c) (embedEnv (.cons (projVal a (argE.eval ρ)) .nil))
    (.cons (argE.eval ρ) ρ) fun | .zero => by simp [wk1, embedEnv, embedVal_projVal] | .succ v1 => nomatch v1
  omega

private theorem mapGdh_entryMatchesC_cost_ge {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (k : Var Γ₁ patchKeyTy) (e : Var Γ₂ fgPatchEntryTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    1300 ≤ (mapGdh (entryMatchesC k e (Δ := Δ))).cost := Nat.le_of_ble_eq_true (by kernel_rfl)

private theorem cBL {Γ α β} {c₁ : AuComp Γ α} {c₂ : AuComp (α :: Γ) β} : c₁.cost ≤ (Comp.bind c₁ c₂).cost := by dsimp only [Comp.cost]; omega
private theorem cBR {Γ α β} {c₁ : AuComp Γ α} {c₂ : AuComp (α :: Γ) β} : c₂.cost ≤ (Comp.bind c₁ c₂).cost := by dsimp only [Comp.cost]; omega
private theorem cIR {Γ β} {g : AuExpr Γ .bool} {c₁ c₂ : AuComp Γ β} : c₂.cost ≤ (Comp.ite g c₁ c₂).cost := by dsimp only [Comp.cost]; omega
private theorem cON {Γ α β} {e : AuExpr Γ (.opt α)} {n : AuComp Γ β} {s : AuComp (α :: Γ) β} : n.cost ≤ (Comp.caseOpt e n s).cost := by dsimp only [Comp.cost]; omega
private theorem cOS {Γ α β} {e : AuExpr Γ (.opt α)} {n : AuComp Γ β} {s : AuComp (α :: Γ) β} : s.cost ≤ (Comp.caseOpt e n s).cost := by dsimp only [Comp.cost]; omega
private theorem cSR {Γ α β γ} {e : AuExpr Γ (.sum α β)} {l : AuComp (α :: Γ) γ} {r : AuComp (β :: Γ) γ} : r.cost ≤ (Comp.caseSum e l r).cost := by dsimp only [Comp.cost]; omega

private theorem cOff_ge (S : Setup) (b : QueryBudget) : 4420 * bits (FOf S b).K_cap ≤ (sNums S b).sig.cOff := by
  let F := FOf S b; set sec0 : Bytes := _root_.SignalPqxdh.F_X25519 ++ List.replicate 160 0
  let ρArm : Env [PB 192, AuSt, AuQ] := .cons sec0 (.cons dfltA1sSt (.cons ((authCodec S).qenc (.roQuery sec0)) .nil))
  have hpure : (liftGdh1 roParsedPrePosC (.fst (.snd (.snd (.snd (Expr.v0 : AuExpr (_ :: [PB 192, AuSt, AuQ]) _)))))).pureEval?
      (.cons ((Expr.pair (a1sSimAtomicE (.fst .v1)) (.pair (a1sSigBAtomicE (.fst .v1))
        (.pair (.snd .v1) (.pair .v0 (aop (.pbytesToBytes 192) .v0))))).eval ρArm) ρArm) = none := by
    dsimp only [liftGdh1]; rw [pureEval?_liftCs1_eq]
    change (mapGdh roParsedPrePosC).pureEval? (embedEnv (.cons sec0 .nil)) = none
    dsimp only [mapGdh, roParsedPrePosC, liftGdhComp, Comp.iteC, mapComp, Comp.pureEval?]; rw [mapExpr_eval]
    have hlen : sec0.length = 192 := by rw [show sec0 = _ from rfl, List.length_append, List.length_replicate, AutoPqAuthDomShort.f_x25519_length]
    have htake : sec0.take 32 = _root_.SignalPqxdh.F_X25519 := List.take_left' AutoPqAuthDomShort.f_x25519_length
    set f32 : Bytes := _root_.SignalPqxdh.F_X25519; clear_value sec0 f32
    have hg : embedVal .bool ((Expr.boolAnd (.bytesBeq (.bytesTakeK 32 (v (Γ := [B 192]) .vz)) (.litBytes 32 f32))
        (.boolOr (natEq (.bytesLen (v (Γ := [B 192]) .vz)) (.litNat 160)) (natEq (.bytesLen (v (Γ := [B 192]) .vz)) (.litNat 192)))).eval
        (.cons (t := B 192) sec0 .nil)) = true := by
      change ((sec0.take 32 == f32) && (if decide (sec0.length = 160) then true else decide (sec0.length = 192))) = true
      rw [hlen, htake]; simp only [beq_self_eq_true, Bool.true_and]; decide
    rw [hg]; rfl
  refine le_trans ?_ ((costAtS_a1sWrapNonSendArm_ge F .v1 _ ρArm rfl).trans (cSplit_ge_arm S b (.roQuery sec0)))
  dsimp only [fgCoreArm_roQuery, costAtS, Comp.pureEval?]; rw [hpure]; dsimp only
  iterate 2 refine le_add1 ?_
  refine le_trans ?_ cOS
  refine (by omega : 4420 * bits F.K_cap ≤ 1108 * bits F.K_cap + 3312 * bits F.K_cap).trans
    (Nat.le_trans (Nat.add_le_add (AutoPqCanonMiscRen.avlSearchB192C_cost_ge F.K_cap _ _) ?_) (Nat.le_add_right _ 1))
  refine le_trans ?_ cBR; iterate 2 refine le_trans ?_ cON
  exact (AutoPqCanonMiscRen.avlInsertAtPathC_cost_ge F.K_cap _ _ _ _).trans (cBL.trans cBR)

private theorem patchWithShadowC_cost_ge (K_ro : ℕ) {Γ₁ Δ : List (Ty pqSig)} (k : Var Γ₁ patchKeyTy) [Ext Γ₁ Δ]
    (fgL : PExpr Δ (.list fgPatchEntryTy)) (fgSess : PExpr Δ (.list seqFgEntryTy)) (fgCtr : PExpr Δ .nat) :
    50 * K_ro ≤ (mapGdh (patchWithShadowC K_ro k fgL fgSess fgCtr)).cost := by
  dsimp only [mapGdh, patchWithShadowC, liftGdhComp, findMV, letV, bindV, Comp.letC, Comp.findBoundedM, mapComp]
  refine le_trans ?_ (cBL.trans cBR); dsimp only [Comp.cost]
  exact le_add1 ((Nat.mul_comm 50 K_ro).le.trans (Nat.mul_le_mul_left K_ro
    (((by decide : 50 ≤ 1300).trans (mapGdh_entryMatchesC_cost_ge _ _)).trans (Nat.le_succ _))))

private theorem koskSenderOkPowsC_pureEval?_none (S : Setup) (K : ℕ) {Γ₁ Γ₂ Δ} (st : Var Γ₁ authStateTy)
    (pows : Var Γ₂ _) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ik : PExpr Δ (.base (.bytes 32))) (ρ0 : Env (embedCtx Δ)) :
    (mapGdh (Comp.liftChal (C := gapDhDdhOracle) (koskSenderOkPowsC S K st pows ik))).pureEval? ρ0 = none := by
  dsimp only [mapGdh, koskSenderOkPowsC, findHonestC, findMV, letV, bindV,
    Comp.letC, Comp.findBoundedM, Comp.liftChal, liftBase, liftGdhComp, mapComp, Comp.pureEval?, Option.bind]

section
attribute [local irreducible] patchWithShadowC koskSenderOkPowsC

private theorem fgSend2ShadowCH_cost_ge (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    50 * F.K_ro ≤ (mapGdh (fgSend2ShadowCH S F opk)).cost := by
  dsimp only [fgSend2ShadowCH, mapGdh, liftGdhComp, mapComp, letV, bindV, caseOptV, Comp.letC, Comp.iteC, Comp.caseOptC]
  iterate 40 first | refine le_trans ?_ cBR | refine le_trans ?_ cIR | refine le_trans ?_ cOS
  exact (patchWithShadowC_cost_ge F.K_ro _ _ _ _).trans cBL

private theorem cOn_ge_send (S : Setup) (b : QueryBudget) (u : Fin S.N_id) (i : Fin S.N_send_opk ⊕ Fin S.N_send_no_opk) :
    50 * (FOf S b).K_ro ≤ (sNums S b).sig.cOn := by
  let F := FOf S b
  set b32 := List.replicate 32 (0 : UInt8); have h32 : b32.length = 32 := List.length_replicate
  set b64 := List.replicate 64 (0 : UInt8); have h64 : b64.length = 64 := List.length_replicate
  set b1568 := List.replicate 1568 (0 : UInt8); have h1568 : b1568.length = 1568 := List.length_replicate
  clear_value b32 b64 b1568; let buD : PreKeyBundleInput := ⟨b32, 0, b32, b64, none, 0, b1568, b64⟩
  have hlet {Δ a c} (e : PExpr Δ a) (k : Var (a :: Δ) a → SComp (a :: Δ) c) (ρ : Env Δ) :
      (mapComp tlAuthSigDdh (letV e k)).pureEval? (embedEnv ρ) = (mapComp tlAuthSigDdh (k .vz)).pureEval? (embedEnv (.cons (e.eval ρ) ρ)) := by
    dsimp only [letV, Comp.letC, mapComp, Comp.pureEval?, Option.bind]; rw [mapExpr_eval]
  have hiteT {Δ a c} (g : PExpr Δ .bool) (t1 e1 : Comp pqxdhOps pqPrimIface Δ a) (k : Var (a :: Δ) a → SComp (a :: Δ) c) (ρ : Env Δ) (hg : g.eval ρ = true) :
      (mapComp tlAuthSigDdh (bindV (liftBase (C := sigAndDdhOracle) (.iteC g t1 e1)) k)).pureEval? (embedEnv ρ) =
      (mapComp tlAuthSigDdh (bindV (liftBase (C := sigAndDdhOracle) t1) k)).pureEval? (embedEnv ρ) := by
    dsimp only [bindV, liftBase, Comp.iteC, mapComp, Comp.pureEval?]; rw [mapExpr_eval, hg]; rfl
  have charm (opk : Bool) (u0 i0 : ℕ) (q0 : AuQ.denote) :
      50 * F.K_ro ≤ costAtS (a1sArm_sendH S F opk) (.cons (u0, (i0, (bv buD, ([], [])))) (.cons dfltA1sSt (.cons q0 .nil))) := by
    let ρArm : Env [authSendQAtomicTy, AuSt, AuQ] := .cons (u0, (i0, (bv buD, ([], [])))) (.cons dfltA1sSt (.cons q0 .nil))
    change 50 * F.K_ro ≤ costAtS (a1sArm_sendH S F opk) ρArm; dsimp only [a1sArm_sendH]
    simp only [costAtS, dfltA1sSt_isFrozen_false .v1 ρArm rfl, Bool.false_eq_true, ↓reduceIte]
    have hpure : (liftCs1 (a1sSendCheckLegCH S F) (.pair (.fst .v1) .v0)).pureEval? ρArm = none := by
      rw [pureEval?_liftCs1_eq, show projVal (.prod a1sStTy sendQTy) ((Expr.pair (.fst .v1) .v0 : AuExpr _ _).eval ρArm) =
          (dfltLegSt, (u0, (i0, ((b32, (0, (b32, (b64, (none, (0, (b1568, b64))))))), ([], []))))) by
        change (projVal a1sStTy (embedVal a1sStTy dfltLegSt), _) = _; rw [projVal_embedVal]; rfl]
      dsimp only [a1sSendCheckLegCH]; iterate 6 rw [hlet]
      dsimp only [extractHC]
      rw [hiteT _ _ _ _ _ (by change (decide (b32.length = 32) && decide (b32.length = 32) && decide (b1568.length = 1568) && decide (b64.length = 64) && decide (b64.length = 64)) = true; rw [h32, h64, h1568]; decide)]
      rfl
    rw [hpure]; iterate 2 refine le_add1 ?_
    dsimp only [a1sDelegateCoreArm, fgCoreArm_sendH]
    refine le_trans ?_ (cBL.trans (cBR.trans (cIR.trans cSR)))
    rw [compRename_cost]; refine ((fgSend2ShadowCH_cost_ge S F opk).trans ?_).trans (cBL.trans cBR)
    change (mapGdh (fgSend2ShadowCH S F opk)).cost ≤ _ + 1 + (compRename wk1 (mapGdh (fgSend2ShadowCH S F opk))).cost + 1; rw [compRename_cost]; omega
  rcases i with i | i
  · exact (charm true u.val i.val _).trans (cSplit_ge_arm S b (.sendOPK u i buD [] []))
  · exact (charm false u.val i.val _).trans (cSplit_ge_arm S b (.sendNoOPK u i buD [] []))

private theorem cOn_ge_recv (S : Setup) (b : QueryBudget) (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk ⊕ Fin S.N_no_opk) :
    50 * (FOf S b).K_ro ≤ (sNums S b).sig.cOn := by
  let F := FOf S b; let z32 : Bytes := List.replicate 32 0
  let msgD (opk : Bool) (j o : ℕ) : PreKeyMsg := ⟨⟨z32, z32, UInt32.ofNat j, if opk then some (UInt32.ofNat o) else none, UInt32.ofNat j, []⟩, z32, [], []⟩
  have hlet {Δ a c} (e : PExpr Δ a) (k : Var (a :: Δ) a → GComp (a :: Δ) c) (ρ : Env Δ) :
      costAtS (mapGdh (k .vz)) (embedEnv (.cons (e.eval ρ) ρ)) ≤ costAtS (mapGdh (letV e k)) (embedEnv ρ) := by
    dsimp only [mapGdh, letV, Comp.letC, liftGdhComp, mapComp, costAtS, Comp.pureEval?]; rw [mapExpr_eval]; exact le_add1 le_rfl
  have hite {Δ c} (g : PExpr Δ .bool) (c1 c2 : GComp Δ c) (ρ : Env Δ) (hg : g.eval ρ = false) :
      costAtS (mapGdh c2) (embedEnv ρ) ≤ costAtS (mapGdh (.ite g c1 c2)) (embedEnv ρ) := by
    dsimp only [mapGdh, liftGdhComp, mapComp, costAtS]; rw [mapExpr_eval]
    change _ ≤ _ + (if g.eval ρ then _ else _) + 1; rw [hg]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
  have charm (opk : Bool) (k0 j0 o0 : ℕ) (q0 : AuQ.denote) :
      50 * F.K_ro ≤ costAtS (a1sArm_recv S F opk) (.cons (k0, (j0, (o0, preKeyMsgV (msgD opk j0 o0)))) (.cons dfltA1sSt (.cons q0 .nil))) := by
    let j32 := UInt32.ofNat j0; let o32 := UInt32.ofNat o0
    let ρArm : Env [authRecvQAtomicTy, AuSt, AuQ] := .cons (k0, (j0, (o0, preKeyMsgV (msgD opk j0 o0)))) (.cons dfltA1sSt (.cons q0 .nil))
    refine le_trans ?_ (costAtS_a1sWrapNonSendArm_ge F .v1 _ ρArm rfl); dsimp only [fgCoreArm_recv]
    refine le_trans ?_ ((costAtS_liftGdh1_ge (fgRecvShadowB S F opk) _ _).trans ((costAtS_bind_ge_left _ _ _).trans (costAtS_bind_ret_ge _ _ ρArm)))
    let ρCons := Env.cons ((Expr.pair (a1sSigBAtomicE (.fst .v1)) (.snd .v1)).eval ρArm) ρArm
    have harg : projVal (.prod fgSimTy (.prod sessAuxLegTy recvQTy))
        ((Expr.pair (exprRename Var.succ (a1sSimAtomicE (.fst .v1))) (.pair (auxSessSliceE (.snd .v0)) (exprRename Var.succ .v0))).eval ρCons) =
        (dfltSim, (([], (0, ([], 0))), (k0, (j0, (o0, ((z32, (z32, (j32, if opk then some o32 else none, j32, []))), (z32, ([], [])))))))) := by
      change (projVal fgSimTy ((exprRename Var.succ (a1sSimAtomicE (.fst .v1))).eval ρCons),
        (projVal sessAuxLegTy _, projVal recvQTy ((exprRename Var.succ (.v0 : AuExpr _ authRecvQAtomicTy)).eval ρCons))) = _
      rw [exprRename_eval _ Var.succ ρArm ρCons (fun _ => rfl), exprRename_eval _ Var.succ ρArm ρCons (fun _ => rfl),
        show projVal fgSimTy ((a1sSimAtomicE (.fst .v1)).eval ρArm) = dfltSim from
          congrArg (fun s : a1sStTy.denote => s.1.1.2) (projVal_embedVal (t := a1sStTy) dfltLegSt)]
      cases opk <;> rfl
    rw [harg]; dsimp only [fgRecvShadowB, fgRecvShadowC, Comp.iteC]
    iterate 3 refine le_trans ?_ (hlet _ _ _)
    refine le_trans ?_ (hite _ _ _ _ (by cases opk <;> rfl))
    iterate 6 refine le_trans ?_ (hlet _ _ _)
    refine le_trans ?_ (hite _ _ _ _ (by
      cases opk <;> [change (!((j32 == j32) && (j32 == j32) && true && true && true && true)) = false;
        change (!((j32 == j32) && (j32 == j32) && (o32 == o32) && true && true && true)) = false] <;>
        simp only [beq_self_eq_true, Bool.and_true, Bool.not_true]))
    refine le_trans ?_ (hite _ _ _ _ (by cases opk <;> (change (List.take F.K_on []).any _ = false; rw [List.take_nil]; rfl)))
    dsimp only [mapGdh, bindV, liftGdhComp, mapComp, costAtS]; rw [koskSenderOkPowsC_pureEval?_none]; dsimp only
    refine le_trans ?_ (le_add1 cIR)
    dsimp only [letV, bindV, caseOptV, Comp.letC, Comp.iteC, Comp.caseOptC, mapComp]
    iterate 17 first | refine le_trans ?_ cBR | refine le_trans ?_ cIR | refine le_trans ?_ cOS
    exact (patchWithShadowC_cost_ge F.K_ro _ _ _ _).trans cBL
  rcases o with o | l
  · exact (charm true k.val j.val o.val _).trans (cSplit_ge_arm S b (.recvOPK k j o (msgD true j.val o.val)))
  · exact (charm false k.val j.val l.val _).trans (cSplit_ge_arm S b (.recvNoOPK k j l (msgD false j.val l.val)))
end

/-! ## §3. Joint `handle` `AuTSigStepXOK` + `AuSigStShortT` Closer Across All 12 Arms -/

private def capVal (F : AuthKindFuels) (M : ℕ) : LoopCapTag → ℕ
  | .const k => k | .kOn => F.K_on | .kDh => M | .kDh4 => 4 * M | .kRo => F.K_ro | .hCap => avlHeightCap F.K_cap

private theorem capsOK_eq (F : AuthKindFuels) (M : ℕ) {ks : List ℕ} {ts : List LoopCapTag}
    (h : ks = ts.map (capVal F M)) : AuthMkSimDynXSound.CapsOK F M ks ts := by
  subst h; induction ts with | nil => trivial | cons tg ts ih => exact ⟨by cases tg <;> exact le_rfl, ih⟩

private def sigFpComB (fp : FuelPoly) : Bool :=
  decide (fp.c ≤ 5000000000 ∧ fp.kOn + fp.kDh + fp.kRo ≤ 4000000000) &&
  decide (fp.kOn2 = 0 ∧ fp.kDh2 = 0 ∧ fp.kH = 0 ∧ fp.kL = 0 ∧ fp.kHL = 0 ∧ fp.kOnL = 0 ∧ fp.kDhL = 0)
private def shpB (p : FuelPoly → Bool) (r : FuelPoly × CShp (.prod AuR AuSt) × List LoopCapTag) : Bool :=
  CShp.le AuSt r.2.1.2.1 sigStShp && p r.1
private def fpNoRoB (fp : FuelPoly) : Bool := decide (fp.kRo = 0) && sigFpComB fp
private def fpRoB (fp : FuelPoly) : Bool := decide (fp.kRo ≤ 441000) && sigFpComB fp
private def fpK1B (fp : FuelPoly) : Bool :=
  decide (fp.c ≤ 60000000 ∧ fp.kOn ≤ 300000 ∧ fp.kH ≤ 15000000) &&
  decide (fp.kOn2 = 0 ∧ fp.kDh = 0 ∧ fp.kDh2 = 0 ∧ fp.kRo = 0 ∧ fp.kL = 0 ∧ fp.kHL = 0 ∧ fp.kOnL = 0 ∧ fp.kDhL = 0)

private theorem sig_fp_k0_le (F : AuthKindFuels) (mDh q m0 cOn n costR xStep : ℕ) (fp : FuelPoly)
    (hKonQ : F.K_on ≤ q) (hKonM : F.K_on ≤ m0) (hDh : mDh ≤ F.K_on) (hKroQ : F.K_ro ≤ q)
    (hCost : costR ≤ 2030 * cOn) (hX : xStep ≤ fp.eval F mDh 0)
    (hRoC : fp.kRo = 0 ∨ (fp.kRo ≤ 441000 ∧ 50 * F.K_ro ≤ cOn)) (hCom : sigFpComB fp = true) :
    xStep ≤ xLim q n ∧ costR + xStep ≤ k0Lim cOn m0 n := by
  simp only [sigFpComB, Bool.and_eq_true, decide_eq_true_eq] at hCom
  obtain ⟨⟨hc, hs⟩, h1, h2, h3, h4, h5, h6, h7⟩ := hCom
  dsimp only [FuelPoly.eval] at hX; simp only [h1, h2, h3, h4, h5, h6, h7, Nat.zero_mul, Nat.add_zero, Nat.mul_zero] at hX
  have hLin (B) (hB : F.K_on ≤ B) : fp.kOn * F.K_on + fp.kDh * mDh + fp.kRo * B ≤ 4000000000 * B := by
    have := Nat.mul_le_mul_left fp.kOn hB; have := Nat.mul_le_mul_left fp.kDh (hDh.trans hB)
    have h4 := Nat.mul_le_mul_right B hs; rw [Nat.add_mul, Nat.add_mul] at h4; omega
  have := hLin q hKonQ; have := hLin m0 hKonM; have := Nat.mul_le_mul_left fp.kRo hKroQ
  have : fp.kRo * F.K_ro ≤ 8820 * cOn := by
    rcases hRoC with h0 | ⟨hr, _⟩
    · simp [h0]
    · have := Nat.mul_le_mul_right F.K_ro hr; omega
  dsimp only [xLim, k0Lim]; exact ⟨by omega, by omega⟩

private theorem sig_fp_k1_le (F : AuthKindFuels) (mDh q m0 cOff n costR xStep : ℕ) (fp : FuelPoly)
    (hKonQ : F.K_on ≤ q) (hKonM : F.K_on ≤ m0) (hbCap : bits F.K_cap ≤ 195) (hcOff : 4420 * bits F.K_cap ≤ cOff)
    (hCost : costR ≤ 2030 * cOff) (hX : xStep ≤ fp.eval F mDh 0) (hF : fpK1B fp = true) :
    xStep ≤ xLim q n ∧ costR + xStep ≤ k1Lim cOff m0 n := by
  simp only [fpK1B, Bool.and_eq_true, decide_eq_true_eq] at hF
  obtain ⟨⟨hc, hon, hh⟩, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hF
  dsimp only [FuelPoly.eval] at hX; simp only [h1, h2, h3, h4, h5, h6, h7, h8, Nat.zero_mul, Nat.add_zero, Nat.mul_zero] at hX
  have : avlHeightCap F.K_cap = 2 * bits F.K_cap := rfl; rw [this] at hX
  have := Nat.mul_le_mul_right F.K_on hon; have := Nat.mul_le_mul_right (2 * bits F.K_cap) hh
  have := Nat.mul_le_mul_left 300000 hKonQ; have := Nat.mul_le_mul_left 300000 hKonM
  dsimp only [xLim, k1Lim]; exact ⟨by omega, by omega⟩

private theorem bits_kcap_le_195 {S : Setup} {b : QueryBudget} (hq : b.q_total ≤ 2 ^ 192) : bits (FOf S b).K_cap ≤ 195 := by
  let F := FOf S b
  have hCapLe : F.K_cap ≤ 3 * b.q_total + 1 := by
    have := Nat.min_le_right b.q_on b.q_total; have := Nat.min_le_right (b.q_ro + b.q_roRoot) b.q_total
    dsimp only [F, FOf, AuthKindFuels.ofBudget]; omega
  rcases Nat.eq_zero_or_pos F.K_cap with h0 | hp
  · dsimp only [F] at h0; rw [h0]; decide
  · have hlog := Nat.log_lt_of_lt_pow hp.ne' (by omega : F.K_cap < 2 ^ 194); dsimp only [F] at hlog; unfold bits; omega

private theorem auSig_handle_costAtS_le58 (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) (s : AuSt.denote) (t : AuthQuery S) :
    35 * costAtS (canonAuTSigR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
      2030 * costAtS (a1s2KindProgH S b).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) := by
  have h58 := AuthGdhTrunc58.canonAuTruncC_costAtS_le58 (a1s2KindHandleH S b)
    (AuthGdhTrunc58.queriesIn_and (CanonCompInst.a1s2H_tight S b).handle (by qin_tight))
    (.cons s (.cons ((authCodec S).qenc t) .nil))
  rw [show costAtS (canonAuTSigR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) =
    costAtS (cT (a1s2KindHandleH S b)) (.cons s (.cons ((authCodec S).qenc t) .nil)) from PqCanonFuels.costAtS_reSampC (I := IAu) _ _ _]
  exact (Nat.mul_le_mul_left 35 h58).trans (Nat.le_of_eq (Nat.mul_assoc 35 58 _).symm)

private theorem sShp_loB (S : Setup) (F : AuthKindFuels) :
    (shpB fpNoRoB (sInitPrin.r F) && shpB fpNoRoB (sCorrupt.r F) && shpB fpNoRoB (sGenSPK.r F) &&
     shpB fpNoRoB (sGenOPK.r F) && shpB fpRoB (sSendT.r S F) && shpB fpRoB (sSendF.r S F)) = true := by kernel_rfl

private theorem sShp_hiB (S : Setup) (F : AuthKindFuels) :
    (shpB fpRoB (sRecvT.r S F) && shpB fpRoB (sRecvF.r S F) && shpB fpK1B (sRoQ.r F) &&
     shpB fpK1B (sRoRoot.r F) && shpB fpNoRoB (sReveal.r F) && shpB fpNoRoB (sReg.r F)) = true := by kernel_rfl

attribute [local irreducible] a1sArm_initPrin a1sArm_corrupt a1sArm_genSPKH a1sArm_genOPK
  a1sArm_sendH a1sArm_recv a1sArm_roQuery a1sArm_roRootQueryH a1sArm_revealDh a1sArm_registerKey

theorem auSig_handle_dx (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hw0 : 0 < w) (hn : n ≤ 2 ^ 20) (hq : b.q_total ≤ 2 ^ 192)
    (s : AuSt.denote) (hSt : AuSigStShortT s) (t : AuthQuery S) (hWire : ((authGame S).encQ t).length ≤ n) :
    AuTSigStepXOK S b w hw0 n s t ∧
    ∀ v ∈ gsupp (J w hw0) (auTSigAns w hw0)
      (wireEval (canonAuTSigR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil))), AuSigStShortT v.2 := by
  let F := FOf S b; let sp := (sNums S b).sig; let m0 := authKindCounts b 0
  let R := canonAuTSigR S b w hw0; let ρ0 : Env [AuSt, AuQ] := .cons s (.cons ((authCodec S).qenc t) .nil)
  let xS := exactX (auTSigAns w hw0) (pqAuthEMF w) (SigEC w hw0) R.handle ρ0
  have hOps := (Compile.CompCompileOpsOn.redOps_of_redOpsB (O := pqAtomicOps) pqAuthMFOpB R
    (by change Compile.CompCompileOpsOn.redOpsB pqAuthMFOpB R = true; dsimp only [R, canonAuTSigR]
        rw [KernelSimCompile.redOpsB_reSampR, CanonAuFuelsT.redOpsB_canonAuTruncR_pqAuthMFOpB, PqCanonClampIn.redOpsB_pqAuthMFOpB_clampIn1]
        exact PqCanonMFOps.a1s2H_pqAuthMFOpB S b)).2.1
  have hExLe : xS ≤ DX w (cT (a1s2KindHandleH S b)) ρ0 :=
    (AutoPqAuthSigGdhDX.auSigDdh_exactX_le_dynX hw0 _ hOps _).trans (AutoPqAuthSigGdhDX.dynX_reSampC_eq_sigDdh hw0 _ _).le
  have hGs (v) (hv : v ∈ gsupp (J w hw0) (auTSigAns w hw0) (wireEval R.handle ρ0)) : v ∈ gsupp IAu auSigDdhRawAns (wireEval (cT (a1s2KindHandleH S b)) ρ0) :=
    (congrArg (v ∈ ·) (gsupp_reSampC_sigDdh hw0 (cT (a1s2KindHandleH S b)) _)).mp hv
  have hDisp := AutoPqAuthWalk.dynX_and_wireEval_dispatch (S := S) (w := w) (a1sArm_initPrin F) (a1sArm_corrupt F)
    (a1sArm_genSPKH F) (a1sArm_genOPK F) (a1sArm_sendH S F true) (a1sArm_sendH S F false)
    (a1sArm_recv S F true) (a1sArm_recv S F false) (a1sArm_roQuery F) (a1sArm_roRootQueryH F)
    (a1sArm_revealDh F) (a1sArm_registerKey F) s
  rw [show (dispatchAuthQ .v1 _ _ _ _ _ _ _ _ _ _ _ _ : AuComp [AuSt, AuQ] (.prod AuR AuSt)) = a1s2KindHandleH S b from rfl] at hDisp
  dsimp only [cT] at hExLe hGs; generalize canonAuTruncC CanonComp.tightWidths (a1s2KindHandleH S b) = D at hExLe hGs hDisp
  have hC58 := auSig_handle_costAtS_le58 S b hw0 s t
  have hCert0 : authQueryKind t = 0 → 35 * costAtS R.handle ρ0 ≤ 2030 * sp.cOn := fun h0 => hC58.trans (Nat.mul_le_mul_left 2030 ((sCert S b).on_le s t h0))
  have hCert1 : authQueryKind t = 1 → 35 * costAtS R.handle ρ0 ≤ 2030 * sp.cOff := fun h1 => hC58.trans (Nat.mul_le_mul_left 2030 ((sCert S b).off_le s t h1))
  unfold AuTSigStepXOK; dsimp only
  change (xS ≤ _ ∧ 35 * costAtS R.handle ρ0 + xS ≤ _) ∧ ∀ v ∈ gsupp (J w hw0) (auTSigAns w hw0) (wireEval R.handle ρ0), AuSigStShortT v.2
  generalize hCr : 35 * costAtS R.handle ρ0 = costR at hCert0 hCert1 ⊢
  let G : Prop := (DX w D ρ0 ≤ xLim b.q_total n ∧
    costR + DX w D ρ0 ≤ if (authGame S).kind t = 0 then k0Lim sp.cOn m0 n else k1Lim sp.cOff m0 n) ∧
    ∀ v ∈ gsupp IAu auSigDdhRawAns (wireEval D ρ0), AuSigStShortT v.2
  suffices hD : G from ⟨⟨hExLe.trans hD.1.1, (Nat.add_le_add_left hExLe costR).trans hD.1.2⟩, fun v hv => hD.2 v (hGs v hv)⟩
  clear hExLe hGs hOps hC58 hCr; dsimp only at hDisp
  rcases hDisp with ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12⟩
  rcases AuthGdhQencLev.authQuery_wire_bytes_le (S := S) (n := n) with ⟨w1, w2, w3, w4, w5, w6, w7⟩
  have hS1 := sShp_loB S F; have hS2 := sShp_hiB S F; simp only [Bool.and_eq_true] at hS1 hS2
  obtain ⟨⟨⟨⟨⟨sh1, sh2⟩, sh3⟩, sh4⟩, sh5⟩, sh6⟩ := hS1; obtain ⟨⟨⟨⟨⟨sh7, sh8⟩, sh9⟩, sh10⟩, sh11⟩, sh12⟩ := hS2
  have hQ := cShpOK_cW_qenc hn t hWire
  have hKonQ := AuthKindFuels.K_on_le_q_total S b; have hKonM0 : F.K_on ≤ m0 := (AuthKindFuels.K_on_eq_M_on S b).le
  have hKroQ := AuthKindFuels.K_ro_le_q_total S b
  have hDhKon : F.M_dh ≤ F.K_on := by rw [AuthKindFuels.K_on_eq_M_on]; exact Nat.min_le_left _ _
  have hl1 {L : ℕ} (_ : 9 * L ≤ n) : L ≤ 116508 := by omega
  have hl2 {L1 L2 : ℕ} (_ : 9 * (L1 + L2) ≤ n) : L1 ≤ 116508 ∧ L2 ≤ 116508 := by omega
  have hK {β} (k1 ro : Bool) {x : β.denote} {arm : AuComp [β, AuSt, AuQ] (.prod AuR AuSt)} {cs r}
      (hk : authQueryKind t = if k1 then 1 else 0) (hRo : ro = true → 50 * F.K_ro ≤ sp.cOn)
      (hP : DX w D ρ0 = DX w (cT arm) (.cons x ρ0) ∧ wireEval D ρ0 = wireEval (cT arm) (.cons x ρ0))
      (hEv : evalCompDXC cs (.cons (cW β) (.cons sigStShp (.cons (cW AuQ) .nil))) arm = some r)
      (hCp : AuthMkSimDynXSound.CapsOK F F.M_dh (compLoopCaps arm) cs)
      (hS : shpB (if k1 then fpK1B else if ro then fpRoB else fpNoRoB) r = true) (hx : CShpOK 0 β (cW β) x) : G := by
    have hArm := auSigDdh_arm_of_cert hw64 hw192 F F.M_dh sigStShp _ hEv hCp (andIff.mp hS).1 hx hSt hQ
    have hgk : (authGame S).kind t = if k1 then 1 else 0 := by cases k1 <;> exact congrArg Fin.val hk
    dsimp only [G]; cases k1 <;> simp only [hgk, ↓reduceIte, Bool.false_eq_true, Nat.one_ne_zero] at hk hS ⊢
    · have hRoC : (r.1.kRo = 0 ∨ (r.1.kRo ≤ 441000 ∧ 50 * F.K_ro ≤ sp.cOn)) ∧ sigFpComB r.1 = true := by
        cases ro <;> simp only [shpB, fpNoRoB, fpRoB, ↓reduceIte, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hS
        · exact ⟨Or.inl hS.2.1, hS.2.2⟩
        · exact ⟨Or.inr ⟨hS.2.1, hRo rfl⟩, hS.2.2⟩
      exact ⟨sig_fp_k0_le F F.M_dh b.q_total m0 sp.cOn n _ _ _ hKonQ hKonM0 hDhKon hKroQ (hCert0 hk)
        (hP.1.le.trans hArm.1) hRoC.1 hRoC.2, fun v hv => hArm.2 v (hP.2 ▸ hv)⟩
    · exact ⟨sig_fp_k1_le F F.M_dh b.q_total m0 sp.cOff n _ _ _ hKonQ hKonM0 (bits_kcap_le_195 (S := S) hq)
        (cOff_ge S b) (hCert1 hk) (hP.1.le.trans hArm.1) (andIff.mp hS).2, fun v hv => hArm.2 v (hP.2 ▸ hv)⟩
  have hcd {ks : List ℕ} {ts : List LoopCapTag} (h : ks = ts.map (capVal F (min F.K_on S.N_dh))) :=
    capsOK_eq F F.M_dh (h.trans (by rw [AuthKindFuels.min_K_on_N_dh S b]))
  have h0c {β x arm cs r} hk hP hEv hC := @hK β false false x arm cs r hk noF hP hEv (capsOK_eq F F.M_dh hC)
  have h1c {β x arm cs r} hk hP hEv hC := @hK β true false x arm cs r hk noF hP hEv (capsOK_eq F F.M_dh hC)
  have hRd {β x arm cs r} hk hRo hP hEv hC := @hK β false true x arm cs r hk hRo hP hEv (hcd hC)
  cases t with
  | initPrin u => exact h0c rfl (d1 u) (sInitPrin.cert F) (cSInitPrin.cert F) sh1 (x := u.val) trivial
  | corruptIK u => exact h0c rfl (d2 u) (sCorrupt.cert F) (cSCorrupt.cert F) sh2 (x := u.val) trivial
  | genSPK u j => exact h0c rfl (d3 u j) (sGenSPK.cert F) (cSGenSPK.cert F) sh3 (x := (u.val, j.val)) ⟨trivial, trivial, noF⟩
  | genOPK u j o => exact h0c rfl (d4 u j o) (sGenOPK.cert F) (cSGenOPK.cert F) sh4 (x := (u.val, (j.val, o.val))) ⟨trivial, ⟨trivial, trivial, noF⟩, noF⟩
  | sendOPK u i _ _ _ => exact hRd rfl (fun _ => cOn_ge_send S b u (.inl i)) (d5 _ _ _ _ _) (sSendT.cert S F) (cSSendT.cert S F) sh5 (cShpOK_cW_send hn _ _ _ _ _ (w1 _ _ _ _ _ hWire))
  | sendNoOPK u i _ _ _ => exact hRd rfl (fun _ => cOn_ge_send S b u (.inr i)) (d6 _ _ _ _ _) (sSendF.cert S F) (cSSendF.cert S F) sh6 (cShpOK_cW_send hn _ _ _ _ _ (w2 _ _ _ _ _ hWire))
  | recvOPK k j o _ => exact hRd rfl (fun _ => cOn_ge_recv S b k j (.inl o)) (d7 _ _ _ _) (sRecvT.cert S F) (cSRecvT.cert S F) sh7 (cShpOK_cW_recv hn _ _ _ _ (w3 _ _ _ _ hWire))
  | recvNoOPK k j l _ => exact hRd rfl (fun _ => cOn_ge_recv S b k j (.inr l)) (d8 _ _ _ _) (sRecvF.cert S F) (cSRecvF.cert S F) sh8 (cShpOK_cW_recv hn _ _ _ _ (w4 _ _ _ _ hWire))
  | roQuery sec => exact h1c rfl (d9 _) (sRoQ.cert F) (cSRoQ.cert F) sh9 (x := sec) (cShpOK_cW_bytes (hl1 (w5 _ hWire)))
  | roRootQuery rk dh => have ⟨h1, h2⟩ := hl2 (w6 _ _ hWire); exact h1c rfl (d10 _ _) (sRoRoot.cert F) (cSRoRoot.cert F) sh10 (x := (rk, dh)) ⟨cShpOK_cW_bytes h1, cShpOK_cW_bytes h2, noF⟩
  | revealDhSecrets => exact h0c rfl d11 (sReveal.cert F) (cSReveal.cert F) sh11 (x := ()) trivial
  | registerKey sk => exact h0c rfl (d12 _) (sReg.cert F) (cSReg.cert F) sh12 (x := sk) (cShpOK_cW_bytes (hl1 (w7 _ hWire)))

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigV2DX
