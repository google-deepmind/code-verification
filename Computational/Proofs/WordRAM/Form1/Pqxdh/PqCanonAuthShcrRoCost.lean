/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrDynX2 -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrStrongDefs -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.PqPhaseLaySer -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.SignalPqxdh.AtomicLift
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.CompileSim2
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.PqMFSampR
import Computational.Proofs.WordRAM.Compile.PqSampR
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.TwoStage
import Computational.Proofs.WordRAM.Form1.GenOKCAt
import Computational.Proofs.WordRAM.Form1.KindFuel
import Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscRen
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHoles2
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrChPre
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrDs
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrNonStep
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrXB
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSplitCosts
import Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach
import Computational.Proofs.WordRAM.Native.PqAnsBridge
import Computational.Proofs.WordRAM.Native.PqPhaseCodec
import Computational.Proofs.WordRAM.Native.PqQuerySer

/-!
# Tight Kind-0 & Kind-1 `costAtS`, `exactX`, `tS`, `auShcrDelta`, & `stepFuel` Closers (`PqCanonAuthShcrRoCost`)

Untrusted proof module (`Computational/Proofs/`, `std3` axioms only).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrRoCost

open OracleSpec
open _root_.MainSecurity (BitCodec GameWireCodec runnerIOK stepFuel)
open _root_.ReductionDsl (AtomicPureOp Comp Env Expr Iface PB PTag Ty Var bits pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery Bytes PreKeyBundleInput PreKeyMsg QueryBudget Setup SetupFits32)
open _root_.SignalPqxdh.Costed (AuthPTag FirstMsgPTag authCodec pqAuthPrimIface)
open _root_.SignalPqxdh.Security (authKindCounts authQueryKind)
open _root_.SignalPqxdh.Security.RAM (authGame shcrWire)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiAuthPrim aop authRdec_embedVal compRename
  embedCtx embedTy embedVal embedVal_projVal exprRename_eval liftRen mapComp mapExpr mapExpr_eval
  mapOpExpr projVal tlAuthPrim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap
  avlSearchB192C)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  aDrKeyAtomicE aRootKdfAtomicE authQueryAtomicTy authRecvQAtomicTy authRespAtomicTy
  authSendQAtomicTy baseRoCacheE baseRootRoCacheE corruptKB dispatchAuthQ genOpkKB
  initPrin1KeyKB liftExpr1 listHeadOptE listHeadOptE_eval registerKB roAvlTy roBaseShadowArmC
  roBothAvlTy roListAtomicTy roRootAvlTy roRootBaseShadowArmC roRootListAtomicTy roRootShadowStepC
  roShadowStepC syncRoBothC syncRoHeadB192C syncRoHeadPair32C)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (dropShadow0
  liftAuthPrim1 shcrAcceptKB shcrAuth1KeyKindProgH shcrBaseArmC shcrKindHandlePostC
  shcrKindHandlePreC shcrSendKC syncShcrShadowRespC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase
  (compRename_pureEval?)
open Computational.Proofs.WordRAM.Compile.CompileRed (compilePhase phaseFuel)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (compileRed2B)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF pqAuthMFOpB)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampI)
open Computational.Proofs.WordRAM.Compile.TwoStage (mkTwoStage)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS costAtS_le_cost)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscRen (avlInsertAtPathC_cost_ge
  avlSearchB192C_costAtS_ge canonAuthPrimC_compRename compRename_costAtS costAtS_bind_ge_left
  costAtS_bind_ret_ge costAtS_caseSum_inl costAtS_caseSum_inr pureEval?_canonAuthPTagQuery zeroVal)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (CanonWidths canonAuthPTagQuery
  canonAuthPrimC mapQueryComp tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuShcrR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn pqBaseSampFn_deq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHoles2 (arm2T)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrChPre (AuthRespBytesLe
  authResponse_encode_length_le canonAuShcr_noDhSecrets_handlePost canonAuShcr_noDhSecrets_handlePre)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrDynX (InGsuppL ShcrStKeyBounds ansG
  avlSearch192Cost avlSearchPair32Cost buildSecretsCost dynX_caseOpt_le dynX_syncShcrShadowRespC_le
  dynX_trL_bind_zero_tail dynX_trL_caseOpt_zero dynX_trL_ite_le dynX_trL_ite_zero dynX_trL_letV_zero
  dynX_trL_letV_zero' eval_mapExpr_fst eval_mapExpr_v_step eval_mapExpr_v_vz ewL_eq_zero_of_noOp
  ewL_sendGuardE_eq_zero exactX_le_bitsDynX_ec firstMsgADCost firstMsgADLen hkdfOrRoCost
  inGsuppL_caseOpt inGsuppL_ite inGsuppL_letV inGsuppL_letV' inGsuppL_ret_none kyberCheckCost
  lIface lOps lSig pbVarintCost pbytesCatCost pbytesConsCost pbytesEqCost pbytesLenCost
  pbytesLitCost pqAuthBitsSiteD pu32EqCost pu32OfNatCost qBits1 qBits2 qBits3 qBitsAead qBitsOpt2
  roArmCost roRootArmCost rootRoCost sampBytes32Cost sampDrKey96Cost sampRandom64Cost shcrValTy
  syncRoBothCost trL trShcr)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrDynX2 (AuthQParamShort ShcrBitsEC
  authQParamShort_of_encQ dynX_corruptB_eq_zero dynX_dispatchAuthQ_le dynX_genOpkB_le
  dynX_initPrin1KeyFuelB_le dynX_liftAuthPrim1_le dynX_registerB_le dynX_shcrBaseArmC_le
  dynX_shcrKindHandlePostC_online_le dynX_shcrKindHandlePreC_online_le dynX_trShcr_bind_inGsuppShcr
  dynX_trShcr_bind_le dynX_trShcr_ret_zero dynX_trShcr_wrapRet_le genSpkCost gsupp_liftAuthPrim1
  gsupp_shcrSendKC initPrin1KeyCost recvCost recvGuardCost recvTailCost registerCost shcrAcceptCost
  shcrAuPTagCapG shcrGenSpkCost shcrGenSpkPostArm_dynX_le shcrGenSpkTargetCost shcrOffArmCost
  shcrPostOnlineCost shcrPreOnlineCost shcrRecvPostArm_dynX_le shcrSendHCost shcrSt_widen)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrFitsBase (wireEval_dispatchAuthQ_ro
  wireEval_dispatchAuthQ_roRoot)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrQBounds (auShcrAns auShcrArm2T)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrStrongDefs (auShcrDelta auShcrReach₁
  auShcrReach₂ auShcr_hw0)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (ArmSplitNums canonAuthNatFuels
  costAtS_reSampC mapQueryComp_pureEval? pqCanonKindList)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (canonAuthHeadlineFuels
  canonAuthSplitNums)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (AuthNatFuels authAnsCap
  canonAuShcrNatRC2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSplitCosts (shcrAuth1KeyKindProgH_splitCert)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (pqCanonDelta)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthPrimCapG pqECNatAuthPrimG
  pqECNatReSampG_queryX_bits_le pqECNatReSampG_sampX)
open Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach (DrKeyBytes32 Pair32Bytes32
  RoBothAvlInv gsupp_reSampC_eq_of_deq roRootShadowStepC_preserves roShadowStepC_preserves)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (authRSer_pre_tS_le authRSer_tS_le
  natHandlePC natPrePC natRC2)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsAuth authRSer)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.DynSites (dynX)
open Computational.Proofs.WordRAM.Compile.PqMFSampR (redOps2_of_redOps2B)
open Computational.Proofs.WordRAM.Compile.PqSampR (pqSampR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (AuthPTagMax
  mapQueryComp_cost_le_add_queries shcrAH_max32768)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrDynXMid (checkSigsCost checkSigsHCost
  findHonestCost findHonestHCost isAdvRegCost isGameOpkCost isGameOpkHCost isGameSpkCost
  isGameSpkHCost koskBundleOkCost koskBundleOkHCost koskSenderOkCost preCheckCost preCheckHCost
  resolveSigPkCost resolveSigPkHCost shcrFinishSendCost tryPauseCost)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrNonStep (shcr_hw0)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrXB (canonAuShcrR2_pqAuthMFOpB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiPrJ)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge)
open Computational.Proofs.WordRAM.Native.PqQuerySer (pqAuthPrimQuerySer)

private abbrev shcrStBothTy : Ty pqAtomicSig :=
  .prod (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.shcrStTy) roBothAvlTy

/-! ## 1. Query Predicates, `mapQueryComp` Identities, & `dispatchAuthQ` `costAtS` -/

private def compQPred {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} (p : I.Tag → Bool) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}, Comp pqAtomicOps I Γ t → Bool
  | _, _, .ret _ | _, _, .sample _ _ => true
  | _, _, .query g _ => p g
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      compQPred p c && compQPred p k
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b
  | _, _, .mapM _ _ b | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => compQPred p b

private theorem compQPred_mono {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {p q : I.Tag → Bool} (hpq : ∀ g, p g = true → q g = true) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t),
      compQPred p c = true → compQPred q c = true := by
  intro Γ t c; induction c <;> simp_all [compQPred]

private theorem compQPred_compRename {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (p : I.Tag → Bool) :
    ∀ {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (ξ : ∀ {a}, Var Γ a → Var Δ a) (c : Comp pqAtomicOps I Γ t),
      compQPred p (compRename ξ c) = compQPred p c := by
  intro Γ Δ t ξ c; induction c generalizing Δ <;> simp_all [compRename, compQPred]

private theorem mapQueryComp_eq_self_of_noQueriesB {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T}
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag),
      Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g)) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t),
      compQPred (fun _ => false) c = true → mapQueryComp fQ c = c := by
  intro Γ t c; induction c <;> simp_all [compQPred, mapQueryComp]

private theorem canonAuthPrimC_caseSum (W : CanonWidths) {Γ : List (Ty pqAtomicSig)}
    {a b out : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ (.sum a b))
    (l : Comp pqAtomicOps pqAuthPrimIface (a :: Γ) out)
    (r : Comp pqAtomicOps pqAuthPrimIface (b :: Γ) out) :
    canonAuthPrimC W (.caseSum e l r) = .caseSum e (canonAuthPrimC W l) (canonAuthPrimC W r) := rfl

private theorem canonAuthPrimC_dispatchAuthQ (W : CanonWidths)
    {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig} (qE : Expr pqAtomicOps Γ authQueryAtomicTy)
    (a1 a2 : Comp pqAtomicOps pqAuthPrimIface (.nat :: Γ) out)
    (a3 : Comp pqAtomicOps pqAuthPrimIface (.prod .nat .nat :: Γ) out)
    (a4 : Comp pqAtomicOps pqAuthPrimIface (.prod .nat (.prod .nat .nat) :: Γ) out)
    (a5 a6 : Comp pqAtomicOps pqAuthPrimIface (authSendQAtomicTy :: Γ) out)
    (a7 a8 : Comp pqAtomicOps pqAuthPrimIface (authRecvQAtomicTy :: Γ) out)
    (a9 : Comp pqAtomicOps pqAuthPrimIface (PB 192 :: Γ) out)
    (a10 : Comp pqAtomicOps pqAuthPrimIface (.prod (PB 32) (PB 32) :: Γ) out)
    (a11 : Comp pqAtomicOps pqAuthPrimIface (.unit :: Γ) out)
    (a12 : Comp pqAtomicOps pqAuthPrimIface (PB 32 :: Γ) out) :
    canonAuthPrimC W (dispatchAuthQ qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12) =
      dispatchAuthQ qE (canonAuthPrimC W a1) (canonAuthPrimC W a2) (canonAuthPrimC W a3)
        (canonAuthPrimC W a4) (canonAuthPrimC W a5) (canonAuthPrimC W a6) (canonAuthPrimC W a7)
        (canonAuthPrimC W a8) (canonAuthPrimC W a9) (canonAuthPrimC W a10) (canonAuthPrimC W a11)
        (canonAuthPrimC W a12) := by
  dsimp only [dispatchAuthQ]; simp only [canonAuthPrimC_caseSum, canonAuthPrimC_compRename]

section DispatchCostAtS

local macro "peel_dispatch_costAtS " a:ident e:term : tactic =>
  `(tactic| (
    dsimp only [dispatchAuthQ]
    repeat rw [costAtS_caseSum_inr _ _ _ _ _ rfl]
    rw [costAtS_caseSum_inl _ _ _ _ _ rfl]
    rw [compRename_costAtS _ $a $e _ (fun {_} v => by
      cases v with
      | zero => rfl
      | succ v1 => cases v1 with
        | zero => rfl
        | succ v2 => cases v2 with | zero => rfl | succ w => nomatch w)]
    simp only [Expr.cost, Expr.v0]; omega))

variable {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} {sTy out : Ty pqAtomicSig} {S : Setup}
  {a1 a2 : Comp pqAtomicOps I (.nat :: [sTy, authQueryAtomicTy]) out}
  {a3 : Comp pqAtomicOps I (.prod .nat .nat :: [sTy, authQueryAtomicTy]) out}
  {a4 : Comp pqAtomicOps I (.prod .nat (.prod .nat .nat) :: [sTy, authQueryAtomicTy]) out}
  {a5 a6 : Comp pqAtomicOps I (authSendQAtomicTy :: [sTy, authQueryAtomicTy]) out}
  {a7 a8 : Comp pqAtomicOps I (authRecvQAtomicTy :: [sTy, authQueryAtomicTy]) out}
  {a9 : Comp pqAtomicOps I (PB 192 :: [sTy, authQueryAtomicTy]) out}
  {a10 : Comp pqAtomicOps I (.prod (PB 32) (PB 32) :: [sTy, authQueryAtomicTy]) out}
  {a11 : Comp pqAtomicOps I (.unit :: [sTy, authQueryAtomicTy]) out}
  {a12 : Comp pqAtomicOps I (PB 32 :: [sTy, authQueryAtomicTy]) out}

private theorem dispatchAuthQ_v1_costAtS_ro_eq (s : sTy.denote) (sec : Bytes) :
    let qv : authQueryAtomicTy.denote := (authCodec S).qenc (.roQuery sec)
    costAtS (dispatchAuthQ (.var (.succ .zero)) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12)
        (.cons s (.cons qv .nil)) = costAtS a9 (.cons sec (.cons s (.cons qv .nil))) + 18 := by
  intro qv; peel_dispatch_costAtS a9 (.cons sec (.cons s (.cons qv .nil)))

private theorem dispatchAuthQ_v1_costAtS_roRoot_eq (s : sTy.denote) (rk dh : Bytes) :
    let qv : authQueryAtomicTy.denote := (authCodec S).qenc (.roRootQuery rk dh)
    costAtS (dispatchAuthQ (.var (.succ .zero)) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12)
        (.cons s (.cons qv .nil)) = costAtS a10 (.cons (rk, dh) (.cons s (.cons qv .nil))) + 20 := by
  intro qv; peel_dispatch_costAtS a10 (.cons (rk, dh) (.cons s (.cons qv .nil)))

private theorem dispatchAuthQ_v1_costAtS_sendOPK_eq (s : sTy.denote) (u : Fin S.N_id)
    (i : Fin S.N_send_opk) (bu : PreKeyBundleInput) (m0 m1 : Bytes) :
    let qv : authQueryAtomicTy.denote := (authCodec S).qenc (.sendOPK u i bu m0 m1)
    let vSend : authSendQAtomicTy.denote := (u.val, (i.val, (_root_.ReductionDsl.bundleV bu, (m0, m1))))
    costAtS (dispatchAuthQ (.var (.succ .zero)) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12)
        (.cons s (.cons qv .nil)) = costAtS a5 (.cons vSend (.cons s (.cons qv .nil))) + 10 := by
  intro qv vSend; peel_dispatch_costAtS a5 (.cons vSend (.cons s (.cons qv .nil)))

private theorem dispatchAuthQ_v1_costAtS_sendNoOPK_eq (s : sTy.denote) (u : Fin S.N_id)
    (i : Fin S.N_send_no_opk) (bu : PreKeyBundleInput) (m0 m1 : Bytes) :
    let qv : authQueryAtomicTy.denote := (authCodec S).qenc (.sendNoOPK u i bu m0 m1)
    let vSend : authSendQAtomicTy.denote := (u.val, (i.val, (_root_.ReductionDsl.bundleV bu, (m0, m1))))
    costAtS (dispatchAuthQ (.var (.succ .zero)) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12)
        (.cons s (.cons qv .nil)) = costAtS a6 (.cons vSend (.cons s (.cons qv .nil))) + 12 := by
  intro qv vSend; peel_dispatch_costAtS a6 (.cons vSend (.cons s (.cons qv .nil)))

private theorem dispatchAuthQ_v1_costAtS_recvOPK_eq (s : sTy.denote) (k : Fin S.N_id)
    (j : Fin S.N_recv) (o : Fin S.N_opk) (msg : PreKeyMsg) :
    let qv : authQueryAtomicTy.denote := (authCodec S).qenc (.recvOPK k j o msg)
    let vRecv : authRecvQAtomicTy.denote := (k.val, (j.val, (o.val, _root_.SignalPqxdh.Costed.preKeyMsgV msg)))
    costAtS (dispatchAuthQ (.var (.succ .zero)) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12)
        (.cons s (.cons qv .nil)) = costAtS a7 (.cons vRecv (.cons s (.cons qv .nil))) + 14 := by
  intro qv vRecv; peel_dispatch_costAtS a7 (.cons vRecv (.cons s (.cons qv .nil)))

private theorem dispatchAuthQ_v1_costAtS_recvNoOPK_eq (s : sTy.denote) (k : Fin S.N_id)
    (j : Fin S.N_recv) (l : Fin S.N_no_opk) (msg : PreKeyMsg) :
    let qv : authQueryAtomicTy.denote := (authCodec S).qenc (.recvNoOPK k j l msg)
    let vRecv : authRecvQAtomicTy.denote := (k.val, (j.val, (l.val, _root_.SignalPqxdh.Costed.preKeyMsgV msg)))
    costAtS (dispatchAuthQ (.var (.succ .zero)) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12)
        (.cons s (.cons qv .nil)) = costAtS a8 (.cons vRecv (.cons s (.cons qv .nil))) + 16 := by
  intro qv vRecv; peel_dispatch_costAtS a8 (.cons vRecv (.cons s (.cons qv .nil)))

end DispatchCostAtS

private theorem dispatchAuthQ_v1_costAtS_kind1_congr {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {sTy out : Ty pqAtomicSig} {S : Setup}
    {a1 a1' a2 a2' : Comp pqAtomicOps I (.nat :: [sTy, authQueryAtomicTy]) out}
    {a3 a3' : Comp pqAtomicOps I (.prod .nat .nat :: [sTy, authQueryAtomicTy]) out}
    {a4 a4' : Comp pqAtomicOps I (.prod .nat (.prod .nat .nat) :: [sTy, authQueryAtomicTy]) out}
    {a5 a5' a6 a6' : Comp pqAtomicOps I (authSendQAtomicTy :: [sTy, authQueryAtomicTy]) out}
    {a7 a7' a8 a8' : Comp pqAtomicOps I (authRecvQAtomicTy :: [sTy, authQueryAtomicTy]) out}
    {a9 a9' : Comp pqAtomicOps I (PB 192 :: [sTy, authQueryAtomicTy]) out}
    {a10 a10' : Comp pqAtomicOps I (.prod (PB 32) (PB 32) :: [sTy, authQueryAtomicTy]) out}
    {a11 a11' : Comp pqAtomicOps I (.unit :: [sTy, authQueryAtomicTy]) out}
    {a12 a12' : Comp pqAtomicOps I (PB 32 :: [sTy, authQueryAtomicTy]) out}
    (s : sTy.denote) (q : AuthQuery S) (hk : authQueryKind q = 1) (h9 : a9 = a9') (h10 : a10 = a10') :
    let qv : authQueryAtomicTy.denote := (authCodec S).qenc q
    costAtS (dispatchAuthQ (.var (.succ .zero)) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12) (.cons s (.cons qv .nil)) =
      costAtS (dispatchAuthQ (.var (.succ .zero)) a1' a2' a3' a4' a5' a6' a7' a8' a9' a10' a11' a12') (.cons s (.cons qv .nil)) := by
  cases q with
  | roQuery _ => dsimp only; rw [dispatchAuthQ_v1_costAtS_ro_eq, dispatchAuthQ_v1_costAtS_ro_eq, h9]
  | roRootQuery _ _ => dsimp only; rw [dispatchAuthQ_v1_costAtS_roRoot_eq, dispatchAuthQ_v1_costAtS_roRoot_eq, h10]
  | _ => simp [authQueryKind] at hk

private theorem canonAuShcrR2_costAtS_kind1_le (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w)
    (st : (canonAuShcrR2 S b w hw).σ.denote) (t : AuthQuery S) (hk : authQueryKind t = 1) :
    costAtS (canonAuShcrR2 S b w hw).handlePre (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤
      (canonAuthSplitNums S b).shcr.cOff ∧
    costAtS (canonAuShcrR2 S b w hw).handlePost (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤
      (canonAuthSplitNums S b).shcr.cOff := by
  let st' : shcrStBothTy.denote := st
  let qv : (authCodec S).Q.denote := (authCodec S).qenc t
  constructor
  · have hEq : costAtS (canonAuShcrR2 S b w hw).handlePre (.cons st' (.cons qv .nil)) =
        costAtS (shcrAuth1KeyKindProgH S b).handlePre (.cons st' (.cons qv .nil)) := by
      change costAtS (reSampC (pqBaseSampFn w hw) (canonAuthPrimC tightWidths (shcrKindHandlePreC S (AuthKindFuels.ofBudget S b))))
          (.cons st' (.cons qv .nil)) =
        costAtS (shcrKindHandlePreC S (AuthKindFuels.ofBudget S b)) (.cons st' (.cons qv .nil))
      rw [costAtS_reSampC]; dsimp only [shcrKindHandlePreC]; rw [canonAuthPrimC_dispatchAuthQ]
      exact dispatchAuthQ_v1_costAtS_kind1_congr (sTy := shcrStBothTy) st' t hk
        (mapQueryComp_eq_self_of_noQueriesB _ _ rfl) (mapQueryComp_eq_self_of_noQueriesB _ _ rfl)
    rw [hEq]; exact (shcrAuth1KeyKindProgH_splitCert S b).pre_off_le st t hk
  · have hEq : costAtS (canonAuShcrR2 S b w hw).handlePost (.cons st' (.cons qv .nil)) =
        costAtS (shcrAuth1KeyKindProgH S b).handlePost (.cons st' (.cons qv .nil)) := by
      change costAtS (reSampC (pqBaseSampFn w hw) (canonAuthPrimC tightWidths (shcrKindHandlePostC S (AuthKindFuels.ofBudget S b))))
          (.cons st' (.cons qv .nil)) =
        costAtS (shcrKindHandlePostC S (AuthKindFuels.ofBudget S b)) (.cons st' (.cons qv .nil))
      rw [costAtS_reSampC]; dsimp only [shcrKindHandlePostC]; rw [canonAuthPrimC_dispatchAuthQ]
      exact dispatchAuthQ_v1_costAtS_kind1_congr (sTy := shcrStBothTy) st' t hk
        (mapQueryComp_eq_self_of_noQueriesB _ _ rfl) (mapQueryComp_eq_self_of_noQueriesB _ _ rfl)
    rw [hEq]; exact (shcrAuth1KeyKindProgH_splitCert S b).post_off_le st t hk

/-! ## 2. Linear-in-`bits` Bounds on `shcrOffArmCost` & Kind-1 Response Serializer `tS` Bounds -/

private theorem bits_mono {a b : ℕ} (h : a ≤ b) : bits a ≤ bits b :=
  Nat.add_le_add_right (Nat.log_mono_right h) 1

private theorem bits_K_cap_le_three_q_succ (S : Setup) (b : QueryBudget) :
    bits (AuthKindFuels.ofBudget S b).K_cap ≤ 3 * b.q_total + 1 := by
  have hCap : (AuthKindFuels.ofBudget S b).K_cap ≤ 3 * b.q_total + 1 := by
    dsimp only [AuthKindFuels.ofBudget]
    have := Nat.min_le_right b.q_on b.q_total; have := Nat.min_le_right (b.q_ro + b.q_roRoot) b.q_total; omega
  exact (bits_mono hCap).trans (Nat.succ_le_of_lt (Nat.log_lt_self 2 (Nat.succ_ne_zero _)))

private theorem shcrOffArmCost_ofBudget_pow20_le (S : Setup) (b : QueryBudget) {w nQ : ℕ}
    (hw : 64 ≤ w) (hnQ : nQ ≤ 2 ^ 20) :
    shcrOffArmCost w (AuthKindFuels.ofBudget S b).K_cap (nQ / 9) (nQ / 9) ≤
      34551650 * bits (AuthKindFuels.ofBudget S b).K_cap + 5687454 := by
  have hL : nQ / 9 ≤ 116508 := by omega
  have hd : nQ / 9 / w ≤ 1820 :=
    ((Nat.div_le_div_right hL).trans (Nat.div_le_div_left hw (by decide))).trans (by decide)
  dsimp only [shcrOffArmCost, roArmCost, roRootArmCost, avlSearch192Cost, avlSearchPair32Cost,
    avlHeightCap, sampDrKey96Cost, sampBytes32Cost]
  generalize bits (AuthKindFuels.ofBudget S b).K_cap = bCap
  have h1 : 2 * bCap * (63 * (nQ / 9) + 86) ≤ 2 * bCap * 17275825 := Nat.mul_le_mul_left _ (by omega)
  have h2 : 2 * bCap * (2 * (63 * (nQ / 9) + 86) + (1377 * 64 + 1377 * (nQ / 9 / w + 1))) ≤
      2 * bCap * 17275825 := Nat.mul_le_mul_left _ (by omega)
  exact max_le (by omega) (by omega)

/-- Tight serializer budget `tS = 100000` for kind-1 (`roQuery` / `roRootQuery`) responses. -/
@[expose] def auShcrKind1TS : ℕ := 100000

private theorem eval_liftExpr1_local {a b : Ty _root_.SignalPqxdh.LegacyCosted.pqSig} {Γ : List (Ty pqAtomicSig)}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps [a] b) (argE : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ) :
    (liftExpr1 e argE).eval ρ = embedVal b (e.eval (.cons (projVal a (argE.eval ρ)) .nil)) := by
  dsimp only [liftExpr1, Expr.eval]
  rw [exprRename_eval (mapExpr e) _ (.cons (argE.eval ρ) .nil) _
    (fun {_} wv => match wv with | .zero => rfl | .succ w => nomatch w),
    ← show Computational.Proofs.SignalPqxdh.AtomicLift.embedEnv (.cons (projVal a (argE.eval ρ)) .nil) =
      .cons (argE.eval ρ) .nil from congrArg (Env.cons · .nil) (embedVal_projVal a (argE.eval ρ)),
    mapExpr_eval]

private theorem encode_rdec_aDrKey_le {S : Setup} (t : AuthQuery S) {Γ : List (Ty pqAtomicSig)}
    (dkE : Expr pqAtomicOps Γ (_root_.ReductionDsl.drKeyT (ℓ := 0) (Pt := Empty)))
    (ρ : Env Γ) (hdk : DrKeyBytes32 (dkE.eval ρ)) :
    (BitCodec.encode ((authCodec S).rdec t ((aDrKeyAtomicE dkE).eval ρ))).length ≤ 2720 := by
  unfold aDrKeyAtomicE; rw [eval_liftExpr1_local]; erw [authRdec_embedVal S t]
  have hfit : AuthRespBytesLe 32 0 0 0 ((_root_.SignalPqxdh.LegacyCosted.authCodec S).rdec t
      ((_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.aDrKey (.var .vz)).eval
        (.cons (projVal _ (dkE.eval ρ)) .nil))) := ⟨hdk.1, hdk.2.1, hdk.2.2⟩
  exact (authResponse_encode_length_le hfit).trans (by omega)

private theorem encode_rdec_aRootKdf_le {S : Setup} (t : AuthQuery S) {Γ : List (Ty pqAtomicSig)}
    (pE : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32))) (ρ : Env Γ) (hp : Pair32Bytes32 (pE.eval ρ)) :
    (BitCodec.encode ((authCodec S).rdec t ((aRootKdfAtomicE pE).eval ρ))).length ≤ 2720 := by
  unfold aRootKdfAtomicE; rw [eval_liftExpr1_local]; erw [authRdec_embedVal S t]
  have hfit : AuthRespBytesLe 32 0 0 0 ((_root_.SignalPqxdh.LegacyCosted.authCodec S).rdec t
      ((_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.aRootKdf (.fst (.var .vz)) (.snd (.var .vz))).eval
        (.cons (projVal _ (pE.eval ρ)) .nil))) := ⟨hp.1, hp.2⟩
  exact (authResponse_encode_length_le hfit).trans (by omega)

section CanonDispatchWireEval

variable {sTy out : Ty pqAtomicSig} {S : Setup}
  {a1 a2 : Comp pqAtomicOps pqAuthPrimIface (.nat :: [sTy, authQueryAtomicTy]) out}
  {a3 : Comp pqAtomicOps pqAuthPrimIface (.prod .nat .nat :: [sTy, authQueryAtomicTy]) out}
  {a4 : Comp pqAtomicOps pqAuthPrimIface (.prod .nat (.prod .nat .nat) :: [sTy, authQueryAtomicTy]) out}
  {a5 a6 : Comp pqAtomicOps pqAuthPrimIface (authSendQAtomicTy :: [sTy, authQueryAtomicTy]) out}
  {a7 a8 : Comp pqAtomicOps pqAuthPrimIface (authRecvQAtomicTy :: [sTy, authQueryAtomicTy]) out}
  {a9 : Comp pqAtomicOps pqAuthPrimIface (PB 192 :: [sTy, authQueryAtomicTy]) out}
  {a10 : Comp pqAtomicOps pqAuthPrimIface (.prod (PB 32) (PB 32) :: [sTy, authQueryAtomicTy]) out}
  {a11 : Comp pqAtomicOps pqAuthPrimIface (.unit :: [sTy, authQueryAtomicTy]) out}
  {a12 : Comp pqAtomicOps pqAuthPrimIface (PB 32 :: [sTy, authQueryAtomicTy]) out}

private theorem wireEval_canonDispatch_ro
    (s : sTy.denote) (sec : Bytes) (ha9 : compQPred (fun _ => false) a9 = true) :
    let qv : authQueryAtomicTy.denote := (authCodec S).qenc (.roQuery sec)
    wireEval (canonAuthPrimC tightWidths (dispatchAuthQ (.var (.succ .zero)) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12))
        (.cons s (.cons qv .nil)) = wireEval a9 (.cons sec (.cons s (.cons qv .nil))) := by
  intro qv; rw [canonAuthPrimC_dispatchAuthQ]
  exact (wireEval_dispatchAuthQ_ro (qE := .var (.succ .zero)) (.cons s (.cons qv .nil)) rfl).trans
    (by dsimp only [canonAuthPrimC]; rw [mapQueryComp_eq_self_of_noQueriesB _ a9 ha9])

private theorem wireEval_canonDispatch_roRoot
    (s : sTy.denote) (rk dh : Bytes) (ha10 : compQPred (fun _ => false) a10 = true) :
    let qv : authQueryAtomicTy.denote := (authCodec S).qenc (.roRootQuery rk dh)
    wireEval (canonAuthPrimC tightWidths (dispatchAuthQ (.var (.succ .zero)) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12))
        (.cons s (.cons qv .nil)) = wireEval a10 (.cons (rk, dh) (.cons s (.cons qv .nil))) := by
  intro qv; rw [canonAuthPrimC_dispatchAuthQ]
  exact (wireEval_dispatchAuthQ_roRoot (qE := .var (.succ .zero)) (.cons s (.cons qv .nil)) rfl).trans
    (by dsimp only [canonAuthPrimC]; rw [mapQueryComp_eq_self_of_noQueriesB _ a10 ha10])

end CanonDispatchWireEval

private theorem canonShcrPre_wireEval_ro (S : Setup) (F : AuthKindFuels) (s : shcrStBothTy.denote) (sec : Bytes) :
    wireEval (canonAuthPrimC tightWidths (shcrKindHandlePreC S F)) (.cons s (.cons ((authCodec S).qenc (.roQuery sec)) .nil)) =
      wireEval (.bind (.bind (roBaseShadowArmC aiAuthPrim F.K_cap (.pair (.fst (.fst .v1)) (.snd .v1)) .v0)
          (.ret (.pair (.fst .v0) (.pair (.pair (.fst (.snd .v0)) (.snd (.fst .v2))) (.snd (.snd .v0)))))) (.ret (.inl .v0)))
        (.cons sec (.cons s (.cons ((authCodec S).qenc (.roQuery sec)) .nil))) :=
  wireEval_canonDispatch_ro s sec rfl

private theorem canonShcrPre_wireEval_roRoot (S : Setup) (F : AuthKindFuels) (s : shcrStBothTy.denote) (rk dh : Bytes) :
    wireEval (canonAuthPrimC tightWidths (shcrKindHandlePreC S F)) (.cons s (.cons ((authCodec S).qenc (.roRootQuery rk dh)) .nil)) =
      wireEval (.bind (.bind (roRootBaseShadowArmC aiAuthPrim F.K_cap (.pair (.fst (.fst .v1)) (.snd .v1)) .v0)
          (.ret (.pair (.fst .v0) (.pair (.pair (.fst (.snd .v0)) (.snd (.fst .v2))) (.snd (.snd .v0)))))) (.ret (.inl .v0)))
        (.cons (rk, dh) (.cons s (.cons ((authCodec S).qenc (.roRootQuery rk dh)) .nil))) :=
  wireEval_canonDispatch_roRoot s rk dh rfl

private theorem canonShcrPost_wireEval_ro (S : Setup) (F : AuthKindFuels) (s : shcrStBothTy.denote) (sec : Bytes) :
    wireEval (canonAuthPrimC tightWidths (shcrKindHandlePostC S F)) (.cons s (.cons ((authCodec S).qenc (.roQuery sec)) .nil)) =
      wireEval (.bind (roBaseShadowArmC aiAuthPrim F.K_cap (.pair (.fst (.fst .v1)) (.snd .v1)) .v0)
          (.ret (.pair (.fst .v0) (.pair (.pair (.fst (.snd .v0)) (.snd (.fst .v2))) (.snd (.snd .v0))))))
        (.cons sec (.cons s (.cons ((authCodec S).qenc (.roQuery sec)) .nil))) :=
  wireEval_canonDispatch_ro s sec rfl

private theorem canonShcrPost_wireEval_roRoot (S : Setup) (F : AuthKindFuels) (s : shcrStBothTy.denote) (rk dh : Bytes) :
    wireEval (canonAuthPrimC tightWidths (shcrKindHandlePostC S F)) (.cons s (.cons ((authCodec S).qenc (.roRootQuery rk dh)) .nil)) =
      wireEval (.bind (roRootBaseShadowArmC aiAuthPrim F.K_cap (.pair (.fst (.fst .v1)) (.snd .v1)) .v0)
          (.ret (.pair (.fst .v0) (.pair (.pair (.fst (.snd .v0)) (.snd (.fst .v2))) (.snd (.snd .v0))))))
        (.cons (rk, dh) (.cons s (.cons ((authCodec S).qenc (.roRootQuery rk dh)) .nil))) :=
  wireEval_canonDispatch_roRoot s rk dh rfl

section Kind1RespSerBounds

attribute [local irreducible] roShadowStepC roRootShadowStepC in
private theorem roBaseShadowArmC_resp_len_le {S : Setup} (cap : ℕ) (A : AnsPred pqAuthPrimIface)
    {L m hBnd : ℕ} (s : shcrStBothTy.denote) (hAvl : RoBothAvlInv L m hBnd s.2)
    (sec : Bytes) (qv : (authCodec S).Q.denote) {v0}
    (hv0 : v0 ∈ gsupp pqAuthPrimIface A (wireEval (roBaseShadowArmC aiAuthPrim cap (.pair (.fst (.fst .v1)) (.snd .v1)) .v0)
      (.cons sec (.cons s (.cons qv .nil))))) (t : AuthQuery S) :
    (BitCodec.encode ((authCodec S).rdec t v0.1)).length ≤ 2720 := by
  unfold roBaseShadowArmC at hv0
  obtain ⟨p, hp, hv1⟩ := mem_gsupp_bind hv0; have := mem_gsupp_pure hp; subst this
  obtain ⟨so, hso, hv2⟩ := mem_gsupp_bind hv1
  have hpres := roShadowStepC_preserves aiAuthPrim A cap (baseRoCacheE (.fst (.fst .v0))) (.fst (.snd (.fst .v0))) (.snd .v0)
    _ rfl (RoBothAvlInv.mono (Nat.le_max_left L sec.length) le_rfl le_rfl hAvl).1 (Nat.le_max_right L sec.length) hso
  rw [congrArg Prod.fst (mem_gsupp_pure hv2)]; exact encode_rdec_aDrKey_le t (.fst .v0) _ hpres.1

attribute [local irreducible] roShadowStepC roRootShadowStepC in
private theorem roRootBaseShadowArmC_resp_len_le {S : Setup} (cap : ℕ) (A : AnsPred pqAuthPrimIface)
    {L m hBnd : ℕ} (s : shcrStBothTy.denote) (hAvl : RoBothAvlInv L m hBnd s.2)
    (rk dh : Bytes) (qv : (authCodec S).Q.denote) {v0}
    (hv0 : v0 ∈ gsupp pqAuthPrimIface A (wireEval (roRootBaseShadowArmC aiAuthPrim cap (.pair (.fst (.fst .v1)) (.snd .v1)) .v0)
      (.cons (rk, dh) (.cons s (.cons qv .nil))))) (t : AuthQuery S) :
    (BitCodec.encode ((authCodec S).rdec t v0.1)).length ≤ 2720 := by
  unfold roRootBaseShadowArmC at hv0
  obtain ⟨p, hp, hv1⟩ := mem_gsupp_bind hv0; have := mem_gsupp_pure hp; subst this
  obtain ⟨so, hso, hv2⟩ := mem_gsupp_bind hv1
  have hpres := roRootShadowStepC_preserves aiAuthPrim A cap (baseRootRoCacheE (.fst (.fst .v0))) (.snd (.snd (.fst .v0))) (.snd .v0)
    _ rfl (RoBothAvlInv.mono (Nat.le_max_left L (max rk.length dh.length)) le_rfl le_rfl hAvl).2
    ⟨(Nat.le_max_left _ _).trans (Nat.le_max_right L _), (Nat.le_max_right _ _).trans (Nat.le_max_right L _)⟩ hso
  rw [congrArg Prod.fst (mem_gsupp_pure hv2)]; exact encode_rdec_aRootKdf_le t (.fst .v0) _ hpres.1

private def ansOfReSamp {w : ℕ} (hw : 0 < w)
    (A : AnsPred (reSampI pqAuthPrimIface (pqBaseSampFn w hw))) : AnsPred pqAuthPrimIface := A

private theorem canonAuShcrR2_gsupp_pre (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w)
    (A : AnsPred (reSampI pqAuthPrimIface (pqBaseSampFn w hw)))
    (s : shcrStBothTy.denote) (t : AuthQuery S)
    {v : (_root_.ReductionDsl.Ty.sum (.prod (authCodec S).R shcrStBothTy)
      (.prod (PB 1568) (.prod (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.pauseTy) shcrStBothTy))).denote}
    {c}
    (hv : v ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw)) A
      (wireEval (canonAuShcrR2 S b w hw).handlePre (.cons s (.cons ((authCodec S).qenc t) .nil))))
    (hc : wireEval (canonAuthPrimC tightWidths (shcrKindHandlePreC S (AuthKindFuels.ofBudget S b)))
        (.cons s (.cons ((authCodec S).qenc t) .nil)) = c) :
    v ∈ gsupp pqAuthPrimIface (ansOfReSamp hw A) c := by
  subst hc
  rwa [← gsupp_reSampC_eq_of_deq (I := pqAuthPrimIface) (pqBaseSampFn w hw) (pqBaseSampFn_deq w hw) (ansOfReSamp hw A)]

private theorem canonAuShcrR2_gsupp_post (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w)
    (A : AnsPred (reSampI pqAuthPrimIface (pqBaseSampFn w hw)))
    (s : shcrStBothTy.denote) (t : AuthQuery S)
    {v : (authCodec S).R.denote × shcrStBothTy.denote}
    {c}
    (hv : v ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw)) A
      (wireEval (canonAuShcrR2 S b w hw).handlePost (.cons s (.cons ((authCodec S).qenc t) .nil))))
    (hc : wireEval (canonAuthPrimC tightWidths (shcrKindHandlePostC S (AuthKindFuels.ofBudget S b)))
        (.cons s (.cons ((authCodec S).qenc t) .nil)) = c) :
    v ∈ gsupp pqAuthPrimIface (ansOfReSamp hw A) c := by
  subst hc
  rwa [← gsupp_reSampC_eq_of_deq (I := pqAuthPrimIface) (pqBaseSampFn w hw) (pqBaseSampFn_deq w hw) (ansOfReSamp hw A)]

attribute [local irreducible] roBaseShadowArmC roRootBaseShadowArmC shcrKindHandlePreC
  shcrKindHandlePostC canonAuthPrimC

/-- On kind-1 (`authQueryKind t = 1`), `(canonAuShcrR2 S b w hw).handlePre` never pauses. -/
theorem canonAuShcrR2_handlePre_kind1_noPause (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w)
    (A : AnsPred (reSampI pqAuthPrimIface (pqBaseSampFn w hw)))
    (s : (canonAuShcrR2 S b w hw).σ.denote) (t : AuthQuery S) (hk : authQueryKind t = 1)
    {c : Bytes} {pv : (canonAuShcrR2 S b w hw).π.denote}
    {s' : (canonAuShcrR2 S b w hw).σ.denote}
    (hv : Sum.inr (c, pv, s') ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw)) A
      (wireEval (canonAuShcrR2 S b w hw).handlePre (.cons s (.cons ((authCodec S).qenc t) .nil)))) :
    False := by
  cases t with
  | roQuery sec =>
    obtain ⟨_, _, hr⟩ := mem_gsupp_bind (canonAuShcrR2_gsupp_pre S b hw A s _ hv (canonShcrPre_wireEval_ro S _ s sec))
    exact nomatch mem_gsupp_pure hr
  | roRootQuery rk dh =>
    obtain ⟨_, _, hr⟩ := mem_gsupp_bind (canonAuShcrR2_gsupp_pre S b hw A s _ hv (canonShcrPre_wireEval_roRoot S _ s rk dh))
    exact nomatch mem_gsupp_pure hr
  | _ => simp [authQueryKind] at hk

/-- Direct `auShcrReach₁` wrapper for `handlePre` kind-1 serializer obligations. -/
theorem canonAuShcrR2_handlePre_kind1_dsResp_of_reach₁ (S : Setup) (b : QueryBudget)
    {w n nQ k : ℕ} (hw : 0 < w) (rem : Fin 2 → ℕ)
    (A : AnsPred (reSampI pqAuthPrimIface (pqBaseSampFn w hw)))
    (s : (canonAuShcrR2 S b w hw).σ.denote) (hR : auShcrReach₁ S b hw n nQ k rem s)
    (t : AuthQuery S) (hk : authQueryKind t = 1) :
    (∀ r s', Sum.inl (r, s') ∈ gsupp _ A
      (wireEval (canonAuShcrR2 S b w hw).handlePre (.cons s (.cons ((authCodec S).qenc t) .nil))) →
      NoDhSecretsAuth r ∧ 30 + (authRSer w [true]).time r ≤ auShcrKind1TS) ∧
    (∀ c pv s', Sum.inr (c, pv, s') ∈ gsupp _ A
      (wireEval (canonAuShcrR2 S b w hw).handlePre (.cons s (.cons ((authCodec S).qenc t) .nil))) →
      48 * (BitCodec.encode c).length + 76 ≤ auShcrKind1TS) := by
  refine ⟨fun r s' hv => ?_, fun _ _ _ hv => False.elim (canonAuShcrR2_handlePre_kind1_noPause S b hw A s t hk hv)⟩
  have hnd := canonAuShcr_noDhSecrets_handlePre S b hw A s ((authCodec S).qenc t) r s' hv
  have hlen : (BitCodec.encode ((authCodec S).rdec t r)).length ≤ 2720 := by
    cases t with
    | roQuery sec =>
      obtain ⟨w0, hw0m, hret⟩ := mem_gsupp_bind (canonAuShcrR2_gsupp_pre S b hw A s _ hv (canonShcrPre_wireEval_ro S _ s sec))
      obtain ⟨v0, hv0, hw0r⟩ := mem_gsupp_bind hw0m
      have hr : r = v0.1 := (congrArg Prod.fst (Sum.inl.inj (mem_gsupp_pure hret))).trans (congrArg Prod.fst (mem_gsupp_pure hw0r))
      rw [hr]; exact roBaseShadowArmC_resp_len_le (AuthKindFuels.ofBudget S b).K_cap (ansOfReSamp hw A) s hR.2.2.2.1.2.avl_ok sec _ hv0 (.roQuery sec)
    | roRootQuery rk dh =>
      obtain ⟨w0, hw0m, hret⟩ := mem_gsupp_bind (canonAuShcrR2_gsupp_pre S b hw A s _ hv (canonShcrPre_wireEval_roRoot S _ s rk dh))
      obtain ⟨v0, hv0, hw0r⟩ := mem_gsupp_bind hw0m
      have hr : r = v0.1 := (congrArg Prod.fst (Sum.inl.inj (mem_gsupp_pure hret))).trans (congrArg Prod.fst (mem_gsupp_pure hw0r))
      rw [hr]; exact roRootBaseShadowArmC_resp_len_le (AuthKindFuels.ofBudget S b).K_cap (ansOfReSamp hw A) s hR.2.2.2.1.2.avl_ok rk dh _ hv0 (.roRootQuery rk dh)
    | _ => simp [authQueryKind] at hk
  exact ⟨hnd, (authRSer_pre_tS_le w t hnd hlen).trans (by unfold auShcrKind1TS; omega)⟩

/-- Direct `auShcrReach₂` wrapper for `handlePost` kind-1 serializer obligations. -/
theorem canonAuShcrR2_handlePost_kind1_dsResp_of_reach₂ (S : Setup) (b : QueryBudget)
    {w n nQ k : ℕ} (hw : 0 < w) (x₂ : Bytes × Bytes) (rem : Fin 2 → ℕ)
    (A : AnsPred (reSampI pqAuthPrimIface (pqBaseSampFn w hw)))
    (s : (canonAuShcrR2 S b w hw).σ.denote) (hR : auShcrReach₂ S b hw n nQ x₂ k rem s)
    (t : AuthQuery S) (hk : authQueryKind t = 1) :
    ∀ (v : (authCodec S).R.denote × (canonAuShcrR2 S b w hw).σ.denote),
      v ∈ gsupp _ A (wireEval (canonAuShcrR2 S b w hw).handlePost (.cons s (.cons ((authCodec S).qenc t) .nil))) →
      NoDhSecretsAuth v.1 ∧ 5 + (authRSer w []).time v.1 + 5 ≤ auShcrKind1TS := by
  intro v hv
  have hnd := canonAuShcr_noDhSecrets_handlePost S b hw A s ((authCodec S).qenc t) v hv
  have hlen : (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ 2720 := by
    cases t with
    | roQuery sec =>
      obtain ⟨v0, hv0, hret⟩ := mem_gsupp_bind (canonAuShcrR2_gsupp_post S b hw A s _ hv (canonShcrPost_wireEval_ro S _ s sec))
      rw [congrArg Prod.fst (mem_gsupp_pure hret)]
      exact roBaseShadowArmC_resp_len_le (AuthKindFuels.ofBudget S b).K_cap (ansOfReSamp hw A) s hR.2.2.2.1.2.avl_ok sec _ hv0 (.roQuery sec)
    | roRootQuery rk dh =>
      obtain ⟨v0, hv0, hret⟩ := mem_gsupp_bind (canonAuShcrR2_gsupp_post S b hw A s _ hv (canonShcrPost_wireEval_roRoot S _ s rk dh))
      rw [congrArg Prod.fst (mem_gsupp_pure hret)]
      exact roRootBaseShadowArmC_resp_len_le (AuthKindFuels.ofBudget S b).K_cap (ansOfReSamp hw A) s hR.2.2.2.1.2.avl_ok rk dh _ hv0 (.roRootQuery rk dh)
    | _ => simp [authQueryKind] at hk
  exact ⟨hnd, (authRSer_tS_le w t hnd hlen).trans (by unfold auShcrKind1TS; omega)⟩

end Kind1RespSerBounds

/-! ## 3. Uniform Kind-1 Body-Budget, `auShcrDelta`, & `stepFuel` Closers -/

section UniformKind1Closers

attribute [local irreducible] pqAuthEMF pqECNatAuthPrimG canonAuShcrR2

/-- Decoupled kind-1 body budget `tB` for `handlePre` / `handlePost`. -/
@[expose] def auShcrKind1TB (S : Setup) (b : QueryBudget) (n hCost tS : ℕ) : ℕ :=
  min (35 * hCost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
    (10850 * (canonAuthSplitNums S b).shcr.cOff + 400000000 + 30 * (n + 1) + (369977 - 2 * tS))

private theorem avlSearchB192C_pureEval_none {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (cap : ℕ) {Γ : List (Ty pqAtomicSig)} {V : Ty pqAtomicSig}
    (tblE : Expr pqAtomicOps Γ (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlTy (_root_.ReductionDsl.B 192) V))
    (keyE : Expr pqAtomicOps Γ (_root_.ReductionDsl.B 192)) (ρ : Env Γ) :
    (avlSearchB192C (I := I) cap tblE keyE).pureEval? ρ = none := by
  simp only [avlSearchB192C, Comp.pureEval?, Option.bind_some, Option.bind_none]

private theorem shcr_cOff_ge_bits (S : Setup) (b : QueryBudget) :
    4420 * bits (AuthKindFuels.ofBudget S b).K_cap ≤ (canonAuthSplitNums S b).shcr.cOff := by
  let F := AuthKindFuels.ofBudget S b
  let st0 : shcrStBothTy.denote := zeroVal shcrStBothTy rfl
  have hCert := (shcrAuth1KeyKindProgH_splitCert S b).post_off_le st0 (.roQuery []) rfl
  refine le_trans ?_ hCert
  change 4420 * bits F.K_cap ≤ costAtS (shcrKindHandlePostC S F) (.cons st0 (.cons (t := authQueryAtomicTy) ((authCodec S).qenc (.roQuery [])) .nil))
  have hDisp : costAtS (shcrKindHandlePostC S F) (.cons st0 (.cons (t := authQueryAtomicTy) ((authCodec S).qenc (.roQuery [])) .nil)) =
      costAtS (.bind (roBaseShadowArmC aiAuthPrim F.K_cap (.pair (.fst (.fst .v1)) (.snd .v1)) .v0)
        (.ret (.pair (.fst .v0) (.pair (.pair (.fst (.snd .v0)) (.snd (.fst .v2))) (.snd (.snd .v0))))))
        (.cons ([] : Bytes) (.cons st0 (.cons ((authCodec S).qenc (.roQuery [])) .nil))) + 18 :=
    dispatchAuthQ_v1_costAtS_ro_eq st0 []
  rw [hDisp]; refine le_trans ?_ (Nat.le_add_right _ 18)
  refine le_trans ?_ (costAtS_bind_ge_left _ _ _)
  unfold roBaseShadowArmC; refine le_trans ?_ (costAtS_bind_ret_ge _ _ _)
  refine le_trans ?_ (costAtS_bind_ge_left _ _ _)
  unfold roShadowStepC; refine le_trans ?_ (costAtS_bind_ret_ge _ _ _)
  dsimp only [costAtS]; rw [avlSearchB192C_pureEval_none]; dsimp only
  have hcb : ∀ {Γ : List (Ty pqAtomicSig)} {t a b c : Ty pqAtomicSig}
      (e : Expr pqAtomicOps Γ (.opt t)) (m1 : Comp pqAtomicOps pqAuthPrimIface Γ a)
      (m2 : Comp pqAtomicOps pqAuthPrimIface (a :: Γ) b) (m3 : Comp pqAtomicOps pqAuthPrimIface (b :: a :: Γ) c)
      (ms : Comp pqAtomicOps pqAuthPrimIface (t :: Γ) c),
      m2.cost ≤ (Comp.caseOpt e (.bind m1 (.bind m2 m3)) ms).cost := fun _ _ _ _ _ => by dsimp only [Comp.cost]; omega
  refine le_trans ?_ (Nat.add_le_add_right (Nat.add_le_add (avlSearchB192C_costAtS_ge F.K_cap _ _ _).1
    ((avlInsertAtPathC_cost_ge F.K_cap _ _ _ _).trans (hcb _ _ _ _ _))) 1)
  omega

private theorem stepFuel_kind1_arith (cSuf cOff qTot n hCost tS rio : ℕ) (htS : 2 * tS ≤ 369977)
    (hcSuf : cSuf ≤ 15) :
    ((70 * (n + 1) + 30000) + 5) +
      min (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1)))
        (10850 * cOff + 400000000 + 30 * (n + 1) + (369977 - 2 * tS)) + (cSuf + (2 + 2 * tS)) + 1 ≤
    min (((70 * (n + 1) + 30000) + 5) + (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1))) +
          (cSuf + (2 + 2 * (26 * (n + 1) + 3400000000))) + 1)
        ((10850 * cOff + 400000000 + 100 * (n + 1) + 400000) + rio) := by
  have := Nat.min_le_left (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1)))
    (10850 * cOff + 400000000 + 30 * (n + 1) + (369977 - 2 * tS))
  have := Nat.min_le_right (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1)))
    (10850 * cOff + 400000000 + 30 * (n + 1) + (369977 - 2 * tS))
  exact le_min (by omega) (by omega)

private theorem kind1_delta_arith (cOff qTot n hCost tS : ℕ) :
    (70 * (n + 1) + 30000) + min (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1)))
        (10850 * cOff + 400000000 + 30 * (n + 1) + (369977 - 2 * tS)) + 2 ≤
      (10850 * cOff + 400000000 + 100 * (n + 1) + 400000) + 18 * (n + 1) ∧
    (70 * (n + 1) + 30000) + min (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1)))
        (10850 * cOff + 400000000 + 30 * (n + 1) + (369977 - 2 * tS)) ≤
      (10850 * cOff + 400000000 + 100 * (n + 1) + 400000) + 18 * (n + 1) := by
  have := Nat.min_le_right (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1)))
    (10850 * cOff + 400000000 + 30 * (n + 1) + (369977 - 2 * tS))
  exact ⟨by omega, by omega⟩

private theorem kind1_core_ineq_arith (cOff arm bCap n tS : ℕ)
    (hArm : arm ≤ 34551650 * bCap + 5687454) (hcOff : 4420 * bCap ≤ cOff) (_htS : 2 * tS ≤ 369977) :
    35 * cOff + arm ≤ 10850 * cOff + 400000000 + 30 * (n + 1) + (369977 - 2 * tS) := by omega

private theorem stepFuel_pqCanonKindList_one {ιG : Type} {G : OracleSpec ιG}
    (w tStep mult mOn n k0 k1 cA : ℕ) (sp : ArmSplitNums) (game : GameWireCodec G) (t : G.Domain)
    (hk1 : game.kind t = 1) :
    stepFuel w tStep (pqCanonKindList mult mOn n k0 k1 cA sp) game t =
      min tStep ((mult * sp.cOff + 400000000 + k1 * (n + 1) + 400000) +
        runnerIOK * ((game.encQ t).length / w + 1)) := by
  dsimp only [stepFuel, pqCanonKindList]; rw [hk1]; rfl

private theorem stepFuel_pqCanonKindList_zero {ιG : Type} {G : OracleSpec ιG}
    (w tStep mult mOn n k0 k1 cA : ℕ) (sp : ArmSplitNums) (game : GameWireCodec G) (t : G.Domain)
    (hk0 : game.kind t = 0) :
    stepFuel w tStep (pqCanonKindList mult mOn n k0 k1 cA sp) game t =
      min tStep ((mult * sp.cOn + 4000000000 * (mOn + 1) + k0 * (n + 1) + cA) +
        runnerIOK * ((game.encQ t).length / w + 1)) := by
  dsimp only [stepFuel, pqCanonKindList]; rw [hk0]; rfl

private theorem natPrePC_fields {S_sig : _root_.ReductionDsl.Sig} {w : ℕ}
    {enc : (b : S_sig.Base) → S_sig.den b → List Bool} (hw : 0 < w)
    (FB room xMax lB tD tS : ℕ) {Qt Rt Ct : Ty S_sig}
    (LQ : Computational.Proofs.WordRAM.Native.Layout.Lay Qt)
    (hLQ : Computational.Proofs.WordRAM.Native.Des.LayW w LQ)
    (rSer : Computational.Proofs.WordRAM.Native.SerI.NSerI w enc Computational.Proofs.WordRAM.Compile.Phase.regLen Rt [true])
    (chSer : Computational.Proofs.WordRAM.Native.SerI.NSerI w enc Computational.Proofs.WordRAM.Compile.Phase.regLen Ct [true])
    (dst : ℕ) :
    (natPrePC hw FB room xMax lB tD tS LQ hLQ rSer chSer dst).tPre = tD + 5 ∧
    (natPrePC hw FB room xMax lB tD tS LQ hLQ rSer chSer dst).tSuf = 15 + (2 + 2 * tS) ∧
    (natPrePC hw FB room xMax lB tD tS LQ hLQ rSer chSer dst).xMax = xMax := ⟨rfl, rfl, rfl⟩

private theorem natHandlePC_fields {S_sig : _root_.ReductionDsl.Sig} {w : ℕ}
    {enc : (b : S_sig.Base) → S_sig.den b → List Bool} (hw : 0 < w)
    (FB room xMax lB tD tS : ℕ) {Qt Rt : Ty S_sig}
    (LQ : Computational.Proofs.WordRAM.Native.Layout.Lay Qt)
    (hLQ : Computational.Proofs.WordRAM.Native.Des.LayW w LQ)
    (SR : Computational.Proofs.WordRAM.Native.SerI.NSerI w enc Computational.Proofs.WordRAM.Compile.Phase.regLen Rt [])
    (dst : ℕ) :
    (natHandlePC hw FB room xMax lB tD tS LQ hLQ SR dst).tPre = tD + 5 ∧
    (natHandlePC hw FB room xMax lB tD tS LQ hLQ SR dst).tSuf = 7 + (2 + 2 * tS) ∧
    (natHandlePC hw FB room xMax lB tD tS LQ hLQ SR dst).xMax = xMax := ⟨rfl, rfl, rfl⟩

section OpaqueCompileInfra

attribute [local irreducible] compilePhase natPrePC natHandlePC
  Computational.Proofs.WordRAM.Native.PqPhaseCodec.natInitPC
  Computational.Proofs.WordRAM.Native.PqPhaseCodec.natCdPC
  Computational.Proofs.WordRAM.Native.PqPhaseCodec.natResPC
  Computational.Proofs.WordRAM.Native.PqPhaseCodec.natFin2PC
  Computational.Proofs.WordRAM.Compile.CompCompile.compReq
  Computational.Proofs.WordRAM.Compile.CompCompile.compileComp
  Computational.Proofs.WordRAM.Native.PqPhaseLaySer.authQLay authRSer
  Computational.Proofs.WordRAM.Native.PqPhaseLaySer.pbSer

private theorem canonAuShcrNatRC2_pre_fields (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w)
    (n : ℕ) (F : AuthNatFuels) :
    (canonAuShcrNatRC2 S b hw n F).pre.tPre = F.shcrTDP + 5 ∧
    (canonAuShcrNatRC2 S b hw n F).pre.tSuf = 15 + (2 + 2 * F.shcrTSP) ∧
    (canonAuShcrNatRC2 S b hw n F).pre.xMax = F.shcrXP := by
  dsimp only [canonAuShcrNatRC2, natRC2]; exact natPrePC_fields _ _ _ _ _ _ _ _ _ _ _ 3

private theorem canonAuShcrNatRC2_post_fields (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w)
    (n : ℕ) (F : AuthNatFuels) :
    (canonAuShcrNatRC2 S b hw n F).post.tPre = F.shcrTDO + 5 ∧
    (canonAuShcrNatRC2 S b hw n F).post.tSuf = 7 + (2 + 2 * F.shcrTSO) ∧
    (canonAuShcrNatRC2 S b hw n F).post.xMax = F.shcrXO := by
  dsimp only [canonAuShcrNatRC2, natRC2]; exact natHandlePC_fields _ _ _ _ _ _ _ _ _ _ 3

section OpaqueSplitNums
attribute [local irreducible] canonAuthSplitNums shcrOffArmCost

/-- Uniform `∀ S b w n nQ` `35 * costAtS + shcrOffArmCost ≤ auShcrKind1TB` closer. -/
theorem canonAuShcrR2_kind1_tB_le (S : Setup) (b : QueryBudget) {w n nQ tS : ℕ}
    (hw : 64 ≤ w) (hnQ : nQ ≤ min n (2 ^ 20)) (htS : 2 * tS ≤ 369977)
    (st : (canonAuShcrR2 S b w (auShcr_hw0 hw)).σ.denote) (t : AuthQuery S)
    (hk : authQueryKind t = 1) :
    let hw0 := auShcr_hw0 hw; let R := canonAuShcrR2 S b w hw0; let Fk := AuthKindFuels.ofBudget S b
    35 * costAtS R.handlePre (.cons st (.cons ((authCodec S).qenc t) .nil)) +
      shcrOffArmCost w Fk.K_cap (nQ / 9) (nQ / 9) ≤ auShcrKind1TB S b n R.handlePre.cost tS ∧
    35 * costAtS R.handlePost (.cons st (.cons ((authCodec S).qenc t) .nil)) +
      shcrOffArmCost w Fk.K_cap (nQ / 9) (nQ / 9) ≤ auShcrKind1TB S b n R.handlePost.cost tS := by
  have hnQ20 : nQ ≤ 2 ^ 20 := hnQ.trans (Nat.min_le_right _ _)
  have hArm := shcrOffArmCost_ofBudget_pow20_le S b hw hnQ20
  have hXP : shcrOffArmCost w (AuthKindFuels.ofBudget S b).K_cap (nQ / 9) (nQ / 9) ≤
      4000000000 * (b.q_total + 1) + 150 * (n + 1) := by
    have := bits_K_cap_le_three_q_succ S b; generalize bits (AuthKindFuels.ofBudget S b).K_cap = bCap at hArm this; omega
  have hIneq := kind1_core_ineq_arith _ _ _ n tS hArm (shcr_cOff_ge_bits S b) htS
  obtain ⟨hcPre, hcPost⟩ := canonAuShcrR2_costAtS_kind1_le S b w (auShcr_hw0 hw) st t hk
  refine ⟨le_min (Nat.add_le_add (Nat.mul_le_mul_left 35 (costAtS_le_cost _ _)) hXP)
      ((Nat.add_le_add (Nat.mul_le_mul_left 35 hcPre) le_rfl).trans hIneq),
    le_min (Nat.add_le_add (Nat.mul_le_mul_left 35 (costAtS_le_cost _ _)) hXP)
      ((Nat.add_le_add (Nat.mul_le_mul_left 35 hcPost) le_rfl).trans hIneq)⟩

/-- Heap step `auShcrDelta S b n 1` closer at `auShcrKind1TB`. -/
theorem auShcrKind1TB_add_tD_le_delta1 (S : Setup) (b : QueryBudget) (n hCost tS : ℕ) :
    (canonAuthHeadlineFuels S b n).shcrTDP + auShcrKind1TB S b n hCost tS + 2 ≤ auShcrDelta S b n 1 ∧
    (canonAuthHeadlineFuels S b n).shcrTDO + auShcrKind1TB S b n hCost tS ≤ auShcrDelta S b n 1 := by
  dsimp only [canonAuthHeadlineFuels, canonAuthNatFuels, auShcrDelta, pqCanonDelta, auShcrKind1TB]
  exact kind1_delta_arith (canonAuthSplitNums S b).shcr.cOff b.q_total n hCost tS

attribute [local irreducible] canonAuShcrNatRC2 in
/-- Exact `stepFuel` closer for `auShcrArm2T` on kind-1 (`handlePre` and `handlePost`). -/
theorem auShcr_stepFuel_kind1_ge (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n tS : ℕ)
    (htS : 2 * tS ≤ 369977) (t : AuthQuery S) (hk1 : (shcrWire (authGame S)).game.kind t = 1) :
    let hw0 := auShcr_hw0 hw; let R := canonAuShcrR2 S b w hw0
    let F' := { canonAuthHeadlineFuels S b n with shcrTSP := tS, shcrTSO := tS }
    let rc' := canonAuShcrNatRC2 S b hw n F'; let T := auShcrArm2T S b hw n
    rc'.pre.tPre + auShcrKind1TB S b n R.handlePre.cost tS + rc'.pre.tSuf + 1 ≤
      stepFuel w T.tPre T.tPreK (shcrWire (authGame S)).game t ∧
    rc'.post.tPre + auShcrKind1TB S b n R.handlePost.cost tS + rc'.post.tSuf + 1 ≤
      stepFuel w T.tPost T.tPostK (shcrWire (authGame S)).game t := by
  let hw0 := auShcr_hw0 hw; let R := canonAuShcrR2 S b w hw0
  let F := canonAuthHeadlineFuels S b n; let rc := canonAuShcrNatRC2 S b hw n F
  let F' := { F with shcrTSP := tS, shcrTSO := tS }; let rc' := canonAuShcrNatRC2 S b hw n F'
  have hTPre : (auShcrArm2T S b hw n).tPre = phaseFuel 35 rc.pre R.handlePre := rfl
  have hTPost : (auShcrArm2T S b hw n).tPost = phaseFuel 35 rc.post R.handlePost := rfl
  refine ⟨?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := canonAuShcrNatRC2_pre_fields S b hw n F
    obtain ⟨h1', h2', _⟩ := canonAuShcrNatRC2_pre_fields S b hw n F'
    change rc'.pre.tPre + auShcrKind1TB S b n R.handlePre.cost tS + rc'.pre.tSuf + 1 ≤ _
    rw [hTPre, show (auShcrArm2T S b hw n).tPreK = pqCanonKindList 10850 (authKindCounts b 0) n 280 100 6800050000
      (canonAuthSplitNums S b).shcr from rfl, stepFuel_pqCanonKindList_one (hk1 := hk1)]
    dsimp only [phaseFuel, auShcrKind1TB]; rw [h1', h2', h1, h2, h3]
    exact stepFuel_kind1_arith 15 _ _ _ _ _ _ htS le_rfl
  · obtain ⟨h1, h2, h3⟩ := canonAuShcrNatRC2_post_fields S b hw n F
    obtain ⟨h1', h2', _⟩ := canonAuShcrNatRC2_post_fields S b hw n F'
    change rc'.post.tPre + auShcrKind1TB S b n R.handlePost.cost tS + rc'.post.tSuf + 1 ≤ _
    rw [hTPost, show (auShcrArm2T S b hw n).tPostK = pqCanonKindList 10850 (authKindCounts b 0) n 280 100 6800050000
      (canonAuthSplitNums S b).shcr from rfl, stepFuel_pqCanonKindList_one (hk1 := hk1)]
    dsimp only [phaseFuel, auShcrKind1TB]; rw [h1', h2', h1, h2, h3]
    exact stepFuel_kind1_arith 7 _ _ _ _ _ _ htS (by decide)

end OpaqueSplitNums
end OpaqueCompileInfra
end UniformKind1Closers

/-! ## 4. Kind-0 (`authQueryKind t = 0`) Additive `costAtS` Overhead & Online Cost Bounds -/

private def isCanonTightTag : AuthPTag → Bool
  | .inl .x25519 | .inl .x25519Base | .inl .isCanonical | .inl .pow8
  | .inl .sigPkGen | .inl .kemKeyGen | .inl .kemEncaps | .inl .kemDecaps => true
  | .inl (.sigSign m) | .inl (.sigVerify m) => decide (m = tightWidths.sig)
  | .inl (.hkdfDerive96 _) => false
  | .inr .rootCreateChain | .inr .chainKdfSeed | .inr .chainKdfNext => true
  | .inr (.deriveMsgKeys s) => decide (s = tightWidths.dmk)
  | .inr (.spqrInitSend p c) => decide (p = tightWidths.spqrP ∧ c = tightWidths.spqrC)
  | .inr (.spqrInitRecv p c) => decide (p = tightWidths.spqrP ∧ c = tightWidths.spqrRecvC)
  | .inr (.aeadEnc a m c) => decide (a = tightWidths.encA ∧ m = tightWidths.encM ∧ c = tightWidths.encC)
  | .inr (.aeadDec a c m) => decide (a = tightWidths.decA ∧ c = tightWidths.decC ∧ m = tightWidths.decM)

private def nonCanonOverhead (g : AuthPTag) : ℕ := if isCanonTightTag g then 0 else 2 ^ 18

private theorem queries_nonCanon_zero_of_tight :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps pqAuthPrimIface Γ t),
      compQPred isCanonTightTag c = true → c.queries nonCanonOverhead (fun _ => 0) = 0 := by
  intro Γ t c; induction c <;> simp_all [compQPred, Comp.queries, nonCanonOverhead]

private def symbolicNonCanonQueries :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}, Comp pqAtomicOps pqAuthPrimIface Γ t → Option ℕ
  | _, _, .ret _ | _, _, .sample _ _ => some 0
  | _, _, .query g _ => some (nonCanonOverhead g)
  | _, _, .bind c k => do let nc ← symbolicNonCanonQueries c; let nk ← symbolicNonCanonQueries k; pure (nc + nk)
  | _, _, .ite _ c d | _, _, .caseOpt _ c d | _, _, .caseSum _ c d => do
      let nc ← symbolicNonCanonQueries c; let nd ← symbolicNonCanonQueries d; pure (max nc nd)
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b
  | _, _, .mapM _ _ b | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b =>
      if compQPred isCanonTightTag b then some 0 else none

private theorem symbolicNonCanonQueries_of_noQ :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps pqAuthPrimIface Γ t),
      compQPred (fun _ => false) c = true → symbolicNonCanonQueries c = some 0 := by
  intro Γ t c; induction c with
  | ret _ | sample _ _ => intro _; rfl
  | query _ _ => intro h; nomatch h
  | bind c k ihc ihk | ite _ c k ihc ihk | caseOpt _ c k ihc ihk | caseSum _ c k ihc ihk =>
    intro h; simp only [compQPred, Bool.and_eq_true] at h
    simp only [symbolicNonCanonQueries, ihc h.1, ihk h.2]; rfl
  | iter _ _ b _ | findM _ _ b _ | anyM _ _ b _ | mapM _ _ b _ | consumeFirstM _ _ b _ _ | foldM _ _ _ b _ =>
    intro h; simp only [symbolicNonCanonQueries, compQPred_mono (fun _ hx => Bool.false_ne_true hx |>.elim) b h, ↓reduceIte]

private theorem symbolicNonCanonQueries_eq :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps pqAuthPrimIface Γ t) {n : ℕ},
      symbolicNonCanonQueries c = some n → c.queries nonCanonOverhead (fun _ => 0) = n := by
  intro Γ t c; induction c with
  | ret _ | sample _ _ | query _ _ => intro _ h; cases h; rfl
  | bind c k ihc ihk | ite _ c k ihc ihk | caseOpt _ c k ihc ihk | caseSum _ c k ihc ihk =>
    intro n h; dsimp only [symbolicNonCanonQueries] at h
    rcases hc : symbolicNonCanonQueries c with _ | nc <;> rw [hc] at h; · nomatch h
    rcases hk : symbolicNonCanonQueries k with _ | nk <;> rw [hk] at h; · nomatch h
    cases Option.some.inj h; simp only [Comp.queries, ihc hc, ihk hk]
  | iter _ _ b _ | findM _ _ b _ | anyM _ _ b _ | mapM _ _ b _ | consumeFirstM _ _ b _ _ | foldM _ _ _ b _ =>
    intro n h; dsimp only [symbolicNonCanonQueries] at h
    cases hb : compQPred isCanonTightTag b <;> rw [hb] at h; · nomatch h
    cases Option.some.inj h; simp only [Comp.queries, queries_nonCanon_zero_of_tight b hb, Nat.mul_zero]

private theorem symbolicNonCanonQueries_compRename :
    ∀ {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (ξ : ∀ {a}, Var Γ a → Var Δ a) (c : Comp pqAtomicOps pqAuthPrimIface Γ t),
      symbolicNonCanonQueries (compRename ξ c) = symbolicNonCanonQueries c := by
  intro Γ Δ t ξ c; induction c generalizing Δ <;>
    simp_all [compRename, symbolicNonCanonQueries, compQPred_compRename]

private theorem mapQueryComp_costAtS_le_add_queries {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {Rng : I.Tag → Prop} (δ : I.Tag → ℕ)
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag), Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    (hpure : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag) (e : Expr pqAtomicOps Γ (I.dom g)) (ρ : Env Γ), (fQ g e).pureEval? ρ = none)
    (hfQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag), Rng g → ∀ (e : Expr pqAtomicOps Γ (I.dom g)), (fQ g e).cost ≤ (Comp.query g e).cost + δ g) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t),
      QueriesIn Rng c → ∀ (ρ : Env Γ), costAtS (mapQueryComp (fun g e => fQ g e) c) ρ ≤ costAtS c ρ + c.queries δ (fun _ => 0)
  | _, _, .ret _, _, _ | _, _, .sample _ _, _, _ => by simp only [mapQueryComp, costAtS, Comp.queries, Nat.add_zero]; exact le_rfl
  | _, _, .query g e, hg, ρ => (costAtS_le_cost (fQ g e) ρ).trans (hfQ g hg e)
  | _, _, .bind c k, h, ρ => by
      have hc := mapQueryComp_costAtS_le_add_queries δ fQ hpure hfQ c h.1 ρ
      dsimp only [mapQueryComp, costAtS, Comp.queries]; rw [mapQueryComp_pureEval? fQ hpure c ρ]
      rcases c.pureEval? ρ with _ | x <;> dsimp only
      · have := mapQueryComp_cost_le_add_queries δ fQ hfQ k h.2; omega
      · have := mapQueryComp_costAtS_le_add_queries δ fQ hpure hfQ k h.2 (.cons x ρ); omega
  | _, _, .ite _ c d, h, ρ => by
      simp only [mapQueryComp, costAtS, Comp.queries]; split
      · have := mapQueryComp_costAtS_le_add_queries δ fQ hpure hfQ c h.1 ρ; omega
      · have := mapQueryComp_costAtS_le_add_queries δ fQ hpure hfQ d h.2 ρ; omega
  | _, _, .caseOpt e n s, h, ρ => by
      simp only [mapQueryComp, costAtS, Comp.queries]; rcases e.eval ρ with _ | x <;> dsimp only
      · have := mapQueryComp_costAtS_le_add_queries δ fQ hpure hfQ n h.1 ρ; omega
      · have := mapQueryComp_costAtS_le_add_queries δ fQ hpure hfQ s h.2 (.cons x ρ); omega
  | _, _, .caseSum e l r, h, ρ => by
      simp only [mapQueryComp, costAtS, Comp.queries]; rcases e.eval ρ with x | y <;> dsimp only
      · have := mapQueryComp_costAtS_le_add_queries δ fQ hpure hfQ l h.1 (.cons x ρ); omega
      · have := mapQueryComp_costAtS_le_add_queries δ fQ hpure hfQ r h.2 (.cons y ρ); omega
  | _, _, .iter m e b, hb, _ => mapQueryComp_cost_le_add_queries δ fQ hfQ (.iter m e b) hb
  | _, _, .findM K l p, hp, _ => mapQueryComp_cost_le_add_queries δ fQ hfQ (.findM K l p) hp
  | _, _, .anyM K l p, hp, _ => mapQueryComp_cost_le_add_queries δ fQ hfQ (.anyM K l p) hp
  | _, _, .mapM K l p, hp, _ => mapQueryComp_cost_le_add_queries δ fQ hfQ (.mapM K l p) hp
  | _, _, .consumeFirstM K l p mk, hp, _ => mapQueryComp_cost_le_add_queries δ fQ hfQ (.consumeFirstM K l p mk) hp
  | _, _, .foldM K l z f, hf, _ => mapQueryComp_cost_le_add_queries δ fQ hfQ (.foldM K l z f) hf

private theorem cost_canonAuthPTagQuery_nonCanon {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {Γ : List (Ty pqAtomicSig)}
    (inj : ∀ (t : AuthPTag), Expr pqAtomicOps Γ t.dom → Comp pqAtomicOps I Γ t.cod)
    (hinj : ∀ t e, (inj t e).cost = e.cost + t.qCost) (t : AuthPTag) (ht : AuthPTagMax 32768 t)
    (e : Expr pqAtomicOps Γ t.dom) :
    (canonAuthPTagQuery tightWidths inj t e).cost ≤ (e.cost + t.qCost) + nonCanonOverhead t := by
  refine (AutoPqCanonMiscRen.cost_canonAuthPTagQuery_overhead tightWidths inj hinj t e).trans ?_
  have hTW : tightWidths.sig.val = 1569 ∧ tightWidths.hkdf.val = 192 ∧ tightWidths.spqrP.val = 32 ∧
      tightWidths.spqrC.val = 8192 ∧ tightWidths.spqrRecvC.val = 8192 ∧ tightWidths.dmk.val = 32 ∧
      tightWidths.encA.val = 8318 ∧ tightWidths.encM.val = 4096 ∧ tightWidths.encC.val = 8184 ∧
      tightWidths.decA.val = 8318 ∧ tightWidths.decC.val = 8192 ∧ tightWidths.decM.val = 32 := by decide
  have hPN : ∀ a b : ℕ+, (a = b) ↔ (a.val = b.val) := fun _ _ => Subtype.ext_iff
  rcases t with t | t <;> cases t <;>
    simp only [AuthPTagMax, nonCanonOverhead, isCanonTightTag, decide_eq_true_eq,
      CanonComp.canonAuthPTag, AutoPqCanonMiscRen.canonAuthPTagOverhead,
      AutoPqCanonMiscRen.widenPBEOverhead, AuthPTag.qCost, PTag.qCost, FirstMsgPTag.qCost] at ht ⊢ <;>
    (try split_ifs) <;> (try simp only [hPN, hTW] at *) <;> omega

private theorem canonAuShcrR2_costAtS_kind0_le (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w)
    (st : (canonAuShcrR2 S b w hw).σ.denote) (t : AuthQuery S) (hk : authQueryKind t = 0) :
    costAtS (canonAuShcrR2 S b w hw).handlePre (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤
      (canonAuthSplitNums S b).shcr.cOn + 1572864 ∧
    costAtS (canonAuShcrR2 S b w hw).handlePost (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤
      (canonAuthSplitNums S b).shcr.cOn + 1572864 := by
  let F := AuthKindFuels.ofBudget S b; let st' : shcrStBothTy.denote := st; let qv : (authCodec S).Q.denote := (authCodec S).qenc t
  have hCanon : ∀ {Γ : List (Ty pqAtomicSig)} {u : Ty pqAtomicSig} (c : Comp pqAtomicOps pqAuthPrimIface Γ u)
      (hM : QueriesIn (AuthPTagMax 32768) c) (ρ : Env Γ),
      costAtS (canonAuthPrimC tightWidths c) ρ ≤ costAtS c ρ + c.queries nonCanonOverhead (fun _ => 0) := by
    intro Γ u c hM ρ; unfold canonAuthPrimC
    exact mapQueryComp_costAtS_le_add_queries nonCanonOverhead
      (fun g e => canonAuthPTagQuery tightWidths (fun t' e' => .query (I := pqAuthPrimIface) t' e') g e)
      (fun g e ρ' => pureEval?_canonAuthPTagQuery tightWidths (fun t' e' => .query (I := pqAuthPrimIface) t' e') (fun _ _ _ => rfl) g e ρ')
      (fun g hg e => cost_canonAuthPTagQuery_nonCanon (fun t' e' => .query (I := pqAuthPrimIface) t' e') (fun _ _ => rfl) g hg e) c hM ρ
  have hRo := symbolicNonCanonQueries_of_noQ
    (roBaseShadowArmC aiAuthPrim F.K_cap (.pair (.fst (.fst .v1)) (.snd .v1)) .v0 (Γ := [PB 192, shcrStBothTy, (authCodec S).Q])) rfl
  have hRt := symbolicNonCanonQueries_of_noQ
    (roRootBaseShadowArmC aiAuthPrim F.K_cap (.pair (.fst (.fst .v1)) (.snd .v1)) .v0 (Γ := [.prod (PB 32) (PB 32), shcrStBothTy, (authCodec S).Q])) rfl
  have hS3 := symbolicNonCanonQueries_of_noQ
    (syncShcrShadowRespC F.K_cap .v0 (.snd .v3) (Γ := [embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.SCS,
      .opt (.prod (PB 1568) (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.pauseTy)),
      authSendQAtomicTy, shcrStBothTy, (authCodec S).Q])) rfl
  have hQPre : (shcrKindHandlePreC S F).queries nonCanonOverhead (fun _ => 0) ≤ 1572864 := by
    have h : symbolicNonCanonQueries (shcrKindHandlePreC S F) = some 786432 := by
      dsimp only [shcrKindHandlePreC, dispatchAuthQ, liftAuthPrim1, shcrBaseArmC]
      simp only [symbolicNonCanonQueries, symbolicNonCanonQueries_compRename, hRo, hRt, hS3]; rfl
    rw [symbolicNonCanonQueries_eq _ h]; decide
  have hQPost : (shcrKindHandlePostC S F).queries nonCanonOverhead (fun _ => 0) ≤ 1572864 := by
    have h : symbolicNonCanonQueries (shcrKindHandlePostC S F) = some 524288 := by
      dsimp only [shcrKindHandlePostC, dispatchAuthQ, liftAuthPrim1, shcrBaseArmC]
      simp only [symbolicNonCanonQueries, symbolicNonCanonQueries_compRename, hRo, hRt]; rfl
    rw [symbolicNonCanonQueries_eq _ h]; decide
  constructor
  · change costAtS (reSampC (pqBaseSampFn w hw) (canonAuthPrimC tightWidths (shcrKindHandlePreC S F))) (.cons st' (.cons qv .nil)) ≤ _
    rw [costAtS_reSampC]
    exact (hCanon _ (shcrAH_max32768 S b).handlePre _).trans
      (Nat.add_le_add ((shcrAuth1KeyKindProgH_splitCert S b).pre_on_le st t hk) hQPre)
  · change costAtS (reSampC (pqBaseSampFn w hw) (canonAuthPrimC tightWidths (shcrKindHandlePostC S F))) (.cons st' (.cons qv .nil)) ≤ _
    rw [costAtS_reSampC]
    exact (hCanon _ (shcrAH_max32768 S b).handlePost _).trans
      (Nat.add_le_add ((shcrAuth1KeyKindProgH_splitCert S b).post_on_le st t hk) hQPost)

/-! ### Linear Bounds on `shcrPreOnlineCost` & `shcrPostOnlineCost` (`64 ≤ w ≤ 192`, `nQ ≤ 2 ^ 20`) -/

private theorem auAuthPrimCapG_eq_shcrAuPTagCapG (cap : ℕ) : auAuthPrimCapG cap = shcrAuPTagCapG cap := by
  funext g; rcases g with g | g <;> cases g <;> rfl

private theorem bits_eq_of_bounds {n k : ℕ} (h1 : 2 ^ (k - 1) ≤ n) (h2 : n < 2 ^ k) : bits n = k := by
  have hpos : 0 < 2 ^ (k - 1) := Nat.two_pow_pos _
  have := Nat.le_log_of_pow_le (by decide) h1; have := Nat.log_lt_of_lt_pow (by omega) h2; unfold bits; omega

private theorem syncRoBothCost_pow20_le {w cap lRo lRt : ℕ} (hw64 : 64 ≤ w) (hRo : lRo ≤ 116508) (hRt : lRt ≤ 116508) :
    syncRoBothCost w cap lRo lRt ≤ 49231830 * bits cap + 8227593 := by
  have hdRo : lRo / w ≤ 1820 := ((Nat.div_le_div_right hRo).trans (Nat.div_le_div_left hw64 (by norm_num))).trans (by norm_num)
  have hdRt : lRt / w ≤ 1820 := ((Nat.div_le_div_right hRt).trans (Nat.div_le_div_left hw64 (by norm_num))).trans (by norm_num)
  simp only [syncRoBothCost, avlSearch192Cost, avlSearchPair32Cost, avlHeightCap]
  generalize bits cap = b; have h1 := Nat.mul_le_mul_left b hRo; have h2 := Nat.mul_le_mul_left b hRt
  have h3 := Nat.mul_le_mul_left b hdRt; ring_nf at h1 h2 h3 ⊢; omega

private theorem shcrBaseOnlineCosts_le {w : ℕ} (hw192 : w ≤ 192) :
    initPrin1KeyCost w (2 ^ 17) ≤ 9000000 ∧ registerCost w (2 ^ 17) (2 ^ 17) ≤ 25000000 ∧
      shcrGenSpkCost w 29127 32 (shcrAuPTagCapG authAnsCap) ≤ 75000000 := by
  refine ⟨by dsimp only [initPrin1KeyCost, sampBytes32Cost, qBits1]; omega,
    by dsimp only [registerCost, pbytesLenCost, qBits1]; omega, ?_⟩
  simp only [shcrGenSpkCost, genSpkCost, sampBytes32Cost, qBits1, shcrAuPTagCapG,
    sampRandom64Cost, pbytesConsCost, qBits3, pu32OfNatCost, shcrGenSpkTargetCost]; norm_num; omega

private theorem tryPauseCost_pow20_le {w K L : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hL : L ≤ 116508) :
    tryPauseCost w K L L L L L L 14563 (2 ^ 17) 8 ≤ 400000000 * K + 600000000 := by
  have hd1 : 14563 / w ≤ 227 := (Nat.div_le_div_left hw64 (by norm_num)).trans (by norm_num)
  have hd2 : L / w ≤ 1820 := ((Nat.div_le_div_right hL).trans (Nat.div_le_div_left hw64 (by norm_num))).trans (by norm_num)
  simp only [tryPauseCost, preCheckCost, checkSigsCost, koskBundleOkCost, resolveSigPkCost,
    findHonestCost, isAdvRegCost, isGameSpkCost, isGameOpkCost, qBits1, qBits3, pbytesConsCost,
    pbytesLenCost, pbytesEqCost]; norm_num; ring_nf
  have := Nat.mul_le_mul_left K hL; have := Nat.mul_le_mul_left K hw192
  have := Nat.mul_le_mul_left K hd1; have : max L 14563 ≤ 116508 := max_le hL (by norm_num); omega

private theorem shcrSendHCost_pow20_le {w K_on K_ro L : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hL : L ≤ 116508) :
    shcrSendHCost w K_on K_ro 14563 29127 L L L L L L (shcrAuPTagCapG authAnsCap) ≤
      90000000 * K_on + 3000000 * K_ro + 3900000000 := by
  have hb1 : bits 14564 = 14 := bits_eq_of_bounds (by norm_num) (by norm_num)
  have hb2 : bits 932067 = 20 := bits_eq_of_bounds (by norm_num) (by norm_num)
  have hbL : bits L ≤ 17 := (bits_mono hL).trans (le_of_eq (bits_eq_of_bounds (by norm_num) (by norm_num)))
  simp only [shcrSendHCost, preCheckHCost, pbytesLenCost, findHonestHCost, qBits1, shcrAuPTagCapG,
    pbytesEqCost, koskBundleOkHCost, isAdvRegCost, isGameSpkHCost, isGameOpkHCost, sampBytes32Cost,
    checkSigsHCost, resolveSigPkHCost, pbytesConsCost, qBits3, qBits2, shcrFinishSendCost, pbytesLitCost,
    buildSecretsCost, pbytesCatCost, hkdfOrRoCost, sampDrKey96Cost, rootRoCost, authAnsCap, qBitsOpt2,
    firstMsgADCost, firstMsgADLen, pbVarintCost, qBitsAead]; norm_num; simp only [hb1, hb2]
  have h0 : 32 / w = 0 := Nat.div_eq_of_lt (by omega)
  have hd1 : 14563 / w ≤ 227 := (Nat.div_le_div_left hw64 (by norm_num)).trans (by norm_num)
  have hd2 : 29127 / w ≤ 455 := (Nat.div_le_div_left hw64 (by norm_num)).trans (by norm_num)
  have hd3 : 87411 / w ≤ 1365 := (Nat.div_le_div_left hw64 (by norm_num)).trans (by norm_num)
  have hd4 : L / w ≤ 1820 := ((Nat.div_le_div_right hL).trans (Nat.div_le_div_left hw64 (by norm_num))).trans (by norm_num)
  have h1 := Nat.mul_le_mul_left K_on hw192; have h2 := Nat.mul_le_mul_left K_on hd1
  have h3 := Nat.mul_le_mul_left K_on hd2; have h4 := Nat.mul_le_mul_left K_ro hd1
  have h5 := Nat.mul_le_mul_left K_ro hd3; have h6 : max L 14563 ≤ 116508 := max_le hL (by norm_num)
  rw [h0]; ring_nf at h1 h2 h3 h4 h5 ⊢; omega

private theorem shcrAcceptCost_pow20_le {w K_on K_ro L : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hL : L ≤ 116508) :
    shcrAcceptCost w K_on K_ro 14563 29127 32 32 L L L (shcrAuPTagCapG authAnsCap) ≤
      60000000 * K_on + 3000000 * K_ro + 2600000000 := by
  have hbL : bits L ≤ 17 := (bits_mono hL).trans (le_of_eq (bits_eq_of_bounds (by norm_num) (by norm_num)))
  simp only [shcrAcceptCost, recvCost, recvGuardCost, pu32OfNatCost, pu32EqCost, pbytesLenCost,
    koskSenderOkCost, findHonestCost, qBits1, shcrAuPTagCapG, pbytesEqCost, isAdvRegCost, recvTailCost,
    kyberCheckCost, qBits2, pbytesLitCost, buildSecretsCost, pbytesCatCost, hkdfOrRoCost, sampDrKey96Cost,
    rootRoCost, sampBytes32Cost, authAnsCap, qBitsOpt2, firstMsgADCost, firstMsgADLen, pbytesConsCost,
    pbVarintCost, qBitsAead]; norm_num
  have h0 : 32 / w = 0 := Nat.div_eq_of_lt (by omega)
  have hd1 : 14563 / w ≤ 227 := (Nat.div_le_div_left hw64 (by norm_num)).trans (by norm_num)
  have hd2 : 72847 / w ≤ 1138 := (Nat.div_le_div_left hw64 (by norm_num)).trans (by norm_num)
  have h1 := Nat.mul_le_mul_left K_on hw192; have h2 := Nat.mul_le_mul_left K_on hd1
  have h3 := Nat.mul_le_mul_left K_ro hd1; have h4 := Nat.mul_le_mul_left K_ro hd2
  rw [h0]; ring_nf at h1 h2 h3 h4 ⊢; omega

private theorem shcrOnlineCosts_pow20_le {w nQ : ℕ} (F : AuthKindFuels) (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hnQ : nQ ≤ 2 ^ 20) :
    shcrPostOnlineCost w F 14563 29127 29127 (max (nQ / 9) 87411) (max (nQ / 9) 14563) 32
        (nQ / 9) (nQ / 9) (nQ / 9) (nQ / 9) (nQ / 9) (nQ / 9) (nQ / 9) (nQ / 9) (nQ / 9) (shcrAuPTagCapG authAnsCap) ≤
      90000000 * F.K_on + 3000000 * F.K_ro + 49231830 * bits F.K_cap + 3924000000 ∧
    shcrPreOnlineCost w F 14563 29127 29127 (max (nQ / 9) 87411) (max (nQ / 9) 14563) 32
        (nQ / 9) (nQ / 9) (nQ / 9) (nQ / 9) (nQ / 9) (nQ / 9) (nQ / 9) (nQ / 9) (nQ / 9) (shcrAuPTagCapG authAnsCap) ≤
      490000000 * F.K_on + 3000000 * F.K_ro + 49231830 * bits F.K_cap + 4524000000 := by
  have hL : nQ / 9 ≤ 116508 := (Nat.div_le_div_right hnQ).trans (by decide)
  obtain ⟨h1, h3, h2⟩ := shcrBaseOnlineCosts_le hw192
  have h4 := shcrSendHCost_pow20_le (K_on := F.K_on) (K_ro := F.K_ro) hw64 hw192 hL
  have h5 := shcrAcceptCost_pow20_le (K_on := F.K_on) (K_ro := F.K_ro) hw64 hw192 hL
  have hS1 := syncRoBothCost_pow20_le (cap := F.K_cap) (lRo := max (max (nQ / 9) 87411) (32 + 4 * (shcrAuPTagCapG authAnsCap (.inl .x25519) / 9) + shcrAuPTagCapG authAnsCap (.inl .kemEncaps) / 9))
    (lRt := max (max (nQ / 9) 14563) (max 32 (shcrAuPTagCapG authAnsCap (.inl .x25519) / 9))) hw64
    (by dsimp only [shcrAuPTagCapG, authAnsCap]; omega) (by dsimp only [shcrAuPTagCapG, authAnsCap]; omega)
  have hS2 := syncRoBothCost_pow20_le (cap := F.K_cap) (lRo := max (max (nQ / 9) 87411) (32 + 4 * (shcrAuPTagCapG authAnsCap (.inl .x25519) / 9) + shcrAuPTagCapG authAnsCap (.inl .kemDecaps) / 9))
    (lRt := max (max (nQ / 9) 14563) (max 32 (shcrAuPTagCapG authAnsCap (.inl .x25519) / 9))) hw64
    (by dsimp only [shcrAuPTagCapG, authAnsCap]; omega) (by dsimp only [shcrAuPTagCapG, authAnsCap]; omega)
  have hXB : shcrAuPTagCapG authAnsCap (.inl .x25519Base) = 2 ^ 17 := rfl
  have hP8 : shcrAuPTagCapG authAnsCap (.inl .pow8) = 2 ^ 17 := rfl
  have hVer : shcrAuPTagCapG authAnsCap (.inl (.sigVerify 1569)) = 8 := rfl
  have hPost : shcrPostOnlineCost w F 14563 29127 29127 (max (nQ / 9) 87411) (max (nQ / 9) 14563) 32
      (nQ / 9) (nQ / 9) (nQ / 9) (nQ / 9) (nQ / 9) (nQ / 9) (nQ / 9) (nQ / 9) (nQ / 9) (shcrAuPTagCapG authAnsCap) ≤
      90000000 * F.K_on + 3000000 * F.K_ro + 49231830 * bits F.K_cap + 3924000000 := by
    dsimp only [shcrPostOnlineCost]; rw [hXB, hP8]
    exact max_le (by omega) (max_le (by omega) (max_le (by omega) (max_le (by omega) (by omega))))
  refine ⟨hPost, ?_⟩
  have hTP := tryPauseCost_pow20_le (K := F.K_on) hw64 hw192 hL
  dsimp only [shcrPreOnlineCost]; rw [hP8, hVer]; omega

/-! ## 5. `cOn` Certificate Lower Bounds, `K_on = 0` Short-Circuit `dynX`, & Uniform Kind-0 Closers -/

/-- Exact kind-0 body budget `tB` for `Auth.shcr` (`handlePre` and `handlePost`). -/
@[expose] def auShcrKind0TB (S : Setup) (b : QueryBudget) (n hCost : ℕ) : ℕ :=
  min (35 * hCost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
    (10850 * (canonAuthSplitNums S b).shcr.cOn + 4000000000 * (authKindCounts b 0 + 1) + 158 * (n + 1) + 19977)

section COnLowerBounds

private theorem cost_bind_ge_left {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ a) (k : Comp pqAtomicOps I (a :: Γ) b) :
    c.cost ≤ (Comp.bind c k).cost := by dsimp only [Comp.cost]; omega
private theorem cost_bind_ge_right {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ a) (k : Comp pqAtomicOps I (a :: Γ) b) :
    k.cost ≤ (Comp.bind c k).cost := by dsimp only [Comp.cost]; omega
private theorem cost_bind_add_ge {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ a) (k : Comp pqAtomicOps I (a :: Γ) b) :
    c.cost + k.cost ≤ (Comp.bind c k).cost := by dsimp only [Comp.cost]; omega
private theorem cost_caseOpt_ge_none {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ (.opt a))
    (kn : Comp pqAtomicOps I Γ b) (ks : Comp pqAtomicOps I (a :: Γ) b) :
    kn.cost ≤ (Comp.caseOpt e kn ks).cost := by dsimp only [Comp.cost]; omega
private theorem cost_caseOpt_ge_some {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ (.opt a))
    (kn : Comp pqAtomicOps I Γ b) (ks : Comp pqAtomicOps I (a :: Γ) b) :
    ks.cost ≤ (Comp.caseOpt e kn ks).cost := by dsimp only [Comp.cost]; omega
private theorem cost_ite_ge_right {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {a : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ .bool) (ct cf : Comp pqAtomicOps I Γ a) :
    cf.cost ≤ (Comp.ite e ct cf).cost := by dsimp only [Comp.cost]; omega
private theorem costAtS_bind_none_ge {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ a) (k : Comp pqAtomicOps I (a :: Γ) b)
    (ρ : Env Γ) (hn : c.pureEval? ρ = none) : costAtS c ρ + k.cost ≤ costAtS (.bind c k) ρ := by
  dsimp only [costAtS]; rw [hn]; dsimp only; omega
private theorem costAtS_bind_none_right_ge {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ a) (k : Comp pqAtomicOps I (a :: Γ) b)
    (ρ : Env Γ) (hn : c.pureEval? ρ = none) : k.cost ≤ costAtS (.bind c k) ρ := by
  dsimp only [costAtS]; rw [hn]; dsimp only; omega
private theorem pureEval_bind_ret {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ a)
    (k : Comp pqAtomicOps I (a :: Γ) b) (ρ : Env Γ) : (Comp.bind (.ret e) k).pureEval? ρ = k.pureEval? (.cons (e.eval ρ) ρ) := rfl
private theorem pureEval_ite_false {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {a : Ty pqAtomicSig} (b : Expr pqAtomicOps Γ .bool) (ct cf : Comp pqAtomicOps I Γ a)
    (ρ : Env Γ) (hb : b.eval ρ = false) : (Comp.ite b ct cf).pureEval? ρ = cf.pureEval? ρ := by
  dsimp only [Comp.pureEval?]; rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte]
private theorem costAtS_ite_false_ge {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {a : Ty pqAtomicSig} (b : Expr pqAtomicOps Γ .bool) (ct cf : Comp pqAtomicOps I Γ a)
    (ρ : Env Γ) (hb : b.eval ρ = false) : costAtS cf ρ ≤ costAtS (.ite b ct cf) ρ := by
  dsimp only [costAtS]; rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
private theorem costAtS_caseOpt_some_ge {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ (.opt a))
    (kn : Comp pqAtomicOps I Γ b) (ks : Comp pqAtomicOps I (a :: Γ) b) (ρ : Env Γ) {x : a.denote}
    (he : e.eval ρ = some x) : costAtS ks (.cons x ρ) ≤ costAtS (.caseOpt e kn ks) ρ := by
  dsimp only [costAtS]; rw [he]; dsimp only; omega

private theorem syncRoHeadPair32C_cost_ge (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (rootListE : Expr pqAtomicOps Γ roRootListAtomicTy) (tblE : Expr pqAtomicOps Γ roRootAvlTy) :
    3312 * bits cap ≤ (syncRoHeadPair32C (I := pqAuthPrimIface) cap rootListE tblE).cost := by
  unfold syncRoHeadPair32C
  exact (avlInsertAtPathC_cost_ge cap _ _ _ _).trans <| (cost_caseOpt_ge_none _ _ _).trans <|
    (cost_bind_ge_right _ _).trans <| (cost_bind_ge_right _ _).trans <|
      (cost_caseOpt_ge_some _ _ _).trans (cost_bind_ge_right _ _)

private theorem syncShcrShadowRespC_cost_ge (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (scsE : Expr pqAtomicOps Γ (.prod authRespAtomicTy (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.shcrStTy)))
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy) :
    6624 * bits cap ≤ (syncShcrShadowRespC cap scsE roBothE).cost := by
  unfold syncShcrShadowRespC syncRoBothC
  refine le_trans ?_ ((cost_bind_add_ge _ _).trans <| (cost_bind_ge_right _ _).trans <| (cost_bind_ge_left _ _).trans (cost_bind_ge_right _ _))
  refine (by omega : 6624 * bits cap ≤ 3312 * bits cap + 3312 * bits cap).trans
    (Nat.add_le_add ?_ ((syncRoHeadPair32C_cost_ge cap _ _).trans (cost_bind_ge_left _ _)))
  unfold syncRoHeadB192C
  exact (avlInsertAtPathC_cost_ge cap _ _ _ _).trans <| (cost_caseOpt_ge_none _ _ _).trans <|
    (cost_bind_ge_right _ _).trans <| (cost_bind_ge_right _ _).trans <|
      (cost_caseOpt_ge_some _ _ _).trans (cost_bind_ge_right _ _)

private theorem syncRoHeadB192C_roHead_spec (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (roListE : Expr pqAtomicOps Γ roListAtomicTy) (tblE : Expr pqAtomicOps Γ roAvlTy) (ρ : Env Γ) {xRo xsRo}
    (hHead : roListE.eval ρ = xRo :: xsRo) :
    (syncRoHeadB192C (I := pqAuthPrimIface) cap roListE tblE).pureEval? ρ = none ∧
    4420 * bits cap ≤ costAtS (syncRoHeadB192C (I := pqAuthPrimIface) cap roListE tblE) ρ := by
  let ρ1 : Env (.prod roListAtomicTy roAvlTy :: Γ) := .cons (t := .prod roListAtomicTy roAvlTy) (roListE.eval ρ, tblE.eval ρ) ρ
  have hOpt : (listHeadOptE (.fst .v0)).eval ρ1 = some xRo := by
    rw [listHeadOptE_eval]; change (roListE.eval ρ).head? = some xRo; rw [hHead]; rfl
  refine ⟨by unfold syncRoHeadB192C; change Comp.pureEval? _ ρ1 = none; dsimp only [Comp.pureEval?]; rw [hOpt]; simp only [Option.bind_some, avlSearchB192C_pureEval_none, Option.bind_none], ?_⟩
  unfold syncRoHeadB192C
  refine le_trans ?_ (costAtS_bind_ret_ge _ _ _); refine le_trans ?_ (costAtS_caseOpt_some_ge _ _ _ ρ1 hOpt)
  refine le_trans ?_ (costAtS_bind_ret_ge _ _ _); refine le_trans ?_ (costAtS_bind_none_ge _ _ _ (avlSearchB192C_pureEval_none cap _ _ _))
  exact (by omega : 4420 * bits cap ≤ 1108 * bits cap + 3312 * bits cap).trans
    (Nat.add_le_add (avlSearchB192C_costAtS_ge cap _ _ _).1 ((avlInsertAtPathC_cost_ge cap _ _ _ _).trans (cost_caseOpt_ge_none _ _ _)))

private theorem syncShcrShadowRespC_costAtS_ge_of_roHead (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (scsE : Expr pqAtomicOps Γ (.prod authRespAtomicTy (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.shcrStTy)))
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy) (ρ : Env Γ) {xRo xsRo}
    (hHead : (baseRoCacheE (.fst (.snd scsE))).eval ρ = xRo :: xsRo) :
    6624 * bits cap ≤ costAtS (syncShcrShadowRespC cap scsE roBothE) ρ := by
  unfold syncShcrShadowRespC; refine le_trans ?_ (costAtS_bind_ret_ge _ _ _); refine le_trans ?_ (costAtS_bind_ge_left _ _ _)
  unfold syncRoBothC; refine le_trans ?_ (costAtS_bind_ret_ge _ _ _)
  let ρ0 : Env (.prod (.prod authRespAtomicTy (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.shcrStTy)) roBothAvlTy :: Γ) :=
    .cons ((scsE.pair roBothE).eval ρ) ρ
  let ρ1 : Env (.prod roListAtomicTy (.prod roRootListAtomicTy roBothAvlTy) :: _) :=
    .cons (((baseRoCacheE (.fst (.snd (.fst .v0)))).pair ((baseRootRoCacheE (.fst (.snd (.fst .v0)))).pair (.snd .v0))).eval ρ0) ρ0
  have hHead1 : (Expr.fst (Expr.v0 (O := pqAtomicOps))).eval ρ1 = xRo :: xsRo := by rw [← hHead]; rfl
  obtain ⟨hNone, hB192⟩ := syncRoHeadB192C_roHead_spec cap (.fst .v0) (.fst (.snd (.snd .v0))) ρ1 hHead1
  refine le_trans ?_ (costAtS_bind_none_ge _ _ ρ1 hNone)
  exact (by omega : 6624 * bits cap ≤ 4420 * bits cap + 3312 * bits cap).trans
    (Nat.add_le_add hB192 ((syncRoHeadPair32C_cost_ge cap _ _).trans (cost_bind_ge_left _ _)))

private theorem findB_pbytesEq192_cost_ge (K_ro : ℕ) {Γ : List (Ty pqAtomicSig)}
    (l : Expr pqAtomicOps Γ roListAtomicTy)
    (s : Expr pqAtomicOps (Ty.prod (PB 192) (_root_.ReductionDsl.drKeyT (ℓ := 0) (Pt := Empty)) :: Γ) (PB 192))
    (kn : Comp pqAtomicOps pqAuthPrimIface Γ (.prod (_root_.ReductionDsl.drKeyT (ℓ := 0) (Pt := Empty)) roListAtomicTy))
    (ks : Comp pqAtomicOps pqAuthPrimIface (Ty.prod (PB 192) (_root_.ReductionDsl.drKeyT (ℓ := 0) (Pt := Empty)) :: Γ)
      (.prod (_root_.ReductionDsl.drKeyT (ℓ := 0) (Pt := Empty)) roListAtomicTy)) :
    384 * K_ro ≤ (Comp.caseOpt (.findB K_ro l (aop (.pbytesEq 192 192) (.pair (.fst (.var .zero)) s))) kn ks).cost := by
  have hOp : 384 ≤ AtomicPureOp.cost 0 (.pbytesEq 192 192) := by decide
  dsimp only [Comp.cost, Expr.cost, aop, pqAtomicOps, _root_.ReductionDsl.atomicPureOps]
  have := (by omega : 384 * K_ro ≤ K_ro * 384).trans (Nat.mul_le_mul_left K_ro (by omega : 384 ≤ 1 + 1 + s.cost + 1 + AtomicPureOp.cost 0 (.pbytesEq 192 192) + 1))
  omega

private theorem shcrFinishSendKC_cost_ge (K_on K_ro : ℕ) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (st : Var Γ₁ _root_.SignalPqxdh.Security.ReductionDsl.authStateTy)
    (d : Var Γ₂ _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.pauseTy)
    (ks : Var Γ₃ (.prod (_root_.SignalPqxdh.LegacyCosted.B 32) (.prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32))))
    (sc : Var Γ₄ (.prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 1568)))
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Ext Γ₁ Δ] [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Ext Γ₂ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Ext Γ₃ Δ] [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Ext Γ₄ Δ] :
    384 * K_ro ≤ (mapComp tlAuthPrim (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsHs.shcrFinishSendKC K_on K_ro (Δ := Δ) st d ks sc)).cost := by
  unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsHs.shcrFinishSendKC
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.hkdfOrRoC _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.caseOptV _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.eFind _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.v
  simp only [↓reduceIte, Comp.letC, Comp.caseOptC, Expr.findBounded, Expr.bytesBeq, mapComp, mapExpr, mapOpExpr]
  iterate 16 refine le_trans ?_ (cost_bind_ge_right _ _)
  exact (findB_pbytesEq192_cost_ge K_ro _ _ _ _).trans ((cost_bind_ge_right _ _).trans (cost_bind_ge_left _ _))

private theorem recvTailKC_cost_ge (S : Setup) (K_on K_ro : ℕ) (opk : Bool) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (st : Var Γ₁ _root_.SignalPqxdh.Security.ReductionDsl.authStateTy)
    (x : Var Γ₂ _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.recvQTy)
    (kE : Var Γ₃ _root_.SignalPqxdh.Security.ReductionDsl.principalEntryTy)
    (bE : Var Γ₄ _root_.SignalPqxdh.Security.ReductionDsl.spkBundleEntryTy)
    (oSk? : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Δ (.opt (_root_.SignalPqxdh.LegacyCosted.B 32)))
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Ext Γ₁ Δ] [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Ext Γ₂ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Ext Γ₃ Δ] [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Ext Γ₄ Δ] :
    384 * K_ro ≤ (mapComp tlAuthPrim (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsHs.recvTailKC S K_on K_ro opk (Δ := Δ) st x kE bE oSk?)).cost := by
  unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsHs.recvTailKC
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.hkdfOrRoC _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.caseOptV _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.eFind _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.v
  simp only [↓reduceIte, Comp.letC, Comp.iteC, Comp.caseOptC, Expr.findBounded, Expr.bytesBeq, mapComp, mapExpr, mapOpExpr]
  iterate 7 refine le_trans ?_ (cost_bind_ge_right _ _)
  refine le_trans ?_ ((cost_caseOpt_ge_some _ _ _).trans <| (cost_bind_ge_right _ _).trans (cost_ite_ge_right _ _ _))
  iterate 4 refine le_trans ?_ (cost_bind_ge_right _ _)
  exact (findB_pbytesEq192_cost_ge K_ro _ _ _ _).trans ((cost_bind_ge_right _ _).trans (cost_bind_ge_left _ _))

private def dummyBundle (opk? : Option (UInt32 × Bytes)) : PreKeyBundleInput :=
  { ikB := [], spkId := 0, spkB := [], spkSig := [], opkB? := opk?, pqspkId := 0, pqspkB := [], pqspkSig := [] }

private def dummyRecvMsg (j : ℕ) (opk? : Option UInt32) : PreKeyMsg :=
  { hdr := { ikAPk := List.replicate 32 0, ekAPk := List.replicate 32 0, spkId := UInt32.ofNat j,
             opkId? := opk?, pqspkId := UInt32.ofNat j, kemCt := [] },
    ephAPk := List.replicate 32 0, pqRatchetMsg := [], aeadCt := [] }

private noncomputable def mkRoHeadSt : shcrStBothTy.denote :=
  let stZ : shcrStBothTy.denote := zeroVal shcrStBothTy rfl
  let xRo : (Ty.prod (PB 192) (_root_.ReductionDsl.drKeyT (ℓ := 0) (Pt := Empty))).denote := zeroVal _ rfl
  let baseRo := (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.baseSetRoCacheE
    (Γ := [embedTy _root_.SignalPqxdh.Security.ReductionDsl.authStateTy, roListAtomicTy]) .v0 (.var (.succ .zero))).eval
    (.cons stZ.1.1 (.cons [xRo] .nil))
  ((baseRo, stZ.1.2), stZ.2)

private noncomputable def mkPrinSt (u : ℕ) : shcrStBothTy.denote :=
  let stZ : shcrStBothTy.denote := zeroVal shcrStBothTy rfl
  let p0 : (embedTy _root_.SignalPqxdh.Security.ReductionDsl.principalEntryTy).denote := zeroVal _ rfl
  (((false, (false, ([(u, p0)], stZ.1.1.2.2.2))), stZ.1.2), stZ.2)

private theorem sendArm_costAtS_bits_ge (S : Setup) (F : AuthKindFuels) (opk : Bool) (u i : ℕ) (qv : authQueryAtomicTy.denote) :
    let vSend : authSendQAtomicTy.denote := (u, (i, (_root_.ReductionDsl.bundleV (dummyBundle (if opk then none else some (0, []))), ([], []))))
    6624 * bits F.K_cap ≤ costAtS (.bind (liftAuthPrim1
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.fst (.var .zero)) fun s =>
         _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.snd (.var (.succ .zero))) fun x => shcrSendKC S F.K_on F.K_ro opk s x)
        (.pair (.fst .v1) .v0)) (syncShcrShadowRespC F.K_cap .v0 (.snd .v2))) (.cons vSend (.cons mkRoHeadSt (.cons qv .nil))) := by
  intro vSend
  let cSend := _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (Γ := [.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.shcrStTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sendQTy]) (.fst (.var .zero)) fun s =>
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.snd (.var (.succ .zero))) fun x => shcrSendKC S F.K_on F.K_ro opk s x
  let ρ0 : Env [authSendQAtomicTy, shcrStBothTy, authQueryAtomicTy] := .cons vSend (.cons mkRoHeadSt (.cons qv .nil))
  have hPure : (liftAuthPrim1 cSend (.pair (.fst .v1) .v0)).pureEval? ρ0 =
      some ((Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.aNoneAtomicE (Γ := [])).eval .nil, mkRoHeadSt.1) := by
    unfold liftAuthPrim1; dsimp only [Comp.pureEval?, Option.bind_some]
    rw [compRename_pureEval? dropShadow0 (mapComp tlAuthPrim cSend) (.cons (mkRoHeadSt.1, vSend) .nil) _
      (fun {_} v => by cases v with | zero => rfl | succ w => nomatch w)]; cases opk <;> rfl
  change 6624 * bits F.K_cap ≤ costAtS (.bind (liftAuthPrim1 cSend (.pair (.fst .v1) .v0)) (syncShcrShadowRespC F.K_cap .v0 (.snd .v2))) ρ0
  dsimp only [costAtS]; rw [hPure]; dsimp only
  have := syncShcrShadowRespC_costAtS_ge_of_roHead F.K_cap .v0 (.snd .v2)
    (.cons (t := embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.SCS) ((Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.aNoneAtomicE (Γ := [])).eval .nil, mkRoHeadSt.1) ρ0)
    (xRo := zeroVal _ rfl) (xsRo := []) rfl; omega

private theorem sendArm_pureEval_none_of_pos (S : Setup) (F : AuthKindFuels) (hKon : 1 ≤ F.K_on) (opk : Bool) (qv : authQueryAtomicTy.denote) :
    let vSend : authSendQAtomicTy.denote := (0, (0, (_root_.ReductionDsl.bundleV (dummyBundle (if opk then some (0, []) else none)), ([], []))))
    384 * F.K_ro + 6624 * bits F.K_cap ≤ costAtS (.bind (liftAuthPrim1
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.fst (.var .zero)) fun s =>
         _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.snd (.var (.succ .zero))) fun x => shcrSendKC S F.K_on F.K_ro opk s x)
        (.pair (.fst .v1) .v0)) (syncShcrShadowRespC F.K_cap .v0 (.snd .v2))) (.cons vSend (.cons (mkPrinSt 0) (.cons qv .nil))) := by
  intro vSend; obtain ⟨k, hkEq⟩ : ∃ k, F.K_on = k + 1 := ⟨F.K_on - 1, by omega⟩
  let stU := mkPrinSt 0
  let cSend := _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (Γ := [.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.shcrStTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sendQTy]) (.fst (.var .zero)) fun s =>
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.snd (.var (.succ .zero))) fun x => shcrSendKC S F.K_on F.K_ro opk s x
  let ρ0 : Env [authSendQAtomicTy, shcrStBothTy, authQueryAtomicTy] := .cons vSend (.cons stU (.cons qv .nil))
  have hPreNone : ∀ (ρP : Env (Computational.Proofs.SignalPqxdh.AtomicLift.embedCtx
      [_root_.SignalPqxdh.Security.ReductionDsl.authStateTy, _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sendQTy,
       _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.shcrStTy,
       .prod _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.shcrStTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sendQTy])),
      ρP = .cons stU.1.1 (.cons vSend (.cons stU.1 (.cons (stU.1, vSend) .nil))) →
      (mapComp tlAuthPrim (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.preCheckHC S F.K_on opk .vz .vz
        (Γ₁ := [_root_.SignalPqxdh.Security.ReductionDsl.authStateTy, _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sendQTy,
                _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.shcrStTy, .prod _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.shcrStTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sendQTy])
        (Γ₂ := [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sendQTy, _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.shcrStTy,
                .prod _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.shcrStTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sendQTy]))).pureEval? ρP = none := by
    intro ρP hρP; subst hρP; rw [hkEq]; cases opk <;> rfl
  have hNoneLift : (liftAuthPrim1 cSend (.pair (.fst .v1) .v0)).pureEval? ρ0 = none := by
    unfold liftAuthPrim1; dsimp only [Comp.pureEval?, Option.bind_some]
    rw [compRename_pureEval? dropShadow0 (mapComp tlAuthPrim cSend) (.cons (stU.1, vSend) .nil) _
      (fun {_} v => by cases v with | zero => rfl | succ w => nomatch w)]; dsimp only [cSend]; rw [hkEq]; cases opk <;> rfl
  change 384 * F.K_ro + 6624 * bits F.K_cap ≤ costAtS (.bind (liftAuthPrim1 cSend (.pair (.fst .v1) .v0)) (syncShcrShadowRespC F.K_cap .v0 (.snd .v2))) ρ0
  refine le_trans (Nat.add_le_add ?_ (syncShcrShadowRespC_cost_ge F.K_cap _ _)) (costAtS_bind_none_ge _ _ ρ0 hNoneLift)
  unfold liftAuthPrim1; refine le_trans ?_ (costAtS_bind_ret_ge _ _ _)
  rw [compRename_costAtS dropShadow0 (mapComp tlAuthPrim cSend) (.cons (stU.1, vSend) .nil) _
    (fun {_} v => by cases v with | zero => rfl | succ w => nomatch w)]
  dsimp only [cSend, shcrSendKC, Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsHsH.shcrSendKC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.caseOptV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV, Comp.letC, Comp.iteC, Comp.caseOptC, mapComp]
  refine le_trans ?_ (costAtS_bind_ret_ge _ _ _); refine le_trans ?_ (costAtS_bind_ret_ge _ _ _)
  refine le_trans ?_ (costAtS_ite_false_ge _ _ _ _ (by cases opk <;> rfl))
  refine le_trans ?_ (costAtS_bind_ret_ge _ _ _); refine le_trans ?_ (costAtS_bind_none_right_ge _ _ _ (hPreNone _ rfl))
  refine le_trans ?_ (cost_caseOpt_ge_some _ _ _)
  iterate 6 refine le_trans ?_ (cost_bind_ge_right _ _)
  refine le_trans ?_ (cost_ite_ge_right _ _ _); refine le_trans ?_ (cost_bind_ge_right _ _)
  refine le_trans ?_ (cost_caseOpt_ge_some _ _ _); refine le_trans ?_ (cost_bind_ge_right _ _)
  refine le_trans ?_ (cost_bind_ge_left _ _); exact shcrFinishSendKC_cost_ge F.K_on F.K_ro _ _ _ _

private theorem recvArm_costAtS_ge (S : Setup) (F : AuthKindFuels) (opk : Bool) (qv : authQueryAtomicTy.denote) :
    let st0 : shcrStBothTy.denote := zeroVal shcrStBothTy rfl
    let vRecv : authRecvQAtomicTy.denote := (0, (0, (0, _root_.SignalPqxdh.Costed.preKeyMsgV (dummyRecvMsg 0 (if opk then some 0 else none)))))
    384 * F.K_ro + 6624 * bits F.K_cap ≤ costAtS (.bind (liftAuthPrim1
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.fst (.var .zero)) fun s =>
         _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.snd (.var (.succ .zero))) fun x => shcrAcceptKB S F.K_on F.K_ro opk s x)
        (.pair (.fst .v1) .v0)) (syncShcrShadowRespC F.K_cap .v0 (.snd .v2))) (.cons vRecv (.cons st0 (.cons qv .nil))) := by
  intro st0 vRecv
  let cRecv := _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (Γ := [.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.shcrStTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.recvQTy]) (.fst (.var .zero)) fun s =>
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.snd (.var (.succ .zero))) fun x => shcrAcceptKB S F.K_on F.K_ro opk s x
  let ρ0 : Env [authRecvQAtomicTy, shcrStBothTy, authQueryAtomicTy] := .cons vRecv (.cons st0 (.cons qv .nil))
  have hKoskNone : ∀ {Γ Δ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} (stV : Var Γ _root_.SignalPqxdh.Security.ReductionDsl.authStateTy)
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Ext Γ Δ] (ikE : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Δ (_root_.SignalPqxdh.LegacyCosted.B 32))
      (ρL : Env (embedCtx Δ)), (mapComp tlAuthPrim (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.koskSenderOkC S F.K_on stV ikE)).pureEval? ρL = none :=
    fun _ _ _ _ => rfl
  have hRecvNone : (mapComp tlAuthPrim (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsHs.recvKB S F.K_on F.K_ro opk .vz .vz
      (Γ₁ := [_root_.SignalPqxdh.Security.ReductionDsl.authStateTy, _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.recvQTy,
              _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.shcrStTy, .prod _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.shcrStTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.recvQTy])
      (Γ₂ := [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.recvQTy, _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.shcrStTy,
              .prod _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.shcrStTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.recvQTy])
      (Δ := [_root_.SignalPqxdh.Security.ReductionDsl.authStateTy, _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.recvQTy,
              _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.shcrStTy, .prod _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.shcrStTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.recvQTy]))).pureEval?
      (.cons st0.1.1 (.cons vRecv (.cons st0.1 (.cons (st0.1, vRecv) .nil)))) = none := by
    unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsHs.recvKB
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.eAny
    dsimp only [Comp.letC, Comp.iteC, mapComp]; iterate 3 rw [pureEval_bind_ret]
    rw [pureEval_ite_false _ _ _ _ (by cases opk <;> rfl), pureEval_ite_false _ _ _ _ (by cases opk <;> cases F.K_on <;> rfl)]
    dsimp only [Comp.pureEval?]; rw [hKoskNone]; rfl
  have hLiftNone : (liftAuthPrim1 cRecv (.pair (.fst .v1) .v0)).pureEval? ρ0 = none := by
    unfold liftAuthPrim1; dsimp only [Comp.pureEval?, Option.bind_some]
    rw [compRename_pureEval? dropShadow0 (mapComp tlAuthPrim cRecv) (.cons (st0.1, vRecv) .nil) _
      (fun {_} v => by cases v with | zero => rfl | succ w => nomatch w)]
    dsimp only [cRecv, shcrAcceptKB, Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsHs.shcrAcceptKB,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.onBase, _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV, Comp.letC, mapComp, Comp.pureEval?, Option.bind_some]
    erw [hRecvNone]; rfl
  change 384 * F.K_ro + 6624 * bits F.K_cap ≤ costAtS (.bind (liftAuthPrim1 cRecv (.pair (.fst .v1) .v0)) (syncShcrShadowRespC F.K_cap .v0 (.snd .v2))) ρ0
  refine le_trans (Nat.add_le_add ?_ (syncShcrShadowRespC_cost_ge F.K_cap _ _)) (costAtS_bind_none_ge _ _ ρ0 hLiftNone)
  unfold liftAuthPrim1; refine le_trans ?_ (costAtS_bind_ret_ge _ _ _)
  rw [compRename_costAtS dropShadow0 (mapComp tlAuthPrim cRecv) (.cons (st0.1, vRecv) .nil) _
    (fun {_} v => by cases v with | zero => rfl | succ w => nomatch w)]
  dsimp only [cRecv, shcrAcceptKB, Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsHs.shcrAcceptKB,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.onBase, _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV, Comp.letC, mapComp]
  refine le_trans ?_ (costAtS_bind_ret_ge _ _ _); refine le_trans ?_ (costAtS_bind_ret_ge _ _ _)
  refine le_trans ?_ (costAtS_bind_ge_left _ _ _); refine le_trans ?_ (costAtS_bind_ge_left _ _ _)
  refine le_trans ?_ (costAtS_bind_ret_ge _ _ _)
  unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsHs.recvKB
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.caseOptV
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.eAny
  dsimp only [Comp.letC, Comp.iteC, Comp.caseOptC, mapComp]
  iterate 3 refine le_trans ?_ (costAtS_bind_ret_ge _ _ _)
  refine le_trans ?_ (costAtS_ite_false_ge _ _ _ _ (by cases opk <;> rfl))
  refine le_trans ?_ (costAtS_ite_false_ge _ _ _ _ (by cases opk <;> cases F.K_on <;> rfl))
  refine le_trans ?_ (costAtS_bind_none_right_ge _ _ _ (hKoskNone _ _ _))
  refine le_trans ?_ (cost_ite_ge_right _ _ _); refine le_trans ?_ (cost_caseOpt_ge_some _ _ _)
  refine le_trans ?_ (cost_caseOpt_ge_some _ _ _); refine le_trans ?_ (cost_bind_ge_right _ _)
  refine le_trans ?_ (cost_bind_ge_right _ _)
  cases opk
  · exact recvTailKC_cost_ge S F.K_on F.K_ro false _ _ _ _ _
  · simp only [↓reduceIte, mapComp]
    refine le_trans ?_ (cost_caseOpt_ge_some _ _ _)
    refine le_trans ?_ (cost_ite_ge_right _ _ _)
    exact recvTailKC_cost_ge S F.K_on F.K_ro true _ _ _ _ _

private theorem shcr_cOn_ge_bits_of_send (S : Setup) (b : QueryBudget)
    (hSend : Nonempty (Fin S.N_id × (Fin S.N_send_opk ⊕ Fin S.N_send_no_opk))) :
    6624 * bits (AuthKindFuels.ofBudget S b).K_cap ≤ (canonAuthSplitNums S b).shcr.cOn := by
  obtain ⟨⟨u, hi⟩⟩ := hSend; let F := AuthKindFuels.ofBudget S b
  rcases hi with i | i
  · let q : AuthQuery S := .sendOPK u i (dummyBundle none) [] []
    refine (sendArm_costAtS_bits_ge S F true u.val i.val ((authCodec S).qenc q)).trans (le_trans ?_ ((shcrAuth1KeyKindProgH_splitCert S b).post_on_le mkRoHeadSt q rfl))
    dsimp only [shcrAuth1KeyKindProgH, shcrKindHandlePostC, q]; erw [dispatchAuthQ_v1_costAtS_sendOPK_eq]; exact Nat.le_add_right _ _
  · let q : AuthQuery S := .sendNoOPK u i (dummyBundle (some (0, []))) [] []
    refine (sendArm_costAtS_bits_ge S F false u.val i.val ((authCodec S).qenc q)).trans (le_trans ?_ ((shcrAuth1KeyKindProgH_splitCert S b).post_on_le mkRoHeadSt q rfl))
    dsimp only [shcrAuth1KeyKindProgH, shcrKindHandlePostC, q]; erw [dispatchAuthQ_v1_costAtS_sendNoOPK_eq]; exact Nat.le_add_right _ _

private theorem shcr_cOn_ge_of_send_pos (S : Setup) (b : QueryBudget) (hKon : 1 ≤ (AuthKindFuels.ofBudget S b).K_on)
    (hSend : Nonempty (Fin S.N_id × (Fin S.N_send_opk ⊕ Fin S.N_send_no_opk))) :
    384 * (AuthKindFuels.ofBudget S b).K_ro + 6624 * bits (AuthKindFuels.ofBudget S b).K_cap ≤ (canonAuthSplitNums S b).shcr.cOn := by
  obtain ⟨⟨u, hi⟩⟩ := hSend; let u0 : Fin S.N_id := ⟨0, Nat.zero_lt_of_lt u.isLt⟩; let F := AuthKindFuels.ofBudget S b
  rcases hi with i | i
  · let i0 : Fin S.N_send_opk := ⟨0, Nat.zero_lt_of_lt i.isLt⟩; let q : AuthQuery S := .sendOPK u0 i0 (dummyBundle (some (0, []))) [] []
    refine (sendArm_pureEval_none_of_pos S F hKon true ((authCodec S).qenc q)).trans (le_trans ?_ ((shcrAuth1KeyKindProgH_splitCert S b).post_on_le (mkPrinSt 0) q rfl))
    dsimp only [shcrAuth1KeyKindProgH, shcrKindHandlePostC, u0, i0, q]; erw [dispatchAuthQ_v1_costAtS_sendOPK_eq]; exact Nat.le_add_right _ _
  · let i0 : Fin S.N_send_no_opk := ⟨0, Nat.zero_lt_of_lt i.isLt⟩; let q : AuthQuery S := .sendNoOPK u0 i0 (dummyBundle none) [] []
    refine (sendArm_pureEval_none_of_pos S F hKon false ((authCodec S).qenc q)).trans (le_trans ?_ ((shcrAuth1KeyKindProgH_splitCert S b).post_on_le (mkPrinSt 0) q rfl))
    dsimp only [shcrAuth1KeyKindProgH, shcrKindHandlePostC, u0, i0, q]; erw [dispatchAuthQ_v1_costAtS_sendNoOPK_eq]; exact Nat.le_add_right _ _

private theorem shcr_cOn_ge_of_recv (S : Setup) (b : QueryBudget)
    (hRecv : Nonempty (Fin S.N_id × Fin S.N_recv × (Fin S.N_opk ⊕ Fin S.N_no_opk))) :
    384 * (AuthKindFuels.ofBudget S b).K_ro + 6624 * bits (AuthKindFuels.ofBudget S b).K_cap ≤ (canonAuthSplitNums S b).shcr.cOn := by
  obtain ⟨⟨k, j, ho⟩⟩ := hRecv; let k0 : Fin S.N_id := ⟨0, Nat.zero_lt_of_lt k.isLt⟩
  let j0 : Fin S.N_recv := ⟨0, Nat.zero_lt_of_lt j.isLt⟩; let F := AuthKindFuels.ofBudget S b
  let st0 : shcrStBothTy.denote := zeroVal shcrStBothTy rfl
  rcases ho with o | l
  · let o0 : Fin S.N_opk := ⟨0, Nat.zero_lt_of_lt o.isLt⟩; let q : AuthQuery S := .recvOPK k0 j0 o0 (dummyRecvMsg 0 (some 0))
    refine (recvArm_costAtS_ge S F true ((authCodec S).qenc q)).trans (le_trans ?_ ((shcrAuth1KeyKindProgH_splitCert S b).post_on_le st0 q rfl))
    dsimp only [shcrAuth1KeyKindProgH, shcrKindHandlePostC, k0, j0, o0, q]; erw [dispatchAuthQ_v1_costAtS_recvOPK_eq]; exact Nat.le_add_right _ _
  · let l0 : Fin S.N_no_opk := ⟨0, Nat.zero_lt_of_lt l.isLt⟩; let q : AuthQuery S := .recvNoOPK k0 j0 l0 (dummyRecvMsg 0 none)
    refine (recvArm_costAtS_ge S F false ((authCodec S).qenc q)).trans (le_trans ?_ ((shcrAuth1KeyKindProgH_splitCert S b).post_on_le st0 q rfl))
    dsimp only [shcrAuth1KeyKindProgH, shcrKindHandlePostC, k0, j0, l0, q]; erw [dispatchAuthQ_v1_costAtS_recvNoOPK_eq]; exact Nat.le_add_right _ _

end COnLowerBounds

section Kon0ShortCircuitHelpers

variable {w : ℕ} (hw0 : 0 < w) (capG : AuthPTag → ℕ)
local notation "AG" => ansG hw0 capG
local notation "DS" => pqAuthBitsSiteD w hw0 capG

private theorem dynX_trL_ret_noOp_le {Γ : List (Ty lSig)} {t : Ty lSig} (e : Expr lOps Γ t)
    (ρ : Env (embedCtx Γ)) (hno : PqCanonAuthShcrDynX.legacyNoOpB e = true) (n : ℕ) :
    dynX AG DS (trL hw0 (.ret e)) ρ ≤ n := (ewL_eq_zero_of_noOp hw0 capG e hno ρ).le.trans (Nat.zero_le n)

local macro "prove_preCheck_zero_dynX " opk:term : tactic =>
  `(tactic| (
    dsimp only [Comp.letC, Comp.iteC]
    refine dynX_trL_letV_zero' hw0 capG _ _ _ le_rfl fun _ _ =>
      dynX_trL_letV_zero' hw0 capG _ _ _ le_rfl fun _ _ =>
      dynX_trL_letV_zero' hw0 capG _ _ _ le_rfl fun _ _ =>
      dynX_trL_letV_zero' hw0 capG _ _ _ (by cases $opk:term <;> exact (ewL_eq_zero_of_noOp hw0 capG _ rfl _).le) fun _ _ =>
      dynX_trL_ite_le (m := 26) (n := 0) hw0 capG _ _ _ _ le_rfl (fun _ => dynX_trL_ret_noOp_le hw0 capG _ _ rfl 0) fun _ =>
      dynX_trL_ite_zero hw0 capG _ _ _ _ (ewL_eq_zero_of_noOp hw0 capG _ rfl _).le (fun _ => dynX_trL_ret_noOp_le hw0 capG _ _ rfl 0) fun _ =>
      dynX_trL_caseOpt_zero hw0 capG _ _ _ _ (ewL_eq_zero_of_noOp hw0 capG _ rfl _).le (fun _ => dynX_trL_ret_noOp_le hw0 capG _ _ rfl 0) (fun _ h => nomatch h)))

local macro "prove_preCheck_zero_gsupp" : tactic =>
  `(tactic| (
    intro hd
    dsimp only [Comp.letC, Comp.iteC] at hd
    obtain ⟨_, _, hd⟩ := inGsuppL_letV' hw0 capG _ _ _ hd
    obtain ⟨_, _, hd⟩ := inGsuppL_letV' hw0 capG _ _ _ hd
    obtain ⟨_, _, hd⟩ := inGsuppL_letV' hw0 capG _ _ _ hd
    obtain ⟨_, _, hd⟩ := inGsuppL_letV' hw0 capG _ _ _ hd
    rcases inGsuppL_ite hw0 capG _ _ _ _ hd with ⟨_, hn⟩ | ⟨_, hd⟩; · exact inGsuppL_ret_none hw0 capG _ hn
    rcases inGsuppL_ite hw0 capG _ _ _ _ hd with ⟨_, hn⟩ | ⟨_, hd⟩; · exact inGsuppL_ret_none hw0 capG _ hn
    rcases inGsuppL_caseOpt hw0 capG _ _ _ _ hd with ⟨_, hn⟩ | ⟨_, huE, _⟩; · exact inGsuppL_ret_none hw0 capG _ hn
    exact nomatch huE))

private theorem dynX_preCheckC_zero_le (S : Setup) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty lSig)}
    (st : Var Γ₁ _root_.SignalPqxdh.Security.ReductionDsl.authStateTy) (x : Var Γ₂ _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sendQTy)
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Ext Γ₁ Δ] [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Ext Γ₂ Δ] (ρ : Env (embedCtx Δ)) :
    dynX AG DS (trL hw0 (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.preCheckC S 0 opk st x)) ρ ≤ 26 := by
  unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.preCheckC _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.caseOptV _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.eAny
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.eFind; prove_preCheck_zero_dynX opk

private theorem gsupp_preCheckC_zero_not_some (S : Setup) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty lSig)}
    (st : Var Γ₁ _root_.SignalPqxdh.Security.ReductionDsl.authStateTy) (x : Var Γ₂ _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sendQTy)
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Ext Γ₁ Δ] [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Ext Γ₂ Δ] (ρ : Env (embedCtx Δ)) {d}
    (hd0 : some d ∈ gsupp _ AG (wireEval (trL hw0 (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.preCheckC S 0 opk st x)) ρ)) : False := by
  have hd : InGsuppL hw0 capG (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.preCheckC S 0 opk st x) ρ (some d) := ⟨hd0⟩
  unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.preCheckC _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.caseOptV at hd; revert hd; prove_preCheck_zero_gsupp

private theorem dynX_preCheckHC_zero_le (S : Setup) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty lSig)}
    (st : Var Γ₁ _root_.SignalPqxdh.Security.ReductionDsl.authStateTy) (x : Var Γ₂ _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sendQTy)
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Ext Γ₁ Δ] [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Ext Γ₂ Δ] (ρ : Env (embedCtx Δ)) :
    dynX AG DS (trL hw0 (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.preCheckHC S 0 opk st x)) ρ ≤ 26 := by
  unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.preCheckHC _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.caseOptV _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.eAny
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.eFind; prove_preCheck_zero_dynX opk

private theorem gsupp_preCheckHC_zero_not_some (S : Setup) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty lSig)}
    (st : Var Γ₁ _root_.SignalPqxdh.Security.ReductionDsl.authStateTy) (x : Var Γ₂ _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sendQTy)
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Ext Γ₁ Δ] [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Ext Γ₂ Δ] (ρ : Env (embedCtx Δ)) {d}
    (hd0 : some d ∈ gsupp _ AG (wireEval (trL hw0 (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.preCheckHC S 0 opk st x)) ρ)) : False := by
  have hd : InGsuppL hw0 capG (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.preCheckHC S 0 opk st x) ρ (some d) := ⟨hd0⟩
  unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.preCheckHC _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.caseOptV at hd; revert hd; prove_preCheck_zero_gsupp

private theorem dynX_tryPauseC_zero_le (S : Setup) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty lSig)}
    (s : Var Γ₁ _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.shcrStTy) (x : Var Γ₂ _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sendQTy)
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Ext Γ₁ Δ] [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Ext Γ₂ Δ] (ρ : Env (embedCtx Δ)) :
    dynX AG DS (trL hw0 (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.tryPauseC S 0 opk s x)) ρ ≤ 26 := by
  unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.tryPauseC _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.caseOptV _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV
  dsimp only [Comp.letC, Comp.iteC, Comp.caseOptC]
  refine dynX_trL_ite_zero hw0 capG _ _ _ ρ (ewL_sendGuardE_eq_zero hw0 capG opk (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.v x) rfl ρ).le
    (fun _ => dynX_trL_ret_noOp_le hw0 capG _ _ rfl 26) fun _ =>
    dynX_trL_letV_zero' hw0 capG _ _ _ le_rfl fun _ _ =>
    dynX_trL_bind_zero_tail hw0 capG _ _ _ (dynX_preCheckC_zero_le hw0 capG S opk .vz x _) fun pc hpc =>
    dynX_trL_caseOpt_zero hw0 capG (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.v .vz) _ _ _ le_rfl
      (fun _ => dynX_trL_ret_noOp_le hw0 capG _ _ rfl 0) fun _ hdEq => by
        simp only [eval_mapExpr_v_vz] at hdEq; rw [hdEq] at hpc; exact False.elim (gsupp_preCheckC_zero_not_some hw0 capG S opk .vz x _ hpc)

private theorem dynX_shcrSendKC_zero_le (S : Setup) (K_ro : ℕ) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty lSig)}
    (s : Var Γ₁ _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.shcrStTy) (x : Var Γ₂ _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sendQTy)
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Ext Γ₁ Δ] [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Ext Γ₂ Δ] (ρ : Env (embedCtx Δ)) :
    dynX AG DS (trL hw0 (shcrSendKC S 0 K_ro opk s x)) ρ ≤ 26 := by
  unfold shcrSendKC Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsHsH.shcrSendKC
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.caseOptV
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV; dsimp only [Comp.letC, Comp.iteC]
  refine dynX_trL_ite_zero hw0 capG _ _ _ ρ (ewL_sendGuardE_eq_zero hw0 capG opk (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.v x) rfl ρ).le
    (fun _ => dynX_trL_ret_noOp_le hw0 capG _ _ rfl 26) fun _ =>
    dynX_trL_letV_zero' hw0 capG _ _ _ le_rfl fun _ _ =>
    dynX_trL_bind_zero_tail hw0 capG _ _ _ (dynX_preCheckHC_zero_le hw0 capG S opk .vz x _) fun pc hpc =>
    dynX_trL_caseOpt_zero hw0 capG (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.v .vz) _ _ _ le_rfl
      (fun _ => dynX_trL_ret_noOp_le hw0 capG _ _ rfl 0) fun _ hdEq => by
        simp only [eval_mapExpr_v_vz] at hdEq; rw [hdEq] at hpc; exact False.elim (gsupp_preCheckHC_zero_not_some hw0 capG S opk .vz x _ hpc)

private theorem shcrSendPostArm_kon0_dynX_le (S : Setup) (F : AuthKindFuels) (hKon0 : F.K_on = 0) (opk : Bool)
    {Γ : List (Ty pqAtomicSig)} (pairE : Expr pqAtomicOps Γ (.prod (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.shcrStTy) authSendQAtomicTy))
    (roE : Expr pqAtomicOps (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.SCS :: Γ) roBothAvlTy) (ρ : Env Γ)
    (hp0 : exprWork (DS).f pairE ρ = 0) (hro0 : ∀ scsOut, exprWork (DS).f roE (.cons scsOut ρ) = 0)
    {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt : ℕ} (hs : ShcrStKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt (pairE.eval ρ).1) :
    let L_roSend := max L_roKey (32 + 4 * (capG (.inl .x25519) / 9) + capG (.inl .kemEncaps) / 9)
    let L_rtSync := max L_rtKey (max 32 (capG (.inl .x25519) / 9))
    dynX AG DS (trShcr hw0 (.bind (liftAuthPrim1
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.fst (.var .zero)) fun s0 =>
         _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.snd (.var (.succ .zero))) fun x0 => shcrSendKC S F.K_on F.K_ro opk s0 x0)
        pairE) (syncShcrShadowRespC F.K_cap .v0 roE))) ρ ≤ 26 + syncRoBothCost w F.K_cap L_roSend L_rtSync := by
  intro L_roSend L_rtSync
  have hsMax := shcrSt_widen hs (Nat.le_max_left _ _) (Nat.le_max_left _ _) le_rfl (L_ro' := L_roSend) (L_rt' := L_rtSync)
  refine dynX_trShcr_bind_inGsuppShcr hw0 capG _ _ _ ?_ fun scsOut hscs0 => ?_
  · refine dynX_liftAuthPrim1_le hw0 capG _ _ _ hp0 (dynX_trL_letV_zero hw0 capG _ _ _ le_rfl (dynX_trL_letV_zero hw0 capG _ _ _ le_rfl ?_))
    rw [hKon0]; exact dynX_shcrSendKC_zero_le hw0 capG S F.K_ro opk _ _ _
  have hscsB := gsupp_shcrSendKC hw0 capG S F.K_on F.K_ro opk _ _ _ (by simp only [eval_mapExpr_v_step, eval_mapExpr_fst]; exact hsMax)
    (Nat.le_max_right _ _) ⟨(Nat.le_max_left 32 _).trans (Nat.le_max_right _ _), (Nat.le_max_right 32 _).trans (Nat.le_max_right _ _)⟩
    (inGsuppL_letV hw0 capG _ _ _ (inGsuppL_letV hw0 capG _ _ _ (gsupp_liftAuthPrim1 hw0 capG _ _ _ hscs0)))
  exact dynX_syncShcrShadowRespC_le hw0 capG F.K_cap .v0 roE _ rfl (hro0 scsOut)
    (fun hd hhd => (hscsB.base_ok.ro_ok hd (List.mem_of_head? hhd)).1)
    (fun hd hhd => ⟨(hscsB.base_ok.root_ok hd (List.mem_of_head? hhd)).1, (hscsB.base_ok.root_ok hd (List.mem_of_head? hhd)).2.1⟩)

private theorem dynX_shcrKindHandle_send_kon0_both (S : Setup) (F : AuthKindFuels) (hKon0 : F.K_on = 0)
    (s : shcrValTy × roBothAvlTy.denote) (q : AuthQuery S)
    (hSendQ : (∃ u i bu m0 m1, q = .sendOPK u i bu m0 m1) ∨ (∃ u i bu m0 m1, q = .sendNoOPK u i bu m0 m1))
    {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt : ℕ} (hs : ShcrStKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt s.1) :
    let L_roSend := max L_roKey (32 + 4 * (capG (.inl .x25519) / 9) + capG (.inl .kemEncaps) / 9)
    let L_rtSync := max L_rtKey (max 32 (capG (.inl .x25519) / 9))
    dynX AG DS (trShcr hw0 (shcrKindHandlePreC S F)) (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      52 + syncRoBothCost w F.K_cap L_roSend L_rtSync ∧
    dynX AG DS (trShcr hw0 (shcrKindHandlePostC S F)) (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      26 + syncRoBothCost w F.K_cap L_roSend L_rtSync := by
  intro L_roSend L_rtSync
  have hPreArm : ∀ (opk : Bool) (vS : authSendQAtomicTy.denote),
      dynX AG DS (trShcr hw0 (.bind (liftAuthPrim1
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.fst (.var .zero)) fun s0 =>
         _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.snd (.var (.succ .zero))) fun x0 =>
         _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.tryPauseC S F.K_on opk s0 x0) fun p =>
         .ret (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.eCaseOpt (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.v p) .noneE fun d =>
           .someE (.pair (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.buPqspkB (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.pdBu (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.v d)))
             (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.v d))))
        (.pair (.fst .v1) .v0))
        (.caseOpt .v0 (.bind (.bind (liftAuthPrim1
          (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.fst (.var .zero)) fun s0 =>
           _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.snd (.var (.succ .zero))) fun x0 => shcrSendKC S F.K_on F.K_ro opk s0 x0)
          (.pair (.fst .v2) .v1)) (syncShcrShadowRespC F.K_cap .v0 (.snd .v3))) (.ret (.inl .v0)))
          (.ret (.inr (.pair (.fst .v0) (.pair (.snd .v0) .v3)))))))
        (.cons vS (.cons s (.cons ((authCodec S).qenc q) .nil))) ≤ 52 + syncRoBothCost w F.K_cap L_roSend L_rtSync := fun opk vS => by
    rw [show 52 + syncRoBothCost w F.K_cap L_roSend L_rtSync = 26 + (26 + syncRoBothCost w F.K_cap L_roSend L_rtSync) by clear *- ; omega]
    refine dynX_trShcr_bind_le hw0 capG _ _ _ ?_ fun _ _ =>
      (dynX_caseOpt_le (m := 0) le_rfl (fun _ => dynX_trShcr_wrapRet_le hw0 capG _ _ _
          (shcrSendPostArm_kon0_dynX_le hw0 capG S F hKon0 opk (.pair (.fst .v2) .v1) (.snd .v3) _ rfl (fun _ => rfl) hs) rfl)
        (fun _ _ => (dynX_trShcr_ret_zero hw0 capG _ _ rfl).trans (Nat.zero_le _))).trans (Nat.zero_add _).le
    refine dynX_liftAuthPrim1_le hw0 capG _ _ _ rfl (dynX_trL_letV_zero hw0 capG _ _ _ le_rfl
      (dynX_trL_letV_zero hw0 capG _ _ _ le_rfl (dynX_trL_bind_zero_tail hw0 capG _ _ _ ?_ fun _ _ => (ewL_eq_zero_of_noOp hw0 capG _ rfl _).le)))
    rw [hKon0]; exact dynX_tryPauseC_zero_le hw0 capG S opk _ _ _
  constructor
  · unfold shcrKindHandlePreC
    refine dynX_dispatchAuthQ_le hw0 capG (Γ := [shcrStBothTy, authQueryAtomicTy]) (.var (.succ .zero))
      _ _ _ _ _ _ _ _ _ _ _ _ (.cons s (.cons ((authCodec S).qenc q) .nil)) rfl
      ?_ ?_ ?_ ?_ (fun vS _ => hPreArm true vS) (fun vS _ => hPreArm false vS) ?_ ?_ ?_ ?_ ?_ ?_
    all_goals (intro _ hv; rcases hSendQ with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;> nomatch hv)
  · unfold shcrKindHandlePostC
    refine dynX_dispatchAuthQ_le hw0 capG (Γ := [shcrStBothTy, authQueryAtomicTy]) (.var (.succ .zero))
      _ _ _ _ _ _ _ _ _ _ _ _ (.cons s (.cons ((authCodec S).qenc q) .nil)) rfl
      ?_ ?_ ?_ ?_
      (fun v4 _ => shcrSendPostArm_kon0_dynX_le hw0 capG S F hKon0 true (.pair (.fst .v1) .v0) (.snd .v2) _ rfl (fun _ => rfl) hs)
      (fun v5 _ => shcrSendPostArm_kon0_dynX_le hw0 capG S F hKon0 false (.pair (.fst .v1) .v0) (.snd .v2) _ rfl (fun _ => rfl) hs)
      ?_ ?_ ?_ ?_ ?_ ?_
    all_goals (intro _ hv; rcases hSendQ with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;> nomatch hv)

private theorem dynX_shcrKindHandle_nonHs_both (S : Setup) (F : AuthKindFuels) (s : shcrValTy × roBothAvlTy.denote) (q : AuthQuery S)
    (hNonHs : (∃ u, q = .initPrin u) ∨ (∃ u, q = .corruptIK u) ∨ (∃ u j, q = .genSPK u j) ∨
              (∃ u j o, q = .genOPK u j o) ∨ q = .revealDhSecrets ∨ (∃ sk, q = .registerKey sk))
    {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt Nb L_qIk L_qSpk L_qOpk L_qPqspk L_qSig L_pt L_qCt L_qPq L_qAeadCt L_ro L_rt : ℕ}
    (hs : ShcrStKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt s.1)
    (hq : AuthQParamShort Nb L_qIk L_qSpk L_qOpk L_qPqspk L_qSig L_pt L_qCt L_qPq L_qAeadCt L_ro L_rt ((authCodec S).qenc q)) :
    let B := max (initPrin1KeyCost w (capG (.inl .x25519Base)))
      (max (shcrGenSpkCost w L_kemPk Nb capG) (registerCost w (capG (.inl .x25519Base)) (capG (.inl .pow8))))
    dynX AG DS (trShcr hw0 (shcrKindHandlePreC S F)) (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤ B ∧
    dynX AG DS (trShcr hw0 (shcrKindHandlePostC S F)) (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤ B := by
  intro B; let qv : authQueryAtomicTy.denote := (authCodec S).qenc q
  have h0 : ∀ v0, dynX AG DS (trShcr hw0 (shcrBaseArmC S (fun st u => initPrin1KeyKB F st u))) (.cons v0 (.cons s (.cons qv .nil))) ≤ B :=
    fun _ => (dynX_shcrBaseArmC_le hw0 capG S (fun st u => initPrin1KeyKB F st u) _ s _ (dynX_initPrin1KeyFuelB_le hw0 capG F.K_on .vz .vz _)).trans (Nat.le_max_left _ _)
  have h1 : ∀ v1, dynX AG DS (trShcr hw0 (shcrBaseArmC S (fun st u => corruptKB F st u))) (.cons v1 (.cons s (.cons qv .nil))) ≤ B :=
    fun _ => (dynX_shcrBaseArmC_le hw0 capG S (fun st u => corruptKB F st u) _ s _ (dynX_corruptB_eq_zero hw0 capG F.K_on .vz .vz _)).trans (Nat.zero_le _)
  have h2 : ∀ v2, qv = .inr (.inr (.inl v2)) → dynX AG DS (trShcr hw0 (.bind (liftAuthPrim1
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.fst (.var .zero)) fun s0 =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.snd (.var (.succ .zero))) fun x0 =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.shcrGenSpkB S F.K_on s0 x0) (.pair (.fst .v1) .v0))
      (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v2)))))) (.cons v2 (.cons s (.cons qv .nil))) ≤ B := fun v2 hv2 => by
    have hq2 := hq; change AuthQParamShort _ _ _ _ _ _ _ _ _ _ _ _ qv at hq2; rw [hv2] at hq2
    exact (shcrGenSpkPostArm_dynX_le hw0 capG S F s qv v2 hs hq2).trans ((Nat.le_max_left _ _).trans (Nat.le_max_right _ _))
  have h3 : ∀ v3, dynX AG DS (trShcr hw0 (shcrBaseArmC S (fun st x => genOpkKB F st x))) (.cons v3 (.cons s (.cons qv .nil))) ≤ B :=
    fun _ => (dynX_shcrBaseArmC_le hw0 capG S (fun st x => genOpkKB F st x) _ s _ (dynX_genOpkB_le hw0 capG F.K_on .vz .vz _)).trans (Nat.le_max_left _ _)
  have h11 : ∀ v11, dynX AG DS (trShcr hw0 (shcrBaseArmC S (fun st sk => registerKB st sk))) (.cons v11 (.cons s (.cons qv .nil))) ≤ B :=
    fun _ => (dynX_shcrBaseArmC_le hw0 capG S (fun st sk => registerKB st sk) _ s _ (dynX_registerB_le hw0 capG .vz .vz _)).trans ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))
  constructor
  · unfold shcrKindHandlePreC
    refine dynX_dispatchAuthQ_le hw0 capG (Γ := [shcrStBothTy, authQueryAtomicTy]) (.var (.succ .zero)) _ _ _ _ _ _ _ _ _ _ _ _
      (.cons s (.cons qv .nil)) rfl (fun v0 _ => dynX_trShcr_wrapRet_le hw0 capG _ _ _ (h0 v0) rfl)
      (fun v1 _ => dynX_trShcr_wrapRet_le hw0 capG _ _ _ (h1 v1) rfl)
      (fun v2 hv2 => dynX_trShcr_wrapRet_le hw0 capG _ _ _ (h2 v2 hv2) rfl)
      (fun v3 _ => dynX_trShcr_wrapRet_le hw0 capG _ _ _ (h3 v3) rfl) ?_ ?_ ?_ ?_ ?_ ?_
      (fun _ _ => (dynX_trShcr_ret_zero hw0 capG _ _ rfl).trans (Nat.zero_le _))
      (fun v11 _ => dynX_trShcr_wrapRet_le hw0 capG _ _ _ (h11 v11) rfl)
    all_goals (intro _ hv; rcases hNonHs with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | rfl | ⟨_, rfl⟩ <;> nomatch hv)
  · unfold shcrKindHandlePostC
    refine dynX_dispatchAuthQ_le hw0 capG (Γ := [shcrStBothTy, authQueryAtomicTy]) (.var (.succ .zero)) _ _ _ _ _ _ _ _ _ _ _ _
      (.cons s (.cons qv .nil)) rfl (fun v0 _ => h0 v0) (fun v1 _ => h1 v1) h2 (fun v3 _ => h3 v3) ?_ ?_ ?_ ?_ ?_ ?_
      (fun _ _ => (dynX_trShcr_ret_zero hw0 capG _ _ rfl).trans (Nat.zero_le _)) (fun v11 _ => h11 v11)
    all_goals (intro _ hv; rcases hNonHs with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | rfl | ⟨_, rfl⟩ <;> nomatch hv)

private theorem dynX_shcrKindHandlePreC_recv_le (S : Setup) (F : AuthKindFuels) (s : shcrValTy × roBothAvlTy.denote) (q : AuthQuery S)
    (hRecvQ : (∃ k j o msg, q = .recvOPK k j o msg) ∨ (∃ k j l msg, q = .recvNoOPK k j l msg))
    {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt Nb L_qIk L_qSpk L_qOpk L_qPqspk L_qSig L_pt L_qCt L_qPq L_qAeadCt L_ro L_rt : ℕ}
    (hs : ShcrStKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt s.1)
    (hq : AuthQParamShort Nb L_qIk L_qSpk L_qOpk L_qPqspk L_qSig L_pt L_qCt L_qPq L_qAeadCt L_ro L_rt ((authCodec S).qenc q)) :
    dynX AG DS (trShcr hw0 (shcrKindHandlePreC S F)) (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      shcrPostOnlineCost w F L_ecPk L_kemPk L_kemSk L_roKey L_rtKey Nb L_qIk L_qSpk L_qOpk L_qPqspk L_qSig L_pt L_qCt L_qPq L_qAeadCt capG := by
  let qv : authQueryAtomicTy.denote := (authCodec S).qenc q; unfold shcrKindHandlePreC
  refine dynX_dispatchAuthQ_le hw0 capG (Γ := [shcrStBothTy, authQueryAtomicTy]) (.var (.succ .zero)) _ _ _ _ _ _ _ _ _ _ _ _
    (.cons s (.cons qv .nil)) rfl ?_ ?_ ?_ ?_ ?_ ?_
    (fun vR hvR => by
      change qv = _ at hvR; have hqR := hq; change AuthQParamShort _ _ _ _ _ _ _ _ _ _ _ _ qv at hqR; rw [hvR] at hqR
      exact (dynX_trShcr_wrapRet_le hw0 capG _ _ _ (shcrRecvPostArm_dynX_le hw0 capG S F true s qv vR hs hqR) rfl).trans
        ((Nat.le_max_right _ _).trans ((Nat.le_max_right _ _).trans ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _)))))
    (fun vR hvR => by
      change qv = _ at hvR; have hqR := hq; change AuthQParamShort _ _ _ _ _ _ _ _ _ _ _ _ qv at hqR; rw [hvR] at hqR
      exact (dynX_trShcr_wrapRet_le hw0 capG _ _ _ (shcrRecvPostArm_dynX_le hw0 capG S F false s qv vR hs hqR) rfl).trans
        ((Nat.le_max_right _ _).trans ((Nat.le_max_right _ _).trans ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _)))))
    ?_ ?_ ?_ ?_
  all_goals (intro _ hv; rcases hRecvQ with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> nomatch hv)

end Kon0ShortCircuitHelpers

private theorem auShcrRoCost_bitsEC {w : ℕ} (hw : 64 ≤ w) :
    ShcrBitsEC hw (auAuthPrimCapG authAnsCap) (pqECNatAuthPrimG w (auShcr_hw0 hw) authAnsCap) where
  samp_le s x := (pqECNatReSampG_sampX (B := pqAuthPrimAnsBridge) w (auShcr_hw0 hw) (pqBaseSampFn w (auShcr_hw0 hw))
    (rfl : (reSampI pqAuthPrimIface (pqBaseSampFn w (auShcr_hw0 hw))).smp = pqSampR w (auShcr_hw0 hw))
    (pqAuthPrimQuerySer (auShcr_hw0 hw)) (auAuthPrimCapG authAnsCap) s x).le
  query_le g x := pqECNatReSampG_queryX_bits_le (B := pqAuthPrimAnsBridge) w (auShcr_hw0 hw) (pqBaseSampFn w (auShcr_hw0 hw))
    (rfl : (reSampI pqAuthPrimIface (pqBaseSampFn w (auShcr_hw0 hw))).smp = pqSampR w (auShcr_hw0 hw))
    (pqAuthPrimQuerySer (auShcr_hw0 hw)) (auAuthPrimCapG authAnsCap) g x

private theorem exactX_canonAuShcrR2_both_le_dynX (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w)
    (st : (canonAuShcrR2 S b w (auShcr_hw0 hw)).σ.denote) (t : AuthQuery S) :
    exactX (I := kiPrJ w (auShcr_hw0 hw)) (auShcrAns w (auShcr_hw0 hw)) (pqAuthEMF w)
        (pqECNatAuthPrimG w (auShcr_hw0 hw) authAnsCap) (canonAuShcrR2 S b w (auShcr_hw0 hw)).handlePre (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤
      dynX (ansG (shcr_hw0 hw) (shcrAuPTagCapG authAnsCap)) (pqAuthBitsSiteD w (shcr_hw0 hw) (shcrAuPTagCapG authAnsCap))
        (trShcr (shcr_hw0 hw) (shcrKindHandlePreC S (AuthKindFuels.ofBudget S b))) (.cons st (.cons ((authCodec S).qenc t) .nil)) ∧
    exactX (I := kiPrJ w (auShcr_hw0 hw)) (auShcrAns w (auShcr_hw0 hw)) (pqAuthEMF w)
        (pqECNatAuthPrimG w (auShcr_hw0 hw) authAnsCap) (canonAuShcrR2 S b w (auShcr_hw0 hw)).handlePost (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤
      dynX (ansG (shcr_hw0 hw) (shcrAuPTagCapG authAnsCap)) (pqAuthBitsSiteD w (shcr_hw0 hw) (shcrAuPTagCapG authAnsCap))
        (trShcr (shcr_hw0 hw) (shcrKindHandlePostC S (AuthKindFuels.ofBudget S b))) (.cons st (.cons ((authCodec S).qenc t) .nil)) := by
  have hCap := auAuthPrimCapG_eq_shcrAuPTagCapG authAnsCap
  have hOps := redOps2_of_redOps2B (O := pqAtomicOps) pqAuthMFOpB (canonAuShcrR2 S b w (shcr_hw0 hw)) (canonAuShcrR2_pqAuthMFOpB S b (shcr_hw0 hw))
  constructor
  · have h := exactX_le_bitsDynX_ec hw (auAuthPrimCapG authAnsCap) _ (auShcrRoCost_bitsEC hw).samp_le (auShcrRoCost_bitsEC hw).query_le _ hOps.handlePre (.cons st (.cons ((authCodec S).qenc t) .nil))
    rw [hCap] at h; exact h
  · have h := exactX_le_bitsDynX_ec hw (auAuthPrimCapG authAnsCap) _ (auShcrRoCost_bitsEC hw).samp_le (auShcrRoCost_bitsEC hw).query_le _ hOps.handlePost (.cons st (.cons ((authCodec S).qenc t) .nil))
    rw [hCap] at h; exact h

private theorem stepFuel_kind0_arith (cSuf cOn mOn qTot n hCost rio : ℕ) (hcSuf : cSuf ≤ 15) :
    ((70 * (n + 1) + 30000) + 5) + min (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1)))
        (10850 * cOn + 4000000000 * (mOn + 1) + 158 * (n + 1) + 19977) + (cSuf + (2 + 2 * (26 * (n + 1) + 3400000000))) + 1 ≤
    min (((70 * (n + 1) + 30000) + 5) + (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1))) +
          (cSuf + (2 + 2 * (26 * (n + 1) + 3400000000))) + 1)
        ((10850 * cOn + 4000000000 * (mOn + 1) + 280 * (n + 1) + 6800050000) + rio) := by
  have := Nat.min_le_left (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1)))
    (10850 * cOn + 4000000000 * (mOn + 1) + 158 * (n + 1) + 19977)
  have := Nat.min_le_right (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1)))
    (10850 * cOn + 4000000000 * (mOn + 1) + 158 * (n + 1) + 19977)
  exact le_min (by omega) (by omega)

private theorem kind0_delta_arith (cOn mOn qTot n hCost : ℕ) :
    (70 * (n + 1) + 30000) + min (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1)))
        (10850 * cOn + 4000000000 * (mOn + 1) + 158 * (n + 1) + 19977) + 2 ≤
      (10850 * cOn + 4000000000 * (mOn + 1) + 280 * (n + 1) + 6800050000) + 18 * (n + 1) ∧
    (70 * (n + 1) + 30000) + min (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1)))
        (10850 * cOn + 4000000000 * (mOn + 1) + 158 * (n + 1) + 19977) ≤
      (10850 * cOn + 4000000000 * (mOn + 1) + 280 * (n + 1) + 6800050000) + 18 * (n + 1) := by
  have := Nat.min_le_right (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1)))
    (10850 * cOn + 4000000000 * (mOn + 1) + 158 * (n + 1) + 19977)
  exact ⟨by omega, by omega⟩

private theorem kind0_cOn_arith (cOn arm mOn kro bCap n : ℕ) :
    (arm ≤ 75000000 → 35 * (cOn + 1572864) + arm ≤ 10850 * cOn + 4000000000 * (mOn + 1) + 158 * (n + 1) + 19977) ∧
    (arm ≤ 49231830 * bCap + 8227645 → 6624 * bCap ≤ cOn → 35 * (cOn + 1572864) + arm ≤ 10850 * cOn + 4000000000 * (mOn + 1) + 158 * (n + 1) + 19977) ∧
    (1 ≤ mOn → arm ≤ 490000000 * mOn + 3000000 * kro + 49231830 * bCap + 4524000000 → 384 * kro + 6624 * bCap ≤ cOn →
      35 * (cOn + 1572864) + arm ≤ 10850 * cOn + 4000000000 * (mOn + 1) + 158 * (n + 1) + 19977) ∧
    (arm ≤ 90000000 * mOn + 3000000 * kro + 49231830 * bCap + 3924000000 → 384 * kro + 6624 * bCap ≤ cOn →
      35 * (cOn + 1572864) + arm ≤ 10850 * cOn + 4000000000 * (mOn + 1) + 158 * (n + 1) + 19977) :=
  ⟨fun _ => by omega, fun _ _ => by omega, fun _ _ _ => by omega, fun _ _ => by omega⟩

section OpaqueKind0

attribute [local irreducible] canonAuthSplitNums shcrPreOnlineCost shcrPostOnlineCost

/-- Unconditional `∀ S b w n nQ` Kind-0 `35 * costAtS + exactX ≤ auShcrKind0TB` closer. -/
theorem canonAuShcrR2_kind0_exactX_tB_le (S : Setup) (b : QueryBudget) {w n nQ : ℕ}
    (hw : 64 ≤ w) (hw192 : w ≤ 192) (hS : SetupFits32 S) (hnQ : nQ ≤ min n (2 ^ 20))
    (st : (canonAuShcrR2 S b w (auShcr_hw0 hw)).σ.denote) (t : AuthQuery S) (hk : authQueryKind t = 0)
    (hq : ((shcrWire (authGame S)).game.encQ t).length ≤ nQ)
    (hs : ShcrStKeyBounds 14563 29127 29127 (max (nQ / 9) 87411) (max (nQ / 9) 14563) (nQ / 9) st.1) :
    35 * costAtS (canonAuShcrR2 S b w (auShcr_hw0 hw)).handlePre (.cons st (.cons ((authCodec S).qenc t) .nil)) +
      exactX (I := kiPrJ w (auShcr_hw0 hw)) (auShcrAns w (auShcr_hw0 hw)) (pqAuthEMF w)
        (pqECNatAuthPrimG w (auShcr_hw0 hw) authAnsCap) (canonAuShcrR2 S b w (auShcr_hw0 hw)).handlePre
        (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤
      auShcrKind0TB S b n (canonAuShcrR2 S b w (auShcr_hw0 hw)).handlePre.cost ∧
    35 * costAtS (canonAuShcrR2 S b w (auShcr_hw0 hw)).handlePost (.cons st (.cons ((authCodec S).qenc t) .nil)) +
      exactX (I := kiPrJ w (auShcr_hw0 hw)) (auShcrAns w (auShcr_hw0 hw)) (pqAuthEMF w)
        (pqECNatAuthPrimG w (auShcr_hw0 hw) authAnsCap) (canonAuShcrR2 S b w (auShcr_hw0 hw)).handlePost
        (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤
      auShcrKind0TB S b n (canonAuShcrR2 S b w (auShcr_hw0 hw)).handlePost.cost := by
  have hnQ20 : nQ ≤ 2 ^ 20 := hnQ.trans (Nat.min_le_right _ _)
  have hqShort := authQParamShort_of_encQ hS t nQ hq
  obtain ⟨hcPre, hcPost⟩ := canonAuShcrR2_costAtS_kind0_le S b w (auShcr_hw0 hw) st t hk
  obtain ⟨hxPre, hxPost⟩ := exactX_canonAuShcrR2_both_le_dynX S b hw st t
  let capG := shcrAuPTagCapG authAnsCap; let Fk := AuthKindFuels.ofBudget S b
  have hdPreOn := dynX_shcrKindHandlePreC_online_le (shcr_hw0 hw) capG S Fk st t hk hs hqShort
  have hdPostOn := dynX_shcrKindHandlePostC_online_le (shcr_hw0 hw) capG S Fk st t hk hs hqShort
  obtain ⟨hPostP, hPreP⟩ := shcrOnlineCosts_pow20_le Fk hw hw192 hnQ20
  have hKonQ : Fk.K_on ≤ b.q_total := Nat.min_le_left _ _
  have hKroQ : Fk.K_ro ≤ b.q_total := Nat.min_le_left _ _
  have hCap : bits Fk.K_cap ≤ 3 * b.q_total + 1 := bits_K_cap_le_three_q_succ S b
  have hXO : shcrPostOnlineCost w Fk 14563 29127 29127 (max (nQ / 9) 87411) (max (nQ / 9) 14563) 32
      (nQ / 9) (nQ / 9) (nQ / 9) (nQ / 9) (nQ / 9) (nQ / 9) (nQ / 9) (nQ / 9) (nQ / 9) capG ≤
      4000000000 * (b.q_total + 1) + 150 * (n + 1) :=
    hPostP.trans (by clear *- hKonQ hKroQ hCap; omega)
  have hKon : Fk.K_on = authKindCounts b 0 := AuthKindFuels.K_on_eq_M_on S b
  obtain ⟨h1, h3, h2⟩ := shcrBaseOnlineCosts_le hw192
  have hB75 : max (initPrin1KeyCost w (capG (.inl .x25519Base)))
      (max (shcrGenSpkCost w 29127 32 capG) (registerCost w (capG (.inl .x25519Base)) (capG (.inl .pow8)))) ≤ 75000000 :=
    max_le (h1.trans (by decide)) (max_le h2 (h3.trans (by decide)))
  have hL : nQ / 9 ≤ 116508 := (Nat.div_le_div_right hnQ20).trans (by norm_num)
  have hSync := syncRoBothCost_pow20_le (cap := Fk.K_cap) hw
    (show max (max (nQ / 9) 87411) (32 + 4 * (capG (.inl .x25519) / 9) + capG (.inl .kemEncaps) / 9) ≤ 116508 by clear *- hL; dsimp only [capG, shcrAuPTagCapG]; omega)
    (show max (max (nQ / 9) 14563) (max 32 (capG (.inl .x25519) / 9)) ≤ 116508 by clear *- hL; dsimp only [capG, shcrAuPTagCapG]; omega)
  let dPre := dynX (ansG (shcr_hw0 hw) capG) (pqAuthBitsSiteD w (shcr_hw0 hw) capG) (trShcr (shcr_hw0 hw) (shcrKindHandlePreC S Fk)) (.cons st (.cons ((authCodec S).qenc t) .nil))
  let dPost := dynX (ansG (shcr_hw0 hw) capG) (pqAuthBitsSiteD w (shcr_hw0 hw) capG) (trShcr (shcr_hw0 hw) (shcrKindHandlePostC S Fk)) (.cons st (.cons ((authCodec S).qenc t) .nil))
  let L0 := 35 * ((canonAuthSplitNums S b).shcr.cOn + 1572864)
  let R0 := 10850 * (canonAuthSplitNums S b).shcr.cOn + 4000000000 * (authKindCounts b 0 + 1) + 158 * (n + 1) + 19977
  have hNonHsCOn : ((∃ u, t = .initPrin u) ∨ (∃ u, t = .corruptIK u) ∨ (∃ u j, t = .genSPK u j) ∨
      (∃ u j o, t = .genOPK u j o) ∨ t = .revealDhSecrets ∨ (∃ sk, t = .registerKey sk)) → L0 + dPre ≤ R0 ∧ L0 + dPost ≤ R0 := fun hNH => by
    have hb := dynX_shcrKindHandle_nonHs_both (shcr_hw0 hw) capG S Fk st t hNH hs hqShort
    exact ⟨(kind0_cOn_arith _ _ _ 0 0 n).1 (hb.1.trans hB75), (kind0_cOn_arith _ _ _ 0 0 n).1 (hb.2.trans hB75)⟩
  have hSendCOn : Nonempty (Fin S.N_id × (Fin S.N_send_opk ⊕ Fin S.N_send_no_opk)) →
      ((∃ u i bu m0 m1, t = .sendOPK u i bu m0 m1) ∨ (∃ u i bu m0 m1, t = .sendNoOPK u i bu m0 m1)) → L0 + dPre ≤ R0 ∧ L0 + dPost ≤ R0 := fun hNE hSQ => by
    rcases Nat.eq_zero_or_pos Fk.K_on with hKon0 | hKonPos
    · have hcBits : 6624 * bits Fk.K_cap ≤ (canonAuthSplitNums S b).shcr.cOn := shcr_cOn_ge_bits_of_send S b hNE
      obtain ⟨hd1, hd2⟩ := dynX_shcrKindHandle_send_kon0_both (shcr_hw0 hw) capG S Fk hKon0 st t hSQ hs
      exact ⟨(kind0_cOn_arith _ _ _ 0 _ n).2.1 ((hd1.trans (Nat.add_le_add_left hSync 52)).trans (by clear *- ; omega)) hcBits,
        (kind0_cOn_arith _ _ _ 0 _ n).2.1 ((hd2.trans (Nat.add_le_add_left hSync 26)).trans (by clear *- ; omega)) hcBits⟩
    · have hcSend : 384 * Fk.K_ro + 6624 * bits Fk.K_cap ≤ (canonAuthSplitNums S b).shcr.cOn := shcr_cOn_ge_of_send_pos S b hKonPos hNE
      have hm1 : 1 ≤ authKindCounts b 0 := hKon ▸ hKonPos
      have h1' : dPre ≤ _ := hdPreOn.trans hPreP; have h2' : dPost ≤ _ := hdPostOn.trans hPostP
      rw [hKon] at h1' h2'
      exact ⟨(kind0_cOn_arith _ _ _ _ _ n).2.2.1 hm1 h1' hcSend,
        (kind0_cOn_arith _ _ _ _ _ n).2.2.2 h2' hcSend⟩
  have hRecvCOn : Nonempty (Fin S.N_id × Fin S.N_recv × (Fin S.N_opk ⊕ Fin S.N_no_opk)) →
      ((∃ k j o msg, t = .recvOPK k j o msg) ∨ (∃ k j l msg, t = .recvNoOPK k j l msg)) → L0 + dPre ≤ R0 ∧ L0 + dPost ≤ R0 := fun hNE hRQ => by
    have hcRecv : 384 * Fk.K_ro + 6624 * bits Fk.K_cap ≤ (canonAuthSplitNums S b).shcr.cOn := shcr_cOn_ge_of_recv S b hNE
    have h1' : dPre ≤ _ := (dynX_shcrKindHandlePreC_recv_le (shcr_hw0 hw) capG S Fk st t hRQ hs hqShort).trans hPostP
    have h2' : dPost ≤ _ := hdPostOn.trans hPostP; rw [hKon] at h1' h2'
    exact ⟨(kind0_cOn_arith _ _ _ _ _ n).2.2.2 h1' hcRecv, (kind0_cOn_arith _ _ _ _ _ n).2.2.2 h2' hcRecv⟩
  have h2Both : L0 + dPre ≤ R0 ∧ L0 + dPost ≤ R0 := by
    cases t with
    | initPrin u => exact hNonHsCOn (.inl ⟨u, rfl⟩)
    | corruptIK u => exact hNonHsCOn (.inr (.inl ⟨u, rfl⟩))
    | genSPK u j => exact hNonHsCOn (.inr (.inr (.inl ⟨u, j, rfl⟩)))
    | genOPK u j o => exact hNonHsCOn (.inr (.inr (.inr (.inl ⟨u, j, o, rfl⟩))))
    | sendOPK u i bu m0 m1 => exact hSendCOn ⟨(u, .inl i)⟩ (.inl ⟨u, i, bu, m0, m1, rfl⟩)
    | sendNoOPK u i bu m0 m1 => exact hSendCOn ⟨(u, .inr i)⟩ (.inr ⟨u, i, bu, m0, m1, rfl⟩)
    | recvOPK k j o msg => exact hRecvCOn ⟨(k, j, .inl o)⟩ (.inl ⟨k, j, o, msg, rfl⟩)
    | recvNoOPK k j l msg => exact hRecvCOn ⟨(k, j, .inr l)⟩ (.inr ⟨k, j, l, msg, rfl⟩)
    | roQuery _ | roRootQuery _ _ => simp [authQueryKind] at hk
    | revealDhSecrets => exact hNonHsCOn (.inr (.inr (.inr (.inr (.inl rfl)))))
    | registerKey sk => exact hNonHsCOn (.inr (.inr (.inr (.inr (.inr ⟨sk, rfl⟩)))))
  refine ⟨le_min ?_ ((Nat.add_le_add (Nat.mul_le_mul_left 35 hcPre) hxPre).trans h2Both.1),
    le_min (Nat.add_le_add (Nat.mul_le_mul_left 35 (costAtS_le_cost _ _)) ((hxPost.trans hdPostOn).trans hXO))
      ((Nat.add_le_add (Nat.mul_le_mul_left 35 hcPost) hxPost).trans h2Both.2)⟩
  refine Nat.add_le_add (Nat.mul_le_mul_left 35 (costAtS_le_cost _ _)) (hxPre.trans ?_)
  rcases Nat.eq_zero_or_pos b.q_total with hq0 | hq1
  · have hKon0 : Fk.K_on = 0 := by clear *- hKonQ hq0; omega
    have hNonHsPre : ((∃ u, t = .initPrin u) ∨ (∃ u, t = .corruptIK u) ∨ (∃ u j, t = .genSPK u j) ∨
        (∃ u j o, t = .genOPK u j o) ∨ t = .revealDhSecrets ∨ (∃ sk, t = .registerKey sk)) →
        dPre ≤ 4000000000 * (b.q_total + 1) + 150 * (n + 1) := fun hNH =>
      ((dynX_shcrKindHandle_nonHs_both (shcr_hw0 hw) capG S Fk st t hNH hs hqShort).1.trans hB75).trans (by clear *- ; omega)
    have hSendPre : ((∃ u i bu m0 m1, t = .sendOPK u i bu m0 m1) ∨ (∃ u i bu m0 m1, t = .sendNoOPK u i bu m0 m1)) →
        dPre ≤ 4000000000 * (b.q_total + 1) + 150 * (n + 1) := fun hSQ => by
      have hd := (dynX_shcrKindHandle_send_kon0_both (shcr_hw0 hw) capG S Fk hKon0 st t hSQ hs).1
      exact (hd.trans (Nat.add_le_add_left hSync 52)).trans (by clear *- hq0 hCap; omega)
    cases t with
    | initPrin u => exact hNonHsPre (.inl ⟨u, rfl⟩)
    | corruptIK u => exact hNonHsPre (.inr (.inl ⟨u, rfl⟩))
    | genSPK u j => exact hNonHsPre (.inr (.inr (.inl ⟨u, j, rfl⟩)))
    | genOPK u j o => exact hNonHsPre (.inr (.inr (.inr (.inl ⟨u, j, o, rfl⟩))))
    | sendOPK u i bu m0 m1 => exact hSendPre (.inl ⟨u, i, bu, m0, m1, rfl⟩)
    | sendNoOPK u i bu m0 m1 => exact hSendPre (.inr ⟨u, i, bu, m0, m1, rfl⟩)
    | recvOPK k j o msg => exact (dynX_shcrKindHandlePreC_recv_le (shcr_hw0 hw) capG S Fk st _ (.inl ⟨k, j, o, msg, rfl⟩) hs hqShort).trans hXO
    | recvNoOPK k j l msg => exact (dynX_shcrKindHandlePreC_recv_le (shcr_hw0 hw) capG S Fk st _ (.inr ⟨k, j, l, msg, rfl⟩) hs hqShort).trans hXO
    | roQuery _ | roRootQuery _ _ => simp [authQueryKind] at hk
    | revealDhSecrets => exact hNonHsPre (.inr (.inr (.inr (.inr (.inl rfl)))))
    | registerKey sk => exact hNonHsPre (.inr (.inr (.inr (.inr (.inr ⟨sk, rfl⟩)))))
  · exact hdPreOn.trans (hPreP.trans (by clear *- hq1 hKonQ hKroQ hCap; omega))

/-- Heap step `auShcrDelta S b n 0` closer at `auShcrKind0TB`. -/
theorem auShcrKind0TB_add_tD_le_delta0 (S : Setup) (b : QueryBudget) (n hCost : ℕ) :
    (canonAuthHeadlineFuels S b n).shcrTDP + auShcrKind0TB S b n hCost + 2 ≤ auShcrDelta S b n 0 ∧
    (canonAuthHeadlineFuels S b n).shcrTDO + auShcrKind0TB S b n hCost ≤ auShcrDelta S b n 0 := by
  dsimp only [canonAuthHeadlineFuels, canonAuthNatFuels, auShcrDelta, pqCanonDelta, auShcrKind0TB]
  exact kind0_delta_arith (canonAuthSplitNums S b).shcr.cOn (authKindCounts b 0) b.q_total n hCost

attribute [local irreducible] canonAuShcrNatRC2 in
/-- Exact `stepFuel` closer for `auShcrArm2T` on kind-0 (`handlePre` and `handlePost`). -/
theorem auShcr_stepFuel_kind0_ge (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ)
    (t : AuthQuery S) (hk0 : (shcrWire (authGame S)).game.kind t = 0) :
    let hw0 := auShcr_hw0 hw; let R := canonAuShcrR2 S b w hw0
    let rc := canonAuShcrNatRC2 S b hw n (canonAuthHeadlineFuels S b n); let T := auShcrArm2T S b hw n
    rc.pre.tPre + auShcrKind0TB S b n R.handlePre.cost + rc.pre.tSuf + 1 ≤
      stepFuel w T.tPre T.tPreK (shcrWire (authGame S)).game t ∧
    rc.post.tPre + auShcrKind0TB S b n R.handlePost.cost + rc.post.tSuf + 1 ≤
      stepFuel w T.tPost T.tPostK (shcrWire (authGame S)).game t := by
  let hw0 := auShcr_hw0 hw; let R := canonAuShcrR2 S b w hw0
  let F := canonAuthHeadlineFuels S b n; let rc := canonAuShcrNatRC2 S b hw n F
  have hTPre : (auShcrArm2T S b hw n).tPre = phaseFuel 35 rc.pre R.handlePre := rfl
  have hTPost : (auShcrArm2T S b hw n).tPost = phaseFuel 35 rc.post R.handlePost := rfl
  refine ⟨?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := canonAuShcrNatRC2_pre_fields S b hw n F
    change rc.pre.tPre + auShcrKind0TB S b n R.handlePre.cost + rc.pre.tSuf + 1 ≤ _
    rw [hTPre, show (auShcrArm2T S b hw n).tPreK = pqCanonKindList 10850 (authKindCounts b 0) n 280 100 6800050000
      (canonAuthSplitNums S b).shcr from rfl, stepFuel_pqCanonKindList_zero (hk0 := hk0)]
    dsimp only [phaseFuel, auShcrKind0TB]; rw [h1, h2, h3]
    exact stepFuel_kind0_arith 15 _ _ _ _ _ _ le_rfl
  · obtain ⟨h1, h2, h3⟩ := canonAuShcrNatRC2_post_fields S b hw n F
    change rc.post.tPre + auShcrKind0TB S b n R.handlePost.cost + rc.post.tSuf + 1 ≤ _
    rw [hTPost, show (auShcrArm2T S b hw n).tPostK = pqCanonKindList 10850 (authKindCounts b 0) n 280 100 6800050000
      (canonAuthSplitNums S b).shcr from rfl, stepFuel_pqCanonKindList_zero (hk0 := hk0)]
    dsimp only [phaseFuel, auShcrKind0TB]; rw [h1, h2, h3]
    exact stepFuel_kind0_arith 7 _ _ _ _ _ _ (by decide)

end OpaqueKind0

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrRoCost
