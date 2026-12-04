/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntDynArgs -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntDynCaps -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntRespMax -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReach -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReachShort -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntSim -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSharedArmsReach
import Computational.Proofs.WordRAM.Native.PqPhaseLaySer

/-!
# Dynamic Reachability, `compFitsW`, Response-Bit, & `compQFit` Glue for `Auth.int` (`PqCanonAuthIntDynGlue`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntDynGlue

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec)
open _root_.ReductionDsl (Comp Env Expr Iface PB Ty Var pqAtomicOps pqAtomicSig)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (compRename exprRename)
open _root_.SignalPqxdh (AuthQuery QueryBudget Setup isAuthOnlineQuery)
open _root_.SignalPqxdh.Costed (authCodec authQenc authRdec pqPrfHmacIface)
open _root_.SignalPqxdh.Security (authKindCounts authQueryKind)
open _root_.SignalPqxdh.Security.RAM (authGame)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shadowFstC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  authQueryAtomicTy authRecvQAtomicTy authSendQAtomicTy dispatchAuthQ)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (prfHmac1KeyKindProgH prfHmacKindFinishC shA)
open Computational.Proofs.ReductionDsl.CostAlg.CompSitesV (opCharge)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.CompXBExact (SitesOK exactX)
open Computational.Proofs.WordRAM.Compile.ExprCompile (exprExtra)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred exprFitsW gsupp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSharedArmsReach (compFitsW_dispatchAuthQ
  compQFit_dispatchAuthQ gsupp_dispatchAuthQ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (CanonWidths canonAuthPTagQuery
  canonPrfHmacC canonPrfHmacQuery castPB mapQueryComp tightWidths widenAeadDom widenDmkDom widenPBE
  widenSigDom widenSpqrRecvDom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (AuthHmDomShort)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuHmR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn pqBaseSampFn_deq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthArmLeaves (auHmJ auHmWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntDynArgs (canonHandle_noDhSecrets encode_authRdec_le_respMaxBits hmCompParamsFit hmQueryParams hmQueryParams_props queryArgOK_to_auHmShortDom queryArgOK_to_authHmDomShort)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntDynCaps (hmCanon_capsOK hmKmax
  hmShortAns_vshpOK hmWorstAns_vshpOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReachEval (B_ad_worst B_byte0
  EvalParams Lin10 VShp VShpOK compCapsOK cwTightB evalCompShp isTightByteCap leShp shiftU0Shp
  shiftU1Shp shpFitsB vshpOK_mono vshpOK_shiftU0_iff vshpOK_shiftU1_iff vshpOK_valFitsW
  vshpOK_w14Free w14FreeB wfShp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReachSound (QueryArgOK compQFitAll
  compQFit_of_compQFitAll evalCompShp_sound)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReach (B_ad_short B_dom0 B_mk0
  B_pend_arg B_pend_expr B_resp_on_worst HmFullStTy HmReach2 L_list0 N_nat0 checkArmB checkInitB
  hmArm1 hmArm10 hmArm11 hmArm12 hmArm2 hmArm3 hmArm4 hmArm5 hmArm6 hmArm7 hmArm8 hmArm9
  hmArms_worst_ok hmBaseParams hmFinish_tight_ok hmInit_worst_ok hmN0 intFpSt
  intFpSt_meta_ok nat32Shp qFullShp qRecvArgShp qSendArgShp sndShp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReachShort (hmArms_short_ok)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntRespMax (P_respMax checkArmRespB
  checkRespShpB checkRespShpB_sound hmArms_respMax_ok pureW0Shp respMaxBits)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntSim (AuHmDynReach AuHmDynReachG
  AuHmShortDom AuIntSide auHmAns auHmShortAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (canonAuthHeadlineFuels
  canonAuthSplitNums)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (q_total_le_two_pow_192_of_ramWidthOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (pqECNatPrfHmacG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach (compFitsW_reSampC_iff
  compQFit_reSampC_iff gsupp_reSampC_eq_of_deq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (UnboundedAuthSide)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsAuth)

export Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntDynCaps (hmWorstAns)

private theorem wf_shiftU0_fp : wfShp HmFullStTy (shiftU0Shp intFpSt) = true := by decide
private theorem wf_shiftU1_fp : wfShp HmFullStTy (shiftU1Shp intFpSt) = true := by decide
private theorem w14Free_shiftU0_fp : w14FreeB (shiftU0Shp intFpSt) = true := by decide
private theorem w14Free_shiftU1_fp : w14FreeB (shiftU1Shp intFpSt) = true := by decide

private theorem bByte0_eval_le (P' : EvalParams) (_hW0 : P'.W0 ≤ 116508) :
    B_byte0.eval P' ≤ 2500000 := by
  dsimp only [B_byte0, Lin10.const, Lin10.eval]; omega

private theorem bPendExpr_eval_le (P' : EvalParams) (hW0 : P'.W0 ≤ 116508) :
    B_pend_expr.eval P' ≤ 2500000 := by
  dsimp only [B_pend_expr, Lin10.eval]; omega

set_option linter.style.haveILetI false in
private theorem arm_worst_step {S : Setup} {b : QueryBudget} {w n q_cap c0 c1 : ℕ}
    (hSide : AuIntSide S b w n) (hq_cap : q_cap ≤ 2 ^ 20) (hc : c0 + c1 ≤ b.q_total)
    {argT : Ty pqAtomicSig} {argShp stOut : VShp} {B_resp : Lin10} {capResp : ℕ}
    (cArm : Comp pqAtomicOps pqPrfHmacIface [argT, HmFullStTy, (authCodec S).Q]
      (.prod (authCodec S).R HmFullStTy))
    (hCaps : compCapsOK (hmKmax b) (hmN0 S b) cArm)
    (hArm : checkArmB .worst B_byte0 B_ad_worst intFpSt stOut B_resp argShp cArm = true)
    (hResp : checkArmRespB capResp argShp cArm = true)
    (hwfOut : wfShp HmFullStTy stOut = true)
    (P : EvalParams)
    (hu0 : P.u0 = c0) (hu1 : P.u1 = c1) (hN0 : P.N0 = hmN0 S b)
    (hW0 : P.W0 = q_cap / 9) (hr0 : P.r0 = 0) (hr1 : P.r1 = 0)
    (hW : P.w1 + P.w2 + P.w3 + P.w4 ≤ P.W0)
    {x : argT.denote} {s : HmFullStTy.denote} {qv : (authCodec S).Q.denote}
    (hArg : VShpOK P argT x argShp)
    (hSt : VShpOK P HmFullStTy s intFpSt)
    (hQ : VShpOK P (authCodec S).Q qv qFullShp) :
    (∀ v ∈ gsupp pqPrfHmacIface hmWorstAns (wireEval cArm (.cons x (.cons s (.cons qv .nil)))),
      VShpOK P HmFullStTy v.2 stOut ∧
      (NoDhSecretsAuth v.1 → (BitCodec.encode (authRdec v.1)).length ≤ capResp)) ∧
    compFitsW w sEnc hmWorstAns cArm (.cons x (.cons s (.cons qv .nil))) ∧
    compQFit hmWorstAns (AuthHmDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) cArm
      (.cons x (.cons s (.cons qv .nil))) := by
  have hw0 : 0 < w := by have := hSide.1.1; omega
  letI : BitCodec (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote) :=
    (auHmWS w hw0).domCodec
  letI : BitCodec (Σ q : (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote),
    (wireSpec pqPrfHmacIface).Range q) := (auHmWS w hw0).pairCodec
  have hPF := hmCompParamsFit (B_byte := B_byte0) (B_ad := B_ad_worst) (B_arg := B_byte0)
    hSide hq_cap hc ⟨rfl, rfl⟩ bByte0_eval_le ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    P hu0 hu1 hN0 hW0 hr0 hr1 hW
  have hCaps' : compCapsOK (hmKmax b) P.N0 cArm := hN0 ▸ hCaps
  let r := evalCompShp false .worst B_byte0 B_mk0 B_dom0 B_ad_worst B_byte0
    L_list0 N_nat0 [argShp, intFpSt, qFullShp] cArm
  have hArm0 : (match r.2 with
      | .prod rShp sOut => r.1 && leShp sOut stOut && shpFitsB B_resp L_list0 N_nat0 rShp
      | _ => false) = true := hArm
  rcases hr2 : r.2 with _ | _ | _ | _ | ⟨rShp, sOut⟩ | _ | _ | _ <;>
    simp only [hr2] at hArm0 <;> try exact Bool.noConfusion hArm0
  simp only [Bool.and_eq_true] at hArm0
  have hResp0 : pureW0Shp rShp = true ∧ respMaxBits P_respMax rShp ≤ capResp := by
    have h1 : (match r.2 with | .prod rShp _ => checkRespShpB capResp rShp | _ => false) = true :=
      hResp
    rw [hr2] at h1
    exact checkRespShpB_sound h1
  obtain ⟨hSupp, hFits, hQAll, _⟩ := evalCompShp_sound hmWorstAns
    (fun P' hW' => hmWorstAns_vshpOK P' hW') cArm false [argShp, intFpSt, qFullShp] P
    (.cons x (.cons s (.cons qv .nil))) hPF hCaps'
    (And.intro hArg (And.intro hSt (And.intro hQ trivial))) hArm0.1.1
  have hdom : B_dom0.eval P ≤ 2 ^ 17 := by
    dsimp only [B_dom0, Lin10.wireW, Lin10.eval]; omega
  refine ⟨fun v hv => ?_, hFits,
    compQFit_of_compQFitAll (fun g xa hqa => queryArgOK_to_authHmDomShort hdom g xa hqa) cArm _ hQAll⟩
  have hvOut : VShpOK P (.prod (authCodec S).R HmFullStTy) v (.prod rShp sOut) := by
    have := hSupp v hv; rwa [hr2] at this
  refine ⟨vshpOK_mono hW HmFullStTy v.2 hwfOut hArm0.1.2 hvOut.2, fun hno => ?_⟩
  exact le_trans (encode_authRdec_le_respMaxBits hW (by omega) v.1 hno hResp0.1 hvOut.1) hResp0.2

set_option linter.style.haveILetI false in
private theorem arm_short_qfit {S : Setup} {b : QueryBudget} {w n q_cap c0 c1 : ℕ}
    (hSide : AuIntSide S b w n) (hq_cap : q_cap ≤ 2 ^ 20) (hc : c0 + c1 ≤ b.q_total)
    (hw0 : 0 < w)
    {argT : Ty pqAtomicSig} {argShp : VShp}
    (cArm : Comp pqAtomicOps pqPrfHmacIface [argT, HmFullStTy, (authCodec S).Q]
      (.prod (authCodec S).R HmFullStTy))
    (hCaps : compCapsOK (hmKmax b) (hmN0 S b) cArm)
    (hArm : checkArmB .short B_byte0 B_ad_short intFpSt (shiftU0Shp intFpSt) B_resp_on_worst
      argShp cArm = true)
    (P : EvalParams)
    (hu0 : P.u0 = c0) (hu1 : P.u1 = c1) (hN0 : P.N0 = hmN0 S b)
    (hW0 : P.W0 = q_cap / 9) (hr0 : P.r0 = 0) (hr1 : P.r1 = 0)
    (hW : P.w1 + P.w2 + P.w3 + P.w4 ≤ P.W0)
    {x : argT.denote} {s : HmFullStTy.denote} {qv : (authCodec S).Q.denote}
    (hArg : VShpOK P argT x argShp)
    (hSt : VShpOK P HmFullStTy s intFpSt)
    (hQ : VShpOK P (authCodec S).Q qv qFullShp) :
    compQFit (I := pqPrfHmacIface) (auHmShortAns w hw0 : AnsPred pqPrfHmacIface) AuHmShortDom cArm
      (.cons x (.cons s (.cons qv .nil))) := by
  letI : BitCodec (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote) :=
    (auHmWS w hw0).domCodec
  letI : BitCodec (Σ q : (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote),
    (wireSpec pqPrfHmacIface).Range q) := (auHmWS w hw0).pairCodec
  have hPF := hmCompParamsFit (B_byte := B_byte0) (B_ad := B_ad_short) (B_arg := B_byte0)
    hSide hq_cap hc ⟨rfl, rfl⟩ bByte0_eval_le ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    P hu0 hu1 hN0 hW0 hr0 hr1 hW
  have hCaps' : compCapsOK (hmKmax b) P.N0 cArm := hN0 ▸ hCaps
  let r := evalCompShp false .short B_byte0 B_mk0 B_dom0 B_ad_short B_byte0
    L_list0 N_nat0 [argShp, intFpSt, qFullShp] cArm
  have hArm0 : (match r.2 with
      | .prod rShp sOut =>
          r.1 && leShp sOut (shiftU0Shp intFpSt) && shpFitsB B_resp_on_worst L_list0 N_nat0 rShp
      | _ => false) = true := hArm
  rcases hr2 : r.2 with _ | _ | _ | _ | ⟨rShp, sOut⟩ | _ | _ | _ <;>
    simp only [hr2] at hArm0 <;> try exact Bool.noConfusion hArm0
  simp only [Bool.and_eq_true] at hArm0
  obtain ⟨_, _, hQAll, _⟩ := evalCompShp_sound (auHmShortAns w hw0 : AnsPred pqPrfHmacIface)
    (fun P' hW' => hmShortAns_vshpOK w hw0 P' hW') cArm false [argShp, intFpSt, qFullShp] P
    (.cons x (.cons s (.cons qv .nil))) hPF hCaps'
    (And.intro hArg (And.intro hSt (And.intro hQ trivial))) hArm0.1.1
  have hmk : B_mk0.eval P ≤ 16384 := by dsimp only [B_mk0, Lin10.const, Lin10.eval]; omega
  have hdom : B_dom0.eval P ≤ 131072 := by dsimp only [B_dom0, Lin10.wireW, Lin10.eval]; omega
  have had : B_ad_short.eval P ≤ 180000 := by dsimp only [B_ad_short, Lin10.eval]; omega
  exact compQFit_of_compQFitAll (fun g xa hqa => queryArgOK_to_auHmShortDom hmk hdom had g xa hqa)
    cArm _ hQAll

private theorem exprRename_castPB {k M : ℕ+} (hk : k = M)
    {Γ Δ : List (Ty pqAtomicSig)} (h : ∀ {x}, Var Γ x → Var Δ x)
    (e : Expr pqAtomicOps Γ (_root_.ReductionDsl.PB k)) :
    exprRename h (castPB hk e) = castPB hk (exprRename h e) := by
  subst hk; rfl

@[simp] private theorem exprRename_widenPBE (k M : ℕ+)
    {Γ Δ : List (Ty pqAtomicSig)} (h : ∀ {x}, Var Γ x → Var Δ x)
    (e : Expr pqAtomicOps Γ (_root_.ReductionDsl.PB k)) :
    exprRename h (widenPBE k M e) = widenPBE k M (exprRename h e) := by
  unfold widenPBE
  split_ifs with heq hlt
  · exact exprRename_castPB heq h e
  · simp only [exprRename, exprRename_castPB]
  · rfl

private theorem canonPrfHmacQuery_exprRename (W : CanonWidths)
    {Γ Δ : List (Ty pqAtomicSig)} (h : ∀ {x}, Var Γ x → Var Δ x)
    (g : pqPrfHmacIface.Tag) (e : Expr pqAtomicOps Γ (pqPrfHmacIface.dom g)) :
    canonPrfHmacQuery W g (exprRename h e) = compRename h (canonPrfHmacQuery W g e) := by
  rcases g with (t0 | fm) | m
  · cases t0 with
    | sigSign ms | sigVerify ms =>
      dsimp only [canonPrfHmacQuery, canonAuthPTagQuery, widenSigDom]
      split_ifs with h0
      · subst h0; rfl
      · simp only [compRename, exprRename, exprRename_widenPBE]; rfl
    | hkdfDerive96 mh =>
      dsimp only [canonPrfHmacQuery, canonAuthPTagQuery, compRename]
      rw [exprRename_widenPBE]
    | x25519 | x25519Base | isCanonical | pow8 | sigPkGen | kemKeyGen | kemEncaps | kemDecaps =>
      rfl
  · cases fm with
    | rootCreateChain | chainKdfSeed | chainKdfNext => rfl
    | deriveMsgKeys s =>
      dsimp only [canonPrfHmacQuery, canonAuthPTagQuery, widenDmkDom]
      split_ifs with h0
      · subst h0; rfl
      · simp only [compRename, exprRename, exprRename_widenPBE]; rfl
    | spqrInitSend p c =>
      dsimp only [canonPrfHmacQuery, canonAuthPTagQuery]
      split_ifs with h0
      · obtain ⟨rfl, rfl⟩ := h0; rfl
      · simp only [compRename, exprRename, exprRename_widenPBE]; rfl
    | spqrInitRecv p c =>
      have hdom : widenSpqrRecvDom c W.spqrRecvC (exprRename h e) =
          exprRename h (widenSpqrRecvDom c W.spqrRecvC e) := by
        unfold widenSpqrRecvDom; split_ifs with h1
        · subst h1; rfl
        · simp only [exprRename, exprRename_widenPBE]; rfl
      dsimp only [canonPrfHmacQuery, canonAuthPTagQuery]
      split_ifs with hp
      · subst hp; dsimp only [compRename]; rw [hdom]
      · simp only [compRename, exprRename, exprRename_widenPBE]; rw [hdom]; rfl
    | aeadEnc a m c =>
      have hdom : widenAeadDom a m W.encA W.encM (exprRename h e) =
          exprRename h (widenAeadDom a m W.encA W.encM e) := by
        unfold widenAeadDom; split_ifs with h1
        · obtain ⟨rfl, rfl⟩ := h1; rfl
        · simp only [exprRename, exprRename_widenPBE]; rfl
      dsimp only [canonPrfHmacQuery, canonAuthPTagQuery]
      split_ifs with hc
      · subst hc; dsimp only [compRename]; rw [hdom]
      · simp only [compRename, exprRename, exprRename_widenPBE]; rw [hdom]; rfl
    | aeadDec a c m =>
      have hdom : widenAeadDom a c W.decA W.decC (exprRename h e) =
          exprRename h (widenAeadDom a c W.decA W.decC e) := by
        unfold widenAeadDom; split_ifs with h1
        · obtain ⟨rfl, rfl⟩ := h1; rfl
        · simp only [exprRename, exprRename_widenPBE]; rfl
      dsimp only [canonPrfHmacQuery, canonAuthPTagQuery]
      split_ifs with hm
      · subst hm; dsimp only [compRename]; rw [hdom]
      · simp only [compRename, exprRename, exprRename_widenPBE]; rw [hdom]; rfl
  · dsimp only [canonPrfHmacQuery, compRename]
    congr 1; symm; exact exprRename_widenPBE m W.hmac h e

private theorem canonPrfHmacC_compRename (W : CanonWidths) :
    ∀ {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (h : ∀ {x}, Var Γ x → Var Δ x) (c : Comp pqAtomicOps pqPrfHmacIface Γ t),
      canonPrfHmacC W (compRename h c) = compRename h (canonPrfHmacC W c) := by
  intro Γ Δ t h c
  induction c generalizing Δ with
  | ret _ | sample _ _ => rfl
  | query g e => exact canonPrfHmacQuery_exprRename W h g e
  | bind c k ihc ihk =>
    dsimp only [canonPrfHmacC] at ihc ihk ⊢
    dsimp only [compRename, mapQueryComp]
    rw [ihc h, ihk]
  | ite b c d ihc ihd =>
    dsimp only [canonPrfHmacC] at ihc ihd ⊢
    dsimp only [compRename, mapQueryComp]
    rw [ihc h, ihd h]
  | caseOpt b c d ihc ihd | caseSum b c d ihc ihd =>
    dsimp only [canonPrfHmacC] at ihc ihd ⊢
    dsimp only [compRename, mapQueryComp]
    rw [ihc, ihd]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
    dsimp only [canonPrfHmacC] at ih ⊢
    dsimp only [compRename, mapQueryComp]
    rw [ih]

private theorem reSampC_compRename {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (f : SampFn I) :
    ∀ {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (h : ∀ {x}, Var Γ x → Var Δ x) (c : Comp pqAtomicOps I Γ t),
      reSampC f (compRename h c) = compRename h (reSampC f c) := by
  intro Γ Δ t h c
  induction c generalizing Δ with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind c k ihc ihk => dsimp only [reSampC, compRename]; rw [ihc h, ihk]
  | ite b c d ihc ihd => dsimp only [reSampC, compRename]; rw [ihc h, ihd h]
  | caseOpt b c d ihc ihd | caseSum b c d ihc ihd =>
    dsimp only [reSampC, compRename]; rw [ihc, ihd]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
    dsimp only [reSampC, compRename]; rw [ih]

private theorem canonPrfHmacC_dispatchAuthQ (W : CanonWidths)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (q : Expr pqAtomicOps Γ authQueryAtomicTy)
    (c1 : Comp pqAtomicOps pqPrfHmacIface (.nat :: Γ) t)
    (c2 : Comp pqAtomicOps pqPrfHmacIface (.nat :: Γ) t)
    (c3 : Comp pqAtomicOps pqPrfHmacIface (.prod .nat .nat :: Γ) t)
    (c4 : Comp pqAtomicOps pqPrfHmacIface (.prod .nat (.prod .nat .nat) :: Γ) t)
    (c5 : Comp pqAtomicOps pqPrfHmacIface (authSendQAtomicTy :: Γ) t)
    (c6 : Comp pqAtomicOps pqPrfHmacIface (authSendQAtomicTy :: Γ) t)
    (c7 : Comp pqAtomicOps pqPrfHmacIface (authRecvQAtomicTy :: Γ) t)
    (c8 : Comp pqAtomicOps pqPrfHmacIface (authRecvQAtomicTy :: Γ) t)
    (c9 : Comp pqAtomicOps pqPrfHmacIface (PB 192 :: Γ) t)
    (c10 : Comp pqAtomicOps pqPrfHmacIface (.prod (PB 32) (PB 32) :: Γ) t)
    (c11 : Comp pqAtomicOps pqPrfHmacIface (.unit :: Γ) t)
    (c12 : Comp pqAtomicOps pqPrfHmacIface (PB 32 :: Γ) t) :
    canonPrfHmacC W (dispatchAuthQ q c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12) =
      dispatchAuthQ q (canonPrfHmacC W c1) (canonPrfHmacC W c2) (canonPrfHmacC W c3)
        (canonPrfHmacC W c4) (canonPrfHmacC W c5) (canonPrfHmacC W c6) (canonPrfHmacC W c7)
        (canonPrfHmacC W c8) (canonPrfHmacC W c9) (canonPrfHmacC W c10) (canonPrfHmacC W c11)
        (canonPrfHmacC W c12) := by
  have hfold : ∀ {Δ : List (Ty pqAtomicSig)} {u : Ty pqAtomicSig}
      (c : Comp pqAtomicOps pqPrfHmacIface Δ u),
      mapQueryComp (canonPrfHmacQuery W) c = canonPrfHmacC W c := fun _ => rfl
  dsimp only [dispatchAuthQ]
  unfold canonPrfHmacC
  dsimp only [mapQueryComp]
  simp only [hfold, canonPrfHmacC_compRename]

private theorem reSampC_dispatchAuthQ {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (f : SampFn I) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (q : Expr pqAtomicOps Γ authQueryAtomicTy)
    (c1 : Comp pqAtomicOps I (.nat :: Γ) t)
    (c2 : Comp pqAtomicOps I (.nat :: Γ) t)
    (c3 : Comp pqAtomicOps I (.prod .nat .nat :: Γ) t)
    (c4 : Comp pqAtomicOps I (.prod .nat (.prod .nat .nat) :: Γ) t)
    (c5 : Comp pqAtomicOps I (authSendQAtomicTy :: Γ) t)
    (c6 : Comp pqAtomicOps I (authSendQAtomicTy :: Γ) t)
    (c7 : Comp pqAtomicOps I (authRecvQAtomicTy :: Γ) t)
    (c8 : Comp pqAtomicOps I (authRecvQAtomicTy :: Γ) t)
    (c9 : Comp pqAtomicOps I (PB 192 :: Γ) t)
    (c10 : Comp pqAtomicOps I (.prod (PB 32) (PB 32) :: Γ) t)
    (c11 : Comp pqAtomicOps I (.unit :: Γ) t)
    (c12 : Comp pqAtomicOps I (PB 32 :: Γ) t) :
    reSampC f (dispatchAuthQ q c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12) =
      dispatchAuthQ q (reSampC f c1) (reSampC f c2) (reSampC f c3) (reSampC f c4)
        (reSampC f c5) (reSampC f c6) (reSampC f c7) (reSampC f c8) (reSampC f c9)
        (reSampC f c10) (reSampC f c11) (reSampC f c12) := by
  dsimp only [dispatchAuthQ, reSampC]
  simp only [reSampC_compRename]

private theorem canonHandle_eq_dispatch (S : Setup) (b : QueryBudget) :
    canonPrfHmacC tightWidths (prfHmac1KeyKindProgH S b).handle =
      dispatchAuthQ (Γ := [HmFullStTy, (authCodec S).Q]) .v1
        (canonPrfHmacC tightWidths (hmArm1 S (AuthKindFuels.ofBudget S b)))
        (canonPrfHmacC tightWidths (hmArm2 S (AuthKindFuels.ofBudget S b)))
        (canonPrfHmacC tightWidths (hmArm3 S (AuthKindFuels.ofBudget S b)))
        (canonPrfHmacC tightWidths (hmArm4 S (AuthKindFuels.ofBudget S b)))
        (canonPrfHmacC tightWidths (hmArm5 S (AuthKindFuels.ofBudget S b)))
        (canonPrfHmacC tightWidths (hmArm6 S (AuthKindFuels.ofBudget S b)))
        (canonPrfHmacC tightWidths (hmArm7 S (AuthKindFuels.ofBudget S b)))
        (canonPrfHmacC tightWidths (hmArm8 S (AuthKindFuels.ofBudget S b)))
        (canonPrfHmacC tightWidths (hmArm9 S (AuthKindFuels.ofBudget S b)))
        (canonPrfHmacC tightWidths (hmArm10 S (AuthKindFuels.ofBudget S b)))
        (canonPrfHmacC tightWidths (hmArm11 S))
        (canonPrfHmacC tightWidths (hmArm12 S)) :=
  canonPrfHmacC_dispatchAuthQ tightWidths (Γ := [HmFullStTy, (authCodec S).Q]) .v1
    (hmArm1 S (AuthKindFuels.ofBudget S b)) (hmArm2 S (AuthKindFuels.ofBudget S b))
    (hmArm3 S (AuthKindFuels.ofBudget S b)) (hmArm4 S (AuthKindFuels.ofBudget S b))
    (hmArm5 S (AuthKindFuels.ofBudget S b)) (hmArm6 S (AuthKindFuels.ofBudget S b))
    (hmArm7 S (AuthKindFuels.ofBudget S b)) (hmArm8 S (AuthKindFuels.ofBudget S b))
    (hmArm9 S (AuthKindFuels.ofBudget S b)) (hmArm10 S (AuthKindFuels.ofBudget S b))
    (hmArm11 S) (hmArm12 S)

theorem reSampHandle_eq_dispatch (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) :
    let F := AuthKindFuels.ofBudget S b
    (canonAuHmR S b w hw0).handle =
      dispatchAuthQ .v1
        (reSampC (pqBaseSampFn w hw0) (canonPrfHmacC tightWidths (hmArm1 S F)))
        (reSampC (pqBaseSampFn w hw0) (canonPrfHmacC tightWidths (hmArm2 S F)))
        (reSampC (pqBaseSampFn w hw0) (canonPrfHmacC tightWidths (hmArm3 S F)))
        (reSampC (pqBaseSampFn w hw0) (canonPrfHmacC tightWidths (hmArm4 S F)))
        (reSampC (pqBaseSampFn w hw0) (canonPrfHmacC tightWidths (hmArm5 S F)))
        (reSampC (pqBaseSampFn w hw0) (canonPrfHmacC tightWidths (hmArm6 S F)))
        (reSampC (pqBaseSampFn w hw0) (canonPrfHmacC tightWidths (hmArm7 S F)))
        (reSampC (pqBaseSampFn w hw0) (canonPrfHmacC tightWidths (hmArm8 S F)))
        (reSampC (pqBaseSampFn w hw0) (canonPrfHmacC tightWidths (hmArm9 S F)))
        (reSampC (pqBaseSampFn w hw0) (canonPrfHmacC tightWidths (hmArm10 S F)))
        (reSampC (pqBaseSampFn w hw0) (canonPrfHmacC tightWidths (hmArm11 S)))
        (reSampC (pqBaseSampFn w hw0) (canonPrfHmacC tightWidths (hmArm12 S))) := by
  intro F
  dsimp only [canonAuHmR]
  change reSampC (pqBaseSampFn w hw0)
      (canonPrfHmacC tightWidths (prfHmac1KeyKindProgH S b).handle) = _
  rw [canonHandle_eq_dispatch S b]
  exact reSampC_dispatchAuthQ (I := pqPrfHmacIface) (pqBaseSampFn w hw0) .v1 _ _ _ _ _ _ _ _ _ _ _ _

private theorem qenc_arm_vshpOK {P : EvalParams} {S : Setup} {qv : (authCodec S).Q.denote}
    (hQ : VShpOK P (authCodec S).Q qv qFullShp) :
    (∀ u, qv = .inl u → VShpOK P .nat u nat32Shp) ∧
    (∀ u, qv = .inr (.inl u) → VShpOK P .nat u nat32Shp) ∧
    (∀ x, qv = .inr (.inr (.inl x)) → VShpOK P (.prod .nat .nat) x (.prod nat32Shp nat32Shp)) ∧
    (∀ x, qv = .inr (.inr (.inr (.inl x))) →
      VShpOK P (.prod .nat (.prod .nat .nat)) x (.prod nat32Shp (.prod nat32Shp nat32Shp))) ∧
    (∀ x, qv = .inr (.inr (.inr (.inr (.inl x)))) → VShpOK P authSendQAtomicTy x qSendArgShp) ∧
    (∀ x, qv = .inr (.inr (.inr (.inr (.inr (.inl x))))) → VShpOK P authSendQAtomicTy x qSendArgShp) ∧
    (∀ x, qv = .inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))) → VShpOK P authRecvQAtomicTy x qRecvArgShp) ∧
    (∀ x, qv = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))) → VShpOK P authRecvQAtomicTy x qRecvArgShp) ∧
    (∀ x, qv = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))) →
      VShpOK P (PB 192) x (.bytes (Lin10.wireW 1))) ∧
    (∀ x, qv = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))))) →
      VShpOK P (.prod (PB 32) (PB 32)) x (.prod (.bytes (Lin10.wireW 1)) (.bytes (Lin10.wireW 1)))) ∧
    (∀ x, qv = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))))) →
      VShpOK P .unit x .fixed) ∧
    (∀ x, qv = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr x)))))))))) →
      VShpOK P (PB 32) x (.bytes (Lin10.wireW 1))) := by
  refine ⟨
    fun u hu => by subst hu; exact hQ.2.2,
    fun u hu => by subst hu; exact hQ.2.2.2.2,
    fun x hx => by subst hx; exact hQ.2.2.2.2.2.2,
    fun x hx => by subst hx; exact hQ.2.2.2.2.2.2.2.2,
    fun x hx => by subst hx; exact hQ.2.2.2.2.2.2.2.2.2.2,
    fun x hx => by subst hx; exact hQ.2.2.2.2.2.2.2.2.2.2.2.2,
    fun x hx => by subst hx; exact hQ.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    fun x hx => by subst hx; exact hQ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    fun x hx => by subst hx; exact hQ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    fun x hx => by subst hx; exact hQ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    fun x hx => by subst hx; exact hQ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    fun x hx => by subst hx; exact hQ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

private theorem evalParams_eq {A B : EvalParams}
    (h1 : A.u0 = B.u0) (h2 : A.u1 = B.u1) (h3 : A.N0 = B.N0)
    (h4 : A.w1 = B.w1) (h5 : A.w2 = B.w2) (h6 : A.w3 = B.w3) (h7 : A.w4 = B.w4)
    (h8 : A.W0 = B.W0) (h9 : A.r0 = B.r0) (h10 : A.r1 = B.r1) : A = B := by
  cases A; cases B; dsimp only at *; subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; rfl

private theorem canonAuHmR_handle_eq (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) :
    (canonAuHmR S b w hw0).handle =
      reSampC (pqBaseSampFn w hw0) (canonPrfHmacC tightWidths (prfHmac1KeyKindProgH S b).handle) :=
  rfl

private theorem mem_gsupp_auHm {w : ℕ} (hw0 : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps pqPrfHmacIface Γ t) (ρ : Env Γ) {v : t.denote}
    (hv : v ∈ gsupp (auHmJ w hw0) (auHmAns w hw0)
      (wireEval (I := auHmJ w hw0) (reSampC (pqBaseSampFn w hw0) cm) ρ)) :
    v ∈ gsupp pqPrfHmacIface hmWorstAns (wireEval cm ρ) := by
  have heq : gsupp (auHmJ w hw0) (auHmAns w hw0)
      (wireEval (I := auHmJ w hw0) (reSampC (pqBaseSampFn w hw0) cm) ρ) =
      gsupp pqPrfHmacIface hmWorstAns (wireEval cm ρ) :=
    gsupp_reSampC_eq_of_deq (I := pqPrfHmacIface) (pqBaseSampFn w hw0) (pqBaseSampFn_deq w hw0)
      hmWorstAns cm ρ
  exact Eq.mp (congrArg (v ∈ ·) heq) hv

private theorem compFitsW_auHm_iff {w : ℕ} (hw0 : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps pqPrfHmacIface Γ t) (ρ : Env Γ) :
    compFitsW (I := auHmJ w hw0) w sEnc (auHmAns w hw0) (reSampC (pqBaseSampFn w hw0) cm) ρ ↔
      compFitsW (I := pqPrfHmacIface) w sEnc hmWorstAns cm ρ :=
  compFitsW_reSampC_iff (I := pqPrfHmacIface) (pqBaseSampFn w hw0)
    (fun sv xv => support_eq_of_evalDistEq (pqBaseSampFn_deq w hw0 sv xv))
    w sEnc hmWorstAns cm ρ

private theorem compQFit_auHm_iff {w : ℕ} (hw0 : 0 < w)
    (Q : (g : pqPrfHmacIface.Tag) → (pqPrfHmacIface.dom g).denote → Prop)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps pqPrfHmacIface Γ t) (ρ : Env Γ) :
    compQFit (I := auHmJ w hw0) (auHmAns w hw0) Q (reSampC (pqBaseSampFn w hw0) cm) ρ ↔
      compQFit (I := pqPrfHmacIface) hmWorstAns Q cm ρ :=
  compQFit_reSampC_iff (I := pqPrfHmacIface) (pqBaseSampFn w hw0)
    (fun sv xv => support_eq_of_evalDistEq (pqBaseSampFn_deq w hw0 sv xv))
    hmWorstAns Q cm ρ

private theorem compQFit_auHmShort_iff {w : ℕ} (hw0 : 0 < w)
    (Q : (g : pqPrfHmacIface.Tag) → (pqPrfHmacIface.dom g).denote → Prop)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps pqPrfHmacIface Γ t) (ρ : Env Γ) :
    compQFit (I := auHmJ w hw0) (auHmShortAns w hw0) Q (reSampC (pqBaseSampFn w hw0) cm) ρ ↔
      compQFit (I := pqPrfHmacIface) (auHmShortAns w hw0 : AnsPred pqPrfHmacIface) Q cm ρ :=
  compQFit_reSampC_iff (I := pqPrfHmacIface) (pqBaseSampFn w hw0)
    (fun sv xv => support_eq_of_evalDistEq (pqBaseSampFn_deq w hw0 sv xv))
    (auHmShortAns w hw0 : AnsPred pqPrfHmacIface) Q cm ρ

set_option linter.style.haveILetI false in
private theorem init_reach_step {S : Setup} {b : QueryBudget} {w n q_cap : ℕ}
    (hSide : AuIntSide S b w n) (hq_cap : q_cap ≤ 2 ^ 20) (hw0 : 0 < w)
    (cInit : Comp pqAtomicOps pqPrfHmacIface [.unit] (.prod .unit HmFullStTy))
    (hCaps : compCapsOK (hmKmax b) (hmN0 S b) cInit)
    (hInit : checkInitB .worst B_byte0 intFpSt cInit = true) :
    ∀ v ∈ gsupp pqPrfHmacIface hmWorstAns (wireEval cInit (.cons () .nil)),
      HmReach2 S b q_cap 0 0 v.2 := by
  letI : BitCodec (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote) :=
    (auHmWS w hw0).domCodec
  letI : BitCodec (Σ q : (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote),
    (wireSpec pqPrfHmacIface).Range q) := (auHmWS w hw0).pairCodec
  let P := hmBaseParams S b q_cap 0 0
  have hPF := hmCompParamsFit (B_byte := B_byte0) (B_ad := B_byte0) (B_arg := B_byte0)
    hSide hq_cap (Nat.zero_le _) ⟨rfl, rfl⟩ bByte0_eval_le
    ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ P rfl rfl rfl rfl rfl rfl (Nat.zero_le _)
  let r := evalCompShp false .worst B_byte0 B_mk0 B_dom0 B_byte0 B_byte0
    L_list0 N_nat0 [.fixed] cInit
  have hInit0 : (r.1 && leShp (sndShp r.2) intFpSt) = true := hInit
  have hInitR1 : r.1 = true := ((Bool.and_eq_true _ _).mp hInit0).1
  obtain ⟨hSupp, _, _, _⟩ := evalCompShp_sound hmWorstAns
    (fun P' hW' => hmWorstAns_vshpOK P' hW') cInit false [.fixed] P (.cons () .nil)
    hPF hCaps (And.intro trivial trivial) hInitR1
  intro v hv
  have hvOut : VShpOK P (.prod .unit HmFullStTy) v r.2 := hSupp v hv
  rcases hr2 : r.2 with _ | _ | _ | _ | ⟨sU, sSt⟩ | _ | _ | _ <;>
    rw [hr2] at hvOut hInit0 <;> try exact False.elim hvOut
  simp only [sndShp, Bool.and_eq_true] at hInit0
  exact vshpOK_mono (Nat.zero_le _) HmFullStTy v.2 intFpSt_meta_ok.1 hInit0.2 hvOut.2

theorem authQenc_arm_kind (S : Setup) (t : AuthQuery S) :
    let qv := (authCodec S).qenc t
    (∀ u, qv = .inl u → (authGame S).kind t = 0) ∧
    (∀ u, qv = .inr (.inl u) → (authGame S).kind t = 0) ∧
    (∀ x, qv = .inr (.inr (.inl x)) → (authGame S).kind t = 0) ∧
    (∀ x, qv = .inr (.inr (.inr (.inl x))) → (authGame S).kind t = 0) ∧
    (∀ x, qv = .inr (.inr (.inr (.inr (.inl x)))) → (authGame S).kind t = 0) ∧
    (∀ x, qv = .inr (.inr (.inr (.inr (.inr (.inl x))))) → (authGame S).kind t = 0) ∧
    (∀ x, qv = .inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))) → (authGame S).kind t = 0) ∧
    (∀ x, qv = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))) → (authGame S).kind t = 0) ∧
    (∀ x, qv = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))) → (authGame S).kind t ≠ 0) ∧
    (∀ x, qv = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))))) → (authGame S).kind t ≠ 0) ∧
    (∀ x, qv = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))))) → (authGame S).kind t = 0) ∧
    (∀ x, qv = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr x)))))))))) → (authGame S).kind t = 0) := by
  intro qv
  dsimp only [qv]
  cases t <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intro _ h <;>
    dsimp only [authCodec, authQenc, authGame, authQueryKind, isAuthOnlineQuery] at h ⊢ <;>
    first | exact rfl | exact Nat.one_ne_zero | nomatch h

private theorem stOut0_reach {S : Setup} {b : QueryBudget} {q_cap c0 c1 : ℕ} {P : EvalParams}
    (hu0 : P.u0 = c0) (hu1 : P.u1 = c1) (hN0 : P.N0 = hmN0 S b)
    (hW0 : P.W0 = q_cap / 9) (hr0 : P.r0 = 0) (hr1 : P.r1 = 0)
    (v2 : HmFullStTy.denote) (hv2 : VShpOK P HmFullStTy v2 (shiftU0Shp intFpSt)) :
    HmReach2 S b q_cap (c0 + 1) c1 v2 := by
  have h0 := vshpOK_w14Free P 0 0 0 0 HmFullStTy v2 w14Free_shiftU0_fp hv2
  have heq : { P with w1 := 0, w2 := 0, w3 := 0, w4 := 0 } = hmBaseParams S b q_cap c0 c1 :=
    evalParams_eq hu0 hu1 hN0 rfl rfl rfl rfl hW0 hr0 hr1
  rw [heq] at h0
  exact (vshpOK_shiftU0_iff (hmBaseParams S b q_cap c0 c1) HmFullStTy v2 intFpSt).mp h0

private theorem stOut1_reach {S : Setup} {b : QueryBudget} {q_cap c0 c1 : ℕ} {P : EvalParams}
    (hu0 : P.u0 = c0) (hu1 : P.u1 = c1) (hN0 : P.N0 = hmN0 S b)
    (hW0 : P.W0 = q_cap / 9) (hr0 : P.r0 = 0) (hr1 : P.r1 = 0)
    (v2 : HmFullStTy.denote) (hv2 : VShpOK P HmFullStTy v2 (shiftU1Shp intFpSt)) :
    HmReach2 S b q_cap c0 (c1 + 1) v2 := by
  have h0 := vshpOK_w14Free P 0 0 0 0 HmFullStTy v2 w14Free_shiftU1_fp hv2
  have heq : { P with w1 := 0, w2 := 0, w3 := 0, w4 := 0 } = hmBaseParams S b q_cap c0 c1 :=
    evalParams_eq hu0 hu1 hN0 rfl rfl rfl rfl hW0 hr0 hr1
  rw [heq] at h0
  exact (vshpOK_shiftU1_iff (hmBaseParams S b q_cap c0 c1) HmFullStTy v2 intFpSt).mp h0

private structure ReachStepPost (S : Setup) (b : QueryBudget) (n q_cap c0 c1 : ℕ)
    (t : AuthQuery S) (v : ((authCodec S).R.prod HmFullStTy).denote) : Prop where
  out :
    (if (authGame S).kind t = 0 then HmReach2 S b q_cap (c0 + 1) c1 v.2
     else HmReach2 S b q_cap c0 (c1 + 1) v.2) ∧
    (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤
      if (authGame S).kind t = 0 then n + 8 * 2 ^ 23 + 2048 else 3000

set_option linter.style.haveILetI false in
private theorem arm_supp_u0 {S : Setup} {b : QueryBudget} {w n q_cap c0 c1 : ℕ}
    (hSide : AuIntSide S b w n) (hq_cap : q_cap ≤ 2 ^ 20) (hcLe : c0 + c1 ≤ b.q_total)
    {argT : Ty pqAtomicSig} {argShp : VShp} {B_resp : Lin10}
    (cArm : Comp pqAtomicOps pqPrfHmacIface [argT, HmFullStTy, (authCodec S).Q]
      (.prod (authCodec S).R HmFullStTy))
    (hCaps : compCapsOK (hmKmax b) (hmN0 S b) cArm)
    (hArm : checkArmB .worst B_byte0 B_ad_worst intFpSt (shiftU0Shp intFpSt) B_resp argShp cArm = true)
    (hResp : checkArmRespB 67108864 argShp cArm = true)
    (P : EvalParams)
    (hu0 : P.u0 = c0) (hu1 : P.u1 = c1) (hN0 : P.N0 = hmN0 S b)
    (hW0 : P.W0 = q_cap / 9) (hr0 : P.r0 = 0) (hr1 : P.r1 = 0)
    (hW : P.w1 + P.w2 + P.w3 + P.w4 ≤ P.W0)
    {s : HmFullStTy.denote} {t : AuthQuery S}
    (hSt : VShpOK P HmFullStTy s intFpSt)
    (hQ : VShpOK P (authCodec S).Q ((authCodec S).qenc t) qFullShp)
    (hk0 : (authGame S).kind t = 0)
    {x : argT.denote} (hArg : VShpOK P argT x argShp) :
    ∀ w0 ∈ gsupp pqPrfHmacIface hmWorstAns
      (wireEval cArm (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil)))),
      NoDhSecretsAuth w0.1 → ReachStepPost S b n q_cap c0 c1 t w0 := by
  intro w0 hw0' hno'
  obtain ⟨hs', hr'⟩ := (arm_worst_step hSide hq_cap hcLe cArm hCaps hArm hResp wf_shiftU0_fp
    P hu0 hu1 hN0 hW0 hr0 hr1 hW hArg hSt hQ).1 w0 hw0'
  have hrdec : (authCodec S).rdec t w0.1 = authRdec w0.1 := rfl
  refine ⟨?_⟩
  simp only [hk0, ↓reduceIte, hrdec]
  exact ⟨stOut0_reach hu0 hu1 hN0 hW0 hr0 hr1 _ hs', le_trans (hr' hno') (by omega)⟩

set_option linter.style.haveILetI false in
private theorem arm_supp_u1 {S : Setup} {b : QueryBudget} {w n q_cap c0 c1 : ℕ}
    (hSide : AuIntSide S b w n) (hq_cap : q_cap ≤ 2 ^ 20) (hcLe : c0 + c1 ≤ b.q_total)
    {argT : Ty pqAtomicSig} {argShp : VShp} {B_resp : Lin10}
    (cArm : Comp pqAtomicOps pqPrfHmacIface [argT, HmFullStTy, (authCodec S).Q]
      (.prod (authCodec S).R HmFullStTy))
    (hCaps : compCapsOK (hmKmax b) (hmN0 S b) cArm)
    (hArm : checkArmB .worst B_byte0 B_ad_worst intFpSt (shiftU1Shp intFpSt) B_resp argShp cArm = true)
    (hResp : checkArmRespB 3000 argShp cArm = true)
    (P : EvalParams)
    (hu0 : P.u0 = c0) (hu1 : P.u1 = c1) (hN0 : P.N0 = hmN0 S b)
    (hW0 : P.W0 = q_cap / 9) (hr0 : P.r0 = 0) (hr1 : P.r1 = 0)
    (hW : P.w1 + P.w2 + P.w3 + P.w4 ≤ P.W0)
    {s : HmFullStTy.denote} {t : AuthQuery S}
    (hSt : VShpOK P HmFullStTy s intFpSt)
    (hQ : VShpOK P (authCodec S).Q ((authCodec S).qenc t) qFullShp)
    (hkn : (authGame S).kind t ≠ 0)
    {x : argT.denote} (hArg : VShpOK P argT x argShp) :
    ∀ w0 ∈ gsupp pqPrfHmacIface hmWorstAns
      (wireEval cArm (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil)))),
      NoDhSecretsAuth w0.1 → ReachStepPost S b n q_cap c0 c1 t w0 := by
  intro w0 hw0' hno'
  obtain ⟨hs', hr'⟩ := (arm_worst_step hSide hq_cap hcLe cArm hCaps hArm hResp wf_shiftU1_fp
    P hu0 hu1 hN0 hW0 hr0 hr1 hW hArg hSt hQ).1 w0 hw0'
  have hrdec : (authCodec S).rdec t w0.1 = authRdec w0.1 := rfl
  refine ⟨?_⟩
  simp only [hkn, ↓reduceIte, hrdec]
  exact ⟨stOut1_reach hu0 hu1 hN0 hW0 hr0 hr1 _ hs', hr' hno'⟩

private theorem dispatch_worst_supp {S : Setup} {b : QueryBudget} {n q_cap c0 c1 : ℕ}
    (s : HmFullStTy.denote) (t : AuthQuery S)
    (a1 a2 : Comp pqAtomicOps pqPrfHmacIface [.nat, HmFullStTy, (authCodec S).Q] (.prod (authCodec S).R HmFullStTy))
    (a3 : Comp pqAtomicOps pqPrfHmacIface [.prod .nat .nat, HmFullStTy, (authCodec S).Q] (.prod (authCodec S).R HmFullStTy))
    (a4 : Comp pqAtomicOps pqPrfHmacIface [.prod .nat (.prod .nat .nat), HmFullStTy, (authCodec S).Q] (.prod (authCodec S).R HmFullStTy))
    (a5 a6 : Comp pqAtomicOps pqPrfHmacIface [authSendQAtomicTy, HmFullStTy, (authCodec S).Q] (.prod (authCodec S).R HmFullStTy))
    (a7 a8 : Comp pqAtomicOps pqPrfHmacIface [authRecvQAtomicTy, HmFullStTy, (authCodec S).Q] (.prod (authCodec S).R HmFullStTy))
    (a9 : Comp pqAtomicOps pqPrfHmacIface [PB 192, HmFullStTy, (authCodec S).Q] (.prod (authCodec S).R HmFullStTy))
    (a10 : Comp pqAtomicOps pqPrfHmacIface [.prod (PB 32) (PB 32), HmFullStTy, (authCodec S).Q] (.prod (authCodec S).R HmFullStTy))
    (a11 : Comp pqAtomicOps pqPrfHmacIface [.unit, HmFullStTy, (authCodec S).Q] (.prod (authCodec S).R HmFullStTy))
    (a12 : Comp pqAtomicOps pqPrfHmacIface [PB 32, HmFullStTy, (authCodec S).Q] (.prod (authCodec S).R HmFullStTy))
    (s1 : ∀ u, (authCodec S).qenc t = .inl u → ∀ w0 ∈ gsupp pqPrfHmacIface hmWorstAns (wireEval a1 (.cons u (.cons s (.cons ((authCodec S).qenc t) .nil)))), NoDhSecretsAuth w0.1 → ReachStepPost S b n q_cap c0 c1 t w0)
    (s2 : ∀ u, (authCodec S).qenc t = .inr (.inl u) → ∀ w0 ∈ gsupp pqPrfHmacIface hmWorstAns (wireEval a2 (.cons u (.cons s (.cons ((authCodec S).qenc t) .nil)))), NoDhSecretsAuth w0.1 → ReachStepPost S b n q_cap c0 c1 t w0)
    (s3 : ∀ x, (authCodec S).qenc t = .inr (.inr (.inl x)) → ∀ w0 ∈ gsupp pqPrfHmacIface hmWorstAns (wireEval a3 (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil)))), NoDhSecretsAuth w0.1 → ReachStepPost S b n q_cap c0 c1 t w0)
    (s4 : ∀ x, (authCodec S).qenc t = .inr (.inr (.inr (.inl x))) → ∀ w0 ∈ gsupp pqPrfHmacIface hmWorstAns (wireEval a4 (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil)))), NoDhSecretsAuth w0.1 → ReachStepPost S b n q_cap c0 c1 t w0)
    (s5 : ∀ x, (authCodec S).qenc t = .inr (.inr (.inr (.inr (.inl x)))) → ∀ w0 ∈ gsupp pqPrfHmacIface hmWorstAns (wireEval a5 (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil)))), NoDhSecretsAuth w0.1 → ReachStepPost S b n q_cap c0 c1 t w0)
    (s6 : ∀ x, (authCodec S).qenc t = .inr (.inr (.inr (.inr (.inr (.inl x))))) → ∀ w0 ∈ gsupp pqPrfHmacIface hmWorstAns (wireEval a6 (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil)))), NoDhSecretsAuth w0.1 → ReachStepPost S b n q_cap c0 c1 t w0)
    (s7 : ∀ x, (authCodec S).qenc t = .inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))) → ∀ w0 ∈ gsupp pqPrfHmacIface hmWorstAns (wireEval a7 (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil)))), NoDhSecretsAuth w0.1 → ReachStepPost S b n q_cap c0 c1 t w0)
    (s8 : ∀ x, (authCodec S).qenc t = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))) → ∀ w0 ∈ gsupp pqPrfHmacIface hmWorstAns (wireEval a8 (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil)))), NoDhSecretsAuth w0.1 → ReachStepPost S b n q_cap c0 c1 t w0)
    (s9 : ∀ x, (authCodec S).qenc t = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))) → ∀ w0 ∈ gsupp pqPrfHmacIface hmWorstAns (wireEval a9 (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil)))), NoDhSecretsAuth w0.1 → ReachStepPost S b n q_cap c0 c1 t w0)
    (s10 : ∀ x, (authCodec S).qenc t = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))))) → ∀ w0 ∈ gsupp pqPrfHmacIface hmWorstAns (wireEval a10 (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil)))), NoDhSecretsAuth w0.1 → ReachStepPost S b n q_cap c0 c1 t w0)
    (s11 : ∀ x, (authCodec S).qenc t = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))))) → ∀ w0 ∈ gsupp pqPrfHmacIface hmWorstAns (wireEval a11 (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil)))), NoDhSecretsAuth w0.1 → ReachStepPost S b n q_cap c0 c1 t w0)
    (s12 : ∀ x, (authCodec S).qenc t = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr x)))))))))) → ∀ w0 ∈ gsupp pqPrfHmacIface hmWorstAns (wireEval a12 (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil)))), NoDhSecretsAuth w0.1 → ReachStepPost S b n q_cap c0 c1 t w0)
    (v : ((authCodec S).R.prod HmFullStTy).denote)
    (hv1 : v ∈ gsupp pqPrfHmacIface hmWorstAns
      (wireEval (dispatchAuthQ .v1 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12)
        (.cons s (.cons ((authCodec S).qenc t) .nil))))
    (hno : NoDhSecretsAuth v.1) :
    ReachStepPost S b n q_cap c0 c1 t v :=
  gsupp_dispatchAuthQ (Γ := [HmFullStTy, (authCodec S).Q])
    (out := .prod (authCodec S).R HmFullStTy)
    hmWorstAns .v1 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
    (.cons s (.cons ((authCodec S).qenc t) .nil))
    (P := fun v' => NoDhSecretsAuth v'.1 → ReachStepPost S b n q_cap c0 c1 t v')
    s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 v hv1 hno

private theorem handle_to_dispatch_supp {S : Setup} {b : QueryBudget} {w : ℕ} (hw0 : 0 < w)
    (s : HmFullStTy.denote) (qv : (authCodec S).Q.denote)
    {v : ((authCodec S).R.prod HmFullStTy).denote}
    (hv : v ∈ gsupp (auHmJ w hw0) (auHmAns w hw0)
      (wireEval (I := auHmJ w hw0) (canonAuHmR S b w hw0).handle (.cons s (.cons qv .nil)))) :
    v ∈ gsupp pqPrfHmacIface hmWorstAns
      (wireEval (dispatchAuthQ (Γ := [HmFullStTy, (authCodec S).Q]) .v1
        (canonPrfHmacC tightWidths (hmArm1 S (AuthKindFuels.ofBudget S b)))
        (canonPrfHmacC tightWidths (hmArm2 S (AuthKindFuels.ofBudget S b)))
        (canonPrfHmacC tightWidths (hmArm3 S (AuthKindFuels.ofBudget S b)))
        (canonPrfHmacC tightWidths (hmArm4 S (AuthKindFuels.ofBudget S b)))
        (canonPrfHmacC tightWidths (hmArm5 S (AuthKindFuels.ofBudget S b)))
        (canonPrfHmacC tightWidths (hmArm6 S (AuthKindFuels.ofBudget S b)))
        (canonPrfHmacC tightWidths (hmArm7 S (AuthKindFuels.ofBudget S b)))
        (canonPrfHmacC tightWidths (hmArm8 S (AuthKindFuels.ofBudget S b)))
        (canonPrfHmacC tightWidths (hmArm9 S (AuthKindFuels.ofBudget S b)))
        (canonPrfHmacC tightWidths (hmArm10 S (AuthKindFuels.ofBudget S b)))
        (canonPrfHmacC tightWidths (hmArm11 S))
        (canonPrfHmacC tightWidths (hmArm12 S))) (.cons s (.cons qv .nil))) ∧
    NoDhSecretsAuth v.1 := by
  have hvRe : v ∈ gsupp (auHmJ w hw0) (auHmAns w hw0)
      (wireEval (I := auHmJ w hw0)
        (reSampC (pqBaseSampFn w hw0) (canonPrfHmacC tightWidths (prfHmac1KeyKindProgH S b).handle))
        (.cons s (.cons qv .nil))) :=
    Eq.mp (congrArg (fun c => v ∈ gsupp (auHmJ w hw0) (auHmAns w hw0)
      (wireEval (I := auHmJ w hw0) c (.cons s (.cons qv .nil))))
      (canonAuHmR_handle_eq S b w hw0)) hv
  have hv1 := mem_gsupp_auHm hw0 (canonPrfHmacC tightWidths (prfHmac1KeyKindProgH S b).handle)
    (.cons s (.cons qv .nil)) hvRe
  refine ⟨?_, canonHandle_noDhSecrets S b s qv v hv1⟩
  exact Eq.mp (congrArg
    (fun c => v ∈ gsupp pqPrfHmacIface hmWorstAns (wireEval c (.cons s (.cons qv .nil))))
    (canonHandle_eq_dispatch S b)) hv1

private theorem hmQuery_stP {S : Setup} {b : QueryBudget} {q_cap c0 c1 : ℕ}
    (hFit : _root_.SignalPqxdh.SetupFits32 S) {s : HmFullStTy.denote} {t : AuthQuery S}
    (hlen : ((authGame S).encQ t).length ≤ q_cap) (hR : HmReach2 S b q_cap c0 c1 s) :
    let P := hmQueryParams S b q_cap c0 c1 t
    VShpOK P HmFullStTy s intFpSt := by
  intro P
  obtain ⟨hu0, hu1, hN0, hW0, hr0, hr1, _, _⟩ := hmQueryParams_props (b := b) (c0 := c0) (c1 := c1) hFit t hlen
  have h0 := vshpOK_w14Free (hmBaseParams S b q_cap c0 c1) P.w1 P.w2 P.w3 P.w4 HmFullStTy s intFpSt_meta_ok.2.2.1 hR
  have heq : { hmBaseParams S b q_cap c0 c1 with w1 := P.w1, w2 := P.w2, w3 := P.w3, w4 := P.w4 } = P :=
    evalParams_eq hu0.symm hu1.symm hN0.symm rfl rfl rfl rfl hW0.symm hr0.symm hr1.symm
  rwa [heq] at h0

set_option linter.constructorNameAsVariable false in
set_option linter.style.haveILetI false in
private theorem handle_worst_supp {S : Setup} {b : QueryBudget} {w n q_cap c0 c1 : ℕ}
    (hSide : AuIntSide S b w n) (hq_cap : q_cap ≤ 2 ^ 20) (hc : c0 + c1 < b.q_total)
    (hw0 : 0 < w) (s : HmFullStTy.denote) (t : AuthQuery S)
    (hlen : ((authGame S).encQ t).length ≤ q_cap) (hR : HmReach2 S b q_cap c0 c1 s) :
    ∀ v ∈ gsupp (auHmJ w hw0) (auHmAns w hw0)
      (wireEval (I := auHmJ w hw0) (canonAuHmR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil))),
      (if (authGame S).kind t = 0 then HmReach2 S b q_cap (c0 + 1) c1 v.2
       else HmReach2 S b q_cap c0 (c1 + 1) v.2) ∧
      (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤
        if (authGame S).kind t = 0 then n + 8 * 2 ^ 23 + 2048 else 3000 := by
  have hcLe : c0 + c1 ≤ b.q_total := le_of_lt hc
  have hq192 := q_total_le_two_pow_192_of_ramWidthOK hSide.1 hSide.2.2.2
  let P := hmQueryParams S b q_cap c0 c1 t
  obtain ⟨hu0, hu1, hN0, hW0, hr0, hr1, hW, hQ⟩ := hmQueryParams_props (b := b) (c0 := c0) (c1 := c1) hSide.2.2.1 t hlen
  have hStP := hmQuery_stP hSide.2.2.1 hlen hR
  obtain ⟨_, _, cp1, cp2, cp3, cp4, cp5, cp6, cp7, cp8, cp9, cp10, cp11, cp12⟩ := hmCanon_capsOK S b hq192
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12⟩ := hmArms_worst_ok S (AuthKindFuels.ofBudget S b)
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12⟩ := hmArms_respMax_ok S (AuthKindFuels.ofBudget S b)
  have hQA := qenc_arm_vshpOK hQ
  have hK := authQenc_arm_kind S t
  intro v hv
  obtain ⟨hvDisp, hno⟩ := handle_to_dispatch_supp hw0 s ((authCodec S).qenc t) hv
  exact (dispatch_worst_supp (n := n) s t _ _ _ _ _ _ _ _ _ _ _ _
    (fun u hu => arm_supp_u0 hSide hq_cap hcLe _ cp1 w1 m1 P hu0 hu1 hN0 hW0 hr0 hr1 hW hStP hQ (hK.1 u hu) (hQA.1 u hu))
    (fun u hu => arm_supp_u0 hSide hq_cap hcLe _ cp2 w2 m2 P hu0 hu1 hN0 hW0 hr0 hr1 hW hStP hQ (hK.2.1 u hu) (hQA.2.1 u hu))
    (fun x hx => arm_supp_u0 hSide hq_cap hcLe _ cp3 w3 m3 P hu0 hu1 hN0 hW0 hr0 hr1 hW hStP hQ (hK.2.2.1 x hx) (hQA.2.2.1 x hx))
    (fun x hx => arm_supp_u0 hSide hq_cap hcLe _ cp4 w4 m4 P hu0 hu1 hN0 hW0 hr0 hr1 hW hStP hQ (hK.2.2.2.1 x hx) (hQA.2.2.2.1 x hx))
    (fun x hx => arm_supp_u0 hSide hq_cap hcLe _ cp5 w5 m5 P hu0 hu1 hN0 hW0 hr0 hr1 hW hStP hQ (hK.2.2.2.2.1 x hx) (hQA.2.2.2.2.1 x hx))
    (fun x hx => arm_supp_u0 hSide hq_cap hcLe _ cp6 w6 m6 P hu0 hu1 hN0 hW0 hr0 hr1 hW hStP hQ (hK.2.2.2.2.2.1 x hx) (hQA.2.2.2.2.2.1 x hx))
    (fun x hx => arm_supp_u0 hSide hq_cap hcLe _ cp7 w7 m7 P hu0 hu1 hN0 hW0 hr0 hr1 hW hStP hQ (hK.2.2.2.2.2.2.1 x hx) (hQA.2.2.2.2.2.2.1 x hx))
    (fun x hx => arm_supp_u0 hSide hq_cap hcLe _ cp8 w8 m8 P hu0 hu1 hN0 hW0 hr0 hr1 hW hStP hQ (hK.2.2.2.2.2.2.2.1 x hx) (hQA.2.2.2.2.2.2.2.1 x hx))
    (fun x hx => arm_supp_u1 hSide hq_cap hcLe _ cp9 w9 m9 P hu0 hu1 hN0 hW0 hr0 hr1 hW hStP hQ (hK.2.2.2.2.2.2.2.2.1 x hx) (hQA.2.2.2.2.2.2.2.2.1 x hx))
    (fun x hx => arm_supp_u1 hSide hq_cap hcLe _ cp10 w10 m10 P hu0 hu1 hN0 hW0 hr0 hr1 hW hStP hQ (hK.2.2.2.2.2.2.2.2.2.1 x hx) (hQA.2.2.2.2.2.2.2.2.2.1 x hx))
    (fun x hx => arm_supp_u0 hSide hq_cap hcLe _ cp11 w11 m11 P hu0 hu1 hN0 hW0 hr0 hr1 hW hStP hQ (hK.2.2.2.2.2.2.2.2.2.2.1 x hx) (hQA.2.2.2.2.2.2.2.2.2.2.1 x hx))
    (fun x hx => arm_supp_u0 hSide hq_cap hcLe _ cp12 w12 m12 P hu0 hu1 hN0 hW0 hr0 hr1 hW hStP hQ (hK.2.2.2.2.2.2.2.2.2.2.2 x hx) (hQA.2.2.2.2.2.2.2.2.2.2.2 x hx))
    v hvDisp hno).out

set_option linter.constructorNameAsVariable false in
set_option linter.style.haveILetI false in
private theorem handle_worst_fits_qfit {S : Setup} {b : QueryBudget} {w n q_cap c0 c1 : ℕ}
    (hSide : AuIntSide S b w n) (hq_cap : q_cap ≤ 2 ^ 20) (hc : c0 + c1 < b.q_total)
    (hw0 : 0 < w) (s : HmFullStTy.denote) (t : AuthQuery S)
    (hlen : ((authGame S).encQ t).length ≤ q_cap) (hR : HmReach2 S b q_cap c0 c1 s) :
    compFitsW w sEnc (auHmAns w hw0) (canonAuHmR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) ∧
    compQFit (auHmAns w hw0) (AuthHmDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
      (canonAuHmR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) := by
  have hq192 := q_total_le_two_pow_192_of_ramWidthOK hSide.1 hSide.2.2.2
  let P := hmQueryParams S b q_cap c0 c1 t
  obtain ⟨hu0, hu1, hN0, hW0, hr0, hr1, hW, hQ⟩ := hmQueryParams_props (b := b) (c0 := c0) (c1 := c1) hSide.2.2.1 t hlen
  have hStP := hmQuery_stP hSide.2.2.1 hlen hR
  obtain ⟨_, _, cp1, cp2, cp3, cp4, cp5, cp6, cp7, cp8, cp9, cp10, cp11, cp12⟩ := hmCanon_capsOK S b hq192
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12⟩ := hmArms_worst_ok S (AuthKindFuels.ofBudget S b)
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12⟩ := hmArms_respMax_ok S (AuthKindFuels.ofBudget S b)
  have hQA := qenc_arm_vshpOK hQ
  have hcLe : c0 + c1 ≤ b.q_total := le_of_lt hc
  refine ⟨?_, ?_⟩
  · refine (compFitsW_auHm_iff hw0 (canonPrfHmacC tightWidths (prfHmac1KeyKindProgH S b).handle) _).mpr ?_
    rw [canonHandle_eq_dispatch S b]; apply compFitsW_dispatchAuthQ
    · trivial
    all_goals first
      | exact fun u hu => (arm_worst_step hSide hq_cap hcLe _ cp1 w1 m1 wf_shiftU0_fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.1 u hu) hStP hQ).2.1
      | exact fun u hu => (arm_worst_step hSide hq_cap hcLe _ cp2 w2 m2 wf_shiftU0_fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.1 u hu) hStP hQ).2.1
      | exact fun x hx => (arm_worst_step hSide hq_cap hcLe _ cp3 w3 m3 wf_shiftU0_fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.1 x hx) hStP hQ).2.1
      | exact fun x hx => (arm_worst_step hSide hq_cap hcLe _ cp4 w4 m4 wf_shiftU0_fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.1 x hx) hStP hQ).2.1
      | exact fun x hx => (arm_worst_step hSide hq_cap hcLe _ cp5 w5 m5 wf_shiftU0_fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.1 x hx) hStP hQ).2.1
      | exact fun x hx => (arm_worst_step hSide hq_cap hcLe _ cp6 w6 m6 wf_shiftU0_fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.1 x hx) hStP hQ).2.1
      | exact fun x hx => (arm_worst_step hSide hq_cap hcLe _ cp7 w7 m7 wf_shiftU0_fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.1 x hx) hStP hQ).2.1
      | exact fun x hx => (arm_worst_step hSide hq_cap hcLe _ cp8 w8 m8 wf_shiftU0_fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.2.1 x hx) hStP hQ).2.1
      | exact fun x hx => (arm_worst_step hSide hq_cap hcLe _ cp9 w9 m9 wf_shiftU1_fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.2.2.1 x hx) hStP hQ).2.1
      | exact fun x hx => (arm_worst_step hSide hq_cap hcLe _ cp10 w10 m10 wf_shiftU1_fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.2.2.2.1 x hx) hStP hQ).2.1
      | exact fun x hx => (arm_worst_step hSide hq_cap hcLe _ cp11 w11 m11 wf_shiftU0_fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.2.2.2.2.1 x hx) hStP hQ).2.1
      | exact fun x hx => (arm_worst_step hSide hq_cap hcLe _ cp12 w12 m12 wf_shiftU0_fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.2.2.2.2.2 x hx) hStP hQ).2.1
  · refine (compQFit_auHm_iff hw0 (AuthHmDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) (canonPrfHmacC tightWidths (prfHmac1KeyKindProgH S b).handle) _).mpr ?_
    rw [canonHandle_eq_dispatch S b]
    exact compQFit_dispatchAuthQ hmWorstAns (AuthHmDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) .v1 _ _ _ _ _ _ _ _ _ _ _ _ _
      (fun u hu => (arm_worst_step hSide hq_cap hcLe _ cp1 w1 m1 wf_shiftU0_fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.1 u hu) hStP hQ).2.2)
      (fun u hu => (arm_worst_step hSide hq_cap hcLe _ cp2 w2 m2 wf_shiftU0_fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.1 u hu) hStP hQ).2.2)
      (fun x hx => (arm_worst_step hSide hq_cap hcLe _ cp3 w3 m3 wf_shiftU0_fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.1 x hx) hStP hQ).2.2)
      (fun x hx => (arm_worst_step hSide hq_cap hcLe _ cp4 w4 m4 wf_shiftU0_fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.1 x hx) hStP hQ).2.2)
      (fun x hx => (arm_worst_step hSide hq_cap hcLe _ cp5 w5 m5 wf_shiftU0_fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.1 x hx) hStP hQ).2.2)
      (fun x hx => (arm_worst_step hSide hq_cap hcLe _ cp6 w6 m6 wf_shiftU0_fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.1 x hx) hStP hQ).2.2)
      (fun x hx => (arm_worst_step hSide hq_cap hcLe _ cp7 w7 m7 wf_shiftU0_fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.1 x hx) hStP hQ).2.2)
      (fun x hx => (arm_worst_step hSide hq_cap hcLe _ cp8 w8 m8 wf_shiftU0_fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.2.1 x hx) hStP hQ).2.2)
      (fun x hx => (arm_worst_step hSide hq_cap hcLe _ cp9 w9 m9 wf_shiftU1_fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.2.2.1 x hx) hStP hQ).2.2)
      (fun x hx => (arm_worst_step hSide hq_cap hcLe _ cp10 w10 m10 wf_shiftU1_fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.2.2.2.1 x hx) hStP hQ).2.2)
      (fun x hx => (arm_worst_step hSide hq_cap hcLe _ cp11 w11 m11 wf_shiftU0_fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.2.2.2.2.1 x hx) hStP hQ).2.2)
      (fun x hx => (arm_worst_step hSide hq_cap hcLe _ cp12 w12 m12 wf_shiftU0_fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.2.2.2.2.2 x hx) hStP hQ).2.2)

set_option linter.constructorNameAsVariable false in
set_option linter.style.haveILetI false in
private theorem handle_short_qfit_on {S : Setup} {b : QueryBudget} {w n q_cap c0 c1 : ℕ}
    (hSide : AuIntSide S b w n) (hq_cap : q_cap ≤ 2 ^ 20) (hc : c0 + c1 < b.q_total)
    (hw0 : 0 < w) (s : HmFullStTy.denote) (t : AuthQuery S)
    (hk0 : (authGame S).kind t = 0) (hlen : ((authGame S).encQ t).length ≤ q_cap)
    (hR : HmReach2 S b q_cap c0 c1 s) :
    compQFit (auHmShortAns w hw0) AuHmShortDom (canonAuHmR S b w hw0).handle
      (.cons s (.cons ((authCodec S).qenc t) .nil)) := by
  have hq192 := q_total_le_two_pow_192_of_ramWidthOK hSide.1 hSide.2.2.2
  let P := hmQueryParams S b q_cap c0 c1 t
  obtain ⟨hu0, hu1, hN0, hW0, hr0, hr1, hW, hQ⟩ := hmQueryParams_props (b := b) (c0 := c0) (c1 := c1) hSide.2.2.1 t hlen
  have hStP := hmQuery_stP hSide.2.2.1 hlen hR
  obtain ⟨_, _, cp1, cp2, cp3, cp4, cp5, cp6, cp7, cp8, _, _, cp11, cp12⟩ := hmCanon_capsOK S b hq192
  obtain ⟨sh1, sh2, sh3, sh4, sh5, sh6, sh7, sh8, sh11, sh12⟩ := hmArms_short_ok S (AuthKindFuels.ofBudget S b)
  have hQA := qenc_arm_vshpOK hQ
  have hcLe : c0 + c1 ≤ b.q_total := le_of_lt hc
  have hNoRo :
      (∀ x, ((authCodec S).qenc t) ≠ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))))) ∧
      (∀ x, ((authCodec S).qenc t) ≠ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))))) := by
    cases t <;> refine ⟨fun _ h => ?_, fun _ h => ?_⟩ <;>
      dsimp only [authCodec, authQenc, authGame, authQueryKind, isAuthOnlineQuery] at hk0 h <;>
      first | exact absurd hk0 Nat.one_ne_zero | nomatch h
  refine (compQFit_auHmShort_iff hw0 AuHmShortDom (canonPrfHmacC tightWidths (prfHmac1KeyKindProgH S b).handle) _).mpr ?_
  rw [canonHandle_eq_dispatch S b]
  exact compQFit_dispatchAuthQ _ AuHmShortDom .v1 _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun u hu => arm_short_qfit hSide hq_cap hcLe hw0 _ cp1 sh1 P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.1 u hu) hStP hQ)
    (fun u hu => arm_short_qfit hSide hq_cap hcLe hw0 _ cp2 sh2 P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.1 u hu) hStP hQ)
    (fun x hx => arm_short_qfit hSide hq_cap hcLe hw0 _ cp3 sh3 P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.1 x hx) hStP hQ)
    (fun x hx => arm_short_qfit hSide hq_cap hcLe hw0 _ cp4 sh4 P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.1 x hx) hStP hQ)
    (fun x hx => arm_short_qfit hSide hq_cap hcLe hw0 _ cp5 sh5 P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.1 x hx) hStP hQ)
    (fun x hx => arm_short_qfit hSide hq_cap hcLe hw0 _ cp6 sh6 P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.1 x hx) hStP hQ)
    (fun x hx => arm_short_qfit hSide hq_cap hcLe hw0 _ cp7 sh7 P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.1 x hx) hStP hQ)
    (fun x hx => arm_short_qfit hSide hq_cap hcLe hw0 _ cp8 sh8 P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.2.1 x hx) hStP hQ)
    (fun x hx => False.elim (hNoRo.1 x hx)) (fun x hx => False.elim (hNoRo.2 x hx))
    (fun x hx => arm_short_qfit hSide hq_cap hcLe hw0 _ cp11 sh11 P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.2.2.2.2.1 x hx) hStP hQ)
    (fun x hx => arm_short_qfit hSide hq_cap hcLe hw0 _ cp12 sh12 P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.2.2.2.2.2 x hx) hStP hQ)

set_option linter.style.haveILetI false in
/-- Assemble `AuHmDynReachG` at `(AuthHmDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17), AuHmShortDom, q_cap)`
under `AuIntSide S b w n` and `q_cap ≤ 2 ^ 20`, taking only the 3 `exactX` bounds `(xInit, xStep,
xFin)` on `HmReach2 S b q_cap`. -/
def auHmDynReachG_of_exactX (S : Setup) (b : QueryBudget) {w n q_cap : ℕ}
    (hSide : AuIntSide S b w n) (hq_cap : q_cap ≤ 2 ^ 20)
    (hxInit :
      let hw0 : 0 < w := by have := hSide.1.1; omega
      exactX (auHmAns w hw0) (pqAuthEMF w) (pqECNatPrfHmacG w hw0 authAnsCap)
        (canonAuHmR S b w hw0).init (.cons () .nil) ≤ 1000000000)
    (hxStep :
      let hw0 : 0 < w := by have := hSide.1.1; omega
      ∀ {c0 c1 : ℕ} {s : (canonAuHmR S b w hw0).σ.denote} {t : AuthQuery S},
        c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < b.q_total →
        ((authGame S).kind t = 0 → c0 < authKindCounts b 0) →
        ((authGame S).kind t ≠ 0 → c1 < authKindCounts b 1) →
        ((authGame S).encQ t).length ≤ q_cap →
        HmReach2 S b q_cap c0 c1 s →
        exactX (auHmAns w hw0) (pqAuthEMF w) (pqECNatPrfHmacG w hw0 authAnsCap)
          (canonAuHmR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
          if (authGame S).kind t = 0 then
            min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
              (8800 * (canonAuthSplitNums S b).int.cOn +
                4000000000 * (authKindCounts b 0 + 1) + 150 * (n + 1))
          else
            min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
              (10000 * (canonAuthSplitNums S b).int.cOff + 30 * (n + 1) + 400000000))
    (hxFin :
      let hw0 : 0 < w := by have := hSide.1.1; omega
      ∀ {c0 c1 : ℕ} {s : (canonAuHmR S b w hw0).σ.denote} (bv : Bool),
        c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 ≤ b.q_total →
        HmReach2 S b q_cap c0 c1 s →
        exactX (auHmAns w hw0) (pqAuthEMF w) (pqECNatPrfHmacG w hw0 authAnsCap)
          (canonAuHmR S b w hw0).finish (.cons s (.cons bv .nil)) ≤
          (canonAuthHeadlineFuels S b n).intXF) :
    AuHmDynReachG S b (AuthHmDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) AuHmShortDom q_cap hSide where
  Reach2 := HmReach2 S b q_cap
  reachInit := by
    intro hw0 v hv
    have hq192 := q_total_le_two_pow_192_of_ramWidthOK hSide.1 hSide.2.2.2
    let cInit : Comp pqAtomicOps pqPrfHmacIface [.unit] (.prod .unit (canonAuHmR S b w hw0).σ) :=
      canonPrfHmacC tightWidths (prfHmac1KeyKindProgH S b).init
    have hv1 : v ∈ gsupp pqPrfHmacIface hmWorstAns (wireEval cInit (.cons () .nil)) :=
      mem_gsupp_auHm hw0 cInit (.cons () .nil) hv
    exact init_reach_step hSide hq_cap hw0 cInit (hmCanon_capsOK S b hq192).1
      (hmInit_worst_ok S b).2 v hv1
  reachStep0 := fun _ _ hc hk0 hlen hR v hv => by
    have hw0 : 0 < w := by have := hSide.1.1; omega
    have h := handle_worst_supp hSide hq_cap hc hw0 _ _ hlen hR v hv
    simpa [hk0] using h.1
  reachStep1 := fun _ _ hc hkn hlen hR v hv => by
    have hw0 : 0 < w := by have := hSide.1.1; omega
    have h := handle_worst_supp hSide hq_cap hc hw0 _ _ hlen hR v hv
    simpa [hkn] using h.1
  fitsInit := by
    intro hw0
    letI : BitCodec (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote) :=
      (auHmWS w hw0).domCodec
    letI : BitCodec (Σ q : (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote),
      (wireSpec pqPrfHmacIface).Range q) := (auHmWS w hw0).pairCodec
    have hq192 := q_total_le_two_pow_192_of_ramWidthOK hSide.1 hSide.2.2.2
    let cInit := canonPrfHmacC tightWidths (prfHmac1KeyKindProgH S b).init
    let P := hmBaseParams S b q_cap 0 0
    have hPF := hmCompParamsFit (B_byte := B_byte0) (B_ad := B_byte0) (B_arg := B_byte0)
      hSide hq_cap (Nat.zero_le _) ⟨rfl, rfl⟩ bByte0_eval_le
      ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ P rfl rfl rfl rfl rfl rfl (Nat.zero_le _)
    have hCaps : compCapsOK (hmKmax b) P.N0 cInit :=
      (hmCanon_capsOK S b hq192).1
    have hInitOK := (hmInit_worst_ok S b).2
    dsimp only [checkInitB] at hInitOK
    simp only [Bool.and_eq_true] at hInitOK
    obtain ⟨_, hFits, _, _⟩ := evalCompShp_sound hmWorstAns
      (fun P' hW' => hmWorstAns_vshpOK P' hW') cInit false [.fixed] P (.cons () .nil)
      hPF hCaps (And.intro trivial trivial) hInitOK.1
    exact (compFitsW_auHm_iff hw0 cInit (.cons () .nil)).mpr hFits
  fitsStep := fun _ _ hc _ _ hlen hR => by
    have hw0 : 0 < w := by have := hSide.1.1; omega
    exact (handle_worst_fits_qfit hSide hq_cap hc hw0 _ _ hlen hR).1
  fitsFin := fun {c0 c1 s} bv _ _ hc hR => by
    have hw0 : 0 < w := by have := hSide.1.1; omega
    letI : BitCodec (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote) :=
      (auHmWS w hw0).domCodec
    letI : BitCodec (Σ q : (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote),
      (wireSpec pqPrfHmacIface).Range q) := (auHmWS w hw0).pairCodec
    have hq192 := q_total_le_two_pow_192_of_ramWidthOK hSide.1 hSide.2.2.2
    let F := AuthKindFuels.ofBudget S b
    let cFin := canonPrfHmacC tightWidths (shadowFstC (sh := shA) (Γ := [.bool]) (prfHmacKindFinishC F))
    let P := hmBaseParams S b q_cap c0 c1
    have hPF := hmCompParamsFit (B_byte := B_pend_expr) (B_ad := B_pend_expr) (B_arg := B_pend_arg)
      hSide hq_cap hc ⟨rfl, rfl⟩ bPendExpr_eval_le
      ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ P rfl rfl rfl rfl rfl rfl (Nat.zero_le _)
    have hCaps : compCapsOK (hmKmax b) P.N0 cFin :=
      (hmCanon_capsOK S b hq192).2.1
    have hFinOK := (hmFinish_tight_ok F).2
    obtain ⟨_, hFits, _, _⟩ := evalCompShp_sound hmWorstAns
      (fun P' hW' => hmWorstAns_vshpOK P' hW') cFin false [intFpSt, .fixed] P
      (.cons s (.cons bv .nil)) hPF hCaps (And.intro hR (And.intro trivial trivial)) hFinOK
    exact (compFitsW_auHm_iff _ cFin (.cons s (.cons bv .nil))).mpr hFits
  xInit := hxInit
  xStep := hxStep
  xFin := hxFin
  respStep := fun _ _ hc _ _ hlen hR v hv => by
    have hw0 : 0 < w := by have := hSide.1.1; omega
    exact (handle_worst_supp hSide hq_cap hc hw0 _ _ hlen hR v hv).2
  qShortStepOn := fun _ _ hc _ hlen hR => by
    have hw0 : 0 < w := by have := hSide.1.1; omega
    exact (handle_worst_fits_qfit hSide hq_cap hc hw0 _ _ hlen hR).2
  qShortStepOn_shortDom := fun _ _ hc hk0 hlen hR => by
    have hw0 : 0 < w := by have := hSide.1.1; omega
    exact handle_short_qfit_on hSide hq_cap hc hw0 _ _ hk0 hlen hR

/-- Headline `UnboundedAuthSide` specialization (`q_cap := n ≤ ramWireMax = 2 ^ 20`) of
`auHmDynReachG_of_exactX`. -/
def auHmDynReach_of_exactX (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n)
    (hxInit :
      let hw0 : 0 < w := by have := hs.1.1; omega
      exactX (auHmAns w hw0) (pqAuthEMF w) (pqECNatPrfHmacG w hw0 authAnsCap)
        (canonAuHmR S b w hw0).init (.cons () .nil) ≤ 1000000000)
    (hxStep :
      let hw0 : 0 < w := by have := hs.1.1; omega
      ∀ {c0 c1 : ℕ} {s : (canonAuHmR S b w hw0).σ.denote} {t : AuthQuery S},
        c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < b.q_total →
        ((authGame S).kind t = 0 → c0 < authKindCounts b 0) →
        ((authGame S).kind t ≠ 0 → c1 < authKindCounts b 1) →
        ((authGame S).encQ t).length ≤ n →
        HmReach2 S b n c0 c1 s →
        exactX (auHmAns w hw0) (pqAuthEMF w) (pqECNatPrfHmacG w hw0 authAnsCap)
          (canonAuHmR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
          if (authGame S).kind t = 0 then
            min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
              (8800 * (canonAuthSplitNums S b).int.cOn +
                4000000000 * (authKindCounts b 0 + 1) + 150 * (n + 1))
          else
            min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
              (10000 * (canonAuthSplitNums S b).int.cOff + 30 * (n + 1) + 400000000))
    (hxFin :
      let hw0 : 0 < w := by have := hs.1.1; omega
      ∀ {c0 c1 : ℕ} {s : (canonAuHmR S b w hw0).σ.denote} (bv : Bool),
        c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 ≤ b.q_total →
        HmReach2 S b n c0 c1 s →
        exactX (auHmAns w hw0) (pqAuthEMF w) (pqECNatPrfHmacG w hw0 authAnsCap)
          (canonAuHmR S b w hw0).finish (.cons s (.cons bv .nil)) ≤
          (canonAuthHeadlineFuels S b n).intXF) :
    AuHmDynReach S b hs :=
  auHmDynReachG_of_exactX S b (AuIntSide.of_unboundedAuthSide hs) hs.2.2.1 hxInit hxStep hxFin

/-! ## §5. Exported `SitesOK` & `compQFitAll` Certificates for `PqCanonAuthIntExactX` -/

set_option linter.style.haveILetI false in
theorem hmInit_sites_qfit {S : Setup} {b : QueryBudget} {w n q_cap : ℕ}
    (hSide : AuIntSide S b w n) (hq_cap : q_cap ≤ 2 ^ 20) :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    letI : BitCodec (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote) :=
      (auHmWS w hw0).domCodec
    letI : BitCodec (Σ q : (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote),
      (wireSpec pqPrfHmacIface).Range q) := (auHmWS w hw0).pairCodec
    let cInit := canonPrfHmacC tightWidths (prfHmac1KeyKindProgH S b).init
    let P := hmBaseParams S b q_cap 0 0
    SitesOK hmWorstAns (fun e' ρ' =>
      exprExtra (pqAuthEMF w) e' ρ' ≤ opCharge (cwTightB true P.W0 (B_byte0.eval P)) e')
      cInit (.cons () .nil) ∧
    compQFitAll hmWorstAns (QueryArgOK (B_dom0.eval P + 30000) (B_mk0.eval P) (B_dom0.eval P)
      (B_byte0.eval P) (B_byte0.eval P)) cInit (.cons () .nil) := by
  intro hw0 cInit P
  letI : BitCodec (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote) :=
    (auHmWS w hw0).domCodec
  letI : BitCodec (Σ q : (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote),
    (wireSpec pqPrfHmacIface).Range q) := (auHmWS w hw0).pairCodec
  have hq192 := q_total_le_two_pow_192_of_ramWidthOK hSide.1 hSide.2.2.2
  have hPF := hmCompParamsFit (B_byte := B_byte0) (B_ad := B_byte0) (B_arg := B_byte0)
    hSide hq_cap (Nat.zero_le _) ⟨rfl, rfl⟩ bByte0_eval_le
    ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ P rfl rfl rfl rfl rfl rfl (Nat.zero_le _)
  have hCaps : compCapsOK (hmKmax b) P.N0 cInit :=
    (hmCanon_capsOK S b hq192).1
  have hInitOK := (hmInit_worst_ok S b).2
  dsimp only [checkInitB] at hInitOK
  simp only [Bool.and_eq_true] at hInitOK
  obtain ⟨_, _, hQAll, hSites⟩ := evalCompShp_sound hmWorstAns
    (fun P' hW' => hmWorstAns_vshpOK P' hW') cInit false [.fixed] P (.cons () .nil)
    hPF hCaps (And.intro trivial trivial) hInitOK.1
  have ht : isTightByteCap B_byte0 = true := by decide
  rw [ht] at hSites
  exact ⟨hSites, hQAll⟩

set_option linter.style.haveILetI false in
theorem hmFin_sites_qfit {S : Setup} {b : QueryBudget} {w n q_cap c0 c1 : ℕ}
    (hSide : AuIntSide S b w n) (hq_cap : q_cap ≤ 2 ^ 20) (hc : c0 + c1 ≤ b.q_total)
    (s : HmFullStTy.denote) (bv : Bool) (hR : HmReach2 S b q_cap c0 c1 s) :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    letI : BitCodec (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote) :=
      (auHmWS w hw0).domCodec
    letI : BitCodec (Σ q : (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote),
      (wireSpec pqPrfHmacIface).Range q) := (auHmWS w hw0).pairCodec
    let F := AuthKindFuels.ofBudget S b
    let cFin := canonPrfHmacC tightWidths (shadowFstC (sh := shA) (Γ := [.bool]) (prfHmacKindFinishC F))
    let P := hmBaseParams S b q_cap c0 c1
    SitesOK hmWorstAns (fun e' ρ' =>
      exprExtra (pqAuthEMF w) e' ρ' ≤ opCharge (cwTightB true P.W0 (B_pend_expr.eval P)) e')
      cFin (.cons s (.cons bv .nil)) ∧
    compQFitAll hmWorstAns (QueryArgOK (B_dom0.eval P + 30000) (B_mk0.eval P) (B_dom0.eval P)
      (B_pend_expr.eval P) (B_pend_arg.eval P)) cFin (.cons s (.cons bv .nil)) := by
  intro hw0 F cFin P
  letI : BitCodec (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote) :=
    (auHmWS w hw0).domCodec
  letI : BitCodec (Σ q : (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote),
    (wireSpec pqPrfHmacIface).Range q) := (auHmWS w hw0).pairCodec
  have hq192 := q_total_le_two_pow_192_of_ramWidthOK hSide.1 hSide.2.2.2
  have hPF := hmCompParamsFit (B_byte := B_pend_expr) (B_ad := B_pend_expr) (B_arg := B_pend_arg)
    hSide hq_cap hc ⟨rfl, rfl⟩ bPendExpr_eval_le
    ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ P rfl rfl rfl rfl rfl rfl (Nat.zero_le _)
  have hCaps : compCapsOK (hmKmax b) P.N0 cFin :=
    (hmCanon_capsOK S b hq192).2.1
  have hFinOK := (hmFinish_tight_ok F).2
  obtain ⟨_, _, hQAll, hSites⟩ := evalCompShp_sound hmWorstAns
    (fun P' hW' => hmWorstAns_vshpOK P' hW') cFin false [intFpSt, .fixed] P
    (.cons s (.cons bv .nil)) hPF hCaps (And.intro hR (And.intro trivial trivial)) hFinOK
  have ht : isTightByteCap B_pend_expr = true := by decide
  rw [ht] at hSites
  exact ⟨hSites, hQAll⟩

set_option linter.style.haveILetI false in
private theorem arm_sites_qfit {S : Setup} {b : QueryBudget} {w n q_cap c0 c1 : ℕ}
    (hSide : AuIntSide S b w n) (hq_cap : q_cap ≤ 2 ^ 20) (hc : c0 + c1 ≤ b.q_total)
    {argT : Ty pqAtomicSig} {argShp stOut : VShp} {B_resp : Lin10}
    (cArm : Comp pqAtomicOps pqPrfHmacIface [argT, HmFullStTy, (authCodec S).Q]
      (.prod (authCodec S).R HmFullStTy))
    (hCaps : compCapsOK (hmKmax b) (hmN0 S b) cArm)
    (hArm : checkArmB .worst B_byte0 B_ad_worst intFpSt stOut B_resp argShp cArm = true)
    (P : EvalParams)
    (hu0 : P.u0 = c0) (hu1 : P.u1 = c1) (hN0 : P.N0 = hmN0 S b)
    (hW0 : P.W0 = q_cap / 9) (hr0 : P.r0 = 0) (hr1 : P.r1 = 0)
    (hW : P.w1 + P.w2 + P.w3 + P.w4 ≤ P.W0)
    {x : argT.denote} {s : HmFullStTy.denote} {qv : (authCodec S).Q.denote}
    (hArg : VShpOK P argT x argShp)
    (hSt : VShpOK P HmFullStTy s intFpSt)
    (hQ : VShpOK P (authCodec S).Q qv qFullShp) :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    letI : BitCodec (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote) :=
      (auHmWS w hw0).domCodec
    letI : BitCodec (Σ q : (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote),
      (wireSpec pqPrfHmacIface).Range q) := (auHmWS w hw0).pairCodec
    SitesOK hmWorstAns (fun e' ρ' =>
      exprExtra (pqAuthEMF w) e' ρ' ≤ opCharge (cwTightB true P.W0 (B_byte0.eval P)) e')
      cArm (.cons x (.cons s (.cons qv .nil))) ∧
    compQFitAll hmWorstAns (QueryArgOK (B_dom0.eval P + 30000) (B_mk0.eval P) (B_dom0.eval P)
      (B_ad_worst.eval P) (B_byte0.eval P)) cArm (.cons x (.cons s (.cons qv .nil))) := by
  intro hw0
  letI : BitCodec (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote) :=
    (auHmWS w hw0).domCodec
  letI : BitCodec (Σ q : (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote),
    (wireSpec pqPrfHmacIface).Range q) := (auHmWS w hw0).pairCodec
  have hPF := hmCompParamsFit (B_byte := B_byte0) (B_ad := B_ad_worst) (B_arg := B_byte0)
    hSide hq_cap hc ⟨rfl, rfl⟩ bByte0_eval_le ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    P hu0 hu1 hN0 hW0 hr0 hr1 hW
  have hCaps' : compCapsOK (hmKmax b) P.N0 cArm := hN0 ▸ hCaps
  let r := evalCompShp false .worst B_byte0 B_mk0 B_dom0 B_ad_worst B_byte0
    L_list0 N_nat0 [argShp, intFpSt, qFullShp] cArm
  have hArm0 : (match r.2 with
      | .prod rShp sOut => r.1 && leShp sOut stOut && shpFitsB B_resp L_list0 N_nat0 rShp
      | _ => false) = true := hArm
  rcases hr2 : r.2 with _ | _ | _ | _ | ⟨rShp, sOut⟩ | _ | _ | _ <;>
    simp only [hr2] at hArm0 <;> try exact Bool.noConfusion hArm0
  simp only [Bool.and_eq_true] at hArm0
  obtain ⟨_, _, hQAll, hSites⟩ := evalCompShp_sound hmWorstAns
    (fun P' hW' => hmWorstAns_vshpOK P' hW') cArm false [argShp, intFpSt, qFullShp] P
    (.cons x (.cons s (.cons qv .nil))) hPF hCaps' (And.intro hArg (And.intro hSt (And.intro hQ trivial))) hArm0.1.1
  have ht : isTightByteCap B_byte0 = true := by decide
  rw [ht] at hSites
  exact ⟨hSites, hQAll⟩

set_option linter.style.haveILetI false in
theorem hmHandle_arms_sites_qfit {S : Setup} {b : QueryBudget} {w n q_cap c0 c1 : ℕ}
    (hSide : AuIntSide S b w n) (hq_cap : q_cap ≤ 2 ^ 20) (hc : c0 + c1 ≤ b.q_total)
    (s : HmFullStTy.denote) (t : AuthQuery S)
    (hlen : ((authGame S).encQ t).length ≤ q_cap)
    (hR : HmReach2 S b q_cap c0 c1 s) :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    letI : BitCodec (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote) :=
      (auHmWS w hw0).domCodec
    letI : BitCodec (Σ q : (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote),
      (wireSpec pqPrfHmacIface).Range q) := (auHmWS w hw0).pairCodec
    let F := AuthKindFuels.ofBudget S b
    let qv := (authCodec S).qenc t
    let R_e : ∀ {Γ : List (Ty pqAtomicSig)} {ty : Ty pqAtomicSig},
        Expr pqAtomicOps Γ ty → Env Γ → Prop :=
      fun e' ρ' => exprExtra (pqAuthEMF w) e' ρ' ≤
        opCharge (cwTightB true (q_cap / 9) (2 * (q_cap / 9) + 1950000)) e'
    let Q_q := QueryArgOK (q_cap / 9 + 30000) 14563 (q_cap / 9) (q_cap / 9 + 965000)
        (2 * (q_cap / 9) + 1950000)
    (∀ u, qv = .inl u →
      SitesOK hmWorstAns R_e (canonPrfHmacC tightWidths (hmArm1 S F)) (.cons u (.cons s (.cons qv .nil))) ∧
      compQFitAll hmWorstAns Q_q (canonPrfHmacC tightWidths (hmArm1 S F)) (.cons u (.cons s (.cons qv .nil)))) ∧
    (∀ u, qv = .inr (.inl u) →
      SitesOK hmWorstAns R_e (canonPrfHmacC tightWidths (hmArm2 S F)) (.cons u (.cons s (.cons qv .nil))) ∧
      compQFitAll hmWorstAns Q_q (canonPrfHmacC tightWidths (hmArm2 S F)) (.cons u (.cons s (.cons qv .nil)))) ∧
    (∀ x, qv = .inr (.inr (.inl x)) →
      SitesOK hmWorstAns R_e (canonPrfHmacC tightWidths (hmArm3 S F)) (.cons x (.cons s (.cons qv .nil))) ∧
      compQFitAll hmWorstAns Q_q (canonPrfHmacC tightWidths (hmArm3 S F)) (.cons x (.cons s (.cons qv .nil)))) ∧
    (∀ x, qv = .inr (.inr (.inr (.inl x))) →
      SitesOK hmWorstAns R_e (canonPrfHmacC tightWidths (hmArm4 S F)) (.cons x (.cons s (.cons qv .nil))) ∧
      compQFitAll hmWorstAns Q_q (canonPrfHmacC tightWidths (hmArm4 S F)) (.cons x (.cons s (.cons qv .nil)))) ∧
    (∀ x, qv = .inr (.inr (.inr (.inr (.inl x)))) →
      SitesOK hmWorstAns R_e (canonPrfHmacC tightWidths (hmArm5 S F)) (.cons x (.cons s (.cons qv .nil))) ∧
      compQFitAll hmWorstAns Q_q (canonPrfHmacC tightWidths (hmArm5 S F)) (.cons x (.cons s (.cons qv .nil)))) ∧
    (∀ x, qv = .inr (.inr (.inr (.inr (.inr (.inl x))))) →
      SitesOK hmWorstAns R_e (canonPrfHmacC tightWidths (hmArm6 S F)) (.cons x (.cons s (.cons qv .nil))) ∧
      compQFitAll hmWorstAns Q_q (canonPrfHmacC tightWidths (hmArm6 S F)) (.cons x (.cons s (.cons qv .nil)))) ∧
    (∀ x, qv = .inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))) →
      SitesOK hmWorstAns R_e (canonPrfHmacC tightWidths (hmArm7 S F)) (.cons x (.cons s (.cons qv .nil))) ∧
      compQFitAll hmWorstAns Q_q (canonPrfHmacC tightWidths (hmArm7 S F)) (.cons x (.cons s (.cons qv .nil)))) ∧
    (∀ x, qv = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))) →
      SitesOK hmWorstAns R_e (canonPrfHmacC tightWidths (hmArm8 S F)) (.cons x (.cons s (.cons qv .nil))) ∧
      compQFitAll hmWorstAns Q_q (canonPrfHmacC tightWidths (hmArm8 S F)) (.cons x (.cons s (.cons qv .nil)))) ∧
    (∀ x, qv = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))) →
      SitesOK hmWorstAns R_e (canonPrfHmacC tightWidths (hmArm9 S F)) (.cons x (.cons s (.cons qv .nil))) ∧
      compQFitAll hmWorstAns Q_q (canonPrfHmacC tightWidths (hmArm9 S F)) (.cons x (.cons s (.cons qv .nil)))) ∧
    (∀ x, qv = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))))) →
      SitesOK hmWorstAns R_e (canonPrfHmacC tightWidths (hmArm10 S F)) (.cons x (.cons s (.cons qv .nil))) ∧
      compQFitAll hmWorstAns Q_q (canonPrfHmacC tightWidths (hmArm10 S F)) (.cons x (.cons s (.cons qv .nil)))) ∧
    (∀ x, qv = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))))) →
      SitesOK hmWorstAns R_e (canonPrfHmacC tightWidths (hmArm11 S)) (.cons x (.cons s (.cons qv .nil))) ∧
      compQFitAll hmWorstAns Q_q (canonPrfHmacC tightWidths (hmArm11 S)) (.cons x (.cons s (.cons qv .nil)))) ∧
    (∀ x, qv = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr x)))))))))) →
      SitesOK hmWorstAns R_e (canonPrfHmacC tightWidths (hmArm12 S)) (.cons x (.cons s (.cons qv .nil))) ∧
      compQFitAll hmWorstAns Q_q (canonPrfHmacC tightWidths (hmArm12 S)) (.cons x (.cons s (.cons qv .nil)))) := by
  intro hw0 F qv R_e Q_q
  letI : BitCodec (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote) :=
    (auHmWS w hw0).domCodec
  letI : BitCodec (Σ q : (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote),
    (wireSpec pqPrfHmacIface).Range q) := (auHmWS w hw0).pairCodec
  have hq192 := q_total_le_two_pow_192_of_ramWidthOK hSide.1 hSide.2.2.2
  let P := hmQueryParams S b q_cap c0 c1 t
  obtain ⟨hu0, hu1, hN0, hW0, hr0, hr1, hW, hQ⟩ :=
    hmQueryParams_props (b := b) (c0 := c0) (c1 := c1) hSide.2.2.1 t hlen
  have hStP := hmQuery_stP hSide.2.2.1 hlen hR
  obtain ⟨_, _, cp1, cp2, cp3, cp4, cp5, cp6, cp7, cp8, cp9, cp10, cp11, cp12⟩ := hmCanon_capsOK S b hq192
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12⟩ := hmArms_worst_ok S F
  have hQA := qenc_arm_vshpOK hQ
  have hPW0 : P.W0 = q_cap / 9 := hW0
  have hPeval :
      P.W0 = q_cap / 9 ∧ B_byte0.eval P = 2 * (q_cap / 9) + 1950000 ∧
      B_dom0.eval P + 30000 = q_cap / 9 + 30000 ∧ B_mk0.eval P = 14563 ∧
      B_dom0.eval P = q_cap / 9 ∧ B_ad_worst.eval P = q_cap / 9 + 965000 := by
    dsimp only [B_byte0, B_dom0, B_mk0, B_ad_worst, Lin10.wireW, Lin10.const, Lin10.eval]
    refine ⟨hPW0, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  have hConv : ∀ {argT : Ty pqAtomicSig}
      (cArm : Comp pqAtomicOps pqPrfHmacIface [argT, HmFullStTy, (authCodec S).Q]
        (.prod (authCodec S).R HmFullStTy))
      (x : argT.denote),
      (SitesOK hmWorstAns (fun e' ρ' =>
        exprExtra (pqAuthEMF w) e' ρ' ≤ opCharge (cwTightB true P.W0 (B_byte0.eval P)) e')
        cArm (.cons x (.cons s (.cons qv .nil))) ∧
       compQFitAll hmWorstAns (QueryArgOK (B_dom0.eval P + 30000) (B_mk0.eval P) (B_dom0.eval P)
         (B_ad_worst.eval P) (B_byte0.eval P)) cArm (.cons x (.cons s (.cons qv .nil)))) →
      SitesOK hmWorstAns R_e cArm (.cons x (.cons s (.cons qv .nil))) ∧
        compQFitAll hmWorstAns Q_q cArm (.cons x (.cons s (.cons qv .nil))) := by
    intro argT cArm x h
    dsimp only [R_e, Q_q]
    rwa [hPeval.1, hPeval.2.1, hPeval.2.2.1, hPeval.2.2.2.1, hPeval.2.2.2.2.1, hPeval.2.2.2.2.2] at h
  exact ⟨
    fun u hu => hConv _ u (arm_sites_qfit hSide hq_cap hc _ cp1 w1 P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.1 u hu) hStP hQ),
    fun u hu => hConv _ u (arm_sites_qfit hSide hq_cap hc _ cp2 w2 P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.1 u hu) hStP hQ),
    fun x hx => hConv _ x (arm_sites_qfit hSide hq_cap hc _ cp3 w3 P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.1 x hx) hStP hQ),
    fun x hx => hConv _ x (arm_sites_qfit hSide hq_cap hc _ cp4 w4 P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.1 x hx) hStP hQ),
    fun x hx => hConv _ x (arm_sites_qfit hSide hq_cap hc _ cp5 w5 P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.1 x hx) hStP hQ),
    fun x hx => hConv _ x (arm_sites_qfit hSide hq_cap hc _ cp6 w6 P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.1 x hx) hStP hQ),
    fun x hx => hConv _ x (arm_sites_qfit hSide hq_cap hc _ cp7 w7 P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.1 x hx) hStP hQ),
    fun x hx => hConv _ x (arm_sites_qfit hSide hq_cap hc _ cp8 w8 P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.2.1 x hx) hStP hQ),
    fun x hx => hConv _ x (arm_sites_qfit hSide hq_cap hc _ cp9 w9 P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.2.2.1 x hx) hStP hQ),
    fun x hx => hConv _ x (arm_sites_qfit hSide hq_cap hc _ cp10 w10 P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.2.2.2.1 x hx) hStP hQ),
    fun x hx => hConv _ x (arm_sites_qfit hSide hq_cap hc _ cp11 w11 P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.2.2.2.2.1 x hx) hStP hQ),
    fun x hx => hConv _ x (arm_sites_qfit hSide hq_cap hc _ cp12 w12 P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.2.2.2.2.2 x hx) hStP hQ)⟩

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntDynGlue
