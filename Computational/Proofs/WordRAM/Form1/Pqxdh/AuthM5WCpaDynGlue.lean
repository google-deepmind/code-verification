/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCpaV2 -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaDynCaps -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaReach -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaReachShort -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntDynGlue -- proof-setup: allow-public-import
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSharedArmsReach
import Computational.Proofs.WordRAM.Native.PqPhaseLaySer

/-!
# Dynamic Reachability, `compFitsW`, Response-Bit, & `compQFit` Glue for Audit-M5 `Auth.cpa` (`AuthM5WCpaDynGlue`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).
Defines `AuCpaM5DynReachG` / `AuCpaM5DynReach` (all 6 two-stage phases of `canonAuCpaM5R2`) and
discharges every non-`exactX` obligation (`reachInit`, `reachPre`, `chDoneOut`, `reachResume`,
`reachPost`, `fits{Init,Pre,ChDone,Resume,Post,Fin}`, `qBare{Init,Pre,ChDone,Resume,Post,Fin}`,
`qShort{Pre,Post}On_shortDom`) plus the `SitesOK` & `compQFitAll` certificates consumed by
`AuthM5WCpaExactX`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaDynGlue

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits ShortAnsAt)
open _root_.ReductionDsl (Comp Env Expr Iface PB Ty Var foldML iterM pqAtomicOps pqAtomicSig)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (compRename embedTy exprRename mapComp
  mapExpr tlAuthPrim)
open _root_.SignalPqxdh (AuthQuery Bytes QueryBudget Setup SetupFits32 authMaxAdLen authMaxMsgLen
  authMaxWireLen primSpec)
open _root_.SignalPqxdh.Costed (AuthPTag authCodec authRdec pqAuthPrimIface pqPrfHmacIface)
open _root_.SignalPqxdh.Security (authKindCounts)
open _root_.SignalPqxdh.Security.RAM (authGame cpaWire)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_prod_length)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  aNoneAtomicE authQueryAtomicTy authRecvQAtomicTy authSendQAtomicTy dispatchAuthQ)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (liftM5Comp1)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpa (cpaM5KindChDoneC
  m5CpaChDoneLegC m5CpaChOutAtomTy m5CpaPayloadAtomTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaH
  (aeadCpaM5_1KeyKindProgH cpaM5KindChDoneHC cpaM5KindFinishHC cpaM5KindHandlePostHC
  cpaM5KindHandlePreHC cpaM5KindInitHC cpaM5KindResumeHC cpaM5WrapInlH m5CpaPreAtomHTy
  m5CpaShadowStHTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shadowFstC)
open Computational.Proofs.ReductionDsl.CostAlg.CompSitesV (opCharge)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bytes_len encode_nat_len_le)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.CompXBExact (SitesOK exactX)
open Computational.Proofs.WordRAM.Compile.ExprCompile (exprExtra)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW gsupp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Form1.PqAuthAnsBg (AuthDomShort)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaDynCaps (m5CpaCanon_capsOK
  m5CpaHandlePost_noDhSecrets m5CpaHandlePre_noDhSecrets m5CpaResume_noDhSecrets primWorstAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaIntBase (authM5CpaSplitNums authM5CpaXF
  authM5CpaXR canonAuCpaM5R2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaReach (CpaM5PayOK CpaM5Reach2 bAdS
  checkCpaArmShortB checkCpaArmWorstRespB checkCpaChDoneB checkCpaFinB checkCpaInitB
  checkCpaResumeShortB checkCpaResumeWorstB checkCpaSendPreShortB checkCpaSendPreWorstB cpaChOutS
  cpaM5Arm1 cpaM5Arm10 cpaM5Arm11 cpaM5Arm12 cpaM5Arm2 cpaM5Arm3 cpaM5Arm4 cpaM5Arm5Post
  cpaM5Arm5Pre cpaM5Arm6Post cpaM5Arm6Pre cpaM5Arm7 cpaM5Arm8 cpaM5Arm9 cpaM5BaseParams cpaM5FpS
  cpaM5FpS_meta_ok cpaM5N0 cpaM5PayS cpaM5PayS_meta_ok cpaYInS liftAnsPr liftPrimToHmC
  liftPrimToHmC_canon liftPrimToHmC_compFitsW liftPrimToHmC_compQFit liftPrimToHmC_compRename
  liftPrimToHmC_gsupp m5CpaArms_worst_ok m5CpaNonStep_worst_ok w14Free_shiftU0_cpaM5Fp
  w14Free_shiftU1_cpaM5Fp wf_shiftU0_cpaM5Fp wf_shiftU1_cpaM5Fp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaReachShort (m5CpaArms_short_ok
  m5CpaNonStep_init_and_short_ok)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntDynGlue (vshpOK_mono_N0)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntReach (bW0S m5Kmax)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSharedArmsReach (compFitsW_dispatchAuthQ
  compQFit_dispatchAuthQ gsupp_dispatchAuthQ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (CanonWidths
  canonAuthPTagQuery canonAuthPrimC canonPrfHmacC castPB mapQueryComp pqAuthPrimWireSecW tightWidths
  widenAeadDom widenDmkDom widenPBE widenSigDom widenSpqrRecvDom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn pqBaseSampFn_deq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthArmLeaves (auHmWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCpaV2 (AuCpaShortDom0 auCpaAns auCpaJ
  auCpaShortAns auCpaWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntDynArgs (encode_authRdec_le_respMaxBits
  hmQueryParams hmQueryParams_props)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntDynCaps (hmShortAns_vshpOK hmWorstAns
  hmWorstAns_vshpOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntDynGlue (authQenc_arm_kind)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReachEval (B_ad_worst B_byte0
  EvalParams Lin10 VShp VShpOK compCapsOK cwTightB evalCompShp isTightByteCap leShp shiftU0Shp
  shiftU1Shp shpFitsB vshpOK_mono vshpOK_shiftU0_iff vshpOK_shiftU1_iff vshpOK_valFitsW
  vshpOK_w14Free wfShp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReachSound (CompParamsFit QueryArgOK
  compQFitAll compQFit_of_compQFitAll evalCompShp_sound)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReach (B_ad_short B_dom0 B_mk0
  B_pend_arg B_pend_expr B_resp_off_worst B_resp_on_worst B_resp_ro32 L_list0 N_nat0 hmN0 nat32Shp
  qFullShp qRecvArgShp qSendArgShp sndShp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntRespMax (P_respMax checkRespShpB
  checkRespShpB_sound pureW0Shp respMaxBits)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntSim (AuIntSide auHmShortAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec (canonSpace)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (pqCanonTSplit pqCanonTUnif)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (canonSpace_lt_two_pow_w_of_ramWidthOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (pqECNatAuthPrimG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach (compFitsW_reSampC_iff
  compQFit_reSampC_iff gsupp_reSampC_eq_of_deq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (UnboundedAuthSide authNIO
  pqPrimAnsBudget)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsAuth)

/-! ## §1. Dynamic Reachability Contract `AuCpaM5DynReachG` & `AuCpaM5DynReach` -/

/-- `(Q_bare, Q_short, q_cap, AuIntSide)`-parametric 2-stage, 2-kind dynamic reachability contract
for Audit-M5 `canonAuCpaM5R2`. -/
structure AuCpaM5DynReachG (S : Setup) (b : QueryBudget) {w n : ℕ}
    (Q_bare Q_short : (g : pqAuthPrimIface.Tag) → (pqAuthPrimIface.dom g).denote → Prop)
    (q_cap : ℕ) (hSide : AuIntSide S b w n) where
  Reach2 : ℕ → ℕ → (canonAuCpaM5R2 S b w (by have := hSide.1.1; omega)).σ.denote → Prop
  PayOK : ℕ → ℕ → (canonAuCpaM5R2 S b w (by have := hSide.1.1; omega)).π.denote → Prop
  reachInit :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    ∀ v ∈ gsupp (auCpaJ w hw0) (auCpaAns w hw0)
      (wireEval (canonAuCpaM5R2 S b w hw0).init (.cons () .nil)),
      Reach2 0 0 v.2
  reachPre :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    ∀ {c0 c1 : ℕ} {s : (canonAuCpaM5R2 S b w hw0).σ.denote} {t : AuthQuery S},
      c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < 2 * b.q_total →
      ((authGame S).kind t = 0 → c0 < authKindCounts b 0) →
      ((authGame S).kind t ≠ 0 → c1 < authKindCounts b 1) →
      ((authGame S).encQ t).length ≤ q_cap →
      Reach2 c0 c1 s →
      ∀ v ∈ gsupp (auCpaJ w hw0) (auCpaAns w hw0)
        (wireEval (canonAuCpaM5R2 S b w hw0).handlePre (.cons s (.cons ((authCodec S).qenc t) .nil))),
        match v with
        | .inl (r, s') =>
            (if (authGame S).kind t = 0 then Reach2 (c0 + 1) c1 s' else Reach2 c0 (c1 + 1) s') ∧
            (BitCodec.encode ((authCodec S).rdec t r)).length ≤
              if (authGame S).kind t = 0 then n + 8 * 2 ^ 23 + 2048 else 3000
        | .inr (ch, pay, s') =>
            (authGame S).kind t = 0 ∧ (BitCodec.encode ch).length ≤ 12000000 ∧
            PayOK c0 c1 pay ∧ Reach2 c0 c1 s'
  chDoneOut :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    ∀ {c0 c1 : ℕ} {s : (canonAuCpaM5R2 S b w hw0).σ.denote} (bv : Bool),
      c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 ≤ 2 * b.q_total →
      Reach2 c0 c1 s →
      ∀ ch ∈ gsupp (auCpaJ w hw0) (auCpaAns w hw0)
        (wireEval (canonAuCpaM5R2 S b w hw0).chDone (.cons s (.cons bv .nil))),
        ch = ([], ([], []))
  reachResume :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    ∀ {c0 c1 : ℕ} {s : (canonAuCpaM5R2 S b w hw0).σ.denote}
      {pay : (canonAuCpaM5R2 S b w hw0).π.denote} (y : Option Bytes),
      c0 < authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < 2 * b.q_total →
      ((cpaWire (authGame S)).cIn₂.encode y).length ≤ authNIO n →
      Reach2 c0 c1 s → PayOK c0 c1 pay →
      ∀ v ∈ gsupp (auCpaJ w hw0) (auCpaAns w hw0)
        (wireEval (canonAuCpaM5R2 S b w hw0).resume (.cons s (.cons pay (.cons y .nil)))),
        Reach2 (c0 + 1) c1 v.2 ∧
        (∀ t : AuthQuery S, (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ n + 8 * 2 ^ 23 + 2048)
  reachPost :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    ∀ {c0 c1 : ℕ} {s : (canonAuCpaM5R2 S b w hw0).σ.denote} {t : AuthQuery S},
      c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < 2 * b.q_total →
      ((authGame S).kind t = 0 → c0 < authKindCounts b 0) →
      ((authGame S).kind t ≠ 0 → c1 < authKindCounts b 1) →
      ((authGame S).encQ t).length ≤ q_cap →
      Reach2 c0 c1 s →
      ∀ v ∈ gsupp (auCpaJ w hw0) (auCpaAns w hw0)
        (wireEval (canonAuCpaM5R2 S b w hw0).handlePost (.cons s (.cons ((authCodec S).qenc t) .nil))),
        (if (authGame S).kind t = 0 then Reach2 (c0 + 1) c1 v.2 else Reach2 c0 (c1 + 1) v.2) ∧
        (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤
          if (authGame S).kind t = 0 then n + 8 * 2 ^ 23 + 2048 else 3000
  fitsInit :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    compFitsW w sEnc (auCpaAns w hw0) (canonAuCpaM5R2 S b w hw0).init (.cons () .nil)
  fitsPre :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    ∀ {c0 c1 : ℕ} {s : (canonAuCpaM5R2 S b w hw0).σ.denote} {t : AuthQuery S},
      c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < 2 * b.q_total →
      ((authGame S).kind t = 0 → c0 < authKindCounts b 0) →
      ((authGame S).kind t ≠ 0 → c1 < authKindCounts b 1) →
      ((authGame S).encQ t).length ≤ q_cap →
      Reach2 c0 c1 s →
      compFitsW w sEnc (auCpaAns w hw0) (canonAuCpaM5R2 S b w hw0).handlePre
        (.cons s (.cons ((authCodec S).qenc t) .nil))
  fitsChDone :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    ∀ {c0 c1 : ℕ} {s : (canonAuCpaM5R2 S b w hw0).σ.denote} (bv : Bool),
      c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 ≤ 2 * b.q_total →
      Reach2 c0 c1 s →
      compFitsW w sEnc (auCpaAns w hw0) (canonAuCpaM5R2 S b w hw0).chDone (.cons s (.cons bv .nil))
  fitsResume :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    ∀ {c0 c1 : ℕ} {s : (canonAuCpaM5R2 S b w hw0).σ.denote}
      {pay : (canonAuCpaM5R2 S b w hw0).π.denote} (y : Option Bytes),
      c0 < authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < 2 * b.q_total →
      ((cpaWire (authGame S)).cIn₂.encode y).length ≤ authNIO n →
      Reach2 c0 c1 s → PayOK c0 c1 pay →
      compFitsW w sEnc (auCpaAns w hw0) (canonAuCpaM5R2 S b w hw0).resume
        (.cons s (.cons pay (.cons y .nil)))
  fitsPost :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    ∀ {c0 c1 : ℕ} {s : (canonAuCpaM5R2 S b w hw0).σ.denote} {t : AuthQuery S},
      c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < 2 * b.q_total →
      ((authGame S).kind t = 0 → c0 < authKindCounts b 0) →
      ((authGame S).kind t ≠ 0 → c1 < authKindCounts b 1) →
      ((authGame S).encQ t).length ≤ q_cap →
      Reach2 c0 c1 s →
      compFitsW w sEnc (auCpaAns w hw0) (canonAuCpaM5R2 S b w hw0).handlePost
        (.cons s (.cons ((authCodec S).qenc t) .nil))
  fitsFin :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    ∀ {c0 c1 : ℕ} {s : (canonAuCpaM5R2 S b w hw0).σ.denote} (bv : Bool) (y : Option Bytes),
      c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 ≤ 2 * b.q_total →
      ((cpaWire (authGame S)).cIn₂.encode y).length ≤ authNIO n →
      Reach2 c0 c1 s →
      compFitsW w sEnc (auCpaAns w hw0) (canonAuCpaM5R2 S b w hw0).finish
        (.cons s (.cons bv (.cons y .nil)))
  xInit :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    exactX (auCpaAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
      (canonAuCpaM5R2 S b w hw0).init (.cons () .nil) ≤ 1000000000
  xPre :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    ∀ {c0 c1 : ℕ} {s : (canonAuCpaM5R2 S b w hw0).σ.denote} {t : AuthQuery S},
      c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < 2 * b.q_total →
      ((authGame S).kind t = 0 → c0 < authKindCounts b 0) →
      ((authGame S).kind t ≠ 0 → c1 < authKindCounts b 1) →
      ((authGame S).encQ t).length ≤ q_cap →
      Reach2 c0 c1 s →
      exactX (auCpaAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
        (canonAuCpaM5R2 S b w hw0).handlePre (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
        if (authGame S).kind t = 0 then
          min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
            (9100 * (authM5CpaSplitNums S b).cOn +
              4000000000 * (authKindCounts b 0 + 1) + 150 * (n + 1))
        else
          min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
            (10000 * (authM5CpaSplitNums S b).cOff + 30 * (n + 1) + 400000000)
  xChDone :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    ∀ {c0 c1 : ℕ} {s : (canonAuCpaM5R2 S b w hw0).σ.denote} (bv : Bool),
      c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 ≤ 2 * b.q_total →
      Reach2 c0 c1 s →
      exactX (auCpaAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
        (canonAuCpaM5R2 S b w hw0).chDone (.cons s (.cons bv .nil)) ≤ 1000000000
  xResume :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    ∀ {c0 c1 : ℕ} {s : (canonAuCpaM5R2 S b w hw0).σ.denote}
      {pay : (canonAuCpaM5R2 S b w hw0).π.denote} (y : Option Bytes),
      c0 < authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < 2 * b.q_total →
      ((cpaWire (authGame S)).cIn₂.encode y).length ≤ authNIO n →
      Reach2 c0 c1 s → PayOK c0 c1 pay →
      exactX (auCpaAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
        (canonAuCpaM5R2 S b w hw0).resume (.cons s (.cons pay (.cons y .nil))) ≤ authM5CpaXR n
  xPost :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    ∀ {c0 c1 : ℕ} {s : (canonAuCpaM5R2 S b w hw0).σ.denote} {t : AuthQuery S},
      c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < 2 * b.q_total →
      ((authGame S).kind t = 0 → c0 < authKindCounts b 0) →
      ((authGame S).kind t ≠ 0 → c1 < authKindCounts b 1) →
      ((authGame S).encQ t).length ≤ q_cap →
      Reach2 c0 c1 s →
      exactX (auCpaAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
        (canonAuCpaM5R2 S b w hw0).handlePost (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
        if (authGame S).kind t = 0 then
          min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
            (9100 * (authM5CpaSplitNums S b).cOn +
              4000000000 * (authKindCounts b 0 + 1) + 150 * (n + 1))
        else
          min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
            (10000 * (authM5CpaSplitNums S b).cOff + 30 * (n + 1) + 400000000)
  xFin :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    ∀ {c0 c1 : ℕ} {s : (canonAuCpaM5R2 S b w hw0).σ.denote} (bv : Bool) (y : Option Bytes),
      c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 ≤ 2 * b.q_total →
      ((cpaWire (authGame S)).cIn₂.encode y).length ≤ authNIO n →
      Reach2 c0 c1 s →
      exactX (auCpaAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
        (canonAuCpaM5R2 S b w hw0).finish (.cons s (.cons bv (.cons y .nil))) ≤ authM5CpaXF b n
  qBareInit :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    compQFit (auCpaAns w hw0) Q_bare (canonAuCpaM5R2 S b w hw0).init (.cons () .nil)
  qBarePre :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    ∀ {c0 c1 : ℕ} {s : (canonAuCpaM5R2 S b w hw0).σ.denote} {t : AuthQuery S},
      c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < 2 * b.q_total →
      ((authGame S).kind t = 0 → c0 < authKindCounts b 0) →
      ((authGame S).kind t ≠ 0 → c1 < authKindCounts b 1) →
      ((authGame S).encQ t).length ≤ q_cap →
      Reach2 c0 c1 s →
      compQFit (auCpaAns w hw0) Q_bare (canonAuCpaM5R2 S b w hw0).handlePre
        (.cons s (.cons ((authCodec S).qenc t) .nil))
  qBareChDone :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    ∀ {c0 c1 : ℕ} {s : (canonAuCpaM5R2 S b w hw0).σ.denote} (bv : Bool),
      c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 ≤ 2 * b.q_total →
      Reach2 c0 c1 s →
      compQFit (auCpaAns w hw0) Q_bare (canonAuCpaM5R2 S b w hw0).chDone (.cons s (.cons bv .nil))
  qBareResume :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    ∀ {c0 c1 : ℕ} {s : (canonAuCpaM5R2 S b w hw0).σ.denote}
      {pay : (canonAuCpaM5R2 S b w hw0).π.denote} (y : Option Bytes),
      c0 < authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < 2 * b.q_total →
      ((cpaWire (authGame S)).cIn₂.encode y).length ≤ authNIO n →
      Reach2 c0 c1 s → PayOK c0 c1 pay →
      compQFit (auCpaAns w hw0) Q_bare (canonAuCpaM5R2 S b w hw0).resume
        (.cons s (.cons pay (.cons y .nil)))
  qBarePost :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    ∀ {c0 c1 : ℕ} {s : (canonAuCpaM5R2 S b w hw0).σ.denote} {t : AuthQuery S},
      c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < 2 * b.q_total →
      ((authGame S).kind t = 0 → c0 < authKindCounts b 0) →
      ((authGame S).kind t ≠ 0 → c1 < authKindCounts b 1) →
      ((authGame S).encQ t).length ≤ q_cap →
      Reach2 c0 c1 s →
      compQFit (auCpaAns w hw0) Q_bare (canonAuCpaM5R2 S b w hw0).handlePost
        (.cons s (.cons ((authCodec S).qenc t) .nil))
  qBareFin :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    ∀ {c0 c1 : ℕ} {s : (canonAuCpaM5R2 S b w hw0).σ.denote} (bv : Bool) (y : Option Bytes),
      c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 ≤ 2 * b.q_total →
      ((cpaWire (authGame S)).cIn₂.encode y).length ≤ authNIO n →
      Reach2 c0 c1 s →
      compQFit (auCpaAns w hw0) Q_bare (canonAuCpaM5R2 S b w hw0).finish
        (.cons s (.cons bv (.cons y .nil)))
  qShortPreOn_shortDom :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    ∀ {c0 c1 : ℕ} {s : (canonAuCpaM5R2 S b w hw0).σ.denote} {t : AuthQuery S},
      c0 < authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < 2 * b.q_total →
      (authGame S).kind t = 0 → ((authGame S).encQ t).length ≤ q_cap →
      Reach2 c0 c1 s →
      compQFit (auCpaShortAns w hw0) Q_short (canonAuCpaM5R2 S b w hw0).handlePre
        (.cons s (.cons ((authCodec S).qenc t) .nil))
  qShortPostOn_shortDom :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    ∀ {c0 c1 : ℕ} {s : (canonAuCpaM5R2 S b w hw0).σ.denote} {t : AuthQuery S},
      c0 < authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < 2 * b.q_total →
      (authGame S).kind t = 0 → ((authGame S).encQ t).length ≤ q_cap →
      Reach2 c0 c1 s →
      compQFit (auCpaShortAns w hw0) Q_short (canonAuCpaM5R2 S b w hw0).handlePost
        (.cons s (.cons ((authCodec S).qenc t) .nil))

abbrev AuCpaM5DynReach (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) : Type :=
  AuCpaM5DynReachG S b (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) AuCpaShortDom0 n
    (AuIntSide.of_unboundedAuthSide hs)

/-! ## §2. `liftPrimToHmC` Bridges, Answer/Input/Output Helpers, & `dispatchAuthQ` Equalities -/

private theorem liftPrimToHmC_gsupp_iterM (A : AnsPred pqAuthPrimIface)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (body : Comp pqAtomicOps pqAuthPrimIface (t :: Γ) t) (ρ : Env Γ) :
    ∀ (j : ℕ) (a0 : t.denote),
      gsupp pqPrfHmacIface (liftAnsPr A)
        (iterM (fun a => wireEval (liftPrimToHmC body) (.cons a ρ)) j a0) =
      gsupp pqAuthPrimIface A (iterM (fun a => wireEval body (.cons a ρ)) j a0)
  | 0, a0 => by
      ext y; simp only [iterM, gsupp, simulateQ_pure, OptionT.run_pure, support_pure,
        Set.mem_ofPred_eq, Set.mem_singleton_iff]
  | j + 1, a0 => by
      ext y
      change y ∈ gsupp pqPrfHmacIface (liftAnsPr A)
        (wireEval (liftPrimToHmC body) (.cons a0 ρ) >>=
          fun a1 => iterM (fun a => wireEval (liftPrimToHmC body) (.cons a ρ)) j a1) ↔
        y ∈ gsupp pqAuthPrimIface A
          (wireEval body (.cons a0 ρ) >>= fun a1 => iterM (fun a => wireEval body (.cons a ρ)) j a1)
      constructor
      · intro hy
        obtain ⟨a1, ha1, hy1⟩ := mem_gsupp_bind hy
        rw [liftPrimToHmC_gsupp] at ha1
        rw [liftPrimToHmC_gsupp_iterM A body ρ j a1] at hy1
        unfold gsupp at ha1 hy1 ⊢
        simp only [Set.mem_ofPred_eq, simulateQ_bind, OptionT.run_bind, mem_support_bind_iff,
          Option.elimM]
        exact ⟨some a1, ha1, hy1⟩
      · intro hy
        obtain ⟨a1, ha1, hy1⟩ := mem_gsupp_bind hy
        rw [← liftPrimToHmC_gsupp] at ha1
        rw [← liftPrimToHmC_gsupp_iterM A body ρ j a1] at hy1
        unfold gsupp at ha1 hy1 ⊢
        simp only [Set.mem_ofPred_eq, simulateQ_bind, OptionT.run_bind, mem_support_bind_iff,
          Option.elimM]
        exact ⟨some a1, ha1, hy1⟩

private theorem liftPrimToHmC_gsupp_foldML (A : AnsPred pqAuthPrimIface)
    {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    (f : Comp pqAtomicOps pqAuthPrimIface (a :: b :: Γ) b) (ρ : Env Γ) :
    ∀ (xs : List a.denote) (z : b.denote),
      gsupp pqPrfHmacIface (liftAnsPr A)
        (foldML (fun x acc => wireEval (liftPrimToHmC f) (.cons x (.cons acc ρ))) z xs) =
      gsupp pqAuthPrimIface A (foldML (fun x acc => wireEval f (.cons x (.cons acc ρ))) z xs)
  | [], z => by
      ext y; simp only [foldML, gsupp, simulateQ_pure, OptionT.run_pure, support_pure,
        Set.mem_ofPred_eq, Set.mem_singleton_iff]
  | x :: xs, z => by
      ext y
      change y ∈ gsupp pqPrfHmacIface (liftAnsPr A)
        (wireEval (liftPrimToHmC f) (.cons x (.cons z ρ)) >>=
          fun acc => foldML (fun x' a' => wireEval (liftPrimToHmC f) (.cons x' (.cons a' ρ))) acc xs) ↔
        y ∈ gsupp pqAuthPrimIface A
          (wireEval f (.cons x (.cons z ρ)) >>=
            fun acc => foldML (fun x' a' => wireEval f (.cons x' (.cons a' ρ))) acc xs)
      constructor
      · intro hy
        obtain ⟨acc, hacc, hy1⟩ := mem_gsupp_bind hy
        rw [liftPrimToHmC_gsupp] at hacc
        rw [liftPrimToHmC_gsupp_foldML A f ρ xs acc] at hy1
        unfold gsupp at hacc hy1 ⊢
        simp only [Set.mem_ofPred_eq, simulateQ_bind, OptionT.run_bind, mem_support_bind_iff,
          Option.elimM]
        exact ⟨some acc, hacc, hy1⟩
      · intro hy
        obtain ⟨acc, hacc, hy1⟩ := mem_gsupp_bind hy
        rw [← liftPrimToHmC_gsupp] at hacc
        rw [← liftPrimToHmC_gsupp_foldML A f ρ xs acc] at hy1
        unfold gsupp at hacc hy1 ⊢
        simp only [Set.mem_ofPred_eq, simulateQ_bind, OptionT.run_bind, mem_support_bind_iff,
          Option.elimM]
        exact ⟨some acc, hacc, hy1⟩

theorem liftPrimToHmC_sitesOK (A : AnsPred pqAuthPrimIface)
    (R : ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}, Expr pqAtomicOps Γ t → Env Γ → Prop)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t) (ρ : Env Γ) :
    SitesOK (liftAnsPr A) R (liftPrimToHmC c) ρ ↔ SitesOK A R c ρ := by
  induction c with
  | ret _ | sample _ _ | query _ _ => exact Iff.rfl
  | bind c k ihc ihk =>
      dsimp only [liftPrimToHmC, SitesOK]
      rw [liftPrimToHmC_gsupp A c ρ]
      exact and_congr (ihc ρ) (forall₂_congr fun x _ => ihk _)
  | ite b _ _ ih1 ih2 =>
      dsimp only [liftPrimToHmC, SitesOK]
      exact and_congr Iff.rfl (and_congr (imp_congr_right fun _ => ih1 ρ) (imp_congr_right fun _ => ih2 ρ))
  | caseOpt e _ _ ih1 ih2 =>
      dsimp only [liftPrimToHmC, SitesOK]
      exact and_congr Iff.rfl (by cases e.eval ρ <;> [exact ih1 ρ; exact ih2 _])
  | caseSum e _ _ ih1 ih2 =>
      dsimp only [liftPrimToHmC, SitesOK]
      exact and_congr Iff.rfl (by cases e.eval ρ <;> [exact ih1 _; exact ih2 _])
  | iter n e body ih =>
      dsimp only [liftPrimToHmC, SitesOK]
      refine and_congr Iff.rfl (forall₂_congr fun j _ => ?_)
      rw [liftPrimToHmC_gsupp_iterM A body ρ j (e.eval ρ)]
      exact forall₂_congr fun a _ => ih _
  | findM K l p ih | anyM K l p ih | mapM K l p ih =>
      dsimp only [liftPrimToHmC, SitesOK]
      exact and_congr Iff.rfl (forall₂_congr fun x _ => ih _)
  | consumeFirstM K l p mk ih =>
      dsimp only [liftPrimToHmC, SitesOK]
      exact and_congr Iff.rfl (forall₂_congr fun x _ => and_congr (ih _) Iff.rfl)
  | foldM K l z f ih =>
      dsimp only [liftPrimToHmC, SitesOK]
      refine and_congr Iff.rfl (and_congr Iff.rfl
        (forall₃_congr fun j _ x => forall_congr' fun _ => ?_))
      rw [liftPrimToHmC_gsupp_foldML A f ρ ((l.eval ρ).take j) (z.eval ρ)]
      exact forall₂_congr fun acc _ => ih _

theorem liftPrimToHmC_compQFitAll (A : AnsPred pqAuthPrimIface)
    (Q : ∀ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote → Prop)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t) (ρ : Env Γ) :
    compQFitAll (liftAnsPr A) Q (liftPrimToHmC c) ρ ↔
      compQFitAll A (fun g x => Q (.inl g) x) c ρ := by
  induction c with
  | ret _ | sample _ _ | query _ _ => exact Iff.rfl
  | bind c k ihc ihk =>
      dsimp only [liftPrimToHmC, compQFitAll]
      rw [liftPrimToHmC_gsupp A c ρ]
      exact and_congr (ihc ρ) (forall₂_congr fun x _ => ihk _)
  | ite b _ _ ih1 ih2 =>
      dsimp only [liftPrimToHmC, compQFitAll]; split_ifs <;> [exact ih1 ρ; exact ih2 ρ]
  | caseOpt e _ _ ih1 ih2 =>
      dsimp only [liftPrimToHmC, compQFitAll]; cases e.eval ρ <;> [exact ih1 ρ; exact ih2 _]
  | caseSum e _ _ ih1 ih2 =>
      dsimp only [liftPrimToHmC, compQFitAll]; cases e.eval ρ <;> [exact ih1 _; exact ih2 _]
  | iter n e body ih =>
      dsimp only [liftPrimToHmC, compQFitAll]
      refine forall₂_congr fun j _ => ?_
      rw [liftPrimToHmC_gsupp_iterM A body ρ j (e.eval ρ)]
      exact forall₂_congr fun a _ => ih _
  | findM K l p ih | anyM K l p ih | mapM K l p ih | consumeFirstM K l p _ ih =>
      dsimp only [liftPrimToHmC, compQFitAll]
      exact forall₂_congr fun x _ => ih _
  | foldM K l z f ih =>
      dsimp only [liftPrimToHmC, compQFitAll]
      refine forall₃_congr fun j _ x => forall_congr' fun _ => ?_
      rw [liftPrimToHmC_gsupp_foldML A f ρ ((l.eval ρ).take j) (z.eval ρ)]
      exact forall₂_congr fun acc _ => ih _

private theorem primWorstAns_vshpOK {B_mk B_dom B_ad B_arg : Lin10}
    (P' : EvalParams) (hW : P'.w1 + P'.w2 + P'.w3 + P'.w4 ≤ P'.W0)
    (g : pqPrfHmacIface.Tag) (sa : VShp) (x : (pqPrfHmacIface.dom g).denote)
    (y : (pqPrfHmacIface.cod g).denote)
    (hwf : wfShp (pqPrfHmacIface.dom g) sa = true)
    (hx : VShpOK P' (pqPrfHmacIface.dom g) x sa)
    (hchk : Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReachEval.checkQueryArgShp
      B_mk B_dom B_ad B_arg g sa = true)
    (hy : liftAnsPr primWorstAns g x y) :
    VShpOK P' (pqPrfHmacIface.cod g) y
      (Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReachEval.evalQueryAnsShp .worst g sa) := by
  rcases g with g0 | _
  · exact hmWorstAns_vshpOK P' hW (.inl g0) sa x y hwf hx hchk hy
  · exact False.elim hy

private theorem cpaShortAns_to_hmShortAns (w : ℕ) (hw0 : 0 < w)
    (g : AuthPTag) (x : (pqAuthPrimIface.dom g).denote) (y : (pqAuthPrimIface.cod g).denote)
    (hy : (auCpaShortAns w hw0 : AnsPred pqAuthPrimIface) g x y) :
    (auHmShortAns w hw0 : AnsPred pqPrfHmacIface) (.inl g) x y := by
  refine ⟨?_, hy.2⟩
  have h1 := hy.1
  unfold ShortAnsAt at h1 ⊢
  change (false :: BitCodec.encode (⟨g.enc x, (pqAuthPrimWireSecW tightWidths).ansFwd g x y⟩ :
      Σ q : primSpec.Domain, primSpec.Range q)).length ≤
    (false :: BitCodec.encode (g.enc x)).length + pqPrimAnsBudget (g.enc x)
  change (BitCodec.encode (⟨g.enc x, (pqAuthPrimWireSecW tightWidths).ansFwd g x y⟩ :
      Σ q : primSpec.Domain, primSpec.Range q)).length ≤
    (BitCodec.encode (g.enc x)).length + pqPrimAnsBudget (g.enc x) at h1
  simp only [List.length_cons]
  omega

private theorem cpaShortAns_vshpOK (w : ℕ) (hw0 : 0 < w)
    {B_mk B_dom B_ad B_arg : Lin10}
    (P' : EvalParams) (hW : P'.w1 + P'.w2 + P'.w3 + P'.w4 ≤ P'.W0)
    (g : pqPrfHmacIface.Tag) (sa : VShp) (x : (pqPrfHmacIface.dom g).denote)
    (y : (pqPrfHmacIface.cod g).denote)
    (hwf : wfShp (pqPrfHmacIface.dom g) sa = true)
    (hx : VShpOK P' (pqPrfHmacIface.dom g) x sa)
    (hchk : Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReachEval.checkQueryArgShp
      B_mk B_dom B_ad B_arg g sa = true)
    (hy : liftAnsPr (auCpaShortAns w hw0 : AnsPred pqAuthPrimIface) g x y) :
    VShpOK P' (pqPrfHmacIface.cod g) y
      (Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReachEval.evalQueryAnsShp .short g sa) := by
  rcases g with g0 | _
  · exact hmShortAns_vshpOK w hw0 P' hW (.inl g0) sa x y hwf hx hchk
      (cpaShortAns_to_hmShortAns w hw0 g0 x y hy)
  · exact False.elim hy

private theorem queryArgOK_to_authDomShort {B_fix B_mk B_dom B_ad B_arg : Nat}
    (hdom : B_dom ≤ 2 ^ 17) (g : AuthPTag) (x : (pqAuthPrimIface.dom g).denote)
    (hq : QueryArgOK B_fix B_mk B_dom B_ad B_arg (.inl g) x) :
    AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17) g x := by
  rcases g with t0 | fm
  · trivial
  · cases fm with
    | spqrInitSend _ _ => exact ⟨hq.1, hq.2⟩
    | spqrInitRecv _ _ => exact ⟨hq.1, le_trans hq.2.1 hdom⟩
    | aeadEnc _ _ _ => exact le_trans hq.2.2.2.2.2.1 hdom
    | aeadDec _ _ _ => exact le_trans hq.2.2.2.2.2.1 hdom
    | _ => trivial

private theorem queryArgOK_to_auCpaShortDom0 {B_fix B_mk B_dom B_ad B_arg : Nat}
    (hmk : B_mk ≤ 14563) (hdom : B_dom ≤ 131072) (had : B_ad ≤ 200000)
    (g : AuthPTag) (x : (pqAuthPrimIface.dom g).denote)
    (hq : QueryArgOK B_fix B_mk B_dom B_ad B_arg (.inl g) x) :
    AuCpaShortDom0 g x := by
  rcases g with t0 | fm
  · trivial
  · cases fm with
    | spqrInitSend _ _ => exact ⟨hq.1, hq.2⟩
    | spqrInitRecv _ _ => exact ⟨le_trans hq.1 (by decide), le_trans hq.2.1 hdom⟩
    | aeadEnc _ _ _ =>
        exact ⟨le_trans hq.1 hmk, le_trans hq.2.1 hmk, le_trans hq.2.2.1 hmk,
          le_trans hq.2.2.2.1 had, le_trans hq.2.2.2.2.2.1 hdom⟩
    | aeadDec _ _ _ =>
        exact ⟨le_trans hq.1 hmk, le_trans hq.2.1 hmk, le_trans hq.2.2.1 hmk,
          le_trans hq.2.2.2.1 had, le_trans hq.2.2.2.2.2.1 hdom⟩
    | _ => trivial

private theorem cpaYInS_of_enc_le {S : Setup} {n : ℕ} (hn20 : n ≤ 2 ^ 20)
    (P : EvalParams) (y : Option Bytes)
    (hy : ((cpaWire (authGame S)).cIn₂.encode y).length ≤ authNIO n) :
    VShpOK P (.opt (PB authMaxWireLen)) y cpaYInS := by
  refine ⟨rfl, ?_⟩
  cases y with
  | none => trivial
  | some ct =>
      have he : ((cpaWire (authGame S)).cIn₂.encode (some ct)).length =
          (BitCodec.encode ct).length + 1 := rfl
      rw [he, encode_bytes_len ct] at hy
      have hnio : authNIO n ≤ 1310720 := by dsimp only [authNIO]; omega
      change ct.length ≤ (Lin10.const 932075).eval P
      dsimp only [Lin10.const, Lin10.eval]
      omega

private theorem cpaChOutS_encode_le_12M {P : EvalParams} (hW0 : P.W0 ≤ 116508)
    (ch : Bytes × Bytes × Bytes) (hch : VShpOK P m5CpaChOutAtomTy ch cpaChOutS) :
    (BitCodec.encode ch).length ≤ 12000000 := by
  obtain ⟨h1, h2, h3⟩ := hch
  have ha : ch.1.length ≤ P.W0 + 961715 := by
    change ch.1.length ≤ (⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 961715⟩ : Lin10).eval P at h1
    dsimp only [Lin10.eval] at h1; omega
  have hm0 : ch.2.1.length ≤ P.W0 := by
    change ch.2.1.length ≤ (Lin10.wireW 1).eval P at h2
    dsimp only [Lin10.wireW, Lin10.eval] at h2; omega
  have hm1 : ch.2.2.length ≤ P.W0 := by
    change ch.2.2.length ≤ (Lin10.wireW 1).eval P at h3
    dsimp only [Lin10.wireW, Lin10.eval] at h3; omega
  rw [encode_prod_length, encode_prod_length,
    encode_bytes_len ch.1, encode_bytes_len ch.2.1, encode_bytes_len ch.2.2]
  omega

/-- Query parameters for Audit-M5 `Auth.cpa` (`N0 := cpaM5N0 S b`). -/
@[expose] def m5CpaQueryParams (S : Setup) (b : QueryBudget) (q_cap c0 c1 : ℕ)
    (t : AuthQuery S) : EvalParams :=
  { hmQueryParams S b q_cap c0 c1 t with N0 := cpaM5N0 S b }

theorem m5CpaQueryParams_props {S : Setup} {b : QueryBudget} {q_cap c0 c1 : ℕ}
    (hFit : SetupFits32 S) (t : AuthQuery S) (hlen : ((authGame S).encQ t).length ≤ q_cap) :
    let P := m5CpaQueryParams S b q_cap c0 c1 t
    P.u0 = c0 ∧ P.u1 = c1 ∧ P.N0 = cpaM5N0 S b ∧ P.W0 = q_cap / 9 ∧ P.r0 = 0 ∧ P.r1 = 0 ∧
    P.w1 + P.w2 + P.w3 + P.w4 ≤ P.W0 ∧ VShpOK P (authCodec S).Q ((authCodec S).qenc t) qFullShp := by
  obtain ⟨hu0, hu1, hN0, hW0, hr0, hr1, hW, hQ⟩ :=
    hmQueryParams_props (b := b) (c0 := c0) (c1 := c1) hFit t hlen
  have hLe : (hmQueryParams S b q_cap c0 c1 t).N0 ≤ cpaM5N0 S b := by
    rw [hN0]; unfold hmN0 cpaM5N0; omega
  exact ⟨hu0, hu1, rfl, hW0, hr0, hr1, hW, vshpOK_mono_N0 hLe _ _ _ hQ⟩

private theorem m5_q_total_mul_lt_two_pow_w_cpa {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hSide : AuIntSide S b w n) :
    2 ^ 20 * (b.q_total + 1) + 2 ^ 40 < 2 ^ w := by
  have h64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hSide.1.1
  by_cases hq : b.q_total ≤ 2 ^ 30
  · have hlt : 2 ^ 20 * (b.q_total + 1) + 2 ^ 40 < 2 ^ 64 := by omega
    exact lt_of_lt_of_le hlt h64
  · have hsp := canonSpace_lt_two_pow_w_of_ramWidthOK hSide.2.2.2
    have hnIO : 2 ^ 20 ≤ authNIO n := le_max_right _ _
    have hmul : 500 * ((b.q_total + 1) * (2 ^ 20 + 1)) ≤
        500 * ((b.q_total + 1) * (authNIO n + 1)) :=
      Nat.mul_le_mul_left 500 (Nat.mul_le_mul_left (b.q_total + 1) (by omega))
    have hmin : 500 * ((b.q_total + 1) * (authNIO n + 1)) ≤
        min (pqCanonTUnif S b (authNIO n)) (pqCanonTSplit S b (b.q_ro + b.q_roRoot) (authNIO n)) :=
      le_min (by unfold pqCanonTUnif; omega) (by unfold pqCanonTSplit; omega)
    have hcs : 500 * ((b.q_total + 1) * (2 ^ 20 + 1)) < 2 ^ w := by
      unfold canonSpace at hsp; omega
    omega

/-- Two-stage `CompParamsFit` for Audit-M5 `Auth.cpa` (`c0 + c1 ≤ 2 * b.q_total`, covering
both Stage 1 and Stage 2 of `Arm2PhaseLeaves` / `kernelSim2Q_withKindFuels2_coupKR`). -/
theorem m5CompParamsFit2 {S : Setup} {b : QueryBudget} {w n q_cap c0 c1 : ℕ}
    (hSide : AuIntSide S b w n) (hq_cap : q_cap ≤ 2 ^ 20) (hc : c0 + c1 ≤ 2 * b.q_total)
    {B_byte B_ad B_arg : Lin10}
    (hBm : B_byte.m0 = 0 ∧ B_byte.m1 = 0)
    (hBeval : ∀ (P' : EvalParams), P'.W0 ≤ 116508 → B_byte.eval P' ≤ 2500000)
    (hAm : B_ad.m0 = 0 ∧ B_ad.m1 = 0)
    (hGm : B_arg.m0 = 0 ∧ B_arg.m1 = 0)
    (P : EvalParams)
    (hu0 : P.u0 = c0) (hu1 : P.u1 = c1) (hN0 : P.N0 ≤ 2 * (b.q_total + 1))
    (hW0 : P.W0 = q_cap / 9) (hr0 : P.r0 = 0) (hr1 : P.r1 = 0)
    (hW : P.w1 + P.w2 + P.w3 + P.w4 ≤ P.W0) :
    CompParamsFit w (m5Kmax b) B_byte B_mk0 B_dom0 B_ad B_arg L_list0 N_nat0 P := by
  have hw192 : w ≤ 192 := hSide.1.2
  have h64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hSide.1.1
  have hqBound := m5_q_total_mul_lt_two_pow_w_cpa hSide
  have hW0_le : P.W0 ≤ 116508 := by omega
  have hKm_le : m5Kmax b ≤ 4 * b.q_total + 400 := by unfold m5Kmax; omega
  have hFitsK : Fits w (m5Kmax b) := by unfold Fits; omega
  have hBp : B_byte.eval P ≤ 2500000 := hBeval P hW0_le
  have hFitsB : Fits w (16 * w * (32 * (B_byte.eval P / 32 + 2) + 1) + 9 * B_byte.eval P + 1536) := by
    unfold Fits
    have hm : 16 * w * (32 * (B_byte.eval P / 32 + 2) + 1) ≤
        16 * 192 * (32 * (2500000 / 32 + 2) + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 16 hw192) (by omega)
    exact lt_of_lt_of_le (by omega) h64
  refine ⟨⟨hSide.1.1, hw192, hW, hFitsK, hBm, hFitsB, le_max_left 400 _, by omega, by omega,
    fun r0' r1' hr0' hr1' => ⟨?_, ?_⟩⟩,
    ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, hAm, hGm, by unfold Fits; omega, fun r0' r1' => ?_⟩
  · unfold Fits; dsimp only [L_list0, Lin10.eval]; omega
  · unfold Fits; dsimp only [N_nat0, Lin10.eval]; omega
  · dsimp only [N_nat0, Lin10.eval]; omega

private theorem bByte0_eval_le (P' : EvalParams) (_hW0 : P'.W0 ≤ 116508) :
    B_byte0.eval P' ≤ 2500000 := by
  dsimp only [B_byte0, Lin10.const, Lin10.eval]; omega

private theorem bPendExpr_eval_le (P' : EvalParams) (hW0 : P'.W0 ≤ 116508) :
    B_pend_expr.eval P' ≤ 2500000 := by
  dsimp only [B_pend_expr, Lin10.eval]; omega

private theorem cpaM5N0_le (S : Setup) (b : QueryBudget) :
    cpaM5N0 S b ≤ 2 * (b.q_total + 1) := by
  unfold cpaM5N0; omega

private theorem evalParams_eq {A B : EvalParams}
    (h1 : A.u0 = B.u0) (h2 : A.u1 = B.u1) (h3 : A.N0 = B.N0)
    (h4 : A.w1 = B.w1) (h5 : A.w2 = B.w2) (h6 : A.w3 = B.w3) (h7 : A.w4 = B.w4)
    (h8 : A.W0 = B.W0) (h9 : A.r0 = B.r0) (h10 : A.r1 = B.r1) : A = B := by
  cases A; cases B; dsimp only at *; subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; rfl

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

private theorem canonAuthPrimQuery_exprRename (W : CanonWidths)
    {Γ Δ : List (Ty pqAtomicSig)} (h : ∀ {x}, Var Γ x → Var Δ x)
    (g : AuthPTag) (e : Expr pqAtomicOps Γ (pqAuthPrimIface.dom g)) :
    canonAuthPTagQuery W (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') g (exprRename h e) =
      compRename h (canonAuthPTagQuery W (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') g e) := by
  rcases g with t0 | fm
  · cases t0 with
    | sigSign ms | sigVerify ms =>
      dsimp only [canonAuthPTagQuery, widenSigDom]
      split_ifs with h0
      · subst h0; rfl
      · simp only [compRename, exprRename, exprRename_widenPBE]; rfl
    | hkdfDerive96 mh =>
      dsimp only [canonAuthPTagQuery, compRename]
      rw [exprRename_widenPBE]
    | x25519 | x25519Base | isCanonical | pow8 | sigPkGen | kemKeyGen | kemEncaps | kemDecaps =>
      rfl
  · cases fm with
    | rootCreateChain | chainKdfSeed | chainKdfNext => rfl
    | deriveMsgKeys s =>
      dsimp only [canonAuthPTagQuery, widenDmkDom]
      split_ifs with h0
      · subst h0; rfl
      · simp only [compRename, exprRename, exprRename_widenPBE]; rfl
    | spqrInitSend p c =>
      dsimp only [canonAuthPTagQuery]
      split_ifs with h0
      · obtain ⟨rfl, rfl⟩ := h0; rfl
      · simp only [compRename, exprRename, exprRename_widenPBE]; rfl
    | spqrInitRecv p c =>
      have hdom : widenSpqrRecvDom c W.spqrRecvC (exprRename h e) =
          exprRename h (widenSpqrRecvDom c W.spqrRecvC e) := by
        unfold widenSpqrRecvDom; split_ifs with h1
        · subst h1; rfl
        · simp only [exprRename, exprRename_widenPBE]; rfl
      dsimp only [canonAuthPTagQuery]
      split_ifs with hp
      · subst hp; dsimp only [compRename]; rw [hdom]
      · simp only [compRename, exprRename, exprRename_widenPBE]; rw [hdom]; rfl
    | aeadEnc a m c =>
      have hdom : widenAeadDom a m W.encA W.encM (exprRename h e) =
          exprRename h (widenAeadDom a m W.encA W.encM e) := by
        unfold widenAeadDom; split_ifs with h1
        · obtain ⟨rfl, rfl⟩ := h1; rfl
        · simp only [exprRename, exprRename_widenPBE]; rfl
      dsimp only [canonAuthPTagQuery]
      split_ifs with hc
      · subst hc; dsimp only [compRename]; rw [hdom]
      · simp only [compRename, exprRename, exprRename_widenPBE]; rw [hdom]; rfl
    | aeadDec a c m =>
      have hdom : widenAeadDom a c W.decA W.decC (exprRename h e) =
          exprRename h (widenAeadDom a c W.decA W.decC e) := by
        unfold widenAeadDom; split_ifs with h1
        · obtain ⟨rfl, rfl⟩ := h1; rfl
        · simp only [exprRename, exprRename_widenPBE]; rfl
      dsimp only [canonAuthPTagQuery]
      split_ifs with hm
      · subst hm; dsimp only [compRename]; rw [hdom]
      · simp only [compRename, exprRename, exprRename_widenPBE]; rw [hdom]; rfl

private theorem canonAuthPrimC_compRename (W : CanonWidths) :
    ∀ {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (h : ∀ {x}, Var Γ x → Var Δ x) (c : Comp pqAtomicOps pqAuthPrimIface Γ t),
      canonAuthPrimC W (compRename h c) = compRename h (canonAuthPrimC W c) := by
  intro Γ Δ t h c
  induction c generalizing Δ with
  | ret _ | sample _ _ => rfl
  | query g e => exact canonAuthPrimQuery_exprRename W h g e
  | bind c k ihc ihk =>
    dsimp only [canonAuthPrimC] at ihc ihk ⊢
    dsimp only [compRename, mapQueryComp]; rw [ihc h, ihk]
  | ite b c d ihc ihd =>
    dsimp only [canonAuthPrimC] at ihc ihd ⊢
    dsimp only [compRename, mapQueryComp]; rw [ihc h, ihd h]
  | caseOpt b c d ihc ihd | caseSum b c d ihc ihd =>
    dsimp only [canonAuthPrimC] at ihc ihd ⊢
    dsimp only [compRename, mapQueryComp]; rw [ihc, ihd]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
    dsimp only [canonAuthPrimC] at ih ⊢
    dsimp only [compRename, mapQueryComp]; rw [ih]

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

private theorem canonAuthPrimC_dispatchAuthQ (W : CanonWidths)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (q : Expr pqAtomicOps Γ authQueryAtomicTy)
    (c1 : Comp pqAtomicOps pqAuthPrimIface (.nat :: Γ) t)
    (c2 : Comp pqAtomicOps pqAuthPrimIface (.nat :: Γ) t)
    (c3 : Comp pqAtomicOps pqAuthPrimIface (.prod .nat .nat :: Γ) t)
    (c4 : Comp pqAtomicOps pqAuthPrimIface (.prod .nat (.prod .nat .nat) :: Γ) t)
    (c5 : Comp pqAtomicOps pqAuthPrimIface (authSendQAtomicTy :: Γ) t)
    (c6 : Comp pqAtomicOps pqAuthPrimIface (authSendQAtomicTy :: Γ) t)
    (c7 : Comp pqAtomicOps pqAuthPrimIface (authRecvQAtomicTy :: Γ) t)
    (c8 : Comp pqAtomicOps pqAuthPrimIface (authRecvQAtomicTy :: Γ) t)
    (c9 : Comp pqAtomicOps pqAuthPrimIface (PB 192 :: Γ) t)
    (c10 : Comp pqAtomicOps pqAuthPrimIface (.prod (PB 32) (PB 32) :: Γ) t)
    (c11 : Comp pqAtomicOps pqAuthPrimIface (.unit :: Γ) t)
    (c12 : Comp pqAtomicOps pqAuthPrimIface (PB 32 :: Γ) t) :
    canonAuthPrimC W (dispatchAuthQ q c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12) =
      dispatchAuthQ q (canonAuthPrimC W c1) (canonAuthPrimC W c2) (canonAuthPrimC W c3)
        (canonAuthPrimC W c4) (canonAuthPrimC W c5) (canonAuthPrimC W c6) (canonAuthPrimC W c7)
        (canonAuthPrimC W c8) (canonAuthPrimC W c9) (canonAuthPrimC W c10) (canonAuthPrimC W c11)
        (canonAuthPrimC W c12) := by
  have hfold : ∀ {Δ : List (Ty pqAtomicSig)} {u : Ty pqAtomicSig}
      (c : Comp pqAtomicOps pqAuthPrimIface Δ u),
      mapQueryComp (fun {Γ'} g e =>
        canonAuthPTagQuery W (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') g e) c =
        canonAuthPrimC W c := fun _ => rfl
  dsimp only [dispatchAuthQ]
  unfold canonAuthPrimC
  dsimp only [mapQueryComp]
  simp only [hfold, canonAuthPrimC_compRename]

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

private theorem canonHandlePre_eq_dispatch (S : Setup) (b : QueryBudget) :
    let F := AuthKindFuels.ofBudget S b
    canonAuthPrimC tightWidths (aeadCpaM5_1KeyKindProgH S b).handlePre =
      dispatchAuthQ (Γ := [m5CpaShadowStHTy, (authCodec S).Q]) .v1
        (canonAuthPrimC tightWidths (cpaM5WrapInlH (cpaM5Arm1 S F)))
        (canonAuthPrimC tightWidths (cpaM5WrapInlH (cpaM5Arm2 S F)))
        (canonAuthPrimC tightWidths (cpaM5WrapInlH (cpaM5Arm3 S F)))
        (canonAuthPrimC tightWidths (cpaM5WrapInlH (cpaM5Arm4 S F)))
        (canonAuthPrimC tightWidths (cpaM5Arm5Pre S F))
        (canonAuthPrimC tightWidths (cpaM5Arm6Pre S F))
        (canonAuthPrimC tightWidths (cpaM5WrapInlH (cpaM5Arm7 S F)))
        (canonAuthPrimC tightWidths (cpaM5WrapInlH (cpaM5Arm8 S F)))
        (canonAuthPrimC tightWidths (cpaM5WrapInlH (cpaM5Arm9 S F)))
        (canonAuthPrimC tightWidths (cpaM5WrapInlH (cpaM5Arm10 S F)))
        (canonAuthPrimC tightWidths (.ret (.inl (.pair aNoneAtomicE .v1))))
        (canonAuthPrimC tightWidths (cpaM5WrapInlH (cpaM5Arm12 S))) :=
  canonAuthPrimC_dispatchAuthQ tightWidths (Γ := [m5CpaShadowStHTy, (authCodec S).Q]) .v1
    _ _ _ _ _ _ _ _ _ _ _ _

private theorem canonHandlePost_eq_dispatch (S : Setup) (b : QueryBudget) :
    let F := AuthKindFuels.ofBudget S b
    canonAuthPrimC tightWidths (aeadCpaM5_1KeyKindProgH S b).handlePost =
      dispatchAuthQ (Γ := [m5CpaShadowStHTy, (authCodec S).Q]) .v1
        (canonAuthPrimC tightWidths (cpaM5Arm1 S F))
        (canonAuthPrimC tightWidths (cpaM5Arm2 S F))
        (canonAuthPrimC tightWidths (cpaM5Arm3 S F))
        (canonAuthPrimC tightWidths (cpaM5Arm4 S F))
        (canonAuthPrimC tightWidths (cpaM5Arm5Post S F))
        (canonAuthPrimC tightWidths (cpaM5Arm6Post S F))
        (canonAuthPrimC tightWidths (cpaM5Arm7 S F))
        (canonAuthPrimC tightWidths (cpaM5Arm8 S F))
        (canonAuthPrimC tightWidths (cpaM5Arm9 S F))
        (canonAuthPrimC tightWidths (cpaM5Arm10 S F))
        (canonAuthPrimC tightWidths (cpaM5Arm11 S))
        (canonAuthPrimC tightWidths (cpaM5Arm12 S)) :=
  canonAuthPrimC_dispatchAuthQ tightWidths (Γ := [m5CpaShadowStHTy, (authCodec S).Q]) .v1
    _ _ _ _ _ _ _ _ _ _ _ _

theorem m5Cpa_reSampHandlePre_eq_dispatch (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) :
    let F := AuthKindFuels.ofBudget S b
    (canonAuCpaM5R2 S b w hw0).handlePre =
      dispatchAuthQ .v1
        (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (cpaM5WrapInlH (cpaM5Arm1 S F))))
        (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (cpaM5WrapInlH (cpaM5Arm2 S F))))
        (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (cpaM5WrapInlH (cpaM5Arm3 S F))))
        (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (cpaM5WrapInlH (cpaM5Arm4 S F))))
        (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (cpaM5Arm5Pre S F)))
        (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (cpaM5Arm6Pre S F)))
        (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (cpaM5WrapInlH (cpaM5Arm7 S F))))
        (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (cpaM5WrapInlH (cpaM5Arm8 S F))))
        (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (cpaM5WrapInlH (cpaM5Arm9 S F))))
        (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (cpaM5WrapInlH (cpaM5Arm10 S F))))
        (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (.ret (.inl (.pair aNoneAtomicE .v1)))))
        (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (cpaM5WrapInlH (cpaM5Arm12 S)))) := by
  intro F
  dsimp only [canonAuCpaM5R2]
  change reSampC (pqBaseSampFn w hw0)
      (canonAuthPrimC tightWidths (aeadCpaM5_1KeyKindProgH S b).handlePre) = _
  rw [canonHandlePre_eq_dispatch S b]
  exact reSampC_dispatchAuthQ (I := pqAuthPrimIface) (pqBaseSampFn w hw0) .v1 _ _ _ _ _ _ _ _ _ _ _ _

theorem m5Cpa_reSampHandlePost_eq_dispatch (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) :
    let F := AuthKindFuels.ofBudget S b
    (canonAuCpaM5R2 S b w hw0).handlePost =
      dispatchAuthQ .v1
        (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (cpaM5Arm1 S F)))
        (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (cpaM5Arm2 S F)))
        (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (cpaM5Arm3 S F)))
        (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (cpaM5Arm4 S F)))
        (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (cpaM5Arm5Post S F)))
        (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (cpaM5Arm6Post S F)))
        (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (cpaM5Arm7 S F)))
        (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (cpaM5Arm8 S F)))
        (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (cpaM5Arm9 S F)))
        (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (cpaM5Arm10 S F)))
        (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (cpaM5Arm11 S)))
        (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (cpaM5Arm12 S))) := by
  intro F
  dsimp only [canonAuCpaM5R2]
  change reSampC (pqBaseSampFn w hw0)
      (canonAuthPrimC tightWidths (aeadCpaM5_1KeyKindProgH S b).handlePost) = _
  rw [canonHandlePost_eq_dispatch S b]
  exact reSampC_dispatchAuthQ (I := pqAuthPrimIface) (pqBaseSampFn w hw0) .v1 _ _ _ _ _ _ _ _ _ _ _ _

private theorem mem_gsupp_auCpa {w : ℕ} (hw0 : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps pqAuthPrimIface Γ t) (ρ : Env Γ) {v : t.denote}
    (hv : v ∈ gsupp (auCpaJ w hw0) (auCpaAns w hw0)
      (wireEval (I := auCpaJ w hw0) (reSampC (pqBaseSampFn w hw0) cm) ρ)) :
    v ∈ gsupp pqAuthPrimIface primWorstAns (wireEval cm ρ) := by
  have heq : gsupp (auCpaJ w hw0) (auCpaAns w hw0)
      (wireEval (I := auCpaJ w hw0) (reSampC (pqBaseSampFn w hw0) cm) ρ) =
      gsupp pqAuthPrimIface primWorstAns (wireEval cm ρ) :=
    gsupp_reSampC_eq_of_deq (I := pqAuthPrimIface) (pqBaseSampFn w hw0) (pqBaseSampFn_deq w hw0)
      primWorstAns cm ρ
  exact Eq.mp (congrArg (v ∈ ·) heq) hv

private theorem compFitsW_auCpa_iff {w : ℕ} (hw0 : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps pqAuthPrimIface Γ t) (ρ : Env Γ) :
    compFitsW (I := auCpaJ w hw0) w sEnc (auCpaAns w hw0) (reSampC (pqBaseSampFn w hw0) cm) ρ ↔
      compFitsW (I := pqAuthPrimIface) w sEnc primWorstAns cm ρ :=
  compFitsW_reSampC_iff (I := pqAuthPrimIface) (pqBaseSampFn w hw0)
    (fun sv xv => support_eq_of_evalDistEq (pqBaseSampFn_deq w hw0 sv xv))
    w sEnc primWorstAns cm ρ

private theorem compQFit_auCpa_iff {w : ℕ} (hw0 : 0 < w)
    (Q : (g : AuthPTag) → (pqAuthPrimIface.dom g).denote → Prop)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps pqAuthPrimIface Γ t) (ρ : Env Γ) :
    compQFit (I := auCpaJ w hw0) (auCpaAns w hw0) Q (reSampC (pqBaseSampFn w hw0) cm) ρ ↔
      compQFit (I := pqAuthPrimIface) primWorstAns Q cm ρ :=
  compQFit_reSampC_iff (I := pqAuthPrimIface) (pqBaseSampFn w hw0)
    (fun sv xv => support_eq_of_evalDistEq (pqBaseSampFn_deq w hw0 sv xv))
    primWorstAns Q cm ρ

private theorem compQFit_auCpaShort_iff {w : ℕ} (hw0 : 0 < w)
    (Q : (g : AuthPTag) → (pqAuthPrimIface.dom g).denote → Prop)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps pqAuthPrimIface Γ t) (ρ : Env Γ) :
    compQFit (I := auCpaJ w hw0) (auCpaShortAns w hw0) Q (reSampC (pqBaseSampFn w hw0) cm) ρ ↔
      compQFit (I := pqAuthPrimIface) (auCpaShortAns w hw0 : AnsPred pqAuthPrimIface) Q cm ρ :=
  compQFit_reSampC_iff (I := pqAuthPrimIface) (pqBaseSampFn w hw0)
    (fun sv xv => support_eq_of_evalDistEq (pqBaseSampFn_deq w hw0 sv xv))
    (auCpaShortAns w hw0 : AnsPred pqAuthPrimIface) Q cm ρ

/-! ## §3. Non-Step Phases (`init`, `chDone`, `resume`, `finish`) -/

private theorem m5CpaChDone_eq_empty {w : ℕ} (hw0 : 0 < w)
    (s : m5CpaShadowStHTy.denote) (bv : Bool)
    (ch : Bytes × Bytes × Bytes)
    (hch : ch ∈ gsupp (auCpaJ w hw0) (auCpaAns w hw0)
      (wireEval (I := auCpaJ w hw0)
        (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths cpaM5KindChDoneHC))
        (.cons s (.cons bv .nil)))) :
    ch = ([], ([], [])) := by
  have h1 := mem_gsupp_auCpa hw0 (canonAuthPrimC tightWidths cpaM5KindChDoneHC)
    (.cons s (.cons bv .nil)) hch
  dsimp only [cpaM5KindChDoneHC, shadowFstC, cpaM5KindChDoneC, liftM5Comp1, m5CpaChDoneLegC,
    mapComp, compRename, canonAuthPrimC, mapQueryComp, wireEval] at h1
  obtain ⟨_, -, h2⟩ := mem_gsupp_bind h1
  have h3 := mem_gsupp_pure h2
  exact h3

private theorem vshpOK_sndShp (P : EvalParams) {a b : Ty pqAtomicSig} (v : (Ty.prod a b).denote)
    (s : VShp) (hv : VShpOK P (.prod a b) v s) : VShpOK P b v.2 (sndShp s) := by
  cases s with
  | prod _ _ => exact hv.2
  | _ => exact False.elim hv

section NonStep
attribute [local irreducible] cpaM5KindInitHC cpaM5KindChDoneHC cpaM5KindResumeHC cpaM5KindFinishHC

set_option linter.style.haveILetI false in
private theorem m5CpaInit_all {S : Setup} {b : QueryBudget} {w n q_cap : ℕ}
    (hSide : AuIntSide S b w n) (hq_cap : q_cap ≤ 2 ^ 20) :
    let cInit := canonAuthPrimC tightWidths (cpaM5KindInitHC S b)
    let P := cpaM5BaseParams S b q_cap 0 0
    (∀ v ∈ gsupp pqAuthPrimIface primWorstAns (wireEval cInit (.cons () .nil)),
      CpaM5Reach2 S b q_cap 0 0 v.2) ∧
    compFitsW w sEnc primWorstAns cInit (.cons () .nil) ∧
    compQFit primWorstAns (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) cInit (.cons () .nil) ∧
    SitesOK primWorstAns (fun e' ρ' =>
      exprExtra (pqAuthEMF w) e' ρ' ≤ opCharge (cwTightB true P.W0 (B_byte0.eval P)) e')
      cInit (.cons () .nil) ∧
    compQFitAll primWorstAns (fun g x =>
      QueryArgOK (B_dom0.eval P + 30000) (B_mk0.eval P) (B_dom0.eval P)
        (B_byte0.eval P) (B_byte0.eval P) (.inl g) x) cInit (.cons () .nil) := by
  intro cInit P
  have hw0 : 0 < w := by have := hSide.1.1; omega
  letI : BitCodec (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote) :=
    (auHmWS w hw0).domCodec
  letI : BitCodec (Σ q : (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote),
    (wireSpec pqPrfHmacIface).Range q) := (auHmWS w hw0).pairCodec
  have hPF := m5CompParamsFit2 (B_byte := B_byte0) (B_ad := B_byte0) (B_arg := B_byte0)
    hSide hq_cap (Nat.zero_le _) ⟨rfl, rfl⟩ bByte0_eval_le ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    P rfl rfl (cpaM5N0_le S b) rfl rfl rfl (Nat.zero_le _)
  have hCaps : compCapsOK (m5Kmax b) P.N0 (canonPrfHmacC tightWidths (liftPrimToHmC (cpaM5KindInitHC S b))) :=
    (m5CpaCanon_capsOK hSide).1
  have hInitB := (m5CpaNonStep_init_and_short_ok S b (AuthKindFuels.ofBudget S b)).1
  dsimp only [checkCpaInitB] at hInitB
  simp only [Bool.and_eq_true] at hInitB
  obtain ⟨hSupp, hFits, hQAll, hSites⟩ := evalCompShp_sound (liftAnsPr primWorstAns)
    (fun P' hW' => primWorstAns_vshpOK P' hW')
    (canonPrfHmacC tightWidths (liftPrimToHmC (cpaM5KindInitHC S b)))
    false [.fixed] P (.cons () .nil) hPF hCaps (And.intro trivial trivial) hInitB.1
  have hCanon : canonPrfHmacC tightWidths (liftPrimToHmC (cpaM5KindInitHC S b)) = liftPrimToHmC cInit :=
    (liftPrimToHmC_canon tightWidths (cpaM5KindInitHC S b)).symm
  rw [hCanon] at hFits hQAll hSites
  have ht : isTightByteCap B_byte0 = true := by decide
  rw [ht] at hSites
  have hQAll' := (liftPrimToHmC_compQFitAll primWorstAns _ cInit (.cons () .nil)).mp hQAll
  have hdom : B_dom0.eval P ≤ 2 ^ 17 := by dsimp only [B_dom0, P, cpaM5BaseParams, Lin10.wireW, Lin10.eval]; omega
  refine ⟨fun v hv => ?_,
    (liftPrimToHmC_compFitsW w sEnc primWorstAns cInit (.cons () .nil)).mp hFits,
    compQFit_of_compQFitAll (fun g x hqa => queryArgOK_to_authDomShort hdom g x hqa) cInit _ hQAll',
    (liftPrimToHmC_sitesOK primWorstAns _ cInit (.cons () .nil)).mp hSites,
    hQAll'⟩
  have hvL : v ∈ gsupp pqPrfHmacIface (liftAnsPr primWorstAns)
      (wireEval (canonPrfHmacC tightWidths (liftPrimToHmC (cpaM5KindInitHC S b))) (.cons () .nil)) := by
    rw [hCanon, liftPrimToHmC_gsupp]; exact hv
  exact vshpOK_mono (Nat.zero_le _) m5CpaShadowStHTy v.2 cpaM5FpS_meta_ok.1 hInitB.2
    (vshpOK_sndShp P v _ (hSupp v hvL))

set_option linter.style.haveILetI false in
private theorem m5CpaChDone_all {S : Setup} {b : QueryBudget} {w n q_cap c0 c1 : ℕ}
    (hSide : AuIntSide S b w n) (hq_cap : q_cap ≤ 2 ^ 20) (hc : c0 + c1 ≤ 2 * b.q_total)
    (s : m5CpaShadowStHTy.denote) (bv : Bool) (hR : CpaM5Reach2 S b q_cap c0 c1 s) :
    let cCD := canonAuthPrimC tightWidths cpaM5KindChDoneHC
    let P := cpaM5BaseParams S b q_cap c0 c1
    compFitsW w sEnc primWorstAns cCD (.cons s (.cons bv .nil)) ∧
    compQFit primWorstAns (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) cCD (.cons s (.cons bv .nil)) ∧
    SitesOK primWorstAns (fun e' ρ' =>
      exprExtra (pqAuthEMF w) e' ρ' ≤ opCharge (cwTightB true P.W0 (B_byte0.eval P)) e')
      cCD (.cons s (.cons bv .nil)) ∧
    compQFitAll primWorstAns (fun g x =>
      QueryArgOK (B_dom0.eval P + 30000) (B_mk0.eval P) (B_dom0.eval P)
        (B_ad_worst.eval P) (B_byte0.eval P) (.inl g) x) cCD (.cons s (.cons bv .nil)) := by
  intro cCD P
  have hw0 : 0 < w := by have := hSide.1.1; omega
  letI : BitCodec (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote) :=
    (auHmWS w hw0).domCodec
  letI : BitCodec (Σ q : (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote),
    (wireSpec pqPrfHmacIface).Range q) := (auHmWS w hw0).pairCodec
  have hPF := m5CompParamsFit2 (B_byte := B_byte0) (B_ad := B_ad_worst) (B_arg := B_byte0)
    hSide hq_cap hc ⟨rfl, rfl⟩ bByte0_eval_le ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    P rfl rfl (cpaM5N0_le S b) rfl rfl rfl (Nat.zero_le _)
  have hCaps : compCapsOK (m5Kmax b) P.N0 (canonPrfHmacC tightWidths (liftPrimToHmC cpaM5KindChDoneHC)) :=
    (m5CpaCanon_capsOK hSide).2.1
  have hCDB := (m5CpaNonStep_worst_ok S b (AuthKindFuels.ofBudget S b)).1
  dsimp only [checkCpaChDoneB] at hCDB
  simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true] at hCDB
  obtain ⟨_, hFits, hQAll, hSites⟩ := evalCompShp_sound (liftAnsPr primWorstAns)
    (fun P' hW' => primWorstAns_vshpOK P' hW')
    (canonPrfHmacC tightWidths (liftPrimToHmC cpaM5KindChDoneHC))
    false [cpaM5FpS, .fixed] P (.cons s (.cons bv .nil)) hPF hCaps
    (And.intro hR (And.intro trivial trivial)) hCDB.1
  have hCanon : canonPrfHmacC tightWidths (liftPrimToHmC cpaM5KindChDoneHC) = liftPrimToHmC cCD :=
    (liftPrimToHmC_canon tightWidths cpaM5KindChDoneHC).symm
  rw [hCanon] at hFits hQAll hSites
  have ht : isTightByteCap B_byte0 = true := by decide
  rw [ht] at hSites
  have hQAll' := (liftPrimToHmC_compQFitAll primWorstAns _ cCD (.cons s (.cons bv .nil))).mp hQAll
  have hdom : B_dom0.eval P ≤ 2 ^ 17 := by dsimp only [B_dom0, P, cpaM5BaseParams, Lin10.wireW, Lin10.eval]; omega
  exact ⟨(liftPrimToHmC_compFitsW w sEnc primWorstAns cCD _).mp hFits,
    compQFit_of_compQFitAll (fun g x hqa => queryArgOK_to_authDomShort hdom g x hqa) cCD _ hQAll',
    (liftPrimToHmC_sitesOK primWorstAns _ cCD _).mp hSites, hQAll'⟩

set_option linter.style.haveILetI false in
private theorem m5CpaResume_all {S : Setup} {b : QueryBudget} {w n q_cap c0 c1 : ℕ}
    (hSide : AuIntSide S b w n) (hn20 : n ≤ 2 ^ 20) (hq_cap : q_cap ≤ 2 ^ 20)
    (hc : c0 + c1 ≤ 2 * b.q_total)
    (s : m5CpaShadowStHTy.denote) (pay : m5CpaPayloadAtomTy.denote) (y : Option Bytes)
    (hy : ((cpaWire (authGame S)).cIn₂.encode y).length ≤ authNIO n)
    (hR : CpaM5Reach2 S b q_cap c0 c1 s) (hP : CpaM5PayOK S b q_cap c0 c1 pay) :
    let cRes := canonAuthPrimC tightWidths (cpaM5KindResumeHC S)
    let P := cpaM5BaseParams S b q_cap c0 c1
    (∀ v ∈ gsupp pqAuthPrimIface primWorstAns (wireEval cRes (.cons s (.cons pay (.cons y .nil)))),
      CpaM5Reach2 S b q_cap (c0 + 1) c1 v.2 ∧
      (∀ t : AuthQuery S, (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ n + 8 * 2 ^ 23 + 2048)) ∧
    compFitsW w sEnc primWorstAns cRes (.cons s (.cons pay (.cons y .nil))) ∧
    compQFit primWorstAns (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) cRes (.cons s (.cons pay (.cons y .nil))) ∧
    SitesOK primWorstAns (fun e' ρ' =>
      exprExtra (pqAuthEMF w) e' ρ' ≤ opCharge (cwTightB true P.W0 (B_byte0.eval P)) e')
      cRes (.cons s (.cons pay (.cons y .nil))) ∧
    compQFitAll primWorstAns (fun g x =>
      QueryArgOK (B_dom0.eval P + 30000) (B_mk0.eval P) (B_dom0.eval P)
        (B_ad_worst.eval P) (B_byte0.eval P) (.inl g) x) cRes (.cons s (.cons pay (.cons y .nil))) := by
  intro cRes P
  have hw0 : 0 < w := by have := hSide.1.1; omega
  letI : BitCodec (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote) :=
    (auHmWS w hw0).domCodec
  letI : BitCodec (Σ q : (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote),
    (wireSpec pqPrfHmacIface).Range q) := (auHmWS w hw0).pairCodec
  have hPF := m5CompParamsFit2 (B_byte := B_byte0) (B_ad := B_ad_worst) (B_arg := B_byte0)
    hSide hq_cap hc ⟨rfl, rfl⟩ bByte0_eval_le ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    P rfl rfl (cpaM5N0_le S b) rfl rfl rfl (Nat.zero_le _)
  have hCaps : compCapsOK (m5Kmax b) P.N0 (canonPrfHmacC tightWidths (liftPrimToHmC (cpaM5KindResumeHC S))) :=
    (m5CpaCanon_capsOK hSide).2.2.1
  have hResB := (m5CpaNonStep_worst_ok S b (AuthKindFuels.ofBudget S b)).2.1
  dsimp only [checkCpaResumeWorstB] at hResB
  generalize hrEq : evalCompShp false .worst B_byte0 B_mk0 B_dom0 B_ad_worst B_byte0 L_list0 N_nat0
    [cpaM5FpS, cpaM5PayS, cpaYInS] (canonPrfHmacC tightWidths (liftPrimToHmC (cpaM5KindResumeHC S))) = r at hResB
  rcases r with ⟨rOk, rShpAll⟩
  rcases rShpAll with _ | _ | _ | _ | ⟨rShp, sOut⟩ | _ | _ | _ <;>
    first | exact Bool.noConfusion hResB | skip
  simp only [Bool.and_eq_true] at hResB
  have hResp0 : pureW0Shp rShp = true ∧ respMaxBits P_respMax rShp ≤ 67110912 :=
    checkRespShpB_sound hResB.2
  have hY : VShpOK P (.opt (PB authMaxWireLen)) y cpaYInS := cpaYInS_of_enc_le hn20 P y hy
  have hOk1 : (evalCompShp false .worst B_byte0 B_mk0 B_dom0 B_ad_worst B_byte0 L_list0 N_nat0
      [cpaM5FpS, cpaM5PayS, cpaYInS] (canonPrfHmacC tightWidths (liftPrimToHmC (cpaM5KindResumeHC S)))).1 = true := by
    rw [hrEq]; exact hResB.1.1.1
  obtain ⟨hSupp, hFits, hQAll, hSites⟩ := evalCompShp_sound (liftAnsPr primWorstAns)
    (fun P' hW' => primWorstAns_vshpOK P' hW')
    (canonPrfHmacC tightWidths (liftPrimToHmC (cpaM5KindResumeHC S)))
    false [cpaM5FpS, cpaM5PayS, cpaYInS] P (.cons s (.cons pay (.cons y .nil))) hPF hCaps
    (And.intro hR (And.intro hP (And.intro hY trivial))) hOk1
  have hCanon : canonPrfHmacC tightWidths (liftPrimToHmC (cpaM5KindResumeHC S)) = liftPrimToHmC cRes :=
    (liftPrimToHmC_canon tightWidths (cpaM5KindResumeHC S)).symm
  rw [hCanon] at hFits hQAll hSites
  have ht : isTightByteCap B_byte0 = true := by decide
  rw [ht] at hSites
  have hQAll' := (liftPrimToHmC_compQFitAll primWorstAns _ cRes _).mp hQAll
  have hdom : B_dom0.eval P ≤ 2 ^ 17 := by dsimp only [B_dom0, P, cpaM5BaseParams, Lin10.wireW, Lin10.eval]; omega
  refine ⟨fun v hv => ?_,
    (liftPrimToHmC_compFitsW w sEnc primWorstAns cRes _).mp hFits,
    compQFit_of_compQFitAll (fun g x hqa => queryArgOK_to_authDomShort hdom g x hqa) cRes _ hQAll',
    (liftPrimToHmC_sitesOK primWorstAns _ cRes _).mp hSites, hQAll'⟩
  have hvL : v ∈ gsupp pqPrfHmacIface (liftAnsPr primWorstAns)
      (wireEval (canonPrfHmacC tightWidths (liftPrimToHmC (cpaM5KindResumeHC S)))
        (.cons s (.cons pay (.cons y .nil)))) := by
    rw [hCanon, liftPrimToHmC_gsupp]; exact hv
  have hvOut : VShpOK P (.prod (authCodec S).R m5CpaShadowStHTy) v (.prod rShp sOut) := by
    have h0 := hSupp v hvL
    rwa [hrEq] at h0
  have hStShift := vshpOK_mono (Nat.zero_le _) m5CpaShadowStHTy v.2 wf_shiftU0_cpaM5Fp
    hResB.1.1.2 hvOut.2
  have hno : NoDhSecretsAuth v.1 := m5CpaResume_noDhSecrets S b s pay y v hv
  refine ⟨(vshpOK_shiftU0_iff P m5CpaShadowStHTy v.2 cpaM5FpS).mp hStShift, fun t => ?_⟩
  have hrdec : (authCodec S).rdec t v.1 = authRdec v.1 := rfl
  rw [hrdec]
  exact le_trans (encode_authRdec_le_respMaxBits (Nat.zero_le _) (by dsimp only [P, cpaM5BaseParams]; omega)
    v.1 hno hResp0.1 hvOut.1) (le_trans hResp0.2 (by omega))

set_option linter.style.haveILetI false in
private theorem m5CpaFin_all {S : Setup} {b : QueryBudget} {w n q_cap c0 c1 : ℕ}
    (hSide : AuIntSide S b w n) (hn20 : n ≤ 2 ^ 20) (hq_cap : q_cap ≤ 2 ^ 20)
    (hc : c0 + c1 ≤ 2 * b.q_total)
    (s : m5CpaShadowStHTy.denote) (bv : Bool) (y : Option Bytes)
    (hy : ((cpaWire (authGame S)).cIn₂.encode y).length ≤ authNIO n)
    (hR : CpaM5Reach2 S b q_cap c0 c1 s) :
    let F := AuthKindFuels.ofBudget S b
    let cFin := canonAuthPrimC tightWidths (cpaM5KindFinishHC S F)
    let P := cpaM5BaseParams S b q_cap c0 c1
    compFitsW w sEnc primWorstAns cFin (.cons s (.cons bv (.cons y .nil))) ∧
    compQFit primWorstAns (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) cFin (.cons s (.cons bv (.cons y .nil))) ∧
    SitesOK primWorstAns (fun e' ρ' =>
      exprExtra (pqAuthEMF w) e' ρ' ≤ opCharge (cwTightB true P.W0 (B_pend_expr.eval P)) e')
      cFin (.cons s (.cons bv (.cons y .nil))) ∧
    compQFitAll primWorstAns (fun g x =>
      QueryArgOK (B_dom0.eval P + 30000) (B_mk0.eval P) (B_dom0.eval P)
        (B_pend_expr.eval P) (B_pend_arg.eval P) (.inl g) x) cFin (.cons s (.cons bv (.cons y .nil))) := by
  intro F cFin P
  have hw0 : 0 < w := by have := hSide.1.1; omega
  letI : BitCodec (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote) :=
    (auHmWS w hw0).domCodec
  letI : BitCodec (Σ q : (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote),
    (wireSpec pqPrfHmacIface).Range q) := (auHmWS w hw0).pairCodec
  have hPF := m5CompParamsFit2 (B_byte := B_pend_expr) (B_ad := B_pend_expr) (B_arg := B_pend_arg)
    hSide hq_cap hc ⟨rfl, rfl⟩ bPendExpr_eval_le ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    P rfl rfl (cpaM5N0_le S b) rfl rfl rfl (Nat.zero_le _)
  have hCaps : compCapsOK (m5Kmax b) P.N0 (canonPrfHmacC tightWidths (liftPrimToHmC (cpaM5KindFinishHC S F))) :=
    (m5CpaCanon_capsOK hSide).2.2.2.1
  have hFinB := (m5CpaNonStep_worst_ok S b F).2.2
  have hY : VShpOK P (.opt (PB authMaxWireLen)) y cpaYInS := cpaYInS_of_enc_le hn20 P y hy
  obtain ⟨_, hFits, hQAll, hSites⟩ := evalCompShp_sound (liftAnsPr primWorstAns)
    (fun P' hW' => primWorstAns_vshpOK P' hW')
    (canonPrfHmacC tightWidths (liftPrimToHmC (cpaM5KindFinishHC S F)))
    false [cpaM5FpS, .fixed, cpaYInS] P (.cons s (.cons bv (.cons y .nil))) hPF hCaps
    (And.intro hR (And.intro trivial (And.intro hY trivial))) hFinB
  have hCanon : canonPrfHmacC tightWidths (liftPrimToHmC (cpaM5KindFinishHC S F)) = liftPrimToHmC cFin :=
    (liftPrimToHmC_canon tightWidths (cpaM5KindFinishHC S F)).symm
  rw [hCanon] at hFits hQAll hSites
  have ht : isTightByteCap B_pend_expr = true := by decide
  rw [ht] at hSites
  have hQAll' := (liftPrimToHmC_compQFitAll primWorstAns _ cFin _).mp hQAll
  have hdom : B_dom0.eval P ≤ 2 ^ 17 := by dsimp only [B_dom0, P, cpaM5BaseParams, Lin10.wireW, Lin10.eval]; omega
  exact ⟨(liftPrimToHmC_compFitsW w sEnc primWorstAns cFin _).mp hFits,
    compQFit_of_compQFitAll (fun g x hqa => queryArgOK_to_authDomShort hdom g x hqa) cFin _ hQAll',
    (liftPrimToHmC_sitesOK primWorstAns _ cFin _).mp hSites, hQAll'⟩

end NonStep

/-! ## §4. Per-Arm Worst, Short, `cpaM5WrapInlH`, & `handlePre` / `handlePost` Dispatch -/

private theorem shpFitsB_shiftU0_cpaM5Fp :
    shpFitsB B_byte0 L_list0 N_nat0 (shiftU0Shp cpaM5FpS) = true := by decide

private theorem shpFitsB_shiftU1_cpaM5Fp :
    shpFitsB B_byte0 L_list0 N_nat0 (shiftU1Shp cpaM5FpS) = true := by decide

private theorem leShp_cpaM5Fp_shiftU0 :
    leShp cpaM5FpS (shiftU0Shp cpaM5FpS) = true := by decide

private theorem fits_bResp {w : ℕ} (hw64 : 64 ≤ w) {P : EvalParams} (hW0 : P.W0 ≤ 116508)
    {B_resp : Lin10} (hB : B_resp = B_resp_on_worst ∨ B_resp = B_resp_off_worst ∨ B_resp = B_resp_ro32) :
    Fits w (9 * B_resp.eval P + 1536) := by
  have h64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hEv : B_resp.eval P ≤ 1200000 := by
    rcases hB with rfl | rfl | rfl <;>
      (dsimp only [B_resp_on_worst, B_resp_off_worst, B_resp_ro32, Lin10.const, Lin10.eval]; omega)
  unfold Fits; omega

private theorem stOut0_reach {S : Setup} {b : QueryBudget} {q_cap c0 c1 : ℕ} {P : EvalParams}
    (hu0 : P.u0 = c0) (hu1 : P.u1 = c1) (hN0 : P.N0 = cpaM5N0 S b)
    (hW0 : P.W0 = q_cap / 9) (hr0 : P.r0 = 0) (hr1 : P.r1 = 0)
    (v2 : m5CpaShadowStHTy.denote) (hv2 : VShpOK P m5CpaShadowStHTy v2 (shiftU0Shp cpaM5FpS)) :
    CpaM5Reach2 S b q_cap (c0 + 1) c1 v2 := by
  have h0 := vshpOK_w14Free P 0 0 0 0 m5CpaShadowStHTy v2 w14Free_shiftU0_cpaM5Fp hv2
  have heq : { P with w1 := 0, w2 := 0, w3 := 0, w4 := 0 } = cpaM5BaseParams S b q_cap c0 c1 :=
    evalParams_eq hu0 hu1 hN0 rfl rfl rfl rfl hW0 hr0 hr1
  rw [heq] at h0
  exact (vshpOK_shiftU0_iff (cpaM5BaseParams S b q_cap c0 c1) m5CpaShadowStHTy v2 cpaM5FpS).mp h0

private theorem stOut1_reach {S : Setup} {b : QueryBudget} {q_cap c0 c1 : ℕ} {P : EvalParams}
    (hu0 : P.u0 = c0) (hu1 : P.u1 = c1) (hN0 : P.N0 = cpaM5N0 S b)
    (hW0 : P.W0 = q_cap / 9) (hr0 : P.r0 = 0) (hr1 : P.r1 = 0)
    (v2 : m5CpaShadowStHTy.denote) (hv2 : VShpOK P m5CpaShadowStHTy v2 (shiftU1Shp cpaM5FpS)) :
    CpaM5Reach2 S b q_cap c0 (c1 + 1) v2 := by
  have h0 := vshpOK_w14Free P 0 0 0 0 m5CpaShadowStHTy v2 w14Free_shiftU1_cpaM5Fp hv2
  have heq : { P with w1 := 0, w2 := 0, w3 := 0, w4 := 0 } = cpaM5BaseParams S b q_cap c0 c1 :=
    evalParams_eq hu0 hu1 hN0 rfl rfl rfl rfl hW0 hr0 hr1
  rw [heq] at h0
  exact (vshpOK_shiftU1_iff (cpaM5BaseParams S b q_cap c0 c1) m5CpaShadowStHTy v2 cpaM5FpS).mp h0

private theorem stOutStay_reach {S : Setup} {b : QueryBudget} {q_cap c0 c1 : ℕ} {P : EvalParams}
    (hu0 : P.u0 = c0) (hu1 : P.u1 = c1) (hN0 : P.N0 = cpaM5N0 S b)
    (hW0 : P.W0 = q_cap / 9) (hr0 : P.r0 = 0) (hr1 : P.r1 = 0)
    (v2 : m5CpaShadowStHTy.denote) (hv2 : VShpOK P m5CpaShadowStHTy v2 cpaM5FpS) :
    CpaM5Reach2 S b q_cap c0 c1 v2 := by
  have h0 := vshpOK_w14Free P 0 0 0 0 m5CpaShadowStHTy v2 cpaM5FpS_meta_ok.2.2.1 hv2
  have heq : { P with w1 := 0, w2 := 0, w3 := 0, w4 := 0 } = cpaM5BaseParams S b q_cap c0 c1 :=
    evalParams_eq hu0 hu1 hN0 rfl rfl rfl rfl hW0 hr0 hr1
  rwa [heq] at h0

private theorem payOut_ok {S : Setup} {b : QueryBudget} {q_cap c0 c1 : ℕ} {P : EvalParams}
    (hu0 : P.u0 = c0) (hu1 : P.u1 = c1) (hN0 : P.N0 = cpaM5N0 S b)
    (hW0 : P.W0 = q_cap / 9) (hr0 : P.r0 = 0) (hr1 : P.r1 = 0)
    (pay : m5CpaPayloadAtomTy.denote) (hpay : VShpOK P m5CpaPayloadAtomTy pay cpaM5PayS) :
    CpaM5PayOK S b q_cap c0 c1 pay := by
  have h0 := vshpOK_w14Free P 0 0 0 0 m5CpaPayloadAtomTy pay cpaM5PayS_meta_ok.2.2.1 hpay
  have heq : { P with w1 := 0, w2 := 0, w3 := 0, w4 := 0 } = cpaM5BaseParams S b q_cap c0 c1 :=
    evalParams_eq hu0 hu1 hN0 rfl rfl rfl rfl hW0 hr0 hr1
  rwa [heq] at h0

private theorem m5CpaQuery_stP {S : Setup} {b : QueryBudget} {q_cap c0 c1 : ℕ}
    (hFit : SetupFits32 S) {s : m5CpaShadowStHTy.denote} {t : AuthQuery S}
    (hlen : ((authGame S).encQ t).length ≤ q_cap) (hR : CpaM5Reach2 S b q_cap c0 c1 s) :
    let P := m5CpaQueryParams S b q_cap c0 c1 t
    VShpOK P m5CpaShadowStHTy s cpaM5FpS := by
  intro P
  obtain ⟨hu0, hu1, hN0, hW0, hr0, hr1, _, _⟩ :=
    m5CpaQueryParams_props (b := b) (c0 := c0) (c1 := c1) hFit t hlen
  have h0 := vshpOK_w14Free (cpaM5BaseParams S b q_cap c0 c1) P.w1 P.w2 P.w3 P.w4
    m5CpaShadowStHTy s cpaM5FpS_meta_ok.2.2.1 hR
  have heq : { cpaM5BaseParams S b q_cap c0 c1 with w1 := P.w1, w2 := P.w2, w3 := P.w3, w4 := P.w4 } = P :=
    evalParams_eq hu0.symm hu1.symm hN0.symm rfl rfl rfl rfl hW0.symm hr0.symm hr1.symm
  rwa [heq] at h0

set_option linter.style.haveILetI false in
private theorem arm_worst_all {S : Setup} {b : QueryBudget} {w n q_cap c0 c1 : ℕ}
    (hSide : AuIntSide S b w n) (hq_cap : q_cap ≤ 2 ^ 20) (hc : c0 + c1 ≤ 2 * b.q_total)
    {argT : Ty pqAtomicSig} {argShp stOut : VShp} {B_resp : Lin10} {capResp : ℕ}
    (hB : B_resp = B_resp_on_worst ∨ B_resp = B_resp_off_worst ∨ B_resp = B_resp_ro32)
    (cArm : Comp pqAtomicOps pqAuthPrimIface [argT, m5CpaShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R m5CpaShadowStHTy))
    (hCaps : compCapsOK (m5Kmax b) (cpaM5N0 S b) (canonPrfHmacC tightWidths (liftPrimToHmC cArm)))
    (hArm : checkCpaArmWorstRespB cpaM5FpS stOut B_resp capResp argShp
      (canonPrfHmacC tightWidths (liftPrimToHmC cArm)) = true)
    (hwfOut : wfShp m5CpaShadowStHTy stOut = true)
    (hStFits : shpFitsB B_byte0 L_list0 N_nat0 stOut = true)
    (P : EvalParams)
    (hu0 : P.u0 = c0) (hu1 : P.u1 = c1) (hN0 : P.N0 = cpaM5N0 S b)
    (hW0 : P.W0 = q_cap / 9) (hr0 : P.r0 = 0) (hr1 : P.r1 = 0)
    (hW : P.w1 + P.w2 + P.w3 + P.w4 ≤ P.W0)
    {x : argT.denote} {s : m5CpaShadowStHTy.denote} {qv : (authCodec S).Q.denote}
    (hArg : VShpOK P argT x argShp)
    (hSt : VShpOK P m5CpaShadowStHTy s cpaM5FpS)
    (hQ : VShpOK P (authCodec S).Q qv qFullShp) :
    let cC := canonAuthPrimC tightWidths cArm
    let ρ := Env.cons x (.cons s (.cons qv .nil))
    (∀ v ∈ gsupp pqAuthPrimIface primWorstAns (wireEval cC ρ),
      VShpOK P m5CpaShadowStHTy v.2 stOut ∧
      ValFitsW w sEnc (.prod (authCodec S).R m5CpaShadowStHTy) v ∧
      (NoDhSecretsAuth v.1 → (BitCodec.encode (authRdec v.1)).length ≤ capResp)) ∧
    compFitsW w sEnc primWorstAns cC ρ ∧
    compQFit primWorstAns (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) cC ρ ∧
    SitesOK primWorstAns (fun e' ρ' =>
      exprExtra (pqAuthEMF w) e' ρ' ≤ opCharge (cwTightB true P.W0 (B_byte0.eval P)) e') cC ρ ∧
    compQFitAll primWorstAns (fun g xa =>
      QueryArgOK (B_dom0.eval P + 30000) (B_mk0.eval P) (B_dom0.eval P)
        (B_ad_worst.eval P) (B_byte0.eval P) (.inl g) xa) cC ρ := by
  intro cC ρ
  have hw0 : 0 < w := by have := hSide.1.1; omega
  letI : BitCodec (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote) :=
    (auHmWS w hw0).domCodec
  letI : BitCodec (Σ q : (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote),
    (wireSpec pqPrfHmacIface).Range q) := (auHmWS w hw0).pairCodec
  have hPF := m5CompParamsFit2 (B_byte := B_byte0) (B_ad := B_ad_worst) (B_arg := B_byte0)
    hSide hq_cap hc ⟨rfl, rfl⟩ bByte0_eval_le ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    P hu0 hu1 (hN0 ▸ cpaM5N0_le S b) hW0 hr0 hr1 hW
  have hCaps' : compCapsOK (m5Kmax b) P.N0 (canonPrfHmacC tightWidths (liftPrimToHmC cArm)) :=
    hN0 ▸ hCaps
  let r := evalCompShp false .worst B_byte0 B_mk0 B_dom0 B_ad_worst B_byte0 L_list0 N_nat0
    [argShp, cpaM5FpS, qFullShp] (canonPrfHmacC tightWidths (liftPrimToHmC cArm))
  have hArm0 : (match r.2 with
      | .prod rShp sOut =>
          r.1 && leShp sOut stOut && shpFitsB B_resp L_list0 N_nat0 rShp && checkRespShpB capResp rShp
      | _ => false) = true := hArm
  rcases hr2 : r.2 with _ | _ | _ | _ | ⟨rShp, sOut⟩ | _ | _ | _ <;>
    simp only [hr2] at hArm0 <;> try exact Bool.noConfusion hArm0
  simp only [Bool.and_eq_true] at hArm0
  have hResp0 : pureW0Shp rShp = true ∧ respMaxBits P_respMax rShp ≤ capResp :=
    checkRespShpB_sound hArm0.2
  obtain ⟨hSupp, hFits, hQAll, hSites⟩ := evalCompShp_sound (liftAnsPr primWorstAns)
    (fun P' hW' => primWorstAns_vshpOK P' hW')
    (canonPrfHmacC tightWidths (liftPrimToHmC cArm)) false [argShp, cpaM5FpS, qFullShp] P ρ
    hPF hCaps' (And.intro hArg (And.intro hSt (And.intro hQ trivial))) hArm0.1.1.1
  have hCanon : canonPrfHmacC tightWidths (liftPrimToHmC cArm) = liftPrimToHmC cC :=
    (liftPrimToHmC_canon tightWidths cArm).symm
  rw [hCanon] at hFits hQAll hSites
  have ht : isTightByteCap B_byte0 = true := by decide
  rw [ht] at hSites
  have hQAll' := (liftPrimToHmC_compQFitAll primWorstAns _ cC ρ).mp hQAll
  have hdom : B_dom0.eval P ≤ 2 ^ 17 := by dsimp only [B_dom0, Lin10.wireW, Lin10.eval]; omega
  have hBfit0 : Fits w (9 * B_byte0.eval P + 1536) := by
    have h64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hSide.1.1
    have hEv := bByte0_eval_le P (by omega)
    unfold Fits; omega
  have hBrespFit : Fits w (9 * B_resp.eval P + 1536) := fits_bResp hSide.1.1 (by omega) hB
  refine ⟨fun v hv => ?_,
    (liftPrimToHmC_compFitsW w sEnc primWorstAns cC ρ).mp hFits,
    compQFit_of_compQFitAll (fun g xa hqa => queryArgOK_to_authDomShort hdom g xa hqa) cC ρ hQAll',
    (liftPrimToHmC_sitesOK primWorstAns _ cC ρ).mp hSites, hQAll'⟩
  have hvL : v ∈ gsupp pqPrfHmacIface (liftAnsPr primWorstAns)
      (wireEval (canonPrfHmacC tightWidths (liftPrimToHmC cArm)) ρ) := by
    rw [hCanon, liftPrimToHmC_gsupp]; exact hv
  have hvOut : VShpOK P (.prod (authCodec S).R m5CpaShadowStHTy) v (.prod rShp sOut) := by
    have h0 : VShpOK P (.prod (authCodec S).R m5CpaShadowStHTy) v r.2 := hSupp v hvL
    rwa [hr2] at h0
  have hStOut := vshpOK_mono hW m5CpaShadowStHTy v.2 hwfOut hArm0.1.1.2 hvOut.2
  refine ⟨hStOut,
    ⟨vshpOK_valFitsW hW hBrespFit hPF.1.fitsL hPF.1.fitsN _ v.1 hArm0.1.2 hvOut.1,
     vshpOK_valFitsW hW hBfit0 hPF.1.fitsL hPF.1.fitsN _ v.2 hStFits hStOut⟩,
    fun hno => le_trans (encode_authRdec_le_respMaxBits hW (by omega) v.1 hno hResp0.1 hvOut.1) hResp0.2⟩

set_option linter.style.haveILetI false in
private theorem sendPre_worst_all {S : Setup} {b : QueryBudget} {w n q_cap c0 c1 : ℕ}
    (hSide : AuIntSide S b w n) (hq_cap : q_cap ≤ 2 ^ 20) (hc : c0 + c1 ≤ 2 * b.q_total)
    (cArm : Comp pqAtomicOps pqAuthPrimIface [authSendQAtomicTy, m5CpaShadowStHTy, (authCodec S).Q]
      m5CpaPreAtomHTy)
    (hCaps : compCapsOK (m5Kmax b) (cpaM5N0 S b) (canonPrfHmacC tightWidths (liftPrimToHmC cArm)))
    (hArm : checkCpaSendPreWorstB cpaM5FpS (shiftU0Shp cpaM5FpS) cpaChOutS cpaM5PayS cpaM5FpS
      B_resp_on_worst 67110912 (canonPrfHmacC tightWidths (liftPrimToHmC cArm)) = true)
    (P : EvalParams)
    (hu0 : P.u0 = c0) (hu1 : P.u1 = c1) (hN0 : P.N0 = cpaM5N0 S b)
    (hW0 : P.W0 = q_cap / 9) (hr0 : P.r0 = 0) (hr1 : P.r1 = 0)
    (hW : P.w1 + P.w2 + P.w3 + P.w4 ≤ P.W0)
    {x : authSendQAtomicTy.denote} {s : m5CpaShadowStHTy.denote} {qv : (authCodec S).Q.denote}
    (hArg : VShpOK P authSendQAtomicTy x qSendArgShp)
    (hSt : VShpOK P m5CpaShadowStHTy s cpaM5FpS)
    (hQ : VShpOK P (authCodec S).Q qv qFullShp) :
    let cC := canonAuthPrimC tightWidths cArm
    let ρ := Env.cons x (.cons s (.cons qv .nil))
    (∀ v ∈ gsupp pqAuthPrimIface primWorstAns (wireEval cC ρ),
      match v with
      | .inl (rv, s') =>
          VShpOK P m5CpaShadowStHTy s' (shiftU0Shp cpaM5FpS) ∧
          (NoDhSecretsAuth rv → (BitCodec.encode (authRdec rv)).length ≤ 67110912)
      | .inr (ch, pay, s') =>
          (BitCodec.encode ch).length ≤ 12000000 ∧
          VShpOK P m5CpaPayloadAtomTy pay cpaM5PayS ∧
          VShpOK P m5CpaShadowStHTy s' cpaM5FpS) ∧
    compFitsW w sEnc primWorstAns cC ρ ∧
    compQFit primWorstAns (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) cC ρ ∧
    SitesOK primWorstAns (fun e' ρ' =>
      exprExtra (pqAuthEMF w) e' ρ' ≤ opCharge (cwTightB true P.W0 (B_byte0.eval P)) e') cC ρ ∧
    compQFitAll primWorstAns (fun g xa =>
      QueryArgOK (B_dom0.eval P + 30000) (B_mk0.eval P) (B_dom0.eval P)
        (B_ad_worst.eval P) (B_byte0.eval P) (.inl g) xa) cC ρ := by
  intro cC ρ
  have hw0 : 0 < w := by have := hSide.1.1; omega
  letI : BitCodec (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote) :=
    (auHmWS w hw0).domCodec
  letI : BitCodec (Σ q : (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote),
    (wireSpec pqPrfHmacIface).Range q) := (auHmWS w hw0).pairCodec
  have hPF := m5CompParamsFit2 (B_byte := B_byte0) (B_ad := B_ad_worst) (B_arg := B_byte0)
    hSide hq_cap hc ⟨rfl, rfl⟩ bByte0_eval_le ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    P hu0 hu1 (hN0 ▸ cpaM5N0_le S b) hW0 hr0 hr1 hW
  have hCaps' : compCapsOK (m5Kmax b) P.N0 (canonPrfHmacC tightWidths (liftPrimToHmC cArm)) :=
    hN0 ▸ hCaps
  let r := evalCompShp false .worst B_byte0 B_mk0 B_dom0 B_ad_worst B_byte0 L_list0 N_nat0
    [qSendArgShp, cpaM5FpS, qFullShp] (canonPrfHmacC tightWidths (liftPrimToHmC cArm))
  have hArm0 : (match r.2 with
      | .sum (.prod rShp sL) (.prod chS (.prod payS sR)) =>
          r.1 && leShp sL (shiftU0Shp cpaM5FpS) && shpFitsB B_resp_on_worst L_list0 N_nat0 rShp &&
            checkRespShpB 67110912 rShp && leShp chS cpaChOutS && leShp payS cpaM5PayS &&
            leShp sR cpaM5FpS
      | _ => false) = true := hArm
  rcases hr2 : r.2 with _ | _ | _ | _ | _ | ⟨sl, sr⟩ | _ | _ <;>
    simp only [hr2] at hArm0 <;> try exact Bool.noConfusion hArm0
  rcases sl with _ | _ | _ | _ | ⟨rShp, sL⟩ | _ | _ | _ <;>
    first | exact Bool.noConfusion hArm0 | skip
  rcases sr with _ | _ | _ | _ | ⟨chS, sr2⟩ | _ | _ | _ <;>
    first | exact Bool.noConfusion hArm0 | skip
  rcases sr2 with _ | _ | _ | _ | ⟨payS, sR⟩ | _ | _ | _ <;>
    first | exact Bool.noConfusion hArm0 | skip
  simp only [Bool.and_eq_true] at hArm0
  have hResp0 : pureW0Shp rShp = true ∧ respMaxBits P_respMax rShp ≤ 67110912 :=
    checkRespShpB_sound hArm0.1.1.1.2
  obtain ⟨hSupp, hFits, hQAll, hSites⟩ := evalCompShp_sound (liftAnsPr primWorstAns)
    (fun P' hW' => primWorstAns_vshpOK P' hW')
    (canonPrfHmacC tightWidths (liftPrimToHmC cArm)) false [qSendArgShp, cpaM5FpS, qFullShp] P ρ
    hPF hCaps' (And.intro hArg (And.intro hSt (And.intro hQ trivial))) hArm0.1.1.1.1.1.1
  have hCanon : canonPrfHmacC tightWidths (liftPrimToHmC cArm) = liftPrimToHmC cC :=
    (liftPrimToHmC_canon tightWidths cArm).symm
  rw [hCanon] at hFits hQAll hSites
  have ht : isTightByteCap B_byte0 = true := by decide
  rw [ht] at hSites
  have hQAll' := (liftPrimToHmC_compQFitAll primWorstAns _ cC ρ).mp hQAll
  have hdom : B_dom0.eval P ≤ 2 ^ 17 := by dsimp only [B_dom0, Lin10.wireW, Lin10.eval]; omega
  refine ⟨fun v hv => ?_,
    (liftPrimToHmC_compFitsW w sEnc primWorstAns cC ρ).mp hFits,
    compQFit_of_compQFitAll (fun g xa hqa => queryArgOK_to_authDomShort hdom g xa hqa) cC ρ hQAll',
    (liftPrimToHmC_sitesOK primWorstAns _ cC ρ).mp hSites, hQAll'⟩
  have hvL : v ∈ gsupp pqPrfHmacIface (liftAnsPr primWorstAns)
      (wireEval (canonPrfHmacC tightWidths (liftPrimToHmC cArm)) ρ) := by
    rw [hCanon, liftPrimToHmC_gsupp]; exact hv
  have hvOut : VShpOK P m5CpaPreAtomHTy v (.sum (.prod rShp sL) (.prod chS (.prod payS sR))) := by
    have h0 : VShpOK P m5CpaPreAtomHTy v r.2 := hSupp v hvL
    rwa [hr2] at h0
  rcases v with ⟨rv, s'⟩ | ⟨ch, pay, s'⟩
  · refine ⟨vshpOK_mono hW m5CpaShadowStHTy s' wf_shiftU0_cpaM5Fp hArm0.1.1.1.1.1.2 hvOut.2.2.2,
      fun hno => le_trans (encode_authRdec_le_respMaxBits hW (by omega) rv hno hResp0.1 hvOut.2.2.1) hResp0.2⟩
  · have hCh := vshpOK_mono hW m5CpaChOutAtomTy ch
      (by decide : wfShp m5CpaChOutAtomTy cpaChOutS = true) hArm0.1.1.2 hvOut.2.2.1
    exact ⟨cpaChOutS_encode_le_12M (by omega) ch hCh,
      vshpOK_mono hW m5CpaPayloadAtomTy pay cpaM5PayS_meta_ok.1 hArm0.1.2 hvOut.2.2.2.1,
      vshpOK_mono hW m5CpaShadowStHTy s' cpaM5FpS_meta_ok.1 hArm0.2 hvOut.2.2.2.2⟩

set_option linter.style.haveILetI false in
private theorem arm_short_qfit {S : Setup} {b : QueryBudget} {w n q_cap c0 c1 : ℕ}
    (hSide : AuIntSide S b w n) (hq_cap : q_cap ≤ 2 ^ 20) (hc : c0 + c1 ≤ 2 * b.q_total)
    (hw0 : 0 < w)
    {argT : Ty pqAtomicSig} {argShp : VShp}
    (cArm : Comp pqAtomicOps pqAuthPrimIface [argT, m5CpaShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R m5CpaShadowStHTy))
    (hCaps : compCapsOK (m5Kmax b) (cpaM5N0 S b) (canonPrfHmacC tightWidths (liftPrimToHmC cArm)))
    (hArm : checkCpaArmShortB cpaM5FpS (shiftU0Shp cpaM5FpS) B_resp_on_worst argShp
      (canonPrfHmacC tightWidths (liftPrimToHmC cArm)) = true)
    (P : EvalParams)
    (hu0 : P.u0 = c0) (hu1 : P.u1 = c1) (hN0 : P.N0 = cpaM5N0 S b)
    (hW0 : P.W0 = q_cap / 9) (hr0 : P.r0 = 0) (hr1 : P.r1 = 0)
    (hW : P.w1 + P.w2 + P.w3 + P.w4 ≤ P.W0)
    {x : argT.denote} {s : m5CpaShadowStHTy.denote} {qv : (authCodec S).Q.denote}
    (hArg : VShpOK P argT x argShp)
    (hSt : VShpOK P m5CpaShadowStHTy s cpaM5FpS)
    (hQ : VShpOK P (authCodec S).Q qv qFullShp) :
    compQFit (I := pqAuthPrimIface) (auCpaShortAns w hw0 : AnsPred pqAuthPrimIface) AuCpaShortDom0
      (canonAuthPrimC tightWidths cArm) (.cons x (.cons s (.cons qv .nil))) := by
  letI : BitCodec (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote) :=
    (auHmWS w hw0).domCodec
  letI : BitCodec (Σ q : (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote),
    (wireSpec pqPrfHmacIface).Range q) := (auHmWS w hw0).pairCodec
  have hPF := m5CompParamsFit2 (B_byte := B_byte0) (B_ad := B_ad_short) (B_arg := B_byte0)
    hSide hq_cap hc ⟨rfl, rfl⟩ bByte0_eval_le ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    P hu0 hu1 (hN0 ▸ cpaM5N0_le S b) hW0 hr0 hr1 hW
  have hCaps' : compCapsOK (m5Kmax b) P.N0 (canonPrfHmacC tightWidths (liftPrimToHmC cArm)) :=
    hN0 ▸ hCaps
  let r := evalCompShp false .short B_byte0 B_mk0 B_dom0 B_ad_short B_byte0 L_list0 N_nat0
    [argShp, cpaM5FpS, qFullShp] (canonPrfHmacC tightWidths (liftPrimToHmC cArm))
  have hArm0 : (match r.2 with
      | .prod rShp sOut =>
          r.1 && leShp sOut (shiftU0Shp cpaM5FpS) && shpFitsB B_resp_on_worst L_list0 N_nat0 rShp
      | _ => false) = true := hArm
  rcases hr2 : r.2 with _ | _ | _ | _ | ⟨rShp, sOut⟩ | _ | _ | _ <;>
    simp only [hr2] at hArm0 <;> try exact Bool.noConfusion hArm0
  simp only [Bool.and_eq_true] at hArm0
  obtain ⟨_, _, hQAll, _⟩ := evalCompShp_sound
    (liftAnsPr (auCpaShortAns w hw0 : AnsPred pqAuthPrimIface))
    (fun P' hW' => cpaShortAns_vshpOK w hw0 P' hW')
    (canonPrfHmacC tightWidths (liftPrimToHmC cArm)) false [argShp, cpaM5FpS, qFullShp] P
    (.cons x (.cons s (.cons qv .nil))) hPF hCaps'
    (And.intro hArg (And.intro hSt (And.intro hQ trivial))) hArm0.1.1
  have hCanon : canonPrfHmacC tightWidths (liftPrimToHmC cArm) =
      liftPrimToHmC (canonAuthPrimC tightWidths cArm) :=
    (liftPrimToHmC_canon tightWidths cArm).symm
  rw [hCanon] at hQAll
  have hQAll' := (liftPrimToHmC_compQFitAll _ _ (canonAuthPrimC tightWidths cArm) _).mp hQAll
  have hmk : B_mk0.eval P ≤ 14563 := by dsimp only [B_mk0, Lin10.const, Lin10.eval]; omega
  have hdom : B_dom0.eval P ≤ 131072 := by dsimp only [B_dom0, Lin10.wireW, Lin10.eval]; omega
  have had : B_ad_short.eval P ≤ 200000 := by dsimp only [B_ad_short, Lin10.eval]; omega
  exact compQFit_of_compQFitAll (fun g xa hqa => queryArgOK_to_auCpaShortDom0 hmk hdom had g xa hqa)
    (canonAuthPrimC tightWidths cArm) _ hQAll'

set_option linter.style.haveILetI false in
private theorem sendPre_short_qfit {S : Setup} {b : QueryBudget} {w n q_cap c0 c1 : ℕ}
    (hSide : AuIntSide S b w n) (hq_cap : q_cap ≤ 2 ^ 20) (hc : c0 + c1 ≤ 2 * b.q_total)
    (hw0 : 0 < w)
    (cArm : Comp pqAtomicOps pqAuthPrimIface [authSendQAtomicTy, m5CpaShadowStHTy, (authCodec S).Q]
      m5CpaPreAtomHTy)
    (hCaps : compCapsOK (m5Kmax b) (cpaM5N0 S b) (canonPrfHmacC tightWidths (liftPrimToHmC cArm)))
    (hArm : checkCpaSendPreShortB cpaM5FpS (shiftU0Shp cpaM5FpS) cpaChOutS cpaM5PayS cpaM5FpS
      B_resp_on_worst (canonPrfHmacC tightWidths (liftPrimToHmC cArm)) = true)
    (P : EvalParams)
    (hu0 : P.u0 = c0) (hu1 : P.u1 = c1) (hN0 : P.N0 = cpaM5N0 S b)
    (hW0 : P.W0 = q_cap / 9) (hr0 : P.r0 = 0) (hr1 : P.r1 = 0)
    (hW : P.w1 + P.w2 + P.w3 + P.w4 ≤ P.W0)
    {x : authSendQAtomicTy.denote} {s : m5CpaShadowStHTy.denote} {qv : (authCodec S).Q.denote}
    (hArg : VShpOK P authSendQAtomicTy x qSendArgShp)
    (hSt : VShpOK P m5CpaShadowStHTy s cpaM5FpS)
    (hQ : VShpOK P (authCodec S).Q qv qFullShp) :
    compQFit (I := pqAuthPrimIface) (auCpaShortAns w hw0 : AnsPred pqAuthPrimIface) AuCpaShortDom0
      (canonAuthPrimC tightWidths cArm) (.cons x (.cons s (.cons qv .nil))) := by
  letI : BitCodec (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote) :=
    (auHmWS w hw0).domCodec
  letI : BitCodec (Σ q : (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote),
    (wireSpec pqPrfHmacIface).Range q) := (auHmWS w hw0).pairCodec
  have hPF := m5CompParamsFit2 (B_byte := B_byte0) (B_ad := B_ad_short) (B_arg := B_byte0)
    hSide hq_cap hc ⟨rfl, rfl⟩ bByte0_eval_le ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    P hu0 hu1 (hN0 ▸ cpaM5N0_le S b) hW0 hr0 hr1 hW
  have hCaps' : compCapsOK (m5Kmax b) P.N0 (canonPrfHmacC tightWidths (liftPrimToHmC cArm)) :=
    hN0 ▸ hCaps
  let r := evalCompShp false .short B_byte0 B_mk0 B_dom0 B_ad_short B_byte0 L_list0 N_nat0
    [qSendArgShp, cpaM5FpS, qFullShp] (canonPrfHmacC tightWidths (liftPrimToHmC cArm))
  have hArm0 : (match r.2 with
      | .sum (.prod rShp sL) (.prod chS (.prod payS sR)) =>
          r.1 && leShp sL (shiftU0Shp cpaM5FpS) && shpFitsB B_resp_on_worst L_list0 N_nat0 rShp &&
            leShp chS cpaChOutS && leShp payS cpaM5PayS && leShp sR cpaM5FpS
      | _ => false) = true := hArm
  rcases hr2 : r.2 with _ | _ | _ | _ | _ | ⟨sl, sr⟩ | _ | _ <;>
    simp only [hr2] at hArm0 <;> try exact Bool.noConfusion hArm0
  rcases sl with _ | _ | _ | _ | ⟨rShp, sL⟩ | _ | _ | _ <;>
    first | exact Bool.noConfusion hArm0 | skip
  rcases sr with _ | _ | _ | _ | ⟨chS, sr2⟩ | _ | _ | _ <;>
    first | exact Bool.noConfusion hArm0 | skip
  rcases sr2 with _ | _ | _ | _ | ⟨payS, sR⟩ | _ | _ | _ <;>
    first | exact Bool.noConfusion hArm0 | skip
  simp only [Bool.and_eq_true] at hArm0
  obtain ⟨_, _, hQAll, _⟩ := evalCompShp_sound
    (liftAnsPr (auCpaShortAns w hw0 : AnsPred pqAuthPrimIface))
    (fun P' hW' => cpaShortAns_vshpOK w hw0 P' hW')
    (canonPrfHmacC tightWidths (liftPrimToHmC cArm)) false [qSendArgShp, cpaM5FpS, qFullShp] P
    (.cons x (.cons s (.cons qv .nil))) hPF hCaps'
    (And.intro hArg (And.intro hSt (And.intro hQ trivial))) hArm0.1.1.1.1.1
  have hCanon : canonPrfHmacC tightWidths (liftPrimToHmC cArm) =
      liftPrimToHmC (canonAuthPrimC tightWidths cArm) :=
    (liftPrimToHmC_canon tightWidths cArm).symm
  rw [hCanon] at hQAll
  have hQAll' := (liftPrimToHmC_compQFitAll _ _ (canonAuthPrimC tightWidths cArm) _).mp hQAll
  have hmk : B_mk0.eval P ≤ 14563 := by dsimp only [B_mk0, Lin10.const, Lin10.eval]; omega
  have hdom : B_dom0.eval P ≤ 131072 := by dsimp only [B_dom0, Lin10.wireW, Lin10.eval]; omega
  have had : B_ad_short.eval P ≤ 200000 := by dsimp only [B_ad_short, Lin10.eval]; omega
  exact compQFit_of_compQFitAll (fun g xa hqa => queryArgOK_to_auCpaShortDom0 hmk hdom had g xa hqa)
    (canonAuthPrimC tightWidths cArm) _ hQAll'

private theorem wrapInl_canon_eq {S : Setup} {a : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (m : Comp pqAtomicOps pqAuthPrimIface (a :: m5CpaShadowStHTy :: Γ)
      (.prod (authCodec S).R m5CpaShadowStHTy)) :
    canonAuthPrimC tightWidths (cpaM5WrapInlH m) =
      .bind (canonAuthPrimC tightWidths m) (.ret (.inl .v0)) := rfl

private theorem wrapInl_compFitsW {S : Setup} {w : ℕ} {a : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (m : Comp pqAtomicOps pqAuthPrimIface (a :: m5CpaShadowStHTy :: Γ)
      (.prod (authCodec S).R m5CpaShadowStHTy))
    (ρ : Env (a :: m5CpaShadowStHTy :: Γ))
    (hF : compFitsW w sEnc primWorstAns (canonAuthPrimC tightWidths m) ρ)
    (hV : ∀ v ∈ gsupp pqAuthPrimIface primWorstAns (wireEval (canonAuthPrimC tightWidths m) ρ),
      ValFitsW w sEnc (.prod (authCodec S).R m5CpaShadowStHTy) v) :
    compFitsW w sEnc primWorstAns (canonAuthPrimC tightWidths (cpaM5WrapInlH m)) ρ :=
  ⟨hF, fun v hv => ⟨hV v hv, trivial⟩⟩

private theorem wrapInl_compQFit {S : Setup} (A : AnsPred pqAuthPrimIface)
    (Q : ∀ g : AuthPTag, (pqAuthPrimIface.dom g).denote → Prop)
    {a : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (m : Comp pqAtomicOps pqAuthPrimIface (a :: m5CpaShadowStHTy :: Γ)
      (.prod (authCodec S).R m5CpaShadowStHTy))
    (ρ : Env (a :: m5CpaShadowStHTy :: Γ))
    (hQ : compQFit A Q (canonAuthPrimC tightWidths m) ρ) :
    compQFit A Q (canonAuthPrimC tightWidths (cpaM5WrapInlH m)) ρ :=
  ⟨hQ, fun _ _ => trivial⟩

private theorem wrapInl_sites_qfit {S : Setup} {w : ℕ} {P : EvalParams}
    {a : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (m : Comp pqAtomicOps pqAuthPrimIface (a :: m5CpaShadowStHTy :: Γ)
      (.prod (authCodec S).R m5CpaShadowStHTy))
    (ρ : Env (a :: m5CpaShadowStHTy :: Γ))
    (hS : SitesOK primWorstAns (fun e' ρ' =>
      exprExtra (pqAuthEMF w) e' ρ' ≤ opCharge (cwTightB true P.W0 (B_byte0.eval P)) e')
      (canonAuthPrimC tightWidths m) ρ)
    (hQ : compQFitAll primWorstAns (fun g xa =>
      QueryArgOK (B_dom0.eval P + 30000) (B_mk0.eval P) (B_dom0.eval P)
        (B_ad_worst.eval P) (B_byte0.eval P) (.inl g) xa)
      (canonAuthPrimC tightWidths m) ρ) :
    SitesOK primWorstAns (fun e' ρ' =>
      exprExtra (pqAuthEMF w) e' ρ' ≤ opCharge (cwTightB true P.W0 (B_byte0.eval P)) e')
      (canonAuthPrimC tightWidths (cpaM5WrapInlH m)) ρ ∧
    compQFitAll primWorstAns (fun g xa =>
      QueryArgOK (B_dom0.eval P + 30000) (B_mk0.eval P) (B_dom0.eval P)
        (B_ad_worst.eval P) (B_byte0.eval P) (.inl g) xa)
      (canonAuthPrimC tightWidths (cpaM5WrapInlH m)) ρ :=
  ⟨⟨hS, fun _ _ => Nat.zero_le _⟩, ⟨hQ, fun _ _ => trivial⟩⟩

private structure ReachPostOut (S : Setup) (b : QueryBudget) (n q_cap c0 c1 : ℕ)
    (t : AuthQuery S) (v : ((authCodec S).R.prod m5CpaShadowStHTy).denote) : Prop where
  out :
    (if (authGame S).kind t = 0 then CpaM5Reach2 S b q_cap (c0 + 1) c1 v.2
     else CpaM5Reach2 S b q_cap c0 (c1 + 1) v.2) ∧
    (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤
      if (authGame S).kind t = 0 then n + 8 * 2 ^ 23 + 2048 else 3000

private structure ReachPreOut (S : Setup) (b : QueryBudget) (n q_cap c0 c1 : ℕ)
    (t : AuthQuery S) (v : m5CpaPreAtomHTy.denote) : Prop where
  out :
    match v with
    | .inl (r, s') =>
        (if (authGame S).kind t = 0 then CpaM5Reach2 S b q_cap (c0 + 1) c1 s'
         else CpaM5Reach2 S b q_cap c0 (c1 + 1) s') ∧
        (BitCodec.encode ((authCodec S).rdec t r)).length ≤
          if (authGame S).kind t = 0 then n + 8 * 2 ^ 23 + 2048 else 3000
    | .inr (ch, pay, s') =>
        (authGame S).kind t = 0 ∧ (BitCodec.encode ch).length ≤ 12000000 ∧
        CpaM5PayOK S b q_cap c0 c1 pay ∧ CpaM5Reach2 S b q_cap c0 c1 s'

private theorem postArm_supp_u0 {S : Setup} {b : QueryBudget} {w n q_cap c0 c1 : ℕ}
    (hSide : AuIntSide S b w n) (hq_cap : q_cap ≤ 2 ^ 20) (hcLe : c0 + c1 ≤ 2 * b.q_total)
    {argT : Ty pqAtomicSig} {argShp : VShp} {B_resp : Lin10}
    (hB : B_resp = B_resp_on_worst ∨ B_resp = B_resp_off_worst ∨ B_resp = B_resp_ro32)
    (cArm : Comp pqAtomicOps pqAuthPrimIface [argT, m5CpaShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R m5CpaShadowStHTy))
    (hCaps : compCapsOK (m5Kmax b) (cpaM5N0 S b) (canonPrfHmacC tightWidths (liftPrimToHmC cArm)))
    (hArm : checkCpaArmWorstRespB cpaM5FpS (shiftU0Shp cpaM5FpS) B_resp 67110912 argShp
      (canonPrfHmacC tightWidths (liftPrimToHmC cArm)) = true)
    (P : EvalParams)
    (hu0 : P.u0 = c0) (hu1 : P.u1 = c1) (hN0 : P.N0 = cpaM5N0 S b)
    (hW0 : P.W0 = q_cap / 9) (hr0 : P.r0 = 0) (hr1 : P.r1 = 0)
    (hW : P.w1 + P.w2 + P.w3 + P.w4 ≤ P.W0)
    {s : m5CpaShadowStHTy.denote} {t : AuthQuery S}
    (hSt : VShpOK P m5CpaShadowStHTy s cpaM5FpS)
    (hQ : VShpOK P (authCodec S).Q ((authCodec S).qenc t) qFullShp)
    (hk0 : (authGame S).kind t = 0)
    {x : argT.denote} (hArg : VShpOK P argT x argShp) :
    ∀ w0 ∈ gsupp pqAuthPrimIface primWorstAns
      (wireEval (canonAuthPrimC tightWidths cArm) (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil)))),
      NoDhSecretsAuth w0.1 → ReachPostOut S b n q_cap c0 c1 t w0 := by
  intro w0 hw0' hno'
  obtain ⟨hs', _, hr'⟩ := (arm_worst_all hSide hq_cap hcLe hB cArm hCaps hArm
    wf_shiftU0_cpaM5Fp shpFitsB_shiftU0_cpaM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW hArg hSt hQ).1 w0 hw0'
  have hrdec : (authCodec S).rdec t w0.1 = authRdec w0.1 := rfl
  refine ⟨?_⟩
  simp only [hk0, ↓reduceIte, hrdec]
  exact ⟨stOut0_reach hu0 hu1 hN0 hW0 hr0 hr1 _ hs', le_trans (hr' hno') (by omega)⟩

private theorem postArm_supp_u1 {S : Setup} {b : QueryBudget} {w n q_cap c0 c1 : ℕ}
    (hSide : AuIntSide S b w n) (hq_cap : q_cap ≤ 2 ^ 20) (hcLe : c0 + c1 ≤ 2 * b.q_total)
    {argT : Ty pqAtomicSig} {argShp : VShp} {B_resp : Lin10}
    (hB : B_resp = B_resp_on_worst ∨ B_resp = B_resp_off_worst ∨ B_resp = B_resp_ro32)
    (cArm : Comp pqAtomicOps pqAuthPrimIface [argT, m5CpaShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R m5CpaShadowStHTy))
    (hCaps : compCapsOK (m5Kmax b) (cpaM5N0 S b) (canonPrfHmacC tightWidths (liftPrimToHmC cArm)))
    (hArm : checkCpaArmWorstRespB cpaM5FpS (shiftU1Shp cpaM5FpS) B_resp 3000 argShp
      (canonPrfHmacC tightWidths (liftPrimToHmC cArm)) = true)
    (P : EvalParams)
    (hu0 : P.u0 = c0) (hu1 : P.u1 = c1) (hN0 : P.N0 = cpaM5N0 S b)
    (hW0 : P.W0 = q_cap / 9) (hr0 : P.r0 = 0) (hr1 : P.r1 = 0)
    (hW : P.w1 + P.w2 + P.w3 + P.w4 ≤ P.W0)
    {s : m5CpaShadowStHTy.denote} {t : AuthQuery S}
    (hSt : VShpOK P m5CpaShadowStHTy s cpaM5FpS)
    (hQ : VShpOK P (authCodec S).Q ((authCodec S).qenc t) qFullShp)
    (hkn : (authGame S).kind t ≠ 0)
    {x : argT.denote} (hArg : VShpOK P argT x argShp) :
    ∀ w0 ∈ gsupp pqAuthPrimIface primWorstAns
      (wireEval (canonAuthPrimC tightWidths cArm) (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil)))),
      NoDhSecretsAuth w0.1 → ReachPostOut S b n q_cap c0 c1 t w0 := by
  intro w0 hw0' hno'
  obtain ⟨hs', _, hr'⟩ := (arm_worst_all hSide hq_cap hcLe hB cArm hCaps hArm
    wf_shiftU1_cpaM5Fp shpFitsB_shiftU1_cpaM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW hArg hSt hQ).1 w0 hw0'
  have hrdec : (authCodec S).rdec t w0.1 = authRdec w0.1 := rfl
  refine ⟨?_⟩
  simp only [hkn, ↓reduceIte, hrdec]
  exact ⟨stOut1_reach hu0 hu1 hN0 hW0 hr0 hr1 _ hs', hr' hno'⟩

private theorem wrapInl_supp {S : Setup} {b : QueryBudget} {n q_cap c0 c1 : ℕ}
    {argT : Ty pqAtomicSig} {s : m5CpaShadowStHTy.denote} {t : AuthQuery S}
    (cArm : Comp pqAtomicOps pqAuthPrimIface [argT, m5CpaShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R m5CpaShadowStHTy))
    {x : argT.denote}
    (hArm : ∀ w0 ∈ gsupp pqAuthPrimIface primWorstAns
      (wireEval (canonAuthPrimC tightWidths cArm) (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil)))),
      NoDhSecretsAuth w0.1 → ReachPostOut S b n q_cap c0 c1 t w0) :
    ∀ v ∈ gsupp pqAuthPrimIface primWorstAns
      (wireEval (canonAuthPrimC tightWidths (cpaM5WrapInlH cArm))
        (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil)))),
      (∀ r s', v = .inl (r, s') → NoDhSecretsAuth r) → ReachPreOut S b n q_cap c0 c1 t v := by
  intro v hv hno
  rw [wrapInl_canon_eq] at hv
  dsimp only [wireEval] at hv
  obtain ⟨w0, hw0, hv1⟩ := mem_gsupp_bind hv
  have hvEq : v = .inl w0 := mem_gsupp_pure hv1
  subst hvEq
  exact ⟨(hArm w0 hw0 (hno w0.1 w0.2 rfl)).out⟩

private theorem sendPre_supp {S : Setup} {b : QueryBudget} {w n q_cap c0 c1 : ℕ}
    (hSide : AuIntSide S b w n) (hq_cap : q_cap ≤ 2 ^ 20) (hcLe : c0 + c1 ≤ 2 * b.q_total)
    (cArm : Comp pqAtomicOps pqAuthPrimIface [authSendQAtomicTy, m5CpaShadowStHTy, (authCodec S).Q]
      m5CpaPreAtomHTy)
    (hCaps : compCapsOK (m5Kmax b) (cpaM5N0 S b) (canonPrfHmacC tightWidths (liftPrimToHmC cArm)))
    (hArm : checkCpaSendPreWorstB cpaM5FpS (shiftU0Shp cpaM5FpS) cpaChOutS cpaM5PayS cpaM5FpS
      B_resp_on_worst 67110912 (canonPrfHmacC tightWidths (liftPrimToHmC cArm)) = true)
    (P : EvalParams)
    (hu0 : P.u0 = c0) (hu1 : P.u1 = c1) (hN0 : P.N0 = cpaM5N0 S b)
    (hW0 : P.W0 = q_cap / 9) (hr0 : P.r0 = 0) (hr1 : P.r1 = 0)
    (hW : P.w1 + P.w2 + P.w3 + P.w4 ≤ P.W0)
    {s : m5CpaShadowStHTy.denote} {t : AuthQuery S}
    (hSt : VShpOK P m5CpaShadowStHTy s cpaM5FpS)
    (hQ : VShpOK P (authCodec S).Q ((authCodec S).qenc t) qFullShp)
    (hk0 : (authGame S).kind t = 0)
    {x : authSendQAtomicTy.denote} (hArg : VShpOK P authSendQAtomicTy x qSendArgShp) :
    ∀ v ∈ gsupp pqAuthPrimIface primWorstAns
      (wireEval (canonAuthPrimC tightWidths cArm) (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil)))),
      (∀ r s', v = .inl (r, s') → NoDhSecretsAuth r) → ReachPreOut S b n q_cap c0 c1 t v := by
  intro v hv hno
  have h1 := (sendPre_worst_all hSide hq_cap hcLe cArm hCaps hArm P hu0 hu1 hN0 hW0 hr0 hr1 hW
    hArg hSt hQ).1 v hv
  rcases v with ⟨rv, s'⟩ | ⟨ch, pay, s'⟩
  · have hrdec : (authCodec S).rdec t rv = authRdec rv := rfl
    refine ⟨?_⟩
    simp only [hk0, ↓reduceIte, hrdec]
    exact ⟨stOut0_reach hu0 hu1 hN0 hW0 hr0 hr1 s' h1.1, le_trans (h1.2 (hno rv s' rfl)) (by omega)⟩
  · exact ⟨⟨hk0, h1.1, payOut_ok hu0 hu1 hN0 hW0 hr0 hr1 pay h1.2.1,
      stOutStay_reach hu0 hu1 hN0 hW0 hr0 hr1 s' h1.2.2⟩⟩

private theorem arm11Pre_supp {S : Setup} {b : QueryBudget} {n q_cap c0 c1 : ℕ}
    {s : m5CpaShadowStHTy.denote} {t : AuthQuery S}
    (hk0 : (authGame S).kind t = 0) (hR : CpaM5Reach2 S b q_cap c0 c1 s)
    (x : Unit) :
    ∀ v ∈ gsupp pqAuthPrimIface primWorstAns
      (wireEval (canonAuthPrimC tightWidths (.ret (.inl (.pair aNoneAtomicE .v1)) :
        Comp pqAtomicOps pqAuthPrimIface [.unit, m5CpaShadowStHTy, (authCodec S).Q] m5CpaPreAtomHTy))
        (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil)))),
      (∀ r s', v = .inl (r, s') → NoDhSecretsAuth r) → ReachPreOut S b n q_cap c0 c1 t v := by
  intro v hv _
  dsimp only [canonAuthPrimC, mapQueryComp] at hv
  have hvEq : v = .inl (.inl (), s) := mem_gsupp_pure hv
  subst hvEq
  have hSt0 : CpaM5Reach2 S b q_cap (c0 + 1) c1 s :=
    (vshpOK_shiftU0_iff (cpaM5BaseParams S b q_cap c0 c1) m5CpaShadowStHTy s cpaM5FpS).mp
      (vshpOK_mono (Nat.zero_le _) m5CpaShadowStHTy s wf_shiftU0_cpaM5Fp leShp_cpaM5Fp_shiftU0 hR)
  have hNone : (authCodec S).rdec t (.inl ()) = _root_.SignalPqxdh.AuthResponse.noneResp := rfl
  have hLen : (BitCodec.encode _root_.SignalPqxdh.AuthResponse.noneResp).length ≤ 100 := by
    change (BitCodec.encode (0 : ℕ)).length ≤ 100
    have h0 := encode_nat_len_le 0
    have h1 : Nat.log 2 (0 + 1) = 0 := by decide
    omega
  refine ⟨?_⟩
  simp only [hk0, ↓reduceIte, hNone]
  exact ⟨hSt0, by omega⟩

private theorem dispatch_post_supp {S : Setup} {b : QueryBudget} {n q_cap c0 c1 : ℕ}
    (s : m5CpaShadowStHTy.denote) (t : AuthQuery S)
    (a1 a2 : Comp pqAtomicOps pqAuthPrimIface [.nat, m5CpaShadowStHTy, (authCodec S).Q] (.prod (authCodec S).R m5CpaShadowStHTy))
    (a3 : Comp pqAtomicOps pqAuthPrimIface [.prod .nat .nat, m5CpaShadowStHTy, (authCodec S).Q] (.prod (authCodec S).R m5CpaShadowStHTy))
    (a4 : Comp pqAtomicOps pqAuthPrimIface [.prod .nat (.prod .nat .nat), m5CpaShadowStHTy, (authCodec S).Q] (.prod (authCodec S).R m5CpaShadowStHTy))
    (a5 a6 : Comp pqAtomicOps pqAuthPrimIface [authSendQAtomicTy, m5CpaShadowStHTy, (authCodec S).Q] (.prod (authCodec S).R m5CpaShadowStHTy))
    (a7 a8 : Comp pqAtomicOps pqAuthPrimIface [authRecvQAtomicTy, m5CpaShadowStHTy, (authCodec S).Q] (.prod (authCodec S).R m5CpaShadowStHTy))
    (a9 : Comp pqAtomicOps pqAuthPrimIface [PB 192, m5CpaShadowStHTy, (authCodec S).Q] (.prod (authCodec S).R m5CpaShadowStHTy))
    (a10 : Comp pqAtomicOps pqAuthPrimIface [.prod (PB 32) (PB 32), m5CpaShadowStHTy, (authCodec S).Q] (.prod (authCodec S).R m5CpaShadowStHTy))
    (a11 : Comp pqAtomicOps pqAuthPrimIface [.unit, m5CpaShadowStHTy, (authCodec S).Q] (.prod (authCodec S).R m5CpaShadowStHTy))
    (a12 : Comp pqAtomicOps pqAuthPrimIface [PB 32, m5CpaShadowStHTy, (authCodec S).Q] (.prod (authCodec S).R m5CpaShadowStHTy))
    (s1 : ∀ u, (authCodec S).qenc t = .inl u → ∀ w0 ∈ gsupp pqAuthPrimIface primWorstAns (wireEval a1 (.cons u (.cons s (.cons ((authCodec S).qenc t) .nil)))), NoDhSecretsAuth w0.1 → ReachPostOut S b n q_cap c0 c1 t w0)
    (s2 : ∀ u, (authCodec S).qenc t = .inr (.inl u) → ∀ w0 ∈ gsupp pqAuthPrimIface primWorstAns (wireEval a2 (.cons u (.cons s (.cons ((authCodec S).qenc t) .nil)))), NoDhSecretsAuth w0.1 → ReachPostOut S b n q_cap c0 c1 t w0)
    (s3 : ∀ x, (authCodec S).qenc t = .inr (.inr (.inl x)) → ∀ w0 ∈ gsupp pqAuthPrimIface primWorstAns (wireEval a3 (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil)))), NoDhSecretsAuth w0.1 → ReachPostOut S b n q_cap c0 c1 t w0)
    (s4 : ∀ x, (authCodec S).qenc t = .inr (.inr (.inr (.inl x))) → ∀ w0 ∈ gsupp pqAuthPrimIface primWorstAns (wireEval a4 (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil)))), NoDhSecretsAuth w0.1 → ReachPostOut S b n q_cap c0 c1 t w0)
    (s5 : ∀ x, (authCodec S).qenc t = .inr (.inr (.inr (.inr (.inl x)))) → ∀ w0 ∈ gsupp pqAuthPrimIface primWorstAns (wireEval a5 (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil)))), NoDhSecretsAuth w0.1 → ReachPostOut S b n q_cap c0 c1 t w0)
    (s6 : ∀ x, (authCodec S).qenc t = .inr (.inr (.inr (.inr (.inr (.inl x))))) → ∀ w0 ∈ gsupp pqAuthPrimIface primWorstAns (wireEval a6 (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil)))), NoDhSecretsAuth w0.1 → ReachPostOut S b n q_cap c0 c1 t w0)
    (s7 : ∀ x, (authCodec S).qenc t = .inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))) → ∀ w0 ∈ gsupp pqAuthPrimIface primWorstAns (wireEval a7 (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil)))), NoDhSecretsAuth w0.1 → ReachPostOut S b n q_cap c0 c1 t w0)
    (s8 : ∀ x, (authCodec S).qenc t = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))) → ∀ w0 ∈ gsupp pqAuthPrimIface primWorstAns (wireEval a8 (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil)))), NoDhSecretsAuth w0.1 → ReachPostOut S b n q_cap c0 c1 t w0)
    (s9 : ∀ x, (authCodec S).qenc t = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))) → ∀ w0 ∈ gsupp pqAuthPrimIface primWorstAns (wireEval a9 (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil)))), NoDhSecretsAuth w0.1 → ReachPostOut S b n q_cap c0 c1 t w0)
    (s10 : ∀ x, (authCodec S).qenc t = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))))) → ∀ w0 ∈ gsupp pqAuthPrimIface primWorstAns (wireEval a10 (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil)))), NoDhSecretsAuth w0.1 → ReachPostOut S b n q_cap c0 c1 t w0)
    (s11 : ∀ x, (authCodec S).qenc t = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))))) → ∀ w0 ∈ gsupp pqAuthPrimIface primWorstAns (wireEval a11 (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil)))), NoDhSecretsAuth w0.1 → ReachPostOut S b n q_cap c0 c1 t w0)
    (s12 : ∀ x, (authCodec S).qenc t = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr x)))))))))) → ∀ w0 ∈ gsupp pqAuthPrimIface primWorstAns (wireEval a12 (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil)))), NoDhSecretsAuth w0.1 → ReachPostOut S b n q_cap c0 c1 t w0)
    (v : ((authCodec S).R.prod m5CpaShadowStHTy).denote)
    (hv1 : v ∈ gsupp pqAuthPrimIface primWorstAns
      (wireEval (dispatchAuthQ .v1 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12)
        (.cons s (.cons ((authCodec S).qenc t) .nil))))
    (hno : NoDhSecretsAuth v.1) :
    ReachPostOut S b n q_cap c0 c1 t v :=
  gsupp_dispatchAuthQ (Γ := [m5CpaShadowStHTy, (authCodec S).Q])
    (out := .prod (authCodec S).R m5CpaShadowStHTy)
    primWorstAns .v1 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
    (.cons s (.cons ((authCodec S).qenc t) .nil))
    (P := fun v' => NoDhSecretsAuth v'.1 → ReachPostOut S b n q_cap c0 c1 t v')
    s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 v hv1 hno

private theorem dispatch_pre_supp {S : Setup} {b : QueryBudget} {n q_cap c0 c1 : ℕ}
    (s : m5CpaShadowStHTy.denote) (t : AuthQuery S)
    (a1 a2 : Comp pqAtomicOps pqAuthPrimIface [.nat, m5CpaShadowStHTy, (authCodec S).Q] m5CpaPreAtomHTy)
    (a3 : Comp pqAtomicOps pqAuthPrimIface [.prod .nat .nat, m5CpaShadowStHTy, (authCodec S).Q] m5CpaPreAtomHTy)
    (a4 : Comp pqAtomicOps pqAuthPrimIface [.prod .nat (.prod .nat .nat), m5CpaShadowStHTy, (authCodec S).Q] m5CpaPreAtomHTy)
    (a5 a6 : Comp pqAtomicOps pqAuthPrimIface [authSendQAtomicTy, m5CpaShadowStHTy, (authCodec S).Q] m5CpaPreAtomHTy)
    (a7 a8 : Comp pqAtomicOps pqAuthPrimIface [authRecvQAtomicTy, m5CpaShadowStHTy, (authCodec S).Q] m5CpaPreAtomHTy)
    (a9 : Comp pqAtomicOps pqAuthPrimIface [PB 192, m5CpaShadowStHTy, (authCodec S).Q] m5CpaPreAtomHTy)
    (a10 : Comp pqAtomicOps pqAuthPrimIface [.prod (PB 32) (PB 32), m5CpaShadowStHTy, (authCodec S).Q] m5CpaPreAtomHTy)
    (a11 : Comp pqAtomicOps pqAuthPrimIface [.unit, m5CpaShadowStHTy, (authCodec S).Q] m5CpaPreAtomHTy)
    (a12 : Comp pqAtomicOps pqAuthPrimIface [PB 32, m5CpaShadowStHTy, (authCodec S).Q] m5CpaPreAtomHTy)
    (s1 : ∀ u, (authCodec S).qenc t = .inl u → ∀ v ∈ gsupp pqAuthPrimIface primWorstAns (wireEval a1 (.cons u (.cons s (.cons ((authCodec S).qenc t) .nil)))), (∀ r s', v = .inl (r, s') → NoDhSecretsAuth r) → ReachPreOut S b n q_cap c0 c1 t v)
    (s2 : ∀ u, (authCodec S).qenc t = .inr (.inl u) → ∀ v ∈ gsupp pqAuthPrimIface primWorstAns (wireEval a2 (.cons u (.cons s (.cons ((authCodec S).qenc t) .nil)))), (∀ r s', v = .inl (r, s') → NoDhSecretsAuth r) → ReachPreOut S b n q_cap c0 c1 t v)
    (s3 : ∀ x, (authCodec S).qenc t = .inr (.inr (.inl x)) → ∀ v ∈ gsupp pqAuthPrimIface primWorstAns (wireEval a3 (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil)))), (∀ r s', v = .inl (r, s') → NoDhSecretsAuth r) → ReachPreOut S b n q_cap c0 c1 t v)
    (s4 : ∀ x, (authCodec S).qenc t = .inr (.inr (.inr (.inl x))) → ∀ v ∈ gsupp pqAuthPrimIface primWorstAns (wireEval a4 (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil)))), (∀ r s', v = .inl (r, s') → NoDhSecretsAuth r) → ReachPreOut S b n q_cap c0 c1 t v)
    (s5 : ∀ x, (authCodec S).qenc t = .inr (.inr (.inr (.inr (.inl x)))) → ∀ v ∈ gsupp pqAuthPrimIface primWorstAns (wireEval a5 (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil)))), (∀ r s', v = .inl (r, s') → NoDhSecretsAuth r) → ReachPreOut S b n q_cap c0 c1 t v)
    (s6 : ∀ x, (authCodec S).qenc t = .inr (.inr (.inr (.inr (.inr (.inl x))))) → ∀ v ∈ gsupp pqAuthPrimIface primWorstAns (wireEval a6 (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil)))), (∀ r s', v = .inl (r, s') → NoDhSecretsAuth r) → ReachPreOut S b n q_cap c0 c1 t v)
    (s7 : ∀ x, (authCodec S).qenc t = .inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))) → ∀ v ∈ gsupp pqAuthPrimIface primWorstAns (wireEval a7 (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil)))), (∀ r s', v = .inl (r, s') → NoDhSecretsAuth r) → ReachPreOut S b n q_cap c0 c1 t v)
    (s8 : ∀ x, (authCodec S).qenc t = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))) → ∀ v ∈ gsupp pqAuthPrimIface primWorstAns (wireEval a8 (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil)))), (∀ r s', v = .inl (r, s') → NoDhSecretsAuth r) → ReachPreOut S b n q_cap c0 c1 t v)
    (s9 : ∀ x, (authCodec S).qenc t = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))) → ∀ v ∈ gsupp pqAuthPrimIface primWorstAns (wireEval a9 (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil)))), (∀ r s', v = .inl (r, s') → NoDhSecretsAuth r) → ReachPreOut S b n q_cap c0 c1 t v)
    (s10 : ∀ x, (authCodec S).qenc t = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))))) → ∀ v ∈ gsupp pqAuthPrimIface primWorstAns (wireEval a10 (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil)))), (∀ r s', v = .inl (r, s') → NoDhSecretsAuth r) → ReachPreOut S b n q_cap c0 c1 t v)
    (s11 : ∀ x, (authCodec S).qenc t = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))))) → ∀ v ∈ gsupp pqAuthPrimIface primWorstAns (wireEval a11 (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil)))), (∀ r s', v = .inl (r, s') → NoDhSecretsAuth r) → ReachPreOut S b n q_cap c0 c1 t v)
    (s12 : ∀ x, (authCodec S).qenc t = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr x)))))))))) → ∀ v ∈ gsupp pqAuthPrimIface primWorstAns (wireEval a12 (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil)))), (∀ r s', v = .inl (r, s') → NoDhSecretsAuth r) → ReachPreOut S b n q_cap c0 c1 t v)
    (v : m5CpaPreAtomHTy.denote)
    (hv1 : v ∈ gsupp pqAuthPrimIface primWorstAns
      (wireEval (dispatchAuthQ .v1 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12)
        (.cons s (.cons ((authCodec S).qenc t) .nil))))
    (hno : ∀ r s', v = .inl (r, s') → NoDhSecretsAuth r) :
    ReachPreOut S b n q_cap c0 c1 t v :=
  gsupp_dispatchAuthQ (Γ := [m5CpaShadowStHTy, (authCodec S).Q])
    (out := m5CpaPreAtomHTy)
    primWorstAns .v1 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
    (.cons s (.cons ((authCodec S).qenc t) .nil))
    (P := fun v' => (∀ r s', v' = .inl (r, s') → NoDhSecretsAuth r) → ReachPreOut S b n q_cap c0 c1 t v')
    s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 v hv1 hno

section HandleDispatch
attribute [local irreducible] cpaM5Arm1 cpaM5Arm2 cpaM5Arm3 cpaM5Arm4
  cpaM5Arm5Pre cpaM5Arm6Pre cpaM5Arm5Post cpaM5Arm6Post
  cpaM5Arm7 cpaM5Arm8 cpaM5Arm9 cpaM5Arm10 cpaM5Arm11 cpaM5Arm12

set_option linter.constructorNameAsVariable false in
set_option linter.style.haveILetI false in
private theorem handlePre_worst_supp {S : Setup} {b : QueryBudget} {w n q_cap c0 c1 : ℕ}
    (hSide : AuIntSide S b w n) (hq_cap : q_cap ≤ 2 ^ 20) (hc : c0 + c1 < 2 * b.q_total)
    (hw0 : 0 < w) (s : m5CpaShadowStHTy.denote) (t : AuthQuery S)
    (hlen : ((authGame S).encQ t).length ≤ q_cap) (hR : CpaM5Reach2 S b q_cap c0 c1 s) :
    ∀ v ∈ gsupp (auCpaJ w hw0) (auCpaAns w hw0)
      (wireEval (I := auCpaJ w hw0) (canonAuCpaM5R2 S b w hw0).handlePre (.cons s (.cons ((authCodec S).qenc t) .nil))),
      match v with
      | .inl (r, s') =>
          (if (authGame S).kind t = 0 then CpaM5Reach2 S b q_cap (c0 + 1) c1 s'
           else CpaM5Reach2 S b q_cap c0 (c1 + 1) s') ∧
          (BitCodec.encode ((authCodec S).rdec t r)).length ≤
            if (authGame S).kind t = 0 then n + 8 * 2 ^ 23 + 2048 else 3000
      | .inr (ch, pay, s') =>
          (authGame S).kind t = 0 ∧ (BitCodec.encode ch).length ≤ 12000000 ∧
          CpaM5PayOK S b q_cap c0 c1 pay ∧ CpaM5Reach2 S b q_cap c0 c1 s' := by
  have hcLe : c0 + c1 ≤ 2 * b.q_total := le_of_lt hc
  let P := m5CpaQueryParams S b q_cap c0 c1 t
  obtain ⟨hu0, hu1, hN0, hW0, hr0, hr1, hW, hQ⟩ :=
    m5CpaQueryParams_props (b := b) (c0 := c0) (c1 := c1) hSide.2.2.1 t hlen
  have hStP := m5CpaQuery_stP hSide.2.2.1 hlen hR
  obtain ⟨_, _, _, _, cp1, cp2, cp3, cp4, cp5p, cp6p, _, _, cp7, cp8, cp9, cp10, _, cp12⟩ := m5CpaCanon_capsOK hSide
  obtain ⟨w1, w2, w3, w4, w5p, w6p, _, _, w7, w8, w9, w10, _, w12⟩ := m5CpaArms_worst_ok S (AuthKindFuels.ofBudget S b)
  have hQA := qenc_arm_vshpOK hQ
  have hK := authQenc_arm_kind S t
  intro v hv
  have hv1 := mem_gsupp_auCpa hw0 (canonAuthPrimC tightWidths (aeadCpaM5_1KeyKindProgH S b).handlePre)
    (.cons s (.cons ((authCodec S).qenc t) .nil)) hv
  have hno := m5CpaHandlePre_noDhSecrets S b s ((authCodec S).qenc t) v hv1
  have hvDisp := Eq.mp (congrArg
    (fun c => v ∈ gsupp pqAuthPrimIface primWorstAns (wireEval c (.cons s (.cons ((authCodec S).qenc t) .nil))))
    (canonHandlePre_eq_dispatch S b)) hv1
  have hRes := (dispatch_pre_supp (n := n) s t _ _ _ _ _ _ _ _ _ _ _ _
    (fun u hu => wrapInl_supp _ (postArm_supp_u0 hSide hq_cap hcLe (Or.inr (Or.inl rfl)) _ cp1 w1 P hu0 hu1 hN0 hW0 hr0 hr1 hW hStP hQ (hK.1 u hu) (hQA.1 u hu)))
    (fun u hu => wrapInl_supp _ (postArm_supp_u0 hSide hq_cap hcLe (Or.inr (Or.inl rfl)) _ cp2 w2 P hu0 hu1 hN0 hW0 hr0 hr1 hW hStP hQ (hK.2.1 u hu) (hQA.2.1 u hu)))
    (fun x hx => wrapInl_supp _ (postArm_supp_u0 hSide hq_cap hcLe (Or.inr (Or.inl rfl)) _ cp3 w3 P hu0 hu1 hN0 hW0 hr0 hr1 hW hStP hQ (hK.2.2.1 x hx) (hQA.2.2.1 x hx)))
    (fun x hx => wrapInl_supp _ (postArm_supp_u0 hSide hq_cap hcLe (Or.inr (Or.inl rfl)) _ cp4 w4 P hu0 hu1 hN0 hW0 hr0 hr1 hW hStP hQ (hK.2.2.2.1 x hx) (hQA.2.2.2.1 x hx)))
    (fun x hx => sendPre_supp hSide hq_cap hcLe _ cp5p w5p P hu0 hu1 hN0 hW0 hr0 hr1 hW hStP hQ (hK.2.2.2.2.1 x hx) (hQA.2.2.2.2.1 x hx))
    (fun x hx => sendPre_supp hSide hq_cap hcLe _ cp6p w6p P hu0 hu1 hN0 hW0 hr0 hr1 hW hStP hQ (hK.2.2.2.2.2.1 x hx) (hQA.2.2.2.2.2.1 x hx))
    (fun x hx => wrapInl_supp _ (postArm_supp_u0 hSide hq_cap hcLe (Or.inl rfl) _ cp7 w7 P hu0 hu1 hN0 hW0 hr0 hr1 hW hStP hQ (hK.2.2.2.2.2.2.1 x hx) (hQA.2.2.2.2.2.2.1 x hx)))
    (fun x hx => wrapInl_supp _ (postArm_supp_u0 hSide hq_cap hcLe (Or.inl rfl) _ cp8 w8 P hu0 hu1 hN0 hW0 hr0 hr1 hW hStP hQ (hK.2.2.2.2.2.2.2.1 x hx) (hQA.2.2.2.2.2.2.2.1 x hx)))
    (fun x hx => wrapInl_supp _ (postArm_supp_u1 hSide hq_cap hcLe (Or.inr (Or.inr rfl)) _ cp9 w9 P hu0 hu1 hN0 hW0 hr0 hr1 hW hStP hQ (hK.2.2.2.2.2.2.2.2.1 x hx) (hQA.2.2.2.2.2.2.2.2.1 x hx)))
    (fun x hx => wrapInl_supp _ (postArm_supp_u1 hSide hq_cap hcLe (Or.inr (Or.inr rfl)) _ cp10 w10 P hu0 hu1 hN0 hW0 hr0 hr1 hW hStP hQ (hK.2.2.2.2.2.2.2.2.2.1 x hx) (hQA.2.2.2.2.2.2.2.2.2.1 x hx)))
    (fun x hx => arm11Pre_supp (hK.2.2.2.2.2.2.2.2.2.2.1 x hx) hR x)
    (fun x hx => wrapInl_supp _ (postArm_supp_u0 hSide hq_cap hcLe (Or.inr (Or.inl rfl)) _ cp12 w12 P hu0 hu1 hN0 hW0 hr0 hr1 hW hStP hQ (hK.2.2.2.2.2.2.2.2.2.2.2 x hx) (hQA.2.2.2.2.2.2.2.2.2.2.2 x hx)))
    v hvDisp hno).out
  rcases v with ⟨r, s'⟩ | ⟨ch, pay, s'⟩ <;> exact hRes

set_option linter.constructorNameAsVariable false in
set_option linter.style.haveILetI false in
private theorem handlePost_worst_supp {S : Setup} {b : QueryBudget} {w n q_cap c0 c1 : ℕ}
    (hSide : AuIntSide S b w n) (hq_cap : q_cap ≤ 2 ^ 20) (hc : c0 + c1 < 2 * b.q_total)
    (hw0 : 0 < w) (s : m5CpaShadowStHTy.denote) (t : AuthQuery S)
    (hlen : ((authGame S).encQ t).length ≤ q_cap) (hR : CpaM5Reach2 S b q_cap c0 c1 s) :
    ∀ v ∈ gsupp (auCpaJ w hw0) (auCpaAns w hw0)
      (wireEval (I := auCpaJ w hw0) (canonAuCpaM5R2 S b w hw0).handlePost (.cons s (.cons ((authCodec S).qenc t) .nil))),
      (if (authGame S).kind t = 0 then CpaM5Reach2 S b q_cap (c0 + 1) c1 v.2
       else CpaM5Reach2 S b q_cap c0 (c1 + 1) v.2) ∧
      (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤
        if (authGame S).kind t = 0 then n + 8 * 2 ^ 23 + 2048 else 3000 := by
  have hcLe : c0 + c1 ≤ 2 * b.q_total := le_of_lt hc
  let P := m5CpaQueryParams S b q_cap c0 c1 t
  obtain ⟨hu0, hu1, hN0, hW0, hr0, hr1, hW, hQ⟩ :=
    m5CpaQueryParams_props (b := b) (c0 := c0) (c1 := c1) hSide.2.2.1 t hlen
  have hStP := m5CpaQuery_stP hSide.2.2.1 hlen hR
  obtain ⟨_, _, _, _, cp1, cp2, cp3, cp4, _, _, cp5q, cp6q, cp7, cp8, cp9, cp10, cp11, cp12⟩ := m5CpaCanon_capsOK hSide
  obtain ⟨w1, w2, w3, w4, _, _, w5q, w6q, w7, w8, w9, w10, w11, w12⟩ := m5CpaArms_worst_ok S (AuthKindFuels.ofBudget S b)
  have hQA := qenc_arm_vshpOK hQ
  have hK := authQenc_arm_kind S t
  intro v hv
  have hv1 := mem_gsupp_auCpa hw0 (canonAuthPrimC tightWidths (aeadCpaM5_1KeyKindProgH S b).handlePost)
    (.cons s (.cons ((authCodec S).qenc t) .nil)) hv
  have hno := m5CpaHandlePost_noDhSecrets S b s ((authCodec S).qenc t) v hv1
  have hvDisp := Eq.mp (congrArg
    (fun c => v ∈ gsupp pqAuthPrimIface primWorstAns (wireEval c (.cons s (.cons ((authCodec S).qenc t) .nil))))
    (canonHandlePost_eq_dispatch S b)) hv1
  exact (dispatch_post_supp (n := n) s t _ _ _ _ _ _ _ _ _ _ _ _
    (fun u hu => postArm_supp_u0 hSide hq_cap hcLe (Or.inr (Or.inl rfl)) _ cp1 w1 P hu0 hu1 hN0 hW0 hr0 hr1 hW hStP hQ (hK.1 u hu) (hQA.1 u hu))
    (fun u hu => postArm_supp_u0 hSide hq_cap hcLe (Or.inr (Or.inl rfl)) _ cp2 w2 P hu0 hu1 hN0 hW0 hr0 hr1 hW hStP hQ (hK.2.1 u hu) (hQA.2.1 u hu))
    (fun x hx => postArm_supp_u0 hSide hq_cap hcLe (Or.inr (Or.inl rfl)) _ cp3 w3 P hu0 hu1 hN0 hW0 hr0 hr1 hW hStP hQ (hK.2.2.1 x hx) (hQA.2.2.1 x hx))
    (fun x hx => postArm_supp_u0 hSide hq_cap hcLe (Or.inr (Or.inl rfl)) _ cp4 w4 P hu0 hu1 hN0 hW0 hr0 hr1 hW hStP hQ (hK.2.2.2.1 x hx) (hQA.2.2.2.1 x hx))
    (fun x hx => postArm_supp_u0 hSide hq_cap hcLe (Or.inl rfl) _ cp5q w5q P hu0 hu1 hN0 hW0 hr0 hr1 hW hStP hQ (hK.2.2.2.2.1 x hx) (hQA.2.2.2.2.1 x hx))
    (fun x hx => postArm_supp_u0 hSide hq_cap hcLe (Or.inl rfl) _ cp6q w6q P hu0 hu1 hN0 hW0 hr0 hr1 hW hStP hQ (hK.2.2.2.2.2.1 x hx) (hQA.2.2.2.2.2.1 x hx))
    (fun x hx => postArm_supp_u0 hSide hq_cap hcLe (Or.inl rfl) _ cp7 w7 P hu0 hu1 hN0 hW0 hr0 hr1 hW hStP hQ (hK.2.2.2.2.2.2.1 x hx) (hQA.2.2.2.2.2.2.1 x hx))
    (fun x hx => postArm_supp_u0 hSide hq_cap hcLe (Or.inl rfl) _ cp8 w8 P hu0 hu1 hN0 hW0 hr0 hr1 hW hStP hQ (hK.2.2.2.2.2.2.2.1 x hx) (hQA.2.2.2.2.2.2.2.1 x hx))
    (fun x hx => postArm_supp_u1 hSide hq_cap hcLe (Or.inr (Or.inr rfl)) _ cp9 w9 P hu0 hu1 hN0 hW0 hr0 hr1 hW hStP hQ (hK.2.2.2.2.2.2.2.2.1 x hx) (hQA.2.2.2.2.2.2.2.2.1 x hx))
    (fun x hx => postArm_supp_u1 hSide hq_cap hcLe (Or.inr (Or.inr rfl)) _ cp10 w10 P hu0 hu1 hN0 hW0 hr0 hr1 hW hStP hQ (hK.2.2.2.2.2.2.2.2.2.1 x hx) (hQA.2.2.2.2.2.2.2.2.2.1 x hx))
    (fun x hx => postArm_supp_u0 hSide hq_cap hcLe (Or.inr (Or.inl rfl)) _ cp11 w11 P hu0 hu1 hN0 hW0 hr0 hr1 hW hStP hQ (hK.2.2.2.2.2.2.2.2.2.2.1 x hx) (hQA.2.2.2.2.2.2.2.2.2.2.1 x hx))
    (fun x hx => postArm_supp_u0 hSide hq_cap hcLe (Or.inr (Or.inl rfl)) _ cp12 w12 P hu0 hu1 hN0 hW0 hr0 hr1 hW hStP hQ (hK.2.2.2.2.2.2.2.2.2.2.2 x hx) (hQA.2.2.2.2.2.2.2.2.2.2.2 x hx))
    v hvDisp hno).out

set_option linter.constructorNameAsVariable false in
set_option linter.style.haveILetI false in
private theorem handlePre_worst_fits_qfit {S : Setup} {b : QueryBudget} {w n q_cap c0 c1 : ℕ}
    (hSide : AuIntSide S b w n) (hq_cap : q_cap ≤ 2 ^ 20) (hc : c0 + c1 < 2 * b.q_total)
    (hw0 : 0 < w) (s : m5CpaShadowStHTy.denote) (t : AuthQuery S)
    (hlen : ((authGame S).encQ t).length ≤ q_cap) (hR : CpaM5Reach2 S b q_cap c0 c1 s) :
    compFitsW w sEnc (auCpaAns w hw0) (canonAuCpaM5R2 S b w hw0).handlePre (.cons s (.cons ((authCodec S).qenc t) .nil)) ∧
    compQFit (auCpaAns w hw0) (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
      (canonAuCpaM5R2 S b w hw0).handlePre (.cons s (.cons ((authCodec S).qenc t) .nil)) := by
  let P := m5CpaQueryParams S b q_cap c0 c1 t
  obtain ⟨hu0, hu1, hN0, hW0, hr0, hr1, hW, hQ⟩ :=
    m5CpaQueryParams_props (b := b) (c0 := c0) (c1 := c1) hSide.2.2.1 t hlen
  have hStP := m5CpaQuery_stP hSide.2.2.1 hlen hR
  obtain ⟨_, _, _, _, cp1, cp2, cp3, cp4, cp5p, cp6p, _, _, cp7, cp8, cp9, cp10, _, cp12⟩ := m5CpaCanon_capsOK hSide
  obtain ⟨w1, w2, w3, w4, w5p, w6p, _, _, w7, w8, w9, w10, _, w12⟩ := m5CpaArms_worst_ok S (AuthKindFuels.ofBudget S b)
  have hQA := qenc_arm_vshpOK hQ
  have hcLe : c0 + c1 ≤ 2 * b.q_total := le_of_lt hc
  refine ⟨?_, ?_⟩
  · refine (compFitsW_auCpa_iff hw0 (canonAuthPrimC tightWidths (aeadCpaM5_1KeyKindProgH S b).handlePre) _).mpr ?_
    rw [canonHandlePre_eq_dispatch S b]; apply compFitsW_dispatchAuthQ
    · trivial
    · exact fun u hu => let h := arm_worst_all hSide hq_cap hcLe (Or.inr (Or.inl rfl)) (cpaM5Arm1 S _) cp1 w1 wf_shiftU0_cpaM5Fp shpFitsB_shiftU0_cpaM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.1 u hu) hStP hQ; wrapInl_compFitsW (cpaM5Arm1 S _) _ h.2.1 (fun v hv => (h.1 v hv).2.1)
    · exact fun u hu => let h := arm_worst_all hSide hq_cap hcLe (Or.inr (Or.inl rfl)) (cpaM5Arm2 S _) cp2 w2 wf_shiftU0_cpaM5Fp shpFitsB_shiftU0_cpaM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.1 u hu) hStP hQ; wrapInl_compFitsW (cpaM5Arm2 S _) _ h.2.1 (fun v hv => (h.1 v hv).2.1)
    · exact fun x hx => let h := arm_worst_all hSide hq_cap hcLe (Or.inr (Or.inl rfl)) (cpaM5Arm3 S _) cp3 w3 wf_shiftU0_cpaM5Fp shpFitsB_shiftU0_cpaM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.1 x hx) hStP hQ; wrapInl_compFitsW (cpaM5Arm3 S _) _ h.2.1 (fun v hv => (h.1 v hv).2.1)
    · exact fun x hx => let h := arm_worst_all hSide hq_cap hcLe (Or.inr (Or.inl rfl)) (cpaM5Arm4 S _) cp4 w4 wf_shiftU0_cpaM5Fp shpFitsB_shiftU0_cpaM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.1 x hx) hStP hQ; wrapInl_compFitsW (cpaM5Arm4 S _) _ h.2.1 (fun v hv => (h.1 v hv).2.1)
    · exact fun x hx => (sendPre_worst_all hSide hq_cap hcLe (cpaM5Arm5Pre S _) cp5p w5p P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.1 x hx) hStP hQ).2.1
    · exact fun x hx => (sendPre_worst_all hSide hq_cap hcLe (cpaM5Arm6Pre S _) cp6p w6p P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.1 x hx) hStP hQ).2.1
    · exact fun x hx => let h := arm_worst_all hSide hq_cap hcLe (Or.inl rfl) (cpaM5Arm7 S _) cp7 w7 wf_shiftU0_cpaM5Fp shpFitsB_shiftU0_cpaM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.1 x hx) hStP hQ; wrapInl_compFitsW (cpaM5Arm7 S _) _ h.2.1 (fun v hv => (h.1 v hv).2.1)
    · exact fun x hx => let h := arm_worst_all hSide hq_cap hcLe (Or.inl rfl) (cpaM5Arm8 S _) cp8 w8 wf_shiftU0_cpaM5Fp shpFitsB_shiftU0_cpaM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.2.1 x hx) hStP hQ; wrapInl_compFitsW (cpaM5Arm8 S _) _ h.2.1 (fun v hv => (h.1 v hv).2.1)
    · exact fun x hx => let h := arm_worst_all hSide hq_cap hcLe (Or.inr (Or.inr rfl)) (cpaM5Arm9 S _) cp9 w9 wf_shiftU1_cpaM5Fp shpFitsB_shiftU1_cpaM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.2.2.1 x hx) hStP hQ; wrapInl_compFitsW (cpaM5Arm9 S _) _ h.2.1 (fun v hv => (h.1 v hv).2.1)
    · exact fun x hx => let h := arm_worst_all hSide hq_cap hcLe (Or.inr (Or.inr rfl)) (cpaM5Arm10 S _) cp10 w10 wf_shiftU1_cpaM5Fp shpFitsB_shiftU1_cpaM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.2.2.2.1 x hx) hStP hQ; wrapInl_compFitsW (cpaM5Arm10 S _) _ h.2.1 (fun v hv => (h.1 v hv).2.1)
    · exact fun _ _ => ⟨trivial, trivial⟩
    · exact fun x hx => let h := arm_worst_all hSide hq_cap hcLe (Or.inr (Or.inl rfl)) (cpaM5Arm12 S) cp12 w12 wf_shiftU0_cpaM5Fp shpFitsB_shiftU0_cpaM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.2.2.2.2.2 x hx) hStP hQ; wrapInl_compFitsW (cpaM5Arm12 S) _ h.2.1 (fun v hv => (h.1 v hv).2.1)
  · refine (compQFit_auCpa_iff hw0 (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) (canonAuthPrimC tightWidths (aeadCpaM5_1KeyKindProgH S b).handlePre) _).mpr ?_
    rw [canonHandlePre_eq_dispatch S b]
    apply compQFit_dispatchAuthQ
    · exact fun u hu => wrapInl_compQFit _ _ (cpaM5Arm1 S _) _ (arm_worst_all hSide hq_cap hcLe (Or.inr (Or.inl rfl)) (cpaM5Arm1 S _) cp1 w1 wf_shiftU0_cpaM5Fp shpFitsB_shiftU0_cpaM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.1 u hu) hStP hQ).2.2.1
    · exact fun u hu => wrapInl_compQFit _ _ (cpaM5Arm2 S _) _ (arm_worst_all hSide hq_cap hcLe (Or.inr (Or.inl rfl)) (cpaM5Arm2 S _) cp2 w2 wf_shiftU0_cpaM5Fp shpFitsB_shiftU0_cpaM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.1 u hu) hStP hQ).2.2.1
    · exact fun x hx => wrapInl_compQFit _ _ (cpaM5Arm3 S _) _ (arm_worst_all hSide hq_cap hcLe (Or.inr (Or.inl rfl)) (cpaM5Arm3 S _) cp3 w3 wf_shiftU0_cpaM5Fp shpFitsB_shiftU0_cpaM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.1 x hx) hStP hQ).2.2.1
    · exact fun x hx => wrapInl_compQFit _ _ (cpaM5Arm4 S _) _ (arm_worst_all hSide hq_cap hcLe (Or.inr (Or.inl rfl)) (cpaM5Arm4 S _) cp4 w4 wf_shiftU0_cpaM5Fp shpFitsB_shiftU0_cpaM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.1 x hx) hStP hQ).2.2.1
    · exact fun x hx => (sendPre_worst_all hSide hq_cap hcLe (cpaM5Arm5Pre S _) cp5p w5p P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.1 x hx) hStP hQ).2.2.1
    · exact fun x hx => (sendPre_worst_all hSide hq_cap hcLe (cpaM5Arm6Pre S _) cp6p w6p P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.1 x hx) hStP hQ).2.2.1
    · exact fun x hx => wrapInl_compQFit _ _ (cpaM5Arm7 S _) _ (arm_worst_all hSide hq_cap hcLe (Or.inl rfl) (cpaM5Arm7 S _) cp7 w7 wf_shiftU0_cpaM5Fp shpFitsB_shiftU0_cpaM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.1 x hx) hStP hQ).2.2.1
    · exact fun x hx => wrapInl_compQFit _ _ (cpaM5Arm8 S _) _ (arm_worst_all hSide hq_cap hcLe (Or.inl rfl) (cpaM5Arm8 S _) cp8 w8 wf_shiftU0_cpaM5Fp shpFitsB_shiftU0_cpaM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.2.1 x hx) hStP hQ).2.2.1
    · exact fun x hx => wrapInl_compQFit _ _ (cpaM5Arm9 S _) _ (arm_worst_all hSide hq_cap hcLe (Or.inr (Or.inr rfl)) (cpaM5Arm9 S _) cp9 w9 wf_shiftU1_cpaM5Fp shpFitsB_shiftU1_cpaM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.2.2.1 x hx) hStP hQ).2.2.1
    · exact fun x hx => wrapInl_compQFit _ _ (cpaM5Arm10 S _) _ (arm_worst_all hSide hq_cap hcLe (Or.inr (Or.inr rfl)) (cpaM5Arm10 S _) cp10 w10 wf_shiftU1_cpaM5Fp shpFitsB_shiftU1_cpaM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.2.2.2.1 x hx) hStP hQ).2.2.1
    · exact fun _ _ => trivial
    · exact fun x hx => wrapInl_compQFit _ _ (cpaM5Arm12 S) _ (arm_worst_all hSide hq_cap hcLe (Or.inr (Or.inl rfl)) (cpaM5Arm12 S) cp12 w12 wf_shiftU0_cpaM5Fp shpFitsB_shiftU0_cpaM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.2.2.2.2.2 x hx) hStP hQ).2.2.1

set_option linter.constructorNameAsVariable false in
set_option linter.style.haveILetI false in
private theorem handlePost_worst_fits_qfit {S : Setup} {b : QueryBudget} {w n q_cap c0 c1 : ℕ}
    (hSide : AuIntSide S b w n) (hq_cap : q_cap ≤ 2 ^ 20) (hc : c0 + c1 < 2 * b.q_total)
    (hw0 : 0 < w) (s : m5CpaShadowStHTy.denote) (t : AuthQuery S)
    (hlen : ((authGame S).encQ t).length ≤ q_cap) (hR : CpaM5Reach2 S b q_cap c0 c1 s) :
    compFitsW w sEnc (auCpaAns w hw0) (canonAuCpaM5R2 S b w hw0).handlePost (.cons s (.cons ((authCodec S).qenc t) .nil)) ∧
    compQFit (auCpaAns w hw0) (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
      (canonAuCpaM5R2 S b w hw0).handlePost (.cons s (.cons ((authCodec S).qenc t) .nil)) := by
  let P := m5CpaQueryParams S b q_cap c0 c1 t
  obtain ⟨hu0, hu1, hN0, hW0, hr0, hr1, hW, hQ⟩ :=
    m5CpaQueryParams_props (b := b) (c0 := c0) (c1 := c1) hSide.2.2.1 t hlen
  have hStP := m5CpaQuery_stP hSide.2.2.1 hlen hR
  obtain ⟨_, _, _, _, cp1, cp2, cp3, cp4, _, _, cp5q, cp6q, cp7, cp8, cp9, cp10, cp11, cp12⟩ := m5CpaCanon_capsOK hSide
  obtain ⟨w1, w2, w3, w4, _, _, w5q, w6q, w7, w8, w9, w10, w11, w12⟩ := m5CpaArms_worst_ok S (AuthKindFuels.ofBudget S b)
  have hQA := qenc_arm_vshpOK hQ
  have hcLe : c0 + c1 ≤ 2 * b.q_total := le_of_lt hc
  refine ⟨?_, ?_⟩
  · refine (compFitsW_auCpa_iff hw0 (canonAuthPrimC tightWidths (aeadCpaM5_1KeyKindProgH S b).handlePost) _).mpr ?_
    rw [canonHandlePost_eq_dispatch S b]; apply compFitsW_dispatchAuthQ
    · trivial
    · exact fun u hu => (arm_worst_all hSide hq_cap hcLe (Or.inr (Or.inl rfl)) (cpaM5Arm1 S _) cp1 w1 wf_shiftU0_cpaM5Fp shpFitsB_shiftU0_cpaM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.1 u hu) hStP hQ).2.1
    · exact fun u hu => (arm_worst_all hSide hq_cap hcLe (Or.inr (Or.inl rfl)) (cpaM5Arm2 S _) cp2 w2 wf_shiftU0_cpaM5Fp shpFitsB_shiftU0_cpaM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.1 u hu) hStP hQ).2.1
    · exact fun x hx => (arm_worst_all hSide hq_cap hcLe (Or.inr (Or.inl rfl)) (cpaM5Arm3 S _) cp3 w3 wf_shiftU0_cpaM5Fp shpFitsB_shiftU0_cpaM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.1 x hx) hStP hQ).2.1
    · exact fun x hx => (arm_worst_all hSide hq_cap hcLe (Or.inr (Or.inl rfl)) (cpaM5Arm4 S _) cp4 w4 wf_shiftU0_cpaM5Fp shpFitsB_shiftU0_cpaM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.1 x hx) hStP hQ).2.1
    · exact fun x hx => (arm_worst_all hSide hq_cap hcLe (Or.inl rfl) (cpaM5Arm5Post S _) cp5q w5q wf_shiftU0_cpaM5Fp shpFitsB_shiftU0_cpaM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.1 x hx) hStP hQ).2.1
    · exact fun x hx => (arm_worst_all hSide hq_cap hcLe (Or.inl rfl) (cpaM5Arm6Post S _) cp6q w6q wf_shiftU0_cpaM5Fp shpFitsB_shiftU0_cpaM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.1 x hx) hStP hQ).2.1
    · exact fun x hx => (arm_worst_all hSide hq_cap hcLe (Or.inl rfl) (cpaM5Arm7 S _) cp7 w7 wf_shiftU0_cpaM5Fp shpFitsB_shiftU0_cpaM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.1 x hx) hStP hQ).2.1
    · exact fun x hx => (arm_worst_all hSide hq_cap hcLe (Or.inl rfl) (cpaM5Arm8 S _) cp8 w8 wf_shiftU0_cpaM5Fp shpFitsB_shiftU0_cpaM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.2.1 x hx) hStP hQ).2.1
    · exact fun x hx => (arm_worst_all hSide hq_cap hcLe (Or.inr (Or.inr rfl)) (cpaM5Arm9 S _) cp9 w9 wf_shiftU1_cpaM5Fp shpFitsB_shiftU1_cpaM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.2.2.1 x hx) hStP hQ).2.1
    · exact fun x hx => (arm_worst_all hSide hq_cap hcLe (Or.inr (Or.inr rfl)) (cpaM5Arm10 S _) cp10 w10 wf_shiftU1_cpaM5Fp shpFitsB_shiftU1_cpaM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.2.2.2.1 x hx) hStP hQ).2.1
    · exact fun x hx => (arm_worst_all hSide hq_cap hcLe (Or.inr (Or.inl rfl)) (cpaM5Arm11 S) cp11 w11 wf_shiftU0_cpaM5Fp shpFitsB_shiftU0_cpaM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.2.2.2.2.1 x hx) hStP hQ).2.1
    · exact fun x hx => (arm_worst_all hSide hq_cap hcLe (Or.inr (Or.inl rfl)) (cpaM5Arm12 S) cp12 w12 wf_shiftU0_cpaM5Fp shpFitsB_shiftU0_cpaM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.2.2.2.2.2 x hx) hStP hQ).2.1
  · refine (compQFit_auCpa_iff hw0 (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) (canonAuthPrimC tightWidths (aeadCpaM5_1KeyKindProgH S b).handlePost) _).mpr ?_
    rw [canonHandlePost_eq_dispatch S b]
    apply compQFit_dispatchAuthQ
    · exact fun u hu => (arm_worst_all hSide hq_cap hcLe (Or.inr (Or.inl rfl)) (cpaM5Arm1 S _) cp1 w1 wf_shiftU0_cpaM5Fp shpFitsB_shiftU0_cpaM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.1 u hu) hStP hQ).2.2.1
    · exact fun u hu => (arm_worst_all hSide hq_cap hcLe (Or.inr (Or.inl rfl)) (cpaM5Arm2 S _) cp2 w2 wf_shiftU0_cpaM5Fp shpFitsB_shiftU0_cpaM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.1 u hu) hStP hQ).2.2.1
    · exact fun x hx => (arm_worst_all hSide hq_cap hcLe (Or.inr (Or.inl rfl)) (cpaM5Arm3 S _) cp3 w3 wf_shiftU0_cpaM5Fp shpFitsB_shiftU0_cpaM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.1 x hx) hStP hQ).2.2.1
    · exact fun x hx => (arm_worst_all hSide hq_cap hcLe (Or.inr (Or.inl rfl)) (cpaM5Arm4 S _) cp4 w4 wf_shiftU0_cpaM5Fp shpFitsB_shiftU0_cpaM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.1 x hx) hStP hQ).2.2.1
    · exact fun x hx => (arm_worst_all hSide hq_cap hcLe (Or.inl rfl) (cpaM5Arm5Post S _) cp5q w5q wf_shiftU0_cpaM5Fp shpFitsB_shiftU0_cpaM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.1 x hx) hStP hQ).2.2.1
    · exact fun x hx => (arm_worst_all hSide hq_cap hcLe (Or.inl rfl) (cpaM5Arm6Post S _) cp6q w6q wf_shiftU0_cpaM5Fp shpFitsB_shiftU0_cpaM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.1 x hx) hStP hQ).2.2.1
    · exact fun x hx => (arm_worst_all hSide hq_cap hcLe (Or.inl rfl) (cpaM5Arm7 S _) cp7 w7 wf_shiftU0_cpaM5Fp shpFitsB_shiftU0_cpaM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.1 x hx) hStP hQ).2.2.1
    · exact fun x hx => (arm_worst_all hSide hq_cap hcLe (Or.inl rfl) (cpaM5Arm8 S _) cp8 w8 wf_shiftU0_cpaM5Fp shpFitsB_shiftU0_cpaM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.2.1 x hx) hStP hQ).2.2.1
    · exact fun x hx => (arm_worst_all hSide hq_cap hcLe (Or.inr (Or.inr rfl)) (cpaM5Arm9 S _) cp9 w9 wf_shiftU1_cpaM5Fp shpFitsB_shiftU1_cpaM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.2.2.1 x hx) hStP hQ).2.2.1
    · exact fun x hx => (arm_worst_all hSide hq_cap hcLe (Or.inr (Or.inr rfl)) (cpaM5Arm10 S _) cp10 w10 wf_shiftU1_cpaM5Fp shpFitsB_shiftU1_cpaM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.2.2.2.1 x hx) hStP hQ).2.2.1
    · exact fun x hx => (arm_worst_all hSide hq_cap hcLe (Or.inr (Or.inl rfl)) (cpaM5Arm11 S) cp11 w11 wf_shiftU0_cpaM5Fp shpFitsB_shiftU0_cpaM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.2.2.2.2.1 x hx) hStP hQ).2.2.1
    · exact fun x hx => (arm_worst_all hSide hq_cap hcLe (Or.inr (Or.inl rfl)) (cpaM5Arm12 S) cp12 w12 wf_shiftU0_cpaM5Fp shpFitsB_shiftU0_cpaM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.2.2.2.2.2 x hx) hStP hQ).2.2.1

set_option linter.constructorNameAsVariable false in
set_option linter.style.haveILetI false in
private theorem handlePre_short_qfit_on {S : Setup} {b : QueryBudget} {w n q_cap c0 c1 : ℕ}
    (hSide : AuIntSide S b w n) (hq_cap : q_cap ≤ 2 ^ 20) (hc : c0 + c1 < 2 * b.q_total)
    (hw0 : 0 < w) (s : m5CpaShadowStHTy.denote) (t : AuthQuery S)
    (hk0 : (authGame S).kind t = 0) (hlen : ((authGame S).encQ t).length ≤ q_cap)
    (hR : CpaM5Reach2 S b q_cap c0 c1 s) :
    compQFit (auCpaShortAns w hw0) AuCpaShortDom0 (canonAuCpaM5R2 S b w hw0).handlePre
      (.cons s (.cons ((authCodec S).qenc t) .nil)) := by
  let P := m5CpaQueryParams S b q_cap c0 c1 t
  obtain ⟨hu0, hu1, hN0, hW0, hr0, hr1, hW, hQ⟩ :=
    m5CpaQueryParams_props (b := b) (c0 := c0) (c1 := c1) hSide.2.2.1 t hlen
  have hStP := m5CpaQuery_stP hSide.2.2.1 hlen hR
  obtain ⟨_, _, _, _, cp1, cp2, cp3, cp4, cp5p, cp6p, _, _, cp7, cp8, _, _, _, cp12⟩ := m5CpaCanon_capsOK hSide
  obtain ⟨sh1, sh2, sh3, sh4, sh5p, sh6p, _, _, sh7, sh8, _, sh12⟩ := m5CpaArms_short_ok S (AuthKindFuels.ofBudget S b)
  have hQA := qenc_arm_vshpOK hQ
  have hcLe : c0 + c1 ≤ 2 * b.q_total := le_of_lt hc
  have hNoRo :
      (∀ x, ((authCodec S).qenc t) ≠ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))))) ∧
      (∀ x, ((authCodec S).qenc t) ≠ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))))) := by
    have hK := authQenc_arm_kind S t
    exact ⟨fun x hx => hK.2.2.2.2.2.2.2.2.1 x hx hk0, fun x hx => hK.2.2.2.2.2.2.2.2.2.1 x hx hk0⟩
  refine (compQFit_auCpaShort_iff hw0 AuCpaShortDom0 (canonAuthPrimC tightWidths (aeadCpaM5_1KeyKindProgH S b).handlePre) _).mpr ?_
  rw [canonHandlePre_eq_dispatch S b]
  apply compQFit_dispatchAuthQ
  · exact fun u hu => wrapInl_compQFit _ _ (cpaM5Arm1 S _) _ (arm_short_qfit hSide hq_cap hcLe hw0 (cpaM5Arm1 S _) cp1 sh1 P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.1 u hu) hStP hQ)
  · exact fun u hu => wrapInl_compQFit _ _ (cpaM5Arm2 S _) _ (arm_short_qfit hSide hq_cap hcLe hw0 (cpaM5Arm2 S _) cp2 sh2 P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.1 u hu) hStP hQ)
  · exact fun x hx => wrapInl_compQFit _ _ (cpaM5Arm3 S _) _ (arm_short_qfit hSide hq_cap hcLe hw0 (cpaM5Arm3 S _) cp3 sh3 P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.1 x hx) hStP hQ)
  · exact fun x hx => wrapInl_compQFit _ _ (cpaM5Arm4 S _) _ (arm_short_qfit hSide hq_cap hcLe hw0 (cpaM5Arm4 S _) cp4 sh4 P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.1 x hx) hStP hQ)
  · exact fun x hx => sendPre_short_qfit hSide hq_cap hcLe hw0 (cpaM5Arm5Pre S _) cp5p sh5p P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.1 x hx) hStP hQ
  · exact fun x hx => sendPre_short_qfit hSide hq_cap hcLe hw0 (cpaM5Arm6Pre S _) cp6p sh6p P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.1 x hx) hStP hQ
  · exact fun x hx => wrapInl_compQFit _ _ (cpaM5Arm7 S _) _ (arm_short_qfit hSide hq_cap hcLe hw0 (cpaM5Arm7 S _) cp7 sh7 P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.1 x hx) hStP hQ)
  · exact fun x hx => wrapInl_compQFit _ _ (cpaM5Arm8 S _) _ (arm_short_qfit hSide hq_cap hcLe hw0 (cpaM5Arm8 S _) cp8 sh8 P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.2.1 x hx) hStP hQ)
  · exact fun x hx => False.elim (hNoRo.1 x hx)
  · exact fun x hx => False.elim (hNoRo.2 x hx)
  · exact fun _ _ => trivial
  · exact fun x hx => wrapInl_compQFit _ _ (cpaM5Arm12 S) _ (arm_short_qfit hSide hq_cap hcLe hw0 (cpaM5Arm12 S) cp12 sh12 P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.2.2.2.2.2 x hx) hStP hQ)

set_option linter.constructorNameAsVariable false in
set_option linter.style.haveILetI false in
private theorem handlePost_short_qfit_on {S : Setup} {b : QueryBudget} {w n q_cap c0 c1 : ℕ}
    (hSide : AuIntSide S b w n) (hq_cap : q_cap ≤ 2 ^ 20) (hc : c0 + c1 < 2 * b.q_total)
    (hw0 : 0 < w) (s : m5CpaShadowStHTy.denote) (t : AuthQuery S)
    (hk0 : (authGame S).kind t = 0) (hlen : ((authGame S).encQ t).length ≤ q_cap)
    (hR : CpaM5Reach2 S b q_cap c0 c1 s) :
    compQFit (auCpaShortAns w hw0) AuCpaShortDom0 (canonAuCpaM5R2 S b w hw0).handlePost
      (.cons s (.cons ((authCodec S).qenc t) .nil)) := by
  let P := m5CpaQueryParams S b q_cap c0 c1 t
  obtain ⟨hu0, hu1, hN0, hW0, hr0, hr1, hW, hQ⟩ :=
    m5CpaQueryParams_props (b := b) (c0 := c0) (c1 := c1) hSide.2.2.1 t hlen
  have hStP := m5CpaQuery_stP hSide.2.2.1 hlen hR
  obtain ⟨_, _, _, _, cp1, cp2, cp3, cp4, _, _, cp5q, cp6q, cp7, cp8, _, _, cp11, cp12⟩ := m5CpaCanon_capsOK hSide
  obtain ⟨sh1, sh2, sh3, sh4, _, _, sh5q, sh6q, sh7, sh8, sh11, sh12⟩ := m5CpaArms_short_ok S (AuthKindFuels.ofBudget S b)
  have hQA := qenc_arm_vshpOK hQ
  have hcLe : c0 + c1 ≤ 2 * b.q_total := le_of_lt hc
  have hNoRo :
      (∀ x, ((authCodec S).qenc t) ≠ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))))) ∧
      (∀ x, ((authCodec S).qenc t) ≠ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))))) := by
    have hK := authQenc_arm_kind S t
    exact ⟨fun x hx => hK.2.2.2.2.2.2.2.2.1 x hx hk0, fun x hx => hK.2.2.2.2.2.2.2.2.2.1 x hx hk0⟩
  refine (compQFit_auCpaShort_iff hw0 AuCpaShortDom0 (canonAuthPrimC tightWidths (aeadCpaM5_1KeyKindProgH S b).handlePost) _).mpr ?_
  rw [canonHandlePost_eq_dispatch S b]
  apply compQFit_dispatchAuthQ
  · exact fun u hu => arm_short_qfit hSide hq_cap hcLe hw0 (cpaM5Arm1 S _) cp1 sh1 P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.1 u hu) hStP hQ
  · exact fun u hu => arm_short_qfit hSide hq_cap hcLe hw0 (cpaM5Arm2 S _) cp2 sh2 P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.1 u hu) hStP hQ
  · exact fun x hx => arm_short_qfit hSide hq_cap hcLe hw0 (cpaM5Arm3 S _) cp3 sh3 P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.1 x hx) hStP hQ
  · exact fun x hx => arm_short_qfit hSide hq_cap hcLe hw0 (cpaM5Arm4 S _) cp4 sh4 P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.1 x hx) hStP hQ
  · exact fun x hx => arm_short_qfit hSide hq_cap hcLe hw0 (cpaM5Arm5Post S _) cp5q sh5q P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.1 x hx) hStP hQ
  · exact fun x hx => arm_short_qfit hSide hq_cap hcLe hw0 (cpaM5Arm6Post S _) cp6q sh6q P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.1 x hx) hStP hQ
  · exact fun x hx => arm_short_qfit hSide hq_cap hcLe hw0 (cpaM5Arm7 S _) cp7 sh7 P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.1 x hx) hStP hQ
  · exact fun x hx => arm_short_qfit hSide hq_cap hcLe hw0 (cpaM5Arm8 S _) cp8 sh8 P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.2.1 x hx) hStP hQ
  · exact fun x hx => False.elim (hNoRo.1 x hx)
  · exact fun x hx => False.elim (hNoRo.2 x hx)
  · exact fun x hx => arm_short_qfit hSide hq_cap hcLe hw0 (cpaM5Arm11 S) cp11 sh11 P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.2.2.2.2.1 x hx) hStP hQ
  · exact fun x hx => arm_short_qfit hSide hq_cap hcLe hw0 (cpaM5Arm12 S) cp12 sh12 P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.2.2.2.2.2 x hx) hStP hQ

end HandleDispatch

/-! ## §5. Assembly of `auCpaM5DynReachG_of_exactX` & `SitesOK`/`compQFitAll` Exports -/

section Assembly
attribute [local irreducible] cpaM5KindInitHC cpaM5KindChDoneHC cpaM5KindResumeHC cpaM5KindFinishHC
  cpaM5KindHandlePreHC cpaM5KindHandlePostHC

set_option linter.style.haveILetI false in
def auCpaM5DynReachG_of_exactX (S : Setup) (b : QueryBudget) {w n q_cap : ℕ}
    (hSide : AuIntSide S b w n) (hn20 : n ≤ 2 ^ 20) (hq_cap : q_cap ≤ 2 ^ 20)
    (hxInit :
      let hw0 : 0 < w := by have := hSide.1.1; omega
      exactX (auCpaAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
        (canonAuCpaM5R2 S b w hw0).init (.cons () .nil) ≤ 1000000000)
    (hxPre :
      let hw0 : 0 < w := by have := hSide.1.1; omega
      ∀ {c0 c1 : ℕ} {s : (canonAuCpaM5R2 S b w hw0).σ.denote} {t : AuthQuery S},
        c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < 2 * b.q_total →
        ((authGame S).kind t = 0 → c0 < authKindCounts b 0) →
        ((authGame S).kind t ≠ 0 → c1 < authKindCounts b 1) →
        ((authGame S).encQ t).length ≤ q_cap →
        CpaM5Reach2 S b q_cap c0 c1 s →
        exactX (auCpaAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
          (canonAuCpaM5R2 S b w hw0).handlePre (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
          if (authGame S).kind t = 0 then
            min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
              (9100 * (authM5CpaSplitNums S b).cOn +
                4000000000 * (authKindCounts b 0 + 1) + 150 * (n + 1))
          else
            min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
              (10000 * (authM5CpaSplitNums S b).cOff + 30 * (n + 1) + 400000000))
    (hxChDone :
      let hw0 : 0 < w := by have := hSide.1.1; omega
      ∀ {c0 c1 : ℕ} {s : (canonAuCpaM5R2 S b w hw0).σ.denote} (bv : Bool),
        c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 ≤ 2 * b.q_total →
        CpaM5Reach2 S b q_cap c0 c1 s →
        exactX (auCpaAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
          (canonAuCpaM5R2 S b w hw0).chDone (.cons s (.cons bv .nil)) ≤ 1000000000)
    (hxResume :
      let hw0 : 0 < w := by have := hSide.1.1; omega
      ∀ {c0 c1 : ℕ} {s : (canonAuCpaM5R2 S b w hw0).σ.denote}
        {pay : (canonAuCpaM5R2 S b w hw0).π.denote} (y : Option Bytes),
        c0 < authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < 2 * b.q_total →
        ((cpaWire (authGame S)).cIn₂.encode y).length ≤ authNIO n →
        CpaM5Reach2 S b q_cap c0 c1 s → CpaM5PayOK S b q_cap c0 c1 pay →
        exactX (auCpaAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
          (canonAuCpaM5R2 S b w hw0).resume (.cons s (.cons pay (.cons y .nil))) ≤ authM5CpaXR n)
    (hxPost :
      let hw0 : 0 < w := by have := hSide.1.1; omega
      ∀ {c0 c1 : ℕ} {s : (canonAuCpaM5R2 S b w hw0).σ.denote} {t : AuthQuery S},
        c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < 2 * b.q_total →
        ((authGame S).kind t = 0 → c0 < authKindCounts b 0) →
        ((authGame S).kind t ≠ 0 → c1 < authKindCounts b 1) →
        ((authGame S).encQ t).length ≤ q_cap →
        CpaM5Reach2 S b q_cap c0 c1 s →
        exactX (auCpaAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
          (canonAuCpaM5R2 S b w hw0).handlePost (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
          if (authGame S).kind t = 0 then
            min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
              (9100 * (authM5CpaSplitNums S b).cOn +
                4000000000 * (authKindCounts b 0 + 1) + 150 * (n + 1))
          else
            min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
              (10000 * (authM5CpaSplitNums S b).cOff + 30 * (n + 1) + 400000000))
    (hxFin :
      let hw0 : 0 < w := by have := hSide.1.1; omega
      ∀ {c0 c1 : ℕ} {s : (canonAuCpaM5R2 S b w hw0).σ.denote} (bv : Bool) (y : Option Bytes),
        c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 ≤ 2 * b.q_total →
        ((cpaWire (authGame S)).cIn₂.encode y).length ≤ authNIO n →
        CpaM5Reach2 S b q_cap c0 c1 s →
        exactX (auCpaAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
          (canonAuCpaM5R2 S b w hw0).finish (.cons s (.cons bv (.cons y .nil))) ≤ authM5CpaXF b n) :
    AuCpaM5DynReachG S b (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) AuCpaShortDom0 q_cap hSide where
  Reach2 := CpaM5Reach2 S b q_cap
  PayOK := CpaM5PayOK S b q_cap
  reachInit := fun v hv =>
    (m5CpaInit_all hSide hq_cap).1 v
      (mem_gsupp_auCpa (by have := hSide.1.1; omega)
        (canonAuthPrimC tightWidths (cpaM5KindInitHC S b)) (.cons () .nil) hv)
  reachPre := fun _ _ hc _ _ hlen hR v hv =>
    handlePre_worst_supp hSide hq_cap hc (by have := hSide.1.1; omega) _ _ hlen hR v hv
  chDoneOut := fun bv _ _ _ _ ch hch =>
    m5CpaChDone_eq_empty (by have := hSide.1.1; omega) _ bv ch hch
  reachResume := fun y _ _ hc hy hR hP v hv =>
    (m5CpaResume_all hSide hn20 hq_cap (le_of_lt hc) _ _ y hy hR hP).1 v
      (mem_gsupp_auCpa (by have := hSide.1.1; omega)
        (canonAuthPrimC tightWidths (cpaM5KindResumeHC S)) _ hv)
  reachPost := fun _ _ hc _ _ hlen hR v hv =>
    handlePost_worst_supp hSide hq_cap hc (by have := hSide.1.1; omega) _ _ hlen hR v hv
  fitsInit :=
    (compFitsW_auCpa_iff (by have := hSide.1.1; omega)
      (canonAuthPrimC tightWidths (cpaM5KindInitHC S b)) (.cons () .nil)).mpr
      (m5CpaInit_all hSide hq_cap).2.1
  fitsPre := fun _ _ hc _ _ hlen hR =>
    (handlePre_worst_fits_qfit hSide hq_cap hc (by have := hSide.1.1; omega) _ _ hlen hR).1
  fitsChDone := fun bv _ _ hc hR =>
    (compFitsW_auCpa_iff (by have := hSide.1.1; omega)
      (canonAuthPrimC tightWidths cpaM5KindChDoneHC) _).mpr
      (m5CpaChDone_all hSide hq_cap hc _ bv hR).1
  fitsResume := fun y _ _ hc hy hR hP =>
    (compFitsW_auCpa_iff (by have := hSide.1.1; omega)
      (canonAuthPrimC tightWidths (cpaM5KindResumeHC S)) _).mpr
      (m5CpaResume_all hSide hn20 hq_cap (le_of_lt hc) _ _ y hy hR hP).2.1
  fitsPost := fun _ _ hc _ _ hlen hR =>
    (handlePost_worst_fits_qfit hSide hq_cap hc (by have := hSide.1.1; omega) _ _ hlen hR).1
  fitsFin := fun bv y _ _ hc hy hR =>
    (compFitsW_auCpa_iff (by have := hSide.1.1; omega)
      (canonAuthPrimC tightWidths (cpaM5KindFinishHC S (AuthKindFuels.ofBudget S b))) _).mpr
      (m5CpaFin_all hSide hn20 hq_cap hc _ bv y hy hR).1
  xInit := hxInit
  xPre := hxPre
  xChDone := hxChDone
  xResume := hxResume
  xPost := hxPost
  xFin := hxFin
  qBareInit :=
    (compQFit_auCpa_iff (by have := hSide.1.1; omega) (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
      (canonAuthPrimC tightWidths (cpaM5KindInitHC S b)) (.cons () .nil)).mpr
      (m5CpaInit_all hSide hq_cap).2.2.1
  qBarePre := fun _ _ hc _ _ hlen hR =>
    (handlePre_worst_fits_qfit hSide hq_cap hc (by have := hSide.1.1; omega) _ _ hlen hR).2
  qBareChDone := fun bv _ _ hc hR =>
    (compQFit_auCpa_iff (by have := hSide.1.1; omega) (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
      (canonAuthPrimC tightWidths cpaM5KindChDoneHC) _).mpr
      (m5CpaChDone_all hSide hq_cap hc _ bv hR).2.1
  qBareResume := fun y _ _ hc hy hR hP =>
    (compQFit_auCpa_iff (by have := hSide.1.1; omega) (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
      (canonAuthPrimC tightWidths (cpaM5KindResumeHC S)) _).mpr
      (m5CpaResume_all hSide hn20 hq_cap (le_of_lt hc) _ _ y hy hR hP).2.2.1
  qBarePost := fun _ _ hc _ _ hlen hR =>
    (handlePost_worst_fits_qfit hSide hq_cap hc (by have := hSide.1.1; omega) _ _ hlen hR).2
  qBareFin := fun bv y _ _ hc hy hR =>
    (compQFit_auCpa_iff (by have := hSide.1.1; omega) (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
      (canonAuthPrimC tightWidths (cpaM5KindFinishHC S (AuthKindFuels.ofBudget S b))) _).mpr
      (m5CpaFin_all hSide hn20 hq_cap hc _ bv y hy hR).2.1
  qShortPreOn_shortDom := fun _ _ hc hk0 hlen hR =>
    handlePre_short_qfit_on hSide hq_cap hc (by have := hSide.1.1; omega) _ _ hk0 hlen hR
  qShortPostOn_shortDom := fun _ _ hc hk0 hlen hR =>
    handlePost_short_qfit_on hSide hq_cap hc (by have := hSide.1.1; omega) _ _ hk0 hlen hR

def auCpaM5DynReach_of_exactX (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n)
    (hxInit :
      let hw0 : 0 < w := by have := hs.1.1; omega
      exactX (auCpaAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
        (canonAuCpaM5R2 S b w hw0).init (.cons () .nil) ≤ 1000000000)
    (hxPre :
      let hw0 : 0 < w := by have := hs.1.1; omega
      ∀ {c0 c1 : ℕ} {s : (canonAuCpaM5R2 S b w hw0).σ.denote} {t : AuthQuery S},
        c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < 2 * b.q_total →
        ((authGame S).kind t = 0 → c0 < authKindCounts b 0) →
        ((authGame S).kind t ≠ 0 → c1 < authKindCounts b 1) →
        ((authGame S).encQ t).length ≤ n →
        CpaM5Reach2 S b n c0 c1 s →
        exactX (auCpaAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
          (canonAuCpaM5R2 S b w hw0).handlePre (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
          if (authGame S).kind t = 0 then
            min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
              (9100 * (authM5CpaSplitNums S b).cOn +
                4000000000 * (authKindCounts b 0 + 1) + 150 * (n + 1))
          else
            min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
              (10000 * (authM5CpaSplitNums S b).cOff + 30 * (n + 1) + 400000000))
    (hxChDone :
      let hw0 : 0 < w := by have := hs.1.1; omega
      ∀ {c0 c1 : ℕ} {s : (canonAuCpaM5R2 S b w hw0).σ.denote} (bv : Bool),
        c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 ≤ 2 * b.q_total →
        CpaM5Reach2 S b n c0 c1 s →
        exactX (auCpaAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
          (canonAuCpaM5R2 S b w hw0).chDone (.cons s (.cons bv .nil)) ≤ 1000000000)
    (hxResume :
      let hw0 : 0 < w := by have := hs.1.1; omega
      ∀ {c0 c1 : ℕ} {s : (canonAuCpaM5R2 S b w hw0).σ.denote}
        {pay : (canonAuCpaM5R2 S b w hw0).π.denote} (y : Option Bytes),
        c0 < authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < 2 * b.q_total →
        ((cpaWire (authGame S)).cIn₂.encode y).length ≤ authNIO n →
        CpaM5Reach2 S b n c0 c1 s → CpaM5PayOK S b n c0 c1 pay →
        exactX (auCpaAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
          (canonAuCpaM5R2 S b w hw0).resume (.cons s (.cons pay (.cons y .nil))) ≤ authM5CpaXR n)
    (hxPost :
      let hw0 : 0 < w := by have := hs.1.1; omega
      ∀ {c0 c1 : ℕ} {s : (canonAuCpaM5R2 S b w hw0).σ.denote} {t : AuthQuery S},
        c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < 2 * b.q_total →
        ((authGame S).kind t = 0 → c0 < authKindCounts b 0) →
        ((authGame S).kind t ≠ 0 → c1 < authKindCounts b 1) →
        ((authGame S).encQ t).length ≤ n →
        CpaM5Reach2 S b n c0 c1 s →
        exactX (auCpaAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
          (canonAuCpaM5R2 S b w hw0).handlePost (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
          if (authGame S).kind t = 0 then
            min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
              (9100 * (authM5CpaSplitNums S b).cOn +
                4000000000 * (authKindCounts b 0 + 1) + 150 * (n + 1))
          else
            min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
              (10000 * (authM5CpaSplitNums S b).cOff + 30 * (n + 1) + 400000000))
    (hxFin :
      let hw0 : 0 < w := by have := hs.1.1; omega
      ∀ {c0 c1 : ℕ} {s : (canonAuCpaM5R2 S b w hw0).σ.denote} (bv : Bool) (y : Option Bytes),
        c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 ≤ 2 * b.q_total →
        ((cpaWire (authGame S)).cIn₂.encode y).length ≤ authNIO n →
        CpaM5Reach2 S b n c0 c1 s →
        exactX (auCpaAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
          (canonAuCpaM5R2 S b w hw0).finish (.cons s (.cons bv (.cons y .nil))) ≤ authM5CpaXF b n) :
    AuCpaM5DynReach S b hs :=
  auCpaM5DynReachG_of_exactX S b (AuIntSide.of_unboundedAuthSide hs) hs.2.2.1 hs.2.2.1
    hxInit hxPre hxChDone hxResume hxPost hxFin

theorem auCpaM5DynReach_of_exactX_reach2 (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n)
    (hxInit :
      let hw0 : 0 < w := by have := hs.1.1; omega
      exactX (auCpaAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
        (canonAuCpaM5R2 S b w hw0).init (.cons () .nil) ≤ 1000000000)
    (hxPre :
      let hw0 : 0 < w := by have := hs.1.1; omega
      ∀ {c0 c1 : ℕ} {s : (canonAuCpaM5R2 S b w hw0).σ.denote} {t : AuthQuery S},
        c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < 2 * b.q_total →
        ((authGame S).kind t = 0 → c0 < authKindCounts b 0) →
        ((authGame S).kind t ≠ 0 → c1 < authKindCounts b 1) →
        ((authGame S).encQ t).length ≤ n →
        CpaM5Reach2 S b n c0 c1 s →
        exactX (auCpaAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
          (canonAuCpaM5R2 S b w hw0).handlePre (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
          if (authGame S).kind t = 0 then
            min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
              (9100 * (authM5CpaSplitNums S b).cOn +
                4000000000 * (authKindCounts b 0 + 1) + 150 * (n + 1))
          else
            min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
              (10000 * (authM5CpaSplitNums S b).cOff + 30 * (n + 1) + 400000000))
    (hxChDone :
      let hw0 : 0 < w := by have := hs.1.1; omega
      ∀ {c0 c1 : ℕ} {s : (canonAuCpaM5R2 S b w hw0).σ.denote} (bv : Bool),
        c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 ≤ 2 * b.q_total →
        CpaM5Reach2 S b n c0 c1 s →
        exactX (auCpaAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
          (canonAuCpaM5R2 S b w hw0).chDone (.cons s (.cons bv .nil)) ≤ 1000000000)
    (hxResume :
      let hw0 : 0 < w := by have := hs.1.1; omega
      ∀ {c0 c1 : ℕ} {s : (canonAuCpaM5R2 S b w hw0).σ.denote}
        {pay : (canonAuCpaM5R2 S b w hw0).π.denote} (y : Option Bytes),
        c0 < authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < 2 * b.q_total →
        ((cpaWire (authGame S)).cIn₂.encode y).length ≤ authNIO n →
        CpaM5Reach2 S b n c0 c1 s → CpaM5PayOK S b n c0 c1 pay →
        exactX (auCpaAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
          (canonAuCpaM5R2 S b w hw0).resume (.cons s (.cons pay (.cons y .nil))) ≤ authM5CpaXR n)
    (hxPost :
      let hw0 : 0 < w := by have := hs.1.1; omega
      ∀ {c0 c1 : ℕ} {s : (canonAuCpaM5R2 S b w hw0).σ.denote} {t : AuthQuery S},
        c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < 2 * b.q_total →
        ((authGame S).kind t = 0 → c0 < authKindCounts b 0) →
        ((authGame S).kind t ≠ 0 → c1 < authKindCounts b 1) →
        ((authGame S).encQ t).length ≤ n →
        CpaM5Reach2 S b n c0 c1 s →
        exactX (auCpaAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
          (canonAuCpaM5R2 S b w hw0).handlePost (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
          if (authGame S).kind t = 0 then
            min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
              (9100 * (authM5CpaSplitNums S b).cOn +
                4000000000 * (authKindCounts b 0 + 1) + 150 * (n + 1))
          else
            min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
              (10000 * (authM5CpaSplitNums S b).cOff + 30 * (n + 1) + 400000000))
    (hxFin :
      let hw0 : 0 < w := by have := hs.1.1; omega
      ∀ {c0 c1 : ℕ} {s : (canonAuCpaM5R2 S b w hw0).σ.denote} (bv : Bool) (y : Option Bytes),
        c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 ≤ 2 * b.q_total →
        ((cpaWire (authGame S)).cIn₂.encode y).length ≤ authNIO n →
        CpaM5Reach2 S b n c0 c1 s →
        exactX (auCpaAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
          (canonAuCpaM5R2 S b w hw0).finish (.cons s (.cons bv (.cons y .nil))) ≤ authM5CpaXF b n) :
    (auCpaM5DynReach_of_exactX S b hs hxInit hxPre hxChDone hxResume hxPost hxFin).Reach2 =
      CpaM5Reach2 S b n := by
  unfold auCpaM5DynReach_of_exactX auCpaM5DynReachG_of_exactX; rfl

end Assembly

/-! ## §6. `SitesOK` & `compQFitAll` Exports for `AuthM5WCpaExactX` -/

theorem m5CpaInit_sites_qfit {S : Setup} {b : QueryBudget} {w n q_cap : ℕ}
    (hSide : AuIntSide S b w n) (hq_cap : q_cap ≤ 2 ^ 20) :
    let cInit := canonAuthPrimC tightWidths (cpaM5KindInitHC S b)
    let P := cpaM5BaseParams S b q_cap 0 0
    SitesOK primWorstAns (fun e' ρ' =>
      exprExtra (pqAuthEMF w) e' ρ' ≤ opCharge (cwTightB true P.W0 (B_byte0.eval P)) e')
      cInit (.cons () .nil) ∧
    compQFitAll primWorstAns (fun g x =>
      QueryArgOK (B_dom0.eval P + 30000) (B_mk0.eval P) (B_dom0.eval P)
        (B_byte0.eval P) (B_byte0.eval P) (.inl g) x) cInit (.cons () .nil) :=
  let h := m5CpaInit_all hSide hq_cap
  ⟨h.2.2.2.1, h.2.2.2.2⟩

theorem m5CpaChDone_sites_qfit {S : Setup} {b : QueryBudget} {w n q_cap c0 c1 : ℕ}
    (hSide : AuIntSide S b w n) (hq_cap : q_cap ≤ 2 ^ 20) (hc : c0 + c1 ≤ 2 * b.q_total)
    (s : m5CpaShadowStHTy.denote) (bv : Bool) (hR : CpaM5Reach2 S b q_cap c0 c1 s) :
    let cCD := canonAuthPrimC tightWidths cpaM5KindChDoneHC
    let P := cpaM5BaseParams S b q_cap c0 c1
    SitesOK primWorstAns (fun e' ρ' =>
      exprExtra (pqAuthEMF w) e' ρ' ≤ opCharge (cwTightB true P.W0 (B_byte0.eval P)) e')
      cCD (.cons s (.cons bv .nil)) ∧
    compQFitAll primWorstAns (fun g x =>
      QueryArgOK (B_dom0.eval P + 30000) (B_mk0.eval P) (B_dom0.eval P)
        (B_ad_worst.eval P) (B_byte0.eval P) (.inl g) x) cCD (.cons s (.cons bv .nil)) :=
  let h := m5CpaChDone_all hSide hq_cap hc s bv hR
  ⟨h.2.2.1, h.2.2.2⟩

theorem m5CpaResume_sites_qfit {S : Setup} {b : QueryBudget} {w n q_cap c0 c1 : ℕ}
    (hSide : AuIntSide S b w n) (hn20 : n ≤ 2 ^ 20) (hq_cap : q_cap ≤ 2 ^ 20)
    (hc : c0 + c1 ≤ 2 * b.q_total)
    (s : m5CpaShadowStHTy.denote) (pay : m5CpaPayloadAtomTy.denote) (y : Option Bytes)
    (hy : ((cpaWire (authGame S)).cIn₂.encode y).length ≤ authNIO n)
    (hR : CpaM5Reach2 S b q_cap c0 c1 s) (hP : CpaM5PayOK S b q_cap c0 c1 pay) :
    let cRes := canonAuthPrimC tightWidths (cpaM5KindResumeHC S)
    let P := cpaM5BaseParams S b q_cap c0 c1
    SitesOK primWorstAns (fun e' ρ' =>
      exprExtra (pqAuthEMF w) e' ρ' ≤ opCharge (cwTightB true P.W0 (B_byte0.eval P)) e')
      cRes (.cons s (.cons pay (.cons y .nil))) ∧
    compQFitAll primWorstAns (fun g x =>
      QueryArgOK (B_dom0.eval P + 30000) (B_mk0.eval P) (B_dom0.eval P)
        (B_ad_worst.eval P) (B_byte0.eval P) (.inl g) x) cRes (.cons s (.cons pay (.cons y .nil))) :=
  let h := m5CpaResume_all hSide hn20 hq_cap hc s pay y hy hR hP
  ⟨h.2.2.2.1, h.2.2.2.2⟩

theorem m5CpaFin_sites_qfit {S : Setup} {b : QueryBudget} {w n q_cap c0 c1 : ℕ}
    (hSide : AuIntSide S b w n) (hn20 : n ≤ 2 ^ 20) (hq_cap : q_cap ≤ 2 ^ 20)
    (hc : c0 + c1 ≤ 2 * b.q_total)
    (s : m5CpaShadowStHTy.denote) (bv : Bool) (y : Option Bytes)
    (hy : ((cpaWire (authGame S)).cIn₂.encode y).length ≤ authNIO n)
    (hR : CpaM5Reach2 S b q_cap c0 c1 s) :
    let F := AuthKindFuels.ofBudget S b
    let cFin := canonAuthPrimC tightWidths (cpaM5KindFinishHC S F)
    let P := cpaM5BaseParams S b q_cap c0 c1
    SitesOK primWorstAns (fun e' ρ' =>
      exprExtra (pqAuthEMF w) e' ρ' ≤ opCharge (cwTightB true P.W0 (B_pend_expr.eval P)) e')
      cFin (.cons s (.cons bv (.cons y .nil))) ∧
    compQFitAll primWorstAns (fun g x =>
      QueryArgOK (B_dom0.eval P + 30000) (B_mk0.eval P) (B_dom0.eval P)
        (B_pend_expr.eval P) (B_pend_arg.eval P) (.inl g) x) cFin (.cons s (.cons bv (.cons y .nil))) :=
  let h := m5CpaFin_all hSide hn20 hq_cap hc s bv y hy hR
  ⟨h.2.2.1, h.2.2.2⟩

set_option linter.style.haveILetI false in
theorem m5CpaHandlePre_arms_sites_qfit {S : Setup} {b : QueryBudget} {w n q_cap c0 c1 : ℕ}
    (hSide : AuIntSide S b w n) (hq_cap : q_cap ≤ 2 ^ 20) (hc : c0 + c1 ≤ 2 * b.q_total)
    (s : m5CpaShadowStHTy.denote) (t : AuthQuery S)
    (hlen : ((authGame S).encQ t).length ≤ q_cap) (hR : CpaM5Reach2 S b q_cap c0 c1 s) :
    let F := AuthKindFuels.ofBudget S b
    let qv := (authCodec S).qenc t
    let R_e : ∀ {Γ : List (Ty pqAtomicSig)} {ty : Ty pqAtomicSig},
        Expr pqAtomicOps Γ ty → Env Γ → Prop :=
      fun e' ρ' => exprExtra (pqAuthEMF w) e' ρ' ≤
        opCharge (cwTightB true (q_cap / 9) (2 * (q_cap / 9) + 1950000)) e'
    let Q_q := fun (g : AuthPTag) (xa : (pqAuthPrimIface.dom g).denote) =>
      QueryArgOK (q_cap / 9 + 30000) 14563 (q_cap / 9) (q_cap / 9 + 965000)
        (2 * (q_cap / 9) + 1950000) (.inl g) xa
    (∀ u, qv = .inl u →
      SitesOK primWorstAns R_e (canonAuthPrimC tightWidths (cpaM5WrapInlH (cpaM5Arm1 S F))) (.cons u (.cons s (.cons qv .nil))) ∧
      compQFitAll primWorstAns Q_q (canonAuthPrimC tightWidths (cpaM5WrapInlH (cpaM5Arm1 S F))) (.cons u (.cons s (.cons qv .nil)))) ∧
    (∀ u, qv = .inr (.inl u) →
      SitesOK primWorstAns R_e (canonAuthPrimC tightWidths (cpaM5WrapInlH (cpaM5Arm2 S F))) (.cons u (.cons s (.cons qv .nil))) ∧
      compQFitAll primWorstAns Q_q (canonAuthPrimC tightWidths (cpaM5WrapInlH (cpaM5Arm2 S F))) (.cons u (.cons s (.cons qv .nil)))) ∧
    (∀ x, qv = .inr (.inr (.inl x)) →
      SitesOK primWorstAns R_e (canonAuthPrimC tightWidths (cpaM5WrapInlH (cpaM5Arm3 S F))) (.cons x (.cons s (.cons qv .nil))) ∧
      compQFitAll primWorstAns Q_q (canonAuthPrimC tightWidths (cpaM5WrapInlH (cpaM5Arm3 S F))) (.cons x (.cons s (.cons qv .nil)))) ∧
    (∀ x, qv = .inr (.inr (.inr (.inl x))) →
      SitesOK primWorstAns R_e (canonAuthPrimC tightWidths (cpaM5WrapInlH (cpaM5Arm4 S F))) (.cons x (.cons s (.cons qv .nil))) ∧
      compQFitAll primWorstAns Q_q (canonAuthPrimC tightWidths (cpaM5WrapInlH (cpaM5Arm4 S F))) (.cons x (.cons s (.cons qv .nil)))) ∧
    (∀ x, qv = .inr (.inr (.inr (.inr (.inl x)))) →
      SitesOK primWorstAns R_e (canonAuthPrimC tightWidths (cpaM5Arm5Pre S F)) (.cons x (.cons s (.cons qv .nil))) ∧
      compQFitAll primWorstAns Q_q (canonAuthPrimC tightWidths (cpaM5Arm5Pre S F)) (.cons x (.cons s (.cons qv .nil)))) ∧
    (∀ x, qv = .inr (.inr (.inr (.inr (.inr (.inl x))))) →
      SitesOK primWorstAns R_e (canonAuthPrimC tightWidths (cpaM5Arm6Pre S F)) (.cons x (.cons s (.cons qv .nil))) ∧
      compQFitAll primWorstAns Q_q (canonAuthPrimC tightWidths (cpaM5Arm6Pre S F)) (.cons x (.cons s (.cons qv .nil)))) ∧
    (∀ x, qv = .inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))) →
      SitesOK primWorstAns R_e (canonAuthPrimC tightWidths (cpaM5WrapInlH (cpaM5Arm7 S F))) (.cons x (.cons s (.cons qv .nil))) ∧
      compQFitAll primWorstAns Q_q (canonAuthPrimC tightWidths (cpaM5WrapInlH (cpaM5Arm7 S F))) (.cons x (.cons s (.cons qv .nil)))) ∧
    (∀ x, qv = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))) →
      SitesOK primWorstAns R_e (canonAuthPrimC tightWidths (cpaM5WrapInlH (cpaM5Arm8 S F))) (.cons x (.cons s (.cons qv .nil))) ∧
      compQFitAll primWorstAns Q_q (canonAuthPrimC tightWidths (cpaM5WrapInlH (cpaM5Arm8 S F))) (.cons x (.cons s (.cons qv .nil)))) ∧
    (∀ x, qv = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))) →
      SitesOK primWorstAns R_e (canonAuthPrimC tightWidths (cpaM5WrapInlH (cpaM5Arm9 S F))) (.cons x (.cons s (.cons qv .nil))) ∧
      compQFitAll primWorstAns Q_q (canonAuthPrimC tightWidths (cpaM5WrapInlH (cpaM5Arm9 S F))) (.cons x (.cons s (.cons qv .nil)))) ∧
    (∀ x, qv = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))))) →
      SitesOK primWorstAns R_e (canonAuthPrimC tightWidths (cpaM5WrapInlH (cpaM5Arm10 S F))) (.cons x (.cons s (.cons qv .nil))) ∧
      compQFitAll primWorstAns Q_q (canonAuthPrimC tightWidths (cpaM5WrapInlH (cpaM5Arm10 S F))) (.cons x (.cons s (.cons qv .nil)))) ∧
    (∀ x, qv = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))))) →
      SitesOK primWorstAns R_e (canonAuthPrimC tightWidths (.ret (.inl (.pair aNoneAtomicE .v1)) :
        Comp pqAtomicOps pqAuthPrimIface [.unit, m5CpaShadowStHTy, (authCodec S).Q] m5CpaPreAtomHTy))
        (.cons x (.cons s (.cons qv .nil))) ∧
      compQFitAll primWorstAns Q_q (canonAuthPrimC tightWidths (.ret (.inl (.pair aNoneAtomicE .v1)) :
        Comp pqAtomicOps pqAuthPrimIface [.unit, m5CpaShadowStHTy, (authCodec S).Q] m5CpaPreAtomHTy))
        (.cons x (.cons s (.cons qv .nil)))) ∧
    (∀ x, qv = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr x)))))))))) →
      SitesOK primWorstAns R_e (canonAuthPrimC tightWidths (cpaM5WrapInlH (cpaM5Arm12 S))) (.cons x (.cons s (.cons qv .nil))) ∧
      compQFitAll primWorstAns Q_q (canonAuthPrimC tightWidths (cpaM5WrapInlH (cpaM5Arm12 S))) (.cons x (.cons s (.cons qv .nil)))) := by
  intro F qv R_e Q_q
  let P := m5CpaQueryParams S b q_cap c0 c1 t
  obtain ⟨hu0, hu1, hN0, hW0, hr0, hr1, hW, hQ⟩ :=
    m5CpaQueryParams_props (b := b) (c0 := c0) (c1 := c1) hSide.2.2.1 t hlen
  have hStP := m5CpaQuery_stP hSide.2.2.1 hlen hR
  obtain ⟨_, _, _, _, cp1, cp2, cp3, cp4, cp5p, cp6p, _, _, cp7, cp8, cp9, cp10, _, cp12⟩ := m5CpaCanon_capsOK hSide
  obtain ⟨w1, w2, w3, w4, w5p, w6p, _, _, w7, w8, w9, w10, _, w12⟩ := m5CpaArms_worst_ok S F
  have hQA := qenc_arm_vshpOK hQ
  have hPW0 : P.W0 = q_cap / 9 := hW0
  have hPeval :
      P.W0 = q_cap / 9 ∧ B_byte0.eval P = 2 * (q_cap / 9) + 1950000 ∧
      B_dom0.eval P + 30000 = q_cap / 9 + 30000 ∧ B_mk0.eval P = 14563 ∧
      B_dom0.eval P = q_cap / 9 ∧ B_ad_worst.eval P = q_cap / 9 + 965000 := by
    dsimp only [B_byte0, B_dom0, B_mk0, B_ad_worst, Lin10.wireW, Lin10.const, Lin10.eval]
    refine ⟨hPW0, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  have hConv : ∀ {argT outT : Ty pqAtomicSig}
      (cArm : Comp pqAtomicOps pqAuthPrimIface [argT, m5CpaShadowStHTy, (authCodec S).Q] outT)
      (x : argT.denote),
      (SitesOK primWorstAns (fun e' ρ' =>
        exprExtra (pqAuthEMF w) e' ρ' ≤ opCharge (cwTightB true P.W0 (B_byte0.eval P)) e')
        cArm (.cons x (.cons s (.cons qv .nil))) ∧
       compQFitAll primWorstAns (fun g xa =>
         QueryArgOK (B_dom0.eval P + 30000) (B_mk0.eval P) (B_dom0.eval P)
           (B_ad_worst.eval P) (B_byte0.eval P) (.inl g) xa)
         cArm (.cons x (.cons s (.cons qv .nil)))) →
      SitesOK primWorstAns R_e cArm (.cons x (.cons s (.cons qv .nil))) ∧
        compQFitAll primWorstAns Q_q cArm (.cons x (.cons s (.cons qv .nil))) := by
    intro argT outT cArm x h
    dsimp only [R_e, Q_q]
    rwa [hPeval.1, hPeval.2.1, hPeval.2.2.1, hPeval.2.2.2.1, hPeval.2.2.2.2.1, hPeval.2.2.2.2.2] at h
  exact ⟨
    fun u hu => let h := arm_worst_all hSide hq_cap hc (Or.inr (Or.inl rfl)) _ cp1 w1 wf_shiftU0_cpaM5Fp shpFitsB_shiftU0_cpaM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.1 u hu) hStP hQ; hConv _ u (wrapInl_sites_qfit _ _ h.2.2.2.1 h.2.2.2.2),
    fun u hu => let h := arm_worst_all hSide hq_cap hc (Or.inr (Or.inl rfl)) _ cp2 w2 wf_shiftU0_cpaM5Fp shpFitsB_shiftU0_cpaM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.1 u hu) hStP hQ; hConv _ u (wrapInl_sites_qfit _ _ h.2.2.2.1 h.2.2.2.2),
    fun x hx => let h := arm_worst_all hSide hq_cap hc (Or.inr (Or.inl rfl)) _ cp3 w3 wf_shiftU0_cpaM5Fp shpFitsB_shiftU0_cpaM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.1 x hx) hStP hQ; hConv _ x (wrapInl_sites_qfit _ _ h.2.2.2.1 h.2.2.2.2),
    fun x hx => let h := arm_worst_all hSide hq_cap hc (Or.inr (Or.inl rfl)) _ cp4 w4 wf_shiftU0_cpaM5Fp shpFitsB_shiftU0_cpaM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.1 x hx) hStP hQ; hConv _ x (wrapInl_sites_qfit _ _ h.2.2.2.1 h.2.2.2.2),
    fun x hx => let h := sendPre_worst_all hSide hq_cap hc _ cp5p w5p P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.1 x hx) hStP hQ; hConv _ x ⟨h.2.2.2.1, h.2.2.2.2⟩,
    fun x hx => let h := sendPre_worst_all hSide hq_cap hc _ cp6p w6p P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.1 x hx) hStP hQ; hConv _ x ⟨h.2.2.2.1, h.2.2.2.2⟩,
    fun x hx => let h := arm_worst_all hSide hq_cap hc (Or.inl rfl) _ cp7 w7 wf_shiftU0_cpaM5Fp shpFitsB_shiftU0_cpaM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.1 x hx) hStP hQ; hConv _ x (wrapInl_sites_qfit _ _ h.2.2.2.1 h.2.2.2.2),
    fun x hx => let h := arm_worst_all hSide hq_cap hc (Or.inl rfl) _ cp8 w8 wf_shiftU0_cpaM5Fp shpFitsB_shiftU0_cpaM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.2.1 x hx) hStP hQ; hConv _ x (wrapInl_sites_qfit _ _ h.2.2.2.1 h.2.2.2.2),
    fun x hx => let h := arm_worst_all hSide hq_cap hc (Or.inr (Or.inr rfl)) _ cp9 w9 wf_shiftU1_cpaM5Fp shpFitsB_shiftU1_cpaM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.2.2.1 x hx) hStP hQ; hConv _ x (wrapInl_sites_qfit _ _ h.2.2.2.1 h.2.2.2.2),
    fun x hx => let h := arm_worst_all hSide hq_cap hc (Or.inr (Or.inr rfl)) _ cp10 w10 wf_shiftU1_cpaM5Fp shpFitsB_shiftU1_cpaM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.2.2.2.1 x hx) hStP hQ; hConv _ x (wrapInl_sites_qfit _ _ h.2.2.2.1 h.2.2.2.2),
    fun _ _ => ⟨Nat.zero_le _, trivial⟩,
    fun x hx => let h := arm_worst_all hSide hq_cap hc (Or.inr (Or.inl rfl)) _ cp12 w12 wf_shiftU0_cpaM5Fp shpFitsB_shiftU0_cpaM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.2.2.2.2.2 x hx) hStP hQ; hConv _ x (wrapInl_sites_qfit _ _ h.2.2.2.1 h.2.2.2.2)⟩

set_option linter.style.haveILetI false in
theorem m5CpaHandlePost_arms_sites_qfit {S : Setup} {b : QueryBudget} {w n q_cap c0 c1 : ℕ}
    (hSide : AuIntSide S b w n) (hq_cap : q_cap ≤ 2 ^ 20) (hc : c0 + c1 ≤ 2 * b.q_total)
    (s : m5CpaShadowStHTy.denote) (t : AuthQuery S)
    (hlen : ((authGame S).encQ t).length ≤ q_cap) (hR : CpaM5Reach2 S b q_cap c0 c1 s) :
    let F := AuthKindFuels.ofBudget S b
    let qv := (authCodec S).qenc t
    let R_e : ∀ {Γ : List (Ty pqAtomicSig)} {ty : Ty pqAtomicSig},
        Expr pqAtomicOps Γ ty → Env Γ → Prop :=
      fun e' ρ' => exprExtra (pqAuthEMF w) e' ρ' ≤
        opCharge (cwTightB true (q_cap / 9) (2 * (q_cap / 9) + 1950000)) e'
    let Q_q := fun (g : AuthPTag) (xa : (pqAuthPrimIface.dom g).denote) =>
      QueryArgOK (q_cap / 9 + 30000) 14563 (q_cap / 9) (q_cap / 9 + 965000)
        (2 * (q_cap / 9) + 1950000) (.inl g) xa
    (∀ u, qv = .inl u →
      SitesOK primWorstAns R_e (canonAuthPrimC tightWidths (cpaM5Arm1 S F)) (.cons u (.cons s (.cons qv .nil))) ∧
      compQFitAll primWorstAns Q_q (canonAuthPrimC tightWidths (cpaM5Arm1 S F)) (.cons u (.cons s (.cons qv .nil)))) ∧
    (∀ u, qv = .inr (.inl u) →
      SitesOK primWorstAns R_e (canonAuthPrimC tightWidths (cpaM5Arm2 S F)) (.cons u (.cons s (.cons qv .nil))) ∧
      compQFitAll primWorstAns Q_q (canonAuthPrimC tightWidths (cpaM5Arm2 S F)) (.cons u (.cons s (.cons qv .nil)))) ∧
    (∀ x, qv = .inr (.inr (.inl x)) →
      SitesOK primWorstAns R_e (canonAuthPrimC tightWidths (cpaM5Arm3 S F)) (.cons x (.cons s (.cons qv .nil))) ∧
      compQFitAll primWorstAns Q_q (canonAuthPrimC tightWidths (cpaM5Arm3 S F)) (.cons x (.cons s (.cons qv .nil)))) ∧
    (∀ x, qv = .inr (.inr (.inr (.inl x))) →
      SitesOK primWorstAns R_e (canonAuthPrimC tightWidths (cpaM5Arm4 S F)) (.cons x (.cons s (.cons qv .nil))) ∧
      compQFitAll primWorstAns Q_q (canonAuthPrimC tightWidths (cpaM5Arm4 S F)) (.cons x (.cons s (.cons qv .nil)))) ∧
    (∀ x, qv = .inr (.inr (.inr (.inr (.inl x)))) →
      SitesOK primWorstAns R_e (canonAuthPrimC tightWidths (cpaM5Arm5Post S F)) (.cons x (.cons s (.cons qv .nil))) ∧
      compQFitAll primWorstAns Q_q (canonAuthPrimC tightWidths (cpaM5Arm5Post S F)) (.cons x (.cons s (.cons qv .nil)))) ∧
    (∀ x, qv = .inr (.inr (.inr (.inr (.inr (.inl x))))) →
      SitesOK primWorstAns R_e (canonAuthPrimC tightWidths (cpaM5Arm6Post S F)) (.cons x (.cons s (.cons qv .nil))) ∧
      compQFitAll primWorstAns Q_q (canonAuthPrimC tightWidths (cpaM5Arm6Post S F)) (.cons x (.cons s (.cons qv .nil)))) ∧
    (∀ x, qv = .inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))) →
      SitesOK primWorstAns R_e (canonAuthPrimC tightWidths (cpaM5Arm7 S F)) (.cons x (.cons s (.cons qv .nil))) ∧
      compQFitAll primWorstAns Q_q (canonAuthPrimC tightWidths (cpaM5Arm7 S F)) (.cons x (.cons s (.cons qv .nil)))) ∧
    (∀ x, qv = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))) →
      SitesOK primWorstAns R_e (canonAuthPrimC tightWidths (cpaM5Arm8 S F)) (.cons x (.cons s (.cons qv .nil))) ∧
      compQFitAll primWorstAns Q_q (canonAuthPrimC tightWidths (cpaM5Arm8 S F)) (.cons x (.cons s (.cons qv .nil)))) ∧
    (∀ x, qv = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))) →
      SitesOK primWorstAns R_e (canonAuthPrimC tightWidths (cpaM5Arm9 S F)) (.cons x (.cons s (.cons qv .nil))) ∧
      compQFitAll primWorstAns Q_q (canonAuthPrimC tightWidths (cpaM5Arm9 S F)) (.cons x (.cons s (.cons qv .nil)))) ∧
    (∀ x, qv = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))))) →
      SitesOK primWorstAns R_e (canonAuthPrimC tightWidths (cpaM5Arm10 S F)) (.cons x (.cons s (.cons qv .nil))) ∧
      compQFitAll primWorstAns Q_q (canonAuthPrimC tightWidths (cpaM5Arm10 S F)) (.cons x (.cons s (.cons qv .nil)))) ∧
    (∀ x, qv = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))))) →
      SitesOK primWorstAns R_e (canonAuthPrimC tightWidths (cpaM5Arm11 S)) (.cons x (.cons s (.cons qv .nil))) ∧
      compQFitAll primWorstAns Q_q (canonAuthPrimC tightWidths (cpaM5Arm11 S)) (.cons x (.cons s (.cons qv .nil)))) ∧
    (∀ x, qv = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr x)))))))))) →
      SitesOK primWorstAns R_e (canonAuthPrimC tightWidths (cpaM5Arm12 S)) (.cons x (.cons s (.cons qv .nil))) ∧
      compQFitAll primWorstAns Q_q (canonAuthPrimC tightWidths (cpaM5Arm12 S)) (.cons x (.cons s (.cons qv .nil)))) := by
  intro F qv R_e Q_q
  let P := m5CpaQueryParams S b q_cap c0 c1 t
  obtain ⟨hu0, hu1, hN0, hW0, hr0, hr1, hW, hQ⟩ :=
    m5CpaQueryParams_props (b := b) (c0 := c0) (c1 := c1) hSide.2.2.1 t hlen
  have hStP := m5CpaQuery_stP hSide.2.2.1 hlen hR
  obtain ⟨_, _, _, _, cp1, cp2, cp3, cp4, _, _, cp5q, cp6q, cp7, cp8, cp9, cp10, cp11, cp12⟩ := m5CpaCanon_capsOK hSide
  obtain ⟨w1, w2, w3, w4, _, _, w5q, w6q, w7, w8, w9, w10, w11, w12⟩ := m5CpaArms_worst_ok S F
  have hQA := qenc_arm_vshpOK hQ
  have hPW0 : P.W0 = q_cap / 9 := hW0
  have hPeval :
      P.W0 = q_cap / 9 ∧ B_byte0.eval P = 2 * (q_cap / 9) + 1950000 ∧
      B_dom0.eval P + 30000 = q_cap / 9 + 30000 ∧ B_mk0.eval P = 14563 ∧
      B_dom0.eval P = q_cap / 9 ∧ B_ad_worst.eval P = q_cap / 9 + 965000 := by
    dsimp only [B_byte0, B_dom0, B_mk0, B_ad_worst, Lin10.wireW, Lin10.const, Lin10.eval]
    refine ⟨hPW0, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  have hConv : ∀ {argT : Ty pqAtomicSig}
      (cArm : Comp pqAtomicOps pqAuthPrimIface [argT, m5CpaShadowStHTy, (authCodec S).Q]
        (.prod (authCodec S).R m5CpaShadowStHTy))
      (x : argT.denote),
      (SitesOK primWorstAns (fun e' ρ' =>
        exprExtra (pqAuthEMF w) e' ρ' ≤ opCharge (cwTightB true P.W0 (B_byte0.eval P)) e')
        cArm (.cons x (.cons s (.cons qv .nil))) ∧
       compQFitAll primWorstAns (fun g xa =>
         QueryArgOK (B_dom0.eval P + 30000) (B_mk0.eval P) (B_dom0.eval P)
           (B_ad_worst.eval P) (B_byte0.eval P) (.inl g) xa)
         cArm (.cons x (.cons s (.cons qv .nil)))) →
      SitesOK primWorstAns R_e cArm (.cons x (.cons s (.cons qv .nil))) ∧
        compQFitAll primWorstAns Q_q cArm (.cons x (.cons s (.cons qv .nil))) := by
    intro argT cArm x h
    dsimp only [R_e, Q_q]
    rwa [hPeval.1, hPeval.2.1, hPeval.2.2.1, hPeval.2.2.2.1, hPeval.2.2.2.2.1, hPeval.2.2.2.2.2] at h
  exact ⟨
    fun u hu => let h := arm_worst_all hSide hq_cap hc (Or.inr (Or.inl rfl)) _ cp1 w1 wf_shiftU0_cpaM5Fp shpFitsB_shiftU0_cpaM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.1 u hu) hStP hQ; hConv _ u ⟨h.2.2.2.1, h.2.2.2.2⟩,
    fun u hu => let h := arm_worst_all hSide hq_cap hc (Or.inr (Or.inl rfl)) _ cp2 w2 wf_shiftU0_cpaM5Fp shpFitsB_shiftU0_cpaM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.1 u hu) hStP hQ; hConv _ u ⟨h.2.2.2.1, h.2.2.2.2⟩,
    fun x hx => let h := arm_worst_all hSide hq_cap hc (Or.inr (Or.inl rfl)) _ cp3 w3 wf_shiftU0_cpaM5Fp shpFitsB_shiftU0_cpaM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.1 x hx) hStP hQ; hConv _ x ⟨h.2.2.2.1, h.2.2.2.2⟩,
    fun x hx => let h := arm_worst_all hSide hq_cap hc (Or.inr (Or.inl rfl)) _ cp4 w4 wf_shiftU0_cpaM5Fp shpFitsB_shiftU0_cpaM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.1 x hx) hStP hQ; hConv _ x ⟨h.2.2.2.1, h.2.2.2.2⟩,
    fun x hx => let h := arm_worst_all hSide hq_cap hc (Or.inl rfl) _ cp5q w5q wf_shiftU0_cpaM5Fp shpFitsB_shiftU0_cpaM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.1 x hx) hStP hQ; hConv _ x ⟨h.2.2.2.1, h.2.2.2.2⟩,
    fun x hx => let h := arm_worst_all hSide hq_cap hc (Or.inl rfl) _ cp6q w6q wf_shiftU0_cpaM5Fp shpFitsB_shiftU0_cpaM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.1 x hx) hStP hQ; hConv _ x ⟨h.2.2.2.1, h.2.2.2.2⟩,
    fun x hx => let h := arm_worst_all hSide hq_cap hc (Or.inl rfl) _ cp7 w7 wf_shiftU0_cpaM5Fp shpFitsB_shiftU0_cpaM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.1 x hx) hStP hQ; hConv _ x ⟨h.2.2.2.1, h.2.2.2.2⟩,
    fun x hx => let h := arm_worst_all hSide hq_cap hc (Or.inl rfl) _ cp8 w8 wf_shiftU0_cpaM5Fp shpFitsB_shiftU0_cpaM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.2.1 x hx) hStP hQ; hConv _ x ⟨h.2.2.2.1, h.2.2.2.2⟩,
    fun x hx => let h := arm_worst_all hSide hq_cap hc (Or.inr (Or.inr rfl)) _ cp9 w9 wf_shiftU1_cpaM5Fp shpFitsB_shiftU1_cpaM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.2.2.1 x hx) hStP hQ; hConv _ x ⟨h.2.2.2.1, h.2.2.2.2⟩,
    fun x hx => let h := arm_worst_all hSide hq_cap hc (Or.inr (Or.inr rfl)) _ cp10 w10 wf_shiftU1_cpaM5Fp shpFitsB_shiftU1_cpaM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.2.2.2.1 x hx) hStP hQ; hConv _ x ⟨h.2.2.2.1, h.2.2.2.2⟩,
    fun x hx => let h := arm_worst_all hSide hq_cap hc (Or.inr (Or.inl rfl)) _ cp11 w11 wf_shiftU0_cpaM5Fp shpFitsB_shiftU0_cpaM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.2.2.2.2.1 x hx) hStP hQ; hConv _ x ⟨h.2.2.2.1, h.2.2.2.2⟩,
    fun x hx => let h := arm_worst_all hSide hq_cap hc (Or.inr (Or.inl rfl)) _ cp12 w12 wf_shiftU0_cpaM5Fp shpFitsB_shiftU0_cpaM5Fp P hu0 hu1 hN0 hW0 hr0 hr1 hW (hQA.2.2.2.2.2.2.2.2.2.2.2 x hx) hStP hQ; hConv _ x ⟨h.2.2.2.1, h.2.2.2.2⟩⟩

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaDynGlue
