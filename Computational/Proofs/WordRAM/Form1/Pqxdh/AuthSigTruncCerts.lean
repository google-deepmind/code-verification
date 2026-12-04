/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigTruncArmCerts  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXArms  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuHeadlineT  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGapDhReach  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiInitFin  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.GsuppFiniteA  -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.CostAlg.CompSites
import Computational.Proofs.ReductionDsl.CostAlg.CompSitesV
import Computational.Proofs.ReductionDsl.CostAlg.IoWork
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.CompXBExactV
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.Guard
import Computational.Proofs.WordRAM.Compile.InlineBlobEq
import Computational.Proofs.WordRAM.Compile.InlineOps
import Computational.Proofs.WordRAM.Compile.LoopBaseExt
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.PqAuthMFTable
import Computational.Proofs.WordRAM.Compile.PqMFNodesAuth1
import Computational.Proofs.WordRAM.Compile.PqMFNodesKeyInd
import Computational.Proofs.WordRAM.Compile.PqMFSampR
import Computational.Proofs.WordRAM.Compile.PqMFTable
import Computational.Proofs.WordRAM.Compile.PqMFTightAuth
import Computational.Proofs.WordRAM.Compile.PqMFTightAuthCodec
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Touched.CompLoops
import Computational.Proofs.WordRAM.Compile.Touched.ExprComp
import Computational.Proofs.WordRAM.Compile.Touched.NativePhase
import Computational.Proofs.WordRAM.Compile.Touched.Queries
import Computational.Proofs.WordRAM.Compile.Touched.Samplers
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Form1.AuthNoDhSecrets
import Computational.Proofs.WordRAM.Form1.ByteRange
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import Computational.Proofs.WordRAM.Form1.PqTagCapLeavesClosed
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuthLeafOK
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonGsuppTransfer
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc
import Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonQueryCaps
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqAnsBridge
import Computational.Proofs.WordRAM.Native.PqPhaseLaySer
import Computational.Proofs.WordRAM.Native.PqQuerySer
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhBoundsH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeHoist
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeyGapDhBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostRo
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableCost

/-!
# Tight `CheckPostGen` Arm Certificates & Static `canonAuTSigR` Bounds (`AuthSigTruncCerts`)

Untrusted proof module (`std3` axioms only, `0` heartbeat/recursion raises). Establishes:
1. Tight `O(1)`-response `CheckPostGen` certificates (`auSigTightStShp`, `auSigTightRespShp`)
   across `init`, `finish`, and all 12 `a1s2KindHandleH` arms at both `(932068, false)` and
   `(30000, true)`.
2. Closed `RedGenOK1HT 35`, `compLen`/`compReq` layout bounds, `canonAuTSig_hp_le_hm`,
   per-kind `.isRight` query-count bounds, `NoDhSecretsAuth`, and unconditional `exactX ≤ 10 ^ 9`
   bounds on `canonAuTSigR.init` and `canonAuTSigR.finish`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigTruncCerts

open OracleComp OracleSpec
open _root_.MainSecurity (Fits RAMMacros RAMWidthOK RAMWordWindow)
open _root_.ReductionDsl (AtomicPureOp Comp CostedReduction Env Expr GameCodec Iface PB Ty Var
  pqAtomicOps pqAtomicSig)
open Computational.Proofs.ReductionDsl.CostAlg.CompSites (compSum)
open Computational.Proofs.ReductionDsl.CostAlg.CompSitesV (opCharge)
open _root_.SignalPqxdh (AuthQuery Bytes QueryBudget Setup SetupFits32)
open _root_.SignalPqxdh.LegacyCosted (pqGapDhIface pqSig pqSigAndDdhIface pqxdhOps)
open _root_.SignalPqxdh.Costed (AuthPTag authCodec pqAuthSigAndDdhIface)
open _root_.SignalPqxdh.Security (authChalIfaceDdhQueryWeight authChalIfacePrimQueryWeight
  authChalIfaceSigQueryWeight authKindCounts authQueryKind samplerZeroQueryWeight)
open _root_.SignalPqxdh.Security.RAM (authWireMin)
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename compRename_queries embedTy exprRename
  mapComp tlAuthSigDdh)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  dispatchAuthQ wk1)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (a1s2KindFinish
  a1s2KindInit a1s2ShadowStTy a1sArm_corrupt a1sArm_genOPK a1sArm_initPrin a1sArm_recv
  a1sArm_registerKey a1sArm_revealDh a1sArm_roQuery a1sDelegateCoreArm a1sWrapNonSendArm liftCs1
  liftGdh0 liftGdh1 patchWithShadowC rootPatchWithShadowC sampleRootPair64LegC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (a1s2KindHandleH
  a1s2KindProgH a1sArm_genSPKH a1sArm_roRootQueryH a1sArm_sendH a1sSendCheckLegCH fgCoreArm_sendH
  fgSend2ShadowCH)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB compLen compReq)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (compOpsB compOps_of_compOpsB exprOpsB
  redOpsB redOps_of_redOpsB)
open Computational.Proofs.WordRAM.Compile.CompXBExact (compXB_exactX exactX)
open Computational.Proofs.WordRAM.Compile.ExprCompile (exprExtra)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (asmExtCodeC concreteCompMapCfmCode)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll gsupp_finite_of_ansFinite)
open Computational.Proofs.WordRAM.Compile.InlineBlobEq (inlineE)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl withInlineE)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF pqAuthMFOpB pqAuthMFTbl)
open Computational.Proofs.WordRAM.Compile.PqMFNodesAuth1 (a1s2H_finish_nb a1s2H_handle_nb
  a1s2H_init_nb)
open Computational.Proofs.WordRAM.Compile.PqMFNodesKeyInd (compNB compNodes_le_of_nb)
open Computational.Proofs.WordRAM.Compile.PqMFSampR (sitesOK_of_compOps)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqEMF pqMFOpB pqMFOpB_covers pqMFTbl)
open Computational.Proofs.WordRAM.Compile.PqMFTightAuth (a1s2H_finish_pb a1s2H_handle_pb
  a1s2H_init_pb authPhaseB authPhaseB_clampPhase1 compNB_clampPhase1 compNodes_reSampC of_authPhaseB
  pqAuthTightCompLen pqAuthTightCompLen_reSampC)
open Computational.Proofs.WordRAM.Compile.PqMFTightAuthCodec (compLen_asmExtCodeC_le
  compReq_asmExtCodeC_le_7_nodes)
open Computational.Proofs.WordRAM.Compile.PqSampR (pqSampR)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Touched.CompLoops (concreteCompMapCfmCode_okHT)
open Computational.Proofs.WordRAM.Compile.Touched.ExprComp (pqAuthEMF_extOKOnT_opB_closed)
open Computational.Proofs.WordRAM.Compile.Touched.Queries (pqAuthSigDdhQuerySer_t)
open Computational.Proofs.WordRAM.Compile.Touched.Samplers (atomicSampCodeR_ok35HT')
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR)
open Computational.Proofs.WordRAM.Form1.AuthNoDhSecrets (EnvAvoidsDh avoidsDhSecrets_of_not_contains
  compNoDhB_sound containsDhSecretsB)
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (lawful_primSigDdh_domain)
open Computational.Proofs.WordRAM.Form1.PqTagCapLeavesClosed (a1s2H_noDh_handle)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGapDhReach (pqAuthSigDdh_layEnc_injective)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev (canonAuSig_finish_nq_le
  canonAuSig_init_nq_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT (canonAuTSigR canonAuTruncC
  canonAuTruncQuery canonAuTruncR canonAuTruncR_queriesIn canonKiTruncC_auth_stats
  redOpsB_canonAuTruncR_pqAuthMFOpB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuthLeafOK (canonAuthSigDdhTag)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthSigDdhTagInRange CanonAuthSigDdhTag
  CanonWidths QueriesArgIn RedQueriesArgIn ansBridgeReSamp canonAuthPTag canonAuthSigDdhC_queries
  canonAuthSigDdhQuery mapQueryComp mapQueryRed pqAuthSigDdhW_ofQ_toQ pqAuthSigDdhWireSecW
  queriesArgIn_reSampC querySerReSamp tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (a1s2H_inRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc (canonKiTruncQuery truncQ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuSigR redOpsB_reSampR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn pqBaseSampFn_deq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampFixedE clampIn1 clampPhase1
  renClamp1 redOpsB_pqAuthMFOpB_clampIn1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (canonAuthNatFuels)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (canonAuthSplitNums)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiInitFin (compOpsB_reSampC compSum_reSampC_eq
  exactX_le_compSum_noQ kiCw kiLitOpB kiLitOpB_pqMFOpB kiW kiWAuth kiW_hec
  mapQueryComp_eq_self_of_noQB noQB noQB_reSampC queriesIn_false_of_noQB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps (a1s2H_pqAuthMFOpB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonQueryCaps (wireEval_isRight_queryBound)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (pqCanonQFix pqCanonQKind)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap fits_of_le_two_pow_24)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (RedGenOK1HT gen_of_asmOps_argOnHT
  pqCanonHm pqQuerySer_queryCodeOKArgOnG_HT querySerReSamp_t)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthSigDdhCapG auAuthSigDdhCapG_le
  auPTagCapG nativeAnsAG nativeQueryCodeG pqECNatAuthSigDdhCapG pqECNatReSampG_sampX queryLG
  queryRG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (UnboundedAuthSide authNIO
  pqxdhRAMTimeMin)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthSigDdhAnsBridge)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsAuth noDhSecretsAuth_of_avoidsDh)
open Computational.Proofs.WordRAM.Native.PqQuerySer (pqAuthSigDdhQuerySer)

/-! ## §1. Static Code, Cost, Query-Count, `NoDhSecretsAuth`, & `init`/`finish` `exactX` Bounds -/

/-- `ramWireMax`-free side-condition bundle for `Auth.sig` (satisfied by both Regime A
`w = 64, n = 2 ^ 20` and Regime B `w = 192, n = 2 ^ 130`). -/
@[expose] def AuthSigSideNoWireMax (S : Setup) (b : QueryBudget) (w n : ℕ) : Prop :=
  RAMWordWindow w ∧ authWireMin ≤ n ∧ SetupFits32 S ∧
    RAMWidthOK w (2 * pqxdhRAMTimeMin S b (b.q_ro + b.q_roRoot) (authNIO n)) (authNIO n)

theorem AuthSigSideNoWireMax.of_unbounded {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) : AuthSigSideNoWireMax S b w n :=
  ⟨hs.1, hs.2.1, hs.2.2.2.1, hs.2.2.2.2⟩

/-- Per-tag native answer guard for `canonAuTSigR` at `authAnsCap = 2 ^ 23`. -/
abbrev auTSigAns (w : ℕ) (hw0 : 0 < w) :=
  nativeAnsAG (ansBridgeReSamp pqAuthSigDdhAnsBridge (pqBaseSampFn w hw0))
    (auAuthSigDdhCapG authAnsCap)

/-- Refined per-tag native answer cap tightening `.spqrInitSend` to `270000` bits (`30000`B) so
`CheckPostGen 30000 true` (`auSig_cert_handle_short`) applies under `ShortAnsAt pqChalAnsBudget`. -/
@[expose] def auSigCapG30k : pqAuthSigAndDdhIface.Tag → ℕ
  | .inl (.inr (.spqrInitSend _ _)) => 270000
  | g => auAuthSigDdhCapG authAnsCap g

theorem auSigCapG30k_le (g : pqAuthSigAndDdhIface.Tag) :
    auSigCapG30k g ≤ auAuthSigDdhCapG authAnsCap g := by
  rcases g with (pt | ft) | (m | ⟨⟩)
  · exact le_rfl
  · cases ft with
    | spqrInitSend _ _ => simp [auSigCapG30k, auAuthSigDdhCapG, auPTagCapG, authAnsCap]
    | _ => rfl
  · exact le_rfl
  · exact le_rfl

theorem auSigCapG30k_canon_eq (W : CanonWidths) (g : pqAuthSigAndDdhIface.Tag) :
    auSigCapG30k (canonAuthSigDdhTag W g) = auSigCapG30k g := by
  rcases g with (pt | ft) | (m | ⟨⟩)
  · cases pt <;> rfl
  · cases ft <;> simp [canonAuthSigDdhTag, canonAuthPTag, auSigCapG30k, auAuthSigDdhCapG, auPTagCapG]
  · rfl
  · rfl

private theorem finite_list_bool_le : ∀ n : ℕ, { bs : List Bool | bs.length ≤ n }.Finite
  | 0 => (Set.finite_singleton []).subset fun bs h => by
      change bs.length ≤ 0 at h
      exact List.length_eq_zero_iff.mp (Nat.le_zero.mp h)
  | n + 1 => by
      have ih := finite_list_bool_le n
      refine ((Set.finite_singleton []).union
        ((ih.image (true :: ·)).union (ih.image (false :: ·)))).subset fun bs h => ?_
      rcases bs with _ | ⟨b, tl⟩
      · exact Or.inl rfl
      · have htl : tl.length ≤ n := by simp at h; omega
        cases b
        · exact Or.inr (Or.inr ⟨tl, htl, rfl⟩)
        · exact Or.inr (Or.inl ⟨tl, htl, rfl⟩)

/-- `GsuppFiniteAll` for any per-tag `nativeAnsAG (ansBridgeReSamp pqAuthSigDdhAnsBridge f) capG`. -/
theorem gsuppFiniteAll_authSigDdh_nativeAnsAG (f : SampFn pqAuthSigAndDdhIface)
    (capG : pqAuthSigAndDdhIface.Tag → ℕ) :
    GsuppFiniteAll (reSampI pqAuthSigAndDdhIface f)
      (nativeAnsAG (ansBridgeReSamp pqAuthSigDdhAnsBridge f) capG) := by
  refine gsupp_finite_of_ansFinite (I := reSampI pqAuthSigAndDdhIface f)
    (nativeAnsAG (ansBridgeReSamp pqAuthSigDdhAnsBridge f) capG) fun g x => ?_
  have hinj : Function.Injective (layEnc sEnc (pqAuthSigDdhAnsBridge.codLay g)) :=
    pqAuthSigDdh_layEnc_injective g x
  refine Set.Finite.of_finite_image ?_ hinj.injOn
  refine (finite_list_bool_le (capG g)).subset ?_
  rintro _ ⟨y, hy, rfl⟩
  exact hy

/-- Canonical `CompXB` witness (`exactX`) for any `Comp` under `auTSigAns w hw0`. -/
theorem auTSig_compXB {w : ℕ} (hw0 : 0 < w) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0)) Γ t) :
    CompXB (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
      (auTSigAns w hw0) (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap) cm
      (exactX (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
        (auTSigAns w hw0) (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap) cm) :=
  compXB_exactX (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0)) _ _ _
    (gsuppFiniteAll_authSigDdh_nativeAnsAG (pqBaseSampFn w hw0) (auAuthSigDdhCapG authAnsCap)) cm

/-- Closed halt-aware `RedGenOK1HT 35` for `canonKiTruncR` over
`(pqAuthEMF w, pqECNatAuthSigDdhCapG w hw cap)`. -/
theorem canonKiTruncCap_pqAuthEMFG_redGenOK1HT {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig}
    (W : CanonWidths) (w cap : ℕ) (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (h18 : 2 ^ 18 ≤ cap) (hcap : Fits w cap)
    (R : CostedReduction pqAtomicOps pqAuthSigAndDdhIface G Cd rIn aIn aOut out)
    (hO : redOpsB pqAuthMFOpB R = true) :
    letI := ((pqAuthSigDdhWireSecW W).reSamp (pqBaseSampFn w (by omega))).domCodec
    letI := ((pqAuthSigDdhWireSecW W).reSamp (pqBaseSampFn w (by omega))).pairCodec
    RedGenOK1HT (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w (by omega))) 35 w
      RAMMacros.none sEnc
      (nativeAnsAG (ansBridgeReSamp pqAuthSigDdhAnsBridge (pqBaseSampFn w (by omega)))
        (auAuthSigDdhCapG cap)) (pqAuthEMF w)
      (pqECNatAuthSigDdhCapG w (by omega) cap)
      (reSampR (pqBaseSampFn w (by omega)) (canonAuTruncR W R)) := by
  let f := pqBaseSampFn w (by omega)
  let hI : (reSampI pqAuthSigAndDdhIface f).smp = pqSampR w (by omega) := rfl
  let _ := ((pqAuthSigDdhWireSecW W).reSamp f).domCodec
  let _ := ((pqAuthSigDdhWireSecW W).reSamp f).pairCodec
  have hO' : redOpsB pqAuthMFOpB (reSampR f (canonAuTruncR W R)) = true := by
    rw [redOpsB_reSampR, redOpsB_canonAuTruncR_pqAuthMFOpB]; exact hO
  have hQ0 := canonAuTruncR_queriesIn W R
  have hQ : RedQueriesArgIn (I := reSampI pqAuthSigAndDdhIface f)
      (fun g _ => CanonAuthSigDdhTag W g) (reSampR f (canonAuTruncR W R)) := by
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [reSampR]
      exact (queriesArgIn_reSampC f (canonAuTruncR W R).init).mpr (QueriesArgIn.of_queriesIn _ hQ0.init)
    · dsimp only [reSampR]
      exact (queriesArgIn_reSampC f (canonAuTruncR W R).handle).mpr (QueriesArgIn.of_queriesIn _ hQ0.handle)
    · dsimp only [reSampR]
      exact (queriesArgIn_reSampC f (canonAuTruncR W R).finish).mpr (QueriesArgIn.of_queriesIn _ hQ0.finish)
  have hqc := pqQuerySer_queryCodeOKArgOnG_HT (O := pqAtomicOps) (Bm := 35) (M := RAMMacros.none)
    lawful_primSigDdh_domain
    (querySerReSamp (pqAuthSigDdhQuerySer (w := w) (by omega)) f)
    (querySerReSamp_t _ f (pqAuthSigDdhQuerySer_t (by omega)))
    ((pqAuthSigDdhWireSecW W).reSamp f)
    (fun g _ => by rcases g with _ | (_ | ⟨⟩) <;> rfl)
    (fun g _ _ => by rcases g with _ | (_ | ⟨⟩) <;> rfl) (by omega)
    (fun g => fits_mono (auAuthSigDdhCapG_le h18 g) hcap)
    (fun g _ => CanonAuthSigDdhTag W g)
    (fun g x hg => pqAuthSigDdhW_ofQ_toQ W g hg x)
  exact gen_of_asmOps_argOnHT (pqAuthEMF w) (atomicSampCodeR w (by omega) hI) _
    concreteCompMapCfmCode (fun g _ => CanonAuthSigDdhTag W g) (reSampR f (canonAuTruncR W R))
    (pqAuthEMF_extOKOnT_opB_closed w 35 hw64 (by decide) RAMMacros.none)
    (atomicSampCodeR_ok35HT' _ _ hw64 hI) hqc
    (concreteCompMapCfmCode_okHT _ le_rfl) hQ
    (redOps_of_redOpsB (O := pqAtomicOps) pqAuthMFOpB _ hO') (by decide) (by omega)

/-- Closed `RedGenOK1HT 35` for `canonAuTSigR S b w hw0` at `authAnsCap`. -/
theorem canonAuTSig_redGenOK1HT_cap (S : Setup) (b : QueryBudget) {w : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) :
    letI := ((pqAuthSigDdhWireSecW tightWidths).reSamp (pqBaseSampFn w (by omega))).domCodec
    letI := ((pqAuthSigDdhWireSecW tightWidths).reSamp (pqBaseSampFn w (by omega))).pairCodec
    RedGenOK1HT (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w (by omega))) 35 w
      RAMMacros.none sEnc (auTSigAns w (by omega)) (pqAuthEMF w)
      (pqECNatAuthSigDdhCapG w (by omega) authAnsCap) (canonAuTSigR S b w (by omega)) :=
  canonKiTruncCap_pqAuthEMFG_redGenOK1HT tightWidths w authAnsCap hw64 hw192
    (by unfold authAnsCap; decide) (fits_of_le_two_pow_24 hw64 (by unfold authAnsCap; decide)).1
    (clampIn1 (a1s2KindProgH S b))
    (by rw [redOpsB_pqAuthMFOpB_clampIn1]; exact a1s2H_pqAuthMFOpB S b)

/-- `compLen ≤ 4150000` and `compReq ≤ 2000000` for all 3 phases of `canonAuTSigR`. -/
theorem canonAuTSig_phases_le_cap (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) :
    let hw0 : 0 < w := by omega
    let E := pqAuthEMF w
    let EC := pqECNatAuthSigDdhCapG w hw0 authAnsCap
    let R := canonAuTSigR S b w hw0
    (compLen E EC R.init ≤ 4150000 ∧ compReq E EC R.init ≤ 2000000) ∧
    (compLen E EC R.handle ≤ 4150000 ∧ compReq E EC R.handle ≤ 2000000) ∧
    (compLen E EC R.finish ≤ 4150000 ∧ compReq E EC R.finish ≤ 2000000) := by
  have hw0 : 0 < w := by omega
  let f : SampFn pqAuthSigAndDdhIface := pqBaseSampFn w hw0
  let qc := nativeQueryCodeG (querySerReSamp (pqAuthSigDdhQuerySer (w := w) hw0) f) hw0
    (auAuthSigDdhCapG authAnsCap)
  have hqL := queryLG (querySerReSamp (pqAuthSigDdhQuerySer (w := w) hw0) f) hw0
    (auAuthSigDdhCapG authAnsCap)
  have hqR := queryRG (querySerReSamp (pqAuthSigDdhQuerySer (w := w) hw0) f) hw0
    (auAuthSigDdhCapG authAnsCap)
  have phase_le : ∀ {L0 S0 Q0 N0 : ℕ} {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (c0 : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t),
      authPhaseB L0 S0 Q0 c0 = true → compNB N0 c0 = true →
      L0 + 900 * Q0 ≤ 4150000 → 7 * (N0 + 40 * Q0) ≤ 2000000 →
      compLen (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap)
        (reSampC f (canonAuTruncC tightWidths c0)) ≤ 4150000 ∧
      compReq (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap)
        (reSampC f (canonAuTruncC tightWidths c0)) ≤ 2000000 := by
    intro L0 S0 Q0 N0 Γ t c0 hPB hNB hLc hRc
    obtain ⟨pL, _, pQ⟩ := of_authPhaseB hPB
    have mN := compNodes_le_of_nb hNB
    obtain ⟨_, _, _, hN, hT⟩ := canonKiTruncC_auth_stats tightWidths c0
    have cL := compLen_asmExtCodeC_le hw hw0 f rfl qc hqL
      (reSampC f (canonAuTruncC tightWidths c0))
    have cR := compReq_asmExtCodeC_le_7_nodes hw hw0 f rfl qc hqR
      (reSampC f (canonAuTruncC tightWidths c0))
    simp only [pqAuthTightCompLen_reSampC] at cL
    simp only [compNodes_reSampC] at cR
    have h1 : pqAuthTightCompLen (canonAuTruncC tightWidths c0) ≤ L0 + 900 * Q0 :=
      le_trans hT (Nat.add_le_add pL (Nat.mul_le_mul_left _ pQ))
    have h2 : compNodes (canonAuTruncC tightWidths c0) ≤ N0 + 40 * Q0 :=
      le_trans hN (Nat.add_le_add mN (Nat.mul_le_mul_left _ pQ))
    change compLen _ (asmExtCodeC _ qc _) _ ≤ _ ∧ compReq _ (asmExtCodeC _ qc _) _ ≤ _
    exact ⟨by omega, by omega⟩
  exact ⟨phase_le _ (authPhaseB_clampPhase1 (a1s2H_init_pb S b))
      (compNB_clampPhase1 (a1s2H_init_nb S b)) (by decide) (by decide),
    phase_le _ (a1s2H_handle_pb S b) (a1s2H_handle_nb S b) (by decide) (by decide),
    phase_le _ (a1s2H_finish_pb S b) (a1s2H_finish_nb S b) (by decide) (by decide)⟩

/-- `canonAuTSigR` `init` and `finish` equal `canonAuSigR` syntactically (`noQB = true`). -/
theorem canonAuTSigR_init_eq (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) :
    (canonAuTSigR S b w hw0).init = (canonAuSigR S b w hw0).init := by
  have hnoI : noQB (clampIn1 (a1s2KindProgH S b)).init = true := by kernel_rfl
  show reSampC (pqBaseSampFn w hw0) (canonAuTruncC tightWidths (clampIn1 (a1s2KindProgH S b)).init) =
    reSampC (pqBaseSampFn w hw0)
      (CanonComp.canonAuthSigDdhC tightWidths (clampIn1 (a1s2KindProgH S b)).init)
  dsimp only [canonAuTruncC, CanonComp.canonAuthSigDdhC]
  rw [mapQueryComp_eq_self_of_noQB _ _ hnoI, mapQueryComp_eq_self_of_noQB _ _ hnoI]

theorem canonAuTSigR_finish_eq (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) :
    (canonAuTSigR S b w hw0).finish = (canonAuSigR S b w hw0).finish := by
  have hnoF : noQB (clampIn1 (a1s2KindProgH S b)).finish = true := by kernel_rfl
  show reSampC (pqBaseSampFn w hw0) (canonAuTruncC tightWidths (clampIn1 (a1s2KindProgH S b)).finish) =
    reSampC (pqBaseSampFn w hw0)
      (CanonComp.canonAuthSigDdhC tightWidths (clampIn1 (a1s2KindProgH S b)).finish)
  dsimp only [canonAuTruncC, CanonComp.canonAuthSigDdhC]
  rw [mapQueryComp_eq_self_of_noQB _ _ hnoF, mapQueryComp_eq_self_of_noQB _ _ hnoF]

/-- Closed `pqCanon1HpOffOn ≤ pqCanonHm` headroom for `canonAuTSigR`. -/
theorem canonAuTSig_hp_le_hm (S : Setup) (b : QueryBudget) {w n c0 c1 : ℕ}
    (hw0 : 0 < w) (hq192 : b.q_total ≤ 2 ^ 192)
    (hc0 : c0 ≤ authKindCounts b 0) (hc1 : c1 ≤ authKindCounts b 1) :
    PqCanonTouchedAt.pqCanon1HpOffOn w (authNIO n) (canonAuTSigR S b w hw0).init.cost
      (canonAuTSigR S b w hw0).finish.cost
      (canonAuthNatFuels b n (canonAuthSplitNums S b)).sigXF
      10850 (authKindCounts b 0) n 280 100 6800050000
      (canonAuthSplitNums S b).sig c0 c1 ≤
      pqCanonHm S b (b.q_ro + b.q_roRoot) (authNIO n) n := by
  rw [canonAuTSigR_init_eq S b w hw0, canonAuTSigR_finish_eq S b w hw0]
  exact PqCanonTouchedAt.canonAuSig_hp_le_hm_offOn S b hw0 hq192 hc0 hc1

/-! ### `.isRight` Query-Count Bounds & `NoDhSecretsAuth` on `canonAuTSigR` -/

private theorem canonKiTruncC_queries_unit (W : CanonWidths) {Γ : List (Ty pqAtomicSig)}
    {t : Ty pqAtomicSig} (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) :
    (canonAuTruncC W c).queries (fun _ => 1) (fun _ => 0) = c.queries (fun _ => 1) (fun _ => 0) := by
  induction c with
  | ret _ | sample _ _ => rfl
  | query g e =>
      dsimp only [canonAuTruncC, mapQueryComp]
      have h0 : (canonAuthSigDdhQuery W g e).queries (fun _ => 1) (fun _ => 0) = 1 :=
        canonAuthSigDdhC_queries W (fun _ => rfl) (fun _ => rfl) (.query g e)
      rcases g with (pt | ft) | (m | ⟨⟩)
      · cases pt with
        | isCanonical => rfl
        | _ => simp [canonAuTruncQuery, canonKiTruncQuery, truncQ, Comp.queries, h0]
      · simp [canonAuTruncQuery, canonKiTruncQuery, Comp.queries, h0]
      · simp [canonAuTruncQuery, canonKiTruncQuery, truncQ, Comp.queries, h0]
      · rfl
  | bind c k ihc ihk =>
      unfold canonAuTruncC at ihc ihk ⊢
      simp only [mapQueryComp, Comp.queries, ihc, ihk]
  | ite _ c d ihc ihd | caseOpt _ c d ihc ihd | caseSum _ c d ihc ihd =>
      unfold canonAuTruncC at ihc ihd ⊢
      simp only [mapQueryComp, Comp.queries, ihc, ihd]
  | iter _ _ b ih | findM _ _ b ih | anyM _ _ b ih | mapM _ _ b ih
  | consumeFirstM _ _ b _ ih | foldM _ _ _ b ih =>
      unfold canonAuTruncC at ih ⊢
      simp only [mapQueryComp, Comp.queries, ih]

theorem canonAuTSig_init_nq_le (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w) (pk : Bytes) :
    IsQueryBoundP (wireEval (canonAuTSigR S b w hw).init (.cons pk .nil))
      (fun q => q.isRight = true) (pqCanonQFix S b (b.q_ro + b.q_roRoot)) := by
  rw [canonAuTSigR_init_eq S b w hw]
  exact canonAuSig_init_nq_le S b hw pk

theorem canonAuTSig_finish_nq_le (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w)
    (s : a1s2ShadowStTy.denote) (bv : Bool) :
    IsQueryBoundP (wireEval (canonAuTSigR S b w hw).finish (.cons s (.cons bv .nil)))
      (fun q => q.isRight = true) (pqCanonQFix S b (b.q_ro + b.q_roRoot)) := by
  rw [canonAuTSigR_finish_eq S b w hw]
  exact canonAuSig_finish_nq_le S b hw s bv

private theorem liftCs1_queries_local {a out : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps pqSigAndDdhIface [a] out)
    (argE : Expr pqAtomicOps Γ (embedTy a)) (wq : pqAuthSigAndDdhIface.Tag → ℕ) :
    (liftCs1 c argE).queries wq samplerZeroQueryWeight =
      (mapComp tlAuthSigDdh c).queries wq (fun _ => 0) := by
  have h := compRename_queries (I := pqAuthSigAndDdhIface) wq (fun _ => 0)
    (ξ := fun {_} => wk1 (Γ := Γ)) (mapComp tlAuthSigDdh c)
  simp only [liftCs1, Comp.queries, Computational.Proofs.SignalPqxdh.AtomicLift.samplerZeroQueryWeight_eq, h, Nat.zero_add]

private theorem liftGdhComp_sig_zero_local {Δ : List (Ty pqSig)} {out : Ty pqSig}
    (c : Comp pqxdhOps pqGapDhIface Δ out) :
    (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp c).queries
      _root_.SignalPqxdh.LegacyCosted.chalIfaceSigQueryWeight (fun _ => 0) = 0 := by
  induction c <;>
    simp_all [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp, Comp.queries]
  rename_i g _; rcases g with _ | ⟨⟩ <;> rfl

set_option linter.unusedSimpArgs false in
private theorem a1sSendCheckLegCH_sig_ddh (S : Setup) (F : AuthKindFuels) :
    (mapComp tlAuthSigDdh (a1sSendCheckLegCH S F)).queries
      authChalIfaceSigQueryWeight (fun _ => 0) = 0 ∧
    (mapComp tlAuthSigDdh (a1sSendCheckLegCH S F)).queries
      authChalIfaceDdhQueryWeight (fun _ => 0) = 0 := by
  have hs0 : (a1sSendCheckLegCH S F).queries
      _root_.SignalPqxdh.LegacyCosted.chalIfaceSigQueryWeight (fun _ => 0) = 0 := by
    simp [a1sSendCheckLegCH, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftBase,
      Comp.liftChal, _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.extractHC,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.honestPeerHC,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.findHonestHC,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.isAdvPowsC,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.isGameSpkHC,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.isGameOpkHC,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.caseOptV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.caseSumV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.findMV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.anyMV,
      Comp.iteC, Comp.letC, Comp.caseOptC, Comp.caseSumC, Comp.findBoundedM, Comp.anyBoundedM,
      Comp.queryPrim, Comp.queryPrimC, _root_.SignalPqxdh.LegacyCosted.chalIfaceSigQueryWeight,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.primW,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.primWS, Comp.queries]
  have hd0 : (a1sSendCheckLegCH S F).queries
      _root_.SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight (fun _ => 0) = 0 := by
    simp [a1sSendCheckLegCH, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftBase,
      Comp.liftChal, _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.extractHC,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.honestPeerHC,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.findHonestHC,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.isAdvPowsC,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.isGameSpkHC,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.isGameOpkHC,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.caseOptV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.caseSumV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.findMV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.anyMV,
      Comp.iteC, Comp.letC, Comp.caseOptC, Comp.caseSumC, Comp.findBoundedM, Comp.anyBoundedM,
      Comp.queryPrim, Comp.queryPrimC, _root_.SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.primW,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.primWS, Comp.queries]
  have hs := Computational.Proofs.SignalPqxdh.AtomicLift.mapComp_queries_le tlAuthSigDdh _ (fun _ => 0) _ Computational.Proofs.SignalPqxdh.AtomicLift.tlAuthSigDdh_sigW
    (a1sSendCheckLegCH S F)
  have hd := Computational.Proofs.SignalPqxdh.AtomicLift.mapComp_queries_le tlAuthSigDdh _ (fun _ => 0) _ Computational.Proofs.SignalPqxdh.AtomicLift.tlAuthSigDdh_ddhW
    (a1sSendCheckLegCH S F)
  exact ⟨by omega, by omega⟩

set_option linter.unusedSimpArgs false in
private theorem fgSend2ShadowCH_sig_ddh (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (mapComp tlAuthSigDdh
      (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp
        (fgSend2ShadowCH S F opk))).queries authChalIfaceSigQueryWeight (fun _ => 0) = 0 ∧
    (mapComp tlAuthSigDdh
      (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp
        (fgSend2ShadowCH S F opk))).queries authChalIfaceDdhQueryWeight (fun _ => 0) ≤
      5 * F.K_ro + 20 := by
  have hs0 := liftGdhComp_sig_zero_local (fgSend2ShadowCH S F opk)
  have hs := Computational.Proofs.SignalPqxdh.AtomicLift.mapComp_queries_le tlAuthSigDdh _ (fun _ => 0) _ Computational.Proofs.SignalPqxdh.AtomicLift.tlAuthSigDdh_sigW
    (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp (fgSend2ShadowCH S F opk))
  have hd0 : (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp
      (fgSend2ShadowCH S F opk)).queries
      _root_.SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight (fun _ => 0) ≤ 5 * F.K_ro + 20 := by
    cases opk <;>
    { simp [fgSend2ShadowCH, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp,
        Comp.liftChal, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftBase, patchWithShadowC,
        rootPatchWithShadowC, sampleRootPair64LegC,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.entryMatchesC,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.ddhEqOptC,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.ddhEqC,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.twoSideC,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.twoSideOptC,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.mkSecretPosC,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.mkPairPosC,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.findHonestHC,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.isGameSpkHC,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.isGameOpkHC,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.koskBundleOkPowsHC,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.resolveSigPkHC,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.lookupSpkSkC,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.isAdvPowsC,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.caseOptV,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.caseSumV,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.findMV,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.anyMV,
        Comp.iteC, Comp.letC, Comp.caseOptC, Comp.caseSumC, Comp.findBoundedM, Comp.anyBoundedM,
        Comp.sampleBytes32C, Comp.sampleDrKey96C, Comp.queryPrim, Comp.queryPrimC, Comp.queryChal,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Comp.queryDdh,
        _root_.SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.gdhChalW,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.gdhWS,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.primW,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.primWS, Comp.queries]
      omega }
  have hd := Computational.Proofs.SignalPqxdh.AtomicLift.mapComp_queries_le tlAuthSigDdh _ (fun _ => 0) _ Computational.Proofs.SignalPqxdh.AtomicLift.tlAuthSigDdh_ddhW
    (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp (fgSend2ShadowCH S F opk))
  exact ⟨by omega, by omega⟩

private theorem a1sArm_sendH_sig_ddh_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (a1sArm_sendH S F opk).queries authChalIfaceSigQueryWeight samplerZeroQueryWeight = 0 ∧
    (a1sArm_sendH S F opk).queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤
      5 * F.K_ro + 20 := by
  obtain ⟨hcs, hcd⟩ := a1sSendCheckLegCH_sig_ddh S F
  obtain ⟨hfs, hfd⟩ := fgSend2ShadowCH_sig_ddh S F opk
  have hDel : ∀ {Γ : List (Ty pqAtomicSig)} (stE : Expr pqAtomicOps Γ a1s2ShadowStTy)
      (core : Comp pqAtomicOps pqAuthSigAndDdhIface Γ
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.fgCoreOutTy) wq,
      (a1sDelegateCoreArm F stE core).queries wq samplerZeroQueryWeight =
        core.queries wq samplerZeroQueryWeight := by
    intro _ stE core wq; simp [a1sDelegateCoreArm, Comp.queries, compRename_queries]
  have hCore : ∀ {Γ : List (Ty pqAtomicSig)} paE simE sigBE auxE xE wq,
      (fgCoreArm_sendH (Γ := Γ) S F opk paE simE sigBE auxE xE).queries wq samplerZeroQueryWeight =
        (mapComp tlAuthSigDdh
          (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp
            (fgSend2ShadowCH S F opk))).queries wq (fun _ => 0) := by
    intro _ paE simE sigBE auxE xE wq
    unfold fgCoreArm_sendH
    simp only [Comp.queries, Nat.zero_add, Nat.add_zero]
    exact liftCs1_queries_local
      (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp (fgSend2ShadowCH S F opk))
      _ wq
  refine ⟨?_, ?_⟩
  · have h1 := fun {Γ} argE => (liftCs1_queries_local (Γ := Γ)
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH.a1sSendCheckLegCH S F)
      argE authChalIfaceSigQueryWeight).trans hcs
    have h2 := fun {Γ} stE paE simE sigBE auxE xE =>
      ((hDel (Γ := Γ) stE (fgCoreArm_sendH S F opk paE simE sigBE auxE xE)
        authChalIfaceSigQueryWeight).trans
        (hCore paE simE sigBE auxE xE authChalIfaceSigQueryWeight)).trans hfs
    unfold a1sArm_sendH
    simp only [Comp.queries, Nat.zero_max]
    exact Nat.add_eq_zero_iff.mpr ⟨h1 _, h2 _ _ _ _ _ _⟩
  · have h1 := fun {Γ} argE => (liftCs1_queries_local (Γ := Γ)
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH.a1sSendCheckLegCH S F)
      argE authChalIfaceDdhQueryWeight).trans hcd
    have h2 := fun {Γ} stE paE simE sigBE auxE xE =>
      (le_of_eq ((hDel (Γ := Γ) stE (fgCoreArm_sendH S F opk paE simE sigBE auxE xE)
        authChalIfaceDdhQueryWeight).trans
        (hCore paE simE sigBE auxE xE authChalIfaceDdhQueryWeight))).trans hfd
    unfold a1sArm_sendH
    simp only [Comp.queries, Nat.zero_max]
    exact (Nat.add_le_add (le_of_eq (h1 _)) (h2 _ _ _ _ _ _)).trans (by omega)

private theorem liftGdh1_queries_local {a out : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps pqGapDhIface [a] out)
    (argE : Expr pqAtomicOps Γ (embedTy a)) (wq : pqAuthSigAndDdhIface.Tag → ℕ) :
    (liftGdh1 c argE).queries wq samplerZeroQueryWeight =
      (mapComp tlAuthSigDdh
        (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp c)).queries
        wq (fun _ => 0) :=
  liftCs1_queries_local
    (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp c) argE wq

private theorem a1sWrapNonSendArm_queries_eq_local (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    (stE : Expr pqAtomicOps Γ a1s2ShadowStTy)
    (core : Comp pqAtomicOps pqAuthSigAndDdhIface Γ
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.fgCoreOutTy)
    (wq : pqAuthSigAndDdhIface.Tag → ℕ) :
    (a1sWrapNonSendArm F stE core).queries wq samplerZeroQueryWeight =
      core.queries wq samplerZeroQueryWeight := by
  simp [a1sWrapNonSendArm, a1sDelegateCoreArm, Comp.queries, compRename_queries]

set_option linter.unusedSimpArgs false in
private theorem a1sArm_genSPKH_queries_le (F : AuthKindFuels) :
    (a1sArm_genSPKH F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 4 ∧
    (a1sArm_genSPKH F).queries authChalIfaceSigQueryWeight samplerZeroQueryWeight ≤ 2 ∧
    (a1sArm_genSPKH F).queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight = 0 := by
  have hcore : ∀ (wq : pqAuthSigAndDdhIface.Tag → ℕ),
      (a1sArm_genSPKH F).queries wq samplerZeroQueryWeight =
      (mapComp tlAuthSigDdh
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH.a1gGenSpk2LegCH F)).queries
        wq (fun _ => 0) := fun wq => by
    unfold a1sArm_genSPKH
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH.fgCoreArm_genSPKH
    rw [a1sWrapNonSendArm_queries_eq_local]
    simp only [Comp.queries, Nat.zero_add, Nat.add_zero]
    exact liftCs1_queries_local _ _ wq
  have hp0 :
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH.a1gGenSpk2LegCH F).queries
        _root_.SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight (fun _ => 0) ≤ 4 := by
    simp [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH.a1gGenSpk2LegCH,
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH.a1gGenSpk2CH,
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH.fgGenSpk2CH,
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
  have hs0 :
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH.a1gGenSpk2LegCH F).queries
        _root_.SignalPqxdh.LegacyCosted.chalIfaceSigQueryWeight (fun _ => 0) ≤ 2 := by
    simp [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH.a1gGenSpk2LegCH,
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH.a1gGenSpk2CH,
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH.fgGenSpk2CH,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.sigChalQ_dsl,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp,
      Comp.liftChal,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.caseOptV,
      Comp.iteC, Comp.letC, Comp.caseOptC, Comp.queryPrim, Comp.queryPrimC, Comp.queryChal,
      Comp.sampleBytes32, Comp.sampleBytes32C, Comp.sampleRandom64C,
      _root_.SignalPqxdh.LegacyCosted.chalIfaceSigQueryWeight,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.primW,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.primWS,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.gdhWS,
      Comp.queries]
  have hd0 :
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH.a1gGenSpk2LegCH F).queries
        _root_.SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight (fun _ => 0) = 0 := by
    simp [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH.a1gGenSpk2LegCH,
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH.a1gGenSpk2CH,
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH.fgGenSpk2CH,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.sigChalQ_dsl,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp,
      Comp.liftChal,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.caseOptV,
      Comp.iteC, Comp.letC, Comp.caseOptC, Comp.queryPrim, Comp.queryPrimC, Comp.queryChal,
      Comp.sampleBytes32, Comp.sampleBytes32C, Comp.sampleRandom64C,
      _root_.SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.primW,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.primWS,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.gdhWS,
      Comp.queries]
  have hp := Computational.Proofs.SignalPqxdh.AtomicLift.mapComp_queries_le
    tlAuthSigDdh _ (fun _ => 0) _
    Computational.Proofs.SignalPqxdh.AtomicLift.tlAuthSigDdh_primW
    (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH.a1gGenSpk2LegCH F)
  have hs := Computational.Proofs.SignalPqxdh.AtomicLift.mapComp_queries_le
    tlAuthSigDdh _ (fun _ => 0) _
    Computational.Proofs.SignalPqxdh.AtomicLift.tlAuthSigDdh_sigW
    (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH.a1gGenSpk2LegCH F)
  have hd := Computational.Proofs.SignalPqxdh.AtomicLift.mapComp_queries_le
    tlAuthSigDdh _ (fun _ => 0) _
    Computational.Proofs.SignalPqxdh.AtomicLift.tlAuthSigDdh_ddhW
    (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH.a1gGenSpk2LegCH F)
  have hcp := hcore authChalIfacePrimQueryWeight
  have hcs := hcore authChalIfaceSigQueryWeight
  have hcd := hcore authChalIfaceDdhQueryWeight
  exact ⟨(le_of_eq hcp).trans (hp.trans hp0), (le_of_eq hcs).trans (hs.trans hs0),
    Nat.eq_zero_of_le_zero ((le_of_eq hcd).trans (hd.trans (le_of_eq hd0)))⟩

set_option linter.unusedSimpArgs false in
private theorem a1sArm_roRootQueryH_sig_ddh_le (F : AuthKindFuels) :
    (a1sArm_roRootQueryH F).queries authChalIfaceSigQueryWeight samplerZeroQueryWeight = 0 ∧
    (a1sArm_roRootQueryH F).queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ F.K_on := by
  let RoRootTup0Ty : Ty pqAtomicSig :=
    .prod (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.fgSimTy)
      (.prod .nat (.prod Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.fgAuthShadowAuxTy
        (.prod (.prod (PB 32) (PB 32))
          (.prod (_root_.ReductionDsl.B 32) (_root_.ReductionDsl.B 32)))))
  let PosTy : Ty pqAtomicSig := embedTy _root_.SignalPqxdh.Security.ReductionDsl.fgPosTy
  let RootValTy : Ty pqAtomicSig := .prod (.prod (PB 32) (PB 32)) .nat
  let ResTy : Ty pqAtomicSig :=
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlSearchResTy RootValTy
  let Γ0 : List (Ty pqAtomicSig) := [.prod (PB 32) (PB 32), a1s2ShadowStTy,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authQueryAtomicTy]
  let mkPosLeg : Comp pqxdhOps pqGapDhIface [_root_.SignalPqxdh.LegacyCosted.B 32]
      _root_.SignalPqxdh.Security.ReductionDsl.fgPosTy :=
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.mkSecretPosC (.var .vz)
  have hPosS : ∀ argE, (liftGdh1 (Γ := RoRootTup0Ty :: Γ0) mkPosLeg argE).queries
      authChalIfaceSigQueryWeight samplerZeroQueryWeight = 0 := fun argE => by
    have hq := liftGdh1_queries_local (Γ := RoRootTup0Ty :: Γ0) mkPosLeg argE authChalIfaceSigQueryWeight
    have h0 := liftGdhComp_sig_zero_local mkPosLeg
    have h1 := Computational.Proofs.SignalPqxdh.AtomicLift.mapComp_queries_le
      tlAuthSigDdh _ (fun _ => 0) _
      Computational.Proofs.SignalPqxdh.AtomicLift.tlAuthSigDdh_sigW
      (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp mkPosLeg)
    exact Nat.eq_zero_of_le_zero ((le_of_eq hq).trans (h1.trans (le_of_eq h0)))
  have hPosD : ∀ argE, (liftGdh1 (Γ := RoRootTup0Ty :: Γ0) mkPosLeg argE).queries
      authChalIfaceDdhQueryWeight samplerZeroQueryWeight = 0 := fun argE => by
    have hq := liftGdh1_queries_local (Γ := RoRootTup0Ty :: Γ0) mkPosLeg argE authChalIfaceDdhQueryWeight
    have h0 : (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp mkPosLeg).queries
        _root_.SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight (fun _ => 0) = 0 := by
      simp [mkPosLeg, _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.mkSecretPosC,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV,
        Comp.letC, Comp.queryPrimC, _root_.SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.gdhChalW,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.gdhWS, Comp.queries]
    have h1 := Computational.Proofs.SignalPqxdh.AtomicLift.mapComp_queries_le
      tlAuthSigDdh _ (fun _ => 0) _
      Computational.Proofs.SignalPqxdh.AtomicLift.tlAuthSigDdh_ddhW
      (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp mkPosLeg)
    exact Nat.eq_zero_of_le_zero ((le_of_eq hq).trans (h1.trans (le_of_eq h0)))
  have hScanS : ∀ argE, (liftGdh1 (Γ := ResTy :: PosTy :: RoRootTup0Ty :: Γ0)
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.rootSessScanC F.K_on) argE).queries
      authChalIfaceSigQueryWeight samplerZeroQueryWeight = 0 := fun argE => by
    have hq := liftGdh1_queries_local (Γ := ResTy :: PosTy :: RoRootTup0Ty :: Γ0)
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.rootSessScanC F.K_on)
      argE authChalIfaceSigQueryWeight
    have h0 := liftGdhComp_sig_zero_local
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.rootSessScanC F.K_on)
    have h1 := Computational.Proofs.SignalPqxdh.AtomicLift.mapComp_queries_le
      tlAuthSigDdh _ (fun _ => 0) _
      Computational.Proofs.SignalPqxdh.AtomicLift.tlAuthSigDdh_sigW
      (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.rootSessScanC F.K_on))
    exact Nat.eq_zero_of_le_zero ((le_of_eq hq).trans (h1.trans (le_of_eq h0)))
  have hScanD : ∀ argE, (liftGdh1 (Γ := ResTy :: PosTy :: RoRootTup0Ty :: Γ0)
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.rootSessScanC F.K_on) argE).queries
      authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ F.K_on := fun argE => by
    have hq := liftGdh1_queries_local (Γ := ResTy :: PosTy :: RoRootTup0Ty :: Γ0)
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.rootSessScanC F.K_on)
      argE authChalIfaceDdhQueryWeight
    have h0 : (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.rootSessScanC F.K_on)).queries
        _root_.SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight (fun _ => 0) ≤ F.K_on := by
      simp [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.rootSessScanC,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.ddhEqC,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.caseSumV,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.findMV,
        Comp.iteC, Comp.letC, Comp.caseSumC, Comp.findBoundedM,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Comp.queryDdh, Comp.queryChal,
        _root_.SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.gdhChalW,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.gdhWS, Comp.queries]
    have h1 := Computational.Proofs.SignalPqxdh.AtomicLift.mapComp_queries_le
      tlAuthSigDdh _ (fun _ => 0) _
      Computational.Proofs.SignalPqxdh.AtomicLift.tlAuthSigDdh_ddhW
      (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.rootSessScanC F.K_on))
    exact (le_of_eq hq).trans (h1.trans h0)
  have hSamp : ∀ (wq : pqAuthSigAndDdhIface.Tag → ℕ),
      (liftGdh0
        (Γ := embedTy
          (.opt Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.seqRootEntryTy) ::
          ResTy :: PosTy :: RoRootTup0Ty :: Γ0)
        sampleRootPair64LegC).queries
        wq samplerZeroQueryWeight = 0 := fun wq => by
    have h0 := compRename_queries (I := pqAuthSigAndDdhIface) wq (fun _ => 0)
      (ξ := fun {_} => Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.wk0
        (Γ := embedTy
          (.opt Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.seqRootEntryTy) ::
          ResTy :: PosTy :: RoRootTup0Ty :: Γ0))
      (mapComp tlAuthSigDdh
        (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp sampleRootPair64LegC))
    simp only [liftGdh0,
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.liftCs0,
      Computational.Proofs.SignalPqxdh.AtomicLift.samplerZeroQueryWeight_eq, h0]
    simp [sampleRootPair64LegC,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV, Comp.sampleBytes32C,
      mapComp,
      Computational.Proofs.SignalPqxdh.AtomicLift.mapSampCast, Comp.queries]
    exact ⟨rfl, rfl⟩
  have hSampS := hSamp authChalIfaceSigQueryWeight
  have hSampD := hSamp authChalIfaceDdhQueryWeight
  have hSS := fun tblE keyE =>
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableCost.avlSearchPair32C_queries
      (I := pqAuthSigAndDdhIface) authChalIfaceSigQueryWeight samplerZeroQueryWeight F.K_cap
      (Γ := PosTy :: RoRootTup0Ty :: Γ0) (V := RootValTy) tblE keyE
  have hSD0 := fun tblE keyE =>
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableCost.avlSearchPair32C_queries
      (I := pqAuthSigAndDdhIface) authChalIfaceDdhQueryWeight samplerZeroQueryWeight F.K_cap
      (Γ := PosTy :: RoRootTup0Ty :: Γ0) (V := RootValTy) tblE keyE
  have hIS := fun tblE pathE keyE valE =>
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableCost.avlInsertAtPathC_queries
      (I := pqAuthSigAndDdhIface) authChalIfaceSigQueryWeight samplerZeroQueryWeight F.K_cap
      (Γ := .prod (PB 32) (PB 32) :: embedTy
        (.opt Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.seqRootEntryTy) ::
        ResTy :: PosTy :: RoRootTup0Ty :: Γ0)
      (K := .prod (_root_.ReductionDsl.B 32) (_root_.ReductionDsl.B 32)) (V := RootValTy)
      tblE pathE keyE valE
  have hID := fun tblE pathE keyE valE =>
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableCost.avlInsertAtPathC_queries
      (I := pqAuthSigAndDdhIface) authChalIfaceDdhQueryWeight samplerZeroQueryWeight F.K_cap
      (Γ := .prod (PB 32) (PB 32) :: embedTy
        (.opt Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.seqRootEntryTy) ::
        ResTy :: PosTy :: RoRootTup0Ty :: Γ0)
      (K := .prod (_root_.ReductionDsl.B 32) (_root_.ReductionDsl.B 32)) (V := RootValTy)
      tblE pathE keyE valE
  unfold a1sArm_roRootQueryH
  refine ⟨?_, ?_⟩
  · refine (a1sWrapNonSendArm_queries_eq_local F _ _ authChalIfaceSigQueryWeight).trans ?_
    unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH.fgCoreArm_roRootQueryH
    simp only [Comp.queries, hSS, hScanS, hSampS, hIS, Nat.max_zero, Nat.zero_add, Nat.add_zero]
    exact hPosS _
  · refine (le_of_eq (a1sWrapNonSendArm_queries_eq_local F _ _ authChalIfaceDdhQueryWeight)).trans ?_
    unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH.fgCoreArm_roRootQueryH
    have hPD := hPosD (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.aop
      (.pbytesTakeK 32 32) (.snd (.fst (.snd (.snd (.snd .v0))))))
    dsimp only [mkPosLeg] at hPD
    have hSD := hScanD (.pair (.pair
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.aop
        (.pbytesTakeK 32 32) (.fst (.fst (.snd (.snd (.snd .v2)))))) .v1)
      (.pair (.caseOpt (.fst .v0) (.nat 0) (.add (.snd .v0) (.nat 1)))
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.auxFgRootSessE
          (.fst (.snd (.snd .v2))))))
    simp only [Comp.queries, hPD, hSD0, hSampD, hID, Nat.max_zero, Nat.zero_add, Nat.add_zero]
    exact hSD

private def authChalUnitWeight : AuthPTag ⊕ PNat ⊕ Unit → ℕ := fun _ => 1

private theorem reSampC_queries_unit {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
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
      dsimp only [reSampC, Comp.queries]; rw [reSampC_queries_unit f b]
  | _, _, .findM _ _ p => by
      dsimp only [reSampC, Comp.queries]; rw [reSampC_queries_unit f p]
  | _, _, .anyM _ _ p => by
      dsimp only [reSampC, Comp.queries]; rw [reSampC_queries_unit f p]
  | _, _, .mapM _ _ g => by
      dsimp only [reSampC, Comp.queries]; rw [reSampC_queries_unit f g]
  | _, _, .consumeFirstM _ _ p _ => by
      dsimp only [reSampC, Comp.queries]; rw [reSampC_queries_unit f p]
  | _, _, .foldM _ _ _ g => by
      dsimp only [reSampC, Comp.queries]; rw [reSampC_queries_unit f g]

private theorem pqAuthSigDdh_queries_unit_le {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) :
    c.queries authChalUnitWeight samplerZeroQueryWeight ≤
      c.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight +
      c.queries authChalIfaceSigQueryWeight samplerZeroQueryWeight +
      c.queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight := by
  induction c with
  | ret _ | sample _ _ => simp [Comp.queries, samplerZeroQueryWeight]
  | query g _ =>
      rcases g with _ | (_ | ⟨⟩) <;>
        simp [Comp.queries, authChalUnitWeight, authChalIfacePrimQueryWeight,
          authChalIfaceSigQueryWeight, authChalIfaceDdhQueryWeight]
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      dsimp only [Comp.queries]; omega
  | iter K _ body ih | findM K _ body ih | anyM K _ body ih | mapM K _ body ih
  | consumeFirstM K _ body _ ih | foldM K _ _ body ih =>
      dsimp only [Comp.queries]
      calc K * body.queries authChalUnitWeight samplerZeroQueryWeight
          ≤ K * (body.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight +
              body.queries authChalIfaceSigQueryWeight samplerZeroQueryWeight +
              body.queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight) :=
            Nat.mul_le_mul_left K ih
        _ = K * body.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight +
              K * body.queries authChalIfaceSigQueryWeight samplerZeroQueryWeight +
              K * body.queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight := by ring

/-- Unconditional per-kind `.isRight` query-count bound (`≤ pqCanonQKind`) on
`(canonAuTSigR S b w hw).handle` for every `t : AuthQuery S`. -/
theorem canonAuTSig_handle_nq_le (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w)
    (s : a1s2ShadowStTy.denote) (t : AuthQuery S) (kk : Fin 2)
    (hkk : authQueryKind t = kk.val) :
    IsQueryBoundP
      (wireEval (canonAuTSigR S b w hw).handle (.cons s (.cons ((authCodec S).qenc t) .nil)))
      (fun q => q.isRight = true)
      (pqCanonQKind S b (b.q_ro + b.q_roRoot) kk) := by
  let f := pqBaseSampFn w hw
  let F := AuthKindFuels.ofBudget S b
  have hKOn : F.K_on = min b.q_on b.q_total := AuthKindFuels.K_on_eq_M_on S b
  have hMdh : min F.K_on S.N_dh = min (min b.q_on b.q_total) S.N_dh :=
    AuthKindFuels.min_K_on_N_dh S b
  have hKRo : F.K_ro ≤ min (b.q_ro + b.q_roRoot) b.q_total + min b.q_on b.q_total :=
    Nat.min_le_right _ _
  have hArm0 : ∀ {Γ : List (Ty pqAtomicSig)}
      (arm : Comp pqAtomicOps pqAuthSigAndDdhIface Γ (.prod (authCodec S).R a1s2ShadowStTy)),
      arm.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 176 + 32 * min F.K_on S.N_dh →
      arm.queries authChalIfaceSigQueryWeight samplerZeroQueryWeight ≤ 2 →
      arm.queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ 5 * F.K_ro + 20 →
      arm.queries (fun _ => 1) (fun _ => 0) ≤ pqCanonQKind S b (b.q_ro + b.q_roRoot) 0 := by
    intro _ arm hp hs hd
    have h0 : (fun _ : pqAuthSigAndDdhIface.smp.Samp => 0) = samplerZeroQueryWeight :=
      Computational.Proofs.SignalPqxdh.AtomicLift.samplerZeroQueryWeight_eq.symm
    have hu : (fun _ : pqAuthSigAndDdhIface.Tag => 1) = authChalUnitWeight := rfl
    rw [h0, hu]
    refine (pqAuthSigDdh_queries_unit_le arm).trans ?_
    dsimp only [pqCanonQKind, Matrix.cons_val_zero]; omega
  have hArm1 : ∀ {Γ : List (Ty pqAtomicSig)}
      (arm : Comp pqAtomicOps pqAuthSigAndDdhIface Γ (.prod (authCodec S).R a1s2ShadowStTy)),
      arm.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 4 →
      arm.queries authChalIfaceSigQueryWeight samplerZeroQueryWeight = 0 →
      arm.queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ 4 * F.K_on →
      arm.queries (fun _ => 1) (fun _ => 0) ≤ pqCanonQKind S b (b.q_ro + b.q_roRoot) 1 := by
    intro _ arm hp hs hd
    have h0 : (fun _ : pqAuthSigAndDdhIface.smp.Samp => 0) = samplerZeroQueryWeight :=
      Computational.Proofs.SignalPqxdh.AtomicLift.samplerZeroQueryWeight_eq.symm
    have hu : (fun _ : pqAuthSigAndDdhIface.Tag => 1) = authChalUnitWeight := rfl
    rw [h0, hu]
    refine (pqAuthSigDdh_queries_unit_le arm).trans ?_
    dsimp only [pqCanonQKind, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons]; omega
  have hEvalArm : ∀ {Γ : List (Ty pqAtomicSig)} {rTy : Ty pqAtomicSig}
      (arm : Comp pqAtomicOps pqAuthSigAndDdhIface Γ rTy)
      (ρ : Env Γ) {M : ℕ},
      arm.queries (fun _ => 1) (fun _ => 0) ≤ M →
      IsQueryBoundP (wireEval (reSampC f (CanonComp.mapQueryComp
        (fun {Γ'} g e => canonAuTruncQuery tightWidths g e) arm)) ρ)
        (fun q => q.isRight = true) M := by
    intro _ _ arm ρ M hle
    refine (wireEval_isRight_queryBound (fun _ => 1) (fun _ => 0) (fun _ => le_rfl) _ ρ).mono ?_
    change (reSampC f (canonAuTruncC tightWidths arm)).queries (fun _ => 1) (fun _ => 0) ≤ M
    rw [reSampC_queries_unit, canonKiTruncC_queries_unit]
    exact hle
  dsimp only [canonAuTSigR, reSampR, canonAuTruncR, mapQueryRed, clampIn1, a1s2KindProgH]
  cases t with
  | initPrin u =>
      fin_cases kk
      · dsimp only [a1s2KindHandleH, dispatchAuthQ, CanonComp.mapQueryComp, authCodec,
          _root_.SignalPqxdh.Costed.authQenc, reSampC, wireEval, Expr.eval, Env.get, Expr.v0, Expr.v1]
        exact hEvalArm _ _ (hArm0 (a1sArm_initPrin F)
          ((Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn.a1sArm_initPrin_prim_le S F).trans (by omega))
          (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn.a1sArm_initPrin_sig_le F)
          ((Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn.a1sArm_initPrin_ddh_le F).trans (by omega)))
      · simp [authQueryKind] at hkk
  | corruptIK u =>
      fin_cases kk
      · dsimp only [a1s2KindHandleH, dispatchAuthQ, CanonComp.mapQueryComp, authCodec,
          _root_.SignalPqxdh.Costed.authQenc, reSampC, wireEval, Expr.eval, Env.get, Expr.v0, Expr.v1]
        refine hEvalArm _ _ ?_; rw [compRename_queries]
        exact hArm0 (a1sArm_corrupt F)
          ((Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn.a1sArm_corrupt_prim_le S F).trans (by omega))
          (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn.a1sArm_corrupt_sig_le F)
          ((Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn.a1sArm_corrupt_ddh_le F).trans (by omega))
      · simp [authQueryKind] at hkk
  | genSPK u j =>
      fin_cases kk
      · dsimp only [a1s2KindHandleH, dispatchAuthQ, CanonComp.mapQueryComp, authCodec,
          _root_.SignalPqxdh.Costed.authQenc, reSampC, wireEval, Expr.eval, Env.get, Expr.v0, Expr.v1]
        refine hEvalArm _ _ ?_; rw [compRename_queries]
        obtain ⟨hp3, hs3, hd3⟩ := a1sArm_genSPKH_queries_le F
        exact hArm0 (a1sArm_genSPKH F)
          (hp3.trans (by omega))
          hs3
          (Nat.le_trans (le_of_eq hd3) (Nat.zero_le _))
      · simp [authQueryKind] at hkk
  | genOPK u j o =>
      fin_cases kk
      · dsimp only [a1s2KindHandleH, dispatchAuthQ, CanonComp.mapQueryComp, authCodec,
          _root_.SignalPqxdh.Costed.authQenc, reSampC, wireEval, Expr.eval, Env.get, Expr.v0, Expr.v1]
        refine hEvalArm _ _ ?_; rw [compRename_queries]
        exact hArm0 (a1sArm_genOPK F)
          ((Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn.a1sArm_genOPK_prim_le S F).trans (by omega))
          (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn.a1sArm_genOPK_sig_le F)
          ((Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn.a1sArm_genOPK_ddh_le F).trans (by omega))
      · simp [authQueryKind] at hkk
  | sendOPK u i bnd m0 m1 =>
      fin_cases kk
      · dsimp only [a1s2KindHandleH, dispatchAuthQ, CanonComp.mapQueryComp, authCodec,
          _root_.SignalPqxdh.Costed.authQenc, reSampC, wireEval, Expr.eval, Env.get, Expr.v0, Expr.v1]
        refine hEvalArm _ _ ?_; rw [compRename_queries]
        obtain ⟨hs, hd⟩ := a1sArm_sendH_sig_ddh_le S F true
        exact hArm0 (a1sArm_sendH S F true)
          (Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhBoundsH.a1sArm_sendH_prim_le S F true)
          (Nat.le_trans (le_of_eq hs) (Nat.zero_le 2)) hd
      · simp [authQueryKind] at hkk
  | sendNoOPK u i bnd m0 m1 =>
      fin_cases kk
      · dsimp only [a1s2KindHandleH, dispatchAuthQ, CanonComp.mapQueryComp, authCodec,
          _root_.SignalPqxdh.Costed.authQenc, reSampC, wireEval, Expr.eval, Env.get, Expr.v0, Expr.v1]
        refine hEvalArm _ _ ?_; rw [compRename_queries]
        obtain ⟨hs, hd⟩ := a1sArm_sendH_sig_ddh_le S F false
        exact hArm0 (a1sArm_sendH S F false)
          (Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhBoundsH.a1sArm_sendH_prim_le S F false)
          (Nat.le_trans (le_of_eq hs) (Nat.zero_le 2)) hd
      · simp [authQueryKind] at hkk
  | recvOPK k j o msg =>
      fin_cases kk
      · dsimp only [a1s2KindHandleH, dispatchAuthQ, CanonComp.mapQueryComp, authCodec,
          _root_.SignalPqxdh.Costed.authQenc, reSampC, wireEval, Expr.eval, Env.get, Expr.v0, Expr.v1]
        refine hEvalArm _ _ ?_; rw [compRename_queries]
        exact hArm0 (a1sArm_recv S F true)
          ((Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn.a1sArm_recv_prim_le S F true).trans (by omega))
          (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn.a1sArm_recv_sig_le S F true)
          ((Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn.a1sArm_recv_ddh_le S F true).trans (by omega))
      · simp [authQueryKind] at hkk
  | recvNoOPK k j l msg =>
      fin_cases kk
      · dsimp only [a1s2KindHandleH, dispatchAuthQ, CanonComp.mapQueryComp, authCodec,
          _root_.SignalPqxdh.Costed.authQenc, reSampC, wireEval, Expr.eval, Env.get, Expr.v0, Expr.v1]
        refine hEvalArm _ _ ?_; rw [compRename_queries]
        exact hArm0 (a1sArm_recv S F false)
          ((Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn.a1sArm_recv_prim_le S F false).trans (by omega))
          (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn.a1sArm_recv_sig_le S F false)
          ((Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn.a1sArm_recv_ddh_le S F false).trans (by omega))
      · simp [authQueryKind] at hkk
  | roQuery sec =>
      fin_cases kk
      · simp [authQueryKind] at hkk
      · dsimp only [a1s2KindHandleH, dispatchAuthQ, CanonComp.mapQueryComp, authCodec,
          _root_.SignalPqxdh.Costed.authQenc, reSampC, wireEval, Expr.eval, Env.get, Expr.v0, Expr.v1]
        refine hEvalArm _ _ ?_; rw [compRename_queries]
        exact hArm1 (a1sArm_roQuery F)
          (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostRo.a1sArm_roQuery_prim_le F)
          (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostRo.a1sArm_roQuery_sig_eq F)
          (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostRo.a1sArm_roQuery_ddh_le F)
  | roRootQuery rk dh =>
      fin_cases kk
      · simp [authQueryKind] at hkk
      · dsimp only [a1s2KindHandleH, dispatchAuthQ, CanonComp.mapQueryComp, authCodec,
          _root_.SignalPqxdh.Costed.authQenc, reSampC, wireEval, Expr.eval, Env.get, Expr.v0, Expr.v1]
        refine hEvalArm _ _ ?_; rw [compRename_queries]
        obtain ⟨hs10, hd10⟩ := a1sArm_roRootQueryH_sig_ddh_le F
        exact hArm1 (a1sArm_roRootQueryH F)
          ((Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhBoundsH.a1sArm_roRootQueryH_prim_le F).trans (by omega))
          hs10
          (hd10.trans (by omega))
  | revealDhSecrets =>
      fin_cases kk
      · dsimp only [a1s2KindHandleH, dispatchAuthQ, CanonComp.mapQueryComp, authCodec,
          _root_.SignalPqxdh.Costed.authQenc, reSampC, wireEval, Expr.eval, Env.get, Expr.v0, Expr.v1]
        refine hEvalArm _ _ ?_; rw [compRename_queries]
        exact hArm0 (a1sArm_revealDh F)
          ((Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn.a1sArm_revealDh_prim_le S F).trans (by omega))
          (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn.a1sArm_revealDh_sig_le F)
          ((Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn.a1sArm_revealDh_ddh_le F).trans (by omega))
      · simp [authQueryKind] at hkk
  | registerKey sk =>
      fin_cases kk
      · dsimp only [a1s2KindHandleH, dispatchAuthQ, CanonComp.mapQueryComp, authCodec,
          _root_.SignalPqxdh.Costed.authQenc, reSampC, wireEval, Expr.eval, Env.get, Expr.v0, Expr.v1]
        refine hEvalArm _ _ ?_; rw [compRename_queries]
        exact hArm0 (a1sArm_registerKey F)
          ((Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn.a1sArm_registerKey_prim_le S F).trans (by omega))
          (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn.a1sArm_registerKey_sig_le F)
          ((Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn.a1sArm_registerKey_ddh_le F).trans (by omega))
      · simp [authQueryKind] at hkk

/-! ### `gsupp` Transfer & `NoDhSecretsAuth` on `(canonAuTSigR S b w hw).handle` -/

/-- `gsupp` subset transfer across `reSampC f (canonAuTruncC W c)` on all of
`pqAuthSigAndDdhIface` under any `capG` with `capG (canonAuthSigDdhTag W g) ≤ capG g`. -/
theorem gsupp_canonAuTruncReSamp_subset (f : SampFn pqAuthSigAndDdhIface)
    (hfs : ∀ s x, support (f s x) ⊆ support (pqAuthSigAndDdhIface.smp.samp s x))
    (W : CanonWidths) (capG : pqAuthSigAndDdhIface.Tag → ℕ)
    (hCap : ∀ g, capG (canonAuthSigDdhTag W g) ≤ capG g)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) (hR : QueriesIn (AuthSigDdhTagInRange W) c)
    (ρ : Env Γ) :
    gsupp (reSampI pqAuthSigAndDdhIface f)
        (nativeAnsAG (CanonComp.ansBridgeReSamp pqAuthSigDdhAnsBridge f) capG)
        (wireEval (reSampC f (canonAuTruncC W c)) ρ) ⊆
      gsupp pqAuthSigAndDdhIface (nativeAnsAG pqAuthSigDdhAnsBridge capG) (wireEval c ρ) :=
  AuthGdhDynXArms.gsupp_canonKiTruncReSamp_authG W capG f hfs hCap c hR ρ

private theorem containsDh_a1s2ShadowStTy : containsDhSecretsB a1s2ShadowStTy = false := by
  decide

private theorem containsDh_authQT (S : Setup) : containsDhSecretsB (authCodec S).Q = false := by
  dsimp only [authCodec]
  decide

private theorem containsDh_pqAuthSigDdh_smp :
    ∀ s, containsDhSecretsB (pqAuthSigAndDdhIface.smp.sTy s) = false := by
  intro s; cases s <;> rfl

private theorem containsDh_pqAuthSigDdh_cod :
    ∀ g, containsDhSecretsB (pqAuthSigAndDdhIface.cod g) = false := by
  rintro (t | (_ | ⟨⟩))
  · rcases t with pt | ft
    · cases pt <;> rfl
    · cases ft <;> rfl
  · rfl
  · rfl

/-- Unconditional `NoDhSecretsAuth` on every guarded-support response of
`(canonAuTSigR S b w hw).handle` under any `capG` monotone across `canonAuthSigDdhTag tightWidths`. -/
theorem canonAuTSig_handle_noDhSecrets (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w)
    (capG : pqAuthSigAndDdhIface.Tag → ℕ)
    (hCap : ∀ g, capG (canonAuthSigDdhTag tightWidths g) ≤ capG g)
    (s : a1s2ShadowStTy.denote) (q : (authCodec S).Q.denote) :
    ∀ v ∈ gsupp (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw))
      (nativeAnsAG (CanonComp.ansBridgeReSamp pqAuthSigDdhAnsBridge (pqBaseSampFn w hw)) capG)
      (wireEval (canonAuTSigR S b w hw).handle (.cons s (.cons q .nil))),
      NoDhSecretsAuth v.1 := by
  let f := pqBaseSampFn w hw
  have hfs : ∀ sm x, support (f sm x) ⊆ support (pqAuthSigAndDdhIface.smp.samp sm x) := by
    intro sm x; rw [support_eq_of_evalDistEq (pqBaseSampFn_deq w hw sm x)]
  have hEnv : EnvAvoidsDh (.cons s (.cons q .nil)) :=
    ⟨avoidsDhSecrets_of_not_contains _ containsDh_a1s2ShadowStTy s,
     avoidsDhSecrets_of_not_contains _ (containsDh_authQT S) q, trivial⟩
  intro v hv
  have hv0 := gsupp_canonAuTruncReSamp_subset f hfs tightWidths capG hCap
    (a1s2KindProgH S b).handle (a1s2H_inRange S b).handle (.cons s (.cons q .nil)) hv
  have hav := compNoDhB_sound containsDh_pqAuthSigDdh_smp containsDh_pqAuthSigDdh_cod
    (nativeAnsAG pqAuthSigDdhAnsBridge capG) (a1s2KindProgH S b).handle
    (.cons s (.cons q .nil)) hEnv (a1s2H_noDh_handle S b) v hv0
  exact noDhSecretsAuth_of_avoidsDh v.1 hav.2.1

/-! ### `exactX` Bounds on `canonAuTSigR.init` & `canonAuTSigR.finish` + `dynX` Bridge -/

private theorem pqAuthEMF_opX_eq_pqEMF (w : ℕ) (hw : 64 ≤ w) {o : AtomicPureOp}
    (ho : pqMFOpB o = true) (x : (pqAtomicOps.dom o).denote) :
    (pqAuthEMF w).opX o x = (pqEMF w).opX o x := by
  have hc : pqMFTbl w o ≠ none := pqMFOpB_covers w hw o ho
  cases hm : pqMFTbl w o with
  | none => exact absurd hm hc
  | some io =>
      have hAuth : pqAuthMFTbl w o = some io := by simp [pqAuthMFTbl, InlineTbl.orElse, hm]
      unfold pqAuthEMF pqEMF inlineE
      simp [withInlineE, hm, hAuth]

private theorem pqAuthEMF_exprExtra_eq_pqEMF (w : ℕ) (hw : 64 ≤ w) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ t) (ρ : Env Γ),
      ExprOps (fun o => kiLitOpB o = true) e →
      exprExtra (pqAuthEMF w) e ρ = exprExtra (pqEMF w) e ρ
  | _, _, .var _, _, _ | _, _, .unit, _, _ | _, _, .bool _, _, _ | _, _, .nat _, _, _
  | _, _, .none, _, _ | _, _, .nil, _, _ => rfl
  | _, _, .op o a, ρ, h => by
      have ih := pqAuthEMF_exprExtra_eq_pqEMF w hw a ρ h.2
      have hop := pqAuthEMF_opX_eq_pqEMF w hw (kiLitOpB_pqMFOpB o h.1) (a.eval ρ)
      simp only [exprExtra, ih, hop]
  | _, _, .mulK _ a, ρ, h | _, _, .divK _ a, ρ, h | _, _, .modK _ a, ρ, h | _, _, .not a, ρ, h
  | _, _, .len a, ρ, h | _, _, .fst a, ρ, h | _, _, .snd a, ρ, h | _, _, .inl a, ρ, h
  | _, _, .inr a, ρ, h | _, _, .some a, ρ, h | _, _, .tconst a, ρ, h => by
      simp only [exprExtra, pqAuthEMF_exprExtra_eq_pqEMF w hw a ρ h]
  | _, _, .add a b, ρ, h | _, _, .sub a b, ρ, h | _, _, .lt a b, ρ, h | _, _, .eqN a b, ρ, h
  | _, _, .and a b, ρ, h | _, _, .pair a b, ρ, h | _, _, .cons a b, ρ, h | _, _, .take a b, ρ, h
  | _, _, .appendL _ a b, ρ, h | _, _, .tget a b, ρ, h => by
      simp only [exprExtra, pqAuthEMF_exprExtra_eq_pqEMF w hw a ρ h.1,
        pqAuthEMF_exprExtra_eq_pqEMF w hw b ρ h.2]
  | _, _, .letE a b, ρ, h => by
      simp only [exprExtra, pqAuthEMF_exprExtra_eq_pqEMF w hw a ρ h.1,
        pqAuthEMF_exprExtra_eq_pqEMF w hw b (.cons (a.eval ρ) ρ) h.2]
  | _, _, .ite c a b, ρ, h => by
      simp only [exprExtra, pqAuthEMF_exprExtra_eq_pqEMF w hw c ρ h.1,
        pqAuthEMF_exprExtra_eq_pqEMF w hw a ρ h.2.1, pqAuthEMF_exprExtra_eq_pqEMF w hw b ρ h.2.2]
  | _, _, .caseOpt c a b, ρ, h => by
      have hc := pqAuthEMF_exprExtra_eq_pqEMF w hw c ρ h.1
      dsimp only [exprExtra]; rw [hc]
      rcases c.eval ρ with _ | x
      · simp only [Option.elim, pqAuthEMF_exprExtra_eq_pqEMF w hw a ρ h.2.1]
      · simp only [Option.elim, pqAuthEMF_exprExtra_eq_pqEMF w hw b (.cons x ρ) h.2.2]
  | _, _, .caseSum c a b, ρ, h => by
      have hc := pqAuthEMF_exprExtra_eq_pqEMF w hw c ρ h.1
      dsimp only [exprExtra]; rw [hc]
      rcases c.eval ρ with x | y
      · simp only [Sum.elim, pqAuthEMF_exprExtra_eq_pqEMF w hw a (.cons x ρ) h.2.1]
      · simp only [Sum.elim, pqAuthEMF_exprExtra_eq_pqEMF w hw b (.cons y ρ) h.2.2]
  | _, _, .tset c a b, ρ, h => by
      simp only [exprExtra, pqAuthEMF_exprExtra_eq_pqEMF w hw c ρ h.1,
        pqAuthEMF_exprExtra_eq_pqEMF w hw a ρ h.2.1, pqAuthEMF_exprExtra_eq_pqEMF w hw b ρ h.2.2]
  | _, _, .findB _ l p, ρ, h | _, _, .anyB _ l p, ρ, h | _, _, .mapB _ l p, ρ, h => by
      have hl := pqAuthEMF_exprExtra_eq_pqEMF w hw l ρ h.1
      have hp : ∀ x, exprExtra (pqAuthEMF w) p (.cons x ρ) = exprExtra (pqEMF w) p (.cons x ρ) :=
        fun x => pqAuthEMF_exprExtra_eq_pqEMF w hw p (.cons x ρ) h.2
      simp only [exprExtra, hl, hp]
  | _, _, .foldrB _ l z f, ρ, h => by
      have hl := pqAuthEMF_exprExtra_eq_pqEMF w hw l ρ h.1
      have hz := pqAuthEMF_exprExtra_eq_pqEMF w hw z ρ h.2.1
      have hf : ∀ x acc, exprExtra (pqAuthEMF w) f (.cons x (.cons acc ρ)) =
          exprExtra (pqEMF w) f (.cons x (.cons acc ρ)) :=
        fun x acc => pqAuthEMF_exprExtra_eq_pqEMF w hw f (.cons x (.cons acc ρ)) h.2.2
      simp only [exprExtra, hl, hz, hf]

private theorem pqAuthNoQ_exactX_le {w cap : ℕ} (hw : 64 ≤ w)
    (A : AnsPred (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w (by omega))))
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t)
    (hq : noQB c = true) (hO : compOpsB kiLitOpB c = true) (ρ : Env Γ) :
    exactX (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w (by omega)))
      A (pqAuthEMF w) (pqECNatAuthSigDdhCapG w (by omega) cap)
      (reSampC (pqBaseSampFn w (by omega)) c) ρ ≤ compSum kiWAuth c := by
  let f := pqBaseSampFn w (by omega)
  have hnoR : noQB (reSampC f c) = true := by rw [noQB_reSampC, hq]
  have hOR : compOpsB kiLitOpB (reSampC f c) = true := by rw [compOpsB_reSampC, hO]
  have hle := exactX_le_compSum_noQ A (pqAuthEMF w) (pqECNatAuthSigDdhCapG w (by omega) cap)
    (kiW w (by omega)) (fun e _ => ExprOps (fun o => kiLitOpB o = true) e)
    (fun e ρ' he => by rw [pqAuthEMF_exprExtra_eq_pqEMF w hw e ρ' he]; exact kiW_hec w hw e ρ' he)
    (fun sm _ _ _ _ => (pqECNatReSampG_sampX (I := pqAuthSigAndDdhIface) w (by omega) f rfl
      (pqAuthSigDdhQuerySer (w := w) (by omega)) (auAuthSigDdhCapG cap) sm _).le)
    (reSampC f c) (queriesIn_false_of_noQB _ hnoR) ρ
    (sitesOK_of_compOps _ (reSampC f c) (compOps_of_compOpsB _ _ hOR) ρ)
  rwa [compSum_reSampC_eq f kiWAuth (kiW w (by omega))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) c] at hle

/-- Unconditional `exactX ≤ 10 ^ 9` on `(canonAuTSigR S b w hw0).finish` for ALL `(s, bv)`. -/
theorem auTSig_xFin (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w)
    (s : a1s2ShadowStTy.denote) (bv : Bool) :
    exactX (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w (by omega)))
      (auTSigAns w (by omega)) (pqAuthEMF w) (pqECNatAuthSigDdhCapG w (by omega) authAnsCap)
      (canonAuTSigR S b w (by omega)).finish (.cons s (.cons bv .nil)) ≤ 1000000000 := by
  have hno : noQB a1s2KindFinish = true := by kernel_rfl
  have hlit : compOpsB kiLitOpB a1s2KindFinish = true := by kernel_rfl
  have hsum : compSum kiWAuth a1s2KindFinish ≤ 3000000 := Nat.le_of_ble_eq_true (by kernel_rfl)
  have heq : (canonAuTSigR S b w (by omega)).finish =
      reSampC (pqBaseSampFn w (by omega)) a1s2KindFinish := by
    show reSampC _ (canonAuTruncC tightWidths a1s2KindFinish) = _
    dsimp only [canonAuTruncC]; rw [mapQueryComp_eq_self_of_noQB _ _ hno]
  rw [heq]
  exact (pqAuthNoQ_exactX_le hw (auTSigAns w (by omega)) a1s2KindFinish hno hlit _).trans
    (hsum.trans (by decide))

private theorem opCharge_exprRename_local {Γ Δ : List (Ty pqAtomicSig)}
    (ξ : ∀ {u}, Var Γ u → Var Δ u) {t : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ t) :
    opCharge kiCw (exprRename ξ e) = opCharge kiCw e := by
  induction e generalizing Δ <;> simp [exprRename, opCharge, *]

private theorem compSum_kiWAuth_compRename {Γ Δ : List (Ty pqAtomicSig)}
    (ξ : ∀ {u}, Var Γ u → Var Δ u) {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) :
    compSum kiWAuth (compRename ξ c) = compSum kiWAuth c := by
  induction c generalizing Δ <;>
    simp only [compRename, compSum, kiWAuth, opCharge_exprRename_local] at * <;> simp only [*]

private theorem compOpsB_compRename_local {Γ Δ : List (Ty pqAtomicSig)}
    (ξ : ∀ {u}, Var Γ u → Var Δ u) {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) :
    compOpsB kiLitOpB (compRename ξ c) = compOpsB kiLitOpB c := by
  have he : ∀ {Γ' Δ' : List (Ty pqAtomicSig)} (ξ' : ∀ {u}, Var Γ' u → Var Δ' u)
      {t' : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ' t'),
      exprOpsB kiLitOpB (exprRename ξ' e) = exprOpsB kiLitOpB e := by
    intro Γ' Δ' ξ' _ e; induction e generalizing Δ' <;> simp [exprRename, exprOpsB, *]
  induction c generalizing Δ <;> simp [compRename, compOpsB, *]

/-- `exactX ≤ 10 ^ 9` on `(canonAuTSigR S b w hw0).init (.cons pk .nil)` for any `pk.length ≤ 200000`
(covers both `SigInHonest pk` at ALL `n` including `n = 2 ^ 130` and `n ≤ ramWireMax` wire inputs!). -/
theorem auTSig_xInit (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w)
    {pk : Bytes} (hpk : pk.length ≤ 200000) :
    exactX (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w (by omega)))
      (auTSigAns w (by omega)) (pqAuthEMF w) (pqECNatAuthSigDdhCapG w (by omega) authAnsCap)
      (canonAuTSigR S b w (by omega)).init (.cons pk .nil) ≤ 1000000000 := by
  let f := pqBaseSampFn w (by omega)
  have hnoI : noQB (clampPhase1 (a1s2KindInit S b)) = true := by kernel_rfl
  have hlit0 : compOpsB kiLitOpB (a1s2KindInit S b) = true := by kernel_rfl
  have hsum0 : compSum kiWAuth (a1s2KindInit S b) ≤ 2000000 :=
    Nat.le_of_ble_eq_true (by kernel_rfl)
  have heq : (canonAuTSigR S b w (by omega)).init =
      .bind (.ret (clampFixedE (PB 32) (.var .zero)))
        (reSampC f (compRename renClamp1 (a1s2KindInit S b))) := by
    show reSampC f (canonAuTruncC tightWidths (clampPhase1 (a1s2KindInit S b))) = _
    dsimp only [canonAuTruncC]
    rw [mapQueryComp_eq_self_of_noQB _ _ hnoI]
    rfl
  rw [heq]
  have hs : gsupp (reSampI pqAuthSigAndDdhIface f) (auTSigAns w (by omega))
      (pure ((clampFixedE (PB 32) (.var .zero)).eval (.cons pk .nil))) =
      {(clampFixedE (PB 32) (.var .zero)).eval (.cons pk .nil)} := by
    ext x; simp [gsupp]
  show exprExtra (pqAuthEMF w) (clampFixedE (PB 32) (.var .zero)) (.cons pk .nil) +
    sSup ((fun x => exactX _ _ _ (reSampC f (compRename renClamp1 (a1s2KindInit S b)))
      (.cons x (.cons pk .nil))) '' gsupp _ _ (pure _)) ≤ 1000000000
  rw [hs, Set.image_singleton, csSup_singleton]
  have hext : exprExtra (pqAuthEMF w) (clampFixedE (PB 32) (.var .zero)) (.cons pk .nil) =
      38 * pk.length + 66 := by
    change 0 + (pqAuthEMF w).opX (.pbytesTakeK 32 32) pk = 38 * pk.length + 66
    rw [Nat.zero_add, pqAuthEMF_opX_eq_pqEMF w hw (o := .pbytesTakeK 32 32) rfl pk]
    change 38 * (pk.map UInt8.toBitVec).length + 66 = 38 * pk.length + 66
    simp only [List.length_map]
  have hnoRen : noQB (compRename renClamp1 (a1s2KindInit S b)) = true := by kernel_rfl
  have hlitRen : compOpsB kiLitOpB (compRename renClamp1 (a1s2KindInit S b)) = true := by
    rw [compOpsB_compRename_local]; exact hlit0
  have hrest := pqAuthNoQ_exactX_le (cap := authAnsCap) hw (auTSigAns w (by omega))
    (compRename renClamp1 (a1s2KindInit S b)) hnoRen hlitRen
    (.cons ((clampFixedE (PB 32) (.var .zero)).eval (.cons pk .nil)) (.cons pk .nil))
  rw [compSum_kiWAuth_compRename] at hrest
  dsimp only [f] at *
  omega

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigTruncCerts
