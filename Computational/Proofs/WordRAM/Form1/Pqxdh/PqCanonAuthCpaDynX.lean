/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaFits  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.DynSites  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.NativeAnsFinite  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.InlineBytesLt
import Computational.Proofs.WordRAM.Compile.InlineBytesOps
import Computational.Proofs.WordRAM.Compile.InlineLitOps
import Computational.Proofs.WordRAM.Compile.InlineWordOps
import Computational.Proofs.WordRAM.Compile.InlineWordOps2
import Computational.Proofs.WordRAM.Compile.KernelExact
import Computational.Proofs.WordRAM.Compile.LenAIRfl
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Compile.Templates.BlobEqW
import Computational.Proofs.WordRAM.DslBitCodecProofs
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst
import Computational.Proofs.WordRAM.Native.DesCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
import Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscDynX
import Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscRen
import Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscWalk

/-!
# Run-Local `dynX` & `CompXB` Bounds for `Auth.cpa` (`PqCanonAuthCpaDynX`)

**Not trusted.** Untrusted proofs only (`std3` axioms only).

Closes the step-phase (`handlePre` / `handlePost`) `CompXB` bounds, compiled-body length equations,
and bit-linear `resume` / `finish` bounds for `(canonAuCpaR2 S b w (cpa_hw0 hw))`:

1. **`pqECNatCpaG`, `cpa_gen_capG`, `GsuppFiniteAll`, & `cpa_compileLen_*_capG` (§1):**
   * `pqAuthPrim_gsuppFiniteAllG` and `compXB_exactX_pqAuthPrimG` for arbitrary per-tag
     `capG : AuthPTag → ℕ`.
   * Closed `RedGenOK 35` (`cpa_gen_capG`) and unconditional compiled-length equations for all 6
     phases (`cpa_compileLen_{init,pre,cd,res,post,fin}_capG`), closing `hlB` in `cpa_dsPre_capG`
     and `cpa_dsPost_capG`.
   * Unconditional `exactX ≤ dynX` (`exactX_le_pqAuthDynX`, zero `SitesOK` side condition) and
     pullback across `canonAuthPrimC tightWidths` (`dynX_canonAuthPrimC_le`, ≤ 24 extra steps per
     query).
   * Parametric query-cost interface `CpaQueryBnd` (`κq * |encode (toQ g x)| + capQ g + cQ`),
     instantiated both for bit-slope `49 * bits + 68 * capG g + w + 14306` (`cpaQueryBnd_of_bits_le`,
     matching `PqQuerySerG.pqECNatReSampG_queryX_bits_le`) and unconditionally on live
     `pqECNatCpaG` (`cpaQueryBnd_pqECNatCpaG`).
2. **Sharp `opX` Bounds & Structural `dynX` Combinators (§2):**
   * Sharp `(pqAuthEMF w).opX` bounds on `bytesEq`, `pbytesEq`, `bytesLtOp`, `pbytesWiden`,
     `pbytesToBytes`, `pbytesTakeK`, plus `ZeroWorkB` (`= 0`) and `pqAuthEMF_opTableOKSize_opB`
     bounds on `encEC`, `encKEM`, `sameSaltKeyE`, `kyberCheckE`, `buildSecretsE`, `firstMsgADE`.
   * Compositional `dynX` upper-bound combinators across `compRename`, `shadowArmC`, `shadowBindC`,
     `shadowBind2C`, `liftAuthPrim1`, `dispatchAuthQ`, and `mapComp tlAuthPrim`.
3. **AVL Shadow & Shared `AuthPrfHoist` Helper `dynX` Bounds (§3):**
   * `avlInsertAtPathC` (`= 0`), `avlSearchB192C`, `avlSearchPair32C`, `roFixedShadowArmC`,
     `roRootFixedShadowArmC`, `syncRoBothC`, `syncFixedShadowRespC`, base management arms, and all
     hoisted/unhoisted scan & RO helpers (`findHonestHC`, `koskBundleOkHC`, `matchIdealHC`,
     `hkdfRoC`, `rootRoC`, `finishCpaHC`), parametric in `L_key`.
4. **Per-Arm & Dispatched `handlePre` / `handlePost` / `resume` / `finish` `CompXB` (§4):**
   * `cpaSendSlotKB_dynX_le`, `cpaRecvKC_dynX_le`, `AuthQuery` wire-length extraction, and closed
     `CompXB` bounds `cpa_xPre_compXB_G`, `cpa_xPost_compXB_G`, `cpa_xRes_bits_G`, `cpa_xFin_bits_G`
     parametric in `capG` and `L_key` (`hLe = 87411`, `hLd = 72847`, `hLrt = 14563`).
5. **Machine-Checked Regime A (`w = 64, n = 2 ^ 20`) & Regime B (`w = 192, n = 2 ^ 130`)
   Satisfiability Witnesses (§5).**
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaDynX

set_option linter.constructorNameAsVariable false

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMMacros RAMSnapshot packBits wordsFor)
open _root_.ReductionDsl (AtomicPureOp AtomicSort Comp Env Expr Iface Ops PB PTag Sig Ty Var
  bits foldML iterM pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery AuthResponse Bytes HandshakeHdr MessageKeys PreKeyBundleInput
  PreKeyMsg PrimQuery QueryBudget Setup SetupFits32 authMaxAdLen authMaxMsgLen authMaxWireLen
  authSpec)
open _root_.SignalPqxdh.Costed (AuthPTag FirstMsgPTag authCodec msgKeysT pqAuthPrimIface)
open _root_.SignalPqxdh.Security.RAM (authGame)
open Computational.Proofs.ReductionDsl.CostAlg.IoWork (ExprCalls)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork foldrX loopX)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compLen compileComp compReq)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileRed (compilePhase)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.CompileSim (DesSerOKG)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (RedGenOK)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX exactX_le_dynX loopX_mono)
open Computational.Proofs.WordRAM.Compile.CompXBExact (SitesOK compXB_exactX exactX sitesOK_true)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (concreteCompMapCfmCode
  concreteCompMapCfmCode_ok)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll gsupp_finite_of_ansFinite)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_bind_subset gsupp_pure_subset
  gsupp_query_inr_subset mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.InlineBlobEq (inlineE)
open Computational.Proofs.WordRAM.Compile.InlineBytesLt (ltX)
open Computational.Proofs.WordRAM.Compile.InlineBytesOps (bx)
open Computational.Proofs.WordRAM.Compile.InlineLitOps (atomicLitTbl litOp litWords
  sEnc_bytes_length sEnc_pbytes_length)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl withInlineE_opX_some)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred Slots gsupp numRegs wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.NativeAnsFinite (nativeAnsA_finite)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (wireEval_rename)
open Computational.Proofs.WordRAM.Compile.Phase (InOK LayoutOK)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF pqAuthEMF_extOKOn_opB
  pqAuthEMF_opTableOKSize_opB pqAuthMFOpB pqAuthMFTbl)
open Computational.Proofs.WordRAM.Compile.PqDynSites (pqSz)
open Computational.Proofs.WordRAM.Compile.PqMFSampR (redOps2B redOps2_of_redOps2B)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqLitAllTbl pqLitK pqMFTbl pqMFTbl0 pqMFTblX)
open Computational.Proofs.WordRAM.Compile.PqSampR (pqSampR)
open Computational.Proofs.WordRAM.Compile.QueryG (mem_gsupp_query)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn queriesIn_reSampC reSampC reSampI reSampR2)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (blobEqExtra_bytes_le blobEqExtra_le_min)
open Computational.Proofs.WordRAM.Compile.Templates.BytesLt (ltExtra ltIters_le_left
  ltIters_le_right)
open Computational.Proofs.WordRAM.Compile.TwoStage (PreRel)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR atomicSampCodeR_ok35')
open Computational.Proofs.WordRAM.DslBitCodecProofs (encode_nat_length_le)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length)
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (lawful_prim_domain)
open Computational.Proofs.WordRAM.Native.DesCost (layK ndesTD)
open Computational.Proofs.WordRAM.Native.DesSlope (ndesSlopeTD)
open Computational.Proofs.WordRAM.Native.Layout (Lay layEnc)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (authPTagLay fmTagLay pqAuthPrimAnsBridge)
open Computational.Proofs.WordRAM.Native.PqLay (bytes_encode_length pbLay)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (layW_authQ layW_bool layW_fin2Pair
  layW_optPb layW_unit natRC2)
open Computational.Proofs.WordRAM.Native.PqPhaseCodecAt (NatInvAt NatWidthAt)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsAuth authQLay authRSer boolLay
  boolSer fin2PairLay optPbLay pbTripleSer unitLay unitSer)
open Computational.Proofs.WordRAM.Native.PqQuerySer (PqIfaceQuerySer fmTagIdx_encode_len_le
  pqAuthPrimQuerySer ptagIdx_encode_len_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthPTagInRange CanonAuthPTag CanonWidths PBT QueriesArgIn RedQueriesArgIn2 ansBridgeReSamp canonAuthPTag canonAuthPTagQuery canonAuthPrimC canonAuthPrimC_queriesIn canonAuthPrimR2 canonAuthPrimR2_queriesIn castPB mapQueryComp pqAuthPrimW_ofQ_toQ pqAuthPrimWireSecW queriesArgIn_reSampC querySerReSamp tightWidths widenAeadDom widenDmkDom widenPBE widenSigDom widenSpqrRecvDom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (cpaH_inRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (pqECNatAuthPrim)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuCpaR2 redOps2B_reSampR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn pqBaseSampFn_deq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps (cpaH_pqAuthMFOpB
  redOps2B_canonAuthPrimR2_pqAuthMFOpB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (AuthNatFuels authAnsCap
  canonAuCpaNatRC2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (nativeAnsAG nativeQueryCodeG pqECNatReSampG pqECNatReSampG_queryX_bits_le pqECNatReSampG_sampX)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (authNIO)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaHoles (cpaWS cpaYOK)

open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaX (cpa_hw0 opX_pbytesEq_le opX_pbytesLit_short_le queriesIn_compRename)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaFinX (cpaStateHst)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaNonStep (cpaYOKLen)

open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaChPre (AllPaths allPaths_bind_any
  allPaths_mapComp allPaths_mono allPaths_ret allPaths_sound)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCoreKReach (AuthWorstFixedInv IdealShadowWorstInv
  witnessBudgetW64 witnessSetup)
open Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach (DrKeyBytes32 Pair32Bytes32 RoAvlInv
  RoBothAvlInv RoRootAvlInv gsupp_mapQueryComp_subset gsupp_reSampC_eq_of_deq mem_gsupp_bind_iff)
open Computational.Proofs.SignalPqxdh.AtomicLift (aop compRename embedCtx embedEnv embedTy embedVal
  embedVal_projVal exprRename exprRename_eval liftRen mapComp mapExpr mapExpr_eval mapOpExpr mapSamp
  projVal tlAuthPrim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap
  avlInsertAtPathC avlRebalanceStepE avlSearchB192C avlSearchPair32C)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  aDrKeyAtomicE aNoneAtomicE aRootKdfAtomicE authFixedAtomicTy authFixedShadowStTy authQueryAtomicTy
  authRecvQAtomicTy authRespAtomicTy authSendQAtomicTy corruptFixedKB dispatchAuthQ fixedHasWonE
  fixedRoCacheE fixedRootRoCacheE fixedSetRoCacheE fixedSetRootRoCacheE genOpkFixedKB genSpkFixedKB
  initPrin1KeyFixedKB listHeadOptE registerFixedKB roAvlTy roBothAvlTy roFixedShadowArmC
  roListAtomicTy roRootAvlTy roRootFixedShadowArmC roRootListAtomicTy roRootShadowStepC
  roShadowStepC syncFixedShadowRespC syncRoBothC syncRoHeadB192C syncRoHeadPair32C)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shPostRen
  shPreRen shadowArmC shadowBind2C shadowBindC shadowFstC skipShadowRen swapShadowRen)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (
  aeadCpa1KeyKindProgH cpaBaseArmC cpaKindFinishC cpaKindHandlePostC cpaKindHandlePreC
  cpaKindResumeC cpaRebuildE cpaRecvArmC cpaRecvKC cpaSendSlotKB dropShadow0 dropShadow1
  liftAuthPrim1 shA)
open SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface PSamp)
open Computational.Proofs.SignalPqxdh.AtomicLift (embedVar aiAuthPrim)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimCodLay sEnc_eq_aEnc pbLay_layEnc
  fmTagAnsFwd fmTag_dec_ansFwd fmTagLay_layEnc_primAnswer)
open Computational.Proofs.WordRAM.Native.PqQuerySer (ptagIdx fmTagIdx)
open Computational.Proofs.WordRAM.Native.PqLay (ptagLay)

open Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscDynX (bytes_len_of_pbLay
  csSup_set_le_const dynX_anyM_le_take dynX_compRename_of_get dynX_findM_le_take dynX_foldM_le
  dynX_ite_le dynX_iter_le dynX_let_free dynX_let_le_free dynX_let_le_set dynX_let_set
  dynX_query_le dynX_shadowBind2C_le dynX_shadowBindC_le exprCalls_refl exprWork_eq_zero_of_opsB
  layEnc_opt_pair_pb_len layEnc_opt_pb_len layEnc_opt_some_len layEnc_pair_pb_len
  layEnc_prod_len layEnc_spqrInitRecv_len layEnc_spqrInitSend_len layEnc_triple_pb_sum_len
  loopX_le_mul)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (exprOpsB)
local notation "LB" => SignalPqxdh.LegacyCosted.B

/-! ## 1. `pqECNatCpaG`, `GsuppFiniteAll`, `CompXB` via `exactX`, Compiled Body Lengths, &
`exactX ≤ dynX` -/

section ExactAndCanon

/-- Per-tag native macro-free `ExtCodeC` on `reSampI pqAuthPrimIface (pqBaseSampFn w hw)`
parameterized by `capG : AuthPTag → Nat`. At `capG = auCpaCapG cap`, this is definitionally
identical to `pqECNatAuthPrimG w hw cap`. -/
@[expose] def pqECNatCpaG (w : Nat) (hw : 0 < w) (capG : AuthPTag → Nat) :
    ExtCodeC pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w hw)) :=
  pqECNatReSampG w hw (pqBaseSampFn w hw) rfl (pqAuthPrimQuerySer hw) capG

/-- Every `nativeAnsAG pqAuthPrimAnsBridge capG` has finite guarded supports on `pqAuthPrimIface`. -/
theorem pqAuthPrim_gsuppFiniteAllG (capG : AuthPTag → Nat) :
    GsuppFiniteAll pqAuthPrimIface (nativeAnsAG pqAuthPrimAnsBridge capG) :=
  gsupp_finite_of_ansFinite (nativeAnsAG pqAuthPrimAnsBridge capG) fun g x =>
    nativeAnsA_finite pqAuthPrimAnsBridge (capG g) g x

/-- Every `nativeAnsAG pqAuthPrimAnsBridge capG` has finite guarded supports on
`reSampI pqAuthPrimIface (pqBaseSampFn w hw)`. -/
theorem pqAuthPrimReSamp_gsuppFiniteAllG {w : Nat} (hw : 0 < w) (capG : AuthPTag → Nat) :
    GsuppFiniteAll (reSampI pqAuthPrimIface (pqBaseSampFn w hw))
      (nativeAnsAG pqAuthPrimAnsBridge capG : AnsPred pqAuthPrimIface) :=
  gsupp_finite_of_ansFinite (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw))
    (nativeAnsAG pqAuthPrimAnsBridge capG : AnsPred pqAuthPrimIface) fun g x =>
    nativeAnsA_finite pqAuthPrimAnsBridge (capG g) g x

/-- **`exactX` is unconditionally a `CompXB` bound** for every `Comp` over
`reSampI pqAuthPrimIface (pqBaseSampFn w hw)` under `nativeAnsAG pqAuthPrimAnsBridge capG`. -/
theorem compXB_exactX_pqAuthPrimG {w : Nat} (hw : 0 < w) (capG : AuthPTag → Nat)
    (EC : ExtCodeC pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w hw)))
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w hw)) Γ t) :
    CompXB (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw))
      (nativeAnsAG pqAuthPrimAnsBridge capG : AnsPred pqAuthPrimIface)
      (pqAuthEMF w) EC cm
      (exactX (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw))
        (nativeAnsAG pqAuthPrimAnsBridge capG : AnsPred pqAuthPrimIface) (pqAuthEMF w) EC cm) :=
  compXB_exactX _ (pqAuthEMF w) EC (pqAuthPrimReSamp_gsuppFiniteAllG hw capG) cm

/-! ### Unconditional `exactX ≤ dynX` & `reSampC` / `canonAuthPrimC` pullbacks -/

/-- Run-local site weights on `pqAuthPrimIface` with exact `(pqAuthEMF w).opX`, constant sampler
weight `sW`, and query weight `qW`. -/
@[expose] def pqAuthSiteD (w sW : Nat) (qW : (g : AuthPTag) → g.dom.denote → Nat) :
    SiteD pqAtomicOps pqAuthPrimIface where
  f := (pqAuthEMF w).opX
  s := fun _ _ => sW
  q := qW

/-- Re-sampled counterpart of `pqAuthSiteD` on `reSampI pqAuthPrimIface f`. -/
@[expose] def pqAuthSiteDReSamp (w sW : Nat) (f : SampFn pqAuthPrimIface)
    (qW : (g : AuthPTag) → g.dom.denote → Nat) :
    SiteD pqAtomicOps (reSampI pqAuthPrimIface f) where
  f := (pqAuthEMF w).opX
  s := fun _ _ => sW
  q := qW

private theorem gsupp_iterM_reSampC_eq {w : Nat} (hw : 0 < w) (A : AnsPred pqAuthPrimIface)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (body : Comp pqAtomicOps pqAuthPrimIface (t :: Γ) t) (ρ : Env Γ) :
    ∀ (k : Nat) (z : t.denote),
      gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw)) A
        (iterM (fun a => wireEval (reSampC (pqBaseSampFn w hw) body) (.cons a ρ)) k z) =
      gsupp pqAuthPrimIface A (iterM (fun a => wireEval body (.cons a ρ)) k z)
  | 0, z => by ext x; simp [iterM, gsupp]
  | k + 1, z => by
      ext x; simp only [iterM]; constructor
      · intro hx; obtain ⟨a, ha, hx'⟩ := mem_gsupp_bind hx
        rw [gsupp_reSampC_eq_of_deq (pqBaseSampFn w hw) (pqBaseSampFn_deq w hw) A body (.cons z ρ)] at ha
        rw [gsupp_iterM_reSampC_eq hw A body ρ k a] at hx'
        exact (mem_gsupp_bind_iff A _ _ x).mpr ⟨a, ha, hx'⟩
      · intro hx; obtain ⟨a, ha, hx'⟩ := mem_gsupp_bind hx
        rw [← gsupp_reSampC_eq_of_deq (pqBaseSampFn w hw) (pqBaseSampFn_deq w hw) A body (.cons z ρ)] at ha
        rw [← gsupp_iterM_reSampC_eq hw A body ρ k a] at hx'
        exact (mem_gsupp_bind_iff (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw)) A _ _ x).mpr ⟨a, ha, hx'⟩

private theorem gsupp_foldML_reSampC_eq {w : Nat} (hw : 0 < w) (A : AnsPred pqAuthPrimIface)
    {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    (f : Comp pqAtomicOps pqAuthPrimIface (a :: b :: Γ) b) (ρ : Env Γ) :
    ∀ (xs : List a.denote) (z : b.denote),
      gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw)) A
        (foldML (fun x acc => wireEval (reSampC (pqBaseSampFn w hw) f) (.cons x (.cons acc ρ))) z xs) =
      gsupp pqAuthPrimIface A (foldML (fun x acc => wireEval f (.cons x (.cons acc ρ))) z xs)
  | [], z => by ext x; simp [foldML, gsupp]
  | y :: ys, z => by
      ext x; simp only [foldML]; constructor
      · intro hx; obtain ⟨acc, hacc, hx'⟩ := mem_gsupp_bind hx
        rw [gsupp_reSampC_eq_of_deq (pqBaseSampFn w hw) (pqBaseSampFn_deq w hw) A f (.cons y (.cons z ρ))] at hacc
        rw [gsupp_foldML_reSampC_eq hw A f ρ ys acc] at hx'
        exact (mem_gsupp_bind_iff A _ _ x).mpr ⟨acc, hacc, hx'⟩
      · intro hx; obtain ⟨acc, hacc, hx'⟩ := mem_gsupp_bind hx
        rw [← gsupp_reSampC_eq_of_deq (pqBaseSampFn w hw) (pqBaseSampFn_deq w hw) A f (.cons y (.cons z ρ))] at hacc
        rw [← gsupp_foldML_reSampC_eq hw A f ρ ys acc] at hx'
        exact (mem_gsupp_bind_iff (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw)) A _ _ x).mpr ⟨acc, hacc, hx'⟩

/-- `dynX` is definitionally/structurally invariant across `reSampC (pqBaseSampFn w hw)`. -/
theorem dynX_reSampC_eq {w sW : Nat} (hw : 0 < w)
    (A : AnsPred pqAuthPrimIface) (qW : (g : AuthPTag) → g.dom.denote → Nat)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps pqAuthPrimIface Γ t) (ρ : Env Γ) :
    dynX (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw)) A
      (pqAuthSiteDReSamp w sW (pqBaseSampFn w hw) qW)
      (reSampC (pqBaseSampFn w hw) cm) ρ =
    dynX (I := pqAuthPrimIface) A (pqAuthSiteD w sW qW) cm ρ := by
  induction cm with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind c k ihc ihk =>
      dsimp only [reSampC, dynX]
      rw [ihc ρ, gsupp_reSampC_eq_of_deq (I := pqAuthPrimIface) (pqBaseSampFn w hw) (pqBaseSampFn_deq w hw) A c ρ]
      exact congrArg (_ + ·) (congrArg sSup (Set.ext fun v =>
        ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, h ▸ (ihk (.cons x ρ)).symm⟩,
         fun ⟨x, hx, h⟩ => ⟨x, hx, h ▸ ihk (.cons x ρ)⟩⟩))
  | ite b _ _ ihc ihd =>
      dsimp only [reSampC, dynX]
      exact congrArg (exprWork (pqAuthEMF w).opX b ρ + ·) (by split <;> [exact ihc ρ; exact ihd ρ])
  | caseOpt e _ _ ihn ihs =>
      dsimp only [reSampC, dynX]
      exact congrArg (exprWork (pqAuthEMF w).opX e ρ + ·) (by cases e.eval ρ <;> [exact ihn ρ; exact ihs _])
  | caseSum e _ _ ihl ihr =>
      dsimp only [reSampC, dynX]
      exact congrArg (exprWork (pqAuthEMF w).opX e ρ + ·) (by cases e.eval ρ <;> [exact ihl _; exact ihr _])
  | iter n e body ih =>
      dsimp only [reSampC, dynX]
      refine congrArg (exprWork (pqAuthEMF w).opX e ρ + n * ·) (congrArg sSup (Set.ext fun v => ?_))
      simp only [Set.mem_ofPred_eq, gsupp_iterM_reSampC_eq hw A body ρ]
      exact ⟨fun ⟨k, hk, a, ha, h⟩ => ⟨k, hk, a, ha, h ▸ ih (.cons a ρ)⟩,
             fun ⟨k, hk, a, ha, h⟩ => ⟨k, hk, a, ha, h ▸ (ih (.cons a ρ)).symm⟩⟩
  | findM K l _ ih | anyM K l _ ih | mapM K l _ ih =>
      dsimp only [reSampC, dynX]; refine congrArg (exprWork _ l ρ + ·) ?_
      unfold Computational.Proofs.WordRAM.Compile.ExprCompile.loopX
      congr 1; exact List.map_congr_left fun x _ => ih (.cons x ρ)
  | consumeFirstM K l _ _ ih =>
      dsimp only [reSampC, dynX]; refine congrArg (exprWork _ l ρ + ·) ?_
      unfold Computational.Proofs.WordRAM.Compile.ExprCompile.loopX
      congr 1; exact List.map_congr_left fun x _ => congrArg (· + _) (ih (.cons x ρ))
  | foldM K l z f ih =>
      dsimp only [reSampC, dynX]
      refine congrArg (exprWork (pqAuthEMF w).opX l ρ + exprWork (pqAuthEMF w).opX z ρ + K * ·)
        (congrArg sSup (Set.ext fun v => ?_))
      simp only [Set.mem_ofPred_eq, gsupp_foldML_reSampC_eq hw A f ρ]
      exact ⟨fun ⟨k, hk, x, hx, acc, ha, h⟩ => ⟨k, hk, x, hx, acc, ha, h ▸ ih (.cons x (.cons acc ρ))⟩,
             fun ⟨k, hk, x, hx, acc, ha, h⟩ => ⟨k, hk, x, hx, acc, ha, h ▸ (ih (.cons x (.cons acc ρ))).symm⟩⟩

/-- **Unconditional `exactX ≤ dynX`** on `reSampC (pqBaseSampFn w hw) cm` (zero `SitesOK` side
condition!) for any `(EC, sW, qW)` dominating `EC.sampX` and `EC.queryX`. -/
theorem exactX_le_pqAuthDynX {w sW : Nat} (hw : 0 < w) (capG : AuthPTag → Nat)
    (EC : ExtCodeC pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w hw)))
    (qW : (g : AuthPTag) → g.dom.denote → Nat)
    (hs : ∀ s x, EC.sampX s x ≤ sW) (hq : ∀ g x, EC.queryX g x ≤ qW g x)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps pqAuthPrimIface Γ t) (ρ : Env Γ) :
    exactX (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw))
      (nativeAnsAG pqAuthPrimAnsBridge capG : AnsPred pqAuthPrimIface)
      (pqAuthEMF w) EC (reSampC (pqBaseSampFn w hw) cm) ρ ≤
    dynX (I := pqAuthPrimIface) (nativeAnsAG pqAuthPrimAnsBridge capG)
      (pqAuthSiteD w sW qW) cm ρ := by
  rw [← dynX_reSampC_eq hw (nativeAnsAG pqAuthPrimAnsBridge capG) qW cm ρ]
  exact exactX_le_dynX (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw))
    (nativeAnsAG pqAuthPrimAnsBridge capG : AnsPred pqAuthPrimIface)
    (pqAuthEMF w) EC (pqAuthSiteDReSamp w sW (pqBaseSampFn w hw) qW)
    (pqAuthPrimReSamp_gsuppFiniteAllG hw capG) (fun _ _ => True)
    (fun e ρ' _ => exprCalls_refl (pqAuthEMF w).opX e ρ')
    (fun s _ e ρ' _ => hs s (e.eval ρ')) (fun g _ e ρ' _ => hq g (e.eval ρ'))
    (reSampC (pqBaseSampFn w hw) cm) ρ (sitesOK_true _ _ ρ)

/-! ### `CpaQueryBnd` interface (supporting both `49 * bits + 68 * capG` and live `pqECNatCpaG`) -/

/-- Abstract bit-linear query-cost bound on `pqAuthPrimIface`:
`qW g x ≤ κq * |BitCodec.encode (pqAuthPrimAnsBridge.toQ g x)| + capQ g + cQ`. -/
structure CpaQueryBnd (qW : (g : AuthPTag) → g.dom.denote → Nat) where
  κq : Nat
  capQ : AuthPTag → Nat
  cQ : Nat
  le_bits : ∀ g x, qW g x ≤
    κq * (BitCodec.encode (pqAuthPrimAnsBridge.toQ g x)).length + capQ g + cQ

/-- **Bit-slope `CpaQueryBnd` constructor (`49 * bits + 68 * capG g + w + 14306`).** -/
@[expose] def cpaQueryBnd_of_bits_le {w : Nat} {capG : AuthPTag → Nat}
    {qW : (g : AuthPTag) → g.dom.denote → Nat}
    (hle : ∀ g x, qW g x ≤
      49 * (BitCodec.encode (pqAuthPrimAnsBridge.toQ g x)).length + 68 * capG g + w + 14306) :
    CpaQueryBnd qW where
  κq := 49; capQ := fun g => 68 * capG g; cQ := w + 14306
  le_bits g x := (hle g x).trans (by omega)

/-- **Live closed `CpaQueryBnd` on `pqECNatCpaG w hw capG`**. -/
theorem pqECNatCpaG_queryX_bits_live {w : Nat} (hw : 0 < w) (capG : AuthPTag → Nat)
    (g : AuthPTag) (x : g.dom.denote) :
    (pqECNatCpaG w hw capG).queryX g x ≤
      49 * (BitCodec.encode (pqAuthPrimAnsBridge.toQ g x)).length + 68 * capG g + w + 14306 :=
  pqECNatReSampG_queryX_bits_le w hw (pqBaseSampFn w hw) rfl (pqAuthPrimQuerySer hw) capG g x

/-- Closed `CpaQueryBnd` instance for live `pqECNatCpaG` (`49 * bits + 68 * capG g + w + 14306`). -/
@[expose] def cpaQueryBnd_pqECNatCpaG {w : Nat} (hw : 0 < w) (capG : AuthPTag → Nat) :
    CpaQueryBnd (fun (g : AuthPTag) (x : g.dom.denote) => (pqECNatCpaG w hw capG).queryX g x) :=
  cpaQueryBnd_of_bits_le (pqECNatCpaG_queryX_bits_live hw capG)

/-! ### Pulling `dynX` across `canonAuthPrimC W` (`≤ 24` extra steps per query) -/

/-- `(pqAuthEMF w).opX (.pbytesWiden k d) x = 6` (`copyOp`). -/
theorem opX_pbytesWiden_eq (w : Nat) (k d : ℕ+) (x : Bytes) :
    (pqAuthEMF w).opX (.pbytesWiden k d) x = 6 := rfl

private theorem exprWork_castPB {w : Nat} {Γ : List (Ty pqAtomicSig)} {a b : ℕ+} (h : a = b)
    (e : Expr pqAtomicOps Γ (PBT a)) (ρ : Env Γ) :
    exprWork (pqAuthEMF w).opX (castPB h e) ρ = exprWork (pqAuthEMF w).opX e ρ := by
  cases h; rfl

private theorem exprWork_widenPBE_le {w : Nat} {k M : ℕ+} (hk : k.val ≤ M.val)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (PBT k)) (ρ : Env Γ) :
    exprWork (pqAuthEMF w).opX (widenPBE k M e) ρ ≤ exprWork (pqAuthEMF w).opX e ρ + 6 := by
  unfold widenPBE; split
  · rw [exprWork_castPB]; omega
  · next h =>
    split
    · rw [exprWork_castPB]; change exprWork _ e ρ + (pqAuthEMF w).opX (.pbytesWiden k _) _ ≤ _
      rw [opX_pbytesWiden_eq]
    · next h' => exfalso; exact absurd (Subtype.ext (Nat.le_antisymm hk (Nat.not_lt.mp h'))) h

private theorem exprWork_widenSigDom_le {w : Nat} {m M : ℕ+} (hm : m.val ≤ M.val)
    {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (.prod (PBT m) (PBT 64)))) (ρ : Env Γ) :
    exprWork (pqAuthEMF w).opX (widenSigDom m M e) ρ ≤ exprWork (pqAuthEMF w).opX e ρ + 6 := by
  unfold widenSigDom; split
  · next h => subst h; exact Nat.le_add_right _ _
  · have h1 := exprWork_widenPBE_le (w := w) hm (.fst (.snd (.var .zero))) (.cons (e.eval ρ) ρ)
    change _ ≤ 0 + 6 at h1; change exprWork _ e ρ + (0 + (exprWork _ _ _ + 0)) ≤ _; omega

private theorem exprWork_widenSpqrRecvDom_le {w : Nat} {c M : ℕ+} (hc : c.val ≤ M.val)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (.prod (PBT 32) (PBT c))) (ρ : Env Γ) :
    exprWork (pqAuthEMF w).opX (widenSpqrRecvDom c M e) ρ ≤ exprWork (pqAuthEMF w).opX e ρ + 6 := by
  unfold widenSpqrRecvDom; split
  · next h => subst h; exact Nat.le_add_right _ _
  · have h1 := exprWork_widenPBE_le (w := w) hc (.snd (.var .zero)) (.cons (e.eval ρ) ρ)
    change _ ≤ 0 + 6 at h1; change exprWork _ e ρ + (0 + exprWork _ _ _) ≤ _; omega

private theorem exprWork_widenDmkDom_le {w : Nat} {s M : ℕ+} (hs : s.val ≤ M.val)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (.prod (PBT 32) (.opt (PBT s)))) (ρ : Env Γ) :
    exprWork (pqAuthEMF w).opX (widenDmkDom s M e) ρ ≤ exprWork (pqAuthEMF w).opX e ρ + 6 := by
  unfold widenDmkDom; split
  · next h => subst h; exact Nat.le_add_right _ _
  · change exprWork _ e ρ + (0 + (0 + Option.elim (e.eval ρ).2 0 fun v =>
      exprWork _ (widenPBE s M (.var .zero)) (.cons v (.cons (e.eval ρ) ρ)))) ≤ _
    cases (e.eval ρ).2 with
    | none => simp only [Option.elim]; omega
    | some v =>
        have h1 := exprWork_widenPBE_le (w := w) hs (.var .zero) (.cons v (.cons (e.eval ρ) ρ))
        change _ ≤ 0 + 6 at h1; simp only [Option.elim]; omega

private theorem exprWork_widenAeadDom_le {w : Nat} {a b A B : ℕ+}
    (ha : a.val ≤ A.val) (hb : b.val ≤ B.val) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod msgKeysT (.prod (PBT a) (PBT b)))) (ρ : Env Γ) :
    exprWork (pqAuthEMF w).opX (widenAeadDom a b A B e) ρ ≤ exprWork (pqAuthEMF w).opX e ρ + 12 := by
  unfold widenAeadDom; split
  · next h => obtain ⟨rfl, rfl⟩ := h; exact Nat.le_add_right _ _
  · have h1 := exprWork_widenPBE_le (w := w) ha (.fst (.snd (.var .zero))) (.cons (e.eval ρ) ρ)
    have h2 := exprWork_widenPBE_le (w := w) hb (.snd (.snd (.var .zero))) (.cons (e.eval ρ) ρ)
    change _ ≤ 0 + 6 at h1 h2; change exprWork _ e ρ + (0 + (exprWork _ _ _ + exprWork _ _ _)) ≤ _; omega

private theorem widenSigDom_eval' {m M : ℕ+} (hm : m.val ≤ M.val) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (.prod (PBT m) (PBT 64)))) (ρ : Env Γ) :
    (widenSigDom m M e).eval ρ = e.eval ρ := by
  unfold widenSigDom; split_ifs with h
  · subst h; rfl
  · simp only [Expr.eval, Env.get, CanonComp.widenPBE_eval hm]

private theorem widenSpqrRecvDom_eval' {c M : ℕ+} (hc : c.val ≤ M.val) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (PBT c))) (ρ : Env Γ) :
    (widenSpqrRecvDom c M e).eval ρ = e.eval ρ := by
  unfold widenSpqrRecvDom; split_ifs with h
  · subst h; rfl
  · simp only [Expr.eval, Env.get, CanonComp.widenPBE_eval hc]

private theorem widenDmkDom_eval' {s M : ℕ+} (hs : s.val ≤ M.val) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (.opt (PBT s)))) (ρ : Env Γ) :
    (widenDmkDom s M e).eval ρ = e.eval ρ := by
  unfold widenDmkDom; split_ifs with h
  · subst h; rfl
  · simp only [Expr.eval, Env.get]; rcases e.eval ρ with ⟨_, _ | _⟩
    · rfl
    · simp only [Expr.eval, Env.get, CanonComp.widenPBE_eval hs]

private theorem widenAeadDom_eval' {a b A B : ℕ+} (ha : a.val ≤ A.val) (hb : b.val ≤ B.val)
    {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod msgKeysT (.prod (PBT a) (PBT b)))) (ρ : Env Γ) :
    (widenAeadDom a b A B e).eval ρ = e.eval ρ := by
  unfold widenAeadDom; split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h; rfl
  · simp only [Expr.eval, Env.get, CanonComp.widenPBE_eval ha, CanonComp.widenPBE_eval hb]

private theorem layEnc_opt_some {t : Ty pqAtomicSig} (L : Lay t) (a : t.denote) :
    layEnc (S := pqAtomicSig) sEnc (.opt L) (Option.some (α := t.denote) a) =
      true :: layEnc (S := pqAtomicSig) sEnc L a := by simp only [layEnc]

private theorem layEnc_opt_none {t : Ty pqAtomicSig} (L : Lay t) :
    layEnc (S := pqAtomicSig) sEnc (.opt L) (Option.none (α := t.denote)) = [false] := by simp only [layEnc]

private theorem gsupp_canonAuthPTagQuery_sub (W : CanonWidths) (capG : AuthPTag → Nat)
    (hCap : ∀ g, capG (canonAuthPTag W g) = capG g)
    {Γ : List (Ty pqAtomicSig)} (g : AuthPTag) (hg : AuthPTagInRange W g)
    (e : Expr pqAtomicOps Γ g.dom) (ρ : Env Γ) :
    gsupp pqAuthPrimIface (nativeAnsAG pqAuthPrimAnsBridge capG)
      (wireEval (canonAuthPTagQuery W (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') g e) ρ) ⊆
    gsupp pqAuthPrimIface (nativeAnsAG pqAuthPrimAnsBridge capG)
      (wireEval (Comp.query (I := pqAuthPrimIface) g e) ρ) := by
  have hcap_g := hCap g; let A_G := nativeAnsAG pqAuthPrimAnsBridge capG
  have hSame : ∀ {g₁ g₂ : AuthPTag} (e₁ : Expr pqAtomicOps Γ g₁.dom) (e₂ : Expr pqAtomicOps Γ g₂.dom)
      (_ : capG g₁ = capG g₂) {y : g₁.cod.denote} {y' : g₂.cod.denote}
      (_ : (layEnc sEnc (pqAuthPrimAnsBridge.codLay g₁) y).length =
        (layEnc sEnc (pqAuthPrimAnsBridge.codLay g₂) y').length),
      y ∈ gsupp pqAuthPrimIface A_G (wireEval (.query g₁ e₁) ρ) →
      y' ∈ gsupp pqAuthPrimIface A_G (wireEval (.query g₂ e₂) ρ) := fun e₁ e₂ hcap _ _ hlay hy =>
    mem_gsupp_query (I := pqAuthPrimIface) A_G _ (e₂.eval ρ) _
      (by change (layEnc sEnc _ _).length ≤ _; rw [← hlay, ← hcap]; exact gsupp_query_inr_subset _ _ _ hy)
  have hBind : ∀ {t₁ t₂ : FirstMsgPTag} {e₁ : Expr pqAtomicOps Γ (AuthPTag.dom (.inr t₁))}
      {e₂ : Expr pqAtomicOps Γ (AuthPTag.dom (.inr t₂))}
      {k : Expr pqAtomicOps (t₁.cod :: Γ) t₂.cod}
      (_ : ∀ z, (layEnc sEnc (fmTagLay t₁) z).length = (layEnc sEnc (fmTagLay t₂) (k.eval (.cons z ρ))).length)
      (_ : capG (.inr t₁) = capG (.inr t₂)) {y : t₂.cod.denote},
      y ∈ gsupp pqAuthPrimIface A_G (wireEval (.bind (.query (I := pqAuthPrimIface) (.inr t₁) e₁) (.ret k)) ρ) →
      y ∈ gsupp pqAuthPrimIface A_G (wireEval (.query (I := pqAuthPrimIface) (.inr t₂) e₂) ρ) := by
    intro _ _ _ _ _ hlay hcap _ hy
    obtain ⟨z, hz, hp⟩ := mem_gsupp_bind hy; obtain rfl := mem_gsupp_pure hp
    exact hSame _ _ hcap (hlay z) hz
  intro y hy; rcases g with t | t
  · cases t with
    | sigSign _ | sigVerify _ | hkdfDerive96 _ => exact hSame _ e hcap_g rfl hy
    | _ => exact hy
  · cases t with
    | rootCreateChain | chainKdfSeed | chainKdfNext => exact hy
    | deriveMsgKeys _ => exact hSame _ e hcap_g rfl hy
    | spqrInitSend p c =>
        dsimp only [canonAuthPTagQuery, canonAuthPTag] at hcap_g hy ⊢; split_ifs at hy with h
        · obtain ⟨rfl, rfl⟩ := h; exact hy
        · exact hBind (fun z => by
            rcases z with _ | ⟨_, _, _⟩
            · simp only [Expr.eval, Env.get, fmTagLay]; erw [layEnc_opt_none, layEnc_opt_none]
            · simp only [Expr.eval, Env.get, CanonComp.widenPBE_eval hg.1, CanonComp.widenPBE_eval hg.2, fmTagLay]
              erw [layEnc_opt_some, layEnc_opt_some]; simp only [layEnc, sEnc_eq_aEnc, pbLay_layEnc]) hcap_g hy
    | spqrInitRecv p c =>
        dsimp only [canonAuthPTagQuery, canonAuthPTag] at hcap_g hy ⊢; split_ifs at hy with hp0
        · subst hp0; exact hSame _ e hcap_g rfl hy
        · exact hBind (fun z => by
            rcases z with _ | ⟨_, _⟩
            · simp only [Expr.eval, Env.get, fmTagLay]; erw [layEnc_opt_none, layEnc_opt_none]
            · simp only [Expr.eval, Env.get, CanonComp.widenPBE_eval hg.1, fmTagLay]
              erw [layEnc_opt_some, layEnc_opt_some]; simp only [layEnc, sEnc_eq_aEnc, pbLay_layEnc]) hcap_g hy
    | aeadEnc a m c =>
        dsimp only [canonAuthPTagQuery, canonAuthPTag] at hcap_g hy ⊢; split_ifs at hy with hc
        · subst hc; exact hSame _ e hcap_g rfl hy
        · exact hBind (fun _ => by
            simp only [Expr.eval, Env.get, CanonComp.widenPBE_eval hg.2.2, fmTagLay, sEnc_eq_aEnc, pbLay_layEnc]) hcap_g hy
    | aeadDec a c m =>
        dsimp only [canonAuthPTagQuery, canonAuthPTag] at hcap_g hy ⊢; split_ifs at hy with hm
        · subst hm; exact hSame _ e hcap_g rfl hy
        · exact hBind (fun z => by
            rcases z with _ | _
            · simp only [Expr.eval, Env.get, fmTagLay]; erw [layEnc_opt_none, layEnc_opt_none]
            · simp only [Expr.eval, Env.get, CanonComp.widenPBE_eval hg.2.2, fmTagLay]
              erw [layEnc_opt_some, layEnc_opt_some]; simp only [sEnc_eq_aEnc, pbLay_layEnc]) hcap_g hy

private theorem gsupp_canonAuthPrimC_sub (W : CanonWidths) (capG : AuthPTag → Nat)
    (hCap : ∀ g, capG (canonAuthPTag W g) = capG g)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps pqAuthPrimIface Γ t) (hQ : QueriesIn (AuthPTagInRange W) cm) (ρ : Env Γ) :
    gsupp pqAuthPrimIface (nativeAnsAG pqAuthPrimAnsBridge capG) (wireEval (canonAuthPrimC W cm) ρ) ⊆
    gsupp pqAuthPrimIface (nativeAnsAG pqAuthPrimAnsBridge capG) (wireEval cm ρ) :=
  gsupp_mapQueryComp_subset (I := pqAuthPrimIface)
    (fun {_} g e => canonAuthPTagQuery W (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') g e)
    (fun g hg e' ρ' => gsupp_canonAuthPTagQuery_sub W capG hCap g hg e' ρ') cm hQ ρ

private theorem dynX_canonAuthPTagQuery_le {w sW : Nat} (W : CanonWidths) (capG : AuthPTag → Nat)
    {qW : (g : AuthPTag) → g.dom.denote → Nat} (B : CpaQueryBnd qW)
    (hCapQ : ∀ g, B.capQ (canonAuthPTag W g) = B.capQ g)
    {Γ : List (Ty pqAtomicSig)} (g : AuthPTag) (hg : AuthPTagInRange W g)
    (e : Expr pqAtomicOps Γ g.dom) (ρ : Env Γ) :
    dynX (I := pqAuthPrimIface) (nativeAnsAG pqAuthPrimAnsBridge capG) (pqAuthSiteD w sW qW)
        (canonAuthPTagQuery W (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') g e) ρ ≤
      exprWork (pqAuthEMF w).opX e ρ +
        (B.κq * (BitCodec.encode (pqAuthPrimAnsBridge.toQ g (e.eval ρ))).length +
          B.capQ g + (B.cQ + 24)) := by
  have hcq := hCapQ g
  have hDirect : ∀ {g₁ g₂ : AuthPTag} (e₁ : Expr pqAtomicOps Γ g₁.dom) (e₂ : Expr pqAtomicOps Γ g₂.dom),
      exprWork (pqAuthEMF w).opX e₁ ρ ≤ exprWork (pqAuthEMF w).opX e₂ ρ + 12 →
      pqAuthPrimAnsBridge.toQ g₁ (e₁.eval ρ) = pqAuthPrimAnsBridge.toQ g₂ (e₂.eval ρ) →
      B.capQ g₁ = B.capQ g₂ →
      dynX (I := pqAuthPrimIface) (nativeAnsAG pqAuthPrimAnsBridge capG) (pqAuthSiteD w sW qW)
        (.query g₁ e₁) ρ ≤ exprWork (pqAuthEMF w).opX e₂ ρ +
        (B.κq * (BitCodec.encode (pqAuthPrimAnsBridge.toQ g₂ (e₂.eval ρ))).length + B.capQ g₂ + (B.cQ + 24)) := by
    intro g₁ g₂ e₁ e₂ hw1 hev hc; dsimp only [dynX, pqAuthSiteD]
    have hq := B.le_bits g₁ (e₁.eval ρ); rw [hev, hc] at hq; omega
  have hBindW : ∀ {g₁ g₂ : AuthPTag} (e₁ : Expr pqAtomicOps Γ g₁.dom) (e₂ : Expr pqAtomicOps Γ g₂.dom)
      (k : Expr pqAtomicOps (g₁.cod :: Γ) g₂.cod),
      exprWork (pqAuthEMF w).opX e₁ ρ ≤ exprWork (pqAuthEMF w).opX e₂ ρ + 12 →
      pqAuthPrimAnsBridge.toQ g₁ (e₁.eval ρ) = pqAuthPrimAnsBridge.toQ g₂ (e₂.eval ρ) →
      B.capQ g₁ = B.capQ g₂ → (∀ z, exprWork (pqAuthEMF w).opX k (.cons z ρ) ≤ 12) →
      dynX (I := pqAuthPrimIface) (nativeAnsAG pqAuthPrimAnsBridge capG) (pqAuthSiteD w sW qW)
        (.bind (.query g₁ e₁) (.ret k)) ρ ≤ exprWork (pqAuthEMF w).opX e₂ ρ +
        (B.κq * (BitCodec.encode (pqAuthPrimAnsBridge.toQ g₂ (e₂.eval ρ))).length + B.capQ g₂ + (B.cQ + 24)) := by
    intro g₁ g₂ e₁ e₂ k hw1 hev hc hk; dsimp only [dynX, pqAuthSiteD]
    have hq := B.le_bits g₁ (e₁.eval ρ); rw [hev, hc] at hq
    refine le_trans (Nat.add_le_add (d := 12) (Nat.add_le_add hw1 hq)
      (csSup_set_le_const (by rintro _ ⟨z, _, rfl⟩; exact hk z))) (by omega)
  rcases g with t | t
  · cases t with
    | sigSign _ | sigVerify _ =>
        exact hDirect _ e ((exprWork_widenSigDom_le hg e ρ).trans (by omega))
          (by dsimp only [pqAuthPrimAnsBridge, AuthPTag.enc, PTag.enc]; rw [widenSigDom_eval' hg e ρ]) hcq
    | hkdfDerive96 _ =>
        exact hDirect _ e ((exprWork_widenPBE_le hg e ρ).trans (by omega))
          (by dsimp only [pqAuthPrimAnsBridge, AuthPTag.enc, PTag.enc]; rw [CanonComp.widenPBE_eval hg e ρ]) hcq
    | _ => exact hDirect e e (Nat.le_add_right _ _) rfl hcq
  · cases t with
    | rootCreateChain | chainKdfSeed | chainKdfNext => exact hDirect e e (Nat.le_add_right _ _) rfl hcq
    | deriveMsgKeys _ =>
        exact hDirect _ e ((exprWork_widenDmkDom_le hg e ρ).trans (by omega))
          (by dsimp only [pqAuthPrimAnsBridge, AuthPTag.enc, FirstMsgPTag.enc]; rw [widenDmkDom_eval' hg e ρ]) hcq
    | spqrInitSend p c =>
        dsimp only [canonAuthPTagQuery, canonAuthPTag] at hcq ⊢; split_ifs with h
        · obtain ⟨rfl, rfl⟩ := h; exact hDirect e e (Nat.le_add_right _ _) rfl hcq
        · refine hBindW (g₁ := .inr (.spqrInitSend W.spqrP W.spqrC)) e e _ (Nat.le_add_right _ _) rfl hcq fun z => ?_
          rcases z with _ | ⟨st, s?, msg⟩
          · exact Nat.zero_le _
          · simp only [exprWork, Expr.eval, Env.get, Option.elim]
            have h1 := exprWork_widenPBE_le (w := w) hg.1 (Expr.fst (Expr.var .zero))
              (.cons (t := Ty.prod (PB W.spqrP) (Ty.prod (PB 32).opt (PB W.spqrC))) (st, s?, msg)
                (.cons (t := (Ty.prod (PB W.spqrP) (Ty.prod (PB 32).opt (PB W.spqrC))).opt) (some (st, s?, msg)) ρ))
            have h2 := exprWork_widenPBE_le (w := w) hg.2 (Expr.snd (Expr.snd (Expr.var .zero)))
              (.cons (t := Ty.prod (PB W.spqrP) (Ty.prod (PB 32).opt (PB W.spqrC))) (st, s?, msg)
                (.cons (t := (Ty.prod (PB W.spqrP) (Ty.prod (PB 32).opt (PB W.spqrC))).opt) (some (st, s?, msg)) ρ))
            simp only [exprWork] at h1 h2; omega
    | spqrInitRecv p c =>
        dsimp only [canonAuthPTagQuery, canonAuthPTag] at hcq ⊢
        have hw1 : exprWork (pqAuthEMF w).opX (widenSpqrRecvDom c W.spqrRecvC e) ρ ≤
            exprWork (pqAuthEMF w).opX e ρ + 12 :=
          (exprWork_widenSpqrRecvDom_le (w := w) hg.2 e ρ).trans (by omega)
        have hev : pqAuthPrimAnsBridge.toQ (.inr (.spqrInitRecv W.spqrP W.spqrRecvC))
            ((widenSpqrRecvDom c W.spqrRecvC e).eval ρ) = pqAuthPrimAnsBridge.toQ (.inr (.spqrInitRecv p c)) (e.eval ρ) := by
          dsimp only [pqAuthPrimAnsBridge, AuthPTag.enc, FirstMsgPTag.enc]; rw [widenSpqrRecvDom_eval' hg.2 e ρ]
        split_ifs with hp
        · subst hp; exact hDirect _ e hw1 hev hcq
        · refine hBindW _ e _ hw1 hev hcq fun z => ?_
          rcases z with _ | ⟨st, s?⟩
          · exact Nat.zero_le _
          · simp only [exprWork, Expr.eval, Env.get, Option.elim]
            have h1 := exprWork_widenPBE_le (w := w) hg.1 (Expr.fst (Expr.var .zero))
              (.cons (t := Ty.prod (PB W.spqrP) (PB 32).opt) (st, s?)
                (.cons (t := (Ty.prod (PB W.spqrP) (PB 32).opt).opt) (some (st, s?)) ρ))
            simp only [exprWork] at h1; omega
    | aeadEnc a m c =>
        dsimp only [canonAuthPTagQuery, canonAuthPTag] at hcq ⊢
        have hw1 := exprWork_widenAeadDom_le (w := w) hg.1 hg.2.1 e ρ
        have hev : pqAuthPrimAnsBridge.toQ (.inr (.aeadEnc W.encA W.encM W.encC))
            ((widenAeadDom a m W.encA W.encM e).eval ρ) = pqAuthPrimAnsBridge.toQ (.inr (.aeadEnc a m c)) (e.eval ρ) := by
          dsimp only [pqAuthPrimAnsBridge, AuthPTag.enc, FirstMsgPTag.enc]; rw [widenAeadDom_eval' hg.1 hg.2.1 e ρ]
        split_ifs with hc
        · subst hc; exact hDirect _ e hw1 hev hcq
        · exact hBindW _ e _ hw1 hev hcq fun z =>
            (exprWork_widenPBE_le (w := w) hg.2.2 (.var .zero) (.cons (t := PB W.encC) z ρ)).trans (by simp [exprWork])
    | aeadDec a c m =>
        dsimp only [canonAuthPTagQuery, canonAuthPTag] at hcq ⊢
        have hw1 := exprWork_widenAeadDom_le (w := w) hg.1 hg.2.1 e ρ
        have hev : pqAuthPrimAnsBridge.toQ (.inr (.aeadDec W.decA W.decC W.decM))
            ((widenAeadDom a c W.decA W.decC e).eval ρ) = pqAuthPrimAnsBridge.toQ (.inr (.aeadDec a c m)) (e.eval ρ) := by
          dsimp only [pqAuthPrimAnsBridge, AuthPTag.enc, FirstMsgPTag.enc]; rw [widenAeadDom_eval' hg.1 hg.2.1 e ρ]
        split_ifs with hm
        · subst hm; exact hDirect _ e hw1 hev hcq
        · refine hBindW _ e _ hw1 hev hcq fun z => ?_
          rcases z with _ | pt
          · exact Nat.zero_le _
          · simp only [exprWork, Expr.eval, Env.get, Option.elim]
            have h1 := exprWork_widenPBE_le (w := w) hg.2.2 (Expr.var .zero)
              (.cons (t := PB W.decM) pt (.cons (t := (PB W.decM).opt) (some pt) ρ))
            simp only [exprWork] at h1; omega

/-- Canonicalized bit-linear query weight adding `24` steps of `widenPBE` slack. -/
@[expose] def cpaCanonQW {qW : (g : AuthPTag) → g.dom.denote → Nat} (B : CpaQueryBnd qW)
    (g : AuthPTag) (x : g.dom.denote) : Nat :=
  B.κq * (BitCodec.encode (pqAuthPrimAnsBridge.toQ g x)).length + B.capQ g + (B.cQ + 24)

/-- **Pullback of `dynX` across `canonAuthPrimC W`:** charges at most `cpaCanonQW B` (`+ 24` steps
per query) on the pre-canonicalized `Comp`. -/
theorem dynX_canonAuthPrimC_le {w sW : Nat} (W : CanonWidths) (capG : AuthPTag → Nat)
    (hCap : ∀ g, capG (canonAuthPTag W g) = capG g)
    {qW : (g : AuthPTag) → g.dom.denote → Nat} (B : CpaQueryBnd qW)
    (hCapQ : ∀ g, B.capQ (canonAuthPTag W g) = B.capQ g) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (cm : Comp pqAtomicOps pqAuthPrimIface Γ t),
      QueriesIn (AuthPTagInRange W) cm → ∀ (ρ : Env Γ),
        dynX (I := pqAuthPrimIface) (nativeAnsAG pqAuthPrimAnsBridge capG) (pqAuthSiteD w sW qW)
            (canonAuthPrimC W cm) ρ ≤
          dynX (I := pqAuthPrimIface) (nativeAnsAG pqAuthPrimAnsBridge capG)
            (pqAuthSiteD w sW (cpaCanonQW B)) cm ρ := by
  intro Γ t cm hQ ρ; induction cm with
  | ret _ | sample _ _ => exact le_rfl
  | query g e => exact dynX_canonAuthPTagQuery_le W capG B hCapQ g hQ e ρ
  | bind c k ihc ihk =>
      dsimp only [canonAuthPrimC, mapQueryComp, dynX]
      refine Nat.add_le_add (ihc hQ.1 ρ) (csSup_set_le_const ?_)
      rintro _ ⟨x, hxs, rfl⟩
      exact (ihk hQ.2 (.cons x ρ)).trans
        (le_csSup (((pqAuthPrim_gsuppFiniteAllG capG _).image _).bddAbove)
          ⟨x, gsupp_canonAuthPrimC_sub W capG hCap c hQ.1 ρ hxs, rfl⟩)
  | ite b _ _ ihc ihd =>
      dsimp only [canonAuthPrimC, mapQueryComp, dynX]; change exprWork _ b ρ + _ ≤ exprWork _ b ρ + _
      split <;> exact Nat.add_le_add_left (by first | exact ihc hQ.1 ρ | exact ihd hQ.2 ρ) _
  | caseOpt e _ _ ihn ihs =>
      dsimp only [canonAuthPrimC, mapQueryComp, dynX]; change exprWork _ e ρ + _ ≤ exprWork _ e ρ + _
      cases e.eval ρ with
      | none => exact Nat.add_le_add_left (ihn hQ.1 ρ) _
      | some v => exact Nat.add_le_add_left (ihs hQ.2 (.cons v ρ)) _
  | caseSum e _ _ ihl ihr =>
      dsimp only [canonAuthPrimC, mapQueryComp, dynX]; change exprWork _ e ρ + _ ≤ exprWork _ e ρ + _
      cases e.eval ρ with
      | inl a => exact Nat.add_le_add_left (ihl hQ.1 (.cons a ρ)) _
      | inr b => exact Nat.add_le_add_left (ihr hQ.2 (.cons b ρ)) _
  | iter n e body ih =>
      dsimp only [canonAuthPrimC, mapQueryComp, dynX]; change exprWork _ e ρ + _ ≤ exprWork _ e ρ + _
      refine Nat.add_le_add_left (Nat.mul_le_mul_left n (csSup_set_le_const ?_)) _
      rintro _ ⟨k, hk, a, ha, rfl⟩
      have hbdd : BddAbove {v | ∃ k < n, ∃ a ∈ gsupp pqAuthPrimIface (nativeAnsAG pqAuthPrimAnsBridge capG)
          (iterM (fun a => wireEval body (.cons a ρ)) k (e.eval ρ)),
          v = dynX (I := pqAuthPrimIface) (nativeAnsAG pqAuthPrimAnsBridge capG)
                (pqAuthSiteD w sW (cpaCanonQW B)) body (.cons a ρ)} :=
        ((Set.finite_Iio n).biUnion fun k _ => (pqAuthPrim_gsuppFiniteAllG capG _).image _).bddAbove.mono
          (by rintro _ ⟨k', hk', a', ha', rfl⟩; exact Set.mem_biUnion (x := k') hk' ⟨a', ha', rfl⟩)
      exact (ih hQ (.cons a ρ)).trans
        (le_csSup hbdd ⟨k, hk, a, gsupp_canonAuthPrimC_sub W capG hCap (.iter k e body) hQ ρ ha, rfl⟩)
  | findM K _ _ ih | anyM K _ _ ih | mapM K _ _ ih =>
      dsimp only [canonAuthPrimC, mapQueryComp, dynX]
      exact Nat.add_le_add_left (loopX_mono K _ _ _ fun x _ => ih hQ (.cons x ρ)) _
  | consumeFirstM K _ _ _ ih =>
      dsimp only [canonAuthPrimC, mapQueryComp, dynX]
      exact Nat.add_le_add_left (loopX_mono K _ _ _ fun x _ => Nat.add_le_add_right (ih hQ (.cons x ρ)) _) _
  | foldM K l z f ih =>
      dsimp only [canonAuthPrimC, mapQueryComp, dynX]
      change exprWork _ l ρ + exprWork _ z ρ + _ ≤ exprWork _ l ρ + exprWork _ z ρ + _
      refine Nat.add_le_add_left (Nat.mul_le_mul_left K (csSup_set_le_const ?_)) _
      rintro _ ⟨k, hk, x, hx, acc, ha, rfl⟩
      have hbdd : BddAbove {v | ∃ k < K, ∃ x ∈ (l.eval ρ).take K, ∃ acc ∈ gsupp pqAuthPrimIface
          (nativeAnsAG pqAuthPrimAnsBridge capG) (foldML (fun x acc => wireEval f (.cons x (.cons acc ρ)))
            (z.eval ρ) ((l.eval ρ).take k)),
          v = dynX (I := pqAuthPrimIface) (nativeAnsAG pqAuthPrimAnsBridge capG)
                (pqAuthSiteD w sW (cpaCanonQW B)) f (.cons x (.cons acc ρ))} :=
        ((Set.finite_Iio K).biUnion fun k _ => (List.finite_toSet _).biUnion fun x _ =>
          (pqAuthPrim_gsuppFiniteAllG capG _).image _).bddAbove.mono
          (by rintro _ ⟨k', hk', x', hx', acc', ha', rfl⟩
              exact Set.mem_biUnion (x := k') hk' (Set.mem_biUnion (x := x') hx' ⟨acc', ha', rfl⟩))
      exact (ih hQ (.cons x (.cons acc ρ))).trans
        (le_csSup hbdd ⟨k, hk, x, hx, acc, gsupp_canonAuthPrimC_sub W capG hCap (.foldM k l z f) hQ ρ ha, rfl⟩)

end ExactAndCanon

/-! ## 2. Sharp `opX` Bounds, `ZeroWorkB` / `ConstWorkB`, & Structural `dynX` Combinators -/

section DynXCombinators

theorem opX_bytesEq_le {w : Nat} (m n : ℕ+) (x y : List (BitVec 8)) :
    (pqAuthEMF w).opX (.bytesEq m n) (x, y) ≤ 139 * (min x.length y.length / w + 1) :=
  Computational.Proofs.WordRAM.Compile.Templates.BlobEqW.blobEqExtra_bytes_le w x y

theorem opX_bytesLt_le {w : Nat} (m n : ℕ+) (x y : List (BitVec 8)) :
    (pqAuthEMF w).opX (.bytesLtOp m n) (x, y) ≤ 63 * min x.length y.length + 86 := by
  have h1 := ltIters_le_left x y; have h2 := ltIters_le_right x y
  change ltExtra x y ≤ _; unfold ltExtra; omega

theorem opX_pbytesToBytes_eq (w : Nat) (k : ℕ+) (x : Bytes) :
    (pqAuthEMF w).opX (.pbytesToBytes k) x = 6 := rfl

theorem opX_pbytesTakeK_le (w : Nat) (n k : ℕ+) (x : Bytes) :
    (pqAuthEMF w).opX (.pbytesTakeK n k) x ≤ 38 * x.length + 66 := by
  change bx (CryptoVerification.E2E.ofU8 x).length ≤ _; simp [CryptoVerification.E2E.ofU8, bx]

theorem opX_pbytesCons_le (w : Nat) (b : UInt8) (k : ℕ+) (x : Bytes) :
    (pqAuthEMF w).opX (.pbytesCons b k) x ≤ 38 * x.length + 104 := by
  change bx (CryptoVerification.E2E.ofU8 x).length ≤ _
  simp only [CryptoVerification.E2E.ofU8, List.length_map, bx]; omega

theorem opX_pbytesCat_le (w : Nat) (m n : ℕ+) (x y : Bytes) :
    (pqAuthEMF w).opX (.pbytesCat m n) (x, y) ≤ 38 * (x.length + y.length) + 66 := by
  change bx ((CryptoVerification.E2E.ofU8 x).length + (CryptoVerification.E2E.ofU8 y).length) ≤ _
  simp [CryptoVerification.E2E.ofU8, bx]

private theorem mul_base_le_pow {b : Nat} (hb : 2 ≤ b) : ∀ k : Nat, b * k ≤ b ^ k
  | 0 => by simp
  | 1 => by simp
  | k + 2 =>
      calc b * (k + 2) ≤ b * (b * (k + 1)) :=
            Nat.mul_le_mul_left b ((by omega : k + 2 ≤ 2 * (k + 1)).trans (Nat.mul_le_mul_right _ hb))
        _ ≤ b * b ^ (k + 1) := Nat.mul_le_mul_left b (mul_base_le_pow hb (k + 1))
        _ = b ^ (k + 2) := Nat.pow_succ'.symm

theorem pbVarint_len_le (x : Nat) : (SignalPqxdh.pbVarint x).length ≤ x / 128 + 1 := by
  obtain ⟨_, _, _, hNS⟩ := Computational.Proofs.WordRAM.Compile.InlineVarintOps.pbVarint_facts x
  by_cases h2 : (SignalPqxdh.pbVarint x).length ≤ 1
  · omega
  · set k := (SignalPqxdh.pbVarint x).length - 2
    have hpow : (128 : Nat) ^ (k + 1) ≤ x :=
      calc (128 : Nat) ^ (k + 1) = 128 * 128 ^ k := Nat.pow_succ'
        _ ≤ (x / 128 ^ k) * 128 ^ k := Nat.mul_le_mul_right _ (hNS k (by omega))
        _ ≤ x := Nat.div_mul_le_self x _
    have := mul_base_le_pow (b := 128) (by decide) (k + 1); omega

theorem opX_pbVarint_le (w x : Nat) : (pqAuthEMF w).opX .pbVarint x ≤ x + 55 := by
  have htbl : pqAuthMFTbl w .pbVarint = some (Computational.Proofs.WordRAM.Compile.InlineVarintOps.varOp w
      (Computational.Proofs.WordRAM.Compile.InlineVarintOps.pbVarintSpec 0 Empty)) := rfl
  change (inlineE (pqAuthMFTbl w)).opX .pbVarint x ≤ _
  unfold inlineE; rw [withInlineE_opX_some _ _ htbl]
  have := pbVarint_len_le x; change 32 * (SignalPqxdh.pbVarint x).length + 23 ≤ _; omega

/-- Recognizer for `.op`-free `Expr pqAtomicOps` nodes (`exprWork f e ρ = 0` for all `f`, `ρ`). -/
abbrev ZeroWorkB {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) : Bool :=
  exprOpsB (fun _ => false) e

theorem exprWork_of_zeroWorkB {f : (o : AtomicPureOp) → (pqAtomicOps.dom o).denote → Nat}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ t)
    (h : ZeroWorkB e = true) (ρ : Env Γ) : exprWork f e ρ = 0 :=
  exprWork_eq_zero_of_opsB f e h ρ

/-- Recognizer for `O(1)`-time `AtomicPureOp` calls (`opX ≤ 5000` regardless of operand value). -/
@[expose] def ConstOpB : AtomicPureOp → Bool
  | .pbytesWiden _ _ | .bytesWiden _ _ | .pbytesToBytes _ | .bytesToPbytes _
  | .pbytesLen _ | .bytesLen _ | .pu32OfNat | .pu32ToU32 | .u32ToPu32 | .pu32Eq | .pu32Lit _ => true
  | .pbytesLit _ v | .bytesLit _ v => decide (v.length ≤ 36)
  | _ => false

theorem opX_of_constOpB {w : Nat} (hw : 64 ≤ w) (o : AtomicPureOp) (ho : ConstOpB o = true)
    (x : (pqAtomicOps.dom o).denote) : (pqAuthEMF w).opX o x ≤ 5000 := by
  have hLit : ∀ {s : List Bool} {o' : AtomicPureOp} {x' : (pqAtomicOps.dom o').denote},
      s.length ≤ 325 → pqAuthMFTbl w o' = some (litOp (O := pqAtomicOps) w s o') →
      (pqAuthEMF w).opX o' x' ≤ 5000 := fun {s _ _} hs htbl => by
    change (inlineE (pqAuthMFTbl w)).opX _ _ ≤ 5000
    unfold inlineE; rw [withInlineE_opX_some _ _ htbl]
    dsimp only [litOp]
    simp only [litWords, List.length_cons, packBits_length (by omega : 0 < w)]
    unfold wordsFor; simp only [show w ≠ 0 by omega, ↓reduceIte]
    have : (s.length + w - 1) / w < 7 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
    omega
  cases o <;> simp only [ConstOpB, Bool.false_eq_true, decide_eq_true_eq] at ho
  case pbytesWiden | bytesWiden | pbytesToBytes | bytesToPbytes | pu32ToU32 | u32ToPu32 =>
    change 6 ≤ 5000; decide
  case pbytesLen | bytesLen => change 13 ≤ 5000; decide
  case pu32OfNat => change 16 ≤ 5000; decide
  case pu32Eq =>
    have hb := Computational.Proofs.WordRAM.Compile.Templates.BlobEqW.blobEqExtra_le_min w 32 32
    have h0 : min 32 32 / w = 0 := Nat.div_eq_of_lt (by omega)
    change Computational.Proofs.WordRAM.Compile.Templates.BlobEqW.blobEqExtra w
      (@sEnc pqAtomicSig _ .pu32 x.1).length (@sEnc pqAtomicSig _ .pu32 x.2).length ≤ 5000
    rw [Computational.Proofs.WordRAM.Compile.InlineWordOps2.sEnc_pu32_length 0 Empty x.1,
      Computational.Proofs.WordRAM.Compile.InlineWordOps2.sEnc_pu32_length 0 Empty x.2]; omega
  case pu32Lit v =>
    have h := pqAuthEMF_opTableOKSize_opB w hw (.pu32Lit v) rfl x
    dsimp only [pqSz, _root_.ReductionDsl.Ops.ioW, Ty.io, AtomicSort.io, pqAtomicOps,
      _root_.ReductionDsl.atomicPureOps, AtomicPureOp.cost] at h; omega
  case pbytesLit k v =>
    have hlt : 9 * v.length + 1 < 2 ^ w :=
      (by omega : 9 * v.length + 1 ≤ 325).trans_lt ((by decide : 325 < 2 ^ 64).trans_le (Nat.pow_le_pow_right (by omega) hw))
    have hK : v.length ≤ pqLitK := by unfold pqLitK; omega
    exact hLit (by rw [sEnc_pbytes_length 0 Empty k v]; omega)
      (by simp only [pqAuthMFTbl, pqMFTbl, InlineTbl.orElse, show pqMFTbl0 w (.pbytesLit k v) = none from rfl,
            pqLitAllTbl, atomicLitTbl, hK, hlt, and_self, ↓reduceIte])
  case bytesLit k v =>
    have hlt : 9 * v.length + 1 < 2 ^ w :=
      (by omega : 9 * v.length + 1 ≤ 325).trans_lt ((by decide : 325 < 2 ^ 64).trans_le (Nat.pow_le_pow_right (by omega) hw))
    have hK : v.length ≤ pqLitK := by unfold pqLitK; omega
    exact hLit (by rw [sEnc_bytes_length 0 Empty k v]; omega)
      (by simp only [pqAuthMFTbl, pqMFTbl, InlineTbl.orElse, show pqMFTbl0 w (.bytesLit k v) = none from rfl,
            pqLitAllTbl, atomicLitTbl, hK, hlt, and_self, ↓reduceIte])

@[expose] def ConstWorkCount :
    {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} → Expr pqAtomicOps Γ t → Option Nat
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => some 0
  | _, _, .op o a => if ConstOpB o then Option.map (· + 1) (ConstWorkCount a) else none
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a =>
      ConstWorkCount a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b | _, _, .tget a b
  | _, _, .letE a b =>
      match ConstWorkCount a, ConstWorkCount b with | some ca, some cb => some (ca + cb) | _, _ => none
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b =>
      match ConstWorkCount c, ConstWorkCount a, ConstWorkCount b with
      | some cc, some ca, some cb => some (cc + max ca cb) | _, _, _ => none
  | _, _, .tset c a b =>
      match ConstWorkCount c, ConstWorkCount a, ConstWorkCount b with
      | some cc, some ca, some cb => some (cc + ca + cb) | _, _, _ => none
  | _, _, .findB K a b => if ZeroWorkB (.findB K a b) then some 0 else none
  | _, _, .anyB K a b => if ZeroWorkB (.anyB K a b) then some 0 else none
  | _, _, .mapB K a b => if ZeroWorkB (.mapB K a b) then some 0 else none
  | _, _, .foldrB K c a b => if ZeroWorkB (.foldrB K c a b) then some 0 else none

theorem exprWork_le_of_constWorkCount {w : Nat} (hw : 64 ≤ w) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ t) {c : Nat},
      ConstWorkCount e = some c → ∀ (ρ : Env Γ), exprWork (pqAuthEMF w).opX e ρ ≤ 5000 * c := by
  intro Γ t e; induction e with
  | var _ | unit | bool _ | nat _ | none | nil => intro c h _; cases h; exact Nat.zero_le _
  | op o a iha =>
      intro c h ρ; dsimp only [ConstWorkCount] at h; split_ifs at h with ho
      rcases ha : ConstWorkCount a with _ | ca <;> rw [ha] at h <;> cases h
      have := iha ha ρ; have := opX_of_constOpB hw o ho (a.eval ρ); simp only [exprWork]; omega
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact fun h ρ => ih h ρ
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
  | tget a b iha ihb | letE a b iha ihb =>
      intro c h ρ; dsimp only [ConstWorkCount] at h
      rcases ha : ConstWorkCount a with _ | ca <;> rcases hb : ConstWorkCount b with _ | cb <;>
        rw [ha, hb] at h <;> cases h
      have := iha ha ρ; have := ihb hb (by first | exact ρ | exact .cons (a.eval ρ) ρ)
      simp only [exprWork]; omega
  | ite d a b ihd iha ihb | tset d a b ihd iha ihb =>
      intro c h ρ; dsimp only [ConstWorkCount] at h
      rcases hd : ConstWorkCount d with _ | cd <;> rcases ha : ConstWorkCount a with _ | ca <;>
        rcases hb : ConstWorkCount b with _ | cb <;> rw [hd, ha, hb] at h <;> cases h
      have := ihd hd ρ; have := iha ha ρ; have := ihb hb ρ; simp only [exprWork]; omega
  | caseOpt d a b ihd iha ihb =>
      intro c h ρ; dsimp only [ConstWorkCount] at h
      rcases hd : ConstWorkCount d with _ | cd <;> rcases ha : ConstWorkCount a with _ | ca <;>
        rcases hb : ConstWorkCount b with _ | cb <;> rw [hd, ha, hb] at h <;> cases h
      have := ihd hd ρ; simp only [exprWork]
      rcases d.eval ρ with _ | v
      · have := iha ha ρ; simp only [Option.elim]; omega
      · have := ihb hb (.cons v ρ); simp only [Option.elim]; omega
  | caseSum d a b ihd iha ihb =>
      intro c h ρ; dsimp only [ConstWorkCount] at h
      rcases hd : ConstWorkCount d with _ | cd <;> rcases ha : ConstWorkCount a with _ | ca <;>
        rcases hb : ConstWorkCount b with _ | cb <;> rw [hd, ha, hb] at h <;> cases h
      have := ihd hd ρ; simp only [exprWork]
      rcases d.eval ρ with v | v
      · have := iha ha (.cons v ρ); simp only [Sum.elim]; omega
      · have := ihb hb (.cons v ρ); simp only [Sum.elim]; omega
  | findB _ _ _ _ _ | anyB _ _ _ _ _ | mapB _ _ _ _ _ | foldrB _ _ _ _ _ _ _ =>
      intro c h ρ; dsimp only [ConstWorkCount] at h; split_ifs at h with hz; cases h
      rw [exprWork_of_zeroWorkB _ hz ρ]

/-! ### Reusable `exprWork` bounds on `AuthPrfBase` composite expressions -/

theorem exprWork_bytesBeq_le {w : Nat} (m : ℕ+)
    {Γ : List (Ty pqSig)} (a b : Expr pqxdhOps Γ (LB m)) (ρ : Env (embedCtx Γ)) :
    exprWork (pqAuthEMF w).opX
        (mapExpr (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesBeq m a b)) ρ ≤
      exprWork (pqAuthEMF w).opX (mapExpr a) ρ + exprWork (pqAuthEMF w).opX (mapExpr b) ρ +
      139 * (min ((mapExpr a).eval ρ).length ((mapExpr b).eval ρ).length / w + 1) := by
  have := opX_pbytesEq_le (w := w) m m ((mapExpr a).eval ρ) ((mapExpr b).eval ρ)
  change (exprWork (pqAuthEMF w).opX (mapExpr a) ρ + exprWork (pqAuthEMF w).opX (mapExpr b) ρ) +
    (pqAuthEMF w).opX (.pbytesEq m m) ((mapExpr a).eval ρ, (mapExpr b).eval ρ) ≤ _; omega

theorem exprWork_saltBytesE_le {w : Nat} (hw : 64 ≤ w)
    {Γ : List (Ty pqSig)} (o : Expr pqxdhOps Γ (.opt (LB 32))) (ρ : Env (embedCtx Γ))
    (ho : exprWork (pqAuthEMF w).opX (mapExpr o) ρ = 0) :
    exprWork (pqAuthEMF w).opX
        (mapExpr (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.saltBytesE o)) ρ ≤
      76 * (Option.elim ((mapExpr o).eval ρ) 0 List.length) + 12000 := by
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.saltBytesE,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eCaseOpt,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.takeKB,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.catB,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.litB,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext.wk,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext.refl,
    pqxdhOps, _root_.ReductionDsl.Ops.sum, Sum.elim, SignalPqxdh.LegacyCosted.pqBytesOps,
    mapExpr, mapOpExpr, embedVar, aop, exprWork, Expr.eval, pqAtomicOps,
    _root_.ReductionDsl.atomicPureOps, AtomicPureOp.eval]
  rw [ho]; have hlit := opX_of_constOpB hw (.pbytesLit 32 (List.replicate 32 0)) (by decide) ()
  rcases (mapExpr o).eval ρ with _ | bs
  · dsimp only [Option.elim]; omega
  · simp only [Option.elim, Env.get]; let bsL : List UInt8 := bs
    have hcat := opX_pbytesCat_le w 32 32 bsL (List.replicate 32 0)
    have htk := opX_pbytesTakeK_le w 64 32 (bsL ++ List.replicate 32 0)
    simp only [List.length_append, List.length_replicate] at hcat htk
    change 0 + (((0 + (0 + (pqAuthEMF w).opX (.pbytesLit 32 _) ())) +
        (pqAuthEMF w).opX (.pbytesCat 32 32) (bsL, _)) +
      (pqAuthEMF w).opX (.pbytesTakeK 64 32) (bsL ++ _)) ≤ 76 * bsL.length + 12000; omega

theorem exprWork_sameSaltKeyE_le {w : Nat} (hw : 64 ≤ w)
    {Γ : List (Ty pqSig)} (a b : Expr pqxdhOps Γ (.opt (LB 32))) (ρ : Env (embedCtx Γ))
    (ha : exprWork (pqAuthEMF w).opX (mapExpr a) ρ = 0)
    (hb : exprWork (pqAuthEMF w).opX (mapExpr b) ρ = 0) :
    exprWork (pqAuthEMF w).opX
        (mapExpr (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sameSaltKeyE a b)) ρ ≤
      76 * (Option.elim ((mapExpr a).eval ρ) 0 List.length) +
      76 * (Option.elim ((mapExpr b).eval ρ) 0 List.length) + 25000 := by
  have heq := exprWork_bytesBeq_le (w := w) 32
    (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.saltBytesE a)
    (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.saltBytesE b) ρ
  have hsa := exprWork_saltBytesE_le hw a ρ ha; have hsb := exprWork_saltBytesE_le hw b ρ hb
  have hlen : ((mapExpr (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.saltBytesE a)).eval ρ).length ≤ 32 := by
    dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.saltBytesE,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eCaseOpt,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.takeKB,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.catB,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.litB,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext.wk,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext.refl,
      pqxdhOps, _root_.ReductionDsl.Ops.sum, Sum.elim, SignalPqxdh.LegacyCosted.pqBytesOps,
      mapExpr, mapOpExpr, embedVar, aop, Expr.eval, pqAtomicOps,
      _root_.ReductionDsl.atomicPureOps, AtomicPureOp.eval]
    rcases (mapExpr a).eval ρ with _ | bs
    · simp only [List.length_replicate]; exact le_rfl
    · simp only [Env.get]; exact List.length_take_le _ _
  have hmin : min ((mapExpr (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.saltBytesE a)).eval ρ).length
      ((mapExpr (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.saltBytesE b)).eval ρ).length / w = 0 :=
    Nat.div_eq_of_lt (((Nat.min_le_left _ _).trans hlen).trans_lt (by omega))
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sameSaltKeyE]; rw [hmin] at heq; omega

theorem exprWork_buildSecretsE_le {w : Nat} (hw : 64 ≤ w)
    {Γ : List (Ty pqSig)} (dh1 dh2 dh3 : Expr pqxdhOps Γ (LB 32))
    (dh4? : Expr pqxdhOps Γ (.opt (LB 32))) (ss : Expr pqxdhOps Γ (LB 32))
    (ρ : Env (embedCtx Γ))
    (h1 : exprWork (pqAuthEMF w).opX (mapExpr dh1) ρ = 0)
    (h2 : exprWork (pqAuthEMF w).opX (mapExpr dh2) ρ = 0)
    (h3 : exprWork (pqAuthEMF w).opX (mapExpr dh3) ρ = 0)
    (h4 : exprWork (pqAuthEMF w).opX (mapExpr dh4?) ρ = 0)
    (h5 : exprWork (pqAuthEMF w).opX (mapExpr ss) ρ = 0) :
    exprWork (pqAuthEMF w).opX
        (mapExpr (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.buildSecretsE dh1 dh2 dh3 dh4? ss)) ρ ≤
      190 * (((mapExpr dh1).eval ρ).length + ((mapExpr dh2).eval ρ).length +
        ((mapExpr dh3).eval ρ).length + Option.elim ((mapExpr dh4?).eval ρ) 0 List.length +
        ((mapExpr ss).eval ρ).length) + 20000 := by
  have hlit := opX_of_constOpB hw (.pbytesLit 32 SignalPqxdh.F_X25519) (by decide) ()
  have hF : SignalPqxdh.F_X25519.length = 32 := by decide
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.buildSecretsE,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eLet2,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eCaseOpt,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eLet,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.widenB,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.catB,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.litB,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext.wk,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext.refl,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext.step,
    pqxdhOps, _root_.ReductionDsl.Ops.sum, Sum.elim, SignalPqxdh.LegacyCosted.pqBytesOps,
    mapExpr, mapOpExpr, embedVar, aop, exprWork, Expr.eval, pqAtomicOps,
    _root_.ReductionDsl.atomicPureOps, AtomicPureOp.eval]
  rw [h1, h2, h3, h4, h5]; simp only [Env.get, Nat.zero_add, Nat.add_zero]
  set v1 : List UInt8 := (mapExpr dh1).eval ρ; set v2 : List UInt8 := (mapExpr dh2).eval ρ
  set v3 : List UInt8 := (mapExpr dh3).eval ρ; set v5 : List UInt8 := (mapExpr ss).eval ρ
  have hc1 := opX_pbytesCat_le w 32 32 SignalPqxdh.F_X25519 v1
  have hc2 := opX_pbytesCat_le w 64 32 (SignalPqxdh.F_X25519 ++ v1) v2
  have hc3 := opX_pbytesCat_le w 96 32 ((SignalPqxdh.F_X25519 ++ v1) ++ v2) v3
  rcases ((mapExpr dh4?).eval ρ : Option (List UInt8)) with _ | v4
  · simp only [Option.elim]
    have hc4 := opX_pbytesCat_le w 128 32 (((SignalPqxdh.F_X25519 ++ v1) ++ v2) ++ v3) v5
    have := opX_pbytesWiden_eq w 160 32 ((((SignalPqxdh.F_X25519 ++ v1) ++ v2) ++ v3) ++ v5)
    simp only [List.length_append, hF] at hc1 hc2 hc3 hc4; omega
  · simp only [Option.elim]; let v4L : List UInt8 := v4
    have hc4 := opX_pbytesCat_le w 128 32 (((SignalPqxdh.F_X25519 ++ v1) ++ v2) ++ v3) v4L
    have hc5 := opX_pbytesCat_le w 160 32 ((((SignalPqxdh.F_X25519 ++ v1) ++ v2) ++ v3) ++ v4L) v5
    simp only [List.length_append, hF] at hc1 hc2 hc3 hc4 hc5
    change ((((((pqAuthEMF w).opX (.pbytesLit 32 SignalPqxdh.F_X25519) () +
        (pqAuthEMF w).opX (.pbytesCat 32 32) (SignalPqxdh.F_X25519, v1)) +
        (pqAuthEMF w).opX (.pbytesCat 64 32) (SignalPqxdh.F_X25519 ++ v1, v2)) +
        (pqAuthEMF w).opX (.pbytesCat 96 32) ((SignalPqxdh.F_X25519 ++ v1) ++ v2, v3)) +
        (pqAuthEMF w).opX (.pbytesCat 128 32) (((SignalPqxdh.F_X25519 ++ v1) ++ v2) ++ v3, v4L)) +
        (pqAuthEMF w).opX (.pbytesCat 160 32) ((((SignalPqxdh.F_X25519 ++ v1) ++ v2) ++ v3) ++ v4L, v5)) ≤
      190 * (v1.length + v2.length + v3.length + v4L.length + v5.length) + 20000; omega

theorem exprWork_firstMsgADE_le {w : Nat} (hw : 64 ≤ w)
    {Γ : List (Ty pqSig)} (ikA ikB eph : Expr pqxdhOps Γ (LB 32))
    (pq : Expr pqxdhOps Γ (LB authMaxWireLen)) (ρ : Env (embedCtx Γ))
    (hA : exprWork (pqAuthEMF w).opX (mapExpr ikA) ρ = 0)
    (hB : exprWork (pqAuthEMF w).opX (mapExpr ikB) ρ = 0)
    (hE : exprWork (pqAuthEMF w).opX (mapExpr eph) ρ = 0)
    (hP : exprWork (pqAuthEMF w).opX (mapExpr pq) ρ = 0) :
    exprWork (pqAuthEMF w).opX
        (mapExpr (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.firstMsgADE ikA ikB eph pq)) ρ ≤
      500 * (((mapExpr ikA).eval ρ).length + ((mapExpr ikB).eval ρ).length +
        ((mapExpr eph).eval ρ).length + ((mapExpr pq).eval ρ).length) + 50000 := by
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.firstMsgADE,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.catB,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesCons,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesVarint,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesLen,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.litB,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.encEC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.natEq,
    pqxdhOps, _root_.ReductionDsl.Ops.sum, Sum.elim, SignalPqxdh.LegacyCosted.pqBytesOps,
    mapExpr, mapOpExpr, embedVar, aop, exprWork, Expr.eval, pqAtomicOps,
    _root_.ReductionDsl.atomicPureOps, AtomicPureOp.eval]
  rw [hA, hB, hE, hP]; simp only [Env.get, Nat.zero_add, Nat.add_zero]
  let vA : List UInt8 := (mapExpr ikA).eval ρ; let vB : List UInt8 := (mapExpr ikB).eval ρ
  let vE : List UInt8 := (mapExpr eph).eval ρ; let vP : List UInt8 := (mapExpr pq).eval ρ
  let pAB := (SignalPqxdh.TAG_EC_DJB :: vA) ++ (SignalPqxdh.TAG_EC_DJB :: vB)
  let pEv := SignalPqxdh.pbVarint (SignalPqxdh.TAG_EC_DJB :: vE).length ++ (SignalPqxdh.TAG_EC_DJB :: vE)
  let pE := ((8 * 1 + 2 : Nat).toUInt8) :: pEv
  let pPre := ((pAB ++ [0x44]) ++ pE) ++ [0x10, 0x00, 0x18, 0x00]
  let pTail := if decide (vP.length = 0) = true then ([] : List UInt8)
    else ((8 * 5 + 2 : Nat).toUInt8) :: (SignalPqxdh.pbVarint vP.length ++ vP)
  have hcA := opX_pbytesCons_le w SignalPqxdh.TAG_EC_DJB 32 vA
  have hcB := opX_pbytesCons_le w SignalPqxdh.TAG_EC_DJB 32 vB
  have hcE := opX_pbytesCons_le w SignalPqxdh.TAG_EC_DJB 32 vE
  have hcat1 := opX_pbytesCat_le w 33 33 (SignalPqxdh.TAG_EC_DJB :: vA) (SignalPqxdh.TAG_EC_DJB :: vB)
  have hlit1 := opX_of_constOpB hw (.pbytesLit 1 [0x44]) (by decide) ()
  have hcat2 := opX_pbytesCat_le w 66 1 pAB [0x44]
  have hlenE := opX_of_constOpB hw (.pbytesLen 33) (by decide) (SignalPqxdh.TAG_EC_DJB :: vE)
  have hvarE := opX_pbVarint_le w (SignalPqxdh.TAG_EC_DJB :: vE).length
  have hveE_len := pbVarint_len_le (SignalPqxdh.TAG_EC_DJB :: vE).length
  have hcat3 := opX_pbytesCat_le w 10 33 (SignalPqxdh.pbVarint (SignalPqxdh.TAG_EC_DJB :: vE).length) (SignalPqxdh.TAG_EC_DJB :: vE)
  have hcons3 := opX_pbytesCons_le w ((8 * 1 + 2 : Nat).toUInt8) 43 pEv
  have hcat4 := opX_pbytesCat_le w 67 44 (pAB ++ [0x44]) pE
  have hlit4 := opX_of_constOpB hw (.pbytesLit 4 [0x10, 0x00, 0x18, 0x00]) (by decide) ()
  have hcat5 := opX_pbytesCat_le w 111 4 ((pAB ++ [0x44]) ++ pE) [0x10, 0x00, 0x18, 0x00]
  have hlenP := opX_of_constOpB hw (.pbytesLen authMaxWireLen) (by decide) vP
  have hlitEmpty := opX_of_constOpB hw (.pbytesLit 8203 []) (by decide) ()
  have hvarP := opX_pbVarint_le w vP.length
  have hveP_len := pbVarint_len_le vP.length
  have hcatP := opX_pbytesCat_le w 10 authMaxWireLen (SignalPqxdh.pbVarint vP.length) vP
  have hconsP := opX_pbytesCons_le w ((8 * 5 + 2 : Nat).toUInt8) 8202 (SignalPqxdh.pbVarint vP.length ++ vP)
  have hcat6 := opX_pbytesCat_le w 115 8203 pPre pTail
  have hpAB_len : pAB.length = vA.length + vB.length + 2 := by simp only [pAB, List.length_append, List.length_cons]; omega
  have hpEv_len : pEv.length = (SignalPqxdh.pbVarint (SignalPqxdh.TAG_EC_DJB :: vE).length).length + vE.length + 1 := by
    simp only [pEv, List.length_append, List.length_cons]; omega
  have hpE_len : pE.length = pEv.length + 1 := rfl
  have hpPre_len : pPre.length = pAB.length + 1 + pE.length + 4 := by simp only [pPre, List.length_append, List.length_cons, List.length_nil]
  have hpTail_len : pTail.length ≤ 1 + (SignalPqxdh.pbVarint vP.length).length + vP.length := by
    dsimp only [pTail]; split_ifs <;> simp only [List.length_cons, List.length_append, List.length_nil] <;> omega
  have hEvE : (SignalPqxdh.TAG_EC_DJB :: vE).length = vE.length + 1 := rfl
  simp only [List.length_cons, List.length_append, List.length_nil] at hcat1 hcat2 hcat4 hcat5 hcatP hconsP
  change (((((((pqAuthEMF w).opX (.pbytesCons SignalPqxdh.TAG_EC_DJB 32) vA +
      (pqAuthEMF w).opX (.pbytesCons SignalPqxdh.TAG_EC_DJB 32) vB +
      (pqAuthEMF w).opX (.pbytesCat 33 33) (SignalPqxdh.TAG_EC_DJB :: vA, SignalPqxdh.TAG_EC_DJB :: vB)) +
      (pqAuthEMF w).opX (.pbytesLit 1 [0x44]) ()) +
      (pqAuthEMF w).opX (.pbytesCat 66 1) (pAB, [0x44])) +
      ((pqAuthEMF w).opX (.pbytesCons SignalPqxdh.TAG_EC_DJB 32) vE +
        (((pqAuthEMF w).opX (.pbytesLen 33) (SignalPqxdh.TAG_EC_DJB :: vE) +
          (pqAuthEMF w).opX .pbVarint (SignalPqxdh.TAG_EC_DJB :: vE).length) +
          (pqAuthEMF w).opX (.pbytesCat 10 33) (SignalPqxdh.pbVarint (SignalPqxdh.TAG_EC_DJB :: vE).length, SignalPqxdh.TAG_EC_DJB :: vE)) +
        (pqAuthEMF w).opX (.pbytesCons ((8 * 1 + 2 : Nat).toUInt8) 43) pEv)) +
      (pqAuthEMF w).opX (.pbytesCat 67 44) (pAB ++ [0x44], pE)) +
      (pqAuthEMF w).opX (.pbytesLit 4 [0x10, 0x00, 0x18, 0x00]) () +
      (pqAuthEMF w).opX (.pbytesCat 111 4) ((pAB ++ [0x44]) ++ pE, [0x10, 0x00, 0x18, 0x00])) +
      ((pqAuthEMF w).opX (.pbytesLen authMaxWireLen) vP +
        max ((pqAuthEMF w).opX (.pbytesLit 8203 []) ())
          (((pqAuthEMF w).opX (.pbytesLen authMaxWireLen) vP + (pqAuthEMF w).opX .pbVarint vP.length) +
            (pqAuthEMF w).opX (.pbytesCat 10 authMaxWireLen) (SignalPqxdh.pbVarint vP.length, vP) +
            (pqAuthEMF w).opX (.pbytesCons ((8 * 5 + 2 : Nat).toUInt8) 8202) (SignalPqxdh.pbVarint vP.length ++ vP))) +
      (pqAuthEMF w).opX (.pbytesCat 115 8203) (pPre, pTail) ≤
      500 * (vA.length + vB.length + vE.length + vP.length) + 50000
  have : max ((pqAuthEMF w).opX (.pbytesLit 8203 []) ())
      (((pqAuthEMF w).opX (.pbytesLen authMaxWireLen) vP + (pqAuthEMF w).opX .pbVarint vP.length) +
        (pqAuthEMF w).opX (.pbytesCat 10 authMaxWireLen) (SignalPqxdh.pbVarint vP.length, vP) +
        (pqAuthEMF w).opX (.pbytesCons ((8 * 5 + 2 : Nat).toUInt8) 8202) (SignalPqxdh.pbVarint vP.length ++ vP)) ≤
      80 * vP.length + 10000 := max_le (by omega) (by omega)
  omega

theorem firstMsgADE_len_le {Γ : List (Ty pqSig)} (ikA ikB eph : Expr pqxdhOps Γ (LB 32))
    (pq : Expr pqxdhOps Γ (LB authMaxWireLen)) (ρ : Env (embedCtx Γ)) :
    ((mapExpr (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.firstMsgADE ikA ikB eph pq)).eval ρ).length ≤
      ((mapExpr ikA).eval ρ).length + ((mapExpr ikB).eval ρ).length +
      2 * ((mapExpr eph).eval ρ).length + 2 * ((mapExpr pq).eval ρ).length + 20 := by
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.firstMsgADE,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.catB,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesCons,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesVarint,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesLen,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.litB,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.encEC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.natEq,
    pqxdhOps, _root_.ReductionDsl.Ops.sum, Sum.elim, SignalPqxdh.LegacyCosted.pqBytesOps,
    mapExpr, mapOpExpr, embedVar, aop, Expr.eval, pqAtomicOps,
    _root_.ReductionDsl.atomicPureOps, AtomicPureOp.eval, Env.get]
  let vA : List UInt8 := (mapExpr ikA).eval ρ; let vB : List UInt8 := (mapExpr ikB).eval ρ
  let vE : List UInt8 := (mapExpr eph).eval ρ; let vP : List UInt8 := (mapExpr pq).eval ρ
  change ((((((SignalPqxdh.TAG_EC_DJB :: vA) ++ (SignalPqxdh.TAG_EC_DJB :: vB)) ++ [0x44]) ++
      (((8 * 1 + 2 : Nat).toUInt8) :: (SignalPqxdh.pbVarint (SignalPqxdh.TAG_EC_DJB :: vE).length ++
        (SignalPqxdh.TAG_EC_DJB :: vE)))) ++ [0x10, 0x00, 0x18, 0x00]) ++
      (if decide (vP.length = 0) = true then ([] : List UInt8)
       else ((8 * 5 + 2 : Nat).toUInt8) :: (SignalPqxdh.pbVarint vP.length ++ vP))).length ≤
    vA.length + vB.length + 2 * vE.length + 2 * vP.length + 20
  have hvE := pbVarint_len_le (SignalPqxdh.TAG_EC_DJB :: vE).length
  have hvP := pbVarint_len_le vP.length; simp only [List.length_cons] at hvE
  split_ifs <;> simp only [List.length_append, List.length_cons, List.length_nil] <;> omega

theorem buildSecretsE_len_le {Γ : List (Ty pqSig)} (dh1 dh2 dh3 : Expr pqxdhOps Γ (LB 32))
    (dh4? : Expr pqxdhOps Γ (.opt (LB 32))) (ss : Expr pqxdhOps Γ (LB 32)) (ρ : Env (embedCtx Γ)) :
    ((mapExpr (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.buildSecretsE dh1 dh2 dh3 dh4? ss)).eval ρ).length =
      32 + ((mapExpr dh1).eval ρ).length + ((mapExpr dh2).eval ρ).length +
      ((mapExpr dh3).eval ρ).length + Option.elim ((mapExpr dh4?).eval ρ) 0 List.length +
      ((mapExpr ss).eval ρ).length := by
  have hF : SignalPqxdh.F_X25519.length = 32 := by decide
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.buildSecretsE,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eLet2,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eCaseOpt,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eLet,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.widenB,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.catB,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.litB,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext.wk,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext.refl,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext.step,
    pqxdhOps, _root_.ReductionDsl.Ops.sum, Sum.elim, SignalPqxdh.LegacyCosted.pqBytesOps,
    mapExpr, mapOpExpr, embedVar, aop, Expr.eval, pqAtomicOps,
    _root_.ReductionDsl.atomicPureOps, AtomicPureOp.eval, embedTy,
    Computational.Proofs.SignalPqxdh.AtomicLift.embedSort, SignalPqxdh.LegacyCosted.B,
    _root_.ReductionDsl.PB, pqAtomicSig, _root_.ReductionDsl.atomicSig, Ty.denote,
    _root_.ReductionDsl.AtomicSort.den, Bytes]
  simp only [Env.get]
  rcases ((mapExpr dh4?).eval ρ : Option (List UInt8)) with _ | _
  · simp only [Option.elim, List.length_append, hF, Nat.add_zero]
  · simp only [Option.elim, List.length_append, hF]

/-! ### Compositional `dynX` upper-bound combinators -/

section GenericDynX

variable {A : AnsPred pqAuthPrimIface} {W : SiteD pqAtomicOps pqAuthPrimIface}

theorem dynX_ret_le {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) (ρ : Env Γ) {M : Nat} (he : exprWork W.f e ρ ≤ M) :
    dynX (I := pqAuthPrimIface) A W (.ret e) ρ ≤ M := he

theorem dynX_bind_le {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ a)
    (k : Comp pqAtomicOps pqAuthPrimIface (a :: Γ) b) (ρ : Env Γ) {M₁ M₂ : Nat}
    (hc : dynX (I := pqAuthPrimIface) A W c ρ ≤ M₁)
    (hk : ∀ x ∈ gsupp pqAuthPrimIface A (wireEval c ρ),
      dynX (I := pqAuthPrimIface) A W k (.cons x ρ) ≤ M₂) :
    dynX (I := pqAuthPrimIface) A W (.bind c k) ρ ≤ M₁ + M₂ :=
  AutoPqCanonMiscDynX.dynX_bind_le hc hk

theorem dynX_bind_ret_le {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ a) (k : Comp pqAtomicOps pqAuthPrimIface (a :: Γ) b) (ρ : Env Γ)
    {M₀ M₁ : Nat} (he : exprWork W.f e ρ ≤ M₀)
    (hk : dynX (I := pqAuthPrimIface) A W k (.cons (e.eval ρ) ρ) ≤ M₁) :
    dynX (I := pqAuthPrimIface) A W (.bind (.ret e) k) ρ ≤ M₀ + M₁ :=
  AutoPqCanonMiscDynX.dynX_bind_ret_le he hk

theorem dynX_caseSum_le {Γ : List (Ty pqAtomicSig)} {a b t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ (.sum a b)) (l : Comp pqAtomicOps pqAuthPrimIface (a :: Γ) t)
    (r : Comp pqAtomicOps pqAuthPrimIface (b :: Γ) t) (ρ : Env Γ) {Me M : Nat}
    (he : exprWork W.f e ρ ≤ Me)
    (hl : ∀ v, e.eval ρ = .inl v → dynX (I := pqAuthPrimIface) A W l (.cons v ρ) ≤ M)
    (hr : ∀ v, e.eval ρ = .inr v → dynX (I := pqAuthPrimIface) A W r (.cons v ρ) ≤ M) :
    dynX (I := pqAuthPrimIface) A W (.caseSum e l r) ρ ≤ Me + M :=
  AutoPqCanonMiscDynX.dynX_caseSum_le he hl hr

theorem dynX_shadowArmC_le {a σR sh r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (arm : Comp pqAtomicOps pqAuthPrimIface (a :: σR :: Γ) (.prod r σR))
    (va : a.denote) (s : (Ty.prod σR sh).denote) (ρ : Env Γ) {M : Nat}
    (harm : dynX (I := pqAuthPrimIface) A W arm (.cons va (.cons s.1 ρ)) ≤ M) :
    dynX (I := pqAuthPrimIface) A W (shadowArmC arm) (.cons va (.cons s ρ)) ≤ M :=
  AutoPqCanonMiscDynX.dynX_shadowArmC_le arm va s ρ harm

theorem dynX_liftAuthPrim1_le {a r : Ty pqSig} (c : Comp pqxdhOps pqPrimIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ) {Me Mc : Nat}
    (he : exprWork W.f e ρ ≤ Me)
    (hc : dynX (I := pqAuthPrimIface) A W (mapComp tlAuthPrim c) (.cons (e.eval ρ) .nil) ≤ Mc) :
    dynX (I := pqAuthPrimIface) A W (liftAuthPrim1 c e) ρ ≤ Me + Mc := by
  dsimp only [liftAuthPrim1]
  refine AutoPqCanonMiscDynX.dynX_bind_ret_le he ?_
  rw [dynX_compRename_of_get (mapComp tlAuthPrim c) dropShadow0 (.cons (e.eval ρ) .nil)
    (.cons (e.eval ρ) ρ) (fun v => by cases v with | zero => rfl | succ u => nomatch u)]
  exact hc

theorem gsupp_liftAuthPrim1_eq {a r : Ty pqSig} (c : Comp pqxdhOps pqPrimIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ) :
    gsupp pqAuthPrimIface A (wireEval (liftAuthPrim1 c e) ρ) =
    gsupp pqAuthPrimIface A (wireEval (mapComp tlAuthPrim c) (.cons (e.eval ρ) .nil)) := by
  dsimp only [liftAuthPrim1, wireEval]
  rw [pure_bind, wireEval_rename (mapComp tlAuthPrim c) dropShadow0 (.cons (e.eval ρ) .nil)
    (.cons (e.eval ρ) ρ) (fun u => by cases u with | zero => rfl | succ u' => nomatch u')]

theorem dynX_dispatchAuthQ_eq {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig}
    (qE : Expr pqAtomicOps Γ authQueryAtomicTy)
    (armInitPrin armCorrupt : Comp pqAtomicOps pqAuthPrimIface (.nat :: Γ) out)
    (armGenSpk : Comp pqAtomicOps pqAuthPrimIface (.prod .nat .nat :: Γ) out)
    (armGenOpk : Comp pqAtomicOps pqAuthPrimIface (.prod .nat (.prod .nat .nat) :: Γ) out)
    (armSendOpk armSendNoOpk : Comp pqAtomicOps pqAuthPrimIface (authSendQAtomicTy :: Γ) out)
    (armRecvOpk armRecvNoOpk : Comp pqAtomicOps pqAuthPrimIface (authRecvQAtomicTy :: Γ) out)
    (armRo : Comp pqAtomicOps pqAuthPrimIface (PB 192 :: Γ) out)
    (armRoRoot : Comp pqAtomicOps pqAuthPrimIface (.prod (PB 32) (PB 32) :: Γ) out)
    (armRevealDh : Comp pqAtomicOps pqAuthPrimIface (.unit :: Γ) out)
    (armRegister : Comp pqAtomicOps pqAuthPrimIface (PB 32 :: Γ) out)
    (ρ : Env Γ) (hqE : exprWork W.f qE ρ = 0) :
    dynX (I := pqAuthPrimIface) A W
      (dispatchAuthQ qE armInitPrin armCorrupt armGenSpk armGenOpk
        armSendOpk armSendNoOpk armRecvOpk armRecvNoOpk armRo armRoRoot armRevealDh armRegister) ρ =
    match qE.eval ρ with
    | .inl u => dynX (I := pqAuthPrimIface) A W armInitPrin (.cons u ρ)
    | .inr (.inl u) => dynX (I := pqAuthPrimIface) A W armCorrupt (.cons u ρ)
    | .inr (.inr (.inl x)) => dynX (I := pqAuthPrimIface) A W armGenSpk (.cons x ρ)
    | .inr (.inr (.inr (.inl x))) => dynX (I := pqAuthPrimIface) A W armGenOpk (.cons x ρ)
    | .inr (.inr (.inr (.inr (.inl x)))) => dynX (I := pqAuthPrimIface) A W armSendOpk (.cons x ρ)
    | .inr (.inr (.inr (.inr (.inr (.inl x))))) => dynX (I := pqAuthPrimIface) A W armSendNoOpk (.cons x ρ)
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))) => dynX (I := pqAuthPrimIface) A W armRecvOpk (.cons x ρ)
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))) => dynX (I := pqAuthPrimIface) A W armRecvNoOpk (.cons x ρ)
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))) => dynX (I := pqAuthPrimIface) A W armRo (.cons x ρ)
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))))) => dynX (I := pqAuthPrimIface) A W armRoRoot (.cons x ρ)
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))))) => dynX (I := pqAuthPrimIface) A W armRevealDh (.cons x ρ)
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr x)))))))))) => dynX (I := pqAuthPrimIface) A W armRegister (.cons x ρ) :=
  AutoPqCanonMiscDynX.dynX_dispatchAuthQ_eq qE armInitPrin armCorrupt armGenSpk armGenOpk
    armSendOpk armSendNoOpk armRecvOpk armRecvNoOpk armRo armRoRoot armRevealDh armRegister ρ hqE

end GenericDynX

/-! ### Per-tag `cpaCanonQW B` bounds for all `AuthPTag`s used in `Auth.cpa` -/

section PerTagQueryBounds

variable {qW : (g : AuthPTag) → g.dom.denote → Nat} (B : CpaQueryBnd qW)

private theorem cpaCanonQW_le (g : AuthPTag) (x : g.dom.denote) {Lq : Nat}
    (hL : (BitCodec.encode (pqAuthPrimAnsBridge.toQ g x)).length ≤ Lq) :
    cpaCanonQW B g x ≤ B.κq * Lq + B.capQ g + (B.cQ + 24) :=
  Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left B.κq hL) _) _

private theorem cpaQW_enc1 (g : AuthPTag) (x : g.dom.denote) (idx : Nat) (b1 : Bytes) {c : Nat}
    (hIdx : (BitCodec.encode idx).length ≤ c)
    (hEq : BitCodec.encode (pqAuthPrimAnsBridge.toQ g x) = BitCodec.encode idx ++ BitCodec.encode b1) :
    cpaCanonQW B g x ≤ B.κq * (9 * b1.length + (c + 1)) + B.capQ g + (B.cQ + 24) :=
  cpaCanonQW_le B g x (by rw [hEq, List.length_append, bytes_encode_length]; omega)

private theorem cpaQW_enc2 (g : AuthPTag) (x : g.dom.denote) (idx : Nat) (b1 b2 : Bytes) {c : Nat}
    (hIdx : (BitCodec.encode idx).length ≤ c)
    (hEq : BitCodec.encode (pqAuthPrimAnsBridge.toQ g x) =
      BitCodec.encode idx ++ BitCodec.encode b1 ++ BitCodec.encode b2) :
    cpaCanonQW B g x ≤ B.κq * (9 * b1.length + 9 * b2.length + (c + 2)) + B.capQ g + (B.cQ + 24) :=
  cpaCanonQW_le B g x (by rw [hEq]; simp only [List.length_append, bytes_encode_length]; omega)

private theorem cpaQW_enc3 (g : AuthPTag) (x : g.dom.denote) (idx : Nat) (b1 b2 b3 : Bytes) {c : Nat}
    (hIdx : (BitCodec.encode idx).length ≤ c)
    (hEq : BitCodec.encode (pqAuthPrimAnsBridge.toQ g x) =
      BitCodec.encode idx ++ BitCodec.encode b1 ++ BitCodec.encode b2 ++ BitCodec.encode b3) :
    cpaCanonQW B g x ≤ B.κq * (9 * b1.length + 9 * b2.length + 9 * b3.length + (c + 3)) + B.capQ g + (B.cQ + 24) :=
  cpaCanonQW_le B g x (by rw [hEq]; simp only [List.length_append, bytes_encode_length]; omega)

private theorem cpaQW_enc5 (g : AuthPTag) (x : g.dom.denote) (idx : Nat)
    (b1 b2 b3 b4 b5 : Bytes) {c : Nat} (hIdx : (BitCodec.encode idx).length ≤ c)
    (hEq : BitCodec.encode (pqAuthPrimAnsBridge.toQ g x) =
      BitCodec.encode idx ++ (BitCodec.encode b1 ++ BitCodec.encode b2 ++ BitCodec.encode b3) ++
        BitCodec.encode b4 ++ BitCodec.encode b5) :
    cpaCanonQW B g x ≤ B.κq * (9 * b1.length + 9 * b2.length + 9 * b3.length + 9 * b4.length + 9 * b5.length + (c + 5)) +
      B.capQ g + (B.cQ + 24) :=
  cpaCanonQW_le B g x (by rw [hEq]; simp only [List.length_append, bytes_encode_length]; omega)

theorem cpaQW_pow8_le (pk : Bytes) :
    cpaCanonQW B (.inl .pow8) pk ≤ B.κq * (9 * pk.length + 11) + B.capQ (.inl .pow8) + (B.cQ + 24) :=
  cpaQW_enc1 B (.inl .pow8) pk 3 pk (ptagIdx_encode_len_le .pow8) rfl

theorem cpaQW_x25519Base_le (sk : Bytes) :
    cpaCanonQW B (.inl .x25519Base) sk ≤ B.κq * (9 * sk.length + 11) + B.capQ (.inl .x25519Base) + (B.cQ + 24) :=
  cpaQW_enc1 B (.inl .x25519Base) sk 1 sk (ptagIdx_encode_len_le .x25519Base) rfl

theorem cpaQW_isCanonical_le (pk : Bytes) :
    cpaCanonQW B (.inl .isCanonical) pk ≤ B.κq * (9 * pk.length + 11) + B.capQ (.inl .isCanonical) + (B.cQ + 24) :=
  cpaQW_enc1 B (.inl .isCanonical) pk 2 pk (ptagIdx_encode_len_le .isCanonical) rfl

theorem cpaQW_x25519_le (sk pk : Bytes) :
    cpaCanonQW B (.inl .x25519) (sk, pk) ≤ B.κq * (9 * sk.length + 9 * pk.length + 12) + B.capQ (.inl .x25519) + (B.cQ + 24) :=
  cpaQW_enc2 B (.inl .x25519) (sk, pk) 0 sk pk (ptagIdx_encode_len_le .x25519) rfl

theorem cpaQW_sigSign_le (m : ℕ+) (sk msg r : Bytes) :
    cpaCanonQW B (.inl (.sigSign m)) (sk, (msg, r)) ≤
      B.κq * (9 * sk.length + 9 * msg.length + 9 * r.length + 13) + B.capQ (.inl (.sigSign m)) + (B.cQ + 24) :=
  cpaQW_enc3 B (.inl (.sigSign m)) (sk, (msg, r)) 5 sk msg r (ptagIdx_encode_len_le (.sigSign m)) rfl

theorem cpaQW_sigVerify_le (m : ℕ+) (pk msg sig : Bytes) :
    cpaCanonQW B (.inl (.sigVerify m)) (pk, (msg, sig)) ≤
      B.κq * (9 * pk.length + 9 * msg.length + 9 * sig.length + 13) + B.capQ (.inl (.sigVerify m)) + (B.cQ + 24) :=
  cpaQW_enc3 B (.inl (.sigVerify m)) (pk, (msg, sig)) 6 pk msg sig (ptagIdx_encode_len_le (.sigVerify m)) rfl

theorem cpaQW_kemKeyGen_le (seed : Bytes) :
    cpaCanonQW B (.inl .kemKeyGen) seed ≤ B.κq * (9 * seed.length + 11) + B.capQ (.inl .kemKeyGen) + (B.cQ + 24) :=
  cpaQW_enc1 B (.inl .kemKeyGen) seed 7 seed (ptagIdx_encode_len_le .kemKeyGen) rfl

theorem cpaQW_kemEncaps_le (pk coins : Bytes) :
    cpaCanonQW B (.inl .kemEncaps) (pk, coins) ≤ B.κq * (9 * pk.length + 9 * coins.length + 12) + B.capQ (.inl .kemEncaps) + (B.cQ + 24) :=
  cpaQW_enc2 B (.inl .kemEncaps) (pk, coins) 8 pk coins (ptagIdx_encode_len_le .kemEncaps) rfl

theorem cpaQW_kemDecaps_le (sk ct : Bytes) :
    cpaCanonQW B (.inl .kemDecaps) (sk, ct) ≤ B.κq * (9 * sk.length + 9 * ct.length + 12) + B.capQ (.inl .kemDecaps) + (B.cQ + 24) :=
  cpaQW_enc2 B (.inl .kemDecaps) (sk, ct) 9 sk ct (ptagIdx_encode_len_le .kemDecaps) rfl

theorem cpaQW_chainKdfSeed_le (ck : Bytes) :
    cpaCanonQW B (.inr .chainKdfSeed) ck ≤ B.κq * (9 * ck.length + 13) + B.capQ (.inr .chainKdfSeed) + (B.cQ + 24) :=
  cpaQW_enc1 B (.inr .chainKdfSeed) ck 12 ck (fmTagIdx_encode_len_le .chainKdfSeed) rfl

theorem cpaQW_chainKdfNext_le (ck : Bytes) :
    cpaCanonQW B (.inr .chainKdfNext) ck ≤ B.κq * (9 * ck.length + 13) + B.capQ (.inr .chainKdfNext) + (B.cQ + 24) :=
  cpaQW_enc1 B (.inr .chainKdfNext) ck 13 ck (fmTagIdx_encode_len_le .chainKdfNext) rfl

theorem cpaQW_spqrInitSend_le (p c : ℕ+) (k coins : Bytes) :
    cpaCanonQW B (.inr (.spqrInitSend p c)) (k, coins) ≤
      B.κq * (9 * k.length + 9 * coins.length + 14) + B.capQ (.inr (.spqrInitSend p c)) + (B.cQ + 24) :=
  cpaQW_enc2 B (.inr (.spqrInitSend p c)) (k, coins) 14 k coins (fmTagIdx_encode_len_le (.spqrInitSend p c)) rfl

theorem cpaQW_spqrInitRecv_le (p c : ℕ+) (k msg : Bytes) :
    cpaCanonQW B (.inr (.spqrInitRecv p c)) (k, msg) ≤
      B.κq * (9 * k.length + 9 * msg.length + 14) + B.capQ (.inr (.spqrInitRecv p c)) + (B.cQ + 24) :=
  cpaQW_enc2 B (.inr (.spqrInitRecv p c)) (k, msg) 15 k msg (fmTagIdx_encode_len_le (.spqrInitRecv p c)) rfl

theorem cpaQW_deriveMsgKeys_le (s : ℕ+) (seed : Bytes) (salt? : Option Bytes) :
    cpaCanonQW B (.inr (.deriveMsgKeys s)) (seed, salt?) ≤
      B.κq * (9 * seed.length + 9 * Option.elim salt? 0 List.length + 15) +
        B.capQ (.inr (.deriveMsgKeys s)) + (B.cQ + 24) := by
  refine cpaCanonQW_le B (.inr (.deriveMsgKeys s)) (seed, salt?) ?_
  have ht := fmTagIdx_encode_len_le (.deriveMsgKeys s); dsimp only [fmTagIdx] at ht
  change (BitCodec.encode (16 : Nat) ++ BitCodec.encode seed ++ BitCodec.encode salt?).length ≤ _
  rcases salt? with _ | sb <;> simp only [List.length_append, bytes_encode_length, Option.elim]
  · change _ + ([false] : List Bool).length ≤ _; simp; omega
  · change _ + (true :: BitCodec.encode sb).length ≤ _; rw [List.length_cons, bytes_encode_length]; omega

theorem cpaQW_aeadEnc_le (a m c : ℕ+) (mks : Bytes × Bytes × Bytes) (ad pt : Bytes) :
    cpaCanonQW B (.inr (.aeadEnc a m c)) (mks, (ad, pt)) ≤
      B.κq * (9 * mks.1.length + 9 * mks.2.1.length + 9 * mks.2.2.length + 9 * ad.length + 9 * pt.length + 17) +
        B.capQ (.inr (.aeadEnc a m c)) + (B.cQ + 24) :=
  cpaQW_enc5 B (.inr (.aeadEnc a m c)) (mks, (ad, pt)) 17 mks.1 mks.2.1 mks.2.2 ad pt (fmTagIdx_encode_len_le (.aeadEnc a m c)) rfl

theorem cpaQW_aeadDec_le (a c m : ℕ+) (mks : Bytes × Bytes × Bytes) (ad ct : Bytes) :
    cpaCanonQW B (.inr (.aeadDec a c m)) (mks, (ad, ct)) ≤
      B.κq * (9 * mks.1.length + 9 * mks.2.1.length + 9 * mks.2.2.length + 9 * ad.length + 9 * ct.length + 17) +
        B.capQ (.inr (.aeadDec a c m)) + (B.cQ + 24) :=
  cpaQW_enc5 B (.inr (.aeadDec a c m)) (mks, (ad, ct)) 18 mks.1 mks.2.1 mks.2.2 ad ct (fmTagIdx_encode_len_le (.aeadDec a c m)) rfl

end PerTagQueryBounds

end DynXCombinators

/-! ## 3. AVL Shadow, `CpaStateBnd`, Base Arms, & Shared `AuthPrfHoist` Helper `dynX` Bounds -/

section AVLShadowAndSharedHelpers

open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_findML_mem)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCoreKReach (AuthFixedStInv AuthWorstFixedInv
  BytesLe DrKey32 DrKeyLe32 IdealShadowInv IdealShadowWorstInv authBlobCap word256ToBytes_length)

/-! ### Sampler `opX`, `dynX`, and `gsupp` byte-length helpers -/

theorem dynX_mapSamp_le {w sW : Nat} (A : AnsPred pqAuthPrimIface)
    (qW : (g : AuthPTag) → g.dom.denote → Nat)
    {Γ : List (Ty pqAtomicSig)} (s : SignalPqxdh.LegacyCosted.PSamp) (ρ : Env Γ) :
    dynX (I := pqAuthPrimIface) A (pqAuthSiteD w sW qW)
      (mapSamp Computational.Proofs.SignalPqxdh.AtomicLift.aiAuthPrim s) ρ ≤ 3 * sW + 6000 := by
  let W := pqAuthSiteD w sW qW
  have hS : ∀ {Γ' : List (Ty pqAtomicSig)} {s' : pqAuthPrimIface.smp.Samp}
      {e' : Expr pqAtomicOps Γ' (pqAuthPrimIface.smp.sDom s')} {ρ' : Env Γ'}, exprWork W.f e' ρ' = 0 →
      dynX (I := pqAuthPrimIface) A W (.sample s' e') ρ' ≤ sW := fun h => by
    change exprWork W.f _ _ + sW ≤ sW; rw [h]; omega
  cases s with
  | bool | index _ => exact (hS rfl).trans (by omega)
  | bytes32 =>
      refine (AutoPqCanonMiscDynX.dynX_bind_le (m := sW) (n := 1436) (hS rfl) fun b1 _ => ?_).trans (by omega)
      let b1' : BitVec 256 := b1; change 0 + 1436 ≤ 1436; decide
  | random64 =>
      refine (AutoPqCanonMiscDynX.dynX_bind_le (m := sW) (n := sW + 5370) (hS rfl) fun b1 _ =>
        AutoPqCanonMiscDynX.dynX_bind_le (m := sW) (n := 5370) (hS rfl) fun b2 _ => ?_).trans (by omega)
      let b1' : BitVec 256 := b1; let b2' : BitVec 256 := b2
      have hc := opX_pbytesCat_le w 32 32 (SignalPqxdh.word256ToBytes b1') (SignalPqxdh.word256ToBytes b2')
      rw [word256ToBytes_length b1', word256ToBytes_length b2'] at hc
      change ((0 + 1436) + (0 + 1436)) +
        (pqAuthEMF w).opX (.pbytesCat 32 32) (SignalPqxdh.word256ToBytes b1', SignalPqxdh.word256ToBytes b2') ≤ 5370; omega
  | drKey96 =>
      refine (AutoPqCanonMiscDynX.dynX_bind_le (m := sW) (n := sW + (sW + 4308)) (hS rfl) fun b1 _ =>
        AutoPqCanonMiscDynX.dynX_bind_le (m := sW) (n := sW + 4308) (hS rfl) fun b2 _ =>
        AutoPqCanonMiscDynX.dynX_bind_le (m := sW) (n := 4308) (hS rfl) fun b3 _ => ?_).trans (by omega)
      let _ : BitVec 256 := b1; let _ : BitVec 256 := b2; let _ : BitVec 256 := b3
      change (0 + 1436) + ((0 + 1436) + (0 + 1436)) ≤ 4308; decide
  | msgKeys80 =>
      refine (AutoPqCanonMiscDynX.dynX_bind_le (m := sW) (n := sW + (sW + 3610)) (hS rfl) fun b1 _ =>
        AutoPqCanonMiscDynX.dynX_bind_le (m := sW) (n := sW + 3610) (hS rfl) fun b2 _ =>
        AutoPqCanonMiscDynX.dynX_bind_le (m := sW) (n := 3610) (hS rfl) fun b3 _ => ?_).trans (by omega)
      let _ : BitVec 256 := b1; let _ : BitVec 256 := b2; let _ : BitVec 128 := b3
      change (0 + 1436) + ((0 + 1436) + ((0 + 732) + 6)) ≤ 3610; decide

theorem dynX_samplePrim_le {w sW : Nat} (A : AnsPred pqAuthPrimIface)
    (qW : (g : AuthPTag) → g.dom.denote → Nat) {Γ : List (Ty pqSig)}
    (s : SignalPqxdh.LegacyCosted.PSamp) (ρ : Env (embedCtx Γ)) :
    dynX (I := pqAuthPrimIface) A (pqAuthSiteD w sW qW)
      (mapComp tlAuthPrim (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.samplePrim s)) ρ ≤ 3 * sW + 6000 :=
  dynX_mapSamp_le A qW s ρ

theorem gsupp_mapSamp_bytes32_prim (A : AnsPred pqAuthPrimIface) {Γ : List (Ty pqAtomicSig)}
    (ρ : Env Γ) {bs : Bytes}
    (hbs : bs ∈ gsupp pqAuthPrimIface A (wireEval (mapSamp aiAuthPrim .bytes32) ρ)) : bs.length = 32 := by
  obtain ⟨b1, _, h1⟩ := mem_gsupp_bind hbs; obtain rfl := mem_gsupp_pure h1; exact word256ToBytes_length b1

theorem gsupp_mapSamp_random64_prim (A : AnsPred pqAuthPrimIface) {Γ : List (Ty pqAtomicSig)}
    (ρ : Env Γ) {bs : Bytes}
    (hbs : bs ∈ gsupp pqAuthPrimIface A (wireEval (mapSamp aiAuthPrim .random64) ρ)) : bs.length = 64 := by
  obtain ⟨b1, _, h1⟩ := mem_gsupp_bind hbs; obtain ⟨b2, _, h2⟩ := mem_gsupp_bind h1
  obtain rfl := mem_gsupp_pure h2
  let b1' : BitVec 256 := b1; let b2' : BitVec 256 := b2
  change (SignalPqxdh.word256ToBytes b1' ++ SignalPqxdh.word256ToBytes b2').length = 64
  rw [List.length_append, word256ToBytes_length b1', word256ToBytes_length b2']

theorem gsupp_mapSamp_drKey96_prim (A : AnsPred pqAuthPrimIface) {Γ : List (Ty pqAtomicSig)}
    (ρ : Env Γ) {dk : Bytes × Bytes × Bytes}
    (hdk : dk ∈ gsupp pqAuthPrimIface A (wireEval (mapSamp aiAuthPrim .drKey96) ρ)) : DrKey32 dk := by
  obtain ⟨b1, _, h1⟩ := mem_gsupp_bind hdk; obtain ⟨b2, _, h2⟩ := mem_gsupp_bind h1
  obtain ⟨b3, _, h3⟩ := mem_gsupp_bind h2; obtain rfl := mem_gsupp_pure h3
  exact ⟨word256ToBytes_length b1, word256ToBytes_length b2, word256ToBytes_length b3⟩

theorem gsupp_mapSamp_msgKeys80_prim (A : AnsPred pqAuthPrimIface) {Γ : List (Ty pqAtomicSig)}
    (ρ : Env Γ) {mks : Bytes × Bytes × Bytes}
    (hm : mks ∈ gsupp pqAuthPrimIface A (wireEval (mapSamp aiAuthPrim .msgKeys80) ρ)) :
    mks.1.length = 32 ∧ mks.2.1.length = 32 ∧ mks.2.2.length = 16 := by
  obtain ⟨b1, _, h1⟩ := mem_gsupp_bind hm; obtain ⟨b2, _, h2⟩ := mem_gsupp_bind h1
  obtain ⟨b3, _, h3⟩ := mem_gsupp_bind h2; obtain rfl := mem_gsupp_pure h3
  refine ⟨word256ToBytes_length b1, word256ToBytes_length b2, ?_⟩
  change (CryptoVerification.E2E.toU8 (_root_.ReductionDsl.toLEBytes 16 b3)).length = 16
  simp [CryptoVerification.E2E.toU8, _root_.ReductionDsl.toLEBytes]

/-! ### Answer byte-length extraction under `nativeAnsAG pqAuthPrimAnsBridge capG` -/

theorem gsupp_x25519_len_le {capG : AuthPTag → Nat} {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (AuthPTag.dom (.inl .x25519))) (ρ : Env Γ) {y : Bytes}
    (hy : y ∈ gsupp pqAuthPrimIface (nativeAnsAG pqAuthPrimAnsBridge capG)
      (wireEval (Comp.query (I := pqAuthPrimIface) (.inl .x25519) e) ρ)) :
    y.length ≤ capG (.inl .x25519) / 9 := bytes_len_of_pbLay (m := 32) (gsupp_query_inr_subset _ _ _ hy)

theorem gsupp_x25519Base_len_le {capG : AuthPTag → Nat} {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (AuthPTag.dom (.inl .x25519Base))) (ρ : Env Γ) {y : Bytes}
    (hy : y ∈ gsupp pqAuthPrimIface (nativeAnsAG pqAuthPrimAnsBridge capG)
      (wireEval (Comp.query (I := pqAuthPrimIface) (.inl .x25519Base) e) ρ)) :
    y.length ≤ capG (.inl .x25519Base) / 9 := bytes_len_of_pbLay (m := 32) (gsupp_query_inr_subset _ _ _ hy)

theorem gsupp_pow8_len_le {capG : AuthPTag → Nat} {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (AuthPTag.dom (.inl .pow8))) (ρ : Env Γ) {y : Bytes}
    (hy : y ∈ gsupp pqAuthPrimIface (nativeAnsAG pqAuthPrimAnsBridge capG)
      (wireEval (Comp.query (I := pqAuthPrimIface) (.inl .pow8) e) ρ)) :
    y.length ≤ capG (.inl .pow8) / 9 := bytes_len_of_pbLay (m := 32) (gsupp_query_inr_subset _ _ _ hy)

theorem gsupp_chainKdfSeed_len_le {capG : AuthPTag → Nat} {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (AuthPTag.dom (.inr .chainKdfSeed))) (ρ : Env Γ) {y : Bytes}
    (hy : y ∈ gsupp pqAuthPrimIface (nativeAnsAG pqAuthPrimAnsBridge capG)
      (wireEval (Comp.query (I := pqAuthPrimIface) (.inr .chainKdfSeed) e) ρ)) :
    y.length ≤ capG (.inr .chainKdfSeed) / 9 := bytes_len_of_pbLay (m := 32) (gsupp_query_inr_subset _ _ _ hy)

theorem gsupp_kemKeyGen_len_le {capG : AuthPTag → Nat} {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (AuthPTag.dom (.inl .kemKeyGen))) (ρ : Env Γ) {kp : Bytes × Bytes}
    (hkp : kp ∈ gsupp pqAuthPrimIface (nativeAnsAG pqAuthPrimAnsBridge capG)
      (wireEval (Comp.query (I := pqAuthPrimIface) (.inl .kemKeyGen) e) ρ)) :
    kp.1.length ≤ capG (.inl .kemKeyGen) / 9 ∧ kp.2.length ≤ capG (.inl .kemKeyGen) / 9 :=
  layEnc_pair_pb_len (m₁ := 1568) (m₂ := 3168) (gsupp_query_inr_subset _ _ _ hkp)

theorem gsupp_kemEncaps_len_le {capG : AuthPTag → Nat} {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (AuthPTag.dom (.inl .kemEncaps))) (ρ : Env Γ)
    {z : Option (Bytes × Bytes)} {ss ct : Bytes}
    (hz : z ∈ gsupp pqAuthPrimIface (nativeAnsAG pqAuthPrimAnsBridge capG)
      (wireEval (Comp.query (I := pqAuthPrimIface) (.inl .kemEncaps) e) ρ)) (heq : z = some (ss, ct)) :
    ss.length ≤ capG (.inl .kemEncaps) / 9 ∧ ct.length ≤ capG (.inl .kemEncaps) / 9 :=
  layEnc_opt_pair_pb_len (m₁ := 32) (m₂ := 1568) (heq ▸ gsupp_query_inr_subset _ _ _ hz)

theorem gsupp_kemDecaps_len_le {capG : AuthPTag → Nat} {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (AuthPTag.dom (.inl .kemDecaps))) (ρ : Env Γ) {z : Option Bytes} {ss : Bytes}
    (hz : z ∈ gsupp pqAuthPrimIface (nativeAnsAG pqAuthPrimAnsBridge capG)
      (wireEval (Comp.query (I := pqAuthPrimIface) (.inl .kemDecaps) e) ρ)) (heq : z = some ss) :
    ss.length ≤ capG (.inl .kemDecaps) / 9 :=
  layEnc_opt_pb_len (m := 32) (heq ▸ gsupp_query_inr_subset _ _ _ hz)

theorem gsupp_spqrInitSend_len_le {capG : AuthPTag → Nat} (p c : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (AuthPTag.dom (.inr (.spqrInitSend p c)))) (ρ : Env Γ)
    {z : Option (Bytes × Option Bytes × Bytes)} {st : Bytes} {s? : Option Bytes} {msg : Bytes}
    (hz : z ∈ gsupp pqAuthPrimIface (nativeAnsAG pqAuthPrimAnsBridge capG)
      (wireEval (Comp.query (I := pqAuthPrimIface) (.inr (.spqrInitSend p c)) e) ρ))
    (heq : z = some (st, s?, msg)) :
    Option.elim s? 0 List.length ≤ capG (.inr (.spqrInitSend p c)) / 9 ∧
      msg.length ≤ capG (.inr (.spqrInitSend p c)) / 9 :=
  layEnc_spqrInitSend_len (p := p) (c := c) (heq ▸ gsupp_query_inr_subset _ _ _ hz)

theorem gsupp_spqrInitRecv_len_le {capG : AuthPTag → Nat} (p c : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (AuthPTag.dom (.inr (.spqrInitRecv p c)))) (ρ : Env Γ)
    {z : Option (Bytes × Option Bytes)} {st : Bytes} {s? : Option Bytes}
    (hz : z ∈ gsupp pqAuthPrimIface (nativeAnsAG pqAuthPrimAnsBridge capG)
      (wireEval (Comp.query (I := pqAuthPrimIface) (.inr (.spqrInitRecv p c)) e) ρ))
    (heq : z = some (st, s?)) :
    Option.elim s? 0 List.length ≤ capG (.inr (.spqrInitRecv p c)) / 9 :=
  layEnc_spqrInitRecv_len (p := p) (heq ▸ gsupp_query_inr_subset _ _ _ hz)

theorem gsupp_deriveMsgKeys_len_le {capG : AuthPTag → Nat} (s : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (AuthPTag.dom (.inr (.deriveMsgKeys s)))) (ρ : Env Γ)
    {mks : Bytes × Bytes × Bytes}
    (hm : mks ∈ gsupp pqAuthPrimIface (nativeAnsAG pqAuthPrimAnsBridge capG)
      (wireEval (Comp.query (I := pqAuthPrimIface) (.inr (.deriveMsgKeys s)) e) ρ)) :
    mks.1.length ≤ capG (.inr (.deriveMsgKeys s)) / 9 ∧
      mks.2.1.length ≤ capG (.inr (.deriveMsgKeys s)) / 9 ∧
      mks.2.2.length ≤ capG (.inr (.deriveMsgKeys s)) / 9 := by
  have := layEnc_triple_pb_sum_len (m₁ := 32) (m₂ := 32) (m₃ := 16) (gsupp_query_inr_subset _ _ _ hm)
  omega

/-! ### AVL & Shadow RO / Sync `dynX` bounds (zero AVL invariant preconditions!) -/

theorem avlInsertAtPathC_dynX_le {w sW : Nat} (A : AnsPred pqAuthPrimIface)
    (qW : (g : AuthPTag) → g.dom.denote → Nat) (cap : Nat) {Γ : List (Ty pqAtomicSig)} {K V : Ty pqAtomicSig}
    (tblE : Expr pqAtomicOps Γ (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlTy K V))
    (pathE : Expr pqAtomicOps Γ (.list Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlPathItemTy))
    (keyE : Expr pqAtomicOps Γ K) (valE : Expr pqAtomicOps Γ V) (ρ : Env Γ) :
    let W := pqAuthSiteD w sW qW
    dynX (I := pqAuthPrimIface) A W (avlInsertAtPathC cap tblE pathE keyE valE) ρ ≤
      exprWork W.f tblE ρ + exprWork W.f pathE ρ + exprWork W.f keyE ρ + exprWork W.f valE ρ := by
  intro W; dsimp only [avlInsertAtPathC]
  refine (AutoPqCanonMiscDynX.dynX_bind_ret_le
    (m := exprWork W.f tblE ρ + exprWork W.f pathE ρ + exprWork W.f keyE ρ + exprWork W.f valE ρ)
    (n := 0) (by simp only [exprWork]; omega) ?_).trans (by omega)
  refine dynX_let_free (A := A) (W := W) _ _ _ rfl fun _ =>
    AutoPqCanonMiscDynX.dynX_bind_zero_tail ?_ fun _ _ => le_rfl
  exact (dynX_foldM_le (A := A) (W := W) (avlHeightCap cap) _ _ _ _ (Ml := 0) (Mz := 0) (Mf := 0)
    le_rfl le_rfl fun _ _ _ _ _ _ => dynX_ret_le _ _ (le_of_eq (exprWork_of_zeroWorkB (f := W.f) _ rfl _))).trans (by omega)

theorem avlSearchB192C_dynX_le {w sW : Nat} (A : AnsPred pqAuthPrimIface)
    (qW : (g : AuthPTag) → g.dom.denote → Nat) (cap : Nat) {Γ : List (Ty pqAtomicSig)} {V : Ty pqAtomicSig}
    (tblE : Expr pqAtomicOps Γ (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlTy (_root_.ReductionDsl.B 192) V))
    (keyE : Expr pqAtomicOps Γ (_root_.ReductionDsl.B 192)) (ρ : Env Γ) {L : Nat}
    (hL : (keyE.eval ρ).length ≤ L) :
    let W := pqAuthSiteD w sW qW
    dynX (I := pqAuthPrimIface) A W (avlSearchB192C cap tblE keyE) ρ ≤
      exprWork W.f tblE ρ + exprWork W.f keyE ρ + avlHeightCap cap * (63 * L + 86) + 139 * (L / w + 1) := by
  intro W; dsimp only [avlSearchB192C]; set tk := (tblE.eval ρ, keyE.eval ρ)
  have hL' : tk.2.length ≤ L := hL
  refine (dynX_let_le_set (A := A) (W := W) _ _ ρ tk rfl
    (M₀ := exprWork W.f tblE ρ + exprWork W.f keyE ρ)
    (M₁ := avlHeightCap cap * (63 * L + 86) + 139 * (L / w + 1)) le_rfl ?_).trans (by omega)
  refine AutoPqCanonMiscDynX.dynX_bind_le ?_ fun acc _ => ?_
  · simpa only [Nat.zero_add] using dynX_iter_le (A := A) (W := W) (m := 0) (c := 63 * L + 86) le_rfl fun _ _ a _ => by
      simpa only [Nat.zero_add] using dynX_ite_le (A := A) (W := W) (m := 0) (n := 63 * L + 86) le_rfl
        (fun _ => Nat.zero_le _) fun _ => by
          have := opX_bytesLt_le (w := w) 192 192 tk.2 (tk.1.2.2.1 a.1).1
          have := Nat.mul_le_mul_left 63 ((Nat.min_le_left tk.2.length (tk.1.2.2.1 a.1).1.length).trans hL')
          change 0 + (((0 + 0) + (pqAuthEMF w).opX (.bytesLtOp 192 192) (tk.2, (tk.1.2.2.1 a.1).1)) + max 0 0) ≤ _; omega
  · have := opX_bytesEq_le (w := w) 192 192 tk.2 (tk.1.2.2.1 acc.2.1).1
    have := Nat.mul_le_mul_left 139
      (Nat.add_le_add_right (Nat.div_le_div_right (c := w) ((Nat.min_le_left tk.2.length (tk.1.2.2.1 acc.2.1).1.length).trans hL')) 1)
    change (0 + 0) + max 0 (0 + (((0 + 0) + (pqAuthEMF w).opX (.bytesEq 192 192) (tk.2, (tk.1.2.2.1 acc.2.1).1)) + max 0 0)) ≤ _; omega

theorem avlSearchPair32C_dynX_le {w sW : Nat} (A : AnsPred pqAuthPrimIface)
    (qW : (g : AuthPTag) → g.dom.denote → Nat) (cap : Nat) {Γ : List (Ty pqAtomicSig)} {V : Ty pqAtomicSig}
    (tblE : Expr pqAtomicOps Γ (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlTy (.prod (_root_.ReductionDsl.B 32) (_root_.ReductionDsl.B 32)) V))
    (keyE : Expr pqAtomicOps Γ (.prod (_root_.ReductionDsl.B 32) (_root_.ReductionDsl.B 32)))
    (ρ : Env Γ) {L₁ L₂ : Nat} (hL₁ : (keyE.eval ρ).1.length ≤ L₁) (hL₂ : (keyE.eval ρ).2.length ≤ L₂) :
    let W := pqAuthSiteD w sW qW
    dynX (I := pqAuthPrimIface) A W (avlSearchPair32C cap tblE keyE) ρ ≤
      exprWork W.f tblE ρ + exprWork W.f keyE ρ +
        avlHeightCap cap * (202 * L₁ + 63 * L₂ + 311) + 139 * (L₁ + L₂) + 278 := by
  intro W; dsimp only [avlSearchPair32C]; set tk := (tblE.eval ρ, keyE.eval ρ)
  refine (dynX_let_le_set (A := A) (W := W) _ _ ρ tk rfl
    (M₀ := exprWork W.f tblE ρ + exprWork W.f keyE ρ)
    (M₁ := avlHeightCap cap * (202 * L₁ + 63 * L₂ + 311) + (139 * (L₁ + L₂) + 278)) le_rfl ?_).trans (by omega)
  refine AutoPqCanonMiscDynX.dynX_bind_le ?_ fun acc _ => ?_
  · simpa only [Nat.zero_add] using dynX_iter_le (A := A) (W := W) (m := 0) (c := 202 * L₁ + 63 * L₂ + 311) le_rfl fun _ _ a _ => by
      simpa only [Nat.zero_add] using dynX_ite_le (A := A) (W := W) (m := 0) (n := 202 * L₁ + 63 * L₂ + 311) le_rfl
        (fun _ => Nat.zero_le _) fun _ => by
          have := opX_bytesLt_le (w := w) 32 32 tk.2.1 (tk.1.2.2.1 a.1).1.1
          have := opX_bytesEq_le (w := w) 32 32 tk.2.1 (tk.1.2.2.1 a.1).1.1
          have := opX_bytesLt_le (w := w) 32 32 tk.2.2 (tk.1.2.2.1 a.1).1.2
          have hm1 : min tk.2.1.length (tk.1.2.2.1 a.1).1.1.length ≤ L₁ := (Nat.min_le_left _ _).trans hL₁
          have := Nat.div_le_self (min tk.2.1.length (tk.1.2.2.1 a.1).1.1.length) w
          have hm2 : min tk.2.2.length (tk.1.2.2.1 a.1).1.2.length ≤ L₂ := (Nat.min_le_left _ _).trans hL₂
          simp only [dynX, W, pqAuthSiteD, exprWork, Expr.eval, Env.get, Expr.v0, Expr.v1, Expr.v2,
            Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.aop,
            Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.orBoolE,
            Nat.zero_add, Nat.add_zero, max_self]; omega
  · have := opX_bytesEq_le (w := w) 32 32 tk.2.1 (tk.1.2.2.1 acc.2.1).1.1
    have := opX_bytesEq_le (w := w) 32 32 tk.2.2 (tk.1.2.2.1 acc.2.1).1.2
    have : min tk.2.1.length (tk.1.2.2.1 acc.2.1).1.1.length / w ≤ L₁ := (Nat.div_le_self _ w).trans ((Nat.min_le_left _ _).trans hL₁)
    have : min tk.2.2.length (tk.1.2.2.1 acc.2.1).1.2.length / w ≤ L₂ := (Nat.div_le_self _ w).trans ((Nat.min_le_left _ _).trans hL₂)
    simp only [dynX, W, pqAuthSiteD, exprWork, Expr.eval, Env.get, Expr.v0, Expr.v1, Expr.v2,
      Nat.zero_add, Nat.add_zero, max_self]; omega

theorem roShadowStepC_dynX_le {w sW : Nat} (A : AnsPred pqAuthPrimIface)
    (qW : (g : AuthPTag) → g.dom.denote → Nat) (cap : Nat) {Γ : List (Ty pqAtomicSig)}
    (roListE : Expr pqAtomicOps Γ roListAtomicTy) (tblE : Expr pqAtomicOps Γ roAvlTy)
    (secE : Expr pqAtomicOps Γ (PB 192)) (ρ : Env Γ) {L : Nat}
    (hro : exprWork (pqAuthEMF w).opX roListE ρ = 0) (htbl : exprWork (pqAuthEMF w).opX tblE ρ = 0)
    (hsec : exprWork (pqAuthEMF w).opX secE ρ = 0) (hL : (secE.eval ρ).length ≤ L) :
    dynX (I := pqAuthPrimIface) A (pqAuthSiteD w sW qW) (roShadowStepC aiAuthPrim cap roListE tblE secE) ρ ≤
      avlHeightCap cap * (63 * L + 86) + 139 * (L / w + 1) + 3 * sW + 6006 := by
  let W := pqAuthSiteD w sW qW; dsimp only [roShadowStepC]
  set tup : (Ty.prod roListAtomicTy (.prod roAvlTy (.prod (PB 192) (_root_.ReductionDsl.B 192)))).denote :=
    (roListE.eval ρ, (tblE.eval ρ, (secE.eval ρ, CryptoVerification.E2E.ofU8 (secE.eval ρ))))
  refine (dynX_let_le_set (A := A) (W := W) _ _ ρ tup rfl (M₀ := 6)
    (M₁ := (avlHeightCap cap * (63 * L + 86) + 139 * (L / w + 1)) + (3 * sW + 6000))
    (by change exprWork (pqAuthEMF w).opX roListE ρ + (exprWork (pqAuthEMF w).opX tblE ρ +
          (exprWork (pqAuthEMF w).opX secE ρ + (exprWork (pqAuthEMF w).opX secE ρ + 6))) ≤ 6
        rw [hro, htbl, hsec]) ?_).trans (by omega)
  refine AutoPqCanonMiscDynX.dynX_bind_le ?_ fun sr _ => ?_
  · exact (avlSearchB192C_dynX_le A qW cap (.fst (.snd .v0)) (.snd (.snd (.snd .v0))) (.cons tup ρ)
      (by simpa only [Expr.eval, Env.get, Expr.v0, tup, CryptoVerification.E2E.ofU8, List.length_map] using hL)).trans
      (by change 0 + 0 + _ + _ ≤ _; omega)
  · simpa only [Nat.zero_add] using AutoPqCanonMiscDynX.dynX_caseOpt_le (m := 0) (n := 3 * sW + 6000) le_rfl
      (fun _ => AutoPqCanonMiscDynX.dynX_bind_zero_tail (dynX_mapSamp_le A qW .drKey96 _) fun dk _ =>
        AutoPqCanonMiscDynX.dynX_bind_zero_tail
          ((avlInsertAtPathC_dynX_le A qW cap (.fst (.snd .v2)) (.snd .v1) (.snd (.snd (.snd .v2))) .v0
            (.cons dk (.cons sr (.cons tup ρ)))).trans (by simp only [Expr.v0, Expr.v1, Expr.v2, exprWork, Nat.add_zero]; exact le_rfl))
          (fun _ _ => le_rfl))
      (fun _ _ => Nat.zero_le _)

theorem roRootShadowStepC_dynX_le {w sW : Nat} (A : AnsPred pqAuthPrimIface)
    (qW : (g : AuthPTag) → g.dom.denote → Nat) (cap : Nat) {Γ : List (Ty pqAtomicSig)}
    (rootListE : Expr pqAtomicOps Γ roRootListAtomicTy) (tblE : Expr pqAtomicOps Γ roRootAvlTy)
    (inpE : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32))) (ρ : Env Γ) {L₁ L₂ : Nat}
    (hroot : exprWork (pqAuthEMF w).opX rootListE ρ = 0) (htbl : exprWork (pqAuthEMF w).opX tblE ρ = 0)
    (hinp : exprWork (pqAuthEMF w).opX inpE ρ = 0)
    (hL₁ : (inpE.eval ρ).1.length ≤ L₁) (hL₂ : (inpE.eval ρ).2.length ≤ L₂) :
    dynX (I := pqAuthPrimIface) A (pqAuthSiteD w sW qW) (roRootShadowStepC aiAuthPrim cap rootListE tblE inpE) ρ ≤
      avlHeightCap cap * (202 * L₁ + 63 * L₂ + 311) + 139 * (L₁ + L₂) + 6 * sW + 12290 := by
  let W := pqAuthSiteD w sW qW; dsimp only [roRootShadowStepC]
  set tup : (Ty.prod roRootListAtomicTy (.prod roRootAvlTy (.prod (.prod (PB 32) (PB 32))
      (.prod (_root_.ReductionDsl.B 32) (_root_.ReductionDsl.B 32))))).denote :=
    (rootListE.eval ρ, (tblE.eval ρ, (inpE.eval ρ, (CryptoVerification.E2E.ofU8 (inpE.eval ρ).1, CryptoVerification.E2E.ofU8 (inpE.eval ρ).2))))
  refine (dynX_let_le_set (A := A) (W := W) _ _ ρ tup rfl (M₀ := 12)
    (M₁ := (avlHeightCap cap * (202 * L₁ + 63 * L₂ + 311) + 139 * (L₁ + L₂) + 278) + (6 * sW + 12000))
    (by change exprWork (pqAuthEMF w).opX rootListE ρ + (exprWork (pqAuthEMF w).opX tblE ρ +
          (exprWork (pqAuthEMF w).opX inpE ρ + (exprWork (pqAuthEMF w).opX inpE ρ + ((0 + 6) + (0 + 6))))) ≤ 12
        rw [hroot, htbl, hinp]) ?_).trans (by omega)
  refine AutoPqCanonMiscDynX.dynX_bind_le ?_ fun sr _ => ?_
  · exact (avlSearchPair32C_dynX_le A qW cap (.fst (.snd .v0)) (.snd (.snd (.snd .v0))) (.cons tup ρ)
      (by simpa only [Expr.eval, Env.get, Expr.v0, tup, CryptoVerification.E2E.ofU8, List.length_map] using hL₁)
      (by simpa only [Expr.eval, Env.get, Expr.v0, tup, CryptoVerification.E2E.ofU8, List.length_map] using hL₂)).trans
      (by change 0 + 0 + _ + _ + _ ≤ _; omega)
  · simpa only [Nat.zero_add] using AutoPqCanonMiscDynX.dynX_caseOpt_le (m := 0) (n := 6 * sW + 12000) le_rfl
      (fun _ => AutoPqCanonMiscDynX.dynX_bind_zero_tail
        ((AutoPqCanonMiscDynX.dynX_bind_le (dynX_mapSamp_le A qW .bytes32 _) fun _ _ =>
          AutoPqCanonMiscDynX.dynX_bind_zero_tail (dynX_mapSamp_le A qW .bytes32 _) fun _ _ => le_rfl).trans (by omega))
        fun rc _ => AutoPqCanonMiscDynX.dynX_bind_zero_tail
          ((avlInsertAtPathC_dynX_le A qW cap (.fst (.snd .v2)) (.snd .v1) (.snd (.snd (.snd .v2))) .v0
            (.cons rc (.cons sr (.cons tup ρ)))).trans (by simp only [Expr.v0, Expr.v1, Expr.v2, exprWork, Nat.add_zero]; exact le_rfl))
          (fun _ _ => le_rfl))
      (fun _ _ => Nat.zero_le _)

theorem roFixedShadowArmC_dynX_le {w sW : Nat} (A : AnsPred pqAuthPrimIface)
    (qW : (g : AuthPTag) → g.dom.denote → Nat) (cap : Nat) {Γ : List (Ty pqAtomicSig)}
    (fsE : Expr pqAtomicOps Γ authFixedShadowStTy) (secE : Expr pqAtomicOps Γ (PB 192)) (ρ : Env Γ)
    {L : Nat} (hfs : exprWork (pqAuthEMF w).opX fsE ρ = 0) (hsec : exprWork (pqAuthEMF w).opX secE ρ = 0)
    (hL : (secE.eval ρ).length ≤ L) :
    dynX (I := pqAuthPrimIface) A (pqAuthSiteD w sW qW) (roFixedShadowArmC aiAuthPrim cap fsE secE) ρ ≤
      avlHeightCap cap * (63 * L + 86) + 139 * (L / w + 1) + 3 * sW + 6006 := by
  let W := pqAuthSiteD w sW qW; dsimp only [roFixedShadowArmC]
  set p0 : (Ty.prod authFixedShadowStTy (PB 192)).denote := (fsE.eval ρ, secE.eval ρ)
  refine dynX_let_set (A := A) (W := W) _ _ ρ p0 rfl
    (by change exprWork (pqAuthEMF w).opX fsE ρ + exprWork (pqAuthEMF w).opX secE ρ = 0; rw [hfs, hsec]) ?_
  simpa only [Nat.zero_add] using dynX_ite_le (A := A) (W := W) (m := 0)
    (le_of_eq (exprWork_of_zeroWorkB (fixedHasWonE (.fst (.fst .v0))) rfl _)) (fun _ => Nat.zero_le _) fun _ =>
    AutoPqCanonMiscDynX.dynX_bind_zero_tail
      (roShadowStepC_dynX_le A qW cap (fixedRoCacheE (.fst (.fst .v0))) (.fst (.snd (.fst .v0))) (.snd .v0)
        (.cons p0 ρ) (exprWork_of_zeroWorkB _ rfl _) rfl rfl hL)
      fun _ _ => dynX_ret_le _ _ (le_of_eq (exprWork_of_zeroWorkB (f := W.f) _ rfl _))

theorem roRootFixedShadowArmC_dynX_le {w sW : Nat} (A : AnsPred pqAuthPrimIface)
    (qW : (g : AuthPTag) → g.dom.denote → Nat) (cap : Nat) {Γ : List (Ty pqAtomicSig)}
    (fsE : Expr pqAtomicOps Γ authFixedShadowStTy) (inpE : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32)))
    (ρ : Env Γ) {L₁ L₂ : Nat} (hfs : exprWork (pqAuthEMF w).opX fsE ρ = 0)
    (hinp : exprWork (pqAuthEMF w).opX inpE ρ = 0)
    (hL₁ : (inpE.eval ρ).1.length ≤ L₁) (hL₂ : (inpE.eval ρ).2.length ≤ L₂) :
    dynX (I := pqAuthPrimIface) A (pqAuthSiteD w sW qW) (roRootFixedShadowArmC aiAuthPrim cap fsE inpE) ρ ≤
      avlHeightCap cap * (202 * L₁ + 63 * L₂ + 311) + 139 * (L₁ + L₂) + 6 * sW + 12290 := by
  let W := pqAuthSiteD w sW qW; dsimp only [roRootFixedShadowArmC]
  set p0 : (Ty.prod authFixedShadowStTy (.prod (PB 32) (PB 32))).denote := (fsE.eval ρ, inpE.eval ρ)
  refine dynX_let_set (A := A) (W := W) _ _ ρ p0 rfl
    (by change exprWork (pqAuthEMF w).opX fsE ρ + exprWork (pqAuthEMF w).opX inpE ρ = 0; rw [hfs, hinp]) ?_
  simpa only [Nat.zero_add] using dynX_ite_le (A := A) (W := W) (m := 0)
    (le_of_eq (exprWork_of_zeroWorkB (fixedHasWonE (.fst (.fst .v0))) rfl _)) (fun _ => Nat.zero_le _) fun _ =>
    AutoPqCanonMiscDynX.dynX_bind_zero_tail
      (roRootShadowStepC_dynX_le A qW cap (fixedRootRoCacheE (.fst (.fst .v0))) (.snd (.snd (.fst .v0))) (.snd .v0)
        (.cons p0 ρ) (exprWork_of_zeroWorkB _ rfl _) rfl rfl hL₁ hL₂)
      fun _ _ => dynX_ret_le _ _ (le_of_eq (exprWork_of_zeroWorkB (f := W.f) _ rfl _))

theorem syncRoHeadB192C_dynX_le {w sW : Nat} (A : AnsPred pqAuthPrimIface)
    (qW : (g : AuthPTag) → g.dom.denote → Nat) (cap : Nat) {Γ : List (Ty pqAtomicSig)}
    (roListE : Expr pqAtomicOps Γ roListAtomicTy) (tblE : Expr pqAtomicOps Γ roAvlTy) (ρ : Env Γ) {L_ro : Nat}
    (hro : exprWork (pqAuthEMF w).opX roListE ρ = 0) (htbl : exprWork (pqAuthEMF w).opX tblE ρ = 0)
    (hHd : ∀ hd, (roListE.eval ρ).head? = some hd → hd.1.length ≤ L_ro) :
    dynX (I := pqAuthPrimIface) A (pqAuthSiteD w sW qW) (syncRoHeadB192C cap roListE tblE) ρ ≤
      avlHeightCap cap * (63 * L_ro + 86) + 139 * (L_ro / w + 1) + 6 := by
  let W := pqAuthSiteD w sW qW; dsimp only [syncRoHeadB192C]
  set p0 : (Ty.prod roListAtomicTy roAvlTy).denote := (roListE.eval ρ, tblE.eval ρ)
  refine dynX_let_set (A := A) (W := W) _ _ ρ p0 rfl
    (by change exprWork (pqAuthEMF w).opX roListE ρ + exprWork (pqAuthEMF w).opX tblE ρ = 0; rw [hro, htbl]) ?_
  simpa only [Nat.zero_add] using AutoPqCanonMiscDynX.dynX_caseOpt_le (m := 0)
    (le_of_eq (exprWork_of_zeroWorkB (listHeadOptE (.fst .v0)) rfl _)) (fun _ => Nat.zero_le _) fun hd hEq => by
      rw [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.listHeadOptE_eval] at hEq
      have hhd := hHd hd hEq
      set tup : (Ty.prod roAvlTy (.prod (_root_.ReductionDsl.B 192) (.prod (PB 32) (.prod (PB 32) (PB 32))))).denote :=
        (p0.2, (CryptoVerification.E2E.ofU8 hd.1, hd.2))
      refine (dynX_let_le_set (A := A) (W := W) _ _ _ tup rfl (M₀ := 6)
        (M₁ := avlHeightCap cap * (63 * L_ro + 86) + 139 * (L_ro / w + 1))
        (by change 0 + ((0 + 6) + 0) ≤ 6; decide) ?_).trans (by omega)
      refine AutoPqCanonMiscDynX.dynX_bind_zero_tail
        ((avlSearchB192C_dynX_le A qW cap (.fst .v0) (.fst (.snd .v0)) (.cons tup (.cons hd (.cons p0 ρ)))
          (by simpa only [Expr.eval, Env.get, Expr.v0, tup, CryptoVerification.E2E.ofU8, List.length_map] using hhd)).trans
          (by change 0 + 0 + _ + _ ≤ _; omega))
        fun sr _ => by
          simpa only [Nat.zero_add] using AutoPqCanonMiscDynX.dynX_caseOpt_le (m := 0) (n := 0) le_rfl
            (fun _ => (avlInsertAtPathC_dynX_le A qW cap (.fst .v1) (.snd .v0) (.fst (.snd .v1)) (.snd (.snd .v1))
              (.cons sr (.cons tup (.cons hd (.cons p0 ρ))))).trans (by simp only [Expr.v0, Expr.v1, exprWork, Nat.add_zero]; exact le_rfl))
            (fun _ _ => le_rfl)

theorem syncRoHeadPair32C_dynX_le {w sW : Nat} (A : AnsPred pqAuthPrimIface)
    (qW : (g : AuthPTag) → g.dom.denote → Nat) (cap : Nat) {Γ : List (Ty pqAtomicSig)}
    (rootListE : Expr pqAtomicOps Γ roRootListAtomicTy) (tblE : Expr pqAtomicOps Γ roRootAvlTy) (ρ : Env Γ) {L₁ L₂ : Nat}
    (hroot : exprWork (pqAuthEMF w).opX rootListE ρ = 0) (htbl : exprWork (pqAuthEMF w).opX tblE ρ = 0)
    (hHd : ∀ hd, (rootListE.eval ρ).head? = some hd → hd.1.1.length ≤ L₁ ∧ hd.1.2.length ≤ L₂) :
    dynX (I := pqAuthPrimIface) A (pqAuthSiteD w sW qW) (syncRoHeadPair32C cap rootListE tblE) ρ ≤
      avlHeightCap cap * (202 * L₁ + 63 * L₂ + 311) + 139 * (L₁ + L₂) + 290 := by
  let W := pqAuthSiteD w sW qW; dsimp only [syncRoHeadPair32C]
  set p0 : (Ty.prod roRootListAtomicTy roRootAvlTy).denote := (rootListE.eval ρ, tblE.eval ρ)
  refine dynX_let_set (A := A) (W := W) _ _ ρ p0 rfl
    (by change exprWork (pqAuthEMF w).opX rootListE ρ + exprWork (pqAuthEMF w).opX tblE ρ = 0; rw [hroot, htbl]) ?_
  simpa only [Nat.zero_add] using AutoPqCanonMiscDynX.dynX_caseOpt_le (m := 0)
    (le_of_eq (exprWork_of_zeroWorkB (listHeadOptE (.fst .v0)) rfl _)) (fun _ => Nat.zero_le _) fun hd hEq => by
      rw [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.listHeadOptE_eval] at hEq
      obtain ⟨hh1, hh2⟩ := hHd hd hEq
      set tup : (Ty.prod roRootAvlTy (.prod (.prod (_root_.ReductionDsl.B 32) (_root_.ReductionDsl.B 32)) (.prod (PB 32) (PB 32)))).denote :=
        (p0.2, ((CryptoVerification.E2E.ofU8 hd.1.1, CryptoVerification.E2E.ofU8 hd.1.2), hd.2))
      refine (dynX_let_le_set (A := A) (W := W) _ _ _ tup rfl (M₀ := 12)
        (M₁ := avlHeightCap cap * (202 * L₁ + 63 * L₂ + 311) + 139 * (L₁ + L₂) + 278)
        (by change 0 + (((0 + 6) + (0 + 6)) + 0) ≤ 12; decide) ?_).trans (by omega)
      refine AutoPqCanonMiscDynX.dynX_bind_zero_tail
        ((avlSearchPair32C_dynX_le A qW cap (.fst .v0) (.fst (.snd .v0)) (.cons tup (.cons hd (.cons p0 ρ)))
          (by simpa only [Expr.eval, Env.get, Expr.v0, tup, CryptoVerification.E2E.ofU8, List.length_map] using hh1)
          (by simpa only [Expr.eval, Env.get, Expr.v0, tup, CryptoVerification.E2E.ofU8, List.length_map] using hh2)).trans
          (by change 0 + 0 + _ + _ + _ ≤ _; omega))
        fun sr _ => by
          simpa only [Nat.zero_add] using AutoPqCanonMiscDynX.dynX_caseOpt_le (m := 0) (n := 0) le_rfl
            (fun _ => (avlInsertAtPathC_dynX_le A qW cap (.fst .v1) (.snd .v0) (.fst (.snd .v1)) (.snd (.snd .v1))
              (.cons sr (.cons tup (.cons hd (.cons p0 ρ))))).trans (by simp only [Expr.v0, Expr.v1, exprWork, Nat.add_zero]; exact le_rfl))
            (fun _ _ => le_rfl)

theorem syncRoBothC_dynX_le {w sW : Nat} (A : AnsPred pqAuthPrimIface)
    (qW : (g : AuthPTag) → g.dom.denote → Nat) (cap : Nat) {Γ : List (Ty pqAtomicSig)}
    (roListE : Expr pqAtomicOps Γ roListAtomicTy) (rootListE : Expr pqAtomicOps Γ roRootListAtomicTy)
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy) (ρ : Env Γ) {L_ro L₁ L₂ : Nat}
    (hro : exprWork (pqAuthEMF w).opX roListE ρ = 0) (hroot : exprWork (pqAuthEMF w).opX rootListE ρ = 0)
    (hboth : exprWork (pqAuthEMF w).opX roBothE ρ = 0)
    (hHdRo : ∀ hd, (roListE.eval ρ).head? = some hd → hd.1.length ≤ L_ro)
    (hHdRoot : ∀ hd, (rootListE.eval ρ).head? = some hd → hd.1.1.length ≤ L₁ ∧ hd.1.2.length ≤ L₂) :
    dynX (I := pqAuthPrimIface) A (pqAuthSiteD w sW qW) (syncRoBothC cap roListE rootListE roBothE) ρ ≤
      avlHeightCap cap * (63 * L_ro + 202 * L₁ + 63 * L₂ + 397) + 139 * (L_ro / w + 1) + 139 * (L₁ + L₂) + 296 := by
  let W := pqAuthSiteD w sW qW; dsimp only [syncRoBothC]
  set p0 : (Ty.prod roListAtomicTy (.prod roRootListAtomicTy roBothAvlTy)).denote := (roListE.eval ρ, (rootListE.eval ρ, roBothE.eval ρ))
  refine dynX_let_set (A := A) (W := W) _ _ ρ p0 rfl
    (by change exprWork (pqAuthEMF w).opX roListE ρ + (exprWork (pqAuthEMF w).opX rootListE ρ + exprWork (pqAuthEMF w).opX roBothE ρ) = 0
        rw [hro, hroot, hboth]) ?_
  exact (AutoPqCanonMiscDynX.dynX_bind_le
    (syncRoHeadB192C_dynX_le A qW cap (.fst .v0) (.fst (.snd (.snd .v0))) (.cons p0 ρ) rfl rfl hHdRo)
    fun t1 _ => AutoPqCanonMiscDynX.dynX_bind_zero_tail
      (syncRoHeadPair32C_dynX_le A qW cap (.fst (.snd .v1)) (.snd (.snd (.snd .v1))) (.cons t1 (.cons p0 ρ)) rfl rfl hHdRoot)
      fun _ _ => le_rfl).trans (by ring_nf; omega)

theorem syncFixedShadowRespC_dynX_le {w sW : Nat} (A : AnsPred pqAuthPrimIface)
    (qW : (g : AuthPTag) → g.dom.denote → Nat) (cap : Nat) {Γ : List (Ty pqAtomicSig)}
    (rsfE : Expr pqAtomicOps Γ (.prod authRespAtomicTy authFixedAtomicTy))
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy) (ρ : Env Γ) {L_ro L₁ L₂ : Nat}
    (hrsf : exprWork (pqAuthEMF w).opX rsfE ρ = 0) (hboth : exprWork (pqAuthEMF w).opX roBothE ρ = 0)
    (hHdRo : ∀ hd, (rsfE.eval ρ).2.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.head? = some hd → hd.1.length ≤ L_ro)
    (hHdRoot : ∀ hd, (rsfE.eval ρ).2.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.head? = some hd →
      hd.1.1.length ≤ L₁ ∧ hd.1.2.length ≤ L₂) :
    dynX (I := pqAuthPrimIface) A (pqAuthSiteD w sW qW) (syncFixedShadowRespC cap rsfE roBothE) ρ ≤
      avlHeightCap cap * (63 * L_ro + 202 * L₁ + 63 * L₂ + 397) + 139 * (L_ro / w + 1) + 139 * (L₁ + L₂) + 296 := by
  let W := pqAuthSiteD w sW qW; dsimp only [syncFixedShadowRespC]
  set p0 : (Ty.prod (.prod authRespAtomicTy authFixedAtomicTy) roBothAvlTy).denote := (rsfE.eval ρ, roBothE.eval ρ)
  refine dynX_let_set (A := A) (W := W) _ _ ρ p0 rfl
    (by change exprWork (pqAuthEMF w).opX rsfE ρ + exprWork (pqAuthEMF w).opX roBothE ρ = 0; rw [hrsf, hboth]) ?_
  exact AutoPqCanonMiscDynX.dynX_bind_zero_tail
    (syncRoBothC_dynX_le A qW cap (fixedRoCacheE (.snd (.fst .v0))) (fixedRootRoCacheE (.snd (.fst .v0)))
      (.snd .v0) (.cons p0 ρ) (exprWork_of_zeroWorkB _ rfl _) (exprWork_of_zeroWorkB _ rfl _) rfl hHdRo hHdRoot)
    fun _ _ => le_rfl

/-! ### `CpaStateBnd` (parametric in `L_pk L_kem L_key L_rkey`, independent of `n` and `B_pt/B_ct`) -/

/-- State byte-length precondition consumed by `cpa_xPre` and `cpa_xPost` — completely independent
of `iasAd`, `iasAeadCt`, `iasPqRatchetMsg`, and `iasMsgPlain` (`B_spqr, B_pt, B_ct`)! -/
structure CpaStateBnd (L_pk L_kem L_key L_rkey : Nat)
    (fhst : authFixedAtomicTy.denote) (sh : shA.denote) : Prop where
  prin_ok : ∀ e ∈ fhst.1.1.2.2.1,
    e.2.1.length ≤ L_pk ∧ e.2.2.1.length ≤ L_pk ∧
      e.2.2.2.1.length ≤ L_pk ∧ e.2.2.2.2.1.length ≤ L_pk
  spk_ok : ∀ e ∈ fhst.1.1.2.2.2.1,
    e.2.1.length ≤ L_pk ∧ e.2.2.1.length ≤ L_pk ∧
      e.2.2.2.2.1.length ≤ L_kem ∧ e.2.2.2.2.2.1.length ≤ L_kem
  opk_ok : ∀ e ∈ fhst.1.1.2.2.2.2.1,
    e.2.1.length ≤ L_pk ∧ e.2.2.1.length ≤ L_pk
  ro_ok : ∀ e ∈ fhst.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    e.1.length ≤ L_key ∧ DrKeyLe32 e.2
  root_ok : ∀ e ∈ fhst.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    e.1.1.length ≤ L_rkey ∧ e.1.2.length ≤ L_rkey ∧
      e.2.1.length ≤ L_rkey ∧ e.2.2.length ≤ L_rkey
  mkCache_ok : ∀ e ∈ fhst.2.2.1,
    Option.elim e.1.2 0 List.length ≤ max L_pk 932068 ∧
      e.2.2.1.length ≤ L_pk ∧ e.2.2.2.1.length ≤ L_pk ∧ e.2.2.2.2.length ≤ L_pk
  sh_ok : ∀ p ∈ sh,
    let s := p.1
    s.2.1.length ≤ L_pk ∧
      s.2.2.2.2.2.1.length ≤ L_pk ∧
      s.2.2.2.2.2.2.2.1.length ≤ L_kem ∧
      s.2.2.2.2.2.2.2.2.1.length ≤ L_pk ∧
      Option.elim s.2.2.2.2.2.2.2.2.2.1 0 List.length ≤ max L_pk 932068 ∧
      DrKeyLe32 s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∧
      s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.length ≤ L_pk ∧
      s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.length ≤ L_pk ∧
      s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.length ≤ L_pk ∧
      s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.length ≤ L_pk ∧
      s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.length ≤ L_pk ∧
      s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.length ≤ L_pk ∧
      s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.length ≤ L_pk

/-! ### `mapComp tlAuthPrim` DSL Spine & Query Combinators (first-order O(1) matching) -/

section MapAuthPrimSpine

@[expose] def enil : Env (embedCtx []) := Env.nil

@[expose] def econs {a : Ty pqSig} {Γ : List (Ty pqSig)}
    (x : (embedTy a).denote) (ρ : Env (embedCtx Γ)) : Env (embedCtx (a :: Γ)) :=
  Env.cons x ρ

section SpineCore

variable {w sW : Nat} {A : AnsPred pqAuthPrimIface}
  {qW : (g : AuthPTag) → g.dom.denote → Nat} {Γ : List (Ty pqSig)}

local notation "mdX(" c ", " ρ ")" => dynX (I := pqAuthPrimIface) A (pqAuthSiteD w sW qW) (mapComp tlAuthPrim c) ρ
local notation "mgs(" c ", " ρ ")" => gsupp pqAuthPrimIface A (wireEval (mapComp tlAuthPrim c) ρ)

theorem mlet_free {a b : Ty pqSig} (e : Expr pqxdhOps Γ a) (k : Comp pqxdhOps pqPrimIface (a :: Γ) b)
    (ρ : Env (embedCtx Γ)) {M : Nat} (he : exprWork (pqAuthEMF w).opX (mapExpr e) ρ = 0)
    (hk : ∀ x : (embedTy a).denote, mdX(k, econs x ρ) ≤ M) : mdX(.letC e k, ρ) ≤ M :=
  dynX_let_free (A := A) (W := pqAuthSiteD w sW qW) (mapExpr e) (mapComp tlAuthPrim k) ρ he hk

theorem mlet_set {a b : Ty pqSig} (e : Expr pqxdhOps Γ a) (k : Comp pqxdhOps pqPrimIface (a :: Γ) b)
    (ρ : Env (embedCtx Γ)) (v : (embedTy a).denote) (hv : (mapExpr e).eval ρ = v) {M : Nat}
    (he : exprWork (pqAuthEMF w).opX (mapExpr e) ρ = 0)
    (hk : mdX(k, econs v ρ) ≤ M) : mdX(.letC e k, ρ) ≤ M :=
  dynX_let_set (A := A) (W := pqAuthSiteD w sW qW) (mapExpr e) (mapComp tlAuthPrim k) ρ v hv he hk

theorem mlet_le_free {a b : Ty pqSig} (e : Expr pqxdhOps Γ a) (k : Comp pqxdhOps pqPrimIface (a :: Γ) b)
    (ρ : Env (embedCtx Γ)) {M₀ M₁ : Nat} (he : exprWork (pqAuthEMF w).opX (mapExpr e) ρ ≤ M₀)
    (hk : ∀ x : (embedTy a).denote, mdX(k, econs x ρ) ≤ M₁) : mdX(.letC e k, ρ) ≤ M₀ + M₁ :=
  dynX_let_le_free (A := A) (W := pqAuthSiteD w sW qW) (mapExpr e) (mapComp tlAuthPrim k) ρ he hk

theorem mlet_le_set {a b : Ty pqSig} (e : Expr pqxdhOps Γ a) (k : Comp pqxdhOps pqPrimIface (a :: Γ) b)
    (ρ : Env (embedCtx Γ)) (v : (embedTy a).denote) (hv : (mapExpr e).eval ρ = v) {M₀ M₁ : Nat}
    (he : exprWork (pqAuthEMF w).opX (mapExpr e) ρ ≤ M₀)
    (hk : mdX(k, econs v ρ) ≤ M₁) : mdX(.letC e k, ρ) ≤ M₀ + M₁ :=
  dynX_let_le_set (A := A) (W := pqAuthSiteD w sW qW) (mapExpr e) (mapComp tlAuthPrim k) ρ v hv he hk

theorem mbind_le {a b : Ty pqSig} (c : Comp pqxdhOps pqPrimIface Γ a)
    (k : Comp pqxdhOps pqPrimIface (a :: Γ) b) (ρ : Env (embedCtx Γ)) {M₁ M₂ : Nat}
    (hc : mdX(c, ρ) ≤ M₁) (hk : ∀ x ∈ mgs(c, ρ), mdX(k, econs x ρ) ≤ M₂) : mdX(.bind c k, ρ) ≤ M₁ + M₂ :=
  AutoPqCanonMiscDynX.dynX_bind_le hc hk

theorem mret_le {t : Ty pqSig} (e : Expr pqxdhOps Γ t) (ρ : Env (embedCtx Γ)) {M : Nat}
    (he : exprWork (pqAuthEMF w).opX (mapExpr e) ρ ≤ M) : mdX(.ret e, ρ) ≤ M := he

theorem mret_zero {t : Ty pqSig} (e : Expr pqxdhOps Γ t) (ρ : Env (embedCtx Γ)) {M : Nat}
    (hz : ZeroWorkB (mapExpr e) = true) : mdX(.ret e, ρ) ≤ M := by
  change exprWork _ _ ρ ≤ M; rw [exprWork_of_zeroWorkB _ hz ρ]; exact Nat.zero_le M

theorem mret_const (hw : 64 ≤ w) {t : Ty pqSig} (e : Expr pqxdhOps Γ t) (ρ : Env (embedCtx Γ))
    {c M : Nat} (hc : ConstWorkCount (mapExpr e) = some c) (hM : 5000 * c ≤ M) : mdX(.ret e, ρ) ≤ M :=
  (exprWork_le_of_constWorkCount hw (mapExpr e) hc ρ).trans hM

theorem mite_le {t : Ty pqSig} (b : Expr pqxdhOps Γ .bool) (c d : Comp pqxdhOps pqPrimIface Γ t)
    (ρ : Env (embedCtx Γ)) {Mb M : Nat} (hb : exprWork (pqAuthEMF w).opX (mapExpr b) ρ ≤ Mb)
    (hc : (mapExpr b).eval ρ = true → mdX(c, ρ) ≤ M)
    (hd : (mapExpr b).eval ρ = false → mdX(d, ρ) ≤ M) : mdX(.ite b c d, ρ) ≤ Mb + M :=
  dynX_ite_le hb hc hd

theorem mite_zero {t : Ty pqSig} (b : Expr pqxdhOps Γ .bool) (c d : Comp pqxdhOps pqPrimIface Γ t)
    (ρ : Env (embedCtx Γ)) {M : Nat} (hb : ZeroWorkB (mapExpr b) = true)
    (hc : (mapExpr b).eval ρ = true → mdX(c, ρ) ≤ M)
    (hd : (mapExpr b).eval ρ = false → mdX(d, ρ) ≤ M) : mdX(.ite b c d, ρ) ≤ M := by
  simpa only [Nat.zero_add] using mite_le b c d ρ (le_of_eq (exprWork_of_zeroWorkB _ hb ρ)) hc hd

theorem mcaseOpt_le {a t : Ty pqSig} (o : Expr pqxdhOps Γ (.opt a))
    (kn : Comp pqxdhOps pqPrimIface Γ t) (ks : Comp pqxdhOps pqPrimIface (a :: Γ) t)
    (ρ : Env (embedCtx Γ)) {Me M : Nat} (ho : exprWork (pqAuthEMF w).opX (mapExpr o) ρ ≤ Me)
    (hn : (mapExpr o).eval ρ = none → mdX(kn, ρ) ≤ M)
    (hs : ∀ v : (embedTy a).denote, (mapExpr o).eval ρ = some v → mdX(ks, econs v ρ) ≤ M) :
    mdX(.caseOpt o kn ks, ρ) ≤ Me + M := AutoPqCanonMiscDynX.dynX_caseOpt_le ho hn hs

theorem mcaseOpt_zero {a t : Ty pqSig} (o : Expr pqxdhOps Γ (.opt a))
    (kn : Comp pqxdhOps pqPrimIface Γ t) (ks : Comp pqxdhOps pqPrimIface (a :: Γ) t)
    (ρ : Env (embedCtx Γ)) {M : Nat} (ho : ZeroWorkB (mapExpr o) = true)
    (hn : (mapExpr o).eval ρ = none → mdX(kn, ρ) ≤ M)
    (hs : ∀ v : (embedTy a).denote, (mapExpr o).eval ρ = some v → mdX(ks, econs v ρ) ≤ M) :
    mdX(.caseOpt o kn ks, ρ) ≤ M := by
  simpa only [Nat.zero_add] using mcaseOpt_le o kn ks ρ (le_of_eq (exprWork_of_zeroWorkB _ ho ρ)) hn hs

theorem mcaseSum_zero {a b t : Ty pqSig} (s : Expr pqxdhOps Γ (.sum a b))
    (kl : Comp pqxdhOps pqPrimIface (a :: Γ) t) (kr : Comp pqxdhOps pqPrimIface (b :: Γ) t)
    (ρ : Env (embedCtx Γ)) {M : Nat} (hs : ZeroWorkB (mapExpr s) = true)
    (hl : ∀ v : (embedTy a).denote, (mapExpr s).eval ρ = .inl v → mdX(kl, econs v ρ) ≤ M)
    (hr : ∀ v : (embedTy b).denote, (mapExpr s).eval ρ = .inr v → mdX(kr, econs v ρ) ≤ M) :
    mdX(.caseSum s kl kr, ρ) ≤ M :=
  AutoPqCanonMiscDynX.dynX_caseSum_zero (le_of_eq (exprWork_of_zeroWorkB _ hs ρ)) hl hr

theorem mfindM_zero {a : Ty pqSig} (K : Nat) (xs : Expr pqxdhOps Γ (.list a))
    (p : Comp pqxdhOps pqPrimIface (a :: Γ) .bool) (ρ : Env (embedCtx Γ)) {Mp : Nat}
    (hxs : ZeroWorkB (mapExpr xs) = true)
    (hp : ∀ x ∈ ((mapExpr xs).eval ρ).take K, mdX(p, econs x ρ) ≤ Mp) :
    mdX(.findM K xs p, ρ) ≤ K * Mp := by
  simpa only [Nat.zero_add, mapComp] using dynX_findM_le_take K (mapExpr xs) (mapComp tlAuthPrim p) ρ (le_of_eq (exprWork_of_zeroWorkB _ hxs ρ)) hp

theorem manyM_zero {a : Ty pqSig} (K : Nat) (xs : Expr pqxdhOps Γ (.list a))
    (p : Comp pqxdhOps pqPrimIface (a :: Γ) .bool) (ρ : Env (embedCtx Γ)) {Mp : Nat}
    (hxs : ZeroWorkB (mapExpr xs) = true)
    (hp : ∀ x ∈ ((mapExpr xs).eval ρ).take K, mdX(p, econs x ρ) ≤ Mp) :
    mdX(.anyM K xs p, ρ) ≤ K * Mp := by
  simpa only [Nat.zero_add, mapComp] using dynX_anyM_le_take K (mapExpr xs) (mapComp tlAuthPrim p) ρ (le_of_eq (exprWork_of_zeroWorkB _ hxs ρ)) hp

theorem mgsupp_let_free {a b : Ty pqSig} (e : Expr pqxdhOps Γ a) (k : Comp pqxdhOps pqPrimIface (a :: Γ) b)
    (ρ : Env (embedCtx Γ)) {r : (embedTy b).denote} {P : Prop} (hr : r ∈ mgs(.letC e k, ρ))
    (hk : ∀ x : (embedTy a).denote, r ∈ mgs(k, econs x ρ) → P) : P := by
  change r ∈ gsupp _ A (wireEval (.bind (.ret (mapExpr e)) (mapComp tlAuthPrim k)) ρ) at hr
  rw [show wireEval (.bind (.ret (mapExpr e)) (mapComp tlAuthPrim k)) ρ = wireEval (mapComp tlAuthPrim k) (.cons _ ρ) from pure_bind _ _] at hr
  exact hk ((mapExpr e).eval ρ) hr

theorem mgsupp_let_set {a b : Ty pqSig} (e : Expr pqxdhOps Γ a) (k : Comp pqxdhOps pqPrimIface (a :: Γ) b)
    (ρ : Env (embedCtx Γ)) (v : (embedTy a).denote) (hv : (mapExpr e).eval ρ = v) {r : (embedTy b).denote}
    {P : Prop} (hr : r ∈ mgs(.letC e k, ρ)) (hk : r ∈ mgs(k, econs v ρ) → P) : P := by
  change r ∈ gsupp _ A (wireEval (.bind (.ret (mapExpr e)) (mapComp tlAuthPrim k)) ρ) at hr
  rw [show wireEval (.bind (.ret (mapExpr e)) (mapComp tlAuthPrim k)) ρ = wireEval (mapComp tlAuthPrim k) (.cons _ ρ) from pure_bind _ _, hv] at hr
  exact hk hr

theorem mgsupp_let_eq {a b : Ty pqSig} (e : Expr pqxdhOps Γ a) (k : Comp pqxdhOps pqPrimIface (a :: Γ) b)
    (ρ : Env (embedCtx Γ)) {r : (embedTy b).denote} {P : Prop} (hr : r ∈ mgs(.letC e k, ρ))
    (hk : ∀ x : (embedTy a).denote, x = (mapExpr e).eval ρ → r ∈ mgs(k, econs x ρ) → P) : P :=
  mgsupp_let_set e k ρ ((mapExpr e).eval ρ) rfl hr (hk _ rfl)

theorem mgsupp_bind {a b : Ty pqSig} (c : Comp pqxdhOps pqPrimIface Γ a)
    (k : Comp pqxdhOps pqPrimIface (a :: Γ) b) (ρ : Env (embedCtx Γ)) {r : (embedTy b).denote}
    (hr : r ∈ mgs(.bind c k, ρ)) : ∃ x ∈ mgs(c, ρ), r ∈ mgs(k, econs x ρ) := mem_gsupp_bind hr

theorem mgsupp_ret {t : Ty pqSig} (e : Expr pqxdhOps Γ t) (ρ : Env (embedCtx Γ)) {r : (embedTy t).denote}
    (hr : r ∈ mgs(.ret e, ρ)) : r = (mapExpr e).eval ρ := mem_gsupp_pure hr

theorem exprWork_bytesBeq_zero_le (m : ℕ+) (a b : Expr pqxdhOps Γ (LB m)) (ρ : Env (embedCtx Γ)) {L : Nat}
    (ha : ZeroWorkB (mapExpr a) = true) (hb : ZeroWorkB (mapExpr b) = true)
    (hL : min ((mapExpr a).eval ρ).length ((mapExpr b).eval ρ).length ≤ L) :
    exprWork (pqAuthEMF w).opX (mapExpr (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesBeq m a b)) ρ ≤
      139 * (L / w + 1) := by
  have heq := exprWork_bytesBeq_le (w := w) m a b ρ
  rw [exprWork_of_zeroWorkB _ ha ρ, exprWork_of_zeroWorkB _ hb ρ] at heq
  have := Nat.mul_le_mul_left 139 (Nat.add_le_add_right (Nat.div_le_div_right (c := w) hL) 1); omega

theorem exprWork_and_le (a b : Expr pqxdhOps Γ .bool) (ρ : Env (embedCtx Γ)) {Ma Mb : Nat}
    (ha : exprWork (pqAuthEMF w).opX (mapExpr a) ρ ≤ Ma)
    (hb : exprWork (pqAuthEMF w).opX (mapExpr b) ρ ≤ Mb) :
    exprWork (pqAuthEMF w).opX (mapExpr (.and a b)) ρ ≤ Ma + Mb := Nat.add_le_add ha hb

theorem exprWork_and_zero_left (a b : Expr pqxdhOps Γ .bool) (ρ : Env (embedCtx Γ)) {Mb : Nat}
    (ha : ZeroWorkB (mapExpr a) = true) (hb : exprWork (pqAuthEMF w).opX (mapExpr b) ρ ≤ Mb) :
    exprWork (pqAuthEMF w).opX (mapExpr (.and a b)) ρ ≤ Mb := by
  simpa only [Nat.zero_add] using exprWork_and_le a b ρ (le_of_eq (exprWork_of_zeroWorkB _ ha ρ)) hb

theorem exprWork_and_zero_right (a b : Expr pqxdhOps Γ .bool) (ρ : Env (embedCtx Γ)) {Ma : Nat}
    (ha : exprWork (pqAuthEMF w).opX (mapExpr a) ρ ≤ Ma) (hb : ZeroWorkB (mapExpr b) = true) :
    exprWork (pqAuthEMF w).opX (mapExpr (.and a b)) ρ ≤ Ma := by
  simpa only [Nat.add_zero] using exprWork_and_le a b ρ ha (le_of_eq (exprWork_of_zeroWorkB _ hb ρ))

theorem exprWork_boolOr_le (a b : Expr pqxdhOps Γ .bool) (ρ : Env (embedCtx Γ)) {Ma Mb : Nat}
    (ha : exprWork (pqAuthEMF w).opX (mapExpr a) ρ ≤ Ma)
    (hb : exprWork (pqAuthEMF w).opX (mapExpr b) ρ ≤ Mb) :
    exprWork (pqAuthEMF w).opX (mapExpr (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.boolOr a b)) ρ ≤ Ma + Mb := by
  change exprWork _ (mapExpr a) ρ + max 0 (exprWork _ (mapExpr b) ρ) ≤ Ma + Mb; omega

theorem exprWork_not_le (a : Expr pqxdhOps Γ .bool) (ρ : Env (embedCtx Γ)) {M : Nat}
    (ha : exprWork (pqAuthEMF w).opX (mapExpr a) ρ ≤ M) :
    exprWork (pqAuthEMF w).opX (mapExpr (.not a)) ρ ≤ M := ha

theorem exprWork_pair_zero_left {a b : Ty pqSig} (x : Expr pqxdhOps Γ a) (y : Expr pqxdhOps Γ b)
    (ρ : Env (embedCtx Γ)) {My : Nat} (hx : ZeroWorkB (mapExpr x) = true)
    (hy : exprWork (pqAuthEMF w).opX (mapExpr y) ρ ≤ My) :
    exprWork (pqAuthEMF w).opX (mapExpr (.pair x y)) ρ ≤ My := by
  change exprWork _ _ ρ + exprWork _ _ ρ ≤ My; rw [exprWork_of_zeroWorkB _ hx ρ, Nat.zero_add]; exact hy

end SpineCore

section MapQueryBounds

variable {w sW : Nat} {capG : AuthPTag → Nat}
  {qW : (g : AuthPTag) → g.dom.denote → Nat} (B : CpaQueryBnd qW) {Γ : List (Ty pqSig)}

local notation "mqX(" c ", " ρ ")" => dynX (I := pqAuthPrimIface) (nativeAnsAG pqAuthPrimAnsBridge capG) (pqAuthSiteD w sW (cpaCanonQW B)) (mapComp tlAuthPrim c) ρ
local notation "mqG(" c ", " ρ ")" => gsupp pqAuthPrimIface (nativeAnsAG pqAuthPrimAnsBridge capG) (wireEval (mapComp tlAuthPrim c) ρ)

private theorem mquery_of_qw {Γ' : List (Ty pqAtomicSig)} (g : AuthPTag) {Me Mq : Nat}
    (e : Expr pqAtomicOps Γ' g.dom) (ρ : Env Γ') (he : exprWork (pqAuthEMF w).opX e ρ ≤ Me)
    (hq : cpaCanonQW B g (e.eval ρ) ≤ Mq) :
    dynX (I := pqAuthPrimIface) (nativeAnsAG pqAuthPrimAnsBridge capG)
      (pqAuthSiteD w sW (cpaCanonQW B)) (.query g e) ρ ≤ Me + Mq :=
  dynX_query_le (A := nativeAnsAG pqAuthPrimAnsBridge capG) (W := pqAuthSiteD w sW (cpaCanonQW B)) g e ρ he hq

private theorem mquery_zero_of_qw {Γ' : List (Ty pqAtomicSig)} (g : AuthPTag) {Mq : Nat}
    (e : Expr pqAtomicOps Γ' g.dom) (ρ : Env Γ') (hz : ZeroWorkB e = true)
    (hq : cpaCanonQW B g (e.eval ρ) ≤ Mq) :
    dynX (I := pqAuthPrimIface) (nativeAnsAG pqAuthPrimAnsBridge capG)
      (pqAuthSiteD w sW (cpaCanonQW B)) (.query g e) ρ ≤ Mq := by
  simpa only [Nat.zero_add] using mquery_of_qw B g e ρ (le_of_eq (exprWork_of_zeroWorkB e hz ρ)) hq

private theorem mq_mono {g : AuthPTag} {x : g.dom.denote} {a b' : Nat}
    (hq : cpaCanonQW B g x ≤ B.κq * a + B.capQ g + (B.cQ + 24)) (hab : a ≤ b') :
    cpaCanonQW B g x ≤ B.κq * b' + B.capQ g + (B.cQ + 24) :=
  hq.trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left B.κq hab) _) _)

theorem mquery_pow8_le (e : Expr pqxdhOps Γ (LB 32)) (ρ : Env (embedCtx Γ)) {Me L : Nat}
    (he : exprWork (pqAuthEMF w).opX (mapExpr e) ρ ≤ Me) (hL : ((mapExpr e).eval ρ).length ≤ L) :
    mqX(_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.queryPrim .pow8 e, ρ) ≤
      Me + (B.κq * (9 * L + 11) + B.capQ (.inl .pow8) + (B.cQ + 24)) :=
  mquery_of_qw B (.inl .pow8) (mapExpr e) ρ he (mq_mono B (cpaQW_pow8_le B _) (by omega))

theorem mquery_pow8_zero (e : Expr pqxdhOps Γ (LB 32)) (ρ : Env (embedCtx Γ)) {L : Nat}
    (hz : ZeroWorkB (mapExpr e) = true) (hL : ((mapExpr e).eval ρ).length ≤ L) :
    mqX(_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.queryPrim .pow8 e, ρ) ≤
      B.κq * (9 * L + 11) + B.capQ (.inl .pow8) + (B.cQ + 24) :=
  mquery_zero_of_qw B (.inl .pow8) (mapExpr e) ρ hz (mq_mono B (cpaQW_pow8_le B _) (by omega))

theorem mgsupp_pow8_len_le (e : Expr pqxdhOps Γ (LB 32)) (ρ : Env (embedCtx Γ)) {y : Bytes}
    (hy : y ∈ mqG(_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.queryPrim .pow8 e, ρ)) :
    y.length ≤ capG (.inl .pow8) / 9 := gsupp_pow8_len_le (mapExpr e) ρ hy

theorem mquery_x25519Base_zero (e : Expr pqxdhOps Γ (LB 32)) (ρ : Env (embedCtx Γ)) {L : Nat}
    (hz : ZeroWorkB (mapExpr e) = true) (hL : ((mapExpr e).eval ρ).length ≤ L) :
    mqX(_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.queryPrim .x25519Base e, ρ) ≤
      B.κq * (9 * L + 11) + B.capQ (.inl .x25519Base) + (B.cQ + 24) :=
  mquery_zero_of_qw B (.inl .x25519Base) (mapExpr e) ρ hz (mq_mono B (cpaQW_x25519Base_le B _) (by omega))

theorem mgsupp_x25519Base_len_le (e : Expr pqxdhOps Γ (LB 32)) (ρ : Env (embedCtx Γ)) {y : Bytes}
    (hy : y ∈ mqG(_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.queryPrim .x25519Base e, ρ)) :
    y.length ≤ capG (.inl .x25519Base) / 9 := gsupp_x25519Base_len_le (mapExpr e) ρ hy

theorem mquery_x25519_le (e : Expr pqxdhOps Γ (.prod (LB 32) (LB 32))) (ρ : Env (embedCtx Γ))
    {Me L₁ L₂ : Nat} (he : exprWork (pqAuthEMF w).opX (mapExpr e) ρ ≤ Me)
    (hL₁ : ((mapExpr e).eval ρ).1.length ≤ L₁) (hL₂ : ((mapExpr e).eval ρ).2.length ≤ L₂) :
    mqX(_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.queryPrim .x25519 e, ρ) ≤
      Me + (B.κq * (9 * L₁ + 9 * L₂ + 12) + B.capQ (.inl .x25519) + (B.cQ + 24)) :=
  mquery_of_qw B (.inl .x25519) (mapExpr e) ρ he (mq_mono B (cpaQW_x25519_le B _ _) (by omega))

theorem mquery_x25519_zero (e : Expr pqxdhOps Γ (.prod (LB 32) (LB 32))) (ρ : Env (embedCtx Γ))
    {L₁ L₂ : Nat} (hz : ZeroWorkB (mapExpr e) = true)
    (hL₁ : ((mapExpr e).eval ρ).1.length ≤ L₁) (hL₂ : ((mapExpr e).eval ρ).2.length ≤ L₂) :
    mqX(_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.queryPrim .x25519 e, ρ) ≤
      B.κq * (9 * L₁ + 9 * L₂ + 12) + B.capQ (.inl .x25519) + (B.cQ + 24) :=
  mquery_zero_of_qw B (.inl .x25519) (mapExpr e) ρ hz (mq_mono B (cpaQW_x25519_le B _ _) (by omega))

theorem mgsupp_x25519_len_le (e : Expr pqxdhOps Γ (.prod (LB 32) (LB 32))) (ρ : Env (embedCtx Γ)) {y : Bytes}
    (hy : y ∈ mqG(_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.queryPrim .x25519 e, ρ)) :
    y.length ≤ capG (.inl .x25519) / 9 := gsupp_x25519_len_le (mapExpr e) ρ hy

theorem mquery_isCanonical_zero (e : Expr pqxdhOps Γ (LB 32)) (ρ : Env (embedCtx Γ)) {L : Nat}
    (hz : ZeroWorkB (mapExpr e) = true) (hL : ((mapExpr e).eval ρ).length ≤ L) :
    mqX(_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.queryPrim .isCanonical e, ρ) ≤
      B.κq * (9 * L + 11) + B.capQ (.inl .isCanonical) + (B.cQ + 24) :=
  mquery_zero_of_qw B (.inl .isCanonical) (mapExpr e) ρ hz (mq_mono B (cpaQW_isCanonical_le B _) (by omega))

theorem mquery_sigSign_le (m : ℕ+) (e : Expr pqxdhOps Γ (.prod (LB 32) (.prod (LB m) (LB 64))))
    (ρ : Env (embedCtx Γ)) {Me L₁ L₂ L₃ : Nat} (he : exprWork (pqAuthEMF w).opX (mapExpr e) ρ ≤ Me)
    (hL₁ : ((mapExpr e).eval ρ).1.length ≤ L₁) (hL₂ : ((mapExpr e).eval ρ).2.1.length ≤ L₂)
    (hL₃ : ((mapExpr e).eval ρ).2.2.length ≤ L₃) :
    mqX(_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.queryPrim (.sigSign m) e, ρ) ≤
      Me + (B.κq * (9 * L₁ + 9 * L₂ + 9 * L₃ + 13) + B.capQ (.inl (.sigSign m)) + (B.cQ + 24)) :=
  mquery_of_qw B (.inl (.sigSign m)) (mapExpr e) ρ he
    (mq_mono B (cpaQW_sigSign_le B m ((mapExpr e).eval ρ).1 ((mapExpr e).eval ρ).2.1 ((mapExpr e).eval ρ).2.2) (by omega))

theorem mquery_sigVerify_le (m : ℕ+) (e : Expr pqxdhOps Γ (.prod (LB 32) (.prod (LB m) (LB 64))))
    (ρ : Env (embedCtx Γ)) {Me L₁ L₂ L₃ : Nat} (he : exprWork (pqAuthEMF w).opX (mapExpr e) ρ ≤ Me)
    (hL₁ : ((mapExpr e).eval ρ).1.length ≤ L₁) (hL₂ : ((mapExpr e).eval ρ).2.1.length ≤ L₂)
    (hL₃ : ((mapExpr e).eval ρ).2.2.length ≤ L₃) :
    mqX(_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.queryPrim (.sigVerify m) e, ρ) ≤
      Me + (B.κq * (9 * L₁ + 9 * L₂ + 9 * L₃ + 13) + B.capQ (.inl (.sigVerify m)) + (B.cQ + 24)) :=
  mquery_of_qw B (.inl (.sigVerify m)) (mapExpr e) ρ he
    (mq_mono B (cpaQW_sigVerify_le B m ((mapExpr e).eval ρ).1 ((mapExpr e).eval ρ).2.1 ((mapExpr e).eval ρ).2.2) (by omega))

theorem mquery_kemKeyGen_zero (e : Expr pqxdhOps Γ (LB 64)) (ρ : Env (embedCtx Γ)) {L : Nat}
    (hz : ZeroWorkB (mapExpr e) = true) (hL : ((mapExpr e).eval ρ).length ≤ L) :
    mqX(_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.queryPrim .kemKeyGen e, ρ) ≤
      B.κq * (9 * L + 11) + B.capQ (.inl .kemKeyGen) + (B.cQ + 24) :=
  mquery_zero_of_qw B (.inl .kemKeyGen) (mapExpr e) ρ hz (mq_mono B (cpaQW_kemKeyGen_le B _) (by omega))

theorem mgsupp_kemKeyGen_len_le (e : Expr pqxdhOps Γ (LB 64)) (ρ : Env (embedCtx Γ)) {kp : Bytes × Bytes}
    (hkp : kp ∈ mqG(_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.queryPrim .kemKeyGen e, ρ)) :
    kp.1.length ≤ capG (.inl .kemKeyGen) / 9 ∧ kp.2.length ≤ capG (.inl .kemKeyGen) / 9 :=
  gsupp_kemKeyGen_len_le (mapExpr e) ρ hkp

theorem mquery_kemEncaps_zero (e : Expr pqxdhOps Γ (.prod (LB 1568) (LB 32))) (ρ : Env (embedCtx Γ))
    {L₁ L₂ : Nat} (hz : ZeroWorkB (mapExpr e) = true)
    (hL₁ : ((mapExpr e).eval ρ).1.length ≤ L₁) (hL₂ : ((mapExpr e).eval ρ).2.length ≤ L₂) :
    mqX(_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.queryPrim .kemEncaps e, ρ) ≤
      B.κq * (9 * L₁ + 9 * L₂ + 12) + B.capQ (.inl .kemEncaps) + (B.cQ + 24) :=
  mquery_zero_of_qw B (.inl .kemEncaps) (mapExpr e) ρ hz (mq_mono B (cpaQW_kemEncaps_le B _ _) (by omega))

theorem mgsupp_kemEncaps_len_le (e : Expr pqxdhOps Γ (.prod (LB 1568) (LB 32))) (ρ : Env (embedCtx Γ))
    {z : Option (Bytes × Bytes)} {ss ct : Bytes}
    (hz : z ∈ mqG(_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.queryPrim .kemEncaps e, ρ))
    (heq : z = some (ss, ct)) :
    ss.length ≤ capG (.inl .kemEncaps) / 9 ∧ ct.length ≤ capG (.inl .kemEncaps) / 9 :=
  gsupp_kemEncaps_len_le (mapExpr e) ρ hz heq

theorem mquery_kemDecaps_zero (e : Expr pqxdhOps Γ (.prod (LB 3168) (LB 1568))) (ρ : Env (embedCtx Γ))
    {L₁ L₂ : Nat} (hz : ZeroWorkB (mapExpr e) = true)
    (hL₁ : ((mapExpr e).eval ρ).1.length ≤ L₁) (hL₂ : ((mapExpr e).eval ρ).2.length ≤ L₂) :
    mqX(_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.queryPrim .kemDecaps e, ρ) ≤
      B.κq * (9 * L₁ + 9 * L₂ + 12) + B.capQ (.inl .kemDecaps) + (B.cQ + 24) :=
  mquery_zero_of_qw B (.inl .kemDecaps) (mapExpr e) ρ hz (mq_mono B (cpaQW_kemDecaps_le B _ _) (by omega))

theorem mgsupp_kemDecaps_len_le (e : Expr pqxdhOps Γ (.prod (LB 3168) (LB 1568))) (ρ : Env (embedCtx Γ))
    {z : Option Bytes} {ss : Bytes}
    (hz : z ∈ mqG(_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.queryPrim .kemDecaps e, ρ))
    (heq : z = some ss) : ss.length ≤ capG (.inl .kemDecaps) / 9 :=
  gsupp_kemDecaps_len_le (mapExpr e) ρ hz heq

theorem mquery_chainKdfSeed_zero (e : Expr pqxdhOps Γ (LB 32)) (ρ : Env (embedCtx Γ)) {L : Nat}
    (hz : ZeroWorkB (mapExpr e) = true) (hL : ((mapExpr e).eval ρ).length ≤ L) :
    mqX(_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.queryPrim .chainKdfSeed e, ρ) ≤
      B.κq * (9 * L + 13) + B.capQ (.inr .chainKdfSeed) + (B.cQ + 24) :=
  mquery_zero_of_qw B (.inr .chainKdfSeed) (mapExpr e) ρ hz (mq_mono B (cpaQW_chainKdfSeed_le B _) (by omega))

theorem mgsupp_chainKdfSeed_len_le (e : Expr pqxdhOps Γ (LB 32)) (ρ : Env (embedCtx Γ)) {y : Bytes}
    (hy : y ∈ mqG(_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.queryPrim .chainKdfSeed e, ρ)) :
    y.length ≤ capG (.inr .chainKdfSeed) / 9 := gsupp_chainKdfSeed_len_le (mapExpr e) ρ hy

theorem mquery_chainKdfNext_zero (e : Expr pqxdhOps Γ (LB 32)) (ρ : Env (embedCtx Γ)) {L : Nat}
    (hz : ZeroWorkB (mapExpr e) = true) (hL : ((mapExpr e).eval ρ).length ≤ L) :
    mqX(_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.queryPrim .chainKdfNext e, ρ) ≤
      B.κq * (9 * L + 13) + B.capQ (.inr .chainKdfNext) + (B.cQ + 24) :=
  mquery_zero_of_qw B (.inr .chainKdfNext) (mapExpr e) ρ hz (mq_mono B (cpaQW_chainKdfNext_le B _) (by omega))

theorem mquery_spqrInitSend_zero (p c : ℕ+) (e : Expr pqxdhOps Γ (.prod (LB 32) (LB 32)))
    (ρ : Env (embedCtx Γ)) {L₁ L₂ : Nat} (hz : ZeroWorkB (mapExpr e) = true)
    (hL₁ : ((mapExpr e).eval ρ).1.length ≤ L₁) (hL₂ : ((mapExpr e).eval ρ).2.length ≤ L₂) :
    mqX(_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.queryPrim (.spqrInitSend p c) e, ρ) ≤
      B.κq * (9 * L₁ + 9 * L₂ + 14) + B.capQ (.inr (.spqrInitSend p c)) + (B.cQ + 24) :=
  mquery_zero_of_qw B (.inr (.spqrInitSend p c)) (mapExpr e) ρ hz (mq_mono B (cpaQW_spqrInitSend_le B p c _ _) (by omega))

theorem mgsupp_spqrInitSend_len_le (p c : ℕ+) (e : Expr pqxdhOps Γ (.prod (LB 32) (LB 32)))
    (ρ : Env (embedCtx Γ)) {z : Option (Bytes × Option Bytes × Bytes)} {st : Bytes} {s? : Option Bytes} {msg : Bytes}
    (hz : z ∈ mqG(_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.queryPrim (.spqrInitSend p c) e, ρ))
    (heq : z = some (st, s?, msg)) :
    Option.elim s? 0 List.length ≤ capG (.inr (.spqrInitSend p c)) / 9 ∧
      msg.length ≤ capG (.inr (.spqrInitSend p c)) / 9 :=
  gsupp_spqrInitSend_len_le p c (mapExpr e) ρ hz heq

theorem mquery_spqrInitRecv_zero (p c : ℕ+) (e : Expr pqxdhOps Γ (.prod (LB 32) (LB c)))
    (ρ : Env (embedCtx Γ)) {L₁ L₂ : Nat} (hz : ZeroWorkB (mapExpr e) = true)
    (hL₁ : ((mapExpr e).eval ρ).1.length ≤ L₁) (hL₂ : ((mapExpr e).eval ρ).2.length ≤ L₂) :
    mqX(_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.queryPrim (.spqrInitRecv p c) e, ρ) ≤
      B.κq * (9 * L₁ + 9 * L₂ + 14) + B.capQ (.inr (.spqrInitRecv p c)) + (B.cQ + 24) :=
  mquery_zero_of_qw B (.inr (.spqrInitRecv p c)) (mapExpr e) ρ hz (mq_mono B (cpaQW_spqrInitRecv_le B p c _ _) (by omega))

theorem mgsupp_spqrInitRecv_len_le (p c : ℕ+) (e : Expr pqxdhOps Γ (.prod (LB 32) (LB c)))
    (ρ : Env (embedCtx Γ)) {z : Option (Bytes × Option Bytes)} {st : Bytes} {s? : Option Bytes}
    (hz : z ∈ mqG(_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.queryPrim (.spqrInitRecv p c) e, ρ))
    (heq : z = some (st, s?)) : Option.elim s? 0 List.length ≤ capG (.inr (.spqrInitRecv p c)) / 9 :=
  gsupp_spqrInitRecv_len_le p c (mapExpr e) ρ hz heq

theorem mquery_deriveMsgKeys_zero (s : ℕ+) (e : Expr pqxdhOps Γ (.prod (LB 32) (.opt (LB s))))
    (ρ : Env (embedCtx Γ)) {L₁ L₂ : Nat} (hz : ZeroWorkB (mapExpr e) = true)
    (hL₁ : ((mapExpr e).eval ρ).1.length ≤ L₁) (hL₂ : Option.elim ((mapExpr e).eval ρ).2 0 List.length ≤ L₂) :
    mqX(_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.queryPrim (.deriveMsgKeys s) e, ρ) ≤
      B.κq * (9 * L₁ + 9 * L₂ + 15) + B.capQ (.inr (.deriveMsgKeys s)) + (B.cQ + 24) :=
  mquery_zero_of_qw B (.inr (.deriveMsgKeys s)) (mapExpr e) ρ hz (mq_mono B (cpaQW_deriveMsgKeys_le B s _ _) (by omega))

theorem mgsupp_deriveMsgKeys_len_le (s : ℕ+) (e : Expr pqxdhOps Γ (.prod (LB 32) (.opt (LB s))))
    (ρ : Env (embedCtx Γ)) {mks : Bytes × Bytes × Bytes}
    (hm : mks ∈ mqG(_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.queryPrim (.deriveMsgKeys s) e, ρ)) :
    mks.1.length ≤ capG (.inr (.deriveMsgKeys s)) / 9 ∧ mks.2.1.length ≤ capG (.inr (.deriveMsgKeys s)) / 9 ∧
      mks.2.2.length ≤ capG (.inr (.deriveMsgKeys s)) / 9 :=
  gsupp_deriveMsgKeys_len_le s (mapExpr e) ρ hm

theorem mquery_aeadEnc_zero (a m c : ℕ+) (e : Expr pqxdhOps Γ (.prod SignalPqxdh.LegacyCosted.msgKeysT (.prod (LB a) (LB m))))
    (ρ : Env (embedCtx Γ)) {Lk₁ Lk₂ Lk₃ Lad Lpt : Nat} (hz : ZeroWorkB (mapExpr e) = true)
    (hk₁ : ((mapExpr e).eval ρ).1.1.length ≤ Lk₁) (hk₂ : ((mapExpr e).eval ρ).1.2.1.length ≤ Lk₂)
    (hk₃ : ((mapExpr e).eval ρ).1.2.2.length ≤ Lk₃) (had : ((mapExpr e).eval ρ).2.1.length ≤ Lad)
    (hpt : ((mapExpr e).eval ρ).2.2.length ≤ Lpt) :
    mqX(_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.queryPrim (.aeadEnc a m c) e, ρ) ≤
      B.κq * (9 * Lk₁ + 9 * Lk₂ + 9 * Lk₃ + 9 * Lad + 9 * Lpt + 17) + B.capQ (.inr (.aeadEnc a m c)) + (B.cQ + 24) :=
  mquery_zero_of_qw B (.inr (.aeadEnc a m c)) (mapExpr e) ρ hz
    (mq_mono B (cpaQW_aeadEnc_le B a m c ((mapExpr e).eval ρ).1 ((mapExpr e).eval ρ).2.1 ((mapExpr e).eval ρ).2.2) (by omega))

theorem mquery_aeadDec_zero (a c m : ℕ+) (e : Expr pqxdhOps Γ (.prod SignalPqxdh.LegacyCosted.msgKeysT (.prod (LB a) (LB c))))
    (ρ : Env (embedCtx Γ)) {Lk₁ Lk₂ Lk₃ Lad Lct : Nat} (hz : ZeroWorkB (mapExpr e) = true)
    (hk₁ : ((mapExpr e).eval ρ).1.1.length ≤ Lk₁) (hk₂ : ((mapExpr e).eval ρ).1.2.1.length ≤ Lk₂)
    (hk₃ : ((mapExpr e).eval ρ).1.2.2.length ≤ Lk₃) (had : ((mapExpr e).eval ρ).2.1.length ≤ Lad)
    (hct : ((mapExpr e).eval ρ).2.2.length ≤ Lct) :
    mqX(_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.queryPrim (.aeadDec a c m) e, ρ) ≤
      B.κq * (9 * Lk₁ + 9 * Lk₂ + 9 * Lk₃ + 9 * Lad + 9 * Lct + 17) + B.capQ (.inr (.aeadDec a c m)) + (B.cQ + 24) :=
  mquery_zero_of_qw B (.inr (.aeadDec a c m)) (mapExpr e) ρ hz
    (mq_mono B (cpaQW_aeadDec_le B a c m ((mapExpr e).eval ρ).1 ((mapExpr e).eval ρ).2.1 ((mapExpr e).eval ρ).2.2) (by omega))

end MapQueryBounds

end MapAuthPrimSpine

/-! ### Base Management Arms (`initPrin`, `corrupt`, `genSpk`, `genOpk`, `register`, `cpaBaseArmC`) -/

section BaseAndHoistHelpers

open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (Ext authHybridStateFixedTy authHybridStateTy
  authStateTy idealAuthSessionTy idealShadowTy preKeyBundleTy principalEntryTy RSF handshakeHdrTy
  p8PeerTy)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthAead (cpaPayloadTy cpaStTy)

variable {w sW : Nat} {capG : AuthPTag → Nat}
  {qW : (g : AuthPTag) → g.dom.denote → Nat} (B : CpaQueryBnd qW)

private theorem eFind_mem_of_some {α : Type} (K : Nat) (xs : List α) (p : α → Bool) {v : α}
    (h : (xs.take K).find? p = some v) : v ∈ xs :=
  List.mem_of_mem_take (List.mem_of_find?_eq_some h)

private theorem msample_x25519Base_ret_le {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (k : Comp pqxdhOps pqPrimIface (LB 32 :: LB 32 :: Γ) t) (ρ : Env (embedCtx Γ))
    (hk : ∀ sk pk, dynX (I := pqAuthPrimIface) (nativeAnsAG pqAuthPrimAnsBridge capG)
      (pqAuthSiteD w sW (cpaCanonQW B)) (mapComp tlAuthPrim k) (econs pk (econs sk ρ)) ≤ 0) :
    dynX (I := pqAuthPrimIface) (nativeAnsAG pqAuthPrimAnsBridge capG) (pqAuthSiteD w sW (cpaCanonQW B))
      (mapComp tlAuthPrim (.bind (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.samplePrim .bytes32)
        (.bind (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.queryPrim .x25519Base (.var .zero)) k))) ρ ≤
      3 * sW + 6000 + (B.κq * 299 + B.capQ (.inl .x25519Base) + (B.cQ + 24)) := by
  let Q1 := B.κq * (9 * 32 + 11) + B.capQ (.inl .x25519Base) + (B.cQ + 24)
  refine le_trans (b := (3 * sW + 6000) + (Q1 + 0)) ?_ (by dsimp only [Q1]; omega)
  refine mbind_le (w := w) (sW := sW) _ _ ρ (dynX_samplePrim_le _ (cpaCanonQW B) .bytes32 _) fun s0 hs0 =>
    mbind_le (w := w) (sW := sW) _ _ _
      (mquery_x25519Base_zero B _ _ rfl (Nat.le_of_eq (gsupp_mapSamp_bytes32_prim _ _ hs0))) fun pk _ => hk s0 pk

theorem cpaBaseArmC_dynX_le (S : Setup) {arg : Ty pqSig}
    (step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authHybridStateFixedTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSF)
    {Γ : List (Ty pqAtomicSig)} (x : (embedTy arg).denote)
    (s : (Ty.prod (embedTy cpaStTy) roBothAvlTy).denote) (ρ : Env Γ) {M : Nat}
    (hstep : dynX (I := pqAuthPrimIface) (nativeAnsAG pqAuthPrimAnsBridge capG) (pqAuthSiteD w sW (cpaCanonQW B))
      (mapComp tlAuthPrim (step
        (Γ₁ := [authHybridStateFixedTy, .prod authHybridStateFixedTy arg])
        (Γ₂ := [arg, authHybridStateFixedTy, .prod authHybridStateFixedTy arg])
        (Δ := [arg, authHybridStateFixedTy, .prod authHybridStateFixedTy arg]) .zero .zero))
      (econs x (econs s.1.2.2 (econs (s.1.2.2, x) enil))) ≤ M) :
    dynX (I := pqAuthPrimIface) (nativeAnsAG pqAuthPrimAnsBridge capG)
      (pqAuthSiteD w sW (cpaCanonQW B)) (cpaBaseArmC S step) (.cons x (.cons s ρ)) ≤ M := by
  dsimp only [cpaBaseArmC]
  refine AutoPqCanonMiscDynX.dynX_bind_zero_tail
    ((dynX_liftAuthPrim1_le _ _ _ (Me := 0) (Mc := M) le_rfl ?_).trans (by omega)) fun _ _ => le_rfl
  change dynX (I := pqAuthPrimIface) _ _ (mapComp tlAuthPrim _) (econs (a := .prod authHybridStateFixedTy arg) (s.1.2.2, x) enil) ≤ M
  exact mlet_set _ _ _ s.1.2.2 rfl rfl (mlet_set _ _ _ x rfl rfl hstep)

theorem initPrin1KeyFixedKB_dynX_le (F : AuthKindFuels) {Δ Γ₁ Γ₂ : List (Ty pqSig)}
    [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] (fhst : Var Γ₁ authHybridStateFixedTy) (u : Var Γ₂ .nat)
    (ρ : Env (embedCtx Δ)) :
    dynX (I := pqAuthPrimIface) (nativeAnsAG pqAuthPrimAnsBridge capG) (pqAuthSiteD w sW (cpaCanonQW B))
      (mapComp tlAuthPrim (initPrin1KeyFixedKB F fhst u)) ρ ≤
      3 * sW + 6000 + (B.κq * 299 + B.capQ (.inl .x25519Base) + (B.cQ + 24)) := by
  dsimp only [initPrin1KeyFixedKB, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.initPrin1KeyFixedB]
  exact mlet_free _ _ ρ rfl fun _ =>
    mite_zero _ _ _ _ rfl (fun _ => mret_zero _ _ rfl) fun _ =>
    mite_zero _ _ _ _ rfl (fun _ => mret_zero _ _ rfl) fun _ =>
    msample_x25519Base_ret_le B _ _ fun _ _ => mret_zero _ _ rfl

theorem corruptFixedKB_dynX_le (F : AuthKindFuels) {Δ Γ₁ Γ₂ : List (Ty pqSig)}
    [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] (fhst : Var Γ₁ authHybridStateFixedTy) (u : Var Γ₂ .nat)
    (ρ : Env (embedCtx Δ)) :
    dynX (I := pqAuthPrimIface) (nativeAnsAG pqAuthPrimAnsBridge capG) (pqAuthSiteD w sW (cpaCanonQW B))
      (mapComp tlAuthPrim (corruptFixedKB F fhst u)) ρ ≤ 0 := by
  dsimp only [corruptFixedKB, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.corruptFixedB]
  exact mlet_free _ _ ρ rfl fun _ =>
    mite_zero _ _ _ _ rfl (fun _ => mret_zero _ _ rfl) fun _ =>
    mcaseOpt_zero _ _ _ _ rfl (fun _ => mret_zero _ _ rfl) fun _ _ => mret_zero _ _ rfl

theorem genOpkFixedKB_dynX_le (F : AuthKindFuels) {Δ Γ₁ Γ₂ : List (Ty pqSig)}
    [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] (fhst : Var Γ₁ authHybridStateFixedTy)
    (x : Var Γ₂ (.prod .nat (.prod .nat .nat))) (ρ : Env (embedCtx Δ)) :
    dynX (I := pqAuthPrimIface) (nativeAnsAG pqAuthPrimAnsBridge capG) (pqAuthSiteD w sW (cpaCanonQW B))
      (mapComp tlAuthPrim (genOpkFixedKB F fhst x)) ρ ≤
      3 * sW + 6000 + (B.κq * 299 + B.capQ (.inl .x25519Base) + (B.cQ + 24)) := by
  dsimp only [genOpkFixedKB, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.genOpkFixedB]
  exact mlet_free _ _ ρ rfl fun _ =>
    mite_zero _ _ _ _ rfl (fun _ => mret_zero _ _ rfl) fun _ =>
    mite_zero _ _ _ _ rfl (fun _ => mret_zero _ _ rfl) fun _ =>
    msample_x25519Base_ret_le B _ _ fun _ _ => mret_zero _ _ rfl

theorem genSpkFixedKB_dynX_le (hw : 64 ≤ w) (F : AuthKindFuels) {Δ Γ₁ Γ₂ : List (Ty pqSig)}
    [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] (fhst : Var Γ₁ authHybridStateFixedTy)
    (x : Var Γ₂ (.prod .nat .nat)) (ρ : Env (embedCtx Δ)) {L_pk : Nat}
    (hPrin : ∀ e ∈ (ρ.get (embedVar (h₁.wk fhst))).1.1.2.2.1, e.2.2.2.1.length ≤ L_pk) :
    let L_xb := capG (.inl .x25519Base) / 9; let L_kg := capG (.inl .kemKeyGen) / 9
    dynX (I := pqAuthPrimIface) (nativeAnsAG pqAuthPrimAnsBridge capG) (pqAuthSiteD w sW (cpaCanonQW B))
      (mapComp tlAuthPrim (genSpkFixedKB F fhst x)) ρ ≤
      12 * sW + 34208 + 38 * (L_xb + L_kg) +
        B.κq * (18 * L_pk + 9 * L_xb + 9 * L_kg + 2085) +
        B.capQ (.inl .x25519Base) + B.capQ (.inl (.sigSign 33)) +
        B.capQ (.inl .kemKeyGen) + B.capQ (.inl (.sigSign 1569)) + 4 * (B.cQ + 24) := by
  intro L_xb L_kg
  let S3 := 3 * sW + 6000; let cQ24 := B.cQ + 24
  let Q1 := B.κq * (9 * 32 + 11) + B.capQ (.inl .x25519Base) + cQ24
  let Q2 := 38 * L_xb + 104 + (B.κq * (9 * L_pk + 9 * (L_xb + 1) + 9 * 64 + 13) + B.capQ (.inl (.sigSign 33)) + cQ24)
  let Q3 := B.κq * (9 * 64 + 11) + B.capQ (.inl .kemKeyGen) + cQ24
  let Q4 := 38 * L_kg + 104 + (B.κq * (9 * L_pk + 9 * (L_kg + 1) + 9 * 64 + 13) + B.capQ (.inl (.sigSign 1569)) + cQ24)
  dsimp only [genSpkFixedKB, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.genSpkFixedB]
  refine le_trans (b := S3 + (Q1 + (S3 + (Q2 + (S3 + (Q3 + (S3 + (Q4 + 10000)))))))) ?_
    (by dsimp only [S3, cQ24, Q1, Q2, Q3, Q4]; ring_nf; omega)
  set stVal := (ρ.get (embedVar (h₁.wk fhst))).1.1
  refine mlet_set _ _ ρ stVal rfl rfl <|
    mite_zero _ _ _ _ rfl (fun _ => mret_zero _ _ rfl) fun _ =>
    mite_zero _ _ _ _ rfl (fun _ => mret_zero _ _ rfl) fun _ =>
    mcaseOpt_zero _ _ _ _ rfl (fun _ => mret_zero _ _ rfl) fun uE huE => ?_
  have hsk_sign : uE.2.2.2.1.length ≤ L_pk := hPrin uE (eFind_mem_of_some F.K_on stVal.2.2.1 _ huE)
  refine mbind_le (w := w) (sW := sW) _ _ _ (dynX_samplePrim_le _ (cpaCanonQW B) .bytes32 _) fun spkSk hspkSk =>
    mbind_le (w := w) (sW := sW) _ _ _
      (mquery_x25519Base_zero B _ _ rfl (Nat.le_of_eq (gsupp_mapSamp_bytes32_prim _ _ hspkSk))) fun spkPk hspkPk =>
    mbind_le (w := w) (sW := sW) _ _ _ (dynX_samplePrim_le _ (cpaCanonQW B) .random64 _) fun r1 hr1 =>
    mbind_le (w := w) (sW := sW) _ _ _ ?_ fun _ _ =>
    mbind_le (w := w) (sW := sW) _ _ _ (dynX_samplePrim_le _ (cpaCanonQW B) .random64 _) fun seed hseed =>
    mbind_le (w := w) (sW := sW) _ _ _
      (mquery_kemKeyGen_zero B _ _ rfl (Nat.le_of_eq (gsupp_mapSamp_random64_prim _ _ hseed))) fun kp hkp =>
    mbind_le (w := w) (sW := sW) _ _ _ (dynX_samplePrim_le _ (cpaCanonQW B) .random64 _) fun r2 hr2 =>
    mbind_le (w := w) (sW := sW) _ _ _ ?_ fun _ _ => mret_const hw _ _ (c := 2) rfl (by omega)
  · have hspkPk_len : spkPk.length ≤ L_xb := mgsupp_x25519Base_len_le _ _ hspkPk
    have := opX_pbytesCons_le w SignalPqxdh.TAG_EC_DJB 32 spkPk
    exact mquery_sigSign_le B 33 _ _ (Me := 38 * L_xb + 104) (L₁ := L_pk) (L₂ := L_xb + 1) (L₃ := 64)
      (by change 0 + ((0 + (pqAuthEMF w).opX (.pbytesCons SignalPqxdh.TAG_EC_DJB 32) spkPk) + 0) ≤ _; omega)
      hsk_sign (by change (SignalPqxdh.TAG_EC_DJB :: spkPk).length ≤ _; rw [List.length_cons]; omega)
      (Nat.le_of_eq (gsupp_mapSamp_random64_prim _ _ hr1))
  · have hkp1_len : kp.1.length ≤ L_kg := (mgsupp_kemKeyGen_len_le _ _ hkp).1
    have := opX_pbytesCons_le w SignalPqxdh.TAG_KYBER_1024 1568 kp.1
    exact mquery_sigSign_le B 1569 _ _ (Me := 38 * L_kg + 104) (L₁ := L_pk) (L₂ := L_kg + 1) (L₃ := 64)
      (by change 0 + ((0 + (pqAuthEMF w).opX (.pbytesCons SignalPqxdh.TAG_KYBER_1024 1568) kp.1) + 0) ≤ _; omega)
      hsk_sign (by change (SignalPqxdh.TAG_KYBER_1024 :: kp.1).length ≤ _; rw [List.length_cons]; omega)
      (Nat.le_of_eq (gsupp_mapSamp_random64_prim _ _ hr2))

theorem registerFixedKB_dynX_le (hw : 64 ≤ w) {Δ Γ₁ Γ₂ : List (Ty pqSig)}
    [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] (fhst : Var Γ₁ authHybridStateFixedTy) (sk : Var Γ₂ (LB 32))
    (ρ : Env (embedCtx Δ)) :
    let L_xb := capG (.inl .x25519Base) / 9
    dynX (I := pqAuthPrimIface) (nativeAnsAG pqAuthPrimAnsBridge capG) (pqAuthSiteD w sW (cpaCanonQW B))
      (mapComp tlAuthPrim (registerFixedKB fhst sk)) ρ ≤
      5000 + B.κq * (9 * L_xb + 310) + B.capQ (.inl .x25519Base) + B.capQ (.inl .pow8) + 2 * (B.cQ + 24) := by
  intro L_xb
  let Q1 := B.κq * (9 * 32 + 11) + B.capQ (.inl .x25519Base) + (B.cQ + 24)
  let Q2 := B.κq * (9 * L_xb + 11) + B.capQ (.inl .pow8) + (B.cQ + 24)
  dsimp only [registerFixedKB, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.registerFixedB]
  refine le_trans (b := 5000 + (Q1 + (Q2 + 0))) ?_ (by dsimp only [Q1, Q2]; ring_nf; omega)
  refine mlet_free _ _ ρ rfl fun _ => mite_zero _ _ _ _ rfl (fun _ => mret_zero _ _ rfl) fun _ =>
    mite_le _ _ _ _ (Mb := 5000) (exprWork_le_of_constWorkCount hw _ (c := 1) rfl _)
      (fun _ => mret_zero _ _ rfl) fun hguard => ?_
  have hsk_len : (ρ.get (embedVar (h₂.wk sk))).length ≤ 32 := by
    change (!decide ((ρ.get (embedVar (h₂.wk sk))).length = 32)) = false at hguard
    exact Nat.le_of_eq (by simpa using hguard)
  exact mbind_le (w := w) (sW := sW) _ _ _ (mquery_x25519Base_zero B _ _ rfl hsk_len) fun _ hpk =>
    mbind_le (w := w) (sW := sW) _ _ _ (mquery_pow8_zero B _ _ rfl (mgsupp_x25519Base_len_le _ _ hpk)) fun _ _ =>
      mret_zero _ _ rfl

/-! ### Shared `AuthPrfHoist` & `AuthPrfBase` Step Helpers -/

theorem findHonestHC_dynX_le (S : Setup) (K : Nat) {Γ Δ : List (Ty pqSig)} [hst : Ext Γ Δ]
    (st : Var Γ authStateTy) (ik : Expr pqxdhOps Δ (LB 32)) (ρ : Env (embedCtx Δ)) {L_ik L_pk : Nat}
    (hikW : exprWork (pqAuthEMF w).opX (mapExpr ik) ρ = 0) (hikL : ((mapExpr ik).eval ρ).length ≤ L_ik)
    (hPrin : ∀ e ∈ (ρ.get (embedVar (hst.wk st))).2.2.1, e.2.2.1.length ≤ L_pk) :
    let L_p8 := capG (.inl .pow8) / 9
    let Q_ik := B.κq * (9 * L_ik + 11) + B.capQ (.inl .pow8) + (B.cQ + 24)
    let Q_iter := B.κq * (9 * L_pk + 11) + B.capQ (.inl .pow8) + (B.cQ + 24) + 139 * (L_p8 / w + 1)
    dynX (I := pqAuthPrimIface) (nativeAnsAG pqAuthPrimAnsBridge capG) (pqAuthSiteD w sW (cpaCanonQW B))
      (mapComp tlAuthPrim (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.findHonestHC S K st ik)) ρ ≤
      Q_ik + min K S.N_dh * Q_iter := by
  intro L_p8 Q_ik Q_iter; dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.findHonestHC]
  refine mbind_le (w := w) (sW := sW) _ _ ρ (by simpa only [Nat.zero_add] using mquery_pow8_le B ik ρ (Nat.le_of_eq hikW) hikL)
    fun _ hp1 => mfindM_zero (min K S.N_dh) _ _ _ rfl fun e he =>
      mbind_le (w := w) (sW := sW) _ _ _ (mquery_pow8_zero B _ _ rfl (hPrin e (List.mem_of_mem_take he)))
        fun _ _ => mret_le _ _ (exprWork_bytesBeq_zero_le 32 _ _ _ rfl rfl ((Nat.min_le_left _ _).trans (mgsupp_pow8_len_le ik ρ hp1)))

theorem findHonestHC_gsupp_mem (S : Setup) (K : Nat) {Γ Δ : List (Ty pqSig)} [hst : Ext Γ Δ]
    (st : Var Γ authStateTy) (ik : Expr pqxdhOps Δ (LB 32)) (ρ : Env (embedCtx Δ))
    {v : Nat × (Bytes × Bytes × Bytes × Bytes × Bool)}
    (hv : some v ∈ gsupp pqAuthPrimIface (nativeAnsAG pqAuthPrimAnsBridge capG)
      (wireEval (mapComp tlAuthPrim (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.findHonestHC S K st ik)) ρ)) :
    v ∈ (ρ.get (embedVar (hst.wk st))).2.2.1 := by
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.findHonestHC] at hv
  obtain ⟨_, _, hfind⟩ := mgsupp_bind _ _ ρ hv
  exact List.mem_of_mem_take (gsupp_findML_mem _ _ _ v hfind)

theorem findHonestC_dynX_le (S : Setup) (K : Nat) {Γ Δ : List (Ty pqSig)} [hst : Ext Γ Δ]
    (st : Var Γ authStateTy) (ik : Expr pqxdhOps Δ (LB 32)) (ρ : Env (embedCtx Δ)) {L_ik L_pk : Nat}
    (hikW : exprWork (pqAuthEMF w).opX (mapExpr ik) ρ = 0) (hikL : ((mapExpr ik).eval ρ).length ≤ L_ik)
    (hPrin : ∀ e ∈ (ρ.get (embedVar (hst.wk st))).2.2.1, e.2.2.1.length ≤ L_pk) :
    let L_p8 := capG (.inl .pow8) / 9
    let Q_iter := B.κq * (9 * L_ik + 9 * L_pk + 22) + 2 * B.capQ (.inl .pow8) + 2 * (B.cQ + 24) + 139 * (L_p8 / w + 1)
    dynX (I := pqAuthPrimIface) (nativeAnsAG pqAuthPrimAnsBridge capG) (pqAuthSiteD w sW (cpaCanonQW B))
      (mapComp tlAuthPrim (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.findHonestC S K st ik)) ρ ≤
      min K S.N_dh * Q_iter := by
  intro L_p8 Q_iter; dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.findHonestC]
  refine mlet_set _ _ ρ ((mapExpr ik).eval ρ) rfl hikW <|
    mfindM_zero (min K S.N_dh) _ _ _ rfl fun e he =>
      le_trans (b := (B.κq * (9 * L_ik + 11) + B.capQ (.inl .pow8) + (B.cQ + 24)) +
        ((B.κq * (9 * L_pk + 11) + B.capQ (.inl .pow8) + (B.cQ + 24)) + 139 * (L_p8 / w + 1)))
        (mbind_le (w := w) (sW := sW) _ _ _ (mquery_pow8_zero B _ _ rfl hikL) fun _ hp1 =>
          mbind_le (w := w) (sW := sW) _ _ _ (mquery_pow8_zero B _ _ rfl (hPrin e (List.mem_of_mem_take he))) fun _ _ =>
            mret_le _ _ (exprWork_bytesBeq_zero_le 32 _ _ _ rfl rfl ((Nat.min_le_left _ _).trans (mgsupp_pow8_len_le _ _ hp1))))
        (by dsimp only [Q_iter]; ring_nf; omega)

theorem isAdvRegC_dynX_le (K : Nat) {Γ Δ : List (Ty pqSig)} [hst : Ext Γ Δ]
    (st : Var Γ authStateTy) (pk : Expr pqxdhOps Δ (LB 32)) (ρ : Env (embedCtx Δ)) {L_in : Nat}
    (hpkW : exprWork (pqAuthEMF w).opX (mapExpr pk) ρ = 0) (hpkL : ((mapExpr pk).eval ρ).length ≤ L_in) :
    let L_p8 := capG (.inl .pow8) / 9
    dynX (I := pqAuthPrimIface) (nativeAnsAG pqAuthPrimAnsBridge capG) (pqAuthSiteD w sW (cpaCanonQW B))
      (mapComp tlAuthPrim (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.isAdvRegC K st pk)) ρ ≤
      B.κq * (9 * L_in + 11) + B.capQ (.inl .pow8) + (B.cQ + 24) + K * (139 * (L_p8 / w + 1)) := by
  intro L_p8; dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.isAdvRegC]
  refine mbind_le (w := w) (sW := sW) _ _ ρ (by simpa only [Nat.zero_add] using mquery_pow8_le B pk ρ (Nat.le_of_eq hpkW) hpkL)
    fun _ hp => mret_le _ _ ?_
  change 0 + loopX K _ _ ≤ _; rw [Nat.zero_add]
  exact loopX_le_mul K _ _ _ fun _ _ => exprWork_bytesBeq_zero_le 32 _ _ _ rfl rfl ((Nat.min_le_left _ _).trans (mgsupp_pow8_len_le pk ρ hp))

theorem isGameSpkHC_dynX_le (S : Setup) (K : Nat) {Γ Δ : List (Ty pqSig)} [hst : Ext Γ Δ]
    (st : Var Γ authStateTy) (pk : Expr pqxdhOps Δ (LB 32)) (ρ : Env (embedCtx Δ)) {L_in L_pk : Nat}
    (hpkW : exprWork (pqAuthEMF w).opX (mapExpr pk) ρ = 0) (hpkL : ((mapExpr pk).eval ρ).length ≤ L_in)
    (hSpk : ∀ e ∈ (ρ.get (embedVar (hst.wk st))).2.2.2.1, e.2.2.1.length ≤ L_pk) :
    let L_p8 := capG (.inl .pow8) / 9
    let Q_in := B.κq * (9 * L_in + 11) + B.capQ (.inl .pow8) + (B.cQ + 24)
    let Q_iter := B.κq * (9 * L_pk + 11) + B.capQ (.inl .pow8) + (B.cQ + 24) + 139 * (L_p8 / w + 1)
    dynX (I := pqAuthPrimIface) (nativeAnsAG pqAuthPrimAnsBridge capG) (pqAuthSiteD w sW (cpaCanonQW B))
      (mapComp tlAuthPrim (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.isGameSpkHC S K st pk)) ρ ≤
      Q_in + min K S.N_dh * Q_iter := by
  intro L_p8 Q_in Q_iter; dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.isGameSpkHC]
  refine mbind_le (w := w) (sW := sW) _ _ ρ (by simpa only [Nat.zero_add] using mquery_pow8_le B pk ρ (Nat.le_of_eq hpkW) hpkL)
    fun _ hp2 => manyM_zero (min K S.N_dh) _ _ _ rfl fun e he =>
      mbind_le (w := w) (sW := sW) _ _ _ (mquery_pow8_zero B _ _ rfl (hSpk e (List.mem_of_mem_take he)))
        fun _ _ => mret_le _ _ (exprWork_bytesBeq_zero_le 32 _ _ _ rfl rfl ((Nat.min_le_right _ _).trans (mgsupp_pow8_len_le pk ρ hp2)))

theorem isGameOpkHC_dynX_le (S : Setup) (K : Nat) {Γ Δ : List (Ty pqSig)} [hst : Ext Γ Δ]
    (st : Var Γ authStateTy) (pk : Expr pqxdhOps Δ (LB 32)) (ρ : Env (embedCtx Δ)) {L_in L_pk : Nat}
    (hpkW : exprWork (pqAuthEMF w).opX (mapExpr pk) ρ = 0) (hpkL : ((mapExpr pk).eval ρ).length ≤ L_in)
    (hOpk : ∀ e ∈ (ρ.get (embedVar (hst.wk st))).2.2.2.2.1, e.2.2.1.length ≤ L_pk) :
    let L_p8 := capG (.inl .pow8) / 9
    let Q_in := B.κq * (9 * L_in + 11) + B.capQ (.inl .pow8) + (B.cQ + 24)
    let Q_iter := B.κq * (9 * L_pk + 11) + B.capQ (.inl .pow8) + (B.cQ + 24) + 139 * (L_p8 / w + 1)
    dynX (I := pqAuthPrimIface) (nativeAnsAG pqAuthPrimAnsBridge capG) (pqAuthSiteD w sW (cpaCanonQW B))
      (mapComp tlAuthPrim (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.isGameOpkHC S K st pk)) ρ ≤
      Q_in + min K S.N_dh * Q_iter := by
  intro L_p8 Q_in Q_iter; dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.isGameOpkHC]
  refine mbind_le (w := w) (sW := sW) _ _ ρ (by simpa only [Nat.zero_add] using mquery_pow8_le B pk ρ (Nat.le_of_eq hpkW) hpkL)
    fun _ hp2 => manyM_zero (min K S.N_dh) _ _ _ rfl fun e he =>
      mbind_le (w := w) (sW := sW) _ _ _ (mquery_pow8_zero B _ _ rfl (hOpk e (List.mem_of_mem_take he)))
        fun _ _ => mret_le _ _ (exprWork_bytesBeq_zero_le 32 _ _ _ rfl rfl ((Nat.min_le_right _ _).trans (mgsupp_pow8_len_le pk ρ hp2)))

theorem koskBundleOkHC_dynX_le (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    [hst : Ext Γ₁ Δ] [hbu : Ext Γ₂ Δ] (st : Var Γ₁ authStateTy) (bu : Var Γ₂ preKeyBundleTy)
    (ρ : Env (embedCtx Δ)) {L_bu L_pk : Nat}
    (hIk : (ρ.get (embedVar (hbu.wk bu))).1.length ≤ L_bu)
    (hSpkB : (ρ.get (embedVar (hbu.wk bu))).2.2.1.length ≤ L_bu)
    (hOpkB : ∀ o, (ρ.get (embedVar (hbu.wk bu))).2.2.2.2.1 = some o → o.2.length ≤ L_bu)
    (hPrin : ∀ e ∈ (ρ.get (embedVar (hst.wk st))).2.2.1, e.2.2.1.length ≤ L_pk)
    (hSpk : ∀ e ∈ (ρ.get (embedVar (hst.wk st))).2.2.2.1, e.2.2.1.length ≤ L_pk)
    (hOpk : ∀ e ∈ (ρ.get (embedVar (hst.wk st))).2.2.2.2.1, e.2.2.1.length ≤ L_pk) :
    let L_p8 := capG (.inl .pow8) / 9
    let Q_in := B.κq * (9 * L_bu + 11) + B.capQ (.inl .pow8) + (B.cQ + 24)
    let Q_iter := B.κq * (9 * L_pk + 11) + B.capQ (.inl .pow8) + (B.cQ + 24) + 139 * (L_p8 / w + 1)
    dynX (I := pqAuthPrimIface) (nativeAnsAG pqAuthPrimAnsBridge capG) (pqAuthSiteD w sW (cpaCanonQW B))
      (mapComp tlAuthPrim (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.koskBundleOkHC S K st bu)) ρ ≤
      6 * Q_in + 3 * (min K S.N_dh * Q_iter) + 3 * (K * (139 * (L_p8 / w + 1))) := by
  intro L_p8 Q_in Q_iter
  let M_adv := Q_in + K * (139 * (L_p8 / w + 1)); let M_dh := Q_in + min K S.N_dh * Q_iter
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.koskBundleOkHC]
  refine le_trans (b := M_dh + (M_adv + (M_dh + (M_adv + (M_dh + (M_adv + 0)))))) ?_ (by dsimp only [M_adv, M_dh]; ring_nf; omega)
  exact mbind_le (w := w) (sW := sW) _ _ ρ (findHonestHC_dynX_le B S K st _ ρ rfl hIk hPrin) fun _ _ =>
    mbind_le (w := w) (sW := sW) _ _ _ (isAdvRegC_dynX_le B K st _ _ rfl hIk) fun _ _ =>
    mbind_le (w := w) (sW := sW) _ _ _ (isGameSpkHC_dynX_le B S K st _ _ rfl hSpkB hSpk) fun _ _ =>
    mbind_le (w := w) (sW := sW) _ _ _ (isAdvRegC_dynX_le B K st _ _ rfl hSpkB) fun _ _ =>
    mcaseOpt_zero _ _ _ _ rfl (fun _ => mret_zero _ _ rfl) fun o ho =>
      mbind_le (w := w) (sW := sW) _ _ _ (isGameOpkHC_dynX_le B S K st _ _ rfl (hOpkB o ho) hOpk) fun _ _ =>
      mbind_le (w := w) (sW := sW) _ _ _ (isAdvRegC_dynX_le B K st _ _ rfl (hOpkB o ho)) fun _ _ => mret_zero _ _ rfl

theorem koskSenderOkC_dynX_le (S : Setup) (K : Nat) {Γ Δ : List (Ty pqSig)} [hst : Ext Γ Δ]
    (st : Var Γ authStateTy) (ik : Expr pqxdhOps Δ (LB 32)) (ρ : Env (embedCtx Δ)) {L_ik L_pk : Nat}
    (hikW : exprWork (pqAuthEMF w).opX (mapExpr ik) ρ = 0) (hikL : ((mapExpr ik).eval ρ).length ≤ L_ik)
    (hPrin : ∀ e ∈ (ρ.get (embedVar (hst.wk st))).2.2.1, e.2.2.1.length ≤ L_pk) :
    let L_p8 := capG (.inl .pow8) / 9
    let Q_iter := B.κq * (9 * L_ik + 9 * L_pk + 22) + 2 * B.capQ (.inl .pow8) + 2 * (B.cQ + 24) + 139 * (L_p8 / w + 1)
    dynX (I := pqAuthPrimIface) (nativeAnsAG pqAuthPrimAnsBridge capG) (pqAuthSiteD w sW (cpaCanonQW B))
      (mapComp tlAuthPrim (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.koskSenderOkC S K st ik)) ρ ≤
      min K S.N_dh * Q_iter + (B.κq * (9 * L_ik + 11) + B.capQ (.inl .pow8) + (B.cQ + 24) + K * (139 * (L_p8 / w + 1))) := by
  intro L_p8 Q_iter
  let M_adv := B.κq * (9 * L_ik + 11) + B.capQ (.inl .pow8) + (B.cQ + 24) + K * (139 * (L_p8 / w + 1))
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.koskSenderOkC]
  refine le_trans (b := min K S.N_dh * Q_iter + (M_adv + 0)) ?_ (by dsimp only [M_adv]; omega)
  exact mlet_set _ _ ρ ((mapExpr ik).eval ρ) rfl hikW <|
    mbind_le (w := w) (sW := sW) _ _ _ (findHonestC_dynX_le B S K st _ _ rfl hikL hPrin) fun _ _ =>
    mbind_le (w := w) (sW := sW) _ _ _ (isAdvRegC_dynX_le B K st _ _ rfl hikL) fun _ _ => mret_zero _ _ rfl

theorem checkBundleProvenanceExactHC_dynX_le (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    [hst : Ext Γ₁ Δ] [hbu : Ext Γ₂ Δ] (st : Var Γ₁ authStateTy) (bu : Var Γ₂ preKeyBundleTy)
    (ρ : Env (embedCtx Δ)) {L_bu L_pk L_kem : Nat}
    (hIk : (ρ.get (embedVar (hbu.wk bu))).1.length ≤ L_bu)
    (hOpkB : ∀ o, (ρ.get (embedVar (hbu.wk bu))).2.2.2.2.1 = some o → o.2.length ≤ L_bu)
    (hPrin : ∀ e ∈ (ρ.get (embedVar (hst.wk st))).2.2.1, e.2.2.1.length ≤ L_pk)
    (hSpk : ∀ e ∈ (ρ.get (embedVar (hst.wk st))).2.2.2.1, e.2.2.1.length ≤ L_pk ∧ e.2.2.2.2.2.1.length ≤ L_kem)
    (hOpk : ∀ e ∈ (ρ.get (embedVar (hst.wk st))).2.2.2.2.1, e.2.2.1.length ≤ L_pk) :
    let L_p8 := capG (.inl .pow8) / 9
    let Q_in := B.κq * (9 * L_bu + 11) + B.capQ (.inl .pow8) + (B.cQ + 24)
    let Q_iter := B.κq * (9 * L_pk + 11) + B.capQ (.inl .pow8) + (B.cQ + 24) + 139 * (L_p8 / w + 1)
    dynX (I := pqAuthPrimIface) (nativeAnsAG pqAuthPrimAnsBridge capG) (pqAuthSiteD w sW (cpaCanonQW B))
      (mapComp tlAuthPrim (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.checkBundleProvenanceExactHC S K st bu)) ρ ≤
      2 * Q_in + 2 * (min K S.N_dh * Q_iter) + K * (139 * (L_pk / w + 1) + 139 * (L_kem / w + 1)) := by
  intro L_p8 Q_in Q_iter
  let M_dh := Q_in + min K S.N_dh * Q_iter; let M_spk := K * (139 * (L_pk / w + 1)); let M_pq := K * (139 * (L_kem / w + 1))
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.checkBundleProvenanceExactHC]
  refine le_trans (b := M_dh + (M_spk + (M_pq + (M_dh + 0)))) ?_ (by dsimp only [M_dh, M_spk, M_pq]; ring_nf; omega)
  refine mbind_le (w := w) (sW := sW) _ _ ρ (findHonestHC_dynX_le B S K st _ ρ rfl hIk hPrin) fun _ _ =>
    mcaseOpt_zero _ _ _ _ rfl (fun _ => mret_zero _ _ rfl) fun _ _ => mlet_free _ _ _ rfl fun _ =>
    mlet_le_free (w := w) (sW := sW) _ _ _ ?_ fun _ =>
    mlet_le_free (w := w) (sW := sW) _ _ _ ?_ fun _ =>
    mbind_le (w := w) (sW := sW) _ _ _ ?_ fun _ _ => mret_zero _ _ rfl
  · change 0 + loopX K _ _ ≤ _; rw [Nat.zero_add]
    exact loopX_le_mul K _ _ _ fun b hb => exprWork_and_zero_left _ _ _ rfl
      (exprWork_bytesBeq_zero_le 32 _ _ _ rfl rfl ((Nat.min_le_left _ _).trans (hSpk b (List.mem_of_mem_take hb)).1))
  · change 0 + loopX K _ _ ≤ _; rw [Nat.zero_add]
    exact loopX_le_mul K _ _ _ fun b hb => exprWork_and_zero_left _ _ _ rfl
      (exprWork_bytesBeq_zero_le 1568 _ _ _ rfl rfl ((Nat.min_le_left _ _).trans (hSpk b (List.mem_of_mem_take hb)).2))
  · exact mcaseOpt_zero _ _ _ _ rfl (fun _ => mret_zero _ _ rfl) fun o ho =>
      mbind_le (w := w) (sW := sW) _ _ _ (mquery_pow8_zero B _ _ rfl (hOpkB o ho)) fun _ hp2 =>
      manyM_zero (min K S.N_dh) _ _ _ rfl fun e he =>
      mbind_le (w := w) (sW := sW) _ _ _ (mquery_pow8_zero B _ _ rfl (hOpk e (List.mem_of_mem_take he))) fun _ _ =>
        mret_le _ _ (exprWork_and_zero_left _ _ _ rfl
          (exprWork_bytesBeq_zero_le 32 _ _ _ rfl rfl ((Nat.min_le_right _ _).trans (mgsupp_pow8_len_le _ _ hp2))))

theorem spkHonIdealFromPeerHC_dynX_le (S : Setup) (K : Nat) {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)}
    [hst : Ext Γ₁ Δ] [hpp : Ext Γ₂ Δ] [hbu : Ext Γ₃ Δ]
    (st : Var Γ₁ authStateTy) (pp : Var Γ₂ (.opt (.prod .nat principalEntryTy))) (bu : Var Γ₃ preKeyBundleTy)
    (ρ : Env (embedCtx Δ)) {L_bu L_pk : Nat}
    (hSpkB : (ρ.get (embedVar (hbu.wk bu))).2.2.1.length ≤ L_bu)
    (hSpk : ∀ e ∈ (ρ.get (embedVar (hst.wk st))).2.2.2.1, e.2.2.1.length ≤ L_pk) :
    let L_p8 := capG (.inl .pow8) / 9
    let Q_in := B.κq * (9 * L_bu + 11) + B.capQ (.inl .pow8) + (B.cQ + 24)
    let Q_iter := B.κq * (9 * L_pk + 11) + B.capQ (.inl .pow8) + (B.cQ + 24) + 139 * (L_p8 / w + 1) + 139 * (L_pk / w + 1)
    dynX (I := pqAuthPrimIface) (nativeAnsAG pqAuthPrimAnsBridge capG) (pqAuthSiteD w sW (cpaCanonQW B))
      (mapComp tlAuthPrim (_root_.SignalPqxdh.Security.ReductionDsl.AuthAead.spkHonIdealFromPeerHC S K st pp bu)) ρ ≤
      Q_in + min K S.N_dh * Q_iter := by
  intro L_p8 Q_in Q_iter; dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthAead.spkHonIdealFromPeerHC]
  refine mcaseOpt_zero _ _ _ ρ rfl (fun _ => mret_zero _ _ rfl) fun _ _ =>
    mlet_free _ _ _ rfl fun _ => mlet_free _ _ _ rfl fun _ =>
    mbind_le (w := w) (sW := sW) _ _ _ (mquery_pow8_zero B _ _ rfl hSpkB) fun _ hp2 =>
    manyM_zero (min K S.N_dh) _ _ _ rfl fun b hb =>
      le_trans (b := (B.κq * (9 * L_pk + 11) + B.capQ (.inl .pow8) + (B.cQ + 24)) + (139 * (L_p8 / w + 1) + 139 * (L_pk / w + 1)))
        (mbind_le (w := w) (sW := sW) _ _ _ (mquery_pow8_zero B _ _ rfl (hSpk b (List.mem_of_mem_take hb))) fun _ _ =>
          mret_le _ _ (exprWork_and_zero_left _ _ _ rfl (exprWork_boolOr_le _ _ _
            (exprWork_and_zero_left _ _ _ rfl (exprWork_bytesBeq_zero_le 32 _ _ _ rfl rfl ((Nat.min_le_right _ _).trans (mgsupp_pow8_len_le _ _ hp2))))
            (exprWork_bytesBeq_zero_le 32 _ _ _ rfl rfl ((Nat.min_le_left _ _).trans (hSpk b (List.mem_of_mem_take hb)))))))
        (by dsimp only [Q_iter]; omega)

theorem matchIdealHC_dynX_le {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Γ₆ Δ : List (Ty pqSig)}
    [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] [h₃ : Ext Γ₃ Δ] [h₄ : Ext Γ₄ Δ] [h₅ : Ext Γ₅ Δ] [h₆ : Ext Γ₆ Δ]
    (ikB : Var Γ₁ (LB 32)) (spkB : Var Γ₂ (LB 32)) (opkB? : Var Γ₃ (.opt (LB 32)))
    (pqspkB : Var Γ₄ (LB 1568)) (hdr : Var Γ₅ handshakeHdrTy)
    (s : Var Γ₆ (.prod idealAuthSessionTy p8PeerTy)) (ρ : Env (embedCtx Δ)) {L_pk L_kem : Nat}
    (hikB : (ρ.get (embedVar (h₁.wk ikB))).length ≤ L_pk)
    (hspkB : (ρ.get (embedVar (h₂.wk spkB))).length ≤ L_pk)
    (hopkB : ∀ pk, ρ.get (embedVar (h₃.wk opkB?)) = some pk → pk.length ≤ L_pk)
    (hpqB : (ρ.get (embedVar (h₄.wk pqspkB))).length ≤ L_kem)
    (hhdrIk : (ρ.get (embedVar (h₅.wk hdr))).1.length ≤ 32)
    (hhdrEk : (ρ.get (embedVar (h₅.wk hdr))).2.1.length ≤ 32)
    (hsIk : (ρ.get (embedVar (h₆.wk s))).1.2.1.length ≤ L_pk)
    (hsEk : (ρ.get (embedVar (h₆.wk s))).1.2.2.2.2.2.1.length ≤ L_pk)
    (hsCt : (ρ.get (embedVar (h₆.wk s))).1.2.2.2.2.2.2.2.1.length ≤ L_kem) :
    let L_p8 := capG (.inl .pow8) / 9
    dynX (I := pqAuthPrimIface) (nativeAnsAG pqAuthPrimAnsBridge capG) (pqAuthSiteD w sW (cpaCanonQW B))
      (mapComp tlAuthPrim (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.matchIdealHC ikB spkB opkB? pqspkB hdr s)) ρ ≤
      B.κq * (45 * L_pk + 653) + 7 * B.capQ (.inl .pow8) + 7 * (B.cQ + 24) +
        5 * (139 * (L_p8 / w + 1)) + 2 * (139 * (L_kem / w + 1)) := by
  intro L_p8
  let Q32 := B.κq * (9 * 32 + 11) + B.capQ (.inl .pow8) + (B.cQ + 24)
  let Qpk := B.κq * (9 * L_pk + 11) + B.capQ (.inl .pow8) + (B.cQ + 24)
  let E_p8 := 139 * (L_p8 / w + 1); let E_kem := 139 * (L_kem / w + 1)
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.matchIdealHC]
  refine le_trans (b := Q32 + (Qpk + (Qpk + (Qpk + ((Qpk + E_p8) + (Q32 + (Qpk +
      ((((E_p8 + E_p8) + E_p8) + E_p8) + E_kem + E_kem)))))))) ?_ (by dsimp only [Q32, Qpk, E_p8, E_kem]; ring_nf; omega)
  refine mbind_le (w := w) (sW := sW) _ _ ρ (mquery_pow8_zero B _ _ rfl hhdrIk) fun _ hpIk1 =>
    mbind_le (w := w) (sW := sW) _ _ _ (mquery_pow8_zero B _ _ rfl hsIk) fun _ _ =>
    mbind_le (w := w) (sW := sW) _ _ _ (mquery_pow8_zero B _ _ rfl hikB) fun _ hpPeer =>
    mbind_le (w := w) (sW := sW) _ _ _ (mquery_pow8_zero B _ _ rfl hspkB) fun _ hpSpk1 =>
    mbind_le (w := w) (sW := sW) _ _ _ (M₁ := Qpk + E_p8) ?_ fun _ _ =>
    mbind_le (w := w) (sW := sW) _ _ _ (mquery_pow8_zero B _ _ rfl hhdrEk) fun _ hpEk1 =>
    mbind_le (w := w) (sW := sW) _ _ _ (mquery_pow8_zero B _ _ rfl hsEk) fun _ _ =>
      mret_le _ _ (exprWork_and_le _ _ _ (exprWork_and_le _ _ _ (exprWork_and_le _ _ _
        (exprWork_and_zero_right _ _ _ (exprWork_and_le _ _ _ (exprWork_and_le _ _ _
          (exprWork_bytesBeq_zero_le 32 _ _ _ rfl rfl ((Nat.min_le_left _ _).trans (mgsupp_pow8_len_le _ _ hpIk1)))
          (exprWork_bytesBeq_zero_le 32 _ _ _ rfl rfl ((Nat.min_le_left _ _).trans (mgsupp_pow8_len_le _ _ hpPeer))))
          (exprWork_bytesBeq_zero_le 32 _ _ _ rfl rfl ((Nat.min_le_left _ _).trans (mgsupp_pow8_len_le _ _ hpSpk1)))) rfl)
        (exprWork_bytesBeq_zero_le 32 _ _ _ rfl rfl ((Nat.min_le_left _ _).trans (mgsupp_pow8_len_le _ _ hpEk1))))
        (exprWork_bytesBeq_zero_le 1568 _ _ _ rfl rfl ((Nat.min_le_left _ _).trans hpqB)))
        (exprWork_bytesBeq_zero_le 1568 _ _ _ rfl rfl ((Nat.min_le_right _ _).trans hsCt)))
  exact mcaseOpt_zero _ _ _ _ rfl
    (fun _ => mcaseOpt_zero _ _ _ _ rfl (fun _ => mret_zero _ _ rfl) (fun _ _ => mret_zero _ _ rfl))
    fun pk1 hpk1 => mcaseOpt_zero _ _ _ _ rfl (fun _ => mret_zero _ _ rfl) fun _ _ =>
      mbind_le (w := w) (sW := sW) _ _ _ (mquery_pow8_zero B _ _ rfl (hopkB pk1 hpk1)) fun _ hq1 =>
        mret_le _ _ (exprWork_bytesBeq_zero_le 32 _ _ _ rfl rfl ((Nat.min_le_left _ _).trans (mgsupp_pow8_len_le _ _ hq1)))

theorem exprWork_kyberCheckE_le (hw : 64 ≤ w) (K : Nat) {Γ : List (Ty pqSig)}
    (used : Expr pqxdhOps Γ (.list (.prod .nat (.prod SignalPqxdh.LegacyCosted.U32 (.prod SignalPqxdh.LegacyCosted.U32 (LB 32))))))
    (entry : Expr pqxdhOps Γ (.prod .nat (.prod SignalPqxdh.LegacyCosted.U32 (.prod SignalPqxdh.LegacyCosted.U32 (LB 32)))))
    (ρ : Env (embedCtx Γ)) {L_ek : Nat}
    (hu : exprWork (pqAuthEMF w).opX (mapExpr used) ρ = 0)
    (he : exprWork (pqAuthEMF w).opX (mapExpr entry) ρ = 0)
    (hL : ((mapExpr entry).eval ρ).2.2.2.length ≤ L_ek) :
    exprWork (pqAuthEMF w).opX (mapExpr (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.kyberCheckE K used entry)) ρ ≤
      K * (139 * (L_ek / w + 1) + 10000) := by
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.kyberCheckE,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eLet2, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eLet,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eAny, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.kyberEq,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.natEq, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.u32Beq,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesBeq, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v,
    Ext.wk, Ext.refl, Ext.step, pqxdhOps, _root_.ReductionDsl.Ops.sum, Sum.elim,
    SignalPqxdh.LegacyCosted.pqBytesOps, SignalPqxdh.LegacyCosted.pqU32Ops,
    mapExpr, mapOpExpr, embedVar, aop, exprWork, Expr.eval, Env.get]
  rw [hu, he]; simp only [Nat.zero_add, Nat.add_zero, max_self]
  refine loopX_le_mul K _ _ _ fun t _ => ?_
  let eV := (mapExpr entry).eval ρ
  have hu1 := opX_of_constOpB hw .pu32Eq rfl (eV.2.1, t.2.1)
  have hu2 := opX_of_constOpB hw .pu32Eq rfl (eV.2.2.1, t.2.2.1)
  have heq := opX_pbytesEq_le (w := w) 32 32 eV.2.2.2 t.2.2.2
  have hm : min eV.2.2.2.length t.2.2.2.length / w ≤ L_ek / w := Nat.div_le_div_right ((Nat.min_le_left _ _).trans hL)
  have : 139 * (min eV.2.2.2.length t.2.2.2.length / w + 1) ≤ 139 * (L_ek / w + 1) := Nat.mul_le_mul_left 139 (by omega)
  change (pqAuthEMF w).opX .pu32Eq (eV.2.1, t.2.1) + ((pqAuthEMF w).opX .pu32Eq (eV.2.2.1, t.2.2.1) +
    (pqAuthEMF w).opX (.pbytesEq 32 32) (eV.2.2.2, t.2.2.2)) ≤ 139 * (L_ek / w + 1) + 10000
  omega

theorem hkdfRoC_dynX_le (K : Nat) {Γ Δ : List (Ty pqSig)} {hst : Ext Γ Δ}
    (st : Var Γ authStateTy) (sec : Expr pqxdhOps Δ (LB 192)) (ρ : Env (embedCtx Δ)) {L_sec : Nat}
    (hsecW : exprWork (pqAuthEMF w).opX (mapExpr sec) ρ = 0) (hsecL : ((mapExpr sec).eval ρ).length ≤ L_sec) :
    dynX (I := pqAuthPrimIface) (nativeAnsAG pqAuthPrimAnsBridge capG) (pqAuthSiteD w sW (cpaCanonQW B))
      (mapComp tlAuthPrim (@_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.hkdfRoC K Γ Δ st hst sec)) ρ ≤
      K * (139 * (L_sec / w + 1)) + 3 * sW + 6000 := by
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.hkdfRoC]
  refine le_trans (b := K * (139 * (L_sec / w + 1)) + ((3 * sW + 6000) + 0)) ?_ (by omega)
  refine mlet_set _ _ ρ ((mapExpr sec).eval ρ) rfl hsecW <| mcaseOpt_le _ _ _ _ ?_
    (fun _ => mbind_le (w := w) (sW := sW) _ _ _ (dynX_samplePrim_le _ (cpaCanonQW B) .drKey96 _) fun _ _ => mret_zero _ _ rfl)
    (fun _ _ => mret_zero _ _ rfl)
  change 0 + loopX K _ _ ≤ _; rw [Nat.zero_add]
  exact loopX_le_mul K _ _ _ fun _ _ => exprWork_bytesBeq_zero_le 192 _ _ _ rfl rfl ((Nat.min_le_right _ _).trans hsecL)

@[expose] def stRoOf (st : (embedTy authStateTy).denote) : roListAtomicTy.denote :=
  st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

@[expose] def stRootOf (st : (embedTy authStateTy).denote) : roRootListAtomicTy.denote :=
  st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem hkdfRoC_gsupp {K : Nat} {Γ Δ : List (Ty pqSig)} {hst : Ext Γ Δ}
    {st : Var Γ authStateTy} {sec : Expr pqxdhOps Δ (LB 192)} {ρ : Env (embedCtx Δ)} {L_key L_sec : Nat}
    {out : (Bytes × Bytes × Bytes) × List (Bytes × (Bytes × Bytes × Bytes))}
    (hout : out ∈ gsupp pqAuthPrimIface (nativeAnsAG pqAuthPrimAnsBridge capG)
      (wireEval (mapComp tlAuthPrim (@_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.hkdfRoC K Γ Δ st hst sec)) ρ))
    (hsecL : ((mapExpr sec).eval ρ).length ≤ L_sec)
    (hRo : ∀ e ∈ (ρ.get (embedVar (hst.wk st))).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, e.1.length ≤ L_key ∧ DrKeyLe32 e.2) :
    DrKeyLe32 out.1 ∧ ∀ hd, out.2.head? = some hd → hd.1.length ≤ max L_key L_sec := by
  let roCache := (ρ.get (embedVar (hst.wk st))).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.hkdfRoC] at hout
  refine mgsupp_let_set _ _ ρ ((mapExpr sec).eval ρ) rfl hout fun hout => ?_
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseOptV, mapComp, wireEval] at hout
  rcases hfind : ((mapExpr (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eFind K
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asRoCache (.var (hst.wk st).succ))
      fun e => _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesBeq 192 (.fst (.var e)) (.var (.succ .zero)))).eval
      (econs ((mapExpr sec).eval ρ) ρ)) with _ | hit
  · erw [hfind] at hout; obtain ⟨_, hdk, hp⟩ := mem_gsupp_bind hout; obtain rfl := mem_gsupp_pure hp
    exact ⟨(gsupp_mapSamp_drKey96_prim _ _ hdk).toLe32, fun _ hhd => by cases hhd; exact hsecL.trans (Nat.le_max_right _ _)⟩
  · erw [hfind] at hout; obtain rfl := mem_gsupp_pure hout
    exact ⟨(hRo hit (eFind_mem_of_some K roCache _ hfind)).2, fun hd hhd => (hRo hd (List.mem_of_head? hhd)).1.trans (Nat.le_max_left _ _)⟩

theorem rootRoC_dynX_le (K : Nat) {Γ Δ : List (Ty pqSig)} {hst : Ext Γ Δ}
    (st : Var Γ authStateTy) (rk dh : Expr pqxdhOps Δ (LB 32)) (ρ : Env (embedCtx Δ)) {L_rk L_dh : Nat}
    (hrkW : exprWork (pqAuthEMF w).opX (mapExpr rk) ρ = 0) (hdhW : exprWork (pqAuthEMF w).opX (mapExpr dh) ρ = 0)
    (hrkL : ((mapExpr rk).eval ρ).length ≤ L_rk) (hdhL : ((mapExpr dh).eval ρ).length ≤ L_dh) :
    dynX (I := pqAuthPrimIface) (nativeAnsAG pqAuthPrimAnsBridge capG) (pqAuthSiteD w sW (cpaCanonQW B))
      (mapComp tlAuthPrim (@_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.rootRoC K Γ Δ st hst rk dh)) ρ ≤
      K * (139 * (L_rk / w + 1) + 139 * (L_dh / w + 1)) + 6 * sW + 12000 := by
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.rootRoC]
  refine le_trans (b := K * (139 * (L_rk / w + 1) + 139 * (L_dh / w + 1)) + ((3 * sW + 6000) + ((3 * sW + 6000) + 0))) ?_ (by omega)
  refine mlet_set _ _ ρ ((mapExpr rk).eval ρ, (mapExpr dh).eval ρ) rfl
    (by change exprWork (pqAuthEMF w).opX (mapExpr rk) ρ + exprWork (pqAuthEMF w).opX (mapExpr dh) ρ = 0; rw [hrkW, hdhW]) <|
    mcaseOpt_le _ _ _ _ ?_
      (fun _ => mbind_le (w := w) (sW := sW) _ _ _ (dynX_samplePrim_le _ (cpaCanonQW B) .bytes32 _) fun _ _ =>
        mbind_le (w := w) (sW := sW) _ _ _ (dynX_samplePrim_le _ (cpaCanonQW B) .bytes32 _) fun _ _ => mret_zero _ _ rfl)
      (fun _ _ => mret_zero _ _ rfl)
  change 0 + loopX K _ _ ≤ _; rw [Nat.zero_add]
  exact loopX_le_mul K _ _ _ fun _ _ => exprWork_and_le _ _ _
    (exprWork_bytesBeq_zero_le 32 _ _ _ rfl rfl ((Nat.min_le_right _ _).trans hrkL))
    (exprWork_bytesBeq_zero_le 32 _ _ _ rfl rfl ((Nat.min_le_right _ _).trans hdhL))

theorem rootRoC_gsupp {K : Nat} {Γ Δ : List (Ty pqSig)} {hst : Ext Γ Δ}
    {st : Var Γ authStateTy} {rk dh : Expr pqxdhOps Δ (LB 32)} {ρ : Env (embedCtx Δ)} {L_rkey L_rk L_dh : Nat}
    {out : (Bytes × Bytes) × List ((Bytes × Bytes) × (Bytes × Bytes))}
    (hout : out ∈ gsupp pqAuthPrimIface (nativeAnsAG pqAuthPrimAnsBridge capG)
      (wireEval (mapComp tlAuthPrim (@_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.rootRoC K Γ Δ st hst rk dh)) ρ))
    (hrkL : ((mapExpr rk).eval ρ).length ≤ L_rk) (hdhL : ((mapExpr dh).eval ρ).length ≤ L_dh)
    (hRoot : ∀ e ∈ (ρ.get (embedVar (hst.wk st))).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      e.1.1.length ≤ L_rkey ∧ e.1.2.length ≤ L_rkey ∧ e.2.1.length ≤ L_rkey ∧ e.2.2.length ≤ L_rkey) :
    out.1.1.length ≤ max 32 L_rkey ∧ out.1.2.length ≤ max 32 L_rkey ∧
      ∀ hd, out.2.head? = some hd → hd.1.1.length ≤ max L_rkey L_rk ∧ hd.1.2.length ≤ max L_rkey L_dh := by
  let rootCache := (ρ.get (embedVar (hst.wk st))).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let inp : (embedTy (.prod (LB 32) (LB 32))).denote := ((mapExpr rk).eval ρ, (mapExpr dh).eval ρ)
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.rootRoC] at hout
  refine mgsupp_let_set _ _ ρ inp rfl hout fun hout => ?_
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseOptV, mapComp, wireEval] at hout
  rcases hfind : ((mapExpr (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eFind K
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asRootRoCache (.var (hst.wk st).succ))
      fun e => _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytes2Eq (.fst (.var e)) (.var (.succ .zero)))).eval
      (econs inp ρ)) with _ | hit
  · erw [hfind] at hout
    obtain ⟨rk1, hrk1, h1⟩ := mem_gsupp_bind hout; obtain ⟨ck1, hck1, hp⟩ := mem_gsupp_bind h1
    have hp_eq := mem_gsupp_pure hp
    have ho11 : out.1.1 = rk1 := by rw [hp_eq]; rfl
    have ho12 : out.1.2 = ck1 := by rw [hp_eq]; rfl
    have ho2 : out.2 = (inp, (rk1, ck1)) :: rootCache := by rw [hp_eq]; rfl
    have hl1 := gsupp_mapSamp_bytes32_prim _ _ hrk1; have hl2 := gsupp_mapSamp_bytes32_prim _ _ hck1
    refine ⟨by rw [ho11]; omega, by rw [ho12]; omega, fun hd hhd => ?_⟩
    rw [ho2] at hhd; cases hhd
    exact ⟨hrkL.trans (Nat.le_max_right _ _), hdhL.trans (Nat.le_max_right _ _)⟩
  · erw [hfind] at hout; obtain rfl := mem_gsupp_pure hout
    obtain ⟨_, _, hv1, hv2⟩ := hRoot hit (eFind_mem_of_some K rootCache _ hfind)
    exact ⟨hv1.trans (Nat.le_max_right _ _), hv2.trans (Nat.le_max_right _ _), fun hd hhd =>
      ⟨(hRoot hd (List.mem_of_head? hhd)).1.trans (Nat.le_max_left _ _),
       (hRoot hd (List.mem_of_head? hhd)).2.1.trans (Nat.le_max_left _ _)⟩⟩

/-! ### Additional first-order `gsupp` & `iasMk` / `stUpd` helpers (O(1) elaboration) -/

theorem mgsupp_ite {A : AnsPred pqAuthPrimIface} {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (b : Expr pqxdhOps Γ .bool) (c d : Comp pqxdhOps pqPrimIface Γ t)
    {ρ : Env (embedCtx Γ)} {r : (embedTy t).denote} {P : Prop}
    (hr : r ∈ gsupp pqAuthPrimIface A (wireEval (mapComp tlAuthPrim (.ite b c d)) ρ))
    (hc : (mapExpr b).eval ρ = true → r ∈ gsupp pqAuthPrimIface A (wireEval (mapComp tlAuthPrim c) ρ) → P)
    (hd : (mapExpr b).eval ρ = false → r ∈ gsupp pqAuthPrimIface A (wireEval (mapComp tlAuthPrim d) ρ) → P) : P := by
  dsimp only [mapComp, wireEval] at hr; rcases hb : (mapExpr b).eval ρ with _ | _ <;> (rw [hb] at hr; first | exact hd hb hr | exact hc hb hr)

theorem mgsupp_caseOpt {A : AnsPred pqAuthPrimIface} {Γ : List (Ty pqSig)} {a t : Ty pqSig}
    (o : Expr pqxdhOps Γ (.opt a)) (kn : Comp pqxdhOps pqPrimIface Γ t) (ks : Comp pqxdhOps pqPrimIface (a :: Γ) t)
    {ρ : Env (embedCtx Γ)} {r : (embedTy t).denote} {P : Prop}
    (hr : r ∈ gsupp pqAuthPrimIface A (wireEval (mapComp tlAuthPrim (.caseOpt o kn ks)) ρ))
    (hn : (mapExpr o).eval ρ = none → r ∈ gsupp pqAuthPrimIface A (wireEval (mapComp tlAuthPrim kn) ρ) → P)
    (hs : ∀ v, (mapExpr o).eval ρ = some v → r ∈ gsupp pqAuthPrimIface A (wireEval (mapComp tlAuthPrim ks) (econs v ρ)) → P) : P := by
  dsimp only [mapComp, wireEval] at hr; rcases ho : (mapExpr o).eval ρ with _ | v <;> (rw [ho] at hr; first | exact hn ho hr | exact hs v ho hr)

theorem mgsupp_caseSum {A : AnsPred pqAuthPrimIface} {Γ : List (Ty pqSig)} {a b t : Ty pqSig}
    (s : Expr pqxdhOps Γ (.sum a b)) (kl : Comp pqxdhOps pqPrimIface (a :: Γ) t) (kr : Comp pqxdhOps pqPrimIface (b :: Γ) t)
    {ρ : Env (embedCtx Γ)} {r : (embedTy t).denote} {P : Prop}
    (hr : r ∈ gsupp pqAuthPrimIface A (wireEval (mapComp tlAuthPrim (.caseSum s kl kr)) ρ))
    (hl : ∀ v, (mapExpr s).eval ρ = .inl v → r ∈ gsupp pqAuthPrimIface A (wireEval (mapComp tlAuthPrim kl) (econs v ρ)) → P)
    (hr' : ∀ v, (mapExpr s).eval ρ = .inr v → r ∈ gsupp pqAuthPrimIface A (wireEval (mapComp tlAuthPrim kr) (econs v ρ)) → P) : P := by
  dsimp only [mapComp, wireEval] at hr; rcases hs : (mapExpr s).eval ρ with v | v <;> (rw [hs] at hr; first | exact hl v hs hr | exact hr' v hs hr)

private theorem exprWork_defaultMsgKeysE_le (hw : 64 ≤ w) {Γ : List (Ty pqSig)} (ρ : Env (embedCtx Γ)) :
    exprWork (pqAuthEMF w).opX (mapExpr (_root_.SignalPqxdh.Security.ReductionDsl.AuthAead.defaultMsgKeysE (Γ := Γ))) ρ ≤ 42 := by
  have hlen : (default : SignalPqxdh.MessageKeys).cipherKey.length ≤ 7 ∧
      (default : SignalPqxdh.MessageKeys).macKey.length ≤ 7 ∧ (default : SignalPqxdh.MessageKeys).iv.length ≤ 7 := by decide
  have h1 := opX_pbytesLit_short_le hw 32 _ hlen.1
  have h2 := opX_pbytesLit_short_le hw 32 _ hlen.2.1
  have h3 := opX_pbytesLit_short_le hw 16 _ hlen.2.2
  change (0 + (pqAuthEMF w).opX (.pbytesLit 32 _) ()) +
    ((0 + (pqAuthEMF w).opX (.pbytesLit 32 _) ()) + (0 + (pqAuthEMF w).opX (.pbytesLit 16 _) ())) ≤ 42
  omega

private theorem exprWork_litEmptyMsg_le (hw : 64 ≤ w) {Γ : List (Ty pqSig)} (ρ : Env (embedCtx Γ)) :
    exprWork (pqAuthEMF w).opX (mapExpr (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.litB (Γ := Γ) authMaxMsgLen [])) ρ ≤ 14 := by
  have h := opX_pbytesLit_short_le hw authMaxMsgLen [] (by decide)
  change 0 + (pqAuthEMF w).opX (.pbytesLit authMaxMsgLen []) () ≤ 14; omega

private theorem exprWork_ite_zero_le {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Expr pqxdhOps Γ .bool) (a b : Expr pqxdhOps Γ t) (ρ : Env (embedCtx Γ)) {M : Nat}
    (hc : ZeroWorkB (mapExpr c) = true) (ha : exprWork (pqAuthEMF w).opX (mapExpr a) ρ ≤ M)
    (hb : ZeroWorkB (mapExpr b) = true) : exprWork (pqAuthEMF w).opX (mapExpr (.ite c a b)) ρ ≤ M := by
  change exprWork (pqAuthEMF w).opX (mapExpr c) ρ + max (exprWork (pqAuthEMF w).opX (mapExpr a) ρ) (exprWork (pqAuthEMF w).opX (mapExpr b) ρ) ≤ M
  rw [exprWork_of_zeroWorkB _ hc ρ, exprWork_of_zeroWorkB _ hb ρ]; omega

private theorem exprWork_cons_zero_right {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (x : Expr pqxdhOps Γ t) (xs : Expr pqxdhOps Γ (.list t)) (ρ : Env (embedCtx Γ)) {M : Nat}
    (hx : exprWork (pqAuthEMF w).opX (mapExpr x) ρ ≤ M) (hxs : ZeroWorkB (mapExpr xs) = true) :
    exprWork (pqAuthEMF w).opX (mapExpr (.cons x xs)) ρ ≤ M := by
  change exprWork (pqAuthEMF w).opX (mapExpr x) ρ + exprWork (pqAuthEMF w).opX (mapExpr xs) ρ ≤ M
  rw [exprWork_of_zeroWorkB _ hxs ρ]; omega

private theorem exprWork_pair_zero_right {Γ : List (Ty pqSig)} {a b : Ty pqSig}
    (x : Expr pqxdhOps Γ a) (y : Expr pqxdhOps Γ b) (ρ : Env (embedCtx Γ)) {M : Nat}
    (hx : exprWork (pqAuthEMF w).opX (mapExpr x) ρ ≤ M) (hy : ZeroWorkB (mapExpr y) = true) :
    exprWork (pqAuthEMF w).opX (mapExpr (.pair x y)) ρ ≤ M := by
  change exprWork (pqAuthEMF w).opX (mapExpr x) ρ + exprWork (pqAuthEMF w).opX (mapExpr y) ρ ≤ M
  rw [exprWork_of_zeroWorkB _ hy ρ]; omega

private theorem exprWork_iasMk_cpa_le (hw : 64 ≤ w) {Γ : List (Ty pqSig)}
    (sid : Expr pqxdhOps Γ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sessionIdTy)
    (ikA peerIk peerSpk : Expr pqxdhOps Γ (LB 32)) (peerOpk? : Expr pqxdhOps Γ (.opt (LB 32)))
    (ekA : Expr pqxdhOps Γ (LB 32)) (peerPq kemCt : Expr pqxdhOps Γ (LB 1568))
    (ephA : Expr pqxdhOps Γ (LB 32)) (salt? : Expr pqxdhOps Γ (.opt (LB 32)))
    (pqMsg : Expr pqxdhOps Γ (LB authMaxWireLen)) (ad : Expr pqxdhOps Γ (LB 8318))
    (aeadCt : Expr pqxdhOps Γ (LB authMaxWireLen))
    (drKey : Expr pqxdhOps Γ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.drKeyTy)
    (rk1 ck1_0 mkSeed ck1_1 : Expr pqxdhOps Γ (LB 32)) (ρ : Env (embedCtx Γ))
    (z1 : ZeroWorkB (mapExpr sid) = true) (z2 : ZeroWorkB (mapExpr ikA) = true)
    (z3 : ZeroWorkB (mapExpr peerIk) = true) (z4 : ZeroWorkB (mapExpr peerSpk) = true)
    (z5 : ZeroWorkB (mapExpr peerOpk?) = true) (z6 : ZeroWorkB (mapExpr ekA) = true)
    (z7 : ZeroWorkB (mapExpr peerPq) = true) (z8 : ZeroWorkB (mapExpr kemCt) = true)
    (z9 : ZeroWorkB (mapExpr ephA) = true) (z10 : ZeroWorkB (mapExpr salt?) = true)
    (z11 : ZeroWorkB (mapExpr pqMsg) = true) (z12 : ZeroWorkB (mapExpr ad) = true)
    (z13 : ZeroWorkB (mapExpr aeadCt) = true) (z14 : ZeroWorkB (mapExpr drKey) = true)
    (z15 : ZeroWorkB (mapExpr rk1) = true) (z16 : ZeroWorkB (mapExpr ck1_0) = true)
    (z17 : ZeroWorkB (mapExpr mkSeed) = true) (z18 : ZeroWorkB (mapExpr ck1_1) = true) :
    exprWork (pqAuthEMF w).opX (mapExpr (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasMk sid ikA peerIk peerSpk
        peerOpk? ekA peerPq kemCt ephA salt? pqMsg ad aeadCt
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.litB authMaxMsgLen [])
        drKey rk1 ck1_0 mkSeed ck1_1 _root_.SignalPqxdh.Security.ReductionDsl.AuthAead.defaultMsgKeysE)) ρ ≤ 56 := by
  refine exprWork_pair_zero_left _ _ _ z1 (by
    repeat refine exprWork_pair_zero_left _ _ _ (by assumption) ?_
    change exprWork (pqAuthEMF w).opX (mapExpr (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.litB authMaxMsgLen [])) ρ +
      exprWork (pqAuthEMF w).opX (mapExpr (.pair drKey (.pair rk1 (.pair ck1_0 (.pair mkSeed (.pair ck1_1
        _root_.SignalPqxdh.Security.ReductionDsl.AuthAead.defaultMsgKeysE)))))) ρ ≤ 56
    have hL := exprWork_litEmptyMsg_le hw ρ
    have hR : exprWork (pqAuthEMF w).opX (mapExpr (.pair drKey (.pair rk1 (.pair ck1_0 (.pair mkSeed (.pair ck1_1
        _root_.SignalPqxdh.Security.ReductionDsl.AuthAead.defaultMsgKeysE)))))) ρ ≤ 42 := by
      repeat refine exprWork_pair_zero_left _ _ _ (by assumption) ?_
      exact exprWork_defaultMsgKeysE_le hw ρ
    omega)

private theorem mgsupp_letV_set {A : AnsPred pqAuthPrimIface} {Γ : List (Ty pqSig)} {a b : Ty pqSig}
    {e : Expr pqxdhOps Γ a} {f : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) b}
    {ρ : Env (embedCtx Γ)} {r : (embedTy b).denote} {P : Prop}
    (hr : r ∈ gsupp pqAuthPrimIface A (wireEval (mapComp tlAuthPrim (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV e f)) ρ))
    (v : (embedTy a).denote) (hv : (mapExpr e).eval ρ = v)
    (hk : r ∈ gsupp pqAuthPrimIface A (wireEval (mapComp tlAuthPrim (f .zero)) (econs v ρ)) → P) : P :=
  mgsupp_let_set e (f .zero) ρ v hv hr hk

private theorem mgsupp_bindV {A : AnsPred pqAuthPrimIface} {Γ : List (Ty pqSig)} {a b : Ty pqSig}
    {c : Comp pqxdhOps pqPrimIface Γ a} {f : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) b}
    {ρ : Env (embedCtx Γ)} {r : (embedTy b).denote}
    (hr : r ∈ gsupp pqAuthPrimIface A (wireEval (mapComp tlAuthPrim (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV c f)) ρ)) :
    ∃ x ∈ gsupp pqAuthPrimIface A (wireEval (mapComp tlAuthPrim c) ρ),
      r ∈ gsupp pqAuthPrimIface A (wireEval (mapComp tlAuthPrim (f .zero)) (econs x ρ)) := mem_gsupp_bind hr

private theorem mgsupp_caseSumV {A : AnsPred pqAuthPrimIface} {Γ : List (Ty pqSig)} {a b t : Ty pqSig}
    {s : Expr pqxdhOps Γ (.sum a b)} {fl : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) t}
    {fr : Var (b :: Γ) b → Comp pqxdhOps pqPrimIface (b :: Γ) t}
    {ρ : Env (embedCtx Γ)} {r : (embedTy t).denote} {P : Prop}
    (hr : r ∈ gsupp pqAuthPrimIface A (wireEval (mapComp tlAuthPrim (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseSumV s fl fr)) ρ))
    (hl : ∀ v, (mapExpr s).eval ρ = .inl v → r ∈ gsupp pqAuthPrimIface A (wireEval (mapComp tlAuthPrim (fl .zero)) (econs v ρ)) → P)
    (hr' : ∀ v, (mapExpr s).eval ρ = .inr v → r ∈ gsupp pqAuthPrimIface A (wireEval (mapComp tlAuthPrim (fr .zero)) (econs v ρ)) → P) : P :=
  mgsupp_caseSum s (fl .zero) (fr .zero) hr hl hr'

private theorem eCaseOpt_const_some_ext_eval {Γ₁ Δ : List (Ty pqSig)} {τ₁ τ₂ : Ty pqSig} [hv : Ext Γ₁ Δ]
    (o : Expr pqxdhOps Δ (.opt τ₁)) (v : Var Γ₁ τ₂) (ρ : Env (embedCtx Δ)) :
    (mapExpr (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eCaseOpt o .none
      fun _ => .some (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v v))).eval ρ =
      Option.elim ((mapExpr o).eval ρ) none (fun _ => some (ρ.get (embedVar (hv.wk v)))) := by
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eCaseOpt, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v,
    Ext.wk, Ext.step, mapExpr, Expr.eval, embedVar, Env.get]
  rcases (mapExpr o).eval ρ <;> rfl

theorem finishCpaHC_dynX_le (hw : 64 ≤ w) {Γ₁ Γ₂ Δ : List (Ty pqSig)} [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ]
    (fhst : Var Γ₁ authHybridStateFixedTy) (sh : Var Γ₂ idealShadowTy)
    (fresh isIdeal : Expr pqxdhOps Δ .bool) (p : Expr pqxdhOps Δ cpaPayloadTy)
    (aeadCt : Expr pqxdhOps Δ (LB authMaxWireLen)) (ρ : Env (embedCtx Δ)) {L_bu L_msg : Nat}
    (hfW : exprWork (pqAuthEMF w).opX (mapExpr fresh) ρ = 0) (hiW : exprWork (pqAuthEMF w).opX (mapExpr isIdeal) ρ = 0)
    (hpW : exprWork (pqAuthEMF w).opX (mapExpr p) ρ = 0) (hctW : exprWork (pqAuthEMF w).opX (mapExpr aeadCt) ρ = 0)
    (hIk : ((mapExpr p).eval ρ).2.2.2.1.1.length ≤ L_bu) (hSpk : ((mapExpr p).eval ρ).2.2.2.1.2.2.1.length ≤ L_bu)
    (hOpk : ∀ o, ((mapExpr p).eval ρ).2.2.2.1.2.2.2.2.1 = some o → o.2.length ≤ L_bu)
    (hMsg : min ((mapExpr p).eval ρ).2.2.2.2.1.1.length ((mapExpr p).eval ρ).2.2.2.2.1.2.length ≤ L_msg) :
    dynX (I := pqAuthPrimIface) (nativeAnsAG pqAuthPrimAnsBridge capG) (pqAuthSiteD w sW (cpaCanonQW B))
      (mapComp tlAuthPrim (_root_.SignalPqxdh.Security.ReductionDsl.AuthAead.finishCpaHC fhst sh fresh isIdeal p aeadCt)) ρ ≤
      3 * (B.κq * (9 * L_bu + 11) + B.capQ (.inl .pow8) + (B.cQ + 24)) + 139 * (L_msg / w + 1) + 40000 := by
  let Q_bu := B.κq * (9 * L_bu + 11) + B.capQ (.inl .pow8) + (B.cQ + 24); let E_m := 139 * (L_msg / w + 1)
  set pv : (embedTy cpaPayloadTy).denote := (mapExpr p).eval ρ
  set aVal : (embedTy (.prod .bool (.prod .bool (.prod cpaPayloadTy (LB authMaxWireLen))))).denote :=
    ((mapExpr fresh).eval ρ, ((mapExpr isIdeal).eval ρ, (pv, (mapExpr aeadCt).eval ρ)))
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthAead.finishCpaHC]
  refine le_trans (b := E_m + (Q_bu + (Q_bu + ((Q_bu + 0) + (56 + (56 + 0)))))) ?_ (by dsimp only [Q_bu, E_m]; omega)
  refine mlet_set _ _ ρ aVal (by rfl)
    (by change exprWork (pqAuthEMF w).opX (mapExpr fresh) ρ + (exprWork (pqAuthEMF w).opX (mapExpr isIdeal) ρ +
          (exprWork (pqAuthEMF w).opX (mapExpr p) ρ + exprWork (pqAuthEMF w).opX (mapExpr aeadCt) ρ)) = 0
        rw [hfW, hiW, hpW, hctW]) ?_
  iterate 2 (refine mlet_free _ _ _ rfl fun _ => ?_)
  refine mlet_set _ _ _ pv (by rfl) rfl ?_
  iterate 6 (refine mlet_free _ _ _ rfl fun _ => ?_)
  refine mlet_set _ _ _ pv.2.2.2.1 (by rfl) rfl <| mlet_set _ _ _ pv.2.2.2.2.1 (by rfl) rfl ?_
  iterate 19 (refine mlet_free _ _ _ rfl fun _ => ?_)
  refine mlet_free _ _ _ (exprWork_of_zeroWorkB _ rfl _) fun _ => mlet_free _ _ _ rfl fun _ =>
    mlet_le_free (w := w) (sW := sW) _ _ _ (M₀ := E_m) ?_ fun _ => mlet_free _ _ _ rfl fun _ =>
    mbind_le (w := w) (sW := sW) _ _ _ (mquery_pow8_zero B _ _ rfl hIk) fun _ _ =>
    mbind_le (w := w) (sW := sW) _ _ _ (mquery_pow8_zero B _ _ rfl hSpk) fun _ _ =>
    mbind_le (w := w) (sW := sW) _ _ _ (M₁ := Q_bu + 0)
      (mcaseOpt_zero _ _ _ _ rfl (fun _ => mret_zero _ _ rfl) fun o ho =>
        mbind_le (w := w) (sW := sW) _ _ _ (mquery_pow8_zero B _ _ rfl (hOpk o ho)) fun _ _ => mret_zero _ _ rfl) fun _ _ =>
    mlet_le_free (w := w) (sW := sW) _ _ _ (M₀ := 56)
      (exprWork_ite_zero_le _ _ _ _ rfl (exprWork_cons_zero_right _ _ _
        (exprWork_iasMk_cpa_le hw _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl) rfl) fun _ =>
    mlet_le_free (w := w) (sW := sW) _ _ _ (M₀ := 56)
      (exprWork_ite_zero_le _ _ _ _ rfl (exprWork_cons_zero_right _ _ _ (exprWork_pair_zero_right _ _ _
        (exprWork_iasMk_cpa_le hw _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl) rfl) rfl) fun _ =>
    mlet_free _ _ _ (exprWork_of_zeroWorkB _ rfl _) fun _ =>
    mlet_free _ _ _ (exprWork_of_zeroWorkB _ rfl _) fun _ => mret_zero _ _ rfl
  iterate 11 (refine exprWork_pair_zero_left _ _ _ rfl ?_)
  exact exprWork_and_zero_left _ _ _ rfl (exprWork_not_le _ _ (exprWork_bytesBeq_zero_le authMaxMsgLen _ _ _ rfl rfl hMsg))

private def projEnv : {Γ : List (Ty pqSig)} → Env (embedCtx Γ) → Env Γ
  | [], .nil => .nil
  | a :: _, .cons x ρ => .cons (projVal a x) (projEnv ρ)

private theorem embedEnv_projEnv : ∀ {Γ : List (Ty pqSig)} (ρ : Env (embedCtx Γ)), embedEnv (projEnv ρ) = ρ
  | [], .nil => rfl
  | a :: _, .cons x ρ => congrArg₂ Env.cons (embedVal_projVal a x) (embedEnv_projEnv ρ)

private theorem allPaths_letV_set {Γ : List (Ty pqSig)} {a b : Ty pqSig}
    {e : Expr pqxdhOps Γ a} {k : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) b}
    {ρ : Env Γ} {P : b.denote → Prop} (v : a.denote) (hv : e.eval ρ = v) (h : AllPaths (k .zero) (.cons v ρ) P) :
    AllPaths (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV e k) ρ P := by
  change AllPaths (k .zero) (.cons (e.eval ρ) ρ) P; rwa [hv]

private theorem allPaths_letV_eq {Γ : List (Ty pqSig)} {a b : Ty pqSig}
    {e : Expr pqxdhOps Γ a} {k : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) b}
    {ρ : Env Γ} {P : b.denote → Prop} (h : ∀ v : a.denote, v = e.eval ρ → AllPaths (k .zero) (.cons v ρ) P) :
    AllPaths (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV e k) ρ P := h (e.eval ρ) rfl

private theorem allPaths_letV_any {Γ : List (Ty pqSig)} {a b : Ty pqSig}
    {e : Expr pqxdhOps Γ a} {k : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) b}
    {ρ : Env Γ} {P : b.denote → Prop} (h : ∀ x : a.denote, AllPaths (k .zero) (.cons x ρ) P) :
    AllPaths (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV e k) ρ P := h (e.eval ρ)

private theorem allPaths_bindV_any' {Γ : List (Ty pqSig)} {a b : Ty pqSig}
    {c : Comp pqxdhOps pqPrimIface Γ a} {k : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) b}
    {ρ : Env Γ} {P : b.denote → Prop} (h : ∀ x : a.denote, AllPaths (k .zero) (.cons x ρ) P) :
    AllPaths (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV c k) ρ P := allPaths_bind_any h

private theorem ahsUpd_stUpd_legacy_ro {Γ : List (Ty pqSig)}
    {hstE : Expr pqxdhOps Γ authHybridStateTy} {stE : Expr pqxdhOps Γ authStateTy}
    {sessE : Expr pqxdhOps Γ (.list _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authSessionEntryTy)}
    {usedSE : Expr pqxdhOps Γ (.list _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sessionIdTy)}
    {roCE : Expr pqxdhOps Γ (.list (.prod (LB 192) _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.drKeyTy))}
    {rootCE : Expr pqxdhOps Γ (.list (.prod (.prod (LB 32) (LB 32)) (.prod (LB 32) (LB 32))))}
    {initRE : Expr pqxdhOps Γ (.list _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.initKemRecordTy)}
    {idealSE : Expr pqxdhOps Γ (.list idealAuthSessionTy)} {ρ : Env Γ} {hst' : authHybridStateTy.denote}
    (h : hst' = (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsUpd hstE
        (base := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.stUpd stE
          (sess := sessE) (usedS := usedSE) (ro := roCE) (root := rootCE))
        (initR := initRE) (idealS := idealSE)).eval ρ) :
    hst'.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = roCE.eval ρ ∧ hst'.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = rootCE.eval ρ := by
  subst h; exact ⟨rfl, rfl⟩

private theorem finishCpaHC_allPaths_ro {Γ₁ Γ₂ Δ : List (Ty pqSig)} {h₁ : Ext Γ₁ Δ} {h₂ : Ext Γ₂ Δ}
    (fhst : Var Γ₁ authHybridStateFixedTy) (sh : Var Γ₂ idealShadowTy)
    (fresh isIdeal : Expr pqxdhOps Δ .bool) (p : Expr pqxdhOps Δ cpaPayloadTy)
    (aeadCt : Expr pqxdhOps Δ (LB authMaxWireLen)) (ρ : Env Δ) :
    let pv := p.eval ρ
    AllPaths (@_root_.SignalPqxdh.Security.ReductionDsl.AuthAead.finishCpaHC Γ₁ Γ₂ Δ fhst sh fresh isIdeal p aeadCt h₁ h₂) ρ
      (fun res => res.1.2.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = pv.2.2.2.2.2.2.2.2.2.2.2.2.1 ∧
        res.1.2.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = pv.2.2.2.2.2.2.2.2.2.2.2.2.2) := by
  intro pv
  unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthAead.finishCpaHC
  refine allPaths_letV_set (fresh.eval ρ, (isIdeal.eval ρ, (pv, aeadCt.eval ρ))) rfl ?_
  iterate 2 (refine allPaths_letV_any fun _ => ?_)
  refine allPaths_letV_set pv rfl ?_
  iterate 15 (refine allPaths_letV_any fun _ => ?_)
  refine allPaths_letV_set pv.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl <| allPaths_letV_set pv.2.2.2.2.2.2.2.2.2.2.2.2.2 rfl ?_
  iterate 14 (refine allPaths_letV_any fun _ => ?_)
  iterate 3 (refine allPaths_bindV_any' fun _ => ?_)
  iterate 2 (refine allPaths_letV_any fun _ => ?_)
  exact allPaths_letV_eq fun _ hhst' => allPaths_letV_any fun _ => allPaths_ret (ahsUpd_stUpd_legacy_ro hhst')

theorem finishCpaHC_gsupp_ro {Γ₁ Γ₂ Δ : List (Ty pqSig)} {h₁ : Ext Γ₁ Δ} {h₂ : Ext Γ₂ Δ}
    (fhst : Var Γ₁ authHybridStateFixedTy) (sh : Var Γ₂ idealShadowTy)
    (fresh isIdeal : Expr pqxdhOps Δ .bool) (p : Expr pqxdhOps Δ cpaPayloadTy)
    (aeadCt : Expr pqxdhOps Δ (LB authMaxWireLen)) (ρ : Env (embedCtx Δ))
    {res : (embedTy (.prod RSF idealShadowTy)).denote}
    (hres : res ∈ gsupp pqAuthPrimIface (nativeAnsAG pqAuthPrimAnsBridge capG)
      (wireEval (mapComp tlAuthPrim
        (@_root_.SignalPqxdh.Security.ReductionDsl.AuthAead.finishCpaHC Γ₁ Γ₂ Δ fhst sh fresh isIdeal p aeadCt h₁ h₂)) ρ)) :
    stRoOf res.1.2.1.1 = ((mapExpr p).eval ρ).2.2.2.2.2.2.2.2.2.2.2.2.1 ∧
    stRootOf res.1.2.1.1 = ((mapExpr p).eval ρ).2.2.2.2.2.2.2.2.2.2.2.2.2 := by
  let ρ0 := projEnv ρ; have hρ : embedEnv ρ0 = ρ := embedEnv_projEnv ρ
  rw [← hρ] at hres ⊢; rw [mapExpr_eval p ρ0]
  let P : (embedTy (.prod RSF idealShadowTy)).denote → Prop := fun r =>
    stRoOf r.1.2.1.1 = (embedVal cpaPayloadTy (p.eval ρ0)).2.2.2.2.2.2.2.2.2.2.2.2.1 ∧
    stRootOf r.1.2.1.1 = (embedVal cpaPayloadTy (p.eval ρ0)).2.2.2.2.2.2.2.2.2.2.2.2.2
  have hap : AllPaths (mapComp tlAuthPrim
      (@_root_.SignalPqxdh.Security.ReductionDsl.AuthAead.finishCpaHC Γ₁ Γ₂ Δ fhst sh fresh isIdeal p aeadCt h₁ h₂))
      (embedEnv ρ0) P :=
    allPaths_mapComp tlAuthPrim _ ρ0 (allPaths_mono _ ρ0 (fun _ ⟨hr1, hr2⟩ =>
      ⟨congrArg (embedVal _) hr1, congrArg (embedVal _) hr2⟩)
      (@finishCpaHC_allPaths_ro Γ₁ Γ₂ Δ h₁ h₂ fhst sh fresh isIdeal p aeadCt ρ0))
  exact allPaths_sound (nativeAnsAG pqAuthPrimAnsBridge capG) _ (embedEnv ρ0) hap res hres

end BaseAndHoistHelpers

end AVLShadowAndSharedHelpers

/-! ## 4. Online Arms (`cpaSendSlotKB`, `cpaRecvKC`), Wire Extraction, & Closed `CompXB` Bounds -/

section OnlineArmsAndDispatches

open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_findML_mem)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCoreKReach (DrKeyLe32)

/-- AVL shadow sync cost formula for `syncRoBothC` and `syncFixedShadowRespC`. -/
@[expose] def cpaSyncX (w cap L_ro L₁ L₂ : Nat) : Nat :=
  avlHeightCap cap * (63 * L_ro + 202 * L₁ + 63 * L₂ + 397) +
    139 * (L_ro / w + 1) + 139 * (L₁ + L₂) + 296

/-- Closed-form `dynX` upper bound for `genSpkFixedKB`. -/
@[expose] def cpaGenSpkX (sW : Nat) (capG : AuthPTag → Nat)
    (κq : Nat) (capQ : AuthPTag → Nat) (cQ L_pk : Nat) : Nat :=
  let L_xb := capG (.inl .x25519Base) / 9
  let L_kg := capG (.inl .kemKeyGen) / 9
  12 * sW + 34208 + 38 * (L_xb + L_kg) +
    κq * (18 * L_pk + 9 * L_xb + 9 * L_kg + 2085) +
    capQ (.inl .x25519Base) + capQ (.inl (.sigSign 33)) +
    capQ (.inl .kemKeyGen) + capQ (.inl (.sigSign 1569)) +
    4 * (cQ + 24)

/-- Closed-form `dynX` upper bound for `registerFixedKB`. -/
@[expose] def cpaRegX (capG : AuthPTag → Nat)
    (κq : Nat) (capQ : AuthPTag → Nat) (cQ : Nat) : Nat :=
  let L_xb := capG (.inl .x25519Base) / 9
  5000 + κq * (9 * L_xb + 310) +
    capQ (.inl .x25519Base) + capQ (.inl .pow8) + 2 * (cQ + 24)

/-- Closed-form `dynX` upper bound for `roFixedShadowArmC`. -/
@[expose] def cpaRoArmX (w sW cap L_in : Nat) : Nat :=
  avlHeightCap cap * (63 * L_in + 86) + 139 * (L_in / w + 1) + 3 * sW + 6006

/-- Closed-form `dynX` upper bound for `roRootFixedShadowArmC` (`rk.length + dh.length ≤ L_in`). -/
@[expose] def cpaRoRootArmX (sW cap L_in : Nat) : Nat :=
  avlHeightCap cap * (202 * L_in + 311) + 139 * L_in + 6 * sW + 12290

private theorem cpaRoRootArmX_bound (sW cap : Nat) {a b L : Nat} (hab : a + b ≤ L) :
    avlHeightCap cap * (202 * a + 63 * b + 311) + 139 * (a + b) + 6 * sW + 12290 ≤
      cpaRoRootArmX sW cap L := by
  have hb : 63 * b ≤ 202 * b := Nat.mul_le_mul_right b (by decide)
  have hab202 : 202 * a + 63 * b ≤ 202 * L :=
    (Nat.add_le_add_left hb (202 * a)).trans
      (by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left 202 hab)
  exact Nat.add_le_add_right
    (Nat.add_le_add_right
      (Nat.add_le_add
        (Nat.mul_le_mul_left (avlHeightCap cap) (Nat.add_le_add_right hab202 311))
        (Nat.mul_le_mul_left 139 hab))
      (6 * sW))
    12290

/-- Closed-form offline (`kind ≠ 0`) `dynX` upper bound (`roQuery` / `roRootQuery`, zero `K_on`). -/
@[expose] def cpaKind1X (w sW cap L_in : Nat) : Nat :=
  max (cpaRoArmX w sW cap L_in) (cpaRoRootArmX sW cap L_in)

/-- Closed-form `dynX` upper bound for `cpaSendSlotKB` (uniform in `opk` and `allowPause`,
strictly `O(L_bu + L_msg) + O(K_on + K_ro)` with zero `K * L_in` cross-terms). -/
@[expose] def cpaSendSlotX (w sW : Nat) (capG : AuthPTag → Nat)
    (κq : Nat) (capQ : AuthPTag → Nat) (cQ K_on K_ro L_pk L_kem L_rkey L_bu L_msg : Nat) : Nat :=
  let cQ24 := cQ + 24
  let S3 := 3 * sW + 6000
  let L_p8 := capG (.inl .pow8) / 9
  let L_xb := capG (.inl .x25519Base) / 9
  let L_x := capG (.inl .x25519) / 9
  let L_ke := capG (.inl .kemEncaps) / 9
  let L_cs := capG (.inr .chainKdfSeed) / 9
  let L_spS := capG (.inr (.spqrInitSend 32 authMaxWireLen)) / 9
  let L_dmk := capG (.inr (.deriveMsgKeys 32)) / 9
  let Q_p8_bu := κq * (9 * L_bu + 11) + capQ (.inl .pow8) + cQ24
  let Q_p8_iter := κq * (9 * L_pk + 11) + capQ (.inl .pow8) + cQ24 + 139 * (L_p8 / w + 1)
  let M_findH := Q_p8_bu + K_on * Q_p8_iter
  let M_koskB := 6 * Q_p8_bu + 3 * (K_on * Q_p8_iter) + 3 * (K_on * (139 * (L_p8 / w + 1)))
  let L_sigPk := max L_pk L_bu
  let M_sv1 := 38 * L_bu + 104 +
    (κq * (9 * L_sigPk + 9 * (L_bu + 1) + 9 * L_bu + 13) + capQ (.inl (.sigVerify 33)) + cQ24)
  let M_sv2 := 38 * L_bu + 104 +
    (κq * (9 * L_sigPk + 9 * (L_bu + 1) + 9 * L_bu + 13) + capQ (.inl (.sigVerify 1569)) + cQ24)
  let M_kemE := κq * (9 * L_bu + 9 * 32 + 12) + capQ (.inl .kemEncaps) + cQ24
  let M_xb32 := κq * (9 * 32 + 11) + capQ (.inl .x25519Base) + cQ24
  let M_prov := 2 * Q_p8_bu + 2 * (K_on * Q_p8_iter) +
    K_on * (139 * (L_pk / w + 1) + 139 * (L_kem / w + 1))
  let M_spkH := Q_p8_bu + K_on * (Q_p8_iter + 139 * (L_pk / w + 1))
  let M_dh1 := κq * (9 * L_pk + 9 * L_bu + 12) + capQ (.inl .x25519) + cQ24
  let M_dh32 := κq * (9 * 32 + 9 * L_bu + 12) + capQ (.inl .x25519) + cQ24
  let L_sec_e := 32 + 4 * L_x + L_ke
  let M_sec_e := 190 * (4 * L_x + L_ke) + 20000
  let M_ro_e := K_ro * (139 * (L_sec_e / w + 1)) + S3
  let M_root_e := K_ro * (139 * (32 / w + 1) + 139 * (L_x / w + 1)) + 2 * S3
  let L_ck0_e := max 32 L_rkey
  let M_ckdf_e := 2 * S3 +
    (κq * (9 * L_ck0_e + 13) + capQ (.inr .chainKdfSeed) + cQ24) +
    (κq * (9 * L_ck0_e + 13) + capQ (.inr .chainKdfNext) + cQ24)
  let M_spqrS := κq * (9 * 32 + 9 * 32 + 14) + capQ (.inr (.spqrInitSend 32 authMaxWireLen)) + cQ24
  let M_ad_e := 500 * (L_pk + L_bu + L_xb + L_spS) + 50000
  let L_ad_e := L_pk + L_bu + 2 * L_xb + 2 * L_spS + 20
  let L_mk_e := max 32 L_dmk
  let M_dmk_e := S3 +
    (κq * (9 * max 32 L_cs + 9 * L_spS + 15) + capQ (.inr (.deriveMsgKeys 32)) + cQ24)
  let M_enc := κq * (9 * L_mk_e + 9 * L_mk_e + 9 * L_mk_e + 9 * L_ad_e + 9 * L_msg + 17) +
    capQ (.inr (.aeadEnc 8318 authMaxMsgLen authMaxWireLen)) + cQ24
  let M_fin := 3 * Q_p8_bu + 139 * (L_msg / w + 1) + 40000
  10000 + M_findH + 139 * (L_msg / w + 1) + M_koskB + 4 * S3 + M_sv1 + M_sv2 + M_kemE +
    2 * M_xb32 + M_prov + M_spkH + M_dh1 + 4 * M_dh32 + 5000 + M_sec_e + M_ro_e + M_root_e +
    M_ckdf_e + M_spqrS + M_ad_e + M_dmk_e + M_enc + M_fin

/-- Closed-form `dynX` upper bound for `cpaRecvKC` (uniform in `opk`, strictly `O(L_msg) +
O(K_on + K_ro)` with zero `K * L_msg` cross-terms). -/
@[expose] def cpaRecvX (w sW : Nat) (capG : AuthPTag → Nat)
    (κq : Nat) (capQ : AuthPTag → Nat) (cQ K_on K_ro L_pk L_kem L_rkey L_msg : Nat) : Nat :=
  let cQ24 := cQ + 24
  let S3 := 3 * sW + 6000
  let L_p8 := capG (.inl .pow8) / 9
  let L_x := capG (.inl .x25519) / 9
  let L_kd := capG (.inl .kemDecaps) / 9
  let L_cs := capG (.inr .chainKdfSeed) / 9
  let L_spR := capG (.inr (.spqrInitRecv 32 authMaxWireLen)) / 9
  let L_dmk := capG (.inr (.deriveMsgKeys 32)) / 9
  let Q_p8_32 := κq * (9 * 32 + 11) + capQ (.inl .pow8) + cQ24
  let Q_fhC_iter := κq * (9 * 32 + 9 * L_pk + 22) + 2 * capQ (.inl .pow8) + 2 * cQ24 +
    139 * (L_p8 / w + 1)
  let M_koskS := K_on * Q_fhC_iter + Q_p8_32 + K_on * (139 * (L_p8 / w + 1))
  let M_kyb := K_on * (139 * (32 / w + 1) + 10000)
  let M_can := κq * (9 * 32 + 11) + capQ (.inl .isCanonical) + cQ24
  let M_kemD := κq * (9 * L_kem + 9 * L_msg + 12) + capQ (.inl .kemDecaps) + cQ24
  let M_dh_pk32 := κq * (9 * L_pk + 9 * 32 + 12) + capQ (.inl .x25519) + cQ24
  let L_sec_d := 32 + 4 * L_x + L_kd
  let M_sec_d := 190 * (4 * L_x + L_kd) + 20000
  let M_fhC := K_on * Q_fhC_iter
  let M_match_iter := κq * (45 * L_pk + 653) + 7 * capQ (.inl .pow8) + 7 * cQ24 +
    5 * (139 * (L_p8 / w + 1)) + 2 * (139 * (L_kem / w + 1))
  let M_match := K_on * M_match_iter
  let M_ro_d := K_ro * (139 * (L_sec_d / w + 1)) + S3
  let M_sameEph := Q_p8_32 + (κq * (9 * L_pk + 11) + capQ (.inl .pow8) + cQ24) +
    139 * (L_p8 / w + 1)
  let M_root_d := K_ro * (139 * (32 / w + 1) + 139 * (L_x / w + 1)) + 2 * S3
  let L_ck0_d := max 32 (max L_pk L_rkey)
  let M_ckdf_d := 2 * S3 +
    (κq * (9 * L_ck0_d + 13) + capQ (.inr .chainKdfSeed) + cQ24) +
    (κq * (9 * L_ck0_d + 13) + capQ (.inr .chainKdfNext) + cQ24)
  let M_spqrR := κq * (9 * 32 + 9 * L_msg + 14) +
    capQ (.inr (.spqrInitRecv 32 authMaxWireLen)) + cQ24
  let M_sameMk := 76 * L_spR + 76 * max L_pk 932068 + 25000
  let L_ms_d := max 32 (max L_pk L_cs)
  let M_mkOut := S3 +
    (κq * (9 * L_ms_d + 9 * L_spR + 15) + capQ (.inr (.deriveMsgKeys 32)) + cQ24) +
    K_on * (76 * max L_pk 932068 + 76 * L_spR + 25000)
  let M_ad_d := 500 * (64 + L_pk + L_msg) + 50000
  let L_ad_d := L_pk + 2 * L_msg + 116
  let L_mk_d := max 32 (max L_pk L_dmk)
  let M_dec := 139 * (L_ad_d / w + 1) + 139 * (L_msg / w + 1) + 6 +
    (κq * (9 * L_mk_d + 9 * L_mk_d + 9 * L_mk_d + 9 * L_ad_d + 9 * L_msg + 17) +
      capQ (.inr (.aeadDec 8318 authMaxWireLen authMaxWireLen)) + cQ24)
  50000 + M_koskS + M_kyb + 2 * M_can + M_kemD + 5 * M_dh_pk32 + M_sec_d + 2 * M_fhC +
    M_match + M_ro_d + M_sameEph + M_root_d + M_ckdf_d + M_spqrR + M_sameMk + M_mkOut +
    M_ad_d + M_dec

/-- Unified per-step `CompXB` bound across all 12 `AuthQuery S` arms for both `handlePre` and
`handlePost`. -/
@[expose] def cpaStepX (w sW : Nat) (capG : AuthPTag → Nat)
    (κq : Nat) (capQ : AuthPTag → Nat) (cQ : Nat) (F : AuthKindFuels)
    (L_pk L_kem L_key L_rkey L_in : Nat) : Nat :=
  let L_x := capG (.inl .x25519) / 9
  let L_ke := capG (.inl .kemEncaps) / 9
  let L_kd := capG (.inl .kemDecaps) / 9
  let L_sec_e := 32 + 4 * L_x + L_ke
  let L_sec_d := 32 + 4 * L_x + L_kd
  let sendTot := cpaSendSlotX w sW capG κq capQ cQ F.K_on F.K_ro L_pk L_kem L_rkey L_in L_in +
    cpaSyncX w F.K_cap (max L_key L_sec_e) (max L_rkey 32) (max L_rkey L_x)
  let recvTot := cpaRecvX w sW capG κq capQ cQ F.K_on F.K_ro L_pk L_kem L_rkey L_in +
    cpaSyncX w F.K_cap (max L_key L_sec_d) (max L_rkey 32) (max L_rkey L_x)
  max (cpaGenSpkX sW capG κq capQ cQ L_pk)
    (max (cpaRegX capG κq capQ cQ)
      (max (cpaRoArmX w sW F.K_cap L_in)
        (max (cpaRoRootArmX sW F.K_cap L_in)
          (max sendTot recvTot))))

/-- Bit-linear `resume` cost formula (avoiding the `25872 * bits` factor). -/
@[expose] def cpaResBitsX (w κq : Nat) (capQ : AuthPTag → Nat) (cQ : Nat)
    (L_ik L_spk L_opk L_msg : Nat) : Nat :=
  let qP8 (L : Nat) := κq * (9 * L + 11) + capQ (.inl .pow8) + cQ
  qP8 L_ik + qP8 L_spk + qP8 L_opk + 139 * (L_msg / w + 1) + 126

/-- Bit-linear `finish` cost formula (avoiding the `25872 * bits` factor). -/
@[expose] def cpaFinBitsX (w sW : Nat) (capG : AuthPTag → Nat)
    (κq : Nat) (capQ : AuthPTag → Nat) (cQ K K_dh : Nat)
    (L_ik L_spk L_opk L_ekSk L_pqspk L_ss L_ct : Nat) : Nat :=
  let M := 4 * K_dh
  let L_xb_ans := capG (.inl .x25519Base) / 9
  let L_p8_ans := capG (.inl .pow8) / 9
  let qP8 (L : Nat) := κq * (9 * L + 11) + capQ (.inl .pow8) + cQ
  let qXb (L : Nat) := κq * (9 * L + 11) + capQ (.inl .x25519Base) + cQ
  K_dh * (qP8 L_ik + qP8 L_spk + qP8 L_opk + qXb L_ekSk + qP8 L_xb_ans) +
    M * (M * (139 * (L_p8_ans / w + 1))) +
    K * (K * (139 * (L_pqspk / w + 1))) +
    K * (K * (139 * (L_ss / w + 1) + 139 * (L_ct / w + 1) + 139 * (L_pqspk / w + 1))) +
    sW

section OnlineHelpers

open _root_.SignalPqxdh.Security.ReductionDsl (principalEntryTy preKeyBundleTy sessionIdTy)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (Ext authHybridStateFixedTy authHybridStateTy
  authStateTy authRespTy idealAuthSessionTy idealShadowTy sendQTy recvQTy preKeyMsgTy handshakeHdrTy
  RSF authMkSaltCacheTy)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthAead (cpaStTy cpaSlotSendResTy cpaSlotStTy cpaPayloadTy provTy)

variable {w sW : Nat} {capG : AuthPTag → Nat}
  {qW : (g : AuthPTag) → g.dom.denote → Nat} (B : CpaQueryBnd qW)

private theorem eFind_mem_of_some' {α : Type} (K : Nat) (xs : List α) (p : α → Bool) {v : α}
    (h : (xs.take K).find? p = some v) : v ∈ xs :=
  List.mem_of_mem_take (List.mem_of_find?_eq_some h)

private theorem mlet_zero {A : AnsPred pqAuthPrimIface} {qW : (g : AuthPTag) → g.dom.denote → Nat}
    {Γ : List (Ty pqSig)} {a b : Ty pqSig} (e : Expr pqxdhOps Γ a) (k : Comp pqxdhOps pqPrimIface (a :: Γ) b)
    (ρ : Env (embedCtx Γ)) {M : Nat} (hz : ZeroWorkB (mapExpr e) = true)
    (hk : ∀ x : (embedTy a).denote, dynX (I := pqAuthPrimIface) A (pqAuthSiteD w sW qW) (mapComp tlAuthPrim k) (econs x ρ) ≤ M) :
    dynX (I := pqAuthPrimIface) A (pqAuthSiteD w sW qW) (mapComp tlAuthPrim (.letC e k)) ρ ≤ M :=
  mlet_free e k ρ (exprWork_of_zeroWorkB (mapExpr e) hz ρ) hk

private theorem mlet_set_zero {A : AnsPred pqAuthPrimIface} {qW : (g : AuthPTag) → g.dom.denote → Nat}
    {Γ : List (Ty pqSig)} {a b : Ty pqSig} (e : Expr pqxdhOps Γ a) (k : Comp pqxdhOps pqPrimIface (a :: Γ) b)
    (ρ : Env (embedCtx Γ)) (v : (embedTy a).denote) (hv : (mapExpr e).eval ρ = v) {M : Nat}
    (hz : ZeroWorkB (mapExpr e) = true)
    (hk : dynX (I := pqAuthPrimIface) A (pqAuthSiteD w sW qW) (mapComp tlAuthPrim k) (econs v ρ) ≤ M) :
    dynX (I := pqAuthPrimIface) A (pqAuthSiteD w sW qW) (mapComp tlAuthPrim (.letC e k)) ρ ≤ M :=
  mlet_set e k ρ v hv (exprWork_of_zeroWorkB (mapExpr e) hz ρ) hk

private theorem mlet_eq_zero {A : AnsPred pqAuthPrimIface} {qW : (g : AuthPTag) → g.dom.denote → Nat}
    {Γ : List (Ty pqSig)} {a b : Ty pqSig} (e : Expr pqxdhOps Γ a) (k : Comp pqxdhOps pqPrimIface (a :: Γ) b)
    (ρ : Env (embedCtx Γ)) {M : Nat} (hz : ZeroWorkB (mapExpr e) = true)
    (hk : ∀ x : (embedTy a).denote, x = (mapExpr e).eval ρ →
      dynX (I := pqAuthPrimIface) A (pqAuthSiteD w sW qW) (mapComp tlAuthPrim k) (econs x ρ) ≤ M) :
    dynX (I := pqAuthPrimIface) A (pqAuthSiteD w sW qW) (mapComp tlAuthPrim (.letC e k)) ρ ≤ M :=
  mlet_set_zero e k ρ ((mapExpr e).eval ρ) rfl hz (hk _ rfl)

private theorem mlet_le_eq {A : AnsPred pqAuthPrimIface} {qW : (g : AuthPTag) → g.dom.denote → Nat}
    {Γ : List (Ty pqSig)} {a b : Ty pqSig} (e : Expr pqxdhOps Γ a) (k : Comp pqxdhOps pqPrimIface (a :: Γ) b)
    (ρ : Env (embedCtx Γ)) {M₀ M₁ : Nat} (he : exprWork (pqAuthEMF w).opX (mapExpr e) ρ ≤ M₀)
    (hk : ∀ x : (embedTy a).denote, x = (mapExpr e).eval ρ →
      dynX (I := pqAuthPrimIface) A (pqAuthSiteD w sW qW) (mapComp tlAuthPrim k) (econs x ρ) ≤ M₁) :
    dynX (I := pqAuthPrimIface) A (pqAuthSiteD w sW qW) (mapComp tlAuthPrim (.letC e k)) ρ ≤ M₀ + M₁ :=
  mlet_le_set e k ρ ((mapExpr e).eval ρ) rfl he (hk _ rfl)

private theorem msample_ret_le {A : AnsPred pqAuthPrimIface} {qW : (g : AuthPTag) → g.dom.denote → Nat}
    {Γ : List (Ty pqSig)} {t : Ty pqSig} (s : SignalPqxdh.LegacyCosted.PSamp)
    (e : Expr pqxdhOps (SignalPqxdh.LegacyCosted.pqSamplers.sTy s :: Γ) t)
    (ρ : Env (embedCtx Γ)) (hz : ZeroWorkB (mapExpr e) = true) :
    dynX (I := pqAuthPrimIface) A (pqAuthSiteD w sW qW)
      (mapComp tlAuthPrim (.bind (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.samplePrim s) (.ret e))) ρ ≤
      3 * sW + 6000 :=
  (mbind_le _ _ ρ (M₁ := 3 * sW + 6000) (M₂ := 0) (dynX_samplePrim_le A qW s ρ)
    fun _ _ => mret_zero _ _ hz).trans (Nat.le_of_eq (Nat.add_zero _))

private theorem msample2_b32_ret_le {A : AnsPred pqAuthPrimIface} {qW : (g : AuthPTag) → g.dom.denote → Nat}
    {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (e : Expr pqxdhOps (LB 32 :: LB 32 :: Γ) t) (ρ : Env (embedCtx Γ)) (hz : ZeroWorkB (mapExpr e) = true) :
    dynX (I := pqAuthPrimIface) A (pqAuthSiteD w sW qW)
      (mapComp tlAuthPrim (.bind (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.samplePrim .bytes32)
        (.bind (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.samplePrim .bytes32) (.ret e)))) ρ ≤
      2 * (3 * sW + 6000) :=
  (mbind_le _ _ ρ (M₁ := 3 * sW + 6000) (M₂ := 3 * sW + 6000) (dynX_samplePrim_le A qW .bytes32 ρ)
    fun _ _ => msample_ret_le .bytes32 e _ hz).trans (by omega)

private theorem mchainKdf_pair_le {Γ : List (Ty pqSig)} (ck : Expr pqxdhOps Γ (LB 32))
    (ck' : Expr pqxdhOps (LB 32 :: Γ) (LB 32)) (ρ : Env (embedCtx Γ)) {L : Nat}
    (hz1 : ZeroWorkB (mapExpr ck) = true) (hz2 : ZeroWorkB (mapExpr ck') = true)
    (h1 : ((mapExpr ck).eval ρ).length ≤ L) (h2 : ∀ x, ((mapExpr ck').eval (econs x ρ)).length ≤ L) :
    dynX (I := pqAuthPrimIface) (nativeAnsAG pqAuthPrimAnsBridge capG) (pqAuthSiteD w sW (cpaCanonQW B))
      (mapComp tlAuthPrim (.bind (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.queryPrim .chainKdfSeed ck)
        (.bind (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.queryPrim .chainKdfNext ck')
          (.ret (.pair (.var (.succ .zero)) (.var .zero)))))) ρ ≤
      (B.κq * (9 * L + 13) + B.capQ (.inr .chainKdfSeed) + (B.cQ + 24)) +
      (B.κq * (9 * L + 13) + B.capQ (.inr .chainKdfNext) + (B.cQ + 24)) :=
  (mbind_le (w := w) (sW := sW) _ _ ρ (mquery_chainKdfSeed_zero B ck ρ hz1 h1) fun x _ =>
    (mbind_le (w := w) (sW := sW) _ _ (econs x ρ) (mquery_chainKdfNext_zero B ck' _ hz2 (h2 x))
      fun _ _ => mret_zero _ _ rfl).trans (Nat.le_of_eq (Nat.add_zero _)))

private theorem msigVerify_cons_le {Γ : List (Ty pqSig)} (tag : UInt8) (n m : ℕ+)
    (pk : Expr pqxdhOps Γ (LB 32)) (body : Expr pqxdhOps Γ (LB n)) (sig : Expr pqxdhOps Γ (LB 64))
    (ρ : Env (embedCtx Γ)) {L₁ L₂ : Nat} (hpk : ZeroWorkB (mapExpr pk) = true)
    (hbody : ZeroWorkB (mapExpr body) = true) (hsig : ZeroWorkB (mapExpr sig) = true)
    (hL₁ : ((mapExpr pk).eval ρ).length ≤ L₁) (hLb : ((mapExpr body).eval ρ).length ≤ L₂)
    (hLs : ((mapExpr sig).eval ρ).length ≤ L₂) (hm : n + 1 = m) :
    dynX (I := pqAuthPrimIface) (nativeAnsAG pqAuthPrimAnsBridge capG) (pqAuthSiteD w sW (cpaCanonQW B))
      (mapComp tlAuthPrim (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.queryPrim (.sigVerify m)
        (.pair pk (.pair (hm ▸ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesCons tag n body) sig)))) ρ ≤
      38 * L₂ + 104 + (B.κq * (9 * L₁ + 9 * (L₂ + 1) + 9 * L₂ + 13) + B.capQ (.inl (.sigVerify m)) + (B.cQ + 24)) := by
  subst hm
  refine mquery_sigVerify_le B (n + 1) _ ρ (Me := 38 * L₂ + 104) (L₁ := L₁) (L₂ := L₂ + 1) (L₃ := L₂) ?_ hL₁ ?_ hLs
  · have hc := opX_pbytesCons_le w tag n ((mapExpr body).eval ρ)
    change exprWork _ (mapExpr pk) ρ + ((exprWork _ (mapExpr body) ρ +
      (pqAuthEMF w).opX (.pbytesCons tag n) ((mapExpr body).eval ρ)) + exprWork _ (mapExpr sig) ρ) ≤ _
    rw [exprWork_of_zeroWorkB _ hpk ρ, exprWork_of_zeroWorkB _ hbody ρ, exprWork_of_zeroWorkB _ hsig ρ]; omega
  · change (tag :: (mapExpr body).eval ρ).length ≤ L₂ + 1; rw [List.length_cons]; omega

private theorem zeroWorkB_sendGuardE (opk : Bool) {Γ : List (Ty pqSig)}
    (x : Expr pqxdhOps Γ sendQTy) (hx : ZeroWorkB (mapExpr x) = true) :
    ZeroWorkB (mapExpr (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sendGuardE opk x)) = true := by
  cases opk <;> simp [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sendGuardE,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.isSomeE,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbOpkB?, mapExpr, exprOpsB, hx]

private theorem zeroWorkB_sendSidE (opk : Bool) {Γ : List (Ty pqSig)}
    (x : Expr pqxdhOps Γ sendQTy) (hx : ZeroWorkB (mapExpr x) = true) :
    ZeroWorkB (mapExpr (if opk then (.inl (.pair (.fst x) (.fst (.snd x))) : Expr pqxdhOps Γ sessionIdTy)
      else .inr (.inl (.pair (.fst x) (.fst (.snd x)))))) = true := by
  cases opk <;> simp [mapExpr, exprOpsB, hx]

private theorem exprWork_getDBytes32_zero_le (hw : 64 ≤ w) {Γ : List (Ty pqSig)}
    (o : Expr pqxdhOps Γ (.opt (LB 32))) (ρ : Env (embedCtx Γ)) (ho : ZeroWorkB (mapExpr o) = true) :
    exprWork (pqAuthEMF w).opX (mapExpr (_root_.SignalPqxdh.Security.ReductionDsl.AuthAead.getDBytes o)) ρ ≤ 5000 := by
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthAead.getDBytes,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eCaseOpt,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.litB, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v,
    mapExpr, exprWork]
  rw [exprWork_of_zeroWorkB _ ho ρ, Nat.zero_add]
  rcases (mapExpr o).eval ρ with _ | _
  · dsimp only [Option.elim]; have := opX_pbytesLit_short_le hw 32 [] (by decide)
    change 0 + (pqAuthEMF w).opX (.pbytesLit 32 []) () ≤ 5000; omega
  · exact Nat.zero_le 5000

private theorem getDBytes32_len_le {Γ : List (Ty pqSig)}
    (o : Expr pqxdhOps Γ (.opt (.prod SignalPqxdh.LegacyCosted.U32 (LB 32))))
    (ρ : Env (embedCtx Γ)) {L : Nat} (hL : ∀ p, (mapExpr o).eval ρ = some p → p.2.length ≤ L) :
    ((mapExpr (_root_.SignalPqxdh.Security.ReductionDsl.AuthAead.getDBytes
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.optSnd o))).eval ρ).length ≤ L := by
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthAead.getDBytes,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.optSnd, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eCaseOpt,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.litB, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v,
    Ext.wk, Ext.refl, pqxdhOps, _root_.ReductionDsl.Ops.sum, Sum.elim, SignalPqxdh.LegacyCosted.pqBytesOps,
    mapExpr, mapOpExpr, embedVar, aop, Expr.eval, pqAtomicOps, _root_.ReductionDsl.atomicPureOps,
    AtomicPureOp.eval, Env.get]
  rcases ho : (mapExpr o).eval ρ with _ | p
  · exact Nat.zero_le L
  · exact hL p ho

private theorem exprWork_recvGuard_le (hw : 64 ≤ w) (opk : Bool) {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)}
    [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] [h₃ : Ext Γ₃ Δ]
    (hdr : Var Γ₁ handshakeHdrTy) (x : Var Γ₂ recvQTy) (msg : Var Γ₃ preKeyMsgTy) (ρ : Env (embedCtx Δ)) :
    exprWork (pqAuthEMF w).opX (mapExpr (.not (.and (.and (.and (.and (.and
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.u32Beq
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.hdrSpkId (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v (Δ := Δ) hdr))
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.u32OfNat (.fst (.snd (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v (Δ := Δ) x)))))
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.u32Beq
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.hdrPqspkId (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v (Δ := Δ) hdr))
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.u32OfNat (.fst (.snd (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v (Δ := Δ) x))))))
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.optU32Eq
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.hdrOpkId? (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v (Δ := Δ) hdr))
        (if opk then .some (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.u32OfNat (.fst (.snd (.snd (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v (Δ := Δ) x))))) else .none)))
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.natEq
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesLen 32 (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.hdrIkAPk (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v (Δ := Δ) hdr))) (.nat 32)))
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.natEq
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesLen 32 (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.hdrEkAPk (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v (Δ := Δ) hdr))) (.nat 32)))
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.natEq
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesLen 32 (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkmEphAPk (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v (Δ := Δ) msg))) (.nat 32))))) ρ ≤ 50000 := by
  cases opk <;> exact (exprWork_le_of_constWorkCount hw _ rfl ρ).trans (by decide)

private theorem recvGuard_false_lengths (opk : Bool) {Γ : List (Ty pqSig)}
    (hdr : Expr pqxdhOps Γ handshakeHdrTy) (x : Expr pqxdhOps Γ recvQTy) (msg : Expr pqxdhOps Γ preKeyMsgTy)
    (ρ : Env (embedCtx Γ))
    (hg : (mapExpr (.not (.and (.and (.and (.and (.and
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.u32Beq (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.hdrSpkId hdr) (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.u32OfNat (.fst (.snd x))))
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.u32Beq (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.hdrPqspkId hdr) (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.u32OfNat (.fst (.snd x)))))
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.optU32Eq (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.hdrOpkId? hdr)
        (if opk then .some (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.u32OfNat (.fst (.snd (.snd x)))) else .none)))
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.natEq (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesLen 32 (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.hdrIkAPk hdr)) (.nat 32)))
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.natEq (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesLen 32 (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.hdrEkAPk hdr)) (.nat 32)))
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.natEq (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesLen 32 (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkmEphAPk msg)) (.nat 32))))).eval ρ = false) :
    ((mapExpr hdr).eval ρ).1.length ≤ 32 ∧ ((mapExpr hdr).eval ρ).2.1.length ≤ 32 ∧ ((mapExpr msg).eval ρ).2.1.length ≤ 32 := by
  change (!(((((_ && _) && _) && decide (((mapExpr hdr).eval ρ).1.length = 32)) &&
    decide (((mapExpr hdr).eval ρ).2.1.length = 32)) && decide (((mapExpr msg).eval ρ).2.1.length = 32))) = false at hg
  simp only [Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq] at hg
  exact ⟨Nat.le_of_eq hg.1.1.2, Nat.le_of_eq hg.1.2, Nat.le_of_eq hg.2⟩

private theorem zeroWorkB_recvUsedAny (K_on : Nat) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] (st : Var Γ₁ authStateTy) (kjo : Var Γ₂ (.prod .nat (.prod .nat .nat))) :
    ZeroWorkB (mapExpr (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eAny K_on
      (if opk then _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asUsedRecvOPK (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v (Δ := Δ) st)
       else _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asUsedRecvNoOPK (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v (Δ := Δ) st))
      fun e => _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.nat3Eq
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v e) (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v kjo))) = true := by
  cases opk <;> rfl

private theorem exprWork_recvMatchedDecE_le {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)}
    [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] [h₃ : Ext Γ₃ Δ]
    (matched? : Var Γ₁ (.opt idealAuthSessionTy)) (ad : Var Γ₂ (LB 8318)) (msg : Var Γ₃ preKeyMsgTy)
    (ρ : Env (embedCtx Δ)) {L_ad L_ct : Nat}
    (hadL : (ρ.get (embedVar (h₂.wk ad))).length ≤ L_ad) (hctL : (ρ.get (embedVar (h₃.wk msg))).2.2.2.length ≤ L_ct) :
    exprWork (pqAuthEMF w).opX (mapExpr (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eCaseOpt
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v matched?) .none fun s =>
        .ite (.and (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesBeq 8318
            (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v ad) (_root_.SignalPqxdh.Security.ReductionDsl.AuthAead.iasAdE (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v s)))
          (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesBeq authMaxWireLen
            (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkmAeadCt (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v msg))
            (_root_.SignalPqxdh.Security.ReductionDsl.AuthAead.iasAeadCtE (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v s))))
          (.some (_root_.SignalPqxdh.Security.ReductionDsl.AuthAead.widenMsgW (_root_.SignalPqxdh.Security.ReductionDsl.AuthAead.iasMsgPlainE (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v s)))) .none)) ρ ≤
      139 * (L_ad / w + 1) + 139 * (L_ct / w + 1) + 6 := by
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eCaseOpt, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v, mapExpr, exprWork, Expr.eval]
  rw [Nat.zero_add]
  rcases ρ.get (embedVar (h₁.wk matched?)) with _ | sVal
  · exact Nat.zero_le _
  · let ρ1 : Env (embedCtx (idealAuthSessionTy :: Δ)) := econs sVal ρ
    let sZ : Expr pqxdhOps (idealAuthSessionTy :: Δ) idealAuthSessionTy := .var .zero
    have h1 := exprWork_bytesBeq_zero_le (w := w) 8318 (.var (h₂.wk ad).succ)
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthAead.iasAdE sZ) ρ1 rfl rfl ((Nat.min_le_left _ _).trans hadL)
    have h2 := exprWork_bytesBeq_zero_le (w := w) authMaxWireLen
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkmAeadCt (.var (h₃.wk msg).succ))
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthAead.iasAeadCtE sZ) ρ1 rfl rfl ((Nat.min_le_left _ _).trans hctL)
    have hwid : exprWork (pqAuthEMF w).opX (mapExpr (_root_.SignalPqxdh.Security.ReductionDsl.AuthAead.widenMsgW
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthAead.iasMsgPlainE sZ))) ρ1 = 6 := rfl
    change (exprWork (pqAuthEMF w).opX (mapExpr (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesBeq 8318
        (.var (h₂.wk ad).succ) (_root_.SignalPqxdh.Security.ReductionDsl.AuthAead.iasAdE sZ))) ρ1 +
      exprWork (pqAuthEMF w).opX (mapExpr (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesBeq authMaxWireLen
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkmAeadCt (.var (h₃.wk msg).succ))
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthAead.iasAeadCtE sZ))) ρ1) +
      max (exprWork (pqAuthEMF w).opX (mapExpr (_root_.SignalPqxdh.Security.ReductionDsl.AuthAead.widenMsgW
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthAead.iasMsgPlainE sZ))) ρ1) 0 ≤ _
    rw [hwid]; omega

private theorem zeroWorkB_recvBaseUpd (K_on : Nat) (opk : Bool) {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Γ₆ Δ : List (Ty pqSig)}
    [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] [h₃ : Ext Γ₃ Δ] [h₄ : Ext Γ₄ Δ] [h₅ : Ext Γ₅ Δ] [h₆ : Ext Γ₆ Δ]
    (stD : Var Γ₁ authStateTy) (st : Var Γ₂ authStateTy) (kjo : Var Γ₃ (.prod .nat (.prod .nat .nat)))
    (kc : Var Γ₄ (.prod .bool (.list (.prod .nat (.prod SignalPqxdh.LegacyCosted.U32 (.prod SignalPqxdh.LegacyCosted.U32 (LB 32)))))))
    (roC' : Var Γ₅ (.list (.prod (LB 192) _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.drKeyTy)))
    (rootC' : Var Γ₆ (.list (.prod (.prod (LB 32) (LB 32)) (.prod (LB 32) (LB 32))))) :
    ZeroWorkB (mapExpr (if opk then
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.stUpd (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v (Δ := Δ) stD)
          (opks := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eMap K_on
            (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asOpkEntries (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v (Δ := Δ) st)) fun e =>
              .ite (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.nat3Eq (.fst (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v e)) (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v kjo))
                (.pair (.fst (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v e))
                  (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.oeUpd (.snd (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v e)) (consumed := .bool true)))
                (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v e))
          (usedO := .cons (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v (Δ := Δ) kjo)
            (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asUsedRecvOPK (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v (Δ := Δ) st)))
          (kyb := .snd (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v (Δ := Δ) kc))
          (ro := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v (Δ := Δ) roC')
          (root := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v (Δ := Δ) rootC')
      else
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.stUpd (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v (Δ := Δ) stD)
          (usedN := .cons (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v (Δ := Δ) kjo)
            (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asUsedRecvNoOPK (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v (Δ := Δ) st)))
          (kyb := .snd (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v (Δ := Δ) kc))
          (ro := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v (Δ := Δ) roC')
          (root := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v (Δ := Δ) rootC'))) = true := by
  cases opk <;> rfl

private theorem exprWork_recvSameMkE_le (hw : 64 ≤ w) {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)}
    [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] [h₃ : Ext Γ₃ Δ]
    (matched? : Var Γ₁ (.opt idealAuthSessionTy)) (sameEph : Var Γ₂ .bool) (spqrSalt? : Var Γ₃ (.opt (LB 32)))
    (ρ : Env (embedCtx Δ)) {L_spR L_pk : Nat}
    (hsp : Option.elim (ρ.get (embedVar (h₃.wk spqrSalt?))) 0 List.length ≤ L_spR)
    (hm : ∀ s, ρ.get (embedVar (h₁.wk matched?)) = some s → Option.elim s.2.2.2.2.2.2.2.2.2.1 0 List.length ≤ L_pk) :
    exprWork (pqAuthEMF w).opX (mapExpr (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eCaseOpt
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v matched?) (.bool false) fun s =>
        .and (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v sameEph)
          (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sameSaltKeyE (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v spqrSalt?)
            (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasSpqrSalt? (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v s))))) ρ ≤
      76 * L_spR + 76 * L_pk + 25000 := by
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eCaseOpt, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v, mapExpr, exprWork, Expr.eval]
  rw [Nat.zero_add]
  rcases hm_eq : ρ.get (embedVar (h₁.wk matched?)) with _ | sVal
  · exact Nat.zero_le _
  · have := hm sVal hm_eq
    refine (exprWork_and_zero_left (.var (h₂.wk sameEph).succ)
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sameSaltKeyE (.var (h₃.wk spqrSalt?).succ)
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasSpqrSalt? (.var .zero)))
      (econs sVal ρ) rfl (exprWork_sameSaltKeyE_le hw _ _ (econs sVal ρ) rfl rfl)).trans ?_
    change 76 * Option.elim (ρ.get (embedVar (h₃.wk spqrSalt?))) 0 List.length +
      76 * Option.elim sVal.2.2.2.2.2.2.2.2.2.1 0 List.length + 25000 ≤ _; omega

private theorem stRoRoot_if_stUpd {opk : Bool} {Γ : List (Ty pqSig)}
    {stD : Expr pqxdhOps Γ authStateTy}
    {opks : Expr pqxdhOps Γ (.list (.prod (.prod .nat (.prod .nat .nat)) _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.opkEntryTy))}
    {usedO usedN : Expr pqxdhOps Γ (.list (.prod .nat (.prod .nat .nat)))}
    {kyb : Expr pqxdhOps Γ (.list (.prod .nat (.prod SignalPqxdh.LegacyCosted.U32 (.prod SignalPqxdh.LegacyCosted.U32 (LB 32)))))}
    {roE : Expr pqxdhOps Γ (.list (.prod (LB 192) _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.drKeyTy))}
    {rootE : Expr pqxdhOps Γ (.list (.prod (.prod (LB 32) (LB 32)) (.prod (LB 32) (LB 32))))}
    {ρ : Env (embedCtx Γ)} {base' : (embedTy authStateTy).denote}
    (hbase' : base' = (mapExpr (if opk then
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.stUpd stD (opks := opks) (usedO := usedO) (kyb := kyb) (ro := roE) (root := rootE)
      else
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.stUpd stD (usedN := usedN) (kyb := kyb) (ro := roE) (root := rootE))).eval ρ) :
    stRoOf base' = (mapExpr roE).eval ρ ∧ stRootOf base' = (mapExpr rootE).eval ρ := by
  subst hbase'; cases opk <;> exact ⟨rfl, rfl⟩

private theorem ahsfMk_ahsUpd_base_eval {Γ : List (Ty pqSig)} (respE : Expr pqxdhOps Γ authRespTy)
    (hstE : Expr pqxdhOps Γ authHybridStateTy) (baseE : Expr pqxdhOps Γ authStateTy)
    (rcE : Expr pqxdhOps Γ .nat) (cacheE : Expr pqxdhOps Γ authMkSaltCacheTy) (ρ : Env (embedCtx Γ)) :
    ((mapExpr (.pair respE (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsfMk
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsUpd hstE (base := baseE)) rcE cacheE))).eval ρ).2.1.1 =
      (mapExpr baseE).eval ρ := rfl

private theorem ahsfMk_hst_base_eval {Γ : List (Ty pqSig)} (respE : Expr pqxdhOps Γ authRespTy)
    (hstE : Expr pqxdhOps Γ authHybridStateTy) (rcE : Expr pqxdhOps Γ .nat)
    (cacheE : Expr pqxdhOps Γ authMkSaltCacheTy) (ρ : Env (embedCtx Γ)) :
    ((mapExpr (.pair respE (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsfMk hstE rcE cacheE))).eval ρ).2.1.1 =
      ((mapExpr hstE).eval ρ).1 := rfl

/-! ### `cpaSendSlotKB_dynX_le` & `cpaSendSlotKB_gsupp_ro_heads` -/

private def sendPlX (w sW : Nat) (capG : AuthPTag → Nat) (κq : Nat) (capQ : AuthPTag → Nat)
    (cQ L_bu L_msg L_ad : Nat) : Nat :=
  let cQ24 := cQ + 24; let L_mk_e := max 32 (capG (.inr (.deriveMsgKeys 32)) / 9)
  (3 * sW + 6000 + (κq * (9 * max 32 (capG (.inr .chainKdfSeed) / 9) +
    9 * (capG (.inr (.spqrInitSend 32 authMaxWireLen)) / 9) + 15) + capQ (.inr (.deriveMsgKeys 32)) + cQ24)) +
  ((κq * (9 * L_mk_e + 9 * L_mk_e + 9 * L_mk_e + 9 * L_ad + 9 * L_msg + 17) +
    capQ (.inr (.aeadEnc 8318 authMaxMsgLen authMaxWireLen)) + cQ24) +
  ((3 * (κq * (9 * L_bu + 11) + capQ (.inl .pow8) + cQ24) + 139 * (L_msg / w + 1) + 40000) + 0))

private def sendDrX (w sW : Nat) (capG : AuthPTag → Nat) (κq : Nat) (capQ : AuthPTag → Nat)
    (cQ K_ro L_pk L_rkey L_bu L_msg L_sec : Nat) : Nat :=
  let cQ24 := cQ + 24; let S3 := 3 * sW + 6000
  let L_xb := capG (.inl .x25519Base) / 9; let L_x := capG (.inl .x25519) / 9
  let L_spS := capG (.inr (.spqrInitSend 32 authMaxWireLen)) / 9; let L_ck0 := max 32 L_rkey
  (K_ro * (139 * (L_sec / w + 1)) + S3) +
  ((K_ro * (139 * (32 / w + 1) + 139 * (L_x / w + 1)) + 2 * S3) +
  ((2 * S3 + (κq * (9 * L_ck0 + 13) + capQ (.inr .chainKdfSeed) + cQ24) +
    (κq * (9 * L_ck0 + 13) + capQ (.inr .chainKdfNext) + cQ24)) +
  ((κq * (9 * 32 + 9 * 32 + 14) + capQ (.inr (.spqrInitSend 32 authMaxWireLen)) + cQ24) +
  ((500 * (L_pk + L_bu + L_xb + L_spS) + 50000) +
    sendPlX w sW capG κq capQ cQ L_bu L_msg (L_pk + L_bu + 2 * L_xb + 2 * L_spS + 20)))))

private def sendKeX (w sW : Nat) (capG : AuthPTag → Nat) (κq : Nat) (capQ : AuthPTag → Nat)
    (cQ K_on K_ro L_pk L_kem L_rkey L_bu L_msg : Nat) : Nat :=
  let cQ24 := cQ + 24; let L_p8 := capG (.inl .pow8) / 9
  let L_x := capG (.inl .x25519) / 9; let L_ke := capG (.inl .kemEncaps) / 9
  let Q_p8_bu := κq * (9 * L_bu + 11) + capQ (.inl .pow8) + cQ24
  let Q_p8_iter := κq * (9 * L_pk + 11) + capQ (.inl .pow8) + cQ24 + 139 * (L_p8 / w + 1)
  let M_xb32 := κq * (9 * 32 + 11) + capQ (.inl .x25519Base) + cQ24
  let M_dh32 := κq * (9 * 32 + 9 * L_bu + 12) + capQ (.inl .x25519) + cQ24
  (κq * (9 * L_bu + 9 * 32 + 12) + capQ (.inl .kemEncaps) + cQ24) +
  (M_xb32 + ((2 * Q_p8_bu + 2 * (K_on * Q_p8_iter) + K_on * (139 * (L_pk / w + 1) + 139 * (L_kem / w + 1))) +
  ((Q_p8_bu + K_on * (Q_p8_iter + 139 * (L_pk / w + 1))) +
  ((κq * (9 * L_pk + 9 * L_bu + 12) + capQ (.inl .x25519) + cQ24) + (M_dh32 + (M_dh32 + ((5000 + M_dh32) +
  ((190 * (4 * L_x + L_ke) + 20000) + (M_xb32 + (M_dh32 +
    sendDrX w sW capG κq capQ cQ K_ro L_pk L_rkey L_bu L_msg (32 + 4 * L_x + L_ke)))))))))))

private theorem cpaSendSlotX_ge_chain (w sW : Nat) (capG : AuthPTag → Nat)
    (κq : Nat) (capQ : AuthPTag → Nat) (cQ K_on K_ro L_pk L_kem L_rkey L_bu L_msg : Nat) :
    let cQ24 := cQ + 24; let S3 := 3 * sW + 6000; let L_p8 := capG (.inl .pow8) / 9
    let Q_p8_bu := κq * (9 * L_bu + 11) + capQ (.inl .pow8) + cQ24
    let Q_p8_iter := κq * (9 * L_pk + 11) + capQ (.inl .pow8) + cQ24 + 139 * (L_p8 / w + 1)
    let L_sigPk := max L_pk L_bu
    10000 + ((Q_p8_bu + K_on * Q_p8_iter) + ((139 * (L_msg / w + 1)) +
      ((6 * Q_p8_bu + 3 * (K_on * Q_p8_iter) + 3 * (K_on * (139 * (L_p8 / w + 1)))) +
      (S3 + (S3 + (S3 + (S3 +
      ((38 * L_bu + 104 + (κq * (9 * L_sigPk + 9 * (L_bu + 1) + 9 * L_bu + 13) + capQ (.inl (.sigVerify 33)) + cQ24)) +
      ((38 * L_bu + 104 + (κq * (9 * L_sigPk + 9 * (L_bu + 1) + 9 * L_bu + 13) + capQ (.inl (.sigVerify 1569)) + cQ24)) +
        sendKeX w sW capG κq capQ cQ K_on K_ro L_pk L_kem L_rkey L_bu L_msg))))))))) ≤
      cpaSendSlotX w sW capG κq capQ cQ K_on K_ro L_pk L_kem L_rkey L_bu L_msg := by
  dsimp only [cpaSendSlotX, sendKeX, sendDrX, sendPlX]; omega

/-- CPS form of `mgsupp_bind` (avoids an `obtain` per spine step). -/
private theorem mgsupp_bind_k {A : AnsPred pqAuthPrimIface} {Γ : List (Ty pqSig)} {a b : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ a) (k : Comp pqxdhOps pqPrimIface (a :: Γ) b)
    (ρ : Env (embedCtx Γ)) {r : (embedTy b).denote} {P : Prop}
    (hr : r ∈ gsupp pqAuthPrimIface A (wireEval (mapComp tlAuthPrim (.bind c k)) ρ))
    (hk : ∀ x, x ∈ gsupp pqAuthPrimIface A (wireEval (mapComp tlAuthPrim c) ρ) →
      r ∈ gsupp pqAuthPrimIface A (wireEval (mapComp tlAuthPrim k) (econs x ρ)) → P) : P :=
  let ⟨x, hx, h⟩ := mgsupp_bind c k ρ hr; hk x hx h

section
attribute [local irreducible] Computational.Proofs.WordRAM.Compile.Interface.gsupp _root_.SignalPqxdh.Security.ReductionDsl.AuthAead.finishCpaHC _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.findHonestHC Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH.koskBundleOkHC _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.checkBundleProvenanceExactHC _root_.SignalPqxdh.Security.ReductionDsl.AuthAead.spkHonIdealFromPeerHC _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.hkdfRoC _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.rootRoC
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (v letV bindV caseOptV natLt natEq sidEq samplePrim
  queryPrim asRoCache asRootRoCache asUsedSendSessions asPrincipals hkdfRoC rootRoC peIkAPk peSecIKA0
  peCorrupted peIkSignPk pkbIkB pkbSpkB pkbSpkSig pkbPqspkB pkbPqspkSig pkbOpkB?
  boolOr isSomeE optSnd buildSecretsE firstMsgADE checkBundleProvenanceExactHC eCaseOpt
  aNone sendGuardE ahsfHybrid ahsBase bytesLen bytesBeq eAny eFind findHonestHC koskBundleOkHC encEC encKEM)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthAead (finishCpaHC getDBytes spkHonIdealFromPeerHC)

/-- `cpaSendSlotKB` tail after the payload `pl` is bound (fresh/pause and unfresh exits). -/
private def cpaSendSlotKB_plT (allowPause : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₅ Γf Γa Γb Γd Γp Γk Γs Γi Δ : List (Ty pqSig)}
    (idx : Var Γ₁ .nat) (ns : Var Γ₂ .nat) (fhst : Var Γ₃ authHybridStateFixedTy) (sh : Var Γ₅ idealShadowTy)
    (isFresh : Var Γf .bool) (m0 : Var Γa (LB authMaxMsgLen)) (m1 : Var Γb (LB authMaxMsgLen))
    (ad : Var Γd (LB 8318)) (pl : Var Γp cpaPayloadTy) (mkSeed : Var Γk (LB 32))
    (spqrSalt? : Var Γs (.opt (LB 32))) (isIdealSend : Var Γi .bool)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₅ Δ] [Ext Γf Δ] [Ext Γa Δ] [Ext Γb Δ] [Ext Γd Δ]
    [Ext Γp Δ] [Ext Γk Δ] [Ext Γs Δ] [Ext Γi Δ] :
    Comp pqxdhOps pqPrimIface Δ (.prod cpaSlotSendResTy idealShadowTy) :=
  .ite (v isFresh)
    (letV (.ite (natLt (v ns) (v idx)) (v m0) (v m1)) fun msgPlain =>
     (if allowPause then
        .ite (natEq (v ns) (v idx))
          (.ret (.pair (.inr (.pair (.pair (v ad) (.pair (v m0) (v m1)))
            (.pair (v pl) (.pair (v ns) (v fhst))))) (v sh)))
      else id) <|
     bindV (samplePrim .msgKeys80) fun mks =>
     bindV (queryPrim (.aeadEnc 8318 authMaxMsgLen authMaxWireLen) (.pair (v mks) (.pair (v ad) (v msgPlain)))) fun aeadCt =>
     bindV (finishCpaHC fhst sh (.bool true) (.bool true) (v pl) (v aeadCt)) fun res =>
     .ret (.pair (.inl (.pair (.fst (.fst (v res))) (.pair (.add (v ns) (.nat 1)) (.snd (.fst (v res)))))) (.snd (v res))))
    (bindV (.ite (v isIdealSend) (samplePrim .msgKeys80)
        (queryPrim (.deriveMsgKeys 32) (.pair (v mkSeed) (v spqrSalt?)))) fun mks =>
     bindV (queryPrim (.aeadEnc 8318 authMaxMsgLen authMaxWireLen) (.pair (v mks) (.pair (v ad) (v m0)))) fun aeadCt =>
     bindV (finishCpaHC fhst sh (.bool false) (v isIdealSend) (v pl) (v aeadCt)) fun res =>
     .ret (.pair (.inl (.pair (.fst (.fst (v res))) (.pair (v ns) (.snd (.fst (v res)))))) (.snd (v res))))

private theorem cpaSendSlotKB_plT_dynX_le (hw : 64 ≤ w) (allowPause : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₅ Γf Γa Γb Γd Γp Γk Γs Γi Δ : List (Ty pqSig)}
    (idx : Var Γ₁ .nat) (ns : Var Γ₂ .nat) (fhst : Var Γ₃ authHybridStateFixedTy) (sh : Var Γ₅ idealShadowTy)
    (isFresh : Var Γf .bool) (m0 : Var Γa (LB authMaxMsgLen)) (m1 : Var Γb (LB authMaxMsgLen))
    (ad : Var Γd (LB 8318)) (pl : Var Γp cpaPayloadTy) (mkSeed : Var Γk (LB 32))
    (spqrSalt? : Var Γs (.opt (LB 32))) (isIdealSend : Var Γi .bool)
    [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] [h₃ : Ext Γ₃ Δ] [h₅ : Ext Γ₅ Δ] [hf : Ext Γf Δ] [ha : Ext Γa Δ]
    [hb : Ext Γb Δ] [hd : Ext Γd Δ] [hp : Ext Γp Δ] [hk : Ext Γk Δ] [hs : Ext Γs Δ] [hi : Ext Γi Δ]
    (ρ : Env (embedCtx Δ)) {L_bu L_msg L_ad : Nat}
    (hm0 : (ρ.get (embedVar (ha.wk m0))).length ≤ L_msg) (hm1 : (ρ.get (embedVar (hb.wk m1))).length ≤ L_msg)
    (had : (ρ.get (embedVar (hd.wk ad))).length ≤ L_ad)
    (hms : (ρ.get (embedVar (hk.wk mkSeed))).length ≤ max 32 (capG (.inr .chainKdfSeed) / 9))
    (hsalt : Option.elim (ρ.get (embedVar (hs.wk spqrSalt?))) 0 List.length ≤ capG (.inr (.spqrInitSend 32 authMaxWireLen)) / 9)
    (hIk : (ρ.get (embedVar (hp.wk pl))).2.2.2.1.1.length ≤ L_bu)
    (hSpk : (ρ.get (embedVar (hp.wk pl))).2.2.2.1.2.2.1.length ≤ L_bu)
    (hOpk : ∀ o, (ρ.get (embedVar (hp.wk pl))).2.2.2.1.2.2.2.2.1 = some o → o.2.length ≤ L_bu)
    (hMsg : min (ρ.get (embedVar (hp.wk pl))).2.2.2.2.1.1.length (ρ.get (embedVar (hp.wk pl))).2.2.2.2.1.2.length ≤ L_msg) :
    dynX (I := pqAuthPrimIface) (nativeAnsAG pqAuthPrimAnsBridge capG) (pqAuthSiteD w sW (cpaCanonQW B))
      (mapComp tlAuthPrim (cpaSendSlotKB_plT allowPause idx ns fhst sh isFresh m0 m1 ad pl mkSeed spqrSalt? isIdealSend)) ρ ≤
      sendPlX w sW capG B.κq B.capQ B.cQ L_bu L_msg L_ad := by
  let A_G := nativeAnsAG pqAuthPrimAnsBridge capG; let cQ24 := B.cQ + 24; let S3 := 3 * sW + 6000
  let L_cs := capG (.inr .chainKdfSeed) / 9; let L_spS := capG (.inr (.spqrInitSend 32 authMaxWireLen)) / 9
  let L_dmk := capG (.inr (.deriveMsgKeys 32)) / 9; let L_mk_e := max 32 L_dmk
  let M_dmk_e := S3 + (B.κq * (9 * max 32 L_cs + 9 * L_spS + 15) + B.capQ (.inr (.deriveMsgKeys 32)) + cQ24)
  let M_enc := B.κq * (9 * L_mk_e + 9 * L_mk_e + 9 * L_mk_e + 9 * L_ad + 9 * L_msg + 17) +
    B.capQ (.inr (.aeadEnc 8318 authMaxMsgLen authMaxWireLen)) + cQ24
  let M_fin := 3 * (B.κq * (9 * L_bu + 11) + B.capQ (.inl .pow8) + cQ24) + 139 * (L_msg / w + 1) + 40000
  dsimp only [sendPlX]; change _ ≤ M_dmk_e + (M_enc + (M_fin + 0)); dsimp only [cpaSendSlotKB_plT]
  refine mite_zero _ _ _ _ rfl (fun _ => ?_) (fun _ => ?_)
  · refine mlet_eq_zero _ _ _ rfl fun msgPlain hmp_eq => ?_
    have hmp_len : msgPlain.length ≤ L_msg := by
      rw [hmp_eq]; change (if _ then ρ.get (embedVar (ha.wk m0)) else ρ.get (embedVar (hb.wk m1))).length ≤ L_msg
      split_ifs <;> assumption
    cases allowPause <;> (try refine mite_zero _ _ _ _ rfl (fun _ => mret_zero _ _ rfl) fun _ => ?_)
    all_goals
      refine le_trans (b := S3 + (M_enc + (M_fin + 0))) ?_ (by dsimp only [M_dmk_e]; omega)
      refine mbind_le (w := w) (sW := sW) _ _ _ (M₁ := S3) (M₂ := M_enc + (M_fin + 0))
        (dynX_samplePrim_le A_G (cpaCanonQW B) .msgKeys80 _) fun mks hmks => ?_
      obtain ⟨hk1, hk2, hk3⟩ := gsupp_mapSamp_msgKeys80_prim A_G _ hmks
      refine mbind_le (w := w) (sW := sW) _ _ _ (M₁ := M_enc) (M₂ := M_fin + 0)
        (mquery_aeadEnc_zero B 8318 authMaxMsgLen authMaxWireLen _ _ rfl
          (by change mks.1.length ≤ L_mk_e; dsimp only [L_mk_e]; omega)
          (by change mks.2.1.length ≤ L_mk_e; dsimp only [L_mk_e]; omega)
          (by change mks.2.2.length ≤ L_mk_e; dsimp only [L_mk_e]; omega) had hmp_len) fun _ _ =>
        mbind_le (w := w) (sW := sW) _ _ _ (M₁ := M_fin) (M₂ := 0)
          (finishCpaHC_dynX_le B hw _ _ _ _ _ _ _ rfl rfl rfl rfl hIk hSpk hOpk hMsg) fun _ _ => mret_zero _ _ rfl
  · refine mbind_le (w := w) (sW := sW) _ _ _ (M₁ := M_dmk_e) (M₂ := M_enc + (M_fin + 0)) ?_ fun mks hmks => ?_
    · refine mite_zero _ _ _ _ rfl
        (fun _ => (dynX_samplePrim_le A_G (cpaCanonQW B) .msgKeys80 _).trans (by dsimp only [M_dmk_e]; omega))
        (fun _ => (mquery_deriveMsgKeys_zero B 32 _ _ rfl hms hsalt).trans (by dsimp only [M_dmk_e, L_cs, L_spS, cQ24]; omega))
    have hmks_len : mks.1.length ≤ L_mk_e ∧ mks.2.1.length ≤ L_mk_e ∧ mks.2.2.length ≤ L_mk_e :=
      mgsupp_ite _ _ _ hmks
        (fun _ ht => by obtain ⟨h1, h2, h3⟩ := gsupp_mapSamp_msgKeys80_prim A_G _ ht; dsimp only [L_mk_e]; omega)
        (fun _ hf => by obtain ⟨h1, h2, h3⟩ := mgsupp_deriveMsgKeys_len_le 32 _ _ hf; dsimp only [L_mk_e, L_dmk]; omega)
    refine mbind_le (w := w) (sW := sW) _ _ _ (M₁ := M_enc) (M₂ := M_fin + 0)
      (mquery_aeadEnc_zero B 8318 authMaxMsgLen authMaxWireLen _ _ rfl hmks_len.1 hmks_len.2.1 hmks_len.2.2 had hm0)
      fun _ _ => mbind_le (w := w) (sW := sW) _ _ _ (M₁ := M_fin) (M₂ := 0)
        (finishCpaHC_dynX_le B hw _ _ _ _ _ _ _ rfl rfl rfl rfl hIk hSpk hOpk hMsg) fun _ _ => mret_zero _ _ rfl

/-- `cpaSendSlotKB` tail from the double-ratchet `drOut` bind through binding `pl`. -/
private def cpaSendSlotKB_drT (K_ro : Nat) (allowPause : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₅ Γnd Γst Γbu Γa Γb Γsid Γu Γpp Γf Γc4 Γe1 Γe2 Γss Γkc Γx1 Γx2 Γpv Γid Γsec Γdr Δ : List (Ty pqSig)}
    (idx : Var Γ₁ .nat) (ns : Var Γ₂ .nat) (fhst : Var Γ₃ authHybridStateFixedTy) (sh : Var Γ₅ idealShadowTy)
    (noneDone : Var Γnd cpaSlotSendResTy) (st : Var Γst authStateTy) (bu : Var Γbu preKeyBundleTy)
    (m0 : Var Γa (LB authMaxMsgLen)) (m1 : Var Γb (LB authMaxMsgLen)) (sid : Var Γsid sessionIdTy)
    (uE : Var Γu principalEntryTy) (pp : Var Γpp (.opt (.prod .nat principalEntryTy))) (isFresh : Var Γf .bool)
    (spqrCoins : Var Γc4 (LB 32)) (ekASk : Var Γe1 (LB 32)) (ephASk : Var Γe2 (LB 32)) (ss : Var Γss (LB 32))
    (kemCt : Var Γkc (LB 1568)) (ekAPk : Var Γx1 (LB 32)) (ephAPk : Var Γx2 (LB 32)) (prov : Var Γpv provTy)
    (isIdealSend : Var Γid .bool) (secrets : Var Γsec (LB 192)) (dhR : Var Γdr (LB 32))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₅ Δ] [Ext Γnd Δ] [Ext Γst Δ] [Ext Γbu Δ] [Ext Γa Δ] [Ext Γb Δ]
    [Ext Γsid Δ] [Ext Γu Δ] [Ext Γpp Δ] [Ext Γf Δ] [Ext Γc4 Δ] [Ext Γe1 Δ] [Ext Γe2 Δ] [Ext Γss Δ] [Ext Γkc Δ]
    [Ext Γx1 Δ] [Ext Γx2 Δ] [Ext Γpv Δ] [Ext Γid Δ] [Ext Γsec Δ] [Ext Γdr Δ] :
    Comp pqxdhOps pqPrimIface Δ (.prod cpaSlotSendResTy idealShadowTy) :=
  bindV (.ite (v isIdealSend)
      (bindV (samplePrim .drKey96) fun dk => .ret (.pair (v dk) (asRoCache (v st))))
      (hkdfRoC K_ro st (v secrets))) fun drOut =>
  letV (.fst (v drOut)) fun drKey => letV (.snd (v drOut)) fun roC' =>
  bindV (.ite (v isIdealSend)
      (bindV (samplePrim .bytes32) fun r => bindV (samplePrim .bytes32) fun c =>
        .ret (.pair (.pair (v r) (v c)) (asRootRoCache (v st))))
      (rootRoC K_ro st (.fst (v drKey)) (v dhR))) fun rkOut =>
  letV (.fst (.fst (v rkOut))) fun rk1 => letV (.snd (.fst (v rkOut))) fun ck1_0 => letV (.snd (v rkOut)) fun rootC' =>
  bindV (.ite (v isIdealSend)
      (bindV (samplePrim .bytes32) fun ms => bindV (samplePrim .bytes32) fun cn => .ret (.pair (v ms) (v cn)))
      (bindV (queryPrim .chainKdfSeed (v ck1_0)) fun ms =>
       bindV (queryPrim .chainKdfNext (v ck1_0)) fun cn => .ret (.pair (v ms) (v cn)))) fun mkc =>
  letV (.fst (v mkc)) fun mkSeed => letV (.snd (v mkc)) fun ck1_1 =>
  bindV (queryPrim (.spqrInitSend 32 authMaxWireLen) (.pair (.snd (.snd (v drKey))) (v spqrCoins))) fun sp? =>
  caseOptV (v sp?) (.ret (.pair (v noneDone) (v sh))) fun sp =>
  letV (.fst (.snd (v sp))) fun spqrSalt? => letV (.snd (.snd (v sp))) fun pqMsg =>
  letV (firstMsgADE (peIkAPk (v uE)) (pkbIkB (v bu)) (v ephAPk) (v pqMsg)) fun ad =>
  letV (.pair (v sid) (.pair (v uE) (.pair (v pp) (.pair (v bu) (.pair (.pair (v m0) (v m1))
      (.pair (.pair (v ekASk) (.pair (v ekAPk) (.pair (v ss) (.pair (v kemCt) (.pair (v ephASk) (v ephAPk))))))
      (.pair (v drKey) (.pair (.pair (v rk1) (.pair (v ck1_0) (.pair (v mkSeed) (v ck1_1))))
        (.pair (v spqrSalt?) (.pair (v pqMsg) (.pair (v ad) (.pair (v prov) (.pair (v roC') (v rootC')))))))))))))) fun pl =>
  cpaSendSlotKB_plT allowPause idx ns fhst sh isFresh m0 m1 ad pl mkSeed spqrSalt? isIdealSend

attribute [local irreducible] cpaSendSlotKB_plT in
private theorem cpaSendSlotKB_drT_dynX_le (hw : 64 ≤ w) (K_ro : Nat) (allowPause : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₅ Γnd Γst Γbu Γa Γb Γsid Γu Γpp Γf Γc4 Γe1 Γe2 Γss Γkc Γx1 Γx2 Γpv Γid Γsec Γdr Δ : List (Ty pqSig)}
    (idx : Var Γ₁ .nat) (ns : Var Γ₂ .nat) (fhst : Var Γ₃ authHybridStateFixedTy) (sh : Var Γ₅ idealShadowTy)
    (noneDone : Var Γnd cpaSlotSendResTy) (st : Var Γst authStateTy) (vBu : Var Γbu preKeyBundleTy)
    (vM0 : Var Γa (LB authMaxMsgLen)) (vM1 : Var Γb (LB authMaxMsgLen)) (sid : Var Γsid sessionIdTy)
    (vUE : Var Γu principalEntryTy) (pp : Var Γpp (.opt (.prod .nat principalEntryTy))) (isFresh : Var Γf .bool)
    (vSpqrCoins : Var Γc4 (LB 32)) (ekASk : Var Γe1 (LB 32)) (ephASk : Var Γe2 (LB 32)) (ss : Var Γss (LB 32))
    (kemCt : Var Γkc (LB 1568)) (ekAPk : Var Γx1 (LB 32)) (vEphAPk : Var Γx2 (LB 32)) (prov : Var Γpv provTy)
    (isIdealSend : Var Γid .bool) (vSecrets : Var Γsec (LB 192)) (vDhR : Var Γdr (LB 32))
    [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] [h₃ : Ext Γ₃ Δ] [h₅ : Ext Γ₅ Δ] [hnd : Ext Γnd Δ] [hst : Ext Γst Δ]
    [hbu : Ext Γbu Δ] [ha : Ext Γa Δ] [hb : Ext Γb Δ] [hsid : Ext Γsid Δ] [hu : Ext Γu Δ] [hpp : Ext Γpp Δ]
    [hf : Ext Γf Δ] [hc4 : Ext Γc4 Δ] [he1 : Ext Γe1 Δ] [he2 : Ext Γe2 Δ] [hss : Ext Γss Δ] [hkc : Ext Γkc Δ]
    [hx1 : Ext Γx1 Δ] [hx2 : Ext Γx2 Δ] [hpv : Ext Γpv Δ] [hid : Ext Γid Δ] [hsc : Ext Γsec Δ] [hdr : Ext Γdr Δ]
    (ρ : Env (embedCtx Δ)) {L_pk L_bu L_msg L_sec L_key L_rkey : Nat}
    (hsecL : (ρ.get (embedVar (hsc.wk vSecrets))).length ≤ L_sec)
    (hRo : ∀ e ∈ (ρ.get (embedVar (hst.wk st))).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, e.1.length ≤ L_key ∧ DrKeyLe32 e.2)
    (hRoot : ∀ e ∈ (ρ.get (embedVar (hst.wk st))).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      e.1.1.length ≤ L_rkey ∧ e.1.2.length ≤ L_rkey ∧ e.2.1.length ≤ L_rkey ∧ e.2.2.length ≤ L_rkey)
    (hdhRL : (ρ.get (embedVar (hdr.wk vDhR))).length ≤ capG (.inl .x25519) / 9)
    (hc4L : (ρ.get (embedVar (hc4.wk vSpqrCoins))).length ≤ 32)
    (hephL : (ρ.get (embedVar (hx2.wk vEphAPk))).length ≤ capG (.inl .x25519Base) / 9)
    (huIk : (ρ.get (embedVar (hu.wk vUE))).2.1.length ≤ L_pk)
    (hIkB : (ρ.get (embedVar (hbu.wk vBu))).1.length ≤ L_bu)
    (hSpkB : (ρ.get (embedVar (hbu.wk vBu))).2.2.1.length ≤ L_bu)
    (hOpkB : ∀ o, (ρ.get (embedVar (hbu.wk vBu))).2.2.2.2.1 = some o → o.2.length ≤ L_bu)
    (hM0 : (ρ.get (embedVar (ha.wk vM0))).length ≤ L_msg) (hM1 : (ρ.get (embedVar (hb.wk vM1))).length ≤ L_msg) :
    dynX (I := pqAuthPrimIface) (nativeAnsAG pqAuthPrimAnsBridge capG) (pqAuthSiteD w sW (cpaCanonQW B))
      (mapComp tlAuthPrim (cpaSendSlotKB_drT K_ro allowPause idx ns fhst sh noneDone st vBu vM0 vM1 sid
        vUE pp isFresh vSpqrCoins ekASk ephASk ss kemCt ekAPk vEphAPk prov isIdealSend vSecrets vDhR)) ρ ≤
      sendDrX w sW capG B.κq B.capQ B.cQ K_ro L_pk L_rkey L_bu L_msg L_sec := by
  let A_G := nativeAnsAG pqAuthPrimAnsBridge capG; let cQ24 := B.cQ + 24; let S3 := 3 * sW + 6000
  let L_xb := capG (.inl .x25519Base) / 9; let L_x := capG (.inl .x25519) / 9
  let L_cs := capG (.inr .chainKdfSeed) / 9; let L_spS := capG (.inr (.spqrInitSend 32 authMaxWireLen)) / 9
  let M_ro_e := K_ro * (139 * (L_sec / w + 1)) + S3
  let M_root_e := K_ro * (139 * (32 / w + 1) + 139 * (L_x / w + 1)) + 2 * S3
  let L_ck0_e := max 32 L_rkey
  let M_ckdf_e := 2 * S3 + (B.κq * (9 * L_ck0_e + 13) + B.capQ (.inr .chainKdfSeed) + cQ24) +
    (B.κq * (9 * L_ck0_e + 13) + B.capQ (.inr .chainKdfNext) + cQ24)
  let M_spqrS := B.κq * (9 * 32 + 9 * 32 + 14) + B.capQ (.inr (.spqrInitSend 32 authMaxWireLen)) + cQ24
  let M_ad_e := 500 * (L_pk + L_bu + L_xb + L_spS) + 50000
  let L_ad_e := L_pk + L_bu + 2 * L_xb + 2 * L_spS + 20
  dsimp only [sendDrX]; change _ ≤ M_ro_e + (M_root_e + (M_ckdf_e + (M_spqrS + (M_ad_e + sendPlX w sW capG B.κq B.capQ B.cQ L_bu L_msg L_ad_e))))
  set secrets := ρ.get (embedVar (hsc.wk vSecrets)); set dhR := ρ.get (embedVar (hdr.wk vDhR))
  set spqrCoins := ρ.get (embedVar (hc4.wk vSpqrCoins)); set ephAPk := ρ.get (embedVar (hx2.wk vEphAPk))
  set uEV := ρ.get (embedVar (hu.wk vUE)); set buV := ρ.get (embedVar (hbu.wk vBu))
  set m0V := ρ.get (embedVar (ha.wk vM0)); set m1V := ρ.get (embedVar (hb.wk vM1))
  dsimp only [cpaSendSlotKB_drT]
  refine mbind_le (w := w) (sW := sW) _ _ _ (M₁ := M_ro_e) ?_ fun drOut hdrOut => ?_
  · refine mite_zero _ _ _ _ rfl (fun _ => (msample_ret_le .drKey96 _ _ rfl).trans (by dsimp only [M_ro_e, S3]; omega)) fun _ => ?_
    refine le_trans (b := K_ro * (139 * (L_sec / w + 1)) + 3 * sW + 6000) ?_ (by dsimp only [M_ro_e, S3]; omega)
    exact hkdfRoC_dynX_le B K_ro (L_sec := L_sec) _ _ _ rfl hsecL
  have hdr_le32 : DrKeyLe32 drOut.1 :=
    mgsupp_ite _ _ _ hdrOut
      (fun _ ht => by obtain ⟨dk, hdk, hp⟩ := mgsupp_bind _ _ _ ht; obtain rfl := mgsupp_ret _ _ hp; exact (gsupp_mapSamp_drKey96_prim A_G _ hdk).toLe32)
      (fun _ hf => (hkdfRoC_gsupp hf hsecL hRo).1)
  set drKeyV := drOut.1; set roC'V := drOut.2
  refine mlet_set_zero _ _ _ drKeyV rfl rfl <| mlet_set_zero _ _ _ roC'V rfl rfl ?_
  refine mbind_le (w := w) (sW := sW) _ _ _ (M₁ := M_root_e) ?_ fun rkOut hrkOut => ?_
  · refine mite_zero _ _ _ _ rfl (fun _ => (msample2_b32_ret_le _ _ rfl).trans (by dsimp only [M_root_e, S3]; omega)) fun _ => ?_
    refine le_trans (b := K_ro * (139 * (32 / w + 1) + 139 * (L_x / w + 1)) + 6 * sW + 12000) ?_ (by dsimp only [M_root_e, S3]; omega)
    exact rootRoC_dynX_le B K_ro (L_rk := 32) (L_dh := L_x) _ _ _ _ rfl rfl hdr_le32.1 hdhRL
  have hck0_len : rkOut.1.2.length ≤ L_ck0_e :=
    mgsupp_ite _ _ _ hrkOut
      (fun _ ht => by
        obtain ⟨_, _, h1⟩ := mgsupp_bind _ _ _ ht; obtain ⟨c1, hc1, hp⟩ := mgsupp_bind _ _ _ h1
        have heq : rkOut.1.2 = c1 := by rw [mgsupp_ret _ _ hp]; rfl
        have := gsupp_mapSamp_bytes32_prim A_G _ hc1; rw [heq]; dsimp only [L_ck0_e]; omega)
      (fun _ hf => (rootRoC_gsupp hf hdr_le32.1 hdhRL hRoot).2.1)
  set rk1V := rkOut.1.1; set ck1_0V := rkOut.1.2; set rootC'V := rkOut.2
  refine mlet_set_zero _ _ _ rk1V rfl rfl <| mlet_set_zero _ _ _ ck1_0V rfl rfl <| mlet_set_zero _ _ _ rootC'V rfl rfl ?_
  refine mbind_le (w := w) (sW := sW) _ _ _ (M₁ := M_ckdf_e) ?_ fun mkc hmkc => ?_
  · refine mite_zero _ _ _ _ rfl (fun _ => (msample2_b32_ret_le _ _ rfl).trans (by dsimp only [M_ckdf_e, S3]; omega)) fun _ => ?_
    refine le_trans (b := (B.κq * (9 * L_ck0_e + 13) + B.capQ (.inr .chainKdfSeed) + cQ24) +
      ((B.κq * (9 * L_ck0_e + 13) + B.capQ (.inr .chainKdfNext) + cQ24) + 0)) ?_ (by dsimp only [M_ckdf_e]; omega)
    exact mchainKdf_pair_le B (L := L_ck0_e) _ _ _ rfl rfl hck0_len fun _ => hck0_len
  have hms_len : mkc.1.length ≤ max 32 L_cs :=
    mgsupp_ite _ _ _ hmkc
      (fun _ ht => by
        obtain ⟨ms, hms, h1⟩ := mgsupp_bind _ _ _ ht; obtain ⟨_, _, hp⟩ := mgsupp_bind _ _ _ h1
        have heq : mkc.1 = ms := by rw [mgsupp_ret _ _ hp]; rfl
        have := gsupp_mapSamp_bytes32_prim A_G _ hms; rw [heq]; omega)
      (fun _ hf => by
        obtain ⟨ms, hms, h1⟩ := mgsupp_bind _ _ _ hf; obtain ⟨_, _, hp⟩ := mgsupp_bind _ _ _ h1
        have heq : mkc.1 = ms := by rw [mgsupp_ret _ _ hp]; rfl
        have := mgsupp_chainKdfSeed_len_le _ _ hms; rw [heq]; dsimp only [L_cs]; omega)
  set mkSeedV := mkc.1; set ck1_1V := mkc.2
  refine mlet_set_zero _ _ _ mkSeedV rfl rfl <| mlet_set_zero _ _ _ ck1_1V rfl rfl ?_
  refine mbind_le (w := w) (sW := sW) _ _ _ (M₁ := M_spqrS) ?_ fun sp? hsp? => ?_
  · exact mquery_spqrInitSend_zero B 32 authMaxWireLen (L₁ := 32) (L₂ := 32) _ _ rfl hdr_le32.2.2 hc4L
  refine mcaseOpt_zero _ _ _ _ rfl (fun _ => mret_zero _ _ rfl) fun sp hsp => ?_
  obtain ⟨hsalt_len, hpqMsg_len⟩ := mgsupp_spqrInitSend_len_le 32 authMaxWireLen _ _ hsp?
    (show sp? = some (sp.1, sp.2.1, sp.2.2) by rw [← hsp]; rfl)
  set spqrSalt?V := sp.2.1; set pqMsgV := sp.2.2
  refine mlet_set_zero _ _ _ spqrSalt?V rfl rfl <| mlet_set_zero _ _ _ pqMsgV rfl rfl ?_
  refine mlet_le_eq (w := w) (sW := sW) _ _ _ (M₀ := M_ad_e) ?_ fun ad had_eq => ?_
  · refine le_trans ?_ (Nat.add_le_add_right (Nat.mul_le_mul_left 500
      (show uEV.2.1.length + buV.1.length + ephAPk.length + pqMsgV.length ≤ L_pk + L_bu + L_xb + L_spS by omega)) 50000)
    exact exprWork_firstMsgADE_le hw _ _ _ _ _ rfl rfl rfl rfl
  have had_len : ad.length ≤ L_ad_e := by
    rw [had_eq]; exact (firstMsgADE_len_le _ _ _ _ _).trans (by change uEV.2.1.length + buV.1.length + 2 * ephAPk.length + 2 * pqMsgV.length + 20 ≤ L_ad_e; omega)
  refine mlet_eq_zero _ _ _ rfl fun pl hpl_eq => ?_
  have hpl_bu : pl.2.2.2.1 = buV := by rw [hpl_eq]; rfl
  have hpl_m : pl.2.2.2.2.1 = (m0V, m1V) := by rw [hpl_eq]; rfl
  refine cpaSendSlotKB_plT_dynX_le B hw allowPause _ _ _ _ _ _ _ _ _ _ _ _ _ (L_bu := L_bu) (L_msg := L_msg) (L_ad := L_ad_e)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact hM0
  · exact hM1
  · exact had_len
  · exact hms_len
  · exact hsalt_len
  · change pl.2.2.2.1.1.length ≤ L_bu; rw [hpl_bu]; exact hIkB
  · change pl.2.2.2.1.2.2.1.length ≤ L_bu; rw [hpl_bu]; exact hSpkB
  · intro o ho; change pl.2.2.2.1.2.2.2.2.1 = some o at ho; rw [hpl_bu] at ho; exact hOpkB o ho
  · change min pl.2.2.2.2.1.1.length pl.2.2.2.2.1.2.length ≤ L_msg; rw [hpl_m]; exact (Nat.min_le_left _ _).trans hM0

/-- `cpaSendSlotKB` tail from the `kemEncaps` bind through binding `dhR`. -/
private def cpaSendSlotKB_keT (S : Setup) (K_on K_ro : Nat) (allowPause : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₅ Γnd Γst Γbu Γa Γb Γsid Γu Γpp Γf Γe1 Γkc Γe2 Γc4 Δ : List (Ty pqSig)}
    (idx : Var Γ₁ .nat) (ns : Var Γ₂ .nat) (fhst : Var Γ₃ authHybridStateFixedTy) (sh : Var Γ₅ idealShadowTy)
    (noneDone : Var Γnd cpaSlotSendResTy) (st : Var Γst authStateTy) (bu : Var Γbu preKeyBundleTy)
    (m0 : Var Γa (LB authMaxMsgLen)) (m1 : Var Γb (LB authMaxMsgLen)) (sid : Var Γsid sessionIdTy)
    (uE : Var Γu principalEntryTy) (pp : Var Γpp (.opt (.prod .nat principalEntryTy))) (isFresh : Var Γf .bool)
    (ekASk : Var Γe1 (LB 32)) (kemCoins : Var Γkc (LB 32)) (ephASk : Var Γe2 (LB 32)) (spqrCoins : Var Γc4 (LB 32))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₅ Δ] [Ext Γnd Δ] [Ext Γst Δ] [Ext Γbu Δ] [Ext Γa Δ] [Ext Γb Δ]
    [Ext Γsid Δ] [Ext Γu Δ] [Ext Γpp Δ] [Ext Γf Δ] [Ext Γe1 Δ] [Ext Γkc Δ] [Ext Γe2 Δ] [Ext Γc4 Δ] :
    Comp pqxdhOps pqPrimIface Δ (.prod cpaSlotSendResTy idealShadowTy) :=
  bindV (queryPrim .kemEncaps (.pair (pkbPqspkB (v bu)) (v kemCoins))) fun enc? =>
  caseOptV (v enc?) (.ret (.pair (v noneDone) (v sh))) fun sc =>
  letV (.fst (v sc)) fun ss => letV (.snd (v sc)) fun kemCt =>
  bindV (queryPrim .x25519Base (v ekASk)) fun ekAPk =>
  bindV (checkBundleProvenanceExactHC S K_on st bu) fun prov =>
  bindV (spkHonIdealFromPeerHC S K_on st pp bu) fun spkHonIdeal =>
  letV (boolOr (v isFresh) (.and (.and (isSomeE (v pp)) (v spkHonIdeal)) (.snd (.snd (v prov))))) fun isIdealSend =>
  bindV (queryPrim .x25519 (.pair (peSecIKA0 (v uE)) (pkbSpkB (v bu)))) fun dh1 =>
  bindV (queryPrim .x25519 (.pair (v ekASk) (pkbIkB (v bu)))) fun dh2 =>
  bindV (queryPrim .x25519 (.pair (v ekASk) (pkbSpkB (v bu)))) fun dh3 =>
  bindV (queryPrim .x25519 (.pair (v ekASk) (getDBytes (optSnd (pkbOpkB? (v bu)))))) fun dh4Raw =>
  letV (eCaseOpt (pkbOpkB? (v bu)) .none fun _ => .some (v dh4Raw)) fun dh4? =>
  letV (buildSecretsE (v dh1) (v dh2) (v dh3) (v dh4?) (v ss)) fun secrets =>
  bindV (queryPrim .x25519Base (v ephASk)) fun ephAPk =>
  bindV (queryPrim .x25519 (.pair (v ephASk) (pkbSpkB (v bu)))) fun dhR =>
  cpaSendSlotKB_drT K_ro allowPause idx ns fhst sh noneDone st bu m0 m1 sid uE pp isFresh spqrCoins
    ekASk ephASk ss kemCt ekAPk ephAPk prov isIdealSend secrets dhR

attribute [local irreducible] cpaSendSlotKB_plT cpaSendSlotKB_drT in
private theorem cpaSendSlotKB_keT_dynX_le (hw : 64 ≤ w) (S : Setup) (K_on K_ro : Nat) (allowPause : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₅ Γnd Γst Γbu Γa Γb Γsid Γu Γpp Γf Γe1 Γkc Γe2 Γc4 Δ : List (Ty pqSig)}
    (idx : Var Γ₁ .nat) (ns : Var Γ₂ .nat) (fhst : Var Γ₃ authHybridStateFixedTy) (sh : Var Γ₅ idealShadowTy)
    (noneDone : Var Γnd cpaSlotSendResTy) (st : Var Γst authStateTy) (vBu : Var Γbu preKeyBundleTy)
    (vM0 : Var Γa (LB authMaxMsgLen)) (vM1 : Var Γb (LB authMaxMsgLen)) (sid : Var Γsid sessionIdTy)
    (vUE : Var Γu principalEntryTy) (pp : Var Γpp (.opt (.prod .nat principalEntryTy))) (isFresh : Var Γf .bool)
    (vEkASk : Var Γe1 (LB 32)) (vKemCoins : Var Γkc (LB 32)) (vEphASk : Var Γe2 (LB 32)) (vSpqrCoins : Var Γc4 (LB 32))
    [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] [h₃ : Ext Γ₃ Δ] [h₅ : Ext Γ₅ Δ] [hnd : Ext Γnd Δ] [hst : Ext Γst Δ]
    [hbu : Ext Γbu Δ] [ha : Ext Γa Δ] [hb : Ext Γb Δ] [hsid : Ext Γsid Δ] [hu : Ext Γu Δ] [hpp : Ext Γpp Δ]
    [hf : Ext Γf Δ] [he1 : Ext Γe1 Δ] [hkc : Ext Γkc Δ] [he2 : Ext Γe2 Δ] [hc4 : Ext Γc4 Δ]
    (ρ : Env (embedCtx Δ)) {L_pk L_kem L_key L_rkey L_bu L_msg : Nat}
    (hRo : ∀ e ∈ (ρ.get (embedVar (hst.wk st))).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, e.1.length ≤ L_key ∧ DrKeyLe32 e.2)
    (hRoot : ∀ e ∈ (ρ.get (embedVar (hst.wk st))).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      e.1.1.length ≤ L_rkey ∧ e.1.2.length ≤ L_rkey ∧ e.2.1.length ≤ L_rkey ∧ e.2.2.length ≤ L_rkey)
    (hPrin2 : ∀ e ∈ (ρ.get (embedVar (hst.wk st))).2.2.1, e.2.2.1.length ≤ L_pk)
    (hSpk1 : ∀ e ∈ (ρ.get (embedVar (hst.wk st))).2.2.2.1, e.2.2.1.length ≤ L_pk)
    (hSpk12 : ∀ e ∈ (ρ.get (embedVar (hst.wk st))).2.2.2.1, e.2.2.1.length ≤ L_pk ∧ e.2.2.2.2.2.1.length ≤ L_kem)
    (hOpk1 : ∀ e ∈ (ρ.get (embedVar (hst.wk st))).2.2.2.2.1, e.2.2.1.length ≤ L_pk)
    (hu_sk0 : (ρ.get (embedVar (hu.wk vUE))).1.length ≤ L_pk) (huIk : (ρ.get (embedVar (hu.wk vUE))).2.1.length ≤ L_pk)
    (hIkB : (ρ.get (embedVar (hbu.wk vBu))).1.length ≤ L_bu) (hSpkB : (ρ.get (embedVar (hbu.wk vBu))).2.2.1.length ≤ L_bu)
    (hOpkB : ∀ o, (ρ.get (embedVar (hbu.wk vBu))).2.2.2.2.1 = some o → o.2.length ≤ L_bu)
    (hPqB : (ρ.get (embedVar (hbu.wk vBu))).2.2.2.2.2.2.1.length ≤ L_bu)
    (hekASk_len : (ρ.get (embedVar (he1.wk vEkASk))).length ≤ 32)
    (hkemCoins_len : (ρ.get (embedVar (hkc.wk vKemCoins))).length ≤ 32)
    (hephASk_len : (ρ.get (embedVar (he2.wk vEphASk))).length ≤ 32)
    (hc4L : (ρ.get (embedVar (hc4.wk vSpqrCoins))).length ≤ 32)
    (hM0 : (ρ.get (embedVar (ha.wk vM0))).length ≤ L_msg) (hM1 : (ρ.get (embedVar (hb.wk vM1))).length ≤ L_msg) :
    dynX (I := pqAuthPrimIface) (nativeAnsAG pqAuthPrimAnsBridge capG) (pqAuthSiteD w sW (cpaCanonQW B))
      (mapComp tlAuthPrim (cpaSendSlotKB_keT S K_on K_ro allowPause idx ns fhst sh noneDone st vBu vM0 vM1
        sid vUE pp isFresh vEkASk vKemCoins vEphASk vSpqrCoins)) ρ ≤
      sendKeX w sW capG B.κq B.capQ B.cQ K_on K_ro L_pk L_kem L_rkey L_bu L_msg := by
  let cQ24 := B.cQ + 24; let L_p8 := capG (.inl .pow8) / 9; let L_x := capG (.inl .x25519) / 9
  let L_ke := capG (.inl .kemEncaps) / 9; let Q_p8_bu := B.κq * (9 * L_bu + 11) + B.capQ (.inl .pow8) + cQ24
  let Q_p8_iter := B.κq * (9 * L_pk + 11) + B.capQ (.inl .pow8) + cQ24 + 139 * (L_p8 / w + 1)
  let M_xb32 := B.κq * (9 * 32 + 11) + B.capQ (.inl .x25519Base) + cQ24
  let M_dh32 := B.κq * (9 * 32 + 9 * L_bu + 12) + B.capQ (.inl .x25519) + cQ24
  let M_kemE := B.κq * (9 * L_bu + 9 * 32 + 12) + B.capQ (.inl .kemEncaps) + cQ24
  let M_prov := 2 * Q_p8_bu + 2 * (K_on * Q_p8_iter) + K_on * (139 * (L_pk / w + 1) + 139 * (L_kem / w + 1))
  let M_spkH := Q_p8_bu + K_on * (Q_p8_iter + 139 * (L_pk / w + 1))
  let M_dh1 := B.κq * (9 * L_pk + 9 * L_bu + 12) + B.capQ (.inl .x25519) + cQ24
  let L_sec_e := 32 + 4 * L_x + L_ke; let M_sec_e := 190 * (4 * L_x + L_ke) + 20000
  dsimp only [sendKeX]
  change _ ≤ M_kemE + (M_xb32 + (M_prov + (M_spkH + (M_dh1 + (M_dh32 + (M_dh32 + ((5000 + M_dh32) +
    (M_sec_e + (M_xb32 + (M_dh32 + sendDrX w sW capG B.κq B.capQ B.cQ K_ro L_pk L_rkey L_bu L_msg L_sec_e))))))))))
  set buV := ρ.get (embedVar (hbu.wk vBu)); set ekASk := ρ.get (embedVar (he1.wk vEkASk))
  set kemCoins := ρ.get (embedVar (hkc.wk vKemCoins)); set ephASk := ρ.get (embedVar (he2.wk vEphASk))
  dsimp only [cpaSendSlotKB_keT]
  refine mbind_le (w := w) (sW := sW) _ _ _ (M₁ := M_kemE) ?_ fun enc? henc? => ?_
  · exact mquery_kemEncaps_zero B (L₁ := L_bu) (L₂ := 32) _ _ rfl hPqB hkemCoins_len
  refine mcaseOpt_zero _ _ _ _ rfl (fun _ => mret_zero _ _ rfl) fun sc hsc => ?_
  obtain ⟨hss_len, _⟩ := mgsupp_kemEncaps_len_le _ _ henc? (by rw [← hsc]; rfl)
  set ssV := sc.1; set kemCtV := sc.2
  refine mlet_set_zero _ _ _ ssV rfl rfl <| mlet_set_zero _ _ _ kemCtV rfl rfl ?_
  refine mbind_le (w := w) (sW := sW) _ _ _ (M₁ := M_xb32) ?_ fun _ _ => ?_
  · exact mquery_x25519Base_zero B (L := 32) _ _ rfl hekASk_len
  refine mbind_le (w := w) (sW := sW) _ _ _ (M₁ := M_prov) ?_ fun _ _ => ?_
  · refine le_trans (b := 2 * Q_p8_bu + 2 * (min K_on S.N_dh * Q_p8_iter) + K_on * (139 * (L_pk / w + 1) + 139 * (L_kem / w + 1))) ?_
      (by have := Nat.mul_le_mul_right Q_p8_iter (Nat.min_le_left K_on S.N_dh); dsimp only [M_prov]; omega)
    exact checkBundleProvenanceExactHC_dynX_le B S K_on (L_bu := L_bu) (L_pk := L_pk) (L_kem := L_kem) _ _ _ hIkB hOpkB hPrin2 hSpk12 hOpk1
  refine mbind_le (w := w) (sW := sW) _ _ _ (M₁ := M_spkH) ?_ fun _ _ => ?_
  · refine le_trans (b := Q_p8_bu + min K_on S.N_dh * (Q_p8_iter + 139 * (L_pk / w + 1))) ?_
      (by have := Nat.mul_le_mul_right (Q_p8_iter + 139 * (L_pk / w + 1)) (Nat.min_le_left K_on S.N_dh); dsimp only [M_spkH]; omega)
    exact spkHonIdealFromPeerHC_dynX_le B S K_on (L_bu := L_bu) (L_pk := L_pk) _ _ _ _ hSpkB hSpk1
  refine mlet_zero _ _ _ rfl fun _ => ?_
  refine mbind_le (w := w) (sW := sW) _ _ _ (M₁ := M_dh1) ?_ fun dh1 hdh1 => ?_
  · exact mquery_x25519_zero B (L₁ := L_pk) (L₂ := L_bu) _ _ rfl hu_sk0 hSpkB
  have hdh1_len : dh1.length ≤ L_x := mgsupp_x25519_len_le _ _ hdh1
  refine mbind_le (w := w) (sW := sW) _ _ _ (M₁ := M_dh32) ?_ fun dh2 hdh2 => ?_
  · exact mquery_x25519_zero B (L₁ := 32) (L₂ := L_bu) _ _ rfl hekASk_len hIkB
  have hdh2_len : dh2.length ≤ L_x := mgsupp_x25519_len_le _ _ hdh2
  refine mbind_le (w := w) (sW := sW) _ _ _ (M₁ := M_dh32) ?_ fun dh3 hdh3 => ?_
  · exact mquery_x25519_zero B (L₁ := 32) (L₂ := L_bu) _ _ rfl hekASk_len hSpkB
  have hdh3_len : dh3.length ≤ L_x := mgsupp_x25519_len_le _ _ hdh3
  refine mbind_le (w := w) (sW := sW) _ _ _ (M₁ := 5000 + M_dh32) ?_ fun dh4Raw hdh4Raw => ?_
  · exact mquery_x25519_le B _ _ (Me := 5000) (L₁ := 32) (L₂ := L_bu)
      (exprWork_pair_zero_left _ _ _ rfl (exprWork_getDBytes32_zero_le hw _ _ rfl)) hekASk_len (getDBytes32_len_le _ _ hOpkB)
  have hdh4Raw_len : dh4Raw.length ≤ L_x := mgsupp_x25519_len_le _ _ hdh4Raw
  set dh4?V : Option Bytes := Option.elim buV.2.2.2.2.1 none fun _ => some dh4Raw
  have hdh4?_len : Option.elim dh4?V 0 List.length ≤ L_x := by dsimp only [dh4?V]; rcases buV.2.2.2.2.1 <;> simp [hdh4Raw_len]
  refine mlet_set_zero _ _ _ dh4?V (by rw [eCaseOpt_const_some_ext_eval]; rfl) rfl ?_
  refine mlet_le_eq (w := w) (sW := sW) _ _ _ (M₀ := M_sec_e) ?_ fun secrets hsec_eq => ?_
  · refine le_trans ?_ (Nat.add_le_add_right (Nat.mul_le_mul_left 190
      (show dh1.length + dh2.length + dh3.length + Option.elim dh4?V 0 List.length + ssV.length ≤ 4 * L_x + L_ke by omega)) 20000)
    exact exprWork_buildSecretsE_le hw _ _ _ _ _ _ rfl rfl rfl rfl rfl
  have hsec_len : secrets.length ≤ L_sec_e := by
    rw [hsec_eq, buildSecretsE_len_le]; change 32 + dh1.length + dh2.length + dh3.length + Option.elim dh4?V 0 List.length + ssV.length ≤ L_sec_e; omega
  refine mbind_le (w := w) (sW := sW) _ _ _ (M₁ := M_xb32) ?_ fun ephAPk hephAPk => ?_
  · exact mquery_x25519Base_zero B (L := 32) _ _ rfl hephASk_len
  have hephAPk_len : ephAPk.length ≤ capG (.inl .x25519Base) / 9 := mgsupp_x25519Base_len_le _ _ hephAPk
  refine mbind_le (w := w) (sW := sW) _ _ _ (M₁ := M_dh32) ?_ fun dhR hdhR => ?_
  · exact mquery_x25519_zero B (L₁ := 32) (L₂ := L_bu) _ _ rfl hephASk_len hSpkB
  have hdhR_len : dhR.length ≤ L_x := mgsupp_x25519_len_le _ _ hdhR
  refine cpaSendSlotKB_drT_dynX_le B hw K_ro allowPause _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (L_pk := L_pk) (L_bu := L_bu) (L_msg := L_msg) (L_sec := L_sec_e) (L_key := L_key) (L_rkey := L_rkey)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact hsec_len
  · exact hRo
  · exact hRoot
  · exact hdhR_len
  · exact hc4L
  · exact hephAPk_len
  · exact huIk
  · exact hIkB
  · exact hSpkB
  · exact hOpkB
  · exact hM0
  · exact hM1

private theorem cpaSendSlotKB_eq (S : Setup) (K_on K_ro : Nat) (opk allowPause : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List (Ty pqSig)}
    (idx : Var Γ₁ .nat) (ns : Var Γ₂ .nat)
    (fhst : Var Γ₃ authHybridStateFixedTy) (x : Var Γ₄ sendQTy) (sh : Var Γ₅ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] :
    cpaSendSlotKB S K_on K_ro opk allowPause idx ns fhst x sh =
      (letV (.inl (.pair aNone (.pair (v ns) (v fhst))) : Expr pqxdhOps Δ cpaSlotSendResTy) fun noneDone =>
      .ite (sendGuardE opk (v x)) (.ret (.pair (v noneDone) (v sh))) <|
      letV (ahsfHybrid (v fhst)) fun hst =>
      letV (ahsBase (v hst)) fun st =>
      letV (.fst (.snd (.snd (v x)))) fun bu =>
      letV (.fst (.snd (.snd (.snd (v x))))) fun m0 =>
      letV (.snd (.snd (.snd (.snd (v x))))) fun m1 =>
      letV (if opk then .inl (.pair (.fst (v x)) (.fst (.snd (v x))))
        else .inr (.inl (.pair (.fst (v x)) (.fst (.snd (v x)))))) fun sid =>
      .ite (.not (natEq (bytesLen authMaxMsgLen (v m0)) (bytesLen authMaxMsgLen (v m1)))) (.ret (.pair (v noneDone) (v sh))) <|
      .ite (eAny K_on (asUsedSendSessions (v st)) fun e => sidEq (v e) (v sid)) (.ret (.pair (v noneDone) (v sh))) <|
      caseOptV (eFind K_on (asPrincipals (v st)) fun e => natEq (.fst (v e)) (.fst (v x)))
        (.ret (.pair (v noneDone) (v sh))) fun uPair =>
      letV (.snd (v uPair)) fun uE =>
      bindV (findHonestHC S K_on st (pkbIkB (v bu))) fun pp =>
      letV (eCaseOpt (v pp) (.bool false) fun p => .not (peCorrupted (.snd (v p)))) fun isFresh =>
      .ite (.and (.not (v isFresh)) (.not (bytesBeq authMaxMsgLen (v m0) (v m1))))
        (.ret (.pair (v noneDone) (v sh))) <|
      bindV (koskBundleOkHC S K_on st bu) fun koskOk =>
      .ite (.not (v koskOk)) (.ret (.pair (v noneDone) (v sh))) <|
      bindV (samplePrim .bytes32) fun ekASk =>
      bindV (samplePrim .bytes32) fun kemCoins =>
      bindV (samplePrim .bytes32) fun ephASk =>
      bindV (samplePrim .bytes32) fun spqrCoins =>
      letV (eCaseOpt (v pp) (pkbIkB (v bu)) fun p => peIkSignPk (.snd (v p))) fun sigPkB =>
      bindV (queryPrim (.sigVerify 33)
          (.pair (v sigPkB) (.pair (encEC (pkbSpkB (v bu))) (pkbSpkSig (v bu))))) fun v1 =>
      bindV (queryPrim (.sigVerify 1569)
          (.pair (v sigPkB) (.pair (encKEM (pkbPqspkB (v bu))) (pkbPqspkSig (v bu))))) fun v2 =>
      .ite (.not (.and (v v1) (v v2))) (.ret (.pair (v noneDone) (v sh))) <|
      cpaSendSlotKB_keT S K_on K_ro allowPause idx ns fhst sh noneDone st bu m0 m1 sid uE pp isFresh
        ekASk kemCoins ephASk spqrCoins) := rfl

attribute [local irreducible] cpaSendSlotKB_plT cpaSendSlotKB_drT cpaSendSlotKB_keT in
theorem cpaSendSlotKB_dynX_le (hw : 64 ≤ w) (S : Setup) (K_on K_ro : Nat) (opk allowPause : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List (Ty pqSig)}
    [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] [h₃ : Ext Γ₃ Δ] [h₄ : Ext Γ₄ Δ] [h₅ : Ext Γ₅ Δ]
    (idx : Var Γ₁ .nat) (ns : Var Γ₂ .nat) (fhst : Var Γ₃ authHybridStateFixedTy)
    (x : Var Γ₄ sendQTy) (sh : Var Γ₅ idealShadowTy)
    (ρ : Env (embedCtx Δ)) {L_pk L_kem L_key L_rkey L_bu L_msg : Nat}
    (hSt : CpaStateBnd L_pk L_kem L_key L_rkey (ρ.get (embedVar (h₃.wk fhst))) (ρ.get (embedVar (h₅.wk sh))))
    (hIkB : (ρ.get (embedVar (h₄.wk x))).2.2.1.1.length ≤ L_bu)
    (hSpkB : (ρ.get (embedVar (h₄.wk x))).2.2.1.2.2.1.length ≤ L_bu)
    (hSpkSig : (ρ.get (embedVar (h₄.wk x))).2.2.1.2.2.2.1.length ≤ L_bu)
    (hOpkB : ∀ o, (ρ.get (embedVar (h₄.wk x))).2.2.1.2.2.2.2.1 = some o → o.2.length ≤ L_bu)
    (hPqB : (ρ.get (embedVar (h₄.wk x))).2.2.1.2.2.2.2.2.2.1.length ≤ L_bu)
    (hPqSig : (ρ.get (embedVar (h₄.wk x))).2.2.1.2.2.2.2.2.2.2.length ≤ L_bu)
    (hM0 : (ρ.get (embedVar (h₄.wk x))).2.2.2.1.length ≤ L_msg)
    (hM1 : (ρ.get (embedVar (h₄.wk x))).2.2.2.2.length ≤ L_msg) :
    dynX (I := pqAuthPrimIface) (nativeAnsAG pqAuthPrimAnsBridge capG) (pqAuthSiteD w sW (cpaCanonQW B))
      (mapComp tlAuthPrim (cpaSendSlotKB S K_on K_ro opk allowPause idx ns fhst x sh)) ρ ≤
      cpaSendSlotX w sW capG B.κq B.capQ B.cQ K_on K_ro L_pk L_kem L_rkey L_bu L_msg := by
  let A_G := nativeAnsAG pqAuthPrimAnsBridge capG; let cQ24 := B.cQ + 24; let S3 := 3 * sW + 6000
  let L_p8 := capG (.inl .pow8) / 9; let Q_p8_bu := B.κq * (9 * L_bu + 11) + B.capQ (.inl .pow8) + cQ24
  let Q_p8_iter := B.κq * (9 * L_pk + 11) + B.capQ (.inl .pow8) + cQ24 + 139 * (L_p8 / w + 1)
  let M_fh := Q_p8_bu + K_on * Q_p8_iter
  let M_kosk := 6 * Q_p8_bu + 3 * (K_on * Q_p8_iter) + 3 * (K_on * (139 * (L_p8 / w + 1)))
  let L_sigPk := max L_pk L_bu
  let M_sv1 := 38 * L_bu + 104 + (B.κq * (9 * L_sigPk + 9 * (L_bu + 1) + 9 * L_bu + 13) + B.capQ (.inl (.sigVerify 33)) + cQ24)
  let M_sv2 := 38 * L_bu + 104 + (B.κq * (9 * L_sigPk + 9 * (L_bu + 1) + 9 * L_bu + 13) + B.capQ (.inl (.sigVerify 1569)) + cQ24)
  let fhstV := ρ.get (embedVar (h₃.wk fhst)); let xV := ρ.get (embedVar (h₄.wk x))
  set stV := fhstV.1.1; set buV := xV.2.2.1; set m0V := xV.2.2.2.1; set m1V := xV.2.2.2.2
  rw [cpaSendSlotKB_eq]
  refine le_trans ?_ (cpaSendSlotX_ge_chain w sW capG B.κq B.capQ B.cQ K_on K_ro L_pk L_kem L_rkey L_bu L_msg)
  refine mlet_zero _ _ ρ rfl fun _ => mite_zero _ _ _ _ (zeroWorkB_sendGuardE opk _ rfl) (fun _ => mret_zero _ _ rfl) fun _ => ?_
  refine mlet_set_zero _ _ _ fhstV.1 rfl rfl <| mlet_set_zero _ _ _ stV rfl rfl <| mlet_set_zero _ _ _ buV rfl rfl <|
    mlet_set_zero _ _ _ m0V rfl rfl <| mlet_set_zero _ _ _ m1V rfl rfl <|
    mlet_zero _ _ _ (zeroWorkB_sendSidE opk _ rfl) fun _ => ?_
  refine mite_le _ _ _ _ (Mb := 10000) (exprWork_le_of_constWorkCount hw _ (c := 2) rfl _) (fun _ => mret_zero _ _ rfl) fun _ => ?_
  refine mite_zero _ _ _ _ rfl (fun _ => mret_zero _ _ rfl) fun _ => ?_
  refine mcaseOpt_zero _ _ _ _ rfl (fun _ => mret_zero _ _ rfl) fun uPair huPair => ?_
  obtain ⟨hu_sk0, hu_ikA, _, _⟩ := hSt.prin_ok uPair (eFind_mem_of_some' K_on stV.2.2.1 _ huPair)
  refine mlet_set_zero _ _ _ uPair.2 rfl rfl ?_
  have hPrin2 : ∀ e ∈ stV.2.2.1, e.2.2.1.length ≤ L_pk := fun e he => (hSt.prin_ok e he).2.1
  have hSpk1 : ∀ e ∈ stV.2.2.2.1, e.2.2.1.length ≤ L_pk := fun e he => (hSt.spk_ok e he).2.1
  have hSpk12 : ∀ e ∈ stV.2.2.2.1, e.2.2.1.length ≤ L_pk ∧ e.2.2.2.2.2.1.length ≤ L_kem :=
    fun e he => ⟨(hSt.spk_ok e he).2.1, (hSt.spk_ok e he).2.2.2⟩
  have hOpk1 : ∀ e ∈ stV.2.2.2.2.1, e.2.2.1.length ≤ L_pk := fun e he => (hSt.opk_ok e he).2
  refine mbind_le (w := w) (sW := sW) _ _ _ (M₁ := M_fh) ?_ fun pp hpp => ?_
  · refine le_trans ?_ (Nat.add_le_add_left (Nat.mul_le_mul_right Q_p8_iter (Nat.min_le_left K_on S.N_dh)) Q_p8_bu)
    exact findHonestHC_dynX_le B S K_on _ _ _ rfl hIkB hPrin2
  have hpp_ok : ∀ p, pp = some p → p.2.2.2.2.1.length ≤ L_pk := fun p hp => by
    subst hp; exact (hSt.prin_ok p (findHonestHC_gsupp_mem S K_on _ _ _ hpp)).2.2.2
  refine mlet_zero _ _ _ rfl fun _ => ?_
  refine mite_le _ _ _ _ (Mb := 139 * (L_msg / w + 1))
    (exprWork_and_zero_left _ _ _ rfl (exprWork_not_le _ _ (exprWork_bytesBeq_zero_le authMaxMsgLen _ _ _ rfl rfl ((Nat.min_le_left _ _).trans hM0))))
    (fun _ => mret_zero _ _ rfl) fun _ => ?_
  refine mbind_le (w := w) (sW := sW) _ _ _ (M₁ := M_kosk) ?_ fun _ _ => ?_
  · refine le_trans ?_ (show 6 * Q_p8_bu + 3 * (min K_on S.N_dh * Q_p8_iter) + 3 * (K_on * (139 * (L_p8 / w + 1))) ≤ M_kosk by
      have := Nat.mul_le_mul_right Q_p8_iter (Nat.min_le_left K_on S.N_dh); dsimp only [M_kosk]; omega)
    exact koskBundleOkHC_dynX_le B S K_on _ _ _ hIkB hSpkB hOpkB hPrin2 hSpk1 hOpk1
  refine mite_zero _ _ _ _ rfl (fun _ => mret_zero _ _ rfl) fun _ => ?_
  refine mbind_le (w := w) (sW := sW) _ _ _ (M₁ := S3) (dynX_samplePrim_le A_G (cpaCanonQW B) .bytes32 _) fun ekASk hekASk => ?_
  refine mbind_le (w := w) (sW := sW) _ _ _ (M₁ := S3) (dynX_samplePrim_le A_G (cpaCanonQW B) .bytes32 _) fun kemCoins hkemCoins => ?_
  refine mbind_le (w := w) (sW := sW) _ _ _ (M₁ := S3) (dynX_samplePrim_le A_G (cpaCanonQW B) .bytes32 _) fun ephASk hephASk => ?_
  refine mbind_le (w := w) (sW := sW) _ _ _ (M₁ := S3) (dynX_samplePrim_le A_G (cpaCanonQW B) .bytes32 _) fun spqrCoins hspqrCoins => ?_
  set sigPkBV : Bytes := Option.elim pp buV.1 fun p => p.2.2.2.2.1
  have hsigPk_len : sigPkBV.length ≤ max L_pk L_bu := by
    dsimp only [sigPkBV]; rcases hp : pp with _ | p
    · exact hIkB.trans (Nat.le_max_right _ _)
    · exact (hpp_ok p hp).trans (Nat.le_max_left _ _)
  refine mlet_set_zero _ _ _ sigPkBV (by rcases pp <;> rfl) rfl ?_
  refine mbind_le (w := w) (sW := sW) _ _ _ (M₁ := M_sv1)
    (msigVerify_cons_le B SignalPqxdh.TAG_EC_DJB 32 33 _ _ _ _ rfl rfl rfl hsigPk_len hSpkB hSpkSig rfl) fun _ _ => ?_
  refine mbind_le (w := w) (sW := sW) _ _ _ (M₁ := M_sv2)
    (msigVerify_cons_le B SignalPqxdh.TAG_KYBER_1024 1568 1569 _ _ _ _ rfl rfl rfl hsigPk_len hPqB hPqSig rfl) fun _ _ => ?_
  refine mite_zero _ _ _ _ rfl (fun _ => mret_zero _ _ rfl) fun _ => ?_
  refine cpaSendSlotKB_keT_dynX_le B hw S K_on K_ro allowPause _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (L_pk := L_pk) (L_kem := L_kem) (L_key := L_key) (L_rkey := L_rkey) (L_bu := L_bu) (L_msg := L_msg)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact hSt.ro_ok
  · exact hSt.root_ok
  · exact hPrin2
  · exact hSpk1
  · exact hSpk12
  · exact hOpk1
  · exact hu_sk0
  · exact hu_ikA
  · exact hIkB
  · exact hSpkB
  · exact hOpkB
  · exact hPqB
  · exact (gsupp_mapSamp_bytes32_prim A_G _ hekASk).le
  · exact (gsupp_mapSamp_bytes32_prim A_G _ hkemCoins).le
  · exact (gsupp_mapSamp_bytes32_prim A_G _ hephASk).le
  · exact (gsupp_mapSamp_bytes32_prim A_G _ hspqrCoins).le
  · exact hM0
  · exact hM1
end

section
attribute [local irreducible] Computational.Proofs.WordRAM.Compile.Interface.gsupp _root_.SignalPqxdh.Security.ReductionDsl.AuthAead.finishCpaHC _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.findHonestHC Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH.koskBundleOkHC _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.checkBundleProvenanceExactHC _root_.SignalPqxdh.Security.ReductionDsl.AuthAead.spkHonIdealFromPeerHC _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.hkdfRoC _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.rootRoC

private theorem cpaSendSlotKB_plT_gsupp_ro_heads (allowPause : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₅ Γf Γa Γb Γd Γp Γk Γs Γi Δ : List (Ty pqSig)}
    (idx : Var Γ₁ .nat) (ns : Var Γ₂ .nat) (fhst : Var Γ₃ authHybridStateFixedTy) (sh : Var Γ₅ idealShadowTy)
    (isFresh : Var Γf .bool) (m0 : Var Γa (LB authMaxMsgLen)) (m1 : Var Γb (LB authMaxMsgLen))
    (ad : Var Γd (LB 8318)) (pl : Var Γp cpaPayloadTy) (mkSeed : Var Γk (LB 32))
    (spqrSalt? : Var Γs (.opt (LB 32))) (isIdealSend : Var Γi .bool)
    [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] [h₃ : Ext Γ₃ Δ] [h₅ : Ext Γ₅ Δ] [hf : Ext Γf Δ] [ha : Ext Γa Δ]
    [hb : Ext Γb Δ] [hd : Ext Γd Δ] [hp : Ext Γp Δ] [hk : Ext Γk Δ] [hs : Ext Γs Δ] [hi : Ext Γi Δ]
    (ρ : Env (embedCtx Δ)) {A R1 R2 : Nat} {rs : (embedTy (.prod cpaSlotSendResTy idealShadowTy)).denote}
    (hrs : rs ∈ gsupp pqAuthPrimIface (nativeAnsAG pqAuthPrimAnsBridge capG)
      (wireEval (mapComp tlAuthPrim (cpaSendSlotKB_plT allowPause idx ns fhst sh isFresh m0 m1 ad pl mkSeed spqrSalt? isIdealSend)) ρ))
    {d : (embedTy (.prod authRespTy cpaSlotStTy)).denote} (hd_eq : rs.1 = .inl d)
    (hplRo : ∀ hd, (ρ.get (embedVar (hp.wk pl))).2.2.2.2.2.2.2.2.2.2.2.2.1.head? = some hd → hd.1.length ≤ A)
    (hplRoot : ∀ hd, (ρ.get (embedVar (hp.wk pl))).2.2.2.2.2.2.2.2.2.2.2.2.2.head? = some hd → hd.1.1.length ≤ R1 ∧ hd.1.2.length ≤ R2) :
    (∀ hd, (stRoOf d.2.2.1.1).head? = some hd → hd.1.length ≤ A) ∧
    (∀ hd, (stRootOf d.2.2.1.1).head? = some hd → hd.1.1.length ≤ R1 ∧ hd.1.2.length ≤ R2) := by
  dsimp only [cpaSendSlotKB_plT] at hrs
  refine mgsupp_ite _ _ _ hrs (fun _ hrs => ?_) (fun _ hrs => ?_)
  refine mgsupp_let_free _ _ _ hrs fun _ hrs => ?_
  cases allowPause
  swap
  refine mgsupp_ite _ _ _ hrs (fun _ hp => by
      have h1 : Sum.isLeft rs.1 = false := by rw [mgsupp_ret _ _ hp]; rfl
      rw [hd_eq] at h1; cases h1) fun _ hrs => ?_
  all_goals
    obtain ⟨_, _, hrs⟩ := mgsupp_bind _ _ _ hrs; obtain ⟨_, _, hrs⟩ := mgsupp_bind _ _ _ hrs
    obtain ⟨res, hres, hrs⟩ := mgsupp_bind _ _ _ hrs
    obtain ⟨hro_eq, hroot_eq⟩ := finishCpaHC_gsupp_ro _ _ _ _ _ _ _ hres
    have hd22 : d.2.2 = res.1.2 := by
      have h1 : Sum.elim (fun z => some z.2.2) (fun _ => none) rs.1 = some res.1.2 := by rw [mgsupp_ret _ _ hrs]; rfl
      rw [hd_eq] at h1; exact Option.some.inj h1
    rw [hd22, hro_eq, hroot_eq]; exact ⟨hplRo, hplRoot⟩

attribute [local irreducible] cpaSendSlotKB_plT in
private theorem cpaSendSlotKB_drT_gsupp_ro_heads (K_ro : Nat) (allowPause : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₅ Γnd Γst Γbu Γa Γb Γsid Γu Γpp Γf Γc4 Γe1 Γe2 Γss Γkc Γx1 Γx2 Γpv Γid Γsec Γdr Δ : List (Ty pqSig)}
    (idx : Var Γ₁ .nat) (ns : Var Γ₂ .nat) (fhst : Var Γ₃ authHybridStateFixedTy) (sh : Var Γ₅ idealShadowTy)
    (noneDone : Var Γnd cpaSlotSendResTy) (st : Var Γst authStateTy) (vBu : Var Γbu preKeyBundleTy)
    (vM0 : Var Γa (LB authMaxMsgLen)) (vM1 : Var Γb (LB authMaxMsgLen)) (sid : Var Γsid sessionIdTy)
    (vUE : Var Γu principalEntryTy) (pp : Var Γpp (.opt (.prod .nat principalEntryTy))) (isFresh : Var Γf .bool)
    (vSpqrCoins : Var Γc4 (LB 32)) (ekASk : Var Γe1 (LB 32)) (ephASk : Var Γe2 (LB 32)) (ss : Var Γss (LB 32))
    (kemCt : Var Γkc (LB 1568)) (ekAPk : Var Γx1 (LB 32)) (vEphAPk : Var Γx2 (LB 32)) (prov : Var Γpv provTy)
    (isIdealSend : Var Γid .bool) (vSecrets : Var Γsec (LB 192)) (vDhR : Var Γdr (LB 32))
    [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] [h₃ : Ext Γ₃ Δ] [h₅ : Ext Γ₅ Δ] [hnd : Ext Γnd Δ] [hst : Ext Γst Δ]
    [hbu : Ext Γbu Δ] [ha : Ext Γa Δ] [hb : Ext Γb Δ] [hsid : Ext Γsid Δ] [hu : Ext Γu Δ] [hpp : Ext Γpp Δ]
    [hf : Ext Γf Δ] [hc4 : Ext Γc4 Δ] [he1 : Ext Γe1 Δ] [he2 : Ext Γe2 Δ] [hss : Ext Γss Δ] [hkc : Ext Γkc Δ]
    [hx1 : Ext Γx1 Δ] [hx2 : Ext Γx2 Δ] [hpv : Ext Γpv Δ] [hid : Ext Γid Δ] [hsc : Ext Γsec Δ] [hdr : Ext Γdr Δ]
    (ρ : Env (embedCtx Δ)) {L_key L_rkey L_sec : Nat}
    {rs : (embedTy (.prod cpaSlotSendResTy idealShadowTy)).denote}
    (hrs : rs ∈ gsupp pqAuthPrimIface (nativeAnsAG pqAuthPrimAnsBridge capG)
      (wireEval (mapComp tlAuthPrim (cpaSendSlotKB_drT K_ro allowPause idx ns fhst sh noneDone st vBu vM0 vM1 sid vUE pp isFresh vSpqrCoins ekASk ephASk ss kemCt ekAPk vEphAPk prov isIdealSend vSecrets vDhR)) ρ))
    {d : (embedTy (.prod authRespTy cpaSlotStTy)).denote} (hd_eq : rs.1 = .inl d)
    (hND : rs.1 = ρ.get (embedVar (hnd.wk noneDone)) →
      (∀ hd, (stRoOf d.2.2.1.1).head? = some hd → hd.1.length ≤ max L_key L_sec) ∧
      (∀ hd, (stRootOf d.2.2.1.1).head? = some hd → hd.1.1.length ≤ max L_rkey 32 ∧ hd.1.2.length ≤ max L_rkey (capG (.inl .x25519) / 9)))
    (hsecL : (ρ.get (embedVar (hsc.wk vSecrets))).length ≤ L_sec)
    (hdhRL : (ρ.get (embedVar (hdr.wk vDhR))).length ≤ capG (.inl .x25519) / 9)
    (hRo : ∀ e ∈ (ρ.get (embedVar (hst.wk st))).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, e.1.length ≤ L_key ∧ DrKeyLe32 e.2)
    (hRoot : ∀ e ∈ (ρ.get (embedVar (hst.wk st))).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      e.1.1.length ≤ L_rkey ∧ e.1.2.length ≤ L_rkey ∧ e.2.1.length ≤ L_rkey ∧ e.2.2.length ≤ L_rkey)
    (hInitRo : ∀ hd, (stRoOf (ρ.get (embedVar (hst.wk st)))).head? = some hd → hd.1.length ≤ max L_key L_sec)
    (hInitRoot : ∀ hd, (stRootOf (ρ.get (embedVar (hst.wk st)))).head? = some hd →
      hd.1.1.length ≤ max L_rkey 32 ∧ hd.1.2.length ≤ max L_rkey (capG (.inl .x25519) / 9)) :
    (∀ hd, (stRoOf d.2.2.1.1).head? = some hd → hd.1.length ≤ max L_key L_sec) ∧
    (∀ hd, (stRootOf d.2.2.1.1).head? = some hd → hd.1.1.length ≤ max L_rkey 32 ∧ hd.1.2.length ≤ max L_rkey (capG (.inl .x25519) / 9)) := by
  dsimp only [cpaSendSlotKB_drT] at hrs
  obtain ⟨drOut, hdrOut, hrs⟩ := mgsupp_bind _ _ _ hrs
  have hdr_ok : DrKeyLe32 drOut.1 ∧ ∀ hd, drOut.2.head? = some hd → hd.1.length ≤ max L_key L_sec :=
    mgsupp_ite _ _ _ hdrOut
      (fun _ ht => by obtain ⟨dk, hdk, hp⟩ := mgsupp_bind _ _ _ ht; obtain rfl := mgsupp_ret _ _ hp; exact ⟨(gsupp_mapSamp_drKey96_prim _ _ hdk).toLe32, hInitRo⟩)
      (fun _ hf => hkdfRoC_gsupp hf hsecL hRo)
  refine mgsupp_let_set _ _ _ drOut.1 rfl hrs fun hrs => mgsupp_let_set _ _ _ drOut.2 rfl hrs fun hrs => ?_
  obtain ⟨rkOut, hrkOut, hrs⟩ := mgsupp_bind _ _ _ hrs
  have hrk_ok : ∀ hd, rkOut.2.head? = some hd → hd.1.1.length ≤ max L_rkey 32 ∧ hd.1.2.length ≤ max L_rkey (capG (.inl .x25519) / 9) :=
    mgsupp_ite _ _ _ hrkOut
      (fun _ ht => by obtain ⟨_, _, h1⟩ := mgsupp_bind _ _ _ ht; obtain ⟨_, _, hp⟩ := mgsupp_bind _ _ _ h1; obtain rfl := mgsupp_ret _ _ hp; exact hInitRoot)
      (fun _ hf => (rootRoC_gsupp hf hdr_ok.1.1 hdhRL hRoot).2.2)
  refine mgsupp_let_set _ _ _ rkOut.1.1 rfl hrs fun hrs => mgsupp_let_set _ _ _ rkOut.1.2 rfl hrs fun hrs =>
    mgsupp_let_set _ _ _ rkOut.2 rfl hrs fun hrs => ?_
  obtain ⟨_, _, hrs⟩ := mgsupp_bind _ _ _ hrs
  refine mgsupp_let_free _ _ _ hrs fun _ hrs => mgsupp_let_free _ _ _ hrs fun _ hrs => ?_
  obtain ⟨_, _, hrs⟩ := mgsupp_bind _ _ _ hrs
  refine mgsupp_caseOpt _ _ _ hrs (fun _ h => hND (by rw [mgsupp_ret _ _ h]; rfl)) fun _ _ hrs =>
    mgsupp_let_free _ _ _ hrs fun _ hrs => mgsupp_let_free _ _ _ hrs fun _ hrs =>
    mgsupp_let_free _ _ _ hrs fun _ hrs => mgsupp_let_eq _ _ _ hrs fun pl hpl_eq hrs => ?_
  have hpl_ro : pl.2.2.2.2.2.2.2.2.2.2.2.2.1 = drOut.2 := by rw [hpl_eq]; rfl
  have hpl_root : pl.2.2.2.2.2.2.2.2.2.2.2.2.2 = rkOut.2 := by rw [hpl_eq]; rfl
  refine cpaSendSlotKB_plT_gsupp_ro_heads allowPause _ _ _ _ _ _ _ _ _ _ _ _ _ hrs hd_eq ?_ ?_
  · exact fun hd h => hdr_ok.2 hd (by rw [← hpl_ro]; exact h)
  · exact fun hd h => hrk_ok hd (by rw [← hpl_root]; exact h)

attribute [local irreducible] cpaSendSlotKB_plT cpaSendSlotKB_drT in
private theorem cpaSendSlotKB_keT_gsupp_ro_heads (S : Setup) (K_on K_ro : Nat) (allowPause : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₅ Γnd Γst Γbu Γa Γb Γsid Γu Γpp Γf Γe1 Γkc Γe2 Γc4 Δ : List (Ty pqSig)}
    (idx : Var Γ₁ .nat) (ns : Var Γ₂ .nat) (fhst : Var Γ₃ authHybridStateFixedTy) (sh : Var Γ₅ idealShadowTy)
    (noneDone : Var Γnd cpaSlotSendResTy) (st : Var Γst authStateTy) (vBu : Var Γbu preKeyBundleTy)
    (vM0 : Var Γa (LB authMaxMsgLen)) (vM1 : Var Γb (LB authMaxMsgLen)) (sid : Var Γsid sessionIdTy)
    (vUE : Var Γu principalEntryTy) (pp : Var Γpp (.opt (.prod .nat principalEntryTy))) (isFresh : Var Γf .bool)
    (vEkASk : Var Γe1 (LB 32)) (vKemCoins : Var Γkc (LB 32)) (vEphASk : Var Γe2 (LB 32)) (vSpqrCoins : Var Γc4 (LB 32))
    [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] [h₃ : Ext Γ₃ Δ] [h₅ : Ext Γ₅ Δ] [hnd : Ext Γnd Δ] [hst : Ext Γst Δ]
    [hbu : Ext Γbu Δ] [ha : Ext Γa Δ] [hb : Ext Γb Δ] [hsid : Ext Γsid Δ] [hu : Ext Γu Δ] [hpp : Ext Γpp Δ]
    [hf : Ext Γf Δ] [he1 : Ext Γe1 Δ] [hkc : Ext Γkc Δ] [he2 : Ext Γe2 Δ] [hc4 : Ext Γc4 Δ]
    (ρ : Env (embedCtx Δ)) {L_key L_rkey : Nat} {rs : (embedTy (.prod cpaSlotSendResTy idealShadowTy)).denote}
    (hrs : rs ∈ gsupp pqAuthPrimIface (nativeAnsAG pqAuthPrimAnsBridge capG)
      (wireEval (mapComp tlAuthPrim (cpaSendSlotKB_keT S K_on K_ro allowPause idx ns fhst sh noneDone st vBu vM0 vM1 sid vUE pp isFresh vEkASk vKemCoins vEphASk vSpqrCoins)) ρ))
    {d : (embedTy (.prod authRespTy cpaSlotStTy)).denote} (hd_eq : rs.1 = .inl d)
    (hRo : ∀ e ∈ (ρ.get (embedVar (hst.wk st))).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, e.1.length ≤ L_key ∧ DrKeyLe32 e.2)
    (hRoot : ∀ e ∈ (ρ.get (embedVar (hst.wk st))).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      e.1.1.length ≤ L_rkey ∧ e.1.2.length ≤ L_rkey ∧ e.2.1.length ≤ L_rkey ∧ e.2.2.length ≤ L_rkey) :
    let L_x := capG (.inl .x25519) / 9; let L_sec_e := 32 + 4 * L_x + capG (.inl .kemEncaps) / 9
    (rs.1 = ρ.get (embedVar (hnd.wk noneDone)) →
      (∀ hd, (stRoOf d.2.2.1.1).head? = some hd → hd.1.length ≤ max L_key L_sec_e) ∧
      (∀ hd, (stRootOf d.2.2.1.1).head? = some hd → hd.1.1.length ≤ max L_rkey 32 ∧ hd.1.2.length ≤ max L_rkey L_x)) →
    (∀ hd, (stRoOf (ρ.get (embedVar (hst.wk st)))).head? = some hd → hd.1.length ≤ max L_key L_sec_e) →
    (∀ hd, (stRootOf (ρ.get (embedVar (hst.wk st)))).head? = some hd → hd.1.1.length ≤ max L_rkey 32 ∧ hd.1.2.length ≤ max L_rkey L_x) →
    (∀ hd, (stRoOf d.2.2.1.1).head? = some hd → hd.1.length ≤ max L_key L_sec_e) ∧
    (∀ hd, (stRootOf d.2.2.1.1).head? = some hd → hd.1.1.length ≤ max L_rkey 32 ∧ hd.1.2.length ≤ max L_rkey L_x) := by
  intro L_x L_sec_e hND hInitRo hInitRoot
  set bu := ρ.get (embedVar (hbu.wk vBu))
  dsimp only [cpaSendSlotKB_keT] at hrs
  obtain ⟨enc?, henc?, hrs⟩ := mgsupp_bind _ _ _ hrs
  refine mgsupp_caseOpt _ _ _ hrs (fun _ h => hND (by rw [mgsupp_ret _ _ h]; rfl)) fun sc hsc hrs => ?_
  obtain ⟨hss_len, _⟩ := mgsupp_kemEncaps_len_le _ _ henc? (by rw [← hsc]; rfl)
  refine mgsupp_let_set _ _ _ sc.1 rfl hrs fun hrs => mgsupp_let_set _ _ _ sc.2 rfl hrs fun hrs => ?_
  obtain ⟨_, _, hrs⟩ := mgsupp_bind _ _ _ hrs; obtain ⟨_, _, hrs⟩ := mgsupp_bind _ _ _ hrs
  obtain ⟨_, _, hrs⟩ := mgsupp_bind _ _ _ hrs
  refine mgsupp_let_free _ _ _ hrs fun _ hrs => ?_
  obtain ⟨dh1, hdh1, hrs⟩ := mgsupp_bind _ _ _ hrs; obtain ⟨dh2, hdh2, hrs⟩ := mgsupp_bind _ _ _ hrs
  obtain ⟨dh3, hdh3, hrs⟩ := mgsupp_bind _ _ _ hrs; obtain ⟨dh4Raw, hdh4Raw, hrs⟩ := mgsupp_bind _ _ _ hrs
  have h1 := mgsupp_x25519_len_le _ _ hdh1; have h2 := mgsupp_x25519_len_le _ _ hdh2
  have h3 := mgsupp_x25519_len_le _ _ hdh3; have h4 := mgsupp_x25519_len_le _ _ hdh4Raw
  refine mgsupp_let_eq _ _ _ hrs fun dh4? hdh4?_eq hrs => mgsupp_let_eq _ _ _ hrs fun secrets hsec_eq hrs => ?_
  have hdh4?_len : Option.elim dh4? 0 List.length ≤ L_x := by
    rw [hdh4?_eq, eCaseOpt_const_some_ext_eval]; change Option.elim (Option.elim bu.2.2.2.2.1 none fun _ => some dh4Raw) 0 List.length ≤ L_x
    rcases bu.2.2.2.2.1 with _ | _
    · exact Nat.zero_le _
    · exact h4
  have hsec_len : secrets.length ≤ L_sec_e := by
    rw [hsec_eq, buildSecretsE_len_le]; change 32 + dh1.length + dh2.length + dh3.length + Option.elim dh4? 0 List.length + sc.1.length ≤ L_sec_e; omega
  obtain ⟨_, _, hrs⟩ := mgsupp_bind _ _ _ hrs; obtain ⟨dhR, hdhR, hrs⟩ := mgsupp_bind _ _ _ hrs
  refine cpaSendSlotKB_drT_gsupp_ro_heads K_ro allowPause _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (L_sec := L_sec_e) hrs hd_eq ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact hND
  · exact hsec_len
  · exact mgsupp_x25519_len_le _ _ hdhR
  · exact hRo
  · exact hRoot
  · exact hInitRo
  · exact hInitRoot

attribute [local irreducible] cpaSendSlotKB_plT cpaSendSlotKB_drT cpaSendSlotKB_keT in
theorem cpaSendSlotKB_gsupp_ro_heads (S : Setup) (K_on K_ro : Nat) (opk allowPause : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List (Ty pqSig)}
    [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] [h₃ : Ext Γ₃ Δ] [h₄ : Ext Γ₄ Δ] [h₅ : Ext Γ₅ Δ]
    (idx : Var Γ₁ .nat) (ns : Var Γ₂ .nat) (fhst : Var Γ₃ authHybridStateFixedTy)
    (x : Var Γ₄ sendQTy) (sh : Var Γ₅ idealShadowTy)
    (ρ : Env (embedCtx Δ)) {L_pk L_kem L_key L_rkey : Nat}
    (hSt : CpaStateBnd L_pk L_kem L_key L_rkey (ρ.get (embedVar (h₃.wk fhst))) (ρ.get (embedVar (h₅.wk sh))))
    {rs : (embedTy (.prod cpaSlotSendResTy idealShadowTy)).denote}
    (hrs : rs ∈ gsupp pqAuthPrimIface (nativeAnsAG pqAuthPrimAnsBridge capG)
      (wireEval (mapComp tlAuthPrim (cpaSendSlotKB S K_on K_ro opk allowPause idx ns fhst x sh)) ρ))
    {d : (embedTy (.prod authRespTy cpaSlotStTy)).denote} (hd_eq : rs.1 = .inl d) :
    let L_x := capG (.inl .x25519) / 9; let L_sec_e := 32 + 4 * L_x + capG (.inl .kemEncaps) / 9
    (∀ hd, (stRoOf d.2.2.1.1).head? = some hd → hd.1.length ≤ max L_key L_sec_e) ∧
    (∀ hd, (stRootOf d.2.2.1.1).head? = some hd → hd.1.1.length ≤ max L_rkey 32 ∧ hd.1.2.length ≤ max L_rkey L_x) := by
  intro L_x L_sec_e; let fhstV := ρ.get (embedVar (h₃.wk fhst))
  have hInit : (∀ hd, (stRoOf fhstV.1.1).head? = some hd → hd.1.length ≤ max L_key L_sec_e) ∧
      (∀ hd, (stRootOf fhstV.1.1).head? = some hd → hd.1.1.length ≤ max L_rkey 32 ∧ hd.1.2.length ≤ max L_rkey L_x) :=
    ⟨fun hd h => (hSt.ro_ok hd (List.mem_of_head? h)).1.trans (Nat.le_max_left _ _),
     fun hd h => ⟨(hSt.root_ok hd (List.mem_of_head? h)).1.trans (Nat.le_max_left _ _),
                  (hSt.root_ok hd (List.mem_of_head? h)).2.1.trans (Nat.le_max_left _ _)⟩⟩
  rw [cpaSendSlotKB_eq] at hrs
  refine mgsupp_let_eq _ _ ρ hrs fun noneDone hnd hrs => ?_
  have hND : rs.1 = noneDone →
      (∀ hd, (stRoOf d.2.2.1.1).head? = some hd → hd.1.length ≤ max L_key L_sec_e) ∧
      (∀ hd, (stRootOf d.2.2.1.1).head? = some hd → hd.1.1.length ≤ max L_rkey 32 ∧ hd.1.2.length ≤ max L_rkey L_x) := by
    intro h3; rw [hnd, hd_eq] at h3; cases h3; exact hInit
  have hEarly : ∀ {Γ' : List (Ty pqSig)} {ρ' : Env (embedCtx Γ')} {en : Expr pqxdhOps Γ' cpaSlotSendResTy}
      {esh : Expr pqxdhOps Γ' idealShadowTy},
      rs ∈ gsupp pqAuthPrimIface (nativeAnsAG pqAuthPrimAnsBridge capG) (wireEval (mapComp tlAuthPrim (.ret (.pair en esh))) ρ') →
      (mapExpr en).eval ρ' = noneDone →
      (∀ hd, (stRoOf d.2.2.1.1).head? = some hd → hd.1.length ≤ max L_key L_sec_e) ∧
      (∀ hd, (stRootOf d.2.2.1.1).head? = some hd → hd.1.1.length ≤ max L_rkey 32 ∧ hd.1.2.length ≤ max L_rkey L_x) :=
    fun hret hen => hND (by rw [mgsupp_ret _ _ hret]; exact hen)
  refine mgsupp_ite _ _ _ hrs (fun _ h => hEarly h rfl) fun _ hrs =>
    mgsupp_let_set _ _ _ fhstV.1 rfl hrs fun hrs => mgsupp_let_set _ _ _ fhstV.1.1 rfl hrs fun hrs => ?_
  mgsupp_peel_binds 21 hrs using (intro h; exact hEarly h rfl)
  refine cpaSendSlotKB_keT_gsupp_ro_heads S K_on K_ro allowPause _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrs hd_eq ?_ ?_ ?_ ?_ ?_
  · exact hSt.ro_ok
  · exact hSt.root_ok
  · exact hND
  · exact hInit.1
  · exact hInit.2
end

/-! ### `cpaRecvKC_dynX_le` & `cpaRecvKC_gsupp_ro_heads` -/

private theorem cpaRecvX_ge_chain (w sW : Nat) (capG : AuthPTag → Nat)
    (κq : Nat) (capQ : AuthPTag → Nat) (cQ K_on K_ro L_pk L_kem L_rkey L_msg : Nat) :
    let cQ24 := cQ + 24; let S3 := 3 * sW + 6000
    let L_p8 := capG (.inl .pow8) / 9; let L_x := capG (.inl .x25519) / 9
    let L_kd := capG (.inl .kemDecaps) / 9; let L_cs := capG (.inr .chainKdfSeed) / 9
    let L_spR := capG (.inr (.spqrInitRecv 32 authMaxWireLen)) / 9; let L_dmk := capG (.inr (.deriveMsgKeys 32)) / 9
    let Q_p8_32 := κq * (9 * 32 + 11) + capQ (.inl .pow8) + cQ24
    let Q_fhC_iter := κq * (9 * 32 + 9 * L_pk + 22) + 2 * capQ (.inl .pow8) + 2 * cQ24 + 139 * (L_p8 / w + 1)
    let M_koskS := K_on * Q_fhC_iter + Q_p8_32 + K_on * (139 * (L_p8 / w + 1))
    let M_kyb := K_on * (139 * (32 / w + 1) + 10000)
    let M_can := κq * (9 * 32 + 11) + capQ (.inl .isCanonical) + cQ24
    let M_kemD := κq * (9 * L_kem + 9 * L_msg + 12) + capQ (.inl .kemDecaps) + cQ24
    let M_dh_pk32 := κq * (9 * L_pk + 9 * 32 + 12) + capQ (.inl .x25519) + cQ24
    let L_sec_d := 32 + 4 * L_x + L_kd; let M_sec_d := 190 * (4 * L_x + L_kd) + 20000
    let M_fhC := K_on * Q_fhC_iter
    let M_match := K_on * (κq * (45 * L_pk + 653) + 7 * capQ (.inl .pow8) + 7 * cQ24 +
      5 * (139 * (L_p8 / w + 1)) + 2 * (139 * (L_kem / w + 1)))
    let M_ro_d := K_ro * (139 * (L_sec_d / w + 1)) + S3
    let M_sameEph := Q_p8_32 + (κq * (9 * L_pk + 11) + capQ (.inl .pow8) + cQ24) + 139 * (L_p8 / w + 1)
    let M_root_d := K_ro * (139 * (32 / w + 1) + 139 * (L_x / w + 1)) + 2 * S3
    let L_ck0_d := max 32 (max L_pk L_rkey)
    let M_ckdf_d := 2 * S3 + (κq * (9 * L_ck0_d + 13) + capQ (.inr .chainKdfSeed) + cQ24) +
      (κq * (9 * L_ck0_d + 13) + capQ (.inr .chainKdfNext) + cQ24)
    let M_spqrR := κq * (9 * 32 + 9 * L_msg + 14) + capQ (.inr (.spqrInitRecv 32 authMaxWireLen)) + cQ24
    let M_sameMk := 76 * L_spR + 76 * max L_pk 932068 + 25000
    let L_ms_d := max 32 (max L_pk L_cs)
    let M_mkOut := S3 + (κq * (9 * L_ms_d + 9 * L_spR + 15) + capQ (.inr (.deriveMsgKeys 32)) + cQ24) +
      K_on * (76 * max L_pk 932068 + 76 * L_spR + 25000)
    let M_ad_d := 500 * (64 + L_pk + L_msg) + 50000; let L_ad_d := L_pk + 2 * L_msg + 116
    let L_mk_d := max 32 (max L_pk L_dmk)
    let M_dec := 139 * (L_ad_d / w + 1) + 139 * (L_msg / w + 1) + 6 +
      (κq * (9 * L_mk_d + 9 * L_mk_d + 9 * L_mk_d + 9 * L_ad_d + 9 * L_msg + 17) +
        capQ (.inr (.aeadDec 8318 authMaxWireLen authMaxWireLen)) + cQ24)
    50000 + (M_koskS + (0 + (M_kyb + (M_can + (M_can + (M_kemD +
      (M_dh_pk32 + (M_dh_pk32 + (M_dh_pk32 + (M_dh_pk32 + (M_sec_d + (M_fhC + (M_match +
        (M_ro_d + (M_dh_pk32 + (M_sameEph + (M_root_d + (M_ckdf_d + (M_spqrR + (M_sameMk +
          (M_mkOut + (M_ad_d + (M_dec + (M_fhC + 0)))))))))))))))))))))))) ≤
      cpaRecvX w sW capG κq capQ cQ K_on K_ro L_pk L_kem L_rkey L_msg := by
  dsimp only [cpaRecvX]; omega

section
private theorem recvKC_mx3_l {x a b c : Nat} (h : x ≤ a) : x ≤ max a (max b c) := by omega
private theorem recvKC_mx3_m {x a b c : Nat} (h : x ≤ b) : x ≤ max a (max b c) := by omega
private theorem recvKC_mx3_r {x a b c : Nat} (h : x ≤ c) : x ≤ max a (max b c) := by omega
private theorem recvKC_mx2_r {x a b c : Nat} (h : x ≤ max a c) : x ≤ max a (max b c) := by omega
private theorem recvKC_mk80 {m : Bytes × Bytes × Bytes} {x y : Nat}
    (h : m.1.length = 32 ∧ m.2.1.length = 32 ∧ m.2.2.length = 16) :
    m.1.length ≤ max 32 (max x y) ∧ m.2.1.length ≤ max 32 (max x y) ∧ m.2.2.length ≤ max 32 (max x y) := by omega
attribute [local irreducible]
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.koskSenderOkC
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.findHonestC
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.matchIdealHC
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.hkdfRoC
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.rootRoC
  Computational.Proofs.WordRAM.Compile.Interface.gsupp
theorem cpaRecvKC_dynX_le (hw : 64 ≤ w) (S : Setup) (K_on K_ro : Nat) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)} [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] [h₃ : Ext Γ₃ Δ]
    (fhst : Var Γ₁ authHybridStateFixedTy) (x : Var Γ₂ recvQTy) (sh : Var Γ₃ idealShadowTy)
    (ρ : Env (embedCtx Δ)) {L_pk L_kem L_key L_rkey L_msg : Nat}
    (hSt : CpaStateBnd L_pk L_kem L_key L_rkey (ρ.get (embedVar (h₁.wk fhst))) (ρ.get (embedVar (h₃.wk sh))))
    (hKemCt : (ρ.get (embedVar (h₂.wk x))).2.2.2.1.2.2.2.2.2.length ≤ L_msg)
    (hPqMsg : (ρ.get (embedVar (h₂.wk x))).2.2.2.2.2.1.length ≤ L_msg)
    (hAeadCt : (ρ.get (embedVar (h₂.wk x))).2.2.2.2.2.2.length ≤ L_msg) :
    dynX (I := pqAuthPrimIface) (nativeAnsAG pqAuthPrimAnsBridge capG) (pqAuthSiteD w sW (cpaCanonQW B))
      (mapComp tlAuthPrim (cpaRecvKC S K_on K_ro opk fhst x sh)) ρ ≤
      cpaRecvX w sW capG B.κq B.capQ B.cQ K_on K_ro L_pk L_kem L_rkey L_msg := by
  let A_G := nativeAnsAG pqAuthPrimAnsBridge capG; let cQ24 := B.cQ + 24; let S3 := 3 * sW + 6000
  let L_p8 := capG (.inl .pow8) / 9; let L_x := capG (.inl .x25519) / 9
  let L_kd := capG (.inl .kemDecaps) / 9; let L_cs := capG (.inr .chainKdfSeed) / 9
  let L_spR := capG (.inr (.spqrInitRecv 32 authMaxWireLen)) / 9; let L_dmk := capG (.inr (.deriveMsgKeys 32)) / 9
  let Q_p8_32 := B.κq * (9 * 32 + 11) + B.capQ (.inl .pow8) + cQ24
  let Q_fhC_iter := B.κq * (9 * 32 + 9 * L_pk + 22) + 2 * B.capQ (.inl .pow8) + 2 * cQ24 + 139 * (L_p8 / w + 1)
  let M_koskS := K_on * Q_fhC_iter + Q_p8_32 + K_on * (139 * (L_p8 / w + 1))
  let M_kyb := K_on * (139 * (32 / w + 1) + 10000)
  let M_can := B.κq * (9 * 32 + 11) + B.capQ (.inl .isCanonical) + cQ24
  let M_kemD := B.κq * (9 * L_kem + 9 * L_msg + 12) + B.capQ (.inl .kemDecaps) + cQ24
  let M_dh_pk32 := B.κq * (9 * L_pk + 9 * 32 + 12) + B.capQ (.inl .x25519) + cQ24
  let L_sec_d := 32 + 4 * L_x + L_kd; let M_sec_d := 190 * (4 * L_x + L_kd) + 20000
  let M_fhC := K_on * Q_fhC_iter
  let M_match_iter := B.κq * (45 * L_pk + 653) + 7 * B.capQ (.inl .pow8) + 7 * cQ24 +
    5 * (139 * (L_p8 / w + 1)) + 2 * (139 * (L_kem / w + 1))
  let M_match := K_on * M_match_iter
  let M_ro_d := K_ro * (139 * (L_sec_d / w + 1)) + S3
  let M_sameEph := Q_p8_32 + (B.κq * (9 * L_pk + 11) + B.capQ (.inl .pow8) + cQ24) + 139 * (L_p8 / w + 1)
  let M_root_d := K_ro * (139 * (32 / w + 1) + 139 * (L_x / w + 1)) + 2 * S3
  let L_ck0_d := max 32 (max L_pk L_rkey)
  let M_ckdf_d := 2 * S3 + (B.κq * (9 * L_ck0_d + 13) + B.capQ (.inr .chainKdfSeed) + cQ24) +
    (B.κq * (9 * L_ck0_d + 13) + B.capQ (.inr .chainKdfNext) + cQ24)
  let M_spqrR := B.κq * (9 * 32 + 9 * L_msg + 14) + B.capQ (.inr (.spqrInitRecv 32 authMaxWireLen)) + cQ24
  let M_sameMk := 76 * L_spR + 76 * max L_pk 932068 + 25000
  let L_ms_d := max 32 (max L_pk L_cs)
  let M_mkOut := S3 + (B.κq * (9 * L_ms_d + 9 * L_spR + 15) + B.capQ (.inr (.deriveMsgKeys 32)) + cQ24) +
    K_on * (76 * max L_pk 932068 + 76 * L_spR + 25000)
  let M_ad_d := 500 * (64 + L_pk + L_msg) + 50000; let L_ad_d := L_pk + 2 * L_msg + 116
  let L_mk_d := max 32 (max L_pk L_dmk)
  let M_dec := 139 * (L_ad_d / w + 1) + 139 * (L_msg / w + 1) + 6 +
    (B.κq * (9 * L_mk_d + 9 * L_mk_d + 9 * L_mk_d + 9 * L_ad_d + 9 * L_msg + 17) +
      B.capQ (.inr (.aeadDec 8318 authMaxWireLen authMaxWireLen)) + cQ24)
  let fhstV := ρ.get (embedVar (h₁.wk fhst)); let xV := ρ.get (embedVar (h₂.wk x)); let shV := ρ.get (embedVar (h₃.wk sh))
  set stV := fhstV.1.1; set msgV := xV.2.2.2; set hdrV := msgV.1
  have hPrin2 : ∀ e ∈ stV.2.2.1, e.2.2.1.length ≤ L_pk := fun e he => (hSt.prin_ok e he).2.1
  dsimp only [cpaRecvKC]
  refine le_trans ?_ (cpaRecvX_ge_chain w sW capG B.κq B.capQ B.cQ K_on K_ro L_pk L_kem L_rkey L_msg)
  refine mlet_set_zero _ _ ρ fhstV.1 (by kernel_rfl') (by kernel_rfl') <|
    mlet_set_zero _ _ _ stV (by kernel_rfl') (by kernel_rfl') <|
    mlet_zero _ _ _ (by kernel_rfl') fun _ => mlet_zero _ _ _ (by kernel_rfl') fun _ =>
    mlet_set_zero _ _ _ msgV (by kernel_rfl') (by kernel_rfl') <|
    mlet_set_zero _ _ _ hdrV (by kernel_rfl') (by kernel_rfl') <| mlet_zero _ _ _ (by kernel_rfl') fun _ => ?_
  refine mite_le _ _ _ _ (Mb := 50000) (exprWork_recvGuard_le hw opk _ _ _ _) (fun _ => mret_zero _ _ (by kernel_rfl')) fun hguard => ?_
  obtain ⟨hhdrIk_len, hhdrEk_len, heph_len⟩ := recvGuard_false_lengths opk _ _ _ _ hguard
  change hdrV.1.length ≤ 32 at hhdrIk_len; change hdrV.2.1.length ≤ 32 at hhdrEk_len; change msgV.2.1.length ≤ 32 at heph_len
  refine mite_zero _ _ _ _ (zeroWorkB_recvUsedAny K_on opk _ _) (fun _ => mret_zero _ _ (by kernel_rfl')) fun _ => ?_
  refine mbind_le (w := w) (sW := sW) _ _ _ (M₁ := M_koskS)
    ((koskSenderOkC_dynX_le B S K_on (L_ik := 32) (L_pk := L_pk) _ _ _ (by kernel_rfl') (by kernel_exact hhdrIk_len) (by kernel_exact hPrin2)).trans
      (by have := Nat.mul_le_mul_right Q_fhC_iter (Nat.min_le_left K_on S.N_dh); dsimp only [M_koskS, Q_fhC_iter, Q_p8_32, cQ24, L_p8] at this ⊢; omega)) fun _ _ => ?_
  refine mite_zero _ _ _ _ (by kernel_rfl') (fun _ => mret_zero _ _ (by kernel_rfl')) fun _ => ?_
  refine mcaseOpt_zero _ _ _ _ (by kernel_rfl') (fun _ => mret_zero _ _ (by kernel_rfl')) fun kPair hkPair => ?_
  obtain ⟨hk_sk0, hk_ikB, _, _⟩ := hSt.prin_ok kPair (eFind_mem_of_some' K_on stV.2.2.1 _ hkPair)
  refine mcaseOpt_zero _ _ _ _ (by kernel_rfl') (fun _ => mret_zero _ _ (by kernel_rfl')) fun bPair hbPair => ?_
  obtain ⟨hb_spkSk, hb_spkPk, hb_pqSk, hb_pqPk⟩ := hSt.spk_ok bPair (eFind_mem_of_some' K_on stV.2.2.2.1 _ hbPair)
  let kEV := kPair.2; let bEV := bPair.2
  refine mlet_set_zero _ _ _ kEV (by kernel_rfl') (by kernel_rfl') <| mlet_set_zero _ _ _ bEV (by kernel_rfl') (by kernel_rfl') ?_
  refine mbind_le (w := w) (sW := sW) _ _ _ (M₁ := 0) ?_ fun oRes hoRes => ?_
  · cases opk
    · exact mret_zero _ _ (by kernel_rfl')
    · exact mcaseOpt_zero _ _ _ _ (by kernel_rfl') (fun _ => mret_zero _ _ (by kernel_rfl')) fun _ _ =>
        mite_zero _ _ _ _ (by kernel_rfl') (fun _ => mret_zero _ _ (by kernel_rfl')) (fun _ => mret_zero _ _ (by kernel_rfl'))
  have hoRes_ok : ∀ oE, oRes = .inr (some oE) → oE.1.length ≤ L_pk ∧ oE.2.1.length ≤ L_pk := by
    cases opk
    · simp only [Bool.false_eq_true, ↓reduceIte] at hoRes
      have hr : oRes = .inr none := by rw [mgsupp_ret _ _ hoRes]; kernel_rfl'
      rw [hr]; intro _ hc; cases hc
    · simp only [↓reduceIte] at hoRes
      refine mgsupp_caseOpt _ _ _ hoRes (fun _ h => by
          have hr : oRes = .inl () := by rw [mgsupp_ret _ _ h]; kernel_rfl'
          rw [hr]; intro _ hc; cases hc) fun oPair hoPair h =>
        mgsupp_ite _ _ _ h (fun _ ht => by
          have hr : oRes = .inl () := by rw [mgsupp_ret _ _ ht]; kernel_rfl'
          rw [hr]; intro _ hc; cases hc) fun _ hf => by
          have hr : oRes = .inr (some oPair.2) := by rw [mgsupp_ret _ _ hf]; kernel_rfl'
          rw [hr]; intro oE hc; cases hc; exact hSt.opk_ok oPair (eFind_mem_of_some' K_on stV.2.2.2.2.1 _ hoPair)
  refine mcaseSum_zero _ _ _ _ (by kernel_rfl') (fun _ _ => mret_zero _ _ (by kernel_rfl')) fun oE? hoE_eq => ?_
  have hoE_ok : ∀ oE, oE? = some oE → oE.1.length ≤ L_pk ∧ oE.2.1.length ≤ L_pk :=
    fun oE h => hoRes_ok oE (by have hoE_eq' : oRes = .inr oE? := hoE_eq; rw [hoE_eq', h])
  refine mlet_le_free (w := w) (sW := sW) _ _ _ (M₀ := M_kyb)
    (exprWork_kyberCheckE_le hw K_on (L_ek := 32) _ _ _ (by kernel_rfl') (by kernel_rfl') (by kernel_exact hhdrEk_len)) fun _ => ?_
  refine mbind_le (w := w) (sW := sW) _ _ _ (M₁ := M_can)
    (mquery_isCanonical_zero B (L := 32) _ _ (by kernel_rfl') (by kernel_exact hhdrEk_len)) fun _ _ => ?_
  refine mbind_le (w := w) (sW := sW) _ _ _ (M₁ := M_can)
    (mquery_isCanonical_zero B (L := 32) _ _ (by kernel_rfl') (by kernel_exact heph_len)) fun _ _ => ?_
  refine mite_zero _ _ _ _ (by kernel_rfl') (fun _ => mret_zero _ _ (by kernel_rfl')) fun _ => ?_
  refine mbind_le (w := w) (sW := sW) _ _ _ (M₁ := M_kemD)
    (mquery_kemDecaps_zero B (L₁ := L_kem) (L₂ := L_msg) _ _ (by kernel_rfl') (by kernel_exact hb_pqSk) (by kernel_exact hKemCt)) fun ss? hss? => ?_
  refine mcaseOpt_zero _ _ _ _ (by kernel_rfl') (fun _ => mret_zero _ _ (by kernel_rfl')) fun ss hss => ?_
  have hss_len : ss.length ≤ L_kd := mgsupp_kemDecaps_len_le _ _ hss? (by rw [← hss]; rfl)
  refine mlet_zero _ _ _ (by kernel_rfl') fun _ => mlet_zero _ _ _ (by kernel_rfl') fun _ => ?_
  refine mbind_le (w := w) (sW := sW) _ _ _ (M₁ := M_dh_pk32)
    (mquery_x25519_zero B (L₁ := L_pk) (L₂ := 32) _ _ (by kernel_rfl') (by kernel_exact hb_spkSk) (by kernel_exact hhdrIk_len)) fun dh1 hdh1 => ?_
  have hdh1_len : dh1.length ≤ L_x := mgsupp_x25519_len_le _ _ hdh1
  refine mbind_le (w := w) (sW := sW) _ _ _ (M₁ := M_dh_pk32)
    (mquery_x25519_zero B (L₁ := L_pk) (L₂ := 32) _ _ (by kernel_rfl') (by kernel_exact hk_sk0) (by kernel_exact hhdrEk_len)) fun dh2 hdh2 => ?_
  have hdh2_len : dh2.length ≤ L_x := mgsupp_x25519_len_le _ _ hdh2
  refine mbind_le (w := w) (sW := sW) _ _ _ (M₁ := M_dh_pk32)
    (mquery_x25519_zero B (L₁ := L_pk) (L₂ := 32) _ _ (by kernel_rfl') (by kernel_exact hb_spkSk) (by kernel_exact hhdrEk_len)) fun dh3 hdh3 => ?_
  have hdh3_len : dh3.length ≤ L_x := mgsupp_x25519_len_le _ _ hdh3
  refine mbind_le (w := w) (sW := sW) _ _ _ (M₁ := M_dh_pk32) ?_ fun dh4? hdh4? => ?_
  · refine mcaseOpt_zero _ _ _ _ (by kernel_rfl') (fun _ => mret_zero _ _ (by kernel_rfl')) fun oE hoE => ?_
    have ho_sk : oE.1.length ≤ L_pk := (hoE_ok oE hoE).1
    exact (mbind_le (w := w) (sW := sW) _ _ _ (M₁ := M_dh_pk32) (M₂ := 0)
      (mquery_x25519_zero B (L₁ := L_pk) (L₂ := 32) _ _ (by kernel_rfl') (by kernel_exact ho_sk) (by kernel_exact hhdrEk_len))
      fun _ _ => mret_zero _ _ (by kernel_rfl')).trans (by omega)
  have hdh4?_len : Option.elim dh4? 0 List.length ≤ L_x :=
    mgsupp_caseOpt _ _ _ hdh4? (fun _ hn => by obtain rfl := mgsupp_ret _ _ hn; exact Nat.zero_le _) fun _ _ hs => by
      obtain ⟨dh4, hdh4, hp⟩ := mgsupp_bind _ _ _ hs; obtain rfl := mgsupp_ret _ _ hp; exact mgsupp_x25519_len_le _ _ hdh4
  refine mlet_le_eq (w := w) (sW := sW) _ _ _ (M₀ := M_sec_d)
    ((exprWork_buildSecretsE_le hw _ _ _ _ _ _ (by kernel_rfl') (by kernel_rfl') (by kernel_rfl') (by kernel_rfl') (by kernel_rfl')).trans
      (by kernel_change 190 * (dh1.length + dh2.length + dh3.length + Option.elim dh4? 0 List.length + ss.length) + 20000 ≤ M_sec_d; dsimp only [M_sec_d]; omega))
    fun secrets hsec_eq => ?_
  have hsec_len : secrets.length ≤ L_sec_d := by
    rw [hsec_eq, buildSecretsE_len_le]; kernel_change 32 + dh1.length + dh2.length + dh3.length + Option.elim dh4? 0 List.length + ss.length ≤ L_sec_d; omega
  let opkBPk?V : Option Bytes := Option.elim oE? none fun oE => some oE.2.1
  have hopkBPk_ok : ∀ pk, opkBPk?V = some pk → pk.length ≤ L_pk := by
    dsimp only [opkBPk?V]; rcases ho : oE? with _ | oE
    · intro _ hc; cases hc
    · intro pk hc; cases hc; exact (hoE_ok oE ho).2
  refine mlet_set_zero _ _ _ opkBPk?V (by rcases oE? <;> rfl) (by kernel_rfl') <|
    mlet_set_zero _ _ _ fhstV.2.2.1 (by kernel_rfl') (by kernel_rfl') <| mlet_zero _ _ _ (by kernel_rfl') fun _ => ?_
  refine mbind_le (w := w) (sW := sW) _ _ _ (M₁ := M_fhC)
    ((findHonestC_dynX_le B S K_on (L_ik := 32) (L_pk := L_pk) _ _ _ (by kernel_rfl') (by kernel_exact hhdrIk_len) (by kernel_exact hPrin2)).trans
      (Nat.mul_le_mul_right Q_fhC_iter (Nat.min_le_left K_on S.N_dh))) fun _ _ => ?_
  refine mlet_zero _ _ _ (by kernel_rfl') fun _ => mlet_set_zero _ _ _ kEV.2.1 (by kernel_rfl') (by kernel_rfl') <|
    mlet_set_zero _ _ _ bEV.2.1 (by kernel_rfl') (by kernel_rfl') <| mlet_set_zero _ _ _ bEV.2.2.2.2.1 (by kernel_rfl') (by kernel_rfl') ?_
  refine mbind_le (w := w) (sW := sW) _ _ _ (M₁ := M_match)
    ((mfindM_zero (min K_on S.N_sess_tot) _ _ _ (by kernel_rfl') fun p hp => by
      have hp_sh := hSt.sh_ok p (List.mem_of_mem_take hp)
      exact matchIdealHC_dynX_le B (L_pk := L_pk) (L_kem := L_kem) _ _ _ _ _ _ _
        (by kernel_exact hk_ikB) (by kernel_exact hb_spkPk) (by kernel_exact hopkBPk_ok) (by kernel_exact hb_pqPk)
        (by kernel_exact hhdrIk_len) (by kernel_exact hhdrEk_len) (by kernel_exact hp_sh.1) (by kernel_exact hp_sh.2.1) (by kernel_exact hp_sh.2.2.1)).trans
      (Nat.mul_le_mul_right M_match_iter (Nat.min_le_left _ _))) fun m2 hm2 => ?_
  let matched?V : Option _ := Option.elim m2 none fun p => some p.1
  have hmatch_ok : ∀ s, matched?V = some s →
      s.2.2.2.2.2.2.2.2.1.length ≤ L_pk ∧ Option.elim s.2.2.2.2.2.2.2.2.2.1 0 List.length ≤ max L_pk 932068 ∧
      DrKeyLe32 s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∧
      s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.length ≤ L_pk ∧ s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.length ≤ L_pk ∧
      s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.length ≤ L_pk ∧ s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.length ≤ L_pk ∧
      s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.length ≤ L_pk ∧ s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.length ≤ L_pk ∧
      s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.length ≤ L_pk := by
    dsimp only [matched?V]; rcases hm : m2 with _ | p
    · intro _ hc; cases hc
    · intro s hc; cases hc; rw [hm] at hm2
      obtain ⟨_, _, _, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hSt.sh_ok p (List.mem_of_mem_take (gsupp_findML_mem _ _ _ p hm2))
      exact ⟨h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
  refine mlet_set_zero _ _ _ matched?V (by rcases m2 <;> rfl) (by kernel_rfl') ?_
  refine mbind_le (w := w) (sW := sW) _ _ _ (M₁ := M_ro_d) ?_ fun drOut hdrOut => ?_
  · refine mcaseOpt_zero _ _ _ _ (by kernel_rfl') (fun _ => mite_zero _ _ _ _ (by kernel_rfl')
      (fun _ => (msample_ret_le .drKey96 _ _ (by kernel_rfl')).trans (by dsimp only [M_ro_d, S3]; omega))
      (fun _ => (hkdfRoC_dynX_le B K_ro (L_sec := L_sec_d) _ _ _ (by kernel_rfl') (by kernel_exact hsec_len)).trans (by dsimp only [M_ro_d, S3]; omega)))
      (fun _ _ => mret_zero _ _ (by kernel_rfl'))
  have hdr_le32 : DrKeyLe32 drOut.1 :=
    mgsupp_caseOpt _ _ _ hdrOut
      (fun _ hn => mgsupp_ite _ _ _ hn
        (fun _ ht => by obtain ⟨dk, hdk, hp⟩ := mgsupp_bind _ _ _ ht; obtain rfl := mgsupp_ret _ _ hp; exact (gsupp_mapSamp_drKey96_prim A_G _ hdk).toLe32)
        (fun _ hf => by kernel_exact (hkdfRoC_gsupp (L_key := L_key) (L_sec := L_sec_d) hf (by kernel_exact hsec_len) (by kernel_exact hSt.ro_ok)).1))
      (fun s hs h => by obtain rfl := mgsupp_ret _ _ h; kernel_exact (hmatch_ok s hs).2.2.1)
  let drKeyV := drOut.1; let roC'V := drOut.2
  refine mlet_set_zero _ _ _ drKeyV (by kernel_rfl') (by kernel_rfl') <| mlet_set_zero _ _ _ roC'V (by kernel_rfl') (by kernel_rfl') ?_
  refine mbind_le (w := w) (sW := sW) _ _ _ (M₁ := M_dh_pk32)
    (mquery_x25519_zero B (L₁ := L_pk) (L₂ := 32) _ _ (by kernel_rfl') (by kernel_exact hb_spkSk) (by kernel_exact heph_len)) fun dhR hdhR => ?_
  have hdhR_len : dhR.length ≤ L_x := mgsupp_x25519_len_le _ _ hdhR
  refine mbind_le (w := w) (sW := sW) _ _ _ (M₁ := M_sameEph) ?_ fun _ _ => ?_
  · refine mcaseOpt_zero _ _ _ _ (by kernel_rfl') (fun _ => mret_zero _ _ (by kernel_rfl')) fun s hs => ?_
    have hs_eph : s.2.2.2.2.2.2.2.2.1.length ≤ L_pk := (hmatch_ok s hs).1
    refine le_trans (b := Q_p8_32 + ((B.κq * (9 * L_pk + 11) + B.capQ (.inl .pow8) + cQ24) + 139 * (L_p8 / w + 1))) ?_ (by dsimp only [M_sameEph]; omega)
    refine mbind_le (w := w) (sW := sW) _ _ _ (M₁ := Q_p8_32)
      (mquery_pow8_zero B (L := 32) _ _ (by kernel_rfl') (by kernel_exact heph_len)) fun p1 hp1 =>
      mbind_le (w := w) (sW := sW) _ _ _ (M₁ := B.κq * (9 * L_pk + 11) + B.capQ (.inl .pow8) + cQ24)
        (mquery_pow8_zero B (L := L_pk) _ _ (by kernel_rfl') (by kernel_exact hs_eph)) fun _ _ =>
        mret_le _ _ (exprWork_bytesBeq_zero_le 32 (L := L_p8) _ _ _ (by kernel_rfl') (by kernel_rfl')
          ((Nat.min_le_left _ _).trans (mgsupp_pow8_len_le _ _ hp1)))
  refine mbind_le (w := w) (sW := sW) _ _ _ (M₁ := M_root_d) ?_ fun rkOut hrkOut => ?_
  · refine mcaseOpt_zero _ _ _ _ (by kernel_rfl')
      (fun _ => mite_zero _ _ _ _ (by kernel_rfl')
        (fun _ => (msample2_b32_ret_le _ _ (by kernel_rfl')).trans (by dsimp only [M_root_d, S3]; omega))
        (fun _ => (rootRoC_dynX_le B K_ro (L_rk := 32) (L_dh := L_x) _ _ _ _ (by kernel_rfl') (by kernel_rfl')
          (by kernel_exact hdr_le32.1) (by kernel_exact hdhR_len)).trans (by dsimp only [M_root_d, S3]; omega)))
      (fun _ _ => mite_zero _ _ _ _ (by kernel_rfl') (fun _ => mret_zero _ _ (by kernel_rfl'))
        (fun _ => (msample2_b32_ret_le _ _ (by kernel_rfl')).trans (by dsimp only [M_root_d, S3]; omega)))
  have hck0_len : rkOut.1.2.length ≤ L_ck0_d :=
    mgsupp_caseOpt _ _ _ hrkOut
      (fun _ hn => mgsupp_ite _ _ _ hn
        (fun _ ht => by
          obtain ⟨_, _, h1⟩ := mgsupp_bind _ _ _ ht; obtain ⟨c, hc, hp⟩ := mgsupp_bind _ _ _ h1
          have heq : rkOut.1.2 = c := by rw [mgsupp_ret _ _ hp]; kernel_rfl'
          rw [heq]; exact recvKC_mx3_l (gsupp_mapSamp_bytes32_prim A_G _ hc).le)
        (fun _ hf => recvKC_mx2_r (rootRoC_gsupp (L_rkey := L_rkey) (L_rk := 32) (L_dh := L_x) hf
          (by kernel_exact hdr_le32.1) (by kernel_exact hdhR_len) (by kernel_exact hSt.root_ok)).2.1))
      (fun s hs h => mgsupp_ite _ _ _ h
        (fun _ ht => by
          have heq : rkOut.1.2 = s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 := by rw [mgsupp_ret _ _ ht]; kernel_rfl'
          rw [heq]; exact recvKC_mx3_m (hmatch_ok s hs).2.2.2.2.1)
        (fun _ hf => by
          obtain ⟨_, _, h1⟩ := mgsupp_bind _ _ _ hf; obtain ⟨c, hc, hp⟩ := mgsupp_bind _ _ _ h1
          have heq : rkOut.1.2 = c := by rw [mgsupp_ret _ _ hp]; kernel_rfl'
          rw [heq]; exact recvKC_mx3_l (gsupp_mapSamp_bytes32_prim A_G _ hc).le))
  let rk1V := rkOut.1.1; let ck1_0V := rkOut.1.2; let rootC'V := rkOut.2
  refine mlet_set_zero _ _ _ rk1V (by kernel_rfl') (by kernel_rfl') <|
    mlet_set_zero _ _ _ ck1_0V (by kernel_rfl') (by kernel_rfl') <| mlet_set_zero _ _ _ rootC'V (by kernel_rfl') (by kernel_rfl') ?_
  refine mbind_le (w := w) (sW := sW) _ _ _ (M₁ := M_ckdf_d) ?_ fun mkc hmkc => ?_
  · refine mcaseOpt_zero _ _ _ _ (by kernel_rfl')
      (fun _ => mite_zero _ _ _ _ (by kernel_rfl')
        (fun _ => (msample2_b32_ret_le _ _ (by kernel_rfl')).trans (by dsimp only [M_ckdf_d, S3]; omega))
        (fun _ => (mchainKdf_pair_le B (L := L_ck0_d) _ _ _ (by kernel_rfl') (by kernel_rfl')
          (by kernel_exact hck0_len) fun _ => by kernel_exact hck0_len).trans (by dsimp only [M_ckdf_d, cQ24]; omega)))
      (fun _ _ => mite_zero _ _ _ _ (by kernel_rfl') (fun _ => mret_zero _ _ (by kernel_rfl'))
        (fun _ => (msample2_b32_ret_le _ _ (by kernel_rfl')).trans (by dsimp only [M_ckdf_d, S3]; omega)))
  have hms_len : mkc.1.length ≤ L_ms_d :=
    mgsupp_caseOpt _ _ _ hmkc
      (fun _ hn => mgsupp_ite _ _ _ hn
        (fun _ ht => by
          obtain ⟨ms, hms, h1⟩ := mgsupp_bind _ _ _ ht; obtain ⟨_, _, hp⟩ := mgsupp_bind _ _ _ h1
          have heq : mkc.1 = ms := by rw [mgsupp_ret _ _ hp]; kernel_rfl'
          rw [heq]; exact recvKC_mx3_l (gsupp_mapSamp_bytes32_prim A_G _ hms).le)
        (fun _ hf => by
          obtain ⟨ms, hms, h1⟩ := mgsupp_bind _ _ _ hf; obtain ⟨_, _, hp⟩ := mgsupp_bind _ _ _ h1
          have heq : mkc.1 = ms := by rw [mgsupp_ret _ _ hp]; kernel_rfl'
          rw [heq]; exact recvKC_mx3_r (mgsupp_chainKdfSeed_len_le _ _ hms)))
      (fun s hs h => mgsupp_ite _ _ _ h
        (fun _ ht => by
          have heq : mkc.1 = s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 := by rw [mgsupp_ret _ _ ht]; kernel_rfl'
          rw [heq]; exact recvKC_mx3_m (hmatch_ok s hs).2.2.2.2.2.1)
        (fun _ hf => by
          obtain ⟨ms, hms, h1⟩ := mgsupp_bind _ _ _ hf; obtain ⟨_, _, hp⟩ := mgsupp_bind _ _ _ h1
          have heq : mkc.1 = ms := by rw [mgsupp_ret _ _ hp]; kernel_rfl'
          rw [heq]; exact recvKC_mx3_l (gsupp_mapSamp_bytes32_prim A_G _ hms).le))
  let mkSeedV := mkc.1; let ck1_1V := mkc.2
  refine mlet_set_zero _ _ _ mkSeedV (by kernel_rfl') (by kernel_rfl') <| mlet_set_zero _ _ _ ck1_1V (by kernel_rfl') (by kernel_rfl') ?_
  refine mbind_le (w := w) (sW := sW) _ _ _ (M₁ := M_spqrR)
    (mquery_spqrInitRecv_zero B 32 authMaxWireLen (L₁ := 32) (L₂ := L_msg) _ _ (by kernel_rfl') (by kernel_exact hdr_le32.2.2) (by kernel_exact hPqMsg))
    fun sp? hsp? => ?_
  refine mlet_zero _ _ _ (by kernel_rfl') fun _ => mcaseOpt_zero _ _ _ _ (by kernel_rfl') (fun _ => mret_zero _ _ (by kernel_rfl')) fun sp hsp => ?_
  have hsalt_len : Option.elim sp.2 0 List.length ≤ L_spR :=
    mgsupp_spqrInitRecv_len_le 32 authMaxWireLen _ _ hsp? (show sp? = some (sp.1, sp.2) by rw [← hsp]; rfl)
  let spqrSalt?V := sp.2
  refine mlet_set_zero _ _ _ spqrSalt?V (by kernel_rfl') (by kernel_rfl') ?_
  refine mlet_le_free (w := w) (sW := sW) _ _ _ (M₀ := M_sameMk)
    (exprWork_recvSameMkE_le (L_pk := max L_pk 932068) hw _ _ _ _ hsalt_len fun s hs => (hmatch_ok s hs).2.1) fun _ => ?_
  refine mbind_le (w := w) (sW := sW) _ _ _ (M₁ := M_mkOut) ?_ fun mkOut hmkOut => ?_
  · refine mcaseOpt_zero _ _ _ _ (by kernel_rfl')
      (fun _ => mite_zero _ _ _ _ (by kernel_rfl')
        (fun _ => (msample_ret_le .msgKeys80 _ _ (by kernel_rfl')).trans (by dsimp only [M_mkOut, S3]; omega))
        (fun _ => (mbind_le (w := w) (sW := sW) _ _ _ (M₂ := 0)
          (mquery_deriveMsgKeys_zero B 32 (L₁ := L_ms_d) (L₂ := L_spR) _ _ (by kernel_rfl') (by kernel_exact hms_len) (by kernel_exact hsalt_len))
          fun _ _ => mret_zero _ _ (by kernel_rfl')).trans (by dsimp only [M_mkOut, cQ24]; omega)))
      (fun _ _ => mite_zero _ _ _ _ (by kernel_rfl') (fun _ => mret_zero _ _ (by kernel_rfl')) fun _ =>
        mite_zero _ _ _ _ (by kernel_rfl')
          (fun _ => mlet_zero _ _ _ (by kernel_rfl') fun _ =>
            (mcaseOpt_le _ _ _ _ (Me := K_on * (76 * max L_pk 932068 + 76 * L_spR + 25000)) (M := S3) ?_
              (fun _ => msample_ret_le .msgKeys80 _ _ (by kernel_rfl')) (fun _ _ => mret_zero _ _ (by kernel_rfl'))).trans
              (by dsimp only [M_mkOut, S3]; omega))
          (fun _ => (msample_ret_le .msgKeys80 _ _ (by kernel_rfl')).trans (by dsimp only [M_mkOut, S3]; omega)))
    change 0 + loopX K_on fhstV.2.2.1 _ ≤ K_on * (76 * max L_pk 932068 + 76 * L_spR + 25000); rw [Nat.zero_add]
    refine loopX_le_mul K_on fhstV.2.2.1 _ _ fun e he => ?_
    have he_salt : Option.elim e.1.2 0 List.length ≤ max L_pk 932068 := (hSt.mkCache_ok e (List.mem_of_mem_take he)).1
    exact (exprWork_and_zero_left _ _ _ (by kernel_rfl') (exprWork_sameSaltKeyE_le hw _ _ _ (by kernel_rfl') (by kernel_rfl'))).trans
      (by kernel_change 76 * Option.elim e.1.2 0 List.length + 76 * Option.elim sp.2 0 List.length + 25000 ≤ 76 * max L_pk 932068 + 76 * L_spR + 25000; omega)
  have hmks_len : mkOut.1.1.length ≤ L_mk_d ∧ mkOut.1.2.1.length ≤ L_mk_d ∧ mkOut.1.2.2.length ≤ L_mk_d :=
    mgsupp_caseOpt _ _ _ hmkOut
      (fun _ hn => mgsupp_ite _ _ _ hn
        (fun _ ht => by
          obtain ⟨mk, hmk, hp⟩ := mgsupp_bind _ _ _ ht; have heq : mkOut.1 = mk := by rw [mgsupp_ret _ _ hp]; kernel_rfl'
          rw [heq]; exact recvKC_mk80 (gsupp_mapSamp_msgKeys80_prim A_G _ hmk))
        (fun _ hf => by
          obtain ⟨mk, hmk, hp⟩ := mgsupp_bind _ _ _ hf; have heq : mkOut.1 = mk := by rw [mgsupp_ret _ _ hp]; kernel_rfl'
          obtain ⟨h1, h2, h3⟩ := mgsupp_deriveMsgKeys_len_le 32 _ _ hmk; rw [heq]; exact ⟨recvKC_mx3_r h1, recvKC_mx3_r h2, recvKC_mx3_r h3⟩))
      (fun s hs h => mgsupp_ite _ _ _ h
        (fun _ ht => by
          have heq : mkOut.1 = s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 := by rw [mgsupp_ret _ _ ht]; kernel_rfl'
          obtain ⟨_, _, _, _, _, _, _, h8, h9, h10⟩ := hmatch_ok s hs; rw [heq]; exact ⟨recvKC_mx3_m h8, recvKC_mx3_m h9, recvKC_mx3_m h10⟩)
        (fun _ hf => mgsupp_ite _ _ _ hf
          (fun _ ht2 => mgsupp_let_free _ _ _ ht2 fun _ ht3 => mgsupp_caseOpt _ _ _ ht3
            (fun _ hn3 => by
              obtain ⟨mk, hmk, hp⟩ := mgsupp_bind _ _ _ hn3; have heq : mkOut.1 = mk := by rw [mgsupp_ret _ _ hp]; kernel_rfl'
              rw [heq]; exact recvKC_mk80 (gsupp_mapSamp_msgKeys80_prim A_G _ hmk))
            (fun e he3 hs3 => by
              have heq : mkOut.1 = e.2.2 := by rw [mgsupp_ret _ _ hs3]; kernel_rfl'
              obtain ⟨_, h1, h2, h3⟩ := hSt.mkCache_ok e (eFind_mem_of_some' K_on fhstV.2.2.1 _ he3)
              rw [heq]; exact ⟨recvKC_mx3_m h1, recvKC_mx3_m h2, recvKC_mx3_m h3⟩))
          (fun _ hf2 => by
            obtain ⟨mk, hmk, hp⟩ := mgsupp_bind _ _ _ hf2; have heq : mkOut.1 = mk := by rw [mgsupp_ret _ _ hp]; kernel_rfl'
            rw [heq]; exact recvKC_mk80 (gsupp_mapSamp_msgKeys80_prim A_G _ hmk))))
  let mksV := mkOut.1
  refine mlet_set_zero _ _ _ mksV (by kernel_rfl') (by kernel_rfl') <| mlet_zero _ _ _ (by kernel_rfl') fun _ => ?_
  refine mlet_le_eq (w := w) (sW := sW) _ _ _ (M₀ := M_ad_d) ?_ fun ad had_eq => ?_
  · refine le_trans ?_ (by kernel_change 500 * (hdrV.1.length + kPair.2.2.1.length + msgV.2.1.length + msgV.2.2.1.length) + 50000 ≤ M_ad_d; dsimp only [M_ad_d]; omega)
    exact exprWork_firstMsgADE_le hw _ _ _ _ _ (by kernel_rfl') (by kernel_rfl') (by kernel_rfl') (by kernel_rfl')
  have had_len : ad.length ≤ L_ad_d := by
    rw [had_eq]; exact (firstMsgADE_len_le _ _ _ _ _).trans
      (by kernel_change hdrV.1.length + kPair.2.2.1.length + 2 * msgV.2.1.length + 2 * msgV.2.2.1.length + 20 ≤ L_ad_d; omega)
  refine mlet_zero _ _ _ (by kernel_rfl') fun _ => mbind_le (w := w) (sW := sW) _ _ _ (M₁ := M_dec) ?_ fun _ _ => ?_
  · refine mite_zero _ _ _ _ (by kernel_rfl')
      (fun _ => mret_le _ _ ((exprWork_recvMatchedDecE_le (L_ad := L_ad_d) (L_ct := L_msg) _ _ _ _
        (by kernel_exact had_len) (by kernel_exact hAeadCt)).trans (by dsimp only [M_dec]; omega)))
      (fun _ => mite_zero _ _ _ _ (by kernel_rfl') (fun _ => mret_zero _ _ (by kernel_rfl'))
        (fun _ => (mquery_aeadDec_zero B 8318 authMaxWireLen authMaxWireLen
          (Lk₁ := L_mk_d) (Lk₂ := L_mk_d) (Lk₃ := L_mk_d) (Lad := L_ad_d) (Lct := L_msg) _ _
          (by kernel_rfl') (by kernel_exact hmks_len.1) (by kernel_exact hmks_len.2.1)
          (by kernel_exact hmks_len.2.2) (by kernel_exact had_len) (by kernel_exact hAeadCt)).trans (by dsimp only [M_dec]; omega)))
  refine mcaseOpt_zero _ _ _ _ (by kernel_rfl') (fun _ => mret_zero _ _ (by kernel_rfl')) fun _ _ => ?_
  refine mbind_le (w := w) (sW := sW) _ _ _ (M₁ := M_fhC)
    ((findHonestC_dynX_le B S K_on (L_ik := 32) (L_pk := L_pk) _ _ _ (by kernel_rfl') (by kernel_exact hhdrIk_len) (by kernel_exact hPrin2)).trans
      (Nat.mul_le_mul_right Q_fhC_iter (Nat.min_le_left K_on S.N_dh))) fun _ _ =>
    mlet_zero _ _ _ (by kernel_rfl') fun _ => mlet_zero _ _ _ (by kernel_rfl') fun _ =>
    mlet_zero _ _ _ (zeroWorkB_recvBaseUpd K_on opk _ _ _ _ _ _) fun _ => mret_zero _ _ (by kernel_rfl')
end

private theorem elim_fst_some_ro {α β : Type} {m : Option (α × β)} {s : α}
    (h : (Option.elim m none fun p => some p.1) = some s) : ∃ p, m = some p ∧ p.1 = s := by
  cases m with | none => cases h | some p => exact ⟨p, rfl, Option.some.inj h⟩

attribute [local irreducible] Computational.Proofs.WordRAM.Compile.Interface.gsupp _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.koskSenderOkC _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.findHonestC _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.matchIdealHC in
/-- `gsupp` RO/root-RO head-key length walk over `cpaRecvKC`. -/
theorem cpaRecvKC_gsupp_ro_heads (S : Setup) (K_on K_ro : Nat) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)} [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] [h₃ : Ext Γ₃ Δ]
    (fhst : Var Γ₁ authHybridStateFixedTy) (x : Var Γ₂ recvQTy) (sh : Var Γ₃ idealShadowTy)
    (ρ : Env (embedCtx Δ)) {L_pk L_kem L_key L_rkey : Nat}
    (hSt : CpaStateBnd L_pk L_kem L_key L_rkey (ρ.get (embedVar (h₁.wk fhst))) (ρ.get (embedVar (h₃.wk sh))))
    {rsf : (embedTy RSF).denote}
    (hrsf : rsf ∈ gsupp pqAuthPrimIface (nativeAnsAG pqAuthPrimAnsBridge capG)
      (wireEval (mapComp tlAuthPrim (cpaRecvKC S K_on K_ro opk fhst x sh)) ρ)) :
    let L_x := capG (.inl .x25519) / 9; let L_sec_d := 32 + 4 * L_x + capG (.inl .kemDecaps) / 9
    (∀ hd, (stRoOf rsf.2.1.1).head? = some hd → hd.1.length ≤ max L_key L_sec_d) ∧
    (∀ hd, (stRootOf rsf.2.1.1).head? = some hd → hd.1.1.length ≤ max L_rkey 32 ∧ hd.1.2.length ≤ max L_rkey L_x) := by
  intro L_x L_sec_d
  let fhstV := ρ.get (embedVar (h₁.wk fhst)); let shV := ρ.get (embedVar (h₃.wk sh)); set stV := fhstV.1.1
  have hInit : (∀ hd, (stRoOf stV).head? = some hd → hd.1.length ≤ max L_key L_sec_d) ∧
      (∀ hd, (stRootOf stV).head? = some hd → hd.1.1.length ≤ max L_rkey 32 ∧ hd.1.2.length ≤ max L_rkey L_x) :=
    ⟨fun hd h => (hSt.ro_ok hd (List.mem_of_head? h)).1.trans (Nat.le_max_left _ _),
     fun hd h => ⟨(hSt.root_ok hd (List.mem_of_head? h)).1.trans (Nat.le_max_left _ _),
                  (hSt.root_ok hd (List.mem_of_head? h)).2.1.trans (Nat.le_max_left _ _)⟩⟩
  dsimp only [cpaRecvKC] at hrsf
  refine mgsupp_let_set _ _ ρ fhstV.1 (by kernel_rfl) hrsf fun hrsf => mgsupp_let_set _ _ _ stV (by kernel_rfl) hrsf fun hrsf =>
    mgsupp_let_free _ _ _ hrsf fun _ hrsf => mgsupp_let_eq _ _ _ hrsf fun noneRc hnr hrsf => ?_
  have hEarly : ∀ {Γ' : List (Ty pqSig)} {ρ' : Env (embedCtx Γ')} {en : Expr pqxdhOps Γ' RSF},
      rsf ∈ gsupp pqAuthPrimIface (nativeAnsAG pqAuthPrimAnsBridge capG) (wireEval (mapComp tlAuthPrim (.ret en)) ρ') →
      (mapExpr en).eval ρ' = noneRc →
      (∀ hd, (stRoOf rsf.2.1.1).head? = some hd → hd.1.length ≤ max L_key L_sec_d) ∧
      (∀ hd, (stRootOf rsf.2.1.1).head? = some hd → hd.1.1.length ≤ max L_rkey 32 ∧ hd.1.2.length ≤ max L_rkey L_x) := by
    intro _ _ _ hret hen; have hst_eq : rsf.2.1.1 = stV := by rw [mgsupp_ret _ _ hret, hen, hnr]; rfl
    rw [hst_eq]; kernel_exact hInit
  mgsupp_peel_binds 17 hrsf using (intro h; exact hEarly h (by kernel_rfl))
  refine mgsupp_bind_k _ _ _ hrsf fun ss? hss? hrsf =>
    mgsupp_caseOpt _ _ _ hrsf (fun _ h => hEarly h (by kernel_rfl)) fun ss hss hrsf => ?_
  have hss_len := mgsupp_kemDecaps_len_le _ _ hss? (by rw [← hss]; rfl)
  refine mgsupp_let_free _ _ _ hrsf fun _ hrsf => mgsupp_let_eq _ _ _ hrsf fun hstDec hhstDec hrsf => ?_
  have hhstDec_base : hstDec.1 = stV := by rw [hhstDec]; rfl
  refine mgsupp_bind_k _ _ _ hrsf fun dh1 hdh1 hrsf => mgsupp_bind_k _ _ _ hrsf fun dh2 hdh2 hrsf =>
    mgsupp_bind_k _ _ _ hrsf fun dh3 hdh3 hrsf => mgsupp_bind_k _ _ _ hrsf fun dh4? hdh4? hrsf =>
    mgsupp_let_eq _ _ _ hrsf fun secrets hsec_eq hrsf => ?_
  have h1 := mgsupp_x25519_len_le _ _ hdh1; have h2 := mgsupp_x25519_len_le _ _ hdh2; have h3 := mgsupp_x25519_len_le _ _ hdh3
  have hdh4?_len : Option.elim dh4? 0 List.length ≤ L_x :=
    mgsupp_caseOpt _ _ _ hdh4? (fun _ hn => by obtain rfl := mgsupp_ret _ _ hn; exact Nat.zero_le _) fun _ _ hs =>
      mgsupp_bind_k _ _ _ hs fun dh4 hdh4 hp => by obtain rfl := mgsupp_ret _ _ hp; exact mgsupp_x25519_len_le _ _ hdh4
  have hsec_len : secrets.length ≤ L_sec_d := by
    rw [hsec_eq, buildSecretsE_len_le]; change 32 + dh1.length + dh2.length + dh3.length + Option.elim dh4? 0 List.length + ss.length ≤ L_sec_d; omega
  mgsupp_peel_binds 8 hrsf
  refine mgsupp_bind_k _ _ _ hrsf fun m2 hm2 hrsf => ?_
  have hmatch_dr : ∀ s, (Option.elim m2 none fun p => some p.1) = some s → DrKeyLe32 s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 := fun s hc => by
    obtain ⟨p, hp, hps⟩ := elim_fst_some_ro hc; rw [hp] at hm2; rw [← hps]
    exact (hSt.sh_ok p (List.mem_of_mem_take (gsupp_findML_mem _ _ _ p hm2))).2.2.2.2.2.1
  refine mgsupp_let_set _ _ _ (Option.elim m2 none fun p => some p.1) (by rcases m2 <;> rfl) hrsf fun hrsf =>
    mgsupp_bind_k _ _ _ hrsf fun drOut hdrOut hrsf => ?_
  have hdr_ok : DrKeyLe32 drOut.1 ∧ ∀ hd, drOut.2.head? = some hd → hd.1.length ≤ max L_key L_sec_d :=
    mgsupp_caseOpt _ _ _ hdrOut
      (fun _ hn => mgsupp_ite _ _ _ hn
        (fun _ ht => mgsupp_bind_k _ _ _ ht fun dk hdk hp => by rw [mgsupp_ret _ _ hp]; kernel_exact (And.intro (gsupp_mapSamp_drKey96_prim _ _ hdk).toLe32 hInit.1))
        (fun _ hf => by kernel_exact hkdfRoC_gsupp (L_key := L_key) (L_sec := L_sec_d) hf (by kernel_exact hsec_len) (by kernel_exact hSt.ro_ok)))
      (fun s hs h => by rw [mgsupp_ret _ _ h]; kernel_exact (And.intro (hmatch_dr s (by kernel_exact hs)) hInit.1))
  refine mgsupp_let_set _ _ _ drOut.1 (by kernel_rfl) hrsf fun hrsf => mgsupp_let_set _ _ _ drOut.2 (by kernel_rfl) hrsf fun hrsf =>
    mgsupp_bind_k _ _ _ hrsf fun dhR hdhR hrsf => mgsupp_bind_k _ _ _ hrsf fun _ _ hrsf => mgsupp_bind_k _ _ _ hrsf fun rkOut hrkOut hrsf => ?_
  have hdhR_len : dhR.length ≤ L_x := mgsupp_x25519_len_le _ _ hdhR
  have hrk_ok : ∀ hd, rkOut.2.head? = some hd → hd.1.1.length ≤ max L_rkey 32 ∧ hd.1.2.length ≤ max L_rkey L_x :=
    mgsupp_caseOpt _ _ _ hrkOut
      (fun _ hn => mgsupp_ite _ _ _ hn
        (fun _ ht => mgsupp_bind_k _ _ _ ht fun _ _ h1 => mgsupp_bind_k _ _ _ h1 fun _ _ hp => by rw [mgsupp_ret _ _ hp]; kernel_exact hInit.2)
        (fun _ hf => by kernel_exact (rootRoC_gsupp (L_rkey := L_rkey) (L_rk := 32) (L_dh := L_x) hf
          (by kernel_exact hdr_ok.1.1) (by kernel_exact hdhR_len) (by kernel_exact hSt.root_ok)).2.2))
      (fun _ _ h => mgsupp_ite _ _ _ h (fun _ ht => by rw [mgsupp_ret _ _ ht]; kernel_exact hInit.2)
        fun _ hf => mgsupp_bind_k _ _ _ hf fun _ _ h1 => mgsupp_bind_k _ _ _ h1 fun _ _ hp => by rw [mgsupp_ret _ _ hp]; kernel_exact hInit.2)
  refine mgsupp_let_set _ _ _ rkOut.1.1 (by kernel_rfl) hrsf fun hrsf => mgsupp_let_set _ _ _ rkOut.1.2 (by kernel_rfl) hrsf fun hrsf =>
    mgsupp_let_set _ _ _ rkOut.2 (by kernel_rfl) hrsf fun hrsf => ?_
  mgsupp_peel_binds 4 hrsf
  refine mgsupp_let_eq _ _ _ hrsf fun hstDecV hhstDecV hrsf => ?_
  have hhstDecV_base : hstDecV.1 = stV := by rw [hhstDecV]; exact hhstDec_base
  refine mgsupp_caseOpt _ _ _ hrsf
    (fun _ hn => by
      have hb_eq : rsf.2.1.1 = stV := by rw [mgsupp_ret _ _ hn, ahsfMk_hst_base_eval]; exact hhstDecV_base
      rw [hb_eq]; kernel_exact hInit) fun _ _ hrsf => ?_
  mgsupp_peel_binds 6 hrsf
  refine mgsupp_let_eq _ _ _ hrsf fun noneDec hnd hrsf => mgsupp_bind_k _ _ _ hrsf fun _ _ hrsf =>
    mgsupp_caseOpt _ _ _ hrsf (fun _ hn => by
      have h1 : rsf = noneDec := mgsupp_ret _ _ hn
      have hb_eq : rsf.2.1.1 = stV := by rw [h1, hnd, ahsfMk_hst_base_eval]; exact hhstDecV_base
      rw [hb_eq]; kernel_exact hInit) fun _ _ hrsf => ?_
  mgsupp_peel_binds 3 hrsf
  refine mgsupp_let_eq _ _ _ hrsf fun base' hbase' hrsf => ?_
  have hb_eq : rsf.2.1.1 = base' := by rw [mgsupp_ret _ _ hrsf, ahsfMk_ahsUpd_base_eval]; rfl
  obtain ⟨hro_eq, hroot_eq⟩ := stRoRoot_if_stUpd hbase'
  change stRoOf base' = drOut.2 at hro_eq; change stRootOf base' = rkOut.2 at hroot_eq
  rw [hb_eq, hro_eq, hroot_eq]; kernel_exact (And.intro hdr_ok.2 hrk_ok)

end OnlineHelpers

/-! ### `AuthQuery` Wire Byte-Length Extraction (`≤ n / 9` for all byte-blob fields) -/

private theorem pkbi_bytesLe_of_enc {bu : PreKeyBundleInput} {L : Nat}
    (h : (BitCodec.encode bu).length ≤ 9 * L + 8) :
    bu.ikB.length ≤ L ∧ bu.spkB.length ≤ L ∧ bu.spkSig.length ≤ L ∧
      (∀ o, bu.opkB? = some o → o.2.length ≤ L) ∧ bu.pqspkB.length ≤ L ∧ bu.pqspkSig.length ≤ L := by
  change (BitCodec.encode bu.ikB ++ BitCodec.encode bu.spkId ++ BitCodec.encode bu.spkB ++
    BitCodec.encode bu.spkSig ++ BitCodec.encode bu.opkB? ++ BitCodec.encode bu.pqspkId ++
    BitCodec.encode bu.pqspkB ++ BitCodec.encode bu.pqspkSig).length ≤ _ at h
  simp only [List.length_append] at h
  have := bytes_encode_length bu.ikB; have := bytes_encode_length bu.spkB; have := bytes_encode_length bu.spkSig
  have := bytes_encode_length bu.pqspkB; have := bytes_encode_length bu.pqspkSig
  refine ⟨by omega, by omega, by omega, fun o ho => ?_, by omega, by omega⟩
  have hopk : (BitCodec.encode (some o)).length = 1 + (BitCodec.encode o.1).length + (BitCodec.encode o.2).length := by
    change (true :: (BitCodec.encode o.1 ++ BitCodec.encode o.2)).length = _; rw [List.length_cons, List.length_append]; omega
  rw [ho, hopk, bytes_encode_length o.2] at h; omega

private theorem pkm_bytesLe_of_enc' {msg : PreKeyMsg} {L : Nat}
    (h : (BitCodec.encode msg).length ≤ 9 * L + 8) :
    msg.hdr.kemCt.length ≤ L ∧ msg.pqRatchetMsg.length ≤ L ∧ msg.aeadCt.length ≤ L := by
  change ((BitCodec.encode msg.hdr.ikAPk ++ BitCodec.encode msg.hdr.ekAPk ++ BitCodec.encode msg.hdr.spkId ++
    BitCodec.encode msg.hdr.opkId? ++ BitCodec.encode msg.hdr.pqspkId ++ BitCodec.encode msg.hdr.kemCt) ++
    BitCodec.encode msg.ephAPk ++ BitCodec.encode msg.pqRatchetMsg ++ BitCodec.encode msg.aeadCt).length ≤ _ at h
  simp only [List.length_append] at h
  have := bytes_encode_length msg.hdr.kemCt; have := bytes_encode_length msg.pqRatchetMsg; have := bytes_encode_length msg.aeadCt
  omega

/-- Every byte-blob inside `t : AuthQuery S` has byte length `≤ n / 9` whenever
`((authGame S).encQ t).length ≤ n`. -/
theorem authQ_all_blobs_le {S : Setup} {n : Nat} (t : AuthQuery S)
    (hn : ((authGame S).encQ t).length ≤ n) :
    (∀ u i bu m0 m1, t = .sendOPK u i bu m0 m1 →
      bu.ikB.length ≤ n / 9 ∧ bu.spkB.length ≤ n / 9 ∧ bu.spkSig.length ≤ n / 9 ∧
        (∀ o, bu.opkB? = some o → o.2.length ≤ n / 9) ∧
        bu.pqspkB.length ≤ n / 9 ∧ bu.pqspkSig.length ≤ n / 9 ∧ m0.length ≤ n / 9 ∧ m1.length ≤ n / 9) ∧
    (∀ u i bu m0 m1, t = .sendNoOPK u i bu m0 m1 →
      bu.ikB.length ≤ n / 9 ∧ bu.spkB.length ≤ n / 9 ∧ bu.spkSig.length ≤ n / 9 ∧
        (∀ o, bu.opkB? = some o → o.2.length ≤ n / 9) ∧
        bu.pqspkB.length ≤ n / 9 ∧ bu.pqspkSig.length ≤ n / 9 ∧ m0.length ≤ n / 9 ∧ m1.length ≤ n / 9) ∧
    (∀ k j o msg, t = .recvOPK k j o msg →
      msg.hdr.kemCt.length ≤ n / 9 ∧ msg.pqRatchetMsg.length ≤ n / 9 ∧ msg.aeadCt.length ≤ n / 9) ∧
    (∀ k j l msg, t = .recvNoOPK k j l msg →
      msg.hdr.kemCt.length ≤ n / 9 ∧ msg.pqRatchetMsg.length ≤ n / 9 ∧ msg.aeadCt.length ≤ n / 9) ∧
    (∀ sec, t = .roQuery sec → sec.length ≤ n / 9) ∧
    (∀ rk dh, t = .roRootQuery rk dh → rk.length + dh.length ≤ n / 9) := by
  have henc : (BitCodec.encode t).length ≤ 9 * (n / 9) + 8 := by change ((authGame S).encQ t).length ≤ _; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro u i bu m0 m1 rfl
    change (BitCodec.encode (4 : Nat) ++ BitCodec.encode u ++ BitCodec.encode i ++ BitCodec.encode bu ++ BitCodec.encode m0 ++ BitCodec.encode m1).length ≤ _ at henc
    simp only [List.length_append] at henc; have := bytes_encode_length m0; have := bytes_encode_length m1
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := pkbi_bytesLe_of_enc (L := n / 9) (bu := bu) (by omega)
    exact ⟨h1, h2, h3, h4, h5, h6, by omega, by omega⟩
  · rintro u i bu m0 m1 rfl
    change (BitCodec.encode (5 : Nat) ++ BitCodec.encode u ++ BitCodec.encode i ++ BitCodec.encode bu ++ BitCodec.encode m0 ++ BitCodec.encode m1).length ≤ _ at henc
    simp only [List.length_append] at henc; have := bytes_encode_length m0; have := bytes_encode_length m1
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := pkbi_bytesLe_of_enc (L := n / 9) (bu := bu) (by omega)
    exact ⟨h1, h2, h3, h4, h5, h6, by omega, by omega⟩
  · rintro k j o msg rfl
    change (BitCodec.encode (6 : Nat) ++ BitCodec.encode k ++ BitCodec.encode j ++ BitCodec.encode o ++ BitCodec.encode msg).length ≤ _ at henc
    simp only [List.length_append] at henc; exact pkm_bytesLe_of_enc' (L := n / 9) (msg := msg) (by omega)
  · rintro k j l msg rfl
    change (BitCodec.encode (7 : Nat) ++ BitCodec.encode k ++ BitCodec.encode j ++ BitCodec.encode l ++ BitCodec.encode msg).length ≤ _ at henc
    simp only [List.length_append] at henc; exact pkm_bytesLe_of_enc' (L := n / 9) (msg := msg) (by omega)
  · rintro sec rfl
    change (BitCodec.encode (8 : Nat) ++ BitCodec.encode sec).length ≤ _ at henc
    simp only [List.length_append] at henc; have := bytes_encode_length sec; omega
  · rintro rk dh rfl
    change (BitCodec.encode (9 : Nat) ++ BitCodec.encode rk ++ BitCodec.encode dh).length ≤ _ at henc
    simp only [List.length_append] at henc; have := bytes_encode_length rk; have := bytes_encode_length dh; omega

/-! ### Dispatched `cpaKindHandlePreC_dynX_le` & `cpaKindHandlePostC_dynX_le` -/

section Dispatches
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (authHybridStateFixedTy authRespTy idealShadowTy
  sendQTy recvQTy RSF v letV bindV caseSumV aNone)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthAead (cpaStTy cpaChOutTy cpaPayloadTy)

private theorem mletV_zero {w sW : Nat} {A : AnsPred pqAuthPrimIface} {qW : (g : AuthPTag) → g.dom.denote → Nat}
    {Γ : List (Ty pqSig)} {a b : Ty pqSig} {e : Expr pqxdhOps Γ a}
    {f : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) b} {ρ : Env (embedCtx Γ)} {M : Nat}
    (hz : ZeroWorkB (mapExpr e) = true)
    (hk : ∀ x : (embedTy a).denote, dynX (I := pqAuthPrimIface) A (pqAuthSiteD w sW qW) (mapComp tlAuthPrim (f .zero)) (econs x ρ) ≤ M) :
    dynX (I := pqAuthPrimIface) A (pqAuthSiteD w sW qW) (mapComp tlAuthPrim (letV e f)) ρ ≤ M :=
  mlet_free e (f .zero) ρ (exprWork_of_zeroWorkB (mapExpr e) hz ρ) hk

private theorem mletV_set_zero {w sW : Nat} {A : AnsPred pqAuthPrimIface} {qW : (g : AuthPTag) → g.dom.denote → Nat}
    {Γ : List (Ty pqSig)} {a b : Ty pqSig} {e : Expr pqxdhOps Γ a}
    {f : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) b} {ρ : Env (embedCtx Γ)} {M : Nat}
    (v0 : (embedTy a).denote) (hv : (mapExpr e).eval ρ = v0) (hz : ZeroWorkB (mapExpr e) = true)
    (hk : dynX (I := pqAuthPrimIface) A (pqAuthSiteD w sW qW) (mapComp tlAuthPrim (f .zero)) (econs v0 ρ) ≤ M) :
    dynX (I := pqAuthPrimIface) A (pqAuthSiteD w sW qW) (mapComp tlAuthPrim (letV e f)) ρ ≤ M :=
  mlet_set e (f .zero) ρ v0 hv (exprWork_of_zeroWorkB (mapExpr e) hz ρ) hk

private theorem mbindV_le {w sW : Nat} {A : AnsPred pqAuthPrimIface} {qW : (g : AuthPTag) → g.dom.denote → Nat}
    {Γ : List (Ty pqSig)} {a b : Ty pqSig} {c : Comp pqxdhOps pqPrimIface Γ a}
    {f : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) b} {ρ : Env (embedCtx Γ)} {M₁ M₂ : Nat}
    (hc : dynX (I := pqAuthPrimIface) A (pqAuthSiteD w sW qW) (mapComp tlAuthPrim c) ρ ≤ M₁)
    (hk : ∀ x ∈ gsupp pqAuthPrimIface A (wireEval (mapComp tlAuthPrim c) ρ),
      dynX (I := pqAuthPrimIface) A (pqAuthSiteD w sW qW) (mapComp tlAuthPrim (f .zero)) (econs x ρ) ≤ M₂) :
    dynX (I := pqAuthPrimIface) A (pqAuthSiteD w sW qW) (mapComp tlAuthPrim (bindV c f)) ρ ≤ M₁ + M₂ :=
  mbind_le c (f .zero) ρ hc hk

private theorem mcaseSumV_zero {w sW : Nat} {A : AnsPred pqAuthPrimIface} {qW : (g : AuthPTag) → g.dom.denote → Nat}
    {Γ : List (Ty pqSig)} {a b t : Ty pqSig} {s : Expr pqxdhOps Γ (.sum a b)}
    {fl : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) t}
    {fr : Var (b :: Γ) b → Comp pqxdhOps pqPrimIface (b :: Γ) t} {ρ : Env (embedCtx Γ)} {M : Nat}
    (hs : ZeroWorkB (mapExpr s) = true)
    (hl : ∀ v0 : (embedTy a).denote, (mapExpr s).eval ρ = .inl v0 →
      dynX (I := pqAuthPrimIface) A (pqAuthSiteD w sW qW) (mapComp tlAuthPrim (fl .zero)) (econs v0 ρ) ≤ M)
    (hr : ∀ v0 : (embedTy b).denote, (mapExpr s).eval ρ = .inr v0 →
      dynX (I := pqAuthPrimIface) A (pqAuthSiteD w sW qW) (mapComp tlAuthPrim (fr .zero)) (econs v0 ρ) ≤ M) :
    dynX (I := pqAuthPrimIface) A (pqAuthSiteD w sW qW) (mapComp tlAuthPrim (caseSumV s fl fr)) ρ ≤ M :=
  mcaseSum_zero s (fl .zero) (fr .zero) ρ hs hl hr

attribute [local irreducible] Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH.cpaRecvKC Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.syncFixedShadowRespC in
private theorem cpaRecvArmC_dynX_le {w sW : Nat} {capG : AuthPTag → Nat}
    {qW : (g : AuthPTag) → g.dom.denote → Nat} (B : CpaQueryBnd qW)
    (hw : 64 ≤ w) (S : Setup) (F : AuthKindFuels) (opk : Bool) {Γ : List (Ty pqAtomicSig)}
    (x : authRecvQAtomicTy.denote) (s : (Ty.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA).denote)
    (ρ : Env Γ) {L_pk L_kem L_key L_rkey L_msg : Nat}
    (hSt : CpaStateBnd L_pk L_kem L_key L_rkey s.1.1.2.2 s.2)
    (hKemCt : x.2.2.2.1.2.2.2.2.2.length ≤ L_msg) (hPqMsg : x.2.2.2.2.2.1.length ≤ L_msg) (hAeadCt : x.2.2.2.2.2.2.length ≤ L_msg) :
    let L_x := capG (.inl .x25519) / 9; let L_sec_d := 32 + 4 * L_x + capG (.inl .kemDecaps) / 9
    dynX (I := pqAuthPrimIface) (nativeAnsAG pqAuthPrimAnsBridge capG) (pqAuthSiteD w sW (cpaCanonQW B))
      (cpaRecvArmC S F opk) (.cons x (.cons s ρ)) ≤
      cpaRecvX w sW capG B.κq B.capQ B.cQ F.K_on F.K_ro L_pk L_kem L_rkey L_msg +
        cpaSyncX w F.K_cap (max L_key L_sec_d) (max L_rkey 32) (max L_rkey L_x) := by
  intro L_x L_sec_d; let A_G := nativeAnsAG pqAuthPrimAnsBridge capG; let W_G := pqAuthSiteD w sW (cpaCanonQW B)
  dsimp only [cpaRecvArmC]
  refine (dynX_shadowBind2C_le (A := A_G) (W := W_G) _ _ _ x s ρ
    (M₁ := cpaRecvX w sW capG B.κq B.capQ B.cQ F.K_on F.K_ro L_pk L_kem L_rkey L_msg)
    (M₂ := cpaSyncX w F.K_cap (max L_key L_sec_d) (max L_rkey 32) (max L_rkey L_x))
    (M₃ := 0) ?_ ?_ (fun _ _ _ _ => Nat.le_of_eq rfl)).trans (by omega)
  · refine (dynX_liftAuthPrim1_le (A := A_G) (W := W_G) _ _ _ (Me := 0)
      (Mc := cpaRecvX w sW capG B.κq B.capQ B.cQ F.K_on F.K_ro L_pk L_kem L_rkey L_msg + 0) le_rfl ?_).trans (by omega)
    change dynX (I := pqAuthPrimIface) A_G W_G (mapComp tlAuthPrim _)
      (econs (a := .prod (.prod authHybridStateFixedTy recvQTy) idealShadowTy) ((s.1.1.2.2, x), s.2) enil) ≤ _
    refine mletV_set_zero s.1.1.2.2 rfl rfl <| mletV_set_zero x rfl rfl <| mletV_set_zero s.2 rfl rfl <|
      mbindV_le (w := w) (sW := sW) (cpaRecvKC_dynX_le B hw S F.K_on F.K_ro opk _ _ _ _ hSt hKemCt hPqMsg hAeadCt)
        (fun _ _ => mret_zero _ _ rfl)
  · intro p hp; rw [gsupp_liftAuthPrim1_eq] at hp
    change p ∈ gsupp pqAuthPrimIface A_G (wireEval (mapComp tlAuthPrim (t := .prod RSF idealShadowTy) _)
      (econs (a := .prod (.prod authHybridStateFixedTy recvQTy) idealShadowTy) ((s.1.1.2.2, x), s.2) enil)) at hp
    have hp_heads : (∀ hd, (stRoOf p.1.2.1.1).head? = some hd → hd.1.length ≤ max L_key L_sec_d) ∧
        (∀ hd, (stRootOf p.1.2.1.1).head? = some hd → hd.1.1.length ≤ max L_rkey 32 ∧ hd.1.2.length ≤ max L_rkey L_x) :=
      mgsupp_letV_set hp s.1.1.2.2 rfl fun hp => mgsupp_letV_set hp x rfl fun hp => mgsupp_letV_set hp s.2 rfl fun hp => by
        obtain ⟨r, hr, hp_ret⟩ := mgsupp_bindV hp; obtain rfl := mgsupp_ret _ _ hp_ret
        exact cpaRecvKC_gsupp_ro_heads S F.K_on F.K_ro opk _ _ _ _ hSt hr
    exact syncFixedShadowRespC_dynX_le A_G (cpaCanonQW B) F.K_cap .v0 (.snd .v2)
      (.cons p.1 (.cons x (.cons s.1 ρ))) rfl rfl hp_heads.1 hp_heads.2

section SendArms
attribute [local irreducible]
  Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH.cpaSendSlotKB
  Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.syncRoBothC

private theorem cpaKindHandlePreC_sendArm_le {w sW : Nat} {capG : AuthPTag → Nat}
    {qW : (g : AuthPTag) → g.dom.denote → Nat} (B : CpaQueryBnd qW)
    (hw : 64 ≤ w) (S : Setup) (F : AuthKindFuels)
    (s : (Ty.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA).denote) (q : (authCodec S).Q.denote)
    {L_pk L_kem L_key L_rkey L_in : Nat} (hSt : CpaStateBnd L_pk L_kem L_key L_rkey s.1.1.2.2 s.2)
    (opk : Bool) (x : authSendQAtomicTy.denote)
    (h1 : x.2.2.1.1.length ≤ L_in) (h2 : x.2.2.1.2.2.1.length ≤ L_in) (h3 : x.2.2.1.2.2.2.1.length ≤ L_in)
    (h4 : ∀ o, x.2.2.1.2.2.2.2.1 = some o → o.2.length ≤ L_in)
    (h5 : x.2.2.1.2.2.2.2.2.2.1.length ≤ L_in) (h6 : x.2.2.1.2.2.2.2.2.2.2.length ≤ L_in)
    (h7 : x.2.2.2.1.length ≤ L_in) (h8 : x.2.2.2.2.length ≤ L_in) :
    dynX (I := pqAuthPrimIface) (nativeAnsAG pqAuthPrimAnsBridge capG) (pqAuthSiteD w sW (cpaCanonQW B))
      (.bind (.ret (.fst .v1)) (.bind (.ret (.snd .v2))
        (.bind (liftAuthPrim1
            (letV (.fst (.fst (.var .zero))) fun s0 => letV (.snd (.fst (.var (.succ .zero)))) fun x0 =>
             letV (.snd (.var (.succ (.succ .zero)))) fun sh0 => letV (.fst (v s0)) fun idx0 =>
             letV (.fst (.snd (v s0))) fun ns0 => letV (.snd (.snd (v s0))) fun fhst0 =>
             bindV (cpaSendSlotKB S F.K_on F.K_ro opk true idx0 ns0 fhst0 x0 sh0) fun rs =>
             letV (.fst (v rs)) fun r => caseSumV (v r)
               (fun d => .ret (.pair (.inl (.pair (.fst (v d)) (.pair (v idx0) (.snd (v d))))) (.snd (v rs))))
               (fun p => .ret (.pair (.inr (.pair (.fst (v p)) (.pair (.fst (.snd (v p))) (.pair (v idx0) (.snd (.snd (v p))))))) (.snd (v rs)))))
            (.pair (.pair (.fst .v1) .v2) .v0))
          (.caseSum (.fst .v0)
            (.bind (syncRoBothC F.K_cap (fixedRoCacheE (.snd (.snd (.snd .v0)))) (fixedRootRoCacheE (.snd (.snd (.snd .v0)))) (.snd .v3))
              (.ret (.inl (.pair (.fst .v1) (.pair (.pair (.snd .v1) .v0) (.snd .v2))))))
            (.ret (.inr (.pair (.fst .v0) (.pair (.fst (.snd .v0)) (.pair (.pair (.snd (.snd .v0)) (.snd .v3)) (.snd .v1))))))))))
      (.cons x (.cons s (.cons q .nil))) ≤
    cpaSendSlotX w sW capG B.κq B.capQ B.cQ F.K_on F.K_ro L_pk L_kem L_rkey L_in L_in +
      cpaSyncX w F.K_cap (max L_key (32 + 4 * (capG (.inl .x25519) / 9) + capG (.inl .kemEncaps) / 9))
        (max L_rkey 32) (max L_rkey (capG (.inl .x25519) / 9)) := by
  let A_G := nativeAnsAG pqAuthPrimAnsBridge capG; let W_G := pqAuthSiteD w sW (cpaCanonQW B)
  let MS := cpaSendSlotX w sW capG B.κq B.capQ B.cQ F.K_on F.K_ro L_pk L_kem L_rkey L_in L_in
  let MY := cpaSyncX w F.K_cap (max L_key (32 + 4 * (capG (.inl .x25519) / 9) + capG (.inl .kemEncaps) / 9))
    (max L_rkey 32) (max L_rkey (capG (.inl .x25519) / 9))
  show _ ≤ MS + MY
  refine le_trans (b := 0 + (0 + ((0 + (MS + 0)) + (0 + (MY + 0))))) ?_ (by omega)
  refine dynX_bind_ret_le (A := A_G) (W := W_G) _ _ _ le_rfl <| dynX_bind_ret_le (A := A_G) (W := W_G) _ _ _ le_rfl <|
    dynX_bind_le (A := A_G) (W := W_G) _ _ _ (M₁ := 0 + (MS + 0)) (M₂ := 0 + (MY + 0)) ?_ fun out hout => ?_
  · refine dynX_liftAuthPrim1_le (A := A_G) (W := W_G) _ _ _ le_rfl ?_
    change dynX (I := pqAuthPrimIface) A_G W_G (mapComp tlAuthPrim _) (econs (a := .prod (.prod cpaStTy sendQTy) idealShadowTy) ((s.1.1, x), s.2) enil) ≤ _
    refine mletV_set_zero s.1.1 rfl rfl <| mletV_set_zero x rfl rfl <| mletV_set_zero s.2 rfl rfl <|
      mletV_set_zero s.1.1.1 rfl rfl <| mletV_set_zero s.1.1.2.1 rfl rfl <| mletV_set_zero s.1.1.2.2 rfl rfl <|
      mbindV_le (w := w) (sW := sW) (cpaSendSlotKB_dynX_le B hw S F.K_on F.K_ro opk true _ _ _ _ _ _ hSt h1 h2 h3 h4 h5 h6 h7 h8)
        fun _ _ => mletV_zero rfl fun _ => mcaseSumV_zero rfl (fun _ _ => mret_zero _ _ rfl) (fun _ _ => mret_zero _ _ rfl)
  · refine dynX_caseSum_le (A := A_G) (W := W_G) _ _ _ _ le_rfl (fun d' hd' => ?_) (fun _ _ => Nat.zero_le _)
    change out.1 = .inl d' at hd'; rw [gsupp_liftAuthPrim1_eq] at hout
    change out ∈ gsupp pqAuthPrimIface A_G (wireEval (mapComp tlAuthPrim
        (t := .prod (.sum (.prod authRespTy cpaStTy) (.prod cpaChOutTy (.prod cpaPayloadTy cpaStTy))) idealShadowTy) _)
      (econs (a := .prod (.prod cpaStTy sendQTy) idealShadowTy) ((s.1.1, x), s.2) enil)) at hout
    have hd_heads : (∀ hd, (stRoOf d'.2.2.2.1.1).head? = some hd → hd.1.length ≤ max L_key (32 + 4 * (capG (.inl .x25519) / 9) + capG (.inl .kemEncaps) / 9)) ∧
        (∀ hd, (stRootOf d'.2.2.2.1.1).head? = some hd → hd.1.1.length ≤ max L_rkey 32 ∧ hd.1.2.length ≤ max L_rkey (capG (.inl .x25519) / 9)) :=
      mgsupp_letV_set hout s.1.1 rfl fun hout => mgsupp_letV_set hout x rfl fun hout =>
      mgsupp_letV_set hout s.2 rfl fun hout => mgsupp_letV_set hout s.1.1.1 rfl fun hout =>
      mgsupp_letV_set hout s.1.1.2.1 rfl fun hout => mgsupp_letV_set hout s.1.1.2.2 rfl fun hout => by
        obtain ⟨rs, hrs, hout⟩ := mgsupp_bindV hout
        refine mgsupp_letV_set hout rs.1 rfl fun hout => mgsupp_caseSumV hout (fun d0 hd0 hret => ?_) (fun _ _ hret => ?_)
        · have heq : d'.2.2.2 = d0.2.2 := by
            have h0 : out.1 = .inl (d0.1, (s.1.1.1, d0.2)) := by rw [mgsupp_ret _ _ hret]; rfl
            rw [hd'] at h0; cases h0; rfl
          rw [heq]; exact cpaSendSlotKB_gsupp_ro_heads S F.K_on F.K_ro opk true _ _ _ _ _ _ hSt hrs hd0
        · have h0 : Sum.isLeft out.1 = false := by rw [mgsupp_ret _ _ hret]; rfl
          rw [hd'] at h0; cases h0
    exact dynX_bind_le (A := A_G) (W := W_G) _ _ _ (M₁ := MY) (M₂ := 0)
      (syncRoBothC_dynX_le A_G (cpaCanonQW B) F.K_cap (fixedRoCacheE (.snd (.snd (.snd .v0)))) (fixedRootRoCacheE (.snd (.snd (.snd .v0)))) (.snd .v3) _
        (exprWork_of_zeroWorkB _ rfl _) (exprWork_of_zeroWorkB _ rfl _) rfl hd_heads.1 hd_heads.2) fun _ _ => Nat.le_of_eq rfl

private theorem cpaKindHandlePostC_sendArm_le {w sW : Nat} {capG : AuthPTag → Nat}
    {qW : (g : AuthPTag) → g.dom.denote → Nat} (B : CpaQueryBnd qW)
    (hw : 64 ≤ w) (S : Setup) (F : AuthKindFuels)
    (s : (Ty.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA).denote) (q : (authCodec S).Q.denote)
    {L_pk L_kem L_key L_rkey L_in : Nat} (hSt : CpaStateBnd L_pk L_kem L_key L_rkey s.1.1.2.2 s.2)
    (opk : Bool) (x : authSendQAtomicTy.denote)
    (h1 : x.2.2.1.1.length ≤ L_in) (h2 : x.2.2.1.2.2.1.length ≤ L_in) (h3 : x.2.2.1.2.2.2.1.length ≤ L_in)
    (h4 : ∀ o, x.2.2.1.2.2.2.2.1 = some o → o.2.length ≤ L_in)
    (h5 : x.2.2.1.2.2.2.2.2.2.1.length ≤ L_in) (h6 : x.2.2.1.2.2.2.2.2.2.2.length ≤ L_in)
    (h7 : x.2.2.2.1.length ≤ L_in) (h8 : x.2.2.2.2.length ≤ L_in) :
    dynX (I := pqAuthPrimIface) (nativeAnsAG pqAuthPrimAnsBridge capG) (pqAuthSiteD w sW (cpaCanonQW B))
      (shadowBindC (t := embedTy (.prod authRespTy cpaStTy))
        (liftAuthPrim1
          (letV (.fst (.fst (.var .zero))) fun s0 => letV (.snd (.fst (.var (.succ .zero)))) fun x0 =>
           letV (.snd (.var (.succ (.succ .zero)))) fun sh0 => letV (.fst (v s0)) fun idx0 =>
           letV (.fst (.snd (v s0))) fun ns0 => letV (.snd (.snd (v s0))) fun fhst0 =>
           bindV (cpaSendSlotKB S F.K_on F.K_ro opk false idx0 ns0 fhst0 x0 sh0) fun rs =>
           letV (.fst (v rs)) fun r => caseSumV (v r)
             (fun d => .ret (.pair (.pair (.fst (v d)) (.pair (v idx0) (.snd (v d)))) (.snd (v rs))))
             (fun _ => .ret (.pair (.pair aNone (.pair (v idx0) (.pair (v ns0) (v fhst0)))) (.snd (v rs)))))
          (.pair (.pair (.fst .v1) .v0) .v2))
        (.bind (syncRoBothC F.K_cap (fixedRoCacheE (.snd (.snd (.snd .v0)))) (fixedRootRoCacheE (.snd (.snd (.snd .v0)))) (.snd .v2))
          (.ret (.pair (.fst .v1) (.pair (.snd .v1) .v0)))))
      (.cons x (.cons s (.cons q .nil))) ≤
    cpaSendSlotX w sW capG B.κq B.capQ B.cQ F.K_on F.K_ro L_pk L_kem L_rkey L_in L_in +
      cpaSyncX w F.K_cap (max L_key (32 + 4 * (capG (.inl .x25519) / 9) + capG (.inl .kemEncaps) / 9))
        (max L_rkey 32) (max L_rkey (capG (.inl .x25519) / 9)) := by
  let A_G := nativeAnsAG pqAuthPrimAnsBridge capG; let W_G := pqAuthSiteD w sW (cpaCanonQW B)
  let MS := cpaSendSlotX w sW capG B.κq B.capQ B.cQ F.K_on F.K_ro L_pk L_kem L_rkey L_in L_in
  let MY := cpaSyncX w F.K_cap (max L_key (32 + 4 * (capG (.inl .x25519) / 9) + capG (.inl .kemEncaps) / 9))
    (max L_rkey 32) (max L_rkey (capG (.inl .x25519) / 9))
  show _ ≤ MS + MY
  refine (dynX_shadowBindC_le (A := A_G) (W := W_G) _ _ x s _ (M₁ := 0 + (MS + 0)) (M₂ := MY + 0) ?_ fun p hp => ?_).trans (by omega)
  · refine dynX_liftAuthPrim1_le (A := A_G) (W := W_G) _ _ _ le_rfl ?_
    change dynX (I := pqAuthPrimIface) A_G W_G (mapComp tlAuthPrim _) (econs (a := .prod (.prod cpaStTy sendQTy) idealShadowTy) ((s.1.1, x), s.2) enil) ≤ _
    refine mletV_set_zero s.1.1 rfl rfl <| mletV_set_zero x rfl rfl <| mletV_set_zero s.2 rfl rfl <|
      mletV_set_zero s.1.1.1 rfl rfl <| mletV_set_zero s.1.1.2.1 rfl rfl <| mletV_set_zero s.1.1.2.2 rfl rfl <|
      mbindV_le (w := w) (sW := sW) (cpaSendSlotKB_dynX_le B hw S F.K_on F.K_ro opk false _ _ _ _ _ _ hSt h1 h2 h3 h4 h5 h6 h7 h8)
        fun _ _ => mletV_zero rfl fun _ => mcaseSumV_zero rfl (fun _ _ => mret_zero _ _ rfl) (fun _ _ => mret_zero _ _ rfl)
  · rw [gsupp_liftAuthPrim1_eq] at hp
    change p ∈ gsupp pqAuthPrimIface A_G (wireEval (mapComp tlAuthPrim (t := .prod (.prod authRespTy cpaStTy) idealShadowTy) _)
      (econs (a := .prod (.prod cpaStTy sendQTy) idealShadowTy) ((s.1.1, x), s.2) enil)) at hp
    have hp_heads : (∀ hd, (stRoOf p.1.2.2.2.1.1).head? = some hd → hd.1.length ≤ max L_key (32 + 4 * (capG (.inl .x25519) / 9) + capG (.inl .kemEncaps) / 9)) ∧
        (∀ hd, (stRootOf p.1.2.2.2.1.1).head? = some hd → hd.1.1.length ≤ max L_rkey 32 ∧ hd.1.2.length ≤ max L_rkey (capG (.inl .x25519) / 9)) :=
      mgsupp_letV_set hp s.1.1 rfl fun hp => mgsupp_letV_set hp x rfl fun hp =>
      mgsupp_letV_set hp s.2 rfl fun hp => mgsupp_letV_set hp s.1.1.1 rfl fun hp =>
      mgsupp_letV_set hp s.1.1.2.1 rfl fun hp => mgsupp_letV_set hp s.1.1.2.2 rfl fun hp => by
        obtain ⟨rs, hrs, hp⟩ := mgsupp_bindV hp
        refine mgsupp_letV_set hp rs.1 rfl fun hp => mgsupp_caseSumV hp (fun d0 hd0 hret => ?_) (fun _ _ hret => ?_)
        · have heq : p.1.2.2.2 = d0.2.2 := by rw [mgsupp_ret _ _ hret]; rfl
          rw [heq]; exact cpaSendSlotKB_gsupp_ro_heads S F.K_on F.K_ro opk false _ _ _ _ _ _ hSt hrs hd0
        · have heq : p.1.2.2.2 = s.1.1.2.2 := by rw [mgsupp_ret _ _ hret]; rfl
          rw [heq]
          exact ⟨fun hd h => (hSt.ro_ok hd (List.mem_of_head? h)).1.trans (Nat.le_max_left _ _),
                 fun hd h => ⟨(hSt.root_ok hd (List.mem_of_head? h)).1.trans (Nat.le_max_left _ _),
                              (hSt.root_ok hd (List.mem_of_head? h)).2.1.trans (Nat.le_max_left _ _)⟩⟩
    exact dynX_bind_le (A := A_G) (W := W_G) _ _ _ (M₁ := MY) (M₂ := 0)
      (syncRoBothC_dynX_le A_G (cpaCanonQW B) F.K_cap (fixedRoCacheE (.snd (.snd (.snd .v0)))) (fixedRootRoCacheE (.snd (.snd (.snd .v0)))) (.snd .v2) _
        (exprWork_of_zeroWorkB _ rfl _) (exprWork_of_zeroWorkB _ rfl _) rfl hp_heads.1 hp_heads.2) fun _ _ => Nat.le_of_eq rfl
end SendArms

private theorem cpaHandle_ro_arm_le {w sW : Nat} {capG : AuthPTag → Nat} {qW : (g : AuthPTag) → g.dom.denote → Nat}
    (B : CpaQueryBnd qW) (S : Setup) (F : AuthKindFuels) (s : (Ty.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA).denote)
    (sec : Bytes) (q : (authCodec S).Q.denote) {L : Nat} (hsec : sec.length ≤ L) :
    dynX (I := pqAuthPrimIface) (nativeAnsAG pqAuthPrimAnsBridge capG) (pqAuthSiteD w sW (cpaCanonQW B))
      (shadowArmC (.bind (roFixedShadowArmC aiAuthPrim F.K_cap (.pair (.snd (.snd (.fst .v1))) (.snd .v1)) .v0)
        (.ret (.pair (.fst .v0) (cpaRebuildE (.fst .v2) (.snd .v0)))))) (.cons sec (.cons s (.cons q .nil))) ≤
      cpaRoArmX w sW F.K_cap L :=
  dynX_shadowArmC_le _ _ _ _ <|
    AutoPqCanonMiscDynX.dynX_bind_zero_tail
      (roFixedShadowArmC_dynX_le _ (cpaCanonQW B) F.K_cap _ .v0 (.cons sec (.cons s.1 (.cons q .nil))) rfl rfl hsec)
      fun _ _ => dynX_ret_le _ _ (le_of_eq (exprWork_of_zeroWorkB _ rfl _))

private theorem cpaHandle_roRoot_arm_le {w sW : Nat} {capG : AuthPTag → Nat} {qW : (g : AuthPTag) → g.dom.denote → Nat}
    (B : CpaQueryBnd qW) (S : Setup) (F : AuthKindFuels) (s : (Ty.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA).denote)
    (rk dh : Bytes) (q : (authCodec S).Q.denote) {L : Nat} (hsum : rk.length + dh.length ≤ L) :
    dynX (I := pqAuthPrimIface) (nativeAnsAG pqAuthPrimAnsBridge capG) (pqAuthSiteD w sW (cpaCanonQW B))
      (shadowArmC (.bind (roRootFixedShadowArmC aiAuthPrim F.K_cap (.pair (.snd (.snd (.fst .v1))) (.snd .v1)) .v0)
        (.ret (.pair (.fst .v0) (cpaRebuildE (.fst .v2) (.snd .v0)))))) (.cons (rk, dh) (.cons s (.cons q .nil))) ≤
      cpaRoRootArmX sW F.K_cap L :=
  dynX_shadowArmC_le _ _ _ _ <|
    AutoPqCanonMiscDynX.dynX_bind_zero_tail
      ((roRootFixedShadowArmC_dynX_le _ (cpaCanonQW B) F.K_cap _ .v0 _ (L₁ := rk.length) (L₂ := dh.length) rfl rfl le_rfl le_rfl).trans
        (cpaRoRootArmX_bound sW F.K_cap hsum))
      fun _ _ => dynX_ret_le _ _ (le_of_eq (exprWork_of_zeroWorkB _ rfl _))

private theorem cpaHandle_common_dynX_le {w sW : Nat} {capG : AuthPTag → Nat}
    {qW : (g : AuthPTag) → g.dom.denote → Nat} (B : CpaQueryBnd qW) (hw : 64 ≤ w) (S : Setup) (F : AuthKindFuels)
    (s : (Ty.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA).denote) (t : AuthQuery S) {L_pk L_kem L_key L_rkey n : Nat}
    (hSt : CpaStateBnd L_pk L_kem L_key L_rkey s.1.1.2.2 s.2) (hn : ((authGame S).encQ t).length ≤ n)
    {out : Ty pqAtomicSig}
    (wrap : ∀ {a : Ty pqAtomicSig}, Comp pqAtomicOps pqAuthPrimIface [a, .prod (.prod (embedTy cpaStTy) roBothAvlTy) shA, (authCodec S).Q]
        (.prod (embedTy authRespTy) (.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA)) →
      Comp pqAtomicOps pqAuthPrimIface [a, .prod (.prod (embedTy cpaStTy) roBothAvlTy) shA, (authCodec S).Q] out)
    (hWrap : ∀ {a : Ty pqAtomicSig} {m} {va : a.denote} {M : Nat},
      dynX (I := pqAuthPrimIface) (nativeAnsAG pqAuthPrimAnsBridge capG) (pqAuthSiteD w sW (cpaCanonQW B)) m (.cons va (.cons s (.cons ((authCodec S).qenc t) .nil))) ≤ M →
      dynX (I := pqAuthPrimIface) (nativeAnsAG pqAuthPrimAnsBridge capG) (pqAuthSiteD w sW (cpaCanonQW B)) (wrap m) (.cons va (.cons s (.cons ((authCodec S).qenc t) .nil))) ≤ M)
    (sendArm : Bool → Comp pqAtomicOps pqAuthPrimIface [authSendQAtomicTy, .prod (.prod (embedTy cpaStTy) roBothAvlTy) shA, (authCodec S).Q] out)
    (hSendArm : ∀ (opk : Bool) (x : authSendQAtomicTy.denote),
      x.2.2.1.1.length ≤ n / 9 → x.2.2.1.2.2.1.length ≤ n / 9 → x.2.2.1.2.2.2.1.length ≤ n / 9 →
      (∀ o, x.2.2.1.2.2.2.2.1 = some o → o.2.length ≤ n / 9) → x.2.2.1.2.2.2.2.2.2.1.length ≤ n / 9 →
      x.2.2.1.2.2.2.2.2.2.2.length ≤ n / 9 → x.2.2.2.1.length ≤ n / 9 → x.2.2.2.2.length ≤ n / 9 →
      dynX (I := pqAuthPrimIface) (nativeAnsAG pqAuthPrimAnsBridge capG) (pqAuthSiteD w sW (cpaCanonQW B))
        (sendArm opk) (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil))) ≤
        cpaSendSlotX w sW capG B.κq B.capQ B.cQ F.K_on F.K_ro L_pk L_kem L_rkey (n / 9) (n / 9) +
          cpaSyncX w F.K_cap (max L_key (32 + 4 * (capG (.inl .x25519) / 9) + capG (.inl .kemEncaps) / 9))
            (max L_rkey 32) (max L_rkey (capG (.inl .x25519) / 9))) :
    dynX (I := pqAuthPrimIface) (nativeAnsAG pqAuthPrimAnsBridge capG) (pqAuthSiteD w sW (cpaCanonQW B))
      (dispatchAuthQ (.var (.succ .zero))
        (wrap (shadowArmC (cpaBaseArmC S (fun fhst u => initPrin1KeyFixedKB F fhst u))))
        (wrap (shadowArmC (cpaBaseArmC S (fun fhst u => corruptFixedKB F fhst u))))
        (wrap (shadowArmC (cpaBaseArmC S (fun fhst x => genSpkFixedKB F fhst x))))
        (wrap (shadowArmC (cpaBaseArmC S (fun fhst x => genOpkFixedKB F fhst x))))
        (sendArm true) (sendArm false)
        (wrap (cpaRecvArmC S F true)) (wrap (cpaRecvArmC S F false))
        (wrap (shadowArmC (.bind (roFixedShadowArmC aiAuthPrim F.K_cap (.pair (.snd (.snd (.fst .v1))) (.snd .v1)) .v0)
          (.ret (.pair (.fst .v0) (cpaRebuildE (.fst .v2) (.snd .v0)))))))
        (wrap (shadowArmC (.bind (roRootFixedShadowArmC aiAuthPrim F.K_cap (.pair (.snd (.snd (.fst .v1))) (.snd .v1)) .v0)
          (.ret (.pair (.fst .v0) (cpaRebuildE (.fst .v2) (.snd .v0)))))))
        (wrap (shadowArmC (.ret (.pair aNoneAtomicE .v1))))
        (wrap (shadowArmC (cpaBaseArmC S (fun fhst sk => registerFixedKB fhst sk)))))
      (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
    cpaStepX w sW capG B.κq B.capQ B.cQ F L_pk L_kem L_key L_rkey (n / 9) := by
  let A_G := nativeAnsAG pqAuthPrimAnsBridge capG; let W_G := pqAuthSiteD w sW (cpaCanonQW B)
  let L_in := n / 9; let Step := cpaStepX w sW capG B.κq B.capQ B.cQ F L_pk L_kem L_key L_rkey L_in
  have hblobs := authQ_all_blobs_le t hn
  have hGen_le : cpaGenSpkX sW capG B.κq B.capQ B.cQ L_pk ≤ Step := Nat.le_max_left _ _
  have hInitGen : 3 * sW + 6000 + (B.κq * 299 + B.capQ (.inl .x25519Base) + (B.cQ + 24)) ≤ Step :=
    le_trans (by have := Nat.mul_le_mul_left B.κq (show 299 ≤ 18 * L_pk + 9 * (capG (.inl .x25519Base) / 9) + 9 * (capG (.inl .kemKeyGen) / 9) + 2085 by omega); dsimp only [cpaGenSpkX]; omega) hGen_le
  refine (Nat.le_of_eq (dynX_dispatchAuthQ_eq (A := A_G) (W := W_G) (.var (.succ .zero))
    _ _ _ _ _ _ _ _ _ _ _ _ (.cons s (.cons ((authCodec S).qenc t) .nil)) rfl)).trans ?_
  cases t with
  | initPrin _ => exact hWrap ((dynX_shadowArmC_le _ _ _ _ (cpaBaseArmC_dynX_le B S _ _ _ _ (initPrin1KeyFixedKB_dynX_le B F _ _ _))).trans hInitGen)
  | corruptIK _ => exact hWrap ((dynX_shadowArmC_le _ _ _ _ (cpaBaseArmC_dynX_le B S _ _ _ _ (corruptFixedKB_dynX_le B F _ _ _))).trans (Nat.zero_le _))
  | genSPK _ _ =>
    refine hWrap ((dynX_shadowArmC_le _ _ _ _ (cpaBaseArmC_dynX_le B S _ _ s.1 _ ?_)).trans hGen_le)
    exact genSpkFixedKB_dynX_le B hw F _ _ _ fun e he => (hSt.prin_ok e he).2.2.1
  | genOPK _ _ _ => exact hWrap ((dynX_shadowArmC_le _ _ _ _ (cpaBaseArmC_dynX_le B S _ _ _ _ (genOpkFixedKB_dynX_le B F _ _ _))).trans hInitGen)
  | sendOPK u i bu m0 m1 =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hblobs.1 u i bu m0 m1 rfl
    exact (hSendArm true _ h1 h2 h3 h4 h5 h6 h7 h8).trans (by dsimp only [Step, cpaStepX]; omega)
  | sendNoOPK u i bu m0 m1 =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hblobs.2.1 u i bu m0 m1 rfl
    exact (hSendArm false _ h1 h2 h3 h4 h5 h6 h7 h8).trans (by dsimp only [Step, cpaStepX]; omega)
  | recvOPK k j o msg =>
    obtain ⟨h1, h2, h3⟩ := hblobs.2.2.1 k j o msg rfl
    exact hWrap ((cpaRecvArmC_dynX_le B hw S F true _ s _ hSt h1 h2 h3).trans (by dsimp only [Step, cpaStepX]; omega))
  | recvNoOPK k j l msg =>
    obtain ⟨h1, h2, h3⟩ := hblobs.2.2.2.1 k j l msg rfl
    exact hWrap ((cpaRecvArmC_dynX_le B hw S F false _ s _ hSt h1 h2 h3).trans (by dsimp only [Step, cpaStepX]; omega))
  | roQuery sec => exact hWrap ((cpaHandle_ro_arm_le B S F s sec _ (hblobs.2.2.2.2.1 sec rfl)).trans (by dsimp only [Step, cpaStepX]; omega))
  | roRootQuery rk dh => exact hWrap ((cpaHandle_roRoot_arm_le B S F s rk dh _ (hblobs.2.2.2.2.2 rk dh rfl)).trans (by dsimp only [Step, cpaStepX]; omega))
  | revealDhSecrets => exact hWrap ((dynX_shadowArmC_le _ _ _ _ (dynX_ret_le _ _ (le_of_eq (exprWork_of_zeroWorkB (.pair aNoneAtomicE .v1) rfl _)))).trans (Nat.zero_le _))
  | registerKey _ => exact hWrap ((dynX_shadowArmC_le _ _ _ _ (cpaBaseArmC_dynX_le B S _ _ _ _ (registerFixedKB_dynX_le B hw _ _ _))).trans (by dsimp only [Step, cpaStepX, cpaRegX]; omega))

private theorem cpaHandle_kind1_common_dynX_le {w sW : Nat} {capG : AuthPTag → Nat}
    {qW : (g : AuthPTag) → g.dom.denote → Nat} (B : CpaQueryBnd qW) (S : Setup) (F : AuthKindFuels)
    (s : (Ty.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA).denote) (t : AuthQuery S) {n : Nat}
    (hk : (authGame S).kind t ≠ 0) (hn : ((authGame S).encQ t).length ≤ n)
    {out : Ty pqAtomicSig} {a1 a2 a3 a4 a5 a6 a7 a8 a11 a12}
    (wrap : ∀ {a : Ty pqAtomicSig}, Comp pqAtomicOps pqAuthPrimIface [a, .prod (.prod (embedTy cpaStTy) roBothAvlTy) shA, (authCodec S).Q]
        (.prod (embedTy authRespTy) (.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA)) →
      Comp pqAtomicOps pqAuthPrimIface [a, .prod (.prod (embedTy cpaStTy) roBothAvlTy) shA, (authCodec S).Q] out)
    (hWrap : ∀ {a : Ty pqAtomicSig} {m} {va : a.denote} {M : Nat},
      dynX (I := pqAuthPrimIface) (nativeAnsAG pqAuthPrimAnsBridge capG) (pqAuthSiteD w sW (cpaCanonQW B)) m (.cons va (.cons s (.cons ((authCodec S).qenc t) .nil))) ≤ M →
      dynX (I := pqAuthPrimIface) (nativeAnsAG pqAuthPrimAnsBridge capG) (pqAuthSiteD w sW (cpaCanonQW B)) (wrap m) (.cons va (.cons s (.cons ((authCodec S).qenc t) .nil))) ≤ M) :
    dynX (I := pqAuthPrimIface) (nativeAnsAG pqAuthPrimAnsBridge capG) (pqAuthSiteD w sW (cpaCanonQW B))
      (dispatchAuthQ (.var (.succ .zero)) a1 a2 a3 a4 a5 a6 a7 a8
        (wrap (shadowArmC (.bind (roFixedShadowArmC aiAuthPrim F.K_cap (.pair (.snd (.snd (.fst .v1))) (.snd .v1)) .v0)
          (.ret (.pair (.fst .v0) (cpaRebuildE (.fst .v2) (.snd .v0)))))))
        (wrap (shadowArmC (.bind (roRootFixedShadowArmC aiAuthPrim F.K_cap (.pair (.snd (.snd (.fst .v1))) (.snd .v1)) .v0)
          (.ret (.pair (.fst .v0) (cpaRebuildE (.fst .v2) (.snd .v0)))))))
        a11 a12)
      (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤ cpaKind1X w sW F.K_cap (n / 9) := by
  have hblobs := authQ_all_blobs_le t hn
  refine (Nat.le_of_eq (dynX_dispatchAuthQ_eq (.var (.succ .zero)) _ _ _ _ _ _ _ _ _ _ _ _ (.cons s (.cons ((authCodec S).qenc t) .nil)) rfl)).trans ?_
  cases t with
  | roQuery sec => exact hWrap ((cpaHandle_ro_arm_le B S F s sec _ (hblobs.2.2.2.2.1 sec rfl)).trans (Nat.le_max_left _ _))
  | roRootQuery rk dh => exact hWrap ((cpaHandle_roRoot_arm_le B S F s rk dh _ (hblobs.2.2.2.2.2 rk dh rfl)).trans (Nat.le_max_right _ _))
  | _ => exact absurd rfl hk

private theorem cpaWrap_inl_le {w sW : Nat} {capG : AuthPTag → Nat} {qW : (g : AuthPTag) → g.dom.denote → Nat}
    (B : CpaQueryBnd qW) {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig} {m : Comp pqAtomicOps pqAuthPrimIface Γ a}
    {ρ : Env Γ} {M : Nat}
    (hm : dynX (I := pqAuthPrimIface) (nativeAnsAG pqAuthPrimAnsBridge capG) (pqAuthSiteD w sW (cpaCanonQW B)) m ρ ≤ M) :
    dynX (I := pqAuthPrimIface) (nativeAnsAG pqAuthPrimAnsBridge capG) (pqAuthSiteD w sW (cpaCanonQW B))
      (.bind m (.ret (.inl .v0 : Expr _ _ (.sum a b)))) ρ ≤ M :=
  (dynX_bind_le _ (.ret (.inl .v0)) _ (M₂ := 0) hm fun _ _ => dynX_ret_le _ _ (le_of_eq (exprWork_of_zeroWorkB _ rfl _))).trans (by omega)

end Dispatches

theorem cpaKindHandlePreC_dynX_le {w sW : Nat} {capG : AuthPTag → Nat}
    {qW : (g : AuthPTag) → g.dom.denote → Nat} (B : CpaQueryBnd qW)
    (hw : 64 ≤ w) (S : Setup) (F : AuthKindFuels)
    (s : (Ty.prod (.prod (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthAead.cpaStTy)
      roBothAvlTy) shA).denote)
    (t : AuthQuery S) {L_pk L_kem L_key L_rkey n : Nat}
    (hSt : CpaStateBnd L_pk L_kem L_key L_rkey s.1.1.2.2 s.2)
    (hn : ((authGame S).encQ t).length ≤ n) :
    dynX (I := pqAuthPrimIface) (nativeAnsAG pqAuthPrimAnsBridge capG)
      (pqAuthSiteD w sW (cpaCanonQW B)) (cpaKindHandlePreC S F)
      (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
    cpaStepX w sW capG B.κq B.capQ B.cQ F L_pk L_kem L_key L_rkey (n / 9) :=
  cpaHandle_common_dynX_le B hw S F s t hSt hn (fun m => .bind m (.ret (.inl .v0))) (cpaWrap_inl_le B)
    _ (fun opk x h1 h2 h3 h4 h5 h6 h7 h8 => cpaKindHandlePreC_sendArm_le B hw S F s _ (L_in := n / 9) hSt opk x h1 h2 h3 h4 h5 h6 h7 h8)

theorem cpaKindHandlePostC_dynX_le {w sW : Nat} {capG : AuthPTag → Nat}
    {qW : (g : AuthPTag) → g.dom.denote → Nat} (B : CpaQueryBnd qW)
    (hw : 64 ≤ w) (S : Setup) (F : AuthKindFuels)
    (s : (Ty.prod (.prod (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthAead.cpaStTy)
      roBothAvlTy) shA).denote)
    (t : AuthQuery S) {L_pk L_kem L_key L_rkey n : Nat}
    (hSt : CpaStateBnd L_pk L_kem L_key L_rkey s.1.1.2.2 s.2)
    (hn : ((authGame S).encQ t).length ≤ n) :
    dynX (I := pqAuthPrimIface) (nativeAnsAG pqAuthPrimAnsBridge capG)
      (pqAuthSiteD w sW (cpaCanonQW B)) (cpaKindHandlePostC S F)
      (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
    cpaStepX w sW capG B.κq B.capQ B.cQ F L_pk L_kem L_key L_rkey (n / 9) :=
  cpaHandle_common_dynX_le B hw S F s t hSt hn id id
    _ (fun opk x h1 h2 h3 h4 h5 h6 h7 h8 => cpaKindHandlePostC_sendArm_le B hw S F s _ (L_in := n / 9) hSt opk x h1 h2 h3 h4 h5 h6 h7 h8)

/-- Offline (`kind ≠ 0`) `dynX` bound for `cpaKindHandlePreC` (`O(bits K_cap * n)`, zero `K_on`). -/
theorem cpaKindHandlePreC_dynX_kind1_le {w sW : Nat} {capG : AuthPTag → Nat}
    {qW : (g : AuthPTag) → g.dom.denote → Nat} (B : CpaQueryBnd qW)
    (S : Setup) (F : AuthKindFuels)
    (s : (Ty.prod (.prod (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthAead.cpaStTy)
      roBothAvlTy) shA).denote)
    (t : AuthQuery S) {n : Nat} (hk : (authGame S).kind t ≠ 0) (hn : ((authGame S).encQ t).length ≤ n) :
    dynX (I := pqAuthPrimIface) (nativeAnsAG pqAuthPrimAnsBridge capG)
      (pqAuthSiteD w sW (cpaCanonQW B)) (cpaKindHandlePreC S F)
      (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
    cpaKind1X w sW F.K_cap (n / 9) :=
  cpaHandle_kind1_common_dynX_le B S F s t hk hn (fun m => .bind m (.ret (.inl .v0))) (cpaWrap_inl_le B)

/-- Offline (`kind ≠ 0`) `dynX` bound for `cpaKindHandlePostC` (`O(bits K_cap * n)`, zero `K_on`). -/
theorem cpaKindHandlePostC_dynX_kind1_le {w sW : Nat} {capG : AuthPTag → Nat}
    {qW : (g : AuthPTag) → g.dom.denote → Nat} (B : CpaQueryBnd qW)
    (S : Setup) (F : AuthKindFuels)
    (s : (Ty.prod (.prod (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthAead.cpaStTy)
      roBothAvlTy) shA).denote)
    (t : AuthQuery S) {n : Nat} (hk : (authGame S).kind t ≠ 0) (hn : ((authGame S).encQ t).length ≤ n) :
    dynX (I := pqAuthPrimIface) (nativeAnsAG pqAuthPrimAnsBridge capG)
      (pqAuthSiteD w sW (cpaCanonQW B)) (cpaKindHandlePostC S F)
      (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
    cpaKind1X w sW F.K_cap (n / 9) :=
  cpaHandle_kind1_common_dynX_le B S F s t hk hn id id

/-! ### Top-Level `CompXB` Theorems (`handlePre`, `handlePost`, `resume`, `finish`) -/

private theorem cpaBnd_pow8_le {qW : (g : AuthPTag) → g.dom.denote → Nat} (B : CpaQueryBnd qW)
    (bs : Bytes) {L : Nat} (hL : bs.length ≤ L) :
    qW (.inl .pow8) bs ≤ B.κq * (9 * L + 11) + B.capQ (.inl .pow8) + B.cQ := by
  have hlen : (BitCodec.encode (pqAuthPrimAnsBridge.toQ (.inl .pow8) bs)).length ≤ 9 * L + 11 := by
    have := ptagIdx_encode_len_le .pow8; dsimp only [Computational.Proofs.WordRAM.Native.PqQuerySer.ptagIdx] at this
    change (BitCodec.encode (3 : Nat) ++ BitCodec.encode bs).length ≤ _; rw [List.length_append, bytes_encode_length]; omega
  exact (B.le_bits (.inl .pow8) bs).trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left B.κq hlen) _) _)

private theorem cpaBnd_x25519Base_le {qW : (g : AuthPTag) → g.dom.denote → Nat} (B : CpaQueryBnd qW)
    (bs : Bytes) {L : Nat} (hL : bs.length ≤ L) :
    qW (.inl .x25519Base) bs ≤ B.κq * (9 * L + 11) + B.capQ (.inl .x25519Base) + B.cQ := by
  have hlen : (BitCodec.encode (pqAuthPrimAnsBridge.toQ (.inl .x25519Base) bs)).length ≤ 9 * L + 11 := by
    have := ptagIdx_encode_len_le .x25519Base; dsimp only [Computational.Proofs.WordRAM.Native.PqQuerySer.ptagIdx] at this
    change (BitCodec.encode (1 : Nat) ++ BitCodec.encode bs).length ≤ _; rw [List.length_append, bytes_encode_length]; omega
  exact (B.le_bits (.inl .x25519Base) bs).trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left B.κq hlen) _) _)

/-- **Bit-linear `CompXB` corollary for `canonAuCpaR2.resume`** over any `B : CpaQueryBnd EC.queryX`. -/
theorem cpa_xRes_bits_of_bnd (S : Setup) (b : QueryBudget) {w : Nat} (hw : 64 ≤ w)
    (A : AnsPred (reSampI pqAuthPrimIface (pqBaseSampFn w (cpa_hw0 hw))))
    (EC : ExtCodeC pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w (cpa_hw0 hw))))
    (B : CpaQueryBnd EC.queryX) :
    ∃ X, CompXB A (pqAuthEMF w) EC (canonAuCpaR2 S b w (cpa_hw0 hw)).resume X ∧
      ∀ s (pv : (canonAuCpaR2 S b w (cpa_hw0 hw)).π.denote) (y : Option Bytes) {L_ik L_spk L_opk L_msg : Nat},
        pv.2.2.2.1.1.length ≤ L_ik → pv.2.2.2.1.2.2.1.length ≤ L_spk →
        (∀ o, pv.2.2.2.1.2.2.2.2.1 = some o → o.2.length ≤ L_opk) →
        min pv.2.2.2.2.1.1.length pv.2.2.2.2.1.2.length ≤ L_msg →
        X (.cons s (.cons pv (.cons y .nil))) ≤ cpaResBitsX w B.κq B.capQ B.cQ L_ik L_spk L_opk L_msg := by
  refine ⟨_, Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaX.cpa_xRes_compXB S b hw A EC, fun s pv y L_ik L_spk L_opk L_msg hik hspk hopk hmsg => ?_⟩
  have h1 := cpaBnd_pow8_le B pv.2.2.2.1.1 hik
  have h2 := cpaBnd_pow8_le B pv.2.2.2.1.2.2.1 hspk
  have h3 : Option.elim pv.2.2.2.1.2.2.2.2.1 0 (fun o => EC.queryX (.inl .pow8) o.2) ≤ B.κq * (9 * L_opk + 11) + B.capQ (.inl .pow8) + B.cQ := by
    rcases ho : pv.2.2.2.1.2.2.2.2.1 with _ | o
    · exact Nat.zero_le _
    · exact cpaBnd_pow8_le B o.2 (hopk o ho)
  have h4 := Nat.mul_le_mul_left 139 (Nat.add_le_add_right (Nat.div_le_div_right (c := w) hmsg) 1)
  dsimp only [Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaX.cpaResExtra,
    Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaX.cpaPayloadExtra, cpaResBitsX]
  change EC.queryX (.inl .pow8) pv.2.2.2.1.1 + EC.queryX (.inl .pow8) pv.2.2.2.1.2.2.1 +
    Option.elim pv.2.2.2.1.2.2.2.2.1 0 (fun o => EC.queryX (.inl .pow8) o.2) +
    139 * (min pv.2.2.2.2.1.1.length pv.2.2.2.2.1.2.length / w + 1) + 126 ≤ _; omega

/-- Closed `pqECNatCpaG` specialization of `cpa_xRes_bits_of_bnd`. -/
theorem cpa_xRes_bits_G (S : Setup) (b : QueryBudget) {w : Nat} (hw : 64 ≤ w)
    (capG : AuthPTag → Nat)
    (A : AnsPred (reSampI pqAuthPrimIface (pqBaseSampFn w (cpa_hw0 hw)))) :
    ∃ X, CompXB A (pqAuthEMF w) (pqECNatCpaG w (cpa_hw0 hw) capG)
        (canonAuCpaR2 S b w (cpa_hw0 hw)).resume X ∧
      ∀ s (pv : (canonAuCpaR2 S b w (cpa_hw0 hw)).π.denote) (y : Option Bytes) {L_ik L_spk L_opk L_msg : Nat},
        pv.2.2.2.1.1.length ≤ L_ik → pv.2.2.2.1.2.2.1.length ≤ L_spk →
        (∀ o, pv.2.2.2.1.2.2.2.2.1 = some o → o.2.length ≤ L_opk) →
        min pv.2.2.2.2.1.1.length pv.2.2.2.2.1.2.length ≤ L_msg →
        X (.cons s (.cons pv (.cons y .nil))) ≤
          cpaResBitsX w 49 (fun g => 68 * capG g) (w + 14306) L_ik L_spk L_opk L_msg :=
  cpa_xRes_bits_of_bnd S b hw A _ (cpaQueryBnd_pqECNatCpaG (cpa_hw0 hw) capG)

/-- **Bit-linear `CompXB` corollary for `canonAuCpaR2.finish`** over any `B : CpaQueryBnd EC.queryX`. -/
theorem cpa_xFin_bits_of_bnd (S : Setup) (b : QueryBudget) {w sW : Nat} (hw : 64 ≤ w)
    (capG : AuthPTag → Nat)
    (EC : ExtCodeC pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w (cpa_hw0 hw))))
    (hs : EC.sampX .bool () ≤ sW) (B : CpaQueryBnd EC.queryX) :
    let K := (AuthKindFuels.ofBudget S b).K_on; let K_dh := min K S.N_dh
    let A : AnsPred (reSampI pqAuthPrimIface (pqBaseSampFn w (cpa_hw0 hw))) := (nativeAnsAG pqAuthPrimAnsBridge capG : AnsPred pqAuthPrimIface)
    ∃ X, CompXB (I := reSampI pqAuthPrimIface (pqBaseSampFn w (cpa_hw0 hw))) A (pqAuthEMF w) EC
        (canonAuCpaR2 S b w (cpa_hw0 hw)).finish X ∧
      ∀ s (bb : Bool) (y : Option Bytes) {L_ik L_spk L_opk L_ekSk L_pqspk L_ss L_ct : Nat},
        let hst := cpaStateHst S b (cpa_hw0 hw) s
        (∀ p ∈ hst.1.2.2.1.take K_dh, p.2.2.1.length ≤ L_ik) →
        (∀ sb ∈ hst.1.2.2.2.1.take K_dh, sb.2.2.1.length ≤ L_spk) →
        (∀ o ∈ hst.1.2.2.2.2.1.take K_dh, o.2.2.1.length ≤ L_opk) →
        (∀ se ∈ hst.1.2.2.2.2.2.1.take K_dh, se.2.2.2.2.2.2.2.2.1.length ≤ L_ekSk) →
        (∀ sb ∈ hst.1.2.2.2.1.take K, sb.2.2.2.2.2.1.length ≤ L_pqspk) →
        (∀ r ∈ hst.2.1.take K, r.2.2.2.length ≤ L_ss ∧ r.2.2.1.length ≤ L_ct ∧ r.2.1.length ≤ L_pqspk) →
        X (.cons s (.cons bb (.cons y .nil))) ≤
          cpaFinBitsX w sW capG B.κq B.capQ B.cQ K K_dh L_ik L_spk L_opk L_ekSk L_pqspk L_ss L_ct := by
  intro K K_dh A
  let L_xb_ans := capG (.inl .x25519Base) / 9; let L_p8_ans := capG (.inl .pow8) / 9
  have hPow8Len : ∀ q (y : Bytes), A (.inl .pow8) q y → y.length ≤ L_p8_ans := fun _ y hy => by
    have h : (layEnc (S := pqAtomicSig) sEnc (pbLay (ℓ := 0) (Pt := Empty) 32) y).length ≤ capG (.inl .pow8) := hy
    rw [Computational.Proofs.WordRAM.Native.PqAnsBridge.sEnc_eq_aEnc,
      Computational.Proofs.WordRAM.Native.PqAnsBridge.pbLay_layEnc, bytes_encode_length] at h; omega
  have hXbPow8 : ∀ sk (y : Bytes), A (.inl .x25519Base) sk y →
      EC.queryX (.inl .pow8) y ≤ B.κq * (9 * L_xb_ans + 11) + B.capQ (.inl .pow8) + B.cQ := fun _ y hy => by
    have h : (layEnc (S := pqAtomicSig) sEnc (pbLay (ℓ := 0) (Pt := Empty) 32) y).length ≤ capG (.inl .x25519Base) := hy
    rw [Computational.Proofs.WordRAM.Native.PqAnsBridge.sEnc_eq_aEnc,
      Computational.Proofs.WordRAM.Native.PqAnsBridge.pbLay_layEnc, bytes_encode_length] at h
    exact cpaBnd_pow8_le B y (by omega)
  refine ⟨_, Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaFinX.cpa_xFin_compXB S b hw A EC hPow8Len hXbPow8, ?_⟩
  intro s bb y L_ik L_spk L_opk L_ekSk L_pqspk L_ss L_ct hst hik hspk_e hopk hek hspk_k hinit
  let qP8 (L : Nat) := B.κq * (9 * L + 11) + B.capQ (.inl .pow8) + B.cQ
  let qXb (L : Nat) := B.κq * (9 * L + 11) + B.capQ (.inl .x25519Base) + B.cQ
  have h1 := loopX_le_mul K_dh hst.1.2.2.1 (fun p => EC.queryX (.inl .pow8) p.2.2.1) (qP8 L_ik) fun p hp => cpaBnd_pow8_le B p.2.2.1 (hik p hp)
  have h2 := loopX_le_mul K_dh hst.1.2.2.2.1 (fun sb => EC.queryX (.inl .pow8) sb.2.2.1) (qP8 L_spk) fun sb hsb => cpaBnd_pow8_le B sb.2.2.1 (hspk_e sb hsb)
  have h3 := loopX_le_mul K_dh hst.1.2.2.2.2.1 (fun o => EC.queryX (.inl .pow8) o.2.2.1) (qP8 L_opk) fun o ho => cpaBnd_pow8_le B o.2.2.1 (hopk o ho)
  have h4 := loopX_le_mul K_dh hst.1.2.2.2.2.2.1 (fun se => EC.queryX (.inl .x25519Base) se.2.2.2.2.2.2.2.2.1 + qP8 L_xb_ans)
    (qXb L_ekSk + qP8 L_xb_ans) fun se hse => Nat.add_le_add_right (cpaBnd_x25519Base_le B se.2.2.2.2.2.2.2.2.1 (hek se hse)) _
  have h5 := Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaFinX.cpaFin_expr_le_formula (w := w) K hst hspk_k hinit
  have hmul : K_dh * qP8 L_ik + K_dh * qP8 L_spk + K_dh * qP8 L_opk + K_dh * (qXb L_ekSk + qP8 L_xb_ans) =
      K_dh * (qP8 L_ik + qP8 L_spk + qP8 L_opk + qXb L_ekSk + qP8 L_xb_ans) := by ring
  change loopX K_dh hst.1.2.2.1 (fun p => EC.queryX (.inl .pow8) p.2.2.1) +
      loopX K_dh hst.1.2.2.2.1 (fun sb => EC.queryX (.inl .pow8) sb.2.2.1) +
      loopX K_dh hst.1.2.2.2.2.1 (fun o => EC.queryX (.inl .pow8) o.2.2.1) +
      loopX K_dh hst.1.2.2.2.2.2.1 (fun se => EC.queryX (.inl .x25519Base) se.2.2.2.2.2.2.2.2.1 + qP8 L_xb_ans) +
      (4 * K_dh) * ((4 * K_dh) * (139 * (L_p8_ans / w + 1))) +
      Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaFinX.cpaKemCollX w K hst +
      Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaFinX.cpaBadKemX w K hst + EC.sampX .bool () ≤ _
  dsimp only [cpaFinBitsX, qP8, qXb, L_xb_ans, L_p8_ans] at h1 h2 h3 h4 hmul ⊢; omega

/-- Closed `pqECNatCpaG` specialization of `cpa_xFin_bits_of_bnd`. -/
theorem cpa_xFin_bits_G (S : Setup) (b : QueryBudget) {w : Nat} (hw : 64 ≤ w) (capG : AuthPTag → Nat) :
    let K := (AuthKindFuels.ofBudget S b).K_on; let K_dh := min K S.N_dh
    let A : AnsPred (reSampI pqAuthPrimIface (pqBaseSampFn w (cpa_hw0 hw))) := (nativeAnsAG pqAuthPrimAnsBridge capG : AnsPred pqAuthPrimIface)
    ∃ X, CompXB (I := reSampI pqAuthPrimIface (pqBaseSampFn w (cpa_hw0 hw))) A (pqAuthEMF w)
        (pqECNatCpaG w (cpa_hw0 hw) capG) (canonAuCpaR2 S b w (cpa_hw0 hw)).finish X ∧
      ∀ s (bb : Bool) (y : Option Bytes) {L_ik L_spk L_opk L_ekSk L_pqspk L_ss L_ct : Nat},
        let hst := cpaStateHst S b (cpa_hw0 hw) s
        (∀ p ∈ hst.1.2.2.1.take K_dh, p.2.2.1.length ≤ L_ik) →
        (∀ sb ∈ hst.1.2.2.2.1.take K_dh, sb.2.2.1.length ≤ L_spk) →
        (∀ o ∈ hst.1.2.2.2.2.1.take K_dh, o.2.2.1.length ≤ L_opk) →
        (∀ se ∈ hst.1.2.2.2.2.2.1.take K_dh, se.2.2.2.2.2.2.2.2.1.length ≤ L_ekSk) →
        (∀ sb ∈ hst.1.2.2.2.1.take K, sb.2.2.2.2.2.1.length ≤ L_pqspk) →
        (∀ r ∈ hst.2.1.take K, r.2.2.2.length ≤ L_ss ∧ r.2.2.1.length ≤ L_ct ∧ r.2.1.length ≤ L_pqspk) →
        X (.cons s (.cons bb (.cons y .nil))) ≤
          cpaFinBitsX w 6 capG 49 (fun g => 68 * capG g) (w + 14306) K K_dh L_ik L_spk L_opk L_ekSk L_pqspk L_ss L_ct :=
  cpa_xFin_bits_of_bnd S b hw capG _
    (le_of_eq (pqECNatReSampG_sampX w (cpa_hw0 hw) (pqBaseSampFn w (cpa_hw0 hw)) rfl (pqAuthPrimQuerySer (cpa_hw0 hw)) capG .bool ()))
    (cpaQueryBnd_pqECNatCpaG (cpa_hw0 hw) capG)

end OnlineArmsAndDispatches

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaDynX
