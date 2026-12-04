/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrCerts  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkIntRes
import Computational.Proofs.WordRAM.Compile.NatRangeCut
import Computational.Proofs.WordRAM.Compile.PqMFSampR
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Compile.Touched.NativePhase
import Computational.Proofs.WordRAM.Form1.SokS
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrRespFit

/-!
# Per-Arm `dispatchKeyIndQ` Shape/`exactX` & Query-Count Bounds (`PqCanonKiShcrArms`)

Untrusted proof module (`std3` axioms only). Discharges per-phase `exactX`, `RespLeaf`,
honest answer pullback, and `GuardedQueriesWithin` obligations for `#3` (`PQ-KI-RES-shcr`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrArms

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMWidthOK RAMWordWindow natToBits wordsFor)
open _root_.ReductionDsl (AtomicPureOp AtomicSort Comp Env Expr Iface PB PTag Ty Var
  bits bundleT drKeyT hdrT pqAtomicOps pqAtomicSig pqKeyIndCodec pqPrimIface sidT)
open _root_.SignalPqxdh (Bytes KeyIndQuery Primitives QueryBudget Setup SetupFits32
  keyIndSpec primImpl primSpec)
open _root_.SignalPqxdh.Costed (AuthPTag pqAuthPrimIface)
open _root_.SignalPqxdh.Security (keyIndKindCounts keyIndQueryKind)
open _root_.SignalPqxdh.Security.RAM (keyIndGame ramWireMin shcrWire)
open Computational.Proofs.SignalPqxdh.AtomicLift (aop compRename embedTy exprRename
  exprRename_eval finSidToNatExpr liftRen mapComp tlPrimKeyInd)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK
  (accPayToNatE atomicRNoneE dispatchKeyIndQ emptyRoAvlE finPairToNatE finTripleToNatE
   initPayToNatE keyIndCoreFuels ren2 ren3 ren4 ren5 ren6 roAvlTy roListAtomicTy roShadowQueryC runAt2 runAt3
   runAt4 runAt5 runAt6 shcrAccMidTy shcrActiveGenSpkLeg shcrCorruptLeg shcrGenOpkLeg
   shcrInitMidTy shcrInitPrin1KeyLeg shcrKindChDoneC shcrKindFinishC shcrKindStTy shcrLiftLegArmK
   shcrRegKeyLeg shcrResumePreRoC shcrRevDhLeg shcrRevSessLeg shcrRevSpkLeg shcrRoArmK
   shcrRoListAtomicE shcrSetRoRespC shcrTestLeg wkRen1 wkTop3)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH
  (shcrAccArmPostKH shcrAcceptPostRoCH shcrAcceptPreRoCH shcrInitArmPostKH shcrInitArmPreKH
   shcrInitiatePostRoCH shcrInitiatePreRoCH shcrKindHandlePostCH shcrKindHandlePreCH
   shcrKindResumeCH shcrResumePostRoCH tryPauseHC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (bits_le_of_lt_two_pow)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (compOps_of_compOpsB)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX exactX_le_dynX)
open Computational.Proofs.WordRAM.Compile.InlineBlobEq (inlineE)
open Computational.Proofs.WordRAM.Compile.InlineFinVal (finValExtra_le)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireCoins wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (wireEval_rename)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF pqAuthExtraTbl pqAuthMFOpB
  pqAuthMFOpB_of_pqMFOpB pqAuthMFTbl)
open Computational.Proofs.WordRAM.Compile.PqMFSampR (exprCalls_of_exprOps redOps2B sitesOK_of_compOps)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqEMF pqMFOpB pqMFOpB_covers pqMFTbl)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampI reSampR2)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge)
open Computational.Proofs.WordRAM.Native.PqQuerySer (pqAuthPrimQuerySer)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (hkdfDerive96_byte_lens sigSign_byte_len)
open Computational.Proofs.WordRAM.Form1.SokS (dynX_rename exprWork_rename)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCoreKReach (pqAuthPrim_gsuppFiniteAll)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (CanonWidths PBT canonAuthPrimC
  canonAuthPrimC_queries canonAuthPrimR2 castPB mapQueryComp mapQueryRed2 tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompWidenX (canonAuthPTagQueryG
  canonAuthPrimC_eq_X wdX widenAeadDomG widenDmkDomG widenPBEX widenSigDomG widenSpqrRecvDomG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (pqECNatAuthPrim
  pqECNatReSamp_queryX_bits_le pqECNatReSamp_sampX)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampIn2 redOps2B_pqMFOpB_clampIn2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiPrJ kiPrWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps (canonKiShcrHR2 shcrKH_pqMFOpB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (keyIndAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (PrimAnsHonest)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (pqPrimToAuthC pqPrimToAuthR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval
  (BLin BLin.eval BShp BShpOK CompHooks DXRes EnvBShp EnvBShpOK FuelPoly FuelPoly.add
   FuelPoly.const FuelPoly.eval FuelPoly.zero LoopCapTag OpHook baseOK compLoopCaps
   evalCompDXG evalExprDXG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXHooks
  (FuelPoly.lin auMkOpH auMkOpH_ok capShp capShp_ok layFlat sampleIndex_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXSound
  (BShp.le_ok CapsOK CompHooksOK OpHookOK evalCompDXG_sound)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXCore
  (auCkSOut bcapQCk bcapQCk_ok)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXArms (canonAuthPrimC_compRename)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXOff (compLoopCaps_canonAuthPrimC)

open _root_.MainSecurity (AllGameQueriesFit OracleRAMTransducer
  RAMMacros RAMSnapshot ShortAnsAt TwoStageRAMTransducer stepFuel)
open _root_.SignalPqxdh (SessionId primQueryBudget)
open _root_.SignalPqxdh.Security (stepCostBudgetRAM stepCostBudgetSplitRAM)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs
  (shcr1KeyKindBaseInit shcr1KeyKindInitC)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH
  (shcr1KeyKindHandlePostCH shcr1KeyKindHandlePreCH shcr1KeyKindResumeCH
   shcrKeyInd1KeyKindAtomicProgH)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileRed (compilePhase phaseFuel)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries GuardedQueriesWithin PhaseOKG
  compQFit wireEval_queriesWithin)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (InOK)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn cost_reSampC)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (keyIndRSer_t pbSer_t unitSer_t)
open Computational.Proofs.WordRAM.Compile.TwoStage (PreRel)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS costAtS_le_cost)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkIntRes
  (guardedQueriesWithin_mono guardedQueriesWithin_of_queries_zero
   phaseOKG_where_halts_and_sub_guarded)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (CanonAuthPTag ansBridgeReSamp
  decode_encode_of_retract pqAuthPrimWireSecW)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (shcrKH_toAuth_inRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (keyIndNativePrimAns
  redOps2B_canonAuthPrimR2 redOps2B_pqPrimToAuthR2 redOps2B_reSampR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (KernelSim2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (phaseOKG_q_where_halts_queries)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHoles2 (Arm2HonestFactsQ Arm2RunFactsQ arm2T)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn
  (clampFixedE clampFixedVal clampPhase1 clampPhase3 needsClamp pqPrimToAuthC_clampPhase1
   pqPrimToAuthC_clampPhase3 pqPrimToAuthR2_clampIn2 redQueriesIn2_clampIn2 renClamp1 renClamp3)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge
  (decodeOut_of_decode evalRAMPhase_honest_of_where)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels
  (canonKiAuthPrimC_cost_le canonKeyIndNatFuels keyIndNIO_ge_n pqCanonKindList)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline
  (Arm2ChainHonest Arm2QueryCap KeyIndChainHonestHyps KeyIndQueryCapHyps
   canonKiShcrHR2_costAtS_le canonKeyIndHeadlineFuels canonKeyIndHeadlineReds
   canonKeyIndHeadlineReds_of_ge64 canonKeyIndSplitNums canonKeyIndSplitOK)

open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec (Arm2PhaseLeaves canonSpace)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrDynX (KiShcrStrongPhasesQ KiShcrStrongPhasesQAt isGameKindB keyIndGame_kind_lt_two)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrLeaves (KiPrimInlTag kiShcrFB kiShcrHB kiShcr_exactX_cd_eq_zero kiShcr_exactX_init_le kiShcr_honestAns_to_nativeAnsA kiShcr_hw0 kiShcr_layoutOK_cd kiShcr_layoutOK_fin kiShcr_layoutOK_init kiShcr_layoutOK_post kiShcr_layoutOK_pre kiShcr_layoutOK_res kiShcr_shortAns_to_nativeAnsA queriesIn_canonKiPrim)
open Computational.Proofs.WordRAM.Form1.BlobLenReach (LeafAll)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrResClose (KiShcrWidthHyps LNLe RespLeaf ShcrCap gsupp_canonKiPrim_subset gsupp_canonKiShcrHR2_finish_bex gsupp_canonKiShcrHR2_resume_bex keyIndRdec_honest_encode_len_le kiShcrNBase kiShcrNTop kiShcr_fitsW_and_reach_cd kiShcr_fitsW_and_reach_fin kiShcr_fitsW_and_reach_init kiShcr_fitsW_and_reach_post kiShcr_fitsW_and_reach_pre kiShcr_fitsW_and_reach_res kiShcr_noDh_post kiShcr_noDh_pre kiShcr_noDh_res pair_bytes_len_le_of_encode pbSer_time_le_any shcrCap_keyIndQ shcrKH_clampPhase1_inRange wireEval_clampPhase1 wireEval_clampPhase3)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonPhaseLeaf (supportWhere_iso_subset)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes
  (CanonArm2PhaseOK KeyIndBudgetClamped clampBudget clampBudget_idem keyIndAdvOK_clampBudget
   keyIndBudgetClamped_clampBudget keyIndPqMFReds keyIndPqMFReds_of_ge64 pqCanonQFix pqCanonQKind
   res2ForAbstract_of_canonArm2 two_pow_18_le_keyIndNIO unboundedSide_clampBudget)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles
  (KeyIndNatFuels canonKiShcrHNatRC2Of keyIndPqMFRedsOf
   keyIndPqMFRedsOf_r_le keyIndPqMFRedsOf_shcr_desc_le_35)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt
  (canon2_hp_le_hm canonKiShcrH_redGenOK2HT canonSpace_lt_two_pow_w_of_ramWidthOK
   natCD_phaseOKG_and_touched_at natFin2_phaseOKG_and_touched_at natInit_phaseOKG_and_touched_at
   natPost_phaseOKG_and_touched_at natPre_phaseOKG_and_touched_at natRes_phaseOKG_and_touched_at
   pqCanon2Hp pqCanonDelta pqCanonFB pqCanonHB pqCanonHm pqCanonHm_add_ts_le
   pqCanonHm_natWidthAt_of_ramWidthOK pqCanonTSMax pqCanonWitnessBudgetA pqCanonWitnessBudgetB
   pqCanonWitnessSetup pqCanonWitnessSetup_fits32)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly
  (AdvGameBounded KeyIndAdvOK Res2ForAbstract ShcrIn₁Honest ShcrIn₂Honest UnboundedSide isGameKind
   keyIndNIO pqPrimAnsBudget supportHonest)
open Computational.Proofs.WordRAM.Form1.RestrictSupport
  (mem_supportWhere_bind supportWhere)
open Computational.Proofs.WordRAM.Native.DesSlope (ndesSlopeTD)
open Computational.Proofs.WordRAM.Native.Layout (LayOK layEnc)
open Computational.Proofs.WordRAM.Native.PqLay (bytes_encode_length)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec
  (keyIndQ_ndesSlopeTD_le layW_bool layW_fin2Pair layW_keyIndQ layW_pbPair natCdPC natFin2PC
   natHandlePC natInitPC natPrePC natResPC pbSer_tS_30_40M_le unitSer_tS_le)
open Computational.Proofs.WordRAM.Native.PqPhaseCodecAt (NatInvAt)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer
  (NoDhSecretsKeyInd boolLay bool_layEnc bool_layOK fin2PairLay fin2Pair_layEnc fin2Pair_layOK
   keyIndQLay keyIndQLay_noList keyIndQLay_noNatList keyIndQ_layEnc keyIndQ_layOK keyIndRSer
   keyIndRSer_bits nativeWire_bytes_decodeOut nativeWire_unit_decodeOut pbPairLay pbPair_layEnc
   pbPair_layOK pbSer pbSer_bits unitSer unitSer_bits valFitsW_of_noNatList)
open Computational.Proofs.WordRAM.Session.WireTransport
  (WireIso mem_supportWhere_map_query ramRunPhase_transport)

open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrCerts (accArmPost2G bytesBot canonX certPairOK_sound cert_accPost cert_corrupt cert_genOpk cert_genSpk cert_initPost cert_initPre cert_initPrin cert_regKey cert_resume cert_revDh cert_revSess cert_revSpk cert_roArm2 cert_test csAccPost csInitPost csInitPre csResume eraseLoopsC erase_accArmPost2G erase_initArmPost2G erase_initArmPre2G erase_resume2G erase_roArm2G initArmPost2G initArmPre2G kiPauseShp kiRTy kiRawAns kiRawHonestAns kiRawTightSiteD kiS0 legCertOK polyOn polyResume polyRo rShpHon rShpRaw respBShp resume2G roArm2G stShpHon stShpRaw)

open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrRespFit
  (canonKiShcrHR2_cd_eq canonKiShcrHR2_fin_eq canonKiShcrHR2_init_eq
   canonKiShcrHR2_post_eq canonKiShcrHR2_pre_eq canonKiShcrHR2_res_eq)

abbrev L_ki : ℕ := 116509

theorem mem_gsupp_pure_ki {S0 : _root_.ReductionDsl.Sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S0 T} {A : AnsPred I} {α : Type} {a y : α}
    (h : y ∈ gsupp I A (pure a)) : y = a :=
  (Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach.mem_gsupp_pure_iff A).mp h

theorem mem_gsupp_bind_ki {S0 : _root_.ReductionDsl.Sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S0 T} (A : AnsPred I) {α β : Type}
    {oa : OracleComp (unifSpec + wireSpec I) α}
    {g : α → OracleComp (unifSpec + wireSpec I) β} {x : α} {y : β}
    (hx : x ∈ gsupp I A oa) (hy : y ∈ gsupp I A (g x)) :
    y ∈ gsupp I A (oa >>= g) :=
  (Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach.mem_gsupp_bind_iff A oa g y).mpr
    ⟨x, hx, hy⟩

theorem mem_gsupp_bind_inv_ki {S0 : _root_.ReductionDsl.Sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S0 T} (A : AnsPred I) {α β : Type}
    {oa : OracleComp (unifSpec + wireSpec I) α}
    {g : α → OracleComp (unifSpec + wireSpec I) β} {y : β}
    (hy : y ∈ gsupp I A (oa >>= g)) :
    ∃ x ∈ gsupp I A oa, y ∈ gsupp I A (g x) :=
  (Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach.mem_gsupp_bind_iff A oa g y).mp hy

theorem respLeaf_of_respBShp (B : ℕ) :
    ∀ (t : Ty pqAtomicSig) (v : t.denote),
      BShpOK L_ki t (respBShp B (max 1568 B) t) v → LeafAll (RespLeaf B) t v
  | .base b, v, h => by
      cases b with
      | pbytes m =>
        dsimp only [respBShp, BShpOK, baseOK, BLin.eval, RespLeaf, LeafAll] at h ⊢
        split_ifs with hm <;> simp only [hm, ↓reduceIte] at h <;> omega
      | bytes m =>
        dsimp only [respBShp, BShpOK, baseOK, BLin.eval, RespLeaf, LeafAll] at h ⊢
        split_ifs with hm <;> simp only [hm, ↓reduceIte] at h <;> omega
      | _ => trivial
  | .nat, _, _ | .unit, _, _ | .bool, _, _ => trivial
  | .prod t u, (a, b), h => ⟨respLeaf_of_respBShp B t a h.1, respLeaf_of_respBShp B u b h.2⟩
  | .sum t _, .inl a, h => respLeaf_of_respBShp B t a (h.1 a rfl)
  | .sum _ u, .inr b, h => respLeaf_of_respBShp B u b (h.2 b rfl)
  | .opt _, none, _ => trivial
  | .opt t, some a, h => respLeaf_of_respBShp B t a (h a rfl)
  | .list _, [], _ => fun _ hx => by cases hx
  | .list t, a :: as, h => fun x hx => respLeaf_of_respBShp B t x (h x hx)
  | .tbl t, f, h => fun i => respLeaf_of_respBShp B t (f i) (h i)

theorem respLeaf64_of_rShpHon {S : Setup} (r : ((pqKeyIndCodec S).R).denote)
    (h : BShpOK L_ki kiRTy (rShpHon kiRTy) r) :
    LeafAll (RespLeaf 64) ((pqKeyIndCodec S).R) r := by
  have hm : max 1568 64 = 1568 := by decide
  exact respLeaf_of_respBShp 64 kiRTy r (by simpa only [rShpHon, hm] using h)

theorem bShpOK_bytesBot_of_leafLen {L : ℕ} (hL : 116508 ≤ L) :
    ∀ (t : Ty pqAtomicSig) (v : t.denote),
      LeafAll (RespLeaf 116508) t v → BShpOK L t (bytesBot ⟨0, 1⟩ t) v
  | .base b, v, h => by
      cases b with
      | pbytes m =>
        dsimp only [RespLeaf, LeafAll] at h
        have hle : v.length ≤ 116508 := by
          split_ifs at h with hm
          · have : max 1568 116508 = 116508 := by decide
            omega
          · exact h
        show v.length ≤ 0 + 1 * L; omega
      | bytes m =>
        dsimp only [RespLeaf, LeafAll] at h
        have hle : v.length ≤ 116508 := by
          split_ifs at h with hm
          · have : max 1568 116508 = 116508 := by decide
            omega
          · exact h
        show v.length ≤ 0 + 1 * L; omega
      | _ => trivial
  | .nat, _, _ | .unit, _, _ | .bool, _, _ => trivial
  | .prod t u, (a, b), h =>
      ⟨bShpOK_bytesBot_of_leafLen hL t a h.1, bShpOK_bytesBot_of_leafLen hL u b h.2⟩
  | .sum t _, .inl a, h =>
      ⟨(fun _ ha => by cases ha; exact bShpOK_bytesBot_of_leafLen hL t a h),
       (fun _ hb => by cases hb)⟩
  | .sum _ u, .inr b, h =>
      ⟨(fun _ ha => by cases ha),
       (fun _ hb => by cases hb; exact bShpOK_bytesBot_of_leafLen hL u b h)⟩
  | .opt _, none, _ => fun _ ha => by cases ha
  | .opt t, some a, h => fun _ ha => by cases ha; exact bShpOK_bytesBot_of_leafLen hL t a h
  | .list _, [], _ => fun _ hx => by cases hx
  | .list t, a :: as, h => fun x hx => bShpOK_bytesBot_of_leafLen hL t x (h x hx)
  | .tbl t, f, h => fun i => bShpOK_bytesBot_of_leafLen hL t (f i) (h i)

theorem keyIndQ_respLeaf116508 {S : Setup} {q : KeyIndQuery S}
    (hq : ((keyIndGame S).encQ q).length ≤ 2 ^ 20) :
    LeafAll (RespLeaf 116508) ((pqKeyIndCodec S).Q) ((pqKeyIndCodec S).qenc q) := by
  have hbnd : ∀ bu : _root_.SignalPqxdh.PreKeyBundleInput,
      (BitCodec.encode bu).length ≤ 2 ^ 20 →
      LeafAll (RespLeaf 116508) (bundleT (ℓ := 0) (Pt := Empty)) (_root_.ReductionDsl.bundleV bu) := by
    intro bu hbu
    have hg := Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight.preKeyBundle_bytes_encode_len_ge bu
    have hopk : match bu.opkB? with
        | none => True
        | some (_, pk) => pk.length ≤ 116508 := by
      rcases hop : bu.opkB? with _ | ⟨oid, pk⟩
      · trivial
      · have h1 : (BitCodec.encode (some (oid, pk))).length ≤ (BitCodec.encode bu).length := by
          change (BitCodec.encode (some (oid, pk))).length ≤
            (BitCodec.encode bu.ikB ++ BitCodec.encode bu.spkId ++ BitCodec.encode bu.spkB ++
              BitCodec.encode bu.spkSig ++ BitCodec.encode bu.opkB? ++ BitCodec.encode bu.pqspkId ++
              BitCodec.encode bu.pqspkB ++ BitCodec.encode bu.pqspkSig).length
          rw [hop]; simp only [List.length_append]; omega
        have h2 : 9 * pk.length + 1 ≤ (BitCodec.encode (some (oid, pk))).length := by
          change 9 * pk.length + 1 ≤ (true :: (BitCodec.encode oid ++ BitCodec.encode pk)).length
          simp only [List.length_cons, List.length_append, bytes_encode_length]; omega
        omega
    refine ⟨?_, trivial, ?_, ?_, ?_, trivial, ?_, ?_⟩
    · show bu.ikB.length ≤ 116508; omega
    · show bu.spkB.length ≤ 116508; omega
    · show bu.spkSig.length ≤ 116508; omega
    · rcases hop : bu.opkB? with _ | ⟨oid, pk⟩
      · simp only [_root_.ReductionDsl.bundleV, hop, LeafAll]
      · rw [hop] at hopk; simp only [_root_.ReductionDsl.bundleV, hop, LeafAll]; exact ⟨trivial, hopk⟩
    · show bu.pqspkB.length ≤ max 1568 116508; omega
    · show bu.pqspkSig.length ≤ 116508; omega
  have hhdr : ∀ hd : _root_.SignalPqxdh.HandshakeHdr,
      (BitCodec.encode hd).length ≤ 2 ^ 20 →
      LeafAll (RespLeaf 116508) (hdrT (ℓ := 0) (Pt := Empty)) (_root_.ReductionDsl.hdrV hd) := by
    intro hd hhd
    have hg : 9 * (hd.ikAPk.length + hd.ekAPk.length + hd.kemCt.length) + 3 ≤
        (BitCodec.encode hd).length := by
      change _ ≤ (BitCodec.encode hd.ikAPk ++ BitCodec.encode hd.ekAPk ++
        BitCodec.encode hd.spkId ++ BitCodec.encode hd.opkId? ++ BitCodec.encode hd.pqspkId ++
        BitCodec.encode hd.kemCt).length
      simp only [List.length_append, bytes_encode_length]; omega
    refine ⟨?_, ?_, trivial, ?_, trivial, ?_⟩
    · show hd.ikAPk.length ≤ 116508; omega
    · show hd.ekAPk.length ≤ 116508; omega
    · show LeafAll (S := pqAtomicSig) (RespLeaf 116508) (.opt (.base .pu32)) hd.opkId?
      cases hd.opkId? <;> trivial
    · show hd.kemCt.length ≤ max 1568 116508; omega
  cases q with
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | revealDhSecrets | revealSpkSk _ _ =>
    trivial
  | testSession s | revealSessionKey s => cases s <;> trivial
  | initiateOPK u i bu =>
    have hbu : (BitCodec.encode bu).length ≤ 2 ^ 20 := by
      have : (BitCodec.encode bu).length ≤ ((keyIndGame S).encQ (.initiateOPK u i bu)).length := by
        change (BitCodec.encode bu).length ≤ (BitCodec.encode (4 : ℕ) ++ BitCodec.encode u ++
          BitCodec.encode i ++ BitCodec.encode bu).length
        simp only [List.length_append]; omega
      omega
    exact ⟨trivial, trivial, hbnd bu hbu⟩
  | initiateNoOPK u i bu =>
    have hbu : (BitCodec.encode bu).length ≤ 2 ^ 20 := by
      have : (BitCodec.encode bu).length ≤ ((keyIndGame S).encQ (.initiateNoOPK u i bu)).length := by
        change (BitCodec.encode bu).length ≤ (BitCodec.encode (5 : ℕ) ++ BitCodec.encode u ++
          BitCodec.encode i ++ BitCodec.encode bu).length
        simp only [List.length_append]; omega
      omega
    exact ⟨trivial, trivial, hbnd bu hbu⟩
  | acceptOPK u j o hd =>
    have hhd : (BitCodec.encode hd).length ≤ 2 ^ 20 := by
      have : (BitCodec.encode hd).length ≤ ((keyIndGame S).encQ (.acceptOPK u j o hd)).length := by
        change (BitCodec.encode hd).length ≤ (BitCodec.encode (6 : ℕ) ++ BitCodec.encode u ++
          BitCodec.encode j ++ BitCodec.encode o ++ BitCodec.encode hd).length
        simp only [List.length_append]; omega
      omega
    exact ⟨trivial, trivial, trivial, hhdr hd hhd⟩
  | acceptNoOPK u j k hd =>
    have hhd : (BitCodec.encode hd).length ≤ 2 ^ 20 := by
      have : (BitCodec.encode hd).length ≤ ((keyIndGame S).encQ (.acceptNoOPK u j k hd)).length := by
        change (BitCodec.encode hd).length ≤ (BitCodec.encode (7 : ℕ) ++ BitCodec.encode u ++
          BitCodec.encode j ++ BitCodec.encode k ++ BitCodec.encode hd).length
        simp only [List.length_append]; omega
      omega
    exact ⟨trivial, trivial, trivial, hhdr hd hhd⟩
  | roQuery sec =>
    have hs := Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight.keyIndGame_roQuery_len_le hq
    show sec.length ≤ 116508; omega
  | registerKey sk =>
    have hs := Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight.keyIndGame_registerKey_len_le hq
    show sk.length ≤ 116508; omega

/-! ### Honest Answer Pullback & `supportWhere` → `gsupp kiRawHonestAns` -/

theorem kiRawHonestAns_of_primAnsHonest {w : ℕ} (hw0 : 0 < w)
    (pt : PTag) (x : (pqAuthPrimIface.dom (.inl pt)).denote)
    (a' : primSpec.Range ((kiPrWS w hw0).toQ (.inl pt) x))
    (hH : PrimAnsHonest ((kiPrWS w hw0).toQ (.inl pt) x) a') :
    kiRawHonestAns (.inl pt) x ((kiPrWS w hw0).ansBack (.inl pt) x a') := by
  obtain ⟨P, hP, _, ha⟩ := hH
  cases pt with
  | x25519 =>
    simp [kiPrWS, pqAuthPrimWireSecW, primImpl] at ha
    subst ha; exact hP.x25519_len _ _
  | x25519Base =>
    simp [kiPrWS, pqAuthPrimWireSecW, primImpl] at ha
    subst ha; exact hP.x25519Base_len _
  | isCanonical | sigVerify _ => trivial
  | pow8 =>
    simp [kiPrWS, pqAuthPrimWireSecW, primImpl] at ha
    subst ha; exact hP.pow8_len _
  | sigPkGen =>
    simp [kiPrWS, pqAuthPrimWireSecW, primImpl] at ha
    subst ha; rw [hP.sigPkGen_eq_x25519Base]; exact hP.x25519Base_len _
  | sigSign _ =>
    simp [kiPrWS, pqAuthPrimWireSecW, primImpl] at ha
    subst ha; exact sigSign_byte_len hP _ _ _
  | kemKeyGen =>
    simp [kiPrWS, pqAuthPrimWireSecW, primImpl] at ha
    subst ha; exact hP.kemKeyGen_valid _
  | kemEncaps =>
    simp [kiPrWS, pqAuthPrimWireSecW, primImpl] at ha
    subst ha
    intro p hp
    exact hP.kemEncaps_len _ _ p.1 p.2 hp
  | kemDecaps =>
    simp [kiPrWS, pqAuthPrimWireSecW, primImpl] at ha
    subst ha
    intro p hp
    exact hP.kemDecaps_len _ _ p hp
  | hkdfDerive96 _ =>
    simp [kiPrWS, pqAuthPrimWireSecW, primImpl] at ha
    subst ha
    exact hkdfDerive96_byte_lens hP _

abbrev kiHonPull {w : ℕ} (hw0 : 0 < w) :
    ∀ q : (wireSpec (kiPrJ w hw0)).Domain, (wireSpec (kiPrJ w hw0)).Range q → Prop :=
  fun q a => ∃ a', PrimAnsHonest ((kiPrWS w hw0).toQ q.1 q.2) a' ∧
    (kiPrWS w hw0).ansBack q.1 q.2 a' = a

theorem supportWhere_coins_eq {w : ℕ} (hw0 : 0 < w) {α : Type}
    (oa : OracleComp unifSpec α) :
    supportWhere (kiHonPull hw0) (simulateQ (wireCoins (kiPrJ w hw0)) oa) =
      support oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp [supportWhere]
  | query_bind u mx ih =>
    change (⋃ v, supportWhere (kiHonPull hw0) (simulateQ (wireCoins (kiPrJ w hw0)) (mx v))) =
      ⋃ v, support (mx v)
    simp only [ih]

theorem supportWhere_reSampC_sub_gsupp_hon {w : ℕ} (hw0 : 0 < w) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (c : Comp pqAtomicOps pqAuthPrimIface Γ t),
      QueriesIn (KiPrimInlTag tightWidths) (reSampC (pqBaseSampFn w hw0) c) →
      ∀ (ρ : Env Γ),
        supportWhere (kiHonPull hw0) (wireEval (reSampC (pqBaseSampFn w hw0) c) ρ) ⊆
          gsupp pqAuthPrimIface kiRawHonestAns (wireEval c ρ) := by
  intro Γ t c hQ ρ
  induction c with
  | ret e =>
    intro y hy
    have h1 : y = e.eval ρ := by simpa [reSampC, wireEval, supportWhere] using hy
    subst h1
    exact (Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach.mem_gsupp_pure_iff _).mpr rfl
  | sample s e =>
    intro y hy
    change y ∈ supportWhere (kiHonPull hw0)
      (simulateQ (wireCoins (kiPrJ w hw0)) (pqBaseSampFn w hw0 s (e.eval ρ))) at hy
    rw [supportWhere_coins_eq hw0] at hy
    change y ∈ gsupp pqAuthPrimIface kiRawHonestAns
      (simulateQ (wireCoins pqAuthPrimIface) (pqAuthPrimIface.smp.samp s (e.eval ρ)))
    rw [Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach.gsupp_coins_eq kiRawHonestAns,
        ← Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCanonDomShort.pqBaseSampFn_support_eq w hw0 s (e.eval ρ)]
    exact hy
  | query g e =>
    intro y hy
    obtain ⟨_, pt, rfl⟩ := hQ
    let q0 : (wireSpec (kiPrJ w hw0)).Domain := ⟨.inl pt, e.eval ρ⟩
    have hp : kiHonPull hw0 q0 y := by
      change y ∈ ⋃ (a : _) (_ : kiHonPull hw0 q0 a), ({a} : Set _) at hy
      obtain ⟨a, hy1⟩ := Set.mem_iUnion.mp hy
      obtain ⟨ha, hy2⟩ := Set.mem_iUnion.mp hy1
      cases Set.mem_singleton_iff.mp hy2
      exact ha
    obtain ⟨a', hHon, rfl⟩ := hp
    exact Computational.Proofs.WordRAM.Compile.QueryG.mem_gsupp_query kiRawHonestAns
      (.inl pt) (e.eval ρ) _ (kiRawHonestAns_of_primAnsHonest hw0 pt (e.eval ρ) a' hHon)
  | bind c k ihc ihk =>
    intro y hy
    dsimp only [reSampC, wireEval] at hy
    rw [mem_supportWhere_bind] at hy
    obtain ⟨x, hx, hyk⟩ := hy
    exact mem_gsupp_bind_ki kiRawHonestAns
      (ihc hQ.1 ρ hx) (ihk hQ.2 (.cons x ρ) hyk)
  | ite b c d ihc ihd =>
    dsimp only [reSampC, wireEval]; split_ifs <;> [exact ihc hQ.1 ρ; exact ihd hQ.2 ρ]
  | caseOpt e n s ihn ihs =>
    dsimp only [reSampC, wireEval]; cases e.eval ρ <;> [exact ihn hQ.1 ρ; exact ihs hQ.2 _]
  | caseSum e l r ihl ihr =>
    dsimp only [reSampC, wireEval]; cases e.eval ρ <;> [exact ihl hQ.1 _; exact ihr hQ.2 _]
  | iter m e body ihb =>
    dsimp only [QueriesIn, reSampC] at hQ
    dsimp only [reSampC, wireEval]
    suffices ∀ a0,
        supportWhere (kiHonPull hw0)
          (_root_.ReductionDsl.iterM (fun a => wireEval (reSampC (pqBaseSampFn w hw0) body)
            (.cons a ρ)) m a0) ⊆
        gsupp pqAuthPrimIface kiRawHonestAns
          (_root_.ReductionDsl.iterM (fun a => wireEval body (.cons a ρ)) m a0)
      from this (e.eval ρ)
    induction m with
    | zero =>
      intro a0 y hy
      have h1 : y = a0 := by simpa [_root_.ReductionDsl.iterM, supportWhere] using hy
      subst h1
      exact (Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach.mem_gsupp_pure_iff _).mpr rfl
    | succ m ihm =>
      intro a0 y hy
      dsimp only [_root_.ReductionDsl.iterM] at hy ⊢
      rw [mem_supportWhere_bind] at hy
      obtain ⟨a1, ha1, hy'⟩ := hy
      exact mem_gsupp_bind_ki kiRawHonestAns
        (ihb hQ (.cons a0 ρ) ha1) (ihm a1 hy')
  | findM M l p ihp =>
    dsimp only [QueriesIn, reSampC] at hQ
    dsimp only [reSampC, wireEval]
    generalize (l.eval ρ).take M = xs
    induction xs with
    | nil =>
      intro y hy
      have h1 : y = none := by simpa [_root_.ReductionDsl.findML, supportWhere] using hy
      subst h1
      exact (Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach.mem_gsupp_pure_iff _).mpr rfl
    | cons x xs ih =>
      intro y hy
      dsimp only [_root_.ReductionDsl.findML] at hy ⊢
      rw [mem_supportWhere_bind] at hy
      obtain ⟨b, hb, hy'⟩ := hy
      refine mem_gsupp_bind_ki kiRawHonestAns
        (ihp hQ (.cons x ρ) hb) ?_
      cases b
      · exact ih hy'
      · have h1 : y = some x := by simpa [supportWhere] using hy'
        subst h1
        exact (Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach.mem_gsupp_pure_iff _).mpr rfl
  | anyM M l p ihp =>
    dsimp only [QueriesIn, reSampC] at hQ
    dsimp only [reSampC, wireEval]
    generalize (l.eval ρ).take M = xs
    induction xs with
    | nil =>
      intro y hy
      have h1 : y = false := by simpa [_root_.ReductionDsl.anyML, supportWhere] using hy
      subst h1
      exact (Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach.mem_gsupp_pure_iff _).mpr rfl
    | cons x xs ih =>
      intro y hy
      dsimp only [_root_.ReductionDsl.anyML] at hy ⊢
      rw [mem_supportWhere_bind] at hy
      obtain ⟨b, hb, hy'⟩ := hy
      refine mem_gsupp_bind_ki kiRawHonestAns
        (ihp hQ (.cons x ρ) hb) ?_
      cases b
      · exact ih hy'
      · have h1 : y = true := by simpa [supportWhere] using hy'
        subst h1
        exact (Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach.mem_gsupp_pure_iff _).mpr rfl
  | mapM M l f ihf =>
    dsimp only [QueriesIn, reSampC] at hQ
    dsimp only [reSampC, wireEval]
    generalize (l.eval ρ).take M = xs
    induction xs with
    | nil =>
      intro y hy
      have h1 : y = [] := by simpa [_root_.ReductionDsl.mapML, supportWhere] using hy
      subst h1
      exact (Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach.mem_gsupp_pure_iff _).mpr rfl
    | cons x xs ih =>
      intro y hy
      dsimp only [_root_.ReductionDsl.mapML] at hy ⊢
      rw [mem_supportWhere_bind] at hy
      obtain ⟨hd, hhd, hy'⟩ := hy
      rw [mem_supportWhere_bind] at hy'
      obtain ⟨tl, htl, hy''⟩ := hy'
      have h1 : y = hd :: tl := by simpa [supportWhere] using hy''
      subst h1
      exact mem_gsupp_bind_ki kiRawHonestAns
        (ihf hQ (.cons x ρ) hhd)
        (mem_gsupp_bind_ki kiRawHonestAns
          (ih htl)
          ((Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach.mem_gsupp_pure_iff _).mpr rfl))
  | consumeFirstM M l p mk ihp =>
    dsimp only [QueriesIn, reSampC] at hQ
    dsimp only [reSampC, wireEval]
    generalize (l.eval ρ).take M = xs
    induction xs with
    | nil =>
      rintro ⟨y1, y2⟩ hy
      obtain ⟨rfl, rfl⟩ : y1 = false ∧ y2 = [] := by
        simpa [_root_.ReductionDsl.consumeFirstML, supportWhere] using hy
      exact (Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach.mem_gsupp_pure_iff _).mpr rfl
    | cons x xs ih =>
      rintro ⟨y1, y2⟩ hy
      dsimp only [_root_.ReductionDsl.consumeFirstML] at hy ⊢
      rw [mem_supportWhere_bind] at hy
      obtain ⟨b, hb, hy'⟩ := hy
      refine mem_gsupp_bind_ki kiRawHonestAns
        (ihp hQ (.cons x ρ) hb) ?_
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at hy' ⊢
        rw [mem_supportWhere_bind] at hy'
        obtain ⟨pr, hpr, hy''⟩ := hy'
        obtain ⟨rfl, rfl⟩ : y1 = pr.1 ∧ y2 = x :: pr.2 := by simpa [supportWhere] using hy''
        exact mem_gsupp_bind_ki kiRawHonestAns
          (ih hpr)
          ((Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach.mem_gsupp_pure_iff _).mpr rfl)
      · simp only [↓reduceIte] at hy' ⊢
        obtain ⟨rfl, rfl⟩ : y1 = true ∧ y2 = mk.eval (.cons x ρ) :: xs := by
          simpa [supportWhere] using hy'
        exact (Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach.mem_gsupp_pure_iff _).mpr rfl
  | foldM M l z f ihf =>
    dsimp only [QueriesIn, reSampC] at hQ
    dsimp only [reSampC, wireEval]
    generalize (l.eval ρ).take M = xs
    suffices ∀ acc0,
        supportWhere (kiHonPull hw0)
          (_root_.ReductionDsl.foldML (fun x acc => wireEval (reSampC (pqBaseSampFn w hw0) f)
            (.cons x (.cons acc ρ))) acc0 xs) ⊆
        gsupp pqAuthPrimIface kiRawHonestAns
          (_root_.ReductionDsl.foldML (fun x acc => wireEval f (.cons x (.cons acc ρ))) acc0 xs)
      from this (z.eval ρ)
    induction xs with
    | nil =>
      intro acc0 y hy
      have h1 : y = acc0 := by simpa [_root_.ReductionDsl.foldML, supportWhere] using hy
      subst h1
      exact (Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach.mem_gsupp_pure_iff _).mpr rfl
    | cons x xs ih =>
      intro acc0 y hy
      dsimp only [_root_.ReductionDsl.foldML] at hy ⊢
      rw [mem_supportWhere_bind] at hy
      obtain ⟨acc1, hacc1, hy'⟩ := hy
      exact mem_gsupp_bind_ki kiRawHonestAns
        (ihf hQ (.cons x (.cons acc0 ρ)) hacc1) (ih acc1 hy')

/-! ### `init`, `resume`, `finish`, and `dispatchKeyIndQ` Shape & `dynX` Closers -/

theorem init_shcrSt_bShpOK (B C1 C2 : ℕ) (bb : Bool) (tb : Option (ℕ × ℕ)) (sIdx : ℕ)
    (pk sk : Bytes) (hpk : pk.length ≤ 1568) (hsk : sk.length ≤ 3168) :
    BShpOK L_ki (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy)
      (Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrCerts.kiShcrStShp B C1 C2).1
      ((bb, ([], ([], ([], ([], ([], ([], ([], ([], ([], [])))))))))),
       (tb, (pk, (sk, (0, ([], ([], (sIdx, pk)))))))) := by
  have htb : BShpOK L_ki (.opt (.prod .nat .nat)) (none, none) tb :=
    fun _ _ => ⟨trivial, trivial⟩
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndStateTy, embedTy,
    Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrCerts.kiShcrStShp, BShpOK]
  exact And.intro
    (And.intro trivial (And.intro (fun _ h => nomatch h) (And.intro (fun _ h => nomatch h)
      (And.intro (fun _ h => nomatch h) (And.intro (fun _ h => nomatch h)
        (And.intro (fun _ h => nomatch h) (And.intro (fun _ h => nomatch h)
          (And.intro (fun _ h => nomatch h) (And.intro (fun _ h => nomatch h)
            (And.intro (fun _ h => nomatch h) (fun _ h => nomatch h)))))))))))
    (And.intro htb (And.intro (show pk.length ≤ 1568 + 0 * L_ki by omega)
      (And.intro (show sk.length ≤ 3168 + 0 * L_ki by omega)
        (And.intro trivial (And.intro (fun _ h => nomatch h) (And.intro (fun _ h => nomatch h)
          (And.intro trivial (show pk.length ≤ 1568 + 1 * L_ki by omega))))))))

theorem init_roAvl_bShpOK (B C1 C2 : ℕ) {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ) :
    BShpOK L_ki roAvlTy
      (Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrCerts.kiShcrStShp B C1 C2).2
      (emptyRoAvlE.eval ρ) :=
  ⟨trivial, trivial,
   fun _ => ⟨show ([] : Bytes).length ≤ (32 + 5 * B) + 1 * L_ki by simp,
     show ([] : Bytes).length ≤ B + 0 * L_ki by simp,
     show ([] : Bytes).length ≤ B + 0 * L_ki by simp,
     show ([] : Bytes).length ≤ B + 0 * L_ki by simp⟩,
   fun _ => ⟨trivial, trivial, trivial⟩⟩

theorem init_bShpOK (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    (x : Bytes × Bytes) :
    ∀ v ∈ gsupp (kiPrJ w hw0) (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
        (wireEval (canonKiShcrHR2 S b w hw0).init (.cons x .nil)),
      BShpOK L_ki shcrKindStTy stShpRaw v.2 ∧ BShpOK L_ki shcrKindStTy stShpHon v.2 := by
  intro v hv
  have hv0 := gsupp_canonKiPrim_subset hw0 keyIndAnsCap
    (clampPhase1 (shcr1KeyKindInitC S b)) (shcrKH_clampPhase1_inRange S b) (.cons x .nil) hv
  rw [wireEval_clampPhase1] at hv0
  let x' := clampFixedVal (.prod (PB 1568) (PB 3168)) x
  have hx1 : x'.1.length ≤ 1568 := List.length_take_le 1568 x.1
  have hx2 : x'.2.length ≤ 3168 := List.length_take_le 3168 x.2
  dsimp only [shcr1KeyKindInitC, wireEval] at hv0
  obtain ⟨u, hu, hv1⟩ := mem_gsupp_bind_inv_ki _ hv0
  have heq := mem_gsupp_pure_ki hv1
  subst heq
  have havlR : BShpOK L_ki roAvlTy stShpRaw.2 (emptyRoAvlE.eval (.cons u (.cons x' .nil))) :=
    init_roAvl_bShpOK 14563 14563 14563 _
  have havlH : BShpOK L_ki roAvlTy stShpHon.2 (emptyRoAvlE.eval (.cons u (.cons x' .nil))) :=
    init_roAvl_bShpOK 64 1568 3168 _
  have hBase : BShpOK L_ki (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy) stShpRaw.1 u.2 ∧
      BShpOK L_ki (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy) stShpHon.1 u.2 := by
    dsimp only [shcr1KeyKindBaseInit] at hu
    split_ifs at hu with h0
    · dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV, mapComp, wireEval] at hu
      obtain ⟨bb, _, hu'⟩ := mem_gsupp_bind_inv_ki _ hu
      cases mem_gsupp_pure_ki hu'
      exact ⟨init_shcrSt_bShpOK 14563 14563 14563 bb none _ x'.1 x'.2 hx1 hx2,
        init_shcrSt_bShpOK 64 1568 3168 bb none _ x'.1 x'.2 hx1 hx2⟩
    · dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV, mapComp, wireEval] at hu
      obtain ⟨i1, _, hu1⟩ := mem_gsupp_bind_inv_ki _ hu
      obtain ⟨i2, _, hu2⟩ := mem_gsupp_bind_inv_ki _ hu1
      obtain ⟨bb, _, hu3⟩ := mem_gsupp_bind_inv_ki _ hu2
      cases mem_gsupp_pure_ki hu3
      exact ⟨init_shcrSt_bShpOK 14563 14563 14563 bb (some (i1, 0)) i2 x'.1 x'.2 hx1 hx2,
        init_shcrSt_bShpOK 64 1568 3168 bb (some (i1, 0)) i2 x'.1 x'.2 hx1 hx2⟩
  exact ⟨⟨hBase.1, havlR⟩, ⟨hBase.2, havlH⟩⟩

/-! ### Zero-`dynX` / Zero-`CapsOK`-`rfl` Honest-Shape Closers (`certPairOK_hon_sound`) -/

private theorem popCap_len {cs : List LoopCapTag} {pc : LoopCapTag × List LoopCapTag}
    (h : Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.popCap cs = some pc) :
    cs.length = 1 + pc.2.length := by
  cases cs with
  | nil => simp [Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.popCap] at h
  | cons t ts =>
    simp only [Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.popCap, Option.some.injEq] at h
    subst h; simp [Nat.add_comm]

set_option linter.unusedSimpArgs false in
private theorem evalExprDXG_len (H : OpHook) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (cs : List LoopCapTag) (sh : EnvBShp Γ) (e : Expr pqAtomicOps Γ t) (r : DXRes t),
      evalExprDXG H cs sh e = some r →
      cs.length = (Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.exprLoopCaps e).length + r.2.2.length := by
  intro Γ t cs sh e
  induction e generalizing cs with
  | var _ | unit | bool _ | nat _ | none | nil =>
    intro r h; simp only [evalExprDXG, Option.some.injEq] at h; subst h; simp [Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.exprLoopCaps]
  | mulK _ a ih | divK _ a ih | modK _ a ih | not a ih | fst a ih | snd a ih
  | inl a ih | inr a ih | some a ih | len a ih | tconst a ih =>
    intro r h
    simp only [evalExprDXG, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨ra, ha, rfl⟩ := h
    simpa [Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.exprLoopCaps] using ih cs sh ra ha
  | op o a ih =>
    intro r h
    simp only [evalExprDXG, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨ra, ha, _, _, rfl⟩ := h
    simpa [Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.exprLoopCaps] using ih cs sh ra ha
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb | tget a b iha ihb =>
    intro r h
    simp only [evalExprDXG, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨ra, ha, rb, hb, rfl⟩ := h
    have h1 := iha cs sh ra ha
    have h2 := ihb ra.2.2 sh rb hb
    simp only [Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.exprLoopCaps, List.length_append]
    omega
  | letE a b iha ihb =>
    intro r h
    simp only [evalExprDXG, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨ra, ha, rb, hb, rfl⟩ := h
    have h1 := iha cs sh ra ha
    have h2 := ihb ra.2.2 (.cons ra.2.1 sh) rb hb
    simp only [Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.exprLoopCaps, List.length_append]
    omega
  | ite a b c iha ihb ihc | tset a b c iha ihb ihc =>
    intro r h
    simp only [evalExprDXG, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨ra, ha, rb, hb, rc, hc, rfl⟩ := h
    have h1 := iha cs sh ra ha
    have h2 := ihb ra.2.2 sh rb hb
    have h3 := ihc rb.2.2 sh rc hc
    simp only [Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.exprLoopCaps, List.length_append]
    omega
  | caseOpt a b c iha ihb ihc =>
    intro r h
    simp only [evalExprDXG, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨ra, ha, rb, hb, rc, hc, rfl⟩ := h
    have h1 := iha cs sh ra ha
    have h2 := ihb ra.2.2 sh rb hb
    have h3 := ihc rb.2.2 (.cons ra.2.1 sh) rc hc
    simp only [Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.exprLoopCaps, List.length_append]
    omega
  | caseSum a b c iha ihb ihc =>
    intro r h
    simp only [evalExprDXG, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨ra, ha, rb, hb, rc, hc, rfl⟩ := h
    have h1 := iha cs sh ra ha
    have h2 := ihb ra.2.2 (.cons ra.2.1.1 sh) rb hb
    have h3 := ihc rb.2.2 (.cons ra.2.1.2 sh) rc hc
    simp only [Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.exprLoopCaps, List.length_append]
    omega
  | findB _ l p ihl ihp | anyB _ l p ihl ihp | mapB _ l p ihl ihp =>
    intro r h
    simp only [evalExprDXG, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨pc, hpc, rl, hl, rp, hp, _, _, rfl⟩ := h
    have h0 := popCap_len hpc
    have h1 := ihl pc.2 sh rl hl
    have h2 := ihp rl.2.2 (.cons rl.2.1 sh) rp hp
    simp only [Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.exprLoopCaps, List.length_cons, List.length_append]
    omega
  | foldrB _ l z f ihl ihz ihf =>
    intro r h
    simp only [evalExprDXG, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨pc, hpc, rl, hl, rz, hz, rf0, _, rf, hf, _, _, _, _, rfl⟩ := h
    have h0 := popCap_len hpc
    have h1 := ihl pc.2 sh rl hl
    have h2 := ihz rl.2.2 sh rz hz
    have h3 := ihf rz.2.2 _ rf hf
    simp only [Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.exprLoopCaps, List.length_cons, List.length_append]
    omega

private def consElemShp {Γ : List (Ty pqAtomicSig)} {elem : Ty pqAtomicSig}
    (_ : Expr pqAtomicOps Γ (.list elem)) (s0 : BShp (.list elem)) (sh : EnvBShp Γ) :
    EnvBShp (elem :: Γ) :=
  EnvBShp.cons (t := elem) s0 sh

set_option linter.unusedSimpArgs false in
private theorem evalCompDXG_len {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (H : OpHook) (CH : CompHooks I) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (cs : List LoopCapTag) (sh : EnvBShp Γ) (c : Comp pqAtomicOps I Γ t) (r : DXRes t),
      evalCompDXG H CH cs sh c = some r →
      cs.length = (compLoopCaps c).length + r.2.2.length := by
  intro Γ t cs sh c
  induction c generalizing cs with
  | ret e => intro r h; exact evalExprDXG_len H cs sh e r h
  | sample _ e | query _ e =>
    intro r h
    simp only [evalCompDXG, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨re, he, _, _, rfl⟩ := h
    exact evalExprDXG_len H cs sh e re he
  | bind c k ihc ihk =>
    intro r h
    simp only [evalCompDXG, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨rc, hc, rk, hk, rfl⟩ := h
    have h1 := ihc cs sh rc hc
    have h2 := ihk rc.2.2 (.cons rc.2.1 sh) rk hk
    simp only [compLoopCaps, List.length_append]; omega
  | ite b c d ihc ihd =>
    intro r h
    simp only [evalCompDXG, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨rb, hb, rc, hc, rd, hd, rfl⟩ := h
    have h1 := evalExprDXG_len H cs sh b rb hb
    have h2 := ihc rb.2.2 sh rc hc
    have h3 := ihd rc.2.2 sh rd hd
    simp only [compLoopCaps, List.length_append]; omega
  | caseOpt e n s ihn ihs =>
    intro r h
    simp only [evalCompDXG, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨re, he, rn, hn, rs, hs, rfl⟩ := h
    have h1 := evalExprDXG_len H cs sh e re he
    have h2 := ihn re.2.2 sh rn hn
    have h3 := ihs rn.2.2 (.cons re.2.1 sh) rs hs
    simp only [compLoopCaps, List.length_append]; omega
  | caseSum e l r0 ihl ihr =>
    intro r h
    simp only [evalCompDXG, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨re, he, rl, hl, rr, hr, rfl⟩ := h
    have h1 := evalExprDXG_len H cs sh e re he
    have h2 := ihl re.2.2 (.cons re.2.1.1 sh) rl hl
    have h3 := ihr rl.2.2 (.cons re.2.1.2 sh) rr hr
    simp only [compLoopCaps, List.length_append]; omega
  | iter _ e body ihb =>
    intro r h
    simp only [evalCompDXG, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨pc, hpc, re, he, rb0, _, rb, hb, _, _, _, _, rfl⟩ := h
    have h0 := popCap_len hpc
    have h1 := evalExprDXG_len H pc.2 sh e re he
    have h2 := ihb re.2.2 _ rb hb
    simp only [compLoopCaps, List.length_cons, List.length_append]; omega
  | findM _ l p ihp | anyM _ l p ihp | mapM _ l p ihp =>
    intro r h
    simp only [evalCompDXG, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨pc, hpc, rl, hl, rp, hp, _, _, rfl⟩ := h
    have h0 := popCap_len hpc
    have h1 := evalExprDXG_len H pc.2 sh l rl hl
    have h2 := ihp rl.2.2 (.cons rl.2.1 sh) rp hp
    simp only [compLoopCaps, List.length_cons, List.length_append]; omega
  | consumeFirstM _ l p mk ihp =>
    intro r h
    simp only [evalCompDXG, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨pc, hpc, rl, hl, rp, hp, rm, hm, _, _, rfl⟩ := h
    have h0 := popCap_len hpc
    have h1 := evalExprDXG_len H pc.2 sh l rl hl
    let sh1 := consElemShp l rl.2.1 sh
    have h2 := ihp rl.2.2 sh1 rp hp
    have h3 := evalExprDXG_len H rp.2.2 sh1 mk rm hm
    simp only [compLoopCaps, List.length_cons, List.length_append]; omega
  | foldM _ l z f ihf =>
    intro r h
    simp only [evalCompDXG, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨pc, hpc, rl, hl, rz, hz, rf0, _, rf, hf, _, _, _, _, rfl⟩ := h
    have h0 := popCap_len hpc
    have h1 := evalExprDXG_len H pc.2 sh l rl hl
    have h2 := evalExprDXG_len H rl.2.2 sh z rz hz
    have h3 := ihf rz.2.2 _ rf hf
    simp only [compLoopCaps, List.length_cons, List.length_append]; omega

private theorem le_foldr_max {k : ℕ} {Ks : List ℕ} (h : k ∈ Ks) :
    k ≤ Ks.foldr max 0 := by
  induction Ks with
  | nil => cases h
  | cons x xs ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | hxs
    · exact le_max_left _ _
    · exact (ih hxs).trans (le_max_right _ _)

set_option linter.unusedSimpArgs false in
private theorem le_avlHeightCap_two_pow (M : ℕ) :
    M ≤ avlHeightCap (2 ^ M) := by
  unfold avlHeightCap bits
  have hne : 2 ^ M ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos M)
  simp only [hne, ↓reduceIte, Nat.log_pow (by decide : 1 < 2)]
  omega

@[expose] def isKiCapTag : LoopCapTag → Bool
  | .kOn | .hCap => true
  | _ => false

private theorem capsOK_big_aux (M : ℕ) :
    ∀ (Ks : List ℕ) (cs : List LoopCapTag),
      Ks.length = cs.length →
      (∀ k ∈ Ks, k ≤ M) →
      cs.all isKiCapTag = true →
      CapsOK ⟨M, M, M, M, M, M, M, 2 ^ M⟩ M (Ks ++ []) cs
  | [], [], _, _, _ => trivial
  | [], _ :: _, hl, _, _ => by simp at hl
  | _ :: _, [], hl, _, _ => by simp at hl
  | k :: Ks, tg :: cs, hl, hM, hcs => by
    simp only [List.all_cons, Bool.and_eq_true] at hcs
    have hkM : k ≤ M := hM k (List.mem_cons_self ..)
    have hrest := capsOK_big_aux M Ks cs (Nat.succ.inj hl)
      (fun x hx => hM x (List.mem_cons_of_mem _ hx)) hcs.2
    cases tg with
    | kOn => exact ⟨hkM, hrest⟩
    | hCap => exact ⟨hkM.trans (le_avlHeightCap_two_pow M), hrest⟩
    | _ => simp [isKiCapTag] at hcs

theorem certPairOK_hon_sound {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {cs : List LoopCapTag} {sh1 sh2 : EnvBShp Γ} {out1 out2 : BShp t} {fp : FuelPoly}
    {c : Comp pqAtomicOps pqAuthPrimIface Γ t}
    (hc : Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrCerts.certPairOK cs sh1 sh2 out1 out2 fp c = true)
    (hcs : cs.all isKiCapTag = true) (ρ : Env Γ) (hρ : EnvBShpOK L_ki sh2 ρ) :
    ∀ y ∈ gsupp pqAuthPrimIface kiRawHonestAns (wireEval c ρ), BShpOK L_ki t out2 y := by
  have hlen : (compLoopCaps c).length = cs.length := by
    have hc' := hc
    unfold Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrCerts.certPairOK at hc'
    split at hc'
    · rename_i p1 s1 p2 s2 _ hev2
      have hl := evalCompDXG_len auMkOpH Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrCerts.kiHonestCH
        cs sh2 c (p2, s2, []) hev2
      simpa using hl.symm
    · simp at hc'
  let M := (compLoopCaps c).foldr max 0
  have hk : CapsOK ⟨M, M, M, M, M, M, M, 2 ^ M⟩ M (compLoopCaps c ++ []) cs :=
    capsOK_big_aux M (compLoopCaps c) cs hlen (fun _ hmem => le_foldr_max hmem) hcs
  exact (certPairOK_sound ⟨M, M, M, M, M, M, M, 2 ^ M⟩ M L_ki L_ki (w := 64)
    (by decide) (by decide) hc hk ρ).2 hρ

attribute [local irreducible] gsupp supportWhere GuardedQueriesWithin

private def renHead1 {T0 : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)} :
    ∀ {a : Ty pqAtomicSig}, Var [T0] a → Var (T0 :: Γ) a
  | _, .zero => .zero

private theorem wireEval_canonX_bind {Γ : List (Ty pqAtomicSig)} {A B : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrimIface Γ A) (k : Comp pqAtomicOps pqPrimIface (A :: Γ) B)
    (ρ : Env Γ) :
    wireEval (canonX (pqPrimToAuthC (.bind c k))) ρ =
      (wireEval (canonX (pqPrimToAuthC c)) ρ >>= fun u =>
        wireEval (canonX (pqPrimToAuthC k)) (.cons u ρ)) := rfl

private theorem caseOpt_none_wireEval {Γ : List (Ty pqAtomicSig)} {A R : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ (.opt A)) (n : Comp pqAtomicOps pqPrimIface Γ R)
    (s : Comp pqAtomicOps pqPrimIface (A :: Γ) R) (ρ : Env Γ)
    (he : e.eval ρ = none) :
    wireEval (canonX (pqPrimToAuthC (.caseOpt e n s))) ρ =
      wireEval (canonX (pqPrimToAuthC n)) ρ := by
  dsimp only [pqPrimToAuthC, canonX, mapQueryComp, wireEval]; rw [he]

private theorem caseOpt_some_wireEval {Γ : List (Ty pqAtomicSig)} {A R : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ (.opt A)) (n : Comp pqAtomicOps pqPrimIface Γ R)
    (s : Comp pqAtomicOps pqPrimIface (A :: Γ) R) (ρ : Env Γ) {a : A.denote}
    (he : e.eval ρ = some a) :
    wireEval (canonX (pqPrimToAuthC (.caseOpt e n s))) ρ =
      wireEval (canonX (pqPrimToAuthC s)) (.cons a ρ) := by
  dsimp only [pqPrimToAuthC, canonX, mapQueryComp, wireEval]; rw [he]

private theorem supportWhere_wireEval_eq {w : ℕ} (hw0 : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {c₁ c₂ : Comp pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) Γ t}
    (h : c₁ = c₂) (ρ : Env Γ) :
    supportWhere (kiHonPull hw0) (wireEval (I := kiPrJ w hw0) c₁ ρ) =
      supportWhere (kiHonPull hw0) (wireEval (I := kiPrJ w hw0) c₂ ρ) := by
  cases h; rfl

private theorem wkTop3_eq_succ {A B C X a : Ty pqAtomicSig} (v : Var [A, B, C] a) :
    wkTop3 (X := X) v = .succ v := by
  cases v with
  | zero => rfl
  | succ v =>
    cases v with
    | zero => rfl
    | succ v =>
      cases v with
      | zero => rfl
      | succ v => nomatch v

theorem pqPrimToAuthC_compRename {Δ₁ Δ₂ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ξ : ∀ {a}, Var Δ₁ a → Var Δ₂ a) (c : Comp pqAtomicOps pqPrimIface Δ₁ t) :
    pqPrimToAuthC (compRename ξ c) = compRename ξ (pqPrimToAuthC c) := by
  induction c generalizing Δ₂ with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    simp only [compRename, pqPrimToAuthC, ih1, ih2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
    simp only [compRename, pqPrimToAuthC, ih]

theorem canonX_eq_canonAuthPrimC {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t) :
    canonX c = canonAuthPrimC tightWidths c := by
  unfold canonX
  exact (canonAuthPrimC_eq_X tightWidths c).symm

theorem canonX_compRename {Δ₁ Δ₂ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ξ : ∀ {a}, Var Δ₁ a → Var Δ₂ a) (c : Comp pqAtomicOps pqAuthPrimIface Δ₁ t) :
    canonX (compRename ξ c) = compRename ξ (canonX c) := by
  rw [canonX_eq_canonAuthPrimC, canonX_eq_canonAuthPrimC]
  exact canonAuthPrimC_compRename ξ c

theorem wireEval_canonX_rename {Δ₁ Δ₂ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ξ : ∀ {a}, Var Δ₁ a → Var Δ₂ a) (c : Comp pqAtomicOps pqPrimIface Δ₁ t)
    (ρ : Env Δ₁) (ρ' : Env Δ₂) (hρ : ∀ {a} (v : Var Δ₁ a), ρ'.get (ξ v) = ρ.get v) :
    wireEval (canonX (pqPrimToAuthC (compRename ξ c))) ρ' =
      wireEval (canonX (pqPrimToAuthC c)) ρ := by
  rw [pqPrimToAuthC_compRename, canonX_compRename]
  exact wireEval_rename (canonX (pqPrimToAuthC c)) ξ ρ ρ' hρ

private theorem roShadow_eq_bind_closed (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (roListE : Expr pqAtomicOps Γ roListAtomicTy)
    (tblE : Expr pqAtomicOps Γ roAvlTy)
    (secE : Expr pqAtomicOps Γ (PB 192)) :
    roShadowQueryC tlPrimKeyInd cap roListE tblE secE =
      .bind (.ret (.pair roListE (.pair tblE (.pair secE (aop (.pbytesToBytes 192) secE)))))
        (compRename renHead1
          (.bind (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlSearchB192C cap
              (.fst (.snd .v0)) (.snd (.snd (.snd .v0))))
            (.caseOpt (.fst .v0)
              (.bind (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.sampleDrKey96AtomicC rfl)
                (.bind (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlInsertAtPathC cap
                    (.fst (.snd .v2)) (.snd .v1) (.snd (.snd (.snd .v2))) .v0)
                  (.ret (.pair .v1 (.pair (.cons (.pair (.fst (.snd (.snd .v3))) .v1) (.fst .v3)) .v0)))))
              (.ret (.pair .v0 (.pair (.fst .v2) (.fst (.snd .v2)))))))) := rfl

private theorem wireEval_roShadow_congr (cap : ℕ) {Γ₁ Γ₂ : List (Ty pqAtomicSig)}
    (roL₁ : Expr pqAtomicOps Γ₁ roListAtomicTy) (tbl₁ : Expr pqAtomicOps Γ₁ roAvlTy) (sec₁ : Expr pqAtomicOps Γ₁ (PB 192))
    (roL₂ : Expr pqAtomicOps Γ₂ roListAtomicTy) (tbl₂ : Expr pqAtomicOps Γ₂ roAvlTy) (sec₂ : Expr pqAtomicOps Γ₂ (PB 192))
    (ρ₁ : Env Γ₁) (ρ₂ : Env Γ₂)
    (h1 : roL₁.eval ρ₁ = roL₂.eval ρ₂) (h2 : tbl₁.eval ρ₁ = tbl₂.eval ρ₂) (h3 : sec₁.eval ρ₁ = sec₂.eval ρ₂) :
    wireEval (canonX (pqPrimToAuthC (roShadowQueryC tlPrimKeyInd cap roL₁ tbl₁ sec₁))) ρ₁ =
      wireEval (canonX (pqPrimToAuthC (roShadowQueryC tlPrimKeyInd cap roL₂ tbl₂ sec₂))) ρ₂ := by
  rw [roShadow_eq_bind_closed cap roL₁ tbl₁ sec₁, roShadow_eq_bind_closed cap roL₂ tbl₂ sec₂]
  let hdr₁ := (Expr.pair roL₁ (.pair tbl₁ (.pair sec₁ (aop (.pbytesToBytes 192) sec₁)))).eval ρ₁
  let hdr₂ := (Expr.pair roL₂ (.pair tbl₂ (.pair sec₂ (aop (.pbytesToBytes 192) sec₂)))).eval ρ₂
  have hhdr : hdr₁ = hdr₂ := by
    dsimp only [hdr₁, hdr₂, aop, Expr.eval]
    rw [h1, h2, h3]
  change (pure hdr₁ >>= fun z => wireEval (canonX (pqPrimToAuthC (compRename _ _))) (.cons z ρ₁)) =
    (pure hdr₂ >>= fun z => wireEval (canonX (pqPrimToAuthC (compRename _ _))) (.cons z ρ₂))
  rw [pure_bind, pure_bind, hhdr]
  exact (wireEval_canonX_rename _ _ (.cons hdr₂ .nil) (.cons hdr₂ ρ₁) (fun | .zero => rfl)).trans
    (wireEval_canonX_rename _ _ (.cons hdr₂ .nil) (.cons hdr₂ ρ₂) (fun | .zero => rfl)).symm

private theorem wireEval_runAt2_eq {Γ : List (Ty pqAtomicSig)} {A B R : Ty pqAtomicSig}
    (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B)
    (c : Comp pqAtomicOps pqPrimIface [A, B] R) (ρ : Env Γ) :
    wireEval (canonX (pqPrimToAuthC (runAt2 aE bE c))) ρ =
      wireEval (canonX (pqPrimToAuthC c)) (.cons (aE.eval ρ) (.cons (bE.eval ρ) .nil)) := by
  unfold runAt2
  have haE : (exprRename .succ aE).eval (.cons (bE.eval ρ) ρ) = aE.eval ρ :=
    exprRename_eval aE .succ ρ (.cons (bE.eval ρ) ρ) (fun _ => rfl)
  change (pure (bE.eval ρ) >>= fun b =>
      pure ((exprRename .succ aE).eval (.cons b ρ)) >>= fun a =>
        wireEval (canonX (pqPrimToAuthC (compRename ren2 c))) (.cons a (.cons b ρ))) = _
  rw [pure_bind, pure_bind, haE]
  exact wireEval_canonX_rename ren2 c _ _ (fun | .zero => rfl | .succ .zero => rfl)

private theorem wireEval_runAt3_eq {Γ : List (Ty pqAtomicSig)} {A B C R : Ty pqAtomicSig}
    (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B) (cE : Expr pqAtomicOps Γ C)
    (c : Comp pqAtomicOps pqPrimIface [A, B, C] R) (ρ : Env Γ) :
    wireEval (canonX (pqPrimToAuthC (runAt3 aE bE cE c))) ρ =
      wireEval (canonX (pqPrimToAuthC c))
        (.cons (aE.eval ρ) (.cons (bE.eval ρ) (.cons (cE.eval ρ) .nil))) := by
  unfold runAt3
  let cv := cE.eval ρ
  have hbE : (exprRename .succ bE).eval (.cons cv ρ) = bE.eval ρ :=
    exprRename_eval bE .succ ρ (.cons cv ρ) (fun _ => rfl)
  let bv := bE.eval ρ
  have haE : (exprRename (fun v => .succ (.succ v)) aE).eval (.cons bv (.cons cv ρ)) = aE.eval ρ :=
    exprRename_eval aE (fun v => .succ (.succ v)) ρ (.cons bv (.cons cv ρ)) (fun _ => rfl)
  change (pure cv >>= fun c1 => pure ((exprRename .succ bE).eval (.cons c1 ρ)) >>= fun b1 =>
      pure ((exprRename (fun v => .succ (.succ v)) aE).eval (.cons b1 (.cons c1 ρ))) >>= fun a1 =>
        wireEval (canonX (pqPrimToAuthC (compRename ren3 c))) (.cons a1 (.cons b1 (.cons c1 ρ)))) = _
  rw [pure_bind, pure_bind, pure_bind, hbE, haE]
  exact wireEval_canonX_rename ren3 c _ _
    (fun | .zero => rfl | .succ .zero => rfl | .succ (.succ .zero) => rfl)

private theorem wireEval_runAt4_eq {Γ : List (Ty pqAtomicSig)} {A B C D R : Ty pqAtomicSig}
    (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B) (cE : Expr pqAtomicOps Γ C)
    (dE : Expr pqAtomicOps Γ D) (c : Comp pqAtomicOps pqPrimIface [A, B, C, D] R) (ρ : Env Γ) :
    wireEval (canonX (pqPrimToAuthC (runAt4 aE bE cE dE c))) ρ =
      wireEval (canonX (pqPrimToAuthC c))
        (.cons (aE.eval ρ) (.cons (bE.eval ρ) (.cons (cE.eval ρ) (.cons (dE.eval ρ) .nil)))) := by
  unfold runAt4
  let dv := dE.eval ρ; let cv := cE.eval ρ; let bv := bE.eval ρ
  have hcE := exprRename_eval cE .succ ρ (.cons dv ρ) (fun _ => rfl)
  have hbE := exprRename_eval bE (fun v => .succ (.succ v)) ρ (.cons cv (.cons dv ρ)) (fun _ => rfl)
  have haE := exprRename_eval aE (fun v => .succ (.succ (.succ v))) ρ (.cons bv (.cons cv (.cons dv ρ))) (fun _ => rfl)
  change (pure dv >>= fun d1 => pure ((exprRename .succ cE).eval (.cons d1 ρ)) >>= fun c1 =>
      pure ((exprRename (fun v => .succ (.succ v)) bE).eval (.cons c1 (.cons d1 ρ))) >>= fun b1 =>
        pure ((exprRename (fun v => .succ (.succ (.succ v)) ) aE).eval (.cons b1 (.cons c1 (.cons d1 ρ)))) >>= fun a1 =>
          wireEval (canonX (pqPrimToAuthC (compRename ren4 c))) (.cons a1 (.cons b1 (.cons c1 (.cons d1 ρ))))) = _
  rw [pure_bind, pure_bind, pure_bind, pure_bind, hcE, hbE, haE]
  exact wireEval_canonX_rename ren4 c _ _
    (fun | .zero => rfl | .succ .zero => rfl | .succ (.succ .zero) => rfl | .succ (.succ (.succ .zero)) => rfl)

private theorem wireEval_runAt5_eq {Γ : List (Ty pqAtomicSig)} {A B C D E R : Ty pqAtomicSig}
    (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B) (cE : Expr pqAtomicOps Γ C)
    (dE : Expr pqAtomicOps Γ D) (eE : Expr pqAtomicOps Γ E)
    (c : Comp pqAtomicOps pqPrimIface [A, B, C, D, E] R) (ρ : Env Γ) :
    wireEval (canonX (pqPrimToAuthC (runAt5 aE bE cE dE eE c))) ρ =
      wireEval (canonX (pqPrimToAuthC c))
        (.cons (aE.eval ρ) (.cons (bE.eval ρ) (.cons (cE.eval ρ) (.cons (dE.eval ρ) (.cons (eE.eval ρ) .nil))))) := by
  unfold runAt5
  let ev := eE.eval ρ; let dv := dE.eval ρ; let cv := cE.eval ρ; let bv := bE.eval ρ
  have hdE := exprRename_eval dE .succ ρ (.cons ev ρ) (fun _ => rfl)
  have hcE := exprRename_eval cE (fun v => .succ (.succ v)) ρ (.cons dv (.cons ev ρ)) (fun _ => rfl)
  have hbE := exprRename_eval bE (fun v => .succ (.succ (.succ v))) ρ (.cons cv (.cons dv (.cons ev ρ))) (fun _ => rfl)
  have haE := exprRename_eval aE (fun v => .succ (.succ (.succ (.succ v)))) ρ (.cons bv (.cons cv (.cons dv (.cons ev ρ)))) (fun _ => rfl)
  change (pure ev >>= fun e1 => pure ((exprRename .succ dE).eval (.cons e1 ρ)) >>= fun d1 =>
      pure ((exprRename (fun v => .succ (.succ v)) cE).eval (.cons d1 (.cons e1 ρ))) >>= fun c1 =>
        pure ((exprRename (fun v => .succ (.succ (.succ v))) bE).eval (.cons c1 (.cons d1 (.cons e1 ρ)))) >>= fun b1 =>
          pure ((exprRename (fun v => .succ (.succ (.succ (.succ v)))) aE).eval (.cons b1 (.cons c1 (.cons d1 (.cons e1 ρ))))) >>= fun a1 =>
            wireEval (canonX (pqPrimToAuthC (compRename ren5 c))) (.cons a1 (.cons b1 (.cons c1 (.cons d1 (.cons e1 ρ)))))) = _
  rw [pure_bind, pure_bind, pure_bind, pure_bind, pure_bind, hdE, hcE, hbE, haE]
  exact wireEval_canonX_rename ren5 c _ _
    (fun | .zero => rfl | .succ .zero => rfl | .succ (.succ .zero) => rfl
         | .succ (.succ (.succ .zero)) => rfl | .succ (.succ (.succ (.succ .zero))) => rfl)

private theorem canonX_clampPhase3 {t₀ t₁ r : Ty pqAtomicSig}
    (d : Comp pqAtomicOps pqAuthPrimIface [t₀, t₁, .prod (PB 32) (PB 1568)] r) :
    canonX (clampPhase3 d) = clampPhase3 (canonX d) := by
  have hn : needsClamp (.prod (PB 32) (PB 1568)) = true := rfl
  unfold clampPhase3
  simp only [hn, ↓reduceIte]
  change Comp.bind (.ret _) (canonX (compRename renClamp3 d)) =
    Comp.bind (.ret _) (compRename renClamp3 (canonX d))
  rw [canonX_compRename]

private theorem wireEval_clamp3_eq {t₀ t₁ r : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrimIface [t₀, t₁, .prod (PB 32) (PB 1568)] r)
    (s : t₀.denote) (p : t₁.denote) (y : (Ty.prod (PB 32) (PB 1568)).denote) :
    wireEval (canonAuthPrimC tightWidths (pqPrimToAuthC (clampPhase3 c)))
      (.cons s (.cons p (.cons y .nil))) =
    wireEval (canonX (pqPrimToAuthC c))
      (.cons s (.cons p (.cons (clampFixedVal (.prod (PB 32) (PB 1568)) y) .nil))) := by
  rw [← canonX_eq_canonAuthPrimC, pqPrimToAuthC_clampPhase3, canonX_clampPhase3]
  exact wireEval_clampPhase3 (canonX (pqPrimToAuthC c)) s p y

theorem resume_hon_shp {S : Setup} {b : QueryBudget} {w : ℕ} (hw0 : 0 < w)
    {s : shcrKindStTy.denote}
    {pv : (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.pauseTy).denote}
    (hsH : BShpOK L_ki shcrKindStTy stShpHon s)
    (hpH : BShpOK L_ki (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.pauseTy) (kiPauseShp 64) pv)
    (y : Bytes × Bytes) :
    ∀ v ∈ supportWhere (kiHonPull hw0)
        (wireEval (canonKiShcrHR2 S b w hw0).resume (.cons s (.cons pv (.cons y .nil)))),
      LeafAll (RespLeaf 64) ((pqKeyIndCodec S).R) v.1 ∧ BShpOK L_ki shcrKindStTy stShpHon v.2 := by
  intro v hv
  rw [supportWhere_wireEval_eq hw0 (canonKiShcrHR2_res_eq S b hw0)] at hv
  let f := keyIndCoreFuels S b
  let y' : (Ty.prod (PB 32) (PB 1568)).denote := clampFixedVal (.prod (PB 32) (PB 1568)) y
  have hyShp : BShpOK L_ki (.prod (PB 32) (PB 1568)) ((⟨32, 0⟩ : BLin), (⟨1568, 0⟩ : BLin)) y' :=
    ⟨le_trans (List.length_take_le 32 y.1) (by decide),
     le_trans (List.length_take_le 1568 y.2) (by decide)⟩
  have hQ : QueriesIn (KiPrimInlTag tightWidths)
      (reSampC (pqBaseSampFn w hw0)
        (canonAuthPrimC tightWidths (pqPrimToAuthC (clampPhase3 (shcr1KeyKindResumeCH S b))))) :=
    queriesIn_canonKiPrim tightWidths (pqBaseSampFn w hw0) (clampPhase3 (shcr1KeyKindResumeCH S b))
  have hv0 := supportWhere_reSampC_sub_gsupp_hon hw0 _ hQ _ hv
  have hw3 : wireEval (canonAuthPrimC tightWidths (pqPrimToAuthC (clampPhase3 (shcr1KeyKindResumeCH S b))))
      (.cons s (.cons pv (.cons y .nil))) =
    wireEval (canonX (pqPrimToAuthC (resume2G S f.M_on f.roCap)))
      (.cons s (.cons pv (.cons y' .nil))) :=
    wireEval_clamp3_eq (resume2G S f.M_on f.roCap) s pv y
  have hv1 : v ∈ gsupp pqAuthPrimIface kiRawHonestAns
      (wireEval (canonX (pqPrimToAuthC (resume2G S f.M_on f.roCap)))
        (.cons s (.cons pv (.cons y' .nil)))) := hw3 ▸ hv0
  have hv' := certPairOK_hon_sound (cert_resume S f.M_on f.roCap) rfl
    (.cons s (.cons pv (.cons y' .nil))) ⟨hsH, hpH, hyShp, trivial⟩ v hv1
  exact ⟨respLeaf64_of_rShpHon v.1 hv'.1, hv'.2⟩

private theorem caseSum_inl_wireEval {Γ : List (Ty pqAtomicSig)} {A B R : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ (.sum A B)) (l : Comp pqAtomicOps pqPrimIface (A :: Γ) R)
    (r : Comp pqAtomicOps pqPrimIface (B :: Γ) R) (ρ : Env Γ) {a : A.denote}
    (he : e.eval ρ = .inl a) :
    wireEval (canonX (pqPrimToAuthC (.caseSum e l r))) ρ =
      wireEval (canonX (pqPrimToAuthC l)) (.cons a ρ) := by
  dsimp only [pqPrimToAuthC, canonX, mapQueryComp, wireEval]; rw [he]

private theorem caseSum_inr_wireEval {Γ : List (Ty pqAtomicSig)} {A B R : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ (.sum A B)) (l : Comp pqAtomicOps pqPrimIface (A :: Γ) R)
    (r : Comp pqAtomicOps pqPrimIface (B :: Γ) R) (ρ : Env Γ) {b : B.denote}
    (he : e.eval ρ = .inr b) :
    wireEval (canonX (pqPrimToAuthC (.caseSum e l r))) ρ =
      wireEval (canonX (pqPrimToAuthC r)) (.cons b ρ) := by
  dsimp only [pqPrimToAuthC, canonX, mapQueryComp, wireEval]; rw [he]

private theorem wireEval_roArmK_eq (S : Setup) (capRo : ℕ)
    (sec : (PB 192).denote) (s : shcrKindStTy.denote) (q : ((pqKeyIndCodec S).Q).denote) :
    wireEval (canonX (pqPrimToAuthC (shcrRoArmK S capRo))) (.cons sec (.cons s (.cons q .nil))) =
      wireEval (canonX (pqPrimToAuthC (roArm2G capRo))) (.cons sec (.cons s .nil)) := by
  let ρ₁ : Env [PB 192, shcrKindStTy, (pqKeyIndCodec S).Q] := .cons sec (.cons s (.cons q .nil))
  let ρ₂ : Env [PB 192, shcrKindStTy] := .cons sec (.cons s .nil)
  have hro := wireEval_roShadow_congr capRo
    (shcrRoListAtomicE (.fst .v1)) (.snd .v1) .v0
    (shcrRoListAtomicE (.fst .v1)) (.snd .v1) .v0 ρ₁ ρ₂ rfl rfl rfl
  unfold shcrRoArmK roArm2G
  rw [wireEval_canonX_bind, wireEval_canonX_bind, hro]
  refine congrArg (_ >>= ·) (funext fun u => ?_)
  rw [wireEval_canonX_bind, wireEval_canonX_bind, wireEval_runAt3_eq, wireEval_runAt3_eq]
  rfl

private theorem wireEval_initArmPostKH_eq (S : Setup) (K_on capRo N_s : ℕ) (opk : Bool)
    (a : (Ty.prod (S := pqAtomicSig) (.base (.fin S.N_id)) (.prod (.base (.fin N_s)) (bundleT (ℓ := 0) (Pt := Empty)))).denote)
    (s : shcrKindStTy.denote) (q : ((pqKeyIndCodec S).Q).denote) :
    let ρ : Env [_, shcrKindStTy, (pqKeyIndCodec S).Q] := .cons a (.cons s (.cons q .nil))
    let p := (initPayToNatE N_s S .v0).eval ρ
    wireEval (canonX (pqPrimToAuthC (shcrInitArmPostKH S K_on capRo N_s opk))) ρ =
      wireEval (canonX (pqPrimToAuthC (initArmPost2G S K_on capRo opk))) (.cons p (.cons s .nil)) := by
  intro ρ p
  let ρ₀ : Env [embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initQTy, shcrKindStTy] :=
    .cons p (.cons s .nil)
  unfold shcrInitArmPostKH initArmPost2G
  rw [wireEval_canonX_bind, wireEval_canonX_bind, wireEval_runAt2_eq, wireEval_runAt2_eq]
  refine congrArg (_ >>= ·) (funext fun u => ?_)
  cases u with
  | inl x =>
    rw [caseSum_inl_wireEval .v0 _ _ _ rfl, caseSum_inl_wireEval .v0 _ _ _ rfl]
    rfl
  | inr mid =>
    let uInr : (Ty.sum ((pqKeyIndCodec S).R.prod (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy))
      (embedTy shcrInitMidTy)).denote := .inr mid
    have h1 := caseSum_inr_wireEval .v0
      (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v3))))
      (.bind (roShadowQueryC tlPrimKeyInd capRo (shcrRoListAtomicE (.fst .v3)) (.snd .v3) (.fst .v0))
        (.bind (runAt4 (.fst .v0) (.fst (.snd .v0)) .v1 (.fst .v4) (mapComp tlPrimKeyInd (shcrInitiatePostRoCH S K_on)))
          (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd (.snd .v1)))))))
      (.cons uInr ρ) (b := mid) rfl
    have h2 := caseSum_inr_wireEval .v0
      (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v3))))
      (.bind (roShadowQueryC tlPrimKeyInd capRo (shcrRoListAtomicE (.fst .v3)) (.snd .v3) (.fst .v0))
        (.bind (runAt4 (.fst .v0) (.fst (.snd .v0)) .v1 (.fst .v4) (mapComp tlPrimKeyInd (shcrInitiatePostRoCH S K_on)))
          (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd (.snd .v1)))))))
      (.cons uInr ρ₀) (b := mid) rfl
    rw [h1, h2, wireEval_canonX_bind, wireEval_canonX_bind]
    have hro := wireEval_roShadow_congr capRo
      (shcrRoListAtomicE (.fst .v3)) (.snd .v3) (.fst .v0)
      (shcrRoListAtomicE (.fst .v3)) (.snd .v3) (.fst .v0)
      (.cons mid (.cons uInr ρ)) (.cons mid (.cons uInr ρ₀)) rfl rfl rfl
    rw [hro]
    refine congrArg (_ >>= ·) (funext fun roOut => ?_)
    rw [wireEval_canonX_bind, wireEval_canonX_bind, wireEval_runAt4_eq, wireEval_runAt4_eq]
    rfl

private theorem wireEval_initArmPreKH_eq (S : Setup) (K_on capRo N_s : ℕ) (opk : Bool)
    (a : (Ty.prod (S := pqAtomicSig) (.base (.fin S.N_id)) (.prod (.base (.fin N_s)) (bundleT (ℓ := 0) (Pt := Empty)))).denote)
    (s : shcrKindStTy.denote) (q : ((pqKeyIndCodec S).Q).denote) :
    let ρ : Env [_, shcrKindStTy, (pqKeyIndCodec S).Q] := .cons a (.cons s (.cons q .nil))
    let p := (initPayToNatE N_s S .v0).eval ρ
    wireEval (canonX (pqPrimToAuthC (shcrInitArmPreKH S K_on capRo N_s opk))) ρ =
      wireEval (canonX (pqPrimToAuthC (initArmPre2G S K_on capRo opk))) (.cons p (.cons s .nil)) := by
  intro ρ p
  let ρ₀ : Env [embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initQTy, shcrKindStTy] :=
    .cons p (.cons s .nil)
  unfold shcrInitArmPreKH initArmPre2G
  rw [wireEval_canonX_bind, wireEval_canonX_bind, wireEval_runAt2_eq, wireEval_runAt2_eq]
  refine congrArg (_ >>= ·) (funext fun u => ?_)
  cases u with
  | some pv =>
    let uSome : (Ty.opt (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.pauseTy)).denote := some pv
    rw [caseOpt_some_wireEval .v0 _ _ (.cons uSome ρ) (a := pv) rfl,
        caseOpt_some_wireEval .v0 _ _ (.cons uSome ρ₀) (a := pv) rfl]
    rfl
  | none =>
    let uNone : (Ty.opt (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.pauseTy)).denote := none
    rw [caseOpt_none_wireEval .v0 _ _ (.cons uNone ρ) rfl,
        caseOpt_none_wireEval .v0 _ _ (.cons uNone ρ₀) rfl,
        wireEval_canonX_bind, wireEval_canonX_bind,
        wireEval_canonX_rename wkTop3 (shcrInitArmPostKH S K_on capRo N_s opk) ρ (.cons uNone ρ)
          (fun v => by rw [wkTop3_eq_succ]; rfl),
        wireEval_canonX_rename
          (fun {t} (v : Var [embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initQTy, shcrKindStTy] t) => .succ v)
          (initArmPost2G S K_on capRo opk) ρ₀ (.cons uNone ρ₀)
          (fun _ => rfl),
        wireEval_initArmPostKH_eq S K_on capRo N_s opk a s q]
    rfl

private theorem wireEval_accArmPostKH_eq (S : Setup) (K_on capRo N_o : ℕ) (opk : Bool)
    (a : (Ty.prod (S := pqAtomicSig) (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv))
      (.prod (.base (.fin N_o)) (hdrT (ℓ := 0) (Pt := Empty))))).denote)
    (s : shcrKindStTy.denote) (q : ((pqKeyIndCodec S).Q).denote) :
    let ρ : Env [_, shcrKindStTy, (pqKeyIndCodec S).Q] := .cons a (.cons s (.cons q .nil))
    let p := (accPayToNatE N_o S .v0).eval ρ
    wireEval (canonX (pqPrimToAuthC (shcrAccArmPostKH S K_on capRo N_o opk))) ρ =
      wireEval (canonX (pqPrimToAuthC (accArmPost2G S K_on capRo opk))) (.cons p (.cons s .nil)) := by
  intro ρ p
  let ρ₀ : Env [embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.accQTy, shcrKindStTy] :=
    .cons p (.cons s .nil)
  unfold shcrAccArmPostKH accArmPost2G
  rw [wireEval_canonX_bind, wireEval_canonX_bind, wireEval_runAt2_eq, wireEval_runAt2_eq]
  refine congrArg (_ >>= ·) (funext fun u => ?_)
  cases u with
  | none =>
    let uNone : (Ty.opt (embedTy shcrAccMidTy)).denote := none
    rw [caseOpt_none_wireEval .v0 _ _ (.cons uNone ρ) rfl,
        caseOpt_none_wireEval .v0 _ _ (.cons uNone ρ₀) rfl]
    rfl
  | some mid =>
    let uSome : (Ty.opt (embedTy shcrAccMidTy)).denote := some mid
    rw [caseOpt_some_wireEval .v0 _ _ (.cons uSome ρ) (a := mid) rfl,
        caseOpt_some_wireEval .v0 _ _ (.cons uSome ρ₀) (a := mid) rfl,
        wireEval_canonX_bind, wireEval_canonX_bind]
    have hro := wireEval_roShadow_congr capRo
      (shcrRoListAtomicE (.fst .v3)) (.snd .v3) (.fst .v0)
      (shcrRoListAtomicE (.fst .v3)) (.snd .v3) (.fst .v0)
      (.cons mid (.cons uSome ρ)) (.cons mid (.cons uSome ρ₀)) rfl rfl rfl
    rw [hro]
    refine congrArg (_ >>= ·) (funext fun roOut => ?_)
    rw [wireEval_canonX_bind, wireEval_canonX_bind, wireEval_runAt5_eq, wireEval_runAt5_eq]
    rfl

private theorem liftLeg_hon_shp (S : Setup) {A : Ty pqAtomicSig}
    {P : Ty _root_.SignalPqxdh.LegacyCosted.pqSig} {cs : List LoopCapTag}
    (payE : Expr pqAtomicOps [A, shcrKindStTy, (pqKeyIndCodec S).Q] (embedTy P))
    (leg : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
      _root_.SignalPqxdh.LegacyCosted.pqPrimIface
      [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy, P]
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.SCS)
    (hcert : legCertOK cs leg = true) (hcs : cs.all isKiCapTag = true)
    (a : A.denote) (s : shcrKindStTy.denote) (q : ((pqKeyIndCodec S).Q).denote)
    (hpayS : BShpOK L_ki (embedTy P) (bytesBot ⟨0, 1⟩ (embedTy P))
      (payE.eval (.cons a (.cons s (.cons q .nil)))))
    (hsH : BShpOK L_ki shcrKindStTy stShpHon s) :
    ∀ v ∈ gsupp pqAuthPrimIface kiRawHonestAns
        (wireEval (canonX (pqPrimToAuthC (shcrLiftLegArmK S payE leg))) (.cons a (.cons s (.cons q .nil)))),
      LeafAll (RespLeaf 64) ((pqKeyIndCodec S).R) v.1 ∧ BShpOK L_ki shcrKindStTy stShpHon v.2 := by
  intro v hv
  let ρ : Env [A, shcrKindStTy, (pqKeyIndCodec S).Q] := .cons a (.cons s (.cons q .nil))
  unfold shcrLiftLegArmK at hv
  rw [wireEval_canonX_bind] at hv
  obtain ⟨u, hu, hv'⟩ := mem_gsupp_bind_inv_ki kiRawHonestAns hv
  rw [wireEval_runAt2_eq] at hu
  have hu' := certPairOK_hon_sound hcert hcs (.cons s.1 (.cons (payE.eval ρ) .nil))
    ⟨hsH.1, hpayS, trivial⟩ u hu
  have hvEq : v = (u.1, (u.2, s.2)) := mem_gsupp_pure_ki hv'
  subst hvEq
  exact ⟨respLeaf64_of_rShpHon u.1 hu'.1, hu'.2, hsH.2⟩

private def wrapPreInl {S : Setup} {A : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrimIface [A, shcrKindStTy, (pqKeyIndCodec S).Q]
      (.prod ((pqKeyIndCodec S).R) shcrKindStTy)) :
    Comp pqAtomicOps pqPrimIface [A, shcrKindStTy, (pqKeyIndCodec S).Q]
      (.sum (.prod ((pqKeyIndCodec S).R) shcrKindStTy)
            (.prod (PB 1568)
              (.prod (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.pauseTy)
                     shcrKindStTy))) :=
  .bind c (.ret (.inl .v0))

private theorem wrapInl_hon_gsupp {S : Setup} {A : Ty pqAtomicSig}
    {c : Comp pqAtomicOps pqPrimIface [A, shcrKindStTy, (pqKeyIndCodec S).Q]
      (.prod ((pqKeyIndCodec S).R) shcrKindStTy)}
    {ρ : Env [A, shcrKindStTy, (pqKeyIndCodec S).Q]}
    {v : (Ty.sum (.prod ((pqKeyIndCodec S).R) shcrKindStTy)
      (.prod (PB 1568) (.prod (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.pauseTy) shcrKindStTy))).denote}
    (hv : v ∈ gsupp pqAuthPrimIface kiRawHonestAns
      (wireEval (canonX (pqPrimToAuthC (wrapPreInl c))) ρ)) :
    ∃ u ∈ gsupp pqAuthPrimIface kiRawHonestAns (wireEval (canonX (pqPrimToAuthC c)) ρ), v = .inl u := by
  unfold wrapPreInl at hv
  rw [wireEval_canonX_bind] at hv
  obtain ⟨u, hu, hv'⟩ := mem_gsupp_bind_inv_ki kiRawHonestAns hv
  exact ⟨u, hu, mem_gsupp_pure_ki hv'⟩

private theorem wk1_wireEval {Γ : List (Ty pqAtomicSig)} {A B R : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrimIface (A :: Γ) R) (a : A.denote) (b : B.denote) (ρ : Env Γ) :
    wireEval (canonX (pqPrimToAuthC (compRename wkRen1 c)))
      (.cons a (.cons b ρ)) =
    wireEval (canonX (pqPrimToAuthC c)) (.cons a ρ) :=
  wireEval_canonX_rename _ c (.cons a ρ) (.cons a (.cons b ρ))
    (fun | .zero => rfl | .succ _ => rfl)

private theorem dispatchKeyIndQ_hon_gsupp (S : Setup) {R : Ty pqAtomicSig}
    (a1 : Comp pqAtomicOps pqPrimIface [.base (.fin S.N_id), shcrKindStTy, (pqKeyIndCodec S).Q] R)
    (a2 : Comp pqAtomicOps pqPrimIface [.base (.fin S.N_id), shcrKindStTy, (pqKeyIndCodec S).Q] R)
    (a3 : Comp pqAtomicOps pqPrimIface [.prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)), shcrKindStTy, (pqKeyIndCodec S).Q] R)
    (a4 : Comp pqAtomicOps pqPrimIface [.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv)) (.base (.fin S.N_opk))), shcrKindStTy, (pqKeyIndCodec S).Q] R)
    (a5 : Comp pqAtomicOps pqPrimIface [.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_send_opk)) (bundleT (ℓ := 0) (Pt := Empty))), shcrKindStTy, (pqKeyIndCodec S).Q] R)
    (a6 : Comp pqAtomicOps pqPrimIface [.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_send_no_opk)) (bundleT (ℓ := 0) (Pt := Empty))), shcrKindStTy, (pqKeyIndCodec S).Q] R)
    (a7 : Comp pqAtomicOps pqPrimIface [.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv)) (.prod (.base (.fin S.N_opk)) (hdrT (ℓ := 0) (Pt := Empty)))), shcrKindStTy, (pqKeyIndCodec S).Q] R)
    (a8 : Comp pqAtomicOps pqPrimIface [.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv)) (.prod (.base (.fin S.N_no_opk)) (hdrT (ℓ := 0) (Pt := Empty)))), shcrKindStTy, (pqKeyIndCodec S).Q] R)
    (a9 : Comp pqAtomicOps pqPrimIface [sidT (ℓ := 0) (Pt := Empty) S, shcrKindStTy, (pqKeyIndCodec S).Q] R)
    (a10 : Comp pqAtomicOps pqPrimIface [PB 192, shcrKindStTy, (pqKeyIndCodec S).Q] R)
    (a11 : Comp pqAtomicOps pqPrimIface [.unit, shcrKindStTy, (pqKeyIndCodec S).Q] R)
    (a12 : Comp pqAtomicOps pqPrimIface [sidT (ℓ := 0) (Pt := Empty) S, shcrKindStTy, (pqKeyIndCodec S).Q] R)
    (a13 : Comp pqAtomicOps pqPrimIface [PB 32, shcrKindStTy, (pqKeyIndCodec S).Q] R)
    (a14 : Comp pqAtomicOps pqPrimIface [.prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)), shcrKindStTy, (pqKeyIndCodec S).Q] R)
    (s : shcrKindStTy.denote) (t : KeyIndQuery S) {P_hon : R.denote → Prop}
    (h1 : ∀ u, ∀ v ∈ gsupp pqAuthPrimIface kiRawHonestAns (wireEval (canonX (pqPrimToAuthC a1)) (.cons u (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)))), P_hon v)
    (h2 : ∀ u, ∀ v ∈ gsupp pqAuthPrimIface kiRawHonestAns (wireEval (canonX (pqPrimToAuthC a2)) (.cons u (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)))), P_hon v)
    (h3 : ∀ p, ∀ v ∈ gsupp pqAuthPrimIface kiRawHonestAns (wireEval (canonX (pqPrimToAuthC a3)) (.cons p (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)))), P_hon v)
    (h4 : ∀ p, ∀ v ∈ gsupp pqAuthPrimIface kiRawHonestAns (wireEval (canonX (pqPrimToAuthC a4)) (.cons p (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)))), P_hon v)
    (h5 : ∀ u i bu, t = .initiateOPK u i bu → ∀ v ∈ gsupp pqAuthPrimIface kiRawHonestAns (wireEval (canonX (pqPrimToAuthC a5)) (.cons (u, i, _root_.ReductionDsl.bundleV bu) (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)))), P_hon v)
    (h6 : ∀ u i bu, t = .initiateNoOPK u i bu → ∀ v ∈ gsupp pqAuthPrimIface kiRawHonestAns (wireEval (canonX (pqPrimToAuthC a6)) (.cons (u, i, _root_.ReductionDsl.bundleV bu) (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)))), P_hon v)
    (h7 : ∀ k j o hd, t = .acceptOPK k j o hd → ∀ v ∈ gsupp pqAuthPrimIface kiRawHonestAns (wireEval (canonX (pqPrimToAuthC a7)) (.cons (k, j, o, _root_.ReductionDsl.hdrV hd) (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)))), P_hon v)
    (h8 : ∀ k j l hd, t = .acceptNoOPK k j l hd → ∀ v ∈ gsupp pqAuthPrimIface kiRawHonestAns (wireEval (canonX (pqPrimToAuthC a8)) (.cons (k, j, l, _root_.ReductionDsl.hdrV hd) (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)))), P_hon v)
    (h9 : ∀ sid, ∀ v ∈ gsupp pqAuthPrimIface kiRawHonestAns (wireEval (canonX (pqPrimToAuthC a9)) (.cons sid (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)))), P_hon v)
    (h10 : ∀ sec, t = .roQuery sec → ∀ v ∈ gsupp pqAuthPrimIface kiRawHonestAns (wireEval (canonX (pqPrimToAuthC a10)) (.cons sec (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)))), P_hon v)
    (h11 : ∀ v ∈ gsupp pqAuthPrimIface kiRawHonestAns (wireEval (canonX (pqPrimToAuthC a11)) (.cons () (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)))), P_hon v)
    (h12 : ∀ sid, ∀ v ∈ gsupp pqAuthPrimIface kiRawHonestAns (wireEval (canonX (pqPrimToAuthC a12)) (.cons sid (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)))), P_hon v)
    (h13 : ∀ sk, t = .registerKey sk → ∀ v ∈ gsupp pqAuthPrimIface kiRawHonestAns (wireEval (canonX (pqPrimToAuthC a13)) (.cons sk (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)))), P_hon v)
    (h14 : ∀ p, ∀ v ∈ gsupp pqAuthPrimIface kiRawHonestAns (wireEval (canonX (pqPrimToAuthC a14)) (.cons p (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)))), P_hon v) :
    ∀ v ∈ gsupp pqAuthPrimIface kiRawHonestAns
      (wireEval (canonX (pqPrimToAuthC (dispatchKeyIndQ S .v1 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14)))
        (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))), P_hon v := by
  unfold dispatchKeyIndQ
  cases t with
  | initPrin u =>
    rw [caseSum_inl_wireEval .v1 _ _ _ rfl]; exact h1 u
  | corruptIK u =>
    rw [caseSum_inr_wireEval .v1 _ _ _ rfl, caseSum_inl_wireEval .v0 _ _ _ rfl]
    dsimp only; rw [wk1_wireEval]; exact h2 u
  | genSPK u j =>
    rw [caseSum_inr_wireEval .v1 _ _ _ rfl, caseSum_inr_wireEval .v0 _ _ _ rfl,
        caseSum_inl_wireEval .v0 _ _ _ rfl]
    dsimp only; iterate 2 rw [wk1_wireEval]
    exact h3 (u, j)
  | genOPK u j o =>
    rw [caseSum_inr_wireEval .v1 _ _ _ rfl, caseSum_inr_wireEval .v0 _ _ _ rfl,
        caseSum_inr_wireEval .v0 _ _ _ rfl, caseSum_inl_wireEval .v0 _ _ _ rfl]
    dsimp only; iterate 3 rw [wk1_wireEval]
    exact h4 (u, j, o)
  | initiateOPK u i bu =>
    rw [caseSum_inr_wireEval .v1 _ _ _ rfl]
    iterate 3 rw [caseSum_inr_wireEval .v0 _ _ _ rfl]
    rw [caseSum_inl_wireEval .v0 _ _ _ rfl]
    dsimp only; iterate 4 rw [wk1_wireEval]
    exact h5 u i bu rfl
  | initiateNoOPK u i bu =>
    rw [caseSum_inr_wireEval .v1 _ _ _ rfl]
    iterate 4 rw [caseSum_inr_wireEval .v0 _ _ _ rfl]
    rw [caseSum_inl_wireEval .v0 _ _ _ rfl]
    dsimp only; iterate 5 rw [wk1_wireEval]
    exact h6 u i bu rfl
  | acceptOPK k j o hd =>
    rw [caseSum_inr_wireEval .v1 _ _ _ rfl]
    iterate 5 rw [caseSum_inr_wireEval .v0 _ _ _ rfl]
    rw [caseSum_inl_wireEval .v0 _ _ _ rfl]
    dsimp only; iterate 6 rw [wk1_wireEval]
    exact h7 k j o hd rfl
  | acceptNoOPK k j l hd =>
    rw [caseSum_inr_wireEval .v1 _ _ _ rfl]
    iterate 6 rw [caseSum_inr_wireEval .v0 _ _ _ rfl]
    rw [caseSum_inl_wireEval .v0 _ _ _ rfl]
    dsimp only; iterate 7 rw [wk1_wireEval]
    exact h8 k j l hd rfl
  | testSession sid =>
    rw [caseSum_inr_wireEval .v1 _ _ _ rfl]
    iterate 7 rw [caseSum_inr_wireEval .v0 _ _ _ rfl]
    rw [caseSum_inl_wireEval .v0 _ _ _ rfl]
    dsimp only; iterate 8 rw [wk1_wireEval]
    exact h9 (_root_.ReductionDsl.sidV sid)
  | roQuery sec =>
    rw [caseSum_inr_wireEval .v1 _ _ _ rfl]
    iterate 8 rw [caseSum_inr_wireEval .v0 _ _ _ rfl]
    rw [caseSum_inl_wireEval .v0 _ _ _ rfl]
    dsimp only; iterate 9 rw [wk1_wireEval]
    exact h10 sec rfl
  | revealDhSecrets =>
    rw [caseSum_inr_wireEval .v1 _ _ _ rfl]
    iterate 9 rw [caseSum_inr_wireEval .v0 _ _ _ rfl]
    rw [caseSum_inl_wireEval .v0 _ _ _ rfl]
    dsimp only; iterate 10 rw [wk1_wireEval]
    exact h11
  | revealSessionKey sid =>
    rw [caseSum_inr_wireEval .v1 _ _ _ rfl]
    iterate 10 rw [caseSum_inr_wireEval .v0 _ _ _ rfl]
    rw [caseSum_inl_wireEval .v0 _ _ _ rfl]
    dsimp only; iterate 11 rw [wk1_wireEval]
    exact h12 (_root_.ReductionDsl.sidV sid)
  | registerKey sk =>
    rw [caseSum_inr_wireEval .v1 _ _ _ rfl]
    iterate 11 rw [caseSum_inr_wireEval .v0 _ _ _ rfl]
    rw [caseSum_inl_wireEval .v0 _ _ _ rfl]
    dsimp only; iterate 12 rw [wk1_wireEval]
    exact h13 sk rfl
  | revealSpkSk u j =>
    rw [caseSum_inr_wireEval .v1 _ _ _ rfl]
    iterate 12 rw [caseSum_inr_wireEval .v0 _ _ _ rfl]
    dsimp only; iterate 12 rw [wk1_wireEval]
    exact h14 (u, j)

private theorem sid_bShpOK {S : Setup} (sid : (sidT (ℓ := 0) (Pt := Empty) S).denote)
    (s : shcrKindStTy.denote) (q : ((pqKeyIndCodec S).Q).denote) :
    BShpOK L_ki (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sessionIdTy)
      (bytesBot ⟨0, 1⟩ (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sessionIdTy))
      ((finSidToNatExpr S .v0).eval (.cons sid (.cons s (.cons q .nil)))) :=
  bShpOK_bytesBot_of_leafLen (by decide) _ _
    (by rcases sid with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> trivial)

private theorem bundleV_bShpOK (bu : _root_.SignalPqxdh.PreKeyBundleInput)
    (hbu : LeafAll (RespLeaf 116508) (bundleT (ℓ := 0) (Pt := Empty)) (_root_.ReductionDsl.bundleV bu)) :
    BShpOK L_ki (bundleT (ℓ := 0) (Pt := Empty)) (bytesBot ⟨0, 1⟩ (bundleT (ℓ := 0) (Pt := Empty)))
      (_root_.ReductionDsl.bundleV bu) :=
  bShpOK_bytesBot_of_leafLen (L := L_ki) (by decide) (bundleT (ℓ := 0) (Pt := Empty)) _ hbu

private theorem hdrV_bShpOK (hd : _root_.SignalPqxdh.HandshakeHdr)
    (hhd : LeafAll (RespLeaf 116508) (hdrT (ℓ := 0) (Pt := Empty)) (_root_.ReductionDsl.hdrV hd)) :
    BShpOK L_ki (hdrT (ℓ := 0) (Pt := Empty)) (bytesBot ⟨0, 1⟩ (hdrT (ℓ := 0) (Pt := Empty)))
      (_root_.ReductionDsl.hdrV hd) :=
  bShpOK_bytesBot_of_leafLen (L := L_ki) (by decide) (hdrT (ℓ := 0) (Pt := Empty)) _ hhd

private theorem initArmPost_hon_shp {S : Setup} (M_on capRo N_s : ℕ) (opk : Bool)
    {s : shcrKindStTy.denote} (hsH : BShpOK L_ki shcrKindStTy stShpHon s)
    (u : Fin S.N_id) (i : Fin N_s) (bu : _root_.SignalPqxdh.PreKeyBundleInput)
    (q : ((pqKeyIndCodec S).Q).denote)
    (hbu : LeafAll (RespLeaf 116508) (bundleT (ℓ := 0) (Pt := Empty)) (_root_.ReductionDsl.bundleV bu)) :
    ∀ w0 ∈ gsupp pqAuthPrimIface kiRawHonestAns
        (wireEval (canonX (pqPrimToAuthC (shcrInitArmPostKH S M_on capRo N_s opk)))
          (.cons (u, i, _root_.ReductionDsl.bundleV bu) (.cons s (.cons q .nil)))),
      LeafAll (RespLeaf 64) ((pqKeyIndCodec S).R) w0.1 ∧ BShpOK L_ki shcrKindStTy stShpHon w0.2 := by
  intro w0 hw
  let a : (Ty.prod (S := pqAtomicSig) (.base (.fin S.N_id))
    (.prod (.base (.fin N_s)) (bundleT (ℓ := 0) (Pt := Empty)))).denote :=
    (u, i, _root_.ReductionDsl.bundleV bu)
  let p := (initPayToNatE N_s S .v0).eval (.cons a (.cons s (.cons q .nil)))
  have hsP : BShpOK L_ki (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initQTy)
      (bytesBot ⟨0, 1⟩ (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initQTy)) p :=
    ⟨trivial, trivial, bundleV_bShpOK bu hbu⟩
  rw [wireEval_initArmPostKH_eq S M_on capRo N_s opk a s q] at hw
  have hw' := certPairOK_hon_sound (cert_initPost S M_on capRo opk) rfl
    (.cons p (.cons s .nil)) ⟨hsP, hsH, trivial⟩ w0 hw
  exact ⟨respLeaf64_of_rShpHon w0.1 hw'.1, hw'.2⟩

private theorem initArmPre_hon_shp {S : Setup} (M_on capRo N_s : ℕ) (opk : Bool)
    {s : shcrKindStTy.denote} (hsH : BShpOK L_ki shcrKindStTy stShpHon s)
    (u : Fin S.N_id) (i : Fin N_s) (bu : _root_.SignalPqxdh.PreKeyBundleInput)
    (q : ((pqKeyIndCodec S).Q).denote)
    (hbu : LeafAll (RespLeaf 116508) (bundleT (ℓ := 0) (Pt := Empty)) (_root_.ReductionDsl.bundleV bu)) :
    ∀ w0 ∈ gsupp pqAuthPrimIface kiRawHonestAns
        (wireEval (canonX (pqPrimToAuthC (shcrInitArmPreKH S M_on capRo N_s opk)))
          (.cons (u, i, _root_.ReductionDsl.bundleV bu) (.cons s (.cons q .nil)))),
      match w0 with
      | .inl (r, s') =>
          LeafAll (RespLeaf 64) ((pqKeyIndCodec S).R) r ∧ BShpOK L_ki shcrKindStTy stShpHon s'
      | .inr (_, pv, s') =>
          BShpOK L_ki (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.pauseTy) (kiPauseShp 64) pv ∧
            BShpOK L_ki shcrKindStTy stShpHon s' := by
  intro w0 hw
  let a : (Ty.prod (S := pqAtomicSig) (.base (.fin S.N_id))
    (.prod (.base (.fin N_s)) (bundleT (ℓ := 0) (Pt := Empty)))).denote :=
    (u, i, _root_.ReductionDsl.bundleV bu)
  let p := (initPayToNatE N_s S .v0).eval (.cons a (.cons s (.cons q .nil)))
  have hsP : BShpOK L_ki (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initQTy)
      (bytesBot ⟨0, 1⟩ (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initQTy)) p :=
    ⟨trivial, trivial, bundleV_bShpOK bu hbu⟩
  rw [wireEval_initArmPreKH_eq S M_on capRo N_s opk a s q] at hw
  have hw' := certPairOK_hon_sound (cert_initPre S M_on capRo opk) rfl
    (.cons p (.cons s .nil)) ⟨hsP, hsH, trivial⟩ w0 hw
  rcases w0 with ⟨r, s'⟩ | ⟨ch, pv, s'⟩
  · have hL := hw'.1 (r, s') rfl
    exact ⟨respLeaf64_of_rShpHon r hL.1, hL.2⟩
  · have hR := hw'.2 (ch, pv, s') rfl
    exact ⟨hR.2.1, hR.2.2⟩

private theorem accArmPost_hon_shp {S : Setup} (M_on capRo N_o : ℕ) (opk : Bool)
    {s : shcrKindStTy.denote} (hsH : BShpOK L_ki shcrKindStTy stShpHon s)
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin N_o) (hd : _root_.SignalPqxdh.HandshakeHdr)
    (q : ((pqKeyIndCodec S).Q).denote)
    (hhd : LeafAll (RespLeaf 116508) (hdrT (ℓ := 0) (Pt := Empty)) (_root_.ReductionDsl.hdrV hd)) :
    ∀ w0 ∈ gsupp pqAuthPrimIface kiRawHonestAns
        (wireEval (canonX (pqPrimToAuthC (shcrAccArmPostKH S M_on capRo N_o opk)))
          (.cons (k, j, o, _root_.ReductionDsl.hdrV hd) (.cons s (.cons q .nil)))),
      LeafAll (RespLeaf 64) ((pqKeyIndCodec S).R) w0.1 ∧ BShpOK L_ki shcrKindStTy stShpHon w0.2 := by
  intro w0 hw
  let a : (Ty.prod (S := pqAtomicSig) (.base (.fin S.N_id))
    (.prod (.base (.fin S.N_recv)) (.prod (.base (.fin N_o)) (hdrT (ℓ := 0) (Pt := Empty))))).denote :=
    (k, j, o, _root_.ReductionDsl.hdrV hd)
  let p := (accPayToNatE N_o S .v0).eval (.cons a (.cons s (.cons q .nil)))
  have hsP : BShpOK L_ki (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.accQTy)
      (bytesBot ⟨0, 1⟩ (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.accQTy)) p :=
    ⟨trivial, trivial, trivial, hdrV_bShpOK hd hhd⟩
  rw [wireEval_accArmPostKH_eq S M_on capRo N_o opk a s q] at hw
  have hw' := certPairOK_hon_sound (cert_accPost S M_on capRo opk) (by cases opk <;> rfl)
    (.cons p (.cons s .nil)) ⟨hsP, hsH, trivial⟩ w0 hw
  exact ⟨respLeaf64_of_rShpHon w0.1 hw'.1, hw'.2⟩

private theorem roArm_hon_shp {S : Setup} (capRo : ℕ)
    {s : shcrKindStTy.denote} (hsH : BShpOK L_ki shcrKindStTy stShpHon s)
    (sec : (PB 192).denote) (q : ((pqKeyIndCodec S).Q).denote)
    (hsec : LeafAll (RespLeaf 116508) (PB 192) sec) :
    ∀ w0 ∈ gsupp pqAuthPrimIface kiRawHonestAns
        (wireEval (canonX (pqPrimToAuthC (shcrRoArmK S capRo)))
          (.cons sec (.cons s (.cons q .nil)))),
      LeafAll (RespLeaf 64) ((pqKeyIndCodec S).R) w0.1 ∧ BShpOK L_ki shcrKindStTy stShpHon w0.2 := by
  intro w0 hw
  have hsecB : BShpOK L_ki (PB 192) (⟨0, 1⟩ : BLin) sec :=
    bShpOK_bytesBot_of_leafLen (L := L_ki) (by decide) (PB 192) sec hsec
  rw [wireEval_roArmK_eq S capRo sec s q] at hw
  have hw' := certPairOK_hon_sound (cert_roArm2 capRo) rfl
    (.cons sec (.cons s .nil)) ⟨hsecB, hsH, trivial⟩ w0 hw
  exact ⟨respLeaf64_of_rShpHon w0.1 hw'.1, hw'.2⟩

private theorem gsupp_hon_of_hr2 {w : ℕ} (hw0 : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {lhs : Comp pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) Γ t}
    {raw raw' : Comp pqAtomicOps pqPrimIface Γ t}
    (hraw : raw = raw')
    (hlhs : lhs = reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (pqPrimToAuthC raw)))
    (ρ : Env Γ) {P : t.denote → Prop}
    (h : ∀ v ∈ gsupp pqAuthPrimIface kiRawHonestAns (wireEval (canonX (pqPrimToAuthC raw')) ρ), P v) :
    ∀ v ∈ supportWhere (kiHonPull hw0) (wireEval (I := kiPrJ w hw0) lhs ρ), P v := by
  intro v hv
  rw [supportWhere_wireEval_eq hw0 hlhs] at hv
  have hQ := queriesIn_canonKiPrim tightWidths (pqBaseSampFn w hw0) raw
  have hv0 := supportWhere_reSampC_sub_gsupp_hon hw0 _ hQ _ hv
  rw [← canonX_eq_canonAuthPrimC, hraw] at hv0
  exact h v hv0

private theorem shcr1KeyKindHandlePostCH_dispatch_eq (S : Setup) (b : QueryBudget) :
    shcr1KeyKindHandlePostCH S b =
      dispatchKeyIndQ S .v1
        (shcrLiftLegArmK S (P := .nat) (aop (.finVal S.N_id) .v0) (shcrInitPrin1KeyLeg (keyIndCoreFuels S b).M_on))
        (shcrLiftLegArmK S (P := .nat) (aop (.finVal S.N_id) .v0) (shcrCorruptLeg (keyIndCoreFuels S b).M_on))
        (shcrLiftLegArmK S (P := .prod .nat .nat) (finPairToNatE S.N_id S.N_recv .v0) (shcrActiveGenSpkLeg S (keyIndCoreFuels S b).M_on))
        (shcrLiftLegArmK S (P := .prod .nat (.prod .nat .nat)) (finTripleToNatE S.N_id S.N_recv S.N_opk .v0) (shcrGenOpkLeg (keyIndCoreFuels S b).M_on))
        (shcrInitArmPostKH S (keyIndCoreFuels S b).M_on (keyIndCoreFuels S b).roCap S.N_send_opk true)
        (shcrInitArmPostKH S (keyIndCoreFuels S b).M_on (keyIndCoreFuels S b).roCap S.N_send_no_opk false)
        (shcrAccArmPostKH S (keyIndCoreFuels S b).M_on (keyIndCoreFuels S b).roCap S.N_opk true)
        (shcrAccArmPostKH S (keyIndCoreFuels S b).M_on (keyIndCoreFuels S b).roCap S.N_no_opk false)
        (shcrLiftLegArmK S (P := _root_.SignalPqxdh.LegacyCosted.sidT) (finSidToNatExpr S .v0) (shcrTestLeg (keyIndCoreFuels S b).M_on))
        (shcrRoArmK S (keyIndCoreFuels S b).roCap)
        (shcrLiftLegArmK S (P := .unit) .unit (shcrRevDhLeg (keyIndCoreFuels S b).M_on))
        (shcrLiftLegArmK S (P := _root_.SignalPqxdh.LegacyCosted.sidT) (finSidToNatExpr S .v0) (shcrRevSessLeg (keyIndCoreFuels S b).M_on))
        (shcrLiftLegArmK S (P := _root_.SignalPqxdh.LegacyCosted.B 32) .v0 shcrRegKeyLeg)
        (shcrLiftLegArmK S (P := .prod .nat .nat) (finPairToNatE S.N_id S.N_recv .v0) (shcrRevSpkLeg (keyIndCoreFuels S b).M_on)) := rfl

theorem handlePost_hon_shp {S : Setup} {b : QueryBudget} {w : ℕ} (hw0 : 0 < w)
    {s : shcrKindStTy.denote} (hsH : BShpOK L_ki shcrKindStTy stShpHon s)
    {t : KeyIndQuery S} (ht : ((keyIndGame S).encQ t).length ≤ 2 ^ 20) :
    ∀ v ∈ supportWhere (kiHonPull hw0)
        (wireEval (canonKiShcrHR2 S b w hw0).handlePost
          (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))),
      LeafAll (RespLeaf 64) ((pqKeyIndCodec S).R) v.1 ∧ BShpOK L_ki shcrKindStTy stShpHon v.2 := by
  let P_post : (Ty.prod ((pqKeyIndCodec S).R) shcrKindStTy).denote → Prop :=
    fun v => LeafAll (RespLeaf 64) ((pqKeyIndCodec S).R) v.1 ∧ BShpOK L_ki shcrKindStTy stShpHon v.2
  intro v hv
  have hv' : P_post v := by
    refine gsupp_hon_of_hr2 hw0
      (shcr1KeyKindHandlePostCH_dispatch_eq S b)
      (canonKiShcrHR2_post_eq S b hw0)
      (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))
      (P := P_post) ?_ v hv
    refine dispatchKeyIndQ_hon_gsupp S _ _ _ _ _ _ _ _ _ _ _ _ _ _ s t (P_hon := P_post)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact fun u => liftLeg_hon_shp S (P := .nat) (aop (.finVal S.N_id) .v0)
        (shcrInitPrin1KeyLeg (keyIndCoreFuels S b).M_on)
        (cert_initPrin (keyIndCoreFuels S b).M_on) rfl u s ((pqKeyIndCodec S).qenc t) trivial hsH
    · exact fun u => liftLeg_hon_shp S (P := .nat) (aop (.finVal S.N_id) .v0)
        (shcrCorruptLeg (keyIndCoreFuels S b).M_on)
        (cert_corrupt (keyIndCoreFuels S b).M_on) rfl u s ((pqKeyIndCodec S).qenc t) trivial hsH
    · exact fun p => liftLeg_hon_shp S (P := .prod .nat .nat) (finPairToNatE S.N_id S.N_recv .v0)
        (shcrActiveGenSpkLeg S (keyIndCoreFuels S b).M_on)
        (cert_genSpk S (keyIndCoreFuels S b).M_on) rfl p s ((pqKeyIndCodec S).qenc t) ⟨trivial, trivial⟩ hsH
    · exact fun p => liftLeg_hon_shp S (P := .prod .nat (.prod .nat .nat))
        (finTripleToNatE S.N_id S.N_recv S.N_opk .v0)
        (shcrGenOpkLeg (keyIndCoreFuels S b).M_on)
        (cert_genOpk (keyIndCoreFuels S b).M_on) rfl p s ((pqKeyIndCodec S).qenc t) ⟨trivial, trivial, trivial⟩ hsH
    · exact fun u i bu htEq => initArmPost_hon_shp (keyIndCoreFuels S b).M_on (keyIndCoreFuels S b).roCap
        S.N_send_opk true hsH u i bu ((pqKeyIndCodec S).qenc t)
        (keyIndQ_respLeaf116508 (q := .initiateOPK u i bu) (htEq ▸ ht)).2.2
    · exact fun u i bu htEq => initArmPost_hon_shp (keyIndCoreFuels S b).M_on (keyIndCoreFuels S b).roCap
        S.N_send_no_opk false hsH u i bu ((pqKeyIndCodec S).qenc t)
        (keyIndQ_respLeaf116508 (q := .initiateNoOPK u i bu) (htEq ▸ ht)).2.2
    · exact fun k j o hd htEq => accArmPost_hon_shp (keyIndCoreFuels S b).M_on (keyIndCoreFuels S b).roCap
        S.N_opk true hsH k j o hd ((pqKeyIndCodec S).qenc t)
        (keyIndQ_respLeaf116508 (q := .acceptOPK k j o hd) (htEq ▸ ht)).2.2.2
    · exact fun k j l hd htEq => accArmPost_hon_shp (keyIndCoreFuels S b).M_on (keyIndCoreFuels S b).roCap
        S.N_no_opk false hsH k j l hd ((pqKeyIndCodec S).qenc t)
        (keyIndQ_respLeaf116508 (q := .acceptNoOPK k j l hd) (htEq ▸ ht)).2.2.2
    · exact fun sid => liftLeg_hon_shp S (P := _root_.SignalPqxdh.LegacyCosted.sidT)
        (finSidToNatExpr S .v0) (shcrTestLeg (keyIndCoreFuels S b).M_on)
        (cert_test (keyIndCoreFuels S b).M_on) rfl sid s ((pqKeyIndCodec S).qenc t)
        (sid_bShpOK sid s ((pqKeyIndCodec S).qenc t)) hsH
    · exact fun sec htEq => roArm_hon_shp (keyIndCoreFuels S b).roCap hsH sec ((pqKeyIndCodec S).qenc t)
        (keyIndQ_respLeaf116508 (q := .roQuery sec) (htEq ▸ ht))
    · exact liftLeg_hon_shp S (A := .unit) (P := .unit) .unit (shcrRevDhLeg (keyIndCoreFuels S b).M_on)
        (cert_revDh (keyIndCoreFuels S b).M_on) rfl () s ((pqKeyIndCodec S).qenc t) trivial hsH
    · exact fun sid => liftLeg_hon_shp S (P := _root_.SignalPqxdh.LegacyCosted.sidT)
        (finSidToNatExpr S .v0) (shcrRevSessLeg (keyIndCoreFuels S b).M_on)
        (cert_revSess (keyIndCoreFuels S b).M_on) rfl sid s ((pqKeyIndCodec S).qenc t)
        (sid_bShpOK sid s ((pqKeyIndCodec S).qenc t)) hsH
    · exact fun sk htEq => liftLeg_hon_shp S (P := _root_.SignalPqxdh.LegacyCosted.B 32) .v0 shcrRegKeyLeg
        cert_regKey rfl sk s ((pqKeyIndCodec S).qenc t)
        (bShpOK_bytesBot_of_leafLen (L := L_ki) (by decide) (PB 32) sk
          (keyIndQ_respLeaf116508 (q := .registerKey sk) (htEq ▸ ht))) hsH
    · exact fun p => liftLeg_hon_shp S (P := .prod .nat .nat) (finPairToNatE S.N_id S.N_recv .v0)
        (shcrRevSpkLeg (keyIndCoreFuels S b).M_on)
        (cert_revSpk (keyIndCoreFuels S b).M_on) rfl p s ((pqKeyIndCodec S).qenc t) ⟨trivial, trivial⟩ hsH
  exact hv'

private theorem shcr1KeyKindHandlePreCH_dispatch_eq (S : Setup) (b : QueryBudget) :
    shcr1KeyKindHandlePreCH S b =
      dispatchKeyIndQ S .v1
        (wrapPreInl (shcrLiftLegArmK S (P := .nat) (aop (.finVal S.N_id) .v0) (shcrInitPrin1KeyLeg (keyIndCoreFuels S b).M_on)))
        (wrapPreInl (shcrLiftLegArmK S (P := .nat) (aop (.finVal S.N_id) .v0) (shcrCorruptLeg (keyIndCoreFuels S b).M_on)))
        (wrapPreInl (shcrLiftLegArmK S (P := .prod .nat .nat) (finPairToNatE S.N_id S.N_recv .v0) (shcrActiveGenSpkLeg S (keyIndCoreFuels S b).M_on)))
        (wrapPreInl (shcrLiftLegArmK S (P := .prod .nat (.prod .nat .nat)) (finTripleToNatE S.N_id S.N_recv S.N_opk .v0) (shcrGenOpkLeg (keyIndCoreFuels S b).M_on)))
        (shcrInitArmPreKH S (keyIndCoreFuels S b).M_on (keyIndCoreFuels S b).roCap S.N_send_opk true)
        (shcrInitArmPreKH S (keyIndCoreFuels S b).M_on (keyIndCoreFuels S b).roCap S.N_send_no_opk false)
        (wrapPreInl (shcrAccArmPostKH S (keyIndCoreFuels S b).M_on (keyIndCoreFuels S b).roCap S.N_opk true))
        (wrapPreInl (shcrAccArmPostKH S (keyIndCoreFuels S b).M_on (keyIndCoreFuels S b).roCap S.N_no_opk false))
        (wrapPreInl (shcrLiftLegArmK S (P := _root_.SignalPqxdh.LegacyCosted.sidT) (finSidToNatExpr S .v0) (shcrTestLeg (keyIndCoreFuels S b).M_on)))
        (wrapPreInl (shcrRoArmK S (keyIndCoreFuels S b).roCap))
        (wrapPreInl (shcrLiftLegArmK S (P := .unit) .unit (shcrRevDhLeg (keyIndCoreFuels S b).M_on)))
        (wrapPreInl (shcrLiftLegArmK S (P := _root_.SignalPqxdh.LegacyCosted.sidT) (finSidToNatExpr S .v0) (shcrRevSessLeg (keyIndCoreFuels S b).M_on)))
        (wrapPreInl (shcrLiftLegArmK S (P := _root_.SignalPqxdh.LegacyCosted.B 32) .v0 shcrRegKeyLeg))
        (wrapPreInl (shcrLiftLegArmK S (P := .prod .nat .nat) (finPairToNatE S.N_id S.N_recv .v0) (shcrRevSpkLeg (keyIndCoreFuels S b).M_on))) := rfl

theorem handlePre_hon_shp {S : Setup} {b : QueryBudget} {w : ℕ} (hw0 : 0 < w)
    {s : shcrKindStTy.denote} (hsH : BShpOK L_ki shcrKindStTy stShpHon s)
    {t : KeyIndQuery S} (ht : ((keyIndGame S).encQ t).length ≤ 2 ^ 20) :
    ∀ v ∈ supportWhere (kiHonPull hw0)
        (wireEval (canonKiShcrHR2 S b w hw0).handlePre
          (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))),
      match v with
      | .inl (r, s') =>
          LeafAll (RespLeaf 64) ((pqKeyIndCodec S).R) r ∧ BShpOK L_ki shcrKindStTy stShpHon s'
      | .inr (_, pv, s') =>
          BShpOK L_ki (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.pauseTy) (kiPauseShp 64) pv ∧
            BShpOK L_ki shcrKindStTy stShpHon s' := by
  let P_pre : (Ty.sum (.prod ((pqKeyIndCodec S).R) shcrKindStTy)
      (.prod (PB 1568) (.prod (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.pauseTy) shcrKindStTy))).denote → Prop :=
    fun v => match v with
      | .inl (r, s') =>
          LeafAll (RespLeaf 64) ((pqKeyIndCodec S).R) r ∧ BShpOK L_ki shcrKindStTy stShpHon s'
      | .inr (_, pv, s') =>
          BShpOK L_ki (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.pauseTy) (kiPauseShp 64) pv ∧
            BShpOK L_ki shcrKindStTy stShpHon s'
  intro v hv
  have hv' : P_pre v := by
    refine gsupp_hon_of_hr2 hw0
      (shcr1KeyKindHandlePreCH_dispatch_eq S b)
      (canonKiShcrHR2_pre_eq S b hw0)
      (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))
      (P := P_pre) ?_ v hv
    refine dispatchKeyIndQ_hon_gsupp S _ _ _ _ _ _ _ _ _ _ _ _ _ _ s t (P_hon := P_pre)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro u w0 hw; obtain ⟨u', hu', rfl⟩ := wrapInl_hon_gsupp hw
      exact liftLeg_hon_shp S (P := .nat) (aop (.finVal S.N_id) .v0)
        (shcrInitPrin1KeyLeg (keyIndCoreFuels S b).M_on)
        (cert_initPrin (keyIndCoreFuels S b).M_on) rfl u s ((pqKeyIndCodec S).qenc t) trivial hsH u' hu'
    · intro u w0 hw; obtain ⟨u', hu', rfl⟩ := wrapInl_hon_gsupp hw
      exact liftLeg_hon_shp S (P := .nat) (aop (.finVal S.N_id) .v0)
        (shcrCorruptLeg (keyIndCoreFuels S b).M_on)
        (cert_corrupt (keyIndCoreFuels S b).M_on) rfl u s ((pqKeyIndCodec S).qenc t) trivial hsH u' hu'
    · intro p w0 hw; obtain ⟨u', hu', rfl⟩ := wrapInl_hon_gsupp hw
      exact liftLeg_hon_shp S (P := .prod .nat .nat) (finPairToNatE S.N_id S.N_recv .v0)
        (shcrActiveGenSpkLeg S (keyIndCoreFuels S b).M_on)
        (cert_genSpk S (keyIndCoreFuels S b).M_on) rfl p s ((pqKeyIndCodec S).qenc t) ⟨trivial, trivial⟩ hsH u' hu'
    · intro p w0 hw; obtain ⟨u', hu', rfl⟩ := wrapInl_hon_gsupp hw
      exact liftLeg_hon_shp S (P := .prod .nat (.prod .nat .nat))
        (finTripleToNatE S.N_id S.N_recv S.N_opk .v0)
        (shcrGenOpkLeg (keyIndCoreFuels S b).M_on)
        (cert_genOpk (keyIndCoreFuels S b).M_on) rfl p s ((pqKeyIndCodec S).qenc t) ⟨trivial, trivial, trivial⟩ hsH u' hu'
    · exact fun u i bu htEq => initArmPre_hon_shp (keyIndCoreFuels S b).M_on (keyIndCoreFuels S b).roCap
        S.N_send_opk true hsH u i bu ((pqKeyIndCodec S).qenc t)
        (keyIndQ_respLeaf116508 (q := .initiateOPK u i bu) (htEq ▸ ht)).2.2
    · exact fun u i bu htEq => initArmPre_hon_shp (keyIndCoreFuels S b).M_on (keyIndCoreFuels S b).roCap
        S.N_send_no_opk false hsH u i bu ((pqKeyIndCodec S).qenc t)
        (keyIndQ_respLeaf116508 (q := .initiateNoOPK u i bu) (htEq ▸ ht)).2.2
    · intro k j o hd htEq w0 hw; obtain ⟨u', hu', rfl⟩ := wrapInl_hon_gsupp hw
      exact accArmPost_hon_shp (keyIndCoreFuels S b).M_on (keyIndCoreFuels S b).roCap
        S.N_opk true hsH k j o hd ((pqKeyIndCodec S).qenc t)
        (keyIndQ_respLeaf116508 (q := .acceptOPK k j o hd) (htEq ▸ ht)).2.2.2 u' hu'
    · intro k j l hd htEq w0 hw; obtain ⟨u', hu', rfl⟩ := wrapInl_hon_gsupp hw
      exact accArmPost_hon_shp (keyIndCoreFuels S b).M_on (keyIndCoreFuels S b).roCap
        S.N_no_opk false hsH k j l hd ((pqKeyIndCodec S).qenc t)
        (keyIndQ_respLeaf116508 (q := .acceptNoOPK k j l hd) (htEq ▸ ht)).2.2.2 u' hu'
    · intro sid w0 hw; obtain ⟨u', hu', rfl⟩ := wrapInl_hon_gsupp hw
      exact liftLeg_hon_shp S (P := _root_.SignalPqxdh.LegacyCosted.sidT)
        (finSidToNatExpr S .v0) (shcrTestLeg (keyIndCoreFuels S b).M_on)
        (cert_test (keyIndCoreFuels S b).M_on) rfl sid s ((pqKeyIndCodec S).qenc t)
        (sid_bShpOK sid s ((pqKeyIndCodec S).qenc t)) hsH u' hu'
    · intro sec htEq w0 hw; obtain ⟨u', hu', rfl⟩ := wrapInl_hon_gsupp hw
      exact roArm_hon_shp (keyIndCoreFuels S b).roCap hsH sec ((pqKeyIndCodec S).qenc t)
        (keyIndQ_respLeaf116508 (q := .roQuery sec) (htEq ▸ ht)) u' hu'
    · intro w0 hw; obtain ⟨u', hu', rfl⟩ := wrapInl_hon_gsupp hw
      exact liftLeg_hon_shp S (A := .unit) (P := .unit) .unit (shcrRevDhLeg (keyIndCoreFuels S b).M_on)
        (cert_revDh (keyIndCoreFuels S b).M_on) rfl () s ((pqKeyIndCodec S).qenc t) trivial hsH u' hu'
    · intro sid w0 hw; obtain ⟨u', hu', rfl⟩ := wrapInl_hon_gsupp hw
      exact liftLeg_hon_shp S (P := _root_.SignalPqxdh.LegacyCosted.sidT)
        (finSidToNatExpr S .v0) (shcrRevSessLeg (keyIndCoreFuels S b).M_on)
        (cert_revSess (keyIndCoreFuels S b).M_on) rfl sid s ((pqKeyIndCodec S).qenc t)
        (sid_bShpOK sid s ((pqKeyIndCodec S).qenc t)) hsH u' hu'
    · intro sk htEq w0 hw; obtain ⟨u', hu', rfl⟩ := wrapInl_hon_gsupp hw
      exact liftLeg_hon_shp S (P := _root_.SignalPqxdh.LegacyCosted.B 32) .v0 shcrRegKeyLeg
        cert_regKey rfl sk s ((pqKeyIndCodec S).qenc t)
        (bShpOK_bytesBot_of_leafLen (L := L_ki) (by decide) (PB 32) sk
          (keyIndQ_respLeaf116508 (q := .registerKey sk) (htEq ▸ ht))) hsH u' hu'
    · intro p w0 hw; obtain ⟨u', hu', rfl⟩ := wrapInl_hon_gsupp hw
      exact liftLeg_hon_shp S (P := .prod .nat .nat) (finPairToNatE S.N_id S.N_recv .v0)
        (shcrRevSpkLeg (keyIndCoreFuels S b).M_on)
        (cert_revSpk (keyIndCoreFuels S b).M_on) rfl p s ((pqKeyIndCodec S).qenc t) ⟨trivial, trivial⟩ hsH u' hu'
  rcases v with ⟨r, s'⟩ | ⟨_, pv, s'⟩ <;> exact hv'

/-! ### Decidable Loop-Cap Query Polynomial (`qPolyOK`) & Per-Phase `GuardedQueriesWithin` -/

inductive QLoopKind where
  | zero | dh | sess | on
  deriving DecidableEq

structure QPoly where
  c : ℕ
  dh : ℕ
  sess : ℕ
  on : ℕ
  deriving DecidableEq

@[expose] def QPoly.zero : QPoly := ⟨0, 0, 0, 0⟩
@[expose] def QPoly.one : QPoly := ⟨1, 0, 0, 0⟩
@[expose] def QPoly.add (a b : QPoly) : QPoly := ⟨a.c + b.c, a.dh + b.dh, a.sess + b.sess, a.on + b.on⟩
@[expose] def QPoly.sup (a b : QPoly) : QPoly := ⟨max a.c b.c, max a.dh b.dh, max a.sess b.sess, max a.on b.on⟩
@[expose] def QPoly.eval (p : QPoly) (md ms mo : ℕ) : ℕ := p.c + p.dh * md + p.sess * ms + p.on * mo
@[expose] def QPoly.leB (a b : QPoly) : Bool :=
  decide (a.c ≤ b.c) && decide (a.dh ≤ b.dh) && decide (a.sess ≤ b.sess) && decide (a.on ≤ b.on)

@[expose] def qLoopCaps {O : _root_.ReductionDsl.Ops pqAtomicSig} {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} :
    {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} → Comp O I Γ t → List ℕ
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => []
  | _, _, .bind a b | _, _, .ite _ a b | _, _, .caseSum _ a b | _, _, .caseOpt _ a b =>
      qLoopCaps a ++ qLoopCaps b
  | _, _, .iter K _ body | _, _, .findM K _ body | _, _, .anyM K _ body | _, _, .mapM K _ body
  | _, _, .consumeFirstM K _ body _ | _, _, .foldM K _ _ body =>
      K :: qLoopCaps body

@[expose] def qInferLoop (ks : List QLoopKind)
    (r : List QLoopKind → Option (QPoly × List QLoopKind)) :
    Option (QPoly × List QLoopKind) :=
  match ks with
  | [] => none
  | k :: ks' => do
      let (qb, ks1) ← r ks'
      if qb == QPoly.zero then
        pure (QPoly.zero, ks1)
      else if qb.dh == 0 && qb.sess == 0 && qb.on == 0 then
        match k with
        | .zero => none
        | .dh => pure (⟨0, qb.c, 0, 0⟩, ks1)
        | .sess => pure (⟨0, 0, qb.c, 0⟩, ks1)
        | .on => pure (⟨0, 0, 0, qb.c⟩, ks1)
      else
        none

@[expose] def qInfer {O : _root_.ReductionDsl.Ops pqAtomicSig} {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} :
    {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    Comp O I Γ t → List QLoopKind → Option (QPoly × List QLoopKind)
  | _, _, .ret _, ks | _, _, .sample _ _, ks => some (QPoly.zero, ks)
  | _, _, .query _ _, ks => some (QPoly.one, ks)
  | _, _, .bind a b, ks => do
      let (qa, ks1) ← qInfer a ks
      let (qb, ks2) ← qInfer b ks1
      pure (qa.add qb, ks2)
  | _, _, .ite _ a b, ks | _, _, .caseSum _ a b, ks | _, _, .caseOpt _ a b, ks => do
      let (qa, ks1) ← qInfer a ks
      let (qb, ks2) ← qInfer b ks1
      pure (qa.sup qb, ks2)
  | _, _, .iter _ _ body, ks | _, _, .foldM _ _ _ body, ks | _, _, .mapM _ _ body, ks
  | _, _, .findM _ _ body, ks | _, _, .anyM _ _ body, ks | _, _, .consumeFirstM _ _ body _, ks =>
      qInferLoop ks (qInfer body)

@[expose] def QLoopCapsOK (md ms mo : ℕ) : List ℕ → List QLoopKind → Prop
  | _, [] => True
  | [], _ :: _ => False
  | _ :: Ks, .zero :: ts => QLoopCapsOK md ms mo Ks ts
  | K :: Ks, .dh :: ts => K ≤ md ∧ QLoopCapsOK md ms mo Ks ts
  | K :: Ks, .sess :: ts => K ≤ ms ∧ QLoopCapsOK md ms mo Ks ts
  | K :: Ks, .on :: ts => K ≤ mo ∧ QLoopCapsOK md ms mo Ks ts

theorem qLoopCapsOK_append {md ms mo : ℕ} {Ks₁ Ks₂ : List ℕ} {ts₁ ts₂ : List QLoopKind}
    (hl : Ks₁.length = ts₁.length)
    (h : QLoopCapsOK md ms mo (Ks₁ ++ Ks₂) (ts₁ ++ ts₂)) :
    QLoopCapsOK md ms mo Ks₁ ts₁ ∧ QLoopCapsOK md ms mo Ks₂ ts₂ := by
  induction Ks₁ generalizing ts₁ with
  | nil =>
    cases ts₁ with
    | nil => exact ⟨trivial, h⟩
    | cons _ _ => simp at hl
  | cons K Ks ih =>
    cases ts₁ with
    | nil => simp at hl
    | cons tg ts =>
      have hl' : Ks.length = ts.length := Nat.succ.inj hl
      cases tg with
      | zero => exact ih hl' h
      | dh => exact let ⟨h1, h2⟩ := ih hl' h.2; ⟨⟨h.1, h1⟩, h2⟩
      | sess => exact let ⟨h1, h2⟩ := ih hl' h.2; ⟨⟨h.1, h1⟩, h2⟩
      | on => exact let ⟨h1, h2⟩ := ih hl' h.2; ⟨⟨h.1, h1⟩, h2⟩

theorem qInfer_eraseLoopsC {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t)
      (ks : List QLoopKind),
      qInfer (eraseLoopsC c) ks = qInfer c ks
  | _, _, .ret _, _ | _, _, .sample _ _, _ | _, _, .query _ _, _ => rfl
  | _, _, .bind a b, ks => by
      simp only [eraseLoopsC, qInfer, qInfer_eraseLoopsC a, qInfer_eraseLoopsC b]
  | _, _, .ite _ a b, ks | _, _, .caseSum _ a b, ks | _, _, .caseOpt _ a b, ks => by
      simp only [eraseLoopsC, qInfer, qInfer_eraseLoopsC a, qInfer_eraseLoopsC b]
  | _, _, .iter _ _ body, ks | _, _, .foldM _ _ _ body, ks | _, _, .mapM _ _ body, ks
  | _, _, .findM _ _ body, ks | _, _, .anyM _ _ body, ks | _, _, .consumeFirstM _ _ body _, ks => by
      dsimp only [eraseLoopsC, qInfer]
      exact congrArg (qInferLoop ks) (funext (qInfer_eraseLoopsC body))

theorem qInferLoop_sound {md ms mo K qBody : ℕ} {KsB KsR : List ℕ}
    {r : List QLoopKind → Option (QPoly × List QLoopKind)}
    (ihb : ∀ ks ks' p, r ks = some (p, ks') →
      ∃ tsb, ks = tsb ++ ks' ∧ KsB.length = tsb.length ∧
        (QLoopCapsOK md ms mo (KsB ++ KsR) ks → qBody ≤ p.eval md ms mo))
    (ks ks1 : List QLoopKind) (p : QPoly) (h : qInferLoop ks r = some (p, ks1)) :
    ∃ ts, ks = ts ++ ks1 ∧ (K :: KsB).length = ts.length ∧
      (QLoopCapsOK md ms mo ((K :: KsB) ++ KsR) ks → K * qBody ≤ p.eval md ms mo) := by
  cases ks with
  | nil => simp [qInferLoop] at h
  | cons k ks0 =>
    simp only [qInferLoop, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨qb, ks1'⟩, hb, hbr⟩ := h
    obtain ⟨tsb, rfl, hlb, ih⟩ := ihb ks0 ks1' qb hb
    by_cases h0 : (qb == QPoly.zero) = true
    · simp only [h0, ↓reduceIte] at hbr
      injection hbr with hbr'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hbr'
      have hqbEq : qb = QPoly.zero := beq_iff_eq.mp h0
      subst hqbEq
      refine ⟨k :: tsb, rfl, by simp [hlb], fun hok => ?_⟩
      cases k <;> {
        simp only [List.cons_append, QLoopCapsOK] at hok
        have hb0 := ih (by first | exact hok | exact hok.2)
        simp only [QPoly.zero, QPoly.eval] at hb0 ⊢
        have hbz : qBody = 0 := by omega
        simp [hbz]
      }
    · have h0f : (qb == QPoly.zero) = false := Bool.eq_false_iff.mpr h0
      simp only [h0f, Bool.false_eq_true, ↓reduceIte] at hbr
      by_cases hc : (qb.dh == 0 && qb.sess == 0 && qb.on == 0) = true
      · simp only [hc, ↓reduceIte] at hbr
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨⟨hdh0, hs0⟩, hon0⟩ := hc
        cases k with
        | zero => cases hbr
        | dh =>
          injection hbr with hbr'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hbr'
          refine ⟨.dh :: tsb, rfl, by simp [hlb], fun ⟨hk, hok⟩ => ?_⟩
          have hb1 := ih hok
          simp only [QPoly.eval, hdh0, hs0, hon0, Nat.zero_mul, Nat.add_zero] at hb1 ⊢
          simpa only [Nat.zero_add, Nat.add_zero] using
            le_trans (Nat.mul_le_mul hk hb1) (by rw [Nat.mul_comm])
        | sess =>
          injection hbr with hbr'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hbr'
          refine ⟨.sess :: tsb, rfl, by simp [hlb], fun ⟨hk, hok⟩ => ?_⟩
          have hb1 := ih hok
          simp only [QPoly.eval, hdh0, hs0, hon0, Nat.zero_mul, Nat.add_zero] at hb1 ⊢
          simpa only [Nat.zero_add, Nat.add_zero] using
            le_trans (Nat.mul_le_mul hk hb1) (by rw [Nat.mul_comm])
        | on =>
          injection hbr with hbr'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hbr'
          refine ⟨.on :: tsb, rfl, by simp [hlb], fun ⟨hk, hok⟩ => ?_⟩
          have hb1 := ih hok
          simp only [QPoly.eval, hdh0, hs0, hon0, Nat.zero_mul, Nat.add_zero] at hb1 ⊢
          simpa only [Nat.zero_add, Nat.add_zero] using
            le_trans (Nat.mul_le_mul hk hb1) (by rw [Nat.mul_comm])
      · have hcf : (qb.dh == 0 && qb.sess == 0 && qb.on == 0) = false := Bool.eq_false_iff.mpr hc
        simp only [hcf, Bool.false_eq_true, ↓reduceIte] at hbr; cases hbr

theorem qInfer_sound {O : _root_.ReductionDsl.Ops pqAtomicSig} {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {md ms mo : ℕ} :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp O I Γ t)
      (ks ks' : List QLoopKind) (KsR : List ℕ) (p : QPoly),
      qInfer c ks = some (p, ks') →
      ∃ ts, ks = ts ++ ks' ∧ (qLoopCaps c).length = ts.length ∧
        (QLoopCapsOK md ms mo (qLoopCaps c ++ KsR) ks →
          c.queries (fun _ => 1) (fun _ => 0) ≤ p.eval md ms mo)
  | _, _, .ret _, ks, _, _, _, h => by
      injection h with h'; injection h' with hp hks; subst hp; subst hks
      exact ⟨[], rfl, rfl, fun _ => Nat.zero_le _⟩
  | _, _, .sample _ _, ks, _, _, _, h => by
      injection h with h'; injection h' with hp hks; subst hp; subst hks
      exact ⟨[], rfl, rfl, fun _ => Nat.zero_le _⟩
  | _, _, .query _ _, ks, _, _, _, h => by
      injection h with h'; injection h' with hp hks; subst hp; subst hks
      exact ⟨[], rfl, rfl, fun _ => by simp [Comp.queries, QPoly.one, QPoly.eval]⟩
  | _, _, .bind a b, ks, ks2, KsR, p, h => by
      simp only [qInfer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨pa, ks1⟩, ha, ⟨pb, ks2'⟩, hb, heq⟩ := h
      injection heq with heq'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq'
      obtain ⟨tsa, rfl, hla, iha⟩ := qInfer_sound (md := md) (ms := ms) (mo := mo) a _ _
        (qLoopCaps b ++ KsR) pa ha
      obtain ⟨tsb, rfl, hlb, ihb⟩ := qInfer_sound (md := md) (ms := ms) (mo := mo) b _ _ KsR pb hb
      refine ⟨tsa ++ tsb, (List.append_assoc _ _ _).symm, by simp [qLoopCaps, hla, hlb], fun hok => ?_⟩
      have hok' : QLoopCapsOK md ms mo (qLoopCaps a ++ (qLoopCaps b ++ KsR)) (tsa ++ (tsb ++ ks2')) := by
        simpa only [qLoopCaps, List.append_assoc] using hok
      have h1 := iha hok'
      have h2 := ihb (qLoopCapsOK_append (md := md) (ms := ms) (mo := mo) hla hok').2
      simp only [Comp.queries, QPoly.add, QPoly.eval, Nat.add_mul] at *; omega
  | _, _, .ite _ a b, ks, ks2, KsR, p, h
  | _, _, .caseSum _ a b, ks, ks2, KsR, p, h
  | _, _, .caseOpt _ a b, ks, ks2, KsR, p, h => by
      simp only [qInfer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨qa, ks1⟩, ha, ⟨qb, ks2'⟩, hb, heq⟩ := h
      injection heq with heq'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq'
      obtain ⟨tsa, rfl, hla, iha⟩ := qInfer_sound (md := md) (ms := ms) (mo := mo) a _ _
        (qLoopCaps b ++ KsR) qa ha
      obtain ⟨tsb, rfl, hlb, ihb⟩ := qInfer_sound (md := md) (ms := ms) (mo := mo) b _ _ KsR qb hb
      refine ⟨tsa ++ tsb, (List.append_assoc _ _ _).symm, by simp [qLoopCaps, hla, hlb], fun hok => ?_⟩
      have hok' : QLoopCapsOK md ms mo (qLoopCaps a ++ (qLoopCaps b ++ KsR)) (tsa ++ (tsb ++ ks2')) := by
        simpa only [qLoopCaps, List.append_assoc] using hok
      have h1 := iha hok'
      have h2 := ihb (qLoopCapsOK_append (md := md) (ms := ms) (mo := mo) hla hok').2
      simp only [Comp.queries, QPoly.sup, QPoly.eval] at *
      have := Nat.mul_le_mul_right md (Nat.le_max_left qa.dh qb.dh)
      have := Nat.mul_le_mul_right md (Nat.le_max_right qa.dh qb.dh)
      have := Nat.mul_le_mul_right ms (Nat.le_max_left qa.sess qb.sess)
      have := Nat.mul_le_mul_right ms (Nat.le_max_right qa.sess qb.sess)
      have := Nat.mul_le_mul_right mo (Nat.le_max_left qa.on qb.on)
      have := Nat.mul_le_mul_right mo (Nat.le_max_right qa.on qb.on)
      omega
  | _, _, .iter K _ body, ks, ks1, KsR, p, h
  | _, _, .foldM K _ _ body, ks, ks1, KsR, p, h
  | _, _, .mapM K _ body, ks, ks1, KsR, p, h
  | _, _, .findM K _ body, ks, ks1, KsR, p, h
  | _, _, .anyM K _ body, ks, ks1, KsR, p, h
  | _, _, .consumeFirstM K _ body _, ks, ks1, KsR, p, h =>
      qInferLoop_sound (fun ks0 ks' pb hb =>
        qInfer_sound (md := md) (ms := ms) (mo := mo) body ks0 ks' KsR pb hb) ks ks1 p h

@[expose] def qCertOK {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ks : List QLoopKind) (ub : QPoly) (c : Comp pqAtomicOps I Γ t) : Bool :=
  match qInfer c ks with
  | some (p, []) => p.leB ub
  | _ => false

theorem qCertOK_congr_erase {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ks : List QLoopKind) (ub : QPoly) (c c₀ : Comp pqAtomicOps I Γ t)
    (he : eraseLoopsC c = eraseLoopsC c₀) :
    qCertOK ks ub c = qCertOK ks ub c₀ := by
  unfold qCertOK
  rw [← qInfer_eraseLoopsC c ks, he, qInfer_eraseLoopsC c₀ ks]

theorem qCertOK_sound {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {ks : List QLoopKind} {ub : QPoly} {c : Comp pqAtomicOps I Γ t}
    (md ms mo : ℕ) (hcert : qCertOK ks ub c = true)
    (hcaps : QLoopCapsOK md ms mo (qLoopCaps c ++ []) ks) :
    c.queries (fun _ => 1) (fun _ => 0) ≤ ub.eval md ms mo := by
  unfold qCertOK at hcert
  cases hq : qInfer c ks with
  | none => rw [hq] at hcert; cases hcert
  | some pr =>
    rcases pr with ⟨p, rem⟩
    cases rem with
    | cons _ _ => rw [hq] at hcert; cases hcert
    | nil =>
      rw [hq] at hcert
      simp only [QPoly.leB, Bool.and_eq_true, decide_eq_true_eq] at hcert
      obtain ⟨⟨⟨hc, hdh⟩, hs⟩, hon⟩ := hcert
      obtain ⟨_, -, -, hsnd⟩ := qInfer_sound (md := md) (ms := ms) (mo := mo) c ks [] [] p hq
      have h1 := hsnd hcaps
      have h2 : p.eval md ms mo ≤ ub.eval md ms mo := by
        dsimp only [QPoly.eval]
        exact Nat.add_le_add
          (Nat.add_le_add (Nat.add_le_add hc (Nat.mul_le_mul_right md hdh))
            (Nat.mul_le_mul_right ms hs))
          (Nat.mul_le_mul_right mo hon)
      exact h1.trans h2

theorem queries_unit_reSampC {w : ℕ} (hw0 : 0 < w) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps pqAuthPrimIface Γ t),
      (reSampC (pqBaseSampFn w hw0) c).queries (fun _ => 1) (fun _ => 0) =
        c.queries (fun _ => 1) (fun _ => 0)
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind a b => by
      simp only [reSampC, Comp.queries, queries_unit_reSampC hw0 a, queries_unit_reSampC hw0 b]
  | _, _, .ite _ a b | _, _, .caseSum _ a b | _, _, .caseOpt _ a b => by
      simp only [reSampC, Comp.queries, queries_unit_reSampC hw0 a, queries_unit_reSampC hw0 b]
  | _, _, .iter _ _ b | _, _, .foldM _ _ _ b | _, _, .mapM _ _ b | _, _, .findM _ _ b
  | _, _, .anyM _ _ b | _, _, .consumeFirstM _ _ b _ => by
      simp only [reSampC, Comp.queries, queries_unit_reSampC hw0 b]

theorem queries_unit_canonAuthPrimC {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t) :
    (canonAuthPrimC tightWidths c).queries (fun _ => 1) (fun _ => 0) =
      c.queries (fun _ => 1) (fun _ => 0) :=
  canonAuthPrimC_queries tightWidths (fun _ => rfl) c

theorem queries_unit_pqPrimToAuthC :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps pqPrimIface Γ t),
      (pqPrimToAuthC c).queries (fun _ => 1) (fun _ => 0) = c.queries (fun _ => 1) (fun _ => 0)
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind a b => by
      simp only [pqPrimToAuthC, Comp.queries, queries_unit_pqPrimToAuthC a, queries_unit_pqPrimToAuthC b]
  | _, _, .ite _ a b | _, _, .caseSum _ a b | _, _, .caseOpt _ a b => by
      simp only [pqPrimToAuthC, Comp.queries, queries_unit_pqPrimToAuthC a, queries_unit_pqPrimToAuthC b]
  | _, _, .iter _ _ b | _, _, .foldM _ _ _ b | _, _, .mapM _ _ b | _, _, .findM _ _ b
  | _, _, .anyM _ _ b | _, _, .consumeFirstM _ _ b _ => by
      simp only [pqPrimToAuthC, Comp.queries, queries_unit_pqPrimToAuthC b]

theorem queries_unit_compRename :
    ∀ {Δ₁ Δ₂ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (ξ : ∀ {a}, Var Δ₁ a → Var Δ₂ a) (c : Comp pqAtomicOps pqPrimIface Δ₁ t),
      (compRename ξ c).queries (fun _ => 1) (fun _ => 0) = c.queries (fun _ => 1) (fun _ => 0)
  | _, _, _, _, .ret _ | _, _, _, _, .sample _ _ | _, _, _, _, .query _ _ => rfl
  | _, _, _, ξ, .bind a b => by
      simp only [compRename, Comp.queries, queries_unit_compRename ξ a,
        queries_unit_compRename (liftRen ξ) b]
  | _, _, _, ξ, .ite _ a b => by
      simp only [compRename, Comp.queries, queries_unit_compRename ξ a, queries_unit_compRename ξ b]
  | _, _, _, ξ, .caseOpt _ a b => by
      simp only [compRename, Comp.queries, queries_unit_compRename ξ a,
        queries_unit_compRename (liftRen ξ) b]
  | _, _, _, ξ, .caseSum _ a b => by
      simp only [compRename, Comp.queries, queries_unit_compRename (liftRen ξ) a,
        queries_unit_compRename (liftRen ξ) b]
  | _, _, _, ξ, .foldM _ _ _ b => by
      simp only [compRename, Comp.queries, queries_unit_compRename (liftRen (liftRen ξ)) b]
  | _, _, _, ξ, .iter _ _ b | _, _, _, ξ, .mapM _ _ b | _, _, _, ξ, .findM _ _ b
  | _, _, _, ξ, .anyM _ _ b | _, _, _, ξ, .consumeFirstM _ _ b _ => by
      simp only [compRename, Comp.queries, queries_unit_compRename (liftRen ξ) b]

@[expose] def qPolyOn : QPoly := ⟨200, 128, 128, 16⟩
@[expose] def qPolyRes : QPoly := ⟨200, 128, 128, 16⟩
@[expose] def qPolyFin : QPoly := ⟨0, 0, 0, 1⟩

theorem qcert_roArm2 (K : ℕ) : qCertOK [.zero, .zero] QPoly.zero (roArm2G K) = true := by
  rw [qCertOK_congr_erase _ _ (roArm2G K) (roArm2G 0) (erase_roArm2G K)]; decide +kernel

theorem qcert_finish (M : ℕ) : qCertOK [.on] qPolyFin (shcrKindFinishC M) = true := by
  rw [qCertOK_congr_erase _ _ (shcrKindFinishC M) (shcrKindFinishC 0) rfl]; decide +kernel

theorem qcert_resume (S : Setup) (M K : ℕ) :
    qCertOK [.zero, .zero, .dh, .dh, .on, .on, .sess, .dh] qPolyRes (resume2G S M K) = true := by
  rw [qCertOK_congr_erase _ _ (resume2G S M K) (resume2G kiS0 0 0) (erase_resume2G S M K)]; decide +kernel

theorem qcert_initPost (S : Setup) (M K : ℕ) (opk : Bool) :
    qCertOK [.dh, .dh, .dh, .dh, .zero, .zero, .dh, .dh, .on, .on, .sess, .dh]
      qPolyOn (initArmPost2G S M K opk) = true := by
  rw [qCertOK_congr_erase _ _ (initArmPost2G S M K opk) (initArmPost2G kiS0 0 0 opk) (erase_initArmPost2G S M K opk)]
  cases opk <;> decide +kernel

theorem qcert_initPre (S : Setup) (M K : ℕ) (opk : Bool) :
    qCertOK [.dh, .dh, .dh, .dh, .dh, .dh, .dh, .dh, .zero, .zero, .dh, .dh, .on, .on, .sess, .dh]
      qPolyOn (initArmPre2G S M K opk) = true := by
  rw [qCertOK_congr_erase _ _ (initArmPre2G S M K opk) (initArmPre2G kiS0 0 0 opk) (erase_initArmPre2G S M K opk)]
  cases opk <;> decide +kernel

theorem qcert_accPost (S : Setup) (M K : ℕ) (opk : Bool) :
    qCertOK [.dh, .zero, .zero, .dh, .dh, .dh] qPolyOn (accArmPost2G S M K opk) = true := by
  rw [qCertOK_congr_erase _ _ (accArmPost2G S M K opk) (accArmPost2G kiS0 0 0 opk) (erase_accArmPost2G S M K opk)]
  cases opk <;> decide +kernel

theorem qcert_initPrin (M : ℕ) :
    qCertOK [] qPolyOn (mapComp tlPrimKeyInd (shcrInitPrin1KeyLeg M)) = true := by
  rw [qCertOK_congr_erase _ _ (mapComp tlPrimKeyInd (shcrInitPrin1KeyLeg M)) (mapComp tlPrimKeyInd (shcrInitPrin1KeyLeg 0)) rfl]; decide +kernel

theorem qcert_corrupt (M : ℕ) :
    qCertOK [] qPolyOn (mapComp tlPrimKeyInd (shcrCorruptLeg M)) = true := by
  rw [qCertOK_congr_erase _ _ (mapComp tlPrimKeyInd (shcrCorruptLeg M)) (mapComp tlPrimKeyInd (shcrCorruptLeg 0)) rfl]; decide +kernel

theorem qcert_genSpk (S : Setup) (M : ℕ) :
    qCertOK [] qPolyOn (mapComp tlPrimKeyInd (shcrActiveGenSpkLeg S M)) = true := by
  rw [qCertOK_congr_erase _ _ (mapComp tlPrimKeyInd (shcrActiveGenSpkLeg S M)) (mapComp tlPrimKeyInd (shcrActiveGenSpkLeg kiS0 0)) rfl]; decide +kernel

theorem qcert_genOpk (M : ℕ) :
    qCertOK [] qPolyOn (mapComp tlPrimKeyInd (shcrGenOpkLeg M)) = true := by
  rw [qCertOK_congr_erase _ _ (mapComp tlPrimKeyInd (shcrGenOpkLeg M)) (mapComp tlPrimKeyInd (shcrGenOpkLeg 0)) rfl]; decide +kernel

theorem qcert_test (M : ℕ) :
    qCertOK [] qPolyOn (mapComp tlPrimKeyInd (shcrTestLeg M)) = true := by
  rw [qCertOK_congr_erase _ _ (mapComp tlPrimKeyInd (shcrTestLeg M)) (mapComp tlPrimKeyInd (shcrTestLeg 0)) rfl]; decide +kernel

theorem qcert_revDh (M : ℕ) :
    qCertOK [] qPolyOn (mapComp tlPrimKeyInd (shcrRevDhLeg M)) = true := by
  rw [qCertOK_congr_erase _ _ (mapComp tlPrimKeyInd (shcrRevDhLeg M)) (mapComp tlPrimKeyInd (shcrRevDhLeg 0)) rfl]; decide +kernel

theorem qcert_revSess (M : ℕ) :
    qCertOK [] qPolyOn (mapComp tlPrimKeyInd (shcrRevSessLeg M)) = true := by
  rw [qCertOK_congr_erase _ _ (mapComp tlPrimKeyInd (shcrRevSessLeg M)) (mapComp tlPrimKeyInd (shcrRevSessLeg 0)) rfl]; decide +kernel

theorem qcert_regKey :
    qCertOK [] qPolyOn (mapComp tlPrimKeyInd shcrRegKeyLeg) = true := by
  decide +kernel

theorem qcert_revSpk (M : ℕ) :
    qCertOK [] qPolyOn (mapComp tlPrimKeyInd (shcrRevSpkLeg M)) = true := by
  rw [qCertOK_congr_erase _ _ (mapComp tlPrimKeyInd (shcrRevSpkLeg M)) (mapComp tlPrimKeyInd (shcrRevSpkLeg 0)) rfl]; decide +kernel

theorem qPolyOn_le_qKind0 (S : Setup) (b : QueryBudget) :
    qPolyOn.eval (min (keyIndCoreFuels S b).M_on S.N_dh)
      (min (keyIndCoreFuels S b).M_on S.N_sess_tot) (keyIndCoreFuels S b).M_on ≤
      pqCanonQKind S b b.q_ro 0 := by
  dsimp only [qPolyOn, QPoly.eval, pqCanonQKind, keyIndCoreFuels, Matrix.cons_val_zero]
  omega

theorem qKind0_le_qFix (S : Setup) (b : QueryBudget) :
    pqCanonQKind S b b.q_ro 0 ≤ pqCanonQFix S b b.q_ro := by
  unfold pqCanonQFix pqCanonQKind
  dsimp only [Matrix.cons_val_zero]
  unfold stepCostBudgetRAM stepCostBudgetSplitRAM
  dsimp only
  set M_on := min b.q_on b.q_total
  set M_off := min b.q_ro b.q_total
  have hOn : M_on ≤ b.q_total := Nat.min_le_right _ _
  have hOff : M_off ≤ b.q_total := Nat.min_le_right _ _
  have hDh : min M_on S.N_dh ≤ min b.q_total S.N_dh :=
    le_min (le_trans (Nat.min_le_left _ _) hOn) (Nat.min_le_right _ _)
  have hSess : min M_on S.N_sess_tot ≤ min b.q_total S.N_sess_tot :=
    le_min (le_trans (Nat.min_le_left _ _) hOn) (Nat.min_le_right _ _)
  have hCL : 587776 ≤ 2 ^ 16 + 64 * ((SignalPqxdh.authMaxWireLen : ℕ) - 32) := by decide
  have h1 : 8 * M_off + 16 * M_on + 2500 ≤
      (2 ^ 16 + 64 * ((SignalPqxdh.authMaxWireLen : ℕ) - 32)) * (b.q_total + 1) * (b.q_total + 1) := by
    have hq : 24 * b.q_total + 2500 ≤ 587776 * ((b.q_total + 1) * (b.q_total + 1)) := by
      have e : 587776 * ((b.q_total + 1) * (b.q_total + 1)) =
          (24 * b.q_total + 2500) + (587776 * (b.q_total * b.q_total) + 1175528 * b.q_total + 585276) := by ring
      rw [e]; exact Nat.le_add_right _ _
    have hm := Nat.mul_le_mul_right ((b.q_total + 1) * (b.q_total + 1)) hCL
    have e2 : (2 ^ 16 + 64 * ((SignalPqxdh.authMaxWireLen : ℕ) - 32)) * (b.q_total + 1) * (b.q_total + 1) =
        (2 ^ 16 + 64 * ((SignalPqxdh.authMaxWireLen : ℕ) - 32)) * ((b.q_total + 1) * (b.q_total + 1)) := by ring
    rw [e2]; exact le_trans (by omega) (le_trans hq hm)
  have h2 : 128 * (min M_on S.N_dh + min M_on S.N_sess_tot) ≤
      2 ^ 15 * (b.q_total + 1) * (min b.q_total S.N_dh + min b.q_total S.N_sess_tot) := by
    have e1 : 128 * (min b.q_total S.N_dh + min b.q_total S.N_sess_tot) ≤
        2 ^ 15 * (b.q_total + 1) * (min b.q_total S.N_dh + min b.q_total S.N_sess_tot) :=
      Nat.mul_le_mul_right _
        (le_trans (by decide : 128 ≤ 2 ^ 15 * 1)
          (Nat.mul_le_mul_left (2 ^ 15) (Nat.succ_le_succ (Nat.zero_le _))))
    exact le_trans (Nat.mul_le_mul_left 128 (Nat.add_le_add hDh hSess)) e1
  have h1s : 16 * M_on + 2500 ≤
      (2 ^ 16 + 64 * ((SignalPqxdh.authMaxWireLen : ℕ) - 32)) * (M_on + 1) * (M_on + 1) := by
    have hq : 16 * M_on + 2500 ≤ 587776 * ((M_on + 1) * (M_on + 1)) := by
      have e : 587776 * ((M_on + 1) * (M_on + 1)) =
          (16 * M_on + 2500) + (587776 * (M_on * M_on) + 1175536 * M_on + 585276) := by ring
      rw [e]; exact Nat.le_add_right _ _
    have hm := Nat.mul_le_mul_right ((M_on + 1) * (M_on + 1)) hCL
    have e2 : (2 ^ 16 + 64 * ((SignalPqxdh.authMaxWireLen : ℕ) - 32)) * (M_on + 1) * (M_on + 1) =
        (2 ^ 16 + 64 * ((SignalPqxdh.authMaxWireLen : ℕ) - 32)) * ((M_on + 1) * (M_on + 1)) := by ring
    rw [e2]; exact le_trans hq hm
  have hOffs : 8 * M_off ≤
      2 ^ 13 * (M_off + M_on) * ((Nat.log 2 (M_off + 2 * M_on + 1) + 1) + 4) := by
    have : 8 * M_off ≤ 2 ^ 13 * (M_off + M_on) * 5 := by omega
    exact le_trans this (Nat.mul_le_mul_left _ (by omega))
  have h2s : 128 * (min M_on S.N_dh + min M_on S.N_sess_tot) ≤
      2 ^ 15 * (M_on + 1) * (min M_on S.N_dh + min M_on S.N_sess_tot) :=
    Nat.mul_le_mul_right _
      (le_trans (by decide : 128 ≤ 2 ^ 15 * 1)
        (Nat.mul_le_mul_left (2 ^ 15) (Nat.succ_le_succ (Nat.zero_le _))))
  refine le_min ?_ ?_
  · omega
  · omega

private theorem qLoopCaps_compRename {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} :
    ∀ {Δ₁ Δ₂ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (ξ : ∀ {a}, Var Δ₁ a → Var Δ₂ a) (c : Comp pqAtomicOps I Δ₁ t),
      qLoopCaps (compRename ξ c) = qLoopCaps c
  | _, _, _, _, .ret _ | _, _, _, _, .sample _ _ | _, _, _, _, .query _ _ => rfl
  | _, _, _, ξ, .bind a b =>
      by simp only [compRename, qLoopCaps, qLoopCaps_compRename ξ a, qLoopCaps_compRename _ b]
  | _, _, _, ξ, .ite _ a b =>
      by simp only [compRename, qLoopCaps, qLoopCaps_compRename ξ a, qLoopCaps_compRename ξ b]
  | _, _, _, ξ, .caseOpt _ a b =>
      by simp only [compRename, qLoopCaps, qLoopCaps_compRename ξ a, qLoopCaps_compRename _ b]
  | _, _, _, ξ, .caseSum _ a b =>
      by simp only [compRename, qLoopCaps, qLoopCaps_compRename _ a, qLoopCaps_compRename _ b]
  | _, _, _, ξ, .foldM _ _ _ b =>
      by simp only [compRename, qLoopCaps, qLoopCaps_compRename _ b]
  | _, _, _, ξ, .iter _ _ b | _, _, _, ξ, .mapM _ _ b | _, _, _, ξ, .findM _ _ b
  | _, _, _, ξ, .anyM _ _ b | _, _, _, ξ, .consumeFirstM _ _ b _ =>
      by simp only [compRename, qLoopCaps, qLoopCaps_compRename _ b]

private theorem qLoopCaps_roShadow (K : ℕ) {Γ : List (Ty pqAtomicSig)}
    (roL : Expr pqAtomicOps Γ roListAtomicTy) (tbl : Expr pqAtomicOps Γ roAvlTy)
    (sec : Expr pqAtomicOps Γ (PB 192)) :
    qLoopCaps (roShadowQueryC tlPrimKeyInd K roL tbl sec) = [avlHeightCap K, avlHeightCap K] := by
  rw [roShadow_eq_bind_closed K roL tbl sec]
  simp only [qLoopCaps, qLoopCaps_compRename, List.nil_append]
  rfl

private theorem qLoopCaps_initArmPost2G (S : Setup) (M K : ℕ) (opk : Bool) :
    qLoopCaps (initArmPost2G S M K opk) =
      [min M S.N_dh, min M S.N_dh, min M S.N_dh, min M S.N_dh,
       avlHeightCap K, avlHeightCap K, min M S.N_dh, min M S.N_dh,
       min M S.N_dh, min M S.N_dh, min M S.N_sess_tot, min M S.N_dh] := by
  have h1 : qLoopCaps (mapComp tlPrimKeyInd (shcrInitiatePreRoCH S M opk)) =
      [min M S.N_dh, min M S.N_dh, min M S.N_dh, min M S.N_dh] := by
    cases opk <;> rfl
  have h2 : qLoopCaps (mapComp tlPrimKeyInd (shcrInitiatePostRoCH S M)) =
      [min M S.N_dh, min M S.N_dh, min M S.N_dh, min M S.N_dh,
       min M S.N_sess_tot, min M S.N_dh] := rfl
  unfold initArmPost2G runAt2 runAt4
  simp only [qLoopCaps, qLoopCaps_compRename, qLoopCaps_roShadow, h1, h2,
    List.nil_append, List.append_nil, List.cons_append]

private theorem qLoopCaps_initArmPre2G (S : Setup) (M K : ℕ) (opk : Bool) :
    qLoopCaps (initArmPre2G S M K opk) =
      [min M S.N_dh, min M S.N_dh, min M S.N_dh, min M S.N_dh,
       min M S.N_dh, min M S.N_dh, min M S.N_dh, min M S.N_dh,
       avlHeightCap K, avlHeightCap K, min M S.N_dh, min M S.N_dh,
       min M S.N_dh, min M S.N_dh, min M S.N_sess_tot, min M S.N_dh] := by
  have h0 : qLoopCaps (mapComp tlPrimKeyInd (tryPauseHC S M opk
      (Γ₁ := [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy,
              _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initQTy])
      (Γ₂ := [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initQTy])
      (Δ := [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy,
             _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initQTy]) .zero .zero)) =
      [min M S.N_dh, min M S.N_dh, min M S.N_dh, min M S.N_dh] := by
    cases opk <;> rfl
  unfold initArmPre2G runAt2
  simp only [qLoopCaps, qLoopCaps_compRename, qLoopCaps_initArmPost2G, h0,
    List.nil_append, List.append_nil, List.cons_append]

private theorem qLoopCaps_accArmPost2G (S : Setup) (M K : ℕ) (opk : Bool) :
    qLoopCaps (accArmPost2G S M K opk) =
      [min M S.N_dh, avlHeightCap K, avlHeightCap K,
       min M S.N_dh, min M S.N_dh, min M S.N_dh] := by
  have h1 : qLoopCaps (mapComp tlPrimKeyInd (shcrAcceptPreRoCH S M opk)) = [min M S.N_dh] := by
    cases opk <;> rfl
  have h2 : qLoopCaps (mapComp tlPrimKeyInd (shcrAcceptPostRoCH S M opk)) =
      [min M S.N_dh, min M S.N_dh, min M S.N_dh] := by
    cases opk <;> rfl
  unfold accArmPost2G runAt2 runAt5
  simp only [qLoopCaps, qLoopCaps_compRename, qLoopCaps_roShadow, h1, h2,
    List.nil_append, List.append_nil, List.cons_append]

private theorem qLoopCaps_resume2G (S : Setup) (M K : ℕ) :
    qLoopCaps (resume2G S M K) =
      [avlHeightCap K, avlHeightCap K, min M S.N_dh, min M S.N_dh,
       min M S.N_dh, min M S.N_dh, min M S.N_sess_tot, min M S.N_dh] := by
  have h1 : qLoopCaps (mapComp tlPrimKeyInd shcrResumePreRoC) = [] := rfl
  have h2 : qLoopCaps (mapComp tlPrimKeyInd (shcrResumePostRoCH S M)) =
      [min M S.N_dh, min M S.N_dh, min M S.N_dh, min M S.N_dh,
       min M S.N_sess_tot, min M S.N_dh] := rfl
  unfold resume2G shcrKindResumeCH runAt3 runAt6
  simp only [qLoopCaps, qLoopCaps_compRename, qLoopCaps_roShadow, h1, h2,
    List.nil_append, List.append_nil, List.cons_append]

private theorem queries_reSampC_eq {w : ℕ} (hw0 : 0 < w)
    {Γ₁ Γ₂ : List (Ty pqAtomicSig)} {t₁ t₂ : Ty pqAtomicSig}
    (lhs : Comp pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) Γ₁ t₁)
    (rhs : Comp pqAtomicOps pqPrimIface Γ₂ t₂)
    (hΓ : Γ₁ = Γ₂) (ht : t₁ = t₂)
    (heq : HEq lhs (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (pqPrimToAuthC rhs)))) :
    lhs.queries (fun _ => 1) (fun _ => 0) = rhs.queries (fun _ => 1) (fun _ => 0) := by
  subst hΓ; subst ht; cases heq
  rw [queries_unit_reSampC hw0, queries_unit_canonAuthPrimC, queries_unit_pqPrimToAuthC]

theorem kiShcr_init_queries_zero (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) :
    (canonKiShcrHR2 S b w hw0).init.queries (fun _ => 1) (fun _ => 0) = 0 := by
  rw [queries_reSampC_eq hw0 (canonKiShcrHR2 S b w hw0).init (clampPhase1 (shcr1KeyKindInitC S b))
    rfl rfl (heq_of_eq (canonKiShcrHR2_init_eq S b hw0))]
  have hn : needsClamp (.prod (PB 1568) (PB 3168)) = true := rfl
  simp only [clampPhase1, hn, ↓reduceIte, Comp.queries, queries_unit_compRename, Nat.zero_add]
  dsimp only [shcr1KeyKindInitC, shcr1KeyKindBaseInit, Comp.queries]
  split_ifs <;> rfl

theorem kiShcr_cd_queries_zero (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) :
    (canonKiShcrHR2 S b w hw0).chDone.queries (fun _ => 1) (fun _ => 0) = 0 := by
  rw [queries_reSampC_eq hw0 (canonKiShcrHR2 S b w hw0).chDone shcrKindChDoneC
    rfl rfl (heq_of_eq (canonKiShcrHR2_cd_eq S b hw0))]
  rfl

theorem kiShcr_finish_queries_le (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) :
    (canonKiShcrHR2 S b w hw0).finish.queries (fun _ => 1) (fun _ => 0) ≤ pqCanonQFix S b b.q_ro := by
  let f := keyIndCoreFuels S b
  rw [queries_reSampC_eq hw0 (canonKiShcrHR2 S b w hw0).finish
    (clampPhase3 (shcrKindFinishC f.M_on))
    rfl rfl (heq_of_eq (canonKiShcrHR2_fin_eq S b hw0))]
  have hcl : (clampPhase3 (shcrKindFinishC f.M_on)).queries (fun _ => 1) (fun _ => 0) =
      (shcrKindFinishC f.M_on).queries (fun _ => 1) (fun _ => 0) := by
    have hn : needsClamp (.prod (PB 32) (PB 1568)) = true := rfl
    simp only [clampPhase3, hn, ↓reduceIte, Comp.queries, queries_unit_compRename, Nat.zero_add]
  rw [hcl]
  have hq := qCertOK_sound (min f.M_on S.N_dh) (min f.M_on S.N_sess_tot) f.M_on
    (qcert_finish f.M_on) (by
      have h : qLoopCaps (shcrKindFinishC f.M_on) ++ [] = [f.M_on] := rfl
      rw [h]; exact ⟨le_rfl, trivial⟩)
  refine hq.trans (le_trans ?_ (qKind0_le_qFix S b))
  dsimp only [f, qPolyFin, QPoly.eval, pqCanonQKind, keyIndCoreFuels, Matrix.cons_val_zero]; omega

theorem kiShcr_resume_queries_le (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) :
    (canonKiShcrHR2 S b w hw0).resume.queries (fun _ => 1) (fun _ => 0) ≤ pqCanonQFix S b b.q_ro := by
  let f := keyIndCoreFuels S b
  rw [queries_reSampC_eq hw0 (canonKiShcrHR2 S b w hw0).resume
    (clampPhase3 (shcr1KeyKindResumeCH S b))
    rfl rfl (heq_of_eq (canonKiShcrHR2_res_eq S b hw0))]
  have hcl : (clampPhase3 (shcr1KeyKindResumeCH S b)).queries (fun _ => 1) (fun _ => 0) =
      (resume2G S f.M_on f.roCap).queries (fun _ => 1) (fun _ => 0) := by
    have hn : needsClamp (.prod (PB 32) (PB 1568)) = true := rfl
    simp only [clampPhase3, hn, ↓reduceIte, Comp.queries, queries_unit_compRename, Nat.zero_add]
    rfl
  rw [hcl]
  have hq := qCertOK_sound (min f.M_on S.N_dh) (min f.M_on S.N_sess_tot) f.M_on
    (qcert_resume S f.M_on f.roCap) (by
      rw [List.append_nil, qLoopCaps_resume2G]
      exact ⟨le_rfl, le_rfl, Nat.min_le_left _ _, Nat.min_le_left _ _, le_rfl, le_rfl, trivial⟩)
  refine hq.trans (le_trans ?_ (qKind0_le_qFix S b))
  exact qPolyOn_le_qKind0 S b

theorem dispatchKeyIndQ_queries_max {S : Setup} {R : Ty pqAtomicSig}
    (a1 : Comp pqAtomicOps pqPrimIface [.base (.fin S.N_id), shcrKindStTy, (pqKeyIndCodec S).Q] R)
    (a2 : Comp pqAtomicOps pqPrimIface [.base (.fin S.N_id), shcrKindStTy, (pqKeyIndCodec S).Q] R)
    (a3 : Comp pqAtomicOps pqPrimIface
      [.prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)), shcrKindStTy, (pqKeyIndCodec S).Q] R)
    (a4 : Comp pqAtomicOps pqPrimIface
      [.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv)) (.base (.fin S.N_opk))),
       shcrKindStTy, (pqKeyIndCodec S).Q] R)
    (a5 : Comp pqAtomicOps pqPrimIface
      [.prod (.base (.fin S.N_id))
        (.prod (.base (.fin S.N_send_opk)) (bundleT (ℓ := 0) (Pt := Empty))),
       shcrKindStTy, (pqKeyIndCodec S).Q] R)
    (a6 : Comp pqAtomicOps pqPrimIface
      [.prod (.base (.fin S.N_id))
        (.prod (.base (.fin S.N_send_no_opk)) (bundleT (ℓ := 0) (Pt := Empty))),
       shcrKindStTy, (pqKeyIndCodec S).Q] R)
    (a7 : Comp pqAtomicOps pqPrimIface
      [.prod (.base (.fin S.N_id))
        (.prod (.base (.fin S.N_recv))
          (.prod (.base (.fin S.N_opk)) (hdrT (ℓ := 0) (Pt := Empty)))),
       shcrKindStTy, (pqKeyIndCodec S).Q] R)
    (a8 : Comp pqAtomicOps pqPrimIface
      [.prod (.base (.fin S.N_id))
        (.prod (.base (.fin S.N_recv))
          (.prod (.base (.fin S.N_no_opk)) (hdrT (ℓ := 0) (Pt := Empty)))),
       shcrKindStTy, (pqKeyIndCodec S).Q] R)
    (a9 : Comp pqAtomicOps pqPrimIface [sidT (ℓ := 0) (Pt := Empty) S, shcrKindStTy, (pqKeyIndCodec S).Q] R)
    (a10 : Comp pqAtomicOps pqPrimIface [PB 192, shcrKindStTy, (pqKeyIndCodec S).Q] R)
    (a11 : Comp pqAtomicOps pqPrimIface [.unit, shcrKindStTy, (pqKeyIndCodec S).Q] R)
    (a12 : Comp pqAtomicOps pqPrimIface [sidT (ℓ := 0) (Pt := Empty) S, shcrKindStTy, (pqKeyIndCodec S).Q] R)
    (a13 : Comp pqAtomicOps pqPrimIface [PB 32, shcrKindStTy, (pqKeyIndCodec S).Q] R)
    (a14 : Comp pqAtomicOps pqPrimIface
      [.prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)), shcrKindStTy, (pqKeyIndCodec S).Q] R)
    {M : ℕ}
    (h1 : a1.queries (fun _ => 1) (fun _ => 0) ≤ M)
    (h2 : a2.queries (fun _ => 1) (fun _ => 0) ≤ M)
    (h3 : a3.queries (fun _ => 1) (fun _ => 0) ≤ M)
    (h4 : a4.queries (fun _ => 1) (fun _ => 0) ≤ M)
    (h5 : a5.queries (fun _ => 1) (fun _ => 0) ≤ M)
    (h6 : a6.queries (fun _ => 1) (fun _ => 0) ≤ M)
    (h7 : a7.queries (fun _ => 1) (fun _ => 0) ≤ M)
    (h8 : a8.queries (fun _ => 1) (fun _ => 0) ≤ M)
    (h9 : a9.queries (fun _ => 1) (fun _ => 0) ≤ M)
    (h10 : a10.queries (fun _ => 1) (fun _ => 0) ≤ M)
    (h11 : a11.queries (fun _ => 1) (fun _ => 0) ≤ M)
    (h12 : a12.queries (fun _ => 1) (fun _ => 0) ≤ M)
    (h13 : a13.queries (fun _ => 1) (fun _ => 0) ≤ M)
    (h14 : a14.queries (fun _ => 1) (fun _ => 0) ≤ M) :
    (dispatchKeyIndQ S .v1 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14).queries
      (fun _ => 1) (fun _ => 0) ≤ M := by
  unfold dispatchKeyIndQ
  simp only [Comp.queries, queries_unit_compRename, max_le_iff]
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

theorem liftLeg_queries_le (S : Setup) {A : Ty pqAtomicSig}
    {P : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (payE : Expr pqAtomicOps [A, shcrKindStTy, (pqKeyIndCodec S).Q] (embedTy P))
    (leg : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
      _root_.SignalPqxdh.LegacyCosted.pqPrimIface
      [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy, P]
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.SCS) :
    (shcrLiftLegArmK S payE leg).queries (fun _ => 1) (fun _ => 0) =
      (mapComp tlPrimKeyInd leg).queries (fun _ => 1) (fun _ => 0) := by
  unfold shcrLiftLegArmK runAt2
  simp only [Comp.queries, queries_unit_compRename, Nat.zero_add, Nat.add_zero]

private theorem queries_roShadow_zero (K : ℕ) {Γ : List (Ty pqAtomicSig)}
    (roL : Expr pqAtomicOps Γ roListAtomicTy) (tbl : Expr pqAtomicOps Γ roAvlTy) (sec : Expr pqAtomicOps Γ (PB 192)) :
    (roShadowQueryC tlPrimKeyInd K roL tbl sec).queries (fun _ => 1) (fun _ => 0) = 0 := by
  rw [roShadow_eq_bind_closed K roL tbl sec]
  simp only [Comp.queries, queries_unit_compRename]
  unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlSearchB192C
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.sampleDrKey96AtomicC
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.samplePbytes32C
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlInsertAtPathC
  rfl

theorem initArmPostKH_queries_eq (S : Setup) (M K N_s : ℕ) (opk : Bool) :
    (shcrInitArmPostKH S M K N_s opk).queries (fun _ => 1) (fun _ => 0) =
      (initArmPost2G S M K opk).queries (fun _ => 1) (fun _ => 0) := by
  unfold shcrInitArmPostKH initArmPost2G runAt2 runAt4
  simp only [Comp.queries, queries_unit_compRename, queries_roShadow_zero, Nat.zero_add, Nat.add_zero]

theorem initArmPreKH_queries_eq (S : Setup) (M K N_s : ℕ) (opk : Bool) :
    (shcrInitArmPreKH S M K N_s opk).queries (fun _ => 1) (fun _ => 0) =
      (initArmPre2G S M K opk).queries (fun _ => 1) (fun _ => 0) := by
  unfold shcrInitArmPreKH initArmPre2G runAt2
  simp only [Comp.queries, queries_unit_compRename, initArmPostKH_queries_eq, Nat.zero_add, Nat.add_zero]

theorem accArmPostKH_queries_eq (S : Setup) (M K N_o : ℕ) (opk : Bool) :
    (shcrAccArmPostKH S M K N_o opk).queries (fun _ => 1) (fun _ => 0) =
      (accArmPost2G S M K opk).queries (fun _ => 1) (fun _ => 0) := by
  unfold shcrAccArmPostKH accArmPost2G runAt2 runAt5
  simp only [Comp.queries, queries_unit_compRename, queries_roShadow_zero, Nat.zero_add, Nat.add_zero]

set_option linter.unusedSimpArgs false in
theorem roArmK_queries_zero (S : Setup) (K : ℕ) :
    (shcrRoArmK S K).queries (fun _ => 1) (fun _ => 0) = 0 := by
  have hEq : (shcrRoArmK S K).queries (fun _ => 1) (fun _ => 0) =
      (roArm2G K).queries (fun _ => 1) (fun _ => 0) := by
    unfold shcrRoArmK roArm2G; simp only [Comp.queries, queries_roShadow_zero, queries_unit_compRename]; rfl
  rw [hEq]
  have h0 := qCertOK_sound 0 0 0 (qcert_roArm2 K) (by
    have h : qLoopCaps (roArm2G K) ++ [] = [avlHeightCap K, avlHeightCap K] := rfl
    rw [h]; trivial)
  simpa [QPoly.zero, QPoly.eval] using h0

theorem kiShcr_handlePost_queries_le_kind0 (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) :
    (canonKiShcrHR2 S b w hw0).handlePost.queries (fun _ => 1) (fun _ => 0) ≤
      pqCanonQKind S b b.q_ro 0 := by
  let f := keyIndCoreFuels S b
  rw [queries_reSampC_eq hw0 (canonKiShcrHR2 S b w hw0).handlePost
    (shcr1KeyKindHandlePostCH S b)
    rfl rfl (heq_of_eq (canonKiShcrHR2_post_eq S b hw0))]
  refine le_trans ?_ (qPolyOn_le_qKind0 S b)
  let M := qPolyOn.eval (min f.M_on S.N_dh) (min f.M_on S.N_sess_tot) f.M_on
  rw [shcr1KeyKindHandlePostCH_dispatch_eq S b]
  refine dispatchKeyIndQ_queries_max (M := M) _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (by rw [liftLeg_queries_le]; exact qCertOK_sound _ _ _ (qcert_initPrin f.M_on) trivial)
    (by rw [liftLeg_queries_le]; exact qCertOK_sound _ _ _ (qcert_corrupt f.M_on) trivial)
    (by rw [liftLeg_queries_le]; exact qCertOK_sound _ _ _ (qcert_genSpk S f.M_on) trivial)
    (by rw [liftLeg_queries_le]; exact qCertOK_sound _ _ _ (qcert_genOpk f.M_on) trivial)
    (by
      rw [initArmPostKH_queries_eq]
      exact qCertOK_sound _ _ _ (qcert_initPost S f.M_on f.roCap true) (by
        rw [List.append_nil, qLoopCaps_initArmPost2G]
        exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl,
          Nat.min_le_left _ _, Nat.min_le_left _ _, le_rfl, le_rfl, trivial⟩))
    (by
      rw [initArmPostKH_queries_eq]
      exact qCertOK_sound _ _ _ (qcert_initPost S f.M_on f.roCap false) (by
        rw [List.append_nil, qLoopCaps_initArmPost2G]
        exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl,
          Nat.min_le_left _ _, Nat.min_le_left _ _, le_rfl, le_rfl, trivial⟩))
    (by
      rw [accArmPostKH_queries_eq]
      exact qCertOK_sound _ _ _ (qcert_accPost S f.M_on f.roCap true) (by
        rw [List.append_nil, qLoopCaps_accArmPost2G]
        exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, trivial⟩))
    (by
      rw [accArmPostKH_queries_eq]
      exact qCertOK_sound _ _ _ (qcert_accPost S f.M_on f.roCap false) (by
        rw [List.append_nil, qLoopCaps_accArmPost2G]
        exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, trivial⟩))
    (by rw [liftLeg_queries_le]; exact qCertOK_sound _ _ _ (qcert_test f.M_on) trivial)
    (by rw [roArmK_queries_zero]; exact Nat.zero_le _)
    (by rw [liftLeg_queries_le]; exact qCertOK_sound _ _ _ (qcert_revDh f.M_on) trivial)
    (by rw [liftLeg_queries_le]; exact qCertOK_sound _ _ _ (qcert_revSess f.M_on) trivial)
    (by rw [liftLeg_queries_le]; exact qCertOK_sound _ _ _ qcert_regKey trivial)
    (by rw [liftLeg_queries_le]; exact qCertOK_sound _ _ _ (qcert_revSpk f.M_on) trivial)

theorem kiShcr_handlePre_queries_le_kind0 (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) :
    (canonKiShcrHR2 S b w hw0).handlePre.queries (fun _ => 1) (fun _ => 0) ≤
      pqCanonQKind S b b.q_ro 0 := by
  let f := keyIndCoreFuels S b
  rw [queries_reSampC_eq hw0 (canonKiShcrHR2 S b w hw0).handlePre
    (shcr1KeyKindHandlePreCH S b)
    rfl rfl (heq_of_eq (canonKiShcrHR2_pre_eq S b hw0))]
  refine le_trans ?_ (qPolyOn_le_qKind0 S b)
  let M := qPolyOn.eval (min f.M_on S.N_dh) (min f.M_on S.N_sess_tot) f.M_on
  have hW : ∀ {A : Ty pqAtomicSig}
      (c : Comp pqAtomicOps pqPrimIface [A, shcrKindStTy, (pqKeyIndCodec S).Q]
        (.prod ((pqKeyIndCodec S).R) shcrKindStTy)),
      (wrapPreInl c).queries (fun _ => 1) (fun _ => 0) =
        c.queries (fun _ => 1) (fun _ => 0) := fun _ => by simp [wrapPreInl, Comp.queries]
  rw [shcr1KeyKindHandlePreCH_dispatch_eq S b]
  refine dispatchKeyIndQ_queries_max (M := M) _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (by rw [hW, liftLeg_queries_le]; exact qCertOK_sound _ _ _ (qcert_initPrin f.M_on) trivial)
    (by rw [hW, liftLeg_queries_le]; exact qCertOK_sound _ _ _ (qcert_corrupt f.M_on) trivial)
    (by rw [hW, liftLeg_queries_le]; exact qCertOK_sound _ _ _ (qcert_genSpk S f.M_on) trivial)
    (by rw [hW, liftLeg_queries_le]; exact qCertOK_sound _ _ _ (qcert_genOpk f.M_on) trivial)
    (by
      rw [initArmPreKH_queries_eq]
      exact qCertOK_sound _ _ _ (qcert_initPre S f.M_on f.roCap true) (by
        rw [List.append_nil, qLoopCaps_initArmPre2G]
        exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl,
          le_rfl, le_rfl, Nat.min_le_left _ _, Nat.min_le_left _ _, le_rfl, le_rfl, trivial⟩))
    (by
      rw [initArmPreKH_queries_eq]
      exact qCertOK_sound _ _ _ (qcert_initPre S f.M_on f.roCap false) (by
        rw [List.append_nil, qLoopCaps_initArmPre2G]
        exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl,
          le_rfl, le_rfl, Nat.min_le_left _ _, Nat.min_le_left _ _, le_rfl, le_rfl, trivial⟩))
    (by
      rw [hW, accArmPostKH_queries_eq]
      exact qCertOK_sound _ _ _ (qcert_accPost S f.M_on f.roCap true) (by
        rw [List.append_nil, qLoopCaps_accArmPost2G]
        exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, trivial⟩))
    (by
      rw [hW, accArmPostKH_queries_eq]
      exact qCertOK_sound _ _ _ (qcert_accPost S f.M_on f.roCap false) (by
        rw [List.append_nil, qLoopCaps_accArmPost2G]
        exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, trivial⟩))
    (by rw [hW, liftLeg_queries_le]; exact qCertOK_sound _ _ _ (qcert_test f.M_on) trivial)
    (by rw [hW, roArmK_queries_zero]; exact Nat.zero_le _)
    (by rw [hW, liftLeg_queries_le]; exact qCertOK_sound _ _ _ (qcert_revDh f.M_on) trivial)
    (by rw [hW, liftLeg_queries_le]; exact qCertOK_sound _ _ _ (qcert_revSess f.M_on) trivial)
    (by rw [hW, liftLeg_queries_le]; exact qCertOK_sound _ _ _ qcert_regKey trivial)
    (by rw [hW, liftLeg_queries_le]; exact qCertOK_sound _ _ _ (qcert_revSpk f.M_on) trivial)

private theorem reSampC_compRename_raw {w : ℕ} (hw0 : 0 < w)
    {Δ₁ Δ₂ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ξ : ∀ {a}, Var Δ₁ a → Var Δ₂ a) (d : Comp pqAtomicOps pqAuthPrimIface Δ₁ t) :
    reSampC (pqBaseSampFn w hw0) (compRename ξ d) =
      compRename ξ (reSampC (pqBaseSampFn w hw0) d) := by
  induction d generalizing Δ₂ with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind a b iha ihb => simp only [compRename, reSampC, iha ξ, ihb (liftRen ξ)]
  | ite _ a b iha ihb => simp only [compRename, reSampC, iha ξ, ihb ξ]
  | caseOpt _ a b iha ihb =>
      simp only [compRename, reSampC, iha ξ, ihb (liftRen ξ)]
  | caseSum _ a b iha ihb =>
      simp only [compRename, reSampC, iha (liftRen ξ), ihb (liftRen ξ)]
  | foldM _ _ _ b ih => simp only [compRename, reSampC, ih (liftRen (liftRen ξ))]
  | iter _ _ b ih | mapM _ _ b ih | findM _ _ b ih | anyM _ _ b ih | consumeFirstM _ _ b _ ih =>
      simp only [compRename, reSampC, ih (liftRen ξ)]

theorem reSampC_compRename {w : ℕ} (hw0 : 0 < w)
    {Δ₁ Δ₂ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ξ : ∀ {a}, Var Δ₁ a → Var Δ₂ a) (c : Comp pqAtomicOps pqPrimIface Δ₁ t) :
    reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (pqPrimToAuthC (compRename ξ c))) =
      compRename ξ (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (pqPrimToAuthC c))) := by
  rw [pqPrimToAuthC_compRename, ← canonX_eq_canonAuthPrimC, ← canonX_eq_canonAuthPrimC,
      canonX_compRename]
  exact reSampC_compRename_raw hw0 ξ (canonX (pqPrimToAuthC c))

private theorem wireEval_reSampC_caseSum_inl {w : ℕ} (hw0 : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {A B R : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ (.sum A B)) (l : Comp pqAtomicOps pqPrimIface (A :: Γ) R)
    (r : Comp pqAtomicOps pqPrimIface (B :: Γ) R) (ρ : Env Γ) {a : A.denote}
    (he : e.eval ρ = .inl a) :
    wireEval (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (pqPrimToAuthC (.caseSum e l r)))) ρ =
      wireEval (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (pqPrimToAuthC l))) (.cons a ρ) := by
  dsimp only [pqPrimToAuthC, canonAuthPrimC, mapQueryComp, reSampC, wireEval]; rw [he]

private theorem wireEval_reSampC_caseSum_inr {w : ℕ} (hw0 : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {A B R : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ (.sum A B)) (l : Comp pqAtomicOps pqPrimIface (A :: Γ) R)
    (r : Comp pqAtomicOps pqPrimIface (B :: Γ) R) (ρ : Env Γ) {b : B.denote}
    (he : e.eval ρ = .inr b) :
    wireEval (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (pqPrimToAuthC (.caseSum e l r)))) ρ =
      wireEval (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (pqPrimToAuthC r))) (.cons b ρ) := by
  dsimp only [pqPrimToAuthC, canonAuthPrimC, mapQueryComp, reSampC, wireEval]; rw [he]

private theorem wk1_reSampC_wireEval {w : ℕ} (hw0 : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {A B R : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrimIface (A :: Γ) R) (a : A.denote) (b : B.denote) (ρ : Env Γ) :
    wireEval (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (pqPrimToAuthC (compRename wkRen1 c))))
      (.cons a (.cons b ρ)) =
    wireEval (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (pqPrimToAuthC c)))
      (.cons a ρ) := by
  rw [reSampC_compRename hw0]
  exact wireEval_rename _ _ (.cons a ρ) (.cons a (.cons b ρ))
    (fun | .zero => rfl | .succ _ => rfl)

private theorem wireEval_roQuery_pre_eq (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    (s : shcrKindStTy.denote) (sec : Bytes) :
    wireEval (reSampC (pqBaseSampFn w hw0)
      (canonAuthPrimC tightWidths (pqPrimToAuthC (shcr1KeyKindHandlePreCH S b))))
      (.cons s (.cons ((pqKeyIndCodec S).qenc (.roQuery sec)) .nil)) =
    wireEval (reSampC (pqBaseSampFn w hw0)
      (canonAuthPrimC tightWidths (pqPrimToAuthC (wrapPreInl (shcrRoArmK S (keyIndCoreFuels S b).roCap)))))
      (.cons sec (.cons s (.cons ((pqKeyIndCodec S).qenc (.roQuery sec)) .nil))) := by
  rw [shcr1KeyKindHandlePreCH_dispatch_eq S b]
  unfold dispatchKeyIndQ
  dsimp only
  rw [wireEval_reSampC_caseSum_inr hw0 .v1 _ _ _ rfl]
  iterate 8 rw [wireEval_reSampC_caseSum_inr hw0 .v0 _ _ _ rfl]
  rw [wireEval_reSampC_caseSum_inl hw0 .v0 _ _ _ rfl]
  iterate 9 rw [wk1_reSampC_wireEval hw0]

private theorem wireEval_roQuery_post_eq (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    (s : shcrKindStTy.denote) (sec : Bytes) :
    wireEval (reSampC (pqBaseSampFn w hw0)
      (canonAuthPrimC tightWidths (pqPrimToAuthC (shcr1KeyKindHandlePostCH S b))))
      (.cons s (.cons ((pqKeyIndCodec S).qenc (.roQuery sec)) .nil)) =
    wireEval (reSampC (pqBaseSampFn w hw0)
      (canonAuthPrimC tightWidths (pqPrimToAuthC (shcrRoArmK S (keyIndCoreFuels S b).roCap))))
      (.cons sec (.cons s (.cons ((pqKeyIndCodec S).qenc (.roQuery sec)) .nil))) := by
  rw [shcr1KeyKindHandlePostCH_dispatch_eq S b]
  unfold dispatchKeyIndQ
  dsimp only
  rw [wireEval_reSampC_caseSum_inr hw0 .v1 _ _ _ rfl]
  iterate 8 rw [wireEval_reSampC_caseSum_inr hw0 .v0 _ _ _ rfl]
  rw [wireEval_reSampC_caseSum_inl hw0 .v0 _ _ _ rfl]
  iterate 9 rw [wk1_reSampC_wireEval hw0]

private theorem guardedQueries_wireEval_eq {w : ℕ} (hw0 : 0 < w)
    (A : AnsPred (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)))
    (Q_dom : ∀ g : AuthPTag, (pqAuthPrimIface.dom g).denote → Prop) (Q : ℕ)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {c₁ c₂ : Comp pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) Γ t}
    (hc : c₁ = c₂) (ρ : Env Γ)
    {oa₃ : OracleComp (unifSpec + wireSpec (reSampI pqAuthPrimIface (pqBaseSampFn w hw0))) t.denote}
    (hoa : wireEval c₂ ρ = oa₃)
    (hg : GuardedQueriesWithin (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) A Q_dom (fun _ => 1) Q oa₃) :
    GuardedQueriesWithin (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) A Q_dom (fun _ => 1) Q
      (wireEval c₁ ρ) := by
  cases hc; cases hoa; exact hg

theorem kiShcr_handle_kind1_guardedQueries {S : Setup} {b : QueryBudget} {w : ℕ}
    (hw0 : 0 < w) (A : AnsPred (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)))
    (Q_dom : ∀ g : AuthPTag, (pqAuthPrimIface.dom g).denote → Prop)
    (s : shcrKindStTy.denote) {t : KeyIndQuery S} (hk : (keyIndGame S).kind t = 1) :
    GuardedQueriesWithin (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) A Q_dom (fun _ => 1)
      (pqCanonQKind S b b.q_ro 1)
      (wireEval (canonKiShcrHR2 S b w hw0).handlePre
        (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))) ∧
    GuardedQueriesWithin (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) A Q_dom (fun _ => 1)
      (pqCanonQKind S b b.q_ro 1)
      (wireEval (canonKiShcrHR2 S b w hw0).handlePost
        (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))) := by
  cases t with
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | initiateOPK _ _ _
  | initiateNoOPK _ _ _ | acceptOPK _ _ _ _ | acceptNoOPK _ _ _ _ | testSession _
  | revealDhSecrets | revealSessionKey _ | registerKey _ | revealSpkSk _ _ =>
      cases hk
  | roQuery sec =>
    refine ⟨guardedQueries_wireEval_eq hw0 A Q_dom (pqCanonQKind S b b.q_ro 1)
        (canonKiShcrHR2_pre_eq S b hw0)
        (.cons s (.cons ((pqKeyIndCodec S).qenc (.roQuery sec)) .nil))
        (wireEval_roQuery_pre_eq S b hw0 s sec) ?_,
      guardedQueries_wireEval_eq hw0 A Q_dom (pqCanonQKind S b b.q_ro 1)
        (canonKiShcrHR2_post_eq S b hw0)
        (.cons s (.cons ((pqKeyIndCodec S).qenc (.roQuery sec)) .nil))
        (wireEval_roQuery_post_eq S b hw0 s sec) ?_⟩
    · refine guardedQueriesWithin_of_queries_zero A Q_dom _ _ _ ?_
      rw [queries_unit_reSampC hw0, queries_unit_canonAuthPrimC, queries_unit_pqPrimToAuthC]
      simp [wrapPreInl, Comp.queries, roArmK_queries_zero]
    · refine guardedQueriesWithin_of_queries_zero A Q_dom _ _ _ ?_
      rw [queries_unit_reSampC hw0, queries_unit_canonAuthPrimC, queries_unit_pqPrimToAuthC]
      exact roArmK_queries_zero S (keyIndCoreFuels S b).roCap

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrArms
