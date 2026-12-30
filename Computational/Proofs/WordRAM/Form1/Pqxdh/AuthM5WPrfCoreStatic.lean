/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfDefs  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfCore  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeArms  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn  -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendHCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotHCost
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.NatRangeCut
import Computational.Proofs.WordRAM.Compile.PqMFAuthM5Base
import Computational.Proofs.WordRAM.Compile.PqMFNodesKeyInd
import Computational.Proofs.WordRAM.Compile.PqMFTightAuth
import Computational.Proofs.WordRAM.Compile.PqMFTightAuthCodec
import Computational.Proofs.WordRAM.Compile.PqQueriesInAuthPrf
import Computational.Proofs.WordRAM.Compile.PqSampR
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthC3aRes
import Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscRen
import Computational.Proofs.WordRAM.Form1.Pqxdh.Desc
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimePrim
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqFastEvalHooks
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqFastEvalLegBase
import Computational.Proofs.WordRAM.Native.PqQuerySer

/-!
# Static Obligations, Tight `costAtS`, Offline Guards, & `mk` Query Caps (`AuthM5WPrfCoreStatic`)

Untrusted, proof-side only (`Computational/Proofs/WordRAM/Form1/Pqxdh/`, `std3` axioms only).
Discharges all static (`M5PrfStaticPack`) and `mk` query-cap obligations for the 4 Audit-M5 PRF
arms (`ckSend`, `ckRecv`, `mkSend`, `mkRecv`):
- `m5CkSendStatic`, `m5CkRecvStatic`, `m5MkSendStatic`, `m5MkRecvStatic`
- `m5MkSend_wireRedR_queryCaps`, `m5MkRecv_wireRedR_queryCaps`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfCoreStatic

open OracleComp (IsQueryBoundP isQueryBoundP_pure)
open _root_.MainSecurity (BitCodec)
open _root_.ReductionDsl (AtomicPureOp Comp CostedReduction Env Expr Iface PB Ty Var
  pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery QueryBudget Setup authMaxMsgLen authMaxWireLen authSpec
  isAuthRecvQuery primQueryBudget)
open _root_.SignalPqxdh.Costed (AuthPTag authCodec authQenc msgKeyPrfOracle pqAuthPrimIface
  pqPrfMkIface)
open _root_.SignalPqxdh.LegacyCosted (B pqPrimIface pqSig pqxdhOps)
open _root_.SignalPqxdh.Security (authChalIfacePrimQueryWeight authKindCounts authQueryKind
  samplerZeroQueryWeight)
open _root_.SignalPqxdh.Security.RAM (authGame)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (Ext PT aNone asHasWonAuth asPrincipals asRoCache
  asRootRoCache asSecb asUsedSendSessions authRespTy authStateTy bindV boolOr buildSecretsE
  bytesBeq bytesLen caseOptV checkBundleProvenanceExactHC checkBundleSpkHonIdealHC eAny eCaseOpt
  eFind encEC encKEM findHonestHC hkdfRoC idealAuthSessionTy idealShadowTy isSomeE koskBundleOkHC letV liftPrimComp
  natEq peCorrupted peSecIKA0 pkbIkB pkbOpkB? pkbPqspkB pkbPqspkSig pkbSpkB pkbSpkSig
  preKeyBundleTy queryDeriveMk queryPrim recvFinishTagTy recvQTy resolveSigPkHC rootRoC samplePrim sendQTy
  sessionIdTy sidEq v)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp (letC)
open Computational.Proofs.SignalPqxdh.AtomicLift (AtomicIface TagLift aiAuthPrim aiPrfMk
  compRename compRename_queries embedCtx embedTy exprRename liftRen
  mapComp mapComp_queries_le mapExpr tlAuthPrim tlPrfMk)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  aNoneAtomicE authQueryAtomicTy authRecvQAtomicTy authRespAtomicTy authSendQAtomicTy dispatchAuthQ
  roBothAvlTy syncRoBothC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase
  (syncRoBothC_queries_zero)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (RSM5
  authM5StateTy evalRecvScheduleG3_7KC finishAuthM5RecvKC liftM5Comp1 liftM5PrimChal1 m5Base
  m5CorruptB m5GenOpkB m5GenSpkB m5InitPrin1KeyB m5RecvSchedResTy m5RegisterB m5RoCacheE
  m5RootRoCacheE m5Upd pmrHstDec pmrMatched? pmrSameEph pmrTag pmsCk1_0 pmsIsIdeal
  preparedM5RecvTy preparedM5SendTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH
  (prepareAuthM5RecvHC prepareAuthM5SendHC shA)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend
  (ckSendArm_roQuery ckSendArm_roRootQuery evalRecvScheduleMkChalKC evalTypeAMkChalKC
   evalTypeARecvMkChalKC mkAtomMstE mkSendArm_roQuery mkSendArm_roRootQuery mkSendBaseArmC
   mkSendShadowStTy mkSendStTy mkStCount mkStIdx mkStMk mkStMst mkStSecb mkStSlots
   sampleMkSendChalKC slotOfSidTy syncMkSendShadowRespC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendH
  (ckSendArm_recvH ckSendArm_sendH ckSendKindHandleCH finishPreparedSendMkChalHC
   mkSendArm_recvH mkSendArm_sendH mkSendKindFinishCH mkSendKindHandleCH mkSendKindInitCH
   mkSendLegRecvHC mkSendLegSendHC mkSendShadowStHTy prfCkSend1KeyKindProgH
   prfMkSend1KeyKindProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendHCost
  (prfMkSend1KeyKindProgH_q_prim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlot
  (evalSlotTargetForgedChalKC slotHaltedAtomE slotRoArmC slotRoRootArmC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotH
  (ckRecvArm_recvH ckRecvArm_sendH m5SlotRecvChalClosedHC m5SlotRecvChalHC m5SlotSendClosedHC
   m5SlotSendHC m5SlotShadowStHTy mkRecvArm_recvH mkRecvArm_sendH prfCkRecv1KeyKindProgH
   prfCkRecvKindHandleCH prfMkRecv1KeyKindProgH prfMkRecvKindFinishCH prfMkRecvKindHandleCH
   prfMkRecvKindInitCH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotHCost
  (prfMkRecv1KeyKindProgH_q_prim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shPostRen
  shPreRen shadowArmC shadowBindC shadowFstC shadowInitC)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes)
open Computational.Proofs.WordRAM.Compile.CompCompile (compReq)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim (GuardedQueriesWithin)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (wireEval_rename)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Compile.PqMFAuthM5Base (qin_liftM5Comp1 qin_roM5ShadowArmC
  qin_roRootM5ShadowArmC qin_shadowArmC qin_shadowBindC)
open Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfDefs
  (canonM5CkRecvR canonM5CkSendR canonM5MkRecvR canonM5MkSendR m5CkRecvSplitNums m5CkRecvSplitOK
   m5CkSendSplitNums m5CkSendSplitOK m5MkRecvSplitNums m5MkRecvSplitOK m5MkSendSplitNums
   m5MkSendSplitOK prfCkRecv1KeyKindProgH_splitCert prfCkSend1KeyKindProgH_splitCert
   prfMkRecv1KeyKindProgH_splitCert prfMkSend1KeyKindProgH_splitCert)
open Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfStatsSend
  (ckSendH_finish_nb ckSendH_finish_pb ckSendH_handle_nb ckSendH_handle_pb ckSendH_inRange
   ckSendH_init_nb ckSendH_init_pb compQueriesB mkSendH_finish_nb mkSendH_finish_pb
   mkSendH_handle_nb mkSendH_handle_pb mkSendH_inRange mkSendH_init_nb mkSendH_init_pb
   queriesIn_of_compQueriesB)
open Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfStatsSlot
  (ckRecvH_finish_nb ckRecvH_finish_pb ckRecvH_handle_nb ckRecvH_handle_pb ckRecvH_inRange
   ckRecvH_init_nb ckRecvH_init_pb mkRecvH_finish_nb mkRecvH_finish_pb mkRecvH_handle_nb
   mkRecvH_handle_pb mkRecvH_init_nb mkRecvH_init_pb)
open Computational.Proofs.WordRAM.Compile.PqMFNodesKeyInd (compNB compNodes_le_of_nb)
open Computational.Proofs.WordRAM.Compile.PqMFTightAuth (authPhaseB authPhaseB_clampPhase1
  canonAuthPrimC_stats canonPrfMkC_stats compNB_clampPhase1 compNodes_reSampC of_authPhaseB)
open Computational.Proofs.WordRAM.Compile.PqMFTightAuthCodec (compReq_asmExtCodeC_le_7_nodes)
open Computational.Proofs.WordRAM.Compile.PqQueriesInAuthPrf (qin_dispatchAuthQ)
open Computational.Proofs.WordRAM.Compile.PqQueriesInLift (qin_compRename)
open Computational.Proofs.WordRAM.Compile.PqSampR (pqSampR)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn cost_reSampC queries_reSampC reSampC
  reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Simulation (wireHandlerImpl wireRed wireRedR)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthC3aRes (QueriesLeave mk_prim_queryBound_of_prog
  wireEval_weighted_queryBound wirePred)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfCore (AuCkShortDom M5PrfStaticPack
  ckFlavor ge6_of_ge64 mkFlavor pos64)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkIntRes (AuMkShortDom
  guardedQueriesWithin_of_queries_zero)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscRen (cost_widenPBE_overhead
  pureEval?_canonAuthPTagQuery reSampC_compRename_gen widenAeadDom_exprRename
  widenDmkDom_exprRename widenPBEOverhead widenPBE_exprRename widenSigDom_exprRename
  widenSpqrRecvDom_exprRename)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthPTagInRange PrfMkTagInRange
  canonAuthPTagQuery canonAuthPrimC canonAuthPrimR canonPrfMkC canonPrfMkC_queries canonPrfMkQuery
  canonPrfMkR canonSaltE fit32VarE mapQueryComp mapQueryRed pqPrfMkWireSecW querySerReSamp
  tightWidths zero32E)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Desc (compQueries)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeArms (authPTagInRangeB compQPred
  compQPred_compRename mapQueryComp_eq_self_of_noQueriesB prfMkTagInRangeB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimePrim (canonMkReSamp_queries_unit
  canonPrimReSamp_queries_unit)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampIn1 clampPhase1 clampTypeCost
  cost_clampPhase1_le redQueriesIn_clampIn1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (auPTagHmExactB canonAuPrimC_cost_le
  costAtS_reSampC cost_canonAuthPTagQuery_hm55 mapQueryComp_costAtS_le_mul mapQueryComp_cost_le_mul)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqFastEvalBase (FEnv LShp bAnd fEnvGet fWorkAdd
  fWorkJoin lBot lJoinF lOfR optB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqFastEvalHooks (fAuthPrimQryDom fMkPrimQryDom
  fMkPrimQryShort fMkQryDom fMkQryHon fMkQryShort fPrimQryHon ptagToAuth)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqFastEvalLegBase (compLitsLeBPq_liftPrim
  compLoopCapsPq_eq_acc_aux compLoopCapsPq_liftPrim compQPredFast compQPredFast_liftPrim
  compQPred_eq_fast compQPred_mapComp_fast compQPred_mapSamp' evalLegCompFast
  evalLegCompFast_liftPrimComp evalLegExprFast legSmpEval queriesIn_of_compQPredFast)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthPrimCapG auPrfMkCapG
  pqECNatAuthPrimG pqECNatPrfMkG pqECNatReSampG queryRG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded AuthAdvOK
  UnboundedAuthSide mkChalPreds)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (PqIfaceAnsBridge)
open Computational.Proofs.WordRAM.Native.PqQuerySer (PqIfaceQuerySer pqAuthPrimQuerySer
  pqPrfMkQuerySer)

/-! ## §1. Static `compReq ≤ 2000000` & Fixed-Phase Cost (`hp_fix_le`) -/

private theorem red_compReq_le {w Li Si Qi Ni Lh Sh Qh Nh Lf Sf Qf Nf : ℕ}
    (hw : 64 ≤ w) (hw0 : 0 < w) {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (f : SampFn I) (hI : (reSampI I f).smp = pqSampR w hw0)
    {ιW : Type} {W : OracleSpec.{0, 0} ιW} [BitCodec W.Domain]
    [BitCodec ((q : W.Domain) × W.Range q)] {B : PqIfaceAnsBridge I W}
    (Sr : PqIfaceQuerySer B w) (capG : I.Tag → ℕ)
    (fQ : ∀ {Γ t}, Comp pqAtomicOps I Γ t → Comp pqAtomicOps I Γ t)
    (hNodes : ∀ {Γ t} (c : Comp pqAtomicOps I Γ t), compNodes (fQ c) ≤ compNodes c + 25 * compQueries c)
    {Γi Γh Γf ti th tf}
    (cI : Comp pqAtomicOps I Γi ti) (cH : Comp pqAtomicOps I Γh th) (cF : Comp pqAtomicOps I Γf tf)
    (hPi : authPhaseB Li Si Qi cI = true) (hNi : compNB Ni cI = true) (hBi : 7 * (Ni + 25 * Qi) ≤ 2000000)
    (hPh : authPhaseB Lh Sh Qh cH = true) (hNh : compNB Nh cH = true) (hBh : 7 * (Nh + 25 * Qh) ≤ 2000000)
    (hPf : authPhaseB Lf Sf Qf cF = true) (hNf : compNB Nf cF = true) (hBf : 7 * (Nf + 25 * Qf) ≤ 2000000) :
    let EC := pqECNatReSampG w hw0 f hI Sr capG
    compReq (pqAuthEMF w) EC (reSampC f (fQ cI)) ≤ 2000000 ∧
    compReq (pqAuthEMF w) EC (reSampC f (fQ cH)) ≤ 2000000 ∧
    compReq (pqAuthEMF w) EC (reSampC f (fQ cF)) ≤ 2000000 := by
  have hP : ∀ {L0 S0 Q0 N0 : ℕ} {Γ t} (c0 : Comp pqAtomicOps I Γ t),
      authPhaseB L0 S0 Q0 c0 = true → compNB N0 c0 = true → 7 * (N0 + 25 * Q0) ≤ 2000000 →
      compReq (pqAuthEMF w) (pqECNatReSampG w hw0 f hI Sr capG) (reSampC f (fQ c0)) ≤ 2000000 := by
    intro L0 S0 Q0 N0 Γ t c0 hPB hNB hBound
    have pQ := (of_authPhaseB hPB).2.2
    have mN := compNodes_le_of_nb hNB
    have hN := hNodes c0
    have cR := compReq_asmExtCodeC_le_7_nodes (I := I) hw hw0 f hI _
      (queryRG (querySerReSamp Sr f) hw0 capG) (reSampC f (fQ c0))
    rw [compNodes_reSampC] at cR
    have hmul := Nat.mul_le_mul_left 25 pQ
    dsimp only [pqECNatReSampG]
    omega
  exact ⟨hP cI hPi hNi hBi, hP cH hPh hNh hBh, hP cF hPf hNf hBf⟩

private theorem ck_compReq_le {S : Setup} {w : ℕ} (hw : 64 ≤ w)
    {Li Si Qi Ni Lh Sh Qh Nh Lf Sf Qf Nf : ℕ}
    (R : CostedReduction pqAtomicOps pqAuthPrimIface (authSpec S) (authCodec S)
      (.prod (PB 32) (PB 32)) .unit .bool .bool)
    (hPi : authPhaseB Li Si Qi R.init = true) (hNi : compNB Ni R.init = true)
    (hBi : 7 * (Ni + 25 + 25 * Qi) ≤ 2000000)
    (hPh : authPhaseB Lh Sh Qh R.handle = true) (hNh : compNB Nh R.handle = true)
    (hBh : 7 * (Nh + 25 * Qh) ≤ 2000000)
    (hPf : authPhaseB Lf Sf Qf R.finish = true) (hNf : compNB Nf R.finish = true)
    (hBf : 7 * (Nf + 25 * Qf) ≤ 2000000) :
    let hw0 := pos64 hw
    let EC := pqECNatAuthPrimG w hw0 authAnsCap
    let Rc := reSampR (pqBaseSampFn w hw0) (canonAuthPrimR tightWidths (clampIn1 R))
    compReq (pqAuthEMF w) EC Rc.init ≤ 2000000 ∧
    compReq (pqAuthEMF w) EC Rc.handle ≤ 2000000 ∧
    compReq (pqAuthEMF w) EC Rc.finish ≤ 2000000 :=
  red_compReq_le (I := pqAuthPrimIface) hw (pos64 hw) (pqBaseSampFn w (pos64 hw)) rfl
    (pqAuthPrimQuerySer (pos64 hw)) (auAuthPrimCapG authAnsCap) (canonAuthPrimC tightWidths)
    (fun c => (canonAuthPrimC_stats tightWidths c).2.2.2.1) (clampPhase1 R.init) R.handle R.finish
    (authPhaseB_clampPhase1 hPi) (compNB_clampPhase1 hNi) (by
      change 7 * (Ni + 7 + 2 + 25 * Qi) ≤ 2000000
      omega)
    hPh hNh hBh hPf hNf hBf

private theorem mk_compReq_le {S : Setup} {w : ℕ} (hw : 64 ≤ w)
    {Li Si Qi Ni Lh Sh Qh Nh Lf Sf Qf Nf : ℕ}
    (R : CostedReduction pqAtomicOps pqPrfMkIface (authSpec S) (authCodec S)
      .unit .unit .bool .bool)
    (hPi : authPhaseB Li Si Qi R.init = true) (hNi : compNB Ni R.init = true)
    (hBi : 7 * (Ni + 25 * Qi) ≤ 2000000)
    (hPh : authPhaseB Lh Sh Qh R.handle = true) (hNh : compNB Nh R.handle = true)
    (hBh : 7 * (Nh + 25 * Qh) ≤ 2000000)
    (hPf : authPhaseB Lf Sf Qf R.finish = true) (hNf : compNB Nf R.finish = true)
    (hBf : 7 * (Nf + 25 * Qf) ≤ 2000000) :
    let hw0 := pos64 hw
    let EC := pqECNatPrfMkG w (ge6_of_ge64 hw) authAnsCap
    let Rc := reSampR (pqBaseSampFn w hw0) (canonPrfMkR tightWidths R)
    compReq (pqAuthEMF w) EC Rc.init ≤ 2000000 ∧
    compReq (pqAuthEMF w) EC Rc.handle ≤ 2000000 ∧
    compReq (pqAuthEMF w) EC Rc.finish ≤ 2000000 :=
  red_compReq_le (I := pqPrfMkIface) hw (pos64 hw) (pqBaseSampFn w (pos64 hw)) rfl
    (pqPrfMkQuerySer (ge6_of_ge64 hw)) (auPrfMkCapG authAnsCap) (canonPrfMkC tightWidths)
    (fun c => (canonPrfMkC_stats tightWidths c).2.2.2.1) R.init R.handle R.finish
    hPi hNi hBi hPh hNh hBh hPf hNf hBf

private theorem ck_hp_fix_le_of {S : Setup} {w cFix : ℕ} (hw : 0 < w)
    (R : CostedReduction pqAtomicOps pqAuthPrimIface (authSpec S) (authCodec S)
      (.prod (PB 32) (PB 32)) .unit .bool .bool)
    (hT : RedQueriesIn (AuthPTagInRange tightWidths) R)
    (hFix : R.init.cost + R.finish.cost ≤ cFix) :
    let Rc := reSampR (pqBaseSampFn w hw) (canonAuthPrimR tightWidths (clampIn1 R))
    35 * (Rc.init.cost + Rc.finish.cost) ≤ 10850 * cFix + 200000000 := by
  have hTc := redQueriesIn_clampIn1 _ _ hT
  have hi0 := cost_clampPhase1_le R.init
  have hct : clampTypeCost (.prod (PB 32) (PB 32)) ≤ 10000 := by decide
  dsimp only [reSampR]
  rw [cost_reSampC, cost_reSampC]
  have hi := canonAuPrimC_cost_le _ hTc.init
  have hf := canonAuPrimC_cost_le _ hT.finish
  dsimp only [canonAuthPrimR, mapQueryRed, canonAuthPrimC, clampIn1] at hi hf ⊢
  omega

private def mkExactTagB : pqPrfMkIface.Tag → Bool
  | .inl t => auPTagHmExactB t
  | .inr s => decide (s.val = 32)

private abbrev CkExactTag (t : AuthPTag) : Prop := auPTagHmExactB t = true
private abbrev MkExactTag (g : pqPrfMkIface.Tag) : Prop := mkExactTagB g = true

private theorem cost_canonPrfMkQuery_hm55 {Γ : List (Ty pqAtomicSig)}
    (g : pqPrfMkIface.Tag) (hg : MkExactTag g) (e : Expr pqAtomicOps Γ (pqPrfMkIface.dom g)) :
    (canonPrfMkQuery tightWidths g e).cost ≤ 55 * (Comp.query g e).cost := by
  rcases g with t0 | s
  · exact cost_canonAuthPTagQuery_hm55
      (fun t' e' => Comp.query (I := pqPrfMkIface) (Sum.inl t') e') (fun _ _ => rfl) t0 hg e
  · let s' : ℕ+ := s
    have hs : s'.val = 32 := of_decide_eq_true hg
    have hs32 : (s' + (32 : ℕ+)).val = s'.val + 32 := rfl
    dsimp only [canonPrfMkQuery, Comp.cost, msgKeyPrfOracle] at e ⊢
    have h32 : (32 : ℕ+).val = 32 := rfl
    have hMk : tightWidths.prfMk.val = 32 := rfl
    have h1 := cost_widenPBE_overhead (32 : ℕ+) tightWidths.prfMk (zero32E (Γ := Γ))
    have h2 := cost_widenPBE_overhead (32 : ℕ+) tightWidths.prfMk (fit32VarE s' (Γ := Γ))
    have hW0 : widenPBEOverhead (32 : ℕ+) tightWidths.prfMk = 0 := rfl
    rw [hW0, Nat.add_zero] at h1 h2
    have hz0 : (zero32E (Γ := Γ)).cost ≤ 70 := by
      simp only [zero32E, Expr.cost, AtomicPureOp.cost, List.length_replicate, h32]
      omega
    have hf0 : (fit32VarE s' (Γ := Γ)).cost ≤ 2 * s'.val + 170 := by
      simp only [fit32VarE, zero32E, Expr.cost, AtomicPureOp.cost,
        List.length_replicate, h32, hs32]
      omega
    dsimp only [s'] at hs h2 hf0
    clear hs32 s'
    unfold canonSaltE
    simp only [Expr.cost]
    omega

private theorem canonAuMkC_exact_cost_le {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrfMkIface Γ t) (hc : QueriesIn MkExactTag c) :
    (canonPrfMkC tightWidths c).cost ≤ 55 * c.cost := by
  simpa [canonPrfMkC] using mapQueryComp_cost_le_mul (K := 55) (by decide)
    (fun g e => canonPrfMkQuery tightWidths g e)
    (fun g hg e => cost_canonPrfMkQuery_hm55 g hg e) c hc

private theorem qin_exact_mk {Γ t} {c : Comp pqAtomicOps pqPrfMkIface Γ t}
    (h : compQueriesB mkExactTagB c = true) : QueriesIn MkExactTag c :=
  queriesIn_of_compQueriesB mkExactTagB (fun _ h => h) c h

private theorem mk_hp_fix_le_of {S : Setup} {w cFix : ℕ} (hw : 0 < w)
    (R : CostedReduction pqAtomicOps pqPrfMkIface (authSpec S) (authCodec S) .unit .unit .bool .bool)
    (hiQ : QueriesIn MkExactTag R.init) (hfQ : QueriesIn MkExactTag R.finish)
    (hFix : R.init.cost + R.finish.cost ≤ cFix) :
    let Rc := reSampR (pqBaseSampFn w hw) (canonPrfMkR tightWidths R)
    35 * (Rc.init.cost + Rc.finish.cost) ≤ 10850 * cFix + 200000000 := by
  dsimp only [reSampR]
  rw [cost_reSampC, cost_reSampC]
  have hi := canonAuMkC_exact_cost_le _ hiQ
  have hf := canonAuMkC_exact_cost_le _ hfQ
  dsimp only [canonPrfMkR, mapQueryRed, canonPrfMkC] at hi hf ⊢
  omega

/-! ## §2. Tight Per-Kind `costAtS` (`1925 * cOn` Online & `35 * cOff` Offline) & Offline Guards -/

section FastQueryRec

private abbrev primI0 := pqPrimIface
private abbrev mkI0 := _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface

private noncomputable abbrev compQPredRec {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T)
    (P : I.Tag → Bool) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I Γ t) : Bool :=
  compQPredFast I P c

private noncomputable abbrev legCompQPredRec {ι : Type} {T : OracleSpec ι}
    (I : Iface pqSig T) (P : I.Tag → Bool)
    {Γ : List PT} {t : PT} (c : Comp pqxdhOps I Γ t) : Bool :=
  compQPredFast I P c

private noncomputable def legPrimTagPred (P : pqAuthPrimIface.Tag → Bool) (t : primI0.Tag) : Bool :=
  P (ptagToAuth t)

private noncomputable def legMkTagPred (P : pqPrfMkIface.Tag → Bool) : mkI0.Tag → Bool
  | .inl t => legPrimTagPred (fun g => P (.inl g)) t
  | .inr s => P (.inr s)

private theorem compQPredRec_mapComp_tlAuthPrim (P : pqAuthPrimIface.Tag → Bool)
    {Γ : List PT} {t : PT} (c : Comp pqxdhOps primI0 Γ t) :
    compQPredRec pqAuthPrimIface P (mapComp tlAuthPrim c) = legCompQPredRec primI0 (legPrimTagPred P) c :=
  (compQPred_eq_fast pqAuthPrimIface (P := P) (PF := P) (fun _ => rfl) (mapComp tlAuthPrim c)).symm.trans
    (compQPred_mapComp_fast tlAuthPrim P (legPrimTagPred P)
      (fun s _ => compQPred_mapSamp' aiAuthPrim P s)
      (fun g _ => by
        cases g
        all_goals rfl) c)

private theorem compQPredRec_mapComp_tlPrfMk (P : pqPrfMkIface.Tag → Bool)
    {Γ : List PT} {t : PT} (c : Comp pqxdhOps mkI0 Γ t) :
    compQPredRec pqPrfMkIface P (mapComp tlPrfMk c) = legCompQPredRec mkI0 (legMkTagPred P) c :=
  (compQPred_eq_fast pqPrfMkIface (P := P) (PF := P) (fun _ => rfl) (mapComp tlPrfMk c)).symm.trans
    (compQPred_mapComp_fast tlPrfMk P (legMkTagPred P)
      (fun s _ => compQPred_mapSamp' aiPrfMk P s)
      (fun g _ => by
        rcases g with t | s
        · cases t
          all_goals rfl
        · rfl) c)

private theorem qin_bind_arm_exact {ι : Type} {T : OracleSpec ι}
    {I : AtomicIface T} {J : Iface pqSig T} (tl : TagLift J I)
    {P : I.toIface.Tag → Bool} {PL : J.Tag → Bool}
    (hMap : ∀ {Γ t} (c : Comp pqxdhOps J Γ t),
      compQPredRec I.toIface P (mapComp tl c) = legCompQPredRec J PL c)
    {a σR r0 : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)} {A R0 S0 : PT}
    {leg : Comp pqxdhOps J [A] (.prod R0 S0)}
    {e : Expr pqAtomicOps (a :: σR :: embedTy S0 :: Γ) (embedTy A)}
    {post : Comp pqAtomicOps I.toIface (embedTy R0 :: a :: σR :: Γ) (.prod r0 σR)}
    (hLeg : legCompQPredRec J PL leg = true)
    (hPost : compQPredRec I.toIface P post = true) :
    QueriesIn (fun g => P g = true)
      (shadowBindC (sh := embedTy S0) (liftM5Comp1 tl leg e) post) :=
  qin_shadowBindC
    (qin_liftM5Comp1 tl (queriesIn_of_compQPredFast _ _ _ ((hMap _).trans hLeg)))
    (queriesIn_of_compQPredFast _ _ _ hPost)

end FastQueryRec

private theorem ckSendH_handle_exact (S : Setup) (F : AuthKindFuels) :
    QueriesIn CkExactTag (ckSendKindHandleCH S F) := by
  unfold ckSendKindHandleCH ckSendArm_sendH ckSendArm_recvH
  refine qin_dispatchAuthQ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (qin_shadowArmC trivial) ?_
  all_goals first
    | refine qin_bind_arm_exact tlAuthPrim (compQPredRec_mapComp_tlAuthPrim auPTagHmExactB) ?_ ?_
    | refine qin_shadowArmC (queriesIn_of_compQPredFast _ _ _ ?_)
  all_goals as_aux_lemma => krfl

private theorem ckRecvH_handle_exact (S : Setup) (F : AuthKindFuels) :
    QueriesIn CkExactTag (prfCkRecvKindHandleCH S F) := by
  unfold prfCkRecvKindHandleCH ckRecvArm_sendH ckRecvArm_recvH
  refine ⟨trivial, qin_dispatchAuthQ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (qin_shadowArmC trivial) ?_⟩
  all_goals first
    | refine qin_bind_arm_exact tlAuthPrim (compQPredRec_mapComp_tlAuthPrim auPTagHmExactB) ?_ ?_
    | refine qin_shadowArmC (queriesIn_of_compQPredFast _ _ _ ?_)
  all_goals as_aux_lemma => krfl

private theorem bAnd_true_intro {a b : Bool} (ha : a = true) (hb : b = true) : bAnd a b = true := by
  rw [ha, hb]; rfl

private theorem legQPred_mk_liftPrim {Γ : List PT} {t : PT} (c : Comp pqxdhOps primI0 Γ t) :
    legCompQPredRec mkI0 (legMkTagPred mkExactTagB)
        (liftPrimComp (C := _root_.SignalPqxdh.LegacyCosted.msgKeyPrfOracle) c) =
      legCompQPredRec primI0 (legPrimTagPred auPTagHmExactB) c :=
  compQPredFast_liftPrim _root_.SignalPqxdh.LegacyCosted.msgKeyPrfOracle (legMkTagPred mkExactTagB) c

private theorem qPred_bind {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} {P : I.Tag → Bool}
    {Γ : List PT} {a b : PT} {c : Comp pqxdhOps I Γ a} {k : Comp pqxdhOps I (a :: Γ) b}
    (hc : compQPredFast I P c = true) (hk : compQPredFast I P k = true) :
    compQPredFast I P (.bind c k) = true := bAnd_true_intro hc hk

private theorem qPred_letV {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} {P : I.Tag → Bool}
    {Γ : List PT} {a b : PT} {e : Expr pqxdhOps Γ a} {k : Comp pqxdhOps I (a :: Γ) b}
    (hk : compQPredFast I P k = true) :
    compQPredFast I P (.bind (.ret e) k) = true := bAnd_true_intro rfl hk

private theorem qPred_ite {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} {P : I.Tag → Bool}
    {Γ : List PT} {t : PT} {e : Expr pqxdhOps Γ .bool} {c d : Comp pqxdhOps I Γ t}
    (hc : compQPredFast I P c = true) (hd : compQPredFast I P d = true) :
    compQPredFast I P (.ite e c d) = true := bAnd_true_intro hc hd

private theorem qPred_caseOpt {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} {P : I.Tag → Bool}
    {Γ : List PT} {a t : PT} {e : Expr pqxdhOps Γ (.opt a)}
    {n : Comp pqxdhOps I Γ t} {s : Comp pqxdhOps I (a :: Γ) t}
    (hn : compQPredFast I P n = true) (hs : compQPredFast I P s = true) :
    compQPredFast I P (.caseOpt e n s) = true := bAnd_true_intro hn hs

private theorem legQPred_mkSendSend (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    legCompQPredRec mkI0 (legMkTagPred mkExactTagB) (mkSendLegSendHC S K_on K_ro opk) = true := by
  unfold mkSendLegSendHC finishPreparedSendMkChalHC sampleMkSendChalKC
  exact qPred_letV <| qPred_letV <| qPred_letV <| qPred_letV <| qPred_letV <| qPred_letV <|
    qPred_letV <| qPred_letV <| qPred_letV <| qPred_letV <| qPred_letV <|
    qPred_ite rfl <|
    qPred_bind ((legQPred_mk_liftPrim _).trans (by cases opk <;> krfl)) <|
    qPred_caseOpt rfl <|
    qPred_letV <| qPred_letV <|
    qPred_bind ((legQPred_mk_liftPrim _).trans (by krfl)) <|
    qPred_letV <| qPred_letV <|
    qPred_letV <| qPred_letV <| qPred_letV <| qPred_letV <| qPred_letV <| qPred_letV <|
    qPred_bind ((legQPred_mk_liftPrim _).trans rfl) <|
    qPred_caseOpt rfl <|
    qPred_letV <| qPred_letV <| qPred_letV <|
    qPred_bind (qPred_ite (qPred_ite rfl (qPred_ite rfl ((legQPred_mk_liftPrim _).trans rfl)))
      ((legQPred_mk_liftPrim _).trans rfl)) <|
    qPred_letV <|
    qPred_bind ((legQPred_mk_liftPrim _).trans rfl) <|
    qPred_bind ((legQPred_mk_liftPrim _).trans (by krfl)) <|
    qPred_letV rfl

private theorem legQPred_mkSendRecv (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    legCompQPredRec mkI0 (legMkTagPred mkExactTagB) (mkSendLegRecvHC S K_on K_ro opk) = true := by
  unfold mkSendLegRecvHC evalRecvScheduleMkChalKC evalTypeARecvMkChalKC evalTypeAMkChalKC
  exact qPred_letV <| qPred_letV <| qPred_letV <| qPred_letV <| qPred_letV <| qPred_letV <|
    qPred_letV <| qPred_letV <|
    qPred_bind ((legQPred_mk_liftPrim _).trans (by cases opk <;> krfl)) <|
    qPred_caseOpt rfl <|
    qPred_bind (qPred_letV <| qPred_caseOpt ((legQPred_mk_liftPrim _).trans (by krfl)) <|
      qPred_ite (qPred_letV <| qPred_bind ((legQPred_mk_liftPrim _).trans rfl) <|
        qPred_caseOpt rfl <| qPred_letV <|
        qPred_bind (qPred_caseOpt (qPred_bind ((legQPred_mk_liftPrim _).trans rfl) rfl) <|
          qPred_letV <| qPred_ite (qPred_ite rfl ((legQPred_mk_liftPrim _).trans (by krfl)))
            (qPred_ite (qPred_bind rfl rfl) (qPred_bind ((legQPred_mk_liftPrim _).trans rfl) rfl))) <|
        qPred_bind ((legQPred_mk_liftPrim _).trans rfl) <| qPred_caseOpt rfl rfl)
      ((legQPred_mk_liftPrim _).trans (by krfl))) <|
    qPred_letV <|
    qPred_bind ((legQPred_mk_liftPrim _).trans (by krfl)) rfl

private theorem legQPred_slotRecvChal (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    legCompQPredRec mkI0 (legMkTagPred mkExactTagB) (m5SlotRecvChalClosedHC S K_on K_ro opk) = true := by
  unfold m5SlotRecvChalClosedHC m5SlotRecvChalHC evalSlotTargetForgedChalKC
  exact qPred_letV <| qPred_letV <| qPred_letV <| qPred_letV <|
    qPred_bind ((legQPred_mk_liftPrim _).trans (by cases opk <;> krfl)) <|
    qPred_caseOpt rfl <|
    qPred_bind ((legQPred_mk_liftPrim _).trans (by krfl)) <|
    qPred_caseOpt rfl <|
    qPred_letV <| qPred_letV <| qPred_letV <|
    qPred_bind (qPred_caseOpt rfl <|
      qPred_letV <| qPred_letV <| qPred_letV <|
      qPred_bind ((legQPred_mk_liftPrim _).trans rfl) <|
      qPred_caseOpt rfl <|
      qPred_bind rfl <|
      qPred_bind ((legQPred_mk_liftPrim _).trans rfl) rfl) <|
    qPred_letV <|
    qPred_bind ((legQPred_mk_liftPrim _).trans (by krfl)) rfl

private theorem mkSendH_handle_exact (S : Setup) (F : AuthKindFuels) :
    QueriesIn MkExactTag (mkSendKindHandleCH S F) := by
  unfold mkSendKindHandleCH mkSendArm_sendH mkSendArm_recvH
  refine qin_dispatchAuthQ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (qin_shadowArmC trivial) ?_
  · refine qin_shadowArmC (queriesIn_of_compQPredFast _ _ _ (by as_aux_lemma => krfl))
  · refine qin_shadowArmC (queriesIn_of_compQPredFast _ _ _ (by as_aux_lemma => krfl))
  · refine qin_shadowArmC (queriesIn_of_compQPredFast _ _ _ (by as_aux_lemma => krfl))
  · refine qin_shadowArmC (queriesIn_of_compQPredFast _ _ _ (by as_aux_lemma => krfl))
  · exact qin_bind_arm_exact tlPrfMk (compQPredRec_mapComp_tlPrfMk mkExactTagB)
      (legQPred_mkSendSend S F.K_on F.K_ro true) (by as_aux_lemma => krfl)
  · exact qin_bind_arm_exact tlPrfMk (compQPredRec_mapComp_tlPrfMk mkExactTagB)
      (legQPred_mkSendSend S F.K_on F.K_ro false) (by as_aux_lemma => krfl)
  · exact qin_bind_arm_exact tlPrfMk (compQPredRec_mapComp_tlPrfMk mkExactTagB)
      (legQPred_mkSendRecv S F.K_on F.K_ro true) (by as_aux_lemma => krfl)
  · exact qin_bind_arm_exact tlPrfMk (compQPredRec_mapComp_tlPrfMk mkExactTagB)
      (legQPred_mkSendRecv S F.K_on F.K_ro false) (by as_aux_lemma => krfl)
  · refine qin_shadowArmC (queriesIn_of_compQPredFast _ _ _ (by as_aux_lemma => krfl))
  · refine qin_shadowArmC (queriesIn_of_compQPredFast _ _ _ (by as_aux_lemma => krfl))
  · refine qin_shadowArmC (queriesIn_of_compQPredFast _ _ _ (by as_aux_lemma => krfl))

private theorem mkRecvH_handle_exact (S : Setup) (F : AuthKindFuels) :
    QueriesIn MkExactTag (prfMkRecvKindHandleCH S F) := by
  unfold prfMkRecvKindHandleCH mkRecvArm_sendH mkRecvArm_recvH liftM5PrimChal1
  refine ⟨trivial, qin_dispatchAuthQ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (qin_shadowArmC trivial) ?_⟩
  · refine qin_shadowArmC (queriesIn_of_compQPredFast _ _ _ (by as_aux_lemma => krfl))
  · refine qin_shadowArmC (queriesIn_of_compQPredFast _ _ _ (by as_aux_lemma => krfl))
  · refine qin_shadowArmC (queriesIn_of_compQPredFast _ _ _ (by as_aux_lemma => krfl))
  · refine qin_shadowArmC (queriesIn_of_compQPredFast _ _ _ (by as_aux_lemma => krfl))
  · exact qin_bind_arm_exact tlPrfMk (compQPredRec_mapComp_tlPrfMk mkExactTagB)
      ((legQPred_mk_liftPrim _).trans (by as_aux_lemma => krfl)) (by as_aux_lemma => krfl)
  · exact qin_bind_arm_exact tlPrfMk (compQPredRec_mapComp_tlPrfMk mkExactTagB)
      ((legQPred_mk_liftPrim _).trans (by as_aux_lemma => krfl)) (by as_aux_lemma => krfl)
  · exact qin_bind_arm_exact tlPrfMk (compQPredRec_mapComp_tlPrfMk mkExactTagB)
      (legQPred_slotRecvChal S F.K_on F.K_ro true) (by as_aux_lemma => krfl)
  · exact qin_bind_arm_exact tlPrfMk (compQPredRec_mapComp_tlPrfMk mkExactTagB)
      (legQPred_slotRecvChal S F.K_on F.K_ro false) (by as_aux_lemma => krfl)
  · refine qin_shadowArmC (queriesIn_of_compQPredFast _ _ _ (by as_aux_lemma => krfl))
  · refine qin_shadowArmC (queriesIn_of_compQPredFast _ _ _ (by as_aux_lemma => krfl))
  · refine qin_shadowArmC (queriesIn_of_compQPredFast _ _ _ (by as_aux_lemma => krfl))

private theorem costAtS_on_le_of {S : Setup} {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {cOn : ℕ} (f : SampFn I)
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag), Expr pqAtomicOps Γ (I.dom g) →
      Comp pqAtomicOps I Γ (I.cod g))
    {Ex : I.Tag → Prop}
    (hpure : ∀ {Γ} (g : I.Tag) (e : Expr pqAtomicOps Γ (I.dom g)) (ρ : Env Γ),
      (fQ g e).pureEval? ρ = none)
    (hfQ : ∀ {Γ} (g : I.Tag), Ex g → ∀ (e : Expr pqAtomicOps Γ (I.dom g)),
      (fQ g e).cost ≤ 55 * (Comp.query g e).cost)
    {σ : Ty pqAtomicSig}
    (cH : Comp pqAtomicOps I [σ, (authCodec S).Q] (.prod (authCodec S).R σ))
    (hEx : QueriesIn Ex cH) (st : σ.denote) (t : AuthQuery S)
    (hCert : costAtS cH (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤ cOn) :
    35 * costAtS (reSampC f (mapQueryComp fQ cH))
      (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤ 1925 * cOn := by
  let ρ : Env [σ, (authCodec S).Q] := .cons st (.cons ((authCodec S).qenc t) .nil)
  have hRe := costAtS_reSampC (I := I) f (mapQueryComp fQ cH) ρ
  have h55 := mapQueryComp_costAtS_le_mul (K := 55) (by decide) fQ hpure hfQ cH hEx ρ
  exact le_trans (Nat.mul_le_mul_left 35 (hRe.le.trans (h55.trans (Nat.mul_le_mul_left 55 hCert))))
    (by omega)

private theorem ck_costAtS_on_le_of {S : Setup} {w cOn : ℕ} (hw : 0 < w) {σ : Ty pqAtomicSig}
    (cH : Comp pqAtomicOps pqAuthPrimIface [σ, (authCodec S).Q] (.prod (authCodec S).R σ))
    (hEx : QueriesIn CkExactTag cH) (st : σ.denote) (t : AuthQuery S)
    (hCert : costAtS cH (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤ cOn) :
    35 * costAtS (reSampC (pqBaseSampFn w hw) (canonAuthPrimC tightWidths cH))
      (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤ 1925 * cOn :=
  costAtS_on_le_of (pqBaseSampFn w hw)
    (fun g e => canonAuthPTagQuery tightWidths (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') g e)
    (fun g e ρ' => pureEval?_canonAuthPTagQuery tightWidths _ (fun _ _ _ => rfl) g e ρ')
    (fun g hg e => cost_canonAuthPTagQuery_hm55
      (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') (fun _ _ => rfl) g hg e)
    cH hEx st t hCert

private theorem mk_costAtS_on_le_of {S : Setup} {w cOn : ℕ} (hw : 0 < w) {σ : Ty pqAtomicSig}
    (cH : Comp pqAtomicOps pqPrfMkIface [σ, (authCodec S).Q] (.prod (authCodec S).R σ))
    (hEx : QueriesIn MkExactTag cH) (st : σ.denote) (t : AuthQuery S)
    (hCert : costAtS cH (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤ cOn) :
    35 * costAtS (reSampC (pqBaseSampFn w hw) (canonPrfMkC tightWidths cH))
      (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤ 1925 * cOn :=
  costAtS_on_le_of (pqBaseSampFn w hw) (fun g e => canonPrfMkQuery tightWidths g e)
    (fun g e ρ' => by
      rcases g with t0 | _
      · exact pureEval?_canonAuthPTagQuery tightWidths
          (fun t' e' => Comp.query (I := pqPrfMkIface) (Sum.inl t') e') (fun _ _ _ => rfl) t0 e ρ'
      · rfl)
    (fun g hg e => cost_canonPrfMkQuery_hm55 g hg e) cH hEx st t hCert

private theorem compQPred_of_queriesIn {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {P : I.Tag → Prop} {p : I.Tag → Bool} (hp : ∀ g, P g → p g = true) :
    ∀ {Γ t} (c : Comp pqAtomicOps I Γ t), QueriesIn P c → compQPred p c = true
  | _, _, .ret _, _ | _, _, .sample _ _, _ => rfl
  | _, _, .query g _, h => hp g h
  | _, _, .bind c k, h | _, _, .ite _ c k, h | _, _, .caseOpt _ c k, h
  | _, _, .caseSum _ c k, h => by
      simp only [compQPred, Bool.and_eq_true]
      exact ⟨compQPred_of_queriesIn hp c h.1, compQPred_of_queriesIn hp k h.2⟩
  | _, _, .iter _ _ b, h | _, _, .findM _ _ b, h | _, _, .anyM _ _ b, h
  | _, _, .mapM _ _ b, h | _, _, .consumeFirstM _ _ b _, h | _, _, .foldM _ _ _ b, h =>
      compQPred_of_queriesIn hp b h

private theorem dispatchAuthQ_costAtS_off_eq {S : Setup} {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T}
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag), Expr pqAtomicOps Γ (I.dom g) →
      Comp pqAtomicOps I Γ (I.cod g))
    {St : Ty pqAtomicSig} {a1 a2 a3 a4 a5 a6 a7 a8 armRo armRoRoot a11 a12}
    (hzRo : QueriesIn (fun _ => False) armRo) (hzRt : QueriesIn (fun _ => False) armRoRoot)
    (st : St.denote) (t : AuthQuery S) (h1 : authQueryKind t = 1) :
    let h := dispatchAuthQ (I := I) (Γ := [St, (authCodec S).Q]) (out := .prod (authCodec S).R St)
      (.var (.succ .zero)) a1 a2 a3 a4 a5 a6 a7 a8 armRo armRoRoot a11 a12
    costAtS (mapQueryComp fQ h) (.cons st (.cons ((authCodec S).qenc t) .nil)) =
      costAtS h (.cons st (.cons ((authCodec S).qenc t) .nil)) := by
  intro h
  cases t with
  | roQuery _ =>
      dsimp only [h, dispatchAuthQ, mapQueryComp, costAtS, Expr.eval, Env.get, Expr.v0,
        authCodec, authQenc]
      iterate 9
        refine congrArg (· + 1) (congrArg (_ + ·) ?_)
      refine congrArg (fun c => costAtS c _) (mapQueryComp_eq_self_of_noQueriesB fQ _ ?_)
      exact (compQPred_compRename _ _ _).trans
        (compQPred_of_queriesIn (fun _ hf => False.elim hf) armRo hzRo)
  | roRootQuery _ _ =>
      dsimp only [h, dispatchAuthQ, mapQueryComp, costAtS, Expr.eval, Env.get, Expr.v0,
        authCodec, authQenc]
      iterate 10
        refine congrArg (· + 1) (congrArg (_ + ·) ?_)
      refine congrArg (fun c => costAtS c _) (mapQueryComp_eq_self_of_noQueriesB fQ _ ?_)
      exact (compQPred_compRename _ _ _).trans
        (compQPred_of_queriesIn (fun _ hf => False.elim hf) armRoRoot hzRt)
  | _ => cases h1

private theorem shadowArmC_queries_loc {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {a σR sh r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) (arm : Comp pqAtomicOps I (a :: σR :: Γ) (.prod r σR)) :
    (shadowArmC (sh := sh) arm).queries w ws = arm.queries w ws := by
  simp only [shadowArmC, Comp.queries, compRename_queries]
  omega

private theorem shadowBindC_queries_loc {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {a σR sh t0 r0 : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ)
    (pre : Comp pqAtomicOps I (a :: σR :: sh :: Γ) (.prod t0 sh))
    (post : Comp pqAtomicOps I (t0 :: a :: σR :: Γ) (.prod r0 σR)) :
    (shadowBindC pre post).queries w ws = pre.queries w ws + post.queries w ws := by
  dsimp only [shadowBindC, Comp.queries]
  rw [compRename_queries, compRename_queries]
  omega

private theorem compQueries_zero_of_queriesIn {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {w : I.Tag → ℕ} {Γ t} (c : Comp pqAtomicOps I Γ t)
    (h : QueriesIn (fun g => w g = 0) c) : c.queries w (fun _ => 0) = 0 := by
  induction c with
  | ret _ | sample _ _ => rfl
  | query _ _ => exact h
  | bind _ _ ihc ihk =>
      simp only [Comp.queries, ihc h.1, ihk h.2]
  | ite _ _ _ ihc ihk | caseOpt _ _ _ ihc ihk | caseSum _ _ _ ihc ihk =>
      simp only [Comp.queries, ihc h.1, ihk h.2, max_self]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
      simp only [Comp.queries, ih h, Nat.mul_zero]

private theorem slot_ro_noQuery {ι : Type} {T : OracleSpec ι} (A : AtomicIface T) (F : AuthKindFuels)
    {Q : Ty pqAtomicSig} :
    QueriesIn (fun _ => False) (shadowArmC (sh := shA) (slotRoArmC (Γ := [Q]) A F.K_cap)) ∧
    QueriesIn (fun _ => False) (shadowArmC (sh := shA) (slotRoRootArmC (Γ := [Q]) A F.K_cap)) :=
  ⟨qin_shadowArmC ⟨qin_roM5ShadowArmC A false F.K_cap _ _, trivial⟩,
   qin_shadowArmC ⟨trivial, ⟨qin_roRootM5ShadowArmC A false F.K_cap _ _, trivial⟩⟩⟩

private theorem dispatchAuthQ_costAtS_off_le_of {S : Setup} {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} (f : SampFn I)
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag), Expr pqAtomicOps Γ (I.dom g) →
      Comp pqAtomicOps I Γ (I.cod g))
    {St : Ty pqAtomicSig} {cOff : ℕ}
    {a1 a2 a3 a4 a5 a6 a7 a8 armRo armRoRoot a11 a12}
    (hzRo : QueriesIn (fun _ => False) armRo) (hzRt : QueriesIn (fun _ => False) armRoRoot)
    (st : St.denote) (t : AuthQuery S) (h1 : authQueryKind t = 1)
    (hCert : costAtS (dispatchAuthQ (I := I) (Γ := [St, (authCodec S).Q]) (out := .prod (authCodec S).R St)
        (.var (.succ .zero)) a1 a2 a3 a4 a5 a6 a7 a8 armRo armRoRoot a11 a12)
      (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤ cOff) :
    35 * costAtS (reSampC f (mapQueryComp fQ
      (dispatchAuthQ (I := I) (Γ := [St, (authCodec S).Q]) (out := .prod (authCodec S).R St)
        (.var (.succ .zero)) a1 a2 a3 a4 a5 a6 a7 a8 armRo armRoRoot a11 a12)))
      (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤ 35 * cOff :=
  Nat.mul_le_mul_left 35 (((costAtS_reSampC (I := I) f _ _).trans
    (dispatchAuthQ_costAtS_off_eq fQ hzRo hzRt st t h1)).le.trans hCert)

private theorem slot_costAtS_off_le_of {S : Setup} {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} (f : SampFn I)
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag), Expr pqAtomicOps Γ (I.dom g) →
      Comp pqAtomicOps I Γ (I.cod g))
    {cOff : ℕ}
    {d : Comp pqAtomicOps I [m5SlotShadowStHTy, (authCodec S).Q] (.prod (authCodec S).R m5SlotShadowStHTy)}
    (st : m5SlotShadowStHTy.denote) (t : AuthQuery S)
    (hEqD : costAtS (mapQueryComp fQ d) (.cons st (.cons ((authCodec S).qenc t) .nil)) =
      costAtS d (.cons st (.cons ((authCodec S).qenc t) .nil)))
    (hCert : costAtS (.ite (slotHaltedAtomE (.fst .v0)) (.ret (.pair aNoneAtomicE .v0)) d)
      (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤ cOff) :
    35 * costAtS (reSampC f (mapQueryComp fQ
      (.ite (slotHaltedAtomE (.fst .v0)) (.ret (.pair aNoneAtomicE .v0)) d)))
      (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤ 35 * cOff := by
  let ρ : Env [m5SlotShadowStHTy, (authCodec S).Q] := .cons st (.cons ((authCodec S).qenc t) .nil)
  have hEq : costAtS (mapQueryComp fQ (.ite (slotHaltedAtomE (.fst .v0)) (.ret (.pair aNoneAtomicE .v0)) d)) ρ =
      costAtS (.ite (slotHaltedAtomE (.fst .v0)) (.ret (.pair aNoneAtomicE .v0)) d) ρ := by
    dsimp only [mapQueryComp, costAtS]
    split_ifs
    · rfl
    · exact congrArg (fun x => (slotHaltedAtomE (.fst .v0)).cost + x + 1) hEqD
  exact Nat.mul_le_mul_left 35 (((costAtS_reSampC (I := I) f _ ρ).trans hEq).le.trans hCert)

private theorem dispatchAuthQ_guarded_kind1 {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface pqAtomicSig T₁} (S : Setup) (f : SampFn I₁)
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I₁.Tag), Expr pqAtomicOps Γ (I₁.dom g) →
      Comp pqAtomicOps I₁ Γ (I₁.cod g))
    (hQ : ∀ {Γ : List (Ty pqAtomicSig)} {u : Ty pqAtomicSig} (c : Comp pqAtomicOps I₁ Γ u),
      (reSampC f (mapQueryComp fQ c)).queries (fun _ => 1) (fun _ => 0) =
        c.queries (fun _ => 1) (fun _ => 0))
    {St : Ty pqAtomicSig}
    (A : AnsPred (reSampI I₁ f)) (Q : ∀ g : I₁.Tag, (I₁.dom g).denote → Prop) (Q_cap : ℕ)
    (s : St.denote) (t : AuthQuery S) (hk : (authGame S).kind t = 1)
    {a1 a2 a3 a4 a5 a6 a7 a8 armRo armRoRoot a11 a12}
    (hzRo : QueriesIn (fun _ => False) armRo) (hzRt : QueriesIn (fun _ => False) armRoRoot) :
    GuardedQueriesWithin (reSampI I₁ f) A Q (fun _ => 1) Q_cap
      (wireEval (reSampC f (mapQueryComp fQ
        (dispatchAuthQ (I := I₁) (Γ := [St, (authCodec S).Q]) (out := .prod (authCodec S).R St)
          (.var (.succ .zero)) a1 a2 a3 a4 a5 a6 a7 a8 armRo armRoRoot a11 a12)))
        (.cons s (.cons ((authCodec S).qenc t) .nil))) := by
  have hZ : ∀ {Γ t} (c : Comp pqAtomicOps I₁ Γ t),
      QueriesIn (fun _ => False) c → c.queries (fun _ => 1) (fun _ => 0) = 0 :=
    fun c hz => compQueries_zero_of_queriesIn c (QueriesIn.mono (fun _ hf => False.elim hf) c hz)
  cases t with
  | roQuery sec =>
      dsimp only [dispatchAuthQ, mapQueryComp, reSampC, wireEval, authCodec,
        authQenc, Expr.eval, Env.get, Expr.v0]
      refine guardedQueriesWithin_of_queries_zero A Q Q_cap _ _ ?_
      change (reSampC f (mapQueryComp fQ (compRename _ armRo))).queries (fun _ => 1) (fun _ => 0) = 0
      rw [hQ]
      exact (compRename_queries _ _ _ armRo).trans (hZ armRo hzRo)
  | roRootQuery rk dh =>
      dsimp only [dispatchAuthQ, mapQueryComp, reSampC, wireEval, authCodec,
        authQenc, Expr.eval, Env.get, Expr.v0]
      refine guardedQueriesWithin_of_queries_zero A Q Q_cap _ _ ?_
      change (reSampC f (mapQueryComp fQ (compRename _ armRoRoot))).queries (fun _ => 1) (fun _ => 0) = 0
      rw [hQ]
      exact (compRename_queries _ _ _ armRoRoot).trans (hZ armRoRoot hzRt)
  | _ => cases hk

private theorem slot_guarded_kind1 {ι₁ : Type} {T₁ : OracleSpec ι₁} {I₁ : Iface pqAtomicSig T₁}
    (S : Setup) (f : SampFn I₁)
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I₁.Tag), Expr pqAtomicOps Γ (I₁.dom g) →
      Comp pqAtomicOps I₁ Γ (I₁.cod g))
    (A : AnsPred (reSampI I₁ f)) (Q : ∀ g : I₁.Tag, (I₁.dom g).denote → Prop) (Q_cap : ℕ)
    (s : m5SlotShadowStHTy.denote) (t : AuthQuery S)
    {d : Comp pqAtomicOps I₁ [m5SlotShadowStHTy, (authCodec S).Q] (.prod (authCodec S).R m5SlotShadowStHTy)}
    (hD : GuardedQueriesWithin (reSampI I₁ f) A Q (fun _ => 1) Q_cap
      (wireEval (reSampC f (mapQueryComp fQ d)) (.cons s (.cons ((authCodec S).qenc t) .nil)))) :
    GuardedQueriesWithin (reSampI I₁ f) A Q (fun _ => 1) Q_cap
      (wireEval (reSampC f (mapQueryComp fQ
        (.ite (slotHaltedAtomE (.fst .v0)) (.ret (.pair aNoneAtomicE .v0)) d)))
        (.cons s (.cons ((authCodec S).qenc t) .nil))) := by
  dsimp only [mapQueryComp, reSampC, wireEval]
  split_ifs
  · exact guardedQueriesWithin_of_queries_zero A Q Q_cap
      (Comp.ret (I := reSampI I₁ f) (Γ := [m5SlotShadowStHTy, (authCodec S).Q]) (.pair aNoneAtomicE .v0))
      (.cons s (.cons ((authCodec S).qenc t) .nil)) rfl
  · exact hD

/-! ## §3. Exported `M5PrfStaticPack` Bundles for All 4 Arms -/

private theorem ckSend_ro_noQuery (S : Setup) (F : AuthKindFuels) :
    QueriesIn (fun _ => False) (shadowArmC (sh := shA) (ckSendArm_roQuery S F)) ∧
    QueriesIn (fun _ => False) (shadowArmC (sh := shA) (ckSendArm_roRootQuery S F)) :=
  ⟨qin_shadowArmC (by
      unfold ckSendArm_roQuery
      exact ⟨qin_roM5ShadowArmC aiAuthPrim true F.K_cap _ _, trivial⟩),
   qin_shadowArmC (by
      unfold ckSendArm_roRootQuery
      exact ⟨qin_roRootM5ShadowArmC aiAuthPrim true F.K_cap _ _, trivial⟩)⟩

private theorem mkSend_ro_noQuery (S : Setup) (F : AuthKindFuels) :
    QueriesIn (fun _ => False) (shadowArmC (sh := shA) (mkSendArm_roQuery S F)) ∧
    QueriesIn (fun _ => False) (shadowArmC (sh := shA) (mkSendArm_roRootQuery S F)) :=
  ⟨qin_shadowArmC (by
      unfold mkSendArm_roQuery
      exact ⟨qin_roM5ShadowArmC aiPrfMk true F.K_cap _ _, trivial⟩),
   qin_shadowArmC (by
      unfold mkSendArm_roRootQuery
      exact ⟨qin_roRootM5ShadowArmC aiPrfMk true F.K_cap _ _, trivial⟩)⟩

/-- Static obligations bundle for Audit-M5 Arm 5 (`ckSend`). -/
theorem m5CkSendStatic (S : Setup) :
    M5PrfStaticPack ckFlavor S (canonM5CkSendR S) (m5CkSendSplitNums S) where
  compReq_le b {_} hw :=
    ck_compReq_le hw (prfCkSend1KeyKindProgH S b)
      (ckSendH_init_pb S b) (ckSendH_init_nb S b) (by decide)
      (ckSendH_handle_pb S b) (ckSendH_handle_nb S b) (by decide)
      (ckSendH_finish_pb S b) (ckSendH_finish_nb S b) (by decide)
  hp_fix_le b {_} hw := ck_hp_fix_le_of hw _ (ckSendH_inRange S b) (m5CkSendSplitOK S b).fix_le
  costAtS_on_le b w hw st t h0 :=
    ck_costAtS_on_le_of hw _ (ckSendH_handle_exact S _) st t ((prfCkSend1KeyKindProgH_splitCert S b).on_le st t h0)
  costAtS_off_le b w hw st t h1 := by
    dsimp only [ckFlavor, canonM5CkSendR, reSampR, canonAuthPrimR, clampIn1, prfCkSend1KeyKindProgH,
      ckSendKindHandleCH, canonAuthPrimC, m5CkSendSplitNums]
    have hRo := ckSend_ro_noQuery S (AuthKindFuels.ofBudget S b)
    exact dispatchAuthQ_costAtS_off_le_of (pqBaseSampFn w hw)
      (fun g e => canonAuthPTagQuery tightWidths (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') g e)
      hRo.1 hRo.2 st t h1 ((prfCkSend1KeyKindProgH_splitCert S b).off_le st t h1)
  handle_kind1_guarded b w hw s t hk := by
    dsimp only [ckFlavor, canonM5CkSendR, reSampR, canonAuthPrimR, clampIn1, prfCkSend1KeyKindProgH,
      ckSendKindHandleCH, canonAuthPrimC]
    have hRo := ckSend_ro_noQuery S (AuthKindFuels.ofBudget S b)
    exact dispatchAuthQ_guarded_kind1 S (pqBaseSampFn w (pos64 hw))
      (fun g e => canonAuthPTagQuery tightWidths (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') g e)
      (fun c => canonPrimReSamp_queries_unit w (pos64 hw) c) _ AuCkShortDom _ s t hk hRo.1 hRo.2

/-- Static obligations bundle for Audit-M5 Arm 6 (`ckRecv`). -/
theorem m5CkRecvStatic (S : Setup) :
    M5PrfStaticPack ckFlavor S (canonM5CkRecvR S) (m5CkRecvSplitNums S) where
  compReq_le b {_} hw :=
    ck_compReq_le hw (prfCkRecv1KeyKindProgH S b)
      (ckRecvH_init_pb S b) (ckRecvH_init_nb S b) (by decide)
      (ckRecvH_handle_pb S b) (ckRecvH_handle_nb S b) (by decide)
      (ckRecvH_finish_pb S b) (ckRecvH_finish_nb S b) (by decide)
  hp_fix_le b {_} hw := ck_hp_fix_le_of hw _ (ckRecvH_inRange S b) (m5CkRecvSplitOK S b).fix_le
  costAtS_on_le b w hw st t h0 :=
    ck_costAtS_on_le_of hw _ (ckRecvH_handle_exact S _) st t ((prfCkRecv1KeyKindProgH_splitCert S b).on_le st t h0)
  costAtS_off_le b w hw st t h1 := by
    dsimp only [ckFlavor, canonM5CkRecvR, reSampR, canonAuthPrimR, clampIn1, prfCkRecv1KeyKindProgH,
      prfCkRecvKindHandleCH, canonAuthPrimC, m5CkRecvSplitNums]
    exact slot_costAtS_off_le_of (pqBaseSampFn w hw)
      (fun g e => canonAuthPTagQuery tightWidths (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') g e)
      st t (dispatchAuthQ_costAtS_off_eq _
        (slot_ro_noQuery aiAuthPrim (AuthKindFuels.ofBudget S b)).1
        (slot_ro_noQuery aiAuthPrim (AuthKindFuels.ofBudget S b)).2 st t h1)
      ((prfCkRecv1KeyKindProgH_splitCert S b).off_le st t h1)
  handle_kind1_guarded b w hw s t hk := by
    dsimp only [ckFlavor, canonM5CkRecvR, reSampR, canonAuthPrimR, clampIn1, prfCkRecv1KeyKindProgH,
      prfCkRecvKindHandleCH, canonAuthPrimC]
    refine slot_guarded_kind1 (I₁ := pqAuthPrimIface) S (pqBaseSampFn w (pos64 hw))
      (fun g e => canonAuthPTagQuery tightWidths (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') g e)
      _ AuCkShortDom _ s t ?_
    exact dispatchAuthQ_guarded_kind1 S (pqBaseSampFn w (pos64 hw))
      (fun g e => canonAuthPTagQuery tightWidths (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') g e)
      (fun c => canonPrimReSamp_queries_unit w (pos64 hw) c) _ AuCkShortDom _ s t hk
      (slot_ro_noQuery aiAuthPrim (AuthKindFuels.ofBudget S b)).1
      (slot_ro_noQuery aiAuthPrim (AuthKindFuels.ofBudget S b)).2

/-- Static obligations bundle for Audit-M5 Arm 7 (`mkSend`). -/
theorem m5MkSendStatic (S : Setup) :
    M5PrfStaticPack mkFlavor S (canonM5MkSendR S) (m5MkSendSplitNums S) where
  compReq_le b {_} hw :=
    mk_compReq_le hw (prfMkSend1KeyKindProgH S b)
      (mkSendH_init_pb S b) (mkSendH_init_nb S b) (by decide)
      (mkSendH_handle_pb S b) (mkSendH_handle_nb S b) (by decide)
      (mkSendH_finish_pb S b) (mkSendH_finish_nb S b) (by decide)
  hp_fix_le b {_} hw :=
    mk_hp_fix_le_of hw _ ⟨qin_exact_mk (by as_aux_lemma => kernel_rfl), trivial⟩
      ⟨trivial, qin_compRename (qin_exact_mk (by as_aux_lemma => kernel_rfl))⟩ (m5MkSendSplitOK S b).fix_le
  costAtS_on_le b w hw st t h0 :=
    mk_costAtS_on_le_of hw _ (mkSendH_handle_exact S _) st t ((prfMkSend1KeyKindProgH_splitCert S b).on_le st t h0)
  costAtS_off_le b w hw st t h1 := by
    dsimp only [mkFlavor, canonM5MkSendR, reSampR, canonPrfMkR, prfMkSend1KeyKindProgH,
      mkSendKindHandleCH, canonPrfMkC, m5MkSendSplitNums]
    have hRo := mkSend_ro_noQuery S (AuthKindFuels.ofBudget S b)
    exact dispatchAuthQ_costAtS_off_le_of (pqBaseSampFn w hw) (fun g e => canonPrfMkQuery tightWidths g e)
      hRo.1 hRo.2 st t h1 ((prfMkSend1KeyKindProgH_splitCert S b).off_le st t h1)
  handle_kind1_guarded b w hw s t hk := by
    dsimp only [mkFlavor, canonM5MkSendR, reSampR, canonPrfMkR, prfMkSend1KeyKindProgH,
      mkSendKindHandleCH, canonPrfMkC]
    have hRo := mkSend_ro_noQuery S (AuthKindFuels.ofBudget S b)
    exact dispatchAuthQ_guarded_kind1 S (pqBaseSampFn w (pos64 hw))
      (fun g e => canonPrfMkQuery tightWidths g e)
      (fun c => canonMkReSamp_queries_unit w (pos64 hw) c) _ AuMkShortDom _ s t hk hRo.1 hRo.2

/-- Static obligations bundle for Audit-M5 Arm 8 (`mkRecv`). -/
theorem m5MkRecvStatic (S : Setup) :
    M5PrfStaticPack mkFlavor S (canonM5MkRecvR S) (m5MkRecvSplitNums S) where
  compReq_le b {_} hw :=
    mk_compReq_le hw (prfMkRecv1KeyKindProgH S b)
      (mkRecvH_init_pb S b) (mkRecvH_init_nb S b) (by decide)
      (mkRecvH_handle_pb S b) (mkRecvH_handle_nb S b) (by decide)
      (mkRecvH_finish_pb S b) (mkRecvH_finish_nb S b) (by decide)
  hp_fix_le b {_} hw :=
    mk_hp_fix_le_of hw _ ⟨qin_exact_mk (by as_aux_lemma => kernel_rfl), trivial⟩
      ⟨trivial, qin_compRename trivial⟩ (m5MkRecvSplitOK S b).fix_le
  costAtS_on_le b w hw st t h0 :=
    mk_costAtS_on_le_of hw _ (mkRecvH_handle_exact S _) st t ((prfMkRecv1KeyKindProgH_splitCert S b).on_le st t h0)
  costAtS_off_le b w hw st t h1 := by
    dsimp only [mkFlavor, canonM5MkRecvR, reSampR, canonPrfMkR, prfMkRecv1KeyKindProgH,
      prfMkRecvKindHandleCH, canonPrfMkC, m5MkRecvSplitNums]
    exact slot_costAtS_off_le_of (pqBaseSampFn w hw) (fun g e => canonPrfMkQuery tightWidths g e)
      st t (dispatchAuthQ_costAtS_off_eq _
        (slot_ro_noQuery aiPrfMk (AuthKindFuels.ofBudget S b)).1
        (slot_ro_noQuery aiPrfMk (AuthKindFuels.ofBudget S b)).2 st t h1)
      ((prfMkRecv1KeyKindProgH_splitCert S b).off_le st t h1)
  handle_kind1_guarded b w hw s t hk := by
    dsimp only [mkFlavor, canonM5MkRecvR, reSampR, canonPrfMkR, prfMkRecv1KeyKindProgH,
      prfMkRecvKindHandleCH, canonPrfMkC]
    refine slot_guarded_kind1 (I₁ := pqPrfMkIface) S (pqBaseSampFn w (pos64 hw))
      (fun g e => canonPrfMkQuery tightWidths g e) _ AuMkShortDom _ s t ?_
    exact dispatchAuthQ_guarded_kind1 S (pqBaseSampFn w (pos64 hw)) (fun g e => canonPrfMkQuery tightWidths g e)
      (fun c => canonMkReSamp_queries_unit w (pos64 hw) c) _ AuMkShortDom _ s t hk
      (slot_ro_noQuery aiPrfMk (AuthKindFuels.ofBudget S b)).1
      (slot_ro_noQuery aiPrfMk (AuthKindFuels.ofBudget S b)).2

/-! ## §4. `wireRedR_queryCaps` for `mkSend` & `mkRecv` (`![S.N_recv_tot + 1, primQueryBudget S b]`) -/

section MkQueryCaps

private def wtMkPrf : pqPrfMkIface.Tag → ℕ
  | .inl _ => 0
  | .inr _ => 1

private def legacyMkWt : _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface.Tag → ℕ
  | .inl _ => 0
  | .inr _ => 1

private noncomputable def mkP0 (f : SampFn pqPrfMkIface) :
    (unifSpec + wireSpec (reSampI pqPrfMkIface f)).Domain → Bool :=
  wirePred ((pqPrfMkWireSecW tightWidths).reSamp f) (mkChalPreds 0)

private theorem mkP0_inl (f : SampFn pqPrfMkIface) (u0 : ℕ) : ¬(mkP0 f (.inl u0) = true) := by
  simp [mkP0, wirePred]

private theorem mkP0_wt (f : SampFn pqPrfMkIface) (g : (reSampI pqPrfMkIface f).Tag)
    (x : ((reSampI pqPrfMkIface f).dom g).denote) (h : mkP0 f (.inr ⟨g, x⟩) = true) :
    1 ≤ wtMkPrf g := by
  rcases g with _ | _
  · simp [mkP0, wirePred, WireIso.WireSec.reSamp, pqPrfMkWireSecW, mkChalPreds] at h
  · exact le_rfl

private theorem ql_to_qb {ι : Type} {spec : OracleSpec ι} {α : Type}
    {P : spec.Domain → Bool} {Post : α → ℕ → Prop} {oa : OracleComp spec α} {n : ℕ}
    (h : QueriesLeave P Post oa n) : IsQueryBoundP oa (fun q => P q = true) n := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure a => exact isQueryBoundP_pure _ _ n
  | query_bind q k ih =>
      simp only [QueriesLeave, OracleComp.construct_query_bind] at h
      rw [OracleComp.isQueryBoundP_query_bind_iff]
      by_cases hP : P q = true
      · simp only [hP, not_true_eq_false, false_or, ↓reduceIte] at h ⊢
        exact ⟨h.1, fun u => ih u (h.2 u)⟩
      · have hPf := Bool.eq_false_iff.mpr hP
        simp only [hPf, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte, true_and] at h ⊢
        exact fun u => ih u (h u)

private theorem ql_bind {ι : Type} {spec : OracleSpec ι} {α β : Type}
    {P : spec.Domain → Bool} {Mid : α → ℕ → Prop} {Post : β → ℕ → Prop}
    {oa : OracleComp spec α} {ob : α → OracleComp spec β} {n : ℕ}
    (h1 : QueriesLeave P Mid oa n)
    (h2 : ∀ a r, Mid a r → QueriesLeave P Post (ob a) r) :
    QueriesLeave P Post (oa >>= ob) n := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure a => simpa only [pure_bind] using h2 a n h1
  | query_bind q k ih =>
      simp only [QueriesLeave, OracleComp.construct_query_bind] at h1
      rw [bind_assoc]
      simp only [QueriesLeave, OracleComp.construct_query_bind]
      by_cases hP : P q = true
      · simp only [hP, ↓reduceIte] at h1 ⊢
        exact ⟨h1.1, fun u => ih u (h1.2 u)⟩
      · have hPf := Bool.eq_false_iff.mpr hP
        simp only [hPf, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        exact fun u => ih u (h1 u)

private theorem ql_mono {ι : Type} {spec : OracleSpec ι} {α : Type}
    {P : spec.Domain → Bool} {Post₁ Post₂ : α → ℕ → Prop}
    (hImp : ∀ a r, Post₁ a r → Post₂ a r) {oa : OracleComp spec α} {n : ℕ}
    (h : QueriesLeave P Post₁ oa n) : QueriesLeave P Post₂ oa n :=
  bind_pure oa ▸ ql_bind h (fun a r ha => hImp a r ha)

private theorem ql_map {ι : Type} {spec : OracleSpec ι} {α β : Type}
    {P : spec.Domain → Bool} {Post : β → ℕ → Prop} (f : α → β)
    {oa : OracleComp spec α} {n : ℕ}
    (h : QueriesLeave P (fun a r => Post (f a) r) oa n) : QueriesLeave P Post (f <$> oa) n := by
  rw [map_eq_bind_pure_comp]; exact ql_bind h (fun _ _ hr => hr)

private theorem ql_of_bound {ι : Type} {spec : OracleSpec ι} {α : Type}
    {P : spec.Domain → Bool} {oa : OracleComp spec α} {k n : ℕ}
    (hB : IsQueryBoundP oa (fun q => P q = true) k) (hkn : k ≤ n) :
    QueriesLeave P (fun a r => a ∈ support oa ∧ n - k ≤ r) oa n := by
  induction oa using OracleComp.inductionOn generalizing k n with
  | pure a => exact ⟨by simp, Nat.sub_le n k⟩
  | query_bind q f ih =>
      rw [OracleComp.isQueryBoundP_query_bind_iff] at hB
      simp only [QueriesLeave, OracleComp.construct_query_bind]
      by_cases hP : P q = true
      · simp only [hP, not_true_eq_false, false_or, ↓reduceIte] at hB ⊢
        refine ⟨by omega, fun u => ql_mono (fun a r ⟨ha, hr⟩ => ⟨?_, by omega⟩) (ih u (hB.2 u) (by omega))⟩
        rw [mem_support_bind_iff]; exact ⟨u, by simp, ha⟩
      · have hPf := Bool.eq_false_iff.mpr hP
        simp only [hPf, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte, true_and] at hB ⊢
        intro u
        refine ql_mono (fun a r ⟨ha, hr⟩ => ⟨?_, hr⟩) (ih u (hB u) hkn)
        rw [mem_support_bind_iff]; exact ⟨u, by simp, ha⟩

private theorem ql_of_zero {ι : Type} {spec : OracleSpec ι} {α : Type}
    {P : spec.Domain → Bool} {oa : OracleComp spec α} {n : ℕ}
    (hB : IsQueryBoundP oa (fun q => P q = true) 0) :
    QueriesLeave P (fun a r => a ∈ support oa ∧ n ≤ r) oa n := by
  simpa only [Nat.sub_zero] using ql_of_bound hB (Nat.zero_le n)

private theorem wireEval_mk_qb (f : SampFn pqPrfMkIface) {Γ : List (Ty pqAtomicSig)}
    {t : Ty pqAtomicSig} (c : Comp pqAtomicOps pqPrfMkIface Γ t) (ρ : Env Γ) :
    IsQueryBoundP (wireEval (reSampC f (canonPrfMkC tightWidths c)) ρ)
      (fun q => mkP0 f q = true) (c.queries wtMkPrf (fun _ => 0)) := by
  have h1 := wireEval_weighted_queryBound (J := reSampI pqPrfMkIface f)
    (P := fun q => mkP0 f q = true) wtMkPrf (mkP0_inl f) (mkP0_wt f)
    (reSampC f (canonPrfMkC tightWidths c)) ρ
  have hq : (reSampC f (canonPrfMkC tightWidths c)).queries (I := reSampI pqPrfMkIface f)
      wtMkPrf (fun _ => 0) = c.queries wtMkPrf (fun _ => 0) :=
    (queries_reSampC (I := pqPrfMkIface) (f := f) wtMkPrf (fun _ => 0) _).trans
      (canonPrfMkC_queries tightWidths (fun _ => rfl) (fun _ => rfl) c)
  rwa [hq] at h1

private theorem ql_wireEval_mk (f : SampFn pqPrfMkIface) {Γ : List (Ty pqAtomicSig)}
    {t : Ty pqAtomicSig} (c : Comp pqAtomicOps pqPrfMkIface Γ t) (ρ : Env Γ) {k n : ℕ}
    (hk : c.queries wtMkPrf (fun _ => 0) ≤ k) (hkn : k ≤ n) :
    QueriesLeave (mkP0 f)
      (fun a r => a ∈ support (wireEval (reSampC f (canonPrfMkC tightWidths c)) ρ) ∧ n - k ≤ r)
      (wireEval (reSampC f (canonPrfMkC tightWidths c)) ρ) n :=
  ql_of_bound ((wireEval_mk_qb f c ρ).mono hk) hkn

private theorem canonPrfMkQ_compRename {Δ₁ Δ₂ : List (Ty pqAtomicSig)}
    (ξ : ∀ {a}, Var Δ₁ a → Var Δ₂ a) (g : pqPrfMkIface.Tag)
    (e : Expr pqAtomicOps Δ₁ (pqPrfMkIface.dom g)) :
    canonPrfMkQuery tightWidths g (exprRename ξ e) =
      compRename ξ (canonPrfMkQuery tightWidths g e) := by
  rcases g with t0 | s0
  · rcases t0 with t1 | t1
    · cases t1 with
      | sigSign _ | sigVerify _ => simp only [canonPrfMkQuery, canonAuthPTagQuery, compRename, widenSigDom_exprRename]
      | hkdfDerive96 _ => simp only [canonPrfMkQuery, canonAuthPTagQuery, compRename, widenPBE_exprRename]
      | _ => rfl
    · cases t1 with
      | rootCreateChain | chainKdfSeed | chainKdfNext => rfl
      | deriveMsgKeys _ => simp only [canonPrfMkQuery, canonAuthPTagQuery, compRename, widenDmkDom_exprRename]
      | spqrInitSend _ _ =>
          dsimp only [canonPrfMkQuery, canonAuthPTagQuery]; split_ifs with h
          · obtain ⟨rfl, rfl⟩ := h; rfl
          · simp only [compRename, exprRename, liftRen, widenPBE_exprRename]
      | spqrInitRecv _ _ =>
          dsimp only [canonPrfMkQuery, canonAuthPTagQuery]; split_ifs with hp
          · subst hp; simp only [compRename, widenSpqrRecvDom_exprRename]
          · simp only [compRename, exprRename, liftRen, widenSpqrRecvDom_exprRename, widenPBE_exprRename]
      | aeadEnc _ _ _ =>
          dsimp only [canonPrfMkQuery, canonAuthPTagQuery]; split_ifs with hc
          · subst hc; simp only [compRename, widenAeadDom_exprRename]
          · simp only [compRename, exprRename, liftRen, widenAeadDom_exprRename, widenPBE_exprRename]
      | aeadDec _ _ _ =>
          dsimp only [canonPrfMkQuery, canonAuthPTagQuery]; split_ifs with hm
          · subst hm; simp only [compRename, widenAeadDom_exprRename]
          · simp only [compRename, exprRename, liftRen, widenAeadDom_exprRename, widenPBE_exprRename]
  · dsimp only [canonPrfMkQuery, canonSaltE, compRename, exprRename]
    rw [widenPBE_exprRename, widenPBE_exprRename]; rfl

private theorem reSamp_canonPrfMk_compRename (f : SampFn pqPrfMkIface)
    {Δ₁ Δ₂ : List (Ty pqAtomicSig)} {τ : Ty pqAtomicSig}
    (ξ : ∀ {a}, Var Δ₁ a → Var Δ₂ a) (c0 : Comp pqAtomicOps pqPrfMkIface Δ₁ τ) :
    reSampC f (canonPrfMkC tightWidths (compRename ξ c0)) =
      compRename ξ (reSampC f (canonPrfMkC tightWidths c0)) := by
  have hM : ∀ {Δ₁ Δ₂ : List (Ty pqAtomicSig)} {τ : Ty pqAtomicSig}
      (ξ : ∀ {a}, Var Δ₁ a → Var Δ₂ a) (c0 : Comp pqAtomicOps pqPrfMkIface Δ₁ τ),
      canonPrfMkC tightWidths (compRename ξ c0) = compRename ξ (canonPrfMkC tightWidths c0) := by
    intro Δ₁ Δ₂ τ ξ c0
    induction c0 generalizing Δ₂ with
    | ret _ | sample _ _ => rfl
    | query g e => exact canonPrfMkQ_compRename ξ g e
    | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
        simp only [canonPrfMkC, mapQueryComp, compRename] at ih1 ih2 ⊢; rw [ih1, ih2]
    | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
    | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
        simp only [canonPrfMkC, mapQueryComp, compRename] at ih ⊢; rw [ih]
  exact (congrArg (reSampC f) (hM ξ c0)).trans (reSampC_compRename_gen f ξ _)

private theorem wireEval_reSamp_canonPrfMk_rename (f : SampFn pqPrfMkIface)
    {Δ₁ Δ₂ : List (Ty pqAtomicSig)} {τ : Ty pqAtomicSig}
    (ξ : ∀ {a}, Var Δ₁ a → Var Δ₂ a) (c0 : Comp pqAtomicOps pqPrfMkIface Δ₁ τ)
    (ρ : Env Δ₁) (ρ' : Env Δ₂) (hρ : ∀ {a} (v : Var Δ₁ a), ρ'.get (ξ v) = ρ.get v) :
    wireEval (reSampC f (canonPrfMkC tightWidths (compRename ξ c0))) ρ' =
      wireEval (reSampC f (canonPrfMkC tightWidths c0)) ρ :=
  (congrArg (fun k => wireEval k ρ') (reSamp_canonPrfMk_compRename f ξ c0)).trans
    (wireEval_rename _ ξ ρ ρ' hρ)

private theorem wireEval_reSamp_canonPrfMk_shadowArmC (f : SampFn pqPrfMkIface)
    {a σR sh r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (arm : Comp pqAtomicOps pqPrfMkIface (a :: σR :: Γ) (.prod r σR))
    (xv : a.denote) (st : (Ty.prod σR sh).denote) (ρ : Env Γ) :
    wireEval (reSampC f (canonPrfMkC tightWidths (shadowArmC arm))) (.cons xv (.cons st ρ)) =
      (wireEval (reSampC f (canonPrfMkC tightWidths arm)) (.cons xv (.cons st.1 ρ)) >>=
        fun (r0 : r.denote × σR.denote) => pure (r0.1, (r0.2, st.2))) := by
  dsimp only [shadowArmC, canonPrfMkC, mapQueryComp, reSampC, wireEval, Expr.eval, Env.get]
  simp only [pure_bind]
  exact congrArg (fun m => m >>= fun (r0 : r.denote × σR.denote) => pure (r0.1, (r0.2, st.2)))
    (wireEval_reSamp_canonPrfMk_rename f _ arm _ _ fun {_} v => by cases v with | zero => rfl | succ v => cases v <;> rfl)

private theorem wireEval_reSamp_canonPrfMk_shadowBindC (f : SampFn pqPrfMkIface)
    {a σR sh t r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (pre : Comp pqAtomicOps pqPrfMkIface (a :: σR :: sh :: Γ) (.prod t sh))
    (post : Comp pqAtomicOps pqPrfMkIface (t :: a :: σR :: Γ) (.prod r σR))
    (xv : a.denote) (st : (Ty.prod σR sh).denote) (ρ : Env Γ) :
    wireEval (reSampC f (canonPrfMkC tightWidths (shadowBindC pre post))) (.cons xv (.cons st ρ)) =
      (wireEval (reSampC f (canonPrfMkC tightWidths pre)) (.cons xv (.cons st.1 (.cons st.2 ρ))) >>=
        fun (p : t.denote × sh.denote) =>
          wireEval (reSampC f (canonPrfMkC tightWidths post)) (.cons p.1 (.cons xv (.cons st.1 ρ))) >>=
            fun (q0 : r.denote × σR.denote) => pure (q0.1, (q0.2, p.2))) := by
  dsimp only [shadowBindC, canonPrfMkC, mapQueryComp, reSampC, wireEval, Expr.eval, Env.get]
  simp only [pure_bind]
  refine (congrArg (fun m => m >>= _) (wireEval_reSamp_canonPrfMk_rename f (shPreRen (σH := .prod σR sh))
    pre (.cons xv (.cons st.1 (.cons st.2 ρ))) (.cons st.2 (.cons st.1 (.cons xv (.cons st ρ))))
    fun {_} v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v <;> rfl)).trans ?_
  congr 1; ext p
  exact congrArg (fun m => m >>= fun (q0 : r.denote × σR.denote) => pure (q0.1, (q0.2, p.2)))
    (wireEval_reSamp_canonPrfMk_rename f (shPostRen (p := .prod t sh) (sh := sh) (σH := .prod σR sh))
      post (.cons p.1 (.cons xv (.cons st.1 ρ)))
      (.cons p.1 (.cons p (.cons st.2 (.cons st.1 (.cons xv (.cons st ρ))))))
      fun {_} v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v <;> rfl)

private theorem wireEval_reSamp_canonPrfMk_liftM5Comp1 (f : SampFn pqPrfMkIface)
    {a r : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ) :
    wireEval (reSampC f (canonPrfMkC tightWidths (liftM5Comp1 tlPrfMk c e))) ρ =
      wireEval (reSampC f (canonPrfMkC tightWidths (mapComp tlPrfMk c))) (.cons (e.eval ρ) .nil) := by
  dsimp only [liftM5Comp1, canonPrfMkC, mapQueryComp, reSampC, wireEval]; simp only [pure_bind]
  exact wireEval_reSamp_canonPrfMk_rename f _ (mapComp tlPrfMk c) (.cons (e.eval ρ) .nil)
    (.cons (e.eval ρ) ρ) fun {_} v => by cases v with | zero => rfl | succ v => nomatch v

private noncomputable def dispMkEval (S : Setup) {σ out : Ty pqAtomicSig}
    (f : SampFn pqPrfMkIface) (ρ : Env [σ, (authCodec S).Q])
    (a0 a1 : Comp pqAtomicOps pqPrfMkIface [.nat, σ, (authCodec S).Q] out)
    (a2 : Comp pqAtomicOps pqPrfMkIface [.prod .nat .nat, σ, (authCodec S).Q] out)
    (a3 : Comp pqAtomicOps pqPrfMkIface [.prod .nat (.prod .nat .nat), σ, (authCodec S).Q] out)
    (a4 a5 : Comp pqAtomicOps pqPrfMkIface [authSendQAtomicTy, σ, (authCodec S).Q] out)
    (a6 a7 : Comp pqAtomicOps pqPrfMkIface [authRecvQAtomicTy, σ, (authCodec S).Q] out)
    (a8 : Comp pqAtomicOps pqPrfMkIface [PB 192, σ, (authCodec S).Q] out)
    (a9 : Comp pqAtomicOps pqPrfMkIface [.prod (PB 32) (PB 32), σ, (authCodec S).Q] out)
    (a10 : Comp pqAtomicOps pqPrfMkIface [.unit, σ, (authCodec S).Q] out)
    (a11 : Comp pqAtomicOps pqPrfMkIface [PB 32, σ, (authCodec S).Q] out)
    (qv : (authCodec S).Q.denote) :
    OracleComp (unifSpec + wireSpec (reSampI pqPrfMkIface f)) out.denote :=
  match qv with
  | .inl x => wireEval (reSampC f (canonPrfMkC tightWidths a0)) (.cons x ρ)
  | .inr (.inl x) => wireEval (reSampC f (canonPrfMkC tightWidths a1)) (.cons x ρ)
  | .inr (.inr (.inl x)) => wireEval (reSampC f (canonPrfMkC tightWidths a2)) (.cons x ρ)
  | .inr (.inr (.inr (.inl x))) => wireEval (reSampC f (canonPrfMkC tightWidths a3)) (.cons x ρ)
  | .inr (.inr (.inr (.inr (.inl x)))) => wireEval (reSampC f (canonPrfMkC tightWidths a4)) (.cons x ρ)
  | .inr (.inr (.inr (.inr (.inr (.inl x))))) => wireEval (reSampC f (canonPrfMkC tightWidths a5)) (.cons x ρ)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))) => wireEval (reSampC f (canonPrfMkC tightWidths a6)) (.cons x ρ)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))) => wireEval (reSampC f (canonPrfMkC tightWidths a7)) (.cons x ρ)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))) => wireEval (reSampC f (canonPrfMkC tightWidths a8)) (.cons x ρ)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))))) => wireEval (reSampC f (canonPrfMkC tightWidths a9)) (.cons x ρ)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))))) => wireEval (reSampC f (canonPrfMkC tightWidths a10)) (.cons x ρ)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr x)))))))))) => wireEval (reSampC f (canonPrfMkC tightWidths a11)) (.cons x ρ)

private theorem dispMk_elim (S : Setup) {σ out : Ty pqAtomicSig}
    (f : SampFn pqPrfMkIface) (st : σ.denote) (q : (authCodec S).Q.denote)
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11)
    {P : OracleComp (unifSpec + wireSpec (reSampI pqPrfMkIface f)) out.denote → Prop}
    (h : P (dispMkEval S f (.cons st (.cons q .nil)) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 q)) :
    P (wireEval (reSampC f (canonPrfMkC tightWidths
        (dispatchAuthQ (Γ := [σ, (authCodec S).Q]) (out := out) (.var (.succ .zero))
          a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11))) (.cons st (.cons q .nil))) := by
  have hEq : wireEval (reSampC f (canonPrfMkC tightWidths
        (dispatchAuthQ (Γ := [σ, (authCodec S).Q]) (out := out) (.var (.succ .zero))
          a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11))) (.cons st (.cons q .nil)) =
      dispMkEval S f (.cons st (.cons q .nil)) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 q := by
    dsimp only [dispatchAuthQ, dispMkEval, canonPrfMkC, mapQueryComp, reSampC, wireEval, Expr.eval, Env.get]
    rcases q with x | x | x | x | x | x | x | x | x | x | x | x
    · rfl
    all_goals
      dsimp only [wireEval, Expr.eval, Env.get, ReductionDsl.Expr.v0]
      exact wireEval_reSamp_canonPrfMk_rename f _ _ (.cons x (.cons st (.cons _ .nil))) _
        fun {_} v => by cases v <;> rfl
  exact hEq.symm ▸ h

private theorem liftPrimComp_queries_zero_loc {Γ t}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ t) :
    (liftPrimComp (C := _root_.SignalPqxdh.LegacyCosted.msgKeyPrfOracle) c).queries legacyMkWt (fun _ => 0) = 0 := by
  induction c with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind _ _ ih1 ih2 => simp only [liftPrimComp, Comp.queries, ih1, ih2]
  | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      simp only [liftPrimComp, Comp.queries, ih1, ih2, max_self]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
      simp only [liftPrimComp, Comp.queries, ih, Nat.mul_zero]

private theorem compQueries_wtMkPrf_zero_of_rec {Γ t} (c : Comp pqAtomicOps pqPrfMkIface Γ t)
    (h : compQPredRec pqPrfMkIface (fun g => decide (wtMkPrf g = 0)) c = true) :
    c.queries wtMkPrf (fun _ => 0) = 0 :=
  compQueries_zero_of_queriesIn c
    (QueriesIn.mono (fun _ hg => of_decide_eq_true hg) c (queriesIn_of_compQPredFast _ _ c h))

private theorem mapComp_tlPrfMk_wt_le {Γ : List PT} {t : PT} (c : Comp pqxdhOps mkI0 Γ t) :
    (mapComp tlPrfMk c).queries wtMkPrf (fun _ => 0) ≤ c.queries legacyMkWt (fun _ => 0) :=
  mapComp_queries_le tlPrfMk legacyMkWt (fun _ => 0) wtMkPrf
    (fun g _ => by
      rcases g with t | _
      · cases t
        all_goals rfl
      · rfl) c

private theorem liftM5PrimChal1_queries_zero {a r : PT}
    (c : Comp pqxdhOps primI0 [a] r) {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) :
    (liftM5PrimChal1 tlPrfMk c e).queries wtMkPrf (fun _ => 0) = 0 := by
  dsimp only [liftM5PrimChal1, liftM5Comp1, Comp.queries]
  exact (Nat.zero_add _).trans ((compRename_queries _ _ _ _).trans
    (Nat.eq_zero_of_le_zero ((mapComp_tlPrfMk_wt_le _).trans (liftPrimComp_queries_zero_loc c).le)))

/-- Unified potential-based `QueriesLeave` loop invariant for both `mkRecv` (`pot = 0`) and `mkSend`. -/
private theorem mk_loop_ql {S : Setup} {σ : Ty pqAtomicSig} (f : SampFn pqPrfMkIface)
    (pot : σ.denote → ℕ)
    (cHdl : Comp pqAtomicOps (reSampI pqPrfMkIface f) [σ, (authCodec S).Q] (.prod (authCodec S).R σ))
    (hStep : ∀ st t recvRem r, pot st + recvRem ≤ r → (isAuthRecvQuery (.inr t) → 1 ≤ recvRem) →
      QueriesLeave (mkP0 f)
        (fun (p : ((authCodec S).R.prod σ).denote) r' =>
          pot p.2 + (if isAuthRecvQuery (.inr t) then recvRem - 1 else recvRem) ≤ r')
        (wireEval cHdl (.cons st (.cons ((authCodec S).qenc t) .nil))) r)
    (m : OracleComp (unifSpec + authSpec S) Bool) :
    ∀ (recvRem r : ℕ) (st : σ.denote),
      IsQueryBoundP m isAuthRecvQuery recvRem → pot st + recvRem ≤ r →
      QueriesLeave (mkP0 f) (fun _ _ => True)
        ((simulateQ (wireHandlerImpl (C := authCodec S) cHdl) m).run st) r := by
  induction m using OracleComp.inductionOn with
  | pure _ => intro _ _ _ _ _; trivial
  | query_bind q k ih =>
      intro recvRem r st hRecv hle
      rw [OracleComp.isQueryBoundP_query_bind_iff] at hRecv
      rcases q with u | t
      · have hrun : (simulateQ (wireHandlerImpl (C := authCodec S) cHdl)
            (liftM ((unifSpec + authSpec S).query (.inl u)) >>= k)).run st =
            ((liftM ((unifSpec + wireSpec (reSampI pqPrfMkIface f)).query (.inl u)) : OracleComp _ _) >>=
              fun a => (simulateQ (wireHandlerImpl (C := authCodec S) cHdl) (k a)).run st) := by
          simp [wireHandlerImpl, StateT.run_bind, StateT.run_lift]
        rw [hrun]
        have hnot : ¬isAuthRecvQuery (S := S) (.inl u) := fun h => by simp [isAuthRecvQuery] at h
        simp only [hnot, not_false_eq_true, true_or, true_and] at hRecv
        refine ql_bind (ql_of_zero ?_) (fun a r' ⟨_, hr'⟩ => ih a recvRem r' st (hRecv a) (le_trans hle hr'))
        rw [OracleComp.isQueryBoundP_query_iff]; intro hP; exact absurd hP (mkP0_inl f u)
      · have hrun : (simulateQ (wireHandlerImpl (C := authCodec S) cHdl)
            (liftM ((unifSpec + authSpec S).query (.inr t)) >>= k)).run st =
            (((fun p => ((authCodec S).rdec t p.1, p.2)) <$>
              wireEval cHdl (.cons st (.cons ((authCodec S).qenc t) .nil))) >>=
              fun v => (simulateQ (wireHandlerImpl (C := authCodec S) cHdl) (k v.1)).run v.2) := by
          simp [wireHandlerImpl, StateT.run_bind, StateT.run_mk]
        rw [hrun]
        refine ql_bind (ql_map
          (Post := fun v r' => pot v.2 + (if isAuthRecvQuery (.inr t) then recvRem - 1 else recvRem) ≤ r')
          (fun p : ((authCodec S).R.prod σ).denote => ((authCodec S).rdec t p.1, p.2))
          (hStep st t recvRem r hle (fun hr => by
            simp only [hr, not_true_eq_false, false_or] at hRecv
            exact hRecv.1))) fun v r' hr' => ?_
        by_cases hr : isAuthRecvQuery (.inr t)
        · simp only [hr, not_true_eq_false, false_or] at hRecv
          simp only [hr, ↓reduceIte] at hr'
          exact ih v.1 (recvRem - 1) r' v.2 (hRecv.2 v.1) hr'
        · simp only [hr, not_false_eq_true, true_or, true_and] at hRecv
          simp only [hr, ↓reduceIte] at hr'
          exact ih v.1 recvRem r' v.2 (hRecv v.1) hr'

private theorem mk_wireRedR_queryCaps_of {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n)
    (R : CostedReduction pqAtomicOps pqPrfMkIface (authSpec S) (authCodec S) .unit .unit .bool .bool)
    (pot : R.σ.denote → ℕ) (hPot : ∀ s, pot s ≤ 1)
    (hInit0 : R.init.queries wtMkPrf (fun _ => 0) = 0)
    (hFin0 : R.finish.queries wtMkPrf (fun _ => 0) = 0)
    (hStep : ∀ (f : SampFn pqPrfMkIface) st t recvRem r,
      pot st + recvRem ≤ r → (isAuthRecvQuery (.inr t) → 1 ≤ recvRem) →
      QueriesLeave (mkP0 f)
        (fun (p : ((authCodec S).R.prod R.σ).denote) r' =>
          pot p.2 + (if isAuthRecvQuery (.inr t) then recvRem - 1 else recvRem) ≤ r')
        (wireEval (reSampC f (canonPrfMkC tightWidths R.handle))
          (.cons st (.cons ((authCodec S).qenc t) .nil))) r)
    (hPrim : R.totalQueries authChalIfacePrimQueryWeight samplerZeroQueryWeight b.q_total ≤
      primQueryBudget S b)
    {oa : OracleComp (unifSpec + authSpec S) Bool}
    (hAdv : AdvGameBounded (authGame S) b.q_total (authKindCounts b) n oa)
    (hOK : AuthAdvOK S b oa) :
    ∀ j : Fin 2,
      IsQueryBoundP
        (wireRedR (reSampR (pqBaseSampFn w (pos64 hs.1.1)) (canonPrfMkR tightWidths R)) (fun _ => oa) ())
        (fun q => wirePred ((pqPrfMkWireSecW tightWidths).reSamp (pqBaseSampFn w (pos64 hs.1.1)))
          (mkChalPreds j) q = true)
        (![S.N_recv_tot + 1, primQueryBudget S b] j) := by
  intro j; fin_cases j
  · set f := pqBaseSampFn w (pos64 hs.1.1)
    dsimp only [Matrix.cons_val_zero]
    refine ql_to_qb (P := mkP0 f) (Post := fun _ _ => True) ?_
    have hWR : wireRedR (reSampR f (canonPrfMkR tightWidths R)) (fun _ => oa) () =
        wireRed (aOut := Bool) (wireEval (reSampC f (canonPrfMkC tightWidths R.init)) (.cons () .nil))
          (wireHandlerImpl (C := authCodec S) (reSampC f (canonPrfMkC tightWidths R.handle)))
          (fun s bv => wireEval (reSampC f (canonPrfMkC tightWidths R.finish)) (.cons s (.cons bv .nil)))
          (fun _ => oa) := rfl
    rw [hWR]
    unfold wireRed
    have hI := wireEval_mk_qb f R.init (.cons () .nil); rw [hInit0] at hI
    refine ql_bind (ql_of_zero hI) fun initRes r1 ⟨_, hr1⟩ => ?_
    have hP0 := hPot initRes.2
    change S.N_recv_tot + 1 ≤ r1 at hr1
    refine ql_bind (mk_loop_ql f pot _ (hStep f) oa S.N_recv_tot r1 initRes.2 hOK.2.2.1 (by omega))
      fun res r2 _ => ?_
    have hF := wireEval_mk_qb f R.finish (.cons res.2 (.cons res.1 .nil)); rw [hFin0] at hF
    exact ql_mono (fun _ _ _ => trivial) (ql_of_zero hF)
  · exact (mk_prim_queryBound_of_prog (pqBaseSampFn w (pos64 hs.1.1)) R hPrim oa hAdv.1 ()).mono le_rfl

/-! ### Part A: `m5MkRecv_wireRedR_queryCaps` -/

private noncomputable def mkChalQOpt {Γ : List PT} {t : PT} :
    Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface Γ t → Option ℕ
  | .ret _ => some 0
  | .bind c k => match mkChalQOpt c, mkChalQOpt k with | some a, some b => some (a + b) | _, _ => none
  | .ite _ c d => match mkChalQOpt c, mkChalQOpt d with | some a, some b => some (max a b) | _, _ => none
  | .caseOpt _ n s => match mkChalQOpt n, mkChalQOpt s with | some a, some b => some (max a b) | _, _ => none
  | .caseSum _ l r => match mkChalQOpt l, mkChalQOpt r with | some a, some b => some (max a b) | _, _ => none
  | .sample _ _ => some 0
  | .query g _ => match g with | .inl _ => some 0 | .inr _ => some 1
  | .iter _ _ b => if mkChalQOpt b == some 0 then some 0 else none
  | .findM _ _ b => if mkChalQOpt b == some 0 then some 0 else none
  | .anyM _ _ b => if mkChalQOpt b == some 0 then some 0 else none
  | .mapM _ _ b => if mkChalQOpt b == some 0 then some 0 else none
  | .consumeFirstM _ _ p _ => if mkChalQOpt p == some 0 then some 0 else none
  | .foldM _ _ _ b => if mkChalQOpt b == some 0 then some 0 else none

private theorem queries_le_of_mkChalQOpt {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface Γ t) {k : ℕ}
    (h : mkChalQOpt c = some k) : c.queries legacyMkWt (fun _ => 0) ≤ k := by
  induction c generalizing k with
  | ret _ => cases h; exact le_rfl
  | bind c1 c2 ih1 ih2 =>
    dsimp only [mkChalQOpt] at h
    cases h1 : mkChalQOpt c1 <;> rw [h1] at h <;> cases h2 : mkChalQOpt c2 <;> rw [h2] at h <;> cases h
    exact Nat.add_le_add (ih1 h1) (ih2 h2)
  | ite _ c1 c2 ih1 ih2 | caseOpt _ c1 c2 ih1 ih2 | caseSum _ c1 c2 ih1 ih2 =>
    dsimp only [mkChalQOpt] at h
    cases h1 : mkChalQOpt c1 <;> rw [h1] at h <;> cases h2 : mkChalQOpt c2 <;> rw [h2] at h <;> cases h
    exact max_le_max (ih1 h1) (ih2 h2)
  | sample _ _ => cases h; exact le_rfl
  | query g _ => cases g <;> (cases h; exact le_rfl)
  | iter _ _ b ihb | findM _ _ b ihb | anyM _ _ b ihb | mapM _ _ b ihb
  | consumeFirstM _ _ b _ ihb | foldM _ _ _ b ihb =>
    dsimp only [mkChalQOpt] at h
    split at h
    · next hb =>
      cases h
      have h0 := ihb (beq_iff_eq.mp hb)
      change _ * b.queries legacyMkWt (fun _ => 0) ≤ 0
      rw [Nat.le_zero.mp h0, Nat.mul_zero]
    · cases h

private theorem m5SlotRecvChalClosedHC_queries_le (S : Setup) (F : AuthKindFuels) (opk : Bool)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ _) :
    (liftM5Comp1 tlPrfMk (m5SlotRecvChalClosedHC S F.K_on F.K_ro opk) e).queries
      wtMkPrf (fun _ => 0) ≤ 1 := by
  dsimp only [liftM5Comp1, Comp.queries]
  refine (Nat.zero_add _).trans_le ((compRename_queries _ _ _ _).trans_le
    ((mapComp_tlPrfMk_wt_le _).trans ?_))
  cases opk <;> exact queries_le_of_mkChalQOpt _ (by krfl)

private theorem wireEval_reSamp_canonPrfMk_ite (f : SampFn pqPrfMkIface)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (b : Expr pqAtomicOps Γ .bool) (c d : Comp pqAtomicOps pqPrfMkIface Γ t) (ρ : Env Γ) :
    wireEval (reSampC f (canonPrfMkC tightWidths (.ite b c d))) ρ =
      if b.eval ρ = true then wireEval (reSampC f (canonPrfMkC tightWidths c)) ρ
      else wireEval (reSampC f (canonPrfMkC tightWidths d)) ρ := rfl

private theorem mkRecv_handle_chal_le (S : Setup) (F : AuthKindFuels) (f : SampFn pqPrfMkIface)
    (st : m5SlotShadowStHTy.denote) (t : AuthQuery S) :
    IsQueryBoundP
      (wireEval (reSampC f (canonPrfMkC tightWidths (prfMkRecvKindHandleCH S F)))
        (.cons st (.cons ((authCodec S).qenc t) .nil)))
      (fun q => mkP0 f q = true) (if isAuthRecvQuery (.inr t) then 1 else 0) := by
  unfold prfMkRecvKindHandleCH
  rw [wireEval_reSamp_canonPrfMk_ite]
  by_cases hHalt : (slotHaltedAtomE (.fst .v0)).eval (.cons st (.cons ((authCodec S).qenc t) .nil)) = true
  · simp only [hHalt, ↓reduceIte]; exact isQueryBoundP_pure _ _ _
  · simp only [hHalt]
    refine dispMk_elim S f st ((authCodec S).qenc t) _ _ _ _ _ _ _ _ _ _ _ _
      (P := fun oa => IsQueryBoundP oa (fun q => mkP0 f q = true) (if isAuthRecvQuery (.inr t) then 1 else 0)) ?_
    have hqLe : ∀ {A : Ty pqAtomicSig} (arm : Comp pqAtomicOps pqPrfMkIface [A, m5SlotShadowStHTy, (authCodec S).Q]
          (.prod (authCodec S).R m5SlotShadowStHTy)) (a : A.denote) (k : ℕ),
        arm.queries wtMkPrf (fun _ => 0) ≤ k →
        IsQueryBoundP (wireEval (reSampC f (canonPrfMkC tightWidths arm))
          (.cons a (.cons st (.cons ((authCodec S).qenc t) .nil)))) (fun q => mkP0 f q = true) k :=
      fun arm a _ hle => (wireEval_mk_qb f arm _).mono hle
    cases t with
    | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | roQuery _ | roRootQuery _ _
    | revealDhSecrets | registerKey _ =>
        dsimp only [dispMkEval, authCodec, _root_.SignalPqxdh.Costed.authQenc, isAuthRecvQuery]
        simp only [↓reduceIte]
        refine hqLe _ _ 0 ?_
        exact ((shadowArmC_queries_loc wtMkPrf (fun _ => 0) _).trans
          (compQueries_wtMkPrf_zero_of_rec _ (by as_aux_lemma => krfl))).le
    | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ =>
        dsimp only [dispMkEval, authCodec, _root_.SignalPqxdh.Costed.authQenc, isAuthRecvQuery]
        simp only [↓reduceIte]
        refine hqLe _ _ 0 ?_
        exact ((shadowBindC_queries_loc wtMkPrf (fun _ => 0) _ _).trans
          (congrArg₂ (· + ·) (liftM5PrimChal1_queries_zero (m5SlotSendClosedHC S F.K_on F.K_ro _) _)
            (compQueries_wtMkPrf_zero_of_rec _ (by as_aux_lemma => krfl)))).le
    | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ =>
        dsimp only [dispMkEval, authCodec, _root_.SignalPqxdh.Costed.authQenc, isAuthRecvQuery]
        simp only [↓reduceIte]
        refine hqLe _ _ 1 ?_
        exact (shadowBindC_queries_loc wtMkPrf (fun _ => 0) _ _).trans_le
          (Nat.add_le_add (m5SlotRecvChalClosedHC_queries_le S F _ _)
            (compQueries_wtMkPrf_zero_of_rec _ (by as_aux_lemma => krfl)).le)

theorem m5MkRecv_wireRedR_queryCaps {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) {oa : OracleComp (unifSpec + authSpec S) Bool}
    (hAdv : AdvGameBounded (authGame S) b.q_total (authKindCounts b) n oa)
    (hOK : AuthAdvOK S b oa) :
    ∀ j : Fin 2,
      IsQueryBoundP
        (wireRedR (reSampR (pqBaseSampFn w (pos64 hs.1.1))
          (canonPrfMkR tightWidths (prfMkRecv1KeyKindProgH S b))) (fun _ => oa) ())
        (fun q => wirePred ((pqPrfMkWireSecW tightWidths).reSamp (pqBaseSampFn w (pos64 hs.1.1)))
          (mkChalPreds j) q = true)
        (![S.N_recv_tot + 1, primQueryBudget S b] j) :=
  mk_wireRedR_queryCaps_of hs (prfMkRecv1KeyKindProgH S b) (fun _ => 0) (fun _ => Nat.zero_le 1)
    (by dsimp only [prfMkRecv1KeyKindProgH, prfMkRecvKindInitCH, shadowInitC, Comp.queries]
        exact compQueries_wtMkPrf_zero_of_rec _ (by as_aux_lemma => krfl))
    (by dsimp only [prfMkRecv1KeyKindProgH, prfMkRecvKindFinishCH, shadowFstC, Comp.queries]
        exact (Nat.zero_add _).trans ((compRename_queries _ _ _ _).trans
          (compQueries_wtMkPrf_zero_of_rec _ (by as_aux_lemma => krfl))))
    (fun f st t recvRem r hle hRecv => by
      have hB := mkRecv_handle_chal_le S (AuthKindFuels.ofBudget S b) f st t
      by_cases hr : isAuthRecvQuery (.inr t)
      · simp only [hr, ↓reduceIte] at hB ⊢
        have := hRecv hr
        exact ql_mono (fun _ _ ⟨_, h⟩ => by omega) (ql_of_bound hB (by omega))
      · simp only [hr, ↓reduceIte] at hB ⊢
        exact ql_mono (fun _ _ ⟨_, h⟩ => by omega) (ql_of_zero hB))
    (prfMkRecv1KeyKindProgH_q_prim S b) hAdv hOK

/-! ### Part B: `m5MkSend_wireRedR_queryCaps` (Potential `(if sc ≤ idx then 1 else 0) + recvRem`) -/

private def mkSendPot (st : mkSendShadowStHTy.denote) : ℕ :=
  if st.1.1.2.2.1 ≤ st.1.1.2.1 then 1 else 0

private theorem support_wireEval_mapQ_bind_loc (f : SampFn pqPrfMkIface)
    {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    {c : Comp pqAtomicOps pqPrfMkIface Γ a} {k : Comp pqAtomicOps pqPrfMkIface (a :: Γ) b}
    {ρ : Env Γ} {y : b.denote}
    (hy : y ∈ support (wireEval (reSampC f (canonPrfMkC tightWidths (.bind c k))) ρ)) :
    ∃ x ∈ support (wireEval (reSampC f (canonPrfMkC tightWidths c)) ρ),
      y ∈ support (wireEval (reSampC f (canonPrfMkC tightWidths k)) (.cons x ρ)) := by
  change y ∈ support (wireEval (reSampC f (canonPrfMkC tightWidths c)) ρ >>= fun x =>
    wireEval (reSampC f (canonPrfMkC tightWidths k)) (.cons x ρ)) at hy
  rwa [mem_support_bind_iff] at hy

private theorem support_wireEval_mapQ_ret_loc (f : SampFn pqPrfMkIface)
    {Γ : List (Ty pqAtomicSig)} {a : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ a} {ρ : Env Γ} {y : a.denote}
    (hy : y ∈ support (wireEval (reSampC f (canonPrfMkC tightWidths (.ret e))) ρ)) :
    y = e.eval ρ := by
  change y ∈ support (pure (e.eval ρ)) at hy
  rwa [support_pure, Set.mem_singleton_iff] at hy

set_option linter.constructorNameAsVariable false in
private theorem mkSend_sync_ql (f : SampFn pqPrfMkIface) (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (rsE : Expr pqAtomicOps Γ (.prod authRespAtomicTy (embedTy mkSendStTy)))
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy) (ρ : Env Γ) (r : ℕ) :
    QueriesLeave (mkP0 f)
      (fun p r' => p.2.1.2.1 = (rsE.eval ρ).2.2.1 ∧ p.2.1.2.2.1 = (rsE.eval ρ).2.2.2.1 ∧ r ≤ r')
      (wireEval (reSampC f (canonPrfMkC tightWidths (syncMkSendShadowRespC cap rsE roBothE))) ρ) r := by
  have hq0 : (syncMkSendShadowRespC cap rsE roBothE).queries wtMkPrf (fun _ => 0) = 0 := by
    dsimp only [syncMkSendShadowRespC, Comp.queries]; rw [syncRoBothC_queries_zero]
  have hPres : ∀ p ∈ support (wireEval (reSampC f (canonPrfMkC tightWidths
      (syncMkSendShadowRespC cap rsE roBothE))) ρ),
      p.2.1.2.1 = (rsE.eval ρ).2.2.1 ∧ p.2.1.2.2.1 = (rsE.eval ρ).2.2.2.1 := by
    intro p hp
    unfold syncMkSendShadowRespC at hp
    generalize syncRoBothC (I := pqPrfMkIface) cap
      (m5RoCacheE (mkAtomMstE (.snd (.fst .v0))))
      (m5RootRoCacheE (mkAtomMstE (.snd (.fst .v0))))
      (.snd .v0) = cSync at hp
    obtain ⟨u, hu, hp1⟩ := support_wireEval_mapQ_bind_loc f hp
    have huEq := support_wireEval_mapQ_ret_loc f hu
    subst huEq
    obtain ⟨_, _, hp2⟩ := support_wireEval_mapQ_bind_loc f hp1
    have hpEq := support_wireEval_mapQ_ret_loc f hp2
    subst hpEq
    exact ⟨rfl, rfl⟩
  generalize syncMkSendShadowRespC cap rsE roBothE = cS at hq0 hPres ⊢
  have hqb := wireEval_mk_qb f cS ρ; rw [hq0] at hqb
  exact ql_mono (fun p r' ⟨hp, hr'⟩ => ⟨(hPres p hp).1, (hPres p hp).2, hr'⟩) (ql_of_zero hqb)

private def LegMkQL {Γ : List PT} {t : PT}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface Γ t)
    (ρ : Env (embedCtx Γ)) (Post : (embedTy t).denote → ℕ → Prop) (r : ℕ) : Prop :=
  match c with
  | .ret e => Post ((mapExpr e).eval ρ) r
  | .sample _ _ => ∀ x r', r ≤ r' → Post x r'
  | .query g _ =>
      match g with
      | .inl _ => ∀ x r', r ≤ r' → Post x r'
      | .inr _ => 1 ≤ r ∧ ∀ x r', r - 1 ≤ r' → Post x r'
  | .bind c k => LegMkQL c ρ (fun x r' => LegMkQL k (.cons x ρ) Post r') r
  | .ite b ct cf => if (mapExpr b).eval ρ = true then LegMkQL ct ρ Post r else LegMkQL cf ρ Post r
  | .caseOpt e cn cs => match (mapExpr e).eval ρ with | none => LegMkQL cn ρ Post r | some x => LegMkQL cs (.cons x ρ) Post r
  | .caseSum e cl cr => match (mapExpr e).eval ρ with | .inl x => LegMkQL cl (.cons x ρ) Post r | .inr y => LegMkQL cr (.cons y ρ) Post r
  | .iter _ _ b | .findM _ _ b | .anyM _ _ b | .mapM _ _ b | .consumeFirstM _ _ b _ | .foldM _ _ _ b =>
      b.queries legacyMkWt (fun _ => 0) = 0 ∧ ∀ x r', r ≤ r' → Post x r'

private theorem legMkQL_mono {Γ : List PT} {t : PT}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface Γ t)
    (ρ : Env (embedCtx Γ)) {P Q : (embedTy t).denote → ℕ → Prop} {r : ℕ}
    (hPQ : ∀ x r', P x r' → Q x r') (h : LegMkQL c ρ P r) : LegMkQL c ρ Q r := by
  induction c generalizing r with
  | ret _ => exact hPQ _ _ h
  | sample _ _ => exact fun x r' hr' => hPQ _ _ (h x r' hr')
  | query g _ =>
      cases g with
      | inl _ => exact fun x r' hr' => hPQ _ _ (h x r' hr')
      | inr _ => exact ⟨h.1, fun x r' hr' => hPQ _ _ (h.2 x r' hr')⟩
  | bind _ _ ihc ihk => exact ihc ρ (fun x _ h' => ihk (.cons x ρ) hPQ h') h
  | ite _ _ _ iht ihf => dsimp only [LegMkQL] at h ⊢; split_ifs at h ⊢ <;> [exact iht ρ hPQ h; exact ihf ρ hPQ h]
  | caseOpt e _ _ ihn ihs =>
      dsimp only [LegMkQL] at h ⊢; cases hEq : (mapExpr e).eval ρ <;> simp only [hEq] at h
      · exact ihn ρ hPQ h
      · exact ihs _ hPQ h
  | caseSum e _ _ ihl ihr =>
      dsimp only [LegMkQL] at h ⊢; cases hEq : (mapExpr e).eval ρ <;> simp only [hEq] at h
      · exact ihl _ hPQ h
      · exact ihr _ hPQ h
  | iter _ _ _ | findM _ _ _ | anyM _ _ _ | mapM _ _ _ | consumeFirstM _ _ _ _ | foldM _ _ _ _ =>
      exact ⟨h.1, fun x r' hr' => hPQ _ _ (h.2 x r' hr')⟩

private theorem legMkQL_liftPrim {Γ : List PT} {t : PT}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ t)
    (ρ : Env (embedCtx Γ)) {Post : (embedTy t).denote → ℕ → Prop} {r : ℕ}
    (h : ∀ x r', r ≤ r' → Post x r') :
    LegMkQL (liftPrimComp (C := _root_.SignalPqxdh.LegacyCosted.msgKeyPrfOracle) c) ρ Post r := by
  induction c generalizing r with
  | ret _ => exact h _ _ le_rfl
  | sample _ _ | query _ _ => exact h
  | bind _ _ ihc ihk => exact ihc ρ (fun x _ hr' => ihk (.cons x ρ) (fun y r'' hr'' => h y r'' (le_trans hr' hr'')))
  | ite _ _ _ iht ihf => dsimp only [liftPrimComp, LegMkQL]; split_ifs <;> [exact iht ρ h; exact ihf ρ h]
  | caseOpt e _ _ ihn ihs => dsimp only [liftPrimComp, LegMkQL]; cases (mapExpr e).eval ρ <;> [exact ihn ρ h; exact ihs _ h]
  | caseSum e _ _ ihl ihr => dsimp only [liftPrimComp, LegMkQL]; cases (mapExpr e).eval ρ <;> [exact ihl _ h; exact ihr _ h]
  | iter _ _ b _ | findM _ _ b _ | anyM _ _ b _ | mapM _ _ b _ | consumeFirstM _ _ b _ _ | foldM _ _ _ b _ =>
      exact ⟨liftPrimComp_queries_zero_loc b, h⟩

private theorem legMkQL_ite {Γ a} (bE : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ .bool)
    (ct cf : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface Γ a)
    (ρ : Env (embedCtx Γ)) {Post : (embedTy a).denote → ℕ → Prop} {r : ℕ}
    (ht : (mapExpr bE).eval ρ = true → LegMkQL ct ρ Post r)
    (hf : (mapExpr bE).eval ρ = false → LegMkQL cf ρ Post r) : LegMkQL (.ite bE ct cf) ρ Post r := by
  dsimp only [LegMkQL]; rcases h : (mapExpr bE).eval ρ with _ | _
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact hf h
  · simp only [↓reduceIte]; exact ht h

private theorem legMkQL_caseOpt {Γ a b} (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (.opt a))
    (cn : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface Γ b)
    (cs : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface (a :: Γ) b)
    (ρ : Env (embedCtx Γ)) {Post : (embedTy b).denote → ℕ → Prop} {r : ℕ}
    (hn : (mapExpr e).eval ρ = none → LegMkQL cn ρ Post r)
    (hs : ∀ x, (mapExpr e).eval ρ = some x → LegMkQL cs (.cons x ρ) Post r) :
    LegMkQL (.caseOpt e cn cs) ρ Post r := by
  dsimp only [LegMkQL]; rcases h : (mapExpr e).eval ρ with _ | x <;> [exact hn h; exact hs x h]

private theorem legMkQL_sound (f : SampFn pqPrfMkIface) {Γ : List PT} {t : PT}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface Γ t)
    (ρ : Env (embedCtx Γ)) {Post : (embedTy t).denote → ℕ → Prop} {r : ℕ}
    (h : LegMkQL c ρ Post r) :
    QueriesLeave (mkP0 f) Post (wireEval (reSampC f (canonPrfMkC tightWidths (mapComp tlPrfMk c))) ρ) r := by
  have hZ : ∀ {Γ' t'} (d : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
        _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface Γ' t') (ρ' : Env (embedCtx Γ'))
        {P' : (embedTy t').denote → ℕ → Prop} {r' : ℕ},
      d.queries legacyMkWt (fun _ => 0) = 0 → (∀ x r'', r' ≤ r'' → P' x r'') →
      QueriesLeave (mkP0 f) P' (wireEval (reSampC f (canonPrfMkC tightWidths (mapComp tlPrfMk d))) ρ') r' := by
    intro Γ' t' d ρ' P' r' hd hP
    have h0 : (mapComp tlPrfMk d).queries wtMkPrf (fun _ => 0) = 0 :=
      Nat.eq_zero_of_le_zero ((mapComp_tlPrfMk_wt_le d).trans hd.le)
    have hqb := wireEval_mk_qb f (mapComp tlPrfMk d) ρ'; rw [h0] at hqb
    exact ql_mono (fun x r'' ⟨_, hr''⟩ => hP x r'' hr'') (ql_of_zero hqb)
  induction c generalizing r with
  | ret _ => exact h
  | sample _ _ => exact hZ _ ρ rfl h
  | query g e =>
      cases g with
      | inl _ => exact hZ _ ρ rfl h
      | inr s =>
          have h1 : (mapComp tlPrfMk (Comp.query (I := mkI0) (.inr s) e)).queries
              wtMkPrf (fun _ => 0) ≤ 1 :=
            (mapComp_tlPrfMk_wt_le _).trans (by
              dsimp only [Comp.queries, legacyMkWt]
              omega)
          exact ql_mono (fun x r' ⟨_, hr'⟩ => h.2 x r' hr') (ql_wireEval_mk f _ ρ h1 h.1)
  | bind _ _ ihc ihk => exact ql_bind (ihc ρ h) fun x _ h' => ihk (.cons x ρ) h'
  | ite _ _ _ iht ihf =>
      change QueriesLeave (mkP0 f) Post (if _ = true then _ else _) r
      dsimp only [LegMkQL] at h; split_ifs at h ⊢ <;> [exact iht ρ h; exact ihf ρ h]
  | caseOpt e _ _ ihn ihs =>
      dsimp only [mapComp, canonPrfMkC, mapQueryComp, reSampC, wireEval, LegMkQL] at h ⊢
      cases hEq : (mapExpr e).eval ρ <;> simp only [hEq] at h ⊢ <;> [exact ihn ρ h; exact ihs _ h]
  | caseSum e _ _ ihl ihr =>
      dsimp only [mapComp, canonPrfMkC, mapQueryComp, reSampC, wireEval, LegMkQL] at h ⊢
      cases hEq : (mapExpr e).eval ρ <;> simp only [hEq] at h ⊢ <;> [exact ihl _ h; exact ihr _ h]
  | iter _ _ _ _ | findM _ _ _ _ | anyM _ _ _ _ | mapM _ _ _ _
  | consumeFirstM _ _ _ _ _ | foldM _ _ _ _ _ =>
      exact hZ _ ρ (by dsimp only [Comp.queries]; rw [h.1, Nat.mul_zero]) h.2

private theorem pot_inc_le (sc idx : ℕ) :
    (if sc + 1 ≤ idx then 1 else 0) ≤ (if sc ≤ idx then 1 else 0) := by
  split_ifs <;> omega

private theorem legMkQL_letC {Γ a b} (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ a)
    (k : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface (a :: Γ) b)
    (ρ : Env (embedCtx Γ)) {Post : (embedTy b).denote → ℕ → Prop} {r : ℕ}
    (h : LegMkQL k (.cons ((mapExpr e).eval ρ) ρ) Post r) :
    LegMkQL (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC e k) ρ Post r := h

private theorem legMkQL_bind {Γ a b}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface Γ a)
    (k : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface (a :: Γ) b)
    (ρ : Env (embedCtx Γ)) {Mid : (embedTy a).denote → ℕ → Prop} {Post : (embedTy b).denote → ℕ → Prop} {r : ℕ}
    (hc : LegMkQL c ρ Mid r) (hk : ∀ x r', Mid x r' → LegMkQL k (.cons x ρ) Post r') :
    LegMkQL (.bind c k) ρ Post r :=
  legMkQL_mono c ρ hk hc

private theorem legMkQL_letas {Γ a b} (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ a)
    (k : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface (a :: Γ) b)
    (ρ : Env (embedCtx Γ)) {Post : (embedTy b).denote → ℕ → Prop} {r : ℕ}
    (x : (embedTy a).denote) (hx : (mapExpr e).eval ρ = x) (h : LegMkQL k (.cons x ρ) Post r) :
    LegMkQL (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC e k) ρ Post r := by
  dsimp only [LegMkQL, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC]; rw [hx]; exact h

private theorem legMkQL_letAny {Γ a b} (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ a)
    (k : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface (a :: Γ) b)
    (ρ : Env (embedCtx Γ)) {Post : (embedTy b).denote → ℕ → Prop} {r : ℕ}
    (h : ∀ x, LegMkQL k (.cons x ρ) Post r) :
    LegMkQL (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC e k) ρ Post r := h _

private theorem mkSend_finishPrepared_leg {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT}
    (s : Var Γ₁ mkSendStTy) (p : Var Γ₂ preparedM5SendTy)
    (mkSeed : Var Γ₃ (_root_.SignalPqxdh.LegacyCosted.B 32))
    (ck1_1 : Var Γ₄ (_root_.SignalPqxdh.LegacyCosted.B 32))
    (sh : Var Γ₅ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (ρ : Env (embedCtx Δ)) (sV : (embedTy mkSendStTy).denote)
    (hsV : (mapExpr (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v s)).eval ρ = sV)
    (recvRem r : ℕ)
    (hr : (if sV.2.2.1 ≤ sV.2.1 then 1 else 0) + recvRem ≤ r) :
    LegMkQL (finishPreparedSendMkChalHC s p mkSeed ck1_1 sh) ρ
      (fun q r' => (if q.1.2.2.2.1 ≤ q.1.2.2.1 then 1 else 0) + recvRem ≤ r') r := by
  have hInc : (if sV.2.2.1 + 1 ≤ sV.2.1 then 1 else 0) + recvRem ≤ r :=
    le_trans (Nat.add_le_add_right (pot_inc_le sV.2.2.1 sV.2.1) recvRem) hr
  have hSecb : (mapExpr (.fst (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v s))).eval ρ = sV.1 :=
    congrArg Prod.fst hsV
  have hIdx : (mapExpr (.fst (.snd (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v s)))).eval ρ = sV.2.1 :=
    congrArg (fun z => z.2.1) hsV
  have hSc : (mapExpr (.fst (.snd (.snd (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v s))))).eval ρ = sV.2.2.1 :=
    congrArg (fun z => z.2.2.1) hsV
  unfold finishPreparedSendMkChalHC
  refine legMkQL_letas _ _ _ sV.1 hSecb <| legMkQL_letas _ _ _ sV.2.1 hIdx <|
    legMkQL_letas _ _ _ sV.2.2.1 hSc <| legMkQL_letAny _ _ _ fun _ =>
    legMkQL_letAny _ _ _ fun _ => legMkQL_letas _ _ _ (sV.2.2.1 + 1) rfl <|
    legMkQL_liftPrim _ _ fun _ r1 hr1 =>
    legMkQL_caseOpt _ _ _ _ (fun _ => le_trans hInc hr1)
      fun _ _ => legMkQL_letAny _ _ _ fun _ => legMkQL_letAny _ _ _ fun _ => legMkQL_letAny _ _ _ fun _ =>
        legMkQL_bind _ _ _ (Mid := fun _ r2 => (if sV.2.2.1 + 1 ≤ sV.2.1 then 1 else 0) + recvRem ≤ r2) ?_
          fun _ r2 hr2 => legMkQL_letAny _ _ _ fun _ => legMkQL_liftPrim _ _ fun _ r3 hr3 =>
            legMkQL_liftPrim _ _ fun _ r4 hr4 => legMkQL_letAny _ _ _ fun _ =>
              le_trans hr2 (le_trans hr3 hr4)
  unfold sampleMkSendChalKC
  refine legMkQL_ite _ _ _ _
    (fun _ => legMkQL_ite _ _ _ _ (fun _ _ _ hr2 => le_trans hInc (le_trans hr1 hr2))
      (fun _ => legMkQL_ite _ _ _ _
        (fun hEq => by
          have hEqNat : sV.2.2.1 = sV.2.1 := beq_iff_eq.mp hEq
          have hP1 : (if sV.2.2.1 ≤ sV.2.1 then 1 else 0) = 1 := by simp [le_of_eq hEqNat]
          have hP0 : (if sV.2.2.1 + 1 ≤ sV.2.1 then 1 else 0) = 0 := by
            have : ¬(sV.2.2.1 + 1 ≤ sV.2.1) := by dsimp only [Ty.denote] at hEqNat ⊢; omega
            simp [this]
          exact ⟨by rw [hP1] at hr; omega, fun _ _ _ => by rw [hP0]; rw [hP1] at hr; omega⟩)
        (fun _ => legMkQL_liftPrim _ _ fun _ _ hr2 => le_trans hInc (le_trans hr1 hr2))))
    (fun _ => legMkQL_liftPrim _ _ fun _ _ hr2 => le_trans hInc (le_trans hr1 hr2))

private abbrev mkSendCtx11 : List PT :=
  [preKeyBundleTy, mkSendStTy, .nat, authM5StateTy, slotOfSidTy, .nat, .nat, .bool,
   idealShadowTy, sendQTy, mkSendStTy, .prod (.prod mkSendStTy sendQTy) idealShadowTy]

private theorem legMkQL_let2
    {Γ : List PT} {a b c : PT} {e1 : Expr pqxdhOps Γ a} {e2 : Expr pqxdhOps (a :: Γ) b}
    {k : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface (b :: a :: Γ) c}
    {ρ : Env (embedCtx Γ)} {Post : (embedTy c).denote → ℕ → Prop} {r : ℕ}
    (hk : ∀ v1 v2, LegMkQL k (.cons v2 (.cons v1 ρ)) Post r) :
    LegMkQL (.bind (.ret e1) (.bind (.ret e2) k)) ρ Post r :=
  legMkQL_letAny _ _ _ fun v1 => legMkQL_letAny _ _ _ fun v2 => hk v1 v2

private theorem mkSend_legSend_ql (S : Setup) (K_on K_ro : ℕ) (opk : Bool) (f : SampFn pqPrfMkIface)
    (sV : (embedTy mkSendStTy).denote) (xV : authSendQAtomicTy.denote) (shV : shA.denote)
    (recvRem r : ℕ) (hr : (if sV.2.2.1 ≤ sV.2.1 then 1 else 0) + recvRem ≤ r) :
    QueriesLeave (mkP0 f) (fun p r' => (if p.1.2.2.2.1 ≤ p.1.2.2.1 then 1 else 0) + recvRem ≤ r')
      (wireEval (reSampC f (canonPrfMkC tightWidths (mapComp tlPrfMk (mkSendLegSendHC S K_on K_ro opk))))
        (.cons ((sV, xV), shV) .nil)) r := by
  refine legMkQL_sound f (mkSendLegSendHC S K_on K_ro opk) (.cons ((sV, xV), shV) .nil) ?_
  have hInc : (if sV.2.2.1 + 1 ≤ sV.2.1 then 1 else 0) + recvRem ≤ r :=
    le_trans (Nat.add_le_add_right (pot_inc_le sV.2.2.1 sV.2.1) recvRem) hr
  unfold mkSendLegSendHC
  exact legMkQL_letas _ _ _ sV rfl <| legMkQL_letAny _ _ _ fun _ => legMkQL_letAny _ _ _ fun _ =>
    legMkQL_letAny _ _ _ fun secb => legMkQL_letas _ _ _ sV.2.1 rfl <| legMkQL_letas _ _ _ sV.2.2.1 rfl <|
    legMkQL_letAny _ _ _ fun slots => legMkQL_letAny _ _ _ fun mst =>
    legMkQL_letas _ _ _ (sV.2.2.1 + 1) rfl <|
    legMkQL_letas _ _ _ (secb, sV.2.1, sV.2.2.1 + 1, slots, mst) rfl <|
    legMkQL_letAny _ _ _ fun _ =>
    legMkQL_ite _ _ _ _ (fun _ => hInc) fun _ => legMkQL_liftPrim _ _ fun _ r1 hr1 =>
    legMkQL_caseOpt _ _ _ _ (fun _ => le_trans hInc hr1) fun _ _ =>
      legMkQL_let2 fun _ _ => legMkQL_liftPrim _ _ fun _ r2 hr2 =>
      legMkQL_let2 fun _ _ =>
      mkSend_finishPrepared_leg _ _ _ _ _ _ sV rfl recvRem r2 (le_trans hr (le_trans hr1 hr2))

private theorem evalRecvScheduleMkChalKC_leg (K_on K_ro : ℕ) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (idx : Var Γ₁ .nat) (slots : Var Γ₂ slotOfSidTy)
    (mst : Var Γ₃ authM5StateTy) (p : Var Γ₄ preparedM5RecvTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    (ρ : Env (embedCtx Δ)) (r1 : ℕ) (hr1 : 1 ≤ r1) :
    LegMkQL (evalRecvScheduleMkChalKC K_on K_ro idx slots mst p) ρ (fun _ r2 => r1 - 1 ≤ r2) r1 := by
  unfold evalRecvScheduleMkChalKC
  refine legMkQL_letAny _ _ _ fun _ => legMkQL_caseOpt _ _ _ _
    (fun _ => legMkQL_liftPrim _ _ fun _ _ hr2 => le_trans (Nat.sub_le _ _) hr2)
    fun _ _ => legMkQL_ite _ _ _ _ (fun _ => by
      unfold evalTypeARecvMkChalKC
      refine legMkQL_letAny _ _ _ fun _ => legMkQL_liftPrim _ _ fun _ r2 hr2 =>
        legMkQL_caseOpt _ _ _ _ (fun _ => le_trans (Nat.sub_le _ _) hr2) fun _ _ =>
          legMkQL_letAny _ _ _ fun _ => legMkQL_bind _ _ _ (Mid := fun _ r3 => r2 - 1 ≤ r3) ?_
            fun _ r3 hr3 => legMkQL_liftPrim _ _ fun _ r4 hr4 =>
              legMkQL_caseOpt _ _ _ _
                (fun _ => le_trans (Nat.sub_le_sub_right hr2 1) (le_trans hr3 hr4))
                (fun _ _ => le_trans (Nat.sub_le_sub_right hr2 1) (le_trans hr3 hr4))
      unfold evalTypeAMkChalKC
      exact legMkQL_caseOpt _ _ _ _
        (fun _ => legMkQL_liftPrim _ _ fun _ _ hr3 => le_trans (Nat.sub_le _ _) hr3)
        fun _ _ => legMkQL_letAny _ _ _ fun _ => legMkQL_ite _ _ _ _
          (fun _ => legMkQL_ite _ _ _ _ (fun _ => Nat.sub_le _ _)
            (fun _ => legMkQL_liftPrim _ _ fun _ _ hr3 => le_trans (Nat.sub_le _ _) hr3))
          (fun _ => legMkQL_ite _ _ _ _
            (fun _ => legMkQL_bind _ _ _ ⟨le_trans hr1 hr2, fun _ _ hr3 => hr3⟩ fun _ _ hr3 => hr3)
            (fun _ => legMkQL_liftPrim _ _ fun _ _ hr3 => le_trans (Nat.sub_le _ _) hr3)))
      (fun _ => legMkQL_liftPrim _ _ fun _ _ hr2 => le_trans (Nat.sub_le _ _) hr2)

private abbrev mkRecvCtx8 : List PT :=
  [authM5StateTy, slotOfSidTy, .nat, .nat, .bool,
   idealShadowTy, recvQTy, mkSendStTy, .prod (.prod mkSendStTy recvQTy) idealShadowTy]

private theorem mkSend_legRecv_ql (S : Setup) (K_on K_ro : ℕ) (opk : Bool) (f : SampFn pqPrfMkIface)
    (sV : (embedTy mkSendStTy).denote) (xV : authRecvQAtomicTy.denote) (shV : shA.denote)
    (recvRem r : ℕ) (hr : (if sV.2.2.1 ≤ sV.2.1 then 1 else 0) + (recvRem + 1) ≤ r) :
    QueriesLeave (mkP0 f) (fun p r' => (if p.1.2.2.2.1 ≤ p.1.2.2.1 then 1 else 0) + recvRem ≤ r')
      (wireEval (reSampC f (canonPrfMkC tightWidths (mapComp tlPrfMk (mkSendLegRecvHC S K_on K_ro opk))))
        (.cons ((sV, xV), shV) .nil)) r := by
  have h1 : 1 ≤ r := by clear * - hr; omega
  have hDrop : (if sV.2.2.1 ≤ sV.2.1 then 1 else 0) + recvRem ≤ r - 1 := by clear * - hr; omega
  refine legMkQL_sound f (mkSendLegRecvHC S K_on K_ro opk) (.cons ((sV, xV), shV) .nil) ?_
  unfold mkSendLegRecvHC
  exact legMkQL_letas _ _ _ sV rfl <| legMkQL_letAny _ _ _ fun _ => legMkQL_letAny _ _ _ fun _ =>
    legMkQL_letAny _ _ _ fun _ => legMkQL_letas _ _ _ sV.2.1 rfl <| legMkQL_letas _ _ _ sV.2.2.1 rfl <|
    legMkQL_letAny _ _ _ fun _ => legMkQL_letAny _ _ _ fun _ =>
    legMkQL_liftPrim _ _ fun _ r1 hr1 =>
    legMkQL_caseOpt _ _ _ _ (fun _ => le_trans hDrop (le_trans (Nat.sub_le _ _) hr1))
      fun _ _ => legMkQL_bind _ _ _ (evalRecvScheduleMkChalKC_leg K_on K_ro _ _ _ _ _ r1 (le_trans h1 hr1))
        fun _ r2 hr2 => legMkQL_letAny _ _ _ fun _ => legMkQL_liftPrim _ _ fun _ r3 hr3 =>
          le_trans hDrop (le_trans (Nat.sub_le_sub_right hr1 1) (le_trans hr2 hr3))

section MkSendHandleQL

private theorem ql_pure {ι : Type} {T : OracleSpec ι} {α : Type}
    {P : T.Domain → Bool} {Post : α → ℕ → Prop} {a : α} {n : ℕ} (h : Post a n) :
    QueriesLeave P Post (pure a : OracleComp T α) n := h

attribute [local irreducible] QueriesLeave

private theorem mkSend_presArm_ql {S : Setup} {A : Ty pqAtomicSig} (f : SampFn pqPrfMkIface)
    (arm : Comp pqAtomicOps pqPrfMkIface [A, mkSendShadowStTy, authQueryAtomicTy]
      (.prod (authCodec S).R mkSendShadowStTy))
    (hq0 : arm.queries wtMkPrf (fun _ => 0) = 0)
    (st : mkSendShadowStHTy.denote) (a : A.denote) (qV : authQueryAtomicTy.denote)
    (hPres : ∀ r0 ∈ support (wireEval (reSampC f (canonPrfMkC tightWidths arm)) (.cons a (.cons st.1 (.cons qV .nil)))),
      mkSendPot (r0.2, st.2) = mkSendPot st)
    (recvRem r : ℕ) (hr : mkSendPot st + recvRem ≤ r) :
    QueriesLeave (mkP0 f)
      (fun (p : ((authCodec S).R.prod mkSendShadowStHTy).denote) r' => mkSendPot p.2 + recvRem ≤ r')
      (wireEval (reSampC f (canonPrfMkC tightWidths (shadowArmC (sh := shA) arm)))
        (.cons a (.cons st (.cons qV .nil)))) r := by
  rw [wireEval_reSamp_canonPrfMk_shadowArmC]
  have hqb := wireEval_mk_qb f arm (.cons a (.cons st.1 (.cons qV .nil))); rw [hq0] at hqb
  refine ql_bind (ql_of_zero hqb) fun r0 r' ⟨hr0, hr'⟩ => ql_pure ?_
  change mkSendPot (r0.2, st.2) + recvRem ≤ r'; rw [hPres r0 hr0]; omega

private theorem mkSendBaseArm_ql_step (S : Setup) {arg : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
        _root_.SignalPqxdh.LegacyCosted.pqPrimIface Δ RSM5)
    (f : SampFn pqPrfMkIface) (st : mkSendShadowStHTy.denote) (recvRem r : ℕ)
    (hr : mkSendPot st + recvRem ≤ r) (a : (embedTy arg).denote) (qV : authQueryAtomicTy.denote) :
    QueriesLeave (mkP0 f)
      (fun (p : ((authCodec S).R.prod mkSendShadowStHTy).denote) r' => mkSendPot p.2 + recvRem ≤ r')
      (wireEval (reSampC f (canonPrfMkC tightWidths (shadowArmC (sh := shA) (mkSendBaseArmC S step))))
        (.cons a (.cons st (.cons qV .nil)))) r :=
  mkSend_presArm_ql f (mkSendBaseArmC S step)
    (by unfold mkSendBaseArmC; simp only [Comp.queries, Nat.add_zero]; exact liftM5PrimChal1_queries_zero _ _)
    st a qV (fun r0 hr0 => by
      unfold mkSendBaseArmC at hr0
      obtain ⟨w0, _, hp⟩ := support_wireEval_mapQ_bind_loc f hr0
      have hpEq := support_wireEval_mapQ_ret_loc f hp; subst hpEq; rfl) recvRem r hr

private theorem mkSend_shadowBind_ql {S : Setup} {A : PT} (f : SampFn pqPrfMkIface) (cap : ℕ)
    (leg : Comp pqxdhOps mkI0 [.prod (.prod mkSendStTy A) idealShadowTy]
      (.prod (.prod authRespTy mkSendStTy) idealShadowTy))
    (st : mkSendShadowStHTy.denote) (a : (embedTy A).denote) (qV : authQueryAtomicTy.denote)
    (remOut r : ℕ)
    (hLeg : QueriesLeave (mkP0 f)
      (fun p r1 => (if p.1.2.2.2.1 ≤ p.1.2.2.1 then 1 else 0) + remOut ≤ r1)
      (wireEval (reSampC f (canonPrfMkC tightWidths (mapComp tlPrfMk leg)))
        (.cons ((st.1.1, a), st.2) .nil)) r) :
    QueriesLeave (mkP0 f)
      (fun (p : ((authCodec S).R.prod mkSendShadowStHTy).denote) r' => mkSendPot p.2 + remOut ≤ r')
      (wireEval (reSampC f (canonPrfMkC tightWidths
        (shadowBindC (sh := shA) (liftM5Comp1 tlPrfMk leg (.pair (.pair (.fst .v1) .v0) .v2))
          (syncMkSendShadowRespC cap .v0 (.snd .v2)))))
        (.cons a (.cons st (.cons qV .nil)))) r :=
  (wireEval_reSamp_canonPrfMk_shadowBindC f _ _ _ _ _).symm ▸
    ql_bind (Mid := fun p r1 => (if p.1.2.2.2.1 ≤ p.1.2.2.1 then 1 else 0) + remOut ≤ r1)
      ((wireEval_reSamp_canonPrfMk_liftM5Comp1 f _ _ _).symm ▸ hLeg)
      fun p r1 hr1 => ql_bind (mkSend_sync_ql f cap .v0 (.snd .v2) _ r1)
        fun q0 r2 ⟨hidx, hsc, hr2⟩ => ql_pure (by
          change mkSendPot (q0.2, p.2) + remOut ≤ r2
          simp only [mkSendPot, hidx, hsc]
          exact le_trans hr1 hr2)

private theorem mkSend_handle_ql (S : Setup) (F : AuthKindFuels) (f : SampFn pqPrfMkIface)
    (st : mkSendShadowStHTy.denote) (t : AuthQuery S) (recvRem r : ℕ)
    (hr : mkSendPot st + recvRem ≤ r) (hRecv : isAuthRecvQuery (.inr t) → 1 ≤ recvRem) :
    QueriesLeave (mkP0 f)
      (fun (p : ((authCodec S).R.prod mkSendShadowStHTy).denote) r' =>
        mkSendPot p.2 + (if isAuthRecvQuery (.inr t) then recvRem - 1 else recvRem) ≤ r')
      (wireEval (reSampC f (canonPrfMkC tightWidths (mkSendKindHandleCH S F)))
        (.cons st (.cons ((authCodec S).qenc t) .nil))) r := by
  unfold mkSendKindHandleCH
  refine dispMk_elim S f st ((authCodec S).qenc t) _ _ _ _ _ _ _ _ _ _ _ _
    (P := fun oa => QueriesLeave (mkP0 f)
      (fun (p : ((authCodec S).R.prod mkSendShadowStHTy).denote) r' =>
        mkSendPot p.2 + (if isAuthRecvQuery (.inr t) then recvRem - 1 else recvRem) ≤ r') oa r) ?_
  cases t with
  | initPrin u =>
      exact mkSendBaseArm_ql_step S (arg := .nat)
        (fun mst u => m5InitPrin1KeyB true F.K_on mst u) f st recvRem r hr u.val _
  | corruptIK u =>
      exact mkSendBaseArm_ql_step S (arg := .nat)
        (fun mst u => m5CorruptB true F.K_on mst u) f st recvRem r hr u.val _
  | genSPK u j =>
      exact mkSendBaseArm_ql_step S (arg := .prod .nat .nat)
        (fun mst x => m5GenSpkB true F.K_on mst x) f st recvRem r hr (u.val, j.val) _
  | genOPK u j o =>
      exact mkSendBaseArm_ql_step S (arg := .prod .nat (.prod .nat .nat))
        (fun mst x => m5GenOpkB true F.K_on mst x) f st recvRem r hr (u.val, (j.val, o.val)) _
  | registerKey u =>
      exact mkSendBaseArm_ql_step S (arg := B 32)
        (fun mst sk => m5RegisterB true mst sk) f st recvRem r hr u _
  | roQuery sec =>
      exact mkSend_presArm_ql f (mkSendArm_roQuery S F)
        (compQueries_wtMkPrf_zero_of_rec _ (by as_aux_lemma => krfl)) st sec _
        (fun r0 hr0 => by
          unfold mkSendArm_roQuery at hr0
          obtain ⟨_, _, hp⟩ := support_wireEval_mapQ_bind_loc f hr0
          exact (support_wireEval_mapQ_ret_loc f hp).symm ▸ rfl) recvRem r hr
  | roRootQuery rk dh =>
      exact mkSend_presArm_ql f (mkSendArm_roRootQuery S F)
        (compQueries_wtMkPrf_zero_of_rec _ (by as_aux_lemma => krfl)) st (rk, dh) _
        (fun r0 hr0 => by
          unfold mkSendArm_roRootQuery at hr0
          obtain ⟨_, _, hp⟩ := support_wireEval_mapQ_bind_loc f hr0
          exact (support_wireEval_mapQ_ret_loc f hp).symm ▸ rfl) recvRem r hr
  | revealDhSecrets =>
      exact mkSend_presArm_ql (A := .unit) f (.ret (.pair (.inl .unit) .v1)) rfl st () _
        (fun r0 hr0 => by
          have hpEq := support_wireEval_mapQ_ret_loc f hr0
          subst hpEq
          simp only [mkSendPot, Expr.eval, Expr.v1, Env.get]) recvRem r hr
  | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ =>
      dsimp only [dispMkEval, authCodec, authQenc, isAuthRecvQuery]
      simp only [↓reduceIte]
      unfold mkSendArm_sendH
      exact mkSend_shadowBind_ql f F.K_cap _ st _ _ recvRem r
        (mkSend_legSend_ql S F.K_on F.K_ro _ f st.1.1 _ st.2 recvRem r hr)
  | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ =>
      dsimp only [dispMkEval, authCodec, authQenc, isAuthRecvQuery]
      simp only [↓reduceIte]
      have hge1 : 1 ≤ recvRem := hRecv trivial
      unfold mkSendArm_recvH
      exact mkSend_shadowBind_ql f F.K_cap _ st _ _ (recvRem - 1) r
        (mkSend_legRecv_ql S F.K_on F.K_ro _ f st.1.1 _ st.2 (recvRem - 1) r
          (by
            rw [Nat.sub_add_cancel hge1]
            exact hr))

end MkSendHandleQL

theorem m5MkSend_wireRedR_queryCaps {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) {oa : OracleComp (unifSpec + authSpec S) Bool}
    (hAdv : AdvGameBounded (authGame S) b.q_total (authKindCounts b) n oa)
    (hOK : AuthAdvOK S b oa) :
    ∀ j : Fin 2,
      IsQueryBoundP
        (wireRedR (reSampR (pqBaseSampFn w (pos64 hs.1.1))
          (canonPrfMkR tightWidths (prfMkSend1KeyKindProgH S b))) (fun _ => oa) ())
        (fun q => wirePred ((pqPrfMkWireSecW tightWidths).reSamp (pqBaseSampFn w (pos64 hs.1.1)))
          (mkChalPreds j) q = true)
        (![S.N_recv_tot + 1, primQueryBudget S b] j) :=
  mk_wireRedR_queryCaps_of hs (prfMkSend1KeyKindProgH S b) mkSendPot
    (fun st => by
      unfold mkSendPot
      split_ifs
      all_goals omega)
    (by
      dsimp only [prfMkSend1KeyKindProgH, mkSendKindInitCH, shadowInitC, Comp.queries]
      exact compQueries_wtMkPrf_zero_of_rec _ (by as_aux_lemma => krfl))
    (by
      dsimp only [prfMkSend1KeyKindProgH, mkSendKindFinishCH, shadowFstC, Comp.queries]
      exact (Nat.zero_add _).trans ((compRename_queries _ _ _ _).trans (liftM5PrimChal1_queries_zero _ _)))
    (fun f => mkSend_handle_ql S (AuthKindFuels.ofBudget S b) f)
    (prfMkSend1KeyKindProgH_q_prim S b) hAdv hOK

end MkQueryCaps

/-! ## §4. Shared PRF Relational Shapes & Send/Fin/SlotSend `krfl` Certificates -/

section PrfShapeKrflCerts

open _root_.SignalPqxdh.Costed (preKeyMsgT)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (authStateTy idealAuthSessionTy
  recvdNoOPKEventTy recvdOPKEventTy sentNoOPKEventTy sentOPKEventTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (authM5AtomicTy
  authM5ShadowStTy bKeyTy finalizeAuthM5ClosedKC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend (ckSendInitDslK
  ckSendShadowStTy ckSendStTy mkSendInitDslK)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendH (ckSendLegRecvHC
  ckSendLegSendHC ckSendShadowStHTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlot (m5SlotMetaAtomTy
  m5SlotShadowStTy)
open Computational.Proofs.WordRAM.Compile.Auto.AbsDomain (BoolAbs OptTag SumTag)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeArms (b1568 b29 b32 b93 bC bW checkFin
  checkHon1 checkShort checkWp1 compLitsLeBI compNatLitsOk_of_leBI drKeyShpW embedPrim
  initKemRecShpW msgKeysShpH msgKeysShpW n0N nNext o1 opkShpH opkShpW p8PeerShpH p8PeerShpW
  prinShpH prinShpW r1 rawPrimLift1 recvKemRecShpW recvShH recvShShortH recvShW roBothAvlShpW
  sendShH sendShW sessShpW sidShp spkShpH spkShpW)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeComp (CompNatLitsOk compLoopCaps
  evalCompR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeDomain (FuelTag LinB NatB REnv RShp WorkP)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeExpr (CapsOk)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimePrim (AuthAtomicSmpOk
  bMaxM linOfM pqMkHooksDom pqMkHooksHonest pqMkHooksShort pqPrimHooksDom pqPrimHooksHonest
  respRecvOutH respRecvShortKemOutH)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqFastEvalHooks (checkFin_mapMkPrim_dom
  checkHon1_mapMkPrim_hon checkHon1_mapMk_hon checkHon1_mapPrim_hon checkShort_mapMkPrim_short
  checkShort_mapMk_short checkWp1_mapMkPrim_dom checkWp1_mapMk_dom checkWp1_mapPrim_dom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqFastEvalLegBase (compLitsLeBI_mapMk
  compLitsLeBI_mapPrim compLitsLeBPqFast compLitsLeBPq_eq_fast compLoopCapsPqAcc
  compLoopCapsPq_eq_acc compLoopCaps_mapMk compLoopCaps_mapPrim psampLitsLeBFast
  psampLitsLeB_eq_fast)

@[expose] def o4 : FuelTag := FuelTag.kOn 4 0
@[expose] def tsFin : List FuelTag := List.replicate 4 o1 ++ List.replicate 5 o4 ++ List.replicate 7 o1
@[expose] def tsSend : List FuelTag := List.replicate 16 o1 ++ [r1, r1]
@[expose] def tsCkRecv (opk : Bool) : List FuelTag :=
  List.replicate (if opk then 9 else 8) o1 ++ [r1, r1] ++ List.replicate 6 o1
@[expose] def tsMkRecv (opk : Bool) : List FuelTag :=
  List.replicate (if opk then 9 else 8) o1 ++ [r1, r1, o1, o1, o1, r1, r1] ++ List.replicate 6 o1
@[expose] def tsSlotRecv (opk : Bool) : List FuelTag :=
  List.replicate (if opk then 9 else 8) o1 ++ [r1, r1, r1, o1, r1, r1, r1] ++ List.replicate 8 o1

@[expose] def b93p : LinB := bC 932075
@[expose] def b108 : LinB := bC 1080000
@[expose] def b32M : LinB := ⟨32, 1⟩
@[expose] def bRecH : LinB := ⟨120000, 1⟩

@[expose] def prfSentOPKShpW : RShp (embedTy sentOPKEventTy) :=
  (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, BoolAbs.top))))))))
@[expose] def prfSentNoOPKShpW : RShp (embedTy sentNoOPKEventTy) :=
  (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, BoolAbs.top)))))))
@[expose] def prfRecvdOPKShpW : RShp (embedTy recvdOPKEventTy) :=
  (BoolAbs.top, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, b93))))))))
@[expose] def prfRecvdNoOPKShpW : RShp (embedTy recvdNoOPKEventTy) :=
  (BoolAbs.top, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, b93)))))))

@[expose] def prfSentOPKShpH : RShp (embedTy sentOPKEventTy) :=
  (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bRecH, BoolAbs.top))))))))
@[expose] def prfSentNoOPKShpH : RShp (embedTy sentNoOPKEventTy) :=
  (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bRecH, BoolAbs.top)))))))
@[expose] def prfRecvdOPKShpH : RShp (embedTy recvdOPKEventTy) :=
  (BoolAbs.top, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, bRecH))))))))
@[expose] def prfRecvdNoOPKShpH : RShp (embedTy recvdNoOPKEventTy) :=
  (BoolAbs.top, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, bRecH)))))))

@[expose] def prfAuthStShpW (nL : NatB) : RShp (embedTy authStateTy) :=
  (BoolAbs.top, (BoolAbs.top,
    ((nL, (n0N, prinShpW)), ((nL, ((n0N, n0N), spkShpW)), ((nL, ((n0N, (n0N, n0N)), opkShpW)),
    ((nL, sessShpW), ((nL, sidShp), ((nL, (n0N, (n0N, n0N))), ((nL, (n0N, (n0N, n0N))),
    ((nL, (n0N, ((), ((), bMaxM)))), ((nL, prfSentOPKShpW), ((nL, prfSentNoOPKShpW),
    ((nL, prfRecvdOPKShpW), ((nL, prfRecvdNoOPKShpW), ((nL, (bMaxM, drKeyShpW)),
    ((nL, ((bMaxM, bMaxM), (b32, b32))), (nL, (bW, bW))))))))))))))))))

@[expose] def prfAuthStShpH (nL : NatB) : RShp (embedTy authStateTy) :=
  (BoolAbs.top, (BoolAbs.top,
    ((nL, (n0N, prinShpH)), ((nL, ((n0N, n0N), spkShpH)), ((nL, ((n0N, (n0N, n0N)), opkShpH)),
    ((nL, sessShpW), ((nL, sidShp), ((nL, (n0N, (n0N, n0N))), ((nL, (n0N, (n0N, n0N))),
    ((nL, (n0N, ((), ((), bMaxM)))), ((nL, prfSentOPKShpH), ((nL, prfSentNoOPKShpH),
    ((nL, prfRecvdOPKShpH), ((nL, prfRecvdNoOPKShpH), ((nL, (bMaxM, drKeyShpW)),
    ((nL, ((bMaxM, bMaxM), (b32, b32))), (nL, (b32, b32))))))))))))))))))

@[expose] def prfIasShpW : RShp (embedTy idealAuthSessionTy) :=
  (sidShp, (bW, (bMaxM, (bMaxM, ((.any, bMaxM), (bW, (bMaxM, (bMaxM, (bW, ((.any, b93),
    (b93, (b108, (b93p, (bMaxM, (drKeyShpW, (b32, (b32, (bW, (bW, msgKeysShpW)))))))))))))))))))

@[expose] def prfIasShpH : RShp (embedTy idealAuthSessionTy) :=
  (sidShp, (b32, (bMaxM, (bMaxM, ((.any, bMaxM), (b32, (bMaxM, (b1568, (b32, ((.any, b32),
    (bC 8192, (bC 126000, (b108, (linOfM, (drKeyShpW, (b32, (b32, (b32, (b32, msgKeysShpH)))))))))))))))))))

@[expose] def prfM5StShpW (nL : NatB) : RShp authM5AtomicTy :=
  ((prfAuthStShpW nL, ((nL, initKemRecShpW), ((nL, recvKemRecShpW), (nL, prfIasShpW)))),
    ((nL, ((sidShp, bW), (b32, b32))), (nL, ((sidShp, b32), msgKeysShpW))))

@[expose] def prfM5StShpH (nL : NatB) : RShp authM5AtomicTy :=
  ((prfAuthStShpH nL, ((nL, initKemRecShpW), ((nL, recvKemRecShpW), (nL, prfIasShpH)))),
    ((nL, ((sidShp, b32), (b32, b32))), (nL, ((sidShp, b32), msgKeysShpH))))

@[expose] def prfM5ShadowStShpW (nL : NatB) : RShp authM5ShadowStTy :=
  (prfM5StShpW nL, roBothAvlShpW nL)
@[expose] def prfM5ShadowStShpH (nL : NatB) : RShp authM5ShadowStTy :=
  (prfM5StShpH nL, roBothAvlShpW nL)
@[expose] def prfIdealShpW (nL : NatB) : RShp shA := (nL, (prfIasShpW, p8PeerShpW))
@[expose] def prfIdealShpH (nL : NatB) : RShp shA := (nL, (prfIasShpH, p8PeerShpH))

abbrev sendStTy (X : Ty pqAtomicSig) : Ty pqAtomicSig :=
  .prod .bool (.prod .nat (.prod .nat (.prod X authM5AtomicTy)))
abbrev sendShadowStTy (X : Ty pqAtomicSig) : Ty pqAtomicSig :=
  .prod (sendStTy X) roBothAvlTy
abbrev sendShadowStHTy (X : Ty pqAtomicSig) : Ty pqAtomicSig :=
  .prod (sendShadowStTy X) shA
abbrev mkSlotX : Ty pqAtomicSig := embedTy slotOfSidTy

@[expose] def sendStShp (X : Ty pqAtomicSig) (xS : NatB → RShp X)
    (mS : NatB → RShp authM5AtomicTy) (nL : NatB) : RShp (sendStTy X) :=
  (BoolAbs.top, (nL, (nL, (xS nL, mS nL))))
@[expose] def sendShadowShp (X : Ty pqAtomicSig) (xS : NatB → RShp X)
    (mS : NatB → RShp authM5AtomicTy) (nL : NatB) : RShp (sendShadowStTy X) :=
  (sendStShp X xS mS nL, roBothAvlShpW nL)

abbrev ckStShpW (nL : NatB) : RShp (embedTy ckSendStTy) :=
  sendStShp (.prod (PB 32) (PB 32)) (fun _ => (b32, b32)) prfM5StShpW nL
abbrev ckStShpH (nL : NatB) : RShp (embedTy ckSendStTy) :=
  sendStShp (.prod (PB 32) (PB 32)) (fun _ => (b32, b32)) prfM5StShpH nL
abbrev ckShadowStW (nL : NatB) : RShp ckSendShadowStTy :=
  sendShadowShp (.prod (PB 32) (PB 32)) (fun _ => (b32, b32)) prfM5StShpW nL
abbrev ckShadowStH (nL : NatB) : RShp ckSendShadowStTy :=
  sendShadowShp (.prod (PB 32) (PB 32)) (fun _ => (b32, b32)) prfM5StShpH nL
abbrev ckStHW (nL : NatB) : RShp ckSendShadowStHTy := (ckShadowStW nL, prfIdealShpW nL)
abbrev ckStHH (nL : NatB) : RShp ckSendShadowStHTy := (ckShadowStH nL, prfIdealShpH nL)

abbrev mkStShpW (nL : NatB) : RShp (embedTy mkSendStTy) :=
  sendStShp mkSlotX (fun nL => (nL, (sidShp, nL))) prfM5StShpW nL
abbrev mkStShpH (nL : NatB) : RShp (embedTy mkSendStTy) :=
  sendStShp mkSlotX (fun nL => (nL, (sidShp, nL))) prfM5StShpH nL
abbrev mkShadowStW (nL : NatB) : RShp mkSendShadowStTy :=
  sendShadowShp mkSlotX (fun nL => (nL, (sidShp, nL))) prfM5StShpW nL
abbrev mkShadowStH (nL : NatB) : RShp mkSendShadowStTy :=
  sendShadowShp mkSlotX (fun nL => (nL, (sidShp, nL))) prfM5StShpH nL
abbrev mkStHW (nL : NatB) : RShp mkSendShadowStHTy := (mkShadowStW nL, prfIdealShpW nL)
abbrev mkStHH (nL : NatB) : RShp mkSendShadowStHTy := (mkShadowStH nL, prfIdealShpH nL)

@[expose] def bKeyShpW : RShp (embedTy bKeyTy) := (SumTag.any, (sidShp, bW), (b32, bW))
@[expose] def bKeyShpH : RShp (embedTy bKeyTy) := (SumTag.any, (sidShp, b32), (b32, b32))
@[expose] def slotMetaShpW (nL : NatB) : RShp m5SlotMetaAtomTy :=
  (BoolAbs.top, (BoolAbs.top, ((OptTag.any, bKeyShpW), ((nL, bMaxM), (nL, (b32, ((nL, bKeyShpW), nL)))))))
@[expose] def slotMetaShpH (nL : NatB) : RShp m5SlotMetaAtomTy :=
  (BoolAbs.top, (BoolAbs.top, ((OptTag.any, bKeyShpH), ((nL, bMaxM), (nL, (b32, ((nL, bKeyShpH), nL)))))))
@[expose] def slotShadowStW (nL : NatB) : RShp m5SlotShadowStTy := (prfM5ShadowStShpW nL, slotMetaShpW nL)
@[expose] def slotShadowStH (nL : NatB) : RShp m5SlotShadowStTy := (prfM5ShadowStShpH nL, slotMetaShpH nL)
abbrev slotStHW (nL : NatB) : RShp m5SlotShadowStHTy := (slotShadowStW nL, prfIdealShpW nL)
abbrev slotStHH (nL : NatB) : RShp m5SlotShadowStHTy := (slotShadowStH nL, prfIdealShpH nL)

@[expose] def prfRespOnOutW : RShp authRespAtomicTy :=
  let msgW : RShp preKeyMsgT :=
    ((bW, (bW, ((), ((.any, ()), ((), bMaxM))))), (bW, (b93, b93p)))
  let buW := (bW, ((), (bW, (bW, ((.any, ((), bW)), ((), (b29, bW)))))))
  (.any, (), (.any, (bW, bW), (.any, bW, (.any, (bW, bW), (.any, buW,
    (.any, msgW, (.any, (drKeyShpW, (b32, (bW, msgW))),
      (.any, (), (.any, (drKeyShpW, (b32, (bW, b93))),
        (.any, drKeyShpW, (.inl, (b32, b32), RShp.bot _)))))))))))

@[expose] def prfRespSendOutH (S : Setup) : RShp (authCodec S).R :=
  let dk := (b32, (b32, b32))
  let msg : RShp preKeyMsgT :=
    ((b32, (b32, ((), ((.any, ()), ((), b1568))))), (b32, (bC 8192, b32M)))
  (.any, (), (.inr, (bC 0, bC 0), (.inr, bC 0, (.inr, (bC 0, bC 0), (.inr, RShp.bot _,
    (.any, msg, (.any, (dk, (b32, (b32, msg))),
      (.bot, (), (.bot, (dk, (bC 0, (bC 0, bC 0))), (.bot, dk, (.bot, (bC 0, bC 0), RShp.bot _)))))))))))

@[expose] def recvShLen32 : RShp authRecvQAtomicTy :=
  (n0N, (n0N, (n0N, ((b32, (b32, ((), ((.any, ()), ((), bMaxM))))), (b32, (bMaxM, bMaxM))))))

abbrev env1 {a : PT} (s : RShp (embedTy a)) : REnv [embedTy a] := .cons s .nil

abbrev rawMkLift1 {a b : PT}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface [a] b) :
    Comp pqAtomicOps pqPrfMkIface [embedTy a] (embedTy b) :=
  mapComp tlPrfMk c

abbrev rawMkPrimLift1 {a b : PT}
    (c : Comp pqxdhOps pqPrimIface [a] b) :
    Comp pqAtomicOps pqPrfMkIface [embedTy a] (embedTy b) :=
  embedPrim msgKeyPrfOracle (rawPrimLift1 c)

section FastRecEval

/-- Literal-bound invariance across `embedPrim msgKeyPrfOracle`. -/
theorem compLitsLeBI_embedPrim {B : ℕ} {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t) :
    compLitsLeBI pqPrfMkIface rfl B (embedPrim msgKeyPrfOracle c) =
      compLitsLeBI pqAuthPrimIface rfl B c := by
  induction c with
  | ret _ | sample _ _ | query _ _ => rfl
  | _ => simp only [compLitsLeBI, embedPrim, *]

private noncomputable abbrev legCompLoopCaps {ι : Type} {T : OracleSpec ι}
    (I : Iface pqSig T) {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps I Γ t) : List ℕ :=
  compLoopCapsPqAcc I c []

private theorem compLoopCaps_mapComp_tlAuthPrim {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps primI0 Γ t) :
    compLoopCaps pqAuthPrimIface (mapComp tlAuthPrim c) = legCompLoopCaps primI0 c :=
  (compLoopCaps_mapPrim c).trans (compLoopCapsPq_eq_acc primI0 c)

private theorem compLoopCaps_mapComp_tlPrfMk {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps mkI0 Γ t) :
    compLoopCaps pqPrfMkIface (mapComp tlPrfMk c) = legCompLoopCaps mkI0 c :=
  (compLoopCaps_mapMk c).trans (compLoopCapsPq_eq_acc mkI0 c)

private theorem compLitsLeBI_mapComp_tlAuthPrim (B : ℕ) {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps primI0 Γ t) :
    compLitsLeBI pqAuthPrimIface rfl B (mapComp tlAuthPrim c) =
      compLitsLeBPqFast primI0 (psampLitsLeBFast B) B c :=
  (compLitsLeBI_mapPrim B c).trans (compLitsLeBPq_eq_fast primI0 (psampLitsLeB_eq_fast B) B c)

private theorem compLitsLeBI_mapComp_tlPrfMk (B : ℕ) {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps mkI0 Γ t) :
    compLitsLeBI pqPrfMkIface rfl B (mapComp tlPrfMk c) =
      compLitsLeBPqFast mkI0 (psampLitsLeBFast B) B c :=
  (compLitsLeBI_mapMk B c).trans (compLitsLeBPq_eq_fast mkI0 (psampLitsLeB_eq_fast B) B c)

private theorem compLitsLeBPqFast_liftPrim (B : ℕ) {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps primI0 Γ t) :
    compLitsLeBPqFast mkI0 (psampLitsLeBFast B) B
        (liftPrimComp (C := _root_.SignalPqxdh.LegacyCosted.msgKeyPrfOracle) c) =
      compLitsLeBPqFast primI0 (psampLitsLeBFast B) B c :=
  (compLitsLeBPq_eq_fast mkI0 (psampLitsLeB_eq_fast B) B _).symm.trans
    ((compLitsLeBPq_liftPrim _root_.SignalPqxdh.LegacyCosted.msgKeyPrfOracle B c).trans
      (compLitsLeBPq_eq_fast primI0 (psampLitsLeB_eq_fast B) B c))

private theorem compLoopCapsPqAcc_liftPrim {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps primI0 Γ t) (acc : List ℕ) :
    compLoopCapsPqAcc mkI0 (liftPrimComp (C := _root_.SignalPqxdh.LegacyCosted.msgKeyPrfOracle) c) acc =
      compLoopCapsPqAcc primI0 c acc :=
  (compLoopCapsPq_eq_acc_aux mkI0 _ acc).symm.trans
    ((congrArg (· ++ acc) (compLoopCapsPq_liftPrim _root_.SignalPqxdh.LegacyCosted.msgKeyPrfOracle c)).trans
      (compLoopCapsPq_eq_acc_aux primI0 c acc))

private theorem optB_congr {α β : Type} {x y : Option α} {f g : α → Option β}
    (hxy : x = y) (hfg : ∀ a, f a = g a) : optB x f = optB y g := by
  subst hxy; cases x <;> [rfl; exact hfg _]

private theorem evalF_bind_congr {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {smpEval : (s : I.smp.Samp) → Option (LShp (I.smp.sTy s) × WorkP)}
    {qry : (g : I.Tag) → LShp (I.dom g) → Option (LShp (I.cod g) × WorkP)}
    {Γ : List PT} {a b : PT} {c : Comp pqxdhOps I Γ a} {k : Comp pqxdhOps I (a :: Γ) b}
    {ts : List FuelTag} {ε : FEnv Γ} {rc : Option (LShp a × WorkP × List FuelTag)}
    {fk : LShp a × WorkP × List FuelTag → Option (LShp b × WorkP × List FuelTag)}
    (hc : evalLegCompFast I smpEval qry true c ts ε = rc)
    (hk : ∀ x, evalLegCompFast I smpEval qry true k x.2.2 (x.1, ε) = fk x) :
    evalLegCompFast I smpEval qry true (.bind c k) ts ε =
      optB rc fun x => optB (fk x) fun rk => some (rk.1, fWorkAdd x.2.1 rk.2.1, rk.2.2) :=
  optB_congr hc fun x => optB_congr (hk x) fun _ => rfl

private theorem evalF_bind_l {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {smpEval : (s : I.smp.Samp) → Option (LShp (I.smp.sTy s) × WorkP)}
    {qry : (g : I.Tag) → LShp (I.dom g) → Option (LShp (I.cod g) × WorkP)}
    {Γ : List PT} {a b : PT} {c : Comp pqxdhOps I Γ a} {k : Comp pqxdhOps I (a :: Γ) b}
    {ts : List FuelTag} {ε : FEnv Γ} {rc : Option (LShp a × WorkP × List FuelTag)}
    (hc : evalLegCompFast I smpEval qry true c ts ε = rc) :
    evalLegCompFast I smpEval qry true (.bind c k) ts ε =
      optB rc fun x => optB (evalLegCompFast I smpEval qry true k x.2.2 (x.1, ε)) fun rk =>
        some (rk.1, fWorkAdd x.2.1 rk.2.1, rk.2.2) :=
  evalF_bind_congr hc fun _ => rfl

private theorem evalF_bind_r {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {smpEval : (s : I.smp.Samp) → Option (LShp (I.smp.sTy s) × WorkP)}
    {qry : (g : I.Tag) → LShp (I.dom g) → Option (LShp (I.cod g) × WorkP)}
    {Γ : List PT} {a b : PT} {c : Comp pqxdhOps I Γ a} {k : Comp pqxdhOps I (a :: Γ) b}
    {ts : List FuelTag} {ε : FEnv Γ}
    {fk : LShp a × WorkP × List FuelTag → Option (LShp b × WorkP × List FuelTag)}
    (hk : ∀ x, evalLegCompFast I smpEval qry true k x.2.2 (x.1, ε) = fk x) :
    evalLegCompFast I smpEval qry true (.bind c k) ts ε =
      optB (evalLegCompFast I smpEval qry true c ts ε) fun x =>
        optB (fk x) fun rk => some (rk.1, fWorkAdd x.2.1 rk.2.1, rk.2.2) :=
  evalF_bind_congr rfl hk

private theorem evalF_ite_congr {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {smpEval : (s : I.smp.Samp) → Option (LShp (I.smp.sTy s) × WorkP)}
    {qry : (g : I.Tag) → LShp (I.dom g) → Option (LShp (I.cod g) × WorkP)}
    {Γ : List PT} {t : PT} {b : Expr pqxdhOps Γ .bool} {c d : Comp pqxdhOps I Γ t}
    {ts : List FuelTag} {ε : FEnv Γ}
    {fc : List FuelTag → Option (LShp t × WorkP × List FuelTag)}
    {fd : List FuelTag → Option (LShp t × WorkP × List FuelTag)}
    (hc : ∀ ts1, evalLegCompFast I smpEval qry true c ts1 ε = fc ts1)
    (hd : ∀ ts2, evalLegCompFast I smpEval qry true d ts2 ε = fd ts2) :
    evalLegCompFast I smpEval qry true (.ite b c d) ts ε =
      optB (evalLegExprFast true b ts ε) fun rb =>
        optB (fc rb.2.2) fun rc => optB (fd rc.2.2) fun rd => match rb.1 with
          | BoolAbs.bot => some (lBot t, rb.2.1, rd.2.2)
          | BoolAbs.tt => some (rc.1, fWorkAdd rb.2.1 rc.2.1, rd.2.2)
          | BoolAbs.ff => some (rd.1, fWorkAdd rb.2.1 rd.2.1, rd.2.2)
          | BoolAbs.top => some (lJoinF t rc.1 rd.1, fWorkAdd rb.2.1 (fWorkJoin rc.2.1 rd.2.1), rd.2.2) :=
  optB_congr rfl fun rb => optB_congr (hc rb.2.2) fun rc => optB_congr (hd rc.2.2) fun _ => rfl

private theorem evalF_ite_d {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {smpEval : (s : I.smp.Samp) → Option (LShp (I.smp.sTy s) × WorkP)}
    {qry : (g : I.Tag) → LShp (I.dom g) → Option (LShp (I.cod g) × WorkP)}
    {Γ : List PT} {t : PT} {b : Expr pqxdhOps Γ .bool} {c d : Comp pqxdhOps I Γ t}
    {ts : List FuelTag} {ε : FEnv Γ} {fd : List FuelTag → Option (LShp t × WorkP × List FuelTag)}
    (hd : ∀ ts2, evalLegCompFast I smpEval qry true d ts2 ε = fd ts2) :
    evalLegCompFast I smpEval qry true (.ite b c d) ts ε =
      optB (evalLegExprFast true b ts ε) fun rb =>
        optB (evalLegCompFast I smpEval qry true c rb.2.2 ε) fun rc =>
          optB (fd rc.2.2) fun rd => match rb.1 with
            | BoolAbs.bot => some (lBot t, rb.2.1, rd.2.2)
            | BoolAbs.tt => some (rc.1, fWorkAdd rb.2.1 rc.2.1, rd.2.2)
            | BoolAbs.ff => some (rd.1, fWorkAdd rb.2.1 rd.2.1, rd.2.2)
            | BoolAbs.top => some (lJoinF t rc.1 rd.1, fWorkAdd rb.2.1 (fWorkJoin rc.2.1 rd.2.1), rd.2.2) :=
  evalF_ite_congr (fun _ => rfl) hd

private theorem evalF_caseOpt_congr {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {smpEval : (s : I.smp.Samp) → Option (LShp (I.smp.sTy s) × WorkP)}
    {qry : (g : I.Tag) → LShp (I.dom g) → Option (LShp (I.cod g) × WorkP)}
    {Γ : List PT} {a u : PT} {e : Expr pqxdhOps Γ (.opt a)}
    {n : Comp pqxdhOps I Γ u} {s : Comp pqxdhOps I (a :: Γ) u}
    {ts : List FuelTag} {ε : FEnv Γ}
    {fn : List FuelTag → Option (LShp u × WorkP × List FuelTag)}
    {fs : List FuelTag → LShp a → Option (LShp u × WorkP × List FuelTag)}
    (hn : ∀ ts1, evalLegCompFast I smpEval qry true n ts1 ε = fn ts1)
    (hs : ∀ ts2 va, evalLegCompFast I smpEval qry true s ts2 (va, ε) = fs ts2 va) :
    evalLegCompFast I smpEval qry true (.caseOpt e n s) ts ε =
      optB (evalLegExprFast true e ts ε) fun re =>
        optB (fn re.2.2) fun rn => optB (fs rn.2.2 re.1.2) fun rs => match re.1.1 with
          | .bot => some (lBot u, re.2.1, rs.2.2)
          | .none => some (rn.1, fWorkAdd re.2.1 rn.2.1, rs.2.2)
          | .some => some (rs.1, fWorkAdd re.2.1 rs.2.1, rs.2.2)
          | .any => some (lJoinF u rn.1 rs.1, fWorkAdd re.2.1 (fWorkJoin rn.2.1 rs.2.1), rs.2.2) :=
  optB_congr rfl fun re => optB_congr (hn re.2.2) fun rn => optB_congr (hs rn.2.2 re.1.2) fun _ => rfl

private theorem evalF_caseOpt_none {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {smpEval : (s : I.smp.Samp) → Option (LShp (I.smp.sTy s) × WorkP)}
    {qry : (g : I.Tag) → LShp (I.dom g) → Option (LShp (I.cod g) × WorkP)}
    {Γ : List PT} {a u : PT} {e : Expr pqxdhOps Γ (.opt a)}
    {n : Comp pqxdhOps I Γ u} {s : Comp pqxdhOps I (a :: Γ) u}
    {ts : List FuelTag} {ε : FEnv Γ}
    {va : LShp a} {we : WorkP} {ts1 : List FuelTag}
    (he : evalLegExprFast true e ts ε = some ((OptTag.none, va), we, ts1))
    {rn : LShp u} {wn : WorkP} {ts2 : List FuelTag}
    (hn : evalLegCompFast I smpEval qry true n ts1 ε = some (rn, wn, ts2))
    {ts3 : List FuelTag}
    (hs : (evalLegCompFast I smpEval qry true s ts2 (va, ε)).map (·.2.2) = some ts3) :
    evalLegCompFast I smpEval qry true (.caseOpt e n s) ts ε = some (rn, fWorkAdd we wn, ts3) := by
  change optB (evalLegExprFast true e ts ε) _ = _
  rw [he]; dsimp only [optB]
  change optB (evalLegCompFast I smpEval qry true n ts1 ε) _ = _
  rw [hn]; dsimp only [optB]
  change optB (evalLegCompFast I smpEval qry true s ts2 (va, ε)) _ = _
  rcases h : evalLegCompFast I smpEval qry true s ts2 (va, ε) with _ | ⟨_, _, ts'⟩
  · rw [h] at hs; cases hs
  · rw [h] at hs; have ht : ts' = ts3 := Option.some.inj hs; subst ht; rfl

private theorem evalMk_liftPrim
    (qry : (g : mkI0.Tag) → LShp (mkI0.dom g) → Option (LShp (mkI0.cod g) × WorkP))
    {Γ : List PT} {t : PT} (c : Comp pqxdhOps primI0 Γ t) (ts : List FuelTag) (ε : FEnv Γ) :
    evalLegCompFast mkI0 legSmpEval qry true
        (liftPrimComp (C := _root_.SignalPqxdh.LegacyCosted.msgKeyPrfOracle) c) ts ε =
      evalLegCompFast primI0 legSmpEval (fun g a => qry (.inl g) a) true c ts ε :=
  evalLegCompFast_liftPrimComp _root_.SignalPqxdh.LegacyCosted.msgKeyPrfOracle legSmpEval qry true c ts ε

private theorem evalF_check_rw {α : Type} {P : Option α → Bool} {x y : Option α}
    (h : x = y) (hp : P y = true) : P x = true := h.symm ▸ hp

private theorem lits_bind {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} {SmpF : I.smp.Samp → Bool}
    {B : ℕ} {Γ : List PT} {a b : PT} {c : Comp pqxdhOps I Γ a} {k : Comp pqxdhOps I (a :: Γ) b}
    (hc : compLitsLeBPqFast I SmpF B c = true) (hk : compLitsLeBPqFast I SmpF B k = true) :
    compLitsLeBPqFast I SmpF B (.bind c k) = true := bAnd_true_intro hc hk

private theorem lits_letV {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} {SmpF : I.smp.Samp → Bool}
    {B : ℕ} {Γ : List PT} {a b : PT} {e : Expr pqxdhOps Γ a} {k : Comp pqxdhOps I (a :: Γ) b}
    (he : compLitsLeBPqFast I SmpF B (.ret e) = true) (hk : compLitsLeBPqFast I SmpF B k = true) :
    compLitsLeBPqFast I SmpF B (.bind (.ret e) k) = true := bAnd_true_intro he hk

private theorem lits_ite {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} {SmpF : I.smp.Samp → Bool}
    {B : ℕ} {Γ : List PT} {t : PT} {e : Expr pqxdhOps Γ .bool} {c d : Comp pqxdhOps I Γ t}
    (he : compLitsLeBPqFast I SmpF B (.ret e) = true)
    (hc : compLitsLeBPqFast I SmpF B c = true) (hd : compLitsLeBPqFast I SmpF B d = true) :
    compLitsLeBPqFast I SmpF B (.ite e c d) = true := bAnd_true_intro he (bAnd_true_intro hc hd)

private theorem lits_caseOpt {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} {SmpF : I.smp.Samp → Bool}
    {B : ℕ} {Γ : List PT} {a t : PT} {e : Expr pqxdhOps Γ (.opt a)}
    {n : Comp pqxdhOps I Γ t} {s : Comp pqxdhOps I (a :: Γ) t}
    (he : compLitsLeBPqFast I SmpF B (.ret e) = true)
    (hn : compLitsLeBPqFast I SmpF B n = true) (hs : compLitsLeBPqFast I SmpF B s = true) :
    compLitsLeBPqFast I SmpF B (.caseOpt e n s) = true := bAnd_true_intro he (bAnd_true_intro hn hs)

/-- Strip `liftPrimComp` from `compLitsLeBPqFast` on `mkSendLegSendHC` once. -/
private theorem lits_mkSendSend_fast (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    compLitsLeBPqFast mkI0 (psampLitsLeBFast 4096) 4096 (mkSendLegSendHC S K_on K_ro opk) = true := by
  unfold mkSendLegSendHC finishPreparedSendMkChalHC sampleMkSendChalKC
  exact lits_letV rfl <| lits_letV rfl <| lits_letV rfl <| lits_letV rfl <| lits_letV rfl <|
    lits_letV rfl <| lits_letV rfl <| lits_letV rfl <| lits_letV rfl <| lits_letV rfl <|
    lits_letV rfl <|
    lits_ite (by cases opk <;> rfl) rfl <|
    lits_bind ((compLitsLeBPqFast_liftPrim 4096 _).trans (by cases opk <;> krfl)) <|
    lits_caseOpt rfl rfl <|
    lits_letV rfl <| lits_letV rfl <|
    lits_bind ((compLitsLeBPqFast_liftPrim 4096 _).trans (by krfl)) <|
    lits_letV rfl <| lits_letV rfl <|
    lits_letV rfl <| lits_letV rfl <| lits_letV rfl <| lits_letV rfl <| lits_letV rfl <| lits_letV rfl <|
    lits_bind ((compLitsLeBPqFast_liftPrim 4096 _).trans (by krfl)) <|
    lits_caseOpt rfl (by krfl) <|
    lits_letV rfl <| lits_letV rfl <| lits_letV rfl <|
    lits_bind (lits_ite rfl (lits_ite rfl rfl (lits_ite rfl rfl ((compLitsLeBPqFast_liftPrim 4096 _).trans (by krfl))))
      ((compLitsLeBPqFast_liftPrim 4096 _).trans (by krfl))) <|
    lits_letV (by krfl) <|
    lits_bind ((compLitsLeBPqFast_liftPrim 4096 _).trans (by krfl)) <|
    lits_bind ((compLitsLeBPqFast_liftPrim 4096 _).trans (by krfl)) <|
    lits_letV rfl rfl

/-- Strip `liftPrimComp` from `compLitsLeBPqFast` on `mkSendLegRecvHC` once. -/
private theorem lits_mkSendRecv_fast (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    compLitsLeBPqFast mkI0 (psampLitsLeBFast 4096) 4096 (mkSendLegRecvHC S K_on K_ro opk) = true := by
  unfold mkSendLegRecvHC evalRecvScheduleMkChalKC evalTypeARecvMkChalKC evalTypeAMkChalKC
  exact lits_letV rfl <| lits_letV rfl <| lits_letV rfl <| lits_letV rfl <| lits_letV rfl <|
    lits_letV rfl <| lits_letV rfl <| lits_letV rfl <|
    lits_bind ((compLitsLeBPqFast_liftPrim 4096 _).trans (by cases opk <;> krfl)) <|
    lits_caseOpt rfl rfl <|
    lits_bind (lits_letV rfl <| lits_caseOpt rfl ((compLitsLeBPqFast_liftPrim 4096 _).trans (by krfl)) <|
      lits_ite rfl
        (lits_letV rfl <| lits_bind ((compLitsLeBPqFast_liftPrim 4096 _).trans (by krfl)) <|
          lits_caseOpt rfl rfl <| lits_letV rfl <|
          lits_bind (lits_caseOpt (by krfl)
            (lits_bind ((compLitsLeBPqFast_liftPrim 4096 _).trans (by krfl)) rfl) <|
            lits_letV rfl <| lits_ite rfl
              (lits_ite (by krfl) rfl ((compLitsLeBPqFast_liftPrim 4096 _).trans (by krfl)))
              (lits_ite rfl (lits_bind rfl rfl) (lits_bind ((compLitsLeBPqFast_liftPrim 4096 _).trans (by krfl)) rfl))) <|
          lits_bind ((compLitsLeBPqFast_liftPrim 4096 _).trans (by krfl)) <| lits_caseOpt rfl rfl rfl)
        ((compLitsLeBPqFast_liftPrim 4096 _).trans (by krfl))) <|
    lits_letV rfl <|
    lits_bind ((compLitsLeBPqFast_liftPrim 4096 _).trans (by krfl)) rfl

private theorem caps_bind {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ : List PT} {a b : PT} {c : Comp pqxdhOps I Γ a} {k : Comp pqxdhOps I (a :: Γ) b} {acc l1 l2 : List ℕ}
    (hk : compLoopCapsPqAcc I k acc = l1) (hc : compLoopCapsPqAcc I c l1 = l2) :
    compLoopCapsPqAcc I (.bind c k) acc = l2 := by
  change compLoopCapsPqAcc I c (compLoopCapsPqAcc I k acc) = l2; rw [hk, hc]

private theorem caps_bind_congr {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ : List PT} {a b : PT} {c : Comp pqxdhOps I Γ a} {k : Comp pqxdhOps I (a :: Γ) b} {acc : List ℕ}
    {f : List ℕ → List ℕ} {l1 : List ℕ}
    (hk : compLoopCapsPqAcc I k acc = l1) (hc : ∀ a0, compLoopCapsPqAcc I c a0 = f a0) :
    compLoopCapsPqAcc I (.bind c k) acc = f l1 := by
  change compLoopCapsPqAcc I c (compLoopCapsPqAcc I k acc) = f l1; rw [hk, hc]

private theorem caps_letV_id {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ : List PT} {a b : PT} {e : Expr pqxdhOps Γ a} {k : Comp pqxdhOps I (a :: Γ) b} {acc l : List ℕ}
    (he : ∀ a0, compLoopCapsPqAcc I (.ret e) a0 = a0) (hk : compLoopCapsPqAcc I k acc = l) :
    compLoopCapsPqAcc I (.bind (.ret e) k) acc = l :=
  caps_bind_congr hk he

private theorem caps_ite_id {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ : List PT} {t : PT} {e : Expr pqxdhOps Γ .bool} {c d : Comp pqxdhOps I Γ t} {acc l1 l2 : List ℕ}
    (he : ∀ a0, compLoopCapsPqAcc I (.ret e) a0 = a0)
    (hd : compLoopCapsPqAcc I d acc = l1) (hc : compLoopCapsPqAcc I c l1 = l2) :
    compLoopCapsPqAcc I (.ite e c d) acc = l2 := by
  change compLoopCapsPqAcc I (.ret e) (compLoopCapsPqAcc I c (compLoopCapsPqAcc I d acc)) = l2
  rw [hd, hc, he]

private theorem caps_caseOpt {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ : List PT} {a t : PT} {e : Expr pqxdhOps Γ (.opt a)}
    {n : Comp pqxdhOps I Γ t} {s : Comp pqxdhOps I (a :: Γ) t} {acc l1 l2 l3 : List ℕ}
    (hs : compLoopCapsPqAcc I s acc = l1) (hn : compLoopCapsPqAcc I n l1 = l2)
    (he : compLoopCapsPqAcc I (.ret e) l2 = l3) :
    compLoopCapsPqAcc I (.caseOpt e n s) acc = l3 := by
  change compLoopCapsPqAcc I (.ret e) (compLoopCapsPqAcc I n (compLoopCapsPqAcc I s acc)) = l3
  rw [hs, hn, he]

private theorem caps_caseOpt_id {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ : List PT} {a t : PT} {e : Expr pqxdhOps Γ (.opt a)}
    {n : Comp pqxdhOps I Γ t} {s : Comp pqxdhOps I (a :: Γ) t} {acc l1 l2 : List ℕ}
    (he : ∀ a0, compLoopCapsPqAcc I (.ret e) a0 = a0)
    (hs : compLoopCapsPqAcc I s acc = l1) (hn : compLoopCapsPqAcc I n l1 = l2) :
    compLoopCapsPqAcc I (.caseOpt e n s) acc = l2 := by
  change compLoopCapsPqAcc I (.ret e) (compLoopCapsPqAcc I n (compLoopCapsPqAcc I s acc)) = l2
  rw [hs, hn, he]

private theorem eval_mkRecvSched_strip
    (qry : (g : mkI0.Tag) → LShp (mkI0.dom g) → Option (LShp (mkI0.cod g) × WorkP))
    (K_on K_ro : ℕ) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (idx : Var Γ₁ .nat) (slots : Var Γ₂ slotOfSidTy) (mst : Var Γ₃ authM5StateTy)
    (p : Var Γ₄ preparedM5RecvTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    (ts : List FuelTag) (ε : FEnv Δ) :
    evalLegCompFast mkI0 legSmpEval qry true (evalRecvScheduleMkChalKC K_on K_ro idx slots mst p) ts ε =
    optB (evalLegExprFast true (m5Upd (v mst) (hyb := pmrHstDec (v p))) ts ε) fun rm =>
      optB (optB (evalLegExprFast true (pmrMatched? (v (Δ := authM5StateTy :: Δ) p)) rm.2.2 (rm.1, ε)) fun re =>
        optB (evalLegCompFast pqPrimIface legSmpEval (fun g a => qry (.inl g) a) true
            (evalRecvScheduleG3_7KC K_on K_ro (Γ₁ := authM5StateTy :: Δ) (Δ := authM5StateTy :: Δ) .zero p) re.2.2 (rm.1, ε)) fun rn =>
          optB (optB (evalLegExprFast true (pmrSameEph (v (Δ := idealAuthSessionTy :: authM5StateTy :: Δ) p)) rn.2.2 (re.1.2, rm.1, ε)) fun rb =>
            optB (evalLegCompFast mkI0 legSmpEval qry true
                (evalTypeARecvMkChalKC K_on idx slots mst p (Δ := idealAuthSessionTy :: authM5StateTy :: Δ) (.zero : Var (idealAuthSessionTy :: authM5StateTy :: Δ) idealAuthSessionTy)) rb.2.2 (re.1.2, rm.1, ε)) fun rc =>
              optB (evalLegCompFast pqPrimIface legSmpEval (fun g a => qry (.inl g) a) true
                  (evalRecvScheduleG3_7KC K_on K_ro (Γ₁ := authM5StateTy :: Δ) (Δ := idealAuthSessionTy :: authM5StateTy :: Δ) .zero p) rc.2.2 (re.1.2, rm.1, ε)) fun rd =>
                match rb.1 with
                | BoolAbs.bot => some (lBot _, rb.2.1, rd.2.2)
                | BoolAbs.tt => some (rc.1, fWorkAdd rb.2.1 rc.2.1, rd.2.2)
                | BoolAbs.ff => some (rd.1, fWorkAdd rb.2.1 rd.2.1, rd.2.2)
                | BoolAbs.top => some (lJoinF _ rc.1 rd.1, fWorkAdd rb.2.1 (fWorkJoin rc.2.1 rd.2.1), rd.2.2)) fun rs =>
            match re.1.1 with
            | .bot => some (lBot _, re.2.1, rs.2.2)
            | .none => some (rn.1, fWorkAdd re.2.1 rn.2.1, rs.2.2)
            | .some => some (rs.1, fWorkAdd re.2.1 rs.2.1, rs.2.2)
            | .any => some (lJoinF _ rn.1 rs.1, fWorkAdd re.2.1 (fWorkJoin rn.2.1 rs.2.1), rs.2.2)) fun rk =>
        some (rk.1, fWorkAdd rm.2.1 rk.2.1, rk.2.2) := by
  dsimp only [evalRecvScheduleMkChalKC, letV, letC, caseOptV]
  refine evalF_bind_r fun rm => ?_
  refine evalF_caseOpt_congr (Γ := authM5StateTy :: Δ) (ε := (rm.1, ε))
    (fn := fun ts1 => evalLegCompFast pqPrimIface legSmpEval (fun g a => qry (.inl g) a) true
      (evalRecvScheduleG3_7KC K_on K_ro (Γ₁ := authM5StateTy :: Δ) (Δ := authM5StateTy :: Δ) .zero p) ts1 (rm.1, ε))
    (fs := fun ts2 va =>
      optB (evalLegExprFast true (pmrSameEph (v (Δ := idealAuthSessionTy :: authM5StateTy :: Δ) p)) ts2 (va, rm.1, ε)) fun rb =>
        optB (evalLegCompFast mkI0 legSmpEval qry true
            (evalTypeARecvMkChalKC K_on idx slots mst p (Δ := idealAuthSessionTy :: authM5StateTy :: Δ) (.zero : Var (idealAuthSessionTy :: authM5StateTy :: Δ) idealAuthSessionTy)) rb.2.2 (va, rm.1, ε)) fun rc =>
          optB (evalLegCompFast pqPrimIface legSmpEval (fun g a => qry (.inl g) a) true
              (evalRecvScheduleG3_7KC K_on K_ro (Γ₁ := authM5StateTy :: Δ) (Δ := idealAuthSessionTy :: authM5StateTy :: Δ) .zero p) rc.2.2 (va, rm.1, ε)) fun rd =>
            match rb.1 with
            | BoolAbs.bot => some (lBot _, rb.2.1, rd.2.2)
            | BoolAbs.tt => some (rc.1, fWorkAdd rb.2.1 rc.2.1, rd.2.2)
            | BoolAbs.ff => some (rd.1, fWorkAdd rb.2.1 rd.2.1, rd.2.2)
            | BoolAbs.top => some (lJoinF _ rc.1 rd.1, fWorkAdd rb.2.1 (fWorkJoin rc.2.1 rd.2.1), rd.2.2))
    ?_ ?_
  · intro ts1
    exact evalMk_liftPrim (Γ := authM5StateTy :: Δ) qry _ ts1 (rm.1, ε)
  · intro ts2 va
    refine evalF_ite_d (Γ := idealAuthSessionTy :: authM5StateTy :: Δ) (ε := (va, rm.1, ε))
      (fd := fun ts3 => evalLegCompFast pqPrimIface legSmpEval (fun g a => qry (.inl g) a) true
        (evalRecvScheduleG3_7KC K_on K_ro (Γ₁ := authM5StateTy :: Δ) (Δ := idealAuthSessionTy :: authM5StateTy :: Δ) .zero p) ts3 (va, rm.1, ε))
      ?_
    intro ts3
    exact evalMk_liftPrim (Γ := idealAuthSessionTy :: authM5StateTy :: Δ) qry _ ts3 (va, rm.1, ε)


private theorem evalF_let0 {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {smpEval : (s : I.smp.Samp) → Option (LShp (I.smp.sTy s) × WorkP)}
    {qry : (g : I.Tag) → LShp (I.dom g) → Option (LShp (I.cod g) × WorkP)}
    {Γ : List PT} {a b : PT} {e : Expr pqxdhOps Γ a} {k : Comp pqxdhOps I (a :: Γ) b}
    {ts : List FuelTag} {ε : FEnv Γ} (ra : LShp a)
    (he : evalLegExprFast true e ts ε = some (ra, WorkP.zero, ts))
    {rhs : Option (LShp b × WorkP × List FuelTag)}
    (hk : evalLegCompFast I smpEval qry true k ts (ra, ε) = rhs) :
    evalLegCompFast I smpEval qry true (.bind (.ret e) k) ts ε = rhs := by
  change optB (evalLegExprFast true e ts ε) (fun ra =>
    optB (evalLegCompFast I smpEval qry true k ra.2.2 (ra.1, ε))
      (fun rk => some (rk.1, fWorkAdd ra.2.1 rk.2.1, rk.2.2))) = rhs
  rw [he]; dsimp only [optB]
  rw [hk]
  rcases rhs with _ | ⟨x, ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9⟩, ts'⟩
  · rfl
  · change some (x, WorkP.mk (0 + w1) (0 + w2) (0 + w3) (0 + w4) (0 + w5)
      (0 + w6) (0 + w7) (0 + w8) (0 + w9), ts') = _
    simp only [Nat.zero_add]

private theorem eval_mkSendRecv_strip
    (qry : (g : mkI0.Tag) → LShp (mkI0.dom g) → Option (LShp (mkI0.cod g) × WorkP))
    (S : Setup) (K_on K_ro : ℕ) (opk : Bool) (ts : List FuelTag)
    (sS : LShp mkSendStTy) (xS : LShp recvQTy) (shS : LShp idealShadowTy) :
    evalLegCompFast mkI0 legSmpEval qry true (mkSendLegRecvHC S K_on K_ro opk) ts (((sS, xS), shS), ()) =
      let ε8 : FEnv mkRecvCtx8 :=
        (sS.2.2.2.2, sS.2.2.2.1, sS.2.2.1, sS.2.1, sS.1, shS, xS, sS, ((sS, xS), shS), ())
      optB (evalLegCompFast primI0 legSmpEval (fun g a => qry (.inl g) a) true
          (prepareAuthM5RecvHC true S K_on opk
            (Γ₁ := [authM5StateTy, slotOfSidTy, .nat, .nat, .bool, idealShadowTy, recvQTy, mkSendStTy, .prod (.prod mkSendStTy recvQTy) idealShadowTy])
            (Γ₂ := [recvQTy, mkSendStTy, .prod (.prod mkSendStTy recvQTy) idealShadowTy])
            (Γ₃ := [idealShadowTy, recvQTy, mkSendStTy, .prod (.prod mkSendStTy recvQTy) idealShadowTy])
            (Δ := mkRecvCtx8) .zero .zero .zero) ts ε8) fun rp =>
        optB (optB (evalLegExprFast true (.var .zero : Expr pqxdhOps (.opt preparedM5RecvTy :: mkRecvCtx8) (.opt preparedM5RecvTy)) rp.2.2 (rp.1, ε8)) fun re =>
          optB (evalLegCompFast mkI0 legSmpEval qry true
              (.ret (.pair (.pair aNone (v (Γ := [mkSendStTy, .prod (.prod mkSendStTy recvQTy) idealShadowTy]) (Δ := .opt preparedM5RecvTy :: mkRecvCtx8) .zero))
                (v (Γ := [idealShadowTy, recvQTy, mkSendStTy, .prod (.prod mkSendStTy recvQTy) idealShadowTy]) (Δ := .opt preparedM5RecvTy :: mkRecvCtx8) .zero)))
              re.2.2 (rp.1, ε8)) fun rn =>
            optB (optB (optB (evalLegExprFast true
                (m5Upd (v (Γ := mkRecvCtx8) (Δ := preparedM5RecvTy :: .opt preparedM5RecvTy :: mkRecvCtx8) .zero)
                  (hyb := pmrHstDec (v (Γ := preparedM5RecvTy :: .opt preparedM5RecvTy :: mkRecvCtx8) .zero)))
                rn.2.2 (re.1.2, rp.1, ε8)) fun rm =>
              optB (optB (evalLegExprFast true (pmrMatched? (v (Γ := preparedM5RecvTy :: .opt preparedM5RecvTy :: mkRecvCtx8) (Δ := authM5StateTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: mkRecvCtx8) .zero)) rm.2.2 (rm.1, re.1.2, rp.1, ε8)) fun re2 =>
                optB (evalLegCompFast primI0 legSmpEval (fun g a => qry (.inl g) a) true
                    (evalRecvScheduleG3_7KC K_on K_ro
                      (Γ₁ := authM5StateTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: mkRecvCtx8)
                      (Γ₂ := preparedM5RecvTy :: .opt preparedM5RecvTy :: mkRecvCtx8)
                      (Δ := authM5StateTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: mkRecvCtx8) .zero .zero)
                    re2.2.2 (rm.1, re.1.2, rp.1, ε8)) fun rn2 =>
                  optB (optB (evalLegExprFast true (pmrSameEph (v (Γ := preparedM5RecvTy :: .opt preparedM5RecvTy :: mkRecvCtx8) (Δ := idealAuthSessionTy :: authM5StateTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: mkRecvCtx8) .zero)) rn2.2.2 (re2.1.2, rm.1, re.1.2, rp.1, ε8)) fun rb =>
                    optB (evalLegCompFast mkI0 legSmpEval qry true
                        (evalTypeARecvMkChalKC K_on
                          (Γ₁ := [.nat, .bool, idealShadowTy, recvQTy, mkSendStTy, .prod (.prod mkSendStTy recvQTy) idealShadowTy])
                          (Γ₂ := [slotOfSidTy, .nat, .nat, .bool, idealShadowTy, recvQTy, mkSendStTy, .prod (.prod mkSendStTy recvQTy) idealShadowTy])
                          (Γ₃ := mkRecvCtx8)
                          (Γ₄ := preparedM5RecvTy :: .opt preparedM5RecvTy :: mkRecvCtx8)
                          (Δ := idealAuthSessionTy :: authM5StateTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: mkRecvCtx8)
                          .zero .zero .zero .zero
                          (.zero : Var (idealAuthSessionTy :: authM5StateTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: mkRecvCtx8) idealAuthSessionTy))
                        rb.2.2 (re2.1.2, rm.1, re.1.2, rp.1, ε8)) fun rc =>
                      optB (evalLegCompFast primI0 legSmpEval (fun g a => qry (.inl g) a) true
                          (evalRecvScheduleG3_7KC K_on K_ro
                            (Γ₁ := authM5StateTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: mkRecvCtx8)
                            (Γ₂ := preparedM5RecvTy :: .opt preparedM5RecvTy :: mkRecvCtx8)
                            (Δ := idealAuthSessionTy :: authM5StateTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: mkRecvCtx8) .zero .zero)
                          rc.2.2 (re2.1.2, rm.1, re.1.2, rp.1, ε8)) fun rd =>
                        match rb.1 with
                        | BoolAbs.bot => some (lBot _, rb.2.1, rd.2.2)
                        | BoolAbs.tt => some (rc.1, fWorkAdd rb.2.1 rc.2.1, rd.2.2)
                        | BoolAbs.ff => some (rd.1, fWorkAdd rb.2.1 rd.2.1, rd.2.2)
                        | BoolAbs.top => some (lJoinF _ rc.1 rd.1, fWorkAdd rb.2.1 (fWorkJoin rc.2.1 rd.2.1), rd.2.2)) fun rs2 =>
                    match re2.1.1 with
                    | .bot => some (lBot _, re2.2.1, rs2.2.2)
                    | .none => some (rn2.1, fWorkAdd re2.2.1 rn2.2.1, rs2.2.2)
                    | .some => some (rs2.1, fWorkAdd re2.2.1 rs2.2.1, rs2.2.2)
                    | .any => some (lJoinF _ rn2.1 rs2.1, fWorkAdd re2.2.1 (fWorkJoin rn2.2.1 rs2.2.1), rs2.2.2)) fun rk2 =>
                some (rk2.1, fWorkAdd rm.2.1 rk2.2.1, rk2.2.2)) fun rsr =>
              optB (optB (evalLegExprFast true (pmrTag (v (Γ := preparedM5RecvTy :: .opt preparedM5RecvTy :: mkRecvCtx8) (Δ := m5RecvSchedResTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: mkRecvCtx8) .zero)) rsr.2.2 (rsr.1, re.1.2, rp.1, ε8)) fun rtg =>
                optB (optB (evalLegCompFast primI0 legSmpEval (fun g a => qry (.inl g) a) true
                    (finishAuthM5RecvKC true S K_on
                      (Γ₁ := recvFinishTagTy :: m5RecvSchedResTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: mkRecvCtx8)
                      (Δ := recvFinishTagTy :: m5RecvSchedResTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: mkRecvCtx8)
                      .zero (v (Γ := m5RecvSchedResTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: mkRecvCtx8) .zero))
                    rtg.2.2 (rtg.1, rsr.1, re.1.2, rp.1, ε8)) fun rfin =>
                  optB (evalLegCompFast (Γ := RSM5 :: recvFinishTagTy :: m5RecvSchedResTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: mkRecvCtx8) mkI0 legSmpEval qry true
                      (.ret (.pair (.pair (.fst (v (Γ := RSM5 :: recvFinishTagTy :: m5RecvSchedResTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: mkRecvCtx8) .zero))
                        (mkStMk
                          (v (Γ := [.bool, idealShadowTy, recvQTy, mkSendStTy, .prod (.prod mkSendStTy recvQTy) idealShadowTy]) .zero)
                          (v (Γ := [.nat, .bool, idealShadowTy, recvQTy, mkSendStTy, .prod (.prod mkSendStTy recvQTy) idealShadowTy]) .zero)
                          (v (Γ := [.nat, .nat, .bool, idealShadowTy, recvQTy, mkSendStTy, .prod (.prod mkSendStTy recvQTy) idealShadowTy]) .zero)
                          (v (Γ := [slotOfSidTy, .nat, .nat, .bool, idealShadowTy, recvQTy, mkSendStTy, .prod (.prod mkSendStTy recvQTy) idealShadowTy]) .zero)
                          (.snd (v (Γ := RSM5 :: recvFinishTagTy :: m5RecvSchedResTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: mkRecvCtx8) .zero))))
                        (v (Γ := [idealShadowTy, recvQTy, mkSendStTy, .prod (.prod mkSendStTy recvQTy) idealShadowTy]) .zero)))
                      rfin.2.2 (rfin.1, rtg.1, rsr.1, re.1.2, rp.1, ε8)) fun rout =>
                    some (rout.1, fWorkAdd rfin.2.1 rout.2.1, rout.2.2)) fun rk3 =>
                  some (rk3.1, fWorkAdd rtg.2.1 rk3.2.1, rk3.2.2)) fun rk4 =>
                some (rk4.1, fWorkAdd rsr.2.1 rk4.2.1, rk4.2.2)) fun rs =>
              match re.1.1 with
              | .bot => some (lBot _, re.2.1, rs.2.2)
              | .none => some (rn.1, fWorkAdd re.2.1 rn.2.1, rs.2.2)
              | .some => some (rs.1, fWorkAdd re.2.1 rs.2.1, rs.2.2)
              | .any => some (lJoinF _ rn.1 rs.1, fWorkAdd re.2.1 (fWorkJoin rn.2.1 rs.2.1), rs.2.2)) fun rk =>
          some (rk.1, fWorkAdd rp.2.1 rk.2.1, rk.2.2) := by
  unfold mkSendLegRecvHC
  refine evalF_let0 sS rfl <| evalF_let0 xS rfl <| evalF_let0 shS rfl <| evalF_let0 sS.1 rfl <|
    evalF_let0 sS.2.1 rfl <| evalF_let0 sS.2.2.1 rfl <| evalF_let0 sS.2.2.2.1 rfl <|
    evalF_let0 sS.2.2.2.2 rfl <| ?_
  refine evalF_bind_congr (evalMk_liftPrim (Γ := mkRecvCtx8) qry _ ts _) fun rp => ?_
  refine evalF_caseOpt_congr (Γ := .opt preparedM5RecvTy :: mkRecvCtx8) (ε := (rp.1, _))
    (fs := fun ts2 va =>
      optB (optB (evalLegExprFast true
          (m5Upd (v (Γ := mkRecvCtx8) (Δ := preparedM5RecvTy :: .opt preparedM5RecvTy :: mkRecvCtx8) .zero)
            (hyb := pmrHstDec (v (Γ := preparedM5RecvTy :: .opt preparedM5RecvTy :: mkRecvCtx8) .zero)))
          ts2 (va, rp.1, _)) fun rm =>
        optB (optB (evalLegExprFast true (pmrMatched? (v (Γ := preparedM5RecvTy :: .opt preparedM5RecvTy :: mkRecvCtx8) (Δ := authM5StateTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: mkRecvCtx8) .zero)) rm.2.2 (rm.1, va, rp.1, _)) fun re2 =>
          optB (evalLegCompFast primI0 legSmpEval (fun g a => qry (.inl g) a) true
              (evalRecvScheduleG3_7KC K_on K_ro
                (Γ₁ := authM5StateTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: mkRecvCtx8)
                (Γ₂ := preparedM5RecvTy :: .opt preparedM5RecvTy :: mkRecvCtx8)
                (Δ := authM5StateTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: mkRecvCtx8) .zero .zero)
              re2.2.2 (rm.1, va, rp.1, _)) fun rn2 =>
            optB (optB (evalLegExprFast true (pmrSameEph (v (Γ := preparedM5RecvTy :: .opt preparedM5RecvTy :: mkRecvCtx8) (Δ := idealAuthSessionTy :: authM5StateTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: mkRecvCtx8) .zero)) rn2.2.2 (re2.1.2, rm.1, va, rp.1, _)) fun rb =>
              optB (evalLegCompFast mkI0 legSmpEval qry true
                  (evalTypeARecvMkChalKC K_on
                    (Γ₁ := [.nat, .bool, idealShadowTy, recvQTy, mkSendStTy, .prod (.prod mkSendStTy recvQTy) idealShadowTy])
                    (Γ₂ := [slotOfSidTy, .nat, .nat, .bool, idealShadowTy, recvQTy, mkSendStTy, .prod (.prod mkSendStTy recvQTy) idealShadowTy])
                    (Γ₃ := mkRecvCtx8)
                    (Γ₄ := preparedM5RecvTy :: .opt preparedM5RecvTy :: mkRecvCtx8)
                    (Δ := idealAuthSessionTy :: authM5StateTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: mkRecvCtx8)
                    .zero .zero .zero .zero
                    (.zero : Var (idealAuthSessionTy :: authM5StateTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: mkRecvCtx8) idealAuthSessionTy))
                  rb.2.2 (re2.1.2, rm.1, va, rp.1, _)) fun rc =>
                optB (evalLegCompFast primI0 legSmpEval (fun g a => qry (.inl g) a) true
                    (evalRecvScheduleG3_7KC K_on K_ro
                      (Γ₁ := authM5StateTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: mkRecvCtx8)
                      (Γ₂ := preparedM5RecvTy :: .opt preparedM5RecvTy :: mkRecvCtx8)
                      (Δ := idealAuthSessionTy :: authM5StateTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: mkRecvCtx8) .zero .zero)
                    rc.2.2 (re2.1.2, rm.1, va, rp.1, _)) fun rd =>
                  match rb.1 with
                  | BoolAbs.bot => some (lBot _, rb.2.1, rd.2.2)
                  | BoolAbs.tt => some (rc.1, fWorkAdd rb.2.1 rc.2.1, rd.2.2)
                  | BoolAbs.ff => some (rd.1, fWorkAdd rb.2.1 rd.2.1, rd.2.2)
                  | BoolAbs.top => some (lJoinF _ rc.1 rd.1, fWorkAdd rb.2.1 (fWorkJoin rc.2.1 rd.2.1), rd.2.2)) fun rs2 =>
              match re2.1.1 with
              | .bot => some (lBot _, re2.2.1, rs2.2.2)
              | .none => some (rn2.1, fWorkAdd re2.2.1 rn2.2.1, rs2.2.2)
              | .some => some (rs2.1, fWorkAdd re2.2.1 rs2.2.1, rs2.2.2)
              | .any => some (lJoinF _ rn2.1 rs2.1, fWorkAdd re2.2.1 (fWorkJoin rn2.2.1 rs2.2.1), rs2.2.2)) fun rk2 =>
          some (rk2.1, fWorkAdd rm.2.1 rk2.2.1, rk2.2.2)) fun rsr =>
        optB (optB (evalLegExprFast true (pmrTag (v (Γ := preparedM5RecvTy :: .opt preparedM5RecvTy :: mkRecvCtx8) (Δ := m5RecvSchedResTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: mkRecvCtx8) .zero)) rsr.2.2 (rsr.1, va, rp.1, _)) fun rtg =>
          optB (optB (evalLegCompFast primI0 legSmpEval (fun g a => qry (.inl g) a) true
              (finishAuthM5RecvKC true S K_on
                (Γ₁ := recvFinishTagTy :: m5RecvSchedResTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: mkRecvCtx8)
                (Δ := recvFinishTagTy :: m5RecvSchedResTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: mkRecvCtx8)
                .zero (v (Γ := m5RecvSchedResTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: mkRecvCtx8) .zero))
              rtg.2.2 (rtg.1, rsr.1, va, rp.1, _)) fun rfin =>
            optB (evalLegCompFast (Γ := RSM5 :: recvFinishTagTy :: m5RecvSchedResTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: mkRecvCtx8) mkI0 legSmpEval qry true
                (.ret (.pair (.pair (.fst (v (Γ := RSM5 :: recvFinishTagTy :: m5RecvSchedResTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: mkRecvCtx8) .zero))
                  (mkStMk
                    (v (Γ := [.bool, idealShadowTy, recvQTy, mkSendStTy, .prod (.prod mkSendStTy recvQTy) idealShadowTy]) .zero)
                    (v (Γ := [.nat, .bool, idealShadowTy, recvQTy, mkSendStTy, .prod (.prod mkSendStTy recvQTy) idealShadowTy]) .zero)
                    (v (Γ := [.nat, .nat, .bool, idealShadowTy, recvQTy, mkSendStTy, .prod (.prod mkSendStTy recvQTy) idealShadowTy]) .zero)
                    (v (Γ := [slotOfSidTy, .nat, .nat, .bool, idealShadowTy, recvQTy, mkSendStTy, .prod (.prod mkSendStTy recvQTy) idealShadowTy]) .zero)
                    (.snd (v (Γ := RSM5 :: recvFinishTagTy :: m5RecvSchedResTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: mkRecvCtx8) .zero))))
                  (v (Γ := [idealShadowTy, recvQTy, mkSendStTy, .prod (.prod mkSendStTy recvQTy) idealShadowTy]) .zero)))
                rfin.2.2 (rfin.1, rtg.1, rsr.1, va, rp.1, _)) fun rout =>
              some (rout.1, fWorkAdd rfin.2.1 rout.2.1, rout.2.2)) fun rk3 =>
            some (rk3.1, fWorkAdd rtg.2.1 rk3.2.1, rk3.2.2)) fun rk4 =>
          some (rk4.1, fWorkAdd rsr.2.1 rk4.2.1, rk4.2.2))
    (fun _ => rfl) fun ts2 va => ?_
  refine evalF_bind_congr (eval_mkRecvSched_strip qry K_on K_ro _ _ _ _ ts2 _) fun rsr => ?_
  refine evalF_bind_r fun rtg => ?_
  exact evalF_bind_l (evalMk_liftPrim qry _ rtg.2.2 _)

end FastRecEval

theorem eval_finTrue_dom (S : Setup) (K : ℕ) :
    checkFin 1000 72000000 1000000
      (evalCompR pqPrfMkIface pqMkHooksDom true tsFin
        (env1 (prfM5StShpW n0N, (BoolAbs.top, BoolAbs.top)))
        (rawMkPrimLift1 (finalizeAuthM5ClosedKC true S K))) = true :=
  checkFin_mapMkPrim_dom (finalizeAuthM5ClosedKC true S K) _ _ _ _ _ (by krfl)

theorem eval_finTrue_short (S : Setup) (K : ℕ) :
    checkShort
      (evalCompR pqPrfMkIface pqMkHooksShort true tsFin
        (env1 (prfM5StShpW n0N, (BoolAbs.top, BoolAbs.top)))
        (rawMkPrimLift1 (finalizeAuthM5ClosedKC true S K))) = true :=
  checkShort_mapMkPrim_short (finalizeAuthM5ClosedKC true S K) _ _ (by krfl)

theorem eval_slotSend_dom (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    checkWp1 (((prfRespOnOutW, prfM5StShpW nNext), slotMetaShpW nNext), prfIdealShpW nNext)
      3910000000 140000000 230000 0
      (evalCompR pqPrfMkIface pqMkHooksDom true tsSend
        (env1 (((prfM5StShpW n0N, slotMetaShpW n0N), sendShW), prfIdealShpW n0N))
        (rawMkPrimLift1 (m5SlotSendClosedHC S K_on K_ro opk))) = true := by
  refine checkWp1_mapMkPrim_dom (m5SlotSendClosedHC S K_on K_ro opk) _ _ _ _ _ _ _ ?_
  cases opk
  all_goals krfl

theorem eval_slotSend_short (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    checkShort
      (evalCompR pqPrfMkIface pqMkHooksShort true tsSend
        (env1 (((prfM5StShpW n0N, slotMetaShpW n0N), sendShW), prfIdealShpW n0N))
        (rawMkPrimLift1 (m5SlotSendClosedHC S K_on K_ro opk))) = true := by
  refine checkShort_mapMkPrim_short (m5SlotSendClosedHC S K_on K_ro opk) _ _ ?_
  cases opk
  all_goals krfl

theorem eval_slotSend_hon (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    checkHon1 (t := embedTy _) (((prfRespSendOutH S, prfM5StShpH nNext), slotMetaShpH nNext), prfIdealShpH nNext)
      (evalCompR pqPrfMkIface pqMkHooksHonest true tsSend
        (env1 (((prfM5StShpH n0N, slotMetaShpH n0N), sendShH), prfIdealShpH n0N))
        (rawMkPrimLift1 (m5SlotSendClosedHC S K_on K_ro opk))) = true := by
  refine checkHon1_mapMkPrim_hon (m5SlotSendClosedHC S K_on K_ro opk) _ _ _ ?_
  cases opk
  all_goals krfl

theorem eval_ckSendInit_dom (S : Setup) (K : ℕ) :
    checkWp1 ((), ckStShpW n0N) 100 0 0 0
      (evalCompR pqAuthPrimIface pqPrimHooksDom true [] (.cons (b32, b32) .nil)
        (rawPrimLift1 (ckSendInitDslK S K))) = true :=
  checkWp1_mapPrim_dom (ckSendInitDslK S K) _ _ _ _ _ _ _ (by krfl)

theorem eval_ckSendInit_hon (S : Setup) (K : ℕ) :
    checkHon1 ((), ckStShpH n0N)
      (evalCompR pqAuthPrimIface pqPrimHooksHonest true [] (.cons (b32, b32) .nil)
        (rawPrimLift1 (ckSendInitDslK S K))) = true :=
  checkHon1_mapPrim_hon (ckSendInitDslK S K) _ _ _ (by krfl)

theorem eval_ckSendSend_dom (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    checkWp1 ((prfRespOnOutW, ckStShpW nNext), prfIdealShpW nNext)
      3910000000 140000000 230000 0
      (evalCompR pqAuthPrimIface pqPrimHooksDom true tsSend
        (env1 ((ckStShpW n0N, sendShW), prfIdealShpW n0N))
        (rawPrimLift1 (ckSendLegSendHC S K_on K_ro opk))) = true := by
  refine checkWp1_mapPrim_dom (ckSendLegSendHC S K_on K_ro opk) _ _ _ _ _ _ _ ?_
  cases opk
  all_goals krfl

theorem eval_ckSendSend_short (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    checkShort
      (evalCompR pqPrfMkIface pqMkHooksShort true tsSend
        (env1 ((ckStShpW n0N, sendShW), prfIdealShpW n0N))
        (rawMkPrimLift1 (ckSendLegSendHC S K_on K_ro opk))) = true := by
  refine checkShort_mapMkPrim_short (ckSendLegSendHC S K_on K_ro opk) _ _ ?_
  cases opk
  all_goals krfl

theorem eval_ckSendSend_hon (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    checkHon1 (t := embedTy _) ((prfRespSendOutH S, ckStShpH nNext), prfIdealShpH nNext)
      (evalCompR pqAuthPrimIface pqPrimHooksHonest true tsSend
        (env1 ((ckStShpH n0N, sendShH), prfIdealShpH n0N))
        (rawPrimLift1 (ckSendLegSendHC S K_on K_ro opk))) = true := by
  refine checkHon1_mapPrim_hon (ckSendLegSendHC S K_on K_ro opk) _ _ _ ?_
  cases opk
  all_goals krfl

theorem eval_ckSendRecv_dom (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    checkWp1 ((prfRespOnOutW, prfM5StShpW nNext), prfIdealShpW nNext)
      2600000000 900000000 200000 0
      (evalCompR pqAuthPrimIface pqPrimHooksDom true (tsCkRecv opk)
        (env1 ((prfM5StShpW n0N, recvShW), prfIdealShpW n0N))
        (rawPrimLift1 (ckSendLegRecvHC S K_on K_ro opk))) = true := by
  refine checkWp1_mapPrim_dom (ckSendLegRecvHC S K_on K_ro opk) _ _ _ _ _ _ _ ?_
  cases opk
  all_goals krfl

theorem eval_ckSendRecv_short32 (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    checkShort
      (evalCompR pqPrfMkIface pqMkHooksShort true (tsCkRecv opk)
        (env1 ((prfM5StShpW n0N, recvShLen32), prfIdealShpW n0N))
        (rawMkPrimLift1 (ckSendLegRecvHC S K_on K_ro opk))) = true := by
  refine checkShort_mapMkPrim_short (ckSendLegRecvHC S K_on K_ro opk) _ _ ?_
  cases opk
  all_goals krfl

theorem eval_ckSendRecv_hon (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    checkHon1 (t := embedTy _) ((respRecvOutH S, prfM5StShpH nNext), prfIdealShpH nNext)
      (evalCompR pqAuthPrimIface pqPrimHooksHonest true (tsCkRecv opk)
        (env1 ((prfM5StShpH n0N, recvShH), prfIdealShpH n0N))
        (rawPrimLift1 (ckSendLegRecvHC S K_on K_ro opk))) = true := by
  refine checkHon1_mapPrim_hon (ckSendLegRecvHC S K_on K_ro opk) _ _ _ ?_
  cases opk
  all_goals krfl

theorem eval_ckSendRecv_honSt (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    checkHon1 (t := embedTy _) ((RShp.join authRespAtomicTy prfRespOnOutW (respRecvOutH S), prfM5StShpH nNext), prfIdealShpH nNext)
      (evalCompR pqAuthPrimIface pqPrimHooksHonest true (tsCkRecv opk)
        (env1 ((prfM5StShpH n0N, recvShW), prfIdealShpH n0N))
        (rawPrimLift1 (ckSendLegRecvHC S K_on K_ro opk))) = true := by
  refine checkHon1_mapPrim_hon (ckSendLegRecvHC S K_on K_ro opk) _ _ _ ?_
  cases opk
  all_goals krfl

theorem eval_ckSendRecv_shortKem (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    checkHon1 (t := embedTy _) ((respRecvShortKemOutH S, prfM5StShpH nNext), prfIdealShpH nNext)
      (evalCompR pqAuthPrimIface pqPrimHooksHonest true (tsCkRecv opk)
        (env1 ((prfM5StShpH n0N, recvShShortH), prfIdealShpH n0N))
        (rawPrimLift1 (ckSendLegRecvHC S K_on K_ro opk))) = true := by
  refine checkHon1_mapPrim_hon (ckSendLegRecvHC S K_on K_ro opk) _ _ _ ?_
  cases opk
  all_goals krfl

theorem eval_mkSendInit_dom (S : Setup) (K : ℕ) :
    checkWp1 ((), mkStShpW n0N) 100 0 0 0
      (evalCompR pqPrfMkIface pqMkHooksDom true [] (.cons () .nil)
        (rawMkLift1 (mkSendInitDslK S K))) = true :=
  checkWp1_mapMk_dom (mkSendInitDslK S K) _ _ _ _ _ _ _ (by krfl)

theorem eval_mkSendInit_hon (S : Setup) (K : ℕ) :
    checkHon1 ((), mkStShpH n0N)
      (evalCompR pqPrfMkIface pqMkHooksHonest true [] (.cons () .nil)
        (rawMkLift1 (mkSendInitDslK S K))) = true :=
  checkHon1_mapMk_hon (mkSendInitDslK S K) _ _ _ (by krfl)

theorem eval_mkSendSend_dom (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    checkWp1 ((prfRespOnOutW, mkStShpW nNext), prfIdealShpW nNext)
      3910000000 140000000 230000 0
      (evalCompR pqPrfMkIface pqMkHooksDom true tsSend
        (env1 ((mkStShpW n0N, sendShW), prfIdealShpW n0N))
        (rawMkLift1 (mkSendLegSendHC S K_on K_ro opk))) = true := by
  refine checkWp1_mapMk_dom (mkSendLegSendHC S K_on K_ro opk) _ _ _ _ _ _ _ ?_
  cases opk
  all_goals krfl

theorem eval_mkSendSend_short (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    checkShort
      (evalCompR pqPrfMkIface pqMkHooksShort true tsSend
        (env1 ((mkStShpW n0N, sendShW), prfIdealShpW n0N))
        (rawMkLift1 (mkSendLegSendHC S K_on K_ro opk))) = true := by
  refine checkShort_mapMk_short (mkSendLegSendHC S K_on K_ro opk) _ _ ?_
  cases opk
  all_goals krfl

theorem eval_mkSendSend_hon (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    checkHon1 (t := embedTy _) ((prfRespSendOutH S, mkStShpH nNext), prfIdealShpH nNext)
      (evalCompR pqPrfMkIface pqMkHooksHonest true tsSend
        (env1 ((mkStShpH n0N, sendShH), prfIdealShpH n0N))
        (rawMkLift1 (mkSendLegSendHC S K_on K_ro opk))) = true := by
  refine checkHon1_mapMk_hon (mkSendLegSendHC S K_on K_ro opk) _ _ _ ?_
  cases opk
  all_goals krfl

theorem eval_mkSendRecv_dom (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    checkWp1 ((prfRespOnOutW, mkStShpW nNext), prfIdealShpW nNext)
      2600000000 900000000 200000 0
      (evalCompR pqPrfMkIface pqMkHooksDom true (tsMkRecv opk)
        (env1 ((mkStShpW n0N, recvShW), prfIdealShpW n0N))
        (rawMkLift1 (mkSendLegRecvHC S K_on K_ro opk))) = true := by
  refine checkWp1_mapMk_dom (mkSendLegRecvHC S K_on K_ro opk) _ _ _ _ _ _ _ ?_
  cases opk <;> exact evalF_check_rw (eval_mkSendRecv_strip fMkQryDom S K_on K_ro _ _ _ _ _) (by krfl)

theorem eval_mkSendRecv_short32 (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    checkShort
      (evalCompR pqPrfMkIface pqMkHooksShort true (tsMkRecv opk)
        (env1 ((mkStShpW n0N, recvShLen32), prfIdealShpW n0N))
        (rawMkLift1 (mkSendLegRecvHC S K_on K_ro opk))) = true := by
  refine checkShort_mapMk_short (mkSendLegRecvHC S K_on K_ro opk) _ _ ?_
  cases opk <;> exact evalF_check_rw (eval_mkSendRecv_strip fMkQryShort S K_on K_ro _ _ _ _ _) (by krfl)

theorem eval_mkSendRecv_hon (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    checkHon1 (t := embedTy _) ((respRecvOutH S, mkStShpH nNext), prfIdealShpH nNext)
      (evalCompR pqPrfMkIface pqMkHooksHonest true (tsMkRecv opk)
        (env1 ((mkStShpH n0N, recvShH), prfIdealShpH n0N))
        (rawMkLift1 (mkSendLegRecvHC S K_on K_ro opk))) = true := by
  refine checkHon1_mapMk_hon (mkSendLegRecvHC S K_on K_ro opk) _ _ _ ?_
  cases opk <;> exact evalF_check_rw (eval_mkSendRecv_strip fMkQryHon S K_on K_ro _ _ _ _ _) (by krfl)

theorem eval_mkSendRecv_honSt (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    checkHon1 (t := embedTy _) ((RShp.join authRespAtomicTy prfRespOnOutW (respRecvOutH S), mkStShpH nNext), prfIdealShpH nNext)
      (evalCompR pqPrfMkIface pqMkHooksHonest true (tsMkRecv opk)
        (env1 ((mkStShpH n0N, recvShW), prfIdealShpH n0N))
        (rawMkLift1 (mkSendLegRecvHC S K_on K_ro opk))) = true := by
  refine checkHon1_mapMk_hon (mkSendLegRecvHC S K_on K_ro opk) _ _ _ ?_
  cases opk <;> exact evalF_check_rw (eval_mkSendRecv_strip fMkQryHon S K_on K_ro _ _ _ _ _) (by krfl)

theorem eval_mkSendRecv_shortKem (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    checkHon1 (t := embedTy _) ((respRecvShortKemOutH S, mkStShpH nNext), prfIdealShpH nNext)
      (evalCompR pqPrfMkIface pqMkHooksHonest true (tsMkRecv opk)
        (env1 ((mkStShpH n0N, recvShShortH), prfIdealShpH n0N))
        (rawMkLift1 (mkSendLegRecvHC S K_on K_ro opk))) = true := by
  refine checkHon1_mapMk_hon (mkSendLegRecvHC S K_on K_ro opk) _ _ _ ?_
  cases opk <;> exact evalF_check_rw (eval_mkSendRecv_strip fMkQryHon S K_on K_ro _ _ _ _ _) (by krfl)

theorem lits_finTrue (S : Setup) (K : ℕ) :
    compLitsLeBI pqPrfMkIface rfl 4096 (rawMkPrimLift1 (finalizeAuthM5ClosedKC true S K)) = true := by
  rw [rawMkPrimLift1, compLitsLeBI_embedPrim, rawPrimLift1, compLitsLeBI_mapComp_tlAuthPrim]
  krfl
theorem lits_slotSend (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    compLitsLeBI pqPrfMkIface rfl 4096 (rawMkPrimLift1 (m5SlotSendClosedHC S K_on K_ro opk)) = true := by
  rw [rawMkPrimLift1, compLitsLeBI_embedPrim, rawPrimLift1, compLitsLeBI_mapComp_tlAuthPrim]
  cases opk
  all_goals krfl
theorem lits_ckSendSend (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    compLitsLeBI pqAuthPrimIface rfl 4096 (rawPrimLift1 (ckSendLegSendHC S K_on K_ro opk)) = true := by
  rw [rawPrimLift1, compLitsLeBI_mapComp_tlAuthPrim]
  cases opk
  all_goals krfl
theorem lits_ckSendRecv (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    compLitsLeBI pqAuthPrimIface rfl 4096 (rawPrimLift1 (ckSendLegRecvHC S K_on K_ro opk)) = true := by
  rw [rawPrimLift1, compLitsLeBI_mapComp_tlAuthPrim]
  cases opk
  all_goals krfl
theorem lits_mkSendSend (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    compLitsLeBI pqPrfMkIface rfl 4096 (rawMkLift1 (mkSendLegSendHC S K_on K_ro opk)) = true :=
  (compLitsLeBI_mapComp_tlPrfMk 4096 _).trans (lits_mkSendSend_fast S K_on K_ro opk)
theorem lits_mkSendRecv (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    compLitsLeBI pqPrfMkIface rfl 4096 (rawMkLift1 (mkSendLegRecvHC S K_on K_ro opk)) = true :=
  (compLitsLeBI_mapComp_tlPrfMk 4096 _).trans (lits_mkSendRecv_fast S K_on K_ro opk)

theorem lits_ckSendInit (S : Setup) {N0 K : ℕ} (hK : K ≤ N0) :
    CompNatLitsOk pqAuthPrimIface N0 (AuthAtomicSmpOk N0) (rawPrimLift1 (ckSendInitDslK S K)) :=
  ⟨⟨(Nat.min_le_left _ _).trans hK, trivial⟩, ⟨⟨trivial, trivial⟩, compNatLitsOk_of_leBI _ rfl (Nat.zero_le N0) _ (by krfl)⟩⟩

theorem lits_mkSendInit (S : Setup) {N0 K : ℕ} (hK : K ≤ N0) :
    CompNatLitsOk pqPrfMkIface N0 (AuthAtomicSmpOk N0) (rawMkLift1 (mkSendInitDslK S K)) :=
  ⟨⟨(Nat.min_le_left _ _).trans hK, trivial⟩, ⟨⟨trivial, trivial⟩, compNatLitsOk_of_leBI _ rfl (Nat.zero_le N0) _ (by krfl)⟩⟩

theorem compLoopCaps_embedPrim {Γ t} (c : Comp pqAtomicOps pqAuthPrimIface Γ t) :
    compLoopCaps pqPrfMkIface (embedPrim msgKeyPrfOracle c) = compLoopCaps pqAuthPrimIface c := by
  induction c <;> simp [compLoopCaps, embedPrim, *]

theorem capsOk_o1_hm_hr (S : Setup) (F : AuthKindFuels) :
    F.K_on ≤ o1.eval F ∧ min F.K_on S.N_dh ≤ o1.eval F ∧ F.K_ro ≤ r1.eval F :=
  ⟨by simp [o1, FuelTag.eval], (Nat.min_le_left _ _).trans (by simp [o1, FuelTag.eval]),
   by simp [r1, FuelTag.eval]⟩

theorem capsOk_finTrue (S : Setup) (F : AuthKindFuels) :
    CapsOk F (compLoopCaps pqPrfMkIface (rawMkPrimLift1 (finalizeAuthM5ClosedKC true S F.K_on))) tsFin := by
  let m := min F.K_on S.N_dh
  rw [rawMkPrimLift1, compLoopCaps_embedPrim, rawPrimLift1, compLoopCaps_mapComp_tlAuthPrim,
    show legCompLoopCaps primI0 (finalizeAuthM5ClosedKC true S F.K_on) =
      [m, m, m, m, 4 * m, 4 * m, 4 * m, 4 * m, 4 * m, F.K_on, F.K_on, F.K_on, F.K_on, F.K_on, F.K_on, F.K_on] by krfl]
  have h1 : F.K_on ≤ o1.eval F := by simp [o1, FuelTag.eval]
  have hm : m ≤ o1.eval F := (Nat.min_le_left _ _).trans h1
  have hm4 : 4 * m ≤ o4.eval F := by have := Nat.min_le_left F.K_on S.N_dh; simp only [m, o4, FuelTag.eval]; omega
  exact ⟨hm, hm, hm, hm, hm4, hm4, hm4, hm4, hm4, h1, h1, h1, h1, h1, h1, h1, trivial⟩

private theorem capsOk_send18 (S : Setup) (F : AuthKindFuels) :
    CapsOk F (let m := min F.K_on S.N_dh
      [F.K_on, F.K_on, m, m, F.K_on, m, F.K_on, m, F.K_on, m, m, F.K_on, F.K_on, m, m, m, F.K_ro, F.K_ro]) tsSend := by
  obtain ⟨h1, hm, hr⟩ := capsOk_o1_hm_hr S F
  exact ⟨h1, h1, hm, hm, h1, hm, h1, hm, h1, hm, hm, h1, h1, hm, hm, hm, hr, hr, trivial⟩

theorem capsOk_slotSend (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    CapsOk F (compLoopCaps pqPrfMkIface (rawMkPrimLift1 (m5SlotSendClosedHC S F.K_on F.K_ro opk))) tsSend := by
  rw [rawMkPrimLift1, compLoopCaps_embedPrim, rawPrimLift1, compLoopCaps_mapComp_tlAuthPrim,
    show legCompLoopCaps primI0 (m5SlotSendClosedHC S F.K_on F.K_ro opk) =
      let m := min F.K_on S.N_dh
      [F.K_on, F.K_on, m, m, F.K_on, m, F.K_on, m, F.K_on, m, m, F.K_on, F.K_on, m, m, m, F.K_ro, F.K_ro] by
        cases opk <;> krfl]
  exact capsOk_send18 S F

theorem capsOk_ckSendSend (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    CapsOk F (compLoopCaps pqAuthPrimIface (rawPrimLift1 (ckSendLegSendHC S F.K_on F.K_ro opk))) tsSend ∧
    CapsOk F (compLoopCaps pqPrfMkIface (rawMkPrimLift1 (ckSendLegSendHC S F.K_on F.K_ro opk))) tsSend := by
  rw [rawMkPrimLift1, compLoopCaps_embedPrim, rawPrimLift1, compLoopCaps_mapComp_tlAuthPrim,
    show legCompLoopCaps primI0 (ckSendLegSendHC S F.K_on F.K_ro opk) =
      let m := min F.K_on S.N_dh
      [F.K_on, F.K_on, m, m, F.K_on, m, F.K_on, m, F.K_on, m, m, F.K_on, F.K_on, m, m, m, F.K_ro, F.K_ro] by
        cases opk <;> krfl]
  exact ⟨capsOk_send18 S F, capsOk_send18 S F⟩

theorem capsOk_ckSendRecv (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    CapsOk F (compLoopCaps pqAuthPrimIface (rawPrimLift1 (ckSendLegRecvHC S F.K_on F.K_ro opk))) (tsCkRecv opk) ∧
    CapsOk F (compLoopCaps pqPrfMkIface (rawMkPrimLift1 (ckSendLegRecvHC S F.K_on F.K_ro opk))) (tsCkRecv opk) := by
  obtain ⟨h1, hm, hr⟩ := capsOk_o1_hm_hr S F
  rw [rawMkPrimLift1, compLoopCaps_embedPrim, rawPrimLift1, compLoopCaps_mapComp_tlAuthPrim,
    show legCompLoopCaps primI0 (ckSendLegRecvHC S F.K_on F.K_ro opk) =
      let m := min F.K_on S.N_dh
      [F.K_on, m] ++ List.replicate (if opk then 5 else 4) F.K_on ++
        [m, m, F.K_ro, F.K_ro, F.K_on, F.K_on, m, m, m, m] by cases opk <;> krfl]
  have hC : CapsOk F (let m := min F.K_on S.N_dh
      [F.K_on, m] ++ List.replicate (if opk then 5 else 4) F.K_on ++
        [m, m, F.K_ro, F.K_ro, F.K_on, F.K_on, m, m, m, m]) (tsCkRecv opk) := by
    cases opk
    · exact ⟨h1, hm, h1, h1, h1, h1, hm, hm, hr, hr, h1, h1, hm, hm, hm, hm, trivial⟩
    · exact ⟨h1, hm, h1, h1, h1, h1, h1, hm, hm, hr, hr, h1, h1, hm, hm, hm, hm, trivial⟩
  exact ⟨hC, hC⟩

theorem capsOk_mkSendSend (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    CapsOk F (compLoopCaps pqPrfMkIface (rawMkLift1 (mkSendLegSendHC S F.K_on F.K_ro opk))) tsSend := by
  have hCaps : legCompLoopCaps mkI0 (mkSendLegSendHC S F.K_on F.K_ro opk) =
      let m := min F.K_on S.N_dh
      [F.K_on, F.K_on, m, m, F.K_on, m, F.K_on, m, F.K_on, m, m, F.K_on, F.K_on, m, m, m, F.K_ro, F.K_ro] := by
    unfold legCompLoopCaps mkSendLegSendHC finishPreparedSendMkChalHC sampleMkSendChalKC
    refine caps_letV_id (fun _ => rfl) <| caps_letV_id (fun _ => rfl) <| caps_letV_id (fun _ => rfl) <|
      caps_letV_id (fun _ => rfl) <| caps_letV_id (fun _ => rfl) <| caps_letV_id (fun _ => rfl) <|
      caps_letV_id (fun _ => rfl) <| caps_letV_id (fun _ => rfl) <| caps_letV_id (fun _ => rfl) <|
      caps_letV_id (fun _ => rfl) <| caps_letV_id (fun _ => rfl) <|
      caps_ite_id (fun _ => by cases opk <;> rfl)
        (caps_bind
          (caps_caseOpt_id (fun _ => rfl)
            (caps_letV_id (fun _ => rfl) <| caps_letV_id (fun _ => rfl) <|
              caps_bind
                (caps_letV_id (fun _ => rfl) <| caps_letV_id (fun _ => rfl) <|
                 caps_letV_id (fun _ => rfl) <| caps_letV_id (fun _ => rfl) <|
                 caps_letV_id (fun _ => rfl) <| caps_letV_id (fun _ => rfl) <|
                 caps_letV_id (fun _ => rfl) <| caps_letV_id (fun _ => rfl) <|
                 caps_bind
                   (caps_caseOpt_id (fun _ => rfl)
                     (caps_letV_id (fun _ => rfl) <| caps_letV_id (fun _ => rfl) <| caps_letV_id (fun _ => rfl) <|
                      caps_bind
                        (caps_letV_id (fun _ => rfl) <|
                          caps_bind (caps_bind (caps_letV_id (fun _ => rfl) rfl) ((compLoopCapsPqAcc_liftPrim _ _).trans rfl))
                            ((compLoopCapsPqAcc_liftPrim _ _).trans rfl))
                        (caps_ite_id (fun _ => rfl) ((compLoopCapsPqAcc_liftPrim _ _).trans rfl)
                          (caps_ite_id (fun _ => rfl)
                            (caps_ite_id (fun _ => rfl) ((compLoopCapsPqAcc_liftPrim _ _).trans rfl) rfl) rfl)))
                     rfl)
                   ((compLoopCapsPqAcc_liftPrim _ _).trans rfl))
                ((compLoopCapsPqAcc_liftPrim _ _).trans rfl))
            rfl)
          ((compLoopCapsPqAcc_liftPrim _ _).trans (by cases opk <;> krfl)))
        rfl
  rw [rawMkLift1, compLoopCaps_mapComp_tlPrfMk, hCaps]
  exact capsOk_send18 S F

theorem capsOk_mkSendRecv (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    CapsOk F (compLoopCaps pqPrfMkIface (rawMkLift1 (mkSendLegRecvHC S F.K_on F.K_ro opk))) (tsMkRecv opk) := by
  obtain ⟨h1, hm, hr⟩ := capsOk_o1_hm_hr S F
  let m := min F.K_on S.N_dh
  have hCaps : legCompLoopCaps mkI0 (mkSendLegRecvHC S F.K_on F.K_ro opk) =
      [F.K_on, m] ++ List.replicate (if opk then 5 else 4) F.K_on ++
        [m, m, F.K_ro, F.K_ro, F.K_on, F.K_on, F.K_on, F.K_ro, F.K_ro, F.K_on, F.K_on, m, m, m, m] := by
    let tailFin := [F.K_on, m, m, m, m]
    let tailG37 := [F.K_ro, F.K_ro, F.K_on, F.K_on, m, m, m, m]
    let tailTypeA := [F.K_on, F.K_on, F.K_ro, F.K_ro, F.K_on, F.K_on, m, m, m, m]
    let tailSched := [F.K_ro, F.K_ro, F.K_on, F.K_on, F.K_on, F.K_ro, F.K_ro, F.K_on, F.K_on, m, m, m, m]
    unfold legCompLoopCaps mkSendLegRecvHC evalRecvScheduleMkChalKC
    refine caps_letV_id (fun _ => rfl) <| caps_letV_id (fun _ => rfl) <| caps_letV_id (fun _ => rfl) <|
      caps_letV_id (fun _ => rfl) <| caps_letV_id (fun _ => rfl) <| caps_letV_id (fun _ => rfl) <|
      caps_letV_id (fun _ => rfl) <| caps_letV_id (fun _ => rfl) <|
      caps_bind (l1 := tailSched)
        (caps_caseOpt_id (l1 := tailSched) (l2 := tailSched) (fun _ => rfl)
          (caps_bind (l1 := tailFin) (l2 := tailSched)
            (caps_letV_id (fun _ => rfl) <|
              caps_bind (l1 := []) (l2 := tailFin) rfl ((compLoopCapsPqAcc_liftPrim _ _).trans (by krfl)))
            (caps_letV_id (fun _ => rfl) <|
              caps_caseOpt_id (l1 := tailTypeA) (l2 := tailSched) (fun _ => rfl)
                (caps_ite_id (l1 := tailG37) (l2 := tailTypeA) (fun _ => rfl)
                  ((compLoopCapsPqAcc_liftPrim _ _).trans (by krfl))
                  (by krfl))
                ((compLoopCapsPqAcc_liftPrim _ _).trans (by krfl))))
          rfl)
        ((compLoopCapsPqAcc_liftPrim _ _).trans (by cases opk <;> krfl))
  rw [rawMkLift1, compLoopCaps_mapComp_tlPrfMk, hCaps]
  cases opk
  · exact ⟨h1, hm, h1, h1, h1, h1, hm, hm, hr, hr, h1, h1, h1, hr, hr, h1, h1, hm, hm, hm, hm, trivial⟩
  · exact ⟨h1, hm, h1, h1, h1, h1, h1, hm, hm, hr, hr, h1, h1, h1, hr, hr, h1, h1, hm, hm, hm, hm, trivial⟩

private theorem authPTagInRangeB_of_inRange (g : AuthPTag) (h : AuthPTagInRange tightWidths g) :
    authPTagInRangeB tightWidths g = true := by
  rcases g with g | g
  · cases g
    all_goals simp_all [authPTagInRangeB, AuthPTagInRange]
  · cases g
    all_goals simp_all [authPTagInRangeB, AuthPTagInRange]

/-- Transfers `RedQueriesIn (AuthPTagInRange tightWidths)` into `compQPred (authPTagInRangeB tightWidths)`
across the clamped `init`, `handle`, and `finish` phases of a `ck` reduction. -/
theorem ck_inRange_all_of {S : Setup}
    {R : CostedReduction pqAtomicOps pqAuthPrimIface (authSpec S) (authCodec S)
      (.prod (PB 32) (PB 32)) .unit .bool .bool}
    (h : RedQueriesIn (AuthPTagInRange tightWidths) R) :
    compQPred (authPTagInRangeB tightWidths) (clampPhase1 R.init) = true ∧
    compQPred (authPTagInRangeB tightWidths) R.handle = true ∧
    compQPred (authPTagInRangeB tightWidths) R.finish = true :=
  ⟨compQPred_of_queriesIn authPTagInRangeB_of_inRange _ (redQueriesIn_clampIn1 _ _ h).init,
    compQPred_of_queriesIn authPTagInRangeB_of_inRange _ h.handle,
    compQPred_of_queriesIn authPTagInRangeB_of_inRange _ h.finish⟩

/-- Transfers `RedQueriesIn (PrfMkTagInRange tightWidths)` into `compQPred (prfMkTagInRangeB tightWidths)`
across the `init`, `handle`, and `finish` phases of an `mk` reduction. -/
theorem mk_inRange_all_of {S : Setup}
    {R : CostedReduction pqAtomicOps pqPrfMkIface (authSpec S) (authCodec S) .unit .unit .bool .bool}
    (h : RedQueriesIn (PrfMkTagInRange tightWidths) R) :
    compQPred (prfMkTagInRangeB tightWidths) R.init = true ∧
    compQPred (prfMkTagInRangeB tightWidths) R.handle = true ∧
    compQPred (prfMkTagInRangeB tightWidths) R.finish = true := by
  have hp : ∀ g, PrfMkTagInRange tightWidths g → prfMkTagInRangeB tightWidths g = true := by
    intro g hg
    rcases g with t | _
    · exact authPTagInRangeB_of_inRange t hg
    · rfl
  exact ⟨compQPred_of_queriesIn hp _ h.init,
    compQPred_of_queriesIn hp _ h.handle,
    compQPred_of_queriesIn hp _ h.finish⟩

theorem ckSend_inRange_all (S : Setup) (b : QueryBudget) :
    compQPred (authPTagInRangeB tightWidths) (clampPhase1 (prfCkSend1KeyKindProgH S b).init) = true ∧
    compQPred (authPTagInRangeB tightWidths) (prfCkSend1KeyKindProgH S b).handle = true ∧
    compQPred (authPTagInRangeB tightWidths) (prfCkSend1KeyKindProgH S b).finish = true :=
  ck_inRange_all_of (ckSendH_inRange S b)

theorem mkSend_inRange_all (S : Setup) (b : QueryBudget) :
    compQPred (prfMkTagInRangeB tightWidths) (prfMkSend1KeyKindProgH S b).init = true ∧
    compQPred (prfMkTagInRangeB tightWidths) (prfMkSend1KeyKindProgH S b).handle = true ∧
    compQPred (prfMkTagInRangeB tightWidths) (prfMkSend1KeyKindProgH S b).finish = true :=
  mk_inRange_all_of (mkSendH_inRange S b)

end PrfShapeKrflCerts

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfCoreStatic
