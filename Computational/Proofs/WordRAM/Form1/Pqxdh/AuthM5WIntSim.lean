/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WBase -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaIntBase -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntExactX -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntHonest -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkIntRes -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseHCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntHCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapHCost
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.Touched.NativePhase
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthC3aRes
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfCore
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntSim
import Computational.Proofs.WordRAM.Native.PqPhaseCodec
import Computational.Proofs.WordRAM.Native.PqPhaseCodecAt
import Computational.Proofs.WordRAM.Native.PqPhaseLaySer

/-!
# Closed Audit-M5 `Auth.int` Simulation, Domain, Chain-Halting, & Honest-Response Exports (`AuthM5WIntSim`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).
Connects `AuthM5WCpaIntBase`, `AuthM5WIntExactX` (`auHmM5DynReach`), and `AuthM5WIntHonest`
(`auHmM5HonestReach`) to export with **zero residual hypotheses**:
1. `auIntM5_kernel_closed` (`KernelSim1` for `authM5IntRed`);
2. `auIntM5_dom_hmDomShort_closed` (`CanonDom1` for `AuthHmDomShort (2 ^ 17) ...`);
3. `auIntM5_dom_shortDom_closed` (`CanonDom1` for conjoined `ShortAnsAt ∧ nativeAnsAG` and `AuHmShortDom`);
4. `auIntM5_chain_halts_closed` (`RAMHandleChainHaltsByKind`);
5. `auIntM5_honestResp_closed` (`RAMHandleChainHonestResp`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntSim

open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec GameWireCodec OracleRAMTransducer RAMCfg
  RAMMacros RAMProgram RAMSnapshot ShortAnsAt evalRAMPhase ramRunPhase runnerIOK stepFuel)
open _root_.ReductionDsl (Comp CostedReduction Env Expr GameCodec Iface Ops PB Sig Ty Var
  pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthAdversary AuthQuery BoundedAdv QueryBudget Setup authSpec
  prfHmacSpec primSpec)
open _root_.SignalPqxdh.Costed (AuthPTag authCodec authQT authRT pqPrfHmacIface)
open _root_.SignalPqxdh.LegacyCosted (pqPrimIface pqSig pqxdhOps)
open _root_.SignalPqxdh.Security (authKindCounts authQueryKind stepCostBudgetRAM
  stepCostBudgetSplitRAM)
open _root_.SignalPqxdh.Security.RAM (authGame authWireMin intWire)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (Ext PT bindV caseOptV caseSumV letV
  liftPrimComp primW primWS queries_letC hkdfRoC rootRoC)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac (encPostC hmEncPreC hmEncPreIdC
  hmForgeC hmForgeIdC hmKeyIdC)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiPrfHmac compRename compRename_queries embedTy
  mapComp_queries_le one_le_hmacPrfOracle_qCost one_le_pqAuthChalIface_qCost tlPrfHmac)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  authQueryAtomicTy authRecvQAtomicTy authSendQAtomicTy dispatchAuthQ)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase
  (dispatchAuthQ_queries_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shadowArmC
  shadowBindC shadowInitC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapHCost
  (shadowArmC_queries shadowBindC_queries shadowInitC_queries)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (roM5ShadowArmC
  roRootM5ShadowArmC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseCost
  (evalCorruptedTailKC_prim_le evalIdealRootCacheKC_prim_eq finishAuthM5RecvKC_prim_le
   liftM5Comp1_queries_le liftM5PrimChal1_queries_le liftPrimComp_queries m5CorruptB_prim_eq
   m5GenOpkB_prim_le m5GenSpkB_prim_le m5InitPrin1KeyB_prim_le m5RegisterB_prim_le
   roM5ShadowArmC_queries_zero roRootM5ShadowArmC_queries_zero syncM5ShadowRespC_queries_zero)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH (shA)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseHCost
  (finishAuthM5SendNoPHC_prim_le finishNonIdealSendHC_prim_le finishUnifSendHC_prim_le
   prepareAuthM5RecvHC_prim_le prepareAuthM5SendHC_prim_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt (addNonB2IfSBAtomicE
  m5IntARecvSchedC m5IntBRecvPreC m5IntBRecvSchedC m5IntBTagChalC m5IntBaseArmC m5IntInitLegC
  m5IntSCheckDecC m5IntSRecvSchedC prfHmacM5InitC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntH (intShadowStHTy
  m5IntASendTailHC m5IntBSendTailHC m5IntRecvArmHC m5IntRecvHC m5IntSSendTailHC m5IntSendArmHC
  m5IntSendHC prfHmacM5HandleHC prfHmacM5InitHC prfHmacM5_1KeyKindProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntHCost
  (prfHmacM5_1KeyKindProgH_totalCost_le_stepCostBudget)
open Computational.Proofs.WordRAM.Compile.CompileRed (compilePhase phaseFuel)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries GuardedQueriesWithin
  compQFit wireEval_queriesWithin)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compLen compReq)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW gsupp numRegs wireEval
  wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (InOK LayoutOK regLen)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn queries_reSampC reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (DispatchesToS costAtS
  costAtS_eq_of_dispatchesToS costAtS_le_cost)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthC3aRes (queries_unit_le_cost)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfCore (M5PrfCoreInst
  advGameBounded_to_kindBounds canonDom1_of_eq_reSampR m5PrfDelta0 m5PrfDelta1 m5PrfDeltaInit pos64)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaIntBase (authM5IntKs authM5IntRed
  authM5IntRed_of_ge64 authM5IntSplitNums authM5IntSplitNums_eq authM5IntTrans authM5IntXF
  canonAuIntM5G_redGenOK1HT canonAuIntM5NatRC canonAuIntM5R canonAuIntM5_costAtS_on_le
  canonAuIntM5_hp_le_hm intM5H_phases_le prfHmacM5_1KeyKindProgH_splitCert)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntDynCaps (m5IntHandle_noDhSecrets)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntDynGlue (AuHmM5DynReach AuHmM5DynReachG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntExactX (auHmM5DynReach auHmM5DynReachG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntHonest (AuHmM5HonestReach
  AuHmM5HonestReachG auHmM5HonestReach)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkIntRes (auHm_shortAnsAt_to_nativeAnsAG
  evalRAMPhase_honest_of_phaseOKG_short_wireIso guardedQueriesWithin_mono
  guardedQueriesWithin_of_queries_zero intAnsHonest_shortAnsAt
  ramPhaseHaltsAt_of_phaseOKG_short_wireIso ramPhaseHaltsAt_of_phaseOKG_short_wireIso_out
  unitInHonest_int_fit)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (CanonWidths canonAuthPTagQuery
  canonPrfHmacC canonPrfHmacC_queries canonPrfHmacR mapQueryComp pqPrfHmacWireSecW tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (AuthHmDomShort CanonDom1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (KernelSim1 pqBaseSampFn pqBaseSampFn_deq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (phaseOKG_q_where_halts_queries
  shortAnsAt_wireIso_iff)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHoles (armGood)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthArmLeaves (auHmJ auHmWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthChalLeaf (authAdv_kind_bounds
  compReq_pqECNatPrfHmacG_eq isGameKind0B isGameKindNonzeroB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntDynCaps (hmWorstAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntSim (AuHmShortDom AuIntSide auHmAns
  auHmAns_gsuppFiniteAll auHmShortAns auHmShortDom_of_not_var auHm_compXB_exactX
  authGame_kind_Zero_or_One authHmDomShort_of_not_var authQLay_ndesSlopeTD_le
  boolLay_ndesSlopeTD_le compQFit_mono_ans_dom gsupp_mono_ans inOK_pqCanonHB_of_len_le isVarHmTag
  unitLay_ndesSlopeTD_le wireRedR_queriesWithin_reach2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (ArmSplitNums authNIO_ge_n
  costAtS_reSampC pqCanonKindList)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec (canonSpace)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (pqCanonQFix pqCanonQKind)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (pqCanon1Hp pqCanonDelta pqCanonFB
  pqCanonHB pqCanonHm pqCanonLayoutOK pqCanonTSMax q_total_le_two_pow_192_of_ramWidthOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auPrfHmacCapG isVarAuthPTag
  nativeAnsAG pqECNatPrfHmacG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach (gsupp_reSampC_eq_of_deq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded IntAnsHonest
  RAMHandleChainHaltsByKind RAMHandleChainHonestResp RAMHandleLoopHonestResp RAMPhaseHaltsAt
  UnboundedAuthSide UnitInHonest authNIO isGameKind isQueryBoundP_mono_pred pqChalAnsBudget
  supportHonest)
open Computational.Proofs.WordRAM.Native.DesSlope (ndesSlopeTD)
open Computational.Proofs.WordRAM.Native.Layout (LayOK)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (bool_layOK pqPrfHmacAnsBridge)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (authRSer_tS_le boolSer_tS_le layW_authQ
  layW_bool layW_unit natFinishPC natHandlePC unitSer_tS_le)
open Computational.Proofs.WordRAM.Native.PqPhaseCodecAt (NatInv2Kind hp2Kind hp2Kind_step_nonzero
  hp2Kind_step_zero hp2Kind_zero natDesSerOK_finishVR_at)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsAuth authGame_decR_encode
  authQLay authQLay_noList authQ_layEnc authQ_layOK authQ_valFitsW_of_fits authRSer authRSer_bits
  authRSer_worstCase_ansCap23_le boolLay boolSer bool_layEnc unitLay unitSer unit_layEnc)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)

/-! ## §1. Static Cost, Fuel, Layout, `compNoVarTag`, & Per-Phase Query Bounds -/

section StaticHelpers

private def compNoVarTag {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface S₁ T₁} (isVar : I₁.Tag → Bool) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁}, Comp O₁ I₁ Γ t → Bool
  | _, _, .ret _ | _, _, .sample _ _ => true
  | _, _, .query g _ => !isVar g
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
    compNoVarTag isVar c && compNoVarTag isVar k
  | _, _, .iter _ _ c | _, _, .findM _ _ c | _, _, .anyM _ _ c
  | _, _, .mapM _ _ c | _, _, .consumeFirstM _ _ c _ | _, _, .foldM _ _ _ c =>
    compNoVarTag isVar c

private theorem compQFit_of_compNoVarTag {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface S₁ T₁} (A : AnsPred I₁) (Q : ∀ g : I₁.Tag, (I₁.dom g).denote → Prop)
    (isVar : I₁.Tag → Bool) (hQ : ∀ g x, isVar g = false → Q g x) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) (ρ : Env Γ),
      compNoVarTag isVar c = true → compQFit A Q c ρ
  | _, _, .ret _, _, _ | _, _, .sample _ _, _, _ => trivial
  | _, _, .query g e, ρ, h => hQ g (e.eval ρ) (by simpa [compNoVarTag] using h)
  | _, _, .bind c k, ρ, h => by
    simp only [compNoVarTag, Bool.and_eq_true] at h
    exact ⟨compQFit_of_compNoVarTag A Q isVar hQ c ρ h.1,
      fun x _ => compQFit_of_compNoVarTag A Q isVar hQ k (.cons x ρ) h.2⟩
  | _, _, .ite _ c d, ρ, h => by
    simp only [compNoVarTag, Bool.and_eq_true] at h; dsimp only [compQFit]
    split_ifs <;>
      [exact compQFit_of_compNoVarTag A Q isVar hQ c ρ h.1;
       exact compQFit_of_compNoVarTag A Q isVar hQ d ρ h.2]
  | _, _, .caseOpt e n s, ρ, h => by
    simp only [compNoVarTag, Bool.and_eq_true] at h; dsimp only [compQFit]
    cases e.eval ρ <;>
      [exact compQFit_of_compNoVarTag A Q isVar hQ n ρ h.1;
       exact compQFit_of_compNoVarTag A Q isVar hQ s _ h.2]
  | _, _, .caseSum e l r, ρ, h => by
    simp only [compNoVarTag, Bool.and_eq_true] at h; dsimp only [compQFit]
    cases e.eval ρ <;>
      [exact compQFit_of_compNoVarTag A Q isVar hQ l _ h.1;
       exact compQFit_of_compNoVarTag A Q isVar hQ r _ h.2]
  | _, _, .iter _ _ body, ρ, h => fun _ _ a _ =>
    compQFit_of_compNoVarTag A Q isVar hQ body (.cons a ρ) h
  | _, _, .findM _ _ p, ρ, h | _, _, .anyM _ _ p, ρ, h
  | _, _, .mapM _ _ p, ρ, h | _, _, .consumeFirstM _ _ p _, ρ, h => fun x _ =>
    compQFit_of_compNoVarTag A Q isVar hQ p (.cons x ρ) h
  | _, _, .foldM _ _ _ f, ρ, h => fun _ _ x _ acc _ =>
    compQFit_of_compNoVarTag A Q isVar hQ f (.cons x (.cons acc ρ)) h

private theorem compNoVarTag_reSampC {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface pqAtomicSig T₁} (f : SampFn I₁) (isVar : I₁.Tag → Bool)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I₁ Γ t) :
    compNoVarTag (I₁ := reSampI I₁ f) isVar (reSampC f c) = compNoVarTag isVar c := by
  induction c with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    simp only [reSampC, compNoVarTag, ih1, ih2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
    simp only [reSampC, compNoVarTag, ih]

private theorem compNoVarTag_compRename {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface pqAtomicSig T₁} (isVar : I₁.Tag → Bool)
    {Γ Δ : List (Ty pqAtomicSig)} (ren : ∀ {a}, Var Γ a → Var Δ a)
    {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I₁ Γ t) :
    compNoVarTag isVar (compRename ren c) = compNoVarTag isVar c := by
  induction c generalizing Δ with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    simp only [compRename, compNoVarTag, ih1, ih2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
    simp only [compRename, compNoVarTag, ih]

private theorem compNoVarTag_false {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type}
    {T₁ : OracleSpec ι₁} {I₁ : Iface S₁ T₁}
    {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) :
    compNoVarTag (fun _ => false) c = true := by
  induction c with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    simp only [compNoVarTag, ih1, ih2, Bool.and_self]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih

private theorem compNoVarTag_mapQueryComp {ι₁ : Type}
    {T₁ : OracleSpec ι₁} {I₁ : Iface pqAtomicSig T₁} (isVar : I₁.Tag → Bool)
    (fQ : ∀ {Γ} (g : I₁.Tag), Expr pqAtomicOps Γ (I₁.dom g) → Comp pqAtomicOps I₁ Γ (I₁.cod g))
    (hfQ : ∀ {Γ} (g : I₁.Tag) (e : Expr pqAtomicOps Γ (I₁.dom g)),
      isVar g = false → compNoVarTag isVar (fQ g e) = true)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I₁ Γ t) :
    compNoVarTag isVar c = true → compNoVarTag isVar (mapQueryComp fQ c) = true := by
  induction c with
  | ret _ | sample _ _ => intro _; rfl
  | query g e =>
    intro h; simp only [compNoVarTag, Bool.not_eq_true'] at h; exact hfQ g e h
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    intro h; simp only [compNoVarTag, Bool.and_eq_true] at h
    simp only [mapQueryComp, compNoVarTag, ih1 h.1, ih2 h.2, Bool.and_self]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => intro h; exact ih h

private theorem canonAuthPTagQuery_noVar (W : CanonWidths) {Γ : List (Ty pqAtomicSig)}
    (t : AuthPTag) (e : Expr pqAtomicOps Γ t.dom) (ht : isVarAuthPTag t = false) :
    compNoVarTag isVarHmTag
      (canonAuthPTagQuery W (fun t' e' => Comp.query (I := pqPrfHmacIface) (.inl t') e') t e) =
      true := by
  rcases t with t0 | t0
  · cases t0 <;> rfl
  · cases t0 with
    | spqrInitSend _ _ | spqrInitRecv _ _ | aeadEnc _ _ _ | aeadDec _ _ _ => cases ht
    | _ => rfl

private theorem compNoVarTag_canonHmReSamp {w : ℕ} (hw0 : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrfHmacIface Γ t) (hc : compNoVarTag isVarHmTag c = true) :
    compNoVarTag (I₁ := auHmJ w hw0) isVarHmTag
      (reSampC (pqBaseSampFn w hw0) (canonPrfHmacC tightWidths c)) = true := by
  rw [compNoVarTag_reSampC]
  refine compNoVarTag_mapQueryComp isVarHmTag _ (fun g e hg => ?_) c hc
  rcases g with t0 | _
  · exact canonAuthPTagQuery_noVar tightWidths t0 e hg
  · rfl

private theorem compQFit_caseSum_inl {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface S₁ T₁} {A : AnsPred I₁} {Q : ∀ g : I₁.Tag, (I₁.dom g).denote → Prop}
    {Γ : List (Ty S₁)} {a b t : Ty S₁} {e : Expr O₁ Γ (.sum a b)}
    {l : Comp O₁ I₁ (a :: Γ) t} {r : Comp O₁ I₁ (b :: Γ) t} {ρ : Env Γ} {x : a.denote}
    (he : e.eval ρ = .inl x) (hl : compQFit A Q l (.cons x ρ)) :
    compQFit A Q (.caseSum e l r) ρ := by
  dsimp only [compQFit]; rw [he]; exact hl

private theorem compQFit_caseSum_inr {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface S₁ T₁} {A : AnsPred I₁} {Q : ∀ g : I₁.Tag, (I₁.dom g).denote → Prop}
    {Γ : List (Ty S₁)} {a b t : Ty S₁} {e : Expr O₁ Γ (.sum a b)}
    {l : Comp O₁ I₁ (a :: Γ) t} {r : Comp O₁ I₁ (b :: Γ) t} {ρ : Env Γ} {y : b.denote}
    (he : e.eval ρ = .inr y) (hr : compQFit A Q r (.cons y ρ)) :
    compQFit A Q (.caseSum e l r) ρ := by
  dsimp only [compQFit]; rw [he]; exact hr

private theorem canonAuIntM5R_init_compQFit_of (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w)
    (A : AnsPred (auHmJ w hw0))
    (Q_dom : ∀ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote → Prop)
    (hQ : ∀ g x, isVarHmTag g = false → Q_dom g x) (ρ : Env [.unit]) :
    compQFit A Q_dom (canonAuIntM5R S b w hw0).init ρ :=
  compQFit_of_compNoVarTag A Q_dom isVarHmTag hQ _ ρ
    (compNoVarTag_canonHmReSamp hw0 _ (by as_aux_lemma => kernel_rfl))

private theorem canonAuIntM5R_finish_compQFit_of (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w)
    (A : AnsPred (auHmJ w hw0))
    (Q_dom : ∀ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote → Prop)
    (hQ : ∀ g x, isVarHmTag g = false → Q_dom g x)
    (ρ : Env [(canonAuIntM5R S b w hw0).σ, .bool]) :
    compQFit A Q_dom (canonAuIntM5R S b w hw0).finish ρ :=
  compQFit_of_compNoVarTag A Q_dom isVarHmTag hQ _ ρ
    (compNoVarTag_canonHmReSamp hw0 _ (by as_aux_lemma => kernel_rfl))

private theorem canonAuIntM5R_handle_kind1_compQFit_of (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w)
    (A : AnsPred (auHmJ w hw0))
    (Q_dom : ∀ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote → Prop)
    (hQ : ∀ g x, isVarHmTag g = false → Q_dom g x)
    (s : (canonAuIntM5R S b w hw0).σ.denote) (t : AuthQuery S) (hk : (authGame S).kind t ≠ 0) :
    compQFit A Q_dom (canonAuIntM5R S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) := by
  let F := AuthKindFuels.ofBudget S b
  have hRo : ∀ (a0 a1 : Comp pqAtomicOps pqPrfHmacIface [.nat, intShadowStHTy, (authCodec S).Q] (.prod (authCodec S).R intShadowStHTy))
      (a2 : Comp pqAtomicOps pqPrfHmacIface [.prod .nat .nat, intShadowStHTy, (authCodec S).Q] (.prod (authCodec S).R intShadowStHTy))
      (a3 : Comp pqAtomicOps pqPrfHmacIface [.prod .nat (.prod .nat .nat), intShadowStHTy, (authCodec S).Q] (.prod (authCodec S).R intShadowStHTy))
      (a4 a5 : Comp pqAtomicOps pqPrfHmacIface [authSendQAtomicTy, intShadowStHTy, (authCodec S).Q] (.prod (authCodec S).R intShadowStHTy))
      (a6 a7 : Comp pqAtomicOps pqPrfHmacIface [authRecvQAtomicTy, intShadowStHTy, (authCodec S).Q] (.prod (authCodec S).R intShadowStHTy))
      (a8 : Comp pqAtomicOps pqPrfHmacIface [ReductionDsl.PB 192, intShadowStHTy, (authCodec S).Q] (.prod (authCodec S).R intShadowStHTy))
      (a9 : Comp pqAtomicOps pqPrfHmacIface [.prod (ReductionDsl.PB 32) (ReductionDsl.PB 32), intShadowStHTy, (authCodec S).Q] (.prod (authCodec S).R intShadowStHTy))
      (a10 : Comp pqAtomicOps pqPrfHmacIface [.unit, intShadowStHTy, (authCodec S).Q] (.prod (authCodec S).R intShadowStHTy))
      (a11 : Comp pqAtomicOps pqPrfHmacIface [ReductionDsl.PB 32, intShadowStHTy, (authCodec S).Q] (.prod (authCodec S).R intShadowStHTy)),
      compNoVarTag isVarHmTag a8 = true → compNoVarTag isVarHmTag a9 = true →
      compQFit A Q_dom
        (reSampC (pqBaseSampFn w hw0) (canonPrfHmacC tightWidths
          (dispatchAuthQ (.var (.succ .zero)) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11)))
        (.cons s (.cons ((authCodec S).qenc t) .nil)) := by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 h8 h9
    cases t with
    | roQuery sec =>
      refine compQFit_caseSum_inr rfl <| compQFit_caseSum_inr rfl <|
        compQFit_caseSum_inr rfl <| compQFit_caseSum_inr rfl <|
        compQFit_caseSum_inr rfl <| compQFit_caseSum_inr rfl <|
        compQFit_caseSum_inr rfl <| compQFit_caseSum_inr rfl <|
        compQFit_caseSum_inl rfl ?_
      exact compQFit_of_compNoVarTag A Q_dom (isVarHmTag : (auHmJ w hw0).Tag → Bool) hQ _ _
        (compNoVarTag_canonHmReSamp hw0 _ ((compNoVarTag_compRename isVarHmTag _ _).trans h8))
    | roRootQuery rk dh =>
      refine compQFit_caseSum_inr rfl <| compQFit_caseSum_inr rfl <|
        compQFit_caseSum_inr rfl <| compQFit_caseSum_inr rfl <|
        compQFit_caseSum_inr rfl <| compQFit_caseSum_inr rfl <|
        compQFit_caseSum_inr rfl <| compQFit_caseSum_inr rfl <|
        compQFit_caseSum_inr rfl <| compQFit_caseSum_inl rfl ?_
      exact compQFit_of_compNoVarTag A Q_dom (isVarHmTag : (auHmJ w hw0).Tag → Bool) hQ _ _
        (compNoVarTag_canonHmReSamp hw0 _ ((compNoVarTag_compRename isVarHmTag _ _).trans h9))
    | _ => exact absurd rfl hk
  change compQFit A Q_dom
    (reSampC (pqBaseSampFn w hw0) (canonPrfHmacC tightWidths (prfHmacM5HandleHC S F)))
    (.cons s (.cons ((authCodec S).qenc t) .nil))
  dsimp only [prfHmacM5HandleHC]
  exact hRo _ _ _ _ _ _ _ _ _ _ _ _ (by as_aux_lemma => kernel_rfl) (by as_aux_lemma => kernel_rfl)

private theorem canonPrfHmacC_of_noQuery {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrfHmacIface Γ t) (hq : compNoVarTag (fun _ => true) c = true) :
    canonPrfHmacC tightWidths c = c := by
  induction c with
  | ret _ | sample _ _ => rfl
  | query _ _ => cases hq
  | bind _ _ ih1 ih2 =>
    simp only [compNoVarTag, Bool.and_eq_true] at hq
    exact congrArg₂ Comp.bind (ih1 hq.1) (ih2 hq.2)
  | ite _ _ _ ih1 ih2 =>
    simp only [compNoVarTag, Bool.and_eq_true] at hq
    exact congrArg₂ (Comp.ite _) (ih1 hq.1) (ih2 hq.2)
  | caseOpt _ _ _ ih1 ih2 =>
    simp only [compNoVarTag, Bool.and_eq_true] at hq
    exact congrArg₂ (Comp.caseOpt _) (ih1 hq.1) (ih2 hq.2)
  | caseSum _ _ _ ih1 ih2 =>
    simp only [compNoVarTag, Bool.and_eq_true] at hq
    exact congrArg₂ (Comp.caseSum _) (ih1 hq.1) (ih2 hq.2)
  | iter _ _ _ ih => exact congrArg (Comp.iter _ _) (ih hq)
  | findM _ _ _ ih => exact congrArg (Comp.findM _ _) (ih hq)
  | anyM _ _ _ ih => exact congrArg (Comp.anyM _ _) (ih hq)
  | mapM _ _ _ ih => exact congrArg (Comp.mapM _ _) (ih hq)
  | consumeFirstM _ _ _ _ ih => exact congrArg (fun q => Comp.consumeFirstM _ _ q _) (ih hq)
  | foldM _ _ _ _ ih => exact congrArg (Comp.foldM _ _ _) (ih hq)

/-- Exact `1×` `35 * costAtS ≤ 35 * cOff` bound on offline (`authQueryKind t = 1`) queries. -/
private theorem canonAuIntM5_costAtS_off_le (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w)
    (st : (canonAuIntM5R S b w hw0).σ.denote) (t : AuthQuery S) (h1 : authQueryKind t = 1) :
    35 * costAtS (canonAuIntM5R S b w hw0).handle (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤
      35 * (authM5IntSplitNums S b).cOff := by
  let F := AuthKindFuels.ofBudget S b
  let ρ : Env [(prfHmacM5_1KeyKindProgH S b).σ, (authCodec S).Q] :=
    .cons st (.cons ((authCodec S).qenc t) .nil)
  have hCert := (prfHmacM5_1KeyKindProgH_splitCert S b).off_le st t h1
  have hSp : (authM5IntSplitNums S b).cOff = (prfHmacM5_1KeyKindProgH_splitCert S b).cOff :=
    congrArg ArmSplitNums.cOff (authM5IntSplitNums_eq S b).symm
  rw [← hSp] at hCert
  have hRe : costAtS (canonAuIntM5R S b w hw0).handle ρ =
      costAtS (canonPrfHmacC tightWidths (prfHmacM5HandleHC S F)) ρ :=
    costAtS_reSampC (I := pqPrfHmacIface) (pqBaseSampFn w hw0)
      (canonPrfHmacC tightWidths (prfHmacM5HandleHC S F)) ρ
  refine Nat.mul_le_mul_left 35 (le_trans (le_of_eq (hRe.trans ?_)) hCert)
  change costAtS (canonPrfHmacC tightWidths (prfHmacM5HandleHC S F)) ρ =
    costAtS (prfHmacM5HandleHC S F) ρ
  have hRo : ∀ (a0 a1 : Comp pqAtomicOps pqPrfHmacIface [.nat, intShadowStHTy, (authCodec S).Q] (.prod (authCodec S).R intShadowStHTy))
      (a2 : Comp pqAtomicOps pqPrfHmacIface [.prod .nat .nat, intShadowStHTy, (authCodec S).Q] (.prod (authCodec S).R intShadowStHTy))
      (a3 : Comp pqAtomicOps pqPrfHmacIface [.prod .nat (.prod .nat .nat), intShadowStHTy, (authCodec S).Q] (.prod (authCodec S).R intShadowStHTy))
      (a4 a5 : Comp pqAtomicOps pqPrfHmacIface [authSendQAtomicTy, intShadowStHTy, (authCodec S).Q] (.prod (authCodec S).R intShadowStHTy))
      (a6 a7 : Comp pqAtomicOps pqPrfHmacIface [authRecvQAtomicTy, intShadowStHTy, (authCodec S).Q] (.prod (authCodec S).R intShadowStHTy))
      (a8 : Comp pqAtomicOps pqPrfHmacIface [ReductionDsl.PB 192, intShadowStHTy, (authCodec S).Q] (.prod (authCodec S).R intShadowStHTy))
      (a9 : Comp pqAtomicOps pqPrfHmacIface [.prod (ReductionDsl.PB 32) (ReductionDsl.PB 32), intShadowStHTy, (authCodec S).Q] (.prod (authCodec S).R intShadowStHTy))
      (a10 : Comp pqAtomicOps pqPrfHmacIface [.unit, intShadowStHTy, (authCodec S).Q] (.prod (authCodec S).R intShadowStHTy))
      (a11 : Comp pqAtomicOps pqPrfHmacIface [ReductionDsl.PB 32, intShadowStHTy, (authCodec S).Q] (.prod (authCodec S).R intShadowStHTy)),
      compNoVarTag (fun _ => true) a8 = true → compNoVarTag (fun _ => true) a9 = true →
      costAtS (canonPrfHmacC tightWidths (dispatchAuthQ (.var (.succ .zero)) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11)) ρ =
        costAtS (dispatchAuthQ (.var (.succ .zero)) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) ρ := by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 h8 h9
    cases t with
    | roQuery sec =>
      have hDc : DispatchesToS (canonPrfHmacC tightWidths (dispatchAuthQ (.var (.succ .zero)) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11)) ρ _ _ _ :=
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _)
      have hDr : DispatchesToS (dispatchAuthQ (.var (.succ .zero)) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) ρ _ _ _ :=
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _)
      rw [costAtS_eq_of_dispatchesToS hDc, costAtS_eq_of_dispatchesToS hDr]
      congr 1
      exact congrArg (fun c => costAtS c _)
        (canonPrfHmacC_of_noQuery _ ((compNoVarTag_compRename _ _ _).trans h8))
    | roRootQuery rk dh =>
      have hDc : DispatchesToS (canonPrfHmacC tightWidths (dispatchAuthQ (.var (.succ .zero)) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11)) ρ _ _ _ :=
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _)
      have hDr : DispatchesToS (dispatchAuthQ (.var (.succ .zero)) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) ρ _ _ _ :=
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _)
      rw [costAtS_eq_of_dispatchesToS hDc, costAtS_eq_of_dispatchesToS hDr]
      congr 1
      exact congrArg (fun c => costAtS c _)
        (canonPrfHmacC_of_noQuery _ ((compNoVarTag_compRename _ _ _).trans h9))
    | _ => cases h1
  dsimp only [prfHmacM5HandleHC]
  exact hRo _ _ _ _ _ _ _ _ _ _ _ _ (by as_aux_lemma => kernel_rfl) (by as_aux_lemma => kernel_rfl)

private theorem auIntM5_compReq_le (S : Setup) (b : QueryBudget) {w : ℕ} (hw64 : 64 ≤ w) :
    let hw0 : 0 < w := by omega
    let R := canonAuIntM5R S b w hw0
    let EC := pqECNatPrfHmacG w hw0 authAnsCap
    compReq (pqAuthEMF w) EC R.init ≤ 2000000 ∧
    compReq (pqAuthEMF w) EC R.handle ≤ 2000000 ∧
    compReq (pqAuthEMF w) EC R.finish ≤ 2000000 := by
  have hw0 : 0 < w := by omega
  obtain ⟨⟨_, r1⟩, ⟨_, r2⟩, ⟨_, r3⟩⟩ := intM5H_phases_le S b hw64 hw0
  exact ⟨r1, r2, r3⟩

private theorem canonAuIntM5_handle_noDhSecrets (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    (s : (canonAuIntM5R S b w hw0).σ.denote) (q : (authCodec S).Q.denote)
    (v : (authCodec S).R.denote × (canonAuIntM5R S b w hw0).σ.denote)
    (hv : v ∈ gsupp (auHmJ w hw0) (auHmAns w hw0)
      (wireEval (canonAuIntM5R S b w hw0).handle (.cons s (.cons q .nil)))) :
    NoDhSecretsAuth v.1 :=
  m5IntHandle_noDhSecrets S b s q v
    ((gsupp_reSampC_eq_of_deq (pqBaseSampFn w hw0) (pqBaseSampFn_deq w hw0) hmWorstAns
      (canonPrfHmacC tightWidths (prfHmacM5_1KeyKindProgH S b).handle)
      (.cons s (.cons q .nil))).subset hv)

private theorem tlPrfHmac_q1_le {Γ : List (Ty pqAtomicSig)}
    (g : _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface.Tag)
    (e : Expr pqAtomicOps Γ (embedTy (_root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface.dom g))) :
    (tlPrfHmac.mapQuery g e).queries (fun _ => 1) (fun _ => 0) ≤ 1 := by
  rcases g with t | _
  · cases t <;> exact le_rfl
  · exact le_rfl

private theorem canonHmReSamp_queries_unit (w : ℕ) (hw : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps pqPrfHmacIface Γ t) :
    (reSampC (pqBaseSampFn w hw : SampFn pqPrfHmacIface) (canonPrfHmacC tightWidths cm)).queries
      (fun _ => 1) (fun _ => 0) = cm.queries (fun _ => 1) (fun _ => 0) := by
  refine (queries_reSampC (pqBaseSampFn w hw : SampFn pqPrfHmacIface)
    (fun _ => 1) (fun _ => 0) (canonPrfHmacC tightWidths cm)).trans ?_
  exact canonPrfHmacC_queries tightWidths (fun _ => rfl) (fun _ => rfl) cm

private theorem canonAuIntM5R_init_queries_zero (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :
    (canonAuIntM5R S b w hw).init.queries (fun _ => 1) (fun _ => 0) = 0 := by
  refine (canonHmReSamp_queries_unit w hw (prfHmacM5_1KeyKindProgH S b).init).trans ?_
  dsimp only [prfHmacM5_1KeyKindProgH, prfHmacM5InitHC]
  rw [shadowInitC_queries]
  dsimp only [prfHmacM5InitC, Comp.queries]
  have h1 : (Computational.Proofs.SignalPqxdh.AtomicLift.mapComp tlPrfHmac (m5IntInitLegC S b)).queries
        (fun _ => 1) (fun _ => 0) ≤
      (m5IntInitLegC S b).queries (fun _ => 1) (fun _ => 0) :=
    mapComp_queries_le tlPrfHmac (fun _ => 1) (fun _ => 0) (fun _ => 1)
      (fun g e => tlPrfHmac_q1_le g e) (m5IntInitLegC S b)
  have h0 : (m5IntInitLegC S b).queries (fun _ => 1) (fun _ => 0) = 0 := by
    simp [m5IntInitLegC, bindV, letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sampleChal, Comp.queries]
  rw [Nat.add_zero]
  exact Nat.eq_zero_of_le_zero (h1.trans h0.le)

private theorem canonAuIntM5R_finish_queries_le (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :
    (canonAuIntM5R S b w hw).finish.queries (fun _ => 1) (fun _ => 0) ≤
      pqCanonQFix S b (b.q_ro + b.q_roRoot) := by
  rw [show (canonAuIntM5R S b w hw).finish.queries (fun _ => 1) (fun _ => 0) =
      (prfHmacM5_1KeyKindProgH S b).finish.queries (fun _ => 1) (fun _ => 0) from
    canonHmReSamp_queries_unit w hw (prfHmacM5_1KeyKindProgH S b).finish]
  have hle : (prfHmacM5_1KeyKindProgH S b).finish.queries (fun _ => 1) (fun _ => 0) ≤
      (prfHmacM5_1KeyKindProgH S b).finish.cost :=
    queries_unit_le_cost (one_le_pqAuthChalIface_qCost one_le_hmacPrfOracle_qCost) _
  have hUnif : (prfHmacM5_1KeyKindProgH S b).finish.cost ≤ stepCostBudgetRAM S b := by
    have ht := prfHmacM5_1KeyKindProgH_totalCost_le_stepCostBudget S b
    change _ ≤ stepCostBudgetRAM S b at ht
    unfold CostedReduction.totalCost at ht; omega
  have hSplit : (prfHmacM5_1KeyKindProgH S b).finish.cost ≤
      stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot) := by
    have hf := (prfHmacM5_1KeyKindProgH_splitCert S b).fix_le
    have hs := (prfHmacM5_1KeyKindProgH_splitCert S b).split_le; omega
  exact le_min (hle.trans hUnif) (hle.trans hSplit)

private theorem liftPrimComp_q1 {Γ : List PT} {t : PT} (c : Comp pqxdhOps pqPrimIface Γ t) :
    (liftPrimComp (C := _root_.SignalPqxdh.LegacyCosted.hmacPrfOracle) c).queries
      (fun _ => 1) (fun _ => 0) = c.queries primW primWS :=
  liftPrimComp_queries (fun _ => 1) (fun _ => 0) c

private theorem m5IntSendHC_q1_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (m5IntSendHC S F opk).queries (fun _ => 1) (fun _ => 0) ≤ 26 * min F.K_on S.N_dh + 60 := by
  let Γ0 : List PT := [.prod (.prod (.prod
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.authM5StateTy
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt.intArmStateTy)
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sendQTy)
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy]
  let Γm : List PT :=
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.authM5StateTy :: Γ0
  let Γa : List PT :=
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt.intArmStateTy :: Γm
  let Γx : List PT := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sendQTy :: Γa
  let Γsh : List PT := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy :: Γx
  let Γ5 : List PT := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.preKeyBundleTy :: Γsh
  have hPrep := prepareAuthM5SendHC_prim_le false S F.K_on F.K_ro opk (Δ := Γ5) (.bool false)
    (.zero : Var Γm _) (.zero : Var Γx _)
  have hA : ∀ {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
      (p : Var Γ₁ _) (mst : Var Γ₂ _) (aSt : Var Γ₃ _) (sh : Var Γ₄ _),
      (m5IntASendTailHC F.K_on p mst aSt sh (Δ := Δ)).queries (fun _ => 1) (fun _ => 0) ≤ 20 := by
    intros
    simp only [m5IntASendTailHC, bindV, letV, caseOptV, caseSumV, queries_letC, Comp.queries,
      liftPrimComp_q1, hmEncPreC, hmEncPreIdC, hmKeyIdC, encPostC,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sampleChal,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.samplePrim,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.queryPrim,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.queryHmacEval,
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH.finishAuthM5SendNoPHC,
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH.finishNonIdealSendHC,
      primW, primWS]
    omega
  have hS : ∀ {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
      (p : Var Γ₁ _) (mst : Var Γ₂ _) (sSt : Var Γ₃ _) (sh : Var Γ₄ _),
      (m5IntSSendTailHC p mst sSt sh (Δ := Δ)).queries (fun _ => 1) (fun _ => 0) ≤ 20 := by
    intros
    simp only [m5IntSSendTailHC, bindV, letV, caseOptV, queries_letC, Comp.queries,
      liftPrimComp_q1,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sampleChal,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.queryPrim,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.queryHmacEval,
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH.finishAuthM5SendNoPHC,
      primW]
    omega
  have hB : ∀ {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
      (p : Var Γ₁ _) (mst : Var Γ₂ _) (bSt : Var Γ₃ _) (sh : Var Γ₄ _),
      (m5IntBSendTailHC p mst bSt sh (Δ := Δ)).queries primW primWS ≤ 20 := by
    intros
    simp only [m5IntBSendTailHC, bindV, letV, queries_letC, Comp.queries]
    exact (Nat.add_le_add_right (finishUnifSendHC_prim_le _ _ _ _) 0).trans (by omega)
  unfold m5IntSendHC
  cases opk <;>
    simp only [letV, bindV, caseOptV, caseSumV, queries_letC, Comp.queries, liftPrimComp_q1] <;>
    exact (Nat.max_le.mpr ⟨Nat.zero_le _,
      Nat.add_le_add hPrep (Nat.max_le.mpr ⟨Nat.zero_le _,
        Nat.max_le.mpr ⟨Nat.add_le_add_right (hA _ _ _ _) 0,
          Nat.max_le.mpr ⟨Nat.add_le_add_right (hS _ _ _ _) 0,
            Nat.add_le_add_right (hB _ _ _ _) 0⟩⟩⟩)⟩).trans (by omega)

private theorem m5IntRecvHC_q1_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (m5IntRecvHC S F opk).queries (fun _ => 1) (fun _ => 0) ≤ 26 * min F.K_on S.N_dh + 60 := by
  let Γ0 : List PT := [.prod (.prod (.prod
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.authM5StateTy
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt.intArmStateTy)
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvQTy)
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy]
  let Γm : List PT :=
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.authM5StateTy :: Γ0
  let Γa : List PT :=
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt.intArmStateTy :: Γm
  let Γx : List PT := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvQTy :: Γa
  let Γsh : List PT := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy :: Γx
  have hPrep := prepareAuthM5RecvHC_prim_le false S F.K_on opk (Δ := Γsh)
    (.zero : Var Γm _) (.zero : Var Γx _) (.zero : Var Γsh _)
  have hRo : ∀ K {Γ₁ Δ : List PT} [Ext Γ₁ Δ] (st : Var Γ₁ _) (e : Expr pqxdhOps Δ _),
      (hkdfRoC K st e (Δ := Δ)).queries primW primWS = 0 := by
    intros; simp [hkdfRoC, letV, caseOptV, bindV, queries_letC, Comp.queries,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.samplePrim, primWS]
  have hRoot : ∀ K {Γ₁ Δ : List PT} [Ext Γ₁ Δ] (st : Var Γ₁ _) (e1 e2 : Expr pqxdhOps Δ _),
      (rootRoC K st e1 e2 (Δ := Δ)).queries primW primWS = 0 := by
    intros; simp [rootRoC, letV, caseOptV, bindV, queries_letC, Comp.queries,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.samplePrim, primWS]
  have hA : ∀ {Γ₁ Γ₂ Γ₃ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ]
      (mst : Var Γ₁ _) (p : Var Γ₂ _) (aSt : Var Γ₃ _),
      (m5IntARecvSchedC F.K_on F.K_ro mst p aSt (Δ := Δ)).queries primW primWS ≤ 12 := by
    intros
    simp only [m5IntARecvSchedC, hmForgeC, hmForgeIdC, hmKeyIdC, letV, bindV, caseOptV,
      queries_letC, Comp.queries, hRo, hRoot, evalIdealRootCacheKC_prim_eq,
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.evalCorruptedTailKC,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.samplePrim,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.queryPrim, primW, primWS]
    omega
  have hS : ∀ {Γ₁ Γ₂ Γ₃ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ]
      (mst : Var Γ₁ _) (p : Var Γ₂ _) (sSt : Var Γ₃ _),
      (m5IntSRecvSchedC F.K_on F.K_ro mst p sSt (Δ := Δ)).queries primW primWS ≤ 12 := by
    intros
    simp only [m5IntSRecvSchedC, m5IntSCheckDecC, letV, bindV, caseOptV, queries_letC, Comp.queries,
      hRo, hRoot, evalIdealRootCacheKC_prim_eq,
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.evalCorruptedTailKC,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.queryPrim, primW]
    omega
  have hB : ∀ {Γ₁ Γ₂ Γ₃ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ]
      (mst : Var Γ₁ _) (p : Var Γ₂ _) (bSt : Var Γ₃ _),
      (m5IntBRecvSchedC F.K_on F.K_ro mst p bSt (Δ := Δ)).queries (fun _ => 1) (fun _ => 0) ≤ 12 := by
    intros
    have hPre : ∀ {Γ₁' Γ₂' Γ₃' Δ' : List PT} [Ext Γ₁' Δ'] [Ext Γ₂' Δ'] [Ext Γ₃' Δ']
        (m' : Var Γ₁' _) (p' : Var Γ₂' _) (b' : Var Γ₃' _),
        (m5IntBRecvPreC F.K_on F.K_ro m' p' b' (Δ := Δ')).queries primW primWS ≤ 6 := by
      intros
      simp only [m5IntBRecvPreC, letV, bindV, caseOptV, queries_letC, Comp.queries,
        hRo, hRoot, evalIdealRootCacheKC_prim_eq,
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.evalCorruptedTailKC,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.queryPrim, primW]
      omega
    have hTag : ∀ {Γ₁' Δ' : List PT} [Ext Γ₁' Δ'] (b' : Var Γ₁' _) (a c d : Expr pqxdhOps Δ' _),
        (m5IntBTagChalC F.K_on b' a c d (Δ := Δ')).queries (fun _ => 1) (fun _ => 0) ≤ 1 := by
      intros
      simp [m5IntBTagChalC, letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
        bindV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.queryHmacEval, Comp.queries]
    simp only [m5IntBRecvSchedC, bindV, caseOptV, Comp.queries, liftPrimComp_q1]
    exact (Nat.add_le_add (hPre _ _ _) (Nat.max_le.mpr ⟨Nat.zero_le _,
      Nat.add_le_add_right (hTag _ _ _ _) 0⟩)).trans (by omega)
  unfold m5IntRecvHC
  simp only [letV, bindV, caseOptV, caseSumV, queries_letC, Comp.queries, liftPrimComp_q1]
  exact (Nat.add_le_add hPrep (Nat.max_le.mpr ⟨Nat.zero_le _,
    Nat.add_le_add (Nat.max_le.mpr ⟨Nat.add_le_add_right (hA _ _ _) 0,
      Nat.max_le.mpr ⟨Nat.add_le_add_right (hS _ _ _) 0,
        Nat.add_le_add_right (hB _ _ _) 0⟩⟩)
      (Nat.add_le_add_right (finishAuthM5RecvKC_prim_le false S F.K_on _ _) 0)⟩)).trans (by omega)

private theorem canonAuIntM5R_handle_queries_le (S : Setup) (b : QueryBudget) (q_off w : ℕ) (hw : 0 < w) :
    (canonAuIntM5R S b w hw).handle.queries (fun _ => 1) (fun _ => 0) ≤
      pqCanonQKind S b q_off 0 := by
  let F := AuthKindFuels.ofBudget S b
  rw [show (canonAuIntM5R S b w hw).handle.queries (fun _ => 1) (fun _ => 0) =
      (prfHmacM5HandleHC S F).queries (fun _ => 1) (fun _ => 0) from
    canonHmReSamp_queries_unit w hw (prfHmacM5HandleHC S F)]
  have hBase : ∀ {arg : PT} {Γ : List (Ty pqAtomicSig)}
      (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
        Var Γ₁ Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.authM5StateTy →
        Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ
          Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.RSM5)
      {M : ℕ},
      (step
        (Γ₁ := [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.authM5StateTy,
          .prod Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.authM5StateTy arg])
        (Γ₂ := [arg, Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.authM5StateTy,
          .prod Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.authM5StateTy arg])
        (Δ := [arg, Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.authM5StateTy,
          .prod Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.authM5StateTy arg])
        .zero .zero).queries primW primWS ≤ M →
      (shadowArmC (sh := shA) (m5IntBaseArmC S step (Γ := Γ))).queries (fun _ => 1) (fun _ => 0) ≤ M := by
    intro arg Γ step M hM
    rw [shadowArmC_queries]
    dsimp only [m5IntBaseArmC, Comp.queries]
    rw [Nat.add_zero]
    refine (liftM5PrimChal1_queries_le tlPrfHmac (fun _ => 1) (fun _ => 0) (fun _ => 1)
      tlPrfHmac_q1_le _ _).trans ?_
    change Comp.queries primW primWS _ ≤ M
    simpa [letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.queries] using hM
  have hSend : ∀ opk : Bool,
      (m5IntSendArmHC S F opk).queries (fun _ => 1) (fun _ => 0) ≤ 26 * min F.K_on S.N_dh + 60 := by
    intro opk; unfold m5IntSendArmHC
    erw [shadowBindC_queries]
    simp only [Comp.queries, syncM5ShadowRespC_queries_zero, Nat.add_zero]
    exact (liftM5Comp1_queries_le tlPrfHmac (fun _ => 1) (fun _ => 0) (fun _ => 1)
      tlPrfHmac_q1_le (m5IntSendHC S F opk) _).trans (m5IntSendHC_q1_le S F opk)
  have hRecv : ∀ opk : Bool,
      (m5IntRecvArmHC S F opk).queries (fun _ => 1) (fun _ => 0) ≤ 26 * min F.K_on S.N_dh + 60 := by
    intro opk; unfold m5IntRecvArmHC
    erw [shadowBindC_queries]
    simp only [Comp.queries, syncM5ShadowRespC_queries_zero, Nat.add_zero]
    exact (liftM5Comp1_queries_le tlPrfHmac (fun _ => 1) (fun _ => 0) (fun _ => 1)
      tlPrfHmac_q1_le (m5IntRecvHC S F opk) _).trans (m5IntRecvHC_q1_le S F opk)
  have hHandle : (prfHmacM5HandleHC S F).queries (fun _ => 1) (fun _ => 0) ≤
      26 * min F.K_on S.N_dh + 60 := by
    unfold prfHmacM5HandleHC
    refine dispatchAuthQ_queries_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      ?_ ?_ ?_ ?_ (hSend true) (hSend false) (hRecv true) (hRecv false) ?_ ?_ ?_ ?_
    · exact (hBase _ (m5InitPrin1KeyB_prim_le false F.K_on _ _)).trans (by omega)
    · exact (hBase _ (le_of_eq (m5CorruptB_prim_eq false F.K_on _ _))).trans (by omega)
    · exact (hBase _ (m5GenSpkB_prim_le false F.K_on _ _)).trans (by omega)
    · exact (hBase _ (m5GenOpkB_prim_le false F.K_on _ _)).trans (by omega)
    · rw [shadowArmC_queries]; simp only [Comp.queries, Nat.add_zero]
      exact (le_of_eq (roM5ShadowArmC_queries_zero aiPrfHmac false (fun _ => 1) F.K_cap _ _)).trans
        (Nat.zero_le _)
    · rw [shadowArmC_queries]; simp only [Comp.queries, Nat.add_zero]
      exact (le_of_eq (roRootM5ShadowArmC_queries_zero aiPrfHmac false (fun _ => 1) F.K_cap _ _)).trans
        (Nat.zero_le _)
    · simp only [Comp.queries]; omega
    · exact (hBase _ (m5RegisterB_prim_le false _ _)).trans (by omega)
  have hKon : F.K_on = min b.q_on b.q_total := AuthKindFuels.K_on_eq_M_on S b
  exact hHandle.trans (by dsimp only [pqCanonQKind, Matrix.cons_val_zero]; rw [← hKon]; omega)

private theorem canonAuIntM5R_handle_kind1_guarded (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w)
    (A : AnsPred (auHmJ w hw))
    (Q : ∀ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote → Prop) (Q_cap : ℕ)
    (s : (canonAuIntM5R S b w hw).σ.denote) (t : AuthQuery S) (hk : (authGame S).kind t = 1) :
    GuardedQueriesWithin (auHmJ w hw) A Q (fun _ => 1) Q_cap
      (wireEval (canonAuIntM5R S b w hw).handle (.cons s (.cons ((authCodec S).qenc t) .nil))) := by
  let F := AuthKindFuels.ofBudget S b
  have hRo : ∀ (a0 a1 : Comp pqAtomicOps pqPrfHmacIface [.nat, intShadowStHTy, (authCodec S).Q] (.prod (authCodec S).R intShadowStHTy))
      (a2 : Comp pqAtomicOps pqPrfHmacIface [.prod .nat .nat, intShadowStHTy, (authCodec S).Q] (.prod (authCodec S).R intShadowStHTy))
      (a3 : Comp pqAtomicOps pqPrfHmacIface [.prod .nat (.prod .nat .nat), intShadowStHTy, (authCodec S).Q] (.prod (authCodec S).R intShadowStHTy))
      (a4 a5 : Comp pqAtomicOps pqPrfHmacIface [authSendQAtomicTy, intShadowStHTy, (authCodec S).Q] (.prod (authCodec S).R intShadowStHTy))
      (a6 a7 : Comp pqAtomicOps pqPrfHmacIface [authRecvQAtomicTy, intShadowStHTy, (authCodec S).Q] (.prod (authCodec S).R intShadowStHTy))
      (a8 : Comp pqAtomicOps pqPrfHmacIface [ReductionDsl.PB 192, intShadowStHTy, (authCodec S).Q] (.prod (authCodec S).R intShadowStHTy))
      (a9 : Comp pqAtomicOps pqPrfHmacIface [.prod (ReductionDsl.PB 32) (ReductionDsl.PB 32), intShadowStHTy, (authCodec S).Q] (.prod (authCodec S).R intShadowStHTy))
      (a10 : Comp pqAtomicOps pqPrfHmacIface [.unit, intShadowStHTy, (authCodec S).Q] (.prod (authCodec S).R intShadowStHTy))
      (a11 : Comp pqAtomicOps pqPrfHmacIface [ReductionDsl.PB 32, intShadowStHTy, (authCodec S).Q] (.prod (authCodec S).R intShadowStHTy)),
      a8.queries (fun _ => 1) (fun _ => 0) = 0 →
      a9.queries (fun _ => 1) (fun _ => 0) = 0 →
      GuardedQueriesWithin (auHmJ w hw) A Q (fun _ => 1) Q_cap
        (wireEval (reSampC (pqBaseSampFn w hw) (canonPrfHmacC tightWidths
          (dispatchAuthQ (.var (.succ .zero)) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11)))
          (.cons s (.cons ((authCodec S).qenc t) .nil))) := by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 h8 h9
    cases t with
    | roQuery sec =>
      have hq : (authCodec S).qenc (.roQuery sec) =
          (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl sec)))))))) : (authCodec S).Q.denote) := rfl
      rw [hq]
      dsimp only [dispatchAuthQ, canonPrfHmacC, mapQueryComp, reSampC, wireEval, Expr.eval,
        Env.get, ReductionDsl.Expr.v0]
      refine guardedQueriesWithin_of_queries_zero A Q Q_cap _ _ ?_
      exact (canonHmReSamp_queries_unit w hw _).trans
        ((compRename_queries (fun _ => 1) (fun _ => 0) _ _).trans h8)
    | roRootQuery rk dh =>
      have hq : (authCodec S).qenc (.roRootQuery rk dh) =
          (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (rk, dh)))))))))) : (authCodec S).Q.denote) := rfl
      rw [hq]
      dsimp only [dispatchAuthQ, canonPrfHmacC, mapQueryComp, reSampC, wireEval, Expr.eval,
        Env.get, ReductionDsl.Expr.v0]
      refine guardedQueriesWithin_of_queries_zero A Q Q_cap _ _ ?_
      exact (canonHmReSamp_queries_unit w hw _).trans
        ((compRename_queries (fun _ => 1) (fun _ => 0) _ _).trans h9)
    | _ => cases hk
  change GuardedQueriesWithin (auHmJ w hw) A Q (fun _ => 1) Q_cap
    (wireEval (reSampC (pqBaseSampFn w hw) (canonPrfHmacC tightWidths (prfHmacM5HandleHC S F)))
      (.cons s (.cons ((authCodec S).qenc t) .nil)))
  dsimp only [prfHmacM5HandleHC]
  refine hRo _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_
  · rw [shadowArmC_queries]; simp only [Comp.queries, Nat.add_zero]
    exact roM5ShadowArmC_queries_zero aiPrfHmac false (fun _ => 1) F.K_cap _ _
  · rw [shadowArmC_queries]; simp only [Comp.queries, Nat.add_zero]
    exact roRootM5ShadowArmC_queries_zero aiPrfHmac false (fun _ => 1) F.K_cap _ _

private theorem phaseFuel_canonAuIntM5NatRC_step (S : Setup) (b : QueryBudget) {w : ℕ}
    (hw64 : 64 ≤ w) (n : ℕ)
    {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps I Γ t) :
    phaseFuel 35 (canonAuIntM5NatRC S b hw64 n).step cm =
      ((70 * (n + 1) + 30000) + 5) +
        (35 * cm.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1))) +
        (7 + (2 + 2 * (26 * (n + 1) + 3400000000))) + 1 :=
  rfl

private theorem stepFuel_pqCanonKindList_zero {ιG : Type} {G : OracleSpec ιG}
    (w tStep mult mOn n k0 k1 cA : ℕ) (sp : ArmSplitNums)
    (game : GameWireCodec G) (t : G.Domain) (hk0 : game.kind t = 0) :
    stepFuel w tStep (pqCanonKindList mult mOn n k0 k1 cA sp) game t =
      min tStep ((mult * sp.cOn + 4000000000 * (mOn + 1) + k0 * (n + 1) + cA) +
        runnerIOK * ((game.encQ t).length / w + 1)) := by
  dsimp only [stepFuel, pqCanonKindList]; rw [hk0]; rfl

private theorem stepFuel_pqCanonKindList_one {ιG : Type} {G : OracleSpec ιG}
    (w tStep mult mOn n k0 k1 cA : ℕ) (sp : ArmSplitNums)
    (game : GameWireCodec G) (t : G.Domain) (hk1 : game.kind t = 1) :
    stepFuel w tStep (pqCanonKindList mult mOn n k0 k1 cA sp) game t =
      min tStep ((mult * sp.cOff + 400000000 + k1 * (n + 1) + 400000) +
        runnerIOK * ((game.encQ t).length / w + 1)) := by
  dsimp only [stepFuel, pqCanonKindList]; rw [hk1]; rfl

private theorem auIntM5_stepFuel_ge_on (S : Setup) (b : QueryBudget) {w : ℕ} (hw64 : 64 ≤ w)
    {hw0 : 0 < w} (n : ℕ) (t : AuthQuery S) (hk0 : (authGame S).kind t = 0) :
    let R := canonAuIntM5R S b w hw0
    let rc := canonAuIntM5NatRC S b hw64 n
    let s := authM5IntSplitNums S b
    let m0 := authKindCounts b 0
    let tD := 70 * (n + 1) + 30000
    let tB := min (35 * R.handle.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
      (10725 * s.cOn + (4000000000 * (m0 + 1) + 150 * (n + 1)))
    let tS := 26 * (n + 1) + 3400000000
    (tD + 5) + tB + (7 + (2 + 2 * tS)) + 1 ≤
      stepFuel w (phaseFuel 35 rc.step R.handle) (authM5IntKs S b n) (authGame S) t := by
  have h1 := phaseFuel_canonAuIntM5NatRC_step S b hw64 n (canonAuIntM5R S b w hw0).handle
  have h3 := stepFuel_pqCanonKindList_zero w
    (((70 * (n + 1) + 30000) + 5) +
      (35 * (canonAuIntM5R S b w hw0).handle.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1))) +
      (7 + (2 + 2 * (26 * (n + 1) + 3400000000))) + 1)
    10850 (authKindCounts b 0) n 280 100 6800050000 (authM5IntSplitNums S b) (authGame S) t hk0
  dsimp only [authM5IntKs]; rw [h1, h3]
  have hb1 := Nat.min_le_left
    (35 * (canonAuIntM5R S b w hw0).handle.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
    (10725 * (authM5IntSplitNums S b).cOn + (4000000000 * (authKindCounts b 0 + 1) + 150 * (n + 1)))
  have hb2 := Nat.min_le_right
    (35 * (canonAuIntM5R S b w hw0).handle.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
    (10725 * (authM5IntSplitNums S b).cOn + (4000000000 * (authKindCounts b 0 + 1) + 150 * (n + 1)))
  exact le_min (by omega) (by omega)

private theorem auIntM5_stepFuel_ge_off (S : Setup) (b : QueryBudget) {w : ℕ} (hw64 : 64 ≤ w)
    {hw0 : 0 < w} (n : ℕ) (t : AuthQuery S) (hk1 : (authGame S).kind t ≠ 0) :
    let R := canonAuIntM5R S b w hw0
    let rc := canonAuIntM5NatRC S b hw64 n
    let s := authM5IntSplitNums S b
    let tD := 70 * (n + 1) + 30000
    let tB := min (35 * R.handle.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
      (10035 * s.cOff + 30 * (n + 1) + 400000000)
    let tS := 150000
    (tD + 5) + tB + (7 + (2 + 2 * tS)) + 1 ≤
      stepFuel w (phaseFuel 35 rc.step R.handle) (authM5IntKs S b n) (authGame S) t := by
  have hk1_eq : (authGame S).kind t = 1 := ((authGame_kind_Zero_or_One S t).2.mp hk1).1
  have h1 := phaseFuel_canonAuIntM5NatRC_step S b hw64 n (canonAuIntM5R S b w hw0).handle
  have h3 := stepFuel_pqCanonKindList_one w
    (((70 * (n + 1) + 30000) + 5) +
      (35 * (canonAuIntM5R S b w hw0).handle.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1))) +
      (7 + (2 + 2 * (26 * (n + 1) + 3400000000))) + 1)
    10850 (authKindCounts b 0) n 280 100 6800050000 (authM5IntSplitNums S b) (authGame S) t hk1_eq
  dsimp only [authM5IntKs]; rw [h1, h3]
  have hb1 := Nat.min_le_left
    (35 * (canonAuIntM5R S b w hw0).handle.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
    (10035 * (authM5IntSplitNums S b).cOff + 30 * (n + 1) + 400000000)
  have hb2 := Nat.min_le_right
    (35 * (canonAuIntM5R S b w hw0).handle.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
    (10035 * (authM5IntSplitNums S b).cOff + 30 * (n + 1) + 400000000)
  exact le_min (by omega) (by omega)

end StaticHelpers

/-! ## §2. Unified `M5PrfCoreInst` Instance & Closed Exports (`Auth.int`) -/

section ClosedExports

attribute [local irreducible] prfHmacM5_1KeyKindProgH pqBaseSampFn pqAuthEMF
  pqECNatPrfHmacG authM5IntSplitNums

set_option linter.style.haveILetI false in
private noncomputable def auIntM5CoreInst (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) :
    @M5PrfCoreInst _ _ (primSpec + prfHmacSpec) _ inferInstance inferInstance
      (auHmJ w (pos64 hs.1.1))
      (auHmWS w (pos64 hs.1.1)).domCodec (auHmWS w (pos64 hs.1.1)).pairCodec
      S b w n hs .unit := by
  have hw64 : 64 ≤ w := hs.1.1
  have hw192 : w ≤ 192 := hs.1.2
  have hw0 : 0 < w := pos64 hw64
  let hSide := AuIntSide.of_unboundedAuthSide hs
  let D := auHmM5DynReach S b hs
  let Hm := auHmM5HonestReach S b hs D
  let R := canonAuIntM5R S b w hw0
  let sp := authM5IntSplitNums S b
  let m0 := authKindCounts b 0
  letI := (auHmWS w hw0).domCodec
  letI := (auHmWS w hw0).pairCodec
  exact
    { e := (auHmWS w hw0).wireIso
      cIn := (intWire (authGame S)).cIn
      bridge := (intWire (authGame S)).bridge
      ansBud := pqChalAnsBudget
      InHon := UnitInHonest
      AnsHon := IntAnsHonest
      Ans := auHmAns w hw0
      ShortDom := Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkIntRes.AuHmShortDom
      EC := pqECNatPrfHmacG w hw0 authAnsCap
      R := R
      rc := canonAuIntM5NatRC S b hw64 n
      sp := sp
      xFin := authM5IntXF b
      tSOn := 26 * (n + 1) + 3400000000
      respOnMax := n + 8 * 2 ^ 23 + 2048
      tBOn := min (35 * R.handle.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
        (10725 * sp.cOn + (4000000000 * (m0 + 1) + 150 * (n + 1)))
      tBOff := min (35 * R.handle.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
        (10035 * sp.cOff + 30 * (n + 1) + 400000000)
      LX := unitLay
      hLX := layW_unit w
      hnX := rfl
      Reach := D.Reach2
      HonSt := Hm.HonestSt
      hRC := rfl
      hGen := canonAuIntM5G_redGenOK1HT S b hw64 hw192
      hXBI := auHm_compXB_exactX w hw0 R.init
      hXBS := auHm_compXB_exactX w hw0 R.handle
      hXBF := auHm_compXB_exactX w hw0 R.finish
      hReq := auIntM5_compReq_le S b hw64
      hHpFin := fun c0 c1 hc0 hc1 => by
        have hq192 := q_total_le_two_pow_192_of_ramWidthOK hSide.1 hSide.2.2.2
        have h := canonAuIntM5_hp_le_hm (n := n) S b hw0 hq192 hc0 hc1
        dsimp only [sp, R, pqCanon1Hp, hp2Kind, m5PrfDeltaInit, m5PrfDelta0, m5PrfDelta1] at h ⊢
        generalize (canonAuIntM5R S b w hw0).init.cost = ci at h ⊢
        generalize (canonAuIntM5R S b w hw0).finish.cost = cf at h ⊢
        generalize pqCanonHB w (authNIO n) = hb at h ⊢
        generalize pqCanonHm S b (b.q_ro + b.q_roRoot) (authNIO n) n = hm at h ⊢
        omega
      htSOn_max := by have := authNIO_ge_n n; unfold pqCanonTSMax; omega
      hSerOn := fun t r _ hnoDh hrlen => by
        have h23 := authRSer_worstCase_ansCap23_le w (π := []) (by simp) t hnoDh hrlen
        omega
      hTBOn_delta := by
        have hmin := Nat.min_le_right
          (35 * R.handle.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
          (10725 * sp.cOn + (4000000000 * (m0 + 1) + 150 * (n + 1)))
        dsimp only [m5PrfDelta0, pqCanonDelta]; omega
      hTBOff_delta := by
        have hmin := Nat.min_le_right
          (35 * R.handle.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
          (10035 * sp.cOff + 30 * (n + 1) + 400000000)
        dsimp only [m5PrfDelta1, pqCanonDelta]; omega
      hFuelOn := fun t h0 => auIntM5_stepFuel_ge_on S b hw64 (hw0 := hw0) n t h0
      hFuelOff := fun t h0 => auIntM5_stepFuel_ge_off S b hw64 (hw0 := hw0) n t h0
      hInitIn := fun u _ => by
        cases u
        have hbs : (intWire (authGame S)).cIn.encode () = [] := rfl
        exact ⟨inOK_pqCanonHB_of_len_le hw0 hSide.2.2.2 (by rw [hbs]; exact Nat.zero_le _),
          by rw [hbs, unit_layEnc]; rfl, by simp [unitLay, LayOK], trivial,
          by rw [hbs]; exact unitLay_ndesSlopeTD_le hw192, D.xInit, D.fitsInit⟩
      hStepFits := fun _ _ _ t hc0 hc1 hsum hk0 hk1 hlen hR =>
        D.fitsStep hc0 hc1 hsum hk0 hk1 hlen hR
      hStepOut := fun _ _ s t hc0 hc1 hsum hk0 hk1 hlen hR v hv => by
        refine ⟨canonAuIntM5_handle_noDhSecrets S b hw0 s _ v hv, ?_,
          D.respStep hc0 hc1 hsum hk0 hk1 hlen hR v hv⟩
        by_cases h0 : (authGame S).kind t = 0
        · simp only [h0, ↓reduceIte, Nat.add_zero]
          exact D.reachStep0 (hk0 h0) hc1 hsum h0 hlen hR v hv
        · simp only [h0, ↓reduceIte, Nat.add_zero]
          exact D.reachStep1 hc0 (hk1 h0) hsum h0 hlen hR v hv
      hStepTB := fun _ _ s t hc0 hc1 hsum hk0 hk1 hlen hR => by
        have hCostUnif := Nat.mul_le_mul_left 35
          (costAtS_le_cost R.handle (.cons s (.cons ((authCodec S).qenc t) .nil)))
        have hxS := D.xStep hc0 hc1 hsum hk0 hk1 hlen hR
        by_cases h0 : (authGame S).kind t = 0
        · have hc_on := canonAuIntM5_costAtS_on_le S b w hw0 s t
            ((authGame_kind_Zero_or_One S t).1.mp h0)
          simp only [h0, ↓reduceIte, sp, m0] at hxS ⊢
          exact le_min (Nat.add_le_add hCostUnif (le_trans hxS (Nat.min_le_left _ _)))
            ((Nat.add_le_add hc_on (le_trans hxS (Nat.min_le_right _ _))).trans (by omega))
        · have hc_off := canonAuIntM5_costAtS_off_le S b w hw0 s t
            ((authGame_kind_Zero_or_One S t).2.mp h0).2
          simp only [h0, ↓reduceIte, sp] at hxS ⊢
          exact le_min (Nat.add_le_add hCostUnif (le_trans hxS (Nat.min_le_left _ _)))
            ((Nat.add_le_add hc_off (le_trans hxS (Nat.min_le_right _ _))).trans (by omega))
      hFinFits := fun _ _ _ bv hc0 hc1 hsum hR => D.fitsFin bv hc0 hc1 hsum hR
      hFinEx := fun _ _ _ bv hc0 hc1 hsum hR => D.xFin bv hc0 hc1 hsum hR
      hShortToAns := auHm_shortAnsAt_to_nativeAnsAG w hw0
      hAnsHonShort := intAnsHonest_shortAnsAt
      hInHonLen := fun u _ => by cases u; exact Nat.zero_le _
      hInitQ0 := canonAuIntM5R_init_queries_zero S b w hw0
      hFinQ := fun _ _ s bv _ _ _ _ =>
        guardedQueriesWithin_mono (auHmShortAns w hw0) _ (fun _ => 1) _
          (canonAuIntM5R_finish_queries_le S b w hw0)
          (wireEval_queriesWithin (auHmShortAns w hw0) _ (fun _ => 1) (fun _ => 0) _ _
            (canonAuIntM5R_finish_compQFit_of S b w hw0 _ _
              (fun g x hg => by
                have h0 := auHmShortDom_of_not_var g x hg
                rcases g with (t | t) | _ <;> [exact h0; (cases t <;> exact h0); exact h0]) _))
      hStepQ0 := fun _ _ s t hk0 hc1 hlt h0 hlen hR2 =>
        guardedQueriesWithin_mono (auHmShortAns w hw0) _ (fun _ => 1) _
          (canonAuIntM5R_handle_queries_le S b (b.q_ro + b.q_roRoot) w hw0)
          (wireEval_queriesWithin (auHmShortAns w hw0) _ (fun _ => 1) (fun _ => 0) _ _
            (compQFit_mono_ans_dom (I := auHmJ w hw0) (fun _ _ _ h => h)
              (fun g x hx => by
                rcases g with (t | t) | _ <;> [exact hx; (cases t <;> exact hx); exact hx])
              _ _ (D.qShortStepOn_shortDom hk0 hc1 hlt h0 hlen hR2)))
      hStepQ1 := fun s t hk =>
        canonAuIntM5R_handle_kind1_guarded S b w hw0 (auHmShortAns w hw0) _
          (pqCanonQKind S b (b.q_ro + b.q_roRoot) 1) s t hk
      hInitReach := fun u _ v hv => by cases u; exact D.reachInit v hv
      hInitHon := fun u _ v hvW => by cases u; exact Hm.honInit v hvW
      hStepHon := fun _ _ _ _ hc0 hc1 hlt hk0 hk1 hlen hR2 hHon v hvW =>
        Hm.honStep hc0 hc1 hlt hk0 hk1 hlen hR2 hHon v hvW }

set_option linter.style.haveILetI false in
/-- **Closed Audit-M5 `Auth.int` `KernelSim1` export** (zero residual hypotheses). -/
theorem auIntM5_kernel_closed (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n)
    (A : BoundedAdv (AuthAdversary S) b) (hFit : AllGameQueriesFit n A.1.run) :
    KernelSim1 (pqPrfHmacWireSecW tightWidths) (pqBaseSampFn w (by have := hs.1.1; omega))
      (nativeAnsAG pqPrfHmacAnsBridge (auPrfHmacCapG authAnsCap))
      (canonPrfHmacR tightWidths (prfHmacM5_1KeyKindProgH S b))
      (intWire (authGame S)) (authM5IntRed S b w n) w b.q_total A.1.run () := by
  have hw64 : 64 ≤ w := hs.1.1; have hw0 : 0 < w := pos64 hw64
  let B_ws := pqPrfHmacWireSecW tightWidths; let f := pqBaseSampFn w hw0
  letI := B_ws.domCodec; letI := B_ws.pairCodec
  letI := (B_ws.reSamp f).domCodec; letI := (B_ws.reSamp f).pairCodec
  rw [authM5IntRed_of_ge64 S b hw64 n]
  obtain ⟨hQ, hQ0, hQ1⟩ := authAdv_kind_bounds A
  unfold KernelSim1 Computational.Proofs.WordRAM.Form1.Pqxdh.Link.KernelSim1Aux
  have hK := (auIntM5CoreInst S b hs).kernel_eq hQ hQ0 hQ1 hFit () (Nat.zero_le _)
  dsimp only [M5PrfCoreInst.wire, M5PrfCoreInst.R0, auIntM5CoreInst, auHmJ,
    authM5IntTrans, authM5IntKs] at hK ⊢
  exact hK

private theorem auIntM5_dom_of_bounds (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n)
    (A₀ : AnsPred (auHmJ w (by have := hs.1.1; omega)))
    (Q_dom₀ : ∀ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote → Prop)
    (hQ₀ : ∀ g x, isVarHmTag g = false → Q_dom₀ g x)
    (hStepOn : ∀ {c0 c1 : ℕ} {s : (canonAuIntM5R S b w (by have := hs.1.1; omega)).σ.denote}
      {t : AuthQuery S},
      c0 < authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < b.q_total →
      (authGame S).kind t = 0 → ((authGame S).encQ t).length ≤ n →
      (auHmM5DynReach S b hs).Reach2 c0 c1 s →
      compQFit A₀ Q_dom₀ (canonAuIntM5R S b w (by have := hs.1.1; omega)).handle
        (.cons s (.cons ((authCodec S).qenc t) .nil)))
    (Ans' : AnsPred pqPrfHmacIface)
    (hAns₀ : ∀ g x y, Ans' g x y → A₀ g x y)
    (hAns : ∀ g x y, Ans' g x y → auHmAns w (by have := hs.1.1; omega) g x y)
    (Q_dom : ∀ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote → Prop)
    (hQdom : ∀ g x, Q_dom₀ g x → Q_dom g x)
    (oa : OracleComp (unifSpec + authSpec S) Bool)
    (hQ : IsQueryBoundP oa (fun q => q.isRight = true) b.q_total)
    (hQ0 : IsQueryBoundP oa (fun q => isGameKind0B (authGame S) q = true) (authKindCounts b 0))
    (hQ1 : IsQueryBoundP oa (fun q => isGameKindNonzeroB (authGame S) q = true)
      (authKindCounts b 1))
    (hFit : AllGameQueries (fun t => ((authGame S).encQ t).length ≤ n) oa) :
    CanonDom1 (pqBaseSampFn w (by have := hs.1.1; omega)) Ans' Q_dom
      (canonPrfHmacR tightWidths (prfHmacM5_1KeyKindProgH S b)) oa () := by
  have hw0 : 0 < w := by have := hs.1.1; omega
  let D := auHmM5DynReach S b hs
  refine canonDom1_of_eq_reSampR (pqBaseSampFn w hw0) rfl Ans' Q_dom
    (canonPrfHmacR tightWidths (prfHmacM5_1KeyKindProgH S b))
    (canonAuIntM5R S b w hw0) HEq.rfl oa () Ans' HEq.rfl Q_dom HEq.rfl ?_
  exact wireRedR_queriesWithin_reach2 (I := auHmJ w hw0) Ans' Q_dom (canonAuIntM5R S b w hw0)
    (authGame S) (fun t => ((authGame S).encQ t).length ≤ n) D.Reach2 () b.q_total
    (authKindCounts b 0) (authKindCounts b 1)
    (fun v hv => D.reachInit v
      (gsupp_mono_ans (I := auHmJ w hw0) hAns _ hv))
    (fun c0 c1 s t hklt hc0 hc1 hk0 hk1 ht hR v hv => by
      have hv' := gsupp_mono_ans (I := auHmJ w hw0) hAns _ hv
      by_cases h0 : (authGame S).kind t = 0
      · simp only [h0, ↓reduceIte, Nat.add_zero]; exact D.reachStep0 (hk0 h0) hc1 hklt h0 ht hR v hv'
      · simp only [h0, ↓reduceIte, Nat.add_zero]; exact D.reachStep1 hc0 (hk1 h0) hklt h0 ht hR v hv')
    (compQFit_mono_ans_dom (I := auHmJ w hw0) hAns₀ hQdom _ _
      (canonAuIntM5R_init_compQFit_of S b w hw0 A₀ Q_dom₀ hQ₀ (.cons () .nil)))
    (fun c0 c1 t s hklt hc0 hc1 hk0 _ ht hR =>
      compQFit_mono_ans_dom (I := auHmJ w hw0) hAns₀ hQdom _ _
        (by
          by_cases h0 : (authGame S).kind t = 0
          · exact hStepOn (hk0 h0) hc1 hklt h0 ht hR
          · exact canonAuIntM5R_handle_kind1_compQFit_of S b w hw0 A₀ Q_dom₀ hQ₀ s t h0))
    (fun _ _ s bv _ _ _ _ =>
      compQFit_mono_ans_dom (I := auHmJ w hw0) hAns₀ hQdom _ _
        (canonAuIntM5R_finish_compQFit_of S b w hw0 A₀ Q_dom₀ hQ₀ (.cons s (.cons bv .nil))))
    oa hQ hQ0 hQ1 hFit

/-- **Closed Audit-M5 `Auth.int` `CanonDom1` export** (`AuthHmDomShort (2 ^ 17) ...`). -/
theorem auIntM5_dom_hmDomShort_closed (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n)
    (A : BoundedAdv (AuthAdversary S) b) (hFit : AllGameQueriesFit n A.1.run) :
    CanonDom1 (pqBaseSampFn w (by have := hs.1.1; omega))
      (nativeAnsAG pqPrfHmacAnsBridge (auPrfHmacCapG authAnsCap))
      (AuthHmDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
      (canonPrfHmacR tightWidths (prfHmacM5_1KeyKindProgH S b)) A.1.run () := by
  obtain ⟨hQ, hQ0, hQ1⟩ := authAdv_kind_bounds A
  exact auIntM5_dom_of_bounds S b hs (auHmAns w (by have := hs.1.1; omega))
    (AuthHmDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) authHmDomShort_of_not_var
    (auHmM5DynReach S b hs).qShortStepOn
    (nativeAnsAG pqPrfHmacAnsBridge (auPrfHmacCapG authAnsCap))
    (fun _ _ _ h => h) (fun _ _ _ h => h)
    (AuthHmDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) (fun _ _ h => h)
    A.1.run hQ hQ0 hQ1 hFit

set_option linter.style.haveILetI false in
/-- **Closed Audit-M5 `Auth.int` conjoined-guard `CanonDom1` export** (`AuthMkIntRes.AuHmShortDom`). -/
theorem auIntM5_dom_shortDom_closed (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n)
    (oa : OracleComp (unifSpec + authSpec S) Bool)
    (hAdv : AdvGameBounded (authGame S) b.q_total (authKindCounts b) n oa) :
    CanonDom1 (pqBaseSampFn w (by have := hs.1.1; omega))
      (fun g x' y =>
        (∃ a : (primSpec + prfHmacSpec).Range ((pqPrfHmacWireSecW tightWidths).toQ g x'),
          ShortAnsAt (primSpec + prfHmacSpec) pqChalAnsBudget
            ((pqPrfHmacWireSecW tightWidths).toQ g x') a ∧
          (pqPrfHmacWireSecW tightWidths).ansBack g x' a = y) ∧
        nativeAnsAG pqPrfHmacAnsBridge (auPrfHmacCapG authAnsCap) g x' y)
      Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkIntRes.AuHmShortDom
      (canonPrfHmacR tightWidths (prfHmacM5_1KeyKindProgH S b)) oa () := by
  have hw0 : 0 < w := by have := hs.1.1; omega
  letI := (auHmWS w hw0).domCodec; letI := (auHmWS w hw0).pairCodec
  obtain ⟨hQ, hQ0, hQ1, hFit⟩ := advGameBounded_to_kindBounds hAdv
  refine auIntM5_dom_of_bounds S b hs (auHmShortAns w hw0) AuHmShortDom auHmShortDom_of_not_var
    (auHmM5DynReach S b hs).qShortStepOn_shortDom _
    (fun g x' y h => by
      rcases h with ⟨⟨a, ha, rfl⟩, hn⟩
      exact ⟨(shortAnsAt_wireIso_iff (auHmWS w hw0).wireIso pqChalAnsBudget ⟨g, x'⟩ a).mp ha, hn⟩)
    (fun _ _ _ h => h.2)
    Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkIntRes.AuHmShortDom
    (fun g x hx => by rcases g with (t | t) | _ <;> [exact hx; (cases t <;> exact hx); exact hx])
    oa hQ hQ0 hQ1 hFit

set_option linter.style.haveILetI false in
/-- **Closed Audit-M5 `Auth.int` `RAMHandleChainHaltsByKind` export** (zero residual hypotheses). -/
theorem auIntM5_chain_halts_closed (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) :
    RAMHandleChainHaltsByKind (intWire (authGame S)) (authM5IntTrans S b hs.1.1 n) w RAMMacros.none
      2 b.q_total (authKindCounts b) (pqCanonQFix S b (b.q_ro + b.q_roRoot))
      (pqCanonQKind S b (b.q_ro + b.q_roRoot)) (pqCanonQFix S b (b.q_ro + b.q_roRoot)) n
      (authNIO n) (canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)) pqChalAnsBudget := by
  letI := (auHmWS w (pos64 hs.1.1)).domCodec; letI := (auHmWS w (pos64 hs.1.1)).pairCodec
  exact (auIntM5CoreInst S b hs).chain_halts_and_honestResp.1

set_option linter.style.haveILetI false in
/-- **Closed Audit-M5 `Auth.int` `RAMHandleChainHonestResp` export** (zero residual hypotheses). -/
theorem auIntM5_honestResp_closed (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) :
    RAMHandleChainHonestResp (intWire (authGame S)) (authM5IntTrans S b hs.1.1 n) w RAMMacros.none
      2 b.q_total (authKindCounts b) n UnitInHonest IntAnsHonest := by
  letI := (auHmWS w (pos64 hs.1.1)).domCodec; letI := (auHmWS w (pos64 hs.1.1)).pairCodec
  exact (auIntM5CoreInst S b hs).chain_halts_and_honestResp.2

end ClosedExports

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntSim
