/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.BankedSessionCanonQ -- proof-setup: allow-public-import QueryCodeCanonOn and QBuf bridges appear in S1 phase reducers
public import Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ -- proof-setup: allow-public-import WCost and StagePhaseQBound bridges appear in S1 phase reducers
public import Computational.Proofs.WordRAM.Session.BankedSessionSpecs -- proof-setup: allow-public-import SessAdv1Spec, SessCoin1Spec, and sessPhaseTimeStd appear in public signatures
public import Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight -- proof-setup: allow-public-import dynSessionRAMRedsTight appears in public S1 theorems
public import Computational.Proofs.WordRAM.Session.SessionAllPrimCap -- proof-setup: allow-public-import sessAllPrimCap appears in public S1 signatures
public import Computational.Proofs.WordRAM.Session.SessionTouchedSlices -- proof-setup: allow-public-import touched serializers and phase closers appear in S1 helpers
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CanonLoops
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompileCodec
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.ExprCompileOn
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.PhaseSim
import Computational.Proofs.WordRAM.Compile.Prims
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.Templates.Common
import Computational.Proofs.WordRAM.RamLib.Spec
import Computational.Proofs.WordRAM.Compile.Touched.Basic
import Computational.Proofs.WordRAM.Compile.Touched.CompLoops
import Computational.Proofs.WordRAM.Compile.Touched.ExprComp
import Computational.Proofs.WordRAM.Compile.Touched.Inline.BlobEq
import Computational.Proofs.WordRAM.Compile.Touched.Native
import Computational.Proofs.WordRAM.Compile.Touched.Queries
import Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt
import Computational.Proofs.WordRAM.Compile.Transducer
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainStep
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Native.DesCost
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SerI
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.Fig8ExtCode
import Computational.Proofs.WordRAM.Session.Fig8LiftCosts
import Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped
import Computational.Proofs.WordRAM.Session.LiftCompileJ
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.OuterDFNativeKitSpqr
import Computational.Proofs.WordRAM.Session.OuterDFSimRedOps
import Computational.Proofs.WordRAM.Session.SessionTouchedClose
import Computational.Proofs.WordRAM.Session.SpkExtCode
import Computational.Proofs.WordRAM.Session.SpkSessCodec
import Computational.Proofs.WordRAM.Session.SpkSessQuery
import Computational.Proofs.WordRAM.Session.WireBijIso
import Computational.Proofs.WordRAM.Session.WireTransport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Base Cost Absorptions, Closed `spkLeakRedU`, & Tight / Inline-`.ptEq` Compiler Helpers (`BankedSessionSpecsS1Base`)

**Not trusted.** Shared foundation for `BankedSessionSpecsS1` (`#22` `s1` adapters: `#25`–`#29` +
`spkLeakRedU`):

1. **`k_quad` Absorption into `sessionCostSum` & `sessionTimeH` + `sessPhaseTimeStd` Outer-Fuel
   Bounds & Closed Regime A / B Witnesses (`§1`):**
   * Proves `201 * 2 ^ 37 * (q + 3) ^ 2 ≤ 324864 * sessionCostSum ℓ qep q` (`25.125 * 2 ^ 40`) and
     `8 * (8 * 2 ^ 40 * (q + 3) ^ 2) ≤ sessionTimeH ℓ qep q T_A n_red` for all `(ℓ, qep, q, T_A, n_red)`.
   * Proves `tInit + qF * tStep + tFin ≤ sessPhaseTimeStd` across all 6 `s1` transducers and
     exhibits closed Regime A (`w = 64, q = 138, n_red = 2 ^ 20`) and Regime B (`w = 192, q = 2 ^ 30,
     n_red = 512` and `w = 192, q = 138, n_red = 2 ^ 130`) witnesses.
2. **Closed `spkLeakRedU` Runtime Phases (`§2`):**
   * Proves `hQOutSem` and `hPhases` (`Q_init = ⟨0, 0, 512, 0⟩`, `Q_step = ⟨0, 1, 512, 0⟩`,
     `Q_fin = ⟨0, 0, 512, 0⟩`) on `(dynSessionRAMRedsTight …).spk.spkLeakRedU` with zero open
     hypotheses.
3. **Tight + Inline-`.ptEq` `ExtOKCHaltOn`, `GenOKCHT`, & `GenCanonC` Helpers (`§3`):**
   * Upgrades `sessBasePtPrfQueryCodeTight` and `sessCoinBaseQueryCodeTight` to `QueryCodeOKOnHT` /
     `ExtOKCHaltOn` across all tags (`spqrChainAddEpochDomSer_nserIT`), and provides `GenOKCHT` +
     `GenCanonC` combinators for `hop2ExtCode` (`ExprPureOrTopPtEq`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.BankedSessionSpecsS1Base

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoVerification.E2E (Bytes fsRatchetCostBudgetN ratchetCostBudgetN
  ratchetFsAdapterBudgetN spkHopBudgetN spkLeakRedUBudgetN spkSwapHybridCount)
open CryptoVerification.E2E.Abstract (ptPrfAnsBudget ratchetCostBudgetA sessionCostSum
  sessionPrimCap sessionStepTimeMax sessionTimeH sessionWireMin)
open CryptoVerification.E2E.HeadlineSpk (spkLeakRedUAtomicProg)
open CryptoVerification.E2E.RAM (PtPrfG SessG advWire gameOf sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open SessionPrim (sessPrimSpec)
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec RAMCfg RAMMacros
  RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMWidthOK RAMWordWindow
  ShortAnsAt ansBudgetSum evalRAMPhase ramRunPhase restrictAnsAt stepFuel)
open _root_.MainSecurity.RAMBound (nativeWire ramQueryIOK ramTime ramTime0 ramTimeK)
open _root_.ReductionDsl (BV256 Comp CostedReduction Env Expr GameCodec Iface Ops PtT Sig Ty
  atomicSessionOps atomicSig coinOnlyIface extractPtPrfBaseIface extractPtPrfCodec)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length encode_bool_length
  lawfulBitCodec_bitVec lawfulBitCodec_bool)
open Computational.Proofs.ReductionDsl.OpQuery (PostLe TEmbed liftC_cost_le postC_get)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl sampRest sessIface sessTblL)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (shortAnsAt_sum_inl_iff
  shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Compile.CanonLoops (concreteCompileComp_canonOn_on
  concreteLoopCanonOK)
open Computational.Proofs.WordRAM.Compile.CanonQueries (GenCanonC QueryCodeCanonOn
  genCanon_bind genCanon_caseOpt genCanon_caseSum genCanon_ite genCanon_queryAt genCanon_ret
  genCanon_sample ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso
  ramPhaseCanonQueriesWhere_of_desSerOK_wireIso wireQDom_of_compQFit)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn QueryCodeOKOn)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compMFTbl)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode blockAt_cons_right blockAt_whole
  frameDiscipline_mono)
open Computational.Proofs.WordRAM.Compile.CompileRed (DesSerOK compilePhase phaseFuel phaseProg)
open Computational.Proofs.WordRAM.Compile.CompileSim (PhaseOKG RedGenOK1 compileRedB
  desSerOKG_of_desSerOK phaseOKG_of_genOKC wireEval_queriesWithin)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode compileExpr exprExtra exprLen
  exprReq)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (CompMapCfmCode QueryCode SampCode
  SampCodeOK asmExtCodeC concreteCompMapCfmCode concreteCompMapCfmCode_ok)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit (atomicSpqrStateSplitTbl)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW FrameDiscipline FrameRepr
  Repr gsupp numRegs regFp regHp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.Phase (DesOK DesPre Hmax InOK InvN LayoutOK Repr_valFitsW
  desStore_facts desStore_spec det_post fits_mono loadCfg pairLoadCode pairLoadCode_exec
  pairLoadCode_safe ramLoad_eq regLen regOut regSt regX serPreCode stStoreCode writeWords_input_lt)
open Computational.Proofs.WordRAM.Compile.PhaseSim (haltSnap)
open Computational.Proofs.WordRAM.Compile.Prims (Repr_stable SafeAll exec execs straight_spec)
open Computational.Proofs.WordRAM.Compile.Templates.Common (block_mono det_seq)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt BlockSpec)
open Computational.Proofs.WordRAM.Compile.QueryG (regQ)
open Computational.Proofs.WordRAM.Compile.ReSamp (cost_reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre compFitsW)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (GenOKT)
open Computational.Proofs.WordRAM.Compile.Touched.CompLoops (CompMapCfmOKHT SampCodeOKHT
  concreteCompMapCfmCode_okHT genCHT_bind genCHT_caseOpt genCHT_caseSum genCHT_foldM
  genCHT_ite genCHT_iter genCHT_query_on genCHT_sample)
open Computational.Proofs.WordRAM.Compile.Touched.ExprComp (asmExtOKCHaltOn genCHT_anyM
  genCHT_findM)
open Computational.Proofs.WordRAM.Compile.Touched.Inline.BlobEq (blobEqOp_OKT)
open Computational.Proofs.WordRAM.Compile.Touched.Native (NSerIT)
open Computational.Proofs.WordRAM.Compile.Touched.Queries (curveOpDomSer_t extractPtPrfChalSer_t
  grpOpDomSer_t ptDecDomSer_t ptEncDomSer_t samplePtDomSer_t spqrFlatOpDomSer_t symOpDomSer_t)
open Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt (CompOKGHT_ret ExtOKCHaltOn GenOKCHT
  PrimOKCHT QueryCodeOKOnHT)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR atomicSampCodeR_ok35')
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt (WCost wCost_mono
  wCost_of_guarded wCost_pure wCost_query_inr_bind)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_sessPrimQuery)
open Computational.Proofs.WordRAM.Link.BankedChainExec (bankSz)
open Computational.Proofs.WordRAM.Link.BankedChainStages (PhaseQSpec StagePhaseQBound
  stageQBufOKWhere stageQBufOKWhere_true_iff)
open Computational.Proofs.WordRAM.Link.BankedChainStep (PassAInMode)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt)
open Computational.Proofs.WordRAM.Link.TransducerCompose (simPrimAdv)
open Computational.Proofs.WordRAM.Native.DesCost (layK ndesTD)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SerI (NSerI)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl singleOracleSigma_encode_split
  spqrCod_adm)
open Computational.Proofs.WordRAM.Native.SessLayPt (layNoNatTag_sLayPt ptBitsOf ptBitsOf_spec
  sLayPt)
open Computational.Proofs.WordRAM.Native.SessQuerySer (curveOpDomSer curveOpDomSer_bits
  extractPtPrfChalSer extractPtPrfChalSer_bits extractPtPrfChalSer_bits_inr flatTimeConst
  grpOpDomSer grpOpDomSer_bits layNoNatTag lawful_wireBij_domCodec prefixedFlatSer_time_le
  ptDecDomSer ptDecDomSer_bits ptEncDomSer ptEncDomSer_bits regQ_ge13 sEnc_eq_aEnc samplePtDomSer
  samplePtDomSer_bits spqrFlatOpDomSer spqrFlatOpDomSer_bits spqrOpFlat symOpDomSer
  symOpDomSer_bits)
open Computational.Proofs.WordRAM.Session.BankedSessionCanonQ (spkPureRestQueryCode_canonOn
  stageQBufOK_of_spkPureRest)
open Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ (phaseOKG_wCost_ramRunPhase_q
  splitQWithin_restrictAnsAt_iff_wCost3 wCost_evalRAMPhase_wireIso wtStageExtra wtStageGame
  wtStagePrim)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecs (AllGameQueriesWhere
  sessAdv1Spec_hQOutSem_of_qGame_le sessPhaseTimeStd sessQueryMaxPtPrf)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynFig8XS)
open Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight (dynEpoch0Red_size_and_costs
  dynHop2CoinParamsTight dynHop2PrfRedKTier1_size_and_costs dynHop2PrgRedKTier1_size_and_costs
  dynHop2PtPrfParamsTight dynSessionRAMRedsTight dynSpkLeakRedTier1_size_and_costs
  dynUniformStartRed_size_and_costs)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (reSampQC)
open Computational.Proofs.WordRAM.Session.Fig8LiftCosts (postC_sessTbl_le_one)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (liftRestRed)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (compileRedB_reSampR dropSamplePtC_cost
  liftSessBaseRed liftSessCoinBaseRed pureToSessOps reSampEC sessBaseIface sessBaseReSampFn
  sessBaseReSampWireBij sessBaseWireBij sessCoinBaseIface sessCoinBaseReSampFn
  sessCoinBaseReSampWireBij sessCoinBaseWireBij sessRestReSampFn sessRestReSampWireBij withBaseSmp)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKitSpqr (spqrChainAddEpochDomSer
  spqrChainAddEpochDomSer_bits)
open Computational.Proofs.WordRAM.Session.OuterDFSimRedOps (pureOkOpB sessSpqrExtCode)
open Computational.Proofs.WordRAM.Session.SessionAllPrimCap (sessAllPrimCap
  shortAnsNonemptyAt_sessAllPrimCap)
open Computational.Proofs.WordRAM.Session.SessionTouchedClose (compileComp_sessPureExtCode_ok35HT
  nativeQueryPrimOKNPt_cap_HT nativeRC_finish_touched_lt nativeRC_handle_touched_lt
  nativeRC_init_touched_lt ramPhaseHaltsStepAt_mono_post_sess sessAtomicSampCodeR_ok35HT
  sessSpqrExtCode_genOKT_35 sessionRAMTimeMax_four_mul_lt_bankSize shortAnsNonemptyAt_ptPrf)
open Computational.Proofs.WordRAM.Session.SessionTouchedSlices (desSerOKG_nativeRC_finish
  desSerOKG_nativeRC_handle desSerOK_nativeRC_init flatPtCodecCode_desOKT_of_fits
  flatPtCodecCode_serNatOKPT ramPhaseHaltsStepAt_of_phaseOKG_q_wireIso
  spkPureRestExtCodeC_extOKCHaltOn_uncond spkPureRest_cod_le_cap spqrChainAddEpochDomSer_nserIT)
open Computational.Proofs.WordRAM.Session.SpkCompile (SessBaseRedParams SessCoinBaseRedParams
  coin_prim_domain compilePureRestAdv extractPtPrfBaseWireBij postLe_sessTblC ptPrf_primAdd_domain)
open Computational.Proofs.WordRAM.Session.SpkExtCode (SerNatOKP blockAt_finN_des blockAt_finN_ser
  blockAt_initN_des blockAt_initN_ser blockAt_stepN_des blockAt_stepN_ser
  desSerOK_initN finishPCN gen_of_exprGen_asmOn handlePCN initPCN nativeRC
  preReSampAtomicSampCode reSampEC_sessBase_eq reSampEC_sessCoinBase_eq reSampEC_sessRest_eq
  serHaltNat_spec sessInlineExtCode_extOKOn_false sessLiftOpPred sessPureExtCode)
open Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit (CompPE ExprPureOrTopPtEq
  compileRedB_withInlinePtEqEC_eq cost_unqueryPtEqC_bounds hop2ExtCode oPtEq ptBlobEqSpec
  ptEqTagBase? ptEqTagBase?_qCost ptEqTagCoin? ptEqTagCoin?_qCost unqueryPtEqR)
open Computational.Proofs.WordRAM.Session.SpkLeakUSim (flatPtCodecCode nativeWire_decodeOut
  sessRest_ptPrf_adm spkLeakRedUParams spkLeakUCap spkLeakUReSampProg spkLeakUReSampProg_eq
  spkPhaseSlack spkPureRestQueryCode spkPureRestQueryCode_okOn)
open Computational.Proofs.WordRAM.Session.SpkSessCodec (inOK_of_len_le sessGameCodecCode)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (sessBasePtPrfAnsPredTight
  sessBasePtPrfCapTight sessBasePtPrfCapTight_le sessBasePtPrfQueryCodeTight
  sessCoinBaseAnsPredTight sessCoinBaseCapTight sessCoinBaseCapTight_le
  sessCoinBaseQueryCodeTight spkOpCapTight)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (mkCapTagEntry nativeRC_reSampR_eq
  sessBasePtPrf_adm sessBasePtPrf_pair_split sessCoinBase_adm sessCoinBase_pair_split
  spkSessDelta spkSessDst spkSessFB spkSessHB spkSessRespCap spkSessTD spkSessTS spkSessXF
  spkSessXI spkSessXS)
open Computational.Proofs.WordRAM.Session.WireBijIso.WireIso (ofBij)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso)

/-! ## §1. `k_quad` Absorption (`sessionCostSum` / `sessionTimeH`), `s1` Outer-Fuel Bounds, & Regime A / B Witnesses -/

section CostAndFuelBounds

/-- `ratchetCostBudgetA (q + 2) (qep + 1)` dominates `25001 * 2 ^ 12 * (q + 3) ^ 2` across all `(qep, q)`. -/
theorem ratchetCostBudgetA_ge_quad (qep q : ℕ) :
    25001 * 2 ^ 12 * (q + 3) ^ 2 ≤ ratchetCostBudgetA (q + 2) (qep + 1) := by
  unfold ratchetCostBudgetA
  have hmfj : maxForwardJumps = 25000 := rfl
  rw [hmfj]
  have h1 : 25001 ≤ 25000 + (Nat.log 2 (qep + 1) + 1) := by omega
  have hq : q + 2 + 1 = q + 3 := by omega
  rw [hq]
  calc 25001 * 2 ^ 12 * (q + 3) ^ 2 = 2 ^ 12 * (q + 3) ^ 2 * 25001 := by ring
    _ ≤ 2 ^ 12 * (q + 3) ^ 2 * (25000 + (Nat.log 2 (qep + 1) + 1)) := Nat.mul_le_mul_left _ h1

/-- `sessionCostSum ℓ qep q` dominates `25001 * 2 ^ 12 * (q + 3) ^ 2` for all `(ℓ, qep, q)`. -/
theorem sessionCostSum_ge_quad_all (ℓ qep q : ℕ) :
    25001 * 2 ^ 12 * (q + 3) ^ 2 ≤ sessionCostSum ℓ qep q := by
  unfold sessionCostSum
  exact (ratchetCostBudgetA_ge_quad qep q).trans (by omega)

/-- **Closed `k_quad` absorption into `324864 * sessionCostSum` across ALL `(ℓ, qep, q)`**:
`25.125 * 2 ^ 40 * (q + 3) ^ 2 = 201 * 2 ^ 37 * (q + 3) ^ 2 ≤ 324864 * sessionCostSum ℓ qep q`. -/
theorem sessionCostSum_absorbs_kQuad (ℓ qep q : ℕ) :
    201 * 2 ^ 37 * (q + 3) ^ 2 ≤ 324864 * sessionCostSum ℓ qep q := by
  have hc := sessionCostSum_ge_quad_all ℓ qep q
  nlinarith

/-- **Closed 8-hop `k_quad` absorption into `sessionTimeH` across ALL `(ℓ, qep, q, T_A, n)`**:
`8 * (8 * 2 ^ 40 * (q + 3) ^ 2) ≤ sessionTimeH ℓ qep q T_A n`. -/
theorem sessionTimeH_absorbs_eight_hops_kQuad (ℓ qep q T_A n : ℕ) :
    8 * (8 * 2 ^ 40 * (q + 3) ^ 2) ≤ sessionTimeH ℓ qep q T_A n := by
  unfold sessionTimeH sessionStepTimeMax sessionPrimCap ramTime ramTimeK
  dsimp only
  have hc := sessionCostSum_ge_quad_all ℓ qep q
  calc 8 * (8 * 2 ^ 40 * (q + 3) ^ 2)
      = 32768 * 2 ^ 31 * (q + 3) ^ 2 := by ring
    _ ≤ 75003 * 2 ^ 31 * (q + 3) ^ 2 := Nat.mul_le_mul_right _ (by decide)
    _ = 3 * 2 ^ 19 * (25001 * 2 ^ 12 * (q + 3) ^ 2) := by ring
    _ ≤ 3 * 2 ^ 19 * sessionCostSum ℓ qep q := Nat.mul_le_mul_left _ hc
    _ = 8 * (2 ^ 16 * sessionCostSum ℓ qep q) + 2 ^ 17 * (8 * sessionCostSum ℓ qep q) := by ring
    _ ≤ _ := by omega

/-- Generic outer-fuel bound `tInit + q * tStep + tFin ≤ sessPhaseTimeStd ℓ q q c_map n` for any
1-stage Session transducer compiled with `sessGameCodecCode` and `(spkSessXI, spkSessXS, spkSessXF)`
whose lifted/unqueried phase costs are bounded by `60 * (2 ^ 29 * (q + 1))`. -/
theorem nativeRC_fuel_le_sessPhaseTimeStd {ℓ w n q c_map : ℕ} {Pt : Type} [BitCodec Pt]
    [Zero Pt] (hw0 : 0 < w) (_hℓ : ℓ < 10 ^ 6)
    {O : Ops (atomicSig ℓ Pt)} {ι κ : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {G : OracleSpec κ} {Cd : ReductionDsl.GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (E : ExtCode O) (EC : Computational.Proofs.WordRAM.Compile.CompCompile.ExtCodeC O I)
    (R' : CostedReduction O I G Cd rIn aIn aOut out)
    (hcI : R'.init.cost ≤ 60 * (2 ^ 29 * (q + 1)))
    (hcS : R'.handle.cost ≤ 60 * (2 ^ 29 * (q + 1)))
    (hcF : R'.finish.cost ≤ 60 * (2 ^ 22 * (q + 1))) :
    let cc := sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ)
    let rc := nativeRC E EC R' cc spkSessFB (spkSessHB n) spkSessDst
      (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n)
    let Tr := compileRedB 35 w E EC R' rc
    Tr.tInit + q * Tr.tStep + Tr.tFin ≤ sessPhaseTimeStd ℓ q q c_map n := by
  intro cc rc Tr
  dsimp only [Tr, compileRedB, Computational.Proofs.WordRAM.Compile.Transducer.mkTransducer,
    rc, nativeRC, initPCN, handlePCN, finishPCN, phaseFuel, cc, sessGameCodecCode]
  unfold spkSessTD spkSessTS spkSessRespCap spkSessXI spkSessXS spkSessXF sessPhaseTimeStd
  have hI_le : (1 + (256 * n + 32768 * ℓ + 2 ^ 22 + 5)) +
      (35 * R'.init.cost + (64 * n + 2 ^ 17 * ℓ + 2 ^ 38 * (q + 1))) +
      (7 + (2 + (128 * (128 * ℓ + 2 ^ 27) + 2 ^ 24))) + 1 ≤
      320 * n + 180224 * ℓ + 2 ^ 41 * (q + 2) := by linarith
  have hS_le : (256 * n + 32768 * ℓ + 2 ^ 22 + 5) +
      (35 * R'.handle.cost + (640 * n + 2 ^ 17 * ℓ + 2 ^ 39 * (q + 1))) +
      (7 + (2 + (128 * (128 * ℓ + 2 ^ 27) + 2 ^ 24))) + 1 ≤
      896 * n + 180224 * ℓ + 2 ^ 41 * (q + 2) := by linarith
  have hF_le : (256 * n + 32768 * ℓ + 2 ^ 22 + 5) +
      (35 * R'.finish.cost + (64 * n + 2 ^ 17 * ℓ + 2 ^ 32 * (q + 1))) +
      (3 + (2 + (128 * (128 * ℓ + 2 ^ 27) + 2 ^ 24))) + 1 ≤
      320 * n + 180224 * ℓ + 2 ^ 41 * (q + 2) := by linarith
  have hMulS := Nat.mul_le_mul_left q hS_le
  have hN : (640 + 896 * q) * n ≤ 1024 * (q + 1) * (n + 1) := by nlinarith
  have hL : (q + 2) * (180224 * ℓ) ≤ 2 ^ 24 * (q + 2) * (ℓ + 1) := by nlinarith
  have hQ : (q + 2) * (2 ^ 41 * (q + 2)) ≤ 8 * 2 ^ 40 * (q + 3) ^ 2 := by
    rw [Nat.pow_two]; nlinarith
  nlinarith

/-- Outer-fuel bound `tInit + (q + 1) * tStep + tFin ≤ sessPhaseTimeStd ℓ q (q + 1) c_map n`
for `spkLeakRedU`. -/
theorem spkLeakRedU_fuel_le_sessPhaseTimeStd {ℓ w n q c_map : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] (hw0 : 0 < w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    let Tr := compilePureRestAdv (extractPtPrfBaseWireBij ℓ Pt) w
      (spkLeakRedUParams ℓ n Pt C K Dh encPt encT decT lam w hw0)
      (spkLeakRedUAtomicProg (Pt := Pt) ℓ)
    Tr.tInit + (q + 1) * Tr.tStep + Tr.tFin ≤ sessPhaseTimeStd ℓ q (q + 1) c_map n := by
  intro Tr
  let R₀ := liftRestRed (withBaseSmp (extractPtPrfBaseIface ℓ Pt))
    (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
    (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
    (noStbl (withBaseSmp (extractPtPrfBaseIface ℓ Pt)))
    (sampRest ℓ Pt (PtPrfG Pt))
    (pureToSessOps C K Dh encPt encT decT lam (spkLeakRedUAtomicProg (Pt := Pt) ℓ))
  let f := sessRestReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
    (extractPtPrfBaseIface ℓ Pt) w hw0
  let R_rs := spkLeakUReSampProg ℓ Pt
    (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam) f
  have hR_rs : reSampR f R₀ = R_rs :=
    spkLeakUReSampProg_eq ℓ Pt C K Dh encPt encT decT lam w hw0
  have hcI : R₀.init.cost ≤ 20 := by
    have hEq : (reSampR f R₀).init.cost = R_rs.init.cost := congrArg (fun r => r.init.cost) hR_rs
    dsimp only [reSampR] at hEq; rw [cost_reSampC] at hEq; rw [hEq]
    exact Nat.le_of_ble_eq_true rfl
  have hcS : R₀.handle.cost ≤ 20 := by
    have hEq : (reSampR f R₀).handle.cost = R_rs.handle.cost := congrArg (fun r => r.handle.cost) hR_rs
    dsimp only [reSampR] at hEq; rw [cost_reSampC] at hEq; rw [hEq]
    exact Nat.le_of_ble_eq_true rfl
  have hcF : R₀.finish.cost ≤ 20 := by
    have hEq : (reSampR f R₀).finish.cost = R_rs.finish.cost := congrArg (fun r => r.finish.cost) hR_rs
    dsimp only [reSampR] at hEq; rw [cost_reSampC] at hEq; rw [hEq]
    exact Nat.le_of_ble_eq_true rfl
  let pU := spkLeakRedUParams ℓ n Pt C K Dh encPt encT decT lam w hw0
  change (compileRedB 35 w pU.E pU.EC R₀ pU.rc).tInit +
    (q + 1) * (compileRedB 35 w pU.E pU.EC R₀ pU.rc).tStep +
    (compileRedB 35 w pU.E pU.EC R₀ pU.rc).tFin ≤ _
  dsimp only [pU, spkLeakRedUParams, compileRedB,
    Computational.Proofs.WordRAM.Compile.Transducer.mkTransducer,
    nativeRC, initPCN, handlePCN, finishPCN, phaseFuel, flatPtCodecCode]
  set cI := R₀.init.cost
  set cS := R₀.handle.cost
  set cF := R₀.finish.cost
  clear_value cI cS cF
  unfold spkPhaseSlack sessPhaseTimeStd
  have hQ : (q + 3) * 2 ^ 36 ≤ 8 * 2 ^ 40 * (q + 3) ^ 2 := by rw [Nat.pow_two]; nlinarith
  have hN : 192 * (q + 3) * n ≤ 1024 * (q + 1 + 1) * (n + 1) := by nlinarith
  have hL : 6912 * (q + 3) * ℓ ≤ 2 ^ 24 * (q + 2) * (ℓ + 1) := by nlinarith
  nlinarith

/-- Concrete outer-fuel bounds `≤ sessPhaseTimeStd` for all 6 `s1` transducers on
`dynSessionRAMRedsTight`. -/
theorem dynSessionRAMRedsTight_s1_fuel_le {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    let hw0 := pos_of_ramWordWindow hWin
    let D := dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
    (D.spk.spkLeakRed.tInit + q * D.spk.spkLeakRed.tStep + D.spk.spkLeakRed.tFin ≤
      sessPhaseTimeStd ℓ q q (spkHopBudgetN q qep ℓ) n) ∧
    (D.spk.spkLeakRedU.tInit + (q + 1) * D.spk.spkLeakRedU.tStep + D.spk.spkLeakRedU.tFin ≤
      sessPhaseTimeStd ℓ q (q + 1) (spkLeakRedUBudgetN q) n) ∧
    (∀ j < spkSwapHybridCount,
      (D.spk.hop2PrgRedK j).tInit + q * (D.spk.hop2PrgRedK j).tStep + (D.spk.hop2PrgRedK j).tFin ≤
        sessPhaseTimeStd ℓ q q (spkHopBudgetN q qep ℓ) n) ∧
    (∀ j < spkSwapHybridCount,
      (D.spk.hop2PrfRedK j).tInit + q * (D.spk.hop2PrfRedK j).tStep + (D.spk.hop2PrfRedK j).tFin ≤
        sessPhaseTimeStd ℓ q q (spkHopBudgetN q qep ℓ) n) ∧
    (D.epoch0Red.tInit + q * D.epoch0Red.tStep + D.epoch0Red.tFin ≤
      sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n) ∧
    (D.uniformStartRed.tInit + q * D.uniformStartRed.tStep + D.uniformStartRed.tFin ≤
      sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n) := by
  intro hw0 D
  have hPostLeL : PostLe (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam) := fun o h => by
    have hp : (((sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam) o).get h).post.cost ≤ 1 := by
      rw [← postC_get h]; exact postC_sessTbl_le_one ℓ Pt _ C K Dh encPt encT decT lam o
    have hc := Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped.atomicSessionOps_cost_pos
      (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) o
    omega
  have hPostLeC := postLe_sessTblC ℓ Pt C K Dh encPt encT decT lam
  have hCostPos := fun o =>
    Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped.atomicSessionOps_cost_pos
      (ℓ := ℓ) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) o
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨_, hcI, hcS, hcF⟩ := dynSpkLeakRedTier1_size_and_costs (qep := qep) (q := q) hWin hW
      hℓ C K Dh encPt encT decT lam
    exact nativeRC_fuel_le_sessPhaseTimeStd hw0 hℓ _ _ _
      ((dropSamplePtC_cost _ _).le.trans ((liftC_cost_le hCostPos hPostLeL _).trans
        ((Nat.mul_le_mul_left 20 hcI).trans (by omega))))
      ((dropSamplePtC_cost _ _).le.trans ((liftC_cost_le hCostPos hPostLeL _).trans
        ((Nat.mul_le_mul_left 20 hcS).trans (by omega))))
      ((dropSamplePtC_cost _ _).le.trans ((liftC_cost_le hCostPos hPostLeL _).trans
        ((Nat.mul_le_mul_left 20 hcF).trans (by omega))))
  · exact spkLeakRedU_fuel_le_sessPhaseTimeStd hw0 C K Dh encPt encT decT lam
  · intro j hj
    obtain ⟨_, hcI, hcS, hcF⟩ := dynHop2PrgRedKTier1_size_and_costs (qep := qep) (q := q) hWin hW
      hℓ C K Dh encPt encT decT lam hj
    let R_b := liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam
      (Computational.Proofs.WordRAM.Session.DynIdsCompile.dynHop2PrgRedKTier1 (Pt := Pt) ℓ C K Dh
        encPt encT decT lam qep q j)
    have hEq : D.spk.hop2PrgRedK j = compileRedB 35 w
        (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w)
        (asmExtCodeC (preReSampAtomicSampCode rfl w hw0)
          (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)
          concreteCompMapCfmCode)
        (unqueryPtEqR ptEqTagCoin? R_b)
        (nativeRC _ _ (unqueryPtEqR ptEqTagCoin? R_b)
          (sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ))
          spkSessFB (spkSessHB n) spkSessDst (spkSessXI ℓ q n) (spkSessXS ℓ q n)
          (spkSessXF ℓ q n)) :=
      compileRedB_withInlinePtEqEC_eq ptEqTagCoin? ptEqTagCoin?_qCost _ R_b _ _ _ _ _ _ _
    rw [hEq]
    have h1I := (cost_unqueryPtEqC_bounds ptEqTagCoin? ptEqTagCoin?_qCost R_b.init).2
    have h1S := (cost_unqueryPtEqC_bounds ptEqTagCoin? ptEqTagCoin?_qCost R_b.handle).2
    have h1F := (cost_unqueryPtEqC_bounds ptEqTagCoin? ptEqTagCoin?_qCost R_b.finish).2
    have h2I : R_b.init.cost ≤
        20 * (Computational.Proofs.WordRAM.Session.DynIdsCompile.dynHop2PrgRedKTier1 (Pt := Pt)
          ℓ C K Dh encPt encT decT lam qep q j).init.cost := by
      dsimp only [R_b, liftSessCoinBaseRed, Computational.Proofs.ReductionDsl.OpQuery.liftRed]
      exact (dropSamplePtC_cost _ _).le.trans (liftC_cost_le hCostPos hPostLeC _)
    have h2S : R_b.handle.cost ≤
        20 * (Computational.Proofs.WordRAM.Session.DynIdsCompile.dynHop2PrgRedKTier1 (Pt := Pt)
          ℓ C K Dh encPt encT decT lam qep q j).handle.cost := by
      dsimp only [R_b, liftSessCoinBaseRed, Computational.Proofs.ReductionDsl.OpQuery.liftRed]
      exact (dropSamplePtC_cost _ _).le.trans (liftC_cost_le hCostPos hPostLeC _)
    have h2F : R_b.finish.cost ≤
        20 * (Computational.Proofs.WordRAM.Session.DynIdsCompile.dynHop2PrgRedKTier1 (Pt := Pt)
          ℓ C K Dh encPt encT decT lam qep q j).finish.cost := by
      dsimp only [R_b, liftSessCoinBaseRed, Computational.Proofs.ReductionDsl.OpQuery.liftRed]
      exact (dropSamplePtC_cost _ _).le.trans (liftC_cost_le hCostPos hPostLeC _)
    exact nativeRC_fuel_le_sessPhaseTimeStd hw0 hℓ _ _ _
      (h1I.trans ((Nat.mul_le_mul_left 3 (h2I.trans (Nat.mul_le_mul_left 20 hcI))).trans (by omega)))
      (h1S.trans ((Nat.mul_le_mul_left 3 (h2S.trans (Nat.mul_le_mul_left 20 hcS))).trans (by omega)))
      (h1F.trans ((Nat.mul_le_mul_left 3 (h2F.trans (Nat.mul_le_mul_left 20 hcF))).trans (by omega)))
  · intro j hj
    obtain ⟨_, hcI, hcS, hcF⟩ := dynHop2PrfRedKTier1_size_and_costs (qep := qep) (q := q) hWin hW
      hℓ C K Dh encPt encT decT lam hj
    let R_b := liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt)
      (Computational.Proofs.WordRAM.Session.DynIdsCompile.dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh
        encPt encT decT lam qep q j)
    have hEq : D.spk.hop2PrfRedK j = compileRedB 35 w
        (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w)
        (asmExtCodeC (preReSampAtomicSampCode rfl w hw0)
          (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)
          concreteCompMapCfmCode)
        (unqueryPtEqR ptEqTagBase? R_b)
        (nativeRC _ _ (unqueryPtEqR ptEqTagBase? R_b)
          (sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ))
          spkSessFB (spkSessHB n) spkSessDst (spkSessXI ℓ q n) (spkSessXS ℓ q n)
          (spkSessXF ℓ q n)) :=
      compileRedB_withInlinePtEqEC_eq ptEqTagBase? ptEqTagBase?_qCost _ R_b _ _ _ _ _ _ _
    rw [hEq]
    have h1I := (cost_unqueryPtEqC_bounds ptEqTagBase? ptEqTagBase?_qCost R_b.init).2
    have h1S := (cost_unqueryPtEqC_bounds ptEqTagBase? ptEqTagBase?_qCost R_b.handle).2
    have h1F := (cost_unqueryPtEqC_bounds ptEqTagBase? ptEqTagBase?_qCost R_b.finish).2
    have h2I : R_b.init.cost ≤
        20 * (Computational.Proofs.WordRAM.Session.DynIdsCompile.dynHop2PrfRedKTier1 (Pt := Pt)
          ℓ C K Dh encPt encT decT lam qep q j).init.cost := by
      dsimp only [R_b, liftSessBaseRed, Computational.Proofs.ReductionDsl.OpQuery.liftRed]
      exact (dropSamplePtC_cost _ _).le.trans (liftC_cost_le hCostPos hPostLeL _)
    have h2S : R_b.handle.cost ≤
        20 * (Computational.Proofs.WordRAM.Session.DynIdsCompile.dynHop2PrfRedKTier1 (Pt := Pt)
          ℓ C K Dh encPt encT decT lam qep q j).handle.cost := by
      dsimp only [R_b, liftSessBaseRed, Computational.Proofs.ReductionDsl.OpQuery.liftRed]
      exact (dropSamplePtC_cost _ _).le.trans (liftC_cost_le hCostPos hPostLeL _)
    have h2F : R_b.finish.cost ≤
        20 * (Computational.Proofs.WordRAM.Session.DynIdsCompile.dynHop2PrfRedKTier1 (Pt := Pt)
          ℓ C K Dh encPt encT decT lam qep q j).finish.cost := by
      dsimp only [R_b, liftSessBaseRed, Computational.Proofs.ReductionDsl.OpQuery.liftRed]
      exact (dropSamplePtC_cost _ _).le.trans (liftC_cost_le hCostPos hPostLeL _)
    exact nativeRC_fuel_le_sessPhaseTimeStd hw0 hℓ _ _ _
      (h1I.trans ((Nat.mul_le_mul_left 3 (h2I.trans (Nat.mul_le_mul_left 20 hcI))).trans (by omega)))
      (h1S.trans ((Nat.mul_le_mul_left 3 (h2S.trans (Nat.mul_le_mul_left 20 hcS))).trans (by omega)))
      (h1F.trans ((Nat.mul_le_mul_left 3 (h2F.trans (Nat.mul_le_mul_left 20 hcF))).trans (by omega)))
  · obtain ⟨_, hcI, hcS, hcF, _⟩ := dynEpoch0Red_size_and_costs (qep := qep) (q := q) hWin hW hℓ
      C K Dh encPt encT decT lam
    exact nativeRC_fuel_le_sessPhaseTimeStd hw0 hℓ _ _ _
      ((dropSamplePtC_cost _ _).le.trans ((liftC_cost_le hCostPos hPostLeC _).trans
        ((Nat.mul_le_mul_left 20 hcI).trans (by omega))))
      ((dropSamplePtC_cost _ _).le.trans ((liftC_cost_le hCostPos hPostLeC _).trans
        ((Nat.mul_le_mul_left 20 hcS).trans (by omega))))
      ((dropSamplePtC_cost _ _).le.trans ((liftC_cost_le hCostPos hPostLeC _).trans
        ((Nat.mul_le_mul_left 20 hcF).trans (by omega))))
  · obtain ⟨_, hcI, hcS, hcF, _⟩ := dynUniformStartRed_size_and_costs (qep := qep) (q := q) hWin hW
      hℓ C K Dh encPt encT decT lam
    exact nativeRC_fuel_le_sessPhaseTimeStd hw0 hℓ _ _ _
      ((dropSamplePtC_cost _ _).le.trans ((liftC_cost_le hCostPos hPostLeC _).trans
        ((Nat.mul_le_mul_left 20 hcI).trans (by omega))))
      ((dropSamplePtC_cost _ _).le.trans ((liftC_cost_le hCostPos hPostLeC _).trans
        ((Nat.mul_le_mul_left 20 hcS).trans (by omega))))
      ((dropSamplePtC_cost _ _).le.trans ((liftC_cost_le hCostPos hPostLeC _).trans
        ((Nat.mul_le_mul_left 20 hcF).trans (by omega))))

/-- Heap ceiling `< bankSz w` for `s1` `SessG ℓ` phases from `RAMWidthOK`. -/
theorem hmax_spkSess_le_bankSz {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    Hmax (spkSessHB n) (spkSessDelta ℓ q n) q + spkSessTS ℓ ≤ bankSz w := by
  have hBank := sessionRAMTimeMax_four_mul_lt_bankSize hWin.1 hW
  have hRat : 25001 * 2 ^ 12 * (q + 3) ^ 2 ≤ ratchetCostBudgetN (q + 2) (qep + 1) :=
    ratchetCostBudgetA_ge_quad qep q
  have hMax : 2 ^ 16 * (25001 * 2 ^ 12 * (q + 3) ^ 2) + 1024 * ((q + 2 + 1) * (n + 1)) ≤
      sessionRAMTimeMax ℓ qep q n := by
    unfold sessionRAMTimeMax ramTime ramTimeK ramQueryIOK ramTime0
    nlinarith
  unfold Hmax spkSessHB spkSessDelta spkSessTS spkSessRespCap bankSz
  unfold Computational.Proofs.WordRAM.Session.SessionTouchedClose.sessionBankSize at hBank
  set Q := (q + 3) ^ 2
  have hQ9 : 9 ≤ Q := by dsimp only [Q]; rw [Nat.pow_two]; nlinarith
  have hq_lin : q + 2 ≤ Q := by dsimp only [Q]; rw [Nat.pow_two]; nlinarith
  have hq_quad : (q + 2) * (q + 1) ≤ Q := by dsimp only [Q]; rw [Nat.pow_two]; nlinarith
  have h1 : (q + 2) * (1024 * n + 2 ^ 18 * ℓ + 2 ^ 41 * (q + 1)) =
      1024 * (q + 2) * n + (2 ^ 18 * ℓ) * (q + 2) + 2 ^ 41 * ((q + 2) * (q + 1)) := by ring
  have hℓ1 : 2 ^ 18 * ℓ ≤ 2 ^ 38 := by linarith
  have hA : (2 ^ 18 * ℓ) * (q + 2) ≤ 2 ^ 38 * Q := Nat.mul_le_mul hℓ1 hq_lin
  have hB : 2 ^ 41 * ((q + 2) * (q + 1)) ≤ 2 ^ 41 * Q := Nat.mul_le_mul_left _ hq_quad
  clear_value Q
  nlinarith

/-- Heap ceiling `< bankSz w` for `spkLeakRedU` phases from `RAMWidthOK`. -/
theorem hmax_spkLeakU_le_bankSz {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    Hmax 2048 (2 ^ 35 + 4 * spkPhaseSlack ℓ n) (q + 1) + (2 ^ 26 + spkPhaseSlack ℓ n) ≤
      bankSz w := by
  have hBank := sessionRAMTimeMax_four_mul_lt_bankSize hWin.1 hW
  have hRat : 25001 * 2 ^ 12 * (q + 3) ^ 2 ≤ ratchetCostBudgetN (q + 2) (qep + 1) :=
    ratchetCostBudgetA_ge_quad qep q
  have hMax : 2 ^ 16 * (25001 * 2 ^ 12 * (q + 3) ^ 2) + 1024 * ((q + 2 + 1) * (n + 1)) ≤
      sessionRAMTimeMax ℓ qep q n := by
    unfold sessionRAMTimeMax ramTime ramTimeK ramQueryIOK ramTime0
    nlinarith
  unfold Hmax spkPhaseSlack bankSz
  unfold Computational.Proofs.WordRAM.Session.SessionTouchedClose.sessionBankSize at hBank
  set Q := (q + 3) ^ 2
  have hQ9 : 9 ≤ Q := by dsimp only [Q]; rw [Nat.pow_two]; nlinarith
  have hq_lin : q + 3 ≤ Q := by dsimp only [Q]; rw [Nat.pow_two]; nlinarith
  have h1 : (q + 1 + 2) * (2 ^ 35 + 4 * (64 * (n + 36 * ℓ + 2 ^ 25))) =
      2 ^ 35 * (q + 3) + 256 * (q + 3) * n + (9216 * ℓ) * (q + 3) + 2 ^ 33 * (q + 3) := by ring
  have hℓ1 : 9216 * ℓ ≤ 2 ^ 34 := by linarith
  have hA : (9216 * ℓ) * (q + 3) ≤ 2 ^ 34 * Q := Nat.mul_le_mul hℓ1 hq_lin
  have hB : 2 ^ 35 * (q + 3) ≤ 2 ^ 35 * Q := Nat.mul_le_mul_left _ hq_lin
  have hC : 2 ^ 33 * (q + 3) ≤ 2 ^ 33 * Q := Nat.mul_le_mul_left _ hq_lin
  clear_value Q
  nlinarith

private theorem log2_le_of_lt_pow {x k : ℕ} (h : x < 2 ^ k) : Nat.log 2 x ≤ k := by
  by_cases hx0 : x = 0
  · subst hx0; simp
  · exact Nat.le_of_lt_succ
      (Nat.log_lt_of_lt_pow hx0
        (lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (Nat.le_succ k))))

/-- **Closed Regime A (`w = 64, ℓ = 1024, qep = 138, q = 138, n_red = 2 ^ 20`) witness** for the
amended `sessPhaseTimeStd` outer-fuel bound and `k_quad` absorption. -/
theorem sessPhaseTimeStd_witness_regimeA
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) (BitVec 256))
    (encPt : BitVec 256 → Bytes) (encT : BitVec 256 → PublicKey)
    (decT : PublicKey → Option (BitVec 256)) :
    let w := 64
    let ℓ := 1024
    let qep := 138
    let q := 138
    let n_red := 2 ^ 20
    let hWin : RAMWordWindow w := ⟨by decide, by decide⟩
    let hw0 := pos_of_ramWordWindow hWin
    let D := dynSessionRAMRedsTight ℓ (BitVec 256) C K Dh encPt encT decT 0 w hw0 n_red qep q
    RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red ∧
    201 * 2 ^ 37 * (q + 3) ^ 2 ≤ 324864 * sessionCostSum ℓ qep q ∧
    8 * (8 * 2 ^ 40 * (q + 3) ^ 2) ≤ sessionTimeH ℓ qep q 0 n_red ∧
    (D.spk.spkLeakRed.tInit + q * D.spk.spkLeakRed.tStep + D.spk.spkLeakRed.tFin ≤
      sessPhaseTimeStd ℓ q q (spkHopBudgetN q qep ℓ) n_red) ∧
    (D.spk.spkLeakRedU.tInit + (q + 1) * D.spk.spkLeakRedU.tStep + D.spk.spkLeakRedU.tFin ≤
      sessPhaseTimeStd ℓ q (q + 1) (spkLeakRedUBudgetN q) n_red) ∧
    (∀ j < spkSwapHybridCount,
      (D.spk.hop2PrgRedK j).tInit + q * (D.spk.hop2PrgRedK j).tStep + (D.spk.hop2PrgRedK j).tFin ≤
        sessPhaseTimeStd ℓ q q (spkHopBudgetN q qep ℓ) n_red) ∧
    (∀ j < spkSwapHybridCount,
      (D.spk.hop2PrfRedK j).tInit + q * (D.spk.hop2PrfRedK j).tStep + (D.spk.hop2PrfRedK j).tFin ≤
        sessPhaseTimeStd ℓ q q (spkHopBudgetN q qep ℓ) n_red) ∧
    (D.epoch0Red.tInit + q * D.epoch0Red.tStep + D.epoch0Red.tFin ≤
      sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red) ∧
    (D.uniformStartRed.tInit + q * D.uniformStartRed.tStep + D.uniformStartRed.tFin ≤
      sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red) := by
  have hW : RAMWidthOK 64 (2 * sessionRAMTimeMax 1024 138 138 (2 ^ 20)) (2 ^ 20) :=
    Computational.Proofs.WordRAM.Session.SessionTouchedClose.sessionTouched_witness_regimeA_w64.2.2.2.2.1
  have hWin : RAMWordWindow 64 := ⟨by decide, by decide⟩
  exact ⟨hW, sessionCostSum_absorbs_kQuad 1024 138 138,
    sessionTimeH_absorbs_eight_hops_kQuad 1024 138 138 0 (2 ^ 20),
    dynSessionRAMRedsTight_s1_fuel_le hWin hW (by decide) C K Dh encPt encT decT 0⟩

/-- **Closed Regime B (`w = 192, q = 2 ^ 30, qep = 2 ^ 30 + 5, ℓ = 0, n_red = 512`) witness**
for the amended `sessPhaseTimeStd` outer-fuel bound and `k_quad` absorption at `q = 2 ^ 30, n_red = 512`. -/
theorem sessPhaseTimeStd_witness_regimeB_q2pow30
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) (BitVec 256))
    (encPt : BitVec 256 → Bytes) (encT : BitVec 256 → PublicKey)
    (decT : PublicKey → Option (BitVec 256)) :
    let w := 192
    let ℓ := 0
    let q := 2 ^ 30
    let qep := 2 ^ 30 + 5
    let n_red := 512
    let hWin : RAMWordWindow w := ⟨by decide, by decide⟩
    let hw0 := pos_of_ramWordWindow hWin
    let D := dynSessionRAMRedsTight ℓ (BitVec 256) C K Dh encPt encT decT 0 w hw0 n_red qep q
    RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red ∧
    2 * (q + 1) + 25002 < 2 ^ 32 ∧
    201 * 2 ^ 37 * (q + 3) ^ 2 ≤ 324864 * sessionCostSum ℓ qep q ∧
    8 * (8 * 2 ^ 40 * (q + 3) ^ 2) ≤ sessionTimeH ℓ qep q 0 n_red ∧
    (D.spk.spkLeakRed.tInit + q * D.spk.spkLeakRed.tStep + D.spk.spkLeakRed.tFin ≤
      sessPhaseTimeStd ℓ q q (spkHopBudgetN q qep ℓ) n_red) ∧
    (D.spk.spkLeakRedU.tInit + (q + 1) * D.spk.spkLeakRedU.tStep + D.spk.spkLeakRedU.tFin ≤
      sessPhaseTimeStd ℓ q (q + 1) (spkLeakRedUBudgetN q) n_red) ∧
    (∀ j < spkSwapHybridCount,
      (D.spk.hop2PrgRedK j).tInit + q * (D.spk.hop2PrgRedK j).tStep + (D.spk.hop2PrgRedK j).tFin ≤
        sessPhaseTimeStd ℓ q q (spkHopBudgetN q qep ℓ) n_red) ∧
    (∀ j < spkSwapHybridCount,
      (D.spk.hop2PrfRedK j).tInit + q * (D.spk.hop2PrfRedK j).tStep + (D.spk.hop2PrfRedK j).tFin ≤
        sessPhaseTimeStd ℓ q q (spkHopBudgetN q qep ℓ) n_red) ∧
    (D.epoch0Red.tInit + q * D.epoch0Red.tStep + D.epoch0Red.tFin ≤
      sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red) ∧
    (D.uniformStartRed.tInit + q * D.uniformStartRed.tStep + D.uniformStartRed.tFin ≤
      sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red) := by
  have hLog1 : Nat.log 2 (2 ^ 30 + 5 + 1) ≤ 31 :=
    log2_le_of_lt_pow (by decide : 2 ^ 30 + 5 + 1 < 2 ^ 31)
  have hLog2 : Nat.log 2 (2 ^ 30 + 5) ≤ 31 :=
    log2_le_of_lt_pow (by decide : 2 ^ 30 + 5 < 2 ^ 31)
  have hLog3 : Nat.log 2 (2 ^ 30 + 1) ≤ 31 :=
    log2_le_of_lt_pow (by decide : 2 ^ 30 + 1 < 2 ^ 31)
  have hTimeLe : sessionRAMTimeMax 0 (2 ^ 30 + 5) (2 ^ 30) 512 ≤ 2 ^ 105 := by
    unfold sessionRAMTimeMax ramTime ramTimeK ramQueryIOK ramTime0
      fsRatchetCostBudgetN ratchetCostBudgetN ratchetFsAdapterBudgetN
      spkHopBudgetN spkLeakRedUBudgetN maxForwardJumps
    set L1 := Nat.log 2 (2 ^ 30 + 5 + 1)
    set L2 := Nat.log 2 (2 ^ 30 + 5)
    set L3 := Nat.log 2 (2 ^ 30 + 1)
    clear_value L1 L2 L3
    have hMin1 : min (2 ^ 12 * (2 ^ 30 + 2 + 1) ^ 2 * (25000 + (L1 + 1)))
        (2 ^ 14 * (2 ^ 30 + 2 + 1) ^ 2 +
          2 ^ 15 * (2 ^ 30 + 2 + 1) * (25000 + (L1 + 1))) ≤
        2 ^ 12 * (2 ^ 30 + 2 + 1) ^ 2 * 25032 :=
      (Nat.min_le_left _ _).trans (Nat.mul_le_mul_left _ (by omega))
    have hMin2 : min
        (2 ^ 10 * (2 ^ 30 + 1) ^ 2 + 2 ^ 9 * 25000 * (2 ^ 30 + 1) +
          2 ^ 8 * (2 ^ 30 + 1) * (L2 + 1))
        ((2 ^ 30 + 1) * (64 * (0 + 512) + 64 * (L3 + 1) +
          64 * (L2 + 1) + 2 ^ 9 * 25000)) ≤
        (2 ^ 30 + 1) * (64 * 512 + 64 * 32 + 64 * 32 + 2 ^ 9 * 25000) :=
      (Nat.min_le_right _ _).trans (Nat.mul_le_mul_left _ (by omega))
    linarith
  have hW : RAMWidthOK 192 (2 * sessionRAMTimeMax 0 (2 ^ 30 + 5) (2 ^ 30) 512) 512 := by
    unfold RAMWidthOK
    set T0 := sessionRAMTimeMax 0 (2 ^ 30 + 5) (2 ^ 30) 512
    clear_value T0
    have hPos : (2 * T0 + 512 + 1) * (192 + 1) ≠ 0 := by positivity
    have h4 : (2 * T0 + 512 + 1) * (192 + 1) < 2 ^ 192 :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (by linarith))
        (by decide : (2 * 2 ^ 105 + 512 + 1) * (192 + 1) < 2 ^ 192)
    exact Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow hPos h4)
  have hWin : RAMWordWindow 192 := ⟨by decide, by decide⟩
  exact ⟨hW, by decide,
    sessionCostSum_absorbs_kQuad 0 (2 ^ 30 + 5) (2 ^ 30),
    sessionTimeH_absorbs_eight_hops_kQuad 0 (2 ^ 30 + 5) (2 ^ 30) 0 512,
    dynSessionRAMRedsTight_s1_fuel_le hWin hW (by decide) C K Dh encPt encT decT 0⟩

end CostAndFuelBounds

/-! ## §2. Closed `spkLeakRedU` Runtime Phases (`hQOutSem ∧ hPhases`) -/

section SpkLeakRedUClosed

/-- Polymorphic-output `desSerOK_initN` retaining `dec p.1 = rd z.1` (for `paMode = .slotAIn 256`
on `spkLeakRedU`). -/
private theorem desSerOK_nativeRC_init_out {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S₀ G} {rIn aIn aOut out : Ty S₀}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (w : ℕ) (_hw0 : 0 < w) (M : RAMMacros) (enc : (b : S₀.Base) → S₀.den b → List Bool)
    (E : ExtCode O) (EC : ExtCodeC O I) (R : CostedReduction O I G Cd rIn aIn aOut out)
    (cc : CodecCode S₀) (FB HB dst xI xS xF Δ qFuel tB : ℕ)
    (hlB : (compileComp w E EC R.init [1] dst (1 + cc.desLen rIn + 5)).length = compLen E EC R.init)
    (InD : List Bool → rIn.denote → Prop) {β : Type} (rd : aIn.denote → β) (dec : List Bool → β)
    (Out : List Bool → aIn.denote → Prop)
    (hWH : Fits w (Hmax HB Δ qFuel + cc.tS)) (hL : LayoutOK FB HB dst (compReq E EC R.init))
    (hΔ : cc.tD + tB ≤ Δ)
    (hDes : DesOK (spec := wireSpec I) w M enc
      (compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).init R.init) 1
      (cc.desLen rIn) HB cc.tD rIn InD)
    (hser : SerNatOKP (spec := wireSpec I) w M enc
      (compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).init R.init)
      (1 + cc.desLen rIn + 5 + compLen E EC R.init + 7 + 2) (cc.serLen aIn) HB (Hmax HB Δ qFuel)
      cc.tS aIn (fun _ => True) (fun _ => True) Out)
    (hgA : ∀ bs r, Out bs r → dec bs = rd r)
    (bs : List Bool) (x : rIn.denote) (hin : InOK w HB bs) (hx : InD bs x) :
    DesSerOK I w M enc (nativeRC E EC R cc FB HB dst xI xS xF).init
      (compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).init R.init)
      (compLen E EC R.init) tB (RAMSnapshot.empty numRegs) bs (.prod aIn R.σ) (.cons x .nil) id
      (fun (p : List Bool × RAMSnapshot numRegs) (z : aIn.denote × R.σ.denote) =>
        dec p.1 = rd z.1 ∧ InvN w enc HB Δ qFuel R.σ qFuel p.2 z.2) := by
  let body := compileComp w E EC R.init [1] dst (1 + cc.desLen rIn + 5)
  let room := compReq E EC R.init
  let lB := compLen E EC R.init
  have hPinit : compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).init R.init =
      phaseProg (initPCN cc FB HB dst room xI lB rIn aIn) body := by
    dsimp only [compilePhase, nativeRC, initPCN, body, room, lB]
    refine congrArg (phaseProg _) (congrArg (compileComp w E EC R.init [1] dst) ?_)
    simp [cc.des_length, stStoreCode]; omega
  rw [hPinit] at hDes hser ⊢
  dsimp only [nativeRC]
  set P := phaseProg (initPCN cc FB HB dst room xI lB rIn aIn) body with hPdef
  set lD := cc.desLen rIn with hlD
  set lS := cc.serLen aIn with hlS
  have h0 : BlockAt P 0 ([.const regHp HB] ++ (cc.des rIn 1 ++ (stStoreCode FB ++ (body ++
      (pairLoadCode dst ++ (serPreCode ++ (cc.ser aIn (1 + lD + 5 + lB + 7 + 2) ++
        [.halt regOut regLen]))))))) := by
    rw [hPdef]; simp only [phaseProg, initPCN, List.append_assoc]; exact blockAt_whole _
  have h0a := blockAt_cons_right h0 (o' := 1) (by simp)
  have h1 := blockAt_cons_right h0a (o' := 1 + lD) (by simp [hlD, cc.des_length])
  have h2 := blockAt_cons_right h1 (o' := 1 + lD + 5) (by simp [stStoreCode])
  have h3 := blockAt_cons_right h2 (o' := 1 + lD + 5 + lB) (by dsimp only [body, lB, lD] at hlB ⊢; simp [hlB])
  have h4 := blockAt_cons_right h3 (o' := 1 + lD + 5 + lB + 7) (by simp [pairLoadCode])
  have hcHp : BlockAt P 0 [.const regHp HB] := h0.left
  have hst : BlockAt P (1 + lD) (stStoreCode FB) := h1.left
  have hld : BlockAt P (1 + lD + 5 + lB) (pairLoadCode dst) := h3.left
  have hpre : BlockAt P (1 + lD + 5 + lB + 7) serPreCode := h4.left
  obtain ⟨hdst, hHB0, hFB⟩ := hL
  set Hm := Hmax HB Δ qFuel
  have hk3 : Δ ≤ (qFuel + 2) * Δ := Nat.le_mul_of_pos_left _ (by omega)
  have hHm' : Hm = HB + (qFuel + 2) * Δ := rfl
  have hFm : Fits w Hm := fits_mono (by omega) hWH
  have hHBf : Fits w HB := fits_mono (by omega) hFm
  have hload := ramLoad_eq w HB (RAMSnapshot.empty numRegs) bs hin hHBf
  set c0 := loadCfg w (RAMSnapshot.empty numRegs) bs
  obtain ⟨gD, hD⟩ := hDes bs x hx
  have hDS := desStore_spec w M enc P 1 lD FB HB cc.tD rIn bs x (by simpa using hD)
    (by simpa using hst) (fits_mono (by omega) hFm)
  have hP1 := straight_spec (spec := wireSpec I) w M P [.const regHp HB] 0 hcHp
  have hConst : BlockSpec (spec := wireSpec I) w M P 0 1 (fun c => c = c0)
      (fun c c' => c' = execs [.const regHp HB] c) 1
      (fun c => pure (some (execs [.const regHp HB] c))) :=
    block_mono hP1 (fun _ _ _ => ⟨hHBf, trivial⟩) (fun _ _ _ _ _ h => h) le_rfl
  set cI := execs [.const regHp HB] c0
  have hA1 : cI.data.regs regHp = HB := by
    simp [cI, execs, exec, _root_.MainSecurity.RAMData.set, Function.update]
  have hA2 : cI.data.mem = c0.data.mem := by simp [cI, execs, exec, _root_.MainSecurity.RAMData.set]
  have hDpre : DesPre w HB cc.tD bs cI := by
    refine ⟨fun i hi => by rw [hA2]; exact writeWords_input_lt _ bs w i hi, hin.2, hHB0,
      by omega, ?_⟩
    rw [hA1]; exact fits_mono (by omega) hWH
  have hPref := det_seq (o := 0) (la := 1) hConst hDS (by rintro c - rfl - -; exact hDpre)
  obtain ⟨_, hDSpost, -⟩ := det_post hDS (c := cI) (by simp [cI, c0, loadCfg, execs, exec]) hDpre
  set cD := gD cI
  set c1 := execs (stStoreCode FB) cD
  obtain ⟨f1, f2, _, _, _, _, f7, _⟩ := desStore_facts w enc FB HB cc.tD rIn x cI hDSpost (by omega)
  have hHpI : cI.data.regs regHp = HB := by simp [cI, execs, exec]
  have hframe : FramePre w enc (.cons x .nil : Env [rIn]) [1] HB dst room tB c1 := by
    show FrameRepr w enc HB (c1.data.regs regHp) c1.data.mem (c1.data.regs regFp)
        (.cons x .nil) [1] ∧ (∀ o ∈ [1], o < dst) ∧ 0 < HB ∧
      c1.data.regs regFp + dst + room ≤ HB ∧ HB ≤ c1.data.regs regHp ∧
      Fits w (c1.data.regs regHp + tB) ∧ EnvFitsW w enc (.cons x .nil)
    rw [f1, f2]
    refine ⟨⟨f7, trivial⟩, ?_, hHB0, by omega, by omega, ?_,
      ⟨Repr_valFitsW w enc _ _ _ rIn x _ f7, trivial⟩⟩
    · intro o ho; simp at ho; omega
    · exact fits_mono (by omega) hFm
  have hL1 := straight_spec (spec := wireSpec I) w M P (pairLoadCode dst) (1 + lD + 5 + lB) hld
  have hlen7 : (pairLoadCode dst).length = 7 := rfl
  rw [hlen7] at hL1
  obtain ⟨tSH, hw', gH, _, hH⟩ := serHaltNat_spec (spec := wireSpec I) w M enc P
    (1 + lD + 5 + lB + 7) lS HB Hm cc.tS aIn (fun _ => True) (fun _ => True)
    (fun _ _ => trivial) Out hpre hser
  let FD : (aIn.prod R.σ).denote → RAMCfg numRegs → Prop := fun v c' =>
    FrameDiscipline w enc (aIn.prod R.σ) HB dst room tB c1 v c'
  have hFD : ∀ v c', FD v c' →
      c'.data.regs regFp = FB ∧ c'.data.regs regHp ≤ HB + Δ ∧
      SafeAll w (pairLoadCode dst) c' ∧
      Repr w enc HB ((execs (pairLoadCode dst) c').data.regs regHp)
        (execs (pairLoadCode dst) c').data.mem aIn v.1
        ((execs (pairLoadCode dst) c').data.regs regX) ∧
      Repr w enc HB (c'.data.regs regHp) c'.data.mem R.σ v.2
        ((execs (pairLoadCode dst) c').data.regs regSt) ∧
      HB ≤ c'.data.regs regHp := by
    intro v c' hv
    obtain ⟨d1, d2, d3, d4, _⟩ := hv
    have hpc1' : c1.data.regs regFp = FB := f1
    have hhc1 : c1.data.regs regHp = cD.data.regs regHp := f2
    simp only [hpc1', hhc1] at d1 d2 d3 d4
    obtain ⟨_, _, _, x3, x4⟩ := d4
    obtain ⟨e1, e2, e3, _, e5⟩ := pairLoadCode_exec dst c'
    refine ⟨d1, by omega, ?_, ?_, ?_, by omega⟩
    · refine pairLoadCode_safe w dst c' (fits_mono (by omega) hFm) ?_ ?_
      · rw [d1]; exact fits_mono (by omega) hFm
      · rw [d1]; exact fits_mono (by omega) hFm
    · rw [e1, e3, e5, d1]; exact x3
    · rw [e2, d1]; exact x4
  have hSfx := det_seq (block_mono hL1 (Pre' := fun c => ∃ v, FD v c)
      (fun c _ h => (hFD h.choose c h.choose_spec).2.2.1) (fun _ _ _ _ _ h => h) le_rfl) hH (by
    rintro c - ⟨v, hv⟩ - -
    obtain ⟨_, _, -, hR1, -, hHB⟩ := hFD v c hv
    obtain ⟨_, _, e3, _, _⟩ := pairLoadCode_exec dst c
    exact ⟨v.1, trivial, hR1, by rw [e3]; exact hHB, by rw [e3]; omega, hWH, trivial⟩)
  have hpl : (initPCN cc FB HB dst room xI lB rIn aIn).pre.length = 1 + (lD + 5) := by
    simp [initPCN, hlD, cc.des_length, stStoreCode]; omega
  have hsl : (initPCN cc FB HB dst room xI lB rIn aIn).suf.length = 7 + (2 + lS) := by
    simp [initPCN, hlS, cc.ser_length, pairLoadCode, serPreCode]; omega
  refine ⟨c0, 1 + (cc.tD + 5), 7 + tSH, hw',
    fun c => execs (stStoreCode FB) (gD (execs [.const regHp HB] c)),
    fun c => gH (execs (pairLoadCode dst) c), HB, fun c => ∃ v, FD v c, hload, le_rfl,
    by simp [initPCN]; omega, ?_, hframe, ?_, ?_⟩
  · rw [hpl]
    exact block_mono hPref (fun _ _ h => h) (fun _ _ _ _ _ _ => trivial) le_rfl
  · rw [hpl, hsl]
    exact block_mono hSfx (fun _ _ h => h) (fun _ _ _ _ _ _ => trivial) le_rfl
  · intro tm htm v c' hpc hv
    rw [hpl] at hpc
    have hv' : FD v c' := frameDiscipline_mono hv htm
    obtain ⟨_, _, -, hR1, hSt, hHB⟩ := hFD v c' hv'
    obtain ⟨_, _, e3, _, e5⟩ := pairLoadCode_exec dst c'
    have h1le : 1 * Δ ≤ (qFuel + 2) * Δ := Nat.mul_le_mul_right _ (by omega)
    obtain ⟨-, -, hHpost⟩ := (det_post hSfx (c := c') hpc ⟨v, hv'⟩).2
    obtain ⟨o1, o2, o3, o4, _, o6, o7⟩ :=
      hHpost v.1 trivial hR1 (by rw [e3]; exact hHB) (by rw [e3]; omega) hWH trivial
    refine ⟨⟨v, hv'⟩, o2, o3, hgA _ v.1 o1, ?_⟩
    simp only [InvN, haltSnap]
    rw [o4, e3, o6]
    refine ⟨hHB, by simp; omega, ?_⟩
    refine Repr_stable w enc (fun a _ ha => ?_) R.σ v.2 _ hSt
    rw [o7 a (by rw [e3]; exact ha), e5]

/-- Any zero-query computation (`WCost Ok (fun _ => 1) oa 0`) has `WCost Ok wt oa 0` for any
query-dependent weight `wt`. -/
theorem wCost_zero_of_unit {ι : Type} {spec : OracleSpec ι}
    {Ok : ∀ q : spec.Domain, spec.Range q → Prop} (wt : spec.Domain → ℕ)
    {α : Type} {oa : OracleComp (unifSpec + spec) α}
    (h : WCost Ok (fun _ => 1) oa 0) :
    WCost Ok wt oa 0 := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simp [WCost]
  | query_bind t mx ih =>
    simp only [WCost, construct_query_bind] at h ⊢
    rcases t with u | q
    · exact fun v => ih v (h v)
    · exact absurd h.1 (by decide)

private theorem wCost_wireEval_query_ret {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {J : Iface S T} {Ok : ∀ q : (wireSpec J).Domain, (wireSpec J).Range q → Prop}
    {wt : (wireSpec J).Domain → ℕ} {Γ : List (Ty S)} {u : Ty S}
    (g : J.Tag) (e : Expr O Γ (J.dom g)) (e' : Expr O (J.cod g :: Γ) u)
    (ρ : Env Γ) (rem : ℕ) (hle : wt ⟨g, e.eval ρ⟩ ≤ rem) :
    WCost Ok wt (wireEval (.bind (.query g e) (.ret e')) ρ) rem := by
  dsimp only [wireEval]
  exact (wCost_query_inr_bind (Ok := Ok) (wt := wt) (ob := fun x => pure (e'.eval (.cons x ρ)))
    ⟨g, e.eval ρ⟩).2 ⟨hle, fun y _ => wCost_pure (e'.eval (.cons y ρ)) _⟩

/-- **Unconditionally closed `hQOutSem ∧ hPhases` for `(dynSessionRAMRedsTight …).spk.spkLeakRedU`**
(`Q_init = ⟨0, 0, 512, 0⟩`, `Q_step = ⟨0, 1, 512, 0⟩`, `Q_fin = ⟨0, 0, 512, 0⟩`; `0` open hypotheses). -/
theorem dynSpkLeakRedU_s1RuntimePhases {ℓ w n_red qep q : ℕ}
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ := fun pq => sessAllPrimCap ℓ pq.1)
    (hbPrimLo : ∀ pq, sessAllPrimCap ℓ pq.1 ≤ bPrim pq) :
    let hw0 := pos_of_ramWordWindow hWin
    let D := dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n_red qep q
    let R_tr := D.spk.spkLeakRedU
    ((∀ pq a, a ∈ support (primImpl pq) → ShortAnsAt (sessPrimSpec ℓ Pt) bPrim pq a) →
      ∀ (A : BitVec 256 → OracleComp (unifSpec + PtPrfG Pt) Bool),
        (∀ a, IsQueryBoundP (A a) (fun q' => q'.isRight = true) (q + 1)) →
        (∀ a, AllGameQueriesWhere sessQueryMaxPtPrf (fun _ => True) (A a)) →
        ∀ (x dIn : Unit), (BitCodec.encode x).length ≤ 4096 →
          IsQueryBoundP
            (simulateQ (restrictAnsAt (spec := PtPrfG Pt) ptPrfAnsBudget)
              (simulateQ (simPrimAdv primImpl (PtPrfG Pt))
                (R_tr.evalKernel w RAMMacros.none
                  (advWire ℓ Pt (PtPrfG Pt) (gameOf (PtPrfG Pt)) dIn (0 : BitVec 256))
                  A x (q + 1))))
            (fun q' => q'.isRight = true) (q + 1)) ∧
    (∃ (tInit tStep tFin : ℕ) (Q_init Q_step Q_fin : PhaseQSpec)
      (Inv : Unit → ℕ → RAMSnapshot R_tr.r → Prop),
      tInit ≤ R_tr.tInit ∧
      (∀ gq : (PtPrfG Pt).Domain, True → (BitCodec.encode gq).length ≤ sessQueryMaxPtPrf →
        tStep ≤ stepFuel w R_tr.tStep R_tr.tStepK (gameOf (PtPrfG Pt)) gq) ∧
      tFin ≤ R_tr.tFin ∧
      tInit + (q + 1) * tStep + tFin ≤
        sessPhaseTimeStd ℓ q (q + 1) (spkLeakRedUBudgetN q) n_red ∧
      Q_init.qPrim + (q + 1) * Q_step.qPrim + Q_fin.qPrim ≤ spkLeakRedUBudgetN q ∧
      Q_init.qGame ≤ 4 ∧ Q_step.qGame ≤ 2 ∧ Q_fin.qGame ≤ 4 ∧
      Q_init.bPrimWords ≤ 512 ∧ Q_step.bPrimWords ≤ 512 ∧ Q_fin.bPrimWords ≤ 512 ∧
      Q_init.wPrimExtra + (q + 1) * Q_step.wPrimExtra + Q_fin.wPrimExtra ≤
        64 * spkLeakRedUBudgetN q + 4 * ((q + 1) + 1) * (n_red + 1) ∧
      (∀ x : Unit, (BitCodec.encode x).length ≤ 4096 →
        (RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + PtPrfG Pt) w R_tr.initP tInit Q_init.qTotal
          (bankSz w) (ansBudgetSum bPrim ptPrfAnsBudget)
          (fun s => ∀ a ∈ s, a < bankSz w)
          (fun aBits snap₀ =>
            (aBits.length = 256 ∧
              aBits = BitCodec.encode ((nativeWire (0 : BitVec 256)).decodeOut aBits)) ∧
            Inv x (q + 1) snap₀)
          (RAMSnapshot.empty R_tr.r) (BitCodec.encode x) ∧
         RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + PtPrfG Pt) w
           (stageQBufOKWhere (sessPrimSpec ℓ Pt) (PtPrfG Pt) sessQueryMaxPtPrf (fun _ => True))
           R_tr.initP tInit (ansBudgetSum bPrim ptPrfAnsBudget)
           (RAMSnapshot.empty R_tr.r) (BitCodec.encode x) ∧
         StagePhaseQBound (sessPrimSpec ℓ Pt) (PtPrfG Pt) w bPrim ptPrfAnsBudget
           R_tr.initP tInit Q_init (RAMSnapshot.empty R_tr.r) (BitCodec.encode x)) ∧
        (∀ (fuel : ℕ) (snap : RAMSnapshot R_tr.r),
          Inv x (fuel + 1) snap →
          ∀ gq : (PtPrfG Pt).Domain, True → (BitCodec.encode gq).length ≤ sessQueryMaxPtPrf →
            RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + PtPrfG Pt) w R_tr.handleP tStep Q_step.qTotal
              (bankSz w) (ansBudgetSum bPrim ptPrfAnsBudget)
              (fun s => ∀ a ∈ s, a < bankSz w)
              (fun outBits snap' =>
                outBits.length ≤ ptPrfAnsBudget gq ∧
                BitCodec.encode (⟨gq, (gameOf (PtPrfG Pt)).decR gq outBits⟩ :
                    Σ q', (PtPrfG Pt).Range q') =
                  BitCodec.encode gq ++ outBits ∧
                True ∧
                Inv x fuel snap')
              snap (BitCodec.encode gq) ∧
            RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + PtPrfG Pt) w
              (stageQBufOKWhere (sessPrimSpec ℓ Pt) (PtPrfG Pt) sessQueryMaxPtPrf (fun _ => True))
              R_tr.handleP tStep (ansBudgetSum bPrim ptPrfAnsBudget) snap (BitCodec.encode gq) ∧
            StagePhaseQBound (sessPrimSpec ℓ Pt) (PtPrfG Pt) w bPrim ptPrfAnsBudget
              R_tr.handleP tStep Q_step snap (BitCodec.encode gq)) ∧
        (∀ (fuel : ℕ) (snap : RAMSnapshot R_tr.r),
          Inv x fuel snap →
          ∀ b : Bool,
            RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + PtPrfG Pt) w R_tr.finishP tFin Q_fin.qTotal
              (bankSz w) (ansBudgetSum bPrim ptPrfAnsBudget)
              (fun s => ∀ a ∈ s, a < bankSz w)
              (fun _ _ => True) snap [b] ∧
            RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + PtPrfG Pt) w
              (stageQBufOKWhere (sessPrimSpec ℓ Pt) (PtPrfG Pt) sessQueryMaxPtPrf (fun _ => True))
              R_tr.finishP tFin (ansBudgetSum bPrim ptPrfAnsBudget) snap [b] ∧
            StagePhaseQBound (sessPrimSpec ℓ Pt) (PtPrfG Pt) w bPrim ptPrfAnsBudget
              R_tr.finishP tFin Q_fin snap [b]))) := by
  intro hw0 D R_tr
  obtain ⟨hPtLe, hPtEq⟩ := ptBitsOf_spec hPtFixed
  have hPt512 : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := fun p => (hPtEq p).trans_le hPtLe
  have hw64 : 64 ≤ w := hWin.1
  have hw192 : w ≤ 192 := hWin.2
  have h2pow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hFit256 : Fits w 256 := (show 256 < 2 ^ 64 by decide).trans_le h2pow64
  let sl := spkPhaseSlack ℓ n_red
  let B := Hmax 2048 (2 ^ 35 + 4 * sl) (q + 1) + (2 ^ 26 + sl)
  have hBank : B ≤ bankSz w := hmax_spkLeakU_le_bankSz hWin hℓ hWRAM
  have hdstB : 512 + 2 < B := by dsimp only [B]; unfold Hmax; omega
  have hWH : Fits w B := by
    have hB_le : B ≤ bankSz w := hBank
    have hBankLt : bankSz w < 2 ^ w := by
      unfold bankSz
      exact Nat.pow_lt_pow_right (by decide) (by omega)
    exact lt_of_le_of_lt hB_le hBankLt
  let f := sessRestReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
    (extractPtPrfBaseIface ℓ Pt) w hw0
  let wb := sessRestReSampWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
    (extractPtPrfBaseIface ℓ Pt) w hw0 (extractPtPrfBaseWireBij ℓ Pt)
  let _ := wb.domCodec
  let _ := wb.pairCodec
  let J_rs := reSampI
    (sessIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (withBaseSmp (extractPtPrfBaseIface ℓ Pt))) f
  let e : WireIso (wireSpec J_rs) (sessPrimSpec ℓ Pt + PtPrfG Pt) := ofBij wb
  let E := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
  let qc0 := spkPureRestQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0 spkLeakUCap
  let EC₀ := asmExtCodeC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (preReSampAtomicSampCode rfl w hw0) qc0 concreteCompMapCfmCode
  let EC := reSampEC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) f EC₀
  let R_rs := spkLeakUReSampProg ℓ Pt
    (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam) f
  let cc := flatPtCodecCode ℓ Pt w hw0 (2 ^ 26 + sl) (2 ^ 26 + sl)
  let rc := nativeRC E EC R_rs cc 512 2048 2 (2 ^ 32 + sl) (2 ^ 34 + sl) (2 ^ 32 + sl)
  let A : AnsPred J_rs := fun g' _ y =>
    (layEnc (aEnc ℓ Pt)
      (sLayPt ℓ Pt (J_rs.cod g')
        (adm_noTbl (J_rs.cod g')
          (sessRest_ptPrf_adm ℓ Pt C K Dh encPt encT decT lam w hw0 g')))
      y).length ≤ spkLeakUCap
  have hTeq : R_tr = compileRedB 35 w E EC R_rs rc := by
    let R₀ := liftRestRed (withBaseSmp (extractPtPrfBaseIface ℓ Pt))
      (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
      (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
      (noStbl (withBaseSmp (extractPtPrfBaseIface ℓ Pt)))
      (sampRest ℓ Pt (PtPrfG Pt))
      (pureToSessOps C K Dh encPt encT decT lam (spkLeakRedUAtomicProg (Pt := Pt) ℓ))
    change compileRedB 35 w E EC₀ R₀
      (nativeRC E EC₀ R₀ cc 512 2048 2 (2 ^ 32 + sl) (2 ^ 34 + sl) (2 ^ 32 + sl)) = _
    have hR_rs : R_rs = reSampR f R₀ :=
      (spkLeakUReSampProg_eq ℓ Pt C K Dh encPt encT decT lam w hw0).symm
    dsimp only [rc]; rw [hR_rs]; dsimp only [EC]
    rw [compileRedB_reSampR f,
        nativeRC_reSampR_eq f E EC₀ R₀ cc 512 2048 2 (2 ^ 32 + sl) (2 ^ 34 + sl) (2 ^ 32 + sl)]
  let ansW : (sessPrimSpec ℓ Pt + PtPrfG Pt).Domain → ℕ := ansBudgetSum bPrim ptPrfAnsBudget
  have hbPrimNE : ShortAnsNonemptyAt (sessPrimSpec ℓ Pt) bPrim :=
    shortAnsNonemptyAt_sessAllPrimCap hPt512 bPrim hbPrimLo
  have hNE : ShortAnsNonemptyAt (sessPrimSpec ℓ Pt + PtPrfG Pt) ansW := by
    rintro (pq | gq)
    · obtain ⟨a, ha⟩ := hbPrimNE pq
      exact ⟨a, (shortAnsAt_sum_inl_iff (sessPrimSpec ℓ Pt) (PtPrfG Pt) bPrim ptPrfAnsBudget pq a).2 ha⟩
    · obtain ⟨a, ha⟩ := shortAnsNonemptyAt_ptPrf (Pt := Pt) gq
      exact ⟨a, (shortAnsAt_sum_inr_iff (sessPrimSpec ℓ Pt) (PtPrfG Pt) bPrim ptPrfAnsBudget gq a).2 ha⟩
  have hCapFit : Fits w spkLeakUCap :=
    (show 2 ^ 25 + 2 ^ 20 < 2 ^ 64 by decide).trans_le h2pow64
  have hQC : QueryCodeOKOn (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_rs)
      w RAMMacros.none (aEnc ℓ Pt) A 35 (fun g => g = .inl (.inr (.inr ())))
      { gQ := qc0.gQ, lQ := qc0.lQ, rQ := qc0.rQ, XQ := qc0.XQ } :=
    spkPureRestQueryCode_okOn ℓ Pt hLaw hPtEq C K Dh encPt encT decT lam hw0 hCapFit RAMMacros.none
  have hSampOK : SampCodeOK (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_rs)
      w RAMMacros.none (aEnc ℓ Pt) A 35 (atomicSampCodeR (I := J_rs) w hw0 rfl) := by
    rw [← sEnc_eq_aEnc ℓ Pt]
    exact atomicSampCodeR_ok35' (I := J_rs) (qc := wb.domCodec) (ac := wb.pairCodec) A hw64 rfl
  have hGen : RedGenOK1 35 w RAMMacros.none (aEnc ℓ Pt)
      A E EC R_rs := by
    dsimp only [EC]; rw [reSampEC_sessRest_eq w hw0]
    exact gen_of_exprGen_asmOn E (atomicSampCodeR (I := J_rs) w hw0 rfl) _ concreteCompMapCfmCode
      (fun g => g = .inl (.inr (.inr ()))) R_rs
      (P := sessLiftOpPred (fun o => Computational.Proofs.WordRAM.Compile.CompMFTable.compMFOpB o = true))
      (fun e' he' => Computational.Proofs.WordRAM.Session.SpkExtCode.compileExpr_sessPureExtCode_ok
        hw64 (by decide) (by have := hWin.2; omega) e' he')
      hSampOK hQC (concreteCompMapCfmCode_ok le_rfl)
      ⟨⟨trivial, ⟨trivial, trivial⟩⟩, ⟨trivial, ⟨trivial, trivial⟩⟩, trivial⟩
      ⟨⟨trivial, trivial⟩, ⟨rfl, trivial⟩, trivial⟩ (by decide)
  have hXI : CompXB A E EC R_rs.init (fun _ => 10) := by
    dsimp only [EC]; rw [reSampEC_sessRest_eq w hw0]
    exact CompXB.bind _ _ (fun _ => 6) (fun _ => 4) (fun _ => 10)
      (CompXB.sample _ _ _ (fun _ => show 0 + 6 ≤ 6 by decide))
      (CompXB.ret _ _ (fun _ => show 0 ≤ 4 by decide))
      (fun _ => ⟨by decide, fun _ _ => by decide⟩)
  have hXS : CompXB A E EC R_rs.handle
      (fun ρ => qc0.XQ (.inl (.inr (.inr ()))) (ρ.get (.succ .zero)) + 10) := by
    dsimp only [EC]; rw [reSampEC_sessRest_eq w hw0]
    exact CompXB.bind _ _
      (fun ρ => qc0.XQ (.inl (.inr (.inr ()))) (ρ.get (.succ .zero)) + 6)
      (fun _ => 4)
      (fun ρ => qc0.XQ (.inl (.inr (.inr ()))) (ρ.get (.succ .zero)) + 10)
      (CompXB.query _ _ _ (fun ρ => by
        change 0 + (qc0.XQ (.inl (.inr (.inr ()))) (ρ.get (.succ .zero)) + 6) ≤
          qc0.XQ (.inl (.inr (.inr ()))) (ρ.get (.succ .zero)) + 6; omega))
      (CompXB.ret _ _ (fun _ => show 0 ≤ 4 by decide))
      (fun _ => ⟨by omega, fun _ _ => by omega⟩)
  have hXF : CompXB A E EC R_rs.finish (fun _ => 2) := by
    dsimp only [EC]; rw [reSampEC_sessRest_eq w hw0]
    exact CompXB.ret _ _ (fun _ => show 0 ≤ 2 by decide)
  have hGenI := hGen.init hXI
  have hGenS := hGen.handle hXS
  have hGenF := hGen.finish hXF
  let P_wire := ShortAnsAt (wireSpec J_rs) (ansW ∘ e.toQ)
  have hEC_HT := spkPureRestExtCodeC_extOKCHaltOn_uncond ℓ Pt hLaw hPtEq C K Dh encPt encT
    decT lam hw0 hw64 RAMMacros.none E P_wire
  have hGenI_HT := compileComp_sessPureExtCode_ok35HT P_wire hWin EC hEC_HT hXI
    ⟨trivial, ⟨trivial, trivial⟩⟩ ⟨trivial, trivial⟩
  have hGenS_HT := compileComp_sessPureExtCode_ok35HT P_wire hWin EC hEC_HT hXS
    ⟨trivial, ⟨trivial, trivial⟩⟩ ⟨rfl, trivial⟩
  have hGenF_HT := compileComp_sessPureExtCode_ok35HT P_wire hWin EC hEC_HT hXF trivial trivial
  let qBufW := stageQBufOKWhere (sessPrimSpec ℓ Pt) (PtPrfG Pt) sessQueryMaxPtPrf (fun _ => True)
  have hBufRest : ∀ x, True →
      qBufW (BitCodec.encode (⟨(.inl (.inr (.inr ())) : J_rs.Tag), x⟩ : (wireSpec J_rs).Domain)).length
        (BitCodec.encode (⟨(.inl (.inr (.inr ())) : J_rs.Tag), x⟩ : (wireSpec J_rs).Domain)) :=
    fun x _ => stageQBufOKWhere_true_iff.2 (stageQBufOK_of_spkPureRest hw0 hPtEq hPtLe x)
  have hQCCan := spkPureRestQueryCode_canonOn ℓ Pt hLaw hPtEq C K Dh encPt encT decT lam
    (B := 35) hw0 hCapFit P_wire (fun _ _ => True) qBufW (fun x _ => hBufRest x trivial)
  have hExtPure : Computational.Proofs.WordRAM.Compile.ExprCompileOn.ExtOKOn
      (fun _ => False) w RAMMacros.none (aEnc ℓ Pt) 35 E :=
    sessInlineExtCode_extOKOn_false (compMFTbl ℓ Pt w) (by decide)
  have hCanI : GenCanonC P_wire (fun _ _ => True) qBufW w (aEnc ℓ Pt) A 35
      (compileComp w E EC R_rs.init) (compLen E EC R_rs.init) (compReq E EC R_rs.init)
      (fun _ => 10) R_rs.init := by
    dsimp only [EC]; rw [reSampEC_sessRest_eq w hw0]
    exact concreteCompileComp_canonOn_on E (atomicSampCodeR (I := J_rs) w hw0 rfl) _
      hExtPure hSampOK hQCCan le_rfl (by have := hWin.2; omega)
      (by dsimp only [EC] at hXI; rwa [reSampEC_sessRest_eq w hw0] at hXI)
      ⟨trivial, ⟨trivial, trivial⟩⟩ ⟨trivial, trivial⟩
  have hCanS : GenCanonC P_wire (fun _ _ => True) qBufW w (aEnc ℓ Pt) A 35
      (compileComp w E EC R_rs.handle) (compLen E EC R_rs.handle) (compReq E EC R_rs.handle)
      (fun ρ => qc0.XQ (.inl (.inr (.inr ()))) (ρ.get (.succ .zero)) + 10) R_rs.handle := by
    dsimp only [EC]; rw [reSampEC_sessRest_eq w hw0]
    exact concreteCompileComp_canonOn_on E (atomicSampCodeR (I := J_rs) w hw0 rfl) _
      hExtPure hSampOK hQCCan le_rfl (by have := hWin.2; omega)
      (by dsimp only [EC] at hXS; rwa [reSampEC_sessRest_eq w hw0] at hXS)
      ⟨trivial, ⟨trivial, trivial⟩⟩ ⟨rfl, trivial⟩
  have hCanF : GenCanonC P_wire (fun _ _ => True) qBufW w (aEnc ℓ Pt) A 35
      (compileComp w E EC R_rs.finish) (compLen E EC R_rs.finish) (compReq E EC R_rs.finish)
      (fun _ => 2) R_rs.finish := by
    dsimp only [EC]; rw [reSampEC_sessRest_eq w hw0]
    exact concreteCompileComp_canonOn_on E (atomicSampCodeR (I := J_rs) w hw0 rfl) _
      hExtPure hSampOK hQCCan le_rfl (by have := hWin.2; omega)
      (by dsimp only [EC] at hXF; rwa [reSampEC_sessRest_eq w hw0] at hXF)
      trivial trivial
  have hLI : LayoutOK 512 2048 2 (compReq E EC R_rs.init) := by
    dsimp only [EC]; rw [reSampEC_sessRest_eq w hw0]
    exact ⟨by decide, by decide, Nat.le_of_ble_eq_true rfl⟩
  have hLS : LayoutOK 512 2048 2 (compReq E EC R_rs.handle) := by
    dsimp only [EC]; rw [reSampEC_sessRest_eq w hw0]
    exact ⟨by decide, by decide, Nat.le_of_ble_eq_true rfl⟩
  have hLF : LayoutOK 512 2048 2 (compReq E EC R_rs.finish) := by
    dsimp only [EC]; rw [reSampEC_sessRest_eq w hw0]
    exact ⟨by decide, by decide, Nat.le_of_ble_eq_true rfl⟩
  have hΔI : cc.tD + (35 * R_rs.init.cost + (2 ^ 32 + sl)) ≤ 2 ^ 35 + 4 * sl := by
    have hc : R_rs.init.cost ≤ 20 := Nat.le_of_ble_eq_true rfl
    change (2 ^ 26 + sl) + (35 * R_rs.init.cost + (2 ^ 32 + sl)) ≤ 2 ^ 35 + 4 * sl; omega
  have hΔS : cc.tD + (35 * R_rs.handle.cost + (2 ^ 34 + sl)) ≤ 2 ^ 35 + 4 * sl := by
    have hc : R_rs.handle.cost ≤ 20 := Nat.le_of_ble_eq_true rfl
    change (2 ^ 26 + sl) + (35 * R_rs.handle.cost + (2 ^ 34 + sl)) ≤ 2 ^ 35 + 4 * sl; omega
  have hΔF : cc.tD + (35 * R_rs.finish.cost + (2 ^ 32 + sl)) ≤ 2 ^ 35 + 4 * sl := by
    have hc : R_rs.finish.cost ≤ 20 := Nat.le_of_ble_eq_true rfl
    change (2 ^ 26 + sl) + (35 * R_rs.finish.cost + (2 ^ 32 + sl)) ≤ 2 ^ 35 + 4 * sl; omega
  have hPA : ∀ g x y, g = .inl (.inr (.inr ())) → P_wire ⟨g, x⟩ y → A g x y := by
    rintro g x y rfl _; exact spkPureRest_cod_le_cap ℓ Pt y
  have hFuelTot : R_tr.tInit + (q + 1) * R_tr.tStep + R_tr.tFin ≤
      sessPhaseTimeStd ℓ q (q + 1) (spkLeakRedUBudgetN q) n_red :=
    spkLeakRedU_fuel_le_sessPhaseTimeStd hw0 C K Dh encPt encT decT lam
  let Tr := compileRedB 35 w E EC R_rs rc
  let Q_init : PhaseQSpec := ⟨0, 0, 512, 0⟩
  let Q_step : PhaseQSpec := ⟨0, 1, 512, 0⟩
  let Q_fin : PhaseQSpec := ⟨0, 0, 512, 0⟩
  let Inv0 : ℕ → RAMSnapshot numRegs → Prop := fun k snap =>
    k ≤ q + 1 ∧ ∃ s : R_rs.σ.denote,
      InvN w (aEnc ℓ Pt) 2048 (2 ^ 35 + 4 * sl) (q + 1) R_rs.σ k snap s ∧
      ∀ a ∈ snap.touched, a < B
  have hMain : ∀ x : Unit, (BitCodec.encode x).length ≤ 4096 →
      (RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + PtPrfG Pt) w Tr.initP Tr.tInit Q_init.qTotal
        (bankSz w) ansW (fun s => ∀ a ∈ s, a < bankSz w)
        (fun aBits snap₀ =>
          (aBits.length = 256 ∧
            aBits = BitCodec.encode ((nativeWire (0 : BitVec 256)).decodeOut aBits)) ∧
          Inv0 (q + 1) snap₀)
        (RAMSnapshot.empty numRegs) (BitCodec.encode x) ∧
       RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + PtPrfG Pt) w qBufW
         Tr.initP Tr.tInit ansW (RAMSnapshot.empty numRegs) (BitCodec.encode x) ∧
       StagePhaseQBound (sessPrimSpec ℓ Pt) (PtPrfG Pt) w bPrim ptPrfAnsBudget
         Tr.initP Tr.tInit Q_init (RAMSnapshot.empty numRegs) (BitCodec.encode x)) ∧
      (∀ (fuel : ℕ) (snap : RAMSnapshot numRegs),
        Inv0 (fuel + 1) snap →
        ∀ gq : (PtPrfG Pt).Domain, True → (BitCodec.encode gq).length ≤ sessQueryMaxPtPrf →
          RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + PtPrfG Pt) w Tr.handleP Tr.tStep Q_step.qTotal
            (bankSz w) ansW (fun s => ∀ a ∈ s, a < bankSz w)
            (fun outBits snap' =>
              outBits.length ≤ ptPrfAnsBudget gq ∧
              BitCodec.encode (⟨gq, (gameOf (PtPrfG Pt)).decR gq outBits⟩ :
                  Σ q', (PtPrfG Pt).Range q') =
                BitCodec.encode gq ++ outBits ∧
              True ∧
              Inv0 fuel snap')
            snap (BitCodec.encode gq) ∧
          RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + PtPrfG Pt) w qBufW
            Tr.handleP Tr.tStep ansW snap (BitCodec.encode gq) ∧
          StagePhaseQBound (sessPrimSpec ℓ Pt) (PtPrfG Pt) w bPrim ptPrfAnsBudget
            Tr.handleP Tr.tStep Q_step snap (BitCodec.encode gq)) ∧
      (∀ (fuel : ℕ) (snap : RAMSnapshot numRegs),
        Inv0 fuel snap →
        ∀ b : Bool,
          RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + PtPrfG Pt) w Tr.finishP Tr.tFin Q_fin.qTotal
            (bankSz w) ansW (fun s => ∀ a ∈ s, a < bankSz w)
            (fun _ _ => True) snap [b] ∧
          RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + PtPrfG Pt) w qBufW
            Tr.finishP Tr.tFin ansW snap [b] ∧
          StagePhaseQBound (sessPrimSpec ℓ Pt) (PtPrfG Pt) w bPrim ptPrfAnsBudget
            Tr.finishP Tr.tFin Q_fin snap [b]) := by
    intro x _
    have hEncU : BitCodec.encode x = ([] : List Bool) := rfl
    refine ⟨?_, ?_, ?_⟩
    · -- 1. `init`
      rw [hEncU]
      have hDesIT := flatPtCodecCode_desOKT_of_fits (spec := wireSpec J_rs) hw0 hPtEq .unit rfl rfl
        RAMMacros.none (compilePhase w E EC rc.init R_rs.init) 1 2048
        (fun bs v => bs = [] ∧ v = ())
        (fun bs v ⟨hbs, hv⟩ => by
          subst hbs; subst hv
          have hNilLen : ([] : List Bool).length = 0 := rfl
          refine ⟨rfl, ?_, ?_⟩
          · rw [hNilLen]; exact Nat.two_pow_pos w
          · rw [hNilLen]
            dsimp only [ndesTD, sLayPt, layK, cc, sl, flatPtCodecCode, spkPhaseSlack]; omega)
        (by dsimp only [cc, sl, flatPtCodecCode, spkPhaseSlack]; omega)
        (blockAt_initN_des w E EC R_rs cc 512 2048 2 (2 ^ 32 + sl) (2 ^ 34 + sl) (2 ^ 32 + sl))
      have hlI := hGenI.1 [1] 2 (1 + cc.desLen .unit + 5)
      have hBlkSI := blockAt_initN_ser w E EC R_rs cc 512 2048 2 (2 ^ 32 + sl) (2 ^ 34 + sl)
        (2 ^ 32 + sl) hlI
      have hSerI0 := flatPtCodecCode_serNatOKPT (spec := wireSpec J_rs) hw0
        (BV256 (ℓ := ℓ) (Pt := Pt)) rfl RAMMacros.none (compilePhase w E EC rc.init R_rs.init) _ 0
        (Hmax 2048 (2 ^ 35 + 4 * sl) (q + 1)) (fun _ => True) (fun _ => True)
        (fun v _ => by
          have hFlatC : flatTimeConst (BV256 (ℓ := ℓ) (Pt := Pt)) [] = 18 := rfl
          have hLen : ((BV256 (ℓ := ℓ) (Pt := Pt)).bitCodec trivial).encode v =
              BitCodec.encode v := rfl
          rw [hFlatC, hLen, encode_bitVec_length]
          dsimp only [cc, sl, flatPtCodecCode, spkPhaseSlack]; omega)
        hBlkSI
      have hSerIHB := flatPtCodecCode_serNatOKPT (spec := wireSpec J_rs) hw0
        (BV256 (ℓ := ℓ) (Pt := Pt)) rfl RAMMacros.none (compilePhase w E EC rc.init R_rs.init) _
        2048 (Hmax 2048 (2 ^ 35 + 4 * sl) (q + 1)) (fun _ => True) (fun _ => True)
        (fun v _ => by
          have hFlatC : flatTimeConst (BV256 (ℓ := ℓ) (Pt := Pt)) [] = 18 := rfl
          have hLen : ((BV256 (ℓ := ℓ) (Pt := Pt)).bitCodec trivial).encode v =
              BitCodec.encode v := rfl
          rw [hFlatC, hLen, encode_bitVec_length]
          dsimp only [cc, sl, flatPtCodecCode, spkPhaseSlack]; omega)
        hBlkSI
      have hInI : InOK w 2048 [] := inOK_of_len_le (n := 0) hw0 le_rfl (Nat.two_pow_pos w) (by decide)
      have hDSI := desSerOK_nativeRC_init_out w hw0 RAMMacros.none (aEnc ℓ Pt) E EC R_rs cc 512 2048
        2 (2 ^ 32 + sl) (2 ^ 34 + sl) (2 ^ 32 + sl) (2 ^ 35 + 4 * sl) (q + 1)
        (35 * R_rs.init.cost + (2 ^ 32 + sl)) hlI
        (fun bs v => bs = [] ∧ v = ()) (fun r : BitVec 256 => BitCodec.encode r) id
        (fun bs r => bs = BitCodec.encode r)
        hWH hLI hΔI hDesIT.1 hSerIHB.toSerNatOKP (fun _ _ h => h) [] () hInI ⟨rfl, rfl⟩
      have hFitsI : compFitsW w (aEnc ℓ Pt) A R_rs.init (.cons () .nil) := by
        refine ⟨⟨trivial, fun v _ => ?_⟩, fun v _ => ⟨?_, trivial, trivial⟩⟩
        · let v' : BitVec 256 := v; change Fits w (BitCodec.encode v').length
          rw [encode_bitVec_length]; exact hFit256
        · let v' : BitVec 256 := v; change Fits w (BitCodec.encode v').length
          rw [encode_bitVec_length]; exact hFit256
      have hXIBnd : 10 ≤ 2 ^ 32 + sl := by dsimp only [sl]; unfold spkPhaseSlack; omega
      have hPOKI := phaseOKG_of_genOKC hGenI rc.init le_rfl (RAMSnapshot.empty numRegs) []
        (.cons () .nil) hXIBnd id _ (desSerOKG_of_desSerOK hDSI) hFitsI
      have hQFitI : Computational.Proofs.WordRAM.Compile.CompileSim.compQFit A
          (fun g _ => g = .inl (.inr (.inr ()))) R_rs.init (.cons () .nil) :=
        ⟨trivial, fun _ _ => trivial⟩
      have hHaltI : RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + PtPrfG Pt) w Tr.initP Tr.tInit
          Q_init.qTotal (bankSz w) ansW (fun s => ∀ a ∈ s, a < bankSz w)
          (fun aBits snap₀ =>
            (aBits.length = 256 ∧
              aBits = BitCodec.encode ((nativeWire (0 : BitVec 256)).decodeOut aBits)) ∧
            Inv0 (q + 1) snap₀)
          (RAMSnapshot.empty numRegs) [] := by
        have hStep0 := ramPhaseHaltsStepAt_of_phaseOKG_q_wireIso e hw0 (aEnc ℓ Pt) A
          (fun g _ => g = .inl (.inr (.inr ()))) Tr.initP Tr.tInit Q_init.qTotal B (bankSz w) ansW
          hNE hBank (RAMSnapshot.empty numRegs) [] R_rs.init (.cons () .nil) id _
          (fun aBits snap₀ =>
            (aBits.length = 256 ∧
              aBits = BitCodec.encode ((nativeWire (0 : BitVec 256)).decodeOut aBits)) ∧
            ∃ s : R_rs.σ.denote,
              InvN w (aEnc ℓ Pt) 2048 (2 ^ 35 + 4 * sl) (q + 1) R_rs.σ (q + 1) snap₀ s)
          hPOKI hQFitI hPA le_rfl
          (fun ho => nativeRC_init_touched_lt (WireIso.refl (wireSpec J_rs)) (ansW ∘ e.toQ)
            E EC R_rs cc 512 2048 2 (2 ^ 32 + sl) (2 ^ 34 + sl) (2 ^ 32 + sl) (2 ^ 35 + 4 * sl)
            (q + 1) le_rfl hWH hLI hΔI hDSI hInI ⟨rfl, rfl⟩ hDesIT (fun _ _ => trivial) hSerI0
            hXIBnd hGenI_HT hFitsI Tr.tInit hdstB ho)
          (fun aBits snap₀ v _ _ ⟨hout, hinv⟩ => by
            let r : BitVec 256 := v.1
            have hout' : aBits = BitCodec.encode r := hout
            refine ⟨⟨?_, ?_⟩, v.2, hinv⟩
            · rw [hout', encode_bitVec_length]
            · rw [hout', nativeWire_decodeOut (lawfulBitCodec_bitVec 256) (0 : BitVec 256) r])
        refine ramPhaseHaltsStepAt_mono_post_sess (sessPrimSpec ℓ Pt + PtPrfG Pt) ?_ hStep0
        exact fun _ _ h => h.1.2.elim fun s hinv => ⟨h.1.1, le_rfl, s, hinv, h.2⟩
      have hCanonI : RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + PtPrfG Pt) w qBufW
          Tr.initP Tr.tInit ansW (RAMSnapshot.empty numRegs) [] :=
        ramPhaseCanonQueriesWhere_of_desSerOK_wireIso e ansW w (aEnc ℓ Pt) A (fun _ _ => True)
          qBufW rc.init R_rs.init hCanI le_rfl (35 * R_rs.init.cost + (2 ^ 32 + sl))
          Tr.tInit (RAMSnapshot.empty numRegs) [] (.cons () .nil) (Nat.add_le_add_left hXIBnd _)
          id _ hFitsI
          (wireQDom_of_compQFit J_rs R_rs.init (.cons () .nil) ⟨trivial, fun _ _ => trivial⟩) hDSI
      have hQBI : StagePhaseQBound (sessPrimSpec ℓ Pt) (PtPrfG Pt) w bPrim ptPrfAnsBudget
          Tr.initP Tr.tInit Q_init (RAMSnapshot.empty numRegs) [] := by
        unfold StagePhaseQBound
        rw [splitQWithin_restrictAnsAt_iff_wCost3]
        have hWI0 : ∀ (wt : J_rs.Tag → ℕ),
            WCost (fun q' y => A q'.1 q'.2 y) (fun q' => wt q'.1)
              (wireEval R_rs.init (.cons () .nil)) 0 := fun wt =>
          wCost_of_guarded (fun q' y => A q'.1 q'.2 y) (fun _ _ _ _ h => h) _ 0
            (wireEval_queriesWithin A (fun g _ => g = .inl (.inr (.inr ()))) wt (fun _ => 0)
              R_rs.init (.cons () .nil) hQFitI)
        refine ⟨wCost_evalRAMPhase_wireIso e ansW wtStagePrim w Tr.initP Tr.tInit _ []
            (fun _ => 1) (fun _ _ => by dsimp only [wtStagePrim]; split <;> omega) 0
            (phaseOKG_wCost_ramRunPhase_q w (aEnc ℓ Pt) A _ Tr.initP Tr.tInit _ [] R_rs.init
              (.cons () .nil) id _ hPOKI P_wire hPA hQFitI _ 0 (hWI0 (fun _ => 1))),
          wCost_evalRAMPhase_wireIso e ansW (wtStageExtra w bPrim 512) w Tr.initP Tr.tInit _ []
            (fun q' => wtStageExtra w bPrim 512 (e.toQ q')) (fun _ _ => le_rfl) 0
            (phaseOKG_wCost_ramRunPhase_q w (aEnc ℓ Pt) A _ Tr.initP Tr.tInit _ [] R_rs.init
              (.cons () .nil) id _ hPOKI P_wire hPA hQFitI _ 0
              (wCost_zero_of_unit _ (hWI0 (fun _ => 1)))),
          wCost_evalRAMPhase_wireIso e ansW wtStageGame w Tr.initP Tr.tInit _ []
            (fun _ => 1) (fun _ _ => by dsimp only [wtStageGame]; split <;> omega) 0
            (phaseOKG_wCost_ramRunPhase_q w (aEnc ℓ Pt) A _ Tr.initP Tr.tInit _ [] R_rs.init
              (.cons () .nil) id _ hPOKI P_wire hPA hQFitI _ 0 (hWI0 (fun _ => 1)))⟩
      exact ⟨hHaltI, hCanonI, hQBI⟩
    · -- 2. `handle`
      intro fuel snap ⟨hkle, s, hinv, htch⟩ p _ _
      have hk : fuel < q + 1 := by omega
      have hpLen : (BitCodec.encode p).length ≤ 512 := hPt512 p
      have hInS : InOK w 2048 (BitCodec.encode p) :=
        inOK_of_len_le (n := 512) hw0 hpLen
          ((show 512 < 2 ^ 64 by decide).trans_le h2pow64) (by decide)
      have hDesST := flatPtCodecCode_desOKT_of_fits (spec := wireSpec J_rs) hw0 hPtEq
        (PtT (ℓ := ℓ) (Pt := Pt)) rfl rfl RAMMacros.none (compilePhase w E EC rc.step R_rs.handle)
        0 2048 (fun bs' v => bs' = BitCodec.encode v)
        (fun bs' v hv => by
          subst hv
          have hvLen : (BitCodec.encode v).length ≤ 512 := hPt512 v
          have hLayK : layK (sLayPt ℓ Pt (PtT (ℓ := ℓ) (Pt := Pt)) trivial) = 147 := rfl
          refine ⟨rfl, (show (BitCodec.encode v).length < 2 ^ 64 by omega).trans_le h2pow64, ?_⟩
          dsimp only [ndesTD, cc, sl, flatPtCodecCode, spkPhaseSlack]; rw [hLayK]; omega)
        (by dsimp only [cc, sl, flatPtCodecCode, spkPhaseSlack]; omega)
        (blockAt_stepN_des w E EC R_rs cc 512 2048 2 (2 ^ 32 + sl) (2 ^ 34 + sl) (2 ^ 32 + sl))
      have hlS := hGenS.1 [0, 1] 2 (cc.desLen (extractPtPrfCodec ℓ Pt).Q + 5)
      have hBlkSS := blockAt_stepN_ser w E EC R_rs cc 512 2048 2 (2 ^ 32 + sl) (2 ^ 34 + sl)
        (2 ^ 32 + sl) hlS
      have hSerS0 := flatPtCodecCode_serNatOKPT (spec := wireSpec J_rs) hw0
        (BV256 (ℓ := ℓ) (Pt := Pt)) rfl RAMMacros.none (compilePhase w E EC rc.step R_rs.handle) _ 0
        (Hmax 2048 (2 ^ 35 + 4 * sl) (q + 1)) (fun _ => True) (fun _ => True)
        (fun v _ => by
          have hFlatC : flatTimeConst (BV256 (ℓ := ℓ) (Pt := Pt)) [] = 18 := rfl
          have hLen : ((BV256 (ℓ := ℓ) (Pt := Pt)).bitCodec trivial).encode v =
              BitCodec.encode v := rfl
          rw [hFlatC, hLen, encode_bitVec_length]
          dsimp only [cc, sl, flatPtCodecCode, spkPhaseSlack]; omega)
        hBlkSS
      have hSerSHB := flatPtCodecCode_serNatOKPT (spec := wireSpec J_rs) hw0
        (BV256 (ℓ := ℓ) (Pt := Pt)) rfl RAMMacros.none (compilePhase w E EC rc.step R_rs.handle) _
        2048 (Hmax 2048 (2 ^ 35 + 4 * sl) (q + 1)) (fun _ => True)
        (fun c => Repr w (aEnc ℓ Pt) 2048 (c.data.regs regHp) c.data.mem (extractPtPrfCodec ℓ Pt).Q p
          (c.data.mem (512 + 1)))
        (fun v _ => by
          have hFlatC : flatTimeConst (BV256 (ℓ := ℓ) (Pt := Pt)) [] = 18 := rfl
          have hLen : ((BV256 (ℓ := ℓ) (Pt := Pt)).bitCodec trivial).encode v =
              BitCodec.encode v := rfl
          rw [hFlatC, hLen, encode_bitVec_length]
          dsimp only [cc, sl, flatPtCodecCode, spkPhaseSlack]; omega)
        hBlkSS
      have hDSS := desSerOKG_nativeRC_handle w RAMMacros.none (aEnc ℓ Pt) A E EC R_rs cc 512 2048 2
        (2 ^ 32 + sl) (2 ^ 34 + sl) (2 ^ 32 + sl) (2 ^ 35 + 4 * sl) (q + 1)
        (35 * R_rs.handle.cost + (2 ^ 34 + sl)) hlS
        (fun bs' v => bs' = BitCodec.encode v) (fun r : BitVec 256 => BitCodec.encode r) id
        (fun _ => True) (fun bs' r => bs' = BitCodec.encode r)
        hWH hLS hΔS hDesST.1 fuel hk snap s hinv (BitCodec.encode p) p hInS rfl
        (fun _ _ => trivial) hSerSHB.toSerNatOKP (fun _ _ _ h => h)
      have hXS_le : qc0.XQ (.inl (.inr (.inr ()))) p + 10 ≤ 2 ^ 34 + sl := by
        dsimp only [qc0, spkPureRestQueryCode]
        have hencInr : (BitCodec.encode (.inr p : (sessPrimSpec ℓ Pt + PtPrfG Pt).Domain)).length =
            (BitCodec.encode p).length + 1 := by
          rw [Computational.Proofs.MainSecurity.BitCodecProofs.encode_sum_inr, List.length_cons]
        have hSerTime : (extractPtPrfChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true]).time p ≤
            48 * ((BitCodec.encode p).length + 1) + flatTimeConst (PtT (ℓ := ℓ) (Pt := Pt)) [] := by
          have ht := prefixedFlatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13 [true]
            (PtT (ℓ := ℓ) (Pt := Pt)) rfl p
          rw [← extractPtPrfChalSer, extractPtPrfChalSer_bits] at ht
          simpa using ht
        have hFlatC : flatTimeConst (PtT (ℓ := ℓ) (Pt := Pt)) [] = 18 := rfl
        have hLayK : layK (sLayPt ℓ Pt (BV256 (ℓ := ℓ) (Pt := Pt)) trivial) = 147 := rfl
        dsimp only [ndesTD, spkLeakUCap, sl]; unfold spkPhaseSlack
        rw [hencInr, hLayK]; rw [hFlatC] at hSerTime; omega
      have hFitsS : compFitsW w (aEnc ℓ Pt) A R_rs.handle (.cons s (.cons p .nil)) := by
        refine ⟨⟨trivial, fun y _ => ?_⟩, fun y _ => ⟨?_, trivial, trivial⟩⟩
        · let y' : BitVec 256 := y; change Fits w (BitCodec.encode y').length
          rw [encode_bitVec_length]; exact hFit256
        · let y' : BitVec 256 := y; change Fits w (BitCodec.encode y').length
          rw [encode_bitVec_length]; exact hFit256
      have hPOKS := phaseOKG_of_genOKC hGenS rc.step le_rfl snap (BitCodec.encode p)
        (.cons s (.cons p .nil)) hXS_le id _ hDSS hFitsS
      have hQFitS : Computational.Proofs.WordRAM.Compile.CompileSim.compQFit A
          (fun g _ => g = .inl (.inr (.inr ()))) R_rs.handle (.cons s (.cons p .nil)) :=
        ⟨rfl, fun _ _ => trivial⟩
      have hHaltS : RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + PtPrfG Pt) w Tr.handleP Tr.tStep
          Q_step.qTotal (bankSz w) ansW (fun s => ∀ a ∈ s, a < bankSz w)
          (fun outBits snap' =>
            outBits.length ≤ ptPrfAnsBudget p ∧
            BitCodec.encode (⟨p, (gameOf (PtPrfG Pt)).decR p outBits⟩ :
                Σ q', (PtPrfG Pt).Range q') =
              BitCodec.encode p ++ outBits ∧
            True ∧ Inv0 fuel snap')
          snap (BitCodec.encode p) := by
        have hStep0 := ramPhaseHaltsStepAt_of_phaseOKG_q_wireIso e hw0 (aEnc ℓ Pt) A
          (fun g _ => g = .inl (.inr (.inr ()))) Tr.handleP Tr.tStep Q_step.qTotal B (bankSz w)
          ansW hNE hBank snap (BitCodec.encode p) R_rs.handle (.cons s (.cons p .nil)) id _
          (fun outBits snap' =>
            outBits.length ≤ ptPrfAnsBudget p ∧
            BitCodec.encode (⟨p, (gameOf (PtPrfG Pt)).decR p outBits⟩ :
                Σ q', (PtPrfG Pt).Range q') =
              BitCodec.encode p ++ outBits ∧
            ∃ s' : R_rs.σ.denote,
              InvN w (aEnc ℓ Pt) 2048 (2 ^ 35 + 4 * sl) (q + 1) R_rs.σ fuel snap' s')
          hPOKS hQFitS hPA le_rfl
          (fun ho => nativeRC_handle_touched_lt (WireIso.refl (wireSpec J_rs)) (ansW ∘ e.toQ)
            E EC R_rs cc 512 2048 2 (2 ^ 32 + sl) (2 ^ 34 + sl) (2 ^ 32 + sl) (2 ^ 35 + 4 * sl)
            (q + 1) le_rfl hWH hLS hΔS hk ⟨hinv, htch⟩ hDSS hInS rfl hDesST
            (fun _ h => h) (fun _ _ _ => trivial) (fun _ _ => trivial) hSerS0 hXS_le hGenS_HT hFitsS
            Tr.tStep hdstB ho)
          (fun outBits snap' v _ _ ⟨hout, hinv'⟩ => by
            let r : BitVec 256 := v.1
            have hout' : outBits = BitCodec.encode r := hout
            refine ⟨?_, ?_, v.2, hinv'⟩
            · rw [hout', encode_bitVec_length]; unfold ptPrfAnsBudget; decide
            · rw [hout']
              have hdec : (gameOf (PtPrfG Pt)).decR p (BitCodec.encode r) = r :=
                nativeWire_decodeOut (lawfulBitCodec_bitVec 256) (0 : BitVec 256) r
              rw [hdec]; exact singleOracleSigma_encode_split p r)
        refine ramPhaseHaltsStepAt_mono_post_sess (sessPrimSpec ℓ Pt + PtPrfG Pt) ?_ hStep0
        exact fun _ _ h => h.1.2.2.elim fun s' hinv' =>
          ⟨h.1.1, h.1.2.1, trivial, Nat.le_of_lt hk, s', hinv', h.2⟩
      have hCanonS : RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + PtPrfG Pt) w qBufW
          Tr.handleP Tr.tStep ansW snap (BitCodec.encode p) :=
        ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso e ansW w (aEnc ℓ Pt) A (fun _ _ => True)
          qBufW rc.step R_rs.handle hCanS le_rfl (35 * R_rs.handle.cost + (2 ^ 34 + sl))
          Tr.tStep snap (BitCodec.encode p) (.cons s (.cons p .nil)) (Nat.add_le_add_left hXS_le _)
          id _ hFitsS (wireQDom_of_compQFit J_rs R_rs.handle _ ⟨trivial, fun _ _ => trivial⟩) hDSS
      have hQBS : StagePhaseQBound (sessPrimSpec ℓ Pt) (PtPrfG Pt) w bPrim ptPrfAnsBudget
          Tr.handleP Tr.tStep Q_step snap (BitCodec.encode p) := by
        unfold StagePhaseQBound
        rw [splitQWithin_restrictAnsAt_iff_wCost3]
        have hToQInr : e.toQ ⟨(.inl (.inr (.inr ())) : J_rs.Tag), p⟩ = Sum.inr p := rfl
        refine ⟨wCost_evalRAMPhase_wireIso e ansW wtStagePrim w Tr.handleP Tr.tStep snap
            (BitCodec.encode p) (fun q' => wtStagePrim (e.toQ q')) (fun _ _ => le_rfl) 0
            (phaseOKG_wCost_ramRunPhase_q w (aEnc ℓ Pt) A _ Tr.handleP Tr.tStep snap
              (BitCodec.encode p) R_rs.handle (.cons s (.cons p .nil)) id _ hPOKS P_wire hPA hQFitS
              _ 0
              (wCost_wireEval_query_ret (J := J_rs) (Sum.inl (Sum.inr (Sum.inr ())))
                (.var (.succ .zero)) (.pair (.var .zero) .unit) (.cons s (.cons p .nil)) 0
                (by change wtStagePrim (e.toQ ⟨.inl (.inr (.inr ())), p⟩) ≤ 0; rw [hToQInr]; rfl))),
          wCost_evalRAMPhase_wireIso e ansW (wtStageExtra w bPrim 512) w Tr.handleP Tr.tStep snap
            (BitCodec.encode p) (fun q' => wtStageExtra w bPrim 512 (e.toQ q'))
            (fun _ _ => le_rfl) 0
            (phaseOKG_wCost_ramRunPhase_q w (aEnc ℓ Pt) A _ Tr.handleP Tr.tStep snap
              (BitCodec.encode p) R_rs.handle (.cons s (.cons p .nil)) id _ hPOKS P_wire hPA hQFitS
              _ 0
              (wCost_wireEval_query_ret (J := J_rs) (Sum.inl (Sum.inr (Sum.inr ())))
                (.var (.succ .zero)) (.pair (.var .zero) .unit) (.cons s (.cons p .nil)) 0
                (by change wtStageExtra w bPrim 512 (e.toQ ⟨.inl (.inr (.inr ())), p⟩) ≤ 0
                    rw [hToQInr]; rfl))),
          wCost_evalRAMPhase_wireIso e ansW wtStageGame w Tr.handleP Tr.tStep snap
            (BitCodec.encode p) (fun q' => wtStageGame (e.toQ q')) (fun _ _ => le_rfl) 1
            (phaseOKG_wCost_ramRunPhase_q w (aEnc ℓ Pt) A _ Tr.handleP Tr.tStep snap
              (BitCodec.encode p) R_rs.handle (.cons s (.cons p .nil)) id _ hPOKS P_wire hPA hQFitS
              _ 1
              (wCost_wireEval_query_ret (J := J_rs) (Sum.inl (Sum.inr (Sum.inr ())))
                (.var (.succ .zero)) (.pair (.var .zero) .unit) (.cons s (.cons p .nil)) 1
                (by change wtStageGame (e.toQ ⟨.inl (.inr (.inr ())), p⟩) ≤ 1; rw [hToQInr]; rfl)))⟩
      exact ⟨hHaltS, hCanonS, hQBS⟩
    · -- 3. `finish`
      intro fuel snap ⟨hkle, s, hinv, htch⟩ b
      have hEncB : ([b] : List Bool) = BitCodec.encode b := rfl
      rw [hEncB]
      have hFit1 : Fits w 1 := (show 1 < 2 ^ 64 by decide).trans_le h2pow64
      have hInF : InOK w 2048 (BitCodec.encode b) :=
        inOK_of_len_le (n := 1) hw0 (by rw [encode_bool_length]) hFit1 (by decide)
      have hDesFT := flatPtCodecCode_desOKT_of_fits (spec := wireSpec J_rs) hw0 hPtEq .bool rfl rfl
        RAMMacros.none (compilePhase w E EC rc.fin R_rs.finish) 0 2048
        (fun bs' v => bs' = BitCodec.encode v)
        (fun bs' v hv => by
          subst hv
          refine ⟨rfl, by rw [encode_bool_length]; exact hFit1, ?_⟩
          rw [encode_bool_length]
          dsimp only [ndesTD, sLayPt, layK, cc, sl, flatPtCodecCode, spkPhaseSlack]; omega)
        (by dsimp only [cc, sl, flatPtCodecCode, spkPhaseSlack]; omega)
        (blockAt_finN_des w E EC R_rs cc 512 2048 2 (2 ^ 32 + sl) (2 ^ 34 + sl) (2 ^ 32 + sl))
      have hlF := hGenF.1 [0, 1] 2 (cc.desLen .bool + 5)
      have hBlkSF := blockAt_finN_ser w E EC R_rs cc 512 2048 2 (2 ^ 32 + sl) (2 ^ 34 + sl)
        (2 ^ 32 + sl) hlF
      have hSerF0 := flatPtCodecCode_serNatOKPT (spec := wireSpec J_rs) hw0 .bool rfl RAMMacros.none
        (compilePhase w E EC rc.fin R_rs.finish) _ 0 (Hmax 2048 (2 ^ 35 + 4 * sl) (q + 1))
        (fun _ => True) (fun _ => True)
        (fun v _ => by
          have hFlatC : flatTimeConst (S := atomicSig ℓ Pt) .bool [] = 13 := rfl
          have hLen : ((Ty.bool (S := atomicSig ℓ Pt)).bitCodec trivial).encode v =
              BitCodec.encode v := rfl
          rw [hFlatC, hLen, encode_bool_length]
          dsimp only [cc, sl, flatPtCodecCode, spkPhaseSlack]; omega)
        hBlkSF
      have hSerFHB := flatPtCodecCode_serNatOKPT (spec := wireSpec J_rs) hw0 .bool rfl RAMMacros.none
        (compilePhase w E EC rc.fin R_rs.finish) _ 2048 (Hmax 2048 (2 ^ 35 + 4 * sl) (q + 1))
        (fun _ => True) (fun _ => True)
        (fun v _ => by
          have hFlatC : flatTimeConst (S := atomicSig ℓ Pt) .bool [] = 13 := rfl
          have hLen : ((Ty.bool (S := atomicSig ℓ Pt)).bitCodec trivial).encode v =
              BitCodec.encode v := rfl
          rw [hFlatC, hLen, encode_bool_length]
          dsimp only [cc, sl, flatPtCodecCode, spkPhaseSlack]; omega)
        hBlkSF
      have hDSF := desSerOKG_nativeRC_finish w RAMMacros.none (aEnc ℓ Pt) A E EC R_rs cc 512 2048 2
        (2 ^ 32 + sl) (2 ^ 34 + sl) (2 ^ 32 + sl) (2 ^ 35 + 4 * sl) (q + 1)
        (35 * R_rs.finish.cost + (2 ^ 32 + sl)) hlF
        (fun bs' v => bs' = BitCodec.encode v) (nativeWire false).decodeOut (fun _ => True)
        (fun bs' v => bs' = BitCodec.encode v) hWH hLF hΔF hDesFT.1 fuel hkle snap s hinv
        (BitCodec.encode b) b hInF rfl (fun _ _ => trivial) hSerFHB.toSerNatOKP
        (fun bs' v _ hbs => hbs ▸ nativeWire_decodeOut lawfulBitCodec_bool false v)
      have hXFBnd : 2 ≤ 2 ^ 32 + sl := by dsimp only [sl]; unfold spkPhaseSlack; omega
      have hPOKF := phaseOKG_of_genOKC hGenF rc.fin le_rfl snap (BitCodec.encode b)
        (.cons s (.cons b .nil)) hXFBnd id _ hDSF trivial
      have hHaltF : RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + PtPrfG Pt) w Tr.finishP Tr.tFin
          Q_fin.qTotal (bankSz w) ansW (fun s => ∀ a ∈ s, a < bankSz w)
          (fun _ _ => True) snap (BitCodec.encode b) := by
        have hStep0 := ramPhaseHaltsStepAt_of_phaseOKG_q_wireIso e hw0 (aEnc ℓ Pt) A
          (fun g _ => g = .inl (.inr (.inr ()))) Tr.finishP Tr.tFin Q_fin.qTotal B (bankSz w) ansW
          hNE hBank snap (BitCodec.encode b) R_rs.finish (.cons s (.cons b .nil)) id _
          (fun _ _ => True) hPOKF trivial hPA le_rfl
          (fun ho => nativeRC_finish_touched_lt (WireIso.refl (wireSpec J_rs)) (ansW ∘ e.toQ)
            E EC R_rs cc 512 2048 2 (2 ^ 32 + sl) (2 ^ 34 + sl) (2 ^ 32 + sl) (2 ^ 35 + 4 * sl)
            (q + 1) le_rfl hWH hLF hΔF hkle ⟨hinv, htch⟩ hDSF hInF rfl hDesFT
            (fun _ _ => trivial) hSerF0 hXFBnd hGenF_HT trivial Tr.tFin hdstB ho)
          (fun _ _ _ _ _ _ => trivial)
        exact ramPhaseHaltsStepAt_mono_post_sess (sessPrimSpec ℓ Pt + PtPrfG Pt)
          (fun _ _ _ => trivial) hStep0
      have hCanonF : RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + PtPrfG Pt) w qBufW
          Tr.finishP Tr.tFin ansW snap (BitCodec.encode b) :=
        ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso e ansW w (aEnc ℓ Pt) A (fun _ _ => True)
          qBufW rc.fin R_rs.finish hCanF le_rfl (35 * R_rs.finish.cost + (2 ^ 32 + sl))
          Tr.tFin snap (BitCodec.encode b) (.cons s (.cons b .nil)) (Nat.add_le_add_left hXFBnd _)
          id _ trivial trivial hDSF
      have hQBF : StagePhaseQBound (sessPrimSpec ℓ Pt) (PtPrfG Pt) w bPrim ptPrfAnsBudget
          Tr.finishP Tr.tFin Q_fin snap (BitCodec.encode b) := by
        unfold StagePhaseQBound
        rw [splitQWithin_restrictAnsAt_iff_wCost3]
        refine ⟨wCost_evalRAMPhase_wireIso e ansW wtStagePrim w Tr.finishP Tr.tFin snap
            (BitCodec.encode b) (fun q' => wtStagePrim (e.toQ q')) (fun _ _ => le_rfl)
            0 (phaseOKG_wCost_ramRunPhase_q w (aEnc ℓ Pt) A (fun g _ => g = .inl (.inr (.inr ())))
              Tr.finishP Tr.tFin snap (BitCodec.encode b) R_rs.finish (.cons s (.cons b .nil)) id _
              hPOKF P_wire hPA trivial _ 0 trivial),
          wCost_evalRAMPhase_wireIso e ansW (wtStageExtra w bPrim 512) w Tr.finishP Tr.tFin snap
            (BitCodec.encode b) (fun q' => wtStageExtra w bPrim 512 (e.toQ q')) (fun _ _ => le_rfl)
            0 (phaseOKG_wCost_ramRunPhase_q w (aEnc ℓ Pt) A (fun g _ => g = .inl (.inr (.inr ())))
              Tr.finishP Tr.tFin snap (BitCodec.encode b) R_rs.finish (.cons s (.cons b .nil)) id _
              hPOKF P_wire hPA trivial _ 0 trivial),
          wCost_evalRAMPhase_wireIso e ansW wtStageGame w Tr.finishP Tr.tFin snap
            (BitCodec.encode b) (fun q' => wtStageGame (e.toQ q')) (fun _ _ => le_rfl)
            0 (phaseOKG_wCost_ramRunPhase_q w (aEnc ℓ Pt) A (fun g _ => g = .inl (.inr (.inr ())))
              Tr.finishP Tr.tFin snap (BitCodec.encode b) R_rs.finish (.cons s (.cons b .nil)) id _
              hPOKF P_wire hPA trivial _ 0 trivial)⟩
      exact ⟨hHaltF, hCanonF, hQBF⟩
  rw [hTeq] at hFuelTot ⊢
  have hStepFuel : ∀ gq : (PtPrfG Pt).Domain, True →
      (BitCodec.encode gq).length ≤ sessQueryMaxPtPrf →
      Tr.tStep ≤ stepFuel w Tr.tStep Tr.tStepK (gameOf (PtPrfG Pt)) gq :=
    fun _ _ _ => le_rfl
  refine ⟨sessAdv1Spec_hQOutSem_of_qGame_le (dA := (0 : BitVec 256)) (R := Tr)
      (qPredIn := fun _ => True) (ansPredIn := fun _ _ => True)
      (Q_init := Q_init) (Q_step := Q_step) (Q_fin := Q_fin) (Inv := fun _ => Inv0)
      le_rfl hStepFuel le_rfl (show 0 + (q + 1) * 1 + 0 ≤ q + 1 by omega)
      (fun x hx => by
        obtain ⟨⟨hHI, _, hQI⟩, hStp, hFn⟩ := hMain x hx
        exact ⟨⟨ramPhaseHaltsStepAt_mono_post_sess _ (fun _ _ h => h.2) hHI, hQI⟩,
          fun fuel snap hI gq hqP hgq =>
            ⟨(hStp fuel snap hI gq hqP hgq).1, (hStp fuel snap hI gq hqP hgq).2.2⟩,
          fun fuel snap hI b => ⟨(hFn fuel snap hI b).1, (hFn fuel snap hI b).2.2⟩⟩),
    ⟨Tr.tInit, Tr.tStep, Tr.tFin, Q_init, Q_step, Q_fin, fun _ => Inv0, le_rfl, hStepFuel, le_rfl,
      hFuelTot, show 0 + (q + 1) * 0 + 0 ≤ spkLeakRedUBudgetN q by omega,
      show 0 ≤ 4 by decide, show 1 ≤ 2 by decide, show 0 ≤ 4 by decide,
      show 512 ≤ 512 by decide, show 512 ≤ 512 by decide, show 512 ≤ 512 by decide,
      show 0 + (q + 1) * 0 + 0 ≤ 64 * spkLeakRedUBudgetN q + 4 * ((q + 1) + 1) * (n_red + 1) by omega,
      hMain⟩⟩

end SpkLeakRedUClosed

/-! ## §3. Tight + Inline-`.ptEq` Touched `ExtOKCHaltOn` / `GenOKCHT`, `GenCanonC`, & Query Helpers -/

section TightAndHop2CompilerHelpers

/-- `ShortAnsAt` bounded by `sessBasePtPrfCapTight ℓ` implies `sessBasePtPrfAnsPredTight`. -/
theorem shortAnsAt_le_sessBasePtPrfAnsPredTight (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {w : ℕ} (hw0 : 0 < w) {ιW : Type} {W_chal : OracleSpec ιW}
    [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)] :
    let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0
    let BR := sessBaseReSampWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0 (extractPtPrfBaseWireBij ℓ Pt)
    letI := BR.domCodec
    letI := BR.pairCodec
    ∀ (e : WireIso (wireSpec (reSampI
        (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt)) f))
        W_chal)
      (ansW : W_chal.Domain → ℕ),
      (∀ g x, ansW (e.toQ ⟨g, x⟩) ≤ sessBasePtPrfCapTight ℓ g) →
      ∀ g x y,
        ShortAnsAt (wireSpec (reSampI
          (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt))
          f)) (ansW ∘ e.toQ) ⟨g, x⟩ y →
        sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam g x y := by
  intro f BR
  let _ := BR.domCodec; let _ := BR.pairCodec
  intro e ansW hCap g x y hS
  have hsp := sessBasePtPrf_pair_split ℓ Pt C K Dh encPt encT decT lam w hw0 g x y
  unfold ShortAnsAt at hS
  rw [hsp, List.length_append] at hS
  exact (Nat.le_of_add_le_add_left hS).trans (hCap g x)

/-- `ShortAnsAt` bounded by `sessCoinBaseCapTight ℓ` implies `sessCoinBaseAnsPredTight`. -/
theorem shortAnsAt_le_sessCoinBaseAnsPredTight (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {w : ℕ} (hw0 : 0 < w) {ιW : Type} {W_chal : OracleSpec ιW}
    [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)] :
    let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
    let BR := sessCoinBaseReSampWireBij ℓ Pt C K Dh encPt encT decT lam w hw0
    letI := BR.domCodec
    letI := BR.pairCodec
    ∀ (e : WireIso (wireSpec (reSampI (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam) f))
        W_chal)
      (ansW : W_chal.Domain → ℕ),
      (∀ g x, ansW (e.toQ ⟨g, x⟩) ≤ sessCoinBaseCapTight ℓ g) →
      ∀ g x y,
        ShortAnsAt (wireSpec (reSampI (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam) f))
          (ansW ∘ e.toQ) ⟨g, x⟩ y →
        sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam g x y := by
  intro f BR
  let _ := BR.domCodec; let _ := BR.pairCodec
  intro e ansW hCap g x y hS
  have hsp := sessCoinBase_pair_split ℓ Pt C K Dh encPt encT decT lam w hw0 g x y
  unfold ShortAnsAt at hS
  rw [hsp, List.length_append] at hS
  exact (Nat.le_of_add_le_add_left hS).trans (hCap g x)

/-- **Closed all-tag `QueryCodeOKOnHT` for `sessBasePtPrfQueryCodeTight`**. -/
theorem sessBasePtPrfQueryCodeTight_okOnHT (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hLaw : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {w Bmul : ℕ} (hw0 : 0 < w) (hcap : Fits w (64 * ℓ + 2 ^ 26)) (M : RAMMacros)
    (P : ∀ q : (wireSpec (reSampI
      (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt))
      (sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) w hw0))).Domain, (wireSpec _).Range q → Prop)
    (hPA : ∀ g x y, P ⟨g, x⟩ y →
      sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam g x y) :
    let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0
    let BR := sessBaseReSampWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0 (extractPtPrfBaseWireBij ℓ Pt)
    letI := BR.domCodec
    letI := BR.pairCodec
    QueryCodeOKOnHT (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (I := reSampI (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt)) f)
      P w M (aEnc ℓ Pt)
      (sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam) Bmul (fun _ => True)
      (reSampQC f (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)) := by
  intro f BR
  let _ := BR.domCodec; let _ := BR.pairCodec
  let J_rs := reSampI
    (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt)) f
  have hDomLaw := ptPrf_primAdd_domain ℓ Pt hLaw
  have hdec : ∀ (g : J_rs.Tag) (x : (J_rs.dom g).denote),
      BitCodec.decode (α := Σ g' : J_rs.Tag, (J_rs.dom g').denote)
        (BitCodec.encode (⟨g, x⟩ : Σ g' : J_rs.Tag, (J_rs.dom g').denote)) =
      some (⟨g, x⟩, []) :=
    fun g x => by simpa using lawful_wireBij_domCodec BR hDomLaw ⟨g, x⟩ []
  have hsplit := sessBasePtPrf_pair_split ℓ Pt C K Dh encPt encT decT lam w hw0
  let Bw := sessBaseWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
    (extractPtPrfBaseIface ℓ Pt) (extractPtPrfBaseWireBij ℓ Pt)
  have htag : ∀ (g : J_rs.Tag)
      (hno : layNoNatTag (sLayPt ℓ Pt (J_rs.cod g)
        (adm_noTbl (J_rs.cod g) (sessBasePtPrf_adm ℓ Pt C K Dh encPt encT decT lam g))) = true)
      (S0 : NSerI w (aEnc ℓ Pt) regQ (J_rs.dom g) [])
      (hS0 : NSerIT S0)
      (hbits : ∀ x, S0.bits x = BitCodec.encode (⟨g, x⟩ : Σ g' : J_rs.Tag, (J_rs.dom g').denote)),
      PrimOKCHT P (w := w) (M := M) (enc := aEnc ℓ Pt)
        (A := sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
        (mkCapTagEntry Bw w hw0 (g := g) (sessBasePtPrfCapTight ℓ g) S0
          (adm_noTbl (J_rs.cod g) (sessBasePtPrf_adm ℓ Pt C K Dh encPt encT decT lam g))).1
        (mkCapTagEntry Bw w hw0 (g := g) (sessBasePtPrfCapTight ℓ g) S0
          (adm_noTbl (J_rs.cod g) (sessBasePtPrf_adm ℓ Pt C K Dh encPt encT decT lam g))).2.1
        1 (fun _ => Comp.query g (.var .zero))
        (fun x =>
          Bmul * J_rs.qCost g +
            (mkCapTagEntry Bw w hw0 (g := g) (sessBasePtPrfCapTight ℓ g) S0
              (adm_noTbl (J_rs.cod g)
                (sessBasePtPrf_adm ℓ Pt C K Dh encPt encT decT lam g))).2.2.2 x) :=
    fun g hno S0 hS0 hbits =>
      PrimOKCHT.mono_time
        (nativeQueryPrimOKNPt_cap_HT (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
          (I := J_rs) P hw0 (sessBasePtPrfCapTight ℓ) g
          (fits_mono (sessBasePtPrfCapTight_le ℓ g) hcap) hPt
          (sessBasePtPrf_adm ℓ Pt C K Dh encPt encT decT lam) hno S0 hS0 hbits (hdec g) hsplit
          (hPA g))
        (fun _ => Nat.le_add_left _ (Bmul * J_rs.qCost g))
  rintro (⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o, h⟩ | (⟨s, hs⟩ | ⟨⟩)) _
  · exact nomatch h
  · exact htag (.inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), h⟩) rfl
      (ptEncDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
      (ptEncDomSer_t w regQ_ge13 [false])
      (ptEncDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
  · exact htag (.inl ⟨.inl (.inl (.inl (.inr (.inr o)))), h⟩)
      ((layNoNatTag_sLayPt _ _).trans (by cases o <;> rfl))
      (symOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o)
      (symOpDomSer_t w regQ_ge13 [false] o)
      (symOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o)
  · exact htag (.inl ⟨.inl (.inl (.inr o)), h⟩)
      ((layNoNatTag_sLayPt _ _).trans (by cases o <;> rfl))
      (grpOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o)
      (grpOpDomSer_t w regQ_ge13 [false] o)
      (grpOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o)
  · exact htag (.inl ⟨.inl (.inr (.inl .ptDecPk)), h⟩) rfl
      (ptDecDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
      (ptDecDomSer_t w regQ_ge13 [false])
      (ptDecDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
  · exact htag (.inl ⟨.inl (.inr (.inr .decEncCheck)), h⟩) rfl
      (curveOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .decEncCheck)
      (curveOpDomSer_t w regQ_ge13 [false] .decEncCheck)
      (curveOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .decEncCheck)
  · exact htag (.inl ⟨.inl (.inr (.inr .checkRatchetKeyOnCurve)), h⟩) rfl
      (curveOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .checkRatchetKeyOnCurve)
      (curveOpDomSer_t w regQ_ge13 [false] .checkRatchetKeyOnCurve)
      (curveOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .checkRatchetKeyOnCurve)
  · by_cases ho : spqrOpFlat o = true
    · have hG : (reSampQC f (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)).gQ
          (.inl ⟨.inr o, h⟩) =
          (mkCapTagEntry Bw w hw0 (g := .inl ⟨.inr o, h⟩) (spkOpCapTight ℓ (.spqr o))
            (spqrFlatOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o ho)
            (adm_noTbl _ (spqrCod_adm o))).1 := by
        dsimp only [Bw, reSampQC, sessBasePtPrfQueryCodeTight]; simp only [ho, ↓reduceDIte]
      have hL : (reSampQC f (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)).lQ
          (.inl ⟨.inr o, h⟩) =
          (mkCapTagEntry Bw w hw0 (g := .inl ⟨.inr o, h⟩) (spkOpCapTight ℓ (.spqr o))
            (spqrFlatOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o ho)
            (adm_noTbl _ (spqrCod_adm o))).2.1 := by
        dsimp only [Bw, reSampQC, sessBasePtPrfQueryCodeTight]; simp only [ho, ↓reduceDIte]
      have hR : (reSampQC f (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)).rQ
          (.inl ⟨.inr o, h⟩) = 1 := by
        dsimp only [Bw, reSampQC, sessBasePtPrfQueryCodeTight]; simp only [ho, ↓reduceDIte]; rfl
      have hX : (reSampQC f (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)).XQ
          (.inl ⟨.inr o, h⟩) =
          (mkCapTagEntry Bw w hw0 (g := .inl ⟨.inr o, h⟩) (spkOpCapTight ℓ (.spqr o))
            (spqrFlatOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o ho)
            (adm_noTbl _ (spqrCod_adm o))).2.2.2 := by
        dsimp only [Bw, reSampQC, sessBasePtPrfQueryCodeTight]; simp only [ho, ↓reduceDIte]; rfl
      rw [hG, hL, hR, hX]
      exact htag (.inl ⟨.inr o, h⟩) ((layNoNatTag_sLayPt _ _).trans (by cases o <;> rfl))
        (spqrFlatOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o ho)
        (spqrFlatOpDomSer_t w regQ_ge13 [false] o ho)
        (spqrFlatOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o ho)
    · have ho' : o = .spqrChainAddEpoch := by cases o <;> first | rfl | exact absurd rfl ho
      subst ho'
      have hf : spqrOpFlat .spqrChainAddEpoch = false := rfl
      have hG : (reSampQC f (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)).gQ
          (.inl ⟨.inr .spqrChainAddEpoch, h⟩) =
          (mkCapTagEntry Bw w hw0 (g := .inl ⟨.inr .spqrChainAddEpoch, h⟩)
            (spkOpCapTight ℓ (.spqr .spqrChainAddEpoch))
            (spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
            (adm_noTbl _ (spqrCod_adm .spqrChainAddEpoch))).1 := by
        dsimp only [Bw, reSampQC, sessBasePtPrfQueryCodeTight]
        simp only [hf, Bool.false_eq_true, ↓reduceDIte]
      have hL : (reSampQC f (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)).lQ
          (.inl ⟨.inr .spqrChainAddEpoch, h⟩) =
          (mkCapTagEntry Bw w hw0 (g := .inl ⟨.inr .spqrChainAddEpoch, h⟩)
            (spkOpCapTight ℓ (.spqr .spqrChainAddEpoch))
            (spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
            (adm_noTbl _ (spqrCod_adm .spqrChainAddEpoch))).2.1 := by
        dsimp only [Bw, reSampQC, sessBasePtPrfQueryCodeTight]
        simp only [hf, Bool.false_eq_true, ↓reduceDIte]
      have hR : (reSampQC f (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)).rQ
          (.inl ⟨.inr .spqrChainAddEpoch, h⟩) = 1 := by
        dsimp only [Bw, reSampQC, sessBasePtPrfQueryCodeTight]
        simp only [hf, Bool.false_eq_true, ↓reduceDIte]; rfl
      have hX : (reSampQC f (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)).XQ
          (.inl ⟨.inr .spqrChainAddEpoch, h⟩) =
          (mkCapTagEntry Bw w hw0 (g := .inl ⟨.inr .spqrChainAddEpoch, h⟩)
            (spkOpCapTight ℓ (.spqr .spqrChainAddEpoch))
            (spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
            (adm_noTbl _ (spqrCod_adm .spqrChainAddEpoch))).2.2.2 := by
        dsimp only [Bw, reSampQC, sessBasePtPrfQueryCodeTight]
        simp only [hf, Bool.false_eq_true, ↓reduceDIte]; rfl
      rw [hG, hL, hR, hX]
      exact htag (.inl ⟨.inr .spqrChainAddEpoch, h⟩) rfl
        (spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
        (spqrChainAddEpochDomSer_nserIT w regQ_ge13 [false])
        (spqrChainAddEpochDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
  · rcases s with _ | _ | (_ | _ | _ | _)
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · exact htag (.inr (.inl ⟨.base .pt, hs⟩)) rfl
        (samplePtDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
        (samplePtDomSer_t w regQ_ge13 [false])
        (fun x => by cases x; exact samplePtDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] ())
  · exact htag (.inr (.inr ())) rfl
      (extractPtPrfChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true])
      (extractPtPrfChalSer_t w regQ_ge13 [true])
      (extractPtPrfChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13)

/-- **Closed all-tag `QueryCodeOKOnHT` for `sessCoinBaseQueryCodeTight`**. -/
theorem sessCoinBaseQueryCodeTight_okOnHT (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hLaw : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {w Bmul : ℕ} (hw0 : 0 < w) (hcap : Fits w (64 * ℓ + 2 ^ 26)) (M : RAMMacros)
    (P : ∀ q : (wireSpec (reSampI (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam)
      (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0))).Domain,
      (wireSpec _).Range q → Prop)
    (hPA : ∀ g x y, P ⟨g, x⟩ y →
      sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam g x y) :
    let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
    let BR := sessCoinBaseReSampWireBij ℓ Pt C K Dh encPt encT decT lam w hw0
    letI := BR.domCodec
    letI := BR.pairCodec
    QueryCodeOKOnHT (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (I := reSampI (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam) f)
      P w M (aEnc ℓ Pt)
      (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam) Bmul (fun _ => True)
      (reSampQC f (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)) := by
  intro f BR
  let _ := BR.domCodec; let _ := BR.pairCodec
  let J_rs := reSampI (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam) f
  have hDomLaw := lawful_sessPrimQuery ℓ Pt hLaw
  have hdec : ∀ (g : J_rs.Tag) (x : (J_rs.dom g).denote),
      BitCodec.decode (α := Σ g' : J_rs.Tag, (J_rs.dom g').denote)
        (BitCodec.encode (⟨g, x⟩ : Σ g' : J_rs.Tag, (J_rs.dom g').denote)) =
      some (⟨g, x⟩, []) :=
    fun g x => by simpa using lawful_wireBij_domCodec BR hDomLaw ⟨g, x⟩ []
  have hsplit := sessCoinBase_pair_split ℓ Pt C K Dh encPt encT decT lam w hw0
  let Bw := sessCoinBaseWireBij ℓ Pt C K Dh encPt encT decT lam
  have htag : ∀ (g : J_rs.Tag)
      (hno : layNoNatTag (sLayPt ℓ Pt (J_rs.cod g)
        (adm_noTbl (J_rs.cod g) (sessCoinBase_adm ℓ Pt C K Dh encPt encT decT lam g))) = true)
      (S0 : NSerI w (aEnc ℓ Pt) regQ (J_rs.dom g) [])
      (hS0 : NSerIT S0)
      (hbits : ∀ x, S0.bits x = BitCodec.encode (⟨g, x⟩ : Σ g' : J_rs.Tag, (J_rs.dom g').denote)),
      PrimOKCHT P (w := w) (M := M) (enc := aEnc ℓ Pt)
        (A := sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
        (mkCapTagEntry Bw w hw0 (g := g) (sessCoinBaseCapTight ℓ g) S0
          (adm_noTbl (J_rs.cod g) (sessCoinBase_adm ℓ Pt C K Dh encPt encT decT lam g))).1
        (mkCapTagEntry Bw w hw0 (g := g) (sessCoinBaseCapTight ℓ g) S0
          (adm_noTbl (J_rs.cod g) (sessCoinBase_adm ℓ Pt C K Dh encPt encT decT lam g))).2.1
        1 (fun _ => Comp.query g (.var .zero))
        (fun x =>
          Bmul * J_rs.qCost g +
            (mkCapTagEntry Bw w hw0 (g := g) (sessCoinBaseCapTight ℓ g) S0
              (adm_noTbl (J_rs.cod g)
                (sessCoinBase_adm ℓ Pt C K Dh encPt encT decT lam g))).2.2.2 x) :=
    fun g hno S0 hS0 hbits =>
      PrimOKCHT.mono_time
        (nativeQueryPrimOKNPt_cap_HT (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
          (I := J_rs) P hw0 (sessCoinBaseCapTight ℓ) g
          (fits_mono (sessCoinBaseCapTight_le ℓ g) hcap) hPt
          (sessCoinBase_adm ℓ Pt C K Dh encPt encT decT lam) hno S0 hS0 hbits (hdec g) hsplit
          (hPA g))
        (fun _ => Nat.le_add_left _ (Bmul * J_rs.qCost g))
  rintro (⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o, h⟩ | (⟨s, hs⟩ | g₀)) _
  · exact nomatch h
  · exact htag (.inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), h⟩) rfl
      (ptEncDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [])
      (ptEncDomSer_t w regQ_ge13 [])
      (ptEncDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [])
  · exact htag (.inl ⟨.inl (.inl (.inl (.inr (.inr o)))), h⟩)
      ((layNoNatTag_sLayPt _ _).trans (by cases o <;> rfl))
      (symOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] o)
      (symOpDomSer_t w regQ_ge13 [] o)
      (symOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] o)
  · exact htag (.inl ⟨.inl (.inl (.inr o)), h⟩)
      ((layNoNatTag_sLayPt _ _).trans (by cases o <;> rfl))
      (grpOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] o)
      (grpOpDomSer_t w regQ_ge13 [] o)
      (grpOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] o)
  · exact htag (.inl ⟨.inl (.inr (.inl .ptDecPk)), h⟩) rfl
      (ptDecDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [])
      (ptDecDomSer_t w regQ_ge13 [])
      (ptDecDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [])
  · exact htag (.inl ⟨.inl (.inr (.inr .decEncCheck)), h⟩) rfl
      (curveOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] .decEncCheck)
      (curveOpDomSer_t w regQ_ge13 [] .decEncCheck)
      (curveOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] .decEncCheck)
  · exact htag (.inl ⟨.inl (.inr (.inr .checkRatchetKeyOnCurve)), h⟩) rfl
      (curveOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] .checkRatchetKeyOnCurve)
      (curveOpDomSer_t w regQ_ge13 [] .checkRatchetKeyOnCurve)
      (curveOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] .checkRatchetKeyOnCurve)
  · by_cases ho : spqrOpFlat o = true
    · have hG : (reSampQC f (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)).gQ
          (.inl ⟨.inr o, h⟩) =
          (mkCapTagEntry Bw w hw0 (g := .inl ⟨.inr o, h⟩) (spkOpCapTight ℓ (.spqr o))
            (spqrFlatOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] o ho)
            (adm_noTbl _ (spqrCod_adm o))).1 := by
        dsimp only [Bw, reSampQC, sessCoinBaseQueryCodeTight]; simp only [ho, ↓reduceDIte]
      have hL : (reSampQC f (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)).lQ
          (.inl ⟨.inr o, h⟩) =
          (mkCapTagEntry Bw w hw0 (g := .inl ⟨.inr o, h⟩) (spkOpCapTight ℓ (.spqr o))
            (spqrFlatOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] o ho)
            (adm_noTbl _ (spqrCod_adm o))).2.1 := by
        dsimp only [Bw, reSampQC, sessCoinBaseQueryCodeTight]; simp only [ho, ↓reduceDIte]
      have hR : (reSampQC f (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)).rQ
          (.inl ⟨.inr o, h⟩) = 1 := by
        dsimp only [Bw, reSampQC, sessCoinBaseQueryCodeTight]; simp only [ho, ↓reduceDIte]; rfl
      have hX : (reSampQC f (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)).XQ
          (.inl ⟨.inr o, h⟩) =
          (mkCapTagEntry Bw w hw0 (g := .inl ⟨.inr o, h⟩) (spkOpCapTight ℓ (.spqr o))
            (spqrFlatOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] o ho)
            (adm_noTbl _ (spqrCod_adm o))).2.2.2 := by
        dsimp only [Bw, reSampQC, sessCoinBaseQueryCodeTight]; simp only [ho, ↓reduceDIte]; rfl
      rw [hG, hL, hR, hX]
      exact htag (.inl ⟨.inr o, h⟩) ((layNoNatTag_sLayPt _ _).trans (by cases o <;> rfl))
        (spqrFlatOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] o ho)
        (spqrFlatOpDomSer_t w regQ_ge13 [] o ho)
        (spqrFlatOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] o ho)
    · have ho' : o = .spqrChainAddEpoch := by cases o <;> first | rfl | exact absurd rfl ho
      subst ho'
      have hf : spqrOpFlat .spqrChainAddEpoch = false := rfl
      have hG : (reSampQC f (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)).gQ
          (.inl ⟨.inr .spqrChainAddEpoch, h⟩) =
          (mkCapTagEntry Bw w hw0 (g := .inl ⟨.inr .spqrChainAddEpoch, h⟩)
            (spkOpCapTight ℓ (.spqr .spqrChainAddEpoch))
            (spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [])
            (adm_noTbl _ (spqrCod_adm .spqrChainAddEpoch))).1 := by
        dsimp only [Bw, reSampQC, sessCoinBaseQueryCodeTight]
        simp only [hf, Bool.false_eq_true, ↓reduceDIte]
      have hL : (reSampQC f (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)).lQ
          (.inl ⟨.inr .spqrChainAddEpoch, h⟩) =
          (mkCapTagEntry Bw w hw0 (g := .inl ⟨.inr .spqrChainAddEpoch, h⟩)
            (spkOpCapTight ℓ (.spqr .spqrChainAddEpoch))
            (spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [])
            (adm_noTbl _ (spqrCod_adm .spqrChainAddEpoch))).2.1 := by
        dsimp only [Bw, reSampQC, sessCoinBaseQueryCodeTight]
        simp only [hf, Bool.false_eq_true, ↓reduceDIte]
      have hR : (reSampQC f (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)).rQ
          (.inl ⟨.inr .spqrChainAddEpoch, h⟩) = 1 := by
        dsimp only [Bw, reSampQC, sessCoinBaseQueryCodeTight]
        simp only [hf, Bool.false_eq_true, ↓reduceDIte]; rfl
      have hX : (reSampQC f (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)).XQ
          (.inl ⟨.inr .spqrChainAddEpoch, h⟩) =
          (mkCapTagEntry Bw w hw0 (g := .inl ⟨.inr .spqrChainAddEpoch, h⟩)
            (spkOpCapTight ℓ (.spqr .spqrChainAddEpoch))
            (spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [])
            (adm_noTbl _ (spqrCod_adm .spqrChainAddEpoch))).2.2.2 := by
        dsimp only [Bw, reSampQC, sessCoinBaseQueryCodeTight]
        simp only [hf, Bool.false_eq_true, ↓reduceDIte]; rfl
      rw [hG, hL, hR, hX]
      exact htag (.inl ⟨.inr .spqrChainAddEpoch, h⟩) rfl
        (spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [])
        (spqrChainAddEpochDomSer_nserIT w regQ_ge13 [])
        (spqrChainAddEpochDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [])
  · rcases s with _ | _ | (_ | _ | _ | _)
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · exact htag (.inr (.inl ⟨.base .pt, hs⟩)) rfl
        (samplePtDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [])
        (samplePtDomSer_t w regQ_ge13 [])
        (fun x => by cases x; exact samplePtDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] ())
  · exact nomatch g₀

/-- Closed all-tag `ExtOKCHaltOn` at `B = 35` for `sessBasePtPrfQueryCodeTight`. -/
theorem sessBasePtPrfExtCodeCTight_extOKCHaltOn (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hLaw : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {w : ℕ} (hw0 : 0 < w) (hw64 : 64 ≤ w) (hcap : Fits w (64 * ℓ + 2 ^ 26)) (M : RAMMacros)
    (E : ExtCode (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam))
    (P : ∀ q : (wireSpec (reSampI
      (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt))
      (sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) w hw0))).Domain, (wireSpec _).Range q → Prop)
    (hPA : ∀ g x y, P ⟨g, x⟩ y →
      sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam g x y) :
    let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0
    let BR := sessBaseReSampWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0 (extractPtPrfBaseWireBij ℓ Pt)
    letI := BR.domCodec
    letI := BR.pairCodec
    ExtOKCHaltOn P (fun _ => True) w M (aEnc ℓ Pt)
      (sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam) 35 E
      (reSampEC f (asmExtCodeC (preReSampAtomicSampCode rfl w hw0)
        (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)
        concreteCompMapCfmCode)) := by
  intro f BR
  let _ := BR.domCodec; let _ := BR.pairCodec
  rw [reSampEC_sessBase_eq w hw0]
  exact asmExtOKCHaltOn P (fun _ => True) _ _ _ (by decide)
    (sessAtomicSampCodeR_ok35HT (hw0 := hw0) hw64 M P _ rfl)
    (sessBasePtPrfQueryCodeTight_okOnHT ℓ Pt hLaw hPt C K Dh encPt encT decT lam hw0 hcap M P hPA)
    (concreteCompMapCfmCode_okHT P (by decide : 35 ≤ 35))

/-- Closed all-tag `ExtOKCHaltOn` at `B = 35` for `sessCoinBaseQueryCodeTight`. -/
theorem sessCoinBaseExtCodeCTight_extOKCHaltOn (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hLaw : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {w : ℕ} (hw0 : 0 < w) (hw64 : 64 ≤ w) (hcap : Fits w (64 * ℓ + 2 ^ 26)) (M : RAMMacros)
    (E : ExtCode (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam))
    (P : ∀ q : (wireSpec (reSampI (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam)
      (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0))).Domain,
      (wireSpec _).Range q → Prop)
    (hPA : ∀ g x y, P ⟨g, x⟩ y →
      sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam g x y) :
    let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
    let BR := sessCoinBaseReSampWireBij ℓ Pt C K Dh encPt encT decT lam w hw0
    letI := BR.domCodec
    letI := BR.pairCodec
    ExtOKCHaltOn P (fun _ => True) w M (aEnc ℓ Pt)
      (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam) 35 E
      (reSampEC f (asmExtCodeC (preReSampAtomicSampCode rfl w hw0)
        (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)
        concreteCompMapCfmCode)) := by
  intro f BR
  let _ := BR.domCodec; let _ := BR.pairCodec
  rw [reSampEC_sessCoinBase_eq w hw0]
  exact asmExtOKCHaltOn P (fun _ => True) _ _ _ (by decide)
    (sessAtomicSampCodeR_ok35HT (hw0 := hw0) hw64 M P _ rfl)
    (sessCoinBaseQueryCodeTight_okOnHT ℓ Pt hLaw hPt C K Dh encPt encT decT lam hw0 hcap M P hPA)
    (concreteCompMapCfmCode_okHT P (by decide : 35 ≤ 35))

private theorem hop2ExtCode_eq_spqr_on_pure_local {ℓ : ℕ} (w : ℕ) {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t),
      ExprOps (sessLiftOpPred (fun p => pureOkOpB p = true)) e →
      let E := hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w
      let E₀ := sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)
      compileExpr w E e = compileExpr w E₀ e ∧
      exprLen E e = exprLen E₀ e ∧
      exprReq E e = exprReq E₀ e ∧
      exprExtra E e = exprExtra E₀ e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil =>
      fun _ => ⟨rfl, rfl, rfl, rfl⟩
  | _, _, .op o a => fun ⟨ho, ha⟩ => by
      obtain ⟨h1, h2, h3, h4⟩ := hop2ExtCode_eq_spqr_on_pure_local w a ha
      rcases o with ((((p | _) | _) | _) | _)
      · dsimp only [compileExpr, exprLen, exprReq, exprExtra]
        rw [h1, h2, h3, h4]; exact ⟨rfl, rfl, rfl, rfl⟩
      all_goals exact ho.elim
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => fun ha => by
      obtain ⟨h1, h2, h3, h4⟩ := hop2ExtCode_eq_spqr_on_pure_local w a ha
      dsimp only [compileExpr, exprLen, exprReq, exprExtra]
      rw [h1, h2, h3, h4]; exact ⟨rfl, rfl, rfl, rfl⟩
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .tget a b | _, _, .letE a b => fun ⟨ha, hb⟩ => by
      obtain ⟨a1, a2, a3, a4⟩ := hop2ExtCode_eq_spqr_on_pure_local w a ha
      obtain ⟨b1, b2, b3, b4⟩ := hop2ExtCode_eq_spqr_on_pure_local w b hb
      dsimp only [compileExpr, exprLen, exprReq, exprExtra]
      rw [a1, a2, a3, a4, b1, b2, b3, b4]; exact ⟨rfl, rfl, rfl, rfl⟩
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b => fun ⟨ha, hb⟩ => by
      obtain ⟨a1, a2, a3, a4⟩ := hop2ExtCode_eq_spqr_on_pure_local w a ha
      obtain ⟨b1, b2, b3, b4⟩ := hop2ExtCode_eq_spqr_on_pure_local w b hb
      dsimp only [compileExpr, exprLen, exprReq, exprExtra]
      rw [a1, a2, a3, a4, b1, b2, b3, b4]; exact ⟨rfl, rfl, rfl, rfl⟩
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .tset a b c =>
      fun ⟨ha, hb, hc⟩ => by
        obtain ⟨a1, a2, a3, a4⟩ := hop2ExtCode_eq_spqr_on_pure_local w a ha
        obtain ⟨b1, b2, b3, b4⟩ := hop2ExtCode_eq_spqr_on_pure_local w b hb
        obtain ⟨c1, c2, c3, c4⟩ := hop2ExtCode_eq_spqr_on_pure_local w c hc
        dsimp only [compileExpr, exprLen, exprReq, exprExtra]
        rw [a1, a2, a3, a4, b1, b2, b3, b4, c1, c2, c3, c4]; exact ⟨rfl, rfl, rfl, rfl⟩
  | _, _, .foldrB _ a b c => fun ⟨ha, hb, hc⟩ => by
      obtain ⟨a1, a2, a3, a4⟩ := hop2ExtCode_eq_spqr_on_pure_local w a ha
      obtain ⟨b1, b2, b3, b4⟩ := hop2ExtCode_eq_spqr_on_pure_local w b hb
      obtain ⟨c1, c2, c3, c4⟩ := hop2ExtCode_eq_spqr_on_pure_local w c hc
      dsimp only [compileExpr, exprLen, exprReq, exprExtra]
      rw [a1, a2, a3, a4, b1, b2, b3, b4, c1, c2, c3, c4]; exact ⟨rfl, rfl, rfl, rfl⟩

/-- Touched expression compiler correctness `GenOKT` at `B = 35` for `hop2ExtCode` on
`ExprPureOrTopPtEq`. -/
theorem compileExpr_hop2ExtCode_okT {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] (hLaw : LawfulBitCodec Pt) (hWin : RAMWordWindow w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t)
    (he : ExprPureOrTopPtEq e) :
    GenOKT w RAMMacros.none (aEnc ℓ Pt) 35
      (compileExpr w (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w) e)
      (exprLen (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w) e)
      (exprReq (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w) e)
      (exprExtra (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w) e) e := by
  have hpure : ∀ {Γ' t'}
      (e' : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ' t'),
      ExprOps (sessLiftOpPred (fun p => pureOkOpB p = true)) e' →
      GenOKT w RAMMacros.none (aEnc ℓ Pt) 35
        (compileExpr w (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w) e')
        (exprLen (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w) e')
        (exprReq (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w) e')
        (exprExtra (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w) e') e' := by
    intro Γ' t' e' he'
    obtain ⟨h1, h2, h3, h4⟩ := hop2ExtCode_eq_spqr_on_pure_local w e' he'
    rw [h1, h2, h3, h4]
    exact sessSpqrExtCode_genOKT_35 hWin RAMMacros.none e' he'
  rcases he with hp | ⟨ea, rfl, rfl, ha⟩
  · exact hpure e hp
  · exact blobEqOp_OKT w 35 (ptBlobEqSpec (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) hLaw) RAMMacros.none ea _ _ _ _ (hpure ea ha)

/-- `CompPE`-relativized halt-aware touched compiler (`GenOKCHT`) for `asmExtCodeC`. -/
theorem asmCompileComp_of_exprPE_HT {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {B w : ℕ} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {PE : ∀ {Γ' : List (Ty S)} {t' : Ty S}, Expr O Γ' t' → Prop}
    (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I) (mc : CompMapCfmCode) (U : I.Tag → Prop)
    (hExpr : ∀ {Γ' : List (Ty S)} {t' : Ty S} (e : Expr O Γ' t'), PE e →
      GenOKT w M enc B (compileExpr w E e) (exprLen E e) (exprReq E e) (exprExtra E e) e)
    (hsc : SampCodeOKHT (O := O) P (w := w) (M := M) (enc := enc) (A := A) B sc)
    (hqc : QueryCodeOKOnHT (O := O) P w M enc A B U qc)
    (hmc : CompMapCfmOKHT (O := O) P w M enc A B mc)
    (hB : 28 ≤ B)
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {X : Env Γ → ℕ}
    (hX : CompXB A E (asmExtCodeC sc qc mc) cm X) (hO : CompPE PE cm) (hU : QueriesIn U cm) :
    GenOKCHT P w M enc A B (compileComp w E (asmExtCodeC sc qc mc) cm)
      (compLen E (asmExtCodeC sc qc mc) cm) (compReq E (asmExtCodeC sc qc mc) cm) X cm := by
  revert hO hU
  induction hX with
  | ret e X h =>
    intro hO _
    obtain ⟨hl, time, hb, ok⟩ := hExpr e hO
    refine ⟨hl, time, fun ρ => ?_, fun p offs dst room o hr hblk =>
      CompOKGHT_ret P e (ok p offs dst room o hr hblk)⟩
    have := hb ρ; have := h ρ
    simp only [Comp.cost, Nat.mul_add, Nat.mul_one]; omega
  | bind c k Xc Xk X _ _ h ihc ihk =>
    intro hO hU
    exact genCHT_bind P c k (ihc hO.1 hU.1) (ihk hO.2 hU.2) h (by omega)
  | ite b c d Xc Xd X _ _ h ihc ihd =>
    intro hO hU
    exact (genCHT_ite P b c d (hExpr b hO.1) (ihc hO.2.1 hU.1) (ihd hO.2.2 hU.2) (by omega)).mono_X h
  | caseOpt e n s Xn Xs X _ _ h ihn ihs =>
    intro hO hU
    exact (genCHT_caseOpt P e n s (hExpr e hO.1) (ihn hO.2.1 hU.1) (ihs hO.2.2 hU.2)
      (by omega)).mono_X h
  | caseSum e l r Xl Xr X _ _ h ihl ihr =>
    intro hO hU
    exact (genCHT_caseSum P e l r (hExpr e hO.1) (ihl hO.2.1 hU.1) (ihr hO.2.2 hU.2)
      (by omega)).mono_X h
  | sample s e X h =>
    intro hO _
    exact (genCHT_sample P s e hsc (hExpr e hO)).mono_X h
  | query g e X h =>
    intro hO hU
    exact (genCHT_query_on P g e hqc hU (hExpr e hO)).mono_X h
  | iter n e body Xb Y X _ hY h ihb =>
    intro hO hU
    exact (genCHT_iter P n e body Y (hExpr e hO.1) (ihb hO.2 hU) hY (by omega)).mono_X h
  | findM K l p Xp X _ h ihp =>
    intro hO hU
    exact (genCHT_findM P K l p (hExpr l hO.1) (ihp hO.2 hU) (by omega)).mono_X h
  | anyM K l p Xp X _ h ihp =>
    intro hO hU
    exact (genCHT_anyM P K l p (hExpr l hO.1) (ihp hO.2 hU) (by omega)).mono_X h
  | mapM K l f Xf X _ h ihf =>
    intro hO hU
    exact (hmc.mapM_ok K l f _ _ _ _ _ _ _ _ (hExpr l hO.1) (ihf hO.2 hU)).mono_X h
  | consumeFirstM K l p mk Xp X _ h ihp =>
    intro hO hU
    exact (hmc.consumeFirstM_ok K l p mk _ _ _ _ _ _ _ _ _ _ _ _ (hExpr l hO.1) (ihp hO.2.1 hU)
      (hExpr mk hO.2.2)).mono_X h
  | foldM K l z f Xf Y X _ hY h ihf =>
    intro hO hU
    exact (genCHT_foldM P K l z f Y (hExpr l hO.1) (hExpr z hO.2.1) (ihf hO.2.2 hU) hY
      (by omega)).mono_X h

/-- `CompPE`-relativized canonical-query compiler (`GenCanonC`) for `concreteCompMapCfmCode` at
`35 ≤ B`. -/
theorem asmCompileComp_of_exprPE_canon {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {qBufOK : ℕ → List Bool → Prop}
    {B w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {PE : ∀ {Γ' : List (Ty S)} {t' : Ty S}, Expr O Γ' t' → Prop}
    (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I) (U : I.Tag → Prop)
    (hExpr : ∀ {Γ' : List (Ty S)} {t' : Ty S} (e : Expr O Γ' t'), PE e →
      Computational.Proofs.WordRAM.Compile.ExprCompile.GenOK w RAMMacros.none enc B
        (compileExpr w E e) (exprLen E e) (exprReq E e) (exprExtra E e) e)
    (hsc : SampCodeOK (O := O) w RAMMacros.none enc A B sc)
    (hqc : QueryCodeCanonOn (O := O) P Q qBufOK w enc A B U qc)
    (hB : 35 ≤ B)
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {X : Env Γ → ℕ}
    (hX : CompXB A E (asmExtCodeC sc qc concreteCompMapCfmCode) cm X)
    (hO : CompPE PE cm) (hU : QueriesIn U cm) :
    GenCanonC P Q qBufOK w enc A B (compileComp w E (asmExtCodeC sc qc concreteCompMapCfmCode) cm)
      (compLen E (asmExtCodeC sc qc concreteCompMapCfmCode) cm)
      (compReq E (asmExtCodeC sc qc concreteCompMapCfmCode) cm) X cm := by
  have hLoop := concreteLoopCanonOK (O := O) (P := P) (Q := Q) (qBufOK := qBufOK) (w := w)
    (enc := enc) (A := A) sc qc hB
  revert hO hU
  induction hX with
  | ret e X h =>
    intro hO _
    refine (genCanon_ret e
      (Computational.Proofs.WordRAM.Compile.CanonQueries.exprGenOKF_of_genOK (hExpr e hO))).mono
      fun ρ => ?_
    have := h ρ; simp only [Comp.cost, Nat.mul_add, Nat.mul_one]; omega
  | bind c k Xc Xk X _ _ h ihc ihk =>
    intro hO hU
    refine (genCanon_bind c k (fun ρ => B * k.cost + (X ρ - Xc ρ))
      (ihc hO.1 hU.1) (ihk hO.2 hU.2) fun ρ x hx => ?_).mono fun ρ => ?_
    · have h2 := (h ρ).2 x hx; omega
    · have h1 := (h ρ).1; simp only [Comp.cost, Nat.mul_add, Nat.mul_one]; omega
  | ite b c d Xc Xd X _ _ h ihc ihd =>
    intro hO hU
    refine (genCanon_ite b c d
      (Computational.Proofs.WordRAM.Compile.CanonQueries.exprGenOKF_of_genOK (hExpr b hO.1))
      (ihc hO.2.1 hU.1) (ihd hO.2.2 hU.2) (B := B) (by omega)).mono fun ρ => ?_
    have h1 := Nat.mul_le_mul_left B (le_max_left c.cost d.cost)
    have h2 := Nat.mul_le_mul_left B (le_max_right c.cost d.cost)
    have h3 := h ρ
    simp only [Comp.cost, Nat.mul_add, Nat.mul_one]
    cases hbv : b.eval ρ <;> simp only [hbv, Bool.false_eq_true, ↓reduceIte] at h3 ⊢ <;> omega
  | caseOpt e n s Xn Xs X _ _ h ihn ihs =>
    intro hO hU
    refine (genCanon_caseOpt e n s
      (Computational.Proofs.WordRAM.Compile.CanonQueries.exprGenOKF_of_genOK (hExpr e hO.1))
      (ihn hO.2.1 hU.1) (ihs hO.2.2 hU.2) (B := B) (by omega)).mono fun ρ => ?_
    have h1 := Nat.mul_le_mul_left B (le_max_left n.cost s.cost)
    have h2 := Nat.mul_le_mul_left B (le_max_right n.cost s.cost)
    have h3 := h ρ
    simp only [Comp.cost, Nat.mul_add, Nat.mul_one]
    cases he : e.eval ρ <;> simp only [he, Option.elim] at h3 ⊢ <;> omega
  | caseSum e l r Xl Xr X _ _ h ihl ihr =>
    intro hO hU
    refine (genCanon_caseSum e l r
      (Computational.Proofs.WordRAM.Compile.CanonQueries.exprGenOKF_of_genOK (hExpr e hO.1))
      (ihl hO.2.1 hU.1) (ihr hO.2.2 hU.2) (B := B) (by omega)).mono fun ρ => ?_
    have h1 := Nat.mul_le_mul_left B (le_max_left l.cost r.cost)
    have h2 := Nat.mul_le_mul_left B (le_max_right l.cost r.cost)
    have h3 := h ρ
    simp only [Comp.cost, Nat.mul_add, Nat.mul_one]
    cases he : e.eval ρ <;> simp only [he, Sum.elim_inl, Sum.elim_inr] at h3 ⊢ <;> omega
  | sample s e X h =>
    intro hO _
    exact (genCanon_sample s e hsc (hExpr e hO)).mono_X h
  | query g e X h =>
    intro hO hU
    exact (genCanon_queryAt g e (hqc g hU) (hExpr e hO)).mono_X h
  | iter n e body Xb Y X _ hY h ihb =>
    intro hO hU
    exact (hLoop.iter_ok n e body _ _ _ _ _ _ _ _ Y (hExpr e hO.1) (ihb hO.2 hU) hY).mono_X h
  | findM K l p Xp X _ h ihp =>
    intro hO hU
    exact (hLoop.findM_ok K l p _ _ _ _ _ _ _ _ (hExpr l hO.1) (ihp hO.2 hU)).mono_X h
  | anyM K l p Xp X _ h ihp =>
    intro hO hU
    exact (hLoop.anyM_ok K l p _ _ _ _ _ _ _ _ (hExpr l hO.1) (ihp hO.2 hU)).mono_X h
  | mapM K l f Xf X _ h ihf =>
    intro hO hU
    exact (hLoop.mapM_ok K l f _ _ _ _ _ _ _ _ (hExpr l hO.1) (ihf hO.2 hU)).mono_X h
  | consumeFirstM K l p mk Xp X _ h ihp =>
    intro hO hU
    exact (hLoop.consumeFirstM_ok K l p mk _ _ _ _ _ _ _ _ _ _ _ _ (hExpr l hO.1)
      (ihp hO.2.1 hU) (hExpr mk hO.2.2)).mono_X h
  | foldM K l z f Xf Y X _ hY h ihf =>
    intro hO hU
    exact (hLoop.foldM_ok K l z f _ _ _ _ _ _ _ _ _ _ _ _ Y (hExpr l hO.1) (hExpr z hO.2.1)
      (ihf hO.2.2 hU) hY).mono_X h

/-- Subadditivity of `Comp.queries` under zero sampler weights:
`c.queries (fun g => w₁ g + w₂ g) (fun _ => 0) ≤ c.queries w₁ (fun _ => 0) + c.queries w₂ (fun _ => 0)`. -/
theorem queries_subadd {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (w₁ w₂ : I.Tag → ℕ) {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    c.queries (fun g => w₁ g + w₂ g) (fun _ => 0) ≤
      c.queries w₁ (fun _ => 0) + c.queries w₂ (fun _ => 0) := by
  induction c with
  | ret _ | sample _ _ | query _ _ => simp only [Comp.queries]; omega
  | bind _ _ ih1 ih2 => simp only [Comp.queries]; omega
  | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    simp only [Comp.queries]; omega
  | iter n _ _ ih =>
    simp only [Comp.queries]
    calc n * _ ≤ n * (_ + _) := Nat.mul_le_mul_left n ih
      _ = _ := Nat.mul_add _ _ _
  | findM K _ _ ih | anyM K _ _ ih | mapM K _ _ ih | consumeFirstM K _ _ _ ih
  | foldM K _ _ _ ih =>
    simp only [Comp.queries]
    calc K * _ ≤ K * (_ + _) := Nat.mul_le_mul_left K ih
      _ = _ := Nat.mul_add _ _ _

/-- Monotonicity of `Comp.queries` on `QueriesIn U`. -/
theorem queries_le_of_queriesIn {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {U : I.Tag → Prop} {w₁ w₂ : I.Tag → ℕ} (hw : ∀ g, U g → w₁ g ≤ w₂ g)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (hU : QueriesIn U c) :
    c.queries w₁ (fun _ => 0) ≤ c.queries w₂ (fun _ => 0) := by
  induction c with
  | ret _ | sample _ _ => simp [Comp.queries]
  | query g _ => simp only [Comp.queries]; exact hw g hU
  | bind _ _ ih1 ih2 =>
    simp only [Comp.queries]; exact Nat.add_le_add (ih1 hU.1) (ih2 hU.2)
  | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    simp only [Comp.queries]; exact max_le_max (ih1 hU.1) (ih2 hU.2)
  | iter n _ _ ih =>
    simp only [Comp.queries]; exact Nat.mul_le_mul_left n (ih hU)
  | findM K _ _ ih | anyM K _ _ ih | mapM K _ _ ih | consumeFirstM K _ _ _ ih
  | foldM K _ _ _ ih =>
    simp only [Comp.queries]; exact Nat.mul_le_mul_left K (ih hU)

end TightAndHop2CompilerHelpers

end Computational.Proofs.WordRAM.Session.BankedSessionSpecsS1Base
