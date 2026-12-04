/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Touched.NatInvAt  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.ExprComp  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.Samplers  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
import Computational.Proofs.WordRAM.Form1.KindBudgetRAM

/-!
# Canonical PQXDH `NatInvAt` Headroom & `< canonSpace` Touched Closers (`PqCanonTouchedAt`, TCH)

Untrusted, strictly additive proof module (`Computational/Proofs/WordRAM/Form1/Pqxdh/`).
Closes **`TCH-1` (`#21`: `∀ a ∈ c.touched, a < canonSpace S b q_off nIO`)** together with the
**SWEEP N2 / Escape #9 kind-weighted `NatInvAt` migration** across all 10 canonical hoisted
macro-free PQXDH arms (`3` `KeyInd` + `7` `Auth`) with **zero edits to frozen constants**:

1. **Query-conditioned `supportWhere P ⊆ supportWhere (fun q y => Ans q.1 q.2 y)` bridge &
   decoupled `PhaseOKG` from `GenOKCF` (§1):**
   - `supportWhere_sub_ans_of_guardedQueriesWithin`,
     `supportWhere_ramRunPhase_sub_ans_of_phaseOKG_q`, and
     `supportAnsAt_wireIso_sub_ans_of_phaseOKG`: transfers `ShortAnsAt`-restricted runs onto
     `Ans`-restricted runs even when `P ⇒ Ans` holds only on queries satisfying `Q_dom`
     (discharged by `compQFit Ans Q_dom cm ρ`).
   - `phaseOKG_of_genOKCF`: builds `PhaseOKG` at arbitrary `(tB, fuel)` directly from `GenOKCF`
     (and therefore `GenOKCFHT` / `GenOKCHT`), decoupling step heap/fuel accounting from the
     quadratic uniform `xMax = 4e9 * (b.q_total + 1)`.
2. **Argument-relativized halt-aware `Comp` compiler & closed `RedGenOK1HT` / `RedGenOK2HT` across
   all 4 PQXDH `ExtCodeC` bundles and all 10 canonical PQXDH reductions (§2):**
   - `genCHT_primOn`, `genCHT_queryAtOn`, `asmCompileComp_ok_ops_argOnHT`,
     `asmCompileComp_okAt_ops_argOnHT`.
   - `pqQuerySer_primOKCOnG_HT`, `pqQuerySer_queryCodeOKArgOnG_HT`,
     `pqQuerySer_queryCodeOKArgOnHT`, and closed `RedGenOK1HT` / `RedGenOK2HT` (packaging *both*
     static `GenOKCHT` and input-specialized `costAtS` `GenOKCFHT` at `wireAnsPred A`, `B = 35`,
     `RAMMacros.none`) for `canonKiSigR`, `canonKiGdhR`, `canonKiShcrHR2`, `canonAuSigR`,
     `canonAuGdhR`, `canonAuShcrR2`, `canonAuCkR`, `canonAuMkR`, `canonAuCpaR2`, and `canonAuHmR`.
3. **Universal ceiling `pqCanonHm`, `NatWidthAt`, `> 80×` (`100×` at `n ≤ 2 ^ 20`) overhead slack,
   & per-kind `hp ≤ pqCanonHm` headroom for all 10 canonical PQXDH arms (§3):**
   - `pqCanonTSMax n := 48 * (n + 1) + 120000000` and
     `pqCanonHm S b q_off nIO n := canonSpace S b q_off nIO - pqCanonTSMax n`.
   - `stepCostBudgetSplitRAM_le_two_RAM` (`b.q_total ≤ 2 ^ 192`), proving that the per-kind sum
     `HB + Δ_fix + c0 * (ks[0] + 18 * (n + 1)) + c1 * (ks[1] + 18 * (n + 1))` fits below *both*
     `pqCanonTUnif S b nIO` and `pqCanonTSplit S b q_off nIO` simultaneously for every
     `c0 ≤ counts 0` and `c1 ≤ counts 1` (covering both 1-stage and 2-stage arms, including all 6
     SWEEP N2 arms `KI.shcr` and `Auth.{sig,gdh,ck,mk,int}`, with zero `PqCanonFuels` edits).
4. **One-shot `PhaseOKG ∧ (∀ a ∈ c.touched, a < B)` & standalone `< canonSpace` closers for all
   1-stage (`natRC`) and 2-stage (`natRC2`) phases (§4).**
5. **Machine-checked Regime A (`w = 64, n = 2 ^ 20`) & Regime B (`w = 192, n = 2 ^ 130`)
   satisfiability and `> 80×` slack witnesses (§5).**
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits GameWireCodec LawfulBitCodec OracleRAMTransducer RAMCfg
  RAMMacros RAMProgram RAMSnapshot RAMWidthOK RAMWordWindow ShortAnsAt TwoStageRAMTransducer
  WireCodec packBits ramLoad ramRunPhase ramRunWithin ramTime ramWireMax runnerIOK stepFuel
  supportAnsAt wordsFor)
open _root_.MainSecurity.RAMBound (ramKindIO)
open _root_.SignalPqxdh (AuthQuery KeyIndQuery PrimQuery QueryBudget Setup SetupFits32
  authMaxAdLen authMaxMsgLen authMaxWireLen primSpec sigAndDdhSpec)
open _root_.SignalPqxdh.Costed (pqAuthPrimIface pqAuthSigAndDdhIface pqPrfHmacIface pqPrfMkIface)
open _root_.SignalPqxdh.Security (authKindCounts keyIndKindCounts stepCostBudgetRAM
  stepCostBudgetSplitRAM)
open _root_.SignalPqxdh.Security.RAM (authGame authWireMin keyIndGame pqxdhRAMTime
  pqxdhRAMTimeSplit ramWireMin)
open _root_.ReductionDsl (Comp CostedReduction Env Expr GameCodec Iface Ops Sig
  TwoStageCostedReduction Ty bits pqAtomicOps pqAtomicSig pqKeyIndCodec)
open Computational.Proofs.WordRAM.RamLib.Run (obind obind_pure_some)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt BlockAt.left BlockAt.right BlockSpec
  blockAt_append)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW FrameDiscipline Repr Slots
  ValFitsW exprFitsW gsupp numRegs regFp regHp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.Prims (loadSlot)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre compFitsW)
open Computational.Proofs.WordRAM.Compile.SpecG (CompOKG CompOKGAt)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.Compose (FramePre.mono_head Mid pre_of_mid)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (copyFin copyFin_length)
open Computational.Proofs.WordRAM.Compile.Templates.Comp (bind_keyK fits_bind)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode Gen blockAt_cast compileExpr
  exprExtra exprLen exprReq)
open Computational.Proofs.WordRAM.Compile.CompGen (codePrim eq_of_mem_gsupp_ret)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC GenOKC compLen compReq
  compileComp)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps RedOps)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (redOpsB redOps_of_redOpsB)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (CompMapCfmCode QueryCode SampCode
  asmExtCodeC concreteCompMapCfmCode)
open Computational.Proofs.WordRAM.Compile.Phase (InOK LayoutOK fits_mono regLen)
open Computational.Proofs.WordRAM.Compile.PhaseSim (haltOut ramLoad_pc support_simulateQ_subset)
open Computational.Proofs.WordRAM.Compile.Transducer (blockSpec_supp obind_map_det)
open Computational.Proofs.WordRAM.Compile.CompileRed (DesSerOK PhaseCode RedCode compilePhase
  phaseFuel phaseProg)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.CompileSim (DesSerOKG GuardedQueriesWithin PhaseOKG
  WireQueriesWithin compQFit compileRedB compileRedB_tFin compileRedB_tInit compileRedB_tStep
  desSerOKG_of_desSerOK run_simulateQ_ansGuard_inl run_simulateQ_ansGuard_inr
  wireEval_queriesWithin)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (compileRed2B compileRed2B_tCD
  compileRed2B_tFin compileRed2B_tInit compileRed2B_tPost compileRed2B_tPre compileRed2B_tRes)
open Computational.Proofs.WordRAM.Compile.TwoStage (PreRel)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqEMF pqMFOpB)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF pqAuthMFOpB)
open Computational.Proofs.WordRAM.Compile.PqSampR (pqSampR)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn cost_reSampC queriesIn_reSampC reSampC
  reSampI reSampR reSampR2)
open Computational.Proofs.WordRAM.Compile.QueryG (aEnc envHead envHead_cons qEnc qSeg1)
open Computational.Proofs.WordRAM.Compile.QueryGN (codeQueryN qSeg3N)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (pqLenGuardBlk pqLenGuardBlk_length)
open Computational.Proofs.WordRAM.Compile.PqMFSampR (RedOps2 redOps2B redOps2_of_redOps2B)
open Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd (canonKiShcrHNatRC2)
open Computational.Proofs.WordRAM.Native.Layout (Lay LayOK layEnc)
open Computational.Proofs.WordRAM.Native.Des (LayW)
open Computational.Proofs.WordRAM.Native.DesCost (ndesTD_mono)
open Computational.Proofs.WordRAM.Native.DesSlope (NoListLay ndesSlopeTD ndesSlopeTD_mono)
open Computational.Proofs.WordRAM.Native.SerI (NSerI serKeepN_regFp_regQ)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (PqIfaceAnsBridge pqAuthPrimAnsBridge
  pqAuthSigDdhAnsBridge pqPrfHmacAnsBridge pqPrfMkAnsBridge)
open Computational.Proofs.WordRAM.Native.PqQuerySer (PqIfaceQuerySer pqAuthPrimQuerySer
  pqAuthSigDdhQuerySer pqPrfHmacQuerySer pqPrfMkQuerySer)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (authQLay authRSer boolLay boolSer
  fin2PairLay keyIndQLay keyIndRSer optPbLay pbPairLay pbPairSer pbPqLay pbSer pbTripleSer
  unitLay unitSer)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (layW_authQ layW_bool layW_fin2Pair
  layW_keyIndQ layW_optPb layW_pb layW_pbPair layW_unit natCdPC natFin2PC natFinishPC natHandlePC
  natInitPC natPrePC natRC natRC2 natResPC)
open Computational.Proofs.WordRAM.Native.PqPhaseCodecAt (NatInvAt NatWidthAt natDesSerOKG_cd_at
  natDesSerOKG_fin2_at natDesSerOKG_fin_at natDesSerOKG_post_at natDesSerOKG_pre_at
  natDesSerOKG_res_at natDesSerOKG_step_at natDesSerOK_init_at)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso ramRunPhase_transport)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (implWhere mem_supportWhere_bind
  supportWhere supportWhere_eq_support_simulateQ supportWhere_pure)
open Computational.Proofs.WordRAM.Form1.PhaseFromSpec (haltCfg ramRunPhase_sim_eq)
open Computational.Proofs.WordRAM.Form1.PhaseOKHalts (mem_support_sim_map_some
  none_mem_support_sim_map)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (GenOKCF costAtS costAtS_le_cost
  eq_of_mem_gsupp_of_pureEval?)
open Computational.Proofs.WordRAM.Form1.KindBudgetRAM (ramKindIO_le)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels withKindFuels2 withKindFuels_tFin
  withKindFuels_tInit withKindFuels_tStep)
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (lawful_primPrfHmac_domain
  lawful_primPrfMsgKeys_domain lawful_primSigDdh_domain lawful_prim_domain)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (WireSec pqPrimToAuthR2 pqSigDdhToAuthR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthPTagInRange AuthSigDdhTagInRange
  CanonAuthPTag CanonAuthSigDdhTag
  CanonPrfHmacTag CanonPrfMkArg CanonWidths PrimOKCOn QueriesArgIn RedQueriesArgIn
  RedQueriesArgIn2 ansBridgeReSamp canonAuthPrimC canonAuthPrimR canonAuthPrimR2
  canonAuthPrimR2_queriesIn canonAuthPrimR_queriesIn canonAuthSigDdhC canonAuthSigDdhR
  canonAuthSigDdhR_queriesIn canonPrfHmacC canonPrfHmacR canonPrfHmacR_queriesIn canonPrfMkC
  canonPrfMkR canonPrfMkR_queriesArgIn decode_encode_of_retract pqAuthPrimW_ofQ_toQ
  pqAuthPrimWireSecW pqAuthSigDdhW_ofQ_toQ pqAuthSigDdhWireSecW pqPrfHmacW_ofQ_toQ
  pqPrfHmacWireSecW pqPrfMkW_ofQ_toQ pqPrfMkWireSecW queriesArgIn_reSampC querySerReSamp
  tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (a1g2H_inRange a1s2H_inRange
  ckH_inRange cpaH_inRange gdhKH_toAuth_inRange mkH_tight shcrAH_inRange shcrKH_toAuth_inRange
  sigKH_toAuth_inRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (pqECNatAuthPrim pqECNatPrfHmac
  pqECNatPrfMk pqECNatReSamp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuCkR canonAuCpaR2 canonAuGdhR canonAuHmR canonAuMkR canonAuShcrR2 canonAuSigR canonKiGdhR canonKiSigR redOps2B_canonAuthPrimR2 redOps2B_pqPrimToAuthR2 redOps2B_reSampR2 redOpsB_pqSigDdhToAuthR redOpsB_reSampR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps (a1g2H_pqAuthMFOpB a1s2H_pqAuthMFOpB
  canonKiShcrHR2 ckH_pqAuthMFOpB cpaH_pqAuthMFOpB gdhKH_pqMFOpB hmH_pqAuthMFOpB mkH_pqAuthMFOpB
  redOps2B_canonAuthPrimR2_pqAuthMFOpB redOpsB_canonAuthPrimR_pqAuthMFOpB
  redOpsB_canonAuthSigDdhR_pqAuthMFOpB redOpsB_canonPrfHmacR_pqAuthMFOpB
  redOpsB_canonPrfMkR_pqAuthMFOpB shcrAH_pqAuthMFOpB shcrKH_pqMFOpB sigKH_pqMFOpB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthPrimCapG auAuthSigDdhCapG
  auAuthSigDdhCapG_le auPTagCapG_le auPrfHmacCapG auPrfHmacCapG_le auPrfMkCapG auPrfMkCapG_le
  auSigDdhCapG auSigDdhCapG_le auSigDdh_nativeAnsAG_eq nativeAnsAG nativeQueryCodeG
  pqECNatAuthPrimG pqECNatAuthSigDdhCapG pqECNatAuthSigDdhG pqECNatPrfHmacG pqECNatPrfMkG
  pqECNatReSampG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (AuthNatFuels KeyIndNatFuels
  authAnsCap canonAuCkNatRC canonAuCpaNatRC2 canonAuGdhNatRCG canonAuHmNatRC canonAuMkNatRC
  canonAuShcrNatRC2 canonAuSigNatRCG canonKiGdhNatRCG canonKiShcrHNatRC2Of canonKiSigNatRCG
  keyIndAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (UnboundedAuthSide UnboundedSide
  authNIO keyIndNIO pqxdhRAMTimeMin)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (authKindCounts_le_q_total
  keyIndKindCounts_le_q_total pqCanonTSplit pqCanonTUnif)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (ArmSplit1OK ArmSplit2OK ArmSplitNums
  AuthSplitNums AuthSplitOK KeyIndSplitNums KeyIndSplitOK authNIO_ge_n canonAuHmC_cost_le
  canonAuMkC_cost_le canonAuPrimC_cost_le canonAuSigDdhC_cost_le canonAuthNatFuels
  canonKiAuthPrimC_cost_le canonKiAuthSigDdhC_cost_le canonKeyIndNatFuels hmH_exact
  keyIndNIO_ge_n pqCanonKindList pqCanonKindListOffOn stepCostBudgetRAM_decomp
  stepCostBudgetRAM_decomp_full stepCostBudgetRAM_floor stepCostBudgetSplitRAM_decomp
  stepCostBudgetSplitRAM_decomp_offOn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (canonAuthHeadlineFuels
  canonAuthSplitNums canonAuthSplitOK canonKeyIndHeadlineFuels canonKeyIndSplitNums
  canonKeyIndSplitOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge (supportAnsAt_eq_supportWhere)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec (canonSpace)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (answersInQ_implWhere compQFit_true
  guardedQueriesWithin_of_compOK_eq simulateQ_of_compOK_eq_q supportWhere_wireIso_subset)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (ExtOKOnT GenOKT)
open Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt (BlockExitsHaltTouchedWhere
  BlockHaltTouchedWhere CompOKGHT CompOKGHT_ret ExtOKCAtHT GenOKCFHT GenOKCHT PrimOKCHT
  blockExitsHaltTouchedWhere_seq blockHaltTouchedWhere_seq simple_blockExitsHaltTouchedWhere)
open Computational.Proofs.WordRAM.Compile.Touched.CompLoops (CompMapCfmOKHT SampCodeOKHT
  asmExtOKCAtHT concreteCompMapCfmCode_okHT copyFin_instrsTouchedBelow copyFin_isSimpleAll
  genCFHT_bind genCHT_bind genCHT_caseOpt genCHT_caseSum genCHT_foldM genCHT_ite genCHT_iter
  genCHT_sample)
open Computational.Proofs.WordRAM.Compile.Touched.Samplers (atomicSampCodeR_ok35HT')
open Computational.Proofs.WordRAM.Compile.Touched.Queries (AGuardTagHT PqIfaceQuerySerT
  PrimOKCOnHT QueryCodeOKArgOnHT codeQueryN_haltTouched_at codeQueryN_haltTouched_at_suf
  mem_supportWhere_query_inr pqAuthPrimQuerySer_t pqAuthSigDdhQuerySer_t pqBridge_desFOKNT_of_fits
  pqBridge_lenGuard_aGuardTagHT pqPrfHmacQuerySer_t pqPrfMkQuerySer_t pqQuerySer_serFOKT)
open Computational.Proofs.WordRAM.Compile.Touched.ExprComp (compileExpr_okOnT genCHT_anyM
  genCHT_findM pqAuthEMF_extOKOnT_opB_closed pqEMF_extOKOnT_opB_closed)
open Computational.Proofs.WordRAM.Compile.Touched.Native (NSerIT)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (authRSer_t boolSer_t keyIndRSer_t
  pbPairSer_t pbSer_t pbTripleSer_t unitSer_t)
open Computational.Proofs.WordRAM.Compile.Touched.NatInvAt (natCdPC_touched_where_at
  natFin2PC_touched_where_at natFinishPC_touched_where_at natHandlePC_touched_where_at
  natInitPC_touched_where_at natPrePC_touched_where_at natResPC_touched_where_at)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH
  (fgKeyInd1KeyGapDhKindAtomicProgH shcrKeyInd1KeyKindAtomicProgH sigKeyInd1KeyKindAtomicProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (aeadCpa1KeyKindProgH prfCk1KeyKindProgH prfHmac1KeyKindProgH prfMsgKeys1KeyKindProgH
   shcrAuth1KeyKindProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH
  (a1g2KindProgH a1s2KindProgH)

/-! ## 1. Query-Conditioned `supportWhere P ⊆ supportWhere P_Ans` Bridge & Decoupled `PhaseOKG` -/

section SupportAnsBridge

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-- Canonical answer predicate on `wireSpec I` induced by `Ans : AnsPred I`. -/
@[expose] def wireAnsPred (Ans : AnsPred I) :
    ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop :=
  fun q y => Ans q.1 q.2 y

/-- **Core guarded-query support transfer:** if every reachable query of `oa` under `Ans` satisfies
`Q_dom` (`GuardedQueriesWithin I Ans Q_dom wt rem oa`) and `P ⇒ Ans` holds on `Q_dom`, then every
`P`-admissible execution path of `oa` is already `Ans`-admissible. -/
theorem supportWhere_sub_ans_of_guardedQueriesWithin (Ans : AnsPred I)
    (Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop) (wt : I.Tag → ℕ)
    {α : Type} {oa : OracleComp (unifSpec + wireSpec I) α} {rem : ℕ}
    (hW : GuardedQueriesWithin I Ans Q_dom wt rem oa)
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (hPA : ∀ g x y, Q_dom g x → P ⟨g, x⟩ y → Ans g x y) :
    supportWhere P oa ⊆ supportWhere (wireAnsPred Ans) oa := by
  induction oa using OracleComp.inductionOn generalizing rem with
  | pure a => simp [supportWhere_pure]
  | query_bind t mx ih =>
    rcases t with u | ⟨g, x⟩
    · unfold GuardedQueriesWithin at hW
      rw [run_simulateQ_ansGuard_inl] at hW
      simp only [WireQueriesWithin, construct_query_bind] at hW
      change (⋃ v, supportWhere P (mx v)) ⊆ ⋃ v, supportWhere (wireAnsPred Ans) (mx v)
      exact Set.iUnion_mono fun v => ih v (hW v)
    · unfold GuardedQueriesWithin at hW
      rw [run_simulateQ_ansGuard_inr] at hW
      simp only [WireQueriesWithin, construct_query_bind] at hW
      obtain ⟨-, hqx, hcont⟩ := hW
      change (⋃ (y : (wireSpec I).Range ⟨g, x⟩) (_ : P ⟨g, x⟩ y), supportWhere P (mx y)) ⊆
        ⋃ (y : (wireSpec I).Range ⟨g, x⟩) (_ : wireAnsPred Ans ⟨g, x⟩ y),
          supportWhere (wireAnsPred Ans) (mx y)
      intro z hz
      simp only [Set.mem_iUnion, exists_prop] at hz ⊢
      obtain ⟨y, hyP, hzy⟩ := hz
      have hAy : Ans g x y := hPA g x y hqx hyP
      have hWy : GuardedQueriesWithin I Ans Q_dom wt (rem - wt g) (mx y) := by
        have hc := hcont y; simp only [hAy, ↓reduceIte] at hc; exact hc
      exact ⟨y, hAy, ih y hWy hzy⟩

section PhaseBridge

variable [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- **Query-conditioned phase support transfer (`PhaseOKG` + `compQFit`):**
Under `PhaseOKG w M enc Ans p fuel snap bs cm ρ m Rel`, `compQFit Ans Q_dom cm ρ`, and
`hPA : ∀ g x y, Q_dom g x → P ⟨g, x⟩ y → Ans g x y`, every outcome in
`supportWhere P (ramRunPhase ...)` also belongs to `supportWhere (wireAnsPred Ans) (ramRunPhase ...)`,
so `NatInvAt`'s `CompOKGHT (wireAnsPred Ans)` phase bounds apply directly without requiring the
false unguarded `∀ g x y, P ⟨g, x⟩ y → Ans g x y`. -/
theorem supportWhere_ramRunPhase_sub_ans_of_phaseOKG_q (w : ℕ) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool) (Ans : AnsPred I)
    (Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (p : RAMProgram numRegs) (fuel : ℕ) (snap : RAMSnapshot numRegs) (bs : List Bool)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ) {β : Type}
    (m : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (h : PhaseOKG w M enc Ans p fuel snap bs cm ρ m Rel)
    (hQfit : compQFit Ans Q_dom cm ρ)
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (hPA : ∀ g x y, Q_dom g x → P ⟨g, x⟩ y → Ans g x y) :
    supportWhere P (ramRunPhase (spec := wireSpec I) w M p fuel snap bs) ⊆
      supportWhere (wireAnsPred Ans) (ramRunPhase (spec := wireSpec I) w M p fuel snap bs) := by
  obtain ⟨c0, lP, lB, lS, tP, tS, hw, gP, gS, offs, dst, room, time, hb, PreS, ptr, len, hload, hP,
    hpre, hfits, hok, hS, hhalt, hF, hsuf⟩ := h
  obtain ⟨F, hEqA, hJ⟩ := hok ρ hb
  have hc0 : c0.pc = 0 := ramLoad_pc hload
  have hP1 : (gP c0).pc = lP := by
    obtain ⟨⟨hpc, -⟩, -⟩ := hP.post c0 ⟨hc0, rfl⟩ (gP c0) (by simp)
    simpa using hpc
  have hB1 : BlockSpec (spec := wireSpec I) w M p lP lB (fun c => c = gP c0) (fun _ _ => True)
      (time ρ) (fun _ => Option.map Prod.snd <$> F (gP c0)) :=
    (hJ.toBlockSpec.mono (fun c hc => ⟨hc.1, by rw [hc.2]; exact ⟨hpre, hfits⟩⟩)
      (fun _ _ _ h => ⟨h.1, trivial⟩) le_rfl).congr_f (fun c hc => by rw [hc.2])
  have hexit : ∀ z, some z ∈ support (F (gP c0)) → z.2.pc = lP + lB ∧
      FrameDiscipline w enc t hb dst room (time ρ) (gP c0) z.1 z.2 ∧
      z.1 ∈ gsupp I Ans (wireEval cm ρ) := fun z hz =>
    let hp := hJ.post (gP c0) hP1 ⟨hpre, hfits⟩ z.1 z.2 hz
    ⟨hp.1, hp.2.2⟩
  have hsufz := fun z (hz : some z ∈ support (F (gP c0))) =>
    hsuf z.1 z.2 (hexit z hz).1 (hexit z hz).2.1 (hexit z hz).2.2
  have hGQ := wireEval_queriesWithin Ans Q_dom (fun _ => 1) (fun _ => 0) cm ρ hQfit
  have hWF := guardedQueriesWithin_of_compOK_eq (hEqA (gP c0)) hGQ
  have hSubF := supportWhere_sub_ans_of_guardedQueriesWithin Ans Q_dom (fun _ => 1) hWF P hPA
  have hAQ_P := answersInQ_implWhere Ans Q_dom P hPA
  have hEq_P := simulateQ_of_compOK_eq_q (implWhere P) Q_dom (fun _ => 1) Ans hAQ_P cm ρ
    (F (gP c0)) (hEqA (gP c0)) hGQ
  have hnn_P : none ∉ support (simulateQ (implWhere P) (F (gP c0))) := by
    intro hn
    have h1 : none ∈ support (Option.map Prod.fst <$> simulateQ (implWhere P) (F (gP c0))) := by
      rw [support_map]; exact ⟨none, hn, rfl⟩
    rw [hEq_P, support_map] at h1; obtain ⟨_, -, he⟩ := h1; cases he
  have hAQ_A := answersInQ_implWhere Ans Q_dom (wireAnsPred Ans) (fun _ _ _ _ hy => hy)
  have hEq_A := simulateQ_of_compOK_eq_q (implWhere (wireAnsPred Ans)) Q_dom (fun _ => 1) Ans
    hAQ_A cm ρ (F (gP c0)) (hEqA (gP c0)) hGQ
  have hnn_A : none ∉ support (simulateQ (implWhere (wireAnsPred Ans)) (F (gP c0))) := by
    intro hn
    have h1 : none ∈ support
        (Option.map Prod.fst <$> simulateQ (implWhere (wireAnsPred Ans)) (F (gP c0))) := by
      rw [support_map]; exact ⟨none, hn, rfl⟩
    rw [hEq_A, support_map] at h1; obtain ⟨_, -, he⟩ := h1; cases he
  have hPhase_P := PhaseQueriesLe.phase3_sim_eq (implWhere P) w M p fuel snap bs hload hP (F (gP c0)) hB1
    PreS (fun z hz _ => (hsufz z hz).1) hS ptr len hhalt (by omega) hnn_P
    (fun z hz => (hsufz z hz).2.1) (fun z hz => (hsufz z hz).2.2.1)
  have hPhase_A := PhaseQueriesLe.phase3_sim_eq (implWhere (wireAnsPred Ans)) w M p fuel snap bs hload hP
    (F (gP c0)) hB1 PreS (fun z hz _ => (hsufz z hz).1) hS ptr len hhalt (by omega) hnn_A
    (fun z hz => (hsufz z hz).2.1) (fun z hz => (hsufz z hz).2.2.1)
  intro o ho
  rw [supportWhere_eq_support_simulateQ] at ho ⊢
  rw [hPhase_P, support_map] at ho
  rw [hPhase_A, support_map]
  obtain ⟨u, hu, rfl⟩ := ho
  refine ⟨u, ?_, rfl⟩
  rw [← supportWhere_eq_support_simulateQ] at hu ⊢
  exact hSubF hu

/-- **`WireIso` `supportAnsAt` pullback to `supportWhere (wireAnsPred Ans)`** (for `Arm1RunFacts`
on `KeyInd.sig` / `KeyInd.gdh` over target spec `W`). -/
theorem supportAnsAt_wireIso_sub_ans_of_phaseOKG {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (e : WireIso (wireSpec I) W) (w : ℕ) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool) (Ans : AnsPred I)
    (p : RAMProgram numRegs) (fuel : ℕ) (ansW : W.Domain → ℕ)
    (snap : RAMSnapshot numRegs) (bs : List Bool)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ) {β : Type}
    (m : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (h : PhaseOKG w M enc Ans p fuel snap bs cm ρ m Rel)
    (hSA : ∀ g x (a' : W.Range (e.toQ ⟨g, x⟩)), ShortAnsAt W ansW (e.toQ ⟨g, x⟩) a' →
      Ans g x (e.ansBack ⟨g, x⟩ a')) :
    supportAnsAt (spec := W) ansW (ramRunPhase (spec := W) w M p fuel snap bs) ⊆
      supportWhere (wireAnsPred Ans) (ramRunPhase (spec := wireSpec I) w M p fuel snap bs) := by
  intro o ho
  rw [supportAnsAt_eq_supportWhere, ramRunPhase_transport e w M p fuel snap bs] at ho
  have ho' := supportWhere_wireIso_subset e (wireAnsPred Ans) (ShortAnsAt W ansW)
    (fun ⟨g, x⟩ a' ha' => hSA g x a' ha') _ ho
  exact supportWhere_ramRunPhase_sub_ans_of_phaseOKG_q w M enc Ans (fun _ _ => True) p fuel snap bs
    cm ρ m Rel h (compQFit_true Ans cm ρ) (wireAnsPred Ans) (fun _ _ _ _ hy => hy) ho'

/-- **Decoupled `PhaseOKG` from `GenOKCF` and `DesSerOKG`** at arbitrary `(tB, fuel)` (generalizing
`CompileSim.phaseOKG_of_genOKC` so handler steps use per-kind `costAtS` `tB` and `stepFuel`
without touching `pc.xMax`). -/
theorem phaseOKG_of_genOKCF {w : ℕ} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {g : Gen}
    {lB req tB fuel : ℕ} {F : Env Γ → ℕ} (hg : GenOKCF w M enc A g lB req F cm) (pc : PhaseCode)
    (hreq : req ≤ pc.room) (snap : RAMSnapshot numRegs) (bs : List Bool) (ρ : Env Γ)
    (htB : F ρ ≤ tB) (hfuel : pc.tPre + tB + pc.tSuf + 1 ≤ fuel)
    {β : Type} (m : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (hds : DesSerOKG I w M enc A pc (phaseProg pc (g pc.offs pc.dst pc.pre.length)) lB tB snap bs
      cm ρ m Rel)
    (hfits : compFitsW w enc A cm ρ) :
    PhaseOKG w M enc A (phaseProg pc (g pc.offs pc.dst pc.pre.length)) fuel snap bs cm ρ m Rel := by
  obtain ⟨hl, time, htb, ok⟩ := hg
  have hblk : BlockAt (phaseProg pc (g pc.offs pc.dst pc.pre.length)) pc.pre.length
      (g pc.offs pc.dst pc.pre.length) := blockAt_append _ _ _
  have hok := ok _ pc.offs pc.dst pc.room pc.pre.length hreq hblk
  have ht : time ρ ≤ tB := (htb ρ).trans htB
  obtain ⟨c0, tP, tS, hw, gP, gS, hb, PreS, hload, htP, htS, hP, hpre, hS, hsuf⟩ := hds
  have hlen : (g pc.offs pc.dst pc.pre.length).length = lB := hl _ _ _
  refine ⟨c0, pc.pre.length, lB, pc.suf.length, tP, tS, hw, gP, gS, pc.offs, pc.dst, pc.room, time,
    hb, PreS, pc.ptr, pc.len, hload, hP, FramePre.mono_head hpre ht, hfits, hok, hS, ?_, by omega,
    fun v c' hpc hD hv => hsuf (time ρ) ht v c' hpc hD hv⟩
  simp only [phaseProg, List.append_assoc]
  rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega)]
  simp [hlen, show pc.pre.length + lB + pc.suf.length - pc.pre.length - lB - pc.suf.length = 0
    by omega]

end PhaseBridge

end SupportAnsBridge

/-! ## 2. Argument-Relativized Halt-Aware Compiler & Closed PQXDH `RedGenOK{1,2}HT` -/

section ArgOnCompilerHT

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

theorem PrimOKCOnHT.toPrimOKCOn
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {d u : Ty S} {Qx : d.denote → Prop} {w : ℕ} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {g : Gen} {len req : ℕ}
    {cmP : (Δ : List (Ty S)) → Comp O I (d :: Δ) u} {Y : d.denote → ℕ}
    (h : PrimOKCOnHT P Qx w M enc A g len req cmP Y) :
    PrimOKCOn Qx w M enc A g len req cmP Y :=
  ⟨h.1, fun Δ =>
    let ⟨time, hb, ok⟩ := h.2 Δ
    ⟨time, hb, fun p offs dst room o hr hblk x hx ρ hb0 =>
      (ok p offs dst room o hr hblk x hx ρ hb0).1⟩⟩

/-- **Argument-relativized `genCHT_prim`** (halt-aware touched upgrade of `CanonComp.genC_primOn`). -/
theorem genCHT_primOn
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w B : ℕ} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {Γ : List (Ty S)} {d u : Ty S} {Qx : d.denote → Prop} (e : Expr O Γ d)
    (cmP : (Δ : List (Ty S)) → Comp O I (d :: Δ) u) (cm : Comp O I Γ u) {gE gP : Gen}
    {lE rE lP rP : ℕ} {XE X : Env Γ → ℕ} {Y : d.denote → ℕ}
    (hE : GenOKT w M enc B gE lE rE XE e) (hP : PrimOKCOnHT P Qx w M enc A gP lP rP cmP Y)
    (hQ : ∀ ρ, Qx (e.eval ρ))
    (hW : ∀ ρ, wireEval (Comp.bind (Comp.ret e) (cmP Γ)) ρ = wireEval cm ρ)
    (hfit : ∀ ρ, EnvFitsW w enc ρ → compFitsW w enc A cm ρ →
      compFitsW w enc A (Comp.bind (Comp.ret e) (cmP Γ)) ρ)
    (hX : ∀ ρ, B * e.cost + XE ρ + Y (e.eval ρ) + 6 ≤ B * cm.cost + X ρ) :
    GenOKCHT P w M enc A B (codePrim gE lE gP) (lE + lP + 6) (max 3 (max (rE + 1) (rP + 2))) X cm := by
  refine GenOKCHT.of_genOKC
    (CanonComp.genC_primOn e cmP cm hE.toGenOK (PrimOKCOnHT.toPrimOKCOn hP) hQ hW hfit hX) ?_
  obtain ⟨hlE, tE, hbE, okE⟩ := hE
  obtain ⟨hlP, hPΓ⟩ := hP
  obtain ⟨tP, hbP, okP⟩ := hPΓ Γ
  refine ⟨fun ρ => tE ρ + tP (.cons (e.eval ρ) ρ) + 6, fun ρ => ?_, ?_⟩
  · have := hbE ρ; have := hbP (e.eval ρ) ρ; have := hX ρ
    show tE ρ + tP (.cons (e.eval ρ) ρ) + 6 ≤ B * cm.cost + X ρ; omega
  intro p offs dst room o hr hblk ρ hb
  simp only [codePrim] at hblk
  have hE' := hblk.left.left
  have hP' := blockAt_cast (o + lE) hblk.left.right (by rw [hlE])
  have hfin := blockAt_cast (o + lE + lP) hblk.right
    (by simp only [List.length_append, hlE, hlP]; omega)
  have hRetHT := CompOKGHT_ret (I := I) (A := A) P e
    (okE p offs (dst + 1) (room - 1) o (by omega) hE')
  obtain ⟨Fc, -, hJc⟩ := hRetHT.1 ρ hb
  obtain ⟨⟨Fk0, -, hJk⟩, hTchP⟩ := okP p ((dst + 1) :: offs) (dst + 2) (room - 2) (o + lE)
    (by omega) hP' (e.eval ρ) (hQ ρ) ρ hb
  have hFinEx : BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M p ((o + lE) + lP) 6
      (fun c₂ => c₂.data.regs regFp + (dst + 2) < c₂.data.regs regHp + 6)
      (fun c₂ => c₂.data.regs regHp + 6) := by
    have hblkF : BlockAt p ((o + lE) + lP) (copyFin (dst + 2) dst) := by
      simpa [Nat.add_assoc] using hfin
    simpa [copyFin_length] using
      simple_blockExitsHaltTouchedWhere (P := P) (copyFin (dst + 2) dst) hblkF
        (copyFin_isSimpleAll _ _)
        (fun c₂ _ hlt => copyFin_instrsTouchedBelow (dst + 2) dst hlt (by omega))
  have hPF : BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M p (o + lE) (lP + 6)
      (fun c₁ => FramePre w enc (.cons (e.eval ρ) ρ) ((dst + 1) :: offs) hb (dst + 2) (room - 2)
        (tP (.cons (e.eval ρ) ρ)) c₁ ∧ compFitsW w enc A (cmP Γ) (.cons (e.eval ρ) ρ))
      (fun c₁ => c₁.data.regs regHp + (tP (.cons (e.eval ρ) ρ) + 6)) :=
    blockExitsHaltTouchedWhere_seq hJk.toBlockSpec hTchP hFinEx
      (fun _ _ h => h)
      (fun _ _ _ => by omega)
      (fun c₁ c₂ _ ⟨hPk, _⟩ _ _ ⟨_, _, hdk, _⟩ => by
        have hfp_eq : c₂.data.regs regFp = c₁.data.regs regFp := hdk.1
        have hhp_le : c₁.data.regs regHp ≤ c₂.data.regs regHp := hdk.2.1
        have hhp_ub : c₂.data.regs regHp ≤ c₁.data.regs regHp + tP (.cons (e.eval ρ) ρ) := hdk.2.2.1
        have hwin : c₁.data.regs regFp + (dst + 2) + (room - 2) ≤ hb := hPk.2.2.2.1
        have hbh' : hb ≤ c₁.data.regs regHp := hPk.2.2.2.2.1
        exact ⟨by omega, by omega⟩)
  have hAll := blockHaltTouchedWhere_seq
    (PreA := fun c₀ => FramePre w enc ρ offs hb dst room (tE ρ + tP (.cons (e.eval ρ) ρ) + 6) c₀ ∧
      compFitsW w enc A cm ρ)
    (B := fun c₀ => c₀.data.regs regHp + (tE ρ + tP (.cons (e.eval ρ) ρ) + 6))
    hJc.toBlockSpec
    ((hRetHT.2 ρ hb).mono
      (fun c₀ _ h =>
        let hfb := hfit ρ h.1.2.2.2.2.2.2 h.2
        ⟨FramePre.mono_head (pre_of_mid (dst' := dst + 1) (room' := room - 1) h.1
          (Mid.refl dst room c₀) (Nat.zero_le _) (by omega) (by omega)) (by omega),
          (fits_bind.1 hfb).1⟩)
      (fun _ _ _ => le_rfl))
    hPF
    (fun c₀ _ h =>
      let hfb := hfit ρ h.1.2.2.2.2.2.2 h.2
      ⟨FramePre.mono_head (pre_of_mid (dst' := dst + 1) (room' := room - 1) h.1
        (Mid.refl dst room c₀) (Nat.zero_le _) (by omega) (by omega)) (by omega),
        (fits_bind.1 hfb).1⟩)
    (fun _ _ _ => by omega)
    (fun c₀ c₁ _ ⟨hP₀, hfit₀⟩ _ _ ⟨a, _, hdc, hga⟩ => by
      have hfb := hfit ρ hP₀.2.2.2.2.2.2 hfit₀
      obtain rfl := eq_of_mem_gsupp_ret hga
      have hv := (fits_bind.1 hfb).2 (e.eval ρ) hga
      have hP₁ := bind_keyK (tB := tP (.cons (e.eval ρ) ρ)) (by omega) (by omega) hP₀ hdc hv.1
      have hhp_ub : c₁.data.regs regHp ≤ c₀.data.regs regHp + tE ρ := hdc.2.2.1
      exact ⟨⟨hP₁, hv.2⟩, by omega⟩)
  simpa [Nat.add_assoc] using hAll

theorem genCHT_queryAtOn
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w B : ℕ} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {Γ : List (Ty S)} (g : I.Tag) {Qx : (I.dom g).denote → Prop}
    (e : Expr O Γ (I.dom g)) {ge : Gen} {le re : ℕ} {Xe : Env Γ → ℕ} {gQ : Gen} {lQ rQ : ℕ}
    {XQ : (I.dom g).denote → ℕ}
    (hP : PrimOKCOnHT (O := O) P Qx w M enc A gQ lQ rQ (fun _ => Comp.query g (.var .zero))
      (fun x => B * I.qCost g + XQ x))
    (hQ : ∀ ρ, Qx (e.eval ρ))
    (hE : GenOKT w M enc B ge le re Xe e) :
    GenOKCHT P w M enc A B (codePrim ge le gQ) (le + lQ + 6) (max 3 (max (re + 1) (rQ + 2)))
      (fun ρ => Xe ρ + (XQ (e.eval ρ) + 6)) (Comp.query g e) := by
  refine genCHT_primOn P e (fun _ => Comp.query g (.var .zero)) (Comp.query g e) hE hP hQ
    (fun _ => by simp only [wireEval, Expr.eval]; rfl) ?_
    (fun _ => by simp only [Comp.cost, Nat.mul_add]; omega)
  intro ρ he ⟨hx, hs⟩
  refine ⟨hx, fun x hxs => ?_⟩
  obtain rfl := eq_of_mem_gsupp_ret hxs
  exact ⟨exprFitsW_val w enc e ρ he hx, trivial, hs⟩

/-- **Op- and argument-relativized static halt-aware `Comp` compiler (`GenOKCHT P`).** -/
theorem asmCompileComp_ok_ops_argOnHT
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w B : ℕ} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {Uo : O.Op → Prop} (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I) (mc : CompMapCfmCode)
    (U : (g : I.Tag) → (I.dom g).denote → Prop)
    (hE : ExtOKOnT Uo w M enc B E)
    (hsc : SampCodeOKHT (O := O) P (w := w) (M := M) (enc := enc) (A := A) B sc)
    (hqc : QueryCodeOKArgOnHT (O := O) P w M enc A B U qc)
    (hmc : CompMapCfmOKHT (O := O) P w M enc A B mc)
    (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {X : Env Γ → ℕ}
    (hX : CompXB A E (asmExtCodeC sc qc mc) cm X) (hU : QueriesArgIn U cm) (hO : CompOps Uo cm) :
    GenOKCHT P w M enc A B (compileComp w E (asmExtCodeC sc qc mc) cm)
      (compLen E (asmExtCodeC sc qc mc) cm) (compReq E (asmExtCodeC sc qc mc) cm) X cm := by
  have hExpr := fun {Γ' : List (Ty S)} {t' : Ty S} (e : Expr O Γ' t') (he : ExprOps Uo e) =>
    compileExpr_okOnT (M := M) (enc := enc) E hE hB hw e he
  revert hU hO
  induction hX with
  | ret e X h =>
    intro _ hO
    obtain ⟨hl, time, hb, ok⟩ := hExpr e hO
    refine ⟨hl, time, fun ρ => ?_, fun p offs dst room o hr hblk =>
      CompOKGHT_ret P e (ok p offs dst room o hr hblk)⟩
    have := hb ρ; have := h ρ
    simp only [Comp.cost, Nat.mul_add, Nat.mul_one]; omega
  | bind c k Xc Xk X _ _ h ihc ihk =>
    intro hU hO
    exact genCHT_bind P c k (ihc hU.1 hO.1) (ihk hU.2 hO.2) h (by omega)
  | ite b c d Xc Xd X _ _ h ihc ihd =>
    intro hU hO
    exact (genCHT_ite P b c d (hExpr b hO.1) (ihc hU.1 hO.2.1) (ihd hU.2 hO.2.2)
      (by omega)).mono_X h
  | caseOpt e n s Xn Xs X _ _ h ihn ihs =>
    intro hU hO
    exact (genCHT_caseOpt P e n s (hExpr e hO.1) (ihn hU.1 hO.2.1) (ihs hU.2 hO.2.2)
      (by omega)).mono_X h
  | caseSum e l r Xl Xr X _ _ h ihl ihr =>
    intro hU hO
    exact (genCHT_caseSum P e l r (hExpr e hO.1) (ihl hU.1 hO.2.1) (ihr hU.2 hO.2.2)
      (by omega)).mono_X h
  | sample s e X h =>
    intro _ hO
    exact (genCHT_sample P s e hsc (hExpr e hO)).mono_X h
  | query g e X h =>
    intro hU hO
    exact (genCHT_queryAtOn P g e (hqc g) hU (hExpr e hO)).mono_X h
  | iter n e body Xb Y X _ hY h ihb =>
    intro hU hO
    exact (genCHT_iter P n e body Y (hExpr e hO.1) (ihb hU hO.2) hY (by omega)).mono_X h
  | findM K l p Xp X _ h ihp =>
    intro hU hO
    exact (genCHT_findM P K l p (hExpr l hO.1) (ihp hU hO.2) (by omega)).mono_X h
  | anyM K l p Xp X _ h ihp =>
    intro hU hO
    exact (genCHT_anyM P K l p (hExpr l hO.1) (ihp hU hO.2) (by omega)).mono_X h
  | mapM K l f Xf X _ h ihf =>
    intro hU hO
    exact (hmc.mapM_ok K l f _ _ _ _ _ _ _ _ (hExpr l hO.1) (ihf hU hO.2)).mono_X h
  | consumeFirstM K l p mk Xp X _ h ihp =>
    intro hU hO
    exact (hmc.consumeFirstM_ok K l p mk _ _ _ _ _ _ _ _ _ _ _ _ (hExpr l hO.1)
      (ihp hU hO.2.1) (hExpr mk hO.2.2)).mono_X h
  | foldM K l z f Xf Y X _ hY h ihf =>
    intro hU hO
    exact (genCHT_foldM P K l z f Y (hExpr l hO.1) (hExpr z hO.2.1) (ihf hU hO.2.2) hY
      (by omega)).mono_X h

/-- **Op- and argument-relativized input-specialized (`costAtS`) halt-aware `Comp` compiler
(`GenOKCFHT P`).** -/
theorem asmCompileComp_okAt_ops_argOnHT
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w B : ℕ} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {Uo : O.Op → Prop} (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I) (mc : CompMapCfmCode)
    (U : (g : I.Tag) → (I.dom g).denote → Prop)
    (hE : ExtOKOnT Uo w M enc B E)
    (hsc : SampCodeOKHT (O := O) P (w := w) (M := M) (enc := enc) (A := A) B sc)
    (hqc : QueryCodeOKArgOnHT (O := O) P w M enc A B U qc)
    (hmc : CompMapCfmOKHT (O := O) P w M enc A B mc)
    (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {X : Env Γ → ℕ}
    (hX : CompXB A E (asmExtCodeC sc qc mc) cm X) (hU : QueriesArgIn U cm) (hO : CompOps Uo cm) :
    GenOKCFHT P w M enc A (compileComp w E (asmExtCodeC sc qc mc) cm)
      (compLen E (asmExtCodeC sc qc mc) cm) (compReq E (asmExtCodeC sc qc mc) cm)
      (fun ρ => B * costAtS cm ρ + X ρ) cm := by
  have hExpr := fun {Γ' : List (Ty S)} {t' : Ty S} (e : Expr O Γ' t') (he : ExprOps Uo e) =>
    compileExpr_okOnT (M := M) (enc := enc) E hE hB hw e he
  have hECAt : ExtOKCAtHT P w M enc A B (asmExtCodeC (O := O) sc qc mc) :=
    asmExtOKCAtHT P (B := B) sc qc mc (by omega)
  have hStatic := fun {Γ' : List (Ty S)} {t' : Ty S} {cm' : Comp O I Γ' t'} {X' : Env Γ' → ℕ}
      (hx : CompXB A E (asmExtCodeC sc qc mc) cm' X') (hu : QueriesArgIn U cm')
      (ho : CompOps Uo cm') =>
    asmCompileComp_ok_ops_argOnHT P E sc qc mc U hE hsc hqc hmc hB hw hx hu ho
  revert hU hO
  induction hX with
  | ret e X h => intro hU hO; exact hStatic (CompXB.ret e X h) hU hO
  | bind c k Xc Xk X _ _ h ihc ihk =>
    intro hU hO
    refine (genCFHT_bind P c k (fun ρ => B * (match c.pureEval? ρ with
        | Option.some x => costAtS k (.cons x ρ)
        | Option.none => k.cost) + (X ρ - Xc ρ)) (ihc hU.1 hO.1) (ihk hU.2 hO.2) ?_).mono ?_
    · intro ρ x hx
      have h2 := (h ρ).2 x hx
      rcases hp : c.pureEval? ρ with _ | x0
      · have := Nat.mul_le_mul_left B (costAtS_le_cost k (.cons x ρ)); dsimp only; omega
      · have hxx := eq_of_mem_gsupp_of_pureEval? A hp hx
        subst hxx; dsimp only; omega
    · intro ρ
      have h1 := (h ρ).1
      rcases hp : c.pureEval? ρ with _ | x0 <;>
        simp only [costAtS, hp, Nat.mul_add, Nat.mul_one] <;> omega
  | ite b c d Xc Xd X _ _ h ihc ihd =>
    intro hU hO
    refine (hECAt.ite_okF b c d _ _ _ _ _ _ _ _ _ _ _ _ (hExpr b hO.1)
      (ihc hU.1 hO.2.1) (ihd hU.2 hO.2.2)).mono fun ρ => ?_
    have h1 := h ρ
    dsimp only [costAtS]
    split_ifs at h1 ⊢ <;> simp only [Nat.mul_add, Nat.mul_one] <;> omega
  | caseOpt e n s Xn Xs X _ _ h ihn ihs =>
    intro hU hO
    refine (hECAt.caseOpt_okF e n s _ _ _ _ _ _ _ _ _ _ _ _ (hExpr e hO.1)
      (ihn hU.1 hO.2.1) (ihs hU.2 hO.2.2)).mono fun ρ => ?_
    have h1 := h ρ
    dsimp only [costAtS]
    rcases he : e.eval ρ with _ | x <;> simp only [he, Option.elim] at h1 ⊢ <;>
      simp only [Nat.mul_add, Nat.mul_one] <;> omega
  | caseSum e l r Xl Xr X _ _ h ihl ihr =>
    intro hU hO
    refine (hECAt.caseSum_okF e l r _ _ _ _ _ _ _ _ _ _ _ _ (hExpr e hO.1)
      (ihl hU.1 hO.2.1) (ihr hU.2 hO.2.2)).mono fun ρ => ?_
    have h1 := h ρ
    dsimp only [costAtS]
    rcases he : e.eval ρ with x | y <;> simp only [he, Sum.elim_inl, Sum.elim_inr] at h1 ⊢ <;>
      simp only [Nat.mul_add, Nat.mul_one] <;> omega
  | sample s e X h => intro hU hO; exact hStatic (CompXB.sample s e X h) hU hO
  | query g e X h => intro hU hO; exact hStatic (CompXB.query g e X h) hU hO
  | iter n e body Xb Y X hb hY h _ =>
    intro hU hO; exact hStatic (CompXB.iter n e body Xb Y X hb hY h) hU hO
  | findM K l p Xp X hp h _ =>
    intro hU hO; exact hStatic (CompXB.findM K l p Xp X hp h) hU hO
  | anyM K l p Xp X hp h _ =>
    intro hU hO; exact hStatic (CompXB.anyM K l p Xp X hp h) hU hO
  | mapM K l f Xf X hf h _ =>
    intro hU hO; exact hStatic (CompXB.mapM K l f Xf X hf h) hU hO
  | consumeFirstM K l p mk Xp X hp h _ =>
    intro hU hO; exact hStatic (CompXB.consumeFirstM K l p mk Xp X hp h) hU hO
  | foldM K l z f Xf Y X hf hY h _ =>
    intro hU hO; exact hStatic (CompXB.foldM K l z f Xf Y X hf hY h) hU hO

/-- Bundled static (`GenOKCHT`) + input-specialized (`costAtS` `GenOKCFHT`) halt-aware compiler
certificate for all 3 phases of a 1-stage `CostedReduction` at `wireAnsPred A`. -/
structure RedGenOK1HT {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut out : Ty S} (B w : ℕ) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) : Prop where
  init : ∀ {X}, CompXB A E EC R.init X →
    GenOKCHT (wireAnsPred A) w M enc A B (compileComp w E EC R.init)
      (compLen E EC R.init) (compReq E EC R.init) X R.init
  handle : ∀ {X}, CompXB A E EC R.handle X →
    GenOKCHT (wireAnsPred A) w M enc A B (compileComp w E EC R.handle)
      (compLen E EC R.handle) (compReq E EC R.handle) X R.handle
  handleAt : ∀ {X}, CompXB A E EC R.handle X →
    GenOKCFHT (wireAnsPred A) w M enc A (compileComp w E EC R.handle)
      (compLen E EC R.handle) (compReq E EC R.handle)
      (fun ρ => B * costAtS R.handle ρ + X ρ) R.handle
  finish : ∀ {X}, CompXB A E EC R.finish X →
    GenOKCHT (wireAnsPred A) w M enc A B (compileComp w E EC R.finish)
      (compLen E EC R.finish) (compReq E EC R.finish) X R.finish

/-- Bundled static (`GenOKCHT`) + input-specialized (`costAtS` `GenOKCFHT`) halt-aware compiler
certificate for all 6 phases of a 2-stage `TwoStageCostedReduction` at `wireAnsPred A`. -/
structure RedGenOK2HT {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S} (B w : ℕ) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) : Prop where
  init : ∀ {X}, CompXB A E EC R.init X →
    GenOKCHT (wireAnsPred A) w M enc A B (compileComp w E EC R.init)
      (compLen E EC R.init) (compReq E EC R.init) X R.init
  handlePre : ∀ {X}, CompXB A E EC R.handlePre X →
    GenOKCHT (wireAnsPred A) w M enc A B (compileComp w E EC R.handlePre)
      (compLen E EC R.handlePre) (compReq E EC R.handlePre) X R.handlePre
  handlePreAt : ∀ {X}, CompXB A E EC R.handlePre X →
    GenOKCFHT (wireAnsPred A) w M enc A (compileComp w E EC R.handlePre)
      (compLen E EC R.handlePre) (compReq E EC R.handlePre)
      (fun ρ => B * costAtS R.handlePre ρ + X ρ) R.handlePre
  chDone : ∀ {X}, CompXB A E EC R.chDone X →
    GenOKCHT (wireAnsPred A) w M enc A B (compileComp w E EC R.chDone)
      (compLen E EC R.chDone) (compReq E EC R.chDone) X R.chDone
  resume : ∀ {X}, CompXB A E EC R.resume X →
    GenOKCHT (wireAnsPred A) w M enc A B (compileComp w E EC R.resume)
      (compLen E EC R.resume) (compReq E EC R.resume) X R.resume
  handlePost : ∀ {X}, CompXB A E EC R.handlePost X →
    GenOKCHT (wireAnsPred A) w M enc A B (compileComp w E EC R.handlePost)
      (compLen E EC R.handlePost) (compReq E EC R.handlePost) X R.handlePost
  handlePostAt : ∀ {X}, CompXB A E EC R.handlePost X →
    GenOKCFHT (wireAnsPred A) w M enc A (compileComp w E EC R.handlePost)
      (compLen E EC R.handlePost) (compReq E EC R.handlePost)
      (fun ρ => B * costAtS R.handlePost ρ + X ρ) R.handlePost
  finish : ∀ {X}, CompXB A E EC R.finish X →
    GenOKCHT (wireAnsPred A) w M enc A B (compileComp w E EC R.finish)
      (compLen E EC R.finish) (compReq E EC R.finish) X R.finish

theorem gen_of_asmOps_argOnHT {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut out : Ty S} {Uo : O.Op → Prop} {w B : ℕ} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I) (mc : CompMapCfmCode)
    (U : (g : I.Tag) → (I.dom g).denote → Prop)
    (R : CostedReduction O I G Cd rIn aIn aOut out)
    (hE : ExtOKOnT Uo w M enc B E)
    (hsc : SampCodeOKHT (O := O) (wireAnsPred A) (w := w) (M := M) (enc := enc) (A := A) B sc)
    (hqc : QueryCodeOKArgOnHT (O := O) (wireAnsPred A) w M enc A B U qc)
    (hmc : CompMapCfmOKHT (O := O) (wireAnsPred A) w M enc A B mc)
    (hU : RedQueriesArgIn U R) (hO : RedOps Uo R) (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B) :
    RedGenOK1HT B w M enc A E (asmExtCodeC sc qc mc) R where
  init hX := asmCompileComp_ok_ops_argOnHT (wireAnsPred A) E sc qc mc U hE hsc hqc hmc hB hw hX
    hU.init hO.1
  handle hX := asmCompileComp_ok_ops_argOnHT (wireAnsPred A) E sc qc mc U hE hsc hqc hmc hB hw hX
    hU.handle hO.2.1
  handleAt hX := asmCompileComp_okAt_ops_argOnHT (wireAnsPred A) E sc qc mc U hE hsc hqc hmc hB hw
    hX hU.handle hO.2.1
  finish hX := asmCompileComp_ok_ops_argOnHT (wireAnsPred A) E sc qc mc U hE hsc hqc hmc hB hw hX
    hU.finish hO.2.2

theorem gen2_of_asmOps_argOnHT {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S} {Uo : O.Op → Prop} {w B : ℕ} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I) (mc : CompMapCfmCode)
    (U : (g : I.Tag) → (I.dom g).denote → Prop)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (hE : ExtOKOnT Uo w M enc B E)
    (hsc : SampCodeOKHT (O := O) (wireAnsPred A) (w := w) (M := M) (enc := enc) (A := A) B sc)
    (hqc : QueryCodeOKArgOnHT (O := O) (wireAnsPred A) w M enc A B U qc)
    (hmc : CompMapCfmOKHT (O := O) (wireAnsPred A) w M enc A B mc)
    (hU : RedQueriesArgIn2 U R) (hO : RedOps2 Uo R) (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B) :
    RedGenOK2HT B w M enc A E (asmExtCodeC sc qc mc) R where
  init hX := asmCompileComp_ok_ops_argOnHT (wireAnsPred A) E sc qc mc U hE hsc hqc hmc hB hw hX
    hU.init hO.init
  handlePre hX := asmCompileComp_ok_ops_argOnHT (wireAnsPred A) E sc qc mc U hE hsc hqc hmc hB hw
    hX hU.handlePre hO.handlePre
  handlePreAt hX := asmCompileComp_okAt_ops_argOnHT (wireAnsPred A) E sc qc mc U hE hsc hqc hmc hB
    hw hX hU.handlePre hO.handlePre
  chDone hX := asmCompileComp_ok_ops_argOnHT (wireAnsPred A) E sc qc mc U hE hsc hqc hmc hB hw hX
    hU.chDone hO.chDone
  resume hX := asmCompileComp_ok_ops_argOnHT (wireAnsPred A) E sc qc mc U hE hsc hqc hmc hB hw hX
    hU.resume hO.resume
  handlePost hX := asmCompileComp_ok_ops_argOnHT (wireAnsPred A) E sc qc mc U hE hsc hqc hmc hB hw
    hX hU.handlePost hO.handlePost
  handlePostAt hX := asmCompileComp_okAt_ops_argOnHT (wireAnsPred A) E sc qc mc U hE hsc hqc hmc hB
    hw hX hU.handlePost hO.handlePost
  finish hX := asmCompileComp_ok_ops_argOnHT (wireAnsPred A) E sc qc mc U hE hsc hqc hmc hB hw hX
    hU.finish hO.finish

end ArgOnCompilerHT

/-! ### 2b. Per-Tag & Uniform Native `QueryCodeOKArgOnHT` + Closed All-10-Arm `RedGenOK{1,2}HT` -/

section NativeQueryArgOnHT

variable {ιT ιW : Type} {T : OracleSpec ιT} {I : Iface pqAtomicSig T} {W : OracleSpec ιW}
  [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]

theorem querySerReSamp_t {B : PqIfaceAnsBridge I W} {w : ℕ} (Sr : PqIfaceQuerySer B w)
    (f : SampFn I) (hSr : PqIfaceQuerySerT Sr) :
    PqIfaceQuerySerT (querySerReSamp Sr f) :=
  fun g => hSr g

/-- Per-tag argument-relativized `PrimOKCOnHT` for `nativeQueryCodeG Sr hw capG`. -/
theorem pqQuerySer_primOKCOnG_HT {B : PqIfaceAnsBridge I W} {w : ℕ} (Sr : PqIfaceQuerySer B w)
    (hSr : PqIfaceQuerySerT Sr) {O : Ops pqAtomicSig} {capG : I.Tag → ℕ} {M : RAMMacros}
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (hw : 0 < w) (g : I.Tag) (hcap : Fits w (capG g)) (Qx : (I.dom g).denote → Prop)
    (hencQ : ∀ x, qEnc I g x = BitCodec.encode (B.toQ g x))
    (hsplit : ∀ g' x y, aEnc I g' x y = qEnc I g' x ++ layEnc sEnc (B.codLay g') y)
    (hdec : ∀ x, Qx x → BitCodec.decode (α := Σ g' : I.Tag, (I.dom g').denote)
      (qEnc I g x) = some (⟨g, x⟩, []))
    (hPA : ∀ x y, P ⟨g, x⟩ y → nativeAnsAG B capG g x y) :
    PrimOKCOnHT (O := O) P Qx w M sEnc (nativeAnsAG B capG)
      ((nativeQueryCodeG Sr hw capG).gQ g)
      ((nativeQueryCodeG Sr hw capG).lQ g)
      ((nativeQueryCodeG Sr hw capG).rQ g)
      (fun _ => Comp.query g (.var .zero))
      ((nativeQueryCodeG Sr hw capG).XQ g) := by
  have hOn := PqQuerySerG.pqQuerySer_primOKCOnG (O := O) (M := M) Sr hw g hcap Qx hencQ hsplit hdec
  refine ⟨hOn.1, fun Δ => ?_⟩
  obtain ⟨time, htb, okOn⟩ := hOn.2 Δ
  refine ⟨fun ρ => (nativeQueryCodeG Sr hw capG).XQ g (envHead ρ), fun _ _ => le_rfl, ?_⟩
  intro p offs dst room o hroom hblk x hxQ ρ' hb
  refine ⟨?_, ?_⟩
  · obtain ⟨F, hEq, hJ⟩ := okOn p offs dst room o hroom hblk x hxQ ρ' hb
    have hle := htb x ρ'
    exact ⟨F, hEq,
      (hJ.mono (fun _ hc => ⟨FramePre.mono_head hc.1 hle, hc.2⟩)
        (fun _ _ _ _ hp => ⟨Compile.CompileCodec.frameDiscipline_mono hp.1 hle, hp.2⟩) hle)⟩
  · simp only [envHead_cons]
    dsimp only [nativeQueryCodeG, PqIfaceQuerySer.nativeQueryCode] at hroom hblk ⊢
    have hBS : BlockAt p (o + 4) (Sr.serCode g (o + 4)) := blockAt_cast _
      hblk.left.left.left.left.left.right (by simp [qSeg1, loadSlot])
    have hBG : BlockAt p (o + (4 + Sr.serLen g) + 1)
        (pqLenGuardBlk (capG g) (o + (4 + Sr.serLen g) + 1)) := by
      have hoG : o + 4 + Sr.serLen g + 1 = o + (4 + Sr.serLen g) + 1 := by omega
      have hb' := hblk; simp only [codeQueryN] at hb'; rw [hoG] at hb'
      exact blockAt_cast _ hb'.left.left.left.right
        (by simp [qSeg1, loadSlot, Sr.serCode_length]; omega)
    have hBD : BlockAt p (o + (4 + Sr.serLen g) + 1 + (5 + 4))
        (B.desCode w hw g (o + (4 + Sr.serLen g) + 1 + 5 + 4)) := by
      have hoG : o + 4 + Sr.serLen g + 1 = o + (4 + Sr.serLen g) + 1 := by omega
      have hb' := hblk; simp only [codeQueryN] at hb'; rw [hoG] at hb'
      exact blockAt_cast _ hb'.left.right
        (by simp [qSeg1, qSeg3N, loadSlot, Sr.serCode_length, pqLenGuardBlk_length]; omega)
    rw [show o + (4 + Sr.serLen g) + 1 + 5 + 4 = o + (4 + Sr.serLen g) + 1 + (5 + 4) by omega]
      at hBD
    have hG_tag : AGuardTagHT P w M (nativeAnsAG B capG) g p (o + (4 + Sr.serLen g) + 1) 5
        Compile.QueryG.regQ Compile.Phase.regC Compile.Phase.regT (fun _ => 4) :=
      AGuardTagHT.iff_tag (fun _ _ => Iff.rfl)
        (pqBridge_lenGuard_aGuardTagHT B P hsplit hcap hBG hPA)
    exact codeQueryN_haltTouched_at_suf (KeepD := (· = regFp)) P hw g (Sr.serCode_length g)
      (pqLenGuardBlk_length (capG g)) (B.desCode_length w hw g) serKeepN_regFp_regQ rfl hroom hblk
      x ρ' _
      (pqQuerySer_serFOKT Sr hSr hw g M p (o + 4) hb hBS)
      (fun n ws ⟨hws, hn⟩ => by
        rw [← hencQ x] at hws hn
        obtain ⟨k, -, he⟩ := DslWordCodecProofs.packBits_spec hw (qEnc I g x)
        refine ⟨congrArg List.length hws, hn, [], ?_⟩
        rw [hws, hn, he]; simpa using hdec x hxQ)
      hG_tag
      (pqBridge_desFOKNT_of_fits B hw g M p _ hb hBD)
      (Lsuf := fun _ => capG g)
      (fun y hy => ⟨layEnc sEnc (B.codLay g) y, ⟨rfl, fits_mono hy hcap⟩, hy, hsplit g x y⟩)
      (L := fun z => (BitCodec.encode (B.toQ g z)).length + capG g)
      (tG := fun _ => 4)
      (fun y hy => by
        rw [hsplit g x y, List.length_append, hencQ x]
        exact Nat.add_le_add_left hy _)
      (ndesSlopeTD_mono (B.codLay g) w) le_rfl

/-- Closed `QueryCodeOKArgOnHT` for `nativeQueryCodeG Sr hw capG` at `wireAnsPred (nativeAnsAG B capG)`. -/
theorem pqQuerySer_queryCodeOKArgOnG_HT (hLW : LawfulBitCodec W.Domain)
    {B : PqIfaceAnsBridge I W} {w : ℕ} (Sr : PqIfaceQuerySer B w) (hSr : PqIfaceQuerySerT Sr)
    (ws : WireSec W T I)
    (htoQ : ∀ g x, ws.toQ g x = B.toQ g x)
    (hpair : ∀ g x y,
      BitCodec.encode (⟨ws.toQ g x, ws.ansFwd g x y⟩ : Σ q : W.Domain, W.Range q) =
        BitCodec.encode (⟨B.toQ g x, B.ansFwd g x y⟩ : Σ q : W.Domain, W.Range q))
    {O : Ops pqAtomicSig} {capG : I.Tag → ℕ} {Bm : ℕ} {M : RAMMacros}
    (hw : 0 < w) (hcap : ∀ g, Fits w (capG g))
    (U : (g : I.Tag) → (I.dom g).denote → Prop)
    (hRet : ∀ g x, U g x → ws.ofQ (ws.toQ g x) = ⟨g, x⟩) :
    letI := ws.domCodec
    letI := ws.pairCodec
    QueryCodeOKArgOnHT (O := O) (wireAnsPred (nativeAnsAG B capG)) w M sEnc (nativeAnsAG B capG)
      Bm U (nativeQueryCodeG Sr hw capG) :=
  letI := ws.domCodec
  letI := ws.pairCodec
  fun g =>
    (pqQuerySer_primOKCOnG_HT Sr hSr (wireAnsPred (nativeAnsAG B capG)) hw g (hcap g) (U g)
      (fun x => by show BitCodec.encode (ws.toQ g x) = _; rw [htoQ g x])
      (fun g' x y => by
        show BitCodec.encode (⟨ws.toQ g' x, ws.ansFwd g' x y⟩ : Σ q : W.Domain, W.Range q) =
          BitCodec.encode (ws.toQ g' x) ++ layEnc sEnc (B.codLay g') y
        rw [hpair g' x y, htoQ g' x]
        exact B.pair_encode_split g' x y)
      (fun x hx => decode_encode_of_retract hLW ws (hRet g x hx))
      (fun _ _ hy => hy)).mono_time
      (fun _ => Nat.le_add_left _ (Bm * I.qCost g))

/-- Closed `QueryCodeOKArgOnHT` for uniform `Sr.nativeQueryCode hw cap` at `wireAnsPred (B.nativeAnsA cap)`. -/
theorem pqQuerySer_queryCodeOKArgOnHT (hLW : LawfulBitCodec W.Domain)
    {B : PqIfaceAnsBridge I W} {w : ℕ} (Sr : PqIfaceQuerySer B w) (hSr : PqIfaceQuerySerT Sr)
    (ws : WireSec W T I)
    (htoQ : ∀ g x, ws.toQ g x = B.toQ g x)
    (hpair : ∀ g x y,
      BitCodec.encode (⟨ws.toQ g x, ws.ansFwd g x y⟩ : Σ q : W.Domain, W.Range q) =
        BitCodec.encode (⟨B.toQ g x, B.ansFwd g x y⟩ : Σ q : W.Domain, W.Range q))
    {O : Ops pqAtomicSig} {cap Bm : ℕ} {M : RAMMacros}
    (hw : 0 < w) (hcap : Fits w cap)
    (U : (g : I.Tag) → (I.dom g).denote → Prop)
    (hRet : ∀ g x, U g x → ws.ofQ (ws.toQ g x) = ⟨g, x⟩) :
    letI := ws.domCodec
    letI := ws.pairCodec
    QueryCodeOKArgOnHT (O := O) (wireAnsPred (B.nativeAnsA cap)) w M sEnc (B.nativeAnsA cap) Bm U
      (Sr.nativeQueryCode hw cap) :=
  pqQuerySer_queryCodeOKArgOnG_HT hLW Sr hSr ws htoQ hpair hw (fun _ => hcap) U hRet

end NativeQueryArgOnHT

section ClosedPqRedGenOKHT

private theorem redQueriesArgIn_reSamp1 {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut out : Ty pqAtomicSig} (f : SampFn I) {V : I.Tag → Prop}
    {R : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out}
    (h : Compile.CompileSimOn.RedQueriesIn V R) :
    RedQueriesArgIn (I := reSampI I f) (fun g _ => V g) (reSampR f R) :=
  ⟨(queriesArgIn_reSampC f R.init).mpr (QueriesArgIn.of_queriesIn _ h.init),
   (queriesArgIn_reSampC f R.handle).mpr (QueriesArgIn.of_queriesIn _ h.handle),
   (queriesArgIn_reSampC f R.finish).mpr (QueriesArgIn.of_queriesIn _ h.finish)⟩

private theorem redQueriesArgIn_reSamp2 {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig} (f : SampFn I) {V : I.Tag → Prop}
    {R : TwoStageCostedReduction pqAtomicOps I G Cd rIn aIn aOut ch rIn2 out}
    (h : Compile.CompileSim2On.RedQueriesIn2 V R) :
    RedQueriesArgIn2 (I := reSampI I f) (fun g _ => V g) (reSampR2 f R) :=
  ⟨(queriesArgIn_reSampC f R.init).mpr (QueriesArgIn.of_queriesIn _ h.init),
   (queriesArgIn_reSampC f R.handlePre).mpr (QueriesArgIn.of_queriesIn _ h.handlePre),
   (queriesArgIn_reSampC f R.chDone).mpr (QueriesArgIn.of_queriesIn _ h.chDone),
   (queriesArgIn_reSampC f R.resume).mpr (QueriesArgIn.of_queriesIn _ h.resume),
   (queriesArgIn_reSampC f R.handlePost).mpr (QueriesArgIn.of_queriesIn _ h.handlePost),
   (queriesArgIn_reSampC f R.finish).mpr (QueriesArgIn.of_queriesIn _ h.finish)⟩

/-- Generic `pqEMF` 2-stage `RedGenOK2HT` on `canonAuthPrimR2` (`pqECNatAuthPrim`). -/
theorem canonAuthPrim_pqEMF_redGenOK2HT {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}
    (W : CanonWidths) (w cap : ℕ) (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hcap : Fits w cap)
    (R : TwoStageCostedReduction pqAtomicOps pqAuthPrimIface G Cd rIn aIn aOut ch rIn2 out)
    (hO : redOps2B pqMFOpB R = true) :
    letI := ((pqAuthPrimWireSecW W).reSamp (pqBaseSampFn w (by omega))).domCodec
    letI := ((pqAuthPrimWireSecW W).reSamp (pqBaseSampFn w (by omega))).pairCodec
    RedGenOK2HT (I := reSampI pqAuthPrimIface (pqBaseSampFn w (by omega))) 35 w RAMMacros.none sEnc
      (pqAuthPrimAnsBridge.nativeAnsA cap) (pqEMF w) (pqECNatAuthPrim w (by omega) cap)
      (reSampR2 (pqBaseSampFn w (by omega)) (canonAuthPrimR2 W R)) := by
  let f := pqBaseSampFn w (by omega)
  let hI : (reSampI pqAuthPrimIface f).smp = pqSampR w (by omega) := rfl
  let _ := ((pqAuthPrimWireSecW W).reSamp f).domCodec
  let _ := ((pqAuthPrimWireSecW W).reSamp f).pairCodec
  have hO' : redOps2B pqMFOpB (reSampR2 f (canonAuthPrimR2 W R)) = true := by
    rw [redOps2B_reSampR2, redOps2B_canonAuthPrimR2]; exact hO
  have hQ := redQueriesArgIn_reSamp2 f (canonAuthPrimR2_queriesIn W R)
  have hqc := pqQuerySer_queryCodeOKArgOnHT (O := pqAtomicOps) (Bm := 35) (M := RAMMacros.none)
    lawful_prim_domain
    (querySerReSamp (pqAuthPrimQuerySer (w := w) (by omega)) f)
    (querySerReSamp_t _ f (pqAuthPrimQuerySer_t (by omega)))
    ((pqAuthPrimWireSecW W).reSamp f) (fun _ _ => rfl) (fun _ _ _ => rfl) (by omega) hcap
    (fun g _ => CanonAuthPTag W g) (fun g x hg => pqAuthPrimW_ofQ_toQ W g hg x)
  exact gen2_of_asmOps_argOnHT (pqEMF w) (atomicSampCodeR w (by omega) hI) _
    concreteCompMapCfmCode (fun g _ => CanonAuthPTag W g) (reSampR2 f (canonAuthPrimR2 W R))
    (pqEMF_extOKOnT_opB_closed w 35 hw64 (by decide) RAMMacros.none)
    (atomicSampCodeR_ok35HT' _ _ hw64 hI) hqc
    (concreteCompMapCfmCode_okHT _ le_rfl) hQ
    (redOps2_of_redOps2B (O := pqAtomicOps) pqMFOpB _ hO') (by decide) (by omega)

/-! ### Closed `RedGenOK{1,2}HT` for All 10 Canonical PQXDH Arms (`RAMWordWindow w`) -/

private theorem fits_keyIndAnsCap {w : ℕ} (hw64 : 64 ≤ w) : Fits w keyIndAnsCap :=
  (PqCanonSimHoles.fits_of_le_two_pow_24 hw64 (by unfold keyIndAnsCap; decide)).1

private theorem fits_authAnsCap {w : ℕ} (hw64 : 64 ≤ w) : Fits w authAnsCap :=
  (PqCanonSimHoles.fits_of_le_two_pow_24 hw64 (by unfold authAnsCap; decide)).1

/-- 3/10 (`KeyInd.shcr` — SWEEP N2 arm #1): closed `RedGenOK2HT` for `canonKiShcrHR2`. -/
theorem canonKiShcrH_redGenOK2HT (S : Setup) (b : QueryBudget) {w : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) :
    letI := ((pqAuthPrimWireSecW tightWidths).reSamp (pqBaseSampFn w (by omega))).domCodec
    letI := ((pqAuthPrimWireSecW tightWidths).reSamp (pqBaseSampFn w (by omega))).pairCodec
    RedGenOK2HT (I := reSampI pqAuthPrimIface (pqBaseSampFn w (by omega))) 35 w RAMMacros.none sEnc
      (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap) (pqEMF w)
      (pqECNatAuthPrim w (by omega) keyIndAnsCap) (canonKiShcrHR2 S b w (by omega)) :=
  canonAuthPrim_pqEMF_redGenOK2HT tightWidths w keyIndAnsCap hw64 hw192 (fits_keyIndAnsCap hw64)
    (pqPrimToAuthR2 (PqCanonClampIn.clampIn2 (shcrKeyInd1KeyKindAtomicProgH S b)))
    (by rw [redOps2B_pqPrimToAuthR2, PqCanonClampIn.redOps2B_pqMFOpB_clampIn2]; exact shcrKH_pqMFOpB S b)

/-! ### RES-Compatible Per-Tag `au*CapG` `RedGenOK{1,2}HT` for `authPqMFRedsOf` (`PqCanonSimHoles`) -/

/-- Generic `pqAuthEMF` 1-stage `RedGenOK1HT` on `canonAuthPrimR` with per-tag `pqECNatAuthPrimG`. -/
theorem canonAuthPrim_pqAuthEMFG_redGenOK1HT {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig}
    (W : CanonWidths) (w cap : ℕ) (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (h18 : 2 ^ 18 ≤ cap) (hcap : Fits w cap)
    (R : CostedReduction pqAtomicOps pqAuthPrimIface G Cd rIn aIn aOut out)
    (hO : redOpsB pqAuthMFOpB R = true) :
    letI := ((pqAuthPrimWireSecW W).reSamp (pqBaseSampFn w (by omega))).domCodec
    letI := ((pqAuthPrimWireSecW W).reSamp (pqBaseSampFn w (by omega))).pairCodec
    RedGenOK1HT (I := reSampI pqAuthPrimIface (pqBaseSampFn w (by omega))) 35 w RAMMacros.none sEnc
      (nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w (by omega)))
        (auAuthPrimCapG cap)) (pqAuthEMF w) (pqECNatAuthPrimG w (by omega) cap)
      (reSampR (pqBaseSampFn w (by omega)) (canonAuthPrimR W R)) := by
  let f := pqBaseSampFn w (by omega)
  let hI : (reSampI pqAuthPrimIface f).smp = pqSampR w (by omega) := rfl
  let _ := ((pqAuthPrimWireSecW W).reSamp f).domCodec
  let _ := ((pqAuthPrimWireSecW W).reSamp f).pairCodec
  have hO' : redOpsB pqAuthMFOpB (reSampR f (canonAuthPrimR W R)) = true := by
    rw [redOpsB_reSampR, redOpsB_canonAuthPrimR_pqAuthMFOpB]; exact hO
  have hQ := redQueriesArgIn_reSamp1 f (canonAuthPrimR_queriesIn W R)
  have hqc := pqQuerySer_queryCodeOKArgOnG_HT (O := pqAtomicOps) (Bm := 35) (M := RAMMacros.none)
    lawful_prim_domain
    (querySerReSamp (pqAuthPrimQuerySer (w := w) (by omega)) f)
    (querySerReSamp_t _ f (pqAuthPrimQuerySer_t (by omega)))
    ((pqAuthPrimWireSecW W).reSamp f) (fun _ _ => rfl) (fun _ _ _ => rfl) (by omega)
    (fun g => fits_mono (auPTagCapG_le h18 g) hcap)
    (fun g _ => CanonAuthPTag W g) (fun g x hg => pqAuthPrimW_ofQ_toQ W g hg x)
  exact gen_of_asmOps_argOnHT (pqAuthEMF w) (atomicSampCodeR w (by omega) hI) _
    concreteCompMapCfmCode (fun g _ => CanonAuthPTag W g) (reSampR f (canonAuthPrimR W R))
    (pqAuthEMF_extOKOnT_opB_closed w 35 hw64 (by decide) RAMMacros.none)
    (atomicSampCodeR_ok35HT' _ _ hw64 hI) hqc
    (concreteCompMapCfmCode_okHT _ le_rfl) hQ
    (redOps_of_redOpsB (O := pqAtomicOps) pqAuthMFOpB _ hO') (by decide) (by omega)

/-- Generic `pqAuthEMF` 2-stage `RedGenOK2HT` on `canonAuthPrimR2` with per-tag `pqECNatAuthPrimG`. -/
theorem canonAuthPrim_pqAuthEMFG_redGenOK2HT {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}
    (W : CanonWidths) (w cap : ℕ) (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (h18 : 2 ^ 18 ≤ cap) (hcap : Fits w cap)
    (R : TwoStageCostedReduction pqAtomicOps pqAuthPrimIface G Cd rIn aIn aOut ch rIn2 out)
    (hO : redOps2B pqAuthMFOpB R = true) :
    letI := ((pqAuthPrimWireSecW W).reSamp (pqBaseSampFn w (by omega))).domCodec
    letI := ((pqAuthPrimWireSecW W).reSamp (pqBaseSampFn w (by omega))).pairCodec
    RedGenOK2HT (I := reSampI pqAuthPrimIface (pqBaseSampFn w (by omega))) 35 w RAMMacros.none sEnc
      (nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w (by omega)))
        (auAuthPrimCapG cap)) (pqAuthEMF w) (pqECNatAuthPrimG w (by omega) cap)
      (reSampR2 (pqBaseSampFn w (by omega)) (canonAuthPrimR2 W R)) := by
  let f := pqBaseSampFn w (by omega)
  let hI : (reSampI pqAuthPrimIface f).smp = pqSampR w (by omega) := rfl
  let _ := ((pqAuthPrimWireSecW W).reSamp f).domCodec
  let _ := ((pqAuthPrimWireSecW W).reSamp f).pairCodec
  have hO' : redOps2B pqAuthMFOpB (reSampR2 f (canonAuthPrimR2 W R)) = true := by
    rw [redOps2B_reSampR2, redOps2B_canonAuthPrimR2_pqAuthMFOpB]; exact hO
  have hQ := redQueriesArgIn_reSamp2 f (canonAuthPrimR2_queriesIn W R)
  have hqc := pqQuerySer_queryCodeOKArgOnG_HT (O := pqAtomicOps) (Bm := 35) (M := RAMMacros.none)
    lawful_prim_domain
    (querySerReSamp (pqAuthPrimQuerySer (w := w) (by omega)) f)
    (querySerReSamp_t _ f (pqAuthPrimQuerySer_t (by omega)))
    ((pqAuthPrimWireSecW W).reSamp f) (fun _ _ => rfl) (fun _ _ _ => rfl) (by omega)
    (fun g => fits_mono (auPTagCapG_le h18 g) hcap)
    (fun g _ => CanonAuthPTag W g) (fun g x hg => pqAuthPrimW_ofQ_toQ W g hg x)
  exact gen2_of_asmOps_argOnHT (pqAuthEMF w) (atomicSampCodeR w (by omega) hI) _
    concreteCompMapCfmCode (fun g _ => CanonAuthPTag W g) (reSampR2 f (canonAuthPrimR2 W R))
    (pqAuthEMF_extOKOnT_opB_closed w 35 hw64 (by decide) RAMMacros.none)
    (atomicSampCodeR_ok35HT' _ _ hw64 hI) hqc
    (concreteCompMapCfmCode_okHT _ le_rfl) hQ
    (redOps2_of_redOps2B (O := pqAtomicOps) pqAuthMFOpB _ hO') (by decide) (by omega)

/-- Generic `pqAuthEMF` 1-stage `RedGenOK1HT` on `canonPrfMkR` with per-tag `pqECNatPrfMkG`. -/
theorem canonPrfMk_pqAuthEMFG_redGenOK1HT {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig}
    (W : CanonWidths) (hW : 32 ≤ (W.prfMk : ℕ)) (w cap : ℕ) (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (h18 : 2 ^ 18 ≤ cap) (hcap : Fits w cap)
    (R : CostedReduction pqAtomicOps pqPrfMkIface G Cd rIn aIn aOut out)
    (hO : redOpsB pqAuthMFOpB R = true) :
    letI := ((pqPrfMkWireSecW W).reSamp (pqBaseSampFn w (by omega))).domCodec
    letI := ((pqPrfMkWireSecW W).reSamp (pqBaseSampFn w (by omega))).pairCodec
    RedGenOK1HT (I := reSampI pqPrfMkIface (pqBaseSampFn w (by omega))) 35 w RAMMacros.none sEnc
      (nativeAnsAG (ansBridgeReSamp pqPrfMkAnsBridge (pqBaseSampFn w (by omega)))
        (auPrfMkCapG cap)) (pqAuthEMF w) (pqECNatPrfMkG w (by omega) cap)
      (reSampR (pqBaseSampFn w (by omega)) (canonPrfMkR W R)) := by
  let f : SampFn pqPrfMkIface := pqBaseSampFn w (by omega)
  let hI : (reSampI pqPrfMkIface f).smp = pqSampR w (by omega) := rfl
  let _ := ((pqPrfMkWireSecW W).reSamp f).domCodec
  let _ := ((pqPrfMkWireSecW W).reSamp f).pairCodec
  have hO' : redOpsB pqAuthMFOpB (reSampR f (canonPrfMkR W R)) = true := by
    rw [redOpsB_reSampR, redOpsB_canonPrfMkR_pqAuthMFOpB]; exact hO
  have hQ0 := canonPrfMkR_queriesArgIn W hW R
  have hQ : RedQueriesArgIn (I := reSampI pqPrfMkIface f) (CanonPrfMkArg W)
      (reSampR f (canonPrfMkR W R)) :=
    ⟨(queriesArgIn_reSampC (O := pqAtomicOps) f (canonPrfMkR W R).init).mpr hQ0.init,
     (queriesArgIn_reSampC (O := pqAtomicOps) f (canonPrfMkR W R).handle).mpr hQ0.handle,
     (queriesArgIn_reSampC (O := pqAtomicOps) f (canonPrfMkR W R).finish).mpr hQ0.finish⟩
  have hqc := pqQuerySer_queryCodeOKArgOnG_HT (O := pqAtomicOps) (Bm := 35) (M := RAMMacros.none)
    lawful_primPrfMsgKeys_domain
    (querySerReSamp (pqPrfMkQuerySer (w := w) (by omega)) f)
    (querySerReSamp_t _ f (pqPrfMkQuerySer_t (by omega)))
    ((pqPrfMkWireSecW W).reSamp f)
    (fun g _ => by rcases g with _ | _ <;> rfl)
    (fun g _ _ => by rcases g with _ | _ <;> rfl) (by omega)
    (fun g => fits_mono (auPrfMkCapG_le h18 g) hcap)
    (CanonPrfMkArg W) (pqPrfMkW_ofQ_toQ W)
  exact gen_of_asmOps_argOnHT (pqAuthEMF w) (atomicSampCodeR w (by omega) hI) _
    concreteCompMapCfmCode (CanonPrfMkArg W) (reSampR f (canonPrfMkR W R))
    (pqAuthEMF_extOKOnT_opB_closed w 35 hw64 (by decide) RAMMacros.none)
    (atomicSampCodeR_ok35HT' _ _ hw64 hI) hqc
    (concreteCompMapCfmCode_okHT _ le_rfl) hQ
    (redOps_of_redOpsB (O := pqAtomicOps) pqAuthMFOpB _ hO') (by decide) (by omega)

/-- Generic `pqAuthEMF` 1-stage `RedGenOK1HT` on `canonPrfHmacR` with per-tag `pqECNatPrfHmacG`. -/
theorem canonPrfHmac_pqAuthEMFG_redGenOK1HT {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig}
    (W : CanonWidths) (w cap : ℕ) (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (h18 : 2 ^ 18 ≤ cap) (hcap : Fits w cap)
    (R : CostedReduction pqAtomicOps pqPrfHmacIface G Cd rIn aIn aOut out)
    (hO : redOpsB pqAuthMFOpB R = true) :
    letI := ((pqPrfHmacWireSecW W).reSamp (pqBaseSampFn w (by omega))).domCodec
    letI := ((pqPrfHmacWireSecW W).reSamp (pqBaseSampFn w (by omega))).pairCodec
    RedGenOK1HT (I := reSampI pqPrfHmacIface (pqBaseSampFn w (by omega))) 35 w RAMMacros.none sEnc
      (nativeAnsAG (ansBridgeReSamp pqPrfHmacAnsBridge (pqBaseSampFn w (by omega)))
        (auPrfHmacCapG cap)) (pqAuthEMF w) (pqECNatPrfHmacG w (by omega) cap)
      (reSampR (pqBaseSampFn w (by omega)) (canonPrfHmacR W R)) := by
  let f := pqBaseSampFn w (by omega)
  let hI : (reSampI pqPrfHmacIface f).smp = pqSampR w (by omega) := rfl
  let _ := ((pqPrfHmacWireSecW W).reSamp f).domCodec
  let _ := ((pqPrfHmacWireSecW W).reSamp f).pairCodec
  have hO' : redOpsB pqAuthMFOpB (reSampR f (canonPrfHmacR W R)) = true := by
    rw [redOpsB_reSampR, redOpsB_canonPrfHmacR_pqAuthMFOpB]; exact hO
  have hQ := redQueriesArgIn_reSamp1 f (canonPrfHmacR_queriesIn W R)
  have hqc := pqQuerySer_queryCodeOKArgOnG_HT (O := pqAtomicOps) (Bm := 35) (M := RAMMacros.none)
    lawful_primPrfHmac_domain
    (querySerReSamp (pqPrfHmacQuerySer (w := w) (by omega)) f)
    (querySerReSamp_t _ f (pqPrfHmacQuerySer_t (by omega)))
    ((pqPrfHmacWireSecW W).reSamp f)
    (fun g _ => by rcases g with _ | _ <;> rfl)
    (fun g _ _ => by rcases g with _ | _ <;> rfl) (by omega)
    (fun g => fits_mono (auPrfHmacCapG_le h18 g) hcap)
    (fun g _ => CanonPrfHmacTag W g) (fun g x hg => pqPrfHmacW_ofQ_toQ W g hg x)
  exact gen_of_asmOps_argOnHT (pqAuthEMF w) (atomicSampCodeR w (by omega) hI) _
    concreteCompMapCfmCode (fun g _ => CanonPrfHmacTag W g) (reSampR f (canonPrfHmacR W R))
    (pqAuthEMF_extOKOnT_opB_closed w 35 hw64 (by decide) RAMMacros.none)
    (atomicSampCodeR_ok35HT' _ _ hw64 hI) hqc
    (concreteCompMapCfmCode_okHT _ le_rfl) hQ
    (redOps_of_redOpsB (O := pqAtomicOps) pqAuthMFOpB _ hO') (by decide) (by omega)

/-- Closed `RedGenOK2HT` for `authPqMFRedsOf.shcr` (`pqECNatAuthPrimG w hw authAnsCap`). -/
theorem canonAuShcrG_redGenOK2HT (S : Setup) (b : QueryBudget) {w : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) :
    letI := ((pqAuthPrimWireSecW tightWidths).reSamp (pqBaseSampFn w (by omega))).domCodec
    letI := ((pqAuthPrimWireSecW tightWidths).reSamp (pqBaseSampFn w (by omega))).pairCodec
    RedGenOK2HT (I := reSampI pqAuthPrimIface (pqBaseSampFn w (by omega))) 35 w RAMMacros.none sEnc
      (nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w (by omega)))
        (auAuthPrimCapG authAnsCap)) (pqAuthEMF w)
      (pqECNatAuthPrimG w (by omega) authAnsCap) (canonAuShcrR2 S b w (by omega)) :=
  canonAuthPrim_pqAuthEMFG_redGenOK2HT tightWidths w authAnsCap hw64 hw192
    (by unfold authAnsCap; decide) (fits_authAnsCap hw64)
    (PqCanonClampIn.clampIn2 (shcrAuth1KeyKindProgH S b))
    (by rw [PqCanonClampIn.redOps2B_pqAuthMFOpB_clampIn2]; exact shcrAH_pqAuthMFOpB S b)

/-- Closed `RedGenOK1HT` for `authPqMFRedsOf.ck` (`pqECNatAuthPrimG w hw authAnsCap`). -/
theorem canonAuCkG_redGenOK1HT (S : Setup) (b : QueryBudget) {w : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) :
    letI := ((pqAuthPrimWireSecW tightWidths).reSamp (pqBaseSampFn w (by omega))).domCodec
    letI := ((pqAuthPrimWireSecW tightWidths).reSamp (pqBaseSampFn w (by omega))).pairCodec
    RedGenOK1HT (I := reSampI pqAuthPrimIface (pqBaseSampFn w (by omega))) 35 w RAMMacros.none sEnc
      (nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w (by omega)))
        (auAuthPrimCapG authAnsCap)) (pqAuthEMF w)
      (pqECNatAuthPrimG w (by omega) authAnsCap) (canonAuCkR S b w (by omega)) :=
  canonAuthPrim_pqAuthEMFG_redGenOK1HT tightWidths w authAnsCap hw64 hw192
    (by unfold authAnsCap; decide) (fits_authAnsCap hw64)
    (PqCanonClampIn.clampIn1 (prfCk1KeyKindProgH S b))
    (by rw [PqCanonClampIn.redOpsB_pqAuthMFOpB_clampIn1]; exact ckH_pqAuthMFOpB S b)

/-- Closed `RedGenOK1HT` for `authPqMFRedsOf.msgk` (`pqECNatPrfMkG w hw authAnsCap`). -/
theorem canonAuMkG_redGenOK1HT (S : Setup) (b : QueryBudget) {w : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) :
    letI := ((pqPrfMkWireSecW tightWidths).reSamp (pqBaseSampFn w (by omega))).domCodec
    letI := ((pqPrfMkWireSecW tightWidths).reSamp (pqBaseSampFn w (by omega))).pairCodec
    RedGenOK1HT (I := reSampI pqPrfMkIface (pqBaseSampFn w (by omega))) 35 w RAMMacros.none sEnc
      (nativeAnsAG (ansBridgeReSamp pqPrfMkAnsBridge (pqBaseSampFn w (by omega)))
        (auPrfMkCapG authAnsCap)) (pqAuthEMF w)
      (pqECNatPrfMkG w (by omega) authAnsCap) (canonAuMkR S b w (by omega)) :=
  canonPrfMk_pqAuthEMFG_redGenOK1HT tightWidths (by decide) w authAnsCap hw64 hw192
    (by unfold authAnsCap; decide) (fits_authAnsCap hw64)
    (prfMsgKeys1KeyKindProgH S b) (mkH_pqAuthMFOpB S b)

/-- Closed `RedGenOK2HT` for `authPqMFRedsOf.cpa` (`pqECNatAuthPrimG w hw authAnsCap`). -/
theorem canonAuCpaG_redGenOK2HT (S : Setup) (b : QueryBudget) {w : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) :
    letI := ((pqAuthPrimWireSecW tightWidths).reSamp (pqBaseSampFn w (by omega))).domCodec
    letI := ((pqAuthPrimWireSecW tightWidths).reSamp (pqBaseSampFn w (by omega))).pairCodec
    RedGenOK2HT (I := reSampI pqAuthPrimIface (pqBaseSampFn w (by omega))) 35 w RAMMacros.none sEnc
      (nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w (by omega)))
        (auAuthPrimCapG authAnsCap)) (pqAuthEMF w)
      (pqECNatAuthPrimG w (by omega) authAnsCap) (canonAuCpaR2 S b w (by omega)) :=
  canonAuthPrim_pqAuthEMFG_redGenOK2HT tightWidths w authAnsCap hw64 hw192
    (by unfold authAnsCap; decide) (fits_authAnsCap hw64)
    (aeadCpa1KeyKindProgH S b) (cpaH_pqAuthMFOpB S b)

/-- Closed `RedGenOK1HT` for `authPqMFRedsOf.int` (`pqECNatPrfHmacG w hw authAnsCap`). -/
theorem canonAuHmG_redGenOK1HT (S : Setup) (b : QueryBudget) {w : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) :
    letI := ((pqPrfHmacWireSecW tightWidths).reSamp (pqBaseSampFn w (by omega))).domCodec
    letI := ((pqPrfHmacWireSecW tightWidths).reSamp (pqBaseSampFn w (by omega))).pairCodec
    RedGenOK1HT (I := reSampI pqPrfHmacIface (pqBaseSampFn w (by omega))) 35 w RAMMacros.none sEnc
      (nativeAnsAG (ansBridgeReSamp pqPrfHmacAnsBridge (pqBaseSampFn w (by omega)))
        (auPrfHmacCapG authAnsCap)) (pqAuthEMF w)
      (pqECNatPrfHmacG w (by omega) authAnsCap) (canonAuHmR S b w (by omega)) :=
  canonPrfHmac_pqAuthEMFG_redGenOK1HT tightWidths w authAnsCap hw64 hw192
    (by unfold authAnsCap; decide) (fits_authAnsCap hw64)
    (prfHmac1KeyKindProgH S b) (hmH_pqAuthMFOpB S b)

end ClosedPqRedGenOKHT

/-! ## 3. Universal Ceiling `pqCanonHm`, `NatWidthAt`, `> 80×` Overhead Slack, & All-10-Arm `hp ≤ pqCanonHm` -/

section PqCanonCeiling

/-- Canonical frame base `FB = wordsFor w nIO + 2` used across all 10 PQXDH `natRC` / `natRC2` arms. -/
@[expose] def pqCanonFB (w nIO : ℕ) : ℕ :=
  wordsFor w nIO + 2

/-- Canonical heap base `HB = pqCanonFB w nIO + 3 + 2000000` used across all 10 PQXDH arms. -/
@[expose] def pqCanonHB (w nIO : ℕ) : ℕ :=
  pqCanonFB w nIO + 3 + 2000000

/-- Maximum per-phase serializer `tS` across all 10 canonical PQXDH arms in `canonKeyIndNatFuels` /
`canonAuthNatFuels` (`100 * (nIO + 1) + 3400000000`, dominating `tSI = 10000`,
`tSS = tSP = tSO ≤ 26 * (n + 1) + 3400000000`, `tSR ≤ 26 * (nIO + 1) + 3400000000`,
`tSF = 100 * (nIO + 1) + 40000000`, and `tSC = tSF2 = 30 * (nIO + 1) + 40000000` for `n ≤ nIO`). -/
@[expose] def pqCanonTSMax (nIO : ℕ) : ℕ :=
  100 * (nIO + 1) + 3400000000

/-- Universal heap ceiling `Hm := canonSpace S b q_off nIO - pqCanonTSMax nIO` for all 10 canonical
PQXDH arms: leaves `pqCanonTSMax nIO` words for the trailing serializer `natSerSuf` inside
`canonSpace S b q_off nIO` while keeping `Hm + tS ≤ canonSpace S b q_off nIO < 2 ^ w`. -/
@[expose] def pqCanonHm (S : Setup) (b : QueryBudget) (q_off nIO _n : ℕ) : ℕ :=
  canonSpace S b q_off nIO - pqCanonTSMax nIO

theorem pqCanonLayoutOK {w nIO room : ℕ} (hroom : room ≤ 2000000) :
    LayoutOK (pqCanonFB w nIO) (pqCanonHB w nIO) 3 room := by
  dsimp only [LayoutOK, pqCanonFB, pqCanonHB]
  exact ⟨by decide, by omega, by omega⟩

private theorem wordsFor_le_nIO_add_one {w nIO : ℕ} (hw : 0 < w) :
    wordsFor w nIO ≤ nIO + 1 := by
  have hw0 : w ≠ 0 := by omega
  simp only [wordsFor, hw0, ↓reduceIte]
  have h1 : (nIO + w - 1) / w ≤ nIO / w + 1 := by
    have : nIO + w - 1 < (nIO / w + 2) * w := by
      have hd := Nat.div_add_mod nIO w
      have hm := Nat.mod_lt nIO hw
      calc nIO + w - 1 = w * (nIO / w) + nIO % w + w - 1 := by omega
        _ < w * (nIO / w) + w + w := by omega
        _ = (nIO / w + 2) * w := by ring
    exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]))
  have h2 : nIO / w ≤ nIO := Nat.div_le_self nIO w
  omega

private theorem min_unif_split_ge_base (S : Setup) (b : QueryBudget) (q_off nIO : ℕ) :
    32000 * 587776 + 500 * ((b.q_total + 1) * (nIO + 1)) ≤
      min (pqCanonTUnif S b nIO) (pqCanonTSplit S b q_off nIO) := by
  have hU : 32000 * 587776 + 500 * ((b.q_total + 1) * (nIO + 1)) ≤ pqCanonTUnif S b nIO := by
    unfold pqCanonTUnif
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 32000 (stepCostBudgetRAM_floor S b)) _
  have hS : 32000 * 587776 + 500 * ((b.q_total + 1) * (nIO + 1)) ≤
      pqCanonTSplit S b q_off nIO := by
    unfold pqCanonTSplit
    have hfl : 587776 ≤ stepCostBudgetSplitRAM S b q_off :=
      le_trans (Nat.le_add_left 587776 _)
        (le_trans (Nat.le_add_right _ _) (stepCostBudgetSplitRAM_decomp S b q_off))
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 32000 hfl) _
  exact le_min hU hS

/-- **Unconditional `4×` overhead slack** for `pqCanonHB w nIO + pqCanonTSMax nIO` against
`min (pqCanonTUnif S b nIO) (pqCanonTSplit S b q_off nIO)` across **all** `0 < w`, **all**
`nIO` (including unbounded `n = 2 ^ 130`), and **all** `b : QueryBudget` (including `b.q_total = 0`). -/
theorem pqCanon_overhead_slack_4x (S : Setup) (b : QueryBudget) {w q_off nIO : ℕ} (hw : 0 < w) :
    4 * (pqCanonHB w nIO + pqCanonTSMax nIO) ≤
      min (pqCanonTUnif S b nIO) (pqCanonTSplit S b q_off nIO) := by
  refine le_trans ?_ (min_unif_split_ge_base S b q_off nIO)
  have hwf := wordsFor_le_nIO_add_one (nIO := nIO) hw
  have hq1 : nIO + 1 ≤ (b.q_total + 1) * (nIO + 1) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  dsimp only [pqCanonHB, pqCanonFB, pqCanonTSMax]
  omega

/-- **`80×` overhead slack across ALL payload sizes `nIO` (including both Regime A `w = 64, n = 2 ^ 20`
and Regime B `w = 192, n = 2 ^ 130`)** whenever `16 ≤ b.q_on` and `16 ≤ b.q_total`. -/
theorem pqCanon_overhead_slack_80x_q16 (S : Setup) (b : QueryBudget) {w q_off nIO : ℕ}
    (hw : 0 < w) (hq_on : 16 ≤ b.q_on) (hq_tot : 16 ≤ b.q_total) :
    80 * (pqCanonHB w nIO + pqCanonTSMax nIO) ≤
      min (pqCanonTUnif S b nIO) (pqCanonTSplit S b q_off nIO) := by
  have hwf := wordsFor_le_nIO_add_one (nIO := nIO) hw
  have hLHS : 80 * (pqCanonHB w nIO + pqCanonTSMax nIO) ≤
      272160000400 + 8080 * (nIO + 1) := by
    have h1 : pqCanonHB w nIO + pqCanonTSMax nIO ≤ 3402000005 + 101 * (nIO + 1) := by
      dsimp only [pqCanonHB, pqCanonFB, pqCanonTSMax]
      generalize wordsFor w nIO = wf at hwf ⊢
      omega
    have hm := Nat.mul_le_mul_left 80 h1
    have e : 80 * (3402000005 + 101 * (nIO + 1)) = 272160000400 + 8080 * (nIO + 1) := by ring
    rwa [e] at hm
  have hIO : 8080 * (nIO + 1) ≤ 500 * ((b.q_total + 1) * (nIO + 1)) := by
    have hq : 17 ≤ b.q_total + 1 := by omega
    have hm := Nat.mul_le_mul_left 500 (Nat.mul_le_mul_right (nIO + 1) hq)
    have e : 500 * (17 * (nIO + 1)) = 8500 * (nIO + 1) := by ring
    rw [e] at hm
    exact le_trans (Nat.mul_le_mul_right (nIO + 1) (by decide)) hm
  have hMon : 16 ≤ min b.q_on b.q_total := le_min hq_on hq_tot
  have hQuadOn : 272 ≤ (min b.q_on b.q_total) * (min b.q_on b.q_total + 1) :=
    Nat.mul_le_mul hMon (show 17 ≤ min b.q_on b.q_total + 1 by omega)
  have hQuadQ : 272 ≤ b.q_total * (b.q_total + 1) :=
    Nat.mul_le_mul hq_tot (show 17 ≤ b.q_total + 1 by omega)
  have hcU : 272160000400 ≤ 32000 * stepCostBudgetRAM S b :=
    le_trans (by decide : 272160000400 ≤ 32000 * (587776 * 272))
      (Nat.mul_le_mul_left 32000
        (le_trans (Nat.mul_le_mul_left 587776 hQuadQ)
          (le_trans (Nat.le_add_right _ _) (stepCostBudgetRAM_decomp S b))))
  have hcS : 272160000400 ≤ 32000 * stepCostBudgetSplitRAM S b q_off :=
    le_trans (by decide : 272160000400 ≤ 32000 * (587776 * 272))
      (Nat.mul_le_mul_left 32000
        (le_trans (Nat.mul_le_mul_left 587776 hQuadOn)
          (le_trans (Nat.le_add_right _ _)
            (le_trans (Nat.le_add_right _ _) (stepCostBudgetSplitRAM_decomp S b q_off)))))
  refine le_min ?_ ?_
  · unfold pqCanonTUnif
    exact le_trans hLHS (Nat.add_le_add hcU hIO)
  · unfold pqCanonTSplit
    exact le_trans hLHS (Nat.add_le_add hcS hIO)

theorem pqCanonTSMax_le_canonSpace (S : Setup) (b : QueryBudget) (q_off nIO : ℕ) :
    pqCanonTSMax nIO ≤ canonSpace S b q_off nIO := by
  have h := pqCanon_overhead_slack_4x S b (w := 64) (q_off := q_off) (nIO := nIO) (by decide)
  unfold canonSpace
  generalize min (pqCanonTUnif S b nIO) (pqCanonTSplit S b q_off nIO) = M at h ⊢
  omega

theorem pqCanonHm_add_ts_eq (S : Setup) (b : QueryBudget) (q_off nIO n : ℕ) :
    pqCanonHm S b q_off nIO n + pqCanonTSMax nIO = canonSpace S b q_off nIO :=
  Nat.sub_add_cancel (pqCanonTSMax_le_canonSpace S b q_off nIO)

theorem pqCanonHm_add_ts_le (S : Setup) (b : QueryBudget) {q_off nIO n tS : ℕ}
    (htS : tS ≤ pqCanonTSMax nIO) :
    pqCanonHm S b q_off nIO n + tS ≤ canonSpace S b q_off nIO := by
  have h := pqCanonHm_add_ts_eq S b q_off nIO n
  omega

private theorem canonSpace_le_two_pqxdhRAMTimeMin_add (S : Setup) (b : QueryBudget)
    (q_off nIO : ℕ) :
    canonSpace S b q_off nIO ≤ 2 * pqxdhRAMTimeMin S b q_off nIO + nIO + 1 := by
  have hrt : ∀ c : ℕ, 32000 * c + 500 * ((b.q_total + 1) * (nIO + 1)) + 1 ≤
      ramTime c b.q_total nIO := fun c => by
    simp only [ramTime, MainSecurity.RAMBound.ramTimeK, MainSecurity.RAMBound.ramQueryIOK,
      MainSecurity.RAMBound.ramTime0]
    omega
  have hU : pqCanonTUnif S b nIO + 1 ≤ pqxdhRAMTime S b nIO := by
    unfold pqCanonTUnif pqxdhRAMTime; exact hrt (stepCostBudgetRAM S b)
  have hSp : pqCanonTSplit S b q_off nIO + 1 ≤ pqxdhRAMTimeSplit S b q_off nIO := by
    unfold pqCanonTSplit pqxdhRAMTimeSplit; exact hrt (stepCostBudgetSplitRAM S b q_off)
  unfold canonSpace pqxdhRAMTimeMin
  omega

/-- **`canonSpace S b q_off nIO < 2 ^ w` directly from `RAMWidthOK`** (works at both Regime A
`w = 64, n = 2 ^ 20` and Regime B `w = 192, n = 2 ^ 130`). -/
theorem canonSpace_lt_two_pow_w_of_ramWidthOK {S : Setup} {b : QueryBudget} {w q_off nIO : ℕ}
    (hw : RAMWidthOK w (2 * pqxdhRAMTimeMin S b q_off nIO) nIO) :
    canonSpace S b q_off nIO < 2 ^ w := by
  unfold RAMWidthOK at hw
  set M := (2 * pqxdhRAMTimeMin S b q_off nIO + nIO + 1) * (w + 1)
  have h1 : M < 2 ^ (Nat.log 2 M + 1) := Nat.lt_pow_succ_log_self (by decide) M
  have h2 : 2 ^ (Nat.log 2 M + 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have h3 : 2 * pqxdhRAMTimeMin S b q_off nIO + nIO + 1 ≤ M :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos w)
  have h4 := canonSpace_le_two_pqxdhRAMTimeMin_add S b q_off nIO
  omega

theorem canonSpace_keyInd_lt_two_pow_w {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedSide S b w n) :
    canonSpace S b b.q_ro (keyIndNIO n) < 2 ^ w :=
  canonSpace_lt_two_pow_w_of_ramWidthOK hs.2.2.2.2

theorem canonSpace_auth_lt_two_pow_w {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) :
    canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n) < 2 ^ w :=
  canonSpace_lt_two_pow_w_of_ramWidthOK hs.2.2.2.2

/-- **`NatWidthAt` for `pqCanonHm` at any `tS ≤ pqCanonTSMax nIO`** from `RAMWidthOK`. -/
theorem pqCanonHm_natWidthAt_of_ramWidthOK {S : Setup} {b : QueryBudget} {w q_off nIO n tS : ℕ}
    (hw0 : 0 < w) (htS : tS ≤ pqCanonTSMax nIO)
    (hw : RAMWidthOK w (2 * pqxdhRAMTimeMin S b q_off nIO) nIO) :
    NatWidthAt w (pqCanonHm S b q_off nIO n) tS := by
  refine ⟨hw0, ?_⟩
  unfold Fits
  have h1 := pqCanonHm_add_ts_le S b (q_off := q_off) (n := n) htS
  have h2 := canonSpace_lt_two_pow_w_of_ramWidthOK hw
  omega

theorem pqCanonHm_keyInd_natWidthAt {S : Setup} {b : QueryBudget} {w n tS : ℕ}
    (hs : UnboundedSide S b w n) (htS : tS ≤ pqCanonTSMax (keyIndNIO n)) :
    NatWidthAt w (pqCanonHm S b b.q_ro (keyIndNIO n) n) tS :=
  pqCanonHm_natWidthAt_of_ramWidthOK (by have := hs.1.1; omega) htS hs.2.2.2.2

theorem pqCanonHm_auth_natWidthAt {S : Setup} {b : QueryBudget} {w n tS : ℕ}
    (hs : UnboundedAuthSide S b w n) (htS : tS ≤ pqCanonTSMax (authNIO n)) :
    NatWidthAt w (pqCanonHm S b (b.q_ro + b.q_roRoot) (authNIO n) n) tS :=
  pqCanonHm_natWidthAt_of_ramWidthOK (by have := hs.1.1; omega) htS hs.2.2.2.2

theorem q_total_le_two_pow_192_of_ramWidthOK {S : Setup} {b : QueryBudget} {w q_off nIO : ℕ}
    (hW : RAMWordWindow w) (hw : RAMWidthOK w (2 * pqxdhRAMTimeMin S b q_off nIO) nIO) :
    b.q_total ≤ 2 ^ 192 := by
  have hsp := canonSpace_lt_two_pow_w_of_ramWidthOK hw
  have hpow : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hW.2
  have hq : b.q_total ≤ canonSpace S b q_off nIO := by
    have hb0 := min_unif_split_ge_base S b q_off nIO
    have h1 : b.q_total + 1 ≤ (b.q_total + 1) * (nIO + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    unfold canonSpace
    generalize min (pqCanonTUnif S b nIO) (pqCanonTSplit S b q_off nIO) = M at hb0 ⊢
    omega
  omega

/-! ### 3b. `stepCostBudgetSplitRAM ≤ 2 * stepCostBudgetRAM` (`b.q_total ≤ 2 ^ 192`) -/

/-- **Split-vs-uniform dominance:** for `b.q_total = 0`, `stepCostBudgetSplitRAM S b q_off =
stepCostBudgetRAM S b`; for `1 ≤ b.q_total ≤ 2 ^ 192`, `stepCostBudgetSplitRAM S b q_off ≤
2 * stepCostBudgetRAM S b`. This lets 2-stage arms bound `c0 * Δ_0 + c1 * Δ_1` for all
`c0 ≤ counts 0` and `c1 ≤ counts 1` (even when `c0 + c1 > b.q_total` across Stage 1 + Stage 2)
below `min pqCanonTUnif pqCanonTSplit` simultaneously. -/
theorem stepCostBudgetSplitRAM_le_two_RAM (S : Setup) (b : QueryBudget) (q_off : ℕ)
    (hq : b.q_total ≤ 2 ^ 192) :
    stepCostBudgetSplitRAM S b q_off ≤
      if b.q_total = 0 then stepCostBudgetRAM S b else 2 * stepCostBudgetRAM S b := by
  by_cases hq0 : b.q_total = 0
  · simp [stepCostBudgetSplitRAM, stepCostBudgetRAM, hq0]
  · simp only [hq0, ↓reduceIte]
    unfold stepCostBudgetSplitRAM stepCostBudgetRAM
    dsimp only
    set Q := b.q_total
    set M_on := min b.q_on Q
    set M_off := min q_off Q
    have hOn : M_on ≤ Q := Nat.min_le_right _ _
    have hOff : M_off ≤ Q := Nat.min_le_right _ _
    have hDh : min M_on S.N_dh ≤ min Q S.N_dh :=
      le_min (le_trans (Nat.min_le_left _ _) hOn) (Nat.min_le_right _ _)
    have hSess : min M_on S.N_sess_tot ≤ min Q S.N_sess_tot :=
      le_min (le_trans (Nat.min_le_left _ _) hOn) (Nat.min_le_right _ _)
    set CL := 2 ^ 16 + 64 * ((authMaxWireLen : ℕ) - 32)
    have hCL : CL = 587776 := by decide
    have s1 : CL * (M_on + 1) * (M_on + 1) ≤ CL * (Q + 1) * (Q + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left CL (by omega)) (by omega)
    have s2 : 2 ^ 15 * (M_on + 1) * (min M_on S.N_dh + min M_on S.N_sess_tot) ≤
        2 ^ 15 * (Q + 1) * (min Q S.N_dh + min Q S.N_sess_tot) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
    have s3 : 2 ^ 10 * (M_on + M_off + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) ≤
        2 * (2 ^ 10 * (Q + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot)) := by
      have hm : 2 ^ 10 * (M_on + M_off + 1) ≤ 2 * (2 ^ 10 * (Q + 1)) := by omega
      have e : 2 * (2 ^ 10 * (Q + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot)) =
          (2 * (2 ^ 10 * (Q + 1))) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) := by ring
      rw [e]; exact Nat.mul_le_mul_right _ hm
    have s6 : 2 ^ 11 * (min M_on S.N_dh) ^ 2 ≤ 2 ^ 11 * (min Q S.N_dh) ^ 2 := by
      rw [sq, sq]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hDh hDh)
    have s7 : 2 ^ 8 * min M_on S.N_dh * min M_on S.N_sess_tot ≤
        2 ^ 8 * min Q S.N_dh * min Q S.N_sess_tot :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hDh) hSess
    have s45 : 2 ^ 13 * (M_off + M_on) * ((Nat.log 2 (M_off + 2 * M_on + 1) + 1) + 4) +
        2 ^ 13 * M_off * M_on ≤ CL * (Q + 1) * (Q + 1) := by
      rw [hCL]
      by_cases hQ4 : Q < 4
      · have harg : M_off + 2 * M_on + 1 < 2 ^ 4 := by omega
        have hlog : Nat.log 2 (M_off + 2 * M_on + 1) < 4 :=
          Nat.log_lt_of_lt_pow (by omega) harg
        have ht1 : 2 ^ 13 * (M_off + M_on) * ((Nat.log 2 (M_off + 2 * M_on + 1) + 1) + 4) ≤
            2 ^ 13 * 6 * 8 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
        have ht2 : 2 ^ 13 * M_off * M_on ≤ 2 ^ 13 * 3 * 3 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
        have hfl1 : 587776 ≤ 587776 * (Q + 1) * (Q + 1) :=
          le_trans (Nat.le_mul_of_pos_right 587776 (Nat.succ_pos Q))
            (Nat.le_mul_of_pos_right _ (Nat.succ_pos Q))
        omega
      · have harg : M_off + 2 * M_on + 1 < 2 ^ 194 := by
          have hp : 3 * (2 : ℕ) ^ 192 + 1 < 2 ^ 194 := by norm_num
          omega
        have hlog : Nat.log 2 (M_off + 2 * M_on + 1) < 194 :=
          Nat.log_lt_of_lt_pow (by omega) harg
        have ht1 : 2 ^ 13 * (M_off + M_on) * ((Nat.log 2 (M_off + 2 * M_on + 1) + 1) + 4) ≤
            8192 * (2 * Q) * 198 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
        have ht2 : 2 ^ 13 * M_off * M_on ≤ 8192 * (Q * Q) := by
          have e : 2 ^ 13 * M_off * M_on = 8192 * (M_off * M_on) := by ring
          rw [e]; exact Nat.mul_le_mul_left 8192 (Nat.mul_le_mul hOff hOn)
        have hquad : 8192 * (2 * Q) * 198 + 8192 * (Q * Q) ≤ 587776 * (Q + 1) * (Q + 1) := by
          have hsub : 2068480 ≤ 579584 * Q := by omega
          have hmul := Nat.mul_le_mul_left Q hsub
          have id1 : 8192 * (2 * Q) * 198 + 8192 * (Q * Q) =
              8192 * (Q * Q) + 2068480 * Q + 1175552 * Q := by ring
          have id2 : 587776 * (Q + 1) * (Q + 1) =
              8192 * (Q * Q) + Q * (579584 * Q) + 1175552 * Q + 587776 := by ring
          rw [id1, id2]; omega
        exact le_trans (Nat.add_le_add ht1 ht2) hquad
    omega

/-! ### 3c. Unified Per-Kind Step Fuel & `hp ≤ pqCanonHm` Headroom Across All 10 Arms -/

/-- Per-kind (`0` = online, `1` = offline RO) step heap/time increment matching 7-arg
`pqCanonKindList`. -/
@[expose] def pqCanonDelta (mult mOn n kSl0 kSl1 constOn : ℕ) (s : ArmSplitNums) : Fin 2 → ℕ
  | 0 => (mult * s.cOn + 4000000000 * (mOn + 1) + kSl0 * (n + 1) + constOn) + 18 * (n + 1)
  | 1 => (mult * s.cOff + 400000000 + kSl1 * (n + 1) + 400000) + 18 * (n + 1)

/-- `stepFuel` at 7-arg `pqCanonKindList` is always bounded by `pqCanonDelta ... kk` on any `≤ n`-bit
game query of kind `kk`. -/
theorem stepFuel_pqCanonKindList_le {ι : Type} {G : OracleSpec ι} [BitCodec G.Domain]
    (game : GameWireCodec G) {w tStep mult mOn n kSl0 kSl1 constOn : ℕ}
    (hw64 : 64 ≤ w) (hn512 : 512 ≤ n) (s : ArmSplitNums) (t : G.Domain) (kk : Fin 2)
    (hkind : game.kind t = kk.val) (hlen : (game.encQ t).length ≤ n) :
    stepFuel w tStep (pqCanonKindList mult mOn n kSl0 kSl1 constOn s) game t ≤
      pqCanonDelta mult mOn n kSl0 kSl1 constOn s kk := by
  have hio : runnerIOK * ((game.encQ t).length / w + 1) ≤ 18 * (n + 1) := by
    have hdiv : (game.encQ t).length / w ≤ n / w := Nat.div_le_div_right hlen
    have h1 : runnerIOK * ((game.encQ t).length / w + 1) ≤ ramKindIO w n := by
      unfold ramKindIO; exact Nat.mul_le_mul_left _ (by omega)
    exact le_trans h1 (ramKindIO_le w n hw64 hn512)
  fin_cases kk
  · simp only [stepFuel, pqCanonKindList, hkind, List.getD, List.getElem?_cons_zero,
      Option.getD_some, pqCanonDelta]
    exact le_trans (Nat.min_le_right _ _) (Nat.add_le_add_left hio _)
  · simp only [stepFuel, pqCanonKindList, hkind, List.getD, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.getD_some, pqCanonDelta]
    exact le_trans (Nat.min_le_right _ _) (Nat.add_le_add_left hio _)

/-- 1-stage cumulative `NatInvAt` heap upper bound (`HB + (tDI + tBI) + c0 * Δ_0 + c1 * Δ_1 +
(tDF + tBF)`) matching `canonKeyIndNatFuels` / `canonAuthNatFuels` (`xFin` parameterized to cover
`sigXF`, `gdhXF`, `ckXF`, `mkXF`, `intXF`). -/
@[expose] def pqCanon1Hp (w nIO cInit cFin xFin mult mOn n kSl0 kSl1 constOn : ℕ) (s : ArmSplitNums)
    (c0 c1 : ℕ) : ℕ :=
  pqCanonHB w nIO +
    ((70 * (nIO + 1) + 30000) + (35 * cInit + 1000000000)) +
    c0 * pqCanonDelta mult mOn n kSl0 kSl1 constOn s 0 +
    c1 * pqCanonDelta mult mOn n kSl0 kSl1 constOn s 1 +
    ((70 * (nIO + 1) + 30000) + (35 * cFin + xFin))

/-- Scoped per-kind (`0` = online, `1` = offline RO) step heap/time increment matching
`pqCanonKindListOffOn` (`canonAuthNatFuels.{sigKs, gdhKs}`). -/
@[expose] def pqCanonDeltaOffOn (mult mOn n kSl0 kSl1 constOn : ℕ) (s : ArmSplitNums) : Fin 2 → ℕ
  | 0 => (mult * s.cOn + 4000000000 * (mOn + 1) + kSl0 * (n + 1) + constOn) + 18 * (n + 1)
  | 1 => (mult * s.cOff + 160000000 * mOn + 400000000 + kSl1 * (n + 1) + 400000) + 18 * (n + 1)

/-- 1-stage cumulative `NatInvAt` heap upper bound matching `pqCanonKindListOffOn`
(`canonAuthNatFuels.{sigKs, gdhKs}`). -/
@[expose] def pqCanon1HpOffOn (w nIO cInit cFin xFin mult mOn n kSl0 kSl1 constOn : ℕ)
    (s : ArmSplitNums) (c0 c1 : ℕ) : ℕ :=
  pqCanonHB w nIO +
    ((70 * (nIO + 1) + 30000) + (35 * cInit + 1000000000)) +
    c0 * pqCanonDeltaOffOn mult mOn n kSl0 kSl1 constOn s 0 +
    c1 * pqCanonDeltaOffOn mult mOn n kSl0 kSl1 constOn s 1 +
    ((70 * (nIO + 1) + 30000) + (35 * cFin + xFin))

/-- Generalized 2-stage cumulative `NatInvAt` heap upper bound (`xRes` parameterized to cover both
`55 * (nIO + 1) + 1.7B` and `canonAuthNatFuels.shcrXR`). -/
@[expose] def pqCanon2HpRes (w nIO cInit cCD cRes cFin xRes xFin mult mOn n kSl0 kSl1 constOn : ℕ)
    (s : ArmSplitNums) (c0 c1 : ℕ) : ℕ :=
  pqCanonHB w nIO +
    ((70 * (nIO + 1) + 30000) + (35 * cInit + 1000000000)) +
    (30000 + (35 * cCD + 1000000000)) +
    ((70 * (nIO + 1) + 30000) + (35 * cRes + xRes)) +
    c0 * pqCanonDelta mult mOn n kSl0 kSl1 constOn s 0 +
    c1 * pqCanonDelta mult mOn n kSl0 kSl1 constOn s 1 +
    ((70 * (nIO + 1) + 30000) + (35 * cFin + xFin))

/-- 2-stage cumulative `NatInvAt` heap upper bound (`HB + (tDI + tBI) + (tDC + tBC) + (tDR + tBR) +
c0 * Δ_0 + c1 * Δ_1 + (tDF + tBF)`) matching `canonKeyIndNatFuels` / `canonAuthNatFuels`. -/
@[expose] def pqCanon2Hp (w nIO cInit cCD cRes cFin xFin mult mOn n kSl0 kSl1 constOn : ℕ)
    (s : ArmSplitNums) (c0 c1 : ℕ) : ℕ :=
  pqCanon2HpRes w nIO cInit cCD cRes cFin (55 * (nIO + 1) + 1700000000) xFin mult mOn n kSl0 kSl1
    constOn s c0 c1

private theorem q_stepCostBudgetSplitRAM_le_RAM (S : Setup) (b : QueryBudget) (q_off k : ℕ)
    (hk1 : 1 ≤ k) (hk3 : k ≤ 3) (hq : b.q_total = k) :
    (k + 1) * stepCostBudgetSplitRAM S b q_off ≤ (2 * k + 1) * stepCostBudgetRAM S b := by
  unfold stepCostBudgetSplitRAM stepCostBudgetRAM
  rw [hq]; dsimp only
  set M_on := min b.q_on k; set M_off := min q_off k
  have hOn : M_on ≤ k := Nat.min_le_right _ _
  have hOff : M_off ≤ k := Nat.min_le_right _ _
  have hDh : min M_on S.N_dh ≤ min k S.N_dh :=
    le_min (le_trans (Nat.min_le_left _ _) hOn) (Nat.min_le_right _ _)
  have hSess : min M_on S.N_sess_tot ≤ min k S.N_sess_tot :=
    le_min (le_trans (Nat.min_le_left _ _) hOn) (Nat.min_le_right _ _)
  set CL := 2 ^ 16 + 64 * ((authMaxWireLen : ℕ) - 32)
  have hCL : CL = 587776 := by decide
  have hlog : Nat.log 2 (M_off + 2 * M_on + 1) < 4 :=
    Nat.log_lt_of_lt_pow (by omega) (by omega : M_off + 2 * M_on + 1 < 2 ^ 4)
  have s1 : CL * (M_on + 1) * (M_on + 1) ≤ CL * (k + 1) * (k + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left CL (by omega)) (by omega)
  have s2 : 2 ^ 15 * (M_on + 1) * (min M_on S.N_dh + min M_on S.N_sess_tot) ≤
      2 ^ 15 * (k + 1) * (min k S.N_dh + min k S.N_sess_tot) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
  have s3 : (k + 1) * (2 ^ 10 * (M_on + M_off + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot)) ≤
      (2 * k + 1) * (2 ^ 10 * (k + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot)) := by
    have hm : (k + 1) * (2 ^ 10 * (M_on + M_off + 1)) ≤ (2 * k + 1) * (2 ^ 10 * (k + 1)) := by
      calc (k + 1) * (2 ^ 10 * (M_on + M_off + 1))
          ≤ (k + 1) * (2 ^ 10 * (2 * k + 1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
        _ = (2 * k + 1) * (2 ^ 10 * (k + 1)) := by ring
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) hm
  have s4 : 2 ^ 13 * (M_off + M_on) * ((Nat.log 2 (M_off + 2 * M_on + 1) + 1) + 4) ≤ 2 ^ 13 * (2 * k) * 8 :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
  have s5 : 2 ^ 13 * M_off * M_on ≤ 2 ^ 13 * k * k :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ hOff) hOn
  have s6 : 2 ^ 11 * (min M_on S.N_dh) ^ 2 ≤ 2 ^ 11 * (min k S.N_dh) ^ 2 := by
    rw [sq, sq]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hDh hDh)
  have s7 : 2 ^ 8 * min M_on S.N_dh * min M_on S.N_sess_tot ≤
      2 ^ 8 * min k S.N_dh * min k S.N_sess_tot :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ hDh) hSess
  rw [hCL] at s1 ⊢
  rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl <;> omega

private theorem canon_hp_io_bound {q n nIO m0 m1 kSl0 kSl1 : ℕ}
    (hn : n ≤ nIO) (hm0 : m0 ≤ q) (hm1 : m1 ≤ q) (hkSl : kSl0 + kSl1 + 96 ≤ 500) :
    426 * (nIO + 1) + m0 * ((kSl0 + 78) * (n + 1)) + m1 * ((kSl1 + 18) * (n + 1)) ≤
      500 * ((q + 1) * (nIO + 1)) := by
  have ha := Nat.mul_le_mul hm0 (Nat.mul_le_mul_left (kSl0 + 78) (Nat.add_le_add_right hn 1))
  have hb := Nat.mul_le_mul hm1 (Nat.mul_le_mul_left (kSl1 + 18) (Nat.add_le_add_right hn 1))
  have hab : q * ((kSl0 + 78) * (nIO + 1)) + q * ((kSl1 + 18) * (nIO + 1)) ≤ q * (500 * (nIO + 1)) := by
    rw [show q * ((kSl0 + 78) * (nIO + 1)) + q * ((kSl1 + 18) * (nIO + 1)) =
      q * ((kSl0 + kSl1 + 96) * (nIO + 1)) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hkSl)
  have e2 : 500 * (nIO + 1) + q * (500 * (nIO + 1)) = 500 * ((q + 1) * (nIO + 1)) := by ring
  omega

private theorem canon_hp_cost_split {S : Setup} {b : QueryBudget}
    {q_off m0 m1 cFixTot mult : ℕ} {s : ArmSplitNums}
    (hmult : mult ≤ 11000) (hFix : 35 * cFixTot ≤ mult * s.cFix + 200000000)
    (hSplit : s.cFix + m0 * s.cOn + m1 * s.cOff ≤ stepCostBudgetSplitRAM S b q_off) :
    35 * cFixTot + m0 * (mult * s.cOn) + m1 * (mult * s.cOff) ≤
      11000 * stepCostBudgetSplitRAM S b q_off + 200000000 := by
  have e : mult * (s.cFix + m0 * s.cOn + m1 * s.cOff) =
      mult * s.cFix + (m0 * (mult * s.cOn) + m1 * (mult * s.cOff)) := by ring
  have hm := Nat.mul_le_mul hmult hSplit
  omega

private theorem pqCanon2Hp_base_bound {S : Setup} {b : QueryBudget}
    {w n nIO q_off cInit cCD cRes cFin xFin mult m0 m1 kSl0 kSl1 constOn c0 c1 : ℕ}
    (hw0 : 0 < w) (hn : n ≤ nIO) (hc0 : c0 ≤ m0) (hc1 : c1 ≤ m1)
    (hmult : mult ≤ 11000) (hOn : constOn ≤ 6800050000)
    (hxFin : xFin ≤ 1000000000 + 500000000 * (m0 * (m0 + 1)) +
      50000000 * m1 + 60 * ((m0 + 1) * (n + 1)))
    (s : ArmSplitNums)
    (hFix : 35 * (cInit + cCD + cRes + cFin) ≤ mult * s.cFix + 200000000)
    (hSplit : s.cFix + m0 * s.cOn + m1 * s.cOff ≤ stepCostBudgetSplitRAM S b q_off) :
    pqCanon2Hp w nIO cInit cCD cRes cFin xFin mult m0 n kSl0 kSl1 constOn s c0 c1 +
        pqCanonTSMax nIO ≤
      ((11000 * stepCostBudgetSplitRAM S b q_off) +
        (4500000000 * (m0 * (m0 + 1)) + 6800050000 * m0 + 8302120005 + 450400000 * m1)) +
      (426 * (nIO + 1) + m0 * ((kSl0 + 78) * (n + 1)) + m1 * ((kSl1 + 18) * (n + 1))) := by
  have hwf := wordsFor_le_nIO_add_one (nIO := nIO) hw0
  have hmon0 := Nat.mul_le_mul_right (pqCanonDelta mult m0 n kSl0 kSl1 constOn s 0) hc0
  have hmon1 := Nat.mul_le_mul_right (pqCanonDelta mult m0 n kSl0 kSl1 constOn s 1) hc1
  have hCostSp := canon_hp_cost_split hmult hFix hSplit
  have hcOn_le : m0 * constOn ≤ 6800050000 * m0 := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ hOn
  have hn60 : 60 * (n + 1) ≤ 60 * (nIO + 1) := Nat.mul_le_mul_left 60 (Nat.add_le_add_right hn 1)
  dsimp only [pqCanon2Hp, pqCanon2HpRes, pqCanonHB, pqCanonFB, pqCanonDelta, pqCanonTSMax]
    at hmon0 hmon1 ⊢
  have id_m0 : m0 * ((mult * s.cOn + 4000000000 * (m0 + 1) + kSl0 * (n + 1) + constOn) +
      18 * (n + 1)) + (500000000 * (m0 * (m0 + 1)) + 60 * ((m0 + 1) * (n + 1))) =
      m0 * (mult * s.cOn) + 4500000000 * (m0 * (m0 + 1)) + m0 * constOn +
        60 * (n + 1) + m0 * ((kSl0 + 78) * (n + 1)) := by ring
  have id_m1 : m1 * ((mult * s.cOff + 400000000 + kSl1 * (n + 1) + 400000) + 18 * (n + 1)) +
      50000000 * m1 = m1 * (mult * s.cOff) + 450400000 * m1 + m1 * ((kSl1 + 18) * (n + 1)) := by ring
  linarith only [hwf, hmon0, hmon1, hCostSp, hcOn_le, hn60, hxFin, id_m0, id_m1]

/-- Unified numeric budget closer absorbing BOTH `canon2_hp_le_hm_res` (`8.8B * min m0 1`,
`+50M * m0`, `+20M * m1`) AND `canon1_hp_le_hm_offOn` (`160M * (m1 * m0)`) simultaneously
below both `32000 * stepCostBudgetRAM` and `32000 * stepCostBudgetSplitRAM`. -/
private theorem canon_hp_budget_close (S : Setup) (b : QueryBudget) {q_off m0 m1 : ℕ}
    (hq192 : b.q_total ≤ 2 ^ 192) (hm0 : m0 = min b.q_on b.q_total)
    (hm1 : m1 = min q_off b.q_total) :
    11000 * stepCostBudgetSplitRAM S b q_off +
      (4500000000 * (m0 * (m0 + 1)) + 8800000000 * min m0 1 + 160000000 * (m1 * m0) +
        6850050000 * m0 + 8302120005 + 470400000 * m1) ≤
      min (32000 * stepCostBudgetRAM S b) (32000 * stepCostBudgetSplitRAM S b q_off) := by
  have hm0_q : m0 ≤ b.q_total := hm0 ▸ Nat.min_le_right _ _
  have hm1_q : m1 ≤ b.q_total := hm1 ▸ Nat.min_le_right _ _
  have hm_min1 : min m0 1 ≤ 1 := Nat.min_le_right _ _
  refine le_min ?_ ?_
  · have hSmall : ∀ k mul cEx : ℕ, b.q_total = k → 1 ≤ k → k ≤ 3 →
        11000 ≤ mul * (k + 1) → mul * (2 * k + 1) + cEx ≤ 32000 →
        4500000000 * (k * (k + 1)) + 8800000000 + 160000000 * (k * k) +
          6850050000 * k + 8302120005 + 470400000 * k ≤
          cEx * (587776 * (k * (k + 1)) + 587776 * k + 587776) →
        11000 * stepCostBudgetSplitRAM S b q_off +
          (4500000000 * (m0 * (m0 + 1)) + 8800000000 * min m0 1 + 160000000 * (m1 * m0) +
            6850050000 * m0 + 8302120005 + 470400000 * m1) ≤
          32000 * stepCostBudgetRAM S b := by
      intro k mul cEx hk hk1 hk3 hL hR hN
      have hSp := q_stepCostBudgetSplitRAM_le_RAM S b q_off k hk1 hk3 hk
      have hCostU : 11000 * stepCostBudgetSplitRAM S b q_off ≤
          (mul * (2 * k + 1)) * stepCostBudgetRAM S b := by
        calc 11000 * stepCostBudgetSplitRAM S b q_off
            ≤ (mul * (k + 1)) * stepCostBudgetSplitRAM S b q_off := Nat.mul_le_mul_right _ hL
          _ = mul * ((k + 1) * stepCostBudgetSplitRAM S b q_off) := by ring
          _ ≤ mul * ((2 * k + 1) * stepCostBudgetRAM S b) := Nat.mul_le_mul_left _ hSp
          _ = (mul * (2 * k + 1)) * stepCostBudgetRAM S b := by ring
      have hDecU := stepCostBudgetRAM_decomp_full S b
      rw [hk] at hm0_q hm1_q hDecU
      have hq0 := Nat.mul_le_mul hm0_q (Nat.add_le_add_right hm0_q 1)
      have h10 := Nat.mul_le_mul hm1_q hm0_q
      have hDecC := Nat.mul_le_mul_left cEx hDecU
      have hTotR := Nat.mul_le_mul_right (stepCostBudgetRAM S b) hR
      rw [Nat.add_mul] at hTotR
      linarith only [hCostU, hq0, h10, hm0_q, hm1_q, hm_min1, hN, hDecC, hTotR]
    by_cases hq0 : b.q_total = 0
    · have hSp := stepCostBudgetSplitRAM_le_two_RAM S b q_off hq192
      simp only [hq0, ↓reduceIte] at hSp
      have hc0_z : m0 = 0 := Nat.eq_zero_of_le_zero (hq0 ▸ hm0_q)
      have hc1_z : m1 = 0 := Nat.eq_zero_of_le_zero (hq0 ▸ hm1_q)
      have hFl := stepCostBudgetRAM_floor S b
      rw [hc0_z, hc1_z]; simp only [Nat.zero_mul, Nat.zero_min, Nat.mul_zero]; linarith only [hSp, hFl]
    · by_cases hq1 : b.q_total = 1
      · exact hSmall 1 5500 15500 hq1 (by decide) (by decide) (by decide) (by decide) (by decide)
      · by_cases hq2 : b.q_total = 2
        · exact hSmall 2 3667 13665 hq2 (by decide) (by decide) (by decide) (by decide) (by decide)
        · by_cases hq3 : b.q_total = 3
          · exact hSmall 3 2750 12750 hq3 (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hq4 : 4 ≤ b.q_total := by omega
            have hSp2 := stepCostBudgetSplitRAM_le_two_RAM S b q_off hq192
            simp only [hq0, ↓reduceIte] at hSp2
            have hDecU := Nat.mul_le_mul_left 10000 (stepCostBudgetRAM_decomp_full S b)
            have h0q := Nat.mul_le_mul hm0_q (Nat.add_le_add_right hm0_q 1)
            have h10q := Nat.mul_le_mul hm1_q (le_trans hm0_q (Nat.le_succ _))
            have hq5q : 5 * b.q_total ≤ b.q_total * (b.q_total + 1) := by
              rw [Nat.mul_comm 5]; exact Nat.mul_le_mul_left _ (Nat.succ_le_succ hq4)
            linarith only [hSp2, hDecU, h0q, h10q, hm0_q, hm1_q, hm_min1, hq5q, hq4,
              Nat.zero_le (b.q_total * (b.q_total + 1))]
  · have hDecS := stepCostBudgetSplitRAM_decomp_offOn S b q_off
    rw [← hm0, ← hm1] at hDecS
    have hDec21 := Nat.mul_le_mul_left 21000 hDecS
    have hm1_le : min m0 1 ≤ m0 := Nat.min_le_left _ _
    have h2m : 2 * m0 ≤ m0 * (m0 + 1) := by
      cases m0 with
      | zero => decide
      | succ k => rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left (k + 1) (Nat.succ_le_succ (Nat.succ_pos k))
    linarith only [hDec21, hm1_le, h2m, Nat.zero_le (m0 * (m0 + 1)), Nat.zero_le (m1 * m0)]

/-- **Generalized master 2-stage `hp ≤ pqCanonHm` headroom theorem (`xRes`-parametric)** covering
both `55 * (nIO + 1) + 1.7B` and `canonAuthNatFuels.shcrXR`. -/
theorem canon2_hp_le_hm_res (S : Setup) (b : QueryBudget)
    {w n nIO q_off cInit cCD cRes cFin xRes xFin mult kSl0 kSl1 constOn c0 c1 : ℕ}
    (hw0 : 0 < w) (hn : n ≤ nIO) (hq192 : b.q_total ≤ 2 ^ 192)
    (counts : Fin 2 → ℕ) (hc0_eq : counts 0 = min b.q_on b.q_total)
    (hc1_eq : counts 1 = min q_off b.q_total)
    (hc0 : c0 ≤ counts 0) (hc1 : c1 ≤ counts 1)
    (hmult : mult ≤ 11000) (hkSl : kSl0 + kSl1 + 96 ≤ 500)
    (hOn : constOn ≤ 6800050000)
    (hxRes : xRes ≤ 55 * (nIO + 1) + 1700000000 +
      8800000000 * min (counts 0) 1 + 50000000 * counts 0 + 20000000 * counts 1)
    (hxFin : xFin ≤ 1000000000 + 500000000 * (counts 0 * (counts 0 + 1)) +
      50000000 * counts 1 + 60 * ((counts 0 + 1) * (n + 1)))
    (s : ArmSplitNums)
    (hFix : 35 * (cInit + cCD + cRes + cFin) ≤ mult * s.cFix + 200000000)
    (hSplit : s.cFix + counts 0 * s.cOn + counts 1 * s.cOff ≤ stepCostBudgetSplitRAM S b q_off) :
    pqCanon2HpRes w nIO cInit cCD cRes cFin xRes xFin mult (counts 0) n kSl0 kSl1 constOn s c0 c1 ≤
      pqCanonHm S b q_off nIO n := by
  have hBase := pqCanon2Hp_base_bound (kSl0 := kSl0) (kSl1 := kSl1)
    hw0 hn hc0 hc1 hmult hOn hxFin s hFix hSplit
  have hstep0 : pqCanon2HpRes w nIO cInit cCD cRes cFin xRes xFin mult (counts 0) n kSl0 kSl1 constOn s c0 c1 ≤
      pqCanon2Hp w nIO cInit cCD cRes cFin xFin mult (counts 0) n kSl0 kSl1 constOn s c0 c1 +
        (8800000000 * min (counts 0) 1 + 50000000 * counts 0 + 20000000 * counts 1) := by
    dsimp only [pqCanon2HpRes, pqCanon2Hp]; linarith only [hxRes]
  have hIO := canon_hp_io_bound hn (hc0_eq ▸ Nat.min_le_right _ _) (hc1_eq ▸ Nat.min_le_right _ _) hkSl
  have hBud := canon_hp_budget_close S b hq192 hc0_eq hc1_eq
  unfold pqCanonHm canonSpace
  refine Nat.le_sub_of_add_le
    (le_trans (b := min (pqCanonTUnif S b nIO) (pqCanonTSplit S b q_off nIO)) (le_min ?_ ?_)
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
  · unfold pqCanonTUnif
    have := le_trans hBud (Nat.min_le_left _ _)
    linarith only [hstep0, hBase, hIO, this, Nat.zero_le (counts 1 * counts 0)]
  · unfold pqCanonTSplit
    have := le_trans hBud (Nat.min_le_right _ _)
    linarith only [hstep0, hBase, hIO, this, Nat.zero_le (counts 1 * counts 0)]

/-- **Master 2-stage & 1-stage `hp ≤ pqCanonHm` headroom theorem** (at fixed `xRes = 55*(nIO+1) + 1.7B`). -/
theorem canon2_hp_le_hm (S : Setup) (b : QueryBudget)
    {w n nIO q_off cInit cCD cRes cFin xFin mult kSl0 kSl1 constOn c0 c1 : ℕ}
    (hw0 : 0 < w) (hn : n ≤ nIO) (hq192 : b.q_total ≤ 2 ^ 192)
    (counts : Fin 2 → ℕ) (hc0_eq : counts 0 = min b.q_on b.q_total)
    (hc1_eq : counts 1 = min q_off b.q_total)
    (hc0 : c0 ≤ counts 0) (hc1 : c1 ≤ counts 1)
    (hmult : mult ≤ 11000) (hkSl : kSl0 + kSl1 + 96 ≤ 500)
    (hOn : constOn ≤ 6800050000)
    (hxFin : xFin ≤ 1000000000 + 500000000 * (counts 0 * (counts 0 + 1)) +
      50000000 * counts 1 + 60 * ((counts 0 + 1) * (n + 1)))
    (s : ArmSplitNums)
    (hFix : 35 * (cInit + cCD + cRes + cFin) ≤ mult * s.cFix + 200000000)
    (hSplit : s.cFix + counts 0 * s.cOn + counts 1 * s.cOff ≤ stepCostBudgetSplitRAM S b q_off) :
    pqCanon2Hp w nIO cInit cCD cRes cFin xFin mult (counts 0) n kSl0 kSl1 constOn s c0 c1 ≤
      pqCanonHm S b q_off nIO n :=
  canon2_hp_le_hm_res S b hw0 hn hq192 counts hc0_eq hc1_eq hc0 hc1 hmult hkSl hOn
    (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
    hxFin s hFix hSplit

theorem pqCanon1Hp_le_pqCanon2Hp (w nIO cInit cFin xFin mult mOn n kSl0 kSl1 constOn : ℕ)
    (s : ArmSplitNums) (c0 c1 : ℕ) :
    pqCanon1Hp w nIO cInit cFin xFin mult mOn n kSl0 kSl1 constOn s c0 c1 ≤
      pqCanon2Hp w nIO cInit 0 0 cFin xFin mult mOn n kSl0 kSl1 constOn s c0 c1 := by
  dsimp only [pqCanon1Hp, pqCanon2Hp, pqCanon2HpRes]
  omega

/-- **Master 1-stage `hp ≤ pqCanonHm` headroom theorem** (immediate corollary of `canon2_hp_le_hm`
with `cCD = cRes = 0`). -/
theorem canon1_hp_le_hm (S : Setup) (b : QueryBudget)
    {w n nIO q_off cInit cFin xFin mult kSl0 kSl1 constOn c0 c1 : ℕ}
    (hw0 : 0 < w) (hn : n ≤ nIO) (hq192 : b.q_total ≤ 2 ^ 192)
    (counts : Fin 2 → ℕ) (hc0_eq : counts 0 = min b.q_on b.q_total)
    (hc1_eq : counts 1 = min q_off b.q_total)
    (hc0 : c0 ≤ counts 0) (hc1 : c1 ≤ counts 1)
    (hmult : mult ≤ 11000) (hkSl : kSl0 + kSl1 + 96 ≤ 500)
    (hOn : constOn ≤ 6800050000)
    (hxFin : xFin ≤ 1000000000 + 500000000 * (counts 0 * (counts 0 + 1)) +
      50000000 * counts 1 + 60 * ((counts 0 + 1) * (n + 1)))
    (s : ArmSplitNums)
    (hFix : 35 * (cInit + cFin) ≤ mult * s.cFix + 200000000)
    (hSplit : s.cFix + counts 0 * s.cOn + counts 1 * s.cOff ≤ stepCostBudgetSplitRAM S b q_off) :
    pqCanon1Hp w nIO cInit cFin xFin mult (counts 0) n kSl0 kSl1 constOn s c0 c1 ≤
      pqCanonHm S b q_off nIO n :=
  le_trans (pqCanon1Hp_le_pqCanon2Hp _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    (canon2_hp_le_hm S b hw0 hn hq192 counts hc0_eq hc1_eq hc0 hc1 hmult hkSl hOn hxFin s
      (by simpa using hFix) hSplit)

/-- **Scoped 1-stage `pqCanon1HpOffOn ≤ pqCanonHm` headroom theorem** for `Auth.sig` and `Auth.gdh`
(`pqCanonKindListOffOn`), absorbing `160000000 * (counts 1 * counts 0)` into `pqCanonTUnif` and
into `C3 = 2 ^ 13 * M_off * M_on` (`160000000 ≤ 21000 * 8192 = 172032000`) of `pqCanonTSplit`. -/
theorem canon1_hp_le_hm_offOn (S : Setup) (b : QueryBudget)
    {w n nIO q_off cInit cFin xFin mult kSl0 kSl1 constOn c0 c1 : ℕ}
    (hw0 : 0 < w) (hn : n ≤ nIO) (hq192 : b.q_total ≤ 2 ^ 192)
    (counts : Fin 2 → ℕ) (hc0_eq : counts 0 = min b.q_on b.q_total)
    (hc1_eq : counts 1 = min q_off b.q_total)
    (hc0 : c0 ≤ counts 0) (hc1 : c1 ≤ counts 1)
    (hmult : mult ≤ 11000) (hkSl : kSl0 + kSl1 + 96 ≤ 500)
    (hOn : constOn ≤ 6800050000)
    (hxFin : xFin ≤ 1000000000 + 500000000 * (counts 0 * (counts 0 + 1)) +
      50000000 * counts 1 + 60 * ((counts 0 + 1) * (n + 1)))
    (s : ArmSplitNums)
    (hFix : 35 * (cInit + cFin) ≤ mult * s.cFix + 200000000)
    (hSplit : s.cFix + counts 0 * s.cOn + counts 1 * s.cOff ≤ stepCostBudgetSplitRAM S b q_off) :
    pqCanon1HpOffOn w nIO cInit cFin xFin mult (counts 0) n kSl0 kSl1 constOn s c0 c1 ≤
      pqCanonHm S b q_off nIO n := by
  have hBase := pqCanon2Hp_base_bound (cCD := 0) (cRes := 0) (kSl0 := kSl0) (kSl1 := kSl1)
    hw0 hn hc0 hc1 hmult hOn hxFin s (by simpa using hFix) hSplit
  have h12 := pqCanon1Hp_le_pqCanon2Hp w nIO cInit cFin xFin mult (counts 0) n kSl0 kSl1 constOn s c0 c1
  have hEqOff : pqCanon1HpOffOn w nIO cInit cFin xFin mult (counts 0) n kSl0 kSl1 constOn s c0 c1 =
      pqCanon1Hp w nIO cInit cFin xFin mult (counts 0) n kSl0 kSl1 constOn s c0 c1 +
        c1 * (160000000 * counts 0) := by
    dsimp only [pqCanon1HpOffOn, pqCanon1Hp, pqCanonDeltaOffOn, pqCanonDelta]; ring
  have hCrossMon : c1 * (160000000 * counts 0) ≤ 160000000 * (counts 1 * counts 0) := by
    have hm := Nat.mul_le_mul_right (160000000 * counts 0) hc1
    rwa [show counts 1 * (160000000 * counts 0) = 160000000 * (counts 1 * counts 0) by ring] at hm
  have hIO := canon_hp_io_bound hn (hc0_eq ▸ Nat.min_le_right _ _) (hc1_eq ▸ Nat.min_le_right _ _) hkSl
  have hBud := canon_hp_budget_close S b hq192 hc0_eq hc1_eq
  unfold pqCanonHm canonSpace
  refine Nat.le_sub_of_add_le
    (le_trans (b := min (pqCanonTUnif S b nIO) (pqCanonTSplit S b q_off nIO)) (le_min ?_ ?_)
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
  · unfold pqCanonTUnif
    have := le_trans hBud (Nat.min_le_left _ _)
    linarith only [hEqOff, h12, hCrossMon, hBase, hIO, this,
      Nat.zero_le (min (counts 0) 1), Nat.zero_le (counts 0), Nat.zero_le (counts 1)]
  · unfold pqCanonTSplit
    have := le_trans hBud (Nat.min_le_right _ _)
    linarith only [hEqOff, h12, hCrossMon, hBase, hIO, this,
      Nat.zero_le (min (counts 0) 1), Nat.zero_le (counts 0), Nat.zero_le (counts 1)]

/-! ### 3d. Closed All-10-Arm `hp ≤ pqCanonHm` Corollaries (Incl. `gdhXF` & All 6 SWEEP N2 Arms) -/

private theorem pqCanon1Hp_le_offOn (w nIO cInit cFin xFin mult mOn n kSl0 kSl1 constOn : ℕ)
    (s : ArmSplitNums) (c0 c1 : ℕ) :
    pqCanon1Hp w nIO cInit cFin xFin mult mOn n kSl0 kSl1 constOn s c0 c1 ≤
      pqCanon1HpOffOn w nIO cInit cFin xFin mult mOn n kSl0 kSl1 constOn s c0 c1 := by
  dsimp only [pqCanon1Hp, pqCanon1HpOffOn, pqCanonDelta, pqCanonDeltaOffOn]
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left c1 (by omega)) _) _

/-- 2/10 (`KeyInd.gdh`): closed `pqCanon1Hp ≤ pqCanonHm` for `canonKiGdhR` at `gdhXF =
1000000000 + 500000000 * (mOn * (mOn + 1)) + 50000000 * mOff`. -/
theorem canonKiGdh_hp_le_hm (S : Setup) (b : QueryBudget) {w n c0 c1 : ℕ}
    (hw0 : 0 < w) (hq192 : b.q_total ≤ 2 ^ 192)
    (hc0 : c0 ≤ keyIndKindCounts b 0) (hc1 : c1 ≤ keyIndKindCounts b 1) :
    pqCanon1Hp w (keyIndNIO n) (canonKiGdhR S b w hw0).init.cost
      (canonKiGdhR S b w hw0).finish.cost
      (canonKeyIndNatFuels b n (canonKeyIndSplitNums S b)).gdhXF
      8120 (keyIndKindCounts b 0) n 280 100 240050000
      (canonKeyIndSplitNums S b).gdh c0 c1 ≤
      pqCanonHm S b b.q_ro (keyIndNIO n) n := by
  have hT := gdhKH_toAuth_inRange S b
  have hSp := (canonKeyIndSplitOK S b).gdh
  have hTc := PqCanonClampIn.pqSigDdhToAuthR_clampIn1 _ ▸ PqCanonClampIn.redQueriesIn_clampIn1 _ _ hT
  have hi0 := PqCanonClampIn.cost_clampPhase1_le (fgKeyInd1KeyGapDhKindAtomicProgH S b).init
  have hct : PqCanonClampIn.clampTypeCost
      (.prod (_root_.SignalPqxdh.Costed.PB 32) (_root_.SignalPqxdh.Costed.PB 32)) ≤ 10000 := by decide
  refine canon1_hp_le_hm S b hw0 (keyIndNIO_ge_n n) hq192 (keyIndKindCounts b) rfl rfl hc0 hc1
    (by decide) (by decide) (by decide) (by dsimp only [canonKeyIndNatFuels]; omega)
    (canonKeyIndSplitNums S b).gdh ?_ hSp.split_le
  dsimp only [canonKiGdhR, reSampR]; rw [cost_reSampC, cost_reSampC]
  have hi := canonKiAuthSigDdhC_cost_le _ hTc.init; have hf := canonKiAuthSigDdhC_cost_le _ hT.finish
  have hf0 := hSp.fix_le
  dsimp only [canonAuthSigDdhR, CanonComp.mapQueryRed, canonAuthSigDdhC, pqSigDdhToAuthR,
    PqCanonClampIn.clampIn1] at hi hf ⊢; omega

/-- 3/10 (`KeyInd.shcr` — **SWEEP N2 arm #1**): closed `pqCanon2Hp ≤ pqCanonHm` for
`canonKiShcrHR2` at `shcrXF`. -/
theorem canonKiShcrH_hp_le_hm (S : Setup) (b : QueryBudget) {w n c0 c1 : ℕ}
    (hw0 : 0 < w) (hq192 : b.q_total ≤ 2 ^ 192)
    (hc0 : c0 ≤ keyIndKindCounts b 0) (hc1 : c1 ≤ keyIndKindCounts b 1) :
    pqCanon2Hp w (keyIndNIO n) (canonKiShcrHR2 S b w hw0).init.cost
      (canonKiShcrHR2 S b w hw0).chDone.cost (canonKiShcrHR2 S b w hw0).resume.cost
      (canonKiShcrHR2 S b w hw0).finish.cost
      (canonKeyIndNatFuels b n (canonKeyIndSplitNums S b)).shcrXF
      8120 (keyIndKindCounts b 0) n 280 100 240050000
      (canonKeyIndSplitNums S b).shcr c0 c1 ≤
      pqCanonHm S b b.q_ro (keyIndNIO n) n := by
  have hT := shcrKH_toAuth_inRange S b
  have hSp := (canonKeyIndSplitOK S b).shcr
  have hTc := PqCanonClampIn.pqPrimToAuthR2_clampIn2 _ ▸ PqCanonClampIn.redQueriesIn2_clampIn2 _ _ hT
  have hi0 := PqCanonClampIn.cost_clampPhase1_le (shcrKeyInd1KeyKindAtomicProgH S b).init
  have hr0 := PqCanonClampIn.cost_clampPhase3_le (shcrKeyInd1KeyKindAtomicProgH S b).resume
  have hf0' := PqCanonClampIn.cost_clampPhase3_le (shcrKeyInd1KeyKindAtomicProgH S b).finish
  have hct1 : PqCanonClampIn.clampTypeCost
      (.prod (_root_.SignalPqxdh.Costed.PB 1568) (_root_.SignalPqxdh.Costed.PB 3168)) ≤ 10000 := by decide
  have hct2 : PqCanonClampIn.clampTypeCost
      (.prod (_root_.SignalPqxdh.Costed.PB 32) (_root_.SignalPqxdh.Costed.PB 1568)) ≤ 10000 := by decide
  have hm_quad : keyIndKindCounts b 0 ≤ keyIndKindCounts b 0 * (keyIndKindCounts b 0 + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  refine canon2_hp_le_hm S b hw0 (keyIndNIO_ge_n n) hq192 (keyIndKindCounts b) rfl rfl hc0 hc1
    (by decide) (by decide) (by decide) (by dsimp only [canonKeyIndNatFuels]; omega)
    (canonKeyIndSplitNums S b).shcr ?_ hSp.split_le
  dsimp only [canonKiShcrHR2, reSampR2]; rw [cost_reSampC, cost_reSampC, cost_reSampC, cost_reSampC]
  have h1 := canonKiAuthPrimC_cost_le _ hTc.init; have h2 := canonKiAuthPrimC_cost_le _ hT.chDone
  have h3 := canonKiAuthPrimC_cost_le _ hTc.resume; have h4 := canonKiAuthPrimC_cost_le _ hTc.finish
  have hf0 := hSp.fix_le
  dsimp only [canonAuthPrimR2, CanonComp.mapQueryRed2, canonAuthPrimC, pqPrimToAuthR2,
    PqCanonClampIn.clampIn2] at h1 h2 h3 h4 ⊢; omega

/-- 4b/10 (`Auth.sig` `pqCanon1HpOffOn`): closed `pqCanon1HpOffOn ≤ pqCanonHm` for `canonAuSigR` at
`sigXF` and `sigKs = pqCanonKindListOffOn ...`. -/
theorem canonAuSig_hp_le_hm_offOn (S : Setup) (b : QueryBudget) {w n c0 c1 : ℕ}
    (hw0 : 0 < w) (hq192 : b.q_total ≤ 2 ^ 192)
    (hc0 : c0 ≤ authKindCounts b 0) (hc1 : c1 ≤ authKindCounts b 1) :
    pqCanon1HpOffOn w (authNIO n) (canonAuSigR S b w hw0).init.cost
      (canonAuSigR S b w hw0).finish.cost
      (canonAuthNatFuels b n (canonAuthSplitNums S b)).sigXF
      10850 (authKindCounts b 0) n 280 100 6800050000
      (canonAuthSplitNums S b).sig c0 c1 ≤
      pqCanonHm S b (b.q_ro + b.q_roRoot) (authNIO n) n := by
  have hT := a1s2H_inRange S b
  have hSp := (canonAuthSplitOK S b).sig
  have hTc := PqCanonClampIn.redQueriesIn_clampIn1 _ _ hT
  have hi0 := PqCanonClampIn.cost_clampPhase1_le (a1s2KindProgH S b).init
  have hct : PqCanonClampIn.clampTypeCost (_root_.ReductionDsl.PB 32) ≤ 10000 := by decide
  refine canon1_hp_le_hm_offOn S b hw0 (authNIO_ge_n n) hq192 (authKindCounts b) rfl rfl hc0 hc1
    (by decide) (by decide) (by decide) (by dsimp only [canonAuthNatFuels]; omega)
    (canonAuthSplitNums S b).sig ?_ hSp.split_le
  dsimp only [canonAuSigR, reSampR]; rw [cost_reSampC, cost_reSampC]
  have hi := canonAuSigDdhC_cost_le _ hTc.init; have hf := canonAuSigDdhC_cost_le _ hT.finish
  have hf0 := hSp.fix_le
  dsimp only [canonAuthSigDdhR, CanonComp.mapQueryRed, canonAuthSigDdhC,
    PqCanonClampIn.clampIn1] at hi hf ⊢; omega

/-- 4/10 (`Auth.sig` — **SWEEP N2 arm #2**): closed `pqCanon1Hp ≤ pqCanonHm` for `canonAuSigR` at
`sigXF`. -/
theorem canonAuSig_hp_le_hm (S : Setup) (b : QueryBudget) {w n c0 c1 : ℕ}
    (hw0 : 0 < w) (hq192 : b.q_total ≤ 2 ^ 192)
    (hc0 : c0 ≤ authKindCounts b 0) (hc1 : c1 ≤ authKindCounts b 1) :
    pqCanon1Hp w (authNIO n) (canonAuSigR S b w hw0).init.cost
      (canonAuSigR S b w hw0).finish.cost
      (canonAuthNatFuels b n (canonAuthSplitNums S b)).sigXF
      10850 (authKindCounts b 0) n 280 100 6800050000
      (canonAuthSplitNums S b).sig c0 c1 ≤
      pqCanonHm S b (b.q_ro + b.q_roRoot) (authNIO n) n :=
  le_trans (pqCanon1Hp_le_offOn _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    (canonAuSig_hp_le_hm_offOn S b hw0 hq192 hc0 hc1)

/-- 5/10 (`Auth.gdh` — **SWEEP N2 arm #3**): closed `pqCanon1Hp ≤ pqCanonHm` for `canonAuGdhR` at
`gdhXF = 1000000000 + 500000000 * (mOn * (mOn + 1)) + 50000000 * mOff`. -/
theorem canonAuGdh_hp_le_hm (S : Setup) (b : QueryBudget) {w n c0 c1 : ℕ}
    (hw0 : 0 < w) (hq192 : b.q_total ≤ 2 ^ 192)
    (hc0 : c0 ≤ authKindCounts b 0) (hc1 : c1 ≤ authKindCounts b 1) :
    pqCanon1Hp w (authNIO n) (canonAuGdhR S b w hw0).init.cost
      (canonAuGdhR S b w hw0).finish.cost
      (canonAuthNatFuels b n (canonAuthSplitNums S b)).gdhXF
      10850 (authKindCounts b 0) n 280 100 6800050000
      (canonAuthSplitNums S b).gdh c0 c1 ≤
      pqCanonHm S b (b.q_ro + b.q_roRoot) (authNIO n) n := by
  have hT := a1g2H_inRange S b
  have hSp := (canonAuthSplitOK S b).gdh
  have hTc := PqCanonClampIn.redQueriesIn_clampIn1 _ _ hT
  have hi0 := PqCanonClampIn.cost_clampPhase1_le (a1g2KindProgH S b).init
  have hct : PqCanonClampIn.clampTypeCost
      (.prod (_root_.ReductionDsl.PB 32) (_root_.ReductionDsl.PB 32)) ≤ 10000 := by decide
  refine canon1_hp_le_hm S b hw0 (authNIO_ge_n n) hq192 (authKindCounts b) rfl rfl hc0 hc1
    (by decide) (by decide) (by decide) (by dsimp only [canonAuthNatFuels]; omega)
    (canonAuthSplitNums S b).gdh ?_ hSp.split_le
  dsimp only [canonAuGdhR, reSampR]; rw [cost_reSampC, cost_reSampC]
  have hi := canonAuSigDdhC_cost_le _ hTc.init; have hf := canonAuSigDdhC_cost_le _ hT.finish
  have hf0 := hSp.fix_le
  dsimp only [canonAuthSigDdhR, CanonComp.mapQueryRed, canonAuthSigDdhC,
    PqCanonClampIn.clampIn1] at hi hf ⊢; omega

/-- 6/10 (`Auth.shcr`): closed `pqCanon2HpRes ≤ pqCanonHm` for `canonAuShcrR2` at `(shcrXR, shcrXF)`. -/
theorem canonAuShcr_hp_le_hm (S : Setup) (b : QueryBudget) {w n c0 c1 : ℕ}
    (hw0 : 0 < w) (hq192 : b.q_total ≤ 2 ^ 192)
    (hc0 : c0 ≤ authKindCounts b 0) (hc1 : c1 ≤ authKindCounts b 1) :
    pqCanon2HpRes w (authNIO n) (canonAuShcrR2 S b w hw0).init.cost
      (canonAuShcrR2 S b w hw0).chDone.cost (canonAuShcrR2 S b w hw0).resume.cost
      (canonAuShcrR2 S b w hw0).finish.cost
      (canonAuthNatFuels b n (canonAuthSplitNums S b)).shcrXR
      (canonAuthNatFuels b n (canonAuthSplitNums S b)).shcrXF
      10850 (authKindCounts b 0) n 280 100 6800050000
      (canonAuthSplitNums S b).shcr c0 c1 ≤
      pqCanonHm S b (b.q_ro + b.q_roRoot) (authNIO n) n := by
  have hT := shcrAH_inRange S b
  have hSp := (canonAuthSplitOK S b).shcr
  have hTc := PqCanonClampIn.redQueriesIn2_clampIn2 _ _ hT
  have hi0 := PqCanonClampIn.cost_clampPhase1_le (shcrAuth1KeyKindProgH S b).init
  have hr0 := PqCanonClampIn.cost_clampPhase3_le (shcrAuth1KeyKindProgH S b).resume
  have hf0' := PqCanonClampIn.cost_clampPhase3_le (shcrAuth1KeyKindProgH S b).finish
  have hct1 : PqCanonClampIn.clampTypeCost
      (.prod (_root_.ReductionDsl.PB 1568) (_root_.ReductionDsl.PB 3168)) ≤ 9500 := by decide
  have hct2 : PqCanonClampIn.clampTypeCost
      (.prod (_root_.ReductionDsl.PB 32) (_root_.ReductionDsl.PB 1568)) ≤ 3300 := by decide
  refine canon2_hp_le_hm_res S b hw0 (authNIO_ge_n n) hq192 (authKindCounts b) rfl rfl hc0 hc1
    (by decide) (by decide) (by decide)
    (by dsimp only [canonAuthNatFuels]; exact le_rfl) (by dsimp only [canonAuthNatFuels]; omega)
    (canonAuthSplitNums S b).shcr ?_ hSp.split_le
  dsimp only [canonAuShcrR2, reSampR2]; rw [cost_reSampC, cost_reSampC, cost_reSampC, cost_reSampC]
  have h1 := canonAuPrimC_cost_le _ hTc.init; have h2 := canonAuPrimC_cost_le _ hT.chDone
  have h3 := canonAuPrimC_cost_le _ hTc.resume; have h4 := canonAuPrimC_cost_le _ hTc.finish
  have hf0 := hSp.fix_le
  dsimp only [canonAuthPrimR2, CanonComp.mapQueryRed2, canonAuthPrimC,
    PqCanonClampIn.clampIn2] at h1 h2 h3 h4 ⊢; omega

/-- 7/10 (`Auth.ck` — **SWEEP N2 arm #4**): closed `pqCanon1Hp ≤ pqCanonHm` for `canonAuCkR` at
`ckXF`. -/
theorem canonAuCk_hp_le_hm (S : Setup) (b : QueryBudget) {w n c0 c1 : ℕ}
    (hw0 : 0 < w) (hq192 : b.q_total ≤ 2 ^ 192)
    (hc0 : c0 ≤ authKindCounts b 0) (hc1 : c1 ≤ authKindCounts b 1) :
    pqCanon1Hp w (authNIO n) (canonAuCkR S b w hw0).init.cost
      (canonAuCkR S b w hw0).finish.cost
      (canonAuthNatFuels b n (canonAuthSplitNums S b)).ckXF
      10850 (authKindCounts b 0) n 280 100 6800050000
      (canonAuthSplitNums S b).ck c0 c1 ≤
      pqCanonHm S b (b.q_ro + b.q_roRoot) (authNIO n) n := by
  have hT := ckH_inRange S b
  have hSp := (canonAuthSplitOK S b).ck
  have hTc := PqCanonClampIn.redQueriesIn_clampIn1 _ _ hT
  have hi0 := PqCanonClampIn.cost_clampPhase1_le (prfCk1KeyKindProgH S b).init
  have hct : PqCanonClampIn.clampTypeCost
      (.prod (_root_.ReductionDsl.PB 32) (_root_.ReductionDsl.PB 32)) ≤ 10000 := by decide
  refine canon1_hp_le_hm S b hw0 (authNIO_ge_n n) hq192 (authKindCounts b) rfl rfl hc0 hc1
    (by decide) (by decide) (by decide) (by dsimp only [canonAuthNatFuels]; omega)
    (canonAuthSplitNums S b).ck ?_ hSp.split_le
  dsimp only [canonAuCkR, reSampR]; rw [cost_reSampC, cost_reSampC]
  have hi := canonAuPrimC_cost_le _ hTc.init; have hf := canonAuPrimC_cost_le _ hT.finish
  have hf0 := hSp.fix_le
  dsimp only [canonAuthPrimR, CanonComp.mapQueryRed, canonAuthPrimC,
    PqCanonClampIn.clampIn1] at hi hf ⊢; omega

/-- 8/10 (`Auth.msgk` — **SWEEP N2 arm #5**): closed `pqCanon1Hp ≤ pqCanonHm` for `canonAuMkR` at
`mkXF`. -/
theorem canonAuMk_hp_le_hm (S : Setup) (b : QueryBudget) {w n c0 c1 : ℕ}
    (hw0 : 0 < w) (hq192 : b.q_total ≤ 2 ^ 192)
    (hc0 : c0 ≤ authKindCounts b 0) (hc1 : c1 ≤ authKindCounts b 1) :
    pqCanon1Hp w (authNIO n) (canonAuMkR S b w hw0).init.cost
      (canonAuMkR S b w hw0).finish.cost
      (canonAuthNatFuels b n (canonAuthSplitNums S b)).mkXF
      10850 (authKindCounts b 0) n 280 100 6800050000
      (canonAuthSplitNums S b).msgk c0 c1 ≤
      pqCanonHm S b (b.q_ro + b.q_roRoot) (authNIO n) n := by
  have hT := mkH_tight S b; have hSp := (canonAuthSplitOK S b).msgk
  refine canon1_hp_le_hm S b hw0 (authNIO_ge_n n) hq192 (authKindCounts b) rfl rfl hc0 hc1
    (by decide) (by decide) (by decide) (by dsimp only [canonAuthNatFuels]; omega)
    (canonAuthSplitNums S b).msgk ?_ hSp.split_le
  dsimp only [canonAuMkR, reSampR]; rw [cost_reSampC, cost_reSampC]
  have hi := canonAuMkC_cost_le _ hT.init; have hf := canonAuMkC_cost_le _ hT.finish
  have hf0 := hSp.fix_le; dsimp only [canonPrfMkR, CanonComp.mapQueryRed, canonPrfMkC] at hi hf ⊢; omega

/-- 9/10 (`Auth.cpa`): closed `pqCanon2Hp ≤ pqCanonHm` for `canonAuCpaR2` at `cpaXF`. -/
theorem canonAuCpa_hp_le_hm (S : Setup) (b : QueryBudget) {w n c0 c1 : ℕ}
    (hw0 : 0 < w) (hq192 : b.q_total ≤ 2 ^ 192)
    (hc0 : c0 ≤ authKindCounts b 0) (hc1 : c1 ≤ authKindCounts b 1) :
    pqCanon2Hp w (authNIO n) (canonAuCpaR2 S b w hw0).init.cost
      (canonAuCpaR2 S b w hw0).chDone.cost (canonAuCpaR2 S b w hw0).resume.cost
      (canonAuCpaR2 S b w hw0).finish.cost
      (canonAuthNatFuels b n (canonAuthSplitNums S b)).cpaXF
      10850 (authKindCounts b 0) n 280 100 6800050000
      (canonAuthSplitNums S b).cpa c0 c1 ≤
      pqCanonHm S b (b.q_ro + b.q_roRoot) (authNIO n) n := by
  have hT := cpaH_inRange S b; have hSp := (canonAuthSplitOK S b).cpa
  refine canon2_hp_le_hm S b hw0 (authNIO_ge_n n) hq192 (authKindCounts b) rfl rfl hc0 hc1
    (by decide) (by decide) (by decide) (by dsimp only [canonAuthNatFuels]; omega)
    (canonAuthSplitNums S b).cpa ?_ hSp.split_le
  dsimp only [canonAuCpaR2, reSampR2]; rw [cost_reSampC, cost_reSampC, cost_reSampC, cost_reSampC]
  have h1 := canonAuPrimC_cost_le _ hT.init; have h2 := canonAuPrimC_cost_le _ hT.chDone
  have h3 := canonAuPrimC_cost_le _ hT.resume; have h4 := canonAuPrimC_cost_le _ hT.finish
  have hf0 := hSp.fix_le; dsimp only [canonAuthPrimR2, CanonComp.mapQueryRed2, canonAuthPrimC] at h1 h2 h3 h4 ⊢; omega

/-- 10/10 (`Auth.int` — **SWEEP N2 arm #6**): closed `pqCanon1Hp ≤ pqCanonHm` for `canonAuHmR` at
`intXF`. -/
theorem canonAuHm_hp_le_hm (S : Setup) (b : QueryBudget) {w n c0 c1 : ℕ}
    (hw0 : 0 < w) (hq192 : b.q_total ≤ 2 ^ 192)
    (hc0 : c0 ≤ authKindCounts b 0) (hc1 : c1 ≤ authKindCounts b 1) :
    pqCanon1Hp w (authNIO n) (canonAuHmR S b w hw0).init.cost
      (canonAuHmR S b w hw0).finish.cost
      (canonAuthNatFuels b n (canonAuthSplitNums S b)).intXF
      10850 (authKindCounts b 0) n 280 100 6800050000
      (canonAuthSplitNums S b).int c0 c1 ≤
      pqCanonHm S b (b.q_ro + b.q_roRoot) (authNIO n) n := by
  have hT := hmH_exact S b; have hSp := (canonAuthSplitOK S b).int
  refine canon1_hp_le_hm S b hw0 (authNIO_ge_n n) hq192 (authKindCounts b) rfl rfl hc0 hc1
    (by decide) (by decide) (by decide) (by dsimp only [canonAuthNatFuels]; omega)
    (canonAuthSplitNums S b).int ?_ hSp.split_le
  dsimp only [canonAuHmR, reSampR]; rw [cost_reSampC, cost_reSampC]
  have hi := canonAuHmC_cost_le _ hT.init; have hf := canonAuHmC_cost_le _ hT.finish
  have hf0 := hSp.fix_le; dsimp only [canonPrfHmacR, CanonComp.mapQueryRed, canonPrfHmacC] at hi hf ⊢; omega

end PqCanonCeiling

/-! ## 4. Ready-to-Call 1-Stage (`natRC`) & 2-Stage (`natRC2`) `PhaseOKG ∧ (touched < B)` Closers -/

section PhaseTouchedClosers

variable {S_sig : Sig} {O : Ops S_sig} {ι : Type} {T : OracleSpec ι} {I : Iface S_sig T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- **1. `natInitPC` one-shot `PhaseOKG` + `touched < B` closer** from `GenOKCFHT (wireAnsPred Ans)`
(valid at **every** `fuel ≥ pc.tPre + tB + pc.tSuf + 1`; touched bound valid at **every** `fuel`). -/
theorem natInit_phaseOKG_and_touched_at
    {B w : ℕ} (hw : 0 < w) (M : RAMMacros) (enc : (b : S_sig.Base) → S_sig.den b → List Bool)
    (Ans : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    (FB HB dst room hp_init Hm xMax tB tD tS fuel : ℕ)
    (hB : Hm + tS ≤ B)
    {σ Xt At : Ty S_sig} (LX : Lay Xt) (hLX : LayW w LX) (hnX : NoListLay LX = true)
    (SA : NSerI w enc regLen At []) (hSA : NSerIT SA)
    (cm : Comp O I [Xt] (.prod At σ))
    {F : Env [Xt] → ℕ}
    (hg : GenOKCFHT (wireAnsPred Ans) w M enc Ans (compileComp w E EC cm) (compLen E EC cm)
      (compReq E EC cm) F cm)
    (hreq : compReq E EC cm ≤ room)
    (dec : List Bool → At.denote)
    (hW : NatWidthAt w Hm tS) (hL : LayoutOK FB HB dst room)
    (hΔ : HB + (tD + tB) ≤ hp_init) (hHm : hp_init ≤ Hm)
    (bs : List Bool) {x : Xt.denote} (hin : InOK w HB bs)
    (hxEnc : bs = layEnc enc LX x) (hxOK : LayOK enc LX x) (hxFit : ValFitsW w enc Xt x)
    (htD : ndesSlopeTD LX w bs.length ≤ tD)
    (htS : ∀ a, 5 + SA.time a + 5 ≤ tS)
    (hOut : ∀ a, dec (SA.bits a) = a)
    (htB : F (.cons x .nil) ≤ tB)
    (hfuel : (natInitPC hw FB HB room xMax (compLen E EC cm) tD tS LX hLX SA dst).tPre + tB +
      (natInitPC hw FB HB room xMax (compLen E EC cm) tD tS LX hLX SA dst).tSuf + 1 ≤ fuel)
    (hfits : compFitsW w enc Ans cm (.cons x .nil)) :
    let pc := natInitPC hw FB HB room xMax (compLen E EC cm) tD tS LX hLX SA dst
    PhaseOKG w M enc Ans (compilePhase w E EC pc cm) fuel (RAMSnapshot.empty numRegs) bs cm
      (.cons x .nil) id
      (fun (p : List Bool × RAMSnapshot numRegs) (z : At.denote × σ.denote) =>
        dec p.1 = z.1 ∧ NatInvAt w enc HB hp_init Hm σ p.2 z.2) ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred Ans)
        (ramRunPhase (spec := wireSpec I) w M (compilePhase w E EC pc cm) fuel
          (RAMSnapshot.empty numRegs) bs) →
      ∀ a ∈ c_end.touched, a < B) := by
  set pc := natInitPC hw FB HB room xMax (compLen E EC cm) tD tS LX hLX SA dst
  have hlB : (compileComp w E EC cm pc.offs pc.dst pc.pre.length).length = compLen E EC cm :=
    hg.toGenOKCF.1 _ _ _
  have hds := desSerOKG_of_desSerOK (Ans := Ans) (cm := cm)
    (natDesSerOK_init_at (I := I) (σ := σ) hw M enc FB HB dst room hp_init
      Hm xMax (compLen E EC cm) tB tD tS LX hLX hnX SA _ hlB dec hW hL hΔ hHm bs hin hxEnc hxOK
      hxFit htD htS hOut)
  refine ⟨phaseOKG_of_genOKCF hg.toGenOKCF pc hreq _ bs (.cons x .nil) htB hfuel id _ hds hfits,
    ?_⟩
  intro out c_end
  obtain ⟨-, time, htb, okHT⟩ := hg
  have hblk : BlockAt (compilePhase w E EC pc cm) pc.pre.length
      (compileComp w E EC cm pc.offs pc.dst pc.pre.length) := blockAt_append _ _ _
  exact natInitPC_touched_where_at (wireAnsPred Ans) hw M enc Ans FB HB dst room hp_init Hm xMax
    (compLen E EC cm) tB tD tS hB LX hLX hnX SA hSA _ hlB cm (fun _ => True)
    (fun _ _ => trivial) hW hL hΔ hHm (fun a _ => htS a) bs hin hxEnc hxOK hxFit htD
    ((htb _).trans htB) hfits (okHT _ pc.offs pc.dst pc.room pc.pre.length hreq hblk) fuel

/-- **2. `natHandlePC` (1-stage `step`) one-shot `PhaseOKG` + `touched < B` closer** from
`GenOKCFHT (wireAnsPred Ans)` (`costAtS`). -/
theorem natStep_phaseOKG_and_touched_at
    {B w : ℕ} (hw : 0 < w) (M : RAMMacros) (enc : (b : S_sig.Base) → S_sig.den b → List Bool)
    (Ans : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    (FB HB dst room hp_cur hp_next Hm xMax tB tD tS fuel : ℕ)
    (hB : Hm + tS ≤ B)
    {σ Qt Rt : Ty S_sig} (LQ : Lay Qt) (hLQ : LayW w LQ) (hnQ : NoListLay LQ = true)
    (SR : NSerI w enc regLen Rt []) (hSR : NSerIT SR)
    (cm : Comp O I [σ, Qt] (.prod Rt σ))
    {F : Env [σ, Qt] → ℕ}
    (hg : GenOKCFHT (wireAnsPred Ans) w M enc Ans (compileComp w E EC cm) (compLen E EC cm)
      (compReq E EC cm) F cm)
    (hreq : compReq E EC cm ≤ room)
    {β : Type} (rd : Rt.denote → β) (dec : List Bool → β) (Pser : Rt.denote → Prop)
    {s : σ.denote} {q : Qt.denote}
    (hPG : ∀ v ∈ gsupp I Ans (wireEval cm (.cons s (.cons q .nil))), Pser v.1)
    (hW : NatWidthAt w Hm tS) (hL : LayoutOK FB HB dst room)
    (hΔ : hp_cur + (tD + tB) ≤ hp_next) (hHm : hp_next ≤ Hm)
    (htS : ∀ r, Pser r → 5 + SR.time r + 5 ≤ tS)
    (hOut : ∀ r, Pser r → dec (SR.bits r) = rd r)
    (snap : RAMSnapshot numRegs) (hsnap_tch : ∀ a ∈ snap.touched, a < B)
    (hinv : NatInvAt w enc HB hp_cur Hm σ snap s)
    (bs : List Bool) (hin : InOK w HB bs)
    (hqEnc : bs = layEnc enc LQ q) (hqOK : LayOK enc LQ q) (hqFit : ValFitsW w enc Qt q)
    (htD : ndesSlopeTD LQ w bs.length ≤ tD)
    (htB : F (.cons s (.cons q .nil)) ≤ tB)
    (hfuel : (natHandlePC hw FB room xMax (compLen E EC cm) tD tS LQ hLQ SR dst).tPre + tB +
      (natHandlePC hw FB room xMax (compLen E EC cm) tD tS LQ hLQ SR dst).tSuf + 1 ≤ fuel)
    (hfits : compFitsW w enc Ans cm (.cons s (.cons q .nil))) :
    let pc := natHandlePC hw FB room xMax (compLen E EC cm) tD tS LQ hLQ SR dst
    PhaseOKG w M enc Ans (compilePhase w E EC pc cm) fuel snap bs cm (.cons s (.cons q .nil)) id
      (fun (p : List Bool × RAMSnapshot numRegs) (v : Rt.denote × σ.denote) =>
        dec p.1 = rd v.1 ∧ NatInvAt w enc HB hp_next Hm σ p.2 v.2) ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred Ans)
        (ramRunPhase (spec := wireSpec I) w M (compilePhase w E EC pc cm) fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B) := by
  set pc := natHandlePC hw FB room xMax (compLen E EC cm) tD tS LQ hLQ SR dst
  have hlB : (compileComp w E EC cm pc.offs pc.dst pc.pre.length).length = compLen E EC cm :=
    hg.toGenOKCF.1 _ _ _
  have hds := natDesSerOKG_step_at (I := I) hw M enc Ans FB HB dst room hp_cur hp_next Hm xMax
    (compLen E EC cm) tB tD tS LQ hLQ hnQ SR _ hlB cm rd dec Pser hPG hW hL hΔ hHm htS hOut hinv
    hin hqEnc hqOK hqFit htD
  refine ⟨phaseOKG_of_genOKCF hg.toGenOKCF pc hreq snap bs (.cons s (.cons q .nil)) htB hfuel id _
    hds hfits, ?_⟩
  intro out c_end
  obtain ⟨-, time, htb, okHT⟩ := hg
  have hblk : BlockAt (compilePhase w E EC pc cm) pc.pre.length
      (compileComp w E EC cm pc.offs pc.dst pc.pre.length) := blockAt_append _ _ _
  exact natHandlePC_touched_where_at (wireAnsPred Ans) hw M enc Ans FB HB dst room hp_cur hp_next
    Hm xMax (compLen E EC cm) tB tD tS hB LQ hLQ hnQ SR hSR _ hlB cm Pser hPG hW hL hΔ hHm htS
    snap hsnap_tch hinv bs hin hqEnc hqOK hqFit htD ((htb _).trans htB) hfits
    (okHT _ pc.offs pc.dst pc.room pc.pre.length hreq hblk) fuel

/-- **3. `natHandlePC` (2-stage `post`) one-shot `PhaseOKG` + `touched < B` closer** from
`GenOKCFHT (wireAnsPred Ans)` (`costAtS`). -/
theorem natPost_phaseOKG_and_touched_at
    {B w : ℕ} (hw : 0 < w) (M : RAMMacros) (enc : (b : S_sig.Base) → S_sig.den b → List Bool)
    (Ans : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    (FB HB dst room hp_cur hp_next Hm xMax tB tD tS fuel : ℕ)
    (hB : Hm + tS ≤ B)
    {σ Qt Rt : Ty S_sig} (LQ : Lay Qt) (hLQ : LayW w LQ) (hnQ : NoListLay LQ = true)
    (SR : NSerI w enc regLen Rt []) (hSR : NSerIT SR)
    (cm : Comp O I [σ, Qt] (.prod Rt σ))
    {F : Env [σ, Qt] → ℕ}
    (hg : GenOKCFHT (wireAnsPred Ans) w M enc Ans (compileComp w E EC cm) (compLen E EC cm)
      (compReq E EC cm) F cm)
    (hreq : compReq E EC cm ≤ room)
    {β : Type} (rd : Rt.denote → β) (dec : List Bool → β) (Pser : Rt.denote → Prop)
    {s : σ.denote} {q : Qt.denote}
    (hPG : ∀ v ∈ gsupp I Ans (wireEval cm (.cons s (.cons q .nil))), Pser v.1)
    (hW : NatWidthAt w Hm tS) (hL : LayoutOK FB HB dst room)
    (hΔ : hp_cur + (tD + tB) ≤ hp_next) (hHm : hp_next ≤ Hm)
    (htS : ∀ r, Pser r → 5 + SR.time r + 5 ≤ tS)
    (hOut : ∀ r, Pser r → dec (SR.bits r) = rd r)
    (snap : RAMSnapshot numRegs) (hsnap_tch : ∀ a ∈ snap.touched, a < B)
    (hinv : NatInvAt w enc HB hp_cur Hm σ snap s)
    (bs : List Bool) (hin : InOK w HB bs)
    (hqEnc : bs = layEnc enc LQ q) (hqOK : LayOK enc LQ q) (hqFit : ValFitsW w enc Qt q)
    (htD : ndesSlopeTD LQ w bs.length ≤ tD)
    (htB : F (.cons s (.cons q .nil)) ≤ tB)
    (hfuel : (natHandlePC hw FB room xMax (compLen E EC cm) tD tS LQ hLQ SR dst).tPre + tB +
      (natHandlePC hw FB room xMax (compLen E EC cm) tD tS LQ hLQ SR dst).tSuf + 1 ≤ fuel)
    (hfits : compFitsW w enc Ans cm (.cons s (.cons q .nil))) :
    let pc := natHandlePC hw FB room xMax (compLen E EC cm) tD tS LQ hLQ SR dst
    PhaseOKG w M enc Ans (compilePhase w E EC pc cm) fuel snap bs cm (.cons s (.cons q .nil))
      (fun p => (rd p.1, p.2))
      (fun (p : List Bool × RAMSnapshot numRegs) (z : β × σ.denote) =>
        dec p.1 = z.1 ∧ NatInvAt w enc HB hp_next Hm σ p.2 z.2) ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred Ans)
        (ramRunPhase (spec := wireSpec I) w M (compilePhase w E EC pc cm) fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B) := by
  set pc := natHandlePC hw FB room xMax (compLen E EC cm) tD tS LQ hLQ SR dst
  have hlB : (compileComp w E EC cm pc.offs pc.dst pc.pre.length).length = compLen E EC cm :=
    hg.toGenOKCF.1 _ _ _
  have hds := natDesSerOKG_post_at (I := I) hw M enc Ans FB HB dst room hp_cur hp_next Hm xMax
    (compLen E EC cm) tB tD tS LQ hLQ hnQ SR _ hlB cm rd dec Pser hPG hW hL hΔ hHm htS hOut hinv
    hin hqEnc hqOK hqFit htD
  refine ⟨phaseOKG_of_genOKCF hg.toGenOKCF pc hreq snap bs (.cons s (.cons q .nil)) htB hfuel
    (fun p => (rd p.1, p.2)) _ hds hfits, ?_⟩
  intro out c_end
  obtain ⟨-, time, htb, okHT⟩ := hg
  have hblk : BlockAt (compilePhase w E EC pc cm) pc.pre.length
      (compileComp w E EC cm pc.offs pc.dst pc.pre.length) := blockAt_append _ _ _
  exact natHandlePC_touched_where_at (wireAnsPred Ans) hw M enc Ans FB HB dst room hp_cur hp_next
    Hm xMax (compLen E EC cm) tB tD tS hB LQ hLQ hnQ SR hSR _ hlB cm Pser hPG hW hL hΔ hHm htS
    snap hsnap_tch hinv bs hin hqEnc hqOK hqFit htD ((htb _).trans htB) hfits
    (okHT _ pc.offs pc.dst pc.room pc.pre.length hreq hblk) fuel

/-- **4. `natFinishPC` (1-stage `fin`) one-shot `PhaseOKG` + `touched < B` closer** from
`GenOKCFHT (wireAnsPred Ans)`. -/
theorem natFin_phaseOKG_and_touched_at
    {B w : ℕ} (hw : 0 < w) (M : RAMMacros) (enc : (b : S_sig.Base) → S_sig.den b → List Bool)
    (Ans : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    (FB HB dst room hp_cur Hm xMax tB tD tS fuel : ℕ)
    (hB : Hm + tS ≤ B)
    {σ Bt Ot : Ty S_sig} (LB : Lay Bt) (hLB : LayW w LB) (hnB : NoListLay LB = true)
    (SO : NSerI w enc regLen Ot []) (hSO : NSerIT SO)
    (cm : Comp O I [σ, Bt] Ot)
    {F : Env [σ, Bt] → ℕ}
    (hg : GenOKCFHT (wireAnsPred Ans) w M enc Ans (compileComp w E EC cm) (compLen E EC cm)
      (compReq E EC cm) F cm)
    (hreq : compReq E EC cm ≤ room)
    (dec : List Bool → Ot.denote) (Pser : Ot.denote → Prop)
    {s : σ.denote} {b : Bt.denote}
    (hPG : ∀ v ∈ gsupp I Ans (wireEval cm (.cons s (.cons b .nil))), Pser v)
    (hW : NatWidthAt w Hm tS) (hL : LayoutOK FB HB dst room)
    (hΔ : hp_cur + (tD + tB) ≤ Hm)
    (htS : ∀ o, Pser o → 5 + SO.time o + 5 ≤ tS)
    (hOut : ∀ o, Pser o → dec (SO.bits o) = o)
    (snap : RAMSnapshot numRegs) (hsnap_tch : ∀ a ∈ snap.touched, a < B)
    (hinv : NatInvAt w enc HB hp_cur Hm σ snap s)
    (bs : List Bool) (hin : InOK w HB bs)
    (hbEnc : bs = layEnc enc LB b) (hbOK : LayOK enc LB b) (hbFit : ValFitsW w enc Bt b)
    (htD : ndesSlopeTD LB w bs.length ≤ tD)
    (htB : F (.cons s (.cons b .nil)) ≤ tB)
    (hfuel : (natFinishPC hw FB room xMax (compLen E EC cm) tD tS LB hLB SO dst).tPre + tB +
      (natFinishPC hw FB room xMax (compLen E EC cm) tD tS LB hLB SO dst).tSuf + 1 ≤ fuel)
    (hfits : compFitsW w enc Ans cm (.cons s (.cons b .nil))) :
    let pc := natFinishPC hw FB room xMax (compLen E EC cm) tD tS LB hLB SO dst
    PhaseOKG w M enc Ans (compilePhase w E EC pc cm) fuel snap bs cm (.cons s (.cons b .nil)) id
      (fun (p : List Bool × RAMSnapshot numRegs) (o : Ot.denote) => dec p.1 = o) ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred Ans)
        (ramRunPhase (spec := wireSpec I) w M (compilePhase w E EC pc cm) fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B) := by
  set pc := natFinishPC hw FB room xMax (compLen E EC cm) tD tS LB hLB SO dst
  have hlB : (compileComp w E EC cm pc.offs pc.dst pc.pre.length).length = compLen E EC cm :=
    hg.toGenOKCF.1 _ _ _
  have hds := natDesSerOKG_fin_at (I := I) hw M enc Ans FB HB dst room hp_cur Hm xMax
    (compLen E EC cm) tB tD tS LB hLB hnB SO _ hlB cm dec Pser hPG hW hL hΔ htS hOut hinv hin
    hbEnc hbOK hbFit htD
  refine ⟨phaseOKG_of_genOKCF hg.toGenOKCF pc hreq snap bs (.cons s (.cons b .nil)) htB hfuel id _
    hds hfits, ?_⟩
  intro out c_end
  obtain ⟨-, time, htb, okHT⟩ := hg
  have hblk : BlockAt (compilePhase w E EC pc cm) pc.pre.length
      (compileComp w E EC cm pc.offs pc.dst pc.pre.length) := blockAt_append _ _ _
  exact natFinishPC_touched_where_at (wireAnsPred Ans) hw M enc Ans FB HB dst room hp_cur Hm xMax
    (compLen E EC cm) tB tD tS hB LB hLB hnB SO hSO _ hlB cm Pser hPG hW hL hΔ htS snap hsnap_tch
    hinv bs hin hbEnc hbOK hbFit htD ((htb _).trans htB) hfits
    (okHT _ pc.offs pc.dst pc.room pc.pre.length hreq hblk) fuel

/-- **5. `natCdPC` (2-stage `chDone`) one-shot `PhaseOKG` + `touched < B` closer** from
`GenOKCFHT (wireAnsPred Ans)`. -/
theorem natCD_phaseOKG_and_touched_at
    {B w : ℕ} (hw : 0 < w) (M : RAMMacros) (enc : (b : S_sig.Base) → S_sig.den b → List Bool)
    (Ans : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    (FB HB dst room hp_cur hp_next Hm xMax tB tD tS fuel : ℕ)
    (hB : Hm + tS ≤ B)
    {σ Bt Ct : Ty S_sig} (LB : Lay Bt) (hLB : LayW w LB) (hnB : NoListLay LB = true)
    (SC : NSerI w enc regLen Ct []) (hSC : NSerIT SC)
    (cm : Comp O I [σ, Bt] Ct)
    {F : Env [σ, Bt] → ℕ}
    (hg : GenOKCFHT (wireAnsPred Ans) w M enc Ans (compileComp w E EC cm) (compLen E EC cm)
      (compReq E EC cm) F cm)
    (hreq : compReq E EC cm ≤ room)
    (dec : List Bool → Ct.denote) (Pser : Ct.denote → Prop)
    {s : σ.denote} {b : Bt.denote}
    (hPG : ∀ v ∈ gsupp I Ans (wireEval cm (.cons s (.cons b .nil))), Pser v)
    (hW : NatWidthAt w Hm tS) (hL : LayoutOK FB HB dst room)
    (hΔ : hp_cur + (tD + tB) ≤ hp_next) (hHm : hp_next ≤ Hm)
    (htS : ∀ c, Pser c → 5 + SC.time c + 5 ≤ tS)
    (hOut : ∀ c, Pser c → dec (SC.bits c) = c)
    (snap : RAMSnapshot numRegs) (hsnap_tch : ∀ a ∈ snap.touched, a < B)
    (hinv : NatInvAt w enc HB hp_cur Hm σ snap s)
    (bs : List Bool) (hin : InOK w HB bs)
    (hbEnc : bs = layEnc enc LB b) (hbOK : LayOK enc LB b) (hbFit : ValFitsW w enc Bt b)
    (htD : ndesSlopeTD LB w bs.length ≤ tD)
    (htB : F (.cons s (.cons b .nil)) ≤ tB)
    (hfuel : (natCdPC hw FB room xMax (compLen E EC cm) tD tS LB hLB SC dst).tPre + tB +
      (natCdPC hw FB room xMax (compLen E EC cm) tD tS LB hLB SC dst).tSuf + 1 ≤ fuel)
    (hfits : compFitsW w enc Ans cm (.cons s (.cons b .nil))) :
    let pc := natCdPC hw FB room xMax (compLen E EC cm) tD tS LB hLB SC dst
    PhaseOKG w M enc Ans (compilePhase w E EC pc cm) fuel snap bs cm (.cons s (.cons b .nil)) id
      (fun (p : List Bool × RAMSnapshot numRegs) (c : Ct.denote) =>
        dec p.1 = c ∧ NatInvAt w enc HB hp_next Hm σ p.2 s) ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred Ans)
        (ramRunPhase (spec := wireSpec I) w M (compilePhase w E EC pc cm) fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B) := by
  set pc := natCdPC hw FB room xMax (compLen E EC cm) tD tS LB hLB SC dst
  have hlB : (compileComp w E EC cm pc.offs pc.dst pc.pre.length).length = compLen E EC cm :=
    hg.toGenOKCF.1 _ _ _
  have hds := natDesSerOKG_cd_at (I := I) hw M enc Ans FB HB dst room hp_cur hp_next Hm xMax
    (compLen E EC cm) tB tD tS LB hLB hnB SC _ hlB cm dec Pser hPG hW hL hΔ hHm htS hOut hinv hin
    hbEnc hbOK hbFit htD
  refine ⟨phaseOKG_of_genOKCF hg.toGenOKCF pc hreq snap bs (.cons s (.cons b .nil)) htB hfuel id _
    hds hfits, ?_⟩
  intro out c_end
  obtain ⟨-, time, htb, okHT⟩ := hg
  have hblk : BlockAt (compilePhase w E EC pc cm) pc.pre.length
      (compileComp w E EC cm pc.offs pc.dst pc.pre.length) := blockAt_append _ _ _
  exact natCdPC_touched_where_at (wireAnsPred Ans) hw M enc Ans FB HB dst room hp_cur hp_next Hm
    xMax (compLen E EC cm) tB tD tS hB LB hLB hnB SC hSC _ hlB cm Pser hPG hW hL hΔ hHm htS snap
    hsnap_tch hinv bs hin hbEnc hbOK hbFit htD ((htb _).trans htB) hfits
    (okHT _ pc.offs pc.dst pc.room pc.pre.length hreq hblk) fuel

/-- **6. `natResPC` (2-stage `resume`) one-shot `PhaseOKG` + `touched < B` closer** from
`GenOKCFHT (wireAnsPred Ans)`. -/
theorem natRes_phaseOKG_and_touched_at
    {B w : ℕ} (hw : 0 < w) (M : RAMMacros) (enc : (b : S_sig.Base) → S_sig.den b → List Bool)
    (Ans : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    (FB HB dst room hp_cur hp_next Hm xMax tB tD tS fuel : ℕ)
    (hB : Hm + tS ≤ B)
    {σ π Yt Rt : Ty S_sig} (LY : Lay Yt) (hLY : LayW w LY) (hnY : NoListLay LY = true)
    (SR : NSerI w enc regLen Rt []) (hSR : NSerIT SR)
    (cm : Comp O I [σ, π, Yt] (.prod Rt σ))
    {F : Env [σ, π, Yt] → ℕ}
    (hg : GenOKCFHT (wireAnsPred Ans) w M enc Ans (compileComp w E EC cm) (compLen E EC cm)
      (compReq E EC cm) F cm)
    (hreq : compReq E EC cm ≤ room)
    {β : Type} (rd : Rt.denote → β) (dec : List Bool → β) (Pser : Rt.denote → Prop)
    {pv : π.denote} {s : σ.denote} {y : Yt.denote}
    (hPG : ∀ v ∈ gsupp I Ans (wireEval cm (.cons s (.cons pv (.cons y .nil)))), Pser v.1)
    (hW : NatWidthAt w Hm tS) (hL : LayoutOK FB HB dst room) (hdst : 2 < dst)
    (hΔ : hp_cur + (tD + tB) ≤ hp_next) (hHm : hp_next ≤ Hm)
    (htS : ∀ r, Pser r → 5 + SR.time r + 5 ≤ tS)
    (hOut : ∀ r, Pser r → dec (SR.bits r) = rd r)
    (snap : RAMSnapshot numRegs) (hsnap_tch : ∀ a ∈ snap.touched, a < B)
    (hinv : NatInvAt w enc HB hp_cur Hm (.prod π σ) snap (pv, s))
    (bs : List Bool) (hin : InOK w HB bs)
    (hyEnc : bs = layEnc enc LY y) (hyOK : LayOK enc LY y) (hyFit : ValFitsW w enc Yt y)
    (htD : ndesSlopeTD LY w bs.length ≤ tD)
    (htB : F (.cons s (.cons pv (.cons y .nil))) ≤ tB)
    (hfuel : (natResPC hw FB room xMax (compLen E EC cm) tD tS LY hLY SR dst).tPre + tB +
      (natResPC hw FB room xMax (compLen E EC cm) tD tS LY hLY SR dst).tSuf + 1 ≤ fuel)
    (hfits : compFitsW w enc Ans cm (.cons s (.cons pv (.cons y .nil)))) :
    let pc := natResPC hw FB room xMax (compLen E EC cm) tD tS LY hLY SR dst
    PhaseOKG w M enc Ans (compilePhase w E EC pc cm) fuel snap bs cm
      (.cons s (.cons pv (.cons y .nil))) (fun p => (rd p.1, p.2))
      (fun (p : List Bool × RAMSnapshot numRegs) (z : β × σ.denote) =>
        dec p.1 = z.1 ∧ NatInvAt w enc HB hp_next Hm σ p.2 z.2) ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred Ans)
        (ramRunPhase (spec := wireSpec I) w M (compilePhase w E EC pc cm) fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B) := by
  set pc := natResPC hw FB room xMax (compLen E EC cm) tD tS LY hLY SR dst
  have hlB : (compileComp w E EC cm pc.offs pc.dst pc.pre.length).length = compLen E EC cm :=
    hg.toGenOKCF.1 _ _ _
  have hds := natDesSerOKG_res_at (I := I) hw M enc Ans FB HB dst room hp_cur hp_next Hm xMax
    (compLen E EC cm) tB tD tS LY hLY hnY SR _ hlB cm rd dec Pser hPG hW hL hdst hΔ hHm htS hOut
    hinv hin hyEnc hyOK hyFit htD
  refine ⟨phaseOKG_of_genOKCF hg.toGenOKCF pc hreq snap bs (.cons s (.cons pv (.cons y .nil))) htB
    hfuel (fun p => (rd p.1, p.2)) _ hds hfits, ?_⟩
  intro out c_end
  obtain ⟨-, time, htb, okHT⟩ := hg
  have hblk : BlockAt (compilePhase w E EC pc cm) pc.pre.length
      (compileComp w E EC cm pc.offs pc.dst pc.pre.length) := blockAt_append _ _ _
  exact natResPC_touched_where_at (wireAnsPred Ans) hw M enc Ans FB HB dst room hp_cur hp_next Hm
    xMax (compLen E EC cm) tB tD tS hB LY hLY hnY SR hSR _ hlB cm Pser hPG hW hL hdst hΔ hHm htS
    snap hsnap_tch hinv bs hin hyEnc hyOK hyFit htD ((htb _).trans htB) hfits
    (okHT _ pc.offs pc.dst pc.room pc.pre.length hreq hblk) fuel

/-- **7. `natFin2PC` (2-stage `fin`) one-shot `PhaseOKG` + `touched < B` closer** from
`GenOKCFHT (wireAnsPred Ans)`. -/
theorem natFin2_phaseOKG_and_touched_at
    {B w : ℕ} (hw : 0 < w) (M : RAMMacros) (enc : (b : S_sig.Base) → S_sig.den b → List Bool)
    (Ans : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    (FB HB dst room hp_cur Hm xMax tB tD tS fuel : ℕ)
    (hB : Hm + tS ≤ B)
    {σ Bt Yt Ot : Ty S_sig} (LBY : Lay (.prod Bt Yt)) (hLBY : LayW w LBY)
    (hnBY : NoListLay LBY = true)
    (SO : NSerI w enc regLen Ot []) (hSO : NSerIT SO)
    (cm : Comp O I [σ, Bt, Yt] Ot)
    {F : Env [σ, Bt, Yt] → ℕ}
    (hg : GenOKCFHT (wireAnsPred Ans) w M enc Ans (compileComp w E EC cm) (compLen E EC cm)
      (compReq E EC cm) F cm)
    (hreq : compReq E EC cm ≤ room)
    (dec : List Bool → Ot.denote) (Pser : Ot.denote → Prop)
    {s : σ.denote} {b : Bt.denote} {y : Yt.denote}
    (hPG : ∀ v ∈ gsupp I Ans (wireEval cm (.cons s (.cons b (.cons y .nil)))), Pser v)
    (hW : NatWidthAt w Hm tS) (hL : LayoutOK FB HB dst room) (hdst : 2 < dst)
    (hΔ : hp_cur + (tD + tB) ≤ Hm)
    (htS : ∀ o, Pser o → 5 + SO.time o + 5 ≤ tS)
    (hOut : ∀ o, Pser o → dec (SO.bits o) = o)
    (snap : RAMSnapshot numRegs) (hsnap_tch : ∀ a ∈ snap.touched, a < B)
    (hinv : NatInvAt w enc HB hp_cur Hm σ snap s)
    (bs : List Bool) (hin : InOK w HB bs)
    (hbyEnc : bs = layEnc enc LBY (b, y)) (hbyOK : LayOK enc LBY (b, y))
    (hbyFit : ValFitsW w enc (.prod Bt Yt) (b, y))
    (htD : ndesSlopeTD LBY w bs.length ≤ tD)
    (htB : F (.cons s (.cons b (.cons y .nil))) ≤ tB)
    (hfuel : (natFin2PC hw FB room xMax (compLen E EC cm) tD tS LBY hLBY SO dst).tPre + tB +
      (natFin2PC hw FB room xMax (compLen E EC cm) tD tS LBY hLBY SO dst).tSuf + 1 ≤ fuel)
    (hfits : compFitsW w enc Ans cm (.cons s (.cons b (.cons y .nil)))) :
    let pc := natFin2PC hw FB room xMax (compLen E EC cm) tD tS LBY hLBY SO dst
    PhaseOKG w M enc Ans (compilePhase w E EC pc cm) fuel snap bs cm
      (.cons s (.cons b (.cons y .nil))) id
      (fun (p : List Bool × RAMSnapshot numRegs) (o : Ot.denote) => dec p.1 = o) ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred Ans)
        (ramRunPhase (spec := wireSpec I) w M (compilePhase w E EC pc cm) fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B) := by
  set pc := natFin2PC hw FB room xMax (compLen E EC cm) tD tS LBY hLBY SO dst
  have hlB : (compileComp w E EC cm pc.offs pc.dst pc.pre.length).length = compLen E EC cm :=
    hg.toGenOKCF.1 _ _ _
  have hds := natDesSerOKG_fin2_at (I := I) hw M enc Ans FB HB dst room hp_cur Hm xMax
    (compLen E EC cm) tB tD tS LBY hLBY hnBY SO _ hlB cm dec Pser hPG hW hL hdst hΔ htS hOut hinv
    hin hbyEnc hbyOK hbyFit htD
  refine ⟨phaseOKG_of_genOKCF hg.toGenOKCF pc hreq snap bs (.cons s (.cons b (.cons y .nil))) htB
    hfuel id _ hds hfits, ?_⟩
  intro out c_end
  obtain ⟨-, time, htb, okHT⟩ := hg
  have hblk : BlockAt (compilePhase w E EC pc cm) pc.pre.length
      (compileComp w E EC cm pc.offs pc.dst pc.pre.length) := blockAt_append _ _ _
  exact natFin2PC_touched_where_at (wireAnsPred Ans) hw M enc Ans FB HB dst room hp_cur Hm xMax
    (compLen E EC cm) tB tD tS hB LBY hLBY hnBY SO hSO _ hlB cm Pser hPG hW hL hdst hΔ htS snap
    hsnap_tch hinv bs hin hbyEnc hbyOK hbyFit htD ((htb _).trans htB) hfits
    (okHT _ pc.offs pc.dst pc.room pc.pre.length hreq hblk) fuel

/-- **8. `natPrePC` (2-stage `handlePre`, zero `shift1Code`) one-shot `PhaseOKG` + `touched < B`
closer** from `GenOKCFHT (wireAnsPred Ans)` (`costAtS`). -/
theorem natPre_phaseOKG_and_touched_at
    {κ : Type} {G_sp : OracleSpec κ} {Cd : GameCodec S_sig G_sp}
    {rIn aIn aOut ch rIn2 out : Ty S_sig}
    {B w : ℕ} (hw : 0 < w) (M : RAMMacros) (enc : (b : S_sig.Base) → S_sig.den b → List Bool)
    (Ans : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G_sp Cd rIn aIn aOut ch rIn2 out)
    (game : GameWireCodec G_sp) (cCh : WireCodec ch.denote)
    (FB HB dst room hp_cur hp_next₁ hp_next₂ Hm xMax tB tD tS fuel : ℕ)
    (hB : Hm + tS ≤ B)
    (LQ : Lay Cd.Q) (hLQ : LayW w LQ) (hnQ : NoListLay LQ = true)
    (rSer : NSerI w enc regLen Cd.R [true]) (hrSer : NSerIT rSer)
    (chSer : NSerI w enc regLen ch [true]) (hchSer : NSerIT chSer)
    {F : Env [R.σ, Cd.Q] → ℕ}
    (hg : GenOKCFHT (wireAnsPred Ans) w M enc Ans (compileComp w E EC R.handlePre)
      (compLen E EC R.handlePre) (compReq E EC R.handlePre) F R.handlePre)
    (hreq : compReq E EC R.handlePre ≤ room)
    (Pser : (Ty.sum Cd.R ch).denote → Prop)
    {t : κ} {s : R.σ.denote}
    (hPGL : ∀ r s', .inl (r, s') ∈ gsupp I Ans
      (wireEval R.handlePre (.cons s (.cons (Cd.qenc t) .nil))) → Pser (.inl r))
    (hPGR : ∀ c pv s', .inr (c, pv, s') ∈ gsupp I Ans
      (wireEval R.handlePre (.cons s (.cons (Cd.qenc t) .nil))) → Pser (.inr c))
    (hW : NatWidthAt w Hm tS) (hL : LayoutOK FB HB dst room)
    (hΔ₁ : hp_cur + (tD + tB + 2) ≤ hp_next₁) (hHm₁ : hp_next₁ ≤ Hm)
    (hΔ₂ : hp_cur + (tD + tB + 2) ≤ hp_next₂) (hHm₂ : hp_next₂ ≤ Hm)
    (htSL : ∀ r, Pser (.inl r) → 30 + rSer.time r ≤ tS)
    (htSR : ∀ c, Pser (.inr c) → 30 + chSer.time c ≤ tS)
    (hOutL : ∀ r, Pser (.inl r) → game.decR t (rSer.bits r) = Cd.rdec t r)
    (hOutR : ∀ c, Pser (.inr c) → cCh.decodeOut (chSer.bits c) = c)
    (snap : RAMSnapshot numRegs) (hsnap_tch : ∀ a ∈ snap.touched, a < B)
    (hinv : NatInvAt w enc HB hp_cur Hm R.σ snap s)
    (hin : InOK w HB (game.encQ t))
    (hqEnc : game.encQ t = layEnc enc LQ (Cd.qenc t))
    (hqOK : LayOK enc LQ (Cd.qenc t)) (hqFit : ValFitsW w enc Cd.Q (Cd.qenc t))
    (htD : ndesSlopeTD LQ w (game.encQ t).length ≤ tD)
    (htB : F (.cons s (.cons (Cd.qenc t) .nil)) ≤ tB)
    (hfuel : (natPrePC hw FB room xMax (compLen E EC R.handlePre) tD tS LQ hLQ rSer chSer dst).tPre
      + tB +
      (natPrePC hw FB room xMax (compLen E EC R.handlePre) tD tS LQ hLQ rSer chSer dst).tSuf + 1 ≤
      fuel)
    (hfits : compFitsW w enc Ans R.handlePre (.cons s (.cons (Cd.qenc t) .nil))) :
    let pc := natPrePC hw FB room xMax (compLen E EC R.handlePre) tD tS LQ hLQ rSer chSer dst
    PhaseOKG w M enc Ans (compilePhase w E EC pc R.handlePre) fuel snap (game.encQ t) R.handlePre
      (.cons s (.cons (Cd.qenc t) .nil)) id
      (PreRel R t game cCh (NatInvAt w enc HB hp_next₁ Hm R.σ)
        (fun sn pv s' => NatInvAt w enc HB hp_next₂ Hm (.prod R.π R.σ) sn (pv, s'))) ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred Ans)
        (ramRunPhase (spec := wireSpec I) w M (compilePhase w E EC pc R.handlePre) fuel snap
          (game.encQ t)) →
      ∀ a ∈ c_end.touched, a < B) := by
  set pc := natPrePC hw FB room xMax (compLen E EC R.handlePre) tD tS LQ hLQ rSer chSer dst
  have hlB : (compileComp w E EC R.handlePre pc.offs pc.dst pc.pre.length).length =
      compLen E EC R.handlePre := hg.toGenOKCF.1 _ _ _
  have hds := natDesSerOKG_pre_at (I := I) hw M enc Ans R game cCh FB HB dst room hp_cur hp_next₁
    hp_next₂ Hm xMax (compLen E EC R.handlePre) tB tD tS LQ hLQ hnQ rSer chSer _ hlB Pser hPGL hPGR
    hW hL hΔ₁ hHm₁ hΔ₂ hHm₂ htSL htSR hOutL hOutR hinv hin hqEnc hqOK hqFit htD
  refine ⟨phaseOKG_of_genOKCF hg.toGenOKCF pc hreq snap (game.encQ t)
    (.cons s (.cons (Cd.qenc t) .nil)) htB hfuel id _ hds hfits, ?_⟩
  intro out c_end
  obtain ⟨-, time, htb, okHT⟩ := hg
  have hblk : BlockAt (compilePhase w E EC pc R.handlePre) pc.pre.length
      (compileComp w E EC R.handlePre pc.offs pc.dst pc.pre.length) := blockAt_append _ _ _
  exact natPrePC_touched_where_at (wireAnsPred Ans) hw M enc Ans FB HB dst room hp_cur hp_next₁
    hp_next₂ Hm xMax (compLen E EC R.handlePre) tB tD tS hB LQ hLQ hnQ rSer hrSer chSer hchSer _
    hlB R.handlePre cCh.decodeOut Pser hPGL hPGR hOutR hW hL hΔ₁ hHm₁ hΔ₂ hHm₂ htSL htSR snap
    hsnap_tch hinv (game.encQ t) hin hqEnc hqOK hqFit htD ((htb _).trans htB) hfits
    (okHT _ pc.offs pc.dst pc.room pc.pre.length hreq hblk) fuel

/-- **Convenience `WireIso` `supportAnsAt` `< B` phase wrapper** (directly discharges
`Arm1RunFacts` `touched < canonSpace` obligations on `KeyInd.sig` / `KeyInd.gdh`). -/
theorem touched_lt_of_phaseOKG_wireIso {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (e : WireIso (wireSpec I) W) {B w : ℕ} {M : RAMMacros}
    {enc : (b : S_sig.Base) → S_sig.den b → List Bool} {Ans : AnsPred I}
    {p : RAMProgram numRegs} {fuel : ℕ} {ansW : W.Domain → ℕ}
    {snap : RAMSnapshot numRegs} {bs : List Bool}
    {Γ : List (Ty S_sig)} {t : Ty S_sig} {cm : Comp O I Γ t} {ρ : Env Γ} {β : Type}
    {m : t.denote → β} {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hOK : PhaseOKG w M enc Ans p fuel snap bs cm ρ m Rel)
    (hSA : ∀ g x (a' : W.Range (e.toQ ⟨g, x⟩)), ShortAnsAt W ansW (e.toQ ⟨g, x⟩) a' →
      Ans g x (e.ansBack ⟨g, x⟩ a'))
    (htch : ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred Ans)
        (ramRunPhase (spec := wireSpec I) w M p fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B) :
    ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportAnsAt (spec := W) ansW
        (ramRunPhase (spec := W) w M p fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B :=
  fun ho => htch (supportAnsAt_wireIso_sub_ans_of_phaseOKG e w M enc Ans p fuel ansW snap bs cm ρ m
    Rel hOK hSA ho)

end PhaseTouchedClosers

/-! ## 5. Concrete Regime A (`w = 64, n = 2 ^ 20`) & Regime B (`w = 192, n = 2 ^ 130`) Witnesses -/

section RegimeWitnesses

/-- Concrete realistic `Setup` witness (`1024` identities, `SetupFits32`). -/
@[expose] def pqCanonWitnessSetup : Setup :=
  { N_id := 1024
    N_recv := 16
    N_opk := 64
    N_no_opk := 16
    N_send_opk := 64
    N_send_no_opk := 16 }

/-- Concrete Regime A `QueryBudget` (`q_total = 2 ^ 22`, `q_ro = 2 ^ 22`, `q_on = 16`):
uniform `q_total * xOn` exceeds `2 ^ 64` by `> 3,800×`, while `UnboundedSide`, `UnboundedAuthSide`,
`100×` (`> 80×`) overhead slack, `NatWidthAt 64`, `canonSpace < 2 ^ 64`, and all 10 `canon*_hp_le_hm`
headroom bounds hold simultaneously! -/
@[expose] def pqCanonWitnessBudgetA : QueryBudget :=
  { q_ro := 2 ^ 22
    q_roRoot := 0
    q_total := 2 ^ 22
    q_on := 16 }

/-- Concrete Regime B `QueryBudget` (`q_total = 2 ^ 30`, `q_ro = 2 ^ 30`, `q_on = 2 ^ 16`). -/
@[expose] def pqCanonWitnessBudgetB : QueryBudget :=
  { q_ro := 2 ^ 30
    q_roRoot := 0
    q_total := 2 ^ 30
    q_on := 2 ^ 16 }

theorem pqCanonWitnessSetup_fits32 : SetupFits32 pqCanonWitnessSetup := by
  unfold SetupFits32 pqCanonWitnessSetup; decide

/-- **Machine-checked Regime A (`w = 64, n = 2 ^ 20`) non-vacuity & `80×` slack witness:**
simultaneously witnesses `UnboundedSide`, `UnboundedAuthSide`, uniform-fuel `2 ^ 64` overflow
(`2 ^ 64 < q_total * (4000000000 * (q_total + 1))`), `4×` unconditional and `80×` witness-budget
frame/serializer overhead slack, `canonSpace < 2 ^ 64`, `NatWidthAt 64`, and `canon*_hp_le_hm`
across `KeyInd.{gdh,shcr}` and `Auth.{sig,gdh,ck,mk,int}` (explicitly exercising `gdhXF`!) at full
online + RO counts `(c0 := 16, c1 := 2 ^ 22)`. -/
theorem pqCanonTouchedAt_witness_regimeA_w64_n20_q22 :
    let S := pqCanonWitnessSetup
    let b := pqCanonWitnessBudgetA
    let w := 64
    let n := 2 ^ 20
    UnboundedSide S b w n ∧
    UnboundedAuthSide S b w n ∧
    2 ^ w < b.q_total * (4000000000 * (b.q_total + 1)) ∧
    4 * (pqCanonHB w (authNIO n) + pqCanonTSMax (authNIO n)) ≤
      min (pqCanonTUnif S b (authNIO n)) (pqCanonTSplit S b (b.q_ro + b.q_roRoot) (authNIO n)) ∧
    80 * (pqCanonHB w (authNIO n) + pqCanonTSMax (authNIO n)) ≤
      min (pqCanonTUnif S b (authNIO n)) (pqCanonTSplit S b (b.q_ro + b.q_roRoot) (authNIO n)) ∧
    canonSpace S b b.q_ro (keyIndNIO n) < 2 ^ w ∧
    canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n) < 2 ^ w ∧
    NatWidthAt w (pqCanonHm S b b.q_ro (keyIndNIO n) n) (pqCanonTSMax (keyIndNIO n)) ∧
    NatWidthAt w (pqCanonHm S b (b.q_ro + b.q_roRoot) (authNIO n) n) (pqCanonTSMax (authNIO n)) ∧
    pqCanon1Hp w (keyIndNIO n) (canonKiGdhR S b w (by decide)).init.cost
      (canonKiGdhR S b w (by decide)).finish.cost
      (canonKeyIndNatFuels b n (canonKeyIndSplitNums S b)).gdhXF
      8120 (keyIndKindCounts b 0) n 280 100 240050000
      (canonKeyIndSplitNums S b).gdh 16 (2 ^ 22) ≤
      pqCanonHm S b b.q_ro (keyIndNIO n) n ∧
    pqCanon2Hp w (keyIndNIO n) (canonKiShcrHR2 S b w (by decide)).init.cost
      (canonKiShcrHR2 S b w (by decide)).chDone.cost (canonKiShcrHR2 S b w (by decide)).resume.cost
      (canonKiShcrHR2 S b w (by decide)).finish.cost
      (canonKeyIndNatFuels b n (canonKeyIndSplitNums S b)).shcrXF
      8120 (keyIndKindCounts b 0) n 280 100 240050000
      (canonKeyIndSplitNums S b).shcr 16 (2 ^ 22) ≤
      pqCanonHm S b b.q_ro (keyIndNIO n) n ∧
    pqCanon1Hp w (authNIO n) (canonAuSigR S b w (by decide)).init.cost
      (canonAuSigR S b w (by decide)).finish.cost
      (canonAuthNatFuels b n (canonAuthSplitNums S b)).sigXF
      10850 (authKindCounts b 0) n 280 100 6800050000
      (canonAuthSplitNums S b).sig 16 (2 ^ 22) ≤
      pqCanonHm S b (b.q_ro + b.q_roRoot) (authNIO n) n ∧
    pqCanon1Hp w (authNIO n) (canonAuGdhR S b w (by decide)).init.cost
      (canonAuGdhR S b w (by decide)).finish.cost
      (canonAuthNatFuels b n (canonAuthSplitNums S b)).gdhXF
      10850 (authKindCounts b 0) n 280 100 6800050000
      (canonAuthSplitNums S b).gdh 16 (2 ^ 22) ≤
      pqCanonHm S b (b.q_ro + b.q_roRoot) (authNIO n) n ∧
    pqCanon1Hp w (authNIO n) (canonAuCkR S b w (by decide)).init.cost
      (canonAuCkR S b w (by decide)).finish.cost
      (canonAuthNatFuels b n (canonAuthSplitNums S b)).ckXF
      10850 (authKindCounts b 0) n 280 100 6800050000
      (canonAuthSplitNums S b).ck 16 (2 ^ 22) ≤
      pqCanonHm S b (b.q_ro + b.q_roRoot) (authNIO n) n ∧
    pqCanon1Hp w (authNIO n) (canonAuMkR S b w (by decide)).init.cost
      (canonAuMkR S b w (by decide)).finish.cost
      (canonAuthNatFuels b n (canonAuthSplitNums S b)).mkXF
      10850 (authKindCounts b 0) n 280 100 6800050000
      (canonAuthSplitNums S b).msgk 16 (2 ^ 22) ≤
      pqCanonHm S b (b.q_ro + b.q_roRoot) (authNIO n) n ∧
    pqCanon1Hp w (authNIO n) (canonAuHmR S b w (by decide)).init.cost
      (canonAuHmR S b w (by decide)).finish.cost
      (canonAuthNatFuels b n (canonAuthSplitNums S b)).intXF
      10850 (authKindCounts b 0) n 280 100 6800050000
      (canonAuthSplitNums S b).int 16 (2 ^ 22) ≤
      pqCanonHm S b (b.q_ro + b.q_roRoot) (authNIO n) n := by
  dsimp only
  have hKI : UnboundedSide pqCanonWitnessSetup pqCanonWitnessBudgetA 64 (2 ^ 20) := by
    refine ⟨⟨by decide, by decide⟩, by decide, by decide, pqCanonWitnessSetup_fits32, ?_⟩
    unfold RAMWidthOK; decide
  have hAU : UnboundedAuthSide pqCanonWitnessSetup pqCanonWitnessBudgetA 64 (2 ^ 20) := by
    refine ⟨⟨by decide, by decide⟩, by decide, by decide, pqCanonWitnessSetup_fits32, ?_⟩
    unfold RAMWidthOK; decide
  have hq192 : pqCanonWitnessBudgetA.q_total ≤ 2 ^ 192 := by decide
  refine ⟨hKI, hAU, by decide,
    pqCanon_overhead_slack_4x _ _ (by decide),
    pqCanon_overhead_slack_80x_q16 _ _ (by decide) (by decide) (by decide),
    canonSpace_keyInd_lt_two_pow_w hKI,
    canonSpace_auth_lt_two_pow_w hAU,
    pqCanonHm_keyInd_natWidthAt hKI le_rfl,
    pqCanonHm_auth_natWidthAt hAU le_rfl,
    canonKiGdh_hp_le_hm _ _ (by decide) hq192 (by decide) (by decide),
    canonKiShcrH_hp_le_hm _ _ (by decide) hq192 (by decide) (by decide),
    canonAuSig_hp_le_hm _ _ (by decide) hq192 (by decide) (by decide),
    canonAuGdh_hp_le_hm _ _ (by decide) hq192 (by decide) (by decide),
    canonAuCk_hp_le_hm _ _ (by decide) hq192 (by decide) (by decide),
    canonAuMk_hp_le_hm _ _ (by decide) hq192 (by decide) (by decide),
    canonAuHm_hp_le_hm _ _ (by decide) hq192 (by decide) (by decide)⟩

/-- **Machine-checked Regime B (`w = 192, n = 2 ^ 130, q_total = 2 ^ 30, q_on = 2 ^ 16`) non-vacuity
& `80×` slack witness:** simultaneously witnesses `RAMWordWindow 192`, `SetupFits32`, `RAMWidthOK 192`
for both `keyIndNIO (2 ^ 130)` and `authNIO (2 ^ 130)`, `4×` unconditional and `80×` witness-budget
frame/serializer overhead slack at `n = 2 ^ 130`, `canonSpace < 2 ^ 192`, `NatWidthAt 192`, and
`canon*_hp_le_hm` across `KeyInd.{gdh,shcr}` and `Auth.{sig,gdh,ck,mk,int}` (explicitly exercising
`gdhXF`!) at `(c0 := 2 ^ 16, c1 := 2 ^ 30)`. -/
theorem pqCanonTouchedAt_witness_regimeB_w192_n130_q30 :
    let S := pqCanonWitnessSetup
    let b := pqCanonWitnessBudgetB
    let w := 192
    let n := 2 ^ 130
    RAMWordWindow w ∧
    SetupFits32 S ∧
    RAMWidthOK w (2 * pqxdhRAMTimeMin S b b.q_ro (keyIndNIO n)) (keyIndNIO n) ∧
    RAMWidthOK w (2 * pqxdhRAMTimeMin S b (b.q_ro + b.q_roRoot) (authNIO n)) (authNIO n) ∧
    4 * (pqCanonHB w (authNIO n) + pqCanonTSMax (authNIO n)) ≤
      min (pqCanonTUnif S b (authNIO n)) (pqCanonTSplit S b (b.q_ro + b.q_roRoot) (authNIO n)) ∧
    80 * (pqCanonHB w (authNIO n) + pqCanonTSMax (authNIO n)) ≤
      min (pqCanonTUnif S b (authNIO n)) (pqCanonTSplit S b (b.q_ro + b.q_roRoot) (authNIO n)) ∧
    canonSpace S b b.q_ro (keyIndNIO n) < 2 ^ w ∧
    canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n) < 2 ^ w ∧
    NatWidthAt w (pqCanonHm S b b.q_ro (keyIndNIO n) n) (pqCanonTSMax (keyIndNIO n)) ∧
    NatWidthAt w (pqCanonHm S b (b.q_ro + b.q_roRoot) (authNIO n) n) (pqCanonTSMax (authNIO n)) ∧
    pqCanon1Hp w (keyIndNIO n) (canonKiGdhR S b w (by decide)).init.cost
      (canonKiGdhR S b w (by decide)).finish.cost
      (canonKeyIndNatFuels b n (canonKeyIndSplitNums S b)).gdhXF
      8120 (keyIndKindCounts b 0) n 280 100 240050000
      (canonKeyIndSplitNums S b).gdh (2 ^ 16) (2 ^ 30) ≤
      pqCanonHm S b b.q_ro (keyIndNIO n) n ∧
    pqCanon2Hp w (keyIndNIO n) (canonKiShcrHR2 S b w (by decide)).init.cost
      (canonKiShcrHR2 S b w (by decide)).chDone.cost (canonKiShcrHR2 S b w (by decide)).resume.cost
      (canonKiShcrHR2 S b w (by decide)).finish.cost
      (canonKeyIndNatFuels b n (canonKeyIndSplitNums S b)).shcrXF
      8120 (keyIndKindCounts b 0) n 280 100 240050000
      (canonKeyIndSplitNums S b).shcr (2 ^ 16) (2 ^ 30) ≤
      pqCanonHm S b b.q_ro (keyIndNIO n) n ∧
    pqCanon1Hp w (authNIO n) (canonAuSigR S b w (by decide)).init.cost
      (canonAuSigR S b w (by decide)).finish.cost
      (canonAuthNatFuels b n (canonAuthSplitNums S b)).sigXF
      10850 (authKindCounts b 0) n 280 100 6800050000
      (canonAuthSplitNums S b).sig (2 ^ 16) (2 ^ 30) ≤
      pqCanonHm S b (b.q_ro + b.q_roRoot) (authNIO n) n ∧
    pqCanon1Hp w (authNIO n) (canonAuGdhR S b w (by decide)).init.cost
      (canonAuGdhR S b w (by decide)).finish.cost
      (canonAuthNatFuels b n (canonAuthSplitNums S b)).gdhXF
      10850 (authKindCounts b 0) n 280 100 6800050000
      (canonAuthSplitNums S b).gdh (2 ^ 16) (2 ^ 30) ≤
      pqCanonHm S b (b.q_ro + b.q_roRoot) (authNIO n) n ∧
    pqCanon1Hp w (authNIO n) (canonAuCkR S b w (by decide)).init.cost
      (canonAuCkR S b w (by decide)).finish.cost
      (canonAuthNatFuels b n (canonAuthSplitNums S b)).ckXF
      10850 (authKindCounts b 0) n 280 100 6800050000
      (canonAuthSplitNums S b).ck (2 ^ 16) (2 ^ 30) ≤
      pqCanonHm S b (b.q_ro + b.q_roRoot) (authNIO n) n ∧
    pqCanon1Hp w (authNIO n) (canonAuMkR S b w (by decide)).init.cost
      (canonAuMkR S b w (by decide)).finish.cost
      (canonAuthNatFuels b n (canonAuthSplitNums S b)).mkXF
      10850 (authKindCounts b 0) n 280 100 6800050000
      (canonAuthSplitNums S b).msgk (2 ^ 16) (2 ^ 30) ≤
      pqCanonHm S b (b.q_ro + b.q_roRoot) (authNIO n) n ∧
    pqCanon1Hp w (authNIO n) (canonAuHmR S b w (by decide)).init.cost
      (canonAuHmR S b w (by decide)).finish.cost
      (canonAuthNatFuels b n (canonAuthSplitNums S b)).intXF
      10850 (authKindCounts b 0) n 280 100 6800050000
      (canonAuthSplitNums S b).int (2 ^ 16) (2 ^ 30) ≤
      pqCanonHm S b (b.q_ro + b.q_roRoot) (authNIO n) n := by
  dsimp only
  have hcB : stepCostBudgetRAM pqCanonWitnessSetup pqCanonWitnessBudgetB ≤ 2 ^ 80 := by decide
  have hrtLe : ∀ nIO : ℕ, nIO ≤ 2 ^ 131 →
      pqxdhRAMTime pqCanonWitnessSetup pqCanonWitnessBudgetB nIO ≤ 2 ^ 173 := by
    intro nIO hnIO
    unfold pqxdhRAMTime ramTime MainSecurity.RAMBound.ramTimeK MainSecurity.RAMBound.ramQueryIOK
      MainSecurity.RAMBound.ramTime0
    have hq : pqCanonWitnessBudgetB.q_total = 2 ^ 30 := rfl
    rw [hq]
    omega
  have hwOf : ∀ q_off nIO : ℕ, nIO ≤ 2 ^ 131 →
      RAMWidthOK 192 (2 * pqxdhRAMTimeMin pqCanonWitnessSetup pqCanonWitnessBudgetB q_off nIO)
        nIO := by
    intro q_off nIO hnIO
    unfold RAMWidthOK
    have hm : pqxdhRAMTimeMin pqCanonWitnessSetup pqCanonWitnessBudgetB q_off nIO ≤ 2 ^ 173 :=
      le_trans (Nat.min_le_left _ _) (hrtLe nIO hnIO)
    have hlt : (2 * pqxdhRAMTimeMin pqCanonWitnessSetup pqCanonWitnessBudgetB q_off nIO + nIO + 1)
        * (192 + 1) < 2 ^ 191 := by omega
    have hlog := Nat.log_lt_of_lt_pow (b := 2) (by omega) hlt
    omega
  have hnKI : keyIndNIO (2 ^ 130) ≤ 2 ^ 131 := by unfold keyIndNIO; norm_num
  have hnAU : authNIO (2 ^ 130) ≤ 2 ^ 131 := by unfold authNIO; norm_num
  have hwKI := hwOf pqCanonWitnessBudgetB.q_ro (keyIndNIO (2 ^ 130)) hnKI
  have hwAU := hwOf (pqCanonWitnessBudgetB.q_ro + pqCanonWitnessBudgetB.q_roRoot)
    (authNIO (2 ^ 130)) hnAU
  have hq192 : pqCanonWitnessBudgetB.q_total ≤ 2 ^ 192 := by norm_num [pqCanonWitnessBudgetB]
  have hc0KI : 2 ^ 16 ≤ keyIndKindCounts pqCanonWitnessBudgetB 0 := by decide
  have hc1KI : 2 ^ 30 ≤ keyIndKindCounts pqCanonWitnessBudgetB 1 := by decide
  have hc0AU : 2 ^ 16 ≤ authKindCounts pqCanonWitnessBudgetB 0 := by decide
  have hc1AU : 2 ^ 30 ≤ authKindCounts pqCanonWitnessBudgetB 1 := by decide
  refine ⟨⟨by decide, by decide⟩, pqCanonWitnessSetup_fits32, hwKI, hwAU,
    pqCanon_overhead_slack_4x _ _ (by decide),
    pqCanon_overhead_slack_80x_q16 _ _ (by decide) (by decide) (by decide),
    canonSpace_lt_two_pow_w_of_ramWidthOK hwKI,
    canonSpace_lt_two_pow_w_of_ramWidthOK hwAU,
    pqCanonHm_natWidthAt_of_ramWidthOK (by decide) le_rfl hwKI,
    pqCanonHm_natWidthAt_of_ramWidthOK (by decide) le_rfl hwAU,
    canonKiGdh_hp_le_hm _ _ (by decide) hq192 hc0KI hc1KI,
    canonKiShcrH_hp_le_hm _ _ (by decide) hq192 hc0KI hc1KI,
    canonAuSig_hp_le_hm _ _ (by decide) hq192 hc0AU hc1AU,
    canonAuGdh_hp_le_hm _ _ (by decide) hq192 hc0AU hc1AU,
    canonAuCk_hp_le_hm _ _ (by decide) hq192 hc0AU hc1AU,
    canonAuMk_hp_le_hm _ _ (by decide) hq192 hc0AU hc1AU,
    canonAuHm_hp_le_hm _ _ (by decide) hq192 hc0AU hc1AU⟩

end RegimeWitnesses

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt
