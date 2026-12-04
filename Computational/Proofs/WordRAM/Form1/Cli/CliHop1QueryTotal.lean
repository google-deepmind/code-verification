/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Linker -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Touched -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CanonQueries -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Auto.StaticCaps -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.AutoV3.DetBControl -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.AutoV3.TotalPhase -- proof-setup: allow-public-import
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles
import Computational.Proofs.WordRAM.Compile.CodeSizeCompile
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.Codec
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompGen
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.Compose
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.ExprCompileOn
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.MacroExtDet
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav
import Computational.Proofs.WordRAM.Compile.MacroWord.OpIface
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Compile.MacroWord.SerComb
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.PhaseSim
import Computational.Proofs.WordRAM.Compile.Prims
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Compile.QueryGN
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.SpecG
import Computational.Proofs.WordRAM.Compile.Templates.Branch
import Computational.Proofs.WordRAM.Compile.Templates.Common
import Computational.Proofs.WordRAM.Compile.Templates.Comp
import Computational.Proofs.WordRAM.Compile.Templates.Scalar
import Computational.Proofs.WordRAM.Compile.Touched.Basic
import Computational.Proofs.WordRAM.Compile.Touched.ExprComp
import Computational.Proofs.WordRAM.Compile.Touched.MacroWord
import Computational.Proofs.WordRAM.Compile.Touched.Native
import Computational.Proofs.WordRAM.Compile.Touched.Queries
import Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt
import Computational.Proofs.WordRAM.Compile.Transducer
import Computational.Proofs.WordRAM.DslWordCodecProofs
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySerCanon
import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.WireBij
import Computational.Proofs.WordRAM.Form1.CompositionCodecsLawful
import Computational.Proofs.WordRAM.Form1.GenOKCAt
import Computational.Proofs.WordRAM.Form1.PhaseFromSpec
import Computational.Proofs.WordRAM.Form1.PhaseOKHalts
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge
import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly
import Computational.Proofs.WordRAM.Form1.RestrictSupport
import Computational.Proofs.WordRAM.Native.Bits
import Computational.Proofs.WordRAM.Native.BitsRd
import Computational.Proofs.WordRAM.Native.BitsRdAux
import Computational.Proofs.WordRAM.Native.BitsRdBase
import Computational.Proofs.WordRAM.Native.BitsWrAux
import Computational.Proofs.WordRAM.Native.Code
import Computational.Proofs.WordRAM.Native.Des
import Computational.Proofs.WordRAM.Native.DesComb
import Computational.Proofs.WordRAM.Native.DesCost
import Computational.Proofs.WordRAM.Native.DesFOKN
import Computational.Proofs.WordRAM.Native.DesI
import Computational.Proofs.WordRAM.Native.DesTag
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.LeafSpec
import Computational.Proofs.WordRAM.Native.PqAnsBridge
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.PqPhaseLaySer
import Computational.Proofs.WordRAM.Native.PqQuerySer
import Computational.Proofs.WordRAM.Native.SerI
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLay
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.RamLib.Instr
import Computational.Proofs.WordRAM.RamLib.Run
import Computational.Proofs.WordRAM.RamLib.Spec
import Computational.Proofs.WordRAM.Session.WireTransport

/-!
# Total Clamped Query Codec & `RAMPhaseHaltsAt` Closure for `cliAdapterHop1PureSat` (`CliHop1QueryTotal`, A2)

Untrusted, proofs only (`Computational/Proofs/`). Supplies the total (non-aborting under
`ShortAnsAt (MPrimGA ℓ X25519Pt + BhGA S ℓ) ansW`) 7-tag query compiler codec
`cliHop1QueryCodeTotal` and `SimpleComp` phase-halting bridge for `CliHop1Compile`:

1. **Tight `.ki` slope deserializer (`keyIndResp_desFOKNT_slope`) & clamping deserializers
   (`ctlClampDesCode`, `rrClampDesCode`) (§1):**
   * Uses `DesSlope.ndes_slope_cost` (`NoListLay (keyIndRespLay ℓ X25519Pt) = true`) so `.ki`'s
     additive `XQ` constant is `< 20,000,000 ≪ 60,000,000`.
   * Clamps `.ctl` `Option ℕ` answers with `|encode y| > 2 * w + 3` (`¬ ValFitsW w`) and `.dl`/`.ij`
     `Option (RecvResult (Plain ℓ))` answers with `¬ rrFitsW w` deterministically to `none`
     (`regX := 0`) instead of halting mid-phase, while keeping `zeroLenGuardBlk` (`QFree`) at the
     exact `bhAnsBudgetTight` caps (`2 ^ 17` and `capS = 18 * ℓ + 2 ^ 26`).
2. **Clamped native `query` combinator (`queryPrimAll_stk_clamped`) (§2):**
   *Simultaneously* proves `PrimOKCHT P`, `PrimCanonC P Q qBufOK`, and `TotalPrimOKC P` (non-`none`
   totality + `RightQueriesWithin _ 1` on `simulateQ (implWhere P)` under `S_ans` alone, while
   preserving `CompOKGAt` on `A`).
3. **Assembled `cliHop1QueryCodeTotal` & `CliHop1QueryCodecSpec` + `Hop1AnsPredSpec` +
   `Hop1QueryXQSpec` + `QueryCodeOKOnHT` + `QueryCodeCanonOn` (§3).**
4. **`SimpleComp` total compilation (`simpleComp_totalGenOKCF`) & `DesSerOKG` → `RAMPhaseHaltsAt`
   bridge (`desSerOKG_totalComp_halts_queries`) (§4).**
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec RAMBinOp RAMCfg RAMCond RAMInstr RAMMacros
  RAMProgram RAMSnapshot RAMStep RAMWordWindow ShortAnsAt ansBudgetSum packBits ramInstrPreCost
  ramLoad ramRunPhase ramStep ramStepWithin unpackWords wordsFor writeWords)
open _root_.SignalPqxdh (KeyIndResponse Setup)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.RFC7748 (X25519Pt)
open _root_.CryptoGames.SM (RecvResult)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.Abstract (BhGA MPrimGA mprimAnsBudget)
open CryptoVerification.E2E.RAM (SessG)
open _root_.ReductionDsl (AtomicPureOp B BV512 Comp E2ESessionTag Env Expr Iface Ops PlainT Sig Ty
  Var atomicPureOps atomicSig e2eSessionTargetIface keyIndRdec keyIndRT recvResultDec recvResultT)
open Computational.Proofs.WordRAM.Compile.CanonQueries (PrimCanonC QueryCodeCanonOn WireQDom
  runCanonWhere_det_seq runCanonWhere_out)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles (PrimW sp_storeSlot_regX)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP smallP_append)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open Computational.Proofs.WordRAM.Compile.Codec (DesFPost)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn QueryCodeOKOn)
open Computational.Proofs.WordRAM.Compile.CompGen (PrimOKC codePrim eq_of_mem_gsupp_ret)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode compilePhase phaseProg)
open Computational.Proofs.WordRAM.Compile.CompileSim (DesSerOKG PhaseOKG)
open Computational.Proofs.WordRAM.Compile.Compose (FramePre.mono_head)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode Gen blockAt_cast codeCaseOpt
  codeCaseSum codeIte codeLet compileExpr exprExtra exprLen exprReq)
open Computational.Proofs.WordRAM.Compile.ExprCompileOn (ExtOKOn compileExpr_okOn)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (CompMapCfmCode QueryCode QueryR QueryW
  SampCode asmExtCodeC concreteCompMapCfmCode concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW FrameDiscipline Repr Slots
  ValFitsW ansGuard exprFitsW guardRun gsupp numRegs regFp regHp wireEval wireEvalA wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB DetB.queries QFree QFree.append
  QFree.cons det_ite_false det_ite_true det_of det_seq det_straight noQ_of_block)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono navCode_length_le rC rD rI rN
  rONE rR rSB rT rWR rX rZ set_regs)
open Computational.Proofs.WordRAM.Compile.MacroWord.OpIface (qfree_iteC qfree_lit)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (DetB.len_eq iteC iteC_parts sEnc)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerComb (blockAt_app)
open Computational.Proofs.WordRAM.Compile.Phase (regC regOut regSt regT regX)
open Computational.Proofs.WordRAM.Compile.PhaseSim (haltOut haltSnap ramLoad_pc
  support_simulateQ_subset)
open Computational.Proofs.WordRAM.Compile.Prims (Safe SafeAll exec execs loadSlot storeSlot
  straight_spec)
open Computational.Proofs.WordRAM.Compile.QueryG (TailPost TailPre aEnc envHead envHead_cons
  framePre_head mem_gsupp_query qEnc qSeg4_exec qSeg4_safe queryCfg_regs_ne queryCfg_regs_outLen
  regD regQ runIn_none_of_block unpackWords_writeWords_take)
open Computational.Proofs.WordRAM.Compile.QueryGN (DesFOKN DesFPreN qSeg3N qSeg3N_exec qSeg3N_safe)
open Computational.Proofs.WordRAM.Compile.Spec (ExprOK FramePre compFitsW)
open Computational.Proofs.WordRAM.Compile.SpecG (AnsBits CompOKG CompOKGAt CompOKG_ret_of JSpec
  WordsAt guardRun_obind guardRun_pure map_fst_obind obind_map obind_pure_comp)
open Computational.Proofs.WordRAM.Compile.Templates.Branch (caseOptArm caseSumArm iteHead
  iteHead_length payloadCopy payloadCopy_length sumHead sumHead_length)
open Computational.Proofs.WordRAM.Compile.Templates.Common (block_mono)
open Computational.Proofs.WordRAM.Compile.Templates.Comp (CompOKG_bind_of CompOKG_caseOpt_of
  CompOKG_caseSum_of CompOKG_ite_of armBindModel bindModel caseGenModel caseOptModel caseSumModel
  fits_bind iteModel)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (copyFin copyFin_length r2 r3)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (BlockTouched InstrTouchedBelow
  InstrsTouchedBelow TouchedBelow)
open Computational.Proofs.WordRAM.Compile.Touched.MacroWord (DetBT DetBT.of_detB_blockTouched
  DetBT.toBlockTouched DetBT.toDetB detBT_ite_false detBT_ite_true detBT_param detBT_point
  detBT_seq detBT_straight)
open Computational.Proofs.WordRAM.Compile.Touched.Native (DesFOKNT ndes_desFOKNT
  rdBit_instrsTouchedBelow_rC rdNat_blockTouched)
open Computational.Proofs.WordRAM.Compile.Touched.Queries (mem_supportWhere_query_inr
  queryCfg_touchedBelow)
open Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt (BlockExitsHaltTouchedWhere
  BlockHaltTouchedWhere PrimOKCHT PrimOKCHT.of_primOKC QueryCodeOKOnHT
  blockExitsHaltTouchedWhere_of_det blockExitsHaltTouchedWhere_seq mem_supportWhere_obind
  runInOrHaltK runInOrHalt_out runInOrHalt_step runInOrHalt_sub simple_blockExitsHaltTouchedWhere)
open Computational.Proofs.WordRAM.Compile.Transducer (blockSpec_supp obind_map_det)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length packBits_length_le
  packBits_spec)
open Computational.Proofs.WordRAM.Form1.AutoV3.DetBControl (detBT_ite_bool_const
  detBT_rdNat_len_check layConstAll laySlopeAll ndesSlopeAllTD ndesSlopeAllTD_mono
  ndes_slopeAll_cost qfree_rdNat self_le_ndesSlopeAllTD sp_rdNat tagConstAll tagSlopeAll)
open Computational.Proofs.WordRAM.Form1.AutoV3.TotalPhase (TotalCompOKG TotalGenOKCF
  TotalPrimOKC desSerOKG_totalGenOKCF_halts_wireIso queryPrimAll_stk_clamped
  simpleComp_totalGenOKCF)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst (CliHop1QueryCodecSpec hop1OnlyBhQBufOK)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Linker (hop1HonestW)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Touched (adapterCompileIfaceR adapterWireBijR
  adapterWireBijR_sigma_split adapterWireIsoR cliHop1AnsPred cliHop1AnsPred_of_hop1HonestW
  cliHop1ShortAns cliHop1ShortAns_of_wireShortAns cliSessIdxSer cliSessIdxSer_bits
  cliSessIdxSer_len_le cliSessIdxSer_t hop1ActiveTag hop1BhAnsEnc hop1PureOpOK hop1WireShortAns
  lawful_adapterTarget_domain optNat_valFitsW_iff_encode_le sp_cliSessIdxSer
  x25519Pt_encode_len_256 x25519Pt_ptWidth_eq)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (bhAnsBudgetTight)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (AGuardAtHT AGuardOKAt NSerS
  NSerST SerFSPost SerFSPre codeQueryNS codeQueryNS_length desFOKNT_drop_fits e2eSessChalPrefix
  e2eSessChalSer e2eSessChalSer_bits e2eSessChalSer_time_le e2eSessDom_tyFlat encode_nat_length
  fits_iff_encode_nat_le flatTimeConst_le_B keyIndChalSer keyIndChalSer_bits keyIndChalSer_t
  keyIndChalSer_time_le keyIndRespDesCode keyIndRespDesCode_length keyIndRespDesLen
  keyIndRespDesLen_le keyIndRespLay keyIndRespLay_frameMax_le keyIndRespLay_layEnc
  keyIndRespLay_layOK keyIndRespLay_layW keyIndRespLay_valFitsW layKB layK_sLay_le
  mem_eq_writeWords_self ndesStaticLenB ndesStaticLen_sLayK_le ndes_len_eq_static noTblConstB
  noTblLenB nsersProd nwSerCodeS nwSerCodeS_length nwSerCodeS_touched nwSer_serFSOK_of
  optBaseTailDesCode optBaseTailDesCode_length optBaseTailDesLen optBaseTailTD optBaseTailTD_mono
  optBaseTail_desFOKNT optRecvResult_layEnc optRecvResult_valFitsW primW_codeQueryNS ptWidth qSeg1S
  qSeg1S_exec qSeg1S_instrsTouchedBelow qSeg1S_length qSeg1S_safe queryPrimOKN_stk_HT queryTailN_at
  rrFitsW sLayKDesCode sLayKDesCode_length sLayKDesLen sLayK_desFOKNT sLayK_desFOKNT_of_fits
  sLayK_frameMax_le sidChalSer sidChalSer_bits sidChalSer_len_le sidChalSer_t sidChalSer_time_le
  sp_keyIndChalSer sp_ndes_all sp_nwCode sp_nwSerCodeS sp_optBaseTailDesCode sp_sidChalSer
  sp_zeroLenGuardBlk zeroLenGuardAtHT zeroLenGuardBlk
  zeroLenGuardBlk_length zeroLenGuardOKAt)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds (QueryLOn)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.WireBij (e2eSessionToQ)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (GenOKCF costAtS costAtS_le_cost
  eq_of_mem_gsupp_of_pureEval?)
open Computational.Proofs.WordRAM.Form1.PhaseFromSpec (haltCfg ramRunPhase_sim_eq)
open Computational.Proofs.WordRAM.Form1.PhaseOKHalts (mem_support_sim_map_some
  none_mem_support_sim_map phase3_sim_halts)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (RightQueriesWithin
  ramPhaseHaltsAt_wireIso ramRunPhase_where_queries_le rightQueriesWithin_bind
  rightQueriesWithin_map_iff rightQueriesWithin_query_inl rightQueriesWithin_query_inr
  touched_card_le_of_lt)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge (supportAnsAt_eq_supportWhere)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (RAMPhaseHaltsAt)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (implWhere mem_supportWhere_bind specWhere
  supportWhere supportWhere_eq_support_simulateQ supportWhere_pure)
open Computational.Proofs.WordRAM.Native.Bits (bitsAt_append bitsAt_of_packBits_append)
open Computational.Proofs.WordRAM.Native.BitsRd (rdNatOK)
open Computational.Proofs.WordRAM.Native.BitsRdAux (rdBit_data rdBit_safe)
open Computational.Proofs.WordRAM.Native.BitsRdBase (wordsFor_le_self)
open Computational.Proofs.WordRAM.Native.BitsWrAux (wordsAt_writeWords)
open Computational.Proofs.WordRAM.Native.Code (BitsAt loopC maxCode rdBit rdNat rdNatBody
  rdNat_length)
open Computational.Proofs.WordRAM.Native.Des (LayW TagW ndes ntag)
open Computational.Proofs.WordRAM.Native.DesComb (ndesOpt ndesOptAlloc ndesOptTime ndesProd ndesSum
  ndesSumAlloc ndesSumTime)
open Computational.Proofs.WordRAM.Native.DesCost (layK ndesTD ndesTD_mono ndes_cost)
open Computational.Proofs.WordRAM.Native.DesFOKN (bitsAt_norm div_le_wordsFor nwCode)
open Computational.Proofs.WordRAM.Native.DesI (ndesBase ndesBool ndesFix ndesNat ndesUnit)
open Computational.Proofs.WordRAM.Native.DesTag (ndesTag ntagCons ntagConsAlloc ntagConsTime ntagOne)
open Computational.Proofs.WordRAM.Native.Layout (Lay TagLay layEnc tagPay)
open Computational.Proofs.WordRAM.Native.LeafSpec (RdPre rdNatT)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (keep_regFp nwRegs_regC_regQ regX_ne_regHp)
open Computational.Proofs.WordRAM.Native.PqQuerySer (sp_iteC sp_rdBit)
open Computational.Proofs.WordRAM.Native.SerI (NSerI SerKeepN nserNat nserPrefixed)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl)
open Computational.Proofs.WordRAM.Native.SessLay (sLay sLay_layEnc)
open Computational.Proofs.WordRAM.Native.SessQuerySer (flatSer flatSer_time_le flatTimeConst
  lawful_wireBij_domCodec regQ_ge13 sEnc_eq_aEnc)
open Computational.Proofs.WordRAM.RamLib.Instr (condHolds goto goto_data goto_pc queryCfg queryIn
  queryOK ramStep_query)
open Computational.Proofs.WordRAM.RamLib.Run (InR obind obind_pure_some runIn)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt BlockAt.left BlockAt.right BlockAt.singleton
  BlockSpec BlockSpec.seq blockAt_append)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso)

/-! ## §1. Tight `.ki` Slope Deserializer & Clamping Deserializers (`ctlClampDesCode`, `rrClampDesCode`) -/

section ClampedDeserializers

private theorem self_le_ndesTD_local {S₀ : Sig} {t : Ty S₀} (L : Lay t) (w m : ℕ) :
    m ≤ ndesTD L w m := by
  unfold ndesTD
  have h1 : 1 * (m + 1) ≤ (layK L + 1) * (m + 1) :=
    Nat.mul_le_mul_right (m + 1) (Nat.succ_pos _)
  omega

/-- Tight slope `DesFOKNT` for `keyIndRespDesCode` (`ndesSlopeAllTD` instead of `ndesTD`). -/
theorem keyIndResp_desFOKNT_slope {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hw4 : 4 ≤ w)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : ℕ) (hc : BlockAt p o (keyIndRespDesCode ℓ w Pt hw4 o)) :
    DesFOKNT (spec := spec) w M (Computational.Proofs.WordRAM.Native.PqLay.aEnc ℓ Pt) p o
      (keyIndRespDesLen ℓ w Pt hw4) hb regC regQ regT regX (· = regFp) keyIndRT
      (ndesSlopeAllTD (keyIndRespLay ℓ Pt) w)
      (fun bs v => bs = BitCodec.encode (keyIndRdec v)) := by
  have hw0 : 0 < w := by omega
  refine desFOKNT_drop_fits (self_le_ndesSlopeAllTD _ w) ?_
  exact ndes_desFOKNT (keyIndRespLay ℓ Pt) (keyIndRespLay_layW ℓ w Pt hw4) hw0 M p o hb
    regC regQ regT regX (· = regFp) (ndesSlopeAllTD (keyIndRespLay ℓ Pt) w) _
    nwRegs_regC_regQ regX_ne_regHp keep_regFp
    (fun bs v ⟨hbs, hf⟩ => by
      have hle : bs = layEnc (Computational.Proofs.WordRAM.Native.PqLay.aEnc ℓ Pt)
          (keyIndRespLay ℓ Pt) v :=
        hbs.trans (keyIndRespLay_layEnc ℓ Pt v).symm
      have hsl := ndes_slopeAll_cost (Computational.Proofs.WordRAM.Native.PqLay.aEnc ℓ Pt)
        hw0 (keyIndRespLay ℓ Pt) (keyIndRespLay_layW ℓ w Pt hw4) v
      rw [← hle] at hsl
      exact ⟨hle, keyIndRespLay_layOK ℓ Pt v,
        keyIndRespLay_valFitsW ℓ w Pt v (by rw [keyIndRespLay_layEnc ℓ Pt v, ← hbs]; exact hf),
        by unfold ndesSlopeAllTD; nlinarith [hsl]⟩)
    hc

/-- Clamping function on `.ctl` `Option ℕ` answers: maps out-of-range `y` (`|encode y| > 2 * w + 3`,
i.e. `¬ ValFitsW w _ (.opt .nat) y`) to `none`. -/
@[expose] def clampOptNat (w : ℕ) (y : Option ℕ) : Option ℕ :=
  if (BitCodec.encode y).length ≤ 2 * w + 3 then y else none

theorem clampOptNat_eq_self {w : ℕ} {y : Option ℕ}
    (h : (BitCodec.encode y).length ≤ 2 * w + 3) :
    clampOptNat w y = y := by
  simp [clampOptNat, h]

theorem clampOptNat_encode_le (w : ℕ) (y : Option ℕ) :
    (BitCodec.encode (clampOptNat w y)).length ≤ 2 * w + 3 := by
  unfold clampOptNat
  split_ifs with h
  · exact h
  · change ([false] : List Bool).length ≤ 2 * w + 3
    simp

/-- Clamping native deserializer for `.ctl` (`Option ℕ`): compares `regT` (`|bs|`) against
`2 * w + 3` in scratch `rD`; runs `sLayKDesCode` when `|bs| ≤ 2 * w + 3`, and sets `regX := 0`
(`none`) when `2 * w + 3 < |bs|`. -/
@[expose] def ctlClampDesCode (ℓ w : ℕ) (hw0 : 0 < w) (o : ℕ) : List (RAMInstr numRegs) :=
  [.const rD (2 * w + 3)] ++
    iteC (.lt rD regT) (o + 1)
      (sLayKDesCode ℓ (ptWidth X25519Pt) w X25519Pt hw0 (.opt .nat) (adm_noTbl _ rfl))
      (fun _ => [.const regX 0])

@[expose] def ctlClampDesLen (ℓ w : ℕ) (hw0 : 0 < w) : ℕ :=
  1 + (sLayKDesLen ℓ (ptWidth X25519Pt) w X25519Pt hw0 (.opt .nat) (adm_noTbl _ rfl) + 2 + 1)

@[expose] def ctlClampTD (ℓ w m : ℕ) : ℕ :=
  6 + ndesTD (sLay ℓ X25519Pt (.opt .nat) (adm_noTbl _ rfl)) w (min m (2 * w + 3)) + m + 2 * w + 4

theorem ctlClampDesCode_length (ℓ w : ℕ) (hw0 : 0 < w) (o : ℕ) :
    (ctlClampDesCode ℓ w hw0 o).length = ctlClampDesLen ℓ w hw0 := by
  simp [ctlClampDesCode, ctlClampDesLen, iteC, sLayKDesCode_length]; omega

theorem ctlClampTD_mono (ℓ w : ℕ) : Monotone (ctlClampTD ℓ w) := by
  intro a b hab
  unfold ctlClampTD
  have hm : min a (2 * w + 3) ≤ min b (2 * w + 3) := min_le_min hab le_rfl
  have hd := ndesTD_mono (sLay ℓ X25519Pt (.opt .nat) (adm_noTbl _ rfl)) w hm
  omega

theorem sp_ctlClampDesCode {ℓ w N : ℕ} (hw0 : 0 < w) (h512 : 512 ≤ N)
    (hw2 : 2 * w + 3 ≤ N) (h8ℓ : 8 * ℓ ≤ N) (off : ℕ)
    (hoff : off + ctlClampDesLen ℓ w hw0 ≤ N) :
    (ctlClampDesCode ℓ w hw0 off).length = ctlClampDesLen ℓ w hw0 ∧
      SmallP N (ctlClampDesCode ℓ w hw0 off) := by
  refine ⟨ctlClampDesCode_length ℓ w hw0 off, ?_⟩
  unfold ctlClampDesLen at hoff
  have hkPt : ptWidth X25519Pt ≤ N := by rw [x25519Pt_ptWidth_eq]; omega
  have hwN : w ≤ N := by omega
  unfold ctlClampDesCode
  rw [smallP_append]
  refine ⟨by simp [SmallP, SmallF, hw2], ?_⟩
  refine sp_iteC
    (lE := sLayKDesLen ℓ (ptWidth X25519Pt) w X25519Pt hw0 (.opt .nat) (adm_noTbl _ rfl))
    (lT := 1)
    (sLayKDesCode_length ℓ (ptWidth X25519Pt) w X25519Pt hw0 (.opt .nat) (adm_noTbl _ rfl) _)
    rfl (by omega) ?_ (by simp [SmallP, SmallF])
  unfold sLayKDesLen at hoff
  exact sp_nwCode _ regC regQ regX _ (by omega) hwN (by omega)
    (sp_ndes_all (Computational.Proofs.WordRAM.Native.PqLay.aEnc ℓ X25519Pt) hw0 _ _ _
      (le_trans (sLayK_frameMax_le ℓ (ptWidth X25519Pt) X25519Pt (.opt .nat) (adm_noTbl _ rfl))
        (max_le h512 (max_le hkPt h8ℓ)))
      (by omega))

theorem ctlClamp_qfree (ℓ w : ℕ) (hw0 : 0 < w) (o : ℕ) :
    QFree (ctlClampDesCode ℓ w hw0 o) := by
  unfold ctlClampDesCode
  refine (qfree_lit rfl).append (qfree_iteC _ _ _ _ (fun o' => ?_) (fun _ => qfree_lit rfl))
  unfold sLayKDesCode nwCode
  exact ((Computational.Proofs.WordRAM.Native.DesFOKN.qfree_nwP w regC regQ).append
    ((ndes _ _ _ _ _).qfree _)).append (qfree_lit rfl)

/-- **`ctlClampDesCode` meets `DesFOKNT` unconditionally on all `Option ℕ` bitstrings!** -/
theorem ctlClamp_desFOKNT {ℓ w : ℕ} (hw0 : 0 < w)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : ℕ) (hc : BlockAt p o (ctlClampDesCode ℓ w hw0 o)) :
    DesFOKNT (spec := spec) w M (Computational.Proofs.WordRAM.Native.PqLay.aEnc ℓ X25519Pt) p o
      (ctlClampDesLen ℓ w hw0) hb regC regQ regT regX (· = regFp) (.opt .nat)
      (ctlClampTD ℓ w)
      (fun bs v => ∃ y : Option ℕ, bs = BitCodec.encode y ∧ v = clampOptNat w y) := by
  have hPt : ∀ pt : X25519Pt, (BitCodec.encode pt).length = ptWidth X25519Pt :=
    fun pt => (x25519Pt_encode_len_256 pt).trans x25519Pt_ptWidth_eq.symm
  obtain ⟨hb0, hbIte⟩ := blockAt_app (b₁ := [.const rD (2 * w + 3)]) hc rfl
  obtain ⟨hbr, hj, hbE, hbT⟩ := iteC_parts (p := p) hbIte
  have hlE := sLayKDesCode_length ℓ (ptWidth X25519Pt) w X25519Pt hw0 (.opt .nat) (adm_noTbl _ rfl)
    (o + 1 + 1)
  simp only [List.length_singleton] at hbr hj hbE hbT
  rw [hlE] at hbr hj hbT
  have hNQ := noQ_of_block hc (ctlClamp_qfree ℓ w hw0 o)
  rw [ctlClampDesCode_length] at hNQ
  suffices hBT : ∀ pre bs v,
      (∃ y : Option ℕ, bs = BitCodec.encode y ∧ v = clampOptNat w y) →
      ∃ g, DetBT (spec := spec) w M p o (ctlClampDesLen ℓ w hw0)
        (DesFPreN w hb regC regQ regT (ctlClampTD ℓ w bs.length) pre bs) g
        (fun c c' =>
          Repr w (Computational.Proofs.WordRAM.Native.PqLay.aEnc ℓ X25519Pt) hb
            (c'.data.regs regHp) c'.data.mem (.opt .nat) v (c'.data.regs regX) ∧
          c.data.regs regHp ≤ c'.data.regs regHp ∧
          c'.data.regs regHp ≤ c.data.regs regHp + ctlClampTD ℓ w bs.length ∧
          (∀ a, a < c.data.regs regHp → c'.data.mem a = c.data.mem a) ∧
          c'.data.regs regFp = c.data.regs regFp)
        (ctlClampTD ℓ w bs.length)
        (fun c => c.data.regs regHp + ctlClampTD ℓ w bs.length) by
    refine ⟨fun pre bs v hIn => ?_, fun pre bs v hIn => ?_⟩
    · obtain ⟨g, hg⟩ := hBT pre bs v hIn
      have hgD := hg.toDetB
      refine ⟨g, hgD.mono (fun _ h => h) ?_ le_rfl⟩
      rintro c c' ⟨hpc, hpre⟩ ⟨hpc', rfl, hp1, hp2, hp3, hp4, hp5⟩
      exact ⟨hpc', hp1, hp2, hp3, hp4, DetB.queries hgD hNQ hpc hpre, fun i hi => hi ▸ hp5⟩
    · obtain ⟨_, hg⟩ := hBT pre bs v hIn
      exact hg.toBlockTouched
  intro pre bs v ⟨y, hbs, hv⟩
  subst hbs; subst hv
  set bsY := BitCodec.encode y
  let tD0 := ctlClampTD ℓ w bsY.length
  let lE := sLayKDesLen ℓ (ptWidth X25519Pt) w X25519Pt hw0 (.opt .nat) (adm_noTbl _ rfl)
  refine detBT_point _ _ _ (fun c0 _ hpre0 => ?_)
  obtain ⟨hoff, hinL, hW, hin, hb0', hbhp, hfit⟩ := hpre0
  set B₀ := c0.data.regs regHp + tD0
  have h2w3 : Fits w (2 * w + 3) := fits_mono hfit (by dsimp only [B₀, tD0, ctlClampTD]; omega)
  have hCst := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
    [.const rD (2 * w + 3)] o hb0 (Pre := fun c => c = c0) (B := fun _ => B₀)
    (fun c ec => by subst ec; simp [SafeAll, Safe, h2w3])
    (fun _ _ => by simp [InstrsTouchedBelow, InstrTouchedBelow])) (rfl : _ = 1)
  let c1 := execs [.const rD (2 * w + 3)] c0
  have hc1D : c1.data.regs rD = 2 * w + 3 := by simp +decide [c1, exec, set_regs]
  have hc1T : c1.data.regs regT = bsY.length := by
    change (exec (.const rD (2 * w + 3)) c0).data.regs regT = bsY.length
    simp +decide [exec, set_regs, hinL]
  have hc1M : c1.data.mem = c0.data.mem := rfl
  by_cases hle : bsY.length ≤ 2 * w + 3
  · -- Valid `.ctl` length: runs `sLayKDesCode`
    have hClamp : clampOptNat w y = y := clampOptNat_eq_self hle
    rw [hClamp]
    have hvf : ValFitsW w (Computational.Proofs.WordRAM.Native.PqLay.aEnc ℓ X25519Pt) (.opt .nat) y :=
      (optNat_valFitsW_iff_encode_le w y).2 hle
    have hlay : bsY = layEnc (Computational.Proofs.WordRAM.Native.PqLay.aEnc ℓ X25519Pt)
        (sLay ℓ X25519Pt (.opt .nat) (adm_noTbl _ rfl)) y := by
      have hl := sLay_layEnc (ℓ := ℓ) (Pt := X25519Pt) (.opt .nat) (adm_noTbl _ rfl) y
      cases y <;> exact hl.symm
    have hDes := sLayK_desFOKNT (spec := spec) hw0 hPt (.opt .nat) rfl M p (o + 1 + 1) hb hbE
    obtain ⟨gD, hDB⟩ := hDes.1 pre bsY y ⟨hlay, hvf⟩
    have hDTch := hDes.2 pre bsY y ⟨hlay, hvf⟩
    have hDBT0 := Computational.Proofs.WordRAM.Compile.Touched.MacroWord.DetBT.of_detB_blockTouched
      (det_of hDB) hDTch
    let tIn := ndesTD (sLay ℓ X25519Pt (.opt .nat) (adm_noTbl _ rfl)) w bsY.length
    have hMinEq : min bsY.length (2 * w + 3) = bsY.length := Nat.min_eq_left hle
    have htInLe : 6 + tIn ≤ tD0 := by
      dsimp only [tIn, tD0, ctlClampTD]; rw [hMinEq]; omega
    let d0 := goto c1 (o + 1 + 1)
    have hd0Pre : DesFPreN w hb regC regQ regT tIn pre bsY d0 :=
      ⟨by simp +decide [d0, c1, goto_data, exec, set_regs, hoff],
       by simp +decide [d0, c1, goto_data, exec, set_regs, hinL],
       by simpa +decide [d0, c1, goto_data, exec, set_regs] using hW,
       by simpa +decide [d0, c1, goto_data, exec, set_regs] using hin,
       hb0',
       by simpa +decide [d0, c1, goto_data, exec, set_regs] using hbhp,
       by simp +decide [d0, c1, goto_data, exec, set_regs]
          exact fits_mono hfit (by omega)⟩
    have hEB := hDBT0.mono (Pre' := fun d => d = d0)
      (Q' := fun _ c' =>
        Repr w (Computational.Proofs.WordRAM.Native.PqLay.aEnc ℓ X25519Pt) hb
          (c'.data.regs regHp) c'.data.mem (.opt .nat) y (c'.data.regs regX) ∧
        c0.data.regs regHp ≤ c'.data.regs regHp ∧
        c'.data.regs regHp ≤ c0.data.regs regHp + tD0 ∧
        (∀ a, a < c0.data.regs regHp → c'.data.mem a = c0.data.mem a) ∧
        c'.data.regs regFp = c0.data.regs regFp)
      (B' := fun _ => B₀)
      (fun d hd => hd ▸ hd0Pre)
      (fun d _ hd hpost => by
        subst d
        obtain ⟨hR, hle1, hle2, hmem, _, hkeep⟩ := hpost
        have hd0Hp : d0.data.regs regHp = c0.data.regs regHp := by
          simp +decide [d0, c1, goto_data, exec, set_regs]
        have hd0Fp : d0.data.regs regFp = c0.data.regs regFp := by
          simp +decide [d0, c1, goto_data, exec, set_regs]
        exact ⟨hR, by rw [← hd0Hp]; exact hle1, by rw [hd0Hp] at hle2; omega,
          fun a ha => hmem a (by rw [hd0Hp]; exact ha),
          (hkeep regFp rfl).trans hd0Fp⟩)
      (fun d _ hd => by
        subst hd
        have hd0Hp : d0.data.regs regHp = c0.data.regs regHp := by
          simp +decide [d0, c1, goto_data, exec, set_regs]
        dsimp only [B₀]; rw [hd0Hp]; omega)
      le_rfl
    have hIte := DetBT.len_eq (detBT_ite_false (.lt rD regT) (Pre := fun d => d = c1)
      (B := fun _ => B₀) hbr hj hEB
      (fun d _ hd => by subst hd; simp [condHolds, hc1D, hc1T]; omega)
      (fun d _ hd => by subst hd; rfl) (fun _ _ _ => le_rfl))
      (rfl : lE + 2 + 1 = lE + 2 + 1)
    have hAll := DetBT.len_eq (detBT_seq hCst hIte (fun _ _ ec _ => by subst ec; rfl)
      (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl))
      (rfl : 1 + (lE + 2 + 1) = ctlClampDesLen ℓ w hw0)
    exact ⟨_, hAll.mono (fun _ e => e)
      (fun c _ _ ⟨_, hpost⟩ ec => by
        subst c
        simpa [goto_data] using hpost)
      (fun _ _ _ => le_rfl)
      (by dsimp only [tIn, tD0, ctlClampTD]; rw [hMinEq]; simp only [List.length_cons, List.length_nil]; omega)⟩
  · -- Over-cap `.ctl` length: jumps to `[.const regX 0]` (`none`)
    have hClamp : clampOptNat w y = none := by dsimp only [bsY] at hle; simp [clampOptNat, hle]
    rw [hClamp]
    have h0F : Fits w 0 := Nat.two_pow_pos w
    let d0 := goto c1 (o + 1 + lE + 2)
    have hTB := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
      [.const regX 0] (o + 1 + lE + 2) hbT (Pre := fun d => d = d0) (B := fun _ => B₀)
      (fun _ _ => by simp [SafeAll, Safe, h0F])
      (fun _ _ => by simp [InstrsTouchedBelow, InstrTouchedBelow])) (rfl : _ = 1)
    have hIte := DetBT.len_eq (detBT_ite_true (.lt rD regT) (Pre := fun d => d = c1)
      (B := fun _ => B₀) hbr hj hTB
      (fun d _ hd => by subst d; simp [condHolds, hc1D, hc1T]; omega)
      (fun d _ hd => by subst d; rfl) (fun _ _ _ => le_rfl))
      (rfl : lE + 2 + 1 = lE + 2 + 1)
    have hAll := DetBT.len_eq (detBT_seq hCst hIte (fun _ _ ec _ => by subst ec; rfl)
      (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl))
      (rfl : 1 + (lE + 2 + 1) = ctlClampDesLen ℓ w hw0)
    refine ⟨_, hAll.mono (fun _ e => e) (fun c _ _ _ ec => ?_) (fun _ _ _ => le_rfl)
      (by dsimp only [tD0, ctlClampTD]; simp only [List.length_cons, List.length_nil]; omega)⟩
    subst c
    refine ⟨by simp +decide [goto_data, exec, set_regs, Compile.Interface.Repr],
      by simp +decide [goto_data, exec, set_regs],
      by simp +decide [goto_data, exec, set_regs],
      fun _ _ => rfl,
      by simp +decide [goto_data, exec, set_regs]⟩

open Classical in
/-- Clamping function on `.dl` / `.ij` `Option (recvResultT.denote)` answers: maps answers violating
`rrFitsW w` to `none`. -/
@[expose] noncomputable def clampOptRR {ℓ : ℕ} (w : ℕ)
    (y : (Ty.opt (recvResultT (ℓ := ℓ) (Pt := X25519Pt))).denote) :
    (Ty.opt (recvResultT (ℓ := ℓ) (Pt := X25519Pt))).denote :=
  if rrFitsW w (y.map (recvResultDec (ℓ := ℓ) (Pt := X25519Pt))) then y else none

theorem clampOptRR_eq_self {ℓ w : ℕ}
    {y : (Ty.opt (recvResultT (ℓ := ℓ) (Pt := X25519Pt))).denote}
    (h : rrFitsW w (y.map (recvResultDec (ℓ := ℓ) (Pt := X25519Pt)))) :
    clampOptRR w y = y := by
  simp [clampOptRR, h]

theorem clampOptRR_fits {ℓ w : ℕ}
    (y : (Ty.opt (recvResultT (ℓ := ℓ) (Pt := X25519Pt))).denote) :
    rrFitsW w ((clampOptRR w y).map (recvResultDec (ℓ := ℓ) (Pt := X25519Pt))) := by
  unfold clampOptRR
  split_ifs with h
  · exact h
  · trivial

theorem clampOptRR_encode_le {ℓ w capS : ℕ}
    {y : (Ty.opt (recvResultT (ℓ := ℓ) (Pt := X25519Pt))).denote}
    (h : (BitCodec.encode (y.map (recvResultDec (ℓ := ℓ) (Pt := X25519Pt)))).length ≤ capS) :
    (BitCodec.encode ((clampOptRR w y).map (recvResultDec (ℓ := ℓ) (Pt := X25519Pt)))).length ≤
      max 1 capS := by
  unfold clampOptRR
  split_ifs
  · exact h.trans (le_max_right 1 capS)
  · change ([false] : List Bool).length ≤ max 1 capS
    simp

@[expose] def rrInit0 (w : ℕ) : List (RAMInstr numRegs) :=
  [.copy regOut regC, .copy regSt regT, .const rWR w, .const rONE 1, .const rZ 0,
   .bin .div rX regQ rWR, .bin .add rC regC rX, .bin .mod rSB regQ rWR]

@[expose] def rrChkNat0 (o : ℕ) : List (RAMInstr numRegs) :=
  [.copy rR rSB] ++ rdNat (o + 1) ++
    [.bin .sub rD rSB rR, .bin .add rX rWR rWR, .bin .add rX rX rONE, .bin .add rX rX rONE]

@[expose] def rrInnerIte0 (o : ℕ) : List (RAMInstr numRegs) :=
  iteC (.lt rX rD) o (fun _ => [.const rN 1]) (fun _ => [.const rN 0])

@[expose] def rrAcceptedArm0 (o : ℕ) : List (RAMInstr numRegs) :=
  rrChkNat0 o ++
    iteC (.lt rX rD) (o + 53) (fun o2 => rrChkNat0 o2 ++ rrInnerIte0 (o2 + 53))
      (fun _ => [.const rN 0])

@[expose] def rrSomeArm0 (o : ℕ) : List (RAMInstr numRegs) :=
  rdBit rC rSB ++ iteC (.eq rT rZ) (o + 8) rrAcceptedArm0 (fun _ => [.const rN 1])

@[expose] def rrCheckBody0 (w o : ℕ) : List (RAMInstr numRegs) :=
  rrInit0 w ++ rdBit rC rSB ++
    iteC (.eq rT rZ) (o + 16) rrSomeArm0 (fun _ => [.const rN 1]) ++
    [.copy regC regOut, .copy regT regSt]

/-- Clamping native deserializer for `.dl` / `.ij` (`Option recvResultT`):
runs `rrCheckBody0 w o` (`145` instrs, setting `rN = 1` iff `rrFitsW w`, preserving `mem`, `regFp`,
`regHp`, `regC`, `regT`, `regQ`), then branches on `rN = 0`:
* `rN = 1` (`rrFitsW w` holds, `.eq rN rZ` is `false`): runs `sLayKDesCode` (`optRecvResult`);
* `rN = 0` (`¬ rrFitsW w`, `.eq rN rZ` is `true`): sets `regX := 0` (`none`). -/
@[expose] def rrClampDesCode (ℓ w : ℕ) (hw0 : 0 < w) (o : ℕ) : List (RAMInstr numRegs) :=
  rrCheckBody0 w o ++
    iteC (.eq rN rZ) (o + 145)
      (sLayKDesCode ℓ (ptWidth X25519Pt) w X25519Pt hw0 (.opt recvResultT) (adm_noTbl _ rfl))
      (fun _ => [.const regX 0])

@[expose] def rrClampDesLen (ℓ w : ℕ) (hw0 : 0 < w) : ℕ :=
  145 + (sLayKDesLen ℓ (ptWidth X25519Pt) w X25519Pt hw0 (.opt recvResultT) (adm_noTbl _ rfl) +
    2 + 1)

@[expose] def rrClampTD (ℓ w m : ℕ) : ℕ :=
  32 * m + 200 + ndesTD (sLay ℓ X25519Pt (.opt recvResultT) (adm_noTbl _ rfl)) w m + 3 * w

theorem rrClampTD_mono (ℓ w : ℕ) : Monotone (rrClampTD ℓ w) := by
  intro a b hab
  unfold rrClampTD
  have hd := ndesTD_mono (sLay ℓ X25519Pt (.opt recvResultT) (adm_noTbl _ rfl)) w hab
  omega

private theorem rrChkNat_len_local (o : ℕ) : (rrChkNat0 o).length = 53 := by
  simp [rrChkNat0, rdNat_length]

private theorem rrInnerIte_len_local (o : ℕ) : (rrInnerIte0 o).length = 4 := by
  simp [rrInnerIte0, iteC]

private theorem rrAcceptedArm_len_local (o : ℕ) : (rrAcceptedArm0 o).length = 113 := by
  simp [rrAcceptedArm0, iteC, rrChkNat_len_local, rrInnerIte_len_local]

private theorem rrSomeArm_len_local (o : ℕ) : (rrSomeArm0 o).length = 124 := by
  simp [rrSomeArm0, iteC, rdBit, rrAcceptedArm_len_local]

private theorem rrCheckBody_len_local (w o : ℕ) : (rrCheckBody0 w o).length = 145 := by
  simp [rrCheckBody0, rrInit0, rdBit, iteC, rrSomeArm_len_local]

theorem rrClampDesCode_length (ℓ w : ℕ) (hw0 : 0 < w) (o : ℕ) :
    (rrClampDesCode ℓ w hw0 o).length = rrClampDesLen ℓ w hw0 := by
  simp [rrClampDesCode, rrClampDesLen, rrCheckBody_len_local, iteC, sLayKDesCode_length]

theorem sp_rrClampDesCode {ℓ w N : ℕ} (hw0 : 0 < w) (h512 : 512 ≤ N)
    (hwN : w ≤ N) (h8ℓ : 8 * ℓ ≤ N) (off : ℕ)
    (hoff : off + rrClampDesLen ℓ w hw0 ≤ N) :
    (rrClampDesCode ℓ w hw0 off).length = rrClampDesLen ℓ w hw0 ∧
      SmallP N (rrClampDesCode ℓ w hw0 off) := by
  refine ⟨rrClampDesCode_length ℓ w hw0 off, ?_⟩
  unfold rrClampDesLen at hoff
  have hkPt : ptWidth X25519Pt ≤ N := by rw [x25519Pt_ptWidth_eq]; omega
  have h1 : 1 ≤ N := by omega
  have hChk : ∀ o', o' + 53 ≤ N → SmallP N (rrChkNat0 o') := fun o' ho' => by
    unfold rrChkNat0; simp only [smallP_append]
    exact ⟨⟨by simp [SmallP, SmallF], sp_rdNat (by omega)⟩,
      by simp [SmallP, SmallF]⟩
  have hIn : ∀ o', o' + 4 ≤ N → SmallP N (rrInnerIte0 o') := fun o' ho' =>
    sp_iteC (lE := 1) (lT := 1) rfl rfl ho'
      (by simp [SmallP, SmallF]; exact h1) (by simp [SmallP, SmallF])
  have hAcc : ∀ o', o' + 113 ≤ N → SmallP N (rrAcceptedArm0 o') := fun o' ho' => by
    unfold rrAcceptedArm0; rw [smallP_append]
    refine ⟨hChk o' (by omega), sp_iteC (lE := 57) (lT := 1)
      (by simp [rrChkNat_len_local, rrInnerIte_len_local]) rfl (by omega) ?_
      (by simp [SmallP, SmallF])⟩
    rw [smallP_append]; exact ⟨hChk _ (by omega), hIn _ (by omega)⟩
  have hSm : ∀ o', o' + 124 ≤ N → SmallP N (rrSomeArm0 o') := fun o' ho' => by
    unfold rrSomeArm0; rw [smallP_append]
    exact ⟨sp_rdBit N rC rSB,
      sp_iteC (lE := 113) (lT := 1) (rrAcceptedArm_len_local _) rfl (by omega)
        (hAcc _ (by omega)) (by simp [SmallP, SmallF]; exact h1)⟩
  unfold rrClampDesCode
  rw [smallP_append]
  refine ⟨?_, ?_⟩
  · unfold rrCheckBody0; simp only [smallP_append]
    refine ⟨⟨⟨by simp [rrInit0, SmallP, SmallF]; omega, sp_rdBit N rC rSB⟩, ?_⟩,
      by simp [SmallP, SmallF]⟩
    exact sp_iteC (lE := 124) (lT := 1) (rrSomeArm_len_local _) rfl (by omega)
      (hSm _ (by omega)) (by simp [SmallP, SmallF]; exact h1)
  · refine sp_iteC
      (lE := sLayKDesLen ℓ (ptWidth X25519Pt) w X25519Pt hw0 (.opt recvResultT) (adm_noTbl _ rfl))
      (lT := 1)
      (sLayKDesCode_length ℓ (ptWidth X25519Pt) w X25519Pt hw0 (.opt recvResultT)
        (adm_noTbl _ rfl) _)
      rfl (by omega) ?_ (by simp [SmallP, SmallF])
    unfold sLayKDesLen at hoff
    exact sp_nwCode _ regC regQ regX _ (by omega) hwN (by omega)
      (sp_ndes_all (Computational.Proofs.WordRAM.Native.PqLay.aEnc ℓ X25519Pt) hw0 _ _ _
        (le_trans (sLayK_frameMax_le ℓ (ptWidth X25519Pt) X25519Pt (.opt recvResultT)
          (adm_noTbl _ rfl)) (max_le h512 (max_le hkPt h8ℓ)))
        (by omega))

private theorem qfree_rrCheckBody_local (w o : ℕ) : QFree (rrCheckBody0 w o) := by
  have hqChk : ∀ o', QFree (rrChkNat0 o') := fun o' =>
    ((qfree_lit rfl).append (qfree_rdNat (o' + 1))).append (qfree_lit rfl)
  have hqIn : ∀ o', QFree (rrInnerIte0 o') := fun o' =>
    qfree_iteC _ _ _ _ (fun _ => qfree_lit rfl) (fun _ => qfree_lit rfl)
  have hqAcc : ∀ o', QFree (rrAcceptedArm0 o') := fun o' =>
    (hqChk o').append (qfree_iteC _ _ _ _
      (fun o2 => (hqChk o2).append (hqIn (o2 + 53))) (fun _ => qfree_lit rfl))
  have hqSm : ∀ o', QFree (rrSomeArm0 o') := fun o' =>
    (qfree_lit rfl).append (qfree_iteC _ _ _ _ hqAcc (fun _ => qfree_lit rfl))
  exact (((qfree_lit rfl).append (qfree_lit rfl)).append
    (qfree_iteC _ _ _ _ hqSm (fun _ => qfree_lit rfl))).append (qfree_lit rfl)

theorem rrClamp_qfree (ℓ w : ℕ) (hw0 : 0 < w) (o : ℕ) :
    QFree (rrClampDesCode ℓ w hw0 o) := by
  unfold rrClampDesCode
  refine (qfree_rrCheckBody_local w o).append
    (qfree_iteC _ _ _ _ (fun _ => ?_) (fun _ => qfree_lit rfl))
  unfold sLayKDesCode nwCode
  exact ((Computational.Proofs.WordRAM.Native.DesFOKN.qfree_nwP w regC regQ).append
    ((ndes _ _ _ _ _).qfree _)).append (qfree_lit rfl)

private theorem rrChkNat_detBT_local {w : ℕ} (hw4 : 4 ≤ w) {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (M : RAMMacros) (p : RAMProgram numRegs) (n : ℕ) (rest : List Bool) (o : ℕ)
    (hb : BlockAt p o (rrChkNat0 o)) :
    ∃ g, DetBT (spec := spec) w M p o 53
      (fun c => RdPre w (BitCodec.encode n ++ rest) c) g
      (fun c c' =>
        c'.data.regs rD = (BitCodec.encode n).length ∧
        c'.data.regs rX = 2 * w + 2 ∧
        c'.data.regs rSB = c.data.regs rSB + (BitCodec.encode n).length ∧
        c'.data.mem = c.data.mem ∧
        c'.data.regs rONE = 1 ∧ c'.data.regs rZ = 0 ∧ c'.data.regs rWR = w ∧
        c'.data.regs rC = c.data.regs rC ∧
        c'.data.regs regFp = c.data.regs regFp ∧ c'.data.regs regHp = c.data.regs regHp ∧
        c'.data.regs regOut = c.data.regs regOut ∧ c'.data.regs regSt = c.data.regs regSt ∧
        c'.data.regs regQ = c.data.regs regQ)
      (1 + rdNatT n + 4)
      (fun c => c.data.regs rC + (c.data.regs rSB + (BitCodec.encode n).length) / w + 1) :=
  detBT_rdNat_len_check hw4 M p n rest o hb

private theorem rrInnerIte_detBT_local {w : ℕ} (hw : 0 < w) {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (M : RAMMacros) (p : RAMProgram numRegs) (b : Bool) (o : ℕ)
    (hb : BlockAt p o (rrInnerIte0 o)) :
    ∃ g, DetBT (spec := spec) w M p o 4
      (fun c => decide (c.data.regs rX < c.data.regs rD) = !b) g
      (fun c c' =>
        c'.data.regs rN = (if b then 1 else 0) ∧
        c'.data.mem = c.data.mem ∧
        ∀ i, i ≠ rN → c'.data.regs i = c.data.regs i)
      3 (fun _ => 0) :=
  detBT_ite_bool_const hw M p (.lt rX rD) rN b o hb

open Classical in
/-- `DetBT` for `rrCheckBody0 w o` directly from `DesFPreN` (works for EVERY prefix `pre`, with zero
`Fits w pre.length` assumption because `pre.length / w ≤ wordsFor w (pre.length + bs.length)`). -/
private theorem rrCheckBody_detBT_desPre {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {Msg : Type} [BitCodec Msg] {w hb tD o : ℕ} (hw4 : 4 ≤ w)
    (M : RAMMacros) (p : RAMProgram numRegs)
    (pre : List Bool) (rr : Option (RecvResult Msg))
    (htD : 32 * (BitCodec.encode rr).length + 185 + 2 * w ≤ tD)
    (hbChk : BlockAt p o (rrCheckBody0 w o)) :
    let bs := BitCodec.encode rr
    ∃ gChk, DetBT (spec := spec) w M p o 145
      (DesFPreN w hb regC regQ regT tD pre bs) gChk
      (fun c c' =>
        c'.data.regs rN = (if decide (rrFitsW w rr) then 1 else 0) ∧
        c'.data.regs rZ = 0 ∧
        c'.data.mem = c.data.mem ∧
        c'.data.regs regFp = c.data.regs regFp ∧ c'.data.regs regHp = c.data.regs regHp ∧
        c'.data.regs regC = c.data.regs regC ∧ c'.data.regs regT = c.data.regs regT ∧
        c'.data.regs regQ = c.data.regs regQ)
      (32 * bs.length + 180)
      (fun c => c.data.regs regHp + tD) := by
  dsimp only
  have hw0 : 0 < w := by omega
  let bs := BitCodec.encode rr
  have htD_bs : 32 * bs.length + 185 + 2 * w ≤ tD := htD
  obtain ⟨hbPre, hbRestor⟩ := blockAt_app hbChk
    (by simp [rrInit0, rdBit, iteC, rrSomeArm_len_local] :
      (rrInit0 w ++ rdBit rC rSB ++
        iteC (.eq rT rZ) (o + 16) rrSomeArm0 (fun _ => [.const rN 1])).length = 143)
  obtain ⟨hbInitRd, hbOuter⟩ := blockAt_app hbPre
    (by rfl : (rrInit0 w ++ rdBit rC rSB).length = 16)
  obtain ⟨hbInit, hbRd1⟩ := blockAt_app hbInitRd (by rfl : (rrInit0 w).length = 8)
  obtain ⟨hbrOut, hjOut, hbSome, hbNone⟩ := iteC_parts (p := p) hbOuter
  simp only [rrSomeArm_len_local, List.length_singleton] at hbrOut hjOut hbNone
  refine detBT_point _ _ _ (fun c0 _ hpre0 => ?_)
  obtain ⟨hoff, hinL, hW, hin, _, _, hfit0⟩ := hpre0
  set B₀ := c0.data.regs regHp + tD with hB₀
  have hplen : (packBits w (pre ++ bs)).length = wordsFor w (pre.length + bs.length) := by
    rw [packBits_length hw0 (pre ++ bs), List.length_append]
  rw [hplen] at hin
  have hdiv1 := Nat.div_le_div_right (c := w) (Nat.le_add_right pre.length bs.length)
  have hdiv2 := div_le_wordsFor (w := w) (pre.length + bs.length)
  have hmodLt := Nat.mod_lt pre.length hw0
  have hbitsBs : BitsAt w c0.data.mem (c0.data.regs regC + pre.length / w) (pre.length % w) bs :=
    bitsAt_norm hw0 (bitsAt_of_packBits_append hw0 hW)
  have hInitSafe : SafeAll w (rrInit0 w) c0 := by
    have hwF : Fits w w := Nat.lt_two_pow_self
    have h1F : Fits w 1 := Nat.one_lt_two_pow (by omega)
    have h0F : Fits w 0 := Nat.two_pow_pos w
    have hdivF : Fits w (c0.data.regs regQ / w) :=
      fits_mono hfit0 (by rw [hoff]; omega)
    have haddF : Fits w (c0.data.regs regC + c0.data.regs regQ / w) :=
      fits_mono hfit0 (by rw [hoff]; omega)
    have hmodF : Fits w (c0.data.regs regQ % w) :=
      lt_trans (Nat.mod_lt _ hw0) Nat.lt_two_pow_self
    dsimp only [rrInit0, SafeAll, Safe, exec]
    refine ⟨trivial, trivial, hwF, h1F, h0F, ?_, ?_, ?_, trivial⟩
    · simp +decide [set_regs, RAMBinOp.eval, hdivF]
    · simp +decide [set_regs, RAMBinOp.eval, haddF]
    · simp +decide [set_regs, RAMBinOp.eval, hmodF]
  have hInitBT := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
    (rrInit0 w) o hbInit (Pre := fun c => c = c0) (B := fun _ => B₀)
    (fun c ec => ec ▸ hInitSafe)
    (fun _ _ => by simp [rrInit0, InstrsTouchedBelow, InstrTouchedBelow])) (rfl : _ = 8)
  let cI := execs (rrInit0 w) c0
  have hcIM : cI.data.mem = c0.data.mem := by simp +decide [cI, rrInit0, exec, set_regs]
  have hcIOut : cI.data.regs regOut = c0.data.regs regC := by
    simp +decide [cI, rrInit0, exec, set_regs]
  have hcISt : cI.data.regs regSt = c0.data.regs regT := by
    simp +decide [cI, rrInit0, exec, set_regs]
  have hcIW : cI.data.regs rWR = w := by simp +decide [cI, rrInit0, exec, set_regs]
  have hcI1 : cI.data.regs rONE = 1 := by simp +decide [cI, rrInit0, exec, set_regs]
  have hcIZ : cI.data.regs rZ = 0 := by simp +decide [cI, rrInit0, exec, set_regs]
  have hcIC : cI.data.regs rC = c0.data.regs regC + pre.length / w := by
    simp +decide [cI, rrInit0, exec, set_regs, RAMBinOp.eval, hoff]
  have hcISB : cI.data.regs rSB = pre.length % w := by
    simp +decide [cI, rrInit0, exec, set_regs, RAMBinOp.eval, hoff]
  have hcIFp : cI.data.regs regFp = c0.data.regs regFp := by
    simp +decide [cI, rrInit0, exec, set_regs]
  have hcIHp : cI.data.regs regHp = c0.data.regs regHp := by
    simp +decide [cI, rrInit0, exec, set_regs]
  have hcIQ : cI.data.regs regQ = c0.data.regs regQ := by
    simp +decide [cI, rrInit0, exec, set_regs]
  have hRd1BT := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
    (rdBit rC rSB) (o + 8) hbRd1 (Pre := fun c => c = cI) (B := fun _ => B₀)
    (fun c ec => by
      subst ec
      exact rdBit_safe cI hw0 hcI1 hcIW (by rw [hcIC, hcISB]; exact fits_mono hfit0 (by omega)))
    (fun c ec => by
      subst ec
      refine rdBit_instrsTouchedBelow_rC hcIW ?_
      rw [hcIC, hcISB, Nat.div_eq_of_lt hmodLt]; simp only [hB₀]; omega)) (rfl : _ = 8)
  let cR1 := execs (rdBit rC rSB) cI
  obtain ⟨mR1, hTR1, hSBR1, hRR1⟩ := rdBit_data cI hcI1 hcIW
  have hSeq1 := DetBT.len_eq (detBT_seq hInitBT hRd1BT (fun _ _ ec _ => by subst ec; rfl)
    (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)) (by rfl : 8 + 8 = 16)
  have hRestorBT : ∀ d0 : RAMCfg numRegs,
      DetBT (spec := spec) w M p (o + 143) 2 (fun c => c = d0)
        (execs [.copy regC regOut, .copy regT regSt]) (fun _ _ => True) 2 (fun _ => B₀) := fun d0 =>
    DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
      [.copy regC regOut, .copy regT regSt] _ hbRestor (Pre := fun c => c = d0) (B := fun _ => B₀)
      (fun _ _ => by simp [SafeAll, Safe])
      (fun _ _ => by simp [InstrsTouchedBelow, InstrTouchedBelow])) (rfl : _ = 2)
  have hRestorPost : ∀ (d : RAMCfg numRegs) (b : Bool),
      d.data.regs rN = (if b then 1 else 0) →
      d.data.regs rZ = 0 →
      d.data.mem = c0.data.mem →
      d.data.regs regFp = c0.data.regs regFp →
      d.data.regs regHp = c0.data.regs regHp →
      d.data.regs regOut = c0.data.regs regC →
      d.data.regs regSt = c0.data.regs regT →
      d.data.regs regQ = c0.data.regs regQ →
      let c' := execs [.copy regC regOut, .copy regT regSt] d
      c'.data.regs rN = (if b then 1 else 0) ∧
      c'.data.regs rZ = 0 ∧
      c'.data.mem = c0.data.mem ∧
      c'.data.regs regFp = c0.data.regs regFp ∧ c'.data.regs regHp = c0.data.regs regHp ∧
      c'.data.regs regC = c0.data.regs regC ∧ c'.data.regs regT = c0.data.regs regT ∧
      c'.data.regs regQ = c0.data.regs regQ := by
    intro d b hN hZ hM hFp hHp hOut hSt hQ
    refine ⟨by simpa +decide [exec, set_regs] using hN,
      by simpa +decide [exec, set_regs] using hZ,
      by simpa [exec] using hM,
      by simpa +decide [exec, set_regs] using hFp,
      by simpa +decide [exec, set_regs] using hHp,
      by simpa +decide [exec, set_regs] using hOut,
      by simpa +decide [exec, set_regs] using hSt,
      by simpa +decide [exec, set_regs] using hQ⟩
  have hConstN : ∀ (d : RAMCfg numRegs) (v : ℕ),
      (execs [.const rN v] d).data.regs rN = v ∧
      (execs [.const rN v] d).data.mem = d.data.mem ∧
      (∀ r, r ≠ rN → (execs [.const rN v] d).data.regs r = d.data.regs r) :=
    fun _ _ => ⟨by simp [exec, set_regs], rfl, fun _ hr => by simp [exec, set_regs, hr]⟩
  have hmR1 : cR1.data.mem = c0.data.mem := mR1.trans hcIM
  rcases hrr : rr with _ | msg
  · have hbs_eq : bs = [false] := by simp [bs, hrr]; rfl
    have hb0 := hbitsBs 0 (by rw [hbs_eq]; simp)
    simp only [Nat.add_zero, hbs_eq] at hb0
    have hTR1_0 : cR1.data.regs rT = 0 := by
      change (execs (rdBit rC rSB) cI).data.regs rT = 0
      rw [hTR1, hcIM, hcIC, hcISB, hb0]; rfl
    have hZR1 : cR1.data.regs rZ = 0 :=
      (hRR1 rZ (by decide) (by decide) (by decide)).trans hcIZ
    have h1F : Fits w 1 := Nat.one_lt_two_pow (by omega)
    have hNoneBT := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
      [.const rN 1] _ hbNone (Pre := fun _ => True) (B := fun _ => B₀)
      (fun _ _ => by simp [SafeAll, Safe, h1F])
      (fun _ _ => by simp [InstrsTouchedBelow, InstrTouchedBelow])) (rfl : _ = 1)
    have hIte := DetBT.len_eq (detBT_ite_true (.eq rT rZ) (Pre := fun c => c = cR1)
      (B := fun _ => B₀) hbrOut hjOut hNoneBT
      (fun c _ hc => by subst hc; simp [condHolds, hTR1_0, hZR1])
      (fun _ _ _ => trivial) (fun _ _ _ => le_rfl)) (by rfl : 124 + 2 + 1 = 127)
    let dAfter := execs [.const rN 1] (goto cR1 (o + 16 + 124 + 2))
    have hSeq2 := DetBT.len_eq (detBT_seq hSeq1 hIte (fun _ _ ec _ => by subst ec; rfl)
      (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)) (by rfl : 16 + 127 = 143)
    have hSeq3 := DetBT.len_eq (detBT_seq hSeq2 (hRestorBT dAfter)
      (fun _ _ ec _ => by subst ec; rfl) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl))
      (by rfl : 143 + 2 = 145)
    refine ⟨_, hSeq3.mono (fun _ h => h) (fun c _ _ _ ec => ?_) (fun _ _ _ => le_rfl)
      (by simp only [rrInit0, rdBit, List.length_cons, List.length_nil]; omega)⟩
    subst c
    obtain ⟨hdN, hdM0, hdKeep⟩ := hConstN (goto cR1 (o + 16 + 124 + 2)) 1
    have hdM : dAfter.data.mem = c0.data.mem := hdM0.trans hmR1
    have hdZ : dAfter.data.regs rZ = 0 := (hdKeep rZ (by decide)).trans hZR1
    have hdFp : dAfter.data.regs regFp = c0.data.regs regFp :=
      (hdKeep regFp (by decide)).trans
        ((hRR1 regFp (by decide) (by decide) (by decide)).trans hcIFp)
    have hdHp : dAfter.data.regs regHp = c0.data.regs regHp :=
      (hdKeep regHp (by decide)).trans
        ((hRR1 regHp (by decide) (by decide) (by decide)).trans hcIHp)
    have hdOut : dAfter.data.regs regOut = c0.data.regs regC :=
      (hdKeep regOut (by decide)).trans
        ((hRR1 regOut (by decide) (by decide) (by decide)).trans hcIOut)
    have hdSt : dAfter.data.regs regSt = c0.data.regs regT :=
      (hdKeep regSt (by decide)).trans
        ((hRR1 regSt (by decide) (by decide) (by decide)).trans hcISt)
    have hdQ : dAfter.data.regs regQ = c0.data.regs regQ :=
      (hdKeep regQ (by decide)).trans
        ((hRR1 regQ (by decide) (by decide) (by decide)).trans hcIQ)
    exact hRestorPost dAfter (decide (rrFitsW w (none : Option (RecvResult Msg))))
      (by rw [decide_eq_true (by trivial : rrFitsW w (none : Option (RecvResult Msg)))]; exact hdN)
      hdZ hdM hdFp hdHp hdOut hdSt hdQ
  · obtain ⟨hbRd2, hbMid⟩ := blockAt_app hbSome (by rfl : (rdBit rC rSB).length = 8)
    obtain ⟨hbrMid, hjMid, hbAcc, hbRej⟩ := iteC_parts (p := p) hbMid
    simp only [rrAcceptedArm_len_local, List.length_singleton] at hbrMid hjMid hbRej
    rcases msg with _ | ⟨t, i, m?⟩
    · have hbs_eq : bs = [true, false] := by
        simp [bs, hrr, BitCodec.encode]
      have hb0 := hbitsBs 0 (by rw [hbs_eq]; simp)
      have hb1 := hbitsBs 1 (by rw [hbs_eq]; simp)
      simp only [Nat.add_zero, hbs_eq] at hb0
      simp only [hbs_eq] at hb1
      have hTR1_1 : cR1.data.regs rT = 1 := by
        change (execs (rdBit rC rSB) cI).data.regs rT = 1
        rw [hTR1, hcIM, hcIC, hcISB, hb0]; simp
      have hZR1 : cR1.data.regs rZ = 0 :=
        (hRR1 rZ (by decide) (by decide) (by decide)).trans hcIZ
      have h1R1 : cR1.data.regs rONE = 1 :=
        (hRR1 rONE (by decide) (by decide) (by decide)).trans hcI1
      have hWR1 : cR1.data.regs rWR = w :=
        (hRR1 rWR (by decide) (by decide) (by decide)).trans hcIW
      have hCR1 : cR1.data.regs rC = c0.data.regs regC + pre.length / w :=
        (hRR1 rC (by decide) (by decide) (by decide)).trans hcIC
      have hSBR1' : cR1.data.regs rSB = pre.length % w + 1 := hSBR1.trans (by rw [hcISB])
      let cS0 := goto cR1 (o + 16 + 1)
      have hRd2BT := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
        (rdBit rC rSB) _ hbRd2 (Pre := fun c => c = cS0) (B := fun _ => B₀)
        (fun c ec => by
          subst ec
          exact rdBit_safe cS0 hw0 h1R1 hWR1
            (by change Fits w (cR1.data.regs rC + cR1.data.regs rSB + 1)
                rw [hCR1, hSBR1']; exact fits_mono hfit0 (by omega)))
        (fun c ec => by
          subst ec
          refine rdBit_instrsTouchedBelow_rC hWR1 ?_
          change cR1.data.regs rC + cR1.data.regs rSB / w < B₀
          rw [hCR1, hSBR1']
          have := Nat.div_le_self (pre.length % w + 1) w
          simp only [hB₀]; omega)) (rfl : _ = 8)
      let cR2 := execs (rdBit rC rSB) cS0
      obtain ⟨mR2, hTR2, _, hRR2⟩ := rdBit_data (w := w) cS0 h1R1 hWR1
      have hTR2_0 : cR2.data.regs rT = 0 := by
        change (execs (rdBit rC rSB) cS0).data.regs rT = 0
        rw [hTR2]; change (if (cR1.data.mem (cR1.data.regs rC + cR1.data.regs rSB / w)).testBit
          (cR1.data.regs rSB % w) then 1 else 0) = 0
        rw [mR1, hcIM, hCR1, hSBR1', hb1]; simp
      have hZR2 : cR2.data.regs rZ = 0 :=
        (hRR2 rZ (by decide) (by decide) (by decide)).trans hZR1
      have h1F : Fits w 1 := Nat.one_lt_two_pow (by omega)
      have hRejBT := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
        [.const rN 1] _ hbRej (Pre := fun _ => True) (B := fun _ => B₀)
        (fun _ _ => by simp [SafeAll, Safe, h1F])
        (fun _ _ => by simp [InstrsTouchedBelow, InstrTouchedBelow])) (rfl : _ = 1)
      have hMidIte := DetBT.len_eq (detBT_ite_true (.eq rT rZ) (Pre := fun c => c = cR2)
        (B := fun _ => B₀) hbrMid hjMid hRejBT
        (fun c _ hc => by subst hc; simp [condHolds, hTR2_0, hZR2])
        (fun _ _ _ => trivial) (fun _ _ _ => le_rfl)) (by rfl : 113 + 2 + 1 = 116)
      have hSomeBT := DetBT.len_eq (detBT_seq hRd2BT hMidIte (fun _ _ ec _ => by subst ec; rfl)
        (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)) (by rfl : 8 + 116 = 124)
      have hOuterIte := DetBT.len_eq (detBT_ite_false (.eq rT rZ) (Pre := fun c => c = cR1)
        (B := fun _ => B₀) hbrOut hjOut hSomeBT
        (fun c _ hc => by subst hc; simp [condHolds, hTR1_1, hZR1])
        (fun _ _ hc => by subst hc; rfl) (fun _ _ _ => le_rfl)) (by rfl : 124 + 2 + 1 = 127)
      let dAfter := goto (execs [.const rN 1] (goto cR2 (o + 16 + 1 + 8 + 113 + 2)))
        (o + 16 + (124 + 2 + 1))
      have hSeq2 := DetBT.len_eq (detBT_seq hSeq1 hOuterIte (fun _ _ ec _ => by subst ec; rfl)
        (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)) (by rfl : 16 + 127 = 143)
      have hSeq3 := DetBT.len_eq (detBT_seq hSeq2 (hRestorBT dAfter)
        (fun _ _ ec _ => by subst ec; rfl) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl))
        (by rfl : 143 + 2 = 145)
      refine ⟨_, hSeq3.mono (fun _ h => h) (fun c _ _ _ ec => ?_) (fun _ _ _ => le_rfl)
        (by simp only [rrInit0, rdBit, List.length_cons, List.length_nil]; omega)⟩
      subst c
      have hr2 : ∀ r, r ≠ rX → r ≠ rT → r ≠ rSB → cR2.data.regs r = cI.data.regs r :=
        fun r a b d => (hRR2 r a b d).trans (hRR1 r a b d)
      have hmR2 : cR2.data.mem = c0.data.mem := mR2.trans hmR1
      obtain ⟨hdN, hdM0, hdKeep⟩ := hConstN (goto cR2 (o + 16 + 1 + 8 + 113 + 2)) 1
      have hdM : dAfter.data.mem = c0.data.mem := hdM0.trans hmR2
      have hdZ : dAfter.data.regs rZ = 0 := (hdKeep rZ (by decide)).trans hZR2
      have hdFp : dAfter.data.regs regFp = c0.data.regs regFp :=
        (hdKeep regFp (by decide)).trans
          ((hr2 regFp (by decide) (by decide) (by decide)).trans hcIFp)
      have hdHp : dAfter.data.regs regHp = c0.data.regs regHp :=
        (hdKeep regHp (by decide)).trans
          ((hr2 regHp (by decide) (by decide) (by decide)).trans hcIHp)
      have hdOut : dAfter.data.regs regOut = c0.data.regs regC :=
        (hdKeep regOut (by decide)).trans
          ((hr2 regOut (by decide) (by decide) (by decide)).trans hcIOut)
      have hdSt : dAfter.data.regs regSt = c0.data.regs regT :=
        (hdKeep regSt (by decide)).trans
          ((hr2 regSt (by decide) (by decide) (by decide)).trans hcISt)
      have hdQ : dAfter.data.regs regQ = c0.data.regs regQ :=
        (hdKeep regQ (by decide)).trans
          ((hr2 regQ (by decide) (by decide) (by decide)).trans hcIQ)
      exact hRestorPost dAfter (decide (rrFitsW w (some (RecvResult.rejected : RecvResult Msg))))
        (by rw [decide_eq_true (by trivial : rrFitsW w (some (RecvResult.rejected : RecvResult Msg)))]
            exact hdN)
        hdZ hdM hdFp hdHp hdOut hdSt hdQ
    · have hbs_eq : bs = [true, true] ++ (BitCodec.encode t ++
          (BitCodec.encode i ++ BitCodec.encode m?)) := by
        simp [bs, hrr, BitCodec.encode]
      have hbs_full : bs.length =
          2 + (BitCodec.encode t).length + (BitCodec.encode i).length +
            (BitCodec.encode m?).length := by
        rw [hbs_eq]; simp [List.length_append]; omega
      have hb0 := hbitsBs 0 (by rw [hbs_eq]; simp)
      have hb1 := hbitsBs 1 (by rw [hbs_eq]; simp)
      simp only [Nat.add_zero, hbs_eq] at hb0
      simp only [hbs_eq] at hb1
      have hTR1_1 : cR1.data.regs rT = 1 := by
        change (execs (rdBit rC rSB) cI).data.regs rT = 1
        rw [hTR1, hcIM, hcIC, hcISB, hb0]; simp
      have hZR1 : cR1.data.regs rZ = 0 :=
        (hRR1 rZ (by decide) (by decide) (by decide)).trans hcIZ
      have h1R1 : cR1.data.regs rONE = 1 :=
        (hRR1 rONE (by decide) (by decide) (by decide)).trans hcI1
      have hWR1 : cR1.data.regs rWR = w :=
        (hRR1 rWR (by decide) (by decide) (by decide)).trans hcIW
      have hCR1 : cR1.data.regs rC = c0.data.regs regC + pre.length / w :=
        (hRR1 rC (by decide) (by decide) (by decide)).trans hcIC
      have hSBR1' : cR1.data.regs rSB = pre.length % w + 1 := hSBR1.trans (by rw [hcISB])
      let cS0 := goto cR1 (o + 16 + 1)
      have hRd2BT := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
        (rdBit rC rSB) _ hbRd2 (Pre := fun c => c = cS0) (B := fun _ => B₀)
        (fun c ec => by
          subst ec
          exact rdBit_safe cS0 hw0 h1R1 hWR1
            (by change Fits w (cR1.data.regs rC + cR1.data.regs rSB + 1)
                rw [hCR1, hSBR1']; exact fits_mono hfit0 (by omega)))
        (fun c ec => by
          subst ec
          refine rdBit_instrsTouchedBelow_rC hWR1 ?_
          change cR1.data.regs rC + cR1.data.regs rSB / w < B₀
          rw [hCR1, hSBR1']
          have := Nat.div_le_self (pre.length % w + 1) w
          simp only [hB₀]; omega)) (rfl : _ = 8)
      let cR2 := execs (rdBit rC rSB) cS0
      obtain ⟨mR2, hTR2, hSBR2, hRR2⟩ := rdBit_data (w := w) cS0 h1R1 hWR1
      have hTR2_1 : cR2.data.regs rT = 1 := by
        change (execs (rdBit rC rSB) cS0).data.regs rT = 1
        rw [hTR2]; change (if (cR1.data.mem (cR1.data.regs rC + cR1.data.regs rSB / w)).testBit
          (cR1.data.regs rSB % w) then 1 else 0) = 1
        rw [mR1, hcIM, hCR1, hSBR1', hb1]; simp
      have hZR2 : cR2.data.regs rZ = 0 :=
        (hRR2 rZ (by decide) (by decide) (by decide)).trans hZR1
      have h1R2 : cR2.data.regs rONE = 1 :=
        (hRR2 rONE (by decide) (by decide) (by decide)).trans h1R1
      have hWR2 : cR2.data.regs rWR = w :=
        (hRR2 rWR (by decide) (by decide) (by decide)).trans hWR1
      have hCR2 : cR2.data.regs rC = c0.data.regs regC + pre.length / w :=
        (hRR2 rC (by decide) (by decide) (by decide)).trans hCR1
      have hSBR2' : cR2.data.regs rSB = pre.length % w + 2 :=
        hSBR2.trans (by simp [cS0, goto_data, hSBR1'])
      have hbitsPay : BitsAt w c0.data.mem (c0.data.regs regC + pre.length / w)
          (pre.length % w + 2) (BitCodec.encode t ++ (BitCodec.encode i ++ BitCodec.encode m?)) := by
        have hbitsBs' := hbitsBs
        rw [hbs_eq] at hbitsBs'
        exact (bitsAt_append.1 hbitsBs').2
      obtain ⟨hbChkT, hbIteT⟩ := blockAt_app hbAcc (rrChkNat_len_local _)
      obtain ⟨hbrT, hjT, hbChkI_arm, hbBadT⟩ := iteC_parts (p := p) hbIteT
      have hChkI_len : (rrChkNat0 (o + 16 + 1 + 8 + 1 + 53 + 1) ++
          rrInnerIte0 (o + 16 + 1 + 8 + 1 + 53 + 1 + 53)).length = 57 := by
        simp [rrChkNat_len_local, rrInnerIte_len_local]
      simp only [hChkI_len, List.length_singleton] at hbrT hjT hbBadT
      obtain ⟨hbChkI, hbInI⟩ := blockAt_app hbChkI_arm (rrChkNat_len_local _)
      obtain ⟨gChkT, hChkT0⟩ := rrChkNat_detBT_local (spec := spec) hw4 M p t
        (BitCodec.encode i ++ BitCodec.encode m?) _ hbChkT
      let cA0 := goto cR2 (o + 16 + 1 + 8 + 1)
      have hPreT : RdPre w (BitCodec.encode t ++ (BitCodec.encode i ++ BitCodec.encode m?)) cA0 :=
        ⟨hw0, h1R2, hZR2, hWR2,
          by change BitsAt w cR2.data.mem (cR2.data.regs rC) (cR2.data.regs rSB) _
             rw [mR2]; change BitsAt w cR1.data.mem _ _ _
             rw [mR1, hcIM, hCR2, hSBR2']; exact hbitsPay,
          by change Fits w (cR2.data.regs rC + cR2.data.regs rSB + _)
             rw [hCR2, hSBR2']
             exact fits_mono hfit0
               (by rw [hbs_eq] at htD_bs; simp only [hB₀, List.length_append] at htD_bs ⊢; omega)⟩
      let QChk (n : ℕ) (c c' : RAMCfg numRegs) : Prop :=
        c'.data.regs rD = (BitCodec.encode n).length ∧
        c'.data.regs rX = 2 * w + 2 ∧
        c'.data.regs rSB = c.data.regs rSB + (BitCodec.encode n).length ∧
        c'.data.mem = c.data.mem ∧
        c'.data.regs rONE = 1 ∧ c'.data.regs rZ = 0 ∧ c'.data.regs rWR = w ∧
        c'.data.regs rC = c.data.regs rC ∧ c'.data.regs regFp = c.data.regs regFp ∧
        c'.data.regs regHp = c.data.regs regHp ∧ c'.data.regs regOut = c.data.regs regOut ∧
        c'.data.regs regSt = c.data.regs regSt ∧ c'.data.regs regQ = c.data.regs regQ
      have hChkTBT := hChkT0.mono (Pre' := fun c => c = cA0) (Q' := QChk t) (B' := fun _ => B₀)
        (fun c ec => ec ▸ hPreT)
        (fun _ _ _ h => h)
        (fun c _ ec => by
          subst ec
          change cR2.data.regs rC + (cR2.data.regs rSB + (BitCodec.encode t).length) / w + 1 ≤ B₀
          rw [hCR2, hSBR2']
          have := Nat.div_le_self (pre.length % w + 2 + (BitCodec.encode t).length) w
          simp only [hB₀]; omega)
        le_rfl
      have hr2Keep : ∀ r, r ≠ rX → r ≠ rT → r ≠ rSB → cR2.data.regs r = cI.data.regs r :=
        fun r a b d => (hRR2 r a b d).trans (hRR1 r a b d)
      by_cases htFit : Fits w t
      · obtain ⟨gChkI, hChkI0⟩ := rrChkNat_detBT_local (spec := spec) hw4 M p i
          (BitCodec.encode m?) _ hbChkI
        obtain ⟨gInI, hInIBT0⟩ := rrInnerIte_detBT_local (spec := spec) hw0 M p
          (decide (Fits w i)) _ hbInI
        have hInIBT := hInIBT0.mono (Pre' := fun c =>
            decide (c.data.regs rX < c.data.regs rD) = !decide (Fits w i))
          (Q' := fun c c' =>
            c'.data.regs rN = (if decide (Fits w i) then 1 else 0) ∧
            c'.data.mem = c.data.mem ∧
            ∀ r, r ≠ rN → c'.data.regs r = c.data.regs r)
          (B' := fun _ => B₀)
          (fun _ h => h) (fun _ _ _ h => h)
          (fun _ _ _ => Nat.zero_le B₀) le_rfl
        have hChkIBT := hChkI0.mono
          (Pre' := fun d => RdPre w (BitCodec.encode i ++ BitCodec.encode m?) d ∧
            d.data.regs rC = c0.data.regs regC + pre.length / w ∧
            d.data.regs rSB = pre.length % w + 2 + (BitCodec.encode t).length)
          (Q' := QChk i)
          (B' := fun _ => B₀)
          (fun _ h => h.1) (fun _ _ _ h => h)
          (fun d _ ⟨_, hdC, hdSB⟩ => by
            rw [hdC, hdSB]
            have := Nat.div_le_self
              (pre.length % w + 2 + (BitCodec.encode t).length + (BitCodec.encode i).length) w
            simp only [hB₀]; omega)
          le_rfl
        have hBothI := DetBT.len_eq (detBT_seq hChkIBT hInIBT
          (fun c _ _ hq => by
            rw [hq.1, hq.2.1]
            by_cases hiFit : Fits w i
            · have : (BitCodec.encode i).length ≤ 2 * w + 2 :=
                (fits_iff_encode_nat_le w i).1 hiFit
              simp [hiFit]; omega
            · have : ¬ (BitCodec.encode i).length ≤ 2 * w + 2 :=
                mt (fits_iff_encode_nat_le w i).2 hiFit
              simp [hiFit]; omega)
          (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)) (by rfl : 53 + 4 = 57)
        have hIteT := DetBT.len_eq (detBT_ite_false (.lt rX rD)
          (Pre := fun d => d.data.regs rD = (BitCodec.encode t).length ∧
            d.data.regs rX = 2 * w + 2 ∧
            RdPre w (BitCodec.encode i ++ BitCodec.encode m?) d ∧
            d.data.regs rC = c0.data.regs regC + pre.length / w ∧
            d.data.regs rSB = pre.length % w + 2 + (BitCodec.encode t).length)
          (B := fun _ => B₀) hbrT hjT hBothI
          (fun d _ ⟨hD, hX, _⟩ => by
            have htLe := (fits_iff_encode_nat_le w t).1 htFit
            simp [condHolds, hD, hX]; omega)
          (fun d _ ⟨_, _, hrd, hdC, hdSB⟩ =>
            ⟨⟨hrd.wpos, hrd.one, hrd.zero, hrd.wr, hrd.bits, hrd.fit⟩, hdC, hdSB⟩)
          (fun _ _ _ => le_rfl)) (by rfl : 57 + 2 + 1 = 60)
        have hAccBT := DetBT.len_eq (detBT_seq hChkTBT hIteT
          (fun c _ ec hq => by
            subst ec
            obtain ⟨hDT, hXT, hSBT, hMT, h1T, hZT, hWT, hCT, _⟩ := hq
            have hCT' : (gChkT cA0).data.regs rC = c0.data.regs regC + pre.length / w :=
              hCT.trans hCR2
            have hSBT' : (gChkT cA0).data.regs rSB =
                pre.length % w + 2 + (BitCodec.encode t).length :=
              hSBT.trans (by rw [show cA0.data.regs rSB = _ from hSBR2'])
            refine ⟨hDT, hXT, ⟨hw0, h1T, hZT, hWT, ?_, ?_⟩, hCT', hSBT'⟩
            · rw [hMT, hCT', hSBT']
              change BitsAt w cR2.data.mem _ _ _
              rw [mR2]; change BitsAt w cR1.data.mem _ _ _
              rw [mR1, hcIM]; exact (bitsAt_append.1 hbitsPay).2
            · rw [hCT', hSBT']
              exact fits_mono hfit0
                (by rw [hbs_eq] at htD_bs; simp only [hB₀, List.length_append] at htD_bs ⊢; omega))
          (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)) (by rfl : 53 + 60 = 113)
        have hMidIte := DetBT.len_eq (detBT_ite_false (.eq rT rZ) (Pre := fun c => c = cR2)
          (B := fun _ => B₀) hbrMid hjMid hAccBT
          (fun c _ hc => by subst hc; simp [condHolds, hTR2_1, hZR2])
          (fun c _ hc => by subst hc; rfl) (fun _ _ _ => le_rfl)) (by rfl : 113 + 2 + 1 = 116)
        have hSomeBT := DetBT.len_eq (detBT_seq hRd2BT hMidIte (fun _ _ ec _ => by subst ec; rfl)
          (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)) (by rfl : 8 + 116 = 124)
        have hOuterIte := DetBT.len_eq (detBT_ite_false (.eq rT rZ) (Pre := fun c => c = cR1)
          (B := fun _ => B₀) hbrOut hjOut hSomeBT
          (fun c _ hc => by subst hc; simp [condHolds, hTR1_1, hZR1])
          (fun _ _ hc => by subst hc; rfl) (fun _ _ _ => le_rfl)) (by rfl : 124 + 2 + 1 = 127)
        let dAfter := goto (goto (goto (gInI (gChkI (goto (gChkT cA0)
            (o + 16 + 1 + 8 + 1 + 53 + 1))))
            (o + 16 + 1 + 8 + 1 + 53 + (57 + 2 + 1)))
            (o + 16 + 1 + 8 + (113 + 2 + 1)))
            (o + 16 + (124 + 2 + 1))
        have hSeq2 := DetBT.len_eq (detBT_seq hSeq1 hOuterIte (fun _ _ ec _ => by subst ec; rfl)
          (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)) (by rfl : 16 + 127 = 143)
        have hSeq3 := DetBT.len_eq (detBT_seq hSeq2 (hRestorBT dAfter)
          (fun _ _ ec _ => by subst ec; rfl) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl))
          (by rfl : 143 + 2 = 145)
        refine ⟨_, hSeq3.mono (fun _ h => h) (fun c _ _ hqAll ec => ?_) (fun _ _ _ => le_rfl) (by
          have htT : rdNatT t ≤ 32 * (BitCodec.encode t).length + 7 := by
            unfold rdNatT; rw [encode_nat_length]; omega
          have hiT : rdNatT i ≤ 32 * (BitCodec.encode i).length + 7 := by
            unfold rdNatT; rw [encode_nat_length]; omega
          have henc_len : (BitCodec.encode (some (RecvResult.accepted t i m?))).length =
              2 + (BitCodec.encode t).length + (BitCodec.encode i).length +
                (BitCodec.encode m?).length := by rw [← hrr]; exact hbs_full
          simp only [rrInit0, rdBit, List.length_cons, List.length_nil]
          rw [henc_len]
          omega)⟩
        subst c
        have hqT := hqAll.1.2.2.1
        have hqI := hqAll.1.2.2.2.1
        have hqIn := hqAll.1.2.2.2.2
        obtain ⟨_, _, _, hMT, _, hZT, _, _, hFpT, hHpT, hOutT, hStT, hQT⟩ := hqT
        obtain ⟨_, _, _, hMI, _, hZI, _, _, hFpI, hHpI, hOutI, hStI, hQI⟩ := hqI
        obtain ⟨hNI, hMIn, hRIn⟩ := hqIn
        have hrrDec : decide (rrFitsW w (some (RecvResult.accepted t i m?))) =
            decide (Fits w i) := by
          simp [rrFitsW, htFit]
        have hdAfterData : dAfter.data = (gInI (gChkI (goto (gChkT cA0)
            (o + 16 + 1 + 8 + 1 + 53 + 1)))).data := rfl
        have hdAfterN : dAfter.data.regs rN = (if decide (Fits w i) = true then 1 else 0) := by
          rw [hdAfterData]; exact hNI
        have hdAfterM : dAfter.data.mem = c0.data.mem := by
          rw [hdAfterData, hMIn, hMI, goto_data, hMT]
          change cR2.data.mem = _
          exact mR2.trans (by change cR1.data.mem = _; exact mR1.trans hcIM)
        have hdAfterReg : ∀ r, r ≠ rN →
            (gChkI (goto (gChkT cA0) (o + 16 + 1 + 8 + 1 + 53 + 1))).data.regs r =
              (gChkT cA0).data.regs r →
            (gChkT cA0).data.regs r = cA0.data.regs r →
            dAfter.data.regs r = cR2.data.regs r := fun r hr1 hr2 hr3 => by
          rw [hdAfterData, hRIn r hr1, hr2, hr3]; rfl
        have hdZ : dAfter.data.regs rZ = 0 := by rw [hdAfterData, hRIn rZ (by decide), hZI]
        have hdFp := (hdAfterReg regFp (by decide) hFpI hFpT).trans
          ((hr2Keep regFp (by decide) (by decide) (by decide)).trans hcIFp)
        have hdHp := (hdAfterReg regHp (by decide) hHpI hHpT).trans
          ((hr2Keep regHp (by decide) (by decide) (by decide)).trans hcIHp)
        have hdOut := (hdAfterReg regOut (by decide) hOutI hOutT).trans
          ((hr2Keep regOut (by decide) (by decide) (by decide)).trans hcIOut)
        have hdSt := (hdAfterReg regSt (by decide) hStI hStT).trans
          ((hr2Keep regSt (by decide) (by decide) (by decide)).trans hcISt)
        have hdQ := (hdAfterReg regQ (by decide) hQI hQT).trans
          ((hr2Keep regQ (by decide) (by decide) (by decide)).trans hcIQ)
        exact hRestorPost dAfter (decide (rrFitsW w (some (RecvResult.accepted t i m?))))
          (by rw [hrrDec]; exact hdAfterN)
          hdZ hdAfterM hdFp hdHp hdOut hdSt hdQ
      · have htGt : 2 * w + 2 < (BitCodec.encode t).length := by
          have := mt (fits_iff_encode_nat_le w t).2 htFit; omega
        have h0F : Fits w 0 := Nat.two_pow_pos w
        have hBadTBT := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
          [.const rN 0] _ hbBadT (Pre := fun _ => True) (B := fun _ => B₀)
          (fun _ _ => by simp [SafeAll, Safe, h0F])
          (fun _ _ => by simp [InstrsTouchedBelow, InstrTouchedBelow])) (rfl : _ = 1)
        have hIteT := DetBT.len_eq (detBT_ite_true (.lt rX rD)
          (Pre := fun d => d.data.regs rD = (BitCodec.encode t).length ∧
            d.data.regs rX = 2 * w + 2)
          (B := fun _ => B₀) hbrT hjT hBadTBT
          (fun d _ ⟨hD, hX⟩ => by simp [condHolds, hD, hX, htGt])
          (fun _ _ _ => trivial) (fun _ _ _ => le_rfl)) (by rfl : 57 + 2 + 1 = 60)
        have hAccBT := DetBT.len_eq (detBT_seq hChkTBT hIteT
          (fun c _ ec hq => by subst ec; exact ⟨hq.1, hq.2.1⟩)
          (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)) (by rfl : 53 + 60 = 113)
        have hMidIte := DetBT.len_eq (detBT_ite_false (.eq rT rZ) (Pre := fun c => c = cR2)
          (B := fun _ => B₀) hbrMid hjMid hAccBT
          (fun c _ hc => by subst hc; simp [condHolds, hTR2_1, hZR2])
          (fun c _ hc => by subst hc; rfl) (fun _ _ _ => le_rfl)) (by rfl : 113 + 2 + 1 = 116)
        have hSomeBT := DetBT.len_eq (detBT_seq hRd2BT hMidIte (fun _ _ ec _ => by subst ec; rfl)
          (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)) (by rfl : 8 + 116 = 124)
        have hOuterIte := DetBT.len_eq (detBT_ite_false (.eq rT rZ) (Pre := fun c => c = cR1)
          (B := fun _ => B₀) hbrOut hjOut hSomeBT
          (fun c _ hc => by subst hc; simp [condHolds, hTR1_1, hZR1])
          (fun _ _ hc => by subst hc; rfl) (fun _ _ _ => le_rfl)) (by rfl : 124 + 2 + 1 = 127)
        let dAfter := goto (goto (execs [.const rN 0]
            (goto (gChkT cA0) (o + 16 + 1 + 8 + 1 + 53 + 57 + 2)))
            (o + 16 + 1 + 8 + (113 + 2 + 1)))
            (o + 16 + (124 + 2 + 1))
        have hSeq2 := DetBT.len_eq (detBT_seq hSeq1 hOuterIte (fun _ _ ec _ => by subst ec; rfl)
          (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)) (by rfl : 16 + 127 = 143)
        have hSeq3 := DetBT.len_eq (detBT_seq hSeq2 (hRestorBT dAfter)
          (fun _ _ ec _ => by subst ec; rfl) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl))
          (by rfl : 143 + 2 = 145)
        refine ⟨_, hSeq3.mono (fun _ h => h) (fun c _ _ hqAll ec => ?_) (fun _ _ _ => le_rfl) (by
          have htT : rdNatT t ≤ 32 * (BitCodec.encode t).length + 7 := by
            unfold rdNatT; rw [encode_nat_length]; omega
          have henc_len : (BitCodec.encode (some (RecvResult.accepted t i m?))).length =
              2 + (BitCodec.encode t).length + (BitCodec.encode i).length +
                (BitCodec.encode m?).length := by rw [← hrr]; exact hbs_full
          simp only [rrInit0, rdBit, List.length_cons, List.length_nil]
          rw [henc_len]
          omega)⟩
        subst c
        have hqT := hqAll.1.2.2.1
        obtain ⟨_, _, _, hMT, _, hZT, _, _, hFpT, hHpT, hOutT, hStT, hQT⟩ := hqT
        have hrrDec : decide (rrFitsW w (some (RecvResult.accepted t i m?))) = false := by
          simp [rrFitsW, htFit]
        have hmR2 : cR2.data.mem = c0.data.mem := mR2.trans hmR1
        obtain ⟨hdAfterN, hdM0, hdKeep⟩ :=
          hConstN (goto (gChkT cA0) (o + 16 + 1 + 8 + 1 + 53 + 57 + 2)) 0
        have hdAfterM : dAfter.data.mem = c0.data.mem := hdM0.trans (hMT.trans hmR2)
        have hdZ : dAfter.data.regs rZ = 0 := (hdKeep rZ (by decide)).trans hZT
        have hdFp : dAfter.data.regs regFp = c0.data.regs regFp :=
          (hdKeep regFp (by decide)).trans
            (hFpT.trans ((hr2Keep regFp (by decide) (by decide) (by decide)).trans hcIFp))
        have hdHp : dAfter.data.regs regHp = c0.data.regs regHp :=
          (hdKeep regHp (by decide)).trans
            (hHpT.trans ((hr2Keep regHp (by decide) (by decide) (by decide)).trans hcIHp))
        have hdOut : dAfter.data.regs regOut = c0.data.regs regC :=
          (hdKeep regOut (by decide)).trans
            (hOutT.trans ((hr2Keep regOut (by decide) (by decide) (by decide)).trans hcIOut))
        have hdSt : dAfter.data.regs regSt = c0.data.regs regT :=
          (hdKeep regSt (by decide)).trans
            (hStT.trans ((hr2Keep regSt (by decide) (by decide) (by decide)).trans hcISt))
        have hdQ : dAfter.data.regs regQ = c0.data.regs regQ :=
          (hdKeep regQ (by decide)).trans
            (hQT.trans ((hr2Keep regQ (by decide) (by decide) (by decide)).trans hcIQ))
        exact hRestorPost dAfter (decide (rrFitsW w (some (RecvResult.accepted t i m?))))
          (by rw [hrrDec]; exact hdAfterN)
          hdZ hdAfterM hdFp hdHp hdOut hdSt hdQ

open Classical in
/-- **`rrClampDesCode` meets `DesFOKNT` unconditionally on all `Option recvResultT` bitstrings!** -/
theorem rrClamp_desFOKNT {ℓ w : ℕ} (hw0 : 0 < w) (hw4 : 4 ≤ w)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : ℕ) (hc : BlockAt p o (rrClampDesCode ℓ w hw0 o)) :
    DesFOKNT (spec := spec) w M (Computational.Proofs.WordRAM.Native.PqLay.aEnc ℓ X25519Pt) p o
      (rrClampDesLen ℓ w hw0) hb regC regQ regT regX (· = regFp) (.opt recvResultT)
      (rrClampTD ℓ w)
      (fun bs v => ∃ y : (Ty.opt (recvResultT (ℓ := ℓ) (Pt := X25519Pt))).denote,
        bs = BitCodec.encode (y.map (recvResultDec (ℓ := ℓ) (Pt := X25519Pt))) ∧
        v = clampOptRR w y) := by
  have hPt : ∀ pt : X25519Pt, (BitCodec.encode pt).length = ptWidth X25519Pt :=
    fun pt => (x25519Pt_encode_len_256 pt).trans x25519Pt_ptWidth_eq.symm
  obtain ⟨hbChk, hbIte⟩ := blockAt_app hc (rrCheckBody_len_local w o)
  obtain ⟨hbr, hj, hbE, hbT⟩ := iteC_parts (p := p) hbIte
  have hlE := sLayKDesCode_length ℓ (ptWidth X25519Pt) w X25519Pt hw0 (.opt recvResultT)
    (adm_noTbl _ rfl) (o + 145 + 1)
  rw [hlE] at hbr hj hbT
  rw [List.length_singleton] at hj
  have hNQ := noQ_of_block hc (rrClamp_qfree ℓ w hw0 o)
  rw [rrClampDesCode_length] at hNQ
  suffices hBT : ∀ pre bs v,
      (∃ y : (Ty.opt (recvResultT (ℓ := ℓ) (Pt := X25519Pt))).denote,
        bs = BitCodec.encode (y.map (recvResultDec (ℓ := ℓ) (Pt := X25519Pt))) ∧
        v = clampOptRR w y) →
      ∃ g, DetBT (spec := spec) w M p o (rrClampDesLen ℓ w hw0)
        (DesFPreN w hb regC regQ regT (rrClampTD ℓ w bs.length) pre bs) g
        (fun c c' =>
          Repr w (Computational.Proofs.WordRAM.Native.PqLay.aEnc ℓ X25519Pt) hb
            (c'.data.regs regHp) c'.data.mem (.opt recvResultT) v (c'.data.regs regX) ∧
          c.data.regs regHp ≤ c'.data.regs regHp ∧
          c'.data.regs regHp ≤ c.data.regs regHp + rrClampTD ℓ w bs.length ∧
          (∀ a, a < c.data.regs regHp → c'.data.mem a = c.data.mem a) ∧
          c'.data.regs regFp = c.data.regs regFp)
        (rrClampTD ℓ w bs.length)
        (fun c => c.data.regs regHp + rrClampTD ℓ w bs.length) by
    refine ⟨fun pre bs v hIn => ?_, fun pre bs v hIn => ?_⟩
    · obtain ⟨g, hg⟩ := hBT pre bs v hIn
      have hgD := hg.toDetB
      refine ⟨g, hgD.mono (fun _ h => h) ?_ le_rfl⟩
      rintro c c' ⟨hpc, hpre⟩ ⟨hpc', rfl, hp1, hp2, hp3, hp4, hp5⟩
      exact ⟨hpc', hp1, hp2, hp3, hp4, DetB.queries hgD hNQ hpc hpre, fun i hi => hi ▸ hp5⟩
    · obtain ⟨_, hg⟩ := hBT pre bs v hIn
      exact hg.toBlockTouched
  intro pre bs v ⟨y, hbs, hv⟩
  subst hbs; subst hv
  let rr := y.map (recvResultDec (ℓ := ℓ) (Pt := X25519Pt))
  set bsY := BitCodec.encode rr
  let tD0 := rrClampTD ℓ w bsY.length
  let lE := sLayKDesLen ℓ (ptWidth X25519Pt) w X25519Pt hw0 (.opt recvResultT) (adm_noTbl _ rfl)
  obtain ⟨gChk, hChkBT⟩ := rrCheckBody_detBT_desPre (spec := spec) (hb := hb) (tD := tD0) hw4 M p
    pre rr (by dsimp only [tD0, rrClampTD, bsY, rr]; omega) hbChk
  refine detBT_point _ _ _ (fun c0 _ hpre0 => ?_)
  have ⟨hoff, hinL, hW, hin, hb0', hbhp, hfit⟩ := hpre0
  set B₀ := c0.data.regs regHp + tD0
  have hChkC0 := hChkBT.mono (Pre' := fun c => c = c0)
    (Q' := fun _ c' =>
      c'.data.regs rN = (if decide (rrFitsW w rr) then 1 else 0) ∧
      c'.data.regs rZ = 0 ∧
      c'.data.mem = c0.data.mem ∧
      c'.data.regs regFp = c0.data.regs regFp ∧ c'.data.regs regHp = c0.data.regs regHp ∧
      c'.data.regs regC = c0.data.regs regC ∧ c'.data.regs regT = c0.data.regs regT ∧
      c'.data.regs regQ = c0.data.regs regQ)
    (B' := fun _ => B₀)
    (fun c ec => ec ▸ hpre0) (fun c _ ec h => ec ▸ h) (fun c _ ec => by subst ec; rfl) le_rfl
  let c1 := gChk c0
  by_cases hrr : rrFitsW w rr
  · -- `rrFitsW w rr` holds: `rN = 1`, runs `sLayKDesCode`
    have hClamp : clampOptRR w y = y := clampOptRR_eq_self hrr
    rw [hClamp]
    have hvf : ValFitsW w (Computational.Proofs.WordRAM.Native.PqLay.aEnc ℓ X25519Pt)
        (.opt recvResultT) y :=
      optRecvResult_valFitsW y hrr
        (fits_mono hfit (le_trans
          (self_le_ndesTD_local (sLay ℓ X25519Pt (.opt recvResultT) (adm_noTbl _ rfl)) w
            (BitCodec.encode rr).length)
          (by dsimp only [B₀, tD0, rrClampTD, bsY]; omega)))
    have hlay : bsY = layEnc (Computational.Proofs.WordRAM.Native.PqLay.aEnc ℓ X25519Pt)
        (sLay ℓ X25519Pt (.opt recvResultT) (adm_noTbl _ rfl)) y :=
      (optRecvResult_layEnc ℓ X25519Pt y).symm
    have hDes := sLayK_desFOKNT (spec := spec) hw0 hPt (.opt recvResultT) rfl M p (o + 145 + 1)
      hb hbE
    obtain ⟨gD, hDB⟩ := hDes.1 pre bsY y ⟨hlay, hvf⟩
    have hDTch := hDes.2 pre bsY y ⟨hlay, hvf⟩
    have hDBT0 := Computational.Proofs.WordRAM.Compile.Touched.MacroWord.DetBT.of_detB_blockTouched
      (det_of hDB) hDTch
    let tIn := ndesTD (sLay ℓ X25519Pt (.opt recvResultT) (adm_noTbl _ rfl)) w bsY.length
    have hEB := hDBT0.mono
      (Pre' := fun d => d.data.mem = c0.data.mem ∧
        d.data.regs regFp = c0.data.regs regFp ∧ d.data.regs regHp = c0.data.regs regHp ∧
        d.data.regs regC = c0.data.regs regC ∧ d.data.regs regT = c0.data.regs regT ∧
        d.data.regs regQ = c0.data.regs regQ)
      (Q' := fun _ c' =>
        Repr w (Computational.Proofs.WordRAM.Native.PqLay.aEnc ℓ X25519Pt) hb
          (c'.data.regs regHp) c'.data.mem (.opt recvResultT) y (c'.data.regs regX) ∧
        c0.data.regs regHp ≤ c'.data.regs regHp ∧
        c'.data.regs regHp ≤ c0.data.regs regHp + tD0 ∧
        (∀ a, a < c0.data.regs regHp → c'.data.mem a = c0.data.mem a) ∧
        c'.data.regs regFp = c0.data.regs regFp)
      (B' := fun _ => B₀)
      (fun d ⟨hM, _, hHp, hC, hT, hQ⟩ =>
        ⟨hQ.trans hoff, hT.trans hinL, by rw [hM, hC]; exact hW,
         by rw [hC, hHp]; exact hin, hb0', by rw [hHp]; exact hbhp,
         by rw [hHp]; exact fits_mono hfit (by dsimp only [B₀, tIn, tD0, rrClampTD]; omega)⟩)
      (fun d _ ⟨hM, hFp, hHp, _, _, _⟩ ⟨hR, hle1, hle2, hmem, _, hkeep⟩ =>
        ⟨hR, by rw [← hHp]; exact hle1,
         by rw [hHp] at hle2
            have htInLe : tIn ≤ tD0 := by dsimp only [tIn, tD0, rrClampTD]; omega
            omega,
         fun a ha => (hmem a (by rw [hHp]; exact ha)).trans (congrFun hM a),
         (hkeep regFp rfl).trans hFp⟩)
      (fun d _ ⟨_, _, hHp, _, _, _⟩ => by rw [hHp]; dsimp only [B₀, tIn, tD0, rrClampTD]; omega)
      le_rfl
    have hIte := DetBT.len_eq (detBT_ite_false (.eq rN rZ)
      (Pre := fun d => d.data.regs rN = (if decide (rrFitsW w rr) then 1 else 0) ∧
        d.data.regs rZ = 0 ∧ d.data.mem = c0.data.mem ∧
        d.data.regs regFp = c0.data.regs regFp ∧ d.data.regs regHp = c0.data.regs regHp ∧
        d.data.regs regC = c0.data.regs regC ∧ d.data.regs regT = c0.data.regs regT ∧
        d.data.regs regQ = c0.data.regs regQ)
      (B := fun _ => B₀) hbr hj hEB
      (fun d _ ⟨hN, hZ, _⟩ => by simp [condHolds, hN, hZ, hrr])
      (fun d _ ⟨_, _, hrest⟩ => by simpa [goto_data] using hrest)
      (fun _ _ _ => le_rfl)) (rfl : lE + 2 + 1 = lE + 2 + 1)
    have hAll := DetBT.len_eq (detBT_seq hChkC0 hIte (fun _ _ _ hq => hq)
      (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl))
      (rfl : 145 + (lE + 2 + 1) = rrClampDesLen ℓ w hw0)
    exact ⟨_, hAll.mono (fun _ e => e)
      (fun c _ _ ⟨_, hpost⟩ ec => by subst c; simpa [goto_data] using hpost)
      (fun _ _ _ => le_rfl) (by dsimp only [tIn, tD0, rrClampTD, bsY]; omega)⟩
  · -- `¬ rrFitsW w rr`: `rN = 0`, sets `regX := 0` (`none`)
    have hClamp : clampOptRR w y = none := by simp [clampOptRR, rr, hrr]
    rw [hClamp]
    have h0F : Fits w 0 := Nat.two_pow_pos w
    have hTB := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
      [.const regX 0] (o + 145 + lE + 2) hbT
      (Pre := fun d => d.data.mem = c0.data.mem ∧
        d.data.regs regFp = c0.data.regs regFp ∧ d.data.regs regHp = c0.data.regs regHp)
      (B := fun _ => B₀)
      (fun _ _ => by simp [SafeAll, Safe, h0F])
      (fun _ _ => by simp [InstrsTouchedBelow, InstrTouchedBelow])) (rfl : _ = 1)
    have hIte := DetBT.len_eq (detBT_ite_true (.eq rN rZ)
      (Pre := fun d => d.data.regs rN = (if decide (rrFitsW w rr) then 1 else 0) ∧
        d.data.regs rZ = 0 ∧ d.data.mem = c0.data.mem ∧
        d.data.regs regFp = c0.data.regs regFp ∧ d.data.regs regHp = c0.data.regs regHp)
      (B := fun _ => B₀) hbr hj hTB
      (fun d _ ⟨hN, hZ, _⟩ => by simp [condHolds, hN, hZ, hrr])
      (fun d _ ⟨_, _, hM, hFp, hHp⟩ => ⟨hM, hFp, hHp⟩)
      (fun _ _ _ => le_rfl)) (rfl : lE + 2 + 1 = lE + 2 + 1)
    have hAll := DetBT.len_eq (detBT_seq hChkC0 hIte
      (fun _ _ _ ⟨hN, hZ, hM, hFp, hHp, _⟩ => ⟨hN, hZ, hM, hFp, hHp⟩)
      (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl))
      (rfl : 145 + (lE + 2 + 1) = rrClampDesLen ℓ w hw0)
    refine ⟨_, hAll.mono (fun _ e => e) (fun c _ _ ⟨⟨_, _, hM, hFp, hHp, _⟩, _⟩ ec => ?_)
      (fun _ _ _ => le_rfl)
      (by dsimp only [tD0, rrClampTD, bsY]; simp only [List.length_cons, List.length_nil]; omega)⟩
    subst c
    refine ⟨by simp +decide [goto_data, exec, set_regs, Compile.Interface.Repr],
      by simp +decide [goto_data, exec, set_regs, hHp],
      by simp +decide [goto_data, exec, set_regs, hHp],
      fun a _ => by simp [goto_data, exec, hM],
      by simp +decide [goto_data, exec, set_regs, hFp]⟩

end ClampedDeserializers

/-! ## §3. Total Clamped 7-Tag `cliHop1QueryCodeTotal` & `CliHop1QueryCodecSpec` -/

section TotalQueryCodec

/-- Total clamped 7-tag `QueryCode` on `adapterCompileIfaceR S ℓ w hw0` (`4 ≤ w`) at SM answer cap
`capS`. Every active tag uses `zeroLenGuardBlk` at the exact `bhAnsBudgetTight` cap (`2 ^ 17` on
`.ki`/`.ctl`, `capS` on `.tr`/`.ch`/`.dl`/`.ij`/`.cr`), `.ki` uses `ndesSlopeTD`, `.ctl` uses
`ctlClampDesCode`, and `.dl`/`.ij` use `rrClampDesCode`. -/
@[expose] noncomputable def cliHop1QueryCodeTotal (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w)
    (hw4 : 4 ≤ w) (capS : ℕ) :
    QueryCode (adapterCompileIfaceR S ℓ w hw0) where
  gQ g :=
    match g with
    | .inl (.inr (.inr .ki)) =>
        let S0 := NSerS.ofNSerI
          (keyIndChalSer (ℓ := ℓ) (Pt := X25519Pt) S w regQ_ge13 [true, false, false])
        codeQueryNS 0 (nwSerCodeS S0 regX) (zeroLenGuardBlk (2 ^ 17))
          (keyIndRespDesCode ℓ w X25519Pt hw4) (5 + S0.len + 5) 6
    | .inl (.inr (.inr .ctl)) =>
        let S0 := NSerS.ofNSerI
          (sidChalSer (ℓ := ℓ) (Pt := X25519Pt) S w regQ_ge13 [true, false, true] [])
        codeQueryNS 0 (nwSerCodeS S0 regX) (zeroLenGuardBlk (2 ^ 17))
          (ctlClampDesCode ℓ w hw0) (5 + S0.len + 5) 6
    | .inl (.inr (.inr .tr)) =>
        let S0 := cliSessIdxSer (ℓ := ℓ) (Pt := X25519Pt) w .tr
        codeQueryNS 0 (nwSerCodeS S0 regX) (zeroLenGuardBlk capS)
          (sLayKDesCode ℓ (ptWidth X25519Pt) w X25519Pt hw0 (.opt (B 32)) (adm_noTbl _ rfl))
          (5 + S0.len + 5) 6
    | .inl (.inr (.inr .ch)) =>
        let S0 := cliSessIdxSer (ℓ := ℓ) (Pt := X25519Pt) w .ch
        codeQueryNS 0 (nwSerCodeS S0 regX) (zeroLenGuardBlk capS)
          (sLayKDesCode ℓ (ptWidth X25519Pt) w X25519Pt hw0 (.opt (B 32)) (adm_noTbl _ rfl))
          (5 + S0.len + 5) 6
    | .inl (.inr (.inr .dl)) =>
        let S0 := cliSessIdxSer (ℓ := ℓ) (Pt := X25519Pt) w .dl
        codeQueryNS 0 (nwSerCodeS S0 regX) (zeroLenGuardBlk capS)
          (rrClampDesCode ℓ w hw0) (5 + S0.len + 5) 6
    | .inl (.inr (.inr .ij)) =>
        let S0 := cliSessIdxSer (ℓ := ℓ) (Pt := X25519Pt) w .ij
        codeQueryNS 0 (nwSerCodeS S0 regX) (zeroLenGuardBlk capS)
          (rrClampDesCode ℓ w hw0) (5 + S0.len + 5) 6
    | .inl (.inr (.inr .cr)) =>
        let S0 := cliSessIdxSer (ℓ := ℓ) (Pt := X25519Pt) w .cr
        codeQueryNS 0 (nwSerCodeS S0 regX) (zeroLenGuardBlk capS)
          (optBaseTailDesCode w) (5 + S0.len + 5) 6
    | _ => fun _ dst _ => storeSlot regX regD dst
  lQ g :=
    match g with
    | .inl (.inr (.inr .ki)) =>
        let S0 := NSerS.ofNSerI
          (keyIndChalSer (ℓ := ℓ) (Pt := X25519Pt) S w regQ_ge13 [true, false, false])
        (5 + S0.len + 5) + 6 + keyIndRespDesLen ℓ w X25519Pt hw4 + 14
    | .inl (.inr (.inr .ctl)) =>
        let S0 := NSerS.ofNSerI
          (sidChalSer (ℓ := ℓ) (Pt := X25519Pt) S w regQ_ge13 [true, false, true] [])
        (5 + S0.len + 5) + 6 + ctlClampDesLen ℓ w hw0 + 14
    | .inl (.inr (.inr .tr)) =>
        let S0 := cliSessIdxSer (ℓ := ℓ) (Pt := X25519Pt) w .tr
        (5 + S0.len + 5) + 6 +
          sLayKDesLen ℓ (ptWidth X25519Pt) w X25519Pt hw0 (.opt (B 32)) (adm_noTbl _ rfl) + 14
    | .inl (.inr (.inr .ch)) =>
        let S0 := cliSessIdxSer (ℓ := ℓ) (Pt := X25519Pt) w .ch
        (5 + S0.len + 5) + 6 +
          sLayKDesLen ℓ (ptWidth X25519Pt) w X25519Pt hw0 (.opt (B 32)) (adm_noTbl _ rfl) + 14
    | .inl (.inr (.inr .dl)) =>
        let S0 := cliSessIdxSer (ℓ := ℓ) (Pt := X25519Pt) w .dl
        (5 + S0.len + 5) + 6 + rrClampDesLen ℓ w hw0 + 14
    | .inl (.inr (.inr .ij)) =>
        let S0 := cliSessIdxSer (ℓ := ℓ) (Pt := X25519Pt) w .ij
        (5 + S0.len + 5) + 6 + rrClampDesLen ℓ w hw0 + 14
    | .inl (.inr (.inr .cr)) =>
        let S0 := cliSessIdxSer (ℓ := ℓ) (Pt := X25519Pt) w .cr
        (5 + S0.len + 5) + 6 + optBaseTailDesLen + 14
    | _ => 3
  rQ _ := 1
  XQ g x :=
    let Bij := adapterWireBijR S ℓ w hw0
    let qlen := (BitCodec.encode (Bij.toQ g x)).length
    match g with
    | .inl (.inr (.inr .ki)) =>
        let S0 := NSerS.ofNSerI
          (keyIndChalSer (ℓ := ℓ) (Pt := X25519Pt) S w regQ_ge13 [true, false, false])
        0 + 2 * (5 + S0.time x + 5) + (qlen + 2 ^ 17) + 2 ^ 17 + 5 +
          ndesSlopeAllTD (keyIndRespLay ℓ X25519Pt) w (2 ^ 17) + 14
    | .inl (.inr (.inr .ctl)) =>
        let S0 := NSerS.ofNSerI
          (sidChalSer (ℓ := ℓ) (Pt := X25519Pt) S w regQ_ge13 [true, false, true] [])
        0 + 2 * (5 + S0.time x + 5) + (qlen + 2 ^ 17) + 2 ^ 17 + 5 +
          ctlClampTD ℓ w (2 ^ 17) + 14
    | .inl (.inr (.inr .tr)) =>
        let S0 := cliSessIdxSer (ℓ := ℓ) (Pt := X25519Pt) w .tr
        0 + 2 * (5 + S0.time x + 5) + (qlen + capS) + capS + 5 +
          ndesTD (sLay ℓ X25519Pt (.opt (B 32)) (adm_noTbl _ rfl)) w capS + 14
    | .inl (.inr (.inr .ch)) =>
        let S0 := cliSessIdxSer (ℓ := ℓ) (Pt := X25519Pt) w .ch
        0 + 2 * (5 + S0.time x + 5) + (qlen + capS) + capS + 5 +
          ndesTD (sLay ℓ X25519Pt (.opt (B 32)) (adm_noTbl _ rfl)) w capS + 14
    | .inl (.inr (.inr .dl)) =>
        let S0 := cliSessIdxSer (ℓ := ℓ) (Pt := X25519Pt) w .dl
        0 + 2 * (5 + S0.time x + 5) + (qlen + capS) + capS + 5 +
          rrClampTD ℓ w capS + 14
    | .inl (.inr (.inr .ij)) =>
        let S0 := cliSessIdxSer (ℓ := ℓ) (Pt := X25519Pt) w .ij
        0 + 2 * (5 + S0.time x + 5) + (qlen + capS) + capS + 5 +
          rrClampTD ℓ w capS + 14
    | .inl (.inr (.inr .cr)) =>
        let S0 := cliSessIdxSer (ℓ := ℓ) (Pt := X25519Pt) w .cr
        0 + 2 * (5 + S0.time x + 5) + (qlen + capS) + capS + 5 + optBaseTailTD w capS + 14
    | _ => 0

/-- Unified 7-tag `TotalPrimOKC ∧ PrimOKCHT ∧ PrimCanonC` bundle on `cliHop1QueryCodeTotal`. -/
theorem cliHop1QueryCodeTotal_allOn {S : Setup} {ℓ w capS B_cost : ℕ}
    {O : Ops (atomicSig ℓ X25519Pt)} {hw0 : 0 < w} (hw4 : 4 ≤ w) (hw192 : w ≤ 192)
    (hcap1 : 1 ≤ capS)
    (P : ∀ q : (wireSpec (adapterCompileIfaceR S ℓ w hw0)).Domain,
      (wireSpec (adapterCompileIfaceR S ℓ w hw0)).Range q → Prop)
    (Q : ∀ g : (adapterCompileIfaceR S ℓ w hw0).Tag,
      ((adapterCompileIfaceR S ℓ w hw0).dom g).denote → Prop)
    (qBufOK : ℕ → List Bool → Prop)
    (hPS : ∀ g x y, (@hop1ActiveTag S ℓ w hw0) g → P ⟨g, x⟩ y →
      cliHop1ShortAns S ℓ w hw0 capS g x y)
    (hBuf : ∀ g, (@hop1ActiveTag S ℓ w hw0) g → ∀ x, Q g x →
      qBufOK (BitCodec.encode (⟨g, x⟩ : (wireSpec (adapterCompileIfaceR S ℓ w hw0)).Domain)).length
        (BitCodec.encode (⟨g, x⟩ : (wireSpec (adapterCompileIfaceR S ℓ w hw0)).Domain))) :
    let qc := cliHop1QueryCodeTotal S ℓ w hw0 hw4 capS
    let A := cliHop1AnsPred S ℓ w hw0 capS
    (∀ g, (@hop1ActiveTag S ℓ w hw0) g →
      TotalPrimOKC (O := O) P w (@sEnc (atomicSig ℓ X25519Pt) _) A
        (qc.gQ g) (qc.lQ g) (qc.rQ g) (fun _ => Comp.query g (.var .zero))
        (fun x => B_cost * (adapterCompileIfaceR S ℓ w hw0).qCost g + qc.XQ g x)) ∧
    QueryCodeOKOnHT (O := O) P w RAMMacros.none (@sEnc (atomicSig ℓ X25519Pt) _) A B_cost
      (@hop1ActiveTag S ℓ w hw0) qc ∧
    QueryCodeCanonOn (O := O) P Q qBufOK w (@sEnc (atomicSig ℓ X25519Pt) _) A B_cost
      (@hop1ActiveTag S ℓ w hw0) qc := by
  intro qc A
  rw [sEnc_eq_aEnc ℓ X25519Pt]
  let I := adapterCompileIfaceR S ℓ w hw0
  let Bij := adapterWireBijR S ℓ w hw0
  have hDomLaw : LawfulBitCodec (Σ g' : I.Tag, (I.dom g').denote) :=
    lawful_wireBij_domCodec Bij (lawful_adapterTarget_domain S ℓ)
  have hPt : ∀ pt : X25519Pt, (BitCodec.encode pt).length = ptWidth X25519Pt :=
    fun pt => (x25519Pt_encode_len_256 pt).trans x25519Pt_ptWidth_eq.symm
  have h2w17 : 2 * w + 3 ≤ 2 ^ 17 := by omega
  have hEach : ∀ g, (@hop1ActiveTag S ℓ w hw0) g →
      TotalPrimOKC (O := O) P w (Computational.Proofs.WordRAM.Native.PqLay.aEnc ℓ X25519Pt) A
        (qc.gQ g) (qc.lQ g) (qc.rQ g) (fun _ => Comp.query g (.var .zero)) (qc.XQ g) ∧
      PrimOKCHT (O := O) P w RAMMacros.none
        (Computational.Proofs.WordRAM.Native.PqLay.aEnc ℓ X25519Pt) A
        (qc.gQ g) (qc.lQ g) (qc.rQ g) (fun _ => Comp.query g (.var .zero)) (qc.XQ g) ∧
      PrimCanonC (O := O) P Q qBufOK w
        (Computational.Proofs.WordRAM.Native.PqLay.aEnc ℓ X25519Pt) A
        (qc.gQ g) (qc.lQ g) (qc.rQ g) (fun _ => Comp.query g (.var .zero)) (qc.XQ g) := by
    intro g hg
    rcases g with (⟨_, _⟩ | (s | g0)) | _
    · exact hg.elim
    · exact nomatch s
    · rcases g0 with _ | _ | _ | _ | _ | _ | _
      · dsimp only [qc, cliHop1QueryCodeTotal]
        exact queryPrimAll_stk_clamped (O := O) P Q qBufOK (cliHop1ShortAns S ℓ w hw0 capS) A hw0
          (.inl (.inr (.inr .ki))) id
          (NSerS.ofNSerI (keyIndChalSer (ℓ := ℓ) (Pt := X25519Pt) S w regQ_ge13 [true, false, false]))
          (Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.NSerS.ofNSerI_t
            (keyIndChalSer_t (ℓ := ℓ) (Pt := X25519Pt) S w regQ_ge13 [true, false, false]))
          (keyIndRespDesCode_length ℓ w X25519Pt hw4)
          (L := fun x => (BitCodec.encode (Bij.toQ (.inl (.inr (.inr .ki))) x)).length + 2 ^ 17)
          (tD := ndesSlopeAllTD (keyIndRespLay ℓ X25519Pt) w)
          (fun x => keyIndChalSer_bits (ℓ := ℓ) (Pt := X25519Pt) S w regQ_ge13 [true, false, false] x)
          (fun x => by simpa using hDomLaw ⟨.inl (.inr (.inr .ki)), x⟩ [])
          (fun _ y => (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := X25519Pt) y)).length)
          (fun _ _ => Iff.rfl) (fun _ _ h => h) (fun _ _ _ => rfl) (fun _ _ h => h)
          (fun x y hP => hPS (.inl (.inr (.inr .ki))) x y hg hP)
          (fun p off hb hblk => keyIndResp_desFOKNT_slope hw4 RAMMacros.none p off hb hblk)
          (fun x y => by rw [adapterWireBijR_sigma_split S ℓ w hw0 .ki x y, List.length_append]; rfl)
          (fun x y hS => ⟨BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := X25519Pt) y), rfl, hS,
            adapterWireBijR_sigma_split S ℓ w hw0 .ki x y⟩)
          (fun x y hS => by
            rw [adapterWireBijR_sigma_split S ℓ w hw0 .ki x y, List.length_append]
            exact Nat.add_le_add_left hS _)
          (ndesSlopeAllTD_mono _ w) (hBuf (.inl (.inr (.inr .ki))) hg)
      · dsimp only [qc, cliHop1QueryCodeTotal]
        exact queryPrimAll_stk_clamped (O := O) P Q qBufOK (cliHop1ShortAns S ℓ w hw0 capS) A hw0
          (.inl (.inr (.inr .ctl))) (clampOptNat w)
          (NSerS.ofNSerI (sidChalSer (ℓ := ℓ) (Pt := X25519Pt) S w regQ_ge13 [true, false, true] []))
          (Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.NSerS.ofNSerI_t
            (sidChalSer_t (ℓ := ℓ) (Pt := X25519Pt) S w regQ_ge13 [true, false, true] []))
          (ctlClampDesCode_length ℓ w hw0)
          (L := fun x => (BitCodec.encode (Bij.toQ (.inl (.inr (.inr .ctl))) x)).length + 2 ^ 17)
          (tD := ctlClampTD ℓ w)
          (fun x => sidChalSer_bits (ℓ := ℓ) (Pt := X25519Pt) S w regQ_ge13 [true, false, true] [] x)
          (fun x => by simpa using hDomLaw ⟨.inl (.inr (.inr .ctl)), x⟩ [])
          (fun _ y => (BitCodec.encode (α := Option ℕ) y).length)
          (fun _ _ => Iff.rfl) (fun _ _ hA => hA.trans h2w17)
          (fun _ _ hA => clampOptNat_eq_self hA) (fun _ y _ => clampOptNat_encode_le w y)
          (fun x y hP => hPS (.inl (.inr (.inr .ctl))) x y hg hP)
          (fun p off hb hblk => ctlClamp_desFOKNT hw0 RAMMacros.none p off hb hblk)
          (fun x y => by rw [adapterWireBijR_sigma_split S ℓ w hw0 .ctl x y, List.length_append]; rfl)
          (fun x y hS => ⟨BitCodec.encode (α := Option ℕ) y, ⟨y, rfl, rfl⟩, hS,
            adapterWireBijR_sigma_split S ℓ w hw0 .ctl x y⟩)
          (fun x y hS => by
            rw [adapterWireBijR_sigma_split S ℓ w hw0 .ctl x y, List.length_append]
            exact Nat.add_le_add_left hS _)
          (ctlClampTD_mono ℓ w) (hBuf (.inl (.inr (.inr .ctl))) hg)
      · dsimp only [qc, cliHop1QueryCodeTotal]
        exact queryPrimAll_stk_clamped (O := O) P Q qBufOK (cliHop1ShortAns S ℓ w hw0 capS) A hw0
          (.inl (.inr (.inr .tr))) id (cliSessIdxSer (ℓ := ℓ) (Pt := X25519Pt) w .tr)
          (cliSessIdxSer_t w .tr)
          (sLayKDesCode_length ℓ (ptWidth X25519Pt) w X25519Pt hw0 (.opt (B 32)) (adm_noTbl _ rfl))
          (L := fun x => (BitCodec.encode (Bij.toQ (.inl (.inr (.inr .tr))) x)).length + capS)
          (tD := ndesTD (sLay ℓ X25519Pt (.opt (B 32)) (adm_noTbl _ rfl)) w)
          (fun x => (cliSessIdxSer_bits (ℓ := ℓ) (Pt := X25519Pt) w .tr x).trans (by rcases x with ⟨i, p, m, r⟩; rfl))
          (fun x => by simpa using hDomLaw ⟨.inl (.inr (.inr .tr)), x⟩ [])
          (fun _ y => (BitCodec.encode (α := Option Bytes) y).length)
          (fun _ _ => Iff.rfl) (fun _ _ h => h) (fun _ _ _ => rfl) (fun _ _ h => h)
          (fun x y hP => hPS (.inl (.inr (.inr .tr))) x y hg hP)
          (fun p off hb hblk => desFOKNT_drop_fits (self_le_ndesTD_local _ w)
            (sLayK_desFOKNT_of_fits hw0 hPt (.opt (B 32)) rfl rfl RAMMacros.none p off hb hblk))
          (fun x y => by rw [adapterWireBijR_sigma_split S ℓ w hw0 .tr x y, List.length_append]; rfl)
          (fun x y hS => ⟨BitCodec.encode (α := Option Bytes) y,
            by have hlay := sLay_layEnc (ℓ := ℓ) (Pt := X25519Pt) (.opt (B 32)) (adm_noTbl _ rfl) y
               rcases y with _ | _ <;> exact hlay.symm,
            hS, adapterWireBijR_sigma_split S ℓ w hw0 .tr x y⟩)
          (fun x y hS => by
            rw [adapterWireBijR_sigma_split S ℓ w hw0 .tr x y, List.length_append]
            exact Nat.add_le_add_left hS _)
          (ndesTD_mono _ w) (hBuf (.inl (.inr (.inr .tr))) hg)
      · dsimp only [qc, cliHop1QueryCodeTotal]
        exact queryPrimAll_stk_clamped (O := O) P Q qBufOK (cliHop1ShortAns S ℓ w hw0 capS) A hw0
          (.inl (.inr (.inr .ch))) id (cliSessIdxSer (ℓ := ℓ) (Pt := X25519Pt) w .ch)
          (cliSessIdxSer_t w .ch)
          (sLayKDesCode_length ℓ (ptWidth X25519Pt) w X25519Pt hw0 (.opt (B 32)) (adm_noTbl _ rfl))
          (L := fun x => (BitCodec.encode (Bij.toQ (.inl (.inr (.inr .ch))) x)).length + capS)
          (tD := ndesTD (sLay ℓ X25519Pt (.opt (B 32)) (adm_noTbl _ rfl)) w)
          (fun x => (cliSessIdxSer_bits (ℓ := ℓ) (Pt := X25519Pt) w .ch x).trans (by rcases x with ⟨i, p, m0, m1, r⟩; rfl))
          (fun x => by simpa using hDomLaw ⟨.inl (.inr (.inr .ch)), x⟩ [])
          (fun _ y => (BitCodec.encode (α := Option Bytes) y).length)
          (fun _ _ => Iff.rfl) (fun _ _ h => h) (fun _ _ _ => rfl) (fun _ _ h => h)
          (fun x y hP => hPS (.inl (.inr (.inr .ch))) x y hg hP)
          (fun p off hb hblk => desFOKNT_drop_fits (self_le_ndesTD_local _ w)
            (sLayK_desFOKNT_of_fits hw0 hPt (.opt (B 32)) rfl rfl RAMMacros.none p off hb hblk))
          (fun x y => by rw [adapterWireBijR_sigma_split S ℓ w hw0 .ch x y, List.length_append]; rfl)
          (fun x y hS => ⟨BitCodec.encode (α := Option Bytes) y,
            by have hlay := sLay_layEnc (ℓ := ℓ) (Pt := X25519Pt) (.opt (B 32)) (adm_noTbl _ rfl) y
               rcases y with _ | _ <;> exact hlay.symm,
            hS, adapterWireBijR_sigma_split S ℓ w hw0 .ch x y⟩)
          (fun x y hS => by
            rw [adapterWireBijR_sigma_split S ℓ w hw0 .ch x y, List.length_append]
            exact Nat.add_le_add_left hS _)
          (ndesTD_mono _ w) (hBuf (.inl (.inr (.inr .ch))) hg)
      · dsimp only [qc, cliHop1QueryCodeTotal]
        exact queryPrimAll_stk_clamped (O := O) P Q qBufOK (cliHop1ShortAns S ℓ w hw0 capS) A hw0
          (.inl (.inr (.inr .dl))) (clampOptRR w) (cliSessIdxSer (ℓ := ℓ) (Pt := X25519Pt) w .dl)
          (cliSessIdxSer_t w .dl) (rrClampDesCode_length ℓ w hw0)
          (L := fun x => (BitCodec.encode (Bij.toQ (.inl (.inr (.inr .dl))) x)).length + capS)
          (tD := rrClampTD ℓ w)
          (fun x => (cliSessIdxSer_bits (ℓ := ℓ) (Pt := X25519Pt) w .dl x).trans (by rcases x with ⟨i, p, c⟩; rfl))
          (fun x => by simpa using hDomLaw ⟨.inl (.inr (.inr .dl)), x⟩ [])
          (fun _ y => (BitCodec.encode (y.map (recvResultDec (ℓ := ℓ) (Pt := X25519Pt)))).length)
          (fun _ _ => Iff.rfl) (fun _ _ hA => hA.1) (fun _ _ hA => clampOptRR_eq_self hA.2)
          (fun _ y hS => ⟨(clampOptRR_encode_le hS).trans (max_le hcap1 le_rfl), clampOptRR_fits y⟩)
          (fun x y hP => hPS (.inl (.inr (.inr .dl))) x y hg hP)
          (fun p off hb hblk => rrClamp_desFOKNT hw0 hw4 RAMMacros.none p off hb hblk)
          (fun x y => by rw [adapterWireBijR_sigma_split S ℓ w hw0 .dl x y, List.length_append]; rfl)
          (fun x y hS => ⟨BitCodec.encode (y.map (recvResultDec (ℓ := ℓ) (Pt := X25519Pt))),
            ⟨y, rfl, rfl⟩, hS, adapterWireBijR_sigma_split S ℓ w hw0 .dl x y⟩)
          (fun x y hS => by
            rw [adapterWireBijR_sigma_split S ℓ w hw0 .dl x y, List.length_append]
            exact Nat.add_le_add_left hS _)
          (rrClampTD_mono ℓ w) (hBuf (.inl (.inr (.inr .dl))) hg)
      · dsimp only [qc, cliHop1QueryCodeTotal]
        exact queryPrimAll_stk_clamped (O := O) P Q qBufOK (cliHop1ShortAns S ℓ w hw0 capS) A hw0
          (.inl (.inr (.inr .ij))) (clampOptRR w) (cliSessIdxSer (ℓ := ℓ) (Pt := X25519Pt) w .ij)
          (cliSessIdxSer_t w .ij) (rrClampDesCode_length ℓ w hw0)
          (L := fun x => (BitCodec.encode (Bij.toQ (.inl (.inr (.inr .ij))) x)).length + capS)
          (tD := rrClampTD ℓ w)
          (fun x => (cliSessIdxSer_bits (ℓ := ℓ) (Pt := X25519Pt) w .ij x).trans (by rcases x with ⟨i, p, c⟩; rfl))
          (fun x => by simpa using hDomLaw ⟨.inl (.inr (.inr .ij)), x⟩ [])
          (fun _ y => (BitCodec.encode (y.map (recvResultDec (ℓ := ℓ) (Pt := X25519Pt)))).length)
          (fun _ _ => Iff.rfl) (fun _ _ hA => hA.1) (fun _ _ hA => clampOptRR_eq_self hA.2)
          (fun _ y hS => ⟨(clampOptRR_encode_le hS).trans (max_le hcap1 le_rfl), clampOptRR_fits y⟩)
          (fun x y hP => hPS (.inl (.inr (.inr .ij))) x y hg hP)
          (fun p off hb hblk => rrClamp_desFOKNT hw0 hw4 RAMMacros.none p off hb hblk)
          (fun x y => by rw [adapterWireBijR_sigma_split S ℓ w hw0 .ij x y, List.length_append]; rfl)
          (fun x y hS => ⟨BitCodec.encode (y.map (recvResultDec (ℓ := ℓ) (Pt := X25519Pt))),
            ⟨y, rfl, rfl⟩, hS, adapterWireBijR_sigma_split S ℓ w hw0 .ij x y⟩)
          (fun x y hS => by
            rw [adapterWireBijR_sigma_split S ℓ w hw0 .ij x y, List.length_append]
            exact Nat.add_le_add_left hS _)
          (rrClampTD_mono ℓ w) (hBuf (.inl (.inr (.inr .ij))) hg)
      · dsimp only [qc, cliHop1QueryCodeTotal]
        exact queryPrimAll_stk_clamped (O := O) P Q qBufOK (cliHop1ShortAns S ℓ w hw0 capS) A hw0
          (.inl (.inr (.inr .cr))) id (cliSessIdxSer (ℓ := ℓ) (Pt := X25519Pt) w .cr)
          (cliSessIdxSer_t w .cr) (optBaseTailDesCode_length w)
          (L := fun x => (BitCodec.encode (Bij.toQ (.inl (.inr (.inr .cr))) x)).length + capS)
          (tD := optBaseTailTD w)
          (fun x => (cliSessIdxSer_bits (ℓ := ℓ) (Pt := X25519Pt) w .cr x).trans (by rcases x with ⟨i, p⟩; rfl))
          (fun x => by simpa using hDomLaw ⟨.inl (.inr (.inr .cr)), x⟩ [])
          (fun _ y =>
            (BitCodec.encode (α := Option (_root_.CryptoGames.LibsignalSession.GhostState Bytes)) y).length)
          (fun _ _ => Iff.rfl) (fun _ _ h => h) (fun _ _ _ => rfl) (fun _ _ h => h)
          (fun x y hP => hPS (.inl (.inr (.inr .cr))) x y hg hP)
          (fun p off hb hblk => optBaseTail_desFOKNT hw0
            (Computational.Proofs.WordRAM.Native.PqLay.aEnc ℓ X25519Pt) .ghostSt
            RAMMacros.none p off hb hblk)
          (fun x y => by rw [adapterWireBijR_sigma_split S ℓ w hw0 .cr x y, List.length_append]; rfl)
          (fun x y hS => ⟨match y with
            | none => [false]
            | some a => true :: BitCodec.encode (α := _root_.CryptoGames.LibsignalSession.GhostState Bytes) a,
            by rcases y with _ | _ <;> rfl,
            by rcases y with _ | _ <;> exact hS,
            by rw [adapterWireBijR_sigma_split S ℓ w hw0 .cr x y]; rcases y with _ | _ <;> rfl⟩)
          (fun x y hS => by
            rw [adapterWireBijR_sigma_split S ℓ w hw0 .cr x y, List.length_append]
            exact Nat.add_le_add_left hS _)
          (optBaseTailTD_mono w) (hBuf (.inl (.inr (.inr .cr))) hg)
    · exact hg.elim
  refine ⟨fun g hg => (hEach g hg).1.mono_time (fun _ => Nat.le_add_left _ _),
    fun g hg => Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt.PrimOKCHT.mono_time
      (hEach g hg).2.1 (fun _ => Nat.le_add_left _ _),
    fun g hg =>
      let ⟨hl, hP0⟩ := (hEach g hg).2.2
      ⟨hl, fun Δ =>
        let ⟨t, htb, hok⟩ := hP0 Δ
        ⟨t, fun x ρ => (htb x ρ).trans (Nat.le_add_left _ _), hok⟩⟩⟩

/-- **`QueryCodeOKOnHT` under `hop1WireShortAns` and `@sEnc`** (`18 * ℓ + 2 ^ 26 ≤ capS`). -/
theorem cliHop1QueryCodeTotal_okOnHT_wire {S : Setup} {ℓ w capS B_cost : ℕ}
    {O : Ops (atomicSig ℓ X25519Pt)} {hw0 : 0 < w} (hw4 : 4 ≤ w) (hw192 : w ≤ 192)
    (hcapS : 18 * ℓ + 2 ^ 26 ≤ capS) :
    QueryCodeOKOnHT (O := O) (hop1WireShortAns S ℓ w hw0) w RAMMacros.none
      (@sEnc (atomicSig ℓ X25519Pt) _) (cliHop1AnsPred S ℓ w hw0 capS) B_cost
      (@hop1ActiveTag S ℓ w hw0) (cliHop1QueryCodeTotal S ℓ w hw0 hw4 capS) :=
  (cliHop1QueryCodeTotal_allOn (O := O) (B_cost := B_cost) hw4 hw192 (by omega)
    (hop1WireShortAns S ℓ w hw0) (fun _ _ => False) (fun _ _ => True)
    (fun g x y _ hP => cliHop1ShortAns_of_wireShortAns S ℓ w hw0 hcapS g x y hP)
    (fun _ _ _ h => False.elim h)).2.1

/-- **`QueryCodeOKOn`** corollary at any `B_cost` (`18 * ℓ + 2 ^ 26 ≤ capS`). -/
theorem cliHop1QueryCodeTotal_okOn {S : Setup} {ℓ w capS B_cost : ℕ}
    {O : Ops (atomicSig ℓ X25519Pt)} {hw0 : 0 < w} (hw4 : 4 ≤ w) (hw192 : w ≤ 192)
    (hcapS : 18 * ℓ + 2 ^ 26 ≤ capS) :
    QueryCodeOKOn (O := O) w RAMMacros.none (@sEnc (atomicSig ℓ X25519Pt) _)
      (cliHop1AnsPred S ℓ w hw0 capS) B_cost (@hop1ActiveTag S ℓ w hw0)
      (cliHop1QueryCodeTotal S ℓ w hw0 hw4 capS) :=
  fun g hg =>
    (cliHop1QueryCodeTotal_okOnHT_wire (O := O) (B_cost := B_cost) hw4 hw192 hcapS g hg).toPrimOKC

/-- **`QueryCodeCanonOn` under `hop1WireShortAns` and `@sEnc`** (`18 * ℓ + 2 ^ 26 ≤ capS`). -/
theorem cliHop1QueryCodeTotal_canonOn_wire {S : Setup} {ℓ w capS B_cost : ℕ}
    {O : Ops (atomicSig ℓ X25519Pt)} {hw0 : 0 < w} (hw4 : 4 ≤ w) (hw192 : w ≤ 192)
    (hcapS : 18 * ℓ + 2 ^ 26 ≤ capS)
    (Q : ∀ g : (adapterCompileIfaceR S ℓ w hw0).Tag,
      ((adapterCompileIfaceR S ℓ w hw0).dom g).denote → Prop)
    (qBufOK : ℕ → List Bool → Prop)
    (hBuf : ∀ g, (@hop1ActiveTag S ℓ w hw0) g → ∀ x, Q g x →
      qBufOK (BitCodec.encode (⟨g, x⟩ : (wireSpec (adapterCompileIfaceR S ℓ w hw0)).Domain)).length
        (BitCodec.encode (⟨g, x⟩ : (wireSpec (adapterCompileIfaceR S ℓ w hw0)).Domain))) :
    QueryCodeCanonOn (O := O) (hop1WireShortAns S ℓ w hw0) Q qBufOK w
      (@sEnc (atomicSig ℓ X25519Pt) _) (cliHop1AnsPred S ℓ w hw0 capS) B_cost
      (@hop1ActiveTag S ℓ w hw0) (cliHop1QueryCodeTotal S ℓ w hw0 hw4 capS) :=
  (cliHop1QueryCodeTotal_allOn (O := O) (B_cost := B_cost) hw4 hw192 (by omega)
    (hop1WireShortAns S ℓ w hw0) Q qBufOK
    (fun g x y _ hP => cliHop1ShortAns_of_wireShortAns S ℓ w hw0 hcapS g x y hP)
    hBuf).2.2

/-- **`TotalPrimOKC` under `hop1WireShortAns` and `@sEnc`** (`18 * ℓ + 2 ^ 26 ≤ capS`). -/
theorem cliHop1QueryCodeTotal_totalOn_wire {S : Setup} {ℓ w capS B_cost : ℕ}
    {O : Ops (atomicSig ℓ X25519Pt)} {hw0 : 0 < w} (hw4 : 4 ≤ w) (hw192 : w ≤ 192)
    (hcapS : 18 * ℓ + 2 ^ 26 ≤ capS) :
    ∀ g, (@hop1ActiveTag S ℓ w hw0) g →
      TotalPrimOKC (O := O) (hop1WireShortAns S ℓ w hw0) w (@sEnc (atomicSig ℓ X25519Pt) _)
        (cliHop1AnsPred S ℓ w hw0 capS)
        ((cliHop1QueryCodeTotal S ℓ w hw0 hw4 capS).gQ g)
        ((cliHop1QueryCodeTotal S ℓ w hw0 hw4 capS).lQ g)
        ((cliHop1QueryCodeTotal S ℓ w hw0 hw4 capS).rQ g)
        (fun _ => Comp.query g (.var .zero))
        (fun x => B_cost * (adapterCompileIfaceR S ℓ w hw0).qCost g +
          (cliHop1QueryCodeTotal S ℓ w hw0 hw4 capS).XQ g x) :=
  (cliHop1QueryCodeTotal_allOn (O := O) (B_cost := B_cost) hw4 hw192 (by omega)
    (hop1WireShortAns S ℓ w hw0) (fun _ _ => False) (fun _ _ => True)
    (fun g x y _ hP => cliHop1ShortAns_of_wireShortAns S ℓ w hw0 hcapS g x y hP)
    (fun _ _ _ h => False.elim h)).1

/-- **`QueryR C` (`3 ≤ C`, in particular `QueryR 7`)** for `cliHop1QueryCodeTotal`. -/
theorem cliHop1QueryCodeTotal_queryR {C : ℕ} (hC : 3 ≤ C) (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w)
    (hw4 : 4 ≤ w) (capS : ℕ) :
    QueryR C (cliHop1QueryCodeTotal S ℓ w hw0 hw4 capS) where
  req_le _ := by simpa [cliHop1QueryCodeTotal] using hC

private theorem flatMap_pair_len_total :
    ∀ bs : List Bool, (bs.flatMap fun b => [true, b]).length = 2 * bs.length
  | [] => rfl
  | _ :: bs => by simp [flatMap_pair_len_total bs]; omega

private theorem encode_nat_lt16_len_total {n : ℕ} (hn : n < 16) :
    (BitCodec.encode n).length ≤ 10 := by
  have h1 : (BitCodec.encode n).length = 2 * (MainSecurity.natToBits n).length + 2 := by
    change (((MainSecurity.natToBits n).flatMap fun b => [true, b]) ++ [false, false]).length = _
    rw [List.length_append, flatMap_pair_len_total]; rfl
  have h2 : (MainSecurity.natToBits n).length ≤ 4 := by
    interval_cases n <;> simp [MainSecurity.natToBits]
  omega

private theorem nserBranch_len_le_total {S₀ : Sig} {w : ℕ}
    {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {lenR : Fin numRegs} {t u : Ty S₀} {π : List Bool} (h13 : 13 ≤ lenR.val)
    (A : NSerI w enc lenR t (π ++ [true]))
    (B' : NSerI w enc lenR u (π ++ [true]))
    {la lb : ℕ} (ha : A.len ≤ la) (hb : B'.len ≤ lb) :
    (Computational.Proofs.WordRAM.Native.PqPhaseLaySer.nserBranch h13 A B').len ≤
      2 * π.length + 4 + la + lb := by
  have hn := navCode_length_le π
  rw [Computational.Proofs.WordRAM.Native.PqPhaseLaySer.nserBranch_len]; omega

private theorem keyIndChalSer_tff_len_le_total {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (S : Setup) (w : ℕ) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) :
    (keyIndChalSer (ℓ := ℓ) (Pt := Pt) S w h13 [true, false, false]).len ≤ 12500 := by
  let pre : List Bool := [true, false, false]
  unfold keyIndChalSer
  have e8 := encode_nat_lt16_len_total (show (8 : ℕ) < 16 by omega)
  have e11 := encode_nat_lt16_len_total (show (11 : ℕ) < 16 by omega)
  have a0 : (Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.compIdxFlatArm
      (ℓ := ℓ) (Pt := Pt) w h13 pre 0
      (_root_.ReductionDsl.FinT S.N_id) rfl (π := [] ++ [true])).len ≤ 260 := by
    refine le_trans (Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.compIdxFlatArm_len_le
      w h13 pre (by omega) _ rfl _) ?_
    simp only [pre, List.length_append, List.length_cons, List.length_nil, noTblLenB]; omega
  have a1 : (Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.compIdxFlatArm
      (ℓ := ℓ) (Pt := Pt) w h13 pre 1
      (_root_.ReductionDsl.FinT S.N_id) rfl (π := [] ++ [true] ++ [true])).len ≤ 260 := by
    refine le_trans (Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.compIdxFlatArm_len_le
      w h13 pre (by omega) _ rfl _) ?_
    simp only [pre, List.length_append, List.length_cons, List.length_nil, noTblLenB]; omega
  have a2 : (Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.compIdxFlatArm
      (ℓ := ℓ) (Pt := Pt) w h13 pre 2
      (.prod (_root_.ReductionDsl.FinT S.N_id) (_root_.ReductionDsl.FinT S.N_recv)) rfl
      (π := [] ++ [true] ++ [true] ++ [true])).len ≤ 360 := by
    refine le_trans (Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.compIdxFlatArm_len_le
      w h13 pre (by omega) _ rfl _) ?_
    simp only [pre, List.length_append, List.length_cons, List.length_nil, noTblLenB]; omega
  have a3 : (Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.compIdxFlatArm
      (ℓ := ℓ) (Pt := Pt) w h13 pre 3
      (.prod (_root_.ReductionDsl.FinT S.N_id)
        (.prod (_root_.ReductionDsl.FinT S.N_recv) (_root_.ReductionDsl.FinT S.N_opk))) rfl
      (π := [] ++ [true] ++ [true] ++ [true] ++ [true])).len ≤ 460 := by
    refine le_trans (Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.compIdxFlatArm_len_le
      w h13 pre (by omega) _ rfl _) ?_
    simp only [pre, List.length_append, List.length_cons, List.length_nil, noTblLenB]; omega
  have a4 : (Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.compIdxFlatArm
      (ℓ := ℓ) (Pt := Pt) w h13 pre 4
      (.prod (_root_.ReductionDsl.FinT S.N_id)
        (.prod (_root_.ReductionDsl.FinT S.N_send_opk) _root_.ReductionDsl.bundleT)) rfl
      (π := [] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true])).len ≤ 910 := by
    refine le_trans (Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.compIdxFlatArm_len_le
      w h13 pre (by omega) _ rfl _) ?_
    simp only [pre, List.length_append, List.length_cons, List.length_nil, noTblLenB]; omega
  have a5 : (Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.compIdxFlatArm
      (ℓ := ℓ) (Pt := Pt) w h13 pre 5
      (.prod (_root_.ReductionDsl.FinT S.N_id)
        (.prod (_root_.ReductionDsl.FinT S.N_send_no_opk) _root_.ReductionDsl.bundleT)) rfl
      (π := [] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true])).len ≤ 910 := by
    refine le_trans (Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.compIdxFlatArm_len_le
      w h13 pre (by omega) _ rfl _) ?_
    simp only [pre, List.length_append, List.length_cons, List.length_nil, noTblLenB]; omega
  have a6 : (Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.compIdxFlatArm
      (ℓ := ℓ) (Pt := Pt) w h13 pre 6
      (.prod (_root_.ReductionDsl.FinT S.N_id)
        (.prod (_root_.ReductionDsl.FinT S.N_recv)
          (.prod (_root_.ReductionDsl.FinT S.N_opk) _root_.ReductionDsl.hdrT))) rfl
      (π := [] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true])).len ≤ 910 := by
    refine le_trans (Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.compIdxFlatArm_len_le
      w h13 pre (by omega) _ rfl _) ?_
    simp only [pre, List.length_append, List.length_cons, List.length_nil, noTblLenB]; omega
  have a7 : (Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.compIdxFlatArm
      (ℓ := ℓ) (Pt := Pt) w h13 pre 7
      (.prod (_root_.ReductionDsl.FinT S.N_id)
        (.prod (_root_.ReductionDsl.FinT S.N_recv)
          (.prod (_root_.ReductionDsl.FinT S.N_no_opk) _root_.ReductionDsl.hdrT))) rfl
      (π := [] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true])).len ≤
      910 := by
    refine le_trans (Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.compIdxFlatArm_len_le
      w h13 pre (by omega) _ rfl _) ?_
    simp only [pre, List.length_append, List.length_cons, List.length_nil, noTblLenB]; omega
  have a9 : (Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.compIdxFlatArm
      (ℓ := ℓ) (Pt := Pt) w h13 pre 9 (_root_.ReductionDsl.PB 192) rfl
      (π := [] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++
        [true] ++ [true])).len ≤ 260 := by
    refine le_trans (Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.compIdxFlatArm_len_le
      w h13 pre (by omega) _ rfl _) ?_
    simp only [pre, List.length_append, List.length_cons, List.length_nil, noTblLenB]; omega
  have a10 : (Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.compIdxFlatArm
      (ℓ := ℓ) (Pt := Pt) w h13 pre 10 .unit rfl
      (π := [] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++
        [true] ++ [true] ++ [true])).len ≤ 210 := by
    refine le_trans (Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.compIdxFlatArm_len_le
      w h13 pre (by omega) _ rfl _) ?_
    simp only [pre, List.length_cons, List.length_nil, noTblLenB]; omega
  have a12 : (Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.compIdxFlatArm
      (ℓ := ℓ) (Pt := Pt) w h13 pre 12 (_root_.ReductionDsl.PB 32) rfl
      (π := [] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++
        [true] ++ [true] ++ [true] ++ [true] ++ [true])).len ≤ 260 := by
    refine le_trans (Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.compIdxFlatArm_len_le
      w h13 pre (by omega) _ rfl _) ?_
    simp only [pre, List.length_append, List.length_cons, List.length_nil, noTblLenB]; omega
  have a13 : (Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.compIdxFlatArm
      (ℓ := ℓ) (Pt := Pt) w h13 pre 13
      (.prod (_root_.ReductionDsl.FinT S.N_id) (_root_.ReductionDsl.FinT S.N_recv)) rfl
      (π := [] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++
        [true] ++ [true] ++ [true] ++ [true] ++ [true])).len ≤ 360 := by
    refine le_trans (Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.compIdxFlatArm_len_le
      w h13 pre (by omega) _ rfl _) ?_
    simp only [pre, List.length_append, List.length_cons, List.length_nil, noTblLenB]; omega
  have a8 : (sidChalSer (ℓ := ℓ) (Pt := Pt) S w h13 (pre ++ BitCodec.encode (8 : ℕ))
      ([] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++
        [true])).len ≤ 2250 := by
    refine le_trans (sidChalSer_len_le S w h13 _ (by decide)) ?_
    clear a0 a1 a2 a3 a4 a5 a6 a7 a9 a10 a12 a13 e11
    simp only [pre, List.length_append, List.length_cons, List.length_nil]
    generalize (BitCodec.encode (8 : ℕ)).length = k8 at e8 ⊢
    omega
  have a11 : (sidChalSer (ℓ := ℓ) (Pt := Pt) S w h13 (pre ++ BitCodec.encode (11 : ℕ))
      ([] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++
        [true] ++ [true] ++ [true] ++ [true])).len ≤ 2250 := by
    refine le_trans (sidChalSer_len_le S w h13 _ (by decide)) ?_
    clear a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a12 a13 e8
    simp only [pre, List.length_append, List.length_cons, List.length_nil]
    generalize (BitCodec.encode (11 : ℕ)).length = k11 at e11 ⊢
    omega
  refine le_trans (nserBranch_len_le_total (π := []) h13 _ _ a0
    (nserBranch_len_le_total h13 _ _ a1
      (nserBranch_len_le_total h13 _ _ a2
        (nserBranch_len_le_total h13 _ _ a3
          (nserBranch_len_le_total h13 _ _ a4
            (nserBranch_len_le_total h13 _ _ a5
              (nserBranch_len_le_total h13 _ _ a6
                (nserBranch_len_le_total h13 _ _ a7
                  (nserBranch_len_le_total h13 _ _ a8
                    (nserBranch_len_le_total h13 _ _ a9
                      (nserBranch_len_le_total h13 _ _ a10
                        (nserBranch_len_le_total h13 _ _ a11
                          (nserBranch_len_le_total h13 _ _ a12 a13))))))))))))) ?_
  clear e8 e11 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
  have l0 : ([] : List Bool).length = 0 := rfl
  have l1 : ([] ++ [true]).length = 1 := rfl
  have l2 : ([] ++ [true] ++ [true]).length = 2 := rfl
  have l3 : ([] ++ [true] ++ [true] ++ [true]).length = 3 := rfl
  have l4 : ([] ++ [true] ++ [true] ++ [true] ++ [true]).length = 4 := rfl
  have l5 : ([] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true]).length = 5 := rfl
  have l6 : ([] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true]).length = 6 := rfl
  have l7 : ([] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true]).length = 7 := rfl
  have l8 : ([] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true]).length = 8 := rfl
  have l9 : ([] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true]).length = 9 := rfl
  have l10 : ([] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true]).length = 10 := rfl
  have l11 : ([] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true]).length = 11 := rfl
  have l12 : ([] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true]).length = 12 := rfl
  rw [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12]
  omega

/-- **`QueryLOn 16384 hop1ActiveTag`** for `cliHop1QueryCodeTotal`. -/
theorem cliHop1QueryCodeTotal_queryLOn (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) (hw4 : 4 ≤ w)
    (capS : ℕ) :
    QueryLOn 16384 (@hop1ActiveTag S ℓ w hw0) (cliHop1QueryCodeTotal S ℓ w hw0 hw4 capS) := by
  intro g hg
  rcases g with (⟨_, _⟩ | (s | g0)) | _
  · exact hg.elim
  · exact nomatch s
  · rcases g0 with _ | _ | _ | _ | _ | _ | _
    · have hS := keyIndChalSer_tff_len_le_total (ℓ := ℓ) (Pt := X25519Pt) S w regQ_ge13
      have hD := keyIndRespDesLen_le ℓ w X25519Pt hw4
      simp only [cliHop1QueryCodeTotal, NSerS.ofNSerI] at hS hD ⊢
      omega
    · have hS := sidChalSer_len_le (ℓ := ℓ) (Pt := X25519Pt) S w regQ_ge13
        [true, false, true] (π := []) (by decide)
      have hD : sLayKDesLen ℓ (ptWidth X25519Pt) w X25519Pt hw0 (.opt .nat) (adm_noTbl _ rfl) ≤
          500 := by
        unfold sLayKDesLen
        rw [ndes_len_eq_static]
        have := ndesStaticLen_sLayK_le ℓ (ptWidth X25519Pt) X25519Pt (.opt .nat) (adm_noTbl _ rfl)
        dsimp only [ndesStaticLenB] at this ⊢
        omega
      simp only [cliHop1QueryCodeTotal, NSerS.ofNSerI, ctlClampDesLen, List.length_cons,
        List.length_nil] at hS hD ⊢
      omega
    · have hS := cliSessIdxSer_len_le (ℓ := ℓ) (Pt := X25519Pt) w .tr
      have hD : sLayKDesLen ℓ (ptWidth X25519Pt) w X25519Pt hw0 (.opt (B 32)) (adm_noTbl _ rfl) ≤
          500 := by
        unfold sLayKDesLen
        rw [ndes_len_eq_static]
        have := ndesStaticLen_sLayK_le ℓ (ptWidth X25519Pt) X25519Pt (.opt (B 32)) (adm_noTbl _ rfl)
        dsimp only [B, ndesStaticLenB] at this ⊢
        omega
      simp only [cliHop1QueryCodeTotal] at hS hD ⊢
      omega
    · have hS := cliSessIdxSer_len_le (ℓ := ℓ) (Pt := X25519Pt) w .ch
      have hD : sLayKDesLen ℓ (ptWidth X25519Pt) w X25519Pt hw0 (.opt (B 32)) (adm_noTbl _ rfl) ≤
          500 := by
        unfold sLayKDesLen
        rw [ndes_len_eq_static]
        have := ndesStaticLen_sLayK_le ℓ (ptWidth X25519Pt) X25519Pt (.opt (B 32)) (adm_noTbl _ rfl)
        dsimp only [B, ndesStaticLenB] at this ⊢
        omega
      simp only [cliHop1QueryCodeTotal] at hS hD ⊢
      omega
    · have hS := cliSessIdxSer_len_le (ℓ := ℓ) (Pt := X25519Pt) w .dl
      have hD : sLayKDesLen ℓ (ptWidth X25519Pt) w X25519Pt hw0 (.opt recvResultT)
          (adm_noTbl _ rfl) ≤ 600 := by
        unfold sLayKDesLen
        rw [ndes_len_eq_static]
        have := ndesStaticLen_sLayK_le ℓ (ptWidth X25519Pt) X25519Pt (.opt recvResultT)
          (adm_noTbl _ rfl)
        dsimp only [recvResultT, PlainT, B, ndesStaticLenB] at this ⊢
        omega
      simp only [cliHop1QueryCodeTotal, rrClampDesLen] at hS hD ⊢
      omega
    · have hS := cliSessIdxSer_len_le (ℓ := ℓ) (Pt := X25519Pt) w .ij
      have hD : sLayKDesLen ℓ (ptWidth X25519Pt) w X25519Pt hw0 (.opt recvResultT)
          (adm_noTbl _ rfl) ≤ 600 := by
        unfold sLayKDesLen
        rw [ndes_len_eq_static]
        have := ndesStaticLen_sLayK_le ℓ (ptWidth X25519Pt) X25519Pt (.opt recvResultT)
          (adm_noTbl _ rfl)
        dsimp only [recvResultT, PlainT, B, ndesStaticLenB] at this ⊢
        omega
      simp only [cliHop1QueryCodeTotal, rrClampDesLen] at hS hD ⊢
      omega
    · have hS := cliSessIdxSer_len_le (ℓ := ℓ) (Pt := X25519Pt) w .cr
      simp only [cliHop1QueryCodeTotal, optBaseTailDesLen] at hS ⊢
      omega
  · exact hg.elim

private theorem sp_sLayKDesCode_total {ℓ kPt w N : ℕ} {Pt : Type} [BitCodec Pt]
    (hw : 0 < w) (h512 : 512 ≤ N) (hwN : w ≤ N) (hkPt : kPt ≤ N) (h8ℓ : 8 * ℓ ≤ N)
    (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) (off : ℕ)
    (hoff : off + sLayKDesLen ℓ kPt w Pt hw t h ≤ N) :
    (sLayKDesCode ℓ kPt w Pt hw t h off).length = sLayKDesLen ℓ kPt w Pt hw t h ∧
      SmallP N (sLayKDesCode ℓ kPt w Pt hw t h off) :=
  ⟨sLayKDesCode_length ℓ kPt w Pt hw t h off,
    sp_nwCode _ regC regQ regX off (by omega) hwN hoff
      (sp_ndes_all (Computational.Proofs.WordRAM.Native.PqLay.aEnc ℓ Pt) hw _ _ (off + 8)
        (le_trans (sLayK_frameMax_le ℓ kPt Pt t h) (max_le h512 (max_le hkPt h8ℓ)))
        (by unfold sLayKDesLen at hoff; omega))⟩

private theorem sp_keyIndRespDesCode_total {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt]
    (hw4 : 4 ≤ w) (h32 : 32 ≤ N) (hwN : w ≤ N) (off : ℕ)
    (hoff : off + keyIndRespDesLen ℓ w Pt hw4 ≤ N) :
    (keyIndRespDesCode ℓ w Pt hw4 off).length = keyIndRespDesLen ℓ w Pt hw4 ∧
      SmallP N (keyIndRespDesCode ℓ w Pt hw4 off) :=
  ⟨keyIndRespDesCode_length ℓ w Pt hw4 off,
    sp_nwCode _ regC regQ regX off (by omega) hwN hoff
      (sp_ndes_all (Computational.Proofs.WordRAM.Native.PqLay.aEnc ℓ Pt) (by omega) _ _ (off + 8)
        (le_trans (keyIndRespLay_frameMax_le ℓ Pt) h32)
        (by unfold keyIndRespDesLen at hoff; omega))⟩

/-- **`QueryW N` (`ExtWC`)** for `cliHop1QueryCodeTotal` (`2 ^ 17 ≤ N`, `2 * w + 3 ≤ N`,
`capS ≤ N`, `8 * ℓ ≤ N`). -/
theorem cliHop1QueryCodeTotal_queryW {S : Setup} {ℓ w capS N : ℕ} {hw0 : 0 < w} (hw4 : 4 ≤ w)
    (h17 : 2 ^ 17 ≤ N) (hwN : 2 * w + 3 ≤ N) (hcapS : capS ≤ N) (h8ell : 8 * ℓ ≤ N) :
    QueryW N (cliHop1QueryCodeTotal S ℓ w hw0 hw4 capS) where
  primW g := by
    have hStub : PrimW N (fun _ dst _ => storeSlot regX regD dst) 3 1 :=
      fun _ _ _ _ hd _ => ⟨rfl, sp_storeSlot_regX (by omega)⟩
    have h512 : 512 ≤ N := by omega
    have hkPt : ptWidth X25519Pt ≤ N := by rw [x25519Pt_ptWidth_eq]; omega
    have hwLe : w ≤ N := by omega
    rcases g with (⟨_, _⟩ | (s | g0)) | _
    · exact hStub
    · nomatch s
    · rcases g0 with _ | _ | _ | _ | _ | _ | _
      · simp +zeta only [cliHop1QueryCodeTotal]
        let S0 := NSerS.ofNSerI
          (keyIndChalSer (ℓ := ℓ) (Pt := X25519Pt) S w regQ_ge13 [true, false, false])
        exact primW_codeQueryNS (Nat.zero_le N)
          (fun off hoff => ⟨nwSerCodeS_length S0 regX off,
            sp_nwSerCodeS S0 regX off (by omega) hwLe
              (sp_keyIndChalSer S regQ_ge13 [true, false, false] (off + 5)
                (by dsimp only [NSerS.ofNSerI] at hoff; omega))⟩)
          (fun off hoff => sp_zeroLenGuardBlk h17 hoff)
          (fun off hoff => sp_keyIndRespDesCode_total hw4 (by omega) hwLe off hoff)
      · simp +zeta only [cliHop1QueryCodeTotal]
        let S0 := NSerS.ofNSerI
          (sidChalSer (ℓ := ℓ) (Pt := X25519Pt) S w regQ_ge13 [true, false, true] [])
        exact primW_codeQueryNS (Nat.zero_le N)
          (fun off hoff => ⟨nwSerCodeS_length S0 regX off,
            sp_nwSerCodeS S0 regX off (by omega) hwLe
              (sp_sidChalSer S regQ_ge13 [true, false, true] [] (off + 5)
                (by dsimp only [NSerS.ofNSerI] at hoff; omega))⟩)
          (fun off hoff => sp_zeroLenGuardBlk h17 hoff)
          (fun off hoff => sp_ctlClampDesCode hw0 h512 hwN h8ell off hoff)
      · simp +zeta only [cliHop1QueryCodeTotal]
        let S0 := cliSessIdxSer (ℓ := ℓ) (Pt := X25519Pt) w .tr
        exact primW_codeQueryNS (Nat.zero_le N)
          (fun off hoff => ⟨nwSerCodeS_length S0 regX off,
            sp_nwSerCodeS S0 regX off (by omega) hwLe
              (sp_cliSessIdxSer .tr (off + 5) (by omega))⟩)
          (fun off hoff => sp_zeroLenGuardBlk hcapS hoff)
          (fun off hoff => sp_sLayKDesCode_total hw0 h512 hwLe hkPt h8ell (.opt (B 32))
            (adm_noTbl _ rfl) off hoff)
      · simp +zeta only [cliHop1QueryCodeTotal]
        let S0 := cliSessIdxSer (ℓ := ℓ) (Pt := X25519Pt) w .ch
        exact primW_codeQueryNS (Nat.zero_le N)
          (fun off hoff => ⟨nwSerCodeS_length S0 regX off,
            sp_nwSerCodeS S0 regX off (by omega) hwLe
              (sp_cliSessIdxSer .ch (off + 5) (by omega))⟩)
          (fun off hoff => sp_zeroLenGuardBlk hcapS hoff)
          (fun off hoff => sp_sLayKDesCode_total hw0 h512 hwLe hkPt h8ell (.opt (B 32))
            (adm_noTbl _ rfl) off hoff)
      · simp +zeta only [cliHop1QueryCodeTotal]
        let S0 := cliSessIdxSer (ℓ := ℓ) (Pt := X25519Pt) w .dl
        exact primW_codeQueryNS (Nat.zero_le N)
          (fun off hoff => ⟨nwSerCodeS_length S0 regX off,
            sp_nwSerCodeS S0 regX off (by omega) hwLe
              (sp_cliSessIdxSer .dl (off + 5) (by omega))⟩)
          (fun off hoff => sp_zeroLenGuardBlk hcapS hoff)
          (fun off hoff => sp_rrClampDesCode hw0 h512 hwLe h8ell off hoff)
      · simp +zeta only [cliHop1QueryCodeTotal]
        let S0 := cliSessIdxSer (ℓ := ℓ) (Pt := X25519Pt) w .ij
        exact primW_codeQueryNS (Nat.zero_le N)
          (fun off hoff => ⟨nwSerCodeS_length S0 regX off,
            sp_nwSerCodeS S0 regX off (by omega) hwLe
              (sp_cliSessIdxSer .ij (off + 5) (by omega))⟩)
          (fun off hoff => sp_zeroLenGuardBlk hcapS hoff)
          (fun off hoff => sp_rrClampDesCode hw0 h512 hwLe h8ell off hoff)
      · simp +zeta only [cliHop1QueryCodeTotal]
        let S0 := cliSessIdxSer (ℓ := ℓ) (Pt := X25519Pt) w .cr
        exact primW_codeQueryNS (Nat.zero_le N)
          (fun off hoff => ⟨nwSerCodeS_length S0 regX off,
            sp_nwSerCodeS S0 regX off (by omega) hwLe
              (sp_cliSessIdxSer .cr (off + 5) (by omega))⟩)
          (fun off hoff => sp_zeroLenGuardBlk hcapS hoff)
          (fun off hoff => ⟨optBaseTailDesCode_length w off,
            sp_optBaseTailDesCode (by omega) hwLe (by unfold optBaseTailDesLen at hoff; omega)⟩)
    · exact hStub

/-- Concrete `CliHop1QueryCodecSpec S ℓ w hwWin` built on `cliHop1QueryCodeTotal` at
`capS := 18 * ℓ + 2 ^ 26` (`ℓ < 10 ^ 6`). -/
@[expose] noncomputable def cliHop1QueryCodecSpecTotal (S : Setup) (ℓ w : ℕ)
    (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) :
    CliHop1QueryCodecSpec S ℓ w hwWin where
  A := cliHop1AnsPred S ℓ w (hwPos hwWin) (18 * ℓ + 2 ^ 26)
  qc := cliHop1QueryCodeTotal S ℓ w (hwPos hwWin) (hwFour hwWin) (18 * ℓ + 2 ^ 26)
  qc_ok := cliHop1QueryCodeTotal_okOn (hwFour hwWin) hwWin.2 le_rfl
  qc_w := cliHop1QueryCodeTotal_queryW (hwFour hwWin) (by norm_num)
    (by have := hwWin.2; omega) (by norm_num; omega) (by norm_num; omega)
  qc_l := cliHop1QueryCodeTotal_queryLOn S ℓ w (hwPos hwWin) (hwFour hwWin) (18 * ℓ + 2 ^ 26)
  qc_r := cliHop1QueryCodeTotal_queryR (by decide) S ℓ w (hwPos hwWin) (hwFour hwWin)
    (18 * ℓ + 2 ^ 26)
  honest_to_A := cliHop1AnsPred_of_hop1HonestW S ℓ w (hwPos hwWin) hwWin.1 le_rfl

/-- `Hop1AnsPredSpec`-shaped 7-tag answer bounds for `cliHop1AnsPred S ℓ w hw0 (18 * ℓ + 2 ^ 26)`. -/
theorem cliHop1AnsPred_bounds (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) :
    let A := cliHop1AnsPred S ℓ w hw0 (18 * ℓ + 2 ^ 26)
    (∀ x y, A (.inl (.inr (.inr .ki))) x y →
      (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := X25519Pt) y)).length ≤ 2 ^ 17) ∧
    (∀ x y, A (.inl (.inr (.inr .ctl))) x y →
      (BitCodec.encode (α := Option ℕ) y).length ≤ 2 * w + 3) ∧
    (∀ x y, A (.inl (.inr (.inr .tr))) x y →
      (BitCodec.encode (α := Option Bytes) y).length ≤ 18 * ℓ + 2 ^ 26) ∧
    (∀ x y, A (.inl (.inr (.inr .ch))) x y →
      (BitCodec.encode (α := Option Bytes) y).length ≤ 18 * ℓ + 2 ^ 26) ∧
    (∀ x y, A (.inl (.inr (.inr .dl))) x y →
      (BitCodec.encode (y.map (recvResultDec (ℓ := ℓ) (Pt := X25519Pt)))).length ≤
        18 * ℓ + 2 ^ 26 ∧
      rrFitsW w (y.map (recvResultDec (ℓ := ℓ) (Pt := X25519Pt)))) ∧
    (∀ x y, A (.inl (.inr (.inr .ij))) x y →
      (BitCodec.encode (y.map (recvResultDec (ℓ := ℓ) (Pt := X25519Pt)))).length ≤
        18 * ℓ + 2 ^ 26 ∧
      rrFitsW w (y.map (recvResultDec (ℓ := ℓ) (Pt := X25519Pt)))) ∧
    (∀ x y, A (.inl (.inr (.inr .cr))) x y →
      (BitCodec.encode (α := Option (_root_.CryptoGames.LibsignalSession.GhostState Bytes)) y).length ≤
        18 * ℓ + 2 ^ 26) :=
  ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
    fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

private theorem cliSessIdxSer_time_le_local {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ)
    (gS : E2ESessionTag)
    (ix : (Ty.prod .nat ((e2eSessionTargetIface ℓ Pt).dom gS)).denote) :
    (cliSessIdxSer (ℓ := ℓ) (Pt := Pt) w gS).time ix ≤
      48 * ((cliSessIdxSer (ℓ := ℓ) (Pt := Pt) w gS).bits ix).length + 300 := by
  rcases ix with ⟨i, x'⟩
  have h1 := flatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13 .nat rfl [false] i
  have hc1 := flatTimeConst_le_B (S := atomicSig ℓ Pt) .nat [false]
  change (nserNat (w := w) (enc := Computational.Proofs.WordRAM.Native.PqLay.aEnc ℓ Pt)
      regQ_ge13 [false]).time i ≤
    48 * ((nserNat (w := w) (enc := Computational.Proofs.WordRAM.Native.PqLay.aEnc ℓ Pt)
      regQ_ge13 [false]).bits i).length + flatTimeConst (S := atomicSig ℓ Pt) .nat [false] at h1
  dsimp only [List.length_cons, List.length_nil, noTblConstB] at hc1
  have h2 := flatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13
    ((e2eSessionTargetIface ℓ Pt).dom gS) (e2eSessDom_tyFlat gS) [true] x'
  have hc2 := flatTimeConst_le_B (S := atomicSig ℓ Pt) ((e2eSessionTargetIface ℓ Pt).dom gS)
    [true]
  cases gS <;>
    { dsimp only [e2eSessionTargetIface, PlainT, BV512, B, List.length_cons, List.length_nil,
        noTblConstB] at h2 hc2
      dsimp only [cliSessIdxSer, nsersProd, NSerS.ofNSerI, nserPrefixed, e2eSessChalPrefix,
        e2eSessionTargetIface, PlainT, BV512, B]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega }

private theorem keyIndRespLay_slope_const_le (ℓ : ℕ) (Pt : Type) :
    laySlopeAll (keyIndRespLay ℓ Pt) ≤ 250 ∧ layConstAll (keyIndRespLay ℓ Pt) ≤ 10000 := by
  dsimp only [keyIndRespLay,
    Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.keyIndRespChain,
    Computational.Proofs.WordRAM.Native.PqLay.pbLay, _root_.ReductionDsl.bundleT,
    _root_.ReductionDsl.hdrT, _root_.ReductionDsl.drKeyT, _root_.ReductionDsl.dhSecretsT,
    _root_.ReductionDsl.PB, _root_.ReductionDsl.PU32, sLay,
    Computational.Proofs.WordRAM.Native.SessLay.aFrame, Option.getD, laySlopeAll, tagSlopeAll,
    layConstAll, tagConstAll, layK, Computational.Proofs.WordRAM.Native.LeafSpec.Frame.size]
  decide

/-- `Hop1QueryXQSpec`-shaped `XQ` bounds for `cliHop1QueryCodeTotal` at `capS := 18 * ℓ + 2 ^ 26`. -/
theorem cliHop1QueryCodeTotal_xq_bounds (S : Setup) (ℓ w : ℕ) (hwWin : RAMWordWindow w) :
    let hw0 := hwPos hwWin
    let qc := cliHop1QueryCodeTotal S ℓ w hw0 (hwFour hwWin) (18 * ℓ + 2 ^ 26)
    let Bij := adapterWireBijR S ℓ w hw0
    let capS := 18 * ℓ + 2 ^ 26
    (∀ x, qc.XQ (.inl (.inr (.inr .ki))) x ≤
      97 * (BitCodec.encode (Bij.toQ (.inl (.inr (.inr .ki))) x)).length + 60000000) ∧
    (∀ g, (@hop1ActiveTag S ℓ w hw0) g → ∀ x,
      qc.XQ g x ≤ 130 * (BitCodec.encode (Bij.toQ g x)).length + 390 * capS + 60000000) := by
  intro hw0 qc Bij capS
  have hw192 : w ≤ 192 := hwWin.2
  have hKi : ∀ x, qc.XQ (.inl (.inr (.inr .ki))) x ≤
      97 * (BitCodec.encode (Bij.toQ (.inl (.inr (.inr .ki))) x)).length + 60000000 := by
    intro x
    have ht := keyIndChalSer_time_le (ℓ := ℓ) (Pt := X25519Pt) S w regQ_ge13
      [true, false, false] x
    have hb : ((keyIndChalSer (ℓ := ℓ) (Pt := X25519Pt) S w regQ_ge13 [true, false, false]).bits
        x).length = (BitCodec.encode (Bij.toQ (.inl (.inr (.inr .ki))) x)).length :=
      (congrArg List.length
        (keyIndChalSer_bits (ℓ := ℓ) (Pt := X25519Pt) S w regQ_ge13 [true, false, false] x)).trans
        rfl
    obtain ⟨hSlp, hCst⟩ := keyIndRespLay_slope_const_le ℓ X25519Pt
    rw [hb] at ht
    dsimp only [Bij] at ht
    dsimp only [qc, Bij, cliHop1QueryCodeTotal, NSerS.ofNSerI, ndesSlopeAllTD]
    have hmul : (laySlopeAll (keyIndRespLay ℓ X25519Pt) + 2) * 2 ^ 17 ≤ 252 * 2 ^ 17 :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  refine ⟨hKi, fun g hg x => ?_⟩
  rcases g with (⟨_, _⟩ | (s | g0)) | _
  · exact hg.elim
  · exact nomatch s
  · rcases g0 with _ | _ | _ | _ | _ | _ | _
    · have hk := hKi x; omega
    · have ht := sidChalSer_time_le (ℓ := ℓ) (Pt := X25519Pt) S w regQ_ge13
        [true, false, true] (π := []) (by decide) x
      have hb : ((sidChalSer (ℓ := ℓ) (Pt := X25519Pt) S w regQ_ge13 [true, false, true] []).bits
          x).length = (BitCodec.encode (Bij.toQ (.inl (.inr (.inr .ctl))) x)).length :=
        (congrArg List.length
          (sidChalSer_bits (ℓ := ℓ) (Pt := X25519Pt) S w regQ_ge13 [true, false, true] [] x)).trans
          rfl
      have hK := layK_sLay_le ℓ X25519Pt (.opt .nat) (adm_noTbl _ rfl)
      have hKB : layKB (.opt (Ty.nat (S := atomicSig ℓ X25519Pt))) ≤ 100 := by
        dsimp only [layKB]; omega
      have hmin : min (2 ^ 17) (2 * w + 3) ≤ 2 * w + 3 := Nat.min_le_right _ _
      have hnd := ndesTD_mono (sLay ℓ X25519Pt (.opt .nat) (adm_noTbl _ rfl)) w hmin
      rw [hb] at ht
      dsimp only [Bij] at ht
      dsimp only [qc, Bij, capS, cliHop1QueryCodeTotal, NSerS.ofNSerI, ctlClampTD] at hnd ⊢
      have hmul : (layK (sLay ℓ X25519Pt (.opt .nat) (adm_noTbl _ rfl)) + 1) * (2 * w + 3 + 1) ≤
          101 * 390 := Nat.mul_le_mul (by omega) (by omega)
      unfold ndesTD at hnd ⊢
      omega
    · have ht := cliSessIdxSer_time_le_local (ℓ := ℓ) (Pt := X25519Pt) w .tr x
      have hb : (cliSessIdxSer (ℓ := ℓ) (Pt := X25519Pt) w .tr).bits x =
          BitCodec.encode (⟨.inl (.inr (.inr .tr)), x⟩ :
            Σ g' : (adapterCompileIfaceR S ℓ w hw0).Tag,
              ((adapterCompileIfaceR S ℓ w hw0).dom g').denote) :=
        (cliSessIdxSer_bits (ℓ := ℓ) (Pt := X25519Pt) w .tr x).trans
          (by rcases x with ⟨i, p, m, r⟩; rfl)
      have hEqQ : (BitCodec.encode (⟨.inl (.inr (.inr .tr)), x⟩ :
          Σ g' : (adapterCompileIfaceR S ℓ w hw0).Tag,
            ((adapterCompileIfaceR S ℓ w hw0).dom g').denote)).length =
          (BitCodec.encode (Bij.toQ (.inl (.inr (.inr .tr))) x)).length := rfl
      have hK := layK_sLay_le ℓ X25519Pt (.opt (B 32)) (adm_noTbl _ rfl)
      have hKB : layKB (.opt (B (ℓ := ℓ) (Pt := X25519Pt) 32)) ≤ 200 := by
        dsimp only [B, layKB]; omega
      dsimp only [qc, Bij, capS, cliHop1QueryCodeTotal, ndesTD] at hEqQ ⊢
      rw [hb] at ht
      have hmul : (layK (sLay ℓ X25519Pt (.opt (B 32)) (adm_noTbl _ rfl)) + 1) *
          (18 * ℓ + 2 ^ 26 + 1) ≤ 201 * (18 * ℓ + 2 ^ 26 + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    · have ht := cliSessIdxSer_time_le_local (ℓ := ℓ) (Pt := X25519Pt) w .ch x
      have hb : (cliSessIdxSer (ℓ := ℓ) (Pt := X25519Pt) w .ch).bits x =
          BitCodec.encode (⟨.inl (.inr (.inr .ch)), x⟩ :
            Σ g' : (adapterCompileIfaceR S ℓ w hw0).Tag,
              ((adapterCompileIfaceR S ℓ w hw0).dom g').denote) :=
        (cliSessIdxSer_bits (ℓ := ℓ) (Pt := X25519Pt) w .ch x).trans
          (by rcases x with ⟨i, p, m0, m1, r⟩; rfl)
      have hEqQ : (BitCodec.encode (⟨.inl (.inr (.inr .ch)), x⟩ :
          Σ g' : (adapterCompileIfaceR S ℓ w hw0).Tag,
            ((adapterCompileIfaceR S ℓ w hw0).dom g').denote)).length =
          (BitCodec.encode (Bij.toQ (.inl (.inr (.inr .ch))) x)).length := rfl
      have hK := layK_sLay_le ℓ X25519Pt (.opt (B 32)) (adm_noTbl _ rfl)
      have hKB : layKB (.opt (B (ℓ := ℓ) (Pt := X25519Pt) 32)) ≤ 200 := by
        dsimp only [B, layKB]; omega
      dsimp only [qc, Bij, capS, cliHop1QueryCodeTotal, ndesTD] at hEqQ ⊢
      rw [hb] at ht
      have hmul : (layK (sLay ℓ X25519Pt (.opt (B 32)) (adm_noTbl _ rfl)) + 1) *
          (18 * ℓ + 2 ^ 26 + 1) ≤ 201 * (18 * ℓ + 2 ^ 26 + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    · have ht := cliSessIdxSer_time_le_local (ℓ := ℓ) (Pt := X25519Pt) w .dl x
      have hb : (cliSessIdxSer (ℓ := ℓ) (Pt := X25519Pt) w .dl).bits x =
          BitCodec.encode (⟨.inl (.inr (.inr .dl)), x⟩ :
            Σ g' : (adapterCompileIfaceR S ℓ w hw0).Tag,
              ((adapterCompileIfaceR S ℓ w hw0).dom g').denote) :=
        (cliSessIdxSer_bits (ℓ := ℓ) (Pt := X25519Pt) w .dl x).trans
          (by rcases x with ⟨i, p, c⟩; rfl)
      have hEqQ : (BitCodec.encode (⟨.inl (.inr (.inr .dl)), x⟩ :
          Σ g' : (adapterCompileIfaceR S ℓ w hw0).Tag,
            ((adapterCompileIfaceR S ℓ w hw0).dom g').denote)).length =
          (BitCodec.encode (Bij.toQ (.inl (.inr (.inr .dl))) x)).length := rfl
      have hK := layK_sLay_le ℓ X25519Pt (.opt recvResultT) (adm_noTbl _ rfl)
      have hKB : layKB (.opt (recvResultT (ℓ := ℓ) (Pt := X25519Pt))) ≤ 350 := by
        dsimp only [recvResultT, PlainT, B, layKB]; omega
      dsimp only [qc, Bij, capS, cliHop1QueryCodeTotal, rrClampTD, ndesTD] at hEqQ ⊢
      rw [hb] at ht
      have hmul : (layK (sLay ℓ X25519Pt (.opt recvResultT) (adm_noTbl _ rfl)) + 1) *
          (18 * ℓ + 2 ^ 26 + 1) ≤ 351 * (18 * ℓ + 2 ^ 26 + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    · have ht := cliSessIdxSer_time_le_local (ℓ := ℓ) (Pt := X25519Pt) w .ij x
      have hb : (cliSessIdxSer (ℓ := ℓ) (Pt := X25519Pt) w .ij).bits x =
          BitCodec.encode (⟨.inl (.inr (.inr .ij)), x⟩ :
            Σ g' : (adapterCompileIfaceR S ℓ w hw0).Tag,
              ((adapterCompileIfaceR S ℓ w hw0).dom g').denote) :=
        (cliSessIdxSer_bits (ℓ := ℓ) (Pt := X25519Pt) w .ij x).trans
          (by rcases x with ⟨i, p, c⟩; rfl)
      have hEqQ : (BitCodec.encode (⟨.inl (.inr (.inr .ij)), x⟩ :
          Σ g' : (adapterCompileIfaceR S ℓ w hw0).Tag,
            ((adapterCompileIfaceR S ℓ w hw0).dom g').denote)).length =
          (BitCodec.encode (Bij.toQ (.inl (.inr (.inr .ij))) x)).length := rfl
      have hK := layK_sLay_le ℓ X25519Pt (.opt recvResultT) (adm_noTbl _ rfl)
      have hKB : layKB (.opt (recvResultT (ℓ := ℓ) (Pt := X25519Pt))) ≤ 350 := by
        dsimp only [recvResultT, PlainT, B, layKB]; omega
      dsimp only [qc, Bij, capS, cliHop1QueryCodeTotal, rrClampTD, ndesTD] at hEqQ ⊢
      rw [hb] at ht
      have hmul : (layK (sLay ℓ X25519Pt (.opt recvResultT) (adm_noTbl _ rfl)) + 1) *
          (18 * ℓ + 2 ^ 26 + 1) ≤ 351 * (18 * ℓ + 2 ^ 26 + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    · have ht := cliSessIdxSer_time_le_local (ℓ := ℓ) (Pt := X25519Pt) w .cr x
      have hb : (cliSessIdxSer (ℓ := ℓ) (Pt := X25519Pt) w .cr).bits x =
          BitCodec.encode (⟨.inl (.inr (.inr .cr)), x⟩ :
            Σ g' : (adapterCompileIfaceR S ℓ w hw0).Tag,
              ((adapterCompileIfaceR S ℓ w hw0).dom g').denote) :=
        (cliSessIdxSer_bits (ℓ := ℓ) (Pt := X25519Pt) w .cr x).trans
          (by rcases x with ⟨i, p⟩; rfl)
      have hEqQ : (BitCodec.encode (⟨.inl (.inr (.inr .cr)), x⟩ :
          Σ g' : (adapterCompileIfaceR S ℓ w hw0).Tag,
            ((adapterCompileIfaceR S ℓ w hw0).dom g').denote)).length =
          (BitCodec.encode (Bij.toQ (.inl (.inr (.inr .cr))) x)).length := rfl
      dsimp only [qc, Bij, capS, cliHop1QueryCodeTotal, optBaseTailTD] at hEqQ ⊢
      rw [hb] at ht
      omega
  · exact hg.elim

/-- `CliHop1Inst`-typed `QueryCodeOKOnHT` corollary for `cliHop1QueryCodecSpecTotal`. -/
theorem cliHop1QueryCodeTotal_okOnHT_inst (S : Setup) (ℓ w : ℕ) (hwWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6) {B_cost : ℕ} :
    let hw0 := hwPos hwWin
    let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
    let ansW := ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
      (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)
    QueryCodeOKOnHT (O := atomicPureOps ℓ X25519Pt)
      (ShortAnsAt (wireSpec (CliHop1Inst.adapterCompileIfaceR S ℓ w hw0))
        (ansW ∘ (CliHop1Inst.adapterWireIsoR S ℓ w hw0).toQ))
      w RAMMacros.none (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A B_cost
      (@CliHop1Inst.hop1ActiveTag S ℓ w hw0) qcSpec.qc :=
  cliHop1QueryCodeTotal_okOnHT_wire (hwFour hwWin) hwWin.2 le_rfl

/-- `CliHop1Inst`-typed `QueryCodeCanonOn` corollary for `cliHop1QueryCodecSpecTotal`. -/
theorem cliHop1QueryCodeTotal_canonOn_inst (S : Setup) (ℓ w : ℕ) (hwWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6) {B_cost : ℕ}
    (Q : ∀ g : (CliHop1Inst.adapterCompileIfaceR S ℓ w (hwPos hwWin)).Tag,
      ((CliHop1Inst.adapterCompileIfaceR S ℓ w (hwPos hwWin)).dom g).denote → Prop)
    (qBufOK : ℕ → List Bool → Prop)
    (hBuf : ∀ g, (@CliHop1Inst.hop1ActiveTag S ℓ w (hwPos hwWin)) g → ∀ x, Q g x →
      qBufOK (BitCodec.encode
          (⟨g, x⟩ : (wireSpec (CliHop1Inst.adapterCompileIfaceR S ℓ w (hwPos hwWin))).Domain)).length
        (BitCodec.encode
          (⟨g, x⟩ : (wireSpec (CliHop1Inst.adapterCompileIfaceR S ℓ w (hwPos hwWin))).Domain))) :
    let hw0 := hwPos hwWin
    let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
    let ansW := ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
      (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)
    QueryCodeCanonOn (O := atomicPureOps ℓ X25519Pt)
      (ShortAnsAt (wireSpec (CliHop1Inst.adapterCompileIfaceR S ℓ w hw0))
        (ansW ∘ (CliHop1Inst.adapterWireIsoR S ℓ w hw0).toQ))
      Q qBufOK w (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A B_cost
      (@CliHop1Inst.hop1ActiveTag S ℓ w hw0) qcSpec.qc :=
  cliHop1QueryCodeTotal_canonOn_wire (hwFour hwWin) hwWin.2 le_rfl Q qBufOK hBuf

/-- `CliHop1Inst`-typed `TotalPrimOKC` corollary for `cliHop1QueryCodecSpecTotal`. -/
theorem cliHop1QueryCodeTotal_totalOn_inst (S : Setup) (ℓ w : ℕ) (hwWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6) {B_cost : ℕ} :
    let hw0 := hwPos hwWin
    let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
    let ansW := ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
      (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)
    ∀ g, (@CliHop1Inst.hop1ActiveTag S ℓ w hw0) g →
      TotalPrimOKC (O := atomicPureOps ℓ X25519Pt)
        (ShortAnsAt (wireSpec (CliHop1Inst.adapterCompileIfaceR S ℓ w hw0))
          (ansW ∘ (CliHop1Inst.adapterWireIsoR S ℓ w hw0).toQ))
        w (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A
        (qcSpec.qc.gQ g) (qcSpec.qc.lQ g) (qcSpec.qc.rQ g)
        (fun _ => Comp.query g (.var .zero))
        (fun x => B_cost * (CliHop1Inst.adapterCompileIfaceR S ℓ w hw0).qCost g +
          qcSpec.qc.XQ g x) :=
  cliHop1QueryCodeTotal_totalOn_wire (hwFour hwWin) hwWin.2 le_rfl

end TotalQueryCodec

/-! ## §4. Re-exported `SimpleComp` & `TotalPhase` Aliases -/

abbrev SimpleComp {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t) : Prop :=
  Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.SimpleComp c

end Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal
