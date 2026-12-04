/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.HaltedStartSessionSim  -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge  -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.OpQuery  -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.OpQueryE2EBij  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CodeSize  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CodeSizeCompile  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CodeSizeDepth  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompCompile  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileRed  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileRed2  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.ExprCompile  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.ExtAssembleC  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Interface  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.ReSamp  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedClose  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindCostInst  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.Inst1  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.Inst2  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.Desc  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.CodeSizeComp
import Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.CompileSim2
import Computational.Proofs.WordRAM.Compile.DescBits
import Computational.Proofs.WordRAM.Compile.InlineBeConvOps
import Computational.Proofs.WordRAM.Compile.InlineBlobEq
import Computational.Proofs.WordRAM.Compile.InlineBv512Lit
import Computational.Proofs.WordRAM.Compile.InlineBvXor
import Computational.Proofs.WordRAM.Compile.InlineBytesAppend
import Computational.Proofs.WordRAM.Compile.InlineBytesLt
import Computational.Proofs.WordRAM.Compile.InlineBytesOps
import Computational.Proofs.WordRAM.Compile.InlineCheckShortCt
import Computational.Proofs.WordRAM.Compile.InlineConvOps
import Computational.Proofs.WordRAM.Compile.InlineDeconvOps
import Computational.Proofs.WordRAM.Compile.InlineFinVal
import Computational.Proofs.WordRAM.Compile.InlineFixedLitOps
import Computational.Proofs.WordRAM.Compile.InlineGhostStateSplit
import Computational.Proofs.WordRAM.Compile.InlineKeyDeserOps
import Computational.Proofs.WordRAM.Compile.InlineKeySerOps
import Computational.Proofs.WordRAM.Compile.InlineLitBnd
import Computational.Proofs.WordRAM.Compile.InlineLitOps
import Computational.Proofs.WordRAM.Compile.InlineOps
import Computational.Proofs.WordRAM.Compile.InlineParsePreKey
import Computational.Proofs.WordRAM.Compile.InlinePartneredInner
import Computational.Proofs.WordRAM.Compile.InlinePlainOps
import Computational.Proofs.WordRAM.Compile.InlineScalarOps
import Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse
import Computational.Proofs.WordRAM.Compile.InlineSplitWhisperOps
import Computational.Proofs.WordRAM.Compile.InlineSpqrAssemble
import Computational.Proofs.WordRAM.Compile.InlineSpqrPreamble
import Computational.Proofs.WordRAM.Compile.InlineSpqrStateJoin
import Computational.Proofs.WordRAM.Compile.InlineTblBnd
import Computational.Proofs.WordRAM.Compile.InlineVarintOps
import Computational.Proofs.WordRAM.Compile.InlineWireInner
import Computational.Proofs.WordRAM.Compile.InlineWordConvExtra
import Computational.Proofs.WordRAM.Compile.InlineWordOps
import Computational.Proofs.WordRAM.Compile.InlineWordOps2
import Computational.Proofs.WordRAM.Compile.InlineWrapPreKey
import Computational.Proofs.WordRAM.Compile.InlineWrapWhisper
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.LoopBaseExt
import Computational.Proofs.WordRAM.Compile.LoopBaseW
import Computational.Proofs.WordRAM.Compile.PqSampR
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Compile.QueryGN
import Computational.Proofs.WordRAM.Compile.Templates.BitCopy
import Computational.Proofs.WordRAM.Compile.Templates.BlobEqW
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.Compile.Templates.ConvLoop
import Computational.Proofs.WordRAM.Compile.Templates.DeconvLoop
import Computational.Proofs.WordRAM.Compile.Templates.Scalar
import Computational.Proofs.WordRAM.Compile.UnifSamp
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompCaps
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain
import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPCCapsChain
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers
import Computational.Proofs.WordRAM.Form1.KindFuel
import Computational.Proofs.WordRAM.Form1.ReSampModelLink
import Computational.Proofs.WordRAM.Form1.TargetRAMBudget
import Computational.Proofs.WordRAM.Native.DesI
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.PqPhaseCodec
import Computational.Proofs.WordRAM.Native.PqQuerySer
import Computational.Proofs.WordRAM.Native.SerI
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessQuerySer

/-!
# Tight `N₀ = 2 ^ 25` Compiler, Query-Codec, Phase-Wrapper, & Unlifted-AST `descBits` Bounds (`CompTightCompilerBounds`)

Untrusted, proofs only (`Computational/Proofs/`), zero modifications to `Specifications/` or
`Theorems/`. Replaces the loose uniform `C = 16384`, `Wop = 190000`, `434` bits/instr (`N = 2 ^ 193`)
`descBits ≤ 2 ^ 50` bounds with sharp per-op, per-query, shifted-threshold (`N₀ = 2 ^ 25`, `98`
bits/instr) bounds that hold **unconditionally for all `ℓ : ℕ` and `64 ≤ w ≤ 192`** under
`RAMWidthOK`:

1. **Per-op `compFullEMFInst` length & `N₀ = 2 ^ 25` wide-bit bounds (§1):**
   * `compOpLen` / `compOpW25` matching all 24 inline tables of `compFullEMFInst` (`plain*` ops pay
     `87 * 390 = 33,930` wide bits unconditionally for arbitrary `ℓ` with `9 * ℓ + 2 ≤ 2 ^ 193`).
2. **Per-tag query length & shifted `PrimWShift (2 ^ 25)` bounds (§2):**
   * `aOpQL` (`2600` on `.spqrChainFromVn`/`.spqrChainAddEpoch`, `1000` on all other `MPrim` ops),
     `1100` on all 5 `E2ESessionTag`s, `16000` on `.keyInd`.
   * `aOpQW` (`2340 + 117000` on `.aes256CbcDec`, `2340` on all other `MPrim` ops), `0` on `.keyInd`,
     `2340 + 234000` on `E2ESessionTag`s (unconditional for arbitrary `ℓ`).
3. **Shifted `compileComp` & `compilePhase` (`N₀ = 2 ^ 25`) bounds + `compNatRC` / `compNatRC2SaveQ` wrappers (§3):**
   * `compileComp_concreteExtCodeC_genW_shift` (`dummyEC` trick), `compilePhase_bits_25` (`66 + 98 * len + Wpc + Wcm`),
     and `wideSum (2 ^ 25) ≤ 1560`, `len ≤ 16000` on every phase wrapper of `compNatRC` and `compNatRC2SaveQ`.
4. **Unlifted-AST `uExprG` / `uCompG` upper bounds & `compLitW_liftC_le` (`≤ 6 * c.size`) (§4):**
   * Bounds `compNodes`, `compLen`, `compOpW + compQW`, `compSamps`, `compLitW` of the full
     `compUnInl ∘ Comp.inlR ∘ liftC ∘ reSampC` pipeline directly from the unlifted AST `uCompG`,
     plus structural invariance/commutation lemmas for `renExpr`/`renComp`/`castExpr`/`castComp`/
     `HaltedPrefixSubprogsAux.liftE2EExpr`/`HaltedDrSessionLifter.liftE2EExpr`/
     `HaltedPrefixSubprogsAux.liftSessionComp`/`HaltedDrSessionLifter.liftE2ECoinComp`.
5. **Master tight `descBits` theorems (§5):**
   * `kindTransducer_descBits_tight_of_uCompG`: `descBits ≤ 2 ^ 26`, `256 * d ≤ 2 ^ 34`,
     `250 * d + 2 ^ 18 ≤ 2 ^ 34`, `d ≤ 2 ^ 50`.
   * `prefixGuarded_descBits_tight_of_uCompG`: `descBits ≤ 2 ^ 28`, `256 * d ≤ 2 ^ 36`,
     `250 * d + 2 ^ 21 ≤ 2 ^ 36`, `d ≤ 2 ^ 50`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.CompTightCompilerBounds

open scoped BigOperators
open OracleSpec
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec OracleRAMTransducer RAMInstr RAMProgram
  RAMWidthOK RAMWordWindow TwoStageRAMTransducer natFieldBits ramProgramBits)
open _root_.ReductionDsl (AtomicPqxdhOp AtomicPureOp AtomicSpqrKemOp AtomicSymOp B BV128 BV256 BV512
  Comp CostedReduction E2ESessionTag Expr GameCodec Iface Ops PB PK PU32 PlainT PtT Sig
  TwoStageCostedReduction Ty U8 U32 U64 Var atomicE2EOps atomicPureOps atomicSig bits liftRen
  prefixCtxT recvResultT)
open _root_.SignalPqxdh (Primitives QueryBudget Setup keyIndSpec)
open _root_.SignalPqxdh.Security.Abstract (SpqrOutBounded)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (e2eTargetGameCodec)
open CryptoVerification.E2E.Abstract (ModelPrimBundle sessionIOBound)
open CryptoVerification.E2E.Costed (e2eOps e2eSig)
open CryptoVerification.E2E.RAM (BhG MPrimG ModelPrimArgs SessG modelRAMTime modelRAMTimeByKind)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftTy renComp
  renExpr wk1Comp wk1Expr wk1Ren)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR Iface.addRest OpQ OpQTbl RestQ SampQTbl
  TEmbed guardQ liftC liftE liftIface qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2eIface e2ePbTake e2eRawTbl e2eRest
  modelRawTbl pqxdhRawEntry pqxdhRawPost)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelE)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Compile.CodeSize (compLitW compNodes exprLitW exprNodes
  wideBits wideSum wideSum_append wideSum_cons)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (GenW SmallF SmallP genW_un offs_cons
  smallP_append sp_copyFin wideSum_of_smallP)
open Computational.Proofs.WordRAM.Compile.CodeSizeComp (ExtWC)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles (PrimW headD_zero_le sp_storeSlot_regX)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps ExtWOp compOpW
  compileExpr_genW_op exprOpW genW_mono_L)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (ExtR ExtRC compReq_le_nodes)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compLen compReq compileComp
  compileComp.compLen)
open Computational.Proofs.WordRAM.Compile.CompGen (codePrim)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compMFTbl compMFTbl0 compMFTbl0_bnd
  compPreKeyTbl compSz compSz_append_ge compSz_bytes_ge compSz_plain_ge compSz_spqrJoin_ge
  compSz_varint_ge compSz_wrapPreKey_ge compSz_wrapWhisper_ge loopBase_extR')
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode RedCode compilePhase
  compilePhase_length compileRed phaseProg)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2 compileRed2)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (compileRed2B)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode Gen exprLen)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryR SampCode SampR
  concreteExtCodeC concreteExtCodeC_extRC concreteExtCodeC_extWC)
open Computational.Proofs.WordRAM.Compile.InlineBlobEq (inlineE)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl withInlineE
  withInlineE_opLen_none withInlineE_opLen_some)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd orElse_some)
open Computational.Proofs.WordRAM.Compile.Interface (Slots numRegs regFp regHp)
open Computational.Proofs.WordRAM.Compile.LoopBaseExt (loopBase)
open Computational.Proofs.WordRAM.Compile.LoopBaseW (loopBase_extWOp)
open Computational.Proofs.WordRAM.Compile.Phase (regC regT regX)
open Computational.Proofs.WordRAM.Compile.PqSampR (atomicSampCodeR_L64)
open Computational.Proofs.WordRAM.Compile.Prims (storeSlot)
open Computational.Proofs.WordRAM.Compile.QueryG (regD regQ)
open Computational.Proofs.WordRAM.Compile.QueryGN (qSeg3N)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (copyFin_length)
open Computational.Proofs.WordRAM.Compile.UnifSamp (wordCap)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR_R atomicSampCodeR_W)
open Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer (bhQueryDesLen
  bhRespPairSer bhRespPairSer_len_le boolLayA boolLayA_layMaxK boolLayA_noList
  boolLayA_phaseDesLen boolPairLayA boolPairLayA_layMaxK boolPairLayA_noList
  boolPairLayA_phaseDesLen boolSerA compCdPC compFin2PC compFinishPC compHandlePC
  compHandlePC_size_wide compInitPC compNatRC compNatRC2SaveQ compPreSaveQPC
  compPreSaveQPC_size_wide compPreSumSer compPreSumSer_len_le compResPairPC
  compResPairPC_size_wide prefixCtxSerA prefixCtxSerA_len_le sp_boolSerA sp_prefixCtxSerA
  sp_unitSerA unitLayA unitLayA_layMaxK unitLayA_noList unitLayA_phaseDesLen unitSerA)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (NSerS codeQueryNS
  codeQueryNS_length compKindQueryCode e2eOpCod_adm e2eOpGuardCap e2eOpGuardCap_le_18ell_23
  e2eOpSer e2eOpSer_len_le e2eOpSer_stk_le e2eSessChalSer e2eSessChalSer_len_le frameMax
  isPow8E2EOp keyIndChalSer keyIndChalSer_len_le keyIndRespDesCode keyIndRespDesCode_length keyIndRespDesLen
  keyIndRespDesLen_le keyIndRespLay keyIndRespLay_frameMax_le layFrameMax ndesStaticLenB
  ndesStaticLen_sLayK_le ndes_len_eq_static nwSerCodeS nwSerCodeS_length optBaseTailDesCode
  optBaseTailDesCode_length optBaseTailDesLen pqxdhOpDomSer_len_le prefixLiftQueryCode ptWidth
  qSeg1S qSeg1S_length rrGuardBlk rrGuardBlk_length rrGuardLen sLayK sLayKDesCode
  sLayKDesCode_length sLayKDesLen sLayK_frameMax_le sessDomSer_len_le sp_e2eOpSer
  sp_e2eSessChalSer sp_keyIndChalSer sp_ndes_all sp_nwCode sp_nwSerCodeS sp_optBaseTailDesCode
  sp_qSeg1S sp_rrGuardBlk sp_wordBaseDesCode sp_zeroLenGuardBlk spqrAddEpochSer_len_le
  wordBaseDesCode
  wordBaseDesCode_length wordBaseDesLen zeroLenGuardBlk zeroLenGuardBlk_length)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds (atomicLitTbl_opSize_bounds
  compFullEMF_extBounds_193 nine_ell_le_of_ramWidthOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (mpArgsOfBundle)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (compExtraTblInst
  compExtraTblInst_bnd1600 compFullEMFInst compTwoOpsInst haltedKindWideTransducer)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat
  haltedPureKindRedSat haltedPurePrefixRed2Sat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindCostInst (kindNatRC)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (compKindQueryCode17
  compKindQueryCodecSpec17)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst
  (eighteen_ell_add_26_le_sessionIOBound extraTblOfTwoOps extraTblOfTwoOps_len extraTblOfTwoOps_req
  extraTblOfTwoOps_w fits_and_succ_le_193_of_ramWidthOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers (compNatFB compNatHB)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedClose (guardedRC2Of)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs (bundle32OkPureE
  guardPurePrefixRed2 haltedPurePrefixRed2Guarded qEncBundle32OkPureE)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour
  prefixLiftQueryCodecSpecInst ptWidth_eq_and_le)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindSampCode hwPos
  zeroStepAtZero zeroStepAtZero_descBits)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (isNonHmacE2EOp prefixSampCode)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsInlOp IsPureE2EOp compFullEMF
  compFullTbl compOpSizeCap compUnInl exprUnInl)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels withKindFuels2
  withKindFuels_descBits)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Desc (compSamps isPqMFTbl0Op
  natFieldBits_le_of_lt_two_pow ramProgramBits_le_44_wide wideSum_le_of_smallP)
open Computational.Proofs.WordRAM.Form1.TargetRAMBudget (withKindFuels2_descBits)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (natCdPC_size_wide natFin2PC_size_wide
  natFinishPC_size_wide natInitPC_size_wide)
open Computational.Proofs.WordRAM.Native.PqQuerySer (sp_qSeg3N)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl)
open Computational.Proofs.WordRAM.Native.SessQuerySer (regQ_ge13)

/-! ## §0. Numerical Field-Width Lemmas (`N₀ = 2 ^ 25`, `N = 2 ^ 193`) -/

section FieldBits

theorem natFieldBits_25_le : natFieldBits (2 ^ 25) ≤ 54 := by
  have h := natFieldBits_le_of_lt_two_pow (k := 26) (by norm_num : (2 : ℕ) ^ 25 < 2 ^ 26); omega

theorem natFieldBits_193_le : natFieldBits (2 ^ 193) ≤ 390 := by
  have h := natFieldBits_le_of_lt_two_pow (k := 194) (by norm_num : (2 : ℕ) ^ 193 < 2 ^ 194); omega

theorem wideBits_const_25_le_390 (r : Fin numRegs) {v : ℕ} (hv : v ≤ 2 ^ 193) :
    wideBits (2 ^ 25) (RAMInstr.const r v) ≤ 390 := by
  have hws := wideSum_le_of_smallP (N₀ := 2 ^ 25) (by norm_num : 15 ≤ (2 : ℕ) ^ 193)
    (by simp only [SmallP, SmallF, and_true]; exact hv : SmallP (2 ^ 193) [RAMInstr.const r v])
  have hnf := natFieldBits_193_le
  simp only [wideSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.length_singleton, Nat.one_mul, Nat.add_zero] at hws; omega

theorem wideSum_le_390_of_smallP_193 {p : List (RAMInstr numRegs)}
    (hp : SmallP (2 ^ 193) p) :
    wideSum (2 ^ 25) p ≤ p.length * 390 :=
  (wideSum_le_of_smallP (N₀ := 2 ^ 25) (by norm_num) hp).trans
    (Nat.mul_le_mul_left p.length natFieldBits_193_le)

end FieldBits

/-! ## §1. Exact Per-Op Length & `N₀ = 2 ^ 25` Wide-Bit Bounds on `compFullEMFInst` -/

section OpBounds

/-- Exact per-op instruction-length upper bound matching all 24 inline tables of `compFullEMFInst`. -/
@[expose] def compOpLen (o : AtomicPureOp) : ℕ :=
  match isPqMFTbl0Op o with
  | true => 48
  | false => match o with
    | .pbytesLit _ v | .bytesLit _ v => 14 + v.length
    | .pu32Lit _ | .u8Lit _ | .u32Lit _ | .u64Lit _ | .bv128Lit _ | .bv256Lit _ => 30
    | .bv512Lit _ => 71
    | .spqrAssembleMsg => 111
    | .spqrParsePreamble => 274
    | .wrapPreKeyWire => 1060
    | .ghostStateJoin | .ghostStateSplit => 2214
    | .wireInnerBytes | .parsePreKeyWire | .partneredInnerBytes | .spqrStateJoin
    | .signalMsgParse | .isValidSignalWire | .spqrStateSplit | .encodeSessionRecord => 4221
    | _ => 94

/-- Exact per-op `N₀ = 2 ^ 25` wide-bit upper bound matching all 24 inline tables of
`compFullEMFInst`, valid unconditionally for arbitrary `ℓ` with `9 * ℓ + 2 ≤ 2 ^ 193`. -/
@[expose] def compOpW25 (o : AtomicPureOp) : ℕ :=
  match isPqMFTbl0Op o with
  | true => 16
  | false => match o with
    | .pbytesLit _ v | .bytesLit _ v => 10 + 54 * v.length
    | .pu32Lit _ | .u8Lit _ | .u32Lit _ | .u64Lit _ | .bv128Lit _ | .bv256Lit _ | .bv512Lit _ => 1540
    | .spqrAssembleMsg => 62
    | .spqrParsePreamble | .ghostStateJoin | .ghostStateSplit
    | .spqrStateSplit | .encodeSessionRecord => 0
    | .plainDefault | .plainToBytes | .bytesToPlain | .fitPlain => 33930
    | .wireInnerBytes | .parsePreKeyWire | .partneredInnerBytes | .spqrStateJoin
    | .signalMsgParse | .isValidSignalWire => 29322
    | _ => 386

/-- Per-op length + `N₀ = 2 ^ 25` `GenW` package for an inline table on `atomicPureOps ℓ Pt`. -/
private structure OpBnd25 {ℓ : ℕ} {Pt : Type} (t : InlineTbl (atomicPureOps ℓ Pt)) : Prop where
  len_le : ∀ o io, t o = some io → ∀ la, io.len la ≤ la + compOpLen o
  genW : ∀ o io, t o = some io → ∀ ga la ra La,
    GenW (2 ^ 25) ga la ra La →
    GenW (2 ^ 25) (io.code ga la) (io.len la) (io.req ra) (compOpW25 o + La)

private theorem OpBnd25.orElse {ℓ : ℕ} {Pt : Type} {t₁ t₂ : InlineTbl (atomicPureOps ℓ Pt)}
    (h₁ : OpBnd25 t₁) (h₂ : OpBnd25 t₂) : OpBnd25 (t₁.orElse t₂) where
  len_le o io h la := (orElse_some h).elim (fun h1 => h₁.len_le o io h1 la) (fun h2 => h₂.len_le o io h2 la)
  genW o io h ga la ra La hA := (orElse_some h).elim (fun h1 => h₁.genW o io h1 ga la ra La hA) (fun h2 => h₂.genW o io h2 ga la ra La hA)

private theorem opBnd25_of_tblBnd {ℓ : ℕ} {Pt : Type} {t : InlineTbl (atomicPureOps ℓ Pt)}
    {X : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → ℕ}
    {R L : ℕ} {W : AtomicPureOp → ℕ}
    (hb : TblBnd t X R L (2 ^ 25) W)
    (hLW : ∀ o io, t o = some io → L ≤ compOpLen o ∧ W o ≤ compOpW25 o) : OpBnd25 t where
  len_le o io h la := (hb.len_le o io h la).trans (Nat.add_le_add_left (hLW o io h).1 la)
  genW o io h ga la ra La hA := genW_mono_L (hb.genW o io h ga la ra La hA) (Nat.add_le_add_right (hLW o io h).2 La)

local macro "tbl25!" hb:term "," tbl:term : term =>
  `(opBnd25_of_tblBnd $hb
    (fun o _ h => by cases o <;> simp only [$tbl:term, reduceCtorEq] at h <;> exact ⟨by dsimp only [compOpLen, isPqMFTbl0Op]; omega, by dsimp only [compOpW25, isPqMFTbl0Op]; omega⟩))

private theorem bits_capK_le_w {w k : ℕ} (hw : 0 < w) :
    bits (Compile.InlineBytesOps.capK w k) ≤ w := by
  have hlt : Compile.InlineBytesOps.capK w k < 2 ^ w := by
    unfold Compile.InlineBytesOps.capK; have := Nat.pow_pos (by decide : 0 < 2) (n := w); omega
  unfold bits
  have hlog : Nat.log 2 (Compile.InlineBytesOps.capK w k) < w := by
    by_cases h0 : Compile.InlineBytesOps.capK w k = 0
    · rw [h0, Nat.log_zero_right]; exact hw
    · exact (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) h0).mpr hlt
  omega

private theorem atomicPlainTbl_opBnd25 (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (w : ℕ) (hw : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : 9 * ℓ + 2 ≤ 2 ^ 193) :
    OpBnd25 (Compile.InlinePlainOps.atomicPlainTbl ℓ Pt w) := by
  have h25_15 : 15 ≤ (2 : ℕ) ^ 25 := by norm_num
  have hw25 : w ≤ 2 ^ 25 := hw192.trans (by norm_num)
  have h193_511 : 511 ≤ (2 : ℕ) ^ 193 := by norm_num
  have hw193 : w ≤ 2 ^ 193 := hw192.trans (by norm_num)
  have h25_193 : (2 : ℕ) ^ 25 ≤ 2 ^ 193 := by norm_num
  have hb0 := Compile.InlinePlainOps.atomicPlainTbl_bnd ℓ Pt w (by omega) h25_15 hw25
    (compSz ℓ Pt w) (compSz_plain_ge ℓ Pt w)
  have hW : ∀ (c : List (RAMInstr numRegs)) (l : ℕ), c.length = l → l ≤ 87 → SmallP (2 ^ 193) c →
      c.length = l ∧ wideSum (2 ^ 25) c ≤ 33930 := fun c l hl hle hp =>
    ⟨hl, (wideSum_le_390_of_smallP_193 hp).trans (by rw [hl]; omega)⟩
  refine ⟨fun o io h la => ?_, fun o io h ga la ra La hA => ?_⟩
  · have hl := hb0.len_le o io h la
    cases o <;> simp only [Compile.InlinePlainOps.atomicPlainTbl, reduceCtorEq] at h <;>
      exact hl.trans (by show la + 87 ≤ la + compOpLen _; dsimp only [compOpLen, isPqMFTbl0Op]; omega)
  · cases o <;> simp only [Compile.InlinePlainOps.atomicPlainTbl, reduceCtorEq, Option.some.injEq] at h <;> subst h
    · refine genW_un (rf := 2) (Lf := 33930) hA (fun _ dst oF hd ho => hW _ _ (Compile.InlinePlainOps.plainDefaultFin_length w ℓ dst oF) (by omega) (by
        have := Compile.Templates.ConvFin.wordsFor_le_self (w := w) (L := 8 * ℓ) (by omega)
        simp only [Compile.InlinePlainOps.plainDefaultFin, Compile.InlinePlainOps.plainDefaultSetup,
          Compile.InlinePlainOps.zeroLoop, Compile.InlinePlainOps.zeroBodyCode, Compile.Templates.ConvFin.closeCode,
          List.cons_append, List.nil_append, SmallP, SmallF, true_and, and_true]; omega))
        (by dsimp only [compOpW25, isPqMFTbl0Op]; omega)
    · refine genW_un (rf := 2) (Lf := 33930) hA (fun _ dst oF hd ho => hW _ _ (Compile.Templates.ConvFin.convFin_length w ℓ dst oF) (by omega) (by
        have := Compile.Templates.ConvFin.wordsFor_le_self (w := w) (L := 9 * ℓ + 1) (by omega)
        simp only [Compile.Templates.ConvFin.convFin, Compile.Templates.ConvFin.openCode,
          Compile.Templates.ConvLoop.convLoop, Compile.Templates.ConvLoop.cbodyCode, Compile.Templates.BitCopy.rdCode,
          Compile.Templates.ConvLoop.fixCode, Compile.Templates.BitCopy.wrCode, Compile.Templates.ConvLoop.step8Code,
          Compile.Templates.ConvFin.closeCode, List.cons_append, List.nil_append, SmallP, SmallF, true_and, and_true]; omega))
        (by dsimp only [compOpW25, isPqMFTbl0Op]; omega)
    · refine genW_un (rf := 2) (Lf := 33930) hA (fun _ dst oF hd ho => ?_) (by dsimp only [compOpW25, isPqMFTbl0Op]; omega)
      have hlen := Compile.InlinePlainOps.btpFin_length w ℓ dst oF
      by_cases hcond : 9 * ℓ + 1 < 2 ^ w
      · simp only [Compile.InlinePlainOps.btpFin, Compile.InlinePlainOps.btpLen, hcond, ↓reduceIte] at ho hlen ⊢
        exact hW _ _ hlen (by omega) (by
          have := Compile.Templates.ConvFin.wordsFor_le_self (w := w) (L := 8 * ℓ) (by omega)
          simp only [Compile.InlinePlainOps.btpSomeFin, Compile.InlinePlainOps.btpCheckCode,
            Compile.InlinePlainOps.btpValidArm, Compile.InlinePlainOps.btpValidSetup,
            Compile.Templates.DeconvLoop.deconvLoop, Compile.Templates.DeconvLoop.dbodyCode,
            Compile.Templates.BitCopy.rdCode, Compile.Templates.DeconvLoop.dfixCode,
            Compile.Templates.BitCopy.wrCode, Compile.Templates.DeconvLoop.dstepCode,
            Compile.Templates.ConvFin.closeCode, List.cons_append, List.nil_append, SmallP, SmallF, true_and, and_true]; omega)
      · simp only [Compile.InlinePlainOps.btpFin, Compile.InlinePlainOps.btpLen, hcond, ↓reduceIte] at hlen ⊢
        exact hW _ _ hlen (by omega) (by simp only [Compile.InlinePlainOps.btpNoneFin, SmallP, SmallF, true_and, and_true]; omega)
    · refine genW_un (rf := 2) (Lf := 33930) hA (fun _ dst oF hd ho => hW _ _ (Compile.Templates.DeconvLoop.deconvFin_length w ℓ dst oF) (by omega) (by
        have := Compile.Templates.ConvFin.wordsFor_le_self (w := w) (L := 8 * ℓ) (by omega)
        simp only [Compile.Templates.DeconvLoop.deconvFin, Compile.Templates.DeconvLoop.dopenCode,
          Compile.Templates.DeconvLoop.deconvLoop, Compile.Templates.DeconvLoop.dbodyCode,
          Compile.Templates.BitCopy.rdCode, Compile.Templates.DeconvLoop.dfixCode,
          Compile.Templates.BitCopy.wrCode, Compile.Templates.DeconvLoop.dstepCode,
          Compile.Templates.ConvFin.closeCode, List.cons_append, List.nil_append, SmallP, SmallF, true_and, and_true]; omega))
        (by dsimp only [compOpW25, isPqMFTbl0Op]; omega)

private theorem atomicLitTbl_opBnd25 (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w K : ℕ) (hw : 64 ≤ w) :
    OpBnd25 (Compile.InlineLitOps.atomicLitTbl ℓ Pt w K) where
  len_le o io h la := by
    have hb := (atomicLitTbl_opSize_bounds ℓ Pt w K hw (N := 2 ^ 25) (by norm_num) o io h).2.1 la
    cases o <;> simp only [Compile.InlineLitOps.atomicLitTbl, reduceCtorEq] at h <;>
      exact hb.trans (by dsimp only [atomicPureOps, AtomicPureOp.opSize, compOpLen, isPqMFTbl0Op]; omega)
  genW o io h ga la ra La hA := by
    have hb := (atomicLitTbl_opSize_bounds ℓ Pt w K hw (N := 2 ^ 25) (by norm_num) o io h).2.2 ga la ra La hA
    cases o <;> simp only [Compile.InlineLitOps.atomicLitTbl, reduceCtorEq] at h <;>
      exact genW_mono_L hb (by dsimp only [atomicPureOps, AtomicPureOp.opSize, compOpW25, isPqMFTbl0Op]; omega)

private theorem atomicBytesTbl_opBnd25 (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ) (hw : 64 ≤ w) (hw192 : w ≤ 192) :
    OpBnd25 (Compile.InlineBytesOps.atomicBytesTbl ℓ Pt w) := by
  have h15 : 15 ≤ (2 : ℕ) ^ 25 := by norm_num
  have hw25 : w ≤ 2 ^ 25 := hw192.trans (by norm_num)
  have hb0 := Compile.InlineBytesOps.atomicBytesTbl_bnd ℓ Pt w h15 hw25 (compSz ℓ Pt w) (compSz_bytes_ge ℓ Pt w)
  refine ⟨fun o io h la => ?_, fun o io h ga la ra La hA => ?_⟩
  · have hl := hb0.len_le o io h la
    cases o <;> simp only [Compile.InlineBytesOps.atomicBytesTbl, reduceCtorEq] at h <;>
      exact hl.trans (by dsimp only [compOpLen, isPqMFTbl0Op]; omega)
  · cases o <;> simp only [Compile.InlineBytesOps.atomicBytesTbl, reduceCtorEq, Option.some.injEq] at h <;> subst h
    all_goals first
      | exact genW_mono_L (Compile.InlineBytesOps.genW_cons h15 hw25 _ ga la ra La hA) (by dsimp only [compOpW25, isPqMFTbl0Op]; omega)
      | exact genW_mono_L (Compile.InlineBytesOps.genW_drop h15 hw25 ga la ra La hA) (by dsimp only [compOpW25, isPqMFTbl0Op]; omega)
      | exact genW_mono_L (Compile.InlineBytesOps.genW_cat h15 hw25 ga la ra La hA) (by dsimp only [compOpW25, isPqMFTbl0Op]; omega)
      | exact genW_mono_L (Compile.InlineBytesOps.genW_takeN h15 hw25 ga la ra La hA) (by dsimp only [compOpW25, isPqMFTbl0Op]; omega)
      | (rename_i n k; have hbk := (bits_capK_le_w (w := w) (k := k) (by omega)).trans hw192
         exact genW_mono_L (Compile.InlineBytesOps.genW_take h15 hw25 _ ga la ra La hA)
           (by dsimp only [compOpW25, isPqMFTbl0Op, Compile.InlineBytesOps.pbytesTakeKSpec, Compile.InlineBytesOps.bytesTakeKSpec]; omega))

private theorem atomicWrapWhisperTbl_opBnd25 (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ) (hw : 64 ≤ w) (hw192 : w ≤ 192) :
    OpBnd25 (Compile.InlineWrapWhisper.atomicWrapWhisperTbl ℓ Pt w) := by
  have h15 : 15 ≤ (2 : ℕ) ^ 25 := by norm_num
  have hw25 : w ≤ 2 ^ 25 := hw192.trans (by norm_num)
  have hb0 := Compile.InlineWrapWhisper.atomicWrapWhisperTbl_bnd ℓ Pt w h15 hw25 (compSz ℓ Pt w) (compSz_wrapWhisper_ge ℓ Pt w)
  refine ⟨fun o io h la => by cases o <;> simp only [Compile.InlineWrapWhisper.atomicWrapWhisperTbl, reduceCtorEq] at h
                              exact (hb0.len_le _ io h la).trans (by dsimp only [compOpLen, isPqMFTbl0Op]; omega),
          fun o io h ga la ra La hA => by
            cases o <;> simp only [Compile.InlineWrapWhisper.atomicWrapWhisperTbl, reduceCtorEq, Option.some.injEq] at h; subst h
            have hbk := (bits_capK_le_w (w := w) (k := (Compile.InlineWrapWhisper.wrapWhisperWireSpec ℓ Pt).k) (by omega)).trans hw192
            exact genW_mono_L (Compile.InlineWrapWhisper.genW_wrap_small h15 hw25
              (by show 1 + 2 * _root_.CryptoVerification.E2E.wireWhisper.toNat ≤ 15; decide) ga la ra La hA)
              (by dsimp only [Compile.InlineWrapWhisper.wrapWhisperWireSpec, compOpW25, isPqMFTbl0Op] at hbk ⊢; omega)⟩

private theorem atomicWrapPreKeyTbl_opBnd25 (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ) (hw : 64 ≤ w) (hw192 : w ≤ 192) :
    OpBnd25 (Compile.InlineWrapPreKey.atomicWrapPreKeyTbl ℓ Pt w) := by
  have h15 : 15 ≤ (2 : ℕ) ^ 25 := by norm_num
  have hw25 : w ≤ 2 ^ 25 := hw192.trans (by norm_num)
  have hb0 := Compile.InlineWrapPreKey.atomicWrapPreKeyTbl_bnd ℓ Pt w hw h15 hw25 (compSz ℓ Pt w) (compSz_wrapPreKey_ge ℓ Pt w)
  refine ⟨fun o io h la => by cases o <;> simp only [Compile.InlineWrapPreKey.atomicWrapPreKeyTbl, reduceCtorEq] at h
                              exact (hb0.len_le _ io h la).trans (by dsimp only [compOpLen, isPqMFTbl0Op]; omega),
          fun o io h ga la ra La hA => by
            cases o <;> simp only [Compile.InlineWrapPreKey.atomicWrapPreKeyTbl, reduceCtorEq, Option.some.injEq] at h; subst h
            have hbk := (bits_capK_le_w (w := w) (k := Compile.InlineWrapPreKey.preKeyCap ℓ) (by omega)).trans hw192
            exact genW_mono_L (Compile.InlineWrapPreKey.genW_wrapPreKey hw h15 hw25 ga la ra La hA)
              (by dsimp only [compOpW25, isPqMFTbl0Op]; omega)⟩

private theorem compPreKeyTbl_opBnd25 (ℓ : ℕ) (Pt : Type) (w : ℕ) (hw : 64 ≤ w) (hw192 : w ≤ 192) :
    OpBnd25 (compPreKeyTbl ℓ Pt w) := by
  have h15 : 15 ≤ (2 : ℕ) ^ 25 := by norm_num
  have hw25 : w ≤ 2 ^ 25 := hw192.trans (by norm_num)
  refine OpBnd25.orElse ?_ (OpBnd25.orElse ?_ (OpBnd25.orElse ?_ (OpBnd25.orElse ?_ ?_)))
  · exact tbl25! (Compile.InlineWireInner.atomicWireInnerTbl_bnd ℓ Pt w h15 hw25 (compSz ℓ Pt w) (fun _ => le_rfl)), Compile.InlineWireInner.atomicWireInnerTbl
  · exact tbl25! (Compile.InlineParsePreKey.atomicParsePreKeyTbl_bnd ℓ Pt w h15 hw25 (compSz ℓ Pt w) (fun _ => le_rfl)), Compile.InlineParsePreKey.atomicParsePreKeyTbl
  · exact tbl25! (Compile.InlinePartneredInner.atomicPartneredInnerTbl_bnd ℓ Pt w h15 hw25 (compSz ℓ Pt w) (fun _ => le_rfl)), Compile.InlinePartneredInner.atomicPartneredInnerTbl
  · exact tbl25! (Compile.InlineSpqrStateJoin.atomicSpqrStateJoinTbl_bnd ℓ Pt w hw h15 hw25 (compSz ℓ Pt w) (compSz_spqrJoin_ge ℓ Pt w)), Compile.InlineSpqrStateJoin.atomicSpqrStateJoinTbl
  · exact tbl25! (Compile.InlineSignalMsgParse.atomicSignalMsgParseTbl_bnd ℓ Pt w hw hw25 (compSz ℓ Pt w) (fun _ => le_rfl) (fun _ => le_rfl)), Compile.InlineSignalMsgParse.atomicSignalMsgParseTbl

private theorem compMFTbl0_isPq (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ) (o : AtomicPureOp)
    (io : InlineOp (atomicPureOps ℓ Pt) o) (h : compMFTbl0 ℓ Pt w o = some io) :
    isPqMFTbl0Op o = true := by
  rcases orElse_some h with h1 | h2
  · rcases orElse_some h1 with hB | hL
    · cases o <;> simp only [Compile.CompMFTable.compBlobEqTbl, Compile.InlineBlobEq.blobEqTbl,
        Compile.CompMFTable.compBlobEq?, Compile.Templates.BlobEqW.atomicPureBlobEq?,
        Option.map_none, Option.map_some, reduceCtorEq] at hB <;> rfl
    · rcases Compile.InlineWordOps2.atomicL1bTbl_cases ℓ Pt w o io hL with hW | hS | hE
      · cases o <;> simp only [Compile.InlineWordOps.atomicWordTbl, reduceCtorEq] at hW <;> rfl
      · cases o <;> simp only [Compile.InlineWordOps2.atomicScalarTbl, reduceCtorEq] at hS <;> rfl
      · cases o <;> simp only [Compile.InlineWordOps2.atomicScalarEqTbl, Compile.InlineBlobEq.blobEqTbl,
          Compile.InlineWordOps2.atomicScalarEq?, Option.map_none, Option.map_some, reduceCtorEq] at hE <;> rfl
  · rcases orElse_some h2 with hSW | h3
    · cases o <;> simp only [Compile.InlineScalarOps.atomicScalarWordTbl, reduceCtorEq] at hSW <;> rfl
    · rcases orElse_some h3 with hC | hX
      · cases o <;> simp only [Compile.InlineCheckShortCt.atomicCheckShortCtTbl, reduceCtorEq] at hC; rfl
      · cases o <;> simp only [Compile.InlineBvXor.atomicBvXorTbl, reduceCtorEq] at hX; rfl

private theorem compMFTbl_opBnd25 (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (w : ℕ) (hw : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : 9 * ℓ + 2 ≤ 2 ^ 193) :
    OpBnd25 (compMFTbl ℓ Pt w) := by
  have h15 : 15 ≤ (2 : ℕ) ^ 25 := by norm_num
  have hw25 : w ≤ 2 ^ 25 := hw192.trans (by norm_num)
  refine OpBnd25.orElse (OpBnd25.orElse ?_ (OpBnd25.orElse ?_ (OpBnd25.orElse ?_ ?_)))
    (OpBnd25.orElse
      (OpBnd25.orElse ?_ (OpBnd25.orElse ?_ (OpBnd25.orElse ?_ (OpBnd25.orElse ?_
        (OpBnd25.orElse ?_ (OpBnd25.orElse ?_ (OpBnd25.orElse ?_ (OpBnd25.orElse ?_
          (OpBnd25.orElse ?_ (OpBnd25.orElse ?_ (OpBnd25.orElse ?_ (OpBnd25.orElse ?_ ?_))))))))))))
      (OpBnd25.orElse ?_ (OpBnd25.orElse ?_ (OpBnd25.orElse ?_ (OpBnd25.orElse ?_ (OpBnd25.orElse ?_ ?_))))))
  · exact opBnd25_of_tblBnd (compMFTbl0_bnd ℓ Pt w hw h15 hw25)
      (fun o io h => ⟨by simp [compOpLen, compMFTbl0_isPq ℓ Pt w o io h], by simp [compOpW25, compMFTbl0_isPq ℓ Pt w o io h]⟩)
  · exact atomicLitTbl_opBnd25 ℓ Pt w Compile.CompMFTable.compLitK hw
  · exact tbl25! (Compile.InlineFixedLitOps.atomicFixedLitTbl_bnd ℓ Pt w hw h15 (compSz ℓ Pt w)), Compile.InlineFixedLitOps.atomicFixedLitTbl
  · exact tbl25! (Compile.InlineBv512Lit.atomicBv512LitTbl_bnd1540 ℓ Pt w hw h15 (compSz ℓ Pt w)), Compile.InlineBv512Lit.atomicBv512LitTbl
  · exact tbl25! (Compile.InlineFinVal.atomicFinValTbl_bnd ℓ Pt w h15 hw25 (compSz ℓ Pt w) (fun _ _ => le_rfl)), Compile.InlineFinVal.atomicFinValTbl
  · exact tbl25! (Compile.InlineConvOps.atomicConvTbl_bnd ℓ Pt w (by omega) h15 hw25 (compSz ℓ Pt w)), Compile.InlineConvOps.atomicConvTbl
  · exact tbl25! (Compile.InlineBeConvOps.atomicBeConvTbl_bnd16 ℓ Pt w h15 (compSz ℓ Pt w)), Compile.InlineBeConvOps.atomicBeConvTbl
  · exact tbl25! (Compile.InlineKeySerOps.atomicKeySerTbl_bnd ℓ Pt w (by omega) h15 hw25 (compSz ℓ Pt w)), Compile.InlineKeySerOps.atomicKeySerTbl
  · exact tbl25! (Compile.InlineKeyDeserOps.atomicKeyDeserTbl_bnd84 ℓ Pt w (by omega) h15 hw25 (compSz ℓ Pt w)), Compile.InlineKeyDeserOps.atomicKeyDeserTbl
  · exact tbl25! (Compile.InlineSplitWhisperOps.atomicSplitWhisperTbl_bnd22 ℓ Pt w h15 hw25 (compSz ℓ Pt w) (fun _ => le_rfl)), Compile.InlineSplitWhisperOps.atomicSplitWhisperTbl
  · exact atomicPlainTbl_opBnd25 ℓ Pt w hw hw192 hℓ
  · exact atomicWrapWhisperTbl_opBnd25 ℓ Pt w hw hw192
  · exact tbl25! (Compile.InlineSpqrAssemble.atomicSpqrAssembleTbl_bnd ℓ Pt w hw h15 hw25 (compSz ℓ Pt w)), Compile.InlineSpqrAssemble.atomicSpqrAssembleTbl
  · exact tbl25! (Compile.InlineSpqrPreamble.atomicSpqrPreambleTbl_bnd0 ℓ Pt w h15 hw25 (compSz ℓ Pt w) (fun _ => le_rfl)), Compile.InlineSpqrPreamble.atomicSpqrPreambleTbl
  · exact atomicWrapPreKeyTbl_opBnd25 ℓ Pt w hw hw192
  · exact tbl25! (Compile.InlineGhostStateSplit.atomicGhostStateFullTbl_bnd0 ℓ Pt w h15 hw25 (compSz ℓ Pt w) (fun _ => le_rfl) (fun _ => le_rfl)), Compile.InlineGhostStateSplit.atomicGhostStateFullTbl
  · exact compPreKeyTbl_opBnd25 ℓ Pt w hw hw192
  · exact atomicBytesTbl_opBnd25 ℓ Pt w hw hw192
  · exact tbl25! (Compile.InlineBytesLt.atomicBytesLtTbl_bnd ℓ Pt w h15 hw25 (compSz ℓ Pt w) (fun _ _ _ => le_rfl)), Compile.InlineBytesLt.atomicBytesLtTbl
  · exact tbl25! (Compile.InlineDeconvOps.atomicDeconvTbl_bnd ℓ Pt w (by omega) h15 hw25 (compSz ℓ Pt w)), Compile.InlineDeconvOps.atomicDeconvTbl
  · exact tbl25! (Compile.InlineVarintOps.atomicVarintTbl_bnd ℓ Pt w h15 hw25 (compSz ℓ Pt w) (compSz_varint_ge ℓ Pt w)), Compile.InlineVarintOps.atomicVarintTbl
  · exact tbl25! (Compile.InlineWordConvExtra.atomicWordConvExtraTbl_bnd ℓ Pt w hw h15 hw25 (compSz ℓ Pt w)), Compile.InlineWordConvExtra.atomicWordConvExtraTbl
  · exact tbl25! (Compile.InlineBytesAppend.atomicBytesAppendTbl_bnd ℓ Pt w h15 hw25 (compSz ℓ Pt w) (compSz_append_ge ℓ Pt w)), Compile.InlineBytesAppend.atomicBytesAppendTbl

private theorem compFullTblInst_opBnd25 (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (w : ℕ) (hWin : RAMWordWindow w) (hℓ : 9 * ℓ + 2 ≤ 2 ^ 193) :
    OpBnd25 (compFullTbl ℓ Pt w (compExtraTblInst ℓ Pt w hWin)) :=
  OpBnd25.orElse (OpBnd25.orElse (compMFTbl_opBnd25 ℓ Pt w hWin.1 hWin.2 hℓ)
    (atomicLitTbl_opBnd25 ℓ Pt w compOpSizeCap hWin.1))
    (opBnd25_of_tblBnd (compExtraTblInst_bnd1600 ℓ Pt w hWin (hWin.2.trans (by norm_num)))
      (fun o _ h => ⟨by
        rw [HaltedCompPureKit.compExtraTblInst_eq_orElse] at h
        cases o <;> simp only [InlineTbl.orElse, Compile.InlineSpqrStateSplit.atomicSpqrStateSplitTbl,
          Compile.InlineEncodeSessionRecord.atomicEncodeSessionRecordTbl, reduceCtorEq] at h <;>
          (dsimp only [compOpLen, isPqMFTbl0Op]; omega), Nat.zero_le _⟩))

/-- Exact per-op instruction-length bound for `compFullEMFInst ℓ Pt w hWin`. -/
theorem compFullEMFInst_opLen_tight (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (w : ℕ) (hWin : RAMWordWindow w) (hℓ : 9 * ℓ + 2 ≤ 2 ^ 193)
    (o : AtomicPureOp) (la : ℕ) :
    (compFullEMFInst ℓ Pt w hWin).opLen o la ≤ la + compOpLen o := by
  have hb := compFullTblInst_opBnd25 ℓ Pt w hWin hℓ
  dsimp only [compFullEMFInst, compFullEMF, inlineE]
  cases h : compFullTbl ℓ Pt w (compExtraTblInst ℓ Pt w hWin) o with
  | none => rw [withInlineE_opLen_none _ _ h]; exact Nat.le_add_right _ _
  | some io => rw [withInlineE_opLen_some _ _ h]; exact hb.len_le o io h la

/-- Exact per-op `N₀ = 2 ^ 25` `ExtWOp` bound for `compFullEMFInst ℓ Pt w hWin` (unconditional for
arbitrary `ℓ` with `9 * ℓ + 2 ≤ 2 ^ 193`). -/
theorem compFullEMFInst_extWOp_25 (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (w : ℕ) (hWin : RAMWordWindow w) (hℓ : 9 * ℓ + 2 ≤ 2 ^ 193) :
    ExtWOp (2 ^ 25) compOpW25 (compFullEMFInst ℓ Pt w hWin) := by
  have hb := compFullTblInst_opBnd25 ℓ Pt w hWin hℓ
  have hLoopW := loopBase_extWOp (atomicPureOps ℓ Pt) (by norm_num : 15 ≤ (2 : ℕ) ^ 25) compOpW25
  refine ⟨hLoopW.findB, hLoopW.anyB, hLoopW.mapB, hLoopW.foldrB, fun o ga la ra La hA => ?_⟩
  dsimp only [compFullEMFInst, compFullEMF, inlineE, withInlineE]
  cases h : compFullTbl ℓ Pt w (compExtraTblInst ℓ Pt w hWin) o with
  | none => exact hLoopW.op o ga la ra La hA
  | some io => exact hb.genW o io h ga la ra La hA

end OpBounds

/-! ## §2. Per-Tag Query Lengths & Shifted `PrimWShift (2 ^ 25)` Bounds -/

section QueryBounds

/-- Shifted primitive-block wide-bit contract at threshold `N₀` with constant wide-bit cap `W`. -/
@[expose] def PrimWShift (N₀ W : ℕ) (g : Gen) (len req : ℕ) : Prop :=
  ∀ (offs : Slots) (dst o : ℕ), (∀ k ∈ offs, k ≤ N₀) → dst + req ≤ N₀ → o + len ≤ N₀ →
    (g offs dst o).length = len ∧ wideSum N₀ (g offs dst o) ≤ W

/-- Per-tag shifted `QueryCode` wide-bit contract at threshold `N₀`. -/
@[expose] def QueryWShift {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (N₀ : ℕ) (qW : I.Tag → ℕ) (qc : QueryCode I) : Prop :=
  ∀ g, PrimWShift N₀ (qW g) (qc.gQ g) (qc.lQ g) (qc.rQ g)

theorem primWShift_codeQueryNS {N₀ stk lS lG lD wG wD : ℕ}
    {serC guardC desC : ℕ → List (RAMInstr numRegs)}
    (hN₀ : 15 ≤ N₀) (hstk : stk ≤ N₀)
    (hS : ∀ o, o + lS ≤ N₀ → (serC o).length = lS ∧ SmallP N₀ (serC o))
    (hG : ∀ o, o + lG ≤ N₀ → (guardC o).length = lG ∧ wideSum N₀ (guardC o) ≤ wG)
    (hD : ∀ o, o + lD ≤ N₀ → (desC o).length = lD ∧ wideSum N₀ (desC o) ≤ wD) :
    PrimWShift N₀ (wG + wD) (codeQueryNS stk serC guardC desC lS lG) (lS + lG + lD + 14) 1 := by
  intro offs dst o ho hd hl
  obtain ⟨hlS, hsS⟩ := hS (o + 6) (by omega)
  obtain ⟨hlG, hwG⟩ := hG (o + 6 + lS + 1) (by omega)
  obtain ⟨hlD, hwD⟩ := hD (o + 6 + lS + 1 + lG + 4) (by omega)
  have hQ : SmallP N₀ [.query regHp regQ regC regT] := by simp [SmallP, SmallF]
  refine ⟨by simp only [codeQueryNS, qSeg1S_length, qSeg3N, storeSlot, List.length_append, List.length_cons, List.length_nil, hlS, hlG, hlD]; omega,
          by simp only [codeQueryNS, wideSum_append, wideSum_of_smallP hN₀ (sp_qSeg1S hstk ho), wideSum_of_smallP hN₀ hsS,
               wideSum_of_smallP hN₀ hQ, wideSum_of_smallP hN₀ sp_qSeg3N, wideSum_of_smallP hN₀ (sp_storeSlot_regX (dst := dst) (by omega))]; omega⟩

private theorem primWShift_storeSlot_dummy {N₀ W : ℕ} (hN₀ : 15 ≤ N₀) :
    PrimWShift N₀ W (fun _ dst _ => storeSlot regX regD dst) 3 1 := fun _ _ _ _ hd _ =>
  ⟨rfl, (wideSum_of_smallP hN₀ (sp_storeSlot_regX (by omega))).le.trans (Nat.zero_le W)⟩

private theorem zeroLenGuardBlk_wide25 {cap o : ℕ} (hcap : cap ≤ 2 ^ 193) (ho : o + 6 ≤ 2 ^ 25) :
    (zeroLenGuardBlk cap o).length = 6 ∧ wideSum (2 ^ 25) (zeroLenGuardBlk cap o) ≤ 2340 :=
  ⟨zeroLenGuardBlk_length cap o, (wideSum_le_390_of_smallP_193 (sp_zeroLenGuardBlk (N := 2 ^ 193) hcap (ho.trans (by norm_num))).2).trans (by rw [zeroLenGuardBlk_length])⟩

private theorem rrGuardBlk_wide25 {w cap o : ℕ} (hw192 : w ≤ 192) (hcap : cap ≤ 2 ^ 193) (ho : o + rrGuardLen ≤ 2 ^ 25) :
    (rrGuardBlk w cap o).length = rrGuardLen ∧ wideSum (2 ^ 25) (rrGuardBlk w cap o) ≤ 2340 := by
  have htail' := (smallP_append.mp (show SmallP (2 ^ 25) (zeroLenGuardBlk 0 o ++ (CompQuerySer.rrCheckBody w (o + 6) ++ CompQuerySer.rrExit (o + 151)))
    from (sp_rrGuardBlk (N := 2 ^ 25) (w := w) (cap := 0) (o := o) (by norm_num) (hw192.trans (by norm_num)) (Nat.zero_le _) ho).2)).2
  have hz := zeroLenGuardBlk_wide25 (o := o) hcap (by unfold rrGuardLen at ho; omega)
  refine ⟨rrGuardBlk_length w cap o, ?_⟩
  unfold rrGuardBlk; rw [wideSum_append, wideSum_of_smallP (by norm_num) htail', Nat.add_zero]; exact hz.2

/-- Exact per-op query-code length bound (`lQ + 6`) for active `atomicE2EOps` primitives. -/
@[expose] def aOpQL {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    (atomicE2EOps ℓ (Pt := Pt) P C K decT encT).Op → ℕ
  | .inr (.inr (.inr (.inl .spqrChainFromVn))) => 3600
  | .inr (.inr (.inr (.inl .spqrChainAddEpoch))) => 3600
  | _ => 1000

/-- Exact per-op shifted `N₀ = 2 ^ 25` wide-bit bound for active `atomicE2EOps` primitives
(unconditional for arbitrary `ℓ` with `9 * ℓ + 2 ≤ 2 ^ 193`). -/
@[expose] def aOpQW {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    (atomicE2EOps ℓ (Pt := Pt) P C K decT encT).Op → ℕ
  | .inr (.inr (.inl .aes256CbcDec)) => 2340 + 117000
  | _ => 2340

/-- Per-tag shifted `N₀ = 2 ^ 25` query wide-bit bound on `compKindIface`. -/
@[expose] def kindTagQW {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w) :
    (Inst1.compKindIface S ℓ Pt MP w hw).Tag → ℕ
  | .inl (.inl ⟨o, _⟩) => aOpQW o
  | .inl (.inr (.inl s)) => nomatch s
  | .inl (.inr (.inr .keyInd)) => 0
  | .inr _ => 0

/-- Per-tag shifted `N₀ = 2 ^ 25` query wide-bit bound on `prefixLiftIface`. -/
@[expose] def prefixTagQW {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w) :
    (Inst2.prefixLiftIface ℓ Pt MP w hw0).Tag → ℕ
  | .inl (.inl ⟨o, _⟩) => aOpQW o
  | .inl (.inr (.inl s)) => nomatch s
  | .inl (.inr (.inr .tr)) => 2340
  | .inl (.inr (.inr .ch)) => 2340
  | .inl (.inr (.inr .dl)) => 2340 + 234000
  | .inl (.inr (.inr .ij)) => 2340 + 234000
  | .inl (.inr (.inr .cr)) => 2340
  | .inr _ => 0

private theorem sessDomSer_len_le_noTbl {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ)
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (o : SessionPrim.SessOp)
    (ho : Native.SessQuerySer.sessOpFlat o = true) (hnh : CompQuerySer.isNonHmacSessOp o = true) :
    (Native.SessQuerySer.sessDomSer (ℓ := ℓ) (Pt := Pt) w h13 [false, true] o ho).len ≤
      264 + CompQuerySer.noTblLenB (Native.SessQuerySer.sessDomTy ℓ Pt o) 0 := by
  have htag := CompQuerySer.sessOpTagBits_len_le o hnh
  have hf := CompQuerySer.sessFlatSer_len_le_B (w := w) (S := atomicSig ℓ Pt) h13
    (Native.SessQuerySer.sessDomTy ℓ Pt o) (Native.SessQuerySer.sessDom_tyFlat o ho) []
  simp only [Native.SessQuerySer.sessDomSer, Native.SessQuerySer.prefixedFlatSer,
    Native.SerI.nserPrefixed, List.length_append, List.length_cons, List.length_nil] at hf ⊢; omega

private theorem e2eOp_ser_des_len_tight {ℓ kPt w : ℕ} {Pt : Type} [BitCodec Pt]
    {ιW : Type} {W : OracleSpec ιW}
    (hw : 0 < w) (MP : ModelPrimArgs ℓ Pt) (J : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (o : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : (modelRawTbl ℓ Pt W MP o).isSome = true) (hnh : isNonHmacE2EOp o = true) :
    (5 + (e2eOpSer MP J w o ho hnh).2.len + 5) + 6 +
      (if isPow8E2EOp o then wordBaseDesLen
       else sLayKDesLen ℓ kPt w Pt hw ((e2eIface ℓ Pt W MP J).cod (.inl (.inl ⟨o, ho⟩)))
         (adm_noTbl _ (e2eOpCod_adm MP J o ho))) + 14 + 6 ≤ aOpQL o := by
  have hDes : sLayKDesLen ℓ kPt w Pt hw ((e2eIface ℓ Pt W MP J).cod (.inl (.inl ⟨o, ho⟩)))
      (adm_noTbl _ (e2eOpCod_adm MP J o ho)) ≤ 9 + ndesStaticLenB ((e2eIface ℓ Pt W MP J).cod (.inl (.inl ⟨o, ho⟩))) := by
    unfold sLayKDesLen; rw [ndes_len_eq_static]
    have := ndesStaticLen_sLayK_le ℓ kPt Pt ((e2eIface ℓ Pt W MP J).cod (.inl (.inl ⟨o, ho⟩))) (adm_noTbl _ (e2eOpCod_adm MP J o ho)); omega
  rcases o with (_ | cc) | ((⟨⟩ | ⟨⟩) | os | (osp | op))
  · exact Bool.noConfusion ho
  · have hfl : Native.SessQuerySer.sessOpFlat (.curve cc) = true := by cases cc <;> rfl
    have hnh' : CompQuerySer.isNonHmacSessOp (.curve cc) = true := by cases cc <;> rfl
    have hs := sessDomSer_len_le_noTbl (ℓ := ℓ) (Pt := Pt) w regQ_ge13 (.curve cc) hfl hnh'
    cases cc <;> (
      dsimp only [Native.SessQuerySer.sessDomTy, PK, B, CompQuerySer.noTblLenB] at hs
      simp only [e2eOpSer, NSerS.ofNSerI, isPow8E2EOp, aOpQL, Bool.false_eq_true, ↓reduceIte,
        e2eIface, liftIface, Iface.addRest, withOpQ, Sum.elim, Option.get, atomicE2EOps,
        _root_.ReductionDsl.Ops.sum, _root_.ReductionDsl.atomicAdapterOps, _root_.ReductionDsl.atomicCurveCheckOps,
        modelRawTbl, e2eRawTbl, ndesStaticLenB] at hDes ⊢; omega)
  · have hs := sessDomSer_len_le_noTbl (ℓ := ℓ) (Pt := Pt) w regQ_ge13 .ptEnc rfl rfl
    dsimp only [Native.SessQuerySer.sessDomTy, PtT, CompQuerySer.noTblLenB] at hs
    simp only [e2eOpSer, NSerS.ofNSerI, isPow8E2EOp, aOpQL, Bool.false_eq_true, ↓reduceIte,
      e2eIface, liftIface, Iface.addRest, withOpQ, Sum.elim, Option.get, atomicE2EOps,
      _root_.ReductionDsl.Ops.sum, _root_.ReductionDsl.atomicPtEncOps, modelRawTbl, e2eRawTbl, PK, ndesStaticLenB] at hDes ⊢; omega
  · have hs := sessDomSer_len_le_noTbl (ℓ := ℓ) (Pt := Pt) w regQ_ge13 .ptDec rfl rfl
    dsimp only [Native.SessQuerySer.sessDomTy, PK, B, CompQuerySer.noTblLenB] at hs
    simp only [e2eOpSer, NSerS.ofNSerI, isPow8E2EOp, aOpQL, Bool.false_eq_true, ↓reduceIte,
      e2eIface, liftIface, Iface.addRest, withOpQ, Sum.elim, Option.get, atomicE2EOps,
      _root_.ReductionDsl.Ops.sum, _root_.ReductionDsl.atomicPtDecOps, modelRawTbl, e2eRawTbl, PtT, ndesStaticLenB] at hDes ⊢; omega
  · have hnh' : CompQuerySer.isNonHmacSessOp (.sym os) = true := by cases os <;> first | exact Bool.noConfusion hnh | rfl
    have hs := sessDomSer_len_le_noTbl (ℓ := ℓ) (Pt := Pt) w regQ_ge13 (.sym os) rfl hnh'
    cases os <;> first | exact Bool.noConfusion hnh | (
      dsimp only [Native.SessQuerySer.sessDomTy, AtomicSymOp.dom, PB, B, PK, PtT, PU32, U32, U64,
        BV128, BV256, BV512, PlainT, _root_.ReductionDsl.signalHdrT, CompQuerySer.noTblLenB] at hs
      dsimp only [e2eOpSer, NSerS.ofNSerI, isPow8E2EOp, aOpQL, e2eIface, liftIface, Iface.addRest,
        withOpQ, Sum.elim, Option.get, modelRawTbl, e2eRawTbl, AtomicSymOp.cod, PB, B, PK, PtT, PU32,
        U32, U64, BV128, BV256, BV512, PlainT, _root_.ReductionDsl.signalHdrT, ndesStaticLenB] at hDes ⊢
      simp only [Bool.false_eq_true, ↓reduceIte]; omega)
  · by_cases hE : osp = .spqrChainAddEpoch
    · subst hE; have hs := spqrAddEpochSer_len_le (ℓ := ℓ) (Pt := Pt) w regQ_ge13
      dsimp only [e2eOpSer, isPow8E2EOp, aOpQL, e2eIface, liftIface, Iface.addRest, withOpQ, Sum.elim,
        Option.get, modelRawTbl, e2eRawTbl, AtomicSpqrKemOp.cod, PB, B, PK, PtT, PU32, U8, U32, U64,
        BV128, BV256, BV512, PlainT, _root_.ReductionDsl.spqrParamsT, _root_.ReductionDsl.spqrVnT,
        _root_.ReductionDsl.spqrDirT, _root_.ReductionDsl.spqrPrevEntryT, _root_.ReductionDsl.spqrEpochLinkT,
        _root_.ReductionDsl.spqrChainT, ndesStaticLenB] at hDes ⊢
      simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · have hfl : Native.SessQuerySer.sessOpFlat (.spqr osp) = true := by cases osp <;> first | exact absurd rfl hE | rfl
      have hs := sessDomSer_len_le_noTbl (ℓ := ℓ) (Pt := Pt) w regQ_ge13 (.spqr osp) hfl rfl
      cases osp <;> first | exact absurd rfl hE | (
        dsimp only [Native.SessQuerySer.sessDomTy, AtomicSpqrKemOp.dom, PB, B, PK, PtT, PU32, U8, U32,
          U64, BV128, BV256, BV512, PlainT, _root_.ReductionDsl.spqrParamsT, _root_.ReductionDsl.spqrVnT,
          _root_.ReductionDsl.spqrDirT, _root_.ReductionDsl.spqrPrevEntryT, _root_.ReductionDsl.spqrEpochLinkT,
          _root_.ReductionDsl.spqrChainT, CompQuerySer.noTblLenB] at hs
        dsimp only [e2eOpSer, NSerS.ofNSerI, isPow8E2EOp, aOpQL, e2eIface, liftIface, Iface.addRest,
          withOpQ, Sum.elim, Option.get, modelRawTbl, e2eRawTbl, AtomicSpqrKemOp.cod, PB, B, PK, PtT,
          PU32, U8, U32, U64, BV128, BV256, BV512, PlainT, _root_.ReductionDsl.spqrParamsT,
          _root_.ReductionDsl.spqrVnT, _root_.ReductionDsl.spqrDirT, _root_.ReductionDsl.spqrPrevEntryT,
          _root_.ReductionDsl.spqrEpochLinkT, _root_.ReductionDsl.spqrChainT, ndesStaticLenB] at hDes ⊢
        simp only [Bool.false_eq_true, ↓reduceIte]; omega)
  · have hs := pqxdhOpDomSer_len_le (ℓ := ℓ) (Pt := Pt) w regQ_ge13 op
    cases op with
    | pow8 => simp only [e2eOpSer, NSerS.ofNSerI, isPow8E2EOp, wordBaseDesLen, aOpQL, ↓reduceIte]; omega
    | _ =>
      simp only [e2eOpSer, NSerS.ofNSerI, isPow8E2EOp, aOpQL, Bool.false_eq_true, ↓reduceIte,
        e2eIface, liftIface, Iface.addRest, withOpQ, Sum.elim, Option.get, modelRawTbl, e2eRawTbl,
        pqxdhRawEntry, AtomicPqxdhOp.cod, _root_.ReductionDsl.drKeyT, PB, ndesStaticLenB] at hDes ⊢; omega

/-- Tight per-tag `lQ + 6` bound for `compKindQueryCode17` (`aOpQL o` on active `MPrim` ops,
`16000` on `.keyInd`). -/
theorem compKindQueryCode17_lQ_tight (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw : 0 < w) (hw4 : 4 ≤ w) :
    (∀ o ho, isNonHmacE2EOp o = true →
      (compKindQueryCode17 S ℓ Pt MP w hw hw4).lQ (.inl (.inl ⟨o, ho⟩)) + 6 ≤ aOpQL o) ∧
    (compKindQueryCode17 S ℓ Pt MP w hw hw4).lQ (.inl (.inr (.inr .keyInd))) + 6 ≤ 16000 :=
  ⟨fun o ho hnh => by
    have h := e2eOp_ser_des_len_tight (kPt := ptWidth Pt) hw MP (Inst1.e2eKeyIndTargetIfaceR S ℓ Pt w hw) o ho hnh
    dsimp only [compKindQueryCode17, compKindQueryCode]; simp only [hnh, ↓reduceDIte]; split_ifs at h ⊢ <;> omega,
   by dsimp only [compKindQueryCode17, compKindQueryCode, NSerS.ofNSerI]
      have hs := keyIndChalSer_len_le (ℓ := ℓ) (Pt := Pt) S w regQ_ge13
      have hd := keyIndRespDesLen_le ℓ w Pt hw4; omega⟩

/-- Tight per-tag `lQ + 6` bound for `prefixLiftQueryCode` (`aOpQL o` on active `MPrim` ops,
`1100` on all 5 `E2ESessionTag`s). -/
theorem prefixLiftQueryCode_lQ_tight (ℓ w capM capS : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w) (hw4 : 4 ≤ w) :
    (∀ o ho, isNonHmacE2EOp o = true →
      (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 capM capS).lQ (.inl (.inl ⟨o, ho⟩)) + 6 ≤ aOpQL o) ∧
    (∀ gS : E2ESessionTag,
      (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 capM capS).lQ (.inl (.inr (.inr gS))) + 6 ≤ 1100) :=
  ⟨fun o ho hnh => by
    have h := e2eOp_ser_des_len_tight (kPt := ptWidth Pt) hw0 MP (Inst2.e2eSessionTargetIfaceR ℓ Pt w hw0) o ho hnh
    dsimp only [prefixLiftQueryCode]; simp only [hnh, ↓reduceDIte]; split_ifs at h ⊢ <;> omega,
   fun gS => by
    have hs := e2eSessChalSer_len_le (ℓ := ℓ) (Pt := Pt) w regQ_ge13 gS
    cases gS with
    | tr | ch =>
      have hd : sLayKDesLen ℓ (ptWidth Pt) w Pt hw0 (.opt (B 32)) (adm_noTbl _ rfl) ≤ 9 + 106 := by
        unfold sLayKDesLen; rw [ndes_len_eq_static]
        have := ndesStaticLen_sLayK_le ℓ (ptWidth Pt) Pt (.opt (B 32)) (adm_noTbl _ rfl); dsimp only [B, ndesStaticLenB] at this ⊢; omega
      dsimp only [prefixLiftQueryCode, NSerS.ofNSerI]; omega
    | dl | ij =>
      have hd : sLayKDesLen ℓ (ptWidth Pt) w Pt hw0 (.opt recvResultT) (adm_noTbl _ rfl) ≤ 9 + 291 := by
        unfold sLayKDesLen; rw [ndes_len_eq_static]
        have := ndesStaticLen_sLayK_le ℓ (ptWidth Pt) Pt (.opt recvResultT) (adm_noTbl _ rfl); dsimp only [recvResultT, PlainT, ndesStaticLenB] at this ⊢; omega
      dsimp only [prefixLiftQueryCode, NSerS.ofNSerI, rrGuardLen]; omega
    | cr => dsimp only [prefixLiftQueryCode, NSerS.ofNSerI, optBaseTailDesLen]; omega⟩

private theorem sLayKDesCode_wide25_of_frameMax {ℓ kPt w : ℕ} {Pt : Type} [BitCodec Pt]
    (hw : 0 < w) (hw192 : w ≤ 192) (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl)
    (hf : layFrameMax (sLayK ℓ kPt Pt t h) ≤ 2 ^ 25) (off : ℕ)
    (hoff : off + sLayKDesLen ℓ kPt w Pt hw t h ≤ 2 ^ 25) :
    (sLayKDesCode ℓ kPt w Pt hw t h off).length = sLayKDesLen ℓ kPt w Pt hw t h ∧
      wideSum (2 ^ 25) (sLayKDesCode ℓ kPt w Pt hw t h off) ≤ 0 :=
  ⟨sLayKDesCode_length ℓ kPt w Pt hw t h off, (wideSum_of_smallP (by norm_num)
    (sp_nwCode _ regC regQ regX off (by norm_num) (hw192.trans (by norm_num)) hoff
      (sp_ndes_all (aEnc ℓ Pt) hw _ _ (off + 8) hf (by unfold sLayKDesLen at hoff; omega)))).le⟩

private theorem sLayKDesCode_wide25_193 {ℓ kPt w : ℕ} {Pt : Type} [BitCodec Pt]
    (hw : 0 < w) (hw192 : w ≤ 192) (hkPt : kPt ≤ 512) (h8ℓ : 8 * ℓ ≤ 2 ^ 193)
    (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) {L : ℕ}
    (hL : sLayKDesLen ℓ kPt w Pt hw t h ≤ L) (off : ℕ)
    (hoff : off + sLayKDesLen ℓ kPt w Pt hw t h ≤ 2 ^ 25) :
    (sLayKDesCode ℓ kPt w Pt hw t h off).length = sLayKDesLen ℓ kPt w Pt hw t h ∧
      wideSum (2 ^ 25) (sLayKDesCode ℓ kPt w Pt hw t h off) ≤ L * 390 := by
  have h512 : 512 ≤ (2 : ℕ) ^ 193 := by norm_num
  have hf : layFrameMax (sLayK ℓ kPt Pt t h) ≤ 2 ^ 193 :=
    (sLayK_frameMax_le ℓ kPt Pt t h).trans (max_le h512 (max_le (hkPt.trans h512) h8ℓ))
  have hoff193 : off + sLayKDesLen ℓ kPt w Pt hw t h ≤ 2 ^ 193 := hoff.trans (by norm_num)
  have hsp : SmallP (2 ^ 193) (sLayKDesCode ℓ kPt w Pt hw t h off) :=
    sp_nwCode _ regC regQ regX off (by norm_num) (hw192.trans (by norm_num)) hoff193
      (sp_ndes_all (aEnc ℓ Pt) hw _ _ (off + 8) hf (by unfold sLayKDesLen at hoff193; omega))
  exact ⟨sLayKDesCode_length ℓ kPt w Pt hw t h off,
    (wideSum_le_390_of_smallP_193 hsp).trans (by rw [sLayKDesCode_length]; exact Nat.mul_le_mul_right 390 hL)⟩

private def tyNoPlain {ℓ : ℕ} {Pt : Type} : Ty (atomicSig ℓ Pt) → Bool
  | .base .plain => false | .base _ | .unit | .bool | .nat => true
  | .opt t | .list t | .tbl t => tyNoPlain t | .prod t u | .sum t u => tyNoPlain t && tyNoPlain u

private theorem layFrameMax_sLayK_noPlain (ℓ kPt : ℕ) (Pt : Type) :
    ∀ (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl), tyNoPlain t = true → layFrameMax (sLayK ℓ kPt Pt t h) ≤ max 512 kPt
  | .unit, _, _ | .nat, _, _ => Nat.zero_le _
  | .bool, _, _ => le_trans (by decide : 1 ≤ 512) (Nat.le_max_left _ _)
  | .base b, _, hnp => by
      cases b <;> first | exact Bool.noConfusion hnp |
        (simp only [sLayK, CompQuerySer.aFrameK, Option.getD, layFrameMax, frameMax]
         first | exact le_trans (by decide) (Nat.le_max_left _ _) | exact Nat.le_max_right _ _)
  | .opt t, h, hnp | .list t, h, hnp =>
      max_le (le_trans (by decide : 1 ≤ 512) (Nat.le_max_left _ _)) (layFrameMax_sLayK_noPlain ℓ kPt Pt t h hnp)
  | .prod t u, h, hnp => by
      simp only [tyNoPlain, Bool.and_eq_true] at hnp
      exact max_le (layFrameMax_sLayK_noPlain ℓ kPt Pt t h.1 hnp.1) (layFrameMax_sLayK_noPlain ℓ kPt Pt u h.2 hnp.2)
  | .sum t u, h, hnp => by
      simp only [tyNoPlain, Bool.and_eq_true] at hnp
      exact max_le (le_trans (by decide : 1 ≤ 512) (Nat.le_max_left _ _))
        (max_le (layFrameMax_sLayK_noPlain ℓ kPt Pt t h.1 hnp.1) (layFrameMax_sLayK_noPlain ℓ kPt Pt u h.2 hnp.2))
  | .tbl _, h, _ => h.elim

private theorem e2eOpCod_desCode_wide25 {ℓ kPt w : ℕ} {Pt : Type} [BitCodec Pt]
    {ιW : Type} {W : OracleSpec ιW}
    (hw : 0 < w) (hw192 : w ≤ 192) (hkPt : kPt ≤ 512) (h8ℓ : 8 * ℓ ≤ 2 ^ 193)
    (MP : ModelPrimArgs ℓ Pt) (J : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (o : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : (modelRawTbl ℓ Pt W MP o).isSome = true) (off : ℕ)
    (hoff : off + sLayKDesLen ℓ kPt w Pt hw ((e2eIface ℓ Pt W MP J).cod (.inl (.inl ⟨o, ho⟩)))
      (adm_noTbl _ (e2eOpCod_adm MP J o ho)) ≤ 2 ^ 25) :
    (sLayKDesCode ℓ kPt w Pt hw ((e2eIface ℓ Pt W MP J).cod (.inl (.inl ⟨o, ho⟩)))
        (adm_noTbl _ (e2eOpCod_adm MP J o ho)) off).length =
      sLayKDesLen ℓ kPt w Pt hw ((e2eIface ℓ Pt W MP J).cod (.inl (.inl ⟨o, ho⟩)))
        (adm_noTbl _ (e2eOpCod_adm MP J o ho)) ∧
    wideSum (2 ^ 25) (sLayKDesCode ℓ kPt w Pt hw ((e2eIface ℓ Pt W MP J).cod (.inl (.inl ⟨o, ho⟩)))
        (adm_noTbl _ (e2eOpCod_adm MP J o ho)) off) ≤ aOpQW o - 2340 := by
  have h512 : max 512 kPt ≤ 2 ^ 25 := max_le (by norm_num) (hkPt.trans (by norm_num))
  have hNoPlain : tyNoPlain ((e2eIface ℓ Pt W MP J).cod (.inl (.inl ⟨o, ho⟩))) = true → _ := fun hnp =>
    let h0 := sLayKDesCode_wide25_of_frameMax hw hw192 _ _ ((layFrameMax_sLayK_noPlain ℓ kPt Pt _ _ hnp).trans h512) off hoff
    And.intro h0.1 (h0.2.trans (Nat.zero_le (aOpQW o - 2340)))
  rcases o with (_ | (_ | _)) | ((⟨⟩ | ⟨⟩) | os | (osp | op))
  · exact Bool.noConfusion ho
  · exact hNoPlain rfl
  · exact hNoPlain rfl
  · exact hNoPlain rfl
  · exact hNoPlain rfl
  · cases os with
    | aes256CbcDec =>
      have hL : sLayKDesLen ℓ kPt w Pt hw ((e2eIface ℓ Pt W MP J).cod (.inl (.inl ⟨.inr (.inr (.inl .aes256CbcDec)), ho⟩)))
          (adm_noTbl _ (e2eOpCod_adm MP J _ ho)) ≤ 300 := by
        unfold sLayKDesLen; rw [ndes_len_eq_static]
        have := ndesStaticLen_sLayK_le ℓ kPt Pt _ (adm_noTbl _ (e2eOpCod_adm MP J _ ho))
        dsimp only [e2eIface, liftIface, Iface.addRest, withOpQ, Sum.elim, Option.get, modelRawTbl,
          e2eRawTbl, AtomicSymOp.cod, PlainT, ndesStaticLenB] at this ⊢; omega
      have h0 := sLayKDesCode_wide25_193 hw hw192 hkPt h8ℓ _ _ hL off hoff
      exact ⟨h0.1, h0.2.trans (by dsimp only [aOpQW]; omega)⟩
    | _ => exact hNoPlain rfl
  · cases osp <;> exact hNoPlain rfl
  · cases op <;> exact hNoPlain rfl

private theorem aOpQW_ge_2340 {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (o : (atomicE2EOps ℓ (Pt := Pt) P C K decT encT).Op) : 2340 ≤ aOpQW o := by
  rcases o with (_ | _) | (_ | os | (_ | _)) <;> first | exact le_rfl | (cases os <;> dsimp only [aOpQW] <;> omega)

/-- Shared `MPrim` op arm for `compKindQueryCode17_queryWShift_25` and `prefixLiftQueryCode_queryWShift_25`. -/
private theorem e2eOp_queryWShift_25 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    {ιW : Type} {W : OracleSpec ιW}
    (MP : ModelPrimArgs ℓ Pt) (J : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (hw : 0 < w) (hw192 : w ≤ 192) (hPt : ptWidth Pt ≤ 512) (hGuard193 : 18 * ℓ + 2 ^ 23 ≤ 2 ^ 193)
    (o : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : (modelRawTbl ℓ Pt W MP o).isSome = true) (hnh : isNonHmacE2EOp o = true) :
    let S0 := e2eOpSer MP J w o ho hnh
    let desC := if isPow8E2EOp o then wordBaseDesCode w
                else sLayKDesCode ℓ (ptWidth Pt) w Pt hw ((e2eIface ℓ Pt W MP J).cod (.inl (.inl ⟨o, ho⟩)))
                  (adm_noTbl _ (e2eOpCod_adm MP J o ho))
    let lD := if isPow8E2EOp o then wordBaseDesLen
              else sLayKDesLen ℓ (ptWidth Pt) w Pt hw ((e2eIface ℓ Pt W MP J).cod (.inl (.inl ⟨o, ho⟩)))
                (adm_noTbl _ (e2eOpCod_adm MP J o ho))
    PrimWShift (2 ^ 25) (aOpQW o)
      (codeQueryNS S0.1 (nwSerCodeS S0.2 regX) (zeroLenGuardBlk (e2eOpGuardCap ℓ o)) desC (5 + S0.2.len + 5) 6)
      (5 + S0.2.len + 5 + 6 + lD + 14) 1 := by
  intro S0 desC lD
  have h15 : 15 ≤ (2 : ℕ) ^ 25 := by norm_num
  have hw25 : w ≤ 2 ^ 25 := hw192.trans (by norm_num)
  have h8ℓ : 8 * ℓ ≤ 2 ^ 193 := by omega
  have hg193 : e2eOpGuardCap ℓ o ≤ 2 ^ 193 := (e2eOpGuardCap_le_18ell_23 ℓ o).trans hGuard193
  have hge := aOpQW_ge_2340 o
  have hSer : ∀ off, off + (5 + S0.2.len + 5) ≤ 2 ^ 25 →
      (nwSerCodeS S0.2 regX off).length = 5 + S0.2.len + 5 ∧ SmallP (2 ^ 25) (nwSerCodeS S0.2 regX off) :=
    fun off hoff => ⟨nwSerCodeS_length S0.2 regX off,
      sp_nwSerCodeS S0.2 regX off (by norm_num) hw25
        (sp_e2eOpSer MP J (by norm_num) o ho hnh (off + 5) (by dsimp only [S0] at hoff; omega))⟩
  have hDes : ∀ off, off + lD ≤ 2 ^ 25 →
      (desC off).length = lD ∧ wideSum (2 ^ 25) (desC off) ≤ aOpQW o - 2340 := by
    intro off hoff
    by_cases hpow : isPow8E2EOp o = true
    · simp only [desC, lD, hpow, ↓reduceIte] at hoff ⊢
      exact ⟨wordBaseDesCode_length w off,
        (wideSum_of_smallP h15 (sp_wordBaseDesCode (by norm_num) hw25 (by unfold wordBaseDesLen at hoff; omega))).le.trans (Nat.zero_le _)⟩
    · simp only [desC, lD, hpow] at hoff ⊢
      exact e2eOpCod_desCode_wide25 hw hw192 hPt h8ℓ MP J o ho off hoff
  have hP := primWShift_codeQueryNS (N₀ := 2 ^ 25) (wG := 2340) (wD := aOpQW o - 2340)
    h15 (le_trans (e2eOpSer_stk_le MP J w o ho hnh) (by norm_num))
    hSer (fun off hoff => zeroLenGuardBlk_wide25 hg193 hoff) hDes
  intro offs dst off hof hd hl; obtain ⟨hl1, hw1⟩ := hP offs dst off hof hd hl; exact ⟨hl1, hw1.trans (by omega)⟩

/-- Shifted `QueryWShift (2 ^ 25)` for `compKindQueryCode17` (unconditional for arbitrary `ℓ`
with `18 * ℓ + 2 ^ 23 ≤ 2 ^ 193` and `ptWidth Pt ≤ 512`). -/
theorem compKindQueryCode17_queryWShift_25 {S : Setup} {ℓ w : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw : 0 < w) (hw4 : 4 ≤ w) (hw192 : w ≤ 192)
    (hPt : ptWidth Pt ≤ 512) (hGuard193 : 18 * ℓ + 2 ^ 23 ≤ 2 ^ 193) :
    QueryWShift (2 ^ 25) (kindTagQW MP w hw) (compKindQueryCode17 S ℓ Pt MP w hw hw4) := by
  have h15 : 15 ≤ (2 : ℕ) ^ 25 := by norm_num
  have hw25 : w ≤ 2 ^ 25 := hw192.trans (by norm_num)
  rintro ((⟨o, ho⟩ | (s | gK)) | _)
  · by_cases hnh : isNonHmacE2EOp o = true
    · have h := e2eOp_queryWShift_25 MP (Inst1.e2eKeyIndTargetIfaceR S ℓ Pt w hw) hw hw192 hPt hGuard193 o ho hnh
      simp +zeta only [compKindQueryCode17, compKindQueryCode, kindTagQW, hnh, ↓reduceDIte]
      split_ifs at h ⊢ <;> exact h
    · simp +zeta only [compKindQueryCode17, compKindQueryCode, kindTagQW, hnh, Bool.false_eq_true, ↓reduceDIte]
      exact primWShift_storeSlot_dummy h15
  · nomatch s
  · cases gK; simp +zeta only [compKindQueryCode17, compKindQueryCode, kindTagQW]
    let S0 := NSerS.ofNSerI (keyIndChalSer (ℓ := ℓ) (Pt := Pt) S w regQ_ge13 [true])
    simpa only [Nat.add_zero] using primWShift_codeQueryNS (N₀ := 2 ^ 25) (lD := keyIndRespDesLen ℓ w Pt hw4) (wG := 0) (wD := 0)
      h15 (Nat.zero_le _)
      (fun off hoff => ⟨nwSerCodeS_length S0 regX off,
        sp_nwSerCodeS S0 regX off (by norm_num) hw25 (sp_keyIndChalSer S regQ_ge13 [true] (off + 5) (by dsimp only [S0, NSerS.ofNSerI] at hoff; omega))⟩)
      (fun off hoff => let hsp := sp_zeroLenGuardBlk (N := 2 ^ 25) (cap := 2 ^ 17) (by norm_num) hoff; ⟨hsp.1, (wideSum_of_smallP h15 hsp.2).le⟩)
      (fun off hoff => ⟨keyIndRespDesCode_length ℓ w Pt hw4 off, (wideSum_of_smallP h15 (sp_nwCode _ regC regQ regX off (by norm_num) hw25 hoff
        (sp_ndes_all (aEnc ℓ Pt) (by omega) _ _ (off + 8) ((keyIndRespLay_frameMax_le ℓ Pt).trans (by norm_num))
          (by unfold keyIndRespDesLen at hoff; omega)))).le⟩)
  · simp +zeta only [compKindQueryCode17, compKindQueryCode, kindTagQW]; exact primWShift_storeSlot_dummy h15

/-- Shifted `QueryWShift (2 ^ 25)` for `prefixLiftQueryCode` (unconditional for arbitrary `ℓ`
with `18 * ℓ + 2 ^ 23 ≤ 2 ^ 193`, `capS ≤ 2 ^ 193`, and `ptWidth Pt ≤ 512`). -/
theorem prefixLiftQueryCode_queryWShift_25 {ℓ w capM capS : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w) (hw4 : 4 ≤ w) (hw192 : w ≤ 192)
    (hPt : ptWidth Pt ≤ 512) (hcapS : capS ≤ 2 ^ 193)
    (hGuard193 : 18 * ℓ + 2 ^ 23 ≤ 2 ^ 193) :
    QueryWShift (2 ^ 25) (prefixTagQW MP w hw0)
      (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 capM capS) := by
  have h15 : 15 ≤ (2 : ℕ) ^ 25 := by norm_num
  have hw25 : w ≤ 2 ^ 25 := hw192.trans (by norm_num)
  have h8ℓ : 8 * ℓ ≤ 2 ^ 193 := by omega
  rintro ((⟨o, ho⟩ | (s | gS)) | _)
  · by_cases hnh : isNonHmacE2EOp o = true
    · have h := e2eOp_queryWShift_25 MP (Inst2.e2eSessionTargetIfaceR ℓ Pt w hw0) hw0 hw192 hPt hGuard193 o ho hnh
      simp +zeta only [prefixLiftQueryCode, prefixTagQW, hnh, ↓reduceDIte]
      split_ifs at h ⊢ <;> exact h
    · simp +zeta only [prefixLiftQueryCode, prefixTagQW, hnh, Bool.false_eq_true, ↓reduceDIte]
      exact primWShift_storeSlot_dummy h15
  · nomatch s
  · have hS0 : ∀ (tg : E2ESessionTag) (off : ℕ),
        off + (5 + (NSerS.ofNSerI (e2eSessChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] tg)).len + 5) ≤ 2 ^ 25 →
        (nwSerCodeS (NSerS.ofNSerI (e2eSessChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] tg)) regX off).length =
          5 + (NSerS.ofNSerI (e2eSessChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] tg)).len + 5 ∧
        SmallP (2 ^ 25) (nwSerCodeS (NSerS.ofNSerI (e2eSessChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] tg)) regX off) :=
      fun tg off hoff => ⟨nwSerCodeS_length _ regX off,
        sp_nwSerCodeS _ regX off (by norm_num) hw25 (sp_e2eSessChalSer regQ_ge13 [true] tg (off + 5) (by dsimp only [NSerS.ofNSerI] at hoff; omega))⟩
    cases gS with
    | tr | ch =>
      simpa only [prefixLiftQueryCode, prefixTagQW, Nat.add_zero] using
        primWShift_codeQueryNS (N₀ := 2 ^ 25) (wG := 2340) (wD := 0) h15 (Nat.zero_le _) (hS0 _)
          (fun off hoff => zeroLenGuardBlk_wide25 hcapS hoff)
          (fun off hoff => sLayKDesCode_wide25_of_frameMax hw0 hw192 (.opt (B 32)) (adm_noTbl _ rfl)
            ((layFrameMax_sLayK_noPlain ℓ (ptWidth Pt) Pt (.opt (B 32)) _ rfl).trans (max_le (by norm_num) (hPt.trans (by norm_num)))) off hoff)
    | dl | ij =>
      have hL : sLayKDesLen ℓ (ptWidth Pt) w Pt hw0 (.opt recvResultT) (adm_noTbl _ rfl) ≤ 600 := by
        unfold sLayKDesLen; rw [ndes_len_eq_static]
        have := ndesStaticLen_sLayK_le ℓ (ptWidth Pt) Pt (.opt recvResultT) (adm_noTbl _ rfl)
        dsimp only [recvResultT, PlainT, ndesStaticLenB] at this ⊢; omega
      simpa only [prefixLiftQueryCode, prefixTagQW] using
        primWShift_codeQueryNS (N₀ := 2 ^ 25) (wG := 2340) (wD := 600 * 390) h15 (Nat.zero_le _) (hS0 _)
          (fun off hoff => rrGuardBlk_wide25 hw192 hcapS hoff)
          (fun off hoff => sLayKDesCode_wide25_193 hw0 hw192 hPt h8ℓ (.opt recvResultT) (adm_noTbl _ rfl) hL off hoff)
    | cr =>
      simpa only [prefixLiftQueryCode, prefixTagQW, Nat.add_zero] using
        primWShift_codeQueryNS (N₀ := 2 ^ 25) (wG := 2340) (wD := 0) h15 (Nat.zero_le _) (hS0 _)
          (fun off hoff => zeroLenGuardBlk_wide25 hcapS hoff)
          (fun off hoff => ⟨optBaseTailDesCode_length w off,
            (wideSum_of_smallP h15 (sp_optBaseTailDesCode (by norm_num) hw25 (by unfold optBaseTailDesLen at hoff; omega))).le⟩)
  · simp +zeta only [prefixLiftQueryCode, prefixTagQW]; exact primWShift_storeSlot_dummy h15

end QueryBounds

/-! ## §3. Shifted `compileComp`, `compilePhase`, & `compNatRC` / `compNatRC2SaveQ` Wrapper Bounds -/

section ShiftedCompile

/-- Sum of `qW g` over all `.query g e` nodes in `cm`. -/
@[expose] def compQW {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (qW : I.Tag → ℕ) : {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → ℕ
  | _, _, .ret _ | _, _, .sample _ _ => 0
  | _, _, .query g _ => qW g
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => compQW qW c + compQW qW k
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => compQW qW b

private theorem genW_codePrim_shift {N₀ : ℕ} (hN₀ : 15 ≤ N₀)
    {gE gP : Gen} {lE rE La lP rP Wp : ℕ}
    (hE : GenW N₀ gE lE rE La) (hP : PrimWShift N₀ Wp gP lP rP) :
    GenW N₀ (codePrim gE lE gP) (lE + lP + 6) (max 3 (max (rE + 1) (rP + 2))) (La + Wp) := by
  intro offs dst o ho hd hl
  obtain ⟨h1, h2⟩ := hE offs (dst + 1) o ho (by omega) (by omega)
  obtain ⟨h3, h4⟩ := hP ((dst + 1) :: offs) (dst + 2) (o + lE) (offs_cons (by omega) ho) (by omega) (by omega)
  have eF := wideSum_of_smallP hN₀ (sp_copyFin (N := N₀) (k := dst + 2) (dst := dst) (by omega) (by omega))
  simp only [codePrim, List.length_append, wideSum_append, eF, copyFin_length]; exact ⟨by omega, by omega⟩

private def dummyEC25 {S : Sig} (O : Ops S) {ι : Type} {T : OracleSpec ι} (I : Iface S T) : ExtCodeC O I :=
  concreteExtCodeC ⟨fun _ _ _ _ => [], fun _ => 0, fun _ => 0, fun _ _ => 0⟩ ⟨fun _ _ _ _ => [], fun _ => 0, fun _ => 0, fun _ _ => 0⟩

private theorem dummyEC25_extWC {S : Sig} (O : Ops S) {ι : Type} {T : OracleSpec ι} (I : Iface S T) :
    ExtWC (2 ^ 25) (dummyEC25 O I) :=
  concreteExtCodeC_extWC _ _ (by norm_num) ⟨fun _ _ _ _ _ _ _ => ⟨rfl, trivial⟩⟩ ⟨fun _ _ _ _ _ _ _ => ⟨rfl, trivial⟩⟩

/-- **Shifted `GenW (2 ^ 25)` for `compileComp w E (concreteExtCodeC sc qc) cm`**. -/
theorem compileComp_concreteExtCodeC_genW_shift {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {w : ℕ} (hw192 : w ≤ 192)
    (E : ExtCode O) (opW : O.Op → ℕ) (hEW : ExtWOp (2 ^ 25) opW E)
    (sc : SampCode I) (hSmp : ∀ s, PrimWShift (2 ^ 25) 18330 (sc.gS s) (sc.lS s) (sc.rS s))
    (qc : QueryCode I) (qW : I.Tag → ℕ) (hQ : QueryWShift (2 ^ 25) qW qc) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t),
      GenW (2 ^ 25) (compileComp w E (concreteExtCodeC sc qc) cm)
        (compLen E (concreteExtCodeC sc qc) cm) (compReq E (concreteExtCodeC sc qc) cm)
        (compLitW cm + compOpW opW cm + compSamps cm * 18330 + compQW qW cm) := by
  have h15 : 15 ≤ (2 : ℕ) ^ 25 := by norm_num
  have hw25 : w ≤ 2 ^ 25 := hw192.trans (by norm_num)
  have hDum := dummyEC25_extWC O I
  have hE := fun {Γ t} (e : Expr O Γ t) => compileExpr_genW_op E h15 hw25 hEW e
  intro Γ t cm
  induction cm with
  | ret e => exact genW_mono_L (hE e) (by simp only [compLitW, compOpW, compSamps, compQW]; omega)
  | bind c k ihc ihk => exact genW_mono_L (Compile.CodeSizeCompile.genW_let h15 ihc ihk) (by simp only [compLitW, compOpW, compSamps, compQW, Nat.add_mul]; omega)
  | ite b c d ihc ihd => exact genW_mono_L (hDum.ite _ _ _ _ _ _ _ _ _ _ _ _ (hE b) ihc ihd) (by simp only [compLitW, compOpW, compSamps, compQW, Nat.add_mul]; omega)
  | caseOpt e n s ihn ihs => exact genW_mono_L (hDum.caseOpt _ _ _ _ _ _ _ _ _ _ _ _ (hE e) ihn ihs) (by simp only [compLitW, compOpW, compSamps, compQW, Nat.add_mul]; omega)
  | caseSum e l r ihl ihr => exact genW_mono_L (hDum.caseSum _ _ _ _ _ _ _ _ _ _ _ _ (hE e) ihl ihr) (by simp only [compLitW, compOpW, compSamps, compQW, Nat.add_mul]; omega)
  | sample s e => exact genW_mono_L (genW_codePrim_shift h15 (hE e) (hSmp s)) (by simp only [compLitW, compOpW, compSamps, compQW]; omega)
  | query g e => exact genW_mono_L (genW_codePrim_shift h15 (hE e) (hQ g)) (by simp only [compLitW, compOpW, compSamps, compQW]; omega)
  | iter n e b ih => exact genW_mono_L (hDum.iter n _ _ _ _ _ _ _ _ (hE e) ih) (by simp only [compLitW, compOpW, compSamps, compQW]; omega)
  | findM K l p ih => exact genW_mono_L (hDum.findM K _ _ _ _ _ _ _ _ (hE l) ih) (by simp only [compLitW, compOpW, compSamps, compQW]; omega)
  | anyM K l p ih => exact genW_mono_L (hDum.anyM K _ _ _ _ _ _ _ _ (hE l) ih) (by simp only [compLitW, compOpW, compSamps, compQW]; omega)
  | mapM K l f ih => exact genW_mono_L (hDum.mapM K _ _ _ _ _ _ _ _ (hE l) ih) (by simp only [compLitW, compOpW, compSamps, compQW]; omega)
  | consumeFirstM K l p mk ih => exact genW_mono_L (hDum.consumeFirstM K _ _ _ _ _ _ _ _ _ _ _ _ (hE l) ih (hE mk)) (by simp only [compLitW, compOpW, compSamps, compQW]; omega)
  | foldM K l z f ih => exact genW_mono_L (hDum.foldM K _ _ _ _ _ _ _ _ _ _ _ _ (hE l) (hE z) ih) (by simp only [compLitW, compOpW, compSamps, compQW]; omega)

/-- Shifted `PrimWShift (2 ^ 25) 18330` for `atomicSampCodeR` (`64 ≤ w ≤ 192`). -/
theorem atomicSampCodeR_primWShift_25 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hI : I.smp = Compile.UnifSampRand.unifSamplersR _root_.ReductionDsl.AtomicBaseUnif.cost
      (Compile.UnifSampRandAtomic.atomicBaseRand ℓ Pt w (by omega))) :
    ∀ s, PrimWShift (2 ^ 25) 18330
      (Compile.UnifSampRandAtomic.atomicSampCodeR w (by omega) hI |>.gS s)
      (Compile.UnifSampRandAtomic.atomicSampCodeR w (by omega) hI |>.lS s)
      (Compile.UnifSampRandAtomic.atomicSampCodeR w (by omega) hI |>.rS s) := by
  have hCapW : wordCap w ≤ 2 ^ 193 := by
    unfold wordCap
    have := Nat.pow_le_pow_right (n := 2) (by decide) hw192
    have : (2 : ℕ) ^ 192 ≤ 2 ^ 193 := by norm_num
    omega
  have hSmpW := atomicSampCodeR_W (I := I) (N := 2 ^ 193) (w := w) (by omega) (by norm_num) hCapW (by norm_num) hI
  have hSmpL := atomicSampCodeR_L64 (I := I) (C := 47) hw le_rfl hI
  intro s offs dst o ho hd hl
  have h25_193 : (2 : ℕ) ^ 25 ≤ 2 ^ 193 := by norm_num
  obtain ⟨h1, hsp⟩ := hSmpW.1 s offs dst o (fun k hk => (ho k hk).trans h25_193) (hd.trans h25_193) (hl.trans h25_193)
  have hsl := hSmpL.1 s
  exact ⟨h1, (wideSum_le_390_of_smallP_193 hsp).trans (by rw [h1]; omega)⟩

/-- Joint length, shifted `wideSum (2 ^ 25)`, and `ramProgramBits` bound for `compilePhase`. -/
theorem compilePhase_len_wide_bits_25 {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {w cP Wpc Wcm : ℕ} (E : ExtCode O) (EC : ExtCodeC O I)
    (pc : PhaseCode) {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t)
    (hGen : GenW (2 ^ 25) (compileComp w E EC cm) (compLen E EC cm) (compReq E EC cm) Wcm)
    (hp1 : pc.pre.length + pc.suf.length ≤ cP)
    (hp2 : wideSum (2 ^ 25) pc.pre + wideSum (2 ^ 25) pc.suf ≤ Wpc)
    (hp3 : ∀ k ∈ pc.offs, k ≤ 2 ^ 25)
    (hd : pc.dst + compReq E EC cm ≤ 2 ^ 25)
    (hl : pc.pre.length + compLen E EC cm ≤ 2 ^ 25)
    (hpLen : cP + compLen E EC cm + 1 ≤ 2 ^ 25) :
    (compilePhase w E EC pc cm).length ≤ cP + compLen E EC cm + 1 ∧
    wideSum (2 ^ 25) (compilePhase w E EC pc cm) ≤ Wpc + Wcm ∧
    ramProgramBits (compilePhase w E EC pc cm) ≤ 66 + 98 * (cP + compLen E EC cm + 1) + Wpc + Wcm := by
  obtain ⟨h1, h2⟩ := hGen pc.offs pc.dst pc.pre.length hp3 hd hl
  have hlen : (compilePhase w E EC pc cm).length ≤ cP + compLen E EC cm + 1 := by rw [compilePhase_length, h1]; omega
  have hh : wideBits (2 ^ 25) (RAMInstr.halt pc.ptr pc.len) = 0 := by
    have hp : pc.ptr.val < 16 := by simpa [numRegs] using pc.ptr.isLt
    have hq : pc.len.val < 16 := by simpa [numRegs] using pc.len.isLt
    have : (16 : ℕ) ≤ 2 ^ 25 := by norm_num
    dsimp only [wideBits, Compile.CodeSize.fmax]; exact ite_eq_left_iff.2 fun h => absurd (max_le (by omega) (by omega)) h
  have h0 : wideSum (2 ^ 25) ([] : List (RAMInstr numRegs)) = 0 := rfl
  have hwide : wideSum (2 ^ 25) (compilePhase w E EC pc cm) ≤ Wpc + Wcm := by
    simp only [compilePhase, phaseProg, wideSum_append, wideSum_cons, hh, h0]; omega
  have hprog := ramProgramBits_le_44_wide (N₀ := 2 ^ 25) (by norm_num) (compilePhase w E EC pc cm)
  have hnf := natFieldBits_25_le
  have hnfLen : natFieldBits (compilePhase w E EC pc cm).length ≤ 54 := by
    have := natFieldBits_le_of_lt_two_pow (k := 26) (lt_of_le_of_lt (hlen.trans hpLen) (by norm_num)); omega
  have hmul : (compilePhase w E EC pc cm).length * (44 + natFieldBits (2 ^ 25)) ≤ 98 * (cP + compLen E EC cm + 1) := by
    rw [Nat.mul_comm]; exact Nat.mul_le_mul (by omega) hlen
  exact ⟨hlen, hwide, by omega⟩

/-- **Tight shifted `ramProgramBits` bound for `compilePhase` at `N₀ = 2 ^ 25`** (`98` bits/instr,
`66` header bits). -/
theorem compilePhase_bits_25 {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {w cP Wpc Wcm : ℕ} (E : ExtCode O) (EC : ExtCodeC O I)
    (pc : PhaseCode) {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t)
    (hGen : GenW (2 ^ 25) (compileComp w E EC cm) (compLen E EC cm) (compReq E EC cm) Wcm)
    (hp1 : pc.pre.length + pc.suf.length ≤ cP)
    (hp2 : wideSum (2 ^ 25) pc.pre + wideSum (2 ^ 25) pc.suf ≤ Wpc)
    (hp3 : ∀ k ∈ pc.offs, k ≤ 2 ^ 25)
    (hd : pc.dst + compReq E EC cm ≤ 2 ^ 25)
    (hl : pc.pre.length + compLen E EC cm ≤ 2 ^ 25)
    (hpLen : cP + compLen E EC cm + 1 ≤ 2 ^ 25) :
    ramProgramBits (compilePhase w E EC pc cm) ≤ 66 + 98 * (cP + compLen E EC cm + 1) + Wpc + Wcm :=
  (compilePhase_len_wide_bits_25 E EC pc cm hGen hp1 hp2 hp3 hd hl hpLen).2.2

private abbrev Wrap25 (pc : PhaseCode) (d : ℕ) : Prop :=
  pc.pre.length + pc.suf.length ≤ 16000 ∧ wideSum (2 ^ 25) pc.pre + wideSum (2 ^ 25) pc.suf ≤ 1560 ∧
    (∀ k ∈ pc.offs, k ≤ 2 ^ 25) ∧ pc.dst = d

private theorem compInitPC_wrap25 {ℓ w FB HB r x lB tD tS : ℕ} {Pt : Type} [BitCodec Pt]
    (hw4 : 4 ≤ w) (hw192 : w ≤ 192) (hFB : FB ≤ 2 ^ 193) (hHB : HB ≤ 2 ^ 193) (hl : lB ≤ 30000000) :
    Wrap25 (compInitPC ℓ w Pt (by omega) FB HB r x lB tD tS) 3 := by
  have hd3 : (3 : ℕ) ≤ 2 ^ 25 := by norm_num
  have hwFB := wideBits_const_25_le_390 regFp hFB; have hwHB := wideBits_const_25_le_390 regHp hHB
  have huLen : (unitSerA (ℓ := ℓ) (Pt := Pt) w []).len = 0 := rfl
  have hsz := natInitPC_size_wide (S := atomicSig ℓ Pt) (N₀ := 2 ^ 25) (enc := aEnc ℓ Pt)
    (by omega) (by norm_num) (hw192.trans (by norm_num)) FB HB r x lB tD tS
    (unitLayA (ℓ := ℓ) (Pt := Pt)) trivial unitLayA_noList (by rw [unitLayA_layMaxK]; exact Nat.zero_le _)
    (unitSerA (ℓ := ℓ) (Pt := Pt) w []) hd3 (fun o _ => sp_unitSerA [] o)
    (by rw [unitLayA_phaseDesLen, huLen]; omega)
  rw [unitLayA_phaseDesLen, huLen] at hsz
  exact ⟨by dsimp only [compInitPC]; have := hsz.1; omega, by dsimp only [compInitPC]; have := hsz.2.1; omega,
    fun k hk => (hsz.2.2 k hk).trans (by norm_num), rfl⟩

private theorem compHandlePC_wrap25 {S : Setup} {ℓ w FB r x lB tD tS : ℕ} {Pt : Type} [BitCodec Pt]
    (hw4 : 4 ≤ w) (hw192 : w ≤ 192) (hFB : FB ≤ 2 ^ 193) (h8ℓ : 8 * ℓ ≤ 2 ^ 193) (hl : lB ≤ 30000000) :
    Wrap25 (compHandlePC S ℓ w Pt hw4 FB r x lB tD tS) 3 := by
  have hd3 : (3 : ℕ) ≤ 2 ^ 25 := by norm_num
  have hwFB := wideBits_const_25_le_390 regFp hFB; have hw8ℓ := wideBits_const_25_le_390 Compile.MacroWord.Nav.rN h8ℓ
  have hsL := bhRespPairSer_len_le S ℓ w Pt (π := []) (by simp); have hbhLen : bhQueryDesLen = 9034 := rfl
  have hsz := compHandlePC_size_wide S ℓ w (2 ^ 25) Pt hw4 (by norm_num) (hw192.trans (by norm_num))
    FB r x lB tD tS hd3 (by rw [hbhLen]; omega)
  exact ⟨hsz.1, hsz.2.1.le.trans (by omega), fun k hk => (hsz.2.2.1 k hk).trans (by norm_num), rfl⟩

/-- Shifted `N₀ = 2 ^ 25` wrapper bounds (`len ≤ 16000`, `wideSum ≤ 1560`, `offs ≤ 2`, `dst ≤ 4`)
for all 3 phases of `compNatRC` whenever `lB ≤ 30,000,000` and `FB, HB, 8 * ℓ ≤ 2 ^ 193`. -/
theorem compNatRC_wrappers_25 {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (hw4 : 4 ≤ w) (hw192 : w ≤ 192) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool .bool)
    {FB HB : ℕ} (hFB : FB ≤ 2 ^ 193) (hHB : HB ≤ 2 ^ 193) (h8ℓ : 8 * ℓ ≤ 2 ^ 193)
    (hlI : compLen E EC R.init ≤ 30000000) (hlS : compLen E EC R.handle ≤ 30000000) (hlF : compLen E EC R.finish ≤ 30000000)
    (xI xS xF tDI tSI tDS tSS tDF tSF : ℕ) :
    let rc := compNatRC hw4 E EC R FB HB xI xS xF tDI tSI tDS tSS tDF tSF
    (rc.init.pre.length + rc.init.suf.length ≤ 16000 ∧ wideSum (2 ^ 25) rc.init.pre + wideSum (2 ^ 25) rc.init.suf ≤ 1560 ∧ (∀ k ∈ rc.init.offs, k ≤ 2 ^ 25) ∧ rc.init.dst = 3) ∧
    (rc.step.pre.length + rc.step.suf.length ≤ 16000 ∧ wideSum (2 ^ 25) rc.step.pre + wideSum (2 ^ 25) rc.step.suf ≤ 1560 ∧ (∀ k ∈ rc.step.offs, k ≤ 2 ^ 25) ∧ rc.step.dst = 3) ∧
    (rc.fin.pre.length + rc.fin.suf.length ≤ 16000 ∧ wideSum (2 ^ 25) rc.fin.pre + wideSum (2 ^ 25) rc.fin.suf ≤ 1560 ∧ (∀ k ∈ rc.fin.offs, k ≤ 2 ^ 25) ∧ rc.fin.dst = 3) := by
  refine ⟨compInitPC_wrap25 hw4 hw192 hFB hHB hlI, compHandlePC_wrap25 hw4 hw192 hFB h8ℓ hlS, ?_⟩
  have hd3 : (3 : ℕ) ≤ 2 ^ 25 := by norm_num
  have hwFB := wideBits_const_25_le_390 regFp hFB; have hbLen : (boolSerA (ℓ := ℓ) (Pt := Pt) w []).len = 13 := rfl
  have hsz := natFinishPC_size_wide (S := atomicSig ℓ Pt) (N₀ := 2 ^ 25) (enc := aEnc ℓ Pt)
    (by omega) (by norm_num) (hw192.trans (by norm_num)) FB (compReq E EC R.finish) xF (compLen E EC R.finish) tDF tSF
    (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial boolLayA_noList (by rw [boolLayA_layMaxK]; norm_num)
    (boolSerA (ℓ := ℓ) (Pt := Pt) w []) hd3 (fun o ho => sp_boolSerA [] o ho)
    (by rw [boolLayA_phaseDesLen, hbLen]; omega)
  rw [boolLayA_phaseDesLen, hbLen] at hsz
  exact ⟨by dsimp only [compNatRC, compFinishPC]; have := hsz.1; omega,
    by dsimp only [compNatRC, compFinishPC]; have := hsz.2.1; omega,
    fun k hk => (hsz.2.2 k hk).trans (by norm_num), rfl⟩

/-- Shifted `N₀ = 2 ^ 25` wrapper bounds (`len ≤ 16000`, `wideSum ≤ 1560`, `offs ≤ 2`, `dst ≤ 4`)
for all 6 phases of `compNatRC2SaveQ` whenever each phase `compLen ≤ 30,000,000` and
`FB, HB, 8 * ℓ ≤ 2 ^ 193`. -/
theorem compNatRC2SaveQ_wrappers_25 {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (hw4 : 4 ≤ w) (hw192 : w ≤ 192) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    {FB HB : ℕ} (hFB : FB ≤ 2 ^ 193) (hHB : HB ≤ 2 ^ 193) (h8ℓ : 8 * ℓ ≤ 2 ^ 193)
    (hl1 : compLen E EC R.init ≤ 30000000) (hl2 : compLen E EC R.handlePre ≤ 30000000)
    (hl3 : compLen E EC R.chDone ≤ 30000000) (hl4 : compLen E EC R.resume ≤ 30000000)
    (hl5 : compLen E EC R.handlePost ≤ 30000000) (hl6 : compLen E EC R.finish ≤ 30000000)
    (xI xP xC xR xO xF tDI tSI tDP tSP tDC tSC tDR tSR tDO tSO tDF tSF : ℕ) :
    let rc := compNatRC2SaveQ hw4 E EC R FB HB xI xP xC xR xO xF
      tDI tSI tDP tSP tDC tSC tDR tSR tDO tSO tDF tSF
    (rc.init.pre.length + rc.init.suf.length ≤ 16000 ∧ wideSum (2 ^ 25) rc.init.pre + wideSum (2 ^ 25) rc.init.suf ≤ 1560 ∧ (∀ k ∈ rc.init.offs, k ≤ 2 ^ 25) ∧ rc.init.dst = 3) ∧
    (rc.pre.pre.length + rc.pre.suf.length ≤ 16000 ∧ wideSum (2 ^ 25) rc.pre.pre + wideSum (2 ^ 25) rc.pre.suf ≤ 1560 ∧ (∀ k ∈ rc.pre.offs, k ≤ 2 ^ 25) ∧ rc.pre.dst = 3) ∧
    (rc.cd.pre.length + rc.cd.suf.length ≤ 16000 ∧ wideSum (2 ^ 25) rc.cd.pre + wideSum (2 ^ 25) rc.cd.suf ≤ 1560 ∧ (∀ k ∈ rc.cd.offs, k ≤ 2 ^ 25) ∧ rc.cd.dst = 3) ∧
    (rc.res.pre.length + rc.res.suf.length ≤ 16000 ∧ wideSum (2 ^ 25) rc.res.pre + wideSum (2 ^ 25) rc.res.suf ≤ 1560 ∧ (∀ k ∈ rc.res.offs, k ≤ 2 ^ 25) ∧ rc.res.dst = 4) ∧
    (rc.post.pre.length + rc.post.suf.length ≤ 16000 ∧ wideSum (2 ^ 25) rc.post.pre + wideSum (2 ^ 25) rc.post.suf ≤ 1560 ∧ (∀ k ∈ rc.post.offs, k ≤ 2 ^ 25) ∧ rc.post.dst = 3) ∧
    (rc.fin.pre.length + rc.fin.suf.length ≤ 16000 ∧ wideSum (2 ^ 25) rc.fin.pre + wideSum (2 ^ 25) rc.fin.suf ≤ 1560 ∧ (∀ k ∈ rc.fin.offs, k ≤ 2 ^ 25) ∧ rc.fin.dst = 3) := by
  have hd3 : (3 : ℕ) ≤ 2 ^ 25 := by norm_num
  have hd4 : (4 : ℕ) ≤ 2 ^ 25 := by norm_num
  have hw25 : w ≤ 2 ^ 25 := hw192.trans (by norm_num)
  have hwFB := wideBits_const_25_le_390 regFp hFB; have hw8ℓ := wideBits_const_25_le_390 Compile.MacroWord.Nav.rN h8ℓ
  have hbLen : (boolSerA (ℓ := ℓ) (Pt := Pt) w []).len = 13 := rfl
  refine ⟨compInitPC_wrap25 hw4 hw192 hFB hHB hl1, ?_, ?_, ?_, compHandlePC_wrap25 hw4 hw192 hFB h8ℓ hl5, ?_⟩
  · have hsL := compPreSumSer_len_le S ℓ w Pt; have hbhLen : bhQueryDesLen = 9034 := rfl
    have hsz := compPreSaveQPC_size_wide S ℓ w (2 ^ 25) Pt hw4 (by norm_num) hw25
      FB (compReq E EC R.handlePre) xP (compLen E EC R.handlePre) tDP tSP hd3 (by rw [hbhLen]; omega)
    exact ⟨hsz.1, hsz.2.1.le.trans (by omega), fun k hk => (hsz.2.2.1 k hk).trans (by norm_num), rfl⟩
  · have hsL := prefixCtxSerA_len_le (ℓ := ℓ) (w := w) (Pt := Pt) (π := []) (by simp)
    have hsz := natCdPC_size_wide (S := atomicSig ℓ Pt) (N₀ := 2 ^ 25) (enc := aEnc ℓ Pt)
      (by omega) (by norm_num) hw25 FB (compReq E EC R.chDone) xC (compLen E EC R.chDone) tDC tSC
      (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial boolLayA_noList (by rw [boolLayA_layMaxK]; norm_num)
      (prefixCtxSerA (ℓ := ℓ) (Pt := Pt) w []) hd3 (fun o ho => sp_prefixCtxSerA [] o ho)
      (by rw [boolLayA_phaseDesLen]; omega)
    rw [boolLayA_phaseDesLen] at hsz
    exact ⟨by dsimp only [compNatRC2SaveQ, compCdPC]; have := hsz.1; omega,
      by dsimp only [compNatRC2SaveQ, compCdPC]; have := hsz.2.1; omega,
      fun k hk => (hsz.2.2 k hk).trans (by norm_num), rfl⟩
  · have hsL := bhRespPairSer_len_le S ℓ w Pt (π := []) (by simp)
    have hsz := compResPairPC_size_wide S ℓ w (2 ^ 25) Pt (by omega) (by norm_num) hw25
      FB (compReq E EC R.resume) xR (compLen E EC R.resume) tDR tSR hd4 (by omega)
    exact ⟨hsz.1.trans (by omega), hsz.2.1.le.trans (by omega), fun k hk => (hsz.2.2.1 k hk).trans (by norm_num), rfl⟩
  · have hsz := natFin2PC_size_wide (S := atomicSig ℓ Pt) (N₀ := 2 ^ 25) (enc := aEnc ℓ Pt)
      (by omega) (by norm_num) hw25 FB (compReq E EC R.finish) xF (compLen E EC R.finish) tDF tSF
      (boolPairLayA (ℓ := ℓ) (Pt := Pt)) ⟨trivial, trivial⟩ boolPairLayA_noList (by rw [boolPairLayA_layMaxK]; norm_num)
      (boolSerA (ℓ := ℓ) (Pt := Pt) w []) hd3 (fun o ho => sp_boolSerA [] o ho)
      (by rw [boolPairLayA_phaseDesLen, hbLen]; omega)
    rw [boolPairLayA_phaseDesLen, hbLen] at hsz
    exact ⟨by dsimp only [compNatRC2SaveQ, compFin2PC]; have := hsz.1; omega,
      by dsimp only [compNatRC2SaveQ, compFin2PC]; have := hsz.2.1; omega,
      fun k hk => (hsz.2.2 k hk).trans (by norm_num), rfl⟩

end ShiftedCompile

/-! ## §4. Unlifted-AST `uExprG` / `uCompG` & `compLitW_liftC_le` (`≤ 6 * c.size`) -/

section UnliftedAstBounds

/-- Upper-bound summary of lifting an `Expr` through `OpQuery.liftE` and compiling it. -/
structure URes where
  qf : Bool
  nodes : ℕ
  len : ℕ
  opW : ℕ
  mprimQ : ℕ
  qLen : ℕ
  deriving Repr, DecidableEq

/-- `compNodes` of `liftE e`: `nodes + 1` when `qFree` (wrapped in `.ret`), else `nodes`. -/
@[expose] def URes.compN (s : URes) : ℕ := if s.qf then s.nodes + 1 else s.nodes

/-- Upper-bound summary of lifting a `Comp` through `OpQuery.liftC` and compiling it. -/
structure CRes where
  nodes : ℕ
  len : ℕ
  opW : ℕ
  samps : ℕ
  mprimQ : ℕ
  gameQ : ℕ
  qLen : ℕ
  deriving Repr, DecidableEq

@[expose] def CRes.add (a b : CRes) : CRes :=
  ⟨a.nodes + b.nodes, a.len + b.len, a.opW + b.opW, a.samps + b.samps,
   a.mprimQ + b.mprimQ, a.gameQ + b.gameQ, a.qLen + b.qLen⟩

/-- Structural `URes` evaluator on any unlifted `Expr O Γ t` (no casts, computable by kernel
reduction on concrete subprograms). -/
@[expose] def uExprG {S : Sig} {O : Ops S} (isC : O.Op → Bool) (opL opW opQL opQW : O.Op → ℕ) :
    {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → URes
  | _, _, .var _ => ⟨true, 1, 6, 0, 0, 0⟩
  | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none => ⟨true, 1, 4, 0, 0, 0⟩
  | _, _, .nil => ⟨true, 1, 11, 0, 0, 0⟩
  | _, _, .add a b | _, _, .sub a b | _, _, .and a b =>
      let sa := uExprG isC opL opW opQL opQW a; let sb := uExprG isC opL opW opQL opQW b
      if sa.qf && sb.qf then ⟨true, sa.nodes + sb.nodes + 1, sa.len + sb.len + 10, sa.opW + sb.opW, 0, 0⟩
      else ⟨false, sa.compN + sb.compN + 6, sa.len + sb.len + 34, sa.opW + sb.opW, sa.mprimQ + sb.mprimQ, sa.qLen + sb.qLen⟩
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a =>
      let sa := uExprG isC opL opW opQL opQW a
      if sa.qf then ⟨true, sa.nodes + 1, sa.len + 8, sa.opW, 0, 0⟩
      else ⟨false, sa.compN + 4, sa.len + 20, sa.opW, sa.mprimQ, sa.qLen⟩
  | _, _, .lt a b =>
      let sa := uExprG isC opL opW opQL opQW a; let sb := uExprG isC opL opW opQL opQW b
      if sa.qf && sb.qf then ⟨true, sa.nodes + sb.nodes + 1, sa.len + sb.len + 11, sa.opW + sb.opW, 0, 0⟩
      else ⟨false, sa.compN + sb.compN + 6, sa.len + sb.len + 35, sa.opW + sb.opW, sa.mprimQ + sb.mprimQ, sa.qLen + sb.qLen⟩
  | _, _, .eqN a b =>
      let sa := uExprG isC opL opW opQL opQW a; let sb := uExprG isC opL opW opQL opQW b
      if sa.qf && sb.qf then ⟨true, sa.nodes + sb.nodes + 1, sa.len + sb.len + 15, sa.opW + sb.opW, 0, 0⟩
      else ⟨false, sa.compN + sb.compN + 6, sa.len + sb.len + 39, sa.opW + sb.opW, sa.mprimQ + sb.mprimQ, sa.qLen + sb.qLen⟩
  | _, _, .ite c a b =>
      let sc := uExprG isC opL opW opQL opQW c; let sa := uExprG isC opL opW opQL opQW a; let sb := uExprG isC opL opW opQL opQW b
      if sc.qf && sa.qf && sb.qf then ⟨true, sc.nodes + sa.nodes + sb.nodes + 1, sc.len + sa.len + sb.len + 6, sc.opW + sa.opW + sb.opW, 0, 0⟩
      else ⟨false, sc.compN + sa.compN + sb.compN + 3, sc.len + sa.len + sb.len + 18, sc.opW + sa.opW + sb.opW, sc.mprimQ + sa.mprimQ + sb.mprimQ, sc.qLen + sa.qLen + sb.qLen⟩
  | _, _, .pair a b =>
      let sa := uExprG isC opL opW opQL opQW a; let sb := uExprG isC opL opW opQL opQW b
      if sa.qf && sb.qf then ⟨true, sa.nodes + sb.nodes + 1, sa.len + sb.len + 18, sa.opW + sb.opW, 0, 0⟩
      else ⟨false, sa.compN + sb.compN + 6, sa.len + sb.len + 42, sa.opW + sb.opW, sa.mprimQ + sb.mprimQ, sa.qLen + sb.qLen⟩
  | _, _, .fst a | _, _, .snd a =>
      let sa := uExprG isC opL opW opQL opQW a
      if sa.qf then ⟨true, sa.nodes + 1, sa.len + 9, sa.opW, 0, 0⟩
      else ⟨false, sa.compN + 4, sa.len + 21, sa.opW, sa.mprimQ, sa.qLen⟩
  | _, _, .inl a | _, _, .inr a | _, _, .some a =>
      let sa := uExprG isC opL opW opQL opQW a
      if sa.qf then ⟨true, sa.nodes + 1, sa.len + 16, sa.opW, 0, 0⟩
      else ⟨false, sa.compN + 4, sa.len + 28, sa.opW, sa.mprimQ, sa.qLen⟩
  | _, _, .caseOpt e n s =>
      let se := uExprG isC opL opW opQL opQW e; let sn := uExprG isC opL opW opQL opQW n; let ss := uExprG isC opL opW opQL opQW s
      if se.qf && sn.qf && ss.qf then ⟨true, se.nodes + sn.nodes + ss.nodes + 1, se.len + sn.len + ss.len + 21, se.opW + sn.opW + ss.opW, 0, 0⟩
      else ⟨false, se.compN + sn.compN + ss.compN + 3, se.len + sn.len + ss.len + 33, se.opW + sn.opW + ss.opW, se.mprimQ + sn.mprimQ + ss.mprimQ, se.qLen + sn.qLen + ss.qLen⟩
  | _, _, .caseSum e l r =>
      let se := uExprG isC opL opW opQL opQW e; let sl := uExprG isC opL opW opQL opQW l; let sr := uExprG isC opL opW opQL opQW r
      if se.qf && sl.qf && sr.qf then ⟨true, se.nodes + sl.nodes + sr.nodes + 1, se.len + sl.len + sr.len + 39, se.opW + sl.opW + sr.opW, 0, 0⟩
      else ⟨false, se.compN + sl.compN + sr.compN + 3, se.len + sl.len + sr.len + 51, se.opW + sl.opW + sr.opW, se.mprimQ + sl.mprimQ + sr.mprimQ, se.qLen + sl.qLen + sr.qLen⟩
  | _, _, .letE e b =>
      let se := uExprG isC opL opW opQL opQW e; let sb := uExprG isC opL opW opQL opQW b
      if se.qf && sb.qf then ⟨true, se.nodes + sb.nodes + 1, se.len + sb.len + 6, se.opW + sb.opW, 0, 0⟩
      else ⟨false, se.compN + sb.compN + 1, se.len + sb.len + 6, se.opW + sb.opW, se.mprimQ + sb.mprimQ, se.qLen + sb.qLen⟩
  | _, _, .op o a =>
      let sa := uExprG isC opL opW opQL opQW a
      if isC o then
        ⟨false, sa.compN + 35, sa.len + 450, sa.opW + 1400 + opQW o, sa.mprimQ + 1, sa.qLen + opQL o⟩
      else
        if sa.qf then ⟨true, sa.nodes + 1, sa.len + opL o, sa.opW + opW o, 0, 0⟩
        else ⟨false, sa.compN + 4, sa.len + 12 + opL o, sa.opW + opW o, sa.mprimQ, sa.qLen⟩
  | _, _, .cons x l =>
      let sx := uExprG isC opL opW opQL opQW x; let sl := uExprG isC opL opW opQL opQW l
      if sx.qf && sl.qf then ⟨true, sx.nodes + sl.nodes + 1, sx.len + sl.len + 28, sx.opW + sl.opW, 0, 0⟩
      else ⟨false, sx.compN + sl.compN + 6, sx.len + sl.len + 52, sx.opW + sl.opW, sx.mprimQ + sl.mprimQ, sx.qLen + sl.qLen⟩
  | _, _, .len l =>
      let sl := uExprG isC opL opW opQL opQW l
      if sl.qf then ⟨true, sl.nodes + 1, sl.len + 5, sl.opW, 0, 0⟩
      else ⟨false, sl.compN + 4, sl.len + 17, sl.opW, sl.mprimQ, sl.qLen⟩
  | _, _, .take n l =>
      let sn := uExprG isC opL opW opQL opQW n; let sl := uExprG isC opL opW opQL opQW l
      if sn.qf && sl.qf then ⟨true, sn.nodes + sl.nodes + 1, sn.len + sl.len + 19, sn.opW + sl.opW, 0, 0⟩
      else ⟨false, sn.compN + sl.compN + 6, sn.len + sl.len + 43, sn.opW + sl.opW, sn.mprimQ + sl.mprimQ, sn.qLen + sl.qLen⟩
  | _, _, .appendL _ a b =>
      let sa := uExprG isC opL opW opQL opQW a; let sb := uExprG isC opL opW opQL opQW b
      if sa.qf && sb.qf then ⟨true, sa.nodes + sb.nodes + 1, sa.len + sb.len + 37, sa.opW + sb.opW, 0, 0⟩
      else ⟨false, sa.compN + sb.compN + 6, sa.len + sb.len + 61, sa.opW + sb.opW, sa.mprimQ + sb.mprimQ, sa.qLen + sb.qLen⟩
  | _, _, .findB _ l p | _, _, .anyB _ l p | _, _, .mapB _ l p =>
      let sl := uExprG isC opL opW opQL opQW l; let sp := uExprG isC opL opW opQL opQW p
      if sl.qf && sp.qf then ⟨true, sl.nodes + sp.nodes + 1, sl.len + sp.len + 52, sl.opW + sp.opW, 0, 0⟩
      else ⟨false, sl.compN + sp.compN + 3, sl.len + sp.len + 64, sl.opW + sp.opW, sl.mprimQ + sp.mprimQ, sl.qLen + sp.qLen⟩
  | _, _, .foldrB _ l z f =>
      let sl := uExprG isC opL opW opQL opQW l; let sz := uExprG isC opL opW opQL opQW z; let sf := uExprG isC opL opW opQL opQW f
      if sl.qf && sz.qf && sf.qf then ⟨true, sl.nodes + sz.nodes + sf.nodes + 1, sl.len + sz.len + sf.len + 52, sl.opW + sz.opW + sf.opW, 0, 0⟩
      else ⟨false, sl.compN + sz.compN + sf.compN + 13, sl.len + sz.len + sf.len + 181, sl.opW + sz.opW + sf.opW, sl.mprimQ + sz.mprimQ + sf.mprimQ, sl.qLen + sz.qLen + sf.qLen⟩
  | _, _, .tconst a =>
      let sa := uExprG isC opL opW opQL opQW a
      if sa.qf then ⟨true, sa.nodes + 1, sa.len + 40, sa.opW, 0, 0⟩
      else ⟨false, sa.compN + 4, sa.len + 52, sa.opW, sa.mprimQ, sa.qLen⟩
  | _, _, .tget m i =>
      let sm := uExprG isC opL opW opQL opQW m; let si := uExprG isC opL opW opQL opQW i
      if sm.qf && si.qf then ⟨true, sm.nodes + si.nodes + 1, sm.len + si.len + 40, sm.opW + si.opW, 0, 0⟩
      else ⟨false, sm.compN + si.compN + 6, sm.len + si.len + 64, sm.opW + si.opW, sm.mprimQ + si.mprimQ, sm.qLen + si.qLen⟩
  | _, _, .tset m i a =>
      let sm := uExprG isC opL opW opQL opQW m; let si := uExprG isC opL opW opQL opQW i; let sa := uExprG isC opL opW opQL opQW a
      if sm.qf && si.qf && sa.qf then ⟨true, sm.nodes + si.nodes + sa.nodes + 1, sm.len + si.len + sa.len + 52, sm.opW + si.opW + sa.opW, 0, 0⟩
      else ⟨false, sm.compN + si.compN + sa.compN + 8, sm.len + si.len + sa.len + 88, sm.opW + si.opW + sa.opW, sm.mprimQ + si.mprimQ + sa.mprimQ, sm.qLen + si.qLen + sa.qLen⟩

/-- Structural `CRes` evaluator on any unlifted `Comp O I Γ t`. -/
@[expose] def uCompG {S : Sig} {O : Ops S} (isC : O.Op → Bool) (opL opW opQL opQW : O.Op → ℕ)
    {ι : Type} {T : OracleSpec ι} {I : Iface S T} (gQ : ℕ) :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → CRes
  | _, _, .ret e =>
      let se := uExprG isC opL opW opQL opQW e
      ⟨se.compN, se.len, se.opW, 0, se.mprimQ, 0, se.qLen⟩
  | _, _, .bind c k =>
      let sc := uCompG isC opL opW opQL opQW gQ c; let sk := uCompG isC opL opW opQL opQW gQ k
      ⟨sc.nodes + sk.nodes + 1, sc.len + sk.len + 6, sc.opW + sk.opW, sc.samps + sk.samps,
       sc.mprimQ + sk.mprimQ, sc.gameQ + sk.gameQ, sc.qLen + sk.qLen⟩
  | _, _, .ite b c d =>
      let sb := uExprG isC opL opW opQL opQW b; let sc := uCompG isC opL opW opQL opQW gQ c; let sd := uCompG isC opL opW opQL opQW gQ d
      let exN := if sb.qf then sb.nodes + 1 else sb.compN + 3
      let exL := if sb.qf then 6 else 18
      ⟨exN + sc.nodes + sd.nodes, sb.len + sc.len + sd.len + exL, sb.opW + sc.opW + sd.opW,
       sc.samps + sd.samps, sb.mprimQ + sc.mprimQ + sd.mprimQ, sc.gameQ + sd.gameQ, sb.qLen + sc.qLen + sd.qLen⟩
  | _, _, .caseOpt e n s =>
      let se := uExprG isC opL opW opQL opQW e; let sn := uCompG isC opL opW opQL opQW gQ n; let ss := uCompG isC opL opW opQL opQW gQ s
      let exN := if se.qf then se.nodes + 1 else se.compN + 3
      let exL := if se.qf then 21 else 33
      ⟨exN + sn.nodes + ss.nodes, se.len + sn.len + ss.len + exL, se.opW + sn.opW + ss.opW,
       sn.samps + ss.samps, se.mprimQ + sn.mprimQ + ss.mprimQ, sn.gameQ + ss.gameQ, se.qLen + sn.qLen + ss.qLen⟩
  | _, _, .caseSum e l r =>
      let se := uExprG isC opL opW opQL opQW e; let sl := uCompG isC opL opW opQL opQW gQ l; let sr := uCompG isC opL opW opQL opQW gQ r
      let exN := if se.qf then se.nodes + 1 else se.compN + 3
      let exL := if se.qf then 39 else 51
      ⟨exN + sl.nodes + sr.nodes, se.len + sl.len + sr.len + exL, se.opW + sl.opW + sr.opW,
       sl.samps + sr.samps, se.mprimQ + sl.mprimQ + sr.mprimQ, sl.gameQ + sr.gameQ, se.qLen + sl.qLen + sr.qLen⟩
  | _, _, .sample _ e =>
      let se := uExprG isC opL opW opQL opQW e
      let exN := if se.qf then se.nodes + 1 else se.compN + 3
      let exL := if se.qf then 53 else 65
      ⟨exN, se.len + exL, se.opW, 1, se.mprimQ, 0, se.qLen⟩
  | _, _, .query _ e =>
      let se := uExprG isC opL opW opQL opQW e
      let exN := if se.qf then se.nodes + 1 else se.compN + 3
      let exL := if se.qf then 0 else 12
      ⟨exN, se.len + exL, se.opW, 0, se.mprimQ, 1, se.qLen + gQ⟩
  | _, _, .iter _ e b =>
      let se := uExprG isC opL opW opQL opQW e; let sb := uCompG isC opL opW opQL opQW gQ b
      let exN := if se.qf then se.nodes + 1 else se.compN + 3
      let exL := if se.qf then 28 else 40
      ⟨exN + sb.nodes, se.len + sb.len + exL, se.opW + sb.opW, sb.samps, se.mprimQ + sb.mprimQ, sb.gameQ, se.qLen + sb.qLen⟩
  | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b =>
      let se := uExprG isC opL opW opQL opQW e; let sb := uCompG isC opL opW opQL opQW gQ b
      let exN := if se.qf then se.nodes + 1 else se.compN + 3
      let exL := if se.qf then 52 else 64
      ⟨exN + sb.nodes, se.len + sb.len + exL, se.opW + sb.opW, sb.samps, se.mprimQ + sb.mprimQ, sb.gameQ, se.qLen + sb.qLen⟩
  | _, _, .consumeFirstM _ l p mk =>
      let sl := uExprG isC opL opW opQL opQW l; let sp := uCompG isC opL opW opQL opQW gQ p; let sm := uExprG isC opL opW opQL opQW mk
      let exN := if sl.qf && sm.qf then sl.nodes + sm.nodes + 1 else sl.compN + sm.compN + 30
      let exL := if sl.qf && sm.qf then 104 else 410
      ⟨exN + sp.nodes, sl.len + sp.len + sm.len + exL, sl.opW + sp.opW + sm.opW,
       sp.samps, sl.mprimQ + sp.mprimQ + sm.mprimQ, sp.gameQ, sl.qLen + sp.qLen + sm.qLen⟩
  | _, _, .foldM _ l z f =>
      let sl := uExprG isC opL opW opQL opQW l; let sz := uExprG isC opL opW opQL opQW z; let sf := uCompG isC opL opW opQL opQW gQ f
      let exN := if sl.qf && sz.qf then sl.nodes + sz.nodes + 1 else sl.compN + sz.compN + 5
      let exL := if sl.qf && sz.qf then 47 else 71
      ⟨exN + sf.nodes, sl.len + sz.len + sf.len + exL, sl.opW + sz.opW + sf.opW,
       sf.samps, sl.mprimQ + sz.mprimQ + sf.mprimQ, sf.gameQ, sl.qLen + sz.qLen + sf.qLen⟩

@[expose] def aIsC {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    (atomicE2EOps ℓ (Pt := Pt) P C K decT encT).Op → Bool | .inl (.inl _) => false | _ => true
@[expose] def aOpL {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    (atomicE2EOps ℓ (Pt := Pt) P C K decT encT).Op → ℕ | .inl (.inl o) => compOpLen o | _ => 0
@[expose] def aOpW {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    (atomicE2EOps ℓ (Pt := Pt) P C K decT encT).Op → ℕ | .inl (.inl o) => compOpW25 o | _ => 0
@[expose] def eIsC {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} (o : (e2eOps ℓ P C K decT encT).Op) : Bool :=
  aIsC (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EOp (Pt := Pt) o)
@[expose] def eOpL {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} (o : (e2eOps ℓ P C K decT encT).Op) : ℕ :=
  aOpL (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EOp (Pt := Pt) o)
@[expose] def eOpW {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} (o : (e2eOps ℓ P C K decT encT).Op) : ℕ :=
  aOpW (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EOp (Pt := Pt) o)
@[expose] def eOpQL {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} (o : (e2eOps ℓ P C K decT encT).Op) : ℕ :=
  aOpQL (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EOp (Pt := Pt) o)
@[expose] def eOpQW {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} (o : (e2eOps ℓ P C K decT encT).Op) : ℕ :=
  aOpQW (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EOp (Pt := Pt) o)

/-! ### 4.1 Invariance under renamings, casts, and `e2eOps → atomicE2EOps` lifters -/

@[simp] theorem uExprG_renameM {S : Sig} {O : Ops S} (isC : O.Op → Bool) (opL opW opQL opQW : O.Op → ℕ)
    {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (e : Expr O Γ t) :
    uExprG isC opL opW opQL opQW (e.renameM ξ) = uExprG isC opL opW opQL opQW e := by
  induction e generalizing Δ <;> simp [Expr.renameM, uExprG, *]
@[simp] theorem uExprG_renExpr {S : Sig} {O : Ops S} (isC : O.Op → Bool) (opL opW opQL opQW : O.Op → ℕ)
    {Γ Δ : List (Ty S)} (f : ∀ {u}, Var Γ u → Var Δ u) {t : Ty S} (e : Expr O Γ t) :
    uExprG isC opL opW opQL opQW (renExpr f e) = uExprG isC opL opW opQL opQW e := by
  induction e generalizing Δ <;> simp [renExpr, uExprG, *]
@[simp] theorem uExprG_wk1Expr {S : Sig} {O : Ops S} (isC : O.Op → Bool) (opL opW opQL opQW : O.Op → ℕ)
    {a b : Ty S} {Γ : List (Ty S)} (e : Expr O [a] b) :
    uExprG isC opL opW opQL opQW (wk1Expr (Γ := Γ) e) = uExprG isC opL opW opQL opQW e :=
  uExprG_renExpr isC opL opW opQL opQW wk1Ren e
@[simp] theorem uCompG_renameM {S : Sig} {O : Ops S} (isC : O.Op → Bool) (opL opW opQL opQW : O.Op → ℕ)
    {ι : Type} {T : OracleSpec ι} {I : Iface S T} (gQ : ℕ) {Γ Δ : List (Ty S)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (c : Comp O I Γ t) :
    uCompG isC opL opW opQL opQW gQ (c.renameM ξ) = uCompG isC opL opW opQL opQW gQ c := by
  induction c generalizing Δ <;> simp [Comp.renameM, uCompG, uExprG_renameM, *]
@[simp] theorem uCompG_renComp {S : Sig} {O : Ops S} (isC : O.Op → Bool) (opL opW opQL opQW : O.Op → ℕ)
    {ι : Type} {T : OracleSpec ι} {I : Iface S T} (gQ : ℕ) {Γ Δ : List (Ty S)}
    (f : ∀ {u}, Var Γ u → Var Δ u) {t : Ty S} (c : Comp O I Γ t) :
    uCompG isC opL opW opQL opQW gQ (renComp f c) = uCompG isC opL opW opQL opQW gQ c := by
  induction c generalizing Δ <;> simp [renComp, uCompG, uExprG_renExpr, *]
@[simp] theorem uCompG_wk1Comp {S : Sig} {O : Ops S} (isC : O.Op → Bool) (opL opW opQL opQW : O.Op → ℕ)
    {ι : Type} {T : OracleSpec ι} {I : Iface S T} (gQ : ℕ) {a b : Ty S} {Γ : List (Ty S)} (c : Comp O I [a] b) :
    uCompG isC opL opW opQL opQW gQ (wk1Comp (Γ := Γ) c) = uCompG isC opL opW opQL opQW gQ c :=
  uCompG_renComp isC opL opW opQL opQW gQ wk1Ren c
@[simp] theorem uExprG_castExpr {S : Sig} {O : Ops S} (isC : O.Op → Bool) (opL opW opQL opQW : O.Op → ℕ)
    {Γ : List (Ty S)} {t₁ t₂ : Ty S} (h : t₁ = t₂) (e : Expr O Γ t₁) :
    uExprG isC opL opW opQL opQW (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.castExpr h e) =
      uExprG isC opL opW opQL opQW e := by cases h; rfl
@[simp] theorem uExprG_castExprTy_start {S : Sig} {O : Ops S} (isC : O.Op → Bool) (opL opW opQL opQW : O.Op → ℕ)
    {Γ : List (Ty S)} {t₁ t₂ : Ty S} (h : t₁ = t₂) (e : Expr O Γ t₁) :
    uExprG isC opL opW opQL opQW (Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.castExprTy h e) =
      uExprG isC opL opW opQL opQW e := by cases h; rfl
@[simp] theorem uExprG_castExprTy_dr {S : Sig} {O : Ops S} (isC : O.Op → Bool) (opL opW opQL opQW : O.Op → ℕ)
    {Γ : List (Ty S)} {t₁ t₂ : Ty S} (h : t₁ = t₂) (e : Expr O Γ t₁) :
    uExprG isC opL opW opQL opQW (Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.castExprTy h e) =
      uExprG isC opL opW opQL opQW e := by cases h; rfl
@[simp] theorem uCompG_castComp {S : Sig} {O : Ops S} (isC : O.Op → Bool) (opL opW opQL opQW : O.Op → ℕ)
    {ι : Type} {T : OracleSpec ι} {I : Iface S T} (gQ : ℕ) {Γ : List (Ty S)} {t₁ t₂ : Ty S}
    (h : t₁ = t₂) (c : Comp O I Γ t₁) :
    uCompG isC opL opW opQL opQW gQ (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.castComp h c) =
      uCompG isC opL opW opQL opQW gQ c := by cases h; rfl

private theorem liftE2EOp_start_eq_aux {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} (o : (e2eOps ℓ P C K decT encT).Op) :
    Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.liftE2EOp (Pt := Pt) o =
      Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EOp (Pt := Pt) o := by
  rcases o with o | cc | c <;> [cases o; cases cc; cases c] <;> rfl
private theorem liftE2EOp_dr_eq_aux {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} (o : (e2eOps ℓ P C K decT encT).Op) :
    Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.liftE2EOp (Pt := Pt) o =
      Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EOp (Pt := Pt) o := by
  rcases o with o | cc | c <;> [cases o; cases cc; cases c] <;> rfl

@[simp] theorem uExprG_liftE2EExpr_aux {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (e : Expr (e2eOps ℓ P C K decT encT) Γ t) :
    uExprG aIsC aOpL aOpW aOpQL aOpQW (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) e) =
      uExprG (eIsC (Pt := Pt)) (eOpL (Pt := Pt)) (eOpW (Pt := Pt)) (eOpQL (Pt := Pt)) (eOpQW (Pt := Pt)) e := by
  induction e with
  | op o a ih => simp only [Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr, uExprG_castExpr, uExprG, ih, eIsC, eOpL, eOpW, eOpQL, eOpQW]; rfl
  | _ => simp [Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr, uExprG, *]
@[simp] theorem uExprG_liftE2EExpr_start {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (e : Expr (e2eOps ℓ P C K decT encT) Γ t) :
    uExprG aIsC aOpL aOpW aOpQL aOpQW (Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.liftE2EExpr (Pt := Pt) e) =
      uExprG (eIsC (Pt := Pt)) (eOpL (Pt := Pt)) (eOpW (Pt := Pt)) (eOpQL (Pt := Pt)) (eOpQW (Pt := Pt)) e := by
  induction e with
  | op o a ih => simp only [Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.liftE2EExpr, uExprG_castExprTy_start, uExprG, ih, liftE2EOp_start_eq_aux, eIsC, eOpL, eOpW, eOpQL, eOpQW]; rfl
  | _ => simp [Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.liftE2EExpr, uExprG, *]
@[simp] theorem uExprG_liftE2EExpr_dr {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (e : Expr (e2eOps ℓ P C K decT encT) Γ t) :
    uExprG aIsC aOpL aOpW aOpQL aOpQW (Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.liftE2EExpr (Pt := Pt) e) =
      uExprG (eIsC (Pt := Pt)) (eOpL (Pt := Pt)) (eOpW (Pt := Pt)) (eOpQL (Pt := Pt)) (eOpQW (Pt := Pt)) e := by
  induction e with
  | op o a ih => simp only [Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.liftE2EExpr, uExprG_castExprTy_dr, uExprG, ih, liftE2EOp_dr_eq_aux, eIsC, eOpL, eOpW, eOpQL, eOpQW]; rfl
  | _ => simp [Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.liftE2EExpr, uExprG, *]
@[simp] theorem uCompG_liftSessionComp {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} (gQ : ℕ) {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (c : Comp (e2eOps ℓ P C K decT encT) (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) Γ t) :
    uCompG aIsC aOpL aOpW aOpQL aOpQW gQ (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftSessionComp (Pt := Pt) c) =
      uCompG (eIsC (Pt := Pt)) (eOpL (Pt := Pt)) (eOpW (Pt := Pt)) (eOpQL (Pt := Pt)) (eOpQW (Pt := Pt)) gQ c := by
  induction c <;> simp [Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftSessionComp, uCompG, *]
@[simp] theorem uCompG_liftSampleComp {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {ι : Type} {T : OracleSpec ι}
    (I : Iface (atomicSig ℓ Pt) T) (hsmp : I.smp = _root_.ReductionDsl.atomicBaseSamplers ℓ Pt) (gQ : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} (s : _root_.ReductionDsl.UniformSamplerTag CryptoVerification.E2E.Costed.E2EUnifBase)
    (a : Expr (atomicE2EOps ℓ P C K decT encT) Γ .unit) :
    uCompG aIsC aOpL aOpW aOpQL aOpQW gQ (Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.liftSampleComp I hsmp s a) =
      let se := uExprG aIsC aOpL aOpW aOpQL aOpQW a
      ⟨if se.qf then se.nodes + 1 else se.compN + 3, se.len + (if se.qf then 53 else 65), se.opW, 1, se.mprimQ, 0, se.qLen⟩ := by
  rcases I with ⟨_, _, _, _, _, _, _, _, _⟩; dsimp only at hsmp; subst hsmp; rcases s with _ | N | (_ | _) <;> rfl
@[simp] theorem uCompG_liftE2ECoinComp {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {ι : Type} {T : OracleSpec ι}
    (I : Iface (atomicSig ℓ Pt) T) (hsmp : I.smp = _root_.ReductionDsl.atomicBaseSamplers ℓ Pt) (gQ : ℕ)
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (c : Comp (e2eOps ℓ P C K decT encT)
      (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ
        (Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.emptyTargetE2EIface ℓ)) Γ t) :
    uCompG aIsC aOpL aOpW aOpQL aOpQW gQ (Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.liftE2ECoinComp (Pt := Pt) I hsmp c) =
      uCompG (eIsC (Pt := Pt)) (eOpL (Pt := Pt)) (eOpW (Pt := Pt)) (eOpQL (Pt := Pt)) (eOpQW (Pt := Pt)) gQ c := by
  induction c with
  | query q _ => exact Empty.elim q
  | sample s a => simp [Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.liftE2ECoinComp, uCompG]
  | _ => simp [Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.liftE2ECoinComp, uCompG, *]
@[simp] theorem uCompG_reSampC {S : Sig} {O : Ops S} (isC : O.Op → Bool) (opL opW opQL opQW : O.Op → ℕ)
    {ι : Type} {T : OracleSpec ι} {I : Iface S T} (f : SampFn I) (gQ : ℕ) {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    uCompG isC opL opW opQL opQW gQ (reSampC f c) = uCompG isC opL opW opQL opQW gQ c := by
  induction c <;> simp [reSampC, uCompG, *] <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ### 4.2 Exact transfer from `uExprG` / `uCompG` to compiled `compNodes`, `compLen`, `compOpW + compQW`, `compSamps`, `compLitW` -/

section RenameMStats
variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {Γ Δ : List (Ty S)} {t : Ty S}
private theorem exprNodes_renameM (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr O Γ t) : exprNodes (e.renameM ξ) = exprNodes e := by induction e generalizing Δ <;> simp [Expr.renameM, exprNodes, *]
private theorem exprLen_renameM (E : ExtCode O) (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr O Γ t) : exprLen E (e.renameM ξ) = exprLen E e := by induction e generalizing Δ <;> simp [Expr.renameM, exprLen, *]
private theorem exprOpW_renameM (opW : O.Op → ℕ) (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr O Γ t) : exprOpW opW (e.renameM ξ) = exprOpW opW e := by induction e generalizing Δ <;> simp [Expr.renameM, exprOpW, *]
private theorem exprLitW_renameM (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr O Γ t) : exprLitW (e.renameM ξ) = exprLitW e := by induction e generalizing Δ <;> simp [Expr.renameM, exprLitW, *]
private theorem compNodes_renameM (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t) : compNodes (c.renameM ξ) = compNodes c := by induction c generalizing Δ <;> simp [Comp.renameM, compNodes, exprNodes_renameM, *]
private theorem compLen_renameM (E : ExtCode O) (EC : ExtCodeC O I) (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t) : compLen E EC (c.renameM ξ) = compLen E EC c := by induction c generalizing Δ <;> simp [Comp.renameM, compLen, compileComp.compLen, exprLen_renameM, *]
private theorem compOpW_renameM (opW : O.Op → ℕ) (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t) : compOpW opW (c.renameM ξ) = compOpW opW c := by induction c generalizing Δ <;> simp [Comp.renameM, compOpW, exprOpW_renameM, *]
private theorem compSamps_renameM (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t) : compSamps (c.renameM ξ) = compSamps c := by induction c generalizing Δ <;> simp [Comp.renameM, compSamps, *]
private theorem compQW_renameM (qW : I.Tag → ℕ) (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t) : compQW qW (c.renameM ξ) = compQW qW c := by induction c generalizing Δ <;> simp [Comp.renameM, compQW, *]
private theorem compLitW_renameM (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t) : compLitW (c.renameM ξ) = compLitW c := by induction c generalizing Δ <;> simp [Comp.renameM, compLitW, exprLitW_renameM, *]
end RenameMStats

private abbrev pureE {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicE2EOps ℓ P C K decT encT) Γ t) (h : ExprOps IsPureE2EOp e) :
    Expr (atomicPureOps ℓ Pt) Γ t :=
  exprUnInl (exprUnInl e (PureifyOps.exprOps_isInl_of_pure e h).1)
    (PureifyOps.exprOps_exprUnInl e (PureifyOps.exprOps_isInl_of_pure e h).1 (PureifyOps.exprOps_isInl_of_pure e h).2)

private abbrev pureC {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicE2EOps ℓ P C K decT encT) I Γ t) (h : CompOps IsPureE2EOp c) :
    Comp (atomicPureOps ℓ Pt) I Γ t :=
  compUnInl (compUnInl c (PureifyOps.compOps_isInl_of_pure c h).1)
    (PureifyOps.compOps_compUnInl c (PureifyOps.compOps_isInl_of_pure c h).1 (PureifyOps.compOps_isInl_of_pure c h).2)

private theorem compOps_inlR_iff {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {R : RestQ S T} {P : O.Op → Prop} {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    CompOps P (Comp.inlR I R c) ↔ CompOps P c := by
  induction c with
  | ret _ | sample _ _ | query _ _ => exact Iff.rfl
  | bind _ _ ih1 ih2 => exact and_congr ih1 ih2
  | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 => exact and_congr Iff.rfl (and_congr ih1 ih2)
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih => exact and_congr Iff.rfl ih
  | consumeFirstM _ _ _ _ ih => exact and_congr Iff.rfl (and_congr ih Iff.rfl)
  | foldM _ _ _ _ ih => exact and_congr Iff.rfl (and_congr Iff.rfl ih)

private theorem compOps_inlR_of_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {R : RestQ S T} {P : O.Op → Prop} {Γ Δ : List (Ty S)} {t : Ty S}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t) (h : CompOps P (Comp.inlR I R (c.renameM ξ))) :
    CompOps P (Comp.inlR I R c) :=
  (compOps_inlR_iff c).2 ((Compile.LiftOpsOn.compOps_renameM c ξ).1 ((compOps_inlR_iff _).1 h))

private theorem exprLen_exprUnInl {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {P : Primitives} {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (w : ℕ) (hWin : RAMWordWindow w) (hℓ : 9 * ℓ + 2 ≤ 2 ^ 193) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicE2EOps ℓ P C K decT encT) Γ t) (h : ExprOps IsPureE2EOp e),
      let u := uExprG aIsC aOpL aOpW aOpQL aOpQW e
      u.qf = true ∧ exprNodes (pureE e h) = u.nodes ∧
      exprLen (compFullEMFInst ℓ Pt w hWin) (pureE e h) ≤ u.len ∧
      exprOpW compOpW25 (pureE e h) ≤ u.opW := by
  intro Γ t e h
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => exact ⟨rfl, rfl, le_rfl, Nat.zero_le _⟩
  | op o a ih =>
      rcases o with (o | _) | _
      · obtain ⟨hq, hn, hl, hw⟩ := ih h.2
        have hOpL := compFullEMFInst_opLen_tight ℓ Pt w hWin hℓ o (exprLen (compFullEMFInst ℓ Pt w hWin) (pureE a h.2))
        simp only [uExprG, aIsC, aOpL, aOpW, Bool.false_eq_true, ↓reduceIte, hq, pureE, exprUnInl, exprNodes, exprLen, exprOpW]
        exact ⟨trivial, (Nat.add_comm 1 _).trans (congrArg (· + 1) hn), hOpL.trans (Nat.add_le_add_right hl _), (Nat.add_comm _ _).le.trans (Nat.add_le_add_right hw _)⟩
      · exact nomatch h.1
      · exact nomatch h.1
  | mulK _ a ih | divK _ a ih | modK _ a ih | not a ih | fst a ih | snd a ih
  | inl a ih | inr a ih | some a ih | len a ih | tconst a ih =>
      obtain ⟨hq, hn, hl, hw⟩ := ih h; dsimp only [pureE] at hn hl hw
      simp only [uExprG, hq, ↓reduceIte, pureE, exprUnInl, exprNodes, exprLen, exprOpW]; exact ⟨trivial, by omega, by omega, by omega⟩
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | letE a b iha ihb | cons a b iha ihb | take a b iha ihb
  | appendL _ a b iha ihb | tget a b iha ihb =>
      obtain ⟨hqa, hna, hla, hwa⟩ := iha h.1; obtain ⟨hqb, hnb, hlb, hwb⟩ := ihb h.2; dsimp only [pureE] at hna hla hwa hnb hlb hwb
      simp only [uExprG, hqa, hqb, Bool.and_self, ↓reduceIte, pureE, exprUnInl, exprNodes, exprLen, exprOpW]; exact ⟨trivial, by omega, by omega, by omega⟩
  | findB K l p ihl ihp | anyB K l p ihl ihp =>
      obtain ⟨hql, hnl, hll, hwl⟩ := ihl h.1; obtain ⟨hqp, hnp, hlp, hwp⟩ := ihp h.2; dsimp only [pureE] at hnl hll hwl hnp hlp hwp
      simp only [uExprG, hql, hqp, Bool.and_self, ↓reduceIte, pureE, exprUnInl, exprNodes, exprLen, exprOpW]
      exact ⟨trivial, by omega, by show _ + _ + 49 ≤ _; omega, by omega⟩
  | mapB K l p ihl ihp =>
      obtain ⟨hql, hnl, hll, hwl⟩ := ihl h.1; obtain ⟨hqp, hnp, hlp, hwp⟩ := ihp h.2; dsimp only [pureE] at hnl hll hwl hnp hlp hwp
      simp only [uExprG, hql, hqp, Bool.and_self, ↓reduceIte, pureE, exprUnInl, exprNodes, exprLen, exprOpW]
      exact ⟨trivial, by omega, by show _ + _ + 52 ≤ _; omega, by omega⟩
  | ite c a b ihc iha ihb | caseOpt c a b ihc iha ihb | caseSum c a b ihc iha ihb | tset c a b ihc iha ihb =>
      obtain ⟨hqc, hnc, hlc, hwc⟩ := ihc h.1; obtain ⟨hqa, hna, hla, hwa⟩ := iha h.2.1; obtain ⟨hqb, hnb, hlb, hwb⟩ := ihb h.2.2
      dsimp only [pureE] at hnc hlc hwc hna hla hwa hnb hlb hwb
      simp only [uExprG, hqc, hqa, hqb, Bool.and_self, ↓reduceIte, pureE, exprUnInl, exprNodes, exprLen, exprOpW]; exact ⟨trivial, by omega, by omega, by omega⟩
  | foldrB K l z f ihl ihz ihf =>
      obtain ⟨hql, hnl, hll, hwl⟩ := ihl h.1; obtain ⟨hqz, hnz, hlz, hwz⟩ := ihz h.2.1; obtain ⟨hqf, hnf, hlf, hwf⟩ := ihf h.2.2
      dsimp only [pureE] at hnl hll hwl hnz hlz hwz hnf hlf hwf
      simp only [uExprG, hql, hqz, hqf, Bool.and_self, ↓reduceIte, pureE, exprUnInl, exprNodes, exprLen, exprOpW]
      exact ⟨trivial, by omega, by show _ + _ + _ + 38 ≤ _; omega, by omega⟩

private theorem qFree_modelRawTbl_eq {ℓ : ℕ} {Pt : Type} {ιW : Type} {W : OracleSpec ιW}
    (MP : ModelPrimArgs ℓ Pt) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t),
      qFree (modelRawTbl ℓ Pt W MP) e = (uExprG aIsC aOpL aOpW aOpQL aOpQW e).qf := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o a ih =>
      rcases o with (o | cc) | (pe | os | osp | op)
      · dsimp only [qFree, uExprG, aIsC]
        change (if (modelRawTbl ℓ Pt W MP (.inl (.inl o))).isSome then false else qFree (modelRawTbl ℓ Pt W MP) a) = _
        have hno : (modelRawTbl ℓ Pt W MP (.inl (.inl o))).isSome = false := rfl
        rw [hno, ih]; cases (uExprG aIsC aOpL aOpW aOpQL aOpQW a).qf <;> rfl
      · cases cc <;> simp [qFree, modelRawTbl, e2eRawTbl, uExprG, aIsC]
      · rcases pe with ⟨⟩ | ⟨⟩ <;> simp [qFree, modelRawTbl, e2eRawTbl, uExprG, aIsC]
      · cases os <;> simp [qFree, modelRawTbl, e2eRawTbl, uExprG, aIsC]
      · cases osp <;> simp [qFree, modelRawTbl, e2eRawTbl, uExprG, aIsC]
      · cases op <;> simp [qFree, modelRawTbl, e2eRawTbl, uExprG, aIsC]
  | mulK _ a ih | divK _ a ih | modK _ a ih | not a ih | fst a ih | snd a ih
  | inl a ih | inr a ih | some a ih | len a ih | tconst a ih =>
      simp only [qFree, uExprG, ih]; cases (uExprG aIsC aOpL aOpW aOpQL aOpQW a).qf <;> rfl
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | letE a b iha ihb | cons a b iha ihb | take a b iha ihb
  | appendL _ a b iha ihb | findB _ a b iha ihb | anyB _ a b iha ihb | mapB _ a b iha ihb
  | tget a b iha ihb =>
      simp only [qFree, uExprG, iha, ihb]; cases (uExprG aIsC aOpL aOpW aOpQL aOpQW a).qf <;> cases (uExprG aIsC aOpL aOpW aOpQL aOpQW b).qf <;> rfl
  | ite c a b ihc iha ihb | caseOpt c a b ihc iha ihb | caseSum c a b ihc iha ihb
  | foldrB _ c a b ihc iha ihb | tset c a b ihc iha ihb =>
      simp only [qFree, uExprG, ihc, iha, ihb]; cases (uExprG aIsC aOpL aOpW aOpQL aOpQW c).qf <;> cases (uExprG aIsC aOpL aOpW aOpQL aOpQW a).qf <;> cases (uExprG aIsC aOpL aOpW aOpQL aOpQW b).qf <;> rfl

private theorem modelRawTbl_post_bounds {ℓ : ℕ} {Pt : Type} {ιW : Type} {W : OracleSpec ιW}
    (MP : ModelPrimArgs ℓ Pt)
    (o : (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (h : (modelRawTbl ℓ Pt W MP o).isSome = true) :
    let p := ((modelRawTbl ℓ Pt W MP o).get h).post
    let u := uExprG aIsC aOpL aOpW aOpQL aOpQW p
    u.qf = true ∧ u.nodes ≤ 13 ∧ u.len ≤ 381 ∧ u.opW ≤ 1158 ∧ exprLitW p = 0 := by
  rcases o with (_ | cc) | ((⟨⟩ | ⟨⟩) | os | osp | op)
  · exact Bool.noConfusion h
  · cases cc <;> (dsimp only [modelRawTbl, e2eRawTbl, Option.get, uExprG, exprLitW]; exact ⟨rfl, by omega, by omega, by omega, rfl⟩)
  · dsimp only [modelRawTbl, e2eRawTbl, Option.get, uExprG, exprLitW]; exact ⟨rfl, by omega, by omega, by omega, rfl⟩
  · dsimp only [modelRawTbl, e2eRawTbl, Option.get, uExprG, exprLitW]; exact ⟨rfl, by omega, by omega, by omega, rfl⟩
  · cases os <;> (dsimp only [modelRawTbl, e2eRawTbl, Option.get, uExprG, exprLitW]; exact ⟨rfl, by omega, by omega, by omega, rfl⟩)
  · cases osp <;> (dsimp only [modelRawTbl, e2eRawTbl, Option.get, uExprG, exprLitW]; exact ⟨rfl, by omega, by omega, by omega, rfl⟩)
  · cases op <;> (simp only [modelRawTbl, e2eRawTbl, pqxdhRawEntry, Option.get, pqxdhRawPost, e2ePbTake, uExprG, aIsC, aOpL, aOpW,
        compOpLen, compOpW25, isPqMFTbl0Op, exprLitW, Bool.false_eq_true, Bool.and_self, ↓reduceIte]; exact ⟨trivial, by omega, by omega, by omega, trivial⟩)

private theorem compLitW_compUnInl {S : Sig} {O₁ O₂ : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ : List (Ty S)} {t : Ty S} (c : Comp (Ops.sum O₁ O₂) I Γ t)
    (h : CompOps IsInlOp c) : compLitW (compUnInl c h) = compLitW c := by
  have hE : ∀ {Γ' : List (Ty S)} {t' : Ty S} (e : Expr (Ops.sum O₁ O₂) Γ' t') (he : ExprOps IsInlOp e), exprLitW (exprUnInl e he) = exprLitW e := by
    intro Γ' t' e he; induction e with
    | var _ | unit | bool _ | nat _ | none | nil => rfl
    | op o _ ih => rcases o with _ | _; exact ih he.2; exact nomatch he.1
    | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih => simp only [exprUnInl, exprLitW, ih he]
    | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2 | pair _ _ ih1 ih2 | letE _ _ ih1 ih2
    | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2 | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 | tget _ _ ih1 ih2 => simp only [exprUnInl, exprLitW, ih1 he.1, ih2 he.2]
    | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3 | foldrB _ _ _ _ ih1 ih2 ih3 | tset _ _ _ ih1 ih2 ih3 => simp only [exprUnInl, exprLitW, ih1 he.1, ih2 he.2.1, ih3 he.2.2]
  induction c with
  | ret e | sample _ e | query _ e => exact hE e h
  | bind _ _ ihc ihk => simp only [compUnInl, compLitW, ihc h.1, ihk h.2]
  | ite b _ _ ihc ihd | caseOpt b _ _ ihc ihd | caseSum b _ _ ihc ihd => simp only [compUnInl, compLitW, hE b h.1, ihc h.2.1, ihd h.2.2]
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih => simp only [compUnInl, compLitW, hE e h.1, ih h.2]
  | consumeFirstM _ l _ mk ih => simp only [compUnInl, compLitW, hE l h.1, ih h.2.1, hE mk h.2.2]
  | foldM _ l z _ ih => simp only [compUnInl, compLitW, hE l h.1, hE z h.2.1, ih h.2.2]

private theorem compLitW_inlR {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {R : RestQ S T} {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    compLitW (Comp.inlR I R c) = compLitW c := by
  induction c with | query _ _ => rfl | _ => simp [Comp.inlR, compLitW, *]

private theorem bits_pos (n : ℕ) : 1 ≤ bits n := by unfold bits; omega

private theorem exprLitW_le_6_size {S : Sig} {O : Ops S} {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O Γ t) : exprLitW e ≤ 6 * e.size := by
  induction e with
  | var _ | unit | bool _ | none | nil => simp [exprLitW]
  | nat n => have := bits_pos n; simp only [exprLitW, Expr.size]; omega
  | mulK k _ ih | divK k _ ih | modK k _ ih => have := bits_pos k; simp only [exprLitW, Expr.size]; omega
  | _ => simp only [exprLitW, Expr.size] at *; omega

private theorem compLitW_liftE_le_6_size {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface S T) (E : TEmbed T T')
    (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (hPost0 : ∀ o (h : (tbl o).isSome = true), exprLitW ((tbl o).get h).post = 0)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) : compLitW (liftE I E tbl stbl e) ≤ 6 * e.size := by
  induction e with
  | var _ | unit | bool _ | none | nil => simp [liftE, compLitW, exprLitW]
  | nat n => have := bits_pos n; simp only [liftE, compLitW, exprLitW, Expr.size]; omega
  | op o a iha =>
      dsimp only [liftE]; split_ifs with h1
      · change compLitW (liftE I E tbl stbl a) + (0 + exprLitW (Expr.renameM ReductionDsl.top2Ren ((tbl o).get h1).post)) ≤ _
        rw [exprLitW_renameM, hPost0 o h1]; simp only [Expr.size]; omega
      · dsimp only [guardQ]; split_ifs; exact exprLitW_le_6_size _; simp only [compLitW, exprLitW, Expr.size]; omega
  | mulK k _ iha | divK k _ iha | modK k _ iha =>
      have := bits_pos k; dsimp only [liftE, guardQ]; split_ifs; exact exprLitW_le_6_size _; simp only [compLitW, exprLitW, Expr.size]; omega
  | not _ iha | fst _ iha | snd _ iha | inl _ iha | inr _ iha | some _ iha | len _ iha | tconst _ iha =>
      dsimp only [liftE, guardQ]; split_ifs; exact exprLitW_le_6_size _; simp only [compLitW, exprLitW, Expr.size]; omega
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | letE _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb | tget _ _ iha ihb =>
      dsimp only [liftE, guardQ]; split_ifs; exact exprLitW_le_6_size _; simp only [compLitW, Comp.wk1, compLitW_renameM, exprLitW, Expr.size]; omega
  | ite _ _ _ ihc iha ihb | caseOpt _ _ _ ihc iha ihb | caseSum _ _ _ ihc iha ihb | tset _ _ _ ihc iha ihb =>
      dsimp only [liftE, guardQ]; split_ifs; exact exprLitW_le_6_size _; simp only [compLitW, Comp.wk1, Comp.wk2, compLitW_renameM, exprLitW, Expr.size]; omega
  | findB _ _ _ ihl ihp | anyB _ _ _ ihl ihp | mapB _ _ _ ihl ihp =>
      dsimp only [liftE, guardQ]; split_ifs; exact exprLitW_le_6_size _; simp only [compLitW, compLitW_renameM, exprLitW, Expr.size]; omega
  | foldrB _ _ _ _ ihl ihz ihf =>
      dsimp only [liftE, guardQ]; split_ifs; exact exprLitW_le_6_size _; simp only [compLitW, Comp.wk2, compLitW_renameM, exprLitW, Expr.size]; omega

/-- Sharp literal-wide-bits bound: `compLitW (liftC ... c) ≤ 6 * c.size` whenever every tabled
post-op has `exprLitW = 0`. -/
theorem compLitW_liftC_le_6_size {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface S T) (E : TEmbed T T')
    (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (hPost0 : ∀ o (h : (tbl o).isSome = true), exprLitW ((tbl o).get h).post = 0)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    compLitW (liftC I E tbl stbl c) ≤ 6 * c.size := by
  induction c with
  | ret e => exact (compLitW_liftE_le_6_size I E tbl stbl hPost0 e).trans (by simp only [Comp.size]; omega)
  | bind _ _ ihc ihk => simp only [liftC, compLitW, Comp.size]; omega
  | ite b _ _ ihc ihd | caseOpt b _ _ ihc ihd | caseSum b _ _ ihc ihd =>
      have := compLitW_liftE_le_6_size I E tbl stbl hPost0 b; have := exprLitW_le_6_size b
      dsimp only [liftC]; split_ifs <;> simp only [compLitW, Comp.wk1, compLitW_renameM, exprLitW, Comp.size] <;> omega
  | sample s e =>
      have he := compLitW_liftE_le_6_size I E tbl stbl hPost0 e; have he0 := exprLitW_le_6_size e
      by_cases hst : (stbl s).isSome = true <;> by_cases hq : qFree tbl e = true <;>
        simp only [liftC, hst, hq, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true, compLitW, exprLitW] <;>
        first | exact he0.trans (Nat.mul_le_mul_left 6 (Nat.le_succ e.size))
              | exact (Nat.add_zero _).le.trans (he.trans (Nat.mul_le_mul_left 6 (Nat.le_succ e.size)))
  | query _ e =>
      have he := compLitW_liftE_le_6_size I E tbl stbl hPost0 e; have he0 := exprLitW_le_6_size e
      by_cases hq : qFree tbl e = true <;> simp only [liftC, hq, ↓reduceIte, Bool.false_eq_true, compLitW, exprLitW]
      · exact he0.trans (Nat.mul_le_mul_left 6 (Nat.le_succ e.size))
      · exact (Nat.add_zero _).le.trans (he.trans (Nat.mul_le_mul_left 6 (Nat.le_succ e.size)))
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
      have := compLitW_liftE_le_6_size I E tbl stbl hPost0 e; have := exprLitW_le_6_size e
      dsimp only [liftC]; split_ifs <;> simp only [compLitW, compLitW_renameM, exprLitW, Comp.size] <;> omega
  | consumeFirstM _ l _ mk ih =>
      have := compLitW_liftE_le_6_size I E tbl stbl hPost0 l; have := exprLitW_le_6_size l
      have := compLitW_liftE_le_6_size I E tbl stbl hPost0 mk; have := exprLitW_le_6_size mk
      dsimp only [liftC]; split_ifs <;> simp only [compLitW, compLitW_renameM, exprLitW, Comp.size] <;> omega
  | foldM _ l z _ ih =>
      have := compLitW_liftE_le_6_size I E tbl stbl hPost0 l; have := exprLitW_le_6_size l
      have := compLitW_liftE_le_6_size I E tbl stbl hPost0 z; have := exprLitW_le_6_size z
      dsimp only [liftC]; split_ifs <;> simp only [compLitW, Comp.wk1, compLitW_renameM, exprLitW, Comp.size] <;> omega

private theorem pureE_renameM {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (η : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t)
    (h1 : ExprOps IsPureE2EOp (e.renameM η)) (h2 : ExprOps IsPureE2EOp e) :
    pureE (e.renameM η) h1 = (pureE e h2).renameM η := by
  induction e generalizing Δ with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o _ ih => rcases o with (o | _) | _; exact congrArg (Expr.op o) (ih η h1.2 h2.2); exact nomatch h2.1; exact nomatch h2.1
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih => simp only [Expr.renameM, pureE, exprUnInl, ih η h1 h2]
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2 | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2 | tget _ _ ih1 ih2 => simp only [Expr.renameM, pureE, exprUnInl, ih1 η h1.1 h2.1, ih2 η h1.2 h2.2]
  | letE _ _ ih1 ih2 | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 => simp only [Expr.renameM, pureE, exprUnInl, ih1 η h1.1 h2.1, ih2 (liftRen η) h1.2 h2.2]
  | ite _ _ _ ih1 ih2 ih3 | tset _ _ _ ih1 ih2 ih3 => simp only [Expr.renameM, pureE, exprUnInl, ih1 η h1.1 h2.1, ih2 η h1.2.1 h2.2.1, ih3 η h1.2.2 h2.2.2]
  | caseOpt _ _ _ ih1 ih2 ih3 => simp only [Expr.renameM, pureE, exprUnInl, ih1 η h1.1 h2.1, ih2 η h1.2.1 h2.2.1, ih3 (liftRen η) h1.2.2 h2.2.2]
  | caseSum _ _ _ ih1 ih2 ih3 => simp only [Expr.renameM, pureE, exprUnInl, ih1 η h1.1 h2.1, ih2 (liftRen η) h1.2.1 h2.2.1, ih3 (liftRen η) h1.2.2 h2.2.2]
  | foldrB _ _ _ _ ih1 ih2 ih3 => simp only [Expr.renameM, pureE, exprUnInl, ih1 η h1.1 h2.1, ih2 η h1.2.1 h2.2.1, ih3 (liftRen (liftRen η)) h1.2.2 h2.2.2]

private theorem pureC_inlR_renameM {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιW : Type} {W : OracleSpec ιW} {MP : ModelPrimArgs ℓ Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (withOpQ I (modelE ℓ Pt W) (modelRawTbl ℓ Pt W MP) (noStbl I)) Γ t)
    (h1 : CompOps IsPureE2EOp (Comp.inlR _ (e2eRest ℓ Pt W) (c.renameM ξ)))
    (h2 : CompOps IsPureE2EOp (Comp.inlR _ (e2eRest ℓ Pt W) c)) :
    pureC (Comp.inlR _ (e2eRest ℓ Pt W) (c.renameM ξ)) h1 = (pureC (Comp.inlR _ (e2eRest ℓ Pt W) c) h2).renameM ξ := by
  induction c generalizing Δ with
  | ret e => exact congrArg Comp.ret (pureE_renameM ξ e h1 h2)
  | bind _ _ ihc ihk => exact congrArg₂ Comp.bind (ihc ξ h1.1 h2.1) (ihk (liftRen ξ) h1.2 h2.2)
  | ite b _ _ ihc ihd => exact congr (congr (congrArg Comp.ite (pureE_renameM ξ b h1.1 h2.1)) (ihc ξ h1.2.1 h2.2.1)) (ihd ξ h1.2.2 h2.2.2)
  | caseOpt e _ _ ihn ihs => exact congr (congr (congrArg Comp.caseOpt (pureE_renameM ξ e h1.1 h2.1)) (ihn ξ h1.2.1 h2.2.1)) (ihs (liftRen ξ) h1.2.2 h2.2.2)
  | caseSum e _ _ ihl ihr => exact congr (congr (congrArg Comp.caseSum (pureE_renameM ξ e h1.1 h2.1)) (ihl (liftRen ξ) h1.2.1 h2.2.1)) (ihr (liftRen ξ) h1.2.2 h2.2.2)
  | sample s e => exact congrArg (Comp.sample (I := e2eIface ℓ Pt W MP I) s) (pureE_renameM ξ e h1 h2)
  | query g e => exact congrArg (Comp.query (I := e2eIface ℓ Pt W MP I) (.inl g)) (pureE_renameM ξ e h1 h2)
  | iter n e _ ih => exact congrArg₂ (Comp.iter n) (pureE_renameM ξ e h1.1 h2.1) (ih (liftRen ξ) h1.2 h2.2)
  | findM K l _ ih => exact congrArg₂ (Comp.findM K) (pureE_renameM ξ l h1.1 h2.1) (ih (liftRen ξ) h1.2 h2.2)
  | anyM K l _ ih => exact congrArg₂ (Comp.anyM K) (pureE_renameM ξ l h1.1 h2.1) (ih (liftRen ξ) h1.2 h2.2)
  | mapM K l _ ih => exact congrArg₂ (Comp.mapM K) (pureE_renameM ξ l h1.1 h2.1) (ih (liftRen ξ) h1.2 h2.2)
  | consumeFirstM K l _ mk ih => exact congr (congr (congrArg (Comp.consumeFirstM K) (pureE_renameM ξ l h1.1 h2.1)) (ih (liftRen ξ) h1.2.1 h2.2.1)) (pureE_renameM (liftRen ξ) mk h1.2.2 h2.2.2)
  | foldM K l z _ ih => exact congr (congr (congrArg (Comp.foldM K) (pureE_renameM ξ l h1.1 h2.1)) (pureE_renameM ξ z h1.2.1 h2.2.1)) (ih (liftRen (liftRen ξ)) h1.2.2 h2.2.2)

private theorem pureC_inlR_renameM_stats {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιW : Type} {W : OracleSpec ιW} {MP : ModelPrimArgs ℓ Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (E : ExtCode (atomicPureOps ℓ Pt))
    (EC : ExtCodeC (atomicPureOps ℓ Pt) (e2eIface ℓ Pt W MP I)) (qW : (e2eIface ℓ Pt W MP I).Tag → ℕ)
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (withOpQ I (modelE ℓ Pt W) (modelRawTbl ℓ Pt W MP) (noStbl I)) Γ t)
    (h1 : CompOps IsPureE2EOp (Comp.inlR _ (e2eRest ℓ Pt W) (c.renameM ξ)))
    (h2 : CompOps IsPureE2EOp (Comp.inlR _ (e2eRest ℓ Pt W) c)) :
    let cm₁ := pureC (Comp.inlR _ (e2eRest ℓ Pt W) (c.renameM ξ)) h1
    let cm₂ := pureC (Comp.inlR _ (e2eRest ℓ Pt W) c) h2
    compNodes cm₁ = compNodes cm₂ ∧ compileComp.compLen E EC cm₁ = compileComp.compLen E EC cm₂ ∧
    compOpW compOpW25 cm₁ = compOpW compOpW25 cm₂ ∧ compQW qW cm₁ = compQW qW cm₂ ∧ compSamps cm₁ = compSamps cm₂ := by
  dsimp only [pureC]; have heq := pureC_inlR_renameM ξ c h1 h2; dsimp only [pureC] at heq; rw [heq]
  exact ⟨compNodes_renameM ξ _, compLen_renameM E EC ξ _, compOpW_renameM (O := atomicPureOps ℓ Pt) compOpW25 ξ _, compQW_renameM qW ξ _, compSamps_renameM ξ _⟩

private theorem ures_compN_mk_false (n l w m q : ℕ) : (URes.mk false n l w m q).compN = n := rfl
private theorem qf_ite_false {c : Bool} {u₁ u₂ : URes} (h1 : u₁.qf = true) (h : ¬((if c = true then u₁ else u₂).qf = true)) : c = false := by cases c <;> simp [h1] at h ⊢

section ConcreteExtCodeCLen
variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
private theorem concreteExtCodeC_iteLen (sc : SampCode I) (qc : QueryCode I) (lb lc ld : ℕ) : (concreteExtCodeC (O := O) sc qc).iteLen lb lc ld = lb + 4 + (ld + 2 + lc) := rfl
private theorem concreteExtCodeC_caseOptLen (sc : SampCode I) (qc : QueryCode I) (le ln ls : ℕ) : (concreteExtCodeC (O := O) sc qc).caseOptLen le ln ls = le + 4 + (ln + 2 + (9 + ls + 6)) := rfl
private theorem concreteExtCodeC_caseSumLen (sc : SampCode I) (qc : QueryCode I) (le ll lr : ℕ) : (concreteExtCodeC (O := O) sc qc).caseSumLen le ll lr = le + 7 + (9 + ll + 6 + 2 + (9 + lr + 6)) := rfl
private theorem concreteExtCodeC_iterLen (sc : SampCode I) (qc : QueryCode I) (n le lb) : (concreteExtCodeC (O := O) sc qc).iterLen n le lb = le + lb + 28 := rfl
private theorem concreteExtCodeC_findMLen (sc : SampCode I) (qc : QueryCode I) (K le lp) : (concreteExtCodeC (O := O) sc qc).findMLen K le lp = le + lp + 47 := rfl
private theorem concreteExtCodeC_anyMLen (sc : SampCode I) (qc : QueryCode I) (K le lp) : (concreteExtCodeC (O := O) sc qc).anyMLen K le lp = le + lp + 47 := rfl
private theorem concreteExtCodeC_mapMLen (sc : SampCode I) (qc : QueryCode I) (K le lf) : (concreteExtCodeC (O := O) sc qc).mapMLen K le lf = le + lf + 52 := rfl
private theorem concreteExtCodeC_consumeFirstMLen (sc : SampCode I) (qc : QueryCode I) (K ll lp lm) : (concreteExtCodeC (O := O) sc qc).consumeFirstMLen K ll lp lm = ll + lp + lm + 104 := rfl
private theorem concreteExtCodeC_foldMLen (sc : SampCode I) (qc : QueryCode I) (K ll lz lf) : (concreteExtCodeC (O := O) sc qc).foldMLen K ll lz lf = ll + lz + lf + 47 := rfl
end ConcreteExtCodeCLen

set_option maxHeartbeats 800000 in
private theorem liftE_pure_uExprG_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {ιW : Type} {W : OracleSpec ιW}
    (hWin : RAMWordWindow w) (hℓ : 9 * ℓ + 2 ≤ 2 ^ 193) (MP : ModelPrimArgs ℓ Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (sc : SampCode (e2eIface ℓ Pt W MP I))
    (qc : QueryCode (e2eIface ℓ Pt W MP I)) (qW : (e2eIface ℓ Pt W MP I).Tag → ℕ)
    (hQL : ∀ o ho, Inst1.isNonHmacE2EOp o = true → qc.lQ (.inl (.inl ⟨o, ho⟩)) + 6 ≤ aOpQL o)
    (hQW : ∀ o ho, qW (.inl (.inl ⟨o, ho⟩)) ≤ aOpQW o) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t),
      ExprOps (fun o => Inst1.isNonHmacE2EOp o = true) e →
      ∀ (hPure : CompOps IsPureE2EOp (Comp.inlR _ (e2eRest ℓ Pt W) (liftE I (modelE ℓ Pt W) (modelRawTbl ℓ Pt W MP) (noStbl I) e))),
      let cm := pureC (Comp.inlR _ (e2eRest ℓ Pt W) (liftE I (modelE ℓ Pt W) (modelRawTbl ℓ Pt W MP) (noStbl I) e)) hPure
      let u := uExprG aIsC aOpL aOpW aOpQL aOpQW e
      compNodes cm ≤ u.compN ∧ compileComp.compLen (compFullEMFInst ℓ Pt w hWin) (concreteExtCodeC sc qc) cm ≤ u.len + u.qLen ∧
      compOpW compOpW25 cm + compQW qW cm ≤ u.opW ∧ compSamps cm = 0 := by
  intro Γ t e hNH hPure
  have hQFreeE : ∀ {Γ' t'} (e' : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ' t')
      (hP' : CompOps IsPureE2EOp (Comp.inlR _ (e2eRest ℓ Pt W) (.ret e'))),
      let cm' := pureC (Comp.inlR _ (e2eRest ℓ Pt W) (.ret e')) hP'
      let u' := uExprG aIsC aOpL aOpW aOpQL aOpQW e'
      compNodes cm' ≤ u'.compN ∧ compileComp.compLen (compFullEMFInst ℓ Pt w hWin) (concreteExtCodeC (O := atomicPureOps ℓ Pt) sc qc) cm' ≤ u'.len + u'.qLen ∧
      compOpW compOpW25 cm' + compQW qW cm' ≤ u'.opW ∧ compSamps cm' = 0 := by
    intro Γ' t' e' hP'; obtain ⟨hq, hn, hl, hw⟩ := exprLen_exprUnInl w hWin hℓ e' hP'; dsimp only [pureE] at hn hl hw
    exact ⟨by simp only [pureC, Comp.inlR, compUnInl, compNodes, URes.compN, hq, ↓reduceIte]; omega,
      by simp only [pureC, Comp.inlR, compUnInl, compileComp.compLen]; exact hl.trans (Nat.le_add_right _ _),
      by simp only [pureC, Comp.inlR, compUnInl, compOpW, compQW, Nat.add_zero]; exact hw, rfl⟩
  have hRename := fun {Γ' Δ' t'} (ξ : ∀ ⦃u⦄, Var Γ' u → Var Δ' u) (c' : Comp _ _ Γ' t') hP₁ hP₂ =>
    pureC_inlR_renameM_stats (compFullEMFInst ℓ Pt w hWin) (concreteExtCodeC (O := atomicPureOps ℓ Pt) sc qc) qW ξ c' hP₁ hP₂
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => exact hQFreeE _ hPure
  | op o a iha =>
      by_cases htbl : (modelRawTbl ℓ Pt W MP o).isSome = true
      · have hisC : aIsC o = true := by rcases o with (_ | _) | _; exact Bool.noConfusion htbl; rfl; rfl
        simp only [liftE, htbl, ↓reduceDIte, Comp.inlR] at hPure ⊢
        obtain ⟨hnA, hlA, hwA, hsA⟩ := iha hNH.2 hPure.1
        obtain ⟨_, hnp, hlp, hwp, _⟩ := modelRawTbl_post_bounds (W := W) MP o htbl
        obtain ⟨_, hnP, hlP, hwP⟩ := exprLen_exprUnInl w hWin hℓ _ hPure.2.2; dsimp only [pureE] at hnP hlP hwP
        have := (le_of_eq (hnP.trans (congrArg URes.nodes (uExprG_renameM aIsC aOpL aOpW aOpQL aOpQW _ _)))).trans hnp
        have := (hlP.trans (le_of_eq (congrArg URes.len (uExprG_renameM aIsC aOpL aOpW aOpQL aOpQW _ _)))).trans hlp
        have := (hwP.trans (le_of_eq (congrArg URes.opW (uExprG_renameM aIsC aOpL aOpW aOpQL aOpQW _ _)))).trans hwp
        have := hQL o htbl hNH.1; have := hQW o htbl
        have hqL_eq : (concreteExtCodeC (O := atomicPureOps ℓ Pt) sc qc).queryLen (.inl (.inl ⟨o, htbl⟩)) 6 = 6 + qc.lQ (.inl (.inl ⟨o, htbl⟩)) + 6 := rfl
        simp only [uExprG, hisC, ↓reduceIte, ures_compN_mk_false, pureC, compUnInl, exprUnInl, compNodes, compileComp.compLen, compOpW, compQW, compSamps, exprNodes, exprLen, exprOpW] at *
        rw [hqL_eq]; exact ⟨by omega, by omega, by omega, by omega⟩
      · have hisC : aIsC o = false := by
          rcases o with (_ | cc) | ((⟨⟩ | ⟨⟩) | os | osp | op)
          · rfl
          · cases cc <;> exact absurd rfl htbl
          · exact absurd rfl htbl
          · exact absurd rfl htbl
          · cases os <;> exact absurd rfl htbl
          · cases osp <;> exact absurd rfl htbl
          · cases op <;> exact absurd rfl htbl
        simp only [liftE, htbl, Bool.false_eq_true, ↓reduceDIte, guardQ, qFree_modelRawTbl_eq (W := W) MP] at hPure ⊢
        split_ifs at hPure ⊢ with hqf
        · exact hQFreeE _ hPure
        · rcases o with (o | _) | _
          · simp only [uExprG, hisC, Bool.false_eq_true, ↓reduceIte] at hqf
            have hqaF := qf_ite_false rfl hqf; obtain ⟨hnA, hlA, hwA, hsA⟩ := iha hNH.2 hPure.1
            have := compFullEMFInst_opLen_tight ℓ Pt w hWin hℓ o 6
            dsimp only [pureC] at hnA hlA hwA hsA
            simp only [uExprG, hisC, hqaF, Bool.false_eq_true, ↓reduceIte, ures_compN_mk_false, aOpL, aOpW, pureC, Comp.inlR, compUnInl, exprUnInl, compNodes, compileComp.compLen, compOpW, compQW, compSamps, exprNodes, exprLen, exprOpW]
            exact ⟨by omega, by omega, by omega, by omega⟩
          · exact Bool.noConfusion hisC
          · exact Bool.noConfusion hisC
  | mulK _ a iha | divK _ a iha | modK _ a iha | not a iha | fst a iha | snd a iha
  | inl a iha | inr a iha | some a iha | len a iha | tconst a iha =>
      simp only [liftE, guardQ, qFree_modelRawTbl_eq (W := W) MP] at hPure ⊢; split_ifs at hPure ⊢ with hqf
      · exact hQFreeE _ hPure
      · simp only [uExprG] at hqf; have hqaF := qf_ite_false rfl hqf; obtain ⟨hnA, hlA, hwA, hsA⟩ := iha hNH hPure.1
        dsimp only [pureC] at hnA hlA hwA hsA
        simp only [uExprG, hqaF, Bool.false_eq_true, ↓reduceIte, ures_compN_mk_false, pureC, Comp.inlR, compUnInl, exprUnInl, compNodes, compileComp.compLen, compOpW, compQW, compSamps, exprNodes, exprLen, exprOpW]
        exact ⟨by omega, by omega, by omega, by omega⟩
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb | tget a b iha ihb =>
      simp only [liftE, guardQ, qFree_modelRawTbl_eq (W := W) MP] at hPure ⊢; split_ifs at hPure ⊢ with hqf
      · exact hQFreeE _ hPure
      · simp only [uExprG] at hqf; have habF := qf_ite_false rfl hqf; dsimp only [Comp.wk1] at hPure ⊢
        obtain ⟨hnA, hlA, hwA, hsA⟩ := iha hNH.1 hPure.1
        have hPb := compOps_inlR_of_renameM _ _ hPure.2.1; obtain ⟨hnB, hlB, hwB, hsB⟩ := ihb hNH.2 hPb
        obtain ⟨_, _, _, _, _⟩ := hRename _ _ hPure.2.1 hPb
        dsimp only [pureC] at *
        simp only [uExprG, habF, Bool.false_eq_true, ↓reduceIte, ures_compN_mk_false, Comp.inlR, compUnInl, exprUnInl, compNodes, compileComp.compLen, compOpW, compQW, compSamps, exprNodes, exprLen, exprOpW]
        exact ⟨by omega, by omega, by omega, by omega⟩
  | letE a b iha ihb =>
      simp only [liftE, guardQ, qFree_modelRawTbl_eq (W := W) MP] at hPure ⊢; split_ifs at hPure ⊢ with hqf
      · exact hQFreeE _ hPure
      · simp only [uExprG] at hqf; have habF := qf_ite_false rfl hqf
        obtain ⟨hnA, hlA, hwA, hsA⟩ := iha hNH.1 hPure.1; obtain ⟨hnB, hlB, hwB, hsB⟩ := ihb hNH.2 hPure.2
        dsimp only [pureC] at *
        simp only [uExprG, habF, Bool.false_eq_true, ↓reduceIte, ures_compN_mk_false, Comp.inlR, compUnInl, compNodes, compileComp.compLen, compOpW, compQW, compSamps]
        exact ⟨by omega, by omega, by omega, by omega⟩
  | ite c a b ihc iha ihb | caseOpt c a b ihc iha ihb | caseSum c a b ihc iha ihb =>
      simp only [liftE, guardQ, qFree_modelRawTbl_eq (W := W) MP] at hPure ⊢; split_ifs at hPure ⊢ with hqf
      · exact hQFreeE _ hPure
      · simp only [uExprG] at hqf; have hcabF := qf_ite_false rfl hqf; try dsimp only [Comp.wk1] at hPure ⊢
        obtain ⟨hnC, hlC, hwC, hsC⟩ := ihc hNH.1 hPure.1
        have hPa := compOps_inlR_of_renameM _ _ hPure.2.2.1; have hPb := compOps_inlR_of_renameM _ _ hPure.2.2.2
        obtain ⟨hnA, hlA, hwA, hsA⟩ := iha hNH.2.1 hPa; obtain ⟨hnB, hlB, hwB, hsB⟩ := ihb hNH.2.2 hPb
        obtain ⟨_, _, _, _, _⟩ := hRename _ _ hPure.2.2.1 hPa; obtain ⟨_, _, _, _, _⟩ := hRename _ _ hPure.2.2.2 hPb
        dsimp only [pureC] at *
        simp only [uExprG, hcabF, Bool.false_eq_true, ↓reduceIte, ures_compN_mk_false, Comp.inlR, compUnInl, exprUnInl, compNodes, compileComp.compLen, compOpW, compQW, compSamps, exprNodes, exprLen, exprOpW, concreteExtCodeC_iteLen, concreteExtCodeC_caseOptLen, concreteExtCodeC_caseSumLen]
        exact ⟨by omega, by omega, by omega, by omega⟩
  | findB K l p ihl ihp | anyB K l p ihl ihp | mapB K l p ihl ihp =>
      simp only [liftE, guardQ, qFree_modelRawTbl_eq (W := W) MP] at hPure ⊢; split_ifs at hPure ⊢ with hqf
      · exact hQFreeE _ hPure
      · simp only [uExprG] at hqf; have hlpF := qf_ite_false rfl hqf
        obtain ⟨hnL, hlL, hwL, hsL⟩ := ihl hNH.1 hPure.1
        have hPp := compOps_inlR_of_renameM _ _ hPure.2.2; obtain ⟨hnP, hlP, hwP, hsP⟩ := ihp hNH.2 hPp
        obtain ⟨_, _, _, _, _⟩ := hRename _ _ hPure.2.2 hPp
        dsimp only [pureC] at *
        simp only [uExprG, hlpF, Bool.false_eq_true, ↓reduceIte, ures_compN_mk_false, Comp.inlR, compUnInl, exprUnInl, compNodes, compileComp.compLen, compOpW, compQW, compSamps, exprNodes, exprLen, exprOpW, concreteExtCodeC_findMLen, concreteExtCodeC_anyMLen, concreteExtCodeC_mapMLen]
        exact ⟨by omega, by omega, by omega, by omega⟩
  | foldrB K l z f ihl ihz ihf =>
      simp only [liftE, guardQ, qFree_modelRawTbl_eq (W := W) MP] at hPure ⊢; split_ifs at hPure ⊢ with hqf
      · exact hQFreeE _ hPure
      · simp only [uExprG] at hqf; have hlzfF := qf_ite_false rfl hqf; dsimp only [Comp.wk2] at hPure ⊢
        obtain ⟨hnL, hlL, hwL, hsL⟩ := ihl hNH.1 hPure.1
        have hPz := compOps_inlR_of_renameM _ _ hPure.2.2.1; have hPf := compOps_inlR_of_renameM _ _ hPure.2.2.2.2.2
        obtain ⟨hnZ, hlZ, hwZ, hsZ⟩ := ihz hNH.2.1 hPz; obtain ⟨hnF, hlF, hwF, hsF⟩ := ihf hNH.2.2 hPf
        obtain ⟨_, _, _, _, _⟩ := hRename _ _ hPure.2.2.1 hPz; obtain ⟨_, _, _, _, _⟩ := hRename _ _ hPure.2.2.2.2.2 hPf
        dsimp only [pureC] at *
        simp only [uExprG, hlzfF, Bool.false_eq_true, ↓reduceIte, ures_compN_mk_false, Comp.inlR, compUnInl, exprUnInl, compNodes, compileComp.compLen, compOpW, compQW, compSamps, exprNodes, exprLen, exprOpW, concreteExtCodeC_foldMLen]
        exact ⟨by omega, by omega, by omega, by omega⟩
  | tset m i a ihm ihi iha =>
      simp only [liftE, guardQ, qFree_modelRawTbl_eq (W := W) MP] at hPure ⊢; split_ifs at hPure ⊢ with hqf
      · exact hQFreeE _ hPure
      · simp only [uExprG] at hqf; have hmiaF := qf_ite_false rfl hqf; dsimp only [Comp.wk1, Comp.wk2] at hPure ⊢
        obtain ⟨hnM, hlM, hwM, hsM⟩ := ihm hNH.1 hPure.1
        have hPi := compOps_inlR_of_renameM _ _ hPure.2.1; have hPa := compOps_inlR_of_renameM _ _ hPure.2.2.1
        obtain ⟨hnI, hlI, hwI, hsI⟩ := ihi hNH.2.1 hPi; obtain ⟨hnA, hlA, hwA, hsA⟩ := iha hNH.2.2 hPa
        obtain ⟨_, _, _, _, _⟩ := hRename _ _ hPure.2.1 hPi; obtain ⟨_, _, _, _, _⟩ := hRename _ _ hPure.2.2.1 hPa
        dsimp only [pureC] at *
        simp only [uExprG, hmiaF, Bool.false_eq_true, ↓reduceIte, ures_compN_mk_false, Comp.inlR, compUnInl, exprUnInl, compNodes, compileComp.compLen, compOpW, compQW, compSamps, exprNodes, exprLen, exprOpW]
        exact ⟨by omega, by omega, by omega, by omega⟩

set_option maxHeartbeats 800000 in
private theorem liftC_pure_uCompG_le {ℓ w gQ gQW : ℕ} {Pt : Type} [BitCodec Pt] {ιW : Type} {W : OracleSpec ιW}
    (hWin : RAMWordWindow w) (hℓ : 9 * ℓ + 2 ≤ 2 ^ 193) (MP : ModelPrimArgs ℓ Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (sc : SampCode (e2eIface ℓ Pt W MP I)) (hSmpL : ∀ s, sc.lS s ≤ 47)
    (qc : QueryCode (e2eIface ℓ Pt W MP I)) (qW : (e2eIface ℓ Pt W MP I).Tag → ℕ)
    (hQL : ∀ o ho, Inst1.isNonHmacE2EOp o = true → qc.lQ (.inl (.inl ⟨o, ho⟩)) + 6 ≤ aOpQL o)
    (hQW : ∀ o ho, qW (.inl (.inl ⟨o, ho⟩)) ≤ aOpQW o)
    (hGQL : ∀ g : I.Tag, qc.lQ (.inl (.inr (.inr g))) + 6 ≤ gQ) (hGQW : ∀ g : I.Tag, qW (.inl (.inr (.inr g))) ≤ gQW) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) I Γ t),
      CompOps (fun o => Inst1.isNonHmacE2EOp o = true) c →
      ∀ (hPure : CompOps IsPureE2EOp (Comp.inlR _ (e2eRest ℓ Pt W) (liftC I (modelE ℓ Pt W) (modelRawTbl ℓ Pt W MP) (noStbl I) c))),
      let cm := pureC (Comp.inlR _ (e2eRest ℓ Pt W) (liftC I (modelE ℓ Pt W) (modelRawTbl ℓ Pt W MP) (noStbl I) c)) hPure
      let u := uCompG aIsC aOpL aOpW aOpQL aOpQW gQ c
      compNodes cm ≤ u.nodes ∧ compLen (compFullEMFInst ℓ Pt w hWin) (concreteExtCodeC sc qc) cm ≤ u.len + u.qLen ∧
      compOpW compOpW25 cm + compQW qW cm ≤ u.opW + u.gameQ * gQW ∧ compSamps cm ≤ u.samps ∧ compLitW cm ≤ 6 * c.size := by
  intro Γ t c hNH hPure
  suffices hAll :
      let cm := pureC (Comp.inlR _ (e2eRest ℓ Pt W) (liftC I (modelE ℓ Pt W) (modelRawTbl ℓ Pt W MP) (noStbl I) c)) hPure
      let u := uCompG aIsC aOpL aOpW aOpQL aOpQW gQ c
      compNodes cm ≤ u.nodes ∧ compileComp.compLen (compFullEMFInst ℓ Pt w hWin) (concreteExtCodeC (O := atomicPureOps ℓ Pt) sc qc) cm ≤ u.len + u.qLen ∧
      compOpW compOpW25 cm + compQW qW cm ≤ u.opW + u.gameQ * gQW ∧ compSamps cm ≤ u.samps by
    refine ⟨hAll.1, hAll.2.1, hAll.2.2.1, hAll.2.2.2, ?_⟩
    rw [compLitW_compUnInl, compLitW_compUnInl, compLitW_inlR]
    exact compLitW_liftC_le_6_size I (modelE ℓ Pt W) (modelRawTbl ℓ Pt W MP) (noStbl I) (fun o ho => (modelRawTbl_post_bounds (W := W) MP o ho).2.2.2.2) c
  have hRename := fun {Γ' Δ' t'} (ξ : ∀ ⦃u⦄, Var Γ' u → Var Δ' u) (c' : Comp _ _ Γ' t') hP₁ hP₂ =>
    pureC_inlR_renameM_stats (compFullEMFInst ℓ Pt w hWin) (concreteExtCodeC (O := atomicPureOps ℓ Pt) sc qc) qW ξ c' hP₁ hP₂
  induction c with
  | ret e =>
      obtain ⟨hn, hl, hw, hs⟩ := liftE_pure_uExprG_le hWin hℓ MP I sc qc qW hQL hQW e hNH hPure
      exact ⟨hn, hl, by simp only [liftC, uCompG]; omega, by simp only [liftC, uCompG]; omega⟩
  | bind _ _ ihc ihk =>
      obtain ⟨_, _, _, _⟩ := ihc hNH.1 hPure.1; obtain ⟨_, _, _, _⟩ := ihk hNH.2 hPure.2
      dsimp only [pureC] at *
      simp only [liftC, Comp.inlR, compUnInl, uCompG, compNodes, compileComp.compLen, compOpW, compQW, compSamps]
      exact ⟨by omega, by omega, by rw [Nat.add_mul]; omega, by omega⟩
  | ite b _ _ ihc ihd | caseOpt b _ _ ihc ihd | caseSum b _ _ ihc ihd =>
      simp only [liftC, qFree_modelRawTbl_eq (W := W) MP] at hPure ⊢
      by_cases hqf : (uExprG aIsC aOpL aOpW aOpQL aOpQW b).qf = true
      · simp only [hqf, ↓reduceIte, Comp.inlR] at hPure ⊢
        obtain ⟨_, hnb, hlb, hwb⟩ := exprLen_exprUnInl w hWin hℓ b hPure.1; dsimp only [pureE] at hnb hlb hwb
        obtain ⟨_, _, _, _⟩ := ihc hNH.2.1 hPure.2.1; obtain ⟨_, _, _, _⟩ := ihd hNH.2.2 hPure.2.2
        dsimp only [pureC] at *
        simp only [uCompG, hqf, ↓reduceIte, compUnInl, compNodes, compileComp.compLen, compOpW, compQW, compSamps, concreteExtCodeC_iteLen, concreteExtCodeC_caseOptLen, concreteExtCodeC_caseSumLen]
        exact ⟨by omega, by omega, by rw [Nat.add_mul]; omega, by omega⟩
      · simp only [hqf, ↓reduceIte, Bool.false_eq_true, Comp.inlR, Comp.wk1] at hPure ⊢
        obtain ⟨_, _, _, _⟩ := liftE_pure_uExprG_le hWin hℓ MP I sc qc qW hQL hQW b hNH.1 hPure.1
        have hPc := compOps_inlR_of_renameM _ _ hPure.2.2.1; have hPd := compOps_inlR_of_renameM _ _ hPure.2.2.2
        obtain ⟨_, _, _, _⟩ := ihc hNH.2.1 hPc; obtain ⟨_, _, _, _⟩ := ihd hNH.2.2 hPd
        obtain ⟨_, _, _, _, _⟩ := hRename _ _ hPure.2.2.1 hPc; obtain ⟨_, _, _, _, _⟩ := hRename _ _ hPure.2.2.2 hPd
        dsimp only [pureC] at *
        simp only [uCompG, hqf, Bool.false_eq_true, ↓reduceIte, compUnInl, exprUnInl, compNodes, compileComp.compLen, compOpW, compQW, compSamps, exprNodes, exprLen, exprOpW, concreteExtCodeC_iteLen, concreteExtCodeC_caseOptLen, concreteExtCodeC_caseSumLen]
        exact ⟨by omega, by omega, by rw [Nat.add_mul]; omega, by omega⟩
  | sample s e =>
      simp only [liftC, noStbl, Option.isSome_none, Bool.false_eq_true, ↓reduceDIte, qFree_modelRawTbl_eq (W := W) MP] at hPure ⊢
      have := hSmpL s; have hsl_eq : ∀ l, (concreteExtCodeC (O := atomicPureOps ℓ Pt) sc qc).sampleLen s l = l + sc.lS s + 6 := fun _ => rfl
      by_cases hqf : (uExprG aIsC aOpL aOpW aOpQL aOpQW e).qf = true
      · simp only [hqf, ↓reduceIte, Comp.inlR] at hPure ⊢
        obtain ⟨_, hne, hle, hwe⟩ := exprLen_exprUnInl w hWin hℓ e hPure; dsimp only [pureE] at hne hle hwe
        simp only [uCompG, hqf, ↓reduceIte, pureC, compUnInl, compNodes, compileComp.compLen, compOpW, compQW, compSamps]; rw [hsl_eq]
        exact ⟨(Nat.add_le_add_left hne.le 1).trans_eq (Nat.add_comm 1 _), (Nat.add_le_add_right (Nat.add_le_add_right hle (sc.lS s)) 6).trans (by omega),
          by rw [Nat.add_zero, Nat.zero_mul, Nat.add_zero]; exact hwe, le_rfl⟩
      · simp only [hqf, ↓reduceIte, Bool.false_eq_true, Comp.inlR] at hPure ⊢
        obtain ⟨_, _, _, _⟩ := liftE_pure_uExprG_le hWin hℓ MP I sc qc qW hQL hQW e hNH hPure.1
        dsimp only [pureC] at *
        simp only [uCompG, hqf, Bool.false_eq_true, ↓reduceIte, compUnInl, exprUnInl, compNodes, compileComp.compLen, compOpW, compQW, compSamps, exprNodes, exprLen, exprOpW]; rw [hsl_eq]
        exact ⟨by omega, by omega, by omega, by omega⟩
  | query g e =>
      simp only [liftC, qFree_modelRawTbl_eq (W := W) MP] at hPure ⊢
      have := hGQL g; have := hGQW g; have hql_eq : ∀ l, (concreteExtCodeC (O := atomicPureOps ℓ Pt) sc qc).queryLen (.inl (.inr (.inr g))) l = l + qc.lQ (.inl (.inr (.inr g))) + 6 := fun _ => rfl
      by_cases hqf : (uExprG aIsC aOpL aOpW aOpQL aOpQW e).qf = true
      · simp only [hqf, ↓reduceIte, Comp.inlR] at hPure ⊢
        obtain ⟨_, hne, hle, hwe⟩ := exprLen_exprUnInl w hWin hℓ e hPure; dsimp only [pureE] at hne hle hwe
        simp only [uCompG, hqf, ↓reduceIte, pureC, compUnInl, compNodes, compileComp.compLen, compOpW, compQW, compSamps]; rw [hql_eq]
        exact ⟨(Nat.add_le_add_left hne.le 1).trans_eq (Nat.add_comm 1 _), (Nat.add_le_add_right (Nat.add_le_add_right hle _) 6).trans (by omega),
          Nat.add_le_add hwe (by rw [Nat.one_mul]; exact hGQW g), le_rfl⟩
      · simp only [hqf, ↓reduceIte, Bool.false_eq_true, Comp.inlR] at hPure ⊢
        obtain ⟨_, _, _, _⟩ := liftE_pure_uExprG_le hWin hℓ MP I sc qc qW hQL hQW e hNH hPure.1
        dsimp only [pureC] at *
        simp only [uCompG, hqf, Bool.false_eq_true, ↓reduceIte, compUnInl, exprUnInl, compNodes, compileComp.compLen, compOpW, compQW, compSamps, exprNodes, exprLen, exprOpW]; rw [hql_eq]
        exact ⟨by omega, by omega, by omega, by omega⟩
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
      simp only [liftC, qFree_modelRawTbl_eq (W := W) MP] at hPure ⊢
      by_cases hqf : (uExprG aIsC aOpL aOpW aOpQL aOpQW e).qf = true
      · simp only [hqf, ↓reduceIte, Comp.inlR] at hPure ⊢
        obtain ⟨_, hne, hle, hwe⟩ := exprLen_exprUnInl w hWin hℓ e hPure.1; dsimp only [pureE] at hne hle hwe
        obtain ⟨_, _, _, _⟩ := ih hNH.2 hPure.2
        dsimp only [pureC] at *
        simp only [uCompG, hqf, ↓reduceIte, compUnInl, compNodes, compileComp.compLen, compOpW, compQW, compSamps, concreteExtCodeC_iterLen, concreteExtCodeC_findMLen, concreteExtCodeC_anyMLen, concreteExtCodeC_mapMLen]
        exact ⟨by omega, by omega, by omega, by omega⟩
      · simp only [hqf, ↓reduceIte, Bool.false_eq_true, Comp.inlR] at hPure ⊢
        obtain ⟨_, _, _, _⟩ := liftE_pure_uExprG_le hWin hℓ MP I sc qc qW hQL hQW e hNH.1 hPure.1
        have hPb := compOps_inlR_of_renameM _ _ hPure.2.2; obtain ⟨_, _, _, _⟩ := ih hNH.2 hPb
        obtain ⟨_, _, _, _, _⟩ := hRename _ _ hPure.2.2 hPb
        dsimp only [pureC] at *
        simp only [uCompG, hqf, Bool.false_eq_true, ↓reduceIte, compUnInl, exprUnInl, compNodes, compileComp.compLen, compOpW, compQW, compSamps, exprNodes, exprLen, exprOpW, concreteExtCodeC_iterLen, concreteExtCodeC_findMLen, concreteExtCodeC_anyMLen, concreteExtCodeC_mapMLen]
        exact ⟨by omega, by omega, by omega, by omega⟩
  | consumeFirstM K l _ mk ih =>
      simp only [liftC, qFree_modelRawTbl_eq (W := W) MP] at hPure ⊢
      by_cases hqf : ((uExprG aIsC aOpL aOpW aOpQL aOpQW l).qf && (uExprG aIsC aOpL aOpW aOpQL aOpQW mk).qf) = true
      · simp only [hqf, ↓reduceIte, Comp.inlR] at hPure ⊢
        obtain ⟨_, hnl, hll, hwl⟩ := exprLen_exprUnInl w hWin hℓ l hPure.1
        obtain ⟨_, _, _, _⟩ := ih hNH.2.1 hPure.2.1
        obtain ⟨_, hnm, hlm, hwm⟩ := exprLen_exprUnInl w hWin hℓ mk hPure.2.2; dsimp only [pureE] at hnl hll hwl hnm hlm hwm
        dsimp only [pureC] at *
        simp only [uCompG, hqf, ↓reduceIte, compUnInl, compNodes, compileComp.compLen, compOpW, compQW, compSamps, concreteExtCodeC_consumeFirstMLen]
        exact ⟨by omega, by omega, by omega, by omega⟩
      · simp only [hqf, ↓reduceIte, Bool.false_eq_true, Comp.inlR] at hPure ⊢
        obtain ⟨_, _, _, _⟩ := liftE_pure_uExprG_le hWin hℓ MP I sc qc qW hQL hQW l hNH.1 hPure.1
        have hPmk := compOps_inlR_of_renameM _ _ hPure.2.1.2.1; have hPp := compOps_inlR_of_renameM _ _ hPure.2.2.1.2.1.2
        obtain ⟨_, _, _, _⟩ := liftE_pure_uExprG_le hWin hℓ MP I sc qc qW hQL hQW mk hNH.2.2 hPmk
        obtain ⟨_, _, _, _⟩ := ih hNH.2.1 hPp
        obtain ⟨_, _, _, _, _⟩ := hRename _ _ hPure.2.1.2.1 hPmk; obtain ⟨_, _, _, _, _⟩ := hRename _ _ hPure.2.2.1.2.1.2 hPp
        have : (compFullEMFInst ℓ Pt w hWin).mapBLen K (6 + 9) (6 + 9) ≤ (6 + 9) + (6 + 9) + 52 := by show (6 + 9) + (6 + 9) + 52 ≤ _; omega
        dsimp only [pureC] at *
        simp only [uCompG, hqf, Bool.false_eq_true, ↓reduceIte, compUnInl, exprUnInl, compNodes, compileComp.compLen, compOpW, compQW, compSamps, exprNodes, exprLen, exprOpW, concreteExtCodeC_mapMLen, concreteExtCodeC_consumeFirstMLen]
        exact ⟨by omega, by omega, by omega, by omega⟩
  | foldM _ l z _ ih =>
      simp only [liftC, qFree_modelRawTbl_eq (W := W) MP] at hPure ⊢
      by_cases hqf : ((uExprG aIsC aOpL aOpW aOpQL aOpQW l).qf && (uExprG aIsC aOpL aOpW aOpQL aOpQW z).qf) = true
      · simp only [hqf, ↓reduceIte, Comp.inlR] at hPure ⊢
        obtain ⟨_, hnl, hll, hwl⟩ := exprLen_exprUnInl w hWin hℓ l hPure.1
        obtain ⟨_, hnz, hlz, hwz⟩ := exprLen_exprUnInl w hWin hℓ z hPure.2.1; dsimp only [pureE] at hnl hll hwl hnz hlz hwz
        obtain ⟨_, _, _, _⟩ := ih hNH.2.2 hPure.2.2
        dsimp only [pureC] at *
        simp only [uCompG, hqf, ↓reduceIte, compUnInl, compNodes, compileComp.compLen, compOpW, compQW, compSamps, concreteExtCodeC_foldMLen]
        exact ⟨by omega, by omega, by omega, by omega⟩
      · simp only [hqf, ↓reduceIte, Bool.false_eq_true, Comp.inlR, Comp.wk1] at hPure ⊢
        obtain ⟨_, _, _, _⟩ := liftE_pure_uExprG_le hWin hℓ MP I sc qc qW hQL hQW l hNH.1 hPure.1
        have hPz := compOps_inlR_of_renameM _ _ hPure.2.1; have hPf := compOps_inlR_of_renameM _ _ hPure.2.2.2.2
        obtain ⟨_, _, _, _⟩ := liftE_pure_uExprG_le hWin hℓ MP I sc qc qW hQL hQW z hNH.2.1 hPz
        obtain ⟨_, _, _, _⟩ := ih hNH.2.2 hPf
        obtain ⟨_, _, _, _, _⟩ := hRename _ _ hPure.2.1 hPz; obtain ⟨_, _, _, _, _⟩ := hRename _ _ hPure.2.2.2.2 hPf
        dsimp only [pureC] at *
        simp only [uCompG, hqf, Bool.false_eq_true, ↓reduceIte, compUnInl, exprUnInl, compNodes, compileComp.compLen, compOpW, compQW, compSamps, exprNodes, exprLen, exprOpW, concreteExtCodeC_foldMLen]
        exact ⟨by omega, by omega, by omega, by omega⟩

private theorem qEncBundle32OkPureE_tight_bounds {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w : ℕ) (hWin : RAMWordWindow w) (hℓ : 9 * ℓ + 2 ≤ 2 ^ 193) {σ : Ty (atomicSig ℓ Pt)} :
    let e := qEncBundle32OkPureE S ℓ Pt (σ := σ)
    exprNodes e ≤ 110 ∧ exprLen (compFullEMFInst ℓ Pt w hWin) e ≤ 1200 ∧ exprOpW compOpW25 e ≤ 400 ∧ exprLitW e ≤ 100 := by
  have hOp := compFullEMFInst_opLen_tight ℓ Pt w hWin hℓ (.pbytesLen 32)
  have hOpLen : compOpLen (.pbytesLen 32) = 48 := rfl; have hOpW : compOpW25 (.pbytesLen 32) = 16 := rfl
  refine ⟨by dsimp only [qEncBundle32OkPureE, bundle32OkPureE, exprNodes]; decide, ?_,
    by dsimp only [qEncBundle32OkPureE, bundle32OkPureE, HaltedPrefixGuardedDefs.pbytesLen32PureOp, exprOpW, hOpW]; decide,
    by dsimp only [qEncBundle32OkPureE, bundle32OkPureE, exprLitW, bits]; decide⟩
  dsimp only [qEncBundle32OkPureE, bundle32OkPureE, HaltedPrefixGuardedDefs.pbytesLen32PureOp, exprLen]
  have h1 := hOp (6 + 9); have h2 := hOp (6 + 9 + 9 + 9); have h3 := hOp (6 + 9); rw [hOpLen] at h1 h2 h3; omega

private theorem guardPurePrefixRed2_tight_bounds {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w : ℕ) (hWin : RAMWordWindow w) (hℓ : 9 * ℓ + 2 ≤ 2 ^ 193)
    {I : Iface (atomicSig ℓ Pt) (_root_.unifSpec + (MPrimG ℓ Pt + SessG ℓ))}
    (sc : SampCode I) (qc : QueryCode I) (qW : I.Tag → ℕ)
    (Rp : TwoStageCostedReduction (atomicPureOps ℓ Pt) I (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool) :
    let Rp' := HaltedPrefixGuardedDefs.guardPurePrefixRed2 S ℓ w Rp
    let E := compFullEMF ℓ Pt w (extraTblOfTwoOps (compTwoOpsInst ℓ Pt w hWin))
    let EC := concreteExtCodeC (O := atomicPureOps ℓ Pt) sc qc
    (compNodes Rp'.handlePre ≤ compNodes Rp.handlePre + 125 ∧ compLen E EC Rp'.handlePre ≤ compLen E EC Rp.handlePre + 1300 ∧
     compOpW compOpW25 Rp'.handlePre + compQW qW Rp'.handlePre ≤ compOpW compOpW25 Rp.handlePre + compQW qW Rp.handlePre + 400 ∧
     compSamps Rp'.handlePre = compSamps Rp.handlePre ∧ compLitW Rp'.handlePre ≤ compLitW Rp.handlePre + 100) ∧
    (compNodes Rp'.handlePost ≤ compNodes Rp.handlePost + 125 ∧ compLen E EC Rp'.handlePost ≤ compLen E EC Rp.handlePost + 1300 ∧
     compOpW compOpW25 Rp'.handlePost + compQW qW Rp'.handlePost ≤ compOpW compOpW25 Rp.handlePost + compQW qW Rp.handlePost + 400 ∧
     compSamps Rp'.handlePost = compSamps Rp.handlePost ∧ compLitW Rp'.handlePost ≤ compLitW Rp.handlePost + 100) := by
  intro Rp' E EC
  obtain ⟨hGN0, hGL0, hGW0, hGLit0⟩ := qEncBundle32OkPureE_tight_bounds S ℓ w hWin hℓ (σ := Rp.σ)
  have hGN : exprNodes (Γ := [Rp.σ, (e2eTargetGameCodecSat S ℓ Pt w).Q]) (qEncBundle32OkPureE S ℓ Pt (σ := Rp.σ)) ≤ 110 := hGN0
  have hGL : exprLen E (Γ := [Rp.σ, (e2eTargetGameCodecSat S ℓ Pt w).Q]) (qEncBundle32OkPureE S ℓ Pt (σ := Rp.σ)) ≤ 1200 := hGL0
  have hGW : exprOpW compOpW25 (Γ := [Rp.σ, (e2eTargetGameCodecSat S ℓ Pt w).Q]) (qEncBundle32OkPureE S ℓ Pt (σ := Rp.σ)) ≤ 400 := hGW0
  have hGLit : exprLitW (Γ := [Rp.σ, (e2eTargetGameCodecSat S ℓ Pt w).Q]) (qEncBundle32OkPureE S ℓ Pt (σ := Rp.σ)) ≤ 100 := hGLit0
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · dsimp only [Rp', HaltedPrefixGuardedDefs.guardPurePrefixRed2, compNodes, exprNodes]; omega
  · dsimp only [Rp', HaltedPrefixGuardedDefs.guardPurePrefixRed2, compLen, compileComp.compLen, EC, exprLen]; rw [concreteExtCodeC_iteLen]; omega
  · dsimp only [Rp', HaltedPrefixGuardedDefs.guardPurePrefixRed2, compOpW, compQW, exprOpW]; omega
  · dsimp only [Rp', HaltedPrefixGuardedDefs.guardPurePrefixRed2, compSamps]; omega
  · dsimp only [Rp', HaltedPrefixGuardedDefs.guardPurePrefixRed2, compLitW, exprLitW]; omega
  · dsimp only [Rp', HaltedPrefixGuardedDefs.guardPurePrefixRed2, compNodes, exprNodes]; omega
  · dsimp only [Rp', HaltedPrefixGuardedDefs.guardPurePrefixRed2, compLen, compileComp.compLen, EC, exprLen]; rw [concreteExtCodeC_iteLen]; omega
  · dsimp only [Rp', HaltedPrefixGuardedDefs.guardPurePrefixRed2, compOpW, compQW, exprOpW]; omega
  · dsimp only [Rp', HaltedPrefixGuardedDefs.guardPurePrefixRed2, compSamps]; omega
  · dsimp only [Rp', HaltedPrefixGuardedDefs.guardPurePrefixRed2, compLitW, exprLitW]; omega

end UnliftedAstBounds

/-! ## §5. Master Tight `descBits` Closers (`kindRed ≤ 2 ^ 26` / `2 ^ 34`, `prefixRedG ≤ 2 ^ 28` / `2 ^ 36`) -/

section MasterDescBits

private theorem compNatFB_HB_le_193 {w nIO : ℕ} (hWin : RAMWordWindow w) (hFits : Fits w nIO) :
    compNatFB nIO ≤ 2 ^ 193 ∧ compNatHB nIO ≤ 2 ^ 193 := by
  have hn192 : nIO < 2 ^ 192 := lt_of_lt_of_le hFits (Nat.pow_le_pow_right (by decide) hWin.2)
  have : (756000016 : ℕ) < 2 ^ 192 := by norm_num
  have : (2 : ℕ) ^ 192 + 2 ^ 192 = 2 ^ 193 := by norm_num
  exact ⟨by dsimp only [compNatFB]; omega, by dsimp only [compNatHB]; omega⟩

private theorem compQW_inlR {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'} {I : Iface S T'}
    (Rt : RestQ S T') (qC : (Iface.addRest I Rt).Tag → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), compQW qC (Comp.inlR I Rt c) = compQW (fun g => qC (.inl g)) c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      simp only [Comp.inlR, compQW, compQW_inlR Rt qC c, compQW_inlR Rt qC k]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      simp only [Comp.inlR, compQW, compQW_inlR Rt qC b]

private theorem compQW_compUnInl {S : Sig} {O₁ O₂ : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (qC : I.Tag → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp (Ops.sum O₁ O₂) I Γ t) (h : CompOps IsInlOp c),
      compQW qC (compUnInl c h) = compQW qC c
  | _, _, .ret _, _ | _, _, .sample _ _, _ | _, _, .query _ _, _ => rfl
  | _, _, .bind c k, h => by simp only [compUnInl, compQW, compQW_compUnInl qC c h.1, compQW_compUnInl qC k h.2]
  | _, _, .ite _ c d, h | _, _, .caseOpt _ c d, h | _, _, .caseSum _ c d, h => by simp only [compUnInl, compQW, compQW_compUnInl qC c h.2.1, compQW_compUnInl qC d h.2.2]
  | _, _, .iter _ _ b, h | _, _, .findM _ _ b, h | _, _, .anyM _ _ b, h | _, _, .mapM _ _ b, h => by simp only [compUnInl, compQW, compQW_compUnInl qC b h.2]
  | _, _, .consumeFirstM _ _ b _, h => by simp only [compUnInl, compQW, compQW_compUnInl qC b h.2.1]
  | _, _, .foldM _ _ _ b, h => by simp only [compUnInl, compQW, compQW_compUnInl qC b h.2.2]

private theorem isSome_modelRawTbl_eq_aIsC {ℓ : ℕ} {Pt : Type} {ιW : Type} {W : OracleSpec ιW}
    (MP : ModelPrimArgs ℓ Pt) (o : (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op) :
    (modelRawTbl ℓ Pt W MP o).isSome = aIsC o := by
  rcases o with (_ | cc) | ((⟨⟩ | ⟨⟩) | os | osp | op)
  · rfl
  · cases cc <;> rfl
  · rfl
  · rfl
  · cases os <;> rfl
  · cases osp <;> rfl
  · cases op <;> rfl

private theorem compQW_liftE_le {ℓ cM : ℕ} {Pt : Type} {ιW : Type} {W : OracleSpec ιW}
    (MP : ModelPrimArgs ℓ Pt) (I : Iface (atomicSig ℓ Pt) (_root_.unifSpec + W))
    (qC : (withOpQ I (modelE ℓ Pt W) (modelRawTbl ℓ Pt W MP) (noStbl I)).Tag → ℕ)
    (hM : ∀ o ho, qC (.inl ⟨o, ho⟩) ≤ cM) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t),
      compQW qC (liftE I (modelE ℓ Pt W) (modelRawTbl ℓ Pt W MP) (noStbl I) e) ≤
        (uExprG aIsC aOpL aOpW aOpQL aOpQW e).mprimQ * cM := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => simp only [liftE, compQW]; exact Nat.zero_le _
  | op o a ih =>
      simp only [liftE, guardQ, qFree_modelRawTbl_eq (W := W) MP]
      have his := isSome_modelRawTbl_eq_aIsC (W := W) MP o
      split_ifs with h1 h2
      · have ha : aIsC o = true := his.symm.trans h1; have := hM o h1
        simp only [compQW, uExprG, ha, ↓reduceIte]; rw [Nat.add_mul, Nat.one_mul]; omega
      · simp only [compQW]; exact Nat.zero_le _
      · have ha : aIsC o = false := Bool.eq_false_iff.mpr fun h => h1 (his.trans h)
        simp only [uExprG, ha, Bool.false_eq_true, ↓reduceIte] at h2
        have hqaf := qf_ite_false rfl h2; simp only [compQW, uExprG, ha, hqaf, Bool.false_eq_true, ↓reduceIte]; omega
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih =>
      simp only [liftE, guardQ, qFree_modelRawTbl_eq (W := W) MP]; split_ifs with hqf
      · simp only [compQW]; exact Nat.zero_le _
      · simp only [uExprG] at hqf; have hqaf := qf_ite_false rfl hqf; simp only [compQW, uExprG, hqaf, Bool.false_eq_true, ↓reduceIte]; omega
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | letE _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb
  | appendL _ _ _ iha ihb | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb | tget _ _ iha ihb =>
      simp only [liftE, guardQ, qFree_modelRawTbl_eq (W := W) MP]; split_ifs with hqf
      · simp only [compQW]; exact Nat.zero_le _
      · simp only [uExprG] at hqf; have habf := qf_ite_false rfl hqf
        simp only [compQW, Comp.wk1, compQW_renameM, uExprG, habf, Bool.false_eq_true, ↓reduceIte]; rw [Nat.add_mul]; omega
  | ite _ _ _ ihc iha ihb | caseOpt _ _ _ ihc iha ihb | caseSum _ _ _ ihc iha ihb
  | foldrB _ _ _ _ ihc iha ihb | tset _ _ _ ihc iha ihb =>
      simp only [liftE, guardQ, qFree_modelRawTbl_eq (W := W) MP]; split_ifs with hqf
      · simp only [compQW]; exact Nat.zero_le _
      · simp only [uExprG] at hqf; have hcabf := qf_ite_false rfl hqf
        simp only [compQW, Comp.wk1, Comp.wk2, compQW_renameM, uExprG, hcabf, Bool.false_eq_true, ↓reduceIte]; rw [Nat.add_mul, Nat.add_mul]; omega

private theorem compQW_liftC_le {ℓ cM cG gQ : ℕ} {Pt : Type} {ιW : Type} {W : OracleSpec ιW}
    (MP : ModelPrimArgs ℓ Pt) (I : Iface (atomicSig ℓ Pt) (_root_.unifSpec + W))
    (qC : (withOpQ I (modelE ℓ Pt W) (modelRawTbl ℓ Pt W MP) (noStbl I)).Tag → ℕ)
    (hM : ∀ o ho, qC (.inl ⟨o, ho⟩) ≤ cM) (hG : ∀ g : I.Tag, qC (.inr (.inr g)) ≤ cG) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) I Γ t),
      compQW qC (liftC I (modelE ℓ Pt W) (modelRawTbl ℓ Pt W MP) (noStbl I) c) ≤
        (uCompG aIsC aOpL aOpW aOpQL aOpQW gQ c).mprimQ * cM + (uCompG aIsC aOpL aOpW aOpQL aOpQW gQ c).gameQ * cG := by
  intro Γ t c
  induction c with
  | ret e => have := compQW_liftE_le MP I qC hM e; simp only [liftC, uCompG, Nat.zero_mul, Nat.add_zero]; exact this
  | bind _ _ ihc ihk => simp only [liftC, compQW, uCompG]; rw [Nat.add_mul, Nat.add_mul]; omega
  | ite b _ _ ihc ihd | caseOpt b _ _ ihc ihd | caseSum b _ _ ihc ihd =>
      have := compQW_liftE_le MP I qC hM b; simp only [liftC, uCompG]
      split_ifs <;> simp only [compQW, Comp.wk1, compQW_renameM] <;> (repeat rw [Nat.add_mul]) <;> omega
  | sample _ e =>
      have := compQW_liftE_le MP I qC hM e
      simp only [liftC, noStbl, Option.isSome_none, Bool.false_eq_true, ↓reduceDIte, uCompG]
      cases qFree (modelRawTbl ℓ Pt W MP) e <;> simp only [Bool.false_eq_true, ↓reduceIte, compQW] <;> omega
  | query g e =>
      have := compQW_liftE_le MP I qC hM e; have := hG g; simp only [liftC, uCompG]
      cases qFree (modelRawTbl ℓ Pt W MP) e <;> simp only [Bool.false_eq_true, ↓reduceIte, compQW] <;> omega
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
      have := compQW_liftE_le MP I qC hM e; simp only [liftC, uCompG]
      split_ifs <;> simp only [compQW, compQW_renameM] <;> (repeat rw [Nat.add_mul]) <;> omega
  | consumeFirstM _ l _ mk ih =>
      have := compQW_liftE_le MP I qC hM l; have := compQW_liftE_le MP I qC hM mk; simp only [liftC, uCompG]
      split_ifs <;> simp only [compQW, compQW_renameM] <;> (repeat rw [Nat.add_mul]) <;> omega
  | foldM _ l z _ ih =>
      have := compQW_liftE_le MP I qC hM l; have := compQW_liftE_le MP I qC hM z; simp only [liftC, uCompG]
      split_ifs <;> simp only [compQW, Comp.wk1, compQW_renameM] <;> (repeat rw [Nat.add_mul]) <;> omega

private theorem compQW_pureC_liftC_le {ℓ cM cG gQ : ℕ} {Pt : Type} {ιW : Type} {W : OracleSpec ιW}
    (MP : ModelPrimArgs ℓ Pt) (I : Iface (atomicSig ℓ Pt) (_root_.unifSpec + W))
    (qC : (e2eIface ℓ Pt W MP I).Tag → ℕ) (hM : ∀ o ho, qC (.inl (.inl ⟨o, ho⟩)) ≤ cM)
    (hG : ∀ g : I.Tag, qC (.inl (.inr (.inr g))) ≤ cG) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) I Γ t)
    (hPure : CompOps IsPureE2EOp (Comp.inlR _ (e2eRest ℓ Pt W) (liftC I (modelE ℓ Pt W) (modelRawTbl ℓ Pt W MP) (noStbl I) c))) :
    compQW qC (pureC (Comp.inlR _ (e2eRest ℓ Pt W) (liftC I (modelE ℓ Pt W) (modelRawTbl ℓ Pt W MP) (noStbl I) c)) hPure) ≤
      (uCompG aIsC aOpL aOpW aOpQL aOpQW gQ c).mprimQ * cM + (uCompG aIsC aOpL aOpW aOpQL aOpQW gQ c).gameQ * cG := by
  dsimp only [pureC]; rw [compQW_compUnInl, compQW_compUnInl, compQW_inlR]; exact compQW_liftC_le MP I (fun g => qC (.inl g)) hM hG c

private theorem zeroStepAtZero_apply_eq (qTot : ℕ) (R : _root_.MainSecurity.OracleRAMTransducer)
    (f : _root_.MainSecurity.OracleRAMTransducer → ℕ) (h : f { R with tStep := 0 } = f R) :
    f (zeroStepAtZero qTot R) = f R := by
  unfold zeroStepAtZero; by_cases hq : qTot = 0 <;> simp only [hq, ↓reduceIte]; exact h

/-- Shared per-phase shifted `compilePhase` closer used by both 3-phase (`kindRed`) and 6-phase (`prefixRedG`) cores. -/
private theorem phase_compile_25 {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {w d : ℕ} (hw192 : w ≤ 192) (E : ExtCode O) (opW : O.Op → ℕ) (sc : SampCode I) (qc : QueryCode I) (qW : I.Tag → ℕ)
    (hER : ExtR 7 E) (hEW : ExtWOp (2 ^ 25) opW E) (hECR : ExtRC 7 (concreteExtCodeC (O := O) sc qc))
    (hSmp25 : ∀ s, PrimWShift (2 ^ 25) 18330 (sc.gS s) (sc.lS s) (sc.rS s)) (hQ25 : QueryWShift (2 ^ 25) qW qc)
    (pc : PhaseCode) {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t)
    (hWr : Wrap25 pc d) (hd : d ≤ 4) (hN : compNodes cm ≤ 500200) (hL : compLen E (concreteExtCodeC (O := O) sc qc) cm ≤ 4002000) :
    let EC := concreteExtCodeC (O := O) sc qc
    (compilePhase w E EC pc cm).length ≤ 16000 + compLen E EC cm + 1 ∧
    wideSum (2 ^ 25) (compilePhase w E EC pc cm) ≤ 1560 + (compLitW cm + compOpW opW cm + compSamps cm * 18330 + compQW qW cm) ∧
    ramProgramBits (compilePhase w E EC pc cm) ≤ 66 + 98 * (16000 + compLen E EC cm + 1) + 1560 + (compLitW cm + compOpW opW cm + compSamps cm * 18330 + compQW qW cm) := by
  have hReq := compReq_le_nodes E (concreteExtCodeC (O := O) sc qc) (by decide) hER hECR cm
  have hG := compileComp_concreteExtCodeC_genW_shift (w := w) hw192 E opW hEW sc hSmp25 qc qW hQ25 cm
  obtain ⟨hpre, hwpc, hoffs, hdst⟩ := hWr
  exact compilePhase_len_wide_bits_25 E (concreteExtCodeC (O := O) sc qc) pc cm hG hpre hwpc hoffs (by rw [hdst]; omega) (by omega) (by omega)

private theorem nonHmac_of_inst1 {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {o : (atomicE2EOps ℓ (Pt := Pt) P C K decT encT).Op} (h : Inst1.isNonHmacE2EOp o = true) : isNonHmacE2EOp o = true := by
  rcases o with _ | _ | (os | _)
  · rfl
  · rfl
  · cases os <;> exact h
  · rfl

private theorem guard193_of_fitsIO {ℓ qep w n : ℕ} (hWin : RAMWordWindow w) (hFitsIO : Fits w (sessionIOBound ℓ qep n)) :
    18 * ℓ + 2 ^ 23 ≤ 2 ^ 193 ∧ 8 * ℓ ≤ 2 ^ 193 := by
  have h1 := eighteen_ell_add_26_le_sessionIOBound ℓ qep n
  have hIO192 : sessionIOBound ℓ qep n < 2 ^ 192 := lt_of_lt_of_le hFitsIO (Nat.pow_le_pow_right (by decide) hWin.2)
  have : (2 : ℕ) ^ 23 ≤ 2 ^ 26 := by norm_num
  exact ⟨by omega, by omega⟩

set_option maxHeartbeats 800000 in
private theorem pureKindRedSat_stats_core {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : 9 * ℓ + 2 ≤ 2 ^ 193) (hFitsIO : Fits w (sessionIOBound ℓ qep n))
    (rk : CostedReduction (atomicE2EOps ℓ MP.P MP.sP.C MP.sP.K MP.sP.decT MP.sP.encT)
      (_root_.ReductionDsl.e2eKeyIndTargetIface S ℓ Pt)
      (CryptoVerification.E2E.bhTargetGameSpec S ℓ (BitVec 512)) (CryptoVerification.E2E.e2eTargetGameCodec S ℓ Pt) .unit .unit .bool .bool)
    (hNH : CompOps (fun o => Inst1.isNonHmacE2EOp o = true) rk.init ∧ CompOps (fun o => Inst1.isNonHmacE2EOp o = true) rk.handle ∧ CompOps (fun o => Inst1.isNonHmacE2EOp o = true) rk.finish)
    (hSzUn : rk.size ≤ 611760) (xI xS xF tDI tSI tDS tSS tDF tSF qTot f0 f1 : ℕ)
    (hU : let tot := (uCompG aIsC aOpL aOpW aOpQL aOpQW 16000 rk.init).add ((uCompG aIsC aOpL aOpW aOpQL aOpQW 16000 rk.handle).add (uCompG aIsC aOpL aOpW aOpQL aOpQW 16000 rk.finish)); tot.nodes ≤ 500000 ∧ tot.len + tot.qLen ≤ 4000000) :
    let tot := (uCompG aIsC aOpL aOpW aOpQL aOpQW 16000 rk.init).add ((uCompG aIsC aOpL aOpW aOpQL aOpQW 16000 rk.handle).add (uCompG aIsC aOpL aOpW aOpQL aOpQW 16000 rk.finish))
    let twoOps := compTwoOpsInst ℓ Pt w hWin
    let qcs := compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW
    let Rk := HaltedInst.withCodecSat w (Inst1.pureKindRedOf S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin) rk)
    let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
    let EC := concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc
    let rc := compNatRC (hwFour hWin) E EC Rk (compNatFB (sessionIOBound ℓ qep n)) (compNatHB (sessionIOBound ℓ qep n)) xI xS xF tDI tSI tDS tSS tDF tSF
    let R_kind := zeroStepAtZero qTot (withKindFuels (compileRedB 35 w E EC Rk rc) [f0, f1])
    R_kind.initP.length + R_kind.handleP.length + R_kind.finishP.length ≤ 3 * 16000 + tot.len + tot.qLen + 3 ∧
    wideSum (2 ^ 25) R_kind.initP + wideSum (2 ^ 25) R_kind.handleP + wideSum (2 ^ 25) R_kind.finishP ≤ 3 * 1560 + 6 * 611760 + tot.opW + tot.samps * 18330 ∧
    R_kind.descBits ≤ 3 * 66 + 98 * (3 * 16000 + tot.len + tot.qLen + 3) + 3 * 1560 + 6 * 611760 + tot.opW + tot.samps * 18330 ∧
    (∀ (qC : (Inst1.compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)).Tag → ℕ) (cM cG : ℕ),
      (∀ o ho, qC (.inl (.inl ⟨o, ho⟩)) ≤ cM) → (∀ g, qC (.inl (.inr (.inr g))) ≤ cG) →
      compQW qC Rk.init + compQW qC Rk.handle + compQW qC Rk.finish ≤ tot.mprimQ * cM + tot.gameQ * cG) := by
  intro tot twoOps qcs Rk E EC rc R_kind
  let u1 := uCompG aIsC aOpL aOpW aOpQL aOpQW 16000 rk.init
  let u2 := uCompG aIsC aOpL aOpW aOpQL aOpQW 16000 rk.handle
  let u3 := uCompG aIsC aOpL aOpW aOpQL aOpQW 16000 rk.finish
  obtain ⟨_, hPt512, _⟩ := ptWidth_eq_and_le hPtW
  obtain ⟨hGuard193, h8ℓ⟩ := guard193_of_fitsIO hWin hFitsIO
  obtain ⟨hFB193, hHB193⟩ := compNatFB_HB_le_193 hWin hFitsIO
  have hER := (compFullEMF_extBounds_193 ℓ Pt w hWin.1 hWin.2 hℓ (extraTblOfTwoOps twoOps) (extraTblOfTwoOps_req twoOps) (extraTblOfTwoOps_len twoOps) (extraTblOfTwoOps_w twoOps)).1
  have hEW := compFullEMFInst_extWOp_25 ℓ Pt w hWin hℓ
  have hECR : ExtRC 7 EC := concreteExtCodeC_extRC _ _ (by decide) (atomicSampCodeR_R (hwPos hWin) (by decide) rfl) qcs.qc_r
  have hSmp25 := atomicSampCodeR_primWShift_25 (I := Inst1.compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) hWin.1 hWin.2 rfl
  have hSmpL47 : ∀ s, (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)).lS s ≤ 47 := fun s =>
    le_trans (Nat.le_add_right _ 6) ((atomicSampCodeR_L64 (I := Inst1.compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) (C := 47) hWin.1 le_rfl rfl).len_le s)
  have hQ25 := compKindQueryCode17_queryWShift_25 (S := S) (mpArgsOfBundle MP) (hwPos hWin) (hwFour hWin) hWin.2 hPt512 hGuard193
  obtain ⟨hQLm, hQLk⟩ := compKindQueryCode17_lQ_tight S ℓ w Pt (mpArgsOfBundle MP) (hwPos hWin) (hwFour hWin)
  let sf := Computational.Proofs.WordRAM.Form1.ReSampModelLink.atomicSampFn ℓ Pt w (hwPos hWin)
  have hPureK := Inst1.redOps_isPure_liftRestRed ℓ Pt (SignalPqxdh.keyIndSpec S) (mpArgsOfBundle MP) (Compile.ReSamp.reSampR (I := _root_.ReductionDsl.e2eKeyIndTargetIface S ℓ Pt) sf rk)
  have hLiftK : ∀ {Γ t} (c : Comp _ (_root_.ReductionDsl.e2eKeyIndTargetIface S ℓ Pt) Γ t)
      (hNHc : CompOps (fun o => Inst1.isNonHmacE2EOp o = true) c) (hPc : _),
      let cm := pureC (Comp.inlR _ (e2eRest ℓ Pt (SignalPqxdh.keyIndSpec S)) (liftC (Inst1.e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SignalPqxdh.keyIndSpec S)) (modelRawTbl ℓ Pt (SignalPqxdh.keyIndSpec S) (mpArgsOfBundle MP)) (noStbl _) (reSampC (I := _root_.ReductionDsl.e2eKeyIndTargetIface S ℓ Pt) sf c))) hPc
      let u := uCompG aIsC aOpL aOpW aOpQL aOpQW 16000 c
      compNodes cm ≤ u.nodes ∧ compLen E EC cm ≤ u.len + u.qLen ∧ compOpW compOpW25 cm + compQW (kindTagQW (mpArgsOfBundle MP) w (hwPos hWin)) cm ≤ u.opW ∧ compSamps cm ≤ u.samps ∧ compLitW cm ≤ 6 * c.size := by
    intro Γ t c hNHc hPc
    have hT := liftC_pure_uCompG_le (gQ := 16000) (gQW := 0) hWin hℓ (mpArgsOfBundle MP) (Inst1.e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin))
      (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) hSmpL47 qcs.qc (kindTagQW (mpArgsOfBundle MP) w (hwPos hWin))
      (fun o ho h1 => hQLm o ho (nonHmac_of_inst1 h1)) (fun _ _ => le_rfl) (fun g => by cases g; exact hQLk) (fun g => by cases g; exact le_rfl)
      (reSampC (I := _root_.ReductionDsl.e2eKeyIndTargetIface S ℓ Pt) sf c) ((Compile.ReSamp.compOps_reSampC (I := _root_.ReductionDsl.e2eKeyIndTargetIface S ℓ Pt) sf _ c).2 hNHc) hPc
    have hUc := uCompG_reSampC aIsC aOpL aOpW aOpQL aOpQW (I := _root_.ReductionDsl.e2eKeyIndTargetIface S ℓ Pt) sf 16000 c
    have hSc := Compile.ReSamp.size_reSampC (I := _root_.ReductionDsl.e2eKeyIndTargetIface S ℓ Pt) sf c
    exact ⟨hT.1.trans (le_of_eq (congrArg CRes.nodes hUc)), hT.2.1.trans (le_of_eq (congrArg (fun r => r.len + r.qLen) hUc)),
      hT.2.2.1.trans (le_of_eq (by rw [Nat.mul_zero, Nat.add_zero]; exact congrArg CRes.opW hUc)),
      hT.2.2.2.1.trans (le_of_eq (congrArg CRes.samps hUc)), hT.2.2.2.2.trans (le_of_eq (congrArg (6 * ·) hSc))⟩
  have h1 : compNodes Rk.init ≤ u1.nodes ∧ compLen E EC Rk.init ≤ u1.len + u1.qLen ∧
      compOpW compOpW25 Rk.init + compQW (kindTagQW (mpArgsOfBundle MP) w (hwPos hWin)) Rk.init ≤ u1.opW ∧
      compSamps Rk.init ≤ u1.samps ∧ compLitW Rk.init ≤ 6 * rk.init.size := hLiftK rk.init hNH.1 hPureK.1
  have h2 : compNodes Rk.handle ≤ u2.nodes ∧ compLen E EC Rk.handle ≤ u2.len + u2.qLen ∧
      compOpW compOpW25 Rk.handle + compQW (kindTagQW (mpArgsOfBundle MP) w (hwPos hWin)) Rk.handle ≤ u2.opW ∧
      compSamps Rk.handle ≤ u2.samps ∧ compLitW Rk.handle ≤ 6 * rk.handle.size := hLiftK rk.handle hNH.2.1 hPureK.2.1
  have h3 : compNodes Rk.finish ≤ u3.nodes ∧ compLen E EC Rk.finish ≤ u3.len + u3.qLen ∧
      compOpW compOpW25 Rk.finish + compQW (kindTagQW (mpArgsOfBundle MP) w (hwPos hWin)) Rk.finish ≤ u3.opW ∧
      compSamps Rk.finish ≤ u3.samps ∧ compLitW Rk.finish ≤ 6 * rk.finish.size := hLiftK rk.finish hNH.2.2 hPureK.2.2
  obtain ⟨hN1, hL1, hW1, hS1, hLit1⟩ := h1
  obtain ⟨hN2, hL2, hW2, hS2, hLit2⟩ := h2
  obtain ⟨hN3, hL3, hW3, hS3, hLit3⟩ := h3
  have hSzEq : rk.init.size + rk.handle.size + rk.finish.size = rk.size := rfl
  obtain ⟨hNodesU, hLenU⟩ := hU; change u1.nodes + (u2.nodes + u3.nodes) ≤ 500000 at hNodesU
  change u1.len + (u2.len + u3.len) + (u1.qLen + (u2.qLen + u3.qLen)) ≤ 4000000 at hLenU; dsimp only [tot, CRes.add]
  dsimp only [u1, u2, u3] at hN1 hL1 hW1 hS1 hN2 hL2 hW2 hS2 hN3 hL3 hW3 hS3 hNodesU hLenU
  have hWr := compNatRC_wrappers_25 (hwFour hWin) hWin.2 E EC Rk hFB193 hHB193 h8ℓ (by omega) (by omega) (by omega) xI xS xF tDI tSI tDS tSS tDF tSF
  have hPh := fun pc {Γ t} (cm : Comp _ _ Γ t) (hW : Wrap25 pc 3) hN hL =>
    phase_compile_25 (d := 3) hWin.2 E compOpW25 (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc (kindTagQW (mpArgsOfBundle MP) w (hwPos hWin)) hER hEW hECR hSmp25 hQ25 pc cm hW (by decide) hN hL
  dsimp only [EC] at hL1 hL2 hL3
  obtain ⟨hPL1, hPW1, hPB1⟩ := hPh rc.init Rk.init hWr.1 (by omega) (by omega)
  obtain ⟨hPL2, hPW2, hPB2⟩ := hPh rc.step Rk.handle hWr.2.1 (by omega) (by omega)
  obtain ⟨hPL3, hPW3, hPB3⟩ := hPh rc.fin Rk.finish hWr.2.2 (by omega) (by omega)
  have hDescEq : R_kind.descBits = ramProgramBits (compilePhase w E EC rc.init Rk.init) + ramProgramBits (compilePhase w E EC rc.step Rk.handle) + ramProgramBits (compilePhase w E EC rc.fin Rk.finish) := by
    dsimp only [R_kind]; rw [zeroStepAtZero_descBits, withKindFuels_descBits]; rfl
  refine ⟨?_, ?_, by rw [hDescEq]; dsimp only [EC]; omega, ?_⟩
  · dsimp only [R_kind]; rw [zeroStepAtZero_apply_eq qTot _ (fun X => X.initP.length) rfl, zeroStepAtZero_apply_eq qTot _ (fun X => X.handleP.length) rfl, zeroStepAtZero_apply_eq qTot _ (fun X => X.finishP.length) rfl]
    dsimp only [withKindFuels, compileRedB, Compile.Transducer.mkTransducer, EC]; omega
  · dsimp only [R_kind]; rw [zeroStepAtZero_apply_eq qTot _ (fun X => wideSum (2 ^ 25) X.initP) rfl, zeroStepAtZero_apply_eq qTot _ (fun X => wideSum (2 ^ 25) X.handleP) rfl, zeroStepAtZero_apply_eq qTot _ (fun X => wideSum (2 ^ 25) X.finishP) rfl]
    dsimp only [withKindFuels, compileRedB, Compile.Transducer.mkTransducer, EC]; omega
  · intro qC cM cG hM hG
    have hqFn : ∀ {Γ t} (c : Comp _ (_root_.ReductionDsl.e2eKeyIndTargetIface S ℓ Pt) Γ t) (hPc : _),
        compQW qC (pureC (Comp.inlR _ (e2eRest ℓ Pt (SignalPqxdh.keyIndSpec S)) (liftC (Inst1.e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SignalPqxdh.keyIndSpec S)) (modelRawTbl ℓ Pt (SignalPqxdh.keyIndSpec S) (mpArgsOfBundle MP)) (noStbl _) (reSampC (I := _root_.ReductionDsl.e2eKeyIndTargetIface S ℓ Pt) sf c))) hPc) ≤
          (uCompG aIsC aOpL aOpW aOpQL aOpQW 16000 c).mprimQ * cM + (uCompG aIsC aOpL aOpW aOpQL aOpQW 16000 c).gameQ * cG := fun c hPc =>
      (compQW_pureC_liftC_le (gQ := 16000) (mpArgsOfBundle MP) (Inst1.e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) qC hM hG (reSampC (I := _root_.ReductionDsl.e2eKeyIndTargetIface S ℓ Pt) sf c) hPc).trans
        (le_of_eq (congrArg (fun r => r.mprimQ * cM + r.gameQ * cG) (uCompG_reSampC aIsC aOpL aOpW aOpQL aOpQW (I := _root_.ReductionDsl.e2eKeyIndTargetIface S ℓ Pt) sf 16000 c)))
    have hq1 : compQW qC Rk.init ≤ u1.mprimQ * cM + u1.gameQ * cG := hqFn rk.init hPureK.1
    have hq2 : compQW qC Rk.handle ≤ u2.mprimQ * cM + u2.gameQ * cG := hqFn rk.handle hPureK.2.1
    have hq3 : compQW qC Rk.finish ≤ u3.mprimQ * cM + u3.gameQ * cG := hqFn rk.finish hPureK.2.2
    dsimp only [u1, u2, u3] at hq1 hq2 hq3; simp only [Nat.add_mul]; omega

private theorem kindRed_stats_core_inst {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hW : RAMWidthOK w (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) + modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n))) (sessionIOBound ℓ qep n))
    (qTot f0 f1 : ℕ)
    (hU : let rk := (Computational.Proofs.E2E.Dsl.CompositionHaltedReds.redsHalted (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep MP.sP.decT MP.sP.encT b qStart (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).kindRed
      let tot := (uCompG aIsC aOpL aOpW aOpQL aOpQW 16000 rk.init).add ((uCompG aIsC aOpL aOpW aOpQL aOpQW 16000 rk.handle).add (uCompG aIsC aOpL aOpW aOpQL aOpQW 16000 rk.finish))
      tot.nodes ≤ 500000 ∧ tot.len + tot.qLen ≤ 4000000) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let rk := (Computational.Proofs.E2E.Dsl.CompositionHaltedReds.redsHalted (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep MP.sP.decT MP.sP.encT b qStart qDR qInst).kindRed
    let tot := (uCompG aIsC aOpL aOpW aOpQL aOpQW 16000 rk.init).add ((uCompG aIsC aOpL aOpW aOpQL aOpQW 16000 rk.handle).add (uCompG aIsC aOpL aOpW aOpQL aOpQW 16000 rk.finish))
    let twoOps := compTwoOpsInst ℓ Pt w hWin
    let qcs := compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW
    let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
    let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
    let EC := concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc
    let rc := kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs
    let R_kind := zeroStepAtZero qTot (withKindFuels (compileRedB 35 w E EC Rk rc) [f0, f1])
    R_kind.initP.length + R_kind.handleP.length + R_kind.finishP.length ≤ 3 * 16000 + tot.len + tot.qLen + 3 ∧
    wideSum (2 ^ 25) R_kind.initP + wideSum (2 ^ 25) R_kind.handleP + wideSum (2 ^ 25) R_kind.finishP ≤ 3 * 1560 + 6 * 611760 + tot.opW + tot.samps * 18330 ∧
    R_kind.descBits ≤ 3 * 66 + 98 * (3 * 16000 + tot.len + tot.qLen + 3) + 3 * 1560 + 6 * 611760 + tot.opW + tot.samps * 18330 ∧
    (∀ (qC : (Inst1.compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)).Tag → ℕ) (cM cG : ℕ),
      (∀ o ho, qC (.inl (.inl ⟨o, ho⟩)) ≤ cM) → (∀ g, qC (.inl (.inr (.inr g))) ≤ cG) →
      compQW qC Rk.init + compQW qC Rk.handle + compQW qC Rk.finish ≤ tot.mprimQ * cM + tot.gameQ * cG) := by
  have hℓ := nine_ell_le_of_ramWidthOK hWin.2 hW
  obtain ⟨hFitsIO, _⟩ := fits_and_succ_le_193_of_ramWidthOK hWin hW
  let qDR := ∑ i ∈ Finset.range qStart, qs i; let qInst := Finset.sup (Finset.range qStart) qs
  let rk := (Computational.Proofs.E2E.Dsl.CompositionHaltedReds.redsHalted (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep MP.sP.decT MP.sP.encT b qStart qDR qInst).kindRed
  exact pureKindRedSat_stats_core S ℓ MP qep w n hWin hLaw hPtW hℓ hFitsIO rk
    (HaltedCompCaps.redsHalted_kindRed_nonHmac (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep MP.sP.decT MP.sP.encT b qStart qDR qInst)
    (HaltedCompBounds.redsHalted_kindRed_size_le S ℓ Pt MP.P MP.sP.C MP.sP.K (decT := MP.sP.decT) (encT := MP.sP.encT) qep w (sessionIOBound ℓ qep n) hWin.2 b qStart qs hW)
    HaltedKindCostInst.kindXI (HaltedKindCostInst.kindXS rk.handle.cost (sessionIOBound ℓ qep n)) (HaltedKindCostInst.kindXF rk.finish.cost)
    (HaltedPhaseWrappers.compNatTDI w) HaltedPhaseWrappers.compNatTSI (HaltedPhaseWrappers.compNatTDS w (sessionIOBound ℓ qep n))
    (HaltedPhaseWrappers.compNatTSS ℓ) (HaltedPhaseWrappers.compNatTDF w) HaltedPhaseWrappers.compNatTSF qTot f0 f1 hU

/-- **Master `#66` (`kindRed`) tight `descBits` theorem from unlifted `uCompG` bounds**. -/
theorem kindTransducer_descBits_tight_of_uCompG {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (qTot f0 f1 : ℕ)
    (hU :
      let qDR := ∑ i ∈ Finset.range qStart, qs i
      let qInst := Finset.sup (Finset.range qStart) qs
      let rk := (Computational.Proofs.E2E.Dsl.CompositionHaltedReds.redsHalted (Pt := Pt)
        S ℓ MP.P MP.sP.C MP.sP.K qep MP.sP.decT MP.sP.encT b qStart qDR qInst).kindRed
      let u1 := uCompG aIsC aOpL aOpW aOpQL aOpQW 16000 rk.init
      let u2 := uCompG aIsC aOpL aOpW aOpQL aOpQW 16000 rk.handle
      let u3 := uCompG aIsC aOpL aOpW aOpQL aOpQW 16000 rk.finish
      let tot := u1.add (u2.add u3)
      tot.nodes ≤ 500000 ∧
      tot.len + tot.qLen ≤ 4000000 ∧
      3 * 66 + 98 * (3 * 16000 + tot.len + tot.qLen + 3) + 3 * 1560 +
        6 * 611760 + tot.opW + tot.samps * 18330 ≤ 2 ^ 26) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let twoOps := compTwoOpsInst ℓ Pt w hWin
    let qcs := compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW
    let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
    let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
    let EC := concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc
    let rc := kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs
    let R_kind := zeroStepAtZero qTot (withKindFuels (compileRedB 35 w E EC Rk rc) [f0, f1])
    R_kind.descBits ≤ 2 ^ 26 ∧ 256 * R_kind.descBits ≤ 2 ^ 34 ∧ 250 * R_kind.descBits + 2 ^ 18 ≤ 2 ^ 34 ∧ R_kind.descBits ≤ 2 ^ 50 := by
  have hd26 := (kindRed_stats_core_inst S ℓ MP qep w n hWin hLaw hPtW b qStart qs hW qTot f0 f1 ⟨hU.1, hU.2.1⟩).2.2.1.trans hU.2.2
  exact ⟨hd26, (Nat.mul_le_mul_left 256 hd26).trans (by norm_num), (Nat.add_le_add_right (Nat.mul_le_mul_left 250 hd26) _).trans (by norm_num), hd26.trans (by norm_num)⟩

/-- **Master `#66` (`kindRed`) raw length, `wideSum (2 ^ 25)`, `descBits`, and `compQW` theorem.** -/
theorem kindTransducer_raw_stats_of_uCompG {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (qTot f0 f1 : ℕ)
    (hU :
      let qDR := ∑ i ∈ Finset.range qStart, qs i
      let qInst := Finset.sup (Finset.range qStart) qs
      let rk := (Computational.Proofs.E2E.Dsl.CompositionHaltedReds.redsHalted (Pt := Pt)
        S ℓ MP.P MP.sP.C MP.sP.K qep MP.sP.decT MP.sP.encT b qStart qDR qInst).kindRed
      let u1 := uCompG aIsC aOpL aOpW aOpQL aOpQW 16000 rk.init
      let u2 := uCompG aIsC aOpL aOpW aOpQL aOpQW 16000 rk.handle
      let u3 := uCompG aIsC aOpL aOpW aOpQL aOpQW 16000 rk.finish
      let tot := u1.add (u2.add u3)
      tot.nodes ≤ 26000 ∧ tot.len ≤ 393000 ∧ tot.opW ≤ 1425000 ∧
      tot.samps ≤ 6 ∧ tot.mprimQ ≤ 80 ∧ tot.gameQ ≤ 3 ∧ tot.qLen ≤ 159200) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let twoOps := compTwoOpsInst ℓ Pt w hWin
    let qcs := compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW
    let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
    let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
    let EC := concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc
    let rc := kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs
    let R_kind := zeroStepAtZero qTot (withKindFuels (compileRedB 35 w E EC Rk rc) [f0, f1])
    R_kind.initP.length + R_kind.handleP.length + R_kind.finishP.length ≤ 600203 ∧
    wideSum (2 ^ 25) R_kind.initP + wideSum (2 ^ 25) R_kind.handleP + wideSum (2 ^ 25) R_kind.finishP ≤ 5210220 ∧
    R_kind.descBits ≤ 64030312 ∧
    (∀ (qC : (Inst1.compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)).Tag → ℕ) (cM cG : ℕ),
      (∀ o ho, qC (.inl (.inl ⟨o, ho⟩)) ≤ cM) → (∀ g, qC (.inl (.inr (.inr g))) ≤ cG) →
      compQW qC Rk.init + compQW qC Rk.handle + compQW qC Rk.finish ≤ 80 * cM + 3 * cG) := by
  obtain ⟨hN, hL, hW0, hS, hM, hG, hQ⟩ := hU
  have hCore := kindRed_stats_core_inst S ℓ MP qep w n hWin hLaw hPtW b qStart qs hW qTot f0 f1 ⟨by omega, by omega⟩
  exact ⟨hCore.1.trans (by omega), hCore.2.1.trans (by omega), hCore.2.2.1.trans (by omega),
    fun qC cM cG hMc hGc => (hCore.2.2.2 qC cM cG hMc hGc).trans (Nat.add_le_add (Nat.mul_le_mul_right cM hM) (Nat.mul_le_mul_right cG hG))⟩

private theorem prefixRed2_6phase_stats_core {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ w : ℕ} (hWin : RAMWordWindow w) {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    (E : ExtCode (atomicPureOps ℓ Pt)) (sc : SampCode J) (qc : QueryCode J) (qW : J.Tag → ℕ)
    (hER : ExtR 7 E) (hEW : ExtWOp (2 ^ 25) compOpW25 E) (hECR : ExtRC 7 (concreteExtCodeC (O := atomicPureOps ℓ Pt) sc qc))
    (hSmp25 : ∀ s, PrimWShift (2 ^ 25) 18330 (sc.gS s) (sc.lS s) (sc.rS s)) (hQ25 : QueryWShift (2 ^ 25) qW qc)
    {FB HB : ℕ} (hFB193 : FB ≤ 2 ^ 193) (hHB193 : HB ≤ 2 ^ 193) (h8ℓ : 8 * ℓ ≤ 2 ^ 193)
    (Rp' : TwoStageCostedReduction (atomicPureOps ℓ Pt) J (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (xI xP xC xR xO xF tDI tSI tDP tSP tDC tSC tDR tSR tDO tSO tDF tSF a₁ b₁ a₂ b₂ : ℕ)
    (u1 u2 u3 u4 u5 u6 : CRes) (sz1 sz2 sz3 sz4 sz5 sz6 : ℕ)
    (h1 : compNodes Rp'.init ≤ u1.nodes ∧ compLen E (concreteExtCodeC (O := atomicPureOps ℓ Pt) sc qc) Rp'.init ≤ u1.len + u1.qLen ∧ compOpW compOpW25 Rp'.init + compQW qW Rp'.init ≤ u1.opW + u1.gameQ * 236340 ∧ compSamps Rp'.init ≤ u1.samps ∧ compLitW Rp'.init ≤ 6 * sz1)
    (h2 : compNodes Rp'.handlePre ≤ u2.nodes + 125 ∧ compLen E (concreteExtCodeC (O := atomicPureOps ℓ Pt) sc qc) Rp'.handlePre ≤ u2.len + u2.qLen + 1300 ∧ compOpW compOpW25 Rp'.handlePre + compQW qW Rp'.handlePre ≤ u2.opW + u2.gameQ * 236340 + 400 ∧ compSamps Rp'.handlePre ≤ u2.samps ∧ compLitW Rp'.handlePre ≤ 6 * sz2 + 100)
    (h3 : compNodes Rp'.chDone ≤ u3.nodes ∧ compLen E (concreteExtCodeC (O := atomicPureOps ℓ Pt) sc qc) Rp'.chDone ≤ u3.len + u3.qLen ∧ compOpW compOpW25 Rp'.chDone + compQW qW Rp'.chDone ≤ u3.opW + u3.gameQ * 236340 ∧ compSamps Rp'.chDone ≤ u3.samps ∧ compLitW Rp'.chDone ≤ 6 * sz3)
    (h4 : compNodes Rp'.resume ≤ u4.nodes ∧ compLen E (concreteExtCodeC (O := atomicPureOps ℓ Pt) sc qc) Rp'.resume ≤ u4.len + u4.qLen ∧ compOpW compOpW25 Rp'.resume + compQW qW Rp'.resume ≤ u4.opW + u4.gameQ * 236340 ∧ compSamps Rp'.resume ≤ u4.samps ∧ compLitW Rp'.resume ≤ 6 * sz4)
    (h5 : compNodes Rp'.handlePost ≤ u5.nodes + 125 ∧ compLen E (concreteExtCodeC (O := atomicPureOps ℓ Pt) sc qc) Rp'.handlePost ≤ u5.len + u5.qLen + 1300 ∧ compOpW compOpW25 Rp'.handlePost + compQW qW Rp'.handlePost ≤ u5.opW + u5.gameQ * 236340 + 400 ∧ compSamps Rp'.handlePost ≤ u5.samps ∧ compLitW Rp'.handlePost ≤ 6 * sz5 + 100)
    (h6 : compNodes Rp'.finish ≤ u6.nodes ∧ compLen E (concreteExtCodeC (O := atomicPureOps ℓ Pt) sc qc) Rp'.finish ≤ u6.len + u6.qLen ∧ compOpW compOpW25 Rp'.finish + compQW qW Rp'.finish ≤ u6.opW + u6.gameQ * 236340 ∧ compSamps Rp'.finish ≤ u6.samps ∧ compLitW Rp'.finish ≤ 6 * sz6)
    (hSzSum : sz1 + sz2 + sz3 + sz4 + sz5 + sz6 ≤ 1349600)
    (hNodesU : (u1.add (u2.add (u3.add (u4.add (u5.add u6))))).nodes ≤ 500000)
    (hLenU : (u1.add (u2.add (u3.add (u4.add (u5.add u6))))).len + (u1.add (u2.add (u3.add (u4.add (u5.add u6))))).qLen ≤ 4000000) :
    let tot := u1.add (u2.add (u3.add (u4.add (u5.add u6))))
    let rc := compNatRC2SaveQ (hwFour hWin) E (concreteExtCodeC (O := atomicPureOps ℓ Pt) sc qc) Rp' FB HB xI xP xC xR xO xF tDI tSI tDP tSP tDC tSC tDR tSR tDO tSO tDF tSF
    let R := withKindFuels2 (compileRed2B 35 w E (concreteExtCodeC (O := atomicPureOps ℓ Pt) sc qc) Rp' rc) [a₁, b₁] [a₂, b₂]
    R.initP.length + R.handlePreP.length + R.chDoneP.length + R.resumeP.length + R.handlePostP.length + R.finishP.length ≤ 6 * 16000 + tot.len + tot.qLen + 2600 + 6 ∧
    wideSum (2 ^ 25) R.initP + wideSum (2 ^ 25) R.handlePreP + wideSum (2 ^ 25) R.chDoneP + wideSum (2 ^ 25) R.resumeP + wideSum (2 ^ 25) R.handlePostP + wideSum (2 ^ 25) R.finishP ≤ 6 * 1560 + 6 * 1349600 + tot.opW + tot.gameQ * 236340 + tot.samps * 18330 + 1000 ∧
    R.descBits ≤ 6 * 66 + 98 * (6 * 16000 + tot.len + tot.qLen + 2600 + 6) + 6 * 1560 + 6 * 1349600 + tot.opW + tot.gameQ * 236340 + tot.samps * 18330 + 1000 := by
  intro tot rc R; dsimp only [tot, CRes.add] at hNodesU hLenU ⊢
  obtain ⟨hN1, hL1, hW1, hS1, hLit1⟩ := h1; obtain ⟨hN2, hL2, hW2, hS2, hLit2⟩ := h2; obtain ⟨hN3, hL3, hW3, hS3, hLit3⟩ := h3
  obtain ⟨hN4, hL4, hW4, hS4, hLit4⟩ := h4; obtain ⟨hN5, hL5, hW5, hS5, hLit5⟩ := h5; obtain ⟨hN6, hL6, hW6, hS6, hLit6⟩ := h6
  have hWr := compNatRC2SaveQ_wrappers_25 (hwFour hWin) hWin.2 E (concreteExtCodeC (O := atomicPureOps ℓ Pt) sc qc) Rp' hFB193 hHB193 h8ℓ
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) xI xP xC xR xO xF tDI tSI tDP tSP tDC tSC tDR tSR tDO tSO tDF tSF
  have hPh := fun (d : ℕ) pc {Γ t} (cm : Comp _ _ Γ t) (hW : Wrap25 pc d) (hd : d ≤ 4) hN hL =>
    phase_compile_25 (d := d) hWin.2 E compOpW25 sc qc qW hER hEW hECR hSmp25 hQ25 pc cm hW hd hN hL
  obtain ⟨hPL1, hPW1, hPB1⟩ := hPh 3 rc.init Rp'.init hWr.1 (by decide) (by omega) (by omega)
  obtain ⟨hPL2, hPW2, hPB2⟩ := hPh 3 rc.pre Rp'.handlePre hWr.2.1 (by decide) (by omega) (by omega)
  obtain ⟨hPL3, hPW3, hPB3⟩ := hPh 3 rc.cd Rp'.chDone hWr.2.2.1 (by decide) (by omega) (by omega)
  obtain ⟨hPL4, hPW4, hPB4⟩ := hPh 4 rc.res Rp'.resume hWr.2.2.2.1 (by decide) (by omega) (by omega)
  obtain ⟨hPL5, hPW5, hPB5⟩ := hPh 3 rc.post Rp'.handlePost hWr.2.2.2.2.1 (by decide) (by omega) (by omega)
  obtain ⟨hPL6, hPW6, hPB6⟩ := hPh 3 rc.fin Rp'.finish hWr.2.2.2.2.2 (by decide) (by omega) (by omega)
  have hDescEq : R.descBits = ramProgramBits (compilePhase w E (concreteExtCodeC (O := atomicPureOps ℓ Pt) sc qc) rc.init Rp'.init) + ramProgramBits (compilePhase w E (concreteExtCodeC (O := atomicPureOps ℓ Pt) sc qc) rc.pre Rp'.handlePre) + ramProgramBits (compilePhase w E (concreteExtCodeC (O := atomicPureOps ℓ Pt) sc qc) rc.cd Rp'.chDone) + ramProgramBits (compilePhase w E (concreteExtCodeC (O := atomicPureOps ℓ Pt) sc qc) rc.res Rp'.resume) + ramProgramBits (compilePhase w E (concreteExtCodeC (O := atomicPureOps ℓ Pt) sc qc) rc.post Rp'.handlePost) + ramProgramBits (compilePhase w E (concreteExtCodeC (O := atomicPureOps ℓ Pt) sc qc) rc.fin Rp'.finish) := by
    dsimp only [R]; rw [withKindFuels2_descBits]; rfl
  refine ⟨?_, ?_, by rw [hDescEq]; clear * - hPB1 hPB2 hPB3 hPB4 hPB5 hPB6 hL1 hL2 hL3 hL4 hL5 hL6 hW1 hW2 hW3 hW4 hW5 hW6 hS1 hS2 hS3 hS4 hS5 hS6 hLit1 hLit2 hLit3 hLit4 hLit5 hLit6 hSzSum; omega⟩
  · dsimp only [R, withKindFuels2, compileRed2B, Compile.TwoStage.mkTwoStage]; clear * - hPL1 hPL2 hPL3 hPL4 hPL5 hPL6 hL1 hL2 hL3 hL4 hL5 hL6; omega
  · dsimp only [R, withKindFuels2, compileRed2B, Compile.TwoStage.mkTwoStage]; clear * - hPW1 hPW2 hPW3 hPW4 hPW5 hPW6 hW1 hW2 hW3 hW4 hW5 hW6 hS1 hS2 hS3 hS4 hS5 hS6 hLit1 hLit2 hLit3 hLit4 hLit5 hLit6 hSzSum; omega

set_option maxHeartbeats 800000 in
private theorem purePrefixGuarded_stats_core {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (Dh : CryptoGames.CKA.DHFun (BitVec 256) Pt) (encPt : Pt → CryptoVerification.E2E.Bytes)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : SignalPqxdh.CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P)
    (w n : ℕ) (hWin : RAMWordWindow w) (hℓ : 9 * ℓ + 2 ≤ 2 ^ 193)
    (hFitsIO : Fits w (sessionIOBound ℓ qep n)) (hio193 : sessionIOBound ℓ qep n + 1 ≤ 2 ^ 193)
    (rp : TwoStageCostedReduction (atomicE2EOps ℓ P C K decT encT) (_root_.ReductionDsl.e2eSessionTargetIface ℓ Pt)
      (CryptoVerification.E2E.bhTargetGameSpec S ℓ (BitVec 512)) (CryptoVerification.E2E.e2eTargetGameCodec S ℓ Pt)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hNH : let f := Inst2.e2eSessionReSampFn ℓ Pt w (hwPos hWin)
      CompOps (fun o => Inst1.isNonHmacE2EOp o = true) (reSampC f rp.init) ∧ CompOps (fun o => Inst1.isNonHmacE2EOp o = true) (reSampC f rp.handlePre) ∧
      CompOps (fun o => Inst1.isNonHmacE2EOp o = true) (reSampC f rp.chDone) ∧ CompOps (fun o => Inst1.isNonHmacE2EOp o = true) (reSampC f rp.resume) ∧
      CompOps (fun o => Inst1.isNonHmacE2EOp o = true) (reSampC f rp.handlePost) ∧ CompOps (fun o => Inst1.isNonHmacE2EOp o = true) (reSampC f rp.finish))
    (hSzUn : rp.size ≤ 1349600) (xP xO xF a₁ b₁ a₂ b₂ : ℕ)
    (hU : let tot := (uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 rp.init).add ((uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 rp.handlePre).add ((uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 rp.chDone).add ((uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 rp.resume).add ((uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 rp.handlePost).add (uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 rp.finish))))); tot.nodes ≤ 500000 ∧ tot.len + tot.qLen ≤ 4000000) :
    let tot := (uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 rp.init).add ((uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 rp.handlePre).add ((uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 rp.chDone).add ((uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 rp.resume).add ((uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 rp.handlePost).add (uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 rp.finish)))))
    let MP_args : ModelPrimArgs ℓ Pt := ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
    let twoOps := compTwoOpsInst ℓ Pt w hWin
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP_args hWin hLaw hPtW hP hSpqr
    let Rp : TwoStageCostedReduction (atomicPureOps ℓ Pt) (Inst2.prefixLiftIface ℓ Pt MP_args w (hwPos hWin))
        (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool :=
      Inst2.liftPureRed2 MP_args (HaltedInst.withCodec2Sat w (Compile.ReSamp.reSampR2 (Inst2.e2eSessionReSampFn ℓ Pt w (hwPos hWin)) rp))
    let Rp' := HaltedPrefixGuardedDefs.guardPurePrefixRed2 S ℓ w Rp
    let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
    let EC := concreteExtCodeC (O := atomicPureOps ℓ Pt) (prefixSampCode ℓ Pt MP_args w (hwPos hWin)) qcs.qc
    let rc := compNatRC2SaveQ (hwFour hWin) E EC Rp' (compNatFB (sessionIOBound ℓ qep n)) (compNatHB (sessionIOBound ℓ qep n))
      0 xP 250000 0 xO xF (HaltedPhaseWrappers.compNatTDI w) HaltedPhaseWrappers.compNatTSI
      (HaltedPrefixGuardedClose.guardedTDS w (sessionIOBound ℓ qep n)) (HaltedPrefixGuardedClose.guardedTSP (sessionIOBound ℓ qep n))
      (HaltedPhaseWrappers.compNatTDC w) HaltedPhaseWrappers.compNatTSC (HaltedPhaseWrappers.compNatTDR w) HaltedPrefixGuardedClose.guardedTSR
      (HaltedPrefixGuardedClose.guardedTDS w (sessionIOBound ℓ qep n)) (HaltedPrefixGuardedClose.guardedTSO (sessionIOBound ℓ qep n))
      (HaltedPhaseWrappers.compNatTDF w) HaltedPhaseWrappers.compNatTSF
    let R := withKindFuels2 (compileRed2B 35 w E EC Rp' rc) [a₁, b₁] [a₂, b₂]
    R.initP.length + R.handlePreP.length + R.chDoneP.length + R.resumeP.length + R.handlePostP.length + R.finishP.length ≤ 6 * 16000 + tot.len + tot.qLen + 2600 + 6 ∧
    wideSum (2 ^ 25) R.initP + wideSum (2 ^ 25) R.handlePreP + wideSum (2 ^ 25) R.chDoneP + wideSum (2 ^ 25) R.resumeP + wideSum (2 ^ 25) R.handlePostP + wideSum (2 ^ 25) R.finishP ≤ 6 * 1560 + 6 * 1349600 + tot.opW + tot.gameQ * 236340 + tot.samps * 18330 + 1000 ∧
    R.descBits ≤ 6 * 66 + 98 * (6 * 16000 + tot.len + tot.qLen + 2600 + 6) + 6 * 1560 + 6 * 1349600 + tot.opW + tot.gameQ * 236340 + tot.samps * 18330 + 1000 ∧
    (∀ (qC : (Inst2.prefixLiftIface ℓ Pt MP_args w (hwPos hWin)).Tag → ℕ) (cM cG : ℕ),
      (∀ o ho, qC (.inl (.inl ⟨o, ho⟩)) ≤ cM) → (∀ g, qC (.inl (.inr (.inr g))) ≤ cG) →
      compQW qC Rp'.init + compQW qC Rp'.handlePre + compQW qC Rp'.chDone + compQW qC Rp'.resume + compQW qC Rp'.handlePost + compQW qC Rp'.finish ≤ tot.mprimQ * cM + tot.gameQ * cG) := by
  intro tot MP_args twoOps qcs Rp Rp' E EC rc R
  let f := Inst2.e2eSessionReSampFn ℓ Pt w (hwPos hWin)
  have hSmpL47 : ∀ s, (prefixSampCode ℓ Pt MP_args w (hwPos hWin)).lS s ≤ 47 := fun s =>
    le_trans (Nat.le_add_right _ 6) ((atomicSampCodeR_L64 (I := Inst2.prefixLiftIface ℓ Pt MP_args w (hwPos hWin)) (C := 47) hWin.1 le_rfl rfl).len_le s)
  obtain ⟨hQLm, hQLs⟩ := prefixLiftQueryCode_lQ_tight ℓ w (9 * ℓ + 2 ^ 23) (sessionIOBound ℓ qep n) Pt MP_args (hwPos hWin) (hwFour hWin)
  have hGQW : ∀ gS : _root_.ReductionDsl.E2ESessionTag, prefixTagQW MP_args w (hwPos hWin) (.inl (.inr (.inr gS))) ≤ 236340 := fun gS => by cases gS <;> dsimp only [prefixTagQW] <;> omega
  have hPureP := Inst2.red2Ops_isPure_liftRestRed2 (MP := MP_args) (HaltedInst.withCodec2Sat w (Compile.ReSamp.reSampR2 f rp))
  have hLift : ∀ {Γ t} (c : Comp _ (_root_.ReductionDsl.e2eSessionTargetIface ℓ Pt) Γ t)
      (hNHc : CompOps (fun o => Inst1.isNonHmacE2EOp o = true) (reSampC f c)) (hPc : _),
      let cm := pureC (Comp.inlR _ (e2eRest ℓ Pt (SessG ℓ)) (liftC (Inst2.e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP_args) (noStbl _) (reSampC f c))) hPc
      let u := uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 c
      compNodes cm ≤ u.nodes ∧ compLen E EC cm ≤ u.len + u.qLen ∧ compOpW compOpW25 cm + compQW (prefixTagQW MP_args w (hwPos hWin)) cm ≤ u.opW + u.gameQ * 236340 ∧ compSamps cm ≤ u.samps ∧ compLitW cm ≤ 6 * c.size := by
    intro Γ t c hNHc hPc
    have hT := liftC_pure_uCompG_le (gQ := 1100) (gQW := 236340) hWin hℓ MP_args (Inst2.e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin))
      (prefixSampCode ℓ Pt MP_args w (hwPos hWin)) hSmpL47 qcs.qc (prefixTagQW MP_args w (hwPos hWin))
      (fun o ho h1 => hQLm o ho (nonHmac_of_inst1 h1)) (fun _ _ => le_rfl) hQLs hGQW (reSampC f c) hNHc hPc
    have hUc := uCompG_reSampC aIsC aOpL aOpW aOpQL aOpQW f 1100 c; have hSc := Compile.ReSamp.size_reSampC f c
    exact ⟨hT.1.trans (le_of_eq (congrArg CRes.nodes hUc)), hT.2.1.trans (le_of_eq (congrArg (fun r => r.len + r.qLen) hUc)),
      hT.2.2.1.trans (le_of_eq (congrArg (fun r => r.opW + r.gameQ * 236340) hUc)),
      hT.2.2.2.1.trans (le_of_eq (congrArg CRes.samps hUc)), hT.2.2.2.2.trans (le_of_eq (congrArg (6 * ·) hSc))⟩
  obtain ⟨hN2, hL2, hW2, hS2, hLit2⟩ := hLift rp.handlePre hNH.2.1 hPureP.2.1
  obtain ⟨hN5, hL5, hW5, hS5, hLit5⟩ := hLift rp.handlePost hNH.2.2.2.2.1 hPureP.2.2.2.2.1
  obtain ⟨⟨hPreN, hPreL, hPreW, hPreS, hPreLit⟩, ⟨hPostN, hPostL, hPostW, hPostS, hPostLit⟩⟩ :=
    guardPurePrefixRed2_tight_bounds S ℓ w hWin hℓ (prefixSampCode ℓ Pt MP_args w (hwPos hWin)) qcs.qc (prefixTagQW MP_args w (hwPos hWin)) Rp
  obtain ⟨_, hPt512, _⟩ := ptWidth_eq_and_le hPtW
  obtain ⟨hGuard193, h8ℓ⟩ := guard193_of_fitsIO hWin hFitsIO
  obtain ⟨hFB193, hHB193⟩ := compNatFB_HB_le_193 hWin hFitsIO
  have hER := (compFullEMF_extBounds_193 ℓ Pt w hWin.1 hWin.2 hℓ (extraTblOfTwoOps twoOps) (extraTblOfTwoOps_req twoOps) (extraTblOfTwoOps_len twoOps) (extraTblOfTwoOps_w twoOps)).1
  have hECR : ExtRC 7 EC := concreteExtCodeC_extRC _ _ (by decide) (atomicSampCodeR_R (hwPos hWin) (by decide) rfl) qcs.qc_r
  have hCore := prefixRed2_6phase_stats_core hWin E (prefixSampCode ℓ Pt MP_args w (hwPos hWin)) qcs.qc (prefixTagQW MP_args w (hwPos hWin))
    hER (compFullEMFInst_extWOp_25 ℓ Pt w hWin hℓ) hECR
    (atomicSampCodeR_primWShift_25 (I := Inst2.prefixLiftIface ℓ Pt MP_args w (hwPos hWin)) hWin.1 hWin.2 rfl)
    (prefixLiftQueryCode_queryWShift_25 (capM := 9 * ℓ + 2 ^ 23) (capS := sessionIOBound ℓ qep n) MP_args (hwPos hWin) (hwFour hWin) hWin.2 hPt512 ((Nat.le_succ _).trans hio193) hGuard193)
    hFB193 hHB193 h8ℓ Rp' 0 xP 250000 0 xO xF (HaltedPhaseWrappers.compNatTDI w) HaltedPhaseWrappers.compNatTSI
    (HaltedPrefixGuardedClose.guardedTDS w (sessionIOBound ℓ qep n)) (HaltedPrefixGuardedClose.guardedTSP (sessionIOBound ℓ qep n))
    (HaltedPhaseWrappers.compNatTDC w) HaltedPhaseWrappers.compNatTSC (HaltedPhaseWrappers.compNatTDR w) HaltedPrefixGuardedClose.guardedTSR
    (HaltedPrefixGuardedClose.guardedTDS w (sessionIOBound ℓ qep n)) (HaltedPrefixGuardedClose.guardedTSO (sessionIOBound ℓ qep n))
    (HaltedPhaseWrappers.compNatTDF w) HaltedPhaseWrappers.compNatTSF a₁ b₁ a₂ b₂ _ _ _ _ _ _ _ _ _ _ _ _
    (hLift rp.init hNH.1 hPureP.1)
    ⟨hPreN.trans (Nat.add_le_add_right hN2 125), hPreL.trans (Nat.add_le_add_right hL2 1300), hPreW.trans (Nat.add_le_add_right hW2 400), hPreS.le.trans hS2, hPreLit.trans (Nat.add_le_add_right hLit2 100)⟩
    (hLift rp.chDone hNH.2.2.1 hPureP.2.2.1) (hLift rp.resume hNH.2.2.2.1 hPureP.2.2.2.1)
    ⟨hPostN.trans (Nat.add_le_add_right hN5 125), hPostL.trans (Nat.add_le_add_right hL5 1300), hPostW.trans (Nat.add_le_add_right hW5 400), hPostS.le.trans hS5, hPostLit.trans (Nat.add_le_add_right hLit5 100)⟩
    (hLift rp.finish hNH.2.2.2.2.2 hPureP.2.2.2.2.2) hSzUn hU.1 hU.2
  refine ⟨hCore.1, hCore.2.1, hCore.2.2, fun qC cM cG hM hG => ?_⟩
  have hqFn : ∀ {Γ t} (c : Comp _ (_root_.ReductionDsl.e2eSessionTargetIface ℓ Pt) Γ t) (hPc : _),
      compQW qC (pureC (Comp.inlR _ (e2eRest ℓ Pt (SessG ℓ)) (liftC (Inst2.e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP_args) (noStbl _) (reSampC f c))) hPc) ≤
        (uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 c).mprimQ * cM + (uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 c).gameQ * cG := fun c hPc =>
    (compQW_pureC_liftC_le (gQ := 1100) MP_args (Inst2.e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) qC hM hG (reSampC f c) hPc).trans
      (le_of_eq (congrArg (fun r => r.mprimQ * cM + r.gameQ * cG) (uCompG_reSampC aIsC aOpL aOpW aOpQL aOpQW f 1100 c)))
  have : compQW qC Rp'.init ≤ (uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 rp.init).mprimQ * cM + (uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 rp.init).gameQ * cG := hqFn rp.init hPureP.1
  have : compQW qC Rp.handlePre ≤ (uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 rp.handlePre).mprimQ * cM + (uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 rp.handlePre).gameQ * cG := hqFn rp.handlePre hPureP.2.1
  have : compQW qC Rp'.chDone ≤ (uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 rp.chDone).mprimQ * cM + (uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 rp.chDone).gameQ * cG := hqFn rp.chDone hPureP.2.2.1
  have : compQW qC Rp'.resume ≤ (uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 rp.resume).mprimQ * cM + (uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 rp.resume).gameQ * cG := hqFn rp.resume hPureP.2.2.2.1
  have : compQW qC Rp.handlePost ≤ (uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 rp.handlePost).mprimQ * cM + (uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 rp.handlePost).gameQ * cG := hqFn rp.handlePost hPureP.2.2.2.2.1
  have : compQW qC Rp'.finish ≤ (uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 rp.finish).mprimQ * cM + (uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 rp.finish).gameQ * cG := hqFn rp.finish hPureP.2.2.2.2.2
  have hgp1 : compQW qC Rp'.handlePre = compQW qC Rp.handlePre := by dsimp only [Rp', HaltedPrefixGuardedDefs.guardPurePrefixRed2, compQW]; omega
  have hgp2 : compQW qC Rp'.handlePost = compQW qC Rp.handlePost := by dsimp only [Rp', HaltedPrefixGuardedDefs.guardPurePrefixRed2, compQW]; omega
  rw [hgp1, hgp2]; dsimp only [tot, CRes.add]; simp only [Nat.add_mul]; omega

private theorem prefixGuarded_stats_core_inst {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (Dh : CryptoGames.CKA.DHFun (BitVec 256) Pt) (encPt : Pt → CryptoVerification.E2E.Bytes)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : SignalPqxdh.CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ) (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) + modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n))) (sessionIOBound ℓ qep n))
    (k : ℕ) (hk : k < qStart) (xP xO xF a₁ b₁ a₂ b₂ : ℕ)
    (hU : let rp := (Computational.Proofs.E2E.Dsl.CompositionHaltedReds.redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).prefixRed k
      let tot := (uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 rp.init).add ((uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 rp.handlePre).add ((uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 rp.chDone).add ((uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 rp.resume).add ((uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 rp.handlePost).add (uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 rp.finish)))))
      tot.nodes ≤ 500000 ∧ tot.len + tot.qLen ≤ 4000000) :
    let MP_args : ModelPrimArgs ℓ Pt := ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
    let twoOps := compTwoOpsInst ℓ Pt w hWin
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP_args hWin hLaw hPtW hP hSpqr
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let rp := (Computational.Proofs.E2E.Dsl.CompositionHaltedReds.redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst).prefixRed k
    let tot := (uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 rp.init).add ((uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 rp.handlePre).add ((uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 rp.chDone).add ((uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 rp.resume).add ((uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 rp.handlePost).add (uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 rp.finish)))))
    let Rp' := haltedPurePrefixRed2Guarded S ℓ MP_args qep w (hwPos hWin) b qStart qDR qInst k
    let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
    let EC := concreteExtCodeC (O := atomicPureOps ℓ Pt) (prefixSampCode ℓ Pt MP_args w (hwPos hWin)) qcs.qc
    let rc := guardedRC2Of S ℓ MP_args qep w n hWin Rp' twoOps qcs xP xO xF
    let R := withKindFuels2 (compileRed2B 35 w E EC Rp' rc) [a₁, b₁] [a₂, b₂]
    R.initP.length + R.handlePreP.length + R.chDoneP.length + R.resumeP.length + R.handlePostP.length + R.finishP.length ≤ 6 * 16000 + tot.len + tot.qLen + 2600 + 6 ∧
    wideSum (2 ^ 25) R.initP + wideSum (2 ^ 25) R.handlePreP + wideSum (2 ^ 25) R.chDoneP + wideSum (2 ^ 25) R.resumeP + wideSum (2 ^ 25) R.handlePostP + wideSum (2 ^ 25) R.finishP ≤ 6 * 1560 + 6 * 1349600 + tot.opW + tot.gameQ * 236340 + tot.samps * 18330 + 1000 ∧
    R.descBits ≤ 6 * 66 + 98 * (6 * 16000 + tot.len + tot.qLen + 2600 + 6) + 6 * 1560 + 6 * 1349600 + tot.opW + tot.gameQ * 236340 + tot.samps * 18330 + 1000 ∧
    (∀ (qC : (Inst2.prefixLiftIface ℓ Pt MP_args w (hwPos hWin)).Tag → ℕ) (cM cG : ℕ),
      (∀ o ho, qC (.inl (.inl ⟨o, ho⟩)) ≤ cM) → (∀ g, qC (.inl (.inr (.inr g))) ≤ cG) →
      compQW qC Rp'.init + compQW qC Rp'.handlePre + compQW qC Rp'.chDone + compQW qC Rp'.resume + compQW qC Rp'.handlePost + compQW qC Rp'.finish ≤ tot.mprimQ * cM + tot.gameQ * cG) := by
  have hℓ := nine_ell_le_of_ramWidthOK hWin.2 hW
  obtain ⟨hFitsIO, hio193⟩ := fits_and_succ_le_193_of_ramWidthOK hWin hW
  let qDR := ∑ i ∈ Finset.range qStart, qs i; let qInst := Finset.sup (Finset.range qStart) qs
  exact purePrefixGuarded_stats_core S ℓ P C K qep decT encT Dh encPt hLaw hPtW hP hSpqr w n hWin hℓ hFitsIO hio193
    ((Computational.Proofs.E2E.Dsl.CompositionHaltedReds.redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst).prefixRed k)
    (HaltedCompCaps.redsHalted_reSampR2_prefixRed_nonHmac (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst k (Inst2.e2eSessionReSampFn ℓ Pt w (hwPos hWin)))
    (HaltedCompBounds.redsHalted_prefixRed_size_le S ℓ Pt P C K (decT := decT) (encT := encT) qep w (sessionIOBound ℓ qep n) hWin.2 b qStart qs hk hW)
    xP xO xF a₁ b₁ a₂ b₂ hU

/-- **Master `#67` (`prefixRedG`) tight `descBits` theorem from unlifted `uCompG` bounds**. -/
theorem prefixGuarded_descBits_tight_of_uCompG {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (Dh : CryptoGames.CKA.DHFun (BitVec 256) Pt) (encPt : Pt → CryptoVerification.E2E.Bytes)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : SignalPqxdh.CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (w n : ℕ) (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (k : ℕ) (hk : k < qStart)
    (xP xO xF a₁ b₁ a₂ b₂ : ℕ)
    (hU :
      let qDR := ∑ i ∈ Finset.range qStart, qs i
      let qInst := Finset.sup (Finset.range qStart) qs
      let rp := (Computational.Proofs.E2E.Dsl.CompositionHaltedReds.redsHalted (Pt := Pt)
        S ℓ P C K qep decT encT b qStart qDR qInst).prefixRed k
      let u1 := uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 rp.init
      let u2 := uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 rp.handlePre
      let u3 := uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 rp.chDone
      let u4 := uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 rp.resume
      let u5 := uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 rp.handlePost
      let u6 := uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 rp.finish
      let tot := u1.add (u2.add (u3.add (u4.add (u5.add u6))))
      tot.nodes ≤ 500000 ∧
      tot.len + tot.qLen ≤ 4000000 ∧
      6 * 66 + 98 * (6 * 16000 + tot.len + tot.qLen + 2600 + 6) + 6 * 1560 +
        6 * 1349600 + tot.opW + tot.gameQ * 236340 + tot.samps * 18330 + 1000 ≤ 2 ^ 28) :
    let MP_args : ModelPrimArgs ℓ Pt := ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
    let twoOps := compTwoOpsInst ℓ Pt w hWin
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP_args hWin hLaw hPtW hP hSpqr
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let Rp' := haltedPurePrefixRed2Guarded S ℓ MP_args qep w (hwPos hWin) b qStart qDR qInst k
    let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
    let EC := concreteExtCodeC (O := atomicPureOps ℓ Pt)
      (prefixSampCode ℓ Pt MP_args w (hwPos hWin)) qcs.qc
    let rc := guardedRC2Of S ℓ MP_args qep w n hWin Rp' twoOps qcs xP xO xF
    let R := withKindFuels2 (compileRed2B 35 w E EC Rp' rc) [a₁, b₁] [a₂, b₂]
    R.descBits ≤ 2 ^ 28 ∧ 256 * R.descBits ≤ 2 ^ 36 ∧ 250 * R.descBits + 2 ^ 21 ≤ 2 ^ 36 ∧ R.descBits ≤ 2 ^ 50 := by
  have hd28 := (prefixGuarded_stats_core_inst S ℓ P C K qep decT encT Dh encPt hLaw hPtW hP hSpqr b qStart qs w n hWin hW k hk xP xO xF a₁ b₁ a₂ b₂ ⟨hU.1, hU.2.1⟩).2.2.1.trans hU.2.2
  exact ⟨hd28, (Nat.mul_le_mul_left 256 hd28).trans (by norm_num), (Nat.add_le_add_right (Nat.mul_le_mul_left 250 hd28) _).trans (by norm_num), hd28.trans (by norm_num)⟩

/-- **Master `#67` (`prefixRedG`) raw length, `wideSum (2 ^ 25)`, `descBits`, and `compQW` theorem.** -/
theorem prefixGuarded_raw_stats_of_uCompG {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (Dh : CryptoGames.CKA.DHFun (BitVec 256) Pt) (encPt : Pt → CryptoVerification.E2E.Bytes)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : SignalPqxdh.CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (w n : ℕ) (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (k : ℕ) (hk : k < qStart)
    (xP xO xF a₁ b₁ a₂ b₂ : ℕ)
    (hU :
      let qDR := ∑ i ∈ Finset.range qStart, qs i
      let qInst := Finset.sup (Finset.range qStart) qs
      let rp := (Computational.Proofs.E2E.Dsl.CompositionHaltedReds.redsHalted (Pt := Pt)
        S ℓ P C K qep decT encT b qStart qDR qInst).prefixRed k
      let u1 := uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 rp.init
      let u2 := uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 rp.handlePre
      let u3 := uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 rp.chDone
      let u4 := uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 rp.resume
      let u5 := uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 rp.handlePost
      let u6 := uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 rp.finish
      let tot := u1.add (u2.add (u3.add (u4.add (u5.add u6))))
      tot.nodes ≤ 98000 ∧ tot.len ≤ 1581000 ∧ tot.opW ≤ 5300000 ∧
      tot.samps ≤ 61 ∧ tot.mprimQ ≤ 436 ∧ tot.gameQ ≤ 5 ∧ tot.qLen ≤ 503900) :
    let MP_args : ModelPrimArgs ℓ Pt := ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
    let twoOps := compTwoOpsInst ℓ Pt w hWin
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP_args hWin hLaw hPtW hP hSpqr
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let Rp' := haltedPurePrefixRed2Guarded S ℓ MP_args qep w (hwPos hWin) b qStart qDR qInst k
    let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
    let EC := concreteExtCodeC (O := atomicPureOps ℓ Pt)
      (prefixSampCode ℓ Pt MP_args w (hwPos hWin)) qcs.qc
    let rc := guardedRC2Of S ℓ MP_args qep w n hWin Rp' twoOps qcs xP xO xF
    let R := withKindFuels2 (compileRed2B 35 w E EC Rp' rc) [a₁, b₁] [a₂, b₂]
    R.initP.length + R.handlePreP.length + R.chDoneP.length + R.resumeP.length + R.handlePostP.length + R.finishP.length ≤ 2183506 ∧
    wideSum (2 ^ 25) R.initP + wideSum (2 ^ 25) R.handlePreP + wideSum (2 ^ 25) R.chDoneP + wideSum (2 ^ 25) R.resumeP + wideSum (2 ^ 25) R.handlePostP + wideSum (2 ^ 25) R.finishP ≤ 15707790 ∧
    R.descBits ≤ 229691774 ∧
    (∀ (qC : (Inst2.prefixLiftIface ℓ Pt MP_args w (hwPos hWin)).Tag → ℕ) (cM cG : ℕ),
      (∀ o ho, qC (.inl (.inl ⟨o, ho⟩)) ≤ cM) → (∀ g, qC (.inl (.inr (.inr g))) ≤ cG) →
      compQW qC Rp'.init + compQW qC Rp'.handlePre + compQW qC Rp'.chDone + compQW qC Rp'.resume + compQW qC Rp'.handlePost + compQW qC Rp'.finish ≤ 436 * cM + 5 * cG) := by
  obtain ⟨hN, hL, hW0, hS, hM, hG, hQ⟩ := hU
  have hCore := prefixGuarded_stats_core_inst S ℓ P C K qep decT encT Dh encPt hLaw hPtW hP hSpqr b qStart qs w n hWin hW k hk xP xO xF a₁ b₁ a₂ b₂ ⟨by omega, by omega⟩
  exact ⟨hCore.1.trans (by omega), hCore.2.1.trans (by omega), hCore.2.2.1.trans (by omega),
    fun qC cM cG hMc hGc => (hCore.2.2.2 qC cM cG hMc hGc).trans (Nat.add_le_add (Nat.mul_le_mul_right cM hM) (Nat.mul_le_mul_right cG hG))⟩

end MasterDescBits

end Computational.Proofs.WordRAM.Form1.Composition.CompTightCompilerBounds
