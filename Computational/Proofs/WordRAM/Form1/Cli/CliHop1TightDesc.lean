/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`cliHop1Transducer`, `CliHop1PhaseResidual` in statements)
public import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst
-- proof-setup: allow-public-import (`cliHop1QueryCodecSpecTotal` in statements)
public import Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal
import Computational.Proofs.E2E.Dsl.AtomicLiftDefs
import Computational.Proofs.E2E.Dsl.CliAdapterCosted
import Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs
import Computational.Proofs.E2E.Dsl.CliAdapterTblByKind
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.ReductionDsl.SizeBudgetBridge
import Computational.Proofs.WordRAM.Compile.Auto.AstMetric
import Computational.Proofs.WordRAM.Form1.AutoV3.PipelineTransport
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeAssemble
import Computational.Proofs.WordRAM.Compile.CodeSizeComp
import Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles
import Computational.Proofs.WordRAM.Compile.CodeSizeCompile
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompConsumeFirst
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.DescBits
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.InlineBlobEq
import Computational.Proofs.WordRAM.Compile.InlineBytesOps
import Computational.Proofs.WordRAM.Compile.InlineCheckShortCt
import Computational.Proofs.WordRAM.Compile.InlineEncodeSessionRecord
import Computational.Proofs.WordRAM.Compile.InlineFinVal
import Computational.Proofs.WordRAM.Compile.InlineFixedLitOps
import Computational.Proofs.WordRAM.Compile.InlineLitOps
import Computational.Proofs.WordRAM.Compile.InlineOps
import Computational.Proofs.WordRAM.Compile.InlineParsePreKey
import Computational.Proofs.WordRAM.Compile.InlinePartneredInner
import Computational.Proofs.WordRAM.Compile.InlineScalarOps
import Computational.Proofs.WordRAM.Compile.InlineSplitWhisperOps
import Computational.Proofs.WordRAM.Compile.InlineTblBnd
import Computational.Proofs.WordRAM.Compile.InlineWordOps
import Computational.Proofs.WordRAM.Compile.InlineWordOps2
import Computational.Proofs.WordRAM.Compile.InlineWrapPreKey
import Computational.Proofs.WordRAM.Compile.InlineWrapWhisper
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.LoopBaseExt
import Computational.Proofs.WordRAM.Compile.LoopBaseW
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.PqMFDescTight
import Computational.Proofs.WordRAM.Compile.Prims
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Templates.BlobEqW
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Analysis
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Touched
import Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList
import Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers
import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Form1.KindFuel
import Computational.Proofs.WordRAM.Form1.ReSampModelLink
import Computational.Proofs.WordRAM.Native.Code
import Computational.Proofs.WordRAM.Native.Des
import Computational.Proofs.WordRAM.Native.DesTag
import Computational.Proofs.WordRAM.Native.LeafSpec
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.PqPhaseCodec
import Computational.Proofs.WordRAM.Native.PqPhaseLaySer
import Computational.Proofs.WordRAM.Native.SerI
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLay
import Computational.Proofs.WordRAM.Native.SessQuerySer

/-!
# Sharp Raw Description-Bit Bound (`R.descBits ≤ 2 ^ 26`, Relocated `≤ 2 ^ 34`) for Hop-1 CLI Adapter (`CliHop1TightDesc`)

**Not trusted.** Untrusted, strictly additive proofs-only module (`Computational/Proofs/`), kept
strictly disjoint from `CliElfLib` (`checkCliElfOwner`), with zero edits to
`Computational/Specifications/`, `Computational/Theorems/`, or any existing `Cli/*.lean` file.

Tightens the Hop-1 CLI adapter raw transducer description bound from `2 ^ 40` (relocated `2 ^ 51`)
down to **`R.descBits ≤ 2 ^ 26` (`67,108,864` bits; concrete sum `≤ 54,501,376` bits)** and
relocated **`D_step1 = 2 ^ 34`** (`17,179,869,184` bits — a **17-bit / `131,072×`** reduction,
achieved with **0B diff** in `CliHop1Compile.lean` and zero compiler/linker redesign):

1. **§1. Per-op tight code length & wide-bit bounds at `N = 2 ^ 193` (`hop1EMF_opLen_le`,
   `hop1EMF_extWOp_193`):** refines only the 17 `AtomicPureOp` constructors used by
   `cliAdapterHop1Prog` (`bytesLen ≤ 13`, `u32OfNat`/`pu32OfNat ≤ 16`, `u32Lit ≤ 30`,
   `checkShortCiphertext ≤ 37`, `finEq`/`pbytesEq`/`pu32Eq`/`pu32ToNat ≤ 48`, `finVal ≤ 59`,
   `splitWhisperWire ≤ 83`, `wrapWhisperWire ≤ 85`, `partneredInnerBytes ≤ 505`,
   `parsePreKeyWire ≤ 539`, `wrapPreKeyWire ≤ 1060`, `encodeSessionRecord ≤ 4171`), using
   `N = 2 ^ 193` where `natFieldBits (2 ^ 193) = 390` (`44 + 390 = 434` bits/instr).
2. **§2. Exact per-tag query lengths (`compLen_hop1_le`):**
   proves exact `lQ g + 6` for all 7 active tags (`ki = 10800`, `ctl = 862`, `tr = 393`,
   `ch = 433`, `dl = 594`, `ij = 582`, `cr = 196`) on `cliHop1QueryCodeTotal`.
3. **§3. Sample-free `GenW (2 ^ 193)` & exact AST metric transport:**
   swaps the unused sampler for a 3-instruction stub under `NoSamples` to reuse
   `compileComp_genW_op` at `N = 2 ^ 193`, and transports `tightCompLen`, `compOpW`, and `compLitW`
   with exact equality (`=`) from `cliAdapterHop1Prog` to `cliAdapterHop1PureSat`.
4. **§4. Concrete `cliAdapterHop1Prog` static evaluation & `PCCaps (2 ^ 193) 16384` assembly:**
   evaluates `tightCompLen` (`init ≤ 300`, `handle ≤ 76,000`, `finish ≤ 50`), `compOpW` (`≤ 26,000`),
   and `compLitW` (`≤ 5,000` under `SetupFits32 S` and `qStart < 2 ^ 192`), combined directly with
   the public `PCCaps (2 ^ 193) 16384` caps inside `CliHop1PhaseResidualOKOf` via
   `ramProgramBits16_le_193` to prove `R.descBits ≤ 54,501,376 ≤ 2 ^ 26` for any
   `H : CliHop1PhaseResidual`, and documents the Tier-2 linker decomposition
   (`reloc = 250 < 2 ^ 8`, `glueBits = 70001 < 2 ^ 17`, `250 * 2 ^ 26 + 70001 ≤ 2 ^ 34`).
   (Note: a 1-line `@[expose]` on `cliHop1RC` in `CliHop1Compile.lean` would additionally unlock
   `N = 2 ^ 27` / exact `cP = 39 / 15266 / 63` for another 3 bits to `2 ^ 23 → 2 ^ 31`.)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Cli.CliHop1TightDesc

open scoped BigOperators
open OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMInstr RAMProgram RAMWidthOK RAMWordWindow natFieldBits
  ramInstrBits ramProgramBits ramTime)
open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32)
open _root_.CryptoGames.RFC7748 (X25519Pt x25519DecT x25519EncT)
open CryptoVerification.SignalSession (stdinCapBytes)
open CryptoVerification.E2E (BHDRCtlQuery bhCtlUnStart)
open CryptoVerification.E2E.Abstract (cliAdapterStepCostMin sessionIOBound)
open CryptoVerification.E2E.RAM (BhCliG BhG)
open CryptoVerification.E2E.Costed (E2EPureOp e2eAdapterCodec e2eAdapterIface e2eAdapterOps e2eSig)
open _root_.ReductionDsl (AtomicPureOp B BV512 Comp CostedReduction E2ESessionTag Expr Iface Ops
  PB PU32 PlainT Sig Ty atomicAdapterOps atomicPureOps atomicSig bits bundleT dhSecretsT drKeyT
  hdrT recvResultT)
open Computational.Proofs.E2E.Dsl.AtomicLiftDefs (IfaceHom OpsHom adapterIfaceHom adapterOpsHom
  castComp castCompCtx castExpr mapComp mapExpr ιAdapterOp ιAdapterTag ιPureOp)
open Computational.Proofs.E2E.Dsl.CliAdapterCosted (cliAdapterChArm cliAdapterDlArm
  cliAdapterIjArm cliAdapterStateTy cliAdapterTrArm cliAliceUpdateStateExpr cliBobUpdateStateExpr
  cliToModelAdapterProg drvMirrorTy opkOkPredExpr sidEqExpr)
open Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs (capOkBytesExpr cliQuery initRegIdExpr
  isEmptyBytesExpr)
open Computational.Proofs.E2E.Dsl.CliAdapterTblByKind (isRoQueryExpr)
open Computational.Proofs.E2E.Dsl.TablesHonest (adapterCrArm adapterNoneSmRespExpr adapterPureOp)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR OpQTbl RestQ TEmbed liftC liftE qFree
  withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (adapterRest)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelAdapterTbl modelE)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Compile.Auto.AstMetric (AstCostSpec astCompM astCompM_reSampC
  astExprM)
open Computational.Proofs.WordRAM.Form1.AutoV3.PipelineTransport (astCompM_compLitWSpec
  astCompM_compNodesSpec astCompM_compOpWSpec astCompM_compUnInl astCompM_congr_noSamples_ops
  astCompM_inlR astCompM_liftC_of_untabled_noSamples astCompM_mapComp castCompCtx_eq_self
  compLitWSpec compNodesSpec compOpWSpec compOps_mono noSamples_compUnInl noSamples_inlR
  noSamples_liftC_of_untabled noSamples_reSampC pullSpecHom pullSpecInlOp pullSpecInlR
  pullSpecWithOpQ)
open Computational.Proofs.WordRAM.Compile.CodeSize (compLitW compNodes exprLitW fmax wideBits
  wideSum wideSum_append wideSum_cons)
open Computational.Proofs.WordRAM.Compile.CodeSizeComp (ExtWC)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles (PrimW sp_storeSlot_regX)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (GenW genW_un)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps ExtWOp compOpW
  compileComp_genW_op exprOpW genW_mono_L)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompConsumeFirst (consumeFirstMLen_le)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compBlobEqTbl compBlobEqTbl_bnd
  compBlobEq? compLitAllTbl compLitK compMFTbl compMFTbl0 compMFTbl0_bnd compMFTblX compPreKeyTbl
  compSz compSz_wrapPreKey_ge compSz_wrapWhisper_ge)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode RedCode compilePhase
  compilePhase_length phaseProg)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB)
open Computational.Proofs.WordRAM.Compile.DescBits (natFieldBits_mono natFieldBits_two_pow)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode exprLen)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryW SampCode SampW anyMLen
  asmExtCodeC concreteExtCodeC concreteExtCodeC_extWC findMLen)
open Computational.Proofs.WordRAM.Compile.InlineBlobEq (inlineE)
open Computational.Proofs.WordRAM.Compile.InlineCheckShortCt (atomicCheckShortCtTbl
  atomicCheckShortCtTbl_bnd)
open Computational.Proofs.WordRAM.Compile.InlineEncodeSessionRecord (encodeSessionRecordOp
  genW_encodeSessionRecord)
open Computational.Proofs.WordRAM.Compile.InlineFinVal (atomicFinValTbl atomicFinValTbl_bnd)
open Computational.Proofs.WordRAM.Compile.InlineFixedLitOps (atomicFixedLitTbl
  atomicFixedLitTbl_bnd)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl
  withInlineE_opLen_none withInlineE_opLen_some)
open Computational.Proofs.WordRAM.Compile.InlineParsePreKey (atomicParsePreKeyTbl
  atomicParsePreKeyTbl_bnd)
open Computational.Proofs.WordRAM.Compile.InlinePartneredInner (atomicPartneredInnerTbl
  atomicPartneredInnerTbl_bnd)
open Computational.Proofs.WordRAM.Compile.InlineSplitWhisperOps (atomicSplitWhisperTbl
  atomicSplitWhisperTbl_bnd22)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (orElse_some)
open Computational.Proofs.WordRAM.Compile.InlineWordOps (atomicWordTbl atomicWordTbl_genW
  atomicWordTbl_len_le)
open Computational.Proofs.WordRAM.Compile.InlineWordOps2 (atomicL1bTbl atomicScalarTbl
  atomicScalarTbl_genW atomicScalarTbl_len_le)
open Computational.Proofs.WordRAM.Compile.InlineWrapPreKey (atomicWrapPreKeyTbl
  atomicWrapPreKeyTbl_bnd genW_wrapPreKey preKeyCap)
open Computational.Proofs.WordRAM.Compile.InlineWrapWhisper (atomicWrapWhisperTbl
  atomicWrapWhisperTbl_bnd genW_wrap_small wrapWhisperWireSpec)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regFp regHp)
open Computational.Proofs.WordRAM.Compile.LoopBaseW (loopBase_extWOp)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (rN)
open Computational.Proofs.WordRAM.Compile.Phase (regX stStoreCode)
open Computational.Proofs.WordRAM.Compile.CodeSizeAssemble (PCCaps)
open Computational.Proofs.WordRAM.Compile.PqMFDescTight (bits_capK_le_w ramProgramBits16_le
  ramProgramBits16_le_193)
open Computational.Proofs.WordRAM.Compile.Prims (storeSlot)
open Computational.Proofs.WordRAM.Compile.QueryG (regD regQ)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampR)
open Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds (adapterBaseMP)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst (CliHop1PhaseResidual NoSamples
  adapterCompileIfaceR adapterSampCodeR cliAdapterHop1PureSat cliHop1Transducer
  e2eBhAdapterCodecSat e2eBhAdapterIfaceR hop1ActiveTag hop1EMF hop1ExtraTbl hop1KFuel0
  hop1KFuel1 noSamples_cliAdapterHop1Atomic pureAdapterRedOf qStart_and_width_bounds
  redOps_isInl_cliAdapterHop1Atomic withAdapterCodecSat)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Analysis (hop1WidthCore_of_ramWidthOK)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal (cliHop1QueryCodeTotal
  cliHop1QueryCodeTotal_queryW cliHop1QueryCodecSpecTotal ctlClampDesLen rrClampDesLen)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Touched (cliHandlePC cliSessIdxSer)
open Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList (M_id_on M_opk_on M_send_on M_spk_on
  cliAdapterHop1Atomic cliAdapterHop1Handle cliAdapterHop1Prog cliAdapterKiOrCtlArmHop1
  cliAdapterSmDispatch guardPromoteHop1Expr stepBaseMirrorHop1Expr)
open Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer (bhQueryDesCode_length
  bhQueryDesLen bhRespPairSer bhRespPairSer_len_le boolLayA boolLayA_layMaxK boolLayA_noList
  boolLayA_phaseDesLen boolSerA compFinishPC compHandlePC compHandlePC_size_wide compInitPC
  natSerSufS_length pairQLoadCode_length sp_boolSerA sp_unitSerA unitLayA
  unitLayA_layMaxK unitLayA_noList unitLayA_phaseDesLen unitSerA)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (NSerS compIdxFlatArm
  keyIndChalSer keyIndRespChain keyIndRespDesLen keyIndRespLay ndesStaticLen ndes_len_eq_static
  ntagStaticLen optBaseTailDesLen ptWidth sLayK sLayKDesLen sidChalSer)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds (atomicLitTbl_opSize_bounds
  compMFTbl_bnd_29322)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers (compNatFB compNatHB)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsInlOp compBaseMFTbl
  compFullEMF compFullTbl compOpSizeCap compUnInl exprUnInl)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels)
open Computational.Proofs.WordRAM.Form1.ReSampModelLink (atomicSampFn)
open Computational.Proofs.WordRAM.Native.Code (cpFrameLen)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc pbLay)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (natFinishPC_size_wide natInitPC_size_wide)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (nserBranch_len)
open Computational.Proofs.WordRAM.Native.SerI (nserPrefixed)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl)
open Computational.Proofs.WordRAM.Native.SessLay (aFrame sLay)

/-! ## §1. Tight Per-Op Length & Wide-Bit Bounds on `hop1EMF ℓ w` at `N = 2 ^ 193` -/

section TightOpBounds

/-- Tight per-op instruction-length overhead on `hop1EMF ℓ w` for all 17 `AtomicPureOp`
constructors occurring in `cliAdapterHop1Prog` (safe coarse fallback for unused ops). -/
@[expose] def hop1OpLen : AtomicPureOp → ℕ
  | .encodeSessionRecord => 4171
  | .wrapPreKeyWire => 1060
  | .parsePreKeyWire => 539
  | .partneredInnerBytes => 505
  | .wrapWhisperWire => 85
  | .splitWhisperWire => 83
  | .finVal _ => 59
  | .u32Lit _ => 30
  | .bytesLen _ => 13
  | .u32OfNat | .pu32OfNat => 16
  | .checkShortCiphertext => 37
  | .finEq _ | .pbytesEq _ _ | .pu32Eq | .pu32ToNat => 48
  | o => 8196 + o.opSize

/-- Tight per-op wide-bit charge at `N = 2 ^ 193` on `hop1EMF ℓ w` for all 17 `AtomicPureOp`
constructors occurring in `cliAdapterHop1Prog` (safe coarse fallback for unused ops). -/
@[expose] def hop1OpW : AtomicPureOp → ℕ
  | .encodeSessionRecord => 0
  | .wrapPreKeyWire => 386
  | .parsePreKeyWire => 1000
  | .partneredInnerBytes => 1000
  | .wrapWhisperWire => 386
  | .splitWhisperWire => 22
  | .finVal _ => 0
  | .u32Lit _ => 1540
  | .bytesLen _ | .checkShortCiphertext => 0
  | .u32OfNat | .pu32OfNat | .finEq _ | .pbytesEq _ _ | .pu32Eq | .pu32ToNat => 16
  | o => 29322 + 54 * o.opSize

private theorem hop1FullTbl_cases (ℓ w : ℕ) (o : AtomicPureOp)
    (io : InlineOp (atomicPureOps ℓ X25519Pt) o)
    (h : compFullTbl ℓ X25519Pt w (hop1ExtraTbl ℓ X25519Pt w) o = some io) :
    (compMFTbl ℓ X25519Pt w o = some io ∨
      Computational.Proofs.WordRAM.Compile.InlineLitOps.atomicLitTbl ℓ X25519Pt w compOpSizeCap o =
        some io) ∨
    hop1ExtraTbl ℓ X25519Pt w o = some io := by
  rcases orElse_some h with hb | he
  · exact Or.inl (orElse_some hb)
  · exact Or.inr he

private theorem hop1FullTbl_eq_compMFTbl (ℓ w : ℕ) (o : AtomicPureOp)
    (io : InlineOp (atomicPureOps ℓ X25519Pt) o)
    (h : compMFTbl ℓ X25519Pt w o = some io) :
    compFullTbl ℓ X25519Pt w (hop1ExtraTbl ℓ X25519Pt w) o = some io := by
  simp only [compFullTbl, compBaseMFTbl, InlineTbl.orElse, h]

private theorem hop1FullTbl_eq_encodeSessionRecord (ℓ w : ℕ) :
    compFullTbl ℓ X25519Pt w (hop1ExtraTbl ℓ X25519Pt w) .encodeSessionRecord =
      some (encodeSessionRecordOp ℓ X25519Pt w) := by
  have h1 : compMFTbl ℓ X25519Pt w .encodeSessionRecord = none := rfl
  have h2 : Computational.Proofs.WordRAM.Compile.InlineLitOps.atomicLitTbl ℓ X25519Pt w
      compOpSizeCap .encodeSessionRecord = none := rfl
  simp only [compFullTbl, compBaseMFTbl, InlineTbl.orElse, h1, h2, hop1ExtraTbl, ↓reduceDIte]

private theorem hop1FullTbl_sub_len_and_genW (ℓ w N : ℕ) (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hN511 : 511 ≤ N) (hwN : w ≤ N) (h9ell : 9 * ℓ + 2 ≤ N) (o : AtomicPureOp) :
    (∀ la, (hop1EMF ℓ w).opLen o la ≤ la + hop1OpLen o) ∧
    (∀ ga la ra La, GenW N ga la ra La →
      GenW N ((hop1EMF ℓ w).op o ga la) ((hop1EMF ℓ w).opLen o la)
        ((hop1EMF ℓ w).opReq o ra) (hop1OpW o + La)) := by
  have hN15 : 15 ≤ N := by omega
  have hMF := compMFTbl_bnd_29322 ℓ X25519Pt w hw hw192 hN511 hwN h9ell
  have hLoopW := loopBase_extWOp (atomicPureOps ℓ X25519Pt) (N := N) hN15 hop1OpW
  -- Helper for `compMFTbl0` ops
  have hMFTbl0 : ∀ (io : InlineOp (atomicPureOps ℓ X25519Pt) o),
      compMFTbl0 ℓ X25519Pt w o = some io →
      compFullTbl ℓ X25519Pt w (hop1ExtraTbl ℓ X25519Pt w) o = some io := fun io h =>
    hop1FullTbl_eq_compMFTbl ℓ w o io (by simp only [compMFTbl, InlineTbl.orElse, h])
  have hOrL : ∀ {t₁ t₂ : InlineTbl (atomicPureOps ℓ X25519Pt)} {o' : AtomicPureOp}
      {io : InlineOp (atomicPureOps ℓ X25519Pt) o'},
      t₁ o' = some io → (t₁.orElse t₂) o' = some io := by
    intro _ _ _ _ h; simp only [InlineTbl.orElse, h]
  have hOrR : ∀ {t₁ t₂ : InlineTbl (atomicPureOps ℓ X25519Pt)} {o' : AtomicPureOp}
      {io : InlineOp (atomicPureOps ℓ X25519Pt) o'},
      t₁ o' = none → t₂ o' = some io → (t₁.orElse t₂) o' = some io := by
    intro _ _ _ _ h1 h2; simp only [InlineTbl.orElse, h1, h2]
  have hFallback : ∀ (hL : 4221 ≤ hop1OpLen o ∧ 14 + o.opSize ≤ hop1OpLen o)
      (hW : 29322 ≤ hop1OpW o ∧ 10 + 54 * o.opSize ≤ hop1OpW o)
      (hNotEnc : o ≠ .encodeSessionRecord),
      (∀ la, (hop1EMF ℓ w).opLen o la ≤ la + hop1OpLen o) ∧
      (∀ ga la ra La, GenW N ga la ra La →
        GenW N ((hop1EMF ℓ w).op o ga la) ((hop1EMF ℓ w).opLen o la)
          ((hop1EMF ℓ w).opReq o ra) (hop1OpW o + La)) := by
    intro hL hW hNotEnc
    dsimp only [hop1EMF, compFullEMF, inlineE, Computational.Proofs.WordRAM.Compile.InlineOps.withInlineE]
    cases h : compFullTbl ℓ X25519Pt w (hop1ExtraTbl ℓ X25519Pt w) o with
    | none =>
      refine ⟨fun la => ?_, fun ga la ra La hA => hLoopW.op o ga la ra La hA⟩
      change la ≤ la + hop1OpLen o; omega
    | some io =>
      rcases hop1FullTbl_cases ℓ w o io h with (hm | hl) | he
      · refine ⟨fun la => ?_, fun ga la ra La hA => ?_⟩
        · dsimp only; have h1 := hMF.len_le o io hm la; omega
        · dsimp only; exact genW_mono_L (hMF.genW o io hm ga la ra La hA) (by omega)
      · refine ⟨fun la => ?_, fun ga la ra La hA => ?_⟩
        · dsimp only
          have h1 := (atomicLitTbl_opSize_bounds ℓ X25519Pt w compOpSizeCap hw hN15 o io hl).2.1 la
          have hsz : (atomicPureOps ℓ X25519Pt).opSize o = o.opSize := rfl
          omega
        · dsimp only
          exact genW_mono_L
            ((atomicLitTbl_opSize_bounds ℓ X25519Pt w compOpSizeCap hw hN15 o io hl).2.2 ga la ra La hA)
            (by have hsz : (atomicPureOps ℓ X25519Pt).opSize o = o.opSize := rfl; omega)
      · simp only [hop1ExtraTbl, hNotEnc, ↓reduceDIte] at he
        cases he
  cases o with
  | encodeSessionRecord =>
    have hEq := hop1FullTbl_eq_encodeSessionRecord ℓ w
    dsimp only [hop1EMF, compFullEMF, inlineE,
      Computational.Proofs.WordRAM.Compile.InlineOps.withInlineE]
    rw [hEq]
    refine ⟨fun la => by show la + 4171 ≤ la + 4171; omega,
      fun ga la ra La hA => genW_mono_L (genW_encodeSessionRecord (N := N) (w := w)
        hN15 hwN ga la ra La hA) (by simp [hop1OpW])⟩
  | wrapPreKeyWire =>
    cases hSub : atomicWrapPreKeyTbl ℓ X25519Pt w .wrapPreKeyWire with
    | none => simp [atomicWrapPreKeyTbl] at hSub
    | some io =>
      have hFull : compFullTbl ℓ X25519Pt w (hop1ExtraTbl ℓ X25519Pt w) .wrapPreKeyWire = some io :=
        hop1FullTbl_eq_compMFTbl ℓ w _ _
          (hOrR (by simp [InlineTbl.orElse, compMFTbl0, compLitAllTbl]; rfl)
            (hOrL (hOrR rfl (hOrR rfl (hOrR rfl (hOrR rfl (hOrR rfl (hOrR rfl
              (hOrR rfl (hOrR rfl (hOrR rfl (hOrR rfl (hOrL hSub)))))))))))))
      dsimp only [hop1EMF, compFullEMF, inlineE,
        Computational.Proofs.WordRAM.Compile.InlineOps.withInlineE]
      rw [hFull]
      have hb := atomicWrapPreKeyTbl_bnd ℓ X25519Pt w hw hN15 hwN (compSz ℓ X25519Pt w)
        (compSz_wrapPreKey_ge ℓ X25519Pt w)
      have hbk : bits (Computational.Proofs.WordRAM.Compile.InlineBytesOps.capK w (preKeyCap ℓ)) ≤ 192 :=
        (bits_capK_le_w (by omega)).trans hw192
      have hEqIo : io = Computational.Proofs.WordRAM.Compile.InlineWrapPreKey.wrapPreKeyOp ℓ X25519Pt w := by
        simp [atomicWrapPreKeyTbl] at hSub; exact hSub.symm
      subst hEqIo
      refine ⟨fun la => hb.len_le _ _ hSub la, fun ga la ra La hA =>
        genW_mono_L (genW_wrapPreKey (N := N) hw hN15 hwN ga la ra La hA)
          (by dsimp only [hop1OpW]; omega)⟩
  | parsePreKeyWire =>
    cases hSub : atomicParsePreKeyTbl ℓ X25519Pt w .parsePreKeyWire with
    | none => simp [atomicParsePreKeyTbl] at hSub
    | some io =>
      have hFull : compFullTbl ℓ X25519Pt w (hop1ExtraTbl ℓ X25519Pt w) .parsePreKeyWire = some io :=
        hop1FullTbl_eq_compMFTbl ℓ w _ _
          (hOrR (by simp [InlineTbl.orElse, compMFTbl0, compLitAllTbl]; rfl)
            (hOrL (hOrR rfl (hOrR rfl (hOrR rfl (hOrR rfl (hOrR rfl (hOrR rfl
              (hOrR rfl (hOrR rfl (hOrR rfl (hOrR rfl (hOrR rfl (hOrR rfl
                (hOrR rfl (hOrL hSub))))))))))))))))
      dsimp only [hop1EMF, compFullEMF, inlineE,
        Computational.Proofs.WordRAM.Compile.InlineOps.withInlineE]
      rw [hFull]
      have hb := atomicParsePreKeyTbl_bnd ℓ X25519Pt w hN15 hwN (compSz ℓ X25519Pt w) (fun _ => le_rfl)
      refine ⟨fun la => hb.len_le _ _ hSub la, fun ga la ra La hA =>
        genW_mono_L (hb.genW _ _ hSub ga la ra La hA) (by dsimp only [hop1OpW]; omega)⟩
  | partneredInnerBytes =>
    cases hSub : atomicPartneredInnerTbl ℓ X25519Pt w .partneredInnerBytes with
    | none => simp [atomicPartneredInnerTbl] at hSub
    | some io =>
      have hFull : compFullTbl ℓ X25519Pt w (hop1ExtraTbl ℓ X25519Pt w) .partneredInnerBytes = some io :=
        hop1FullTbl_eq_compMFTbl ℓ w _ _
          (hOrR (by simp [InlineTbl.orElse, compMFTbl0, compLitAllTbl]; rfl)
            (hOrL (hOrR rfl (hOrR rfl (hOrR rfl (hOrR rfl (hOrR rfl (hOrR rfl
              (hOrR rfl (hOrR rfl (hOrR rfl (hOrR rfl (hOrR rfl (hOrR rfl
                (hOrR rfl (hOrR rfl (hOrL hSub)))))))))))))))))
      dsimp only [hop1EMF, compFullEMF, inlineE,
        Computational.Proofs.WordRAM.Compile.InlineOps.withInlineE]
      rw [hFull]
      have hb := atomicPartneredInnerTbl_bnd ℓ X25519Pt w hN15 hwN (compSz ℓ X25519Pt w) (fun _ => le_rfl)
      refine ⟨fun la => hb.len_le _ _ hSub la, fun ga la ra La hA =>
        genW_mono_L (hb.genW _ _ hSub ga la ra La hA) (by dsimp only [hop1OpW]; omega)⟩
  | wrapWhisperWire =>
    cases hSub : atomicWrapWhisperTbl ℓ X25519Pt w .wrapWhisperWire with
    | none => simp [atomicWrapWhisperTbl] at hSub
    | some io =>
      have hFull : compFullTbl ℓ X25519Pt w (hop1ExtraTbl ℓ X25519Pt w) .wrapWhisperWire = some io :=
        hop1FullTbl_eq_compMFTbl ℓ w _ _
          (hOrR (by simp [InlineTbl.orElse, compMFTbl0, compLitAllTbl]; rfl)
            (hOrL (hOrR rfl (hOrR rfl (hOrR rfl (hOrR rfl (hOrR rfl (hOrR rfl
              (hOrR rfl (hOrL hSub))))))))))
      dsimp only [hop1EMF, compFullEMF, inlineE,
        Computational.Proofs.WordRAM.Compile.InlineOps.withInlineE]
      rw [hFull]
      have hb := atomicWrapWhisperTbl_bnd ℓ X25519Pt w hN15 hwN (compSz ℓ X25519Pt w)
        (compSz_wrapWhisper_ge ℓ X25519Pt w)
      have hbk : bits (Computational.Proofs.WordRAM.Compile.InlineBytesOps.capK w
          (wrapWhisperWireSpec ℓ X25519Pt).k) ≤ 192 :=
        (bits_capK_le_w (by omega)).trans hw192
      have hEqIo : io = Computational.Proofs.WordRAM.Compile.InlineWrapWhisper.wrapOp w
          (wrapWhisperWireSpec ℓ X25519Pt) := by
        simp [atomicWrapWhisperTbl] at hSub; exact hSub.symm
      subst hEqIo
      refine ⟨fun la => hb.len_le _ _ hSub la, fun ga la ra La hA =>
        genW_mono_L (genW_wrap_small (N := N) hN15 hwN
          (by show 1 + 2 * _root_.CryptoVerification.E2E.wireWhisper.toNat ≤ 15; decide) ga la ra La hA)
          (by dsimp only [wrapWhisperWireSpec, hop1OpW] at hbk ⊢; omega)⟩
  | splitWhisperWire =>
    cases hSub : atomicSplitWhisperTbl ℓ X25519Pt w .splitWhisperWire with
    | none => simp [atomicSplitWhisperTbl] at hSub
    | some io =>
      have hFull : compFullTbl ℓ X25519Pt w (hop1ExtraTbl ℓ X25519Pt w) .splitWhisperWire = some io :=
        hop1FullTbl_eq_compMFTbl ℓ w _ _
          (hOrR (by simp [InlineTbl.orElse, compMFTbl0, compLitAllTbl]; rfl)
            (hOrL (hOrR rfl (hOrR rfl (hOrR rfl (hOrR rfl (hOrR rfl (hOrL hSub))))))))
      dsimp only [hop1EMF, compFullEMF, inlineE,
        Computational.Proofs.WordRAM.Compile.InlineOps.withInlineE]
      rw [hFull]
      have hb := atomicSplitWhisperTbl_bnd22 ℓ X25519Pt w hN15 hwN (compSz ℓ X25519Pt w) (fun _ => le_rfl)
      refine ⟨fun la => hb.len_le _ _ hSub la, fun ga la ra La hA =>
        genW_mono_L (hb.genW _ _ hSub ga la ra La hA) (by dsimp only [hop1OpW]; omega)⟩
  | finVal n =>
    cases hSub : atomicFinValTbl ℓ X25519Pt w (.finVal n) with
    | none => simp [atomicFinValTbl] at hSub
    | some io =>
      have hFull : compFullTbl ℓ X25519Pt w (hop1ExtraTbl ℓ X25519Pt w) (.finVal n) = some io := by
        refine hop1FullTbl_eq_compMFTbl ℓ w _ _ ?_
        have h0 : compMFTbl0 ℓ X25519Pt w (.finVal n) = none := rfl
        have h1 : compLitAllTbl ℓ X25519Pt w (.finVal n) = none := rfl
        simp only [compMFTbl, compMFTblX, InlineTbl.orElse, h0, h1, hSub]
      dsimp only [hop1EMF, compFullEMF, inlineE,
        Computational.Proofs.WordRAM.Compile.InlineOps.withInlineE]
      rw [hFull]
      have hb := atomicFinValTbl_bnd ℓ X25519Pt w hN15 hwN (compSz ℓ X25519Pt w) (fun _ _ => le_rfl)
      refine ⟨fun la => hb.len_le _ _ hSub la, fun ga la ra La hA =>
        genW_mono_L (hb.genW _ _ hSub ga la ra La hA) (by dsimp only [hop1OpW]; omega)⟩
  | u32Lit v =>
    cases hSub : atomicFixedLitTbl ℓ X25519Pt w (.u32Lit v) with
    | none =>
      simp [atomicFixedLitTbl] at hSub
      have hpow : 32 < 2 ^ w := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by decide) hw)
      omega
    | some io =>
      have hFull : compFullTbl ℓ X25519Pt w (hop1ExtraTbl ℓ X25519Pt w) (.u32Lit v) = some io := by
        refine hop1FullTbl_eq_compMFTbl ℓ w _ _ ?_
        have h0 : compMFTbl0 ℓ X25519Pt w (.u32Lit v) = none := rfl
        have h1 : Computational.Proofs.WordRAM.Compile.InlineLitOps.atomicLitTbl ℓ X25519Pt w
            compLitK (.u32Lit v) = none := rfl
        simp only [compMFTbl, compLitAllTbl, InlineTbl.orElse, h0, h1, hSub]
      dsimp only [hop1EMF, compFullEMF, inlineE,
        Computational.Proofs.WordRAM.Compile.InlineOps.withInlineE]
      rw [hFull]
      have hb := atomicFixedLitTbl_bnd ℓ X25519Pt w hw hN15 (compSz ℓ X25519Pt w)
      refine ⟨fun la => hb.len_le _ _ hSub la, fun ga la ra La hA =>
        genW_mono_L (hb.genW _ _ hSub ga la ra La hA) (by dsimp only [hop1OpW]; omega)⟩
  | bytesLen m =>
    cases hSub : atomicWordTbl ℓ X25519Pt w (.bytesLen m) with
    | none => simp [atomicWordTbl] at hSub
    | some io =>
      have h0 : compBlobEqTbl ℓ X25519Pt w (.bytesLen m) = none := rfl
      have hT0 : compMFTbl0 ℓ X25519Pt w (.bytesLen m) = some io := by
        simp only [compMFTbl0, atomicL1bTbl, InlineTbl.orElse, h0, hSub]
      dsimp only [hop1EMF, compFullEMF, inlineE,
        Computational.Proofs.WordRAM.Compile.InlineOps.withInlineE]
      rw [hMFTbl0 io hT0]
      refine ⟨fun la => atomicWordTbl_len_le ℓ X25519Pt w _ _ hSub la, fun ga la ra La hA =>
        genW_mono_L (atomicWordTbl_genW ℓ X25519Pt w hN15 _ _ hSub ga la ra La hA)
          (by dsimp only [hop1OpW]; omega)⟩
  | u32OfNat =>
    cases hSub : atomicScalarTbl ℓ X25519Pt .u32OfNat with
    | none => simp [atomicScalarTbl] at hSub
    | some io =>
      have h0 : compBlobEqTbl ℓ X25519Pt w .u32OfNat = none := rfl
      have h1 : atomicWordTbl ℓ X25519Pt w .u32OfNat = none := rfl
      have hT0 : compMFTbl0 ℓ X25519Pt w .u32OfNat = some io := by
        simp only [compMFTbl0, atomicL1bTbl, InlineTbl.orElse, h0, h1, hSub]
      dsimp only [hop1EMF, compFullEMF, inlineE,
        Computational.Proofs.WordRAM.Compile.InlineOps.withInlineE]
      rw [hMFTbl0 io hT0]
      refine ⟨fun la => atomicScalarTbl_len_le ℓ X25519Pt _ _ hSub la, fun ga la ra La hA =>
        genW_mono_L (atomicScalarTbl_genW ℓ X25519Pt hN15 _ _ hSub ga la ra La hA)
          (by dsimp only [hop1OpW]; omega)⟩
  | pu32OfNat =>
    cases hSub : atomicScalarTbl ℓ X25519Pt .pu32OfNat with
    | none => simp [atomicScalarTbl] at hSub
    | some io =>
      have h0 : compBlobEqTbl ℓ X25519Pt w .pu32OfNat = none := rfl
      have h1 : atomicWordTbl ℓ X25519Pt w .pu32OfNat = none := rfl
      have hT0 : compMFTbl0 ℓ X25519Pt w .pu32OfNat = some io := by
        simp only [compMFTbl0, atomicL1bTbl, InlineTbl.orElse, h0, h1, hSub]
      dsimp only [hop1EMF, compFullEMF, inlineE,
        Computational.Proofs.WordRAM.Compile.InlineOps.withInlineE]
      rw [hMFTbl0 io hT0]
      refine ⟨fun la => atomicScalarTbl_len_le ℓ X25519Pt _ _ hSub la, fun ga la ra La hA =>
        genW_mono_L (atomicScalarTbl_genW ℓ X25519Pt hN15 _ _ hSub ga la ra La hA)
          (by dsimp only [hop1OpW]; omega)⟩
  | checkShortCiphertext =>
    cases hSub : atomicCheckShortCtTbl ℓ X25519Pt .checkShortCiphertext with
    | none => simp [atomicCheckShortCtTbl] at hSub
    | some io =>
      have h0 : compBlobEqTbl ℓ X25519Pt w .checkShortCiphertext = none := rfl
      have h1 : atomicL1bTbl ℓ X25519Pt w .checkShortCiphertext = none := rfl
      have h2 : Computational.Proofs.WordRAM.Compile.InlineScalarOps.atomicScalarWordTbl
          ℓ X25519Pt w .checkShortCiphertext = none := rfl
      have hT0 : compMFTbl0 ℓ X25519Pt w .checkShortCiphertext = some io := by
        simp only [compMFTbl0, InlineTbl.orElse, h0, h1, h2, hSub]
      dsimp only [hop1EMF, compFullEMF, inlineE,
        Computational.Proofs.WordRAM.Compile.InlineOps.withInlineE]
      rw [hMFTbl0 io hT0]
      have hb := atomicCheckShortCtTbl_bnd ℓ X25519Pt hN15 (compSz ℓ X25519Pt w)
      refine ⟨fun la => hb.len_le _ _ hSub la, fun ga la ra La hA =>
        genW_mono_L (hb.genW _ _ hSub ga la ra La hA) (by dsimp only [hop1OpW]; omega)⟩
  | finEq n =>
    cases hT0 : compMFTbl0 ℓ X25519Pt w (.finEq n) with
    | none => simp [compMFTbl0, InlineTbl.orElse, compBlobEqTbl,
        Computational.Proofs.WordRAM.Compile.InlineBlobEq.blobEqTbl, compBlobEq?] at hT0
    | some io =>
      dsimp only [hop1EMF, compFullEMF, inlineE,
        Computational.Proofs.WordRAM.Compile.InlineOps.withInlineE]
      rw [hMFTbl0 io hT0]
      have hb := compMFTbl0_bnd ℓ X25519Pt w hw hN15 hwN
      refine ⟨fun la => hb.len_le _ _ hT0 la, fun ga la ra La hA =>
        genW_mono_L (hb.genW _ _ hT0 ga la ra La hA) (by dsimp only [hop1OpW]; omega)⟩
  | pbytesEq m₁ m₂ =>
    cases hT0 : compMFTbl0 ℓ X25519Pt w (.pbytesEq m₁ m₂) with
    | none => simp [compMFTbl0, InlineTbl.orElse, compBlobEqTbl,
        Computational.Proofs.WordRAM.Compile.InlineBlobEq.blobEqTbl, compBlobEq?,
        Computational.Proofs.WordRAM.Compile.Templates.BlobEqW.atomicPureBlobEq?] at hT0
    | some io =>
      dsimp only [hop1EMF, compFullEMF, inlineE,
        Computational.Proofs.WordRAM.Compile.InlineOps.withInlineE]
      rw [hMFTbl0 io hT0]
      have hb := compMFTbl0_bnd ℓ X25519Pt w hw hN15 hwN
      refine ⟨fun la => hb.len_le _ _ hT0 la, fun ga la ra La hA =>
        genW_mono_L (hb.genW _ _ hT0 ga la ra La hA) (by dsimp only [hop1OpW]; omega)⟩
  | pu32Eq =>
    cases hT0 : compMFTbl0 ℓ X25519Pt w .pu32Eq with
    | none => simp [compMFTbl0, InlineTbl.orElse, compBlobEqTbl,
        Computational.Proofs.WordRAM.Compile.InlineBlobEq.blobEqTbl, compBlobEq?,
        Computational.Proofs.WordRAM.Compile.Templates.BlobEqW.atomicPureBlobEq?,
        atomicL1bTbl, atomicWordTbl, atomicScalarTbl,
        Computational.Proofs.WordRAM.Compile.InlineWordOps2.atomicScalarEqTbl,
        Computational.Proofs.WordRAM.Compile.InlineWordOps2.atomicScalarEq?] at hT0
    | some io =>
      dsimp only [hop1EMF, compFullEMF, inlineE,
        Computational.Proofs.WordRAM.Compile.InlineOps.withInlineE]
      rw [hMFTbl0 io hT0]
      have hb := compMFTbl0_bnd ℓ X25519Pt w hw hN15 hwN
      refine ⟨fun la => hb.len_le _ _ hT0 la, fun ga la ra La hA =>
        genW_mono_L (hb.genW _ _ hT0 ga la ra La hA) (by dsimp only [hop1OpW]; omega)⟩
  | pu32ToNat =>
    cases hT0 : compMFTbl0 ℓ X25519Pt w .pu32ToNat with
    | none => simp [compMFTbl0, InlineTbl.orElse, compBlobEqTbl,
        Computational.Proofs.WordRAM.Compile.InlineBlobEq.blobEqTbl, compBlobEq?,
        Computational.Proofs.WordRAM.Compile.Templates.BlobEqW.atomicPureBlobEq?,
        atomicL1bTbl, atomicWordTbl, atomicScalarTbl,
        Computational.Proofs.WordRAM.Compile.InlineWordOps2.atomicScalarEqTbl,
        Computational.Proofs.WordRAM.Compile.InlineWordOps2.atomicScalarEq?,
        Computational.Proofs.WordRAM.Compile.InlineScalarOps.atomicScalarWordTbl] at hT0
    | some io =>
      dsimp only [hop1EMF, compFullEMF, inlineE,
        Computational.Proofs.WordRAM.Compile.InlineOps.withInlineE]
      rw [hMFTbl0 io hT0]
      have hb := compMFTbl0_bnd ℓ X25519Pt w hw hN15 hwN
      refine ⟨fun la => hb.len_le _ _ hT0 la, fun ga la ra La hA =>
        genW_mono_L (hb.genW _ _ hT0 ga la ra La hA) (by dsimp only [hop1OpW]; omega)⟩
  | _ =>
    exact hFallback ⟨by dsimp only [hop1OpLen]; omega, by dsimp only [hop1OpLen]; omega⟩
      ⟨by dsimp only [hop1OpW]; omega, by dsimp only [hop1OpW]; omega⟩ (by intro h; cases h)

theorem hop1EMF_opLen_le (ℓ w : ℕ) (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (h9ell : 9 * ℓ + 2 ≤ 2 ^ 193) (o : AtomicPureOp) (la : ℕ) :
    (hop1EMF ℓ w).opLen o la ≤ la + hop1OpLen o :=
  (hop1FullTbl_sub_len_and_genW ℓ w (2 ^ 193) hw hw192 (by norm_num) (hw192.trans (by norm_num))
    h9ell o).1 la

theorem hop1EMF_extWOp_N (ℓ w N : ℕ) (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hN511 : 511 ≤ N) (hwN : w ≤ N) (h9ell : 9 * ℓ + 2 ≤ N) :
    ExtWOp N hop1OpW (hop1EMF ℓ w) := by
  have hLoopW := loopBase_extWOp (atomicPureOps ℓ X25519Pt) (N := N) (by omega) hop1OpW
  refine ⟨hLoopW.findB, hLoopW.anyB, hLoopW.mapB, hLoopW.foldrB, fun o ga la ra La hA => ?_⟩
  exact (hop1FullTbl_sub_len_and_genW ℓ w N hw hw192 hN511 hwN h9ell o).2 ga la ra La hA

theorem hop1EMF_extWOp_27 (ℓ w : ℕ) (hw : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6) :
    ExtWOp (2 ^ 27) hop1OpW (hop1EMF ℓ w) :=
  hop1EMF_extWOp_N ℓ w (2 ^ 27) hw hw192 (by norm_num) (hw192.trans (by norm_num)) (by omega)

theorem cliHop1QueryCodeTotal_queryW_27 (S : Setup) {ℓ w : ℕ} (hwWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6) :
    QueryW (2 ^ 27) (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).qc :=
  cliHop1QueryCodeTotal_queryW (hwFour hwWin) (by norm_num) (by have := hwWin.2; omega)
    (by omega) (by omega)

end TightOpBounds

/-! ## §2. Exact Per-Tag Query Lengths & `QueryW (2 ^ 27)` on `cliHop1QueryCodeTotal` -/

section TightQueryBounds

/-- Exact `lQ g + 6` per active `E2EAdapterTag` for `cliHop1QueryCodeTotal`. -/
@[expose] def hop1E2ETagLen : _root_.ReductionDsl.E2EAdapterTag → ℕ
  | .ki => 10800
  | .ctl => 862
  | .tr => 393
  | .ch => 433
  | .dl => 594
  | .ij => 582
  | .cr => 196

/-- Exact `lQ g + 6` per tag on `adapterCompileIfaceR` (`0` on inactive tags). -/
@[expose] def hop1TagLen {S : Setup} {ℓ w : ℕ} {hw0 : 0 < w} :
    (adapterCompileIfaceR S ℓ w hw0).Tag → ℕ
  | .inl (.inr (.inr g0)) => hop1E2ETagLen g0
  | _ => 0

private theorem regQ_ge13_tight : 13 ≤ regQ.val := by decide

private theorem flatMap_pair_len_tight :
    ∀ bs : List Bool, (bs.flatMap fun b => [true, b]).length = 2 * bs.length
  | [] => rfl
  | _ :: bs => by simp [flatMap_pair_len_tight bs]; omega

private theorem encode_nat_len_eq (n : ℕ) :
    (BitCodec.encode n).length = 2 * (_root_.MainSecurity.natToBits n).length + 2 := by
  change (((_root_.MainSecurity.natToBits n).flatMap fun b => [true, b]) ++ [false, false]).length = _
  rw [List.length_append, flatMap_pair_len_tight]; rfl

private theorem enc_len_0 : (BitCodec.encode (0 : ℕ)).length = 2 := by
  rw [encode_nat_len_eq]; simp [_root_.MainSecurity.natToBits]
private theorem enc_len_1 : (BitCodec.encode (1 : ℕ)).length = 4 := by
  rw [encode_nat_len_eq]; simp [_root_.MainSecurity.natToBits]
private theorem enc_len_2 : (BitCodec.encode (2 : ℕ)).length = 6 := by
  rw [encode_nat_len_eq]; simp [_root_.MainSecurity.natToBits]
private theorem enc_len_3 : (BitCodec.encode (3 : ℕ)).length = 6 := by
  rw [encode_nat_len_eq]; simp [_root_.MainSecurity.natToBits]
private theorem enc_len_4 : (BitCodec.encode (4 : ℕ)).length = 8 := by
  rw [encode_nat_len_eq]; simp [_root_.MainSecurity.natToBits]
private theorem enc_len_5 : (BitCodec.encode (5 : ℕ)).length = 8 := by
  rw [encode_nat_len_eq]; simp [_root_.MainSecurity.natToBits]
private theorem enc_len_6 : (BitCodec.encode (6 : ℕ)).length = 8 := by
  rw [encode_nat_len_eq]; simp [_root_.MainSecurity.natToBits]
private theorem enc_len_7 : (BitCodec.encode (7 : ℕ)).length = 8 := by
  rw [encode_nat_len_eq]; simp [_root_.MainSecurity.natToBits]
private theorem enc_len_8 : (BitCodec.encode (8 : ℕ)).length = 10 := by
  rw [encode_nat_len_eq]; simp [_root_.MainSecurity.natToBits]
private theorem enc_len_9 : (BitCodec.encode (9 : ℕ)).length = 10 := by
  rw [encode_nat_len_eq]; simp [_root_.MainSecurity.natToBits]
private theorem enc_len_10 : (BitCodec.encode (10 : ℕ)).length = 10 := by
  rw [encode_nat_len_eq]; simp [_root_.MainSecurity.natToBits]
private theorem enc_len_11 : (BitCodec.encode (11 : ℕ)).length = 10 := by
  rw [encode_nat_len_eq]; simp [_root_.MainSecurity.natToBits]
private theorem enc_len_12 : (BitCodec.encode (12 : ℕ)).length = 10 := by
  rw [encode_nat_len_eq]; simp [_root_.MainSecurity.natToBits]
private theorem enc_len_13 : (BitCodec.encode (13 : ℕ)).length = 10 := by
  rw [encode_nat_len_eq]; simp [_root_.MainSecurity.natToBits]

private theorem sidChalSer_ctl_len_eq (S : Setup) (ℓ w : ℕ) :
    (sidChalSer (ℓ := ℓ) (Pt := X25519Pt) S w regQ_ge13_tight [true, false, true] []).len = 738 := by
  dsimp only [sidChalSer, Computational.Proofs.WordRAM.Native.PqPhaseLaySer.nserBranch,
    compIdxFlatArm, nserPrefixed, ReductionDsl.FinT,
    Computational.Proofs.WordRAM.Native.SessQuerySer.flatSer,
    Computational.Proofs.WordRAM.Native.SerI.nserProd,
    Computational.Proofs.WordRAM.Native.SerI.nserBase]
  simp only [Computational.Proofs.WordRAM.Compile.MacroWord.Nav.navCode,
    Computational.Proofs.WordRAM.Compile.MacroWord.Nav.navSteps,
    List.nil_append, List.cons_append, List.length_cons,
    enc_len_0, enc_len_1, enc_len_2, enc_len_3]
  decide

private theorem keyIndChalSer_tff_len_eq (S : Setup) (ℓ w : ℕ) :
    (keyIndChalSer (ℓ := ℓ) (Pt := X25519Pt) S w regQ_ge13_tight [true, false, false]).len = 7455 := by
  dsimp only [keyIndChalSer, Computational.Proofs.WordRAM.Native.PqPhaseLaySer.nserBranch,
    sidChalSer, compIdxFlatArm, nserPrefixed, ReductionDsl.FinT, bundleT, hdrT, PB, PU32,
    Computational.Proofs.WordRAM.Native.SessQuerySer.flatSer,
    Computational.Proofs.WordRAM.Native.SerI.nserProd,
    Computational.Proofs.WordRAM.Native.SerI.nserOpt,
    Computational.Proofs.WordRAM.Native.SerI.nserBase,
    Computational.Proofs.WordRAM.Native.SerI.nserUnit]
  simp only [Computational.Proofs.WordRAM.Compile.MacroWord.Nav.navCode,
    Computational.Proofs.WordRAM.Compile.MacroWord.Nav.navSteps,
    List.nil_append, List.cons_append, List.length_append, List.length_cons,
    enc_len_0, enc_len_1, enc_len_2, enc_len_3, enc_len_4, enc_len_5, enc_len_6,
    enc_len_7, enc_len_8, enc_len_9, enc_len_10, enc_len_11, enc_len_12, enc_len_13]
  decide

private theorem keyIndRespDesLen_eq (ℓ w : ℕ) (hw4 : 4 ≤ w) :
    keyIndRespDesLen ℓ w X25519Pt hw4 = 3309 := by
  unfold keyIndRespDesLen
  rw [ndes_len_eq_static]
  dsimp only [keyIndRespLay, keyIndRespChain, pbLay, bundleT, hdrT, drKeyT, dhSecretsT, PB, PU32,
    sLay, aFrame, Option.getD, ndesStaticLen, ntagStaticLen, cpFrameLen]

private theorem sLayKDesLen_optNat_eq (ℓ w : ℕ) (hw0 : 0 < w) :
    sLayKDesLen ℓ (ptWidth X25519Pt) w X25519Pt hw0 (.opt .nat) (adm_noTbl _ rfl) = 84 := by
  unfold sLayKDesLen
  rw [ndes_len_eq_static]
  dsimp only [sLayK, ndesStaticLen, ntagStaticLen, cpFrameLen]

private theorem sLayKDesLen_optB32_eq (ℓ w : ℕ) (hw0 : 0 < w) :
    sLayKDesLen ℓ (ptWidth X25519Pt) w X25519Pt hw0 (.opt (B 32)) (adm_noTbl _ rfl) = 112 := by
  unfold sLayKDesLen
  rw [ndes_len_eq_static]
  dsimp only [B, sLayK, Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.aFrameK,
    Option.getD, ndesStaticLen, ntagStaticLen, cpFrameLen]

private theorem sLayKDesLen_optRR_eq (ℓ w : ℕ) (hw0 : 0 < w) :
    sLayKDesLen ℓ (ptWidth X25519Pt) w X25519Pt hw0 (.opt recvResultT) (adm_noTbl _ rfl) = 247 := by
  unfold sLayKDesLen
  rw [ndes_len_eq_static]
  dsimp only [recvResultT, PlainT, B, sLayK,
    Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.aFrameK,
    Option.getD, ndesStaticLen, ntagStaticLen, cpFrameLen]

private theorem cliSessIdxSer_len_eq (ℓ w : ℕ) (gS : E2ESessionTag) :
    (cliSessIdxSer (ℓ := ℓ) (Pt := X25519Pt) w gS).len =
      match gS with
      | .tr => 245 | .ch => 285 | .dl => 163 | .ij => 151 | .cr => 105 := by
  cases gS <;> rfl

theorem cliHop1QueryCodeTotal_lQ_eq (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) (hw4 : 4 ≤ w) (capS : ℕ)
    (g : (adapterCompileIfaceR S ℓ w hw0).Tag) (hg : hop1ActiveTag g) :
    (cliHop1QueryCodeTotal S ℓ w hw0 hw4 capS).lQ g + 6 = hop1TagLen g := by
  rcases g with (⟨_, _⟩ | (s | g0)) | _
  · exact hg.elim
  · exact nomatch s
  · rcases g0 with _ | _ | _ | _ | _ | _ | _
    · have hS := keyIndChalSer_tff_len_eq S ℓ w
      have hD := keyIndRespDesLen_eq ℓ w hw4
      simp only [cliHop1QueryCodeTotal, NSerS.ofNSerI, hop1TagLen, hop1E2ETagLen] at hS hD ⊢
      omega
    · have hS := sidChalSer_ctl_len_eq S ℓ w
      have hD := sLayKDesLen_optNat_eq ℓ w hw0
      simp only [cliHop1QueryCodeTotal, NSerS.ofNSerI, ctlClampDesLen, hop1TagLen,
        hop1E2ETagLen] at hS hD ⊢
      omega
    · have hS := cliSessIdxSer_len_eq ℓ w .tr
      have hD := sLayKDesLen_optB32_eq ℓ w hw0
      simp only [cliHop1QueryCodeTotal, hop1TagLen, hop1E2ETagLen] at hS hD ⊢
      omega
    · have hS := cliSessIdxSer_len_eq ℓ w .ch
      have hD := sLayKDesLen_optB32_eq ℓ w hw0
      simp only [cliHop1QueryCodeTotal, hop1TagLen, hop1E2ETagLen] at hS hD ⊢
      omega
    · have hS := cliSessIdxSer_len_eq ℓ w .dl
      have hD := sLayKDesLen_optRR_eq ℓ w hw0
      simp only [cliHop1QueryCodeTotal, rrClampDesLen, hop1TagLen, hop1E2ETagLen] at hS hD ⊢
      omega
    · have hS := cliSessIdxSer_len_eq ℓ w .ij
      have hD := sLayKDesLen_optRR_eq ℓ w hw0
      simp only [cliHop1QueryCodeTotal, rrClampDesLen, hop1TagLen, hop1E2ETagLen] at hS hD ⊢
      omega
    · have hS := cliSessIdxSer_len_eq ℓ w .cr
      simp only [cliHop1QueryCodeTotal, optBaseTailDesLen, hop1TagLen, hop1E2ETagLen] at hS ⊢
      omega
  · exact hg.elim

end TightQueryBounds

/-! ## §3. Tight `compLen`, Sample-Free `GenW`, & Exact AST Metric Transport -/

section TightCompLenAndGenW

/-- Static `w`-independent expression instruction-count upper bound parameterized by `opL`. -/
@[expose] def tightExprLen {S : Sig} {O : Ops S} (opL : O.Op → ℕ) :
    {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → ℕ
  | _, _, .var _ => 6
  | _, _, .unit => 4
  | _, _, .bool _ => 4
  | _, _, .nat _ => 4
  | _, _, .add a b => tightExprLen opL a + tightExprLen opL b + 10
  | _, _, .sub a b => tightExprLen opL a + tightExprLen opL b + 10
  | _, _, .mulK _ a => tightExprLen opL a + 8
  | _, _, .divK _ a => tightExprLen opL a + 8
  | _, _, .modK _ a => tightExprLen opL a + 8
  | _, _, .lt a b => tightExprLen opL a + tightExprLen opL b + 11
  | _, _, .eqN a b => tightExprLen opL a + tightExprLen opL b + 15
  | _, _, .not a => tightExprLen opL a + 8
  | _, _, .and a b => tightExprLen opL a + tightExprLen opL b + 10
  | _, _, .ite c a b => tightExprLen opL c + 4 + (tightExprLen opL b + 2 + tightExprLen opL a)
  | _, _, .pair a b => tightExprLen opL a + tightExprLen opL b + 18
  | _, _, .fst a => tightExprLen opL a + 9
  | _, _, .snd a => tightExprLen opL a + 9
  | _, _, .inl a => tightExprLen opL a + 16
  | _, _, .inr a => tightExprLen opL a + 16
  | _, _, .none => 4
  | _, _, .some a => tightExprLen opL a + 16
  | _, _, .caseOpt e n s =>
      tightExprLen opL e + 4 + (tightExprLen opL n + 2 + (9 + tightExprLen opL s + 6))
  | _, _, .caseSum e l r =>
      tightExprLen opL e + 7 + ((9 + tightExprLen opL l + 6) + 2 + (9 + tightExprLen opL r + 6))
  | _, _, .letE x b => tightExprLen opL x + tightExprLen opL b + 6
  | _, _, .op o a => tightExprLen opL a + opL o
  | _, _, .nil => 11
  | _, _, .cons x l => tightExprLen opL x + tightExprLen opL l + 28
  | _, _, .len l => tightExprLen opL l + 5
  | _, _, .take n l => tightExprLen opL n + tightExprLen opL l + 19
  | _, _, .appendL _ a b => tightExprLen opL a + tightExprLen opL b + 37
  | _, _, .findB _ l q => tightExprLen opL l + tightExprLen opL q + 49
  | _, _, .anyB _ l q => tightExprLen opL l + tightExprLen opL q + 52
  | _, _, .mapB _ l f => tightExprLen opL l + tightExprLen opL f + 52
  | _, _, .foldrB _ l z f => tightExprLen opL l + tightExprLen opL z + tightExprLen opL f + 38
  | _, _, .tconst a => tightExprLen opL a + 13
  | _, _, .tget m i => tightExprLen opL m + tightExprLen opL i + 26
  | _, _, .tset m i a => tightExprLen opL m + tightExprLen opL i + tightExprLen opL a + 52

/-- Static `w`-independent computation instruction-count upper bound parameterized by `(opL, tagL)`
for sample-free computations. -/
@[expose] def tightCompLen {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (opL : O.Op → ℕ) (tagL : I.Tag → ℕ) :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → ℕ
  | _, _, .ret e => tightExprLen opL e
  | _, _, .bind c k => tightCompLen opL tagL c + tightCompLen opL tagL k + 6
  | _, _, .ite b c d =>
      tightExprLen opL b + tightCompLen opL tagL c + tightCompLen opL tagL d + 6
  | _, _, .caseOpt e n s =>
      tightExprLen opL e + tightCompLen opL tagL n + tightCompLen opL tagL s + 21
  | _, _, .caseSum e l r =>
      tightExprLen opL e + tightCompLen opL tagL l + tightCompLen opL tagL r + 39
  | _, _, .sample _ e => tightExprLen opL e
  | _, _, .query g e => tightExprLen opL e + tagL g
  | _, _, .iter _ e b => tightExprLen opL e + tightCompLen opL tagL b + 28
  | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b =>
      tightExprLen opL e + tightCompLen opL tagL b + 52
  | _, _, .consumeFirstM _ l p mk =>
      tightExprLen opL l + tightCompLen opL tagL p + tightExprLen opL mk + 104
  | _, _, .foldM _ l z f =>
      tightExprLen opL l + tightExprLen opL z + tightCompLen opL tagL f + 47

theorem exprLen_hop1EMF_le {ℓ w : ℕ} (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (h9ell : 9 * ℓ + 2 ≤ 2 ^ 193) :
    ∀ {Γ : List (Ty (atomicSig ℓ X25519Pt))} {t : Ty (atomicSig ℓ X25519Pt)}
      (e : Expr (atomicPureOps ℓ X25519Pt) Γ t),
      exprLen (hop1EMF ℓ w) e ≤ tightExprLen hop1OpLen e := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => exact le_rfl
  | op o a ih =>
    have ho := hop1EMF_opLen_le ℓ w hw hw192 h9ell o (exprLen (hop1EMF ℓ w) a)
    dsimp only [exprLen, tightExprLen]
    omega
  | findB _ _ _ ih1 ih2 =>
    dsimp only [tightExprLen]
    change exprLen (hop1EMF ℓ w) _ + exprLen (hop1EMF ℓ w) _ + 49 ≤ _; omega
  | anyB _ _ _ ih1 ih2 =>
    dsimp only [tightExprLen]
    change exprLen (hop1EMF ℓ w) _ + exprLen (hop1EMF ℓ w) _ + 52 ≤ _; omega
  | mapB _ _ _ ih1 ih2 =>
    dsimp only [tightExprLen]
    change exprLen (hop1EMF ℓ w) _ + exprLen (hop1EMF ℓ w) _ + 52 ≤ _; omega
  | foldrB _ _ _ _ ih1 ih2 ih3 =>
    dsimp only [tightExprLen]
    change exprLen (hop1EMF ℓ w) _ + exprLen (hop1EMF ℓ w) _ + exprLen (hop1EMF ℓ w) _ + 38 ≤ _
    omega
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2
  | tget _ _ ih1 ih2 | letE _ _ ih1 ih2 =>
    dsimp only [exprLen, tightExprLen]; omega
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih =>
    dsimp only [exprLen, tightExprLen]; omega
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
  | tset _ _ _ ih1 ih2 ih3 =>
    dsimp only [exprLen, tightExprLen]; omega

theorem compLen_hop1_le {S : Setup} {ℓ w : ℕ} (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (sc : SampCode (adapterCompileIfaceR S ℓ w (hwPos hwWin))) :
    let qc := cliHop1QueryCodeTotal S ℓ w (hwPos hwWin) (hwFour hwWin) (18 * ℓ + 2 ^ 26)
    let E := hop1EMF ℓ w
    let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) sc qc
    ∀ {Γ : List (Ty (atomicSig ℓ X25519Pt))} {t : Ty (atomicSig ℓ X25519Pt)}
      (cm : Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w (hwPos hwWin)) Γ t),
      NoSamples cm → QueriesIn (@hop1ActiveTag S ℓ w (hwPos hwWin)) cm →
      compLen E EC cm ≤ tightCompLen hop1OpLen hop1TagLen cm := by
  intro qc E EC
  have h9ell : 9 * ℓ + 2 ≤ 2 ^ 193 := by omega
  have hE : ∀ {Γ' : List (Ty (atomicSig ℓ X25519Pt))} {t' : Ty (atomicSig ℓ X25519Pt)}
      (e : Expr (atomicPureOps ℓ X25519Pt) Γ' t'), exprLen E e ≤ tightExprLen hop1OpLen e :=
    fun e => exprLen_hop1EMF_le hwWin.1 hwWin.2 h9ell e
  intro Γ t cm hNs hQ
  induction cm with
  | ret e => exact hE e
  | bind c k ihc ihk =>
    have hc := ihc hNs.1 hQ.1
    have hk := ihk hNs.2 hQ.2
    change compLen E EC c + compLen E EC k + 6 ≤
      tightCompLen hop1OpLen hop1TagLen c + tightCompLen hop1OpLen hop1TagLen k + 6
    omega
  | ite b c d ihc ihd =>
    have hb := hE b
    have hc := ihc hNs.1 hQ.1
    have hd := ihd hNs.2 hQ.2
    change exprLen E b + 4 + (compLen E EC d + 2 + compLen E EC c) ≤
      tightExprLen hop1OpLen b + tightCompLen hop1OpLen hop1TagLen c +
        tightCompLen hop1OpLen hop1TagLen d + 6
    omega
  | caseOpt e n s ihn ihs =>
    have he := hE e
    have hn := ihn hNs.1 hQ.1
    have hs := ihs hNs.2 hQ.2
    change exprLen E e + 4 + (compLen E EC n + 2 + (9 + compLen E EC s + 6)) ≤
      tightExprLen hop1OpLen e + tightCompLen hop1OpLen hop1TagLen n +
        tightCompLen hop1OpLen hop1TagLen s + 21
    omega
  | caseSum e l r ihl ihr =>
    have he := hE e
    have hl := ihl hNs.1 hQ.1
    have hr := ihr hNs.2 hQ.2
    change exprLen E e + 7 + (9 + compLen E EC l + 6 + 2 + (9 + compLen E EC r + 6)) ≤
      tightExprLen hop1OpLen e + tightCompLen hop1OpLen hop1TagLen l +
        tightCompLen hop1OpLen hop1TagLen r + 39
    omega
  | sample _ _ => exact nomatch hNs
  | query g e =>
    have he := hE e
    have hq : qc.lQ g + 6 = hop1TagLen g :=
      cliHop1QueryCodeTotal_lQ_eq S ℓ w (hwPos hwWin) (hwFour hwWin) (18 * ℓ + 2 ^ 26) g hQ
    change exprLen E e + qc.lQ g + 6 ≤ tightExprLen hop1OpLen e + hop1TagLen g
    omega
  | iter _ e b ih =>
    have he := hE e
    have hb := ih hNs hQ
    change exprLen E e + compLen E EC b + 28 ≤
      tightExprLen hop1OpLen e + tightCompLen hop1OpLen hop1TagLen b + 28
    omega
  | findM K e b ih =>
    have he := hE e
    have hb := ih hNs hQ
    show findMLen K (exprLen E e) (compLen E EC b) ≤
      tightExprLen hop1OpLen e + tightCompLen hop1OpLen hop1TagLen b + 52
    unfold findMLen; omega
  | anyM K e b ih =>
    have he := hE e
    have hb := ih hNs hQ
    show anyMLen K (exprLen E e) (compLen E EC b) ≤
      tightExprLen hop1OpLen e + tightCompLen hop1OpLen hop1TagLen b + 52
    unfold anyMLen; omega
  | mapM _ e b ih =>
    have he := hE e
    have hb := ih hNs hQ
    change exprLen E e + compLen E EC b + 52 ≤
      tightExprLen hop1OpLen e + tightCompLen hop1OpLen hop1TagLen b + 52
    omega
  | consumeFirstM K l p mk ih =>
    have hl := hE l
    have hm := hE mk
    have hp := ih hNs hQ
    have hc := consumeFirstMLen_le (C := 104) (by decide) K (exprLen E l) (compLen E EC p)
      (exprLen E mk)
    change Computational.Proofs.WordRAM.Compile.CompConsumeFirst.consumeFirstMLen K
        (exprLen E l) (compLen E EC p) (exprLen E mk) ≤
      tightExprLen hop1OpLen l + tightCompLen hop1OpLen hop1TagLen p +
        tightExprLen hop1OpLen mk + 104
    omega
  | foldM _ l z f ih =>
    have hl := hE l
    have hz := hE z
    have hf := ih hNs hQ
    change exprLen E l + exprLen E z + compLen E EC f + 47 ≤
      tightExprLen hop1OpLen l + tightExprLen hop1OpLen z +
        tightCompLen hop1OpLen hop1TagLen f + 47
    omega

private def dummySampCode {S : Sig} {ι : Type} {T : OracleSpec ι} (I : Iface S T) :
    SampCode I where
  gS _ _ dst _ := storeSlot regX regD dst
  lS _ := 3
  rS _ := 1
  XS _ _ := 0

private theorem dummySampCode_W {S : Sig} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
    {N : ℕ} (hN : 15 ≤ N) : SampW N (dummySampCode I) where
  primW _ _ _ _ _ hd _ := ⟨rfl, sp_storeSlot_regX (by have := hN; omega)⟩

private theorem compileComp_congr_samp_noSamples {S : Sig} {O : Ops S} {ι : Type}
    {T : OracleSpec ι} {I : Iface S T} (w : ℕ) (E : ExtCode O)
    (sc₁ sc₂ : SampCode I) (qc : QueryCode I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t), NoSamples cm →
      compileComp w E (concreteExtCodeC sc₁ qc) cm = compileComp w E (concreteExtCodeC sc₂ qc) cm ∧
      compLen E (concreteExtCodeC sc₁ qc) cm = compLen E (concreteExtCodeC sc₂ qc) cm ∧
      compReq E (concreteExtCodeC sc₁ qc) cm = compReq E (concreteExtCodeC sc₂ qc) cm
  | _, _, .ret _, _ => ⟨rfl, rfl, rfl⟩
  | _, _, .sample _ _, h => nomatch h
  | _, _, .query _ _, _ => ⟨rfl, rfl, rfl⟩
  | _, _, .bind c k, h => by
    obtain ⟨h1c, h2c, h3c⟩ := compileComp_congr_samp_noSamples w E sc₁ sc₂ qc c h.1
    obtain ⟨h1k, h2k, h3k⟩ := compileComp_congr_samp_noSamples w E sc₁ sc₂ qc k h.2
    simp only [compLen] at h2c h2k ⊢
    exact ⟨by simp only [compileComp, h1c, h2c, h1k, h2k],
      by simp only [compileComp.compLen, h2c, h2k],
      by simp only [compReq, h3c, h3k]⟩
  | _, _, .ite _ c d, h => by
    obtain ⟨h1c, h2c, h3c⟩ := compileComp_congr_samp_noSamples w E sc₁ sc₂ qc c h.1
    obtain ⟨h1d, h2d, h3d⟩ := compileComp_congr_samp_noSamples w E sc₁ sc₂ qc d h.2
    simp only [compLen] at h2c h2d ⊢
    exact ⟨by simp only [compileComp, h1c, h2c, h1d, h2d]; rfl,
      by simp only [compileComp.compLen, h2c, h2d]; rfl,
      by simp only [compReq, h3c, h3d]; rfl⟩
  | _, _, .caseOpt _ n s, h => by
    obtain ⟨h1n, h2n, h3n⟩ := compileComp_congr_samp_noSamples w E sc₁ sc₂ qc n h.1
    obtain ⟨h1s, h2s, h3s⟩ := compileComp_congr_samp_noSamples w E sc₁ sc₂ qc s h.2
    simp only [compLen] at h2n h2s ⊢
    exact ⟨by simp only [compileComp, h1n, h2n, h1s, h2s]; rfl,
      by simp only [compileComp.compLen, h2n, h2s]; rfl,
      by simp only [compReq, h3n, h3s]; rfl⟩
  | _, _, .caseSum _ l r, h => by
    obtain ⟨h1l, h2l, h3l⟩ := compileComp_congr_samp_noSamples w E sc₁ sc₂ qc l h.1
    obtain ⟨h1r, h2r, h3r⟩ := compileComp_congr_samp_noSamples w E sc₁ sc₂ qc r h.2
    simp only [compLen] at h2l h2r ⊢
    exact ⟨by simp only [compileComp, h1l, h2l, h1r, h2r]; rfl,
      by simp only [compileComp.compLen, h2l, h2r]; rfl,
      by simp only [compReq, h3l, h3r]; rfl⟩
  | _, _, .iter _ _ b, h => by
    obtain ⟨h1b, h2b, h3b⟩ := compileComp_congr_samp_noSamples w E sc₁ sc₂ qc b h
    simp only [compLen] at h2b ⊢
    exact ⟨by simp only [compileComp, h1b, h2b]; rfl,
      by simp only [compileComp.compLen, h2b]; rfl,
      by simp only [compReq, h3b]; rfl⟩
  | _, _, .findM _ _ b, h => by
    obtain ⟨h1b, h2b, h3b⟩ := compileComp_congr_samp_noSamples w E sc₁ sc₂ qc b h
    simp only [compLen] at h2b ⊢
    exact ⟨by simp only [compileComp, h1b, h2b]; rfl,
      by simp only [compileComp.compLen, h2b]; rfl,
      by simp only [compReq, h3b]; rfl⟩
  | _, _, .anyM _ _ b, h => by
    obtain ⟨h1b, h2b, h3b⟩ := compileComp_congr_samp_noSamples w E sc₁ sc₂ qc b h
    simp only [compLen] at h2b ⊢
    exact ⟨by simp only [compileComp, h1b, h2b]; rfl,
      by simp only [compileComp.compLen, h2b]; rfl,
      by simp only [compReq, h3b]; rfl⟩
  | _, _, .mapM _ _ b, h => by
    obtain ⟨h1b, h2b, h3b⟩ := compileComp_congr_samp_noSamples w E sc₁ sc₂ qc b h
    simp only [compLen] at h2b ⊢
    exact ⟨by simp only [compileComp, h1b, h2b]; rfl,
      by simp only [compileComp.compLen, h2b]; rfl,
      by simp only [compReq, h3b]; rfl⟩
  | _, _, .consumeFirstM _ _ p _, h => by
    obtain ⟨h1p, h2p, h3p⟩ := compileComp_congr_samp_noSamples w E sc₁ sc₂ qc p h
    simp only [compLen] at h2p ⊢
    exact ⟨by simp only [compileComp, h1p, h2p]; rfl,
      by simp only [compileComp.compLen, h2p]; rfl,
      by simp only [compReq, h3p]; rfl⟩
  | _, _, .foldM _ _ _ f, h => by
    obtain ⟨h1f, h2f, h3f⟩ := compileComp_congr_samp_noSamples w E sc₁ sc₂ qc f h
    simp only [compLen] at h2f ⊢
    exact ⟨by simp only [compileComp, h1f, h2f]; rfl,
      by simp only [compileComp.compLen, h2f]; rfl,
      by simp only [compReq, h3f]; rfl⟩

/-- Sample-free `compileComp_genW_op` at arbitrary `N ≥ 15` without requiring `SampW N sc`. -/
theorem compileComp_genW_op_noSamples {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {N w : ℕ} {opW : O.Op → ℕ}
    (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I)
    (hN : 15 ≤ N) (hw : w ≤ N) (hE : ExtWOp N opW E) (hQ : QueryW N qc)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (hNs : NoSamples cm) :
    GenW N (compileComp w E (concreteExtCodeC sc qc) cm)
      (compLen E (concreteExtCodeC sc qc) cm)
      (compReq E (concreteExtCodeC sc qc) cm)
      (compLitW cm + compOpW opW cm) := by
  obtain ⟨h1, h2, h3⟩ := compileComp_congr_samp_noSamples w E sc (dummySampCode I) qc cm hNs
  rw [h1, h2, h3]
  exact compileComp_genW_op E (concreteExtCodeC (dummySampCode I) qc) hN hw hE
    (concreteExtCodeC_extWC (dummySampCode I) qc hN (dummySampCode_W I hN) hQ) cm

/-- `AstCostSpec` realizing `tightExprLen` / `tightCompLen` so all 5-stage metric preservation
follows uniformly from `Form1.AutoV3.PipelineTransport`.
Note: `cFindM := fun _ => 52` and `cAnyM := fun _ => 52` intentionally match the pre-existing
`@[expose] def tightCompLen` (imported by `CliHop1Tight27` and `FlatCliModelInst{Bank3,Stats}`)
rather than `Compile.Auto.AstMetric.tightLenSpec` (`47`), preserving downstream `@[expose]`
definition identity (`52 ≥ 47` is a conservative bound and `CliHop1` is `SimpleComp`, containing
no `.findM`/`.anyM` constructors). -/
private def tightCompLenSpec {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
    (opL : O.Op → ℕ) (tagL : I.Tag → ℕ) : AstCostSpec S O I where
  cVar := 6; cUnit := 4; cBool := 4; cNat := fun _ => 4; cOp := opL
  cNot := 8; cFst := 9; cSnd := 9; cInl := 16; cInr := 16; cSome := 16; cLen := 5; cTconst := 13
  cNone := 4; cNil := 11; cMulK := fun _ => 8; cDivK := fun _ => 8; cModK := fun _ => 8
  cAdd := 10; cSub := 10; cLt := 11; cEqN := 15; cAnd := 10; cPair := 18; cCons := 28; cTake := 19
  cTget := 26; cLetE := 6; cAppendL := fun _ => 37; cFindB := fun _ => 49; cAnyB := fun _ => 52
  cMapB := fun _ => 52; cIte := 6; cCaseOpt := 21; cCaseSum := 39; cTset := 52; cFoldrB := fun _ => 38
  cRet := 0; cBind := 6; cCIte := 6; cCCaseOpt := 21; cCCaseSum := 39
  cSample := fun _ => 0; cQuery := tagL
  cIter := fun _ => 28; cFindM := fun _ => 52; cAnyM := fun _ => 52; cMapM := fun _ => 52
  cConsumeFirstM := fun _ => 104; cFoldM := fun _ => 47

private theorem astExprM_tightCompLenSpec {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    (I : Iface S T) (opL : O.Op → ℕ) (tagL : I.Tag → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      astExprM (tightCompLenSpec I opL tagL) e = tightExprLen opL e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op _ a | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a
  | _, _, .some a | _, _, .len a | _, _, .tconst a | _, _, .mulK _ a | _, _, .divK _ a
  | _, _, .modK _ a => by
      dsimp only [astExprM, tightExprLen]
      rw [astExprM_tightCompLenSpec I opL tagL a]; dsimp only [tightCompLenSpec]; omega
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b | _, _, .letE a b
  | _, _, .appendL _ a b | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b => by
      dsimp only [astExprM, tightExprLen]
      rw [astExprM_tightCompLenSpec I opL tagL a, astExprM_tightCompLenSpec I opL tagL b]
      dsimp only [tightCompLenSpec]; omega
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b
  | _, _, .foldrB _ c a b => by
      dsimp only [astExprM, tightExprLen]
      rw [astExprM_tightCompLenSpec I opL tagL c, astExprM_tightCompLenSpec I opL tagL a,
        astExprM_tightCompLenSpec I opL tagL b]
      dsimp only [tightCompLenSpec]; omega

private theorem astCompM_tightCompLenSpec {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    (I : Iface S T) (opL : O.Op → ℕ) (tagL : I.Tag → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      astCompM (tightCompLenSpec I opL tagL) c = tightCompLen opL tagL c
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => by
      dsimp only [astCompM, tightCompLen]
      rw [astExprM_tightCompLenSpec I opL tagL e]; dsimp only [tightCompLenSpec]; omega
  | _, _, .bind c k => by
      dsimp only [astCompM, tightCompLen]
      rw [astCompM_tightCompLenSpec I opL tagL c, astCompM_tightCompLenSpec I opL tagL k]
      dsimp only [tightCompLenSpec]; omega
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      dsimp only [astCompM, tightCompLen]
      rw [astExprM_tightCompLenSpec I opL tagL b, astCompM_tightCompLenSpec I opL tagL c,
        astCompM_tightCompLenSpec I opL tagL d]
      dsimp only [tightCompLenSpec]; omega
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      dsimp only [astCompM, tightCompLen]
      rw [astExprM_tightCompLenSpec I opL tagL e, astCompM_tightCompLenSpec I opL tagL b]
      dsimp only [tightCompLenSpec]; omega
  | _, _, .consumeFirstM _ l p mk => by
      dsimp only [astCompM, tightCompLen]
      rw [astExprM_tightCompLenSpec I opL tagL l, astCompM_tightCompLenSpec I opL tagL p,
        astExprM_tightCompLenSpec I opL tagL mk]
      dsimp only [tightCompLenSpec]; omega
  | _, _, .foldM _ l z f => by
      dsimp only [astCompM, tightCompLen]
      rw [astExprM_tightCompLenSpec I opL tagL l, astExprM_tightCompLenSpec I opL tagL z,
        astCompM_tightCompLenSpec I opL tagL f]
      dsimp only [tightCompLenSpec]; omega

private theorem purePhase_noSamples_and_astCompM (S : Setup) (ℓ : ℕ)
    (MP₀ : CryptoVerification.E2E.RAM.ModelPrimArgs ℓ X25519Pt) (w : ℕ) (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ X25519Pt))} {t : Ty (atomicSig ℓ X25519Pt)}
    (c_at : Comp (atomicAdapterOps ℓ MP₀.sp.decT MP₀.sp.encT)
      (_root_.CryptoVerification.E2E.e2eBhAdapterIface S ℓ X25519Pt) Γ t)
    (hNs : NoSamples c_at) (hOp : CompOps IsInlOp c_at)
    (hUn : CompOps IsInlOp (Comp.inlR
      (withOpQ (e2eBhAdapterIfaceR S ℓ X25519Pt w hw0) (modelE ℓ X25519Pt (BhG S ℓ))
        (modelAdapterTbl (BhG S ℓ) MP₀) (noStbl (e2eBhAdapterIfaceR S ℓ X25519Pt w hw0)))
      (adapterRest ℓ X25519Pt (BhG S ℓ))
      (liftC (e2eBhAdapterIfaceR S ℓ X25519Pt w hw0) (modelE ℓ X25519Pt (BhG S ℓ))
        (modelAdapterTbl (BhG S ℓ) MP₀) (noStbl (e2eBhAdapterIfaceR S ℓ X25519Pt w hw0))
        (reSampC (I := _root_.CryptoVerification.E2E.e2eBhAdapterIface S ℓ X25519Pt)
          (atomicSampFn ℓ X25519Pt w hw0) c_at)))) :
    let I_r := e2eBhAdapterIfaceR S ℓ X25519Pt w hw0
    let Emb := modelE ℓ X25519Pt (BhG S ℓ)
    let Tbl := modelAdapterTbl (BhG S ℓ) MP₀
    let I_end := Computational.Proofs.ReductionDsl.OpQueryE2EBij.adapterIface ℓ X25519Pt (BhG S ℓ) MP₀ I_r
    let c_pure := compUnInl _ hUn
    NoSamples c_pure ∧
    ∀ (sp : AstCostSpec (atomicSig ℓ X25519Pt) (atomicPureOps ℓ X25519Pt) I_end)
      (sp0 : AstCostSpec (atomicSig ℓ X25519Pt) (atomicAdapterOps ℓ MP₀.sp.decT MP₀.sp.encT)
        (_root_.CryptoVerification.E2E.e2eBhAdapterIface S ℓ X25519Pt)),
      (sp0 = { pullSpecWithOpQ I_r Emb Tbl (noStbl I_r)
        (pullSpecInlR (withOpQ I_r Emb Tbl (noStbl I_r)) (adapterRest ℓ X25519Pt (BhG S ℓ))
          (pullSpecInlOp sp)) with
        cOp := sp0.cOp, cSample := sp0.cSample, cQuery := sp0.cQuery }) →
      (∀ o₁, sp0.cOp (.inl o₁) = sp.cOp o₁) →
      (∀ g, sp0.cQuery g = sp.cQuery (.inl (.inr (.inr g)))) →
      astCompM sp c_pure = astCompM sp0 c_at := by
  intro I_r Emb Tbl I_end c_pure
  have hReOp : CompOps IsInlOp (reSampC (I := _root_.CryptoVerification.E2E.e2eBhAdapterIface S ℓ X25519Pt)
      (atomicSampFn ℓ X25519Pt w hw0) c_at) :=
    (Computational.Proofs.WordRAM.Compile.ReSamp.compOps_reSampC _ _ c_at).2 hOp
  have hReOpNone : CompOps (fun o => Tbl o = none) (reSampC (I := _root_.CryptoVerification.E2E.e2eBhAdapterIface S ℓ X25519Pt)
      (atomicSampFn ℓ X25519Pt w hw0) c_at) :=
    compOps_mono (fun o ho => by rcases o with _ | _ <;> [rfl; exact nomatch ho]) _ hReOp
  have ns1 : NoSamples (reSampC (I := _root_.CryptoVerification.E2E.e2eBhAdapterIface S ℓ X25519Pt)
      (atomicSampFn ℓ X25519Pt w hw0) c_at) := noSamples_reSampC _ c_at hNs
  have ns2 := noSamples_liftC_of_untabled I_r Emb Tbl (noStbl I_r) _ ns1 hReOpNone
  have ns3 := noSamples_inlR (withOpQ I_r Emb Tbl (noStbl I_r)) (adapterRest ℓ X25519Pt (BhG S ℓ)) _ ns2
  refine ⟨noSamples_compUnInl _ hUn ns3, fun sp sp0 hRest hOpEq hQEq => ?_⟩
  have h1 := astCompM_compUnInl sp _ hUn
  have h2 := astCompM_inlR (withOpQ I_r Emb Tbl (noStbl I_r)) (adapterRest ℓ X25519Pt (BhG S ℓ))
    (pullSpecInlOp (O₂ := _root_.ReductionDsl.atomicCurveCheckOps ℓ MP₀.sp.decT MP₀.sp.encT) sp)
    (liftC I_r Emb Tbl (noStbl I_r)
      (reSampC (I := _root_.CryptoVerification.E2E.e2eBhAdapterIface S ℓ X25519Pt)
        (atomicSampFn ℓ X25519Pt w hw0) c_at))
  have h3 := astCompM_liftC_of_untabled_noSamples I_r Emb Tbl (noStbl I_r)
    (pullSpecInlR (withOpQ I_r Emb Tbl (noStbl I_r)) (adapterRest ℓ X25519Pt (BhG S ℓ))
      (pullSpecInlOp (O₂ := _root_.ReductionDsl.atomicCurveCheckOps ℓ MP₀.sp.decT MP₀.sp.encT) sp))
    _ ns1 hReOpNone
  have h4 : astCompM (pullSpecWithOpQ I_r Emb Tbl (noStbl I_r)
      (pullSpecInlR (withOpQ I_r Emb Tbl (noStbl I_r)) (adapterRest ℓ X25519Pt (BhG S ℓ))
        (pullSpecInlOp (O₂ := _root_.ReductionDsl.atomicCurveCheckOps ℓ MP₀.sp.decT MP₀.sp.encT) sp)))
      (reSampC (I := _root_.CryptoVerification.E2E.e2eBhAdapterIface S ℓ X25519Pt) (atomicSampFn ℓ X25519Pt w hw0) c_at) =
      astCompM (sp0.reSamp (atomicSampFn ℓ X25519Pt w hw0))
        (reSampC (I := _root_.CryptoVerification.E2E.e2eBhAdapterIface S ℓ X25519Pt) (atomicSampFn ℓ X25519Pt w hw0) c_at) :=
    astCompM_congr_noSamples_ops (P := IsInlOp)
      (sp₁ := pullSpecWithOpQ I_r Emb Tbl (noStbl I_r)
        (pullSpecInlR (withOpQ I_r Emb Tbl (noStbl I_r)) (adapterRest ℓ X25519Pt (BhG S ℓ))
          (pullSpecInlOp (O₂ := _root_.ReductionDsl.atomicCurveCheckOps ℓ MP₀.sp.decT MP₀.sp.encT) sp)))
      (sp₂ := sp0.reSamp (atomicSampFn ℓ X25519Pt w hw0))
      (by rw [hRest]; rfl)
      (fun o ho => by rcases o with o₁ | _ <;> [exact (hOpEq o₁).symm; exact nomatch ho])
      (fun g => (hQEq g).symm) _ ns1 hReOp
  exact h1.trans (h2.trans (h3.trans (h4.trans (astCompM_reSampC sp0 (atomicSampFn ℓ X25519Pt w hw0) c_at))))

/-- Exact `O(1)`-elaboration transport of `NoSamples`, `tightCompLen`, `compOpW`, `compLitW`, and
`compNodes` across `pureAdapterRedOf` for an abstract atomic adapter `R_orig` via `AutoV3.PipelineTransport`. -/
private theorem pureAdapterRedOf_tight_eq (S : Setup) (ℓ : ℕ)
    (MP₀ : CryptoVerification.E2E.RAM.ModelPrimArgs ℓ X25519Pt) (w : ℕ) (hw0 : 0 < w)
    (R_orig : CostedReduction (atomicAdapterOps ℓ MP₀.sp.decT MP₀.sp.encT)
      (_root_.CryptoVerification.E2E.e2eBhAdapterIface S ℓ X25519Pt) (BhCliG S ℓ)
      (_root_.CryptoVerification.E2E.e2eBhAdapterCodec S ℓ X25519Pt) .unit .unit .bool .bool)
    (tagL' : (Computational.Proofs.ReductionDsl.OpQueryE2EBij.adapterIface ℓ X25519Pt (BhG S ℓ)
      MP₀ (e2eBhAdapterIfaceR S ℓ X25519Pt w hw0)).Tag → ℕ)
    (hTag : ∀ g, tagL' (.inl (.inr (.inr g))) = hop1E2ETagLen g)
    (nsI : NoSamples R_orig.init) (nsH : NoSamples R_orig.handle) (nsF : NoSamples R_orig.finish)
    (opI : CompOps IsInlOp R_orig.init) (opH : CompOps IsInlOp R_orig.handle)
    (opF : CompOps IsInlOp R_orig.finish) :
    let P_pure := withAdapterCodecSat w
      (Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst.pureAdapterRedOf S ℓ MP₀ w hw0 R_orig)
    (NoSamples P_pure.init ∧ NoSamples P_pure.handle ∧ NoSamples P_pure.finish) ∧
    (tightCompLen hop1OpLen tagL' P_pure.init =
      tightCompLen (Sum.elim hop1OpLen (fun _ => 0)) hop1E2ETagLen R_orig.init ∧
     tightCompLen hop1OpLen tagL' P_pure.handle =
      tightCompLen (Sum.elim hop1OpLen (fun _ => 0)) hop1E2ETagLen R_orig.handle ∧
     tightCompLen hop1OpLen tagL' P_pure.finish =
      tightCompLen (Sum.elim hop1OpLen (fun _ => 0)) hop1E2ETagLen R_orig.finish) ∧
    (compOpW hop1OpW P_pure.init = compOpW (Sum.elim hop1OpW (fun _ => 0)) R_orig.init ∧
     compOpW hop1OpW P_pure.handle = compOpW (Sum.elim hop1OpW (fun _ => 0)) R_orig.handle ∧
     compOpW hop1OpW P_pure.finish = compOpW (Sum.elim hop1OpW (fun _ => 0)) R_orig.finish) ∧
    (compLitW P_pure.init = compLitW R_orig.init ∧
     compLitW P_pure.handle = compLitW R_orig.handle ∧
     compLitW P_pure.finish = compLitW R_orig.finish) ∧
    (compNodes P_pure.init = compNodes R_orig.init ∧
     compNodes P_pure.handle = compNodes R_orig.handle ∧
     compNodes P_pure.finish = compNodes R_orig.finish) := by
  intro P_pure
  let I_r := e2eBhAdapterIfaceR S ℓ X25519Pt w hw0
  let Emb := modelE ℓ X25519Pt (BhG S ℓ)
  let Tbl := modelAdapterTbl (BhG S ℓ) MP₀
  let I_end := Computational.Proofs.ReductionDsl.OpQueryE2EBij.adapterIface ℓ X25519Pt (BhG S ℓ) MP₀ I_r
  let I_orig := _root_.CryptoVerification.E2E.e2eBhAdapterIface S ℓ X25519Pt
  have hPhase : ∀ {Γ : List (Ty (atomicSig ℓ X25519Pt))} {t : Ty (atomicSig ℓ X25519Pt)}
      (c_at : Comp (atomicAdapterOps ℓ MP₀.sp.decT MP₀.sp.encT) I_orig Γ t)
      (hNs : NoSamples c_at) (hOp : CompOps IsInlOp c_at)
      (hUn : CompOps IsInlOp (Comp.inlR (withOpQ I_r Emb Tbl (noStbl I_r))
        (adapterRest ℓ X25519Pt (BhG S ℓ))
        (liftC I_r Emb Tbl (noStbl I_r)
          (reSampC (I := I_orig) (atomicSampFn ℓ X25519Pt w hw0) c_at)))),
      let c_pure := compUnInl _ hUn
      NoSamples c_pure ∧
      tightCompLen hop1OpLen tagL' c_pure =
        tightCompLen (Sum.elim hop1OpLen (fun _ => 0)) hop1E2ETagLen c_at ∧
      compOpW hop1OpW c_pure = compOpW (Sum.elim hop1OpW (fun _ => 0)) c_at ∧
      compLitW c_pure = compLitW c_at ∧
      compNodes c_pure = compNodes c_at := by
    intro Γ t c_at hNs hOp hUn c_pure
    obtain ⟨ns, hM⟩ := purePhase_noSamples_and_astCompM S ℓ MP₀ w hw0 c_at hNs hOp hUn
    refine ⟨ns, ?_, ?_, ?_, ?_⟩
    · exact (astCompM_tightCompLenSpec I_end hop1OpLen tagL' c_pure).symm.trans
        ((hM (tightCompLenSpec I_end hop1OpLen tagL')
          (tightCompLenSpec I_orig (Sum.elim hop1OpLen (fun _ => 0)) hop1E2ETagLen)
          rfl (fun _ => rfl) (fun g => (hTag g).symm)).trans
          (astCompM_tightCompLenSpec I_orig (Sum.elim hop1OpLen (fun _ => 0)) hop1E2ETagLen c_at))
    · exact (astCompM_compOpWSpec I_end hop1OpW c_pure).symm.trans
        ((hM (compOpWSpec I_end hop1OpW)
          (compOpWSpec I_orig (Sum.elim hop1OpW (fun _ => 0)))
          rfl (fun _ => rfl) (fun _ => rfl)).trans
          (astCompM_compOpWSpec I_orig (Sum.elim hop1OpW (fun _ => 0)) c_at))
    · exact (astCompM_compLitWSpec I_end c_pure).symm.trans
        ((hM (compLitWSpec I_end) (compLitWSpec I_orig) rfl (fun _ => rfl) (fun _ => rfl)).trans
          (astCompM_compLitWSpec I_orig c_at))
    · exact (astCompM_compNodesSpec I_end c_pure).symm.trans
        ((hM (compNodesSpec I_end) (compNodesSpec I_orig) rfl (fun _ => rfl) (fun _ => rfl)).trans
          (astCompM_compNodesSpec I_orig c_at))
  obtain ⟨nsI', lI', wI', lwI', ndI'⟩ := hPhase R_orig.init nsI opI _
  obtain ⟨nsH', lH', wH', lwH', ndH'⟩ := hPhase R_orig.handle nsH opH _
  obtain ⟨nsF', lF', wF', lwF', ndF'⟩ := hPhase R_orig.finish nsF opF _
  exact ⟨⟨nsI', nsH', nsF'⟩, ⟨lI', lH', lF'⟩, ⟨wI', wH', wF'⟩, ⟨lwI', lwH', lwF'⟩, ⟨ndI', ndH', ndF'⟩⟩

/-- Direct pattern-matching `opLen` on `e2eAdapterOps` matching `Sum.elim hop1OpLen (fun _ => 0) ∘ ιAdapterOp`. -/
@[expose] def e2eOpL (ℓ : ℕ) : (e2eAdapterOps ℓ x25519DecT x25519EncT).Op → ℕ
  | .inl o => hop1OpLen (ιPureOp o)
  | .inr _ => 0

/-- Direct pattern-matching `opW` on `e2eAdapterOps` matching `Sum.elim hop1OpW (fun _ => 0) ∘ ιAdapterOp`. -/
@[expose] def e2eOpW (ℓ : ℕ) : (e2eAdapterOps ℓ x25519DecT x25519EncT).Op → ℕ
  | .inl o => hop1OpW (ιPureOp o)
  | .inr _ => 0

/-- `hop1E2ETagLen` pulled back along `(adapterIfaceHom S ℓ X25519Pt).fTag`. -/
abbrev e2eTagL (S : Setup) (ℓ : ℕ) : CryptoVerification.E2E.Costed.E2EAdapterTag → ℕ :=
  hop1E2ETagLen ∘ (adapterIfaceHom S ℓ X25519Pt).fTag

private theorem mapComp_e2e_tight_eq (S : Setup) (ℓ : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    {t : Ty (e2eSig ℓ)}
    (c : Comp (e2eAdapterOps ℓ x25519DecT x25519EncT)
      (e2eAdapterIface S ℓ BHDRCtlQuery.startDR) Γ t) :
    tightCompLen (Sum.elim hop1OpLen (fun _ => 0)) hop1E2ETagLen
      (mapComp (adapterOpsHom ℓ x25519DecT x25519EncT) (adapterIfaceHom S ℓ X25519Pt) c) =
      tightCompLen (e2eOpL ℓ) (e2eTagL S ℓ) c ∧
    compOpW (Sum.elim hop1OpW (fun _ => 0))
      (mapComp (adapterOpsHom ℓ x25519DecT x25519EncT) (adapterIfaceHom S ℓ X25519Pt) c) =
      compOpW (e2eOpW ℓ) c ∧
    compLitW (mapComp (adapterOpsHom ℓ x25519DecT x25519EncT) (adapterIfaceHom S ℓ X25519Pt) c) =
      compLitW c ∧
    compNodes (mapComp (adapterOpsHom ℓ x25519DecT x25519EncT) (adapterIfaceHom S ℓ X25519Pt) c) =
      compNodes c := by
  let H := adapterOpsHom ℓ x25519DecT x25519EncT
  let HI := adapterIfaceHom S ℓ X25519Pt
  let I₁ := e2eAdapterIface S ℓ BHDRCtlQuery.startDR
  let I₂ := _root_.CryptoVerification.E2E.e2eBhAdapterIface S ℓ X25519Pt
  have hOpL : (fun o => Sum.elim hop1OpLen (fun _ => 0) (H.fOp o)) = e2eOpL ℓ := by
    funext o; cases o <;> rfl
  have hOpW : (fun o => Sum.elim hop1OpW (fun _ => 0) (H.fOp o)) = e2eOpW ℓ := by
    funext o; cases o <;> rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (astCompM_tightCompLenSpec (O := atomicAdapterOps ℓ x25519DecT x25519EncT)
        I₂ (Sum.elim hop1OpLen (fun _ => 0)) hop1E2ETagLen _).symm.trans
      ((astCompM_mapComp H HI (tightCompLenSpec (O := atomicAdapterOps ℓ x25519DecT x25519EncT)
          I₂ (Sum.elim hop1OpLen (fun _ => 0)) hop1E2ETagLen) c).trans
        ((congrArg (fun f => astCompM { tightCompLenSpec I₁ (e2eOpL ℓ) (e2eTagL S ℓ) with cOp := f } c) hOpL).trans
          (astCompM_tightCompLenSpec I₁ (e2eOpL ℓ) (e2eTagL S ℓ) c)))
  · exact (astCompM_compOpWSpec (O := atomicAdapterOps ℓ x25519DecT x25519EncT)
        I₂ (Sum.elim hop1OpW (fun _ => 0)) _).symm.trans
      ((astCompM_mapComp H HI (compOpWSpec (O := atomicAdapterOps ℓ x25519DecT x25519EncT)
          I₂ (Sum.elim hop1OpW (fun _ => 0))) c).trans
        ((congrArg (fun f => astCompM { compOpWSpec I₁ (e2eOpW ℓ) with cOp := f } c) hOpW).trans
          (astCompM_compOpWSpec I₁ (e2eOpW ℓ) c)))
  · exact (astCompM_compLitWSpec I₂ _).symm.trans
      ((astCompM_mapComp H HI (compLitWSpec I₂) c).trans (astCompM_compLitWSpec I₁ c))
  · exact (astCompM_compNodesSpec I₂ _).symm.trans
      ((astCompM_mapComp H HI (compNodesSpec I₂) c).trans (astCompM_compNodesSpec I₁ c))

private theorem adapterChain_tight_eq (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w)
    (R_prog : Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.CliToModelAdapterProgHonest
      S ℓ x25519DecT x25519EncT)
    (hNs :
      let R_at := Computational.Proofs.E2E.Dsl.AtomicLiftDefs.mapCostedReduction
        (adapterOpsHom ℓ x25519DecT x25519EncT) (adapterIfaceHom S ℓ X25519Pt)
        (Computational.Proofs.E2E.Dsl.AtomicLiftDefs.adapterCodecHom S ℓ X25519Pt) R_prog
      NoSamples R_at.init ∧ NoSamples R_at.handle ∧ NoSamples R_at.finish)
    (hOp :
      let R_at := Computational.Proofs.E2E.Dsl.AtomicLiftDefs.mapCostedReduction
        (adapterOpsHom ℓ x25519DecT x25519EncT) (adapterIfaceHom S ℓ X25519Pt)
        (Computational.Proofs.E2E.Dsl.AtomicLiftDefs.adapterCodecHom S ℓ X25519Pt) R_prog
      CompOps IsInlOp R_at.init ∧ CompOps IsInlOp R_at.handle ∧ CompOps IsInlOp R_at.finish) :
    let R_at := Computational.Proofs.E2E.Dsl.AtomicLiftDefs.mapCostedReduction
      (adapterOpsHom ℓ x25519DecT x25519EncT) (adapterIfaceHom S ℓ X25519Pt)
      (Computational.Proofs.E2E.Dsl.AtomicLiftDefs.adapterCodecHom S ℓ X25519Pt) R_prog
    let P_sat := withAdapterCodecSat w (pureAdapterRedOf S ℓ (adapterBaseMP ℓ) w hw0 R_at)
    (NoSamples P_sat.init ∧ NoSamples P_sat.handle ∧ NoSamples P_sat.finish) ∧
    (tightCompLen hop1OpLen hop1TagLen P_sat.init = tightCompLen (e2eOpL ℓ) (e2eTagL S ℓ) R_prog.init ∧
     tightCompLen hop1OpLen hop1TagLen P_sat.handle = tightCompLen (e2eOpL ℓ) (e2eTagL S ℓ) R_prog.handle ∧
     tightCompLen hop1OpLen hop1TagLen P_sat.finish = tightCompLen (e2eOpL ℓ) (e2eTagL S ℓ) R_prog.finish) ∧
    (compOpW hop1OpW P_sat.init = compOpW (e2eOpW ℓ) R_prog.init ∧
     compOpW hop1OpW P_sat.handle = compOpW (e2eOpW ℓ) R_prog.handle ∧
     compOpW hop1OpW P_sat.finish = compOpW (e2eOpW ℓ) R_prog.finish) ∧
    (compLitW P_sat.init = compLitW R_prog.init ∧
     compLitW P_sat.handle = compLitW R_prog.handle ∧
     compLitW P_sat.finish = compLitW R_prog.finish) ∧
    (compNodes P_sat.init = compNodes R_prog.init ∧
     compNodes P_sat.handle = compNodes R_prog.handle ∧
     compNodes P_sat.finish = compNodes R_prog.finish) := by
  intro R_at P_sat
  obtain ⟨nsI, nsH, nsF⟩ := hNs
  obtain ⟨opI, opH, opF⟩ := hOp
  obtain ⟨⟨nsI', nsH', nsF'⟩, ⟨lI', lH', lF'⟩, ⟨wI', wH', wF'⟩, ⟨lwI', lwH', lwF'⟩, ⟨ndI', ndH', ndF'⟩⟩ :=
    pureAdapterRedOf_tight_eq S ℓ (adapterBaseMP ℓ) w hw0 R_at hop1TagLen (fun _ => rfl)
      nsI nsH nsF opI opH opF
  have hAtI : R_at.init = mapComp (adapterOpsHom ℓ x25519DecT x25519EncT)
      (adapterIfaceHom S ℓ X25519Pt) R_prog.init := rfl
  have hAtH : R_at.handle = mapComp (adapterOpsHom ℓ x25519DecT x25519EncT)
      (adapterIfaceHom S ℓ X25519Pt) R_prog.handle := by
    dsimp only [R_at, Computational.Proofs.E2E.Dsl.AtomicLiftDefs.mapCostedReduction]
    exact castCompCtx_eq_self _ _ _
  have hAtF : R_at.finish = mapComp (adapterOpsHom ℓ x25519DecT x25519EncT)
      (adapterIfaceHom S ℓ X25519Pt) R_prog.finish := rfl
  obtain ⟨mlI, mwI, mlwI, mndI⟩ := mapComp_e2e_tight_eq S ℓ R_prog.init
  obtain ⟨mlH, mwH, mlwH, mndH⟩ := mapComp_e2e_tight_eq S ℓ R_prog.handle
  obtain ⟨mlF, mwF, mlwF, mndF⟩ := mapComp_e2e_tight_eq S ℓ R_prog.finish
  exact ⟨⟨nsI', nsH', nsF'⟩,
    ⟨lI'.trans ((congrArg (tightCompLen (Sum.elim hop1OpLen (fun _ => 0)) hop1E2ETagLen) hAtI).trans mlI),
     lH'.trans ((congrArg (tightCompLen (Sum.elim hop1OpLen (fun _ => 0)) hop1E2ETagLen) hAtH).trans mlH),
     lF'.trans ((congrArg (tightCompLen (Sum.elim hop1OpLen (fun _ => 0)) hop1E2ETagLen) hAtF).trans mlF)⟩,
    ⟨wI'.trans ((congrArg (compOpW (Sum.elim hop1OpW (fun _ => 0))) hAtI).trans mwI),
     wH'.trans ((congrArg (compOpW (Sum.elim hop1OpW (fun _ => 0))) hAtH).trans mwH),
     wF'.trans ((congrArg (compOpW (Sum.elim hop1OpW (fun _ => 0))) hAtF).trans mwF)⟩,
    ⟨lwI'.trans ((congrArg compLitW hAtI).trans mlwI),
     lwH'.trans ((congrArg compLitW hAtH).trans mlwH),
     lwF'.trans ((congrArg compLitW hAtF).trans mlwF)⟩,
    ⟨ndI'.trans ((congrArg compNodes hAtI).trans mndI),
     ndH'.trans ((congrArg compNodes hAtH).trans mndH),
     ndF'.trans ((congrArg compNodes hAtF).trans mndF)⟩⟩

/-- Exact transport of `NoSamples`, `tightCompLen`, `compOpW`, `compLitW`, and `compNodes` from
`cliAdapterHop1Prog` to `cliAdapterHop1PureSat`. -/
theorem cliAdapterHop1PureSat_tight_eq (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w : ℕ)
    (hw0 : 0 < w) :
    let P_sat := cliAdapterHop1PureSat S ℓ b qStart w hw0
    let R_prog := cliAdapterHop1Prog S ℓ b qStart x25519DecT x25519EncT
    (NoSamples P_sat.init ∧ NoSamples P_sat.handle ∧ NoSamples P_sat.finish) ∧
    (tightCompLen hop1OpLen hop1TagLen P_sat.init = tightCompLen (e2eOpL ℓ) (e2eTagL S ℓ) R_prog.init ∧
     tightCompLen hop1OpLen hop1TagLen P_sat.handle = tightCompLen (e2eOpL ℓ) (e2eTagL S ℓ) R_prog.handle ∧
     tightCompLen hop1OpLen hop1TagLen P_sat.finish = tightCompLen (e2eOpL ℓ) (e2eTagL S ℓ) R_prog.finish) ∧
    (compOpW hop1OpW P_sat.init = compOpW (e2eOpW ℓ) R_prog.init ∧
     compOpW hop1OpW P_sat.handle = compOpW (e2eOpW ℓ) R_prog.handle ∧
     compOpW hop1OpW P_sat.finish = compOpW (e2eOpW ℓ) R_prog.finish) ∧
    (compLitW P_sat.init = compLitW R_prog.init ∧
     compLitW P_sat.handle = compLitW R_prog.handle ∧
     compLitW P_sat.finish = compLitW R_prog.finish) ∧
    (compNodes P_sat.init = compNodes R_prog.init ∧
     compNodes P_sat.handle = compNodes R_prog.handle ∧
     compNodes P_sat.finish = compNodes R_prog.finish) :=
  adapterChain_tight_eq S ℓ w hw0
    (cliAdapterHop1Prog S ℓ b qStart x25519DecT x25519EncT)
    (noSamples_cliAdapterHop1Atomic S ℓ b qStart)
    (redOps_isInl_cliAdapterHop1Atomic S ℓ b qStart)

end TightCompLenAndGenW

/-! ## §4. Concrete `cliAdapterHop1Prog` Static Evaluation & `R.descBits ≤ 2 ^ 26` Closure -/

section ConcreteEvalAndDescBits

private theorem e2eTagL_bounds (S : Setup) (ℓ : ℕ) :
    e2eTagL S ℓ .ki = 10800 ∧
    e2eTagL S ℓ .ctl = 862 ∧
    e2eTagL S ℓ .tr = 393 ∧
    e2eTagL S ℓ .ch = 433 ∧
    e2eTagL S ℓ .dl ≤ 594 ∧
    e2eTagL S ℓ .ij ≤ 594 ∧
    e2eTagL S ℓ .cr = 196 := by
  have hki : (adapterIfaceHom S ℓ X25519Pt).fTag .ki = .ki := by
    have h := (adapterIfaceHom S ℓ X25519Pt).qCod_eq .ki
    cases hg : (adapterIfaceHom S ℓ X25519Pt).fTag .ki <;> rw [hg] at h
    all_goals simp [Computational.Proofs.E2E.Dsl.AtomicLiftDefs.mapTy] at h
  have hctl : (adapterIfaceHom S ℓ X25519Pt).fTag .ctl = .ctl := by
    have h := (adapterIfaceHom S ℓ X25519Pt).qCod_eq .ctl
    cases hg : (adapterIfaceHom S ℓ X25519Pt).fTag .ctl <;> rw [hg] at h
    all_goals simp [Computational.Proofs.E2E.Dsl.AtomicLiftDefs.mapTy] at h
  have htr : (adapterIfaceHom S ℓ X25519Pt).fTag .tr = .tr := by
    have hc := (adapterIfaceHom S ℓ X25519Pt).qCod_eq .tr
    have hd := (adapterIfaceHom S ℓ X25519Pt).qDom_eq .tr
    cases hg : (adapterIfaceHom S ℓ X25519Pt).fTag .tr <;> rw [hg] at hc hd
    case ch => simp [Computational.Proofs.E2E.Dsl.AtomicLiftDefs.mapTy] at hd
    all_goals simp [Computational.Proofs.E2E.Dsl.AtomicLiftDefs.mapTy,
      Computational.Proofs.E2E.Dsl.AtomicLiftDefs.ιSort] at hc
  have hch : (adapterIfaceHom S ℓ X25519Pt).fTag .ch = .ch := by
    have hc := (adapterIfaceHom S ℓ X25519Pt).qCod_eq .ch
    have hd := (adapterIfaceHom S ℓ X25519Pt).qDom_eq .ch
    cases hg : (adapterIfaceHom S ℓ X25519Pt).fTag .ch <;> rw [hg] at hc hd
    case tr => simp [Computational.Proofs.E2E.Dsl.AtomicLiftDefs.mapTy] at hd
    all_goals simp [Computational.Proofs.E2E.Dsl.AtomicLiftDefs.mapTy,
      Computational.Proofs.E2E.Dsl.AtomicLiftDefs.ιSort] at hc
  have hdl : e2eTagL S ℓ .dl ≤ 594 := by
    have hc := (adapterIfaceHom S ℓ X25519Pt).qCod_eq .dl
    dsimp only [e2eTagL, Function.comp_apply]
    cases hg : (adapterIfaceHom S ℓ X25519Pt).fTag .dl <;> rw [hg] at hc
    case dl => decide
    case ij => decide
    all_goals simp [Computational.Proofs.E2E.Dsl.AtomicLiftDefs.mapTy] at hc
  have hij : e2eTagL S ℓ .ij ≤ 594 := by
    have hc := (adapterIfaceHom S ℓ X25519Pt).qCod_eq .ij
    dsimp only [e2eTagL, Function.comp_apply]
    cases hg : (adapterIfaceHom S ℓ X25519Pt).fTag .ij <;> rw [hg] at hc
    case dl => decide
    case ij => decide
    all_goals simp [Computational.Proofs.E2E.Dsl.AtomicLiftDefs.mapTy] at hc
  have hcr : (adapterIfaceHom S ℓ X25519Pt).fTag .cr = .cr := by
    have h := (adapterIfaceHom S ℓ X25519Pt).qCod_eq .cr
    cases hg : (adapterIfaceHom S ℓ X25519Pt).fTag .cr <;> rw [hg] at h
    all_goals simp [Computational.Proofs.E2E.Dsl.AtomicLiftDefs.mapTy,
      Computational.Proofs.E2E.Dsl.AtomicLiftDefs.ιSort] at h
  exact ⟨by simp [e2eTagL, hki, hop1E2ETagLen], by simp [e2eTagL, hctl, hop1E2ETagLen],
    by simp [e2eTagL, htr, hop1E2ETagLen], by simp [e2eTagL, hch, hop1E2ETagLen],
    hdl, hij, by simp [e2eTagL, hcr, hop1E2ETagLen]⟩

private theorem hop1_sidEqExpr_tight (S : Setup) (ℓ : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (s₁ s₂ : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (CryptoVerification.E2E.Costed.sidT S)) :
    tightExprLen (e2eOpL ℓ) (sidEqExpr s₁ s₂) ≤
      tightExprLen (e2eOpL ℓ) s₁ + tightExprLen (e2eOpL ℓ) s₂ + 2000 ∧
    exprOpW (e2eOpW ℓ) (sidEqExpr s₁ s₂) ≤
      exprOpW (e2eOpW ℓ) s₁ + exprOpW (e2eOpW ℓ) s₂ + 200 ∧
    exprLitW (sidEqExpr s₁ s₂) ≤ exprLitW s₁ + exprLitW s₂ := by
  simp only [sidEqExpr, adapterPureOp, tightExprLen, exprOpW, exprLitW, e2eOpL, e2eOpW,
    ιPureOp, hop1OpLen, hop1OpW, Expr.v0, Expr.v1, Expr.v2, Expr.v3]
  exact ⟨by omega, by omega, by omega⟩

private theorem hop1_initRegIdExpr_tight (S : Setup) (ℓ : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (s : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (CryptoVerification.E2E.Costed.sidT S)) :
    tightExprLen (e2eOpL ℓ) (initRegIdExpr s) ≤ tightExprLen (e2eOpL ℓ) s + 300 ∧
    exprOpW (e2eOpW ℓ) (initRegIdExpr s) ≤ exprOpW (e2eOpW ℓ) s + 1600 ∧
    exprLitW (initRegIdExpr s) = exprLitW s := by
  simp only [initRegIdExpr, adapterPureOp, tightExprLen, exprOpW, exprLitW, e2eOpL, e2eOpW,
    ιPureOp, hop1OpLen, hop1OpW, Expr.v0]
  exact ⟨by omega, by omega, by omega⟩

private theorem hop1_stepBaseMirror_tight (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    {Γ : List (Ty (e2eSig ℓ))}
    (drv : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (drvMirrorTy S ℓ))
    (kq : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (CryptoVerification.E2E.Costed.keyIndQT S))
    (kr : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ CryptoVerification.E2E.Costed.keyIndRT) :
    tightExprLen (e2eOpL ℓ) (stepBaseMirrorHop1Expr S b drv kq kr) ≤
      tightExprLen (e2eOpL ℓ) drv + tightExprLen (e2eOpL ℓ) kq +
        tightExprLen (e2eOpL ℓ) kr + 3700 ∧
    exprOpW (e2eOpW ℓ) (stepBaseMirrorHop1Expr S b drv kq kr) =
      exprOpW (e2eOpW ℓ) drv + exprOpW (e2eOpW ℓ) kq + exprOpW (e2eOpW ℓ) kr ∧
    exprLitW (stepBaseMirrorHop1Expr S b drv kq kr) ≤
      exprLitW drv + exprLitW kq + exprLitW kr +
        2 * bits (M_id_on S b) + 2 * bits (M_spk_on S b) + 2 * bits (M_opk_on S b) +
        4 * bits (M_send_on S b) + 20 := by
  simp only [stepBaseMirrorHop1Expr, tightExprLen, exprOpW, exprLitW,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]
  exact ⟨by omega, by omega, by omega⟩

private theorem hop1_guardPromote_tight (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    {Γ₀ : List (Ty (e2eSig ℓ))}
    (drv : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ₀ (drvMirrorTy S ℓ))
    (sid : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ₀ (CryptoVerification.E2E.Costed.sidT S)) :
    tightExprLen (e2eOpL ℓ) (guardPromoteHop1Expr S b drv sid) ≤
      tightExprLen (e2eOpL ℓ) drv + tightExprLen (e2eOpL ℓ) sid + 5500 ∧
    exprOpW (e2eOpW ℓ) (guardPromoteHop1Expr S b drv sid) ≤
      exprOpW (e2eOpW ℓ) drv + exprOpW (e2eOpW ℓ) sid + 3700 ∧
    exprLitW (guardPromoteHop1Expr S b drv sid) ≤
      exprLitW drv + exprLitW sid +
        2 * bits (M_id_on S b) + 2 * bits (M_spk_on S b) + 2 * bits (M_opk_on S b) +
        2 * bits (M_send_on S b) + 20 := by
  have hS0 := hop1_sidEqExpr_tight S ℓ (Γ := .prod (CryptoVerification.E2E.Costed.sidT S)
    (.prod CryptoVerification.E2E.Costed.bundleT CryptoVerification.E2E.Costed.hdrT) ::
    .prod (drvMirrorTy S ℓ) (CryptoVerification.E2E.Costed.sidT S) :: Γ₀) (.fst .v0) (.snd .v1)
  have hR0 := hop1_initRegIdExpr_tight S ℓ (Γ := .prod
    (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
      (CryptoVerification.E2E.Costed.FinT S.N_recv))
    (.prod (CryptoVerification.E2E.Costed.PB 32) (CryptoVerification.E2E.Costed.PB 1568)) ::
    .prod (CryptoVerification.E2E.Costed.sidT S)
      (.prod CryptoVerification.E2E.Costed.bundleT CryptoVerification.E2E.Costed.hdrT) ::
    .prod (drvMirrorTy S ℓ) (CryptoVerification.E2E.Costed.sidT S) :: Γ₀) (.snd .v2)
  simp only [guardPromoteHop1Expr, opkOkPredExpr, adapterPureOp, tightExprLen, exprOpW, exprLitW,
    e2eOpL, e2eOpW, ιPureOp, hop1OpLen, hop1OpW,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3] at hS0 hR0 ⊢
  exact ⟨by omega, by omega, by omega⟩

/-- Concrete tight static bounds on `cliAdapterHop1Prog.{init, handle, finish}` under
`SetupFits32 S` and `qStart < 2 ^ 192`. -/
theorem cliAdapterHop1Prog_tight_bounds {S : Setup} (hS : SetupFits32 S) (ℓ : ℕ)
    (b : QueryBudget) {qStart : ℕ} (hq192 : qStart < 2 ^ 192) :
    let R_prog := cliAdapterHop1Prog S ℓ b qStart x25519DecT x25519EncT
    tightCompLen (e2eOpL ℓ) (e2eTagL S ℓ) R_prog.init ≤ 300 ∧
    tightCompLen (e2eOpL ℓ) (e2eTagL S ℓ) R_prog.handle ≤ 76000 ∧
    tightCompLen (e2eOpL ℓ) (e2eTagL S ℓ) R_prog.finish ≤ 50 ∧
    compOpW (e2eOpW ℓ) R_prog.init + compOpW (e2eOpW ℓ) R_prog.handle +
      compOpW (e2eOpW ℓ) R_prog.finish ≤ 26000 ∧
    compLitW R_prog.init + compLitW R_prog.handle + compLitW R_prog.finish ≤ 5000 := by
  intro R_prog
  obtain ⟨htKi, htCtl, htTr, htCh, htDl, htIj, htCr⟩ := e2eTagL_bounds S ℓ
  obtain ⟨hId, hRecv, hOpk, _, hSOpk, hSNo⟩ := hS
  have hSpkTot : S.N_spk_tot ≤ 2 ^ 64 := by
    unfold Setup.N_spk_tot; exact le_trans (Nat.mul_le_mul hId hRecv) (by norm_num)
  have hOpkTot : S.N_opk_tot ≤ 2 ^ 96 := by
    unfold Setup.N_opk_tot; exact le_trans (Nat.mul_le_mul hSpkTot hOpk) (by norm_num)
  have hSendTot : S.N_send_tot ≤ 2 ^ 65 := by
    unfold Setup.N_send_tot Setup.N_send_opk_tot Setup.N_send_no_opk_tot
    rw [← Nat.mul_add]
    exact le_trans (Nat.mul_le_mul hId (Nat.add_le_add hSOpk hSNo)) (by norm_num)
  have hb32 : bits (2 ^ 32) = 33 := by rw [bits, Nat.log_pow (by decide : 1 < 2)]
  have hb64 : bits (2 ^ 64) = 65 := by rw [bits, Nat.log_pow (by decide : 1 < 2)]
  have hb96 : bits (2 ^ 96) = 97 := by rw [bits, Nat.log_pow (by decide : 1 < 2)]
  have hb65 : bits (2 ^ 65) = 66 := by rw [bits, Nat.log_pow (by decide : 1 < 2)]
  have hbId : bits (M_id_on S b) ≤ 33 :=
    (Computational.Proofs.ReductionDsl.SizeBudgetBridge.bits_mono
      (le_trans (Nat.min_le_right _ _) hId)).trans (by omega)
  have hbSpk : bits (M_spk_on S b) ≤ 65 :=
    (Computational.Proofs.ReductionDsl.SizeBudgetBridge.bits_mono
      (le_trans (Nat.min_le_right _ _) hSpkTot)).trans (by omega)
  have hbOpk : bits (M_opk_on S b) ≤ 97 :=
    (Computational.Proofs.ReductionDsl.SizeBudgetBridge.bits_mono
      (le_trans (Nat.min_le_right _ _) hOpkTot)).trans (by omega)
  have hbSend : bits (M_send_on S b) ≤ 66 :=
    (Computational.Proofs.ReductionDsl.SizeBudgetBridge.bits_mono
      (le_trans (Nat.min_le_right _ _) hSendTot)).trans (by omega)
  have hbq : bits qStart ≤ 192 := by
    by_cases h0 : qStart = 0
    · subst h0; decide
    · unfold bits
      have hlt : Nat.log 2 qStart < 192 := (Nat.log_lt_iff_lt_pow (by decide) h0).mpr hq192
      omega
  have hb0 : bits 0 = 1 := by decide
  have hbCap : bits stdinCapBytes = 21 := by
    unfold stdinCapBytes bits
    rw [show (1 <<< 20 : ℕ) = 2 ^ 20 by norm_num, Nat.log_pow (by decide : 1 < 2)]
  have hKiCtl :
      tightCompLen (e2eOpL ℓ) (e2eTagL S ℓ) (cliAdapterKiOrCtlArmHop1 S ℓ b x25519DecT x25519EncT) ≤ 33500 ∧
      compOpW (e2eOpW ℓ) (cliAdapterKiOrCtlArmHop1 S ℓ b x25519DecT x25519EncT) ≤ 4200 ∧
      compLitW (cliAdapterKiOrCtlArmHop1 S ℓ b x25519DecT x25519EncT) ≤ 1600 := by
    have hm := hop1_stepBaseMirror_tight S ℓ b
      (Γ := [CryptoVerification.E2E.Costed.keyIndRT, CryptoVerification.E2E.Costed.keyIndQT S,
        .sum (CryptoVerification.E2E.Costed.keyIndQT S) (CryptoVerification.E2E.Costed.sidT S),
        cliAdapterStateTy S ℓ,
        (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterCodec S ℓ).Q])
      (.snd (.snd .v3)) .v1 .v0
    have hg := hop1_guardPromote_tight S ℓ b
      (Γ₀ := [.nat, .opt .nat, CryptoVerification.E2E.Costed.sidT S,
        .sum (CryptoVerification.E2E.Costed.keyIndQT S) (CryptoVerification.E2E.Costed.sidT S),
        cliAdapterStateTy S ℓ,
        (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterCodec S ℓ).Q])
      (.snd (.snd .v4)) .v2
    simp only [cliAdapterKiOrCtlArmHop1, isRoQueryExpr, cliQuery,
      Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterIface,
      e2eAdapterIface, tightCompLen, tightExprLen, compOpW, exprOpW, compLitW, exprLitW,
      htKi, htCtl, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5] at hm hg ⊢
    exact ⟨by omega, by omega, by omega⟩
  have hTr :
      tightCompLen (e2eOpL ℓ) (e2eTagL S ℓ) (cliAdapterTrArm S ℓ x25519DecT x25519EncT) ≤ 2860 ∧
      compOpW (e2eOpW ℓ) (cliAdapterTrArm S ℓ x25519DecT x25519EncT) ≤ 1158 ∧
      compLitW (cliAdapterTrArm S ℓ x25519DecT x25519EncT) ≤ 100 := by
    simp only [cliAdapterTrArm, cliQuery,
      Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterIface,
      e2eAdapterIface, adapterNoneSmRespExpr, adapterPureOp, tightCompLen, tightExprLen,
      compOpW, exprOpW, compLitW, exprLitW, e2eOpL, e2eOpW,
      ιPureOp, hop1OpLen, hop1OpW, htTr,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5]
    exact ⟨by omega, by omega, by omega⟩
  have hCh :
      tightCompLen (e2eOpL ℓ) (e2eTagL S ℓ) (cliAdapterChArm S ℓ x25519DecT x25519EncT) ≤ 2960 ∧
      compOpW (e2eOpW ℓ) (cliAdapterChArm S ℓ x25519DecT x25519EncT) ≤ 1158 ∧
      compLitW (cliAdapterChArm S ℓ x25519DecT x25519EncT) ≤ 100 := by
    simp only [cliAdapterChArm, cliQuery,
      Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterIface,
      e2eAdapterIface, adapterNoneSmRespExpr, adapterPureOp, tightCompLen, tightExprLen,
      compOpW, exprOpW, compLitW, exprLitW, e2eOpL, e2eOpW,
      ιPureOp, hop1OpLen, hop1OpW, htCh,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v5, Expr.v6]
    exact ⟨by omega, by omega, by omega⟩
  have hDl :
      tightCompLen (e2eOpL ℓ) (e2eTagL S ℓ) (cliAdapterDlArm S ℓ x25519DecT x25519EncT) ≤ 9500 ∧
      compOpW (e2eOpW ℓ) (cliAdapterDlArm S ℓ x25519DecT x25519EncT) ≤ 7500 ∧
      compLitW (cliAdapterDlArm S ℓ x25519DecT x25519EncT) ≤ 400 := by
    simp only [cliAdapterDlArm, cliBobUpdateStateExpr, cliAliceUpdateStateExpr, isEmptyBytesExpr,
      cliQuery, Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterIface,
      e2eAdapterIface, adapterNoneSmRespExpr, adapterPureOp, tightCompLen, tightExprLen,
      compOpW, exprOpW, compLitW, exprLitW, e2eOpL, e2eOpW,
      ιPureOp, hop1OpLen, hop1OpW, hb0,
      Expr.v0, Expr.v1, Expr.v3, Expr.v4, Expr.v5, Expr.v6]
    exact ⟨by omega, by omega, by omega⟩
  have hIj :
      tightCompLen (e2eOpL ℓ) (e2eTagL S ℓ) (cliAdapterIjArm S ℓ x25519DecT x25519EncT) ≤ 19500 ∧
      compOpW (e2eOpW ℓ) (cliAdapterIjArm S ℓ x25519DecT x25519EncT) ≤ 8500 ∧
      compLitW (cliAdapterIjArm S ℓ x25519DecT x25519EncT) ≤ 1200 := by
    simp only [cliAdapterIjArm, cliAliceUpdateStateExpr, isEmptyBytesExpr, capOkBytesExpr,
      cliQuery, Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterIface,
      e2eAdapterIface, adapterNoneSmRespExpr, adapterPureOp, tightCompLen, tightExprLen,
      compOpW, exprOpW, compLitW, exprLitW, e2eOpL, e2eOpW,
      ιPureOp, hop1OpLen, hop1OpW, hb0, hbCap,
      Expr.v0, Expr.v1, Expr.v2, Expr.v4, Expr.v5, Expr.v6]
    exact ⟨by omega, by omega, by omega⟩
  have hCr :
      tightCompLen (e2eOpL ℓ) (e2eTagL S ℓ) (adapterCrArm S ℓ BHDRCtlQuery.startDR (bhCtlUnStart (S := S))
        x25519DecT x25519EncT (drvMirrorTy S ℓ)) ≤ 5500 ∧
      compOpW (e2eOpW ℓ) (adapterCrArm S ℓ BHDRCtlQuery.startDR (bhCtlUnStart (S := S))
        x25519DecT x25519EncT (drvMirrorTy S ℓ)) = 0 ∧
      compLitW (adapterCrArm S ℓ BHDRCtlQuery.startDR (bhCtlUnStart (S := S))
        x25519DecT x25519EncT (drvMirrorTy S ℓ)) = 0 := by
    simp only [adapterCrArm, adapterNoneSmRespExpr, adapterPureOp, tightCompLen, tightExprLen,
      compOpW, exprOpW, compLitW, exprLitW, e2eOpL, e2eOpW, ιPureOp, hop1OpLen, hop1OpW, htCr,
      Expr.v0, Expr.v1, Expr.v2, Expr.v4, Expr.v5]
    exact ⟨by omega, trivial, trivial⟩
  have hSm :
      tightCompLen (e2eOpL ℓ) (e2eTagL S ℓ) (cliAdapterSmDispatch S ℓ x25519DecT x25519EncT) ≤ 41500 ∧
      compOpW (e2eOpW ℓ) (cliAdapterSmDispatch S ℓ x25519DecT x25519EncT) ≤ 19500 ∧
      compLitW (cliAdapterSmDispatch S ℓ x25519DecT x25519EncT) ≤ 2000 := by
    dsimp only [cliAdapterSmDispatch, tightCompLen, tightExprLen, compOpW, exprOpW,
      compLitW, exprLitW, Expr.v0]
    exact ⟨by omega, by omega, by omega⟩
  dsimp only [R_prog, cliAdapterHop1Prog, cliToModelAdapterProg, cliAdapterHop1Handle,
    adapterNoneSmRespExpr, tightCompLen, tightExprLen, compOpW, exprOpW, compLitW, exprLitW,
    Expr.v0, Expr.v1]
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

end ConcreteEvalAndDescBits

end Computational.Proofs.WordRAM.Form1.Cli.CliHop1TightDesc
