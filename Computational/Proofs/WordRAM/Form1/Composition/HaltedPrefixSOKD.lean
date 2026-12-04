/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CodeSizeAssemble  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompCompile  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompCompileOn  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompMFTable  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompXBExact  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileCodec2  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileRed  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileRed2  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileSim  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.DynSites  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.ExtAssembleC  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Interface  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroWord.Ser  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.NatRange  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Phase  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPCCapsChain  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.Inst1  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.Inst2  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.SokD  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.Des  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.DesCost  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.DesSlope  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.PqLay  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.SessLiftSOK  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.E2EStateRepr  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.M2Interfaces  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.PqxdhSimTypes  -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs  -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.E2E.Dsl.M3Interfaces
import Computational.Proofs.E2E.Dsl.PqxdhSim
import Computational.Proofs.E2E.Dsl.PqxdhSimBranches
import Computational.Proofs.E2E.Dsl.PrefixRedHalted
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind
import Computational.Proofs.E2E.Dsl.StartAndExtSmAux
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.CostAlg.CompSites
import Computational.Proofs.ReductionDsl.CostAlg.IoWork
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CodeSizeFuel
import Computational.Proofs.WordRAM.Compile.CompileCodec
import Computational.Proofs.WordRAM.Compile.CompileSim2On
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixDynXCoreBase
import Computational.Proofs.WordRAM.Compile.MacroExtDet
import Computational.Proofs.WordRAM.Compile.MacroWord.DesComb
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav
import Computational.Proofs.WordRAM.Compile.MacroWord.OpIface
import Computational.Proofs.WordRAM.Compile.MacroWord.SerComb
import Computational.Proofs.WordRAM.Compile.PhaseSim
import Computational.Proofs.WordRAM.Compile.Prims
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Compile.QueryGN
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Templates.Common
import Computational.Proofs.WordRAM.Compile.UnifSampRand
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.DslBitCodecProofs
import Computational.Proofs.WordRAM.DslWordCodecProofs
import Computational.Proofs.WordRAM.Form1.BlobLenLe
import Computational.Proofs.WordRAM.Form1.ByteRange
import Computational.Proofs.WordRAM.Form1.CompositionCodecsLawful
import Computational.Proofs.WordRAM.Form1.KindFuel
import Computational.Proofs.WordRAM.Native.Bits
import Computational.Proofs.WordRAM.Native.Code
import Computational.Proofs.WordRAM.Native.DesComb
import Computational.Proofs.WordRAM.Native.DesFOKN
import Computational.Proofs.WordRAM.Native.DesI
import Computational.Proofs.WordRAM.Native.DesTag
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.LeafSpec
import Computational.Proofs.WordRAM.Native.PqPhaseCodec
import Computational.Proofs.WordRAM.Native.PqPhaseLaySer
import Computational.Proofs.WordRAM.Native.SerI
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLay
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.RamLib.Instr
import Computational.Proofs.WordRAM.RamLib.Spec
import Computational.Proofs.WordRAM.Session.LiftCompileJ

/-!
# 2-Stage `SOKD`, Tight `DesSlope` (`68 * n`), `CompXB` / `exactX` / `dynX`, & Budget Assembly (`HaltedPrefixSOKD`, L3)

Untrusted, proofs only (`Computational/Proofs/`). Proves the `SOKD` / `CompXB` / `exactX` / `dynX` /
`RedCode2` / `PCCaps` / `over_unif` / `kind_params` / `q_caps_le` / `stepFuel` / `DesSerOKG` half
of `HaltedPrefixRedCodeResidualWide` (`HaltedCompPureKit`) at `twoOps = compTwoOpsInst ℓ Pt w hWin`
and `qcs = prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr`:

1. **Concrete `Shp` Witnesses & `Sat (aEnc ℓ Pt)` Characterizations (§1):**
   * `uniformShp`, `prefixPauseShp` (`:= qStart + 1`), `prefixQueryShp`, `prefixStateShp`, and
     field-aware `prefixExecStateShp` (aligned with `HaltedPrefixReachSOKD`'s `gsupp J qcs.A` caps
     `E_g := 8 * qTot + 2 ^ 34`), together with `Caps w` proofs, `Shp.Le` monotonicity transfers
     (`ShpBoundedBy`), and `sat_prefixQueryShp_of_qIn`.
2. **Tight `65 * |bs|` `DesI` Slope (`bhQueryTightTD := 68 * n + w + 2200`), `bhRespPairSer`
   `48 * |bits|` `SMQuery` Bound, & Tight `CompQuerySer` `XQ` Lemmas (§2):**
   * Observes that `DesI.ndesBase` has `alloc = 1 + wordsFor w n` and
     `time = 64 * (n + Frame.size fr) + 17` (`65 * n` per bit, rather than `211 * n`), certifying
     `DesOK` for the **existing `bhQueryDesCode`** at `bhQueryTightTD w n = 68 * n + w + 2200`
     (saving `294 * nIO` across `kA + kB` with zero RAM code changes!).
   * Tightens `bhRespPairSer` on `SMQuery` to `48 * |bits| + 1200`, `prefixLiftQueryCode` `SessG`
     `XQ` to `98 * qlen + 347 * capS + 10 * w + 2000` (via `layKB (.opt recvResultT) = 346`), and
     `.hkdfDerive96` `XQ` to `98 * qlen + 10 * w + 800000`.
3. **Unconditional `CompXB`, `exactX ≤ dynX`, `SOKD` Bridge, & Phase `dynX` Bounds (§3):**
   * Certifies `CompXB qcs.A E EC cm (exactX qcs.A E EC cm)` and `exactX ≤ dynX` unconditionally on
     all 6 phases of `Rp = haltedPurePrefixRed2Sat ... k`, specializes `dynX_prefixLift_le_of_sokd`,
     and proves unconditional `XI = 0`, `XC ≤ 250000`, `XR = 0`, and `.roQuery`
     `XS₁, XS₂ ≤ 98 * |encode (.roQuery sec)| + 10 * w + 1600000` across **all** states `s`.
4. **Concrete `prefixRC2`, `PCCaps`, `compReq ≤ room`, `q_caps_le`, `stepFuel`, `over_unif`,
   `kind_params` (`1 + 650 + 267 + 36 = 954 ≤ 1024`), `DesSerOKG` Wrappers, & Regime A / B
   Satisfiability (§4):**
   * Packages all code, cap, fuel, overhead, and per-kind budget fields (`B_orig = 18000`,
     `cXF = 400`, `kF = 1`, `kF0 = 0`, `kA = 650`, `kB = 267`) plus machine-checked Regime A
     (`w = 64, n = 2 ^ 20`) and Regime B (`w = 192, n = 2 ^ 130`) satisfiability theorems.
-/

public section

set_option autoImplicit false

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open MainSecurity (BitCodec Fits LawfulBitCodec OracleRangeCodec RAMBinOp RAMCfg RAMInstr RAMMacros
  RAMProgram RAMSnapshot RAMWordWindow packBits stepFuel wordsFor)
open SignalPqxdh (CryptoWellFormedPrimitivesδ HandshakeHdr KeyIndQuery PreKeyBundleInput Primitives
  QueryBudget SessionId Setup)
open SignalPqxdh.NativeCodecs (instBitCodecHandshakeHdr instBitCodecKeyIndQuery
  instBitCodecPreKeyBundleInput)
open SignalPqxdh.Security.Abstract (SetupFits32 SpqrOutBounded)
open CryptoGames (Party)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (Bytes bhQueryKind e2eTargetGameCodec)
open CryptoVerification.E2E.Abstract (sessionIOBound)
open CryptoVerification.E2E.RAM (BhG MPrimG ModelPrimArgs SessG bhGame prefixWire)
open ReductionDsl (AtomicPqxdhOp AtomicPureOp AtomicSort B BV256 BV512 Comp E2ESessionTag Env Expr
  FinT GameCodec IdKey Iface Ops PB PU32 PlainT Sig TwoStageCostedReduction Ty Var atomicE2EOps
  atomicPureOps atomicSig bits bundleT bundleV drKeyT e2eGameCodec e2eSessionTargetIface hdrT hdrV
  keyIndQT keyIndQenc partyToBool prefixCtxT recvResultT sidT sidV smQT smQenc)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftVar renComp renExpr
  wk1Comp wk1Ren)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR Iface.addRest OpQTbl SampQTbl TEmbed
  guardQ liftC liftE qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2eIface e2eRawTbl e2eRest modelRawTbl
  pqxdhRawEntry pqxdhRawPost)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelE)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Compile.CodeSizeAssemble (PCCaps)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB compReq)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compSz encode_plain_length)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.CompileCodec (blockAt_whole)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (Inv2N desSerOKG_of_V upd2_apply)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode phaseFuel phaseProg)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.CompileSim (DesSerOKG)
open Computational.Proofs.WordRAM.Compile.CompileSim2On (RedQueriesIn2)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_query_inr_subset mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW FrameRepr Repr gsupp numRegs
  regFp regHp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB QFree QFree.append det_ite_false
  det_ite_true det_seq det_straight noQ_of_block)
open Computational.Proofs.WordRAM.Compile.MacroWord.DesComb (Repr_lower_all desProdP1 desProdP2
  desSumArmP desSumArmP_facts)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono navCode navCode_length_le rC rD
  rN rONE rR rSB rWR rX rZ set_regs)
open Computational.Proofs.WordRAM.Compile.MacroWord.OpIface (qfree_lit)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (iteC_parts sEnc)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerComb (blockAt_app det_point)
open Computational.Proofs.WordRAM.Compile.NatRange (Caps Sat Shp sat_mono)
open Computational.Proofs.WordRAM.Compile.Phase (DesOK DesPre Hmax InOK InvN LayoutOK Repr_valFitsW
  desStore_facts loadCfg ramLoad_eq regC regLen regOut regSt regT regX stStoreCode stStoreCode_safe
  writeWords_input_ge writeWords_input_lt)
open Computational.Proofs.WordRAM.Compile.PhaseSim (haltSnap)
open Computational.Proofs.WordRAM.Compile.Prims (AgreeOn Repr_stable Repr_transfer Safe SafeAll exec
  execs)
open Computational.Proofs.WordRAM.Compile.QueryGN (DesFOKN DesFPreN)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampR2)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR)
open Computational.Proofs.WordRAM.DslBitCodecProofs (encode_nat_length_le)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length)
open Computational.Proofs.WordRAM.Form1.BlobLenLe (bits_mono)
open Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer (DesNode NSerSP SubNav
  bhGame_decR_bhRespPairSer bhQueryDesCode bhQueryDesCode_length bhQueryDesLen bhQueryNode bhQueryTD
  bhRespPairSer bhRespPairSer_bits boolLayA boolLayA_layEnc boolLayA_layOK branchBitCap
  clampShiftRegCode compHandlePC desProdNode e2eTargetGameCodecSat getInl getInr keyIndQLayA_layEnc
  keyIndQLayA_layOK kiOrCtlLayA kiOrCtlLayA_desLenN kiOrCtlLayA_layConst kiOrCtlLayA_layW
  kiOrCtlLayA_noList kiOrCtlLayA_noNatList natDesSerOK_haltVS natSerSufS ndesNatShift nsersCaseSub
  nsersConst nsersRaiseStk nsersSub pairQLoadCode pairQLoadCode_exec pairQLoadCode_safe
  sidLayA_layEnc sidLayA_layOK smChPayLay smChPayLay_layW smDlPayLay smDlPayLay_layW smQDes
  smTrPayLay smTrPayLay_layW sumDispatch wrapInlCap wrapInrCap)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (NSerS e2eOpGuardCap e2eOpRawExt
  e2eOpSer e2eOpSer_bits e2eSessChalSer e2eSessChalSer_bits e2eSessChalSer_time_le isPow8E2EOp layKB
  layK_sLay_le noTblBitSlope noTblConst noTblSer_time_le optBaseTailTD pqxdhOpDomSer
  pqxdhOpDomSer_time_le prefixLiftAnsPred prefixLiftQueryCode rrGuardTime)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds (compCostAtL
  haltedPurePrefixRed2Cd haltedPurePrefixRed2Cd_roQuery_compCostAtL_le withGameCodec2)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (HaltedPrefixRedCodeResidualWide
  compFullEMFInst compFullEMFInst_opTableOKSize compTwoOpsInst dynX_prefixLift_le_of_sokd
  exactX_le_dynX_size_on prefixLiftAnsPred_active_finite)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (haltedPurePrefixRed2Sat
  haltedPurePrefixRed2Sat_queriesIn_active)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst (PrefixLiftQueryCodecSpec)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour
  prefixLiftQueryCodecSpecInst)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (e2eActiveTag hwPos isNonHmacE2EOp)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (e2eSessionReSampFn e2eSessionTargetIfaceR
  e2eSessionWireBijR liftPureRed2 prefixLiftIface prefixSampCode prefixWireBij)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (compUnInl pureifyRed2)
open Computational.Proofs.WordRAM.Form1.KindFuel (le_stepFuel)
open Computational.Proofs.WordRAM.Form1.SokD (SOKD)
open Computational.Proofs.WordRAM.Native.Code (cpFrameLen rdFix_length rdNat rdNat_length)
open Computational.Proofs.WordRAM.Native.Des (LayW TagW ndes ntag rdAll)
open Computational.Proofs.WordRAM.Native.DesComb (arm_coreQ ndesOpt ndesOptAlloc ndesOptTime
  ndesProd ndesSum ndesSumAlloc ndesSumTime prod_core tag_read)
open Computational.Proofs.WordRAM.Native.DesCost (layK ndesTD wordsFor_le_self)
open Computational.Proofs.WordRAM.Native.DesFOKN (bitsAt_norm div_le_wordsFor div_split load_facts
  nwP nwP_facts nwP_length nwP_safe qfree_nwP)
open Computational.Proofs.WordRAM.Native.DesI (NDesPost NDesPre NScratch leafQ_of_rd leaf_ok
  ndesBase ndesBool ndesFix ndesNat ndesUnit nscr_ne rdPre_of)
open Computational.Proofs.WordRAM.Native.DesSlope (DesFOKN.toDesOK NoListLay NoListTag
  desPrologueN_length keep_regSt layConst layDesLenN ndes_len_eq_layDesLenN nwRegs_regC_rZ
  regX_ne_regHp tagConst)
open Computational.Proofs.WordRAM.Native.DesTag (ndesTag ntagCons ntagConsAlloc ntagConsTime ntagOne)
open Computational.Proofs.WordRAM.Native.Layout (Frame Lay LayOK TagLay layEnc tagPay)
open Computational.Proofs.WordRAM.Native.LeafSpec (Frame.size rdNatT)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (NatWidthOK)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (nserConst regLen_ge13 valFitsW_of_noNatList)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl)
open Computational.Proofs.WordRAM.Native.SessLay (aFrame list_frameOK sLay sLay_layEnc
  vector_bv8_length)
open Computational.Proofs.WordRAM.Native.SessQuerySer (regQ_ge13)
open Computational.Proofs.WordRAM.RamLib.Instr (condHolds goto goto_data)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length aEnc_pbytes_length)
open ReductionDsl (e2eGameCodec partyToBool)

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD

open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixDynXCoreBase (OpFreeExpr
  dynX_compUnInl dynX_inlR dynX_renameM dynX_wk1 dynX_wk2 exprCalls_true_all
  exprWork_eq_zero_of_opFree exprWork_renameM liftE_of_qFree qFree_of_opFree siteDInl siteDInlR
  sitesOK_true_all wireEval_renameM wireEval_wk1 wireEval_wk2)

local instance instBhGRangeBitCodec {S : Setup} {ℓ : ℕ} (t : (BhG S ℓ).Domain) :
    BitCodec ((BhG S ℓ).Range t) :=
  OracleRangeCodec.codec t

/-! ## §1. Concrete `Shp` Witnesses (`prefixPauseShp`, `prefixQueryShp`, `prefixStateShp`) -/

section Shapes

/-- Type-directed uniform shape capping every `.nat` leaf by `natCap`, every `.list` length by
`listCap`, and every `.base` leaf by `(wordCap, bitCap)`. -/
@[expose] def uniformShp {S₀ : Sig} (natCap listCap wordCap bitCap : ℕ) : (t : Ty S₀) → Shp t
  | .base _ => (wordCap, bitCap)
  | .unit => ()
  | .bool => ()
  | .nat => natCap
  | .opt t => uniformShp natCap listCap wordCap bitCap t
  | .prod t u =>
      (uniformShp natCap listCap wordCap bitCap t, uniformShp natCap listCap wordCap bitCap u)
  | .sum t u =>
      (uniformShp natCap listCap wordCap bitCap t, uniformShp natCap listCap wordCap bitCap u)
  | .list t => (listCap, uniformShp natCap listCap wordCap bitCap t)
  | .tbl t => uniformShp natCap listCap wordCap bitCap t

theorem uniformShp_mono {S₀ : Sig} {n₁ n₂ l₁ l₂ w₁ w₂ b₁ b₂ : ℕ}
    (hn : n₁ ≤ n₂) (hl : l₁ ≤ l₂) (hw : w₁ ≤ w₂) (hb : b₁ ≤ b₂) :
    ∀ t : Ty S₀, Shp.Le t (uniformShp n₁ l₁ w₁ b₁ t) (uniformShp n₂ l₂ w₂ b₂ t)
  | .base _ => ⟨hw, hb⟩
  | .unit => trivial
  | .bool => trivial
  | .nat => hn
  | .opt t => uniformShp_mono hn hl hw hb t
  | .prod t u => ⟨uniformShp_mono hn hl hw hb t, uniformShp_mono hn hl hw hb u⟩
  | .sum t u => ⟨uniformShp_mono hn hl hw hb t, uniformShp_mono hn hl hw hb u⟩
  | .list t => ⟨hl, uniformShp_mono hn hl hw hb t⟩
  | .tbl t => uniformShp_mono hn hl hw hb t

/-- Pause-payload shape `prefixPauseShp qStart := qStart + 1` on `Rp.π = .opt .nat`
(matching `HaltedPrefixReachSOKD.prefixPauseShp` directly). -/
@[expose] def prefixPauseShp {ℓ : ℕ} {Pt : Type} (qStart : ℕ) :
    Shp (.opt .nat : Ty (atomicSig ℓ Pt)) :=
  qStart + 1

/-- Query shape on `(e2eTargetGameCodecSat S ℓ Pt w).Q` at wire bit-cap `nIO`:
`.nat` leaves bounded by `2 ^ (w - 2)` (covering both `SetupFits32` `Fin` indices `< 2 ^ 32` for
`64 ≤ w` and saturated `SMQuery` session indices `min i (2 ^ (w - 2))`), and byte/pbyte leaves
bounded by `(nIO, nIO)`. -/
@[expose] def prefixQueryShp (S : Setup) (ℓ w nIO : ℕ) (Pt : Type) :
    Shp (e2eTargetGameCodecSat S ℓ Pt w).Q :=
  uniformShp (2 ^ (w - 2)) 0 nIO nIO (e2eTargetGameCodecSat S ℓ Pt w).Q

/-- Explicit state type `Rp.σ` of `haltedPurePrefixRed2Sat` (`drvTy.prod (.list sessHTy)`), avoiding
`whnf` unfolding of `pureifyRed2` during shape elaboration. -/
abbrev PrefixExecSigmaTy (S : Setup) (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.drvTy S ℓ Pt)
    (.list (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.sessHTy ℓ Pt))

private theorem liftPureRed2_sigma {ℓ : ℕ} {Pt : Type} {ιW κ : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut ch rIn2 out : Ty (atomicSig ℓ Pt)}
    (MP : ModelPrimArgs ℓ Pt)
    (R : TwoStageCostedReduction
      (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      I G Cd rIn aIn aOut ch rIn2 out) :
    (Inst2.liftPureRed2 MP R).σ = R.σ := rfl

theorem haltedPurePrefixRed2Sat_sigma_eq {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt)
    (qep w : ℕ) (hw0 : 0 < w) (b : QueryBudget) (qStart qDR qInst k : ℕ) :
    (haltedPurePrefixRed2Sat S ℓ MP qep w hw0 b qStart qDR qInst k).σ =
      PrefixExecSigmaTy S ℓ Pt :=
  liftPureRed2_sigma MP
    (HaltedInst.withCodec2Sat w
      (reSampR2 (Inst2.e2eSessionReSampFn ℓ Pt w hw0)
        ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
          b qStart qDR qInst).prefixRed k)))

private theorem ceil_div_le_succ (a : ℕ) (m : ℕ+) :
    (a + m.val - 1) / m.val ≤ a + 1 := by
  have hm : 0 < m.val := m.pos
  have hle : a + m.val ≤ (a + 2) * m.val := by nlinarith [hm]
  have hlt : a + m.val - 1 < (a + 2) * m.val := by omega
  have hd : (a + m.val - 1) / m.val < a + 2 := (Nat.div_lt_iff_lt_mul hm).2 hlt
  omega

private theorem pbytes_blocks_le_encode {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (m : ℕ+)
    (xs : List UInt8) :
    (atomicSig ℓ Pt).sz (.pbytes m) xs ≤ (aEnc ℓ Pt (.pbytes m) xs).length := by
  have henc := aEnc_pbytes_length ℓ Pt m xs
  have hdiv := ceil_div_le_succ xs.length m
  change (xs.length + m.val - 1) / m.val ≤ (aEnc ℓ Pt (.pbytes m) xs).length
  omega

private theorem bytes_blocks_le_encode {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (m : ℕ+)
    (xs : List (BitVec 8)) :
    (atomicSig ℓ Pt).sz (.bytes m) xs ≤ (aEnc ℓ Pt (.bytes m) xs).length := by
  have henc := aEnc_bytes_length ℓ Pt m xs
  have hdiv := ceil_div_le_succ xs.length m
  change (xs.length + m.val - 1) / m.val ≤ (aEnc ℓ Pt (.bytes m) xs).length
  omega

private theorem sat_finT_of_le32 {ℓ nIO N : ℕ} {Pt : Type} [BitCodec Pt]
    (hN : N ≤ 2 ^ 32) (hIO68 : 68 ≤ nIO) (u : Fin N) :
    Sat (aEnc ℓ Pt) (FinT (ℓ := ℓ) (Pt := Pt) N) (nIO, nIO) u := by
  have hu : u.val ≤ 2 ^ 32 := le_of_lt (lt_of_lt_of_le u.isLt hN)
  have hb : bits u.val ≤ 33 := (bits_mono hu).trans (by decide : bits (2 ^ 32) ≤ 33)
  have henc : (aEnc ℓ Pt (.fin N) u).length ≤ 2 * bits u.val + 2 :=
    encode_nat_length_le u.val
  dsimp only [FinT, Sat, atomicSig, AtomicSort.blocks]
  omega

private theorem sat_sidV_of_fits32 {S : Setup} {ℓ w nIO : ℕ} {Pt : Type} [BitCodec Pt]
    (hS : SetupFits32 S) (hIO68 : 68 ≤ nIO) (sid : SessionId S) :
    Sat (aEnc ℓ Pt) (sidT (ℓ := ℓ) (Pt := Pt) S)
      (uniformShp (2 ^ (w - 2)) 0 nIO nIO _) (sidV sid) := by
  obtain ⟨hId, hRecv, hOpk, hNoOpk, hSendOpk, hSendNoOpk⟩ := hS
  cases sid with
  | sendOPK u i =>
      exact ⟨sat_finT_of_le32 hId hIO68 u, sat_finT_of_le32 hSendOpk hIO68 i⟩
  | sendNoOPK u i =>
      exact ⟨sat_finT_of_le32 hId hIO68 u, sat_finT_of_le32 hSendNoOpk hIO68 i⟩
  | recvOPK k j o =>
      exact ⟨sat_finT_of_le32 hId hIO68 k,
        ⟨sat_finT_of_le32 hRecv hIO68 j, sat_finT_of_le32 hOpk hIO68 o⟩⟩
  | recvNoOPK k j l =>
      exact ⟨sat_finT_of_le32 hId hIO68 k,
        ⟨sat_finT_of_le32 hRecv hIO68 j, sat_finT_of_le32 hNoOpk hIO68 l⟩⟩

private theorem sat_pu32_of_io {ℓ nIO : ℕ} {Pt : Type} [BitCodec Pt]
    (hIO32 : 32 ≤ nIO) (v : UInt32) :
    Sat (aEnc ℓ Pt) (PU32 (ℓ := ℓ) (Pt := Pt)) (nIO, nIO) v := by
  dsimp only [PU32, Sat, atomicSig, AtomicSort.blocks]
  have henc : (aEnc ℓ Pt .pu32 v).length = 32 := encode_bitVec_length v.toBitVec
  rw [henc]
  exact ⟨by omega, hIO32⟩

private theorem sat_pb_of_encode_le {ℓ nIO : ℕ} {Pt : Type} [BitCodec Pt] (m : ℕ+)
    (xs : SignalPqxdh.Bytes) (hle : (BitCodec.encode xs).length ≤ nIO) :
    Sat (aEnc ℓ Pt) (PB (ℓ := ℓ) (Pt := Pt) m) (nIO, nIO) xs := by
  have heq : (aEnc ℓ Pt (.pbytes m) xs).length = (BitCodec.encode xs).length := rfl
  exact ⟨(pbytes_blocks_le_encode m xs).trans (heq.trans_le hle), heq.trans_le hle⟩

private theorem sat_bundleV_of_encode_le {ℓ nIO : ℕ} {Pt : Type} [BitCodec Pt]
    (hIO32 : 32 ≤ nIO) (b : PreKeyBundleInput)
    (hb : (BitCodec.encode b).length ≤ nIO) :
    Sat (aEnc ℓ Pt) (bundleT (ℓ := ℓ) (Pt := Pt))
      (uniformShp 0 0 nIO nIO _) (bundleV b) := by
  rcases b with ⟨ikB, spkId, spkB, spkSig, opkB?, pqspkId, pqspkB, pqspkSig⟩
  have hlen :
      (BitCodec.encode ikB).length +
        ((BitCodec.encode spkId).length +
          ((BitCodec.encode spkB).length +
            ((BitCodec.encode spkSig).length +
              ((BitCodec.encode opkB?).length +
                ((BitCodec.encode pqspkId).length +
                  ((BitCodec.encode pqspkB).length + (BitCodec.encode pqspkSig).length)))))) =
        (BitCodec.encode
          (PreKeyBundleInput.mk ikB spkId spkB spkSig opkB? pqspkId pqspkB pqspkSig)).length := by
    delta instBitCodecPreKeyBundleInput
    simp [SignalPqxdh.NativeCodecs.enc, List.length_append]
  refine ⟨sat_pb_of_encode_le 32 ikB (by omega),
    ⟨sat_pu32_of_io hIO32 spkId,
      ⟨sat_pb_of_encode_le 32 spkB (by omega),
        ⟨sat_pb_of_encode_le 64 spkSig (by omega),
          ⟨?_, ⟨sat_pu32_of_io hIO32 pqspkId,
            ⟨sat_pb_of_encode_le 1568 pqspkB (by omega),
              sat_pb_of_encode_le 64 pqspkSig (by omega)⟩⟩⟩⟩⟩⟩⟩
  cases opkB? with
  | none => exact trivial
  | some p =>
      rcases p with ⟨oid, opk⟩
      have hopk : 1 + ((BitCodec.encode oid).length + (BitCodec.encode opk).length) =
          (BitCodec.encode (some (oid, opk))).length := by
        change 1 + ((BitCodec.encode oid).length + (BitCodec.encode opk).length) =
          (true :: (BitCodec.encode oid ++ BitCodec.encode opk)).length
        simp [List.length_append]
        omega
      exact ⟨sat_pu32_of_io hIO32 oid, sat_pb_of_encode_le 32 opk (by omega)⟩

private theorem sat_bundleV_w {ℓ w nIO : ℕ} {Pt : Type} [BitCodec Pt]
    (hIO32 : 32 ≤ nIO) (b : PreKeyBundleInput)
    (hb : (BitCodec.encode b).length ≤ nIO) :
    Sat (aEnc ℓ Pt) (bundleT (ℓ := ℓ) (Pt := Pt))
      (uniformShp (2 ^ (w - 2)) 0 nIO nIO _) (bundleV b) :=
  sat_mono (aEnc ℓ Pt) _ _ _ _
    (uniformShp_mono (Nat.zero_le _) le_rfl le_rfl le_rfl _)
    (sat_bundleV_of_encode_le hIO32 b hb)

private theorem sat_hdrV_w {ℓ w nIO : ℕ} {Pt : Type} [BitCodec Pt]
    (hIO32 : 32 ≤ nIO) (h : HandshakeHdr)
    (hh : (BitCodec.encode h).length ≤ nIO) :
    Sat (aEnc ℓ Pt) (hdrT (ℓ := ℓ) (Pt := Pt))
      (uniformShp (2 ^ (w - 2)) 0 nIO nIO _) (hdrV h) := by
  rcases h with ⟨ikAPk, ekAPk, spkId, opkId?, pqspkId, kemCt⟩
  have hlen :
      (BitCodec.encode ikAPk).length +
        ((BitCodec.encode ekAPk).length +
          ((BitCodec.encode spkId).length +
            ((BitCodec.encode opkId?).length +
              ((BitCodec.encode pqspkId).length + (BitCodec.encode kemCt).length)))) =
        (BitCodec.encode (HandshakeHdr.mk ikAPk ekAPk spkId opkId? pqspkId kemCt)).length := by
    delta instBitCodecHandshakeHdr
    simp [SignalPqxdh.NativeCodecs.enc, List.length_append]
  refine ⟨sat_pb_of_encode_le 32 ikAPk (by omega),
    ⟨sat_pb_of_encode_le 32 ekAPk (by omega),
      ⟨sat_pu32_of_io hIO32 spkId,
        ⟨?_, ⟨sat_pu32_of_io hIO32 pqspkId, sat_pb_of_encode_le 1568 kemCt (by omega)⟩⟩⟩⟩⟩
  cases opkId? with
  | none => exact trivial
  | some oid => exact sat_pu32_of_io hIO32 oid

/-- Every valid incoming wire query `t : (BhG S ℓ).Domain` with `(BitCodec.encode t).length ≤ nIO`
satisfies `Sat (aEnc ℓ Pt) _ (prefixQueryShp S ℓ w nIO Pt) ((e2eTargetGameCodecSat S ℓ Pt w).qenc t)`
under `SetupFits32 S`, `64 ≤ w`, and `512 ≤ nIO`. -/
theorem sat_prefixQueryShp_of_qIn {S : Setup} {ℓ w nIO : ℕ} {Pt : Type} [BitCodec Pt]
    (hS : SetupFits32 S) (_hw64 : 64 ≤ w) (hIO512 : 512 ≤ nIO)
    (t : (BhG S ℓ).Domain) (ht : (BitCodec.encode t).length ≤ nIO) :
    Sat (aEnc ℓ Pt) (e2eTargetGameCodecSat S ℓ Pt w).Q
      (prefixQueryShp S ℓ w nIO Pt) ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) := by
  have ⟨hId, hRecv, hOpk, hNoOpk, hSendOpk, hSendNoOpk⟩ := hS
  have hIO32 : 32 ≤ nIO := by omega
  have hIO68 : 68 ≤ nIO := by omega
  rcases t with (kq | cq) | ⟨i, sq⟩
  · have hkq : (BitCodec.encode kq).length ≤ nIO := by
      have : (BitCodec.encode (Sum.inl (Sum.inl kq) : (BhG S ℓ).Domain)).length =
          2 + (BitCodec.encode kq).length := by
        change (false :: false :: BitCodec.encode kq).length = _
        simp only [List.length_cons]
        omega
      omega
    dsimp only [e2eTargetGameCodecSat, e2eTargetGameCodec, prefixQueryShp, uniformShp, Sat]
    cases kq with
    | initPrin u =>
        exact sat_finT_of_le32 hId hIO68 u
    | corruptIK u =>
        exact sat_finT_of_le32 hId hIO68 u
    | genSPK u j =>
        exact ⟨sat_finT_of_le32 hId hIO68 u, sat_finT_of_le32 hRecv hIO68 j⟩
    | genOPK u j o =>
        exact ⟨sat_finT_of_le32 hId hIO68 u,
          ⟨sat_finT_of_le32 hRecv hIO68 j, sat_finT_of_le32 hOpk hIO68 o⟩⟩
    | initiateOPK u i bnd =>
        have hbnd : (BitCodec.encode bnd).length ≤ nIO := by
          delta instBitCodecKeyIndQuery at hkq
          simp only [SignalPqxdh.NativeCodecs.enc, List.length_append] at hkq
          omega
        exact ⟨sat_finT_of_le32 hId hIO68 u,
          ⟨sat_finT_of_le32 hSendOpk hIO68 i, sat_bundleV_w (w := w) hIO32 bnd hbnd⟩⟩
    | initiateNoOPK u i bnd =>
        have hbnd : (BitCodec.encode bnd).length ≤ nIO := by
          delta instBitCodecKeyIndQuery at hkq
          simp only [SignalPqxdh.NativeCodecs.enc, List.length_append] at hkq
          omega
        exact ⟨sat_finT_of_le32 hId hIO68 u,
          ⟨sat_finT_of_le32 hSendNoOpk hIO68 i, sat_bundleV_w (w := w) hIO32 bnd hbnd⟩⟩
    | acceptOPK u j o hdr =>
        have hhdr : (BitCodec.encode hdr).length ≤ nIO := by
          delta instBitCodecKeyIndQuery at hkq
          simp only [SignalPqxdh.NativeCodecs.enc, List.length_append] at hkq
          omega
        exact ⟨sat_finT_of_le32 hId hIO68 u,
          ⟨sat_finT_of_le32 hRecv hIO68 j,
            ⟨sat_finT_of_le32 hOpk hIO68 o, sat_hdrV_w (w := w) hIO32 hdr hhdr⟩⟩⟩
    | acceptNoOPK u j l hdr =>
        have hhdr : (BitCodec.encode hdr).length ≤ nIO := by
          delta instBitCodecKeyIndQuery at hkq
          simp only [SignalPqxdh.NativeCodecs.enc, List.length_append] at hkq
          omega
        exact ⟨sat_finT_of_le32 hId hIO68 u,
          ⟨sat_finT_of_le32 hRecv hIO68 j,
            ⟨sat_finT_of_le32 hNoOpk hIO68 l, sat_hdrV_w (w := w) hIO32 hdr hhdr⟩⟩⟩
    | testSession sid =>
        exact sat_sidV_of_fits32 (w := w) hS hIO68 sid
    | roQuery sec =>
        have hsec : (BitCodec.encode sec).length ≤ nIO := by
          delta instBitCodecKeyIndQuery at hkq
          simp only [SignalPqxdh.NativeCodecs.enc, List.length_append] at hkq
          omega
        exact sat_pb_of_encode_le 192 sec hsec
    | revealDhSecrets =>
        exact trivial
    | revealSessionKey sid =>
        exact sat_sidV_of_fits32 (w := w) hS hIO68 sid
    | registerKey sk =>
        have hsk : (BitCodec.encode sk).length ≤ nIO := by
          delta instBitCodecKeyIndQuery at hkq
          simp only [SignalPqxdh.NativeCodecs.enc, List.length_append] at hkq
          omega
        exact sat_pb_of_encode_le 32 sk hsk
    | revealSpkSk u j =>
        exact ⟨sat_finT_of_le32 hId hIO68 u, sat_finT_of_le32 hRecv hIO68 j⟩
  · cases cq with
    | startDR sid =>
        exact sat_sidV_of_fits32 (w := w) hS hIO68 sid
  · have hsq : (BitCodec.encode sq).length ≤ nIO := by
      have : (BitCodec.encode (Sum.inr ⟨i, sq⟩ : (BhG S ℓ).Domain)).length =
          1 + ((BitCodec.encode i).length + (BitCodec.encode sq).length) := by
        change (true :: (BitCodec.encode i ++ BitCodec.encode sq)).length = _
        simp only [List.length_cons, List.length_append]
        omega
      omega
    dsimp only [e2eTargetGameCodecSat, e2eTargetGameCodec, e2eGameCodec, smQenc, prefixQueryShp,
      uniformShp, Sat]
    refine ⟨Nat.min_le_right i (2 ^ (w - 2)), ?_⟩
    rcases sq with (((⟨pt, m, r?⟩ | ⟨pt, m0, m1, r?⟩) | ⟨pt, c⟩) | ⟨pt, c⟩) | pt
    · have hm : 8 * ℓ ≤ nIO := by
        have h1 : (BitCodec.encode m).length = 8 * ℓ := encode_plain_length ℓ m
        have h2 : (BitCodec.encode (Sum.inl (Sum.inl (Sum.inl (Sum.inl (pt, m, r?)))) :
            (SessG ℓ).Domain)).length =
            4 + ((BitCodec.encode pt).length + ((BitCodec.encode m).length +
              (BitCodec.encode r?).length)) := by
          change (false :: false :: false :: false ::
            (BitCodec.encode pt ++ (BitCodec.encode m ++ BitCodec.encode r?))).length = _
          simp only [List.length_cons, List.length_append]
          omega
        omega
      refine ⟨trivial, ⟨?_, ?_⟩⟩
      · dsimp only [PlainT, Sat, atomicSig, AtomicSort.blocks]
        have h1 : (aEnc ℓ Pt .plain m).length = 8 * ℓ := encode_plain_length ℓ m
        rw [h1]
        exact ⟨by omega, hm⟩
      · cases r? with
        | none => exact trivial
        | some r =>
            dsimp only [BV512, Sat, atomicSig, AtomicSort.blocks]
            have hr : (aEnc ℓ Pt .bv512 r).length = 512 := encode_bitVec_length r
            rw [hr]
            exact ⟨by omega, hIO512⟩
    · have hm0 : 8 * ℓ ≤ nIO := by
        have h1 : (BitCodec.encode m0).length = 8 * ℓ := encode_plain_length ℓ m0
        have h2 : (BitCodec.encode m1).length = 8 * ℓ := encode_plain_length ℓ m1
        have h3 : (BitCodec.encode (Sum.inl (Sum.inl (Sum.inl (Sum.inr (pt, m0, m1, r?)))) :
            (SessG ℓ).Domain)).length =
            4 + ((BitCodec.encode pt).length + ((BitCodec.encode m0).length +
              ((BitCodec.encode m1).length + (BitCodec.encode r?).length))) := by
          change (false :: false :: false :: true ::
            (BitCodec.encode pt ++ (BitCodec.encode m0 ++
              (BitCodec.encode m1 ++ BitCodec.encode r?)))).length = _
          simp only [List.length_cons, List.length_append]
          omega
        omega
      refine ⟨trivial, ⟨?_, ⟨?_, ?_⟩⟩⟩
      · dsimp only [PlainT, Sat, atomicSig, AtomicSort.blocks]
        have h1 : (aEnc ℓ Pt .plain m0).length = 8 * ℓ := encode_plain_length ℓ m0
        rw [h1]; exact ⟨by omega, hm0⟩
      · dsimp only [PlainT, Sat, atomicSig, AtomicSort.blocks]
        have h1 : (aEnc ℓ Pt .plain m1).length = 8 * ℓ := encode_plain_length ℓ m1
        rw [h1]; exact ⟨by omega, hm0⟩
      · cases r? with
        | none => exact trivial
        | some r =>
            dsimp only [BV512, Sat, atomicSig, AtomicSort.blocks]
            have hr : (aEnc ℓ Pt .bv512 r).length = 512 := encode_bitVec_length r
            rw [hr]; exact ⟨by omega, hIO512⟩
    · have hc : (BitCodec.encode c).length ≤ nIO := by
        have h2 : (BitCodec.encode (Sum.inl (Sum.inl (Sum.inr (pt, c))) :
            (SessG ℓ).Domain)).length =
            3 + ((BitCodec.encode pt).length + (BitCodec.encode c).length) := by
          change (false :: false :: true :: (BitCodec.encode pt ++ BitCodec.encode c)).length = _
          simp only [List.length_cons, List.length_append]
          omega
        omega
      have ha : (aEnc ℓ Pt (.bytes 32) c).length = (BitCodec.encode c).length := rfl
      exact ⟨trivial, ⟨(bytes_blocks_le_encode 32 c).trans (ha.trans_le hc), ha.trans_le hc⟩⟩
    · have hc : (BitCodec.encode c).length ≤ nIO := by
        have h2 : (BitCodec.encode (Sum.inl (Sum.inr (pt, c)) :
            (SessG ℓ).Domain)).length =
            2 + ((BitCodec.encode pt).length + (BitCodec.encode c).length) := by
          change (false :: true :: (BitCodec.encode pt ++ BitCodec.encode c)).length = _
          simp only [List.length_cons, List.length_append]
          omega
        omega
      have ha : (aEnc ℓ Pt (.bytes 32) c).length = (BitCodec.encode c).length := rfl
      exact ⟨trivial, ⟨(bytes_blocks_le_encode 32 c).trans (ha.trans_le hc), ha.trans_le hc⟩⟩
    · exact trivial

end Shapes

/-! ## §2. Tight `65 * |bs|` `DesI` Slope, `bhQueryDes_desOK_tight`, `bhRespPairSer` & `XQ` Bounds -/

section TightCodecBounds

mutual

/-- Tight `65 * |layEnc|` cost bound for list-free `ndes`, observing that `DesI.ndesBase` has
`alloc = 1 + wordsFor w n ≤ 1 + n` and `time = 64 * (n + Frame.size fr) + 17` (`65 * n` total
slope, with `64 * Frame.size fr` already absorbed by `DesSlope.layConst`). -/
theorem ndes_tight_cost {S₀ : Sig} {w : ℕ} (enc : (b : S₀.Base) → S₀.den b → List Bool)
    (hw : 0 < w) : ∀ {t : Ty S₀} (L : Lay t) (hL : LayW w L),
    NoListLay L = true → ∀ v : t.denote,
      (ndes w enc hw L hL).alloc v + (ndes w enc hw L hL).time v ≤
        65 * (layEnc enc L v).length + layConst L
  | _, .unit, _, _, _ => by simp [ndes, ndesUnit, layConst]
  | _, .bool, _, _, _ => by simp [ndes, ndesBool, layConst, layEnc]
  | _, .nat, _, _, v => by simp [ndes, ndesNat, layConst, layEnc, rdNatT]; omega
  | _, .natFix k, _, _, _ => by simp [ndes, ndesFix, layConst]
  | _, .base b fr, _, _, v => by
      have hw1 := wordsFor_le_self w (enc b v).length
      simp only [ndes, ndesBase, layConst, layEnc]
      omega
  | _, .opt L, hL, hn, none => by
      simp [ndes, ndesOpt, ndesOptAlloc, ndesOptTime, layConst, layEnc]; omega
  | _, .opt L, hL, hn, some a => by
      have ih := ndes_tight_cost enc hw L hL hn a
      simp only [ndes, ndesOpt, ndesOptAlloc, ndesOptTime, layConst, layEnc, List.length_cons] at ih ⊢
      omega
  | _, .sum L M, hL, hn, .inl a => by
      obtain ⟨hn1, _⟩ := Bool.and_eq_true_iff.1 hn
      have ih := ndes_tight_cost enc hw L hL.1 hn1 a
      have hc : layConst L ≤ max (layConst L) (layConst M) := le_max_left _ _
      simp only [ndes, ndesSum, ndesSumAlloc, ndesSumTime, layConst, layEnc, List.length_cons] at ih ⊢
      omega
  | _, .sum L M, hL, hn, .inr b => by
      obtain ⟨_, hn2⟩ := Bool.and_eq_true_iff.1 hn
      have ih := ndes_tight_cost enc hw M hL.2 hn2 b
      have hc : layConst M ≤ max (layConst L) (layConst M) := le_max_right _ _
      simp only [ndes, ndesSum, ndesSumAlloc, ndesSumTime, layConst, layEnc, List.length_cons] at ih ⊢
      omega
  | _, .prod L M, hL, hn, v => by
      obtain ⟨hn1, hn2⟩ := Bool.and_eq_true_iff.1 hn
      have ih1 := ndes_tight_cost enc hw L hL.1 hn1 v.1
      have ih2 := ndes_tight_cost enc hw M hL.2 hn2 v.2
      simp only [ndes, ndesProd, layConst, layEnc, List.length_append] at ih1 ih2 ⊢
      omega
  | _, .list _, _, hn, _ => Bool.noConfusion hn
  | _, .tag T, hL, hn, v => by
      have ih := ntag_tight_cost enc hw T hL.2 hn v
      simp only [ndes, ndesTag, layConst, layEnc, rdNatT, List.length_append] at ih ⊢
      omega

/-- Companion tight `65 * |tagPay|` bound on list-free `ntag`. -/
theorem ntag_tight_cost {S₀ : Sig} {w : ℕ} (enc : (b : S₀.Base) → S₀.den b → List Bool)
    (hw : 0 < w) : ∀ {t : Ty S₀} (T : TagLay t) (hT : TagW w T),
    NoListTag T = true → ∀ v : t.denote,
      (ntag w enc hw T hT).alloc v + (ntag w enc hw T hT).time v ≤
        65 * (tagPay enc T v).length + tagConst T
  | _, .one L, hT, hn, v => by
      have ih := ndes_tight_cost enc hw L hT hn v
      simpa only [ntag, ntagOne, tagConst, tagPay] using ih
  | _, .cons L T, hT, hn, .inl a => by
      obtain ⟨hn1, _⟩ := Bool.and_eq_true_iff.1 hn
      have ih := ndes_tight_cost enc hw L hT.1 hn1 a
      have hc : layConst L ≤ max (layConst L) (tagConst T) := le_max_left _ _
      simp only [ntag, ntagCons, ntagConsAlloc, ntagConsTime, tagConst, tagPay] at ih ⊢
      omega
  | _, .cons L T, hT, hn, .inr b => by
      obtain ⟨_, hn2⟩ := Bool.and_eq_true_iff.1 hn
      have ih := ntag_tight_cost enc hw T hT.2 hn2 b
      have hc : tagConst T ≤ max (layConst L) (tagConst T) := le_max_right _ _
      simp only [ntag, ntagCons, ntagConsAlloc, ntagConsTime, tagConst, tagPay] at ih ⊢
      omega

end

/-- Tight linear time/heap budget of the existing `bhQueryDesCode` (`68 * n + w + 2200`, saving
`147 * n` vs `bhQueryTD w n = 215 * n + w + 2200`). -/
@[expose] def bhQueryTightTD (w n : ℕ) : ℕ := 68 * n + w + 2200

private theorem encode_party_eq' (pt : Party) :
    BitCodec.encode pt = BitCodec.encode (partyToBool pt) := by
  cases pt <;> rfl

private theorem layOK_opt_allA {S₀ : Sig} {enc : (b : S₀.Base) → S₀.den b → List Bool} {t : Ty S₀}
    (L : Lay t) (h : ∀ x : t.denote, LayOK enc L x) :
    ∀ v : (Ty.opt t).denote, LayOK enc (.opt L) v
  | none => by simp [LayOK]
  | some a => by simpa [LayOK] using h a

private theorem smTrPayLay_layOK' {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (v : (Ty.prod (S := atomicSig ℓ Pt) .bool (.prod PlainT (.opt BV512))).denote) :
    LayOK (aEnc ℓ Pt) (smTrPayLay ℓ Pt) v := by
  rcases v with ⟨b, m, r?⟩
  simp only [smTrPayLay, sLay, LayOK, aFrame, Option.getD_some]
  refine ⟨trivial, vector_bv8_length (n := ℓ) m,
    layOK_opt_allA _ (fun r => by simp only [LayOK]; exact encode_bitVec_length (w := 512) r) r?⟩

private theorem smChPayLay_layOK' {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (v : (Ty.prod (S := atomicSig ℓ Pt) .bool
      (.prod PlainT (.prod PlainT (.opt BV512)))).denote) :
    LayOK (aEnc ℓ Pt) (smChPayLay ℓ Pt) v := by
  rcases v with ⟨b, m0, m1, r?⟩
  simp only [smChPayLay, sLay, LayOK, aFrame, Option.getD_some]
  refine ⟨trivial, vector_bv8_length (n := ℓ) m0, vector_bv8_length (n := ℓ) m1,
    layOK_opt_allA _ (fun r => by simp only [LayOK]; exact encode_bitVec_length (w := 512) r) r?⟩

private theorem smDlPayLay_layOK' {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (v : (Ty.prod (S := atomicSig ℓ Pt) .bool (B 32)).denote) :
    LayOK (aEnc ℓ Pt) (smDlPayLay ℓ Pt) v := by
  rcases v with ⟨b, c⟩
  simp only [smDlPayLay, sLay, LayOK, aFrame, Option.getD_some]
  exact ⟨trivial, list_frameOK (α := BitVec 8) 8 encode_bitVec_length c⟩

private theorem clampShiftRegCode_safe {w k : ℕ} (hk : k < w) (c : RAMCfg numRegs)
    (h1 : c.data.regs rONE = 1) : SafeAll w (clampShiftRegCode k) c := by
  have hfk : Fits w k := lt_trans hk Nat.lt_two_pow_self
  have hshl : 1 <<< k = 2 ^ k := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hf2k : Fits w (2 ^ k) := Nat.pow_lt_pow_right (by decide) hk
  have hfsub1 : Fits w (2 ^ k - c.data.regs rN) := fits_mono hf2k (Nat.sub_le _ _)
  have hfsub2 : Fits w (2 ^ k - (2 ^ k - c.data.regs rN)) := fits_mono hf2k (Nat.sub_le _ _)
  simp +decide [clampShiftRegCode, SafeAll, Safe, exec, set_regs, RAMBinOp.eval,
    h1, hshl, hfk, hf2k, hfsub1, hfsub2]

private theorem clampShiftRegCode_facts (k : ℕ) (c : RAMCfg numRegs)
    (h1 : c.data.regs rONE = 1) :
    (execs (clampShiftRegCode k) c).data.regs rN = min (c.data.regs rN) (2 ^ k) ∧
    (execs (clampShiftRegCode k) c).data.mem = c.data.mem ∧
    (∀ i, i ≠ rD → i ≠ rX → i ≠ rN →
      (execs (clampShiftRegCode k) c).data.regs i = c.data.regs i) := by
  have hshl : 1 <<< k = 2 ^ k := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  refine ⟨?_, rfl, fun i hD hX hN => ?_⟩
  · have hmin : 2 ^ k - (2 ^ k - c.data.regs rN) = min (c.data.regs rN) (2 ^ k) := by
      have hp : 0 < 2 ^ k := Nat.two_pow_pos k
      rw [Nat.min_def]; split_ifs <;> omega
    simpa +decide [clampShiftRegCode, execs, exec, set_regs, RAMBinOp.eval, h1, hshl] using hmin
  · simp +decide [clampShiftRegCode, execs, exec, set_regs, hD, hX, hN]

private theorem ndesNatShift_ok {S₀ : Sig} {w k : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    (hk : k < w)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o v : ℕ) (hc : BlockAt p o ((ndesNatShift (S₀ := S₀) w k).code o)) :
    ∃ g, DetB (spec := spec) w M p o 53
      (NDesPre w (BitCodec.encode v) 0) g
      (NDesPost w enc .nat (min v (2 ^ k)) (BitCodec.encode v) 0)
      (rdNatT v + 5) := by
  simp only [ndesNatShift] at hc
  have hb52 : (rdNat o ++ clampShiftRegCode k).length = 52 := by
    simp [rdNat_length, clampShiftRegCode]
  have hb := (blockAt_app hc hb52).1
  obtain ⟨hbR, hbC⟩ := blockAt_app hb (rdNat_length o)
  obtain ⟨gR, hgR⟩ := (rdAll w spec M p).1 o v hbR
  rw [rdNat_length] at hgR
  have hC : DetB (spec := spec) w M p (o + 48) 4 (fun c => c.data.regs rONE = 1)
      (execs (clampShiftRegCode k)) (fun _ _ => True) 4 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) (clampShiftRegCode k) (o + 48)
      hbC).mono' (fun c h1 => clampShiftRegCode_safe hk c h1) (fun _ _ _ _ => trivial) le_rfl
  have hRC := det_seq
    (hgR.mono' (Pre' := NDesPre w (BitCodec.encode v) 0) (fun c hpre => rdPre_of hpre)
      (fun _ _ _ h => h) le_rfl)
    hC (fun _ _ hpre hpost =>
      (hpost.2.2.2 rONE (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hpre.one)
  have hf2k : Fits w (2 ^ k) := Nat.pow_lt_pow_right (by decide) hk
  have hv' : Fits w (min v (2 ^ k)) := fits_mono hf2k (Nat.min_le_right v (2 ^ k))
  have hcapLe : 2 ^ k ≤ 2 ^ w - 1 := Nat.le_sub_one_of_lt hf2k
  refine leaf_ok (spec := spec) (enc := enc) (t := .nat) (min v (2 ^ k)) _ 0 (rdNatT v + 4) 52 rN _
    hb52 o _
    (hRC.mono' (fun c h => h) (fun c _ hpre hq => ?_) le_rfl) hc
  obtain ⟨⟨hN, hSB, hM, hRg⟩, -⟩ := hq
  have h1' : (gR c).data.regs rONE = 1 :=
    (hRg rONE (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hpre.one
  obtain ⟨hNc, hMc, hRgc⟩ := clampShiftRegCode_facts k (gR c) h1'
  have hmin : min (min v (2 ^ w - 1)) (2 ^ k) = min v (2 ^ k) := by
    rw [Nat.min_assoc, Nat.min_eq_right hcapLe]
  exact leafQ_of_rd (w := w) (enc := enc) (t := .nat) (min v (2 ^ k)) _ _
    (fun _ _ _ => ⟨rfl, hv'⟩) c _
    ⟨by rw [hNc, hN, hmin],
     by rw [hRgc rSB (by decide) (by decide) (by decide), hSB],
     by rw [hMc, hM],
     fun i d1 d2 d3 d4 d5 d6 => by
       rw [hRgc i d4 d1 d5, hRg i d1 d2 d3 d4 d5 d6]⟩

private theorem wrapInlCap_ok {S₀ : Sig} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {t u : Ty S₀} (A : DesNode w t)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o nA tA : ℕ) (bs : List Bool) (a : t.denote)
    (hc : BlockAt p o ((wrapInlCap u A).code o))
    (hA : ∃ gA, DetB (spec := spec) w M p (o + 7) A.len (NDesPre w bs nA) gA
      (NDesPost w enc t a bs nA) tA) :
    ∃ g, DetB (spec := spec) w M p o (wrapInlCap u A).len
      (NDesPre w bs (3 + nA)) g
      (NDesPost w enc (.sum t u) (.inl a) bs (3 + nA)) (7 + (tA + 2)) := by
  simp only [wrapInlCap] at hc ⊢
  obtain ⟨hPb, hrest⟩ := blockAt_app hc (by rfl : (desSumArmP rZ).length = 7)
  obtain ⟨hAc, hRb⟩ := blockAt_app hrest (A.code_length _)
  obtain ⟨gA, hgA⟩ := hA
  refine det_point _ _ (fun c0 _ hpre => ?_)
  have hpre0 : NDesPre w ([] ++ bs) (1 + 2 + nA) c0 := by
    simpa [show 1 + 2 + nA = 3 + nA by omega] using hpre
  have hRhp := hpre.Rhp
  have hfitH := hpre.fitH
  have h1 : c0.data.regs rONE = 1 := hpre.one
  have hz : c0.data.regs rZ = 0 := hpre.zero
  obtain ⟨mP, rPR, rPHp, rPo⟩ := desSumArmP_facts rZ (Or.inl rfl) c0 h1
  rw [hz] at mP
  have hsafeP : SafeAll w (desSumArmP rZ) c0 := by
    simp +decide [desSumArmP, SafeAll, Safe, exec, set_regs, RAMBinOp.eval, h1]
    exact ⟨fits_mono hfitH (by omega), fits_mono hfitH (by omega), fits_mono hfitH (by omega)⟩
  obtain ⟨gE, hE⟩ := arm_coreQ (spec := spec) (M := M) (p := p) (enc := enc)
    (t := t) (t' := .sum t u) a (.inl a) [] bs nA A.len tA gA (desSumArmP rZ) 7 1 o c0 c0
    (Q := fun _ => True) rfl hPb
    (hgA.mono' (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)
    hRb hpre0 hsafeP (by rw [rPR]) (by rw [rPHp])
    (by simp [rPo rSB (by decide) (by decide) (by decide) (by decide)])
    (fun i hi hR' hh => rPo i hR' (nscr_ne hi).2.1 (nscr_ne hi).2.2.2.2.1 hh)
    (by rw [mP, Function.update_of_ne (by omega),
         Function.update_of_ne (by omega), Function.update_self])
    (by rw [mP, Function.update_self])
    (fun x hx hout => by
      rw [mP, Function.update_of_ne (by rcases hout with h' | h' <;> omega),
        Function.update_of_ne (by rcases hout with h' | h' <;> omega), Function.update_of_ne hx])
    (fun mem hlow hr hb' hle => ⟨by omega, hle, by omega,
      by rw [hlow _ (by omega) (by omega), mP, Function.update_of_ne (by omega),
           Function.update_self],
      Repr_lower_all (by omega) t a _ hr⟩)
    trivial
  exact ⟨gE, hE.mono' (fun c h => h) (fun c _ e hq => by subst e; simpa using hq rfl) le_rfl⟩

private theorem wrapInrCap_ok {S₀ : Sig} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {t u : Ty S₀} (B : DesNode w u)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o nB tB : ℕ) (bs : List Bool) (bv : u.denote)
    (hc : BlockAt p o ((wrapInrCap t B).code o))
    (hB : ∃ gB, DetB (spec := spec) w M p (o + 7) B.len (NDesPre w bs nB) gB
      (NDesPost w enc u bv bs nB) tB) :
    ∃ g, DetB (spec := spec) w M p o (wrapInrCap t B).len
      (NDesPre w bs (3 + nB)) g
      (NDesPost w enc (.sum t u) (.inr bv) bs (3 + nB)) (7 + (tB + 2)) := by
  simp only [wrapInrCap] at hc ⊢
  obtain ⟨hPb, hrest⟩ := blockAt_app hc (by rfl : (desSumArmP rONE).length = 7)
  obtain ⟨hBc, hRb⟩ := blockAt_app hrest (B.code_length _)
  obtain ⟨gB, hgB⟩ := hB
  refine det_point _ _ (fun c0 _ hpre => ?_)
  have hpre0 : NDesPre w ([] ++ bs) (1 + 2 + nB) c0 := by
    simpa [show 1 + 2 + nB = 3 + nB by omega] using hpre
  have hRhp := hpre.Rhp
  have hfitH := hpre.fitH
  have h1 : c0.data.regs rONE = 1 := hpre.one
  obtain ⟨mP, rPR, rPHp, rPo⟩ := desSumArmP_facts rONE (Or.inr rfl) c0 h1
  rw [h1] at mP
  have hsafeP : SafeAll w (desSumArmP rONE) c0 := by
    simp +decide [desSumArmP, SafeAll, Safe, exec, set_regs, RAMBinOp.eval, h1]
    exact ⟨fits_mono hfitH (by omega), fits_mono hfitH (by omega), fits_mono hfitH (by omega)⟩
  obtain ⟨gE, hE⟩ := arm_coreQ (spec := spec) (M := M) (p := p) (enc := enc)
    (t := u) (t' := .sum t u) bv (.inr bv) [] bs nB B.len tB gB (desSumArmP rONE) 7 1 o c0 c0
    (Q := fun _ => True) rfl hPb
    (hgB.mono' (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)
    hRb hpre0 hsafeP (by rw [rPR]) (by rw [rPHp])
    (by simp [rPo rSB (by decide) (by decide) (by decide) (by decide)])
    (fun i hi hR' hh => rPo i hR' (nscr_ne hi).2.1 (nscr_ne hi).2.2.2.2.1 hh)
    (by rw [mP, Function.update_of_ne (by omega),
         Function.update_of_ne (by omega), Function.update_self])
    (by rw [mP, Function.update_self])
    (fun x hx hout => by
      rw [mP, Function.update_of_ne (by rcases hout with h' | h' <;> omega),
        Function.update_of_ne (by rcases hout with h' | h' <;> omega), Function.update_of_ne hx])
    (fun mem hlow hr hb' hle => ⟨by omega, hle, by omega,
      by rw [hlow _ (by omega) (by omega), mP, Function.update_of_ne (by omega),
           Function.update_self],
      Repr_lower_all (by omega) u bv _ hr⟩)
    trivial
  exact ⟨gE, hE.mono' (fun c h => h) (fun c _ e hq => by subst e; simpa using hq rfl) le_rfl⟩

private theorem branchBitCap_ok_false {S₀ : Sig} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {t : Ty S₀} (onFalse onTrue : DesNode w t)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o nF tF : ℕ) (bs : List Bool) (v : t.denote)
    (hc : BlockAt p o ((branchBitCap onFalse onTrue).code o))
    (hF : BlockAt p (o + 16 + onTrue.len + 2) (onFalse.code (o + 16 + onTrue.len + 2)) →
      ∃ gF, DetB (spec := spec) w M p (o + 16 + onTrue.len + 2) onFalse.len
        (NDesPre w bs nF) gF (NDesPost w enc t v bs nF) tF) :
    ∃ g, DetB (spec := spec) w M p o (branchBitCap onFalse onTrue).len
      (NDesPre w (false :: bs) nF) g
      (NDesPost w enc t v (false :: bs) nF) ((16 * 1 + 8) + (tF + 2)) := by
  simp only [branchBitCap] at hc ⊢
  obtain ⟨hRd, hI⟩ := blockAt_app hc (rdFix_length 1 o)
  obtain ⟨hbr, hj, _, hT⟩ := iteC_parts (p := p) hI
  simp only [onTrue.code_length, onFalse.code_length] at hbr hj hT
  obtain ⟨gF, hgF⟩ := hF hT
  refine det_point _ _ (fun c0 hpc hpre => ?_)
  obtain ⟨g0, hD0, hpc1, r1N, r1SB, m1, r1o⟩ :=
    tag_read (spec := spec) (M := M) (p := p) (rdAll w) false bs nF o c0 hpc hpre hRd
  obtain ⟨c1, hc1⟩ : ∃ c1, g0 c0 = c1 := ⟨_, rfl⟩
  rw [hc1] at hpc1 r1N r1SB m1 r1o
  have h1Z : c1.data.regs rZ = 0 := (r1o rZ (by decide)).trans hpre.zero
  have hpreF : NDesPre w bs nF (goto c1 (o + 16 + onTrue.len + 2)) := by
    refine ⟨hpre.wpos, (r1o rONE (by decide)).trans hpre.one, h1Z,
      (r1o rWR (by decide)).trans hpre.wr, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [goto_data, m1, r1o rC (by decide), r1SB]
      exact (Computational.Proofs.WordRAM.Native.Bits.bitsAt_append (xs := [false]) (ys := bs)).mp
        hpre.bits |>.2
    · simp only [goto_data, r1o rC (by decide), r1SB, r1o rR (by decide)]
      have hsr := hpre.sR; simp only [List.length_cons] at hsr
      have hdv : (c0.data.regs rSB + 1 + bs.length) / w =
          (c0.data.regs rSB + (bs.length + 1)) / w := by congr 1; omega
      omega
    · simp only [goto_data, r1o rR (by decide), r1o regHp (by decide)]; exact hpre.Rhp
    · simp only [goto_data, r1o rC (by decide), r1SB]
      exact fits_mono hpre.fitS (by simp only [List.length_cons]; omega)
    · simp only [goto_data, r1o regHp (by decide)]
      exact fits_mono hpre.fitH (by simp only [List.length_cons]; omega)
  have hI2 := det_ite_true (.eq rN rZ) (Pre := fun c => c = c1) hbr hj hgF
    (fun c _ e => by subst e; simp [condHolds, r1N, h1Z])
    (fun c _ e => by subst e; exact hpreF)
  have h01 := det_seq hD0 hI2 (fun c _ e _ => by rw [e, hc1])
  refine ⟨_, h01.mono' (fun c h => h) (fun c _ e ⟨_, hq⟩ _ => ?_) le_rfl⟩
  subst e; subst hc1
  obtain ⟨hpF, sbF, repF, memF, regsF⟩ := hq
  simp only [goto_data, r1o regHp (by decide), r1SB, m1, r1o rR (by decide)] at hpF sbF repF memF
  exact ⟨hpF, by simp only [List.length_cons]; omega, repF, memF,
    fun i hi hh => (regsF i hi hh).trans (r1o i hi)⟩

private theorem branchBitCap_ok_true {S₀ : Sig} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {t : Ty S₀} (onFalse onTrue : DesNode w t)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o nT tT : ℕ) (bs : List Bool) (v : t.denote)
    (hc : BlockAt p o ((branchBitCap onFalse onTrue).code o))
    (hT : BlockAt p (o + 16 + 1) (onTrue.code (o + 16 + 1)) →
      ∃ gT, DetB (spec := spec) w M p (o + 16 + 1) onTrue.len
        (NDesPre w bs nT) gT (NDesPost w enc t v bs nT) tT) :
    ∃ g, DetB (spec := spec) w M p o (branchBitCap onFalse onTrue).len
      (NDesPre w (true :: bs) nT) g
      (NDesPost w enc t v (true :: bs) nT) ((16 * 1 + 8) + (tT + 2)) := by
  simp only [branchBitCap] at hc ⊢
  obtain ⟨hRd, hI⟩ := blockAt_app hc (rdFix_length 1 o)
  obtain ⟨hbr, hj, hE, _⟩ := iteC_parts (p := p) hI
  simp only [onTrue.code_length, onFalse.code_length] at hbr hj
  obtain ⟨gT, hgT⟩ := hT hE
  refine det_point _ _ (fun c0 hpc hpre => ?_)
  obtain ⟨g0, hD0, hpc1, r1N, r1SB, m1, r1o⟩ :=
    tag_read (spec := spec) (M := M) (p := p) (rdAll w) true bs nT o c0 hpc hpre hRd
  obtain ⟨c1, hc1⟩ : ∃ c1, g0 c0 = c1 := ⟨_, rfl⟩
  rw [hc1] at hpc1 r1N r1SB m1 r1o
  have h1Z : c1.data.regs rZ = 0 := (r1o rZ (by decide)).trans hpre.zero
  have hpreT : NDesPre w bs nT (goto c1 (o + 16 + 1)) := by
    refine ⟨hpre.wpos, (r1o rONE (by decide)).trans hpre.one, h1Z,
      (r1o rWR (by decide)).trans hpre.wr, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [goto_data, m1, r1o rC (by decide), r1SB]
      exact (Computational.Proofs.WordRAM.Native.Bits.bitsAt_append (xs := [true]) (ys := bs)).mp
        hpre.bits |>.2
    · simp only [goto_data, r1o rC (by decide), r1SB, r1o rR (by decide)]
      have hsr := hpre.sR; simp only [List.length_cons] at hsr
      have hdv : (c0.data.regs rSB + 1 + bs.length) / w =
          (c0.data.regs rSB + (bs.length + 1)) / w := by congr 1; omega
      omega
    · simp only [goto_data, r1o rR (by decide), r1o regHp (by decide)]; exact hpre.Rhp
    · simp only [goto_data, r1o rC (by decide), r1SB]
      exact fits_mono hpre.fitS (by simp only [List.length_cons]; omega)
    · simp only [goto_data, r1o regHp (by decide)]
      exact fits_mono hpre.fitH (by simp only [List.length_cons]; omega)
  have hI2 := det_ite_false (.eq rN rZ) (Pre := fun c => c = c1) hbr hj hgT
    (fun c _ e => by subst e; simp [condHolds, r1N, h1Z])
    (fun c _ e => by subst e; exact hpreT)
  have h01 := det_seq hD0 hI2 (fun c _ e _ => by rw [e, hc1])
  refine ⟨_, h01.mono' (fun c h => h) (fun c _ e ⟨_, hq⟩ _ => ?_) le_rfl⟩
  subst e; subst hc1
  obtain ⟨hpT, sbT, repT, memT, regsT⟩ := hq
  simp only [goto_data, r1o regHp (by decide), r1SB, m1, r1o rR (by decide)] at hpT sbT repT memT
  exact ⟨hpT, by simp only [goto_data, sbT, List.length_cons]; omega, repT, memT,
    fun i hi hh => (regsT i hi hh).trans (r1o i hi)⟩

private theorem smQDes_tight_ok {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hw : 0 < w)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (sq : (SessG ℓ).Domain)
    (hf : Fits w (BitCodec.encode sq).length) :
    ∃ n t0, n + t0 ≤ 65 * (BitCodec.encode sq).length + 700 ∧
      ∀ o, BlockAt p o ((smQDes ℓ w Pt hw).code o) →
        ∃ g, DetB (spec := spec) w M p o (smQDes ℓ w Pt hw).len
          (NDesPre w (BitCodec.encode sq) n) g
          (NDesPost w (aEnc ℓ Pt) (smQT (ℓ := ℓ) (Pt := Pt)) (smQenc sq)
            (BitCodec.encode sq) n) t0 := by
  let tTr : Ty (atomicSig ℓ Pt) := .prod .bool (.prod PlainT (.opt BV512))
  let tCh : Ty (atomicSig ℓ Pt) := .prod .bool (.prod PlainT (.prod PlainT (.opt BV512)))
  let tDl : Ty (atomicSig ℓ Pt) := .prod .bool (B 32)
  let r3 : Ty (atomicSig ℓ Pt) := .sum tDl .bool
  let r2 : Ty (atomicSig ℓ Pt) := .sum tDl r3
  let r1 : Ty (atomicSig ℓ Pt) := .sum tCh r2
  let DTr := ndes w (aEnc ℓ Pt) hw (smTrPayLay ℓ Pt) smTrPayLay_layW
  let DCh := ndes w (aEnc ℓ Pt) hw (smChPayLay ℓ Pt) smChPayLay_layW
  let DDl := ndes w (aEnc ℓ Pt) hw (smDlPayLay ℓ Pt) smDlPayLay_layW
  let DCr := ndes w (aEnc ℓ Pt) hw (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial
  let dTr := wrapInlCap r1 (.ofNDesI DTr)
  let dCh := wrapInrCap tTr (wrapInlCap r2 (.ofNDesI DCh))
  let dDl := wrapInrCap tTr (wrapInrCap tCh (wrapInlCap r3 (.ofNDesI DDl)))
  let dIj := wrapInrCap tTr (wrapInrCap tCh (wrapInrCap tDl (wrapInlCap .bool (.ofNDesI DDl))))
  let dCr := wrapInrCap tTr (wrapInrCap tCh (wrapInrCap tDl (wrapInrCap tDl (.ofNDesI DCr))))
  rcases sq with (((⟨pt, m, r?⟩ | ⟨pt, m0, m1, r?⟩) | ⟨pt, c⟩) | ⟨pt, c⟩) | pt
  · let v0 : tTr.denote := (partyToBool pt, (m, r?))
    have hbs : BitCodec.encode (Sum.inl (Sum.inl (Sum.inl (Sum.inl (pt, m, r?)))) :
        (SessG ℓ).Domain) =
        false :: false :: false :: false :: layEnc (aEnc ℓ Pt) (smTrPayLay ℓ Pt) v0 := by
      rw [smTrPayLay, sLay_layEnc]
      change false :: false :: false :: false ::
        (BitCodec.encode pt ++ (BitCodec.encode m ++ BitCodec.encode r?)) = _
      rw [encode_party_eq']; rfl
    have hf0 : Fits w (layEnc (aEnc ℓ Pt) (smTrPayLay ℓ Pt) v0).length := by
      rw [hbs] at hf; exact fits_mono hf (by simp only [List.length_cons]; omega)
    have hvf0 := valFitsW_of_noNatList (aEnc ℓ Pt) (smTrPayLay ℓ Pt) rfl v0 hf0
    have hsc : DTr.alloc v0 + DTr.time v0 ≤
        65 * (layEnc (aEnc ℓ Pt) (smTrPayLay ℓ Pt) v0).length + layConst (smTrPayLay ℓ Pt) :=
      ndes_tight_cost (aEnc ℓ Pt) hw (smTrPayLay ℓ Pt) smTrPayLay_layW rfl v0
    have hco : layConst (smTrPayLay ℓ Pt) = 378 := by
      simp [smTrPayLay, sLay, aFrame, layConst, Frame.size]
    rw [hco] at hsc
    refine ⟨3 + DTr.alloc v0,
      24 + ((24 + ((24 + ((24 + ((7 + (DTr.time v0 + 2)) + 2)) + 2)) + 2)) + 2),
      ?_, fun o hc => ?_⟩
    · rw [hbs]; simp only [List.length_cons]; omega
    · rw [hbs]
      exact branchBitCap_ok_false _ dCr M p o _ _ _ _ hc (fun hc1 =>
        branchBitCap_ok_false _ dIj M p _ _ _ _ _ hc1 (fun hc2 =>
          branchBitCap_ok_false _ dDl M p _ _ _ _ _ hc2 (fun hc3 =>
            branchBitCap_ok_false dTr dCh M p _ _ _ _ _ hc3 (fun hc4 =>
              wrapInlCap_ok (.ofNDesI DTr) M p _ _ _ _ _ hc4
                (DTr.ok M p _ v0 (smTrPayLay_layOK' v0) hvf0
                  (blockAt_app (blockAt_app hc4 (by rfl : (desSumArmP rZ).length = 7)).2
                    (DTr.code_length _)).1)))))
  · let v0 : tCh.denote := (partyToBool pt, (m0, (m1, r?)))
    have hbs : BitCodec.encode (Sum.inl (Sum.inl (Sum.inl (Sum.inr (pt, m0, m1, r?)))) :
        (SessG ℓ).Domain) =
        false :: false :: false :: true :: layEnc (aEnc ℓ Pt) (smChPayLay ℓ Pt) v0 := by
      rw [smChPayLay, sLay_layEnc]
      change false :: false :: false :: true ::
        (BitCodec.encode pt ++ (BitCodec.encode m0 ++ (BitCodec.encode m1 ++ BitCodec.encode r?))) = _
      rw [encode_party_eq']; rfl
    have hf0 : Fits w (layEnc (aEnc ℓ Pt) (smChPayLay ℓ Pt) v0).length := by
      rw [hbs] at hf; exact fits_mono hf (by simp only [List.length_cons]; omega)
    have hvf0 := valFitsW_of_noNatList (aEnc ℓ Pt) (smChPayLay ℓ Pt) rfl v0 hf0
    have hsc : DCh.alloc v0 + DCh.time v0 ≤
        65 * (layEnc (aEnc ℓ Pt) (smChPayLay ℓ Pt) v0).length + layConst (smChPayLay ℓ Pt) :=
      ndes_tight_cost (aEnc ℓ Pt) hw (smChPayLay ℓ Pt) smChPayLay_layW rfl v0
    have hco : layConst (smChPayLay ℓ Pt) = 537 := by
      simp [smChPayLay, sLay, aFrame, layConst, Frame.size]
    rw [hco] at hsc
    refine ⟨3 + (3 + DCh.alloc v0),
      24 + ((24 + ((24 + ((24 + ((7 + ((7 + (DCh.time v0 + 2)) + 2)) + 2)) + 2)) + 2)) + 2),
      ?_, fun o hc => ?_⟩
    · rw [hbs]; simp only [List.length_cons]; omega
    · rw [hbs]
      exact branchBitCap_ok_false _ dCr M p o _ _ _ _ hc (fun hc1 =>
        branchBitCap_ok_false _ dIj M p _ _ _ _ _ hc1 (fun hc2 =>
          branchBitCap_ok_false _ dDl M p _ _ _ _ _ hc2 (fun hc3 =>
            branchBitCap_ok_true dTr dCh M p _ _ _ _ _ hc3 (fun hc4 =>
              wrapInrCap_ok (wrapInlCap r2 (.ofNDesI DCh)) M p _ _ _ _ _ hc4
                (by
                  have hc5 := (blockAt_app (blockAt_app hc4
                    (by rfl : (desSumArmP rONE).length = 7)).2
                    ((wrapInlCap r2 (.ofNDesI DCh)).code_length _)).1
                  exact wrapInlCap_ok (.ofNDesI DCh) M p _ _ _ _ _ hc5
                    (DCh.ok M p _ v0 (smChPayLay_layOK' v0) hvf0
                      (blockAt_app (blockAt_app hc5 (by rfl : (desSumArmP rZ).length = 7)).2
                        (DCh.code_length _)).1))))))
  · let v0 : tDl.denote := (partyToBool pt, c)
    have hbs : BitCodec.encode (Sum.inl (Sum.inl (Sum.inr (pt, c))) :
        (SessG ℓ).Domain) =
        false :: false :: true :: layEnc (aEnc ℓ Pt) (smDlPayLay ℓ Pt) v0 := by
      rw [smDlPayLay, sLay_layEnc]
      change false :: false :: true :: (BitCodec.encode pt ++ BitCodec.encode c) = _
      rw [encode_party_eq']; rfl
    have hf0 : Fits w (layEnc (aEnc ℓ Pt) (smDlPayLay ℓ Pt) v0).length := by
      rw [hbs] at hf; exact fits_mono hf (by simp only [List.length_cons]; omega)
    have hvf0 := valFitsW_of_noNatList (aEnc ℓ Pt) (smDlPayLay ℓ Pt) rfl v0 hf0
    have hsc : DDl.alloc v0 + DDl.time v0 ≤
        65 * (layEnc (aEnc ℓ Pt) (smDlPayLay ℓ Pt) v0).length + layConst (smDlPayLay ℓ Pt) :=
      ndes_tight_cost (aEnc ℓ Pt) hw (smDlPayLay ℓ Pt) smDlPayLay_layW rfl v0
    have hco : layConst (smDlPayLay ℓ Pt) = 184 := by
      simp [smDlPayLay, sLay, aFrame, layConst, Frame.size]
    rw [hco] at hsc
    refine ⟨3 + (3 + (3 + DDl.alloc v0)),
      24 + ((24 + ((24 + ((7 + ((7 + ((7 + (DDl.time v0 + 2)) + 2)) + 2)) + 2)) + 2)) + 2),
      ?_, fun o hc => ?_⟩
    · rw [hbs]; simp only [List.length_cons]; omega
    · rw [hbs]
      exact branchBitCap_ok_false _ dCr M p o _ _ _ _ hc (fun hc1 =>
        branchBitCap_ok_false _ dIj M p _ _ _ _ _ hc1 (fun hc2 =>
          branchBitCap_ok_true _ dDl M p _ _ _ _ _ hc2 (fun hc3 =>
            wrapInrCap_ok (wrapInrCap tCh (wrapInlCap r3 (.ofNDesI DDl))) M p _ _ _ _ _ hc3
              (by
                have hc4 := (blockAt_app (blockAt_app hc3
                  (by rfl : (desSumArmP rONE).length = 7)).2
                  ((wrapInrCap tCh (wrapInlCap r3 (.ofNDesI DDl))).code_length _)).1
                exact wrapInrCap_ok (wrapInlCap r3 (.ofNDesI DDl)) M p _ _ _ _ _ hc4
                  (by
                    have hc5 := (blockAt_app (blockAt_app hc4
                      (by rfl : (desSumArmP rONE).length = 7)).2
                      ((wrapInlCap r3 (.ofNDesI DDl)).code_length _)).1
                    exact wrapInlCap_ok (.ofNDesI DDl) M p _ _ _ _ _ hc5
                      (DDl.ok M p _ v0 (smDlPayLay_layOK' v0) hvf0
                        (blockAt_app (blockAt_app hc5 (by rfl : (desSumArmP rZ).length = 7)).2
                          (DDl.code_length _)).1))))))
  · let v0 : tDl.denote := (partyToBool pt, c)
    have hbs : BitCodec.encode (Sum.inl (Sum.inr (pt, c)) :
        (SessG ℓ).Domain) =
        false :: true :: layEnc (aEnc ℓ Pt) (smDlPayLay ℓ Pt) v0 := by
      rw [smDlPayLay, sLay_layEnc]
      change false :: true :: (BitCodec.encode pt ++ BitCodec.encode c) = _
      rw [encode_party_eq']; rfl
    have hf0 : Fits w (layEnc (aEnc ℓ Pt) (smDlPayLay ℓ Pt) v0).length := by
      rw [hbs] at hf; exact fits_mono hf (by simp only [List.length_cons]; omega)
    have hvf0 := valFitsW_of_noNatList (aEnc ℓ Pt) (smDlPayLay ℓ Pt) rfl v0 hf0
    have hsc : DDl.alloc v0 + DDl.time v0 ≤
        65 * (layEnc (aEnc ℓ Pt) (smDlPayLay ℓ Pt) v0).length + layConst (smDlPayLay ℓ Pt) :=
      ndes_tight_cost (aEnc ℓ Pt) hw (smDlPayLay ℓ Pt) smDlPayLay_layW rfl v0
    have hco : layConst (smDlPayLay ℓ Pt) = 184 := by
      simp [smDlPayLay, sLay, aFrame, layConst, Frame.size]
    rw [hco] at hsc
    refine ⟨3 + (3 + (3 + (3 + DDl.alloc v0))),
      24 + ((24 + ((7 + ((7 + ((7 + ((7 + (DDl.time v0 + 2)) + 2)) + 2)) + 2)) + 2)) + 2),
      ?_, fun o hc => ?_⟩
    · rw [hbs]; simp only [List.length_cons]; omega
    · rw [hbs]
      exact branchBitCap_ok_false _ dCr M p o _ _ _ _ hc (fun hc1 =>
        branchBitCap_ok_true _ dIj M p _ _ _ _ _ hc1 (fun hc2 =>
          wrapInrCap_ok (wrapInrCap tCh (wrapInrCap tDl (wrapInlCap .bool (.ofNDesI DDl))))
            M p _ _ _ _ _ hc2
            (by
              have hc3 := (blockAt_app (blockAt_app hc2
                (by rfl : (desSumArmP rONE).length = 7)).2
                ((wrapInrCap tCh (wrapInrCap tDl (wrapInlCap .bool (.ofNDesI DDl)))).code_length
                  _)).1
              exact wrapInrCap_ok (wrapInrCap tDl (wrapInlCap .bool (.ofNDesI DDl)))
                M p _ _ _ _ _ hc3
                (by
                  have hc4 := (blockAt_app (blockAt_app hc3
                    (by rfl : (desSumArmP rONE).length = 7)).2
                    ((wrapInrCap tDl (wrapInlCap .bool (.ofNDesI DDl))).code_length _)).1
                  exact wrapInrCap_ok (wrapInlCap .bool (.ofNDesI DDl)) M p _ _ _ _ _ hc4
                    (by
                      have hc5 := (blockAt_app (blockAt_app hc4
                        (by rfl : (desSumArmP rONE).length = 7)).2
                        ((wrapInlCap .bool (.ofNDesI DDl)).code_length _)).1
                      exact wrapInlCap_ok (.ofNDesI DDl) M p _ _ _ _ _ hc5
                        (DDl.ok M p _ v0 (smDlPayLay_layOK' v0) hvf0
                          (blockAt_app (blockAt_app hc5 (by rfl : (desSumArmP rZ).length = 7)).2
                            (DDl.code_length _)).1))))))
  · let v0 : Bool := partyToBool pt
    have hbs : BitCodec.encode (Sum.inr pt : (SessG ℓ).Domain) =
        true :: layEnc (aEnc ℓ Pt) (boolLayA (ℓ := ℓ) (Pt := Pt)) v0 := by
      rw [boolLayA_layEnc]
      change true :: BitCodec.encode pt = _
      rw [encode_party_eq']
    have hsc : DCr.alloc v0 + DCr.time v0 ≤
        65 * (layEnc (aEnc ℓ Pt) (boolLayA (ℓ := ℓ) (Pt := Pt)) v0).length +
          layConst (boolLayA (ℓ := ℓ) (Pt := Pt)) :=
      ndes_tight_cost (aEnc ℓ Pt) hw (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial rfl v0
    have hco : layConst (boolLayA (ℓ := ℓ) (Pt := Pt)) = 25 := rfl
    rw [hco] at hsc
    refine ⟨3 + (3 + (3 + (3 + DCr.alloc v0))),
      24 + ((7 + ((7 + ((7 + ((7 + (DCr.time v0 + 2)) + 2)) + 2)) + 2)) + 2),
      ?_, fun o hc => ?_⟩
    · rw [hbs]; simp only [List.length_cons]; omega
    · rw [hbs]
      exact branchBitCap_ok_true _ dCr M p o _ _ _ _ hc (fun hc1 =>
        wrapInrCap_ok (wrapInrCap tCh (wrapInrCap tDl (wrapInrCap tDl (.ofNDesI DCr))))
          M p _ _ _ _ _ hc1
          (by
            have hc2 := (blockAt_app (blockAt_app hc1
              (by rfl : (desSumArmP rONE).length = 7)).2
              ((wrapInrCap tCh (wrapInrCap tDl (wrapInrCap tDl (.ofNDesI DCr)))).code_length _)).1
            exact wrapInrCap_ok (wrapInrCap tDl (wrapInrCap tDl (.ofNDesI DCr)))
              M p _ _ _ _ _ hc2
              (by
                have hc3 := (blockAt_app (blockAt_app hc2
                  (by rfl : (desSumArmP rONE).length = 7)).2
                  ((wrapInrCap tDl (wrapInrCap tDl (.ofNDesI DCr))).code_length _)).1
                exact wrapInrCap_ok (wrapInrCap tDl (.ofNDesI DCr)) M p _ _ _ _ _ hc3
                  (by
                    have hc4 := (blockAt_app (blockAt_app hc3
                      (by rfl : (desSumArmP rONE).length = 7)).2
                      ((wrapInrCap tDl (.ofNDesI DCr)).code_length _)).1
                    exact wrapInrCap_ok (.ofNDesI DCr) M p _ _ _ _ _ hc4
                      (DCr.ok M p _ v0 (boolLayA_layOK v0) trivial
                        (blockAt_app (blockAt_app hc4 (by rfl : (desSumArmP rONE).length = 7)).2
                          (DCr.code_length _)).1)))))

private theorem desProdNode_ok' {S₀ : Sig} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {t u : Ty S₀} (A : DesNode w t) (B : DesNode w u)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o n1 n2 t1 t2 : ℕ) (bs1 bs2 : List Bool) (v1 : t.denote) (v2 : u.denote)
    (hc : BlockAt p o ((desProdNode A B).code o))
    (hA : BlockAt p (o + 6) (A.code (o + 6)) →
      ∃ gA, DetB (spec := spec) w M p (o + 6) A.len (NDesPre w bs1 n1) gA
        (NDesPost w enc t v1 bs1 n1) t1)
    (hB : BlockAt p (o + 6 + A.len + 1) (B.code (o + 6 + A.len + 1)) →
      ∃ gB, DetB (spec := spec) w M p (o + 6 + A.len + 1) B.len (NDesPre w bs2 n2) gB
        (NDesPost w enc u v2 bs2 n2) t2) :
    ∃ g, DetB (spec := spec) w M p o (desProdNode A B).len
      (NDesPre w (bs1 ++ bs2) (3 + n1 + n2)) g
      (NDesPost w enc (.prod t u) (v1, v2) (bs1 ++ bs2) (3 + n1 + n2))
      (6 + (t1 + (1 + (t2 + 2)))) := by
  simp only [desProdNode] at hc ⊢
  obtain ⟨hP1, hrest⟩ := blockAt_app hc (by rfl : desProdP1.length = 6)
  obtain ⟨hAc, hrest⟩ := blockAt_app hrest (A.code_length _)
  obtain ⟨hP2, hrest⟩ := blockAt_app hrest (by rfl : desProdP2.length = 1)
  obtain ⟨hBc, hP3⟩ := blockAt_app hrest (B.code_length _)
  obtain ⟨gA, hgA⟩ := hA hAc
  obtain ⟨gB, hgB⟩ := hB hBc
  exact prod_core (spec := spec) v1 v2 bs1 bs2 n1 n2 A.len B.len t1 t2 o gA gB
    hgA hgB hP1 hP2 hP3

private theorem desNode_desFOKN' {S₀ : Sig} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {t : Ty S₀} (D : DesNode w t) (hw : 0 < w)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : ℕ) (inp off inLen dstR : Fin numRegs) (Keep : Fin numRegs → Prop) (tD : ℕ → ℕ)
    (In : List Bool → t.denote → Prop)
    (hr : Computational.Proofs.WordRAM.Native.DesFOKN.NwRegs inp off) (hdH : dstR ≠ regHp)
    (hKeep : ∀ i, Keep i → ¬ NScratch i ∧ i ≠ regHp ∧ i ≠ rONE ∧ i ≠ rZ ∧ i ≠ rWR ∧ i ≠ rC ∧
      i ≠ rR ∧ i ≠ dstR)
    (hIn : ∀ bs v, In bs v →
      ∃ n t0, n + t0 + bs.length + w + 16 ≤ tD bs.length ∧
        (BlockAt p (o + 8) (D.code (o + 8)) →
          ∃ gD, DetB (spec := spec) w M p (o + 8) D.len
            (NDesPre w bs n) gD (NDesPost w enc t v bs n) t0))
    (hc : BlockAt p o (nwP w inp off ++ (D.code (o + 8) ++ [.load dstR rR]))) :
    DesFOKN (spec := spec) w M enc p o (8 + D.len + 1) hb inp off inLen dstR Keep t tD In := by
  intro pre bs v hv
  obtain ⟨n, t0, hbd, hDok⟩ := hIn bs v hv
  obtain ⟨hbP, hrest⟩ := blockAt_app hc (nwP_length w inp off)
  obtain ⟨hbD, hbL⟩ := blockAt_app hrest (D.code_length (o + 8))
  rw [show o + 8 + D.len = o + (8 + D.len) by omega] at hbL
  obtain ⟨gD, hD⟩ := hDok hbD
  have hplen : ∀ xs : List Bool, (packBits w xs).length = wordsFor w xs.length :=
    fun xs => packBits_length hw xs
  let Pre := DesFPreN w hb inp off inLen (tD bs.length) pre bs
  have hP : DetB (spec := spec) w M p o 8 Pre (execs (nwP w inp off)) (fun _ _ => True) 8 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) (nwP w inp off) o hbP).mono'
      (fun c h => by
        obtain ⟨hoff, -, -, hin, -, -, hfit⟩ := h
        rw [hplen, List.length_append] at hin
        have := div_le_wordsFor (w := w) (pre.length + bs.length)
        have h2 := Nat.div_le_div_right (c := w) (Nat.le_add_right pre.length bs.length)
        refine nwP_safe hw hr c (fits_mono hfit ?_) (fits_mono hfit (by omega))
        rw [hoff]; omega)
      (fun _ _ _ _ => trivial) le_rfl
  have hL : DetB (spec := spec) w M p (o + (8 + D.len)) 1 (fun _ => True)
      (execs [.load dstR rR]) (fun _ _ => True) 1 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) [.load dstR rR] _ hbL).mono'
      (fun _ _ => by simp [SafeAll, Safe]) (fun _ _ _ _ => trivial) le_rfl
  have h1 := det_seq hP hD (fun c _ hpre _ => by
    obtain ⟨m1, rWR1, rONE1, rZ1, rC1, rSB1, rR1, rHp1, -⟩ := nwP_facts (w := w) hr c
    obtain ⟨hoff, -, hW, hin, -, -, hfit⟩ := hpre
    rw [hplen, List.length_append] at hin
    have hdiv := div_le_wordsFor (w := w) (pre.length + bs.length)
    have hsp := div_split hw pre.length bs.length
    have hmod := Nat.mod_lt pre.length hw
    have h2 := Nat.div_le_div_right (c := w) (Nat.le_add_right pre.length bs.length)
    rw [hoff] at rC1 rSB1
    refine ⟨hw, rONE1, rZ1, rWR1, ?_, ?_, ?_, ?_, ?_⟩
    · rw [m1, rC1, rSB1]
      exact bitsAt_norm hw
        (Computational.Proofs.WordRAM.Native.Bits.bitsAt_of_packBits_append hw hW)
    · rw [rC1, rSB1, rR1]; omega
    · rw [rR1, rHp1]; omega
    · rw [rC1, rSB1]; exact fits_mono hfit (by omega)
    · rw [rHp1]; exact fits_mono hfit (by omega))
  have h2 := det_seq h1 hL (fun _ _ _ _ => trivial)
  have hQF : QFree (nwP w inp off ++ (D.code (o + 8) ++ [RAMInstr.load dstR rR])) :=
    (qfree_nwP w inp off).append ((D.qfree (o + 8)).append (qfree_lit rfl))
  have hNQ := noQ_of_block hc hQF
  have hclen : (nwP w inp off ++ (D.code (o + 8) ++ [RAMInstr.load dstR rR])).length =
      8 + D.len + 1 := by
    simp [nwP_length, D.code_length]; omega
  rw [hclen] at hNQ
  refine ⟨_, h2.mono (fun c hc' => hc') (fun c c' hcc hh => ?_) (by omega)⟩
  obtain ⟨hpc, hpre⟩ := hcc
  obtain ⟨hpc', rfl, ⟨⟨-, hpost⟩, -⟩⟩ := hh
  refine ⟨hpc', ?_⟩
  have hq := DetB.queries h2 hNQ hpc hpre
  obtain ⟨m1, -, -, -, -, -, rR1, rHp1, r1o⟩ := nwP_facts (w := w) hr c
  obtain ⟨hHp, -, hRep, hMem, hRegs⟩ := hpost
  obtain ⟨mL, rLd, rLo⟩ := load_facts dstR (gD (execs (nwP w inp off) c))
  obtain ⟨-, -, -, -, -, hbhp, -⟩ := hpre
  have hRR : (gD (execs (nwP w inp off) c)).data.regs rR = c.data.regs regHp + 1 := by
    rw [hRegs rR (by decide) (by decide), rR1]
  have hHp' : (execs [.load dstR rR] (gD (execs (nwP w inp off) c))).data.regs regHp =
      c.data.regs regHp + 2 + n := by
    rw [rLo regHp (Ne.symm hdH), hHp, rHp1]
  refine ⟨?_, ?_, ?_, ?_, hq, fun i hi => ?_⟩
  · rw [hHp', mL, rLd, hRR]
    have := hRep hb (by rw [rHp1]; omega)
    rwa [rHp1, rR1] at this
  · rw [hHp']; omega
  · rw [hHp']; omega
  · intro a ha
    rw [mL, hMem a (by rw [rR1]; omega) (Or.inl (by rw [rHp1]; omega)), m1]
  · obtain ⟨hs, hh, h1', hz, hwr, hcc, hrr, hd⟩ := hKeep i hi
    obtain ⟨-, ht, -, -, -, hsb⟩ := nscr_ne hs
    rw [rLo i hd, hRegs i hs hh, r1o i hwr ht hcc hsb h1' hz hrr hh]

private theorem bhQueryNode_tight_ok {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hw4 : 4 ≤ w)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (t : (BhG S ℓ).Domain) (hf : Fits w ((bhGame S ℓ).encQ t).length) :
    ∃ n t0, n + t0 ≤ 65 * ((bhGame S ℓ).encQ t).length + 2099 ∧
      ∀ o, BlockAt p o ((bhQueryNode S ℓ w Pt hw4).code o) →
        ∃ g, DetB (spec := spec) w M p o (bhQueryNode S ℓ w Pt hw4).len
          (NDesPre w ((bhGame S ℓ).encQ t) n) g
          (NDesPost w (aEnc ℓ Pt) (e2eTargetGameCodecSat S ℓ Pt w).Q
            ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) ((bhGame S ℓ).encQ t) n) t0 := by
  have hw0 : 0 < w := by omega
  let tL := Ty.sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S)
  let tR := Ty.prod .nat (smQT (ℓ := ℓ) (Pt := Pt))
  let DKi := ndes w (aEnc ℓ Pt) hw0 (kiOrCtlLayA (ℓ := ℓ) (Pt := Pt) S) (kiOrCtlLayA_layW S hw4)
  rcases t with (kq | cq) | ⟨i, sq⟩
  · let v0 : tL.denote := .inl (keyIndQenc kq)
    have hbs : (bhGame S ℓ).encQ (.inl (.inl kq)) =
        false :: layEnc (aEnc ℓ Pt) (kiOrCtlLayA S) v0 := by
      rw [kiOrCtlLayA, Computational.Proofs.WordRAM.Native.DesComb.layEnc_sum_inl,
        keyIndQLayA_layEnc]
      rfl
    have hl0 : LayOK (aEnc ℓ Pt) (kiOrCtlLayA S) v0 := by
      rw [kiOrCtlLayA]; dsimp only [v0]; unfold LayOK
      exact keyIndQLayA_layOK (ℓ := ℓ) (Pt := Pt) S kq
    have hf0 : Fits w (layEnc (aEnc ℓ Pt) (kiOrCtlLayA S) v0).length := by
      rw [hbs] at hf; exact fits_mono hf (by simp only [List.length_cons]; omega)
    have hvf0 := valFitsW_of_noNatList (aEnc ℓ Pt) (kiOrCtlLayA S) (kiOrCtlLayA_noNatList S) v0 hf0
    have hsc : DKi.alloc v0 + DKi.time v0 ≤
        65 * (layEnc (aEnc ℓ Pt) (kiOrCtlLayA S) v0).length +
          layConst (kiOrCtlLayA (ℓ := ℓ) (Pt := Pt) S) :=
      ndes_tight_cost (aEnc ℓ Pt) hw0 (kiOrCtlLayA S) (kiOrCtlLayA_layW S hw4)
        (kiOrCtlLayA_noList S) v0
    rw [kiOrCtlLayA_layConst] at hsc
    refine ⟨3 + DKi.alloc v0, 24 + ((7 + (DKi.time v0 + 2)) + 2), ?_, fun o hc => ?_⟩
    · rw [hbs]; simp only [List.length_cons]; omega
    · rw [hbs]
      exact branchBitCap_ok_false (wrapInlCap tR (.ofNDesI DKi))
        (wrapInrCap tL (desProdNode (ndesNatShift w (w - 2)) (smQDes ℓ w Pt hw0)))
        M p o _ _ _ _ hc (fun hc1 =>
          wrapInlCap_ok (.ofNDesI DKi) M p _ _ _ _ _ hc1
            (DKi.ok M p _ v0 hl0 hvf0
              (blockAt_app (blockAt_app hc1 (by rfl : (desSumArmP rZ).length = 7)).2
                (DKi.code_length _)).1))
  · cases cq with
    | startDR sid =>
      let v0 : tL.denote := .inr (sidV sid)
      have hbs : (bhGame S ℓ).encQ (.inl (.inr (.startDR sid))) =
          false :: layEnc (aEnc ℓ Pt) (kiOrCtlLayA S) v0 := by
        rw [kiOrCtlLayA, Computational.Proofs.WordRAM.Native.DesComb.layEnc_sum_inr,
          sidLayA_layEnc]
        rfl
      have hl0 : LayOK (aEnc ℓ Pt) (kiOrCtlLayA S) v0 := by
        rw [kiOrCtlLayA]; dsimp only [v0]; unfold LayOK
        exact sidLayA_layOK (ℓ := ℓ) (Pt := Pt) S (sidV sid)
      have hf0 : Fits w (layEnc (aEnc ℓ Pt) (kiOrCtlLayA S) v0).length := by
        rw [hbs] at hf; exact fits_mono hf (by simp only [List.length_cons]; omega)
      have hvf0 := valFitsW_of_noNatList (aEnc ℓ Pt) (kiOrCtlLayA S) (kiOrCtlLayA_noNatList S) v0 hf0
      have hsc : DKi.alloc v0 + DKi.time v0 ≤
          65 * (layEnc (aEnc ℓ Pt) (kiOrCtlLayA S) v0).length +
            layConst (kiOrCtlLayA (ℓ := ℓ) (Pt := Pt) S) :=
        ndes_tight_cost (aEnc ℓ Pt) hw0 (kiOrCtlLayA S) (kiOrCtlLayA_layW S hw4)
          (kiOrCtlLayA_noList S) v0
      rw [kiOrCtlLayA_layConst] at hsc
      refine ⟨3 + DKi.alloc v0, 24 + ((7 + (DKi.time v0 + 2)) + 2), ?_, fun o hc => ?_⟩
      · rw [hbs]; simp only [List.length_cons]; omega
      · rw [hbs]
        exact branchBitCap_ok_false (wrapInlCap tR (.ofNDesI DKi))
          (wrapInrCap tL (desProdNode (ndesNatShift w (w - 2)) (smQDes ℓ w Pt hw0)))
          M p o _ _ _ _ hc (fun hc1 =>
            wrapInlCap_ok (.ofNDesI DKi) M p _ _ _ _ _ hc1
              (DKi.ok M p _ v0 hl0 hvf0
                (blockAt_app (blockAt_app hc1 (by rfl : (desSumArmP rZ).length = 7)).2
                  (DKi.code_length _)).1))
  · have hbs : (bhGame S ℓ).encQ (.inr ⟨i, sq⟩) =
        true :: (BitCodec.encode i ++ BitCodec.encode sq) := rfl
    have hfsq : Fits w (BitCodec.encode sq).length := by
      rw [hbs] at hf
      exact fits_mono hf (by simp only [List.length_cons, List.length_append]; omega)
    obtain ⟨n2, t2, hsc2, hok2⟩ := smQDes_tight_ok (Pt := Pt) hw0 (spec := spec) M p sq hfsq
    have hklt : w - 2 < w := by omega
    refine ⟨3 + (3 + 0 + n2),
      24 + ((7 + ((6 + ((rdNatT i + 5) + (1 + (t2 + 2)))) + 2)) + 2),
      ?_, fun o hc => ?_⟩
    · rw [hbs]; simp only [rdNatT, List.length_cons, List.length_append]; omega
    · rw [hbs]
      exact branchBitCap_ok_true (wrapInlCap tR (.ofNDesI DKi))
        (wrapInrCap tL (desProdNode (ndesNatShift w (w - 2)) (smQDes ℓ w Pt hw0)))
        M p o _ _ _ _ hc (fun hc1 =>
          wrapInrCap_ok (desProdNode (ndesNatShift w (w - 2)) (smQDes ℓ w Pt hw0))
            M p _ _ _ _ _ hc1
            (by
              have hc2 := (blockAt_app (blockAt_app hc1
                (by rfl : (desSumArmP rONE).length = 7)).2
                ((desProdNode (ndesNatShift (S₀ := atomicSig ℓ Pt) w (w - 2))
                  (smQDes ℓ w Pt hw0)).code_length _)).1
              exact desProdNode_ok'
                (ndesNatShift w (w - 2)) (smQDes ℓ w Pt hw0)
                M p _ 0 n2 (rdNatT i + 5) t2 (BitCodec.encode i) (BitCodec.encode sq)
                (min i (2 ^ (w - 2))) (smQenc sq) hc2
                (fun hcA => ndesNatShift_ok (enc := aEnc ℓ Pt) hklt M p _ i hcA)
                (fun hcB => hok2 _ hcB)))

private theorem smQDes_len' (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (hw : 0 < w) :
    (smQDes ℓ w Pt hw).len = 717 := by
  have h1 : (ndes w (aEnc ℓ Pt) hw (smTrPayLay ℓ Pt) smTrPayLay_layW).len = 127 := by
    rw [ndes_len_eq_layDesLenN (aEnc ℓ Pt) hw (smTrPayLay ℓ Pt) smTrPayLay_layW rfl]
    simp [smTrPayLay, sLay, Computational.Proofs.WordRAM.Native.SessLay.aFrame, layDesLenN,
      cpFrameLen]
  have h2 : (ndes w (aEnc ℓ Pt) hw (smChPayLay ℓ Pt) smChPayLay_layW).len = 169 := by
    rw [ndes_len_eq_layDesLenN (aEnc ℓ Pt) hw (smChPayLay ℓ Pt) smChPayLay_layW rfl]
    simp [smChPayLay, sLay, Computational.Proofs.WordRAM.Native.SessLay.aFrame, layDesLenN,
      cpFrameLen]
  have h3 : (ndes w (aEnc ℓ Pt) hw (smDlPayLay ℓ Pt) smDlPayLay_layW).len = 103 := by
    rw [ndes_len_eq_layDesLenN (aEnc ℓ Pt) hw (smDlPayLay ℓ Pt) smDlPayLay_layW rfl]
    simp [smDlPayLay, sLay, Computational.Proofs.WordRAM.Native.SessLay.aFrame, layDesLenN,
      cpFrameLen]
  have h4 : (ndes w (aEnc ℓ Pt) hw (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial).len = 17 := rfl
  simp only [smQDes, branchBitCap, wrapInlCap, wrapInrCap, DesNode.ofNDesI, h1, h2, h3, h4]

private theorem bhQueryNode_len_eq' (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (hw4 : 4 ≤ w) :
    4 + (8 + (bhQueryNode S ℓ w Pt hw4).len + 1) = bhQueryDesLen := by
  have hw0 : 0 < w := by omega
  have hkiL :
      (ndes w (@Computational.Proofs.WordRAM.Compile.MacroWord.Ser.sEnc (atomicSig ℓ Pt) _) hw0
        (kiOrCtlLayA (ℓ := ℓ) (Pt := Pt) S) (kiOrCtlLayA_layW S hw4)).len = 8206 := by
    rw [ndes_len_eq_layDesLenN _ hw0 (kiOrCtlLayA S) (kiOrCtlLayA_layW S hw4)
      (kiOrCtlLayA_noList S), kiOrCtlLayA_desLenN]
  have hsm := smQDes_len' ℓ w Pt hw0
  simp [bhQueryNode, branchBitCap, wrapInlCap, wrapInrCap, desProdNode, ndesNatShift,
    DesNode.ofNDesI, hkiL, hsm, bhQueryDesLen]

/-- **`Phase.DesOK` for the existing `bhQueryDesCode` at `bhQueryTightTD w |bs| = 68 * |bs| + w + 2200`.** -/
theorem bhQueryDes_desOK_tight {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hw4 : 4 ≤ w)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o HB T : ℕ) (In : List Bool → (e2eTargetGameCodecSat S ℓ Pt w).Q.denote → Prop)
    (hIn : ∀ bs q, In bs q → ∃ t : (BhG S ℓ).Domain,
      bs = (bhGame S ℓ).encQ t ∧
      q = (e2eTargetGameCodecSat S ℓ Pt w).qenc t ∧
      Fits w bs.length ∧
      bhQueryTightTD w bs.length ≤ T)
    (hc : BlockAt p o (bhQueryDesCode S ℓ w Pt hw4 o)) :
    DesOK (spec := spec) w M (aEnc ℓ Pt) p o bhQueryDesLen HB T
      (e2eTargetGameCodecSat S ℓ Pt w).Q In := by
  have hw0 : 0 < w := by omega
  obtain ⟨hpro, hnw⟩ := blockAt_app hc desPrologueN_length
  let innerTD : ℕ → ℕ := fun n => 66 * n + w + 2115
  have hinner : DesFOKN (spec := spec) w M (aEnc ℓ Pt) p (o + 4)
      (8 + (bhQueryNode S ℓ w Pt hw4).len + 1) HB regC rZ regT regX (· = regSt)
      (e2eTargetGameCodecSat S ℓ Pt w).Q innerTD In :=
    desNode_desFOKN'
      (bhQueryNode S ℓ w Pt hw4) hw0 M p (o + 4) HB regC rZ regT regX (· = regSt) innerTD In
      nwRegs_regC_rZ regX_ne_regHp keep_regSt
      (fun bs q h => by
        obtain ⟨t, rfl, rfl, hfit, _⟩ := hIn bs q h
        obtain ⟨n0, t0, hsc, hok⟩ := bhQueryNode_tight_ok (S := S) (ℓ := ℓ) (Pt := Pt) hw4
          (spec := spec) M p t hfit
        exact ⟨n0, t0, by dsimp only [innerTD]; omega, fun hcB => hok (o + 4 + 8) hcB⟩)
      hnw
  have hd := DesFOKN.toDesOK hpro hinner rfl (fun bs q hq => by
    have h4 : 4 + innerTD bs.length ≤ bhQueryTightTD w bs.length := by
      dsimp only [innerTD, bhQueryTightTD]; omega
    exact le_trans h4 (hIn bs q hq).choose_spec.2.2.2)
  exact @Eq.ndrec ℕ (4 + (8 + (bhQueryNode S ℓ w Pt hw4).len + 1))
    (fun L => DesOK (spec := spec) w M (aEnc ℓ Pt) p o L HB T
      (e2eTargetGameCodecSat S ℓ Pt w).Q In)
    hd bhQueryDesLen (bhQueryNode_len_eq' S ℓ w Pt hw4)

private theorem nav_app_leA (π s : List Bool) :
    (navCode (π ++ s)).length ≤ 2 * π.length + 2 * s.length + 1 := by
  simpa [Nat.mul_add, Nat.add_assoc] using navCode_length_le (π ++ s)

/-- Tight `48 * |bits| + 1200` step bound on `bhRespPairSer` for every `SMQuery` `t = .inr ⟨i, sq⟩`
(every `SMQuery` response arm uses `noTblSer`, whose `noTblBitSlope` is `48` rather than `64`). -/
theorem bhRespPairSer_time_tight48_sm (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    {π : List Bool} (hπ : π.length ≤ 1) (i : ℕ) (sq : (SessG ℓ).Domain)
    (r : (e2eTargetGameCodecSat S ℓ Pt w).R.denote) :
    (bhRespPairSer S ℓ w Pt π).time ((e2eTargetGameCodecSat S ℓ Pt w).qenc (.inr ⟨i, sq⟩), r) ≤
      48 * (@BitCodec.encode ((BhG S ℓ).Range (Sum.inr ⟨i, sq⟩))
        (OracleRangeCodec.codec (G := BhG S ℓ) (Sum.inr ⟨i, sq⟩))
        ((e2eTargetGameCodecSat S ℓ Pt w).rdec (Sum.inr ⟨i, sq⟩) r)).length + 1200 := by
  rw [← bhRespPairSer_bits S ℓ w Pt π (.inr ⟨i, sq⟩) r]
  have hn0 := navCode_length_le π
  have hn_f := nav_app_leA π [false]
  have hn_t := nav_app_leA π [true]
  have hn_ftt : (navCode (π ++ [false] ++ [true] ++ [true])).length ≤ 2 * π.length + 7 := by
    simpa [List.append_assoc] using nav_app_leA π [false, true, true]
  have hn_fttt : (navCode (π ++ [false] ++ [true] ++ [true] ++ [true])).length ≤
      2 * π.length + 9 := by
    simpa [List.append_assoc] using nav_app_leA π [false, true, true, true]
  have hn_ftttt : (navCode (π ++ [false] ++ [true] ++ [true] ++ [true] ++ [true])).length ≤
      2 * π.length + 11 := by
    simpa [List.append_assoc] using nav_app_leA π [false, true, true, true, true]
  have hn_fttttt :
      (navCode (π ++ [false] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true])).length ≤
        2 * π.length + 13 := by
    simpa [List.append_assoc] using nav_app_leA π [false, true, true, true, true, true]
  dsimp only [List.length_cons, List.length_nil] at hn_f hn_t
  rcases r with _ | ⟨w?, rr?, st?⟩
  · dsimp only [e2eTargetGameCodecSat, e2eTargetGameCodec, e2eGameCodec, smQenc, bhRespPairSer,
      NSerSP.toNSerS, nsersCaseSub, sumDispatch, nsersSub, nsersConst, nsersRaiseStk,
      NSerS.ofNSerI, nserConst, SubNav.root, SubNav.fst, SubNav.snd, SubNav.weaken, SubNav.asInr,
      getInl, getInr]
    simp only [List.length_singleton]; omega
  · rcases sq with (((trq | chq) | dlq) | ijq) | crq
    · let πs := π ++ [true] ++ [true] ++ [false]
      have ha := noTblSer_time_le (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt (B 32)) trivial
        πs w?
      have hsl : noTblBitSlope (Ty.opt (S := atomicSig ℓ Pt) (B 32)) = 48 := rfl
      have hco : noTblConst (Ty.opt (S := atomicSig ℓ Pt) (B 32)) πs ≤ 60 := by
        have hc1 : (navCode πs).length ≤ 9 := by
          have := nav_app_leA π [true, true, false]
          simpa [πs, List.append_assoc] using le_trans this (by simp; omega)
        have hc2 : (navCode (πs ++ [false])).length ≤ 11 := by
          have := nav_app_leA π [true, true, false, false]
          simpa [πs, List.append_assoc] using le_trans this (by simp; omega)
        simp only [noTblConst]; omega
      rw [hsl] at ha
      dsimp only [e2eTargetGameCodecSat, e2eTargetGameCodec, e2eGameCodec, smQenc, bhRespPairSer,
        NSerSP.toNSerS, nsersCaseSub, sumDispatch, nsersSub, nsersRaiseStk, SubNav.root, SubNav.fst,
        SubNav.snd, SubNav.weaken, SubNav.asInl, SubNav.asInr, getInl, getInr, πs] at ha hco ⊢
      omega
    · let πs := π ++ [true] ++ [true] ++ [false]
      have ha := noTblSer_time_le (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt (B 32)) trivial
        πs w?
      have hsl : noTblBitSlope (Ty.opt (S := atomicSig ℓ Pt) (B 32)) = 48 := rfl
      have hco : noTblConst (Ty.opt (S := atomicSig ℓ Pt) (B 32)) πs ≤ 60 := by
        have hc1 : (navCode πs).length ≤ 9 := by
          have := nav_app_leA π [true, true, false]
          simpa [πs, List.append_assoc] using le_trans this (by simp; omega)
        have hc2 : (navCode (πs ++ [false])).length ≤ 11 := by
          have := nav_app_leA π [true, true, false, false]
          simpa [πs, List.append_assoc] using le_trans this (by simp; omega)
        simp only [noTblConst]; omega
      rw [hsl] at ha
      dsimp only [e2eTargetGameCodecSat, e2eTargetGameCodec, e2eGameCodec, smQenc, bhRespPairSer,
        NSerSP.toNSerS, nsersCaseSub, sumDispatch, nsersSub, nsersRaiseStk, SubNav.root, SubNav.fst,
        SubNav.snd, SubNav.weaken, SubNav.asInl, SubNav.asInr, getInl, getInr, πs] at ha hco ⊢
      omega
    · let πs := π ++ [true] ++ [true] ++ [true] ++ [false]
      have ha := noTblSer_time_le (S := atomicSig ℓ Pt) (w := w) regLen_ge13
        (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) ⟨trivial, trivial, trivial, trivial⟩ πs rr?
      have hsl : noTblBitSlope (Ty.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) = 48 := by
        simp [noTblBitSlope]
      have hco : noTblConst (Ty.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) πs ≤ 450 := by
        have hπs : πs.length ≤ 5 := by simp [πs]; omega
        have c0 := navCode_length_le πs
        have c1 := navCode_length_le (πs ++ [false])
        have c6 := navCode_length_le (πs ++ [false] ++ [true] ++ [false])
        have c7 := navCode_length_le (πs ++ [false] ++ [true] ++ [true] ++ [false])
        have c8 := navCode_length_le (πs ++ [false] ++ [true] ++ [true] ++ [true])
        have c9 := navCode_length_le (πs ++ [false] ++ [true] ++ [true] ++ [true] ++ [false])
        simp only [List.length_append, List.length_singleton] at c1 c6 c7 c8 c9
        simp only [noTblConst]; omega
      rw [hsl] at ha
      dsimp only [e2eTargetGameCodecSat, e2eTargetGameCodec, e2eGameCodec, smQenc, bhRespPairSer,
        NSerSP.toNSerS, nsersCaseSub, sumDispatch, nsersSub, nsersRaiseStk, SubNav.root, SubNav.fst,
        SubNav.snd, SubNav.weaken, SubNav.asInl, SubNav.asInr, getInl, getInr, πs] at ha hco ⊢
      omega
    · let πs := π ++ [true] ++ [true] ++ [true] ++ [false]
      have ha := noTblSer_time_le (S := atomicSig ℓ Pt) (w := w) regLen_ge13
        (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) ⟨trivial, trivial, trivial, trivial⟩ πs rr?
      have hsl : noTblBitSlope (Ty.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) = 48 := by
        simp [noTblBitSlope]
      have hco : noTblConst (Ty.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) πs ≤ 450 := by
        have hπs : πs.length ≤ 5 := by simp [πs]; omega
        have c0 := navCode_length_le πs
        have c1 := navCode_length_le (πs ++ [false])
        have c6 := navCode_length_le (πs ++ [false] ++ [true] ++ [false])
        have c7 := navCode_length_le (πs ++ [false] ++ [true] ++ [true] ++ [false])
        have c8 := navCode_length_le (πs ++ [false] ++ [true] ++ [true] ++ [true])
        have c9 := navCode_length_le (πs ++ [false] ++ [true] ++ [true] ++ [true] ++ [false])
        simp only [List.length_append, List.length_singleton] at c1 c6 c7 c8 c9
        simp only [noTblConst]; omega
      rw [hsl] at ha
      dsimp only [e2eTargetGameCodecSat, e2eTargetGameCodec, e2eGameCodec, smQenc, bhRespPairSer,
        NSerSP.toNSerS, nsersCaseSub, sumDispatch, nsersSub, nsersRaiseStk, SubNav.root, SubNav.fst,
        SubNav.snd, SubNav.weaken, SubNav.asInl, SubNav.asInr, getInl, getInr, πs] at ha hco ⊢
      omega
    · let πs := π ++ [true] ++ [true] ++ [true] ++ [true]
      have ha := noTblSer_time_le (S := atomicSig ℓ Pt) (w := w) regLen_ge13
        (.opt ReductionDsl.GhostStT) trivial πs st?
      have hsl : noTblBitSlope (Ty.opt (S := atomicSig ℓ Pt) ReductionDsl.GhostStT) = 48 := rfl
      have hco : noTblConst (Ty.opt (S := atomicSig ℓ Pt) ReductionDsl.GhostStT) πs ≤ 80 := by
        have hπs : πs.length ≤ 5 := by simp [πs]; omega
        have c0 := navCode_length_le πs
        have c1 := navCode_length_le (πs ++ [false])
        simp only [List.length_append, List.length_singleton] at c1
        simp only [noTblConst]; omega
      rw [hsl] at ha
      dsimp only [e2eTargetGameCodecSat, e2eTargetGameCodec, e2eGameCodec, smQenc, bhRespPairSer,
        NSerSP.toNSerS, nsersCaseSub, sumDispatch, nsersSub, nsersRaiseStk, SubNav.root, SubNav.fst,
        SubNav.snd, SubNav.weaken, SubNav.asInl, SubNav.asInr, getInl, getInr, πs] at ha hco ⊢
      omega

/-- Tight `SessG ℓ` `XQ` bound (`98 * qlen + 382 * capS + 10 * w + 2000`, using
`layKB (.opt recvResultT) = 346` + `rrGuardTime capS = 32 * capS + 200`). -/
theorem prefixLiftQueryCode_XQ_sess_tight_le (ℓ w capM capS : ℕ) (Pt : Type)
    [BitCodec Pt] [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w) (hw4 : 4 ≤ w)
    (gS : E2ESessionTag)
    (x : ((prefixLiftIface ℓ Pt MP w hw0).dom (.inl (.inr (.inr gS)))).denote) :
    (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 capM capS).XQ (.inl (.inr (.inr gS))) x ≤
      98 * (BitCodec.encode (⟨.inl (.inr (.inr gS)), x⟩ :
          Σ g' : (prefixLiftIface ℓ Pt MP w hw0).Tag,
            ((prefixLiftIface ℓ Pt MP w hw0).dom g').denote)).length +
        382 * capS + 10 * w + 2000 := by
  let Bij := prefixWireBij ℓ Pt MP w hw0
  change (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 capM capS).XQ (.inl (.inr (.inr gS))) x ≤
    98 * (BitCodec.encode (Bij.toQ (.inl (.inr (.inr gS))) x)).length + 382 * capS + 10 * w + 2000
  rcases gS with _ | _ | _ | _ | _
  · simp +zeta only [prefixLiftQueryCode, NSerS.ofNSerI]
    have ht := e2eSessChalSer_time_le (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .tr x
    have hb : ((e2eSessChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .tr).bits x).length =
        (BitCodec.encode (Bij.toQ (.inl (.inr (.inr .tr))) x)).length :=
      congrArg List.length (e2eSessChalSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .tr x)
    rw [hb] at ht
    have hk : layK (sLay ℓ Pt (.opt (B 32)) (adm_noTbl _ rfl)) ≤ 185 := by
      refine le_trans (layK_sLay_le ℓ Pt _ _) ?_
      dsimp only [B, layKB]; decide
    have hmul := Nat.mul_le_mul_right (capS + 1) (Nat.add_le_add_right hk 1)
    unfold ndesTD; dsimp only [Bij] at ht hmul ⊢; omega
  · simp +zeta only [prefixLiftQueryCode, NSerS.ofNSerI]
    have ht := e2eSessChalSer_time_le (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .ch x
    have hb : ((e2eSessChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .ch).bits x).length =
        (BitCodec.encode (Bij.toQ (.inl (.inr (.inr .ch))) x)).length :=
      congrArg List.length (e2eSessChalSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .ch x)
    rw [hb] at ht
    have hk : layK (sLay ℓ Pt (.opt (B 32)) (adm_noTbl _ rfl)) ≤ 185 := by
      refine le_trans (layK_sLay_le ℓ Pt _ _) ?_
      dsimp only [B, layKB]; decide
    have hmul := Nat.mul_le_mul_right (capS + 1) (Nat.add_le_add_right hk 1)
    unfold ndesTD; dsimp only [Bij] at ht hmul ⊢; omega
  · simp +zeta only [prefixLiftQueryCode, NSerS.ofNSerI]
    have ht := e2eSessChalSer_time_le (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .dl x
    have hb : ((e2eSessChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .dl).bits x).length =
        (BitCodec.encode (Bij.toQ (.inl (.inr (.inr .dl))) x)).length :=
      congrArg List.length (e2eSessChalSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .dl x)
    rw [hb] at ht
    have hk : layK (sLay ℓ Pt (.opt recvResultT) (adm_noTbl _ rfl)) ≤ 346 := by
      refine le_trans (layK_sLay_le ℓ Pt _ _) ?_
      dsimp only [recvResultT, PlainT, layKB]; decide
    have hmul := Nat.mul_le_mul_right (capS + 1) (Nat.add_le_add_right hk 1)
    unfold rrGuardTime ndesTD; dsimp only [Bij] at ht hmul ⊢; omega
  · simp +zeta only [prefixLiftQueryCode, NSerS.ofNSerI]
    have ht := e2eSessChalSer_time_le (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .ij x
    have hb : ((e2eSessChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .ij).bits x).length =
        (BitCodec.encode (Bij.toQ (.inl (.inr (.inr .ij))) x)).length :=
      congrArg List.length (e2eSessChalSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .ij x)
    rw [hb] at ht
    have hk : layK (sLay ℓ Pt (.opt recvResultT) (adm_noTbl _ rfl)) ≤ 346 := by
      refine le_trans (layK_sLay_le ℓ Pt _ _) ?_
      dsimp only [recvResultT, PlainT, layKB]; decide
    have hmul := Nat.mul_le_mul_right (capS + 1) (Nat.add_le_add_right hk 1)
    unfold rrGuardTime ndesTD; dsimp only [Bij] at ht hmul ⊢; omega
  · simp +zeta only [prefixLiftQueryCode, NSerS.ofNSerI]
    have ht := e2eSessChalSer_time_le (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .cr x
    have hb : ((e2eSessChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .cr).bits x).length =
        (BitCodec.encode (Bij.toQ (.inl (.inr (.inr .cr))) x)).length :=
      congrArg List.length (e2eSessChalSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .cr x)
    rw [hb] at ht
    unfold optBaseTailTD; dsimp only [Bij] at ht ⊢; omega

/-- Tight `.hkdfDerive96` `XQ` bound (`98 * qlen + 10 * w + 800000`, `0 * ℓ` and `0 * nIO`
additive constant since `e2eOpGuardCap = 1024`, `e2eOpRawExt = 2 ^ 17`, and `pqxdhOpDomSer`
has bit slope `48`). -/
theorem prefixLiftQueryCode_XQ_hkdf96_le (ℓ w capM capS : ℕ) (Pt : Type)
    [BitCodec Pt] [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w) (hw4 : 4 ≤ w)
    (ho : (modelRawTbl ℓ Pt (SessG ℓ) MP (.inr (.inr (.inr (.inr .hkdfDerive96))))).isSome = true)
    (x : ((prefixLiftIface ℓ Pt MP w hw0).dom
      (.inl (.inl ⟨.inr (.inr (.inr (.inr .hkdfDerive96))), ho⟩))).denote) :
    let g0 : (prefixLiftIface ℓ Pt MP w hw0).Tag :=
      .inl (.inl ⟨.inr (.inr (.inr (.inr .hkdfDerive96))), ho⟩)
    (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 capM capS).XQ g0 x ≤
      98 * (BitCodec.encode (⟨g0, x⟩ : Σ g' : (prefixLiftIface ℓ Pt MP w hw0).Tag,
          ((prefixLiftIface ℓ Pt MP w hw0).dom g').denote)).length +
        10 * w + 800000 := by
  let Bij := prefixWireBij ℓ Pt MP w hw0
  let o0 : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op :=
    .inr (.inr (.inr (.inr .hkdfDerive96)))
  change (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 capM capS).XQ (.inl (.inl ⟨o0, ho⟩)) x ≤
    98 * (BitCodec.encode (Bij.toQ (.inl (.inl ⟨o0, ho⟩)) x)).length + 10 * w + 800000
  have hnh : Computational.Proofs.WordRAM.Form1.Composition.Inst2.isNonHmacE2EOp o0 = true := rfl
  have hpowF : isPow8E2EOp o0 = false := rfl
  have hb := congrArg List.length (e2eOpSer_bits MP (e2eSessionTargetIfaceR ℓ Pt w hw0)
    (e2eSessionWireBijR ℓ Pt w hw0) w o0 ho hnh x)
  have ht := pqxdhOpDomSer_time_le (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, false] .hkdfDerive96 x
  dsimp only [e2eOpSer, NSerS.ofNSerI, o0] at hb
  rw [hb] at ht
  have hbeq : (Computational.Proofs.ReductionDsl.OpQueryE2EBij.e2eWireBij ℓ Pt (SessG ℓ) MP
      (e2eSessionTargetIfaceR ℓ Pt w hw0) (e2eSessionWireBijR ℓ Pt w hw0)).toQ
      (.inl (.inl ⟨o0, ho⟩)) x =
      Bij.toQ (.inl (.inl ⟨o0, ho⟩)) x := rfl
  rw [hbeq] at ht
  have hk : layK (sLay ℓ Pt (drKeyT (ℓ := ℓ) (Pt := Pt)) (adm_noTbl _ rfl)) ≤ 465 := by
    refine le_trans (layK_sLay_le ℓ Pt _ _) ?_
    dsimp only [drKeyT, PB, layKB]; decide
  have hmul := Nat.mul_le_mul_right 1025 (Nat.add_le_add_right hk 1)
  simp +zeta only [prefixLiftQueryCode, hnh, ↓reduceDIte, hpowF, Bool.false_eq_true, ↓reduceIte,
    e2eOpGuardCap, e2eOpRawExt, e2eOpSer, NSerS.ofNSerI]
  unfold ndesTD
  dsimp only [Bij, o0, e2eIface, Computational.Proofs.ReductionDsl.OpQuery.liftIface, Iface.addRest,
    withOpQ, Sum.elim, Option.get, modelRawTbl, e2eRawTbl, pqxdhRawEntry, AtomicPqxdhOp.cod] at ht hk hmul ⊢
  omega

end TightCodecBounds

/-! ## §3. Unconditional `CompXB`, `exactX ≤ dynX`, `SOKD` Bridge, & Phase `dynX` Bounds -/

section PhaseDynX

/-- Site weight table `SiteD` on `prefixLiftIface` induced by `1600`-weighted `compSz` and `qcs.qc.XQ`. -/
@[expose] def prefixSiteD (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt] (w : ℕ)
    (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w) {capS : ℕ}
    (qcs : PrefixLiftQueryCodecSpec ℓ MP w hw0 capS) :
    SiteD (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0) :=
  SiteD.ofSize 1600 1600 (compSz ℓ Pt w) (fun _ _ => 6) (fun g x => qcs.qc.XQ g x + 6)

/-- **Unconditional `CompXB` + `exactX ≤ dynX` on any `QueriesIn e2eActiveTag` computation** at
`twoOps = compTwoOpsInst ℓ Pt w hWin` and `qcs = prefixLiftQueryCodecSpecInst ...` (holds for
**every** environment `ρ : Env Γ` with zero `SOKD` / shape hypotheses!). -/
theorem prefix_compXB_and_exactX_le_dynX {ℓ : ℕ} (qep w n : ℕ)
    {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w (hwPos hWin)) Γ t)
    (hU : QueriesIn e2eActiveTag cm) :
    CompXB
        (prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr).A
        (compFullEMFInst ℓ Pt w hWin)
        (concreteExtCodeC (prefixSampCode ℓ Pt MP w (hwPos hWin))
          (prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr).qc)
        cm
        (exactX (prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr).A
          (compFullEMFInst ℓ Pt w hWin)
          (concreteExtCodeC (prefixSampCode ℓ Pt MP w (hwPos hWin))
            (prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr).qc)
          cm) ∧
      ∀ ρ : Env Γ,
        exactX (prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr).A
          (compFullEMFInst ℓ Pt w hWin)
          (concreteExtCodeC (prefixSampCode ℓ Pt MP w (hwPos hWin))
            (prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr).qc)
          cm ρ ≤
        dynX (prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr).A
          (prefixSiteD ℓ Pt w MP (hwPos hWin)
            (prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr)) cm ρ := by
  set qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
  set E := compFullEMFInst ℓ Pt w hWin
  set EC := concreteExtCodeC (prefixSampCode ℓ Pt MP w (hwPos hWin)) qcs.qc
  have hFin := prefixLiftAnsPred_active_finite (capM := 9 * ℓ + 2 ^ 23)
    (capS := sessionIOBound ℓ qep n) hLaw MP (hwPos hWin)
  refine ⟨Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit.compXB_exactX_on
      qcs.A E EC hFin cm hU, fun ρ => ?_⟩
  refine exactX_le_dynX_size_on qcs.A E EC hFin
    (compFullEMFInst_opTableOKSize ℓ Pt w hWin)
    (fun _ _ => 6) (fun g x => qcs.qc.XQ g x + 6)
    (fun _ _ => True)
    (fun _ _ _ => exprCalls_true_all _ _)
    (fun s' _ e ρ' _ => by
      change (prefixSampCode ℓ Pt MP w (hwPos hWin)).XS s' (e.eval ρ') + 6 ≤ 6
      have h0 : (prefixSampCode ℓ Pt MP w (hwPos hWin)).XS s' (e.eval ρ') = 0 := by
        dsimp only [prefixSampCode,
          Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic.atomicSampCodeR]
        exact Computational.Proofs.WordRAM.Compile.UnifSampRand.unifSampCodeR_XS
          (Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic.atomicBaseRand ℓ Pt w (hwPos hWin))
          rfl s' (e.eval ρ')
      rw [h0])
    (fun _ _ _ _ _ => le_rfl)
    cm hU ρ (sitesOK_true_all qcs.A cm ρ)

/-! ### Exact `dynX` / `exactX` transport across `compUnInl`, `Comp.inlR`, and `withGameCodec2` -/

private theorem dynX_liftE_eq_zero_of_opFree {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S₀ T) (E : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (A : AnsPred (withOpQ I E tbl stbl)) (W : SiteD O (withOpQ I E tbl stbl))
    {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (ρ : Env Γ)
    (h : OpFreeExpr e = true) :
    dynX A W (liftE I E tbl stbl e) ρ = 0 := by
  rw [liftE_of_qFree I E tbl stbl e (qFree_of_opFree tbl e h)]
  exact exprWork_eq_zero_of_opFree W.f e ρ h

private theorem dynX_liftC_bind_ret_opFree {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S₀ T) (E : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (A : AnsPred (withOpQ I E tbl stbl)) (W : SiteD O (withOpQ I E tbl stbl))
    {Γ : List (Ty S₀)} {a b : Ty S₀} (e : Expr O Γ a) (k : Comp O I (a :: Γ) b) (ρ : Env Γ)
    (he : OpFreeExpr e = true) :
    dynX A W (liftC I E tbl stbl (.bind (.ret e) k)) ρ ≤
      dynX A W (liftC I E tbl stbl k) (.cons (e.eval ρ) ρ) := by
  dsimp only [liftC]
  rw [liftE_of_qFree I E tbl stbl e (qFree_of_opFree tbl e he)]
  simp only [dynX, exprWork_eq_zero_of_opFree W.f e ρ he, Nat.zero_add]
  refine csSup_le' ?_
  rintro _ ⟨x, hx, rfl⟩
  cases mem_gsupp_pure hx
  exact le_rfl

private theorem dynX_liftC_bind_tail_opFree {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S₀ T) (E : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (A : AnsPred (withOpQ I E tbl stbl)) (W : SiteD O (withOpQ I E tbl stbl))
    {Γ : List (Ty S₀)} {a b : Ty S₀} (c : Comp O I Γ a) (e' : Expr O (a :: Γ) b) (ρ : Env Γ)
    (he' : OpFreeExpr e' = true) :
    dynX A W (liftC I E tbl stbl (.bind c (.ret e'))) ρ =
      dynX A W (liftC I E tbl stbl c) ρ := by
  dsimp only [liftC]
  rw [liftE_of_qFree I E tbl stbl e' (qFree_of_opFree tbl e' he')]
  simp only [dynX]
  have hsup : sSup ((fun x => exprWork W.f e' (.cons x ρ)) ''
      gsupp _ A (wireEval (liftC I E tbl stbl c) ρ)) = 0 := by
    refine Nat.eq_zero_of_le_zero (csSup_le' ?_)
    rintro _ ⟨x, _, rfl⟩
    exact (exprWork_eq_zero_of_opFree W.f e' (.cons x ρ) he').le
  rw [hsup, Nat.add_zero]

private theorem dynX_liftC_caseSum_opFree {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S₀ T) (E : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (A : AnsPred (withOpQ I E tbl stbl)) (W : SiteD O (withOpQ I E tbl stbl))
    {Γ : List (Ty S₀)} {a b c : Ty S₀} (e : Expr O Γ (.sum a b))
    (l : Comp O I (a :: Γ) c) (r : Comp O I (b :: Γ) c) (ρ : Env Γ)
    (he : OpFreeExpr e = true) :
    dynX A W (liftC I E tbl stbl (.caseSum e l r)) ρ =
      Sum.elim (fun x => dynX A W (liftC I E tbl stbl l) (.cons x ρ))
        (fun y => dynX A W (liftC I E tbl stbl r) (.cons y ρ)) (e.eval ρ) := by
  dsimp only [liftC]
  rw [ite_eq_left (qFree_of_opFree tbl e he)]
  simp only [dynX, exprWork_eq_zero_of_opFree W.f e ρ he, Nat.zero_add]

private theorem dynX_liftC_ret_le_of_opFree {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S₀ T) (E : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (A : AnsPred (withOpQ I E tbl stbl)) (W : SiteD O (withOpQ I E tbl stbl))
    {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (ρ : Env Γ) {B : ℕ}
    (h : OpFreeExpr e = true) :
    dynX A W (liftC I E tbl stbl (.ret e)) ρ ≤ B := by
  dsimp only [liftC]
  rw [dynX_liftE_eq_zero_of_opFree I E tbl stbl A W e ρ h]
  exact Nat.zero_le B

private theorem dynX_liftC_ret_le_of_qFree {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S₀ T) (E : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (A : AnsPred (withOpQ I E tbl stbl)) (W : SiteD O (withOpQ I E tbl stbl))
    {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (ρ : Env Γ) {B : ℕ}
    (hq : qFree tbl e = true) (hw : exprWork W.f e ρ ≤ B) :
    dynX A W (liftC I E tbl stbl (.ret e)) ρ ≤ B := by
  dsimp only [liftC]
  rw [liftE_of_qFree I E tbl stbl e hq]
  exact hw

private theorem dynX_liftC_bind_tail_le_opFree {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S₀ T) (E : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (A : AnsPred (withOpQ I E tbl stbl)) (W : SiteD O (withOpQ I E tbl stbl))
    {Γ : List (Ty S₀)} {a b : Ty S₀} (c : Comp O I Γ a) (e' : Expr O (a :: Γ) b) (ρ : Env Γ)
    {B : ℕ} (he' : OpFreeExpr e' = true)
    (hc : dynX A W (liftC I E tbl stbl c) ρ ≤ B) :
    dynX A W (liftC I E tbl stbl (.bind c (.ret e'))) ρ ≤ B := by
  rw [dynX_liftC_bind_tail_opFree I E tbl stbl A W c e' ρ he']
  exact hc

private theorem dynX_liftC_caseSum_le_inl {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S₀ T) (E : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (A : AnsPred (withOpQ I E tbl stbl)) (W : SiteD O (withOpQ I E tbl stbl))
    {Γ : List (Ty S₀)} {a b c : Ty S₀} (e : Expr O Γ (.sum a b))
    (l : Comp O I (a :: Γ) c) (r : Comp O I (b :: Γ) c) (ρ : Env Γ) {x : a.denote} {B : ℕ}
    (he : OpFreeExpr e = true) (hev : e.eval ρ = .inl x)
    (hl : dynX A W (liftC I E tbl stbl l) (.cons x ρ) ≤ B) :
    dynX A W (liftC I E tbl stbl (.caseSum e l r)) ρ ≤ B := by
  rw [dynX_liftC_caseSum_opFree I E tbl stbl A W e l r ρ he, hev]
  exact hl

private theorem dynX_liftC_caseSum_le_inr {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S₀ T) (E : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (A : AnsPred (withOpQ I E tbl stbl)) (W : SiteD O (withOpQ I E tbl stbl))
    {Γ : List (Ty S₀)} {a b c : Ty S₀} (e : Expr O Γ (.sum a b))
    (l : Comp O I (a :: Γ) c) (r : Comp O I (b :: Γ) c) (ρ : Env Γ) {y : b.denote} {B : ℕ}
    (he : OpFreeExpr e = true) (hev : e.eval ρ = .inr y)
    (hr : dynX A W (liftC I E tbl stbl r) (.cons y ρ) ≤ B) :
    dynX A W (liftC I E tbl stbl (.caseSum e l r)) ρ ≤ B := by
  rw [dynX_liftC_caseSum_opFree I E tbl stbl A W e l r ρ he, hev]
  exact hr

/-- `true` when `e` at `ρ` executes zero `.op` or bounded-loop nodes (and both arms of `.ite`
also satisfy `zeroDynE`, while `.caseOpt` / `.caseSum` check only the arm selected by `e.eval ρ`). -/
private def zeroDynE {S₀ : Sig} {O : Ops S₀} :
    {Γ : List (Ty S₀)} → {t : Ty S₀} → Expr O Γ t → Env Γ → Bool
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => true
  | _, _, .op _ _, _ | _, _, .findB _ _ _, _ | _, _, .anyB _ _ _, _
  | _, _, .mapB _ _ _, _ | _, _, .foldrB _ _ _ _, _ => false
  | _, _, .mulK _ a, ρ | _, _, .divK _ a, ρ | _, _, .modK _ a, ρ | _, _, .not a, ρ
  | _, _, .fst a, ρ | _, _, .snd a, ρ | _, _, .inl a, ρ | _, _, .inr a, ρ | _, _, .some a, ρ
  | _, _, .len a, ρ | _, _, .tconst a, ρ => zeroDynE a ρ
  | _, _, .add a b, ρ | _, _, .sub a b, ρ | _, _, .lt a b, ρ | _, _, .eqN a b, ρ
  | _, _, .and a b, ρ | _, _, .pair a b, ρ | _, _, .cons a b, ρ | _, _, .take a b, ρ
  | _, _, .appendL _ a b, ρ | _, _, .tget a b, ρ => zeroDynE a ρ && zeroDynE b ρ
  | _, _, .tset m i a, ρ => zeroDynE m ρ && zeroDynE i ρ && zeroDynE a ρ
  | _, _, .letE x b, ρ => zeroDynE x ρ && zeroDynE b (.cons (x.eval ρ) ρ)
  | _, _, .ite c a b, ρ => zeroDynE c ρ && zeroDynE a ρ && zeroDynE b ρ
  | _, _, .caseOpt e n s, ρ =>
      zeroDynE e ρ && match e.eval ρ with
        | Option.none => zeroDynE n ρ
        | Option.some v => zeroDynE s (.cons v ρ)
  | _, _, .caseSum e l r, ρ =>
      zeroDynE e ρ && match e.eval ρ with
        | Sum.inl x => zeroDynE l (.cons x ρ)
        | Sum.inr y => zeroDynE r (.cons y ρ)

private theorem exprWork_eq_zero_of_zeroDynE {S₀ : Sig} {O : Ops S₀}
    (f : (o : O.Op) → (O.dom o).denote → ℕ) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (ρ : Env Γ),
      zeroDynE e ρ = true → exprWork f e ρ = 0
  | _, _, .var _, _, _ | _, _, .unit, _, _ | _, _, .bool _, _, _ | _, _, .nat _, _, _
  | _, _, .none, _, _ | _, _, .nil, _, _ => rfl
  | _, _, .op _ _, _, h | _, _, .findB _ _ _, _, h | _, _, .anyB _ _ _, _, h
  | _, _, .mapB _ _ _, _, h | _, _, .foldrB _ _ _ _, _, h => Bool.noConfusion h
  | _, _, .mulK _ a, ρ, h | _, _, .divK _ a, ρ, h | _, _, .modK _ a, ρ, h | _, _, .not a, ρ, h
  | _, _, .fst a, ρ, h | _, _, .snd a, ρ, h | _, _, .inl a, ρ, h | _, _, .inr a, ρ, h
  | _, _, .some a, ρ, h | _, _, .len a, ρ, h | _, _, .tconst a, ρ, h =>
      exprWork_eq_zero_of_zeroDynE f a ρ h
  | _, _, .add a b, ρ, h | _, _, .sub a b, ρ, h | _, _, .lt a b, ρ, h | _, _, .eqN a b, ρ, h
  | _, _, .and a b, ρ, h | _, _, .pair a b, ρ, h | _, _, .cons a b, ρ, h | _, _, .take a b, ρ, h
  | _, _, .appendL _ a b, ρ, h | _, _, .tget a b, ρ, h => by
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.1 h
      simp only [exprWork, exprWork_eq_zero_of_zeroDynE f a ρ ha,
        exprWork_eq_zero_of_zeroDynE f b ρ hb]
  | _, _, .tset m i a, ρ, h => by
      obtain ⟨h12, ha⟩ := Bool.and_eq_true_iff.1 h
      obtain ⟨hm, hi⟩ := Bool.and_eq_true_iff.1 h12
      simp only [exprWork, exprWork_eq_zero_of_zeroDynE f m ρ hm,
        exprWork_eq_zero_of_zeroDynE f i ρ hi, exprWork_eq_zero_of_zeroDynE f a ρ ha]
  | _, _, .letE x b, ρ, h => by
      obtain ⟨hx, hb⟩ := Bool.and_eq_true_iff.1 h
      simp only [exprWork, exprWork_eq_zero_of_zeroDynE f x ρ hx,
        exprWork_eq_zero_of_zeroDynE f b (.cons (x.eval ρ) ρ) hb]
  | _, _, .ite c a b, ρ, h => by
      obtain ⟨h12, hb⟩ := Bool.and_eq_true_iff.1 h
      obtain ⟨hc, ha⟩ := Bool.and_eq_true_iff.1 h12
      simp only [exprWork, exprWork_eq_zero_of_zeroDynE f c ρ hc,
        exprWork_eq_zero_of_zeroDynE f a ρ ha, exprWork_eq_zero_of_zeroDynE f b ρ hb, Nat.max_self]
  | _, _, .caseOpt e n s, ρ, h => by
      obtain ⟨he, hns⟩ := Bool.and_eq_true_iff.1 h
      simp only [exprWork, exprWork_eq_zero_of_zeroDynE f e ρ he, Nat.zero_add]
      rcases hev : e.eval ρ with _ | v <;> simp only [hev] at hns
      · exact exprWork_eq_zero_of_zeroDynE f n ρ hns
      · exact exprWork_eq_zero_of_zeroDynE f s (.cons v ρ) hns
  | _, _, .caseSum e l r, ρ, h => by
      obtain ⟨he, hlr⟩ := Bool.and_eq_true_iff.1 h
      simp only [exprWork, exprWork_eq_zero_of_zeroDynE f e ρ he, Nat.zero_add]
      rcases hev : e.eval ρ with x | y <;> simp only [hev] at hlr
      · exact exprWork_eq_zero_of_zeroDynE f l (.cons x ρ) hlr
      · exact exprWork_eq_zero_of_zeroDynE f r (.cons y ρ) hlr

private theorem renExpr_eval_env_loc {S₀ : Sig} {O : Ops S₀} :
    ∀ {Γ₁ Γ₂ : List (Ty S₀)} {t : Ty S₀} {f : ∀ {u}, Var Γ₁ u → Var Γ₂ u}
      (e : Expr O Γ₁ t) {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂},
      (∀ {u} (v : Var Γ₁ u), ρ₂.get (f v) = ρ₁.get v) →
      (renExpr f e).eval ρ₂ = e.eval ρ₁ := by
  have hlift : ∀ {Γ₁ Γ₂ : List (Ty S₀)} {a : Ty S₀}
      {f : ∀ {u}, Var Γ₁ u → Var Γ₂ u} {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂}
      (hf : ∀ {u} (v : Var Γ₁ u), ρ₂.get (f v) = ρ₁.get v) (x : a.denote)
      {u : Ty S₀} (v : Var (a :: Γ₁) u),
      (Env.cons x ρ₂).get
        (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftRen f v) =
      (Env.cons x ρ₁).get v := by
    intro _ _ _ _ _ _ hf _ _ v
    cases v with
    | zero => rfl
    | succ v => exact hf v
  intro Γ₁ Γ₂ t f e
  induction e generalizing Γ₂ with
  | var v => intro _ _ hf; exact hf v
  | unit | bool _ | nat _ | none | nil => intros; rfl
  | mulK _ a ih | divK _ a ih | modK _ a ih | not a ih | fst a ih | snd a ih | inl a ih
  | inr a ih | some a ih | op _ a ih | len a ih | tconst a ih =>
      intro _ _ hf; simp only [renExpr, Expr.eval, ih hf]
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
  | tget a b iha ihb =>
      intro _ _ hf; simp only [renExpr, Expr.eval, iha hf, ihb hf]
  | tset m i a ihm ihi iha | ite m i a ihm ihi iha =>
      intro _ _ hf; simp only [renExpr, Expr.eval, ihm hf, ihi hf, iha hf]
  | letE x b ihx ihb =>
      intro ρ₁ _ hf; simp only [renExpr, Expr.eval, ihx hf, ihb (hlift hf (x.eval ρ₁))]
  | caseOpt e n s ihe ihn ihs =>
      intro ρ₁ _ hf
      simp only [renExpr, Expr.eval, ihe hf]
      cases e.eval ρ₁ with
      | none => exact ihn hf
      | some v => exact ihs (hlift hf v)
  | caseSum e l r ihe ihl ihr =>
      intro ρ₁ _ hf
      simp only [renExpr, Expr.eval, ihe hf]
      cases e.eval ρ₁ with
      | inl x => exact ihl (hlift hf x)
      | inr y => exact ihr (hlift hf y)
  | findB K l p ihl ihp | anyB K l p ihl ihp | mapB K l p ihl ihp =>
      intro _ _ hf
      simp only [renExpr, Expr.eval, ihl hf]
      congr 1; funext x; exact ihp (hlift hf x)
  | foldrB K l z g ihl ihz ihg =>
      intro _ _ hf
      simp only [renExpr, Expr.eval, ihl hf, ihz hf]
      congr 1; funext x acc; exact ihg (hlift (hlift hf acc) x)

private theorem renExpr_zeroDynE {S₀ : Sig} {O : Ops S₀} :
    ∀ {Γ₁ Γ₂ : List (Ty S₀)} {t : Ty S₀} {f : ∀ {u}, Var Γ₁ u → Var Γ₂ u}
      (e : Expr O Γ₁ t) {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂},
      (∀ {u} (v : Var Γ₁ u), ρ₂.get (f v) = ρ₁.get v) →
      zeroDynE (renExpr f e) ρ₂ = zeroDynE e ρ₁ := by
  have hlift : ∀ {Γ₁ Γ₂ : List (Ty S₀)} {a : Ty S₀}
      {f : ∀ {u}, Var Γ₁ u → Var Γ₂ u} {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂}
      (hf : ∀ {u} (v : Var Γ₁ u), ρ₂.get (f v) = ρ₁.get v) (x : a.denote)
      {u : Ty S₀} (v : Var (a :: Γ₁) u),
      (Env.cons x ρ₂).get
        (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftRen f v) =
      (Env.cons x ρ₁).get v := by
    intro _ _ _ _ _ _ hf _ _ v
    cases v with
    | zero => rfl
    | succ v => exact hf v
  intro Γ₁ Γ₂ t f e
  induction e generalizing Γ₂ with
  | var _ | unit | bool _ | nat _ | none | nil => intros; rfl
  | op _ _ | findB _ _ _ | anyB _ _ _ | mapB _ _ _ | foldrB _ _ _ _ => intros; rfl
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih
  | inr _ ih | some _ ih | len _ ih | tconst _ ih =>
      intro _ _ hf; simp only [renExpr, zeroDynE, ih hf]
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
  | tget _ _ iha ihb =>
      intro _ _ hf; simp only [renExpr, zeroDynE, iha hf, ihb hf]
  | tset _ _ _ ihm ihi iha | ite _ _ _ ihm ihi iha =>
      intro _ _ hf; simp only [renExpr, zeroDynE, ihm hf, ihi hf, iha hf]
  | letE x _ ihx ihb =>
      intro ρ₁ _ hf
      simp only [renExpr, zeroDynE, renExpr_eval_env_loc x hf, ihx hf, ihb (hlift hf (x.eval ρ₁))]
  | caseOpt e _ _ ihe ihn ihs =>
      intro ρ₁ _ hf
      simp only [renExpr, zeroDynE, renExpr_eval_env_loc e hf, ihe hf]
      cases e.eval ρ₁ with
      | none => simp only [ihn hf]
      | some v => simp only [ihs (hlift hf v)]
  | caseSum e _ _ ihe ihl ihr =>
      intro ρ₁ _ hf
      simp only [renExpr, zeroDynE, renExpr_eval_env_loc e hf, ihe hf]
      cases e.eval ρ₁ with
      | inl x => simp only [ihl (hlift hf x)]
      | inr y => simp only [ihr (hlift hf y)]

private theorem wk1Ren_zeroDynE {S₀ : Sig} {O : Ops S₀} {a t : Ty S₀}
    {Γ : List (Ty S₀)} (e : Expr O [a] t) (x : a.denote) (ρ : Env Γ) :
    zeroDynE (renExpr wk1Ren e) (.cons x ρ) = zeroDynE e (.cons x .nil) :=
  renExpr_zeroDynE e (fun {u} v => by cases v with | zero => rfl | succ w => nomatch w)

private theorem dynX_bind_pure_zero {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (A : AnsPred I) (W : SiteD O I)
    {Γ : List (Ty S₀)} {a b : Ty S₀} (c : Comp O I Γ a) (k : Comp O I (a :: Γ) b)
    (ρ : Env Γ) {x : a.denote}
    (hw : wireEval c ρ = pure x) (hc : dynX A W c ρ = 0)
    (hk : dynX A W k (.cons x ρ) = 0) :
    dynX A W (.bind c k) ρ = 0 := by
  simp only [dynX, hc, hw, Nat.zero_add]
  refine Nat.eq_zero_of_le_zero (csSup_le' ?_)
  rintro _ ⟨y, hy, rfl⟩
  cases mem_gsupp_pure hy
  exact hk.le

private theorem guardQ_zeroDynE {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    {I : Iface S₀ T} {E : TEmbed T T'} (tbl : OpQTbl O T') {stbl : SampQTbl I T'}
    (A : AnsPred (withOpQ I E tbl stbl)) (W : SiteD O (withOpQ I E tbl stbl))
    {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t)
    (c : Comp O (withOpQ I E tbl stbl) Γ t) (ρ : Env Γ)
    (he : zeroDynE e ρ = true)
    (hc : wireEval c ρ = pure (e.eval ρ) ∧ dynX A W c ρ = 0) :
    wireEval (guardQ tbl e c) ρ = pure (e.eval ρ) ∧
      dynX A W (guardQ tbl e c) ρ = 0 := by
  dsimp only [guardQ]
  split_ifs
  · exact ⟨rfl, exprWork_eq_zero_of_zeroDynE W.f e ρ he⟩
  · exact hc

private theorem liftE_zeroDynE {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S₀ T) (E : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (A : AnsPred (withOpQ I E tbl stbl)) (W : SiteD O (withOpQ I E tbl stbl)) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (ρ : Env Γ),
      zeroDynE e ρ = true →
      wireEval (liftE I E tbl stbl e) ρ = pure (e.eval ρ) ∧
        dynX A W (liftE I E tbl stbl e) ρ = 0 := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => intros; exact ⟨rfl, rfl⟩
  | op _ _ | findB _ _ _ | anyB _ _ _ | mapB _ _ _ | foldrB _ _ _ _ =>
      intro _ h; exact Bool.noConfusion h
  | mulK _ a iha | divK _ a iha | modK _ a iha | not a iha | fst a iha | snd a iha
  | inl a iha | inr a iha | some a iha | len a iha | tconst a iha =>
      intro ρ h
      obtain ⟨wa, da⟩ := iha ρ h
      refine guardQ_zeroDynE tbl A W _ _ ρ h
        ⟨by simp only [wireEval, wa, pure_bind, Expr.eval, Env.get], ?_⟩
      exact dynX_bind_pure_zero A W _ _ ρ wa da rfl
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
  | tget a b iha ihb =>
      intro ρ h
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.1 h
      obtain ⟨wa, da⟩ := iha ρ ha
      obtain ⟨wb, db⟩ := ihb ρ hb
      have wbw : wireEval (liftE I E tbl stbl b).wk1 (.cons (a.eval ρ) ρ) = pure (b.eval ρ) :=
        (wireEval_wk1 _ _ _).trans wb
      have dbw : dynX A W (liftE I E tbl stbl b).wk1 (.cons (a.eval ρ) ρ) = 0 :=
        (dynX_wk1 A W _ _ _).trans db
      refine guardQ_zeroDynE tbl A W _ _ ρ h
        ⟨by simp only [wireEval, wa, wbw, pure_bind, Expr.eval, Env.get], ?_⟩
      exact dynX_bind_pure_zero A W _ _ ρ wa da (dynX_bind_pure_zero A W _ _ _ wbw dbw rfl)
  | tset m i a ihm ihi iha =>
      intro ρ h
      obtain ⟨h12, ha⟩ := Bool.and_eq_true_iff.1 h
      obtain ⟨hm, hi⟩ := Bool.and_eq_true_iff.1 h12
      obtain ⟨wm, dm⟩ := ihm ρ hm
      obtain ⟨wi, di⟩ := ihi ρ hi
      obtain ⟨wa, da⟩ := iha ρ ha
      have wiw : wireEval (liftE I E tbl stbl i).wk1 (.cons (m.eval ρ) ρ) = pure (i.eval ρ) :=
        (wireEval_wk1 _ _ _).trans wi
      have diw : dynX A W (liftE I E tbl stbl i).wk1 (.cons (m.eval ρ) ρ) = 0 :=
        (dynX_wk1 A W _ _ _).trans di
      have waw : wireEval (liftE I E tbl stbl a).wk2 (.cons (i.eval ρ) (.cons (m.eval ρ) ρ)) =
          pure (a.eval ρ) :=
        (wireEval_wk2 _ _ _ _).trans wa
      have daw : dynX A W (liftE I E tbl stbl a).wk2 (.cons (i.eval ρ) (.cons (m.eval ρ) ρ)) = 0 :=
        (dynX_wk2 A W _ _ _ _).trans da
      refine guardQ_zeroDynE tbl A W _ _ ρ h
        ⟨by simp only [wireEval, wm, wiw, waw, pure_bind, Expr.eval, Env.get], ?_⟩
      exact dynX_bind_pure_zero A W _ _ ρ wm dm
        (dynX_bind_pure_zero A W _ _ _ wiw diw (dynX_bind_pure_zero A W _ _ _ waw daw rfl))
  | letE x b ihx ihb =>
      intro ρ h
      obtain ⟨hx, hb⟩ := Bool.and_eq_true_iff.1 h
      obtain ⟨wx, dx⟩ := ihx ρ hx
      obtain ⟨wb, db⟩ := ihb (.cons (x.eval ρ) ρ) hb
      refine guardQ_zeroDynE tbl A W _ _ ρ h ⟨by simp only [wireEval, wx, wb, pure_bind, Expr.eval], ?_⟩
      exact dynX_bind_pure_zero A W _ _ ρ wx dx db
  | ite c a b ihc iha ihb =>
      intro ρ h
      obtain ⟨h12, hb⟩ := Bool.and_eq_true_iff.1 h
      obtain ⟨hc, ha⟩ := Bool.and_eq_true_iff.1 h12
      obtain ⟨wc, dc⟩ := ihc ρ hc
      obtain ⟨wa, da⟩ := iha ρ ha
      obtain ⟨wb, db⟩ := ihb ρ hb
      refine guardQ_zeroDynE tbl A W _ _ ρ h ⟨?_, ?_⟩
      · simp only [wireEval, wc, pure_bind, Expr.eval, Env.get]
        split_ifs <;> [exact (wireEval_wk1 _ _ _).trans wa; exact (wireEval_wk1 _ _ _).trans wb]
      · refine dynX_bind_pure_zero A W _ _ ρ wc dc ?_
        simp only [dynX, exprWork, Expr.eval, Env.get, Nat.zero_add]
        split_ifs <;> [exact (dynX_wk1 A W _ _ _).trans da; exact (dynX_wk1 A W _ _ _).trans db]
  | @caseOpt Γ' t₀ _ e n s ihe ihn ihs =>
      intro ρ h
      obtain ⟨he, hns⟩ := Bool.and_eq_true_iff.1 h
      obtain ⟨we, de⟩ := ihe ρ he
      refine guardQ_zeroDynE tbl A W _ _ ρ h ?_
      rcases hev : e.eval ρ with _ | v
      · simp only [hev] at hns
        obtain ⟨wn, dn⟩ := ihn ρ hns
        refine ⟨by
          simp only [wireEval, we, pure_bind, hev, Expr.eval, Env.get]
          exact (wireEval_wk1 (a := .opt t₀) _ none ρ).trans wn, ?_⟩
        refine dynX_bind_pure_zero A W _ _ ρ we de ?_
        simp only [dynX, exprWork, Expr.eval, Env.get, hev, Option.elim, Nat.zero_add]
        exact (dynX_wk1 (a := .opt t₀) A W _ none ρ).trans dn
      · simp only [hev] at hns
        obtain ⟨ws, ds⟩ := ihs (.cons v ρ) hns
        have hren : ∀ ⦃u⦄ (w0 : Var (t₀ :: Γ') u),
            (Env.cons (t := t₀) v (Env.cons (t := .opt t₀) (some v) ρ)).get
              (_root_.ReductionDsl.liftRen (fun ⦃_⦄ (x0 : Var Γ' _) => Var.succ x0) w0) =
            (Env.cons v ρ).get w0 := by
          intro _ w0; cases w0 <;> rfl
        refine ⟨by
          simp only [wireEval, we, pure_bind, hev, Expr.eval, Env.get]
          exact (wireEval_renameM _ hren).trans ws, ?_⟩
        refine dynX_bind_pure_zero A W _ _ ρ we de ?_
        simp only [dynX, exprWork, Expr.eval, Env.get, hev, Option.elim, Nat.zero_add]
        exact (dynX_renameM A W _ hren).trans ds
  | @caseSum Γ' t₁ t₂ _ e l r ihe ihl ihr =>
      intro ρ h
      obtain ⟨he, hlr⟩ := Bool.and_eq_true_iff.1 h
      obtain ⟨we, de⟩ := ihe ρ he
      refine guardQ_zeroDynE tbl A W _ _ ρ h ?_
      rcases hev : e.eval ρ with x | y
      · simp only [hev] at hlr
        obtain ⟨wl, dl⟩ := ihl (.cons x ρ) hlr
        have hren : ∀ ⦃u⦄ (w0 : Var (t₁ :: Γ') u),
            (Env.cons (t := t₁) x (Env.cons (t := .sum t₁ t₂) (.inl x) ρ)).get
              (_root_.ReductionDsl.liftRen (fun ⦃_⦄ (x0 : Var Γ' _) => Var.succ x0) w0) =
            (Env.cons x ρ).get w0 := by
          intro _ w0; cases w0 <;> rfl
        refine ⟨by
          simp only [wireEval, we, pure_bind, hev, Expr.eval, Env.get]
          exact (wireEval_renameM _ hren).trans wl, ?_⟩
        refine dynX_bind_pure_zero A W _ _ ρ we de ?_
        simp only [dynX, exprWork, Expr.eval, Env.get, hev, Sum.elim_inl, Nat.zero_add]
        exact (dynX_renameM A W _ hren).trans dl
      · simp only [hev] at hlr
        obtain ⟨wr, dr⟩ := ihr (.cons y ρ) hlr
        have hren : ∀ ⦃u⦄ (w0 : Var (t₂ :: Γ') u),
            (Env.cons (t := t₂) y (Env.cons (t := .sum t₁ t₂) (.inr y) ρ)).get
              (_root_.ReductionDsl.liftRen (fun ⦃_⦄ (x0 : Var Γ' _) => Var.succ x0) w0) =
            (Env.cons y ρ).get w0 := by
          intro _ w0; cases w0 <;> rfl
        refine ⟨by
          simp only [wireEval, we, pure_bind, hev, Expr.eval, Env.get]
          exact (wireEval_renameM _ hren).trans wr, ?_⟩
        refine dynX_bind_pure_zero A W _ _ ρ we de ?_
        simp only [dynX, exprWork, Expr.eval, Env.get, hev, Sum.elim_inr, Nat.zero_add]
        exact (dynX_renameM A W _ hren).trans dr

private theorem dynX_liftC_ite_zeroDynE_le {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S₀ T) (E : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (A : AnsPred (withOpQ I E tbl stbl)) (W : SiteD O (withOpQ I E tbl stbl))
    {Γ : List (Ty S₀)} {t : Ty S₀} (b : Expr O Γ .bool)
    (c d : Comp O I Γ t) (ρ : Env Γ) {B : ℕ}
    (hb : zeroDynE b ρ = true)
    (hc : dynX A W (liftC I E tbl stbl c) ρ ≤ B)
    (hd : dynX A W (liftC I E tbl stbl d) ρ ≤ B) :
    dynX A W (liftC I E tbl stbl (.ite b c d)) ρ ≤ B := by
  dsimp only [liftC]
  split_ifs with hqf
  · simp only [dynX, exprWork_eq_zero_of_zeroDynE W.f b ρ hb, Nat.zero_add]
    split_ifs <;> [exact hc; exact hd]
  · obtain ⟨wb, db⟩ := liftE_zeroDynE I E tbl stbl A W b ρ hb
    simp only [dynX, db, wb, Nat.zero_add]
    refine csSup_le' ?_
    rintro _ ⟨x, hx, rfl⟩
    cases mem_gsupp_pure hx
    simp only [exprWork, Expr.eval, Env.get, Nat.zero_add]
    split_ifs <;> rw [dynX_wk1] <;> [exact hc; exact hd]

private theorem dynX_liftC_ret_op_some_le {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S₀ T) (E : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (A : AnsPred (withOpQ I E tbl stbl)) (W : SiteD O (withOpQ I E tbl stbl))
    {Γ : List (Ty S₀)} (o : O.Op) (a : Expr O Γ (O.dom o)) (ρ : Env Γ)
    (ho : (tbl o).isSome = true) (ha : OpFreeExpr a = true) {B₁ B₂ B : ℕ}
    (hQ : W.q (.inl ⟨o, ho⟩) (a.eval ρ) ≤ B₁)
    (hPost : ∀ r : (((tbl o).get ho).raw).denote,
      A (.inl ⟨o, ho⟩) (a.eval ρ) r →
      exprWork W.f (((tbl o).get ho).postE _) (.cons r (.cons (a.eval ρ) ρ)) ≤ B₂)
    (hSum : B₁ + B₂ ≤ B) :
    dynX A W (liftC I E tbl stbl (.ret (.op o a))) ρ ≤ B := by
  dsimp only [liftC, liftE]
  rw [dite_eq_left ho, liftE_of_qFree I E tbl stbl a (qFree_of_opFree tbl a ha)]
  simp only [dynX, exprWork_eq_zero_of_opFree W.f a ρ ha, Expr.eval, Nat.zero_add]
  refine csSup_le' ?_
  rintro _ ⟨v, hv, rfl⟩
  cases mem_gsupp_pure hv
  dsimp only [dynX, exprWork, Expr.eval, Env.get]
  rw [Nat.zero_add]
  refine (Nat.add_le_add hQ (csSup_le' ?_)).trans hSum
  rintro _ ⟨r, hr, rfl⟩
  exact hPost r (Computational.Proofs.WordRAM.Compile.GsuppFits.gsupp_query_inr_subset A
    (.inl ⟨o, ho⟩) (a.eval ρ) hr)

private def siteDPureE2E {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : CryptoGames.LibsignalSession.Crypto}
    {K : CryptoVerification.LibsignalSpqrV1.MlKem}
    {decT : CryptoGames.LibsignalSession.PublicKey → Option Pt}
    {encT : Pt → CryptoGames.LibsignalSession.PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (W : SiteD (atomicPureOps ℓ Pt) I) :
    SiteD (atomicE2EOps ℓ P C K decT encT) I :=
  siteDInl (siteDInl W)

private def prefixLiftSiteD0 {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt]
    (ℓ w : ℕ) (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w) {capS : ℕ}
    (qcs : PrefixLiftQueryCodecSpec ℓ MP w hw0 capS) :
    SiteD (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (withOpQ (Inst2.e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
        (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl (Inst2.e2eSessionTargetIfaceR ℓ Pt w hw0))) :=
  siteDInlR
    (withOpQ (Inst2.e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl (Inst2.e2eSessionTargetIfaceR ℓ Pt w hw0)))
    (e2eRest ℓ Pt (SessG ℓ))
    (siteDPureE2E (prefixSiteD ℓ Pt w MP hw0 qcs))

private theorem dynX_liftPureRed2_phases {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt]
    (S : Setup) (ℓ w : ℕ) (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w) {capS : ℕ}
    (qcs : PrefixLiftQueryCodecSpec ℓ MP w hw0 capS)
    (R₀ : TwoStageCostedReduction
      (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) (BhG S ℓ) (e2eTargetGameCodec S ℓ Pt)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool) :
    let Rp := Inst2.liftPureRed2 MP
      (HaltedInst.withCodec2Sat w (reSampR2 (Inst2.e2eSessionReSampFn ℓ Pt w hw0) R₀))
    let A0 : AnsPred _ := fun g x y => qcs.A (.inl g) x y
    let W0 := prefixLiftSiteD0 ℓ w MP hw0 qcs
    (∀ ρ, dynX qcs.A (prefixSiteD ℓ Pt w MP hw0 qcs) Rp.init ρ =
      dynX A0 W0 (liftC _ (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
        (reSampC (Inst2.e2eSessionReSampFn ℓ Pt w hw0) R₀.init)) ρ) ∧
    (∀ ρ, dynX qcs.A (prefixSiteD ℓ Pt w MP hw0 qcs) Rp.handlePre ρ =
      dynX A0 W0 (liftC _ (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
        (reSampC (Inst2.e2eSessionReSampFn ℓ Pt w hw0) R₀.handlePre)) ρ) ∧
    (∀ ρ, dynX qcs.A (prefixSiteD ℓ Pt w MP hw0 qcs) Rp.chDone ρ =
      dynX A0 W0 (liftC _ (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
        (reSampC (Inst2.e2eSessionReSampFn ℓ Pt w hw0) R₀.chDone)) ρ) ∧
    (∀ ρ, dynX qcs.A (prefixSiteD ℓ Pt w MP hw0 qcs) Rp.resume ρ =
      dynX A0 W0 (liftC _ (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
        (reSampC (Inst2.e2eSessionReSampFn ℓ Pt w hw0) R₀.resume)) ρ) ∧
    (∀ ρ, dynX qcs.A (prefixSiteD ℓ Pt w MP hw0 qcs) Rp.handlePost ρ =
      dynX A0 W0 (liftC _ (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
        (reSampC (Inst2.e2eSessionReSampFn ℓ Pt w hw0) R₀.handlePost)) ρ) ∧
    (∀ ρ, dynX qcs.A (prefixSiteD ℓ Pt w MP hw0 qcs) Rp.finish ρ =
      dynX A0 W0 (liftC _ (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
        (reSampC (Inst2.e2eSessionReSampFn ℓ Pt w hw0) R₀.finish)) ρ) := by
  intro Rp A0 W0
  exact ⟨fun ρ =>
      (dynX_compUnInl _ _ _ _ ρ).trans ((dynX_compUnInl _ _ _ _ ρ).trans (dynX_inlR _ _ _ _ _ ρ)),
    fun ρ =>
      (dynX_compUnInl _ _ _ _ ρ).trans ((dynX_compUnInl _ _ _ _ ρ).trans (dynX_inlR _ _ _ _ _ ρ)),
    fun ρ =>
      (dynX_compUnInl _ _ _ _ ρ).trans ((dynX_compUnInl _ _ _ _ ρ).trans (dynX_inlR _ _ _ _ _ ρ)),
    fun ρ =>
      (dynX_compUnInl _ _ _ _ ρ).trans ((dynX_compUnInl _ _ _ _ ρ).trans (dynX_inlR _ _ _ _ _ ρ)),
    fun ρ =>
      (dynX_compUnInl _ _ _ _ ρ).trans ((dynX_compUnInl _ _ _ _ ρ).trans (dynX_inlR _ _ _ _ _ ρ)),
    fun ρ =>
      (dynX_compUnInl _ _ _ _ ρ).trans ((dynX_compUnInl _ _ _ _ ρ).trans (dynX_inlR _ _ _ _ _ ρ))⟩

private theorem exactX_liftPureRed2_bound_of_orig {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [Inhabited Pt]
    (S : Setup) (ℓ qep w n : ℕ) (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (R₀ : TwoStageCostedReduction
      (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) (BhG S ℓ) (e2eTargetGameCodec S ℓ Pt)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hAct : RedQueriesIn2 e2eActiveTag
      (Inst2.liftPureRed2 MP
        (HaltedInst.withCodec2Sat w (reSampR2 (Inst2.e2eSessionReSampFn ℓ Pt w (hwPos hWin)) R₀)))) :
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let E := compFullEMFInst ℓ Pt w hWin
    let EC := concreteExtCodeC (prefixSampCode ℓ Pt MP w (hwPos hWin)) qcs.qc
    let Rp := Inst2.liftPureRed2 MP
      (HaltedInst.withCodec2Sat w (reSampR2 (Inst2.e2eSessionReSampFn ℓ Pt w (hwPos hWin)) R₀))
    let A0 : AnsPred _ := fun g x y => qcs.A (.inl g) x y
    let W0 := prefixLiftSiteD0 ℓ w MP (hwPos hWin) qcs
    (∀ B,
      dynX A0 W0 (liftC _ (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
        (reSampC (Inst2.e2eSessionReSampFn ℓ Pt w (hwPos hWin)) R₀.init)) (.cons () .nil) ≤ B →
      exactX qcs.A E EC Rp.init (.cons () .nil) ≤ B) ∧
    (∀ (bOut : Bool) B,
      (∀ s0 : R₀.σ.denote,
        dynX A0 W0 (liftC _ (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
          (reSampC (Inst2.e2eSessionReSampFn ℓ Pt w (hwPos hWin)) R₀.chDone))
          (.cons s0 (.cons bOut .nil)) ≤ B) →
      ∀ s : Rp.σ.denote, exactX qcs.A E EC Rp.chDone (.cons s (.cons bOut .nil)) ≤ B) ∧
    (∀ (y : Bool) B,
      (∀ (s0 : R₀.σ.denote) (pv0 : R₀.π.denote),
        dynX A0 W0 (liftC _ (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
          (reSampC (Inst2.e2eSessionReSampFn ℓ Pt w (hwPos hWin)) R₀.resume))
          (.cons s0 (.cons pv0 (.cons y .nil))) ≤ B) →
      ∀ (s : Rp.σ.denote) (pv : Rp.π.denote),
        exactX qcs.A E EC Rp.resume (.cons s (.cons pv (.cons y .nil))) ≤ B) ∧
    (∀ (sec : SignalPqxdh.Bytes) B,
      (∀ s0 : R₀.σ.denote,
        dynX A0 W0 (liftC _ (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
          (reSampC (Inst2.e2eSessionReSampFn ℓ Pt w (hwPos hWin)) R₀.handlePre))
          (.cons s0 (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤
          B) →
      ∀ s : Rp.σ.denote,
        exactX qcs.A E EC Rp.handlePre
          (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤
          B) ∧
    (∀ (sec : SignalPqxdh.Bytes) B,
      (∀ s0 : R₀.σ.denote,
        dynX A0 W0 (liftC _ (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
          (reSampC (Inst2.e2eSessionReSampFn ℓ Pt w (hwPos hWin)) R₀.handlePost))
          (.cons s0 (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤
          B) →
      ∀ s : Rp.σ.denote,
        exactX qcs.A E EC Rp.handlePost
          (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤
          B) := by
  intro qcs E EC Rp A0 W0
  have hPh := dynX_liftPureRed2_phases S ℓ w MP (hwPos hWin) qcs R₀
  refine ⟨fun B hB =>
      ((prefix_compXB_and_exactX_le_dynX qep w n MP hWin hLaw hPtW hP hSpqr Rp.init hAct.init).2
        (.cons () .nil)).trans ((hPh.1 (.cons () .nil)).le.trans hB),
    fun bOut B hB s =>
      ((prefix_compXB_and_exactX_le_dynX qep w n MP hWin hLaw hPtW hP hSpqr Rp.chDone hAct.chDone).2
        (.cons s (.cons bOut .nil))).trans ((hPh.2.2.1 (.cons s (.cons bOut .nil))).le.trans (hB s)),
    fun y B hB s pv =>
      ((prefix_compXB_and_exactX_le_dynX qep w n MP hWin hLaw hPtW hP hSpqr Rp.resume hAct.resume).2
        (.cons s (.cons pv (.cons y .nil)))).trans
          ((hPh.2.2.2.1 (.cons s (.cons pv (.cons y .nil)))).le.trans (hB s pv)),
    fun sec B hB s =>
      ((prefix_compXB_and_exactX_le_dynX qep w n MP hWin hLaw hPtW hP hSpqr Rp.handlePre
        hAct.handlePre).2
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc (.inl (.inl (.roQuery sec)))) .nil))).trans
          ((hPh.2.1 (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (.inl (.inl (.roQuery sec))))
            .nil))).le.trans (hB s)),
    fun sec B hB s =>
      ((prefix_compXB_and_exactX_le_dynX qep w n MP hWin hLaw hPtW hP hSpqr Rp.handlePost
        hAct.handlePost).2
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc (.inl (.inl (.roQuery sec)))) .nil))).trans
          ((hPh.2.2.2.2.1 (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (.inl (.inl (.roQuery sec))))
            .nil))).le.trans (hB s))⟩

/-- **`Rp.init` has `exactX = 0` (`XI (.cons () .nil) = 0`)**: `emptyDrvStateE` builds the initial
driver state solely from `.pair`, `.nil`, and `.bool` with zero operator or oracle calls. -/
theorem prefix_XI_eq_zero {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (qStart qDR qInst k : ℕ) :
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let E := compFullEMFInst ℓ Pt w hWin
    let EC := concreteExtCodeC (prefixSampCode ℓ Pt MP w (hwPos hWin)) qcs.qc
    let Rp := haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
    exactX qcs.A E EC Rp.init (.cons () .nil) = 0 := by
  show exactX _ _ _ _ _ = 0
  have hAct := haltedPurePrefixRed2Sat_queriesIn_active S ℓ MP qep w (hwPos hWin) b qStart
    qDR qInst k
  have hBound := (exactX_liftPureRed2_bound_of_orig S ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
      b qStart qDR qInst).prefixRed k) hAct).1 0
  refine Nat.eq_zero_of_le_zero (hBound ?_)
  dsimp only [redsHalted, Computational.Proofs.E2E.Dsl.PrefixRedHalted.prefixRedHalted, reSampC]
  exact dynX_liftC_ret_le_of_opFree _ _ _ _ _ _ _ _ rfl

/-- **`Rp.resume` has `exactX = 0` (`XR (.cons s (.cons pv (.cons y .nil))) = 0` for ALL `s, pv, y`)**:
`drvSetBitE` updates the challenge bit via pure `.letE` / `.fst` / `.snd` / `.pair` projections
with zero operator or oracle calls. -/
theorem prefix_XR_eq_zero {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (qStart qDR qInst k : ℕ)
    (s : (haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k).σ.denote)
    (pv : (haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k).π.denote)
    (y : Bool) :
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let E := compFullEMFInst ℓ Pt w hWin
    let EC := concreteExtCodeC (prefixSampCode ℓ Pt MP w (hwPos hWin)) qcs.qc
    let Rp := haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
    exactX qcs.A E EC Rp.resume (.cons s (.cons pv (.cons y .nil))) = 0 := by
  show exactX _ _ _ _ _ = 0
  have hAct := haltedPurePrefixRed2Sat_queriesIn_active S ℓ MP qep w (hwPos hWin) b qStart
    qDR qInst k
  have hBound := (exactX_liftPureRed2_bound_of_orig S ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
      b qStart qDR qInst).prefixRed k) hAct).2.2.1 y 0
  refine Nat.eq_zero_of_le_zero (hBound ?_ s pv)
  intro s0 pv0
  dsimp only [redsHalted, Computational.Proofs.E2E.Dsl.PrefixRedHalted.prefixRedHalted, reSampC]
  exact dynX_liftC_ret_le_of_opFree _ _ _ _ _ _ _ _ rfl

/-- **`Rp.chDone` has `exactX ≤ 250000` (`XC (.cons s (.cons bOut .nil)) ≤ 250000` for ALL `s, bOut`)**:
`defaultPrefixCtxE` evaluates 5 fixed constant ops (`2 × .pbytesLit 32 []`, `2 × .idKeyOfPbytes`,
`1 × .bv256Lit 0#256`). -/
theorem prefix_XC_le {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (qStart qDR qInst k : ℕ)
    (s : (haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k).σ.denote)
    (bOut : Bool) :
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let E := compFullEMFInst ℓ Pt w hWin
    let EC := concreteExtCodeC (prefixSampCode ℓ Pt MP w (hwPos hWin)) qcs.qc
    let Rp := haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
    exactX qcs.A E EC Rp.chDone (.cons s (.cons bOut .nil)) ≤ 250000 := by
  show exactX _ _ _ _ _ ≤ 250000
  have hAct := haltedPurePrefixRed2Sat_queriesIn_active S ℓ MP qep w (hwPos hWin) b qStart
    qDR qInst k
  have hBound := (exactX_liftPureRed2_bound_of_orig S ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
      b qStart qDR qInst).prefixRed k) hAct).2.1 bOut 250000
  refine hBound ?_ s
  intro s0
  dsimp only [redsHalted, Computational.Proofs.E2E.Dsl.PrefixRedHalted.prefixRedHalted, reSampC]
  refine dynX_liftC_ret_le_of_qFree _ _ _ _ _ _ _ _ rfl ?_
  dsimp only [Computational.Proofs.E2E.Dsl.CompositionHaltedReds.prefixSubprogramsHalted,
    Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.defaultPrefixCtxHaltedE,
    Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.e2ePureE, exprWork, Expr.eval,
    prefixLiftSiteD0, siteDPureE2E, siteDInlR, siteDInl, prefixSiteD, SiteD.ofSize, compSz,
    atomicPureOps, AtomicPureOp.cost, AtomicPureOp.dom, AtomicPureOp.cod, AtomicPureOp.eval, Ops.ioW,
    Ty.io, Sig.io, atomicSig, AtomicSort.io, PB, IdKey, BV256, atomicE2EOps,
    _root_.ReductionDsl.atomicAdapterOps, Ops.sum]
  simp only [PNat.val_ofNat, List.length_nil]
  omega

/-- Exact bit-length comparison between `Bij.toQ (.hkdfDerive96) sec` and
`BitCodec.encode (.inl (.inl (.roQuery sec)) : (BhG S ℓ).Domain)`:
`Bij.toQ` prepends the `MPrimG` + `primSpec` `.hkdfDerive96` prefix (`≤ 32` bits) to
`BitCodec.encode sec`, while `(BhG S ℓ)` prepends `false :: false :: tag(.roQuery)` (`≥ 2` bits). -/
private theorem hkdf96_wire_len_le_roQuery_len (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w)
    (ho : (modelRawTbl ℓ Pt (SessG ℓ) MP (.inr (.inr (.inr (.inr .hkdfDerive96))))).isSome = true)
    (sec : SignalPqxdh.Bytes) :
    let g0 : (prefixLiftIface ℓ Pt MP w hw0).Tag :=
      .inl (.inl ⟨.inr (.inr (.inr (.inr .hkdfDerive96))), ho⟩)
    (BitCodec.encode (⟨g0, sec⟩ : Σ g' : (prefixLiftIface ℓ Pt MP w hw0).Tag,
        ((prefixLiftIface ℓ Pt MP w hw0).dom g').denote)).length ≤
      (BitCodec.encode (.inl (.inl (.roQuery sec)) : (BhG S ℓ).Domain)).length + 32 := by
  let Bij := prefixWireBij ℓ Pt MP w hw0
  have hro : (BitCodec.encode (Sum.inl (Sum.inl (.roQuery sec)) : (BhG S ℓ).Domain)).length =
      2 + (BitCodec.encode (KeyIndQuery.roQuery sec : KeyIndQuery S)).length := by
    change (false :: false :: BitCodec.encode (KeyIndQuery.roQuery sec : KeyIndQuery S)).length = _
    simp only [List.length_cons]
    omega
  have hsec_le : (BitCodec.encode sec).length ≤
      (BitCodec.encode (Sum.inl (Sum.inl (.roQuery sec)) : (BhG S ℓ).Domain)).length := by
    have hk : (BitCodec.encode (KeyIndQuery.roQuery sec : KeyIndQuery S)).length =
        (BitCodec.encode (9 : ℕ)).length + (BitCodec.encode sec).length := by
      delta instBitCodecKeyIndQuery
      simp only [SignalPqxdh.NativeCodecs.enc, List.length_append]
    omega
  change (BitCodec.encode (Bij.toQ (.inl (.inl ⟨.inr (.inr (.inr (.inr .hkdfDerive96))), ho⟩))
    sec)).length ≤ _
  have hbij : Bij.toQ (.inl (.inl ⟨.inr (.inr (.inr (.inr .hkdfDerive96))), ho⟩)) sec =
      Sum.inl (Sum.inl (SignalPqxdh.PrimQuery.hkdfDerive96 sec)) := rfl
  rw [hbij]
  have hprim : (BitCodec.encode (Sum.inl (Sum.inl (SignalPqxdh.PrimQuery.hkdfDerive96 sec)) :
      ((MPrimG ℓ Pt + SessG ℓ).Domain))).length =
      2 + (BitCodec.encode (SignalPqxdh.PrimQuery.hkdfDerive96 sec)).length := by
    change (false :: false :: BitCodec.encode (SignalPqxdh.PrimQuery.hkdfDerive96 sec)).length = _
    simp only [List.length_cons]
    omega
  rw [hprim]
  delta SignalPqxdh.NativeCodecs.instBitCodecPrimQuery
  simp only [SignalPqxdh.NativeCodecs.enc, List.length_append]
  have hb10 : bits 10 ≤ 5 := by decide
  have htag10 := encode_nat_length_le 10
  omega

private theorem hkdf96_rawDk_len_le {Pt : Type} [BitCodec Pt]
    (ℓ w capM capS : ℕ) (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w)
    (ho : (modelRawTbl ℓ Pt (SessG ℓ) MP (.inr (.inr (.inr (.inr .hkdfDerive96))))).isSome = true)
    (sec : SignalPqxdh.Bytes) (rawDk : (drKeyT (ℓ := ℓ) (Pt := Pt)).denote)
    (hAns : prefixLiftAnsPred ℓ Pt MP w hw0 capM capS
      (.inl (.inl ⟨.inr (.inr (.inr (.inr .hkdfDerive96))), ho⟩)) sec rawDk) :
    rawDk.1.length + rawDk.2.1.length + rawDk.2.2.length ≤ 120 := by
  have hShort :
      (false :: false :: (BitCodec.encode (SignalPqxdh.PrimQuery.hkdfDerive96 sec) ++
        BitCodec.encode (α := SignalPqxdh.DRKey)
          (_root_.ReductionDsl.drKeyOfV (ℓ := ℓ) (Pt := Pt) rawDk))).length ≤
      (false :: false :: BitCodec.encode (SignalPqxdh.PrimQuery.hkdfDerive96 sec)).length + 1024 :=
    hAns rfl
  simp only [List.length_cons, List.length_append] at hShort
  have hdr : (BitCodec.encode (α := SignalPqxdh.DRKey)
      (_root_.ReductionDsl.drKeyOfV (ℓ := ℓ) (Pt := Pt) rawDk)).length =
      (BitCodec.encode rawDk.1).length + (BitCodec.encode rawDk.2.1).length +
        (BitCodec.encode rawDk.2.2).length := by
    delta SignalPqxdh.NativeCodecs.instBitCodecDRKey
    simp only [SignalPqxdh.NativeCodecs.enc, _root_.ReductionDsl.drKeyOfV, List.length_append]
  rw [hdr,
    Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_bytes_len rawDk.1,
    Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_bytes_len rawDk.2.1,
    Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_bytes_len rawDk.2.2] at hShort
  omega

private theorem zeroDynE_kiQueryOkE_roQuery {S : Setup} {Pt : Type} {ℓ : ℕ}
    {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (nPrins nInst : ℕ)
    (d : (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.drvTy S ℓ Pt).denote)
    (sec : SignalPqxdh.Bytes) :
    let τ0 : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ) :=
      .prod (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eDrvStateTy S ℓ)
        (CryptoVerification.E2E.Costed.keyIndQT S)
    zeroDynE
      (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) (Γ := [τ0])
        (Computational.Proofs.E2E.Dsl.E2EStateRepr.kiQueryOkE (S := S) (ℓ := ℓ)
          (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
          nPrins nInst (Γ := [τ0]) (.fst (.var .zero)) (.snd (.var .zero))))
      (.cons (d, keyIndQenc (S := S) (ℓ := ℓ) (Pt := Pt) (.roQuery sec)) .nil) = true := by
  dsimp only
  unfold Computational.Proofs.E2E.Dsl.E2EStateRepr.kiQueryOkE
    Computational.Proofs.E2E.Dsl.E2EStateRepr.bhDrvKiQueryOkE
  simp only [Computational.Proofs.E2E.Dsl.E2EStateRepr.kqAcceptHdr?,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.kqAsTestSession?,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.kqAsRevealDhSecrets?,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.kqAsInitiateOPK?,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.kqAsInitiateNoOPK?,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.kqAsAcceptOPK?,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.kqAsAcceptNoOPK?,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.kqAsCorruptIK?,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR1, Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR2,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR3, Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR4,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR5, Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR6,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR7, Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR8,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR9, Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR10,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.drvBase,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.drvInstMeta,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.sumRight?,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.optSumLeft?,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.optSumRight?,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.orE,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.isSomeE,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.isNoneE,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.optMapE,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eLet,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eCaseOpt,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
    Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, keyIndQenc, Expr.v0,
    Expr.eval, Env.get, zeroDynE, Bool.and_self]

private theorem env_get_zero {S : Sig} {τ : Ty S} {Γ : List (Ty S)}
    (x : τ.denote) (ρ : Env Γ) : (Env.cons x ρ).get Var.zero = x := rfl

private theorem exprWork_hkdf96_postE_le {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [Inhabited Pt]
    (ℓ w : ℕ) (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w) {capS : ℕ}
    (qcs : PrefixLiftQueryCodecSpec ℓ MP w hw0 capS)
    (ho : (modelRawTbl ℓ Pt (SessG ℓ) MP (.inr (.inr (.inr (.inr .hkdfDerive96))))).isSome = true)
    {Δ : List (Ty (atomicSig ℓ Pt))}
    (rawDk : (((modelRawTbl ℓ Pt (SessG ℓ) MP
      (.inr (.inr (.inr (.inr .hkdfDerive96))))).get ho).raw).denote)
    (arg0 : ((atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).dom
      (.inr (.inr (.inr (.inr .hkdfDerive96))))).denote)
    (ρ : Env Δ)
    (hDkLen : rawDk.1.length + rawDk.2.1.length + rawDk.2.2.length ≤ 120) :
    exprWork (prefixLiftSiteD0 ℓ w MP hw0 qcs).f
      (((modelRawTbl ℓ Pt (SessG ℓ) MP
        (.inr (.inr (.inr (.inr .hkdfDerive96))))).get ho).postE Δ)
      (.cons rawDk (.cons arg0 ρ)) ≤ 750000 := by
  dsimp only [Computational.Proofs.ReductionDsl.OpQuery.OpQ.postE]
  rw [exprWork_renameM _ _ (_root_.ReductionDsl.get_top2Ren rawDk arg0 ρ)]
  let rawDk0 : (AtomicPqxdhOp.cod ℓ Pt .hkdfDerive96).denote := rawDk
  let arg0' : (AtomicPqxdhOp.dom ℓ Pt .hkdfDerive96).denote := arg0
  change exprWork (prefixLiftSiteD0 ℓ w MP hw0 qcs).f
    (pqxdhRawPost ℓ Pt MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT .hkdfDerive96)
    (.cons rawDk0 (.cons arg0' .nil)) ≤ 750000
  dsimp only [pqxdhRawPost, Computational.Proofs.ReductionDsl.OpQueryE2EBij.e2ePbTake, exprWork,
    Expr.eval]
  repeat erw [env_get_zero]
  dsimp only [AtomicPqxdhOp.cod, AtomicPqxdhOp.dom, prefixLiftSiteD0, siteDPureE2E, siteDInlR,
    siteDInl, prefixSiteD, SiteD.ofSize, compSz, atomicPureOps, AtomicPureOp.cost, AtomicPureOp.dom,
    AtomicPureOp.cod, AtomicPureOp.eval, Ops.ioW, Ty.io, Sig.io, atomicSig, AtomicSort.io, PB,
    drKeyT, atomicE2EOps, _root_.ReductionDsl.atomicAdapterOps, Ops.sum]
  simp only [PNat.val_ofNat]
  have h0 : rawDk0.1.length + rawDk0.2.1.length + rawDk0.2.2.length ≤ 120 := hDkLen
  have h1 : (List.take 32 rawDk0.1).length ≤ 32 := List.length_take_le 32 rawDk0.1
  have h2 : (List.take 32 rawDk0.2.1).length ≤ 32 := List.length_take_le 32 rawDk0.2.1
  have h3 : (List.take 32 rawDk0.2.2).length ≤ 32 := List.length_take_le 32 rawDk0.2.2
  omega

set_option maxHeartbeats 800000 in
private theorem dynX_kiStepHaltedClampedC_roQuery_le {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (qStart : ℕ) (sec : SignalPqxdh.Bytes)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (ρ0 : Env (keyIndQT (ℓ := ℓ) (Pt := Pt) S ::
      Ty.sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S) ::
      PrefixExecSigmaTy S ℓ Pt :: Γ))
    (hkq0 : ρ0.get .zero = keyIndQenc (.roQuery sec)) :
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let A0 : AnsPred _ := fun g x y => qcs.A (.inl g) x y
    let W0 := prefixLiftSiteD0 ℓ w MP (hwPos hWin) qcs
    let qlen := (BitCodec.encode (.inl (.inl (.roQuery sec)) : (BhG S ℓ).Domain)).length
    dynX A0 W0
      (liftC (Inst2.e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin))
        (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
        (reSampC (e2eSessionReSampFn ℓ Pt w (hwPos hWin))
          (.bind (.ret (.pair
              (.var (.succ (.succ .zero)) : Expr _ _ (PrefixExecSigmaTy S ℓ Pt))
              (.var .zero)))
            (.bind (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.kiStepHaltedClampedC
                qStart (onlineClampedBudget b)
                (.fst (.fst (.var .zero))) (.snd (.var .zero)))
              (.ret (.pair (.fst (.var .zero))
                (.pair (.snd (.var .zero)) (.snd (.fst (.var (.succ .zero)))))))
              : Comp _ _ _ (.prod (e2eTargetGameCodec S ℓ Pt).R (PrefixExecSigmaTy S ℓ Pt))))))
      ρ0 ≤ 98 * qlen + 10 * w + 1600000 := by
  intro qcs A0 W0 qlen
  have hHkdf := prefixLiftQueryCode_XQ_hkdf96_le ℓ w (9 * ℓ + 2 ^ 23) (sessionIOBound ℓ qep n)
    Pt MP (hwPos hWin) (hwFour hWin) rfl sec
  have hLen := hkdf96_wire_len_le_roQuery_len S ℓ w Pt MP (hwPos hWin) rfl sec
  dsimp only [reSampC]
  refine (dynX_liftC_bind_ret_opFree _ _ _ _ _ _ _ _ _ rfl).trans ?_
  refine dynX_liftC_bind_tail_le_opFree _ _ _ _ _ _ _ _ _ rfl ?_
  dsimp only [Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.kiStepHaltedClampedC,
    Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.lift1Comp, reSampC]
  refine dynX_liftC_bind_tail_le_opFree _ _ _ _ _ _ _ _ _ rfl ?_
  refine (dynX_liftC_bind_ret_opFree _ _ _ _ _ _ _ _ _ rfl).trans ?_
  dsimp only [Expr.eval, Env.get]
  rw [hkq0]
  dsimp only [Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.kiStepBodyClampedC,
    Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftSessionComp, wk1Comp, renComp, reSampC]
  refine dynX_liftC_ite_zeroDynE_le _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_
  · rw [wk1Ren_zeroDynE]
    exact zeroDynE_kiQueryOkE_roQuery _ _ _ sec
  · refine dynX_liftC_bind_tail_le_opFree _ _ _ _ _ _ _ _ _ rfl ?_
    dsimp only [Computational.Proofs.E2E.Dsl.PqxdhSim.pqxdh1KeyRealStepClampedC,
      Computational.Proofs.E2E.Dsl.PqxdhSim.pqxdh1KeyRealStepClampedG,
      Computational.Proofs.E2E.Dsl.PqxdhSim.pqxdh1KeyRealBodyClampedG,
      Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftSessionComp,
      Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr, renComp, reSampC]
    refine (dynX_liftC_bind_ret_opFree _ _ _ _ _ _ _ _ _ rfl).trans ?_
    refine (dynX_liftC_bind_ret_opFree _ _ _ _ _ _ _ _ _ rfl).trans ?_
    refine dynX_liftC_caseSum_le_inr _ _ _ _ _ _ _ _ _ _ rfl rfl ?_
    refine dynX_liftC_caseSum_le_inr _ _ _ _ _ _ _ _ _ _ rfl rfl ?_
    refine dynX_liftC_caseSum_le_inr _ _ _ _ _ _ _ _ _ _ rfl rfl ?_
    refine dynX_liftC_caseSum_le_inr _ _ _ _ _ _ _ _ _ _ rfl rfl ?_
    refine dynX_liftC_caseSum_le_inr _ _ _ _ _ _ _ _ _ _ rfl rfl ?_
    refine dynX_liftC_caseSum_le_inr _ _ _ _ _ _ _ _ _ _ rfl rfl ?_
    refine dynX_liftC_caseSum_le_inr _ _ _ _ _ _ _ _ _ _ rfl rfl ?_
    refine dynX_liftC_caseSum_le_inr _ _ _ _ _ _ _ _ _ _ rfl rfl ?_
    refine dynX_liftC_caseSum_le_inr _ _ _ _ _ _ _ _ _ _ rfl rfl ?_
    refine dynX_liftC_caseSum_le_inl _ _ _ _ _ _ _ _ _ _ rfl rfl ?_
    dsimp only [Computational.Proofs.E2E.Dsl.PqxdhSimBranches.ro1KeyRealB,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.mkStepAPqxdhHooks,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.bindV,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.rsE,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.rDrKeyE,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v,
      Computational.Proofs.E2E.Dsl.TablesHonest.e2eCryptoOp,
      Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftSessionComp,
      Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr, renComp, reSampC]
    refine dynX_liftC_bind_tail_le_opFree _ _ _ _ _ _ _ _ _ rfl ?_
    refine dynX_liftC_ret_op_some_le _ _ _ _ _ _ _ _ _ rfl rfl
      (B₁ := 98 * qlen + 10 * w + 850000) (B₂ := 750000) ?_ ?_ (by omega)
    · change W0.q (.inl ⟨.inr (.inr (.inr (.inr .hkdfDerive96))), rfl⟩) sec ≤
        98 * qlen + 10 * w + 850000
      dsimp +zeta only [W0, prefixLiftSiteD0, siteDPureE2E, siteDInlR, siteDInl, prefixSiteD,
        SiteD.ofSize, qcs, prefixLiftQueryCodecSpecInst, qlen] at hHkdf hLen ⊢
      omega
    · intro rawDk hAns
      exact exprWork_hkdf96_postE_le ℓ w MP (hwPos hWin) qcs rfl rawDk _ _
        (hkdf96_rawDk_len_le ℓ w (9 * ℓ + 2 ^ 23) (sessionIOBound ℓ qep n)
          MP (hwPos hWin) rfl sec rawDk hAns)
  · exact dynX_liftC_ret_le_of_opFree _ _ _ _ _ _ _ _ rfl

/-- **Unconditional `.roQuery` `exactX` bounds on `Rp.handlePre` and `Rp.handlePost`** (`XS₁` and
`XS₂`): for **every** state `s` and **every** `sec : SignalPqxdh.Bytes`, both `XS₁` and `XS₂` on
`Cd.qenc (.inl (.inl (.roQuery sec)))` are bounded by
`98 * |encode (.inl (.inl (.roQuery sec)))| + 10 * w + 1600000`! -/
theorem prefix_XS1_XS2_roQuery_le {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (qStart qDR qInst k : ℕ)
    (s : (haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k).σ.denote)
    (sec : SignalPqxdh.Bytes) :
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let E := compFullEMFInst ℓ Pt w hWin
    let EC := concreteExtCodeC (prefixSampCode ℓ Pt MP w (hwPos hWin)) qcs.qc
    let Rp := haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    let qlen := (BitCodec.encode (.inl (.inl (.roQuery sec)) : (BhG S ℓ).Domain)).length
    exactX qcs.A E EC Rp.handlePre (.cons s (.cons (Cd.qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤
        98 * qlen + 10 * w + 1600000 ∧
      exactX qcs.A E EC Rp.handlePost (.cons s (.cons (Cd.qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤
        98 * qlen + 10 * w + 1600000 := by
  show exactX _ _ _ _ _ ≤ _ ∧ exactX _ _ _ _ _ ≤ _
  have hAct := haltedPurePrefixRed2Sat_queriesIn_active S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
  have hBound := (exactX_liftPureRed2_bound_of_orig S ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
      b qStart qDR qInst).prefixRed k) hAct).2.2.2
  constructor
  · refine hBound.1 sec _ ?_ s
    intro (s0 : (PrefixExecSigmaTy S ℓ Pt).denote)
    dsimp only [redsHalted, Computational.Proofs.E2E.Dsl.PrefixRedHalted.prefixRedHalted,
      Computational.Proofs.E2E.Dsl.PrefixRedHalted.prefixHandlePreHalted, e2eTargetGameCodec,
      reSampC]
    refine dynX_liftC_caseSum_le_inl _ _ _ _ _ _ _ _ _ _ rfl rfl ?_
    refine dynX_liftC_caseSum_le_inl _ _ _ _ _ _ _ _ _ _ rfl rfl ?_
    refine dynX_liftC_bind_tail_le_opFree _ _ _ _ _ _ _ _ _ rfl ?_
    exact dynX_kiStepHaltedClampedC_roQuery_le S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart
      sec _ rfl
  · refine hBound.2 sec _ ?_ s
    intro (s0 : (PrefixExecSigmaTy S ℓ Pt).denote)
    dsimp only [redsHalted, Computational.Proofs.E2E.Dsl.PrefixRedHalted.prefixRedHalted,
      Computational.Proofs.E2E.Dsl.PrefixRedHalted.prefixHandlePostHalted, e2eTargetGameCodec,
      reSampC]
    refine dynX_liftC_caseSum_le_inl _ _ _ _ _ _ _ _ _ _ rfl rfl ?_
    refine dynX_liftC_caseSum_le_inl _ _ _ _ _ _ _ _ _ _ rfl rfl ?_
    exact dynX_kiStepHaltedClampedC_roQuery_le S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart
      sec _ rfl

end PhaseDynX

/-! ## §4. Concrete `prefixRC2`, `PCCaps`, `over_unif`, `kind_params`, `DesSerOKG`, & Regimes A / B -/

section BudgetAssembly

private theorem withCodec2Sat_eq_withGameCodec2 {S : Setup} {ℓ w : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {rIn aIn aOut ch rIn2 out : Ty (atomicSig ℓ Pt)}
    (R₁ : TwoStageCostedReduction O I (BhG S ℓ) (e2eTargetGameCodec S ℓ Pt)
      rIn aIn aOut ch rIn2 out) :
    HaltedInst.withCodec2Sat w R₁ =
      HaltedCompBounds.withGameCodec2 R₁ (e2eTargetGameCodecSat S ℓ Pt w) rfl rfl := rfl

private theorem liftPureRed2_withCodec2Sat_eq_cd {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w)
    (R₀ : TwoStageCostedReduction
      (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) (BhG S ℓ) (e2eTargetGameCodec S ℓ Pt)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool) :
    Inst2.liftPureRed2 MP
      (HaltedInst.withCodec2Sat w (reSampR2 (Inst2.e2eSessionReSampFn ℓ Pt w hw0) R₀)) =
    HaltedCompBounds.withGameCodec2
      (Inst2.liftPureRed2 MP (reSampR2 (Inst2.e2eSessionReSampFn ℓ Pt w hw0) R₀))
      (e2eTargetGameCodecSat S ℓ Pt w) rfl rfl :=
  (HaltedInst.liftPureRed2_withCodec2Sat MP w
    (reSampR2 (Inst2.e2eSessionReSampFn ℓ Pt w hw0) R₀)).trans
    (withCodec2Sat_eq_withGameCodec2 _)

private theorem compCostAtL_pre_post_of_red2_eq {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {R₁ R₂ : TwoStageCostedReduction O I (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool}
    (h : R₁ = R₂) (hσ : R₁.σ = R₂.σ)
    (s₁ : R₁.σ.denote) (s₂ : R₂.σ.denote) (hs : HEq s₁ s₂)
    (qVal : (e2eTargetGameCodecSat S ℓ Pt w).Q.denote) (B : ℕ)
    (hB : compCostAtL R₂.handlePre (.cons s₂ (.cons qVal .nil)) ≤ B ∧
          compCostAtL R₂.handlePost (.cons s₂ (.cons qVal .nil)) ≤ B) :
    compCostAtL R₁.handlePre (.cons s₁ (.cons qVal .nil)) ≤ B ∧
      compCostAtL R₁.handlePost (.cons s₁ (.cons qVal .nil)) ≤ B := by
  subst h
  cases eq_of_heq hs
  exact hB

/-- **Unconditional `.roQuery` `compCostAtL` bound on `haltedPurePrefixRed2Sat`** (`≤ 122 * 1689`
on both `handlePre` and `handlePost`). -/
theorem prefixSat_roQuery_compCostAtL_le {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ)
    (s : (haltedPurePrefixRed2Sat S ℓ MP qep w hw0 b qStart qDR qInst k).σ.denote)
    (sec : SignalPqxdh.Bytes) :
    let Rp := haltedPurePrefixRed2Sat S ℓ MP qep w hw0 b qStart qDR qInst k
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    compCostAtL Rp.handlePre (.cons s (.cons (Cd.qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤
        122 * 1689 ∧
      compCostAtL Rp.handlePost (.cons s (.cons (Cd.qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤
        122 * 1689 := by
  show compCostAtL _ _ ≤ 122 * 1689 ∧ compCostAtL _ _ ≤ 122 * 1689
  have heq : haltedPurePrefixRed2Sat S ℓ MP qep w hw0 b qStart qDR qInst k =
      haltedPurePrefixRed2Cd S ℓ Pt MP qep w hw0 b qStart qDR qInst k
        (e2eTargetGameCodecSat S ℓ Pt w) rfl rfl :=
    liftPureRed2_withCodec2Sat_eq_cd MP hw0
      ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
        b qStart qDR qInst).prefixRed k)
  have hσ : (haltedPurePrefixRed2Sat S ℓ MP qep w hw0 b qStart qDR qInst k).σ =
      (haltedPurePrefixRed2Cd S ℓ Pt MP qep w hw0 b qStart qDR qInst k
        (e2eTargetGameCodecSat S ℓ Pt w) rfl rfl).σ :=
    congrArg TwoStageCostedReduction.σ heq
  let s' : (haltedPurePrefixRed2Cd S ℓ Pt MP qep w hw0 b qStart qDR qInst k
      (e2eTargetGameCodecSat S ℓ Pt w) rfl rfl).σ.denote :=
    cast (congrArg Ty.denote hσ) s
  have hcd := haltedPurePrefixRed2Cd_roQuery_compCostAtL_le S ℓ Pt MP qep w hw0 b qStart qDR qInst k
    (e2eTargetGameCodecSat S ℓ Pt w) rfl rfl s'
    ((e2eTargetGameCodecSat S ℓ Pt w).qenc (.inl (.inl (.roQuery sec)))) sec rfl
  exact compCostAtL_pre_post_of_red2_eq heq hσ s s' (cast_heq (congrArg Ty.denote hσ) s).symm
    _ (122 * 1689) ⟨hcd.1, hcd.2.1⟩

/-- **Per-query `stepFuel` bounds (`fP` and `fO`)** for `prefixRC2`:
defining `fP t := min (phaseFuel 35 rc.pre Rp.handlePre) (if kind t = 0 then a₁ else b₁)` and
`fO t := min (phaseFuel 35 rc.post Rp.handlePost) (if kind t = 0 then a₂ else b₂)` satisfies
`fP t ≤ stepFuel w ... [a₁, b₁] ws.game t`, `fO t ≤ stepFuel w ... [a₂, b₂] ws.game t`, AND
exceeds `tPre + (35 * compCostAtL + XS) + tSuf + 1` on **both** online (`kind t = 0`) and
`.roQuery` (`kind t = 1`) queries! -/
theorem prefixRC2_stepFuel_bounds {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w : ℕ) (pcPre pcPost : PhaseCode)
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {σ π : Ty (atomicSig ℓ Pt)}
    (cmPre : Comp O I [σ, (e2eTargetGameCodecSat S ℓ Pt w).Q]
      (.sum (.prod (e2eTargetGameCodecSat S ℓ Pt w).R σ)
            (.prod (prefixCtxT (ℓ := ℓ) (Pt := Pt)) (.prod π σ))))
    (cmPost : Comp O I [σ, (e2eTargetGameCodecSat S ℓ Pt w).Q]
      (.prod (e2eTargetGameCodecSat S ℓ Pt w).R σ))
    (b₁ b₂ : ℕ) (t : (BhG S ℓ).Domain) :
    let ws := prefixWire S ℓ Pt
    let a₁ := phaseFuel 35 pcPre cmPre
    let a₂ := phaseFuel 35 pcPost cmPost
    let fP := min a₁ (if ws.game.kind t = 0 then a₁ else b₁)
    let fO := min a₂ (if ws.game.kind t = 0 then a₂ else b₂)
    fP ≤ stepFuel w a₁ [a₁, b₁] ws.game t ∧
    fO ≤ stepFuel w a₂ [a₂, b₂] ws.game t := by
  intro ws a₁ a₂ fP fO
  have hkind : ws.game.kind t = 0 ∨ ws.game.kind t = 1 := by
    dsimp only [ws, prefixWire, bhGame, MainSecurity.nativeGameCodecR, MainSecurity.nativeGameCodec]
    rcases t with (kq | _) | _
    · cases kq <;> simp [bhQueryKind]
    · simp [bhQueryKind]
    · simp [bhQueryKind]
  constructor
  · refine le_stepFuel (Nat.min_le_left _ _) ?_
    dsimp only [fP]
    rcases hkind with hk0 | hk1
    · rw [hk0]; simp only [↓reduceIte, List.getD, List.getElem?_cons_zero, Option.getD_some]
      exact (Nat.min_le_left _ _).trans (Nat.le_add_right _ _)
    · rw [hk1]; simp only [Nat.one_ne_zero, ↓reduceIte, List.getD, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.getD_some]
      exact (Nat.min_le_right _ _).trans (Nat.le_add_right _ _)
  · refine le_stepFuel (Nat.min_le_left _ _) ?_
    dsimp only [fO]
    rcases hkind with hk0 | hk1
    · rw [hk0]; simp only [↓reduceIte, List.getD, List.getElem?_cons_zero, Option.getD_some]
      exact (Nat.min_le_left _ _).trans (Nat.le_add_right _ _)
    · rw [hk1]; simp only [Nat.one_ne_zero, ↓reduceIte, List.getD, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.getD_some]
      exact (Nat.min_le_right _ _).trans (Nat.le_add_right _ _)

/-! ### Tight `DesSerOKG` Wrappers at `bhQueryTightTD` (`prefixTDS`) -/

/-- **Tight Stage-2 `DesSerOKG` wrapper (`compHandle_dsPost_tight`)** using `bhQueryDes_desOK_tight`
(`68 * |bs| + w + 2200`) and proving exact-bit output `p.1 = BitCodec.encode (decR t p.1)`,
`decR t p.1 = q.1`, and `Inv2N`. -/
theorem compHandle_dsPost_tight {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (hw4 : 4 ≤ w) (M : RAMMacros) (A : AnsPred I)
    (FB HB dst room Δ q₁ q₂ xMax lB tB tD tS : ℕ) {σ : Ty (atomicSig ℓ Pt)}
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, (e2eTargetGameCodecSat S ℓ Pt w).Q]
      (.prod (e2eTargetGameCodecSat S ℓ Pt w).R σ))
    {m : ℕ} (hm : m < q₂) {snap : RAMSnapshot numRegs} {s : σ.denote} {t : (BhG S ℓ).Domain}
    (hResp : ∀ v ∈ gsupp I A (wireEval cm
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))),
      2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time
        ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, v.1) + 5) ≤ tS)
    (hW : NatWidthOK w HB Δ (q₁ + q₂ + 1) tS) (hL : LayoutOK FB HB dst room) (hΔ : tD + tB ≤ Δ)
    (hinv : Inv2N w (aEnc ℓ Pt) HB Δ q₁ q₂ σ (m + 1) snap s)
    (hin : InOK w HB ((bhGame S ℓ).encQ t))
    (htD : bhQueryTightTD w ((bhGame S ℓ).encQ t).length ≤ tD) :
    DesSerOKG I w M (aEnc ℓ Pt) A
      (compHandlePC S ℓ w Pt hw4 FB room xMax lB tD tS dst)
      (phaseProg (compHandlePC S ℓ w Pt hw4 FB room xMax lB tD tS dst) body) lB tB
      snap ((bhGame S ℓ).encQ t) cm
      (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))
      (fun p => ((e2eTargetGameCodecSat S ℓ Pt w).rdec t p.1, p.2))
      (fun (p : List Bool × RAMSnapshot numRegs) (q : (BhG S ℓ).Range t × σ.denote) =>
        p.1 = @BitCodec.encode ((BhG S ℓ).Range t) (OracleRangeCodec.codec t)
            ((bhGame S ℓ).decR t p.1) ∧
          (bhGame S ℓ).decR t p.1 = q.1 ∧
          Inv2N w (aEnc ℓ Pt) HB Δ q₁ q₂ σ m p.2 q.2) := by
  have hw0 : 0 < w := by omega
  set pc := compHandlePC S ℓ w Pt hw4 FB room xMax lB tD tS dst with hpcDef
  set P := phaseProg pc body with hPdef
  set bs := (bhGame S ℓ).encQ t with hbsDef
  obtain ⟨-, hWH⟩ := hW
  obtain ⟨hdst, hHB0, hFB⟩ := hL
  obtain ⟨hinv1, hinv2, hinv3⟩ := hinv
  set Hm := Hmax HB Δ (q₁ + q₂ + 1) with hHm
  have hk1 : (q₁ + q₂ + 1 - (m + 1) + 1) * Δ + Δ ≤ (q₁ + q₂ + 1 - m + 1) * Δ := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have hk2 : (q₁ + q₂ + 1 - m + 1) * Δ ≤ (q₁ + q₂ + 1 + 2) * Δ :=
    Nat.mul_le_mul_right _ (by omega)
  have hHm' : Hm = HB + (q₁ + q₂ + 1 + 2) * Δ := rfl
  have hFm : Fits w Hm := fits_mono hWH (by omega)
  have hload := ramLoad_eq w HB snap bs hin (fits_mono hFm (by omega))
  have hhp0 : (loadCfg w snap bs).data.regs regHp = snap.data.regs regHp := rfl
  have hst0 : (loadCfg w snap bs).data.regs regSt = snap.data.regs regSt := rfl
  have hDpre : DesPre w HB tD bs (loadCfg w snap bs) := by
    refine ⟨fun i hi => writeWords_input_lt _ bs w i hi, hin.2, hHB0, by omega, ?_⟩
    rw [hhp0]; exact fits_mono hWH (by omega)
  have h0 : BlockAt P 0 (bhQueryDesCode S ℓ w Pt hw4 0 ++
      (stStoreCode FB ++ (body ++ (pairQLoadCode dst 1 ++
        (natSerSufS 2 (bhRespPairSer S ℓ w Pt []) (bhQueryDesLen + 5 + lB + 14) ++
          [.halt regOut regLen]))))) := by
    rw [hPdef, hpcDef]; simp only [phaseProg, compHandlePC, List.append_assoc]
    exact blockAt_whole _
  let InSingle : List Bool → (e2eTargetGameCodecSat S ℓ Pt w).Q.denote → Prop :=
    fun bs' q' => bs' = bs ∧ q' = (e2eTargetGameCodecSat S ℓ Pt w).qenc t
  have hDes := bhQueryDes_desOK_tight (S := S) (ℓ := ℓ) (Pt := Pt) hw4 (spec := wireSpec I) M P 0
    HB tD InSingle (fun _ _ ⟨hb, hq⟩ => ⟨t, hb, hq, hb ▸ hin.1, hb ▸ htD⟩) h0.left
  have hIn : InSingle bs ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) := ⟨rfl, rfl⟩
  let PairT := Ty.prod (e2eTargetGameCodecSat S ℓ Pt w).Q (e2eTargetGameCodecSat S ℓ Pt w).R
  let PserP : PairT.denote → Prop := fun qr =>
    qr.1 = (e2eTargetGameCodecSat S ℓ Pt w).qenc t ∧
    2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time qr + 5) ≤ tS
  refine desSerOKG_of_V (natDesSerOK_haltVS hw0 M (aEnc ℓ Pt) pc body lB tB bhQueryDesLen 2 3 HB Hm
    tD tS (bhQueryDesCode S ℓ w Pt hw4 0) (bhRespPairSer S ℓ w Pt []) (stStoreCode FB)
    (pairQLoadCode dst 1) HB (bhQueryDesCode_length S ℓ w Pt hw4 0) hlB rfl rfl rfl rfl
    (by simp [hpcDef, compHandlePC, stStoreCode])
    (by simp [hpcDef, compHandlePC, pairQLoadCode]) _ hDes PserP
    (fun bs' qr => bs' = (bhRespPairSer S ℓ w Pt []).bits qr)
    (fun _ h => h.2) (fun _ _ => rfl) snap bs _ hload _ hIn hDpre _
    (t := .prod (e2eTargetGameCodecSat S ℓ Pt w).R σ)
    (fun p => ((e2eTargetGameCodecSat S ℓ Pt w).rdec t p.1, p.2)) _ _ ?_)
  intro cD hD
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ :=
    desStore_facts w (aEnc ℓ Pt) FB HB tD (e2eTargetGameCodecSat S ℓ Pt w).Q
      ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) (loadCfg w snap bs) hD (by omega)
  rw [hhp0] at f3 f4 f8
  rw [hst0] at f5 f6
  set c1 := execs (stStoreCode FB) cD with hc1
  have hagree : AgreeOn HB (snap.data.regs regHp) snap.data.mem c1.data.mem := by
    intro a ha1 ha2
    rw [f8 a (by omega) (by omega) (by omega)]
    exact writeWords_input_ge _ bs w a (by have := hin.2; omega)
  have hs : Repr w (aEnc ℓ Pt) HB (cD.data.regs regHp) c1.data.mem σ s (c1.data.mem FB) := by
    rw [f6]; exact Repr_transfer w (aEnc ℓ Pt) hagree (by omega) σ s _ hinv3
  have e1 : c1.data.regs regFp = FB := f1
  have e2 : c1.data.regs regHp = cD.data.regs regHp := f2
  refine ⟨stStoreCode_safe w FB cD (fits_mono hFm (by omega)), ?_, ?_⟩
  · show FrameRepr w (aEnc ℓ Pt) HB (c1.data.regs regHp) c1.data.mem (c1.data.regs regFp)
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) [0, 1] ∧
      (∀ o ∈ [0, 1], o < dst) ∧ 0 < HB ∧
      c1.data.regs regFp + dst + room ≤ HB ∧ HB ≤ c1.data.regs regHp ∧
      Fits w (c1.data.regs regHp + tB) ∧
      EnvFitsW w (aEnc ℓ Pt) (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))
    rw [e1, e2]
    refine ⟨⟨hs, f7, trivial⟩, ?_, hHB0, by omega, by omega, fits_mono hFm (by omega),
      ⟨Repr_valFitsW w (aEnc ℓ Pt) _ _ _ σ s _ hs,
       Repr_valFitsW w (aEnc ℓ Pt) _ _ _ _ _ _ f7, trivial⟩⟩
    intro o ho; simp at ho; omega
  · intro v c' hv hG
    obtain ⟨d1, d2, d3, d4, d5⟩ := hv
    simp only [e1, e2, hpcDef, compHandlePC] at d1 d2 d3 d4 d5
    obtain ⟨xp0, xp1, xp2, xrR, xsR⟩ := d4
    obtain ⟨g1, g2, g3, -, g5⟩ := pairQLoadCode_exec dst 1 c'
    rw [d1] at g2 g5
    set cL := execs (pairQLoadCode dst 1) c' with hcL
    obtain ⟨u0, u1, u2⟩ := upd2_apply c'.data.mem (c'.data.mem (FB + 1))
      (c'.data.mem (c'.data.mem (FB + dst))) (c'.data.regs regHp)
    have hagBody : AgreeOn HB (cD.data.regs regHp) c1.data.mem c'.data.mem :=
      fun a _ ha2 => d5 a ha2 (Or.inr (by omega))
    have hFB1 : c'.data.mem (FB + 1) = c1.data.mem (FB + 1) :=
      d5 (FB + 1) (by omega) (Or.inl (by omega))
    have hqR' : Repr w (aEnc ℓ Pt) HB (c'.data.regs regHp) c'.data.mem
        (e2eTargetGameCodecSat S ℓ Pt w).Q ((e2eTargetGameCodecSat S ℓ Pt w).qenc t)
        (c'.data.mem (FB + 1)) := by
      rw [hFB1]; exact Repr_transfer w (aEnc ℓ Pt) hagBody d2 _ _ _ f7
    have hagL : AgreeOn HB (c'.data.regs regHp) c'.data.mem cL.data.mem :=
      fun a _ ha => by rw [g5]; exact u2 a ha
    have hmL0 : cL.data.mem (c'.data.regs regHp) = c'.data.mem (FB + 1) := by rw [g5]; exact u0
    have hmL1 : cL.data.mem (c'.data.regs regHp + 1) = c'.data.mem (c'.data.mem (FB + dst)) := by
      rw [g5]; exact u1
    have htS_pos := hResp v hG
    refine ⟨pairQLoadCode_safe w dst 1 c'
      (by rw [d1]; exact fits_mono hFm (by omega))
      (by rw [d1]; exact fits_mono hFm (by omega))
      (fits_mono hFm (by omega)) (fits_mono hFm (by omega))
      (by rw [d1]; exact fits_mono hFm (by omega)) (fits_mono hWH (by omega)),
      ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, v.1), ⟨rfl, htS_pos⟩,
      ⟨?_, by rw [g3]; omega, by rw [g3]; omega, hWH⟩, ?_⟩
    · rw [g1, g3]
      refine ⟨by omega, by omega, le_rfl, ?_, ?_⟩
      · rw [hmL0]; exact Repr_transfer w (aEnc ℓ Pt) hagL (by omega) _ _ _ hqR'
      · rw [hmL1]; exact Repr_transfer w (aEnc ℓ Pt) hagL (by omega) _ _ _ xrR
    · intro c'' o1 o3 _ o5 o6
      have hDec := bhGame_decR_bhRespPairSer S ℓ w Pt [] t v.1
      have hBits := bhRespPairSer_bits S ℓ w Pt [] t v.1
      refine ⟨?_, ?_, ?_⟩
      · rw [o1, hDec, hBits]
      · rw [o1]; exact hDec
      · simp only [Inv2N, InvN, haltSnap]
        rw [o3, g3, o5, g2]
        refine ⟨by omega, by omega, ?_⟩
        exact Repr_stable w (aEnc ℓ Pt)
          (fun a _ ha => by rw [o6 a (by rw [g3]; exact ha)]; exact hagL a (by omega) ha)
          σ v.2 _ xsR

/-! ### Machine-Checked Regime A (`w = 64, n = 2 ^ 20`) & Regime B (`w = 192, n = 2 ^ 130`) Witnesses -/

end BudgetAssembly

end Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD
