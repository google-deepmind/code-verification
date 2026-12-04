/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Linker -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.CompGamePhase -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.ExprComp -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.Samplers -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.Inline.EncodeSessionRecord -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.Inline.MFTables -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.PqPhaseCodecAt -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.Auto.PostTouched
import Computational.Proofs.LegacySpec.Game.StatementBinaryHarnessCore
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles
import Computational.Proofs.WordRAM.Compile.CodeSizeCompile
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.CompileCodec
import Computational.Proofs.WordRAM.Compile.CompileCodec2
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.CompileSimOn
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.InlineBlobEq
import Computational.Proofs.WordRAM.Compile.InlineLitOps
import Computational.Proofs.WordRAM.Compile.InlineOps
import Computational.Proofs.WordRAM.Compile.PhaseSim
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.DslWordCodecProofs
import Computational.Proofs.WordRAM.Form1.Cli.AdapterBhBij
import Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.CompositionCodecsLawful
import Computational.Proofs.WordRAM.Form1.GenOKCAt
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly
import Computational.Proofs.WordRAM.Form1.ReSampModelLink
import Computational.Proofs.WordRAM.Form1.RestrictSupport
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.PqxdhLink1Witness
import Computational.Proofs.WordRAM.Native.BitsRdBase
import Computational.Proofs.WordRAM.Native.Code
import Computational.Proofs.WordRAM.Native.DesCost
import Computational.Proofs.WordRAM.Native.DesSlope
import Computational.Proofs.WordRAM.Native.PqAnsBridge
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.PqPhaseCodec
import Computational.Proofs.WordRAM.Native.PqPhaseLaySer
import Computational.Proofs.WordRAM.Native.PqQuerySer
import Computational.Proofs.WordRAM.Native.SerI
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLay
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.RamLib.Instr
import Computational.Proofs.WordRAM.RamLib.Run
import Computational.Proofs.WordRAM.RamLib.Spec
import Computational.Proofs.WordRAM.Session.WireBijIso
import Computational.Proofs.WordRAM.Session.WireTransport

/-!
# Closed `memOK` (`touched < ramTime c_exec qTot nIO`) Sidecar for Hop-1 CLI Adapter (`CliHop1Touched`, TCH-4)

Untrusted, strictly additive proofs-only module closing the `memOK` (`∀ a ∈ c.touched, a <
ramTime c_exec qTot nIO`) and `RAMPhaseHaltsStepAt` obligations of
`CliHop1Linker.CompiledCliHop1ForNative` (`#24 TCH-4`) across **both** Regime A (`w = 64`) and
Regime B (`64 ≤ w ≤ 192`, including `n = 2 ^ 130`):

1. **Re-sampled CLI Hop-1 interface, pure-op `hop1EMF` `ExtOKOnT`, `adapterSampCodeR_ok35HT`, and
   unconditional `ShortAnsNonemptyAt` (§1):**
   * `hop1ExtraTbl_OKT`, `hop1FullTbl_covers`, `hop1EMF_extOKOnT`, and `hop1EMF_extOKOnT_aEnc`
     (`ExtOKOnT` at `B = 35`, `64 ≤ w` over `RAMMacros.none`).
   * `adapterSampCodeR_ok35HT` and `adapterSampCodeR_ok35HT_aEnc` (`SampCodeOKHT` at `B = 35`).
   * `shortAnsNonemptyAt_hop1_uncond`: **100% unconditional** `ShortAnsNonemptyAt` on
     `MPrimGA ℓ X25519Pt + BhGA S ℓ` (zero primitive hypotheses!).
2. **Concrete 7-tag `cliHop1QueryCode` + `QueryCodeOKOn` + `QueryCodeOKOnHT` (`B = 35`) +
   `QueryW (2 ^ 193)` + `QueryLOn 16384` + `QueryR 7` + `honest_to_A` (§2):**
   * `zeroLenGuardAtHT_general` (zero-`hPA` halt-aware guard for `zeroLenGuardBlk cap`, closing
     `.ctl` `Option ℕ` `ValFitsW` via `zeroLenGuardBlk (2 * w + 3)`).
   * `cliSessIdxSer` + `cliSessIdxSer_t` + `cliHop1QueryCode` covering all 7 `E2EAdapterTag` arms
     (`.ki`, `.ctl`, `.tr`, `.ch`, `.dl`, `.ij`, `.cr`).
3. **Parametric & Concrete `ExtOKCHaltOn` / `ExtOKCAtHT` / `GenOKCHT` / `GenOKCFHT` (`costAtS`) /
   `CompOKGHT` Compiler Bridges (§3):**
   * Works both for arbitrary `(A, qc)` satisfying `QueryCodeOKOnHT` and directly for
     `cliHop1ExtCodeC`.
4. **`BhCliG` Response Pair Serializer (`cliRespPairSer`, `BinStT`), Parametric `bhPairHandlePC`,
   `cliHandlePC`, `cliNatRC`, Challenger-Level `< B` Closers, & `RAMPhaseHaltsAt` →
   `RAMPhaseHaltsStepAt` Upgrader (§4):**
   * `cliRespPairSer` + `cliRespPairSer_t` (`CompGamePhase.NSerST`) + `cliRespPairSer_bits` +
     `cliBhGame_decR_cliRespPairSer` + `cliRespPairSer_tS_le`.
   * Parametric `bhPairHandlePC` + `bhPairHandle_desSerOKV` + `bhPairHandlePC_touched_where`, plus
     concrete `cliHandlePC` + `cliHandle_dsStep_strong` + `cliHandlePC_touched_where` + `cliNatRC`.
   * Challenger-level `< B` (`B ≤ ramTime c_exec qTot nIO`) closers `cliNatRC_init_touched_lt`,
     `cliNatRC_handle_touched_lt`, `cliNatRC_finish_touched_lt`, and bundled
     `cliNatRC_phases_haltStep_of_halts` (`RAMPhaseHaltsAt` → `RAMPhaseHaltsStepAt`).
5. **Machine-checked Regime A (`w = 64, n = 2 ^ 20`) & Regime B (`w = 192, n = 2 ^ 130`)
   satisfiability & `≥ 4×` slack witnesses (§5).**
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Cli.CliHop1Touched

open scoped BigOperators
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec OracleRangeCodec RAMBinOp RAMCfg RAMData
  RAMInstr RAMMacros RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMStep RAMWidthOK RAMWordWindow
  ShortAnsAt WireCodec ansBudgetSum nativeWire natToBits packBits ramLoad ramQueryIOK ramRunPhase
  ramStep ramStepWithin ramTime ramTime0 ramTimeK stepFuel supportAnsAt wordsFor writeWords)
open _root_.SignalPqxdh (KeyIndQuery KeyIndResponse QueryBudget Setup keyIndSpec)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32 primAnsBudget)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.RFC7748 (X25519Pt x25519EncT)
open _root_.CryptoGames.SM (RecvResult)
open CryptoVerification.SignalSession (realPEParams)
open CryptoVerification.E2E (BHDRCtlQuery BinState Bytes bhCtlUnStart bhDrCtlSpec
  e2eBhAdapterCodec e2eBhAdapterIface modelPrims realUnreachedPrims)
open CryptoVerification.E2E.Abstract (BhCliGA BhGA MPrimGA cliAdapterStepCostMin cliModelPrimsA
  cliWireMin mprimAnsBudget sessPrimAnsBudget sessionAnsSlack sessionGameAnsBound sessionIOBound)
open CryptoVerification.E2E.RAM (BhCliG BhG MPrimG SessG adapterWire bhGame cliBhGame)
open _root_.ReductionDsl (AtomicPureOp B BV512 BinStT Comp CostedReduction E2EAdapterTag
  E2ESessionTag Env GameCodec Iface Ops PlainT Sig Ty atomicPureOps atomicSig boolToParty
  e2eAdapterCodec e2eSessionTargetIface keyIndQT keyIndRdec keyIndRT partyToBool recvResultDec
  recvResultT sidOfV sidT smQenc smQT smRdec smRT)
open Computational.Proofs.MainSecurity.BitCodecProofs (lawfulBitCodec_addOracleSigma
  lawfulBitCodec_nat lawfulBitCodec_prod lawfulBitCodec_singleOracleSigma lawfulBitCodec_sum)
open Computational.Proofs.ReductionDsl.OpQuery (WireBij)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (adapterIface adapterWireBij)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_nat_len_eq
  sessPrimImpl_shortAnsAt shortAnsAt_singleOracleSigma_iff shortAnsAt_sum_inl_iff
  shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps RedOps)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn QueryCodeOKOn)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compMFOpB compMFOpB_covers)
open Computational.Proofs.WordRAM.Compile.CompileCodec (blockAt_cons_right blockAt_whole)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (DesSerOKV desSerOKG_of_V upd2_apply)
open Computational.Proofs.WordRAM.Compile.CompileRed (DesSerOK PhaseCode RedCode compilePhase
  phaseFuel phaseProg)
open Computational.Proofs.WordRAM.Compile.CompileSim (DesSerOKG)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode blockAt_cast)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryR QueryW SampCode
  concreteCompMapCfmCode concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.InlineBlobEq (inlineE)
open Computational.Proofs.WordRAM.Compile.InlineEncodeSessionRecord (encodeSessionRecordOp)
open Computational.Proofs.WordRAM.Compile.InlineLitOps (atomicLitTbl_covers_bytesLit
  atomicLitTbl_covers_pbytesLit)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW FrameRepr Repr ValFitsW gsupp
  numRegs regFp regHp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.LenGuard (runIn_next)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_of)
open Computational.Proofs.WordRAM.Compile.MacroWord.DesComb (Repr_lower_all)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono navCode navCode_length_le rC rD
  rONE rSB rT rWR rX rZ)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (DetB.len_eq sEnc)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerComb (blockAt_app)
open Computational.Proofs.WordRAM.Compile.Phase (DesPre Hmax InOK InvN LayoutOK Repr_valFitsW
  desStore_facts loadCfg ramLoad_eq regC regLen regOut regSt regT regX stStoreCode
  stStoreCode_safe writeWords_input_ge writeWords_input_lt)
open Computational.Proofs.WordRAM.Compile.PhaseSim (haltSnap)
open Computational.Proofs.WordRAM.Compile.Prims (AgreeOn Repr_stable Repr_transfer execs)
open Computational.Proofs.WordRAM.Compile.QueryG (qEnc regD regQ)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.SpecG (AnsBits)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length)
open Computational.Proofs.WordRAM.Form1.Cli.AdapterBhBij (bhAdapterWireBij)
open Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds (adapterBaseMP)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Linker (bhGoodAns hop1HonestW)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (BhAnsWordWFSat
  bhAnsBudgetTight)
open Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer (DepAnd IsInl IsInr NSerSP
  SubNav bhQueryDesCode bhQueryDesCode_length bhQueryDesLen bhQueryDes_desOK bhQueryTD
  bhRespPairSer compFinishPC compInitPC e2eTargetGameCodecSat keyIndRSerFull keyIndRSerFull_bits
  keyIndRSerFull_time_le natDesSerOK_haltVS natSerSufS natSerSufS_length
  nsersCaseSub nsersConst nsersRaiseStk nsersSub pairQLoadCode pairQLoadCode_exec
  pairQLoadCode_safe sumDispatch)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (AGuardAtHT AGuardOKAt NSerS
  NSerS.ofNSerI codeQueryNS desFOKNT_drop_fits e2eSessChalPrefix e2eSessChalSer
  e2eSessChalSer_bits e2eSessChalSer_len_le e2eSessChalSer_t e2eSessChalSer_time_le
  e2eSessDom_tyFlat encode_nat_length fits_iff_encode_nat_le keyIndChalSer keyIndChalSer_bits
  keyIndChalSer_len_le keyIndChalSer_t keyIndChalSer_time_le keyIndRespDesCode
  keyIndRespDesCode_length keyIndRespDesLen keyIndRespLay keyIndRespLay_frameMax_le
  keyIndResp_desFOKNT noTblBitSlope noTblConst noTblLenB noTblSer noTblSer_bits noTblSer_time_le
  noTblStk nsersProd nwSerCodeS nwSerCodeS_length optBaseTailDesCode optBaseTailDesCode_length
  optBaseTailDesLen optBaseTailTD optBaseTailTD_mono optBaseTail_desFOKNT optRecvResult_layEnc
  optRecvResult_valFitsW primW_codeQueryNS ptWidth queryPrimOKN_stk_HT rrFitsW rrGuardAtHT
  rrGuardBlk rrGuardBlk_length rrGuardLen rrGuardTime sLayKDesCode sLayKDesCode_length sLayKDesLen
  sLayK_desFOKNT sLayK_desFOKNT_of_fits sLayK_frameMax_le sidChalSer sidChalSer_bits
  sidChalSer_len_le sidChalSer_t sidChalSer_time_le sp_e2eSessChalSer sp_keyIndChalSer
  sp_ndes_all sp_nwCode sp_nwSerCodeS sp_optBaseTailDesCode sp_rrGuardBlk
  sp_sessFlatSer sp_sidChalSer sp_zeroLenGuardBlk zeroLenGuardAtHT zeroLenGuardBlk
  zeroLenGuardBlk_length zeroLenGuardOKAt)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds (QueryLOn)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers (bhAnsBudgetTight_le_bound
  compNatFB compNatHB compNatTDF compNatTDI compNatTDS compNatTSF compNatTSI compNatTSS
  compNat_inOK encode_bhG_range_le_of_shortAnsAt)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (compBaseMFTbl compFullEMF
  compFullTbl compOpSizeCap)
open Computational.Proofs.WordRAM.Form1.Composition.WireBij (e2eSessionToQ)
open Computational.Proofs.WordRAM.Form1.CompositionCodecsLawful (lawful_mPrimG_domain)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS)
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (lawful_keyIndQuery
  lawful_keyIndResponse lawful_sessionId)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (shortAnsAt_wireIso_iff
  supportWhere_wireIso_subset)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (RAMPhaseHaltsAt)
open Computational.Proofs.WordRAM.Form1.ReSampModelLink (atomicSampFn)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (mem_supportWhere_bind supportWhere
  supportWhere_subset_support)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_identityKey lawful_party
  lawful_publicKey lawful_sessG_domain)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt)
open Computational.Proofs.WordRAM.Link.PqxdhLink1Witness (shortAnsNonemptyAt_primSpec
  shortAnsNonemptyAt_sum)
open Computational.Proofs.WordRAM.Native.DesCost (layK ndesTD ndesTD_mono)
open Computational.Proofs.WordRAM.Native.Layout (Lay)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (NatWidthOK)
open Computational.Proofs.WordRAM.Native.PqPhaseCodecAt (NatInvAt NatWidthAt)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (nativeWire_decodeOut_encode regLen_ge13)
open Computational.Proofs.WordRAM.Native.PqQuerySer (sp_nserPrefixed)
open Computational.Proofs.WordRAM.Native.SerI (nserNat nserPrefixed)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl)
open Computational.Proofs.WordRAM.Native.SessLay (sLay sLay_layEnc vector_bv8_length)
open Computational.Proofs.WordRAM.Native.SessQuerySer (lawful_wireBij_domCodec regQ_ge13 sEnc_eq_aEnc)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles (PrimW sp_storeSlot_regX)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP smallP_append)
open Computational.Proofs.WordRAM.RamLib.Instr (adv adv_pc condHolds goto goto_data goto_pc
  ramStep_branch ramStep_jump)
open Computational.Proofs.WordRAM.RamLib.Run (InR runIn)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt blockAt_append)
open Computational.Proofs.WordRAM.Session.WireBijIso (WireIso.ofBij)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso ramRunPhase_transport)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (ExtOKOnT InlineTbl.OKT InlineTbl.orElse_OKT
  TouchedBelow runIn_some_mono_T)
open Computational.Proofs.WordRAM.Compile.Touched.CompGamePhase (NSerST bhQueryDes_desOKT
  compFinishPC_touched_where compInitPC_touched_where idxFlatArmS_t keyIndRSerFull_t
  natSerHaltST_spec noTblSer_t nsersCaseSub_t nsersConst_t nsersRaiseStk_t nsersSub_t
  pairQLoadCode_instrsTouchedBelow pairQLoadCode_isSimpleAll)
open Computational.Proofs.WordRAM.Compile.Touched.CompLoops (SampCodeOKHT asmExtOKCAtHT
  concreteCompMapCfmCode_okHT)
open Computational.Proofs.WordRAM.Compile.Touched.ExprComp (asmExtOKCHaltOn compileComp_okAt_onOHT
  compileComp_okOnHT inlineE_extOKOnT loopBase_extOKOnT)
open Computational.Proofs.WordRAM.Compile.Touched.Inline.EncodeSessionRecord
  (encodeSessionRecordOp_OKT)
open Computational.Proofs.WordRAM.Compile.Touched.Inline.MFTables (compBaseMFTbl_OKT)
open Computational.Proofs.WordRAM.Compile.Touched.Native (nserNat_t nserPrefixed_t)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (desSerOKV_touched_where
  desStore_prefix_spec_touched glue_suf_spec_touched ramPhaseHaltsAt_to_ramPhaseHaltsStepAt
  ramRunHaltsAt_mono_post)
open Computational.Proofs.WordRAM.Compile.Touched.Phase (ramLoad_touched_lt)
open Computational.Proofs.WordRAM.Compile.Touched.Queries (controlOrHalt_blockTouched
  isControlOrHalt)
open Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt (BlockExitsHaltTouchedWhere CompOKGHT
  ExtOKCAtHT ExtOKCHaltOn GenOKCFHT GenOKCHT HaltOrExit PrimOKCHT QueryCodeOKOnHT
  blockExitsHaltTouchedWhere_of_det mem_runInOrHalt_inl_iff outCfg runInOrHalt runInOrHaltK
  runInOrHalt_branch runInOrHalt_deadline runInOrHalt_step)
open Computational.Proofs.WordRAM.Compile.Touched.Samplers (atomicSampCodeR_ok35HT')

local instance instBhGRangeBitCodec {S : Setup} {ℓ : ℕ} (t : (BhG S ℓ).Domain) :
    BitCodec ((BhG S ℓ).Range t) :=
  OracleRangeCodec.codec t

local instance instBhCliGRangeBitCodec {S : Setup} {ℓ : ℕ} (t : (BhCliG S ℓ).Domain) :
    BitCodec ((BhCliG S ℓ).Range t) :=
  OracleRangeCodec.codec t

/-! ## §1. Re-Sampled Hop-1 CLI Interface, `hop1EMF` `ExtOKOnT`, `adapterSampCodeR_ok35HT`, & Unconditional `ShortAnsNonemptyAt` -/

section PureOpsAndNonempty

/-- Re-sampled `e2eBhAdapterIface` replacing `atomicBaseSamplers` with macro-free `atomicBaseRand`
via `atomicSampFn`. -/
@[expose] def e2eBhAdapterIfaceR (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (w : ℕ) (hw0 : 0 < w) :
    Iface (atomicSig ℓ Pt) (unifSpec + BhG S ℓ) :=
  reSampI (e2eBhAdapterIface S ℓ Pt) (atomicSampFn ℓ Pt w hw0)

/-- Exact two-sided `WireBij` of `e2eBhAdapterIfaceR` onto `BhG S ℓ`. -/
@[expose] def bhAdapterWireBijR (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (w : ℕ) (hw0 : 0 < w) :
    WireBij (BhG S ℓ) (e2eBhAdapterIfaceR S ℓ Pt w hw0) :=
  let B := bhAdapterWireBij S ℓ Pt
  { toQ := B.toQ
    enc_eq := B.enc_eq
    ofQ := B.ofQ
    ofQ_toQ := B.ofQ_toQ
    toQ_ofQ := B.toQ_ofQ
    ansBack := B.ansBack
    dec_heq := B.dec_heq
    ansFwd := B.ansFwd
    back_fwd := B.back_fwd
    fwd_back := B.fwd_back }

/-- Macro-free lifted compile interface for the Hop-1 CLI adapter over
`unifSpec + (MPrimG ℓ X25519Pt + BhG S ℓ)`. -/
noncomputable abbrev adapterCompileIfaceR (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) :
    Iface (atomicSig ℓ X25519Pt) (unifSpec + (MPrimG ℓ X25519Pt + BhG S ℓ)) :=
  adapterIface ℓ X25519Pt (BhG S ℓ) (adapterBaseMP ℓ)
    (e2eBhAdapterIfaceR S ℓ X25519Pt w hw0)

/-- Two-sided `WireBij` of `adapterCompileIfaceR S ℓ w hw0` onto `MPrimG ℓ X25519Pt + BhG S ℓ`. -/
@[expose] noncomputable def adapterWireBijR (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) :
    WireBij (MPrimG ℓ X25519Pt + BhG S ℓ) (adapterCompileIfaceR S ℓ w hw0) :=
  adapterWireBij ℓ X25519Pt (BhG S ℓ) (adapterBaseMP ℓ)
    (e2eBhAdapterIfaceR S ℓ X25519Pt w hw0) (bhAdapterWireBijR S ℓ X25519Pt w hw0)

@[reducible] noncomputable instance instAdapterDomCodecR (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) :
    BitCodec (Σ g : (adapterCompileIfaceR S ℓ w hw0).Tag,
      ((adapterCompileIfaceR S ℓ w hw0).dom g).denote) :=
  (adapterWireBijR S ℓ w hw0).domCodec

@[reducible] noncomputable instance instAdapterPairCodecR (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) :
    BitCodec (Σ q : (Σ g : (adapterCompileIfaceR S ℓ w hw0).Tag,
      ((adapterCompileIfaceR S ℓ w hw0).dom g).denote),
      (wireSpec (adapterCompileIfaceR S ℓ w hw0)).Range q) :=
  (adapterWireBijR S ℓ w hw0).pairCodec

/-- Unconditional `WireIso` from `wireSpec (adapterCompileIfaceR S ℓ w hw0)` onto
`MPrimG ℓ X25519Pt + BhG S ℓ`. -/
@[expose] noncomputable def adapterWireIsoR (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) :
    WireIso (wireSpec (adapterCompileIfaceR S ℓ w hw0)) (MPrimG ℓ X25519Pt + BhG S ℓ) :=
  WireIso.ofBij (adapterWireBijR S ℓ w hw0)

/-- Macro-free sampler code on `adapterCompileIfaceR S ℓ w hw0` (`SampCodeOKHT` at `B = 35`). -/
@[expose] noncomputable def adapterSampCodeR (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) :
    SampCode (adapterCompileIfaceR S ℓ w hw0) :=
  atomicSampCodeR w hw0 rfl

/-- Saturating `BhCliG S ℓ` game codec clamping `.inr ⟨idx, sq⟩` to `min idx (2 ^ (w - 2))`. -/
@[expose] def e2eBhAdapterCodecSat (S : Setup) (ℓ : ℕ) (Pt : Type := Empty) (w : ℕ) :
    GameCodec (atomicSig ℓ Pt) (BhCliG S ℓ) :=
  { e2eBhAdapterCodec S ℓ Pt with
    qenc
      | .inl q => (e2eBhAdapterCodec S ℓ Pt).qenc (.inl q)
      | .inr ⟨i, sq⟩ => (e2eBhAdapterCodec S ℓ Pt).qenc (.inr ⟨min i (2 ^ (w - 2)), sq⟩) }

open Classical in
/-- Single-op `InlineTbl` covering `.encodeSessionRecord` (`cliAdapterHop1Prog` never uses
`.spqrStateSplit`). -/
@[expose] noncomputable def hop1ExtraTbl (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ) :
    InlineTbl (atomicPureOps ℓ Pt) :=
  fun o => if h : o = .encodeSessionRecord then some (h ▸ encodeSessionRecordOp ℓ Pt w) else none

/-- Full macro-free `ExtCode (atomicPureOps ℓ X25519Pt)` for the Hop-1 CLI adapter. -/
@[expose] noncomputable def hop1EMF (ℓ w : ℕ) : ExtCode (atomicPureOps ℓ X25519Pt) :=
  compFullEMF ℓ X25519Pt w (hop1ExtraTbl ℓ X25519Pt w)

/-- Op-validity predicate for `cliAdapterHop1PureSat`: excludes `.spqrStateSplit` and bounds
`opSize ≤ compOpSizeCap` (`2 ^ 25`). -/
@[expose] def hop1PureOpOK (ℓ : ℕ) (o : AtomicPureOp) : Prop :=
  o ≠ .spqrStateSplit ∧ (atomicPureOps ℓ X25519Pt).opSize o ≤ compOpSizeCap

/-- Polymorphic 7-tag active predicate on `adapterIface`. -/
@[expose] def adapterActiveTag {S : Setup} {ℓ w : ℕ}
    {MP₀ : CryptoVerification.E2E.RAM.ModelPrimArgs ℓ X25519Pt} {hw0 : 0 < w} :
    (adapterIface ℓ X25519Pt (BhG S ℓ) MP₀ (e2eBhAdapterIfaceR S ℓ X25519Pt w hw0)).Tag → Prop
  | .inl (.inr (.inr _)) => True
  | _ => False

/-- Active-tag predicate on `adapterCompileIfaceR`: only the 7 `E2EAdapterTag` constructors. -/
abbrev hop1ActiveTag {S : Setup} {ℓ w : ℕ} {hw0 : 0 < w} :
    (adapterCompileIfaceR S ℓ w hw0).Tag → Prop :=
  @adapterActiveTag S ℓ w (adapterBaseMP ℓ) hw0

theorem hop1ExtraTbl_OKT (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w B : ℕ) (hw : 64 ≤ w) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (hop1ExtraTbl ℓ Pt w) := by
  intro o io h
  dsimp only [hop1ExtraTbl] at h
  split at h
  · next heq =>
      subst heq
      cases h
      exact encodeSessionRecordOp_OKT ℓ Pt w B hw
  · cases h

theorem hop1FullTbl_covers (ℓ w : ℕ) (hw : 64 ≤ w) (o : AtomicPureOp) (ho : hop1PureOpOK ℓ o) :
    (compFullTbl ℓ X25519Pt w (hop1ExtraTbl ℓ X25519Pt w)).Covers o := by
  by_cases hMF : compMFOpB o = true
  · exact InlineTbl.orElse_covers (Or.inl (InlineTbl.orElse_covers (Or.inl
      (compMFOpB_covers ℓ X25519Pt w hw o hMF))))
  · cases o with
    | pbytesLit m v =>
        have hv : v.length ≤ compOpSizeCap := ho.2
        have hv32 : v.length < 2 ^ 32 := by
          unfold compOpSizeCap _root_.ReductionDsl.reductionSizeBudget at hv; omega
        exact InlineTbl.orElse_covers (Or.inl (InlineTbl.orElse_covers (Or.inr
          (atomicLitTbl_covers_pbytesLit ℓ X25519Pt w compOpSizeCap hw m v hv32 hv))))
    | bytesLit m v =>
        have hv : v.length ≤ compOpSizeCap := ho.2
        have hv32 : v.length < 2 ^ 32 := by
          unfold compOpSizeCap _root_.ReductionDsl.reductionSizeBudget at hv; omega
        exact InlineTbl.orElse_covers (Or.inl (InlineTbl.orElse_covers (Or.inr
          (atomicLitTbl_covers_bytesLit ℓ X25519Pt w compOpSizeCap hw m v hv32 hv))))
    | spqrStateSplit => exact absurd rfl ho.1
    | encodeSessionRecord =>
        exact InlineTbl.orElse_covers (Or.inr (by simp [InlineTbl.Covers, hop1ExtraTbl]))
    | _ => simp [compMFOpB] at hMF

/-- **Unconditional `ExtOKOnT` (`64 ≤ w`, `28 ≤ B`) on `hop1EMF ℓ w` under `sEnc`.** -/
theorem hop1EMF_extOKOnT (ℓ w B : ℕ) (hw : 64 ≤ w) (hB : 28 ≤ B) (M : RAMMacros) :
    ExtOKOnT (hop1PureOpOK ℓ) w M (@sEnc (atomicSig ℓ X25519Pt) _) B (hop1EMF ℓ w) := by
  have h := inlineE_extOKOnT (M := M) (compFullTbl ℓ X25519Pt w (hop1ExtraTbl ℓ X25519Pt w))
    (InlineTbl.orElse_OKT (compBaseMFTbl_OKT ℓ X25519Pt w B hw)
      (hop1ExtraTbl_OKT ℓ X25519Pt w B hw))
    hB
  exact
    { findB_ok := h.findB_ok
      anyB_ok := h.anyB_ok
      mapB_ok := h.mapB_ok
      foldrB_ok := h.foldrB_ok
      op_ok := fun o a ga la ra Xa ho ha =>
        h.op_ok o a ga la ra Xa (hop1FullTbl_covers ℓ w hw o ho) ha }

/-- **Unconditional `ExtOKOnT` (`64 ≤ w`, `28 ≤ B`) on `hop1EMF ℓ w` under `aEnc`.** -/
theorem hop1EMF_extOKOnT_aEnc (ℓ w B : ℕ) (hw : 64 ≤ w) (hB : 28 ≤ B) (M : RAMMacros) :
    ExtOKOnT (hop1PureOpOK ℓ) w M (aEnc ℓ X25519Pt) B (hop1EMF ℓ w) := by
  rw [← sEnc_eq_aEnc ℓ X25519Pt]
  exact hop1EMF_extOKOnT ℓ w B hw hB M

/-- **Unconditional `SampCodeOKHT` (`B = 35`, `64 ≤ w`) for `adapterSampCodeR` under `sEnc`.** -/
theorem adapterSampCodeR_ok35HT (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) (hw64 : 64 ≤ w)
    (M : RAMMacros) (A : AnsPred (adapterCompileIfaceR S ℓ w hw0))
    (P : ∀ q : (wireSpec (adapterCompileIfaceR S ℓ w hw0)).Domain,
      (wireSpec (adapterCompileIfaceR S ℓ w hw0)).Range q → Prop) :
    SampCodeOKHT (O := atomicPureOps ℓ X25519Pt) P (w := w) (M := M)
      (enc := @sEnc (atomicSig ℓ X25519Pt) _) (A := A) 35
      (adapterSampCodeR S ℓ w hw0) :=
  atomicSampCodeR_ok35HT' (O := atomicPureOps ℓ X25519Pt) (M := M) P A hw64 rfl

/-- **Unconditional `SampCodeOKHT` (`B = 35`, `64 ≤ w`) for `adapterSampCodeR` under `aEnc`.** -/
theorem adapterSampCodeR_ok35HT_aEnc (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) (hw64 : 64 ≤ w)
    (M : RAMMacros) (A : AnsPred (adapterCompileIfaceR S ℓ w hw0))
    (P : ∀ q : (wireSpec (adapterCompileIfaceR S ℓ w hw0)).Domain,
      (wireSpec (adapterCompileIfaceR S ℓ w hw0)).Range q → Prop) :
    SampCodeOKHT (O := atomicPureOps ℓ X25519Pt) P (w := w) (M := M)
      (enc := aEnc ℓ X25519Pt) (A := A) 35
      (adapterSampCodeR S ℓ w hw0) := by
  rw [← sEnc_eq_aEnc ℓ X25519Pt]
  exact adapterSampCodeR_ok35HT S ℓ w hw0 hw64 M A P

theorem x25519Pt_encode_len_256 (p : X25519Pt) :
    (BitCodec.encode p).length = 256 :=
  vector_bv8_length (x25519EncT p).bytes

theorem x25519Pt_ptWidth_eq : ptWidth X25519Pt = 256 :=
  x25519Pt_encode_len_256 default

private theorem shortAnsNonemptyAt_sessPrimSpec_x25519 (ℓ : ℕ) :
    ShortAnsNonemptyAt (SessionPrim.sessPrimSpec ℓ X25519Pt) (sessPrimAnsBudget ℓ) := by
  let sP := (cliModelPrimsA ℓ (modelPrims (realUnreachedPrims (fun _ => ([], []))) realPEParams)).sP
  have hFit := sessPrimImpl_shortAnsAt ℓ X25519Pt
    (fun p => (x25519Pt_encode_len_256 p).trans_le (by decide))
    sP.C sP.K sP.Dh sP.encPt sP.encT sP.decT sP.lam
  intro sq
  obtain ⟨a, ha⟩ := (SessionPrim.sessPrimImpl ℓ X25519Pt sP.C sP.K sP.Dh sP.encPt sP.encT
    sP.decT sP.lam sq).support_nonempty
  exact ⟨a, hFit sq a ha⟩

private theorem encode_bhSm_sigma_none {ℓ : ℕ}
    (sq : (_root_.CryptoGames.SM.spec (_root_.CryptoGames.LibsignalSession.GhostState Bytes)
      (Plain ℓ) (BitVec 512) Bytes).Domain) :
    ∃ r : (_root_.CryptoGames.SM.spec (_root_.CryptoGames.LibsignalSession.GhostState Bytes)
        (Plain ℓ) (BitVec 512) Bytes).Range sq,
      BitCodec.encode (⟨sq, r⟩ :
        Σ q' : (_root_.CryptoGames.SM.spec (_root_.CryptoGames.LibsignalSession.GhostState Bytes)
            (Plain ℓ) (BitVec 512) Bytes).Domain,
          (_root_.CryptoGames.SM.spec (_root_.CryptoGames.LibsignalSession.GhostState Bytes)
            (Plain ℓ) (BitVec 512) Bytes).Range q') =
        BitCodec.encode sq ++ [false] := by
  rcases sq with (((q | q) | q) | q) | q <;> exact ⟨none, rfl⟩

/-- **100% Unconditional `ShortAnsNonemptyAt`** on `MPrimGA ℓ X25519Pt + BhGA S ℓ` at
`ansBudgetSum (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)` (zero primitive hypotheses!). -/
theorem shortAnsNonemptyAt_hop1_uncond (S : Setup) (ℓ : ℕ) :
    ShortAnsNonemptyAt (MPrimGA ℓ X25519Pt + BhGA S ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)) := by
  have hMPrim : ShortAnsNonemptyAt (MPrimGA ℓ X25519Pt) (mprimAnsBudget ℓ) := by
    have hSum := shortAnsNonemptyAt_sum shortAnsNonemptyAt_primSpec
      (shortAnsNonemptyAt_sessPrimSpec_x25519 ℓ)
    intro mq
    obtain ⟨a, ha⟩ := hSum mq
    refine ⟨a, ?_⟩
    rcases mq with pq | sq <;> exact ha
  refine shortAnsNonemptyAt_sum hMPrim ?_
  rintro ((kq | cq) | ⟨idx, sq⟩)
  · refine ⟨KeyIndResponse.noneResp, ?_⟩
    have hNone : BitCodec.encode KeyIndResponse.noneResp = [false, false] := by
      simp [BitCodec.encode, SignalPqxdh.NativeCodecs.enc, natToBits]
    unfold Computational.Proofs.WordRAM.Link.NativePhaseReloc.ShortAnsAt bhAnsBudgetTight
    change (false :: false :: (BitCodec.encode kq ++ BitCodec.encode KeyIndResponse.noneResp)).length ≤
      (false :: false :: BitCodec.encode kq).length + 2 ^ 17
    rw [hNone]
    simp only [List.length_cons, List.length_append, List.length_nil]
    omega
  · refine ⟨(none : (BhG S ℓ).Range (.inl (.inr cq))), ?_⟩
    unfold Computational.Proofs.WordRAM.Link.NativePhaseReloc.ShortAnsAt bhAnsBudgetTight
    change (false :: true :: (BitCodec.encode cq ++ [false])).length ≤
      (false :: true :: BitCodec.encode cq).length + 2 ^ 17
    simp only [List.length_cons, List.length_append, List.length_nil]
    omega
  · obtain ⟨dAns, hdAns⟩ := encode_bhSm_sigma_none sq
    refine Exists.intro (p := fun r => Computational.Proofs.WordRAM.Link.NativePhaseReloc.ShortAnsAt
        (BhGA S ℓ) (bhAnsBudgetTight S ℓ) (.inr ⟨idx, sq⟩) r) dAns ?_
    have h1Le : 1 ≤ bhAnsBudgetTight S ℓ (.inr ⟨idx, sq⟩) := by
      rcases sq with (((_ | _) | _) | _) | _ <;> dsimp only [bhAnsBudgetTight] <;> omega
    unfold Computational.Proofs.WordRAM.Link.NativePhaseReloc.ShortAnsAt
    change (true :: (BitCodec.encode idx ++ BitCodec.encode (⟨sq, dAns⟩ :
        Σ q' : (_root_.CryptoGames.SM.spec (_root_.CryptoGames.LibsignalSession.GhostState Bytes)
            (Plain ℓ) (BitVec 512) Bytes).Domain,
          (_root_.CryptoGames.SM.spec (_root_.CryptoGames.LibsignalSession.GhostState Bytes)
            (Plain ℓ) (BitVec 512) Bytes).Range q'))).length ≤
      (true :: (BitCodec.encode idx ++ BitCodec.encode sq)).length +
        bhAnsBudgetTight S ℓ (.inr ⟨idx, sq⟩)
    rw [hdAns]
    simp only [List.length_cons, List.length_append, List.length_nil]
    omega

end PureOpsAndNonempty

/-! ## §2. Concrete 7-Tag `cliHop1QueryCode`, `QueryCodeOKOn`, `QueryCodeOKOnHT`, `QueryW`, `QueryLOn`, `QueryR`, & `honest_to_A` -/

section ConcreteQueryCode

/-- Wire-pulled-back `ShortAnsAt` predicate on `adapterCompileIfaceR S ℓ w hw0` for
`ansBudgetSum (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)`. -/
@[expose] noncomputable def hop1WireShortAns (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) :
    ∀ q : (wireSpec (adapterCompileIfaceR S ℓ w hw0)).Domain,
      (wireSpec (adapterCompileIfaceR S ℓ w hw0)).Range q → Prop :=
  ShortAnsAt (wireSpec (adapterCompileIfaceR S ℓ w hw0))
    (ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
      (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ) ∘
      (adapterWireIsoR S ℓ w hw0).toQ)

/-- Answer-encoded suffix bytes on `MPrimG ℓ X25519Pt + BhG S ℓ` for each of the 7 `E2EAdapterTag`s. -/
@[expose] def hop1BhAnsEnc {S : Setup} {ℓ : ℕ} :
    (q : (BhG S ℓ).Domain) → (BhG S ℓ).Range q → List Bool
  | .inl (.inl _), r => BitCodec.encode r
  | .inl (.inr _), r => BitCodec.encode r
  | .inr ⟨_, .inl (.inl (.inl (.inl _)))⟩, r => BitCodec.encode r
  | .inr ⟨_, .inl (.inl (.inl (.inr _)))⟩, r => BitCodec.encode r
  | .inr ⟨_, .inl (.inl (.inr _))⟩, r => BitCodec.encode r
  | .inr ⟨_, .inl (.inr _)⟩, r => BitCodec.encode r
  | .inr ⟨_, .inr _⟩, r => BitCodec.encode r

theorem adapterWireBijR_sigma_split (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w)
    (g0 : E2EAdapterTag)
    (x : ((adapterCompileIfaceR S ℓ w hw0).dom (.inl (.inr (.inr g0)))).denote)
    (y : ((adapterCompileIfaceR S ℓ w hw0).cod (.inl (.inr (.inr g0)))).denote) :
    let g : (adapterCompileIfaceR S ℓ w hw0).Tag := .inl (.inr (.inr g0))
    let Bij := adapterWireBijR S ℓ w hw0
    BitCodec.encode (⟨⟨g, x⟩, y⟩ :
        Σ q : (Σ g' : (adapterCompileIfaceR S ℓ w hw0).Tag,
          ((adapterCompileIfaceR S ℓ w hw0).dom g').denote),
          (wireSpec (adapterCompileIfaceR S ℓ w hw0)).Range q) =
      BitCodec.encode (Bij.toQ g x) ++
        hop1BhAnsEnc ((bhAdapterWireBijR S ℓ X25519Pt w hw0).toQ g0 x)
          ((bhAdapterWireBijR S ℓ X25519Pt w hw0).ansFwd g0 x y) := by
  intro g Bij
  rcases g0 with _ | _ | _ | _ | _ | _ | _
  · change true :: false :: false :: (BitCodec.encode (ReductionDsl.keyIndQdec x) ++
        BitCodec.encode (keyIndRdec y)) =
      (true :: false :: false :: BitCodec.encode (ReductionDsl.keyIndQdec x)) ++
        BitCodec.encode (keyIndRdec y)
    rfl
  · change true :: false :: true :: (BitCodec.encode (sidOfV x) ++ BitCodec.encode (α := Option ℕ) y) =
      (true :: false :: true :: BitCodec.encode (sidOfV x)) ++ BitCodec.encode (α := Option ℕ) y
    rfl
  · rcases x with ⟨i, p, m, r⟩
    change true :: true :: (BitCodec.encode i ++ (false :: false :: false :: false ::
        ((BitCodec.encode (boolToParty p) ++ (BitCodec.encode m ++ BitCodec.encode r)) ++
          BitCodec.encode (α := Option Bytes) y))) =
      (true :: true :: (BitCodec.encode i ++ (false :: false :: false :: false ::
        (BitCodec.encode (boolToParty p) ++ (BitCodec.encode m ++ BitCodec.encode r))))) ++
        BitCodec.encode (α := Option Bytes) y
    simp only [List.cons_append, List.append_assoc]
  · rcases x with ⟨i, p, m0, m1, r⟩
    change true :: true :: (BitCodec.encode i ++ (false :: false :: false :: true ::
        ((BitCodec.encode (boolToParty p) ++
          (BitCodec.encode m0 ++ (BitCodec.encode m1 ++ BitCodec.encode r))) ++
          BitCodec.encode (α := Option Bytes) y))) =
      (true :: true :: (BitCodec.encode i ++ (false :: false :: false :: true ::
        (BitCodec.encode (boolToParty p) ++
          (BitCodec.encode m0 ++ (BitCodec.encode m1 ++ BitCodec.encode r)))))) ++
        BitCodec.encode (α := Option Bytes) y
    simp only [List.cons_append, List.append_assoc]
  · rcases x with ⟨i, p, c⟩
    change true :: true :: (BitCodec.encode i ++ (false :: false :: true ::
        ((BitCodec.encode (boolToParty p) ++ BitCodec.encode c) ++
          BitCodec.encode (y.map recvResultDec)))) =
      (true :: true :: (BitCodec.encode i ++ (false :: false :: true ::
        (BitCodec.encode (boolToParty p) ++ BitCodec.encode c)))) ++
        BitCodec.encode (y.map recvResultDec)
    simp only [List.cons_append, List.append_assoc]
  · rcases x with ⟨i, p, c⟩
    change true :: true :: (BitCodec.encode i ++ (false :: true ::
        ((BitCodec.encode (boolToParty p) ++ BitCodec.encode c) ++
          BitCodec.encode (y.map recvResultDec)))) =
      (true :: true :: (BitCodec.encode i ++ (false :: true ::
        (BitCodec.encode (boolToParty p) ++ BitCodec.encode c)))) ++
        BitCodec.encode (y.map recvResultDec)
    simp only [List.cons_append, List.append_assoc]
  · rcases x with ⟨i, p⟩
    change true :: true :: (BitCodec.encode i ++ (true ::
        (BitCodec.encode (boolToParty p) ++
          BitCodec.encode (α := Option (_root_.CryptoGames.LibsignalSession.GhostState Bytes)) y))) =
      (true :: true :: (BitCodec.encode i ++ (true :: BitCodec.encode (boolToParty p)))) ++
        BitCodec.encode (α := Option (_root_.CryptoGames.LibsignalSession.GhostState Bytes)) y
    simp only [List.cons_append, List.append_assoc]

theorem lawful_adapterTarget_domain (S : Setup) (ℓ : ℕ) :
    LawfulBitCodec (MPrimG ℓ X25519Pt + BhG S ℓ).Domain := by
  have hPt : LawfulBitCodec X25519Pt := by
    intro p tail
    show (do
      let (pk, rest) ← BitCodec.decode (α := _root_.CryptoGames.LibsignalSession.PublicKey)
        (BitCodec.encode (x25519EncT p) ++ tail)
      let pt ← CryptoGames.RFC7748.x25519DecT pk
      pure (pt, rest)) = some (p, tail)
    rw [lawful_publicKey (x25519EncT p) tail]
    have hdec : CryptoGames.RFC7748.x25519DecT (x25519EncT p) = some p := by
      unfold CryptoGames.RFC7748.x25519DecT x25519EncT
      split
      · rfl
      · next hn => exact absurd p.property hn
    simp [hdec]
  have hMP : LawfulBitCodec (MPrimG ℓ X25519Pt).Domain := lawful_mPrimG_domain ℓ X25519Pt hPt
  have hCtl : LawfulBitCodec (BHDRCtlQuery S) := fun ⟨sid⟩ tail => by
    change (Option.map (fun p => (BHDRCtlQuery.startDR p.1, p.2))
      (BitCodec.decode (BitCodec.encode sid ++ tail))) = some (BHDRCtlQuery.startDR sid, tail)
    rw [(lawful_sessionId S) sid tail]; rfl
  have hBh : LawfulBitCodec (BhG S ℓ).Domain :=
    lawfulBitCodec_sum (lawfulBitCodec_sum (lawful_keyIndQuery S) hCtl)
      (lawfulBitCodec_prod lawfulBitCodec_nat (lawful_sessG_domain ℓ))
  exact lawfulBitCodec_sum hMP hBh

/-- Indexed SM query serializer (`stk = 0`) on `.prod .nat ((e2eSessionTargetIface ℓ Pt).dom gS)`:
emits `[true, true] ++ BitCodec.encode i ++ BitCodec.encode (e2eSessionToQ ℓ Pt gS x')`. -/
@[expose] def cliSessIdxSer {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ) (gS : E2ESessionTag) :
    NSerS w (aEnc ℓ Pt) regQ 0
      (.prod .nat ((e2eSessionTargetIface ℓ Pt).dom gS)) [] :=
  nsersProd regQ_ge13
    (NSerS.ofNSerI (nserPrefixed regQ_ge13 [true, true]
      (nserNat (w := w) (enc := aEnc ℓ Pt) regQ_ge13 [false])))
    (NSerS.ofNSerI (nserPrefixed regQ_ge13 (e2eSessChalPrefix gS)
      (Computational.Proofs.WordRAM.Native.SessQuerySer.flatSer regQ_ge13
        ((e2eSessionTargetIface ℓ Pt).dom gS) (e2eSessDom_tyFlat gS) [true])))

theorem cliSessIdxSer_bits {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ) (gS : E2ESessionTag)
    (ix : (Ty.prod .nat ((e2eSessionTargetIface ℓ Pt).dom gS)).denote) :
    (cliSessIdxSer (ℓ := ℓ) (Pt := Pt) w gS).bits ix =
      [true, true] ++ (BitCodec.encode ix.1 ++
        BitCodec.encode (e2eSessionToQ ℓ Pt gS ix.2 : (SessG ℓ).Domain)) := by
  rcases ix with ⟨i, x'⟩
  have hR := e2eSessChalSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] gS x'
  simp only [List.nil_append] at hR
  change ([true, true] ++ BitCodec.encode i) ++
      (nserPrefixed regQ_ge13 (e2eSessChalPrefix gS)
        (Computational.Proofs.WordRAM.Native.SessQuerySer.flatSer regQ_ge13
          ((e2eSessionTargetIface ℓ Pt).dom gS) (e2eSessDom_tyFlat gS) [true])).bits x' = _
  have hPathEq :
      (Computational.Proofs.WordRAM.Native.SessQuerySer.flatSer (w := w) (S := atomicSig ℓ Pt)
        regQ_ge13 ((e2eSessionTargetIface ℓ Pt).dom gS) (e2eSessDom_tyFlat gS) [true]).bits x' =
      (Computational.Proofs.WordRAM.Native.SessQuerySer.flatSer (w := w) (S := atomicSig ℓ Pt)
        regQ_ge13 ((e2eSessionTargetIface ℓ Pt).dom gS) (e2eSessDom_tyFlat gS) []).bits x' := by
    cases gS <;> rfl
  change ([true, true] ++ BitCodec.encode i) ++
      (e2eSessChalPrefix gS ++
        (Computational.Proofs.WordRAM.Native.SessQuerySer.flatSer (w := w) (S := atomicSig ℓ Pt)
          regQ_ge13 ((e2eSessionTargetIface ℓ Pt).dom gS) (e2eSessDom_tyFlat gS) [true]).bits x') = _
  rw [hPathEq]
  change ([true, true] ++ BitCodec.encode i) ++
      (e2eSessChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] gS).bits x' = _
  rw [hR, List.append_assoc]

theorem cliSessIdxSer_t {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ) (gS : E2ESessionTag) :
    Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.NSerST
      (cliSessIdxSer (ℓ := ℓ) (Pt := Pt) w gS) := by
  unfold cliSessIdxSer
  exact Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.nsersProd_t regQ_ge13
    (Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.NSerS.ofNSerI_t
      (nserPrefixed_t regQ_ge13 [true, true] (nserNat_t regQ_ge13 [false])))
    (Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.NSerS.ofNSerI_t
      (nserPrefixed_t regQ_ge13 (e2eSessChalPrefix gS)
        (Computational.Proofs.WordRAM.Compile.Touched.Queries.sessFlatSer_t regQ_ge13
          ((e2eSessionTargetIface ℓ Pt).dom gS) (e2eSessDom_tyFlat gS) [true])))

theorem cliSessIdxSer_len_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ) (gS : E2ESessionTag) :
    (cliSessIdxSer (ℓ := ℓ) (Pt := Pt) w gS).len ≤ 600 := by
  have hf := Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.sessFlatSer_len_le_B
    (w := w) (S := atomicSig ℓ Pt) regQ_ge13
    ((e2eSessionTargetIface ℓ Pt).dom gS) (e2eSessDom_tyFlat gS) [true]
  have hnF := navCode_length_le [false]
  cases gS <;>
    { dsimp only [cliSessIdxSer, nsersProd, NSerS.ofNSerI, nserPrefixed, nserNat,
        e2eSessChalPrefix, e2eSessionTargetIface, PlainT, BV512, B,
        List.length_cons, List.length_nil, noTblLenB] at hf hnF ⊢
      omega }

theorem sp_cliSessIdxSer {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {w N : ℕ} (gS : E2ESessionTag) (o : ℕ)
    (ho : o + (cliSessIdxSer (ℓ := ℓ) (Pt := Pt) w gS).len ≤ N) :
    SmallP N ((cliSessIdxSer (ℓ := ℓ) (Pt := Pt) w gS).code o) := by
  unfold cliSessIdxSer at ho ⊢
  simp only [nsersProd, NSerS.ofNSerI, smallP_append] at ho ⊢
  refine ⟨?_, ?_⟩
  · exact sp_nserPrefixed regQ_ge13 [true, true] _ o (by omega) (fun o' ho' =>
      sp_sessFlatSer (S := atomicSig ℓ Pt) regQ_ge13 .nat rfl [false] o' ho')
  · exact sp_nserPrefixed regQ_ge13 (e2eSessChalPrefix gS) _ _ (by omega) (fun o' ho' =>
      sp_sessFlatSer regQ_ge13 ((e2eSessionTargetIface ℓ Pt).dom gS) (e2eSessDom_tyFlat gS)
        [true] o' ho')

/-- Pure `ShortAnsAt`-level answer bound on `adapterCompileIfaceR` at SM cap `capS` (`≥ 2 ^ 17`). -/
@[expose] noncomputable def cliHop1ShortAns (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) (capS : ℕ) :
    AnsPred (adapterCompileIfaceR S ℓ w hw0)
  | .inl (.inr (.inr .ki)), _, y =>
      (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := X25519Pt) y)).length ≤ 2 ^ 17
  | .inl (.inr (.inr .ctl)), _, y =>
      (BitCodec.encode (α := Option ℕ) y).length ≤ 2 ^ 17
  | .inl (.inr (.inr .tr)), _, y => (BitCodec.encode (α := Option Bytes) y).length ≤ capS
  | .inl (.inr (.inr .ch)), _, y => (BitCodec.encode (α := Option Bytes) y).length ≤ capS
  | .inl (.inr (.inr .dl)), _, y =>
      (BitCodec.encode (y.map (recvResultDec (ℓ := ℓ) (Pt := X25519Pt)))).length ≤ capS
  | .inl (.inr (.inr .ij)), _, y =>
      (BitCodec.encode (y.map (recvResultDec (ℓ := ℓ) (Pt := X25519Pt)))).length ≤ capS
  | .inl (.inr (.inr .cr)), _, y =>
      (BitCodec.encode (α := Option (_root_.CryptoGames.LibsignalSession.GhostState Bytes)) y).length ≤
        capS
  | .inl (.inl _), _, _ => True
  | .inl (.inr (.inl _)), _, _ => True
  | .inr _, _, _ => True

/-- Concrete `AnsPred` on `adapterCompileIfaceR` adding word-width admissibility (`|encode y| ≤
2 * w + 3` on `.ctl` `Option ℕ`, equivalent to `ValFitsW w _ (.opt .nat) y`, and `rrFitsW w` on
`.dl` / `.ij`). -/
@[expose] noncomputable def cliHop1AnsPred (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) (capS : ℕ) :
    AnsPred (adapterCompileIfaceR S ℓ w hw0)
  | .inl (.inr (.inr .ki)), _, y =>
      (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := X25519Pt) y)).length ≤ 2 ^ 17
  | .inl (.inr (.inr .ctl)), _, y =>
      (BitCodec.encode (α := Option ℕ) y).length ≤ 2 * w + 3
  | .inl (.inr (.inr .tr)), _, y => (BitCodec.encode (α := Option Bytes) y).length ≤ capS
  | .inl (.inr (.inr .ch)), _, y => (BitCodec.encode (α := Option Bytes) y).length ≤ capS
  | .inl (.inr (.inr .dl)), _, y =>
      (BitCodec.encode (y.map (recvResultDec (ℓ := ℓ) (Pt := X25519Pt)))).length ≤ capS ∧
        rrFitsW w (y.map (recvResultDec (ℓ := ℓ) (Pt := X25519Pt)))
  | .inl (.inr (.inr .ij)), _, y =>
      (BitCodec.encode (y.map (recvResultDec (ℓ := ℓ) (Pt := X25519Pt)))).length ≤ capS ∧
        rrFitsW w (y.map (recvResultDec (ℓ := ℓ) (Pt := X25519Pt)))
  | .inl (.inr (.inr .cr)), _, y =>
      (BitCodec.encode (α := Option (_root_.CryptoGames.LibsignalSession.GhostState Bytes)) y).length ≤
        capS
  | .inl (.inl _), _, _ => True
  | .inl (.inr (.inl _)), _, _ => True
  | .inr _, _, _ => True

theorem optNat_valFitsW_iff_encode_le {S₀ : Sig} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    (w : ℕ) (y : Option ℕ) :
    ValFitsW w enc (.opt .nat) y ↔ (BitCodec.encode y).length ≤ 2 * w + 3 := by
  cases y with
  | none =>
      change True ↔ ([false] : List Bool).length ≤ 2 * w + 3
      simp
  | some n =>
      change Fits w n ↔ (true :: BitCodec.encode n).length ≤ 2 * w + 3
      rw [fits_iff_encode_nat_le, List.length_cons]
      omega

theorem cliHop1ShortAns_of_wireShortAns (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) {capS : ℕ}
    (hcapS : 18 * ℓ + 2 ^ 26 ≤ capS)
    (g : (adapterCompileIfaceR S ℓ w hw0).Tag)
    (x : ((adapterCompileIfaceR S ℓ w hw0).dom g).denote)
    (y : ((adapterCompileIfaceR S ℓ w hw0).cod g).denote)
    (hP : hop1WireShortAns S ℓ w hw0 ⟨g, x⟩ y) :
    cliHop1ShortAns S ℓ w hw0 capS g x y := by
  let Bij := adapterWireBijR S ℓ w hw0
  let e := adapterWireIsoR S ℓ w hw0
  let ansW := ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
    (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)
  have h1 : ShortAnsAt (wireSpec (adapterCompileIfaceR S ℓ w hw0)) (ansW ∘ e.toQ)
      ⟨g, x⟩ (e.ansBack ⟨g, x⟩ (Bij.ansFwd g x y)) := by
    change ShortAnsAt (wireSpec (adapterCompileIfaceR S ℓ w hw0)) (ansW ∘ e.toQ)
      ⟨g, x⟩ (Bij.ansBack g x (Bij.ansFwd g x y))
    rw [Bij.back_fwd g x y]
    exact hP
  have h2 := (shortAnsAt_wireIso_iff e ansW ⟨g, x⟩ (Bij.ansFwd g x y)).2 h1
  rcases g with (⟨o, ho⟩ | (s | g0)) | _
  · trivial
  · trivial
  · have hsp := adapterWireBijR_sigma_split S ℓ w hw0 g0 x y
    rcases g0 with _ | _ | _ | _ | _ | _ | _
    · -- `.ki`
      have h3 := (shortAnsAt_sum_inr_iff (MPrimGA ℓ X25519Pt) (BhGA S ℓ)
        (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ) _ _).1 h2
      unfold ShortAnsAt bhAnsBudgetTight at h3
      change (false :: false :: (BitCodec.encode (ReductionDsl.keyIndQdec x) ++
          BitCodec.encode (keyIndRdec y))).length ≤
        (false :: false :: BitCodec.encode (ReductionDsl.keyIndQdec x)).length + 2 ^ 17 at h3
      simp only [List.length_cons, List.length_append] at h3
      dsimp only [cliHop1ShortAns]
      omega
    · -- `.ctl`
      have h3 := (shortAnsAt_sum_inr_iff (MPrimGA ℓ X25519Pt) (BhGA S ℓ)
        (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ) _ _).1 h2
      unfold ShortAnsAt bhAnsBudgetTight at h3
      change (false :: true :: (BitCodec.encode (sidOfV x) ++ BitCodec.encode (α := Option ℕ) y)).length ≤
        (false :: true :: BitCodec.encode (sidOfV x)).length + 2 ^ 17 at h3
      simp only [List.length_cons, List.length_append] at h3
      dsimp only [cliHop1ShortAns]
      omega
    · -- `.tr`
      rcases x with ⟨i, p, m, r⟩
      have h3 := (shortAnsAt_sum_inr_iff (MPrimGA ℓ X25519Pt) (BhGA S ℓ)
        (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ) _ _).1 h2
      unfold ShortAnsAt bhAnsBudgetTight at h3
      change (true :: (BitCodec.encode i ++ (false :: false :: false :: false ::
          ((BitCodec.encode (boolToParty p) ++ (BitCodec.encode m ++ BitCodec.encode r)) ++
            BitCodec.encode (α := Option Bytes) y)))).length ≤
        (true :: (BitCodec.encode i ++ (false :: false :: false :: false ::
          (BitCodec.encode (boolToParty p) ++ (BitCodec.encode m ++ BitCodec.encode r))))).length +
          (18 * ℓ + 2 ^ 26) at h3
      simp only [List.length_cons, List.length_append] at h3
      dsimp only [cliHop1ShortAns]; omega
    · -- `.ch`
      rcases x with ⟨i, p, m0, m1, r⟩
      have h3 := (shortAnsAt_sum_inr_iff (MPrimGA ℓ X25519Pt) (BhGA S ℓ)
        (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ) _ _).1 h2
      unfold ShortAnsAt bhAnsBudgetTight at h3
      change (true :: (BitCodec.encode i ++ (false :: false :: false :: true ::
          ((BitCodec.encode (boolToParty p) ++
            (BitCodec.encode m0 ++ (BitCodec.encode m1 ++ BitCodec.encode r))) ++
            BitCodec.encode (α := Option Bytes) y)))).length ≤
        (true :: (BitCodec.encode i ++ (false :: false :: false :: true ::
          (BitCodec.encode (boolToParty p) ++
            (BitCodec.encode m0 ++ (BitCodec.encode m1 ++ BitCodec.encode r)))))).length +
          (18 * ℓ + 2 ^ 26) at h3
      simp only [List.length_cons, List.length_append] at h3
      dsimp only [cliHop1ShortAns]; omega
    · -- `.dl`
      rcases x with ⟨i, p, c⟩
      have h3 := (shortAnsAt_sum_inr_iff (MPrimGA ℓ X25519Pt) (BhGA S ℓ)
        (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ) _ _).1 h2
      unfold ShortAnsAt bhAnsBudgetTight at h3
      change (true :: (BitCodec.encode i ++ (false :: false :: true ::
          ((BitCodec.encode (boolToParty p) ++ BitCodec.encode c) ++
            BitCodec.encode (y.map recvResultDec))))).length ≤
        (true :: (BitCodec.encode i ++ (false :: false :: true ::
          (BitCodec.encode (boolToParty p) ++ BitCodec.encode c)))).length +
          (8 * ℓ + 1024) at h3
      simp only [List.length_cons, List.length_append] at h3
      dsimp only [cliHop1ShortAns]; omega
    · -- `.ij`
      rcases x with ⟨i, p, c⟩
      have h3 := (shortAnsAt_sum_inr_iff (MPrimGA ℓ X25519Pt) (BhGA S ℓ)
        (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ) _ _).1 h2
      unfold ShortAnsAt bhAnsBudgetTight at h3
      change (true :: (BitCodec.encode i ++ (false :: true ::
          ((BitCodec.encode (boolToParty p) ++ BitCodec.encode c) ++
            BitCodec.encode (y.map recvResultDec))))).length ≤
        (true :: (BitCodec.encode i ++ (false :: true ::
          (BitCodec.encode (boolToParty p) ++ BitCodec.encode c)))).length +
          (8 * ℓ + 1024) at h3
      simp only [List.length_cons, List.length_append] at h3
      dsimp only [cliHop1ShortAns]; omega
    · -- `.cr`
      rcases x with ⟨i, p⟩
      have h3 := (shortAnsAt_sum_inr_iff (MPrimGA ℓ X25519Pt) (BhGA S ℓ)
        (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ) _ _).1 h2
      unfold ShortAnsAt bhAnsBudgetTight at h3
      change (true :: (BitCodec.encode i ++ (true ::
          (BitCodec.encode (boolToParty p) ++
            BitCodec.encode (α := Option (_root_.CryptoGames.LibsignalSession.GhostState Bytes)) y)))).length ≤
        (true :: (BitCodec.encode i ++ (true :: BitCodec.encode (boolToParty p)))).length +
          (18 * ℓ + 2 ^ 26) at h3
      simp only [List.length_cons, List.length_append] at h3
      dsimp only [cliHop1ShortAns]; omega
  · trivial

/-- **`honest_to_A`** for `cliHop1AnsPred`: every `hop1HonestW w S ℓ` answer (`ShortAnsAt` +
`BhAnsWordWFSat w S ℓ`) satisfies `cliHop1AnsPred` (`64 ≤ w`, `18 * ℓ + 2 ^ 26 ≤ capS`). -/
theorem cliHop1AnsPred_of_hop1HonestW (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) (hw64 : 64 ≤ w)
    {capS : ℕ} (hcapS : 18 * ℓ + 2 ^ 26 ≤ capS)
    (g : (adapterCompileIfaceR S ℓ w hw0).Tag)
    (x : ((adapterCompileIfaceR S ℓ w hw0).dom g).denote)
    (a : (MPrimGA ℓ X25519Pt + BhGA S ℓ).Range ((adapterWireIsoR S ℓ w hw0).toQ ⟨g, x⟩))
    (hHon : hop1HonestW w S ℓ ((adapterWireIsoR S ℓ w hw0).toQ ⟨g, x⟩) a) :
    cliHop1AnsPred S ℓ w hw0 capS g x ((adapterWireIsoR S ℓ w hw0).ansBack ⟨g, x⟩ a) := by
  rcases g with (⟨o, ho⟩ | (s | g0)) | _
  · trivial
  · trivial
  · have hWShort : hop1WireShortAns S ℓ w hw0 ⟨.inl (.inr (.inr g0)), x⟩
        ((adapterWireIsoR S ℓ w hw0).ansBack ⟨.inl (.inr (.inr g0)), x⟩ a) := by
      refine (shortAnsAt_wireIso_iff (adapterWireIsoR S ℓ w hw0)
        (ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
          (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ))
        ⟨.inl (.inr (.inr g0)), x⟩ a).1 ?_
      exact (shortAnsAt_sum_inr_iff (MPrimGA ℓ X25519Pt) (BhGA S ℓ)
        (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ) _ a).2 hHon.1
    have hSh := cliHop1ShortAns_of_wireShortAns S ℓ w hw0 hcapS (.inl (.inr (.inr g0))) x _ hWShort
    rcases g0 with _ | _ | _ | _ | _ | _ | _
    · exact hSh
    · -- `.ctl`: `BhAnsWordWFSat` gives `idx < 2 ^ (w - 2) ≤ 2 ^ w`
      have hWF : ∀ idx, a = some idx → idx < 2 ^ (w - 2) := hHon.2
      dsimp only [cliHop1AnsPred]
      refine (optNat_valFitsW_iff_encode_le (S₀ := atomicSig ℓ X25519Pt)
        (enc := aEnc ℓ X25519Pt) w a).1 ?_
      cases a with
      | none => trivial
      | some idx =>
          show idx < 2 ^ w
          exact (hWF idx rfl).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    · exact hSh
    · exact hSh
    · -- `.dl`
      refine ⟨hSh, ?_⟩
      have hWF := hHon.2
      have hMapEq : ((a.map (ReductionDsl.recvResultEnc (Pt := X25519Pt))).map
          (recvResultDec (ℓ := ℓ) (Pt := X25519Pt))) = a := by
        cases a with
        | none => rfl
        | some rr => cases rr <;> rfl
      change rrFitsW w ((a.map (ReductionDsl.recvResultEnc (Pt := X25519Pt))).map
        (recvResultDec (ℓ := ℓ) (Pt := X25519Pt)))
      rw [hMapEq]
      rcases a with _ | (_ | ⟨t, i, m⟩)
      · trivial
      · trivial
      · obtain ⟨ht, hi⟩ := hWF t i m rfl
        exact ⟨ht.trans_le (Nat.pow_le_pow_right (by decide) (by omega)),
          hi.trans_le (Nat.pow_le_pow_right (by decide) (by omega))⟩
    · -- `.ij`
      refine ⟨hSh, ?_⟩
      have hWF := hHon.2
      have hMapEq : ((a.map (ReductionDsl.recvResultEnc (Pt := X25519Pt))).map
          (recvResultDec (ℓ := ℓ) (Pt := X25519Pt))) = a := by
        cases a with
        | none => rfl
        | some rr => cases rr <;> rfl
      change rrFitsW w ((a.map (ReductionDsl.recvResultEnc (Pt := X25519Pt))).map
        (recvResultDec (ℓ := ℓ) (Pt := X25519Pt)))
      rw [hMapEq]
      rcases a with _ | (_ | ⟨t, i, m⟩)
      · trivial
      · trivial
      · obtain ⟨ht, hi⟩ := hWF t i m rfl
        exact ⟨ht.trans_le (Nat.pow_le_pow_right (by decide) (by omega)),
          hi.trans_le (Nat.pow_le_pow_right (by decide) (by omega))⟩
    · exact hSh
  · trivial

end ConcreteQueryCode

/-! ## §3. Parametric & Concrete `ExtOKCHaltOn` / `GenOKCHT` / `GenOKCFHT` (`costAtS`) / `CompOKGHT` Compiler Bridges -/

section CompilerBridges

/-- **Parametric `ExtOKCHaltOn`** for `concreteExtCodeC (adapterSampCodeR S ℓ w hw0) qc` over any
`(A, qc)` satisfying `QueryCodeOKOnHT` (`B = 35`, `64 ≤ w`). -/
theorem hop1ExtCodeC_extOKCHaltOn {S : Setup} {ℓ w : ℕ} (hWin : RAMWordWindow w) (M : RAMMacros)
    (P : ∀ q : (wireSpec (adapterCompileIfaceR S ℓ w (hwPos hWin))).Domain,
      (wireSpec (adapterCompileIfaceR S ℓ w (hwPos hWin))).Range q → Prop)
    (A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hWin)))
    (qc : QueryCode (adapterCompileIfaceR S ℓ w (hwPos hWin)))
    (hqcHT : QueryCodeOKOnHT (O := atomicPureOps ℓ X25519Pt) P w M
      (@sEnc (atomicSig ℓ X25519Pt) _) A 35 (@hop1ActiveTag S ℓ w (hwPos hWin)) qc)
    (E : ExtCode (atomicPureOps ℓ X25519Pt)) :
    ExtOKCHaltOn P (@hop1ActiveTag S ℓ w (hwPos hWin)) w M (aEnc ℓ X25519Pt) A 35 E
      (concreteExtCodeC (adapterSampCodeR S ℓ w (hwPos hWin)) qc) := by
  rw [← sEnc_eq_aEnc ℓ X25519Pt]
  exact asmExtOKCHaltOn P (@hop1ActiveTag S ℓ w (hwPos hWin)) (E := E)
    (adapterSampCodeR S ℓ w (hwPos hWin)) qc concreteCompMapCfmCode (by decide)
    (adapterSampCodeR_ok35HT S ℓ w (hwPos hWin) hWin.1 M A P)
    hqcHT
    (concreteCompMapCfmCode_okHT P le_rfl)

/-- **Parametric `ExtOKCAtHT`** for `concreteExtCodeC (adapterSampCodeR S ℓ w hw0) qc` (`B = 35`). -/
theorem hop1ExtCodeC_extOKCAtHT {S : Setup} {ℓ w : ℕ} (hWin : RAMWordWindow w) (M : RAMMacros)
    (P : ∀ q : (wireSpec (adapterCompileIfaceR S ℓ w (hwPos hWin))).Domain,
      (wireSpec (adapterCompileIfaceR S ℓ w (hwPos hWin))).Range q → Prop)
    (A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hWin)))
    (qc : QueryCode (adapterCompileIfaceR S ℓ w (hwPos hWin))) :
    ExtOKCAtHT (O := atomicPureOps ℓ X25519Pt) P w M (aEnc ℓ X25519Pt) A 35
      (concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w (hwPos hWin)) qc) :=
  asmExtOKCAtHT (O := atomicPureOps ℓ X25519Pt) P (adapterSampCodeR S ℓ w (hwPos hWin)) qc
    concreteCompMapCfmCode (by decide)

/-- **Parametric `GenOKCHT`** for `compileComp` on `hop1EMF ℓ w` (`B = 35`, `RAMWordWindow w`). -/
theorem compileComp_hop1_okOnHT {S : Setup} {ℓ w : ℕ} (hWin : RAMWordWindow w) (M : RAMMacros)
    (P : ∀ q : (wireSpec (adapterCompileIfaceR S ℓ w (hwPos hWin))).Domain,
      (wireSpec (adapterCompileIfaceR S ℓ w (hwPos hWin))).Range q → Prop)
    (A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hWin)))
    (qc : QueryCode (adapterCompileIfaceR S ℓ w (hwPos hWin)))
    (hqcHT : QueryCodeOKOnHT (O := atomicPureOps ℓ X25519Pt) P w M
      (@sEnc (atomicSig ℓ X25519Pt) _) A 35 (@hop1ActiveTag S ℓ w (hwPos hWin)) qc)
    {Γ : List (Ty (atomicSig ℓ X25519Pt))} {t : Ty (atomicSig ℓ X25519Pt)}
    {cm : Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w (hwPos hWin)) Γ t}
    {X : Env Γ → ℕ}
    (hX : CompXB A (hop1EMF ℓ w) (concreteExtCodeC (adapterSampCodeR S ℓ w (hwPos hWin)) qc) cm X)
    (hO : CompOps (hop1PureOpOK ℓ) cm)
    (hQ : QueriesIn (@hop1ActiveTag S ℓ w (hwPos hWin)) cm) :
    let EC := concreteExtCodeC (adapterSampCodeR S ℓ w (hwPos hWin)) qc
    GenOKCHT P w M (aEnc ℓ X25519Pt) A 35
      (compileComp w (hop1EMF ℓ w) EC cm) (compLen (hop1EMF ℓ w) EC cm)
      (compReq (hop1EMF ℓ w) EC cm) X cm :=
  compileComp_okOnHT P (hop1EMF ℓ w) (concreteExtCodeC (adapterSampCodeR S ℓ w (hwPos hWin)) qc)
    (hop1EMF_extOKOnT_aEnc ℓ w 35 hWin.1 (by decide) M)
    (hop1ExtCodeC_extOKCHaltOn hWin M P A qc hqcHT (hop1EMF ℓ w))
    (by decide) (by have := hWin.2; omega) hX hO hQ

/-- **Parametric input-specialized (`costAtS`) `GenOKCFHT`** for `compileComp` on `hop1EMF ℓ w`. -/
theorem compileComp_hop1_okAt_onOHT {S : Setup} {ℓ w : ℕ} (hWin : RAMWordWindow w) (M : RAMMacros)
    (P : ∀ q : (wireSpec (adapterCompileIfaceR S ℓ w (hwPos hWin))).Domain,
      (wireSpec (adapterCompileIfaceR S ℓ w (hwPos hWin))).Range q → Prop)
    (A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hWin)))
    (qc : QueryCode (adapterCompileIfaceR S ℓ w (hwPos hWin)))
    (hqcHT : QueryCodeOKOnHT (O := atomicPureOps ℓ X25519Pt) P w M
      (@sEnc (atomicSig ℓ X25519Pt) _) A 35 (@hop1ActiveTag S ℓ w (hwPos hWin)) qc)
    {Γ : List (Ty (atomicSig ℓ X25519Pt))} {t : Ty (atomicSig ℓ X25519Pt)}
    {cm : Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w (hwPos hWin)) Γ t}
    {X : Env Γ → ℕ}
    (hX : CompXB A (hop1EMF ℓ w) (concreteExtCodeC (adapterSampCodeR S ℓ w (hwPos hWin)) qc) cm X)
    (hO : CompOps (hop1PureOpOK ℓ) cm)
    (hQ : QueriesIn (@hop1ActiveTag S ℓ w (hwPos hWin)) cm) :
    let EC := concreteExtCodeC (adapterSampCodeR S ℓ w (hwPos hWin)) qc
    GenOKCFHT P w M (aEnc ℓ X25519Pt) A
      (compileComp w (hop1EMF ℓ w) EC cm) (compLen (hop1EMF ℓ w) EC cm)
      (compReq (hop1EMF ℓ w) EC cm) (fun ρ => 35 * costAtS cm ρ + X ρ) cm :=
  compileComp_okAt_onOHT P (hop1EMF ℓ w)
    (concreteExtCodeC (adapterSampCodeR S ℓ w (hwPos hWin)) qc)
    (hop1EMF_extOKOnT_aEnc ℓ w 35 hWin.1 (by decide) M)
    (hop1ExtCodeC_extOKCHaltOn hWin M P A qc hqcHT (hop1EMF ℓ w))
    (hop1ExtCodeC_extOKCAtHT hWin M P A qc)
    (by decide) (by have := hWin.2; omega) hX hO hQ

/-- Extract `CompOKGHT` on `compilePhase w E EC pc cm` from any `GenOKCHT` witness. -/
theorem compilePhase_compOKGHT_of_genOKCHT {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {w B : ℕ} {M : RAMMacros} {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred I}
    {E : ExtCode O} {EC : ExtCodeC O I} (pc : PhaseCode)
    {Γ : List (Ty S₀)} {t : Ty S₀} {cm : Comp O I Γ t} {X : Env Γ → ℕ}
    (hg : GenOKCHT P w M enc A B (compileComp w E EC cm) (compLen E EC cm) (compReq E EC cm) X cm)
    (hroom : compReq E EC cm ≤ pc.room) :
    (compileComp w E EC cm pc.offs pc.dst pc.pre.length).length = compLen E EC cm ∧
    ∃ time : Env Γ → ℕ, (∀ ρ, time ρ ≤ B * cm.cost + X ρ) ∧
      CompOKGHT P w M enc A (compilePhase w E EC pc cm) pc.pre.length (compLen E EC cm) cm
        pc.offs pc.dst pc.room time := by
  obtain ⟨hlen, time, htime, hok⟩ := hg
  have hblk : BlockAt (compilePhase w E EC pc cm) pc.pre.length
      (compileComp w E EC cm pc.offs pc.dst pc.pre.length) := by
    unfold compilePhase phaseProg
    exact blockAt_append pc.pre _ (pc.suf ++ [.halt pc.ptr pc.len])
  exact ⟨hlen pc.offs pc.dst pc.pre.length, time, htime,
    hok (compilePhase w E EC pc cm) pc.offs pc.dst pc.room pc.pre.length hroom hblk⟩

/-- Extract `CompOKGHT` on `compilePhase w E EC pc cm` from any `GenOKCFHT` witness. -/
theorem compilePhase_compOKGHT_of_genOKCFHT {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {w : ℕ} {M : RAMMacros} {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred I}
    {E : ExtCode O} {EC : ExtCodeC O I} (pc : PhaseCode)
    {Γ : List (Ty S₀)} {t : Ty S₀} {cm : Comp O I Γ t} {f : Env Γ → ℕ}
    (hg : GenOKCFHT P w M enc A (compileComp w E EC cm) (compLen E EC cm) (compReq E EC cm) f cm)
    (hroom : compReq E EC cm ≤ pc.room) :
    (compileComp w E EC cm pc.offs pc.dst pc.pre.length).length = compLen E EC cm ∧
    ∃ time : Env Γ → ℕ, (∀ ρ, time ρ ≤ f ρ) ∧
      CompOKGHT P w M enc A (compilePhase w E EC pc cm) pc.pre.length (compLen E EC cm) cm
        pc.offs pc.dst pc.room time := by
  obtain ⟨hlen, time, htime, hok⟩ := hg
  have hblk : BlockAt (compilePhase w E EC pc cm) pc.pre.length
      (compileComp w E EC cm pc.offs pc.dst pc.pre.length) := by
    unfold compilePhase phaseProg
    exact blockAt_append pc.pre _ (pc.suf ++ [.halt pc.ptr pc.len])
  exact ⟨hlen pc.offs pc.dst pc.pre.length, time, htime,
    hok (compilePhase w E EC pc cm) pc.offs pc.dst pc.room pc.pre.length hroom hblk⟩

end CompilerBridges

/-! ## §4. `cliRespPairSer` (`BinStT`), Parametric `bhPairHandlePC`, `cliHandlePC`, `cliNatRC`, & `< B` / `RAMPhaseHaltsStepAt` Closers -/

section PhaseAndResidualClosers

/-- Query-dispatched stack-buffered serializer (`stk = 3`) on
`(.prod (e2eBhAdapterCodecSat S ℓ Pt w).Q (e2eBhAdapterCodecSat S ℓ Pt w).R)` at path `π`:
emits `BitCodec.encode ((e2eBhAdapterCodecSat S ℓ Pt w).rdec t r)` unconditionally for ALL `t` and
ALL `r` (`BinStT` variant of `CompGameDesSer.bhRespPairSer`). -/
@[expose] def cliRespPairSer (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (π : List Bool := []) :
    NSerS w (aEnc ℓ Pt) regLen 3
      (.prod (e2eBhAdapterCodecSat S ℓ Pt w).Q (e2eBhAdapterCodecSat S ℓ Pt w).R) π :=
  let PairT := Ty.prod (e2eBhAdapterCodecSat S ℓ Pt w).Q (e2eBhAdapterCodecSat S ℓ Pt w).R
  let root := SubNav.root (w := w) (enc := aEnc ℓ Pt) PairT π (fun _ => True)
  let qNav := root.fst
  let rNav := root.snd
  let noneKi := fun {P : PairT.denote → Prop} =>
    nsersSub (SubNav.root (w := w) (enc := aEnc ℓ Pt) PairT π P)
      (nsersConst 3 regLen_ge13 PairT (BitCodec.encode (0 : ℕ)) π)
  let noneOpt := fun {P : PairT.denote → Prop} =>
    nsersSub (SubNav.root (w := w) (enc := aEnc ℓ Pt) PairT π P)
      (nsersConst 3 regLen_ge13 PairT [false] π)
  let qL := qNav.asInl
  let rAtKi := rNav.weaken (fun _ h => h.fst.fst)
  let rL_ki := rAtKi.asInl
  let armKi := nsersCaseSub regLen_ge13 rAtKi
    (nsersCaseSub regLen_ge13 rL_ki
      (nsersSub rL_ki.asInl (keyIndRSerFull w rL_ki.asInl.πs))
      noneKi)
    noneKi
  let rAtCtl := rNav.weaken (fun _ h => h.fst.fst)
  let rL_ctl := rAtCtl.asInl
  let optNatSer := fun (πs : List Bool) =>
    nsersRaiseStk (show noTblStk (Ty.opt (S := atomicSig ℓ Pt) .nat) ≤ 3 by simp [noTblStk])
      (noTblSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt .nat) trivial πs)
  let armCtl := nsersCaseSub regLen_ge13 rAtCtl
    (nsersCaseSub regLen_ge13 rL_ctl
      noneOpt
      (nsersSub rL_ctl.asInr (optNatSer rL_ctl.asInr.πs)))
    noneOpt
  let armLeft := nsersCaseSub regLen_ge13 qL armKi armCtl
  let qR := qNav.asInr
  let rAtSm := rNav.weaken (fun _ h => h.fst)
  let rR_sm := rAtSm.asInr
  let sqAtSm := (qR.weaken (fun _ h => h.fst)).snd
  let optB32Ser := fun (πs : List Bool) =>
    nsersRaiseStk (show noTblStk (Ty.opt (S := atomicSig ℓ Pt) (B 32)) ≤ 3 by simp [noTblStk])
      (noTblSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt (B 32)) trivial πs)
  let optRrSer := fun (πs : List Bool) =>
    nsersRaiseStk
      (show noTblStk (Ty.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) ≤ 3 by simp [noTblStk])
      (noTblSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13
        (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) ⟨trivial, trivial, trivial, trivial⟩ πs)
  let optBinSer := fun (πs : List Bool) =>
    nsersRaiseStk (show noTblStk (Ty.opt (S := atomicSig ℓ Pt) BinStT) ≤ 3 by simp [noTblStk])
      (noTblSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt BinStT) trivial πs)
  let wNav := fun {P : PairT.denote → Prop}
      (imp : ∀ v, P v → DepAnd (DepAnd True (fun hv => IsInr (qNav.proj v hv)))
        (fun hv => IsInr (rAtSm.proj v hv))) =>
    (rR_sm.weaken imp).fst
  let rrNav := fun {P : PairT.denote → Prop}
      (imp : ∀ v, P v → DepAnd (DepAnd True (fun hv => IsInr (qNav.proj v hv)))
        (fun hv => IsInr (rAtSm.proj v hv))) =>
    ((rR_sm.weaken imp).snd).fst
  let stNav := fun {P : PairT.denote → Prop}
      (imp : ∀ v, P v → DepAnd (DepAnd True (fun hv => IsInr (qNav.proj v hv)))
        (fun hv => IsInr (rAtSm.proj v hv))) =>
    ((rR_sm.weaken imp).snd).snd
  let sq1 := sqAtSm.asInr
  let sq2 := sq1.asInr
  let sq3 := sq2.asInr
  let armSmOk := nsersCaseSub regLen_ge13 sqAtSm
    (nsersSub (wNav (fun _ h => h.fst)) (optB32Ser (wNav (fun _ h => h.fst)).πs))
    (nsersCaseSub regLen_ge13 sq1
      (nsersSub (wNav (fun _ h => h.fst.fst)) (optB32Ser (wNav (fun _ h => h.fst.fst)).πs))
      (nsersCaseSub regLen_ge13 sq2
        (nsersSub (rrNav (fun _ h => h.fst.fst.fst))
          (optRrSer (rrNav (fun _ h => h.fst.fst.fst)).πs))
        (nsersCaseSub regLen_ge13 sq3
          (nsersSub (rrNav (fun _ h => h.fst.fst.fst.fst))
            (optRrSer (rrNav (fun _ h => h.fst.fst.fst.fst)).πs))
          (nsersSub (stNav (fun _ h => h.fst.fst.fst.fst))
            (optBinSer (stNav (fun _ h => h.fst.fst.fst.fst)).πs)))))
  let armRight := nsersCaseSub regLen_ge13 rAtSm noneOpt armSmOk
  (nsersCaseSub regLen_ge13 qNav armLeft armRight).toNSerS

/-- **`cliRespPairSer S ℓ w Pt π` satisfies `CompGamePhase.NSerST` unconditionally for ALL `(q, r)`!** -/
theorem cliRespPairSer_t (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (π : List Bool := []) :
    Computational.Proofs.WordRAM.Compile.Touched.CompGamePhase.NSerST
      (cliRespPairSer S ℓ w Pt π) := by
  unfold cliRespPairSer
  refine NSerSP.toNSerS_t (nsersCaseSub_t regLen_ge13 _ ?_ ?_)
  · refine nsersCaseSub_t regLen_ge13 _ ?_ ?_
    · refine nsersCaseSub_t regLen_ge13 _ ?_
        (nsersSub_t _ (nsersConst_t 3 regLen_ge13 _ _ _))
      refine nsersCaseSub_t regLen_ge13 _
        (nsersSub_t _ (keyIndRSerFull_t w _))
        (nsersSub_t _ (nsersConst_t 3 regLen_ge13 _ _ _))
    · refine nsersCaseSub_t regLen_ge13 _ ?_
        (nsersSub_t _ (nsersConst_t 3 regLen_ge13 _ _ _))
      refine nsersCaseSub_t regLen_ge13 _
        (nsersSub_t _ (nsersConst_t 3 regLen_ge13 _ _ _))
        (nsersSub_t _ (nsersRaiseStk_t _
          (noTblSer_t (S := atomicSig ℓ Pt) regLen_ge13 (.opt .nat) trivial _)))
  · refine nsersCaseSub_t regLen_ge13 _
      (nsersSub_t _ (nsersConst_t 3 regLen_ge13 _ _ _)) ?_
    refine nsersCaseSub_t regLen_ge13 _
      (nsersSub_t _ (nsersRaiseStk_t _
        (noTblSer_t (S := atomicSig ℓ Pt) regLen_ge13 (.opt (B 32)) trivial _))) ?_
    refine nsersCaseSub_t regLen_ge13 _
      (nsersSub_t _ (nsersRaiseStk_t _
        (noTblSer_t (S := atomicSig ℓ Pt) regLen_ge13 (.opt (B 32)) trivial _))) ?_
    refine nsersCaseSub_t regLen_ge13 _
      (nsersSub_t _ (nsersRaiseStk_t _
        (noTblSer_t (S := atomicSig ℓ Pt) regLen_ge13
          (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) ⟨trivial, trivial, trivial, trivial⟩ _))) ?_
    refine nsersCaseSub_t regLen_ge13 _
      (nsersSub_t _ (nsersRaiseStk_t _
        (noTblSer_t (S := atomicSig ℓ Pt) regLen_ge13
          (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) ⟨trivial, trivial, trivial, trivial⟩ _)))
      (nsersSub_t _ (nsersRaiseStk_t _
        (noTblSer_t (S := atomicSig ℓ Pt) regLen_ge13 (.opt BinStT) trivial _)))

private theorem optRecvResult_bits_cli {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (π : List Bool)
    (rr? : Option (recvResultT (ℓ := ℓ) (Pt := Pt)).denote) :
    (noTblSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13
      (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) ⟨trivial, trivial, trivial, trivial⟩ π).bits rr? =
      BitCodec.encode (rr?.map recvResultDec) := by
  rw [noTblSer_bits (S := atomicSig ℓ Pt) (w := w) regLen_ge13
    (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) ⟨trivial, trivial, trivial, trivial⟩ π rr?]
  rcases rr? with _ | (⟨⟩ | ⟨t0, i0, m?⟩)
  · rfl
  · rfl
  · cases m? <;> rfl

/-- **Exact bit equality for `cliRespPairSer` on EVERY `t : (BhCliG S ℓ).Domain` and EVERY `r`!** -/
theorem cliRespPairSer_bits (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (π : List Bool)
    (t : (BhCliG S ℓ).Domain) (r : (e2eBhAdapterCodecSat S ℓ Pt w).R.denote) :
    (cliRespPairSer S ℓ w Pt π).bits ((e2eBhAdapterCodecSat S ℓ Pt w).qenc t, r) =
      @BitCodec.encode ((BhCliG S ℓ).Range t) (_root_.MainSecurity.OracleRangeCodec.codec t)
        ((e2eBhAdapterCodecSat S ℓ Pt w).rdec t r) := by
  rcases t with (kq | ⟨sid⟩) | ⟨i, (((trq | chq) | dlq) | ijq) | crq⟩
  · rcases r with (kr | _) | _
    · dsimp only [e2eBhAdapterCodecSat, e2eBhAdapterCodec, e2eAdapterCodec, cliRespPairSer,
        NSerSP.toNSerS, nsersCaseSub, sumDispatch, nsersSub, SubNav.root, SubNav.fst, SubNav.snd,
        SubNav.weaken, SubNav.asInl,
        Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.getInl]
      exact keyIndRSerFull_bits w _ kr
    · rfl
    · rfl
  · rcases r with (_ | optIdx) | _
    · rfl
    · dsimp only [e2eBhAdapterCodecSat, e2eBhAdapterCodec, e2eAdapterCodec, cliRespPairSer,
        NSerSP.toNSerS, nsersCaseSub, sumDispatch, nsersSub, nsersRaiseStk, SubNav.root, SubNav.fst,
        SubNav.snd, SubNav.weaken, SubNav.asInl, SubNav.asInr,
        Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.getInl,
        Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.getInr]
      exact noTblSer_bits (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt .nat) trivial _ optIdx
    · rfl
  · rcases r with _ | ⟨w?, rr?, st?⟩
    · rfl
    · dsimp only [e2eBhAdapterCodecSat, e2eBhAdapterCodec, e2eAdapterCodec, smQenc, smRdec,
        cliRespPairSer, NSerSP.toNSerS, nsersCaseSub, sumDispatch, nsersSub, nsersRaiseStk,
        SubNav.root, SubNav.fst, SubNav.snd, SubNav.weaken, SubNav.asInl, SubNav.asInr,
        Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.getInl,
        Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.getInr]
      exact noTblSer_bits (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt (B 32)) trivial _ w?
  · rcases r with _ | ⟨w?, rr?, st?⟩
    · rfl
    · dsimp only [e2eBhAdapterCodecSat, e2eBhAdapterCodec, e2eAdapterCodec, smQenc, smRdec,
        cliRespPairSer, NSerSP.toNSerS, nsersCaseSub, sumDispatch, nsersSub, nsersRaiseStk,
        SubNav.root, SubNav.fst, SubNav.snd, SubNav.weaken, SubNav.asInl, SubNav.asInr,
        Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.getInl,
        Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.getInr]
      exact noTblSer_bits (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt (B 32)) trivial _ w?
  · rcases r with _ | ⟨w?, rr?, st?⟩
    · rfl
    · dsimp only [e2eBhAdapterCodecSat, e2eBhAdapterCodec, e2eAdapterCodec, smQenc, smRdec,
        cliRespPairSer, NSerSP.toNSerS, nsersCaseSub, sumDispatch, nsersSub, nsersRaiseStk,
        SubNav.root, SubNav.fst, SubNav.snd, SubNav.weaken, SubNav.asInl, SubNav.asInr,
        Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.getInl,
        Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.getInr]
      exact optRecvResult_bits_cli _ rr?
  · rcases r with _ | ⟨w?, rr?, st?⟩
    · rfl
    · dsimp only [e2eBhAdapterCodecSat, e2eBhAdapterCodec, e2eAdapterCodec, smQenc, smRdec,
        cliRespPairSer, NSerSP.toNSerS, nsersCaseSub, sumDispatch, nsersSub, nsersRaiseStk,
        SubNav.root, SubNav.fst, SubNav.snd, SubNav.weaken, SubNav.asInl, SubNav.asInr,
        Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.getInl,
        Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.getInr]
      exact optRecvResult_bits_cli _ rr?
  · rcases r with _ | ⟨w?, rr?, st?⟩
    · rfl
    · dsimp only [e2eBhAdapterCodecSat, e2eBhAdapterCodec, e2eAdapterCodec, smQenc, smRdec,
        cliRespPairSer, NSerSP.toNSerS, nsersCaseSub, sumDispatch, nsersSub, nsersRaiseStk,
        SubNav.root, SubNav.fst, SubNav.snd, SubNav.weaken, SubNav.asInl, SubNav.asInr,
        Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.getInl,
        Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.getInr]
      simpa using noTblSer_bits (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt BinStT) trivial
        _ st?

private theorem lawful_bhCliRange (S : Setup) (ℓ : ℕ) (t : (BhCliG S ℓ).Domain) :
    @LawfulBitCodec ((BhCliG S ℓ).Range t) (_root_.MainSecurity.OracleRangeCodec.codec t) := by
  rcases t with (kq | ⟨_⟩) | ⟨_, (((_ | _) | _) | _) | _⟩
  · exact lawful_keyIndResponse
  · lawful_codec
  · lawful_codec
  · lawful_codec
  · lawful_codec
  · lawful_codec
  · lawful_codec

/-- **Exact `(cliBhGame S ℓ).decR` round-trip for `cliRespPairSer` across ALL `t` and ALL `r`!** -/
theorem cliBhGame_decR_cliRespPairSer (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (π : List Bool) (t : (BhCliG S ℓ).Domain) (r : (e2eBhAdapterCodecSat S ℓ Pt w).R.denote) :
    (cliBhGame S ℓ).decR t ((cliRespPairSer S ℓ w Pt π).bits
        ((e2eBhAdapterCodecSat S ℓ Pt w).qenc t, r)) =
      (e2eBhAdapterCodecSat S ℓ Pt w).rdec t r := by
  rw [cliRespPairSer_bits]
  exact @nativeWire_decodeOut_encode ((BhCliG S ℓ).Range t)
    (_root_.MainSecurity.OracleRangeCodec.codec t) (lawful_bhCliRange S ℓ t) _
    ((e2eBhAdapterCodecSat S ℓ Pt w).rdec t r)

private theorem cliRespPairSer_tS_le_ki_ctl (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (kc : KeyIndQuery S ⊕ BHDRCtlQuery S) (r : (e2eBhAdapterCodecSat S ℓ Pt w).R.denote) :
    2 + 3 + (5 + (cliRespPairSer S ℓ w Pt []).time
        ((e2eBhAdapterCodecSat S ℓ Pt w).qenc (.inl kc), r) + 5) ≤
      64 * ((cliRespPairSer S ℓ w Pt []).bits
        ((e2eBhAdapterCodecSat S ℓ Pt w).qenc (.inl kc), r)).length + 5000 := by
  have hn_f := navCode_length_le [false]
  have hn_ft := navCode_length_le [false, true]
  have hn_t := navCode_length_le [true]
  have hn_tt := navCode_length_le [true, true]
  dsimp only [List.length_cons, List.length_nil] at hn_f hn_ft hn_t hn_tt
  have he0 : (BitCodec.encode (0 : ℕ)).length ≤ 10 := by
    change (((natToBits 0).flatMap fun b => [true, b]) ++ [false, false]).length ≤ 10
    simp [natToBits]
  rcases kc with kq | ⟨sid⟩
  · rcases r with (kr | _) | _
    · have hk := keyIndRSerFull_time_le (ℓ := ℓ) (Pt := Pt) w
        (π := [true, true, true]) (by decide) kr
      rw [← keyIndRSerFull_bits w [true, true, true] kr] at hk
      dsimp only [e2eBhAdapterCodecSat, e2eBhAdapterCodec, e2eAdapterCodec, cliRespPairSer,
        NSerSP.toNSerS, nsersCaseSub, sumDispatch, nsersSub, SubNav.root, SubNav.fst, SubNav.snd,
        SubNav.weaken, SubNav.asInl, List.nil_append, List.cons_append,
        Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.getInl] at hk ⊢
      omega
    · dsimp only [e2eBhAdapterCodecSat, e2eBhAdapterCodec, e2eAdapterCodec, cliRespPairSer,
        NSerSP.toNSerS, nsersCaseSub, sumDispatch, nsersSub, nsersConst, nsersRaiseStk,
        NSerS.ofNSerI, Computational.Proofs.WordRAM.Native.PqPhaseLaySer.nserConst,
        SubNav.root, SubNav.fst, SubNav.snd, SubNav.weaken, SubNav.asInl,
        List.nil_append, List.cons_append,
        Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.getInl,
        Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.getInr]
      generalize (BitCodec.encode (0 : ℕ)).length = k0 at he0 ⊢
      omega
    · dsimp only [e2eBhAdapterCodecSat, e2eBhAdapterCodec, e2eAdapterCodec, cliRespPairSer,
        NSerSP.toNSerS, nsersCaseSub, sumDispatch, nsersSub, nsersConst, nsersRaiseStk,
        NSerS.ofNSerI, Computational.Proofs.WordRAM.Native.PqPhaseLaySer.nserConst,
        SubNav.root, SubNav.fst, SubNav.snd, SubNav.weaken, SubNav.asInl,
        List.nil_append, List.cons_append,
        Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.getInl,
        Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.getInr]
      generalize (BitCodec.encode (0 : ℕ)).length = k0 at he0 ⊢
      omega
  · rcases r with (_ | optIdx) | _
    · dsimp only [e2eBhAdapterCodecSat, e2eBhAdapterCodec, e2eAdapterCodec, cliRespPairSer,
        NSerSP.toNSerS, nsersCaseSub, sumDispatch, nsersSub, nsersConst, nsersRaiseStk,
        NSerS.ofNSerI, Computational.Proofs.WordRAM.Native.PqPhaseLaySer.nserConst,
        SubNav.root, SubNav.fst, SubNav.snd, SubNav.weaken, SubNav.asInl, SubNav.asInr,
        Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.getInl,
        Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.getInr,
        List.nil_append, List.cons_append, List.length_cons, List.length_nil]
      omega
    · let πs : List Bool := [true, true, true]
      have ha := noTblSer_time_le (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt .nat) trivial
        πs optIdx
      have hsl : noTblBitSlope (Ty.opt (S := atomicSig ℓ Pt) .nat) = 48 := rfl
      have hco : noTblConst (Ty.opt (S := atomicSig ℓ Pt) .nat) πs ≤ 80 := by
        refine le_trans (Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.noTblConst_le_B _ _) ?_
        dsimp only [πs, Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.noTblConstB,
          List.length_cons, List.length_nil]
        omega
      rw [hsl] at ha
      dsimp only [e2eBhAdapterCodecSat, e2eBhAdapterCodec, e2eAdapterCodec, cliRespPairSer,
        NSerSP.toNSerS, nsersCaseSub, sumDispatch, nsersSub, nsersRaiseStk, SubNav.root,
        SubNav.fst, SubNav.snd, SubNav.weaken, SubNav.asInl, SubNav.asInr,
        List.nil_append, List.cons_append,
        Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.getInl,
        Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.getInr, πs]
        at ha hco ⊢
      omega
    · dsimp only [e2eBhAdapterCodecSat, e2eBhAdapterCodec, e2eAdapterCodec, cliRespPairSer,
        NSerSP.toNSerS, nsersCaseSub, sumDispatch, nsersSub, nsersConst, nsersRaiseStk,
        NSerS.ofNSerI, Computational.Proofs.WordRAM.Native.PqPhaseLaySer.nserConst,
        SubNav.root, SubNav.fst, SubNav.snd, SubNav.weaken, SubNav.asInl, SubNav.asInr,
        Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.getInl,
        Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.getInr,
        List.nil_append, List.cons_append, List.length_cons, List.length_nil]
      omega

private theorem cliRespPairSer_tS_le_tr_ch (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (t : (BhCliG S ℓ).Domain)
    (ht : ∀ kc, t ≠ .inl kc)
    (ht2 : ∀ i dcr, t ≠ .inr (i, .inl (.inl (.inr dcr))))
    (ht3 : ∀ i ijq, t ≠ .inr (i, .inl (.inr ijq)))
    (ht4 : ∀ i crq, t ≠ .inr (i, .inr crq))
    (r : (e2eBhAdapterCodecSat S ℓ Pt w).R.denote) :
    2 + 3 + (5 + (cliRespPairSer S ℓ w Pt []).time
        ((e2eBhAdapterCodecSat S ℓ Pt w).qenc t, r) + 5) ≤
      64 * ((cliRespPairSer S ℓ w Pt []).bits
        ((e2eBhAdapterCodecSat S ℓ Pt w).qenc t, r)).length +
      5000 := by
  have hn_f := navCode_length_le [false]
  have hn_t := navCode_length_le [true]
  have hn_ftt := navCode_length_le [false, true, true]
  have hn_fttt := navCode_length_le [false, true, true, true]
  dsimp only [List.length_cons, List.length_nil]
    at hn_f hn_t hn_ftt hn_fttt
  rcases t with kc | ⟨i, (((trq | chq) | dlq) | ijq) | crq⟩
  · exact (ht kc rfl).elim
  · rcases r with _ | ⟨w?, rr?, st?⟩
    · dsimp only [e2eBhAdapterCodecSat, e2eBhAdapterCodec, e2eAdapterCodec, smQenc, cliRespPairSer,
        NSerSP.toNSerS, nsersCaseSub, sumDispatch, nsersSub, nsersConst, nsersRaiseStk,
        NSerS.ofNSerI, Computational.Proofs.WordRAM.Native.PqPhaseLaySer.nserConst,
        SubNav.root, SubNav.fst, SubNav.snd, SubNav.weaken, SubNav.asInr,
        Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.getInl,
        Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.getInr,
        List.nil_append, List.cons_append, List.length_cons, List.length_nil]
      omega
    · let πs : List Bool := [true, true, false]
      have ha := noTblSer_time_le (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt (B 32)) trivial
        πs w?
      have hsl : noTblBitSlope (Ty.opt (S := atomicSig ℓ Pt) (B 32)) = 48 := rfl
      have hco : noTblConst (Ty.opt (S := atomicSig ℓ Pt) (B 32)) πs ≤ 60 := by
        refine le_trans (Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.noTblConst_le_B _ _) ?_
        dsimp only [πs, B, Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.noTblConstB,
          List.length_cons, List.length_nil]
        omega
      rw [hsl] at ha
      dsimp only [e2eBhAdapterCodecSat, e2eBhAdapterCodec, e2eAdapterCodec, smQenc, cliRespPairSer,
        NSerSP.toNSerS, nsersCaseSub, sumDispatch, nsersSub, nsersRaiseStk, SubNav.root,
        SubNav.fst, SubNav.snd, SubNav.weaken, SubNav.asInl, SubNav.asInr,
        List.nil_append, List.cons_append,
        Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.getInl,
        Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.getInr, πs]
        at ha hco ⊢
      omega
  · rcases r with _ | ⟨w?, rr?, st?⟩
    · dsimp only [e2eBhAdapterCodecSat, e2eBhAdapterCodec, e2eAdapterCodec, smQenc, cliRespPairSer,
        NSerSP.toNSerS, nsersCaseSub, sumDispatch, nsersSub, nsersConst, nsersRaiseStk,
        NSerS.ofNSerI, Computational.Proofs.WordRAM.Native.PqPhaseLaySer.nserConst,
        SubNav.root, SubNav.fst, SubNav.snd, SubNav.weaken, SubNav.asInr,
        Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.getInl,
        Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.getInr,
        List.nil_append, List.cons_append, List.length_cons, List.length_nil]
      omega
    · let πs : List Bool := [true, true, false]
      have ha := noTblSer_time_le (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt (B 32)) trivial
        πs w?
      have hsl : noTblBitSlope (Ty.opt (S := atomicSig ℓ Pt) (B 32)) = 48 := rfl
      have hco : noTblConst (Ty.opt (S := atomicSig ℓ Pt) (B 32)) πs ≤ 60 := by
        refine le_trans (Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.noTblConst_le_B _ _) ?_
        dsimp only [πs, B, Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.noTblConstB,
          List.length_cons, List.length_nil]
        omega
      rw [hsl] at ha
      dsimp only [e2eBhAdapterCodecSat, e2eBhAdapterCodec, e2eAdapterCodec, smQenc, cliRespPairSer,
        NSerSP.toNSerS, nsersCaseSub, sumDispatch, nsersSub, nsersRaiseStk, SubNav.root,
        SubNav.fst, SubNav.snd, SubNav.weaken, SubNav.asInl, SubNav.asInr,
        List.nil_append, List.cons_append,
        Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.getInl,
        Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.getInr, πs]
        at ha hco ⊢
      omega
  · exact (ht2 i dlq rfl).elim
  · exact (ht3 i ijq rfl).elim
  · exact (ht4 i crq rfl).elim

private theorem cliRespPairSer_tS_le_dl_ij_cr (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (t : (BhCliG S ℓ).Domain)
    (ht : ∀ kc, t ≠ .inl kc) (ht2 : ∀ i tc, t ≠ .inr (i, .inl (.inl (.inl tc))))
    (r : (e2eBhAdapterCodecSat S ℓ Pt w).R.denote) :
    2 + 3 + (5 + (cliRespPairSer S ℓ w Pt []).time
        ((e2eBhAdapterCodecSat S ℓ Pt w).qenc t, r) + 5) ≤
      64 * ((cliRespPairSer S ℓ w Pt []).bits
        ((e2eBhAdapterCodecSat S ℓ Pt w).qenc t, r)).length + 5000 := by
  have hn_f := navCode_length_le [false]
  have hn_t := navCode_length_le [true]
  have hn_ftt := navCode_length_le [false, true, true]
  have hn_fttt := navCode_length_le [false, true, true, true]
  dsimp only [List.length_cons, List.length_nil]
    at hn_f hn_t hn_ftt hn_fttt
  rcases t with kc | ⟨i, ((tc | dlq) | ijq) | crq⟩
  · exact (ht kc rfl).elim
  · exact (ht2 i tc rfl).elim
  · rcases r with _ | ⟨w?, rr?, st?⟩
    · dsimp only [e2eBhAdapterCodecSat, e2eBhAdapterCodec, e2eAdapterCodec, smQenc, cliRespPairSer,
        NSerSP.toNSerS, nsersCaseSub, sumDispatch, nsersSub, nsersConst, nsersRaiseStk,
        NSerS.ofNSerI, Computational.Proofs.WordRAM.Native.PqPhaseLaySer.nserConst,
        SubNav.root, SubNav.fst, SubNav.snd, SubNav.weaken, SubNav.asInr,
        Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.getInl,
        Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.getInr,
        List.nil_append, List.cons_append, List.length_cons, List.length_nil]
      omega
    · let πs : List Bool := [true, true, true, false]
      have ha := noTblSer_time_le (S := atomicSig ℓ Pt) (w := w) regLen_ge13
        (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) ⟨trivial, trivial, trivial, trivial⟩ πs rr?
      have hsl : noTblBitSlope (Ty.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) = 48 := rfl
      have hco : noTblConst (Ty.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) πs ≤ 400 := by
        refine le_trans (Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.noTblConst_le_B _ _) ?_
        dsimp only [πs, recvResultT, PlainT, B,
          Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.noTblConstB,
          List.length_cons, List.length_nil]
        omega
      rw [hsl] at ha
      dsimp only [e2eBhAdapterCodecSat, e2eBhAdapterCodec, e2eAdapterCodec, smQenc, cliRespPairSer,
        NSerSP.toNSerS, nsersCaseSub, sumDispatch, nsersSub, nsersRaiseStk, SubNav.root,
        SubNav.fst, SubNav.snd, SubNav.weaken, SubNav.asInl, SubNav.asInr,
        List.nil_append, List.cons_append,
        Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.getInl,
        Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.getInr, πs]
        at ha hco ⊢
      have hn_ftttt := navCode_length_le [false, true, true, true, true]
      have hn_ftttf := navCode_length_le [false, true, true, true, false]
      dsimp only [List.length_cons, List.length_nil] at hn_ftttt hn_ftttf
      omega
  · rcases r with _ | ⟨w?, rr?, st?⟩
    · dsimp only [e2eBhAdapterCodecSat, e2eBhAdapterCodec, e2eAdapterCodec, smQenc, cliRespPairSer,
        NSerSP.toNSerS, nsersCaseSub, sumDispatch, nsersSub, nsersConst, nsersRaiseStk,
        NSerS.ofNSerI, Computational.Proofs.WordRAM.Native.PqPhaseLaySer.nserConst,
        SubNav.root, SubNav.fst, SubNav.snd, SubNav.weaken, SubNav.asInr,
        Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.getInl,
        Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.getInr,
        List.nil_append, List.cons_append, List.length_cons, List.length_nil]
      omega
    · let πs : List Bool := [true, true, true, false]
      have ha := noTblSer_time_le (S := atomicSig ℓ Pt) (w := w) regLen_ge13
        (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) ⟨trivial, trivial, trivial, trivial⟩ πs rr?
      have hsl : noTblBitSlope (Ty.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) = 48 := rfl
      have hco : noTblConst (Ty.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) πs ≤ 400 := by
        refine le_trans (Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.noTblConst_le_B _ _) ?_
        dsimp only [πs, recvResultT, PlainT, B,
          Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.noTblConstB,
          List.length_cons, List.length_nil]
        omega
      rw [hsl] at ha
      dsimp only [e2eBhAdapterCodecSat, e2eBhAdapterCodec, e2eAdapterCodec, smQenc, cliRespPairSer,
        NSerSP.toNSerS, nsersCaseSub, sumDispatch, nsersSub, nsersRaiseStk, SubNav.root,
        SubNav.fst, SubNav.snd, SubNav.weaken, SubNav.asInl, SubNav.asInr,
        List.nil_append, List.cons_append,
        Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.getInl,
        Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.getInr, πs]
        at ha hco ⊢
      have hn_ftttt := navCode_length_le [false, true, true, true, true]
      have hn_fttttf := navCode_length_le [false, true, true, true, true, false]
      have hn_fttttt := navCode_length_le [false, true, true, true, true, true]
      dsimp only [List.length_cons, List.length_nil] at hn_ftttt hn_fttttf hn_fttttt
      omega
  · rcases r with _ | ⟨w?, rr?, st?⟩
    · dsimp only [e2eBhAdapterCodecSat, e2eBhAdapterCodec, e2eAdapterCodec, smQenc, cliRespPairSer,
        NSerSP.toNSerS, nsersCaseSub, sumDispatch, nsersSub, nsersConst, nsersRaiseStk,
        NSerS.ofNSerI, Computational.Proofs.WordRAM.Native.PqPhaseLaySer.nserConst,
        SubNav.root, SubNav.fst, SubNav.snd, SubNav.weaken, SubNav.asInr,
        Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.getInl,
        Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.getInr,
        List.nil_append, List.cons_append, List.length_cons, List.length_nil]
      omega
    · let πs : List Bool := [true, true, true, true]
      have ha := noTblSer_time_le (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt BinStT) trivial
        πs st?
      have hsl : noTblBitSlope (Ty.opt (S := atomicSig ℓ Pt) BinStT) = 48 := rfl
      have hco : noTblConst (Ty.opt (S := atomicSig ℓ Pt) BinStT) πs ≤ 60 := by
        refine le_trans (Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.noTblConst_le_B _ _) ?_
        dsimp only [πs, BinStT,
          Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.noTblConstB,
          List.length_cons, List.length_nil]
        omega
      rw [hsl] at ha
      dsimp only [e2eBhAdapterCodecSat, e2eBhAdapterCodec, e2eAdapterCodec, smQenc, cliRespPairSer,
        NSerSP.toNSerS, nsersCaseSub, sumDispatch, nsersSub, nsersRaiseStk, SubNav.root,
        SubNav.fst, SubNav.snd, SubNav.weaken, SubNav.asInl, SubNav.asInr,
        List.nil_append, List.cons_append,
        Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.getInl,
        Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.getInr, πs]
        at ha hco ⊢
      have hn_ftttt := navCode_length_le [false, true, true, true, true]
      have hn_fttttt := navCode_length_le [false, true, true, true, true, true]
      dsimp only [List.length_cons, List.length_nil] at hn_ftttt hn_fttttt
      omega

/-- Linear serializer runtime bound for `cliRespPairSer`:
`2 + 3 + (5 + (cliRespPairSer S ℓ w Pt []).time (qenc t, r) + 5) ≤ 64 * |encode (rdec t r)| + 5000`. -/
theorem cliRespPairSer_tS_le (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (t : (BhCliG S ℓ).Domain) (r : (e2eBhAdapterCodecSat S ℓ Pt w).R.denote) :
    2 + 3 + (5 + (cliRespPairSer S ℓ w Pt []).time
        ((e2eBhAdapterCodecSat S ℓ Pt w).qenc t, r) + 5) ≤
      64 * (@BitCodec.encode ((BhCliG S ℓ).Range t) (_root_.MainSecurity.OracleRangeCodec.codec t)
        ((e2eBhAdapterCodecSat S ℓ Pt w).rdec t r)).length + 5000 := by
  rw [← cliRespPairSer_bits S ℓ w Pt [] t r]
  rcases t with kc | ⟨i, ((tc | dlq) | ijq) | crq⟩
  · exact cliRespPairSer_tS_le_ki_ctl S ℓ w Pt kc r
  · exact cliRespPairSer_tS_le_tr_ch S ℓ w Pt _ (by simp) (by simp) (by simp) (by simp) r
  · exact cliRespPairSer_tS_le_dl_ij_cr S ℓ w Pt _ (by simp) (by simp) r
  · exact cliRespPairSer_tS_le_dl_ij_cr S ℓ w Pt _ (by simp) (by simp) r
  · exact cliRespPairSer_tS_le_dl_ij_cr S ℓ w Pt _ (by simp) (by simp) r

/-- **Parametric `bhPairHandlePC`** (`dst := 3`, `offs := [0, 1]`) for any response type `R_ty` and
any stack-buffered pair serializer `respSer : NSerS w (aEnc ℓ Pt) regLen 3 (.prod Q R_ty) []`. -/
@[expose] def bhPairHandlePC (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (hw4 : 4 ≤ w)
    (R_ty : Ty (atomicSig ℓ Pt))
    (respSer : NSerS w (aEnc ℓ Pt) regLen 3 (.prod (e2eTargetGameCodecSat S ℓ Pt w).Q R_ty) [])
    (FB room xMax lB tD tS : ℕ) (dst : ℕ := 3) : PhaseCode where
  pre := bhQueryDesCode S ℓ w Pt hw4 0 ++ stStoreCode FB
  suf := pairQLoadCode dst 1 ++ natSerSufS 2 respSer (bhQueryDesLen + 5 + lB + 14)
  ptr := regOut
  len := regLen
  offs := [0, 1]
  dst := dst
  room := room
  tPre := tD + 5
  tSuf := 14 + (3 + 2 * tS)
  xMax := xMax

/-- Concrete Hop-1 CLI **handle** `PhaseCode` (`cliHandlePC`) using `cliRespPairSer`. -/
@[expose] def cliHandlePC (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (hw4 : 4 ≤ w)
    (FB room xMax lB tD tS : ℕ) (dst : ℕ := 3) : PhaseCode :=
  bhPairHandlePC S ℓ w Pt hw4 (e2eBhAdapterCodecSat S ℓ Pt w).R (cliRespPairSer S ℓ w Pt [])
    FB room xMax lB tD tS dst

private theorem e2eBhAdapterCodecSat_qenc_eq (S : Setup) (ℓ : ℕ) (Pt : Type) (w : ℕ)
    (gq : (BhCliG S ℓ).Domain) :
    (e2eBhAdapterCodecSat S ℓ Pt w).qenc gq = (e2eTargetGameCodecSat S ℓ Pt w).qenc gq := by
  rcases gq with (_ | ⟨_⟩) | ⟨_, (((_ | _) | _) | _) | _⟩ <;> rfl

/-- **Parametric `DesSerOKV` for `bhPairHandlePC` at explicit `(hp_cur, hp_next, Hm)`**. -/
theorem bhPairHandle_desSerOKV_at {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (hw4 : 4 ≤ w) (M : RAMMacros)
    {R_ty : Ty (atomicSig ℓ Pt)}
    (respSer : NSerS w (aEnc ℓ Pt) regLen 3 (.prod (e2eTargetGameCodecSat S ℓ Pt w).Q R_ty) [])
    (FB HB dst room hp_cur hp_next Hm xMax lB tB tD tS : ℕ) {σ : Ty (atomicSig ℓ Pt)}
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    (t : (BhG S ℓ).Domain)
    (RelO : List Bool → R_ty.denote → Prop)
    (Pser : R_ty.denote → Prop)
    (G : (Ty.prod R_ty σ).denote → Prop)
    (hPG : ∀ v, G v → Pser v.1)
    (hW : NatWidthAt w Hm tS) (hL : LayoutOK FB HB dst room)
    (hΔ : hp_cur + (tD + tB) ≤ hp_next) (hHm : hp_next ≤ Hm)
    (htS : ∀ r, Pser r →
      2 + 3 + (5 + respSer.time ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, r) + 5) ≤ tS)
    (hOut : ∀ v, G v →
      RelO (respSer.bits ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, v.1)) v.1)
    (snap : RAMSnapshot numRegs) (s : σ.denote)
    (hinv : NatInvAt w (aEnc ℓ Pt) HB hp_cur Hm σ snap s)
    (hin : InOK w HB ((bhGame S ℓ).encQ t))
    (htD : bhQueryTD w ((bhGame S ℓ).encQ t).length ≤ tD) :
    DesSerOKV I w M (aEnc ℓ Pt)
      (bhPairHandlePC S ℓ w Pt hw4 R_ty respSer FB room xMax lB tD tS dst)
      (phaseProg (bhPairHandlePC S ℓ w Pt hw4 R_ty respSer FB room xMax lB tD tS dst) body) lB tB
      snap ((bhGame S ℓ).encQ t) (.prod R_ty σ)
      (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil) :
        Env [σ, (e2eTargetGameCodecSat S ℓ Pt w).Q]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (v : R_ty.denote × σ.denote) =>
        RelO p.1 v.1 ∧ NatInvAt w (aEnc ℓ Pt) HB hp_next Hm σ p.2 v.2) G := by
  have hw0 : 0 < w := by omega
  set pc := bhPairHandlePC S ℓ w Pt hw4 R_ty respSer FB room xMax lB tD tS dst with hpcDef
  set P := phaseProg pc body with hPdef
  set bs := (bhGame S ℓ).encQ t with hbsDef
  obtain ⟨-, hWH⟩ := hW
  obtain ⟨hdst, hHB0, hFB⟩ := hL
  obtain ⟨hinv1, hinv2, -, hinv3⟩ := hinv
  have hFm : Fits w Hm := fits_mono hWH (by omega)
  have hload := ramLoad_eq w HB snap bs hin (fits_mono hFm (by omega))
  have hhp0 : (loadCfg w snap bs).data.regs regHp = snap.data.regs regHp := rfl
  have hst0 : (loadCfg w snap bs).data.regs regSt = snap.data.regs regSt := rfl
  have hDpre : DesPre w HB tD bs (loadCfg w snap bs) := by
    refine ⟨fun i hi => writeWords_input_lt _ bs w i hi, hin.2, hHB0, by omega, ?_⟩
    rw [hhp0]; exact fits_mono hWH (by omega)
  have h0 : BlockAt P 0 (bhQueryDesCode S ℓ w Pt hw4 0 ++
      (stStoreCode FB ++ (body ++ (pairQLoadCode dst 1 ++
        (natSerSufS 2 respSer (bhQueryDesLen + 5 + lB + 14) ++ [.halt regOut regLen]))))) := by
    rw [hPdef, hpcDef]; simp only [phaseProg, bhPairHandlePC, List.append_assoc]
    exact blockAt_whole _
  let InSingle : List Bool → (e2eTargetGameCodecSat S ℓ Pt w).Q.denote → Prop :=
    fun bs' q' => bs' = bs ∧ q' = (e2eTargetGameCodecSat S ℓ Pt w).qenc t
  have hDes := bhQueryDes_desOK (S := S) (ℓ := ℓ) (Pt := Pt) hw4 (spec := wireSpec I) M P 0 HB tD
    InSingle (fun _ _ ⟨hb, hq⟩ => ⟨t, hb, hq, hb ▸ hin.1, hb ▸ htD⟩) h0.left
  have hIn : InSingle bs ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) := ⟨rfl, rfl⟩
  let PairT := Ty.prod (e2eTargetGameCodecSat S ℓ Pt w).Q R_ty
  let PserP : PairT.denote → Prop :=
    fun qr => qr.1 = (e2eTargetGameCodecSat S ℓ Pt w).qenc t ∧ Pser qr.2
  refine natDesSerOK_haltVS hw0 M (aEnc ℓ Pt) pc body lB tB bhQueryDesLen 2 3 HB Hm tD tS
    (bhQueryDesCode S ℓ w Pt hw4 0) respSer (stStoreCode FB)
    (pairQLoadCode dst 1) HB (bhQueryDesCode_length S ℓ w Pt hw4 0) hlB rfl rfl rfl rfl
    (by simp [hpcDef, bhPairHandlePC, stStoreCode])
    (by simp [hpcDef, bhPairHandlePC, pairQLoadCode]) _ hDes PserP
    (fun bs' qr => bs' = respSer.bits qr)
    (fun ⟨q, r⟩ ⟨hq, hr⟩ => by dsimp only at hq; subst hq; exact htS r hr)
    (fun _ _ => rfl) snap bs _ hload _ hIn hDpre _
    (t := .prod R_ty σ) id _ G ?_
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
    simp only [e1, e2, hpcDef, bhPairHandlePC] at d1 d2 d3 d4 d5
    obtain ⟨_, _, _, xrR, xsR⟩ := d4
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
    have htS_pos := htS v.1 (hPG v hG)
    refine ⟨pairQLoadCode_safe w dst 1 c'
      (by rw [d1]; exact fits_mono hFm (by omega))
      (by rw [d1]; exact fits_mono hFm (by omega))
      (fits_mono hFm (by omega)) (fits_mono hFm (by omega))
      (by rw [d1]; exact fits_mono hFm (by omega)) (fits_mono hWH (by omega)),
      ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, v.1), ⟨rfl, hPG v hG⟩,
      ⟨?_, by rw [g3]; omega, by rw [g3]; omega, hWH⟩, ?_⟩
    · rw [g1, g3]
      refine ⟨by omega, by omega, le_rfl, ?_, ?_⟩
      · rw [hmL0]; exact Repr_transfer w (aEnc ℓ Pt) hagL (by omega) _ _ _ hqR'
      · rw [hmL1]; exact Repr_transfer w (aEnc ℓ Pt) hagL (by omega) _ _ _ xrR
    · intro c'' o1 o3 _ o5 o6
      refine ⟨by rw [o1]; exact hOut v hG, ?_⟩
      simp only [NatInvAt, haltSnap]
      rw [o3, g3, o5, g2]
      refine ⟨by omega, by omega, hHm, ?_⟩
      exact Repr_stable w (aEnc ℓ Pt)
        (fun a _ ha => by rw [o6 a (by rw [g3]; exact ha)]; exact hagL a (by omega) ha)
        σ v.2 _ xsR

/-- **Strong 1-stage `DesSerOKG` for `cliHandlePC` at explicit `(hp_cur, hp_next, Hm)`**. -/
theorem cliHandle_dsStep_strong_at {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (hw4 : 4 ≤ w) (M : RAMMacros) (A : AnsPred I)
    (FB HB dst room hp_cur hp_next Hm xMax lB tB tD tS : ℕ) {σ : Ty (atomicSig ℓ Pt)}
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, (e2eBhAdapterCodecSat S ℓ Pt w).Q]
      (.prod (e2eBhAdapterCodecSat S ℓ Pt w).R σ))
    {snap : RAMSnapshot numRegs} {s : σ.denote}
    {gq : (BhCliG S ℓ).Domain}
    (hResp : ∀ v ∈ gsupp I A (wireEval cm
        (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ Pt w).qenc gq) .nil))),
      2 + 3 + (5 + (cliRespPairSer S ℓ w Pt []).time
        ((e2eBhAdapterCodecSat S ℓ Pt w).qenc gq, v.1) + 5) ≤ tS)
    (hW : NatWidthAt w Hm tS) (hL : LayoutOK FB HB dst room)
    (hΔ : hp_cur + (tD + tB) ≤ hp_next) (hHm : hp_next ≤ Hm)
    (hinv : NatInvAt w (aEnc ℓ Pt) HB hp_cur Hm σ snap s)
    (hin : InOK w HB ((cliBhGame S ℓ).encQ gq))
    (htD : bhQueryTD w ((cliBhGame S ℓ).encQ gq).length ≤ tD) :
    DesSerOKG I w M (aEnc ℓ Pt) A
      (cliHandlePC S ℓ w Pt hw4 FB room xMax lB tD tS dst)
      (phaseProg (cliHandlePC S ℓ w Pt hw4 FB room xMax lB tD tS dst) body) lB tB
      snap ((cliBhGame S ℓ).encQ gq) cm
      (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ Pt w).qenc gq) .nil) :
        Env [σ, (e2eBhAdapterCodecSat S ℓ Pt w).Q]) id
      (fun (p : List Bool × RAMSnapshot numRegs)
          (v : (e2eBhAdapterCodecSat S ℓ Pt w).R.denote × σ.denote) =>
        (p.1 = @BitCodec.encode ((BhCliG S ℓ).Range gq)
            (_root_.MainSecurity.OracleRangeCodec.codec gq)
            ((e2eBhAdapterCodecSat S ℓ Pt w).rdec gq v.1) ∧
          (cliBhGame S ℓ).decR gq p.1 = (e2eBhAdapterCodecSat S ℓ Pt w).rdec gq v.1) ∧
        NatInvAt w (aEnc ℓ Pt) HB hp_next Hm σ p.2 v.2) := by
  have hqe := e2eBhAdapterCodecSat_qenc_eq S ℓ Pt w gq
  have hbits : ∀ r, (cliRespPairSer S ℓ w Pt []).bits
      ((e2eTargetGameCodecSat S ℓ Pt w).qenc gq, r) =
      @BitCodec.encode ((BhCliG S ℓ).Range gq) (_root_.MainSecurity.OracleRangeCodec.codec gq)
        ((e2eBhAdapterCodecSat S ℓ Pt w).rdec gq r) := by
    intro r; rw [← hqe]; exact cliRespPairSer_bits S ℓ w Pt [] gq r
  have hdecR : ∀ r, (cliBhGame S ℓ).decR gq
      ((cliRespPairSer S ℓ w Pt []).bits ((e2eTargetGameCodecSat S ℓ Pt w).qenc gq, r)) =
      (e2eBhAdapterCodecSat S ℓ Pt w).rdec gq r := by
    intro r; rw [← hqe]; exact cliBhGame_decR_cliRespPairSer S ℓ w Pt [] gq r
  rw [hqe] at hResp ⊢
  have hV := bhPairHandle_desSerOKV_at (I := I) hw4 M (cliRespPairSer S ℓ w Pt [])
    FB HB dst room hp_cur hp_next Hm xMax lB tB tD tS body hlB gq
    (fun bs r => bs = @BitCodec.encode ((BhCliG S ℓ).Range gq)
        (_root_.MainSecurity.OracleRangeCodec.codec gq)
        ((e2eBhAdapterCodecSat S ℓ Pt w).rdec gq r) ∧
      (cliBhGame S ℓ).decR gq bs = (e2eBhAdapterCodecSat S ℓ Pt w).rdec gq r)
    (fun r => 2 + 3 + (5 + (cliRespPairSer S ℓ w Pt []).time
      ((e2eTargetGameCodecSat S ℓ Pt w).qenc gq, r) + 5) ≤ tS)
    (fun v => v ∈ gsupp I A (wireEval cm
      (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc gq) .nil))))
    hResp hW hL hΔ hHm (fun _ hr => hr)
    (fun v _ => ⟨hbits v.1, hdecR v.1⟩)
    snap s hinv hin htD
  exact desSerOKG_of_V hV

/-- **Parametric `bhPairHandlePC_touched_where_at`** at arbitrary `fuel : ℕ` and explicit
`(hp_cur, hp_next, Hm)` under `Hm + tS ≤ B`. -/
theorem bhPairHandlePC_touched_where_at {S : Setup} {ℓ w B : ℕ} {Pt : Type} [BitCodec Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (hw4 : 4 ≤ w) (M : RAMMacros) (Ans : AnsPred I)
    {R_ty : Ty (atomicSig ℓ Pt)}
    (respSer : NSerS w (aEnc ℓ Pt) regLen 3 (.prod (e2eTargetGameCodecSat S ℓ Pt w).Q R_ty) [])
    (hSerT : NSerST respSer)
    (FB HB dst room hp_cur hp_next Hm xMax lB tB tD tS : ℕ)
    (hB : Hm + tS ≤ B)
    {σ : Ty (atomicSig ℓ Pt)} (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, (e2eTargetGameCodecSat S ℓ Pt w).Q] (.prod R_ty σ))
    {s : σ.denote} (t : (BhG S ℓ).Domain)
    (hResp : ∀ v ∈ gsupp I Ans (wireEval cm
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))),
      2 + 3 + (5 + respSer.time ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, v.1) + 5) ≤ tS)
    (hW : NatWidthAt w Hm tS) (hL : LayoutOK FB HB dst room)
    (hΔ : hp_cur + (tD + tB) ≤ hp_next) (hHm : hp_next ≤ Hm)
    (snap : RAMSnapshot numRegs) (hsnap_tch : ∀ a ∈ snap.touched, a < B)
    (hinv : NatInvAt w (aEnc ℓ Pt) HB hp_cur Hm σ snap s)
    (hin : InOK w HB ((bhGame S ℓ).encQ t))
    (htD : bhQueryTD w ((bhGame S ℓ).encQ t).length ≤ tD)
    {time : Env [σ, (e2eTargetGameCodecSat S ℓ Pt w).Q] → ℕ}
    (htime : time (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) ≤ tB)
    (hfits : compFitsW w (aEnc ℓ Pt) Ans cm
      (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)))
    (hok : CompOKGHT P w M (aEnc ℓ Pt) Ans
      (phaseProg (bhPairHandlePC S ℓ w Pt hw4 R_ty respSer FB room xMax lB tD tS dst) body)
      (bhPairHandlePC S ℓ w Pt hw4 R_ty respSer FB room xMax lB tD tS dst).pre.length lB cm
      [0, 1] dst room time)
    (fuel : ℕ) :
    ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere P
        (ramRunPhase (spec := wireSpec I) w M
          (phaseProg (bhPairHandlePC S ℓ w Pt hw4 R_ty respSer FB room xMax lB tD tS dst) body)
          fuel snap ((bhGame S ℓ).encQ t)) →
      ∀ a ∈ c_end.touched, a < B := by
  intro out c_end
  have hw0 : 0 < w := by omega
  set pc := bhPairHandlePC S ℓ w Pt hw4 R_ty respSer FB room xMax lB tD tS dst with hpcDef
  set Pprog := phaseProg pc body with hPdef
  set bs := (bhGame S ℓ).encQ t with hbsDef
  set qt := (e2eTargetGameCodecSat S ℓ Pt w).qenc t with hqtDef
  have hWH := hW.2
  have hdst := hL.1; have hHB0 := hL.2.1; have hFB := hL.2.2
  have hinv1 := hinv.1; have hinv2 := hinv.2.1; have hinvHm := hinv.2.2.1
  have hHB_le_B : HB ≤ B := by omega
  have hFm : Fits w Hm := fits_mono hWH (by omega)
  have hDS := bhPairHandle_desSerOKV_at (I := I) hw4 M respSer FB HB dst room hp_cur hp_next Hm
    xMax lB tB tD tS body hlB t (fun _ _ => True)
    (fun r => 2 + 3 + (5 + respSer.time (qt, r) + 5) ≤ tS)
    (fun v => v ∈ gsupp I Ans (wireEval cm (.cons s (.cons qt .nil))))
    hResp hW hL hΔ hHm (fun _ hr => hr) (fun _ _ => trivial) snap s hinv hin htD
  have h0 : BlockAt Pprog 0 (bhQueryDesCode S ℓ w Pt hw4 0 ++
      (stStoreCode FB ++ (body ++ (pairQLoadCode dst 1 ++
        (natSerSufS 2 respSer (bhQueryDesLen + 5 + lB + 14) ++ [.halt regOut regLen]))))) := by
    rw [hPdef, hpcDef]; simp only [phaseProg, bhPairHandlePC, List.append_assoc]
    exact blockAt_whole _
  have h1 := blockAt_cons_right h0 (o' := bhQueryDesLen) (by simp [bhQueryDesCode_length])
  have h2 := blockAt_cons_right h1 (o' := bhQueryDesLen + 5) (by simp [stStoreCode])
  have h3 := blockAt_cons_right h2 (o' := bhQueryDesLen + 5 + lB) (by simp [hlB])
  have h4 := blockAt_cons_right h3 (o' := bhQueryDesLen + 5 + lB + 14) (by simp [pairQLoadCode])
  have hDesT := bhQueryDes_desOKT (spec := wireSpec I) hw4 M Pprog 0 HB tD
    (fun bs' q' => bs' = bs ∧ q' = qt)
    (fun _ _ ⟨hb, hq⟩ => ⟨t, hb, hq, hb ▸ hin.1, hb ▸ htD⟩) h0.left
  have hpl : pc.pre.length = bhQueryDesLen + 5 := by
    simp [hpcDef, bhPairHandlePC, bhQueryDesCode_length, stStoreCode]
  have hsl : pc.suf.length =
      14 + (natSerSufS 2 respSer (bhQueryDesLen + 5 + lB + 14)).length := by
    simp [hpcDef, bhPairHandlePC, pairQLoadCode]; omega
  let PairT := Ty.prod (e2eTargetGameCodecSat S ℓ Pt w).Q R_ty
  let PserP : PairT.denote → Prop := fun qr =>
    qr.1 = qt ∧ 2 + 3 + (5 + respSer.time qr + 5) ≤ tS
  obtain ⟨tSH', gH, hH_sp, hH_tch⟩ :=
    natSerHaltST_spec (spec := wireSpec I) (HB := 0) hw0 respSer hSerT hB PserP
      (fun _ h => h.2) h4.left
  exact desSerOKV_touched_where P (B := B) hlB hDS (fun _ hv => hv) htime hfits hok
    (fun c₀ hload => ramLoad_touched_lt hload hsnap_tch (by rw [← hbsDef]; have := hin.2; omega))
    (PostP₀ := fun c₁ => HB ≤ c₁.data.regs regHp ∧ c₁.data.regs regHp + tB ≤ Hm ∧
      Repr w (aEnc ℓ Pt) HB (c₁.data.regs regHp) c₁.data.mem
        (e2eTargetGameCodecSat S ℓ Pt w).Q qt (c₁.data.mem (FB + 1)))
    (FB := FB)
    (fun c₀ hload => by
      have hload0 := ramLoad_eq w HB snap bs hin (fits_mono hFm (by omega))
      rw [hload0, Option.some.injEq] at hload; subst hload
      have hDpre : DesPre w HB tD bs (loadCfg w snap bs) :=
        ⟨fun i hi => writeWords_input_lt _ bs w i hi, hin.2, hHB0, hinv1,
          fits_mono hWH (by show snap.data.regs regHp + tD ≤ Hm + tS; omega)⟩
      exact desStore_prefix_spec_touched (tB := tB) (Hm := Hm) (B := B) hpl rfl hDesT h1.left
        (fits_mono hFm (by omega)) (by omega) ⟨rfl, rfl⟩ hDpre
        (by show snap.data.regs regHp + tD + tB ≤ Hm; omega) (by omega))
    (by
      rw [hpl]
      refine glue_suf_spec_touched hsl (pairQLoadCode dst 1) rfl
        (pairQLoadCode_isSimpleAll dst 1) h3.left
        (PreL := fun c => 0 < c.data.regs regHp ∧ c.data.regs regFp = FB ∧
          Repr w (aEnc ℓ Pt) 0 (c.data.regs regHp) c.data.mem
            (e2eTargetGameCodecSat S ℓ Pt w).Q qt (c.data.mem (FB + 1)) ∧
          ∃ v : (Ty.prod R_ty σ).denote,
            PserP (qt, v.1) ∧
            Repr w (aEnc ℓ Pt) 0 (c.data.regs regHp) c.data.mem
              (.prod R_ty σ) v (c.data.mem (FB + dst)) ∧
            c.data.regs regHp ≤ Hm)
        (fun c ⟨hhp0, hfpC, hqR, v, hvP, hr, hhpHm⟩ => ?_) hH_sp hH_tch
      obtain ⟨_, _, _, xrR, _⟩ := hr
      have htS_ge := hvP.2
      obtain ⟨g1, _, g3, _, g5⟩ := pairQLoadCode_exec dst 1 c
      rw [hfpC] at g5
      obtain ⟨u0, u1, u2⟩ := upd2_apply c.data.mem (c.data.mem (FB + 1))
        (c.data.mem (c.data.mem (FB + dst))) (c.data.regs regHp)
      have hagL : AgreeOn 0 (c.data.regs regHp) c.data.mem
          (execs (pairQLoadCode dst 1) c).data.mem :=
        fun a _ ha => by rw [g5]; exact u2 a ha
      refine ⟨pairQLoadCode_safe w dst 1 c
        (by rw [hfpC]; exact fits_mono hFm (by omega))
        (by rw [hfpC]; exact fits_mono hFm (by omega))
        (fits_mono hFm (by omega)) (fits_mono hFm (by omega))
        (by rw [hfpC]; exact fits_mono hFm (by omega)) (fits_mono hWH (by omega)),
        pairQLoadCode_instrsTouchedBelow dst 1 B c
          (by rw [hfpC]; omega) (by rw [hfpC]; omega) (by rw [hfpC]; omega) (by omega),
        ⟨(qt, v.1), hvP, ⟨?_, Nat.zero_le _, by rw [g3]; exact hhpHm, hWH⟩⟩⟩
      rw [g1, g3]
      have hm0 : (execs (pairQLoadCode dst 1) c).data.mem (c.data.regs regHp) =
          c.data.mem (FB + 1) := by rw [g5]; exact u0
      have hm1 : (execs (pairQLoadCode dst 1) c).data.mem (c.data.regs regHp + 1) =
          c.data.mem (c.data.mem (FB + dst)) := by rw [g5]; exact u1
      refine ⟨hhp0, Nat.zero_le _, le_rfl, ?_, ?_⟩
      · rw [hm0]; exact Repr_transfer w (aEnc ℓ Pt) hagL (by omega) _ _ _ hqR
      · rw [hm1]; exact Repr_transfer w (aEnc ℓ Pt) hagL (by omega) _ _ _ xrR)
    (fun hb c₁ v c₂ hfp _ ⟨hHB1, hHm1, hq1⟩ _ _ ⟨d1, d2, d3, d4, d5⟩ hv => by
      have hpcDst : pc.dst = dst := by rw [hpcDef]; rfl
      have hpcRoom : pc.room = room := by rw [hpcDef]; rfl
      have hag : AgreeOn HB (c₁.data.regs regHp) c₁.data.mem c₂.data.mem :=
        fun a ha1 ha2 => d5 a ha2 (Or.inr (by rw [hfp, hpcDst, hpcRoom]; omega))
      have hFB1_eq : c₂.data.mem (FB + 1) = c₁.data.mem (FB + 1) :=
        d5 (FB + 1) (by omega) (Or.inl (by rw [hfp, hpcDst]; omega))
      have hq2 : Repr w (aEnc ℓ Pt) HB (c₂.data.regs regHp) c₂.data.mem
          (e2eTargetGameCodecSat S ℓ Pt w).Q qt (c₂.data.mem (FB + 1)) := by
        rw [hFB1_eq]; exact Repr_transfer w (aEnc ℓ Pt) hag d2 _ _ _ hq1
      rw [hfp, hpcDst] at d4
      rw [← hqtDef] at d3
      exact ⟨by omega, by rw [d1, hfp], Repr_lower_all (Nat.zero_le HB) _ _ _ hq2,
        v, ⟨rfl, hResp v hv⟩,
        Repr_lower_all (Nat.zero_le hb) _ _ _ d4,
        by omega⟩)
    fuel

/-- **Concrete `cliHandlePC_touched_where_at`** at arbitrary `fuel : ℕ` and explicit
`(hp_cur, hp_next, Hm)` under `Hm + tS ≤ B`. -/
theorem cliHandlePC_touched_where_at {S : Setup} {ℓ w B : ℕ} {Pt : Type} [BitCodec Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (hw4 : 4 ≤ w) (M : RAMMacros) (Ans : AnsPred I)
    (FB HB dst room hp_cur hp_next Hm xMax lB tB tD tS : ℕ)
    (hB : Hm + tS ≤ B)
    {σ : Ty (atomicSig ℓ Pt)} (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, (e2eBhAdapterCodecSat S ℓ Pt w).Q]
      (.prod (e2eBhAdapterCodecSat S ℓ Pt w).R σ))
    {s : σ.denote} (gq : (BhCliG S ℓ).Domain)
    (hResp : ∀ v ∈ gsupp I Ans (wireEval cm
        (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ Pt w).qenc gq) .nil))),
      2 + 3 + (5 + (cliRespPairSer S ℓ w Pt []).time
        ((e2eBhAdapterCodecSat S ℓ Pt w).qenc gq, v.1) + 5) ≤ tS)
    (hW : NatWidthAt w Hm tS) (hL : LayoutOK FB HB dst room)
    (hΔ : hp_cur + (tD + tB) ≤ hp_next) (hHm : hp_next ≤ Hm)
    (snap : RAMSnapshot numRegs) (hsnap_tch : ∀ a ∈ snap.touched, a < B)
    (hinv : NatInvAt w (aEnc ℓ Pt) HB hp_cur Hm σ snap s)
    (hin : InOK w HB ((cliBhGame S ℓ).encQ gq))
    (htD : bhQueryTD w ((cliBhGame S ℓ).encQ gq).length ≤ tD)
    {time : Env [σ, (e2eBhAdapterCodecSat S ℓ Pt w).Q] → ℕ}
    (htime : time (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ Pt w).qenc gq) .nil)) ≤ tB)
    (hfits : compFitsW w (aEnc ℓ Pt) Ans cm
      (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ Pt w).qenc gq) .nil)))
    (hok : CompOKGHT P w M (aEnc ℓ Pt) Ans
      (phaseProg (cliHandlePC S ℓ w Pt hw4 FB room xMax lB tD tS dst) body)
      (cliHandlePC S ℓ w Pt hw4 FB room xMax lB tD tS dst).pre.length lB cm [0, 1] dst room time)
    (fuel : ℕ) :
    ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere P
        (ramRunPhase (spec := wireSpec I) w M
          (phaseProg (cliHandlePC S ℓ w Pt hw4 FB room xMax lB tD tS dst) body)
          fuel snap ((cliBhGame S ℓ).encQ gq)) →
      ∀ a ∈ c_end.touched, a < B := by
  intro out c_end
  have hqe := e2eBhAdapterCodecSat_qenc_eq S ℓ Pt w gq
  rw [hqe] at hResp htime hfits
  exact bhPairHandlePC_touched_where_at P hw4 M Ans (cliRespPairSer S ℓ w Pt [])
    (cliRespPairSer_t S ℓ w Pt []) FB HB dst room hp_cur hp_next Hm xMax lB tB tD tS hB body hlB
    cm gq hResp hW hL hΔ hHm snap hsnap_tch hinv hin htD htime hfits hok fuel


/-- Pull back a wire-level `supportWhere` `< B` touched bound along any `WireIso S₀ W`. -/
theorem touched_wireIso {ιS ιW : Type} {S₀ : OracleSpec ιS} {W : OracleSpec ιW}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (e : WireIso S₀ W) (ansW : W.Domain → ℕ) {r w B : ℕ} {M : RAMMacros}
    {p : RAMProgram r} {fuel : ℕ} {snap : RAMSnapshot r} {bs : List Bool}
    (hTch : ∀ {out : List Bool} {c_end : RAMCfg r},
      some (out, c_end) ∈ supportWhere (ShortAnsAt S₀ (ansW ∘ e.toQ))
        (ramRunPhase (spec := S₀) w M p fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B)
    {out : List Bool} {c_end : RAMCfg r}
    (hmem : some (out, c_end) ∈ supportWhere (ShortAnsAt W ansW)
      (ramRunPhase (spec := W) w M p fuel snap bs)) :
    ∀ a ∈ c_end.touched, a < B :=
  Computational.Proofs.WordRAM.Compile.Auto.PostTouched.touched_wireIso e ansW hTch hmem

end PhaseAndResidualClosers

end Computational.Proofs.WordRAM.Form1.Cli.CliHop1Touched
