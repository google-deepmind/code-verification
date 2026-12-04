/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`redsHalted` in exported signatures)
public import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
-- proof-setup: allow-public-import (`bhDrvAcceptIkOkE`, `liftE2EExpr`, `liftCtx` in the signature)
public import Computational.Proofs.E2E.Dsl.E2EStateRepr
-- proof-setup: allow-public-import (`liftE2EExpr` in the exported signature)
public import Computational.Proofs.E2E.Dsl.HaltedStartSessionSim
-- proof-setup: allow-public-import (`mkAtomicTestSessionE`, `mkAtomicRevealSpkSkE` in exported signatures)
public import Computational.Proofs.E2E.Dsl.KindRedHalted
-- proof-setup: allow-public-import (`liftCtx` in the exported signature)
public import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
-- proof-setup: allow-public-import (`Expr.renameM` in the exported signature)
public import Computational.Proofs.ReductionDsl.MacroLift
-- proof-setup: allow-public-import (`compKindQueryCode`, `wordBaseTD`, `compKindIface` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
-- proof-setup: allow-public-import (exported signature dependency)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds -- proof-setup: allow-public-import compCostAtL appears in the exported statement
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst -- proof-setup: allow-public-import haltedPureKindRedSat/e2eTargetGameCodecSat appear in the exported statement
-- proof-setup: allow-public-import (consolidated AutoCompHaltedKindP6Base signature dependencies)
public import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindP6Base
-- proof-setup: allow-public-import (`kindXS` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindCostInst
-- proof-setup: allow-public-import (`prepB` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGluePrepKEOK
-- proof-setup: allow-public-import (`asmB` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmAsm
-- proof-setup: allow-public-import (`negInitBudget17` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmInst
-- proof-setup: allow-public-import (`HaltedStepCertG` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmPost
-- proof-setup: allow-public-import (`trackK` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmTrack
-- proof-setup: allow-public-import (`FinishStartCert`, `HaltedStepCert`, `haltedStepCtx` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindHandleKindOK
-- proof-setup: allow-public-import (`isStruct` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo
-- proof-setup: allow-public-import (`KEOK` in the exported signature)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
-- proof-setup: allow-public-import (`hwFour` in exported `compKindQueryCode17` signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
-- proof-setup: allow-public-import (`RAMWidthOK` in exported signatures)
public import Computational.Specifications.MainSecurity.RAMCore
-- proof-setup: allow-public-import (native `BitCodec (KeyIndQuery S)` in the exported signatures)
public import Computational.Specifications.Pqxdh.Security.NativeCodecs
-- proof-setup: allow-public-import (`keyIndQdec`, `keyIndQT` in the exported signatures)
public import Computational.Proofs.IntermediateSpecs.ReductionDsl.TargetCodecs
import Computational.Proofs.E2E.Dsl.KindRedHaltedInst
import Computational.Proofs.E2E.Dsl.RedsHaltedHandleCostLBDl
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.DescBits
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav
import Computational.Proofs.WordRAM.Compile.Templates.BlobEqW
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKeyIndCodecSat
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindMirror
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindPrepStart
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachCore
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindReachSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExprNqAnd
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK

/-!
# Consolidated KiQueryOk & Handle Arm Fuel Certificates (`AutoCompHaltedKindKiFuel`)

Untrusted, proofs only (`std3`). Consolidated internal StepFuel / KiFuel stack.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindKiFuel

open scoped BigOperators
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (haltedDrStepOps redsHalted)
open Computational.Proofs.E2E.Dsl.E2EStateRepr (bhDrvAcceptIkOkE bhNoOpkRespPromotedE
  bhOpkRespPromotedE drvInstMeta e2eDrvStateTy e2eMirrorBaseTy kqAcceptHdr? kqAsAcceptNoOPK?
  kqAsAcceptOPK? kqAsCorruptIK? kqAsInitiateNoOPK? kqAsInitiateOPK? kqAsRevealDhSecrets?
  kqAsTestSession? kqR1 kqR10 kqR2 kqR3 kqR4 kqR5 kqR6 kqR7 kqR8 kqR9 optSumLeft? optSumRight?
  sumRight?)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSim (haltedStepLocalSmGenC)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch (atomicSmQT)
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (drvBitE drvTy emptyDrvStateAtomicE
  finishStartSpkHaltedClampedC finishStartSpkHaltedClampedE initKindC kiQueryOkClampedE
  liftE2EExpr mirrorClampedE prepStartSpkClampedE sessHTy)
open Computational.Proofs.E2E.Dsl.KindRedHalted (keyIndQdec_keyIndQenc krIsDrKeyRespAtomicE
  mkAtomicRevealSpkSkE mkAtomicTestSessionE)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (Ext eCaseOpt eLet optMapE v)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open Computational.Proofs.E2E.Dsl.RedsHaltedHandleCostLBDl (redsHalted_kindRed_handle_cost_ge_dl_prep)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork loopX)
open Computational.Proofs.ReductionDsl.OpQuery (WireBij liftAnsFwd liftIface liftToQ ptag withOpQ)
open Computational.Proofs.ReductionDsl.OpQuery.Iface (addRest)
open Computational.Proofs.ReductionDsl.OpQueryE2E (pqxdhQ primImpl_eq_pure_primAns)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2eAnsFwd e2eIface e2ePrimBij e2eRawTbl
  e2eRest e2eToP e2eWireBij modelRawTbl pqxdhRawDec pqxdhRawEnc pqxdhRawEnc_dec pqxdhRawEntry)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl spqrIn spqrOut spqrOutInv
  spqrOutInv_spqrOut symIn symOut symOutInv symOutInv_symOut)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (AnswersFitAt KeyIndStateShort
  SessionGhostShort answersFitAt_sum encode_bitvec_len encode_bool_len encode_bytes_len
  encode_nat_len_eq encode_option_none_len encode_prod_len encode_publicKey_len mprimTightBudget
  mprim_shortAnsAt mprim_tightShortAnsAt primImpl_shortAnsAt primImpl_tightShortAnsAt
  primTightAnsBudget sessPrimImpl_shortAnsAt sessPrimImpl_tightShortAnsAt sessPrimTightAnsBudget
  shortAnsAt_sessPrimSigma_iff shortAnsAt_sigmaCodec_iff shortAnsAt_singleOracleSigma_iff
  shortAnsAt_sum_inl_iff shortAnsAt_sum_inr_iff smResp_shortAns_sessionGameAnsBound)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles (PrimW sp_storeSlot_regX)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP smallP_append)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (bits_le_of_lt_two_pow)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueryCodeOKOn)
open Computational.Proofs.WordRAM.Compile.CompGen (PrimOKC)
open Computational.Proofs.WordRAM.Compile.DescBits (bits_mono bits_two_pow
  natToBits_length_le_bits)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryL QueryR QueryW)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW Repr Slots ValFitsW
  exprFitsW numRegs regFp regHp wireSpec)
open Computational.Proofs.WordRAM.Compile.LenGuard (lenGuardOK runIn_bin_fault runIn_halt
  runIn_next)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono navCode navCode_length_le rC rD
  rX)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (regC regT regX)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs loadSlot storeSlot)
open Computational.Proofs.WordRAM.Compile.QueryG (PrimOKC.mono_time regD regQ)
open Computational.Proofs.WordRAM.Compile.QueryGN (DesFOKN codeQueryN queryPrimOKN)
open Computational.Proofs.WordRAM.Compile.SpecG (AnsBits)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (blobEqExtra blobEqExtra_le_min)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (BlockTouched InstrsTouchedBelow
  TouchedBelow)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindAnsPred
  compKindQueryCode e2eOpGuardCap e2eOpRawExt e2eOpSer e2eOpSer_bits isPow8E2EOp pqxdhOpDomSer
  wordBaseTD)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds (compCostAtL
  haltedPureKindRedCd_roQuery_compCostAtL_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat
  haltedPureKindRedSat)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindP6Base (mp66 pow8_enc_len
  pow8_isSome qc66 qdom66)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindCostInst (kindXS)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (KCOK.bind
  KCOK.caseSum_pure KCOK.conseq KCOK.ret KCOK.sample_bv256 KEOK.conseq)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGluePrepFilterKEOK (filterB)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGluePrepKEOK (prepB prepOuterB
  prepOuterB_le_1000_prepCost)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmAsm (asmB)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmInst (dlArmBudget17
  negInitBudget17 recvTailBudget_xq17_close_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmPost (HaltedStepCertG)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmStep (stepQepC)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmTrack (trackK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindHandleKindOK (FinishStartCert
  HaltedStepCert finishStartCtx haltedStepCtx)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKeyIndCodecSat (encode_nat_len)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo (KEOK.caseOptEq
  KEOK.iteEq KEOK.letEq KEOK.mono KEOK.struct isStruct isStruct_fits isStruct_noOps)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindMirror (mirror_kindOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi (exprFitsW_pureifyExpr
  exprOps_noOps_pureifyExpr exprWork_eq_zero_of_noOps)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachCore (compKindAnsPred_keyInd_encode_le)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindReachSem (kindReach_bOn_iff)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindRecvTailKCOK (crArmBudget17
  ijArmBudget17 recvTailBudget)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (KindOK KindOK.bind
  KindOK.conseq KindOK.ret KindOK.sample compKindAnsPred_valFitsW lowerKindC lowerKindC_bind
  lowerKindC_query_pure lowerKindC_ret lowerKindC_sample_pure lowerKindE_pure pureifyExpr
  pureifyExpr_eval rkPureOpW rkSiteD)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KCOK KCOK.caseOpt KCOK.ite
  KEOK KEOK.pair KindReach compKindQueryCode17 xq17_keyInd_le xq17_op_eq)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExprNqAnd (KEOK.and KEOK.not
  KEOK.vacuous)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers (two_pow_28_le_sessionIOBound)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindBij compKindIface hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (e2eActiveTag instBitCodecPrefixLiftDom
  isNonHmacE2EOp prefixLiftIface prefixWireBij stageOneModelImpl)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsPureE2EOp)
open Computational.Proofs.WordRAM.Form1.Composition.WireBij (e2eSessionAnsFwd e2eSessionToQ)
open Computational.Proofs.WordRAM.Form1.CompositionCodecsLawful (lawful_kindWire_domain
  lawful_prefixWire_domain)
open Computational.Proofs.WordRAM.Native.BitsRdBase (wordsFor_le_self)
open Computational.Proofs.WordRAM.Native.Code (cpFrameLen wrConst_length)
open Computational.Proofs.WordRAM.Native.Des (ndes)
open Computational.Proofs.WordRAM.Native.DesCost (layK ndesTD ndesTD_mono tagK)
open Computational.Proofs.WordRAM.Native.Layout (Frame Lay TagLay encList encList_cons layEnc
  layEncList)
open Computational.Proofs.WordRAM.Native.LeafSpec (Frame.size)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (keep_regFp nwRegs_regC_regQ regX_ne_regHp)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc bytes_encode_length pbLay pb_encode_length)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (nserBranch nserBranchBits nserBranchTime
  nserBranch_bits_inl nserBranch_bits_inr nserBranch_len nserBranch_time_inl nserBranch_time_inr
  sp_nserBranch sp_nserPrefixed sp_nserSum)
open Computational.Proofs.WordRAM.Native.PqQuerySer (primW_codeQueryN sp_iteC sp_navCode sp_putBit
  sp_wrBlob sp_wrConst sp_wrConstSeq sp_wrNat)
open Computational.Proofs.WordRAM.Native.SerI (NSerI SerKeepN nserBase nserBool nserNat nserOpt
  nserPrefixed nserProd nserSum nserUnit nwSerCode nwSerCode_length nwSer_serFOK
  serKeepN_regFp_regQ)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl sessCodIn sessCodLay
  sessCodLay_layEnc sessCodTy sessCod_adm)
open Computational.Proofs.WordRAM.Native.SessLay (aFrame adm sLay sLay_layEnc vector_bv8_length)
open Computational.Proofs.WordRAM.Native.SessQuerySer (encode_boolToParty flatSer flatSer_bits
  flatSer_time_le flatTimeConst lawful_wireBij_domCodec layNoNatTag prefixedFlatSer
  prefixedFlatSer_bits prefixedFlatSer_time_le regQ_ge13 sessCod_noNatTag sessDomIn sessDomSer
  sessDomSer_bits sessDomTy sessDom_bitCodec sessDom_noTbl sessOpFlat sessOpTagBits spqrOpFlat
  tyFlat tyFlat_noTbl)
open Computational.Proofs.WordRAM.RamLib.Instr (adv adv_pc condHolds goto goto_pc ramStep_bin
  ramStep_branch ramStep_const ramStep_jump)
open Computational.Proofs.WordRAM.RamLib.Run (InR runIn runIn_out)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt BlockSpec)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open CryptoGames.CBC (Plain)
open CryptoGames.LibsignalSession (GhostState)
open CryptoGames.RFC7748 (X25519Pt)
open CryptoVerification.E2E (Bytes bhModelSmDefault e2eTargetGameCodec)
open CryptoVerification.E2E.Abstract (ModelPrimBundle mprimAnsBudget sessPrimAnsBudget
  sessionAnsSlack sessionGameAnsBound sessionIOBound)
open CryptoVerification.E2E.Costed (e2eSig)
open CryptoVerification.E2E.RAM (BhG MPrimG ModelPrimArgs SessG modelDflt primDflt)
open SessionPrim (SessOp SessPrimQuery curveOpList grpOpList instBitCodecSessCod
  instInhabitedPublicKey instInhabitedSessCod instInhabitedSessPrimRange sessPrimImpl sessPrimSpec
  spqrOpList symOpList)
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec RAMBinOp RAMCfg RAMCond RAMData RAMInstr
  RAMMacros RAMProgram RAMWordWindow ShortAns ShortAnsAt ansBudgetSum natToBits packBits
  unpackWords wordsFor writeWords)
open _root_.ReductionDsl (AtomicBaseUnif AtomicCurveCheckOp AtomicGroupOp AtomicPqxdhOp AtomicSort
  AtomicSpqrKemOp AtomicSymOp B BV128 BV256 BV512 Comp E2EKeyIndTag E2ESessionTag Env Expr
  GhostStT Iface Ops PB PK PU32 PlainT PtT Sig SigCodec Ty U32 U64 UniformSamplerTag Var
  atomicE2EOps atomicPureOps atomicSig bits boolToParty bundleOfV bundleT dhSecretsT drKeyOfV
  drKeyT e2eKeyIndTargetIface e2eSessionTargetIface hdrOfV keyIndQdec keyIndQenc keyIndRT
  keyIndRdec recvResultDec recvResultEnc recvResultT sidOfV sidT)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ HandshakeHdr KeyIndQuery KeyIndResponse
  KeyIndState PreKeyBundleInput Primitives QueryBudget SessionId Setup keyIndSpec
  pqxdhKeyIndImpl1KeyReal pqxdhKeyIndImpl1KeyRo primImpl primSpec)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32 SpqrOutBounded keyIndAnsBudget
  primAnsBudget ramWireMin)

section S_AcceptIkKEOK

open CryptoVerification.E2E.Costed (hdrT keyIndQT)

variable {S : Setup} {ℓ : ℕ} {Pt : Type}

/-- `loopX` bound from a per-member bound. -/
theorem loopX_le_mul_mem {α : Type} (K c : ℕ) (xs : List α) {f : α → ℕ}
    (hf : ∀ x ∈ xs, f x ≤ c) : loopX K xs f ≤ K * c := by
  unfold loopX
  have h1 : ((xs.take K).map f).sum ≤ ((xs.take K).map f).length • c :=
    List.sum_le_length_nsmul _ c (fun y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      exact hf x (List.mem_of_mem_take hx))
  rw [List.length_map, smul_eq_mul] at h1
  exact h1.trans (Nat.mul_le_mul_right c (List.length_take_le K xs))

/-- Per-element `pbytesEq` work bound (min-gated on the principal key `a`). -/
theorem pbytesEq_work_le {w : ℕ} (hw : 64 ≤ w) (a b : List UInt8) (ha : a.length ≤ 2 ^ 14) :
    blobEqExtra w (BitCodec.encode a).length (BitCodec.encode b).length ≤ 29987 := by
  refine (blobEqExtra_le_min w _ _).trans ?_
  rw [bytes_encode_length a]
  have h1 : min (9 * a.length + 1) (BitCodec.encode b).length / w ≤ (9 * 2 ^ 14 + 1) / 64 :=
    Nat.div_le_div (by omega) hw (by norm_num)
  have h2 : (9 * 2 ^ 14 + 1) / 64 = 2304 := by norm_num
  omega

/-- The renamed, lifted accept arm unfolds (definitionally) to a flat `letE`/`anyB`/`pbytesEq`
expression. -/
theorem acceptIk_shape {P : SignalPqxdh.Primitives}
    {C : CryptoGames.LibsignalSession.Crypto} {K : CryptoVerification.LibsignalSpqrV1.MlKem}
    {decT : CryptoGames.LibsignalSession.PublicKey → Option Pt}
    {encT : Pt → CryptoGames.LibsignalSession.PublicKey}
    {Γe : List (Ty (e2eSig ℓ))} {Γ : List (Ty (atomicSig ℓ Pt))}
    (r : ∀ ⦃t⦄, Var (liftCtx (Pt := Pt)
      (hdrT :: (e2eMirrorBaseTy S ℓ).prod (keyIndQT S) :: Γe)) t → Var Γ t)
    (nPrins : ℕ) :
    Expr.renameM r (liftE2EExpr (Pt := Pt)
        (bhDrvAcceptIkOkE (P := P) (C := C) (K := K) (decT := decT)
          (encT := encT) nPrins (.fst (.var (.succ .zero))) (.var .zero))) =
      (.letE (.pair (.fst (.fst (.var (r (.succ .zero))))) (.fst (.var (r .zero))))
        (.anyB nPrins (.fst (.var .zero))
          (.op (O := atomicE2EOps ℓ P C K decT encT) (.inl (.inl (.pbytesEq 32 32)))
            (.pair (.snd (.var .zero)) (.snd (.var (.succ .zero))))))) := rfl

/-- Fits obligation of the pure (projected) accept arm. -/
theorem acceptIk_fits {Γe : List (Ty (e2eSig ℓ))} {Γ : List (Ty (atomicSig ℓ Pt))}
    (r : ∀ ⦃t⦄, Var (liftCtx (Pt := Pt)
      (hdrT :: (e2eMirrorBaseTy S ℓ).prod (keyIndQT S) :: Γe)) t → Var Γ t)
    (nPrins Lh w : ℕ) (enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool)
    (hK : Fits w nPrins)
    (hFop : Fits w (16 * w * ((2 ^ 14 + 31) / 32 + (Lh + 31) / 32 + 5)))
    (ρ : Env Γ)
    (hpr : ∀ x ∈ (ρ.get (r (.succ .zero))).1.1, List.length (α := UInt8) x.2 ≤ 2 ^ 14)
    (hh : List.length (α := UInt8) (ρ.get (r .zero)).1 ≤ Lh) :
    exprFitsW w enc
      (Expr.letE (O := atomicPureOps ℓ Pt)
        (.pair (.fst (.fst (.var (r (.succ .zero))))) (.fst (.var (r .zero))))
        (.anyB nPrins (.fst (.var .zero))
          (.op (O := atomicPureOps ℓ Pt) (ReductionDsl.AtomicPureOp.pbytesEq 32 32)
            (.pair (.snd (.var .zero)) (.snd (.var (.succ .zero))))))) ρ := by
  refine ⟨⟨trivial, trivial⟩, hK, trivial, fun x hx => ⟨⟨trivial, trivial⟩, trivial, ?_⟩⟩
  have hx' := hpr x (List.mem_of_mem_take hx)
  refine Nat.lt_of_le_of_lt ?_ hFop
  show 16 * w * ((1 + ((List.length (α := UInt8) x.2 + 31) / 32 + 1) +
    ((List.length (α := UInt8) (ρ.get (r .zero)).1 + 31) / 32 + 1)) + 1 + 1) ≤ _
  refine Nat.mul_le_mul_left _ ?_
  have h1 := Nat.div_le_div_right (c := 32) (Nat.add_le_add_right hx' 31)
  have h2 := Nat.div_le_div_right (c := 32) (Nat.add_le_add_right hh 31)
  omega

/-- Work obligation of the pure (projected) accept arm, for any per-call weight. -/
theorem acceptIk_work {Γe : List (Ty (e2eSig ℓ))} {Γ : List (Ty (atomicSig ℓ Pt))}
    (r : ∀ ⦃t⦄, Var (liftCtx (Pt := Pt)
      (hdrT :: (e2eMirrorBaseTy S ℓ).prod (keyIndQT S) :: Γe)) t → Var Γ t)
    (nPrins c : ℕ)
    (opX : (o : (atomicPureOps ℓ Pt).Op) → ((atomicPureOps ℓ Pt).dom o).denote → ℕ)
    (ρ : Env Γ)
    (hop : ∀ x ∈ (ρ.get (r (.succ .zero))).1.1,
      opX (ReductionDsl.AtomicPureOp.pbytesEq 32 32) (x.2, (ρ.get (r .zero)).1) ≤ c) :
    exprWork opX
      (Expr.letE (O := atomicPureOps ℓ Pt)
        (.pair (.fst (.fst (.var (r (.succ .zero))))) (.fst (.var (r .zero))))
        (.anyB nPrins (.fst (.var .zero))
          (.op (O := atomicPureOps ℓ Pt) (ReductionDsl.AtomicPureOp.pbytesEq 32 32)
            (.pair (.snd (.var .zero)) (.snd (.var (.succ .zero))))))) ρ ≤ nPrins * c := by
  have h := loopX_le_mul_mem nPrins c _ hop
  simp only [exprWork, Nat.zero_add]
  exact h

/-- **`KEOK` for the `kiQueryOk` accept arm `bhDrvAcceptIkOkE`** (one pure certificate).
Preconditions: every mirror principal key has `≤ 2¹⁴` bytes (`9·2¹⁴+1 ≤ 2¹⁷`-bit codec cap), the
header `ik_A` has `≤ Lh` bytes, the loop bound fits, and the `pbytesEq` I/O headroom fits. -/
theorem bhDrvAcceptIkOkE_keok {cap w : ℕ} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γe : List (Ty (e2eSig ℓ))} {Γ : List (Ty (atomicSig ℓ Pt))}
    (r : ∀ ⦃t⦄, Var (liftCtx (Pt := Pt)
      (hdrT :: (e2eMirrorBaseTy S ℓ).prod (keyIndQT S) :: Γe)) t → Var Γ t)
    (nPrins Lh : ℕ) {P : Env Γ → Prop}
    (hK : Fits w nPrins)
    (hFop : Fits w (16 * w * ((2 ^ 14 + 31) / 32 + (Lh + 31) / 32 + 5)))
    (hP : ∀ ρ, P ρ →
      (∀ x ∈ (ρ.get (r (.succ .zero))).1.1, List.length (α := UInt8) x.2 ≤ 2 ^ 14) ∧
      List.length (α := UInt8) (ρ.get (r .zero)).1 ≤ Lh) :
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (Expr.renameM r (liftE2EExpr (Pt := Pt)
        (bhDrvAcceptIkOkE (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
          (encT := MP.sp.encT) nPrins (.fst (.var (.succ .zero))) (.var .zero))))
      (fun _ _ => True) (30000 * nPrins) := by
  rw [acceptIk_shape r nPrins]
  refine KEOK.pure _ (by simp [ExprOps, IsPureE2EOp]) (fun ρ hp _ => ?_) (fun _ _ _ => trivial)
    (fun ρ hp _ => ?_)
  · obtain ⟨hpr, hh⟩ := hP ρ hp
    exact acceptIk_fits r nPrins Lh w (aEnc ℓ Pt) hK hFop ρ hpr hh
  · obtain ⟨hpr, -⟩ := hP ρ hp
    have hw := acceptIk_work r nPrins 29987 (rkPureOpW ℓ Pt w) ρ
      (fun x hx => pbytesEq_work_le hWin.1 _ _ (hpr x hx))
    exact hw.trans (by omega)

end S_AcceptIkKEOK

section S_CorruptArmKEOK

open CryptoVerification.E2E.Costed (FinT keyIndQT)

variable {S : Setup} {ℓ : ℕ} {Pt : Type}

private theorem bits_fin_div {n : ℕ} (hn : n ≤ 2 ^ 32) (k : Fin n) : bits k.val / 256 = 0 := by
  have h1 : Nat.log 2 k.val ≤ Nat.log 2 (2 ^ 32) := Nat.log_mono_right (by omega)
  rw [Nat.log_pow (by norm_num)] at h1
  simp only [bits]
  omega

/-- The renamed, lifted corrupt arm unfolds (definitionally) to a flat
`letE`/`anyB`/`caseOpt`/`finEq` expression. -/
theorem corrupt_shape {P : SignalPqxdh.Primitives}
    {C : CryptoGames.LibsignalSession.Crypto} {K : CryptoVerification.LibsignalSpqrV1.MlKem}
    {decT : CryptoGames.LibsignalSession.PublicKey → Option Pt}
    {encT : Pt → CryptoGames.LibsignalSession.PublicKey}
    {Γe : List (Ty (e2eSig ℓ))} {Γ : List (Ty (atomicSig ℓ Pt))}
    (r : ∀ ⦃t⦄, Var (liftCtx (Pt := Pt)
      (FinT S.N_id :: (e2eDrvStateTy S ℓ).prod (keyIndQT S) :: Γe)) t → Var Γ t)
    (nInst : ℕ) :
    Expr.renameM r (liftE2EExpr (Pt := Pt)
        (.not (bhNoOpkRespPromotedE (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
          nInst (drvInstMeta (.fst (.var (.succ .zero)))) (.var .zero)))) =
      .not (.letE (.pair (.fst (.snd (.snd (.snd (.snd (.fst (.var (r (.succ .zero)))))))))
          (.var (r .zero)))
        (.anyB nInst (.fst (.var .zero))
          (.and
            (.caseOpt (.fst (.snd (.snd (.var .zero)))) (.bool false)
              (.op (O := atomicE2EOps ℓ P C K decT encT) (.inl (.inl (.finEq S.N_id)))
                (.pair (.var .zero) (.snd (.var (.succ (.succ .zero)))))))
            (.caseOpt (.snd (.snd (.snd (.snd (.var .zero))))) (.bool true) (.bool false))))) :=
  rfl

private theorem finEq_ioW (hN : S.N_id ≤ 2 ^ 32) (a : Fin S.N_id × Fin S.N_id) :
    (ReductionDsl.atomicPureOps ℓ Pt).ioW (ReductionDsl.AtomicPureOp.finEq S.N_id) a = 4 := by
  obtain ⟨x, y⟩ := a
  have h : (ReductionDsl.atomicPureOps ℓ Pt).ioW (ReductionDsl.AtomicPureOp.finEq S.N_id) (x, y) =
      (1 + (bits x.val / 256 + 1) + (bits y.val / 256 + 1)) + 1 := rfl
  rw [h, bits_fin_div hN x, bits_fin_div hN y]

private theorem finEq_fits {w : ℕ} (hN : S.N_id ≤ 2 ^ 32) (hWin : RAMWordWindow w)
    (a : Fin S.N_id × Fin S.N_id) :
    Fits w (16 * w * ((ReductionDsl.atomicPureOps ℓ Pt).ioW
      (ReductionDsl.AtomicPureOp.finEq S.N_id) a + 1)) := by
  rw [finEq_ioW hN a]
  have h1 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hWin.1
  have h2 : 16 * w * (4 + 1) < 2 ^ 64 := by
    have := hWin.2
    calc 16 * w * (4 + 1) ≤ 16 * 192 * 5 := by omega
      _ < 2 ^ 64 := by norm_num
  exact Nat.lt_of_lt_of_le h2 h1

private theorem finEq_work [BitCodec Pt] {w : ℕ} (hN : S.N_id ≤ 2 ^ 32)
    (a : Fin S.N_id × Fin S.N_id) :
    rkPureOpW ℓ Pt w (ReductionDsl.AtomicPureOp.finEq S.N_id) a = 9600 := by
  have h : rkPureOpW ℓ Pt w (ReductionDsl.AtomicPureOp.finEq S.N_id) a =
      1600 * 2 + 1600 * (ReductionDsl.atomicPureOps ℓ Pt).ioW
        (ReductionDsl.AtomicPureOp.finEq S.N_id) a := rfl
  rw [h, finEq_ioW hN a]

/-- **`KEOK` for the `kiQueryOk` corrupt arm** `.not (bhNoOpkRespPromotedE nInst ..)` (one pure
certificate, `qFree`). Per scanned instance: at most one `finEq S.N_id` (`rkPureOpW = 9600` when
`S.N_id ≤ 2³²`). Hypotheses: loop bound fits, and `S.N_id ≤ 2³²`. No precondition on `P`. -/
theorem bhNoOpkResp_keok {cap w : ℕ} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γe : List (Ty (e2eSig ℓ))} {Γ : List (Ty (atomicSig ℓ Pt))}
    (r : ∀ ⦃t⦄, Var (liftCtx (Pt := Pt)
      (FinT S.N_id :: (e2eDrvStateTy S ℓ).prod (keyIndQT S) :: Γe)) t → Var Γ t)
    (nInst : ℕ) {P : Env Γ → Prop}
    (hK : Fits w nInst) (hN : S.N_id ≤ 2 ^ 32) :
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (Expr.renameM r (liftE2EExpr (Pt := Pt)
        (.not (bhNoOpkRespPromotedE (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
          (decT := MP.sp.decT) (encT := MP.sp.encT) nInst
          (drvInstMeta (.fst (.var (.succ .zero)))) (.var .zero)))))
      (fun _ _ => True) (9600 * nInst) := by
  rw [corrupt_shape r nInst]
  refine KEOK.pure _ (by simp [ExprOps, IsPureE2EOp]) (fun ρ hp _ => ?_) (fun _ _ _ => trivial)
    (fun ρ hp _ => ?_)
  · show exprFitsW w (aEnc ℓ Pt) (Expr.not (Expr.letE (O := atomicPureOps ℓ Pt)
          (.pair (.fst (.snd (.snd (.snd (.snd (.fst (.var (r (.succ .zero)))))))))
            (.var (r .zero)))
          (.anyB nInst (.fst (.var .zero))
            (.and
              (.caseOpt (.fst (.snd (.snd (.var .zero)))) (.bool false)
                (.op (O := atomicPureOps ℓ Pt) (ReductionDsl.AtomicPureOp.finEq S.N_id)
                  (.pair (.var .zero) (.snd (.var (.succ (.succ .zero)))))))
              (.caseOpt (.snd (.snd (.snd (.snd (.var .zero))))) (.bool true) (.bool false)))))) ρ
    refine ⟨⟨trivial, trivial⟩, hK, trivial, fun x _ => ⟨⟨trivial, ?_⟩, trivial, ?_⟩⟩
    · split
      · trivial
      · exact ⟨⟨trivial, trivial⟩, trivial, finEq_fits hN hWin _⟩
    · split <;> trivial
  · show exprWork (rkPureOpW ℓ Pt w) (Expr.not (Expr.letE (O := atomicPureOps ℓ Pt)
          (.pair (.fst (.snd (.snd (.snd (.snd (.fst (.var (r (.succ .zero)))))))))
            (.var (r .zero)))
          (.anyB nInst (.fst (.var .zero))
            (.and
              (.caseOpt (.fst (.snd (.snd (.var .zero)))) (.bool false)
                (.op (O := atomicPureOps ℓ Pt) (ReductionDsl.AtomicPureOp.finEq S.N_id)
                  (.pair (.var .zero) (.snd (.var (.succ (.succ .zero)))))))
              (.caseOpt (.snd (.snd (.snd (.snd (.var .zero))))) (.bool true) (.bool false)))))) ρ ≤ 9600 * nInst
    simp only [exprWork, Nat.zero_add, Nat.add_zero]
    have hA : ∀ (o : Option (Fin S.N_id)) (f : Fin S.N_id → Fin S.N_id × Fin S.N_id),
        Option.elim o 0 (fun v => rkPureOpW ℓ Pt w (ReductionDsl.AtomicPureOp.finEq S.N_id) (f v))
          ≤ 9600 := by
      intro o f
      cases o with
      | none => exact Nat.zero_le _
      | some v => exact (finEq_work hN (f v)).le
    have hB : ∀ {α : Type} (o : Option α), Option.elim o 0 (fun _ => 0) = 0 := by
      intro α o; cases o <;> rfl
    refine (loopX_le_mul_mem nInst 9600 _ (fun x _ => ?_)).trans_eq (Nat.mul_comm _ _)
    rw [hB, Nat.add_zero]
    exact hA _ _

private theorem finEq_ioW_gen {N : ℕ} (hN : N ≤ 2 ^ 32) (a : Fin N × Fin N) :
    (ReductionDsl.atomicPureOps ℓ Pt).ioW (ReductionDsl.AtomicPureOp.finEq N) a = 4 := by
  obtain ⟨x, y⟩ := a
  have h : (ReductionDsl.atomicPureOps ℓ Pt).ioW (ReductionDsl.AtomicPureOp.finEq N) (x, y) =
      (1 + (bits x.val / 256 + 1) + (bits y.val / 256 + 1)) + 1 := rfl
  rw [h, bits_fin_div hN x, bits_fin_div hN y]

private theorem finEq_fits_gen {N w : ℕ} (hN : N ≤ 2 ^ 32) (hWin : RAMWordWindow w)
    (a : Fin N × Fin N) :
    Fits w (16 * w * ((ReductionDsl.atomicPureOps ℓ Pt).ioW
      (ReductionDsl.AtomicPureOp.finEq N) a + 1)) := by
  rw [finEq_ioW_gen hN a]
  have h1 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hWin.1
  have h2 : 16 * w * (4 + 1) < 2 ^ 64 := by
    have := hWin.2
    calc 16 * w * (4 + 1) ≤ 16 * 192 * 5 := by omega
      _ < 2 ^ 64 := by norm_num
  exact Nat.lt_of_lt_of_le h2 h1

private theorem finEq_work_gen [BitCodec Pt] {N w : ℕ} (hN : N ≤ 2 ^ 32)
    (a : Fin N × Fin N) :
    rkPureOpW ℓ Pt w (ReductionDsl.AtomicPureOp.finEq N) a = 9600 := by
  have h : rkPureOpW ℓ Pt w (ReductionDsl.AtomicPureOp.finEq N) a =
      1600 * 2 + 1600 * (ReductionDsl.atomicPureOps ℓ Pt).ioW
        (ReductionDsl.AtomicPureOp.finEq N) a := rfl
  rw [h, finEq_ioW_gen hN a]

private theorem finVal_ioW_gen {N : ℕ} (hN : N ≤ 2 ^ 32) (a : Fin N) :
    (ReductionDsl.atomicPureOps ℓ Pt).ioW (ReductionDsl.AtomicPureOp.finVal N) a = 2 := by
  have h : (ReductionDsl.atomicPureOps ℓ Pt).ioW (ReductionDsl.AtomicPureOp.finVal N) a =
      (bits a.val / 256 + 1) + (bits a.val / 256 + 1) := rfl
  rw [h, bits_fin_div hN a]

private theorem finVal_fits_gen {N w : ℕ} (hN : N ≤ 2 ^ 32) (hWin : RAMWordWindow w) (a : Fin N) :
    Fits w (16 * w * ((ReductionDsl.atomicPureOps ℓ Pt).ioW
      (ReductionDsl.AtomicPureOp.finVal N) a + 1)) := by
  rw [finVal_ioW_gen hN a]
  have h1 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hWin.1
  have h2 : 16 * w * (2 + 1) < 2 ^ 64 := by
    have := hWin.2
    calc 16 * w * (2 + 1) ≤ 16 * 192 * 3 := by omega
      _ < 2 ^ 64 := by norm_num
  exact Nat.lt_of_lt_of_le h2 h1

private theorem finVal_work_gen [BitCodec Pt] {N w : ℕ} (hN : N ≤ 2 ^ 32) (a : Fin N) :
    rkPureOpW ℓ Pt w (ReductionDsl.AtomicPureOp.finVal N) a = 4800 := by
  have h : rkPureOpW ℓ Pt w (ReductionDsl.AtomicPureOp.finVal N) a =
      1600 * 1 + 1600 * (ReductionDsl.atomicPureOps ℓ Pt).ioW
        (ReductionDsl.AtomicPureOp.finVal N) a := rfl
  rw [h, finVal_ioW_gen hN a]

private theorem bits_u32_div (a : UInt32) : bits a.toNat / 256 = 0 := by
  have hlt : a.toNat < 2 ^ 32 := a.toNat_lt
  have h1 : Nat.log 2 a.toNat ≤ Nat.log 2 (2 ^ 32) := Nat.log_mono_right (by omega)
  rw [Nat.log_pow (by norm_num)] at h1
  simp only [bits]
  omega

private theorem pu32ToNat_ioW (a : UInt32) :
    (ReductionDsl.atomicPureOps ℓ Pt).ioW ReductionDsl.AtomicPureOp.pu32ToNat a = 2 := by
  have h : (ReductionDsl.atomicPureOps ℓ Pt).ioW ReductionDsl.AtomicPureOp.pu32ToNat a =
      1 + (bits a.toNat / 256 + 1) := rfl
  rw [h, bits_u32_div a]

private theorem pu32ToNat_fits {w : ℕ} (hWin : RAMWordWindow w) (a : UInt32) :
    Fits w (16 * w * ((ReductionDsl.atomicPureOps ℓ Pt).ioW
      ReductionDsl.AtomicPureOp.pu32ToNat a + 1)) := by
  rw [pu32ToNat_ioW a]
  have h1 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hWin.1
  have h2 : 16 * w * (2 + 1) < 2 ^ 64 := by
    have := hWin.2
    calc 16 * w * (2 + 1) ≤ 16 * 192 * 3 := by omega
      _ < 2 ^ 64 := by norm_num
  exact Nat.lt_of_lt_of_le h2 h1

private theorem pu32ToNat_work [BitCodec Pt] {w : ℕ} (a : UInt32) :
    rkPureOpW ℓ Pt w ReductionDsl.AtomicPureOp.pu32ToNat a = 54400 := by
  have h : rkPureOpW ℓ Pt w ReductionDsl.AtomicPureOp.pu32ToNat a =
      1600 * 32 + 1600 * (ReductionDsl.atomicPureOps ℓ Pt).ioW
        ReductionDsl.AtomicPureOp.pu32ToNat a := rfl
  rw [h, pu32ToNat_ioW a]

theorem opk_accept_shape {P : SignalPqxdh.Primitives}
    {C : CryptoGames.LibsignalSession.Crypto} {K : CryptoVerification.LibsignalSpqrV1.MlKem}
    {decT : CryptoGames.LibsignalSession.PublicKey → Option Pt}
    {encT : Pt → CryptoGames.LibsignalSession.PublicKey}
    {Γe : List (Ty (e2eSig ℓ))} {Γ : List (Ty (atomicSig ℓ Pt))}
    (r : ∀ ⦃t⦄, Var (liftCtx (Pt := Pt)
      ((FinT S.N_id).prod ((FinT S.N_recv).prod ((FinT S.N_opk).prod CryptoVerification.E2E.Costed.hdrT)) ::
        (e2eDrvStateTy S ℓ).prod (keyIndQT S) :: Γe)) t → Var Γ t)
    (nInst : ℕ) :
    Expr.renameM r (liftE2EExpr (Pt := Pt)
        (.not (bhOpkRespPromotedE (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
          nInst (drvInstMeta (.fst (.var (.succ .zero))))
          (.fst (.var .zero)) (.fst (.snd (.var .zero))) (.fst (.snd (.snd (.var .zero))))))) =
      .not (.letE
        (.pair (.fst (.snd (.snd (.snd (.snd (.fst (.var (r (.succ .zero)))))))))
          (.pair (.fst (.var (r .zero)))
            (.pair (.fst (.snd (.var (r .zero))))
              (.op (O := atomicE2EOps ℓ P C K decT encT) (.inl (.inl (.finVal S.N_opk)))
                (.fst (.snd (.snd (.var (r .zero)))))))))
        (.anyB nInst (.fst (.var .zero))
          (.and
            (.and
              (.caseOpt (.fst (.snd (.snd (.var .zero)))) (.bool false)
                (.op (O := atomicE2EOps ℓ P C K decT encT) (.inl (.inl (.finEq S.N_id)))
                  (.pair (.var .zero) (.fst (.snd (.var (.succ (.succ .zero))))))))
              (.caseOpt (.fst (.snd (.snd (.snd (.var .zero))))) (.bool false)
                (.op (O := atomicE2EOps ℓ P C K decT encT) (.inl (.inl (.finEq S.N_recv)))
                  (.pair (.var .zero) (.fst (.snd (.snd (.var (.succ (.succ .zero))))))))))
            (.caseOpt (.snd (.snd (.snd (.snd (.var .zero))))) (.bool false)
              (.eqN
                (.op (O := atomicE2EOps ℓ P C K decT encT) (.inl (.inl .pu32ToNat)) (.var .zero))
                (.snd (.snd (.snd (.var (.succ (.succ .zero))))))))))) :=
  rfl

theorem bhOpkResp_keok {cap w : ℕ} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γe : List (Ty (e2eSig ℓ))} {Γ : List (Ty (atomicSig ℓ Pt))}
    (r : ∀ ⦃t⦄, Var (liftCtx (Pt := Pt)
      ((FinT S.N_id).prod ((FinT S.N_recv).prod ((FinT S.N_opk).prod CryptoVerification.E2E.Costed.hdrT)) ::
        (e2eDrvStateTy S ℓ).prod (keyIndQT S) :: Γe)) t → Var Γ t)
    (nInst : ℕ) {P : Env Γ → Prop}
    (hK : Fits w nInst) (hNid : S.N_id ≤ 2 ^ 32) (hNrecv : S.N_recv ≤ 2 ^ 32)
    (hNopk : S.N_opk ≤ 2 ^ 32) :
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (Expr.renameM r (liftE2EExpr (Pt := Pt)
        (.not (bhOpkRespPromotedE (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
          (decT := MP.sp.decT) (encT := MP.sp.encT) nInst
          (drvInstMeta (.fst (.var (.succ .zero))))
          (.fst (.var .zero)) (.fst (.snd (.var .zero))) (.fst (.snd (.snd (.var .zero))))))))
      (fun _ _ => True) (73600 * nInst + 4800) := by
  rw [opk_accept_shape r nInst]
  refine KEOK.pure _ (by simp [ExprOps, IsPureE2EOp]) (fun ρ hp _ => ?_) (fun _ _ _ => trivial)
    (fun ρ hp _ => ?_)
  · show exprFitsW w (aEnc ℓ Pt) (Expr.not (Expr.letE (O := atomicPureOps ℓ Pt)
          (.pair (.fst (.snd (.snd (.snd (.snd (.fst (.var (r (.succ .zero)))))))))
            (.pair (.fst (.var (r .zero)))
              (.pair (.fst (.snd (.var (r .zero))))
                (.op (O := atomicPureOps ℓ Pt) (ReductionDsl.AtomicPureOp.finVal S.N_opk)
                  (.fst (.snd (.snd (.var (r .zero)))))))))
          (.anyB nInst (.fst (.var .zero))
            (.and
              (.and
                (.caseOpt (.fst (.snd (.snd (.var .zero)))) (.bool false)
                  (.op (O := atomicPureOps ℓ Pt) (ReductionDsl.AtomicPureOp.finEq S.N_id)
                    (.pair (.var .zero) (.fst (.snd (.var (.succ (.succ .zero))))))))
                (.caseOpt (.fst (.snd (.snd (.snd (.var .zero))))) (.bool false)
                  (.op (O := atomicPureOps ℓ Pt) (ReductionDsl.AtomicPureOp.finEq S.N_recv)
                    (.pair (.var .zero) (.fst (.snd (.snd (.var (.succ (.succ .zero))))))))))
              (.caseOpt (.snd (.snd (.snd (.snd (.var .zero))))) (.bool false)
                (.eqN
                  (.op (O := atomicPureOps ℓ Pt) ReductionDsl.AtomicPureOp.pu32ToNat (.var .zero))
                  (.snd (.snd (.snd (.var (.succ (.succ .zero)))))))))))) ρ
    have hFinValFit : ∀ a : Fin S.N_opk, Fits w a.val := fun a =>
      Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le a.isLt (hNopk.trans (by norm_num)))
        (Nat.pow_le_pow_right (by norm_num) hWin.1)
    have hU32Fit : ∀ a : UInt32, Fits w a.toNat := fun a =>
      Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le a.toNat_lt (by norm_num))
        (Nat.pow_le_pow_right (by norm_num) hWin.1)
    refine ⟨⟨trivial, trivial, trivial, trivial, hFinValFit _, finVal_fits_gen hNopk hWin _⟩,
      hK, trivial, fun x _ => ⟨⟨⟨trivial, ?_⟩, trivial, ?_⟩, trivial, ?_⟩⟩
    · split
      · trivial
      · exact ⟨⟨trivial, trivial⟩, trivial, finEq_fits_gen hNid hWin _⟩
    · split
      · trivial
      · exact ⟨⟨trivial, trivial⟩, trivial, finEq_fits_gen hNrecv hWin _⟩
    · split
      · trivial
      · exact ⟨⟨trivial, hU32Fit _, pu32ToNat_fits hWin _⟩, trivial⟩
  · show exprWork (rkPureOpW ℓ Pt w) (Expr.not (Expr.letE (O := atomicPureOps ℓ Pt)
          (.pair (.fst (.snd (.snd (.snd (.snd (.fst (.var (r (.succ .zero)))))))))
            (.pair (.fst (.var (r .zero)))
              (.pair (.fst (.snd (.var (r .zero))))
                (.op (O := atomicPureOps ℓ Pt) (ReductionDsl.AtomicPureOp.finVal S.N_opk)
                  (.fst (.snd (.snd (.var (r .zero)))))))))
          (.anyB nInst (.fst (.var .zero))
            (.and
              (.and
                (.caseOpt (.fst (.snd (.snd (.var .zero)))) (.bool false)
                  (.op (O := atomicPureOps ℓ Pt) (ReductionDsl.AtomicPureOp.finEq S.N_id)
                    (.pair (.var .zero) (.fst (.snd (.var (.succ (.succ .zero))))))))
                (.caseOpt (.fst (.snd (.snd (.snd (.var .zero))))) (.bool false)
                  (.op (O := atomicPureOps ℓ Pt) (ReductionDsl.AtomicPureOp.finEq S.N_recv)
                    (.pair (.var .zero) (.fst (.snd (.snd (.var (.succ (.succ .zero))))))))))
              (.caseOpt (.snd (.snd (.snd (.snd (.var .zero))))) (.bool false)
                (.eqN
                  (.op (O := atomicPureOps ℓ Pt) ReductionDsl.AtomicPureOp.pu32ToNat (.var .zero))
                  (.snd (.snd (.snd (.var (.succ (.succ .zero)))))))))))) ρ ≤ 73600 * nInst + 4800
    simp only [exprWork, Nat.zero_add, Nat.add_zero]
    rw [finVal_work_gen hNopk]
    have hA : ∀ (o : Option (Fin S.N_id)) (y : Fin S.N_id),
        Option.elim o 0 (fun v => rkPureOpW ℓ Pt w (ReductionDsl.AtomicPureOp.finEq S.N_id) (v, y))
          ≤ 9600 := fun o y => by cases o <;> simp [finEq_work_gen hNid]
    have hB : ∀ (o : Option (Fin S.N_recv)) (y : Fin S.N_recv),
        Option.elim o 0 (fun v => rkPureOpW ℓ Pt w (ReductionDsl.AtomicPureOp.finEq S.N_recv) (v, y))
          ≤ 9600 := fun o y => by cases o <;> simp [finEq_work_gen hNrecv]
    have hC : ∀ (o : Option UInt32),
        Option.elim o 0 (fun v => rkPureOpW ℓ Pt w ReductionDsl.AtomicPureOp.pu32ToNat v)
          ≤ 54400 := fun o => by cases o <;> simp [pu32ToNat_work]
    refine (Nat.add_le_add_left (loopX_le_mul_mem nInst 73600 _ (fun x _ => by
      simp only [Expr.eval, Env.get, Nat.add_assoc]
      exact Nat.add_le_add (hA x.2.2.1 (ρ.get (r .zero)).1)
        (Nat.add_le_add (hB x.2.2.2.1 (ρ.get (r .zero)).2.1) (hC x.2.2.2.2)))) _).trans (by omega)

end S_CorruptArmKEOK

section S_KiHP

open _root_.ReductionDsl (hdrT keyIndQT)

/-! ## 1. Principal keys from `KindReach` -/

/-! ## 2. Header / bundle keys from the native query encode length -/

theorem acceptOPK_ikAPk_le {S : Setup} {N : ℕ} {k j o} {hdr : HandshakeHdr}
    (hN : (BitCodec.encode (KeyIndQuery.acceptOPK (S := S) k j o hdr)).length ≤ N) :
    hdr.ikAPk.length ≤ N := by
  have h' : (BitCodec.encode (6 : ℕ) ++ BitCodec.encode k ++ BitCodec.encode j ++
      BitCodec.encode o ++ (BitCodec.encode hdr.ikAPk ++ BitCodec.encode hdr.ekAPk ++
        BitCodec.encode hdr.spkId ++ BitCodec.encode hdr.opkId? ++ BitCodec.encode hdr.pqspkId ++
        BitCodec.encode hdr.kemCt)).length ≤ N := hN
  simp only [List.length_append, bytes_encode_length hdr.ikAPk] at h'
  omega

theorem acceptNoOPK_ikAPk_le {S : Setup} {N : ℕ} {k j l} {hdr : HandshakeHdr}
    (hN : (BitCodec.encode (KeyIndQuery.acceptNoOPK (S := S) k j l hdr)).length ≤ N) :
    hdr.ikAPk.length ≤ N := by
  have h' : (BitCodec.encode (7 : ℕ) ++ BitCodec.encode k ++ BitCodec.encode j ++
      BitCodec.encode l ++ (BitCodec.encode hdr.ikAPk ++ BitCodec.encode hdr.ekAPk ++
        BitCodec.encode hdr.spkId ++ BitCodec.encode hdr.opkId? ++ BitCodec.encode hdr.pqspkId ++
        BitCodec.encode hdr.kemCt)).length ≤ N := hN
  simp only [List.length_append, bytes_encode_length hdr.ikAPk] at h'
  omega

/-! ## 3. Raw atomic query values -/

/-- Accept arm: the raw header `h` carried by an `acceptOPK` / `acceptNoOPK` raw query `x` has
`ik_A` byte length `≤ N` when the decoded query encodes in `≤ N` bits. -/
theorem acceptHdr_ik_le_raw {ℓ : ℕ} {Pt : Type} {S : Setup} {N : ℕ}
    (x : (keyIndQT (ℓ := ℓ) (Pt := Pt) S).denote) (h : (hdrT (ℓ := ℓ) (Pt := Pt)).denote)
    (hx : (∃ k j o, x = .inr (.inr (.inr (.inr (.inr (.inr (.inl (k, (j, (o, h)))))))))) ∨
      (∃ k j l, x = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (k, (j, (l, h))))))))))))
    (hN : (BitCodec.encode (keyIndQdec x)).length ≤ N) :
    List.length (α := UInt8) h.1 ≤ N := by
  rcases hx with ⟨k, j, o, rfl⟩ | ⟨k, j, l, rfl⟩
  · exact acceptOPK_ikAPk_le hN
  · exact acceptNoOPK_ikAPk_le hN

end S_KiHP

section S_KiHPSharp

open _root_.ReductionDsl (hdrT keyIndQT)

/-! ## 1. Decoded query constructors -/

theorem initiateOPK_ikB_le' {S : Setup} {N : ℕ} {u i} {bnd : PreKeyBundleInput}
    (hN : (BitCodec.encode (KeyIndQuery.initiateOPK (S := S) u i bnd)).length ≤ N) :
    9 * bnd.ikB.length + 1 ≤ N := by
  have h' : (BitCodec.encode (4 : ℕ) ++ BitCodec.encode u ++ BitCodec.encode i ++
      (BitCodec.encode bnd.ikB ++ BitCodec.encode bnd.spkId ++ BitCodec.encode bnd.spkB ++
        BitCodec.encode bnd.spkSig ++ BitCodec.encode bnd.opkB? ++ BitCodec.encode bnd.pqspkId ++
        BitCodec.encode bnd.pqspkB ++ BitCodec.encode bnd.pqspkSig)).length ≤ N := hN
  simp only [List.length_append, bytes_encode_length bnd.ikB] at h'
  omega

theorem initiateNoOPK_ikB_le' {S : Setup} {N : ℕ} {u i} {bnd : PreKeyBundleInput}
    (hN : (BitCodec.encode (KeyIndQuery.initiateNoOPK (S := S) u i bnd)).length ≤ N) :
    9 * bnd.ikB.length + 1 ≤ N := by
  have h' : (BitCodec.encode (5 : ℕ) ++ BitCodec.encode u ++ BitCodec.encode i ++
      (BitCodec.encode bnd.ikB ++ BitCodec.encode bnd.spkId ++ BitCodec.encode bnd.spkB ++
        BitCodec.encode bnd.spkSig ++ BitCodec.encode bnd.opkB? ++ BitCodec.encode bnd.pqspkId ++
        BitCodec.encode bnd.pqspkB ++ BitCodec.encode bnd.pqspkSig)).length ≤ N := hN
  simp only [List.length_append, bytes_encode_length bnd.ikB] at h'
  omega

/-! ## 2. Raw atomic query values -/

/-- Initiate arms, sharp: the raw bundle `bnd` carried by an `initiateOPK` / `initiateNoOPK` raw
query `x` has `9 * |ik_B| + 1 ≤ N` when the decoded query encodes in `≤ N` bits. -/
theorem initiateBnd_ik_le_raw' {ℓ : ℕ} {Pt : Type} {S : Setup} {N : ℕ}
    (x : (keyIndQT (ℓ := ℓ) (Pt := Pt) S).denote) (bnd : (bundleT (ℓ := ℓ) (Pt := Pt)).denote)
    (hx : (∃ u i, x = .inr (.inr (.inr (.inr (.inl (u, (i, bnd))))))) ∨
      (∃ u i, x = .inr (.inr (.inr (.inr (.inr (.inl (u, (i, bnd)))))))))
    (hN : (BitCodec.encode (keyIndQdec x)).length ≤ N) :
    9 * List.length (α := UInt8) bnd.1 + 1 ≤ N := by
  rcases hx with ⟨u, i, rfl⟩ | ⟨u, i, rfl⟩
  · exact initiateOPK_ikB_le' hN
  · exact initiateNoOPK_ikB_le' hN

end S_KiHPSharp

/-! ### KiQueryOkKEOKDec -/

macro "kle" : tactic => `(tactic| ((try simp only [Nat.mul_add, Nat.add_mul]); omega))

macro "kstruct'" : tactic => `(tactic| (refine KEOK.struct _ ?_ ?_ <;>
  first | rfl | (intros; rfl) | (intros; trivial) | simp only [isStruct, Bool.and_self, *]))

/-- Initiate-arm side condition on a raw `kqAsInitiateOPK?` hit. -/
private theorem ini_len {S : Setup} {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : CryptoGames.LibsignalSession.Crypto} {K : CryptoVerification.LibsignalSpqrV1.MlKem}
    {decT : CryptoGames.LibsignalSession.PublicKey → Option Pt}
    {encT : Pt → CryptoGames.LibsignalSession.PublicKey}
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))} {a0 : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)} {N Nb : ℕ}
    (ρ : Env (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftCtx (Pt := Pt) Γ))
    (q : (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftTy (Pt := Pt)
      (a0.prod (CryptoVerification.E2E.Costed.keyIndQT S))).denote) {u : _}
    (hs : some u = (liftE2EExpr (Pt := Pt) (kqAsInitiateOPK? (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      (Expr.var (Γ := a0.prod (CryptoVerification.E2E.Costed.keyIndQT S) :: Γ) Var.zero).snd)).eval (Env.cons q ρ))
    (hk : (BitCodec.encode (_root_.ReductionDsl.keyIndQdec (ℓ := ℓ) (Pt := Pt) q.2)).length ≤ N)
    (hNb : N ≤ 9 * Nb + 1) :
    List.length (α := UInt8) u.2.2.1 ≤ Nb := by
  rcases q with ⟨s, y⟩
  rcases y with _ | _ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨a, i, bnd⟩ | ⟨a, i, bnd⟩ | ⟨a, j, o, hd⟩ | ⟨a, j, o, hd⟩ | _ | _ | ⟨⟩ | _ | _ | _ | ⟨_, _⟩
  all_goals first
    | exact absurd (hs.trans (show _ = none from rfl)) (Option.some_ne_none _)
    | (obtain rfl := Option.some.inj (hs.trans (show _ = some (a, (i, bnd)) from rfl))
       have h9 := initiateBnd_ik_le_raw' _ _ (Or.inl ⟨_, _, rfl⟩) hk
       dsimp only
       omega)

/-- Initiate-arm side condition on a raw `kqAsInitiateNoOPK?` hit. -/
private theorem ini2_len {S : Setup} {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : CryptoGames.LibsignalSession.Crypto} {K : CryptoVerification.LibsignalSpqrV1.MlKem}
    {decT : CryptoGames.LibsignalSession.PublicKey → Option Pt}
    {encT : Pt → CryptoGames.LibsignalSession.PublicKey}
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))} {a0 : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)} {N Nb : ℕ}
    (ρ : Env (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftCtx (Pt := Pt) Γ))
    (q : (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftTy (Pt := Pt)
      (a0.prod (CryptoVerification.E2E.Costed.keyIndQT S))).denote) {u : _}
    (hs : some u = (liftE2EExpr (Pt := Pt) (kqAsInitiateNoOPK? (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      (Expr.var (Γ := a0.prod (CryptoVerification.E2E.Costed.keyIndQT S) :: Γ) Var.zero).snd)).eval (Env.cons q ρ))
    (hk : (BitCodec.encode (_root_.ReductionDsl.keyIndQdec (ℓ := ℓ) (Pt := Pt) q.2)).length ≤ N)
    (hNb : N ≤ 9 * Nb + 1) :
    List.length (α := UInt8) u.2.2.1 ≤ Nb := by
  rcases q with ⟨s, y⟩
  rcases y with _ | _ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨a, i, bnd⟩ | ⟨a, i, bnd⟩ | ⟨a, j, o, hd⟩ | ⟨a, j, o, hd⟩ | _ | _ | ⟨⟩ | _ | _ | _ | ⟨_, _⟩
  all_goals first
    | exact absurd (hs.trans (show _ = none from rfl)) (Option.some_ne_none _)
    | (obtain rfl := Option.some.inj (hs.trans (show _ = some (a, (i, bnd)) from rfl))
       have h9 := initiateBnd_ik_le_raw' _ _ (Or.inr ⟨_, _, rfl⟩) hk
       dsimp only
       omega)

/-- Accept-arm side condition on a raw `kqAcceptHdr?` hit. -/
private theorem acc_len {S : Setup} {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : CryptoGames.LibsignalSession.Crypto} {K : CryptoVerification.LibsignalSpqrV1.MlKem}
    {decT : CryptoGames.LibsignalSession.PublicKey → Option Pt}
    {encT : Pt → CryptoGames.LibsignalSession.PublicKey}
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))} {a0 : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)} {N : ℕ}
    (ρ : Env (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftCtx (Pt := Pt) Γ))
    (q : (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftTy (Pt := Pt)
      (a0.prod (CryptoVerification.E2E.Costed.keyIndQT S))).denote) {u : _}
    (hs : some u = (liftE2EExpr (Pt := Pt) (kqAcceptHdr? (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      (Expr.var (Γ := a0.prod (CryptoVerification.E2E.Costed.keyIndQT S) :: Γ) Var.zero).snd)).eval (Env.cons q ρ))
    (hk : (BitCodec.encode (_root_.ReductionDsl.keyIndQdec (ℓ := ℓ) (Pt := Pt) q.2)).length ≤ N) :
    List.length (α := UInt8) u.1 ≤ N := by
  rcases q with ⟨s, y⟩
  rcases y with _ | _ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨a, i, bnd⟩ | ⟨a, i, bnd⟩ | ⟨a, j, o, hd⟩ | ⟨a, j, o, hd⟩ | _ | _ | ⟨⟩ | _ | _ | _ | ⟨_, _⟩
  · exact absurd (hs.trans (show _ = none from rfl)) (Option.some_ne_none _)
  · exact absurd (hs.trans (show _ = none from rfl)) (Option.some_ne_none _)
  · exact absurd (hs.trans (show _ = none from rfl)) (Option.some_ne_none _)
  · exact absurd (hs.trans (show _ = none from rfl)) (Option.some_ne_none _)
  · exact absurd (hs.trans (show _ = none from rfl)) (Option.some_ne_none _)
  · exact absurd (hs.trans (show _ = none from rfl)) (Option.some_ne_none _)
  · obtain rfl := Option.some.inj (hs.trans (show _ = some hd from rfl))
    exact acceptHdr_ik_le_raw _ _ (Or.inl ⟨_, _, _, rfl⟩) hk
  · obtain rfl := Option.some.inj (hs.trans (show _ = some hd from rfl))
    exact acceptHdr_ik_le_raw _ _ (Or.inr ⟨_, _, _, rfl⟩) hk
  all_goals exact absurd (hs.trans (show _ = none from rfl)) (Option.some_ne_none _)

private theorem KEOK.by_cases {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P R : Env Γ → Prop}
    {e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t}
    {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (ht : KEOK S ℓ w cap MP hWin qc Q_dom (fun ρ => P ρ ∧ R ρ) e Q B)
    (hf : KEOK S ℓ w cap MP hWin qc Q_dom (fun ρ => P ρ ∧ ¬ R ρ) e Q B) :
    KEOK S ℓ w cap MP hWin qc Q_dom P e Q B :=
  ⟨⟨fun ρ hp hρ => Classical.byCases (fun hr => ht.sok.fits ρ ⟨hp, hr⟩ hρ) (fun hr => hf.sok.fits ρ ⟨hp, hr⟩ hρ),
    fun ρ hp hρ y hy => Classical.byCases (fun hr => ht.sok.post ρ ⟨hp, hr⟩ hρ y hy) (fun hr => hf.sok.post ρ ⟨hp, hr⟩ hρ y hy),
    fun ρ hp hρ => Classical.byCases (fun hr => ht.sok.dyn ρ ⟨hp, hr⟩ hρ) (fun hr => hf.sok.dyn ρ ⟨hp, hr⟩ hρ)⟩,
   fun ρ hp hρ => Classical.byCases (fun hr => ht.qfit ρ ⟨hp, hr⟩ hρ) (fun hr => hf.qfit ρ ⟨hp, hr⟩ hρ)⟩

private theorem val_of_acceptOPK {S : Setup} {ℓ : ℕ} {Pt : Type}
    (x : (_root_.ReductionDsl.keyIndQT (ℓ := ℓ) (Pt := Pt) S).denote) {u j o hdr}
    (h : _root_.ReductionDsl.keyIndQdec (ℓ := ℓ) (Pt := Pt) x = .acceptOPK u j o hdr) :
    x = .inr (.inr (.inr (.inr (.inr (.inr (.inl (u, (j, (o, _root_.ReductionDsl.hdrV hdr))))))))) := by
  rcases x with _ | _ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, hd⟩ | ⟨_, _, _, _⟩ |
    _ | _ | ⟨⟩ | _ | _ | _ | ⟨_, _⟩
  all_goals first
    | (simp only [_root_.ReductionDsl.keyIndQdec, SignalPqxdh.KeyIndQuery.acceptOPK.injEq] at h
       rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl)
    | (simp [_root_.ReductionDsl.keyIndQdec] at h)

private theorem acceptOPK_of_some {S : Setup} {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : CryptoGames.LibsignalSession.Crypto} {K : CryptoVerification.LibsignalSpqrV1.MlKem}
    {decT : CryptoGames.LibsignalSession.PublicKey → Option Pt}
    {encT : Pt → CryptoGames.LibsignalSession.PublicKey}
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))} {a0 : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)}
    (ρ : Env (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftCtx (Pt := Pt) Γ))
    (q : (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftTy (Pt := Pt)
      (a0.prod (CryptoVerification.E2E.Costed.keyIndQT S))).denote) {u : _}
    (hs : some u = (liftE2EExpr (Pt := Pt) (kqAsAcceptOPK? (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      (Expr.var (Γ := a0.prod (CryptoVerification.E2E.Costed.keyIndQT S) :: Γ) Var.zero).snd)).eval (Env.cons q ρ)) :
    ∃ a j o hdr, _root_.ReductionDsl.keyIndQdec (ℓ := ℓ) (Pt := Pt) q.2 = .acceptOPK a j o hdr := by
  rcases q with ⟨s, y⟩
  rcases y with _ | _ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨a, j, o, hd⟩ | ⟨_, _, _, _⟩ |
    _ | _ | ⟨⟩ | _ | _ | _ | ⟨_, _⟩
  all_goals first
    | exact absurd (hs.trans (show _ = none from rfl)) (Option.some_ne_none _)
    | exact ⟨a, j, o, _root_.ReductionDsl.hdrOfV hd, rfl⟩

set_option maxHeartbeats 800000 in
/-- **`kiQueryOk` KEOK, general query, decoupled byte bound `Nb` for the `ik_B` `.pow8` query.** -/
theorem kiQueryOk_kindOK_dec {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [Zero Pt] {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    (b : QueryBudget) (qStart : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (σE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (drvTy S ℓ Pt))
    (kqE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (_root_.ReductionDsl.keyIndQT (ℓ := ℓ) (Pt := Pt) S))
    (hσ : isStruct σE = true) (hk : isStruct kqE = true)
    {P : Env Γ → Prop} (Lk Bk N Nb Bb : ℕ) (hNb : N ≤ 9 * Nb + 1) (hNbN : Nb ≤ N)
    (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30) (hK : Fits w b.q_total)
    (hKi : Fits w (min qStart (min b.q_total S.N_send_tot))) (hNid : S.N_id ≤ 2 ^ 32)
    (hNrecv : S.N_recv ≤ 2 ^ 32) (hNopk : S.N_opk ≤ 2 ^ 32)
    (hFop : Fits w (16 * w * ((2 ^ 14 + 31) / 32 + (N + 31) / 32 + 5)))
    (hqryB : ∀ x : List UInt8, x.length ≤ Nb →
      qc.XQ (.inl (.inl ⟨_, pow8_isSome (S := S) MP⟩)) x + 6 ≤ Bb ∧
        Q_dom (.inl (.inl ⟨_, pow8_isSome (S := S) MP⟩)) x)
    (hqryK : ∀ x : List UInt8, x.length ≤ Lk →
      qc.XQ (.inl (.inl ⟨_, pow8_isSome (S := S) MP⟩)) x + 6 ≤ Bk ∧
        Q_dom (.inl (.inl ⟨_, pow8_isSome (S := S) MP⟩)) x)
    (hPk : ∀ ρ, P ρ → ∀ x ∈ (σE.eval ρ).1.1,
      List.length (α := UInt8) x.2 ≤ 2 ^ 14 ∧ List.length (α := UInt8) x.2 ≤ Lk)
    (hPq : ∀ ρ, P ρ → (BitCodec.encode
      (_root_.ReductionDsl.keyIndQdec (ℓ := ℓ) (Pt := Pt) (kqE.eval ρ))).length ≤ N) :
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (kiQueryOkClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) b qStart σE kqE)
      (fun _ _ => True)
      (b.q_total * (Bk + 900000) + (Bb + 840000) +
        9600 * min qStart (min b.q_total S.N_send_tot)) := by
  have hFopB : Fits w (16 * w * ((2 ^ 14 + 31) / 32 + (Nb + 31) / 32 + 5)) :=
    fits_mono hFop (Nat.mul_le_mul_left _
      (Nat.add_le_add_right (Nat.add_le_add_left (Nat.div_le_div_right (by omega)) _) _))
  refine KEOK.by_cases
    (R := fun ρ => ∃ a j o hdr, _root_.ReductionDsl.keyIndQdec (ℓ := ℓ) (Pt := Pt) (kqE.eval ρ) =
      .acceptOPK a j o hdr) ?hAcc ?hNotAcc
  case hAcc =>
    have hmin_le : min qStart (min b.q_total S.N_send_tot) ≤ b.q_total :=
      le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)
    refine KEOK.mono (KEOK.letEq (Ba := 0)
      (Bb := 0 + (30000 * b.q_total + (73600 * min qStart (min b.q_total S.N_send_tot) + 4800)))
      ?argA ?bodyA) (by
        have h1 : 900000 * b.q_total ≤ b.q_total * (Bk + 900000) := by
          rw [Nat.mul_add, Nat.mul_comm 900000 b.q_total]; exact Nat.le_add_left _ _
        omega)
    case argA => kstruct'
    refine KEOK.letEq (S := S) (Pt := Pt) (hWin := hWin) (Ba := 0)
      (Bb := 30000 * b.q_total + (73600 * min qStart (min b.q_total S.N_send_tot) + 4800))
      ?arg2A ?body2A
    case arg2A => kstruct'
    refine KEOK.and (S := S) (Pt := Pt) (hWin := hWin)
      (Ba := 30000 * b.q_total)
      (Bb := 73600 * min qStart (min b.q_total S.N_send_tot) + 4800)
      (Qa := fun _ _ => True) (Qb := fun _ _ => True) ?LA ?RA (fun _ _ _ _ _ _ => trivial)
    case LA =>
      refine KEOK.mono (KEOK.letEq (S := S) (Pt := Pt) (hWin := hWin) (Ba := 0)
        (Bb := 0 + 30000 * b.q_total) ?arg3A ?body3A) (by kle)
      case arg3A => kstruct'
      refine KEOK.mono (KEOK.iteEq (S := S) (Pt := Pt) (hWin := hWin) (Bc := 0)
        (Bbody := 30000 * b.q_total) rfl ?gA ?tA ?fA) (by kle)
      case gA => kstruct'
      case tA => exact KEOK.mono (by kstruct') (Nat.zero_le _)
      refine KEOK.mono (KEOK.caseOptEq (S := S) (Pt := Pt) (hWin := hWin) (Be := 0)
        (Bbody := 30000 * b.q_total) ?e1A ?n1A ?s1A) (by kle)
      case e1A => kstruct'
      case s1A =>
        refine KEOK.vacuous _ _ _ (fun ρ' h => ?_)
        rcases ρ' with _ | ⟨u, _ | ⟨dq, _ | ⟨p, _ | ⟨x, ρ⟩⟩⟩⟩
        simp only [Computational.Proofs.WordRAM.Session.Fig8LiftSOK.envHd_cons,
          Computational.Proofs.WordRAM.Session.Fig8LiftSOK.envTl_cons] at h
        obtain ⟨⟨⟨⟨⟨⟨_, a, j, o, hdr, hacc⟩, h1⟩, h2⟩, h3⟩, -⟩, hs⟩ := h
        subst h3; subst h2; subst h1
        have hx := val_of_acceptOPK _ hacc
        simp only [kqAsInitiateOPK?, kqR4, kqR3, kqR2, kqR1, optSumLeft?, optSumRight?, sumRight?,
          liftE2EExpr, Expr.renameM, Expr.eval, hx] at hs
        exact absurd hs (Option.some_ne_none _)
      refine KEOK.mono (KEOK.caseOptEq (S := S) (Pt := Pt) (hWin := hWin) (Be := 0)
        (Bbody := 30000 * b.q_total) ?e2A ?n2A ?s2A) (by kle)
      case e2A => kstruct'
      case s2A =>
        refine KEOK.vacuous _ _ _ (fun ρ' h => ?_)
        rcases ρ' with _ | ⟨u, _ | ⟨dq, _ | ⟨p, _ | ⟨x, ρ⟩⟩⟩⟩
        simp only [Computational.Proofs.WordRAM.Session.Fig8LiftSOK.envHd_cons,
          Computational.Proofs.WordRAM.Session.Fig8LiftSOK.envTl_cons] at h
        obtain ⟨⟨⟨⟨⟨⟨⟨_, a, j, o, hdr, hacc⟩, h1⟩, h2⟩, h3⟩, -⟩, -⟩, hs⟩ := h
        subst h3; subst h2; subst h1
        have hx := val_of_acceptOPK _ hacc
        simp only [kqAsInitiateNoOPK?, kqR5, kqR4, kqR3, kqR2, kqR1, optSumLeft?, optSumRight?,
          sumRight?, liftE2EExpr, Expr.renameM, Expr.eval, hx] at hs
        exact absurd hs (Option.some_ne_none _)
      refine KEOK.mono (KEOK.caseOptEq (S := S) (Pt := Pt) (hWin := hWin) (Be := 0)
        (Bbody := 30000 * b.q_total) ?e3A ?n3A ?s3A) (by kle)
      case e3A => kstruct'
      case n3A => exact KEOK.mono (by kstruct') (Nat.zero_le _)
      case s3A =>
        try simp only [Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v_def,
          Computational.Proofs.E2E.Dsl.PqxdhSimTypes.ext_step_wk,
          Computational.Proofs.E2E.Dsl.PqxdhSimTypes.ext_refl_wk]
        refine bhDrvAcceptIkOkE_keok (Γe := [(Computational.Proofs.E2E.Dsl.M3Interfaces.e2eDrvStateTy S ℓ).prod (CryptoVerification.E2E.Costed.keyIndQT S), (Computational.Proofs.E2E.Dsl.M3Interfaces.e2eDrvStateTy S ℓ).prod (CryptoVerification.E2E.Costed.keyIndQT S)]) _ b.q_total N hK hFop ?hP3a
        case hP3a =>
          intro ρ' h
          rcases ρ' with _ | ⟨u, _ | ⟨dq, _ | ⟨p, _ | ⟨x, ρ⟩⟩⟩⟩
          simp only [Computational.Proofs.WordRAM.Session.Fig8LiftSOK.envHd_cons,
            Computational.Proofs.WordRAM.Session.Fig8LiftSOK.envTl_cons] at h
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨hP, _⟩, h1⟩, h2⟩, h3⟩, -⟩, -⟩, -⟩, hs⟩ := h
          have hq : dq.2 = kqE.eval ρ := by subst h3 h2 h1; rfl
          have hσ1 : dq.1.1 = (σE.eval ρ).1.1 := by subst h3 h2 h1; rfl
          refine ⟨?_, ?_⟩
          · show ∀ y ∈ dq.1.1, _
            rw [hσ1]; exact fun y hy => (hPk _ hP y hy).1
          · show List.length (α := UInt8) u.1 ≤ N
            refine acc_len (Γ := [(Computational.Proofs.E2E.Dsl.M3Interfaces.e2eDrvStateTy S ℓ).prod (CryptoVerification.E2E.Costed.keyIndQT S), (Computational.Proofs.E2E.Dsl.M3Interfaces.e2eDrvStateTy S ℓ).prod (CryptoVerification.E2E.Costed.keyIndQT S)]) (Env.cons p (Env.cons x Env.nil)) dq (hs.trans (Expr.renameM_eval _ ?_))
              (hq ▸ hPq _ hP)
            intro _ v
            cases v with
            | zero => rfl
            | succ v => cases v with
              | zero => rfl
              | succ v => cases v with
                | zero => rfl
                | succ v => exact nomatch v
    case RA =>
      refine KEOK.mono (KEOK.caseOptEq (S := S) (Pt := Pt) (hWin := hWin) (Be := 0)
        (Bbody := 73600 * min qStart (min b.q_total S.N_send_tot) + 4800) ?e4A ?n4A ?s4A) (by kle)
      case e4A => kstruct'
      case s4A =>
        refine KEOK.vacuous _ _ _ (fun ρ' h => ?_)
        rcases ρ' with _ | ⟨u, _ | ⟨p, _ | ⟨x, ρ⟩⟩⟩
        simp only [Computational.Proofs.WordRAM.Session.Fig8LiftSOK.envHd_cons,
          Computational.Proofs.WordRAM.Session.Fig8LiftSOK.envTl_cons] at h
        obtain ⟨⟨⟨⟨_, a, j, o, hdr, hacc⟩, h1⟩, h2⟩, hs⟩ := h
        subst h2; subst h1
        have hx := val_of_acceptOPK _ hacc
        simp only [kqAsCorruptIK?, kqR1, optSumLeft?, sumRight?, liftE2EExpr, Expr.renameM,
          Expr.eval, hx] at hs
        exact absurd hs (Option.some_ne_none _)
      case n4A =>
        refine KEOK.mono (KEOK.caseOptEq (S := S) (Pt := Pt) (hWin := hWin) (Be := 0)
          (Bbody := 73600 * min qStart (min b.q_total S.N_send_tot) + 4800) ?e5A ?n5A ?s5A) (by kle)
        case e5A => kstruct'
        case n5A => exact KEOK.mono (by kstruct') (Nat.zero_le _)
        case s5A =>
          try simp only [Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v_def,
            Computational.Proofs.E2E.Dsl.PqxdhSimTypes.ext_step_wk,
            Computational.Proofs.E2E.Dsl.PqxdhSimTypes.ext_refl_wk]
          exact bhOpkResp_keok (Γe := [(Computational.Proofs.E2E.Dsl.M3Interfaces.e2eDrvStateTy S ℓ).prod (CryptoVerification.E2E.Costed.keyIndQT S)]) _ _ hKi hNid hNrecv hNopk
  case hNotAcc =>
    refine KEOK.mono (KEOK.letEq (Ba := 0) (Bb := 0 + ((b.q_total * (Bk + 900000) + (Bb + 840000)) + 9600 * min qStart (min b.q_total S.N_send_tot))) ?arg ?body)
      (by kle)
    case arg => kstruct'
    refine KEOK.letEq (S := S) (Pt := Pt) (hWin := hWin) (Ba := 0)
      (Bb := (b.q_total * (Bk + 900000) + (Bb + 840000)) + 9600 * min qStart (min b.q_total S.N_send_tot)) ?arg2 ?body2
    case arg2 => kstruct'
    refine KEOK.and (S := S) (Pt := Pt) (hWin := hWin)
      (Ba := b.q_total * (Bk + 900000) + (Bb + 840000))
      (Bb := 9600 * min qStart (min b.q_total S.N_send_tot))
      (Qa := fun _ _ => True) (Qb := fun _ _ => True) ?L ?R ?hQ
    case hQ => intros; trivial
    case L =>
      refine KEOK.mono (KEOK.letEq (S := S) (Pt := Pt) (hWin := hWin) (Ba := 0)
        (Bb := 0 + (b.q_total * (Bk + 900000) + (Bb + 840000))) ?arg3 ?body3)
        (by kle)
      case arg3 => kstruct'
      refine KEOK.mono (KEOK.iteEq (S := S) (Pt := Pt) (hWin := hWin) (Bc := 0)
        (Bbody := b.q_total * (Bk + 900000) + (Bb + 840000)) ?hq ?g ?t ?f) (by kle)
      case hq => rfl
      case g => kstruct'
      case t => exact KEOK.mono (by kstruct') (Nat.zero_le _)
      refine KEOK.mono (KEOK.caseOptEq (S := S) (Pt := Pt) (hWin := hWin) (Be := 0)
        (Bbody := b.q_total * (Bk + 900000) + (Bb + 840000)) ?e1 ?n1 ?s1) (by kle)
      case e1 => kstruct'
      case s1 =>
        refine KEOK.mono (KEOK.and (S := S) (Pt := Pt) (hWin := hWin) (Ba := 0) (Bb := b.q_total * (Bk + 900000) + (Bb + 840000))
          (Qa := fun _ _ => True) (Qb := fun _ _ => True) ?lf1 ?ar1 ?hq1) (by kle)
        case hq1 => intros; trivial
        case lf1 => kstruct'
        try simp only [Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v_def, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.ext_step_wk, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.ext_refl_wk]
        refine AutoCompHaltedKindP6Base.bhDrvInitiateIkOkE_keok (Γe := [(Computational.Proofs.E2E.Dsl.M3Interfaces.e2eDrvStateTy S ℓ).prod (CryptoVerification.E2E.Costed.keyIndQT S), (Computational.Proofs.E2E.Dsl.M3Interfaces.e2eDrvStateTy S ℓ).prod (CryptoVerification.E2E.Costed.keyIndQT S)]) _ b.q_total Lk Bk Nb Bb hℓ hcap hK
          hFopB hqryB hqryK ?hP1
        case hP1 =>
          intro ρ' h
          rcases ρ' with _ | ⟨u, _ | ⟨dq, _ | ⟨p, _ | ⟨x, ρ⟩⟩⟩⟩
          simp only [Computational.Proofs.WordRAM.Session.Fig8LiftSOK.envHd_cons, Computational.Proofs.WordRAM.Session.Fig8LiftSOK.envTl_cons] at h
          obtain ⟨⟨⟨⟨⟨⟨hP, _⟩, h1⟩, h2⟩, h3⟩, -⟩, hs⟩ := h
          have hq : dq.2 = kqE.eval ρ := by subst h3 h2 h1; rfl
          have hσ1 : dq.1.1 = (σE.eval ρ).1.1 := by subst h3 h2 h1; rfl
          refine ⟨?_, ?_⟩
          · show ∀ y ∈ dq.1.1, _
            rw [hσ1]; exact hPk _ hP
          · show List.length (α := UInt8) u.2.2.1 ≤ Nb
            refine ini_len (Γ := [(Computational.Proofs.E2E.Dsl.M3Interfaces.e2eDrvStateTy S ℓ).prod (CryptoVerification.E2E.Costed.keyIndQT S), (Computational.Proofs.E2E.Dsl.M3Interfaces.e2eDrvStateTy S ℓ).prod (CryptoVerification.E2E.Costed.keyIndQT S)]) (Env.cons p (Env.cons x Env.nil)) dq (hs.trans (Expr.renameM_eval _ ?_))
              (hq ▸ hPq _ hP) hNb
            intro _ v
            cases v with
            | zero => rfl
            | succ v => cases v with
              | zero => rfl
              | succ v => cases v with
                | zero => rfl
                | succ v => exact nomatch v
      refine KEOK.mono (KEOK.caseOptEq (S := S) (Pt := Pt) (hWin := hWin) (Be := 0)
        (Bbody := b.q_total * (Bk + 900000) + (Bb + 840000)) ?e2 ?n2 ?s2) (by kle)
      case e2 => kstruct'
      case s2 =>
        refine KEOK.mono (KEOK.and (S := S) (Pt := Pt) (hWin := hWin) (Ba := 0) (Bb := b.q_total * (Bk + 900000) + (Bb + 840000))
          (Qa := fun _ _ => True) (Qb := fun _ _ => True) ?lf2 ?ar2 ?hq2) (by kle)
        case hq2 => intros; trivial
        case lf2 => kstruct'
        try simp only [Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v_def, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.ext_step_wk, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.ext_refl_wk]
        refine AutoCompHaltedKindP6Base.bhDrvInitiateIkOkE_keok (Γe := [(Computational.Proofs.E2E.Dsl.M3Interfaces.e2eDrvStateTy S ℓ).prod (CryptoVerification.E2E.Costed.keyIndQT S), (Computational.Proofs.E2E.Dsl.M3Interfaces.e2eDrvStateTy S ℓ).prod (CryptoVerification.E2E.Costed.keyIndQT S)]) _ b.q_total Lk Bk Nb Bb hℓ hcap hK
          hFopB hqryB hqryK ?hP2
        case hP2 =>
          intro ρ' h
          rcases ρ' with _ | ⟨u, _ | ⟨dq, _ | ⟨p, _ | ⟨x, ρ⟩⟩⟩⟩
          simp only [Computational.Proofs.WordRAM.Session.Fig8LiftSOK.envHd_cons, Computational.Proofs.WordRAM.Session.Fig8LiftSOK.envTl_cons] at h
          obtain ⟨⟨⟨⟨⟨⟨⟨hP, _⟩, h1⟩, h2⟩, h3⟩, -⟩, -⟩, hs⟩ := h
          have hq : dq.2 = kqE.eval ρ := by subst h3 h2 h1; rfl
          have hσ1 : dq.1.1 = (σE.eval ρ).1.1 := by subst h3 h2 h1; rfl
          refine ⟨?_, ?_⟩
          · show ∀ y ∈ dq.1.1, _
            rw [hσ1]; exact hPk _ hP
          · show List.length (α := UInt8) u.2.2.1 ≤ Nb
            refine ini2_len (Γ := [(Computational.Proofs.E2E.Dsl.M3Interfaces.e2eDrvStateTy S ℓ).prod (CryptoVerification.E2E.Costed.keyIndQT S), (Computational.Proofs.E2E.Dsl.M3Interfaces.e2eDrvStateTy S ℓ).prod (CryptoVerification.E2E.Costed.keyIndQT S)]) (Env.cons p (Env.cons x Env.nil)) dq (hs.trans (Expr.renameM_eval _ ?_))
              (hq ▸ hPq _ hP) hNb
            intro _ v
            cases v with
            | zero => rfl
            | succ v => cases v with
              | zero => rfl
              | succ v => cases v with
                | zero => rfl
                | succ v => exact nomatch v
      refine KEOK.mono (KEOK.caseOptEq (S := S) (Pt := Pt) (hWin := hWin) (Be := 0)
        (Bbody := 30000 * b.q_total) ?e3 ?n3 ?s3) (by kle)
      case e3 => kstruct'
      case n3 => exact KEOK.mono (by kstruct') (Nat.zero_le _)
      case s3 =>
        try simp only [Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v_def, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.ext_step_wk, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.ext_refl_wk]
        refine bhDrvAcceptIkOkE_keok (Γe := [(Computational.Proofs.E2E.Dsl.M3Interfaces.e2eDrvStateTy S ℓ).prod (CryptoVerification.E2E.Costed.keyIndQT S), (Computational.Proofs.E2E.Dsl.M3Interfaces.e2eDrvStateTy S ℓ).prod (CryptoVerification.E2E.Costed.keyIndQT S)]) _ b.q_total N hK hFop ?hP3
        case hP3 =>
          intro ρ' h
          rcases ρ' with _ | ⟨u, _ | ⟨dq, _ | ⟨p, _ | ⟨x, ρ⟩⟩⟩⟩
          simp only [Computational.Proofs.WordRAM.Session.Fig8LiftSOK.envHd_cons, Computational.Proofs.WordRAM.Session.Fig8LiftSOK.envTl_cons] at h
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨hP, _⟩, h1⟩, h2⟩, h3⟩, -⟩, -⟩, -⟩, hs⟩ := h
          have hq : dq.2 = kqE.eval ρ := by subst h3 h2 h1; rfl
          have hσ1 : dq.1.1 = (σE.eval ρ).1.1 := by subst h3 h2 h1; rfl
          refine ⟨?_, ?_⟩
          · show ∀ y ∈ dq.1.1, _
            rw [hσ1]; exact fun y hy => (hPk _ hP y hy).1
          · show List.length (α := UInt8) u.1 ≤ N
            refine acc_len (Γ := [(Computational.Proofs.E2E.Dsl.M3Interfaces.e2eDrvStateTy S ℓ).prod (CryptoVerification.E2E.Costed.keyIndQT S), (Computational.Proofs.E2E.Dsl.M3Interfaces.e2eDrvStateTy S ℓ).prod (CryptoVerification.E2E.Costed.keyIndQT S)]) (Env.cons p (Env.cons x Env.nil)) dq (hs.trans (Expr.renameM_eval _ ?_))
              (hq ▸ hPq _ hP)
            intro _ v
            cases v with
            | zero => rfl
            | succ v => cases v with
              | zero => rfl
              | succ v => cases v with
                | zero => rfl
                | succ v => exact nomatch v
    case R =>
      refine KEOK.mono (KEOK.caseOptEq (S := S) (Pt := Pt) (hWin := hWin) (Be := 0)
        (Bbody := 9600 * min qStart (min b.q_total S.N_send_tot)) ?e4 ?n4 ?s4) (by kle)
      case e4 => kstruct'
      case n4 =>
        refine KEOK.mono (KEOK.caseOptEq (S := S) (Pt := Pt) (hWin := hWin) (Be := 0)
          (Bbody := 0) ?e5 ?n5 ?s5) (Nat.zero_le _)
        case e5 => kstruct'
        case n5 => kstruct'
        case s5 =>
          refine KEOK.vacuous _ _ _ (fun ρ' h => ?_)
          rcases ρ' with _ | ⟨u, _ | ⟨p, _ | ⟨x, ρ⟩⟩⟩
          simp only [Computational.Proofs.WordRAM.Session.Fig8LiftSOK.envHd_cons,
            Computational.Proofs.WordRAM.Session.Fig8LiftSOK.envTl_cons] at h
          obtain ⟨⟨⟨⟨⟨_, hnot⟩, h1⟩, h2⟩, -⟩, hs⟩ := h
          have hq : p.2 = kqE.eval ρ := by subst h2 h1; rfl
          have hAcc := acceptOPK_of_some (Γ := [(Computational.Proofs.E2E.Dsl.M3Interfaces.e2eDrvStateTy S ℓ).prod (CryptoVerification.E2E.Costed.keyIndQT S)]) (Env.cons x Env.nil) p (hs.trans (Expr.renameM_eval _ ?_))
          · rw [hq] at hAcc; exact hnot hAcc
          · intro _ v
            cases v with
            | zero => rfl
            | succ v => cases v with
              | zero => rfl
              | succ v => exact nomatch v
      case s4 =>
        try simp only [Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v_def, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.ext_step_wk, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.ext_refl_wk]
        exact bhNoOpkResp_keok (Γe := [(Computational.Proofs.E2E.Dsl.M3Interfaces.e2eDrvStateTy S ℓ).prod (CryptoVerification.E2E.Costed.keyIndQT S)]) _ _ hKi hNid

section S_Pow8Tight

open _root_.ReductionDsl (FinT hdrT keyIndQT)

/-- `.pow8` domain serializer time: `16 * |prefix| + 24 * |blob| + 18 ≤ 24 * |bits| + 18`. -/
theorem pqxdhOpDomSer_pow8_time_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : Nat)
    (x : (AtomicPqxdhOp.dom ℓ Pt .pow8).denote) :
    (pqxdhOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, false] .pow8).time x ≤
      24 * ((pqxdhOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, false] .pow8).bits x).length
        + 18 := by
  simp only [pqxdhOpDomSer, prefixedFlatSer, nserPrefixed, flatSer, nserBase,
    List.length_append, navCode, List.length_cons,
    Computational.Proofs.WordRAM.Compile.MacroWord.Nav.navSteps]
  simp
  omega

/-- **Tight `.pow8` `XQ` bound on `compKindQueryCode`** (all `w > 0`, `4 ≤ w`). -/
theorem compKindQueryCode_XQ_pow8_tight (S : Setup) (ℓ w cap : ℕ) (Pt : Type)
    [BitCodec Pt] [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hw : 0 < w) (hw4 : 4 ≤ w)
    (ho : (modelRawTbl ℓ Pt (keyIndSpec S) MP (.inr (.inr (.inr (.inr .pow8))))).isSome = true)
    (x : ((compKindIface S ℓ Pt MP w hw).dom
      (.inl (.inl ⟨.inr (.inr (.inr (.inr .pow8))), ho⟩))).denote) :
    let g0 : (compKindIface S ℓ Pt MP w hw).Tag :=
      .inl (.inl ⟨.inr (.inr (.inr (.inr .pow8))), ho⟩)
    (compKindQueryCode S ℓ Pt MP w hw hw4 cap).XQ g0 x ≤
      49 * (BitCodec.encode (⟨g0, x⟩ : Σ g' : (compKindIface S ℓ Pt MP w hw).Tag,
          ((compKindIface S ℓ Pt MP w hw).dom g').denote)).length +
        wordBaseTD w (2 ^ 17) + 2 * 2 ^ 17 + 75 := by
  let Bij := compKindBij S ℓ Pt MP w hw
  let o0 : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op :=
    .inr (.inr (.inr (.inr .pow8)))
  have hnh : isNonHmacE2EOp o0 = true := rfl
  have hpow : isPow8E2EOp o0 = true := rfl
  have hb := congrArg List.length (e2eOpSer_bits MP (Inst1.e2eKeyIndTargetIfaceR S ℓ Pt w hw)
    (Inst1.e2eKeyIndWireBijR S ℓ Pt w hw) w o0 ho hnh x)
  have ht := pqxdhOpDomSer_pow8_time_le (ℓ := ℓ) (Pt := Pt) w x
  dsimp only [e2eOpSer, Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.NSerS.ofNSerI, o0] at hb
  rw [hb] at ht
  have hbeq : (e2eWireBij ℓ Pt (keyIndSpec S) MP (Inst1.e2eKeyIndTargetIfaceR S ℓ Pt w hw)
      (Inst1.e2eKeyIndWireBijR S ℓ Pt w hw)).toQ (.inl (.inl ⟨o0, ho⟩)) x =
      Bij.toQ (.inl (.inl ⟨o0, ho⟩)) x := rfl
  rw [hbeq] at ht
  simp +zeta only [compKindQueryCode, e2eOpGuardCap,
    e2eOpRawExt, e2eOpSer, Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.NSerS.ofNSerI]
  change 0 + 2 * (5 + (pqxdhOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, false] .pow8).time x
      + 5) + ((BitCodec.encode (Bij.toQ (.inl (.inl ⟨o0, ho⟩)) x)).length + 2 ^ 17) + 2 ^ 17 + 5 +
      wordBaseTD w (2 ^ 17) + 14 ≤
    49 * (BitCodec.encode (Bij.toQ (.inl (.inl ⟨o0, ho⟩)) x)).length +
      wordBaseTD w (2 ^ 17) + 2 * 2 ^ 17 + 75
  omega

/-- Tight per-query `.pow8` budget (`XQ + 6`) for byte arguments of length `≤ N`. -/
abbrev pow8B' (w N : ℕ) : ℕ := 49 * (9 * N + 15) + wordBaseTD w (2 ^ 17) + 2 * 2 ^ 17 + 81

end S_Pow8Tight

/-! ### Pow8Margin -/

/-- `wordBaseTD w 2¹⁷` is at most its `w = 18` value for every `18 ≤ w`. -/
theorem wordBaseTD_pow17_le_w18 {w : ℕ} (hw : 18 ≤ w) : wordBaseTD w (2 ^ 17) ≤ 87436 := by
  unfold wordBaseTD
  have hnot : ¬ w < 18 := by omega
  have hdiv : 2 ^ 17 / w ≤ 2 ^ 17 / 18 := Nat.div_le_div_left hw (by decide)
  simp only [hnot, ↓reduceIte, Nat.add_zero]
  have h18 : (2 : ℕ) ^ 17 / 18 = 7281 := by norm_num
  omega

/-- `pow8B' w N ≤ 441 * N + 350573` for every `18 ≤ w`. -/
theorem pow8B'_le_lin {w : ℕ} (hw : 18 ≤ w) (N : ℕ) : pow8B' w N ≤ 441 * N + 350573 := by
  have := wordBaseTD_pow17_le_w18 hw
  unfold pow8B'
  omega

/-- **Per-entry ki slice** (generic `w`): `pow8B' w 14563 + 900000 + 9600 ≤ 51000 * 151`. -/
theorem pow8B'_ki_entry {w : ℕ} (hw : 18 ≤ w) :
    pow8B' w 14563 + 900000 + 9600 ≤ 51000 * 151 := by
  have := wordBaseTD_pow17_le_w18 hw
  unfold pow8B'
  omega

/-- `nIO`-part of the joint ki fit (linear, no `q`). -/
private theorem ki_io_fit {Y d nIO Bq : ℕ} (hb : Y ≤ 441 * (d + 1) + 350573)
    (h9 : 9 * d ≤ nIO) (hBq : Bq ≤ 102 * (nIO + 1)) (hn : 276824064 ≤ nIO) :
    Y + 840000 + Bq ≤ 285 * (nIO + 1) := by
  have h49 : 441 * d ≤ 49 * nIO := by
    have := Nat.mul_le_mul_left 49 h9
    rw [← Nat.mul_assoc] at this
    exact this
  linarith

/-- `q`-part of the joint ki fit. -/
private theorem ki_q_fit {A M Q R B : ℕ} (h1 : M ≤ Q) (h2 : A + Q ≤ R) (h3 : R ≤ B) :
    A + M ≤ B := by
  linarith

/-- Scaling of the per-entry slice by `q`. -/
private theorem ki_q_scale {X : ℕ} (q : ℕ) (hX : X + 900000 + 9600 ≤ 51000 * 151) :
    q * (X + 900000) + 9600 * q ≤ 51000 * (151 * q) := by
  have h : (X + 900000 + 9600) * q ≤ (51000 * 151) * q := Nat.mul_le_mul_right q hX
  rw [Nat.add_mul, Nat.mul_assoc] at h
  rw [Nat.mul_comm q (X + 900000), Nat.mul_comm 9600 q]
  rw [Nat.mul_comm q 9600] at *
  exact h

private theorem nio_lit {nIO : ℕ} (h : 2 ^ 28 + 2 ^ 23 ≤ nIO) : 276824064 ≤ nIO := by
  have e : (2 : ℕ) ^ 28 + 2 ^ 23 = 276824064 := by norm_num
  rw [e] at h
  exact h

/-- **Joint ki fit** (generic `w`, any `L ≥ 151 * q`): with `m ≤ q`, `Bq ≤ 102 * (nIO + 1)` and
`2 ^ 28 + 2 ^ 23 ≤ nIO`,
`q * (pow8B' w 14563 + 900000) + (pow8B' w (nIO / 9 + 1) + 840000) + 9600 * m + Bq
  ≤ 51000 * L + 285 * (nIO + 1)`. -/
theorem pow8B'_ki_joint {w q m nIO Bq L : ℕ} (hw : 18 ≤ w) (hm : m ≤ q)
    (hBq : Bq ≤ 102 * (nIO + 1)) (hnIO : 2 ^ 28 + 2 ^ 23 ≤ nIO) (hL : 151 * q ≤ L) :
    q * (pow8B' w 14563 + 900000) + (pow8B' w (nIO / 9 + 1) + 840000) + 9600 * m + Bq ≤
      51000 * L + 285 * (nIO + 1) := by
  have hX := pow8B'_ki_entry hw
  have hb := pow8B'_le_lin hw (nIO / 9 + 1)
  have h2 := ki_q_scale q hX
  have h3 : 51000 * (151 * q) ≤ 51000 * L := Nat.mul_le_mul_left _ hL
  have h1 : 9600 * m ≤ 9600 * q := Nat.mul_le_mul_left _ hm
  have hY := ki_io_fit hb (Nat.mul_div_le nIO 9) hBq (nio_lit hnIO)
  have hA := ki_q_fit h1 h2 h3
  generalize q * (pow8B' w 14563 + 900000) = A at hA ⊢
  generalize pow8B' w (nIO / 9 + 1) = Y at hY ⊢
  generalize 9600 * m = M at hA ⊢
  generalize 51000 * L = B at hA ⊢
  generalize 285 * (nIO + 1) = C at hY ⊢
  calc A + (Y + 840000) + M + Bq = (A + M) + (Y + 840000 + Bq) := by ac_rfl
    _ ≤ B + C := Nat.add_le_add hA hY

/-! ### H7AsmDrNum -/

/-- **Dr-arm numeric closer** (generic prep cost). -/
theorem drArm_le_kindXS {Bprep Cprep BTr BCh BRt q h nIO : ℕ}
    (hLB : Cprep + (346 * q + 4275000) ≤ h)
    (hPrep : Bprep ≤ 51000 * Cprep + (24 * nIO + 3004800))
    (hTr : BTr ≤ 51000 * (346 * q + 4275000) + 255 * nIO)
    (hCh : BCh ≤ 51000 * (346 * q + 4275000) + 255 * nIO)
    (hRt : BRt ≤ 51000 * (346 * q + 4275000) + 255 * nIO)
    (hnIO : 2 ^ 28 + 2 ^ 23 ≤ nIO) :
    asmB 0 Bprep 0 (2 * negInitBudget17 + trackK) 0 BTr BCh BRt ≤ kindXS h nIO := by
  have e28 : (2 : ℕ) ^ 28 + 2 ^ 23 = 276824064 := by decide
  have eK : trackK = 8388608 := by unfold trackK; decide
  rw [e28] at hnIO
  have hM : 0 + max BTr (0 + max BCh BRt) ≤ 51000 * (346 * q + 4275000) + 255 * nIO := by
    simp only [Nat.zero_add]
    exact max_le hTr (max_le hCh hRt)
  have hL : 51000 * (Cprep + (346 * q + 4275000)) ≤ 51000 * h := Nat.mul_le_mul_left 51000 hLB
  unfold asmB kindXS negInitBudget17
  rw [eK]
  simp only [Nat.zero_add, Nat.add_zero, Nat.zero_le, max_eq_right]
  rw [Nat.mul_add] at hL
  omega

/-- **Closed Dr-arm closer at `haltedStepCertG_xq17`'s budget**: the `asmB` with
`Bprep := prepB b nIO` (C6B) and `BRt := recvTailBudget (dlArmBudget17 w ℓ) …` fits `kindXS h nIO`
at the actual handle cost `h`, given the Tr/Ch arm closers (HLAY's `tr/chArmBudget17_close_le`).
The joint handle LB is HC-LB's `redsHalted_kindRed_handle_cost_ge_dl_prep`, and the prep fit is
C6B's `prepOuterB_le_1000_prepCost` on the same `prepLocalSmE2EE` prefix. -/
theorem drArm_le_kindXS_xq17 {Pt : Type} (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt)
    (qep w n : ℕ) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) {BTr BCh : ℕ → ℕ → ℕ → ℕ}
    (hw : 35 ≤ w) (hℓ : ℓ ≤ 999999)
    (hTr : BTr ℓ (Finset.sup (Finset.range qStart) qs)
        (stepQepC (Finset.sup (Finset.range qStart) qs) qep) ≤
      51000 * (346 * Finset.sup (Finset.range qStart) qs + 4275000))
    (hCh : BCh ℓ (Finset.sup (Finset.range qStart) qs)
        (stepQepC (Finset.sup (Finset.range qStart) qs) qep) ≤
      51000 * (346 * Finset.sup (Finset.range qStart) qs + 4275000)) :
    asmB 0 (prepB b (sessionIOBound ℓ qep n)) 0 (2 * negInitBudget17 + trackK) 0
        (BTr ℓ (Finset.sup (Finset.range qStart) qs)
          (stepQepC (Finset.sup (Finset.range qStart) qs) qep))
        (BCh ℓ (Finset.sup (Finset.range qStart) qs)
          (stepQepC (Finset.sup (Finset.range qStart) qs) qep))
        (recvTailBudget (dlArmBudget17 w ℓ) ijArmBudget17 crArmBudget17 ℓ
          (Finset.sup (Finset.range qStart) qs)
          (stepQepC (Finset.sup (Finset.range qStart) qs) qep) (sessionIOBound ℓ qep n)) ≤
      kindXS (redsHalted (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep MP.sP.decT MP.sP.encT
        b qStart (∑ i ∈ Finset.range qStart, qs i)
        (Finset.sup (Finset.range qStart) qs)).kindRed.handle.cost (sessionIOBound ℓ qep n) := by
  have hLB := redsHalted_kindRed_handle_cost_ge_dl_prep (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep
    MP.sP.decT MP.sP.encT b qStart (∑ i ∈ Finset.range qStart, qs i)
    (Finset.sup (Finset.range qStart) qs)
  have hPO := prepOuterB_le_1000_prepCost (S := S) (ℓ := ℓ) (P := MP.P) (C := MP.sP.C)
    (K := MP.sP.K) (Pt := Pt) (decT := MP.sP.decT) (encT := MP.sP.encT) b
    (min qStart (min (Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind.onlineClampedBudget
      b).q_total S.N_send_tot))
  refine drArm_le_kindXS hLB ?_ (Nat.le_trans hTr (Nat.le_add_right _ _))
    (Nat.le_trans hCh (Nat.le_add_right _ _))
    (recvTailBudget_xq17_close_le hw hℓ) (two_pow_28_le_sessionIOBound ℓ qep n)
  unfold prepB filterB
  exact Nat.add_le_add (Nat.le_trans hPO (Nat.mul_le_mul_right _ (by norm_num)))
    (Nat.add_le_add_left (by norm_num) _)

/-! ### H7AsmNum -/

/-- **ki-arm closer**: `hKI_spec17'`'s budget plus `Bq ≤ 102 * (nIO + 1)` fits `kindXS h nIO`,
given `18 ≤ w`, `m ≤ q`, `2 ^ 28 + 2 ^ 23 ≤ nIO` and the handle lower bound `151 * q ≤ h`. -/
theorem kiArm_le_kindXS {w q m nIO Bq h : ℕ} (hw : 18 ≤ w) (hm : m ≤ q)
    (hBq : Bq ≤ 102 * (nIO + 1)) (hnIO : 2 ^ 28 + 2 ^ 23 ≤ nIO) (hL : 151 * q ≤ h) :
    (q * (pow8B' w 14563 + 900000) + (pow8B' w (nIO / 9 + 1) + 840000) + 9600 * m) + (Bq + 0) ≤
      kindXS h nIO := by
  have := pow8B'_ki_joint hw hm hBq hnIO hL
  unfold kindXS
  omega

section S_HandleKCOK

open _root_.ReductionDsl (keyIndQT)

/-! ## §1. The handle, split by arm -/

section Handle

variable {Pt : Type} (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep : ℕ) (b : QueryBudget)
  (qStart qInst : ℕ)

local notation "AC" => Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
  (e2eKeyIndTargetIface S ℓ Pt)

/-- State type `(σ, sess)` of the halted `kindRed`. -/
abbrev stTy : Ty (atomicSig ℓ Pt) := .prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))

/-- The `ki` arm (`.inl (.inl kq)` queries): `kiQueryOk` guard, `keyInd` query, mirror. -/
@[expose] def kiArmC {X : Ty (atomicSig ℓ Pt)} {Γ : List (Ty (atomicSig ℓ Pt))} :
    AC (keyIndQT (ℓ := ℓ) (Pt := Pt) S :: X :: stTy S ℓ :: Γ)
      (.prod (e2eTargetGameCodec S ℓ Pt).R (stTy S ℓ)) :=
  .ite (kiQueryOkClampedE (onlineClampedBudget b) qStart (.fst .v2) .v0)
    (.bind (.query E2EKeyIndTag.keyInd .v0)
      (.ret (.pair (.inl (.inl .v0))
        (.pair (mirrorClampedE (onlineClampedBudget b) (.fst .v3) .v1 .v0) (.snd .v3)))))
    (.ret (.pair (.inl (.inl (.inl .unit))) .v2))

/-- The start arm (`.inl (.inr sid)` queries): `prepStartSpk`, two `keyInd` queries, one
`bv256` sample, `finishStartSpkHalted`. -/
@[expose] def startArmC {X : Ty (atomicSig ℓ Pt)} {Γ : List (Ty (atomicSig ℓ Pt))} :
    AC (sidT (ℓ := ℓ) (Pt := Pt) S :: X :: stTy S ℓ :: Γ)
      (.prod (e2eTargetGameCodec S ℓ Pt).R (stTy S ℓ)) :=
  .bind
    (.bind (.ret (.pair .v2 .v0))
      (.caseOpt
        (prepStartSpkClampedE (onlineClampedBudget b) qStart (.fst (.fst .v0)) (.snd .v0))
        (.ret (.pair .none (.fst .v0)))
        (.bind
          (.query E2EKeyIndTag.keyInd (mkAtomicTestSessionE (.snd .v1)))
          (.ite (krIsDrKeyRespAtomicE .v0)
            (.bind
              (.query E2EKeyIndTag.keyInd (mkAtomicRevealSpkSkE .v1))
              (.bind
                (.sample (UniformSamplerTag.base AtomicBaseUnif.bv256) .unit)
                (finishStartSpkHaltedClampedC (onlineClampedBudget b) qStart
                  (.some (drvBitE (.fst (.fst .v4)))) (.fst .v4) (.snd .v4) .v2 .v1 .v0)))
            (.ret (.pair .none (.fst .v2)))))))
    (.ret (.pair (.inl (.inr (.fst .v0))) (.snd .v0)))

/-- The DR arm (`.inr (idx, sq)` queries): `haltedStepLocalSmGenC`. -/
@[expose] def drArmC {Γ : List (Ty (atomicSig ℓ Pt))} :
    AC (.prod .nat (atomicSmQT ℓ Pt) :: stTy S ℓ :: Γ)
      (.prod (e2eTargetGameCodec S ℓ Pt).R (stTy S ℓ)) :=
  .bind
    (haltedStepLocalSmGenC
      (haltedDrStepOps (Pt := Pt) ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) rfl (onlineClampedBudget b) qStart qInst qep .v1
      (.fst .v0) (.snd .v0))
    (.ret (.pair (.inr (.fst .v0)) (.snd .v0)))

/-- The halted `kindRed` handle, split by arm. -/
@[expose] def kindHandleE :
    AC [stTy S ℓ, (e2eTargetGameCodec S ℓ Pt).Q]
      (.prod (e2eTargetGameCodec S ℓ Pt).R (stTy S ℓ)) :=
  .caseSum .v1
    (.caseSum .v0 (kiArmC S ℓ MP b qStart) (startArmC S ℓ MP b qStart))
    (drArmC S ℓ MP qep b qStart qInst)

end Handle

/-! ## §2. Generic rules -/

section Rules

variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}

/-- Vacuous `KCOK`: an unsatisfiable precondition certifies any computation at any budget. -/
theorem KCOK.vacuous {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) Γ t)
    (Q : Env Γ → t.denote → Prop) (B : ℕ) (hP : ∀ ρ, ¬ P ρ) :
    KCOK S ℓ w cap MP hWin qc Q_dom P c Q B := by
  unfold KCOK
  exact ⟨⟨fun ρ hp _ => absurd hp (hP ρ), fun ρ hp _ _ _ => absurd hp (hP ρ),
    fun ρ hp _ => absurd hp (hP ρ)⟩, fun ρ hp _ => absurd hp (hP ρ)⟩

/-- Existential precondition: `KCOK` under each `P a` gives `KCOK` under `∃ a, P a`. -/
theorem KCOK.exists_pre {α : Type} {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : α → Env Γ → Prop}
    {c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) Γ t}
    {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (h : ∀ a, KCOK S ℓ w cap MP hWin qc Q_dom (P a) c Q B) :
    KCOK S ℓ w cap MP hWin qc Q_dom (fun ρ => ∃ a, P a ρ) c Q B :=
  ⟨⟨fun ρ hp hρ => let ⟨a, ha⟩ := hp; (h a).sok.fits ρ ha hρ,
    fun ρ hp hρ y hy => let ⟨a, ha⟩ := hp; (h a).sok.post ρ ha hρ y hy,
    fun ρ hp hρ => let ⟨a, ha⟩ := hp; (h a).sok.dyn ρ ha hρ⟩,
    fun ρ hp hρ => let ⟨a, ha⟩ := hp; (h a).qfit ρ ha hρ⟩

/-- `KCOK` rule for an interface query on a structural argument. -/
theorem KCOK.queryStruct {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (g : (e2eKeyIndTargetIface S ℓ Pt).Tag)
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      ((e2eKeyIndTargetIface S ℓ Pt).dom g))
    (hs : isStruct e = true)
    {Q : Env Γ → ((e2eKeyIndTargetIface S ℓ Pt).cod g).denote → Prop} {Bq : ℕ}
    (hq : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      qc.XQ (.inl (.inr (.inr g))) (e.eval ρ) + 6 ≤ Bq ∧
        Q_dom (.inl (.inr (.inr g))) (e.eval ρ))
    (hans : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → ∀ y,
      compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap (.inl (.inr (.inr g))) (e.eval ρ) y →
      ValFitsW w (aEnc ℓ Pt) ((compKindIface S ℓ Pt MP w (hwPos hWin)).cod
        (.inl (.inr (.inr g)))) y ∧ Q ρ y) :
    KCOK S ℓ w cap MP hWin qc Q_dom P (.query g e) Q Bq := by
  have h0 := isStruct_noOps e hs
  have hpure : ExprOps IsPureE2EOp e :=
    Computational.Proofs.WordRAM.Compile.CompCompileOpsOn.ExprOps.mono
      (fun _ hf => hf.elim) e h0
  unfold KCOK
  rw [lowerKindC_query_pure S ℓ MP w (hwPos hWin) g e hpure]
  refine (KindOK.query (Be := 0) (Bq := Bq) _ Q_dom (rkSiteD S ℓ Pt MP w (hwPos hWin) qc)
    (.inl (.inr (.inr g))) (pureifyExpr e hpure) (fun ρ hp hρ => ?_)
    (fun ρ hp hρ y hy => ?_)).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
  · refine ⟨?_, ?_, ?_⟩
    · exact (Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi.exprFitsW_pureifyExpr
        e hpure ρ).2 (isStruct_fits w _ e ρ hs)
    · exact (Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi.exprWork_eq_zero_of_noOps
        _ _ ρ (Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi.exprOps_noOps_pureifyExpr
          _ hpure h0)).le
    · have h1 := hq ρ hp hρ
      rw [← pureifyExpr_eval e hpure ρ] at h1
      exact h1
  · have h1 := hans ρ hp hρ y
    rw [← pureifyExpr_eval e hpure ρ] at h1
    exact h1 hy

end Rules

/-! ## §3. Handle `KCOK` from arm `KCOK`s -/

section Compose

variable {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {cap : ℕ} (qep : ℕ) (b : QueryBudget) (qStart qInst nIO qTot m : ℕ)

/-- **Handle `KCOK` from the arms.** `QIn` is the precondition on the incoming game query. -/
theorem kindHandle_kcok_of_arms (QIn : (e2eTargetGameCodec S ℓ Pt).Q.denote → Prop)
    (G : (stTy S ℓ (Pt := Pt)).denote → Prop) {Bk Bs Bd : ℕ}
    (hk : KCOK S ℓ w cap MP hWin qc Q_dom
      (Γ := keyIndQT (ℓ := ℓ) (Pt := Pt) S ::
        .sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S) :: stTy S ℓ ::
        [(e2eTargetGameCodec S ℓ Pt).Q])
      (fun ρ => m < qTot ∧
        KindReach S ℓ nIO b qStart qTot (m + 1) (ρ.get (.succ (.succ .zero))) ∧
        QIn (Sum.inl (Sum.inl (ρ.get .zero))))
      (kiArmC S ℓ MP b qStart) (fun _ _ => True) Bk)
    (hs : KCOK S ℓ w cap MP hWin qc Q_dom
      (Γ := sidT (ℓ := ℓ) (Pt := Pt) S ::
        .sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S) :: stTy S ℓ ::
        [(e2eTargetGameCodec S ℓ Pt).Q])
      (fun ρ => m < qTot ∧
        KindReach S ℓ nIO b qStart qTot (m + 1) (ρ.get (.succ (.succ .zero))) ∧
        QIn (Sum.inl (Sum.inr (ρ.get .zero))))
      (startArmC S ℓ MP b qStart) (fun _ _ => True) Bs)
    (hd : KCOK S ℓ w cap MP hWin qc Q_dom
      (Γ := haltedStepCtx S ℓ Pt [(e2eTargetGameCodec S ℓ Pt).Q])
      (fun ρ => (m < qTot ∧ KindReach S ℓ nIO b qStart qTot (m + 1) (ρ.get (.succ .zero)) ∧
        QIn (Sum.inr (ρ.get .zero))) ∧ G (ρ.get (.succ .zero)))
      (drArmC S ℓ MP qep b qStart qInst) (fun _ _ => True) Bd) :
    KCOK S ℓ w cap MP hWin qc Q_dom
      (fun ρ => m < qTot ∧
        (KindReach S ℓ nIO b qStart qTot (m + 1) (ρ.get .zero) ∧ G (ρ.get .zero)) ∧
        QIn (ρ.get (.succ .zero)))
      (kindHandleE S ℓ MP qep b qStart qInst) (fun _ _ => True) (max (max Bk Bs) Bd) := by
  refine KCOK.conseq (KCOK.caseSum_pure (Bbody := max (max Bk Bs) Bd) (Be := 0) (by exact trivial)
    (KEOK.struct _ rfl (Q := fun ρ x => x = ρ.get (.succ .zero)) (fun _ _ => rfl)) ?_ ?_)
    (fun _ h _ => h) (fun _ _ _ _ h => h) (Nat.zero_add _).le
  · refine KCOK.conseq (KCOK.caseSum_pure (Bbody := max Bk Bs) (Be := 0) (by exact trivial)
      (KEOK.struct _ rfl (Q := fun ρ x => x = ρ.get .zero) (fun _ _ => rfl)) ?_ ?_)
      (fun _ h _ => h) (fun _ _ _ _ h => h) ((Nat.zero_add _).le.trans (le_max_left _ _))
    · refine KCOK.conseq hk (fun ρ h _ => ?_) (fun _ _ _ _ h => h) (le_max_left _ _)
      rcases ρ with _ | ⟨kq, _ | ⟨x, _ | ⟨st, _ | ⟨q, ρ⟩⟩⟩⟩
      obtain ⟨⟨⟨hm, ⟨hR, -⟩, hQ⟩, hx⟩, hkq⟩ := h
      refine ⟨hm, hR, ?_⟩
      have hx' : Sum.inl x = q := hx
      have hkq' : Sum.inl kq = x := hkq
      subst hx' hkq'
      exact hQ
    · refine KCOK.conseq hs (fun ρ h _ => ?_) (fun _ _ _ _ h => h) (le_max_right _ _)
      rcases ρ with _ | ⟨sid, _ | ⟨x, _ | ⟨st, _ | ⟨q, ρ⟩⟩⟩⟩
      obtain ⟨⟨⟨hm, ⟨hR, -⟩, hQ⟩, hx⟩, hsid⟩ := h
      refine ⟨hm, hR, ?_⟩
      have hx' : Sum.inl x = q := hx
      have hsid' : Sum.inr sid = x := hsid
      subst hx' hsid'
      exact hQ
  · refine (KCOK.conseq hd (fun ρ h _ => ?_) (fun _ _ _ _ h => h) (le_max_right _ _))
    rcases ρ with _ | ⟨y, _ | ⟨st, _ | ⟨q, ρ⟩⟩⟩
    obtain ⟨⟨hm, ⟨hR, hG⟩, hQ⟩, hy⟩ := h
    refine ⟨⟨hm, hR, ?_⟩, hG⟩
    have hy' : Sum.inr y = q := hy
    subst hy'
    exact hQ

end Compose

/-! ## §4. The arm `KCOK`s -/

section Arms

variable {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    (qep : ℕ) (b : QueryBudget) (qStart qInst nIO qTot m : ℕ)

/-- **The `ki` arm.** `hKI` is the `kiQueryOkClampedE` certificate (budget `Bki`); `hXQ` bounds
the `keyInd` query charge by `Bq`; `hPq` bounds the decoded query by `nIO` bits (for the
mirror); `hVF` is the answer `ValFitsW` (`compKindAnsPred_valFitsW`). -/
theorem kiArm_kcok (hS : SetupFits32 S) {X : Ty (atomicSig ℓ Pt)}
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (Pk : Env (keyIndQT (ℓ := ℓ) (Pt := Pt) S :: X :: stTy S ℓ :: Γ) → Prop) {Bki Bq : ℕ}
    (hFq : Fits w qTot) (hFs : Fits w (min (onlineClampedBudget b).q_total S.N_spk_tot))
    (hFo : Fits w (min (onlineClampedBudget b).q_total S.N_opk_tot))
    (hKI : KEOK S ℓ w (2 ^ 17) MP hWin qc Q_dom
      (fun ρ => m < qTot ∧
        KindReach S ℓ nIO b qStart qTot (m + 1) (ρ.get (.succ (.succ .zero))) ∧ Pk ρ)
      (kiQueryOkClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) (onlineClampedBudget b) qStart (.fst .v2) .v0)
      (fun _ _ => True) Bki)
    (hXQ : ∀ ρ, Pk ρ → qc.XQ (.inl (.inr (.inr E2EKeyIndTag.keyInd))) (ρ.get .zero) + 6 ≤ Bq ∧
      Q_dom (.inl (.inr (.inr E2EKeyIndTag.keyInd))) (ρ.get .zero))
    (hPq : ∀ ρ, Pk ρ →
      (BitCodec.encode (keyIndQdec (ℓ := ℓ) (Pt := Pt) (ρ.get .zero))).length ≤ nIO)
    (hVF : ∀ x y, compKindAnsPred S ℓ Pt MP w (hwPos hWin) (2 ^ 17)
      (.inl (.inr (.inr E2EKeyIndTag.keyInd))) x y →
      ValFitsW w (aEnc ℓ Pt) ((compKindIface S ℓ Pt MP w (hwPos hWin)).cod
        (.inl (.inr (.inr E2EKeyIndTag.keyInd)))) y) :
    KCOK S ℓ w (2 ^ 17) MP hWin qc Q_dom
      (fun ρ => m < qTot ∧
        KindReach S ℓ nIO b qStart qTot (m + 1) (ρ.get (.succ (.succ .zero))) ∧ Pk ρ)
      (kiArmC S ℓ MP b qStart) (fun _ _ => True) (Bki + (Bq + 0)) := by
  refine KCOK.ite hKI ?_ ?_
  · refine KCOK.bind (Qa := fun _ y =>
        (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) y)).length ≤ 2 ^ 17) ?_ ?_
    · refine KCOK.queryStruct _ _ rfl (fun ρ h _ => hXQ ρ h.1.2.2) (fun ρ _ _ y hy => ?_)
      exact ⟨hVF _ y hy, compKindAnsPred_keyInd_encode_le MP (hwPos hWin) _ y hy⟩
    · refine KCOK.ret ?_
      refine KEOK.conseq (KEOK.pair
        (KEOK.struct _ rfl (B := 0) (Q := fun _ _ => True) (fun _ _ => trivial))
        (KEOK.pair (mirror_kindOK (nIO := nIO) (qStart := qStart) (qTot := qTot) (m := m)
          (Q_dom := Q_dom) (qc := qc) hS (onlineClampedBudget b) 0 hFq hFs hFo)
          (KEOK.struct _ rfl (B := 0) (Q := fun _ _ => True) (fun _ _ => trivial))))
        (fun ρ' h _ => ?_) (fun _ _ _ _ _ => trivial) (by omega)
      rcases ρ' with _ | ⟨kr, ρ⟩
      obtain ⟨⟨⟨hm, hR, hPk⟩, -⟩, hkr⟩ := h
      exact ⟨hm, (kindReach_bOn_iff _ _).2 hR, hPq ρ hPk, hkr⟩
  · exact KCOK.ret (KEOK.struct _ rfl (fun _ _ => trivial))

/-- **The `ki` arm on `.roQuery` inputs.** As `kiArm_kcok`, with the guard certified by
`kiQueryOk_kindOK_ro` at budget `0`. -/
theorem kiArm_kcok_ro (hS : SetupFits32 S) {X : Ty (atomicSig ℓ Pt)}
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (Pk : Env (keyIndQT (ℓ := ℓ) (Pt := Pt) S :: X :: stTy S ℓ :: Γ) → Prop) {Bq : ℕ}
    (hFq : Fits w qTot) (hFs : Fits w (min (onlineClampedBudget b).q_total S.N_spk_tot))
    (hFo : Fits w (min (onlineClampedBudget b).q_total S.N_opk_tot))
    (hro : ∀ ρ, Pk ρ → ∃ sec, keyIndQdec (ℓ := ℓ) (Pt := Pt) (ρ.get .zero) = .roQuery sec)
    (hXQ : ∀ ρ, Pk ρ → qc.XQ (.inl (.inr (.inr E2EKeyIndTag.keyInd))) (ρ.get .zero) + 6 ≤ Bq ∧
      Q_dom (.inl (.inr (.inr E2EKeyIndTag.keyInd))) (ρ.get .zero))
    (hPq : ∀ ρ, Pk ρ →
      (BitCodec.encode (keyIndQdec (ℓ := ℓ) (Pt := Pt) (ρ.get .zero))).length ≤ nIO)
    (hVF : ∀ x y, compKindAnsPred S ℓ Pt MP w (hwPos hWin) (2 ^ 17)
      (.inl (.inr (.inr E2EKeyIndTag.keyInd))) x y →
      ValFitsW w (aEnc ℓ Pt) ((compKindIface S ℓ Pt MP w (hwPos hWin)).cod
        (.inl (.inr (.inr E2EKeyIndTag.keyInd)))) y) :
    KCOK S ℓ w (2 ^ 17) MP hWin qc Q_dom
      (fun ρ => m < qTot ∧
        KindReach S ℓ nIO b qStart qTot (m + 1) (ρ.get (.succ (.succ .zero))) ∧ Pk ρ)
      (kiArmC S ℓ MP b qStart) (fun _ _ => True) (0 + (Bq + 0)) :=
  kiArm_kcok b qStart nIO qTot m hS Pk hFq hFs hFo
    (Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo.kiQueryOk_kindOK_ro
      (onlineClampedBudget b) qStart _ _ rfl rfl 0 (fun ρ h => hro ρ h.2.2))
    hXQ hPq hVF

/-- The `(idx, rcv)` type returned by `prepStartSpk`. -/
abbrev finPairT : Ty (atomicSig ℓ Pt) :=
  .prod (_root_.ReductionDsl.FinT (ℓ := ℓ) (Pt := Pt) S.N_id)
    (_root_.ReductionDsl.FinT (ℓ := ℓ) (Pt := Pt) S.N_recv)

local notation "AO" => atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

/-- **The start arm.** `hPS` is the `prepStartSpk` certificate (budget `Bp`), `hFS` the
`finishStartSpkHalted` certificate (budget `Bf`); `hXQ1`/`hXQ2` bound the charges of the two
`keyInd` queries (`testSession` / `revealSpkSk`, fixed-shape arguments) uniformly in the
environment. -/
theorem startArm_kcok {X : Ty (atomicSig ℓ Pt)} {Γ : List (Ty (atomicSig ℓ Pt))}
    (Ps : Env (sidT (ℓ := ℓ) (Pt := Pt) S :: X :: stTy S ℓ :: Γ) → Prop) {Bp Bq1 Bq2 Bf : ℕ}
    (hPS : KEOK S ℓ w (2 ^ 17) MP hWin qc Q_dom
      (Γ := .prod (stTy S ℓ) (sidT (ℓ := ℓ) (Pt := Pt) S) ::
        sidT (ℓ := ℓ) (Pt := Pt) S :: X :: stTy S ℓ :: Γ)
      (fun ρ => m < qTot ∧ KindReach S ℓ nIO b qStart qTot (m + 1) (ρ.get .zero).1)
      (prepStartSpkClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C)
        (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) (onlineClampedBudget b) qStart
        (.fst (.fst (.var .zero))) (.snd (.var .zero)))
      (fun _ _ => True) Bp)
    (hFS : FinishStartCert S ℓ w (2 ^ 17) Pt MP hWin qc Q_dom b nIO qStart qTot Bf)
    (hXQ1 : ∀ ρ : Env (finPairT (S := S) (ℓ := ℓ) (Pt := Pt) :: .prod (stTy S ℓ) (sidT (ℓ := ℓ) (Pt := Pt) S) ::
        sidT (ℓ := ℓ) (Pt := Pt) S :: X :: stTy S ℓ :: Γ),
      qc.XQ (.inl (.inr (.inr E2EKeyIndTag.keyInd)))
          ((mkAtomicTestSessionE (O := AO) (.snd (.var (.succ .zero)))).eval ρ) + 6 ≤ Bq1 ∧
        Q_dom (.inl (.inr (.inr E2EKeyIndTag.keyInd)))
          ((mkAtomicTestSessionE (O := AO) (.snd (.var (.succ .zero)))).eval ρ))
    (hXQ2 : ∀ ρ : Env (keyIndRT (ℓ := ℓ) (Pt := Pt) :: finPairT (S := S) (ℓ := ℓ) (Pt := Pt) ::
        .prod (stTy S ℓ) (sidT (ℓ := ℓ) (Pt := Pt) S) ::
        sidT (ℓ := ℓ) (Pt := Pt) S :: X :: stTy S ℓ :: Γ),
      qc.XQ (.inl (.inr (.inr E2EKeyIndTag.keyInd)))
          ((mkAtomicRevealSpkSkE (O := AO) (.var (.succ .zero))).eval ρ) + 6 ≤ Bq2 ∧
        Q_dom (.inl (.inr (.inr E2EKeyIndTag.keyInd)))
          ((mkAtomicRevealSpkSkE (O := AO) (.var (.succ .zero))).eval ρ))
    (hVF : ∀ x y, compKindAnsPred S ℓ Pt MP w (hwPos hWin) (2 ^ 17)
      (.inl (.inr (.inr E2EKeyIndTag.keyInd))) x y →
      ValFitsW w (aEnc ℓ Pt) ((compKindIface S ℓ Pt MP w (hwPos hWin)).cod
        (.inl (.inr (.inr E2EKeyIndTag.keyInd)))) y) :
    KCOK S ℓ w (2 ^ 17) MP hWin qc Q_dom
      (fun ρ => m < qTot ∧
        KindReach S ℓ nIO b qStart qTot (m + 1) (ρ.get (.succ (.succ .zero))) ∧ Ps ρ)
      (startArmC S ℓ MP b qStart) (fun _ _ => True) (0 + (Bp + (Bq1 + (Bq2 + (6 + Bf)))) + 0) := by
  refine KCOK.bind (Qa := fun _ _ => True) ?_ (KCOK.ret (KEOK.struct _ rfl (fun _ _ => trivial)))
  refine KCOK.bind (Qa := fun ρ x => x = (ρ.get (.succ (.succ .zero)), ρ.get .zero))
    (KCOK.ret (KEOK.struct _ rfl (fun _ _ => rfl))) ?_
  refine KCOK.caseOpt (Qe := fun _ _ => True)
    (KEOK.conseq hPS (fun ρ' h _ => ?_) (fun _ _ _ _ _ => trivial) le_rfl)
    (KCOK.ret (KEOK.struct _ rfl (fun _ _ => trivial))) ?_
  · rcases ρ' with _ | ⟨p, ρ⟩
    obtain ⟨⟨hm, hR, -⟩, hp⟩ := h
    have hp' : p = (ρ.get (.succ (.succ .zero)), ρ.get .zero) := hp
    subst hp'
    exact ⟨hm, hR⟩
  · refine KCOK.bind (Qa := fun _ y =>
        (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) y)).length ≤ 2 ^ 17)
      (KCOK.queryStruct _ _ rfl (fun ρ _ _ => hXQ1 ρ) (fun _ _ _ y hy =>
        ⟨hVF _ y hy, compKindAnsPred_keyInd_encode_le MP (hwPos hWin) _ y hy⟩)) ?_
    refine KCOK.conseq
      (KCOK.ite (Q := fun _ _ => True) (Bb := 0) (Bbody := Bq2 + (6 + Bf))
        (KEOK.struct (Q := fun _ _ => True) _ rfl (fun _ _ => trivial))
        ?_
        (KCOK.conseq (KCOK.ret (KEOK.struct (Q := fun _ _ => True) _ rfl (fun _ _ => trivial)))
          (fun _ _ _ => trivial) (fun _ _ _ _ _ => trivial) (Nat.zero_le _)))
      (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)
    refine KCOK.bind (Qa := fun _ y =>
        (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) y)).length ≤ 2 ^ 17)
      (KCOK.queryStruct _ _ rfl (fun ρ _ _ => hXQ2 ρ) (fun _ _ _ y hy =>
        ⟨hVF _ y hy, compKindAnsPred_keyInd_encode_le MP (hwPos hWin) _ y hy⟩)) ?_
    refine KCOK.bind (KCOK.sample_bv256 hWin) ?_
    unfold FinishStartCert at hFS
    refine KCOK.ret (KEOK.conseq (hFS m _) (fun ρ h _ => ?_) (fun _ _ _ _ _ => trivial) le_rfl)
    rcases ρ with _ | ⟨ac, _ | ⟨kr2, _ | ⟨kr1, _ | ⟨a, _ | ⟨p, ρ⟩⟩⟩⟩⟩
    obtain ⟨⟨⟨⟨⟨⟨⟨hm, hR, -⟩, hp⟩, -⟩, hk1⟩, -⟩, hk2⟩, -⟩ := h
    have hp' : p = (ρ.get (.succ (.succ .zero)), ρ.get .zero) := hp
    subst hp'
    exact ⟨hm, hR, hk2, hk1⟩

/-- **The DR arm** from H-B's `HaltedStepCertG`. -/
theorem drArm_kcok (G : (stTy S ℓ (Pt := Pt)).denote → Prop) {Bd : ℕ}
    (hDR : HaltedStepCertG S ℓ w (2 ^ 17) Pt MP hWin qc Q_dom b nIO qStart qInst qep qTot G Bd) :
    KCOK S ℓ w (2 ^ 17) MP hWin qc Q_dom
      (Γ := haltedStepCtx S ℓ Pt [(e2eTargetGameCodec S ℓ Pt).Q])
      (fun ρ => (m < qTot ∧ KindReach S ℓ nIO b qStart qTot (m + 1) (ρ.get (.succ .zero)) ∧
        ∃ t : (BhG S ℓ).Domain, (BitCodec.encode t).length ≤ nIO ∧
          (e2eTargetGameCodecSat S ℓ Pt w).qenc t = .inr (ρ.get .zero)) ∧
        G (ρ.get (.succ .zero)))
      (drArmC S ℓ MP qep b qStart qInst) (fun _ _ => True) (Bd + 0) :=
  KCOK.bind (hDR m _) (KCOK.ret (KEOK.struct _ rfl (fun _ _ => trivial)))

end Arms

end S_HandleKCOK

/-! ### StartStepKCOK -/

private theorem encode_fin32_len {M : ℕ} (hM : M ≤ 2 ^ 32) (i : Fin M) :
    (BitCodec.encode i).length ≤ 68 := by
  change (BitCodec.encode i.val).length ≤ 68
  have hb : bits i.val ≤ 33 := by
    have := bits_mono (Nat.le_of_lt (lt_of_lt_of_le i.isLt hM))
    rw [bits_two_pow] at this
    exact this
  have hl := natToBits_length_le_bits i.val
  rw [encode_nat_len]
  omega

private theorem encode_small_nat_len {k : ℕ} (hk : k ≤ 2 ^ 4) :
    (BitCodec.encode k).length ≤ 12 := by
  have hb : bits k ≤ 5 := by
    have := bits_mono hk
    rw [bits_two_pow] at this
    exact this
  have hl := natToBits_length_le_bits k
  rw [encode_nat_len]
  omega

private theorem encode_sid_len {S : Setup} (hS : SetupFits32 S) (sid : SessionId S) :
    (BitCodec.encode sid).length ≤ 216 := by
  rcases hS with ⟨hId, hRecv, hOpk, hNoOpk, hSendOpk, hSendNoOpk⟩
  rcases sid with ⟨u, i⟩ | ⟨u, i⟩ | ⟨k, j, o⟩ | ⟨k, j, l⟩
  · change (BitCodec.encode (0 : ℕ) ++ BitCodec.encode u ++ BitCodec.encode i).length ≤ 216
    have h0 := encode_small_nat_len (k := 0) (by norm_num)
    have hu := encode_fin32_len hId u
    have hi := encode_fin32_len hSendOpk i
    simp only [List.length_append]; omega
  · change (BitCodec.encode (1 : ℕ) ++ BitCodec.encode u ++ BitCodec.encode i).length ≤ 216
    have h1 := encode_small_nat_len (k := 1) (by norm_num)
    have hu := encode_fin32_len hId u
    have hi := encode_fin32_len hSendNoOpk i
    simp only [List.length_append]; omega
  · change (BitCodec.encode (2 : ℕ) ++ BitCodec.encode k ++ BitCodec.encode j ++
        BitCodec.encode o).length ≤ 216
    have h2 := encode_small_nat_len (k := 2) (by norm_num)
    have hk := encode_fin32_len hId k
    have hj := encode_fin32_len hRecv j
    have ho := encode_fin32_len hOpk o
    simp only [List.length_append]; omega
  · change (BitCodec.encode (3 : ℕ) ++ BitCodec.encode k ++ BitCodec.encode j ++
        BitCodec.encode l).length ≤ 216
    have h3 := encode_small_nat_len (k := 3) (by norm_num)
    have hk := encode_fin32_len hId k
    have hj := encode_fin32_len hRecv j
    have hl := encode_fin32_len hNoOpk l
    simp only [List.length_append]; omega

/-- Concrete `XQ + 6 ≤ 1,320,030,000` bound for `.testSession` queries on `compKindQueryCode17`. -/
theorem xq17_testSession_le {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) (hS : SetupFits32 S)
    (sid : (sidT (ℓ := ℓ) (Pt := Pt) S).denote) :
    (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)).XQ
      (.inl (.inr (.inr .keyInd)))
      (keyIndQenc (ℓ := ℓ) (Pt := Pt) (.testSession (sidOfV sid))) + 6 ≤ 1320030000 := by
  have hx := xq17_keyInd_le S ℓ w Pt MP hWin
    (keyIndQenc (ℓ := ℓ) (Pt := Pt) (.testSession (sidOfV sid)))
  dsimp only at hx
  have htoQ : (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (.inl (.inr (.inr .keyInd)))
      (keyIndQenc (ℓ := ℓ) (Pt := Pt) (.testSession (sidOfV sid))))).length ≤ 230 := by
    change (true :: BitCodec.encode (keyIndQdec (ℓ := ℓ) (Pt := Pt)
      (keyIndQenc (ℓ := ℓ) (Pt := Pt) (.testSession (sidOfV sid))))).length ≤ 230
    rw [keyIndQdec_keyIndQenc]
    change (true :: (BitCodec.encode (8 : ℕ) ++ BitCodec.encode (sidOfV sid))).length ≤ 230
    have h8 := encode_small_nat_len (k := 8) (by norm_num)
    have hs := encode_sid_len hS (sidOfV sid)
    simp only [List.length_cons, List.length_append]
    omega
  omega

/-- Concrete `XQ + 6 ≤ 1,320,030,000` bound for `.revealSpkSk` queries on `compKindQueryCode17`. -/
theorem xq17_revealSpkSk_le {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) (hS : SetupFits32 S)
    (uj : Fin S.N_id × Fin S.N_recv) :
    (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)).XQ
      (.inl (.inr (.inr .keyInd)))
      (keyIndQenc (ℓ := ℓ) (Pt := Pt) (.revealSpkSk uj.1 uj.2)) + 6 ≤ 1320030000 := by
  have hx := xq17_keyInd_le S ℓ w Pt MP hWin
    (keyIndQenc (ℓ := ℓ) (Pt := Pt) (.revealSpkSk uj.1 uj.2))
  dsimp only at hx
  rcases hS with ⟨hId, hRecv, _, _, _, _⟩
  have htoQ : (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (.inl (.inr (.inr .keyInd)))
      (keyIndQenc (ℓ := ℓ) (Pt := Pt) (.revealSpkSk uj.1 uj.2)))).length ≤ 150 := by
    change (true :: BitCodec.encode (keyIndQdec (ℓ := ℓ) (Pt := Pt)
      (keyIndQenc (ℓ := ℓ) (Pt := Pt) (.revealSpkSk uj.1 uj.2)))).length ≤ 150
    rw [keyIndQdec_keyIndQenc]
    change (true :: (BitCodec.encode (13 : ℕ) ++ BitCodec.encode uj.1 ++
      BitCodec.encode uj.2)).length ≤ 150
    have h13 := encode_small_nat_len (k := 13) (by norm_num)
    have hu := encode_fin32_len hId uj.1
    have hj := encode_fin32_len hRecv uj.2
    simp only [List.length_cons, List.length_append]
    omega
  omega

/-! ### PureSubprogsSOKD -/

private theorem satNil {S₀ : _root_.ReductionDsl.Sig} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {t : Ty S₀} {s : Computational.Proofs.WordRAM.Compile.NatRange.Shp (.list t)} :
    Computational.Proofs.WordRAM.Compile.NatRange.Sat enc (.list t) s [] :=
  ⟨Nat.zero_le _, fun _ hx => absurd hx List.not_mem_nil⟩

/-! ## `initKind`: the empty driver state after the coin flip -/

/-- **`initKind_kindOK`**: the lowered `initKindC ; ret ((), (drv, []))` is `KindOK` with
budget `5000000`, and its output satisfies `KindReach` at full remaining count `m = qTot`. -/
theorem initKind_kindOK {Pt : Type} [BitCodec Pt] (S : Setup) (ℓ w nIO : ℕ)
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) (b : QueryBudget) (qStart qTot : ℕ)
    (qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin)))
    (Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop) :
    KCOK S ℓ w (2 ^ 17) MP hWin qc Q_dom (Γ := [.unit]) (fun _ => True)
      (.bind initKindC (.ret (.pair .unit (.pair (.var .zero) .nil))))
      (fun _ y => KindReach S ℓ nIO b qStart qTot qTot y.2) 5000000 := by
  unfold KCOK
  rw [lowerKindC_bind, lowerKindC_ret, initKindC, lowerKindC_bind,
    lowerKindC_sample_pure S ℓ MP w _ _ .unit
      (by simp [ExprOps]), lowerKindC_ret,
    lowerKindE_pure _ _ _ _ _ _ (by
      simp [ExprOps, emptyDrvStateAtomicE]),
    lowerKindE_pure _ _ _ _ _ _ (by
      simp [ExprOps])]
  refine (KindOK.bind
    (Qa := fun _ d => KindReach S ℓ nIO b qStart qTot qTot (d, []))
    (KindOK.bind (Qa := fun _ _ => True) (Bc := 6) (Bk := 0)
      (KindOK.sample (Be := 0) (Bs := 6) _ _ _ _ _ ?_ ?_)
      (KindOK.ret _ _ _ ?_ ?_ ?_))
    (KindOK.ret (B := 0) _ _ _ ?_ ?_ ?_)).conseq (fun _ h => h) (fun _ _ _ h => h) (by norm_num)
  · intro ρ _ _
    refine ⟨?_, ?_, ?_⟩
    · exact (exprFitsW_pureifyExpr _ _ _).2 (by simp [exprFitsW])
    · exact (exprWork_eq_zero_of_noOps _ _ ρ
        (exprOps_noOps_pureifyExpr _ _ (by simp [ExprOps]))).le
    · exact le_rfl
  · intro ρ _ _ y _
    exact ⟨trivial, trivial⟩
  · intro ρ _ _
    exact (exprFitsW_pureifyExpr _ _ _).2 (by simp [exprFitsW, emptyDrvStateAtomicE])
  · intro ρ _ _
    erw [HaltedKindSimBase.pureifyExpr_eval]
    simp only [emptyDrvStateAtomicE, ReductionDsl.Expr.eval]
    refine ⟨le_rfl, ?_, ?_, ?_, ?_⟩
    · exact ⟨⟨satNil, satNil, satNil, satNil⟩, satNil, ⟨satNil, satNil⟩, satNil, satNil,
        ⟨trivial, satNil, satNil, satNil, satNil, satNil, satNil, satNil, satNil, satNil, satNil⟩,
        trivial, trivial⟩
    · intro d hd; exact absurd hd List.not_mem_nil
    · exact ⟨Nat.zero_le _, fun x hx => absurd hx List.not_mem_nil⟩
    · intro sh hsh; exact absurd hsh List.not_mem_nil
  · intro ρ _ _
    exact (exprWork_eq_zero_of_noOps _ _ ρ
      (exprOps_noOps_pureifyExpr _ _ (by simp [ExprOps, emptyDrvStateAtomicE]))).le
  · intro ρ _ _
    exact (exprFitsW_pureifyExpr _ _ _).2 (by simp [exprFitsW])
  · intro ρ h _
    erw [HaltedKindSimBase.pureifyExpr_eval]
    cases ρ with
    | cons x r => exact h.2
  · intro ρ _ _
    exact (exprWork_eq_zero_of_noOps _ _ ρ
      (exprOps_noOps_pureifyExpr _ _ (by simp [ExprOps]))).le

/-! ### RoQueryCost -/

/-- **`.roQuery` `compCostAtL` bound on `haltedPureKindRedSat.handle`**: for every state `s` and
every `.roQuery sec`, one `Rk.handle` call on `Cd.qenc (.inl (.inl (.roQuery sec)))`
(`Cd := e2eTargetGameCodecSat S ℓ Pt w`) has compiled cost `≤ 122 * (2 * bits b_on.q_total + 1610)`,
where `b_on := onlineClampedBudget b`. -/
theorem haltedPureKindRedSat_roQuery_compCostAtL_le {Pt : Type} [BitCodec Pt]
    (S : SignalPqxdh.Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hWin : RAMWordWindow w)
    (b : SignalPqxdh.QueryBudget) (qStart qDR qInst : ℕ)
    (s : (haltedPureKindRedSat S ℓ MP qep w hWin b qStart qDR qInst).σ.denote)
    (sec : SignalPqxdh.Bytes) :
    let b_on := onlineClampedBudget b
    let Rk := haltedPureKindRedSat S ℓ MP qep w hWin b qStart qDR qInst
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    compCostAtL Rk.handle (.cons s (.cons (Cd.qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤
      122 * (2 * bits b_on.q_total + 1610) :=
  (haltedPureKindRedCd_roQuery_compCostAtL_le S ℓ Pt MP qep w (hwPos hWin) b qStart qDR qInst
    (e2eTargetGameCodecSat S ℓ Pt w) rfl rfl s _ sec rfl).1

end Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindKiFuel
