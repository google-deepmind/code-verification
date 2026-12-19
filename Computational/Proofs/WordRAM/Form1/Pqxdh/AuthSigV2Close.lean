/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WInterface  -- proof-setup: allow-public-import
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.SignalPqxdh.AtomicLift
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhBoundsH
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhChalBoundsH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeySig
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostRo
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.Auto.AbsDomain
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Compile.PqMFNodesAuth1
import Computational.Proofs.WordRAM.Compile.PqMFTightAuth
import Computational.Proofs.WordRAM.Compile.PqMFTightLink
import Computational.Proofs.WordRAM.Compile.PqMFTightRawAuth
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Touched.NativePhase
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhReach2
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfCore
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigV2Reach
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst
import Computational.Proofs.WordRAM.Form1.Pqxdh.Desc
import Computational.Proofs.WordRAM.Form1.Pqxdh.Link
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeArms
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeComp
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeDomain
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeExpr
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimePrim
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSplitCosts
import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly
import Computational.Proofs.WordRAM.Native.PqPhaseCodec
import Computational.Proofs.WordRAM.Native.PqPhaseLaySer

/-!
# Closed Audit-M5 Word-RAM Certificate for `Auth.sig` (`AuthSigV2Close`)

Untrusted, proofs only (`Computational/Proofs/WordRAM/Form1/Pqxdh/`, `std3` axioms only).
Instantiates the shared `SigGdhCoreInst` engine (`AuthSigV2Reach`) using the shared relational
`fgCoreArm_*` certificates (`AuthGdhReach2`) plus `a1sSendCheckLegCH` and `a1s2Kind{Init,Finish}`,
closing **Audit-M5 Arm 1 / 10 (`sig`)**: `authM5SigCert_closed (S : Setup) : AuthM5SigCert S`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigV2Close

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec WireCodec)
open _root_.ReductionDsl (Comp Env Expr PB Ty Var bits bundleV pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery Bytes QueryBudget Setup SetupFits32 isDdhChalQuery isPrimQuery
  isSigChalQuery)
open _root_.SignalPqxdh.Costed (authCodec pqAuthSigAndDdhIface preKeyMsgV)
open _root_.SignalPqxdh.Security (authChalIfaceDdhQueryWeight authChalIfacePrimQueryWeight
  authChalIfaceSigQueryWeight authGdhQueryBudget authKindCounts authQueryKind gdhPrimQueryBudget
  samplerZeroQueryWeight)
open _root_.SignalPqxdh.Security.RAM (authGame sigWire)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (a1sDummyPa a1sInit2Dsl a1sMk a1sStTy bindV
  emptyAuthStE emptySimE fgSimTy letV)
open Computational.Proofs.MainSecurity.BitCodecProofs (lawfulBitCodec_prod)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiAuthSigDdh embedTy mapComp mapExpr mapSamp
  tlAuthSigDdh)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhBoundsH
  (a1s2KindProgH_primBounded_gdhPrimQueryBudget a1sArm_roRootQueryH_prim_le a1sArm_sendH_prim_le)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhChalBoundsH
  (a1s2KindProgH_ddhBounded a1s2KindProgH_sigBounded a1sArm_roRootQueryH_ddh_le
   a1sArm_roRootQueryH_sig_eq a1sArm_sendH_ddh_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  aNoneAtomicE authQueryAtomicTy authRecvQAtomicTy authRespAtomicTy authSendQAtomicTy emptyRoAvlE)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (a1s2KindFinish
  a1s2KindInit a1s2ShadowStTy a1sArm_corrupt a1sArm_genOPK a1sArm_initPrin a1sArm_recv
  a1sArm_registerKey a1sArm_revealDh a1sArm_roQuery a1sCaseAPa2AtomicE a1sDelegateCoreArm
  a1sIsFrozenE a1sPutSimSigBE a1sSigBAtomicE a1sSimAtomicE a1sWrapNonSendArm emptyFgAuthShadowAuxE
  emptyFgRoAvlE emptyFgRootRoAvlE fgAuxMkE fgCoreArm_corrupt fgCoreArm_genOPK fgCoreArm_initPrin
  fgCoreArm_recv fgCoreArm_registerKey fgCoreArm_roQuery fgCoreOutTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlEmptyE)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn
  (a1sArm_corrupt_ddh_le a1sArm_corrupt_prim_le a1sArm_corrupt_sig_le a1sArm_genOPK_ddh_le
   a1sArm_genOPK_prim_le a1sArm_genOPK_sig_le a1sArm_initPrin_ddh_le a1sArm_initPrin_prim_le
   a1sArm_initPrin_sig_le a1sArm_recv_ddh_le a1sArm_recv_prim_le a1sArm_recv_sig_le
   a1sArm_registerKey_ddh_le a1sArm_registerKey_prim_le a1sArm_registerKey_sig_le
   a1sArm_revealDh_ddh_le a1sArm_revealDh_prim_le a1sArm_revealDh_sig_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostRo
  (a1sArm_roQuery_ddh_le a1sArm_roQuery_prim_le a1sArm_roQuery_sig_eq)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (a1s2KindHandleH
  a1s2KindProgH a1sArm_genSPKH a1sArm_roRootQueryH a1sArm_sendH a1sSendCheckLegCH
  fgCoreArm_genSPKH fgCoreArm_roRootQueryH fgCoreArm_sendH)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bytes_len)
open Computational.Proofs.WordRAM.Compile.Auto.AbsDomain (AbsVal BoolAbs)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (compFitsW_val)
open Computational.Proofs.WordRAM.Compile.CompileSim (GuardedQueriesWithin compQFit)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.PqMFNodesAuth1 (a1s2H_finish_nb a1s2H_handle_nb
  a1s2H_init_nb)
open Computational.Proofs.WordRAM.Compile.PqMFTightAuth (a1s2H_finish_pb a1s2H_handle_pb
  a1s2H_init_pb authPhaseB_clampPhase1 compNB_clampPhase1)
open Computational.Proofs.WordRAM.Compile.PqMFTightLink (TightCert1)
open Computational.Proofs.WordRAM.Compile.PqMFTightRawAuth (auth_sig_rawStats)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (pbPairSer_t)
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (dec_enc lawful_bytes)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhReach2
  (FgCapPat FgCoreView FgSpecArms FgViewOk SigDdhDomPlus SigGdhCloseCore a1sCaseAPa2AtomicE_ok
   a1sIsFrozenE_ok absEnvSat_singleton certSD_dom1 certSD_dom2 certSD_hon1 certSD_hon2 certSD_short
   compOkAt_a1sDelegateCoreArm compOkAt_a1sWrapNonSendArm compOkAt_ite compOkAt_liftCs1
   dispatchAuthQ_kind1_short envFitsW_cons envFitsW_singleton fgA1sShadowH_leShift
   fgA1sShadowH_le_W fgA1sShadowH_nNext_noM fgA1sShadowH_noM fgA1sShadowShpH fgA1sShadowShpW
   fgA1sShadowW_leShift fgA1sShadowW_nNext_noM fgA1sStShpH fgA1sStShpW fgAuxShpW fgCapPatTag
   fgCapPatVal fgCapsOk_of_patEq fgCoreArm_recv_dom fgCoreArm_recv_hon fgCoreArm_recv_short
   fgCoreArm_sendH_dom fgCoreArm_sendH_hon fgCoreArm_sendH_neLen_gsupp fgCoreArm_sendH_short
   fgCoreDispatch_dom fgCoreDispatch_hon fgCoreDispatch_short fgCtx fgHonRecv_unpack
   fgHonSend_unpack fgN0 fgN0_ge_2p32 fgN0_step fgOffCap fgRespOnMax fgSimH_leNext fgSimShpH
   fgSimShpW fgTBOn fgTagsSmall_of_pat fg_handle_guardedQ fg_q_fits fg_q_sendNoOpkW_sat
   fg_q_sendOpkW_sat fg_tB_off_of_wp gsupp_a1sDelegateCoreArm mkSigGdhClosed sat_a1sShadowW_to_fits
   sat_noM_mono sat_noM_step sat_of_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WInterface (AuthM5SigCert authM5_res1_of_raw)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfCore (pos64)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigV2Reach
  (AqTy ArTy AtExpr EfW EwF HonestSigDdhAnsR SatR SdComp SdDomOk SdF SdHonA SdHonOk SdI SdOpX
   SdPQE SdQEnv SdReS SdShOk SdShReS SdShTr SdT SdTrA SigDdhDomQ VfW canonAuTruncC_queries_unit
   compFlatUnitQ
   compOkAt_clampPhase1_pb32 compOkAt_of_checkHon1F compOkAt_of_checkWp1F
   compQFit_canonAuTruncC_reSamp_short compQFit_of_compTagsAllB compReq_reSamp_canonAuTrunc_le
   compTagsAllB gdh58InRangeB guardedQueriesWithin_of_compQFit_le isVarSigDdhTagB pb32_valFitsW
   pbPqLay_ndesSlopeTD_le pqSigDdhHooksDom pqSigDdhHooksDom_sound_plus pqSigDdhHooksHonest
   pqSigDdhHooksHonest_sound pqSigDdhHooksShort pqSigDdhRawSiteDPlus pqSigDdhShortReSampAns
   pqSigDdhShortTruncAns pqSigDdhTruncAns pqSigDdhZeroSiteD queriesIn_of_compTagsAllB queries_unit_le_of_flat
   queries_unit_le_sum queries_zero_of_tagB reSampC_queries_unit sameNats sigDdhDomQ_of_not_var
   sigInHonest_cIn_len_le sigIn_len_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT (au_sig_fuels_okT authPqMFRedsT
  authPqMFRedsT_of_ge64 authSigAdv_eq_of_canonKernelSimT canonAuTSigNatRCG canonAuTruncC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (a1s2H_inRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Desc (natFieldBits_two_pow_22_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeArms
  (CompOkAt b32 b64 bC checkHon1 checkHon2 checkWp1 checkWp2 compLitsLeBI compOkAt_bind
   compOkAt_caseSum compOkAt_mono compOkAt_ret n0N nNext o1 recvShH recvShShortH recvShW
   respOffOutW respOffOutW_noDh_and_len respOnOutW respOnOutW_noDh_and_len sendShH sendShW)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeComp (CompNatLitsOk compLoopCaps
  evalCompR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeDomain (RShp pqBaseAbs sat_pbDom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeExpr (RegimeCtx)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimePrim
  (authQueryOffShpC bMaxM encode_rdec_le_of_respFitR respBaseOutH respBaseOutH_to_respFitR
   respRecvOutH respRecvShortKemOutH respRecvShortKemOutH_to_respFitR respSendOutH)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampPhase1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (ArmSplitNums)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (canonAuthHeadlineFuels
  canonAuthSplitNums canonAuthSplitOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps (a1s2H_pqAuthMFOpB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (pqCanonQKind)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSplitCosts (a1s2KindProgH_splitCert
  a1s2KindProgH_splitCert_cOff a1s2KindProgH_splitCert_cOn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (SigInHonest UnboundedAuthSide
  sigChalPreds)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (layW_pb)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsAuth pbPairSer pbPairSer_bits
  pbPairSer_time_le pbPqLay pbPq_layEnc pbPq_layOK)

section FastAuthSigEval
open _root_.ReductionDsl (Iface)
open _root_.SignalPqxdh.LegacyCosted (pqGapDhIface pqSig pqSigAndDdhIface pqxdhOps)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (liftGdhComp)
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename exprRename liftRen)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (dispatchAuthQ)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK
  (liftCs0 liftCs1 liftGdh0 liftGdh1)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs
  (avlInsertAtPathC avlSearchB192C avlSearchPair32C avlTy)
open Computational.Proofs.WordRAM.Compile.Auto.AbsDomain (BoolAbs OptTag SumTag)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeArms (checkShort exprLitsLeB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeComp (evalCompR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeDomain (FuelTag LinB NatB REnv WorkP pqOpEval)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeExpr (evalExprR exprLoopCaps)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimePrim (authAtomicSmpEval)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthMFOpB)

private def bAnd (a b : Bool) : Bool := match a with | true => b | false => false
private theorem bAnd_eq (a b : Bool) : bAnd a b = (a && b) := by cases a <;> rfl
private theorem decide_le_eq_ble (a b : ℕ) : decide (a ≤ b) = Nat.ble a b := by
  apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq, Nat.ble_eq]

private def fMax (a b : ℕ) : ℕ := match Nat.ble a b with | true => b | false => a
private def fMin (a b : ℕ) : ℕ := match Nat.ble a b with | true => a | false => b

private theorem fMax_eq (a b : ℕ) : fMax a b = max a b := by
  unfold fMax; by_cases h : a ≤ b
  · rw [Nat.ble_eq.mpr h]; exact (Nat.max_eq_right h).symm
  · have hf : Nat.ble a b = false := by cases hb : Nat.ble a b; rfl; exact absurd (Nat.ble_eq.mp hb) h
    rw [hf]; exact (Nat.max_eq_left (Nat.le_of_not_ge h)).symm

private theorem fMin_eq (a b : ℕ) : fMin a b = min a b := by
  unfold fMin; by_cases h : a ≤ b
  · rw [Nat.ble_eq.mpr h]; exact (Nat.min_eq_left h).symm
  · have hf : Nat.ble a b = false := by cases hb : Nat.ble a b; rfl; exact absurd (Nat.ble_eq.mp hb) h
    rw [hf]; exact (Nat.min_eq_right (Nat.le_of_not_ge h)).symm

private def fLinAdd (a b : LinB) : LinB := ⟨Nat.add a.c b.c, Nat.add a.aM b.aM⟩
private theorem fLinAdd_eq (a b : LinB) : fLinAdd a b = a.add b := rfl
private def fNatAdd (a b : NatB) : NatB := ⟨Nat.add a.c b.c, Nat.add a.aI b.aI, Nat.add a.aN b.aN⟩
private def fNatSmul (k : ℕ) (a : NatB) : NatB := ⟨Nat.mul k a.c, Nat.mul k a.aI, Nat.mul k a.aN⟩
private def fWorkAdd (a b : WorkP) : WorkP :=
  ⟨Nat.add a.c0 b.c0, Nat.add a.cM b.cM, Nat.add a.cOn b.cOn, Nat.add a.cOnM b.cOnM,
   Nat.add a.cOn2 b.cOn2, Nat.add a.cRo b.cRo, Nat.add a.cRoM b.cRoM, Nat.add a.cCap b.cCap,
   Nat.add a.cCapM b.cCapM⟩
private def fWorkSmul (k : ℕ) (a : WorkP) : WorkP :=
  ⟨Nat.mul k a.c0, Nat.mul k a.cM, Nat.mul k a.cOn, Nat.mul k a.cOnM,
   Nat.mul k a.cOn2, Nat.mul k a.cRo, Nat.mul k a.cRoM, Nat.mul k a.cCap, Nat.mul k a.cCapM⟩
private theorem fWorkAdd_eq (a b : WorkP) : fWorkAdd a b = a.add b := rfl
private theorem fWorkSmul_eq (k : ℕ) (a : WorkP) : fWorkSmul k a = a.smul k := rfl

private theorem beq0_iff (a : ℕ) : (Nat.beq a 0 = true) ↔ a = 0 := Nat.beq_eq.to_iff
private theorem fLe_raw (a b : ℕ) : (Nat.ble a b = true) ↔ a ≤ b := Nat.ble_eq.to_iff
private theorem nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
private theorem nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
private theorem nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl
private theorem matchBool_eq_if {α : Type} (c : Bool) (t e : α) :
    (match c with | true => t | false => e) = (if c = true then t else e) := by cases c <;> rfl
private theorem matchBool_none {α : Type} (c : Bool) (t : Option α) :
    (match c with | false => none | true => t) = (if c = true then t else none) := by cases c <;> rfl
private theorem matchBool_and (a b : Bool) : (match a with | true => b | false => false) = (a && b) := by
  cases a <;> rfl
private theorem matchBool_and' (a b : Bool) : (match a with | false => false | true => b) = (a && b) := by
  cases a <;> rfl
private theorem matchBool_and_true (a b : Bool) :
    ((match a with | true => b | false => false) = true) ↔ (a = true ∧ b = true) := by cases a <;> simp
private theorem matchBool_and_true' (a b : Bool) :
    ((match a with | false => false | true => b) = true) ↔ (a = true ∧ b = true) := by cases a <;> simp
private theorem matchBool_or_true (a b : Bool) :
    ((match a with | true => true | false => b) = true) ↔ (a = true ∨ b = true) := by cases a <;> simp
private theorem optGuard2 {α : Type} (b1 b2 : Bool) (v : α) :
    (match b1 with | false => none | true => match b2 with | false => none | true => some v) =
    (if b1 = true then if b2 = true then some v else none else none) := by cases b1 <;> cases b2 <;> rfl
private theorem optGuard3 {α : Type} (b1 b2 b3 : Bool) (v : α) :
    (match b1 with | false => none | true => match b2 with | false => none | true => match b3 with | false => none | true => some v) =
    (if b1 = true then if (b2 && b3) = true then some v else none else none) := by
  cases b1 <;> cases b2 <;> cases b3 <;> rfl

private def fLinJoinCond (a b : LinB) : Bool :=
  match Nat.beq a.aM 0 with
  | true => Nat.ble (Nat.add b.c (Nat.mul 1048576 b.aM)) a.c
  | false => false

private def fLinJoin (a b : LinB) : LinB :=
  match fLinJoinCond a b with
  | true => a
  | false => match fLinJoinCond b a with | true => b | false => ⟨fMax a.c b.c, fMax a.aM b.aM⟩

private theorem fLinJoinCond_eq (a b : LinB) :
    fLinJoinCond a b = decide (a.aM = 0 ∧ b.c + b.aM * 2 ^ 20 ≤ a.c) := by
  apply Bool.eq_iff_iff.mpr
  simp only [fLinJoinCond, matchBool_and_true, beq0_iff, fLe_raw, nat_add_eq, nat_mul_eq,
    Nat.mul_comm 1048576 b.aM, decide_eq_true_eq, show (2 : ℕ) ^ 20 = 1048576 from rfl]

private theorem fLinJoin_eq (a b : LinB) : fLinJoin a b = a.join b := by
  unfold fLinJoin LinB.join
  rw [fLinJoinCond_eq, fLinJoinCond_eq, fMax_eq, fMax_eq]
  by_cases h1 : a.aM = 0 ∧ b.c + b.aM * 2 ^ 20 ≤ a.c
  · rw [decide_eq_true h1]; exact (ite_eq_left_iff.mpr fun hc => absurd h1 hc).symm
  · rw [decide_eq_false h1]
    refine Eq.trans ?_ (ite_eq_right_iff.mpr fun hc => absurd hc h1).symm
    by_cases h2 : b.aM = 0 ∧ a.c + a.aM * 2 ^ 20 ≤ b.c
    · rw [decide_eq_true h2]; exact (ite_eq_left_iff.mpr fun hc => absurd h2 hc).symm
    · rw [decide_eq_false h2]; exact (ite_eq_right_iff.mpr fun hc => absurd hc h2).symm

private def fLinLe (a b : LinB) : Bool :=
  match Nat.ble a.c b.c with | true => Nat.ble a.aM b.aM | false => false

private theorem fLinLe_eq (a b : LinB) : fLinLe a b = a.le b := by
  apply Bool.eq_iff_iff.mpr
  simp only [fLinLe, LinB.le, matchBool_and_true, Bool.and_eq_true, fLe_raw, decide_eq_true_eq]

private def fLinPick (a b : LinB) : LinB :=
  match Nat.ble (Nat.add a.aM 1) b.aM with
  | true => a
  | false => match Nat.ble (Nat.add b.aM 1) a.aM with
      | true => b
      | false => match Nat.ble a.c b.c with | true => a | false => b

private theorem fLinPick_eq (a b : LinB) : fLinPick a b = a.pick b := by
  unfold fLinPick LinB.pick; simp only [matchBool_eq_if, fLe_raw, nat_add_eq]
  split_ifs <;> first | rfl | omega

private def fLinFitsOk (b : LinB) : Bool :=
  match Nat.ble b.c 16777216 with | true => Nat.ble b.aM 16 | false => false

private theorem fLinFitsOk_eq (b : LinB) : fLinFitsOk b = b.fitsOk := by
  apply Bool.eq_iff_iff.mpr
  simp only [fLinFitsOk, LinB.fitsOk, matchBool_and_true, Bool.and_eq_true, fLe_raw, decide_eq_true_eq,
    show (2 : ℕ) ^ 24 = 16777216 from rfl]

private def fNatJoin (a b : NatB) : NatB := ⟨fMax a.c b.c, fMax a.aI b.aI, fMax a.aN b.aN⟩
private theorem fNatJoin_eq (a b : NatB) : fNatJoin a b = a.join b := by
  unfold fNatJoin NatB.join; simp only [fMax_eq]

private def fNatLe (a b : NatB) : Bool :=
  match Nat.ble a.c b.c with
  | true => match Nat.ble a.aI b.aI with | true => Nat.ble a.aN b.aN | false => false
  | false => false

private theorem fNatLe_eq (a b : NatB) : fNatLe a b = a.le b := by
  apply Bool.eq_iff_iff.mpr
  simp only [fNatLe, NatB.le, matchBool_and_true, Bool.and_eq_true, fLe_raw, decide_eq_true_eq, and_assoc]

private def fNatLeStep (a b : NatB) : Bool :=
  match Nat.ble a.c (Nat.add b.c b.aI) with
  | true => match Nat.ble a.aI b.aI with | true => Nat.ble a.aN b.aN | false => false
  | false => false

private theorem fNatLeStep_eq (a b : NatB) : fNatLeStep a b = a.leStep b := by
  apply Bool.eq_iff_iff.mpr
  simp only [fNatLeStep, NatB.leStep, matchBool_and_true, Bool.and_eq_true, fLe_raw, nat_add_eq,
    decide_eq_true_eq, and_assoc]

private def fNatBumpDiff (s a : NatB) : NatB :=
  match fNatLe s a with
  | true => a
  | false => ⟨a.c, Nat.add a.aI (fMin 2 (fMax 1 (Nat.sub s.c a.c))), a.aN⟩

private theorem fNatBumpDiff_eq (s a : NatB) : fNatBumpDiff s a = NatB.bumpDiff s a := by
  unfold fNatBumpDiff NatB.bumpDiff NatB.bumpI; rw [fNatLe_eq, fMin_eq, fMax_eq]; cases s.le a <;> rfl

private def fNatFitsOk (b : NatB) : Bool :=
  match (match Nat.beq b.aI 0 with
    | true => match Nat.beq b.aN 0 with
      | true => Nat.ble (Nat.add b.c 1) 18446744073709551616
      | false => false
    | false => false) with
  | true => true
  | false =>
      match Nat.ble b.c 8589934592 with
      | true => match Nat.ble b.aI 5000 with | true => Nat.ble b.aN 10000 | false => false
      | false => false

private theorem fNatFitsOk_eq (b : NatB) : fNatFitsOk b = b.fitsOk := by
  apply Bool.eq_iff_iff.mpr
  simp only [fNatFitsOk, NatB.fitsOk, matchBool_or_true, matchBool_and_true, Bool.or_eq_true,
    Bool.and_eq_true, beq0_iff, fLe_raw, nat_add_eq, decide_eq_true_eq,
    show (2 : ℕ) ^ 64 = 18446744073709551616 from rfl,
    show (2 : ℕ) ^ 33 = 8589934592 from rfl]
  omega

private def fWorkJoin (a b : WorkP) : WorkP :=
  ⟨fMax a.c0 b.c0, fMax a.cM b.cM, fMax a.cOn b.cOn, fMax a.cOnM b.cOnM, fMax a.cOn2 b.cOn2,
   fMax a.cRo b.cRo, fMax a.cRoM b.cRoM, fMax a.cCap b.cCap, fMax a.cCapM b.cCapM⟩

private theorem fWorkJoin_eq (a b : WorkP) : fWorkJoin a b = a.join b := by
  unfold fWorkJoin WorkP.join; simp only [fMax_eq]

private def fWorkMulTag : FuelTag → WorkP → Option WorkP
  | .const k, p => some (fWorkSmul k p)
  | .kOn m c, p =>
      match Nat.beq p.cOnM 0 with
      | false => none
      | true =>
        match Nat.beq p.cOn2 0 with
        | false => none
        | true =>
          match Nat.beq p.cRo 0 with
          | false => none
          | true =>
            match Nat.beq p.cRoM 0 with
            | false => none
            | true =>
              match Nat.beq p.cCap 0 with
              | false => none
              | true =>
                match Nat.beq p.cCapM 0 with
                | false => none
                | true =>
                  some (fWorkAdd (fWorkSmul c p) ⟨0, 0, Nat.mul m p.c0, Nat.mul m p.cM, Nat.mul m p.cOn, 0, 0, 0, 0⟩)
  | .kRo m c, p =>
      match Nat.beq p.cOn 0 with
      | false => none
      | true =>
        match Nat.beq p.cOnM 0 with
        | false => none
        | true =>
          match Nat.beq p.cOn2 0 with
          | false => none
          | true =>
            match Nat.beq p.cRo 0 with
            | false => none
            | true =>
              match Nat.beq p.cRoM 0 with
              | false => none
              | true =>
                match Nat.beq p.cCap 0 with
                | false => none
                | true =>
                  match Nat.beq p.cCapM 0 with
                  | false => none
                  | true =>
                    some (fWorkAdd (fWorkSmul c p) ⟨0, 0, 0, 0, 0, Nat.mul m p.c0, Nat.mul m p.cM, 0, 0⟩)
  | .kCap, p =>
      match Nat.beq p.cOn 0 with
      | false => none
      | true =>
        match Nat.beq p.cOnM 0 with
        | false => none
        | true =>
          match Nat.beq p.cOn2 0 with
          | false => none
          | true =>
            match Nat.beq p.cRo 0 with
            | false => none
            | true =>
              match Nat.beq p.cRoM 0 with
              | false => none
              | true =>
                match Nat.beq p.cCap 0 with
                | false => none
                | true =>
                  match Nat.beq p.cCapM 0 with
                  | false => none
                  | true =>
                    some ⟨0, 0, 0, 0, 0, 0, 0, p.c0, p.cM⟩

private theorem fWorkMulTag_eq (tg : FuelTag) (p : WorkP) : fWorkMulTag tg p = WorkP.mulTag tg p := by
  cases tg with
  | const k => rfl
  | kOn m c | kRo m c =>
      unfold fWorkMulTag WorkP.mulTag
      simp only [matchBool_none, beq0_iff, fWorkAdd_eq, fWorkSmul_eq]
      split_ifs <;> first | rfl | (exfalso; simp_all)
  | kCap =>
      unfold fWorkMulTag WorkP.mulTag
      simp only [matchBool_none, beq0_iff]
      split_ifs <;> first | rfl | (exfalso; simp_all)

private def fPbIo (s : LinB) : LinB :=
  ⟨Nat.add (Nat.div (Nat.add s.c 62) 32) 1, Nat.div (Nat.add s.aM 31) 32⟩


private theorem match1_eq_ite {α : Type} {b c : Bool} (h : b = c) {v w : α} (hv : v = w) :
    (match (generalizing := false) b with | false => none | true => some v) = (if c = true then some w else none) := by
  subst h; subst hv; cases b <;> rfl

private theorem match1t_eq_ite {α : Type} {b c : Bool} (h : b = c) {v w : α} (hv : v = w) :
    (match (generalizing := false) b with | true => some v | false => none) = (if c = true then some w else none) := by
  subst h; subst hv; cases b <;> rfl

private theorem match2_eq_ite {α : Type} {b1 b2 c1 c2 : Bool} (h1 : b1 = c1) (h2 : b2 = c2) {v w : α} (hv : v = w) :
    (match (generalizing := false) b1 with | false => none | true => match (generalizing := false) b2 with | false => none | true => some v) =
    (if (c1 && c2) = true then some w else none) := by
  subst h1; subst h2; subst hv; cases b1 <;> cases b2 <;> rfl

private theorem match2_ite2 {α : Type} {b1 b2 c1 c2 : Bool} (h1 : b1 = c1) (h2 : b2 = c2) (v : α) :
    (match (generalizing := false) b1 with | false => none | true => match (generalizing := false) b2 with | false => none | true => some v) =
    (if c1 = true then if c2 = true then some v else none else none) := by
  subst h1; subst h2; cases b1 <;> cases b2 <;> rfl

private theorem match3_eq_ite {α : Type} {b1 b2 b3 c1 c2 c3 : Bool}
    (h1 : b1 = c1) (h2 : b2 = c2) (h3 : b3 = c3) (v : α) :
    (match (generalizing := false) b1 with | false => none | true => match (generalizing := false) b2 with | false => none | true => match (generalizing := false) b3 with | false => none | true => some v) =
    (if c1 = true then if (c2 && c3) = true then some v else none else none) := by
  subst h1; subst h2; subst h3; cases b1 <;> cases b2 <;> cases b3 <;> rfl


private def optB {α β : Type} : Option α → (α → Option β) → Option β
  | none, _ => none
  | some a, f => f a

private def bIf {α : Type} : Bool → α → α → α
  | true, t, _ => t
  | false, _, e => e


private theorem linFitsOk_const_true {c : ℕ} (hc : c ≤ 16777216) : LinB.fitsOk (LinB.const c) = true := by
  rw [← fLinFitsOk_eq]; simp only [fLinFitsOk, LinB.const, matchBool_and_true, fLe_raw]; exact ⟨hc, by omega⟩


private def fWpOkG (c0 cM cOn cOn2 cRo cCap : ℕ) (w : WorkP) : Bool :=
  match Nat.ble w.c0 c0 with
  | false => false
  | true =>
    match Nat.ble w.cM cM with
    | false => false
    | true =>
      match Nat.ble w.cOn cOn with
      | false => false
      | true =>
        match Nat.beq w.cOnM 0 with
        | false => false
        | true =>
          match Nat.ble w.cRo cRo with
          | false => false
          | true =>
            match Nat.ble w.cCap cCap with
            | false => false
            | true =>
              match Nat.ble w.cOn2 cOn2 with
              | false => false
              | true =>
                match Nat.beq w.cRoM 0 with | false => false | true => Nat.beq w.cCapM 0

private theorem fWpOkG_eq (c0 cM cOn cOn2 cRo cCap : ℕ) (w : WorkP) :
    fWpOkG c0 cM cOn cOn2 cRo cCap w = PqAuthRegimeArms.wpOkG c0 cM cOn cOn2 cRo cCap w := by
  apply Bool.eq_iff_iff.mpr
  simp only [fWpOkG, PqAuthRegimeArms.wpOkG, matchBool_and_true', Bool.and_eq_true,
    fLe_raw, beq0_iff, decide_eq_true_eq, beq_iff_eq, and_assoc]



-- Fast Atomic (`pqAtomicOps` / `SdComp`) caps, lits, and relational evaluator for `a1gRoQ_*` / `a1gRoRoot_*`
private noncomputable def exprLoopCapsAtAcc {Γ t} (e : Expr pqAtomicOps Γ t) : List ℕ → List ℕ :=
  @Expr.rec pqAtomicSig pqAtomicOps (fun _ _ _ => List ℕ → List ℕ)
    (fun _ acc => acc) (fun acc => acc) (fun _ acc => acc) (fun _ acc => acc)
    (fun _ _ fa fb acc => fa (fb acc)) (fun _ _ fa fb acc => fa (fb acc))
    (fun _ _ fa acc => fa acc) (fun _ _ fa acc => fa acc) (fun _ _ fa acc => fa acc)
    (fun _ _ fa fb acc => fa (fb acc)) (fun _ _ fa fb acc => fa (fb acc))
    (fun _ fa acc => fa acc) (fun _ _ fa fb acc => fa (fb acc))
    (fun _ _ _ fc fa fb acc => fc (fa (fb acc)))
    (fun _ _ fa fb acc => fa (fb acc)) (fun _ fa acc => fa acc) (fun _ fa acc => fa acc)
    (fun _ fa acc => fa acc) (fun _ fa acc => fa acc)
    (fun acc => acc) (fun _ fa acc => fa acc)
    (fun _ _ _ fe fn fs acc => fe (fn (fs acc)))
    (fun _ _ _ fe fl fr acc => fe (fl (fr acc)))
    (fun _ _ fa fb acc => fa (fb acc))
    (fun _ _ fa acc => fa acc)
    (fun acc => acc) (fun _ _ fa fb acc => fa (fb acc))
    (fun _ fa acc => fa acc) (fun _ _ fa fb acc => fa (fb acc))
    (fun K _ _ fa fb acc => K :: fa (fb acc))
    (fun K _ _ fa fb acc => K :: fa (fb acc))
    (fun K _ _ fa fb acc => K :: fa (fb acc))
    (fun K _ _ fa fb acc => K :: fa (fb acc))
    (fun K _ _ _ fl fz ff acc => K :: fl (fz (ff acc)))
    (fun _ fa acc => fa acc) (fun _ _ fm fi acc => fm (fi acc))
    (fun _ _ _ fm fi fv acc => fm (fi (fv acc)))
    Γ t e

private theorem exprLoopCaps_eq_acc : ∀ {Γ t} (e : Expr pqAtomicOps Γ t) (acc : List ℕ),
    exprLoopCaps e ++ acc = exprLoopCapsAtAcc e acc
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => rfl
  | _, _, .mulK _ a, acc | _, _, .divK _ a, acc | _, _, .modK _ a, acc | _, _, .not a, acc
  | _, _, .fst a, acc | _, _, .snd a, acc | _, _, .inl a, acc | _, _, .inr a, acc
  | _, _, .some a, acc | _, _, .op _ a, acc | _, _, .len a, acc | _, _, .tconst a, acc =>
      exprLoopCaps_eq_acc a acc
  | _, _, .add a b, acc | _, _, .sub a b, acc | _, _, .lt a b, acc | _, _, .eqN a b, acc
  | _, _, .and a b, acc | _, _, .pair a b, acc | _, _, .letE a b, acc | _, _, .cons a b, acc
  | _, _, .take a b, acc | _, _, .tget a b, acc =>
      (List.append_assoc _ _ _).trans ((congrArg (_ ++ ·) (exprLoopCaps_eq_acc b acc)).trans
        (exprLoopCaps_eq_acc a _))
  | _, _, .appendL _ a b, acc | _, _, .findB _ a b, acc | _, _, .anyB _ a b, acc
  | _, _, .mapB _ a b, acc =>
      congrArg (_ :: ·) ((List.append_assoc _ _ _).trans ((congrArg (_ ++ ·) (exprLoopCaps_eq_acc b acc)).trans
        (exprLoopCaps_eq_acc a _)))
  | _, _, .ite c a b, acc | _, _, .caseOpt c a b, acc | _, _, .caseSum c a b, acc
  | _, _, .tset c a b, acc =>
      (List.append_assoc _ _ _).trans ((congrArg (_ ++ ·) (exprLoopCaps_eq_acc b acc)).trans
        ((List.append_assoc _ _ _).trans ((congrArg (_ ++ ·) (exprLoopCaps_eq_acc a _)).trans
          (exprLoopCaps_eq_acc c _))))
  | _, _, .foldrB _ c a b, acc =>
      congrArg (_ :: ·) ((List.append_assoc _ _ _).trans ((congrArg (_ ++ ·) (exprLoopCaps_eq_acc b acc)).trans
        ((List.append_assoc _ _ _).trans ((congrArg (_ ++ ·) (exprLoopCaps_eq_acc a _)).trans
          (exprLoopCaps_eq_acc c _)))))

private noncomputable def compLoopCapsAtAcc {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ t} (c : Comp pqAtomicOps I Γ t) : List ℕ → List ℕ :=
  @Comp.rec pqAtomicSig _ _ pqAtomicOps I (fun _ _ _ => List ℕ → List ℕ)
    (fun e acc => exprLoopCapsAtAcc e acc)
    (fun _ _ fc fk acc => fc (fk acc))
    (fun e _ _ fc fd acc => exprLoopCapsAtAcc e (fc (fd acc)))
    (fun e _ _ fn fs acc => exprLoopCapsAtAcc e (fn (fs acc)))
    (fun e _ _ fl fr acc => exprLoopCapsAtAcc e (fl (fr acc)))
    (fun _ e acc => exprLoopCapsAtAcc e acc)
    (fun _ e acc => exprLoopCapsAtAcc e acc)
    (fun K e _ fbd acc => K :: exprLoopCapsAtAcc e (fbd acc))
    (fun K e _ fbd acc => K :: exprLoopCapsAtAcc e (fbd acc))
    (fun K e _ fbd acc => K :: exprLoopCapsAtAcc e (fbd acc))
    (fun K e _ fbd acc => K :: exprLoopCapsAtAcc e (fbd acc))
    (fun K l _ mk fp acc => K :: exprLoopCapsAtAcc l (fp (exprLoopCapsAtAcc mk acc)))
    (fun K l z _ ff acc => K :: exprLoopCapsAtAcc l (exprLoopCapsAtAcc z (ff acc)))
    Γ t c

private theorem compLoopCaps_eq_acc_aux {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T) :
    ∀ {Γ t} (c : Comp pqAtomicOps I Γ t) (acc : List ℕ),
      compLoopCaps I c ++ acc = compLoopCapsAtAcc c acc
  | _, _, .ret e, acc | _, _, .sample _ e, acc | _, _, .query _ e, acc => exprLoopCaps_eq_acc e acc
  | _, _, .bind c k, acc =>
      (List.append_assoc _ _ _).trans ((congrArg (_ ++ ·) (compLoopCaps_eq_acc_aux I k acc)).trans
        (compLoopCaps_eq_acc_aux I c _))
  | _, _, .ite e c d, acc | _, _, .caseOpt e c d, acc | _, _, .caseSum e c d, acc =>
      (List.append_assoc _ _ _).trans ((congrArg (_ ++ ·) (compLoopCaps_eq_acc_aux I d acc)).trans
        ((List.append_assoc _ _ _).trans ((congrArg (_ ++ ·) (compLoopCaps_eq_acc_aux I c _)).trans
          (exprLoopCaps_eq_acc e _))))
  | _, _, .iter _ e bd, acc | _, _, .findM _ e bd, acc | _, _, .anyM _ e bd, acc
  | _, _, .mapM _ e bd, acc =>
      congrArg (_ :: ·) ((List.append_assoc _ _ _).trans ((congrArg (_ ++ ·) (compLoopCaps_eq_acc_aux I bd acc)).trans
        (exprLoopCaps_eq_acc e _)))
  | _, _, .consumeFirstM _ l p mk, acc =>
      congrArg (_ :: ·) ((List.append_assoc _ _ _).trans ((congrArg (_ ++ ·) (exprLoopCaps_eq_acc mk acc)).trans
        ((List.append_assoc _ _ _).trans ((congrArg (_ ++ ·) (compLoopCaps_eq_acc_aux I p _)).trans
          (exprLoopCaps_eq_acc l _)))))
  | _, _, .foldM _ l z f, acc =>
      congrArg (_ :: ·) ((List.append_assoc _ _ _).trans ((congrArg (_ ++ ·) (compLoopCaps_eq_acc_aux I f acc)).trans
        ((List.append_assoc _ _ _).trans ((congrArg (_ ++ ·) (exprLoopCaps_eq_acc z _)).trans
          (exprLoopCaps_eq_acc l _)))))

private theorem compLoopCaps_eq_acc {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T)
    {Γ t} (c : Comp pqAtomicOps I Γ t) : compLoopCaps I c = compLoopCapsAtAcc c [] :=
  (List.append_nil _).symm.trans (compLoopCaps_eq_acc_aux I c [])

private noncomputable def exprLitsLeBAtFast (B : ℕ) {Γ t} (e : Expr pqAtomicOps Γ t) : Bool :=
  @Expr.rec pqAtomicSig pqAtomicOps (fun _ _ _ => Bool)
    (fun _ => true) true (fun _ => true) (fun n => Nat.ble n B)
    (fun _ _ a b => bAnd a b) (fun _ _ a b => bAnd a b)
    (fun k _ a => bAnd (Nat.ble k 1024) a)
    (fun k _ a => bAnd (Nat.ble k B) a) (fun k _ a => bAnd (Nat.ble k B) a)
    (fun _ _ a b => bAnd a b) (fun _ _ a b => bAnd a b)
    (fun _ a => a) (fun _ _ a b => bAnd a b)
    (fun _ _ _ c a b => bAnd c (bAnd a b))
    (fun _ _ a b => bAnd a b) (fun _ a => a) (fun _ a => a)
    (fun _ a => a) (fun _ a => a) true (fun _ a => a)
    (fun _ _ _ c a b => bAnd c (bAnd a b)) (fun _ _ _ c a b => bAnd c (bAnd a b))
    (fun _ _ a b => bAnd a b) (fun _ _ a => a)
    true (fun _ _ a b => bAnd a b) (fun _ a => a) (fun _ _ a b => bAnd a b)
    (fun _ _ _ a b => bAnd a b) (fun _ _ _ a b => bAnd a b)
    (fun _ _ _ a b => bAnd a b) (fun _ _ _ a b => bAnd a b)
    (fun _ _ _ _ c a b => bAnd c (bAnd a b))
    (fun _ a => a) (fun _ _ a b => bAnd a b) (fun _ _ _ c a b => bAnd c (bAnd a b))
    Γ t e

private theorem exprLitsLeB_eq_fast (B : ℕ) : ∀ {Γ t} (e : Expr pqAtomicOps Γ t),
    exprLitsLeB B e = exprLitsLeBAtFast B e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .none | _, _, .nil => rfl
  | _, _, .nat n => decide_le_eq_ble n B
  | _, _, .not a | _, _, .some a | _, _, .inl a | _, _, .inr a | _, _, .fst a | _, _, .snd a
  | _, _, .len a | _, _, .op _ a | _, _, .tconst a => exprLitsLeB_eq_fast B a
  | _, _, .mulK k a => (congrArg₂ (· && ·) (decide_le_eq_ble k 1024) (exprLitsLeB_eq_fast B a)).trans (bAnd_eq _ _).symm
  | _, _, .divK k a | _, _, .modK k a => (congrArg₂ (· && ·) (decide_le_eq_ble k B) (exprLitsLeB_eq_fast B a)).trans (bAnd_eq _ _).symm
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .letE a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b
  | _, _, .appendL _ a b | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b =>
      (congrArg₂ (· && ·) (exprLitsLeB_eq_fast B a) (exprLitsLeB_eq_fast B b)).trans (bAnd_eq _ _).symm
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b
  | _, _, .foldrB _ c a b =>
      (Bool.and_assoc _ _ _).trans ((congrArg₂ (· && ·) (exprLitsLeB_eq_fast B c)
        ((congrArg₂ (· && ·) (exprLitsLeB_eq_fast B a) (exprLitsLeB_eq_fast B b)).trans (bAnd_eq _ _).symm)).trans (bAnd_eq _ _).symm)

private def atSmpLitsLeB (B : ℕ) : (_root_.ReductionDsl.atomicBaseSamplers 0 Empty).Samp → Bool
  | .index n => Nat.ble n B
  | _ => true

private noncomputable def compLitsLeBSdFast (B : ℕ) {Γ t} (c : SdComp Γ t) : Bool :=
  @Comp.rec pqAtomicSig _ _ pqAtomicOps SdI (fun _ _ _ => Bool)
    (fun e => exprLitsLeBAtFast B e)
    (fun _ _ a b => bAnd a b)
    (fun e _ _ a b => bAnd (exprLitsLeBAtFast B e) (bAnd a b))
    (fun e _ _ a b => bAnd (exprLitsLeBAtFast B e) (bAnd a b))
    (fun e _ _ a b => bAnd (exprLitsLeBAtFast B e) (bAnd a b))
    (fun sm e => bAnd (atSmpLitsLeB B sm) (exprLitsLeBAtFast B e))
    (fun _ e => exprLitsLeBAtFast B e)
    (fun _ e _ a => bAnd (exprLitsLeBAtFast B e) a)
    (fun _ e _ a => bAnd (exprLitsLeBAtFast B e) a)
    (fun _ e _ a => bAnd (exprLitsLeBAtFast B e) a)
    (fun _ e _ a => bAnd (exprLitsLeBAtFast B e) a)
    (fun _ l _ mk a => bAnd (exprLitsLeBAtFast B l) (bAnd a (exprLitsLeBAtFast B mk)))
    (fun _ l z _ a => bAnd (exprLitsLeBAtFast B l) (bAnd (exprLitsLeBAtFast B z) a))
    Γ t c

private theorem compLitsLeBI_sd_eq_fast (B : ℕ) : ∀ {Γ t} (c : SdComp Γ t),
    compLitsLeBI SdI rfl B c = compLitsLeBSdFast B c
  | _, _, .ret e | _, _, .query _ e => exprLitsLeB_eq_fast B e
  | _, _, .sample sm e => by
      cases sm with
      | index n => exact (congrArg₂ (· && ·) (decide_le_eq_ble n B) (exprLitsLeB_eq_fast B e)).trans (bAnd_eq _ _).symm
      | bool | base _ => exact (congrArg (true && ·) (exprLitsLeB_eq_fast B e)).trans (bAnd_eq _ _).symm
  | _, _, .bind c k =>
      (congrArg₂ (· && ·) (compLitsLeBI_sd_eq_fast B c) (compLitsLeBI_sd_eq_fast B k)).trans (bAnd_eq _ _).symm
  | _, _, .ite e c d | _, _, .caseOpt e c d | _, _, .caseSum e c d =>
      (Bool.and_assoc _ _ _).trans ((congrArg₂ (· && ·) (exprLitsLeB_eq_fast B e)
        ((congrArg₂ (· && ·) (compLitsLeBI_sd_eq_fast B c) (compLitsLeBI_sd_eq_fast B d)).trans (bAnd_eq _ _).symm)).trans (bAnd_eq _ _).symm)
  | _, _, .iter _ e bd | _, _, .findM _ e bd | _, _, .anyM _ e bd | _, _, .mapM _ e bd =>
      (congrArg₂ (· && ·) (exprLitsLeB_eq_fast B e) (compLitsLeBI_sd_eq_fast B bd)).trans (bAnd_eq _ _).symm
  | _, _, .consumeFirstM _ l p mk =>
      (Bool.and_assoc _ _ _).trans ((congrArg₂ (· && ·) (exprLitsLeB_eq_fast B l)
        ((congrArg₂ (· && ·) (compLitsLeBI_sd_eq_fast B p) (exprLitsLeB_eq_fast B mk)).trans (bAnd_eq _ _).symm)).trans (bAnd_eq _ _).symm)
  | _, _, .foldM _ l z f =>
      (Bool.and_assoc _ _ _).trans ((congrArg₂ (· && ·) (exprLitsLeB_eq_fast B l)
        ((congrArg₂ (· && ·) (exprLitsLeB_eq_fast B z) (compLitsLeBI_sd_eq_fast B f)).trans (bAnd_eq _ _).symm)).trans (bAnd_eq _ _).symm)

private noncomputable def aBot (t : SdT) : RShp t :=
  @Ty.rec pqAtomicSig RShp
    (fun b => match b with
      | .pbytes _ => LinB.const 0 | .bytes _ => LinB.const 0
      | .pu32 | .u8 | .u32 | .u64 | .bv128 | .bv256 | .bv512 | .fin _ | .pk | .idKey | .plain
      | .pt | .ghostSt | .binSt => ())
    () BoolAbs.bot (NatB.const 0)
    (fun _ r => (OptTag.bot, r)) (fun _ _ r1 r2 => (r1, r2))
    (fun _ _ r1 r2 => (SumTag.bot, r1, r2)) (fun _ r => (NatB.const 0, r)) (fun _ r => r) t

private theorem aBot_eq (t : SdT) : aBot t = RShp.bot t := by
  induction t with
  | base b => cases b <;> rfl
  | unit | bool | nat => rfl
  | opt _ ih => exact Prod.ext rfl ih
  | prod _ _ ih1 ih2 => exact Prod.ext ih1 ih2
  | sum _ _ ih1 ih2 => exact Prod.ext rfl (Prod.ext ih1 ih2)
  | list _ ih => exact Prod.ext rfl ih
  | tbl _ ih => exact ih

private noncomputable def aJoinF (t : SdT) : RShp t → RShp t → RShp t :=
  @Ty.rec pqAtomicSig (fun t => RShp t → RShp t → RShp t)
    (fun b => match b with
      | .pbytes _ => fLinJoin | .bytes _ => fLinJoin
      | .pu32 | .u8 | .u32 | .u64 | .bv128 | .bv256 | .bv512 | .fin _ | .pk | .idKey | .plain
      | .pt | .ghostSt | .binSt => fun _ _ => ())
    (fun _ _ => ()) BoolAbs.join fNatJoin
    (fun _ r a b => (OptTag.join a.1 b.1, r a.2 b.2))
    (fun _ _ r1 r2 a b => (r1 a.1 b.1, r2 a.2 b.2))
    (fun _ _ r1 r2 a b => (SumTag.join a.1 b.1, r1 a.2.1 b.2.1, r2 a.2.2 b.2.2))
    (fun _ r a b => (fNatJoin a.1 b.1, r a.2 b.2)) (fun _ r => r) t

private theorem aJoinF_eq (t : SdT) (a b : RShp t) : aJoinF t a b = RShp.join t a b := by
  induction t with
  | base s => cases s with | pbytes _ | bytes _ => exact fLinJoin_eq a b | _ => rfl
  | unit | bool => rfl
  | nat => exact fNatJoin_eq a b
  | opt _ ih => exact Prod.ext rfl (ih a.2 b.2)
  | prod _ _ ih1 ih2 => exact Prod.ext (ih1 a.1 b.1) (ih2 a.2 b.2)
  | sum _ _ ih1 ih2 => exact Prod.ext rfl (Prod.ext (ih1 a.2.1 b.2.1) (ih2 a.2.2 b.2.2))
  | list _ ih => exact Prod.ext (fNatJoin_eq a.1 b.1) (ih a.2 b.2)
  | tbl _ ih => exact ih a b

private noncomputable def aLeF (t : SdT) : RShp t → RShp t → Bool :=
  @Ty.rec pqAtomicSig (fun t => RShp t → RShp t → Bool)
    (fun b => match b with
      | .pbytes _ => fLinLe | .bytes _ => fLinLe
      | .pu32 | .u8 | .u32 | .u64 | .bv128 | .bv256 | .bv512 | .fin _ | .pk | .idKey | .plain
      | .pt | .ghostSt | .binSt => fun _ _ => true)
    (fun _ _ => true) PqAuthRegimeDomain.boolLeB fNatLe
    (fun _ r a b => bAnd (PqAuthRegimeDomain.optLeB a.1 b.1) (r a.2 b.2))
    (fun _ _ r1 r2 a b => bAnd (r1 a.1 b.1) (r2 a.2 b.2))
    (fun _ _ r1 r2 a b => bAnd (PqAuthRegimeDomain.sumLeB a.1 b.1) (bAnd (r1 a.2.1 b.2.1) (r2 a.2.2 b.2.2)))
    (fun _ r a b => bAnd (fNatLe a.1 b.1) (r a.2 b.2)) (fun _ r => r) t

private theorem aLeF_eq (t : SdT) (a b : RShp t) : aLeF t a b = RShp.le t a b := by
  induction t with
  | base s => cases s with | pbytes _ | bytes _ => exact fLinLe_eq a b | _ => rfl
  | unit | bool => rfl
  | nat => exact fNatLe_eq a b
  | opt _ ih => exact (bAnd_eq _ _).trans (congrArg (_ && ·) (ih a.2 b.2))
  | prod _ _ ih1 ih2 => exact (bAnd_eq _ _).trans (congrArg₂ (· && ·) (ih1 a.1 b.1) (ih2 a.2 b.2))
  | sum _ _ ih1 ih2 =>
      exact (bAnd_eq _ _).trans ((congrArg (_ && ·) ((bAnd_eq _ _).trans
        (congrArg₂ (· && ·) (ih1 a.2.1 b.2.1) (ih2 a.2.2 b.2.2)))).trans (Bool.and_assoc _ _ _).symm)
  | list _ ih => exact (bAnd_eq _ _).trans (congrArg₂ (· && ·) (fNatLe_eq a.1 b.1) (ih a.2 b.2))
  | tbl _ ih => exact ih a b

private noncomputable def aLeStepF (t : SdT) : RShp t → RShp t → Bool :=
  @Ty.rec pqAtomicSig (fun t => RShp t → RShp t → Bool)
    (fun b => match b with
      | .pbytes _ => fLinLe | .bytes _ => fLinLe
      | .pu32 | .u8 | .u32 | .u64 | .bv128 | .bv256 | .bv512 | .fin _ | .pk | .idKey | .plain
      | .pt | .ghostSt | .binSt => fun _ _ => true)
    (fun _ _ => true) PqAuthRegimeDomain.boolLeB fNatLeStep
    (fun _ r a b => bAnd (PqAuthRegimeDomain.optLeB a.1 b.1) (r a.2 b.2))
    (fun _ _ r1 r2 a b => bAnd (r1 a.1 b.1) (r2 a.2 b.2))
    (fun _ _ r1 r2 a b => bAnd (PqAuthRegimeDomain.sumLeB a.1 b.1) (bAnd (r1 a.2.1 b.2.1) (r2 a.2.2 b.2.2)))
    (fun _ r a b => bAnd (fNatLeStep a.1 b.1) (r a.2 b.2)) (fun _ r => r) t

private theorem aLeStepF_eq (t : SdT) (a b : RShp t) : aLeStepF t a b = RShp.leStep t a b := by
  induction t with
  | base s => cases s with | pbytes _ | bytes _ => exact fLinLe_eq a b | _ => rfl
  | unit | bool => rfl
  | nat => exact fNatLeStep_eq a b
  | opt _ ih => exact (bAnd_eq _ _).trans (congrArg (_ && ·) (ih a.2 b.2))
  | prod _ _ ih1 ih2 => exact (bAnd_eq _ _).trans (congrArg₂ (· && ·) (ih1 a.1 b.1) (ih2 a.2 b.2))
  | sum _ _ ih1 ih2 =>
      exact (bAnd_eq _ _).trans ((congrArg (_ && ·) ((bAnd_eq _ _).trans
        (congrArg₂ (· && ·) (ih1 a.2.1 b.2.1) (ih2 a.2.2 b.2.2)))).trans (Bool.and_assoc _ _ _).symm)
  | list _ ih => exact (bAnd_eq _ _).trans (congrArg₂ (· && ·) (fNatLeStep_eq a.1 b.1) (ih a.2 b.2))
  | tbl _ ih => exact ih a b

private noncomputable def aBumpI (k : ℕ) (t : SdT) : RShp t → RShp t :=
  @Ty.rec pqAtomicSig (fun t => RShp t → RShp t)
    (fun _ => id) id id (NatB.bumpI k)
    (fun _ r a => (a.1, r a.2)) (fun _ _ r1 r2 a => (r1 a.1, r2 a.2))
    (fun _ _ r1 r2 a => (a.1, r1 a.2.1, r2 a.2.2)) (fun _ r a => (NatB.bumpI k a.1, r a.2)) (fun _ r => r) t

private theorem aBumpI_eq (k : ℕ) (t : SdT) (a : RShp t) : aBumpI k t a = RShp.bumpI k t a := by
  induction t with
  | base _ | unit | bool | nat => rfl
  | opt _ ih => exact Prod.ext rfl (ih a.2)
  | prod _ _ ih1 ih2 => exact Prod.ext (ih1 a.1) (ih2 a.2)
  | sum _ _ ih1 ih2 => exact Prod.ext rfl (Prod.ext (ih1 a.2.1) (ih2 a.2.2))
  | list _ ih => exact Prod.ext rfl (ih a.2)
  | tbl _ ih => exact ih a

private noncomputable def aBumpDiffF (t : SdT) : RShp t → RShp t → RShp t :=
  @Ty.rec pqAtomicSig (fun t => RShp t → RShp t → RShp t)
    (fun _ _ a => a) (fun _ a => a) (fun _ a => a) fNatBumpDiff
    (fun _ r s a => (a.1, r s.2 a.2)) (fun _ _ r1 r2 s a => (r1 s.1 a.1, r2 s.2 a.2))
    (fun _ _ r1 r2 s a => (a.1, r1 s.2.1 a.2.1, r2 s.2.2 a.2.2))
    (fun _ r s a => (fNatBumpDiff s.1 a.1, r s.2 a.2)) (fun _ r => r) t

private theorem aBumpDiffF_eq (t : SdT) (s a : RShp t) : aBumpDiffF t s a = RShp.bumpDiff t s a := by
  induction t with
  | base _ | unit | bool => rfl
  | nat => exact fNatBumpDiff_eq s a
  | opt _ ih => exact Prod.ext rfl (ih s.2 a.2)
  | prod _ _ ih1 ih2 => exact Prod.ext (ih1 s.1 a.1) (ih2 s.2 a.2)
  | sum _ _ ih1 ih2 => exact Prod.ext rfl (Prod.ext (ih1 s.2.1 a.2.1) (ih2 s.2.2 a.2.2))
  | list _ ih => exact Prod.ext (fNatBumpDiff_eq s.1 a.1) (ih s.2 a.2)
  | tbl _ ih => exact ih s a

private noncomputable def aCollapseI (tg : FuelTag) (t : SdT) : RShp t → RShp t :=
  @Ty.rec pqAtomicSig (fun t => RShp t → RShp t)
    (fun _ => id) id id (FuelTag.collapseI tg)
    (fun _ r a => (a.1, r a.2)) (fun _ _ r1 r2 a => (r1 a.1, r2 a.2))
    (fun _ _ r1 r2 a => (a.1, r1 a.2.1, r2 a.2.2)) (fun _ r a => (FuelTag.collapseI tg a.1, r a.2))
    (fun _ r => r) t

private theorem aCollapseI_eq (tg : FuelTag) (t : SdT) (a : RShp t) :
    aCollapseI tg t a = RShp.collapseI tg t a := by
  induction t with
  | base _ | unit | bool | nat => rfl
  | opt _ ih => exact Prod.ext rfl (ih a.2)
  | prod _ _ ih1 ih2 => exact Prod.ext (ih1 a.1) (ih2 a.2)
  | sum _ _ ih1 ih2 => exact Prod.ext rfl (Prod.ext (ih1 a.2.1) (ih2 a.2.2))
  | list _ ih => exact Prod.ext rfl (ih a.2)
  | tbl _ ih => exact ih a

private noncomputable def aNoI (t : SdT) : RShp t → Bool :=
  @Ty.rec pqAtomicSig (fun t => RShp t → Bool)
    (fun _ _ => true) (fun _ => true) (fun _ => true) (fun a => Nat.beq a.aI 0)
    (fun _ r a => r a.2) (fun _ _ r1 r2 a => bAnd (r1 a.1) (r2 a.2))
    (fun _ _ r1 r2 a => bAnd (r1 a.2.1) (r2 a.2.2))
    (fun _ r a => bAnd (Nat.beq a.1.aI 0) (r a.2)) (fun _ r => r) t

private theorem aNoI_eq (t : SdT) (a : RShp t) :
    aNoI t a = RShp.le t a (RShp.collapseI (.const 0) t a) := by
  rw [← aCollapseI_eq, ← aLeF_eq]
  induction t with
  | base s =>
      cases s with
      | pbytes _ | bytes _ =>
          dsimp only [aNoI, aLeF, aCollapseI, id]; symm; rw [fLinLe_eq]
          simp only [LinB.le, le_refl, decide_true, Bool.and_self]
      | _ => rfl
  | unit => rfl
  | bool => cases a <;> rfl
  | nat =>
      dsimp only [aNoI, aLeF]; apply Bool.eq_iff_iff.mpr
      simp only [aCollapseI, FuelTag.collapseI, fNatLe, matchBool_and_true, beq0_iff, fLe_raw]; omega
  | opt _ ih =>
      have h : PqAuthRegimeDomain.optLeB a.1 a.1 = true := by cases a.1 <;> rfl
      exact (ih a.2).trans (by change _ = bAnd (PqAuthRegimeDomain.optLeB a.1 a.1) _; rw [h]; rfl)
  | prod _ _ ih1 ih2 => exact congrArg₂ bAnd (ih1 a.1) (ih2 a.2)
  | sum _ _ ih1 ih2 =>
      have h : PqAuthRegimeDomain.sumLeB a.1 a.1 = true := by cases a.1 <;> rfl
      exact (congrArg₂ bAnd (ih1 a.2.1) (ih2 a.2.2)).trans
        (by change _ = bAnd (PqAuthRegimeDomain.sumLeB a.1 a.1) _; rw [h]; rfl)
  | list _ ih =>
      have h : Nat.beq a.1.aI 0 = fNatLe a.1 (FuelTag.collapseI (.const 0) a.1) := by
        apply Bool.eq_iff_iff.mpr
        simp only [FuelTag.collapseI, fNatLe, matchBool_and_true, beq0_iff, fLe_raw]; omega
      exact congrArg₂ bAnd h (ih a.2)
  | tbl _ ih => exact ih a

@[reducible] private noncomputable def FAtEnv : List SdT → Type
  | [] => Unit
  | t :: Γ => RShp t × FAtEnv Γ

private noncomputable def fAtEnvGet {Γ : List SdT} {t : SdT} (v : Var Γ t) : FAtEnv Γ → RShp t :=
  @Var.rec pqAtomicSig (fun Γ t _ => FAtEnv Γ → RShp t) (fun ε => ε.1) (fun _ r ε => r ε.2) Γ t v

private noncomputable def fAtEnvOfREnv : ∀ {Γ : List SdT}, REnv Γ → FAtEnv Γ
  | [], .nil => ()
  | _ :: _, .cons a ε => (a, fAtEnvOfREnv ε)

private theorem fAtEnvGet_ofREnv : ∀ {Γ : List SdT} {t : SdT} (ε : REnv Γ) (v : Var Γ t),
    fAtEnvGet v (fAtEnvOfREnv ε) = ε.get v
  | _ :: _, _, .cons _ _, .zero => rfl
  | _ :: _, _, .cons _ ε, .succ v => fAtEnvGet_ofREnv ε v

private noncomputable def fAtEnvNoI : ∀ {Γ : List SdT}, FAtEnv Γ → Bool
  | [], _ => true
  | t :: _, (a, ε) => bAnd (aNoI t a) (fAtEnvNoI ε)

private theorem fAtEnvNoI_ofREnv : ∀ {Γ : List SdT} (ε : REnv Γ), fAtEnvNoI (fAtEnvOfREnv ε) = ε.noI
  | [], .nil => rfl
  | t :: _, .cons a ε =>
      (bAnd_eq _ _).trans (congrArg₂ (· && ·) (aNoI_eq t a) (fAtEnvNoI_ofREnv ε))

private noncomputable def evalAtExprFast (litNat : Bool) {Γ : List SdT} {t : SdT}
    (e : Expr pqAtomicOps Γ t) : List FuelTag → FAtEnv Γ → Option (RShp t × WorkP × List FuelTag) :=
  @Expr.rec pqAtomicSig pqAtomicOps
    (fun Γ t _ => List FuelTag → FAtEnv Γ → Option (RShp t × WorkP × List FuelTag))
    (fun v ts ε => some (fAtEnvGet v ε, WorkP.zero, ts))
    (fun ts _ => some ((), WorkP.zero, ts))
    (fun b ts _ => some (BoolAbs.ofBool b, WorkP.zero, ts))
    (fun k ts _ =>
      some (bIf litNat (bIf (Nat.ble k 1024) ⟨k, 0, 0⟩ NatB.ofN) NatB.ofN, WorkP.zero, ts))
    (fun _ _ fa fb ts ε => optB (fa ts ε) fun ra => optB (fb ra.2.2 ε) fun rb =>
      let s := fNatAdd ra.1 rb.1
      bIf (fNatFitsOk s) (some (s, fWorkAdd ra.2.1 rb.2.1, rb.2.2)) none)
    (fun _ _ fa fb ts ε => optB (fa ts ε) fun ra => optB (fb ra.2.2 ε) fun rb =>
      some (ra.1, fWorkAdd ra.2.1 rb.2.1, rb.2.2))
    (fun _ _ fa ts ε => optB (fa ts ε) fun ra =>
      let s := fNatSmul 1024 ra.1
      bIf (fNatFitsOk s) (some (s, ra.2.1, ra.2.2)) none)
    (fun _ _ fa ts ε => fa ts ε)
    (fun _ _ fa ts ε => fa ts ε)
    (fun _ _ fa fb ts ε => optB (fa ts ε) fun ra => optB (fb ra.2.2 ε) fun rb =>
      some (BoolAbs.top, fWorkAdd ra.2.1 rb.2.1, rb.2.2))
    (fun _ _ fa fb ts ε => optB (fa ts ε) fun ra => optB (fb ra.2.2 ε) fun rb =>
      some (BoolAbs.top, fWorkAdd ra.2.1 rb.2.1, rb.2.2))
    (fun _ fa ts ε => optB (fa ts ε) fun ra => some (BoolAbs.not ra.1, ra.2.1, ra.2.2))
    (fun _ _ fa fb ts ε => optB (fa ts ε) fun ra => optB (fb ra.2.2 ε) fun rb =>
      some (BoolAbs.and ra.1 rb.1, fWorkAdd ra.2.1 rb.2.1, rb.2.2))
    (fun {_ t} _ _ _ fc fa fb ts ε => optB (fc ts ε) fun rc => optB (fa rc.2.2 ε) fun ra =>
      optB (fb ra.2.2 ε) fun rb => match rc.1 with
        | BoolAbs.bot => some (aBot t, rc.2.1, rb.2.2)
        | _ => some (aJoinF t ra.1 rb.1, fWorkAdd rc.2.1 (fWorkJoin ra.2.1 rb.2.1), rb.2.2))
    (fun _ _ fa fb ts ε => optB (fa ts ε) fun ra => optB (fb ra.2.2 ε) fun rb =>
      some ((ra.1, rb.1), fWorkAdd ra.2.1 rb.2.1, rb.2.2))
    (fun _ fa ts ε => optB (fa ts ε) fun ra => some (ra.1.1, ra.2.1, ra.2.2))
    (fun _ fa ts ε => optB (fa ts ε) fun ra => some (ra.1.2, ra.2.1, ra.2.2))
    (fun {_ _ u} _ fa ts ε => optB (fa ts ε) fun ra => some ((SumTag.inl, ra.1, aBot u), ra.2.1, ra.2.2))
    (fun {_ t _} _ fa ts ε => optB (fa ts ε) fun ra => some ((SumTag.inr, aBot t, ra.1), ra.2.1, ra.2.2))
    (fun {_ t} ts _ => some ((.none, aBot t), WorkP.zero, ts))
    (fun _ fa ts ε => optB (fa ts ε) fun ra => some ((OptTag.some, ra.1), ra.2.1, ra.2.2))
    (fun {_ _ u} _ _ _ fe fn fs ts ε => optB (fe ts ε) fun re => optB (fn re.2.2 ε) fun rn =>
      optB (fs rn.2.2 (re.1.2, ε)) fun rs => match re.1.1 with
        | .bot => some (aBot u, re.2.1, rs.2.2)
        | .none => some (rn.1, fWorkAdd re.2.1 rn.2.1, rs.2.2)
        | .some => some (rs.1, fWorkAdd re.2.1 rs.2.1, rs.2.2)
        | .any => some (aJoinF u rn.1 rs.1, fWorkAdd re.2.1 (fWorkJoin rn.2.1 rs.2.1), rs.2.2))
    (fun {_ _ _ v} _ _ _ fe fl fr ts ε => optB (fe ts ε) fun re => optB (fl re.2.2 (re.1.2.1, ε)) fun rl =>
      optB (fr rl.2.2 (re.1.2.2, ε)) fun rr => match re.1.1 with
        | .bot => some (aBot v, re.2.1, rr.2.2)
        | .inl => some (rl.1, fWorkAdd re.2.1 rl.2.1, rr.2.2)
        | .inr => some (rr.1, fWorkAdd re.2.1 rr.2.1, rr.2.2)
        | .any => some (aJoinF v rl.1 rr.1, fWorkAdd re.2.1 (fWorkJoin rl.2.1 rr.2.1), rr.2.2))
    (fun _ _ fa fb ts ε => optB (fa ts ε) fun ra => optB (fb ra.2.2 (ra.1, ε)) fun rb =>
      some (rb.1, fWorkAdd ra.2.1 rb.2.1, rb.2.2))
    (fun o _ fa ts ε => optB (fa ts ε) fun ra => optB (pqOpEval o ra.1) fun ro =>
      some (ro.1, fWorkAdd ra.2.1 ro.2, ra.2.2))
    (fun {_ t} ts _ => some ((⟨0, 0, 0⟩, aBot t), WorkP.zero, ts))
    (fun {_ t} _ _ fx fl ts ε => optB (fx ts ε) fun rx => optB (fl rx.2.2 ε) fun rl =>
      let ll' : NatB := ⟨Nat.add rl.1.1.c 1, rl.1.1.aI, rl.1.1.aN⟩
      bIf (fNatFitsOk ll') (some ((ll', aJoinF t rx.1 rl.1.2), fWorkAdd rx.2.1 rl.2.1, rl.2.2)) none)
    (fun _ fl ts ε => optB (fl ts ε) fun rl => some (rl.1.1, rl.2.1, rl.2.2))
    (fun _ _ fn fl ts ε => optB (fn ts ε) fun rn => optB (fl rn.2.2 ε) fun rl =>
      some (rl.1, fWorkAdd rn.2.1 rl.2.1, rl.2.2))
    (fun {_ t} _ _ _ fa fb ts ε => match ts with
      | [] => none
      | tg :: ts0 => optB (fa ts0 ε) fun ra => optB (fb ra.2.2 ε) fun rb =>
          some ((tg.toNatB, aJoinF t ra.1.2 rb.1.2), fWorkAdd ra.2.1 rb.2.1, rb.2.2))
    (fun _ _ _ fl fp ts ε => match ts with
      | [] => none
      | tg :: ts0 => optB (fl ts0 ε) fun rl => optB (fp rl.2.2 (rl.1.2, ε)) fun rp =>
          optB (fWorkMulTag tg rp.2.1) fun wt => some ((OptTag.any, rl.1.2), fWorkAdd rl.2.1 wt, rp.2.2))
    (fun _ _ _ fl fp ts ε => match ts with
      | [] => none
      | tg :: ts0 => optB (fl ts0 ε) fun rl => optB (fp rl.2.2 (rl.1.2, ε)) fun rp =>
          optB (fWorkMulTag tg rp.2.1) fun wt => some (BoolAbs.top, fWorkAdd rl.2.1 wt, rp.2.2))
    (fun _ _ _ fl ff ts ε => match ts with
      | [] => none
      | tg :: ts0 => optB (fl ts0 ε) fun rl => optB (ff rl.2.2 (rl.1.2, ε)) fun rf =>
          optB (fWorkMulTag tg rf.2.1) fun wt => some ((rl.1.1, rf.1), fWorkAdd rl.2.1 wt, rf.2.2))
    (fun {_ _ u} _ _ _ _ fl fz ff ts ε => match ts with
      | [] => none
      | tg :: ts0 => optB (fl ts0 ε) fun rl => optB (fz rl.2.2 ε) fun rz =>
          optB (ff rz.2.2 (rl.1.2, rz.1, ε)) fun rf1 =>
            bIf (aLeF u rf1.1 rz.1)
              (optB (fWorkMulTag tg rf1.2.1) fun wt => some (rz.1, fWorkAdd (fWorkAdd rl.2.1 rz.2.1) wt, rf1.2.2))
              (let inv0 := aJoinF u rz.1 rf1.1
               optB (ff rz.2.2 (rl.1.2, inv0, ε)) fun rf2 =>
                 bIf (aLeF u rf2.1 inv0)
                   (optB (fWorkMulTag tg rf2.2.1) fun wt => some (inv0, fWorkAdd (fWorkAdd rl.2.1 rz.2.1) wt, rf1.2.2))
                   (bIf (fAtEnvNoI (Γ := _ :: _) (rl.1.2, ε))
                     (let invI := aBumpDiffF u rf2.1 inv0
                      optB (ff rz.2.2 (rl.1.2, invI, ε)) fun rf3 =>
                        bIf (aLeStepF u rf3.1 invI)
                          (optB (fWorkMulTag tg rf3.2.1) fun wt =>
                            some (aCollapseI tg u invI, fWorkAdd (fWorkAdd rl.2.1 rz.2.1) wt, rf1.2.2))
                          none)
                     none)))
    (fun _ fa ts ε => fa ts ε)
    (fun _ _ fm fi ts ε => optB (fm ts ε) fun rm => optB (fi rm.2.2 ε) fun ri =>
      some (rm.1, fWorkAdd rm.2.1 ri.2.1, ri.2.2))
    (fun {_ t} _ _ _ fm fi fv ts ε => optB (fm ts ε) fun rm => optB (fi rm.2.2 ε) fun ri =>
      optB (fv ri.2.2 ε) fun rv => some (aJoinF t rm.1 rv.1, fWorkAdd (fWorkAdd rm.2.1 ri.2.1) rv.2.1, rv.2.2))
    Γ t e

private theorem optB_eq_bind {α β : Type} {x y : Option α} (h : x = y)
    {k₁ k₂ : α → Option β} (hk : ∀ a, k₁ a = k₂ a) : optB x k₁ = (y >>= k₂) := by
  subst h; cases x with | none => rfl | some a => exact hk a

private theorem bIf_eq_ite {α : Type} {c1 c2 : Bool} (hc : c1 = c2) {t1 t2 e1 e2 : α}
    (ht : t1 = t2) (he : e1 = e2) : bIf c1 t1 e1 = (if c2 = true then t2 else e2) := by
  subst hc; subst ht; subst he; cases c1 <;> rfl

private theorem evalAtExprFast_eq (litNat : Bool) {Γ : List SdT} {t : SdT}
    (e : Expr pqAtomicOps Γ t) (ts : List FuelTag) (ε : REnv Γ) :
    evalAtExprFast litNat e ts (fAtEnvOfREnv ε) = evalExprR litNat ts ε e := by
  induction e generalizing ts with
  | var v => exact congrArg (fun x => some (x, WorkP.zero, ts)) (fAtEnvGet_ofREnv ε v)
  | unit | bool _ => rfl
  | none => exact congrArg (fun x => some ((OptTag.none, x), WorkP.zero, ts)) (aBot_eq _)
  | nil => exact congrArg (fun x => some ((NatB.const 0, x), WorkP.zero, ts)) (aBot_eq _)
  | nat k =>
      dsimp only [evalAtExprFast, evalExprR]
      cases litNat
      · rfl
      · by_cases h : k ≤ 1024
        · simp only [bIf, Nat.ble_eq.mpr h, h, ↓reduceIte, NatB.const]
        · have hf : k.ble 1024 = false := by cases hb : k.ble 1024; rfl; exact absurd (Nat.ble_eq.mp hb) h
          simp only [bIf, hf, h, ↓reduceIte]
  | divK _ _ ih | modK _ _ ih | tconst _ ih => exact ih ts ε
  | not _ ih | fst _ ih | snd _ ih | some _ ih | len _ ih =>
      exact optB_eq_bind (ih ts ε) fun _ => rfl
  | inl _ ih => exact optB_eq_bind (ih ts ε) fun _ => by simp only [aBot_eq]
  | inr _ ih => exact optB_eq_bind (ih ts ε) fun _ => by simp only [aBot_eq]
  | mulK _ _ ih =>
      exact optB_eq_bind (ih ts ε) fun ⟨sa, _, _⟩ => bIf_eq_ite (fNatFitsOk_eq (sa.smul 1024)) rfl rfl
  | op o _ ih =>
      exact optB_eq_bind (ih ts ε) fun ⟨sa, _, _⟩ => optB_eq_bind rfl fun _ => rfl
  | add _ _ iha ihb =>
      exact optB_eq_bind (iha ts ε) fun ⟨sa, _, _⟩ => optB_eq_bind (ihb _ ε) fun ⟨sb, _, _⟩ =>
        bIf_eq_ite (fNatFitsOk_eq (sa.add sb)) rfl rfl
  | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb | pair _ _ iha ihb
  | take _ _ iha ihb | tget _ _ iha ihb =>
      exact optB_eq_bind (iha ts ε) fun _ => optB_eq_bind (ihb _ ε) fun _ => rfl
  | letE _ _ iha ihb =>
      exact optB_eq_bind (iha ts ε) fun ⟨sa, _, _⟩ => optB_eq_bind (ihb _ (.cons sa ε)) fun _ => rfl
  | cons _ _ ihx ihl =>
      exact optB_eq_bind (ihx ts ε) fun ⟨sx, _, _⟩ => optB_eq_bind (ihl _ ε) fun ⟨⟨ll, sl⟩, _, _⟩ => by
        have hll : (⟨Nat.add ll.c 1, ll.aI, ll.aN⟩ : NatB) = ll.add (NatB.const 1) := by
          dsimp only [NatB.add, NatB.const]; simp only [nat_add_eq, Nat.add_zero]
        dsimp only [evalAtExprFast, evalExprR]; rw [hll]
        exact bIf_eq_ite (fNatFitsOk_eq (ll.add (NatB.const 1))) (by simp only [aJoinF_eq, fWorkAdd_eq]) rfl
  | ite _ _ _ ihc iha ihb =>
      exact optB_eq_bind (ihc ts ε) fun ⟨sc, _, _⟩ => optB_eq_bind (iha _ ε) fun _ =>
        optB_eq_bind (ihb _ ε) fun _ => by cases sc <;> simp only [aBot_eq, aJoinF_eq, fWorkJoin_eq, fWorkAdd_eq]
  | caseOpt _ _ _ ihe ihn ihs =>
      exact optB_eq_bind (ihe ts ε) fun ⟨⟨tg, ae⟩, _, _⟩ => optB_eq_bind (ihn _ ε) fun _ =>
        optB_eq_bind (ihs _ (.cons ae ε)) fun _ => by
          cases tg <;> simp only [aBot_eq, aJoinF_eq, fWorkJoin_eq, fWorkAdd_eq]
  | caseSum _ _ _ ihe ihl ihr =>
      exact optB_eq_bind (ihe ts ε) fun ⟨⟨tg, al, ar⟩, _, _⟩ =>
        optB_eq_bind (ihl _ (.cons al ε)) fun _ => optB_eq_bind (ihr _ (.cons ar ε)) fun _ => by
          cases tg <;> simp only [aBot_eq, aJoinF_eq, fWorkJoin_eq, fWorkAdd_eq]
  | appendL _ _ _ iha ihb =>
      cases ts with | nil => rfl | cons _ ts0 =>
        exact optB_eq_bind (iha ts0 ε) fun _ => optB_eq_bind (ihb _ ε) fun _ => by
          simp only [aJoinF_eq, fWorkAdd_eq]
  | findB _ _ _ ihl ihp | anyB _ _ _ ihl ihp | mapB _ _ _ ihl ihp =>
      cases ts with | nil => rfl | cons tg ts0 =>
        exact optB_eq_bind (ihl ts0 ε) fun ⟨⟨_, sl⟩, _, _⟩ =>
          optB_eq_bind (ihp _ (.cons sl ε)) fun ⟨_, wp, _⟩ =>
            optB_eq_bind (fWorkMulTag_eq tg wp) fun _ => rfl
  | foldrB _ _ _ _ ihl ihz ihf =>
      cases ts with | nil => rfl | cons tg ts0 =>
        exact optB_eq_bind (ihl ts0 ε) fun ⟨⟨_, sl⟩, _, _⟩ =>
          optB_eq_bind (ihz _ ε) fun ⟨sz, _, ts2⟩ =>
            optB_eq_bind (ihf ts2 (.cons sl (.cons sz ε))) fun ⟨sf1, wf1, _⟩ =>
              bIf_eq_ite (aLeF_eq _ sf1 sz)
                (optB_eq_bind (fWorkMulTag_eq tg wf1) fun _ => rfl)
                (by
                  rw [aJoinF_eq]
                  refine optB_eq_bind (ihf ts2 (.cons sl (.cons (RShp.join _ sz sf1) ε))) fun ⟨sf2, wf2, _⟩ =>
                    bIf_eq_ite (aLeF_eq _ sf2 _)
                      (optB_eq_bind (fWorkMulTag_eq tg wf2) fun _ => rfl)
                      (bIf_eq_ite (fAtEnvNoI_ofREnv (.cons sl ε))
                        (by
                          rw [aBumpDiffF_eq]
                          refine optB_eq_bind (ihf ts2 (.cons sl (.cons (RShp.bumpDiff _ sf2 (RShp.join _ sz sf1)) ε)))
                            fun ⟨sf3, wf3, _⟩ =>
                            bIf_eq_ite (aLeStepF_eq _ sf3 _)
                              (optB_eq_bind (fWorkMulTag_eq tg wf3) fun _ => by simp only [aCollapseI_eq, fWorkAdd_eq])
                              rfl)
                        rfl))
  | tset _ _ _ ihm ihi ihv =>
      exact optB_eq_bind (ihm ts ε) fun _ => optB_eq_bind (ihi _ ε) fun _ =>
        optB_eq_bind (ihv _ ε) fun _ => by simp only [aJoinF_eq, fWorkAdd_eq]; rfl

private noncomputable def evalSdCompFast
    (qryEval : (g : SdI.Tag) → RShp (SdI.dom g) → Option (RShp (SdI.cod g) × WorkP))
    (litNat : Bool) {Γ : List SdT} {t : SdT} (c : SdComp Γ t) :
    List FuelTag → FAtEnv Γ → Option (RShp t × WorkP × List FuelTag) :=
  @Comp.rec pqAtomicSig _ _ pqAtomicOps SdI
    (fun Γ t _ => List FuelTag → FAtEnv Γ → Option (RShp t × WorkP × List FuelTag))
    (fun e ts ε => evalAtExprFast litNat e ts ε)
    (fun _ _ fc fk ts ε => optB (fc ts ε) fun rc => optB (fk rc.2.2 (rc.1, ε)) fun rk =>
      some (rk.1, fWorkAdd rc.2.1 rk.2.1, rk.2.2))
    (fun {_ t} b _ _ fc fd ts ε => optB (evalAtExprFast litNat b ts ε) fun rb =>
      optB (fc rb.2.2 ε) fun rc => optB (fd rc.2.2 ε) fun rd => match rb.1 with
        | BoolAbs.bot => some (aBot t, rb.2.1, rd.2.2)
        | BoolAbs.tt => some (rc.1, fWorkAdd rb.2.1 rc.2.1, rd.2.2)
        | BoolAbs.ff => some (rd.1, fWorkAdd rb.2.1 rd.2.1, rd.2.2)
        | BoolAbs.top => some (aJoinF t rc.1 rd.1, fWorkAdd rb.2.1 (fWorkJoin rc.2.1 rd.2.1), rd.2.2))
    (fun {_ _ u} e _ _ fn fs ts ε => optB (evalAtExprFast litNat e ts ε) fun re =>
      optB (fn re.2.2 ε) fun rn => optB (fs rn.2.2 (re.1.2, ε)) fun rs => match re.1.1 with
        | .bot => some (aBot u, re.2.1, rs.2.2)
        | .none => some (rn.1, fWorkAdd re.2.1 rn.2.1, rs.2.2)
        | .some => some (rs.1, fWorkAdd re.2.1 rs.2.1, rs.2.2)
        | .any => some (aJoinF u rn.1 rs.1, fWorkAdd re.2.1 (fWorkJoin rn.2.1 rs.2.1), rs.2.2))
    (fun {_ _ _ v} e _ _ fl fr ts ε => optB (evalAtExprFast litNat e ts ε) fun re =>
      optB (fl re.2.2 (re.1.2.1, ε)) fun rl => optB (fr rl.2.2 (re.1.2.2, ε)) fun rr => match re.1.1 with
        | .bot => some (aBot v, re.2.1, rr.2.2)
        | .inl => some (rl.1, fWorkAdd re.2.1 rl.2.1, rr.2.2)
        | .inr => some (rr.1, fWorkAdd re.2.1 rr.2.1, rr.2.2)
        | .any => some (aJoinF v rl.1 rr.1, fWorkAdd re.2.1 (fWorkJoin rl.2.1 rr.2.1), rr.2.2))
    (fun s e ts ε => optB (evalAtExprFast litNat e ts ε) fun re =>
      optB (authAtomicSmpEval s re.1) fun rs => some (rs.1, fWorkAdd re.2.1 rs.2, re.2.2))
    (fun g e ts ε => optB (evalAtExprFast litNat e ts ε) fun re =>
      optB (qryEval g re.1) fun rq => some (rq.1, fWorkAdd re.2.1 rq.2, re.2.2))
    (fun {_ t} _ e _ fbd ts ε => match ts with
      | [] => none
      | tg :: ts0 => optB (evalAtExprFast litNat e ts0 ε) fun re =>
          optB (fbd re.2.2 (re.1, ε)) fun rb1 =>
            bIf (aLeF t rb1.1 re.1)
              (optB (fWorkMulTag tg rb1.2.1) fun wt => some (re.1, fWorkAdd re.2.1 wt, rb1.2.2))
              (let inv0 := aJoinF t re.1 rb1.1
               optB (fbd re.2.2 (inv0, ε)) fun rb2 =>
                 bIf (aLeF t rb2.1 inv0)
                   (optB (fWorkMulTag tg rb2.2.1) fun wt => some (inv0, fWorkAdd re.2.1 wt, rb1.2.2))
                   (bIf (fAtEnvNoI ε)
                     (let invI := aBumpI 2 t inv0
                      optB (fbd re.2.2 (invI, ε)) fun rb3 =>
                        bIf (aLeStepF t rb3.1 invI)
                          (optB (fWorkMulTag tg rb3.2.1) fun wt =>
                            some (aCollapseI tg t invI, fWorkAdd re.2.1 wt, rb1.2.2))
                          none)
                     none)))
    (fun _ l _ fp ts ε => match ts with
      | [] => none
      | tg :: ts0 => optB (evalAtExprFast litNat l ts0 ε) fun rl =>
          optB (fp rl.2.2 (rl.1.2, ε)) fun rp => optB (fWorkMulTag tg rp.2.1) fun wt =>
            some ((OptTag.any, rl.1.2), fWorkAdd rl.2.1 wt, rp.2.2))
    (fun _ l _ fp ts ε => match ts with
      | [] => none
      | tg :: ts0 => optB (evalAtExprFast litNat l ts0 ε) fun rl =>
          optB (fp rl.2.2 (rl.1.2, ε)) fun rp => optB (fWorkMulTag tg rp.2.1) fun wt =>
            some (BoolAbs.top, fWorkAdd rl.2.1 wt, rp.2.2))
    (fun _ l _ ff ts ε => match ts with
      | [] => none
      | tg :: ts0 => optB (evalAtExprFast litNat l ts0 ε) fun rl =>
          optB (ff rl.2.2 (rl.1.2, ε)) fun rf => optB (fWorkMulTag tg rf.2.1) fun wt =>
            some ((rl.1.1, rf.1), fWorkAdd rl.2.1 wt, rf.2.2))
    (fun {_ t} _ l _ mk fp ts ε => match ts with
      | [] => none
      | tg :: ts0 => optB (evalAtExprFast litNat l ts0 ε) fun rl =>
          optB (fp rl.2.2 (rl.1.2, ε)) fun rp => optB (evalAtExprFast litNat mk rp.2.2 (rl.1.2, ε)) fun rm =>
            bIf (aLeF t rm.1 rl.1.2)
              (optB (fWorkMulTag tg (fWorkAdd rp.2.1 rm.2.1)) fun wt =>
                some ((BoolAbs.top, (rl.1.1, rl.1.2)), fWorkAdd rl.2.1 wt, rm.2.2))
              (let sj := aJoinF t rl.1.2 rm.1
               optB (fp rl.2.2 (sj, ε)) fun rp2 =>
                 optB (evalAtExprFast litNat mk rp.2.2 (sj, ε)) fun rm2 =>
                   bIf (aLeF t rm2.1 sj)
                     (optB (fWorkMulTag tg (fWorkAdd rp2.2.1 rm2.2.1)) fun wt =>
                       some ((BoolAbs.top, (rl.1.1, sj)), fWorkAdd rl.2.1 wt, rm.2.2))
                     none))
    (fun {_ _ u} _ l z _ ff ts ε => match ts with
      | [] => none
      | tg :: ts0 => optB (evalAtExprFast litNat l ts0 ε) fun rl =>
          optB (evalAtExprFast litNat z rl.2.2 ε) fun rz =>
            optB (ff rz.2.2 (rl.1.2, rz.1, ε)) fun rf1 =>
              bIf (aLeF u rf1.1 rz.1)
                (optB (fWorkMulTag tg rf1.2.1) fun wt =>
                  some (rz.1, fWorkAdd (fWorkAdd rl.2.1 rz.2.1) wt, rf1.2.2))
                (let inv0 := aJoinF u rz.1 rf1.1
                 optB (ff rz.2.2 (rl.1.2, inv0, ε)) fun rf2 =>
                   bIf (aLeF u rf2.1 inv0)
                     (optB (fWorkMulTag tg rf2.2.1) fun wt =>
                       some (inv0, fWorkAdd (fWorkAdd rl.2.1 rz.2.1) wt, rf1.2.2))
                     (bIf (fAtEnvNoI (Γ := _ :: _) (rl.1.2, ε))
                       (let invI := aBumpI 2 u inv0
                        optB (ff rz.2.2 (rl.1.2, invI, ε)) fun rf3 =>
                          bIf (aLeStepF u rf3.1 invI)
                            (optB (fWorkMulTag tg rf3.2.1) fun wt =>
                              some (aCollapseI tg u invI, fWorkAdd (fWorkAdd rl.2.1 rz.2.1) wt, rf1.2.2))
                            none)
                       none)))
    Γ t c

private theorem evalSdCompFast_eq (H : PqAuthRegimeComp.RIfHooks SdI)
    (hSmp : H.smpEval = authAtomicSmpEval)
    (qryEval : (g : SdI.Tag) → RShp (SdI.dom g) → Option (RShp (SdI.cod g) × WorkP))
    (hQry : ∀ g a, qryEval g a = H.qryEval g a)
    (litNat : Bool) {Γ : List SdT} {t : SdT} (c : SdComp Γ t) (ts : List FuelTag) (ε : REnv Γ) :
    evalSdCompFast qryEval litNat c ts (fAtEnvOfREnv ε) = evalCompR SdI H litNat ts ε c := by
  induction c generalizing ts with
  | ret e => exact evalAtExprFast_eq litNat e ts ε
  | sample s e =>
      exact optB_eq_bind (evalAtExprFast_eq litNat e ts ε) fun ⟨se, _, _⟩ =>
        optB_eq_bind (by rw [hSmp]) fun _ => rfl
  | query g e =>
      exact optB_eq_bind (evalAtExprFast_eq litNat e ts ε) fun ⟨se, _, _⟩ =>
        optB_eq_bind (hQry g se) fun _ => rfl
  | bind _ _ ihc ihk =>
      exact optB_eq_bind (ihc ts ε) fun ⟨sc, _, _⟩ => optB_eq_bind (ihk _ (.cons sc ε)) fun _ => rfl
  | ite b _ _ ihc ihd =>
      exact optB_eq_bind (evalAtExprFast_eq litNat b ts ε) fun ⟨sb, _, _⟩ =>
        optB_eq_bind (ihc _ ε) fun _ => optB_eq_bind (ihd _ ε) fun _ => by
          cases sb <;> simp only [aBot_eq, aJoinF_eq, fWorkJoin_eq, fWorkAdd_eq]
  | caseOpt e _ _ ihn ihs =>
      exact optB_eq_bind (evalAtExprFast_eq litNat e ts ε) fun ⟨⟨tg, ae⟩, _, _⟩ =>
        optB_eq_bind (ihn _ ε) fun _ => optB_eq_bind (ihs _ (.cons ae ε)) fun _ => by
          cases tg <;> simp only [aBot_eq, aJoinF_eq, fWorkJoin_eq, fWorkAdd_eq]
  | caseSum e _ _ ihl ihr =>
      exact optB_eq_bind (evalAtExprFast_eq litNat e ts ε) fun ⟨⟨tg, al, ar⟩, _, _⟩ =>
        optB_eq_bind (ihl _ (.cons al ε)) fun _ => optB_eq_bind (ihr _ (.cons ar ε)) fun _ => by
          cases tg <;> simp only [aBot_eq, aJoinF_eq, fWorkJoin_eq, fWorkAdd_eq]
  | iter _ e _ ihb =>
      cases ts with | nil => rfl | cons tg ts0 =>
        exact optB_eq_bind (evalAtExprFast_eq litNat e ts0 ε) fun ⟨se, _, ts1⟩ =>
          optB_eq_bind (ihb ts1 (.cons se ε)) fun ⟨sb1, wb1, _⟩ =>
            bIf_eq_ite (aLeF_eq _ sb1 se)
              (optB_eq_bind (fWorkMulTag_eq tg wb1) fun _ => rfl)
              (by
                rw [aJoinF_eq]
                refine optB_eq_bind (ihb ts1 (.cons (RShp.join _ se sb1) ε)) fun ⟨sb2, wb2, _⟩ =>
                  bIf_eq_ite (aLeF_eq _ sb2 _)
                    (optB_eq_bind (fWorkMulTag_eq tg wb2) fun _ => rfl)
                    (bIf_eq_ite (fAtEnvNoI_ofREnv ε)
                      (by
                        rw [aBumpI_eq]
                        refine optB_eq_bind (ihb ts1 (.cons (RShp.bumpI 2 _ (RShp.join _ se sb1)) ε))
                          fun ⟨sb3, wb3, _⟩ =>
                          bIf_eq_ite (aLeStepF_eq _ sb3 _)
                            (optB_eq_bind (fWorkMulTag_eq tg wb3) fun _ => by simp only [aCollapseI_eq, fWorkAdd_eq])
                            rfl)
                      rfl))
  | findM _ l _ ihp | anyM _ l _ ihp | mapM _ l _ ihp =>
      cases ts with | nil => rfl | cons tg ts0 =>
        exact optB_eq_bind (evalAtExprFast_eq litNat l ts0 ε) fun ⟨⟨_, sl⟩, _, _⟩ =>
          optB_eq_bind (ihp _ (.cons sl ε)) fun ⟨_, wp, _⟩ =>
            optB_eq_bind (fWorkMulTag_eq tg wp) fun _ => rfl
  | consumeFirstM _ l _ mk ihp =>
      cases ts with | nil => rfl | cons tg ts0 =>
        exact optB_eq_bind (evalAtExprFast_eq litNat l ts0 ε) fun ⟨⟨_, sl⟩, _, ts1⟩ =>
          optB_eq_bind (ihp ts1 (.cons sl ε)) fun ⟨_, wp, ts2⟩ =>
            optB_eq_bind (evalAtExprFast_eq litNat mk ts2 (.cons sl ε)) fun ⟨sm, wm, _⟩ =>
              bIf_eq_ite (aLeF_eq _ sm sl)
                (optB_eq_bind (fWorkMulTag_eq tg (wp.add wm)) fun _ => rfl)
                (by
                  rw [aJoinF_eq]
                  refine optB_eq_bind (ihp ts1 (.cons (RShp.join _ sl sm) ε)) fun ⟨_, wp2, _⟩ =>
                    optB_eq_bind (evalAtExprFast_eq litNat mk ts2 (.cons (RShp.join _ sl sm) ε)) fun ⟨sm2, wm2, _⟩ =>
                      bIf_eq_ite (aLeF_eq _ sm2 _)
                        (optB_eq_bind (fWorkMulTag_eq tg (wp2.add wm2)) fun _ => rfl)
                        rfl)
  | foldM _ l z _ ihf =>
      cases ts with | nil => rfl | cons tg ts0 =>
        exact optB_eq_bind (evalAtExprFast_eq litNat l ts0 ε) fun ⟨⟨_, sl⟩, _, _⟩ =>
          optB_eq_bind (evalAtExprFast_eq litNat z _ ε) fun ⟨sz, _, ts2⟩ =>
            optB_eq_bind (ihf ts2 (.cons sl (.cons sz ε))) fun ⟨sf1, wf1, _⟩ =>
              bIf_eq_ite (aLeF_eq _ sf1 sz)
                (optB_eq_bind (fWorkMulTag_eq tg wf1) fun _ => rfl)
                (by
                  rw [aJoinF_eq]
                  refine optB_eq_bind (ihf ts2 (.cons sl (.cons (RShp.join _ sz sf1) ε))) fun ⟨sf2, wf2, _⟩ =>
                    bIf_eq_ite (aLeF_eq _ sf2 _)
                      (optB_eq_bind (fWorkMulTag_eq tg wf2) fun _ => rfl)
                      (bIf_eq_ite (fAtEnvNoI_ofREnv (.cons sl ε))
                        (by
                          rw [aBumpI_eq]
                          refine optB_eq_bind (ihf ts2 (.cons sl (.cons (RShp.bumpI 2 _ (RShp.join _ sz sf1)) ε)))
                            fun ⟨sf3, wf3, _⟩ =>
                            bIf_eq_ite (aLeStepF_eq _ sf3 _)
                              (optB_eq_bind (fWorkMulTag_eq tg wf3) fun _ => by simp only [aCollapseI_eq, fWorkAdd_eq])
                              rfl)
                        rfl))

private noncomputable def checkWp2A {t1 t2 : SdT} (out1 : RShp t1) (out2 : RShp t2)
    (c0 c1 c2 c3 : ℕ) : Option (RShp (.prod t1 t2) × WorkP × List FuelTag) → Bool
  | some ((s1, s2), wp, []) =>
      match aLeF t1 s1 out1 with
      | false => false
      | true => match aLeF t2 s2 out2 with | false => false | true => fWpOkG c0 0 c1 0 c2 c3 wp
  | _ => false

private noncomputable def checkShortA {t : SdT} : Option (RShp t × WorkP × List FuelTag) → Bool
  | some (_, _, []) => true | _ => false

private noncomputable def checkHon2A {t1 t2 : SdT} (out1 : RShp t1) (out2 : RShp t2) :
    Option (RShp (.prod t1 t2) × WorkP × List FuelTag) → Bool
  | some ((s1, s2), _, []) => match aLeF t1 s1 out1 with | true => aLeF t2 s2 out2 | false => false
  | _ => false

private theorem checkWp2_sdDom {Γ : List SdT} {b1 b2 : SdT} (c : SdComp Γ (.prod b1 b2))
    (ts : List FuelTag) (ε : REnv Γ) (out1 : RShp b1) (out2 : RShp b2) (c0 c1 c2 c3 : ℕ)
    (h : checkWp2A out1 out2 c0 c1 c2 c3 (evalSdCompFast pqSigDdhHooksDom.qryEval true c ts (fAtEnvOfREnv ε)) = true) :
    checkWp2 out1 out2 c0 c1 c2 c3 (evalCompR SdI pqSigDdhHooksDom true ts ε c) = true := by
  rw [← evalSdCompFast_eq pqSigDdhHooksDom rfl pqSigDdhHooksDom.qryEval (fun _ _ => rfl) true c ts ε]
  cases hr : evalSdCompFast pqSigDdhHooksDom.qryEval true c ts (fAtEnvOfREnv ε) with
  | none => simp [checkWp2A, hr] at h
  | some r =>
      rcases r with ⟨⟨s1, s2⟩, wp, rem⟩; cases rem with
      | cons _ _ => simp [checkWp2A, hr] at h
      | nil =>
          simp only [checkWp2, PqAuthRegimeArms.wpOk, ← fWpOkG_eq, ← aLeF_eq]
          simpa only [checkWp2A, hr, matchBool_and', Bool.and_assoc] using h

private theorem checkShort_sdShort {Γ : List SdT} {b : SdT} (c : SdComp Γ b)
    (ts : List FuelTag) (ε : REnv Γ)
    (h : checkShortA (evalSdCompFast pqSigDdhHooksShort.qryEval true c ts (fAtEnvOfREnv ε)) = true) :
    checkShort (evalCompR SdI pqSigDdhHooksShort true ts ε c) = true := by
  rw [← evalSdCompFast_eq pqSigDdhHooksShort rfl pqSigDdhHooksShort.qryEval (fun _ _ => rfl) true c ts ε]
  cases hr : evalSdCompFast pqSigDdhHooksShort.qryEval true c ts (fAtEnvOfREnv ε) with
  | none => simp [checkShortA, hr] at h
  | some r => rcases r with ⟨_, _, rem⟩; cases rem with
      | nil => rfl
      | cons _ _ => simp [checkShortA, hr] at h

private theorem checkHon2_sdHon {Γ : List SdT} {b1 b2 : SdT} (c : SdComp Γ (.prod b1 b2))
    (ts : List FuelTag) (ε : REnv Γ) (out1 : RShp b1) (out2 : RShp b2)
    (h : checkHon2A out1 out2 (evalSdCompFast pqSigDdhHooksHonest.qryEval true c ts (fAtEnvOfREnv ε)) = true) :
    checkHon2 out1 out2 (evalCompR SdI pqSigDdhHooksHonest true ts ε c) = true := by
  rw [← evalSdCompFast_eq pqSigDdhHooksHonest rfl pqSigDdhHooksHonest.qryEval (fun _ _ => rfl) true c ts ε]
  cases hr : evalSdCompFast pqSigDdhHooksHonest.qryEval true c ts (fAtEnvOfREnv ε) with
  | none => simp [checkHon2A, hr] at h
  | some r =>
      rcases r with ⟨⟨s1, s2⟩, _, rem⟩; cases rem with
      | cons _ _ => simp [checkHon2A, hr] at h
      | nil =>
          simp only [checkHon2, ← aLeF_eq]
          simpa only [checkHon2A, hr, matchBool_and] using h


private theorem bAnd_true_r (a : Bool) : bAnd a true = a := by cases a <;> rfl

private noncomputable def checkWp1A {t : SdT} (outS : RShp t) (c0 c1 c2 c3 : ℕ) :
    Option (RShp t × WorkP × List FuelTag) → Bool
  | some (s, wp, []) =>
      match aLeF t s outS with | false => false | true => fWpOkG c0 0 c1 0 c2 c3 wp
  | _ => false

private noncomputable def checkHon1A {t : SdT} (outS : RShp t) :
    Option (RShp t × WorkP × List FuelTag) → Bool
  | some (s, _, []) => aLeF t s outS
  | _ => false

private theorem checkWp1_sdDom {Γ : List SdT} {b : SdT} (c : SdComp Γ b)
    (ts : List FuelTag) (ε : REnv Γ) (outS : RShp b) (c0 c1 c2 c3 : ℕ)
    (h : checkWp1A outS c0 c1 c2 c3 (evalSdCompFast pqSigDdhHooksDom.qryEval true c ts (fAtEnvOfREnv ε)) = true) :
    checkWp1 outS c0 c1 c2 c3 (evalCompR SdI pqSigDdhHooksDom true ts ε c) = true := by
  rw [← evalSdCompFast_eq pqSigDdhHooksDom rfl pqSigDdhHooksDom.qryEval (fun _ _ => rfl) true c ts ε]
  cases hr : evalSdCompFast pqSigDdhHooksDom.qryEval true c ts (fAtEnvOfREnv ε) with
  | none => simp [checkWp1A, hr] at h
  | some r =>
      rcases r with ⟨s, wp, rem⟩; cases rem with
      | cons _ _ => simp [checkWp1A, hr] at h
      | nil =>
          simp only [checkWp1, PqAuthRegimeArms.wpOk, ← fWpOkG_eq, ← aLeF_eq]
          simpa only [checkWp1A, hr, matchBool_and'] using h

private theorem checkHon1_sdHon {Γ : List SdT} {b : SdT} (c : SdComp Γ b)
    (ts : List FuelTag) (ε : REnv Γ) (outS : RShp b)
    (h : checkHon1A outS (evalSdCompFast pqSigDdhHooksHonest.qryEval true c ts (fAtEnvOfREnv ε)) = true) :
    checkHon1 outS (evalCompR SdI pqSigDdhHooksHonest true ts ε c) = true := by
  rw [← evalSdCompFast_eq pqSigDdhHooksHonest rfl pqSigDdhHooksHonest.qryEval (fun _ _ => rfl) true c ts ε]
  cases hr : evalSdCompFast pqSigDdhHooksHonest.qryEval true c ts (fAtEnvOfREnv ε) with
  | none => simp [checkHon1A, hr] at h
  | some r =>
      rcases r with ⟨s, _, rem⟩; cases rem with
      | cons _ _ => simp [checkHon1A, hr] at h
      | nil =>
          simp only [checkHon1, ← aLeF_eq]
          simpa only [checkHon1A, hr] using h

private noncomputable def compTagsAllBFast (p : pqAuthSigAndDdhIface.Tag → Bool) {Γ t}
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) : Bool :=
  @Comp.rec pqAtomicSig _ _ pqAtomicOps pqAuthSigAndDdhIface (fun _ _ _ => Bool)
    (fun _ => true)
    (fun _ _ a b => bAnd a b)
    (fun _ _ _ a b => bAnd a b)
    (fun _ _ _ a b => bAnd a b)
    (fun _ _ _ a b => bAnd a b)
    (fun _ _ => true)
    (fun g _ => p g)
    (fun _ _ _ a => a)
    (fun _ _ _ a => a)
    (fun _ _ _ a => a)
    (fun _ _ _ a => a)
    (fun _ _ _ _ a => a)
    (fun _ _ _ _ a => a)
    Γ t c

private theorem compTagsAllB_eq_fast (p : pqAuthSigAndDdhIface.Tag → Bool) :
    ∀ {Γ t} (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t),
    compTagsAllB p c = compTagsAllBFast p c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      (congrArg₂ (· && ·) (compTagsAllB_eq_fast p c) (compTagsAllB_eq_fast p k)).trans (bAnd_eq _ _).symm
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => compTagsAllB_eq_fast p b

private theorem compTagsAllBFast_rename (p : pqAuthSigAndDdhIface.Tag → Bool) {Γ Δ t}
    (r : ∀ {a}, Var Γ a → Var Δ a) (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) :
    compTagsAllBFast p (compRename r c) = compTagsAllBFast p c := by
  induction c generalizing Δ with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind _ _ i1 i2 | ite _ _ _ i1 i2 | caseOpt _ _ _ i1 i2 | caseSum _ _ _ i1 i2 =>
      exact congrArg₂ bAnd (i1 _) (i2 _)
  | iter _ _ _ i | findM _ _ _ i | anyM _ _ _ i | mapM _ _ _ i | consumeFirstM _ _ _ _ i | foldM _ _ _ _ i =>
      exact i _

private def ptagMap (p : pqAuthSigAndDdhIface.Tag → Bool) : _root_.SignalPqxdh.LegacyCosted.PTag → Bool
  | .x25519 => p (.inl (.inl .x25519))
  | .x25519Base => p (.inl (.inl .x25519Base))
  | .isCanonical => p (.inl (.inl .isCanonical))
  | .pow8 => p (.inl (.inl .pow8))
  | .sigPkGen => p (.inl (.inl .sigPkGen))
  | .sigSign m => p (.inl (.inl (.sigSign m)))
  | .sigVerify m => p (.inl (.inl (.sigVerify m)))
  | .kemKeyGen => p (.inl (.inl .kemKeyGen))
  | .kemEncaps => p (.inl (.inl .kemEncaps))
  | .kemDecaps => p (.inl (.inl .kemDecaps))
  | .hkdfDerive96 w => p (.inl (.inl (.hkdfDerive96 w)))
  | .rootCreateChain => p (.inl (.inr .rootCreateChain))
  | .chainKdfSeed => p (.inl (.inr .chainKdfSeed))
  | .chainKdfNext => p (.inl (.inr .chainKdfNext))
  | .spqrInitSend a b => p (.inl (.inr (.spqrInitSend a b)))
  | .spqrInitRecv a b => p (.inl (.inr (.spqrInitRecv a b)))
  | .deriveMsgKeys s => p (.inl (.inr (.deriveMsgKeys s)))
  | .aeadEnc a b c => p (.inl (.inr (.aeadEnc a b c)))
  | .aeadDec a b c => p (.inl (.inr (.aeadDec a b c)))

private noncomputable def legCsTagsAllB (p : pqAuthSigAndDdhIface.Tag → Bool) {Γ t}
    (c : Comp pqxdhOps pqSigAndDdhIface Γ t) : Bool :=
  @Comp.rec pqSig _ _ pqxdhOps pqSigAndDdhIface (fun _ _ _ => Bool)
    (fun _ => true)
    (fun _ _ a b => bAnd a b)
    (fun _ _ _ a b => bAnd a b)
    (fun _ _ _ a b => bAnd a b)
    (fun _ _ _ a b => bAnd a b)
    (fun _ _ => true)
    (fun g _ => match g with
      | .inl pt => ptagMap p pt
      | .inr (.inl m) => p (.inr (.inl m))
      | .inr (.inr ()) => p (.inr (.inr ())))
    (fun _ _ _ a => a) (fun _ _ _ a => a) (fun _ _ _ a => a) (fun _ _ _ a => a)
    (fun _ _ _ _ a => a) (fun _ _ _ _ a => a)
    Γ t c

private theorem compTagsAllBFast_mapComp (p : pqAuthSigAndDdhIface.Tag → Bool) {Γ t}
    (c : Comp pqxdhOps pqSigAndDdhIface Γ t) :
    compTagsAllBFast p (mapComp tlAuthSigDdh c) = legCsTagsAllB p c := by
  induction c with
  | ret _ => rfl
  | sample s _ => cases s <;> rfl
  | query g _ =>
      rcases g with pt | (m | ⟨⟩)
      · cases pt <;> rfl
      · rfl
      · rfl
  | bind _ _ i1 i2 | ite _ _ _ i1 i2 | caseOpt _ _ _ i1 i2 | caseSum _ _ _ i1 i2 =>
      exact congrArg₂ bAnd i1 i2
  | iter _ _ _ i | findM _ _ _ i | anyM _ _ _ i | mapM _ _ _ i | consumeFirstM _ _ _ _ i | foldM _ _ _ _ i =>
      exact i

private noncomputable def legGdhTagsAllB (p : pqAuthSigAndDdhIface.Tag → Bool) {Γ t}
    (c : Comp pqxdhOps pqGapDhIface Γ t) : Bool :=
  @Comp.rec pqSig _ _ pqxdhOps pqGapDhIface (fun _ _ _ => Bool)
    (fun _ => true)
    (fun _ _ a b => bAnd a b)
    (fun _ _ _ a b => bAnd a b)
    (fun _ _ _ a b => bAnd a b)
    (fun _ _ _ a b => bAnd a b)
    (fun _ _ => true)
    (fun g _ => match g with
      | .inl pt => ptagMap p pt
      | .inr () => p (.inr (.inr ())))
    (fun _ _ _ a => a) (fun _ _ _ a => a) (fun _ _ _ a => a) (fun _ _ _ a => a)
    (fun _ _ _ _ a => a) (fun _ _ _ _ a => a)
    Γ t c

private theorem legCsTagsAllB_liftGdh (p : pqAuthSigAndDdhIface.Tag → Bool) {Γ t}
    (c : Comp pqxdhOps pqGapDhIface Γ t) :
    legCsTagsAllB p (liftGdhComp c) = legGdhTagsAllB p c := by
  induction c with
  | ret _ | sample _ _ => rfl
  | query g _ => rcases g with pt | ⟨⟩ <;> [cases pt <;> rfl; rfl]
  | bind _ _ i1 i2 | ite _ _ _ i1 i2 | caseOpt _ _ _ i1 i2 | caseSum _ _ _ i1 i2 =>
      exact congrArg₂ bAnd i1 i2
  | iter _ _ _ i | findM _ _ _ i | anyM _ _ _ i | mapM _ _ _ i | consumeFirstM _ _ _ _ i | foldM _ _ _ _ i =>
      exact i

private theorem compTagsAllBFast_liftCs1 (p : pqAuthSigAndDdhIface.Tag → Bool) {a out : Ty pqSig}
    {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps pqSigAndDdhIface [a] out) (e : Expr pqAtomicOps Γ (embedTy a)) :
    compTagsAllBFast p (liftCs1 c e) = legCsTagsAllB p c := by
  unfold liftCs1
  exact (compTagsAllBFast_rename p _ _).trans (compTagsAllBFast_mapComp p c)

private theorem compTagsAllBFast_liftCs0 (p : pqAuthSigAndDdhIface.Tag → Bool) {out : Ty pqSig}
    {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps pqSigAndDdhIface [] out) :
    compTagsAllBFast p (liftCs0 (Γ := Γ) c) = legCsTagsAllB p c := by
  unfold liftCs0
  exact (compTagsAllBFast_rename p _ _).trans (compTagsAllBFast_mapComp p c)

private theorem compTagsAllBFast_liftGdh1 (p : pqAuthSigAndDdhIface.Tag → Bool) {a out : Ty pqSig}
    {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps pqGapDhIface [a] out) (e : Expr pqAtomicOps Γ (embedTy a)) :
    compTagsAllBFast p (liftGdh1 c e) = legGdhTagsAllB p c := by
  unfold liftGdh1
  exact (compTagsAllBFast_liftCs1 p _ e).trans (legCsTagsAllB_liftGdh p c)

private theorem compTagsAllBFast_liftGdh0 (p : pqAuthSigAndDdhIface.Tag → Bool) {out : Ty pqSig}
    {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps pqGapDhIface [] out) :
    compTagsAllBFast p (liftGdh0 (Γ := Γ) c) = legGdhTagsAllB p c := by
  unfold liftGdh0
  exact (compTagsAllBFast_liftCs0 p _).trans (legCsTagsAllB_liftGdh p c)

private theorem compTagsAllBFast_avlSearchB192 (p : pqAuthSigAndDdhIface.Tag → Bool)
    {Γ : List (Ty pqAtomicSig)} {V : Ty pqAtomicSig} (cap : ℕ)
    (tblE : Expr pqAtomicOps Γ (avlTy (_root_.ReductionDsl.B 192) V))
    (keyE : Expr pqAtomicOps Γ (_root_.ReductionDsl.B 192)) :
    compTagsAllBFast p (avlSearchB192C (I := pqAuthSigAndDdhIface) cap tblE keyE) = true := rfl

private theorem compTagsAllBFast_avlSearchPair32 (p : pqAuthSigAndDdhIface.Tag → Bool)
    {Γ : List (Ty pqAtomicSig)} {V : Ty pqAtomicSig} (cap : ℕ)
    (tblE : Expr pqAtomicOps Γ (avlTy (.prod (_root_.ReductionDsl.B 32) (_root_.ReductionDsl.B 32)) V))
    (keyE : Expr pqAtomicOps Γ (.prod (_root_.ReductionDsl.B 32) (_root_.ReductionDsl.B 32))) :
    compTagsAllBFast p (avlSearchPair32C (I := pqAuthSigAndDdhIface) cap tblE keyE) = true := rfl

private theorem compTagsAllBFast_avlInsertAtPath (p : pqAuthSigAndDdhIface.Tag → Bool)
    {Γ : List (Ty pqAtomicSig)} {K V : Ty pqAtomicSig} (cap : ℕ)
    (tblE : Expr pqAtomicOps Γ (avlTy K V)) (pathE : Expr pqAtomicOps Γ _)
    (keyE : Expr pqAtomicOps Γ K) (valE : Expr pqAtomicOps Γ V) :
    compTagsAllBFast p (avlInsertAtPathC (I := pqAuthSigAndDdhIface) cap tblE pathE keyE valE) = true := rfl

private theorem compTagsAllBFast_bind (p : pqAuthSigAndDdhIface.Tag → Bool) {Γ t u}
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t)
    (k : Comp pqAtomicOps pqAuthSigAndDdhIface (t :: Γ) u) :
    compTagsAllBFast p (.bind c k) = bAnd (compTagsAllBFast p c) (compTagsAllBFast p k) := rfl
private theorem compTagsAllBFast_ite (p : pqAuthSigAndDdhIface.Tag → Bool) {Γ t}
    (b : Expr pqAtomicOps Γ .bool)
    (c d : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) :
    compTagsAllBFast p (.ite b c d) = bAnd (compTagsAllBFast p c) (compTagsAllBFast p d) := rfl
private theorem compTagsAllBFast_caseOpt (p : pqAuthSigAndDdhIface.Tag → Bool) {Γ t u}
    (e : Expr pqAtomicOps Γ (.opt t))
    (n : Comp pqAtomicOps pqAuthSigAndDdhIface Γ u)
    (s : Comp pqAtomicOps pqAuthSigAndDdhIface (t :: Γ) u) :
    compTagsAllBFast p (.caseOpt e n s) = bAnd (compTagsAllBFast p n) (compTagsAllBFast p s) := rfl
private theorem compTagsAllBFast_caseSum (p : pqAuthSigAndDdhIface.Tag → Bool) {Γ a b u}
    (e : Expr pqAtomicOps Γ (.sum a b))
    (l : Comp pqAtomicOps pqAuthSigAndDdhIface (a :: Γ) u)
    (r : Comp pqAtomicOps pqAuthSigAndDdhIface (b :: Γ) u) :
    compTagsAllBFast p (.caseSum e l r) = bAnd (compTagsAllBFast p l) (compTagsAllBFast p r) := rfl
private theorem compTagsAllBFast_ret (p : pqAuthSigAndDdhIface.Tag → Bool) {Γ t}
    (e : Expr pqAtomicOps Γ t) :
    compTagsAllBFast p (.ret e) = true := rfl

private theorem compTagsAllBFast_a1sDelegateCoreArm (p : pqAuthSigAndDdhIface.Tag → Bool)
    {Γ : List (Ty pqAtomicSig)} (F : AuthKindFuels) (stE : Expr pqAtomicOps Γ a1s2ShadowStTy)
    (core : Comp pqAtomicOps pqAuthSigAndDdhIface Γ fgCoreOutTy) :
    compTagsAllBFast p (a1sDelegateCoreArm F stE core) = compTagsAllBFast p core := by
  unfold a1sDelegateCoreArm
  simp only [compTagsAllBFast_ite, compTagsAllBFast_bind, compTagsAllBFast_ret,
    compTagsAllBFast_rename, bAnd]
  cases compTagsAllBFast p core <;> rfl

private theorem compTagsAllBFast_a1sWrapNonSendArm (p : pqAuthSigAndDdhIface.Tag → Bool)
    {Γ : List (Ty pqAtomicSig)} (F : AuthKindFuels) (stE : Expr pqAtomicOps Γ a1s2ShadowStTy)
    (core : Comp pqAtomicOps pqAuthSigAndDdhIface Γ fgCoreOutTy) :
    compTagsAllBFast p (a1sWrapNonSendArm F stE core) = compTagsAllBFast p core := by
  unfold a1sWrapNonSendArm
  simp only [compTagsAllBFast_ite, compTagsAllBFast_ret, compTagsAllBFast_a1sDelegateCoreArm, bAnd]

private def notSigTagB : pqAuthSigAndDdhIface.Tag → Bool
  | .inr (.inl _) => false
  | _ => true

private def fPTagB : _root_.ReductionDsl.PTag → Bool
  | .sigSign m | .sigVerify m => Nat.ble m.val 1569
  | .hkdfDerive96 m => Nat.ble m.val 192
  | _ => true

private def fFmTagB : _root_.SignalPqxdh.Costed.FirstMsgPTag → Bool
  | .rootCreateChain | .chainKdfSeed | .chainKdfNext => true
  | .spqrInitSend p c => bAnd (Nat.ble 32 p.val) (Nat.ble 8192 c.val)
  | .spqrInitRecv p c => bAnd (Nat.ble 32 p.val) (Nat.beq c.val 8192)
  | .deriveMsgKeys s => Nat.ble s.val 32
  | .aeadEnc a m c => bAnd (Nat.ble a.val 8318) (bAnd (Nat.ble m.val 4096) (Nat.ble 8184 c.val))
  | .aeadDec a c m => bAnd (Nat.beq a.val 8318) (bAnd (Nat.beq c.val 8192) (Nat.ble 32 m.val))

private def fGdh58TagB : pqAuthSigAndDdhIface.Tag → Bool :=
  Sum.elim (Sum.elim fPTagB fFmTagB) (Sum.elim (fun m => Nat.ble m.val 1569) (fun _ => true))

private def fGdh58NoSigTagB : pqAuthSigAndDdhIface.Tag → Bool :=
  Sum.elim (Sum.elim fPTagB fFmTagB) (Sum.elim (fun _ => false) (fun _ => true))

private theorem fGdh58TagB_imp (g : pqAuthSigAndDdhIface.Tag) (h : fGdh58TagB g = true) :
    gdh58InRangeB g = true := by
  rcases g with (pt | fm) | (m | ⟨⟩)
  · cases pt with
    | sigSign m | sigVerify m =>
      change Nat.ble m.val 1569 = true at h
      change (decide (m.val ≤ 1569) && true) = true
      rw [Bool.and_true]; exact decide_eq_true (Nat.ble_eq.mp h)
    | hkdfDerive96 m =>
      change Nat.ble m.val 192 = true at h
      change (decide (m.val ≤ 192) && true) = true
      rw [Bool.and_true]; exact decide_eq_true (Nat.ble_eq.mp h)
    | _ => rfl
  · cases fm with
    | rootCreateChain | chainKdfSeed | chainKdfNext => rfl
    | spqrInitSend p c =>
      change bAnd (Nat.ble 32 p.val) (Nat.ble 8192 c.val) = true at h
      change (decide (32 ≤ p.val ∧ 8192 ≤ c.val) && true) = true
      simp only [bAnd_eq, Bool.and_eq_true, Nat.ble_eq] at h
      rw [Bool.and_true]; exact decide_eq_true h
    | spqrInitRecv p c =>
      change bAnd (Nat.ble 32 p.val) (Nat.beq c.val 8192) = true at h
      change (decide (32 ≤ p.val ∧ c.val ≤ 8192) && decide (c.val = 8192)) = true
      simp only [bAnd_eq, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
      rw [Bool.and_eq_true]
      exact ⟨decide_eq_true ⟨h.1, h.2 ▸ Nat.le_refl _⟩, decide_eq_true h.2⟩
    | deriveMsgKeys s =>
      change Nat.ble s.val 32 = true at h
      change (decide (s.val ≤ 32) && true) = true
      rw [Bool.and_true]; exact decide_eq_true (Nat.ble_eq.mp h)
    | aeadEnc a m c =>
      change bAnd (Nat.ble a.val 8318) (bAnd (Nat.ble m.val 4096) (Nat.ble 8184 c.val)) = true at h
      change (decide (a.val ≤ 8318 ∧ m.val ≤ 4096 ∧ 8184 ≤ c.val) && true) = true
      simp only [bAnd_eq, Bool.and_eq_true, Nat.ble_eq] at h
      rw [Bool.and_true]; exact decide_eq_true ⟨h.1, h.2.1, h.2.2⟩
    | aeadDec a c m =>
      change bAnd (Nat.beq a.val 8318) (bAnd (Nat.beq c.val 8192) (Nat.ble 32 m.val)) = true at h
      change (decide (a.val ≤ 8318 ∧ c.val ≤ 8192 ∧ 32 ≤ m.val) && decide (a.val = 8318 ∧ c.val = 8192)) = true
      simp only [bAnd_eq, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
      rw [Bool.and_eq_true]
      exact ⟨decide_eq_true ⟨h.1 ▸ Nat.le_refl _, h.2.1 ▸ Nat.le_refl _, h.2.2⟩,
        decide_eq_true ⟨h.1, h.2.1⟩⟩
  · change Nat.ble m.val 1569 = true at h
    change (decide (m.val ≤ 1569) && true) = true
    rw [Bool.and_true]; exact decide_eq_true (Nat.ble_eq.mp h)
  · rfl

private theorem fGdh58NoSigTagB_imp_gdh58 (g : pqAuthSigAndDdhIface.Tag)
    (h : fGdh58NoSigTagB g = true) : gdh58InRangeB g = true := by
  rcases g with _ | (_ | ⟨⟩)
  · exact fGdh58TagB_imp _ h
  · cases h
  · rfl

private theorem fGdh58NoSigTagB_imp_noSig (g : pqAuthSigAndDdhIface.Tag)
    (h : fGdh58NoSigTagB g = true) : notSigTagB g = true := by
  rcases g with _ | (_ | ⟨⟩)
  · rfl
  · cases h
  · rfl

private theorem compTagsAllBFast_mono {p q : pqAuthSigAndDdhIface.Tag → Bool}
    (hpq : ∀ g, p g = true → q g = true) {Γ t} (c : SdComp Γ t)
    (h : compTagsAllBFast p c = true) : compTagsAllBFast q c = true := by
  induction c with
  | ret _ | sample _ _ => rfl
  | query g _ => exact hpq g h
  | bind c k ih1 ih2 | ite _ c k ih1 ih2 | caseOpt _ c k ih1 ih2 | caseSum _ c k ih1 ih2 =>
      change bAnd (compTagsAllBFast p c) (compTagsAllBFast p k) = true at h
      change bAnd (compTagsAllBFast q c) (compTagsAllBFast q k) = true
      rw [bAnd_eq, Bool.and_eq_true] at h ⊢
      exact ⟨ih1 h.1, ih2 h.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih h

private theorem a1sSendCheckLegCH_fGdh58NoSig (S : Setup) (F : AuthKindFuels) :
    legCsTagsAllB fGdh58NoSigTagB (a1sSendCheckLegCH S F) = true := by kernel_rfl

private theorem a1sArm_sendH_fGdh58NoSig (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    compTagsAllBFast fGdh58NoSigTagB (a1sArm_sendH S F opk) = true := by
  unfold a1sArm_sendH fgCoreArm_sendH
  simp only [compTagsAllBFast_a1sDelegateCoreArm, compTagsAllBFast_bind, compTagsAllBFast_ite,
    compTagsAllBFast_caseSum, compTagsAllBFast_ret, compTagsAllBFast_liftGdh1,
    compTagsAllBFast_liftCs1, a1sSendCheckLegCH_fGdh58NoSig, bAnd]
  cases opk <;> kernel_rfl

private theorem a1sArm_recv_fGdh58 (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    compTagsAllBFast fGdh58TagB (a1sArm_recv S F opk) = true := by
  unfold a1sArm_recv fgCoreArm_recv
  simp only [compTagsAllBFast_a1sWrapNonSendArm, compTagsAllBFast_bind, compTagsAllBFast_ret,
    compTagsAllBFast_liftGdh1, bAnd]
  cases opk <;> kernel_rfl

private theorem exprLoopCapsAtAcc_rename {Γ Δ t} (r : ∀ {a}, Var Γ a → Var Δ a)
    (e : AtExpr Γ t) (acc : List ℕ) :
    exprLoopCapsAtAcc (exprRename r e) acc = exprLoopCapsAtAcc e acc := by
  induction e generalizing Δ acc with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | op _ _ ih | len _ ih | tconst _ ih => exact ih r acc
  | add _ _ i1 i2 | sub _ _ i1 i2 | lt _ _ i1 i2 | eqN _ _ i1 i2 | and _ _ i1 i2
  | pair _ _ i1 i2 | cons _ _ i1 i2 | take _ _ i1 i2 | tget _ _ i1 i2 =>
      change exprLoopCapsAtAcc (exprRename r _) (exprLoopCapsAtAcc (exprRename r _) acc) = _
      rw [i2 r acc, i1 r]; rfl
  | letE _ _ i1 i2 =>
      change exprLoopCapsAtAcc (exprRename r _) (exprLoopCapsAtAcc (exprRename (liftRen r) _) acc) = _
      rw [i2 (liftRen r) acc, i1 r]; rfl
  | appendL _ _ _ i1 i2 =>
      exact congrArg (_ :: ·) (by
        change exprLoopCapsAtAcc (exprRename r _) (exprLoopCapsAtAcc (exprRename r _) acc) = _
        rw [i2 r acc, i1 r]; rfl)
  | findB _ _ _ i1 i2 | anyB _ _ _ i1 i2 | mapB _ _ _ i1 i2 =>
      exact congrArg (_ :: ·) (by
        change exprLoopCapsAtAcc (exprRename r _) (exprLoopCapsAtAcc (exprRename (liftRen r) _) acc) = _
        rw [i2 (liftRen r) acc, i1 r]; rfl)
  | ite _ _ _ i1 i2 i3 | tset _ _ _ i1 i2 i3 =>
      change exprLoopCapsAtAcc (exprRename r _) (exprLoopCapsAtAcc (exprRename r _) (exprLoopCapsAtAcc (exprRename r _) acc)) = _
      rw [i3 r acc, i2 r, i1 r]; rfl
  | caseOpt _ _ _ i1 i2 i3 =>
      change exprLoopCapsAtAcc (exprRename r _) (exprLoopCapsAtAcc (exprRename r _) (exprLoopCapsAtAcc (exprRename (liftRen r) _) acc)) = _
      rw [i3 (liftRen r) acc, i2 r, i1 r]; rfl
  | caseSum _ _ _ i1 i2 i3 =>
      change exprLoopCapsAtAcc (exprRename r _) (exprLoopCapsAtAcc (exprRename (liftRen r) _) (exprLoopCapsAtAcc (exprRename (liftRen r) _) acc)) = _
      rw [i3 (liftRen r) acc, i2 (liftRen r), i1 r]; rfl
  | foldrB _ _ _ _ i1 i2 i3 =>
      exact congrArg (_ :: ·) (by
        change exprLoopCapsAtAcc (exprRename r _) (exprLoopCapsAtAcc (exprRename r _) (exprLoopCapsAtAcc (exprRename (liftRen (liftRen r)) _) acc)) = _
        rw [i3 (liftRen (liftRen r)) acc, i2 r, i1 r]; rfl)

private theorem compLoopCapsAtAcc_rename {Γ Δ t} (r : ∀ {a}, Var Γ a → Var Δ a)
    (c : SdComp Γ t) (acc : List ℕ) :
    compLoopCapsAtAcc (compRename r c) acc = compLoopCapsAtAcc c acc := by
  induction c generalizing Δ acc with
  | ret _ | sample _ _ | query _ _ => exact exprLoopCapsAtAcc_rename r _ acc
  | bind _ _ i1 i2 =>
      change compLoopCapsAtAcc (compRename r _) (compLoopCapsAtAcc (compRename (liftRen r) _) acc) = _
      rw [i2 (liftRen r) acc, i1 r]; rfl
  | ite _ _ _ i1 i2 =>
      change exprLoopCapsAtAcc (exprRename r _) (compLoopCapsAtAcc (compRename r _) (compLoopCapsAtAcc (compRename r _) acc)) = _
      rw [i2 r acc, i1 r, exprLoopCapsAtAcc_rename r]; rfl
  | caseOpt _ _ _ i1 i2 =>
      change exprLoopCapsAtAcc (exprRename r _) (compLoopCapsAtAcc (compRename r _) (compLoopCapsAtAcc (compRename (liftRen r) _) acc)) = _
      rw [i2 (liftRen r) acc, i1 r, exprLoopCapsAtAcc_rename r]; rfl
  | caseSum _ _ _ i1 i2 =>
      change exprLoopCapsAtAcc (exprRename r _) (compLoopCapsAtAcc (compRename (liftRen r) _) (compLoopCapsAtAcc (compRename (liftRen r) _) acc)) = _
      rw [i2 (liftRen r) acc, i1 (liftRen r), exprLoopCapsAtAcc_rename r]; rfl
  | iter _ _ _ i | findM _ _ _ i | anyM _ _ _ i | mapM _ _ _ i =>
      exact congrArg (_ :: ·) (by
        change exprLoopCapsAtAcc (exprRename r _) (compLoopCapsAtAcc (compRename (liftRen r) _) acc) = _
        rw [i (liftRen r) acc, exprLoopCapsAtAcc_rename r]; rfl)
  | consumeFirstM _ _ _ _ i =>
      exact congrArg (_ :: ·) (by
        change exprLoopCapsAtAcc (exprRename r _) (compLoopCapsAtAcc (compRename (liftRen r) _) (exprLoopCapsAtAcc (exprRename (liftRen r) _) acc)) = _
        rw [exprLoopCapsAtAcc_rename (liftRen r), i (liftRen r), exprLoopCapsAtAcc_rename r]; rfl)
  | foldM _ _ _ _ i =>
      exact congrArg (_ :: ·) (by
        change exprLoopCapsAtAcc (exprRename r _) (exprLoopCapsAtAcc (exprRename r _) (compLoopCapsAtAcc (compRename (liftRen (liftRen r)) _) acc)) = _
        rw [i (liftRen (liftRen r)) acc, exprLoopCapsAtAcc_rename r, exprLoopCapsAtAcc_rename r]; rfl)

private theorem compLoopCapsAtAcc_bind_eq {Γ t u} {c : SdComp Γ t} {k : SdComp (t :: Γ) u} {acc r₁ r₂}
    (hk : compLoopCapsAtAcc k acc = r₂) (hc : compLoopCapsAtAcc c r₂ = r₁) :
    compLoopCapsAtAcc (.bind c k) acc = r₁ := by
  change compLoopCapsAtAcc c (compLoopCapsAtAcc k acc) = r₁; rw [hk, hc]
private theorem compLoopCapsAtAcc_ite_eq {Γ t} {e : AtExpr Γ .bool} {c d : SdComp Γ t} {acc r₁ r₂ r₃}
    (hd : compLoopCapsAtAcc d acc = r₃) (hc : compLoopCapsAtAcc c r₃ = r₂)
    (he : exprLoopCapsAtAcc e r₂ = r₁) :
    compLoopCapsAtAcc (.ite e c d) acc = r₁ := by
  change exprLoopCapsAtAcc e (compLoopCapsAtAcc c (compLoopCapsAtAcc d acc)) = r₁; rw [hd, hc, he]
private theorem compLoopCapsAtAcc_caseOpt_eq {Γ t u} {e : AtExpr Γ (.opt t)} {n : SdComp Γ u}
    {s : SdComp (t :: Γ) u} {acc r₁ r₂ r₃}
    (hs : compLoopCapsAtAcc s acc = r₃) (hn : compLoopCapsAtAcc n r₃ = r₂)
    (he : exprLoopCapsAtAcc e r₂ = r₁) :
    compLoopCapsAtAcc (.caseOpt e n s) acc = r₁ := by
  change exprLoopCapsAtAcc e (compLoopCapsAtAcc n (compLoopCapsAtAcc s acc)) = r₁; rw [hs, hn, he]
private theorem compLoopCapsAtAcc_liftGdh1_eq {a out : Ty pqSig} {Γ : List SdT}
    {c : Comp pqxdhOps pqGapDhIface [a] out} {e : AtExpr Γ (embedTy a)} {acc r₁ r₂ : List ℕ}
    (hc : compLoopCapsAtAcc (mapComp tlAuthSigDdh (liftGdhComp c)) acc = r₂)
    (he : exprLoopCapsAtAcc e r₂ = r₁) :
    compLoopCapsAtAcc (liftGdh1 c e) acc = r₁ := by
  unfold liftGdh1 liftCs1
  exact compLoopCapsAtAcc_bind_eq ((compLoopCapsAtAcc_rename _ _ acc).trans hc) he
private theorem compLoopCapsAtAcc_liftGdh0_eq {out : Ty pqSig} {Γ : List SdT}
    {c : Comp pqxdhOps pqGapDhIface [] out} {acc r₁ : List ℕ}
    (hc : compLoopCapsAtAcc (mapComp tlAuthSigDdh (liftGdhComp c)) acc = r₁) :
    compLoopCapsAtAcc (liftGdh0 (Γ := Γ) c) acc = r₁ := by
  unfold liftGdh0 liftCs0
  exact (compLoopCapsAtAcc_rename _ _ acc).trans hc
private theorem compLoopCapsAtAcc_avlSearchB192_eq {Γ : List SdT} {V : SdT} (cap : ℕ)
    {tblE : AtExpr Γ (_root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlTy (_root_.ReductionDsl.B 192) V)}
    {keyE : AtExpr Γ (_root_.ReductionDsl.B 192)} {acc r₁ : List ℕ}
    (h : exprLoopCapsAtAcc tblE (exprLoopCapsAtAcc keyE (_root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlHeightCap cap :: acc)) = r₁) :
    compLoopCapsAtAcc (_root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlSearchB192C (I := SdI) cap tblE keyE) acc = r₁ :=
  (by kernel_rfl : compLoopCapsAtAcc (_root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlSearchB192C (I := SdI) cap tblE keyE) acc = _).trans h
private theorem compLoopCapsAtAcc_avlSearchPair32_eq {Γ : List SdT} {V : SdT} (cap : ℕ)
    {tblE : AtExpr Γ (_root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlTy (.prod (_root_.ReductionDsl.B 32) (_root_.ReductionDsl.B 32)) V)}
    {keyE : AtExpr Γ (.prod (_root_.ReductionDsl.B 32) (_root_.ReductionDsl.B 32))} {acc r₁ : List ℕ}
    (h : exprLoopCapsAtAcc tblE (exprLoopCapsAtAcc keyE (_root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlHeightCap cap :: acc)) = r₁) :
    compLoopCapsAtAcc (_root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlSearchPair32C (I := SdI) cap tblE keyE) acc = r₁ :=
  (by kernel_rfl : compLoopCapsAtAcc (_root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlSearchPair32C (I := SdI) cap tblE keyE) acc = _).trans h
private theorem compLoopCapsAtAcc_avlInsertAtPath_eq {Γ : List SdT} {K V : SdT} (cap : ℕ)
    {tblE : AtExpr Γ (_root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlTy K V)}
    {pathE : AtExpr Γ _} {keyE : AtExpr Γ K} {valE : AtExpr Γ V} {acc r₁ : List ℕ}
    (h : exprLoopCapsAtAcc tblE (exprLoopCapsAtAcc pathE (exprLoopCapsAtAcc keyE (exprLoopCapsAtAcc valE (_root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlHeightCap cap :: acc)))) = r₁) :
    compLoopCapsAtAcc (_root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlInsertAtPathC (I := SdI) cap tblE pathE keyE valE) acc = r₁ :=
  (by kernel_rfl : compLoopCapsAtAcc (_root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlInsertAtPathC (I := SdI) cap tblE pathE keyE valE) acc = _).trans h

private theorem exprLitsLeBAtFast_rename (B : ℕ) {Γ Δ t} (r : ∀ {a}, Var Γ a → Var Δ a)
    (e : AtExpr Γ t) : exprLitsLeBAtFast B (exprRename r e) = exprLitsLeBAtFast B e := by
  induction e generalizing Δ with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | not _ ih | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih
  | op _ _ ih | len _ ih | tconst _ ih => exact ih r
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih => exact congrArg (bAnd _) (ih r)
  | add _ _ i1 i2 | sub _ _ i1 i2 | lt _ _ i1 i2 | eqN _ _ i1 i2 | and _ _ i1 i2
  | pair _ _ i1 i2 | cons _ _ i1 i2 | take _ _ i1 i2 | tget _ _ i1 i2
  | appendL _ _ _ i1 i2 => exact congrArg₂ bAnd (i1 r) (i2 r)
  | letE _ _ i1 i2 | findB _ _ _ i1 i2 | anyB _ _ _ i1 i2 | mapB _ _ _ i1 i2 =>
      exact congrArg₂ bAnd (i1 r) (i2 (liftRen r))
  | ite _ _ _ i1 i2 i3 | tset _ _ _ i1 i2 i3 =>
      exact congrArg₂ bAnd (i1 r) (congrArg₂ bAnd (i2 r) (i3 r))
  | caseOpt _ _ _ i1 i2 i3 =>
      exact congrArg₂ bAnd (i1 r) (congrArg₂ bAnd (i2 r) (i3 (liftRen r)))
  | caseSum _ _ _ i1 i2 i3 =>
      exact congrArg₂ bAnd (i1 r) (congrArg₂ bAnd (i2 (liftRen r)) (i3 (liftRen r)))
  | foldrB _ _ _ _ i1 i2 i3 =>
      exact congrArg₂ bAnd (i1 r) (congrArg₂ bAnd (i2 r) (i3 (liftRen (liftRen r))))

private theorem compLitsLeBSdFast_rename (B : ℕ) {Γ Δ t} (r : ∀ {a}, Var Γ a → Var Δ a)
    (c : SdComp Γ t) : compLitsLeBSdFast B (compRename r c) = compLitsLeBSdFast B c := by
  induction c generalizing Δ with
  | ret _ | query _ _ => exact exprLitsLeBAtFast_rename B r _
  | sample _ _ => exact congrArg (bAnd _) (exprLitsLeBAtFast_rename B r _)
  | bind _ _ i1 i2 => exact congrArg₂ bAnd (i1 r) (i2 (liftRen r))
  | ite _ _ _ i1 i2 => exact congrArg₂ bAnd (exprLitsLeBAtFast_rename B r _) (congrArg₂ bAnd (i1 r) (i2 r))
  | caseOpt _ _ _ i1 i2 => exact congrArg₂ bAnd (exprLitsLeBAtFast_rename B r _) (congrArg₂ bAnd (i1 r) (i2 (liftRen r)))
  | caseSum _ _ _ i1 i2 => exact congrArg₂ bAnd (exprLitsLeBAtFast_rename B r _) (congrArg₂ bAnd (i1 (liftRen r)) (i2 (liftRen r)))
  | iter _ _ _ i | findM _ _ _ i | anyM _ _ _ i | mapM _ _ _ i =>
      exact congrArg₂ bAnd (exprLitsLeBAtFast_rename B r _) (i (liftRen r))
  | consumeFirstM _ _ _ _ i =>
      exact congrArg₂ bAnd (exprLitsLeBAtFast_rename B r _) (congrArg₂ bAnd (i (liftRen r)) (exprLitsLeBAtFast_rename B (liftRen r) _))
  | foldM _ _ _ _ i =>
      exact congrArg₂ bAnd (exprLitsLeBAtFast_rename B r _) (congrArg₂ bAnd (exprLitsLeBAtFast_rename B r _) (i (liftRen (liftRen r))))

private theorem compLitsLeBSdFast_bind_eq {B : ℕ} {Γ t u} {c : SdComp Γ t} {k : SdComp (t :: Γ) u}
    (hc : compLitsLeBSdFast B c = true) (hk : compLitsLeBSdFast B k = true) :
    compLitsLeBSdFast B (.bind c k) = true := by
  change bAnd (compLitsLeBSdFast B c) (compLitsLeBSdFast B k) = true; rw [hc, hk]; rfl
private theorem compLitsLeBSdFast_ite_eq {B : ℕ} {Γ t} {e : AtExpr Γ .bool} {c d : SdComp Γ t}
    (he : exprLitsLeBAtFast B e = true) (hc : compLitsLeBSdFast B c = true) (hd : compLitsLeBSdFast B d = true) :
    compLitsLeBSdFast B (.ite e c d) = true := by
  change bAnd (exprLitsLeBAtFast B e) (bAnd (compLitsLeBSdFast B c) (compLitsLeBSdFast B d)) = true
  rw [he, hc, hd]; rfl
private theorem compLitsLeBSdFast_caseOpt_eq {B : ℕ} {Γ t u} {e : AtExpr Γ (.opt t)}
    {n : SdComp Γ u} {s : SdComp (t :: Γ) u}
    (he : exprLitsLeBAtFast B e = true) (hn : compLitsLeBSdFast B n = true) (hs : compLitsLeBSdFast B s = true) :
    compLitsLeBSdFast B (.caseOpt e n s) = true := by
  change bAnd (exprLitsLeBAtFast B e) (bAnd (compLitsLeBSdFast B n) (compLitsLeBSdFast B s)) = true
  rw [he, hn, hs]; rfl
private theorem compLitsLeBSdFast_liftGdh1_eq {B : ℕ} {a out : Ty pqSig} {Γ : List SdT}
    {c : Comp pqxdhOps pqGapDhIface [a] out} {e : AtExpr Γ (embedTy a)}
    (he : exprLitsLeBAtFast B e = true)
    (hc : compLitsLeBSdFast B (mapComp tlAuthSigDdh (liftGdhComp c)) = true) :
    compLitsLeBSdFast B (liftGdh1 c e) = true := by
  unfold liftGdh1 liftCs1
  exact compLitsLeBSdFast_bind_eq he ((compLitsLeBSdFast_rename B _ _).trans hc)
private theorem compLitsLeBSdFast_liftGdh0_eq {B : ℕ} {out : Ty pqSig} {Γ : List SdT}
    {c : Comp pqxdhOps pqGapDhIface [] out}
    (hc : compLitsLeBSdFast B (mapComp tlAuthSigDdh (liftGdhComp c)) = true) :
    compLitsLeBSdFast B (liftGdh0 (Γ := Γ) c) = true := by
  unfold liftGdh0 liftCs0
  exact (compLitsLeBSdFast_rename B _ _).trans hc
private theorem compLitsLeBSdFast_avlSearchB192_eq {Γ : List SdT} {V : SdT} (cap : ℕ)
    {tblE : AtExpr Γ (_root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlTy (_root_.ReductionDsl.B 192) V)}
    {keyE : AtExpr Γ (_root_.ReductionDsl.B 192)}
    (ht : exprLitsLeBAtFast (2 ^ 32) tblE = true) (hk : exprLitsLeBAtFast (2 ^ 32) keyE = true) :
    compLitsLeBSdFast (2 ^ 32) (_root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlSearchB192C (I := SdI) cap tblE keyE) = true := by
  have h : compLitsLeBSdFast (2 ^ 32) (_root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlSearchB192C (I := SdI) cap tblE keyE) =
      bAnd (exprLitsLeBAtFast (2 ^ 32) tblE) (exprLitsLeBAtFast (2 ^ 32) keyE) := bAnd_true_r _
  rw [h, ht, hk]; rfl
private theorem compLitsLeBSdFast_avlSearchPair32_eq {Γ : List SdT} {V : SdT} (cap : ℕ)
    {tblE : AtExpr Γ (_root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlTy (.prod (_root_.ReductionDsl.B 32) (_root_.ReductionDsl.B 32)) V)}
    {keyE : AtExpr Γ (.prod (_root_.ReductionDsl.B 32) (_root_.ReductionDsl.B 32))}
    (ht : exprLitsLeBAtFast (2 ^ 32) tblE = true) (hk : exprLitsLeBAtFast (2 ^ 32) keyE = true) :
    compLitsLeBSdFast (2 ^ 32) (_root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlSearchPair32C (I := SdI) cap tblE keyE) = true := by
  have h : compLitsLeBSdFast (2 ^ 32) (_root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlSearchPair32C (I := SdI) cap tblE keyE) =
      bAnd (exprLitsLeBAtFast (2 ^ 32) tblE) (exprLitsLeBAtFast (2 ^ 32) keyE) := bAnd_true_r _
  rw [h, ht, hk]; rfl
private theorem compLitsLeBSdFast_avlInsertAtPath_eq {Γ : List SdT} {K V : SdT} (cap : ℕ)
    {tblE : AtExpr Γ (_root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlTy K V)}
    {pathE : AtExpr Γ _} {keyE : AtExpr Γ K} {valE : AtExpr Γ V}
    (ht : exprLitsLeBAtFast (2 ^ 32) tblE = true) (hp : exprLitsLeBAtFast (2 ^ 32) pathE = true)
    (hk : exprLitsLeBAtFast (2 ^ 32) keyE = true) (hv : exprLitsLeBAtFast (2 ^ 32) valE = true) :
    compLitsLeBSdFast (2 ^ 32) (_root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlInsertAtPathC (I := SdI) cap tblE pathE keyE valE) = true := by
  have h : compLitsLeBSdFast (2 ^ 32) (_root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlInsertAtPathC (I := SdI) cap tblE pathE keyE valE) =
      bAnd (bAnd (exprLitsLeBAtFast (2 ^ 32) tblE) (exprLitsLeBAtFast (2 ^ 32) pathE))
           (bAnd (exprLitsLeBAtFast (2 ^ 32) keyE) (exprLitsLeBAtFast (2 ^ 32) valE)) := bAnd_true_r _
  rw [h, ht, hp, hk, hv]; rfl

private theorem caps_roParsedPrePos (acc : List ℕ) :
    compLoopCapsAtAcc (mapComp tlAuthSigDdh (liftGdhComp
      _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.roParsedPrePosC)) acc = acc := by kernel_rfl
private theorem caps_fgSessScan (K : ℕ) (acc : List ℕ) :
    compLoopCapsAtAcc (mapComp tlAuthSigDdh (liftGdhComp
      (_root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.fgSessScanC K))) acc = K :: acc := by kernel_rfl
private theorem caps_sampleDrKey96 (acc : List ℕ) :
    compLoopCapsAtAcc (mapComp tlAuthSigDdh (liftGdhComp
      (Comp.sampleDrKey96C : Comp pqxdhOps pqGapDhIface [] _))) acc = acc := rfl
private theorem caps_mkSecretPos (acc : List ℕ) :
    compLoopCapsAtAcc (mapComp tlAuthSigDdh (liftGdhComp
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.mkSecretPosC
        (Δ := [_root_.SignalPqxdh.LegacyCosted.B 32]) (.var .vz)))) acc = acc := by kernel_rfl
private theorem caps_rootSessScan (K : ℕ) (acc : List ℕ) :
    compLoopCapsAtAcc (mapComp tlAuthSigDdh (liftGdhComp
      (_root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.rootSessScanC K))) acc = K :: acc := by kernel_rfl
private theorem caps_sampleRootPair64 (acc : List ℕ) :
    compLoopCapsAtAcc (mapComp tlAuthSigDdh (liftGdhComp
      _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.sampleRootPair64LegC)) acc = acc := rfl

end FastAuthSigEval

/-! ## §1. Syntactic Query & Guarded-Query Bounds -/

private theorem queriesIn_compRename {P : pqAuthSigAndDdhIface.Tag → Prop} {Γ Δ t}
    (r : ∀ {a}, Var Γ a → Var Δ a) {c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t}
    (h : QueriesIn P c) : QueriesIn P (SignalPqxdh.AtomicLift.compRename r c) := by
  induction c generalizing Δ with
  | ret _ | sample _ _ => trivial
  | query _ _ => exact h
  | bind _ _ i1 i2 | ite _ _ _ i1 i2 | caseOpt _ _ _ i1 i2 | caseSum _ _ _ i1 i2 =>
      exact ⟨i1 _ h.1, i2 _ h.2⟩
  | iter _ _ _ i | findM _ _ _ i | anyM _ _ _ i | mapM _ _ _ i | consumeFirstM _ _ _ _ i | foldM _ _ _ _ i =>
      exact i _ h

private theorem queriesIn_dispatchAuthQ {P : pqAuthSigAndDdhIface.Tag → Prop} {Γ out}
    {qE : Expr pqAtomicOps Γ authQueryAtomicTy}
    {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : Comp pqAtomicOps pqAuthSigAndDdhIface _ out}
    (h1 : QueriesIn P a1) (h2 : QueriesIn P a2) (h3 : QueriesIn P a3) (h4 : QueriesIn P a4)
    (h5 : QueriesIn P a5) (h6 : QueriesIn P a6) (h7 : QueriesIn P a7) (h8 : QueriesIn P a8)
    (h9 : QueriesIn P a9) (h10 : QueriesIn P a10) (h11 : QueriesIn P a11) (h12 : QueriesIn P a12) :
    QueriesIn P (SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.dispatchAuthQ qE
      a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12) :=
  ⟨h1, queriesIn_compRename _ h2, queriesIn_compRename _ h3, queriesIn_compRename _ h4,
   queriesIn_compRename _ h5, queriesIn_compRename _ h6, queriesIn_compRename _ h7,
   queriesIn_compRename _ h8, queriesIn_compRename _ h9, queriesIn_compRename _ h10,
   queriesIn_compRename _ h11, queriesIn_compRename _ h12⟩

private theorem a1s2KindHandleH_gdh58 (S : Setup) (b : QueryBudget) :
    QueriesIn (fun g => gdh58InRangeB g = true) (a1s2KindHandleH S b) := by
  unfold a1s2KindHandleH
  refine queriesIn_dispatchAuthQ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine queriesIn_of_compTagsAllB gdh58InRangeB _ ?_; rw [compTagsAllB_eq_fast]
    refine compTagsAllBFast_mono fGdh58TagB_imp _ ?_
    unfold a1sArm_initPrin fgCoreArm_initPrin
    simp only [compTagsAllBFast_a1sWrapNonSendArm, compTagsAllBFast_bind, compTagsAllBFast_ret, compTagsAllBFast_liftGdh1, bAnd]
    kernel_rfl
  · refine queriesIn_of_compTagsAllB gdh58InRangeB _ ?_; rw [compTagsAllB_eq_fast]
    refine compTagsAllBFast_mono fGdh58TagB_imp _ ?_
    unfold a1sArm_corrupt fgCoreArm_corrupt
    simp only [compTagsAllBFast_a1sWrapNonSendArm, compTagsAllBFast_bind, compTagsAllBFast_ret, compTagsAllBFast_liftGdh1, bAnd]
    kernel_rfl
  · refine queriesIn_of_compTagsAllB gdh58InRangeB _ ?_; rw [compTagsAllB_eq_fast]
    refine compTagsAllBFast_mono fGdh58TagB_imp _ ?_
    unfold a1sArm_genSPKH fgCoreArm_genSPKH
    simp only [compTagsAllBFast_a1sWrapNonSendArm, compTagsAllBFast_bind, compTagsAllBFast_ret, compTagsAllBFast_liftCs1, bAnd]
    kernel_rfl
  · refine queriesIn_of_compTagsAllB gdh58InRangeB _ ?_; rw [compTagsAllB_eq_fast]
    refine compTagsAllBFast_mono fGdh58TagB_imp _ ?_
    unfold a1sArm_genOPK fgCoreArm_genOPK
    simp only [compTagsAllBFast_a1sWrapNonSendArm, compTagsAllBFast_bind, compTagsAllBFast_ret, compTagsAllBFast_liftGdh1, bAnd]
    kernel_rfl
  · refine queriesIn_of_compTagsAllB gdh58InRangeB _ ?_; rw [compTagsAllB_eq_fast]
    exact compTagsAllBFast_mono fGdh58NoSigTagB_imp_gdh58 _ (a1sArm_sendH_fGdh58NoSig S _ true)
  · refine queriesIn_of_compTagsAllB gdh58InRangeB _ ?_; rw [compTagsAllB_eq_fast]
    exact compTagsAllBFast_mono fGdh58NoSigTagB_imp_gdh58 _ (a1sArm_sendH_fGdh58NoSig S _ false)
  · refine queriesIn_of_compTagsAllB gdh58InRangeB _ ?_; rw [compTagsAllB_eq_fast]
    exact compTagsAllBFast_mono fGdh58TagB_imp _ (a1sArm_recv_fGdh58 S _ true)
  · refine queriesIn_of_compTagsAllB gdh58InRangeB _ ?_; rw [compTagsAllB_eq_fast]
    exact compTagsAllBFast_mono fGdh58TagB_imp _ (a1sArm_recv_fGdh58 S _ false)
  · refine queriesIn_of_compTagsAllB gdh58InRangeB _ ?_; rw [compTagsAllB_eq_fast]
    refine compTagsAllBFast_mono fGdh58TagB_imp _ ?_
    unfold a1sArm_roQuery fgCoreArm_roQuery
    simp only [compTagsAllBFast_a1sWrapNonSendArm, compTagsAllBFast_bind, compTagsAllBFast_caseOpt,
      compTagsAllBFast_ret, compTagsAllBFast_liftGdh1, compTagsAllBFast_liftGdh0,
      compTagsAllBFast_avlSearchB192, compTagsAllBFast_avlInsertAtPath, bAnd]
    kernel_rfl
  · refine queriesIn_of_compTagsAllB gdh58InRangeB _ ?_; rw [compTagsAllB_eq_fast]
    refine compTagsAllBFast_mono fGdh58TagB_imp _ ?_
    unfold a1sArm_roRootQueryH fgCoreArm_roRootQueryH
    simp only [compTagsAllBFast_a1sWrapNonSendArm, compTagsAllBFast_bind, compTagsAllBFast_ite,
      compTagsAllBFast_caseOpt, compTagsAllBFast_ret, compTagsAllBFast_liftGdh1, compTagsAllBFast_liftGdh0,
      compTagsAllBFast_avlSearchPair32, compTagsAllBFast_avlInsertAtPath, bAnd]
    kernel_rfl
  · refine queriesIn_of_compTagsAllB gdh58InRangeB _ ?_; rw [compTagsAllB_eq_fast]
    unfold a1sArm_revealDh SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.fgCoreArm_revealDh
    simp only [compTagsAllBFast_a1sWrapNonSendArm, compTagsAllBFast_ret]
  · refine queriesIn_of_compTagsAllB gdh58InRangeB _ ?_; rw [compTagsAllB_eq_fast]
    refine compTagsAllBFast_mono fGdh58TagB_imp _ ?_
    unfold a1sArm_registerKey fgCoreArm_registerKey
    simp only [compTagsAllBFast_a1sWrapNonSendArm, compTagsAllBFast_bind, compTagsAllBFast_ret, compTagsAllBFast_liftGdh1, bAnd]
    kernel_rfl

private theorem a1sArm_roQuery_noVar (F : AuthKindFuels) :
    compTagsAllB (fun g => !isVarSigDdhTagB g) (a1sArm_roQuery F) = true := by
  rw [compTagsAllB_eq_fast]
  unfold a1sArm_roQuery fgCoreArm_roQuery
  simp only [compTagsAllBFast_a1sWrapNonSendArm, compTagsAllBFast_bind, compTagsAllBFast_caseOpt,
    compTagsAllBFast_ret, compTagsAllBFast_liftGdh1, compTagsAllBFast_liftGdh0,
    compTagsAllBFast_avlSearchB192, compTagsAllBFast_avlInsertAtPath, bAnd]
  kernel_rfl

private theorem a1sArm_roRootQueryH_noVar (F : AuthKindFuels) :
    compTagsAllB (fun g => !isVarSigDdhTagB g) (a1sArm_roRootQueryH F) = true := by
  rw [compTagsAllB_eq_fast]
  unfold a1sArm_roRootQueryH fgCoreArm_roRootQueryH
  simp only [compTagsAllBFast_a1sWrapNonSendArm, compTagsAllBFast_bind, compTagsAllBFast_ite,
    compTagsAllBFast_caseOpt, compTagsAllBFast_ret,
    compTagsAllBFast_liftGdh1, compTagsAllBFast_liftGdh0,
    compTagsAllBFast_avlSearchPair32, compTagsAllBFast_avlInsertAtPath, bAnd]
  kernel_rfl

private theorem a1sArm_sendH_sigZero (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (a1sArm_sendH S F opk).queries authChalIfaceSigQueryWeight samplerZeroQueryWeight = 0 :=
  queries_zero_of_tagB notSigTagB _
    (fun g hg => by rcases g with _ | (_ | _) <;> [rfl; cases hg; rfl]) _
    (by
      rw [compTagsAllB_eq_fast]
      exact compTagsAllBFast_mono fGdh58NoSigTagB_imp_noSig _ (a1sArm_sendH_fGdh58NoSig S F opk))

private theorem a1sArm_genSPKH_unit_le (F : AuthKindFuels) :
    (a1sArm_genSPKH F).queries (fun _ => 1) (fun _ => 0) ≤ 6 := by
  have h : (match compFlatUnitQ (a1sArm_genSPKH F) with
      | some n => decide (n ≤ 6) | none => false) = true := by kernel_rfl
  cases hc : compFlatUnitQ (a1sArm_genSPKH F) with
  | none => simp [hc] at h
  | some n => simp [hc] at h; exact (queries_unit_le_of_flat _ hc).trans h

section A1sGuardedQ
attribute [local irreducible] a1sArm_initPrin a1sArm_corrupt a1sArm_genSPKH a1sArm_genOPK
  a1sArm_roQuery a1sArm_roRootQueryH a1sArm_revealDh a1sArm_registerKey a1sArm_sendH a1sArm_recv

private theorem a1s_handle_guardedQ {S : Setup} {b : QueryBudget} {w : ℕ} (hw : 0 < w)
    (s : a1s2ShadowStTy.denote) (t : AuthQuery S)
    (hQ : compQFit (I := PqCanonKeyIndArmLeaves.kiSdJ w hw)
      (SdShReS w hw) SigDdhDomQ
      (reSampC (pqBaseSampFn w hw) (canonAuTruncC tightWidths (a1s2KindHandleH S b)))
      (SdQEnv s t)) :
    GuardedQueriesWithin (PqCanonKeyIndArmLeaves.kiSdJ w hw)
      (SdShReS w hw) SigDdhDomQ (fun _ => 1)
      (pqCanonQKind S b (b.q_ro + b.q_roRoot) (authQueryKind t))
      (wireEval (reSampC (pqBaseSampFn w hw) (canonAuTruncC tightWidths (a1s2KindHandleH S b)))
        (SdQEnv s t)) := by
  let F := SdF S b
  have hKOn : F.K_on = min b.q_on b.q_total := AuthKindFuels.K_on_eq_M_on S b
  have hKRo : F.K_ro ≤ min (b.q_ro + b.q_roRoot) b.q_total + min b.q_on b.q_total :=
    AuthKindFuels.K_ro_le_sum S b
  have h0 : ∀ {Γ} (a : SdComp Γ (.prod ArTy a1s2ShadowStTy))
      {P D}, a.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ P →
      a.queries authChalIfaceSigQueryWeight samplerZeroQueryWeight ≤ 2 →
      a.queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ D →
      P + D ≤ 196 + 32 * min F.K_on S.N_dh + 5 * F.K_ro →
      a.queries (fun _ => 1) (fun _ => 0) ≤ pqCanonQKind S b (b.q_ro + b.q_roRoot) 0 :=
    fun a _ _ hp hs hd hPD => (queries_unit_le_sum a).trans
      (by dsimp only [pqCanonQKind, Matrix.cons_val_zero]; omega)
  have h1 : ∀ {Γ} (a : SdComp Γ (.prod ArTy a1s2ShadowStTy))
      {P D}, a.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ P →
      a.queries authChalIfaceSigQueryWeight samplerZeroQueryWeight = 0 →
      a.queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ D →
      P + D ≤ 4 + 4 * F.K_on →
      a.queries (fun _ => 1) (fun _ => 0) ≤ pqCanonQKind S b (b.q_ro + b.q_roRoot) 1 :=
    fun a _ _ hp hs hd hPD => (queries_unit_le_sum a).trans
      (by dsimp only [pqCanonQKind, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons]; omega)
  have hSnd (opk : Bool) := h0 (a1sArm_sendH S F opk) (a1sArm_sendH_prim_le S F opk)
    ((a1sArm_sendH_sigZero S F opk).le.trans (Nat.zero_le 2)) (a1sArm_sendH_ddh_le S F opk) (by omega)
  have hRcv (opk : Bool) := h0 (a1sArm_recv S F opk) (a1sArm_recv_prim_le S F opk)
    (a1sArm_recv_sig_le S F opk) (a1sArm_recv_ddh_le S F opk) (by omega)
  exact fg_handle_guardedQ hw (a1sArm_initPrin F) (a1sArm_corrupt F) (a1sArm_genSPKH F)
    (a1sArm_genOPK F) (a1sArm_sendH S F true) (a1sArm_sendH S F false) (a1sArm_recv S F true)
    (a1sArm_recv S F false) (a1sArm_roQuery F) (a1sArm_roRootQueryH F) (a1sArm_revealDh F)
    (a1sArm_registerKey F) s t hQ
    (h0 _ (a1sArm_initPrin_prim_le S F) (a1sArm_initPrin_sig_le F) (a1sArm_initPrin_ddh_le F) (by omega))
    (h0 _ (a1sArm_corrupt_prim_le S F) (a1sArm_corrupt_sig_le F) (a1sArm_corrupt_ddh_le F) (by omega))
    ((a1sArm_genSPKH_unit_le F).trans (by dsimp only [pqCanonQKind, Matrix.cons_val_zero]; omega))
    (h0 _ (a1sArm_genOPK_prim_le S F) (a1sArm_genOPK_sig_le F) (a1sArm_genOPK_ddh_le F) (by omega))
    (hSnd true) (hSnd false) (hRcv true) (hRcv false)
    (h1 _ (a1sArm_roQuery_prim_le F) (a1sArm_roQuery_sig_eq F) (a1sArm_roQuery_ddh_le F) (by omega))
    (h1 _ (a1sArm_roRootQueryH_prim_le F) (a1sArm_roRootQueryH_sig_eq F) (a1sArm_roRootQueryH_ddh_le F) (by omega))
    (h0 _ (a1sArm_revealDh_prim_le S F) (a1sArm_revealDh_sig_le F) (a1sArm_revealDh_ddh_le F) (by omega))
    (h0 _ (a1sArm_registerKey_prim_le S F) (a1sArm_registerKey_sig_le F) (a1sArm_registerKey_ddh_le F) (by omega))

end A1sGuardedQ

/-! ## §2. `a1sSendCheckLegCH`, `a1s2KindInit`, & `a1s2KindFinish` Relational Certs -/

private def patA1sSendCheck : List FgCapPat := [.minOnNdh, .o1, .o1]
private abbrev patRoQ : List FgCapPat := [.cK, .cK, .cK, .o1, .cK]
private abbrev patRoRoot : List FgCapPat := [.cK, .o1, .cK]

private theorem legA1sSendCheck_caps (S : Setup) (F : AuthKindFuels) :
    compLoopCaps SdI (mapComp tlAuthSigDdh (a1sSendCheckLegCH S F)) =
      patA1sSendCheck.map (fgCapPatVal S F) :=
  (compLoopCaps_eq_acc SdI (mapComp tlAuthSigDdh (a1sSendCheckLegCH S F))).trans (by kernel_rfl)

private theorem legA1sSendCheck_lits (S : Setup) (F : AuthKindFuels) :
    compLitsLeBI SdI rfl (2 ^ 32)
      (mapComp tlAuthSigDdh (a1sSendCheckLegCH S F)) = true :=
  (compLitsLeBI_sd_eq_fast (2 ^ 32) (mapComp tlAuthSigDdh (a1sSendCheckLegCH S F))).trans (by kernel_rfl)

private theorem legA1sSendCheck_dom (S : Setup) (F : AuthKindFuels) :
    checkWp1 (.any, (respOnOutW, fgA1sStShpW nNext), ()) 90000000 20000000 0 0
      (evalCompR SdI pqSigDdhHooksDom true [o1, o1, o1]
        (.cons (fgA1sStShpW n0N, sendShW) .nil)
        (mapComp tlAuthSigDdh (a1sSendCheckLegCH S F))) = true :=
  checkWp1_sdDom _ _ _ _ _ _ _ _ (by kernel_rfl)

private theorem legA1sSendCheck_short (S : Setup) (F : AuthKindFuels) :
    PqAuthRegimeArms.checkShort
      (evalCompR SdI pqSigDdhHooksShort true [o1, o1, o1]
        (.cons (fgA1sStShpW n0N, sendShW) .nil)
        (mapComp tlAuthSigDdh (a1sSendCheckLegCH S F))) = true :=
  checkShort_sdShort _ _ _ (by kernel_rfl)

private theorem legA1sSendCheck_hon (S : Setup) (F : AuthKindFuels) :
    checkHon1 (.any, (respBaseOutH S, fgA1sStShpH nNext), ())
      (evalCompR SdI pqSigDdhHooksHonest true [o1, o1, o1]
        (.cons (fgA1sStShpH n0N, sendShW) .nil)
        (mapComp tlAuthSigDdh (a1sSendCheckLegCH S F))) = true :=
  checkHon1_sdHon _ _ _ _ (by kernel_rfl)

private theorem a1sInit_dom_cert (S : Setup) (b : QueryBudget) :
    checkWp1 ((), fgA1sShadowShpW n0N) 10000000 0 0 0
      (evalCompR SdI pqSigDdhHooksDom false []
        (.cons b32 .nil) (a1s2KindInit S b)) = true := by kernel_rfl

private theorem a1sInit_hon_cert (S : Setup) (b : QueryBudget) :
    checkHon1 ((), fgA1sShadowShpH n0N)
      (evalCompR SdI pqSigDdhHooksHonest false []
        (.cons b32 .nil) (a1s2KindInit S b)) = true := by kernel_rfl

private theorem a1sPut_certW :
    AuthGdhReach2.checkExprWp (fgA1sStShpW nNext) 100000 0 0 0
      (PqAuthRegimeExpr.evalExprR true []
        (.cons (fgA1sStShpW n0N) (.cons (fgSimShpW nNext, n0N) .nil))
        (a1sPutSimSigBE (Γ := [embedTy a1sStTy,
          .prod (embedTy fgSimTy) .nat])
          .v0 .v1)) = true := by kernel_rfl

private theorem a1sPut_certH :
    AuthGdhReach2.checkExprWp (fgA1sStShpH nNext) 100000 0 0 0
      (PqAuthRegimeExpr.evalExprR true []
        (.cons (fgA1sStShpH n0N) (.cons (fgSimShpH nNext, n0N) .nil))
        (a1sPutSimSigBE (Γ := [embedTy a1sStTy,
          .prod (embedTy fgSimTy) .nat])
          .v0 .v1)) = true := by kernel_rfl

private theorem a1sInit_noVar (S : Setup) (b : QueryBudget) :
    compTagsAllB (fun g => !isVarSigDdhTagB g) (clampPhase1 (a1s2KindInit S b)) = true := by
  kernel_rfl

private theorem a1sFin_noVar :
    compTagsAllB (fun g => !isVarSigDdhTagB g) a1s2KindFinish = true := by kernel_rfl

private theorem a1sInit_caps (S : Setup) (b : QueryBudget) :
    compLoopCaps SdI (a1s2KindInit S b) = [] := by kernel_rfl

private def a1sRoQCore (F : AuthKindFuels) :
    SdComp [PB 192, a1s2ShadowStTy, AqTy]
      fgCoreOutTy :=
  fgCoreArm_roQuery (Γ := [PB 192, a1s2ShadowStTy, AqTy]) F
    (a1sSimAtomicE (.fst .v1)) (a1sSigBAtomicE (.fst .v1)) (.snd .v1) .v0

private theorem a1sArm_roQuery_eq (F : AuthKindFuels) :
    a1sArm_roQuery F = a1sWrapNonSendArm F .v1 (a1sRoQCore F) := rfl

private abbrev a1sRoRootCore (F : AuthKindFuels) :=
  fgCoreArm_roRootQueryH (Γ := [.prod (PB 32) (PB 32), a1s2ShadowStTy, AqTy]) F
    (a1sSimAtomicE (.fst .v1)) (a1sSigBAtomicE (.fst .v1)) (.snd .v1) .v0

private theorem a1sRoQ_caps (S : Setup) (F : AuthKindFuels) :
    compLoopCaps SdI (a1sRoQCore F) = patRoQ.map (fgCapPatVal S F) := by
  rw [compLoopCaps_eq_acc]; unfold a1sRoQCore fgCoreArm_roQuery
  refine compLoopCapsAtAcc_bind_eq ?_ rfl
  refine compLoopCapsAtAcc_bind_eq ?_ (compLoopCapsAtAcc_liftGdh1_eq (caps_roParsedPrePos _) rfl)
  refine compLoopCapsAtAcc_caseOpt_eq
    (r₃ := [fgCapPatVal S F .cK, fgCapPatVal S F .o1, fgCapPatVal S F .cK]) ?_ ?_ rfl
  · refine compLoopCapsAtAcc_bind_eq ?_ (compLoopCapsAtAcc_avlSearchB192_eq F.K_cap rfl)
    refine compLoopCapsAtAcc_bind_eq ?_ (compLoopCapsAtAcc_liftGdh1_eq (caps_fgSessScan F.K_on _) rfl)
    refine compLoopCapsAtAcc_caseOpt_eq rfl ?_ rfl
    refine compLoopCapsAtAcc_caseOpt_eq rfl ?_ rfl
    refine compLoopCapsAtAcc_bind_eq ?_ (compLoopCapsAtAcc_liftGdh0_eq (caps_sampleDrKey96 _))
    exact compLoopCapsAtAcc_bind_eq rfl (compLoopCapsAtAcc_avlInsertAtPath_eq F.K_cap rfl)
  · refine compLoopCapsAtAcc_bind_eq ?_ (compLoopCapsAtAcc_avlSearchB192_eq F.K_cap rfl)
    refine compLoopCapsAtAcc_caseOpt_eq rfl ?_ rfl
    refine compLoopCapsAtAcc_bind_eq ?_ (compLoopCapsAtAcc_liftGdh0_eq (caps_sampleDrKey96 _))
    exact compLoopCapsAtAcc_bind_eq rfl (compLoopCapsAtAcc_avlInsertAtPath_eq F.K_cap rfl)
private theorem a1sRoQ_lits (F : AuthKindFuels) :
    compLitsLeBI SdI rfl (2 ^ 32) (a1sRoQCore F) = true := by
  rw [compLitsLeBI_sd_eq_fast]; unfold a1sRoQCore fgCoreArm_roQuery
  refine compLitsLeBSdFast_bind_eq rfl ?_
  refine compLitsLeBSdFast_bind_eq (compLitsLeBSdFast_liftGdh1_eq rfl (by kernel_rfl)) ?_
  refine compLitsLeBSdFast_caseOpt_eq rfl ?_ ?_
  · refine compLitsLeBSdFast_bind_eq (compLitsLeBSdFast_avlSearchB192_eq F.K_cap rfl rfl) ?_
    refine compLitsLeBSdFast_caseOpt_eq rfl ?_ rfl
    refine compLitsLeBSdFast_bind_eq (compLitsLeBSdFast_liftGdh0_eq (by kernel_rfl)) ?_
    exact compLitsLeBSdFast_bind_eq (compLitsLeBSdFast_avlInsertAtPath_eq F.K_cap rfl rfl rfl rfl) rfl
  · refine compLitsLeBSdFast_bind_eq (compLitsLeBSdFast_avlSearchB192_eq F.K_cap rfl rfl) ?_
    refine compLitsLeBSdFast_bind_eq (compLitsLeBSdFast_liftGdh1_eq rfl (by kernel_rfl)) ?_
    refine compLitsLeBSdFast_caseOpt_eq rfl ?_ rfl
    refine compLitsLeBSdFast_caseOpt_eq rfl ?_ rfl
    refine compLitsLeBSdFast_bind_eq (compLitsLeBSdFast_liftGdh0_eq (by kernel_rfl)) ?_
    exact compLitsLeBSdFast_bind_eq (compLitsLeBSdFast_avlInsertAtPath_eq F.K_cap rfl rfl rfl rfl) rfl
private theorem a1sRoQ_dom (S : Setup) (F : AuthKindFuels) :
    checkWp2 respOffOutW ((fgSimShpW nNext, n0N), fgAuxShpW nNext) 55000000 800000 0 15000000
      (evalCompR SdI pqSigDdhHooksDom true (patRoQ.map fgCapPatTag)
        (.cons bMaxM (.cons (fgA1sShadowShpW n0N) (.cons (authQueryOffShpC S) .nil)))
        (a1sRoQCore F)) = true :=
  checkWp2_sdDom (a1sRoQCore F) _ _ _ _ _ _ _ _ (by kernel_rfl)
private theorem a1sRoQ_hon (S : Setup) (F : AuthKindFuels) :
    checkHon2 (respBaseOutH S) ((fgSimShpH nNext, n0N), fgAuxShpW nNext)
      (evalCompR SdI pqSigDdhHooksHonest true (patRoQ.map fgCapPatTag)
        (.cons bMaxM (.cons (fgA1sShadowShpH n0N) (.cons (authQueryOffShpC S) .nil)))
        (a1sRoQCore F)) = true :=
  checkHon2_sdHon (a1sRoQCore F) _ _ _ _ (by kernel_rfl)

private theorem a1sRoRoot_caps (S : Setup) (F : AuthKindFuels) :
    compLoopCaps SdI (a1sRoRootCore F) = patRoRoot.map (fgCapPatVal S F) := by
  rw [compLoopCaps_eq_acc]; unfold a1sRoRootCore fgCoreArm_roRootQueryH
  refine compLoopCapsAtAcc_bind_eq ?_ rfl
  refine compLoopCapsAtAcc_bind_eq ?_
    (compLoopCapsAtAcc_ite_eq rfl (compLoopCapsAtAcc_liftGdh1_eq (caps_mkSecretPos _) rfl) rfl)
  refine compLoopCapsAtAcc_bind_eq ?_ (compLoopCapsAtAcc_avlSearchPair32_eq F.K_cap rfl)
  refine compLoopCapsAtAcc_bind_eq ?_
    (compLoopCapsAtAcc_ite_eq rfl (compLoopCapsAtAcc_liftGdh1_eq (caps_rootSessScan F.K_on _) rfl) rfl)
  refine compLoopCapsAtAcc_caseOpt_eq rfl ?_ rfl
  refine compLoopCapsAtAcc_caseOpt_eq rfl ?_ rfl
  refine compLoopCapsAtAcc_bind_eq ?_ (compLoopCapsAtAcc_liftGdh0_eq (caps_sampleRootPair64 _))
  exact compLoopCapsAtAcc_bind_eq rfl (compLoopCapsAtAcc_avlInsertAtPath_eq F.K_cap rfl)
private theorem a1sRoRoot_lits (F : AuthKindFuels) :
    compLitsLeBI SdI rfl (2 ^ 32) (a1sRoRootCore F) = true := by
  rw [compLitsLeBI_sd_eq_fast]; unfold a1sRoRootCore fgCoreArm_roRootQueryH
  refine compLitsLeBSdFast_bind_eq rfl ?_
  refine compLitsLeBSdFast_bind_eq
    (compLitsLeBSdFast_ite_eq rfl (compLitsLeBSdFast_liftGdh1_eq rfl (by kernel_rfl)) rfl) ?_
  refine compLitsLeBSdFast_bind_eq (compLitsLeBSdFast_avlSearchPair32_eq F.K_cap rfl rfl) ?_
  refine compLitsLeBSdFast_bind_eq
    (compLitsLeBSdFast_ite_eq rfl (compLitsLeBSdFast_liftGdh1_eq rfl (by kernel_rfl)) rfl) ?_
  refine compLitsLeBSdFast_caseOpt_eq rfl ?_ rfl
  refine compLitsLeBSdFast_caseOpt_eq rfl ?_ rfl
  refine compLitsLeBSdFast_bind_eq (compLitsLeBSdFast_liftGdh0_eq (by kernel_rfl)) ?_
  exact compLitsLeBSdFast_bind_eq (compLitsLeBSdFast_avlInsertAtPath_eq F.K_cap rfl rfl rfl rfl) rfl
private theorem a1sRoRoot_dom (S : Setup) (F : AuthKindFuels) :
    checkWp2 respOffOutW ((fgSimShpW nNext, n0N), fgAuxShpW nNext) 55000000 800000 0 15000000
      (evalCompR SdI pqSigDdhHooksDom true (patRoRoot.map fgCapPatTag)
        (.cons (bMaxM, bMaxM) (.cons (fgA1sShadowShpW n0N) (.cons (authQueryOffShpC S) .nil)))
        (a1sRoRootCore F)) = true :=
  checkWp2_sdDom (a1sRoRootCore F) _ _ _ _ _ _ _ _ (by kernel_rfl)
private theorem a1sRoRoot_hon (S : Setup) (F : AuthKindFuels) :
    checkHon2 (respBaseOutH S) ((fgSimShpH nNext, n0N), fgAuxShpW nNext)
      (evalCompR SdI pqSigDdhHooksHonest true (patRoRoot.map fgCapPatTag)
        (.cons (bMaxM, bMaxM) (.cons (fgA1sShadowShpH n0N) (.cons (authQueryOffShpC S) .nil)))
        (a1sRoRootCore F)) = true :=
  checkHon2_sdHon (a1sRoRootCore F) _ _ _ _ (by kernel_rfl)

private theorem a1sInit_lits {S : Setup} {b : QueryBudget} {N0 : ℕ}
    (hS : SetupFits32 S) (hb : b.q_total ≤ N0) (hN : 2 ^ 32 ≤ N0) :
    CompNatLitsOk SdI N0 (PqAuthRegimePrim.AuthAtomicSmpOk N0) (a1s2KindInit S b) := by
  have hNid : S.N_id ≤ N0 := hS.1.trans hN
  have hMin : min b.q_total (min S.N_spk_tot S.N_recv) ≤ N0 := (Nat.min_le_left _ _).trans hb
  dsimp only [a1s2KindInit, a1sInit2Dsl, CompNatLitsOk, PqAuthRegimeExpr.ExprNatLitsOk,
    PqAuthRegimePrim.AuthAtomicSmpOk, bindV,
    letV,
    a1sMk,
    a1sDummyPa,
    emptySimE,
    emptyAuthStE,
    emptyFgAuthShadowAuxE,
    emptyFgRoAvlE,
    emptyFgRootRoAvlE,
    fgAuxMkE,
    emptyRoAvlE,
    avlEmptyE,
    mapComp, mapExpr,
    mapSamp,
    tlAuthSigDdh,
    aiAuthSigDdh]
  repeat (first | exact trivial | exact Nat.zero_le _ | exact hNid | exact hMin | constructor)

private theorem a1sFin_dom_cert :
    checkWp1 (bC 1569, b64) 10000000 0 0 0
      (evalCompR SdI pqSigDdhHooksDom true []
        (.cons (fgA1sShadowShpW n0N) (.cons BoolAbs.top .nil))
        a1s2KindFinish) = true := by kernel_rfl

private theorem a1sFin_caps : compLoopCaps SdI a1s2KindFinish = [] := by kernel_rfl
private theorem a1sFin_lits :
    compLitsLeBI SdI rfl (2 ^ 32) a1s2KindFinish = true := by kernel_rfl

private theorem a1s2KindInit_dom {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) {x : Bytes} (hx : x.length ≤ 2 ^ 20) :
    SdDomOk w
      (clampPhase1 (a1s2KindInit S b)) (.cons x .nil)
      (fun v => SatR w 0 (fgN0 b 0) (fgA1sShadowShpW n0N) v.2)
      50000000 := by
  have hc := fgCtx hs (M := 0) (Nat.zero_le _) (Nat.zero_le _)
  have hN := fgN0_ge_2p32 b 0
  have hqN : b.q_total ≤ fgN0 b 0 := by dsimp only [fgN0]; omega
  have hTk : AbsVal.Sat pqBaseAbs w (PB 32) (RShp.toAbsVal 0 0 (fgN0 b 0) (PB 32) b32) (x.take 32) :=
    sat_pbDom (by rw [List.length_take]; exact Nat.min_le_left _ _)
  have hTkF : VfW w (PB 32) (x.take 32) :=
    pb32_valFitsW hs.1.1 (by rw [List.length_take]; omega)
  refine compOkAt_mono (compOkAt_clampPhase1_pb32 hs.1.1 hs.1.2 rfl (a1s2KindInit S b) x hx
    (compOkAt_of_checkWp1F rfl hc
      (pqSigDdhHooksDom_sound_plus hs.1.2 (Nat.zero_le _)) (a1sInit_dom_cert S b)
      (by rw [a1sInit_caps]; trivial) (fgTagsSmall_of_pat []) (a1sInit_lits hs.2.2.2.1 hqN hN)
      (.cons (x.take 32) .nil) (envFitsW_singleton hTkF) (absEnvSat_singleton hTk)
      (fun _ h => h.2) (by omega : 10000000 + 0 * _ + 0 * _ + 0 * _ ≤ 10000000)))
    (fun _ h => h) (by omega)

private theorem a1s2KindInit_hon {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) {x : Bytes} (hx : x.length ≤ 32) :
    ∀ v ∈ gsupp SdI SdHonA
      (wireEval (clampPhase1 (a1s2KindInit S b)) (.cons x .nil)),
      SatR w 0 (fgN0 b 0) (fgA1sShadowShpH n0N) v.2 := by
  have hc := fgCtx hs (M := 0) (Nat.zero_le _) (Nat.zero_le _)
  have hN := fgN0_ge_2p32 b 0
  have hqN : b.q_total ≤ fgN0 b 0 := by dsimp only [fgN0]; omega
  have hTk : AbsVal.Sat pqBaseAbs w (PB 32) (RShp.toAbsVal 0 0 (fgN0 b 0) (PB 32) b32) (x.take 32) :=
    sat_pbDom (by rw [List.length_take]; exact Nat.min_le_left _ _)
  have hTkF : VfW w (PB 32) (x.take 32) :=
    pb32_valFitsW hs.1.1 (by rw [List.length_take]; omega)
  obtain ⟨_, hOk⟩ := compOkAt_of_checkHon1F rfl hc pqSigDdhHooksHonest_sound
    (a1sInit_hon_cert S b) (by rw [a1sInit_caps]; trivial) (fgTagsSmall_of_pat [])
    (a1sInit_lits hs.2.2.2.1 hqN hN)
    (.cons (x.take 32) .nil) (envFitsW_singleton hTkF) (absEnvSat_singleton hTk) (fun _ h => h.2)
  exact (compOkAt_clampPhase1_pb32 hs.1.1 hs.1.2 rfl (a1s2KindInit S b) x
    (hx.trans (by decide)) hOk).2.1

private theorem a1s2KindFinish_dom {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : k ≤ 2 * b.q_total + 2)
    {s : a1s2ShadowStTy.denote} (bv : Bool)
    (hR : SatR w 0 (fgN0 b k) (fgA1sShadowShpW n0N) s) :
    SdDomOk w
      a1s2KindFinish (.cons s (.cons bv .nil))
      (fun o => o.1.length ≤ 1569 ∧ o.2.length ≤ 64) 10000000 := by
  have hc := fgCtx hs (M := 0) (Nat.zero_le _) hk
  exact certSD_dom1 hc a1sFin_dom_cert (by rw [a1sFin_caps]; trivial) (fgTagsSmall_of_pat [])
    a1sFin_lits (fgN0_ge_2p32 b k) (.cons s (.cons bv .nil))
    ⟨sat_a1sShadowW_to_fits hc hR, trivial, trivial⟩ ⟨hR, trivial, trivial⟩
    (fun o ho => ⟨ho.1.1, ho.2.1⟩) (by omega)

/-! ## §3. Full 12-Arm `a1s2KindHandleH` Certificates -/

private abbrev sigOnCap (F : AuthKindFuels) : ℕ :=
  3800000000 + 320000000 * F.K_on + 2000000 * F.K_ro

private theorem sig_tB_on_of_wp {S : Setup} {b : QueryBudget} {n hCost cAt ex : ℕ}
    {sp : ArmSplitNums} (hcH : cAt ≤ hCost) (hcSp : cAt ≤ 58 * sp.cOn)
    (hEx : ex ≤ sigOnCap (SdF S b))
    (hSpOn : sp.cOn = 1800 * (SdF S b).K_ro +
      40000 * (SdF S b).K_on +
      30000 * min (SdF S b).K_on S.N_dh + 200026) :
    35 * cAt + ex ≤ fgTBOn b n hCost sp := by
  have hKon := AuthKindFuels.K_on_le_q_total S b
  have hKro := AuthKindFuels.K_ro_le_q_total S b
  have hKon0 : (SdF S b).K_on ≤ authKindCounts b 0 := by
    have := AuthKindFuels.K_on_eq_M_on S b
    dsimp only [SdF, AuthKindFuels.ofBudget, authKindCounts] at *; omega
  dsimp only [SdF, fgTBOn, sigOnCap] at *
  exact le_min (by omega) (by rw [hSpOn] at hcSp ⊢; omega)

private theorem compQFit_a1sDelegate {A : AnsPred SdI}
    {Q : ∀ g : SdI.Tag, (SdI.dom g).denote → Prop}
    {F : AuthKindFuels} {Γ} (stE : AtExpr Γ a1s2ShadowStTy)
    (core : SdComp Γ
      fgCoreOutTy)
    (ρ : Env Γ) (hCore : compQFit A Q core ρ) :
    compQFit A Q (a1sDelegateCoreArm F stE core) ρ := by
  dsimp only [a1sDelegateCoreArm, compQFit]; split_ifs
  refine ⟨trivial, fun x hx => ?_⟩
  cases mem_gsupp_pure hx
  exact ⟨PqAuthRegimeArms.compQFit_compRename_eq Var.succ
    (PqAuthRegimeArms.pullEnv_of_get _ _ _ (fun _ _ => rfl)) hCore, fun _ _ => trivial⟩

private theorem compQFit_a1sWrap {A : AnsPred SdI}
    {Q : ∀ g : SdI.Tag, (SdI.dom g).denote → Prop}
    {F : AuthKindFuels} {Γ} (stE : AtExpr Γ a1s2ShadowStTy)
    (core : SdComp Γ
      fgCoreOutTy)
    (ρ : Env Γ) (hCore : compQFit A Q core ρ) :
    compQFit A Q (a1sWrapNonSendArm F stE core) ρ := by
  dsimp only [a1sWrapNonSendArm, compQFit]; split_ifs
  exact compQFit_a1sDelegate stE core ρ hCore

section A1sHandleCerts
attribute [local irreducible] a1sArm_roQuery a1sArm_roRootQueryH a1sArm_sendH a1sArm_recv
  a1sWrapNonSendArm a1sDelegateCoreArm a1sSendCheckLegCH a1sRoQCore

private abbrev a1sView (F : AuthKindFuels) : FgCoreView a1s2ShadowStTy a1s2ShadowStTy where
  paE := a1sCaseAPa2AtomicE (.fst .v1)
  simE := a1sSimAtomicE (.fst .v1)
  sigBE := a1sSigBAtomicE (.fst .v1)
  auxE := .snd .v1
  wrap core := a1sWrapNonSendArm F .v1 core

private abbrev a1sSpecArms (S : Setup) (F : AuthKindFuels) : FgSpecArms a1s2ShadowStTy where
  sendT := a1sArm_sendH S F true
  sendF := a1sArm_sendH S F false
  recvT := a1sArm_recv S F true
  recvF := a1sArm_recv S F false
  roQ := a1sArm_roQuery F
  roRoot := a1sArm_roRootQueryH F

private abbrev a1sChkOutTy : Ty pqAtomicSig :=
  .sum (.prod ArTy (embedTy a1sStTy)) .unit

private theorem sEnvF {w : ℕ} {pTy : SdT} {p : pTy.denote}
    {st : a1s2ShadowStTy.denote} {q : AqTy.denote}
    (hst : VfW w a1s2ShadowStTy st) (hq : VfW w AqTy q)
    (hp : VfW w pTy p) :
    EfW w (.cons (t := pTy) p (.cons st (.cons q .nil))) :=
  ⟨hp, hst, hq, trivial⟩

private theorem fgA1sShadowW_leNext :
    RShp.le _ (fgA1sShadowShpW n0N) (fgA1sShadowShpW nNext) = true := by kernel_rfl
private theorem fgA1sShadowH_leNext :
    RShp.le _ (fgA1sShadowShpH n0N) (fgA1sShadowShpH nNext) = true := by kernel_rfl
private theorem fgAuxW_leNext :
    RShp.le _ (fgAuxShpW n0N) (fgAuxShpW nNext) = true := by kernel_rfl
private theorem sendShW_noM : RShp.noM _ sendShW = true := by kernel_rfl

private theorem sWrapW {S : Setup} {b : QueryBudget} {w N0 : ℕ}
    (rS : RShp ArTy)
    (hc : RegimeCtx w 0 N0 (SdF S b)) (hN : 2 ^ 32 ≤ N0)
    {pTy : SdT} {p : pTy.denote} {st : a1s2ShadowStTy.denote}
    {q : AqTy.denote}
    (hF : EfW w (.cons (t := pTy) p (.cons st (.cons q .nil))))
    (hSt : SatR w 0 N0 (fgA1sShadowShpW n0N) st)
    (hNone : SatR w 0 N0 rS (.inl ())) {wCore : ℕ}
    (core : SdComp [pTy, a1s2ShadowStTy, AqTy]
      fgCoreOutTy)
    (hCore : SdDomOk w
      core (.cons (t := pTy) p (.cons st (.cons q .nil)))
      (fun o => SatR w 0 N0 rS o.1 ∧
        SatR w 0 N0 (fgSimShpW nNext, n0N) o.2.1 ∧
        SatR w 0 N0 (fgAuxShpW nNext) o.2.2) wCore) :
    SdDomOk w
      (a1sWrapNonSendArm (SdF S b) .v1 core)
      (.cons (t := pTy) p (.cons st (.cons q .nil)))
      (fun o => SatR w 0 N0 rS o.1 ∧
        SatR w 0 N0 (fgA1sShadowShpW nNext) o.2)
      ((310000 + 100000 * (SdF S b).K_on) + wCore) :=
  compOkAt_a1sWrapNonSendArm hc hN rfl .v1 _ core hF trivial rfl hSt a1sPut_certW hSt.1
    hNone (sat_of_le fgA1sShadowW_leNext hSt) (fun _ _ h1 h2 => ⟨h1, h2⟩) hCore

private theorem sWrapH {S : Setup} {b : QueryBudget} {w M N0 : ℕ}
    (rS : RShp ArTy)
    (hc : RegimeCtx w M N0 (SdF S b)) (hN : 2 ^ 32 ≤ N0)
    {pTy : SdT} {p : pTy.denote} {st : a1s2ShadowStTy.denote}
    {q : AqTy.denote}
    (hF : EfW w (.cons (t := pTy) p (.cons st (.cons q .nil))))
    (hSt : SatR w M N0 (fgA1sShadowShpH n0N) st)
    (hNone : SatR w M N0 rS (.inl ()))
    (core : SdComp [pTy, a1s2ShadowStTy, AqTy]
      fgCoreOutTy)
    (hCore : ∃ cap, CompOkAt SdI w SdHonA (fun _ _ => True)
      (pqSigDdhZeroSiteD w) core (.cons (t := pTy) p (.cons st (.cons q .nil)))
      (fun o => SatR w M N0 rS o.1 ∧
        SatR w M N0 (fgSimShpH nNext, n0N) o.2.1 ∧
        SatR w M N0 (fgAuxShpW nNext) o.2.2) cap) :
    ∀ v ∈ gsupp SdI SdHonA
      (wireEval (a1sWrapNonSendArm (SdF S b) .v1 core)
        (.cons (t := pTy) p (.cons st (.cons q .nil)))),
      SatR w M N0 rS v.1 ∧
        SatR w M N0 (fgA1sShadowShpH nNext) v.2 := by
  obtain ⟨_, hC⟩ := hCore
  exact (compOkAt_a1sWrapNonSendArm hc hN rfl .v1 _ core hF trivial rfl
    (sat_of_le fgA1sShadowH_le_W hSt) a1sPut_certH hSt.1 hNone
    (sat_of_le fgA1sShadowH_leNext hSt) (fun _ _ h1 h2 => ⟨h1, h2⟩) hC).2.1

private theorem a1sArm_sendH_dom {S : Setup} {b : QueryBudget} {w N0 : ℕ}
    (hc : RegimeCtx w 0 N0 (SdF S b)) (hN : 2 ^ 32 ≤ N0) (opk : Bool)
    {x : authSendQAtomicTy.denote} {st : a1s2ShadowStTy.denote} {q : AqTy.denote}
    (hF : EfW w (.cons (t := authSendQAtomicTy) x (.cons st (.cons q .nil))))
    (hx : SatR w 0 N0 sendShW x)
    (hSt : SatR w 0 N0 (fgA1sShadowShpW n0N) st) :
    let F := SdF S b
    SdDomOk w
      (a1sArm_sendH S F opk) (.cons (t := authSendQAtomicTy) x (.cons st (.cons q .nil)))
      (fun o => SatR w 0 N0 respOnOutW o.1 ∧
        SatR w 0 N0 (fgA1sShadowShpW nNext) o.2)
      (sigOnCap F) := by
  let F := SdF S b
  let ρ : Env [authSendQAtomicTy, a1s2ShadowStTy, AqTy] :=
    .cons (t := authSendQAtomicTy) x (.cons st (.cons q .nil))
  have hFr := a1sIsFrozenE_ok hc hN (.fst .v1) ρ hF trivial rfl hSt.1
  have hNone : SatR w 0 N0 respOnOutW (.inl ()) := trivial
  have hKeep := sat_of_le fgA1sShadowW_leNext hSt
  have hChk := compOkAt_liftCs1 (wA := 0) (a1sSendCheckLegCH S F) (.pair (.fst .v1) .v0) ρ hF
    ⟨trivial, trivial⟩
    (by simp [Expr.v0, Expr.v1, exprWork])
    (certSD_dom1 hc (legA1sSendCheck_dom S F) (fgCapsOk_of_patEq S b (legA1sSendCheck_caps S F))
      (fgTagsSmall_of_pat patA1sSendCheck) (legA1sSendCheck_lits S F) hN (.cons (st.1, x) .nil)
      (envFitsW_singleton ⟨hF.2.1.1, hF.1⟩) (absEnvSat_singleton ⟨hSt.1, hx⟩) (fun _ h => h) le_rfl)
  let capCase : ℕ := 3700000000 + 299500000 * F.K_on + 2000000 * F.K_ro
  let capElse : ℕ := (90000000 + 20000000 * F.K_on) + capCase
  unfold a1sArm_sendH
  refine compOkAt_mono (compOkAt_ite (we := 10000) (wb := capElse) hFr.1 hFr.2
    (fun _ => compOkAt_ret (cap := capElse) ⟨trivial, trivial⟩ ⟨hNone, hKeep⟩
      (by dsimp only [aNoneAtomicE, Expr.v1, exprWork]
          exact Nat.zero_le _))
    (fun _ => compOkAt_mono (compOkAt_bind hF hChk fun sv hfv hsv =>
      compOkAt_caseSum (e := .v0) (we := 0) (wb := capCase) (envFitsW_cons hfv hF) trivial
        (by simp [Expr.v0, exprWork])
        (fun a ha _ => by
          rw [show sv = .inl a from ha] at hsv
          exact compOkAt_ret (cap := capCase) ⟨trivial, ⟨trivial, trivial⟩⟩
            ⟨hsv.1, hsv.2, sat_of_le fgAuxW_leNext hSt.2⟩
            (by dsimp only [Expr.v0, Expr.v3,
                  exprWork]
                exact Nat.zero_le _))
        (fun u hu _ => by
          let ρ2 := Env.cons (t := .unit) u (.cons (t := a1sChkOutTy) sv ρ)
          have hF2 : EfW w ρ2 := envFitsW_cons trivial (envFitsW_cons hfv hF)
          have hPa := a1sCaseAPa2AtomicE_ok hc hN (.fst .v3) ρ2 hF2 trivial rfl hSt.1
          exact compOkAt_mono (compOkAt_a1sDelegateCoreArm hc hN rfl .v3 ρ2 _ hF2 trivial rfl hSt
            a1sPut_certW hSt.1 hNone hKeep (fun _ _ h1 h2 => ⟨h1, h2⟩)
            (fgCoreArm_sendH_dom hc hN opk (a1sCaseAPa2AtomicE (.fst .v3))
              (a1sSimAtomicE (.fst .v3)) (a1sSigBAtomicE (.fst .v3)) (.snd .v3) .v2 ρ2 hF2 hPa.1
              hPa.2.2 hPa.2.1 trivial rfl hSt.1.1.1.2 trivial rfl hSt.1.1.2 trivial rfl hSt.2
              trivial rfl hx))
            (fun _ h => h) (by dsimp only [capCase, F]; clear * -; omega)))
      (fun _ h => h) (by dsimp only [capElse, capCase, F]; clear * -; omega)))
    (fun _ h => h) (by dsimp only [sigOnCap, capElse, capCase, F]; clear * -; omega)

private theorem a1sArm_sendH_short {S : Setup} {b : QueryBudget} {w N0 : ℕ}
    (hc : RegimeCtx w 0 N0 (SdF S b)) (hN : 2 ^ 32 ≤ N0) (opk : Bool)
    {x : authSendQAtomicTy.denote} {st : a1s2ShadowStTy.denote} {q : AqTy.denote}
    (hF : EfW w (.cons (t := authSendQAtomicTy) x (.cons st (.cons q .nil))))
    (hx : SatR w 0 N0 sendShW x)
    (hSt : SatR w 0 N0 (fgA1sShadowShpW n0N) st) :
    compQFit SdShTr SigDdhDomQ
      (a1sArm_sendH S (SdF S b) opk)
      (.cons (t := authSendQAtomicTy) x (.cons st (.cons q .nil))) := by
  let F := SdF S b
  let ρ : Env [authSendQAtomicTy, a1s2ShadowStTy, AqTy] :=
    .cons (t := authSendQAtomicTy) x (.cons st (.cons q .nil))
  obtain ⟨_, hChk⟩ := certSD_short hc (legA1sSendCheck_short S F)
    (fgCapsOk_of_patEq S b (legA1sSendCheck_caps S F)) (fgTagsSmall_of_pat patA1sSendCheck)
    (legA1sSendCheck_lits S F) hN (.cons (st.1, x) .nil) (envFitsW_singleton ⟨hF.2.1.1, hF.1⟩)
    (absEnvSat_singleton ⟨hSt.1, hx⟩)
  have hQ1 := (compOkAt_liftCs1 (a1sSendCheckLegCH S F) (.pair (.fst .v1) .v0) ρ hF
    ⟨trivial, trivial⟩ le_rfl hChk).2.2.1
  unfold a1sArm_sendH; dsimp only [compQFit]; split_ifs
  refine ⟨hQ1, fun sv _ => ?_⟩
  cases sv with
  | inl _ => trivial
  | inr u =>
      let ρ2 := Env.cons (t := .unit) u (.cons (t := a1sChkOutTy) (.inr u) ρ)
      have hF2 : EfW w ρ2 := ⟨trivial, trivial, hF⟩
      have hPa := a1sCaseAPa2AtomicE_ok hc hN (.fst .v3) ρ2 hF2 trivial rfl hSt.1
      obtain ⟨_, hCore⟩ := fgCoreArm_sendH_short hc hN opk (a1sCaseAPa2AtomicE (.fst .v3))
        (a1sSimAtomicE (.fst .v3)) (a1sSigBAtomicE (.fst .v3)) (.snd .v3) .v2 ρ2 hF2 hPa.1 hPa.2.1
        trivial hSt.1.1.1.2 trivial trivial hSt.2 trivial hx
      exact compQFit_a1sDelegate .v3 _ ρ2 hCore.2.2.1

private theorem a1sArm_sendH_hon {S : Setup} {b : QueryBudget} {w M N0 : ℕ}
    (hc : RegimeCtx w M N0 (SdF S b)) (hN : 2 ^ 32 ≤ N0) (opk : Bool)
    {x : authSendQAtomicTy.denote} {st : a1s2ShadowStTy.denote} {q : AqTy.denote}
    (hF : EfW w (.cons (t := authSendQAtomicTy) x (.cons st (.cons q .nil))))
    (hx : SatR w M N0 sendShH x)
    (hxW : SatR w M N0 sendShW x)
    (hSt : SatR w M N0 (fgA1sShadowShpH n0N) st) :
    ∀ o ∈ gsupp SdI SdHonA
      (wireEval (a1sArm_sendH S (SdF S b) opk)
        (.cons (t := authSendQAtomicTy) x (.cons st (.cons q .nil)))),
      (SatR w M N0 (respBaseOutH S) o.1 ∨
       SatR w M N0 (respSendOutH S) o.1) ∧
        SatR w M N0 (fgA1sShadowShpH nNext) o.2 := by
  let F := SdF S b
  let ρ : Env [authSendQAtomicTy, a1s2ShadowStTy, AqTy] :=
    .cons (t := authSendQAtomicTy) x (.cons st (.cons q .nil))
  have hNone : SatR w M N0 (respBaseOutH S) (.inl ()) ∨
      SatR w M N0 (respSendOutH S) (.inl ()) := Or.inl trivial
  have hKeep := sat_of_le fgA1sShadowH_leNext hSt
  obtain ⟨_, hChk0⟩ := certSD_hon1 hc (legA1sSendCheck_hon S F)
    (fgCapsOk_of_patEq S b (legA1sSendCheck_caps S F)) (fgTagsSmall_of_pat patA1sSendCheck)
    (legA1sSendCheck_lits S F) hN (.cons (st.1, x) .nil) (envFitsW_singleton ⟨hF.2.1.1, hF.1⟩)
    (absEnvSat_singleton ⟨hSt.1, hxW⟩) (fun _ h => h)
  have hChk := compOkAt_liftCs1 (a1sSendCheckLegCH S F) (.pair (.fst .v1) .v0) ρ hF
    ⟨trivial, trivial⟩ le_rfl hChk0
  unfold a1sArm_sendH; intro o ho; dsimp only [wireEval] at ho; split_ifs at ho
  · rw [mem_gsupp_pure ho]; exact ⟨hNone, hKeep⟩
  · obtain ⟨sv, hsv, ho⟩ := mem_gsupp_bind ho
    have hsvS := hChk.2.1 sv hsv
    cases sv with
    | inl a =>
        rw [mem_gsupp_pure ho]
        exact ⟨Or.inl hsvS.1, hsvS.2, sat_of_le fgAuxW_leNext hSt.2⟩
    | inr u =>
        let ρ2 := Env.cons (t := .unit) u (.cons (t := a1sChkOutTy) (.inr u) ρ)
        have hF2 : EfW w ρ2 := ⟨trivial, trivial, hF⟩
        have hPa := a1sCaseAPa2AtomicE_ok hc hN (.fst .v3) ρ2 hF2 trivial rfl
          (sat_of_le fgA1sShadowH_le_W hSt).1
        obtain ⟨_, hCore⟩ := fgCoreArm_sendH_hon hc hN opk (a1sCaseAPa2AtomicE (.fst .v3))
          (a1sSimAtomicE (.fst .v3)) (a1sSigBAtomicE (.fst .v3)) (.snd .v3) .v2 ρ2 hF2 hPa.1 hPa.2.1
          trivial hSt.1.1.1.2 trivial hSt.1.1.2 trivial hSt.2 trivial hx
        exact gsupp_a1sDelegateCoreArm (Pr := fun r =>
            SatR w M N0 (respBaseOutH S) r ∨
            SatR w M N0 (respSendOutH S) r)
          hc hN .v3 ρ2 _ hF2 trivial a1sPut_certH hSt.1 hNone hKeep (fun _ _ h1 h2 => ⟨h1, h2⟩)
          (fun y hy =>
            let hcy := hCore.2.1 y hy
            ⟨Or.inr hcy.1,
              compFitsW_val w sEnc SdHonA
                _ ρ2 hF2 hCore.1 y hy, hcy.2.1, hcy.2.2⟩) o ho

private theorem a1sArm_sendH_neLen {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : k ≤ 2 * b.q_total + 1) (opk : Bool)
    {x : authSendQAtomicTy.denote} {s : a1s2ShadowStTy.denote}
    (t : AuthQuery S) (hlen : ((authGame S).encQ t).length ≤ n)
    (hxF : VfW w authSendQAtomicTy x)
    (hne : x.2.2.2.1.length ≠ x.2.2.2.2.length)
    (hxw : SatR w 0 (fgN0 b k) sendShW x)
    (hSt : SatR w 0 (fgN0 b k) (fgA1sShadowShpH n0N) s) :
    ∀ v ∈ gsupp SdI SdHonA
      (wireEval (a1sArm_sendH S (SdF S b) opk)
        (SdPQE x s t)),
      (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ n ∧
        AbsVal.Sat pqBaseAbs w _ (RShp.toAbsVal 0 0 (fgN0 b (k + 1)) _ (fgA1sShadowShpH n0N)) v.2 := by
  let F := SdF S b
  have hc0 := fgCtx hs (M := 0) (Nat.zero_le _) (by omega : k ≤ 2 * b.q_total + 2)
  have hN := fgN0_ge_2p32 b k
  have hStF := sat_a1sShadowW_to_fits hc0 (sat_of_le fgA1sShadowH_le_W hSt)
  have hQF := fg_q_fits hs t hlen
  let ρ : Env [authSendQAtomicTy, a1s2ShadowStTy, AqTy] :=
    .cons x (SdQEnv s t)
  have hF : EfW w ρ := ⟨hxF, hStF, hQF, trivial⟩
  have hNoneLen := encode_rdec_le_of_respFitR hs.2.1 t hlen (.inl ()) trivial
  have hStNext : AbsVal.Sat pqBaseAbs w _ (RShp.toAbsVal 0 0 (fgN0 b (k + 1)) _ (fgA1sShadowShpH n0N)) s :=
    sat_noM_step fgA1sShadowH_nNext_noM fgA1sShadowH_leShift (fgN0_step b k)
      (sat_of_le fgA1sShadowH_leNext hSt)
  obtain ⟨_, hChk0⟩ := certSD_hon1 hc0 (legA1sSendCheck_hon S F)
    (fgCapsOk_of_patEq S b (legA1sSendCheck_caps S F)) (fgTagsSmall_of_pat patA1sSendCheck)
    (legA1sSendCheck_lits S F) hN (.cons (s.1, x) .nil) (envFitsW_singleton ⟨hStF.1, hxF⟩)
    (absEnvSat_singleton ⟨hSt.1, hxw⟩) (fun _ h => h)
  have hChk := compOkAt_liftCs1 (a1sSendCheckLegCH S F) (.pair (.fst .v1) .v0) ρ hF
    ⟨trivial, trivial⟩ le_rfl hChk0
  unfold a1sArm_sendH; intro v hv; dsimp only [wireEval] at hv; split_ifs at hv
  · rw [mem_gsupp_pure hv]; exact ⟨hNoneLen, hStNext⟩
  · obtain ⟨sv, hsv, hv⟩ := mem_gsupp_bind hv
    have hsvS := hChk.2.1 sv hsv
    cases sv with
    | inl a =>
        rw [mem_gsupp_pure hv]
        exact ⟨encode_rdec_le_of_respFitR hs.2.1 t hlen a.1 (respBaseOutH_to_respFitR hsvS.1),
          sat_noM_step fgA1sShadowH_nNext_noM fgA1sShadowH_leShift (fgN0_step b k)
            ⟨hsvS.2, sat_of_le fgAuxW_leNext hSt.2⟩⟩
    | inr u =>
        let ρ2 := Env.cons (t := .unit) u (.cons (t := a1sChkOutTy) (.inr u) ρ)
        have hF2 : EfW w ρ2 := ⟨trivial, trivial, hF⟩
        exact gsupp_a1sDelegateCoreArm
          (Pr := fun r => (BitCodec.encode ((authCodec S).rdec t r)).length ≤ n)
          hc0 hN .v3 ρ2 _ hF2 trivial a1sPut_certH hSt.1 hNoneLen hStNext
          (fun _ _ h1 h2 =>
            sat_noM_step fgA1sShadowH_nNext_noM fgA1sShadowH_leShift (fgN0_step b k) ⟨h1, h2⟩)
          (fun y hy => by
            rw [fgCoreArm_sendH_neLen_gsupp (a1sCaseAPa2AtomicE (.fst .v3))
              (a1sSimAtomicE (.fst .v3)) (a1sSigBAtomicE (.fst .v3)) (.snd .v3) .v2 ρ2 hy hne]
            exact ⟨hNoneLen, ⟨trivial, ⟨hStF.1.1.1.2, hStF.1.1.2⟩, hStF.2⟩,
              ⟨sat_of_le fgSimH_leNext hSt.1.1.1.2, hSt.1.1.2⟩, sat_of_le fgAuxW_leNext hSt.2⟩)
          v hv

private theorem a1sViewOkW {S : Setup} {b : QueryBudget} {w k : ℕ}
    (hc : RegimeCtx w 0 (fgN0 b k) (SdF S b)) (hN : 2 ^ 32 ≤ fgN0 b k)
    {s : a1s2ShadowStTy.denote} {t : AuthQuery S}
    (hStF : VfW w a1s2ShadowStTy s) (hQF : VfW w AqTy ((authCodec S).qenc t))
    (hSt : SatR w 0 (fgN0 b k) (fgA1sShadowShpW n0N) s) :
    FgViewOk (b := b) (w := w) (k := k) (a1sView (SdF S b)) s t (fgSimShpW n0N) 100000 :=
  ⟨fun _ hpF => let h := a1sCaseAPa2AtomicE_ok hc hN (.fst .v1) _ (sEnvF hStF hQF hpF) trivial rfl hSt.1
    ⟨h.1, h.2.2, h.2.1⟩,
   fun _ _ => ⟨trivial, rfl, hSt.1.1.1.2⟩, fun _ _ => ⟨trivial, rfl, hSt.1.1.2⟩, fun _ _ => ⟨trivial, rfl, hSt.2⟩⟩

private theorem a1s2KindHandleH_dom {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : k ≤ 2 * b.q_total + 1)
    {s : a1s2ShadowStTy.denote} (t : AuthQuery S) (hlen : ((authGame S).encQ t).length ≤ n)
    (hSt : SatR w 0 (fgN0 b k) (fgA1sShadowShpW n0N) s) :
    let F := SdF S b
    SdDomOk w (a1s2KindHandleH S b) (SdQEnv s t)
      (fun v => NoDhSecretsAuth v.1 ∧ SatR w 0 (fgN0 b (k + 1)) (fgA1sShadowShpW n0N) v.2 ∧
        (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤
          if (authGame S).kind t = 0 then fgRespOnMax else 3000)
      (if (authGame S).kind t = 0 then sigOnCap F else fgOffCap F) := by
  let F := SdF S b
  have hc := fgCtx hs (M := 0) (Nat.zero_le _) (by omega : k ≤ 2 * b.q_total + 2)
  have hN := fgN0_ge_2p32 b k; have hStF := sat_a1sShadowW_to_fits hc hSt; have hQF := fg_q_fits hs t hlen
  have hOnP : ∀ (o : ArTy.denote × a1s2ShadowStTy.denote), (authGame S).kind t = 0 →
      SatR w 0 (fgN0 b k) respOnOutW o.1 ∧ SatR w 0 (fgN0 b k) (fgA1sShadowShpW nNext) o.2 →
      NoDhSecretsAuth o.1 ∧ SatR w 0 (fgN0 b (k + 1)) (fgA1sShadowShpW n0N) o.2 ∧
        (BitCodec.encode ((authCodec S).rdec t o.1)).length ≤
          if (authGame S).kind t = 0 then fgRespOnMax else 3000 := fun o hk0 ⟨h1, h2⟩ => by
    obtain ⟨hno, hl⟩ := respOnOutW_noDh_and_len t h1
    exact ⟨hno, sat_noM_step fgA1sShadowW_nNext_noM fgA1sShadowW_leShift (fgN0_step b k) h2, by simp [hk0, fgRespOnMax, hl]⟩
  have hOffP : ∀ (o : ArTy.denote × a1s2ShadowStTy.denote), (authGame S).kind t = 1 →
      SatR w 0 (fgN0 b k) respOffOutW o.1 ∧ SatR w 0 (fgN0 b k) (fgA1sShadowShpW nNext) o.2 →
      NoDhSecretsAuth o.1 ∧ SatR w 0 (fgN0 b (k + 1)) (fgA1sShadowShpW n0N) o.2 ∧
        (BitCodec.encode ((authCodec S).rdec t o.1)).length ≤
          if (authGame S).kind t = 0 then fgRespOnMax else 3000 := fun o hk1 ⟨h1, h2⟩ => by
    obtain ⟨hno, hl⟩ := respOffOutW_noDh_and_len t h1
    exact ⟨hno, sat_noM_step fgA1sShadowW_nNext_noM fgA1sShadowW_leShift (fgN0_step b k) h2,
      by rw [hk1]; simp only [Nat.one_ne_zero, ↓reduceIte]; exact hl.trans (by decide)⟩
  unfold a1s2KindHandleH
  exact fgCoreDispatch_dom hs hk (a1sView F) (a1sSpecArms S F) t hlen _ 100000 (sigOnCap F) (fgOffCap F) hStF
    (a1sViewOkW hc hN hStF hQF hSt)
    (fun core hk0 hpF hwC hCore => compOkAt_mono
      (sWrapW respOnOutW hc hN (sEnvF hStF hQF hpF) hSt trivial core hCore)
      (fun _ h => hOnP _ hk0 h) (by dsimp only [sigOnCap, F] at hwC ⊢; clear * - hwC; omega))
    (fun opk x hk0 hxF hx => by
      cases opk <;> exact compOkAt_mono (a1sArm_sendH_dom hc hN _ (sEnvF hStF hQF hxF) hx hSt)
        (fun _ h => hOnP _ hk0 h) le_rfl)
    (fun opk x hk0 hxF hx => by
      cases opk <;>
        (dsimp only [a1sSpecArms]; unfold a1sArm_recv
         exact compOkAt_mono (sWrapW respOnOutW hc hN (sEnvF hStF hQF hxF) hSt trivial _
           (fgCoreArm_recv_dom hc hN _ (a1sSimAtomicE (.fst .v1)) (a1sSigBAtomicE (.fst .v1))
             (.snd .v1) .v0 _ (sEnvF hStF hQF hxF) trivial rfl hSt.1.1.1.2 trivial rfl hSt.1.1.2
             trivial rfl hSt.2 trivial rfl hx))
           (fun _ h => hOnP _ hk0 h) (by dsimp only [sigOnCap, F]; clear * -; omega)))
    (fun sec ht hsecF hsecS hqS => by
      subst ht; dsimp only [a1sSpecArms]; rw [a1sArm_roQuery_eq]
      exact compOkAt_mono (sWrapW respOffOutW hc hN (sEnvF hStF hQF hsecF) hSt trivial (a1sRoQCore F)
        (certSD_dom2 (cap := 55000000 + 800000 * F.K_on + 15000000 * (2 * bits F.K_cap + 2))
          hc (a1sRoQ_dom S F) (fgCapsOk_of_patEq S b (a1sRoQ_caps S F)) (fgTagsSmall_of_pat patRoQ)
          (a1sRoQ_lits F) hN _ (sEnvF hStF hQF hsecF) ⟨hsecS, hSt, hqS, trivial⟩
          (fun _ h1 h2 => ⟨h1, h2.1, h2.2⟩) (by dsimp only [F]; clear * -; omega)))
        (fun _ h => hOffP _ rfl h) (by dsimp only [fgOffCap, F]; clear * -; omega))
    (fun rk dh ht hpF hpS hqS => by
      subst ht; dsimp only [a1sSpecArms]; unfold a1sArm_roRootQueryH
      exact compOkAt_mono (sWrapW respOffOutW hc hN (sEnvF hStF hQF hpF) hSt trivial (a1sRoRootCore F)
        (certSD_dom2 (cap := 55000000 + 800000 * F.K_on + 15000000 * (2 * bits F.K_cap + 2))
          hc (a1sRoRoot_dom S F) (fgCapsOk_of_patEq S b (a1sRoRoot_caps S F)) (fgTagsSmall_of_pat patRoRoot)
          (a1sRoRoot_lits F) hN _ (sEnvF hStF hQF hpF) ⟨hpS, hSt, hqS, trivial⟩
          (fun _ h1 h2 => ⟨h1, h2.1, h2.2⟩) (by dsimp only [F]; clear * -; omega)))
        (fun _ h => hOffP _ rfl h) (by dsimp only [fgOffCap, F]; clear * -; omega))

private theorem a1s2KindHandleH_short {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : k ≤ 2 * b.q_total + 1)
    {s : a1s2ShadowStTy.denote} (t : AuthQuery S) (hlen : ((authGame S).encQ t).length ≤ n)
    (hSt : SatR w 0 (fgN0 b k) (fgA1sShadowShpW n0N) s) :
    compQFit SdShTr SigDdhDomQ
      (a1s2KindHandleH S b) (SdQEnv s t) := by
  let F := SdF S b
  have hc := fgCtx hs (M := 0) (Nat.zero_le _) (by omega : k ≤ 2 * b.q_total + 2)
  have hN := fgN0_ge_2p32 b k; have hStF := sat_a1sShadowW_to_fits hc hSt; have hQF := fg_q_fits hs t hlen
  unfold a1s2KindHandleH
  exact fgCoreDispatch_short hs hk (a1sView F) (a1sSpecArms S F) t hlen hStF (a1sViewOkW hc hN hStF hQF hSt)
    (fun _ _ ⟨_, hCore⟩ => compQFit_a1sWrap .v1 _ _ hCore.2.2.1)
    (fun opk x hxF hx => by cases opk <;> exact a1sArm_sendH_short hc hN _ (sEnvF hStF hQF hxF) hx hSt)
    (fun opk i x hxF hx => by
      cases opk <;>
        (dsimp only [a1sSpecArms]; unfold a1sArm_recv
         exact compQFit_a1sWrap .v1 _ _ (fgCoreArm_recv_short hc hN _ i (a1sSimAtomicE (.fst .v1))
           (a1sSigBAtomicE (.fst .v1)) (.snd .v1) .v0 _ (sEnvF hStF hQF hxF) trivial hSt.1.1.1.2
           trivial trivial hSt.2 trivial hx).choose_spec.2.2.1))
    (fun _ ht _ _ _ => by subst ht; exact compQFit_of_compTagsAllB _ sigDdhDomQ_of_not_var _ _ (a1sArm_roQuery_noVar _))
    (fun _ _ ht _ _ _ => by subst ht; exact compQFit_of_compTagsAllB _ sigDdhDomQ_of_not_var _ _ (a1sArm_roRootQueryH_noVar _))

private theorem a1s2KindHandleH_kind1_short {S : Setup} {b : QueryBudget}
    (s : a1s2ShadowStTy.denote) (t : AuthQuery S) (hk1 : (authGame S).kind t = 1) :
    compQFit SdShTr SigDdhDomQ
      (a1s2KindHandleH S b) (SdQEnv s t) :=
  dispatchAuthQ_kind1_short s t hk1 (a1sArm_roQuery_noVar _) (a1sArm_roRootQueryH_noVar _)

private theorem a1s2KindHandleH_hon {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : k ≤ 2 * b.q_total + 1)
    {s : a1s2ShadowStTy.denote} (t : AuthQuery S) (hlen : ((authGame S).encQ t).length ≤ n)
    (hSt : SatR w 0 (fgN0 b k) (fgA1sShadowShpH n0N) s) :
    ∀ v ∈ gsupp SdI SdHonA
      (wireEval (a1s2KindHandleH S b) (SdQEnv s t)),
      (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ n ∧
        AbsVal.Sat pqBaseAbs w _ (RShp.toAbsVal 0 0 (fgN0 b (k + 1)) _ (fgA1sShadowShpH n0N)) v.2 := by
  let F := SdF S b
  have hc0 := fgCtx hs (M := 0) (Nat.zero_le _) (by omega : k ≤ 2 * b.q_total + 2)
  have hN := fgN0_ge_2p32 b k; have hStF := sat_a1sShadowW_to_fits hc0 (sat_of_le fgA1sShadowH_le_W hSt)
  have hQF := fg_q_fits hs t hlen; have hS := hs.2.2.2.1
  have hBaseLen : ∀ r, SatR w 0 (fgN0 b k) (respBaseOutH S) r →
      (BitCodec.encode ((authCodec S).rdec t r)).length ≤ n := fun r hr =>
    encode_rdec_le_of_respFitR hs.2.1 t hlen r (respBaseOutH_to_respFitR hr)
  have hStep {M : ℕ} {Pr : ArTy.denote → Prop} {pTy : SdT}
      {arm : SdComp [pTy, a1s2ShadowStTy, AqTy]
        (.prod ArTy a1s2ShadowStTy)} {p : pTy.denote}
      (hLen : ∀ r, Pr r → (BitCodec.encode ((authCodec S).rdec t r)).length ≤ n)
      (hG : ∀ v ∈ gsupp SdI SdHonA
        (wireEval arm (SdPQE p s t)),
        Pr v.1 ∧ SatR w M (fgN0 b k) (fgA1sShadowShpH nNext) v.2) :
      ∀ v ∈ gsupp SdI SdHonA
        (wireEval arm (SdPQE p s t)),
        (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ n ∧
          AbsVal.Sat pqBaseAbs w _ (RShp.toAbsVal 0 0 (fgN0 b (k + 1)) _ (fgA1sShadowShpH n0N)) v.2 :=
    fun v hv => let ⟨h1, h2⟩ := hG v hv
      ⟨hLen v.1 h1, sat_noM_step fgA1sShadowH_nNext_noM fgA1sShadowH_leShift (fgN0_step b k) h2⟩
  have hSendArm : ∀ (opk : Bool) {u bu m0 m1} {iv : ℕ},
      ((∃ i : Fin S.N_send_opk, t = .sendOPK u i bu m0 m1 ∧ iv = i.val) ∨
       (∃ i : Fin S.N_send_no_opk, t = .sendNoOPK u i bu m0 m1 ∧ iv = i.val)) →
      ∀ v ∈ gsupp SdI SdHonA
        (wireEval (a1sArm_sendH S F opk)
          (.cons (u.val, (iv, (bundleV bu, (m0, m1))))
            (SdQEnv s t))),
        (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ n ∧
          AbsVal.Sat pqBaseAbs w _ (RShp.toAbsVal 0 0 (fgN0 b (k + 1)) _ (fgA1sShadowShpH n0N)) v.2 := by
    intro opk u bu m0 m1 iv ht
    have hxF : VfW w authSendQAtomicTy (u.val, (iv, (bundleV bu, (m0, m1)))) := by
      rcases ht with ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ <;> exact hQF
    have hxW0 : SatR w 0 (fgN0 b k) sendShW
        (u.val, (iv, (bundleV bu, (m0, m1)))) := by
      rcases ht with ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩
      · exact fg_q_sendOpkW_sat (w := w) hS hN hs.2.2.1 hlen
      · exact fg_q_sendNoOpkW_sat (w := w) hS hN hs.2.2.1 hlen
    by_cases hEq : m0.length = m1.length
    · obtain ⟨hM, hq, hRLen⟩ := fgHonSend_unpack (k := k)
        (x := (u.val, (iv, (bundleV bu, (m0, m1))))) hs hlen
        (ht.elim (fun ⟨i, h, hi⟩ => Or.inl ⟨i, h, by subst hi; rfl⟩)
          (fun ⟨i, h, hi⟩ => Or.inr ⟨i, h, by subst hi; rfl⟩)) hEq
      have hcM := fgCtx hs hM (by omega : k ≤ 2 * b.q_total + 2)
      have hStM := sat_noM_mono (M2 := m0.length) fgA1sShadowH_noM le_rfl hSt
      have hqW := sat_noM_mono (M2 := m0.length) sendShW_noM le_rfl hxW0
      exact hStep (M := m0.length)
        (fun r (hr : SatR w m0.length (fgN0 b k) (respBaseOutH S) r ∨
            SatR w m0.length (fgN0 b k) (respSendOutH S) r) =>
          hr.elim (fun hb => encode_rdec_le_of_respFitR hs.2.1 t hlen r (respBaseOutH_to_respFitR hb)) (hRLen r))
        (a1sArm_sendH_hon hcM hN opk (sEnvF hStF hQF hxF) hq hqW hStM)
    · exact a1sArm_sendH_neLen hs hk opk t hlen hxF hEq hxW0 hSt
  have hRecvArm : ∀ (opk : Bool) {k0 j msg} {x : authRecvQAtomicTy.denote},
      ((∃ o, t = .recvOPK k0 j o msg ∧ x = (k0.val, (j.val, (o.val, preKeyMsgV msg)))) ∨
       (∃ l, t = .recvNoOPK k0 j l msg ∧ x = (k0.val, (j.val, (l.val, preKeyMsgV msg))))) →
      ∀ v ∈ gsupp SdI SdHonA
        (wireEval (a1sArm_recv S F opk) (SdPQE x s t)),
        (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ n ∧
          AbsVal.Sat pqBaseAbs w _ (RShp.toAbsVal 0 0 (fgN0 b (k + 1)) _ (fgA1sShadowShpH n0N)) v.2 := by
    intro opk k0 j msg x ht
    have hxF : VfW w authRecvQAtomicTy x := by rcases ht with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> exact hQF
    obtain ⟨hLong, hShort⟩ := fgHonRecv_unpack (k := k) hs hlen ht
    unfold a1sArm_recv
    by_cases hKem : 165 ≤ msg.hdr.kemCt.length
    · obtain ⟨hM, hq, hRLen⟩ := hLong hKem
      have hcM := fgCtx hs hM (by omega : k ≤ 2 * b.q_total + 2)
      have hStM := sat_noM_mono (M2 := msg.aeadCt.length) fgA1sShadowH_noM le_rfl hSt
      exact hStep (M := msg.aeadCt.length) hRLen (sWrapH (respRecvOutH S) hcM hN (sEnvF hStF hQF hxF) hStM trivial _
        (fgCoreArm_recv_hon hcM hN opk false (a1sSimAtomicE (.fst .v1)) (a1sSigBAtomicE (.fst .v1))
          (.snd .v1) .v0 _ (sEnvF hStF hQF hxF) trivial hStM.1.1.1.2 trivial hStM.1.1.2 trivial hStM.2 trivial hq))
    · exact hStep (M := 0) (fun r hr => encode_rdec_le_of_respFitR hs.2.1 t hlen r (respRecvShortKemOutH_to_respFitR hr))
        (sWrapH (respRecvShortKemOutH S) hc0 hN (sEnvF hStF hQF hxF) hSt trivial _
          (fgCoreArm_recv_hon hc0 hN opk true (a1sSimAtomicE (.fst .v1)) (a1sSigBAtomicE (.fst .v1))
            (.snd .v1) .v0 _ (sEnvF hStF hQF hxF) trivial hSt.1.1.1.2 trivial hSt.1.1.2 trivial hSt.2 trivial (hShort hKem)))
  unfold a1s2KindHandleH
  exact fgCoreDispatch_hon hs hk (a1sView F) (a1sSpecArms S F) t hlen _ (wPa := 100000) hStF
    ⟨fun _ hpF => by
        have h := a1sCaseAPa2AtomicE_ok hc0 hN (.fst .v1) _ (sEnvF hStF hQF hpF) trivial rfl
          (sat_of_le fgA1sShadowH_le_W hSt).1
        exact ⟨h.1, h.2.2, h.2.1⟩,
     fun _ _ => ⟨trivial, rfl, hSt.1.1.1.2⟩, fun _ _ => ⟨trivial, rfl, hSt.1.1.2⟩, fun _ _ => ⟨trivial, rfl, hSt.2⟩⟩
    (fun core hpF hCore => hStep hBaseLen (sWrapH (respBaseOutH S) hc0 hN (sEnvF hStF hQF hpF) hSt trivial core hCore))
    (fun _ i _ _ _ ht => hSendArm true (Or.inl ⟨i, ht, rfl⟩))
    (fun _ i _ _ _ ht => hSendArm false (Or.inr ⟨i, ht, rfl⟩))
    (fun _ _ o _ ht => hRecvArm true (Or.inl ⟨o, ht, rfl⟩))
    (fun _ _ l _ ht => hRecvArm false (Or.inr ⟨l, ht, rfl⟩))
    (fun sec ht hsecF hsecS hqS => by
      subst ht; dsimp only [a1sSpecArms]; rw [a1sArm_roQuery_eq]
      exact hStep hBaseLen (sWrapH (respBaseOutH S) hc0 hN (sEnvF hStF hQF hsecF) hSt trivial (a1sRoQCore F)
        (certSD_hon2 hc0 (a1sRoQ_hon S F) (fgCapsOk_of_patEq S b (a1sRoQ_caps S F)) (fgTagsSmall_of_pat patRoQ)
          (a1sRoQ_lits F) hN _ (sEnvF hStF hQF hsecF) ⟨hsecS, hSt, hqS, trivial⟩ (fun _ h1 h2 => ⟨h1, h2.1, h2.2⟩))))
    (fun rk dh ht hpF hpS hqS => by
      subst ht; dsimp only [a1sSpecArms]; unfold a1sArm_roRootQueryH
      exact hStep hBaseLen (sWrapH (respBaseOutH S) hc0 hN (sEnvF hStF hQF hpF) hSt trivial (a1sRoRootCore F)
        (certSD_hon2 hc0 (a1sRoRoot_hon S F) (fgCapsOk_of_patEq S b (a1sRoRoot_caps S F)) (fgTagsSmall_of_pat patRoRoot)
          (a1sRoRoot_lits F) hN _ (sEnvF hStF hQF hpF) ⟨hpS, hSt, hqS, trivial⟩ (fun _ h1 h2 => ⟨h1, h2.1, h2.2⟩))))

end A1sHandleCerts

/-! ## §4. `SigGdhCoreInst` Assembly & Closed `authM5SigCert_closed` -/

private theorem a1sInit_unitQ0 (S : Setup) (b : QueryBudget) :
    (a1s2KindInit S b).queries (fun _ => 1) (fun _ => 0) = 0 :=
  Nat.eq_zero_of_le_zero (queries_unit_le_of_flat _ (by kernel_rfl))

private theorem a1sFin_unitQ0 :
    a1s2KindFinish.queries (fun _ => 1) (fun _ => 0) = 0 :=
  Nat.eq_zero_of_le_zero (queries_unit_le_of_flat _ (by kernel_rfl))

private theorem a1sShadow_sameNats :
    sameNats a1s2ShadowStTy (fgA1sShadowShpH n0N) (fgA1sShadowShpW n0N) = true := by kernel_rfl

section SigCoreIrred
attribute [local irreducible] a1s2KindInit a1s2KindHandleH a1s2KindFinish
  CanonComp.mapQueryComp reSampC clampPhase1

private theorem sigClosedPkg (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) :
    AuthGdhReach2.SigGdhClosedPkg S b w n hs (a1s2KindProgH S b)
      (sigWire (authGame S)).cIn (sigWire (authGame S)).cOut SigInHonest
      (canonAuTSigNatRCG S b hs.1.1 n (canonAuthHeadlineFuels S b n)) (canonAuthSplitNums S b).sig
      sigChalPreds ![2 * min S.N_spk_tot S.N_recv, authGdhQueryBudget S b, gdhPrimQueryBudget S b] :=
  mkSigGdhClosed hs (a1s2KindProgH S b) (sigWire (authGame S)).cIn (sigWire (authGame S)).cOut
    SigInHonest (canonAuTSigNatRCG S b hs.1.1 n (canonAuthHeadlineFuels S b n))
    (canonAuthSplitNums S b).sig 50000000
    (1000000000 + 500000000 * (authKindCounts b 0 * (authKindCounts b 0 + 1))) 10000000
    (sigOnCap (SdF S b)) 0
    (pbPqLay 32) (layW_pb (by have := hs.1.1; omega) 32) rfl
    (pbPairSer w 1569 64 []) (pbPairSer_t w 1569 64 [])
    (fun o => o.1.length ≤ 1569 ∧ o.2.length ≤ 64) (fgA1sShadowShpW n0N) (fgA1sShadowShpH n0N)
    ⟨a1sShadow_sameNats, a1s2H_pqAuthMFOpB S b, a1s2H_inRange S b,
      ⟨compReq_reSamp_canonAuTrunc_le hs.1.1 _ (authPhaseB_clampPhase1 (a1s2H_init_pb S b)) (compNB_clampPhase1 (a1s2H_init_nb S b)) (by decide),
       compReq_reSamp_canonAuTrunc_le hs.1.1 _ (a1s2H_handle_pb S b) (a1s2H_handle_nb S b) (by decide),
       compReq_reSamp_canonAuTrunc_le hs.1.1 _ (a1s2H_finish_pb S b) (a1s2H_finish_nb S b) (by decide)⟩,
      (canonAuthSplitOK S b).sig.fix_le, (canonAuthSplitOK S b).sig.split_le,
      fun k _ hk hR => sat_a1sShadowW_to_fits (fgCtx hs (M := 0) (Nat.zero_le _) (by omega)) hR,
      fun _ _ t hk hlen hR => a1s2KindHandleH_dom hs hk t hlen hR,
      a1s2KindHandleH_gdh58 S b, (a1s2KindProgH_splitCert S b).on_le, (a1s2KindProgH_splitCert S b).off_le,
      a1sInit_unitQ0 S b, a1sInit_noVar S b, a1sFin_noVar,
      fun _ _ t hk hlen hR => a1s2KindHandleH_short hs hk t hlen hR,
      fun s t hk1 => a1s2KindHandleH_kind1_short s t hk1,
      fun s t hQ => a1s_handle_guardedQ (pos64 hs.1.1) s t hQ,
      fun _ hx => a1s2KindInit_hon hs hx,
      fun _ _ t hk hlen hSt => a1s2KindHandleH_hon hs hk t hlen hSt⟩
    rfl (by decide) (by decide) (by omega) (Nat.le_add_right _ _)
    (fun o ⟨h1, h2⟩ => by
      have h0 := pbPairSer_time_le w 1569 64 o
      have he1 := encode_bytes_len o.1; have he2 := encode_bytes_len o.2
      have hlen : (BitCodec.encode o).length = (BitCodec.encode o.1).length + (BitCodec.encode o.2).length := List.length_append
      change 5 + (pbPairSer w 1569 64 []).time o + 5 ≤ _; omega)
    (fun o _ => by
      have hd : (sigWire (authGame S)).cOut.decode ((pbPairSer w 1569 64 []).bits o) = some (o, []) := by
        rw [pbPairSer_bits]; change BitCodec.decode _ = _
        simpa using dec_enc (lawfulBitCodec_prod lawful_bytes lawful_bytes) o []
      exact ⟨hd, by unfold WireCodec.decodeOut; rw [hd]⟩)
    (fun _ hx => sigInHonest_cIn_len_le hx)
    (fun x hx => let hxLen := sigIn_len_le hs hx
      ⟨(pbPq_layEnc 32 x).symm, pbPq_layOK 32 x, pb32_valFitsW hs.1.1 hxLen, pbPqLay_ndesSlopeTD_le hs.1.2 hx⟩)
    (fun _ hx => a1s2KindInit_dom hs (sigIn_len_le hs hx))
    (fun _ _ bv hk hR => a1s2KindFinish_dom hs (by omega) bv hR)
    (fun {_ _ _} h1 h2 h3 => sig_tB_on_of_wp h1 h2 h3 (a1s2KindProgH_splitCert_cOn S b))
    (fun hq1 {_ _ _} h1 h2 h3 => fg_tB_off_of_wp hq1 h1 h2 h3 (a1s2KindProgH_splitCert_cOff S b))
    (fun s bv => guardedQueriesWithin_of_compQFit_le _ _ _ _
      (by dsimp only [a1s2KindProgH]; rw [reSampC_queries_unit, canonAuTruncC_queries_unit tightWidths, a1sFin_unitQ0]; exact Nat.zero_le _)
      (compQFit_canonAuTruncC_reSamp_short (pos64 hs.1.1) a1s2KindFinish (a1s2H_inRange S b).finish
        (compQFit_of_compTagsAllB _ sigDdhDomQ_of_not_var _ _ a1sFin_noVar)))
    sigChalPreds isSigChalQuery isDdhChalQuery isPrimQuery
    ![2 * min S.N_spk_tot S.N_recv, authGdhQueryBudget S b, gdhPrimQueryBudget S b]
    (fun j _ => by fin_cases j <;> rfl) (fun j _ _ _ => by fin_cases j <;> rfl)
    (fun q hq => by rcases q with (_ | _) | (_ | _) <;> exact hq)
    (fun q hq => by rcases q with (_ | _) | (_ | _) <;> exact hq)
    (fun q hq => by rcases q with (_ | _) | (_ | _) <;> exact hq)
    (a1s2KindProgH_sigBounded S b) (a1s2KindProgH_ddhBounded S b)
    (a1s2KindProgH_primBounded_gdhPrimQueryBudget S b)

/-- **Closed Audit-M5 Arm 1 (`sig`)**: `a1s2KindProg` Word-RAM certificate (`0` open hypotheses). -/
def authM5SigCert_closed (S : Setup) : AuthM5SigCert S where
  red b w n := (authPqMFRedsT S (fun b' _ n' => canonAuthHeadlineFuels S b' n') b w n).sig
  tight b w n hs := by
    rw [authPqMFRedsT_of_ge64 S _ b hs.1.1 n]
    exact TightCert1.of_raw (D_tight := 2 ^ 30) (nfbN₀ := 48) (K_pc := 23)
      (auth_sig_rawStats hs (canonAuthHeadlineFuels S b n)) natFieldBits_two_pow_22_le
  res b w n hs := by
    obtain ⟨h1, h2, h3⟩ := au_sig_fuels_okT S b hs (canonAuthSplitNums S b) (canonAuthSplitOK S b).sig
    have pkg := sigClosedPkg S b hs
    rw [authPqMFRedsT_of_ge64 S _ b hs.1.1 n]
    exact authM5_res1_of_raw (auth_sig_rawStats hs (canonAuthHeadlineFuels S b n))
      ⟨h1, h2, h3, pkg.hHalts, pkg.hHon, pkg.hQC⟩
  adv_eq b w n hs A hFit P hP hSpqr := by
    have pkg := sigClosedPkg S b hs
    rw [authPqMFRedsT_of_ge64 S _ b hs.1.1 n]
    exact authSigAdv_eq_of_canonKernelSimT hs.1 (fun pk hpk => (pkg.hKD A hFit pk hpk).1)
      (fun pk hpk => (pkg.hKD A hFit pk hpk).2) hP hSpqr

end SigCoreIrred

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigV2Close
