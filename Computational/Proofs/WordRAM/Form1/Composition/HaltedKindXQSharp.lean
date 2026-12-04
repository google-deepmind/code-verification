/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`KindOK`, `rkSiteD`, `lowerKindC`, `lowerKindE` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
-- proof-setup: allow-public-import (`QueryCodeCleanOn`, `compKindWireShortAns`, `ExtOKCHaltOn` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindEarlyHalt
-- proof-setup: allow-public-import (`GhostSnapWFW` in exported `KindReach`)
public import Computational.Proofs.WordRAM.Session.SpkSessOKLib
-- proof-setup: allow-public-import (`drvTy`, `sessHTy` in exported `KindReach`)
public import Computational.Proofs.E2E.Dsl.HaltedStartSessionSim
import Computational.Proofs.ReductionDsl.CostAlg.CompSitesV
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.CanonQueries
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompGen
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.Touched.Basic
import Computational.Proofs.WordRAM.Compile.Touched.CompLoops
import Computational.Proofs.WordRAM.Compile.Touched.ExprComp
import Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt
import Computational.Proofs.WordRAM.Compile.Touched.Samplers
import Computational.Proofs.WordRAM.Form1.ByteRange
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySerCanon
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedTouchedClose
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Form1.CompositionCodecsLawful
import Computational.Proofs.WordRAM.Form1.ReSampModelLink
import Computational.Proofs.WordRAM.Native.DesCost
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SerI
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLay
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift
import Computational.Proofs.WordRAM.Session.SessLiftSOK
-- proof-setup: allow-public-import (`compKindQueryCode17`, `compKindBij` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr


/-!
# Per-op sharp `XQ` bound on `compKindQueryCode17` (`HaltedKindXQSharp`, #66 GENERIC-KOK H3b)

Untrusted, proofs only. Sharpens `HaltedKindSimExpr.xq17_io_op_54_le`'s uniform `10500000000`
constant to a per-op `xqOpK ℓ o` (`10001 * (e2eOpGuardCap ℓ o + 1) + 2^21 + 4096` on static ops,
`186 * 8193 + 2^19 + 4096` on the three `isDynAnsE2EOp` ops), with closed corollaries for
`spqrBraidRecv`, `aes256CbcDec`, `signalMsgVerifyMac` and `checkRatchetKeyOnCurve`. The private
time lemmas of `HaltedKindSimExpr` are reproduced verbatim (that file is frozen).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindXQSharp


open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros RAMWordWindow ShortAnsAt)
open _root_.SignalPqxdh (KeyIndQuery Primitives QueryBudget Setup keyIndSpec)
open _root_.SignalPqxdh.Security.Abstract (keyIndAnsBudget)
open _root_.CryptoGames.LibsignalSession (Crypto GhostState PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.Abstract (sessionIOBound)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (AtomicPureOp AtomicSpqrKemOp AtomicSymOp B BV128 BV256 BV512
  Comp Env Expr FinT GhostStT IdKey Iface Ops PB PK PU32 PlainT PtT Sig Ty U8 U32 U64 Var
  atomicE2EOps atomicPureOps atomicSig e2eKeyIndTargetIface keyIndQdec keyIndRdec liftRen)
open SessionPrim (SessOp)
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (drvTy sessHTy)
open Computational.Proofs.ReductionDsl.CostAlg.CompSitesV (exprWork_le_opCharge opCharge)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR OpQ RestQ guardQ liftC liftE qFree
  withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2eIface e2eRawTbl e2eRest e2eWireBij
  modelRawTbl)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelE)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Compile.CanonQueries (QueryCodeCanonOn)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueryCodeOKOn)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryW concreteCompMapCfmCode
  concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  numRegs opFitsK regFp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (exprOps_renameM)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv Caps EnvSat OpHooks Sat Shp aExpr
  aExpr_sound sat_mono valFitsW_of_sat)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampI)
open Computational.Proofs.WordRAM.Compile.Touched.CompLoops (SampCodeOKHT asmExtOKCAtHT
  concreteCompMapCfmCode_okHT)
open Computational.Proofs.WordRAM.Compile.Touched.ExprComp (asmExtOKCHaltOn)
open Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt (ExtOKCAtHT ExtOKCHaltOn PrimOKCHT
  QueryCodeOKOnHT)
open Computational.Proofs.WordRAM.Compile.Touched.Samplers (atomicSampCodeR_ok35HT')
open Computational.Proofs.WordRAM.Form1.ByteRange (aExpr_calls)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (NSerS NSerST
  compKindAnsPred compKindBij_sigma_split compKindQueryCode compKindQueryCode_okOn
  compKindQueryCode_queryL compKindQueryCode_queryR compKindQueryCode_queryW
  compKindRawShortAns compKindRawShortAns_of_ansPred
  desFOKNT_drop_fits desFOKN_drop_fits e2eOpCod_adm e2eOpCod_dyn_layK_le e2eOpCod_layK_le
  e2eOpCod_noNatTag
  e2eOpGuardCap e2eOpGuardCap_le_rawExt e2eOpRawExt e2eOpSer e2eOpSer_bits e2eOpSer_stk_le
  e2eOpSer_t flatTimeConst_le_B instBitCodecCompKindDom instBitCodecCompKindPair isDynAnsE2EOp
  isNonHmacSessOp isPow8E2EOp isPow8E2EOp_eq_iff keyIndChalSer keyIndChalSer_bits keyIndChalSer_t
  keyIndChalSer_time_le keyIndRespDesCode_length keyIndRespLay keyIndRespLay_layK_le
  keyIndResp_desFOKN keyIndResp_desFOKNT kindWireAnsEnc mprimAnsBudget_le_e2eOpRawExt
  mprimTightBudget_le_e2eOpGuardCap
  pqxdhOp_layEnc ptWidth queryPrimOKN_stk_HT sLayKDesCode_length sLayK_desFOKNT_of_fits
  sLayK_desFOKN_of_fits shortAnsAt_kindWire_iff shortAnsAt_mono wordBaseDesCode_length wordBaseTD
  wordBase_desFOKNT_cap17 wordBase_desFOKN_cap17 zeroLenGuardAtHT_any zeroLenGuardBlk_length)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySerCanon (compKindExactBuf
  compKindQueryCode_canonOn_exact)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindEarlyHalt (PrimOKCClean
  QueryCodeCleanOn queryPrimOKN_stk_clean zeroLenGuardClean_any)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSOKD (isIOOp ramWordWindow_ge64)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (KindOK compKindAnsPred_sat_op
  compKindAnsPred_valFitsW kindExpr_ok lowerKindC lowerKindC_anyM_pure lowerKindC_bind
  lowerKindC_caseOpt_nq lowerKindC_caseOpt_pure lowerKindC_caseSum_pure
  lowerKindC_consumeFirstM_pure lowerKindC_findM_pure lowerKindC_foldM_pure lowerKindC_ite_nq
  lowerKindC_ite_pure lowerKindC_iter_pure lowerKindC_mapM_pure lowerKindC_query_pure
  lowerKindC_ret lowerKindC_sample_pure lowerKindE lowerKindE_caseOpt_nq lowerKindE_findB_nq
  lowerKindE_ite_nq lowerKindE_letE_nq lowerKindE_pair_nq lowerKindE_pure lowerKindE_tabledOp
  pureifyExpr rkPureOpW rkSiteD untabled_isPureE2EOp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst (CompKindQueryCodecSpec
  eighteen_ell_add_26_le_sessionIOBound nine_ell_add_23_le_sessionIOBound)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour ptWidth_eq_and_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedTouchedClose
  (compKindRawShortAns_of_wireShortAns compKindWireShortAns)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindBij compKindIface compKindIso
  compKindSampCode e2eActiveTag e2eKeyIndTargetIfaceR e2eKeyIndWireBijR hwPos
  tblPostOps_isPureE2EOp)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (isNonHmacE2EOp)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsPureE2EOp)
open Computational.Proofs.WordRAM.Form1.CompositionCodecsLawful (lawful_kindWire_domain)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (shortAnsAt_wireIso_iff)
open Computational.Proofs.WordRAM.Form1.ReSampModelLink (atomicSampFn)
open Computational.Proofs.WordRAM.Native.DesCost (layK ndesTD ndesTD_mono)
open Computational.Proofs.WordRAM.Native.Layout (Lay layEnc)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SerI (nserBase nserBool nserOpt nserPrefixed nserProd
  nserSum nserUnit)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl sessCodLay_layEnc)
open Computational.Proofs.WordRAM.Native.SessLay (sLay sLay_layEnc)
open Computational.Proofs.WordRAM.Native.SessQuerySer (flatSer flatTimeConst
  lawful_wireBij_domCodec prefixedFlatSer regQ_ge13
  sEnc_eq_aEnc sessDomSer sessDomTy sessOpFlat sessOpTagBits tyFlat)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift (eWork wExpr)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length aEnc_pbytes_length
  ofCapAndNat)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (GhostSnapWFW)

section QueryCode17Sharp

private def tyFlatNoNat {S₀ : Sig} : Ty S₀ → Bool
  | .unit | .bool | .base _ => true
  | .nat | .list _ | .tbl _ => false
  | .opt t => tyFlatNoNat t
  | .prod t u | .sum t u => tyFlatNoNat t && tyFlatNoNat u

private theorem flatSer_noNat_time_le {S₀ : Sig} [_root_.ReductionDsl.SigCodec S₀]
    {w : ℕ} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S₀) (h : tyFlat t = true) (_ : tyFlatNoNat t = true) (π : List Bool)
      (v : t.denote),
      (flatSer (w := w) h13 t h π).time v ≤
        24 * ((flatSer (w := w) h13 t h π).bits v).length + flatTimeConst t π
  | .base _, _, _, π, _ => by simp only [flatSer, nserBase, flatTimeConst]; omega
  | .unit, _, _, _, _ => by simp only [flatSer, nserUnit, flatTimeConst, List.length_nil]; omega
  | .bool, _, _, π, _ => by simp only [flatSer, nserBool, flatTimeConst, List.length_singleton]; omega
  | .nat, _, hnn, _, _ | .list _, _, hnn, _, _ | .tbl _, _, hnn, _, _ => Bool.noConfusion hnn
  | .opt _, _, _, π, none => by
      simp only [flatSer, nserOpt, flatTimeConst, List.length_singleton]; omega
  | .opt t, h, hnn, π, some a => by
      have ih := flatSer_noNat_time_le (w := w) h13 t h hnn (π ++ [false]) a
      simp only [flatSer, nserOpt, flatTimeConst, List.length_cons]
      omega
  | .prod t u, h, hnn, π, v => by
      obtain ⟨ht, hu⟩ := Bool.and_eq_true_iff.1 h
      obtain ⟨hnt, hnu⟩ := Bool.and_eq_true_iff.1 hnn
      have ih1 := flatSer_noNat_time_le (w := w) h13 t ht hnt (π ++ [false]) v.1
      have ih2 := flatSer_noNat_time_le (w := w) h13 u hu hnu (π ++ [true]) v.2
      simp only [flatSer, nserProd, flatTimeConst, List.length_append]
      omega
  | .sum t u, h, hnn, π, .inl a => by
      obtain ⟨ht, _⟩ := Bool.and_eq_true_iff.1 h
      obtain ⟨hnt, _⟩ := Bool.and_eq_true_iff.1 hnn
      have ih := flatSer_noNat_time_le (w := w) h13 t ht hnt (π ++ [true]) a
      have hm : flatTimeConst t (π ++ [true]) ≤
          max (flatTimeConst t (π ++ [true])) (flatTimeConst u (π ++ [true])) :=
        Nat.le_max_left _ _
      simp only [flatSer, nserSum, flatTimeConst, List.length_cons]
      omega
  | .sum t u, h, hnn, π, .inr b => by
      obtain ⟨_, hu⟩ := Bool.and_eq_true_iff.1 h
      obtain ⟨_, hnu⟩ := Bool.and_eq_true_iff.1 hnn
      have ih := flatSer_noNat_time_le (w := w) h13 u hu hnu (π ++ [true]) b
      have hm : flatTimeConst u (π ++ [true]) ≤
          max (flatTimeConst t (π ++ [true])) (flatTimeConst u (π ++ [true])) :=
        Nat.le_max_right _ _
      simp only [flatSer, nserSum, flatTimeConst, List.length_cons]
      omega

private theorem sessDomSer_noNat_time_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ)
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) (o : SessOp)
    (ho : sessOpFlat o = true) (hnh : isNonHmacSessOp o = true)
    (hnn : tyFlatNoNat (sessDomTy ℓ Pt o) = true) (x : (sessDomTy ℓ Pt o).denote) :
    (sessDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre o ho).time x ≤
      24 * ((sessDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre o ho).bits x).length + 900 := by
  have ht := flatSer_noNat_time_le (w := w) h13 (sessDomTy ℓ Pt o)
    (Computational.Proofs.WordRAM.Native.SessQuerySer.sessDom_tyFlat o ho) hnn [] x
  have hc1 := flatTimeConst_le_B (sessDomTy ℓ Pt o) []
  have hc2 : Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.noTblConstB
      (sessDomTy ℓ Pt o) 0 ≤ 900 := by
    rcases o with os | og | osp | _ | _ | oc | _
    · cases os <;> first | exact Bool.noConfusion hnh |
        (dsimp only [sessDomTy, AtomicSymOp.dom, PB, B, PK, PtT, PU32, U32, U64, BV128, BV256,
          BV512, PlainT, _root_.ReductionDsl.signalHdrT,
          Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.noTblConstB]; omega)
    · cases og <;>
        (dsimp only [sessDomTy, _root_.ReductionDsl.AtomicGroupOp.dom, PB, B, PK, PtT, PU32, U32,
          U64, BV128, BV256, BV512, PlainT,
          Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.noTblConstB]; omega)
    · cases osp <;> first | exact Bool.noConfusion ho |
        (dsimp only [sessDomTy, AtomicSpqrKemOp.dom, PB, B, PK, PtT, PU32, U8,
          U32, U64, BV128, BV256, BV512, PlainT, _root_.ReductionDsl.spqrParamsT,
          _root_.ReductionDsl.spqrVnT, _root_.ReductionDsl.spqrDirT,
          _root_.ReductionDsl.spqrPrevEntryT, _root_.ReductionDsl.spqrEpochLinkT,
          _root_.ReductionDsl.spqrChainT,
          Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.noTblConstB]; omega)
    · dsimp only [sessDomTy, PtT,
        Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.noTblConstB]; omega
    · dsimp only [sessDomTy, PK,
        Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.noTblConstB]; omega
    · cases oc <;> dsimp only [sessDomTy, PK, B,
        Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.noTblConstB] <;> omega
    · dsimp only [sessDomTy,
        Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.noTblConstB]; omega
  simp only [sessDomSer, prefixedFlatSer, nserPrefixed, List.length_append, List.length_nil] at hc1 ⊢
  omega

private theorem e2eOpSer_io_time_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {ιW : Type}
    {W : OracleSpec ιW} (MP : ModelPrimArgs ℓ Pt)
    (J : Iface (atomicSig ℓ Pt) (unifSpec + W)) (w : ℕ)
    (o : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : (modelRawTbl ℓ Pt W MP o).isSome = true) (hnh : isNonHmacE2EOp o = true)
    (hio : isIOOp o = true)
    (x : ((e2eIface ℓ Pt W MP J).dom (.inl (.inl ⟨o, ho⟩))).denote) :
    (e2eOpSer MP J w o ho hnh).2.time x ≤
      24 * ((e2eOpSer MP J w o ho hnh).2.bits x).length + 900 := by
  rcases o with (_ | (_ | _)) | ((⟨⟩ | ⟨⟩) | os | (osp | _))
  · exact Bool.noConfusion ho
  · exact Bool.noConfusion hio
  · dsimp only [e2eOpSer, NSerS.ofNSerI]
    exact sessDomSer_noNat_time_le (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, true]
      (.curve .checkRatchetKeyOnCurve) rfl rfl rfl x
  · exact Bool.noConfusion hio
  · exact Bool.noConfusion hio
  · have hnh_os : isNonHmacSessOp (.sym os) = true := by
      cases os <;> first | exact Bool.noConfusion hio | rfl
    have hnn_os : tyFlatNoNat (sessDomTy ℓ Pt (.sym os)) = true := by
      cases os <;> first | exact Bool.noConfusion hio | rfl
    dsimp only [e2eOpSer, NSerS.ofNSerI]
    exact sessDomSer_noNat_time_le (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, true]
      (.sym os) rfl hnh_os hnn_os x
  · cases osp <;> first | exact Bool.noConfusion hio | (
      dsimp only [e2eOpSer, NSerS.ofNSerI]
      exact sessDomSer_noNat_time_le (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, true]
        (.spqr .spqrBraidRecv) rfl rfl rfl x)
  · exact Bool.noConfusion hio

open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (compKindQueryCode17
  xq17_op_eq)

/-- Per-op additive constant of the sharp `XQ` bound. -/
@[expose] def xqOpK (ℓ : ℕ) {Pt : Type} {P : Primitives}
    {C : CryptoGames.LibsignalSession.Crypto} {K : CryptoVerification.LibsignalSpqrV1.MlKem}
    {decT : CryptoGames.LibsignalSession.PublicKey → Option Pt}
    {encT : Pt → CryptoGames.LibsignalSession.PublicKey}
    (o : (atomicE2EOps ℓ (Pt := Pt) P C K decT encT).Op) : ℕ :=
  if isDynAnsE2EOp o = true then 186 * 8193 + 2 ^ 19 + 4096
  else 10001 * (e2eOpGuardCap ℓ o + 1) + 2 ^ 21 + 4096

/-- **Per-op sharp `XQ + 6` bound** on the `6` `isIOOp` operations. -/
theorem xq17_io_op_cap_le (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (o : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : (modelRawTbl ℓ Pt (keyIndSpec S) MP o).isSome = true)
    (hio : isIOOp o = true)
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom (.inl (.inl ⟨o, ho⟩))).denote) :
    (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)).XQ (.inl (.inl ⟨o, ho⟩)) x + 6 ≤
      54 * (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ (.inl (.inl ⟨o, ho⟩)) x)).length
        + 3400 * ℓ + xqOpK ℓ o := by
  let Bij := compKindBij S ℓ Pt MP w (hwPos hWin)
  let g0 : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag := .inl (.inl ⟨o, ho⟩)
  have hw192 : w ≤ 192 := (ramWordWindow_ge64 hWin).2
  have hnh : isNonHmacE2EOp o = true := by
    rcases o with (_ | oc) | ((_ | _) | os | (osp | _)) <;>
      try exact Bool.noConfusion hio
    · cases oc <;> rfl
    · cases os <;> first | exact Bool.noConfusion hio | rfl
    · cases osp <;> first | exact Bool.noConfusion hio | rfl
  have hpowF : isPow8E2EOp o = false := by
    rcases o with (_ | _) | ((_ | _) | _ | (_ | _)) <;>
      first | exact Bool.noConfusion hio | rfl
  have hst := e2eOpSer_stk_le MP (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) w o ho hnh
  have hb := congrArg List.length (e2eOpSer_bits MP (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin))
    (Inst1.e2eKeyIndWireBijR S ℓ Pt w (hwPos hWin)) w o ho hnh x)
  have ht24 := e2eOpSer_io_time_le MP (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) w o ho hnh hio x
  rw [hb] at ht24
  have h20 : (2 : ℕ) ^ 20 = 1048576 := by norm_num
  have h18 : (2 : ℕ) ^ 18 = 262144 := by norm_num
  have h17 : (2 : ℕ) ^ 17 = 131072 := by norm_num
  have h19 : (2 : ℕ) ^ 19 = 524288 := by norm_num
  have h21 : (2 : ℕ) ^ 21 = 2097152 := by norm_num
  rw [xq17_op_eq S ℓ w (2 ^ 20) Pt MP (hwPos hWin) (hwFour hWin) ⟨o, ho⟩ x]
  by_cases hdyn : isDynAnsE2EOp o = true
  · have hk := e2eOpCod_dyn_layK_le MP (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) o ho hdyn
    have hcap_le : e2eOpGuardCap ℓ o ≤ 18 * ℓ + 8192 := by
      rcases o with (_ | _) | ((_ | _) | os | (_ | _)) <;>
        try exact Bool.noConfusion hdyn
      cases os <;> first | exact Bool.noConfusion hdyn | (dsimp only [e2eOpGuardCap]; omega)
    have hraw_eq : ∀ n, e2eOpRawExt ℓ o n = n + 18 * ℓ + 2 ^ 18 := by
      intro n
      rcases o with (_ | _) | ((_ | _) | os | (_ | _)) <;>
        try exact Bool.noConfusion hdyn
      cases os <;> first | exact Bool.noConfusion hdyn | rfl
    have hmul : (layK (sLay ℓ Pt ((e2eIface ℓ Pt (keyIndSpec S) MP
          (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin))).cod (.inl (.inl ⟨o, ho⟩)))
          (adm_noTbl _ (e2eOpCod_adm MP _ o ho))) + 1) * (e2eOpGuardCap ℓ o + 1) ≤
        186 * (18 * ℓ + 8193) :=
      Nat.mul_le_mul (Nat.add_le_add_right hk 1) (Nat.add_le_add_right hcap_le 1)
    have hK : xqOpK ℓ o = 186 * 8193 + 2 ^ 19 + 4096 := by simp only [xqOpK, hdyn, ↓reduceIte]
    rw [hK]
    change (compKindQueryCode S ℓ Pt MP w (hwPos hWin) (hwFour hWin) (2 ^ 20)).XQ
        (.inl (.inl ⟨o, ho⟩)) x + 6 ≤
      54 * (BitCodec.encode (Bij.toQ g0 x)).length + 3400 * ℓ + (186 * 8193 + 2 ^ 19 + 4096)
    simp +zeta only [compKindQueryCode, hnh, ↓reduceDIte, hpowF, Bool.false_eq_true, ↓reduceIte,
      hraw_eq]
    unfold ndesTD
    dsimp only [Bij, compKindBij, g0] at ht24 hmul ⊢
    rw [h18, h19]
    omega
  · have hdynF : isDynAnsE2EOp o = false := Bool.eq_false_iff.2 hdyn
    have hk := e2eOpCod_layK_le MP (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) o ho
    have hraw : ∀ n, e2eOpRawExt ℓ o n ≤ 2 ^ 20 := by
      intro n
      rcases o with (_ | oc) | ((_ | _) | os | (osp | _)) <;>
        try exact Bool.noConfusion hio
      · cases oc <;> first | exact Bool.noConfusion hio | (simp only [e2eOpRawExt, h17, h20]; omega)
      · cases os <;> first | exact Bool.noConfusion hio | exact Bool.noConfusion hdynF |
          (simp only [e2eOpRawExt, h17, h20]; omega)
      · cases osp <;> first | exact Bool.noConfusion hio | (simp only [e2eOpRawExt, h20]; omega)
    have hhr := hraw (BitCodec.encode (Bij.toQ g0 x)).length
    have hmul := Nat.mul_le_mul_right (e2eOpGuardCap ℓ o + 1) (Nat.add_le_add_right hk 1)
    have hK : xqOpK ℓ o = 10001 * (e2eOpGuardCap ℓ o + 1) + 2 ^ 21 + 4096 := by
      simp only [xqOpK, hdynF, Bool.false_eq_true, ↓reduceIte]
    rw [hK]
    change (compKindQueryCode S ℓ Pt MP w (hwPos hWin) (hwFour hWin) (2 ^ 20)).XQ
        (.inl (.inl ⟨o, ho⟩)) x + 6 ≤
      54 * (BitCodec.encode (Bij.toQ g0 x)).length + 3400 * ℓ +
        (10001 * (e2eOpGuardCap ℓ o + 1) + 2 ^ 21 + 4096)
    simp +zeta only [compKindQueryCode, hnh, ↓reduceDIte, hpowF, Bool.false_eq_true, ↓reduceIte]
    unfold ndesTD
    dsimp only [Bij, compKindBij, g0] at ht24 hhr hmul ⊢
    rw [h20] at hhr
    rw [h21]
    omega

/-! ### Closed per-op constants -/

theorem xqOpK_spqrBraidRecv (ℓ : ℕ) {Pt : Type} {P : Primitives}
    {C : CryptoGames.LibsignalSession.Crypto} {K : CryptoVerification.LibsignalSpqrV1.MlKem}
    {decT : CryptoGames.LibsignalSession.PublicKey → Option Pt}
    {encT : Pt → CryptoGames.LibsignalSession.PublicKey} :
    xqOpK ℓ (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      (.inr (.inr (.inr (.inl .spqrBraidRecv)))) = 10488919825 := by
  simp only [xqOpK, isDynAnsE2EOp, e2eOpGuardCap, Bool.false_eq_true, ↓reduceIte]
  norm_num

theorem xqOpK_aes256CbcDec (ℓ : ℕ) {Pt : Type} {P : Primitives}
    {C : CryptoGames.LibsignalSession.Crypto} {K : CryptoVerification.LibsignalSpqrV1.MlKem}
    {decT : CryptoGames.LibsignalSession.PublicKey → Option Pt}
    {encT : Pt → CryptoGames.LibsignalSession.PublicKey} :
    xqOpK ℓ (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      (.inr (.inr (.inl .aes256CbcDec))) = 2052282 := by
  simp only [xqOpK, isDynAnsE2EOp, ↓reduceIte]
  norm_num

theorem xqOpK_signalMsgVerifyMac (ℓ : ℕ) {Pt : Type} {P : Primitives}
    {C : CryptoGames.LibsignalSession.Crypto} {K : CryptoVerification.LibsignalSpqrV1.MlKem}
    {decT : CryptoGames.LibsignalSession.PublicKey → Option Pt}
    {encT : Pt → CryptoGames.LibsignalSession.PublicKey} :
    xqOpK ℓ (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      (.inr (.inr (.inl .signalMsgVerifyMac))) = 12352273 := by
  simp only [xqOpK, isDynAnsE2EOp, e2eOpGuardCap, Bool.false_eq_true, ↓reduceIte]
  norm_num

theorem xqOpK_checkRatchetKeyOnCurve (ℓ : ℕ) {Pt : Type} {P : Primitives}
    {C : CryptoGames.LibsignalSession.Crypto} {K : CryptoVerification.LibsignalSpqrV1.MlKem}
    {decT : CryptoGames.LibsignalSession.PublicKey → Option Pt}
    {encT : Pt → CryptoGames.LibsignalSession.PublicKey} :
    xqOpK ℓ (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      (.inl (.inr .checkRatchetKeyOnCurve)) = 12352273 := by
  simp only [xqOpK, isDynAnsE2EOp, e2eOpGuardCap, Bool.false_eq_true, ↓reduceIte]
  norm_num

/-- Uniform corollary: every `isIOOp` constant is at most the old `10500000000`. -/
theorem xqOpK_io_le (ℓ : ℕ) {Pt : Type} {P : Primitives}
    {C : CryptoGames.LibsignalSession.Crypto} {K : CryptoVerification.LibsignalSpqrV1.MlKem}
    {decT : CryptoGames.LibsignalSession.PublicKey → Option Pt}
    {encT : Pt → CryptoGames.LibsignalSession.PublicKey}
    (o : (atomicE2EOps ℓ (Pt := Pt) P C K decT encT).Op) (hio : isIOOp o = true) :
    xqOpK ℓ o ≤ 10500000000 := by
  rcases o with (_ | oc) | ((_ | _) | os | (osp | _)) <;>
    try exact Bool.noConfusion hio
  · cases oc <;> first | exact Bool.noConfusion hio |
      (simp only [xqOpK, isDynAnsE2EOp, e2eOpGuardCap, Bool.false_eq_true, ↓reduceIte]; omega)
  · cases os <;> first | exact Bool.noConfusion hio |
      (simp only [xqOpK, isDynAnsE2EOp, e2eOpGuardCap, Bool.false_eq_true, ↓reduceIte]; omega)
  · cases osp <;> first | exact Bool.noConfusion hio |
      (simp only [xqOpK, isDynAnsE2EOp, e2eOpGuardCap, Bool.false_eq_true, ↓reduceIte]; omega)

end QueryCode17Sharp

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindXQSharp
