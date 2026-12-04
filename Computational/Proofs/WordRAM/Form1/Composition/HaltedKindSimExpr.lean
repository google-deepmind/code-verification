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

/-!
# Tight `2 ^ 17`-Cap Query Code, `KEOK`/`KCOK` Lowering Combinators, & Canonical `KindReach` (`HaltedKindSimExpr`, D1)

Untrusted, proofs only (`Computational/Proofs/`). Provides:

1. **Tight `2 ^ 17`-Cap `compKindQueryCode17` & `compKindQueryCodecSpec17` (§1):**
   * Guards `.keyInd` answers at `2 ^ 17` (`= keyIndAnsBudget S = bhAnsBudgetTight S ℓ (.inl (.inl _))`),
     so every accepted `.keyInd` answer immediately satisfies `ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ)`
     while allocating `ext = 2 ^ 20` stack slack for raw `W_chal` answers in `QueryCodeOKOnHT` and
     `QueryCodeCleanOn`.
   * Proves `compKindQueryCode17_okOnHT_wire`, `compKindExtCodeC17_extOKCHaltOn`,
     `compKindExtCodeC17_extOKCAtHT`, `compKindQueryCode17_cleanOn_wire`,
     `compKindQueryCode17_canonOn_exact`, and sharp `54 * qlen` `XQ + 6` bounds across all 6
     `isIOOp` operations (`xq17_io_op_54_le`) and `.keyInd` (`102 * (nIO + 1)` on `.roQuery`).

2. **`isPureE2EOp_iff_qFree` & `KEOK` / `KCOK` Lowering Combinators (§2):**
   * Compositional `KindOK` rules directly on `lowerKindE` (`KEOK`) and `lowerKindC` (`KCOK`) that
     discharge `qFree = true` vs `qFree = false` internally once, eliminating per-site `qFree`
     unfolding across `letE`, `ite`, `caseOpt`, `caseSum`, `pair`, `tabledOp`, and `Comp` loops.

3. **Canonical `KindReach` State Shape Invariant (§3):**
   * Single shared reachability/shape invariant `KindReach S ℓ nIO qTot m s` on
     `drvKindHaltedTy = (drvTy S ℓ Pt × .list (sessHTy ℓ Pt))` consumed by both
     `HaltedKindPureSubprogsSOKD` and `HaltedKindSimSOKD`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr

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
  QueryCodeCleanOn compKindQueryCode_cleanOn_wire_gen e2eOpRawExt_dyn e2eOpRawExt_stat
  e2eOp_layEnc_kindWire e2eOp_sigma_len_le keyInd_sigma_len_le)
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

/-! ## §1. Tight `2 ^ 17`-Cap `compKindQueryCode17`, `compKindQueryCodecSpec17`, & Sharp `XQ` -/

section QueryCode17

private theorem self_le_ndesTD {S₀ : Sig} {t : Ty S₀} (L : Lay t) (w m : ℕ) :
    m ≤ ndesTD L w m := by
  unfold ndesTD
  have h1 : 1 * (m + 1) ≤ (layK L + 1) * (m + 1) :=
    Nat.mul_le_mul_right (m + 1) (Nat.succ_pos _)
  omega

/-- Tight `2 ^ 17`-cap `QueryCode` on `compKindIface`:
guards `.keyInd` answers at `2 ^ 17` (`= keyIndAnsBudget S = bhAnsBudgetTight S ℓ (.inl (.inl _))`),
while adding `2 * 2 ^ 20` to `.keyInd`'s `XQ` so `ext = 2 ^ 20` stack slack covers raw `W_chal`
answers up to `2 ^ 20` in `QueryCodeOKOnHT` and `QueryCodeCleanOn`. -/
@[expose] def compKindQueryCode17 (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w) (hw4 : 4 ≤ w) :
    QueryCode (compKindIface S ℓ Pt MP w hw) where
  gQ := (compKindQueryCode S ℓ Pt MP w hw hw4 (2 ^ 17)).gQ
  lQ := (compKindQueryCode S ℓ Pt MP w hw hw4 (2 ^ 17)).lQ
  rQ := (compKindQueryCode S ℓ Pt MP w hw hw4 (2 ^ 17)).rQ
  XQ g x :=
    (compKindQueryCode S ℓ Pt MP w hw hw4 (2 ^ 17)).XQ g x +
      match g with
      | .inl (.inr (.inr .keyInd)) => 2 * 2 ^ 20
      | _ => 0

theorem compKindQueryCode17_XQ_ge (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w) (hw4 : 4 ≤ w)
    (g : (compKindIface S ℓ Pt MP w hw).Tag)
    (x : ((compKindIface S ℓ Pt MP w hw).dom g).denote) :
    (compKindQueryCode S ℓ Pt MP w hw hw4 (2 ^ 17)).XQ g x ≤
      (compKindQueryCode17 S ℓ Pt MP w hw hw4).XQ g x :=
  Nat.le_add_right _ _

theorem xq17_op_eq (S : Setup) (ℓ w cap : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw : 0 < w) (hw4 : 4 ≤ w)
    (g : { o // (modelRawTbl ℓ Pt (keyIndSpec S) MP o).isSome = true })
    (x : ((compKindIface S ℓ Pt MP w hw).dom (.inl (.inl g))).denote) :
    (compKindQueryCode17 S ℓ Pt MP w hw hw4).XQ (.inl (.inl g)) x =
      (compKindQueryCode S ℓ Pt MP w hw hw4 cap).XQ (.inl (.inl g)) x := by
  dsimp only [compKindQueryCode17, compKindQueryCode]
  exact Nat.add_zero _

theorem compKindQueryCode17_okOn {S : Setup} {ℓ w B : ℕ}
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] {O : Ops (atomicSig ℓ Pt)} {M : RAMMacros}
    {MP : ModelPrimArgs ℓ Pt} {hw : 0 < w}
    (hLaw : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptWidth Pt)
    (hw4 : 4 ≤ w) :
    QueryCodeOKOn (O := O) w M (aEnc ℓ Pt) (compKindAnsPred S ℓ Pt MP w hw (2 ^ 17)) B e2eActiveTag
      (compKindQueryCode17 S ℓ Pt MP w hw hw4) := by
  have hBase := compKindQueryCode_okOn (S := S) (cap := 2 ^ 17) (O := O) (M := M) (B := B)
    hLaw hPt MP hw hw4
  intro g hg
  obtain ⟨hlen, hbody⟩ := hBase g hg
  refine ⟨hlen, fun Δ => ?_⟩
  obtain ⟨time, hb, ok⟩ := hbody Δ
  refine ⟨time, fun x ρ => (hb x ρ).trans (Nat.add_le_add_left
    (compKindQueryCode17_XQ_ge S ℓ Pt MP w hw hw4 g x) _), ok⟩

/-- Tight `2 ^ 17`-cap `CompKindQueryCodecSpec` instantiation:
accepted `.keyInd` answers satisfy `ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ)` (`≤ 2 ^ 17`)
immediately, and `.keyInd` deserialization extra is `≤ 1.32B` (`≤ 102 * (nIO + 1)` on `.roQuery`). -/
@[expose] def compKindQueryCodecSpec17 {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ qep w n : ℕ) (MP_args : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt)
    (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) :
    CompKindQueryCodecSpec S ℓ MP_args w (hwPos hWin) (sessionIOBound ℓ qep n) where
  A := compKindAnsPred S ℓ Pt MP_args w (hwPos hWin) (2 ^ 17)
  qc := compKindQueryCode17 S ℓ Pt MP_args w (hwPos hWin) (hwFour hWin)
  qc_ok := by
    obtain ⟨hPtEq, _, _⟩ := ptWidth_eq_and_le hPtW
    exact compKindQueryCode17_okOn (O := atomicPureOps ℓ Pt) (M := RAMMacros.none) (B := 35)
      hLaw hPtEq (hwFour hWin)
  qc_r := ⟨(compKindQueryCode_queryR (by decide : 3 ≤ 7) S ℓ w (2 ^ 17) Pt MP_args
    (hwPos hWin) (hwFour hWin)).req_le⟩
  qc_w := fun N h512 hwN hcapN h8ℓ => by
    obtain ⟨_, hPt512, _⟩ := ptWidth_eq_and_le hPtW
    have hcapN' : sessionIOBound ℓ qep n ≤ N := (Nat.le_succ _).trans hcapN
    have hcap0 := nine_ell_add_23_le_sessionIOBound ℓ qep n
    have hcap18 := eighteen_ell_add_26_le_sessionIOBound ℓ qep n
    have h17 : 2 ^ 17 ≤ 9 * ℓ + 2 ^ 23 :=
      le_trans (Nat.pow_le_pow_right (by decide) (by decide : 17 ≤ 23)) (Nat.le_add_left _ _)
    have h23_26 : 18 * ℓ + 2 ^ 23 ≤ 18 * ℓ + 2 ^ 26 :=
      Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) (by decide : 23 ≤ 26)) _
    have hW := compKindQueryCode_queryW (S := S) (cap := 2 ^ 17) MP_args (hwPos hWin) (hwFour hWin)
      h512 hwN ((h17.trans hcap0).trans hcapN') ((h23_26.trans hcap18).trans hcapN')
      (hPt512.trans h512) h8ℓ
    exact ⟨hW.primW⟩
  qc_l := ⟨(compKindQueryCode_queryL S ℓ w (2 ^ 17) Pt MP_args (hwPos hWin)
    (hwFour hWin)).len_le⟩
  A_of_shortAnsAt := fun _ g x y hShort => by
    rcases g with (⟨o, ho⟩ | (s | gK)) | _
    · dsimp only [compKindAnsPred]
      intro _
      exact shortAnsAt_mono hShort
        (mprimTightBudget_le_e2eOpGuardCap MP_args
          (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin))
          (e2eKeyIndWireBijR S ℓ Pt w (hwPos hWin)) o ho x)
    · nomatch s
    · cases gK
      dsimp only [compKindAnsPred]
      exact shortAnsAt_mono hShort (by change keyIndAnsBudget S (keyIndQdec x) ≤ 2 ^ 17; rfl)
    · trivial

/-- `ExtCodeC` pairing `compKindSampCode` and `compKindQueryCode17`. -/
@[expose] def compKindExtCodeC17 (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w) (hw4 : 4 ≤ w) :
    ExtCodeC (atomicPureOps ℓ Pt) (compKindIface S ℓ Pt MP w hw) :=
  concreteExtCodeC (compKindSampCode S ℓ Pt MP w hw)
    (compKindQueryCode17 S ℓ Pt MP w hw hw4)

private theorem compKindRawShortAns20_of_wireShortAns {S : Setup} {ℓ w : ℕ} {Pt : Type}
    [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w)
    (g : (compKindIface S ℓ Pt MP w hw0).Tag)
    (x : ((compKindIface S ℓ Pt MP w hw0).dom g).denote)
    (y : ((compKindIface S ℓ Pt MP w hw0).cod g).denote)
    (hShort : compKindWireShortAns S ℓ Pt MP w hw0 ⟨g, x⟩ y) :
    compKindRawShortAns S ℓ Pt MP w hw0 (2 ^ 20) g x y := by
  let Bij := compKindBij S ℓ Pt MP w hw0
  let e := compKindIso S ℓ Pt MP w hw0
  have h1 : ShortAnsAt (wireSpec (compKindIface S ℓ Pt MP w hw0))
      (_root_.MainSecurity.ansBudgetSum (CryptoVerification.E2E.Abstract.mprimAnsBudget ℓ)
        (fun _ : KeyIndQuery S => 2 ^ 20) ∘ e.toQ)
      ⟨g, x⟩ (e.ansBack ⟨g, x⟩ (Bij.ansFwd g x y)) := by
    change ShortAnsAt (wireSpec (compKindIface S ℓ Pt MP w hw0)) _ ⟨g, x⟩
      (Bij.ansBack g x (Bij.ansFwd g x y))
    rw [Bij.back_fwd g x y]
    exact hShort
  have h2 := (shortAnsAt_wireIso_iff e
    (_root_.MainSecurity.ansBudgetSum (CryptoVerification.E2E.Abstract.mprimAnsBudget ℓ)
      (fun _ : KeyIndQuery S => 2 ^ 20)) ⟨g, x⟩ (Bij.ansFwd g x y)).2 h1
  rcases g with (⟨o, ho⟩ | (s | gK)) | _
  · intro _
    exact shortAnsAt_mono h2
      (mprimAnsBudget_le_e2eOpRawExt MP (e2eKeyIndTargetIfaceR S ℓ Pt w hw0)
        (e2eKeyIndWireBijR S ℓ Pt w hw0) o ho x)
  · nomatch s
  · cases gK
    dsimp only [compKindRawShortAns]
    exact shortAnsAt_mono h2
      (by change (_root_.MainSecurity.ansBudgetSum (CryptoVerification.E2E.Abstract.mprimAnsBudget ℓ)
            (fun _ : KeyIndQuery S => 2 ^ 20)) (.inr (keyIndQdec x)) ≤ 2 ^ 20
          exact le_rfl)
  · trivial

/-- **`QueryCodeOKOnHT` for `compKindQueryCode17` under `compKindWireShortAns` (`W_chal` answers up
to `2 ^ 20` on `.keyInd` while guarding accepted `.keyInd` answers at `2 ^ 17`).** -/
theorem compKindQueryCode17_okOnHT_wire {S : Setup} {ℓ w B : ℕ}
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] {O : Ops (atomicSig ℓ Pt)} {M : RAMMacros}
    (MP : ModelPrimArgs ℓ Pt) (hw : 0 < w) (hw4 : 4 ≤ w)
    (hLaw : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptWidth Pt) :
    QueryCodeOKOnHT (O := O) (compKindWireShortAns S ℓ Pt MP w hw) w M (aEnc ℓ Pt)
      (compKindAnsPred S ℓ Pt MP w hw (2 ^ 17)) B e2eActiveTag
      (compKindQueryCode17 S ℓ Pt MP w hw hw4) := by
  let P := compKindWireShortAns S ℓ Pt MP w hw
  let Bij := compKindBij S ℓ Pt MP w hw
  have hPA : ∀ g x y, e2eActiveTag g → P ⟨g, x⟩ y →
      compKindRawShortAns S ℓ Pt MP w hw (2 ^ 20) g x y :=
    fun g x y _ hP => compKindRawShortAns20_of_wireShortAns MP hw g x y hP
  have hDomLaw : @LawfulBitCodec (Σ g : (compKindIface S ℓ Pt MP w hw).Tag,
      ((compKindIface S ℓ Pt MP w hw).dom g).denote) (instBitCodecCompKindDom S ℓ Pt MP w hw) :=
    lawful_wireBij_domCodec Bij (lawful_kindWire_domain S ℓ Pt hLaw)
  intro g hg
  refine PrimOKCHT.mono_time ?_
    (fun x => Nat.le_add_left _ (B * (compKindIface S ℓ Pt MP w hw).qCost g))
  rcases g with (⟨o, ho⟩ | (s | gK)) | _
  · have hnh : isNonHmacE2EOp o = true := hg
    let S0 := e2eOpSer MP (Inst1.e2eKeyIndTargetIfaceR S ℓ Pt w hw) w o ho hnh
    let g0 : (compKindIface S ℓ Pt MP w hw).Tag := .inl (.inl ⟨o, ho⟩)
    let gCap := e2eOpGuardCap ℓ o
    have hS0T : NSerST S0.2 := e2eOpSer_t MP _ w o ho hnh
    have hbits : ∀ x, S0.2.bits x =
        BitCodec.encode (⟨g0, x⟩ : Σ g' : (compKindIface S ℓ Pt MP w hw).Tag,
          ((compKindIface S ℓ Pt MP w hw).dom g').denote) :=
      e2eOpSer_bits MP _ (Inst1.e2eKeyIndWireBijR S ℓ Pt w hw) w o ho hnh
    have hlay := e2eOp_layEnc_kindWire MP hw o ho
    have hLP_fn := e2eOp_sigma_len_le (capRaw := 2 ^ 20) MP hw o ho hnh
    have hA_raw : ∀ x y, compKindAnsPred S ℓ Pt MP w hw (2 ^ 17) g0 x y →
        compKindRawShortAns S ℓ Pt MP w hw (2 ^ 20) g0 x y := fun x y hA =>
      compKindRawShortAns_of_ansPred (cap := 2 ^ 17) MP hw g0 x y hA
    have hG_iff : ∀ x y, compKindAnsPred S ℓ Pt MP w hw (2 ^ 17) g0 x y ↔
        (kindWireAnsEnc S ℓ Pt (Bij.toQ g0 x) (Bij.ansFwd g0 x y)).length ≤ gCap := fun x y => by
      dsimp only [compKindAnsPred, g0, gCap]
      rw [shortAnsAt_kindWire_iff]; exact ⟨fun h => h hnh, fun h _ => h⟩
    have hSplit : ∀ x y, (BitCodec.encode (⟨⟨g0, x⟩, y⟩ :
        Σ q : (Σ g' : (compKindIface S ℓ Pt MP w hw).Tag,
          ((compKindIface S ℓ Pt MP w hw).dom g').denote),
          (wireSpec (compKindIface S ℓ Pt MP w hw)).Range q)).length =
        (BitCodec.encode (⟨g0, x⟩ : Σ g' : (compKindIface S ℓ Pt MP w hw).Tag,
          ((compKindIface S ℓ Pt MP w hw).dom g').denote)).length +
        (kindWireAnsEnc S ℓ Pt (Bij.toQ g0 x) (Bij.ansFwd g0 x y)).length := fun x y => by
      rw [compKindBij_sigma_split S ℓ Pt MP w hw g0 x y, List.length_append]
    by_cases hpow : isPow8E2EOp o = true
    · obtain rfl := (isPow8E2EOp_eq_iff o).1 hpow
      have hpowT : isPow8E2EOp (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
          (decT := MP.sp.decT) (encT := MP.sp.encT) (.inr (.inr (.inr (.inr .pow8)))) = true := rfl
      simp only [compKindQueryCode17, compKindQueryCode, Nat.add_zero, hnh, ↓reduceDIte, hpowT,
        ↓reduceIte, e2eOpRawExt, e2eOpGuardCap]
      exact queryPrimOKN_stk_HT (O := O) P (ext := 2 ^ 17) (KeepD := (· = regFp)) hw g0 S0.2 hS0T
        (zeroLenGuardBlk_length (2 ^ 17)) (wordBaseDesCode_length w)
        (L := fun x => (BitCodec.encode (Bij.toQ g0 x)).length + 2 ^ 17)
        (LAns := fun _ => 2 ^ 17) (tG := fun _ => 5) (tD := wordBaseTD w)
        rfl hbits (fun x => by simpa using hDomLaw ⟨g0, x⟩ [])
        (fun p off hblk => zeroLenGuardAtHT_any P hw g0 _ hG_iff hSplit le_rfl hblk)
        (fun p off hb hblk => wordBase_desFOKNT_cap17 hw (aEnc ℓ Pt) (.pbytes 32) M p off hb hblk)
        (fun x y hA => ⟨kindWireAnsEnc S ℓ Pt (Bij.toQ g0 x) (Bij.ansFwd g0 x y),
          ⟨(hlay x y).symm.trans (sLay_layEnc _ _ y), (hG_iff x y).1 hA⟩, (hG_iff x y).1 hA,
          compKindBij_sigma_split S ℓ Pt MP w hw g0 x y⟩)
        (fun x y hA => hLP_fn x y (hA_raw x y hA))
        (fun x y hP => hLP_fn x y (hPA g0 x y hg hP))
        (fun _ _ _ => le_rfl)
        (Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.wordBaseTD_mono w)
    · have hpowF : isPow8E2EOp o = false := Bool.eq_false_iff.2 hpow
      have hExt : ∃ ext0, gCap ≤ ext0 ∧
          ∀ x, e2eOpRawExt ℓ o (BitCodec.encode (Bij.toQ g0 x)).length + ext0 ≤
            2 * e2eOpRawExt ℓ o (BitCodec.encode (Bij.toQ g0 x)).length := by
        by_cases hdyn : isDynAnsE2EOp o = true
        · refine ⟨18 * ℓ + 2 ^ 18, ?_, fun x => ?_⟩
          · have h0 := e2eOpRawExt_dyn (MP := MP) o hdyn 0
            have := e2eOpGuardCap_le_rawExt ℓ o 0; dsimp only [gCap]; omega
          · have hr := e2eOpRawExt_dyn (MP := MP) o hdyn (BitCodec.encode (Bij.toQ g0 x)).length; omega
        · have hdynF : isDynAnsE2EOp o = false := Bool.eq_false_iff.2 hdyn
          exact ⟨e2eOpRawExt ℓ o 0, e2eOpGuardCap_le_rawExt ℓ o 0, fun x => by
            rw [e2eOpRawExt_stat (MP := MP) o hdynF]; omega⟩
      obtain ⟨ext0, hCapLe, hExtLe⟩ := hExt
      simp only [compKindQueryCode17, compKindQueryCode, Nat.add_zero, hnh, ↓reduceDIte, hpowF,
        Bool.false_eq_true, ↓reduceIte]
      refine PrimOKCHT.mono_time
        (queryPrimOKN_stk_HT (O := O) P (ext := ext0) (KeepD := (· = regFp)) hw g0 S0.2 hS0T
          (zeroLenGuardBlk_length gCap) (sLayKDesCode_length ℓ (ptWidth Pt) w Pt hw _ _)
          (L := fun x => (BitCodec.encode (Bij.toQ g0 x)).length +
            e2eOpRawExt ℓ o (BitCodec.encode (Bij.toQ g0 x)).length)
          (LAns := fun _ => gCap) (tG := fun _ => 5)
          (tD := ndesTD (sLay ℓ Pt _ (adm_noTbl _ (e2eOpCod_adm MP _ o ho))) w)
          rfl hbits (fun x => by simpa using hDomLaw ⟨g0, x⟩ [])
          (fun p off hblk => zeroLenGuardAtHT_any P hw g0 _ hG_iff hSplit hCapLe hblk)
          (fun p off hb hblk => desFOKNT_drop_fits (self_le_ndesTD _ w)
            (sLayK_desFOKNT_of_fits hw hPt ((compKindIface S ℓ Pt MP w hw).cod g0)
              (e2eOpCod_adm MP _ o ho) (e2eOpCod_noNatTag MP _ o ho) M p off hb hblk))
          (fun x y hA => ⟨kindWireAnsEnc S ℓ Pt (Bij.toQ g0 x) (Bij.ansFwd g0 x y),
            (hlay x y).symm, (hG_iff x y).1 hA, compKindBij_sigma_split S ℓ Pt MP w hw g0 x y⟩)
          (fun x y hA => hLP_fn x y (hA_raw x y hA))
          (fun x y hP => hLP_fn x y (hPA g0 x y hg hP))
          (fun _ _ _ => le_rfl) (ndesTD_mono _ w))
        (fun x => by have := hExtLe x; dsimp only [Bij, g0, gCap, S0] at this ⊢; omega)
  · nomatch s
  · cases gK
    simp only [compKindQueryCode17, compKindQueryCode]
    let S0 := NSerS.ofNSerI (keyIndChalSer (ℓ := ℓ) (Pt := Pt) S w regQ_ge13 [true])
    let g0 : (compKindIface S ℓ Pt MP w hw).Tag := .inl (.inr (.inr .keyInd))
    have hS0T : NSerST S0 := NSerS.ofNSerI_t (keyIndChalSer_t S w regQ_ge13 [true])
    have hbits : ∀ x, S0.bits x =
        BitCodec.encode (⟨g0, x⟩ : Σ g' : (compKindIface S ℓ Pt MP w hw).Tag,
          ((compKindIface S ℓ Pt MP w hw).dom g').denote) :=
      fun x => keyIndChalSer_bits (ℓ := ℓ) (Pt := Pt) S w regQ_ge13 [true] x
    have hL20 := keyInd_sigma_len_le (S := S) (capRaw := 2 ^ 20) MP hw
    have h17_le_20 : (2 : ℕ) ^ 17 ≤ 2 ^ 20 := by decide
    refine PrimOKCHT.mono_time
      (queryPrimOKN_stk_HT (O := O) P (ext := 2 ^ 20) (KeepD := (· = regFp)) hw g0 S0 hS0T
        (zeroLenGuardBlk_length (2 ^ 17)) (keyIndRespDesCode_length ℓ w Pt hw4)
        (L := fun x => (BitCodec.encode (Bij.toQ g0 x)).length + 2 ^ 20)
        (LAns := fun _ => 2 ^ 17) (tG := fun _ => 5) (tD := ndesTD (keyIndRespLay ℓ Pt) w)
        rfl hbits (fun x => by simpa using hDomLaw ⟨g0, x⟩ [])
        (fun p off hblk => zeroLenGuardAtHT_any P hw g0
          (fun x y => (kindWireAnsEnc S ℓ Pt (Bij.toQ g0 x) (Bij.ansFwd g0 x y)).length)
          (fun x y => by dsimp only [compKindAnsPred, g0]; rw [shortAnsAt_kindWire_iff])
          (fun x y => by rw [compKindBij_sigma_split S ℓ Pt MP w hw g0 x y, List.length_append])
          h17_le_20 hblk)
        (fun p off hb hblk => desFOKNT_drop_fits (self_le_ndesTD _ w)
          (keyIndResp_desFOKNT hw4 M p off hb hblk))
        (fun x y hA => by
          dsimp only [compKindAnsPred, g0] at hA
          have h := (shortAnsAt_kindWire_iff S ℓ Pt _ _ _).1 hA
          exact ⟨BitCodec.encode (keyIndRdec y), rfl, h,
            compKindBij_sigma_split S ℓ Pt MP w hw g0 x y⟩)
        (fun x y hA => hL20 x y (by
          dsimp only [compKindAnsPred, compKindRawShortAns, g0] at hA ⊢
          exact shortAnsAt_mono hA h17_le_20))
        (fun x y hP => hL20 x y (hPA g0 x y hg hP))
        (fun _ _ _ => le_rfl) (ndesTD_mono _ w))
      (fun x => by
        have h17 : (2 : ℕ) ^ 17 = 131072 := by norm_num
        have h20 : (2 : ℕ) ^ 20 = 1048576 := by norm_num
        dsimp only [Bij, g0, S0]; rw [h17, h20]; omega)
  · exact hg.elim

theorem compKindExtCodeC17_extOKCHaltOn {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) (M : RAMMacros)
    (E : ExtCode (atomicPureOps ℓ Pt))
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) :
    ExtOKCHaltOn (compKindWireShortAns S ℓ Pt MP w (hwPos hWin)) e2eActiveTag
      w M (aEnc ℓ Pt) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) (2 ^ 17)) 35 E
      (compKindExtCodeC17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)) := by
  have hSamp : SampCodeOKHT (O := atomicPureOps ℓ Pt)
      (compKindWireShortAns S ℓ Pt MP w (hwPos hWin)) (w := w) (M := M) (enc := aEnc ℓ Pt)
      (A := compKindAnsPred S ℓ Pt MP w (hwPos hWin) (2 ^ 17)) 35
      (compKindSampCode S ℓ Pt MP w (hwPos hWin)) := by
    rw [← sEnc_eq_aEnc ℓ Pt]
    exact atomicSampCodeR_ok35HT' (O := atomicPureOps ℓ Pt) (M := M) _ _ hWin.1 rfl
  exact asmExtOKCHaltOn (compKindWireShortAns S ℓ Pt MP w (hwPos hWin)) e2eActiveTag (E := E)
    (compKindSampCode S ℓ Pt MP w (hwPos hWin))
    (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin))
    concreteCompMapCfmCode (by decide)
    hSamp
    (compKindQueryCode17_okOnHT_wire MP (hwPos hWin) (hwFour hWin) hLaw
      (ptWidth_eq_and_le hPtW).1)
    (concreteCompMapCfmCode_okHT _ le_rfl)

theorem compKindExtCodeC17_extOKCAtHT {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) (M : RAMMacros) :
    ExtOKCAtHT (compKindWireShortAns S ℓ Pt MP w (hwPos hWin))
      w M (aEnc ℓ Pt) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) (2 ^ 17)) 35
      (compKindExtCodeC17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)) :=
  asmExtOKCAtHT (compKindWireShortAns S ℓ Pt MP w (hwPos hWin))
    (compKindSampCode S ℓ Pt MP w (hwPos hWin))
    (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin))
    concreteCompMapCfmCode (by decide)

/-- **`QueryCodeCleanOn` for `compKindQueryCode17` under `compKindWireShortAns`.** -/
theorem compKindQueryCode17_cleanOn_wire {S : Setup} {ℓ w B : ℕ}
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] {O : Ops (atomicSig ℓ Pt)}
    {M : RAMMacros} {MP : ModelPrimArgs ℓ Pt} {hw : 0 < w}
    (hLaw : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptWidth Pt)
    (hw4 : 4 ≤ w) :
    QueryCodeCleanOn (O := O) (compKindWireShortAns S ℓ Pt MP w hw) w M (aEnc ℓ Pt)
      (compKindAnsPred S ℓ Pt MP w hw (2 ^ 17)) B e2eActiveTag
      (compKindQueryCode17 S ℓ Pt MP w hw hw4) :=
  compKindQueryCode_cleanOn_wire_gen (capGuard := 2 ^ 17) (capRaw := 2 ^ 20) (extraKi := 2 * 2 ^ 20)
    hLaw hPt hw4 (by decide)
    (fun g x y _ hP => compKindRawShortAns20_of_wireShortAns MP hw g x y hP)
    (compKindQueryCode17 S ℓ Pt MP w hw hw4) rfl rfl rfl
    (fun _ _ _ => Nat.le_add_right _ _) (fun _ => le_rfl) (by norm_num)

theorem compKindQueryCode17_canonOn_exact {S : Setup} {ℓ w B : ℕ}
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] {O : Ops (atomicSig ℓ Pt)}
    {MP : ModelPrimArgs ℓ Pt} {hw : 0 < w}
    (P : ∀ q : (wireSpec (compKindIface S ℓ Pt MP w hw)).Domain,
      (wireSpec (compKindIface S ℓ Pt MP w hw)).Range q → Prop)
    (Q : ∀ g : (compKindIface S ℓ Pt MP w hw).Tag,
      ((compKindIface S ℓ Pt MP w hw).dom g).denote → Prop)
    (hLaw : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptWidth Pt)
    (hw4 : 4 ≤ w) :
    QueryCodeCanonOn (O := O) P Q (compKindExactBuf S MP hw Q) w (aEnc ℓ Pt)
      (compKindAnsPred S ℓ Pt MP w hw (2 ^ 17)) B e2eActiveTag
      (compKindQueryCode17 S ℓ Pt MP w hw hw4) := by
  have hBase := compKindQueryCode_canonOn_exact (S := S) (cap := 2 ^ 17) (O := O) (B := B)
    P Q hLaw hPt hw4
  intro g hg
  obtain ⟨hlen, hbody⟩ := hBase g hg
  refine ⟨hlen, fun Δ => ?_⟩
  obtain ⟨time, hb, ok⟩ := hbody Δ
  refine ⟨time, fun x ρ => (hb x ρ).trans (Nat.add_le_add_left
    (compKindQueryCode17_XQ_ge S ℓ Pt MP w hw hw4 g x) _), ok⟩

/-- Sharp `XQ + 6` bound on `.keyInd` for `compKindQueryCode17`:
`XQ + 6 ≤ 97 * qlen + 1,320,000,000` across `RAMWordWindow w`. -/
theorem xq17_keyInd_le (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom (.inl (.inr (.inr .keyInd)))).denote) :
    let Bij := compKindBij S ℓ Pt MP w (hwPos hWin)
    let g0 : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag := .inl (.inr (.inr .keyInd))
    (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)).XQ g0 x + 6 ≤
      97 * (BitCodec.encode (Bij.toQ g0 x)).length + 1320000000 := by
  intro Bij g0
  have hw192 : w ≤ 192 := (ramWordWindow_ge64 hWin).2
  have ht := keyIndChalSer_time_le (ℓ := ℓ) (Pt := Pt) S w regQ_ge13 [true] x
  have hb : ((keyIndChalSer (ℓ := ℓ) (Pt := Pt) S w regQ_ge13 [true]).bits x).length =
      (BitCodec.encode (Bij.toQ g0 x)).length :=
    congrArg List.length (keyIndChalSer_bits (ℓ := ℓ) (Pt := Pt) S w regQ_ge13 [true] x)
  rw [hb] at ht
  have hk := keyIndRespLay_layK_le ℓ Pt
  have hmul : (layK (keyIndRespLay ℓ Pt) + 1) * (2 ^ 17 + 1) ≤ 10001 * (2 ^ 17 + 1) :=
    Nat.mul_le_mul_right _ (Nat.add_le_add_right hk 1)
  have h17 : (2 : ℕ) ^ 17 = 131072 := by norm_num
  have h20 : (2 : ℕ) ^ 20 = 1048576 := by norm_num
  dsimp only [compKindQueryCode17, compKindQueryCode, NSerS.ofNSerI, ndesTD, g0, Bij] at ht hmul ⊢
  rw [h17] at hmul ⊢
  rw [h20]
  omega

/-- Sharp `102 * (nIO + 1)` `.keyInd` `XQ + 6` bound on `.roQuery` (`qlen ≤ nIO + 4096`). -/
theorem xq17_keyInd_roQuery_le (S : Setup) (ℓ w nIO : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (hnIO : 18 * ℓ + 2 ^ 28 ≤ nIO)
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom (.inl (.inr (.inr .keyInd)))).denote)
    (hqlen : (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (.inl (.inr (.inr .keyInd))) x)).length ≤ nIO + 4096) :
    (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)).XQ
      (.inl (.inr (.inr .keyInd))) x + 6 ≤ 102 * (nIO + 1) := by
  have h1 := xq17_keyInd_le S ℓ w Pt MP hWin x
  have h28 : (2 : ℕ) ^ 28 = 268435456 := by norm_num
  dsimp only at h1
  rw [h28] at hnIO
  omega

/-- `.nat`-free flat types serialize in `24 * |bits|` steps (saving `2×` vs `48 * |bits|`). -/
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

/-- **Sharp `54 * qlen` `XQ + 6` bound across ALL 6 `isIOOp` operations** (making `drIjArmC`'s 4
`isIOOp` calls fit in `3 * 54 = 162 * (nIO + 1) ≤ 285 * (nIO + 1)` with `123 * (nIO + 1)` to spare!). -/
theorem xq17_io_op_54_le (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (o : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : (modelRawTbl ℓ Pt (keyIndSpec S) MP o).isSome = true)
    (hio : isIOOp o = true)
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom (.inl (.inl ⟨o, ho⟩))).denote) :
    let Bij := compKindBij S ℓ Pt MP w (hwPos hWin)
    (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)).XQ (.inl (.inl ⟨o, ho⟩)) x + 6 ≤
      54 * (BitCodec.encode (Bij.toQ (.inl (.inl ⟨o, ho⟩)) x)).length + 3400 * ℓ + 10500000000 := by
  intro Bij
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
    change (compKindQueryCode S ℓ Pt MP w (hwPos hWin) (hwFour hWin) (2 ^ 20)).XQ
        (.inl (.inl ⟨o, ho⟩)) x + 6 ≤
      54 * (BitCodec.encode (Bij.toQ g0 x)).length + 3400 * ℓ + 10500000000
    simp +zeta only [compKindQueryCode, hnh, ↓reduceDIte, hpowF, Bool.false_eq_true, ↓reduceIte,
      hraw_eq]
    unfold ndesTD
    dsimp only [Bij, compKindBij, g0] at ht24 hmul ⊢
    rw [h18]
    omega
  · have hdynF : isDynAnsE2EOp o = false := Bool.eq_false_iff.2 hdyn
    have hk := e2eOpCod_layK_le MP (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) o ho
    have hcap : e2eOpGuardCap ℓ o ≤ 2 ^ 20 := by
      rcases o with (_ | oc) | ((_ | _) | os | (osp | _)) <;>
        try exact Bool.noConfusion hio
      · cases oc <;> first | exact Bool.noConfusion hio | (simp only [e2eOpGuardCap, h20]; omega)
      · cases os <;> first | exact Bool.noConfusion hio | exact Bool.noConfusion hdynF |
          (simp only [e2eOpGuardCap, h20]; omega)
      · cases osp <;> first | exact Bool.noConfusion hio | (simp only [e2eOpGuardCap, h20]; omega)
    have hraw : ∀ n, e2eOpRawExt ℓ o n ≤ 2 ^ 20 := by
      intro n
      rcases o with (_ | oc) | ((_ | _) | os | (osp | _)) <;>
        try exact Bool.noConfusion hio
      · cases oc <;> first | exact Bool.noConfusion hio | (simp only [e2eOpRawExt, h17, h20]; omega)
      · cases os <;> first | exact Bool.noConfusion hio | exact Bool.noConfusion hdynF |
          (simp only [e2eOpRawExt, h17, h20]; omega)
      · cases osp <;> first | exact Bool.noConfusion hio | (simp only [e2eOpRawExt, h20]; omega)
    have hhr := hraw (BitCodec.encode (Bij.toQ g0 x)).length
    have hmul := Nat.mul_le_mul (Nat.add_le_add_right hk 1) (Nat.add_le_add_right hcap 1)
    change (compKindQueryCode S ℓ Pt MP w (hwPos hWin) (hwFour hWin) (2 ^ 20)).XQ
        (.inl (.inl ⟨o, ho⟩)) x + 6 ≤
      54 * (BitCodec.encode (Bij.toQ g0 x)).length + 3400 * ℓ + 10500000000
    simp +zeta only [compKindQueryCode, hnh, ↓reduceDIte, hpowF, Bool.false_eq_true, ↓reduceIte]
    unfold ndesTD
    dsimp only [Bij, compKindBij, g0] at ht24 hhr hmul ⊢
    rw [h20] at hhr hmul
    omega

end QueryCode17

/-! ## §2. `isPureE2EOp_iff_qFree` & `KEOK` / `KCOK` Compositional Lowering Combinators -/

section LoweringCombinators

theorem isPureE2EOp_of_qFree {ℓ : ℕ} {Pt : Type} {ιW : Type} (W : OracleSpec ιW)
    (MP : ModelPrimArgs ℓ Pt) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t),
      qFree (modelRawTbl ℓ Pt W MP) e = true → ExprOps IsPureE2EOp e := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => intro _; trivial
  | op o a iha =>
      intro h
      dsimp only [qFree] at h
      obtain ⟨hNone, ha⟩ := Bool.and_eq_true_iff.1 h
      have hEqNone : modelRawTbl ℓ Pt W MP o = none := by
        cases hmo : modelRawTbl ℓ Pt W MP o with
        | none => rfl
        | some _ => rw [hmo] at hNone; cases hNone
      exact ⟨untabled_isPureE2EOp ℓ Pt W MP o hEqNone, iha ha⟩
  | mulK _ _ iha | divK _ _ iha | modK _ _ iha | not _ iha | fst _ iha | snd _ iha
  | inl _ iha | inr _ iha | some _ iha | len _ iha | tconst _ iha =>
      intro h; exact iha h
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb
  | and _ _ iha ihb | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb
  | appendL _ _ _ iha ihb | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb
  | tget _ _ iha ihb | letE _ _ iha ihb =>
      intro h
      dsimp only [qFree] at h
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.1 h
      exact ⟨iha ha, ihb hb⟩
  | ite _ _ _ iha ihb ihc | caseOpt _ _ _ iha ihb ihc | caseSum _ _ _ iha ihb ihc
  | foldrB _ _ _ _ iha ihb ihc | tset _ _ _ iha ihb ihc =>
      intro h
      dsimp only [qFree] at h
      obtain ⟨hab, hc⟩ := Bool.and_eq_true_iff.1 h
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.1 hab
      exact ⟨iha ha, ihb hb, ihc hc⟩

/-- `KindOK` directly on `lowerKindE S ℓ MP w (hwPos hWin) e`. -/
abbrev KEOK (S : Setup) (ℓ w cap : ℕ) {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin)))
    (Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (P : Env Γ → Prop)
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t)
    (Q : Env Γ → t.denote → Prop) (B : ℕ) : Prop :=
  KindOK w (aEnc ℓ Pt) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) Q_dom
    (rkSiteD S ℓ Pt MP w (hwPos hWin) qc) P (lowerKindE S ℓ MP w (hwPos hWin) e) Q B

/-- `KindOK` directly on `lowerKindC S ℓ MP w (hwPos hWin) c`. -/
abbrev KCOK (S : Setup) (ℓ w cap : ℕ) {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin)))
    (Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (P : Env Γ → Prop)
    (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) Γ t)
    (Q : Env Γ → t.denote → Prop) (B : ℕ) : Prop :=
  KindOK w (aEnc ℓ Pt) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) Q_dom
    (rkSiteD S ℓ Pt MP w (hwPos hWin) qc) P (lowerKindC S ℓ MP w (hwPos hWin) c) Q B

theorem KEOK.pure {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t)
    (hpure : ExprOps IsPureE2EOp e)
    {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (hfits : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) (pureifyExpr e hpure) ρ)
    (hq : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Q ρ (e.eval ρ))
    (hdyn : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprWork (rkPureOpW ℓ Pt w) (pureifyExpr e hpure) ρ ≤ B) :
    KEOK S ℓ w cap MP hWin qc Q_dom P e Q B := by
  unfold KEOK
  rw [lowerKindE_pure S ℓ MP w (hwPos hWin) e hpure]
  refine KindOK.ret _ _ _ hfits (fun ρ hp hρ => ?_) hdyn
  rw [HaltedKindSimBase.pureifyExpr_eval]
  exact hq ρ hp hρ

/-- Universal static bound `opCharge cw e ≤ C * e.cost` (zero `wExpr` / `eWork` walk!). -/
theorem opCharge_le_mul_cost {S₀ : Sig} {O : Ops S₀} (cw : O.Op → ℕ) (C : ℕ) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t),
      ExprOps (fun o => cw o ≤ C * O.cost o) e →
      opCharge cw e ≤ C * e.cost := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => intro _; exact Nat.zero_le _
  | op o a iha =>
      intro ⟨ho, ha⟩
      have h1 := iha ha
      dsimp only [opCharge, Expr.cost]
      rw [Nat.mul_add]
      exact Nat.add_le_add h1 ho
  | mulK _ a iha | divK _ a iha | modK _ a iha | not a iha | fst a iha | snd a iha
  | inl a iha | inr a iha | some a iha | len a iha | tconst a iha =>
      intro h
      exact (iha h).trans (Nat.mul_le_mul_left C (Nat.le_add_right a.cost _))
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb
  | and a b iha ihb | pair a b iha ihb | cons a b iha ihb | take a b iha ihb
  | tget a b iha ihb | letE a b iha ihb =>
      intro ⟨ha, hb⟩
      have h1 := Nat.add_le_add (iha ha) (ihb hb)
      dsimp only [opCharge, Expr.cost]
      rw [Nat.mul_add, Nat.mul_add]
      omega
  | appendL _ a b iha ihb =>
      intro ⟨ha, hb⟩
      have h1 := Nat.add_le_add (iha ha) (ihb hb)
      dsimp only [opCharge, Expr.cost]
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
      omega
  | tset m i a ihm ihi iha =>
      intro ⟨hm, hi, ha⟩
      have h1 := Nat.add_le_add (Nat.add_le_add (ihm hm) (ihi hi)) (iha ha)
      dsimp only [opCharge, Expr.cost]
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
      omega
  | ite c a b ihc iha ihb | caseOpt c a b ihc iha ihb | caseSum c a b ihc iha ihb =>
      intro ⟨hc, ha, hb⟩
      have hmax : max (opCharge cw a) (opCharge cw b) ≤ C * max a.cost b.cost :=
        max_le ((iha ha).trans (Nat.mul_le_mul_left C (le_max_left _ _)))
          ((ihb hb).trans (Nat.mul_le_mul_left C (le_max_right _ _)))
      have h1 := Nat.add_le_add (ihc hc) hmax
      dsimp only [opCharge, Expr.cost]
      rw [Nat.mul_add, Nat.mul_add]
      omega
  | findB K l p ihl ihp | anyB K l p ihl ihp | mapB K l p ihl ihp =>
      intro ⟨hl, hp⟩
      have hK : K * opCharge cw p ≤ C * (K * (p.cost + 1)) := by
        calc K * opCharge cw p ≤ K * (C * p.cost) := Nat.mul_le_mul_left K (ihp hp)
          _ = C * (K * p.cost) := by ring
          _ ≤ C * (K * (p.cost + 1)) :=
            Nat.mul_le_mul_left C (Nat.mul_le_mul_left K (Nat.le_succ _))
      have h1 := Nat.add_le_add (ihl hl) hK
      dsimp only [opCharge, Expr.cost]
      rw [Nat.mul_add, Nat.mul_add]
      omega
  | foldrB K l z f ihl ihz ihf =>
      intro ⟨hl, hz, hf⟩
      have hK : K * opCharge cw f ≤ C * (K * (f.cost + 1)) := by
        calc K * opCharge cw f ≤ K * (C * f.cost) := Nat.mul_le_mul_left K (ihf hf)
          _ = C * (K * f.cost) := by ring
          _ ≤ C * (K * (f.cost + 1)) :=
            Nat.mul_le_mul_left C (Nat.mul_le_mul_left K (Nat.le_succ _))
      have h1 := Nat.add_le_add (Nat.add_le_add (ihl hl) (ihz hz)) hK
      dsimp only [opCharge, Expr.cost]
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
      omega

private theorem exprUnInl_cost {S₀ : Sig} {O₁ O₂ : Ops S₀}
    (hc : ∀ o₁, (Ops.sum O₁ O₂).cost (.inl o₁) = O₁.cost o₁) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr (Ops.sum O₁ O₂) Γ t)
      (h : ExprOps PureifyOps.IsInlOp e),
      (PureifyOps.exprUnInl e h).cost = e.cost := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => intro _; rfl
  | op o a iha =>
      intro h
      rcases o with o₁ | _
      · dsimp only [PureifyOps.exprUnInl, Expr.cost]
        exact congrArg₂ (· + ·) (iha h.2) (hc o₁).symm
      · exact nomatch h.1
  | mulK _ _ iha | divK _ _ iha | modK _ _ iha | not _ iha | fst _ iha | snd _ iha
  | inl _ iha | inr _ iha | some _ iha | len _ iha | tconst _ iha =>
      intro h; exact congrArg (· + _) (iha h)
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb
  | and _ _ iha ihb | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb
  | tget _ _ iha ihb | letE _ _ iha ihb =>
      intro h; dsimp only [PureifyOps.exprUnInl, Expr.cost]; rw [iha h.1, ihb h.2]
  | appendL _ _ _ iha ihb =>
      intro h; dsimp only [PureifyOps.exprUnInl, Expr.cost]; rw [iha h.1, ihb h.2]
  | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb =>
      intro h; dsimp only [PureifyOps.exprUnInl, Expr.cost]; rw [iha h.1, ihb h.2]
  | ite _ _ _ iha ihb ihc | caseOpt _ _ _ iha ihb ihc | caseSum _ _ _ iha ihb ihc
  | tset _ _ _ iha ihb ihc =>
      intro h; dsimp only [PureifyOps.exprUnInl, Expr.cost]; rw [iha h.1, ihb h.2.1, ihc h.2.2]
  | foldrB _ _ _ _ iha ihb ihc =>
      intro h; dsimp only [PureifyOps.exprUnInl, Expr.cost]; rw [iha h.1, ihb h.2.1, ihc h.2.2]

/-- Exact cost preservation of `pureifyExpr`: `(pureifyExpr e hpure).cost = e.cost`. -/
theorem pureifyExpr_cost {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicE2EOps ℓ P C K decT encT) Γ t) (hpure : ExprOps IsPureE2EOp e) :
    (pureifyExpr e hpure).cost = e.cost :=
  (exprUnInl_cost (fun _ => rfl) _ _).trans (exprUnInl_cost (fun _ => rfl) _ _)

/-- **Zero-`eWork` / zero-`wExpr` 1-shot `KEOK` combinator (`KEOK.pure_aExpr_cost`)**:
requires ONLY `(aExpr w (compPureGateHooks w L G Nb K H) ε (pureifyExpr e hpure)).2` (discharged by
`sok_walk` / `simp`!) and bounds `exprWork` statically by `C * e.cost ≤ B`! -/
theorem KEOK.pure_aExpr_cost {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w)
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    (L G Nb K C : ℕ) (H : OpHooks (atomicPureOps ℓ Pt)) (hH : H.Sound (aEnc ℓ Pt))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (ε : AEnv Γ)
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t)
    (hpure : ExprOps IsPureE2EOp e)
    {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (henv : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → EnvSat (aEnc ℓ Pt) ε ρ)
    (hok : (aExpr w (HaltedCompPureKit.compPureGateHooks w L G Nb K H) ε
      (pureifyExpr e hpure)).2)
    (hcw : ExprOps
      (fun o => HaltedCompPureKit.compPureCw ℓ Pt L G Nb K o ≤ C * (atomicPureOps ℓ Pt).cost o)
      (pureifyExpr e hpure))
    (hcost : C * e.cost ≤ B)
    (hpost : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      Sat (aEnc ℓ Pt) t
        (aExpr w (HaltedCompPureKit.compPureGateHooks w L G Nb K H) ε (pureifyExpr e hpure)).1
        (e.eval ρ) →
      Q ρ (e.eval ρ)) :
    KEOK S ℓ w cap MP hWin qc Q_dom P e Q B := by
  have hHg := HaltedCompPureKit.compPureGateHooks_sound w L G Nb K H hH
  refine KEOK.pure e hpure
    (fun ρ hp hρ => (aExpr_sound w (aEnc ℓ Pt) _ hHg (pureifyExpr e hpure) ε ρ
      (henv ρ hp hρ) hok).1)
    (fun ρ hp hρ => by
      have hs := (aExpr_sound w (aEnc ℓ Pt) _ hHg (pureifyExpr e hpure) ε ρ
        (henv ρ hp hρ) hok).2
      rw [HaltedKindSimBase.pureifyExpr_eval] at hs
      exact hpost ρ hp hρ hs)
    (fun ρ hp hρ => by
      have hcalls := aExpr_calls w (aEnc ℓ Pt) _ hHg
        (fun o x => rkPureOpW ℓ Pt w o x ≤ HaltedCompPureKit.compPureCw ℓ Pt L G Nb K o)
        (fun o s x hx hfit => HaltedKindSimBase.rkPureOpW_le_of_gate hWin L G Nb K H hH o s x hx
          hfit)
        (pureifyExpr e hpure) ε ρ (henv ρ hp hρ) hok
      calc exprWork (rkPureOpW ℓ Pt w) (pureifyExpr e hpure) ρ
          ≤ opCharge (HaltedCompPureKit.compPureCw ℓ Pt L G Nb K) (pureifyExpr e hpure) :=
            exprWork_le_opCharge (pureifyExpr e hpure) ρ hcalls
        _ ≤ C * (pureifyExpr e hpure).cost := opCharge_le_mul_cost _ C _ hcw
        _ = C * e.cost := by rw [pureifyExpr_cost]
        _ ≤ B := hcost)

private theorem kindOK_ret_unpack {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {A : AnsPred I} {Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop} {W : SiteD O I}
    {Γ : List (Ty S₀)} {t : Ty S₀} {P : Env Γ → Prop} {e : Expr O Γ t}
    {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (h : KindOK w enc A Q_dom W P (.ret e) Q B) (ρ : Env Γ)
    (hp : P ρ) (hρ : EnvFitsW w enc ρ) :
    exprFitsW w enc e ρ ∧ Q ρ (e.eval ρ) ∧ exprWork W.f e ρ ≤ B := by
  have hf : exprFitsW w enc e ρ := h.sok.fits ρ hp hρ
  have hmem : e.eval ρ ∈ gsupp I A (wireEval (Comp.ret e : Comp O I Γ t) ρ) := by
    simp [wireEval, gsupp]
  exact ⟨hf, h.sok.post ρ hp hρ (e.eval ρ) hmem, h.sok.dyn ρ hp hρ⟩

/-- Compositional `letE` rule for `KEOK` (handles both `qFree = true` and `qFree = false`). -/
theorem KEOK.letE {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    {ea : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ a}
    {eb : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (a :: Γ) b}
    {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop} {Ba Bb : ℕ}
    (ha : KEOK S ℓ w cap MP hWin qc Q_dom P ea Qa Ba)
    (hb : KEOK S ℓ w cap MP hWin qc Q_dom
      (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) eb
      (fun ρ' y => Qb (envTl ρ') y) Bb) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (.letE ea eb) Qb (Ba + Bb) := by
  by_cases hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.letE ea eb) = true
  · have hp := isPureE2EOp_of_qFree (keyIndSpec S) MP (.letE ea eb) hq
    have hpa : ExprOps IsPureE2EOp ea := hp.1
    have hpb : ExprOps IsPureE2EOp eb := hp.2
    unfold KEOK at ha hb ⊢
    rw [lowerKindE_pure S ℓ MP w (hwPos hWin) ea hpa] at ha
    rw [lowerKindE_pure S ℓ MP w (hwPos hWin) eb hpb] at hb
    rw [lowerKindE_pure S ℓ MP w (hwPos hWin) (.letE ea eb) hp]
    refine KindOK.ret _ _ _
      (fun ρ hPρ hρ => by
        obtain ⟨hfa, hqa, _⟩ := kindOK_ret_unpack ha ρ hPρ hρ
        have hva := exprFitsW_val w (aEnc ℓ Pt) _ ρ hρ hfa
        rw [HaltedKindSimBase.pureifyExpr_eval] at hqa
        have hfb := (kindOK_ret_unpack hb (.cons (ea.eval ρ) ρ) ⟨hPρ, hqa⟩
          ⟨by simpa [HaltedKindSimBase.pureifyExpr_eval] using hva, hρ⟩).1
        exact ⟨hfa, by simpa [pureifyExpr, HaltedKindSimBase.pureifyExpr_eval] using hfb⟩)
      (fun ρ hPρ hρ => by
        obtain ⟨hfa, hqa, _⟩ := kindOK_ret_unpack ha ρ hPρ hρ
        have hva := exprFitsW_val w (aEnc ℓ Pt) _ ρ hρ hfa
        rw [HaltedKindSimBase.pureifyExpr_eval] at hqa
        have hqb := (kindOK_ret_unpack hb (.cons (ea.eval ρ) ρ) ⟨hPρ, hqa⟩
          ⟨by simpa [HaltedKindSimBase.pureifyExpr_eval] using hva, hρ⟩).2.1
        simpa [pureifyExpr, Expr.eval, HaltedKindSimBase.pureifyExpr_eval, envTl] using hqb)
      (fun ρ hPρ hρ => by
        obtain ⟨hfa, hqa, hwa⟩ := kindOK_ret_unpack ha ρ hPρ hρ
        have hva := exprFitsW_val w (aEnc ℓ Pt) _ ρ hρ hfa
        rw [HaltedKindSimBase.pureifyExpr_eval] at hqa
        have hwb := (kindOK_ret_unpack hb (.cons (ea.eval ρ) ρ) ⟨hPρ, hqa⟩
          ⟨by simpa [HaltedKindSimBase.pureifyExpr_eval] using hva, hρ⟩).2.2
        dsimp only [rkSiteD] at hwa hwb ⊢
        have hwb' : exprWork (rkPureOpW ℓ Pt w) (pureifyExpr eb hpb)
            (.cons ((pureifyExpr ea hpa).eval ρ) ρ) ≤ Bb := by
          simpa [HaltedKindSimBase.pureifyExpr_eval] using hwb
        exact Nat.add_le_add hwa hwb')
  · have hqf : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.letE ea eb) = false :=
      Bool.eq_false_iff.2 hq
    unfold KEOK
    rw [lowerKindE_letE_nq S ℓ MP w (hwPos hWin) ea eb hqf]
    exact ha.bind hb

/-- Branch-sensitive `caseOpt` rule for `KEOK` (works for BOTH `qFree = true` and `qFree = false`!). -/
theorem KEOK.caseOpt {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    {ee : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.opt a)}
    {en : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t}
    {es : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (a :: Γ) t}
    {Qe : Env Γ → Option a.denote → Prop}
    {Q : Env Γ → t.denote → Prop} {Be Bbody : ℕ}
    (he : KEOK S ℓ w cap MP hWin qc Q_dom P ee Qe Be)
    (hn : KEOK S ℓ w cap MP hWin qc Q_dom (fun ρ => P ρ ∧ Qe ρ none) en Q Bbody)
    (hs : KEOK S ℓ w cap MP hWin qc Q_dom
      (fun ρ' => P (envTl ρ') ∧ Qe (envTl ρ') (some (envHd ρ'))) es
      (fun ρ' y => Q (envTl ρ') y) Bbody) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (.caseOpt ee en es) Q (Be + Bbody) := by
  by_cases hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.caseOpt ee en es) = true
  · have hp := isPureE2EOp_of_qFree (keyIndSpec S) MP (.caseOpt ee en es) hq
    have hpe : ExprOps IsPureE2EOp ee := hp.1
    have hpn : ExprOps IsPureE2EOp en := hp.2.1
    have hps : ExprOps IsPureE2EOp es := hp.2.2
    unfold KEOK at he hn hs ⊢
    rw [lowerKindE_pure S ℓ MP w (hwPos hWin) ee hpe] at he
    rw [lowerKindE_pure S ℓ MP w (hwPos hWin) en hpn] at hn
    rw [lowerKindE_pure S ℓ MP w (hwPos hWin) es hps] at hs
    rw [lowerKindE_pure S ℓ MP w (hwPos hWin) (.caseOpt ee en es) hp]
    refine KindOK.ret _ _ _
      (fun ρ hPρ hρ => by
        obtain ⟨hfe, hqe, _⟩ := kindOK_ret_unpack he ρ hPρ hρ
        have hve := exprFitsW_val w (aEnc ℓ Pt) _ ρ hρ hfe
        rw [HaltedKindSimBase.pureifyExpr_eval] at hqe hve
        dsimp only [pureifyExpr, PureifyOps.exprUnInl, exprFitsW]
        have hev : (PureifyOps.exprUnInl (PureifyOps.exprUnInl ee _) _).eval ρ = ee.eval ρ :=
          HaltedKindSimBase.pureifyExpr_eval ee hpe ρ
        refine ⟨hfe, ?_⟩
        rw [hev]
        cases hx : ee.eval ρ with
        | none =>
            rw [hx] at hqe
            exact (kindOK_ret_unpack hn ρ ⟨hPρ, hqe⟩ hρ).1
        | some x =>
            rw [hx] at hqe hve
            exact (kindOK_ret_unpack hs (.cons x ρ) ⟨hPρ, hqe⟩ ⟨hve, hρ⟩).1)
      (fun ρ hPρ hρ => by
        obtain ⟨hfe, hqe, _⟩ := kindOK_ret_unpack he ρ hPρ hρ
        have hve := exprFitsW_val w (aEnc ℓ Pt) _ ρ hρ hfe
        rw [HaltedKindSimBase.pureifyExpr_eval] at hqe hve
        rw [HaltedKindSimBase.pureifyExpr_eval (.caseOpt ee en es) hp ρ]
        dsimp only [Expr.eval]
        cases hx : ee.eval ρ with
        | none =>
            rw [hx] at hqe
            have hqn := (kindOK_ret_unpack hn ρ ⟨hPρ, hqe⟩ hρ).2.1
            simpa [HaltedKindSimBase.pureifyExpr_eval] using hqn
        | some x =>
            rw [hx] at hqe hve
            have hqs := (kindOK_ret_unpack hs (.cons x ρ) ⟨hPρ, hqe⟩ ⟨hve, hρ⟩).2.1
            simpa [HaltedKindSimBase.pureifyExpr_eval, envTl] using hqs)
      (fun ρ hPρ hρ => by
        obtain ⟨hfe, hqe, hwe⟩ := kindOK_ret_unpack he ρ hPρ hρ
        have hve := exprFitsW_val w (aEnc ℓ Pt) _ ρ hρ hfe
        rw [HaltedKindSimBase.pureifyExpr_eval] at hqe hve
        dsimp only [rkSiteD] at hwe ⊢
        dsimp only [pureifyExpr, PureifyOps.exprUnInl, exprWork]
        have hev : (PureifyOps.exprUnInl (PureifyOps.exprUnInl ee _) _).eval ρ = ee.eval ρ :=
          HaltedKindSimBase.pureifyExpr_eval ee hpe ρ
        rw [hev]
        cases hx : ee.eval ρ with
        | none =>
            rw [hx] at hqe
            have hwn := (kindOK_ret_unpack hn ρ ⟨hPρ, hqe⟩ hρ).2.2
            dsimp only [rkSiteD] at hwn
            exact Nat.add_le_add hwe hwn
        | some x =>
            rw [hx] at hqe hve
            have hws := (kindOK_ret_unpack hs (.cons x ρ) ⟨hPρ, hqe⟩ ⟨hve, hρ⟩).2.2
            dsimp only [rkSiteD] at hws
            exact Nat.add_le_add hwe hws)
  · have hqf : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.caseOpt ee en es) = false :=
      Bool.eq_false_iff.2 hq
    unfold KEOK
    rw [lowerKindE_caseOpt_nq S ℓ MP w (hwPos hWin) ee en es hqf]
    have htail : KindOK w (aEnc ℓ Pt) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) Q_dom
        (rkSiteD S ℓ Pt MP w (hwPos hWin) qc)
        (fun ρ' => P (envTl ρ') ∧ Qe (envTl ρ') (envHd ρ'))
        (.caseOpt (.var .zero) (lowerKindE S ℓ MP w (hwPos hWin) en).wk1
          ((lowerKindE S ℓ MP w (hwPos hWin) es).renameM (liftRen (fun ⦃_⦄ v => .succ v))))
        (fun ρ' y => Q (envTl ρ') y) (0 + Bbody) :=
      KindOK.caseOpt (Be := 0) (Bbody := Bbody)
        (Qa := fun ρ' x => Qe (envTl ρ') (some x))
        (fun ρ' ⟨_, hqe⟩ _ => ⟨trivial, le_rfl, fun x hx => by
          rcases ρ' with _ | ⟨o, ρ⟩
          cases hx
          exact hqe⟩)
        (hn.renameM (fun ⦃_⦄ v => .succ v) (fun ρ' ⟨⟨hP, hqe⟩, hnone⟩ hρ' => by
          rcases ρ' with _ | ⟨o, ρ⟩
          cases hnone
          exact ⟨ρ, ⟨hP, hqe⟩, hρ'.2, fun _ _ => rfl, fun _ h => h⟩))
        (hs.renameM (liftRen (fun ⦃_⦄ v => .succ v)) (fun ρ'' ⟨⟨hP, _⟩, hsome⟩ hρ'' => by
          rcases ρ'' with _ | ⟨x, _ | ⟨o, ρ⟩⟩
          exact ⟨.cons x ρ, ⟨hP, hsome⟩, ⟨hρ''.1, hρ''.2.2⟩,
            fun _ v => by cases v <;> rfl, fun _ h => h⟩))
    exact (he.bind htail).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- Non-pure (`qFree = false`) branch-sensitive `ite` rule for `KEOK`. -/
theorem KEOK.ite_nq {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    {ec : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ .bool}
    {ea eb : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t}
    (hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.ite ec ea eb) = false)
    {Qc : Env Γ → Bool → Prop} {Q : Env Γ → t.denote → Prop} {Bc Bbody : ℕ}
    (hc : KEOK S ℓ w cap MP hWin qc Q_dom P ec Qc Bc)
    (ha : KEOK S ℓ w cap MP hWin qc Q_dom (fun ρ => P ρ ∧ Qc ρ true) ea Q Bbody)
    (hb : KEOK S ℓ w cap MP hWin qc Q_dom (fun ρ => P ρ ∧ Qc ρ false) eb Q Bbody) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (.ite ec ea eb) Q (Bc + Bbody) := by
  unfold KEOK
  rw [lowerKindE_ite_nq S ℓ MP w (hwPos hWin) ec ea eb hq]
  have htail : KindOK w (aEnc ℓ Pt) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) Q_dom
      (rkSiteD S ℓ Pt MP w (hwPos hWin) qc)
      (fun ρ' => P (envTl ρ') ∧ Qc (envTl ρ') (envHd ρ'))
      (.ite (.var .zero) (lowerKindE S ℓ MP w (hwPos hWin) ea).wk1
        (lowerKindE S ℓ MP w (hwPos hWin) eb).wk1)
      (fun ρ' y => Q (envTl ρ') y) (0 + Bbody) :=
    KindOK.ite (Bb := 0) (Bbody := Bbody)
      (fun _ _ _ => ⟨trivial, le_rfl⟩)
      (ha.renameM (fun ⦃_⦄ v => .succ v) (fun ρ' ⟨⟨hP, hqc⟩, htr⟩ hρ' => by
        rcases ρ' with _ | ⟨b0, ρ⟩
        cases htr
        exact ⟨ρ, ⟨hP, hqc⟩, hρ'.2, fun _ _ => rfl, fun _ h => h⟩))
      (hb.renameM (fun ⦃_⦄ v => .succ v) (fun ρ' ⟨⟨hP, hqc⟩, hfl⟩ hρ' => by
        rcases ρ' with _ | ⟨b0, ρ⟩
        cases hfl
        exact ⟨ρ, ⟨hP, hqc⟩, hρ'.2, fun _ _ => rfl, fun _ h => h⟩))
  exact (hc.bind htail).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- Compositional `pair` rule for `KEOK` (handles both `qFree = true` and `qFree = false`). -/
theorem KEOK.pair {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    {ea : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ a}
    {eb : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ b}
    {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop} {Ba Bb : ℕ}
    (ha : KEOK S ℓ w cap MP hWin qc Q_dom P ea Qa Ba)
    (hb : KEOK S ℓ w cap MP hWin qc Q_dom P eb Qb Bb) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (.pair ea eb) (fun ρ p => Qa ρ p.1 ∧ Qb ρ p.2) (Ba + Bb) := by
  by_cases hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.pair ea eb) = true
  · have hp := isPureE2EOp_of_qFree (keyIndSpec S) MP (.pair ea eb) hq
    have hpa : ExprOps IsPureE2EOp ea := hp.1
    have hpb : ExprOps IsPureE2EOp eb := hp.2
    unfold KEOK at ha hb ⊢
    rw [lowerKindE_pure S ℓ MP w (hwPos hWin) ea hpa] at ha
    rw [lowerKindE_pure S ℓ MP w (hwPos hWin) eb hpb] at hb
    rw [lowerKindE_pure S ℓ MP w (hwPos hWin) (.pair ea eb) hp]
    refine KindOK.ret _ _ _
      (fun ρ hPρ hρ => ⟨(kindOK_ret_unpack ha ρ hPρ hρ).1, (kindOK_ret_unpack hb ρ hPρ hρ).1⟩)
      (fun ρ hPρ hρ => by
        have hqa := (kindOK_ret_unpack ha ρ hPρ hρ).2.1
        have hqb := (kindOK_ret_unpack hb ρ hPρ hρ).2.1
        rw [HaltedKindSimBase.pureifyExpr_eval] at hqa hqb
        rw [HaltedKindSimBase.pureifyExpr_eval (.pair ea eb) hp ρ]
        exact ⟨hqa, hqb⟩)
      (fun ρ hPρ hρ =>
        Nat.add_le_add (kindOK_ret_unpack ha ρ hPρ hρ).2.2 (kindOK_ret_unpack hb ρ hPρ hρ).2.2)
  · have hqf : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.pair ea eb) = false :=
      Bool.eq_false_iff.2 hq
    unfold KEOK
    rw [lowerKindE_pair_nq S ℓ MP w (hwPos hWin) ea eb hqf]
    refine (ha.bind ((hb.renameM (Q' := fun ρ' y => Qb (envTl ρ') y) (fun ⦃_⦄ v => .succ v)
      (fun ρ' ⟨hP, _⟩ hρ' => by
        rcases ρ' with _ | ⟨x, ρ⟩
        exact ⟨ρ, hP, hρ'.2, fun _ _ => rfl, fun _ h => h⟩)).bind
      (KindOK.ret _ _ _ (B := 0) (fun _ _ _ => by dsimp only [exprFitsW]; exact ⟨trivial, trivial⟩)
        (fun ρ'' ⟨⟨_, hqa⟩, hqb⟩ _ => by
          rcases ρ'' with _ | ⟨y, _ | ⟨x, ρ⟩⟩
          exact ⟨hqa, hqb⟩)
        (fun _ _ _ => le_rfl)))).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- 1-shot tabled `MPrimG` operator rule for `KEOK`: lowers `.op o a` to `a`, `.query`, and `postE`. -/
theorem KEOK.tabledOp {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [Zero Pt] {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hcap : cap ≤ 2 ^ 30)
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (o : (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : (modelRawTbl ℓ Pt (keyIndSpec S) MP o).isSome = true)
    (hnh : isNonHmacE2EOp o = true)
    (a : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      ((atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).dom o))
    {P : Env Γ → Prop}
    {Qa : Env Γ → ((atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).dom o).denote → Prop}
    {Q : Env Γ → ((atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).cod o).denote → Prop}
    {Ba Bq Bpost : ℕ}
    (ha : KEOK S ℓ w cap MP hWin qc Q_dom P a Qa Ba)
    (hqry : ∀ ρ x, P ρ → Qa ρ x →
      qc.XQ (.inl (.inl ⟨o, ho⟩)) x + 6 ≤ Bq ∧ Q_dom (.inl (.inl ⟨o, ho⟩)) x)
    (hpost : ∀ ρ x y, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Qa ρ x →
      ValFitsW w (aEnc ℓ Pt) _ x →
      let codT := (compKindIface S ℓ Pt MP w (hwPos hWin)).cod (.inl (.inl ⟨o, ho⟩))
      ValFitsW w (aEnc ℓ Pt) codT y →
      Sat (aEnc ℓ Pt) codT (ofCapAndNat (e2eOpGuardCap ℓ o) 0 codT) y →
      let pe := pureifyExpr (((modelRawTbl ℓ Pt (keyIndSpec S) MP o).get ho).postE Γ)
        ((exprOps_renameM _ _).2 (tblPostOps_isPureE2EOp ℓ Pt (keyIndSpec S) MP o ho))
      exprFitsW w (aEnc ℓ Pt) pe (.cons y (.cons x ρ)) ∧
        Q ρ (pe.eval (.cons y (.cons x ρ))) ∧
        exprWork (rkPureOpW ℓ Pt w) pe (.cons y (.cons x ρ)) ≤ Bpost) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (.op o a) Q (Ba + Bq + Bpost) := by
  have hpPost : ExprOps IsPureE2EOp (((modelRawTbl ℓ Pt (keyIndSpec S) MP o).get ho).postE Γ) :=
    (exprOps_renameM _ _).2 (tblPostOps_isPureE2EOp ℓ Pt (keyIndSpec S) MP o ho)
  unfold KEOK
  rw [lowerKindE_tabledOp S ℓ MP w (hwPos hWin) o ho a hpPost]
  refine (ha.bind ((KindOK.query (Be := 0) (Bq := Bq)
    _ Q_dom (rkSiteD S ℓ Pt MP w (hwPos hWin) qc)
    (.inl (.inl ⟨o, ho⟩)) (.var .zero)
    (Q := fun ρ' y =>
      let codT := (compKindIface S ℓ Pt MP w (hwPos hWin)).cod (.inl (.inl ⟨o, ho⟩))
      ValFitsW w (aEnc ℓ Pt) codT y ∧
        Sat (aEnc ℓ Pt) codT (ofCapAndNat (e2eOpGuardCap ℓ o) 0 codT) y)
    (fun ρ' ⟨hP, hqa⟩ _ => by
      rcases ρ' with _ | ⟨x, ρ⟩
      exact ⟨trivial, le_rfl, hqry ρ x hP hqa⟩)
    (fun _ _ _ y hA =>
      ⟨compKindAnsPred_valFitsW MP hWin hℓ hcap (.inl (.inl ⟨o, ho⟩)) hnh _ y hA,
       compKindAnsPred_valFitsW MP hWin hℓ hcap (.inl (.inl ⟨o, ho⟩)) hnh _ y hA,
       (compKindAnsPred_sat_op MP hWin o ho hnh _ y hA).2⟩)).bind
    (KindOK.ret _ _ _ (B := Bpost)
      (fun ρ'' ⟨⟨hP, hqa⟩, hvy, hsy⟩ hρ'' => by
        rcases ρ'' with _ | ⟨y, _ | ⟨x, ρ⟩⟩
        exact (hpost ρ x y hP hρ''.2.2 hqa hρ''.2.1 hvy hsy).1)
      (fun ρ'' ⟨⟨hP, hqa⟩, hvy, hsy⟩ hρ'' => by
        rcases ρ'' with _ | ⟨y, _ | ⟨x, ρ⟩⟩
        exact (hpost ρ x y hP hρ''.2.2 hqa hρ''.2.1 hvy hsy).2.1)
      (fun ρ'' ⟨⟨hP, hqa⟩, hvy, hsy⟩ hρ'' => by
        rcases ρ'' with _ | ⟨y, _ | ⟨x, ρ⟩⟩
        exact (hpost ρ x y hP hρ''.2.2 hqa hρ''.2.1 hvy hsy).2.2)))).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- `KindOK` consequence rule giving the precondition/postcondition implications access to
`EnvFitsW w enc ρ`. -/
theorem KindOK_conseq_fits {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {A : AnsPred I} {Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {W : Computational.Proofs.WordRAM.Compile.DynSites.SiteD O I}
    {Γ : List (Ty S₀)} {t : Ty S₀}
    {P P' : Env Γ → Prop} {cm : Comp O I Γ t} {Q Q' : Env Γ → t.denote → Prop} {B B' : ℕ}
    (h : KindOK w enc A Q_dom W P cm Q B)
    (hP : ∀ ρ, P' ρ → EnvFitsW w enc ρ → P ρ)
    (hQ : ∀ ρ y, P' ρ → EnvFitsW w enc ρ → Q ρ y → Q' ρ y)
    (hB : B ≤ B') :
    KindOK w enc A Q_dom W P' cm Q' B' where
  sok := {
    fits := fun ρ hp hρ => h.sok.fits ρ (hP ρ hp hρ) hρ
    post := fun ρ hp hρ y hy => hQ ρ y hp hρ (h.sok.post ρ (hP ρ hp hρ) hρ y hy)
    dyn := fun ρ hp hρ => (h.sok.dyn ρ (hP ρ hp hρ) hρ).trans hB
  }
  qfit ρ hp hρ := h.qfit ρ (hP ρ hp hρ) hρ

/-- Branch-sensitive `Comp.ite` rule for `KCOK` (handles both `qFree = true` and `qFree = false`!). -/
theorem KCOK.ite {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    {b : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ .bool}
    {c d : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) Γ t}
    {Qb : Env Γ → Bool → Prop} {Q : Env Γ → t.denote → Prop} {Bb Bbody : ℕ}
    (hb : KEOK S ℓ w cap MP hWin qc Q_dom P b Qb Bb)
    (hc : KCOK S ℓ w cap MP hWin qc Q_dom (fun ρ => P ρ ∧ Qb ρ true) c Q Bbody)
    (hd : KCOK S ℓ w cap MP hWin qc Q_dom (fun ρ => P ρ ∧ Qb ρ false) d Q Bbody) :
    KCOK S ℓ w cap MP hWin qc Q_dom P (.ite b c d) Q (Bb + Bbody) := by
  by_cases hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) b = true
  · have hpb := isPureE2EOp_of_qFree (keyIndSpec S) MP b hq
    unfold KEOK at hb
    rw [lowerKindE_pure S ℓ MP w (hwPos hWin) b hpb] at hb
    unfold KCOK
    rw [lowerKindC_ite_pure S ℓ MP w (hwPos hWin) b c d hpb]
    exact KindOK.ite
      (fun ρ hPρ hρ => ⟨(kindOK_ret_unpack hb ρ hPρ hρ).1, (kindOK_ret_unpack hb ρ hPρ hρ).2.2⟩)
      (KindOK_conseq_fits hc
        (fun ρ ⟨hPρ, htr⟩ hρ => by
          have hqb := (kindOK_ret_unpack hb ρ hPρ hρ).2.1
          rw [htr] at hqb
          exact ⟨hPρ, hqb⟩)
        (fun _ _ _ _ h => h) le_rfl)
      (KindOK_conseq_fits hd
        (fun ρ ⟨hPρ, hfl⟩ hρ => by
          have hqb := (kindOK_ret_unpack hb ρ hPρ hρ).2.1
          rw [hfl] at hqb
          exact ⟨hPρ, hqb⟩)
        (fun _ _ _ _ h => h) le_rfl)
  · have hqf : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) b = false := Bool.eq_false_iff.2 hq
    unfold KCOK
    rw [lowerKindC_ite_nq S ℓ MP w (hwPos hWin) b c d hqf]
    have htail : KindOK w (aEnc ℓ Pt) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) Q_dom
        (rkSiteD S ℓ Pt MP w (hwPos hWin) qc)
        (fun ρ' => P (envTl ρ') ∧ Qb (envTl ρ') (envHd ρ'))
        (.ite (.var .zero) (lowerKindC S ℓ MP w (hwPos hWin) c).wk1
          (lowerKindC S ℓ MP w (hwPos hWin) d).wk1)
        (fun ρ' y => Q (envTl ρ') y) (0 + Bbody) :=
      KindOK.ite (Bb := 0) (Bbody := Bbody)
        (fun _ _ _ => ⟨trivial, le_rfl⟩)
        (hc.renameM (fun ⦃_⦄ v => .succ v) (fun ρ' ⟨⟨hP, hqb⟩, htr⟩ hρ' => by
          rcases ρ' with _ | ⟨b0, ρ⟩
          cases htr
          exact ⟨ρ, ⟨hP, hqb⟩, hρ'.2, fun _ _ => rfl, fun _ h => h⟩))
        (hd.renameM (fun ⦃_⦄ v => .succ v) (fun ρ' ⟨⟨hP, hqb⟩, hfl⟩ hρ' => by
          rcases ρ' with _ | ⟨b0, ρ⟩
          cases hfl
          exact ⟨ρ, ⟨hP, hqb⟩, hρ'.2, fun _ _ => rfl, fun _ h => h⟩))
    exact (hb.bind htail).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- Branch-sensitive `Comp.caseOpt` rule for `KCOK` (handles both `qFree = true` and `qFree = false`!). -/
theorem KCOK.caseOpt {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    {e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.opt a)}
    {n : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) Γ t}
    {s : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) (a :: Γ) t}
    {Qe : Env Γ → Option a.denote → Prop} {Q : Env Γ → t.denote → Prop} {Be Bbody : ℕ}
    (he : KEOK S ℓ w cap MP hWin qc Q_dom P e Qe Be)
    (hn : KCOK S ℓ w cap MP hWin qc Q_dom (fun ρ => P ρ ∧ Qe ρ none) n Q Bbody)
    (hs : KCOK S ℓ w cap MP hWin qc Q_dom
      (fun ρ' => P (envTl ρ') ∧ Qe (envTl ρ') (some (envHd ρ'))) s
      (fun ρ' y => Q (envTl ρ') y) Bbody) :
    KCOK S ℓ w cap MP hWin qc Q_dom P (.caseOpt e n s) Q (Be + Bbody) := by
  by_cases hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) e = true
  · have hpe := isPureE2EOp_of_qFree (keyIndSpec S) MP e hq
    unfold KEOK at he
    rw [lowerKindE_pure S ℓ MP w (hwPos hWin) e hpe] at he
    unfold KCOK
    rw [lowerKindC_caseOpt_pure S ℓ MP w (hwPos hWin) e n s hpe]
    exact KindOK.caseOpt
      (Qa := fun ρ x => Qe ρ (some x))
      (fun ρ hPρ hρ => by
        obtain ⟨hfe, hqe, hwe⟩ := kindOK_ret_unpack he ρ hPρ hρ
        exact ⟨hfe, hwe, fun x hx => by rw [hx] at hqe; exact hqe⟩)
      (KindOK_conseq_fits hn
        (fun ρ ⟨hPρ, hnone⟩ hρ => by
          have hqe := (kindOK_ret_unpack he ρ hPρ hρ).2.1
          rw [hnone] at hqe
          exact ⟨hPρ, hqe⟩)
        (fun _ _ _ _ h => h) le_rfl)
      hs
  · have hqf : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) e = false := Bool.eq_false_iff.2 hq
    unfold KCOK
    rw [lowerKindC_caseOpt_nq S ℓ MP w (hwPos hWin) e n s hqf]
    have htail : KindOK w (aEnc ℓ Pt) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) Q_dom
        (rkSiteD S ℓ Pt MP w (hwPos hWin) qc)
        (fun ρ' => P (envTl ρ') ∧ Qe (envTl ρ') (envHd ρ'))
        (.caseOpt (.var .zero) (lowerKindC S ℓ MP w (hwPos hWin) n).wk1
          ((lowerKindC S ℓ MP w (hwPos hWin) s).renameM (liftRen (fun ⦃_⦄ v => .succ v))))
        (fun ρ' y => Q (envTl ρ') y) (0 + Bbody) :=
      KindOK.caseOpt (Be := 0) (Bbody := Bbody)
        (Qa := fun ρ' x => Qe (envTl ρ') (some x))
        (fun ρ' ⟨_, hqe⟩ _ => ⟨trivial, le_rfl, fun x hx => by
          rcases ρ' with _ | ⟨o, ρ⟩
          cases hx
          exact hqe⟩)
        (hn.renameM (fun ⦃_⦄ v => .succ v) (fun ρ' ⟨⟨hP, hqe⟩, hnone⟩ hρ' => by
          rcases ρ' with _ | ⟨o, ρ⟩
          cases hnone
          exact ⟨ρ, ⟨hP, hqe⟩, hρ'.2, fun _ _ => rfl, fun _ h => h⟩))
        (hs.renameM (liftRen (fun ⦃_⦄ v => .succ v)) (fun ρ'' ⟨⟨hP, _⟩, hsome⟩ hρ'' => by
          rcases ρ'' with _ | ⟨x, _ | ⟨o, ρ⟩⟩
          exact ⟨.cons x ρ, ⟨hP, hsome⟩, ⟨hρ''.1, hρ''.2.2⟩,
            fun _ v => by cases v <;> rfl, fun _ h => h⟩))
    exact (he.bind htail).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

end LoweringCombinators

/-! ## §3. Canonical `KindReach` State Shape Invariant (Shared Across D1 & ADV) -/

section CanonicalKindReach

/-- Generic leaf-uniform `NatRange.Shp` over any `Ty S₀`. -/
@[expose] def kindUniformShp {S₀ : Sig} (szCap bitCap listCap natCap : ℕ) : (t : Ty S₀) → Shp t
  | .base _ => (szCap, bitCap)
  | .unit => ()
  | .bool => ()
  | .nat => natCap
  | .opt t => kindUniformShp szCap bitCap listCap natCap t
  | .prod t u => (kindUniformShp szCap bitCap listCap natCap t,
      kindUniformShp szCap bitCap listCap natCap u)
  | .sum t u => (kindUniformShp szCap bitCap listCap natCap t,
      kindUniformShp szCap bitCap listCap natCap u)
  | .list t => (listCap, kindUniformShp szCap bitCap listCap natCap t)
  | .tbl t => kindUniformShp szCap bitCap listCap natCap t

theorem kindUniformShp_le {S₀ : Sig} {sz₁ sz₂ bit₁ bit₂ list₁ list₂ nat₁ nat₂ : ℕ}
    (hsz : sz₁ ≤ sz₂) (hbit : bit₁ ≤ bit₂) (hlist : list₁ ≤ list₂) (hnat : nat₁ ≤ nat₂) :
    ∀ t : Ty S₀,
      Shp.Le t (kindUniformShp sz₁ bit₁ list₁ nat₁ t) (kindUniformShp sz₂ bit₂ list₂ nat₂ t)
  | .base _ => ⟨hsz, hbit⟩
  | .unit | .bool => trivial
  | .nat => hnat
  | .opt t | .tbl t => kindUniformShp_le hsz hbit hlist hnat t
  | .prod t u | .sum t u =>
      ⟨kindUniformShp_le hsz hbit hlist hnat t, kindUniformShp_le hsz hbit hlist hnat u⟩
  | .list t => ⟨hlist, kindUniformShp_le hsz hbit hlist hnat t⟩

theorem caps_kindUniformShp {S₀ : Sig} {w szCap bitCap listCap natCap : ℕ}
    (hbit : Fits w bitCap) (hlist : Fits w listCap) (hnat : Fits w natCap) :
    ∀ t : Ty S₀, Caps w t (kindUniformShp szCap bitCap listCap natCap t)
  | .base _ => hbit
  | .unit | .bool => trivial
  | .nat => hnat
  | .opt t | .tbl t => caps_kindUniformShp hbit hlist hnat t
  | .prod t u | .sum t u =>
      ⟨caps_kindUniformShp hbit hlist hnat t, caps_kindUniformShp hbit hlist hnat u⟩
  | .list t => ⟨hlist, caps_kindUniformShp hbit hlist hnat t⟩

/-- Shape of `drvTy S ℓ Pt` after `k` steps (`k = qTot - m`):
* `prins`, `bundles`, `opks`, `sends.hdr`, `insts.hdr` have `sz ≤ 500`, `bits ≤ 2 ^ 17` (`≤ 14564`
  bytes from `compKindAnsPred ... (2 ^ 17)`), so `compPureCallExc` (`min`) at `L = 16000` is `0`!
* `sends.bnd` comes from `KeyIndQuery` (`Q_in`: `≤ nIO` bits), bounded by `(nIO + 500, nIO + 2 ^ 17)`.
* `insts` and `instMeta` have list length `≤ min nInst k`, with active `gs` bounded by
  `(2 * ℓ + 2 ^ 21, 18 * ℓ + 2 ^ 25)` and `natCap = k + 2 ^ 32`.
* `kiSt` stays empty (`listCap = 0`) throughout 1-stage `kindRedHalted`. -/
@[expose] def kindDrvShp (S : Setup) (ℓ nIO nInst k : ℕ) {Pt : Type} :
    Shp (drvTy S ℓ Pt) :=
  let small := fun (t : Ty (atomicSig ℓ Pt)) => kindUniformShp 500 (2 ^ 17) k (2 ^ 32) t
  let sendEntryShp : Shp (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftTy
      (Pt := Pt) (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eMirrorSendEntryTy S ℓ)) :=
    (small _, (kindUniformShp (nIO + 500) (nIO + 2 ^ 17) k (2 ^ 32) _, small _))
  let gsShp : Shp (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftTy
      (Pt := Pt) (Computational.Proofs.E2E.Dsl.M2Interfaces.e2eGsTy ℓ)) :=
    kindUniformShp (2 * ℓ + 2 ^ 21) (18 * ℓ + 2 ^ 25) k (k + 2 ^ 32) _
  let instEntryShp : Shp (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftTy
      (Pt := Pt) (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eModelInstTy S ℓ)) :=
    (small _, (small _, (small _, (small _, (small _, gsShp)))))
  (((k, small _), ((k, small _), ((k, small _), (k, sendEntryShp)))),
   ((k, small _),
    (((k, small _), (k, small _)),
     ((min nInst k, instEntryShp),
      ((min nInst k, small _),
       (kindUniformShp 500 (2 ^ 17) 0 0 _,
        ((), ())))))))

/-- Shape of a single `sessHTy ℓ Pt = (kemTrackT ℓ Pt × .list (honestWireEntryT ℓ Pt))` after `k`
steps (`k = qTot - m`). -/
@[expose] def kindSessHShp (ℓ k : ℕ) {Pt : Type} : Shp (sessHTy ℓ Pt) :=
  (kindUniformShp (2 * ℓ + 130000) (18 * ℓ + 2 ^ 21) k (k + 2 ^ 32) _,
   (k, ((2 * ℓ + 130000, 9 * (2 * ℓ + 130000) + 1), ())))

theorem kindDrvShp_le (S : Setup) (ℓ nIO nInst : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {Pt : Type} :
    Shp.Le (drvTy S ℓ Pt) (kindDrvShp S ℓ nIO nInst k₁) (kindDrvShp S ℓ nIO nInst k₂) := by
  have hs := fun (t : Ty (atomicSig ℓ Pt)) =>
    kindUniformShp_le (S₀ := atomicSig ℓ Pt)
      (le_refl 500) (le_refl (2 ^ 17)) hk (le_refl (2 ^ 32)) t
  have hw := fun (t : Ty (atomicSig ℓ Pt)) =>
    kindUniformShp_le (S₀ := atomicSig ℓ Pt)
      (le_refl (nIO + 500)) (le_refl (nIO + 2 ^ 17)) hk (le_refl (2 ^ 32)) t
  have hg := fun (t : Ty (atomicSig ℓ Pt)) =>
    kindUniformShp_le (S₀ := atomicSig ℓ Pt)
      (le_refl (2 * ℓ + 2 ^ 21)) (le_refl (18 * ℓ + 2 ^ 25)) hk (Nat.add_le_add_right hk (2 ^ 32)) t
  have h0 := fun (t : Ty (atomicSig ℓ Pt)) =>
    kindUniformShp_le (S₀ := atomicSig ℓ Pt)
      (le_refl 500) (le_refl (2 ^ 17)) (le_refl 0) (le_refl 0) t
  have hmin : min nInst k₁ ≤ min nInst k₂ := min_le_min_left nInst hk
  exact ⟨⟨⟨hk, hs _⟩, ⟨hk, hs _⟩, ⟨hk, hs _⟩, ⟨hk, hs _, hw _, hs _⟩⟩,
    ⟨hk, hs _⟩, ⟨⟨hk, hs _⟩, ⟨hk, hs _⟩⟩,
    ⟨hmin, hs _, hs _, hs _, hs _, hs _, hg _⟩,
    ⟨hmin, hs _⟩, h0 _, trivial, trivial⟩

theorem kindSessHShp_le (ℓ : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {Pt : Type} :
    Shp.Le (sessHTy ℓ Pt) (kindSessHShp ℓ k₁) (kindSessHShp ℓ k₂) :=
  ⟨kindUniformShp_le (le_refl (2 * ℓ + 130000)) (le_refl (18 * ℓ + 2 ^ 21)) hk
     (Nat.add_le_add_right hk (2 ^ 32)) _,
   hk, ⟨le_rfl, le_rfl⟩, trivial⟩

theorem ghostSnapWFW_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {g : GhostState Bytes}
    (hg : GhostSnapWFW k₁ g) : GhostSnapWFW k₂ g :=
  ⟨hg.1, hg.2.1.trans hk, fun ep hep => (hg.2.2.1 ep hep).trans hk, hg.2.2.2.1, hg.2.2.2.2⟩

/-- **Single canonical `KindReach` state invariant** on
`(drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote` at remaining query count `m ≤ qTot`
(`k := qTot - m`, `nInst := min qStart (min (min b.q_on b.q_total) S.N_send_tot)`):
1. `m ≤ qTot`
2. `Sat (aEnc ℓ Pt) (drvTy S ℓ Pt) (kindDrvShp S ℓ nIO (nInst + 1) (qTot - m)) s.1`
3. Every active session `gs` in `s.1.2.2.2.1` satisfies `GhostSnapWFW (qTot - m)` on both parties
4. `Sat (aEnc ℓ Pt) (.list (sessHTy ℓ Pt)) (min (nInst + 1) k, kindSessHShp ℓ k) s.2` (the `+ 1`:
   `appendL (nInst + 1)` snocs clamp at `nInst + 1`, not `nInst`)
5. Every tracker `sh ∈ s.2` has raw `V1State` bytes `≤ 2 ^ 17` on both parties
   (spqr answers are capped at `e2eOpGuardCap = 2 ^ 20` bits) and `honestWires` byte lengths
   `≤ 2 * ℓ + 130000` (`rkWorstCaseBlobEq_130k_le` cap). -/
@[expose] def KindReach (S : Setup) (ℓ nIO : ℕ) (b : QueryBudget) (qStart qTot : ℕ)
    {Pt : Type} [BitCodec Pt] (m : ℕ)
    (s : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote) : Prop :=
  let k := qTot - m
  let nInst := min qStart (min (min b.q_on b.q_total) S.N_send_tot)
  m ≤ qTot ∧
    Sat (aEnc ℓ Pt) (drvTy S ℓ Pt) (kindDrvShp S ℓ nIO (nInst + 1) k) s.1 ∧
    (∀ d ∈ s.1.2.2.2.1, ∀ gs ∈ d.2.2.2.2.2,
      GhostSnapWFW k gs.1.1 ∧ GhostSnapWFW k gs.1.2) ∧
    Sat (aEnc ℓ Pt) (.list (sessHTy ℓ Pt)) (min (nInst + 1) k, kindSessHShp ℓ k) s.2 ∧
    (∀ sh ∈ s.2,
      (sh.1.2.2.1.1.length ≤ 2 ^ 17 ∧ sh.1.2.2.1.2.length ≤ 2 ^ 17) ∧
      ∀ e ∈ sh.2, e.1.length ≤ 2 * ℓ + 130000)

/-- Monotonicity of `KindReach` when remaining queries decrease (`m₂ ≤ m₁` ⇒ `qTot - m₁ ≤ qTot - m₂`). -/
theorem KindReach.step_noop {S : Setup} {ℓ nIO : ℕ} {b : QueryBudget} {qStart qTot m₁ m₂ : ℕ}
    {Pt : Type} [BitCodec Pt]
    {s : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote}
    (h : KindReach S ℓ nIO b qStart qTot m₁ s) (hm : m₂ ≤ m₁) :
    KindReach S ℓ nIO b qStart qTot m₂ s := by
  obtain ⟨hm1, hdrv, hgs, hsh, htr⟩ := h
  have hk : qTot - m₁ ≤ qTot - m₂ := Nat.sub_le_sub_left hm qTot
  let nInst := min qStart (min (min b.q_on b.q_total) S.N_send_tot)
  exact ⟨hm.trans hm1,
    sat_mono (aEnc ℓ Pt) _ _ _ _ (kindDrvShp_le S ℓ nIO (nInst + 1) hk) hdrv,
    fun d hd gs hgs0 => ⟨ghostSnapWFW_mono hk (hgs d hd gs hgs0).1,
      ghostSnapWFW_mono hk (hgs d hd gs hgs0).2⟩,
    sat_mono (aEnc ℓ Pt) (.list (sessHTy ℓ Pt)) _ _ _
      ⟨min_le_min_left (nInst + 1) hk, kindSessHShp_le ℓ hk⟩ hsh,
    htr⟩

end CanonicalKindReach

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
