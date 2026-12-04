/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`compFullEMFInst`, `activeAnsPred` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit
-- proof-setup: allow-public-import (`rkBOrig`, `wtIO`, `rkQueryArgOK` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSOKD
-- proof-setup: allow-public-import (`hwFour`, `ptWidth_eq_and_le` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
-- proof-setup: allow-public-import (`SessOK`, `envHd`, `envTl` in exported signatures)
public import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
-- proof-setup: allow-public-import (`wExpr`, `wComp`, `eWork`, `cWork` in exported signatures)
public import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.ReductionDsl.CostAlg.IoWork
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2E
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.DynSites
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.Templates.BlobEqW
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindWordsPerTag
import Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Form1.CompositionCodecsLawful
import Computational.Proofs.WordRAM.Form1.ReSampModelLink
import Computational.Proofs.WordRAM.Native.DesCost
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLay
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.LinkSlices
import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKBase
import Computational.Proofs.WordRAM.Session.SessLiftSOK

/-!
# Base Per-Tag Words, `rkSiteD`, Sharp `XQ` Bounds, and `KindOK` Combinators (`HaltedKindSimBase`, D1)

Untrusted, proofs only (`Computational/Proofs/`). Provides the shared arithmetic, `SiteD`, query
extra, answer-fitting, and compositional `KindOK` (`SessOK` + `compQFit`) foundation for
`HaltedKindSimSOKD` and `HaltedKindRedCodeInst` (`#66`, `COMP-ADVK-1`):

1. **Tight `2 ^ 20`-Cap `CompKindQueryCodecSpec` & Per-Tag Word Split (§1):**
   * `compKindQueryCodecSpec20`: instantiates `CompKindQueryCodecSpec` at `cap_ki := 2 ^ 20`
     (`= keyIndAnsBudget S`), dropping `.keyInd` deserialization extra from `O(9 * ℓ + 2 ^ 23)` to
     `≤ 10.5B` (`≤ 38 * (nIO + 1)` on `.roQuery`).
   * `wtConst`, `wtIOScaled`, and `rkTagWord_le`: discharges `hTagWord` of `HaltedKindWordsPerTag`
     against `ansBudgetSum (mprimAnsBudget ℓ) (fun _ : KeyIndQuery S => 2 ^ 20)`.

2. **Wide `130k` `blobEq` Bound, `rkPureOpW` / `rkSiteD`, & `exactX ≤ dynX` (§2):**
   * `rkWorstCaseBlobEq_130k_le` and `rkWorstCaseBlobEq_130k_bytes_and_pbytes_le` (`≤ 232 * rkBOrig`
     for all `ℓ < 10 ^ 6`, all `w` in `RAMWordWindow w`, and `min n₁ n₂ ≤ 2 * ℓ + 130000`, covering
     uninterpreted `qcs.A` `.spqrBraidSend` outputs up to `2 ^ 20` bits).
   * `rkPureOpW` and `rkSiteD`: charges `.bytesEq` / `.pbytesEq` by `blobEqExtra` (`rfl` match with
     `(compFullEMFInst ℓ Pt w hWin).opX`) and all other `AtomicPureOp`s by `(1600, 1600, compSz)`,
     giving unconditional `CompXB` + `exactX ≤ dynX` via `compXB_and_exactX_le_dynX_rkSiteD`.

3. **Sharp Per-Tag `XQ + 6` & `compKindAnsPred` Answer-Shape Lemmas (§3):**
   * Tight per-tag `XQ + 6` bounds at `cap = 2 ^ 20` for `.keyInd` (general, fixed, and `.roQuery`),
     dynamic symmetric ops (`99 * qlen`), flat `isIOOp` ops (`97 * qlen`), SPQR state ops, `.pow8`,
     looped chain ops (`≤ 1,500,000`), and all remaining fixed `MPrimG` ops.
   * `compKindAnsPred_valFitsW` and `compKindAnsPred_sat_cod`: proves `ValFitsW` and `Sat` for every
     active tag under `compKindAnsPred ... (2 ^ 20)`.

4. **`KindOK` (`SessOK` + `compQFit`) & `lowerKindC` / `lowerKindE` Lowering Algebra (§4):**
   * `KindOK` bundling `SessOK` and `compQFit`, closed under `ret`, `bind`, `ite`, `caseOpt`,
     `caseSum`, `sample`, `query`, `iter`, `findM`, `anyM`, `mapM`, `consumeFirstM`, `foldM`,
     `renameM`, and `conseq`.
   * `lowerKindC` / `lowerKindE` (`rfl`-matching `haltedPureKindRedSat.{init,handle,finish}`) and
     tabled/pure op lowering lemmas (`lowerKindE_pure`, `lowerKindE_tabledOp`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros RAMWordWindow ShortAnsAt
  ansBudgetSum wordsFor)
open _root_.SignalPqxdh (KeyIndQuery Primitives QueryBudget Setup keyIndSpec)
open _root_.SignalPqxdh.Security.Abstract (keyIndAnsBudget)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (bhTargetGameSpec e2eTargetGameCodec)
open CryptoVerification.E2E.Abstract (MPrimGA mprimAnsBudget sessionAnsSlack sessionGameAnsBound
  sessionIOBound)
open CryptoVerification.E2E.RAM (MPrimG ModelPrimArgs)
open _root_.ReductionDsl (AtomicPqxdhOp AtomicPureOp AtomicSpqrKemOp AtomicSymOp Comp
  CostedReduction Env Expr GameCodec Iface Ops PB Sig Ty Var anyML atomicE2EOps atomicPureOps
  atomicSig consumeFirstML drKeyT e2eKeyIndTargetIface findML foldML iterM keyIndQdec keyIndRdec
  liftRen mapML)
open SessionPrim (SessOp sessPrimSpec)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted)
open Computational.Proofs.ReductionDsl.CostAlg.IoWork (ExprCalls exprWork_mono_calls)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR OpQ OpQTbl RestQ SampQTbl TEmbed guardQ
  liftC liftE qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2eIface e2eRawTbl e2eRest e2eWireBij
  modelRawTbl)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelE)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (compFitsW_val foldML_append_single
  iterM_succ_right)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compSz)
open Computational.Proofs.WordRAM.Compile.CompXBExact (SitesOK exactX)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX exactX_le_dynX loopX_mono)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_coins_subset gsupp_findML_mem
  gsupp_foldML_fits gsupp_iterM_fits gsupp_query_inr_subset mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  opFitsK wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (compOps_inlR compOps_liftC_of_untabled
  compOps_renameM)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv Caps EnvSat IfHooks OpHooks Sat Shp aComp
  aComp_sound aExpr aExpr_sound envSat_cons loopShp sat_mono valFitsW_of_sat)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampI)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (blobEqExtra blobEqExtra_bytes_le
  blobEqExtra_nine_len_le blobEqExtra_pbytes_le)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (NSerS compKindAnsPred
  compKindAnsPred_of_shortAnsAt compKindBij_sigma_split compKindQueryCode compKindQueryCode_XQ_dyn_le
  compKindQueryCode_XQ_pow8_le compKindQueryCode_XQ_static_le compKindQueryCode_okOn
  compKindQueryCode_queryL compKindQueryCode_queryR compKindQueryCode_queryW e2eOpCod_adm
  e2eOpCod_layK_le e2eOpCod_noNatTag e2eOpGuardCap e2eOpGuardCap_le_18ell_23 e2eOpRawExt e2eOpSer
  e2eOpSer_bits e2eOpSer_stk_le isDynAnsE2EOp isPow8E2EOp
  keyIndChalSer keyIndChalSer_bits keyIndChalSer_time_le keyIndRespLay keyIndRespLay_layEnc
  keyIndRespLay_layK_le keyIndRespLay_valFitsW kindWireAnsEnc layKB layK_sLay_le
  mprimAnsBudget_le_e2eOpRawExt mprimTightBudget_le_e2eOpGuardCap pqxdhOp_layEnc ptWidth
  sessDomSer_time_le shortAnsAt_kindWire_iff shortAnsAt_mono)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (activeAnsPred
  compFullEMFInst compFullEMFInst_opTableOKSize compKindAnsPred_active_finite compPureCw
  compPureGateHooks compPureGateHooks_sound compPureOpWeight_le_of_gate compXB_exactX_on
  dynX_eq_activeAnsPred exactX_eq_activeAnsPred gsuppFiniteAll_activeAnsPred
  sitesOK_iff_activeAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (haltedPureKindRedSat withCodecSat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSOKD (isIOOp isSpqrStateOp
  ramWordWindow_ge64 rkArgCap rkBOrig rkQueryArgOK wtIO)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindWordsPerTag (chainFromVn_bucket_words_le
  other17_bucket_words_le other20_bucket_words_le_two spqrState_bucket_words_le
  wordsFor_antitone_w)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst (CompKindQueryCodecSpec
  eighteen_ell_add_26_le_sessionIOBound nine_ell_add_23_le_sessionIOBound)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour ptWidth_eq_and_le)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindBij compKindIface
  compKindSampCode e2eActiveTag e2eKeyIndTargetIfaceR e2eKeyIndWireBijR hwPos pureKindRedOf
  tblPostOps_isPureE2EOp)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (isNonHmacE2EOp)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsPureE2EOp compOps_compUnInl
  compOps_isInl_of_pure compUnInl exprOps_exprUnInl exprOps_isInl_of_pure exprUnInl)
open Computational.Proofs.WordRAM.Form1.ReSampModelLink (atomicSampFn)
open Computational.Proofs.WordRAM.Native.DesCost (layK ndesTD)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl sessCodLay_layEnc)
open Computational.Proofs.WordRAM.Native.SessLay (adm sLay)
open Computational.Proofs.WordRAM.Native.SessLayPt (sLayPt sLayPt_layEnc_eq_sLay)
open Computational.Proofs.WordRAM.Native.SessQuerySer (layNoNatTag regQ_ge13 sessDomSer
  valFitsW_of_layNoNatTag)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK dynX_renameM envHd envTl
  exprFitsW_renameM exprWork_renameM wireEval_renameM)
open Computational.Proofs.WordRAM.Session.LinkSlices (NatLeavesLt)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift (cWork eWork eWork_le liftE_of_qFree
  sessOK_of_aComp wComp wExpr)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (natLeavesLt_of_layNoNatTag ofCapAndNat
  sat_ofCapAndNat_of_layEnc)

/-! ## §1. Tight `2 ^ 20`-Cap `CompKindQueryCodecSpec` & Per-Tag Word Split (`rkTagWord_le`) -/

section TagWordsAndCodec20

/-- Sharp `CompKindQueryCodecSpec` instantiated at `cap_ki := 2 ^ 20` (`= keyIndAnsBudget S`),
keeping `.keyInd` deserialization extra at `O(2 ^ 20)` (`≤ 10.5B ≤ 38 * (nIO + 1)`). -/
@[expose] def compKindQueryCodecSpec20 {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ qep w n : ℕ) (MP_args : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt)
    (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) :
    CompKindQueryCodecSpec S ℓ MP_args w (hwPos hWin) (sessionIOBound ℓ qep n) where
  A := compKindAnsPred S ℓ Pt MP_args w (hwPos hWin) (2 ^ 20)
  qc := compKindQueryCode S ℓ Pt MP_args w (hwPos hWin) (hwFour hWin) (2 ^ 20)
  qc_ok := by
    obtain ⟨hPtEq, _, _⟩ := ptWidth_eq_and_le hPtW
    exact compKindQueryCode_okOn (O := atomicPureOps ℓ Pt) (M := RAMMacros.none) (B := 35)
      hLaw hPtEq MP_args (hwPos hWin) (hwFour hWin)
  qc_r := compKindQueryCode_queryR (by decide : 3 ≤ 7) S ℓ w (2 ^ 20) Pt MP_args
    (hwPos hWin) (hwFour hWin)
  qc_w := fun N h512 hwN hcapN h8ℓ => by
    obtain ⟨_, hPt512, _⟩ := ptWidth_eq_and_le hPtW
    have hcapN' : sessionIOBound ℓ qep n ≤ N := (Nat.le_succ _).trans hcapN
    have hcap0 := nine_ell_add_23_le_sessionIOBound ℓ qep n
    have hcap18 := eighteen_ell_add_26_le_sessionIOBound ℓ qep n
    have h20 : 2 ^ 20 ≤ 9 * ℓ + 2 ^ 23 :=
      le_trans (Nat.pow_le_pow_right (by decide) (by decide : 20 ≤ 23)) (Nat.le_add_left _ _)
    have h23_26 : 18 * ℓ + 2 ^ 23 ≤ 18 * ℓ + 2 ^ 26 :=
      Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) (by decide : 23 ≤ 26)) _
    exact compKindQueryCode_queryW MP_args (hwPos hWin) (hwFour hWin) h512 hwN
      ((h20.trans hcap0).trans hcapN') ((h23_26.trans hcap18).trans hcapN') (hPt512.trans h512) h8ℓ
  qc_l := compKindQueryCode_queryL S ℓ w (2 ^ 20) Pt MP_args (hwPos hWin) (hwFour hWin)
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
      refine shortAnsAt_mono hShort ?_
      change keyIndAnsBudget S (keyIndQdec x) ≤ 2 ^ 20
      dsimp only [keyIndAnsBudget]
      exact Nat.pow_le_pow_right (by decide) (by decide : 17 ≤ 20)
    · trivial

/-- `nIO`-independent per-tag word weight `21800 * atomicE2EOps.cost o` (`0` on `.keyInd`). -/
@[expose] def wtConst {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw : 0 < w} :
    (compKindIface S ℓ Pt MP w hw).Tag → ℕ
  | .inl (.inl ⟨o, _⟩) =>
      21800 * (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).cost o
  | _ => 0

/-- Scaled `isIOOp` per-tag word weight `3 * (nIO + 1) * wtIO g`. -/
@[expose] def wtIOScaled {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw : 0 < w} (nIO : ℕ)
    (g : (compKindIface S ℓ Pt MP w hw).Tag) : ℕ :=
  3 * (nIO + 1) * wtIO (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) (w := w) (hw := hw) g

theorem wtConst_op_le {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw : 0 < w}
    (g : { o // (modelRawTbl ℓ Pt (keyIndSpec S) MP o).isSome = true }) :
    wtConst (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) (w := w) (hw := hw) (.inl (.inl g)) ≤
      21800 * (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).cost g.1 :=
  le_rfl

theorem wtConst_keyInd_eq_zero {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw : 0 < w}
    (g : (e2eKeyIndTargetIfaceR S ℓ Pt w hw).Tag) :
    wtConst (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) (w := w) (hw := hw) (.inl (.inr (.inr g))) = 0 :=
  rfl

private theorem queries_wtIOScaled_eq {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw : 0 < w} {O : Ops (atomicSig ℓ Pt)}
    {Δ : List (Ty (atomicSig ℓ Pt))} {u : Ty (atomicSig ℓ Pt)}
    (c : Comp O (compKindIface S ℓ Pt MP w hw) Δ u) (nIO : ℕ) :
    c.queries (wtIOScaled (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) (w := w) (hw := hw) nIO)
      (fun _ => 0) =
    3 * (nIO + 1) *
      c.queries (wtIO (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) (w := w) (hw := hw))
        (fun _ => 0) := by
  induction c with
  | ret _ | sample _ _ => simp [Comp.queries]
  | query g _ => simp [Comp.queries, wtIOScaled]
  | bind _ _ ih1 ih2 => simp only [Comp.queries, ih1, ih2, Nat.mul_add]
  | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      simp only [Comp.queries, ih1, ih2, Nat.mul_max_mul_left]
  | iter n _ _ ih | findM n _ _ ih | anyM n _ _ ih | mapM n _ _ ih | foldM n _ _ _ ih =>
      simp only [Comp.queries, ih]
      ring
  | consumeFirstM n _ _ _ ih =>
      simp only [Comp.queries, ih]
      ring

theorem queries_wtIOScaled_le {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw : 0 < w} {O : Ops (atomicSig ℓ Pt)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp O (compKindIface S ℓ Pt MP w hw) Γ t) (nIO r : ℕ)
    (h : cm.queries (wtIO (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) (w := w) (hw := hw))
      (fun _ => 0) ≤ r) :
    cm.queries (wtIOScaled (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) (w := w) (hw := hw) nIO)
      (fun _ => 0) ≤ 3 * (nIO + 1) * r := by
  rw [queries_wtIOScaled_eq]
  exact Nat.mul_le_mul_left _ h

theorem queriesAt_wtIOScaled_zero {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw : 0 < w} {O : Ops (atomicSig ℓ Pt)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp O (compKindIface S ℓ Pt MP w hw) Γ t) (ρ : Env Γ) (nIO : ℕ)
    (h : cm.queriesAt (wtIO (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) (w := w) (hw := hw))
      (fun _ => 0) ρ = 0) :
    cm.queriesAt (wtIOScaled (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) (w := w) (hw := hw) nIO)
      (fun _ => 0) ρ = 0 := by
  suffices hEq : ∀ {Δ : List (Ty (atomicSig ℓ Pt))} {u : Ty (atomicSig ℓ Pt)}
      (c : Comp O (compKindIface S ℓ Pt MP w hw) Δ u) (env : Env Δ),
      c.queriesAt (wtIOScaled (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) (w := w) (hw := hw) nIO)
        (fun _ => 0) env =
      3 * (nIO + 1) *
        c.queriesAt (wtIO (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) (w := w) (hw := hw))
          (fun _ => 0) env by
    rw [hEq, h, Nat.mul_zero]
  intro Δ u c
  induction c with
  | ret _ | sample _ _ => intro _; simp [Comp.queriesAt]
  | query g _ => intro _; simp [Comp.queriesAt, wtIOScaled]
  | bind c0 k0 ih1 ih2 =>
      intro env
      dsimp only [Comp.queriesAt]
      cases hc : c0.pureEval? env <;>
        simp only [ih1 env, ih2, queries_wtIOScaled_eq, Nat.mul_add]
  | ite b _ _ ih1 ih2 =>
      intro env; dsimp only [Comp.queriesAt]; split <;> [exact ih1 env; exact ih2 env]
  | caseOpt e _ _ ih1 ih2 =>
      intro env; dsimp only [Comp.queriesAt]
      cases e.eval env <;> [exact ih1 env; exact ih2 _]
  | caseSum e _ _ ih1 ih2 =>
      intro env; dsimp only [Comp.queriesAt]
      cases e.eval env <;> [exact ih1 _; exact ih2 _]
  | iter n _ b0 _ | findM n _ b0 _ | anyM n _ b0 _ | mapM n _ b0 _ | foldM n _ _ b0 _ =>
      intro env; simp only [Comp.queriesAt, queries_wtIOScaled_eq b0 nIO]; ring
  | consumeFirstM n _ b0 _ _ =>
      intro env; simp only [Comp.queriesAt, queries_wtIOScaled_eq b0 nIO]; ring

/-- **Universal per-tag `MPrimG` word-count bound (`rkTagWord_le`)** across all `w` in
`RAMWordWindow w` (`64 ≤ w ≤ 192`, hence `35 ≤ w`) and `18 * ℓ + 2 ^ 28 ≤ nIO`, matching
`HaltedKindWordsPerTag` at `ansW = ansBudgetSum (mprimAnsBudget ℓ) (fun _ : KeyIndQuery S => 2 ^ 20)`. -/
theorem rkTagWord_le {S : Setup} {ℓ w nIO : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (hnIO : 18 * ℓ + 2 ^ 28 ≤ nIO)
    (g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag)
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote)
    (mq : (MPrimG ℓ Pt).Domain)
    (hg : e2eActiveTag g)
    (hQ : rkQueryArgOK ℓ nIO MP (hwPos hWin) g x)
    (hto : (compKindBij S ℓ Pt MP w (hwPos hWin)).toQ g x = .inl mq) :
    let ansChal := ansBudgetSum (W₁ := MPrimGA ℓ Pt) (W₂ := keyIndSpec S)
      (mprimAnsBudget ℓ (Pt := Pt)) (fun _ : KeyIndQuery S => 2 ^ 20)
    wordsFor w ((BitCodec.encode (.inl mq : (MPrimG ℓ Pt + keyIndSpec S).Domain)).length) +
      wordsFor w ((BitCodec.encode (.inl mq : (MPrimG ℓ Pt + keyIndSpec S).Domain)).length +
        ansChal (.inl mq)) ≤
      wtConst g + wtIOScaled nIO g := by
  intro ansChal
  have hw35 : 35 ≤ w := by have := (ramWordWindow_ge64 hWin).1; omega
  dsimp only [rkQueryArgOK] at hQ
  rw [hto] at hQ
  set qLen := (BitCodec.encode (.inl mq : (MPrimG ℓ Pt + keyIndSpec S).Domain)).length
  rcases g with (⟨o, ho⟩ | (s | ⟨⟩)) | _
  · dsimp only [wtConst, wtIOScaled, wtIO, rkArgCap] at hQ ⊢
    have hExt := mprimAnsBudget_le_e2eOpRawExt MP
      (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin))
      (e2eKeyIndWireBijR S ℓ Pt w (hwPos hWin)) o ho x (bW := fun _ : KeyIndQuery S => 2 ^ 20)
    dsimp only at hExt
    change ansBudgetSum (mprimAnsBudget ℓ) (fun _ : KeyIndQuery S => 2 ^ 20)
        ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ (.inl (.inl ⟨o, ho⟩)) x) ≤
      e2eOpRawExt ℓ o
        (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ (.inl (.inl ⟨o, ho⟩)) x)).length
      at hExt
    rw [hto] at hExt
    change ansChal (.inl mq) ≤ e2eOpRawExt ℓ o qLen at hExt
    by_cases hio : isIOOp o = true
    · simp only [hio, ↓reduceIte, Nat.mul_one] at hQ ⊢
      have h18 : (2 : ℕ) ^ 18 = 262144 := by norm_num
      have h20 : (2 : ℕ) ^ 20 = 1048576 := by norm_num
      have h22 : (2 : ℕ) ^ 22 = 4194304 := by norm_num
      have h28 : (2 : ℕ) ^ 28 = 268435456 := by norm_num
      have h17 : (2 : ℕ) ^ 17 = 131072 := by norm_num
      have ha : ansChal (.inl mq) ≤ qLen + 18 * ℓ + 2 ^ 20 := by
        refine hExt.trans ?_
        rcases o with (_ | oc) | ((_ | _) | os | (osp | _)) <;>
          try exact Bool.noConfusion hio
        · cases oc <;> first | exact Bool.noConfusion hio | (simp only [e2eOpRawExt, h17, h20]; omega)
        · cases os <;> first | exact Bool.noConfusion hio | (simp only [e2eOpRawExt, h17, h18, h20]; omega)
        · cases osp <;> first | exact Bool.noConfusion hio | (simp only [e2eOpRawExt, h20]; omega)
      have hwq : wordsFor w qLen ≤ wordsFor 35 qLen := wordsFor_antitone_w (by omega) hw35 qLen
      have hwa : wordsFor w (qLen + ansChal (.inl mq)) ≤ wordsFor 35 (qLen + ansChal (.inl mq)) :=
        wordsFor_antitone_w (by omega) hw35 (qLen + ansChal (.inl mq))
      have hq35 : wordsFor 35 qLen = (qLen + 34) / 35 := by simp [wordsFor]
      have ha35 : wordsFor 35 (qLen + ansChal (.inl mq)) =
          (qLen + ansChal (.inl mq) + 34) / 35 := by simp [wordsFor]
      rw [h20] at ha
      rw [h22] at hQ
      rw [h28] at hnIO
      omega
    · simp only [hio, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.add_zero] at hQ ⊢
      by_cases hsp : isSpqrStateOp o = true
      · simp only [hsp, ↓reduceIte] at hQ
        rcases o with (_ | _) | ((_ | _) | _ | (osp | _)) <;>
          try exact Bool.noConfusion hsp
        have ha : ansChal (.inl mq) ≤ 2 ^ 23 := by
          have h20 : (2 : ℕ) ^ 20 ≤ 2 ^ 23 := by norm_num
          cases osp <;> first | exact Bool.noConfusion hsp |
            exact hExt.trans (by simp only [e2eOpRawExt]; omega)
        have hc : 24 ≤ (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).cost
            (.inr (.inr (.inr (.inl osp)))) := by
          cases osp <;> first | exact Bool.noConfusion hsp | (
            dsimp only [atomicE2EOps, Ops.sum, Sum.elim, _root_.ReductionDsl.atomicAdapterOps,
              _root_.ReductionDsl.atomicSpqrKemOps, AtomicSpqrKemOp.cost]
            omega)
        exact (spqrState_bucket_words_le hw35 hQ ha).trans (Nat.mul_le_mul_left 21800 hc)
      · simp only [hsp, Bool.false_eq_true, ↓reduceIte] at hQ
        have hcost1 : 1 ≤ (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).cost o :=
          Inst1.atomicE2EOps_one_le_cost ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT o
        rcases o with (_ | oc) | ((⟨⟩ | ⟨⟩) | os | (osp | op))
        · exact Bool.noConfusion ho
        · exact (other17_bucket_words_le hw35 hQ hExt).trans (by omega)
        · exact (other17_bucket_words_le hw35 hQ hExt).trans (by omega)
        · exact (other17_bucket_words_le hw35 hQ hExt).trans (by omega)
        · cases os <;> first
            | exact absurd rfl hio
            | exact (other17_bucket_words_le hw35 hQ hExt).trans (by omega)
        · cases osp with
          | spqrBraidRecv => exact absurd rfl hio
          | spqrChainAddEpoch | spqrBraidSend => exact absurd rfl hsp
          | spqrChainFromVn =>
              have hc16 : 16 ≤ (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).cost
                  (.inr (.inr (.inr (.inl .spqrChainFromVn)))) := by
                dsimp only [atomicE2EOps, Ops.sum, Sum.elim, _root_.ReductionDsl.atomicAdapterOps,
                  _root_.ReductionDsl.atomicSpqrKemOps, AtomicSpqrKemOp.cost]
                omega
              exact (chainFromVn_bucket_words_le hw35 hQ hExt).trans
                (Nat.mul_le_mul_left 21800 hc16)
          | spqrNegotiateInit =>
              have hc2 : 2 ≤ (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).cost
                  (.inr (.inr (.inr (.inl .spqrNegotiateInit)))) := by
                dsimp only [atomicE2EOps, Ops.sum, Sum.elim, _root_.ReductionDsl.atomicAdapterOps,
                  _root_.ReductionDsl.atomicSpqrKemOps, AtomicSpqrKemOp.cost]
                omega
              exact (other20_bucket_words_le_two hw35 hQ hExt).trans
                (Nat.mul_le_mul_left 21800 hc2)
          | spqrV1InitOp | spqrChainNextKey | kem768FromSeed | kem768Encaps1
          | kem768Encaps2 | kem768Decaps | kem768ValidPk =>
              exact (other17_bucket_words_le hw35 hQ hExt).trans (by omega)
        · exact (other17_bucket_words_le hw35 hQ hExt).trans (by omega)
  · nomatch s
  · exact nomatch hto
  · exact hg.elim

end TagWordsAndCodec20

/-! ## §2. Wide `130k` `blobEq` Bound, `rkPureOpW` / `rkSiteD`, & `exactX ≤ dynX` -/

section RkSiteDAndBlobEq

/-- **Wide `blobEqExtra` bound across all `ℓ < 10 ^ 6` and all `w` in `RAMWordWindow w`** for
uninterpreted `qcs.A` `honestWire` entries (`min n₁ n₂ ≤ 2 * ℓ + 130000`, covering `.spqrBraidSend`
guarded at `2 ^ 20` bits): `2 * blobEqExtra ≤ 9,252,396 ≤ 232 * rkBOrig` (`9,280,000`), leaving
`> 12.7M` per `qInst` slot inside `550 * rkBOrig = 22,000,000`. -/
theorem rkWorstCaseBlobEq_130k_le {ℓ w n₁ n₂ : ℕ} (hℓ : ℓ < 10 ^ 6) (hWin : RAMWordWindow w)
    (hmin : min n₁ n₂ ≤ 2 * ℓ + 130000) :
    2 * blobEqExtra w (9 * n₁ + 1) (9 * n₂ + 1) ≤ 232 * rkBOrig := by
  have hw64 : 64 ≤ w := (ramWordWindow_ge64 hWin).1
  have h1 : blobEqExtra w (9 * n₁ + 1) (9 * n₂ + 1) ≤ 139 * (min n₁ n₂ / w + 1) :=
    blobEqExtra_nine_len_le w n₁ n₂
  have hmin_bound : min n₁ n₂ ≤ 2130000 := by omega
  have hdiv64 : min n₁ n₂ / w ≤ min n₁ n₂ / 64 := Nat.div_le_div_left hw64 (by decide)
  have hdiv_top : min n₁ n₂ / 64 ≤ 2130000 / 64 := Nat.div_le_div_right hmin_bound
  unfold rkBOrig
  omega

theorem rkWorstCaseBlobEq_130k_bytes_and_pbytes_le {ℓ w : ℕ} (hℓ : ℓ < 10 ^ 6)
    (hWin : RAMWordWindow w) (a b : List (BitVec 8)) (pa pb : List UInt8)
    (hb : min a.length b.length ≤ 2 * ℓ + 130000)
    (hp : min pa.length pb.length ≤ 2 * ℓ + 130000) :
    2 * blobEqExtra w (BitCodec.encode a).length (BitCodec.encode b).length ≤ 232 * rkBOrig ∧
    2 * blobEqExtra w (BitCodec.encode pa).length (BitCodec.encode pb).length ≤ 232 * rkBOrig := by
  have hw64 : 64 ≤ w := (ramWordWindow_ge64 hWin).1
  have hB := blobEqExtra_bytes_le w a b
  have hP := blobEqExtra_pbytes_le w pa pb
  have hdB : min a.length b.length / w ≤ 2130000 / 64 :=
    (Nat.div_le_div_left hw64 (by decide)).trans (Nat.div_le_div_right (by omega))
  have hdP : min pa.length pb.length / w ≤ 2130000 / 64 :=
    (Nat.div_le_div_left hw64 (by decide)).trans (Nat.div_le_div_right (by omega))
  unfold rkBOrig
  exact ⟨by omega, by omega⟩

/-- Sharp pure-operator site weight on `atomicPureOps ℓ Pt`: exact `blobEqExtra` (`≤ 139 *
(min / w + 1)`) on `.bytesEq` and `.pbytesEq` (saving `11.5×` vs `1600`), and `(1600, 1600, compSz)`
on all other pure operations. -/
@[expose] def rkPureOpW (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ) :
    (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → ℕ
  | .bytesEq _ _, (a, b) => blobEqExtra w (BitCodec.encode a).length (BitCodec.encode b).length
  | .pbytesEq _ _, (a, b) => blobEqExtra w (BitCodec.encode a).length (BitCodec.encode b).length
  | o, x => 1600 * (atomicPureOps ℓ Pt).cost o + 1600 * compSz ℓ Pt w o x

theorem compFullEMFInst_opX_le_rkPureOpW (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ)
    (hWin : RAMWordWindow w) (o : AtomicPureOp) (x : ((atomicPureOps ℓ Pt).dom o).denote) :
    (compFullEMFInst ℓ Pt w hWin).opX o x ≤ rkPureOpW ℓ Pt w o x := by
  cases o with
  | bytesEq m₁ m₂ =>
      rcases x with ⟨a, b⟩
      exact le_rfl
  | pbytesEq m₁ m₂ =>
      rcases x with ⟨a, b⟩
      exact le_rfl
  | _ => exact compFullEMFInst_opTableOKSize ℓ Pt w hWin _ trivial x

/-- Pointwise domination `rkPureOpW ≤ 1600 * cost + 1600 * compSz` (`139 ≤ 1600` on `blobEq`). -/
theorem rkPureOpW_le_1600 (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ) (o : AtomicPureOp)
    (x : ((atomicPureOps ℓ Pt).dom o).denote) :
    rkPureOpW ℓ Pt w o x ≤ 1600 * (atomicPureOps ℓ Pt).cost o + 1600 * compSz ℓ Pt w o x := by
  cases o with
  | bytesEq m₁ m₂ =>
      rcases x with ⟨a, b⟩
      have h1 := blobEqExtra_bytes_le w a b
      dsimp only [rkPureOpW, compSz]
      omega
  | pbytesEq m₁ m₂ =>
      rcases x with ⟨a, b⟩
      have h1 := blobEqExtra_pbytes_le w a b
      dsimp only [rkPureOpW, compSz]
      omega
  | _ => exact le_rfl

/-- Any gated `atomicPureOps` call at `RAMWordWindow w` has `rkPureOpW` bounded by `compPureCw`. -/
theorem rkPureOpW_le_of_gate {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (L G Nb K : ℕ)
    (H : OpHooks (atomicPureOps ℓ Pt)) (hH : H.Sound (aEnc ℓ Pt))
    (o : AtomicPureOp) (s : Shp ((atomicPureOps ℓ Pt).dom o))
    (x : ((atomicPureOps ℓ Pt).dom o).denote)
    (hx : Sat (aEnc ℓ Pt) _ s x)
    (hf : Fits w (opFitsK * w * ((compPureGateHooks w L G Nb K H).opIo o s + 1))) :
    rkPureOpW ℓ Pt w o x ≤ compPureCw ℓ Pt L G Nb K o :=
  (rkPureOpW_le_1600 ℓ Pt w o x).trans
    (compPureOpWeight_le_of_gate (ramWordWindow_ge64 hWin).1 L G Nb K H hH o s x hx hf)

/-- One-shot `exprFitsW ∧ Sat ∧ exprWork (rkPureOpW ℓ Pt w) e ρ ≤ B` for any pure expression `e`
walked at `compPureGateHooks w L G Nb K H`. -/
theorem kindExpr_ok {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (L G Nb K : ℕ)
    (H : OpHooks (atomicPureOps ℓ Pt)) (hH : H.Sound (aEnc ℓ Pt))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ε : AEnv Γ) (e : Expr (atomicPureOps ℓ Pt) Γ t) {B : ℕ}
    (hok : (aExpr w (compPureGateHooks w L G Nb K H) ε e).2)
    (hw : wExpr w (compPureGateHooks w L G Nb K H) ε e)
    (hwork : eWork w (compPureGateHooks w L G Nb K H) (compPureCw ℓ Pt L G Nb K) ε e ≤ B)
    (ρ : Env Γ) (hρ : EnvSat (aEnc ℓ Pt) ε ρ) :
    exprFitsW w (aEnc ℓ Pt) e ρ ∧
      Sat (aEnc ℓ Pt) t (aExpr w (compPureGateHooks w L G Nb K H) ε e).1 (e.eval ρ) ∧
      exprWork (rkPureOpW ℓ Pt w) e ρ ≤ B := by
  have hHg := compPureGateHooks_sound w L G Nb K H hH
  obtain ⟨hf, hs⟩ := aExpr_sound w (aEnc ℓ Pt) _ hHg e ε ρ hρ hok
  refine ⟨hf, hs, (eWork_le w (aEnc ℓ Pt) _ hHg (rkPureOpW ℓ Pt w) (compPureCw ℓ Pt L G Nb K)
    (fun o s x hx hfit => rkPureOpW_le_of_gate hWin L G Nb K H hH o s x hx hfit)
    e ε ρ hρ hok hw).trans hwork⟩

/-- Canonical run-local `SiteD` on `compKindIface` pairing `rkPureOpW`, sampler extra `6`, and
query extra `qc.XQ g x + 6`. -/
@[expose] def rkSiteD (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    (qc : QueryCode (compKindIface S ℓ Pt MP w hw)) :
    SiteD (atomicPureOps ℓ Pt) (compKindIface S ℓ Pt MP w hw) where
  f := rkPureOpW ℓ Pt w
  s := fun _ _ => 6
  q := fun g x => qc.XQ g x + 6

private theorem foldrAll_true {α β : Type} (f : α → β → β) {P : α → β → Prop}
    (hP : ∀ a b, P a b) :
    ∀ (xs : List α) (z : β),
      Computational.Proofs.ReductionDsl.CostAlg.IoWork.foldrAll f P xs z
  | [], _ => trivial
  | x :: xs, z => ⟨hP x _, foldrAll_true f hP xs z⟩

private theorem exprCalls_opX_le_rkPureOpW (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ)
    (hWin : RAMWordWindow w) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicPureOps ℓ Pt) Γ t) (ρ : Env Γ),
      ExprCalls (fun o x => (compFullEMFInst ℓ Pt w hWin).opX o x ≤ rkPureOpW ℓ Pt w o x) e ρ
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _ | _, _, .none, _
  | _, _, .nil, _ => trivial
  | _, _, .op o a, ρ =>
      ⟨exprCalls_opX_le_rkPureOpW ℓ Pt w hWin a ρ,
       compFullEMFInst_opX_le_rkPureOpW ℓ Pt w hWin o (a.eval ρ)⟩
  | _, _, .mulK _ a, ρ | _, _, .divK _ a, ρ | _, _, .modK _ a, ρ | _, _, .not a, ρ
  | _, _, .fst a, ρ | _, _, .snd a, ρ | _, _, .inl a, ρ | _, _, .inr a, ρ | _, _, .some a, ρ
  | _, _, .len a, ρ | _, _, .tconst a, ρ => exprCalls_opX_le_rkPureOpW ℓ Pt w hWin a ρ
  | _, _, .add a b, ρ | _, _, .sub a b, ρ | _, _, .lt a b, ρ | _, _, .eqN a b, ρ
  | _, _, .and a b, ρ | _, _, .pair a b, ρ | _, _, .cons a b, ρ | _, _, .take a b, ρ
  | _, _, .appendL _ a b, ρ | _, _, .tget a b, ρ =>
      ⟨exprCalls_opX_le_rkPureOpW ℓ Pt w hWin a ρ, exprCalls_opX_le_rkPureOpW ℓ Pt w hWin b ρ⟩
  | _, _, .letE a b, ρ =>
      ⟨exprCalls_opX_le_rkPureOpW ℓ Pt w hWin a ρ,
       exprCalls_opX_le_rkPureOpW ℓ Pt w hWin b (.cons (a.eval ρ) ρ)⟩
  | _, _, .ite c a b, ρ | _, _, .tset c a b, ρ =>
      ⟨exprCalls_opX_le_rkPureOpW ℓ Pt w hWin c ρ,
       exprCalls_opX_le_rkPureOpW ℓ Pt w hWin a ρ,
       exprCalls_opX_le_rkPureOpW ℓ Pt w hWin b ρ⟩
  | _, _, .caseOpt e n s, ρ =>
      ⟨exprCalls_opX_le_rkPureOpW ℓ Pt w hWin e ρ, by
        cases e.eval ρ with
        | none => exact exprCalls_opX_le_rkPureOpW ℓ Pt w hWin n ρ
        | some v => exact exprCalls_opX_le_rkPureOpW ℓ Pt w hWin s (.cons v ρ)⟩
  | _, _, .caseSum e l r, ρ =>
      ⟨exprCalls_opX_le_rkPureOpW ℓ Pt w hWin e ρ, by
        cases e.eval ρ with
        | inl a => exact exprCalls_opX_le_rkPureOpW ℓ Pt w hWin l (.cons a ρ)
        | inr b => exact exprCalls_opX_le_rkPureOpW ℓ Pt w hWin r (.cons b ρ)⟩
  | _, _, .findB _ l q, ρ | _, _, .anyB _ l q, ρ | _, _, .mapB _ l q, ρ =>
      ⟨exprCalls_opX_le_rkPureOpW ℓ Pt w hWin l ρ,
       fun x _ => exprCalls_opX_le_rkPureOpW ℓ Pt w hWin q (.cons x ρ)⟩
  | _, _, .foldrB _ l z f, ρ =>
      ⟨exprCalls_opX_le_rkPureOpW ℓ Pt w hWin l ρ,
       exprCalls_opX_le_rkPureOpW ℓ Pt w hWin z ρ,
       foldrAll_true _ (fun x acc => exprCalls_opX_le_rkPureOpW ℓ Pt w hWin f (.cons x (.cons acc ρ)))
         _ _⟩

private theorem sitesOK_true {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (A : AnsPred I) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) (ρ : Env Γ),
      SitesOK A (fun _ _ => True) cm ρ
  | _, _, .ret _, _ | _, _, .sample _ _, _ | _, _, .query _ _, _ => trivial
  | _, _, .bind c k, ρ => ⟨sitesOK_true A c ρ, fun x _ => sitesOK_true A k (.cons x ρ)⟩
  | _, _, .ite _ c d, ρ => ⟨trivial, fun _ => sitesOK_true A c ρ, fun _ => sitesOK_true A d ρ⟩
  | _, _, .caseOpt e n s, ρ =>
      ⟨trivial, by
        cases e.eval ρ with
        | none => exact sitesOK_true A n ρ
        | some v => exact sitesOK_true A s (.cons v ρ)⟩
  | _, _, .caseSum e l r, ρ =>
      ⟨trivial, by
        cases e.eval ρ with
        | inl a => exact sitesOK_true A l (.cons a ρ)
        | inr b => exact sitesOK_true A r (.cons b ρ)⟩
  | _, _, .iter _ _ body, ρ => ⟨trivial, fun _ _ a _ => sitesOK_true A body (.cons a ρ)⟩
  | _, _, .findM _ _ p, ρ | _, _, .anyM _ _ p, ρ | _, _, .mapM _ _ p, ρ =>
      ⟨trivial, fun x _ => sitesOK_true A p (.cons x ρ)⟩
  | _, _, .consumeFirstM _ _ p _, ρ => ⟨trivial, fun x _ => ⟨sitesOK_true A p (.cons x ρ), trivial⟩⟩
  | _, _, .foldM _ _ _ f, ρ => ⟨trivial, trivial, fun _ _ x _ acc _ => sitesOK_true A f (.cons x (.cons acc ρ))⟩

/-- **Unconditional `CompXB` + `exactX ≤ dynX (rkSiteD ...)`** for any `cm` on `compKindIface`
satisfying `QueriesIn e2eActiveTag cm` under `compKindAnsPred ... cap`. -/
theorem compXB_and_exactX_le_dynX_rkSiteD {S : Setup} {ℓ w cap : ℕ}
    {Pt : Type} [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt)
    (qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin)))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicPureOps ℓ Pt) (compKindIface S ℓ Pt MP w (hwPos hWin)) Γ t)
    (hU : QueriesIn e2eActiveTag cm) :
    let A := compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap
    let E := compFullEMFInst ℓ Pt w hWin
    let EC := concreteExtCodeC (compKindSampCode S ℓ Pt MP w (hwPos hWin)) qc
    CompXB A E EC cm (exactX A E EC cm) ∧
      ∀ ρ : Env Γ, exactX A E EC cm ρ ≤ dynX A (rkSiteD S ℓ Pt MP w (hwPos hWin) qc) cm ρ := by
  intro A E EC
  have hFin := compKindAnsPred_active_finite (S := S) (cap := cap) hLaw MP (hwPos hWin)
  refine ⟨compXB_exactX_on A E EC hFin cm hU, fun ρ => ?_⟩
  rw [exactX_eq_activeAnsPred A E EC cm ρ hU,
      dynX_eq_activeAnsPred A (rkSiteD S ℓ Pt MP w (hwPos hWin) qc) cm ρ hU]
  refine exactX_le_dynX (activeAnsPred e2eActiveTag A) E EC
    (rkSiteD S ℓ Pt MP w (hwPos hWin) qc)
    (gsuppFiniteAll_activeAnsPred hFin)
    (fun _ _ => True)
    (fun e ρ' _ => exprCalls_opX_le_rkPureOpW ℓ Pt w hWin e ρ')
    (fun s' _ e ρ' _ => by
      change (compKindSampCode S ℓ Pt MP w (hwPos hWin)).XS s' (e.eval ρ') + 6 ≤ 6
      have h0 : (compKindSampCode S ℓ Pt MP w (hwPos hWin)).XS s' (e.eval ρ') = 0 := by
        unfold compKindSampCode
        exact Computational.Proofs.WordRAM.Compile.UnifSampRand.unifSampCodeR_XS
          (I := compKindIface S ℓ Pt MP w (hwPos hWin))
          (Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic.atomicBaseRand ℓ Pt w (hwPos hWin))
          rfl s' (e.eval ρ')
      rw [h0])
    (fun _ _ _ _ _ => le_rfl)
    cm ρ (sitesOK_true _ cm ρ)

end RkSiteDAndBlobEq

/-! ## §3. Sharp Per-Tag `XQ + 6` & `compKindAnsPred` Answer-Fitting Bounds -/

section SharpXQAndAns

/-- Sharp `XQ + 6` bound on `.keyInd` at `cap = 2 ^ 20`:
`XQ + 6 ≤ 97 * qlen + 10,500,000,000` across all `RAMWordWindow w`. -/
theorem xq_keyInd_20_le (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom (.inl (.inr (.inr .keyInd)))).denote) :
    let Bij := compKindBij S ℓ Pt MP w (hwPos hWin)
    let g0 : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag := .inl (.inr (.inr .keyInd))
    (compKindQueryCode S ℓ Pt MP w (hwPos hWin) (hwFour hWin) (2 ^ 20)).XQ g0 x + 6 ≤
      97 * (BitCodec.encode (Bij.toQ g0 x)).length + 10500000000 := by
  intro Bij g0
  have hw192 : w ≤ 192 := (ramWordWindow_ge64 hWin).2
  have ht := keyIndChalSer_time_le (ℓ := ℓ) (Pt := Pt) S w regQ_ge13 [true] x
  have hb : ((keyIndChalSer (ℓ := ℓ) (Pt := Pt) S w regQ_ge13 [true]).bits x).length =
      (BitCodec.encode (Bij.toQ g0 x)).length :=
    congrArg List.length (keyIndChalSer_bits (ℓ := ℓ) (Pt := Pt) S w regQ_ge13 [true] x)
  rw [hb] at ht
  have hk := keyIndRespLay_layK_le ℓ Pt
  have hmul : (layK (keyIndRespLay ℓ Pt) + 1) * (2 ^ 20 + 1) ≤ 10001 * (2 ^ 20 + 1) :=
    Nat.mul_le_mul_right _ (Nat.add_le_add_right hk 1)
  have h20 : (2 : ℕ) ^ 20 = 1048576 := by norm_num
  simp +zeta only [compKindQueryCode, NSerS.ofNSerI, g0]
  unfold ndesTD
  dsimp only [Bij, g0] at ht hmul ⊢
  rw [h20] at hmul ⊢
  omega

/-- Sharp `XQ + 6` bound on looped `25000`-step chain ops (`gCap = 1024`, `rExt = 2 ^ 17`,
`qlen ≤ 4096`, giving `XQ + 6 ≤ 12,000,000` so `25000 * 12M = 300B`, or with `layKB ≤ 500`:
`XQ + 6 ≤ 2,500,000` so `25000 * 2.5M = 62.5B ≪ 250B`!). -/
theorem xq_small_static_op_le (S : Setup) (ℓ w cap : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (o : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : (modelRawTbl ℓ Pt (keyIndSpec S) MP o).isSome = true)
    (hdynF : isDynAnsE2EOp o = false) (hpowF : isPow8E2EOp o = false)
    (hcap1024 : e2eOpGuardCap ℓ o ≤ 1024)
    (hraw17 : e2eOpRawExt ℓ o 0 ≤ 2 ^ 17)
    (hlay600 : layKB ((e2eIface ℓ Pt (keyIndSpec S) MP
      (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin))).cod (.inl (.inl ⟨o, ho⟩))) ≤ 600)
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom (.inl (.inl ⟨o, ho⟩))).denote)
    (hqlen : (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (.inl (.inl ⟨o, ho⟩)) x)).length ≤ 4096) :
    (compKindQueryCode S ℓ Pt MP w (hwPos hWin) (hwFour hWin) cap).XQ
      (.inl (.inl ⟨o, ho⟩)) x + 6 ≤ 2500000 := by
  have hw192 : w ≤ 192 := (ramWordWindow_ge64 hWin).2
  have h1 := compKindQueryCode_XQ_static_le S ℓ w cap Pt MP (hwPos hWin) (hwFour hWin)
    o ho hdynF hpowF x
  dsimp only at h1
  have hk := (layK_sLay_le ℓ Pt _
    (adm_noTbl _ (e2eOpCod_adm MP (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) o ho))).trans
    hlay600
  have h17 : (2 : ℕ) ^ 17 = 131072 := by norm_num
  have hmul := Nat.mul_le_mul (Nat.add_le_add_right hk 1) (Nat.add_le_add_right hcap1024 1)
  change (compKindQueryCode S ℓ Pt MP w (hwPos hWin) (hwFour hWin) cap).XQ (.inl (.inl ⟨o, ho⟩)) x ≤
    321 * (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ (.inl (.inl ⟨o, ho⟩)) x)).length +
      _ + _ + 10 * w + 5500 at h1
  rw [h17] at hraw17
  omega

/-- Every active query answer `y` satisfying `compKindAnsPred S ℓ Pt MP w hw cap g x y` (with
`ℓ < 10 ^ 6`, `cap ≤ 2 ^ 30`, and `RAMWordWindow w`) satisfies `ValFitsW w (aEnc ℓ Pt) _ y`. -/
theorem compKindAnsPred_valFitsW {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30)
    (g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag) (hg : e2eActiveTag g)
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote)
    (y : ((compKindIface S ℓ Pt MP w (hwPos hWin)).cod g).denote)
    (hA : compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap g x y) :
    ValFitsW w (aEnc ℓ Pt) ((compKindIface S ℓ Pt MP w (hwPos hWin)).cod g) y := by
  have hw64 : 64 ≤ w := (ramWordWindow_ge64 hWin).1
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  let Bij := compKindBij S ℓ Pt MP w (hwPos hWin)
  rcases g with (⟨o, ho⟩ | (s | ⟨⟩)) | _
  · have hnh : isNonHmacE2EOp o = true := hg
    dsimp only [compKindAnsPred] at hA
    have h := (shortAnsAt_kindWire_iff S ℓ Pt _ _ _).1 (hA hnh)
    have hlay : layEnc (aEnc ℓ Pt) (sLay ℓ Pt
          ((compKindIface S ℓ Pt MP w (hwPos hWin)).cod (.inl (.inl ⟨o, ho⟩)))
          (adm_noTbl _ (e2eOpCod_adm MP _ o ho))) y =
        kindWireAnsEnc S ℓ Pt (Bij.toQ (.inl (.inl ⟨o, ho⟩)) x)
          (Bij.ansFwd (.inl (.inl ⟨o, ho⟩)) x y) := by
      rcases o with (_ | oc) | ((⟨⟩ | ⟨⟩) | os | (osp | op))
      · exact Bool.noConfusion ho
      · cases oc
        · exact sessCodLay_layEnc (.curve .decEncCheck) y
        · exact sessCodLay_layEnc (.curve .checkRatchetKeyOnCurve) y
      · exact sessCodLay_layEnc .ptEnc y
      · exact sessCodLay_layEnc .ptDec y
      · exact sessCodLay_layEnc (.sym os) y
      · exact sessCodLay_layEnc (.spqr osp) y
      · exact pqxdhOp_layEnc ℓ Pt op x y
    have hcapLe := e2eOpGuardCap_le_18ell_23 ℓ o
    have hlen : (layEnc (aEnc ℓ Pt) (sLay ℓ Pt
        ((compKindIface S ℓ Pt MP w (hwPos hWin)).cod (.inl (.inl ⟨o, ho⟩)))
        (adm_noTbl _ (e2eOpCod_adm MP _ o ho))) y).length < 2 ^ w := by
      rw [hlay]
      have hlt64 : e2eOpGuardCap ℓ o < 2 ^ 64 := by omega
      exact lt_of_le_of_lt h (lt_of_lt_of_le hlt64 h2pow)
    exact valFitsW_of_layNoNatTag _ (e2eOpCod_noNatTag MP _ o ho) y hlen
  · nomatch s
  · dsimp only [compKindAnsPred] at hA
    have h := (shortAnsAt_kindWire_iff S ℓ Pt _ _ _).1 hA
    have hlen : (layEnc (aEnc ℓ Pt) (keyIndRespLay ℓ Pt) y).length < 2 ^ w := by
      have hEq : layEnc (aEnc ℓ Pt) (keyIndRespLay ℓ Pt) y = BitCodec.encode (keyIndRdec y) :=
        keyIndRespLay_layEnc ℓ Pt y
      rw [hEq]
      have hlt64 : cap < 2 ^ 64 := by omega
      exact lt_of_le_of_lt h (lt_of_lt_of_le hlt64 h2pow)
    exact keyIndRespLay_valFitsW ℓ w Pt y hlen
  · exact hg.elim

/-- Every active `MPrimG` answer `y` under `compKindAnsPred` satisfies
`Sat (aEnc ℓ Pt) codT (ofCapAndNat (e2eOpGuardCap ℓ o) 0 codT) y` (`|layEnc y| ≤ e2eOpGuardCap ℓ o`). -/
theorem compKindAnsPred_sat_op {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [Zero Pt] (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (o : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : (modelRawTbl ℓ Pt (keyIndSpec S) MP o).isSome = true)
    (hnh : isNonHmacE2EOp o = true)
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom (.inl (.inl ⟨o, ho⟩))).denote)
    (y : ((compKindIface S ℓ Pt MP w (hwPos hWin)).cod (.inl (.inl ⟨o, ho⟩))).denote)
    (hA : compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap (.inl (.inl ⟨o, ho⟩)) x y) :
    let codT := (compKindIface S ℓ Pt MP w (hwPos hWin)).cod (.inl (.inl ⟨o, ho⟩))
    (layEnc (aEnc ℓ Pt) (sLay ℓ Pt codT (adm_noTbl codT (e2eOpCod_adm MP _ o ho))) y).length ≤
      e2eOpGuardCap ℓ o ∧
    Sat (aEnc ℓ Pt) codT (ofCapAndNat (e2eOpGuardCap ℓ o) 0 codT) y := by
  intro codT
  let Bij := compKindBij S ℓ Pt MP w (hwPos hWin)
  dsimp only [compKindAnsPred] at hA
  have h := (shortAnsAt_kindWire_iff S ℓ Pt _ _ _).1 (hA hnh)
  have hlay : layEnc (aEnc ℓ Pt) (sLay ℓ Pt codT (adm_noTbl codT (e2eOpCod_adm MP _ o ho))) y =
      kindWireAnsEnc S ℓ Pt (Bij.toQ (.inl (.inl ⟨o, ho⟩)) x)
        (Bij.ansFwd (.inl (.inl ⟨o, ho⟩)) x y) := by
    rcases o with (_ | oc) | ((⟨⟩ | ⟨⟩) | os | (osp | op))
    · exact Bool.noConfusion ho
    · cases oc
      · exact sessCodLay_layEnc (.curve .decEncCheck) y
      · exact sessCodLay_layEnc (.curve .checkRatchetKeyOnCurve) y
    · exact sessCodLay_layEnc .ptEnc y
    · exact sessCodLay_layEnc .ptDec y
    · exact sessCodLay_layEnc (.sym os) y
    · exact sessCodLay_layEnc (.spqr osp) y
    · exact pqxdhOp_layEnc ℓ Pt op x y
  have hlen : (layEnc (aEnc ℓ Pt) (sLay ℓ Pt codT
      (adm_noTbl codT (e2eOpCod_adm MP _ o ho))) y).length ≤ e2eOpGuardCap ℓ o := by
    rw [hlay]; exact h
  have hlenPt : (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt codT
      (adm_noTbl codT (e2eOpCod_adm MP _ o ho))) y).length ≤ e2eOpGuardCap ℓ o := by
    rw [sLayPt_layEnc_eq_sLay]
    exact hlen
  have hnoNat : NatLeavesLt 1 codT y :=
    natLeavesLt_of_layNoNatTag 1 _ (e2eOpCod_noNatTag MP _ o ho) y
  exact ⟨hlen, sat_ofCapAndNat_of_layEnc codT (e2eOpCod_adm MP _ o ho) y hlenPt hnoNat⟩

end SharpXQAndAns

/-! ## §4. `KindOK` (`SessOK` + `compQFit`) Combinators & `lowerKindC` / `lowerKindE` Algebra -/

section KindOKAlgebra

variable {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}

private theorem env_liftRen {Γ Δ : List (Ty S₀)} {a : Ty S₀}
    {ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u} {ρ : Env Γ} {ρ' : Env Δ}
    (hξ : ∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) (x : a.denote) :
    ∀ ⦃u⦄ (v : Var (a :: Γ) u), (Env.cons x ρ').get (liftRen ξ v) = (Env.cons x ρ).get v
  | _, .zero => rfl
  | _, .succ v => hξ v

/-- Context-renaming invariance for `compQFit`. -/
theorem compQFit_renameM (A : AnsPred I) (Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t) {Δ : List (Ty S₀)}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (ρ : Env Γ) (ρ' : Env Δ),
      (∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) →
      (compQFit A Q_dom (c.renameM ξ) ρ' ↔ compQFit A Q_dom c ρ) := by
  intro Γ t c
  induction c with
  | ret _ | sample _ _ => intro _ _ _ _ _; exact Iff.rfl
  | query g e =>
      intro _ ξ ρ ρ' hξ
      simp only [Comp.renameM, compQFit, Expr.renameM_eval e hξ]
  | bind c k ihc ihk =>
      intro _ ξ ρ ρ' hξ
      simp only [Comp.renameM, compQFit, wireEval_renameM c ξ ρ ρ' hξ, ihc ξ ρ ρ' hξ]
      exact and_congr_right fun _ => forall₂_congr fun x _ =>
        ihk (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)
  | ite b c d ihc ihd =>
      intro _ ξ ρ ρ' hξ
      simp only [Comp.renameM, compQFit, Expr.renameM_eval b hξ]
      cases b.eval ρ <;> simp [ihc ξ ρ ρ' hξ, ihd ξ ρ ρ' hξ]
  | caseOpt e n s ihn ihs =>
      intro _ ξ ρ ρ' hξ
      simp only [Comp.renameM, compQFit, Expr.renameM_eval e hξ]
      cases e.eval ρ with
      | none => exact ihn ξ ρ ρ' hξ
      | some x => exact ihs (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)
  | caseSum e l r ihl ihr =>
      intro _ ξ ρ ρ' hξ
      simp only [Comp.renameM, compQFit, Expr.renameM_eval e hξ]
      cases e.eval ρ with
      | inl x => exact ihl (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)
      | inr y => exact ihr (liftRen ξ) (.cons y ρ) (.cons y ρ') (env_liftRen hξ y)
  | iter n e body ihb =>
      intro _ ξ ρ ρ' hξ
      have hbW : (fun a => wireEval (body.renameM (liftRen ξ)) (.cons a ρ')) =
          (fun a => wireEval body (.cons a ρ)) :=
        funext fun a => wireEval_renameM body (liftRen ξ) (.cons a ρ) (.cons a ρ') (env_liftRen hξ a)
      dsimp only [Comp.renameM, compQFit]
      rw [Expr.renameM_eval e hξ, hbW]
      exact forall₂_congr fun _ _ => forall₂_congr fun a _ =>
        ihb (liftRen ξ) (.cons a ρ) (.cons a ρ') (env_liftRen hξ a)
  | findM K l p ihp | anyM K l p ihp | mapM K l p ihp | consumeFirstM K l p _ ihp =>
      intro _ ξ ρ ρ' hξ
      simp only [Comp.renameM, compQFit, Expr.renameM_eval l hξ]
      exact forall₂_congr fun x _ =>
        ihp (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)
  | foldM K l z f ihf =>
      intro _ ξ ρ ρ' hξ
      have hfW : (fun x acc => wireEval (f.renameM (liftRen (liftRen ξ)))
            (.cons x (.cons acc ρ'))) =
          (fun x acc => wireEval f (.cons x (.cons acc ρ))) :=
        funext fun x => funext fun acc =>
          wireEval_renameM f (liftRen (liftRen ξ)) (.cons x (.cons acc ρ)) (.cons x (.cons acc ρ'))
            (env_liftRen (env_liftRen hξ acc) x)
      dsimp only [Comp.renameM, compQFit]
      rw [Expr.renameM_eval l hξ, Expr.renameM_eval z hξ, hfW]
      exact forall₂_congr fun _ _ => forall₂_congr fun x _ => forall₂_congr fun acc _ =>
        ihf (liftRen (liftRen ξ)) (.cons x (.cons acc ρ)) (.cons x (.cons acc ρ'))
          (env_liftRen (env_liftRen hξ acc) x)

/-- Unified 4-property semantic contract on `Comp O I Γ t`:
`SessOK` (`compFitsW`, guarded-support postcondition `Q`, and `dynX ≤ B`) together with
`compQFit A Q_dom cm ρ`. -/
structure KindOK (w : ℕ) (enc : (b : S₀.Base) → S₀.den b → List Bool)
    (A : AnsPred I) (Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (W : SiteD O I) {Γ : List (Ty S₀)} {t : Ty S₀}
    (P : Env Γ → Prop) (cm : Comp O I Γ t)
    (Q : Env Γ → t.denote → Prop) (B : ℕ) : Prop where
  sok : SessOK w enc A W P cm Q B
  qfit : ∀ ρ, P ρ → EnvFitsW w enc ρ → compQFit A Q_dom cm ρ

theorem KindOK.conseq {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {A : AnsPred I} {Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop} {W : SiteD O I}
    {Γ : List (Ty S₀)} {t : Ty S₀}
    {P P' : Env Γ → Prop} {cm : Comp O I Γ t} {Q Q' : Env Γ → t.denote → Prop} {B B' : ℕ}
    (h : KindOK w enc A Q_dom W P cm Q B)
    (hP : ∀ ρ, P' ρ → P ρ) (hQ : ∀ ρ y, P' ρ → Q ρ y → Q' ρ y) (hB : B ≤ B') :
    KindOK w enc A Q_dom W P' cm Q' B' where
  sok := h.sok.conseq hP hQ hB
  qfit ρ hp hρ := h.qfit ρ (hP ρ hp) hρ

theorem KindOK.ret {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    (A : AnsPred I) (Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop) (W : SiteD O I)
    {Γ : List (Ty S₀)} {t : Ty S₀}
    {P : Env Γ → Prop} {e : Expr O Γ t} {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (hfits : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc e ρ)
    (hq : ∀ ρ, P ρ → EnvFitsW w enc ρ → Q ρ (e.eval ρ))
    (hdyn : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprWork W.f e ρ ≤ B) :
    KindOK w enc A Q_dom W P (.ret e) Q B where
  sok := SessOK.ret A W hfits hq hdyn
  qfit _ _ _ := trivial

theorem KindOK.bind {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {A : AnsPred I} {Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop} {W : SiteD O I}
    {Γ : List (Ty S₀)} {a b : Ty S₀}
    {P : Env Γ → Prop} {c : Comp O I Γ a} {k : Comp O I (a :: Γ) b}
    {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop} {Bc Bk : ℕ}
    (hc : KindOK w enc A Q_dom W P c Qa Bc)
    (hk : KindOK w enc A Q_dom W (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) k
      (fun ρ' y => Qb (envTl ρ') y) Bk) :
    KindOK w enc A Q_dom W P (.bind c k) Qb (Bc + Bk) where
  sok := hc.sok.bind hk.sok
  qfit ρ hp hρ := ⟨hc.qfit ρ hp hρ, fun x hx =>
    hk.qfit (.cons x ρ) ⟨hp, hc.sok.post ρ hp hρ x hx⟩ ⟨hc.sok.valFitsW hp hρ hx, hρ⟩⟩

theorem KindOK.ite {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {A : AnsPred I} {Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop} {W : SiteD O I}
    {Γ : List (Ty S₀)} {t : Ty S₀}
    {P : Env Γ → Prop} {b : Expr O Γ .bool} {c d : Comp O I Γ t}
    {Q : Env Γ → t.denote → Prop} {Bb Bbody : ℕ}
    (hb : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc b ρ ∧ exprWork W.f b ρ ≤ Bb)
    (hc : KindOK w enc A Q_dom W (fun ρ => P ρ ∧ b.eval ρ = true) c Q Bbody)
    (hd : KindOK w enc A Q_dom W (fun ρ => P ρ ∧ b.eval ρ = false) d Q Bbody) :
    KindOK w enc A Q_dom W P (.ite b c d) Q (Bb + Bbody) where
  sok := hc.sok.ite hb hd.sok
  qfit ρ hp hρ := by
    dsimp only [compQFit]
    cases hx : b.eval ρ
    · exact hd.qfit ρ ⟨hp, hx⟩ hρ
    · exact hc.qfit ρ ⟨hp, hx⟩ hρ

theorem KindOK.caseOpt {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {A : AnsPred I} {Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop} {W : SiteD O I}
    {Γ : List (Ty S₀)} {a t : Ty S₀}
    {P : Env Γ → Prop} {e : Expr O Γ (.opt a)} {n : Comp O I Γ t} {s : Comp O I (a :: Γ) t}
    {Qa : Env Γ → a.denote → Prop} {Q : Env Γ → t.denote → Prop} {Be Bbody : ℕ}
    (he : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc e ρ ∧ exprWork W.f e ρ ≤ Be ∧
      ∀ x, e.eval ρ = some x → Qa ρ x)
    (hn : KindOK w enc A Q_dom W (fun ρ => P ρ ∧ e.eval ρ = none) n Q Bbody)
    (hs : KindOK w enc A Q_dom W (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) s
      (fun ρ' y => Q (envTl ρ') y) Bbody) :
    KindOK w enc A Q_dom W P (.caseOpt e n s) Q (Be + Bbody) where
  sok := SessOK.caseOpt he hn.sok hs.sok
  qfit ρ hp hρ := by
    obtain ⟨hef, _, hex⟩ := he ρ hp hρ
    have hev := exprFitsW_val w enc e ρ hρ hef
    dsimp only [compQFit]
    cases hx : e.eval ρ with
    | none => exact hn.qfit ρ ⟨hp, hx⟩ hρ
    | some x => rw [hx] at hev; exact hs.qfit (.cons x ρ) ⟨hp, hex x hx⟩ ⟨hev, hρ⟩

theorem KindOK.caseSum {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {A : AnsPred I} {Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop} {W : SiteD O I}
    {Γ : List (Ty S₀)} {a b t : Ty S₀}
    {P : Env Γ → Prop} {e : Expr O Γ (.sum a b)}
    {l : Comp O I (a :: Γ) t} {r : Comp O I (b :: Γ) t}
    {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop}
    {Q : Env Γ → t.denote → Prop} {Be Bbody : ℕ}
    (he : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc e ρ ∧ exprWork W.f e ρ ≤ Be ∧
      (∀ x, e.eval ρ = .inl x → Qa ρ x) ∧ (∀ y, e.eval ρ = .inr y → Qb ρ y))
    (hl : KindOK w enc A Q_dom W (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) l
      (fun ρ' z => Q (envTl ρ') z) Bbody)
    (hr : KindOK w enc A Q_dom W (fun ρ' => P (envTl ρ') ∧ Qb (envTl ρ') (envHd ρ')) r
      (fun ρ' z => Q (envTl ρ') z) Bbody) :
    KindOK w enc A Q_dom W P (.caseSum e l r) Q (Be + Bbody) where
  sok := SessOK.caseSum he hl.sok hr.sok
  qfit ρ hp hρ := by
    obtain ⟨hef, _, hxa, hxb⟩ := he ρ hp hρ
    have hev := exprFitsW_val w enc e ρ hρ hef
    dsimp only [compQFit]
    cases hx : e.eval ρ with
    | inl x => rw [hx] at hev; exact hl.qfit (.cons x ρ) ⟨hp, hxa x hx⟩ ⟨hev, hρ⟩
    | inr y => rw [hx] at hev; exact hr.qfit (.cons y ρ) ⟨hp, hxb y hx⟩ ⟨hev, hρ⟩

theorem KindOK.sample {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    (A : AnsPred I) (Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop) (W : SiteD O I)
    {Γ : List (Ty S₀)} {P : Env Γ → Prop}
    (s : I.smp.Samp) (e : Expr O Γ (I.smp.sDom s))
    {Q : Env Γ → (I.smp.sTy s).denote → Prop} {Be Bs : ℕ}
    (he : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc e ρ ∧ exprWork W.f e ρ ≤ Be ∧
      W.s s (e.eval ρ) ≤ Bs)
    (hsmp : ∀ ρ, P ρ → EnvFitsW w enc ρ →
      ∀ y ∈ support (I.smp.samp s (e.eval ρ)), ValFitsW w enc (I.smp.sTy s) y ∧ Q ρ y) :
    KindOK w enc A Q_dom W P (.sample s e) Q (Be + Bs) where
  sok := SessOK.sample s e he hsmp
  qfit _ _ _ := trivial

theorem KindOK.query {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    (A : AnsPred I) (Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop) (W : SiteD O I)
    {Γ : List (Ty S₀)} {P : Env Γ → Prop}
    (g : I.Tag) (e : Expr O Γ (I.dom g))
    {Q : Env Γ → (I.cod g).denote → Prop} {Be Bq : ℕ}
    (he : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc e ρ ∧ exprWork W.f e ρ ≤ Be ∧
      W.q g (e.eval ρ) ≤ Bq ∧ Q_dom g (e.eval ρ))
    (hq : ∀ ρ, P ρ → EnvFitsW w enc ρ → ∀ y, A g (e.eval ρ) y →
      ValFitsW w enc (I.cod g) y ∧ Q ρ y) :
    KindOK w enc A Q_dom W P (.query g e) Q (Be + Bq) where
  sok := SessOK.query g e (fun ρ hp hρ => ⟨(he ρ hp hρ).1, (he ρ hp hρ).2.1, (he ρ hp hρ).2.2.1⟩) hq
  qfit ρ hp hρ := (he ρ hp hρ).2.2.2

theorem KindOK.renameM {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {A : AnsPred I} {Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop} {W : SiteD O I}
    {Γ Δ : List (Ty S₀)} {t : Ty S₀}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    {P : Env Γ → Prop} {P' : Env Δ → Prop} {cm : Comp O I Γ t}
    {Q : Env Γ → t.denote → Prop} {Q' : Env Δ → t.denote → Prop} {B : ℕ}
    (h : KindOK w enc A Q_dom W P cm Q B)
    (hpull : ∀ ρ', P' ρ' → EnvFitsW w enc ρ' →
      ∃ ρ, P ρ ∧ EnvFitsW w enc ρ ∧
        (∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) ∧
        (∀ y, Q ρ y → Q' ρ' y)) :
    KindOK w enc A Q_dom W P' (cm.renameM ξ) Q' B where
  sok := h.sok.renameM ξ hpull
  qfit ρ' hp' hρ' := by
    obtain ⟨ρ, hp, hρ, hξ, _⟩ := hpull ρ' hp' hρ'
    exact (compQFit_renameM A Q_dom cm ξ ρ ρ' hξ).mpr (h.qfit ρ hp hρ)

theorem KindOK.iter {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {A : AnsPred I} {Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop} {W : SiteD O I}
    {Γ : List (Ty S₀)} {t : Ty S₀}
    {P : Env Γ → Prop} (n : ℕ) (e : Expr O Γ t) (body : Comp O I (t :: Γ) t)
    (Inv : Env Γ → ℕ → t.denote → Prop) {Be Bb : ℕ}
    (hn : Fits w n)
    (he : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc e ρ ∧ exprWork W.f e ρ ≤ Be ∧
      Inv ρ 0 (e.eval ρ))
    (hb : ∀ j < n, KindOK w enc A Q_dom W
      (fun ρ' => P (envTl ρ') ∧ Inv (envTl ρ') j (envHd ρ'))
      body (fun ρ' y => Inv (envTl ρ') (j + 1) y) Bb) :
    KindOK w enc A Q_dom W P (.iter n e body) (fun ρ y => Inv ρ n y) (Be + n * Bb) where
  sok := SessOK.iter n e body Inv hn he (fun j hj => (hb j hj).sok)
  qfit ρ hp hρ j hj a ha := by
    have hinv : ∀ k ≤ n, ∀ b ∈ gsupp I A (iterM (fun x => wireEval body (.cons x ρ)) k (e.eval ρ)),
        ValFitsW w enc t b ∧ Inv ρ k b := by
      intro k
      induction k with
      | zero =>
          intro _ b hb'
          cases mem_gsupp_pure hb'
          exact ⟨exprFitsW_val w enc e ρ hρ (he ρ hp hρ).1, (he ρ hp hρ).2.2⟩
      | succ k ih =>
          intro hk b hb'
          rw [iterM_succ_right] at hb'
          obtain ⟨a0, ha0, ha1⟩ := mem_gsupp_bind hb'
          obtain ⟨hva0, hia0⟩ := ih (Nat.le_of_succ_le hk) a0 ha0
          have hbk := (hb k (Nat.lt_of_succ_le hk)).sok
          exact ⟨hbk.valFitsW (ρ := .cons a0 ρ) ⟨hp, hia0⟩ ⟨hva0, hρ⟩ ha1,
            hbk.post (.cons a0 ρ) ⟨hp, hia0⟩ ⟨hva0, hρ⟩ b ha1⟩
    obtain ⟨hva, hia⟩ := hinv j (Nat.le_of_lt hj) a ha
    exact (hb j hj).qfit (.cons a ρ) ⟨hp, hia⟩ ⟨hva, hρ⟩

theorem KindOK.findM {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {A : AnsPred I} {Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop} {W : SiteD O I}
    {Γ : List (Ty S₀)} {a : Ty S₀}
    {P : Env Γ → Prop} (K M : ℕ) (l : Expr O Γ (.list a)) (p : Comp O I (a :: Γ) .bool)
    {ElemOK : Env Γ → a.denote → Prop} {Bl Bp : ℕ}
    (hK : Fits w K)
    (hl : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc l ρ ∧ exprWork W.f l ρ ≤ Bl ∧
      ((l.eval ρ).take K).length ≤ M ∧ ∀ x ∈ (l.eval ρ).take K, ElemOK ρ x)
    (hp : KindOK w enc A Q_dom W (fun ρ' => P (envTl ρ') ∧ ElemOK (envTl ρ') (envHd ρ')) p
      (fun _ _ => True) Bp) :
    KindOK w enc A Q_dom W P (.findM K l p)
      (fun ρ y => ∀ x, y = some x → ElemOK ρ x) (Bl + M * Bp) where
  sok := SessOK.findM K M l p hK hl hp.sok
  qfit ρ hPρ hρ x hx := by
    obtain ⟨hlf, _, _, hel⟩ := hl ρ hPρ hρ
    have hlv := exprFitsW_val w enc l ρ hρ hlf
    exact hp.qfit (.cons x ρ) ⟨hPρ, hel x hx⟩ ⟨hlv.2 x (List.mem_of_mem_take hx), hρ⟩

theorem KindOK.anyM {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {A : AnsPred I} {Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop} {W : SiteD O I}
    {Γ : List (Ty S₀)} {a : Ty S₀}
    {P : Env Γ → Prop} (K M : ℕ) (l : Expr O Γ (.list a)) (p : Comp O I (a :: Γ) .bool)
    {ElemOK : Env Γ → a.denote → Prop} {Bl Bp : ℕ}
    (hK : Fits w K)
    (hl : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc l ρ ∧ exprWork W.f l ρ ≤ Bl ∧
      ((l.eval ρ).take K).length ≤ M ∧ ∀ x ∈ (l.eval ρ).take K, ElemOK ρ x)
    (hp : KindOK w enc A Q_dom W (fun ρ' => P (envTl ρ') ∧ ElemOK (envTl ρ') (envHd ρ')) p
      (fun _ _ => True) Bp) :
    KindOK w enc A Q_dom W P (.anyM K l p) (fun _ _ => True) (Bl + M * Bp) where
  sok := SessOK.anyM K M l p hK hl hp.sok
  qfit ρ hPρ hρ x hx := by
    obtain ⟨hlf, _, _, hel⟩ := hl ρ hPρ hρ
    have hlv := exprFitsW_val w enc l ρ hρ hlf
    exact hp.qfit (.cons x ρ) ⟨hPρ, hel x hx⟩ ⟨hlv.2 x (List.mem_of_mem_take hx), hρ⟩

private theorem gsupp_mapML {α β : Type} (A : AnsPred I)
    (f : α → OracleComp (unifSpec + wireSpec I) β) (P_out : β → Prop) :
    ∀ (xs : List α), (∀ x ∈ xs, ∀ y ∈ gsupp I A (f x), P_out y) →
      ∀ ys ∈ gsupp I A (mapML f xs), ys.length = xs.length ∧ ∀ y ∈ ys, P_out y
  | [], _ => fun ys hys => by
      cases mem_gsupp_pure hys
      exact ⟨rfl, fun _ h => nomatch h⟩
  | x :: xs, hxs => fun ys hys => by
      obtain ⟨y, hy, hrest⟩ := mem_gsupp_bind hys
      obtain ⟨ys', hys', hret⟩ := mem_gsupp_bind hrest
      cases mem_gsupp_pure hret
      obtain ⟨hlen, hall⟩ := gsupp_mapML A f P_out xs
        (fun z hz => hxs z (List.mem_cons_of_mem x hz)) ys' hys'
      refine ⟨by simp [hlen], fun u hu => ?_⟩
      rcases List.mem_cons.1 hu with heq | hu'
      · subst heq; exact hxs x (by simp) u hy
      · exact hall u hu'

theorem KindOK.mapM {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {A : AnsPred I} {Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop} {W : SiteD O I}
    {Γ : List (Ty S₀)} {a b : Ty S₀}
    {P : Env Γ → Prop} (K L_cap : ℕ) (l : Expr O Γ (.list a)) (f : Comp O I (a :: Γ) b)
    {El : Env Γ → a.denote → Prop} {Eb : Env Γ → b.denote → Prop} {Bl Bf : ℕ}
    (hK : Fits w K)
    (hl : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc l ρ ∧ exprWork W.f l ρ ≤ Bl ∧
      ((l.eval ρ).take K).length ≤ L_cap ∧ ∀ x ∈ (l.eval ρ).take K, El ρ x)
    (hf : KindOK w enc A Q_dom W (fun ρ' => P (envTl ρ') ∧ El (envTl ρ') (envHd ρ')) f
      (fun ρ' y => Eb (envTl ρ') y) Bf) :
    KindOK w enc A Q_dom W P (.mapM K l f)
      (fun ρ ys => ys.length ≤ L_cap ∧ ∀ y ∈ ys, Eb ρ y) (Bl + L_cap * Bf) where
  sok := {
    fits := fun ρ hPρ hρ => by
      obtain ⟨hlf, _, _, hel⟩ := hl ρ hPρ hρ
      have hlv := exprFitsW_val w enc l ρ hρ hlf
      exact ⟨hK, hlf, fun x hx =>
        hf.sok.fits (.cons x ρ) ⟨hPρ, hel x hx⟩ ⟨hlv.2 x (List.mem_of_mem_take hx), hρ⟩⟩
    post := fun ρ hPρ hρ ys hys => by
      obtain ⟨hlf, _, hlen, hel⟩ := hl ρ hPρ hρ
      have hlv := exprFitsW_val w enc l ρ hρ hlf
      obtain ⟨hlEq, hall⟩ := gsupp_mapML A (fun x => wireEval f (.cons x ρ)) (Eb ρ)
        ((l.eval ρ).take K)
        (fun x hx => hf.sok.post (.cons x ρ) ⟨hPρ, hel x hx⟩
          ⟨hlv.2 x (List.mem_of_mem_take hx), hρ⟩)
        ys hys
      exact ⟨hlEq.le.trans hlen, hall⟩
    dyn := fun ρ hPρ hρ => by
      obtain ⟨hlf, hlw, hlen, hel⟩ := hl ρ hPρ hρ
      have hlv := exprFitsW_val w enc l ρ hρ hlf
      dsimp only [dynX]
      have hloop : Computational.Proofs.WordRAM.Compile.ExprCompile.loopX K (l.eval ρ)
          (fun x => dynX A W f (.cons x ρ)) ≤ ((l.eval ρ).take K).length * Bf := by
        have h1 := loopX_mono K (l.eval ρ) (fun x => dynX A W f (.cons x ρ)) (fun _ => Bf)
          (fun x hx => hf.sok.dyn (.cons x ρ) ⟨hPρ, hel x hx⟩
            ⟨hlv.2 x (List.mem_of_mem_take hx), hρ⟩)
        unfold Computational.Proofs.WordRAM.Compile.ExprCompile.loopX at h1 ⊢
        have h2 : (((l.eval ρ).take K).map (fun _ => Bf)).sum =
            ((l.eval ρ).take K).length * Bf := by
          simp only [List.map_const', List.sum_replicate, smul_eq_mul]
        exact h1.trans h2.le
      exact Nat.add_le_add hlw (hloop.trans (Nat.mul_le_mul_right Bf hlen))
  }
  qfit ρ hPρ hρ x hx := by
    obtain ⟨hlf, _, _, hel⟩ := hl ρ hPρ hρ
    have hlv := exprFitsW_val w enc l ρ hρ hlf
    exact hf.qfit (.cons x ρ) ⟨hPρ, hel x hx⟩ ⟨hlv.2 x (List.mem_of_mem_take hx), hρ⟩

private theorem gsupp_consumeFirstML {α : Type} (A : AnsPred I)
    (p : α → OracleComp (unifSpec + wireSpec I) Bool) (mk : α → α)
    (P_el : α → Prop) (hmk : ∀ x, P_el x → P_el (mk x)) :
    ∀ (xs : List α), (∀ x ∈ xs, P_el x) →
      ∀ r ∈ gsupp I A (consumeFirstML p mk xs),
        r.2.length = xs.length ∧ (∀ y ∈ r.2, P_el y)
  | [], _ => fun r hr => by
      cases mem_gsupp_pure hr
      exact ⟨rfl, fun _ h => nomatch h⟩
  | x :: xs, hxs => fun r hr => by
      obtain ⟨b, _, hb⟩ := mem_gsupp_bind hr
      cases b with
      | false =>
          obtain ⟨r', hr', hret⟩ := mem_gsupp_bind hb
          cases mem_gsupp_pure hret
          obtain ⟨hlen, h2⟩ := gsupp_consumeFirstML A p mk P_el hmk xs
            (fun z hz => hxs z (List.mem_cons_of_mem x hz)) r' hr'
          refine ⟨by simp [hlen], fun y hy => ?_⟩
          rcases List.mem_cons.1 hy with heq | hy'
          · subst heq; exact hxs y (by simp)
          · exact h2 y hy'
      | true =>
          cases mem_gsupp_pure hb
          refine ⟨by simp, fun y hy => ?_⟩
          rcases List.mem_cons.1 hy with heq | hy'
          · subst heq; exact hmk x (hxs x (by simp))
          · exact hxs y (List.mem_cons_of_mem x hy')

theorem KindOK.consumeFirstM {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {A : AnsPred I} {Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop} {W : SiteD O I}
    {Γ : List (Ty S₀)} {a : Ty S₀}
    {P : Env Γ → Prop} (K L_cap : ℕ) (l : Expr O Γ (.list a))
    (p : Comp O I (a :: Γ) .bool) (mk : Expr O (a :: Γ) a)
    {El : Env Γ → a.denote → Prop} {Bl Bp Bmk : ℕ}
    (hK : Fits w K)
    (hl : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc l ρ ∧ exprWork W.f l ρ ≤ Bl ∧
      ((l.eval ρ).take K).length ≤ L_cap ∧ ∀ x ∈ (l.eval ρ).take K, El ρ x)
    (hp : KindOK w enc A Q_dom W (fun ρ' => P (envTl ρ') ∧ El (envTl ρ') (envHd ρ')) p
      (fun _ _ => True) Bp)
    (hmk : ∀ ρ x, P ρ → EnvFitsW w enc ρ → ValFitsW w enc a x → El ρ x →
      exprFitsW w enc mk (.cons x ρ) ∧ exprWork W.f mk (.cons x ρ) ≤ Bmk ∧
        El ρ (mk.eval (.cons x ρ))) :
    KindOK w enc A Q_dom W P (.consumeFirstM K l p mk)
      (fun ρ r => r.2.length ≤ L_cap ∧ (∀ y ∈ r.2, El ρ y))
      (Bl + L_cap * (Bp + Bmk)) where
  sok := {
    fits := fun ρ hPρ hρ => by
      obtain ⟨hlf, _, _, hel⟩ := hl ρ hPρ hρ
      have hlv := exprFitsW_val w enc l ρ hρ hlf
      exact ⟨hK, hlf, fun x hx =>
        let hvx := hlv.2 x (List.mem_of_mem_take hx)
        ⟨hp.sok.fits (.cons x ρ) ⟨hPρ, hel x hx⟩ ⟨hvx, hρ⟩,
         (hmk ρ x hPρ hρ hvx (hel x hx)).1⟩⟩
    post := fun ρ hPρ hρ r hr => by
      obtain ⟨hlf, _, hlen, hel⟩ := hl ρ hPρ hρ
      have hlv := exprFitsW_val w enc l ρ hρ hlf
      obtain ⟨hlEq, h2⟩ := gsupp_consumeFirstML A (fun x => wireEval p (.cons x ρ))
        (fun x => mk.eval (.cons x ρ)) (fun x => ValFitsW w enc a x ∧ El ρ x)
        (fun x ⟨hvx, hex⟩ =>
          let ⟨hmkf, _, hmke⟩ := hmk ρ x hPρ hρ hvx hex
          ⟨exprFitsW_val w enc mk (.cons x ρ) ⟨hvx, hρ⟩ hmkf, hmke⟩)
        ((l.eval ρ).take K)
        (fun x hx => ⟨hlv.2 x (List.mem_of_mem_take hx), hel x hx⟩)
        r hr
      exact ⟨hlEq.le.trans hlen, fun y hy => (h2 y hy).2⟩
    dyn := fun ρ hPρ hρ => by
      obtain ⟨hlf, hlw, hlen, hel⟩ := hl ρ hPρ hρ
      have hlv := exprFitsW_val w enc l ρ hρ hlf
      dsimp only [dynX]
      have hloop : Computational.Proofs.WordRAM.Compile.ExprCompile.loopX K (l.eval ρ)
          (fun x => dynX A W p (.cons x ρ) + exprWork W.f mk (.cons x ρ)) ≤
          ((l.eval ρ).take K).length * (Bp + Bmk) := by
        have h1 := loopX_mono K (l.eval ρ)
          (fun x => dynX A W p (.cons x ρ) + exprWork W.f mk (.cons x ρ))
          (fun _ => Bp + Bmk)
          (fun x hx => by
            have hvx := hlv.2 x (List.mem_of_mem_take hx)
            exact Nat.add_le_add
              (hp.sok.dyn (.cons x ρ) ⟨hPρ, hel x hx⟩ ⟨hvx, hρ⟩)
              (hmk ρ x hPρ hρ hvx (hel x hx)).2.1)
        unfold Computational.Proofs.WordRAM.Compile.ExprCompile.loopX at h1 ⊢
        have h2 : (((l.eval ρ).take K).map (fun _ => Bp + Bmk)).sum =
            ((l.eval ρ).take K).length * (Bp + Bmk) := by
          simp only [List.map_const', List.sum_replicate, smul_eq_mul]
        exact h1.trans h2.le
      exact Nat.add_le_add hlw (hloop.trans (Nat.mul_le_mul_right (Bp + Bmk) hlen))
  }
  qfit ρ hPρ hρ x hx := by
    obtain ⟨hlf, _, _, hel⟩ := hl ρ hPρ hρ
    have hlv := exprFitsW_val w enc l ρ hρ hlf
    exact hp.qfit (.cons x ρ) ⟨hPρ, hel x hx⟩ ⟨hlv.2 x (List.mem_of_mem_take hx), hρ⟩

theorem KindOK.foldM {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {A : AnsPred I} {Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop} {W : SiteD O I}
    {Γ : List (Ty S₀)} {a u : Ty S₀}
    {P : Env Γ → Prop} (K : ℕ) (l : Expr O Γ (.list a)) (z : Expr O Γ u)
    (f : Comp O I (a :: u :: Γ) u)
    (ElemOK : Env Γ → a.denote → Prop) (Inv : Env Γ → ℕ → u.denote → Prop)
    {Bl Bz Bf : ℕ}
    (hK : Fits w K)
    (hl : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc l ρ ∧ exprWork W.f l ρ ≤ Bl ∧
      ∀ x ∈ (l.eval ρ).take K, ElemOK ρ x)
    (hz : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc z ρ ∧ exprWork W.f z ρ ≤ Bz ∧
      Inv ρ 0 (z.eval ρ))
    (hf : ∀ j < K, KindOK w enc A Q_dom W
      (fun ρ'' => P (envTl (envTl ρ'')) ∧ ElemOK (envTl (envTl ρ'')) (envHd ρ'') ∧
        Inv (envTl (envTl ρ'')) j (envHd (envTl ρ'')))
      f (fun ρ'' y => Inv (envTl (envTl ρ'')) (j + 1) y) Bf) :
    KindOK w enc A Q_dom W P (.foldM K l z f)
      (fun ρ y => Inv ρ (min K (l.eval ρ).length) y) (Bl + Bz + K * Bf) where
  sok := SessOK.foldM K l z f ElemOK Inv hK hl hz (fun j hj => (hf j hj).sok)
  qfit ρ hP hρ j hjK x hx acc hacc := by
    obtain ⟨hlf, _, hle⟩ := hl ρ hP hρ
    have hlv := exprFitsW_val w enc l ρ hρ hlf
    obtain ⟨hjLen, rfl⟩ := List.getElem?_eq_some_iff.mp hx
    have hxMem : (l.eval ρ)[j] ∈ (l.eval ρ).take K := by
      rw [List.mem_take_iff_getElem]
      exact ⟨j, Nat.lt_min.mpr ⟨hjK, hjLen⟩, rfl⟩
    have hinv : ∀ k ≤ min K (l.eval ρ).length,
        ∀ b ∈ gsupp I A (foldML (fun x' acc' => wireEval f (.cons x' (.cons acc' ρ)))
          (z.eval ρ) ((l.eval ρ).take k)),
        ValFitsW w enc u b ∧ Inv ρ k b := by
      intro k hk
      induction k with
      | zero =>
          intro b hb
          simp only [List.take_zero, foldML] at hb
          cases mem_gsupp_pure hb
          exact ⟨exprFitsW_val w enc z ρ hρ (hz ρ hP hρ).1, (hz ρ hP hρ).2.2⟩
      | succ k ih =>
          intro b hb
          have hkLen : k < (l.eval ρ).length := Nat.lt_of_succ_le (hk.trans (Nat.min_le_right _ _))
          have hkK : k < K := Nat.lt_of_succ_le (hk.trans (Nat.min_le_left _ _))
          rw [List.take_succ_eq_append_getElem hkLen, foldML_append_single] at hb
          obtain ⟨acc0, hacc0, hacc1⟩ := mem_gsupp_bind hb
          obtain ⟨hvacc0, hiacc0⟩ := ih (Nat.le_of_succ_le hk) acc0 hacc0
          let x0 := (l.eval ρ)[k]
          have hx0 : x0 ∈ (l.eval ρ).take K := by
            rw [List.mem_take_iff_getElem]
            exact ⟨k, Nat.lt_min.mpr ⟨hkK, hkLen⟩, rfl⟩
          have hvx0 : ValFitsW w enc a x0 := hlv.2 x0 (List.mem_of_mem_take hx0)
          have hfk := (hf k hkK).sok
          have hP2 : P (envTl (envTl (.cons x0 (.cons acc0 ρ)))) ∧
              ElemOK (envTl (envTl (.cons x0 (.cons acc0 ρ)))) (envHd (.cons x0 (.cons acc0 ρ))) ∧
              Inv (envTl (envTl (.cons x0 (.cons acc0 ρ)))) k (envHd (envTl (.cons x0 (.cons acc0 ρ)))) :=
            ⟨hP, hle x0 hx0, hiacc0⟩
          have hρ2 : EnvFitsW w enc (.cons x0 (.cons acc0 ρ)) :=
            And.intro hvx0 (And.intro hvacc0 hρ)
          exact ⟨hfk.valFitsW (ρ := .cons x0 (.cons acc0 ρ)) hP2 hρ2 hacc1,
            hfk.post (.cons x0 (.cons acc0 ρ)) hP2 hρ2 b hacc1⟩
    obtain ⟨hvacc, hiacc⟩ := hinv j (Nat.le_min.mpr ⟨Nat.le_of_lt hjK, Nat.le_of_lt hjLen⟩) acc hacc
    have hPj : P (envTl (envTl (.cons (l.eval ρ)[j] (.cons acc ρ)))) ∧
        ElemOK (envTl (envTl (.cons (l.eval ρ)[j] (.cons acc ρ))))
          (envHd (.cons (l.eval ρ)[j] (.cons acc ρ))) ∧
        Inv (envTl (envTl (.cons (l.eval ρ)[j] (.cons acc ρ)))) j
          (envHd (envTl (.cons (l.eval ρ)[j] (.cons acc ρ)))) :=
      ⟨hP, hle _ hxMem, hiacc⟩
    have hρj : EnvFitsW w enc (.cons (l.eval ρ)[j] (.cons acc ρ)) :=
      And.intro (hlv.2 _ (List.mem_of_mem_take hxMem)) (And.intro hvacc hρ)
    exact (hf j hjK).qfit (.cons (l.eval ρ)[j] (.cons acc ρ)) hPj hρj

/-- Abstract query-domain shape obligation along `aComp` for `compQFit`. -/
@[expose] def qComp (w : ℕ) (H : OpHooks O) (G : IfHooks I)
    (qd : (g : I.Tag) → Shp (I.dom g) → Prop) :
    {Γ : List (Ty S₀)} → {t : Ty S₀} → AEnv Γ → Comp O I Γ t → Prop
  | _, _, _, .ret _ | _, _, _, .sample _ _ => True
  | _, _, ε, .query g e => qd g (aExpr w H ε e).1
  | _, _, ε, .bind c k =>
      qComp w H G qd ε c ∧ qComp w H G qd (.cons (aComp w H G ε c).1 ε) k
  | _, _, ε, .ite _ c d => qComp w H G qd ε c ∧ qComp w H G qd ε d
  | _, _, ε, .caseOpt (t := a) e n s =>
      qComp w H G qd ε n ∧ qComp w H G qd (.cons (show Shp a from (aExpr w H ε e).1) ε) s
  | _, _, ε, .caseSum e l r =>
      let re := aExpr w H ε e
      qComp w H G qd (.cons re.1.1 ε) l ∧ qComp w H G qd (.cons re.1.2 ε) r
  | _, t, ε, .iter n e body =>
      let re := aExpr w H ε e
      let sh_top := loopShp t (fun s => aComp w H G (.cons s ε) body) re.1 n
      qComp w H G qd (.cons sh_top ε) body
  | _, _, ε, .findM _ l p | _, _, ε, .anyM _ l p | _, _, ε, .mapM _ l p
  | _, _, ε, .consumeFirstM _ l p _ =>
      qComp w H G qd (.cons (aExpr w H ε l).1.2 ε) p
  | _, u, ε, .foldM K l z f =>
      let rl := aExpr w H ε l
      let rz := aExpr w H ε z
      let sh_top := loopShp u (fun s => aComp w H G (.cons rl.1.2 (.cons s ε)) f) rz.1 (min K rl.1.1)
      qComp w H G qd (.cons rl.1.2 (.cons sh_top ε)) f

theorem qComp_sound (w : ℕ) (enc : (b : S₀.Base) → S₀.den b → List Bool) (A : AnsPred I)
    {Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop}
    (H : OpHooks O) (G : IfHooks I) (hH : H.Sound enc) (hS : G.SmpSound enc)
    (hA : G.AnsSound enc A)
    (qd : (g : I.Tag) → Shp (I.dom g) → Prop)
    (hqd : ∀ g sh x, Sat enc _ sh x → qd g sh → Q_dom g x) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t) (ε : AEnv Γ) (ρ : Env Γ),
      EnvSat enc ε ρ → (aComp w H G ε c).2 → wComp w H G ε c → qComp w H G qd ε c →
        compQFit A Q_dom c ρ := by
  intro Γ t c
  induction c with
  | ret _ | sample _ _ => intro _ _ _ _ _ _; trivial
  | query g e =>
      intro ε ρ hρ hok _ hq
      exact hqd g _ _ (aExpr_sound w enc H hH e ε ρ hρ hok.1).2 hq
  | bind c k ihc ihk =>
      intro ε ρ hρ hok hw hq
      refine ⟨ihc ε ρ hρ hok.1 hw.1 hq.1, fun x hx => ?_⟩
      have hsx := (aComp_sound w enc A H G hH hS hA c ε ρ hρ hok.1).2 x hx
      exact ihk (.cons _ ε) (.cons x ρ) (envSat_cons enc hsx hρ) hok.2.2 hw.2 hq.2
  | ite b c d ihc ihd =>
      intro ε ρ hρ hok hw hq
      dsimp only [compQFit]
      cases b.eval ρ <;>
        [exact ihd ε ρ hρ hok.2.2 hw.2.2 hq.2; exact ihc ε ρ hρ hok.2.1 hw.2.1 hq.1]
  | caseOpt e n s ihn ihs =>
      intro ε ρ hρ hok hw hq
      have se := (aExpr_sound w enc H hH e ε ρ hρ hok.1).2
      dsimp only [compQFit]
      cases hx : e.eval ρ with
      | none => exact ihn ε ρ hρ hok.2.1 hw.2.1 hq.1
      | some v =>
          rw [hx] at se
          exact ihs (.cons _ ε) (.cons v ρ) (envSat_cons enc se hρ) hok.2.2 hw.2.2 hq.2
  | caseSum e l r ihl ihr =>
      intro ε ρ hρ hok hw hq
      have se := (aExpr_sound w enc H hH e ε ρ hρ hok.1).2
      dsimp only [compQFit]
      cases hx : e.eval ρ with
      | inl v =>
          rw [hx] at se
          exact ihl (.cons _ ε) (.cons v ρ) (envSat_cons enc se hρ) hok.2.1 hw.2.1 hq.1
      | inr v =>
          rw [hx] at se
          exact ihr (.cons _ ε) (.cons v ρ) (envSat_cons enc se hρ) hok.2.2 hw.2.2 hq.2
  | iter n e body ihb =>
      intro ε ρ hρ hok hw hq j hj a ha
      have se := (aExpr_sound w enc H hH e ε ρ hρ hok.2.1).2
      obtain ⟨sh, _, h0, hb, hout, _, _⟩ :=
        Computational.Proofs.WordRAM.Compile.NatRange.loop_family _ _ _ _ _ hok.2.2
      have hstep : ∀ j < n, ∀ b, Sat enc _ (sh j) b →
          ∀ b' ∈ gsupp I A (wireEval body (.cons b ρ)), Sat enc _ (sh (j + 1)) b' :=
        fun k hk b hsb b' hb' =>
          sat_mono enc _ _ _ _ (hb k hk).2
            ((aComp_sound w enc A H G hH hS hA body _ _
              (envSat_cons enc hsb hρ) (hb k hk).1).2 b' hb')
      have hinv := gsupp_iterM_fits A
        (fun B b => B ≤ n → Sat enc _ (sh B) b) 1
        (fun x => wireEval body (.cons x ρ))
        (fun B b hb' b' hb'' hB => hstep B (by omega) b (hb' (by omega)) b' hb'')
        j 0 (e.eval ρ) (fun _ => sat_mono enc _ _ _ _ h0 se) a ha (by simpa using Nat.le_of_lt hj)
      have hinv' : Sat enc _ (sh j) a := by simpa using hinv
      have hsa := sat_mono enc _ _ _ _ (hout j (Nat.le_of_lt hj)) hinv'
      exact ihb (.cons _ ε) (.cons a ρ) (envSat_cons enc hsa hρ) hw.2.1 hw.2.2 hq
  | findM K l p ihp | anyM K l p ihp | mapM K l p ihp =>
      intro ε ρ hρ hok hw hq x hx
      have sl := (aExpr_sound w enc H hH l ε ρ hρ hok.2.1).2
      have hsx := sl.2 x (List.mem_of_mem_take hx)
      exact ihp (.cons _ ε) (.cons x ρ) (envSat_cons enc hsx hρ) hok.2.2 hw.2 hq
  | consumeFirstM K l p _ ihp =>
      intro ε ρ hρ hok hw hq x hx
      have sl := (aExpr_sound w enc H hH l ε ρ hρ hok.2.1).2
      have hsx := sl.2 x (List.mem_of_mem_take hx)
      exact ihp (.cons _ ε) (.cons x ρ) (envSat_cons enc hsx hρ) hok.2.2.1 hw.2.1 hq
  | foldM K l z f ihf =>
      intro ε ρ hρ hok hw hq j hjK x hx acc hacc
      have sl := (aExpr_sound w enc H hH l ε ρ hρ hok.2.1).2
      have sz := (aExpr_sound w enc H hH z ε ρ hρ hok.2.2.1).2
      obtain ⟨hjLen, rfl⟩ := List.getElem?_eq_some_iff.mp hx
      have hlenk : ((l.eval ρ).take j).length ≤ min K (aExpr w H ε l).1.1 := by
        rw [List.length_take]
        exact min_le_min (Nat.le_of_lt hjK) sl.1
      obtain ⟨sh, _, h0, hb, hout, _, _⟩ :=
        Computational.Proofs.WordRAM.Compile.NatRange.loop_family _ _ _ _ _ hok.2.2.2
      have hstep : ∀ k < min K (aExpr w H ε l).1.1, ∀ x', Sat enc _ (aExpr w H ε l).1.2 x' →
          ∀ b, Sat enc _ (sh k) b →
          ∀ y ∈ gsupp I A (wireEval f (.cons x' (.cons b ρ))), Sat enc _ (sh (k + 1)) y :=
        fun k hk x' hx' b hsb y hy =>
          sat_mono enc _ _ _ _ (hb k hk).2
            ((aComp_sound w enc A H G hH hS hA f _ _
              (envSat_cons enc hx' (envSat_cons enc hsb hρ)) (hb k hk).1).2 y hy)
      have hinv := gsupp_foldML_fits A
        (fun B b => B ≤ min K (aExpr w H ε l).1.1 → Sat enc _ (sh B) b)
        (fun x' => Sat enc _ (aExpr w H ε l).1.2 x') 1
        (fun x' acc' => wireEval f (.cons x' (.cons acc' ρ)))
        (fun B x' b hx' hb' b' hb'' hB => hstep B (by omega) x' hx' b (hb' (by omega)) b' hb'')
        ((l.eval ρ).take j) 0 (z.eval ρ)
        (fun u hu => sl.2 u (List.mem_of_mem_take hu))
        (fun _ => sat_mono enc _ _ _ _ h0 sz) acc hacc (by simpa using hlenk)
      have hinv' : Sat enc _ (sh ((l.eval ρ).take j).length) acc := by simpa using hinv
      have hsacc := sat_mono enc _ _ _ _ (hout _ hlenk) hinv'
      have hxMem : (l.eval ρ)[j] ∈ (l.eval ρ).take K := by
        rw [List.mem_take_iff_getElem]
        exact ⟨j, Nat.lt_min.mpr ⟨hjK, hjLen⟩, rfl⟩
      have hsx := sl.2 _ (List.mem_of_mem_take hxMem)
      exact ihf (.cons _ (.cons _ ε)) (.cons (l.eval ρ)[j] (.cons acc ρ))
        (envSat_cons enc hsx (envSat_cons enc hsacc hρ)) hw.2.2.1 hw.2.2.2 hq

/-- **Generic 1-shot `aComp` + `cWork` + `qComp` → `KindOK` bridge.** -/
theorem kindOK_of_aComp {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {A : AnsPred I} {Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop} {W : SiteD O I}
    (H : OpHooks O) (G : IfHooks I)
    (hH : H.Sound enc) (hS : G.SmpSound enc) (hA : G.AnsSound enc A)
    (cw : O.Op → ℕ)
    (ws : (s : I.smp.Samp) → Shp (I.smp.sDom s) → ℕ)
    (wq : (g : I.Tag) → Shp (I.dom g) → ℕ)
    (qd : (g : I.Tag) → Shp (I.dom g) → Prop)
    (hop : ∀ o s x, Sat enc _ s x → Fits w (opFitsK * w * (H.opIo o s + 1)) → W.f o x ≤ cw o)
    (hsmp : ∀ s sh x, Sat enc _ sh x → W.s s x ≤ ws s sh)
    (hqry : ∀ g sh x, Sat enc _ sh x → W.q g x ≤ wq g sh)
    (hqd : ∀ g sh x, Sat enc _ sh x → qd g sh → Q_dom g x)
    {Γ : List (Ty S₀)} {t : Ty S₀} {P : Env Γ → Prop} {c : Comp O I Γ t}
    {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (ε : AEnv Γ)
    (henv : ∀ ρ, P ρ → EnvFitsW w enc ρ → EnvSat enc ε ρ)
    (hok : (aComp w H G ε c).2)
    (hw : wComp w H G ε c)
    (hq : qComp w H G qd ε c)
    (hpost : ∀ ρ y, P ρ → EnvFitsW w enc ρ → Sat enc t (aComp w H G ε c).1 y → Q ρ y)
    (hwork : cWork w H G cw ws wq ε c ≤ B) :
    KindOK w enc A Q_dom W P c Q B where
  sok := sessOK_of_aComp H G hH hS hA cw ws wq hop hsmp hqry ε henv hok hw hpost hwork
  qfit ρ hp hρ := qComp_sound w enc A H G hH hS hA qd hqd c ε ρ (henv ρ hp hρ) hok hw hq

end KindOKAlgebra

/-! ## §5. `pureifyExpr` / `pureifyComp` & `lowerKindC` / `lowerKindE` Lowering Algebra -/

section LowerKindAlgebra

/-- Project a pure `atomicE2EOps` expression onto `atomicPureOps ℓ Pt`. -/
@[expose] def pureifyExpr {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicE2EOps ℓ P C K decT encT) Γ t) (h : ExprOps IsPureE2EOp e) :
    Expr (atomicPureOps ℓ Pt) Γ t :=
  exprUnInl (exprUnInl e (exprOps_isInl_of_pure e h).1)
    (exprOps_exprUnInl e (exprOps_isInl_of_pure e h).1 (exprOps_isInl_of_pure e h).2)

/-- Project a pure `atomicE2EOps` computation onto `atomicPureOps ℓ Pt`. -/
@[expose] def pureifyComp {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicE2EOps ℓ P C K decT encT) I Γ t) (h : CompOps IsPureE2EOp c) :
    Comp (atomicPureOps ℓ Pt) I Γ t :=
  compUnInl (compUnInl c (compOps_isInl_of_pure c h).1)
    (compOps_compUnInl c (compOps_isInl_of_pure c h).1 (compOps_isInl_of_pure c h).2)

@[simp] theorem pureifyExpr_eval {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicE2EOps ℓ P C K decT encT) Γ t) (h : ExprOps IsPureE2EOp e) (ρ : Env Γ) :
    (pureifyExpr e h).eval ρ = e.eval ρ := by
  simp [pureifyExpr]

theorem untabled_isPureE2EOp (ℓ : ℕ) (Pt : Type) {ιW : Type} (W : OracleSpec ιW)
    (MP : ModelPrimArgs ℓ Pt)
    (o : (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : modelRawTbl ℓ Pt W MP o = none) :
    IsPureE2EOp o := by
  rcases o with (_ | (_ | _)) | ((⟨⟩ | ⟨⟩) | _ | (_ | _))
  · trivial
  all_goals cases ho

theorem compOps_isPure_liftE_kind (S : Setup) (ℓ : ℕ) {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t) :
    CompOps IsPureE2EOp
      (Comp.inlR
        (withOpQ (e2eKeyIndTargetIfaceR S ℓ Pt w hw) (modelE ℓ Pt (keyIndSpec S))
          (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl (e2eKeyIndTargetIfaceR S ℓ Pt w hw)))
        (e2eRest ℓ Pt (keyIndSpec S))
        (liftE (e2eKeyIndTargetIfaceR S ℓ Pt w hw) (modelE ℓ Pt (keyIndSpec S))
          (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl (e2eKeyIndTargetIfaceR S ℓ Pt w hw)) e)) :=
  (compOps_inlR _ _ _).2
    (compOps_liftC_of_untabled
      (I := e2eKeyIndTargetIfaceR S ℓ Pt w hw)
      (Emb := modelE ℓ Pt (keyIndSpec S))
      (stbl := noStbl (e2eKeyIndTargetIfaceR S ℓ Pt w hw))
      (tblPostOps_isPureE2EOp ℓ Pt (keyIndSpec S) MP)
      (untabled_isPureE2EOp ℓ Pt (keyIndSpec S) MP) (.ret e))

theorem compOps_isPure_liftC_kind (S : Setup) (ℓ : ℕ) {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) Γ t) :
    CompOps IsPureE2EOp
      (Comp.inlR
        (withOpQ (e2eKeyIndTargetIfaceR S ℓ Pt w hw) (modelE ℓ Pt (keyIndSpec S))
          (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl (e2eKeyIndTargetIfaceR S ℓ Pt w hw)))
        (e2eRest ℓ Pt (keyIndSpec S))
        (liftC (e2eKeyIndTargetIfaceR S ℓ Pt w hw) (modelE ℓ Pt (keyIndSpec S))
          (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl (e2eKeyIndTargetIfaceR S ℓ Pt w hw))
          (reSampC (atomicSampFn ℓ Pt w hw) c))) :=
  (compOps_inlR _ _ _).2
    (compOps_liftC_of_untabled
      (I := e2eKeyIndTargetIfaceR S ℓ Pt w hw)
      (Emb := modelE ℓ Pt (keyIndSpec S))
      (stbl := noStbl (e2eKeyIndTargetIfaceR S ℓ Pt w hw))
      (tblPostOps_isPureE2EOp ℓ Pt (keyIndSpec S) MP)
      (untabled_isPureE2EOp ℓ Pt (keyIndSpec S) MP)
      (reSampC (atomicSampFn ℓ Pt w hw) c))

/-- Lower any `atomicE2EOps` computation over `e2eKeyIndTargetIface` to `atomicPureOps` over
`compKindIface` (`rfl`-matching `haltedPureKindRedSat.{init,handle,finish}`). -/
@[expose] def lowerKindC (S : Setup) (ℓ : ℕ) {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) Γ t) :
    Comp (atomicPureOps ℓ Pt) (compKindIface S ℓ Pt MP w hw) Γ t :=
  pureifyComp _ (compOps_isPure_liftC_kind S ℓ MP w hw c)

/-- Lower any `atomicE2EOps` expression to `Comp (atomicPureOps ℓ Pt) (compKindIface ...)`. -/
@[expose] def lowerKindE (S : Setup) (ℓ : ℕ) {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t) :
    Comp (atomicPureOps ℓ Pt) (compKindIface S ℓ Pt MP w hw) Γ t :=
  pureifyComp _ (compOps_isPure_liftE_kind S ℓ MP w hw e)

private theorem pureKindRedOf_phases_eq_lowerKindC {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    (R_orig : CostedReduction (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) (bhTargetGameSpec S ℓ (BitVec 512))
      (e2eTargetGameCodec S ℓ Pt) .unit .unit .bool .bool) :
    let Rk := withCodecSat w (pureKindRedOf S ℓ Pt MP w hw R_orig)
    Rk.init = lowerKindC S ℓ MP w hw R_orig.init ∧
    Rk.handle = lowerKindC S ℓ MP w hw R_orig.handle ∧
    Rk.finish = lowerKindC S ℓ MP w hw R_orig.finish :=
  ⟨rfl, rfl, rfl⟩

theorem haltedPureKindRedSat_phases_eq_lowerKindC {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart qDR qInst : ℕ) :
    let R_orig := (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
      b qStart qDR qInst).kindRed
    let Rk := haltedPureKindRedSat S ℓ MP qep w hWin b qStart qDR qInst
    Rk.init = lowerKindC S ℓ MP w (hwPos hWin) R_orig.init ∧
    Rk.handle = lowerKindC S ℓ MP w (hwPos hWin) R_orig.handle ∧
    Rk.finish = lowerKindC S ℓ MP w (hwPos hWin) R_orig.finish :=
  pureKindRedOf_phases_eq_lowerKindC S ℓ MP w (hwPos hWin) _

theorem lowerKindC_ret (S : Setup) (ℓ : ℕ) {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t) :
    lowerKindC S ℓ MP w hw (.ret e) = lowerKindE S ℓ MP w hw e := rfl

theorem lowerKindC_bind (S : Setup) (ℓ : ℕ) {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) Γ a)
    (k : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) (a :: Γ) b) :
    lowerKindC S ℓ MP w hw (.bind c k) =
      .bind (lowerKindC S ℓ MP w hw c) (lowerKindC S ℓ MP w hw k) := rfl

private theorem qFree_of_isPureE2EOp {ℓ : ℕ} {Pt : Type} {ιW : Type} (W : OracleSpec ιW)
    (MP : ModelPrimArgs ℓ Pt) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t),
      ExprOps IsPureE2EOp e → qFree (modelRawTbl ℓ Pt W MP) e = true := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => intro _; rfl
  | op o a iha =>
      intro h
      rcases o with (opPure | _) | _
      · dsimp only [qFree, modelRawTbl, e2eRawTbl]
        exact iha h.2
      all_goals exact nomatch h.1
  | mulK _ _ iha | divK _ _ iha | modK _ _ iha | not _ iha | fst _ iha | snd _ iha
  | inl _ iha | inr _ iha | some _ iha | len _ iha | tconst _ iha =>
      intro h; exact iha h
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb
  | and _ _ iha ihb | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb
  | appendL _ _ _ iha ihb | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb
  | tget _ _ iha ihb | letE _ _ iha ihb =>
      intro h; dsimp only [qFree]; rw [iha h.1, ihb h.2]; rfl
  | ite _ _ _ iha ihb ihc | caseOpt _ _ _ iha ihb ihc | caseSum _ _ _ iha ihb ihc
  | foldrB _ _ _ _ iha ihb ihc | tset _ _ _ iha ihb ihc =>
      intro h; dsimp only [qFree]; rw [iha h.1, ihb h.2.1, ihc h.2.2]; rfl

private theorem pureifyComp_eq_of_eq {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {c₁ c₂ : Comp (atomicE2EOps ℓ P C K decT encT) I Γ t}
    (hc : c₁ = c₂) (h₁ : CompOps IsPureE2EOp c₁) (h₂ : CompOps IsPureE2EOp c₂) :
    pureifyComp c₁ h₁ = pureifyComp c₂ h₂ := by
  subst hc; rfl

/-- Any pure `atomicE2EOps` expression `e` lowers directly to `.ret (pureifyExpr e h)`. -/
theorem lowerKindE_pure (S : Setup) (ℓ : ℕ) {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t)
    (h : ExprOps IsPureE2EOp e) :
    lowerKindE S ℓ MP w hw e = .ret (pureifyExpr e h) := by
  have hq := qFree_of_isPureE2EOp (keyIndSpec S) MP e h
  have hLift : liftE (e2eKeyIndTargetIfaceR S ℓ Pt w hw) (modelE ℓ Pt (keyIndSpec S))
      (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl (e2eKeyIndTargetIfaceR S ℓ Pt w hw)) e =
      .ret e :=
    liftE_of_qFree _ _ _ _ e hq
  exact pureifyComp_eq_of_eq
    (congrArg (Comp.inlR _ (e2eRest ℓ Pt (keyIndSpec S))) hLift) _ h

theorem lowerKindE_tabledOp (S : Setup) (ℓ : ℕ) {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (o : (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : (modelRawTbl ℓ Pt (keyIndSpec S) MP o).isSome = true)
    (a : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      ((atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).dom o))
    (hpost : ExprOps IsPureE2EOp (((modelRawTbl ℓ Pt (keyIndSpec S) MP o).get ho).postE Γ)) :
    lowerKindE S ℓ MP w hw (.op o a) =
      .bind (lowerKindE S ℓ MP w hw a)
        (.bind (.query (I := compKindIface S ℓ Pt MP w hw) (.inl (.inl ⟨o, ho⟩)) (.var .zero))
          (.ret (pureifyExpr (((modelRawTbl ℓ Pt (keyIndSpec S) MP o).get ho).postE Γ) hpost))) := by
  let J₀ := e2eKeyIndTargetIfaceR S ℓ Pt w hw
  let I' := withOpQ J₀ (modelE ℓ Pt (keyIndSpec S))
    (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl J₀)
  have heq : Comp.inlR I' (e2eRest ℓ Pt (keyIndSpec S))
      (liftE J₀ (modelE ℓ Pt (keyIndSpec S))
        (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl J₀) (.op o a)) =
    .bind (Comp.inlR I' (e2eRest ℓ Pt (keyIndSpec S))
        (liftE J₀ (modelE ℓ Pt (keyIndSpec S))
          (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl J₀) a))
      (.bind (.query (I := compKindIface S ℓ Pt MP w hw) (.inl (.inl ⟨o, ho⟩)) (.var .zero))
        (.ret (((modelRawTbl ℓ Pt (keyIndSpec S) MP o).get ho).postE Γ))) := by
    simp only [liftE, ho, ↓reduceDIte, Comp.inlR]
    rfl
  exact pureifyComp_eq_of_eq heq _
    ⟨compOps_isPure_liftE_kind S ℓ MP w hw a, trivial, hpost⟩

theorem lowerKindC_ite_pure (S : Setup) (ℓ : ℕ) {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (b : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ .bool)
    (c d : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) Γ t)
    (hb : ExprOps IsPureE2EOp b) :
    lowerKindC S ℓ MP w hw (.ite b c d) =
      .ite (pureifyExpr b hb) (lowerKindC S ℓ MP w hw c) (lowerKindC S ℓ MP w hw d) := by
  have hq := qFree_of_isPureE2EOp (keyIndSpec S) MP b hb
  let J₀ := e2eKeyIndTargetIfaceR S ℓ Pt w hw
  let I' := withOpQ J₀ (modelE ℓ Pt (keyIndSpec S))
    (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl J₀)
  have heq : Comp.inlR I' (e2eRest ℓ Pt (keyIndSpec S))
      (liftC J₀ (modelE ℓ Pt (keyIndSpec S))
        (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl J₀)
        (reSampC (atomicSampFn ℓ Pt w hw) (.ite b c d))) =
    .ite b
      (Comp.inlR I' (e2eRest ℓ Pt (keyIndSpec S))
        (liftC J₀ (modelE ℓ Pt (keyIndSpec S))
          (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl J₀)
          (reSampC (atomicSampFn ℓ Pt w hw) c)))
      (Comp.inlR I' (e2eRest ℓ Pt (keyIndSpec S))
        (liftC J₀ (modelE ℓ Pt (keyIndSpec S))
          (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl J₀)
          (reSampC (atomicSampFn ℓ Pt w hw) d))) := by
    dsimp only [reSampC, liftC]
    simp only [hq, ↓reduceIte, Comp.inlR]
  exact pureifyComp_eq_of_eq heq _
    ⟨hb, compOps_isPure_liftC_kind S ℓ MP w hw c, compOps_isPure_liftC_kind S ℓ MP w hw d⟩

theorem lowerKindC_caseOpt_pure (S : Setup) (ℓ : ℕ) {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.opt a))
    (n : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) Γ t)
    (s : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) (a :: Γ) t)
    (he : ExprOps IsPureE2EOp e) :
    lowerKindC S ℓ MP w hw (.caseOpt e n s) =
      .caseOpt (pureifyExpr e he) (lowerKindC S ℓ MP w hw n) (lowerKindC S ℓ MP w hw s) := by
  have hq := qFree_of_isPureE2EOp (keyIndSpec S) MP e he
  let J₀ := e2eKeyIndTargetIfaceR S ℓ Pt w hw
  let I' := withOpQ J₀ (modelE ℓ Pt (keyIndSpec S))
    (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl J₀)
  have heq : Comp.inlR I' (e2eRest ℓ Pt (keyIndSpec S))
      (liftC J₀ (modelE ℓ Pt (keyIndSpec S))
        (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl J₀)
        (reSampC (atomicSampFn ℓ Pt w hw) (.caseOpt e n s))) =
    .caseOpt e
      (Comp.inlR I' (e2eRest ℓ Pt (keyIndSpec S))
        (liftC J₀ (modelE ℓ Pt (keyIndSpec S))
          (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl J₀)
          (reSampC (atomicSampFn ℓ Pt w hw) n)))
      (Comp.inlR I' (e2eRest ℓ Pt (keyIndSpec S))
        (liftC J₀ (modelE ℓ Pt (keyIndSpec S))
          (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl J₀)
          (reSampC (atomicSampFn ℓ Pt w hw) s))) := by
    dsimp only [reSampC, liftC]
    simp only [hq, ↓reduceIte, Comp.inlR]
  exact pureifyComp_eq_of_eq heq _
    ⟨he, compOps_isPure_liftC_kind S ℓ MP w hw n, compOps_isPure_liftC_kind S ℓ MP w hw s⟩

theorem lowerKindC_caseSum_pure (S : Setup) (ℓ : ℕ) {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.sum a b))
    (l : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) (a :: Γ) t)
    (r : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) (b :: Γ) t)
    (he : ExprOps IsPureE2EOp e) :
    lowerKindC S ℓ MP w hw (.caseSum e l r) =
      .caseSum (pureifyExpr e he) (lowerKindC S ℓ MP w hw l) (lowerKindC S ℓ MP w hw r) := by
  have hq := qFree_of_isPureE2EOp (keyIndSpec S) MP e he
  let J₀ := e2eKeyIndTargetIfaceR S ℓ Pt w hw
  let I' := withOpQ J₀ (modelE ℓ Pt (keyIndSpec S))
    (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl J₀)
  have heq : Comp.inlR I' (e2eRest ℓ Pt (keyIndSpec S))
      (liftC J₀ (modelE ℓ Pt (keyIndSpec S))
        (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl J₀)
        (reSampC (atomicSampFn ℓ Pt w hw) (.caseSum e l r))) =
    .caseSum e
      (Comp.inlR I' (e2eRest ℓ Pt (keyIndSpec S))
        (liftC J₀ (modelE ℓ Pt (keyIndSpec S))
          (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl J₀)
          (reSampC (atomicSampFn ℓ Pt w hw) l)))
      (Comp.inlR I' (e2eRest ℓ Pt (keyIndSpec S))
        (liftC J₀ (modelE ℓ Pt (keyIndSpec S))
          (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl J₀)
          (reSampC (atomicSampFn ℓ Pt w hw) r))) := by
    dsimp only [reSampC, liftC]
    simp only [hq, ↓reduceIte, Comp.inlR]
  exact pureifyComp_eq_of_eq heq _
    ⟨he, compOps_isPure_liftC_kind S ℓ MP w hw l, compOps_isPure_liftC_kind S ℓ MP w hw r⟩

theorem lowerKindC_sample_pure (S : Setup) (ℓ : ℕ) {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (s : (e2eKeyIndTargetIface S ℓ Pt).smp.Samp)
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      ((e2eKeyIndTargetIface S ℓ Pt).smp.sDom s))
    (he : ExprOps IsPureE2EOp e) :
    lowerKindC S ℓ MP w hw (.sample s e) =
      .sample (I := compKindIface S ℓ Pt MP w hw) s (pureifyExpr e he) := by
  have hq := qFree_of_isPureE2EOp (keyIndSpec S) MP e he
  let J₀ := e2eKeyIndTargetIfaceR S ℓ Pt w hw
  let I' := withOpQ J₀ (modelE ℓ Pt (keyIndSpec S))
    (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl J₀)
  have heq : Comp.inlR I' (e2eRest ℓ Pt (keyIndSpec S))
      (liftC J₀ (modelE ℓ Pt (keyIndSpec S))
        (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl J₀)
        (reSampC (atomicSampFn ℓ Pt w hw) (.sample s e))) =
    .sample (I := compKindIface S ℓ Pt MP w hw) s e := by
    dsimp only [reSampC, reSampI, e2eKeyIndTargetIfaceR, liftC, noStbl, J₀, I']
    rw [hq]
    rfl
  exact pureifyComp_eq_of_eq heq _ he

theorem lowerKindC_query_pure (S : Setup) (ℓ : ℕ) {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (g : (e2eKeyIndTargetIface S ℓ Pt).Tag)
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      ((e2eKeyIndTargetIface S ℓ Pt).dom g))
    (he : ExprOps IsPureE2EOp e) :
    lowerKindC S ℓ MP w hw (.query g e) =
      .query (I := compKindIface S ℓ Pt MP w hw) (.inl (.inr (.inr g))) (pureifyExpr e he) := by
  have hq := qFree_of_isPureE2EOp (keyIndSpec S) MP e he
  let J₀ := e2eKeyIndTargetIfaceR S ℓ Pt w hw
  let I' := withOpQ J₀ (modelE ℓ Pt (keyIndSpec S))
    (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl J₀)
  have heq : Comp.inlR I' (e2eRest ℓ Pt (keyIndSpec S))
      (liftC J₀ (modelE ℓ Pt (keyIndSpec S))
        (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl J₀)
        (reSampC (atomicSampFn ℓ Pt w hw) (.query g e))) =
    .query (I := compKindIface S ℓ Pt MP w hw) (.inl (.inr (.inr g))) e := by
    dsimp only [reSampC, reSampI, e2eKeyIndTargetIfaceR, liftC, J₀, I']
    rw [hq]
    rfl
  exact pureifyComp_eq_of_eq heq _ he

theorem lowerKindC_iter_pure (S : Setup) (ℓ : ℕ) {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (n : ℕ) (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t)
    (body : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) (t :: Γ) t)
    (he : ExprOps IsPureE2EOp e) :
    lowerKindC S ℓ MP w hw (.iter n e body) =
      .iter n (pureifyExpr e he) (lowerKindC S ℓ MP w hw body) := by
  have hq := qFree_of_isPureE2EOp (keyIndSpec S) MP e he
  let J₀ := e2eKeyIndTargetIfaceR S ℓ Pt w hw
  let I' := withOpQ J₀ (modelE ℓ Pt (keyIndSpec S))
    (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl J₀)
  have heq : Comp.inlR I' (e2eRest ℓ Pt (keyIndSpec S))
      (liftC J₀ (modelE ℓ Pt (keyIndSpec S))
        (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl J₀)
        (reSampC (atomicSampFn ℓ Pt w hw) (.iter n e body))) =
    .iter n e
      (Comp.inlR I' (e2eRest ℓ Pt (keyIndSpec S))
        (liftC J₀ (modelE ℓ Pt (keyIndSpec S))
          (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl J₀)
          (reSampC (atomicSampFn ℓ Pt w hw) body))) := by
    dsimp only [reSampC, liftC]
    simp only [hq, ↓reduceIte, Comp.inlR]
  exact pureifyComp_eq_of_eq heq _ ⟨he, compOps_isPure_liftC_kind S ℓ MP w hw body⟩

theorem lowerKindC_findM_pure (S : Setup) (ℓ : ℕ) {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    (K : ℕ) (l : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.list a))
    (p : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) (a :: Γ) .bool)
    (hl : ExprOps IsPureE2EOp l) :
    lowerKindC S ℓ MP w hw (.findM K l p) =
      .findM K (pureifyExpr l hl) (lowerKindC S ℓ MP w hw p) := by
  have hq := qFree_of_isPureE2EOp (keyIndSpec S) MP l hl
  let J₀ := e2eKeyIndTargetIfaceR S ℓ Pt w hw
  let I' := withOpQ J₀ (modelE ℓ Pt (keyIndSpec S))
    (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl J₀)
  have heq : Comp.inlR I' (e2eRest ℓ Pt (keyIndSpec S))
      (liftC J₀ (modelE ℓ Pt (keyIndSpec S))
        (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl J₀)
        (reSampC (atomicSampFn ℓ Pt w hw) (.findM K l p))) =
    .findM K l
      (Comp.inlR I' (e2eRest ℓ Pt (keyIndSpec S))
        (liftC J₀ (modelE ℓ Pt (keyIndSpec S))
          (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl J₀)
          (reSampC (atomicSampFn ℓ Pt w hw) p))) := by
    dsimp only [reSampC, liftC]
    simp only [hq, ↓reduceIte, Comp.inlR]
  exact pureifyComp_eq_of_eq heq _ ⟨hl, compOps_isPure_liftC_kind S ℓ MP w hw p⟩

theorem lowerKindC_anyM_pure (S : Setup) (ℓ : ℕ) {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    (K : ℕ) (l : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.list a))
    (p : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) (a :: Γ) .bool)
    (hl : ExprOps IsPureE2EOp l) :
    lowerKindC S ℓ MP w hw (.anyM K l p) =
      .anyM K (pureifyExpr l hl) (lowerKindC S ℓ MP w hw p) := by
  have hq := qFree_of_isPureE2EOp (keyIndSpec S) MP l hl
  let J₀ := e2eKeyIndTargetIfaceR S ℓ Pt w hw
  let I' := withOpQ J₀ (modelE ℓ Pt (keyIndSpec S))
    (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl J₀)
  have heq : Comp.inlR I' (e2eRest ℓ Pt (keyIndSpec S))
      (liftC J₀ (modelE ℓ Pt (keyIndSpec S))
        (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl J₀)
        (reSampC (atomicSampFn ℓ Pt w hw) (.anyM K l p))) =
    .anyM K l
      (Comp.inlR I' (e2eRest ℓ Pt (keyIndSpec S))
        (liftC J₀ (modelE ℓ Pt (keyIndSpec S))
          (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl J₀)
          (reSampC (atomicSampFn ℓ Pt w hw) p))) := by
    dsimp only [reSampC, liftC]
    simp only [hq, ↓reduceIte, Comp.inlR]
  exact pureifyComp_eq_of_eq heq _ ⟨hl, compOps_isPure_liftC_kind S ℓ MP w hw p⟩

theorem lowerKindC_mapM_pure (S : Setup) (ℓ : ℕ) {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    (K : ℕ) (l : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.list a))
    (f : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) (a :: Γ) b)
    (hl : ExprOps IsPureE2EOp l) :
    lowerKindC S ℓ MP w hw (.mapM K l f) =
      .mapM K (pureifyExpr l hl) (lowerKindC S ℓ MP w hw f) := by
  have hq := qFree_of_isPureE2EOp (keyIndSpec S) MP l hl
  let J₀ := e2eKeyIndTargetIfaceR S ℓ Pt w hw
  let I' := withOpQ J₀ (modelE ℓ Pt (keyIndSpec S))
    (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl J₀)
  have heq : Comp.inlR I' (e2eRest ℓ Pt (keyIndSpec S))
      (liftC J₀ (modelE ℓ Pt (keyIndSpec S))
        (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl J₀)
        (reSampC (atomicSampFn ℓ Pt w hw) (.mapM K l f))) =
    .mapM K l
      (Comp.inlR I' (e2eRest ℓ Pt (keyIndSpec S))
        (liftC J₀ (modelE ℓ Pt (keyIndSpec S))
          (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl J₀)
          (reSampC (atomicSampFn ℓ Pt w hw) f))) := by
    dsimp only [reSampC, liftC]
    simp only [hq, ↓reduceIte, Comp.inlR]
  exact pureifyComp_eq_of_eq heq _ ⟨hl, compOps_isPure_liftC_kind S ℓ MP w hw f⟩

theorem lowerKindC_consumeFirstM_pure (S : Setup) (ℓ : ℕ) {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    (K : ℕ) (l : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.list a))
    (p : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) (a :: Γ) .bool)
    (mk : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (a :: Γ) a)
    (hl : ExprOps IsPureE2EOp l) (hmk : ExprOps IsPureE2EOp mk) :
    lowerKindC S ℓ MP w hw (.consumeFirstM K l p mk) =
      .consumeFirstM K (pureifyExpr l hl) (lowerKindC S ℓ MP w hw p) (pureifyExpr mk hmk) := by
  have hql := qFree_of_isPureE2EOp (keyIndSpec S) MP l hl
  have hqmk := qFree_of_isPureE2EOp (keyIndSpec S) MP mk hmk
  let J₀ := e2eKeyIndTargetIfaceR S ℓ Pt w hw
  let I' := withOpQ J₀ (modelE ℓ Pt (keyIndSpec S))
    (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl J₀)
  have heq : Comp.inlR I' (e2eRest ℓ Pt (keyIndSpec S))
      (liftC J₀ (modelE ℓ Pt (keyIndSpec S))
        (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl J₀)
        (reSampC (atomicSampFn ℓ Pt w hw) (.consumeFirstM K l p mk))) =
    .consumeFirstM K l
      (Comp.inlR I' (e2eRest ℓ Pt (keyIndSpec S))
        (liftC J₀ (modelE ℓ Pt (keyIndSpec S))
          (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl J₀)
          (reSampC (atomicSampFn ℓ Pt w hw) p)))
      mk := by
    dsimp only [reSampC, liftC]
    simp only [hql, hqmk, Bool.and_self, ↓reduceIte, Comp.inlR]
  exact pureifyComp_eq_of_eq heq _ ⟨hl, compOps_isPure_liftC_kind S ℓ MP w hw p, hmk⟩

theorem lowerKindC_foldM_pure (S : Setup) (ℓ : ℕ) {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a u : Ty (atomicSig ℓ Pt)}
    (K : ℕ) (l : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.list a))
    (z : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ u)
    (f : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) (a :: u :: Γ) u)
    (hl : ExprOps IsPureE2EOp l) (hz : ExprOps IsPureE2EOp z) :
    lowerKindC S ℓ MP w hw (.foldM K l z f) =
      .foldM K (pureifyExpr l hl) (pureifyExpr z hz) (lowerKindC S ℓ MP w hw f) := by
  have hql := qFree_of_isPureE2EOp (keyIndSpec S) MP l hl
  have hqz := qFree_of_isPureE2EOp (keyIndSpec S) MP z hz
  let J₀ := e2eKeyIndTargetIfaceR S ℓ Pt w hw
  let I' := withOpQ J₀ (modelE ℓ Pt (keyIndSpec S))
    (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl J₀)
  have heq : Comp.inlR I' (e2eRest ℓ Pt (keyIndSpec S))
      (liftC J₀ (modelE ℓ Pt (keyIndSpec S))
        (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl J₀)
        (reSampC (atomicSampFn ℓ Pt w hw) (.foldM K l z f))) =
    .foldM K l z
      (Comp.inlR I' (e2eRest ℓ Pt (keyIndSpec S))
        (liftC J₀ (modelE ℓ Pt (keyIndSpec S))
          (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl J₀)
          (reSampC (atomicSampFn ℓ Pt w hw) f))) := by
    dsimp only [reSampC, liftC]
    simp only [hql, hqz, Bool.and_self, ↓reduceIte, Comp.inlR]
  exact pureifyComp_eq_of_eq heq _ ⟨hl, hz, compOps_isPure_liftC_kind S ℓ MP w hw f⟩

private theorem congrArg3 {α β γ δ : Type} (f : α → β → γ → δ)
    {a₁ a₂ : α} {b₁ b₂ : β} {c₁ c₂ : γ}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) :
    f a₁ b₁ c₁ = f a₂ b₂ c₂ := by
  subst ha hb hc; rfl

private theorem exprUnInl_renameM {S₀ : Sig} {O₁ O₂ : Ops S₀} :
    ∀ {Γ Δ : List (Ty S₀)} {t : Ty S₀}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
      (e : Expr (Ops.sum O₁ O₂) Γ t)
      (h : ExprOps PureifyOps.IsInlOp e)
      (h' : ExprOps PureifyOps.IsInlOp (e.renameM ξ)),
      exprUnInl (e.renameM ξ) h' = (exprUnInl e h).renameM ξ := by
  intro Γ Δ t ξ e
  induction e generalizing Δ with
  | var _ | unit | bool _ | nat _ | none | nil => intro _ _; rfl
  | op o a iha =>
      intro h h'
      rcases o with o₁ | _
      · exact congrArg (Expr.op o₁) (iha ξ h.2 h'.2)
      · exact nomatch h.1
  | mulK k a iha => intro h h'; exact congrArg (Expr.mulK k) (iha ξ h h')
  | divK k a iha => intro h h'; exact congrArg (Expr.divK k) (iha ξ h h')
  | modK k a iha => intro h h'; exact congrArg (Expr.modK k) (iha ξ h h')
  | not a iha => intro h h'; exact congrArg Expr.not (iha ξ h h')
  | fst a iha => intro h h'; exact congrArg Expr.fst (iha ξ h h')
  | snd a iha => intro h h'; exact congrArg Expr.snd (iha ξ h h')
  | inl a iha => intro h h'; exact congrArg Expr.inl (iha ξ h h')
  | inr a iha => intro h h'; exact congrArg Expr.inr (iha ξ h h')
  | some a iha => intro h h'; exact congrArg Expr.some (iha ξ h h')
  | len a iha => intro h h'; exact congrArg Expr.len (iha ξ h h')
  | tconst a iha => intro h h'; exact congrArg Expr.tconst (iha ξ h h')
  | add a b iha ihb => intro h h'; exact congrArg₂ Expr.add (iha ξ h.1 h'.1) (ihb ξ h.2 h'.2)
  | sub a b iha ihb => intro h h'; exact congrArg₂ Expr.sub (iha ξ h.1 h'.1) (ihb ξ h.2 h'.2)
  | lt a b iha ihb => intro h h'; exact congrArg₂ Expr.lt (iha ξ h.1 h'.1) (ihb ξ h.2 h'.2)
  | eqN a b iha ihb => intro h h'; exact congrArg₂ Expr.eqN (iha ξ h.1 h'.1) (ihb ξ h.2 h'.2)
  | and a b iha ihb => intro h h'; exact congrArg₂ Expr.and (iha ξ h.1 h'.1) (ihb ξ h.2 h'.2)
  | pair a b iha ihb => intro h h'; exact congrArg₂ Expr.pair (iha ξ h.1 h'.1) (ihb ξ h.2 h'.2)
  | cons a b iha ihb => intro h h'; exact congrArg₂ Expr.cons (iha ξ h.1 h'.1) (ihb ξ h.2 h'.2)
  | take a b iha ihb => intro h h'; exact congrArg₂ Expr.take (iha ξ h.1 h'.1) (ihb ξ h.2 h'.2)
  | appendL K a b iha ihb =>
      intro h h'; exact congrArg₂ (Expr.appendL K) (iha ξ h.1 h'.1) (ihb ξ h.2 h'.2)
  | tget a b iha ihb => intro h h'; exact congrArg₂ Expr.tget (iha ξ h.1 h'.1) (ihb ξ h.2 h'.2)
  | letE a b iha ihb =>
      intro h h'; exact congrArg₂ Expr.letE (iha ξ h.1 h'.1) (ihb (liftRen ξ) h.2 h'.2)
  | findB K a b iha ihb =>
      intro h h'; exact congrArg₂ (Expr.findB K) (iha ξ h.1 h'.1) (ihb (liftRen ξ) h.2 h'.2)
  | anyB K a b iha ihb =>
      intro h h'; exact congrArg₂ (Expr.anyB K) (iha ξ h.1 h'.1) (ihb (liftRen ξ) h.2 h'.2)
  | mapB K a b iha ihb =>
      intro h h'; exact congrArg₂ (Expr.mapB K) (iha ξ h.1 h'.1) (ihb (liftRen ξ) h.2 h'.2)
  | ite a b c iha ihb ihc =>
      intro h h'
      exact congrArg3 Expr.ite (iha ξ h.1 h'.1) (ihb ξ h.2.1 h'.2.1) (ihc ξ h.2.2 h'.2.2)
  | tset a b c iha ihb ihc =>
      intro h h'
      exact congrArg3 Expr.tset (iha ξ h.1 h'.1) (ihb ξ h.2.1 h'.2.1) (ihc ξ h.2.2 h'.2.2)
  | caseOpt a b c iha ihb ihc =>
      intro h h'
      exact congrArg3 Expr.caseOpt (iha ξ h.1 h'.1) (ihb ξ h.2.1 h'.2.1)
        (ihc (liftRen ξ) h.2.2 h'.2.2)
  | caseSum a b c iha ihb ihc =>
      intro h h'
      exact congrArg3 Expr.caseSum (iha ξ h.1 h'.1) (ihb (liftRen ξ) h.2.1 h'.2.1)
        (ihc (liftRen ξ) h.2.2 h'.2.2)
  | foldrB K a b c iha ihb ihc =>
      intro h h'
      exact congrArg3 (Expr.foldrB K) (iha ξ h.1 h'.1) (ihb ξ h.2.1 h'.2.1)
        (ihc (liftRen (liftRen ξ)) h.2.2 h'.2.2)

private theorem compUnInl_renameM {S₀ : Sig} {O₁ O₂ : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} :
    ∀ {Γ Δ : List (Ty S₀)} {t : Ty S₀}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
      (c : Comp (Ops.sum O₁ O₂) I Γ t)
      (h : CompOps PureifyOps.IsInlOp c)
      (h' : CompOps PureifyOps.IsInlOp (c.renameM ξ)),
      compUnInl (c.renameM ξ) h' = (compUnInl c h).renameM ξ := by
  intro Γ Δ t ξ c
  induction c generalizing Δ with
  | ret e => intro h h'; exact congrArg Comp.ret (exprUnInl_renameM ξ e h h')
  | sample s e => intro h h'; exact congrArg (Comp.sample s) (exprUnInl_renameM ξ e h h')
  | query g e => intro h h'; exact congrArg (Comp.query g) (exprUnInl_renameM ξ e h h')
  | bind c k ihc ihk =>
      intro h h'; exact congrArg₂ Comp.bind (ihc ξ h.1 h'.1) (ihk (liftRen ξ) h.2 h'.2)
  | ite b c d ihc ihd =>
      intro h h'
      exact congrArg3 Comp.ite (exprUnInl_renameM ξ b h.1 h'.1)
        (ihc ξ h.2.1 h'.2.1) (ihd ξ h.2.2 h'.2.2)
  | caseOpt e n s ihn ihs =>
      intro h h'
      exact congrArg3 Comp.caseOpt (exprUnInl_renameM ξ e h.1 h'.1)
        (ihn ξ h.2.1 h'.2.1) (ihs (liftRen ξ) h.2.2 h'.2.2)
  | caseSum e l r ihl ihr =>
      intro h h'
      exact congrArg3 Comp.caseSum (exprUnInl_renameM ξ e h.1 h'.1)
        (ihl (liftRen ξ) h.2.1 h'.2.1) (ihr (liftRen ξ) h.2.2 h'.2.2)
  | iter n e body ihb =>
      intro h h'
      exact congrArg₂ (Comp.iter n) (exprUnInl_renameM ξ e h.1 h'.1) (ihb (liftRen ξ) h.2 h'.2)
  | findM K l p ihp =>
      intro h h'
      exact congrArg₂ (Comp.findM K) (exprUnInl_renameM ξ l h.1 h'.1) (ihp (liftRen ξ) h.2 h'.2)
  | anyM K l p ihp =>
      intro h h'
      exact congrArg₂ (Comp.anyM K) (exprUnInl_renameM ξ l h.1 h'.1) (ihp (liftRen ξ) h.2 h'.2)
  | mapM K l f ihf =>
      intro h h'
      exact congrArg₂ (Comp.mapM K) (exprUnInl_renameM ξ l h.1 h'.1) (ihf (liftRen ξ) h.2 h'.2)
  | consumeFirstM K l p mk ihp =>
      intro h h'
      exact congrArg3 (Comp.consumeFirstM K) (exprUnInl_renameM ξ l h.1 h'.1)
        (ihp (liftRen ξ) h.2.1 h'.2.1) (exprUnInl_renameM (liftRen ξ) mk h.2.2 h'.2.2)
  | foldM K l z f ihf =>
      intro h h'
      exact congrArg3 (Comp.foldM K) (exprUnInl_renameM ξ l h.1 h'.1)
        (exprUnInl_renameM ξ z h.2.1 h'.2.1) (ihf (liftRen (liftRen ξ)) h.2.2 h'.2.2)

private theorem compUnInl_congr {S₀ : Sig} {O₁ O₂ : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Γ : List (Ty S₀)} {t : Ty S₀}
    {d₁ d₂ : Comp (Ops.sum O₁ O₂) I Γ t} (hd : d₁ = d₂)
    (p₁ : CompOps PureifyOps.IsInlOp d₁) (p₂ : CompOps PureifyOps.IsInlOp d₂) :
    compUnInl d₁ p₁ = compUnInl d₂ p₂ := by
  subst hd; rfl

private theorem pureifyComp_congr_renameM {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    {c₁ : Comp (atomicE2EOps ℓ P C K decT encT) I Δ t}
    {c₂ : Comp (atomicE2EOps ℓ P C K decT encT) I Γ t}
    (hc : c₁ = c₂.renameM ξ)
    (h₁ : CompOps IsPureE2EOp c₁) (h₂ : CompOps IsPureE2EOp c₂) :
    pureifyComp c₁ h₁ = (pureifyComp c₂ h₂).renameM ξ := by
  subst hc
  dsimp only [pureifyComp]
  have hInner := compUnInl_renameM ξ c₂ (compOps_isInl_of_pure c₂ h₂).1
    (compOps_isInl_of_pure (c₂.renameM ξ) h₁).1
  have hpMid : CompOps PureifyOps.IsInlOp
      ((compUnInl c₂ (compOps_isInl_of_pure c₂ h₂).1).renameM ξ) :=
    (compOps_renameM (compUnInl c₂ (compOps_isInl_of_pure c₂ h₂).1) ξ).2
      (compOps_compUnInl c₂ (compOps_isInl_of_pure c₂ h₂).1 (compOps_isInl_of_pure c₂ h₂).2)
  exact (compUnInl_congr hInner _ hpMid).trans
    (compUnInl_renameM ξ (compUnInl c₂ (compOps_isInl_of_pure c₂ h₂).1) _ hpMid)

private theorem inlR_renameM {S₀ : Sig} {O : Ops S₀} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    (I' : Iface S₀ T₁) (Rt : RestQ S₀ T₁) :
    ∀ {Γ Δ : List (Ty S₀)} {t : Ty S₀}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I' Γ t),
      Comp.inlR I' Rt (c.renameM ξ) = (Comp.inlR I' Rt c).renameM ξ := by
  intro Γ Δ t ξ c
  induction c generalizing Δ with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind _ _ ih1 ih2 => exact congrArg₂ Comp.bind (ih1 ξ) (ih2 (liftRen ξ))
  | ite b _ _ ih1 ih2 => exact congrArg₂ (Comp.ite (b.renameM ξ)) (ih1 ξ) (ih2 ξ)
  | caseOpt e _ _ ih1 ih2 => exact congrArg₂ (Comp.caseOpt (e.renameM ξ)) (ih1 ξ) (ih2 (liftRen ξ))
  | caseSum e _ _ ih1 ih2 =>
      exact congrArg₂ (Comp.caseSum (e.renameM ξ)) (ih1 (liftRen ξ)) (ih2 (liftRen ξ))
  | iter n e _ ih => exact congrArg (Comp.iter n (e.renameM ξ)) (ih (liftRen ξ))
  | findM K l _ ih => exact congrArg (Comp.findM K (l.renameM ξ)) (ih (liftRen ξ))
  | anyM K l _ ih => exact congrArg (Comp.anyM K (l.renameM ξ)) (ih (liftRen ξ))
  | mapM K l _ ih => exact congrArg (Comp.mapM K (l.renameM ξ)) (ih (liftRen ξ))
  | consumeFirstM K l _ mk ih =>
      exact congrArg (fun p' => Comp.consumeFirstM K (l.renameM ξ) p' (mk.renameM (liftRen ξ)))
        (ih (liftRen ξ))
  | foldM K l z _ ih =>
      exact congrArg (Comp.foldM K (l.renameM ξ) (z.renameM ξ)) (ih (liftRen (liftRen ξ)))

private theorem pureifyComp_wk1 {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicE2EOps ℓ P C K decT encT) I Γ t)
    (hc : CompOps IsPureE2EOp c) (hw : CompOps IsPureE2EOp (Comp.wk1 (a := a) c)) :
    pureifyComp (Comp.wk1 (a := a) c) hw = Comp.wk1 (a := a) (pureifyComp c hc) :=
  pureifyComp_congr_renameM (fun ⦃_⦄ v => Var.succ (u := a) v) rfl hw hc

/-- Non-pure (`qFree = false`) `letE` lowering: `.bind (lowerKindE a) (lowerKindE b)`. -/
theorem lowerKindE_letE_nq (S : Setup) (ℓ : ℕ) {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    (ea : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ a)
    (eb : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (a :: Γ) b)
    (hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.letE ea eb) = false) :
    lowerKindE S ℓ MP w hw (.letE ea eb) =
      .bind (lowerKindE S ℓ MP w hw ea) (lowerKindE S ℓ MP w hw eb) := by
  refine pureifyComp_eq_of_eq (c₂ := Comp.inlR _ (e2eRest ℓ Pt (keyIndSpec S))
    (.bind (liftE (e2eKeyIndTargetIfaceR S ℓ Pt w hw) (modelE ℓ Pt (keyIndSpec S))
        (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl (e2eKeyIndTargetIfaceR S ℓ Pt w hw)) ea)
      (liftE (e2eKeyIndTargetIfaceR S ℓ Pt w hw) (modelE ℓ Pt (keyIndSpec S))
        (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl (e2eKeyIndTargetIfaceR S ℓ Pt w hw)) eb)))
    ?_ _ ⟨compOps_isPure_liftE_kind S ℓ MP w hw ea, compOps_isPure_liftE_kind S ℓ MP w hw eb⟩
  dsimp only [liftE, guardQ]
  simp only [hq, Bool.false_eq_true, ↓reduceIte]

/-- Non-pure (`qFree = false`) `ite` expression lowering. -/
theorem lowerKindE_ite_nq (S : Setup) (ℓ : ℕ) {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ec : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ .bool)
    (ea eb : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t)
    (hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.ite ec ea eb) = false) :
    lowerKindE S ℓ MP w hw (.ite ec ea eb) =
      .bind (lowerKindE S ℓ MP w hw ec)
        (.ite (.var .zero) (lowerKindE S ℓ MP w hw ea).wk1 (lowerKindE S ℓ MP w hw eb).wk1) := by
  have heq : Comp.inlR
      (withOpQ (e2eKeyIndTargetIfaceR S ℓ Pt w hw) (modelE ℓ Pt (keyIndSpec S))
        (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl (e2eKeyIndTargetIfaceR S ℓ Pt w hw)))
      (e2eRest ℓ Pt (keyIndSpec S))
      (liftE (e2eKeyIndTargetIfaceR S ℓ Pt w hw) (modelE ℓ Pt (keyIndSpec S))
        (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl (e2eKeyIndTargetIfaceR S ℓ Pt w hw))
        (.ite ec ea eb)) =
    .bind (Comp.inlR _ _ (liftE _ _ _ _ ec))
      (.ite (.var .zero)
        (Comp.wk1 (Comp.inlR _ _ (liftE _ _ _ _ ea)))
        (Comp.wk1 (Comp.inlR _ _ (liftE _ _ _ _ eb)))) := by
    dsimp only [liftE, guardQ]
    simp only [hq, Bool.false_eq_true, ↓reduceIte]
    dsimp only [Comp.inlR, Comp.wk1]
    rw [inlR_renameM, inlR_renameM]
  dsimp only [lowerKindE]
  refine (pureifyComp_eq_of_eq heq _
    ⟨compOps_isPure_liftE_kind S ℓ MP w hw ec, trivial,
     (compOps_renameM _ _).2 (compOps_isPure_liftE_kind S ℓ MP w hw ea),
     (compOps_renameM _ _).2 (compOps_isPure_liftE_kind S ℓ MP w hw eb)⟩).trans ?_
  dsimp only [pureifyComp, pureifyExpr, compUnInl, exprUnInl]
  refine congrArg (Comp.bind _) (congrArg₂ (Comp.ite (.var .zero)) ?_ ?_)
  · exact pureifyComp_wk1 _ (compOps_isPure_liftE_kind S ℓ MP w hw ea)
      ((compOps_renameM _ _).2 (compOps_isPure_liftE_kind S ℓ MP w hw ea))
  · exact pureifyComp_wk1 _ (compOps_isPure_liftE_kind S ℓ MP w hw eb)
      ((compOps_renameM _ _).2 (compOps_isPure_liftE_kind S ℓ MP w hw eb))

/-- Non-pure (`qFree = false`) `caseOpt` expression lowering. -/
theorem lowerKindE_caseOpt_nq (S : Setup) (ℓ : ℕ) {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    (ee : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.opt a))
    (en : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t)
    (es : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (a :: Γ) t)
    (hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.caseOpt ee en es) = false) :
    lowerKindE S ℓ MP w hw (.caseOpt ee en es) =
      .bind (lowerKindE S ℓ MP w hw ee)
        (.caseOpt (.var .zero) (lowerKindE S ℓ MP w hw en).wk1
          ((lowerKindE S ℓ MP w hw es).renameM (liftRen (fun ⦃_⦄ v => .succ v)))) := by
  have heq : Comp.inlR
      (withOpQ (e2eKeyIndTargetIfaceR S ℓ Pt w hw) (modelE ℓ Pt (keyIndSpec S))
        (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl (e2eKeyIndTargetIfaceR S ℓ Pt w hw)))
      (e2eRest ℓ Pt (keyIndSpec S))
      (liftE (e2eKeyIndTargetIfaceR S ℓ Pt w hw) (modelE ℓ Pt (keyIndSpec S))
        (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl (e2eKeyIndTargetIfaceR S ℓ Pt w hw))
        (.caseOpt ee en es)) =
    .bind (Comp.inlR _ _ (liftE _ _ _ _ ee))
      (.caseOpt (.var .zero)
        (Comp.wk1 (Comp.inlR _ _ (liftE _ _ _ _ en)))
        ((Comp.inlR _ _ (liftE _ _ _ _ es)).renameM (liftRen (fun ⦃_⦄ v => .succ v)))) := by
    dsimp only [liftE, guardQ]
    simp only [hq, Bool.false_eq_true, ↓reduceIte]
    dsimp only [Comp.inlR, Comp.wk1]
    rw [inlR_renameM, inlR_renameM]
  dsimp only [lowerKindE]
  refine (pureifyComp_eq_of_eq heq _
    ⟨compOps_isPure_liftE_kind S ℓ MP w hw ee, trivial,
     (compOps_renameM _ _).2 (compOps_isPure_liftE_kind S ℓ MP w hw en),
     (compOps_renameM _ _).2 (compOps_isPure_liftE_kind S ℓ MP w hw es)⟩).trans ?_
  dsimp only [pureifyComp, pureifyExpr, compUnInl, exprUnInl]
  refine congrArg (Comp.bind _) (congrArg₂ (Comp.caseOpt (.var .zero)) ?_ ?_)
  · exact pureifyComp_wk1 _ (compOps_isPure_liftE_kind S ℓ MP w hw en)
      ((compOps_renameM _ _).2 (compOps_isPure_liftE_kind S ℓ MP w hw en))
  · exact pureifyComp_congr_renameM (liftRen (fun ⦃_⦄ v => .succ v)) rfl
      ((compOps_renameM _ _).2 (compOps_isPure_liftE_kind S ℓ MP w hw es))
      (compOps_isPure_liftE_kind S ℓ MP w hw es)

/-- Non-pure (`qFree = false`) `pair` expression lowering. -/
theorem lowerKindE_pair_nq (S : Setup) (ℓ : ℕ) {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    (ea : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ a)
    (eb : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ b)
    (hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.pair ea eb) = false) :
    lowerKindE S ℓ MP w hw (.pair ea eb) =
      .bind (lowerKindE S ℓ MP w hw ea)
        (.bind (lowerKindE S ℓ MP w hw eb).wk1
          (.ret (.pair (.var (.succ .zero)) (.var .zero)))) := by
  have heq : Comp.inlR
      (withOpQ (e2eKeyIndTargetIfaceR S ℓ Pt w hw) (modelE ℓ Pt (keyIndSpec S))
        (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl (e2eKeyIndTargetIfaceR S ℓ Pt w hw)))
      (e2eRest ℓ Pt (keyIndSpec S))
      (liftE (e2eKeyIndTargetIfaceR S ℓ Pt w hw) (modelE ℓ Pt (keyIndSpec S))
        (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl (e2eKeyIndTargetIfaceR S ℓ Pt w hw))
        (.pair ea eb)) =
    .bind (Comp.inlR _ _ (liftE _ _ _ _ ea))
      (.bind (Comp.wk1 (Comp.inlR _ _ (liftE _ _ _ _ eb)))
        (.ret (.pair (.var (.succ .zero)) (.var .zero)))) := by
    dsimp only [liftE, guardQ]
    simp only [hq, Bool.false_eq_true, ↓reduceIte]
    dsimp only [Comp.inlR, Comp.wk1]
    rw [inlR_renameM]
  dsimp only [lowerKindE]
  refine (pureifyComp_eq_of_eq heq _
    ⟨compOps_isPure_liftE_kind S ℓ MP w hw ea,
     (compOps_renameM _ _).2 (compOps_isPure_liftE_kind S ℓ MP w hw eb),
     ⟨trivial, trivial⟩⟩).trans ?_
  dsimp only [pureifyComp, pureifyExpr, compUnInl, exprUnInl]
  refine congrArg (Comp.bind _)
    (congrArg (Comp.bind · (.ret (.pair (.var (.succ .zero)) (.var .zero)))) ?_)
  exact pureifyComp_wk1 _ (compOps_isPure_liftE_kind S ℓ MP w hw eb)
    ((compOps_renameM _ _).2 (compOps_isPure_liftE_kind S ℓ MP w hw eb))

/-- Non-pure (`qFree = false`) `findB` expression lowering. -/
theorem lowerKindE_findB_nq (S : Setup) (ℓ : ℕ) {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    (K : ℕ)
    (el : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.list a))
    (ep : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (a :: Γ) .bool)
    (hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.findB K el ep) = false) :
    lowerKindE S ℓ MP w hw (.findB K el ep) =
      .bind (lowerKindE S ℓ MP w hw el)
        (.findM K (.var .zero)
          ((lowerKindE S ℓ MP w hw ep).renameM (liftRen (fun ⦃_⦄ v => .succ v)))) := by
  have heq : Comp.inlR
      (withOpQ (e2eKeyIndTargetIfaceR S ℓ Pt w hw) (modelE ℓ Pt (keyIndSpec S))
        (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl (e2eKeyIndTargetIfaceR S ℓ Pt w hw)))
      (e2eRest ℓ Pt (keyIndSpec S))
      (liftE (e2eKeyIndTargetIfaceR S ℓ Pt w hw) (modelE ℓ Pt (keyIndSpec S))
        (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl (e2eKeyIndTargetIfaceR S ℓ Pt w hw))
        (.findB K el ep)) =
    .bind (Comp.inlR _ _ (liftE _ _ _ _ el))
      (.findM K (.var .zero)
        ((Comp.inlR _ _ (liftE _ _ _ _ ep)).renameM (liftRen (fun ⦃_⦄ v => .succ v)))) := by
    dsimp only [liftE, guardQ]
    simp only [hq, Bool.false_eq_true, ↓reduceIte]
    dsimp only [Comp.inlR]
    rw [inlR_renameM]
  dsimp only [lowerKindE]
  refine (pureifyComp_eq_of_eq heq _
    ⟨compOps_isPure_liftE_kind S ℓ MP w hw el, trivial,
     (compOps_renameM _ _).2 (compOps_isPure_liftE_kind S ℓ MP w hw ep)⟩).trans ?_
  dsimp only [pureifyComp, pureifyExpr, compUnInl, exprUnInl]
  refine congrArg (Comp.bind _) (congrArg (Comp.findM K (.var .zero)) ?_)
  exact pureifyComp_congr_renameM (liftRen (fun ⦃_⦄ v => .succ v)) rfl
    ((compOps_renameM _ _).2 (compOps_isPure_liftE_kind S ℓ MP w hw ep))
    (compOps_isPure_liftE_kind S ℓ MP w hw ep)

/-- Non-pure (`qFree = false`) `Comp.ite` lowering. -/
theorem lowerKindC_ite_nq (S : Setup) (ℓ : ℕ) {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (b : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ .bool)
    (c d : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) Γ t)
    (hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) b = false) :
    lowerKindC S ℓ MP w hw (.ite b c d) =
      .bind (lowerKindE S ℓ MP w hw b)
        (.ite (.var .zero) (lowerKindC S ℓ MP w hw c).wk1 (lowerKindC S ℓ MP w hw d).wk1) := by
  let J₀ := e2eKeyIndTargetIfaceR S ℓ Pt w hw
  have heq : Comp.inlR
      (withOpQ J₀ (modelE ℓ Pt (keyIndSpec S))
        (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl J₀))
      (e2eRest ℓ Pt (keyIndSpec S))
      (liftC J₀ (modelE ℓ Pt (keyIndSpec S))
        (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl J₀)
        (reSampC (atomicSampFn ℓ Pt w hw) (.ite b c d))) =
    .bind (Comp.inlR _ _ (liftE _ _ _ _ b))
      (.ite (.var .zero)
        (Comp.wk1 (Comp.inlR _ _ (liftC J₀ _ _ _ (reSampC _ c))))
        (Comp.wk1 (Comp.inlR _ _ (liftC J₀ _ _ _ (reSampC _ d))))) := by
    dsimp only [reSampC, liftC]
    simp only [hq, Bool.false_eq_true, ↓reduceIte]
    dsimp only [Comp.inlR, Comp.wk1]
    rw [inlR_renameM, inlR_renameM]
  dsimp only [lowerKindC, lowerKindE]
  refine (pureifyComp_eq_of_eq heq _
    ⟨compOps_isPure_liftE_kind S ℓ MP w hw b, trivial,
     (compOps_renameM _ _).2 (compOps_isPure_liftC_kind S ℓ MP w hw c),
     (compOps_renameM _ _).2 (compOps_isPure_liftC_kind S ℓ MP w hw d)⟩).trans ?_
  dsimp only [pureifyComp, pureifyExpr, compUnInl, exprUnInl]
  refine congrArg (Comp.bind _) (congrArg₂ (Comp.ite (.var .zero)) ?_ ?_)
  · exact pureifyComp_wk1 _ (compOps_isPure_liftC_kind S ℓ MP w hw c)
      ((compOps_renameM _ _).2 (compOps_isPure_liftC_kind S ℓ MP w hw c))
  · exact pureifyComp_wk1 _ (compOps_isPure_liftC_kind S ℓ MP w hw d)
      ((compOps_renameM _ _).2 (compOps_isPure_liftC_kind S ℓ MP w hw d))

/-- Non-pure (`qFree = false`) `Comp.caseOpt` lowering. -/
theorem lowerKindC_caseOpt_nq (S : Setup) (ℓ : ℕ) {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.opt a))
    (n : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) Γ t)
    (s : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) (a :: Γ) t)
    (hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) e = false) :
    lowerKindC S ℓ MP w hw (.caseOpt e n s) =
      .bind (lowerKindE S ℓ MP w hw e)
        (.caseOpt (.var .zero) (lowerKindC S ℓ MP w hw n).wk1
          ((lowerKindC S ℓ MP w hw s).renameM (liftRen (fun ⦃_⦄ v => .succ v)))) := by
  let J₀ := e2eKeyIndTargetIfaceR S ℓ Pt w hw
  have heq : Comp.inlR
      (withOpQ J₀ (modelE ℓ Pt (keyIndSpec S))
        (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl J₀))
      (e2eRest ℓ Pt (keyIndSpec S))
      (liftC J₀ (modelE ℓ Pt (keyIndSpec S))
        (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl J₀)
        (reSampC (atomicSampFn ℓ Pt w hw) (.caseOpt e n s))) =
    .bind (Comp.inlR _ _ (liftE _ _ _ _ e))
      (.caseOpt (.var .zero)
        (Comp.wk1 (Comp.inlR _ _ (liftC J₀ _ _ _ (reSampC _ n))))
        ((Comp.inlR _ _ (liftC J₀ _ _ _ (reSampC _ s))).renameM
          (liftRen (fun ⦃_⦄ v => .succ v)))) := by
    dsimp only [reSampC, liftC]
    simp only [hq, Bool.false_eq_true, ↓reduceIte]
    dsimp only [Comp.inlR, Comp.wk1]
    rw [inlR_renameM, inlR_renameM]
  dsimp only [lowerKindC, lowerKindE]
  refine (pureifyComp_eq_of_eq heq _
    ⟨compOps_isPure_liftE_kind S ℓ MP w hw e, trivial,
     (compOps_renameM _ _).2 (compOps_isPure_liftC_kind S ℓ MP w hw n),
     (compOps_renameM _ _).2 (compOps_isPure_liftC_kind S ℓ MP w hw s)⟩).trans ?_
  dsimp only [pureifyComp, pureifyExpr, compUnInl, exprUnInl]
  refine congrArg (Comp.bind _) (congrArg₂ (Comp.caseOpt (.var .zero)) ?_ ?_)
  · exact pureifyComp_wk1 _ (compOps_isPure_liftC_kind S ℓ MP w hw n)
      ((compOps_renameM _ _).2 (compOps_isPure_liftC_kind S ℓ MP w hw n))
  · exact pureifyComp_congr_renameM (liftRen (fun ⦃_⦄ v => .succ v)) rfl
      ((compOps_renameM _ _).2 (compOps_isPure_liftC_kind S ℓ MP w hw s))
      (compOps_isPure_liftC_kind S ℓ MP w hw s)

end LowerKindAlgebra

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
