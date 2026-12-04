/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`KEOK`, `KCOK`, `KindReach` appear in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
-- proof-setup: allow-public-import (`gsAtomicTy`, `sessHTy`, `haltedDrTrStepC`, `haltedDrChStepC`, `haltedDrRecvTailC` appear in exported signatures)
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionSim
import Computational.Proofs.E2E.Dsl.DrSessionSim
import Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping
import Computational.Proofs.E2E.Dsl.DrSessionSimHooks
import Computational.Proofs.E2E.Dsl.DrSessionSimRecv
import Computational.Proofs.E2E.Dsl.DrSessionSimSend
import Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux
import Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl
import Computational.Proofs.E2E.Dsl.SpqrSim
import Computational.Proofs.E2E.Dsl.SpqrSimChain
import Computational.Proofs.E2E.Dsl.SpqrSimHist
import Computational.Proofs.E2E.Dsl.SpqrSimRecv
import Computational.Proofs.E2E.Dsl.SpqrSimSend
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.CostAlg.CompSitesV
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.DynSites
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.InlineGhostState
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.MacroWordAtomic
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.Form1.BlobLenLe
import Computational.Proofs.WordRAM.Form1.ByteRange
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Form1.ReSampModelLink
import Computational.Proofs.WordRAM.Native.DesCost
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLay
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.OuterDFSimHooks
import Computational.Proofs.WordRAM.Session.SessLiftSOK
import Computational.Proofs.WordRAM.Session.SpkSessOKLib

/-!
# `KEOK` / `KCOK` Session Certificates for `SpqrSim`, `DrSessionSim`, `KemFailTrack`, & Halted DR Arms (`HaltedKindDrSimSOKD`, D1)

Untrusted, proofs only (`Computational/Proofs/`). Provides:

1. **§1 (`KEOK`/`KCOK` Renaming, Lifting, & Domain-Specific Operator Rules)**:
   * Cast-free pure lifter `liftPureAtomicExpr` + `pureifyExpr_liftE2EExpr` so `aExpr` reduces on
     `e2eOps` pure expressions with zero opaque `Eq.rec`.
   * Context-renaming transfer `lowerKindE_renExpr`, `lowerKindC_renComp`, `KEOK.renExpr`,
     `KCOK.renComp`, `KEOK.appLiftE`, and `KCOK.appLiftC`.
   * Dedicated sharp `KEOK` rules for `.ghostStateSplit`, `.ghostStateJoin`, `.spqrStateSplit`,
     `.spqrStateJoin` (`spqrChainT_io_le_layEnc`), `.signalMsgParse`, and `.spqrParsePreamble`,
     plus sharp `XQ + 6` bounds on `.spqrChainAddEpoch` and static `MPrimG` ops up to `2 ^ 23` bits.

2. **§2 (`SpqrSim` & `DrSessionSim` `KCOK` Certificates)** and
   **§3 (`KemFailTrack` & Halted DR Step Arms `KCOK` Certificates)**.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD

open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.SignalPqxdh (Primitives Setup keyIndSpec)
open _root_.CryptoGames.LibsignalSession (Crypto GhostState PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.Costed (E2ECryptoOp E2ECurveCheckOp E2EPureOp E2EUnifBase e2eOps
  e2eSamplers e2eSig)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (AtomicBaseUnif AtomicPureOp AtomicSort AtomicSpqrKemOp AtomicSymOp B
  BV128 BV256 BV512 Comp Env Expr GhostStT IdKey Iface Ops PB PK PU32 PlainT PtT Sig Ty U8 U32 U64
  UniformSamplerTag Var atomicBaseSamplers atomicE2EOps atomicPureOps atomicSig drRecvChainT
  drSenderChainT e2eDecodePreKeyMsg e2eHdrOfPreKeyMsg e2eKeyIndTargetIface
  e2ePartneredInnerBytes ghostJoinEval ghostPartsT ghostSplitEval
  hdrOfV hdrT hdrV liftRen signalParsedT spqrChainT spqrDirT spqrEpochLinkT spqrJoinEval
  spqrParamsT spqrPrevEntryT spqrSplitEval spqrStatePartsT spqrVnT top2Ren)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (castExprTy emptyTargetE2EIface
  liftCurveCheckOp liftE2ECoinComp liftE2EExpr liftE2EExpr_cost liftE2EOp liftE2EOp_cod
  liftE2EOp_dom liftPureOp liftSampleComp)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux (appLiftC appLiftE)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (stepAIface)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftTy liftVar
  renComp renExpr wk1Comp wk1Expr wk1Ren)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork foldrX loopX)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR OpQ OpQTbl RestQ TEmbed guardQ liftC
  liftE qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2eIface e2eRest modelRawTbl)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelE)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open Computational.Proofs.WordRAM.Compile.ExprCompile (loopX)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.InlineGhostState (encode_identityKey_len)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  opFitsK wireEval)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (compOps_renameM exprOps_renameM)
open Computational.Proofs.WordRAM.Compile.MacroWordAtomic (pk_len)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv Caps EnvSat OpHooks Sat Shp aExpr
  aExpr_sound sat_mono valFitsW_of_sat)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindAnsPred
  compKindQueryCode compKindQueryCode_XQ_static_le e2eOpCod_adm e2eOpCod_layK_le e2eOpCod_noNatTag
  e2eOpGuardCap e2eOpRawExt isDynAnsE2EOp isPow8E2EOp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (compPureGateHooks
  compPureGateHooks_sound)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSOKD (ramWordWindow_ge64)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (KindOK compKindAnsPred_sat_op
  compKindAnsPred_valFitsW compOps_isPure_liftE_kind lowerKindC lowerKindC_bind
  lowerKindC_caseSum_pure lowerKindC_iter_pure lowerKindC_ret lowerKindC_sample_pure lowerKindE
  lowerKindE_pure lowerKindE_tabledOp pureifyComp pureifyExpr pureifyExpr_eval rkPureOpW
  rkPureOpW_le_1600 rkSiteD xq_small_static_op_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KCOK KEOK KindOK_conseq_fits
  caps_kindUniformShp compKindQueryCode17 isPureE2EOp_of_qFree kindDrvShp kindSessHShp
  kindUniformShp kindUniformShp_le pureifyExpr_cost xq17_io_op_54_le xq17_op_eq)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindBij compKindIface
  e2eKeyIndTargetIfaceR hwPos tblPostOps_isPureE2EOp)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (isNonHmacE2EOp)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsInlOp IsPureE2EOp
  compOps_compUnInl compOps_isInl_of_pure compUnInl exprUnInl)
open Computational.Proofs.WordRAM.Form1.ReSampModelLink (atomicSampFn)
open Computational.Proofs.WordRAM.Native.DesCost (layK)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl)
open Computational.Proofs.WordRAM.Native.SessLay (sLay)
open Computational.Proofs.WordRAM.Native.SessQuerySer (valFitsW_of_layNoNatTag)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.WordRAM.Session.OuterDFSimHooks (hdrConstShp outerPureHooks
  outerPureHooks_sound spqrStatePartsConstShp)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length aEnc_pbytes_length
  ofCapAndNat)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (GhostSnapWFW caps_ghostSnapPartsShpW
  ghostJoinEval_wfW_and_fits ghostJoinPartsShpW ghostSnapPartsShpW ghostSnapWFW_ioW_split
  ghostSnapWFW_pq_enc_len_le ghostSnapWFW_sat_parts ghostSnapWFW_valFitsW_parts)

/-! ## §1. `KEOK`/`KCOK` Extensions, Renaming, Cast-Free `e2eOps` Lifting, & Domain-Specific Rules -/

section SessionToolkit

/-- Proof-irrelevant elimination of `castExprTy` when source and target types are definitionally
equal (`t = t`). -/
theorem castExprTy_eq_self {S₀ : Sig} {O : Ops S₀} {Γ : List (Ty S₀)} {t : Ty S₀}
    (h : t = t) (e : Expr O Γ t) : castExprTy h e = e := by
  cases h; rfl

/-- Pure-op predicate on `e2eOps` (left summand `E2EPureOp`). -/
@[expose] def IsInlE2EOp {ℓ : ℕ} {P : Primitives} {C : Crypto} {K : MlKem}
    {Pt : Type} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    (e2eOps ℓ P C K decT encT).Op → Prop
  | .inl _ => True
  | .inr _ => False

private theorem exprOps_castExprTy {S₀ : Sig} {O : Ops S₀} {P : O.Op → Prop}
    {Γ : List (Ty S₀)} {t u : Ty S₀} (h : t = u) (e : Expr O Γ t) :
    ExprOps P (castExprTy h e) ↔ ExprOps P e := by
  cases h; exact Iff.rfl

theorem isPure_liftE2E {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
      (e : Expr (e2eOps ℓ P C K decT encT) Γ t),
      ExprOps IsInlE2EOp e → ExprOps IsPureE2EOp (liftE2EExpr (Pt := Pt) e) := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => intro _; trivial
  | op o a iha =>
      intro h
      dsimp only [liftE2EExpr]
      rw [exprOps_castExprTy]
      refine ⟨?_, ?_⟩
      · rcases o with o | _
        · trivial
        · exact nomatch h.1
      · rw [exprOps_castExprTy]
        exact iha h.2
  | mulK _ _ iha | divK _ _ iha | modK _ _ iha | not _ iha | fst _ iha | snd _ iha
  | inl _ iha | inr _ iha | some _ iha | len _ iha | tconst _ iha =>
      intro h; exact iha h
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb
  | and _ _ iha ihb | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb
  | appendL _ _ _ iha ihb | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb
  | tget _ _ iha ihb | letE _ _ iha ihb =>
      intro h; exact ⟨iha h.1, ihb h.2⟩
  | ite _ _ _ iha ihb ihc | caseOpt _ _ _ iha ihb ihc | caseSum _ _ _ iha ihb ihc
  | foldrB _ _ _ _ iha ihb ihc | tset _ _ _ iha ihb ihc =>
      intro h; exact ⟨iha h.1, ihb h.2.1, ihc h.2.2⟩

@[expose] def mkPureOp {ℓ : ℕ} {Pt : Type} {Γ : List (Ty (atomicSig ℓ Pt))}
    (o : AtomicPureOp) (e : Expr (atomicPureOps ℓ Pt) Γ (o.dom ℓ Pt)) :
    Expr (atomicPureOps ℓ Pt) Γ (o.cod ℓ Pt) :=
  @Expr.op (atomicSig ℓ Pt) (atomicPureOps ℓ Pt) Γ o e

/-- Cast-free pure operator lift `E2EPureOp → Expr (atomicPureOps ℓ Pt)` (zero `castExprTy`). -/
@[expose] def liftPureAtomicOp {ℓ : ℕ} {Pt : Type} {Γ : List (Ty (atomicSig ℓ Pt))} :
    (o : E2EPureOp) →
    Expr (atomicPureOps ℓ Pt) Γ (liftTy (Pt := Pt) (o.dom ℓ)) →
    Expr (atomicPureOps ℓ Pt) Γ (liftTy (Pt := Pt) (o.cod ℓ))
  | .pbytesLit w v, e => mkPureOp (.pbytesLit w v) e
  | .pbytesCat m n, e => mkPureOp (.pbytesCat m n) e
  | .pbytesCons b w, e => mkPureOp (.pbytesCons b w) e
  | .pbytesWiden w d, e => mkPureOp (.pbytesWiden w d) e
  | .pbytesTakeK w k, e => mkPureOp (.pbytesTakeK w k) e
  | .pbytesTake w, e => mkPureOp (.pbytesTake w) e
  | .pbytesDrop w, e => mkPureOp (.pbytesDrop w) e
  | .pbytesLen w, e => mkPureOp (.pbytesLen w) e
  | .pbytesEq m n, e => mkPureOp (.pbytesEq m n) e
  | .bytesLit w v, e => mkPureOp (.bytesLit w v) e
  | .bytesCat m n, e => mkPureOp (.bytesCat m n) e
  | .bytesCons b w, e => mkPureOp (.bytesCons b w) e
  | .bytesWiden w d, e => mkPureOp (.bytesWiden w d) e
  | .bytesTakeK w k, e => mkPureOp (.bytesTakeK w k) e
  | .bytesTake w, e => mkPureOp (.bytesTake w) e
  | .bytesDrop w, e => mkPureOp (.bytesDrop w) e
  | .bytesLen w, e => mkPureOp (.bytesLen w) e
  | .bytesEq m n, e => mkPureOp (.bytesEq m n) e
  | .bytesLtOp m n, e => mkPureOp (.bytesLtOp m n) e
  | .pbytesToBytes w, e => mkPureOp (.pbytesToBytes w) e
  | .bytesToPbytes w, e => mkPureOp (.bytesToPbytes w) e
  | .pu32Lit k, e => mkPureOp (.pu32Lit k) e
  | .pu32OfNat, e => mkPureOp .pu32OfNat e
  | .pu32ToNat, e => mkPureOp .pu32ToNat e
  | .pu32Eq, e => mkPureOp .pu32Eq e
  | .pu32ToU32, e => mkPureOp .pu32ToU32 e
  | .u32ToPu32, e => mkPureOp .u32ToPu32 e
  | .u8Lit v, e => mkPureOp (.u8Lit v) e
  | .u8OfNat, e => mkPureOp .u8OfNat e
  | .u8ToNat, e => mkPureOp .u8ToNat e
  | .u8Eq, e => mkPureOp .u8Eq e
  | .u8Lt, e => mkPureOp .u8Lt e
  | .u32Lit v, e => mkPureOp (.u32Lit v) e
  | .u32OfNat, e => mkPureOp .u32OfNat e
  | .u32ToNat, e => mkPureOp .u32ToNat e
  | .u32Eq, e => mkPureOp .u32Eq e
  | .u32Lt, e => mkPureOp .u32Lt e
  | .u32Add, e => mkPureOp .u32Add e
  | .u32Sub, e => mkPureOp .u32Sub e
  | .u32BeBytes, e => mkPureOp .u32BeBytes e
  | .u64Lit v, e => mkPureOp (.u64Lit v) e
  | .u64OfNat, e => mkPureOp .u64OfNat e
  | .u64ToNat, e => mkPureOp .u64ToNat e
  | .u64Eq, e => mkPureOp .u64Eq e
  | .u64Lt, e => mkPureOp .u64Lt e
  | .u64Add, e => mkPureOp .u64Add e
  | .u64Sub, e => mkPureOp .u64Sub e
  | .u64Trunc8, e => mkPureOp .u64Trunc8 e
  | .finVal n, e => mkPureOp (.finVal n) e
  | .finEq n, e => mkPureOp (.finEq n) e
  | .bv128Eq, e => mkPureOp .bv128Eq e
  | .bv256Lit v, e => mkPureOp (.bv256Lit v) e
  | .bv256Eq, e => mkPureOp .bv256Eq e
  | .bv256ToPbytes32, e => mkPureOp .bv256ToPbytes32 e
  | .pbytesToBv256, e => mkPureOp .pbytesToBv256 e
  | .bv256ToBytes32, e => mkPureOp .bv256ToBytes32 e
  | .bytesToBv256, e => mkPureOp .bytesToBv256 e
  | .bv512Lit v, e => mkPureOp (.bv512Lit v) e
  | .bv512ToBytes64, e => mkPureOp .bv512ToBytes64 e
  | .idKeyOfPbytes, e => mkPureOp .idKeyOfPbytes e
  | .idKeySerialize, e => mkPureOp .idKeySerialize e
  | .idKeyEq, e => mkPureOp .idKeyEq e
  | .pkOfPbytes, e => mkPureOp .pkOfPbytes e
  | .pkDeserialize, e => mkPureOp .pkDeserialize e
  | .pkSerialize, e => mkPureOp .pkSerialize e
  | .pkEq, e => mkPureOp .pkEq e
  | .plainDefault, e => mkPureOp .plainDefault e
  | .plainToBytes, e => mkPureOp .plainToBytes e
  | .bytesToPlain, e => mkPureOp .bytesToPlain e
  | .plainEq, e => mkPureOp .plainEq e
  | .checkShortCiphertext, e => mkPureOp .checkShortCiphertext e
  | .parsePreKeyWire, e => mkPureOp .parsePreKeyWire e
  | .partneredInnerBytes, e => mkPureOp .partneredInnerBytes e
  | .wireInnerBytes, e => mkPureOp .wireInnerBytes e
  | .splitWhisperWire, e => mkPureOp .splitWhisperWire e
  | .isValidSignalWire, e => mkPureOp .isValidSignalWire e
  | .signalMsgParse, e => mkPureOp .signalMsgParse e
  | .wrapWhisperWire, e => mkPureOp .wrapWhisperWire e
  | .wrapPreKeyWire, e => mkPureOp .wrapPreKeyWire e
  | .spqrParsePreamble, e => mkPureOp .spqrParsePreamble e
  | .spqrAssembleMsg, e => mkPureOp .spqrAssembleMsg e
  | .spqrStateSplit, e => mkPureOp .spqrStateSplit e
  | .spqrStateJoin, e => mkPureOp .spqrStateJoin e
  | .ghostStateSplit, e => mkPureOp .ghostStateSplit e
  | .ghostStateJoin, e => mkPureOp .ghostStateJoin e
  | .encodeSessionRecord, e => mkPureOp .encodeSessionRecord e

/-- Cast-free pure expression lifter `Expr (e2eOps ...) → Expr (atomicPureOps ℓ Pt)`. -/
@[expose] def liftPureAtomicExpr {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    {Γ : List (Ty (e2eSig ℓ))} → {t : Ty (e2eSig ℓ)} →
    (e : Expr (e2eOps ℓ P C K decT encT) Γ t) → ExprOps IsInlE2EOp e →
    Expr (atomicPureOps ℓ Pt) (liftCtx (Pt := Pt) Γ) (liftTy (Pt := Pt) t)
  | _, _, .var v, _ => .var (liftVar v)
  | _, _, .unit, _ => .unit
  | _, _, .bool b, _ => .bool b
  | _, _, .nat n, _ => .nat n
  | _, _, .add a b, h => .add (liftPureAtomicExpr a h.1) (liftPureAtomicExpr b h.2)
  | _, _, .sub a b, h => .sub (liftPureAtomicExpr a h.1) (liftPureAtomicExpr b h.2)
  | _, _, .mulK k a, h => .mulK k (liftPureAtomicExpr a h)
  | _, _, .divK k a, h => .divK k (liftPureAtomicExpr a h)
  | _, _, .modK k a, h => .modK k (liftPureAtomicExpr a h)
  | _, _, .lt a b, h => .lt (liftPureAtomicExpr a h.1) (liftPureAtomicExpr b h.2)
  | _, _, .eqN a b, h => .eqN (liftPureAtomicExpr a h.1) (liftPureAtomicExpr b h.2)
  | _, _, .not a, h => .not (liftPureAtomicExpr a h)
  | _, _, .and a b, h => .and (liftPureAtomicExpr a h.1) (liftPureAtomicExpr b h.2)
  | _, _, .ite c a b, h =>
      .ite (liftPureAtomicExpr c h.1) (liftPureAtomicExpr a h.2.1) (liftPureAtomicExpr b h.2.2)
  | _, _, .pair a b, h => .pair (liftPureAtomicExpr a h.1) (liftPureAtomicExpr b h.2)
  | _, _, .fst a, h => .fst (liftPureAtomicExpr a h)
  | _, _, .snd a, h => .snd (liftPureAtomicExpr a h)
  | _, _, .inl a, h => .inl (liftPureAtomicExpr a h)
  | _, _, .inr a, h => .inr (liftPureAtomicExpr a h)
  | _, _, .none, _ => .none
  | _, _, .some a, h => .some (liftPureAtomicExpr a h)
  | _, _, .caseOpt e n s, h =>
      .caseOpt (liftPureAtomicExpr e h.1) (liftPureAtomicExpr n h.2.1) (liftPureAtomicExpr s h.2.2)
  | _, _, .caseSum e l r, h =>
      .caseSum (liftPureAtomicExpr e h.1) (liftPureAtomicExpr l h.2.1) (liftPureAtomicExpr r h.2.2)
  | _, _, .letE a b, h => .letE (liftPureAtomicExpr a h.1) (liftPureAtomicExpr b h.2)
  | _, _, .op (Sum.inl o) a, h => liftPureAtomicOp o (liftPureAtomicExpr a h.2)
  | _, _, .op (Sum.inr _) _, h => nomatch h.1
  | _, _, .nil, _ => .nil
  | _, _, .cons x xs, h => .cons (liftPureAtomicExpr x h.1) (liftPureAtomicExpr xs h.2)
  | _, _, .len xs, h => .len (liftPureAtomicExpr xs h)
  | _, _, .take n xs, h => .take (liftPureAtomicExpr n h.1) (liftPureAtomicExpr xs h.2)
  | _, _, .appendL K a b, h => .appendL K (liftPureAtomicExpr a h.1) (liftPureAtomicExpr b h.2)
  | _, _, .findB K l p, h => .findB K (liftPureAtomicExpr l h.1) (liftPureAtomicExpr p h.2)
  | _, _, .anyB K l p, h => .anyB K (liftPureAtomicExpr l h.1) (liftPureAtomicExpr p h.2)
  | _, _, .mapB K l f, h => .mapB K (liftPureAtomicExpr l h.1) (liftPureAtomicExpr f h.2)
  | _, _, .foldrB K l z f, h =>
      .foldrB K (liftPureAtomicExpr l h.1) (liftPureAtomicExpr z h.2.1)
        (liftPureAtomicExpr f h.2.2)
  | _, _, .tconst d, h => .tconst (liftPureAtomicExpr d h)
  | _, _, .tget m i, h => .tget (liftPureAtomicExpr m h.1) (liftPureAtomicExpr i h.2)
  | _, _, .tset m i v, h =>
      .tset (liftPureAtomicExpr m h.1) (liftPureAtomicExpr i h.2.1) (liftPureAtomicExpr v h.2.2)

private theorem pureifyExpr_castExprTy {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t u : Ty (atomicSig ℓ Pt)} (h : t = u)
    (e : Expr (atomicE2EOps ℓ P C K decT encT) Γ t)
    (h₁ : ExprOps IsPureE2EOp (castExprTy h e)) (h₂ : ExprOps IsPureE2EOp e) :
    pureifyExpr (castExprTy h e) h₁ = castExprTy h (pureifyExpr e h₂) := by
  cases h; rfl

private theorem cast_mkPureOp_eq {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Δ : List (Ty (atomicSig ℓ Pt))} (o : E2EPureOp)
    (x : Expr (atomicPureOps ℓ Pt) Δ (liftTy (Pt := Pt) (o.dom ℓ))) :
    castExprTy (liftE2EOp_cod (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      (Sum.inl o : (e2eOps ℓ P C K decT encT).Op))
      (mkPureOp (liftPureOp o)
        (castExprTy (liftE2EOp_dom (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT)
          (encT := encT) (Sum.inl o : (e2eOps ℓ P C K decT encT).Op)).symm x)) =
      liftPureAtomicOp o x := by
  cases o <;>
    (dsimp only [liftPureAtomicOp, liftPureOp]
     exact (castExprTy_eq_self _ _).trans (congrArg (mkPureOp _) (castExprTy_eq_self _ _)))

private theorem pureifyExpr_liftE2E_op {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))} (o : E2EPureOp)
    (a : Expr (e2eOps ℓ P C K decT encT) Γ (o.dom ℓ))
    (hpa : ExprOps IsInlE2EOp a)
    (hp' : ExprOps IsPureE2EOp (liftE2EExpr (Pt := Pt)
      (@Expr.op (e2eSig ℓ) (e2eOps ℓ P C K decT encT) Γ (Sum.inl o) a)))
    (ih : pureifyExpr (liftE2EExpr (Pt := Pt) a) (isPure_liftE2E a hpa) =
      liftPureAtomicExpr (Pt := Pt) a hpa) :
    pureifyExpr (liftE2EExpr (Pt := Pt)
      (@Expr.op (e2eSig ℓ) (e2eOps ℓ P C K decT encT) Γ (Sum.inl o) a)) hp' =
      liftPureAtomicOp o (liftPureAtomicExpr (Pt := Pt) a hpa) := by
  let oE : (e2eOps ℓ P C K decT encT).Op := Sum.inl o
  have hpInnerArg : ExprOps IsPureE2EOp
      (castExprTy (liftE2EOp_dom (Pt := Pt) oE).symm (liftE2EExpr (Pt := Pt) a)) :=
    (exprOps_castExprTy _ _).2 (isPure_liftE2E a hpa)
  have hpOp : ExprOps IsPureE2EOp
      (@Expr.op (atomicSig ℓ Pt) (atomicE2EOps ℓ P C K decT encT) (liftCtx (Pt := Pt) Γ)
        (liftE2EOp (Pt := Pt) oE)
        (castExprTy (liftE2EOp_dom (Pt := Pt) oE).symm (liftE2EExpr (Pt := Pt) a))) :=
    ⟨trivial, hpInnerArg⟩
  have h1 : pureifyExpr (liftE2EExpr (Pt := Pt)
      (@Expr.op (e2eSig ℓ) (e2eOps ℓ P C K decT encT) Γ oE a)) hp' =
      castExprTy (liftE2EOp_cod (Pt := Pt) oE)
        (mkPureOp (liftPureOp o)
          (pureifyExpr (castExprTy (liftE2EOp_dom (Pt := Pt) oE).symm (liftE2EExpr (Pt := Pt) a))
            hpInnerArg)) :=
    pureifyExpr_castExprTy (liftE2EOp_cod (Pt := Pt) oE) _ hp' hpOp
  have h2 : pureifyExpr (castExprTy (liftE2EOp_dom (Pt := Pt) oE).symm (liftE2EExpr (Pt := Pt) a))
      hpInnerArg =
      castExprTy (liftE2EOp_dom (Pt := Pt) oE).symm (liftPureAtomicExpr (Pt := Pt) a hpa) :=
    (pureifyExpr_castExprTy (liftE2EOp_dom (Pt := Pt) oE).symm (liftE2EExpr (Pt := Pt) a)
      hpInnerArg (isPure_liftE2E a hpa)).trans
      (congrArg (castExprTy (liftE2EOp_dom (Pt := Pt) oE).symm) ih)
  exact (h1.trans (congrArg
    (fun z => castExprTy (liftE2EOp_cod (Pt := Pt) oE) (mkPureOp (liftPureOp o) z)) h2)).trans
    (cast_mkPureOp_eq o (liftPureAtomicExpr (Pt := Pt) a hpa))

/-- Exact equality `pureifyExpr (liftE2EExpr e) _ = liftPureAtomicExpr e hp` (eliminating all
`castExprTy` casts before `aExpr` runs). -/
theorem pureifyExpr_liftE2EExpr {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
      (e : Expr (e2eOps ℓ P C K decT encT) Γ t) (hp : ExprOps IsInlE2EOp e)
      (hp' : ExprOps IsPureE2EOp (liftE2EExpr (Pt := Pt) e)),
      pureifyExpr (liftE2EExpr (Pt := Pt) e) hp' = liftPureAtomicExpr (Pt := Pt) e hp := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => intro _ _; rfl
  | op o a iha =>
      rcases o with o | _
      · intro hp hp'
        exact pureifyExpr_liftE2E_op o a hp.2 hp' (iha hp.2 (isPure_liftE2E a hp.2))
      · intro hp _
        exact nomatch hp.1
  | mulK k _ iha => intro hp hp'; exact congrArg (Expr.mulK k) (iha hp hp')
  | divK k _ iha => intro hp hp'; exact congrArg (Expr.divK k) (iha hp hp')
  | modK k _ iha => intro hp hp'; exact congrArg (Expr.modK k) (iha hp hp')
  | not _ iha => intro hp hp'; exact congrArg Expr.not (iha hp hp')
  | fst _ iha => intro hp hp'; exact congrArg Expr.fst (iha hp hp')
  | snd _ iha => intro hp hp'; exact congrArg Expr.snd (iha hp hp')
  | inl _ iha => intro hp hp'; exact congrArg Expr.inl (iha hp hp')
  | inr _ iha => intro hp hp'; exact congrArg Expr.inr (iha hp hp')
  | some _ iha => intro hp hp'; exact congrArg Expr.some (iha hp hp')
  | len _ iha => intro hp hp'; exact congrArg Expr.len (iha hp hp')
  | tconst _ iha => intro hp hp'; exact congrArg Expr.tconst (iha hp hp')
  | add _ _ iha ihb =>
      intro hp hp'; exact congrArg₂ Expr.add (iha hp.1 hp'.1) (ihb hp.2 hp'.2)
  | sub _ _ iha ihb =>
      intro hp hp'; exact congrArg₂ Expr.sub (iha hp.1 hp'.1) (ihb hp.2 hp'.2)
  | lt _ _ iha ihb =>
      intro hp hp'; exact congrArg₂ Expr.lt (iha hp.1 hp'.1) (ihb hp.2 hp'.2)
  | eqN _ _ iha ihb =>
      intro hp hp'; exact congrArg₂ Expr.eqN (iha hp.1 hp'.1) (ihb hp.2 hp'.2)
  | and _ _ iha ihb =>
      intro hp hp'; exact congrArg₂ Expr.and (iha hp.1 hp'.1) (ihb hp.2 hp'.2)
  | pair _ _ iha ihb =>
      intro hp hp'; exact congrArg₂ Expr.pair (iha hp.1 hp'.1) (ihb hp.2 hp'.2)
  | cons _ _ iha ihb =>
      intro hp hp'; exact congrArg₂ Expr.cons (iha hp.1 hp'.1) (ihb hp.2 hp'.2)
  | take _ _ iha ihb =>
      intro hp hp'; exact congrArg₂ Expr.take (iha hp.1 hp'.1) (ihb hp.2 hp'.2)
  | appendL K _ _ iha ihb =>
      intro hp hp'; exact congrArg₂ (Expr.appendL K) (iha hp.1 hp'.1) (ihb hp.2 hp'.2)
  | findB K _ _ iha ihb =>
      intro hp hp'; exact congrArg₂ (Expr.findB K) (iha hp.1 hp'.1) (ihb hp.2 hp'.2)
  | anyB K _ _ iha ihb =>
      intro hp hp'; exact congrArg₂ (Expr.anyB K) (iha hp.1 hp'.1) (ihb hp.2 hp'.2)
  | mapB K _ _ iha ihb =>
      intro hp hp'; exact congrArg₂ (Expr.mapB K) (iha hp.1 hp'.1) (ihb hp.2 hp'.2)
  | tget _ _ iha ihb =>
      intro hp hp'; exact congrArg₂ Expr.tget (iha hp.1 hp'.1) (ihb hp.2 hp'.2)
  | letE _ _ iha ihb =>
      intro hp hp'; exact congrArg₂ Expr.letE (iha hp.1 hp'.1) (ihb hp.2 hp'.2)
  | ite _ _ _ iha ihb ihc =>
      intro hp hp'
      exact congrArg (fun x => Expr.ite x _ _) (iha hp.1 hp'.1) |>.trans
        (congrArg₂ (Expr.ite _) (ihb hp.2.1 hp'.2.1) (ihc hp.2.2 hp'.2.2))
  | caseOpt _ _ _ iha ihb ihc =>
      intro hp hp'
      exact congrArg (fun x => Expr.caseOpt x _ _) (iha hp.1 hp'.1) |>.trans
        (congrArg₂ (Expr.caseOpt _) (ihb hp.2.1 hp'.2.1) (ihc hp.2.2 hp'.2.2))
  | caseSum _ _ _ iha ihb ihc =>
      intro hp hp'
      exact congrArg (fun x => Expr.caseSum x _ _) (iha hp.1 hp'.1) |>.trans
        (congrArg₂ (Expr.caseSum _) (ihb hp.2.1 hp'.2.1) (ihc hp.2.2 hp'.2.2))
  | foldrB K _ _ _ iha ihb ihc =>
      intro hp hp'
      exact congrArg (fun x => Expr.foldrB K x _ _) (iha hp.1 hp'.1) |>.trans
        (congrArg₂ (Expr.foldrB K _) (ihb hp.2.1 hp'.2.1) (ihc hp.2.2 hp'.2.2))
  | tset _ _ _ iha ihb ihc =>
      intro hp hp'
      exact congrArg (fun x => Expr.tset x _ _) (iha hp.1 hp'.1) |>.trans
        (congrArg₂ (Expr.tset _) (ihb hp.2.1 hp'.2.1) (ihc hp.2.2 hp'.2.2))

/-- 1-shot `KEOK` combinator for pure `e2eOps` expressions lifted via `liftE2EExpr`, walking the
cast-free `liftPureAtomicExpr e hp` directly in `aExpr`. -/
theorem KEOK.liftPure_aExpr_cost {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w)
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    (L G Nb K C : ℕ) (H : OpHooks (atomicPureOps ℓ Pt)) (hH : H.Sound (aEnc ℓ Pt))
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop} (ε : AEnv (liftCtx (Pt := Pt) Γ))
    (e : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t)
    (hp : ExprOps IsInlE2EOp e)
    {Q : Env (liftCtx (Pt := Pt) Γ) → (liftTy (Pt := Pt) t).denote → Prop} {B : ℕ}
    (henv : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → EnvSat (aEnc ℓ Pt) ε ρ)
    (hok : (aExpr w (compPureGateHooks w L G Nb K H) ε (liftPureAtomicExpr (Pt := Pt) e hp)).2)
    (hcw : ExprOps
      (fun o => HaltedCompPureKit.compPureCw ℓ Pt L G Nb K o ≤ C * (atomicPureOps ℓ Pt).cost o)
      (liftPureAtomicExpr (Pt := Pt) e hp))
    (hcost : C * e.cost ≤ B)
    (hpost : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      Sat (aEnc ℓ Pt) (liftTy (Pt := Pt) t)
        (aExpr w (compPureGateHooks w L G Nb K H) ε (liftPureAtomicExpr (Pt := Pt) e hp)).1
        ((liftPureAtomicExpr (Pt := Pt) e hp).eval ρ) →
      Q ρ ((liftE2EExpr (Pt := Pt) e).eval ρ)) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr (Pt := Pt) e) Q B := by
  have hp' := isPure_liftE2E (Pt := Pt) e hp
  have heq := pureifyExpr_liftE2EExpr (Pt := Pt) e hp hp'
  refine KEOK.pure_aExpr_cost hWin L G Nb K C H hH ε (liftE2EExpr (Pt := Pt) e) hp' henv
    (by rw [heq]; exact hok)
    (by rw [heq]; exact hcw)
    (by rw [liftE2EExpr_cost]; exact hcost)
    (fun ρ hp0 hρ hs => by
      rw [heq] at hs
      have hev : (liftPureAtomicExpr (Pt := Pt) e hp).eval ρ =
          (liftE2EExpr (Pt := Pt) e).eval ρ := by
        rw [← heq]
        exact pureifyExpr_eval (liftE2EExpr (Pt := Pt) e) hp' ρ
      rw [← hev] at hs
      exact hpost ρ hp0 hρ hs)

/-! ### Renaming Commutation (`renExpr`, `renComp`, `lowerKindE`, `lowerKindC`) -/

private theorem liftRen_comp {S₀ : Sig} {Γ Δ Ξ : List (Ty S₀)} {a : Ty S₀}
    (f : ∀ ⦃u⦄, Var Γ u → Var Δ u) (g : ∀ ⦃u⦄, Var Δ u → Var Ξ u) :
    (fun ⦃_⦄ (v : Var (a :: Γ) _) => liftRen g (liftRen f v)) =
      liftRen (fun ⦃_⦄ v => g (f v)) := by
  funext _ v; cases v <;> rfl

private theorem expr_renameM_congr {S₀ : Sig} {O : Ops S₀} :
    ∀ {Γ Δ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t)
      {f g : ∀ ⦃u⦄, Var Γ u → Var Δ u},
      (∀ ⦃u⦄ (v : Var Γ u), f v = g v) → e.renameM f = e.renameM g := by
  intro Γ Δ t e f g hfg
  have h : f = g := by funext u v; exact hfg v
  subst h; rfl

private theorem expr_renameM_renameM {S₀ : Sig} {O : Ops S₀} :
    ∀ {Γ Δ Ξ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t)
      (f : ∀ ⦃u⦄, Var Γ u → Var Δ u) (g : ∀ ⦃u⦄, Var Δ u → Var Ξ u),
      (e.renameM f).renameM g = e.renameM (fun ⦃_⦄ v => g (f v)) := by
  intro Γ Δ Ξ t e
  induction e generalizing Δ Ξ with
  | var _ | unit | bool _ | nat _ | none | nil => intro _ _; rfl
  | op o a iha => intro f g; exact congrArg (Expr.op o) (iha f g)
  | mulK k a iha => intro f g; exact congrArg (Expr.mulK k) (iha f g)
  | divK k a iha => intro f g; exact congrArg (Expr.divK k) (iha f g)
  | modK k a iha => intro f g; exact congrArg (Expr.modK k) (iha f g)
  | not a iha => intro f g; exact congrArg Expr.not (iha f g)
  | fst a iha => intro f g; exact congrArg Expr.fst (iha f g)
  | snd a iha => intro f g; exact congrArg Expr.snd (iha f g)
  | inl a iha => intro f g; exact congrArg Expr.inl (iha f g)
  | inr a iha => intro f g; exact congrArg Expr.inr (iha f g)
  | some a iha => intro f g; exact congrArg Expr.some (iha f g)
  | len a iha => intro f g; exact congrArg Expr.len (iha f g)
  | tconst a iha => intro f g; exact congrArg Expr.tconst (iha f g)
  | add a b iha ihb => intro f g; exact congrArg₂ Expr.add (iha f g) (ihb f g)
  | sub a b iha ihb => intro f g; exact congrArg₂ Expr.sub (iha f g) (ihb f g)
  | lt a b iha ihb => intro f g; exact congrArg₂ Expr.lt (iha f g) (ihb f g)
  | eqN a b iha ihb => intro f g; exact congrArg₂ Expr.eqN (iha f g) (ihb f g)
  | and a b iha ihb => intro f g; exact congrArg₂ Expr.and (iha f g) (ihb f g)
  | pair a b iha ihb => intro f g; exact congrArg₂ Expr.pair (iha f g) (ihb f g)
  | cons a b iha ihb => intro f g; exact congrArg₂ Expr.cons (iha f g) (ihb f g)
  | take a b iha ihb => intro f g; exact congrArg₂ Expr.take (iha f g) (ihb f g)
  | appendL K a b iha ihb => intro f g; exact congrArg₂ (Expr.appendL K) (iha f g) (ihb f g)
  | tget a b iha ihb => intro f g; exact congrArg₂ Expr.tget (iha f g) (ihb f g)
  | letE a b iha ihb =>
      intro f g
      exact congrArg₂ Expr.letE (iha f g) ((ihb (liftRen f) (liftRen g)).trans
        (by rw [liftRen_comp]))
  | findB K a b iha ihb =>
      intro f g
      exact congrArg₂ (Expr.findB K) (iha f g) ((ihb (liftRen f) (liftRen g)).trans
        (by rw [liftRen_comp]))
  | anyB K a b iha ihb =>
      intro f g
      exact congrArg₂ (Expr.anyB K) (iha f g) ((ihb (liftRen f) (liftRen g)).trans
        (by rw [liftRen_comp]))
  | mapB K a b iha ihb =>
      intro f g
      exact congrArg₂ (Expr.mapB K) (iha f g) ((ihb (liftRen f) (liftRen g)).trans
        (by rw [liftRen_comp]))
  | ite a b c iha ihb ihc =>
      intro f g
      exact (congrArg (fun x => Expr.ite x _ _) (iha f g)).trans
        (congrArg₂ (Expr.ite _) (ihb f g) (ihc f g))
  | tset a b c iha ihb ihc =>
      intro f g
      exact (congrArg (fun x => Expr.tset x _ _) (iha f g)).trans
        (congrArg₂ (Expr.tset _) (ihb f g) (ihc f g))
  | caseOpt a b c iha ihb ihc =>
      intro f g
      exact (congrArg (fun x => Expr.caseOpt x _ _) (iha f g)).trans
        (congrArg₂ (Expr.caseOpt _) (ihb f g) ((ihc (liftRen f) (liftRen g)).trans
          (by rw [liftRen_comp])))
  | caseSum a b c iha ihb ihc =>
      intro f g
      exact (congrArg (fun x => Expr.caseSum x _ _) (iha f g)).trans
        (congrArg₂ (Expr.caseSum _)
          ((ihb (liftRen f) (liftRen g)).trans (by rw [liftRen_comp]))
          ((ihc (liftRen f) (liftRen g)).trans (by rw [liftRen_comp])))
  | foldrB K a b c iha ihb ihc =>
      intro f g
      exact (congrArg (fun x => Expr.foldrB K x _ _) (iha f g)).trans
        (congrArg₂ (Expr.foldrB K _) (ihb f g)
          ((ihc (liftRen (liftRen f)) (liftRen (liftRen g))).trans
            (by rw [liftRen_comp, liftRen_comp])))

private theorem comp_renameM_renameM {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} :
    ∀ {Γ Δ Ξ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t)
      (f : ∀ ⦃u⦄, Var Γ u → Var Δ u) (g : ∀ ⦃u⦄, Var Δ u → Var Ξ u),
      (c.renameM f).renameM g = c.renameM (fun ⦃_⦄ v => g (f v)) := by
  intro Γ Δ Ξ t c
  induction c generalizing Δ Ξ with
  | ret e => intro f g; exact congrArg Comp.ret (expr_renameM_renameM e f g)
  | sample s e => intro f g; exact congrArg (Comp.sample s) (expr_renameM_renameM e f g)
  | query q e => intro f g; exact congrArg (Comp.query q) (expr_renameM_renameM e f g)
  | bind c k ihc ihk =>
      intro f g
      exact congrArg₂ Comp.bind (ihc f g) ((ihk (liftRen f) (liftRen g)).trans
        (by rw [liftRen_comp]))
  | ite b c d ihc ihd =>
      intro f g
      exact (congrArg (fun x => Comp.ite x _ _) (expr_renameM_renameM b f g)).trans
        (congrArg₂ (Comp.ite _) (ihc f g) (ihd f g))
  | caseOpt e n s ihn ihs =>
      intro f g
      exact (congrArg (fun x => Comp.caseOpt x _ _) (expr_renameM_renameM e f g)).trans
        (congrArg₂ (Comp.caseOpt _) (ihn f g) ((ihs (liftRen f) (liftRen g)).trans
          (by rw [liftRen_comp])))
  | caseSum e l r ihl ihr =>
      intro f g
      exact (congrArg (fun x => Comp.caseSum x _ _) (expr_renameM_renameM e f g)).trans
        (congrArg₂ (Comp.caseSum _)
          ((ihl (liftRen f) (liftRen g)).trans (by rw [liftRen_comp]))
          ((ihr (liftRen f) (liftRen g)).trans (by rw [liftRen_comp])))
  | iter n e body ihb =>
      intro f g
      exact congrArg₂ (Comp.iter n) (expr_renameM_renameM e f g)
        ((ihb (liftRen f) (liftRen g)).trans (by rw [liftRen_comp]))
  | findM K l p ihp =>
      intro f g
      exact congrArg₂ (Comp.findM K) (expr_renameM_renameM l f g)
        ((ihp (liftRen f) (liftRen g)).trans (by rw [liftRen_comp]))
  | anyM K l p ihp =>
      intro f g
      exact congrArg₂ (Comp.anyM K) (expr_renameM_renameM l f g)
        ((ihp (liftRen f) (liftRen g)).trans (by rw [liftRen_comp]))
  | mapM K l body ihb =>
      intro f g
      exact congrArg₂ (Comp.mapM K) (expr_renameM_renameM l f g)
        ((ihb (liftRen f) (liftRen g)).trans (by rw [liftRen_comp]))
  | consumeFirstM K l p mk ihp =>
      intro f g
      exact (congrArg (fun x => Comp.consumeFirstM K x _ _) (expr_renameM_renameM l f g)).trans
        (congrArg₂ (Comp.consumeFirstM K _)
          ((ihp (liftRen f) (liftRen g)).trans (by rw [liftRen_comp]))
          ((expr_renameM_renameM mk (liftRen f) (liftRen g)).trans (by rw [liftRen_comp])))
  | foldM K l z body ihb =>
      intro f g
      exact (congrArg (fun x => Comp.foldM K x _ _) (expr_renameM_renameM l f g)).trans
        (congrArg₂ (Comp.foldM K _) (expr_renameM_renameM z f g)
          ((ihb (liftRen (liftRen f)) (liftRen (liftRen g))).trans
            (by rw [liftRen_comp, liftRen_comp])))

private theorem bridgeLiftRen_eq {S₀ : Sig} {Γ Δ : List (Ty S₀)} {a : Ty S₀}
    (f : ∀ {u}, Var Γ u → Var Δ u) :
    (fun ⦃_⦄ (v : Var (a :: Γ) _) =>
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftRen f v) =
      liftRen (fun ⦃_⦄ v => f v) := by
  funext _ v; cases v <;> rfl

theorem renExpr_eq_renameM {S₀ : Sig} {O : Ops S₀} :
    ∀ {Γ Δ : List (Ty S₀)} {t : Ty S₀} (f : ∀ {u}, Var Γ u → Var Δ u) (e : Expr O Γ t),
      renExpr f e = e.renameM (fun ⦃_⦄ v => f v) := by
  intro Γ Δ t f e
  let bLift := @Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftRen S₀
  induction e generalizing Δ with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o a iha => exact congrArg (Expr.op o) (iha f)
  | mulK k a iha => exact congrArg (Expr.mulK k) (iha f)
  | divK k a iha => exact congrArg (Expr.divK k) (iha f)
  | modK k a iha => exact congrArg (Expr.modK k) (iha f)
  | not a iha => exact congrArg Expr.not (iha f)
  | fst a iha => exact congrArg Expr.fst (iha f)
  | snd a iha => exact congrArg Expr.snd (iha f)
  | inl a iha => exact congrArg Expr.inl (iha f)
  | inr a iha => exact congrArg Expr.inr (iha f)
  | some a iha => exact congrArg Expr.some (iha f)
  | len a iha => exact congrArg Expr.len (iha f)
  | tconst a iha => exact congrArg Expr.tconst (iha f)
  | add a b iha ihb => exact congrArg₂ Expr.add (iha f) (ihb f)
  | sub a b iha ihb => exact congrArg₂ Expr.sub (iha f) (ihb f)
  | lt a b iha ihb => exact congrArg₂ Expr.lt (iha f) (ihb f)
  | eqN a b iha ihb => exact congrArg₂ Expr.eqN (iha f) (ihb f)
  | and a b iha ihb => exact congrArg₂ Expr.and (iha f) (ihb f)
  | pair a b iha ihb => exact congrArg₂ Expr.pair (iha f) (ihb f)
  | cons a b iha ihb => exact congrArg₂ Expr.cons (iha f) (ihb f)
  | take a b iha ihb => exact congrArg₂ Expr.take (iha f) (ihb f)
  | appendL K a b iha ihb => exact congrArg₂ (Expr.appendL K) (iha f) (ihb f)
  | tget a b iha ihb => exact congrArg₂ Expr.tget (iha f) (ihb f)
  | letE a b iha ihb =>
      exact congrArg₂ Expr.letE (iha f) ((ihb (bLift f)).trans (by rw [bridgeLiftRen_eq]))
  | findB K a b iha ihb =>
      exact congrArg₂ (Expr.findB K) (iha f) ((ihb (bLift f)).trans (by rw [bridgeLiftRen_eq]))
  | anyB K a b iha ihb =>
      exact congrArg₂ (Expr.anyB K) (iha f) ((ihb (bLift f)).trans (by rw [bridgeLiftRen_eq]))
  | mapB K a b iha ihb =>
      exact congrArg₂ (Expr.mapB K) (iha f) ((ihb (bLift f)).trans (by rw [bridgeLiftRen_eq]))
  | ite a b c iha ihb ihc =>
      exact (congrArg (fun x => Expr.ite x _ _) (iha f)).trans
        (congrArg₂ (Expr.ite _) (ihb f) (ihc f))
  | tset a b c iha ihb ihc =>
      exact (congrArg (fun x => Expr.tset x _ _) (iha f)).trans
        (congrArg₂ (Expr.tset _) (ihb f) (ihc f))
  | caseOpt a b c iha ihb ihc =>
      exact (congrArg (fun x => Expr.caseOpt x _ _) (iha f)).trans
        (congrArg₂ (Expr.caseOpt _) (ihb f) ((ihc (bLift f)).trans (by rw [bridgeLiftRen_eq])))
  | caseSum a b c iha ihb ihc =>
      exact (congrArg (fun x => Expr.caseSum x _ _) (iha f)).trans
        (congrArg₂ (Expr.caseSum _)
          ((ihb (bLift f)).trans (by rw [bridgeLiftRen_eq]))
          ((ihc (bLift f)).trans (by rw [bridgeLiftRen_eq])))
  | foldrB K a b c iha ihb ihc =>
      exact (congrArg (fun x => Expr.foldrB K x _ _) (iha f)).trans
        (congrArg₂ (Expr.foldrB K _) (ihb f)
          ((ihc (bLift (bLift f))).trans (by rw [bridgeLiftRen_eq, bridgeLiftRen_eq])))

theorem renComp_eq_renameM {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T} :
    ∀ {Γ Δ : List (Ty S₀)} {t : Ty S₀} (f : ∀ {u}, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      renComp f c = c.renameM (fun ⦃_⦄ v => f v) := by
  intro Γ Δ t f c
  let bLift := @Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftRen S₀
  induction c generalizing Δ with
  | ret e => exact congrArg Comp.ret (renExpr_eq_renameM f e)
  | sample s e => exact congrArg (Comp.sample s) (renExpr_eq_renameM f e)
  | query q e => exact congrArg (Comp.query q) (renExpr_eq_renameM f e)
  | bind c k ihc ihk =>
      exact congrArg₂ Comp.bind (ihc f) ((ihk (bLift f)).trans (by rw [bridgeLiftRen_eq]))
  | ite b c d ihc ihd =>
      exact (congrArg (fun x => Comp.ite x _ _) (renExpr_eq_renameM f b)).trans
        (congrArg₂ (Comp.ite _) (ihc f) (ihd f))
  | caseOpt e n s ihn ihs =>
      exact (congrArg (fun x => Comp.caseOpt x _ _) (renExpr_eq_renameM f e)).trans
        (congrArg₂ (Comp.caseOpt _) (ihn f) ((ihs (bLift f)).trans (by rw [bridgeLiftRen_eq])))
  | caseSum e l r ihl ihr =>
      exact (congrArg (fun x => Comp.caseSum x _ _) (renExpr_eq_renameM f e)).trans
        (congrArg₂ (Comp.caseSum _)
          ((ihl (bLift f)).trans (by rw [bridgeLiftRen_eq]))
          ((ihr (bLift f)).trans (by rw [bridgeLiftRen_eq])))
  | iter n e body ihb =>
      exact congrArg₂ (Comp.iter n) (renExpr_eq_renameM f e)
        ((ihb (bLift f)).trans (by rw [bridgeLiftRen_eq]))
  | findM K l p ihp =>
      exact congrArg₂ (Comp.findM K) (renExpr_eq_renameM f l)
        ((ihp (bLift f)).trans (by rw [bridgeLiftRen_eq]))
  | anyM K l p ihp =>
      exact congrArg₂ (Comp.anyM K) (renExpr_eq_renameM f l)
        ((ihp (bLift f)).trans (by rw [bridgeLiftRen_eq]))
  | mapM K l body ihb =>
      exact congrArg₂ (Comp.mapM K) (renExpr_eq_renameM f l)
        ((ihb (bLift f)).trans (by rw [bridgeLiftRen_eq]))
  | consumeFirstM K l p mk ihp =>
      exact (congrArg (fun x => Comp.consumeFirstM K x _ _) (renExpr_eq_renameM f l)).trans
        (congrArg₂ (Comp.consumeFirstM K _)
          ((ihp (bLift f)).trans (by rw [bridgeLiftRen_eq]))
          ((renExpr_eq_renameM (bLift f) mk).trans (by rw [bridgeLiftRen_eq])))
  | foldM K l z body ihb =>
      exact (congrArg (fun x => Comp.foldM K x _ _) (renExpr_eq_renameM f l)).trans
        (congrArg₂ (Comp.foldM K _) (renExpr_eq_renameM f z)
          ((ihb (bLift (bLift f))).trans (by rw [bridgeLiftRen_eq, bridgeLiftRen_eq])))

private theorem qFree_renameM {S₀ : Sig} {O : Ops S₀} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') :
    ∀ {Γ Δ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u),
      qFree tbl (e.renameM ξ) = qFree tbl e := by
  intro Γ Δ t e
  induction e generalizing Δ with
  | var _ | unit | bool _ | nat _ | none | nil => intro _; rfl
  | op o a iha => intro ξ; dsimp only [Expr.renameM, qFree]; rw [iha ξ]
  | mulK _ a iha | divK _ a iha | modK _ a iha | not a iha | fst a iha | snd a iha
  | inl a iha | inr a iha | some a iha | len a iha | tconst a iha => intro ξ; exact iha ξ
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
  | tget a b iha ihb =>
      intro ξ; dsimp only [Expr.renameM, qFree]; rw [iha ξ, ihb ξ]
  | letE a b iha ihb | findB _ a b iha ihb | anyB _ a b iha ihb | mapB _ a b iha ihb =>
      intro ξ; dsimp only [Expr.renameM, qFree]; rw [iha ξ, ihb (liftRen ξ)]
  | ite a b c iha ihb ihc | tset a b c iha ihb ihc =>
      intro ξ; dsimp only [Expr.renameM, qFree]; rw [iha ξ, ihb ξ, ihc ξ]
  | caseOpt a b c iha ihb ihc =>
      intro ξ; dsimp only [Expr.renameM, qFree]; rw [iha ξ, ihb ξ, ihc (liftRen ξ)]
  | caseSum a b c iha ihb ihc =>
      intro ξ; dsimp only [Expr.renameM, qFree]; rw [iha ξ, ihb (liftRen ξ), ihc (liftRen ξ)]
  | foldrB _ a b c iha ihb ihc =>
      intro ξ; dsimp only [Expr.renameM, qFree]; rw [iha ξ, ihb ξ, ihc (liftRen (liftRen ξ))]

private theorem wk1_renameM_liftRen {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Γ Δ : List (Ty S₀)} {a t : Ty S₀}
    (c : Comp O I Γ t) (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    (Comp.wk1 (a := a) c).renameM (liftRen ξ) = Comp.wk1 (a := a) (c.renameM ξ) := by
  dsimp only [Comp.wk1]
  rw [comp_renameM_renameM, comp_renameM_renameM]; rfl

private theorem wk2_renameM_liftRen2 {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Γ Δ : List (Ty S₀)} {a b t : Ty S₀}
    (c : Comp O I Γ t) (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    (Comp.wk2 (a := a) (b := b) c).renameM (liftRen (liftRen ξ)) =
      Comp.wk2 (a := a) (b := b) (c.renameM ξ) := by
  dsimp only [Comp.wk2]
  rw [comp_renameM_renameM, comp_renameM_renameM]; rfl

private theorem liftRen_succ_comm {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Γ Δ : List (Ty S₀)} {a b t : Ty S₀}
    (c : Comp O I (a :: Γ) t) (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    (c.renameM (liftRen (fun ⦃_⦄ (v : Var Γ _) => Var.succ (u := b) v))).renameM
      (liftRen (liftRen ξ)) =
    (c.renameM (liftRen ξ)).renameM
      (liftRen (fun ⦃_⦄ (v : Var Δ _) => Var.succ (u := b) v)) := by
  rw [comp_renameM_renameM, comp_renameM_renameM]
  congr 1; funext _ v; cases v <;> rfl

private theorem liftRen_succ3_comm {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Γ Δ : List (Ty S₀)} {a b d e t : Ty S₀}
    (c : Comp O I (a :: Γ) t) (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    (c.renameM (liftRen (fun ⦃_⦄ (v : Var Γ _) =>
        Var.succ (u := b) (Var.succ (u := d) (Var.succ (u := e) v))))).renameM
      (liftRen (liftRen (liftRen (liftRen ξ)))) =
    (c.renameM (liftRen ξ)).renameM
      (liftRen (fun ⦃_⦄ (v : Var Δ _) =>
        Var.succ (u := b) (Var.succ (u := d) (Var.succ (u := e) v)))) := by
  rw [comp_renameM_renameM, comp_renameM_renameM]
  congr 1; funext _ v; cases v <;> rfl

private theorem liftRen2_succ2_comm {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Γ Δ : List (Ty S₀)} {a b d e t : Ty S₀}
    (c : Comp O I (a :: b :: Γ) t) (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    (c.renameM (liftRen (liftRen (fun ⦃_⦄ (v : Var Γ _) =>
        Var.succ (u := d) (Var.succ (u := e) v))))).renameM
      (liftRen (liftRen (liftRen (liftRen ξ)))) =
    (c.renameM (liftRen (liftRen ξ))).renameM
      (liftRen (liftRen (fun ⦃_⦄ (v : Var Δ _) =>
        Var.succ (u := d) (Var.succ (u := e) v)))) := by
  rw [comp_renameM_renameM, comp_renameM_renameM]
  congr 1; funext _ v; rcases v with _ | ⟨_ | v⟩ <;> rfl

private theorem liftRen2_succ3_comm {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Γ Δ : List (Ty S₀)} {a b d e f t : Ty S₀}
    (c : Comp O I (a :: b :: Γ) t) (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    (c.renameM (liftRen (liftRen (fun ⦃_⦄ (v : Var Γ _) =>
        Var.succ (u := d) (Var.succ (u := e) (Var.succ (u := f) v)))))).renameM
      (liftRen (liftRen (liftRen (liftRen (liftRen ξ))))) =
    (c.renameM (liftRen (liftRen ξ))).renameM
      (liftRen (liftRen (fun ⦃_⦄ (v : Var Δ _) =>
        Var.succ (u := d) (Var.succ (u := e) (Var.succ (u := f) v))))) := by
  rw [comp_renameM_renameM, comp_renameM_renameM]
  congr 1; funext _ v; rcases v with _ | ⟨_ | v⟩ <;> rfl

private theorem postE_renameM_eq {S₀ : Sig} {O : Ops S₀} {ι' : Type} {T' : OracleSpec ι'}
    {o : O.Op} (io : OpQ O T' o) {Γ Δ : List (Ty S₀)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    (io.postE Γ).renameM (liftRen (liftRen ξ)) = io.postE Δ := by
  dsimp only [OpQ.postE]
  rw [expr_renameM_renameM]
  refine expr_renameM_congr io.post fun _ v => ?_
  rcases v with _ | ⟨_ | v⟩
  · rfl
  · rfl
  · exact nomatch v

private theorem liftE_renameM {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S₀ T) (E : TEmbed T T') (tbl : OpQTbl O T') :
    ∀ {Γ Δ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u),
      liftE I E tbl (noStbl I) (e.renameM ξ) = (liftE I E tbl (noStbl I) e).renameM ξ := by
  intro Γ Δ t e
  induction e generalizing Δ with
  | var _ | unit | bool _ | nat _ | none | nil => intro _; rfl
  | op o a iha =>
      intro ξ
      dsimp only [Expr.renameM, liftE]
      by_cases ho : (tbl o).isSome = true
      · simp only [ho, ↓reduceDIte, Comp.renameM, Expr.renameM, withOpQ, Sum.elim, liftRen,
          iha ξ, postE_renameM_eq]
      · have hof : (tbl o).isSome = false := Bool.eq_false_iff.2 ho
        simp only [hof, Bool.false_eq_true, ↓reduceDIte, guardQ, qFree, qFree_renameM,
          Bool.not_false, Bool.true_and]
        by_cases hqa : qFree tbl a = true <;>
          simp only [hqa, Bool.false_eq_true, ↓reduceIte, Comp.renameM, Expr.renameM, liftRen, iha ξ]
  | mulK k a iha | divK k a iha | modK k a iha | not a iha | fst a iha | snd a iha
  | inl a iha | inr a iha | some a iha | len a iha | tconst a iha =>
      intro ξ
      simp only [Expr.renameM, liftE, guardQ, qFree, qFree_renameM]
      by_cases hqa : qFree tbl a = true <;>
        simp only [hqa, Bool.false_eq_true, ↓reduceIte, Comp.renameM, Expr.renameM, liftRen, iha ξ]
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
  | tget a b iha ihb =>
      intro ξ
      simp only [Expr.renameM, liftE, guardQ, qFree, qFree_renameM]
      by_cases hqab : (qFree tbl a && qFree tbl b) = true <;>
        simp only [hqab, Bool.false_eq_true, ↓reduceIte, Comp.renameM, Expr.renameM, liftRen,
          iha ξ, ihb ξ, wk1_renameM_liftRen]
  | letE a b iha ihb =>
      intro ξ
      simp only [Expr.renameM, liftE, guardQ, qFree, qFree_renameM]
      by_cases hqab : (qFree tbl a && qFree tbl b) = true <;>
        simp only [hqab, Bool.false_eq_true, ↓reduceIte, Comp.renameM, Expr.renameM,
          iha ξ, ihb (liftRen ξ)]
  | ite c a b ihc iha ihb =>
      intro ξ
      simp only [Expr.renameM, liftE, guardQ, qFree, qFree_renameM]
      by_cases hq : (qFree tbl c && qFree tbl a && qFree tbl b) = true <;>
        simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.renameM, Expr.renameM, liftRen,
          ihc ξ, iha ξ, ihb ξ, wk1_renameM_liftRen]
  | caseOpt e n s ihe ihn ihs =>
      intro ξ
      simp only [Expr.renameM, liftE, guardQ, qFree, qFree_renameM]
      by_cases hq : (qFree tbl e && qFree tbl n && qFree tbl s) = true <;>
        simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.renameM, Expr.renameM, liftRen,
          ihe ξ, ihn ξ, ihs (liftRen ξ), wk1_renameM_liftRen, liftRen_succ_comm]
  | caseSum e l r ihe ihl ihr =>
      intro ξ
      simp only [Expr.renameM, liftE, guardQ, qFree, qFree_renameM]
      by_cases hq : (qFree tbl e && qFree tbl l && qFree tbl r) = true <;>
        simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.renameM, Expr.renameM, liftRen,
          ihe ξ, ihl (liftRen ξ), ihr (liftRen ξ), liftRen_succ_comm]
  | findB K l p ihl ihp =>
      intro ξ
      simp only [Expr.renameM, liftE, guardQ, qFree, qFree_renameM]
      by_cases hq : (qFree tbl l && qFree tbl p) = true <;>
        simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.renameM, Expr.renameM, liftRen,
          ihl ξ, ihp (liftRen ξ), liftRen_succ_comm]
  | anyB K l p ihl ihp =>
      intro ξ
      simp only [Expr.renameM, liftE, guardQ, qFree, qFree_renameM]
      by_cases hq : (qFree tbl l && qFree tbl p) = true <;>
        simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.renameM, Expr.renameM, liftRen,
          ihl ξ, ihp (liftRen ξ), liftRen_succ_comm]
  | mapB K l f ihl ihf =>
      intro ξ
      simp only [Expr.renameM, liftE, guardQ, qFree, qFree_renameM]
      by_cases hq : (qFree tbl l && qFree tbl f) = true <;>
        simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.renameM, Expr.renameM, liftRen,
          ihl ξ, ihf (liftRen ξ), liftRen_succ_comm]
  | foldrB K l z f ihl ihz ihf =>
      intro ξ
      simp only [Expr.renameM, liftE, guardQ, qFree, qFree_renameM]
      by_cases hq : (qFree tbl l && qFree tbl z && qFree tbl f) = true <;>
        simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.renameM, Expr.renameM, liftRen,
          ihl ξ, ihz ξ, ihf (liftRen (liftRen ξ)), wk2_renameM_liftRen2, liftRen2_succ3_comm]
  | tset m i a ihm ihi iha =>
      intro ξ
      simp only [Expr.renameM, liftE, guardQ, qFree, qFree_renameM]
      by_cases hq : (qFree tbl m && qFree tbl i && qFree tbl a) = true <;>
        simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.renameM, Expr.renameM, liftRen,
          ihm ξ, ihi ξ, iha ξ, wk1_renameM_liftRen, wk2_renameM_liftRen2]

private theorem reSampC_renameM {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (sf : SampFn I) :
    ∀ {Γ Δ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t) (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u),
      reSampC sf (c.renameM ξ) = (reSampC sf c).renameM ξ := by
  intro Γ Δ t c
  induction c generalizing Δ with
  | ret _ | sample _ _ | query _ _ => intro _; rfl
  | bind c k ihc ihk => intro ξ; exact congrArg₂ Comp.bind (ihc ξ) (ihk (liftRen ξ))
  | ite b c d ihc ihd => intro ξ; exact congrArg₂ (Comp.ite (b.renameM ξ)) (ihc ξ) (ihd ξ)
  | caseOpt e n s ihn ihs =>
      intro ξ; exact congrArg₂ (Comp.caseOpt (e.renameM ξ)) (ihn ξ) (ihs (liftRen ξ))
  | caseSum e l r ihl ihr =>
      intro ξ; exact congrArg₂ (Comp.caseSum (e.renameM ξ)) (ihl (liftRen ξ)) (ihr (liftRen ξ))
  | iter n e body ihb =>
      intro ξ; exact congrArg (Comp.iter n (e.renameM ξ)) (ihb (liftRen ξ))
  | findM K l p ihp =>
      intro ξ; exact congrArg (Comp.findM K (l.renameM ξ)) (ihp (liftRen ξ))
  | anyM K l p ihp =>
      intro ξ; exact congrArg (Comp.anyM K (l.renameM ξ)) (ihp (liftRen ξ))
  | mapM K l body ihb =>
      intro ξ; exact congrArg (Comp.mapM K (l.renameM ξ)) (ihb (liftRen ξ))
  | consumeFirstM K l p mk ihp =>
      intro ξ
      exact congrArg (fun x => Comp.consumeFirstM K (l.renameM ξ) x (mk.renameM (liftRen ξ)))
        (ihp (liftRen ξ))
  | foldM K l z body ihb =>
      intro ξ
      exact congrArg (Comp.foldM K (l.renameM ξ) (z.renameM ξ)) (ihb (liftRen (liftRen ξ)))

private theorem liftC_renameM {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S₀ T) (E : TEmbed T T') (tbl : OpQTbl O T') :
    ∀ {Γ Δ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t) (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u),
      liftC I E tbl (noStbl I) (c.renameM ξ) = (liftC I E tbl (noStbl I) c).renameM ξ := by
  intro Γ Δ t c
  induction c generalizing Δ with
  | ret e => intro ξ; exact liftE_renameM I E tbl e ξ
  | sample s e =>
      intro ξ
      dsimp only [Comp.renameM, liftC, noStbl, Option.isSome]
      simp only [Bool.false_eq_true, ↓reduceDIte, qFree_renameM]
      by_cases hq : qFree tbl e = true <;>
        simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.renameM, Expr.renameM, withOpQ,
          liftRen, liftE_renameM I E tbl e ξ]
  | query q e =>
      intro ξ
      simp only [Comp.renameM, liftC, qFree_renameM]
      by_cases hq : qFree tbl e = true
      · simp only [hq, ↓reduceIte, Comp.renameM]; rfl
      · simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.renameM, Expr.renameM,
          liftE_renameM I E tbl e ξ]; rfl
  | bind c k ihc ihk => intro ξ; exact congrArg₂ Comp.bind (ihc ξ) (ihk (liftRen ξ))
  | ite b c d ihc ihd =>
      intro ξ
      simp only [Comp.renameM, liftC, qFree_renameM]
      by_cases hq : qFree tbl b = true <;>
        simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.renameM, Expr.renameM, liftRen,
          ihc ξ, ihd ξ, liftE_renameM I E tbl b ξ, wk1_renameM_liftRen]
  | caseOpt e n s ihn ihs =>
      intro ξ
      simp only [Comp.renameM, liftC, qFree_renameM]
      by_cases hq : qFree tbl e = true <;>
        simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.renameM, Expr.renameM, liftRen,
          ihn ξ, ihs (liftRen ξ), liftE_renameM I E tbl e ξ, wk1_renameM_liftRen, liftRen_succ_comm]
  | caseSum e l r ihl ihr =>
      intro ξ
      simp only [Comp.renameM, liftC, qFree_renameM]
      by_cases hq : qFree tbl e = true <;>
        simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.renameM, Expr.renameM, liftRen,
          ihl (liftRen ξ), ihr (liftRen ξ), liftE_renameM I E tbl e ξ, liftRen_succ_comm]
  | iter n e body ihb =>
      intro ξ
      simp only [Comp.renameM, liftC, qFree_renameM]
      by_cases hq : qFree tbl e = true <;>
        simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.renameM, Expr.renameM, liftRen,
          ihb (liftRen ξ), liftE_renameM I E tbl e ξ, liftRen_succ_comm]
  | findM K l p ihp =>
      intro ξ
      simp only [Comp.renameM, liftC, qFree_renameM]
      by_cases hq : qFree tbl l = true <;>
        simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.renameM, Expr.renameM, liftRen,
          ihp (liftRen ξ), liftE_renameM I E tbl l ξ, liftRen_succ_comm]
  | anyM K l p ihp =>
      intro ξ
      simp only [Comp.renameM, liftC, qFree_renameM]
      by_cases hq : qFree tbl l = true <;>
        simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.renameM, Expr.renameM, liftRen,
          ihp (liftRen ξ), liftE_renameM I E tbl l ξ, liftRen_succ_comm]
  | mapM K l body ihb =>
      intro ξ
      simp only [Comp.renameM, liftC, qFree_renameM]
      by_cases hq : qFree tbl l = true <;>
        simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.renameM, Expr.renameM, liftRen,
          ihb (liftRen ξ), liftE_renameM I E tbl l ξ, liftRen_succ_comm]
  | consumeFirstM K l p mk ihp =>
      intro ξ
      simp only [Comp.renameM, liftC, qFree_renameM]
      by_cases hq : (qFree tbl l && qFree tbl mk) = true <;>
        simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.renameM, Expr.renameM, liftRen,
          ihp (liftRen ξ), liftE_renameM I E tbl l ξ, liftE_renameM I E tbl mk (liftRen ξ),
          liftRen_succ_comm, liftRen_succ3_comm]
  | foldM K l z body ihb =>
      intro ξ
      simp only [Comp.renameM, liftC, qFree_renameM]
      by_cases hq : (qFree tbl l && qFree tbl z) = true <;>
        simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.renameM, Expr.renameM, liftRen,
          ihb (liftRen (liftRen ξ)), liftE_renameM I E tbl l ξ, liftE_renameM I E tbl z ξ,
          wk1_renameM_liftRen, liftRen2_succ2_comm]

private theorem inlR_renameM' {S₀ : Sig} {O : Ops S₀} {ι₁ : Type} {T₁ : OracleSpec ι₁}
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

private theorem exprUnInl_renameM' {S₀ : Sig} {O₁ O₂ : Ops S₀} :
    ∀ {Γ Δ : List (Ty S₀)} {t : Ty S₀}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
      (e : Expr (Ops.sum O₁ O₂) Γ t)
      (h : ExprOps IsInlOp e) (h' : ExprOps IsInlOp (e.renameM ξ)),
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
      exact (congrArg (fun x => Expr.ite x _ _) (iha ξ h.1 h'.1)).trans
        (congrArg₂ (Expr.ite _) (ihb ξ h.2.1 h'.2.1) (ihc ξ h.2.2 h'.2.2))
  | tset a b c iha ihb ihc =>
      intro h h'
      exact (congrArg (fun x => Expr.tset x _ _) (iha ξ h.1 h'.1)).trans
        (congrArg₂ (Expr.tset _) (ihb ξ h.2.1 h'.2.1) (ihc ξ h.2.2 h'.2.2))
  | caseOpt a b c iha ihb ihc =>
      intro h h'
      exact (congrArg (fun x => Expr.caseOpt x _ _) (iha ξ h.1 h'.1)).trans
        (congrArg₂ (Expr.caseOpt _) (ihb ξ h.2.1 h'.2.1) (ihc (liftRen ξ) h.2.2 h'.2.2))
  | caseSum a b c iha ihb ihc =>
      intro h h'
      exact (congrArg (fun x => Expr.caseSum x _ _) (iha ξ h.1 h'.1)).trans
        (congrArg₂ (Expr.caseSum _) (ihb (liftRen ξ) h.2.1 h'.2.1) (ihc (liftRen ξ) h.2.2 h'.2.2))
  | foldrB K a b c iha ihb ihc =>
      intro h h'
      exact (congrArg (fun x => Expr.foldrB K x _ _) (iha ξ h.1 h'.1)).trans
        (congrArg₂ (Expr.foldrB K _) (ihb ξ h.2.1 h'.2.1)
          (ihc (liftRen (liftRen ξ)) h.2.2 h'.2.2))

private theorem compUnInl_renameM' {S₀ : Sig} {O₁ O₂ : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} :
    ∀ {Γ Δ : List (Ty S₀)} {t : Ty S₀}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
      (c : Comp (Ops.sum O₁ O₂) I Γ t)
      (h : CompOps IsInlOp c) (h' : CompOps IsInlOp (c.renameM ξ)),
      compUnInl (c.renameM ξ) h' = (compUnInl c h).renameM ξ := by
  intro Γ Δ t ξ c
  induction c generalizing Δ with
  | ret e => intro h h'; exact congrArg Comp.ret (exprUnInl_renameM' ξ e h h')
  | sample s e => intro h h'; exact congrArg (Comp.sample s) (exprUnInl_renameM' ξ e h h')
  | query g e => intro h h'; exact congrArg (Comp.query g) (exprUnInl_renameM' ξ e h h')
  | bind c k ihc ihk =>
      intro h h'; exact congrArg₂ Comp.bind (ihc ξ h.1 h'.1) (ihk (liftRen ξ) h.2 h'.2)
  | ite b c d ihc ihd =>
      intro h h'
      exact (congrArg (fun x => Comp.ite x _ _) (exprUnInl_renameM' ξ b h.1 h'.1)).trans
        (congrArg₂ (Comp.ite _) (ihc ξ h.2.1 h'.2.1) (ihd ξ h.2.2 h'.2.2))
  | caseOpt e n s ihn ihs =>
      intro h h'
      exact (congrArg (fun x => Comp.caseOpt x _ _) (exprUnInl_renameM' ξ e h.1 h'.1)).trans
        (congrArg₂ (Comp.caseOpt _) (ihn ξ h.2.1 h'.2.1) (ihs (liftRen ξ) h.2.2 h'.2.2))
  | caseSum e l r ihl ihr =>
      intro h h'
      exact (congrArg (fun x => Comp.caseSum x _ _) (exprUnInl_renameM' ξ e h.1 h'.1)).trans
        (congrArg₂ (Comp.caseSum _) (ihl (liftRen ξ) h.2.1 h'.2.1)
          (ihr (liftRen ξ) h.2.2 h'.2.2))
  | iter n e body ihb =>
      intro h h'
      exact congrArg₂ (Comp.iter n) (exprUnInl_renameM' ξ e h.1 h'.1) (ihb (liftRen ξ) h.2 h'.2)
  | findM K l p ihp =>
      intro h h'
      exact congrArg₂ (Comp.findM K) (exprUnInl_renameM' ξ l h.1 h'.1) (ihp (liftRen ξ) h.2 h'.2)
  | anyM K l p ihp =>
      intro h h'
      exact congrArg₂ (Comp.anyM K) (exprUnInl_renameM' ξ l h.1 h'.1) (ihp (liftRen ξ) h.2 h'.2)
  | mapM K l f ihf =>
      intro h h'
      exact congrArg₂ (Comp.mapM K) (exprUnInl_renameM' ξ l h.1 h'.1) (ihf (liftRen ξ) h.2 h'.2)
  | consumeFirstM K l p mk ihp =>
      intro h h'
      exact (congrArg (fun x => Comp.consumeFirstM K x _ _) (exprUnInl_renameM' ξ l h.1 h'.1)).trans
        (congrArg₂ (Comp.consumeFirstM K _) (ihp (liftRen ξ) h.2.1 h'.2.1)
          (exprUnInl_renameM' (liftRen ξ) mk h.2.2 h'.2.2))
  | foldM K l z f ihf =>
      intro h h'
      exact (congrArg (fun x => Comp.foldM K x _ _) (exprUnInl_renameM' ξ l h.1 h'.1)).trans
        (congrArg₂ (Comp.foldM K _) (exprUnInl_renameM' ξ z h.2.1 h'.2.1)
          (ihf (liftRen (liftRen ξ)) h.2.2 h'.2.2))

private theorem compUnInl_congr' {S₀ : Sig} {O₁ O₂ : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Γ : List (Ty S₀)} {t : Ty S₀}
    {d₁ d₂ : Comp (Ops.sum O₁ O₂) I Γ t} (hd : d₁ = d₂)
    (p₁ : CompOps IsInlOp d₁) (p₂ : CompOps IsInlOp d₂) :
    compUnInl d₁ p₁ = compUnInl d₂ p₂ := by
  subst hd; rfl

private theorem pureifyComp_eq_of_eq' {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {c₁ c₂ : Comp (atomicE2EOps ℓ P C K decT encT) I Γ t} (hc : c₁ = c₂)
    (h₁ : CompOps IsPureE2EOp c₁) (h₂ : CompOps IsPureE2EOp c₂) :
    pureifyComp c₁ h₁ = pureifyComp c₂ h₂ := by
  subst hc; rfl

private theorem pureifyComp_congr_renameM' {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto}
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
  have hInner := compUnInl_renameM' ξ c₂
    (compOps_isInl_of_pure c₂ h₂).1
    (compOps_isInl_of_pure (c₂.renameM ξ) h₁).1
  have hpMid : CompOps IsInlOp
      ((compUnInl c₂ (compOps_isInl_of_pure c₂ h₂).1).renameM ξ) :=
    (compOps_renameM (compUnInl c₂ (compOps_isInl_of_pure c₂ h₂).1) ξ).2
      (compOps_compUnInl c₂
        (compOps_isInl_of_pure c₂ h₂).1
        (compOps_isInl_of_pure c₂ h₂).2)
  exact (compUnInl_congr' hInner _ hpMid).trans
    (compUnInl_renameM' ξ (compUnInl c₂ (compOps_isInl_of_pure c₂ h₂).1) _ hpMid)

/-- Exact renaming commutation for `lowerKindE`. -/
theorem lowerKindE_renameM (S : Setup) (ℓ : ℕ) {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t) :
    lowerKindE S ℓ MP w hw (e.renameM ξ) = (lowerKindE S ℓ MP w hw e).renameM ξ := by
  let J₀ := e2eKeyIndTargetIfaceR S ℓ Pt w hw
  have heq : Comp.inlR (withOpQ J₀ (modelE ℓ Pt (keyIndSpec S))
        (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl J₀))
      (e2eRest ℓ Pt (keyIndSpec S))
      (liftE J₀ (modelE ℓ Pt (keyIndSpec S))
        (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl J₀) (e.renameM ξ)) =
    (Comp.inlR _ (e2eRest ℓ Pt (keyIndSpec S))
      (liftE J₀ (modelE ℓ Pt (keyIndSpec S))
        (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl J₀) e)).renameM ξ := by
    rw [liftE_renameM, inlR_renameM']
  exact pureifyComp_congr_renameM' ξ heq _ _

/-- Exact renaming commutation for `lowerKindC`. -/
theorem lowerKindC_renameM (S : Setup) (ℓ : ℕ) {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) Γ t) :
    lowerKindC S ℓ MP w hw (c.renameM ξ) = (lowerKindC S ℓ MP w hw c).renameM ξ := by
  let J₀ := e2eKeyIndTargetIfaceR S ℓ Pt w hw
  have heq : Comp.inlR (withOpQ J₀ (modelE ℓ Pt (keyIndSpec S))
        (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl J₀))
      (e2eRest ℓ Pt (keyIndSpec S))
      (liftC J₀ (modelE ℓ Pt (keyIndSpec S))
        (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl J₀)
        (reSampC (atomicSampFn ℓ Pt w hw) (c.renameM ξ))) =
    (Comp.inlR _ (e2eRest ℓ Pt (keyIndSpec S))
      (liftC J₀ (modelE ℓ Pt (keyIndSpec S))
        (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl J₀)
        (reSampC (atomicSampFn ℓ Pt w hw) c))).renameM ξ := by
    rw [reSampC_renameM, liftC_renameM, inlR_renameM']
  exact pureifyComp_congr_renameM' ξ heq _ _

/-! ### Core `KEOK` and `KCOK` Combinators -/

theorem KEOK.conseq {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P P' : Env Γ → Prop}
    {e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t}
    {Q Q' : Env Γ → t.denote → Prop} {B B' : ℕ}
    (h : KEOK S ℓ w cap MP hWin qc Q_dom P e Q B)
    (hP : ∀ ρ, P' ρ → EnvFitsW w (aEnc ℓ Pt) ρ → P ρ)
    (hQ : ∀ ρ y, P' ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Q ρ y → Q' ρ y)
    (hB : B ≤ B') :
    KEOK S ℓ w cap MP hWin qc Q_dom P' e Q' B' :=
  KindOK_conseq_fits h hP hQ hB

theorem KCOK.conseq {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P P' : Env Γ → Prop}
    {c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) Γ t}
    {Q Q' : Env Γ → t.denote → Prop} {B B' : ℕ}
    (h : KCOK S ℓ w cap MP hWin qc Q_dom P c Q B)
    (hP : ∀ ρ, P' ρ → EnvFitsW w (aEnc ℓ Pt) ρ → P ρ)
    (hQ : ∀ ρ y, P' ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Q ρ y → Q' ρ y)
    (hB : B ≤ B') :
    KCOK S ℓ w cap MP hWin qc Q_dom P' c Q' B' :=
  KindOK_conseq_fits h hP hQ hB

theorem KCOK.ret {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    {e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t}
    {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (he : KEOK S ℓ w cap MP hWin qc Q_dom P e Q B) :
    KCOK S ℓ w cap MP hWin qc Q_dom P (.ret e) Q B := by
  unfold KCOK
  rw [lowerKindC_ret]
  exact he

theorem KCOK.bind {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    {c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) Γ a}
    {k : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) (a :: Γ) b}
    {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop} {Bc Bk : ℕ}
    (hc : KCOK S ℓ w cap MP hWin qc Q_dom P c Qa Bc)
    (hk : KCOK S ℓ w cap MP hWin qc Q_dom
      (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) k
      (fun ρ' y => Qb (envTl ρ') y) Bk) :
    KCOK S ℓ w cap MP hWin qc Q_dom P (.bind c k) Qb (Bc + Bk) := by
  unfold KCOK
  rw [lowerKindC_bind]
  exact hc.bind hk

theorem KEOK.renExpr {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (f : ∀ {u}, Var Γ u → Var Δ u)
    {P : Env Γ → Prop} {P' : Env Δ → Prop}
    {e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t}
    {Q : Env Γ → t.denote → Prop} {Q' : Env Δ → t.denote → Prop} {B : ℕ}
    (he : KEOK S ℓ w cap MP hWin qc Q_dom P e Q B)
    (hpull : ∀ ρ', P' ρ' → EnvFitsW w (aEnc ℓ Pt) ρ' →
      ∃ ρ, P ρ ∧ EnvFitsW w (aEnc ℓ Pt) ρ ∧
        (∀ ⦃u⦄ (v : Var Γ u), ρ'.get (f v) = ρ.get v) ∧
        (∀ y, Q ρ y → Q' ρ' y)) :
    KEOK S ℓ w cap MP hWin qc Q_dom P' (renExpr f e) Q' B := by
  unfold KEOK
  rw [renExpr_eq_renameM, lowerKindE_renameM]
  exact he.renameM (fun ⦃_⦄ v => f v) hpull

theorem KCOK.renComp {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (f : ∀ {u}, Var Γ u → Var Δ u)
    {P : Env Γ → Prop} {P' : Env Δ → Prop}
    {c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) Γ t}
    {Q : Env Γ → t.denote → Prop} {Q' : Env Δ → t.denote → Prop} {B : ℕ}
    (hc : KCOK S ℓ w cap MP hWin qc Q_dom P c Q B)
    (hpull : ∀ ρ', P' ρ' → EnvFitsW w (aEnc ℓ Pt) ρ' →
      ∃ ρ, P ρ ∧ EnvFitsW w (aEnc ℓ Pt) ρ ∧
        (∀ ⦃u⦄ (v : Var Γ u), ρ'.get (f v) = ρ.get v) ∧
        (∀ y, Q ρ y → Q' ρ' y)) :
    KCOK S ℓ w cap MP hWin qc Q_dom P' (renComp f c) Q' B := by
  unfold KCOK
  rw [renComp_eq_renameM, lowerKindC_renameM]
  exact hc.renameM (fun ⦃_⦄ v => f v) hpull

theorem KEOK.appLiftE {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {a b : Ty (e2eSig ℓ)} {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env Γ → Prop}
    {f : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) [a] b}
    {argE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (liftTy (Pt := Pt) a)}
    {Qa : Env Γ → (liftTy (Pt := Pt) a).denote → Prop}
    {Qb : Env [liftTy (Pt := Pt) a] → (liftTy (Pt := Pt) b).denote → Prop}
    {Q : Env Γ → (liftTy (Pt := Pt) b).denote → Prop} {Ba Bf : ℕ}
    (harg : KEOK S ℓ w cap MP hWin qc Q_dom P argE Qa Ba)
    (hf : KEOK S ℓ w cap MP hWin qc Q_dom (fun ρ1 => ∃ ρ, P ρ ∧ Qa ρ (envHd ρ1))
      (liftE2EExpr (Pt := Pt) f) Qb Bf)
    (hq : ∀ ρ x y, P ρ → Qa ρ x → Qb (.cons x .nil) y → Q ρ y) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (appLiftE f argE) Q (Ba + Bf) :=
  KEOK.letE harg (KEOK.renExpr wk1Ren hf fun ρ' ⟨hP, hQa⟩ hρ' => by
    match ρ' with
    | .cons x ρ =>
        refine ⟨.cons x .nil, ⟨ρ, hP, hQa⟩, ⟨hρ'.1, trivial⟩, ?_,
          fun y hQb => hq ρ x y hP hQa hQb⟩
        intro u v
        cases v with
        | zero => rfl
        | succ v' => exact nomatch v')

theorem KCOK.appLiftC {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {a b : Ty (e2eSig ℓ)} {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env Γ → Prop}
    {c : Comp (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (stepAIface ℓ (emptyTargetE2EIface ℓ)) [a] b}
    {argE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (liftTy (Pt := Pt) a)}
    {Qa : Env Γ → (liftTy (Pt := Pt) a).denote → Prop}
    {Qb : Env [liftTy (Pt := Pt) a] → (liftTy (Pt := Pt) b).denote → Prop}
    {Q : Env Γ → (liftTy (Pt := Pt) b).denote → Prop} {Ba Bc : ℕ}
    (harg : KEOK S ℓ w cap MP hWin qc Q_dom P argE Qa Ba)
    (hc : KCOK S ℓ w cap MP hWin qc Q_dom (fun ρ1 => ∃ ρ, P ρ ∧ Qa ρ (envHd ρ1))
      (liftE2ECoinComp (Pt := Pt) (e2eKeyIndTargetIface S ℓ Pt) rfl c) Qb Bc)
    (hq : ∀ ρ x y, P ρ → Qa ρ x → Qb (.cons x .nil) y → Q ρ y) :
    KCOK S ℓ w cap MP hWin qc Q_dom P (appLiftC (e2eKeyIndTargetIface S ℓ Pt) rfl c argE)
      Q (Ba + Bc) :=
  KCOK.bind (KCOK.ret harg) (KCOK.renComp wk1Ren hc fun ρ' ⟨hP, hQa⟩ hρ' => by
    match ρ' with
    | .cons x ρ =>
        refine ⟨.cons x .nil, ⟨ρ, hP, hQa⟩, ⟨hρ'.1, trivial⟩, ?_,
          fun y hQb => hq ρ x y hP hQa hQb⟩
        intro u v
        cases v with
        | zero => rfl
        | succ v' => exact nomatch v')

private theorem kindOK_ret_unpack' {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {A : AnsPred I} {Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {W : Computational.Proofs.WordRAM.Compile.DynSites.SiteD O I}
    {Γ : List (Ty S₀)} {t : Ty S₀} {P : Env Γ → Prop} {e : Expr O Γ t}
    {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (h : KindOK w enc A Q_dom W P (.ret e) Q B) (ρ : Env Γ)
    (hp : P ρ) (hρ : EnvFitsW w enc ρ) :
    exprFitsW w enc e ρ ∧ Q ρ (e.eval ρ) ∧ exprWork W.f e ρ ≤ B := by
  have hf : exprFitsW w enc e ρ := h.sok.fits ρ hp hρ
  have hmem : e.eval ρ ∈ gsupp I A (wireEval (Comp.ret e : Comp O I Γ t) ρ) := by
    simp [wireEval, gsupp]
  exact ⟨hf, h.sok.post ρ hp hρ (e.eval ρ) hmem, h.sok.dyn ρ hp hρ⟩

/-- General (`qFree = true` OR `qFree = false`) `ite` rule for `KEOK`:
both branches share precondition `P` (since pure `exprWork` charges `max`), while postconditions
`Qa`/`Qb` combine branch-sensitively with `Qc`. (For branch-sensitive preconditions on `qFree = false`,
use `KEOK.ite_nq` directly.) -/
theorem KEOK.ite {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    {ec : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ .bool}
    {ea eb : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t}
    {Qc : Env Γ → Bool → Prop} {Qa Qb Q : Env Γ → t.denote → Prop} {Bc Bbody : ℕ}
    (hc : KEOK S ℓ w cap MP hWin qc Q_dom P ec Qc Bc)
    (ha : KEOK S ℓ w cap MP hWin qc Q_dom P ea Qa Bbody)
    (hb : KEOK S ℓ w cap MP hWin qc Q_dom P eb Qb Bbody)
    (hQ : ∀ ρ y, P ρ → ((Qc ρ true → Qa ρ y → Q ρ y) ∧ (Qc ρ false → Qb ρ y → Q ρ y))) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (.ite ec ea eb) Q (Bc + Bbody) := by
  by_cases hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.ite ec ea eb) = true
  · have hp := isPureE2EOp_of_qFree (keyIndSpec S) MP (.ite ec ea eb) hq
    have hpc : ExprOps IsPureE2EOp ec := hp.1
    have hpa : ExprOps IsPureE2EOp ea := hp.2.1
    have hpb : ExprOps IsPureE2EOp eb := hp.2.2
    unfold KEOK at hc ha hb ⊢
    rw [lowerKindE_pure S ℓ MP w (hwPos hWin) ec hpc] at hc
    rw [lowerKindE_pure S ℓ MP w (hwPos hWin) ea hpa] at ha
    rw [lowerKindE_pure S ℓ MP w (hwPos hWin) eb hpb] at hb
    rw [lowerKindE_pure S ℓ MP w (hwPos hWin) (.ite ec ea eb) hp]
    have hite : pureifyExpr (.ite ec ea eb) hp =
        .ite (pureifyExpr ec hpc) (pureifyExpr ea hpa) (pureifyExpr eb hpb) := rfl
    refine KindOK.ret _ _ _
      (fun ρ hPρ hρ => by
        obtain ⟨hfc, _, _⟩ := kindOK_ret_unpack' hc ρ hPρ hρ
        obtain ⟨hfa, _, _⟩ := kindOK_ret_unpack' ha ρ hPρ hρ
        obtain ⟨hfb, _, _⟩ := kindOK_ret_unpack' hb ρ hPρ hρ
        rw [hite]
        dsimp only [exprFitsW]
        refine ⟨hfc, ?_⟩
        cases (pureifyExpr ec hpc).eval ρ
        · exact hfb
        · exact hfa)
      (fun ρ hPρ hρ => by
        obtain ⟨_, hqc, _⟩ := kindOK_ret_unpack' hc ρ hPρ hρ
        obtain ⟨_, hqa, _⟩ := kindOK_ret_unpack' ha ρ hPρ hρ
        obtain ⟨_, hqb, _⟩ := kindOK_ret_unpack' hb ρ hPρ hρ
        rw [pureifyExpr_eval] at hqc hqa hqb
        rw [pureifyExpr_eval (.ite ec ea eb) hp ρ]
        dsimp only [Expr.eval]
        cases hx : ec.eval ρ
        · rw [hx] at hqc
          simpa only [Bool.false_eq_true, ↓reduceIte] using (hQ ρ _ hPρ).2 hqc hqb
        · rw [hx] at hqc
          simpa only [↓reduceIte] using (hQ ρ _ hPρ).1 hqc hqa)
      (fun ρ hPρ hρ => by
        obtain ⟨_, _, hwc⟩ := kindOK_ret_unpack' hc ρ hPρ hρ
        obtain ⟨_, _, hwa⟩ := kindOK_ret_unpack' ha ρ hPρ hρ
        obtain ⟨_, _, hwb⟩ := kindOK_ret_unpack' hb ρ hPρ hρ
        rw [hite]
        dsimp only [rkSiteD] at hwc hwa hwb ⊢
        dsimp only [exprWork]
        exact Nat.add_le_add hwc (Nat.max_le.2 ⟨hwa, hwb⟩))
  · exact KEOK.ite_nq (Bool.eq_false_iff.2 hq) hc
      (KEOK.conseq ha (fun _ h _ => h.1) (fun ρ y ⟨hP, hct⟩ _ hqa => (hQ ρ y hP).1 hct hqa) le_rfl)
      (KEOK.conseq hb (fun _ h _ => h.1) (fun ρ y ⟨hP, hcf⟩ _ hqb => (hQ ρ y hP).2 hcf hqb) le_rfl)

/-- Non-pure (`qFree = false`) `caseSum` expression lowering. -/
theorem lowerKindE_caseSum_nq (S : Setup) (ℓ : ℕ) {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)}
    (ee : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.sum a b))
    (el : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (a :: Γ) t)
    (er : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (b :: Γ) t)
    (hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.caseSum ee el er) = false) :
    lowerKindE S ℓ MP w hw (.caseSum ee el er) =
      .bind (lowerKindE S ℓ MP w hw ee)
        (.caseSum (.var .zero)
          ((lowerKindE S ℓ MP w hw el).renameM (liftRen (fun ⦃_⦄ v => .succ v)))
          ((lowerKindE S ℓ MP w hw er).renameM (liftRen (fun ⦃_⦄ v => .succ v)))) := by
  let J₀ := e2eKeyIndTargetIfaceR S ℓ Pt w hw
  let ξl : ∀ ⦃u⦄, Var (a :: Γ) u → Var (a :: .sum a b :: Γ) u :=
    liftRen (fun ⦃_⦄ (v : Var Γ _) => Var.succ (u := .sum a b) v)
  let ξr : ∀ ⦃u⦄, Var (b :: Γ) u → Var (b :: .sum a b :: Γ) u :=
    liftRen (fun ⦃_⦄ (v : Var Γ _) => Var.succ (u := .sum a b) v)
  let cel := Comp.inlR (withOpQ J₀ (modelE ℓ Pt (keyIndSpec S))
      (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl J₀)) (e2eRest ℓ Pt (keyIndSpec S))
    (liftE J₀ (modelE ℓ Pt (keyIndSpec S))
      (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl J₀) el)
  let cer := Comp.inlR (withOpQ J₀ (modelE ℓ Pt (keyIndSpec S))
      (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl J₀)) (e2eRest ℓ Pt (keyIndSpec S))
    (liftE J₀ (modelE ℓ Pt (keyIndSpec S))
      (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl J₀) er)
  have heq : Comp.inlR
      (withOpQ J₀ (modelE ℓ Pt (keyIndSpec S))
        (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl J₀))
      (e2eRest ℓ Pt (keyIndSpec S))
      (liftE J₀ (modelE ℓ Pt (keyIndSpec S))
        (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl J₀) (.caseSum ee el er)) =
    .bind (Comp.inlR _ _ (liftE _ _ _ _ ee))
      (.caseSum (.var .zero) (cel.renameM ξl) (cer.renameM ξr)) := by
    dsimp only [liftE, guardQ, cel, cer, ξl, ξr]
    simp only [hq, Bool.false_eq_true, ↓reduceIte]
    dsimp only [Comp.inlR]
    rw [inlR_renameM', inlR_renameM']
  have hpel : CompOps IsPureE2EOp cel := compOps_isPure_liftE_kind S ℓ MP w hw el
  have hper : CompOps IsPureE2EOp cer := compOps_isPure_liftE_kind S ℓ MP w hw er
  have hpel' : CompOps IsPureE2EOp (cel.renameM ξl) := (compOps_renameM cel ξl).2 hpel
  have hper' : CompOps IsPureE2EOp (cer.renameM ξr) := (compOps_renameM cer ξr).2 hper
  dsimp only [lowerKindE]
  refine (pureifyComp_eq_of_eq' heq _
    ⟨compOps_isPure_liftE_kind S ℓ MP w hw ee, trivial, hpel', hper'⟩).trans ?_
  dsimp only [pureifyComp, pureifyExpr, compUnInl, exprUnInl]
  refine congrArg (Comp.bind _) (congrArg₂ (Comp.caseSum (.var .zero)) ?_ ?_)
  · exact pureifyComp_congr_renameM' ξl rfl hpel' hpel
  · exact pureifyComp_congr_renameM' ξr rfl hper' hper

/-- General (`qFree = true` OR `qFree = false`) branch-sensitive `caseSum` rule for `KEOK`. -/
theorem KEOK.caseSum {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    {ee : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.sum a b)}
    {el : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (a :: Γ) t}
    {er : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (b :: Γ) t}
    {Qe : Env Γ → a.denote ⊕ b.denote → Prop}
    {Q : Env Γ → t.denote → Prop} {Be Bbody : ℕ}
    (he : KEOK S ℓ w cap MP hWin qc Q_dom P ee Qe Be)
    (hl : KEOK S ℓ w cap MP hWin qc Q_dom
      (fun ρ' => P (envTl ρ') ∧ Qe (envTl ρ') (.inl (envHd ρ'))) el
      (fun ρ' z => Q (envTl ρ') z) Bbody)
    (hr : KEOK S ℓ w cap MP hWin qc Q_dom
      (fun ρ' => P (envTl ρ') ∧ Qe (envTl ρ') (.inr (envHd ρ'))) er
      (fun ρ' z => Q (envTl ρ') z) Bbody) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (.caseSum ee el er) Q (Be + Bbody) := by
  by_cases hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.caseSum ee el er) = true
  · have hp := isPureE2EOp_of_qFree (keyIndSpec S) MP (.caseSum ee el er) hq
    have hpe : ExprOps IsPureE2EOp ee := hp.1
    have hpl : ExprOps IsPureE2EOp el := hp.2.1
    have hpr : ExprOps IsPureE2EOp er := hp.2.2
    have hcs : pureifyExpr (.caseSum ee el er) hp =
        .caseSum (pureifyExpr ee hpe) (pureifyExpr el hpl) (pureifyExpr er hpr) := rfl
    unfold KEOK at he hl hr ⊢
    rw [lowerKindE_pure S ℓ MP w (hwPos hWin) ee hpe] at he
    rw [lowerKindE_pure S ℓ MP w (hwPos hWin) el hpl] at hl
    rw [lowerKindE_pure S ℓ MP w (hwPos hWin) er hpr] at hr
    rw [lowerKindE_pure S ℓ MP w (hwPos hWin) (.caseSum ee el er) hp]
    refine KindOK.ret _ _ _
      (fun ρ hPρ hρ => by
        obtain ⟨hfe, hqe, _⟩ := kindOK_ret_unpack' he ρ hPρ hρ
        have hve := exprFitsW_val w (aEnc ℓ Pt) _ ρ hρ hfe
        rw [pureifyExpr_eval] at hqe hve
        rw [hcs]
        dsimp only [exprFitsW]
        refine ⟨hfe, ?_⟩
        rw [pureifyExpr_eval ee hpe ρ]
        cases hx : ee.eval ρ with
        | inl x => rw [hx] at hqe hve; exact (kindOK_ret_unpack' hl (.cons x ρ) ⟨hPρ, hqe⟩ ⟨hve, hρ⟩).1
        | inr y => rw [hx] at hqe hve; exact (kindOK_ret_unpack' hr (.cons y ρ) ⟨hPρ, hqe⟩ ⟨hve, hρ⟩).1)
      (fun ρ hPρ hρ => by
        obtain ⟨hfe, hqe, _⟩ := kindOK_ret_unpack' he ρ hPρ hρ
        have hve := exprFitsW_val w (aEnc ℓ Pt) _ ρ hρ hfe
        rw [pureifyExpr_eval] at hqe hve
        rw [pureifyExpr_eval (.caseSum ee el er) hp ρ]
        dsimp only [Expr.eval]
        cases hx : ee.eval ρ with
        | inl x =>
            rw [hx] at hqe hve
            simpa [pureifyExpr_eval, envTl] using
              (kindOK_ret_unpack' hl (.cons x ρ) ⟨hPρ, hqe⟩ ⟨hve, hρ⟩).2.1
        | inr y =>
            rw [hx] at hqe hve
            simpa [pureifyExpr_eval, envTl] using
              (kindOK_ret_unpack' hr (.cons y ρ) ⟨hPρ, hqe⟩ ⟨hve, hρ⟩).2.1)
      (fun ρ hPρ hρ => by
        obtain ⟨hfe, hqe, hwe⟩ := kindOK_ret_unpack' he ρ hPρ hρ
        have hve := exprFitsW_val w (aEnc ℓ Pt) _ ρ hρ hfe
        rw [pureifyExpr_eval] at hqe hve
        rw [hcs]
        dsimp only [rkSiteD] at hwe ⊢
        dsimp only [exprWork]
        rw [pureifyExpr_eval ee hpe ρ]
        cases hx : ee.eval ρ with
        | inl x =>
            rw [hx] at hqe hve
            exact Nat.add_le_add hwe
              (kindOK_ret_unpack' hl (.cons x ρ) ⟨hPρ, hqe⟩ ⟨hve, hρ⟩).2.2
        | inr y =>
            rw [hx] at hqe hve
            exact Nat.add_le_add hwe
              (kindOK_ret_unpack' hr (.cons y ρ) ⟨hPρ, hqe⟩ ⟨hve, hρ⟩).2.2)
  · have hqf := Bool.eq_false_iff.2 hq
    unfold KEOK
    rw [lowerKindE_caseSum_nq S ℓ MP w (hwPos hWin) ee el er hqf]
    have htail : KindOK w (aEnc ℓ Pt) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) Q_dom
        (rkSiteD S ℓ Pt MP w (hwPos hWin) qc)
        (fun ρ' => P (envTl ρ') ∧ Qe (envTl ρ') (envHd ρ'))
        (.caseSum (.var .zero)
          ((lowerKindE S ℓ MP w (hwPos hWin) el).renameM (liftRen (fun ⦃_⦄ v => .succ v)))
          ((lowerKindE S ℓ MP w (hwPos hWin) er).renameM (liftRen (fun ⦃_⦄ v => .succ v))))
        (fun ρ' z => Q (envTl ρ') z) (0 + Bbody) :=
      KindOK.caseSum (Be := 0) (Bbody := Bbody)
        (Qa := fun ρ' x => Qe (envTl ρ') (.inl x))
        (Qb := fun ρ' y => Qe (envTl ρ') (.inr y))
        (fun ρ' ⟨_, hqe⟩ _ => ⟨trivial, le_rfl,
          fun x hx => by rcases ρ' with _ | ⟨_, _⟩; cases hx; exact hqe,
          fun y hy => by rcases ρ' with _ | ⟨_, _⟩; cases hy; exact hqe⟩)
        (hl.renameM (liftRen (fun ⦃_⦄ v => .succ v)) (fun ρ'' ⟨⟨hP, _⟩, hinl⟩ hρ'' => by
          rcases ρ'' with _ | ⟨x, _ | ⟨_, ρ⟩⟩
          exact ⟨.cons x ρ, ⟨hP, hinl⟩, ⟨hρ''.1, hρ''.2.2⟩,
            fun ⦃_⦄ v => by cases v <;> rfl, fun _ h => h⟩))
        (hr.renameM (liftRen (fun ⦃_⦄ v => .succ v)) (fun ρ'' ⟨⟨hP, _⟩, hinr⟩ hρ'' => by
          rcases ρ'' with _ | ⟨y, _ | ⟨_, ρ⟩⟩
          exact ⟨.cons y ρ, ⟨hP, hinr⟩, ⟨hρ''.1, hρ''.2.2⟩,
            fun ⦃_⦄ v => by cases v <;> rfl, fun _ h => h⟩))
    exact (he.bind htail).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- Pure-scrutinee `Comp.caseSum` rule for `KCOK`. -/
theorem KCOK.caseSum_pure {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    {e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.sum a b)}
    {l : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) (a :: Γ) t}
    {r : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) (b :: Γ) t}
    (hpe : ExprOps IsPureE2EOp e)
    {Qe : Env Γ → a.denote ⊕ b.denote → Prop} {Q : Env Γ → t.denote → Prop} {Be Bbody : ℕ}
    (he : KEOK S ℓ w cap MP hWin qc Q_dom P e Qe Be)
    (hl : KCOK S ℓ w cap MP hWin qc Q_dom
      (fun ρ' => P (envTl ρ') ∧ Qe (envTl ρ') (.inl (envHd ρ'))) l
      (fun ρ' z => Q (envTl ρ') z) Bbody)
    (hr : KCOK S ℓ w cap MP hWin qc Q_dom
      (fun ρ' => P (envTl ρ') ∧ Qe (envTl ρ') (.inr (envHd ρ'))) r
      (fun ρ' z => Q (envTl ρ') z) Bbody) :
    KCOK S ℓ w cap MP hWin qc Q_dom P (.caseSum e l r) Q (Be + Bbody) := by
  unfold KEOK at he
  rw [lowerKindE_pure S ℓ MP w (hwPos hWin) e hpe] at he
  unfold KCOK
  rw [lowerKindC_caseSum_pure S ℓ MP w (hwPos hWin) e l r hpe]
  exact KindOK.caseSum
    (Qa := fun ρ x => Qe ρ (.inl x))
    (Qb := fun ρ y => Qe ρ (.inr y))
    (fun ρ hPρ hρ => by
      obtain ⟨hfe, hqe, hwe⟩ := kindOK_ret_unpack' he ρ hPρ hρ
      exact ⟨hfe, hwe,
        fun x hx => by rw [hx] at hqe; exact hqe,
        fun y hy => by rw [hy] at hqe; exact hqe⟩)
    hl hr

/-- Pure-init `Comp.iter` rule for `KCOK`. -/
theorem KCOK.iter_pure {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (n : ℕ)
    {e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t}
    {body : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) (t :: Γ) t}
    (hpe : ExprOps IsPureE2EOp e)
    (Inv : Env Γ → ℕ → t.denote → Prop) {Be Bb : ℕ}
    (hn : Fits w n)
    (he : KEOK S ℓ w cap MP hWin qc Q_dom P e (fun ρ x => Inv ρ 0 x) Be)
    (hb : ∀ j < n, KCOK S ℓ w cap MP hWin qc Q_dom
      (fun ρ' => P (envTl ρ') ∧ Inv (envTl ρ') j (envHd ρ'))
      body (fun ρ' y => Inv (envTl ρ') (j + 1) y) Bb) :
    KCOK S ℓ w cap MP hWin qc Q_dom P (.iter n e body) (fun ρ y => Inv ρ n y) (Be + n * Bb) := by
  unfold KEOK at he
  rw [lowerKindE_pure S ℓ MP w (hwPos hWin) e hpe] at he
  unfold KCOK
  rw [lowerKindC_iter_pure S ℓ MP w (hwPos hWin) n e body hpe]
  exact KindOK.iter n (pureifyExpr e hpe) _ Inv hn
    (fun ρ hPρ hρ => by
      obtain ⟨hfe, hqe, hwe⟩ := kindOK_ret_unpack' he ρ hPρ hρ
      exact ⟨hfe, hwe, hqe⟩)
    hb

/-- Pure `Expr.foldrB K l z f` step rule for `KEOK`: bounds `exprFitsW`, `eval`, and `exprWork`
in `≤ Bl + Bz + M * Bf` steps (where `min K (l.eval ρ).length ≤ M`), avoiding unrolling `K`
iterations in `aExpr` and supporting dynamic list-length bounds `M` (`K = 2 ^ 32`, `M = q`). -/
theorem KEOK.foldrB_pure {S : Setup} {ℓ w cap K M : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    {l : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.list a)}
    {z : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ b}
    {f : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (a :: b :: Γ) b}
    (hpl : ExprOps IsPureE2EOp l) (hpz : ExprOps IsPureE2EOp z) (hpf : ExprOps IsPureE2EOp f)
    (hK : Fits w K)
    {ElemP : Env Γ → a.denote → Prop}
    {AccP : Env Γ → ℕ → b.denote → Prop}
    {Bl Bz Bf : ℕ}
    (hl : KEOK S ℓ w cap MP hWin qc Q_dom P l
      (fun ρ xs => min K xs.length ≤ M ∧ ∀ x ∈ xs, ElemP ρ x) Bl)
    (hz : KEOK S ℓ w cap MP hWin qc Q_dom P z (fun ρ acc => AccP ρ 0 acc) Bz)
    (hf : ∀ m < M, KEOK S ℓ w cap MP hWin qc Q_dom
      (fun ρ2 => P (envTl (envTl ρ2)) ∧ ElemP (envTl (envTl ρ2)) (envHd ρ2) ∧
        AccP (envTl (envTl ρ2)) m (envHd (envTl ρ2)))
      f (fun ρ2 acc' => AccP (envTl (envTl ρ2)) (m + 1) acc') Bf) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (.foldrB K l z f)
      (fun ρ acc => ∃ m ≤ M, AccP ρ m acc) (Bl + Bz + M * Bf) := by
  have hp : ExprOps IsPureE2EOp (.foldrB K l z f) := ⟨hpl, hpz, hpf⟩
  have hfb_eq : pureifyExpr (.foldrB K l z f) hp =
      .foldrB K (pureifyExpr l hpl) (pureifyExpr z hpz) (pureifyExpr f hpf) := rfl
  unfold KEOK at hl hz hf ⊢
  rw [lowerKindE_pure S ℓ MP w (hwPos hWin) l hpl] at hl
  rw [lowerKindE_pure S ℓ MP w (hwPos hWin) z hpz] at hz
  have hf' : ∀ m < M, KindOK w (aEnc ℓ Pt) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) Q_dom
      (rkSiteD S ℓ Pt MP w (hwPos hWin) qc)
      (fun ρ2 => P (envTl (envTl ρ2)) ∧ ElemP (envTl (envTl ρ2)) (envHd ρ2) ∧
        AccP (envTl (envTl ρ2)) m (envHd (envTl ρ2)))
      (.ret (pureifyExpr f hpf))
      (fun ρ2 acc' => AccP (envTl (envTl ρ2)) (m + 1) acc') Bf := by
    intro m hm
    have hfm := hf m hm
    rwa [lowerKindE_pure S ℓ MP w (hwPos hWin) f hpf] at hfm
  rw [lowerKindE_pure S ℓ MP w (hwPos hWin) (.foldrB K l z f) hp, hfb_eq]
  have hind : ∀ (ρ : Env Γ) (hPρ : P ρ) (hρ : EnvFitsW w (aEnc ℓ Pt) ρ)
      (z₀ : b.denote) (hzA : AccP ρ 0 z₀) (hzF : ValFitsW w (aEnc ℓ Pt) b z₀)
      (xs : List a.denote) (hxsM : xs.length ≤ M)
      (hxs : ∀ x ∈ xs, ElemP ρ x ∧ ValFitsW w (aEnc ℓ Pt) a x),
      let step := fun x acc => (pureifyExpr f hpf).eval (.cons x (.cons acc ρ))
      let wrk := fun x acc => exprWork (rkPureOpW ℓ Pt w) (pureifyExpr f hpf) (.cons x (.cons acc ρ))
      AccP ρ xs.length (xs.foldr step z₀) ∧
      ValFitsW w (aEnc ℓ Pt) b (xs.foldr step z₀) ∧
      (∀ (j : ℕ) (x : a.denote), xs[j]? = some x →
        exprFitsW w (aEnc ℓ Pt) (pureifyExpr f hpf)
          (.cons x (.cons ((xs.drop (j + 1)).foldr step z₀) ρ))) ∧
      foldrX step wrk xs z₀ ≤ xs.length * Bf := by
    intro ρ hPρ hρ z₀ hzA hzF xs
    induction xs with
    | nil =>
        intro _ _
        exact ⟨hzA, hzF, fun j x hj => by simp at hj, Nat.zero_le _⟩
    | cons x xs ih =>
        intro hxsM hxs
        have hx0 := hxs x List.mem_cons_self
        have hlt : xs.length < M := by simp only [List.length_cons] at hxsM; omega
        obtain ⟨hAccTail, hValTail, hFitsTail, hWrkTail⟩ :=
          ih (Nat.le_of_lt hlt) (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
        let ρ2 : Env (a :: b :: Γ) :=
          .cons x (.cons (xs.foldr (fun y acc => (pureifyExpr f hpf).eval (.cons y (.cons acc ρ))) z₀) ρ)
        have hρ2 : EnvFitsW w (aEnc ℓ Pt) ρ2 := ⟨hx0.2, hValTail, hρ⟩
        obtain ⟨hfHead, hAccHead, hwHead⟩ :=
          kindOK_ret_unpack' (hf' xs.length hlt) ρ2 ⟨hPρ, hx0.1, hAccTail⟩ hρ2
        have hvHead := exprFitsW_val w (aEnc ℓ Pt) (pureifyExpr f hpf) ρ2 hρ2 hfHead
        refine ⟨hAccHead, hvHead, ?_, ?_⟩
        · intro j y hj
          cases j with
          | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
              subst hj
              simpa only [List.drop_succ_cons, List.drop_zero] using hfHead
          | succ j' =>
              simp only [List.getElem?_cons_succ, List.drop_succ_cons] at hj ⊢
              exact hFitsTail j' y hj
        · dsimp only [rkSiteD] at hwHead
          calc foldrX _ _ (x :: xs) z₀
              = exprWork (rkPureOpW ℓ Pt w) (pureifyExpr f hpf) ρ2 + foldrX _ _ xs z₀ := rfl
            _ ≤ Bf + xs.length * Bf := Nat.add_le_add hwHead hWrkTail
            _ = (x :: xs).length * Bf := by simp only [List.length_cons, Nat.succ_mul]; omega
  have hPrep : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) (pureifyExpr l hpl) ρ ∧
      exprFitsW w (aEnc ℓ Pt) (pureifyExpr z hpz) ρ ∧
      exprWork (rkPureOpW ℓ Pt w) (pureifyExpr l hpl) ρ ≤ Bl ∧
      exprWork (rkPureOpW ℓ Pt w) (pureifyExpr z hpz) ρ ≤ Bz ∧
      (((pureifyExpr l hpl).eval ρ).take K).length ≤ M ∧
      AccP ρ 0 ((pureifyExpr z hpz).eval ρ) ∧
      ValFitsW w (aEnc ℓ Pt) b ((pureifyExpr z hpz).eval ρ) ∧
      (∀ x ∈ ((pureifyExpr l hpl).eval ρ).take K,
        ElemP ρ x ∧ ValFitsW w (aEnc ℓ Pt) a x) := fun ρ hPρ hρ => by
    obtain ⟨hfl, ⟨hlenM, helem⟩, hwl⟩ := kindOK_ret_unpack' hl ρ hPρ hρ
    obtain ⟨hfz, hz0, hwz⟩ := kindOK_ret_unpack' hz ρ hPρ hρ
    have hvl := exprFitsW_val w (aEnc ℓ Pt) _ ρ hρ hfl
    have hvz := exprFitsW_val w (aEnc ℓ Pt) _ ρ hρ hfz
    rw [pureifyExpr_eval] at hlenM helem
    refine ⟨hfl, hfz, hwl, hwz, by rw [pureifyExpr_eval, List.length_take]; exact hlenM, hz0, hvz,
      fun x hx => ⟨helem x (by rw [pureifyExpr_eval] at hx; exact List.mem_of_mem_take hx),
        hvl.2 x (List.mem_of_mem_take hx)⟩⟩
  refine KindOK.ret _ _ _
    (fun ρ hPρ hρ => by
      obtain ⟨hfl, hfz, _, _, hxsM, hz0, hvz, hxs⟩ := hPrep ρ hPρ hρ
      exact ⟨hK, hfl, hfz, (hind ρ hPρ hρ _ hz0 hvz _ hxsM hxs).2.2.1⟩)
    (fun ρ hPρ hρ => by
      obtain ⟨_, _, _, _, hxsM, hz0, hvz, hxs⟩ := hPrep ρ hPρ hρ
      exact ⟨_, hxsM, (hind ρ hPρ hρ _ hz0 hvz _ hxsM hxs).1⟩)
    (fun ρ hPρ hρ => by
      obtain ⟨_, _, hwl, hwz, hxsM, hz0, hvz, hxs⟩ := hPrep ρ hPρ hρ
      have hwf := (hind ρ hPρ hρ _ hz0 hvz _ hxsM hxs).2.2.2
      dsimp only [rkSiteD, exprWork]
      have hwfM := hwf.trans (Nat.mul_le_mul_right Bf hxsM)
      omega)

private theorem KCOK.sample_bv_aux {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w)
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (tag : AtomicBaseUnif) {s : Shp ((e2eKeyIndTargetIface S ℓ Pt).smp.sTy (.base tag))}
    (hsat : ∀ y : ((e2eKeyIndTargetIface S ℓ Pt).smp.sTy (.base tag)).denote,
      Sat (aEnc ℓ Pt) ((e2eKeyIndTargetIface S ℓ Pt).smp.sTy (.base tag)) s y)
    (hcap : Caps w ((e2eKeyIndTargetIface S ℓ Pt).smp.sTy (.base tag)) s) :
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (Comp.sample (I := e2eKeyIndTargetIface S ℓ Pt) (UniformSamplerTag.base tag) .unit)
      (fun _ y => Sat (aEnc ℓ Pt) ((e2eKeyIndTargetIface S ℓ Pt).smp.sTy (.base tag)) s y) 6 := by
  let uE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ .unit := .unit
  let uP : Expr (atomicPureOps ℓ Pt) Γ .unit := .unit
  unfold KCOK
  rw [lowerKindC_sample_pure S ℓ MP w (hwPos hWin) (UniformSamplerTag.base tag) uE trivial]
  exact (KindOK.sample (Be := 0) (Bs := 6) _ Q_dom (rkSiteD S ℓ Pt MP w (hwPos hWin) qc)
    (UniformSamplerTag.base tag) uP (fun _ _ _ => ⟨trivial, le_rfl, le_rfl⟩)
    (fun _ _ _ y _ => ⟨valFitsW_of_sat (aEnc ℓ Pt) w _ s y hcap (hsat y), hsat y⟩)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- `KCOK` rule for `.sample (.base .bv256) .unit` (`B = 6`, `Sat (1, 256)`). -/
theorem KCOK.sample_bv256 {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w)
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} :
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (Comp.sample (I := e2eKeyIndTargetIface S ℓ Pt) (UniformSamplerTag.base .bv256) .unit)
      (fun _ y => Sat (aEnc ℓ Pt) BV256 (1, 256) y) 6 :=
  KCOK.sample_bv_aux hWin .bv256 (s := (1, 256))
    (fun (y : BitVec 256) => ⟨le_rfl, by change (BitCodec.encode y).length ≤ 256; rw [encode_bv_length]⟩)
    (lt_of_lt_of_le (by decide : 256 < 2 ^ 64)
      (Nat.pow_le_pow_right (by decide) (ramWordWindow_ge64 hWin).1))

/-- `KCOK` rule for `.sample (.base .bv512) .unit` (`B = 6`, `Sat (2, 512)`). -/
theorem KCOK.sample_bv512 {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w)
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} :
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (Comp.sample (I := e2eKeyIndTargetIface S ℓ Pt) (UniformSamplerTag.base .bv512) .unit)
      (fun _ y => Sat (aEnc ℓ Pt) BV512 (2, 512) y) 6 :=
  KCOK.sample_bv_aux hWin .bv512 (s := (2, 512))
    (fun (y : BitVec 512) => ⟨le_rfl, by change (BitCodec.encode y).length ≤ 512; rw [encode_bv_length]⟩)
    (lt_of_lt_of_le (by decide : 512 < 2 ^ 64)
      (Nat.pow_le_pow_right (by decide) (ramWordWindow_ge64 hWin).1))

/-- Typed `atomicE2EOps` wrapper for `AtomicPureOp` so `.op (.inl (.inl o)) a` elaborates cleanly. -/
@[expose, reducible] def atomicPureOpE {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (atomicSig ℓ Pt))} (o : AtomicPureOp)
    (a : Expr (atomicE2EOps ℓ P C K decT encT) Γ (o.dom ℓ Pt)) :
    Expr (atomicE2EOps ℓ P C K decT encT) Γ (o.cod ℓ Pt) :=
  @Expr.op (atomicSig ℓ Pt) (atomicE2EOps ℓ P C K decT encT) Γ (Sum.inl (Sum.inl o)) a

/-! ### Domain-Specific `KEOK` Rules (`ghostStateSplit/Join`, `spqrStateSplit/Join`, Parsers) -/

private theorem fits_opFitsK_const {w ioMax : ℕ} (hWin : RAMWordWindow w)
    (h : 16 * 192 * (ioMax + 1) < 2 ^ 64) : Fits w (opFitsK * w * (ioMax + 1)) := by
  obtain ⟨hw64, hw192⟩ := ramWordWindow_ge64 hWin
  have h1 := Nat.mul_le_mul_right (ioMax + 1) (Nat.mul_le_mul_left 16 hw192)
  exact lt_of_le_of_lt h1 (lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hw64))

private theorem fits_Lbit_of {w Lbit pad : ℕ} (hWin : RAMWordWindow w)
    (hFit : Fits w (16 * w * (Lbit + pad))) : Fits w Lbit := by
  have hw64 := (ramWordWindow_ge64 hWin).1
  exact lt_of_le_of_lt (by
    have : 1 ≤ 16 * w := by omega
    have := Nat.mul_le_mul_right (Lbit + pad) this; omega) hFit

private theorem KEOK.atomicPureOp_of {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (o : AtomicPureOp)
    {a : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (o.dom ℓ Pt)}
    (hpa : ExprOps IsPureE2EOp a)
    {Qa : Env Γ → (o.dom ℓ Pt).denote → Prop} {Q : Env Γ → (o.cod ℓ Pt).denote → Prop}
    {Ba B ioMax : ℕ}
    (ha : KEOK S ℓ w cap MP hWin qc Q_dom P a Qa Ba)
    (hstep : ∀ ρ x, P ρ → Qa ρ x →
      ValFitsW w (aEnc ℓ Pt) (o.cod ℓ Pt) (o.eval ℓ Pt x) ∧
      (atomicPureOps ℓ Pt).ioW o x ≤ ioMax ∧
      Q ρ (o.eval ℓ Pt x))
    (hFit : Fits w (opFitsK * w * (ioMax + 1)))
    (hsz : ∀ x, Computational.Proofs.WordRAM.Compile.CompMFTable.compSz ℓ Pt w o x =
      (atomicPureOps ℓ Pt).ioW o x)
    (hB : Ba + 1600 * o.cost ℓ + 1600 * ioMax ≤ B) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (atomicPureOpE o a) Q B := by
  have hop : pureifyExpr (atomicPureOpE o a) ⟨trivial, hpa⟩ =
      Expr.op (O := atomicPureOps ℓ Pt) o (pureifyExpr a hpa) := rfl
  unfold KEOK at ha
  rw [lowerKindE_pure S ℓ MP w (hwPos hWin) a hpa] at ha
  have hunp : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) (pureifyExpr a hpa) ρ ∧ Qa ρ (a.eval ρ) ∧
        exprWork (rkPureOpW ℓ Pt w) (pureifyExpr a hpa) ρ ≤ Ba := fun ρ hPρ hρ => by
    obtain ⟨hfa, hqa, hwa⟩ := kindOK_ret_unpack' ha ρ hPρ hρ
    rw [pureifyExpr_eval] at hqa
    exact ⟨hfa, hqa, hwa⟩
  refine KEOK.pure (atomicPureOpE o a) ⟨trivial, hpa⟩
    (fun ρ hPρ hρ => by
      obtain ⟨hfa, hqa, _⟩ := hunp ρ hPρ hρ
      obtain ⟨hv, hio, _⟩ := hstep ρ (a.eval ρ) hPρ hqa
      rw [hop]; dsimp only [exprFitsW]; rw [pureifyExpr_eval a hpa ρ]
      exact ⟨hfa, hv, lt_of_le_of_lt
        (Nat.mul_le_mul_left (opFitsK * w) (Nat.add_le_add_right hio 1)) hFit⟩)
    (fun ρ hPρ hρ => (hstep ρ (a.eval ρ) hPρ (hunp ρ hPρ hρ).2.1).2.2)
    (fun ρ hPρ hρ => by
      obtain ⟨_, hqa, hwa⟩ := hunp ρ hPρ hρ
      have hio := (hstep ρ (a.eval ρ) hPρ hqa).2.1
      have hrk := rkPureOpW_le_1600 ℓ Pt w o (a.eval ρ)
      rw [hsz (a.eval ρ)] at hrk
      rw [hop]; dsimp only [exprWork]; rw [pureifyExpr_eval a hpa ρ]
      have h1600 := Nat.mul_le_mul_left 1600 hio
      have hcost : (atomicPureOps ℓ Pt).cost o = o.cost ℓ := rfl
      rw [hcost] at hrk
      omega)

/-- `KEOK` rule for `.ghostStateSplit` on `GhostSnapWFW epMax` (`epMax ≤ 2 ^ 144`, `Fits w epMax`):
runs in `≤ 6,800,000,000` (`6.8B`) dynamic extra steps and produces `ghostSnapPartsShpW epMax`. -/
theorem KEOK.ghostStateSplit {S : Setup} {ℓ w cap epMax : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w)
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    (hep144 : epMax ≤ 2 ^ 144) (hepFit : Fits w epMax)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {a : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ GhostStT}
    (hpa : ExprOps IsPureE2EOp a) {Ba : ℕ}
    (ha : KEOK S ℓ w cap MP hWin qc Q_dom P a (fun _ g => GhostSnapWFW epMax g) Ba) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (atomicPureOpE .ghostStateSplit a)
      (fun _ y => Sat (aEnc ℓ Pt) ghostPartsT (ghostSnapPartsShpW epMax) y)
      (Ba + 6800000000) := by
  obtain ⟨hw64, hw192⟩ := ramWordWindow_ge64 hWin
  refine KEOK.atomicPureOp_of .ghostStateSplit hpa (ioMax := 2 ^ 22) ha
    (fun _ g _ hga =>
      ⟨ghostSnapWFW_valFitsW_parts (ℓ := ℓ) (Pt := Pt) hw64 hepFit hga,
       (ghostSnapWFW_ioW_split (ℓ := ℓ) (Pt := Pt) hw64 hw192 hep144 hga).1,
       ghostSnapWFW_sat_parts hga⟩)
    (fits_opFitsK_const hWin (by decide)) (fun _ => rfl)
    (by have hcost : AtomicPureOp.cost ℓ .ghostStateSplit = 16 := rfl; rw [hcost]; omega)

private theorem foldr_max_le {α : Type} (f : α → ℕ) (B : ℕ) :
    ∀ (xs : List α) {z : ℕ}, z ≤ B → (∀ x ∈ xs, f x ≤ B) →
      xs.foldr (fun x acc => max acc (f x)) z ≤ B
  | [], _, hz, _ => hz
  | x :: xs, _, hz, hx =>
      Nat.max_le.2 ⟨foldr_max_le f B xs hz (fun y hy => hx y (List.mem_cons_of_mem _ hy)),
        hx x List.mem_cons_self⟩

private theorem bits_le_145_of_le_144 {n : ℕ} (hn : n ≤ 2 ^ 144) :
    _root_.ReductionDsl.bits n ≤ 145 := by
  unfold _root_.ReductionDsl.bits
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp
  · have hlt : n < 2 ^ 145 := lt_of_le_of_lt hn (by norm_num)
    have := Nat.log_lt_of_lt_pow (b := 2) hpos.ne' hlt
    omega

/-- Any `GhostSnapWFW epMax g` (`epMax ≤ 2 ^ 144`) satisfies `Sat (aEnc ℓ Pt) GhostStT (2 ^ 20, 2 ^ 25) g`. -/
theorem ghostSnapWFW_sat_ghostSt {ℓ epMax : ℕ} {Pt : Type} [BitCodec Pt]
    (hep144 : epMax ≤ 2 ^ 144) {g : GhostState Bytes} (hg : GhostSnapWFW epMax g) :
    Sat (aEnc ℓ Pt) GhostStT (2 ^ 20, 2 ^ 25) g := by
  obtain ⟨_, hpqBytes⟩ := ghostSnapWFW_pq_enc_len_le (ℓ := ℓ) (Pt := Pt) hg
  have hpq : (g.session.pqRatchetState.length + 31) / 32 ≤ 2 ^ 20 := by
    have h22 : (2 : ℕ) ^ 22 = 4194304 := by norm_num
    have h20 : (2 : ℕ) ^ 20 = 1048576 := by norm_num
    omega
  have hrc : g.session.receiverChains.foldr
      (fun rc acc => max acc (rc.messageKeys.foldr
        (fun mk m => max m ((mk.seed.length + 31) / 32)) rc.messageKeys.length))
      g.session.receiverChains.length ≤ 2 ^ 20 := by
    refine foldr_max_le _ (2 ^ 20) _ (by have := hg.1.1; omega) fun rc hrc => ?_
    obtain ⟨hmkL, hmkS⟩ := hg.1.2 rc hrc
    exact foldr_max_le _ (2 ^ 20) _ (by omega) fun mk hmk => by
      have hs := hmkS mk hmk; omega
  have hce : g.chainEpochs.foldr (fun e acc => max acc (_root_.ReductionDsl.bits e))
      g.chainEpochs.length ≤ 2 ^ 20 := by
    refine foldr_max_le _ (2 ^ 20) _ (by have := hg.2.2.2.1; omega) fun e he => ?_
    have := bits_le_145_of_le_144 ((hg.2.2.1 e he).trans hep144)
    omega
  have hep : _root_.ReductionDsl.bits g.epoch ≤ 2 ^ 20 := by
    have := bits_le_145_of_le_144 (hg.2.1.trans hep144); omega
  refine ⟨?_, hg.2.2.2.2⟩
  show _root_.ReductionDsl.ghostStBlocks g ≤ 2 ^ 20
  unfold _root_.ReductionDsl.ghostStBlocks
  exact Nat.max_le.2 ⟨by norm_num, Nat.max_le.2 ⟨hpq, Nat.max_le.2 ⟨hrc, Nat.max_le.2 ⟨hce, hep⟩⟩⟩⟩

/-- `KEOK` rule for `.ghostStateJoin` on `ghostJoinPartsShpW epMax` (`epMax ≤ 2 ^ 144`):
runs in `≤ 1,700,000,000` (`1.7B`) dynamic extra steps and produces `GhostSnapWFW epMax`. -/
theorem KEOK.ghostStateJoin {S : Setup} {ℓ w cap epMax : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w)
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    (hep144 : epMax ≤ 2 ^ 144)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {a : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ ghostPartsT}
    (hpa : ExprOps IsPureE2EOp a) {Ba : ℕ}
    (ha : KEOK S ℓ w cap MP hWin qc Q_dom P a
      (fun _ p => Sat (aEnc ℓ Pt) ghostPartsT (ghostJoinPartsShpW epMax) p) Ba) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (atomicPureOpE .ghostStateJoin a)
      (fun _ g => GhostSnapWFW epMax g ∧
        Sat (aEnc ℓ Pt) GhostStT (2 ^ 20, 2 ^ 25) g)
      (Ba + 1700000000) := by
  obtain ⟨hw64, hw192⟩ := ramWordWindow_ge64 hWin
  refine KEOK.atomicPureOp_of .ghostStateJoin hpa (ioMax := 2 ^ 20) ha
    (fun _ p _ hpa0 => by
      obtain ⟨hgWF, hvFit, hioLe, _⟩ := ghostJoinEval_wfW_and_fits (ℓ := ℓ) (Pt := Pt)
        hw64 hw192 hep144 hpa0
      exact ⟨hvFit, hioLe, hgWF, ghostSnapWFW_sat_ghostSt hep144 hgWF⟩)
    (fits_opFitsK_const hWin (by decide)) (fun _ => rfl)
    (by have hcost : AtomicPureOp.cost ℓ .ghostStateJoin = 16 := rfl; rw [hcost]; omega)

private theorem ty_io_list_cons {S₀ : Sig} {t : Ty S₀} (x : t.denote) (xs : List t.denote) :
    (Ty.list t).io (x :: xs) = t.io x + (Ty.list t).io xs := by
  simp only [Ty.io, List.map_cons, List.sum_cons]; omega

private theorem layEnc_sLay_list_nil {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {t : Ty (atomicSig ℓ Pt)} (htL : (Ty.list t).NoTbl) :
    (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.list t) htL) []).length = 1 := by
  simp only [sLay, layEnc, Computational.Proofs.WordRAM.Native.Layout.layEncList,
    List.length_singleton]

private theorem layEnc_sLay_list_cons {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {t : Ty (atomicSig ℓ Pt)} (htL : (Ty.list t).NoTbl) (ht : t.NoTbl)
    (x : t.denote) (xs : List t.denote) :
    (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.list t) htL) (x :: xs)).length =
      1 + (layEnc (aEnc ℓ Pt) (sLay ℓ Pt t ht) x).length +
        (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.list t) htL) xs).length := by
  have hprf : htL = ht := Subsingleton.elim _ _
  subst hprf
  simp only [sLay, layEnc, Computational.Proofs.WordRAM.Native.Layout.layEncList,
    List.length_cons, List.length_append]
  omega

private theorem layEnc_sLay_opt_none {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {t : Ty (atomicSig ℓ Pt)} (ht : (Ty.opt t).NoTbl) :
    (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.opt t) ht) none).length = 1 := by
  simp only [sLay, layEnc, List.length_singleton]

private theorem layEnc_sLay_opt_some {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {t : Ty (atomicSig ℓ Pt)} (htO : (Ty.opt t).NoTbl) (ht : t.NoTbl) (a : t.denote) :
    (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.opt t) htO) (some a)).length =
      1 + (layEnc (aEnc ℓ Pt) (sLay ℓ Pt t ht) a).length := by
  have hprf : htO = ht := Subsingleton.elim _ _
  subst hprf
  simp only [sLay, layEnc, List.length_cons]
  omega

private theorem layEnc_sLay_prod {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {t u : Ty (atomicSig ℓ Pt)} (hp : (Ty.prod t u).NoTbl) (ht : t.NoTbl) (hu : u.NoTbl)
    (a : t.denote) (b : u.denote) :
    (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.prod t u) hp) (a, b)).length =
      (layEnc (aEnc ℓ Pt) (sLay ℓ Pt t ht) a).length +
        (layEnc (aEnc ℓ Pt) (sLay ℓ Pt u hu) b).length := by
  simp only [sLay, layEnc, List.length_append]

private theorem layEnc_sLay_base {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (b : AtomicSort) (hb : (Ty.base (S := atomicSig ℓ Pt) b).NoTbl)
    (v : (atomicSig ℓ Pt).den b) :
    (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.base b) hb) v).length = (aEnc ℓ Pt b v).length := by
  simp only [sLay, layEnc]

private theorem bytes_io_le_aEnc {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (m : ℕ+) (bs : Bytes) :
    AtomicSort.io ℓ Pt (.bytes m) bs ≤ (aEnc ℓ Pt (.bytes m) bs).length := by
  dsimp only [AtomicSort.io]
  rw [aEnc_bytes_length]
  omega

private theorem bytes_io_le_of_aEnc_le {ℓ Lbit : ℕ} {Pt : Type} [BitCodec Pt] {bs : Bytes}
    (h : (aEnc ℓ Pt (.bytes 32) bs).length ≤ Lbit) :
    AtomicSort.io ℓ Pt (.bytes 32) bs ≤ Lbit / 288 + 2 := by
  have h9 := aEnc_bytes_length ℓ Pt 32 bs
  dsimp only [AtomicSort.io]
  omega

private theorem bytes_sub_bounds {ℓ w Lbit : ℕ} {Pt : Type} [BitCodec Pt]
    (hLfit : Fits w Lbit) {c ys : Bytes} (hc : (aEnc ℓ Pt (.bytes 32) c).length ≤ Lbit)
    (hys : ys.length ≤ c.length) :
    (aEnc ℓ Pt (.bytes 32) ys).length ≤ Lbit ∧ ValFitsW w (aEnc ℓ Pt) (B 32) ys ∧
      AtomicSort.io ℓ Pt (.bytes 32) ys ≤ Lbit / 288 + 2 := by
  have h9c := aEnc_bytes_length ℓ Pt 32 c
  have h9y := aEnc_bytes_length ℓ Pt 32 ys
  have hyL : (aEnc ℓ Pt (.bytes 32) ys).length ≤ Lbit := by omega
  exact ⟨hyL, lt_of_le_of_lt hyL hLfit, bytes_io_le_of_aEnc_le hyL⟩

/-- Universal linear `io ≤ layEnc.length` bound on `spqrPrevEntryT`, `spqrDirT`, `spqrEpochLinkT`,
and `spqrChainT` (`(spqrChainT).io ch ≤ (layEnc ... ch).length + 20`). -/
private theorem spqrPrevEntries_io_le_layEnc {ℓ : ℕ} {Pt : Type} [BitCodec Pt] :
    ∀ es : List (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt)).denote,
      (Ty.list (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt))).io es ≤
        (layEnc (aEnc ℓ Pt)
          (sLay ℓ Pt (.list (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt))) (adm_noTbl _ rfl)) es).length
  | [] => by
      have h0 : (Ty.list (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt))).io [] = 1 := rfl
      rw [h0, layEnc_sLay_list_nil]
  | (u, k) :: rest => by
      have ih := spqrPrevEntries_io_le_layEnc rest
      have hu : (aEnc ℓ Pt .u32 u).length = 32 := encode_bv_length _
      have hk : (aEnc ℓ Pt .bv256 k).length = 256 := encode_bv_length _
      rw [ty_io_list_cons, layEnc_sLay_list_cons _ (adm_noTbl _ rfl)]
      have hpe : (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt)).io (u, k) = 3 := rfl
      have hlen : (layEnc (aEnc ℓ Pt)
          (sLay ℓ Pt (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt)) (adm_noTbl _ rfl)) (u, k)).length =
          (aEnc ℓ Pt .u32 u).length + (aEnc ℓ Pt .bv256 k).length := by
        rw [layEnc_sLay_prod _ (adm_noTbl _ rfl) (adm_noTbl _ rfl),
          layEnc_sLay_base, layEnc_sLay_base]
      omega

private theorem spqrDirOpt_io_le_layEnc {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (d? : Option (spqrDirT (ℓ := ℓ) (Pt := Pt)).denote) :
    (Ty.opt (spqrDirT (ℓ := ℓ) (Pt := Pt))).io d? ≤
      (layEnc (aEnc ℓ Pt)
        (sLay ℓ Pt (.opt (spqrDirT (ℓ := ℓ) (Pt := Pt))) (adm_noTbl _ rfl)) d?).length := by
  cases d? with
  | none =>
      have h0 : (Ty.opt (spqrDirT (ℓ := ℓ) (Pt := Pt))).io none = 1 := rfl
      rw [h0, layEnc_sLay_opt_none]
  | some d =>
      rcases d with ⟨ctr, next, es, tail⟩
      have hc : (aEnc ℓ Pt .u32 ctr).length = 32 := encode_bv_length _
      have hn := bytes_io_le_aEnc (ℓ := ℓ) (Pt := Pt) 32 next
      have he := spqrPrevEntries_io_le_layEnc (ℓ := ℓ) (Pt := Pt) es
      have ht := bytes_io_le_aEnc (ℓ := ℓ) (Pt := Pt) 35 tail
      have hio : (Ty.opt (spqrDirT (ℓ := ℓ) (Pt := Pt))).io (some (ctr, (next, (es, tail)))) =
          5 + AtomicSort.io ℓ Pt (.bytes 32) next +
            (Ty.list (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt))).io es +
            AtomicSort.io ℓ Pt (.bytes 35) tail := by
        dsimp only [spqrDirT, U32, B, Ty.io]
        have hu : AtomicSort.io ℓ Pt .u32 ctr = 1 := rfl
        rw [hu]; omega
      have hlen : (layEnc (aEnc ℓ Pt)
          (sLay ℓ Pt (.opt (spqrDirT (ℓ := ℓ) (Pt := Pt))) (adm_noTbl _ rfl))
          (some (ctr, (next, (es, tail))))).length =
          1 + (aEnc ℓ Pt .u32 ctr).length + (aEnc ℓ Pt (.bytes 32) next).length +
            (layEnc (aEnc ℓ Pt)
              (sLay ℓ Pt (.list (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt))) (adm_noTbl _ rfl)) es).length +
            (aEnc ℓ Pt (.bytes 35) tail).length := by
        rw [layEnc_sLay_opt_some _ (adm_noTbl _ rfl),
          layEnc_sLay_prod _ (adm_noTbl _ rfl) (adm_noTbl _ rfl),
          layEnc_sLay_prod _ (adm_noTbl _ rfl) (adm_noTbl _ rfl),
          layEnc_sLay_prod _ (adm_noTbl _ rfl) (adm_noTbl _ rfl),
          layEnc_sLay_base, layEnc_sLay_base, layEnc_sLay_base]
        omega
      omega

private theorem spqrLinks_io_le_layEnc {ℓ : ℕ} {Pt : Type} [BitCodec Pt] :
    ∀ lks : List (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).denote,
      (Ty.list (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt))).io lks ≤
        (layEnc (aEnc ℓ Pt)
          (sLay ℓ Pt (.list (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt))) (adm_noTbl _ rfl)) lks).length
  | [] => by
      have h0 : (Ty.list (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt))).io [] = 1 := rfl
      rw [h0, layEnc_sLay_list_nil]
  | (s?, r?) :: rest => by
      have hs := spqrDirOpt_io_le_layEnc (ℓ := ℓ) (Pt := Pt) s?
      have hr := spqrDirOpt_io_le_layEnc (ℓ := ℓ) (Pt := Pt) r?
      have ih := spqrLinks_io_le_layEnc rest
      rw [ty_io_list_cons, layEnc_sLay_list_cons _ (adm_noTbl _ rfl)]
      have hpr : (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).io (s?, r?) =
          1 + (Ty.opt (spqrDirT (ℓ := ℓ) (Pt := Pt))).io s? +
            (Ty.opt (spqrDirT (ℓ := ℓ) (Pt := Pt))).io r? := rfl
      have hlen : (layEnc (aEnc ℓ Pt)
          (sLay ℓ Pt (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)) (adm_noTbl _ rfl)) (s?, r?)).length =
          (layEnc (aEnc ℓ Pt)
            (sLay ℓ Pt (.opt (spqrDirT (ℓ := ℓ) (Pt := Pt))) (adm_noTbl _ rfl)) s?).length +
          (layEnc (aEnc ℓ Pt)
            (sLay ℓ Pt (.opt (spqrDirT (ℓ := ℓ) (Pt := Pt))) (adm_noTbl _ rfl)) r?).length := by
        rw [layEnc_sLay_prod _ (adm_noTbl _ rfl) (adm_noTbl _ rfl)]
      omega

theorem spqrChainT_io_le_layEnc {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (ch : (spqrChainT (ℓ := ℓ) (Pt := Pt)).denote) :
    (spqrChainT (ℓ := ℓ) (Pt := Pt)).io ch ≤
      (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (spqrChainT (ℓ := ℓ) (Pt := Pt)) (adm_noTbl _ rfl)) ch).length + 20 := by
  rcases ch with ⟨dir, curEp, lks, nextRoot, sendEp, params?⟩
  have hl := spqrLinks_io_le_layEnc (ℓ := ℓ) (Pt := Pt) lks
  have hr := bytes_io_le_aEnc (ℓ := ℓ) (Pt := Pt) 32 nextRoot
  have hd : (aEnc ℓ Pt .u32 dir).length = 32 := encode_bv_length _
  have hc : (aEnc ℓ Pt .u64 curEp).length = 64 := encode_bv_length _
  have hs : (aEnc ℓ Pt .u64 sendEp).length = 64 := encode_bv_length _
  have hp : (Ty.opt (spqrParamsT (ℓ := ℓ) (Pt := Pt))).io params? ≤ 4 := by
    cases params? with
    | none => change 1 ≤ 4; omega
    | some pr => change 1 + (1 + 1 + 1) ≤ 4; omega
  have hio : (spqrChainT (ℓ := ℓ) (Pt := Pt)).io (dir, (curEp, (lks, (nextRoot, (sendEp, params?))))) =
      8 + (Ty.list (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt))).io lks +
        AtomicSort.io ℓ Pt (.bytes 32) nextRoot +
        (Ty.opt (spqrParamsT (ℓ := ℓ) (Pt := Pt))).io params? := by
    dsimp only [spqrChainT, U32, U64, B, Ty.io]
    have h1 : AtomicSort.io ℓ Pt .u32 dir = 1 := rfl
    have h2 : AtomicSort.io ℓ Pt .u64 curEp = 1 := rfl
    have h3 : AtomicSort.io ℓ Pt .u64 sendEp = 1 := rfl
    rw [h1, h2, h3]; omega
  have hlen : (layEnc (aEnc ℓ Pt)
      (sLay ℓ Pt (spqrChainT (ℓ := ℓ) (Pt := Pt)) (adm_noTbl _ rfl))
      (dir, (curEp, (lks, (nextRoot, (sendEp, params?)))))).length =
      (aEnc ℓ Pt .u32 dir).length + (aEnc ℓ Pt .u64 curEp).length +
        (layEnc (aEnc ℓ Pt)
          (sLay ℓ Pt (.list (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt))) (adm_noTbl _ rfl)) lks).length +
        (aEnc ℓ Pt (.bytes 32) nextRoot).length + (aEnc ℓ Pt .u64 sendEp).length +
        (layEnc (aEnc ℓ Pt)
          (sLay ℓ Pt (.opt (spqrParamsT (ℓ := ℓ) (Pt := Pt))) (adm_noTbl _ rfl)) params?).length := by
    simp only [spqrChainT, U32, U64, B, sLay, layEnc, List.length_append]
    omega
  omega

private theorem xq17_static_op_of {S : Setup} {ℓ w Kmax capMax rawMax qMax B : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (o : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : (modelRawTbl ℓ Pt (keyIndSpec S) MP o).isSome = true)
    (hdynF : isDynAnsE2EOp o = false) (hpowF : isPow8E2EOp o = false)
    (hk : layK (sLay ℓ Pt _ (adm_noTbl _ (e2eOpCod_adm MP
      (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) o ho))) ≤ Kmax)
    (hcap : e2eOpGuardCap ℓ o ≤ capMax) (hraw : e2eOpRawExt ℓ o 0 ≤ rawMax)
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom (.inl (.inl ⟨o, ho⟩))).denote)
    (hqlen : (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (.inl (.inl ⟨o, ho⟩)) x)).length ≤ qMax)
    (hB : 321 * qMax + 2 * rawMax + (Kmax + 1) * (capMax + 1) + 10 * 192 + 5506 ≤ B) :
    (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)).XQ
      (.inl (.inl ⟨o, ho⟩)) x + 6 ≤ B := by
  have hw192 : w ≤ 192 := (ramWordWindow_ge64 hWin).2
  rw [xq17_op_eq S ℓ w (2 ^ 20) Pt MP (hwPos hWin) (hwFour hWin) ⟨o, ho⟩ x]
  have h1 := compKindQueryCode_XQ_static_le S ℓ w (2 ^ 20) Pt MP (hwPos hWin) (hwFour hWin)
    o ho hdynF hpowF x
  dsimp only at h1
  have hmul := Nat.mul_le_mul (Nat.add_le_add_right hk 1) (Nat.add_le_add_right hcap 1)
  change (compKindQueryCode S ℓ Pt MP w (hwPos hWin) (hwFour hWin) (2 ^ 20)).XQ
      (.inl (.inl ⟨o, ho⟩)) x ≤
    321 * (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ (.inl (.inl ⟨o, ho⟩)) x)).length +
      _ + _ + 10 * w + 5500 at h1
  omega

/-- Sharp `XQ + 6` bound (`≤ 62,500,000,000` = `62.5B`) on `.spqrChainAddEpoch` when `qlen ≤ 6,100,000`. -/
theorem xq17_spqrChainAddEpoch_le (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (ho : (modelRawTbl ℓ Pt (keyIndSpec S) MP
      (.inr (.inr (.inr (.inl .spqrChainAddEpoch))))).isSome = true)
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom
      (.inl (.inl ⟨.inr (.inr (.inr (.inl .spqrChainAddEpoch))), ho⟩))).denote)
    (hqlen : (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (.inl (.inl ⟨.inr (.inr (.inr (.inl .spqrChainAddEpoch))), ho⟩)) x)).length ≤ 6100000) :
    (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)).XQ
      (.inl (.inl ⟨.inr (.inr (.inr (.inl .spqrChainAddEpoch))), ho⟩)) x + 6 ≤ 62500000000 :=
  xq17_static_op_of (Kmax := 10000) (capMax := 6000000) (rawMax := 2 ^ 23) MP hWin _ ho rfl rfl
    (e2eOpCod_layK_le MP (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) _ ho)
    le_rfl le_rfl x hqlen (by decide)

/-- Sharp `XQ + 6` bound (`≤ 12,500,000,000` = `12.5B`) on any static `MPrimG` op with
`e2eOpGuardCap ≤ 2 ^ 20`, `e2eOpRawExt ≤ 2 ^ 20`, and `qlen ≤ 6,200,000`. -/
theorem xq17_medium_static_op_le (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (o : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : (modelRawTbl ℓ Pt (keyIndSpec S) MP o).isSome = true)
    (hdynF : isDynAnsE2EOp o = false) (hpowF : isPow8E2EOp o = false)
    (hcap20 : e2eOpGuardCap ℓ o ≤ 2 ^ 20)
    (hraw20 : e2eOpRawExt ℓ o 0 ≤ 2 ^ 20)
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom (.inl (.inl ⟨o, ho⟩))).denote)
    (hqlen : (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (.inl (.inl ⟨o, ho⟩)) x)).length ≤ 6200000) :
    (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)).XQ
      (.inl (.inl ⟨o, ho⟩)) x + 6 ≤ 12500000000 :=
  xq17_static_op_of MP hWin o ho hdynF hpowF
    (e2eOpCod_layK_le MP (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) o ho)
    hcap20 hraw20 x hqlen (by decide)

/-- Tight `XQ + 6` bound (`≤ 450,000`) on tiny fixed-width static `MPrimG` ops inside `25,000`-step
loops (`.chainStep` and `.spqrChainNextKey`, where `layK ≤ 50`, `cap ≤ 1024`, `rawExt ≤ 4096`,
`qlen ≤ 1024`). -/
theorem xq17_tiny_static_op_le (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (o : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : (modelRawTbl ℓ Pt (keyIndSpec S) MP o).isSome = true)
    (hdynF : isDynAnsE2EOp o = false) (hpowF : isPow8E2EOp o = false)
    (hk50 : layK (sLay ℓ Pt _ (adm_noTbl _ (e2eOpCod_adm MP
      (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) o ho))) ≤ 50)
    (hcap : e2eOpGuardCap ℓ o ≤ 1024)
    (hraw : e2eOpRawExt ℓ o 0 ≤ 4096)
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom (.inl (.inl ⟨o, ho⟩))).denote)
    (hqlen : (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (.inl (.inl ⟨o, ho⟩)) x)).length ≤ 1024) :
    (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)).XQ
      (.inl (.inl ⟨o, ho⟩)) x + 6 ≤ 450000 :=
  xq17_static_op_of MP hWin o ho hdynF hpowF hk50 hcap hraw x hqlen (by decide)

/-- `Caps w` for `spqrStatePartsConstShp` (`64 ≤ w`). -/
theorem caps_spqrStatePartsConstShp {ℓ w : ℕ} {Pt : Type} (hw64 : 64 ≤ w) :
    Caps w (.opt (spqrStatePartsT (ℓ := ℓ) (Pt := Pt))) spqrStatePartsConstShp := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hf : ∀ k, k < 2 ^ 64 → Fits w k := fun k hk => lt_of_lt_of_le hk h2pow
  dsimp only [spqrStatePartsT, spqrVnT, spqrChainT, spqrEpochLinkT, spqrDirT, spqrPrevEntryT,
    spqrParamsT, U32, U64, BV256, B, spqrStatePartsConstShp, Caps]
  refine ⟨hf _ (by omega), ⟨⟨hf _ (by omega), ⟨hf _ (by omega), ⟨hf _ (by omega),
      ⟨hf _ (by omega), hf _ (by omega)⟩⟩⟩⟩,
    ⟨hf _ (by omega), ⟨hf _ (by omega), ⟨⟨hf _ (by omega),
      ⟨⟨hf _ (by omega), ⟨hf _ (by omega), ⟨⟨hf _ (by omega),
          ⟨hf _ (by omega), hf _ (by omega)⟩⟩, hf _ (by omega)⟩⟩⟩,
       ⟨hf _ (by omega), ⟨hf _ (by omega), ⟨⟨hf _ (by omega),
          ⟨hf _ (by omega), hf _ (by omega)⟩⟩, hf _ (by omega)⟩⟩⟩⟩⟩,
     ⟨hf _ (by omega), ⟨hf _ (by omega), ⟨hf _ (by omega), hf _ (by omega)⟩⟩⟩⟩⟩⟩⟩⟩

private theorem prevEntries_io_le_of_sat {ℓ : ℕ} {Pt : Type} [BitCodec Pt] :
    ∀ es : List (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt)).denote,
      (Ty.list (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt))).io es = 1 + 3 * es.length
  | [] => rfl
  | (u, k) :: rest => by
      have ih := prevEntries_io_le_of_sat rest
      rw [ty_io_list_cons]
      have hpe : (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt)).io (u, k) = 3 := rfl
      simp only [List.length_cons]
      omega

private theorem spqrDirOpt_io_le_of_sat {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (d? : Option (spqrDirT (ℓ := ℓ) (Pt := Pt)).denote)
    (hs : Sat (aEnc ℓ Pt) (.opt (spqrDirT (ℓ := ℓ) (Pt := Pt)))
      ((1, 32), ((2, 577), ((2201, ((1, 32), (1, 256))), (1, 316)))) d?) :
    (Ty.opt (spqrDirT (ℓ := ℓ) (Pt := Pt))).io d? ≤ 8820 := by
  cases d? with
  | none => change 1 ≤ 8820; omega
  | some d =>
      rcases d with ⟨ctr, next, es, tail⟩
      have hn : (next.length + 31) / 32 ≤ 2 := hs.2.1.1
      have he : es.length ≤ 2201 := hs.2.2.1.1
      have ht : (tail.length + 34) / 35 ≤ 1 := hs.2.2.2.1
      have hpe := prevEntries_io_le_of_sat (ℓ := ℓ) (Pt := Pt) es
      have hio : (Ty.opt (spqrDirT (ℓ := ℓ) (Pt := Pt))).io (some (ctr, (next, (es, tail)))) =
          5 + ((next.length + 31) / 32 + 1) +
            (Ty.list (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt))).io es +
            ((tail.length + 31) / 32 + 1) := by
        dsimp only [spqrDirT, U32, B, Ty.io]
        have hu : AtomicSort.io ℓ Pt .u32 ctr = 1 := rfl
        have hnb : AtomicSort.io ℓ Pt (.bytes 32) next = (next.length + 31) / 32 + 1 := rfl
        have htb : AtomicSort.io ℓ Pt (.bytes 35) tail = (tail.length + 31) / 32 + 1 := rfl
        rw [hu, hnb, htb]; omega
      omega

private theorem spqrLinks_io_le_of_sat {ℓ : ℕ} {Pt : Type} [BitCodec Pt] :
    ∀ lks : List (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).denote,
      (∀ lk ∈ lks, Sat (aEnc ℓ Pt) (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt))
        (((1, 32), ((2, 577), ((2201, ((1, 32), (1, 256))), (1, 316)))),
         ((1, 32), ((2, 577), ((2201, ((1, 32), (1, 256))), (1, 316))))) lk) →
      (Ty.list (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt))).io lks ≤ 1 + 17642 * lks.length
  | [], _ => by change 1 ≤ 1; omega
  | (s?, r?) :: rest, h => by
      have h0 := h (s?, r?) List.mem_cons_self
      have hs := spqrDirOpt_io_le_of_sat (ℓ := ℓ) (Pt := Pt) s? h0.1
      have hr := spqrDirOpt_io_le_of_sat (ℓ := ℓ) (Pt := Pt) r? h0.2
      have ih := spqrLinks_io_le_of_sat rest (fun x hx => h x (List.mem_cons_of_mem _ hx))
      rw [ty_io_list_cons]
      have hpr : (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).io (s?, r?) =
          1 + (Ty.opt (spqrDirT (ℓ := ℓ) (Pt := Pt))).io s? +
            (Ty.opt (spqrDirT (ℓ := ℓ) (Pt := Pt))).io r? := rfl
      simp only [List.length_cons]
      omega

theorem spqrStateParts_io_le_of_constShp {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (y : Option (spqrStatePartsT (ℓ := ℓ) (Pt := Pt)).denote)
    (hy : Sat (aEnc ℓ Pt) (.opt (spqrStatePartsT (ℓ := ℓ) (Pt := Pt))) spqrStatePartsConstShp y) :
    (Ty.opt (spqrStatePartsT (ℓ := ℓ) (Pt := Pt))).io y ≤ 80000 := by
  cases y with
  | none => change 1 ≤ 80000; omega
  | some p =>
      rcases p with ⟨v1?, vn?, ch?⟩
      have hv1 : (Ty.opt (B (ℓ := ℓ) (Pt := Pt) 32)).io v1? ≤ 2002 := by
        cases v1? with
        | none => change 1 ≤ 2002; omega
        | some v1 =>
            have hb : (v1.length + 31) / 32 ≤ 2000 := hy.1.1
            dsimp only [B, Ty.io, AtomicSort.io]; omega
      have hvn : (Ty.opt (spqrVnT (ℓ := ℓ) (Pt := Pt))).io vn? ≤ 20 := by
        cases vn? with
        | none => change 1 ≤ 20; omega
        | some vn =>
            rcases vn with ⟨ak, u1, u2, pr?⟩
            have hak : (ak.length + 31) / 32 ≤ 2 := hy.2.1.1.1
            have hpr : (Ty.opt (spqrParamsT (ℓ := ℓ) (Pt := Pt))).io pr? ≤ 4 := by
              cases pr? with
              | none => change 1 ≤ 4; omega
              | some _ => change 1 + (1 + 1 + 1) ≤ 4; omega
            have hio : (Ty.opt (spqrVnT (ℓ := ℓ) (Pt := Pt))).io (some (ak, (u1, (u2, pr?)))) =
                6 + ((ak.length + 31) / 32 + 1) + (Ty.opt (spqrParamsT (ℓ := ℓ) (Pt := Pt))).io pr? := by
              dsimp only [spqrVnT, U32, B, Ty.io]
              have hb : AtomicSort.io ℓ Pt (.bytes 32) ak = (ak.length + 31) / 32 + 1 := rfl
              have h1 : AtomicSort.io ℓ Pt .u32 u1 = 1 := rfl
              have h2 : AtomicSort.io ℓ Pt .u32 u2 = 1 := rfl
              rw [hb, h1, h2]; omega
            omega
      have hch : (Ty.opt (spqrChainT (ℓ := ℓ) (Pt := Pt))).io ch? ≤ 71000 := by
        cases ch? with
        | none => change 1 ≤ 71000; omega
        | some ch =>
            rcases ch with ⟨d0, e0, lks, nr, se0, pr?⟩
            have hlL : lks.length ≤ 4 := hy.2.2.2.2.1.1
            have hlIo := spqrLinks_io_le_of_sat (ℓ := ℓ) (Pt := Pt) lks hy.2.2.2.2.1.2
            have hnr : (nr.length + 31) / 32 ≤ 2 := hy.2.2.2.2.2.1.1
            have hpr : (Ty.opt (spqrParamsT (ℓ := ℓ) (Pt := Pt))).io pr? ≤ 4 := by
              cases pr? with
              | none => change 1 ≤ 4; omega
              | some _ => change 1 + (1 + 1 + 1) ≤ 4; omega
            have hio : (Ty.opt (spqrChainT (ℓ := ℓ) (Pt := Pt))).io
                (some (d0, (e0, (lks, (nr, (se0, pr?)))))) =
                9 + (Ty.list (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt))).io lks +
                  ((nr.length + 31) / 32 + 1) +
                  (Ty.opt (spqrParamsT (ℓ := ℓ) (Pt := Pt))).io pr? := by
              dsimp only [spqrChainT, U32, U64, B, Ty.io]
              have hb : AtomicSort.io ℓ Pt (.bytes 32) nr = (nr.length + 31) / 32 + 1 := rfl
              have h1 : AtomicSort.io ℓ Pt .u32 d0 = 1 := rfl
              have h2 : AtomicSort.io ℓ Pt .u64 e0 = 1 := rfl
              have h3 : AtomicSort.io ℓ Pt .u64 se0 = 1 := rfl
              rw [hb, h1, h2, h3]; omega
            omega
      have htot : (Ty.opt (spqrStatePartsT (ℓ := ℓ) (Pt := Pt))).io (some (v1?, (vn?, ch?))) =
          3 + (Ty.opt (B (ℓ := ℓ) (Pt := Pt) 32)).io v1? +
            (Ty.opt (spqrVnT (ℓ := ℓ) (Pt := Pt))).io vn? +
            (Ty.opt (spqrChainT (ℓ := ℓ) (Pt := Pt))).io ch? := by
        dsimp only [spqrStatePartsT, Ty.io]; omega
      omega

/-- `KEOK` rule for `.spqrStateSplit` on `bs.length ≤ 2 ^ 22`: runs in `≤ 400,000,000` (`0.4B`)
steps and produces `spqrStatePartsConstShp` (`(spqrStatePartsT).io p ≤ 80000`). -/
theorem KEOK.spqrStateSplit {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {a : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (B 32)}
    (hpa : ExprOps IsPureE2EOp a) {Ba : ℕ}
    (ha : KEOK S ℓ w cap MP hWin qc Q_dom P a (fun _ bs => bs.length ≤ 2 ^ 22) Ba) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (atomicPureOpE .spqrStateSplit a)
      (fun _ y => Sat (aEnc ℓ Pt) (.opt spqrStatePartsT) spqrStatePartsConstShp y ∧
        (Ty.opt (spqrStatePartsT (ℓ := ℓ) (Pt := Pt))).io y ≤ 80000)
      (Ba + 400000000) := by
  have hw64 := (ramWordWindow_ge64 hWin).1
  refine KEOK.atomicPureOp_of .spqrStateSplit hpa (ioMax := 212000) ha (fun _ bs _ hbs => ?_)
    (fits_opFitsK_const hWin (by decide)) (fun _ => rfl)
    (by have hcost : AtomicPureOp.cost ℓ .spqrStateSplit = 11200 := rfl; rw [hcost]; omega)
  have hbsSat : Sat (aEnc ℓ Pt) (B 32) (2 ^ 17, 9 * 2 ^ 22 + 1) bs :=
    ⟨by show (bs.length + 31) / 32 ≤ 2 ^ 17; omega,
     by show (aEnc ℓ Pt (.bytes 32) bs).length ≤ 9 * 2 ^ 22 + 1; rw [aEnc_bytes_length]; omega⟩
  have hy := (outerPureHooks_sound ℓ Pt hPt .spqrStateSplit (2 ^ 17, 9 * 2 ^ 22 + 1) bs hbsSat).1
  have hioY := spqrStateParts_io_le_of_constShp (spqrSplitEval bs) hy
  have hdomIo : (B (ℓ := ℓ) (Pt := Pt) 32).io bs ≤ 131073 := by
    show (bs.length + 31) / 32 + 1 ≤ 131073; omega
  exact ⟨valFitsW_of_sat (aEnc ℓ Pt) w (.opt spqrStatePartsT) spqrStatePartsConstShp _
    (caps_spqrStatePartsConstShp hw64) hy,
    by change (B 32).io bs + (Ty.opt spqrStatePartsT).io (spqrSplitEval bs) ≤ 212000; omega,
    hy, hioY⟩

/-- `KEOK` rule for `.spqrStateJoin` when `(spqrStatePartsT).io p ≤ 6,300,000`:
runs in `≤ 10,200,000,000` (`10.2B`) steps and produces `Sat (aEnc ℓ Pt) (B 32) (11000, 9 * 352000 + 1)`
(`bs.length ≤ 352000`). -/
theorem KEOK.spqrStateJoin {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w)
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {a : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ spqrStatePartsT}
    (hpa : ExprOps IsPureE2EOp a) {Ba : ℕ}
    (ha : KEOK S ℓ w cap MP hWin qc Q_dom P a
      (fun _ p => (spqrStatePartsT (ℓ := ℓ) (Pt := Pt)).io p ≤ 6300000) Ba) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (atomicPureOpE .spqrStateJoin a)
      (fun _ bs => Sat (aEnc ℓ Pt) (B 32) (11000, 9 * 352000 + 1) bs ∧ bs.length ≤ 352000)
      (Ba + 10200000000) := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (ramWordWindow_ge64 hWin).1
  refine KEOK.atomicPureOp_of .spqrStateJoin hpa (ioMax := 6311001) ha (fun _ p _ hpio => ?_)
    (fits_opFitsK_const hWin (by decide)) (fun _ => rfl)
    (by have hcost : AtomicPureOp.cost ℓ .spqrStateJoin = 11200 := rfl; rw [hcost]; omega)
  have hlen : (spqrJoinEval p).length ≤ 352000 := List.length_take_le (32 * 11000) _
  have hs : Sat (aEnc ℓ Pt) (B 32) (11000, 9 * 352000 + 1) (spqrJoinEval p) :=
    ⟨by show ((spqrJoinEval p).length + 31) / 32 ≤ 11000; omega,
     by show (aEnc ℓ Pt (.bytes 32) (spqrJoinEval p)).length ≤ 9 * 352000 + 1
        rw [aEnc_bytes_length]; omega⟩
  have hcio : (B (ℓ := ℓ) (Pt := Pt) 32).io (spqrJoinEval p) ≤ 11001 := by
    show ((spqrJoinEval p).length + 31) / 32 + 1 ≤ 11001; omega
  have hcapFit : Fits w (9 * 352000 + 1) := lt_of_lt_of_le (by omega) h2pow
  exact ⟨lt_of_le_of_lt hs.2 hcapFit,
    by change (spqrStatePartsT (ℓ := ℓ) (Pt := Pt)).io p + (B 32).io (spqrJoinEval p) ≤ 6311001; omega,
    hs, hlen⟩

/-- Direct `KEOK` rule for `.signalMsgParse` on wire `c : Bytes` with `(aEnc ... c).length ≤ Lbit`
(`16 * w * (Lbit + 32) < 2 ^ w`): runs in `≤ 23 * Lbit + 64 * ℓ + 100000` dynamic steps! -/
theorem KEOK.signalMsgParse {S : Setup} {ℓ w cap Lbit : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w)
    (hFit : Fits w (16 * w * (Lbit + 32)))
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {a : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (B 32)}
    (hpa : ExprOps IsPureE2EOp a) {Ba : ℕ}
    (ha : KEOK S ℓ w cap MP hWin qc Q_dom P a
      (fun _ c => (aEnc ℓ Pt (.bytes 32) c).length ≤ Lbit) Ba) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (atomicPureOpE .signalMsgParse a)
      (fun _ y => ∀ p, y = some p →
        Sat (aEnc ℓ Pt) PK (2, 256) p.1.2.1 ∧
        (aEnc ℓ Pt (.bytes 32) p.2.1).length ≤ Lbit ∧
        (aEnc ℓ Pt (.bytes 32) p.2.2.1).length ≤ Lbit ∧
        (∀ ad, p.2.2.2 = some ad → (aEnc ℓ Pt (.bytes 32) ad).length ≤ Lbit))
      (Ba + 23 * Lbit + 64 * ℓ + 100000) := by
  have hLfit : Fits w Lbit := fits_Lbit_of hWin hFit
  refine KEOK.atomicPureOp_of .signalMsgParse hpa (ioMax := 4 * (Lbit / 288) + 22) ha
    (fun _ c _ hcL => ?_)
    (lt_of_le_of_lt (Nat.mul_le_mul_left (opFitsK * w) (by omega)) hFit) (fun _ => rfl)
    (by have hcost : AtomicPureOp.cost ℓ .signalMsgParse = ℓ / 32 + 18 := rfl; rw [hcost]; omega)
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (ramWordWindow_ge64 hWin).1
  have hcio := (bytes_sub_bounds hLfit hcL (le_refl _)).2.2
  have hsub : ∀ ys : Bytes, ys.length ≤ c.length →
      (aEnc ℓ Pt (.bytes 32) ys).length ≤ Lbit ∧ ValFitsW w (aEnc ℓ Pt) (B 32) ys ∧
        AtomicSort.io ℓ Pt (.bytes 32) ys ≤ Lbit / 288 + 2 :=
    fun _ hys => bytes_sub_bounds hLfit hcL hys
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [AtomicPureOp.eval]
    split
    · rename_i m _
      have hf : ∀ k, k < 2 ^ 64 → Fits w k := fun _ hk => lt_of_lt_of_le hk h2pow
      refine ⟨⟨by change (BitCodec.encode _).length < 2 ^ w; rw [encode_bv_length]; exact hf 8 (by decide),
               ⟨by change (BitCodec.encode _).length < 2 ^ w; rw [pk_len]; exact hf 256 (by decide),
                ⟨by change (BitCodec.encode _).length < 2 ^ w; rw [encode_bv_length]; exact hf 32 (by decide),
                 by change (BitCodec.encode _).length < 2 ^ w; rw [encode_bv_length]; exact hf 32 (by decide)⟩⟩⟩,
        ⟨(hsub _ (List.length_take_le _ _)).2.1, ⟨(hsub _ (List.length_take_le _ _)).2.1, ?_⟩⟩⟩
      cases m.addresses with
      | none => exact trivial
      | some ad => exact (hsub _ (List.length_take_le _ _)).2.1
    · exact trivial
  · have hcodIo : (Ty.opt (signalParsedT (ℓ := ℓ) (Pt := Pt))).io
        (AtomicPureOp.eval ℓ Pt .signalMsgParse c) ≤ 3 * (Lbit / 288) + 20 := by
      dsimp only [AtomicPureOp.eval]
      split
      · rename_i m _
        have h1 := (hsub _ (List.length_take_le _ m.ciphertext)).2.2
        have h2 := (hsub _ (List.length_take_le _ m.pqRatchet)).2.2
        have h3 : (Ty.opt (Ty.base (S := atomicSig ℓ Pt) (.bytes 32))).io
            (m.addresses.map (·.take c.length)) ≤ Lbit / 288 + 3 := by
          cases m.addresses with
          | none => change 1 ≤ Lbit / 288 + 3; omega
          | some ad => have := (hsub _ (List.length_take_le _ ad)).2.2; dsimp only [Option.map, Ty.io]; omega
        dsimp only [signalParsedT, _root_.ReductionDsl.signalHdrT, U8, U32, PK, B, Ty.io]
        have hu8 : AtomicSort.io ℓ Pt .u8 m.messageVersion = 1 := rfl
        have hpk : AtomicSort.io ℓ Pt .pk m.senderRatchetKey = 2 := rfl
        have hc1 : AtomicSort.io ℓ Pt .u32 m.counter = 1 := rfl
        have hc2 : AtomicSort.io ℓ Pt .u32 m.previousCounter = 1 := rfl
        rw [hu8, hpk, hc1, hc2]; omega
      · change 1 ≤ 3 * (Lbit / 288) + 20; omega
    change AtomicSort.io ℓ Pt (.bytes 32) c +
      (Ty.opt signalParsedT).io (AtomicPureOp.eval ℓ Pt .signalMsgParse c) ≤
      4 * (Lbit / 288) + 22; omega
  · intro p hp
    dsimp only [AtomicPureOp.eval] at hp
    split at hp
    · rename_i m _
      injection hp with hp'; subst hp'
      refine ⟨⟨le_rfl, by change (BitCodec.encode _).length ≤ 256; rw [pk_len]⟩,
        (hsub _ (List.length_take_le _ _)).1, (hsub _ (List.length_take_le _ _)).1, ?_⟩
      intro ad had; dsimp only at had
      rcases hm_ad : m.addresses with _ | ad0
      · rw [hm_ad] at had; cases had
      · rw [hm_ad] at had; injection had with had'; subst had'
        exact (hsub _ (List.length_take_le _ _)).1
    · cases hp

/-- Direct `KEOK` rule for `.spqrParsePreamble` on `b : Bytes` with `(aEnc ... b).length ≤ Lbit`
(`16 * w * (Lbit + 32) < 2 ^ w`): runs in `≤ 12 * Lbit + 50000` dynamic steps! -/
theorem KEOK.spqrParsePreamble {S : Setup} {ℓ w cap Lbit : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w)
    (hFit : Fits w (16 * w * (Lbit + 32)))
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {a : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (B 32)}
    (hpa : ExprOps IsPureE2EOp a) {Ba : ℕ}
    (ha : KEOK S ℓ w cap MP hWin qc Q_dom P a
      (fun _ b => (aEnc ℓ Pt (.bytes 32) b).length ≤ Lbit) Ba) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (atomicPureOpE .spqrParsePreamble a)
      (fun _ y => ∀ p, y = some p → (aEnc ℓ Pt (.bytes 32) p.2.2.2).length ≤ Lbit)
      (Ba + 12 * Lbit + 50000) := by
  have hLfit : Fits w Lbit := fits_Lbit_of hWin hFit
  refine KEOK.atomicPureOp_of .spqrParsePreamble hpa (ioMax := 2 * (Lbit / 288) + 12) ha
    (fun _ b _ hbL => ?_)
    (lt_of_le_of_lt (Nat.mul_le_mul_left (opFitsK * w) (by omega)) hFit) (fun _ => rfl)
    (by have hcost : AtomicPureOp.cost ℓ .spqrParsePreamble = 4 := rfl; rw [hcost]; omega)
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (ramWordWindow_ge64 hWin).1
  have hbio := (bytes_sub_bounds hLfit hbL (le_refl _)).2.2
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [AtomicPureOp.eval]
    split
    · rename_i pr _
      have hf : ∀ k, k < 2 ^ 64 → Fits w k := fun _ hk => lt_of_lt_of_le hk h2pow
      exact ⟨by change (BitCodec.encode pr.version).length < 2 ^ w; rw [encode_bv_length]; exact hf 8 (by decide),
             by change (BitCodec.encode pr.epoch).length < 2 ^ w; rw [encode_bv_length]; exact hf 64 (by decide),
             by change (BitCodec.encode pr.index).length < 2 ^ w; rw [encode_bv_length]; exact hf 32 (by decide),
             (bytes_sub_bounds hLfit hbL (List.length_take_le _ _)).2.1⟩
    · exact trivial
  · have hcodIo : (Ty.opt (.prod U8 (.prod U64 (.prod U32 (B (ℓ := ℓ) (Pt := Pt) 32))))).io
        (AtomicPureOp.eval ℓ Pt .spqrParsePreamble b) ≤ Lbit / 288 + 10 := by
      dsimp only [AtomicPureOp.eval]
      split
      · rename_i pr _
        have h1 := (bytes_sub_bounds hLfit hbL (List.length_take_le _ pr.remaining)).2.2
        dsimp only [U8, U64, U32, B, Ty.io]
        have hv : AtomicSort.io ℓ Pt .u8 pr.version = 1 := rfl
        have he : AtomicSort.io ℓ Pt .u64 pr.epoch = 1 := rfl
        have hi : AtomicSort.io ℓ Pt .u32 pr.index = 1 := rfl
        rw [hv, he, hi]; omega
      · change 1 ≤ Lbit / 288 + 10; omega
    change AtomicSort.io ℓ Pt (.bytes 32) b +
      (Ty.opt (.prod U8 (.prod U64 (.prod U32 (B (ℓ := ℓ) (Pt := Pt) 32))))).io
        (AtomicPureOp.eval ℓ Pt .spqrParsePreamble b) ≤ 2 * (Lbit / 288) + 12; omega
  · intro p hp
    dsimp only [AtomicPureOp.eval] at hp
    split at hp
    · injection hp with hp'; subst hp'
      exact (bytes_sub_bounds hLfit hbL (List.length_take_le _ _)).1
    · cases hp

private theorem caps_hdrConstShp {ℓ w : ℕ} {Pt : Type} (hw64 : 64 ≤ w) :
    Caps w (hdrT (ℓ := ℓ) (Pt := Pt)) hdrConstShp := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hf : ∀ k, k < 2 ^ 64 → Fits w k := fun k hk => lt_of_lt_of_le hk h2pow
  dsimp only [hdrT, PB, PU32, hdrConstShp, Caps]
  exact ⟨hf _ (by omega), hf _ (by omega), hf _ (by omega), hf _ (by omega),
    hf _ (by omega), hf _ (by omega)⟩

private theorem hdrT_io_le_of_sat {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (h : (hdrT (ℓ := ℓ) (Pt := Pt)).denote)
    (hs : Sat (aEnc ℓ Pt) (hdrT (ℓ := ℓ) (Pt := Pt)) hdrConstShp h) :
    (hdrT (ℓ := ℓ) (Pt := Pt)).io h ≤ 70 := by
  rcases h with ⟨ik, ek, spk, opk?, pqspk, ct⟩
  have hik : (ik.length + 31) / 32 ≤ 1 := hs.1.1
  have hek : (ek.length + 31) / 32 ≤ 1 := hs.2.1.1
  have hct : (ct.length + 1567) / 1568 ≤ 1 := hs.2.2.2.2.2.1
  have hopk : (Ty.opt (PU32 (ℓ := ℓ) (Pt := Pt))).io opk? ≤ 2 := by
    cases opk? with
    | none => change 1 ≤ 2; omega
    | some _ => change 1 + 1 ≤ 2; omega
  dsimp only [hdrT, PB, Ty.io, atomicSig, AtomicSort.io]
  omega

/-- Direct `KEOK` rule for `.parsePreKeyWire` on `c : Bytes` with `(aEnc ... c).length ≤ Lbit`
(`16 * w * (Lbit + 128) < 2 ^ w`): runs in `≤ 12 * Lbit + 350000` dynamic steps! -/
theorem KEOK.parsePreKeyWire {S : Setup} {ℓ w cap Lbit : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hFit : Fits w (16 * w * (Lbit + 128)))
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {a : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (B 32)}
    (hpa : ExprOps IsPureE2EOp a) {Ba : ℕ}
    (ha : KEOK S ℓ w cap MP hWin qc Q_dom P a
      (fun _ c => (aEnc ℓ Pt (.bytes 32) c).length ≤ Lbit) Ba) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (atomicPureOpE .parsePreKeyWire a)
      (fun _ y => ∀ p, y = some p →
        Sat (aEnc ℓ Pt) U32 (1, 32) p.1 ∧
        Sat (aEnc ℓ Pt) hdrT hdrConstShp p.2.1 ∧
        (aEnc ℓ Pt (.bytes 32) p.2.2).length ≤ Lbit)
      (Ba + 12 * Lbit + 350000) := by
  have hw64 := (ramWordWindow_ge64 hWin).1
  have hLfit : Fits w Lbit := fits_Lbit_of hWin hFit
  refine KEOK.atomicPureOp_of .parsePreKeyWire hpa (ioMax := 2 * (Lbit / 288) + 82) ha
    (fun _ c _ hcL => ?_)
    (lt_of_le_of_lt (Nat.mul_le_mul_left (opFitsK * w) (by omega)) hFit) (fun _ => rfl)
    (by have hcost : AtomicPureOp.cost ℓ .parsePreKeyWire = 96 := rfl; rw [hcost]; omega)
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hcSat : Sat (aEnc ℓ Pt) (B 32) (Lbit / 288 + 1, Lbit) c :=
    ⟨by have := aEnc_bytes_length ℓ Pt 32 c; show (c.length + 31) / 32 ≤ Lbit / 288 + 1; omega, hcL⟩
  have hySat : Sat (aEnc ℓ Pt) (.opt (.prod U32 (.prod hdrT (B 32))))
      ((1, 32), (hdrConstShp, (Lbit / 288 + 1, Lbit)))
      (AtomicPureOp.eval ℓ Pt .parsePreKeyWire c) :=
    (outerPureHooks_sound ℓ Pt hPt .parsePreKeyWire (Lbit / 288 + 1, Lbit) c hcSat).1
  have hcio := bytes_io_le_of_aEnc_le hcL
  have hcodIo : (Ty.opt (.prod U32 (.prod (hdrT (ℓ := ℓ) (Pt := Pt)) (B 32)))).io
      (AtomicPureOp.eval ℓ Pt .parsePreKeyWire c) ≤ Lbit / 288 + 80 := by
    cases hres : AtomicPureOp.eval ℓ Pt .parsePreKeyWire c with
    | none => change 1 ≤ Lbit / 288 + 80; omega
    | some p =>
        rw [hres] at hySat
        rcases p with ⟨r, h, inn⟩
        have hhio := hdrT_io_le_of_sat h hySat.2.1
        have hiIo := bytes_io_le_of_aEnc_le (show (aEnc ℓ Pt (.bytes 32) inn).length ≤ Lbit from hySat.2.2.2)
        have hio0 : (Ty.opt (.prod U32 (.prod (hdrT (ℓ := ℓ) (Pt := Pt)) (B 32)))).io (some (r, (h, inn))) =
            4 + (hdrT (ℓ := ℓ) (Pt := Pt)).io h + AtomicSort.io ℓ Pt (.bytes 32) inn := by
          change 1 + (1 + AtomicSort.io ℓ Pt .u32 r +
            (1 + (hdrT (ℓ := ℓ) (Pt := Pt)).io h + AtomicSort.io ℓ Pt (.bytes 32) inn)) = _
          have hr1 : AtomicSort.io ℓ Pt .u32 r = 1 := rfl; rw [hr1]; omega
        omega
  exact ⟨valFitsW_of_sat (aEnc ℓ Pt) w (.opt (.prod U32 (.prod hdrT (B 32))))
    ((1, 32), (hdrConstShp, (Lbit / 288 + 1, Lbit))) _
    ⟨lt_of_lt_of_le (by decide : 32 < 2 ^ 64) h2pow, caps_hdrConstShp hw64, hLfit⟩ hySat,
    by change AtomicSort.io ℓ Pt (.bytes 32) c +
        (Ty.opt (.prod U32 (.prod (hdrT (ℓ := ℓ) (Pt := Pt)) (B 32)))).io
          (AtomicPureOp.eval ℓ Pt .parsePreKeyWire c) ≤ 2 * (Lbit / 288) + 82; omega,
    fun p hp => by rw [hp] at hySat; exact ⟨hySat.1, hySat.2.1, hySat.2.2.2⟩⟩

/-- Direct `KEOK` rule for `.partneredInnerBytes` when `hdr` satisfies `hdrConstShp` and `c` has
`(aEnc ... c).length ≤ Lbit` (`16 * w * (Lbit + 128) < 2 ^ w`): runs in `≤ 12 * Lbit + 400000` steps! -/
theorem KEOK.partneredInnerBytes {S : Setup} {ℓ w cap Lbit : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hFit : Fits w (16 * w * (Lbit + 128)))
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {a : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (.prod .bool (.prod U32 (.prod hdrT (B 32))))}
    (hpa : ExprOps IsPureE2EOp a) {Ba : ℕ}
    (ha : KEOK S ℓ w cap MP hWin qc Q_dom P a
      (fun _ x => Sat (aEnc ℓ Pt) hdrT hdrConstShp x.2.2.1 ∧
        (aEnc ℓ Pt (.bytes 32) x.2.2.2).length ≤ Lbit) Ba) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (atomicPureOpE .partneredInnerBytes a)
      (fun _ y => ∀ inn, y = some inn → (aEnc ℓ Pt (.bytes 32) inn).length ≤ Lbit)
      (Ba + 12 * Lbit + 400000) := by
  have hLfit : Fits w Lbit := fits_Lbit_of hWin hFit
  refine KEOK.atomicPureOp_of .partneredInnerBytes hpa (ioMax := 2 * (Lbit / 288) + 83) ha
    (fun _ ⟨ba, reg, hdr, c⟩ _ ⟨hhSat, hcL⟩ => ?_)
    (lt_of_le_of_lt (Nat.mul_le_mul_left (opFitsK * w) (by omega)) hFit) (fun _ => rfl)
    (by have hcost : AtomicPureOp.cost ℓ .partneredInnerBytes = 128 := rfl; rw [hcost]; omega)
  dsimp only at hhSat hcL
  have hrSat : Sat (aEnc ℓ Pt) U32 (1, 32) reg :=
    ⟨le_rfl, by change (BitCodec.encode reg).length ≤ 32; rw [encode_bv_length]⟩
  have hcSat : Sat (aEnc ℓ Pt) (B 32) (Lbit / 288 + 1, Lbit) c :=
    ⟨by have := aEnc_bytes_length ℓ Pt 32 c; show (c.length + 31) / 32 ≤ Lbit / 288 + 1; omega, hcL⟩
  have hySat : Sat (aEnc ℓ Pt) (.opt (B 32)) (Lbit / 288 + 1, Lbit)
      (e2ePartneredInnerBytes ba reg (hdrOfV hdr) c) :=
    (outerPureHooks_sound ℓ Pt hPt .partneredInnerBytes
      ((), ((1, 32), (hdrConstShp, (Lbit / 288 + 1, Lbit))))
      (ba, (reg, (hdr, c))) ⟨trivial, hrSat, hhSat, hcSat⟩).1
  have hhio := hdrT_io_le_of_sat hdr hhSat
  have hcio := bytes_io_le_of_aEnc_le hcL
  have hcodIo : (Ty.opt (B (ℓ := ℓ) (Pt := Pt) 32)).io
      (e2ePartneredInnerBytes ba reg (hdrOfV hdr) c) ≤ Lbit / 288 + 3 := by
    cases hres : e2ePartneredInnerBytes ba reg (hdrOfV hdr) c with
    | none => change 1 ≤ Lbit / 288 + 3; omega
    | some inn =>
        rw [hres] at hySat
        have := bytes_io_le_of_aEnc_le (show (aEnc ℓ Pt (.bytes 32) inn).length ≤ Lbit from hySat.2)
        dsimp only [B, Ty.io]; omega
  have hdomIo : (Ty.prod .bool (.prod U32 (.prod (hdrT (ℓ := ℓ) (Pt := Pt)) (B 32)))).io
      (ba, (reg, (hdr, c))) ≤ Lbit / 288 + 80 := by
    have hd0 : (Ty.prod .bool (.prod U32 (.prod (hdrT (ℓ := ℓ) (Pt := Pt)) (B 32)))).io
        (ba, (reg, (hdr, c))) = 5 + (hdrT (ℓ := ℓ) (Pt := Pt)).io hdr + AtomicSort.io ℓ Pt (.bytes 32) c := by
      change 1 + 1 + (1 + AtomicSort.io ℓ Pt .u32 reg +
        (1 + (hdrT (ℓ := ℓ) (Pt := Pt)).io hdr + AtomicSort.io ℓ Pt (.bytes 32) c)) = _
      have hr1 : AtomicSort.io ℓ Pt .u32 reg = 1 := rfl; rw [hr1]; omega
    omega
  exact ⟨valFitsW_of_sat (aEnc ℓ Pt) w (.opt (B 32)) (Lbit / 288 + 1, Lbit) _ hLfit hySat,
    by change (Ty.prod .bool (.prod U32 (.prod hdrT (B 32)))).io (ba, (reg, (hdr, c))) +
        (Ty.opt (B 32)).io (e2ePartneredInnerBytes ba reg (hdrOfV hdr) c) ≤ 2 * (Lbit / 288) + 83; omega,
    fun inn hinn => by
      change e2ePartneredInnerBytes ba reg (hdrOfV hdr) c = some inn at hinn
      rw [hinn] at hySat; exact hySat.2⟩

/-- Direct `KEOK` rule for `.checkShortCiphertext` on `(c, inner?)` with both byte slices bounded
by `Lbit` (`16 * w * (Lbit + 32) < 2 ^ w`): runs in `≤ 12 * Lbit + 50000` dynamic steps! -/
theorem KEOK.checkShortCiphertext {S : Setup} {ℓ w cap Lbit : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w)
    (hFit : Fits w (16 * w * (Lbit + 32)))
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {a : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (.prod (B 32) (.opt (B 32)))}
    (hpa : ExprOps IsPureE2EOp a) {Ba : ℕ}
    (ha : KEOK S ℓ w cap MP hWin qc Q_dom P a
      (fun _ x => (aEnc ℓ Pt (.bytes 32) x.1).length ≤ Lbit ∧
        (∀ inn, x.2 = some inn → (aEnc ℓ Pt (.bytes 32) inn).length ≤ Lbit)) Ba) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (atomicPureOpE .checkShortCiphertext a)
      (fun _ _ => True)
      (Ba + 12 * Lbit + 50000) := by
  refine KEOK.atomicPureOp_of .checkShortCiphertext hpa (ioMax := 2 * (Lbit / 288) + 7) ha
    (fun _ ⟨c, inn?⟩ _ ⟨hcL, hiL⟩ => ?_)
    (lt_of_le_of_lt (Nat.mul_le_mul_left (opFitsK * w) (by omega)) hFit) (fun _ => rfl)
    (by have hcost : AtomicPureOp.cost ℓ .checkShortCiphertext = 4 := rfl; rw [hcost]; omega)
  dsimp only at hcL hiL
  have hcio := bytes_io_le_of_aEnc_le hcL
  have hiio : (Ty.opt (B (ℓ := ℓ) (Pt := Pt) 32)).io inn? ≤ Lbit / 288 + 3 := by
    cases inn? with
    | none => change 1 ≤ Lbit / 288 + 3; omega
    | some inn => have := bytes_io_le_of_aEnc_le (hiL inn rfl); dsimp only [B, Ty.io]; omega
  exact ⟨trivial,
    by change (1 + AtomicSort.io ℓ Pt (.bytes 32) c + (Ty.opt (B 32)).io inn?) + 1 ≤
        2 * (Lbit / 288) + 7; omega,
    trivial⟩

end SessionToolkit

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
