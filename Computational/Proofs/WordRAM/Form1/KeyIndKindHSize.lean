/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Pqxdh.Bound
public import Computational.Proofs.LegacySpec.Pqxdh.Security.Headline  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.AtomicLift -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.KindedCost
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigBoundsCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDhProofs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeySigWire
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDhWire
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndGapDhProofsBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndSigKemBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndHoist
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableCost
import Computational.Proofs.SignalPqxdh.Security.ReductionsKeyInd1KeySigKem
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeySigBounds
import Computational.Proofs.ReductionDsl.AtomicSizeHonest
import Computational.Proofs.ReductionDsl.KindedDispatch

/-!
# Static Size Bounds for the Hoisted One-Key `KeyInd` Reductions (E8 lane A2)

Proves `sigKeyInd1KeyKindAtomicProgH_size_le` / `fgKeyInd1KeyGapDhKindAtomicProgH_size_le`: the
hoisted kind-split one-key `KeyInd` reductions of `KeyInd1KeyKindProgsH` fit the same
`reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b)` size envelope as the unhoisted
`sigKeyInd1KeyKindAtomicProg` / `fgKeyInd1KeyGapDhKindAtomicProg`.

Only the four session arms (and, for `GapDh`, the finish) differ from the unhoisted programs. The
size chains of `KeyInd1KeyKindSigBoundsCost` / `KeyInd1KeyKindGapDhBoundsArms` are mirrored: their
private helper lemmas are copied verbatim, and the session-leg (resp. finish) size lemmas are
re-proved over the hoisted legs (`KeyIndHoist`, `KeyIndGapDhKH`).
-/

namespace Computational.Proofs.WordRAM.Form1.KeyIndKindHSize

public section

set_option autoImplicit false

section SigSize

open OracleSpec
open _root_.ReductionDsl (Expr Comp Var Ty Env Iface CostedReduction
  pqAtomicSig pqAtomicOps pqAtomicSamplers pqSigAndDdhIface pqKeyIndCodec
  B PB drKeyT bits bits_mono bits_mul bits_le_succ reductionSizeBudget)
open _root_.SignalPqxdh (Setup QueryBudget keyIndSpec KeyIndQuery activeIdCount)
open _root_.SignalPqxdh.Security (stepCostBudget stepCostBudgetSplit primQueryBudget
  GRedBlockBounded keyIndQueryKind keyIndKindCounts
  chalIfaceSigQueryWeight chalIfaceDdhQueryWeight chalIfacePrimQueryWeight samplerZeroQueryWeight)
open _root_.Computational.Proofs.ReductionDsl.AtomicSizeHonest (pqAtomicSamplers_sizeHonest)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps sigAndDdhOracle)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (
  Ext PT v letV bindV caseOptV caseSumV findMV anyMV
  isSomeE eCaseOpt eAny eFind eMap litB rNone
  keyIndRespTy initQTy accQTy s1Prim s1Forgery s1Fg s1Pk s1Upd s1Mk s1Base s1Target s1Budget
  emptySimE emptyStE smMk smUpd stMk stUpd
  sig1KeyStTy sig1KeyTargetGenSpkB liftGdhToSigDdh keyIndStateTy simTy params2Ty gdhState2Ty
  smBase pa2Mk wrapBase2 wrapSim2 genSpkGdh2B genOpkGdh2B
  corruptB testB revealB registerGdhB revealSpkB
  initiateGdh2B acceptOpkGdh2B acceptNoOpkGdhB finishAcceptGdhC
  preKeyBundleTy sBool sIndex sBytes32 sRandom64 sDrKey96
  qX25519 qX25519Base qPow8 qIsCanonical qSigPkGen qSigSign qSigVerify
  qKemKeyGen qKemEncaps qKemDecaps qHkdfDerive96
  fgPosTy fgPatchEntryTy drKeyTy bits_0 bits_1 bits_eq_log2_succ
  s1Prim_costUB s1Prim_primUB qSigDdhSign_primUB liftGdhToSigDdh_primUB)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh (
  bindV_costUB sIndex_costUB sBool_costUB v_costUB
  bindV_costUB sIndex_costUB sBool_costUB v_costUB)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (
  liftGdhComp liftGdhComp_queries_sig liftGdhComp_queries_ddh liftGdhComp_queries_prim)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (
  activeSigBudget optNatMatchesE sig1KeyActiveStTy S1ARS saTP saInner
  extract1KeyActiveC sig1KeyActiveInitPrinB)
open Computational.Proofs.SignalPqxdh.AtomicLift (
  TagLift mapExpr mapComp tlSigDdhKeyInd embedTy embedCtx
  compRename exprRename exprRename_cost compRename_cost
  mapComp_cost_eleven_mul_le mapComp_cost_two_mul_le
  mapComp_queries_le samplerZeroQueryWeight_eq
  tlSigDdhKeyInd_sigW tlSigDdhKeyInd_ddhW tlSigDdhKeyInd_primW
  compLitSize exprLitSize pqOpLitSize mapComp_size_le tlSigDdhKeyInd_sizeLe
  bits_le_bits_stepCostBudget
  gredBlockBounded_atomic_of_totalCost_le
  one_le_pqSigAndDdhIface_qCost one_le_pqAtomicSamplers_sCost)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (
  sigKeyInd1KeyKindAtomicProg sig1KeyKindInitC sig1KeyKindHandleC sig1KeyKindFinishC
  sig1KeyKindBaseInit sig1KeyKindBaseFinish sigKindRoArm
  sigKindInitPrinLeg sigKindGenSpkLeg sigWrapGdh2NoFgLeg
  sigKindInitiateSessLeg sigKindAcceptOpkSessLeg sigKindAcceptNoOpkSessLeg
  liftSigDdhNoFgArm liftSigDdhSessArm
  sigHasForgeryAtomicE sigGetFgAtomicE sigSetFgAtomicE)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (
  keyIndSentinel dispatchKeyIndQ atomicRNoneE runAt2 runAt3 runAt4)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKCost (
  dispatchKeyIndQ_ro_costAt_le dispatchKeyIndQ_online_costAt_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK (
  KeyIndKFuels keyIndKFuelsOfBudget gdhLift1Key liftGdhAtomic seqFgEntryTy
  fgSessScanPackC fgPatchShadowC sessScanMinPredC
  roParsedPrePos160C roParsedPrePos192C roRawFallbackShadowAtomicC
  roParsedPostPosShadowAtomicC roParsedShadowAtomicC sampleDrKey96LiftC
  initiateGdh2ShadowB acceptOpkGdh2ShadowB acceptNoOpkGdhShadowB emptyFgShadowE runAt1)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableCost (
  avlSearchB192C_cost_le avlInsertAtPathC_cost_le
  avlSearchB192C_queries avlInsertAtPathC_queries
  avlSearchB192C_size_le avlInsertAtPathC_size_le)

namespace Sig


open _root_.SignalPqxdh.LegacyCosted (ChallengerOracle U32)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (
  letV_size bindV_size caseOptV_size caseSumV_size findMV_size anyMV_size
  eLet_size eCaseOpt_size eCaseSum_size eFind_size eAny_size eMap_size
  liftBase_size gPrim_size litB_size takeKB_size dropB_size lenB_size eqB_size u32OfNat_size eqU32_size
  encEC_size encKEM_size ddhQ_size v_size
  sIndex_size sBool_size sBytes32_size sRandom64_size sDrKey96_size
  qX25519_size qX25519Base_size qIsCanonical_size qPow8_size
  qSigPkGen_size qSigSign_size qSigVerify_size
  qKemKeyGen_size qKemEncaps_size qKemDecaps_size)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh (
  bits_64 bits_96 bits_128 bits_160 bits_192)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (
  bits_32
  partnerC chooseRespRandC chooseInitRandC entryMatchesC ddhEqC ddhEqOptC
  mkSecretPosC mkPairPosC computePosC computeOptPosInitC
  findHonestC isGameSpkC isGameOpkC koskSenderOkPowsC koskBundleOkPowsC
  lookupSpkSkC resolveSigPkC honestPeerC checkProvC
  keyIndSessionEntryTy keyIndRespEntryTy principalEntryTy spkBundleEntryTy opkEntryTy
  pa2U pa2V pa2Up pa2PrinTarget pa2DhFlag pa2EphTarget pa2SpkTarget pa2OpkMode pa2OpkTarget pa2Mode
  ephSidMatchesE isAdvPowsE smFgL smRaw smLog smPows
  stPrin stSpks stOpks stSess stResps stUsedO stUsedN stKyb stRo stAdv stSecb
  peSecIKA0 peIkAPk peSecIKAsign peIkSignPk peCorrupted peMk peUpd
  sbSpkSk sbSpkPk sbSpkSig sbPqspkSk sbPqspkPk sbPqspkSig sbRevealed sbMk sbUpd
  buIkB buSpkId buSpkB buSpkSig buOpkB buPqspkId buPqspkB buPqspkSig buMk
  oeOpkSk oeOpkPk oeConsumed oeMk oeUpd
  seSid seHdr sePeerSpk seTested seRevealed seMk seUpd
  reSid reHdr reMk reUpd hdMk
  hdIkAPk hdEkAPk hdSpkId hdOpkId hdPqspkId hdKemCt
  qKJO qK qJ qO qHdr rs slice32 freshE
  rPk rCorr rBundle rHdr rInitPrin rInitUnfresh rDrKey rAccFresh rSpkSk
  initSidE natEq nat2Eq nat3Eq sidEq kyberEq kyberCheckE
  optU32Eq optBytesEq getDBytes optFst optSnd nonZero32 orE eLet eLet2 eCaseSum
  fePos1 fePos2 fePos3 fePos4 feSs feDk feMk
  encEC encKEM widenEC qSigDdhSign ddhQ sIndex sBool
  takeKB dropB lenB eqB u32OfNat eqU32 consB widenB catB)
open Computational.Proofs.SignalPqxdh.AtomicLift (
  exprRename_size compRename_size mapExpr_size finSidToNatExpr
  pqxdhOps_opSize bits_le_bits_stepCostBudget)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (
  finPairToNatE finTripleToNatE initPayToNatE accPayToNatE ren1)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (
  avlHeightCap aop)
open _root_.ReductionDsl (atomicPureOps AtomicPureOp)

set_option allowUnsafeReducibility true in
attribute [local implicit_reducible] sigAndDdhOracle
  _root_.SignalPqxdh.LegacyCosted.gapDhDdhOracle
  _root_.SignalPqxdh.LegacyCosted.pqChalIface
  _root_.SignalPqxdh.LegacyCosted.pqPrimIface
  _root_.SignalPqxdh.LegacyCosted.pqGapDhIface
  _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
  _root_.SignalPqxdh.LegacyCosted.pqSamplers

@[local simp] private theorem sz_liftBase {C : ChallengerOracle} {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ t) :
    (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftBase (C := C) c).size = c.size := by
  induction c <;> simp_all [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftBase, Comp.size]

@[local simp] private theorem sz_s1Prim {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ t) :
    (s1Prim c).size = c.size := sz_liftBase c

@[local simp] private theorem sz_liftGdhToSigDdh {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqGapDhIface Γ t) :
    (liftGdhToSigDdh c).size = c.size := by
  induction c with
  | query g _ => rcases g with _ | ⟨⟩ <;> rfl
  | sample _ _ => rfl
  | _ => simp_all [liftGdhToSigDdh, Comp.size]

@[local simp] private theorem sz_liftGdhComp {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqGapDhIface Γ t) :
    (liftGdhComp c).size = c.size := by
  induction c with
  | query g _ => rcases g with _ | ⟨⟩ <;> rfl
  | sample _ _ => rfl
  | _ => simp_all [liftGdhComp, Comp.size]

@[local simp] private theorem lit_liftBase {C : ChallengerOracle} {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ t) :
    compLitSize (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftBase (C := C) c) =
      compLitSize c := by
  induction c <;> simp_all [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftBase, compLitSize]

@[local simp] private theorem lit_s1Prim {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ t) :
    compLitSize (s1Prim c) = compLitSize c := lit_liftBase c

@[local simp] private theorem lit_gPrim {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ t) :
    compLitSize (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.gPrim c) = compLitSize c :=
  lit_liftBase c

@[local simp] private theorem lit_liftGdhToSigDdh {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqGapDhIface Γ t) :
    compLitSize (liftGdhToSigDdh c) = compLitSize c := by
  induction c with
  | query g _ => rcases g with _ | ⟨⟩ <;> rfl
  | sample _ _ => rfl
  | _ => simp_all [liftGdhToSigDdh, compLitSize]

@[local simp] private theorem lit_liftGdhComp {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqGapDhIface Γ t) :
    compLitSize (liftGdhComp c) = compLitSize c := by
  induction c with
  | query g _ => rcases g with _ | ⟨⟩ <;> rfl
  | sample _ _ => rfl
  | _ => simp_all [liftGdhComp, compLitSize]

@[local simp] private theorem sz_F_X25519_length :
    _root_.SignalPqxdh.F_X25519.length = 32 := by decide

private theorem bits_1568 : bits 1568 = 11 := by decide

private theorem dispatchKeyIndQ_size_eq {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} (S : Setup) {Γ : List (Ty pqAtomicSig)} {τ : Ty pqAtomicSig}
    (qE : Expr pqAtomicOps Γ ((pqKeyIndCodec S).Q))
    (c1 : Comp pqAtomicOps I (.base (.fin S.N_id) :: Γ) τ)
    (c2 : Comp pqAtomicOps I (.base (.fin S.N_id) :: Γ) τ)
    (c3 : Comp pqAtomicOps I (.prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)) :: Γ) τ)
    (c4 : Comp pqAtomicOps I
      (.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv)) (.base (.fin S.N_opk))) :: Γ) τ)
    (c5 : Comp pqAtomicOps I
      (.prod (.base (.fin S.N_id))
        (.prod (.base (.fin S.N_send_opk))
          (_root_.ReductionDsl.bundleT (ℓ := 0) (Pt := Empty))) :: Γ) τ)
    (c6 : Comp pqAtomicOps I
      (.prod (.base (.fin S.N_id))
        (.prod (.base (.fin S.N_send_no_opk))
          (_root_.ReductionDsl.bundleT (ℓ := 0) (Pt := Empty))) :: Γ) τ)
    (c7 : Comp pqAtomicOps I
      (.prod (.base (.fin S.N_id))
        (.prod (.base (.fin S.N_recv))
          (.prod (.base (.fin S.N_opk))
            (_root_.ReductionDsl.hdrT (ℓ := 0) (Pt := Empty)))) :: Γ) τ)
    (c8 : Comp pqAtomicOps I
      (.prod (.base (.fin S.N_id))
        (.prod (.base (.fin S.N_recv))
          (.prod (.base (.fin S.N_no_opk))
            (_root_.ReductionDsl.hdrT (ℓ := 0) (Pt := Empty)))) :: Γ) τ)
    (c9 : Comp pqAtomicOps I (_root_.ReductionDsl.sidT (ℓ := 0) (Pt := Empty) S :: Γ) τ)
    (c10 : Comp pqAtomicOps I (_root_.SignalPqxdh.Costed.PB 192 :: Γ) τ)
    (c11 : Comp pqAtomicOps I (.unit :: Γ) τ)
    (c12 : Comp pqAtomicOps I (_root_.ReductionDsl.sidT (ℓ := 0) (Pt := Empty) S :: Γ) τ)
    (c13 : Comp pqAtomicOps I (_root_.SignalPqxdh.Costed.PB 32 :: Γ) τ)
    (c14 : Comp pqAtomicOps I (.prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)) :: Γ) τ) :
    (dispatchKeyIndQ S qE c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14).size =
      qE.size + 25 + c1.size + c2.size + c3.size + c4.size + c5.size + c6.size + c7.size +
        c8.size + c9.size + c10.size + c11.size + c12.size + c13.size + c14.size := by
  simp only [dispatchKeyIndQ, Comp.size, compRename_size, Expr.size, Expr.v0]
  omega

private theorem liftSigDdhNoFgArm_size_le (S : Setup) {stTy qPayTy : PT}
    {PayAtomic : Ty pqAtomicSig}
    (payE : Expr pqAtomicOps
      (PayAtomic :: [.prod (embedTy stTy)
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.fgShadowAtomicTy,
        (pqKeyIndCodec S).Q]) (embedTy qPayTy))
    (arm : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
      [stTy, qPayTy] (.prod keyIndRespTy stTy)) :
    (liftSigDdhNoFgArm S payE arm).size ≤
      payE.size + 10 * arm.size + compLitSize arm + 20 := by
  have hMap := mapComp_size_le tlSigDdhKeyInd tlSigDdhKeyInd_sizeLe arm
  unfold liftSigDdhNoFgArm runAt2
  simp only [Comp.size, compRename_size, exprRename_size, Expr.size, Expr.v0, Expr.v1, Expr.v2]
  omega

private theorem liftSigDdhSessArm_size_le (S : Setup) {stTy qPayTy : PT}
    {PayAtomic : Ty pqAtomicSig}
    (payE : Expr pqAtomicOps
      (PayAtomic :: [.prod (embedTy stTy)
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.fgShadowAtomicTy,
        (pqKeyIndCodec S).Q]) (embedTy qPayTy))
    (arm : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
      [.prod stTy Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.fgSessCtrTy, qPayTy]
      (.prod keyIndRespTy (.prod stTy
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.fgSessCtrTy))) :
    (liftSigDdhSessArm S payE arm).size ≤
      payE.size + 10 * arm.size + compLitSize arm + 40 := by
  have hMap := mapComp_size_le tlSigDdhKeyInd tlSigDdhKeyInd_sizeLe arm
  unfold liftSigDdhSessArm runAt2
  simp only [Comp.size, compRename_size, exprRename_size, Expr.size, Expr.v0, Expr.v1, Expr.v2]
  omega

set_option linter.unusedSimpArgs false in
private theorem roParsedPrePos_size_lit_le :
    10 * (gdhLift1Key.liftI (roParsedPrePos160C
      (Γ := [_root_.SignalPqxdh.LegacyCosted.B 192])
      (Δ := [_root_.SignalPqxdh.LegacyCosted.B 192]) .zero)).size +
      compLitSize (gdhLift1Key.liftI (roParsedPrePos160C
        (Γ := [_root_.SignalPqxdh.LegacyCosted.B 192])
        (Δ := [_root_.SignalPqxdh.LegacyCosted.B 192]) .zero)) ≤ 2000 ∧
    10 * (gdhLift1Key.liftI (roParsedPrePos192C
      (Γ := [_root_.SignalPqxdh.LegacyCosted.B 192])
      (Δ := [_root_.SignalPqxdh.LegacyCosted.B 192]) .zero)).size +
      compLitSize (gdhLift1Key.liftI (roParsedPrePos192C
        (Γ := [_root_.SignalPqxdh.LegacyCosted.B 192])
        (Δ := [_root_.SignalPqxdh.LegacyCosted.B 192]) .zero)) ≤ 2500 := by
  dsimp [gdhLift1Key]
  constructor
  · rw [sz_liftGdhComp, lit_liftGdhComp]
    simp only [roParsedPrePos160C, mkSecretPosC, slice32,
      letV_size, bindV_size, liftBase_size, gPrim_size, takeKB_size, dropB_size,
      qPow8_size, qIsCanonical_size, v_size, Comp.size, Expr.size]
    simp only [letV, bindV, lit_liftBase, lit_gPrim, takeKB, dropB,
      qPow8, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.qIsCanonical, v,
      bits_32, bits_64, bits_96, bits_128, bits_160,
      compLitSize, exprLitSize, pqOpLitSize]
    omega
  · rw [sz_liftGdhComp, lit_liftGdhComp]
    simp only [roParsedPrePos192C, mkSecretPosC, slice32,
      letV_size, bindV_size, liftBase_size, gPrim_size, takeKB_size, dropB_size,
      qPow8_size, qIsCanonical_size, v_size, Comp.size, Expr.size]
    simp only [letV, bindV, lit_liftBase, lit_gPrim, takeKB, dropB,
      qPow8, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.qIsCanonical, v,
      bits_32, bits_64, bits_96, bits_128, bits_160,
      compLitSize, exprLitSize, pqOpLitSize]
    omega

set_option linter.unusedSimpArgs false in
private theorem fgSessScanPackC_size_lit_le (kOn : Nat) :
    10 * (gdhLift1Key.liftI (fgSessScanPackC kOn)).size +
      compLitSize (gdhLift1Key.liftI (fgSessScanPackC kOn)) ≤ 20 * bits kOn + 6000 := by
  dsimp [gdhLift1Key]
  rw [sz_liftGdhComp, lit_liftGdhComp]
  simp only [fgSessScanPackC,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.fgSessScanC,
    sessScanMinPredC, entryMatchesC, ddhEqOptC, ddhEqC,
    fePos1, fePos2, fePos3, fePos4, feSs, feDk, orE,
    letV_size, bindV_size, findMV_size, caseOptV_size, caseSumV_size,
    ddhQ_size, eqB_size, v_size, Comp.size, Expr.size]
  simp only [letV, bindV, findMV, caseOptV, caseSumV, ddhQ, eqB, v,
    compLitSize, exprLitSize, pqOpLitSize, Nat.add_zero, Nat.zero_add]
  omega

private theorem sampleDrKey96LiftC_size_le {Γ : List (Ty pqAtomicSig)} :
    (sampleDrKey96LiftC gdhLift1Key (Γ := Γ)).size ≤ 30 := by
  unfold sampleDrKey96LiftC
  rw [compRename_size]
  exact le_trans (mapComp_size_le tlSigDdhKeyInd tlSigDdhKeyInd_sizeLe _) (by decide)

set_option linter.unusedSimpArgs false in
private theorem sigKindRoArm_size_le (S : Setup) (f : KeyIndKFuels) :
    (sigKindRoArm S f).size ≤
      8 * bits (avlHeightCap f.kAvl) + 40 * bits f.kOn + 35000 := by
  have hS1 := avlSearchB192C_size_le (I := pqSigAndDdhIface) f.kAvl
    (Γ := [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.simShadowAtomicTy,
           _root_.SignalPqxdh.Costed.PB 192])
    (V := _root_.ReductionDsl.drKeyT (ℓ := 0) (Pt := Empty))
    (.snd (.snd (.snd (.snd .v0)))) (aop (.pbytesToBytes 192) .v1)
  have hI1 := avlInsertAtPathC_size_le (I := pqSigAndDdhIface) f.kAvl
    (Γ := _root_.ReductionDsl.drKeyT (ℓ := 0) (Pt := Empty) ::
          Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlSearchResTy
            (_root_.ReductionDsl.drKeyT (ℓ := 0) (Pt := Empty)) ::
          [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.simShadowAtomicTy,
           _root_.SignalPqxdh.Costed.PB 192])
    (.snd (.snd (.snd (.snd .v2)))) (.snd .v1) (aop (.pbytesToBytes 192) .v3) .v0
  have hS2 := avlSearchB192C_size_le (I := pqSigAndDdhIface) f.kAvl
    (Γ := [embedTy Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.roPosPackTy,
           Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.simShadowAtomicTy,
           _root_.SignalPqxdh.Costed.PB 192])
    (V := .prod (_root_.ReductionDsl.drKeyT (ℓ := 0) (Pt := Empty)) .nat)
    (.fst (.snd (.snd (.snd .v1)))) (aop (.pbytesToBytes 192) .v2)
  have hI2 := avlInsertAtPathC_size_le (I := pqSigAndDdhIface) f.kAvl
    (Γ := _root_.ReductionDsl.drKeyT (ℓ := 0) (Pt := Empty) ::
          .opt (embedTy seqFgEntryTy) ::
          Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlSearchResTy
            (.prod (_root_.ReductionDsl.drKeyT (ℓ := 0) (Pt := Empty)) .nat) ::
          [embedTy Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.roPosPackTy,
           Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.simShadowAtomicTy,
           _root_.SignalPqxdh.Costed.PB 192])
    (.fst (.snd (.snd (.snd (.var (.succ (.succ (.succ (.succ .zero)))))))))
    (.snd .v2)
    (aop (.pbytesToBytes 192) (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.pair .v0 (.fst (.snd (.snd (.var (.succ (.succ (.succ (.succ .zero)))))))))
  have hM160 := mapComp_size_le tlSigDdhKeyInd tlSigDdhKeyInd_sizeLe
    (gdhLift1Key.liftI (roParsedPrePos160C (Γ := [_root_.SignalPqxdh.LegacyCosted.B 192])
      (Δ := [_root_.SignalPqxdh.LegacyCosted.B 192]) .zero))
  have hM192 := mapComp_size_le tlSigDdhKeyInd tlSigDdhKeyInd_sizeLe
    (gdhLift1Key.liftI (roParsedPrePos192C (Γ := [_root_.SignalPqxdh.LegacyCosted.B 192])
      (Δ := [_root_.SignalPqxdh.LegacyCosted.B 192]) .zero))
  have hMScan := mapComp_size_le tlSigDdhKeyInd tlSigDdhKeyInd_sizeLe
    (gdhLift1Key.liftI (fgSessScanPackC f.kOn))
  have ⟨hPre160, hPre192⟩ := roParsedPrePos_size_lit_le
  have hScan := fgSessScanPackC_size_lit_le f.kOn
  have hSmp1 := sampleDrKey96LiftC_size_le
    (Γ := Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlSearchResTy
      (_root_.ReductionDsl.drKeyT (ℓ := 0) (Pt := Empty)) ::
      [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.simShadowAtomicTy,
       _root_.SignalPqxdh.Costed.PB 192])
  have hSmp2 := sampleDrKey96LiftC_size_le
    (Γ := .opt (embedTy seqFgEntryTy) ::
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlSearchResTy
        (.prod (_root_.ReductionDsl.drKeyT (ℓ := 0) (Pt := Empty)) .nat) ::
      [embedTy Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.roPosPackTy,
       Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.simShadowAtomicTy,
       _root_.SignalPqxdh.Costed.PB 192])
  unfold sigKindRoArm roParsedShadowAtomicC roRawFallbackShadowAtomicC roParsedPostPosShadowAtomicC
  simp only [sigHasForgeryAtomicE, sigGetFgAtomicE, sigSetFgAtomicE, atomicRNoneE,
    runAt1, runAt2, runAt3, runAt4, liftGdhAtomic,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.roNotPrefixE,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.roLenEqE,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.seqFgEntryDkE,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.roHitRespSimE,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.rawMissRespSimE,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.parsedMissRespSimE,
    isSomeE, s1Forgery, saInner, saTP, s1Fg, s1Upd, s1Mk, s1Target, s1Pk, s1Budget, s1Base,
    smBase, smFgL, smRaw, smLog, smPows, smMk, smUpd, feMk, feDk, rDrKey, natEq,
    compRename_size, exprRename_size, mapExpr_size,
    takeKB_size, lenB_size, eqB_size, litB_size, v_size,
    Comp.size, Expr.size, aop,
    pqAtomicOps, atomicPureOps, AtomicPureOp.opSize,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3,
    bits_0, bits_1, bits_160, bits_192] at hS1 hI1 hS2 hI2 ⊢
  simp only [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.takeKB,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.lenB,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.eqB, litB, v,
    exprLitSize, pqOpLitSize, sz_F_X25519_length, Nat.add_zero, Nat.zero_add]
  dsimp only [gdhLift1Key] at hM160 hM192 hMScan hPre160 hPre192 hScan hSmp1 hSmp2 ⊢
  omega

@[local simp] private theorem s1_partnerC_size {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (s : Var Γ₁ keyIndSessionEntryTy) (r : Var Γ₂ keyIndRespEntryTy) :
    (partnerC (Δ := Δ) s r).size = 211 := by
  simp only [partnerC, bindV_size, qPow8_size, getDBytes, optBytesEq, eLet2,
    eLet_size, eCaseOpt_size, eqB_size, litB_size, v_size, Comp.size, Expr.size]

@[local simp] private theorem s1_chooseRespRandC_size (S : Setup) (K : Nat) {Γ Δ : List PT} [Ext Γ Δ]
    (st : Var Γ _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndStateTy)
    (r : Var Δ keyIndRespEntryTy) :
    (chooseRespRandC S K (Δ := Δ) st r).size = bits (min K S.N_dh) + 238 := by
  simp only [chooseRespRandC, bindV_size, gPrim_size, findMV_size, s1_partnerC_size,
    caseOptV_size, sDrKey96_size, v_size, Comp.size, Expr.size]; omega

@[local simp] private theorem s1_chooseInitRandC_size (S : Setup) (K : Nat) {Γ Δ : List PT} [Ext Γ Δ]
    (st : Var Γ _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndStateTy)
    (s : Var Δ keyIndSessionEntryTy) :
    (chooseInitRandC S K (Δ := Δ) st s).size = bits (min K S.N_sess_tot) + 235 := by
  simp only [chooseInitRandC, bindV_size, gPrim_size, findMV_size, s1_partnerC_size,
    caseOptV_size, sDrKey96_size, v_size, Comp.size, Expr.size]; omega

private theorem s1_fgPatchShadowC_size (kFg : Nat) {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (pos1 : Var Γ₁ _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.fgPosTy)
    (pos2 : Var Γ₂ _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.fgPosTy)
    (pos3 : Var Γ₃ _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.fgPosTy)
    (pos4? : Var Γ₄ (.opt _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.fgPosTy))
    (ss : Var Γ₅ (_root_.SignalPqxdh.LegacyCosted.B 32))
    (fgL : Expr pqxdhOps Δ (.list _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.fgPatchEntryTy))
    (fgSess : Expr pqxdhOps Δ (.list seqFgEntryTy))
    (ctr : Expr pqxdhOps Δ .nat) :
    (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.fgPatchShadowC
        kFg pos1 pos2 pos3 pos4? ss fgL fgSess ctr).size ≤
      fgL.size + fgSess.size + ctr.size + bits kFg + 600 := by
  simp only [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.fgPatchShadowC,
    entryMatchesC, ddhEqOptC, ddhEqC, fePos1, fePos2, fePos3, fePos4,
    feSs, feDk, feMk, orE, letV_size, bindV_size, findMV_size, caseOptV_size, caseSumV_size,
    liftBase_size, sDrKey96_size, ddhQ_size, eqB_size, v_size, Comp.size, Expr.size, bits_1]
  omega

@[local simp] private theorem s1_finishAcceptGdhC_size (S : Setup) (K : Nat)
    {Γ₂ Γ₃ Γ₄ Γ₅ Γ₆ Γ₇ Δ : List PT}
    [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] [Ext Γ₆ Δ] [Ext Γ₇ Δ]
    (sm : Var Γ₂ _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.simTy)
    (bSt : Var Γ₃ _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndStateTy)
    (hasOpk : Bool) (x : Var Γ₄ _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.accQTy)
    (ke : Var Γ₅ (.prod .nat principalEntryTy))
    (be : Var Γ₆ (.prod (.prod .nat .nat) spkBundleEntryTy))
    (opkPkOpt : Expr pqxdhOps Δ (.opt (_root_.SignalPqxdh.LegacyCosted.B 32)))
    (opks' : Expr pqxdhOps Δ (.list (.prod (.prod .nat (.prod .nat .nat)) opkEntryTy)))
    (usedO' : Expr pqxdhOps Δ (.list (.prod .nat (.prod .nat .nat))))
    (usedN' : Expr pqxdhOps Δ (.list (.prod .nat (.prod .nat .nat))))
    (kyb' : Expr pqxdhOps Δ (.list (.prod .nat (.prod U32 (.prod U32 (_root_.SignalPqxdh.LegacyCosted.B 32))))))
    (patchR : Var Γ₇ (.prod _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.drKeyTy
      (.list _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.fgPatchEntryTy))) :
    (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.finishAcceptGdhC
        S K sm bSt hasOpk x ke be opkPkOpt opks' usedO' usedN' kyb' patchR).size =
      opkPkOpt.size + opks'.size + usedN'.size + usedO'.size + kyb'.size +
        2 * bits (min K S.N_dh) + 530 := by
  cases hasOpk <;> {
    simp only [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.finishAcceptGdhC,
      findHonestC, s1_chooseRespRandC_size, isSomeE, qHdr, qKJO, qK, qJ, qO,
      smRaw, smLog, smPows, smMk, smUpd, rDrKey, rAccFresh, eqB_size,
      letV_size, bindV_size, findMV_size, eCaseOpt_size, liftBase_size, qPow8_size,
      v_size, Comp.size, Expr.size, ↓reduceIte, Bool.false_eq_true]; omega }

@[local simp] private theorem s1_widenEC_size {Γ : List PT}
    (e : Expr pqxdhOps Γ (_root_.SignalPqxdh.LegacyCosted.B 33)) :
    (widenEC e).size = e.size + 1 := rfl

@[local simp] private theorem s1_qSigDdhSign_size (m : ℕ+) {Γ : List PT}
    (msg : Expr pqxdhOps Γ (_root_.SignalPqxdh.LegacyCosted.B m)) :
    (qSigDdhSign m msg).size = msg.size + 1 := rfl

open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH (
  sig1KeyTargetGenSpkBH genSpkGdh2BH sigKindGenSpkLegH)

set_option linter.unusedSimpArgs false in
private theorem sigNoFgLegs_size_lit_le (K : Nat) :
    10 * (sigKindInitPrinLeg K).size + compLitSize (sigKindInitPrinLeg K) +
    (10 * (sigWrapGdh2NoFgLeg fun pa sm bSt u => wrapBase2 pa sm (corruptB K bSt u)).size +
      compLitSize (sigWrapGdh2NoFgLeg fun pa sm bSt u => wrapBase2 pa sm (corruptB K bSt u))) +
    (10 * (sigKindGenSpkLegH K).size + compLitSize (sigKindGenSpkLegH K)) +
    (10 * (sigWrapGdh2NoFgLeg fun pa sm bSt x => wrapSim2 pa (genOpkGdh2B K pa sm bSt x)).size +
      compLitSize (sigWrapGdh2NoFgLeg fun pa sm bSt x => wrapSim2 pa (genOpkGdh2B K pa sm bSt x))) +
    (10 * (sigWrapGdh2NoFgLeg fun pa sm bSt sid => wrapBase2 pa sm (testB K bSt sid)).size +
      compLitSize (sigWrapGdh2NoFgLeg fun pa sm bSt sid => wrapBase2 pa sm (testB K bSt sid))) +
    (10 * (sigWrapGdh2NoFgLeg fun pa sm bSt sid => wrapBase2 pa sm (revealB K bSt sid)).size +
      compLitSize (sigWrapGdh2NoFgLeg fun pa sm bSt sid => wrapBase2 pa sm (revealB K bSt sid))) +
    (10 * (sigWrapGdh2NoFgLeg fun pa sm bSt sk => wrapSim2 pa (registerGdhB sm bSt sk)).size +
      compLitSize (sigWrapGdh2NoFgLeg fun pa sm bSt sk => wrapSim2 pa (registerGdhB sm bSt sk))) +
    (10 * (sigWrapGdh2NoFgLeg fun pa sm bSt x => wrapBase2 pa sm (revealSpkB K bSt x)).size +
      compLitSize (sigWrapGdh2NoFgLeg fun pa sm bSt x => wrapBase2 pa sm (revealSpkB K bSt x))) ≤
      400 * bits K + 60000 := by
  simp (config := { maxSteps := 500000 }) only [
    sigKindInitPrinLeg, sigKindGenSpkLegH, sigWrapGdh2NoFgLeg,
    sig1KeyActiveInitPrinB, sig1KeyTargetGenSpkBH,
    wrapBase2, wrapSim2, corruptB, genSpkGdh2BH, genOpkGdh2B, testB, revealB, registerGdhB, revealSpkB,
    saTP, saInner, s1Fg, s1Target, s1Pk, s1Budget, s1Forgery, s1Base, s1Mk, s1Upd,
    pa2Mk, pa2U, pa2V, pa2Up, pa2PrinTarget, pa2SpkTarget, pa2OpkMode, pa2OpkTarget, optNatMatchesE,
    smBase, smFgL, smRaw, smLog, smPows, smMk, smUpd,
    stPrin, stSpks, stOpks, stSess, stResps, stUsedO, stUsedN, stKyb, stRo, stAdv, stSecb, stMk, stUpd,
    peSecIKA0, peIkAPk, peSecIKAsign, peIkSignPk, peCorrupted, peMk, peUpd,
    sbSpkSk, sbSpkPk, sbSpkSig, sbPqspkSk, sbPqspkPk, sbPqspkSig, sbRevealed, sbMk, sbUpd,
    oeMk, buMk, seSid, seHdr, sePeerSpk, seTested, seRevealed, seMk, seUpd,
    reSid, reHdr, reMk, reUpd, rs, freshE,
    rNone, rInitPrin, rPk, rCorr, rBundle, rDrKey, rSpkSk,
    isSomeE, natEq, nat2Eq, nat3Eq, sidEq, eLet2,
    encEC_size, encKEM_size, s1_widenEC_size, s1_qSigDdhSign_size,
    letV_size, bindV_size, caseOptV_size,
    eLet_size, eCaseOpt_size, eCaseSum_size, eFind_size, eAny_size, eMap_size,
    sz_s1Prim, sz_liftGdhToSigDdh, gPrim_size, litB_size, takeKB_size, lenB_size, u32OfNat_size,
    sBytes32_size, sRandom64_size, qX25519Base_size, qPow8_size, qSigSign_size, qKemKeyGen_size,
    v_size, Comp.size, Expr.size, bits_0, bits_1, bits_32, bits_64, bits_1568, pqxdhOps_opSize]
  simp (config := { maxSteps := 500000 }) only [
    letV, bindV, caseOptV, eLet, eCaseOpt, eCaseSum, eFind, eAny, eMap,
    lit_s1Prim, lit_gPrim, lit_liftGdhToSigDdh,
    encEC, encKEM, widenEC, consB, widenB, qSigDdhSign,
    sBytes32, sRandom64, qX25519Base, qPow8, qSigSign, qKemKeyGen,
    litB, takeKB, lenB, u32OfNat, v, compLitSize, exprLitSize, pqOpLitSize,
    List.length_nil, List.length_cons, Nat.add_zero, Nat.zero_add]
  omega


set_option linter.unusedSimpArgs false in
private theorem sigPayExprs_size_le (S : Setup) {A : Ty pqAtomicSig} (N_s N_o : ℕ) :
    (aop (.finVal S.N_id) (.v0 : Expr pqAtomicOps [.base (.fin S.N_id), A, (pqKeyIndCodec S).Q] _)).size ≤ 60 ∧
    (finPairToNatE S.N_id S.N_recv
      (.v0 : Expr pqAtomicOps [.prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)), A, (pqKeyIndCodec S).Q] _)).size ≤ 60 ∧
    (finTripleToNatE S.N_id S.N_recv S.N_opk
      (.v0 : Expr pqAtomicOps [.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv)) (.base (.fin S.N_opk))),
        A, (pqKeyIndCodec S).Q] _)).size ≤ 60 ∧
    (finSidToNatExpr S (.v0 : Expr pqAtomicOps (_root_.ReductionDsl.sidT S :: [A, (pqKeyIndCodec S).Q]) _)).size ≤ 60 ∧
    (initPayToNatE N_s S
      (.v0 : Expr pqAtomicOps [.prod (.base (.fin S.N_id)) (.prod (.base (.fin N_s))
        (_root_.ReductionDsl.bundleT (ℓ := 0) (Pt := Empty))), A, (pqKeyIndCodec S).Q] _)).size ≤ 60 ∧
    (accPayToNatE N_o S
      (.v0 : Expr pqAtomicOps [.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv))
        (.prod (.base (.fin N_o)) (_root_.ReductionDsl.hdrT (ℓ := 0) (Pt := Empty)))),
        A, (pqKeyIndCodec S).Q] _)).size ≤ 60 ∧
    (.v0 : Expr pqAtomicOps [_root_.SignalPqxdh.Costed.PB 32, A, (pqKeyIndCodec S).Q]
      (_root_.SignalPqxdh.Costed.PB 32)).size ≤ 60 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [finPairToNatE, finTripleToNatE, finSidToNatExpr, initPayToNatE, accPayToNatE,
      aop, Computational.Proofs.SignalPqxdh.AtomicLift.aop,
      Expr.size, Expr.v0, pqAtomicOps, atomicPureOps, AtomicPureOp.opSize]; omega)


open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (
  findHonestHC isGameSpkHC isGameOpkHC resolveSigPkHC honestPeerHC checkProvHC koskBundleOkPowsHC
  lookupSpkSkHC partnerHC chooseRespRandHC chooseInitRandHC finishAcceptGdhHC koskSenderOkPowsHC
  bundleP8C reRespIk reSpk reOpk rePqspk sePeerIk sePeerOpk sePeerPqspk seDrRand reDrRand)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH (
  extract1KeyActiveHC sigKindInitiateSessLegH sigKindAcceptOpkSessLegH sigKindAcceptNoOpkSessLegH
  sig1KeyKindHandleCH sigKeyInd1KeyKindAtomicProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKH (
  initiateGdh2ShadowBH acceptOpkGdhCoreShadowBH acceptOpkGdh2ShadowBH acceptNoOpkGdhShadowBH)

set_option linter.unusedSimpArgs false in
private theorem sigInitSessLegH_size_lit_le (S : Setup) (f : KeyIndKFuels) (hasOpk : Bool) :
    10 * (sigKindInitiateSessLegH S f hasOpk).size + compLitSize (sigKindInitiateSessLegH S f hasOpk) ≤
      300 * bits f.kOn + 300 * bits (min f.kOn S.N_dh) +
        30 * bits (min f.kOn S.N_sess_tot) + 30 * bits f.kFg + 75000 := by
  cases hasOpk
  all_goals
    simp (config := { maxSteps := 2000000 }) only [
      sigKindInitiateSessLegH, extract1KeyActiveHC, initiateGdh2ShadowBH,
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.fgPatchShadowC,
      chooseInitRandHC, partnerHC,
      findHonestHC, isGameSpkHC, isGameOpkHC, resolveSigPkHC, honestPeerHC, checkProvHC,
      koskBundleOkPowsHC, lookupSpkSkHC, bundleP8C,
      reRespIk, reSpk, reOpk, rePqspk, sePeerIk, sePeerOpk, sePeerPqspk, seDrRand, reDrRand,
      getDBytes, optBytesEq,
      saTP, saInner, s1Fg, s1Target, s1Pk, s1Budget, s1Forgery, s1Base, s1Mk, s1Upd,
      pa2Mk, pa2U, pa2V, pa2Up, pa2PrinTarget, pa2DhFlag, pa2EphTarget, pa2SpkTarget,
      pa2OpkMode, pa2OpkTarget, ephSidMatchesE, optNatMatchesE,
      smBase, smFgL, smRaw, smLog, smPows, smMk, smUpd,
      stPrin, stSpks, stOpks, stSess, stResps, stUsedO, stUsedN, stKyb, stRo, stAdv, stSecb, stMk, stUpd,
      peSecIKA0, peIkAPk, peSecIKAsign, peIkSignPk, peCorrupted, peMk, peUpd,
      sbSpkSk, sbSpkPk, sbSpkSig, sbPqspkSk, sbPqspkPk, sbPqspkSig, sbRevealed, sbMk, sbUpd,
      oeOpkSk, oeOpkPk, oeConsumed, oeMk, oeUpd,
      buIkB, buSpkId, buSpkB, buSpkSig, buOpkB, buPqspkId, buPqspkB, buPqspkSig, buMk,
      hdIkAPk, hdEkAPk, hdSpkId, hdOpkId, hdPqspkId, hdKemCt, hdMk,
      seSid, seHdr, sePeerSpk, seTested, seRevealed, seMk, seUpd,
      reSid, reHdr, reMk, reUpd, qKJO, qK, qJ, qO, qHdr, rs, slice32, freshE,
      rNone, rHdr, rInitUnfresh, rDrKey, initSidE,
      natEq, nat2Eq, nat3Eq, sidEq, kyberEq, kyberCheckE, optU32Eq, isSomeE, optFst, optSnd, nonZero32,
      orE, eLet2, isAdvPowsE, fePos1, fePos2, fePos3, fePos4, feSs, feDk, feMk,
      mkSecretPosC, mkPairPosC, computePosC, computeOptPosInitC, entryMatchesC, ddhEqOptC, ddhEqC,
      encEC_size, encKEM_size, s1_widenEC_size,
      letV_size, bindV_size, caseOptV_size, caseSumV_size, findMV_size, anyMV_size,
      eLet_size, eCaseOpt_size, eCaseSum_size, eAny_size, eFind_size, eMap_size,
      sz_s1Prim, sz_liftGdhToSigDdh, liftBase_size, gPrim_size,
      litB_size, takeKB_size, dropB_size, lenB_size, eqB_size, u32OfNat_size, eqU32_size,
      sBytes32_size, sDrKey96_size, ddhQ_size,
      qX25519_size, qX25519Base_size, qIsCanonical_size, qPow8_size,
      qSigVerify_size, qKemEncaps_size, qKemDecaps_size,
      v_size, Comp.size, Expr.size,
      bits_0, bits_1, bits_32, bits_64, bits_96, bits_128, bits_160, bits_192, bits_1568,
      ↓reduceIte, Bool.false_eq_true, pqxdhOps_opSize]
    simp (config := { maxSteps := 2000000 }) only [
      letV, bindV, caseOptV, caseSumV, findMV, anyMV, eLet, eLet2, eCaseOpt, eCaseSum, eAny, eFind, eMap,
      lit_s1Prim, lit_gPrim, lit_liftBase, lit_liftGdhToSigDdh,
      qKJO, qK, qJ, qO, qHdr, isSomeE, natEq,
      smBase, smFgL, smRaw, smLog, smPows, smMk, smUpd,
      stPrin, stSpks, stOpks, stSess, stResps, stUsedO, stUsedN, stKyb, stRo, stAdv, stSecb, stMk, stUpd,
      peIkAPk, sbSpkPk, sbPqspkPk, seSid, seHdr, reSid, reHdr, reMk, reUpd, hdIkAPk,
      optBytesEq, getDBytes, rDrKey,
      encEC, encKEM, widenEC, consB, widenB,
      sBytes32, sDrKey96, ddhQ, qX25519, qX25519Base, qIsCanonical, qPow8,
      qSigVerify, qKemEncaps, qKemDecaps,
      litB, takeKB, dropB, lenB, eqB, u32OfNat, eqU32, v, compLitSize, exprLitSize, pqOpLitSize,
      List.length_nil, List.length_cons, List.length_replicate, sz_F_X25519_length,
      Nat.add_zero, Nat.zero_add, ↓reduceIte, Bool.false_eq_true]
    have : f.kOn.min S.N_dh = min f.kOn S.N_dh := rfl
    have : f.kOn.min S.N_sess_tot = min f.kOn S.N_sess_tot := rfl
    omega

set_option linter.unusedSimpArgs false in
private theorem sigAcceptSessLegsH_size_lit_le (S : Setup) (f : KeyIndKFuels) :
    (10 * (sigKindAcceptOpkSessLegH S f).size + compLitSize (sigKindAcceptOpkSessLegH S f)) +
    (10 * (sigKindAcceptNoOpkSessLegH S f).size + compLitSize (sigKindAcceptNoOpkSessLegH S f)) ≤
      600 * bits f.kOn + 600 * bits (min f.kOn S.N_dh) +
        60 * bits (min f.kOn S.N_sess_tot) + 60 * bits f.kFg + 150000 := by
  simp (config := { maxSteps := 2000000 }) only [
    sigKindAcceptOpkSessLegH, sigKindAcceptNoOpkSessLegH,
    acceptOpkGdh2ShadowBH, acceptOpkGdhCoreShadowBH, acceptNoOpkGdhShadowBH,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.fgPatchShadowC,
    finishAcceptGdhHC, chooseRespRandHC, partnerHC,
    findHonestHC, isGameSpkHC, isGameOpkHC, resolveSigPkHC, honestPeerHC, checkProvHC,
    lookupSpkSkHC, koskSenderOkPowsHC,
    reRespIk, reSpk, reOpk, rePqspk, sePeerIk, sePeerOpk, sePeerPqspk, seDrRand, reDrRand,
    getDBytes, optBytesEq, rAccFresh,
    saTP, saInner, s1Fg, s1Target, s1Pk, s1Budget, s1Forgery, s1Base, s1Mk, s1Upd,
    pa2Mk, pa2U, pa2V, pa2Up, pa2PrinTarget, pa2DhFlag, pa2EphTarget, pa2SpkTarget,
    pa2OpkMode, pa2OpkTarget, ephSidMatchesE, optNatMatchesE,
    smBase, smFgL, smRaw, smLog, smPows, smMk, smUpd,
    stPrin, stSpks, stOpks, stSess, stResps, stUsedO, stUsedN, stKyb, stRo, stAdv, stSecb, stMk, stUpd,
    peSecIKA0, peIkAPk, peSecIKAsign, peIkSignPk, peCorrupted, peMk, peUpd,
    sbSpkSk, sbSpkPk, sbSpkSig, sbPqspkSk, sbPqspkPk, sbPqspkSig, sbRevealed, sbMk, sbUpd,
    oeOpkSk, oeOpkPk, oeConsumed, oeMk, oeUpd,
    buIkB, buSpkId, buSpkB, buSpkSig, buOpkB, buPqspkId, buPqspkB, buPqspkSig, buMk,
    hdIkAPk, hdEkAPk, hdSpkId, hdOpkId, hdPqspkId, hdKemCt, hdMk,
    seSid, seHdr, sePeerSpk, seTested, seRevealed, seMk, seUpd,
    reSid, reHdr, reMk, reUpd, qKJO, qK, qJ, qO, qHdr, rs, slice32, freshE,
    rNone, rHdr, rInitUnfresh, rDrKey, initSidE,
    natEq, nat2Eq, nat3Eq, sidEq, kyberEq, kyberCheckE, optU32Eq, isSomeE, optFst, optSnd, nonZero32,
    orE, eLet2, isAdvPowsE, fePos1, fePos2, fePos3, fePos4, feSs, feDk, feMk,
    mkSecretPosC, mkPairPosC, computePosC, computeOptPosInitC, entryMatchesC, ddhEqOptC, ddhEqC,
    encEC_size, encKEM_size, s1_widenEC_size,
    letV_size, bindV_size, caseOptV_size, caseSumV_size, findMV_size, anyMV_size,
    eLet_size, eCaseOpt_size, eCaseSum_size, eAny_size, eFind_size, eMap_size,
    sz_s1Prim, sz_liftGdhToSigDdh, liftBase_size, gPrim_size,
    litB_size, takeKB_size, dropB_size, lenB_size, eqB_size, u32OfNat_size, eqU32_size,
    sBytes32_size, sDrKey96_size, ddhQ_size,
    qX25519_size, qX25519Base_size, qIsCanonical_size, qPow8_size,
    qSigVerify_size, qKemEncaps_size, qKemDecaps_size,
    v_size, Comp.size, Expr.size,
    bits_0, bits_1, bits_32, bits_64, bits_96, bits_128, bits_160, bits_192, bits_1568,
    ↓reduceIte, Bool.false_eq_true, pqxdhOps_opSize]
  simp (config := { maxSteps := 2000000 }) only [
    letV, bindV, caseOptV, caseSumV, findMV, anyMV, eLet, eLet2, eCaseOpt, eCaseSum, eAny, eFind, eMap,
    lit_s1Prim, lit_gPrim, lit_liftBase, lit_liftGdhToSigDdh,
    qKJO, qK, qJ, qO, qHdr, isSomeE, natEq,
    smBase, smFgL, smRaw, smLog, smPows, smMk, smUpd,
    stPrin, stSpks, stOpks, stSess, stResps, stUsedO, stUsedN, stKyb, stRo, stAdv, stSecb, stMk, stUpd,
    peIkAPk, sbSpkPk, sbPqspkPk, seSid, seHdr, reSid, reHdr, reMk, reUpd, hdIkAPk,
    optBytesEq, getDBytes, rDrKey, rAccFresh,
    encEC, encKEM, widenEC, consB, widenB,
    sBytes32, sDrKey96, ddhQ, qX25519, qX25519Base, qIsCanonical, qPow8,
    qSigVerify, qKemEncaps, qKemDecaps,
    litB, takeKB, dropB, lenB, eqB, u32OfNat, eqU32, v, compLitSize, exprLitSize, pqOpLitSize,
    List.length_nil, List.length_cons, List.length_replicate, sz_F_X25519_length,
    Nat.add_zero, Nat.zero_add, ↓reduceIte, Bool.false_eq_true]
  have : f.kOn.min S.N_dh = min f.kOn S.N_dh := rfl
  have : f.kOn.min S.N_sess_tot = min f.kOn S.N_sess_tot := rfl
  omega

private theorem sigSessLegsH_size_lit_le (S : Setup) (f : KeyIndKFuels) :
    10 * (sigKindInitiateSessLegH S f true).size + compLitSize (sigKindInitiateSessLegH S f true) +
    (10 * (sigKindInitiateSessLegH S f false).size + compLitSize (sigKindInitiateSessLegH S f false)) +
    (10 * (sigKindAcceptOpkSessLegH S f).size + compLitSize (sigKindAcceptOpkSessLegH S f)) +
    (10 * (sigKindAcceptNoOpkSessLegH S f).size + compLitSize (sigKindAcceptNoOpkSessLegH S f)) ≤
      1200 * bits f.kOn + 1200 * bits (min f.kOn S.N_dh) +
        120 * bits (min f.kOn S.N_sess_tot) + 120 * bits f.kFg + 300000 := by
  have h1 := sigInitSessLegH_size_lit_le S f true
  have h2 := sigInitSessLegH_size_lit_le S f false
  have h3 := sigAcceptSessLegsH_size_lit_le S f
  omega

private theorem sig1KeyKindHandleCH_size_le (S : Setup) (b : QueryBudget) :
    let f := keyIndKFuelsOfBudget S b
    (sig1KeyKindHandleCH S b).size ≤
      8 * bits (avlHeightCap f.kAvl) + 1640 * bits f.kOn + 1200 * bits (min f.kOn S.N_dh) +
        120 * bits (min f.kOn S.N_sess_tot) + 120 * bits f.kFg + 400000 := by
  let f := keyIndKFuelsOfBudget S b
  let A := Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs.sig1KeyActiveKindStTy
  rcases sigPayExprs_size_le S (A := A) S.N_send_opk S.N_opk with
    ⟨hP1, hPP, hPT, hPS, hPI1, hPA1, hPV0⟩
  rcases sigPayExprs_size_le S (A := A) S.N_send_no_opk S.N_no_opk with
    ⟨_, _, _, _, hPI2, hPA2, _⟩
  have hNoFg := sigNoFgLegs_size_lit_le f.kOn
  have hSess := sigSessLegsH_size_lit_le S f
  have hRo := sigKindRoArm_size_le S f
  have hA1 := liftSigDdhNoFgArm_size_le S (aop (.finVal S.N_id) .v0) (sigKindInitPrinLeg f.kOn)
  have hA2 := liftSigDdhNoFgArm_size_le S (aop (.finVal S.N_id) .v0)
    (sigWrapGdh2NoFgLeg fun pa sm bSt u => wrapBase2 pa sm (corruptB f.kOn bSt u))
  have hA3 := liftSigDdhNoFgArm_size_le S (finPairToNatE S.N_id S.N_recv .v0) (sigKindGenSpkLegH f.kOn)
  have hA4 := liftSigDdhNoFgArm_size_le S (finTripleToNatE S.N_id S.N_recv S.N_opk .v0)
    (sigWrapGdh2NoFgLeg fun pa sm bSt x => wrapSim2 pa (genOpkGdh2B f.kOn pa sm bSt x))
  have hA5 := liftSigDdhSessArm_size_le S (initPayToNatE S.N_send_opk S .v0)
    (sigKindInitiateSessLegH S f true)
  have hA6 := liftSigDdhSessArm_size_le S (initPayToNatE S.N_send_no_opk S .v0)
    (sigKindInitiateSessLegH S f false)
  have hA7 := liftSigDdhSessArm_size_le S (accPayToNatE S.N_opk S .v0)
    (sigKindAcceptOpkSessLegH S f)
  have hA8 := liftSigDdhSessArm_size_le S (accPayToNatE S.N_no_opk S .v0)
    (sigKindAcceptNoOpkSessLegH S f)
  have hA9 := liftSigDdhNoFgArm_size_le S (finSidToNatExpr S .v0)
    (sigWrapGdh2NoFgLeg fun pa sm bSt sid => wrapBase2 pa sm (testB f.kOn bSt sid))
  have hA12 := liftSigDdhNoFgArm_size_le S (finSidToNatExpr S .v0)
    (sigWrapGdh2NoFgLeg fun pa sm bSt sid => wrapBase2 pa sm (revealB f.kOn bSt sid))
  have hA13 := liftSigDdhNoFgArm_size_le S .v0
    (sigWrapGdh2NoFgLeg fun pa sm bSt sk => wrapSim2 pa (registerGdhB sm bSt sk))
  have hA14 := liftSigDdhNoFgArm_size_le S (finPairToNatE S.N_id S.N_recv .v0)
    (sigWrapGdh2NoFgLeg fun pa sm bSt x => wrapBase2 pa sm (revealSpkB f.kOn bSt x))
  have hC11 : ((.ret (.pair atomicRNoneE .v1) :
      Comp pqAtomicOps pqSigAndDdhIface (.unit :: [A, (pqKeyIndCodec S).Q])
        (.prod ((pqKeyIndCodec S).R) A))).size ≤ 20 := by
    simp only [atomicRNoneE, Comp.size, Expr.size, Expr.v1]; omega
  have hV1 : ((.v1 : Expr pqAtomicOps [A, (pqKeyIndCodec S).Q] ((pqKeyIndCodec S).Q))).size = 1 := rfl
  unfold sig1KeyKindHandleCH; dsimp only
  rw [dispatchKeyIndQ_size_eq]
  dsimp only [f, A] at *
  omega

end Sig

open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigBoundsCost (sigInitFinish_size_le)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH (sigKeyInd1KeyKindAtomicProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap)

/-- Static size bound for the hoisted `sigKeyInd1KeyKindAtomicProgH`, the same envelope as the
unhoisted `sigKeyInd1KeyKindAtomicProg_size_le`. -/
theorem sigKeyInd1KeyKindAtomicProgH_size_le (S : Setup) (b : QueryBudget) :
    (sigKeyInd1KeyKindAtomicProgH S b).size ≤
      reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) := by
  let f := keyIndKFuelsOfBudget S b
  rcases sigInitFinish_size_le S b with ⟨hInit, hFin⟩
  have hHdl := Sig.sig1KeyKindHandleCH_size_le S b
  have hbQ : bits b.q_total ≤ bits (stepCostBudget S b) :=
    bits_le_bits_stepCostBudget S b (by omega)
  have hbQ1 : bits (b.q_total + 1) ≤ bits (stepCostBudget S b) :=
    bits_le_bits_stepCostBudget S b (by omega)
  have hbSent : bits (keyIndSentinel S b) ≤ bits (stepCostBudget S b) :=
    le_trans (_root_.ReductionDsl.bits_mono
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.keyIndSentinel_le S b)) hbQ1
  have hbSig : bits (activeSigBudget S b) ≤ bits (stepCostBudget S b) :=
    le_trans (_root_.ReductionDsl.bits_mono (Nat.min_le_left _ _)) hbQ
  have hbOn : bits f.kOn ≤ bits (stepCostBudget S b) :=
    le_trans (_root_.ReductionDsl.bits_mono (show f.kOn ≤ b.q_total from Nat.min_le_right _ _)) hbQ
  have hbDh : bits (min f.kOn S.N_dh) ≤ bits (stepCostBudget S b) :=
    le_trans (_root_.ReductionDsl.bits_mono (Nat.min_le_left _ _)) hbOn
  have hbSess : bits (min f.kOn S.N_sess_tot) ≤ bits (stepCostBudget S b) :=
    le_trans (_root_.ReductionDsl.bits_mono (Nat.min_le_left _ _)) hbOn
  have hbFg : bits f.kFg ≤ bits (stepCostBudget S b) :=
    le_trans (_root_.ReductionDsl.bits_mono (show f.kFg ≤ b.q_total from Nat.min_le_left _ _)) hbQ
  have hbAvl : bits (avlHeightCap f.kAvl) ≤ bits (stepCostBudget S b) := by
    apply _root_.ReductionDsl.bits_mono
    have hkAvl : f.kAvl ≤ 3 * b.q_total + 1 := by
      dsimp only [f, keyIndKFuelsOfBudget]
      have := Nat.min_le_right b.q_on b.q_total
      have := Nat.min_le_right b.q_ro b.q_total
      omega
    have hLog : bits f.kAvl ≤ f.kAvl + 1 := by
      rw [bits_eq_log2_succ]
      exact Nat.succ_le_succ (Nat.log_le_self 2 f.kAvl)
    have hCap : avlHeightCap f.kAvl ≤ 6 * b.q_total + 4 := by
      unfold avlHeightCap; omega
    refine le_trans ?_ (_root_.SignalPqxdh.Security.le_stepCostBudget_of_lead_le
      _root_.SignalPqxdh.Security.two_pow_16_le_stepCostLead S b)
    have hMul : 2 ^ 16 * (b.q_total + 1) ≤ 2 ^ 16 * (b.q_total + 1) * (b.q_total + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega
  have hRedB : 410000 ≤ reductionSizeBudget := by decide
  have hMulB : 3108 * bits (stepCostBudget S b) ≤ 2 ^ 12 * bits (stepCostBudget S b) :=
    Nat.mul_le_mul_right _ (by decide)
  unfold CostedReduction.size sigKeyInd1KeyKindAtomicProgH
  dsimp only [f] at *
  omega

end SigSize

section GdhSize

open OracleSpec
open _root_.ReductionDsl (Expr Comp Var Ty Env Iface CostedReduction
  pqAtomicSig pqAtomicOps pqAtomicSamplers pqSigAndDdhIface pqKeyIndCodec
  B PB drKeyT bits bits_mono reductionSizeBudget atomicPureOps AtomicPureOp)
open _root_.SignalPqxdh (Setup QueryBudget keyIndSpec KeyIndQuery
  activeIdCount activeSpkCount activeOpkCount activeSendCount activeSendOpkCount)
open _root_.SignalPqxdh.Security (stepCostBudget keyIndQueryKind)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps sigAndDdhOracle ChallengerOracle U32)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (
  Ext PT v letV bindV caseOptV caseSumV findMV mapMV foldMV anyMV
  isSomeE eCaseOpt eCaseSum eAny eFind eMap eLet eLet2 litB rNone
  keyIndRespTy initQTy accQTy keyIndStateTy simTy paramsTy params2Ty gdhStateTy gdhState2Ty
  emptySimE emptyStE smMk smUpd stMk stUpd smBase paMk pa2Mk
  paU paV paUp paPrinFlag paPrinIdx paSpkIdx paOpkMode paOpkIdx paMode
  pa2U pa2V pa2Up pa2OpkMode
  wrapBase2 wrapSim2 corruptB testB revealB registerGdhB revealSpkB
  finishAcceptGdhC chooseArm2C bernoulliRatioGdhC
  sBool sIndex sBytes32 sRandom64 sDrKey96
  qX25519 qX25519Base qPow8 qIsCanonical qSigPkGen qSigSign qSigVerify
  qKemKeyGen qKemEncaps qKemDecaps
  fgPosTy fgPatchEntryTy drKeyTy bits_0 bits_1 bits_2 bits_3 bits_32 bits_eq_log2_succ)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (
  activeSigBudget fgActiveTotalIndexCount optNatMatchesE gdh1KeyActiveStateTy
  initPrin1KeyActiveGdhB genSpk1KeyActiveGdhB genSpkGdhActiveB genOpkActiveGdhB)
open Computational.Proofs.SignalPqxdh.AtomicLift (
  TagLift mapExpr mapComp tlSigDdhKeyInd tlSigDdhKeyInd_sizeLe embedTy embedCtx
  compRename exprRename exprRename_cost compRename_cost exprRename_size compRename_size
  mapExpr_size mapComp_size_le compLitSize exprLitSize pqOpLitSize pqxdhOps_opSize
  mapComp_cost_eleven_mul_le mapComp_cost_two_mul_le
  finSidToNatExpr bits_le_bits_stepCostBudget)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (
  avlHeightCap aop)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableCost (
  avlSearchB192C_size_le avlInsertAtPathC_size_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (
  keyIndSentinel keyIndSentinel_le dispatchKeyIndQ
  finPairToNatE finTripleToNatE initPayToNatE accPayToNatE atomicRNoneE
  runAt2 runAt3 runAt4 ren1)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKCost (
  dispatchKeyIndQ_online_costAt_le dispatchKeyIndQ_ro_costAt_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK (
  KeyIndKFuels keyIndKFuelsOfBudget
  fgShadowAtomicTy fgSessCtrTy seqFgEntryTy gdhLift1Key liftGdhAtomic runAt1
  roParsedShadowAtomicC roRawFallbackShadowAtomicC roParsedPostPosShadowAtomicC
  roParsedPrePos160C roParsedPrePos192C fgSessScanPackC sessScanMinPredC sampleDrKey96LiftC
  fgPatchShadowC initiateGdhActiveShadowInnerB acceptOpkGdh2ShadowB acceptNoOpkGdhShadowB
  gdhFinishK extractMode0KC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKCost (
  roParsedShadowAtomicC_cost_le
  initiateGdhActiveShadowInnerB_atomic_cost_le
  acceptOpkGdh2ShadowB_atomic_cost_le
  acceptNoOpkGdhShadowB_atomic_cost_le)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (
  initParams1KeyKindC gdhKindInitPrinLeg gdhKindGenSpkLeg gdhKindGenOpkLeg gdhWrapDelegNoFgLeg
  gdhKindInitiateSessLeg gdhKindAcceptOpkSessLeg gdhKindAcceptNoOpkSessLeg
  gdh1KeyActiveKindStateTy liftSigDdhNoFgArm liftSigDdhSessArm gdhKindRoArm
  gdh1KeyKindBaseInit gdh1KeyKindInitC gdh1KeyKindHandleC gdh1KeyKindFinishC
  fgKeyInd1KeyGapDhKindAtomicProg)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (
  liftGdhComp liftGdhComp_cost liftGdhComp_costUB liftGdhComp_size
  sigChalQ_dsl sigChalQ_dsl_costUB sigChalQ_dsl_size)

namespace Gdh


open _root_.SignalPqxdh (F_X25519)
open _root_.SignalPqxdh.LegacyCosted (gapDhDdhOracle pqChalIface pqPrimIface pqGapDhIface pqSamplers)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (
  liftBase gPrim peMk peUpd peSecIKA0 peSecIKAsign peIkAPk peIkSignPk peCorrupted
  sbMk sbUpd sbSpkSk sbSpkPk sbSpkSig sbPqspkSk sbPqspkPk sbPqspkSig sbRevealed
  oeMk oeOpkSk oeOpkPk oeConsumed oeUpd
  buMk buIkB buSpkId buSpkB buSpkSig buOpkB buPqspkId buPqspkB buPqspkSig
  hdMk hdIkAPk hdEkAPk hdSpkId hdOpkId hdPqspkId hdKemCt
  seMk seUpd seSid seHonestPeer sePeerIk sePeerSpk sePeerOpk sePeerPqspk
  seSpkHon seOpkHon sePqspkHon seEkASk seFresh seDrReal seDrRand seHdr seTested seRevealed
  reMk reUpd reSid reRespIk reSpk reOpk rePqspk reHdr reSenderHonest reDrReal reDrRand reTested reRevealed
  stPrin stSpks stOpks stSess stResps stUsedO stUsedN stKyb stRo stAdv stSecb
  smFgL smRaw smLog smPows feMk feDk fePos1 fePos2 fePos3 fePos4 feSs
  rs rCorr rAccFresh rDh rInitPrin rBundle rPk rHdr rInitUnfresh rDrKey rSpkSk
  qK qJ qO qHdr qKJO paDhFlag paEphIdx freshE buildSecretsE catB consB eqU32
  isAdvPowsE isAdvRegC chooseRespRandC recordRespC hkdfOrRoC acceptKeysC ephSidMatchesE
  natEq nat2Eq nat3Eq sidEq orE mulRight optBytesEq optU32Eq kyberEq kyberCheckE nonZero32
  isSomeE optFst optSnd initSidE getDBytes u32OfNat encEC encKEM widenEC widenB eqB lenB
  slice32 takeKB dropB ddhQ qHkdfDerive96
  koskBundleOkPowsC koskSenderOkPowsC resolveSigPkC lookupSpkSkC honestPeerC checkProvC
  isGameSpkC isGameOpkC findHonestC chooseInitRandC partnerC
  computePosC computeOptPosInitC mkSecretPosC mkPairPosC entryMatchesC ddhEqC ddhEqOptC
  logFindC spkPowsC findMapStepC initDh1CandC respDh1CandC lookupFromPowsE respBundleKeyE)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh (
  bits_64 bits_96 bits_128 bits_160 bits_192)
open Computational.Proofs.SignalPqxdh.AtomicLift (atomicSize_le_budget)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK (
  emptyFgShadowE wkSndVar roNotPrefixE roLenEqE seqFgEntryDkE
  roHitRespSimE rawMissRespSimE parsedMissRespSimE fgSessScanC
  fgPatchShadowC initiateGdhActiveShadowInnerB acceptOpkGdhCoreShadowB
  acceptOpkGdh2ShadowB acceptNoOpkGdhShadowB)

set_option allowUnsafeReducibility true in
attribute [local implicit_reducible] sigAndDdhOracle gapDhDdhOracle
  pqChalIface pqPrimIface pqGapDhIface
  _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface pqSamplers

private theorem act_liftBase_size_aux {C : ChallengerOracle} {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps pqPrimIface Γ t) :
    (liftBase (C := C) c).size = c.size := by
  induction c <;> simp_all [liftBase, Comp.size, pqChalIface, pqPrimIface]

private theorem act_liftGdhComp_size_aux {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps pqGapDhIface Γ t) :
    (liftGdhComp c).size = c.size := by
  induction c with
  | query g _ => rcases g with _ | ⟨⟩ <;> rfl
  | sample _ _ => rfl
  | _ => simp_all [liftGdhComp, Comp.size]

private theorem act_liftBase_litSize_aux {C : ChallengerOracle} {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps pqPrimIface Γ t) :
    compLitSize (liftBase (C := C) c) = compLitSize c := by
  induction c <;> simp_all [liftBase, compLitSize, pqChalIface, pqPrimIface]

private theorem act_liftGdhComp_litSize_aux {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps pqGapDhIface Γ t) :
    compLitSize (liftGdhComp c) = compLitSize c := by
  induction c with
  | query g _ => rcases g with _ | ⟨⟩ <;> rfl
  | sample _ _ => rfl
  | _ => simp_all [liftGdhComp, compLitSize]

@[local simp] private theorem act_liftBase_size {C : ChallengerOracle} {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps pqPrimIface Γ t) :
    (liftBase (C := C) c).size = c.size := act_liftBase_size_aux c

@[local simp] private theorem act_gPrim_size {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps pqPrimIface Γ t) :
    (gPrim c).size = c.size := act_liftBase_size c

@[local simp] private theorem act_liftGdhComp_size {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps pqGapDhIface Γ t) :
    (liftGdhComp c).size = c.size := act_liftGdhComp_size_aux c

@[local simp] private theorem act_liftBase_litSize {C : ChallengerOracle} {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps pqPrimIface Γ t) :
    compLitSize (liftBase (C := C) c) = compLitSize c := act_liftBase_litSize_aux c

@[local simp] private theorem act_gPrim_litSize {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps pqPrimIface Γ t) :
    compLitSize (gPrim c) = compLitSize c := act_liftBase_litSize c

@[local simp] private theorem act_liftGdhComp_litSize {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps pqGapDhIface Γ t) :
    compLitSize (liftGdhComp c) = compLitSize c := act_liftGdhComp_litSize_aux c

@[local simp] private theorem act_F_X25519_length : F_X25519.length = 32 := rfl

set_option linter.unusedSimpArgs false in
private theorem act_bernoulliRatioGdhC_size_and_lit {Δ : List PT} (A B : Nat) :
    (bernoulliRatioGdhC (Δ := Δ) A B).size ≤ 25 ∧
    compLitSize (bernoulliRatioGdhC (Δ := Δ) A B) = 0 := by
  unfold bernoulliRatioGdhC
  split_ifs <;>
    simp [bindV, act_gPrim_size, act_gPrim_litSize, gPrim, liftBase, sIndex, v,
      Comp.size, Expr.size, compLitSize, exprLitSize, bits_1]

private theorem act_chooseArm2C_size_and_lit {Γ₁ Δ : List PT} [Ext Γ₁ Δ] {τ : PT}
    (w1 w2 : Nat)
    (c1 c2 : ∀ {Δ' : List PT} [Ext Γ₁ Δ'], Comp pqxdhOps pqGapDhIface Δ' τ)
    (B1 B2 L1 L2 : Nat)
    (hc1 : ∀ {Δ' : List PT} [Ext Γ₁ Δ'],
      (c1 (Δ' := Δ')).size ≤ B1 ∧ compLitSize (c1 (Δ' := Δ')) ≤ L1)
    (hc2 : ∀ {Δ' : List PT} [Ext Γ₁ Δ'],
      (c2 (Δ' := Δ')).size ≤ B2 ∧ compLitSize (c2 (Δ' := Δ')) ≤ L2) :
    (chooseArm2C (Γ₁ := Γ₁) (Δ := Δ) w1 w2 c1 c2).size ≤ B1 + B2 + 30 ∧
    compLitSize (chooseArm2C (Γ₁ := Γ₁) (Δ := Δ) w1 w2 c1 c2) ≤ L1 + L2 := by
  unfold chooseArm2C
  split_ifs with hw1 hw2
  · exact ⟨le_trans hc2.1 (by omega), le_trans hc2.2 (by omega)⟩
  · exact ⟨le_trans hc1.1 (by omega), le_trans hc1.2 (by omega)⟩
  · obtain ⟨hbSz, hbLit⟩ := act_bernoulliRatioGdhC_size_and_lit (Δ := Δ) w1 w2
    obtain ⟨hSz1, hLit1⟩ := hc1 (Δ' := .bool :: Δ)
    obtain ⟨hSz2, hLit2⟩ := hc2 (Δ' := .bool :: Δ)
    simp only [bindV, v, Comp.size, Expr.size, compLitSize, exprLitSize]
    exact ⟨by omega, by omega⟩

set_option linter.unusedSimpArgs false in
private theorem initParams1KeyKindC_size_and_lit (S : Setup) (b : QueryBudget)
    {Γ₁ Δ : List PT} [Ext Γ₁ Δ] (uv : Var Γ₁ (.prod (_root_.SignalPqxdh.LegacyCosted.B 32)
      (_root_.SignalPqxdh.LegacyCosted.B 32))) :
    (initParams1KeyKindC S b (Δ := Δ) uv).size ≤ 16 * bits (keyIndSentinel S b) + 400 ∧
    compLitSize (initParams1KeyKindC S b (Δ := Δ) uv) ≤ 10 := by
  let unreach := keyIndSentinel S b
  let n_id := activeIdCount S b.q_on
  let n_spk := activeSpkCount S b.q_on
  let n_opk := activeOpkCount S b.q_on
  let n_send := activeSendCount S b.q_on
  let n_send_opk := activeSendOpkCount S b.q_on
  let nA := n_id * n_spk
  let nC := n_send * n_spk
  let nB := n_send * n_id
  let nD := n_send_opk * n_opk
  have hA : ∀ {Δ' : List PT} [Ext Γ₁ Δ'], (fun c : Comp pqxdhOps pqGapDhIface Δ' paramsTy =>
      c.size ≤ 4 * bits unreach + 60 ∧ compLitSize c ≤ 0)
      (if nA = 0 then
        .ret (paMk (.fst (v uv)) (.snd (v uv)) (.fst (v uv)) (.bool true) (.nat 0) (.bool true)
          (.nat unreach) (.nat 0) (.bool false) (.nat unreach) (.nat 0))
       else
        bindV (gPrim (sIndex n_id)) fun pOrd => bindV (gPrim (sIndex n_spk)) fun spkOrd =>
        .ret (paMk (.fst (v uv)) (.snd (v uv)) (.fst (v uv)) (.bool true) (v pOrd) (.bool true)
          (.nat unreach) (v spkOrd) (.bool false) (.nat unreach) (.nat 0))) := by
    intro Δ' _; split_ifs <;> {
      simp only [paMk, bindV, act_gPrim_size, act_gPrim_litSize, gPrim, liftBase, sIndex, v,
        Comp.size, Expr.size, compLitSize, exprLitSize, pqOpLitSize, bits_0]
      exact ⟨by omega, by omega⟩ }
  have hC : ∀ {Δ' : List PT} [Ext Γ₁ Δ'], (fun c : Comp pqxdhOps pqGapDhIface Δ' paramsTy =>
      c.size ≤ 4 * bits unreach + 60 ∧ compLitSize c ≤ 0)
      (if nC = 0 then
        .ret (paMk (.fst (v uv)) (.snd (v uv)) (.fst (v uv)) (.bool false) (.nat unreach)
          (.bool false) (.nat 0) (.nat 0) (.bool false) (.nat unreach) (.nat 1))
       else
        bindV (gPrim (sIndex n_send)) fun ephOrd => bindV (gPrim (sIndex n_spk)) fun spkOrd =>
        .ret (paMk (.fst (v uv)) (.snd (v uv)) (.fst (v uv)) (.bool false) (.nat unreach)
          (.bool false) (v ephOrd) (v spkOrd) (.bool false) (.nat unreach) (.nat 1))) := by
    intro Δ' _; split_ifs <;> {
      simp only [paMk, bindV, act_gPrim_size, act_gPrim_litSize, gPrim, liftBase, sIndex, v,
        Comp.size, Expr.size, compLitSize, exprLitSize, pqOpLitSize, bits_0, bits_1]
      exact ⟨by omega, by omega⟩ }
  have hB : ∀ {Δ' : List PT} [Ext Γ₁ Δ'], (fun c : Comp pqxdhOps pqGapDhIface Δ' paramsTy =>
      c.size ≤ 4 * bits unreach + 60 ∧ compLitSize c ≤ 0)
      (if nB = 0 then
        .ret (paMk (.snd (v uv)) (.fst (v uv)) (.fst (v uv)) (.bool true) (.nat 0) (.bool false)
          (.nat 0) (.nat unreach) (.bool false) (.nat unreach) (.nat 2))
       else
        bindV (gPrim (sIndex n_send)) fun ephOrd => bindV (gPrim (sIndex n_id)) fun pOrd =>
        .ret (paMk (.snd (v uv)) (.fst (v uv)) (.fst (v uv)) (.bool true) (v pOrd) (.bool false)
          (v ephOrd) (.nat unreach) (.bool false) (.nat unreach) (.nat 2))) := by
    intro Δ' _; split_ifs <;> {
      simp only [paMk, bindV, act_gPrim_size, act_gPrim_litSize, gPrim, liftBase, sIndex, v,
        Comp.size, Expr.size, compLitSize, exprLitSize, pqOpLitSize, bits_0, bits_2]
      exact ⟨by omega, by omega⟩ }
  have hD : ∀ {Δ' : List PT} [Ext Γ₁ Δ'], (fun c : Comp pqxdhOps pqGapDhIface Δ' paramsTy =>
      c.size ≤ 4 * bits unreach + 60 ∧ compLitSize c ≤ 0)
      (if nD = 0 then
        .ret (paMk (.fst (v uv)) (.snd (v uv)) (.fst (v uv)) (.bool false) (.nat unreach)
          (.bool false) (.nat 0) (.nat unreach) (.bool true) (.nat 0) (.nat 3))
       else
        bindV (gPrim (sIndex n_send_opk)) fun ephOrd => bindV (gPrim (sIndex n_opk)) fun opkOrd =>
        .ret (paMk (.fst (v uv)) (.snd (v uv)) (.fst (v uv)) (.bool false) (.nat unreach)
          (.bool false) (v ephOrd) (.nat unreach) (.bool true) (v opkOrd) (.nat 3))) := by
    intro Δ' _; split_ifs <;> {
      simp only [paMk, bindV, act_gPrim_size, act_gPrim_litSize, gPrim, liftBase, sIndex, v,
        Comp.size, Expr.size, compLitSize, exprLitSize, pqOpLitSize, bits_0, bits_3]
      exact ⟨by omega, by omega⟩ }
  unfold initParams1KeyKindC; dsimp only
  by_cases h0 : fgActiveTotalIndexCount S b.q_on = 0
  · simp only [h0, ↓reduceIte, paMk, v, Comp.size, Expr.size, compLitSize, exprLitSize, bits_0]
    exact ⟨by omega, by omega⟩
  · simp only [h0, ↓reduceIte]
    have hTree := act_chooseArm2C_size_and_lit (Γ₁ := Γ₁) (Δ := Δ)
      (activeIdCount S b.q_on * activeSpkCount S b.q_on +
        activeSendCount S b.q_on * activeSpkCount S b.q_on)
      (activeSendCount S b.q_on * activeIdCount S b.q_on +
        activeSendOpkCount S b.q_on * activeOpkCount S b.q_on)
      _ _ ((4 * bits unreach + 60) + (4 * bits unreach + 60) + 30)
      ((4 * bits unreach + 60) + (4 * bits unreach + 60) + 30) 0 0
      (fun {Δ'} [_] => act_chooseArm2C_size_and_lit (Γ₁ := Γ₁) (Δ := Δ')
        (activeIdCount S b.q_on * activeSpkCount S b.q_on)
        (activeSendCount S b.q_on * activeSpkCount S b.q_on) _ _
        (4 * bits unreach + 60) (4 * bits unreach + 60) 0 0
        (fun {Δ''} [_] => hA (Δ' := Δ'')) (fun {Δ''} [_] => hC (Δ' := Δ'')))
      (fun {Δ'} [_] => act_chooseArm2C_size_and_lit (Γ₁ := Γ₁) (Δ := Δ')
        (activeSendCount S b.q_on * activeIdCount S b.q_on)
        (activeSendOpkCount S b.q_on * activeOpkCount S b.q_on) _ _
        (4 * bits unreach + 60) (4 * bits unreach + 60) 0 0
        (fun {Δ''} [_] => hB (Δ' := Δ'')) (fun {Δ''} [_] => hD (Δ' := Δ'')))
    exact ⟨hTree.1.trans (by dsimp only [unreach]; omega), hTree.2.trans (by omega)⟩

set_option linter.unusedSimpArgs false in
private theorem gdh1KeyKindInitC_size_le (S : Setup) (b : QueryBudget) :
    (gdh1KeyKindInitC S b).size ≤
      160 * bits (keyIndSentinel S b) + 10 * bits (activeSigBudget S b) + 5500 := by
  obtain ⟨hP_sz, hP_lit⟩ := initParams1KeyKindC_size_and_lit S b
    (Γ₁ := [.prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32),
            .prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32)])
    (Δ := [.prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32),
           .prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32)]) .zero
  have hBaseSz : (gdh1KeyKindBaseInit S b).size ≤
      16 * bits (keyIndSentinel S b) + bits (activeSigBudget S b) + 500 := by
    simp only [gdh1KeyKindBaseInit, emptySimE, smMk, emptyStE, stMk,
      letV, bindV, act_liftGdhComp_size, act_gPrim_size, sBool, v,
      Comp.size, Expr.size, bits_0]
    omega
  have hBaseLit : compLitSize (gdh1KeyKindBaseInit S b) ≤ 100 := by
    simp only [gdh1KeyKindBaseInit, emptySimE, smMk, emptyStE, stMk,
      letV, bindV, act_liftGdhComp_litSize, act_gPrim_litSize, sBool, v,
      compLitSize, exprLitSize, pqOpLitSize, Nat.add_zero, Nat.zero_add]
    omega
  have hMap := mapComp_size_le tlSigDdhKeyInd tlSigDdhKeyInd_sizeLe (gdh1KeyKindBaseInit S b)
  have hEmp : (emptyFgShadowE (Γ := [.prod .unit (embedTy gdh1KeyActiveStateTy),
      .prod (PB 32) (PB 32)])).size ≤ 200 := by
    simp only [emptyFgShadowE,
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlEmptyE,
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.dfltB192E,
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.dfltDrKeyE,
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.dfltFgRoValE,
      aop, Expr.size, pqAtomicOps, atomicPureOps, AtomicPureOp.opSize, bits_0, List.length_nil]
    omega
  unfold gdh1KeyKindInitC
  simp only [Comp.size, Expr.size]
  omega

private theorem bind_atomic_size_le {Γ : List (Ty pqAtomicSig)} {τ σ : Ty pqAtomicSig}
    (c₁ : Comp pqAtomicOps pqSigAndDdhIface Γ τ)
    (c₂ : Comp pqAtomicOps pqSigAndDdhIface (τ :: Γ) σ) {n₁ n₂ n : Nat}
    (h₁ : c₁.size ≤ n₁) (h₂ : c₂.size ≤ n₂) (h : n₁ + n₂ + 1 ≤ n) :
    (Comp.bind c₁ c₂).size ≤ n := by
  simp only [Comp.size]; omega

private theorem caseOpt_atomic_size_le {Γ : List (Ty pqAtomicSig)} {α σ : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ (.opt α))
    (c₁ : Comp pqAtomicOps pqSigAndDdhIface Γ σ)
    (c₂ : Comp pqAtomicOps pqSigAndDdhIface (α :: Γ) σ) {ne n₁ n₂ n : Nat}
    (he : e.size ≤ ne) (h₁ : c₁.size ≤ n₁) (h₂ : c₂.size ≤ n₂) (h : ne + n₁ + n₂ + 1 ≤ n) :
    (Comp.caseOpt e c₁ c₂).size ≤ n := by
  simp only [Comp.size]; omega

set_option linter.unusedSimpArgs false in
private theorem gdhKindRoArm_size_le (S : Setup) (f : KeyIndKFuels) :
    (gdhKindRoArm S f).size ≤ 8 * bits (avlHeightCap f.kAvl) + 100 * bits f.kOn + 45000 := by
  have hPre160 : (liftGdhAtomic gdhLift1Key
      (roParsedPrePos160C (Γ := [_root_.SignalPqxdh.LegacyCosted.B 192])
        (Δ := [_root_.SignalPqxdh.LegacyCosted.B 192]) .zero)).size ≤ 5000 := by
    dsimp only [liftGdhAtomic, gdhLift1Key]
    refine (mapComp_size_le tlSigDdhKeyInd tlSigDdhKeyInd_sizeLe _).trans ?_
    rw [act_liftGdhComp_size, act_liftGdhComp_litSize]
    simp only [roParsedPrePos160C, mkSecretPosC, slice32, takeKB, dropB, letV, bindV, eCaseOpt,
      act_gPrim_size, act_gPrim_litSize, gPrim, liftBase, qIsCanonical, ddhQ,
      litB, eqB, v, Comp.size, Expr.size, compLitSize, exprLitSize, pqOpLitSize,
      bits_32, bits_64, bits_96, bits_128, bits_160, bits_192,
      List.length_nil, List.length_replicate, Nat.add_zero, Nat.zero_add]
    simp only [_root_.SignalPqxdh.LegacyCosted.pqxdhOps, _root_.SignalPqxdh.LegacyCosted.pqBytesOps,
      ReductionDsl.Ops.sum, Sum.elim_inl]
    omega
  have hPre192 : (liftGdhAtomic gdhLift1Key
      (roParsedPrePos192C (Γ := [_root_.SignalPqxdh.LegacyCosted.B 192])
        (Δ := [_root_.SignalPqxdh.LegacyCosted.B 192]) .zero)).size ≤ 6500 := by
    dsimp only [liftGdhAtomic, gdhLift1Key]
    refine (mapComp_size_le tlSigDdhKeyInd tlSigDdhKeyInd_sizeLe _).trans ?_
    rw [act_liftGdhComp_size, act_liftGdhComp_litSize]
    simp only [roParsedPrePos192C, mkSecretPosC, slice32, takeKB, dropB, letV, bindV, eCaseOpt,
      act_gPrim_size, act_gPrim_litSize, gPrim, liftBase, qIsCanonical, ddhQ,
      litB, eqB, v, Comp.size, Expr.size, compLitSize, exprLitSize, pqOpLitSize,
      bits_32, bits_64, bits_96, bits_128, bits_160, bits_192,
      List.length_nil, List.length_replicate, Nat.add_zero, Nat.zero_add]
    simp only [_root_.SignalPqxdh.LegacyCosted.pqxdhOps, _root_.SignalPqxdh.LegacyCosted.pqBytesOps,
      ReductionDsl.Ops.sum, Sum.elim_inl]
    omega
  have hScan : (liftGdhAtomic gdhLift1Key (fgSessScanPackC f.kOn)).size ≤
      40 * bits f.kOn + 8000 := by
    dsimp only [liftGdhAtomic, gdhLift1Key]
    refine (mapComp_size_le tlSigDdhKeyInd tlSigDdhKeyInd_sizeLe _).trans ?_
    rw [act_liftGdhComp_size, act_liftGdhComp_litSize]
    simp (config := { maxSteps := 500000 }) only [
      fgSessScanPackC, fgSessScanC, sessScanMinPredC, entryMatchesC, ddhEqC, ddhEqOptC, orE,
      fePos1, fePos2, fePos3, fePos4, feSs,
      letV, bindV, caseOptV, caseSumV, findMV, ddhQ, eqB, v,
      Comp.size, Expr.size, compLitSize, exprLitSize, pqOpLitSize, Nat.add_zero, Nat.zero_add]
    simp only [_root_.SignalPqxdh.LegacyCosted.pqxdhOps, _root_.SignalPqxdh.LegacyCosted.pqBytesOps,
      ReductionDsl.Ops.sum, Sum.elim_inl]
    omega
  have hDr : ∀ {Γ}, (sampleDrKey96LiftC gdhLift1Key (Γ := Γ)).size ≤ 50 := by
    intro Γ; simp only [sampleDrKey96LiftC, compRename_size]; dsimp only [liftGdhAtomic, gdhLift1Key]
    refine (mapComp_size_le tlSigDdhKeyInd tlSigDdhKeyInd_sizeLe _).trans ?_
    rw [act_liftGdhComp_size, act_liftGdhComp_litSize]
    simp [act_gPrim_size, act_gPrim_litSize, gPrim, liftBase, sDrKey96,
      Comp.size, Expr.size, compLitSize, exprLitSize]
  have hPure :
      roNotPrefixE.size + exprLitSize roNotPrefixE ≤ 200 ∧
      (roLenEqE 160).size + exprLitSize (roLenEqE 160) ≤ 50 ∧
      (roLenEqE 192).size + exprLitSize (roLenEqE 192) ≤ 50 ∧
      seqFgEntryDkE.size + exprLitSize seqFgEntryDkE ≤ 50 ∧
      roHitRespSimE.size + exprLitSize roHitRespSimE ≤ 100 ∧
      rawMissRespSimE.size + exprLitSize rawMissRespSimE ≤ 100 ∧
      parsedMissRespSimE.size + exprLitSize parsedMissRespSimE ≤ 200 := by
    simp only [roNotPrefixE, roLenEqE, seqFgEntryDkE, roHitRespSimE, rawMissRespSimE,
      parsedMissRespSimE, feDk, feMk, rDrKey, smUpd, smMk, smBase, smFgL, smRaw, smLog, smPows,
      natEq, lenB, takeKB, eqB, litB, act_F_X25519_length, v,
      Expr.size, exprLitSize, pqOpLitSize, bits_32, bits_160, bits_192, Nat.add_zero, Nat.zero_add]
    simp only [_root_.SignalPqxdh.LegacyCosted.pqxdhOps, _root_.SignalPqxdh.LegacyCosted.pqBytesOps,
      ReductionDsl.Ops.sum, Sum.elim_inl]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  obtain ⟨hNP, hL160, hL192, hDk, hHit, hRawM, hParM⟩ := hPure
  have hRaw : (roRawFallbackShadowAtomicC gdhLift1Key f).size ≤
      2 * bits (avlHeightCap f.kAvl) + 3200 := by
    unfold roRawFallbackShadowAtomicC
    refine bind_atomic_size_le _ _ (avlSearchB192C_size_le _ _ _) ?_ (n₂ := bits (avlHeightCap f.kAvl) + 2800) ?_
    · refine caseOpt_atomic_size_le _ _ _ (ne := 5) (by simp [Expr.size, Expr.v0])
        (n₁ := bits (avlHeightCap f.kAvl) + 2400) ?_ (n₂ := 300) ?_ (by omega)
      · refine bind_atomic_size_le _ _ hDr ?_ (n₂ := bits (avlHeightCap f.kAvl) + 2300) (by omega)
        refine bind_atomic_size_le _ _ (avlInsertAtPathC_size_le _ _ _ _ _) ?_ (n₂ := 500) ?_
        · simp only [runAt3, Comp.size, compRename_size, exprRename_size, mapExpr_size,
            Expr.size, Expr.v0, Expr.v1, Expr.v3]; omega
        · simp only [aop, Expr.size, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
            pqAtomicOps, atomicPureOps, AtomicPureOp.opSize, bits_192]; omega
      · simp only [runAt3, Comp.size, compRename_size, exprRename_size, mapExpr_size,
          Expr.size, Expr.v0, Expr.v2, Expr.v3]; omega
    · simp only [aop, Expr.size, Expr.v0, Expr.v1, pqAtomicOps, atomicPureOps, AtomicPureOp.opSize, bits_192]; omega
  have hPost : (roParsedPostPosShadowAtomicC gdhLift1Key f).size ≤
      2 * bits (avlHeightCap f.kAvl) + 40 * bits f.kOn + 12000 := by
    unfold roParsedPostPosShadowAtomicC
    refine bind_atomic_size_le _ _ (avlSearchB192C_size_le _ _ _) ?_
      (n₂ := bits (avlHeightCap f.kAvl) + 40 * bits f.kOn + 11700) ?_
    · refine bind_atomic_size_le _ _ (n₁ := 40 * bits f.kOn + 8100)
        (by simp only [runAt3, Comp.size, compRename_size, exprRename_size, Expr.size,
              Expr.v0, Expr.v1, Expr.v2, bits_0, bits_1]; omega)
        ?_ (n₂ := bits (avlHeightCap f.kAvl) + 3500) (by omega)
      refine caseOpt_atomic_size_le _ _ _ (ne := 5) (by simp [Expr.size, Expr.v0])
        (n₁ := bits (avlHeightCap f.kAvl) + 3150) ?_ (n₂ := 300) ?_ (by omega)
      · refine caseOpt_atomic_size_le _ _ _ (ne := 5) (by simp [Expr.size, Expr.v1])
          (n₁ := bits (avlHeightCap f.kAvl) + 2900) ?_ (n₂ := 200) ?_ (by omega)
        · refine bind_atomic_size_le _ _ hDr ?_ (n₂ := bits (avlHeightCap f.kAvl) + 2800) (by omega)
          refine bind_atomic_size_le _ _ (avlInsertAtPathC_size_le _ _ _ _ _) ?_ (n₂ := 1000) ?_
          · simp only [runAt4, Comp.size, compRename_size, exprRename_size, mapExpr_size,
              Expr.size, Expr.v0, Expr.v1, bits_1]; omega
          · simp only [aop, Expr.size, Expr.v0, Expr.v2, pqAtomicOps, atomicPureOps, AtomicPureOp.opSize, bits_192]; omega
        · simp only [runAt3, Comp.size, compRename_size, exprRename_size, mapExpr_size,
            Expr.size, Expr.v0]; omega
      · simp only [runAt3, Comp.size, compRename_size, exprRename_size, mapExpr_size,
          Expr.size, Expr.v0]; omega
    · simp only [aop, Expr.size, Expr.v1, Expr.v2, pqAtomicOps, atomicPureOps, AtomicPureOp.opSize, bits_192]; omega
  unfold gdhKindRoArm roParsedShadowAtomicC
  simp only [runAt1, runAt2, runAt3, Comp.size, compRename_size, exprRename_size, mapExpr_size,
    Expr.size, Expr.v0, Expr.v1, Expr.v2]
  omega

set_option linter.unusedSimpArgs false in
private theorem gdhPayExprs_size_le (S : Setup) {A : Ty pqAtomicSig} (N_s N_o : Nat) :
    (aop (.finVal S.N_id) (.v0 : Expr pqAtomicOps [.base (.fin S.N_id), A, (pqKeyIndCodec S).Q] _)).size ≤ 60 ∧
    (finPairToNatE S.N_id S.N_recv
      (.v0 : Expr pqAtomicOps [.prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)), A, (pqKeyIndCodec S).Q] _)).size ≤ 60 ∧
    (finTripleToNatE S.N_id S.N_recv S.N_opk
      (.v0 : Expr pqAtomicOps [.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv)) (.base (.fin S.N_opk))),
        A, (pqKeyIndCodec S).Q] _)).size ≤ 60 ∧
    (finSidToNatExpr S (.v0 : Expr pqAtomicOps (_root_.ReductionDsl.sidT S :: [A, (pqKeyIndCodec S).Q]) _)).size ≤ 60 ∧
    (initPayToNatE N_s S
      (.v0 : Expr pqAtomicOps [.prod (.base (.fin S.N_id)) (.prod (.base (.fin N_s))
        (_root_.ReductionDsl.bundleT (ℓ := 0) (Pt := Empty))), A, (pqKeyIndCodec S).Q] _)).size ≤ 60 ∧
    (accPayToNatE N_o S
      (.v0 : Expr pqAtomicOps [.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv))
        (.prod (.base (.fin N_o)) (_root_.ReductionDsl.hdrT (ℓ := 0) (Pt := Empty)))),
        A, (pqKeyIndCodec S).Q] _)).size ≤ 60 ∧
    (.v0 : Expr pqAtomicOps [PB 32, A, (pqKeyIndCodec S).Q] (PB 32)).size ≤ 60 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [finPairToNatE, finTripleToNatE, finSidToNatExpr, initPayToNatE, accPayToNatE,
      aop, Expr.size, Expr.v0, pqAtomicOps, atomicPureOps, AtomicPureOp.opSize]; omega)

private theorem liftSigDdhNoFgArm_size_le (S : Setup) {stTy qPayTy : PT} {PayAtomic : Ty pqAtomicSig}
    (arm : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
      [stTy, qPayTy] (.prod keyIndRespTy stTy))
    (payE : Expr pqAtomicOps
      (PayAtomic :: [.prod (embedTy stTy) fgShadowAtomicTy, (pqKeyIndCodec S).Q])
      (embedTy qPayTy)) :
    (liftSigDdhNoFgArm S payE arm).size ≤ (mapComp tlSigDdhKeyInd arm).size + payE.size + 25 := by
  unfold liftSigDdhNoFgArm runAt2
  simp only [Comp.size, compRename_size, exprRename_size, Expr.size, Expr.v0, Expr.v1, Expr.v2]
  omega

private theorem liftSigDdhSessArm_size_le (S : Setup) {stTy qPayTy : PT} {PayAtomic : Ty pqAtomicSig}
    (arm : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
      [.prod stTy fgSessCtrTy, qPayTy] (.prod keyIndRespTy (.prod stTy fgSessCtrTy)))
    (payE : Expr pqAtomicOps
      (PayAtomic :: [.prod (embedTy stTy) fgShadowAtomicTy, (pqKeyIndCodec S).Q])
      (embedTy qPayTy)) :
    (liftSigDdhSessArm S payE arm).size ≤ (mapComp tlSigDdhKeyInd arm).size + payE.size + 45 := by
  unfold liftSigDdhSessArm runAt2
  simp only [Comp.size, compRename_size, exprRename_size, Expr.size, Expr.v0, Expr.v1, Expr.v2]
  omega

open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH (
  genSpkGdhActiveBH genSpk1KeyActiveGdhBH gdhKindGenSpkLegH)

private theorem bits_1568_gdh : bits 1568 = 11 := by decide

set_option linter.unusedSimpArgs false in
private theorem gdhNoFgLegs_size_le (K : Nat) :
    (mapComp tlSigDdhKeyInd (gdhKindInitPrinLeg K)).size ≤ 120 * bits K + 16000 ∧
    (mapComp tlSigDdhKeyInd (gdhKindGenSpkLegH K)).size ≤ 120 * bits K + 16000 ∧
    (mapComp tlSigDdhKeyInd (gdhKindGenOpkLeg K)).size ≤ 120 * bits K + 16000 ∧
    (mapComp tlSigDdhKeyInd (gdhWrapDelegNoFgLeg fun pa sm bSt u =>
      wrapBase2 pa sm (corruptB K bSt u))).size ≤ 120 * bits K + 16000 ∧
    (mapComp tlSigDdhKeyInd (gdhWrapDelegNoFgLeg fun pa sm bSt sid =>
      wrapBase2 pa sm (testB K bSt sid))).size ≤ 120 * bits K + 16000 ∧
    (mapComp tlSigDdhKeyInd (gdhWrapDelegNoFgLeg fun pa sm bSt sid =>
      wrapBase2 pa sm (revealB K bSt sid))).size ≤ 120 * bits K + 16000 ∧
    (mapComp tlSigDdhKeyInd (gdhWrapDelegNoFgLeg fun pa sm bSt sk =>
      wrapSim2 pa (registerGdhB sm bSt sk))).size ≤ 120 * bits K + 16000 ∧
    (mapComp tlSigDdhKeyInd (gdhWrapDelegNoFgLeg fun pa sm bSt x =>
      wrapBase2 pa sm (revealSpkB K bSt x))).size ≤ 120 * bits K + 16000 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> {
    refine (mapComp_size_le tlSigDdhKeyInd tlSigDdhKeyInd_sizeLe _).trans ?_
    simp (config := { maxSteps := 1000000 }) only [
      gdhKindInitPrinLeg, gdhKindGenSpkLegH, gdhKindGenOpkLeg, gdhWrapDelegNoFgLeg,
      initPrin1KeyActiveGdhB, genSpk1KeyActiveGdhBH, genSpkGdhActiveBH, genOpkActiveGdhB,
      optNatMatchesE, sigChalQ_dsl, wrapBase2, wrapSim2,
      corruptB, testB, revealB, registerGdhB, revealSpkB, freshE, rs, rCorr,
      peUpd, sbUpd, reSid, reDrReal, reDrRand, reTested, reRevealed, reMk, reUpd,
      seHonestPeer, sePeerIk, sePeerOpk, sePeerPqspk, seSpkHon, seOpkHon, sePqspkHon,
      seEkASk, seFresh, seDrReal, seDrRand, seTested, seRevealed, consB,
      pa2Mk, paU, paV, paUp, paPrinFlag, paPrinIdx, paSpkIdx, paOpkMode, paOpkIdx,
      smBase, smUpd, smMk, smFgL, smRaw, smLog, smPows,
      stPrin, stSpks, stOpks, stSess, stResps, stUsedO, stUsedN, stKyb, stRo, stAdv, stSecb,
      stMk, stUpd, peMk, peIkAPk, peSecIKA0, peSecIKAsign, sbMk, sbSpkSk, buMk, oeMk,
      seMk, seUpd, seSid, sePeerSpk, seHdr, rNone, rInitPrin, rBundle, rPk, rDrKey, rSpkSk,
      natEq, nat2Eq, nat3Eq, sidEq, lenB, u32OfNat, encEC, encKEM, widenEC, widenB, takeKB, eLet2,
      letV, bindV, caseOptV, eLet, eCaseOpt, eCaseSum, eAny, eFind, eMap,
      act_liftGdhComp_size, act_liftGdhComp_litSize, act_gPrim_size, act_gPrim_litSize,
      liftGdhComp, gPrim, liftBase, sBytes32, sRandom64, qX25519Base, qPow8, qKemKeyGen, qSigSign,
      litB, v, Comp.size, Expr.size, compLitSize, exprLitSize, pqOpLitSize,
      bits_0, bits_1, bits_32, _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh.bits_64,
      bits_1568_gdh, List.length_nil, List.length_cons, Nat.add_zero, Nat.zero_add]
    try simp only [_root_.SignalPqxdh.LegacyCosted.pqxdhOps, _root_.SignalPqxdh.LegacyCosted.pqBytesOps,
      _root_.SignalPqxdh.LegacyCosted.pqU32Ops, ReductionDsl.Ops.sum, Sum.elim_inl, Sum.elim_inr]
    omega }
private theorem dispatchKeyIndQ_size_le {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (S : Setup) {Γ : List (Ty pqAtomicSig)} {τ : Ty pqAtomicSig}
    (qE : Expr pqAtomicOps Γ ((pqKeyIndCodec S).Q)) {c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14}
    {n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 : Nat}
    (h1 : c1.size ≤ n1) (h2 : c2.size ≤ n2) (h3 : c3.size ≤ n3) (h4 : c4.size ≤ n4) (h5 : c5.size ≤ n5)
    (h6 : c6.size ≤ n6) (h7 : c7.size ≤ n7) (h8 : c8.size ≤ n8) (h9 : c9.size ≤ n9) (h10 : c10.size ≤ n10)
    (h11 : c11.size ≤ n11) (h12 : c12.size ≤ n12) (h13 : c13.size ≤ n13) (h14 : c14.size ≤ n14) :
    (dispatchKeyIndQ S qE c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 : Comp pqAtomicOps I Γ τ).size ≤
      qE.size + n1 + n2 + n3 + n4 + n5 + n6 + n7 + n8 + n9 + n10 + n11 + n12 + n13 + n14 + 40 := by
  simp only [dispatchKeyIndQ, Comp.size, compRename_size, Expr.size, Expr.v0]; omega


open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (
  findHonestHC isGameSpkHC isGameOpkHC resolveSigPkHC honestPeerHC checkProvHC koskBundleOkPowsHC
  lookupSpkSkHC partnerHC recordRespHC chooseRespRandHC chooseInitRandHC initDh1CandHC
  finishAcceptGdhHC koskSenderOkPowsHC bundleP8C)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH (
  gdhKindInitiateSessLegH gdhKindAcceptOpkSessLegH gdhKindAcceptNoOpkSessLegH
  gdh1KeyKindHandleCH gdh1KeyKindFinishCH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKH (
  extractMode0KCH gdhFinishKH initiateGdhActiveShadowInnerBH acceptOpkGdhCoreShadowBH
  acceptOpkGdh2ShadowBH acceptNoOpkGdhShadowBH)

set_option linter.unusedSimpArgs false in
private theorem gdh1KeyKindFinishCH_size_le (S : Setup) (b : QueryBudget) :
    let f := keyIndKFuelsOfBudget S b
    (gdh1KeyKindFinishCH S b).size ≤ 200 * bits f.kOff + 250 * bits f.kOn + 21000 := by
  intro f
  have hFinSz : (gdhFinishKH S f).size ≤ 20 * bits f.kOff + 25 * bits f.kOn + 2000 := by
    simp (config := { maxSteps := 1000000 }) only [
      gdhFinishKH, extractMode0KCH, logFindC, spkPowsC, findMapStepC,
      initDh1CandHC, respDh1CandC, lookupFromPowsE, respBundleKeyE, slice32,
      smBase, smLog, smPows, paU, paV, paMode,
      stSpks, stSess, stResps, sbSpkSk, sbSpkPk, sePeerSpk, seHdr,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.reSid,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.reHdr, hdIkAPk,
      natEq, nat2Eq, orE, mulRight, optBytesEq,
      letV, bindV, caseOptV, findMV, mapMV, foldMV,
      eLet, eCaseOpt, eCaseSum, eFind, eMap,
      act_gPrim_size, gPrim, liftBase, ddhQ, qPow8, qX25519,
      litB, takeKB, dropB, eqB, v, Comp.size, Expr.size,
      bits_0, bits_1, bits_2, bits_3, bits_32, bits_64, bits_96, bits_128, bits_160, bits_192]
    simp only [_root_.SignalPqxdh.LegacyCosted.pqxdhOps,
      _root_.SignalPqxdh.LegacyCosted.pqBytesOps, _root_.SignalPqxdh.LegacyCosted.pqU32Ops,
      ReductionDsl.Ops.sum, Sum.elim_inl, Sum.elim_inr]
    have h1 : bits (min f.kOn S.N_dh) ≤ bits f.kOn := bits_mono (Nat.min_le_left _ _)
    have h2 : bits (f.kOn.min S.N_dh) ≤ bits f.kOn := bits_mono (Nat.min_le_left _ _)
    have h3 : bits (min f.kOn S.N_sess_tot) ≤ bits f.kOn := bits_mono (Nat.min_le_left _ _)
    have h4 : bits (f.kOn.min S.N_sess_tot) ≤ bits f.kOn := bits_mono (Nat.min_le_left _ _)
    linarith
  have hFinLit : compLitSize (gdhFinishKH S f) ≤ 500 := by
    simp (config := { maxSteps := 1000000 }) only [
      gdhFinishKH, extractMode0KCH, logFindC, spkPowsC, findMapStepC,
      initDh1CandHC, respDh1CandC, lookupFromPowsE, respBundleKeyE, slice32,
      smBase, smLog, smPows, paU, paV, paMode,
      stSpks, stSess, stResps, sbSpkSk, sbSpkPk, sePeerSpk, seHdr,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.reSid,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.reHdr, hdIkAPk,
      natEq, nat2Eq, orE, mulRight, optBytesEq,
      letV, bindV, caseOptV, findMV, mapMV, foldMV,
      eLet, eCaseOpt, eCaseSum, eFind, eMap,
      act_gPrim_litSize, gPrim, liftBase, ddhQ, qPow8, qX25519,
      litB, takeKB, dropB, eqB, v, compLitSize, exprLitSize, pqOpLitSize,
      List.length_nil, List.length_replicate, Nat.add_zero, Nat.zero_add]
    linarith
  have hMap := mapComp_size_le tlSigDdhKeyInd tlSigDdhKeyInd_sizeLe
    (liftGdhComp (gdhFinishKH S f))
  rw [act_liftGdhComp_size, act_liftGdhComp_litSize] at hMap
  have hEq : f = keyIndKFuelsOfBudget S b := rfl
  unfold gdh1KeyKindFinishCH
  simp only [← hEq, runAt2, liftGdhAtomic, gdhLift1Key,
    Comp.size, compRename_size, exprRename_size, Expr.size, Expr.v0, Expr.v1]
  linarith

set_option linter.unusedSimpArgs false in
private theorem gdhInitSessLegH_size_le (S : Setup) (f : KeyIndKFuels) (hasOpk : Bool) :
    (mapComp tlSigDdhKeyInd (gdhKindInitiateSessLegH S f hasOpk)).size ≤
      80 * bits f.kFg + 400 * bits f.kOn + 60000 := by
  cases hasOpk <;> refine (mapComp_size_le tlSigDdhKeyInd tlSigDdhKeyInd_sizeLe _).trans ?_
  all_goals
    simp (config := { maxSteps := 2000000 }) only [
      gdhKindInitiateSessLegH, initiateGdhActiveShadowInnerBH, fgPatchShadowC,
      bundleP8C, koskBundleOkPowsHC, resolveSigPkHC, lookupSpkSkHC, honestPeerHC, checkProvHC,
      isGameSpkHC, isGameOpkHC, findHonestHC, chooseInitRandHC, partnerHC,
      koskBundleOkPowsC, isAdvPowsE, resolveSigPkC, lookupSpkSkC, honestPeerC, checkProvC,
      isGameSpkC, isGameOpkC, findHonestC, chooseInitRandC, partnerC, computePosC,
      computeOptPosInitC, mkSecretPosC, mkPairPosC, entryMatchesC, ddhEqC, ddhEqOptC,
      fePos1, fePos2, fePos3, fePos4, feSs, feDk, feMk, buildSecretsE, rs,
      qK, qJ, qO, qHdr, qKJO, reSid, reRespIk, reSpk, reOpk, rePqspk, reHdr,
      catB, consB, eqU32, paDhFlag, paEphIdx, paOpkMode, paU,
      seHonestPeer, sePeerIk, sePeerOpk, sePeerPqspk, seSpkHon, seOpkHon, sePqspkHon,
      seEkASk, seFresh, seDrReal, seDrRand, seTested, seRevealed, seSid, sePeerSpk, seHdr, seMk, seUpd,
      reDrRand,
      smBase, smFgL, smRaw, smLog, smPows, smMk, smUpd,
      stPrin, stSpks, stOpks, stSess, stResps, stUsedO, stUsedN, stKyb, stRo, stAdv, stSecb, stMk, stUpd,
      peSecIKA0, peIkAPk, peSecIKAsign, peIkSignPk, peCorrupted, sbSpkSk, sbSpkPk, sbPqspkPk,
      buIkB, buSpkId, buSpkB, buSpkSig, buOpkB, buPqspkId, buPqspkB, buPqspkSig,
      oeOpkPk, oeConsumed, hdMk, hdIkAPk, hdEkAPk, hdSpkId, hdOpkId, hdPqspkId, hdKemCt,
      rNone, rHdr, rInitUnfresh, initSidE, isSomeE, optFst, optSnd, natEq, nat2Eq, nat3Eq, sidEq,
      optU32Eq, kyberEq, kyberCheckE, nonZero32, orE, eLet2, encEC, encKEM, u32OfNat, lenB,
      letV, bindV, caseOptV, caseSumV, findMV, anyMV, eLet, eCaseOpt, eCaseSum, eAny, eFind,
      act_liftGdhComp_size, act_liftGdhComp_litSize, act_gPrim_size, act_gPrim_litSize,
      liftGdhComp, gPrim, liftBase, getDBytes, optBytesEq, ddhQ,
      sBytes32, sDrKey96, qX25519, qX25519Base, qIsCanonical, qPow8, qSigVerify, qKemEncaps, qHkdfDerive96,
      litB, takeKB, dropB, widenB, eqB, act_F_X25519_length, v, Comp.size, Expr.size, compLitSize, exprLitSize, pqOpLitSize,
      _root_.SignalPqxdh.TAG_EC_DJB, _root_.SignalPqxdh.TAG_KYBER_1024,
      bits_0, bits_1, bits_2, bits_3, bits_32,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh.bits_64,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh.bits_96,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh.bits_128,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh.bits_160,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh.bits_192,
      bits_1568_gdh, ↓reduceIte, Bool.false_eq_true,
      List.length_nil, List.length_cons, List.length_replicate, Nat.add_zero, Nat.zero_add]
    simp only [_root_.SignalPqxdh.LegacyCosted.pqxdhOps, _root_.SignalPqxdh.LegacyCosted.pqBytesOps,
      _root_.SignalPqxdh.LegacyCosted.pqU32Ops, ReductionDsl.Ops.sum, Sum.elim_inl, Sum.elim_inr]
    have h1 : bits (min f.kOn S.N_dh) ≤ bits f.kOn := bits_mono (Nat.min_le_left _ _)
    have h2 : bits (f.kOn.min S.N_dh) ≤ bits f.kOn := bits_mono (Nat.min_le_left _ _)
    have h3 : bits (min f.kOn S.N_sess_tot) ≤ bits f.kOn := bits_mono (Nat.min_le_left _ _)
    have h4 : bits (f.kOn.min S.N_sess_tot) ≤ bits f.kOn := bits_mono (Nat.min_le_left _ _)
    have := Nat.zero_le (bits f.kFg); have := Nat.zero_le (bits f.kOn); linarith

set_option linter.unusedSimpArgs false in
private theorem gdhAcceptSessLegsH_size_le (S : Setup) (f : KeyIndKFuels) :
    (mapComp tlSigDdhKeyInd (gdhKindAcceptOpkSessLegH S f)).size ≤
      80 * bits f.kFg + 400 * bits f.kOn + 60000 ∧
    (mapComp tlSigDdhKeyInd (gdhKindAcceptNoOpkSessLegH S f)).size ≤
      80 * bits f.kFg + 400 * bits f.kOn + 60000 := by
  refine ⟨?_, ?_⟩
  all_goals
    refine (mapComp_size_le tlSigDdhKeyInd tlSigDdhKeyInd_sizeLe _).trans ?_
    simp (config := { maxSteps := 2000000 }) only [
      gdhKindAcceptOpkSessLegH, gdhKindAcceptNoOpkSessLegH,
      acceptOpkGdh2ShadowBH, acceptOpkGdhCoreShadowBH, acceptNoOpkGdhShadowBH,
      finishAcceptGdhHC, koskSenderOkPowsHC, chooseRespRandHC, recordRespHC, partnerHC,
      bundleP8C, koskBundleOkPowsHC, resolveSigPkHC, lookupSpkSkHC, honestPeerHC, checkProvHC,
      isGameSpkHC, isGameOpkHC, findHonestHC,
      finishAcceptGdhC, fgPatchShadowC, koskSenderOkPowsC,
      isAdvPowsE, isAdvRegC, chooseRespRandC, recordRespC, hkdfOrRoC, acceptKeysC, ephSidMatchesE,
      rAccFresh, rDh, fePos1, fePos2, fePos3, fePos4, feSs, feDk, feMk, buildSecretsE, rs,
      qK, qJ, qO, qHdr, qKJO, reSid, reRespIk, reSpk, reOpk, rePqspk, reHdr,
      reSenderHonest, reDrReal, reDrRand, reTested, reRevealed, reMk, reUpd,
      seHonestPeer, sePeerIk, sePeerOpk, sePeerPqspk, seSpkHon, seOpkHon, sePqspkHon,
      seEkASk, seFresh, seDrReal, seDrRand, seTested, seRevealed, seSid, sePeerSpk, seHdr, seMk, seUpd,
      catB, consB, eqU32, findHonestC, isGameSpkC, isGameOpkC, resolveSigPkC, honestPeerC,
      checkProvC, partnerC, computePosC, mkSecretPosC, mkPairPosC, entryMatchesC, ddhEqC, ddhEqOptC,
      pa2Mk, paU, paV, paUp, paOpkMode, pa2OpkMode,
      smBase, smFgL, smRaw, smLog, smPows, smMk, smUpd,
      stPrin, stSpks, stOpks, stSess, stResps, stUsedO, stUsedN, stKyb, stRo, stAdv, stSecb, stMk, stUpd,
      peSecIKA0, peIkAPk, peIkSignPk, peCorrupted, sbSpkSk, sbSpkPk, sbPqspkSk, sbPqspkPk,
      buIkB, buSpkId, buSpkB, buSpkSig, buOpkB, buPqspkId, buPqspkB, buPqspkSig,
      oeOpkSk, oeOpkPk, oeConsumed, oeUpd, hdIkAPk, hdEkAPk, hdSpkId, hdOpkId, hdPqspkId, hdKemCt,
      rNone, rDrKey, initSidE, isSomeE, optFst, optSnd, natEq, nat2Eq, nat3Eq, sidEq,
      optU32Eq, kyberEq, kyberCheckE, nonZero32, orE, mulRight, optBytesEq, getDBytes,
      encEC, encKEM, u32OfNat, lenB, slice32, takeKB, dropB, eLet2,
      letV, bindV, caseOptV, caseSumV, findMV, anyMV, eLet, eCaseOpt, eCaseSum, eAny, eFind, eMap,
      act_liftGdhComp_size, act_liftGdhComp_litSize, act_gPrim_size, act_gPrim_litSize,
      liftGdhComp, gPrim, liftBase, ddhQ,
      sBytes32, sDrKey96, qX25519, qX25519Base, qIsCanonical, qPow8, qSigVerify, qKemDecaps, qHkdfDerive96,
      litB, widenB, eqB, act_F_X25519_length, v, Comp.size, Expr.size, compLitSize, exprLitSize, pqOpLitSize,
      _root_.SignalPqxdh.TAG_EC_DJB, _root_.SignalPqxdh.TAG_KYBER_1024,
      bits_0, bits_1, bits_2, bits_3, bits_32, bits_64, bits_96, bits_128, bits_160, bits_192,
      ↓reduceIte, Bool.false_eq_true,
      List.length_nil, List.length_cons, List.length_replicate, Nat.add_zero, Nat.zero_add]
    simp only [_root_.SignalPqxdh.LegacyCosted.pqxdhOps, _root_.SignalPqxdh.LegacyCosted.pqBytesOps,
      _root_.SignalPqxdh.LegacyCosted.pqU32Ops, ReductionDsl.Ops.sum, Sum.elim_inl, Sum.elim_inr]
    have h1 : bits (min f.kOn S.N_dh) ≤ bits f.kOn := bits_mono (Nat.min_le_left _ _)
    have h2 : bits (f.kOn.min S.N_dh) ≤ bits f.kOn := bits_mono (Nat.min_le_left _ _)
    have h3 : bits (min f.kOn S.N_sess_tot) ≤ bits f.kOn := bits_mono (Nat.min_le_left _ _)
    have h4 : bits (f.kOn.min S.N_sess_tot) ≤ bits f.kOn := bits_mono (Nat.min_le_left _ _)
    have := Nat.zero_le (bits f.kFg); have := Nat.zero_le (bits f.kOn); linarith

/-- Size bound for the hoisted `GapDh` handle, mirroring the unhoisted `hHdl` step of
`fgKeyInd1KeyGapDhKindAtomicProg_size_le_aux`. -/
private theorem gdh1KeyKindHandleCH_size_le (S : Setup) (b : QueryBudget) :
    let f := keyIndKFuelsOfBudget S b
    (gdh1KeyKindHandleCH S b).size ≤
      8 * bits (avlHeightCap f.kAvl) + 320 * bits f.kFg + 2660 * bits f.kOn + 415000 := by
  intro f
  have hRo := gdhKindRoArm_size_le S f
  obtain ⟨hN1, hN3, hN4, hN2, hN9, hN12, hN13, hN14⟩ := gdhNoFgLegs_size_le f.kOn
  have hS5 := gdhInitSessLegH_size_le S f true; have hS6 := gdhInitSessLegH_size_le S f false
  obtain ⟨hSaO, hSaN⟩ := gdhAcceptSessLegsH_size_le S f
  obtain ⟨hP1, hPP, hPT, hPS, hP5b, hP7b, hPV0⟩ :=
    gdhPayExprs_size_le S (A := .prod (embedTy gdh1KeyActiveStateTy) fgShadowAtomicTy) S.N_send_opk S.N_opk
  obtain ⟨_, _, _, _, hP6b, hP8b, _⟩ :=
    gdhPayExprs_size_le S (A := .prod (embedTy gdh1KeyActiveStateTy) fgShadowAtomicTy) S.N_send_no_opk S.N_no_opk
  have hA1 := (liftSigDdhNoFgArm_size_le S _ _).trans (Nat.add_le_add_right (Nat.add_le_add hN1 hP1) 25)
  have hA2 := (liftSigDdhNoFgArm_size_le S _ _).trans (Nat.add_le_add_right (Nat.add_le_add hN2 hP1) 25)
  have hA3 := (liftSigDdhNoFgArm_size_le S _ _).trans (Nat.add_le_add_right (Nat.add_le_add hN3 hPP) 25)
  have hA4 := (liftSigDdhNoFgArm_size_le S _ _).trans (Nat.add_le_add_right (Nat.add_le_add hN4 hPT) 25)
  have hA5 := (liftSigDdhSessArm_size_le S _ _).trans (Nat.add_le_add_right (Nat.add_le_add hS5 hP5b) 45)
  have hA6 := (liftSigDdhSessArm_size_le S _ _).trans (Nat.add_le_add_right (Nat.add_le_add hS6 hP6b) 45)
  have hA7 := (liftSigDdhSessArm_size_le S _ _).trans (Nat.add_le_add_right (Nat.add_le_add hSaO hP7b) 45)
  have hA8 := (liftSigDdhSessArm_size_le S _ _).trans (Nat.add_le_add_right (Nat.add_le_add hSaN hP8b) 45)
  have hA9 := (liftSigDdhNoFgArm_size_le S _ _).trans (Nat.add_le_add_right (Nat.add_le_add hN9 hPS) 25)
  have hA11 : (Comp.ret (I := pqSigAndDdhIface) (Γ := .unit :: [gdh1KeyActiveKindStateTy, (pqKeyIndCodec S).Q])
      (.pair (atomicRNoneE (S := S)) .v1)).size ≤ 20 := by
    simp only [atomicRNoneE, Comp.size, Expr.size, Expr.v1, pqAtomicOps, atomicPureOps]; omega
  have hA12 := (liftSigDdhNoFgArm_size_le S _ _).trans (Nat.add_le_add_right (Nat.add_le_add hN12 hPS) 25)
  have hA13 := (liftSigDdhNoFgArm_size_le S _ _).trans (Nat.add_le_add_right (Nat.add_le_add hN13 hPV0) 25)
  have hA14 := (liftSigDdhNoFgArm_size_le S _ _).trans (Nat.add_le_add_right (Nat.add_le_add hN14 hPP) 25)
  unfold gdh1KeyKindHandleCH; dsimp only
  refine (dispatchKeyIndQ_size_le S .v1 hA1 hA2 hA3 hA4 hA5 hA6 hA7 hA8 hA9 hRo hA11 hA12 hA13 hA14).trans ?_
  have hv1 : (.v1 : Expr pqAtomicOps [gdh1KeyActiveKindStateTy, (pqKeyIndCodec S).Q] _).size = 1 := rfl
  rw [hv1]; omega

end Gdh

open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH (
  fgKeyInd1KeyGapDhKindAtomicProgH)

/-- Static size bound for the hoisted `fgKeyInd1KeyGapDhKindAtomicProgH`, the same envelope as the
unhoisted `fgKeyInd1KeyGapDhKindAtomicProg_size_le`. -/
theorem fgKeyInd1KeyGapDhKindAtomicProgH_size_le (S : Setup) (b : QueryBudget) :
    (fgKeyInd1KeyGapDhKindAtomicProgH S b).size ≤
      reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) := by
  let f := keyIndKFuelsOfBudget S b
  have hInit := Gdh.gdh1KeyKindInitC_size_le S b
  have hFin : (Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH.gdh1KeyKindFinishCH
      S b).size ≤ 200 * bits f.kOff + 250 * bits f.kOn + 21000 := Gdh.gdh1KeyKindFinishCH_size_le S b
  have hHdl : (Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH.gdh1KeyKindHandleCH
      S b).size ≤ 8 * bits (avlHeightCap f.kAvl) + 320 * bits f.kFg + 2660 * bits f.kOn + 415000 :=
    Gdh.gdh1KeyKindHandleCH_size_le S b
  have hCostGe : 6 * b.q_total + 4 ≤ stepCostBudget S b := by
    have h1 : 6 * b.q_total + 4 ≤ 2 ^ 16 * (b.q_total + 1) * (b.q_total + 1) :=
      Nat.le.intro (k := 65536 * b.q_total ^ 2 + 131066 * b.q_total + 65532) (by ring)
    refine le_trans ?_ (_root_.SignalPqxdh.Security.le_stepCostBudget_of_lead_le
      _root_.SignalPqxdh.Security.two_pow_16_le_stepCostLead S b)
    exact h1.trans (Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _ |>.trans
      (Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _))))
  have hbSent : bits (keyIndSentinel S b) ≤ bits (stepCostBudget S b) :=
    bits_mono ((keyIndSentinel_le S b).trans ((by omega : _ ≤ 6 * b.q_total + 4).trans hCostGe))
  have hbSig : bits (activeSigBudget S b) ≤ bits (stepCostBudget S b) := bits_mono ((Nat.min_le_left _ _).trans
    ((by have := Nat.min_le_right b.q_on b.q_total; omega : _ ≤ 6 * b.q_total + 4).trans hCostGe))
  have hbOn := bits_mono ((show f.kOn ≤ b.q_total from Nat.min_le_right _ _).trans ((by omega : _ ≤ 6 * b.q_total + 4).trans hCostGe))
  have hbOff := bits_mono ((show f.kOff ≤ b.q_total from Nat.min_le_right _ _).trans ((by omega : _ ≤ 6 * b.q_total + 4).trans hCostGe))
  have hbFg := bits_mono ((show f.kFg ≤ b.q_total from Nat.min_le_left _ _).trans ((by omega : _ ≤ 6 * b.q_total + 4).trans hCostGe))
  have hbAvl : bits (avlHeightCap f.kAvl) ≤ bits (stepCostBudget S b) := by
    have hkAvl : f.kAvl ≤ 3 * b.q_total + 1 := by
      dsimp only [f, keyIndKFuelsOfBudget]
      have := Nat.min_le_right b.q_ro b.q_total; have := Nat.min_le_right b.q_on b.q_total; omega
    have hCap : avlHeightCap f.kAvl ≤ 6 * b.q_total + 4 := by
      unfold avlHeightCap bits; have := Nat.log_le_self 2 f.kAvl; omega
    exact bits_mono (hCap.trans hCostGe)
  have hBud : 450000 ≤ reductionSizeBudget := by decide
  dsimp only [CostedReduction.size, fgKeyInd1KeyGapDhKindAtomicProgH]
  generalize bits (stepCostBudget S b) = bSB at hbSent hbSig hbOn hbOff hbFg hbAvl ⊢
  linarith only [hInit, hHdl, hFin, hbSent, hbSig, hbOn, hbOff, hbFg, hbAvl, hBud, Nat.zero_le bSB]

end GdhSize

end

end Computational.Proofs.WordRAM.Form1.KeyIndKindHSize
