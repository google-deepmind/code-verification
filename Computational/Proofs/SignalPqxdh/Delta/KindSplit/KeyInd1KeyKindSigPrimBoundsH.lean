/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Computational.Proofs.SignalPqxdh.AtomicLift
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDhSessionSplit -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDhProofs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeySigWire
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndGapDhProofsBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndHoistBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndSigKemBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableCost
import Computational.Proofs.SignalPqxdh.Security.ReductionsKeyInd1KeySigKem
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeySigBounds
public import Computational.Specifications.Pqxdh.Bound
import Computational.Proofs.LegacySpec.Pqxdh.Security.Headline

/-!
# Primitive-Query Bounds for the Hoisted `sig` KeyInd Program (E8 lane A1)

For `sigKeyInd1KeyKindAtomicProgH`:

* `sig1KeyKindHandleCH_primQueries_le`: syntactic per-step primitive-query bound
  `160 + 76 * N_dh + 16 * N_sess_tot` (as for the unhoisted program);
* `sigKeyInd1KeyKindAtomicProgH_q_prim`: the syntactic `primQueryBudget` total;
* `sigKeyInd1KeyKindAtomicProgH_primBounded_gdhPrimQueryBudget`: the structural (semantic) cap
  `IsQueryBoundP (H.eval …) isPrimQuery (gdhPrimQueryBudget S b)` for a `b`-bounded adversary,
  via `CostedReduction.queryBound_eval₂` with heavy class `isSessionQ`. Non-session queries cost
  at most 32 primitive queries: on them, the handler evaluates like `sig1KeyKindHandleNSCH`,
  which replaces the four session arms by a no-op (`dispatchKeyIndQ_eval_NS`).

The generic helpers `dispatchKeyIndQ_eval_NS`, `compRename_queries'` and
`dispatchKeyIndQ_queries_le'` are public for reuse by the `gdh` analogue.
-/

namespace Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigPrimBoundsH

public section

set_option autoImplicit false

open OracleSpec OracleComp
open _root_.ReductionDsl (Expr Comp Var Ty Env Iface CostedReduction
  pqAtomicSig pqAtomicOps pqAtomicSamplers pqSigAndDdhIface pqKeyIndCodec
  B PB isGameQuery onGame)
open _root_.SignalPqxdh (Setup QueryBudget keyIndSpec KeyIndQuery BoundedAdv KeyIndAdversary
  isPrimQuery PrimBaseSpec sigAndDdhSpec)
open _root_.SignalPqxdh.Security (primQueryBudget gdhPrimQueryBudget
  chalIfacePrimQueryWeight samplerZeroQueryWeight)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps sigAndDdhOracle)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (
  Ext PT v letV bindV caseOptV caseSumV findMV anyMV
  keyIndRespTy initQTy accQTy s1Prim
  sig1KeyTargetGenSpkB liftGdhToSigDdh keyIndStateTy simTy params2Ty
  wrapBase2 wrapSim2 genSpkGdh2B genOpkGdh2B
  corruptB testB revealB registerGdhB revealSpkB
  sBytes32 sRandom64 sDrKey96
  qX25519 qX25519Base qPow8 qIsCanonical qSigPkGen qSigSign qSigVerify
  qKemKeyGen qKemEncaps qKemDecaps
  fgPosTy fgPatchEntryTy
  s1Prim_primUB qSigDdhSign_primUB liftGdhToSigDdh_primUB
  bundleP8C koskSenderOkPowsHC finishAcceptGdhHC)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh (
  letV_queriesUB bindV_queriesUB caseOptV_queriesUB caseSumV_queriesUB findMV_queriesUB
  wPrimGdh wPrimBase wsZero wsZeroBase
  gPrim_queriesUB_wPrimGdh
  koskBundleOkPowsHC_primUB resolveSigPkHC_primUB lookupSpkSkHC_primUB honestPeerHC_primUB
  checkProvHC_primUB findHonestHC_primUB chooseInitRandHC_primUB chooseRespRandHC_primUB
  bundleP8C_primUB
  computePosC_primUB computeOptPosInitC_primUB mkSecretPosC_primUB entryMatchesC_primUB
  sBytes32_queriesUB sRandom64_queriesUB sDrKey96_queriesUB
  qX25519_queriesUB qX25519Base_queriesUB qIsCanonical_queriesUB qPow8_queriesUB
  qSigPkGen_queriesUB qSigSign_queriesUB qSigVerify_queriesUB
  qKemKeyGen_queriesUB qKemEncaps_queriesUB qKemDecaps_queriesUB)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (
  liftGdhComp liftGdhComp_queries_prim isSessionQ keyIndAdv_gameBound keyIndAdv_sessionBound_on
  split_prim_eq_gdhPrimQueryBudget)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (
  sig1KeyActiveStTy sig1KeyActiveInitPrinB)
open Computational.Proofs.SignalPqxdh.AtomicLift (
  TagLift mapExpr mapComp tlSigDdhKeyInd embedTy embedCtx
  compRename exprRename
  mapComp_queries_le samplerZeroQueryWeight_eq tlSigDdhKeyInd_primW)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (
  sig1KeyKindInitC sig1KeyKindFinishC sig1KeyKindBaseInit sigKindRoArm
  sigKindInitPrinLeg sigKindGenSpkLeg sigWrapGdh2NoFgLeg
  liftSigDdhNoFgArm liftSigDdhSessArm sig1KeyActiveKindStTy)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH (
  sigKeyInd1KeyKindAtomicProgH sig1KeyKindHandleCH
  sig1KeyTargetGenSpkBH genSpkGdh2BH sigKindGenSpkLegH
  sigKindInitiateSessLegH sigKindAcceptOpkSessLegH sigKindAcceptNoOpkSessLegH
  extract1KeyActiveHC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (
  dispatchKeyIndQ atomicRNoneE runAt2 runAt3 runAt4 finPairToNatE finTripleToNatE
  initPayToNatE accPayToNatE)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK (
  KeyIndKFuels keyIndKFuelsOfBudget gdhLift1Key liftGdhAtomic seqFgEntryTy
  fgSessScanPackC fgPatchShadowC sessScanMinPredC
  roParsedPrePos160C roParsedPrePos192C roRawFallbackShadowAtomicC
  roParsedPostPosShadowAtomicC roParsedShadowAtomicC sampleDrKey96LiftC runAt1)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKH (
  initiateGdh2ShadowBH acceptOpkGdhCoreShadowBH acceptOpkGdh2ShadowBH acceptNoOpkGdhShadowBH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableCost (
  avlSearchB192C_queries avlInsertAtPathC_queries)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (aop)

/-! ## Generic dispatch helpers -/

theorem compRename_queries' {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (wQ : I.Tag → Nat) (wS : I.smp.Samp → Nat) :
    ∀ {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (ρ : ∀ {a}, Var Γ a → Var Δ a) (c : Comp pqAtomicOps I Γ t),
      (compRename ρ c).queries wQ wS = c.queries wQ wS
  | _, _, _, _, .ret _ => rfl
  | _, _, _, _, .sample _ _ => rfl
  | _, _, _, _, .query _ _ => rfl
  | _, _, _, ρ, .bind c k => by
    simp only [compRename, Comp.queries, compRename_queries' wQ wS ρ c,
      compRename_queries' wQ wS _ k]
  | _, _, _, ρ, .ite _ c d => by
    simp only [compRename, Comp.queries, compRename_queries' wQ wS ρ c,
      compRename_queries' wQ wS ρ d]
  | _, _, _, ρ, .caseOpt _ c d => by
    simp only [compRename, Comp.queries, compRename_queries' wQ wS ρ c,
      compRename_queries' wQ wS _ d]
  | _, _, _, ρ, .caseSum _ c d => by
    simp only [compRename, Comp.queries, compRename_queries' wQ wS _ c,
      compRename_queries' wQ wS _ d]
  | _, _, _, ρ, .iter _ _ body => by
    simp only [compRename, Comp.queries, compRename_queries' wQ wS _ body]
  | _, _, _, ρ, .findM _ _ body => by
    simp only [compRename, Comp.queries, compRename_queries' wQ wS _ body]
  | _, _, _, ρ, .anyM _ _ body => by
    simp only [compRename, Comp.queries, compRename_queries' wQ wS _ body]
  | _, _, _, ρ, .mapM _ _ body => by
    simp only [compRename, Comp.queries, compRename_queries' wQ wS _ body]
  | _, _, _, ρ, .consumeFirstM _ _ body _ => by
    simp only [compRename, Comp.queries, compRename_queries' wQ wS _ body]
  | _, _, _, ρ, .foldM _ _ _ body => by
    simp only [compRename, Comp.queries, compRename_queries' wQ wS _ body]

theorem dispatchKeyIndQ_queries_le' {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} (S : Setup) {Γ : List (Ty pqAtomicSig)} {τ : Ty pqAtomicSig}
    (qE : Expr pqAtomicOps Γ ((pqKeyIndCodec S).Q))
    (wQ : I.Tag → Nat) (wS : I.smp.Samp → Nat) (M : Nat)
    (c1 c2 : Comp pqAtomicOps I (.base (.fin S.N_id) :: Γ) τ)
    (c3 : Comp pqAtomicOps I (.prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)) :: Γ) τ)
    (c4 : Comp pqAtomicOps I
      (.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv)) (.base (.fin S.N_opk))) :: Γ) τ)
    (c5 : Comp pqAtomicOps I
      (.prod (.base (.fin S.N_id))
        (.prod (.base (.fin S.N_send_opk)) _root_.ReductionDsl.bundleT) :: Γ) τ)
    (c6 : Comp pqAtomicOps I
      (.prod (.base (.fin S.N_id))
        (.prod (.base (.fin S.N_send_no_opk)) _root_.ReductionDsl.bundleT) :: Γ) τ)
    (c7 : Comp pqAtomicOps I
      (.prod (.base (.fin S.N_id))
        (.prod (.base (.fin S.N_recv))
          (.prod (.base (.fin S.N_opk)) _root_.ReductionDsl.hdrT)) :: Γ) τ)
    (c8 : Comp pqAtomicOps I
      (.prod (.base (.fin S.N_id))
        (.prod (.base (.fin S.N_recv))
          (.prod (.base (.fin S.N_no_opk)) _root_.ReductionDsl.hdrT)) :: Γ) τ)
    (c9 : Comp pqAtomicOps I (_root_.ReductionDsl.sidT S :: Γ) τ)
    (c10 : Comp pqAtomicOps I (PB 192 :: Γ) τ)
    (c11 : Comp pqAtomicOps I (.unit :: Γ) τ)
    (c12 : Comp pqAtomicOps I (_root_.ReductionDsl.sidT S :: Γ) τ)
    (c13 : Comp pqAtomicOps I (PB 32 :: Γ) τ)
    (c14 : Comp pqAtomicOps I (.prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)) :: Γ) τ)
    (h1 : c1.queries wQ wS ≤ M) (h2 : c2.queries wQ wS ≤ M)
    (h3 : c3.queries wQ wS ≤ M) (h4 : c4.queries wQ wS ≤ M)
    (h5 : c5.queries wQ wS ≤ M) (h6 : c6.queries wQ wS ≤ M)
    (h7 : c7.queries wQ wS ≤ M) (h8 : c8.queries wQ wS ≤ M)
    (h9 : c9.queries wQ wS ≤ M) (h10 : c10.queries wQ wS ≤ M)
    (h11 : c11.queries wQ wS ≤ M) (h12 : c12.queries wQ wS ≤ M)
    (h13 : c13.queries wQ wS ≤ M) (h14 : c14.queries wQ wS ≤ M) :
    (dispatchKeyIndQ S qE c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14).queries wQ wS ≤ M := by
  simp only [dispatchKeyIndQ, Comp.queries, compRename_queries']
  omega

/-- On a non-session query, `dispatchKeyIndQ` evaluates independently of its four session arms. -/
theorem dispatchKeyIndQ_eval_NS {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} (S : Setup) {Γ : List (Ty pqAtomicSig)} {τ : Ty pqAtomicSig}
    (qE : Expr pqAtomicOps Γ ((pqKeyIndCodec S).Q))
    (c1 c2 : Comp pqAtomicOps I (.base (.fin S.N_id) :: Γ) τ)
    (c3 : Comp pqAtomicOps I (.prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)) :: Γ) τ)
    (c4 : Comp pqAtomicOps I
      (.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv)) (.base (.fin S.N_opk))) :: Γ) τ)
    (c5 d5 : Comp pqAtomicOps I
      (.prod (.base (.fin S.N_id))
        (.prod (.base (.fin S.N_send_opk)) _root_.ReductionDsl.bundleT) :: Γ) τ)
    (c6 d6 : Comp pqAtomicOps I
      (.prod (.base (.fin S.N_id))
        (.prod (.base (.fin S.N_send_no_opk)) _root_.ReductionDsl.bundleT) :: Γ) τ)
    (c7 d7 : Comp pqAtomicOps I
      (.prod (.base (.fin S.N_id))
        (.prod (.base (.fin S.N_recv))
          (.prod (.base (.fin S.N_opk)) _root_.ReductionDsl.hdrT)) :: Γ) τ)
    (c8 d8 : Comp pqAtomicOps I
      (.prod (.base (.fin S.N_id))
        (.prod (.base (.fin S.N_recv))
          (.prod (.base (.fin S.N_no_opk)) _root_.ReductionDsl.hdrT)) :: Γ) τ)
    (c9 : Comp pqAtomicOps I (_root_.ReductionDsl.sidT S :: Γ) τ)
    (c10 : Comp pqAtomicOps I (PB 192 :: Γ) τ)
    (c11 : Comp pqAtomicOps I (.unit :: Γ) τ)
    (c12 : Comp pqAtomicOps I (_root_.ReductionDsl.sidT S :: Γ) τ)
    (c13 : Comp pqAtomicOps I (PB 32 :: Γ) τ)
    (c14 : Comp pqAtomicOps I (.prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)) :: Γ) τ)
    (ρ : Env Γ) (t : KeyIndQuery S) (hq : qE.eval ρ = (pqKeyIndCodec S).qenc t)
    (hns : isSessionQ t = false) :
    (dispatchKeyIndQ S qE c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14).eval ρ =
      (dispatchKeyIndQ S qE c1 c2 c3 c4 d5 d6 d7 d8 c9 c10 c11 c12 c13 c14).eval ρ := by
  cases t <;> simp only [isSessionQ, Bool.true_eq_false] at hns <;>
    simp only [dispatchKeyIndQ, Comp.eval, hq] <;> rfl

/-! ## Per-arm primitive bounds (copied from `KeyInd1KeyKindSigBounds`, where they are private) -/

private abbrev lcPrimW :=
  _root_.SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight (C := sigAndDdhOracle)
private abbrev lcZeroWS := _root_.SignalPqxdh.LegacyCosted.samplerZeroQueryWeight

private theorem liftSigDdhNoFgArm_queries_le (S : Setup) {stTy qPayTy : PT}
    {PayAtomic : Ty pqAtomicSig}
    (payE : Expr pqAtomicOps
      (PayAtomic :: [.prod (embedTy stTy)
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.fgShadowAtomicTy,
        (pqKeyIndCodec S).Q]) (embedTy qPayTy))
    (arm : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
      [stTy, qPayTy] (.prod keyIndRespTy stTy))
    (w : _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface.Tag → Nat)
    (w' : pqSigAndDdhIface.Tag → Nat)
    (hw : ∀ {Γ} (g : _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface.Tag)
      (e : Expr pqAtomicOps Γ (embedTy (_root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface.dom g))),
      (tlSigDdhKeyInd.mapQuery g e).queries w' (fun _ => 0) ≤ w g) :
    (liftSigDdhNoFgArm S payE arm).queries w' samplerZeroQueryWeight ≤
      arm.queries w lcZeroWS := by
  unfold liftSigDdhNoFgArm runAt2
  simp only [Comp.queries, compRename_queries', Nat.zero_add, Nat.add_zero,
    samplerZeroQueryWeight_eq]
  exact mapComp_queries_le tlSigDdhKeyInd w lcZeroWS w' hw arm

private theorem liftSigDdhSessArm_queries_le (S : Setup) {stTy qPayTy : PT}
    {PayAtomic : Ty pqAtomicSig}
    (payE : Expr pqAtomicOps
      (PayAtomic :: [.prod (embedTy stTy)
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.fgShadowAtomicTy,
        (pqKeyIndCodec S).Q]) (embedTy qPayTy))
    (arm : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
      [.prod stTy Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.fgSessCtrTy, qPayTy]
      (.prod keyIndRespTy (.prod stTy
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.fgSessCtrTy)))
    (w : _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface.Tag → Nat)
    (w' : pqSigAndDdhIface.Tag → Nat)
    (hw : ∀ {Γ} (g : _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface.Tag)
      (e : Expr pqAtomicOps Γ (embedTy (_root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface.dom g))),
      (tlSigDdhKeyInd.mapQuery g e).queries w' (fun _ => 0) ≤ w g) :
    (liftSigDdhSessArm S payE arm).queries w' samplerZeroQueryWeight ≤
      arm.queries w lcZeroWS := by
  unfold liftSigDdhSessArm runAt2
  simp only [Comp.queries, compRename_queries', Nat.zero_add, Nat.add_zero,
    samplerZeroQueryWeight_eq]
  exact mapComp_queries_le tlSigDdhKeyInd w lcZeroWS w' hw arm

section
set_option allowUnsafeReducibility true
attribute [local implicit_reducible] sigAndDdhOracle
  _root_.SignalPqxdh.LegacyCosted.gapDhDdhOracle
  _root_.SignalPqxdh.LegacyCosted.pqChalIface
  _root_.SignalPqxdh.LegacyCosted.pqPrimIface
  _root_.SignalPqxdh.LegacyCosted.pqGapDhIface
  _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
  _root_.SignalPqxdh.LegacyCosted.pqSamplers

@[local simp] private theorem loc_wrapBase2_primUB
    {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (pa : Var Γ₁ params2Ty) (sm : Var Γ₂ simTy)
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Δ
      (.prod keyIndRespTy keyIndStateTy)) :
    (wrapBase2 pa sm c).queriesUB wPrimGdh wsZero =
      c.queriesUB wPrimBase wsZeroBase := by
  simp [wrapBase2, bindV_queriesUB, gPrim_queriesUB_wPrimGdh, Comp.queriesUB]

@[local simp] private theorem loc_wrapSim2_primUB {Γ₁ Δ : List PT} [Ext Γ₁ Δ]
    (pa : Var Γ₁ params2Ty)
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqGapDhIface Δ (.prod keyIndRespTy simTy)) :
    (wrapSim2 pa c).queriesUB wPrimGdh wsZero = c.queriesUB wPrimGdh wsZero := by
  simp [wrapSim2, bindV_queriesUB, Comp.queriesUB]

@[local simp] private theorem fgPatchShadowC_primUB (kFg : Nat)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (pos1 : Var Γ₁ fgPosTy) (pos2 : Var Γ₂ fgPosTy) (pos3 : Var Γ₃ fgPosTy)
    (pos4? : Var Γ₄ (.opt fgPosTy)) (ss : Var Γ₅ (_root_.SignalPqxdh.LegacyCosted.B 32))
    (fgL : Expr pqxdhOps Δ (.list fgPatchEntryTy))
    (fgSess : Expr pqxdhOps Δ (.list seqFgEntryTy))
    (ctr : Expr pqxdhOps Δ .nat) :
    (fgPatchShadowC kFg pos1 pos2 pos3 pos4? ss fgL fgSess ctr).queriesUB wPrimGdh wsZero = 0 := by
  simp [fgPatchShadowC, letV_queriesUB, bindV_queriesUB, findMV_queriesUB, caseOptV_queriesUB,
    entryMatchesC_primUB, gPrim_queriesUB_wPrimGdh, sDrKey96_queriesUB, Comp.queriesUB]

private theorem sigKindRoArm_primQueries_le (S : Setup) (f : KeyIndKFuels) :
    (sigKindRoArm S f).queries chalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 4 := by
  have hPre160 : (liftGdhAtomic gdhLift1Key
      (roParsedPrePos160C (Γ := [_root_.SignalPqxdh.LegacyCosted.B 192])
        (Δ := [_root_.SignalPqxdh.LegacyCosted.B 192]) .zero)).queries
      chalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 3 := by
    unfold liftGdhAtomic; rw [samplerZeroQueryWeight_eq]
    refine Nat.le_trans (mapComp_queries_le tlSigDdhKeyInd lcPrimW lcZeroWS
      chalIfacePrimQueryWeight tlSigDdhKeyInd_primW _) ?_
    refine (liftGdhComp_queries_prim _).le.trans ?_
    refine Nat.le_trans (Comp.queries_le_queriesUB wPrimGdh wsZero _) ?_
    simp [roParsedPrePos160C, bindV_queriesUB, letV_queriesUB, mkSecretPosC_primUB, Comp.queriesUB]
  have hPre192 : (liftGdhAtomic gdhLift1Key
      (roParsedPrePos192C (Γ := [_root_.SignalPqxdh.LegacyCosted.B 192])
        (Δ := [_root_.SignalPqxdh.LegacyCosted.B 192]) .zero)).queries
      chalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 4 := by
    unfold liftGdhAtomic; rw [samplerZeroQueryWeight_eq]
    refine Nat.le_trans (mapComp_queries_le tlSigDdhKeyInd lcPrimW lcZeroWS
      chalIfacePrimQueryWeight tlSigDdhKeyInd_primW _) ?_
    refine (liftGdhComp_queries_prim _).le.trans ?_
    refine Nat.le_trans (Comp.queries_le_queriesUB wPrimGdh wsZero _) ?_
    simp [roParsedPrePos192C, bindV_queriesUB, letV_queriesUB, mkSecretPosC_primUB, Comp.queriesUB]
  have hScan : (liftGdhAtomic gdhLift1Key (fgSessScanPackC f.kOn)).queries
      chalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 0 := by
    unfold liftGdhAtomic; rw [samplerZeroQueryWeight_eq]
    refine Nat.le_trans (mapComp_queries_le tlSigDdhKeyInd lcPrimW lcZeroWS
      chalIfacePrimQueryWeight tlSigDdhKeyInd_primW _) ?_
    refine (liftGdhComp_queries_prim _).le.trans ?_
    refine Nat.le_trans (Comp.queries_le_queriesUB wPrimGdh wsZero _) ?_
    simp [fgSessScanPackC,
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.fgSessScanC,
      sessScanMinPredC, letV_queriesUB, findMV_queriesUB, entryMatchesC_primUB, Comp.queriesUB]
  have hSmp : (liftGdhAtomic gdhLift1Key (Γ := [])
      (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.gPrim sDrKey96)).queries
      chalIfacePrimQueryWeight samplerZeroQueryWeight = 0 := rfl
  unfold sigKindRoArm roParsedShadowAtomicC roRawFallbackShadowAtomicC roParsedPostPosShadowAtomicC
    sampleDrKey96LiftC
  simp only [runAt1, runAt2, runAt3, runAt4, Comp.queries, compRename_queries',
    avlSearchB192C_queries, avlInsertAtPathC_queries, hSmp]
  omega

private theorem liftSigDdhNoFgArm_primUB_le (S : Setup) {stTy qPayTy : PT}
    {PayAtomic : Ty pqAtomicSig}
    (payE : Expr pqAtomicOps
      (PayAtomic :: [.prod (embedTy stTy)
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.fgShadowAtomicTy,
        (pqKeyIndCodec S).Q]) (embedTy qPayTy))
    (arm : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
      [stTy, qPayTy] (.prod keyIndRespTy stTy)) :
    (liftSigDdhNoFgArm S payE arm).queries chalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      arm.queriesUB lcPrimW lcZeroWS :=
  Nat.le_trans (liftSigDdhNoFgArm_queries_le S payE arm lcPrimW chalIfacePrimQueryWeight tlSigDdhKeyInd_primW)
    (Comp.queries_le_queriesUB lcPrimW lcZeroWS arm)

private theorem liftSigDdhSessArm_primUB_le (S : Setup) {stTy qPayTy : PT}
    {PayAtomic : Ty pqAtomicSig}
    (payE : Expr pqAtomicOps
      (PayAtomic :: [.prod (embedTy stTy)
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.fgShadowAtomicTy,
        (pqKeyIndCodec S).Q]) (embedTy qPayTy))
    (arm : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
      [.prod stTy Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.fgSessCtrTy, qPayTy]
      (.prod keyIndRespTy (.prod stTy
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.fgSessCtrTy))) :
    (liftSigDdhSessArm S payE arm).queries chalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      arm.queriesUB lcPrimW lcZeroWS :=
  Nat.le_trans (liftSigDdhSessArm_queries_le S payE arm lcPrimW chalIfacePrimQueryWeight tlSigDdhKeyInd_primW)
    (Comp.queries_le_queriesUB lcPrimW lcZeroWS arm)

@[local simp] private theorem koskSenderOkPowsHC_primUB' (S : Setup) (K : Nat)
    {Γ Γ₁ Δ : List PT} [Ext Γ Δ] [Ext Γ₁ Δ]
    (st : Var Γ keyIndStateTy)
    (pows : Expr pqxdhOps Δ (.list (.prod (_root_.SignalPqxdh.LegacyCosted.B 32)
      (_root_.SignalPqxdh.LegacyCosted.B 32))))
    (ikP8 : Var Γ₁ (_root_.SignalPqxdh.LegacyCosted.B 32)) :
    (koskSenderOkPowsHC S K st pows ikP8).queriesUB wPrimBase wsZeroBase = min K S.N_dh := by
  simp [koskSenderOkPowsHC, letV_queriesUB, bindV_queriesUB, findHonestHC_primUB, Comp.queriesUB]

/-! ## Non-session arms (shared with `sig1KeyKindHandleC`) -/

/-- Non-session arms of the hoisted `sig` handler: at most 32 primitive queries each. -/
private theorem sigNoFgArms_le32 (S : Setup) (b : QueryBudget) :
    let f := keyIndKFuelsOfBudget S b
    (liftSigDdhNoFgArm S (aop (.finVal S.N_id) .v0) (sigKindInitPrinLeg f.kOn)).queries
        chalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 32 ∧
    (liftSigDdhNoFgArm S (aop (.finVal S.N_id) .v0)
      (sigWrapGdh2NoFgLeg fun pa sm bSt u => wrapBase2 pa sm (corruptB f.kOn bSt u))).queries
        chalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 32 ∧
    (liftSigDdhNoFgArm S (finPairToNatE S.N_id S.N_recv .v0) (sigKindGenSpkLegH f.kOn)).queries
        chalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 32 ∧
    (liftSigDdhNoFgArm S (finTripleToNatE S.N_id S.N_recv S.N_opk .v0)
      (sigWrapGdh2NoFgLeg fun pa sm bSt x => wrapSim2 pa (genOpkGdh2B f.kOn pa sm bSt x))).queries
        chalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 32 ∧
    (liftSigDdhNoFgArm S (Computational.Proofs.SignalPqxdh.AtomicLift.finSidToNatExpr S .v0)
      (sigWrapGdh2NoFgLeg fun pa sm bSt sid => wrapBase2 pa sm (testB f.kOn bSt sid))).queries
        chalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 32 ∧
    (sigKindRoArm S f).queries chalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 32 ∧
    (liftSigDdhNoFgArm S (Computational.Proofs.SignalPqxdh.AtomicLift.finSidToNatExpr S .v0)
      (sigWrapGdh2NoFgLeg fun pa sm bSt sid => wrapBase2 pa sm (revealB f.kOn bSt sid))).queries
        chalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 32 ∧
    (liftSigDdhNoFgArm S .v0
      (sigWrapGdh2NoFgLeg fun pa sm bSt sk => wrapSim2 pa (registerGdhB sm bSt sk))).queries
        chalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 32 ∧
    (liftSigDdhNoFgArm S (finPairToNatE S.N_id S.N_recv .v0)
      (sigWrapGdh2NoFgLeg fun pa sm bSt x => wrapBase2 pa sm (revealSpkB f.kOn bSt x))).queries
        chalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 32 := by
  intro f
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine Nat.le_trans (liftSigDdhNoFgArm_primUB_le S _ _) ?_
    simp only [sigKindInitPrinLeg, sig1KeyActiveInitPrinB, letV_queriesUB, bindV_queriesUB,
      s1Prim_primUB, sBytes32_queriesUB, qX25519Base_queriesUB, Comp.queriesUB]; omega
  · refine Nat.le_trans (liftSigDdhNoFgArm_primUB_le S _ _) ?_
    simp only [sigWrapGdh2NoFgLeg, corruptB, loc_wrapBase2_primUB, letV_queriesUB,
      bindV_queriesUB, caseOptV_queriesUB, liftGdhToSigDdh_primUB, Comp.queriesUB]; omega
  · refine Nat.le_trans (liftSigDdhNoFgArm_primUB_le S _ _) ?_
    simp only [sigKindGenSpkLegH, sig1KeyTargetGenSpkBH, genSpkGdh2BH, loc_wrapSim2_primUB,
      letV_queriesUB, bindV_queriesUB, caseOptV_queriesUB, s1Prim_primUB,
      liftGdhToSigDdh_primUB, gPrim_queriesUB_wPrimGdh, qSigDdhSign_primUB,
      sBytes32_queriesUB, sRandom64_queriesUB, qX25519Base_queriesUB, qSigSign_queriesUB,
      qKemKeyGen_queriesUB, Comp.queriesUB]; omega
  · refine Nat.le_trans (liftSigDdhNoFgArm_primUB_le S _ _) ?_
    simp only [sigWrapGdh2NoFgLeg, genOpkGdh2B, loc_wrapSim2_primUB, letV_queriesUB,
      bindV_queriesUB, liftGdhToSigDdh_primUB, gPrim_queriesUB_wPrimGdh,
      sBytes32_queriesUB, qX25519Base_queriesUB, Comp.queriesUB]; omega
  · refine Nat.le_trans (liftSigDdhNoFgArm_primUB_le S _ _) ?_
    simp only [sigWrapGdh2NoFgLeg, testB, loc_wrapBase2_primUB, letV_queriesUB,
      bindV_queriesUB, caseOptV_queriesUB, liftGdhToSigDdh_primUB, Comp.queriesUB]; omega
  · exact Nat.le_trans (sigKindRoArm_primQueries_le S f) (by omega)
  · refine Nat.le_trans (liftSigDdhNoFgArm_primUB_le S _ _) ?_
    simp only [sigWrapGdh2NoFgLeg, revealB, loc_wrapBase2_primUB, letV_queriesUB,
      bindV_queriesUB, caseOptV_queriesUB, liftGdhToSigDdh_primUB, Comp.queriesUB]; omega
  · refine Nat.le_trans (liftSigDdhNoFgArm_primUB_le S _ _) ?_
    simp only [sigWrapGdh2NoFgLeg, registerGdhB, loc_wrapSim2_primUB, letV_queriesUB,
      bindV_queriesUB, liftGdhToSigDdh_primUB, gPrim_queriesUB_wPrimGdh,
      qX25519Base_queriesUB, qPow8_queriesUB, Comp.queriesUB]; omega
  · refine Nat.le_trans (liftSigDdhNoFgArm_primUB_le S _ _) ?_
    simp only [sigWrapGdh2NoFgLeg, revealSpkB, loc_wrapBase2_primUB, letV_queriesUB,
      bindV_queriesUB, caseOptV_queriesUB, liftGdhToSigDdh_primUB, Comp.queriesUB]; omega

/-! ## Hoisted session arms -/

private theorem sigSessArmsH_primUB (S : Setup) (f : KeyIndKFuels) :
    (sigKindInitiateSessLegH S f true).queriesUB lcPrimW lcZeroWS ≤
        64 + 15 * min f.kOn S.N_dh + 5 * min f.kOn S.N_sess_tot ∧
    (sigKindInitiateSessLegH S f false).queriesUB lcPrimW lcZeroWS ≤
        64 + 15 * min f.kOn S.N_dh + 5 * min f.kOn S.N_sess_tot ∧
    (sigKindAcceptOpkSessLegH S f).queriesUB lcPrimW lcZeroWS ≤
        64 + 15 * min f.kOn S.N_dh + 5 * min f.kOn S.N_sess_tot ∧
    (sigKindAcceptNoOpkSessLegH S f).queriesUB lcPrimW lcZeroWS ≤
        64 + 15 * min f.kOn S.N_dh + 5 * min f.kOn S.N_sess_tot := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [sigKindInitiateSessLegH, extract1KeyActiveHC, initiateGdh2ShadowBH,
      letV_queriesUB, bindV_queriesUB, caseOptV_queriesUB, s1Prim_primUB,
      liftGdhToSigDdh_primUB, gPrim_queriesUB_wPrimGdh,
      honestPeerHC_primUB, koskBundleOkPowsHC_primUB, resolveSigPkHC_primUB,
      lookupSpkSkHC_primUB, checkProvHC_primUB, findHonestHC_primUB, chooseInitRandHC_primUB,
      bundleP8C_primUB, computePosC_primUB, computeOptPosInitC_primUB, fgPatchShadowC_primUB,
      sBytes32_queriesUB, qX25519Base_queriesUB, qPow8_queriesUB,
      qSigVerify_queriesUB, qKemEncaps_queriesUB, Comp.queriesUB]; omega
  · simp only [sigKindInitiateSessLegH, extract1KeyActiveHC, initiateGdh2ShadowBH,
      letV_queriesUB, bindV_queriesUB, caseOptV_queriesUB, s1Prim_primUB,
      liftGdhToSigDdh_primUB, gPrim_queriesUB_wPrimGdh,
      honestPeerHC_primUB, koskBundleOkPowsHC_primUB, resolveSigPkHC_primUB,
      lookupSpkSkHC_primUB, checkProvHC_primUB, findHonestHC_primUB, chooseInitRandHC_primUB,
      bundleP8C_primUB, computePosC_primUB, computeOptPosInitC_primUB, fgPatchShadowC_primUB,
      sBytes32_queriesUB, qX25519Base_queriesUB, qPow8_queriesUB,
      qSigVerify_queriesUB, qKemEncaps_queriesUB, Comp.queriesUB]; omega
  · simp only [sigKindAcceptOpkSessLegH, acceptOpkGdh2ShadowBH, acceptOpkGdhCoreShadowBH,
      finishAcceptGdhHC, letV_queriesUB, bindV_queriesUB,
      caseOptV_queriesUB, liftGdhToSigDdh_primUB, gPrim_queriesUB_wPrimGdh,
      koskSenderOkPowsHC_primUB', findHonestHC_primUB, chooseRespRandHC_primUB,
      computePosC_primUB, mkSecretPosC_primUB, fgPatchShadowC_primUB,
      qX25519_queriesUB, qIsCanonical_queriesUB, qKemDecaps_queriesUB, qPow8_queriesUB,
      Comp.queriesUB]; omega
  · simp only [sigKindAcceptNoOpkSessLegH, acceptNoOpkGdhShadowBH, finishAcceptGdhHC,
      letV_queriesUB, bindV_queriesUB, caseOptV_queriesUB, liftGdhToSigDdh_primUB,
      gPrim_queriesUB_wPrimGdh,
      koskSenderOkPowsHC_primUB', findHonestHC_primUB, chooseRespRandHC_primUB,
      computePosC_primUB, fgPatchShadowC_primUB,
      qX25519_queriesUB, qIsCanonical_queriesUB, qKemDecaps_queriesUB, qPow8_queriesUB,
      Comp.queriesUB]; omega

end

/-! ## Handler bounds -/

/-- Per-step primitive-query bound for the hoisted `sig` handler. -/
theorem sig1KeyKindHandleCH_primQueries_le (S : Setup) (b : QueryBudget) :
    (sig1KeyKindHandleCH S b).queries chalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      160 + 76 * S.N_dh + 16 * S.N_sess_tot := by
  have hfOnD : min (keyIndKFuelsOfBudget S b).kOn S.N_dh ≤ S.N_dh := Nat.min_le_right _ _
  have hfOnS : min (keyIndKFuelsOfBudget S b).kOn S.N_sess_tot ≤ S.N_sess_tot :=
    Nat.min_le_right _ _
  obtain ⟨h1, h2, h3, h4, h9, h10, h12, h13, h14⟩ := sigNoFgArms_le32 S b
  obtain ⟨h5, h6, h7, h8⟩ := sigSessArmsH_primUB S (keyIndKFuelsOfBudget S b)
  unfold sig1KeyKindHandleCH
  dsimp only
  apply dispatchKeyIndQ_queries_le'
  · omega
  · omega
  · omega
  · omega
  · exact (liftSigDdhSessArm_primUB_le S _ _).trans (by omega)
  · exact (liftSigDdhSessArm_primUB_le S _ _).trans (by omega)
  · exact (liftSigDdhSessArm_primUB_le S _ _).trans (by omega)
  · exact (liftSigDdhSessArm_primUB_le S _ _).trans (by omega)
  · omega
  · omega
  · simp [Comp.queries]
  · omega
  · omega
  · omega

/-- `sig1KeyKindHandleCH` with the four session arms replaced by the no-op arm. -/
@[expose] def sig1KeyKindHandleNSCH (S : Setup) (b : QueryBudget) :
    Comp pqAtomicOps pqSigAndDdhIface [sig1KeyActiveKindStTy, (pqKeyIndCodec S).Q]
      (.prod ((pqKeyIndCodec S).R) sig1KeyActiveKindStTy) :=
  let f := keyIndKFuelsOfBudget S b
  dispatchKeyIndQ S .v1
    (liftSigDdhNoFgArm S (aop (.finVal S.N_id) .v0) (sigKindInitPrinLeg f.kOn))
    (liftSigDdhNoFgArm S (aop (.finVal S.N_id) .v0)
      (sigWrapGdh2NoFgLeg fun pa sm bSt u => wrapBase2 pa sm (corruptB f.kOn bSt u)))
    (liftSigDdhNoFgArm S (finPairToNatE S.N_id S.N_recv .v0) (sigKindGenSpkLegH f.kOn))
    (liftSigDdhNoFgArm S (finTripleToNatE S.N_id S.N_recv S.N_opk .v0)
      (sigWrapGdh2NoFgLeg fun pa sm bSt x => wrapSim2 pa (genOpkGdh2B f.kOn pa sm bSt x)))
    (.ret (.pair atomicRNoneE .v1))
    (.ret (.pair atomicRNoneE .v1))
    (.ret (.pair atomicRNoneE .v1))
    (.ret (.pair atomicRNoneE .v1))
    (liftSigDdhNoFgArm S (Computational.Proofs.SignalPqxdh.AtomicLift.finSidToNatExpr S .v0)
      (sigWrapGdh2NoFgLeg fun pa sm bSt sid => wrapBase2 pa sm (testB f.kOn bSt sid)))
    (sigKindRoArm S f)
    (.ret (.pair atomicRNoneE .v1))
    (liftSigDdhNoFgArm S (Computational.Proofs.SignalPqxdh.AtomicLift.finSidToNatExpr S .v0)
      (sigWrapGdh2NoFgLeg fun pa sm bSt sid => wrapBase2 pa sm (revealB f.kOn bSt sid)))
    (liftSigDdhNoFgArm S .v0
      (sigWrapGdh2NoFgLeg fun pa sm bSt sk => wrapSim2 pa (registerGdhB sm bSt sk)))
    (liftSigDdhNoFgArm S (finPairToNatE S.N_id S.N_recv .v0)
      (sigWrapGdh2NoFgLeg fun pa sm bSt x => wrapBase2 pa sm (revealSpkB f.kOn bSt x)))

theorem sig1KeyKindHandleNSCH_primQueries_le (S : Setup) (b : QueryBudget) :
    (sig1KeyKindHandleNSCH S b).queries chalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 32 := by
  obtain ⟨h1, h2, h3, h4, h9, h10, h12, h13, h14⟩ := sigNoFgArms_le32 S b
  unfold sig1KeyKindHandleNSCH
  dsimp only
  apply dispatchKeyIndQ_queries_le'
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · simp only [Comp.queries]; omega
  · simp only [Comp.queries]; omega
  · simp only [Comp.queries]; omega
  · simp only [Comp.queries]; omega
  · exact h9
  · exact h10
  · simp only [Comp.queries]; omega
  · exact h12
  · exact h13
  · exact h14

theorem sig1KeyKindHandleCH_eval_NS (S : Setup) (b : QueryBudget) (s : sig1KeyActiveKindStTy.denote)
    (t : KeyIndQuery S) (ht : isSessionQ t = false) :
    (sig1KeyKindHandleCH S b).eval (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) =
      (sig1KeyKindHandleNSCH S b).eval (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) :=
  dispatchKeyIndQ_eval_NS S .v1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t rfl ht

/-! ## Semantic primitive cap -/

/-- `hw` side condition for primitive queries over the atomic `pqSigAndDdhIface`. -/
theorem pqSigAndDdhIface_primW_hw :
    ∀ (g : pqSigAndDdhIface.Tag) (x : (pqSigAndDdhIface.dom g).denote),
      isPrimQuery (pqSigAndDdhIface.enc g x) = true → 1 ≤ chalIfacePrimQueryWeight g := by
  intro g x hx
  rcases g with t | c'
  · simp [chalIfacePrimQueryWeight]
  · rcases c' with m | ⟨⟩ <;> simp [isPrimQuery] at hx

/-- `hU` side condition for primitive queries over the atomic `pqSigAndDdhIface`. -/
theorem pqSigAndDdhIface_fwdU_primBound (n : ℕ) :
    (pqSigAndDdhIface.fwdU n).IsQueryBoundP (fun q => isPrimQuery q = true) 0 := by
  change IsQueryBoundP (liftM (OracleSpec.query (spec := PrimBaseSpec + sigAndDdhSpec)
    (.inl (.inl n))) : OracleComp (PrimBaseSpec + sigAndDdhSpec) _) (fun qr => isPrimQuery qr = true) 0
  rw [isQueryBoundP_query_iff]; simp [isPrimQuery]

private theorem split_arith_kind (q k X F : ℕ) (hk : k ≤ q) (hX : 2 ≤ X) (hF : F ≤ 16 * X) :
    0 + (q * 32 + k * (16 * X - 32)) + F ≤ 32 * (q - k) + 16 * (k + 1) * X := by
  obtain ⟨r, rfl⟩ : ∃ r, q = k + r := ⟨q - k, by omega⟩
  obtain ⟨d, hd⟩ : ∃ d, 16 * X = 32 + d := ⟨16 * X - 32, by omega⟩
  have h1 : 16 * X - 32 = d := by omega
  have h2 : k + r - k = r := by omega
  have h3 : 16 * (k + 1) * X = (k + 1) * (32 + d) := by rw [← hd]; ring
  rw [h1, h2, h3]
  nlinarith

theorem sigKeyInd1KeyKindAtomicProgH_init_primQueries (S : Setup) (b : QueryBudget) :
    (sig1KeyKindInitC S b).queries chalIfacePrimQueryWeight samplerZeroQueryWeight = 0 := by
  refine Nat.le_zero.mp ?_
  unfold sig1KeyKindInitC
  simp only [Comp.queries, Nat.add_zero, samplerZeroQueryWeight_eq]
  refine Nat.le_trans (mapComp_queries_le tlSigDdhKeyInd lcPrimW lcZeroWS
    chalIfacePrimQueryWeight tlSigDdhKeyInd_primW _)
    (Nat.le_trans (Comp.queries_le_queriesUB lcPrimW lcZeroWS (sig1KeyKindBaseInit S b)) ?_)
  exact Nat.le_of_eq rfl

theorem sigKeyInd1KeyKindAtomicProgH_finish_primQueries :
    sig1KeyKindFinishC.queries chalIfacePrimQueryWeight samplerZeroQueryWeight = 0 := by
  refine Nat.le_zero.mp ?_
  unfold sig1KeyKindFinishC runAt2
  simp only [Comp.queries, compRename_queries', Nat.zero_add, samplerZeroQueryWeight_eq]
  refine Nat.le_trans (mapComp_queries_le tlSigDdhKeyInd lcPrimW lcZeroWS
    chalIfacePrimQueryWeight tlSigDdhKeyInd_primW _) ?_
  rfl

/-- Syntactic `primQueryBudget` total for the hoisted `sig` program. -/
theorem sigKeyInd1KeyKindAtomicProgH_q_prim (S : Setup) (b : QueryBudget) :
    (sigKeyInd1KeyKindAtomicProgH S b).totalQueries
      chalIfacePrimQueryWeight samplerZeroQueryWeight b.q_total ≤ primQueryBudget S b := by
  have hH := sig1KeyKindHandleCH_primQueries_le S b
  have hI := sigKeyInd1KeyKindAtomicProgH_init_primQueries S b
  have hF := sigKeyInd1KeyKindAtomicProgH_finish_primQueries
  have hMul := Nat.mul_le_mul_left b.q_total hH
  have hTot : (sigKeyInd1KeyKindAtomicProgH S b).totalQueries
      chalIfacePrimQueryWeight samplerZeroQueryWeight b.q_total ≤
      b.q_total * (160 + 76 * S.N_dh + 16 * S.N_sess_tot) := by
    dsimp only [CostedReduction.totalQueries, sigKeyInd1KeyKindAtomicProgH]; omega
  unfold primQueryBudget; nlinarith

theorem sigKeyInd1KeyKindAtomicProgH_primBounded_split (S : Setup) (b : QueryBudget) (q m : Nat)
    (A : Unit → OracleComp (unifSpec + keyIndSpec S) Bool)
    (hA : ∀ a, (A a).IsQueryBoundP (isGameQuery (G := keyIndSpec S)) q)
    (hAH : ∀ a, (A a).IsQueryBoundP (onGame (G := keyIndSpec S) (fun t => isSessionQ t = true)) m)
    (pk : _root_.SignalPqxdh.Bytes) :
    ((sigKeyInd1KeyKindAtomicProgH S b).eval A pk).IsQueryBoundP (fun q => isPrimQuery q = true)
      (32 * (q - min q m) + 16 * (min q m + 1) * (5 * S.N_dh + S.N_sess_tot + 12)) := by
  refine (CostedReduction.queryBound_eval₂ (sigKeyInd1KeyKindAtomicProgH S b)
    (fun q => isPrimQuery q = true) chalIfacePrimQueryWeight samplerZeroQueryWeight
    pqSigAndDdhIface_primW_hw pqSigAndDdhIface_fwdU_primBound
    (fun t => isSessionQ t = true) (kL := 32)
    (kH := 16 * (5 * S.N_dh + S.N_sess_tot + 12)) (by omega)
    (fun t s _ => (Comp.queryBound_eval _ _ _ pqSigAndDdhIface_primW_hw
      pqSigAndDdhIface_fwdU_primBound _ _).mono
        ((sig1KeyKindHandleCH_primQueries_le S b).trans (by omega)))
    (fun t s ht => by
      dsimp only [sigKeyInd1KeyKindAtomicProgH]
      rw [sig1KeyKindHandleCH_eval_NS S b s t (by simpa using ht)]
      exact (Comp.queryBound_eval _ _ _ pqSigAndDdhIface_primW_hw
        pqSigAndDdhIface_fwdU_primBound _ _).mono (sig1KeyKindHandleNSCH_primQueries_le S b))
    A q m hA hAH pk).mono ?_
  dsimp only [sigKeyInd1KeyKindAtomicProgH]
  rw [sigKeyInd1KeyKindAtomicProgH_init_primQueries, sigKeyInd1KeyKindAtomicProgH_finish_primQueries]
  exact split_arith_kind q (min q m) _ 0 (min_le_left _ _) (by omega) (Nat.zero_le _)

/-- Structural primitive cap of the hoisted `sig` program at `gdhPrimQueryBudget`. -/
theorem sigKeyInd1KeyKindAtomicProgH_primBounded_gdhPrimQueryBudget (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (KeyIndAdversary S) b) (pk : _root_.SignalPqxdh.Bytes) :
    ((sigKeyInd1KeyKindAtomicProgH S b).eval (fun _ => A.1.run) pk).IsQueryBoundP
      (fun q => isPrimQuery q = true) (gdhPrimQueryBudget S b) :=
  (sigKeyInd1KeyKindAtomicProgH_primBounded_split S b b.q_total (min b.q_on S.N_sess_tot)
    (fun _ => A.1.run) (keyIndAdv_gameBound S b A) (fun _ => keyIndAdv_sessionBound_on S b A) pk).mono
    (le_of_eq (split_prim_eq_gdhPrimQueryBudget S b))

end

end Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigPrimBoundsH
