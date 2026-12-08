/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseSim -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfHmacRun -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfHmacShallow
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfHmacMu
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfHmacEval
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfSharedEval

/-!
# Shared Atomic Helpers and Branch-A Simulation for `prfHmacM5_1KeyKindProg`

Provides:
1. Arm-independent simulation lemmas for `prfHmacM5HandleC` (`bumpSendCountIfSE_eval_*`,
   `addNonB2IfSBAtomicE_eval_*`, `m5IntBaseArmC_sim_bind`, `m5IntOnlineArm_sim_bind`,
   `runWithPrfHmacStep_eq_runWithChalStepM5`) reused by `AuthM5KIntSimSB` and `AuthM5KIntSim`.
2. Branch-A simulation (`prfHmacM5_branchA_eval`): proves that running `prfHmacM5HandleC` +
   `prfHmacM5FinishC` from an initial Branch-A state `(empty, inl (armAStToVal jt empty {}))`
   reproduces `prfAfterRun jt (aeadMuIntReductionAuthM5_A S b A)` (after sampling `secb`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntSimA

open OracleSpec OracleComp
open _root_.SignalPqxdh (Setup QueryBudget Bytes AuthQuery AuthResponse AuthAdversary BoundedAdv
  SessionId PreKeyBundleInput PreKeyMsg DRKey MessageKeys authSpec
  PrimBaseSpec prfHmacSpec sampleBytes32 sampleMessageKeys80
  firstMsgAD effectiveHkdfSaltBytes authMaxMsgLen authMaxWireLen
  isAuthOnlineQuery isAuthRoQuery isAuthRoRootQuery)
open _root_.SignalPqxdh.Costed (authCodec pqPrfHmacIface)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface pqChalIface hmacPrfOracle PTag PSamp B
  pqSamplers drKeyV bundleV preKeyMsgV authRenc)
open _root_.SignalPqxdh.Security (PrfHmacSimSpec AeadMuIntSimSpec
  sameSaltKey etmBody runWithMuStep unifMu primMuQ encOnceMuQ tryForgeMuQ embedPrimMu
  PrfHmacMuState prfHmacMuStep prfMuRun prfMuRun_pure prfHmacFinish prfHmacTagQ
  prfHmacPendingHit prfHmacUnif prfHmacPrimQ prfHmacEvalQ embedUnif embedPrim primQ)
open _root_.Proofs.SignalPqxdh.Security (
  AuthM5State AuthM5MuAState AuthM5MonBState AuthM5PrfBState PreparedAuthM5Send PreparedAuthM5Recv
  AuthM5RecvTag AuthM5RecvScheduleRes dummyMsgKeysA
  runWithChalStepM5 runWithChalStepM5_pure runWithChalStepM5_query_bind_inl
  runWithChalStepM5_query_bind_inr
  stepAuthM5OtherPrim prepareAuthM5SendPrim finishAuthM5SendNoP finishNonIdealSendPrim
  prepareAuthM5RecvOPKPrim prepareAuthM5RecvNoOPKPrim evalCorruptedTailMuPrim
  evalAuthM5MonARecvScheduleMuPrim stepAuthM5MuAPrim evalIdealRootCache)
open _root_.SignalPqxdh.Security.AuthSubHops1to3 (evalHkdfRoPure evalRootKdfRoPure)
open _root_.ReductionDsl (Ty Var Expr Comp Env Iface handlerImpl pqAtomicSig pqAtomicOps PB)
open _root_.Computational.Proofs.ReductionDsl.StepSim (bumpPred bumpPred_apply)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (
  embedTy embedVal embedBase projVal tlPrfHmac aiPrfHmac embedVal_projVal projVal_embedVal)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (
  AuthKindFuels emptyRoBothAvlE authSendQAtomicTy authRecvQAtomicTy authRespAtomicTy aNoneAtomicE)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase (
  authSimPred authSimBounds AuthCounterInv CacheStepAtMostOne dispatchAuthQ_eval_qenc
  dispatchAuthQEval atomRoCache atomRootRoCache)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (
  PT Ext v bindV letV caseOptV caseSumV eLet eCaseOpt eCaseSum eFind eAny eMap
  natEq natLt boolOr bytesBeq widenB
  sessionIdTy sessionIdToVal preKeyBundleTy preKeyBundleToVal preKeyMsgToVal drKeyTy drKeyToVal msgKeysToVal
  principalEntryToVal idealAuthSessionTy idealAuthSessionToVal
  authRespTy authRespToVal authStateTy authStateToVal authHybridStateToVal
  sendQTy recvQTy sampleChal pqChalIface_liftP_eq
  peIkAPk pkbIkB pkbOpkB? pkmPqRatchetMsg pkmAeadCt iasSid iasSpqrSalt? iasDrKey iasRk1 iasCk1_1
  asRoCache asRootRoCache ahsBase aNone
  eval_letC Ext.step_wk Ext.refl_wk Env.get_succ Env.get_zero
  queryPrim_eval evalPrimQ evalPrimOp eval_liftPrimComp
  boolOr_eval natEq_eval natLt_expr_eval bytesBeq_eval isSomeE isSomeE_eval firstMsgADE firstMsgADE_eval sidEq sidEq_eval
  sameSaltKeyE saltBytesE_eval sameSaltKeyE_eval widenB_eval hkdfRoC_eval rootRoC_eval)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac (
  muStTy muPend muBad muStToVal MuBounded
  encContTy encPreToVal encContToVal hmKeyP hmEncPre hmEncResume hmForgeP HmEncCont encPostC
  mapMV dedupE pendHitE queryHmacEval macInputE etmBodyE
  prfMuRun_bind prfMuRun_embedPrim prfMuRun_embedPrimMu prfMuRun_encOnceMuQ prfMuRun_tryForgeMuQ
  prfHmacMuStep_encOnce prfHmacMuStep_tryForge prfHmacMuKey_eq
  runWithPrfHmacStep runWithPrfHmacStep_pure runWithPrfHmacStep_query_inl runWithPrfHmacStep_query_inr
  fuseStep prfMuRun_runWithMuStep embedPrim_bind embedPrim_map
  hmEncPreC_eval encPostC_eval hmForgeC_eval bytesTake_eval
  etmBodyE_eval macInputE_eval queryHmacEval_eval liftPrimComp_prfHmac_eval foldr_dedup_eq mapML_finish)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (
  authM5StateTy authM5StateToVal RSM5 authM5ShadowStTy
  m5Irc m5Mkc dummyMsgKeysE iasAd iasAeadCt iasMsgPlainWire
  m5PersistPreparedSendE finishAuthM5SendNoPE
  preparedM5SendTy preparedM5SendToVal preparedM5RecvTy preparedM5RecvToVal
  m5RecvSchedResTy m5RecvSchedResToVal m5RecvTagToVal
  pmsSid pmsUEntry pmsIsIdeal pmsBundle pmsDrKey pmsSpqrCoins pmsEphAPk pmsMsgPlain pmsKeys7
  pmrSecrets pmrDhR pmrAd pmrMsg pmrIsUncorr pmrMatched? pmrSameEph pmrHstDec pmrTag
  m5InitPrin1KeyB m5CorruptB m5GenSpkB m5GenOpkB m5RegisterB)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseSim (
  rdec_embed_authResp boundedAdv_isQueryBoundP_auth simulateQ_handlerImpl_eq_runWithChalStepM5
  liftExpr2_eval liftM5Comp1_eval liftM5PrimChal1_eval
  AuthM5ListsBounded AuthM5ShadowInv embedVal_authM5_roCache embedVal_authM5_rootRoCache
  roM5ShadowArmC_sim_bind roRootM5ShadowArmC_sim_bind syncM5ShadowRespC_eval_pure
  m5PersistPreparedSendE_eval finishAuthM5SendNoPE_eval
  m5InitPrin1KeyB_eval m5CorruptB_eval m5GenSpkB_eval m5GenOpkB_eval m5RegisterB_eval
  prepareAuthM5SendKC_eval finishNonIdealSendKC_eval
  prepareAuthM5RecvKC_eval_opk prepareAuthM5RecvKC_eval_noOpk finishAuthM5RecvKC_eval
  evalIdealRootCacheKC_eval evalCorruptedTailKC_eval
  evalHkdfRoPure_cacheStep evalRootKdfRoPure_cacheStep
  stepAuthM5OtherPrim_online_bounded prepareAuthM5SendPrim_cacheStep
  finishAuthM5SendNoP_bounded finishNonIdealSendPrim_bounded
  prepareAuthM5RecvOPKPrim_props prepareAuthM5RecvNoOPKPrim_props
  evalIdealRootCache_length_le authM5RecvTag_finishPrim_bounded)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt (
  sendKeysTy saltKeysTy armAStTy armSStTy armBStTy intArmStateTy intArmAtomicTy intShadowStTy RSIntArm
  sendKeysToVal saltKeysToVal armAStToVal armSStToVal armBStToVal
  armAJt armASendKeys armASaltKeys armANextKey armAMuSt armAMk
  armSSIdx armSSendCount armSNonB2 armSForged armSMk
  armBJmk armBNonB2 armBBornMk armBTargetMk? armBForged armBMk
  bumpSendCountIfSE addNonB2IfSBE addNonB2IfSBAtomicE
  m5IntASendTailC m5IntARecvSchedC m5IntAFinishC
  m5IntSendKC m5IntRecvKC m5IntFinishLegC
  m5IntBaseArmC m5IntSendArmC m5IntRecvArmC prfHmacM5HandleC prfHmacM5FinishC)

/-! ## Section 1: Arm-Independent Atomic & Runner Helpers -/

theorem tlPrfHmac_unsupportedW_zero : ∀ g, tlPrfHmac.unsupportedW g = 0 := fun _ => rfl

theorem pqPrfHmacIface_fwdU_eq (uq : ℕ) :
    pqPrfHmacIface.fwdU uq =
      embedPrim (embedUnif (liftM (OracleSpec.query (spec := unifSpec) uq))) := rfl

theorem sampleChal_prfHmac_bytes32_eval {Γ : List PT} (env : Env Γ) :
    (sampleChal (C := hmacPrfOracle) .bytes32).eval env = prfHmacUnif sampleBytes32 :=
  pqChalIface_liftP_eq (C := hmacPrfOracle) sampleBytes32

theorem sampleChal_prfHmac_msgKeys80_eval {Γ : List PT} (env : Env Γ) :
    (sampleChal (C := hmacPrfOracle) .msgKeys80).eval env =
      msgKeysToVal <$> prfHmacUnif sampleMessageKeys80 := by
  simp only [sampleChal, Comp.eval, pqChalIface, pqSamplers, PSamp.run, Iface.liftP,
    prfHmacUnif, embedUnif, liftComp, simulateQ_map]; rfl

theorem embedPrim_pure {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type} (a : α) :
    embedPrim (spec := spec) (pure a) = pure a := rfl

theorem mem_support_embedPrim {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type}
    (m : OracleComp PrimBaseSpec α) {y : α}
    (hy : y ∈ support (embedPrim (spec := spec) m)) : y ∈ support m := by
  induction m using OracleComp.inductionOn with
  | pure _ => simpa [embedPrim_pure] using hy
  | query_bind q k ih =>
    change y ∈ support (liftM (OracleSpec.query (spec := PrimBaseSpec + spec) (Sum.inl q)) >>=
      fun u => embedPrim (spec := spec) (k u)) at hy
    rw [mem_support_bind_iff] at hy ⊢; rcases hy with ⟨u, _, hyk⟩; exact ⟨u, mem_support_query q u, ih u hyk⟩

theorem mem_support_embedUnif {α : Type} (m : ProbComp α) {y : α}
    (hy : y ∈ support (embedUnif m)) : y ∈ support m := by
  induction m using OracleComp.inductionOn with
  | pure _ => simpa [embedUnif] using hy
  | query_bind q k ih =>
    change y ∈ support (liftM (OracleSpec.query (spec := PrimBaseSpec) (Sum.inl q)) >>=
      fun u => embedUnif (k u)) at hy
    rw [mem_support_bind_iff] at hy ⊢; rcases hy with ⟨u, _, hyk⟩; exact ⟨u, mem_support_query q u, ih u hyk⟩

theorem prfMuRun_unifMu (j : ℕ) {α : Type} (m : ProbComp α) (st : PrfHmacMuState) :
    prfMuRun j (unifMu m) st = (fun a => (a, st)) <$> prfHmacUnif m :=
  prfMuRun_embedPrim j (embedUnif m) st

theorem prfMuRun_primMuQ (j : ℕ) (q : _root_.SignalPqxdh.PrimQuery) (st : PrfHmacMuState) :
    prfMuRun j (primMuQ q) st = (fun a => (a, st)) <$> prfHmacPrimQ q :=
  prfMuRun_embedPrim j (primQ q) st

theorem liftM5PrimChal1_prfHmac_eval {a r : PT}
    (c : Comp pqxdhOps pqPrimIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ) :
    (AuthM5KBase.liftM5PrimChal1 tlPrfHmac c e).eval ρ =
      embedVal r <$> embedPrim (spec := prfHmacSpec) (c.eval (.cons (projVal a (e.eval ρ)) .nil)) :=
  liftM5PrimChal1_eval (C := hmacPrfOracle) (A := aiPrfHmac) tlPrfHmac tlPrfHmac_unsupportedW_zero c e ρ

theorem liftM5Comp1_prfHmac_eval {a r : PT}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ) :
    (AuthM5KBase.liftM5Comp1 tlPrfHmac c e).eval ρ =
      embedVal r <$> c.eval (.cons (projVal a (e.eval ρ)) .nil) :=
  liftM5Comp1_eval (I := _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface) (A := aiPrfHmac)
    tlPrfHmac tlPrfHmac_unsupportedW_zero c e ρ

theorem runWithPrfHmacStep_eq_runWithChalStepM5 {ιI : Type} {GSpec : OracleSpec.{0, 0} ιI}
    {St α : Type}
    (step : (q : ιI) → St → OracleComp PrfHmacSimSpec (GSpec.Range q × St))
    (mx : OracleComp (unifSpec + GSpec) α) (st : St) :
    runWithPrfHmacStep step mx st = runWithChalStepM5 step mx st := by
  induction mx using OracleComp.inductionOn generalizing st with
  | pure _ => rfl
  | query_bind q _ ih =>
    rcases q with _ | _
    · rw [runWithPrfHmacStep_query_inl, runWithChalStepM5_query_bind_inl]; exact bind_congr fun u => ih u st
    · rw [runWithPrfHmacStep_query_inr, runWithChalStepM5_query_bind_inr]; exact bind_congr fun p => ih p.1 p.2

theorem bumpSendCountIfSE_eval_inl {Γ : List PT} (arm : Expr pqxdhOps Γ intArmStateTy) (env : Env Γ)
    (a : armAStTy.denote) (h : arm.eval env = .inl a) :
    (bumpSendCountIfSE arm).eval env = .inl a := by
  simp only [bumpSendCountIfSE, eCaseSum, v, Expr.eval, Ext.wk, Env.get_zero, h]

theorem bumpSendCountIfSE_eval_inr_inl {S : Setup} {Γ : List PT}
    (arm : Expr pqxdhOps Γ intArmStateTy) (env : Env Γ)
    (sIdx : ℕ) (bSt : AuthM5MonBState S) (h : arm.eval env = .inr (.inl (armSStToVal sIdx bSt))) :
    (bumpSendCountIfSE arm).eval env =
      .inr (.inl (armSStToVal sIdx { bSt with sendCount := bSt.sendCount + 1 })) := by
  simp only [bumpSendCountIfSE, eCaseSum, armSMk, armSSIdx, armSSendCount, armSNonB2, armSForged,
    armSStToVal, v, Expr.eval, Ext.wk, Env.get_zero, h]

theorem bumpSendCountIfSE_eval_inr_inr {Γ : List PT}
    (arm : Expr pqxdhOps Γ intArmStateTy) (env : Env Γ)
    (b : armBStTy.denote) (h : arm.eval env = .inr (.inr b)) :
    (bumpSendCountIfSE arm).eval env = .inr (.inr b) := by
  simp only [bumpSendCountIfSE, eCaseSum, v, Expr.eval, Ext.wk, Env.get_zero, h]

theorem addNonB2IfSBAtomicE_eval_inl {Γ : List (Ty pqAtomicSig)}
    (armE : Expr pqAtomicOps Γ intArmAtomicTy) (rkE : Expr pqAtomicOps Γ (PB 32)) (ρ : Env Γ)
    (a : armAStTy.denote) (rk : Bytes)
    (hArm : armE.eval ρ = embedVal intArmStateTy (.inl a)) (hRk : rkE.eval ρ = rk) :
    (addNonB2IfSBAtomicE armE rkE).eval ρ = embedVal intArmStateTy (.inl a) := by
  have hRk' : rkE.eval ρ = embedVal (B 32) rk := by simpa [embedVal, embedBase] using hRk
  simp only [addNonB2IfSBAtomicE, liftExpr2_eval, hArm, hRk', projVal_embedVal,
    addNonB2IfSBE, eLet, eCaseSum, v, Ext.wk, Expr.eval, Env.get_zero, Env.get_succ]

theorem addNonB2IfSBAtomicE_eval_inr_inl {S : Setup} {Γ : List (Ty pqAtomicSig)}
    (armE : Expr pqAtomicOps Γ intArmAtomicTy) (rkE : Expr pqAtomicOps Γ (PB 32)) (ρ : Env Γ)
    (sIdx : ℕ) (bSt : AuthM5MonBState S) (rk : Bytes)
    (hArm : armE.eval ρ = embedVal intArmStateTy (.inr (.inl (armSStToVal sIdx bSt))))
    (hRk : rkE.eval ρ = rk) :
    (addNonB2IfSBAtomicE armE rkE).eval ρ =
      embedVal intArmStateTy (.inr (.inl (armSStToVal sIdx { bSt with nonB2RootKeys := rk :: bSt.nonB2RootKeys }))) := by
  have hRk' : rkE.eval ρ = embedVal (B 32) rk := by simpa [embedVal, embedBase] using hRk
  simp only [addNonB2IfSBAtomicE, liftExpr2_eval, hArm, hRk', projVal_embedVal,
    addNonB2IfSBE, eLet, eCaseSum, armSMk, armSSIdx, armSSendCount, armSNonB2, armSForged,
    armSStToVal, v, Ext.wk, Expr.eval, Env.get_zero, Env.get_succ]

theorem addNonB2IfSBAtomicE_eval_inr_inr {S : Setup} {Γ : List (Ty pqAtomicSig)}
    (armE : Expr pqAtomicOps Γ intArmAtomicTy) (rkE : Expr pqAtomicOps Γ (PB 32)) (ρ : Env Γ)
    (j_mk : ℕ) (bSt : AuthM5PrfBState S) (rk : Bytes)
    (hArm : armE.eval ρ = embedVal intArmStateTy (.inr (.inr (armBStToVal j_mk bSt))))
    (hRk : rkE.eval ρ = rk) :
    (addNonB2IfSBAtomicE armE rkE).eval ρ =
      embedVal intArmStateTy (.inr (.inr (armBStToVal j_mk { bSt with nonB2RootKeys := rk :: bSt.nonB2RootKeys }))) := by
  have hRk' : rkE.eval ρ = embedVal (B 32) rk := by simpa [embedVal, embedBase] using hRk
  simp only [addNonB2IfSBAtomicE, liftExpr2_eval, hArm, hRk', projVal_embedVal,
    addNonB2IfSBE, eLet, eCaseSum, armBMk, armBJmk, armBNonB2, armBBornMk, armBTargetMk?, armBForged,
    armBStToVal, v, Ext.wk, Expr.eval, Env.get_zero, Env.get_succ]

/-- Generic simulation lemma for `m5IntBaseArmC` against `stepAuthM5OtherPrim` on non-RO queries
    (shared by Branch A, SendTag, and Branch B). -/
theorem m5IntBaseArmC_sim_bind {S : Setup} {arg : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5)
    {Γ : List (Ty pqAtomicSig)} {β : Type}
    (cap nOn nRo nRoot : ℕ)
    (q : AuthQuery S) (xAtom : (embedTy arg).denote) (sA : intShadowStTy.denote) (ρ₀ : Env Γ)
    (mst : AuthM5State S) (xVal : arg.denote)
    (hNotRo : ∀ sec, q ≠ .roQuery sec) (hNotRt : ∀ rk dh, q ≠ .roRootQuery rk dh)
    (hx : xAtom = embedVal arg xVal)
    (hShadow : AuthM5ShadowInv cap nOn nRo nRoot mst sA.1)
    (hStepEval : (step (Δ := [arg, authM5StateTy, .prod authM5StateTy arg])
        (.zero : Var [authM5StateTy, .prod authM5StateTy arg] _)
        (.zero : Var [arg, authM5StateTy, .prod authM5StateTy arg] _)).eval
          (.cons xVal (.cons (authM5StateToVal mst) (.cons (authM5StateToVal mst, xVal) .nil))) =
      Prod.map authRespToVal authM5StateToVal <$> stepAuthM5OtherPrim false S q mst)
    (kA : (authCodec S).R.denote × intShadowStTy.denote → OracleComp PrfHmacSimSpec β)
    (kS : AuthResponse × AuthM5State S → OracleComp PrfHmacSimSpec β)
    (hK : ∀ pA pS,
      (authCodec S).rdec q pA.1 = pS.1 →
      AuthM5ShadowInv cap (nOn + 1) nRo nRoot pS.2 pA.2.1 →
      pA.2.2 = sA.2 →
      kA pA = kS pS) :
    ((m5IntBaseArmC S step (Γ := Γ)).eval (.cons xAtom (.cons sA ρ₀)) >>= kA) =
      (embedPrim (stepAuthM5OtherPrim false S q mst) >>= kS) := by
  unfold m5IntBaseArmC; simp only [Comp.eval]
  have hLift : (AuthM5KBase.liftM5PrimChal1 tlPrfHmac
      (letV (.fst (.var .zero)) fun mstV => letV (.snd (.var (.succ .zero))) fun xV => step mstV xV)
      (.pair (.fst (.fst .v1)) .v0)).eval (.cons xAtom (.cons sA ρ₀)) =
    (fun r => embedVal RSM5 (Prod.map authRespToVal authM5StateToVal r)) <$>
      embedPrim (spec := prfHmacSpec) (stepAuthM5OtherPrim false S q mst) := by
    refine (liftM5PrimChal1_prfHmac_eval _ _ _).trans ?_
    have hProj : projVal (.prod authM5StateTy arg)
        ((Expr.pair (.fst (.fst .v1)) .v0 : Expr pqAtomicOps (embedTy arg :: intShadowStTy :: Γ) _).eval
          (.cons xAtom (.cons sA ρ₀))) = (authM5StateToVal mst, xVal) := by
      simp only [Expr.eval, Expr.v0, Expr.v1, Env.get, hShadow.val_eq, hx]
      exact Prod.ext (projVal_embedVal _ _) (projVal_embedVal _ _)
    rw [hProj]
    have hLeg : (letV (.fst (.var .zero)) fun mstV => letV (.snd (.var (.succ .zero))) fun xV => step mstV xV :
        Comp pqxdhOps pqPrimIface [.prod authM5StateTy arg] RSM5).eval (.cons (authM5StateToVal mst, xVal) .nil) =
      Prod.map authRespToVal authM5StateToVal <$> stepAuthM5OtherPrim false S q mst := by
      simp only [letV, eval_letC, Expr.eval, Env.get]; exact hStepEval
    rw [hLeg]; exact (congrArg (embedVal RSM5 <$> ·) (embedPrim_map _ _)).trans (Functor.map_map _ _ _)
  refine (congrArg (fun m => (m >>= fun x => pure ((Expr.pair (.fst .v0) (.pair (.pair (.snd .v0) (.snd (.fst .v2)))
      (.snd .v2))).eval
    (.cons x (.cons xAtom (.cons sA ρ₀))))) >>= kA) hLift).trans ?_
  refine (bind_assoc _ _ _).trans ((bind_map_left _ _ _).trans ?_)
  refine bind_congr_of_forall_mem_support (embedPrim (stepAuthM5OtherPrim false S q mst)) fun pS hpS => ?_
  have hpS0 := mem_support_embedPrim _ hpS
  rcases stepAuthM5OtherPrim_online_bounded false q mst hNotRo hNotRt hShadow.lists hpS0 with ⟨hLists', _, _⟩
  have hCaches : pS.2.hyb.base.roCache = mst.hyb.base.roCache ∧ pS.2.hyb.base.rootRoCache = mst.hyb.base.rootRoCache := by
    unfold stepAuthM5OtherPrim at hpS0
    dsimp only at hpS0
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hpS0
    cases q with
    | roQuery sec => exact absurd rfl (hNotRo sec)
    | roRootQuery rk dh => exact absurd rfl (hNotRt rk dh)
    | _ =>
      dsimp only at hpS0; repeat' (first | split_ifs at hpS0 | split at hpS0)
      all_goals
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hpS0
        repeat (rcases hpS0 with ⟨_, _, hpS0⟩)
        subst_vars; exact ⟨rfl, rfl⟩
  have hShadow' : AuthM5ShadowInv cap (nOn + 1) nRo nRoot pS.2 (embedVal authM5StateTy (authM5StateToVal pS.2), sA.1.2) := by
    have hRoA : atomRoCache (embedVal authM5StateTy (authM5StateToVal pS.2)).1.1 = atomRoCache sA.1.1.1.1 := by
      rw [embedVal_authM5_roCache, hShadow.val_eq, embedVal_authM5_roCache, hCaches.1]
    have hRtA : atomRootRoCache (embedVal authM5StateTy (authM5StateToVal pS.2)).1.1 = atomRootRoCache sA.1.1.1.1 := by
      rw [embedVal_authM5_rootRoCache, hShadow.val_eq, embedVal_authM5_rootRoCache, hCaches.2]
    exact ⟨rfl, hLists', ⟨hRoA ▸ hShadow.ro_shadow.both_valid.ro_valid, hRtA ▸ hShadow.ro_shadow.both_valid.root_valid⟩,
      hRoA ▸ hShadow.ro_shadow.ro_nodup, hRtA ▸ hShadow.ro_shadow.root_nodup⟩
  simp only [pure_bind, Expr.eval, Expr.v0, Expr.v2, Prod.map, embedVal]
  exact hK _ pS (rdec_embed_authResp S q pS.1) hShadow' rfl

/-- Generic simulation lemma for `m5IntSendArmC`/`m5IntRecvArmC` (combines `liftM5Comp1` +
    `syncM5ShadowRespC` while threading arm-specific state `St`). -/
theorem m5IntOnlineArm_sim_bind {S : Setup} {arg : PT} {St β : Type}
    (cap nOn nRo nRoot nOn' nRo' nRoot' : ℕ)
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface
      [.prod (.prod authM5StateTy intArmStateTy) arg] RSIntArm)
    (t : AuthQuery S) (xAtom : (embedTy arg).denote) (sA : intShadowStTy.denote)
    (qAtom : (authCodec S).Q.denote)
    (mst : AuthM5State S) (armVal : intArmStateTy.denote) (xVal : arg.denote)
    (mS : OracleComp PrfHmacSimSpec (AuthResponse × St))
    (projMst : St → AuthM5State S) (encArm : St → intArmStateTy.denote)
    (hShadow : AuthM5ShadowInv cap nOn nRo nRoot mst sA.1)
    (hArm : sA.2 = embedVal intArmStateTy armVal)
    (hx : xAtom = embedVal arg xVal)
    (hEval : c.eval (.cons ((authM5StateToVal mst, armVal), xVal) .nil) =
      (fun r => ((authRespToVal r.1, authM5StateToVal (projMst r.2)), encArm r.2)) <$> mS)
    (hSup : ∀ pS ∈ support mS,
      AuthM5ListsBounded nOn' nRo' nRoot' (projMst pS.2) ∧
      CacheStepAtMostOne mst.hyb.base.roCache (projMst pS.2).hyb.base.roCache ∧
      CacheStepAtMostOne mst.hyb.base.rootRoCache (projMst pS.2).hyb.base.rootRoCache)
    (hRoCap : nRo' ≤ cap) (hRtCap : nRoot' ≤ cap)
    (kA : (authCodec S).R.denote × intShadowStTy.denote → OracleComp PrfHmacSimSpec β)
    (kS : AuthResponse × St → OracleComp PrfHmacSimSpec β)
    (hK : ∀ pA pS,
      pS ∈ support mS →
      (authCodec S).rdec t pA.1 = pS.1 →
      AuthM5ShadowInv cap nOn' nRo' nRoot' (projMst pS.2) pA.2.1 →
      pA.2.2 = embedVal intArmStateTy (encArm pS.2) →
      kA pA = kS pS) :
    ((Comp.bind (AuthM5KBase.liftM5Comp1 tlPrfHmac c (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0))
      (.bind (AuthM5KBase.syncM5ShadowRespC (I := pqPrfHmacIface) cap (.fst .v0) (.snd (.fst .v2)))
        (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v1)))))).eval
          (.cons xAtom (.cons sA (.cons qAtom .nil))) >>= kA) =
      (mS >>= kS) := by
  simp only [Comp.eval]
  have hLift : (AuthM5KBase.liftM5Comp1 tlPrfHmac c (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0)).eval
      (.cons xAtom (.cons sA (.cons qAtom .nil))) =
    (fun r => embedVal RSIntArm ((authRespToVal r.1, authM5StateToVal (projMst r.2)), encArm r.2)) <$> mS := by
    refine (liftM5Comp1_prfHmac_eval c _ _).trans ?_
    have hProj : projVal (.prod (.prod authM5StateTy intArmStateTy) arg)
        ((Expr.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0 : Expr pqAtomicOps [embedTy arg, intShadowStTy,
            (authCodec S).Q] _).eval
          (.cons xAtom (.cons sA (.cons qAtom .nil)))) = ((authM5StateToVal mst, armVal), xVal) := by
      simp only [Expr.eval, Expr.v0, Expr.v1, Env.get, hShadow.val_eq, hArm, hx]
      exact Prod.ext (Prod.ext (projVal_embedVal _ _) (projVal_embedVal _ _)) (projVal_embedVal _ _)
    rw [hProj, hEval]; exact Functor.map_map _ _ _
  refine (congrArg (fun m => (m >>= fun x =>
    (AuthM5KBase.syncM5ShadowRespC (I := pqPrfHmacIface) cap (.fst .v0) (.snd (.fst .v2))).eval
      (.cons x (.cons xAtom (.cons sA (.cons qAtom .nil)))) >>= fun y =>
    pure ((Expr.pair (.fst .v0) (.pair (.snd .v0) (.snd .v1))).eval
      (.cons y (.cons x (.cons xAtom (.cons sA (.cons qAtom .nil))))))) >>= kA) hLift).trans ?_
  refine (bind_assoc _ _ _).trans ((bind_map_left _ _ _).trans ?_)
  refine bind_congr_of_forall_mem_support mS fun pS hpS => ?_
  rcases hSup pS hpS with ⟨hLists', hRoS, hRtS⟩
  obtain ⟨_, hSync, hShadow'⟩ := syncM5ShadowRespC_eval_pure (I := pqPrfHmacIface) cap mst sA.1 pS.1 (projMst pS.2)
    (.fst .v0) (.snd (.fst .v2))
    (.cons (embedVal RSIntArm ((authRespToVal pS.1, authM5StateToVal (projMst pS.2)), encArm pS.2)) (.cons xAtom
        (.cons sA (.cons qAtom .nil))))
    hShadow.ro_shadow hShadow.val_eq rfl rfl hLists' hRoS hRtS hRoCap hRtCap
  refine (congrArg (fun m => (m >>= fun y =>
    pure ((Expr.pair (.fst .v0) (.pair (.snd .v0) (.snd .v1))).eval
      (.cons y (.cons (embedVal RSIntArm ((authRespToVal pS.1, authM5StateToVal (projMst pS.2)), encArm pS.2))
        (.cons xAtom (.cons sA (.cons qAtom .nil))))))) >>= kA) hSync).trans ?_
  refine (bind_assoc _ _ _).trans ((pure_bind _ _).trans ((pure_bind _ _).trans ?_))
  exact hK _ pS hpS (rdec_embed_authResp S t pS.1) hShadow' rfl

/-! ## Section 2: Branch-A Invariant and Support / Lookup Helpers -/

/-- Branch-A simulation invariant linking atomic state `sA` to `(aSt, prfSt)`. -/
structure IntArmAInv (S : Setup) (b : QueryBudget) (c : Fin 4 → ℕ) (jt : ℕ)
    (sA : intShadowStTy.denote) (sS : AuthM5MuAState S × PrfHmacMuState) : Prop where
  ctr         : AuthCounterInv b c
  shadow      : AuthM5ShadowInv (AuthKindFuels.ofBudget S b).K_cap (c 0) (c 0 + c 1) (c 0 + c 2)
                  sS.1.mst sA.1
  arm_eq      : sA.2 = embedVal intArmStateTy (.inl (armAStToVal jt sS.1 sS.2))
  sendKeys_le : sS.1.sendKeys.length ≤ c 0
  saltKeys_le : sS.1.saltKeys.length ≤ c 0
  mu_bnd      : MuBounded (c 0) sS.2

private theorem lookup_sendKeysToVal {S : Setup} (l : List (SessionId S × ℕ)) (sid : SessionId S)
    (f : (Ty.prod sessionIdTy .nat).denote → Bool) (hf : ∀ s idx, f (sessionIdToVal s, idx) = (s == sid)) :
    (sendKeysToVal l).find? f = (l.lookup sid).map (fun idx => (sessionIdToVal sid, idx)) := by
  induction l with
  | nil => rfl
  | cons p tl ih =>
    rcases p with ⟨s, idx⟩; simp only [sendKeysToVal, List.map_cons, List.find?_cons, List.lookup, hf]
    by_cases hs : s = sid
    · subst hs; simp
    · simp only [beq_false_of_ne hs, beq_false_of_ne (Ne.symm hs)]; exact ih

private theorem lookup_saltKeysToVal {S : Setup} (l : List ((SessionId S × List.Vector UInt8 32) × ℕ))
    (sid : SessionId S) (salt : List.Vector UInt8 32)
    (f : (Ty.prod (.prod sessionIdTy (B 32)) .nat).denote → Bool)
    (hf : ∀ s v32 idx, f ((sessionIdToVal s, v32.toList), idx) = ((s == sid) && (v32 == salt))) :
    (saltKeysToVal l).find? f = (l.lookup (sid, salt)).map (fun idx => ((sessionIdToVal sid, salt.toList), idx)) := by
  induction l with
  | nil => rfl
  | cons p tl ih =>
    rcases p with ⟨⟨s, v32⟩, idx⟩; simp only [saltKeysToVal, List.map_cons, List.find?_cons, List.lookup, hf]
    by_cases hPair : s = sid ∧ v32 = salt
    · rcases hPair with ⟨rfl, rfl⟩; simp
    · have hL : ((s == sid) && (v32 == salt)) = false := by
        cases hs : (s == sid) <;> cases hv : (v32 == salt) <;> try rfl
        exact absurd ⟨beq_iff_eq.mp hs, beq_iff_eq.mp hv⟩ hPair
      have hR : ((sid, salt) == (s, v32)) = false :=
        beq_eq_false_iff_ne.mpr fun h => hPair ⟨(Prod.mk.inj h).1.symm, (Prod.mk.inj h).2.symm⟩
      simp only [hL, hR]; exact ih

private theorem hmKeyP_support_props (i : ℕ) (st : PrfHmacMuState)
    {r : (ℕ × MessageKeys) × PrfHmacMuState} (hr : r ∈ support (hmKeyP i st)) :
    r.2.keys.length ≤ st.keys.length + 1 ∧ r.2.chal = st.chal ∧ r.2.pending = st.pending := by
  unfold hmKeyP at hr; cases hL : st.keys.lookup i <;> rw [hL] at hr
  · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr; rcases hr with ⟨_, _, rfl⟩; exact ⟨by simp, rfl, rfl⟩
  · rw [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨Nat.le_succ _, rfl, rfl⟩

private theorem hmEncPre_support_props (jt i : ℕ) (ad pt : Bytes) (st : PrfHmacMuState)
    {r : (Option Bytes × PrfHmacMuState) ⊕ HmEncCont} (hr : r ∈ support (hmEncPre jt i ad pt st)) :
    match r with
    | .inl (_, st') => st'.keys.length ≤ st.keys.length + 1 ∧ st'.chal.length ≤ st.chal.length + 1 ∧ st'.pending.length ≤ st.pending.length
    | .inr c => c.ad = ad ∧ c.st.keys.length ≤ st.keys.length + 1 ∧ c.st.chal = st.chal ∧ c.st.pending = st.pending := by
  unfold hmEncPre at hr; cases hL : st.chal.lookup i <;> rw [hL] at hr
  · simp only [mem_support_bind_iff] at hr; rcases hr with ⟨⟨⟨rk, mk⟩, st1⟩, h1, ct, _, hr⟩
    obtain ⟨hk1, hc1, hp1⟩ := hmKeyP_support_props i st h1; dsimp only at hk1 hc1 hp1
    split_ifs at hr
    · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr; rcases hr with ⟨_, _, rfl⟩; exact ⟨rfl, hk1, hc1, hp1⟩
    · rw [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨rfl, hk1, hc1, hp1⟩
    · rw [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨hk1, by simp [hc1], by simp [hp1]⟩
  · rw [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨Nat.le_succ _, Nat.le_succ _, le_refl _⟩

private theorem prfHmacMuStep_encOnce_eq (jt i : ℕ) (ad pt : Bytes) (st : PrfHmacMuState) :
    prfHmacMuStep jt (.encOnce i ad pt) st =
      embedPrim (spec := prfHmacSpec) (hmEncPre jt i ad pt st) >>= fun e =>
        match e with | Sum.inl res => pure res | Sum.inr c => c.post <$> c.tagQ := by
  simp only [prfHmacMuStep, hmEncPre]; rcases st.chal.lookup i with _ | v
  · dsimp only; rw [embedPrim_bind, prfHmacMuKey_eq, bind_assoc]
    refine bind_congr fun ⟨⟨r, mk⟩, st'⟩ => ?_
    rw [embedPrim_bind, bind_assoc]
    change (prfHmacPrimQ (.aeadEnc mk ad pt) >>= _) = (prfHmacPrimQ (.aeadEnc mk ad pt) >>= _)
    refine bind_congr fun ct => ?_
    by_cases hlt : r < jt
    · simp only [hlt.le, hlt, ↓reduceIte, prfHmacTagQ, embedPrim_bind, embedPrim_pure, bind_assoc, pure_bind,
          HmEncCont.tagQ, HmEncCont.post, HmEncCont.x0, map_pure]
      rfl
    · by_cases heq : r = jt
      · subst heq
        simp only [le_refl, hlt, ↓reduceIte, prfHmacTagQ, embedPrim_pure, pure_bind, HmEncCont.tagQ, HmEncCont.x0,
            map_eq_bind_pure_comp]
        rfl
      · simp only [show ¬(r ≤ jt) by omega, hlt, heq, ↓reduceIte, embedPrim_pure, pure_bind]
  · simp only [embedPrim_pure, pure_bind]

private theorem prfHmacMuStep_encOnce_bounded {n : ℕ} (jt i : ℕ) (ad pt : Bytes)
    (st : PrfHmacMuState) (hB : MuBounded n st) {r : Option Bytes × PrfHmacMuState}
    (hr : r ∈ support (prfHmacMuStep jt (.encOnce i ad pt) st)) : MuBounded (n + 1) r.2 := by
  rw [prfHmacMuStep_encOnce_eq, mem_support_bind_iff] at hr; rcases hr with ⟨e, he, hr⟩
  have hP := hmEncPre_support_props jt i ad pt st (mem_support_embedPrim _ he)
  cases e with
  | inl res =>
    simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr
    exact ⟨by have := hB.keys_le; omega, by have := hB.chal_le; omega, by have := hB.pending_le; omega⟩
  | inr c =>
    rcases hP with ⟨_, hk, hc, hp⟩
    simp only [map_eq_bind_pure_comp, mem_support_bind_iff, Function.comp_apply, support_pure,
        Set.mem_singleton_iff] at hr
    rcases hr with ⟨t, _, rfl⟩
    exact ⟨by dsimp only [HmEncCont.post]; have := hB.keys_le; omega,
      by simp [HmEncCont.post, hc]; have := hB.chal_le; omega,
      by simp only [HmEncCont.post, hp]; exact (List.length_filter_le _ _).trans (Nat.le_succ_of_le hB.pending_le)⟩

private theorem hmForgeP_bounded {n : ℕ} (jt i : ℕ) (ad ct : Bytes)
    (st : PrfHmacMuState) (hB : MuBounded n st) {r : Bool × PrfHmacMuState}
    (hr : r ∈ support (hmForgeP jt i ad ct st)) : MuBounded (n + 1) r.2 := by
  unfold hmForgeP at hr; split_ifs at hr
  · rw [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hB.mono (Nat.le_succ _)
  · rw [mem_support_bind_iff] at hr; rcases hr with ⟨⟨⟨rk, mk⟩, st1⟩, h1, hr⟩
    obtain ⟨hk1, hc1, hp1⟩ := hmKeyP_support_props i st h1; dsimp only at hk1 hc1 hp1 hr
    split_ifs at hr
    · rw [support_pure, Set.mem_singleton_iff] at hr; subst hr
      exact ⟨by dsimp only; have := hB.keys_le; omega, by dsimp only; rw [hc1]; exact Nat.le_succ_of_le hB.chal_le, by dsimp only; simp [hp1]; exact hB.pending_le⟩
    · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr; rcases hr with ⟨_, _, rfl⟩
      exact ⟨by dsimp only; have := hB.keys_le; omega, by dsimp only; rw [hc1]; exact Nat.le_succ_of_le hB.chal_le, by dsimp only; rw [hp1]; exact Nat.le_succ_of_le hB.pending_le⟩
    · rw [support_pure, Set.mem_singleton_iff] at hr; subst hr
      exact ⟨by dsimp only; have := hB.keys_le; omega, by dsimp only; rw [hc1]; exact Nat.le_succ_of_le hB.chal_le, by dsimp only; rw [hp1]; exact Nat.le_succ_of_le hB.pending_le⟩

/-! ## Section 3: Branch-A `pqxdhOps` Evaluation Lemmas -/

theorem m5IntASendTailC_eval {S : Setup} (K_on : ℕ) {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy) (aSt : Var Γ₃ armAStTy)
    [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] [h₃ : Ext Γ₃ Δ]
    (env : Env Δ) (jt : ℕ) (pv : PreparedAuthM5Send S) (muA : AuthM5MuAState S)
    (prfSt : PrfHmacMuState)
    (hp : Env.get env (h₁.wk p) = preparedM5SendToVal pv)
    (hm : Env.get env (h₂.wk mst) = authM5StateToVal muA.mst)
    (ha : Env.get env (h₃.wk aSt) = armAStToVal jt muA prfSt)
    (hMu : MuBounded K_on prfSt) :
    (m5IntASendTailC K_on p mst aSt (Δ := Δ)).eval env =
      (fun r : (AuthResponse × AuthM5MuAState S) × PrfHmacMuState =>
        ((authRespToVal r.1.1, authM5StateToVal r.1.2.mst), armAStToVal jt r.1.2 r.2)) <$>
      prfMuRun jt
        (if pv.isIdealSend then
          let mstPersisted : AuthM5State S :=
            { muA.mst with
              hyb := { muA.mst.hyb with
                base := { muA.mst.hyb.base with roCache := pv.roCache', rootRoCache := pv.rootRoCache' } } }
          unifMu sampleBytes32 >>= fun mkSeed =>
          unifMu sampleBytes32 >>= fun ck1_1 =>
          primMuQ (.spqrInitSend pv.drKey.pqrKey pv.spqrCoins) >>= fun sp? =>
          match sp? with
          | none => pure (.noneResp, { muA with mst := mstPersisted })
          | some (_pqrStA, spqrSalt?, pqRatchetMsg) =>
            let ad := firstMsgAD pv.uEntry.ikAPk pv.bundle.ikB pv.ephAPk pqRatchetMsg
            let idx := muA.nextKey
            encOnceMuQ idx ad pv.msgPlain >>= fun ct? =>
            match ct? with
            | none => pure (.noneResp, { muA with mst := mstPersisted })
            | some aeadCt =>
              let r := finishAuthM5SendNoP pv.sid pv.uEntry pv.peerPrincipal?
                pv.isFreshPeer true pv.bundle pv.m0 pv.m1 pv.ekASk pv.ekAPk pv.ss pv.kemCt
                pv.ephASk pv.ephAPk pv.spkHon pv.opkHon pv.pqspkHon pv.drKey pv.rk1 pv.ck1_0
                mkSeed ck1_1 spqrSalt? pqRatchetMsg dummyMsgKeysA ad aeadCt pv.msgPlain
                pv.roCache' pv.rootRoCache' muA.mst
              pure (r.1, {
                mst := r.2, sendKeys := (pv.sid, idx) :: muA.sendKeys,
                saltKeys := muA.saltKeys, nextKey := idx + 1 })
        else
          embedPrimMu (finishNonIdealSendPrim pv muA.mst) >>= fun (resp, mst') =>
          pure (resp, { muA with mst := mst' })) prfSt := by
  unfold m5IntASendTailC; simp only [Comp.eval, v, Expr.eval, hp, preparedM5SendToVal]
  cases hId : pv.isIdealSend with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, bindV, Comp.eval, liftPrimComp_prfHmac_eval]
    rw [finishNonIdealSendKC_eval p mst env pv muA.mst hp hm hId, prfMuRun_bind, prfMuRun_embedPrimMu, embedPrim_map,
        bind_map_left, map_bind]
    refine (bind_map_left _ _ _).trans (bind_congr fun r => ?_)
    simp only [Expr.eval, Ext.step_wk, Ext.refl_wk, Env.get_succ, Env.get_zero, ha, prfMuRun_pure, map_pure, Prod.map]
    rfl
  | true =>
    simp only [↓reduceIte, bindV, letV, caseOptV, caseSumV, eval_letC, Comp.eval, Expr.eval,
      sampleChal_prfHmac_bytes32_eval, liftPrimComp_prfHmac_eval, queryPrim_eval, evalPrimQ, evalPrimOp,
      pmsDrKey, pmsSpqrCoins, pmsKeys7, Ext.step_wk, Ext.refl_wk, Env.get_succ, Env.get_zero]
    rw [prfMuRun_bind, prfMuRun_unifMu, bind_map_left, map_bind]; refine bind_congr fun mkSeed => ?_
    rw [prfMuRun_bind, prfMuRun_unifMu, bind_map_left, map_bind]; refine bind_congr fun ck1_1 => ?_
    rw [prfMuRun_bind, prfMuRun_primMuQ, bind_map_left, map_bind]
    have hPqr : (env.get (h₁.wk p)).2.2.2.2.2.2.2.1.2.2 = pv.drKey.pqrKey := by simp [hp, preparedM5SendToVal, drKeyToVal, drKeyV]
    have hCoins : (env.get (h₁.wk p)).2.2.2.2.2.2.1.2.2.2.2.2.2 = pv.spqrCoins := by simp [hp, preparedM5SendToVal]
    rw [hPqr, hCoins]
    change (prfHmacPrimQ (.spqrInitSend pv.drKey.pqrKey pv.spqrCoins) >>= _) = (prfHmacPrimQ
        (.spqrInitSend pv.drKey.pqrKey pv.spqrCoins) >>= _)
    refine bind_congr fun sp? => ?_
    cases sp? with
    | none =>
      simp only [Expr.eval, aNone, authRespToVal, authRenc, ha, prfMuRun_pure, map_pure]
      rw [m5PersistPreparedSendE_eval (.var (.succ (.succ (.succ (h₂.wk mst))))) (.var (.succ (.succ (.succ
          (h₁.wk p))))) _ muA.mst pv
        (by simp [Expr.eval, Env.get_succ, hm]) (by simp [Expr.eval, Env.get_succ, hp])]; rfl
    | some sp =>
      rcases sp with ⟨pqrStA, spqrSalt?, pqMsg⟩
      set ad := firstMsgAD pv.uEntry.ikAPk pv.bundle.ikB pv.ephAPk pqMsg
      let ΔSp : List PT := .prod (B 32) (.prod (.opt (B 32)) (B authMaxWireLen)) ::
        .opt (.prod (B 32) (.prod (.opt (B 32)) (B authMaxWireLen))) :: B 32 :: B 32 :: Δ
      have hAd : (firstMsgADE (peIkAPk (pmsUEntry (.var (h₁.wk p).succ.succ.succ.succ)))
          (pkbIkB (pmsBundle (.var (h₁.wk p).succ.succ.succ.succ)))
          (pmsEphAPk (.var (h₁.wk p).succ.succ.succ.succ)) (.snd (.snd (.var .zero)))).eval
            ((.cons (pqrStA, (spqrSalt?, pqMsg)) (.cons (some (pqrStA, (spqrSalt?, pqMsg))) (.cons ck1_1 (.cons mkSeed env)))) : Env ΔSp) = ad := by
        simp only [firstMsgADE_eval, peIkAPk, pkbIkB, pmsUEntry, pmsBundle, pmsEphAPk, pmsKeys7,
          Expr.eval, Env.get_succ, Env.get_zero, hp, preparedM5SendToVal, principalEntryToVal, preKeyBundleToVal, bundleV, ad]
      simp only [hAd, ha, armAStToVal]
      rw [prfMuRun_bind, prfMuRun_encOnceMuQ, prfHmacMuStep_encOnce_eq, bind_assoc, map_bind,
        hmEncPreC_eval K_on _ _ jt muA.nextKey ad pv.msgPlain prfSt
          (by simp [Expr.eval, Env.get_succ, Env.get_zero, ha, hp, preparedM5SendToVal, armAStToVal]) hMu, embedPrim_map]
      refine (bind_map_left _ _ _).trans (bind_congr_of_forall_mem_support (embedPrim
          (hmEncPre jt muA.nextKey ad pv.msgPlain prfSt)) fun ep hep => ?_)
      have hEpP := hmEncPre_support_props jt muA.nextKey ad pv.msgPlain prfSt (mem_support_embedPrim _ hep)
      let ΔCt : List PT := .prod (.opt (B authMaxWireLen)) muStTy :: .sum (.prod (.opt
          (B authMaxWireLen)) muStTy) (.prod encContTy (.opt (B 32))) :: .nat :: B 8318 :: ΔSp
      have hNonePers : ∀ epVal (st' : PrfHmacMuState),
          (m5PersistPreparedSendE (.var (h₂.wk mst).succ.succ.succ.succ.succ.succ.succ.succ)
              (.var (h₁.wk p).succ.succ.succ.succ.succ.succ.succ.succ)).eval
              ((.cons (none, muStToVal st') (.cons epVal (.cons muA.nextKey (.cons ad
                (.cons (pqrStA, (spqrSalt?, pqMsg)) (.cons (some (pqrStA, (spqrSalt?, pqMsg))) (.cons ck1_1
                    (.cons mkSeed env)))))))) : Env ΔCt) =
          authM5StateToVal { muA.mst with hyb := { muA.mst.hyb with base := { muA.mst.hyb.base with roCache := pv.roCache', rootRoCache := pv.rootRoCache' } } } := fun _ _ =>
        m5PersistPreparedSendE_eval _ _ _ muA.mst pv (by simp [Expr.eval, Env.get_succ, hm]) (by simp [Expr.eval, Env.get_succ, hp])
      have hSomeFin : ∀ epVal (aeadCt : Bytes) (st' : PrfHmacMuState),
          (finishAuthM5SendNoPE (.var (h₁.wk p).succ.succ.succ.succ.succ.succ.succ.succ.succ)
              (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
              (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
              (.fst (.snd (.var (.succ (.succ (.succ (.succ (.succ .zero))))))))
              (.snd (.snd (.var (.succ (.succ (.succ (.succ (.succ .zero))))))))
              dummyMsgKeysE (.var (.succ (.succ (.succ (.succ .zero))))) (.var .zero)
              (pmsMsgPlain (.var (h₁.wk p).succ.succ.succ.succ.succ.succ.succ.succ.succ))
              (.var (h₂.wk mst).succ.succ.succ.succ.succ.succ.succ.succ.succ)).eval
              ((.cons aeadCt (.cons (some aeadCt, muStToVal st') (.cons epVal (.cons muA.nextKey (.cons ad
                (.cons (pqrStA, (spqrSalt?, pqMsg)) (.cons (some (pqrStA, (spqrSalt?, pqMsg))) (.cons ck1_1
                    (.cons mkSeed env))))))))) : Env (B authMaxWireLen :: ΔCt)) =
          (fun r => (authRespToVal r.1, authM5StateToVal r.2))
            (finishAuthM5SendNoP pv.sid pv.uEntry pv.peerPrincipal? pv.isFreshPeer true pv.bundle pv.m0 pv.m1 pv.ekASk pv.ekAPk pv.ss pv.kemCt
              pv.ephASk pv.ephAPk pv.spkHon pv.opkHon pv.pqspkHon pv.drKey pv.rk1 pv.ck1_0 mkSeed ck1_1 spqrSalt? pqMsg dummyMsgKeysA ad aeadCt pv.msgPlain
              pv.roCache' pv.rootRoCache' muA.mst) := fun _ _ _ => by
        rw [← hId]
        exact finishAuthM5SendNoPE_eval _ _ _ _ _ dummyMsgKeysE _ _ _ _ _
          pv mkSeed ck1_1 spqrSalt? pqMsg dummyMsgKeysA ad _ pv.msgPlain muA.mst
          (by simp [Expr.eval, Env.get_succ, hp]) rfl rfl rfl rfl rfl rfl rfl
          (by simp [Expr.eval, Env.get_succ, hp, preparedM5SendToVal]) (by simp [Expr.eval, Env.get_succ, hm])
      cases ep with
      | inl res =>
        simp only [encPreToVal, pure_bind]; rcases res with ⟨_ | aeadCt, st'⟩
        · simp only [aNone, authRespToVal, authRenc, Expr.eval, hNonePers, prfMuRun_pure, map_pure]; rfl
        · simp only [hSomeFin, hp, preparedM5SendToVal, sendKeysToVal, List.map_cons, prfMuRun_pure, map_pure]; rfl
      | inr c =>
        rcases hEpP with ⟨hCad, _, _, hCpend⟩; simp only [encPreToVal]
        have hPostEval : ∀ (optT : Option Bytes) (t : Bytes),
            (encPostC K_on (.pair (.fst (.var (.succ .zero))) (.var .zero))).eval
              ((.cons t (.cons (encContToVal c, optT) (.cons (.inr (encContToVal c, optT))
                (.cons muA.nextKey (.cons ad (.cons (pqrStA, (spqrSalt?, pqMsg)) (.cons (some (pqrStA, (spqrSalt?,
                    pqMsg))) (.cons ck1_1 (.cons mkSeed env))))))))) :
                Env (B 32 :: .prod encContTy (.opt (B 32)) :: .sum (.prod (.opt (B authMaxWireLen)) muStTy)
                    (.prod encContTy (.opt (B 32))) :: .nat :: B 8318 :: ΔSp)) =
              pure (Prod.map id muStToVal (c.post t)) := fun _ t =>
          encPostC_eval K_on _ _ c t (by simp [Expr.eval, Env.get_zero, Env.get_succ, encContToVal]) (hCpend ▸ hMu.pending_le)
        cases hTag : c.tag with
        | none =>
          simp only [HmEncCont.tagQ, HmEncCont.x0, hTag, queryHmacEval_eval, macInputE_eval,
            Expr.eval, Env.get_zero, Env.get_succ, encContToVal, hCad, map_eq_bind_pure_comp]
          refine (bind_assoc _ _ _).trans ((bind_congr fun t => ?_).trans
            ((bind_congr fun _ => (pure_bind _ _).symm).trans ((bind_assoc _ _ _).symm.trans (bind_assoc _ _ _).symm)))
          have hP0 := hPostEval none t; simp only [encContToVal, hCad] at hP0
          refine (congrArg (· >>= _) ((congrArg embedPrim hP0).trans
              (embedPrim_pure _))).trans ((pure_bind _ _).trans ?_)
          dsimp only [Prod.map, id, Function.comp_apply]
          cases hP1 : (c.post t).1 with
          | none => simp only [aNone, authRespToVal, authRenc, Expr.eval, hNonePers, prfMuRun_pure]; rfl
          | some _ => simp only [hSomeFin, hp, preparedM5SendToVal, sendKeysToVal, prfMuRun_pure]; rfl
        | some t =>
          simp only [HmEncCont.tagQ, hTag, map_pure, pure_bind]
          refine (congrArg (· >>= _) ((pure_bind _ _).trans ((congrArg embedPrim (hPostEval (some t) t)).trans
              (embedPrim_pure _)))).trans ((pure_bind _ _).trans ?_)
          dsimp only [Prod.map, id]
          cases hP1 : (c.post t).1 with
          | none => simp only [aNone, authRespToVal, authRenc, Expr.eval, hNonePers, prfMuRun_pure, map_pure]; rfl
          | some _ => simp only [hSomeFin, hp, preparedM5SendToVal, sendKeysToVal, List.map_cons, prfMuRun_pure, map_pure]; rfl

theorem m5IntARecvSchedC_eval {S : Setup} (K_on K_ro : ℕ) {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (p : Var Γ₂ preparedM5RecvTy) (aSt : Var Γ₃ armAStTy)
    [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] [h₃ : Ext Γ₃ Δ]
    (env : Env Δ) (jt : ℕ) (muA : AuthM5MuAState S) (prfSt : PrfHmacMuState)
    (pv : PreparedAuthM5Recv S)
    (hm : Env.get env (h₁.wk mst) = authM5StateToVal muA.mst)
    (hp : Env.get env (h₂.wk p) = preparedM5RecvToVal pv)
    (ha : Env.get env (h₃.wk aSt) = armAStToVal jt muA prfSt)
    (hRo : pv.hstDec.base.roCache.length ≤ K_ro) (hRt : pv.hstDec.base.rootRoCache.length ≤ K_ro)
    (hIrc : muA.mst.idealRootCache.length ≤ K_on) (hSk : muA.sendKeys.length ≤ K_on)
    (hSa : muA.saltKeys.length ≤ K_on) (hMu : MuBounded K_on prfSt) :
    embedPrim (spec := prfHmacSpec) ((m5IntARecvSchedC K_on K_ro mst p aSt (Δ := Δ)).eval env) =
      (fun r : (AuthM5RecvScheduleRes S × List ((SessionId S × List.Vector UInt8 32) × ℕ) × ℕ) × PrfHmacMuState =>
        (m5RecvSchedResToVal r.1.1, armAStToVal jt { muA with saltKeys := r.1.2.1, nextKey := r.1.2.2 } r.2)) <$>
      prfMuRun jt (evalAuthM5MonARecvScheduleMuPrim muA pv) prfSt := by
  unfold m5IntARecvSchedC evalAuthM5MonARecvScheduleMuPrim
  simp only [letV, caseOptV, eval_letC, Comp.eval, ahsBase, pmrHstDec, pmrMatched?,
    v, Expr.eval, Ext.step_wk, Env.get_succ, hp, preparedM5RecvToVal, authHybridStateToVal]
  cases hM : pv.matchedSess? with
  | none =>
    simp only [Option.map_none, bindV, Comp.eval, embedPrim_bind, prfMuRun_bind, prfMuRun_unifMu, bind_map_left,
        map_bind]
    have hSec : (pmrSecrets (.var (Ext.wk p).succ)).eval ((.cons (authStateToVal pv.hstDec.base) env) : Env (authStateTy :: Δ)) = pv.secrets := by
      simp [Expr.eval, Env.get_succ, hp, preparedM5RecvToVal]
    rw [hkdfRoC_eval S K_ro (.zero : Var (authStateTy :: Δ) authStateTy)
      (pmrSecrets (.var (Ext.wk p).succ)) (.cons
          (authStateToVal pv.hstDec.base) env) pv.hstDec.base rfl hRo, hSec, embedPrim_map, bind_map_left]
    change (prfHmacUnif (evalHkdfRoPure pv.hstDec.base.roCache pv.secrets) >>= _) = (prfHmacUnif
        (evalHkdfRoPure pv.hstDec.base.roCache pv.secrets) >>= _)
    refine bind_congr fun rDr => ?_
    let ΔDr : List PT := .prod drKeyTy (.list (.prod (B 192) drKeyTy)) :: authStateTy :: Δ
    let envDr : Env ΔDr := .cons (Prod.map drKeyToVal (List.map (Prod.map id drKeyToVal)) rDr) (.cons (authStateToVal pv.hstDec.base) env)
    have hRkE : (Expr.fst (Expr.fst (.var (.zero : Var ΔDr _))) : Expr pqxdhOps ΔDr (B 32)).eval envDr = rDr.1.rootKey := by
      simp [envDr, Expr.eval, Env.get_zero, drKeyToVal, drKeyV]
    have hDhE : (pmrDhR (.var (Ext.wk p).succ.succ)).eval envDr = pv.dhRatchet := by simp [envDr, Expr.eval, Env.get_succ, hp, preparedM5RecvToVal]
    simp only [Ext.refl_wk]
    have hRoot := rootRoC_eval S K_ro (.zero : Var (authStateTy :: Δ) authStateTy) (.fst (.fst (.var
        (.zero : Var ΔDr _)))) (pmrDhR (.var (Ext.wk p).succ.succ)) envDr pv.hstDec.base rfl hRt
    rw [hRkE, hDhE] at hRoot; dsimp only [envDr] at hRoot; rw [hRoot]
    change (prfHmacUnif (evalRootKdfRoPure pv.hstDec.base.rootRoCache rDr.1.rootKey pv.dhRatchet) >>= _) =
      (prfHmacUnif (evalRootKdfRoPure pv.hstDec.base.rootRoCache rDr.1.rootKey pv.dhRatchet) >>= _)
    refine bind_congr fun rRk => ?_
    simp only [Expr.eval, Env.get_succ, hp, preparedM5RecvToVal]
    cases hUnc : pv.isUncorruptedHonestSender with
    | true => simp only [↓reduceIte, Env.get_zero, hm, ha, authM5StateToVal, embedPrim_pure, prfMuRun_pure, map_pure, m5RecvSchedResToVal]; rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, embedPrim_bind, prfMuRun_bind, prfMuRun_embedPrimMu, bind_map_left,
          map_bind]
      rw [evalCorruptedTailKC_eval _ _ _ _ _ _ _ rDr.1 rRk.1.1 rRk.1.2 pv rfl rfl rfl
        (by simp [Expr.eval, Env.get_succ, hp, preparedM5RecvToVal])
        (by simp [pkmPqRatchetMsg, pmrMsg, Expr.eval, Env.get_succ, hp, preparedM5RecvToVal, preKeyMsgToVal, preKeyMsgV])
        (by simp [pkmAeadCt, pmrMsg, Expr.eval, Env.get_succ, hp, preparedM5RecvToVal, preKeyMsgToVal, preKeyMsgV]),
        embedPrim_map, bind_map_left]
      refine bind_congr fun opt => ?_
      simp only [Env.get_zero, hm, ha, authM5StateToVal, embedPrim_pure, prfMuRun_pure, map_pure, m5RecvSchedResToVal]
      cases opt <;> rfl
  | some s =>
    simp only [Option.map_some]; cases hEph : pv.sameEph with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, bindV, Comp.eval, embedPrim_bind, prfMuRun_bind, prfMuRun_unifMu,
          bind_map_left, map_bind]
      rw [evalIdealRootCacheKC_eval K_on _ _ _ _ muA.mst.idealRootCache s.sid pv.dhRatchet
        (by simp [Expr.eval, Env.get_succ, hm, authM5StateToVal])
        (by simp [iasSid, Expr.eval, Env.get_zero, idealAuthSessionToVal])
        (by simp [Expr.eval, Env.get_succ, hp, preparedM5RecvToVal]) hIrc, embedPrim_map, bind_map_left]
      change (prfHmacUnif (evalIdealRootCache muA.mst.idealRootCache s.sid pv.dhRatchet) >>= _) =
        (prfHmacUnif (evalIdealRootCache muA.mst.idealRootCache s.sid pv.dhRatchet) >>= _)
      refine bind_congr fun _ => ?_
      simp only [Expr.eval, Env.get_succ, asRoCache, asRootRoCache, hm, ha, authM5StateToVal, authStateToVal,
          embedPrim_pure, prfMuRun_pure, map_pure, m5RecvSchedResToVal]
      rfl
    | true =>
      simp only [↓reduceIte, bindV, Comp.eval, queryPrim_eval, evalPrimQ, evalPrimOp,
        iasDrKey, pkmPqRatchetMsg, pmrMsg, Expr.eval, Ext.refl_wk, Env.get_succ, Env.get_zero,
        idealAuthSessionToVal, drKeyToVal, drKeyV, embedPrim_bind, prfMuRun_bind, map_bind]
      rw [prfMuRun_primMuQ, bind_map_left]
      have hPq : (env.get (h₂.wk p)).2.2.2.2.2.2.1.2.2.1 = pv.msg.pqRatchetMsg := by simp [hp, preparedM5RecvToVal, preKeyMsgToVal, preKeyMsgV]
      rw [hPq]
      change (prfHmacPrimQ (.spqrInitRecv s.drKey.pqrKey pv.msg.pqRatchetMsg) >>= _) = (prfHmacPrimQ
          (.spqrInitRecv s.drKey.pqrKey pv.msg.pqRatchetMsg) >>= _)
      refine bind_congr fun sp? => ?_
      cases sp? with
      | none =>
        simp only [Expr.eval, Env.get_succ, Env.get_zero, asRoCache, asRootRoCache, hm, ha, authM5StateToVal,
            authStateToVal, embedPrim_pure, prfMuRun_pure, map_pure, m5RecvSchedResToVal]
        rfl
      | some sp =>
        rcases sp with ⟨pqrStB, spqrSalt?⟩
        let ΔSp : List PT := .prod (B 32) (.opt (B 32)) :: .opt (.prod (B 32) (.opt (B 32))) :: idealAuthSessionTy :: authStateTy :: Δ
        let envSp : Env ΔSp := .cons (pqrStB, spqrSalt?) (.cons (some (pqrStB, spqrSalt?)) (.cons (idealAuthSessionToVal s) (.cons (authStateToVal pv.hstDec.base) env)))
        have hSaltEq : (sameSaltKeyE (.snd (.var .zero)) (iasSpqrSalt? (.var (.succ (.succ .zero))))).eval envSp = sameSaltKey spqrSalt? s.spqrSalt? := by
          rw [sameSaltKeyE_eval]; simp [envSp, iasSpqrSalt?, Expr.eval, Env.get_zero, Env.get_succ, idealAuthSessionToVal]
        have hAdEq : (bytesBeq 8318 (pmrAd (v p)) (iasAd (.var (.succ (.succ .zero))))).eval envSp = (pv.ad == s.ad) := by
          rw [bytesBeq_eval]; simp [envSp, iasAd, v, Expr.eval, Ext.step_wk, Env.get_succ, hp, preparedM5RecvToVal, idealAuthSessionToVal]
        have hCtEq : (bytesBeq authMaxWireLen (pkmAeadCt (pmrMsg (v p))) (iasAeadCt (.var (.succ (.succ .zero))))).eval envSp = (pv.msg.aeadCt == s.aeadCt) := by
          rw [bytesBeq_eval]; simp [envSp, pkmAeadCt, pmrMsg, iasAeadCt, v, Expr.eval, Ext.step_wk, Env.get_succ, hp, preparedM5RecvToVal, preKeyMsgToVal, preKeyMsgV, idealAuthSessionToVal]
        simp only [envSp, v, Ext.step_wk, idealAuthSessionToVal, drKeyToVal, drKeyV] at hSaltEq hAdEq hCtEq
        simp only [hSaltEq, hAdEq, hCtEq]
        by_cases hSame : sameSaltKey spqrSalt? s.spqrSalt? = true
        · simp only [hSame, Bool.true_and, ↓reduceIte]
          by_cases hMatch : (pv.ad == s.ad && pv.msg.aeadCt == s.aeadCt) = true
          · simp only [hMatch, ↓reduceIte, Expr.eval, Env.get_succ, Env.get_zero, asRoCache, asRootRoCache, hm, ha,
                authM5StateToVal, authStateToVal, embedPrim_pure, prfMuRun_pure, map_pure, m5RecvSchedResToVal]
            rfl
          · have hTakeSk : (sendKeysToVal muA.sendKeys).take K_on = sendKeysToVal muA.sendKeys := List.take_of_length_le (by simpa [sendKeysToVal] using hSk)
            simp only [Bool.eq_false_iff.mpr hMatch, Bool.false_eq_true, ↓reduceIte, eval_letC, eCaseOpt, eFind,
                armASendKeys, armASaltKeys, armANextKey, iasSid, Expr.eval, Env.get_succ, Env.get_zero, hSaltEq, hSame, ha, armAStToVal, hTakeSk]
            have hFindSk : (sendKeysToVal muA.sendKeys).find? (fun e => (sidEq (.fst (.var .zero)) (.fst (.var (.succ
                (.succ (.succ .zero)))))).eval (.cons e envSp)) =
                (muA.sendKeys.lookup s.sid).map (fun idx => (sessionIdToVal s.sid, idx)) :=
              lookup_sendKeysToVal muA.sendKeys s.sid _ fun s' idx =>
                sidEq_eval (.fst (.var .zero)) (.fst (.var (.succ (.succ (.succ .zero)))))
                  ((.cons (sessionIdToVal s', idx) envSp) : Env (.prod sessionIdTy .nat :: ΔSp)) s' s.sid rfl
                  (by simp only [envSp, Expr.eval, Env.get_succ, Env.get_zero, idealAuthSessionToVal])
            simp only [envSp, idealAuthSessionToVal, drKeyToVal, drKeyV] at hFindSk; rw [hFindSk]
            cases muA.sendKeys.lookup s.sid with
            | none => simp only [Option.map_none, Comp.eval, Expr.eval, Env.get_succ, Env.get_zero, asRoCache, asRootRoCache, hm, ha, authM5StateToVal, authStateToVal, prfMuRun_pure, map_pure, m5RecvSchedResToVal]; rfl
            | some idx =>
              simp only [Option.map_some, Comp.eval, Expr.eval, Env.get_zero, embedPrim_bind, prfMuRun_bind,
                  prfMuRun_tryForgeMuQ, prfHmacMuStep_tryForge, map_bind]
              rw [hmForgeC_eval K_on _ _ jt idx pv.ad pv.msg.aeadCt prfSt
                (by simp [pkmAeadCt, Expr.eval, Env.get_succ, Env.get_zero, ha, hp, preparedM5RecvToVal, armAStToVal, preKeyMsgToVal, preKeyMsgV]) hMu,
                embedPrim_map, bind_map_left]
              refine bind_congr fun _ => ?_
              simp only [Expr.eval, Env.get_succ, Env.get_zero, asRoCache, asRootRoCache, hm, ha, authM5StateToVal,
                  authStateToVal, armAStToVal, embedPrim_pure, prfMuRun_pure, map_pure, m5RecvSchedResToVal]
              rfl
        · have hTakeSa : (saltKeysToVal muA.saltKeys).take K_on = saltKeysToVal muA.saltKeys := List.take_of_length_le (by simpa [saltKeysToVal] using hSa)
          simp only [Bool.eq_false_iff.mpr hSame, Bool.false_and, Bool.false_eq_true, ↓reduceIte, eval_letC, eLet,
              eCaseOpt, eFind, armASaltKeys, armANextKey, iasSid, Expr.eval, Env.get_succ, Env.get_zero, hSaltEq, ha, armAStToVal, saltBytesE_eval, bytesBeq_eval, hTakeSa]
          let envSa : Env (B 32 :: ΔSp) := .cons (effectiveHkdfSaltBytes spqrSalt?).toList envSp
          have hFindSa : (saltKeysToVal muA.saltKeys).find? (fun e =>
              (sidEq (.fst (.fst (.var .zero))) (.fst (.var (.succ (.succ (.succ (.succ .zero))))))).eval (.cons e envSa) && (e.1.2 == (effectiveHkdfSaltBytes spqrSalt?).toList)) =
              (muA.saltKeys.lookup (s.sid, effectiveHkdfSaltBytes spqrSalt?)).map (fun idx => ((sessionIdToVal s.sid, (effectiveHkdfSaltBytes spqrSalt?).toList), idx)) := by
            refine lookup_saltKeysToVal muA.saltKeys s.sid (effectiveHkdfSaltBytes spqrSalt?) _ fun s' v32 idx => ?_
            rw [sidEq_eval (.fst (.fst (.var .zero))) (.fst (.var (.succ (.succ (.succ (.succ .zero))))))
              ((.cons ((sessionIdToVal s', v32.toList), idx) envSa) : Env (.prod (.prod sessionIdTy
                  (B 32)) .nat :: B 32 :: ΔSp)) s' s.sid rfl
              (by simp only [envSa, envSp, Expr.eval, Env.get_succ, Env.get_zero, idealAuthSessionToVal])]
            congr 1; cases h : (v32 == effectiveHkdfSaltBytes spqrSalt?)
            · simp only [beq_eq_false_iff_ne] at h ⊢; exact fun hL => h (List.Vector.eq v32 _ hL)
            · simp only [beq_iff_eq] at h ⊢; rw [h]
          simp only [envSa, envSp, idealAuthSessionToVal, drKeyToVal, drKeyV] at hFindSa; rw [hFindSa]
          cases muA.saltKeys.lookup (s.sid, effectiveHkdfSaltBytes spqrSalt?) with
          | none =>
            simp only [Option.map_none, Comp.eval, Expr.eval, Env.get_zero, embedPrim_bind, prfMuRun_bind,
                prfMuRun_tryForgeMuQ, prfHmacMuStep_tryForge, map_bind]
            rw [hmForgeC_eval K_on _ _ jt muA.nextKey pv.ad pv.msg.aeadCt prfSt
              (by simp [pkmAeadCt, Expr.eval, Env.get_succ, Env.get_zero, ha, hp, preparedM5RecvToVal, armAStToVal, preKeyMsgToVal, preKeyMsgV]) hMu,
              embedPrim_map, bind_map_left]
            refine bind_congr fun _ => ?_
            simp only [Expr.eval, Env.get_succ, Env.get_zero, asRoCache, asRootRoCache, hm, ha, authM5StateToVal,
                authStateToVal, armAStToVal, saltKeysToVal, List.map_cons, embedPrim_pure, prfMuRun_pure, map_pure, m5RecvSchedResToVal]
            rfl
          | some idx =>
            simp only [Option.map_some, Comp.eval, Expr.eval, Env.get_zero, embedPrim_bind, prfMuRun_bind,
                prfMuRun_tryForgeMuQ, prfHmacMuStep_tryForge, map_bind]
            rw [hmForgeC_eval K_on _ _ jt idx pv.ad pv.msg.aeadCt prfSt
              (by simp [pkmAeadCt, Expr.eval, Env.get_succ, Env.get_zero, ha, hp, preparedM5RecvToVal, armAStToVal, preKeyMsgToVal, preKeyMsgV]) hMu,
              embedPrim_map, bind_map_left]
            refine bind_congr fun _ => ?_
            simp only [Expr.eval, Env.get_succ, Env.get_zero, asRoCache, asRootRoCache, hm, ha, authM5StateToVal,
                authStateToVal, armAStToVal, embedPrim_pure, prfMuRun_pure, map_pure, m5RecvSchedResToVal]
            rfl

theorem m5IntAFinishC_eval {S : Setup} (K_on : ℕ) {Δ : List PT}
    (aSt : Expr pqxdhOps Δ armAStTy) (env : Env Δ)
    (jt : ℕ) (muA : AuthM5MuAState S) (prfSt : PrfHmacMuState)
    (ha : aSt.eval env = armAStToVal jt muA prfSt) (hP : prfSt.pending.length ≤ K_on) :
    (m5IntAFinishC K_on aSt).eval env =
      (prfHmacFinish jt prfSt.pending (prfSt.pending.map (fun e => (e.1, e.2.1))).dedup >>= fun hit =>
        pure (prfSt.bad || hit)) := by
  have hT : prfSt.pending.take K_on = prfSt.pending := List.take_of_length_le hP
  have hL : (prfSt.pending.map fun e => (e.1, e.2.1)).length ≤ K_on := by simpa using hP
  have hT2 : (prfSt.pending.map fun e => (e.1, e.2.1)).take K_on = prfSt.pending.map fun e => (e.1, e.2.1) :=
    List.take_of_length_le hL
  have hDL : (prfSt.pending.map fun e => (e.1, e.2.1)).dedup.length ≤ K_on := (List.dedup_sublist _).length_le.trans hL
  simp only [m5IntAFinishC, letV, bindV, mapMV, dedupE, eMap, eAny, eval_letC, armAJt, armAMuSt, muPend, muBad, v,
    natEq_eval, natLt_expr_eval, bytesBeq_eval, boolOr_eval, Comp.eval, Expr.eval,
    Ext.step_wk, Ext.refl_wk, Env.get_succ, Env.get_zero, ha, armAStToVal, muStToVal, hT, hT2]
  rw [foldr_dedup_eq K_on _ hL, List.take_of_length_le hDL]
  refine mapML_finish jt prfSt.pending _ (fun p => ?_) _ (fun hit => pure (prfSt.bad || hit)) K_on hDL
  by_cases hlt : p.1 < jt <;>
    simp [hlt, queryHmacEval_eval, prfHmacTagQ, prfHmacPendingHit, pendHitE, eAny, natEq_eval, bytesBeq_eval, bytesTake_eval, v, Expr.eval, hT, map_eq_bind_pure_comp] <;> rfl

/-! ## Section 4: Branch-A Support Bounds & Full Handler Simulation -/

private abbrev muASendBody {S : Setup} (sid : SessionId S) (u : Fin S.N_id)
    (bu : PreKeyBundleInput) (m0 m1 : Bytes) (muA : AuthM5MuAState S) :
    OracleComp AeadMuIntSimSpec (AuthResponse × AuthM5MuAState S) :=
  embedPrimMu (prepareAuthM5SendPrim false false S sid u bu m0 m1 muA.mst) >>= fun p? =>
  match p? with
  | none => pure (.noneResp, muA)
  | some p =>
    if p.isIdealSend then
      let mstPersisted : AuthM5State S :=
        { muA.mst with hyb := { muA.mst.hyb with base := { muA.mst.hyb.base with roCache := p.roCache', rootRoCache := p.rootRoCache' } } }
      unifMu sampleBytes32 >>= fun mkSeed => unifMu sampleBytes32 >>= fun ck1_1 =>
      primMuQ (.spqrInitSend p.drKey.pqrKey p.spqrCoins) >>= fun sp? =>
      match sp? with
      | none => pure (.noneResp, { muA with mst := mstPersisted })
      | some (_pqrStA, spqrSalt?, pqRatchetMsg) =>
        let ad := firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg
        let idx := muA.nextKey
        encOnceMuQ idx ad p.msgPlain >>= fun ct? =>
        match ct? with
        | none => pure (.noneResp, { muA with mst := mstPersisted })
        | some aeadCt =>
          let r := finishAuthM5SendNoP p.sid p.uEntry p.peerPrincipal? p.isFreshPeer true p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt
            p.ephASk p.ephAPk p.spkHon p.opkHon p.pqspkHon p.drKey p.rk1 p.ck1_0 mkSeed ck1_1 spqrSalt? pqRatchetMsg dummyMsgKeysA ad aeadCt p.msgPlain
            p.roCache' p.rootRoCache' muA.mst
          pure (r.1, { mst := r.2, sendKeys := (p.sid, idx) :: muA.sendKeys, saltKeys := muA.saltKeys, nextKey := idx + 1 })
    else
      embedPrimMu (finishNonIdealSendPrim p muA.mst) >>= fun (resp, mst') => pure (resp, { muA with mst := mst' })

private abbrev muARecvBody {S : Setup} (muA : AuthM5MuAState S)
    (prepPrim : OracleComp PrimBaseSpec (Option (PreparedAuthM5Recv S))) :
    OracleComp AeadMuIntSimSpec (AuthResponse × AuthM5MuAState S) :=
  embedPrimMu prepPrim >>= fun p? =>
  match p? with
  | none => pure (.noneResp, muA)
  | some p =>
    evalAuthM5MonARecvScheduleMuPrim muA p >>= fun (schedRes, saltKeys', nextKey') =>
    embedPrimMu (p.tag.finishPrim false schedRes) >>= fun (resp, mst') =>
    pure (resp, { mst := mst', sendKeys := muA.sendKeys, saltKeys := saltKeys', nextKey := nextKey' })

private theorem fuseStep_muA_send_bounded {S : Setup} {nOn nRo nRoot : ℕ}
    (jt : ℕ) (sid : SessionId S) (u : Fin S.N_id) (bu : PreKeyBundleInput) (m0 m1 : Bytes)
    (muA : AuthM5MuAState S) (prfSt : PrfHmacMuState)
    (hB : AuthM5ListsBounded nOn nRo nRoot muA.mst)
    (hSk : muA.sendKeys.length ≤ nOn) (hSa : muA.saltKeys.length ≤ nOn) (hMu : MuBounded nOn prfSt)
    {r : AuthResponse × (AuthM5MuAState S × PrfHmacMuState)}
    (hr : r ∈ support ((fun p => (p.1.1, (p.1.2, p.2))) <$> prfMuRun jt (muASendBody sid u bu m0 m1 muA) prfSt)) :
    AuthM5ListsBounded (nOn + 1) (nRo + 1) (nRoot + 1) r.2.1.mst ∧
    CacheStepAtMostOne muA.mst.hyb.base.roCache r.2.1.mst.hyb.base.roCache ∧
    CacheStepAtMostOne muA.mst.hyb.base.rootRoCache r.2.1.mst.hyb.base.rootRoCache ∧
    r.2.1.sendKeys.length ≤ nOn + 1 ∧ r.2.1.saltKeys.length ≤ nOn + 1 ∧ MuBounded (nOn + 1) r.2.2 := by
  rw [prfMuRun_bind, prfMuRun_embedPrimMu, bind_map_left, map_bind, mem_support_bind_iff] at hr
  rcases hr with ⟨p?, hp?, hr⟩; have hp0 := mem_support_embedPrim _ hp?
  cases p? with
  | none =>
    simp only [prfMuRun_pure, map_pure, support_pure, Set.mem_singleton_iff] at hr; subst hr
    exact ⟨hB.mono (Nat.le_succ _) (Nat.le_succ _) (Nat.le_succ _), Or.inl rfl, Or.inl rfl, Nat.le_succ_of_le hSk,
        Nat.le_succ_of_le hSa, hMu.mono (Nat.le_succ _)⟩
  | some p =>
    obtain ⟨hRoS, hRtS⟩ := prepareAuthM5SendPrim_cacheStep false false sid u bu m0 m1 muA.mst hp0
    have hRo' : p.roCache'.length ≤ nRo + 1 := Nat.le_trans hRoS.length_le (Nat.add_le_add_right hB.roCache_le 1)
    have hRt' : p.rootRoCache'.length ≤ nRoot + 1 := Nat.le_trans hRtS.length_le (Nat.add_le_add_right hB.rootRoCache_le 1)
    cases hId : p.isIdealSend with
    | true =>
      dsimp only at hr; simp only [hId, ↓reduceIte] at hr
      rw [prfMuRun_bind, prfMuRun_unifMu, bind_map_left, map_bind, mem_support_bind_iff] at hr; rcases hr with ⟨_, _, hr⟩
      rw [prfMuRun_bind, prfMuRun_unifMu, bind_map_left, map_bind, mem_support_bind_iff] at hr; rcases hr with ⟨_, _, hr⟩
      rw [prfMuRun_bind, prfMuRun_primMuQ, bind_map_left, map_bind, mem_support_bind_iff] at hr; rcases hr with ⟨sp?, _, hr⟩
      cases sp? with
      | none =>
        simp only [prfMuRun_pure, map_pure, support_pure, Set.mem_singleton_iff] at hr; subst hr
        exact ⟨(hB.withCaches hRo' hRt').mono (Nat.le_succ _) (le_refl _) (le_refl _), hRoS, hRtS,
            Nat.le_succ_of_le hSk, Nat.le_succ_of_le hSa, hMu.mono (Nat.le_succ _)⟩
      | some sp =>
        rcases sp with ⟨_, _, _⟩; rw [prfMuRun_bind, prfMuRun_encOnceMuQ, map_bind, mem_support_bind_iff] at hr
        rcases hr with ⟨⟨ct?, prfSt'⟩, hEnc, hr⟩
        have hMu' := prfHmacMuStep_encOnce_bounded jt muA.nextKey _ p.msgPlain prfSt hMu hEnc
        cases ct? with
        | none =>
          simp only [prfMuRun_pure, map_pure, support_pure, Set.mem_singleton_iff] at hr; subst hr
          exact ⟨(hB.withCaches hRo' hRt').mono (Nat.le_succ _) (le_refl _) (le_refl _), hRoS, hRtS,
              Nat.le_succ_of_le hSk, Nat.le_succ_of_le hSa, hMu'⟩
        | some aeadCt =>
          simp only [prfMuRun_pure, map_pure, support_pure, Set.mem_singleton_iff] at hr; subst hr
          exact ⟨finishAuthM5SendNoP_bounded _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hB hRo' hRt',
            by unfold finishAuthM5SendNoP; cases p.peerPrincipal?.isSome <;> exact hRoS,
            by unfold finishAuthM5SendNoP; cases p.peerPrincipal?.isSome <;> exact hRtS,
            Nat.succ_le_succ hSk, Nat.le_succ_of_le hSa, hMu'⟩
    | false =>
      dsimp only at hr; simp only [hId, Bool.false_eq_true, ↓reduceIte] at hr
      rw [prfMuRun_bind, prfMuRun_embedPrimMu, bind_map_left, map_bind, mem_support_bind_iff] at hr
      rcases hr with ⟨⟨_, _⟩, hNon, hr⟩
      obtain ⟨hL', hRo', hRt'⟩ := finishNonIdealSendPrim_bounded p muA.mst hB hRoS hRtS (mem_support_embedPrim _ hNon)
      simp only [prfMuRun_pure, map_pure, support_pure, Set.mem_singleton_iff] at hr; subst hr
      exact ⟨hL', hRo', hRt', Nat.le_succ_of_le hSk, Nat.le_succ_of_le hSa, hMu.mono (Nat.le_succ _)⟩

private theorem evalAuthM5MonARecvScheduleMuPrim_bounded {S : Setup} {nOn nRo nRoot : ℕ}
    (jt : ℕ) (muA : AuthM5MuAState S) (prfSt : PrfHmacMuState) (p : PreparedAuthM5Recv S)
    (hB : AuthM5ListsBounded nOn nRo nRoot muA.mst) (hBase : p.hstDec.base = muA.mst.hyb.base)
    (hSa : muA.saltKeys.length ≤ nOn) (hMu : MuBounded nOn prfSt)
    {r : (AuthM5RecvScheduleRes S × List ((SessionId S × List.Vector UInt8 32) × ℕ) × ℕ) × PrfHmacMuState}
    (hr : r ∈ support (prfMuRun jt (evalAuthM5MonARecvScheduleMuPrim muA p) prfSt)) :
    CacheStepAtMostOne muA.mst.hyb.base.roCache r.1.1.2.1 ∧
    CacheStepAtMostOne muA.mst.hyb.base.rootRoCache r.1.1.2.2.1 ∧
    r.1.1.2.2.2.1.length ≤ nOn + 1 ∧ r.1.1.2.2.2.2.length ≤ nOn + 1 ∧
    r.1.2.1.length ≤ nOn + 1 ∧ MuBounded (nOn + 1) r.2 := by
  have hBaseStep : CacheStepAtMostOne muA.mst.hyb.base.roCache p.hstDec.base.roCache ∧
      CacheStepAtMostOne muA.mst.hyb.base.rootRoCache p.hstDec.base.rootRoCache := ⟨hBase ▸ Or.inl rfl,
          hBase ▸ Or.inl rfl⟩
  have hNoChg : ∀ res? nk', r = (((res?, p.hstDec.base.roCache, p.hstDec.base.rootRoCache, muA.mst.idealRootCache,
      muA.mst.mkSaltCache), (muA.saltKeys, nk')), prfSt) →
      CacheStepAtMostOne muA.mst.hyb.base.roCache r.1.1.2.1 ∧
        CacheStepAtMostOne muA.mst.hyb.base.rootRoCache r.1.1.2.2.1 ∧
      r.1.1.2.2.2.1.length ≤ nOn + 1 ∧ r.1.1.2.2.2.2.length ≤ nOn + 1 ∧ r.1.2.1.length ≤ nOn + 1 ∧ MuBounded (nOn + 1) r.2 := by
    intro _ _ hEq; subst hEq
    exact ⟨hBaseStep.1, hBaseStep.2, Nat.le_succ_of_le hB.irc_le, Nat.le_succ_of_le hB.mkc_le, Nat.le_succ_of_le hSa,
        hMu.mono (Nat.le_succ _)⟩
  unfold evalAuthM5MonARecvScheduleMuPrim at hr; dsimp only at hr
  cases hM : p.matchedSess? with
  | none =>
    rw [hM] at hr; dsimp only at hr
    rw [prfMuRun_bind, prfMuRun_unifMu, bind_map_left, mem_support_bind_iff] at hr; rcases hr with ⟨⟨_, roCache'⟩, hDr, hr⟩
    rw [prfMuRun_bind, prfMuRun_unifMu, bind_map_left, mem_support_bind_iff] at hr; rcases hr with ⟨⟨⟨_, _⟩, rootRoCache'⟩, hRk, hr⟩
    have hRoS := hBase ▸ evalHkdfRoPure_cacheStep _ _ (mem_support_embedUnif _ (mem_support_embedPrim _ hDr))
    have hRtS := hBase ▸ evalRootKdfRoPure_cacheStep _ _ _ (mem_support_embedUnif _ (mem_support_embedPrim _ hRk))
    split_ifs at hr
    · simp only [prfMuRun_pure, support_pure, Set.mem_singleton_iff] at hr; subst hr
      exact ⟨hRoS, hRtS, Nat.le_succ_of_le hB.irc_le, Nat.le_succ_of_le hB.mkc_le, Nat.le_succ_of_le hSa, hMu.mono
          (Nat.le_succ _)⟩
    · rw [prfMuRun_bind, prfMuRun_embedPrimMu, bind_map_left, mem_support_bind_iff] at hr; rcases hr with ⟨_, _, hr⟩
      simp only [prfMuRun_pure, support_pure, Set.mem_singleton_iff] at hr; subst hr
      exact ⟨hRoS, hRtS, Nat.le_succ_of_le hB.irc_le, Nat.le_succ_of_le hB.mkc_le, Nat.le_succ_of_le hSa, hMu.mono
          (Nat.le_succ _)⟩
  | some s =>
    rw [hM] at hr; dsimp only at hr; cases hEph : p.sameEph with
    | true =>
      simp only [hEph, ↓reduceIte] at hr
      rw [prfMuRun_bind, prfMuRun_primMuQ, bind_map_left, mem_support_bind_iff] at hr; rcases hr with ⟨sp?, _, hr⟩; dsimp only at hr
      cases sp? with
      | none => simp only [prfMuRun_pure, support_pure, Set.mem_singleton_iff] at hr; exact hNoChg _ _ hr
      | some sp =>
        rcases sp with ⟨_, spqrSalt?⟩; dsimp only at hr
        have hForge : ∀ idx res? sa' nk',
            r ∈ support (prfMuRun jt (tryForgeMuQ idx p.ad p.msg.aeadCt >>= fun _ =>
              pure ((res?, p.hstDec.base.roCache, p.hstDec.base.rootRoCache, muA.mst.idealRootCache,
                  muA.mst.mkSaltCache), sa', nk')) prfSt) →
            sa'.length ≤ nOn + 1 →
            CacheStepAtMostOne muA.mst.hyb.base.roCache r.1.1.2.1 ∧
              CacheStepAtMostOne muA.mst.hyb.base.rootRoCache r.1.1.2.2.1 ∧
            r.1.1.2.2.2.1.length ≤ nOn + 1 ∧ r.1.1.2.2.2.2.length ≤ nOn + 1 ∧ r.1.2.1.length ≤ nOn + 1 ∧ MuBounded (nOn + 1) r.2 := by
          intro idx _ sa' _ hr' hSa'
          rw [prfMuRun_bind, prfMuRun_tryForgeMuQ, prfHmacMuStep_tryForge, mem_support_bind_iff] at hr'; rcases hr' with ⟨_, hrF, hr'⟩
          simp only [prfMuRun_pure, support_pure, Set.mem_singleton_iff] at hr'; subst hr'
          exact ⟨hBaseStep.1, hBaseStep.2, Nat.le_succ_of_le hB.irc_le, Nat.le_succ_of_le hB.mkc_le, hSa',
              hmForgeP_bounded jt idx p.ad p.msg.aeadCt prfSt hMu (mem_support_embedPrim _ hrF)⟩
        split_ifs at hr
        · simp only [prfMuRun_pure, support_pure, Set.mem_singleton_iff] at hr; exact hNoChg _ _ hr
        · cases hLk : muA.sendKeys.lookup s.sid <;> rw [hLk] at hr
          · simp only [prfMuRun_pure, support_pure, Set.mem_singleton_iff] at hr; exact hNoChg _ _ hr
          · exact hForge _ _ _ _ hr (Nat.le_succ_of_le hSa)
        · cases hLk : muA.saltKeys.lookup (s.sid, effectiveHkdfSaltBytes spqrSalt?) <;> rw [hLk] at hr
          · exact hForge _ _ _ _ hr (Nat.succ_le_succ hSa)
          · exact hForge _ _ _ _ hr (Nat.le_succ_of_le hSa)
    | false =>
      simp only [hEph, Bool.false_eq_true, ↓reduceIte] at hr
      rw [prfMuRun_bind, prfMuRun_unifMu, bind_map_left, mem_support_bind_iff] at hr; rcases hr with ⟨⟨_, _⟩, hIrc, hr⟩
      simp only [prfMuRun_pure, support_pure, Set.mem_singleton_iff] at hr; subst hr
      exact ⟨hBaseStep.1, hBaseStep.2, evalIdealRootCache_length_le _ _ _ hB.irc_le (mem_support_embedUnif _
          (mem_support_embedPrim _ hIrc)),
        Nat.le_succ_of_le hB.mkc_le, Nat.le_succ_of_le hSa, hMu.mono (Nat.le_succ _)⟩

private theorem fuseStep_muA_recv_bounded {S : Setup} {nOn nRo nRoot : ℕ}
    (jt : ℕ) (muA : AuthM5MuAState S) (prfSt : PrfHmacMuState)
    (prepPrim : OracleComp PrimBaseSpec (Option (PreparedAuthM5Recv S)))
    (hPrepProps : ∀ p, some p ∈ support prepPrim →
      p.hstDec.base = muA.mst.hyb.base ∧ p.tag.hstDec = p.hstDec ∧
      p.hstDec.recvKemRecs.length = muA.mst.hyb.recvKemRecs.length + 1 ∧
      p.hstDec.initKemRecs = muA.mst.hyb.initKemRecs ∧ p.hstDec.idealSessions = muA.mst.hyb.idealSessions ∧
      (match p.tag with | .opk _ _ _ _ _ _ ut _ _ => ut.length ≤ muA.mst.hyb.base.seenKyberBaseKeys.length + 1
                        | .noOpk _ _ _ _ _ ut _ _ => ut.length ≤ muA.mst.hyb.base.seenKyberBaseKeys.length + 1))
    (hB : AuthM5ListsBounded nOn nRo nRoot muA.mst)
    (hSk : muA.sendKeys.length ≤ nOn) (hSa : muA.saltKeys.length ≤ nOn) (hMu : MuBounded nOn prfSt)
    {r : AuthResponse × (AuthM5MuAState S × PrfHmacMuState)}
    (hr : r ∈ support ((fun p => (p.1.1, (p.1.2, p.2))) <$> prfMuRun jt (muARecvBody muA prepPrim) prfSt)) :
    AuthM5ListsBounded (nOn + 1) (nRo + 1) (nRoot + 1) r.2.1.mst ∧
    CacheStepAtMostOne muA.mst.hyb.base.roCache r.2.1.mst.hyb.base.roCache ∧
    CacheStepAtMostOne muA.mst.hyb.base.rootRoCache r.2.1.mst.hyb.base.rootRoCache ∧
    r.2.1.sendKeys.length ≤ nOn + 1 ∧ r.2.1.saltKeys.length ≤ nOn + 1 ∧ MuBounded (nOn + 1) r.2.2 := by
  rw [prfMuRun_bind, prfMuRun_embedPrimMu, bind_map_left, map_bind, mem_support_bind_iff] at hr
  rcases hr with ⟨p?, hp?, hr⟩; have hp0 := mem_support_embedPrim _ hp?
  cases p? with
  | none =>
    simp only [prfMuRun_pure, map_pure, support_pure, Set.mem_singleton_iff] at hr; subst hr
    exact ⟨hB.mono (Nat.le_succ _) (Nat.le_succ _) (Nat.le_succ _), Or.inl rfl, Or.inl rfl, Nat.le_succ_of_le hSk,
        Nat.le_succ_of_le hSa, hMu.mono (Nat.le_succ _)⟩
  | some p =>
    obtain ⟨hBase, hTagHst, hRecvR, hInitR, hIdeal, hUt⟩ := hPrepProps p hp0
    simp only [prfMuRun_bind, map_bind, mem_support_bind_iff] at hr; rcases hr with ⟨rSched, hrSched, hr⟩
    obtain ⟨hRoS, hRtS, hIrc', hMkc', hSa', hMu'⟩ :=
      evalAuthM5MonARecvScheduleMuPrim_bounded jt muA prfSt p hB hBase hSa hMu hrSched
    rcases rSched with ⟨⟨⟨res?, rc', rrc', irc', mkc'⟩, saltKeys', nextKey'⟩, prfSt'⟩
    dsimp only at hr; rcases hr with ⟨⟨out, prfSt''⟩, hout, hr⟩
    rw [prfMuRun_embedPrimMu, map_eq_bind_pure_comp, mem_support_bind_iff] at hout
    rcases hout with ⟨out', hout', hEq⟩; simp only [Function.comp_apply, support_pure, Set.mem_singleton_iff] at hEq; cases hEq
    simp only [prfMuRun_pure, map_pure, support_pure, Set.mem_singleton_iff] at hr; subst hr
    have hout0 := mem_support_embedPrim _ hout'
    have hRes : AuthM5ListsBounded (nOn + 1) (nRo + 1) (nRoot + 1) out.2 ∧
        CacheStepAtMostOne muA.mst.hyb.base.roCache out.2.hyb.base.roCache ∧
        CacheStepAtMostOne muA.mst.hyb.base.rootRoCache out.2.hyb.base.rootRoCache := by
      cases hT : p.tag <;>
        (rw [hT] at hTagHst hUt hout0
         exact authM5RecvTag_finishPrim_bounded false muA.mst _ res? rc' rrc' irc' mkc'
           hB (hTagHst ▸ hBase) (by rw [hTagHst, hRecvR]; exact Nat.add_le_add_right hB.recvKemRecs_le 1)
           (by rw [hTagHst, hInitR]; exact Nat.le_succ_of_le hB.initKemRecs_le)
           (by rw [hTagHst, hIdeal]; exact Nat.le_succ_of_le hB.idealSessions_le)
           (Nat.le_trans hUt (Nat.add_le_add_right hB.usedKyberTriples_le 1)) hRoS hRtS hIrc' hMkc' hout0)
    exact ⟨hRes.1, hRes.2.1, hRes.2.2, Nat.le_succ_of_le hSk, hSa', hMu'⟩

private theorem m5IntSendKC_eval_A (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (jt : ℕ) (muA : AuthM5MuAState S) (prfSt : PrfHmacMuState)
    (u : Fin S.N_id) (iv : ℕ) (sid : SessionId S) (bu : PreKeyBundleInput) (m0 m1 : Bytes)
    (hSidVal : (if opk then (Sum.inl (u.val, iv) : sessionIdTy.denote) else Sum.inr (Sum.inl (u.val,
        iv))) = sessionIdToVal sid)
    (hLists : AuthM5ListsBounded F.K_on F.K_ro F.K_ro muA.mst) (hMu : MuBounded F.K_on prfSt) :
    (m5IntSendKC S F opk).eval (.cons ((authM5StateToVal muA.mst, .inl (armAStToVal jt muA prfSt)), (u.val, (iv,
        (preKeyBundleToVal bu, (m0, m1))))) .nil) =
      (fun r : AuthResponse × (AuthM5MuAState S × PrfHmacMuState) =>
        ((authRespToVal r.1, authM5StateToVal r.2.1.mst), .inl (armAStToVal jt r.2.1 r.2.2))) <$>
      ((fun p => (p.1.1, (p.1.2, p.2))) <$>
        prfMuRun jt (if (if opk then bu.opkB?.isNone else bu.opkB?.isSome) then pure (.noneResp, muA) else muASendBody sid u bu m0 m1 muA) prfSt) := by
  unfold m5IntSendKC
  simp only [letV, eval_letC, Comp.eval, Expr.eval, Env.get_succ, Env.get_zero, v, Ext.step_wk, Ext.refl_wk]
  have hCondEval : (if opk = true then Expr.not (isSomeE (pkbOpkB? (.var .zero))) else isSomeE (pkbOpkB?
      (.var .zero))).eval
      ((.cons (preKeyBundleToVal bu) (.cons (u.val, (iv, (preKeyBundleToVal bu, (m0, m1))))
        (.cons (Sum.inl (armAStToVal jt muA prfSt) : intArmStateTy.denote) (.cons (authM5StateToVal muA.mst)
          (.cons ((authM5StateToVal muA.mst, (Sum.inl (armAStToVal jt muA prfSt) : intArmStateTy.denote)),
            (u.val, (iv, (preKeyBundleToVal bu, (m0, m1))))) .nil))))) :
        Env [preKeyBundleTy, sendQTy, intArmStateTy, authM5StateTy,
            .prod (.prod authM5StateTy intArmStateTy) sendQTy]) =
      (if opk = true then bu.opkB?.isNone else bu.opkB?.isSome) := by
    cases opk <;> cases hO : bu.opkB? <;> simp [isSomeE_eval, pkbOpkB?, preKeyBundleToVal, bundleV, hO, Expr.eval, Env.get_zero]
  simp only [hCondEval]
  cases (if opk = true then bu.opkB?.isNone else bu.opkB?.isSome) with
  | true =>
    simp only [↓reduceIte, Expr.eval, aNone, authRespToVal, authRenc, prfMuRun_pure, map_pure]
    rw [bumpSendCountIfSE_eval_inl _ _ (armAStToVal jt muA prfSt) rfl]; rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, bindV, caseOptV, Comp.eval, liftPrimComp_prfHmac_eval, prfMuRun_bind,
        prfMuRun_embedPrimMu, bind_map_left, Functor.map_map, map_bind]
    rw [prepareAuthM5SendKC_eval false S F.K_on F.K_ro opk (.bool false) (.zero : Var _ authM5StateTy) (.zero : Var _ sendQTy) _ muA.mst false u iv sid bu m0 m1 rfl rfl rfl hSidVal hLists, embedPrim_map]
    refine (bind_map_left _ _ _).trans (bind_congr fun p? => ?_)
    cases p? with
    | none =>
      simp only [Option.map_none, Expr.eval, Env.get_succ, aNone, authRespToVal, authRenc, prfMuRun_pure, map_pure]
      rw [bumpSendCountIfSE_eval_inl _ _ (armAStToVal jt muA prfSt) rfl]; rfl
    | some pv =>
      simp only [Option.map_some, caseSumV, Comp.eval, Expr.eval, Env.get_zero, Env.get_succ]
      refine (congrArg (· >>= _) (m5IntASendTailC_eval F.K_on (.zero : Var _ preparedM5SendTy)
        (.zero : Var _ authM5StateTy) (.zero : Var _ armAStTy) _ jt pv muA prfSt rfl rfl rfl hMu)).trans
        ((bind_map_left _ _ _).trans ((bind_congr fun _ => rfl).trans (map_eq_bind_pure_comp _ _ _).symm))

private theorem m5IntRecvKC_eval_A (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (jt : ℕ) (muA : AuthM5MuAState S) (prfSt : PrfHmacMuState)
    (k : Fin S.N_id) (j : Fin S.N_recv) (x3 : ℕ) (msg : PreKeyMsg)
    (prepPrim : OracleComp PrimBaseSpec (Option (PreparedAuthM5Recv S)))
    (hPrepEval : (AuthM5KBase.prepareAuthM5RecvKC false S F.K_on opk
        (.zero : Var [authM5StateTy, .prod (.prod authM5StateTy intArmStateTy) recvQTy] authM5StateTy)
        (.zero : Var [recvQTy, intArmStateTy, authM5StateTy, .prod (.prod authM5StateTy intArmStateTy) recvQTy] recvQTy)).eval
          ((.cons (k.val, (j.val, (x3, preKeyMsgToVal msg)))
            (.cons (Sum.inl (armAStToVal jt muA prfSt) : intArmStateTy.denote) (.cons (authM5StateToVal muA.mst)
              (.cons ((authM5StateToVal muA.mst, (Sum.inl (armAStToVal jt muA prfSt) : intArmStateTy.denote)),
                (k.val, (j.val, (x3, preKeyMsgToVal msg)))) .nil)))) :
            Env [recvQTy, intArmStateTy, authM5StateTy, .prod (.prod authM5StateTy intArmStateTy) recvQTy]) =
      Option.map preparedM5RecvToVal <$> prepPrim)
    (hPrepProps : ∀ p, some p ∈ support prepPrim → p.hstDec.base = muA.mst.hyb.base ∧ p.tag.hstDec = p.hstDec)
    (hLists : AuthM5ListsBounded F.K_on F.K_ro F.K_ro muA.mst)
    (hSk : muA.sendKeys.length ≤ F.K_on) (hSa : muA.saltKeys.length ≤ F.K_on) (hMu : MuBounded F.K_on prfSt) :
    (m5IntRecvKC S F opk).eval (.cons ((authM5StateToVal muA.mst, .inl (armAStToVal jt muA prfSt)), (k.val, (j.val,
        (x3, preKeyMsgToVal msg)))) .nil) =
      (fun r : AuthResponse × (AuthM5MuAState S × PrfHmacMuState) =>
        ((authRespToVal r.1, authM5StateToVal r.2.1.mst), .inl (armAStToVal jt r.2.1 r.2.2))) <$>
      ((fun p => (p.1.1, (p.1.2, p.2))) <$> prfMuRun jt (muARecvBody muA prepPrim) prfSt) := by
  unfold m5IntRecvKC
  simp only [letV, bindV, caseOptV, eval_letC, Comp.eval, Expr.eval, Env.get_succ, Env.get_zero,
    liftPrimComp_prfHmac_eval, prfMuRun_bind, prfMuRun_embedPrimMu, bind_map_left, Functor.map_map, map_bind]
  rw [hPrepEval, embedPrim_map]
  refine (bind_map_left _ _ _).trans (bind_congr_of_forall_mem_support (embedPrim prepPrim) fun p? hp? => ?_)
  have hp0 := mem_support_embedPrim _ hp?
  cases p? with
  | none => simp only [Option.map_none, Expr.eval, aNone, authRespToVal, authRenc, prfMuRun_pure, map_pure]; rfl
  | some pv =>
    obtain ⟨hBase, hTagHst⟩ := hPrepProps pv hp0
    simp only [Option.map_some, caseSumV, Comp.eval, Expr.eval, liftPrimComp_prfHmac_eval, prfMuRun_bind, map_bind]
    have hSched := m5IntARecvSchedC_eval F.K_on F.K_ro
      (.zero : Var [authM5StateTy, .prod (.prod authM5StateTy intArmStateTy) recvQTy] authM5StateTy)
      (.zero : Var [preparedM5RecvTy, .opt preparedM5RecvTy, recvQTy, intArmStateTy, authM5StateTy,
          .prod (.prod authM5StateTy intArmStateTy) recvQTy] preparedM5RecvTy)
      (.zero : Var [armAStTy, preparedM5RecvTy, .opt preparedM5RecvTy, recvQTy, intArmStateTy, authM5StateTy,
          .prod (.prod authM5StateTy intArmStateTy) recvQTy] armAStTy)
      ((.cons (armAStToVal jt muA prfSt) (.cons (preparedM5RecvToVal pv) (.cons (some (preparedM5RecvToVal pv))
        (.cons (k.val, (j.val, (x3, preKeyMsgToVal msg))) (.cons (Sum.inl
            (armAStToVal jt muA prfSt) : intArmStateTy.denote)
          (.cons (authM5StateToVal muA.mst) (.cons ((authM5StateToVal muA.mst, (Sum.inl
              (armAStToVal jt muA prfSt) : intArmStateTy.denote)),
            (k.val, (j.val, (x3, preKeyMsgToVal msg)))) .nil))))))) :
        Env [armAStTy, preparedM5RecvTy, .opt preparedM5RecvTy, recvQTy, intArmStateTy, authM5StateTy,
            .prod (.prod authM5StateTy intArmStateTy) recvQTy])
      jt muA prfSt pv rfl rfl rfl (hBase ▸ hLists.roCache_le) (hBase ▸ hLists.rootRoCache_le) hLists.irc_le hSk hSa hMu
    refine (bind_assoc _ _ _).trans ((congrArg (· >>= _) hSched).trans
      ((bind_map_left _ _ _).trans (bind_congr fun ⟨⟨schedRes, saltKeys', nextKey'⟩, prfSt'⟩ => ?_)))
    simp only [Expr.eval, Env.get_succ, Env.get_zero, pure_bind, v, Ext.step_wk, Ext.refl_wk, preparedM5RecvToVal,
        prfMuRun_embedPrimMu, bind_map_left]
    rw [finishAuthM5RecvKC_eval false S F.K_on _ _ _ pv.tag schedRes rfl rfl
      (hTagHst ▸ hBase ▸ hLists.principals_le) (hTagHst ▸ hBase ▸ hLists.opkEntries_le)
      (hTagHst ▸ hBase ▸ hLists.sentOPKEvents_le) (hTagHst ▸ hBase ▸ hLists.sentNoOPKEvents_le), embedPrim_map]
    refine (bind_map_left _ _ _).trans (bind_congr fun _ => ?_)
    simp only [Prod.map, prfMuRun_pure, map_pure]; rfl

private theorem prfHmacM5HandleC_step_A (S : Setup) (b : QueryBudget) (jt : ℕ)
    {β : Type} (c : Fin 4 → ℕ) (sA : intShadowStTy.denote) (sS : AuthM5MuAState S × PrfHmacMuState)
    (t : AuthQuery S)
    (hroom : ∀ j, authSimPred S j t → c j + 1 ≤ authSimBounds b j)
    (hInv : IntArmAInv S b c jt sA sS)
    (kA : (authCodec S).R.denote × intShadowStTy.denote → OracleComp PrfHmacSimSpec β)
    (kS : AuthResponse × (AuthM5MuAState S × PrfHmacMuState) → OracleComp PrfHmacSimSpec β)
    (hK : ∀ pA pS, (authCodec S).rdec t pA.1 = pS.1 →
      IntArmAInv S b (bumpPred (authSimPred S) c t) jt pA.2 pS.2 → kA pA = kS pS) :
    ((prfHmacM5HandleC S (AuthKindFuels.ofBudget S b)).eval (.cons sA (.cons ((authCodec S).qenc t) .nil)) >>= kA) =
    (fuseStep jt (stepAuthM5MuAPrim S) t sS >>= kS) := by
  let F := AuthKindFuels.ofBudget S b
  rcases sS with ⟨muA, prfSt⟩
  have hCtr' : AuthCounterInv b (bumpPred (authSimPred S) c t) := hInv.ctr.bump t hroom
  have hBaseArm : ∀ {arg : PT}
      (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ], Var Γ₁ authM5StateTy → Var Γ₂ arg →
        Comp pqxdhOps pqPrimIface Δ RSM5)
      (xAtom : (embedTy arg).denote) (xVal : arg.denote)
      (h0 : authSimPred S 0 t) (h1 : ¬authSimPred S 1 t) (h2 : ¬authSimPred S 2 t)
      (hNotRo : ∀ sec, t ≠ .roQuery sec) (hNotRt : ∀ rk dh, t ≠ .roRootQuery rk dh) (hx : xAtom = embedVal arg xVal)
      (hStepEval : (step (Δ := [arg, authM5StateTy, .prod authM5StateTy arg])
          (.zero : Var [authM5StateTy, .prod authM5StateTy arg] _) (.zero : Var [arg, authM5StateTy,
              .prod authM5StateTy arg] _)).eval
            (.cons xVal (.cons (authM5StateToVal muA.mst) (.cons (authM5StateToVal muA.mst, xVal) .nil))) =
        Prod.map authRespToVal authM5StateToVal <$> stepAuthM5OtherPrim false S t muA.mst),
      ((m5IntBaseArmC S step (Γ := [(authCodec S).Q])).eval (.cons xAtom (.cons sA (.cons
          ((authCodec S).qenc t) .nil))) >>= kA) =
        (((fun p => (p.1.1, (p.1.2, p.2))) <$>
          prfMuRun jt (embedPrimMu (stepAuthM5OtherPrim false S t muA.mst) >>= fun (resp, mst') => pure (resp, { muA with mst := mst' })) prfSt) >>= kS) := by
    intro arg step xAtom xVal h0 h1 h2 hNotRo hNotRt hx hStepEval
    have hB0 : bumpPred (authSimPred S) c t 0 = c 0 + 1 := by simp [bumpPred, h0]
    have hB1 : bumpPred (authSimPred S) c t 1 = c 1 := by simp [bumpPred, h1]
    have hB2 : bumpPred (authSimPred S) c t 2 = c 2 := by simp [bumpPred, h2]
    rw [prfMuRun_bind, prfMuRun_embedPrimMu, bind_map_left, bind_map_left, bind_assoc]
    refine m5IntBaseArmC_sim_bind step F.K_cap (c 0) (c 0 + c 1) (c 0 + c 2) t xAtom sA _ muA.mst xVal hNotRo hNotRt hx hInv.shadow hStepEval kA _ fun pA pS hR hSh hArm' => ?_
    simp only [prfMuRun_pure, pure_bind]
    exact hK pA (pS.1, ({ muA with mst := pS.2 }, prfSt)) hR
      ⟨hCtr', by rw [hB0, hB1, hB2]; exact hSh.mono (le_refl _) (by omega) (by omega), hArm'.trans hInv.arm_eq,
        by rw [hB0]; exact Nat.le_succ_of_le hInv.sendKeys_le, by rw [hB0]; exact Nat.le_succ_of_le hInv.saltKeys_le,
        by rw [hB0]; exact hInv.mu_bnd.mono (Nat.le_succ _)⟩
  have hSendArm : ∀ (opk : Bool) (u : Fin S.N_id) (iv : ℕ) (sid : SessionId S) (bu : PreKeyBundleInput) (m0 m1 : Bytes)
      (h0 : authSimPred S 0 t) (h1 : ¬authSimPred S 1 t) (h2 : ¬authSimPred S 2 t)
      (hSidVal : (if opk then (Sum.inl (u.val, iv) : sessionIdTy.denote) else Sum.inr (Sum.inl (u.val,
          iv))) = sessionIdToVal sid),
      ((m5IntSendArmC S F opk).eval (.cons (u.val, (iv, (_root_.ReductionDsl.bundleV bu, (m0, m1)))) (.cons sA (.cons
          ((authCodec S).qenc t) .nil))) >>= kA) =
        (((fun p => (p.1.1, (p.1.2, p.2))) <$>
          prfMuRun jt (if (if opk then bu.opkB?.isNone else bu.opkB?.isSome) then pure (.noneResp, muA) else muASendBody sid u bu m0 m1 muA) prfSt) >>= kS) := by
    intro opk u iv sid bu m0 m1 h0 h1 h2 hSidVal
    obtain ⟨hOn, hRo1, hRo2, hCap⟩ := hInv.ctr.online_step_bounds h0 hroom
    have hB0 : bumpPred (authSimPred S) c t 0 = c 0 + 1 := by simp [bumpPred, h0]
    have hB1 : bumpPred (authSimPred S) c t 1 = c 1 := by simp [bumpPred, h1]
    have hB2 : bumpPred (authSimPred S) c t 2 = c 2 := by simp [bumpPred, h2]
    dsimp only [m5IntSendArmC]
    have hxEq : (u.val, (iv, (_root_.ReductionDsl.bundleV bu, (m0, m1)))) = embedVal sendQTy (u.val, (iv, (preKeyBundleToVal bu, (m0, m1)))) := by
      cases bu with | mk _ _ _ _ opkB? _ _ _ => cases opkB? <;> simp [embedVal, embedBase, preKeyBundleToVal, bundleV, _root_.ReductionDsl.bundleV]
    refine m5IntOnlineArm_sim_bind F.K_cap (c 0) (c 0 + c 1) (c 0 + c 2) (c 0 + 1) (c 0 + c 1 + 1) (c 0 + c 2 + 1) (m5IntSendKC S F opk) t
      _ sA _ muA.mst (.inl (armAStToVal jt muA prfSt)) (u.val, (iv, (preKeyBundleToVal bu, (m0, m1))))
      _ (fun st => st.1.mst) (fun st => .inl (armAStToVal jt st.1 st.2)) hInv.shadow hInv.arm_eq hxEq
      (m5IntSendKC_eval_A S F opk jt muA prfSt u iv sid bu m0 m1 hSidVal
        (hInv.shadow.lists.mono (by dsimp only [F]; omega) (by dsimp only [F]; omega) (by dsimp only [F]; omega))
        (hInv.mu_bnd.mono (by dsimp only [F]; omega)))
      (fun pS hpS => by
        by_cases hN : (if opk then bu.opkB?.isNone else bu.opkB?.isSome) = true
        · simp only [hN, ↓reduceIte, prfMuRun_pure, map_pure, support_pure, Set.mem_singleton_iff] at hpS; subst hpS
          exact ⟨hInv.shadow.lists.mono (Nat.le_succ _) (Nat.le_succ _) (Nat.le_succ _), Or.inl rfl, Or.inl rfl⟩
        · simp only [hN] at hpS
          obtain ⟨hL', hRoS, hRtS, _, _, _⟩ :=
            fuseStep_muA_send_bounded jt sid u bu m0 m1 muA prfSt hInv.shadow.lists hInv.sendKeys_le hInv.saltKeys_le hInv.mu_bnd hpS
          exact ⟨hL', hRoS, hRtS⟩)
      (by dsimp only [F]; omega) (by dsimp only [F]; omega) kA kS fun pA pS hpS hR hSh hArm' => by
        by_cases hN : (if opk then bu.opkB?.isNone else bu.opkB?.isSome) = true
        · simp only [hN, ↓reduceIte, prfMuRun_pure, map_pure, support_pure, Set.mem_singleton_iff] at hpS; subst hpS
          exact hK pA _ hR ⟨hCtr', by rw [hB0, hB1, hB2]; exact hSh.mono (le_refl _) (by omega) (by omega), hArm',
            by rw [hB0]; exact Nat.le_succ_of_le hInv.sendKeys_le, by rw [hB0]; exact Nat.le_succ_of_le hInv.saltKeys_le, by rw [hB0]; exact hInv.mu_bnd.mono (Nat.le_succ _)⟩
        · simp only [hN] at hpS
          obtain ⟨_, _, _, hSk', hSa', hMu'⟩ := fuseStep_muA_send_bounded jt sid u bu m0 m1 muA prfSt hInv.shadow.lists hInv.sendKeys_le hInv.saltKeys_le hInv.mu_bnd hpS
          exact hK pA pS hR ⟨hCtr', by rw [hB0, hB1, hB2]; exact hSh.mono (le_refl _) (by omega) (by omega), hArm', by rw [hB0]; exact hSk', by rw [hB0]; exact hSa', by rw [hB0]; exact hMu'⟩
  have hRecvArm : ∀ (opk : Bool) (k : Fin S.N_id) (j : Fin S.N_recv) (x3 : ℕ) (msg : PreKeyMsg)
      (xAtom : (embedTy recvQTy).denote) (prepPrim : OracleComp PrimBaseSpec (Option (PreparedAuthM5Recv S)))
      (h0 : authSimPred S 0 t) (h1 : ¬authSimPred S 1 t) (h2 : ¬authSimPred S 2 t)
      (hx : xAtom = embedVal recvQTy (k.val, (j.val, (x3, preKeyMsgToVal msg))))
      (hPrepEval : (AuthM5KBase.prepareAuthM5RecvKC false S F.K_on opk
          (.zero : Var [authM5StateTy, .prod (.prod authM5StateTy intArmStateTy) recvQTy] authM5StateTy)
          (.zero : Var [recvQTy, intArmStateTy, authM5StateTy,
              .prod (.prod authM5StateTy intArmStateTy) recvQTy] recvQTy)).eval
            ((.cons (k.val, (j.val, (x3, preKeyMsgToVal msg)))
              (.cons (Sum.inl (armAStToVal jt muA prfSt) : intArmStateTy.denote) (.cons (authM5StateToVal muA.mst)
                (.cons ((authM5StateToVal muA.mst, (Sum.inl (armAStToVal jt muA prfSt) : intArmStateTy.denote)),
                  (k.val, (j.val, (x3, preKeyMsgToVal msg)))) .nil)))) :
              Env [recvQTy, intArmStateTy, authM5StateTy,
                  .prod (.prod authM5StateTy intArmStateTy) recvQTy]) = Option.map preparedM5RecvToVal <$> prepPrim)
      (hPrepProps : ∀ p, some p ∈ support prepPrim →
        p.hstDec.base = muA.mst.hyb.base ∧ p.tag.hstDec = p.hstDec ∧
        p.hstDec.recvKemRecs.length = muA.mst.hyb.recvKemRecs.length + 1 ∧
        p.hstDec.initKemRecs = muA.mst.hyb.initKemRecs ∧ p.hstDec.idealSessions = muA.mst.hyb.idealSessions ∧
        (match p.tag with | .opk _ _ _ _ _ _ ut _ _ => ut.length ≤ muA.mst.hyb.base.seenKyberBaseKeys.length + 1
                          | .noOpk _ _ _ _ _ ut _ _ => ut.length ≤ muA.mst.hyb.base.seenKyberBaseKeys.length + 1)),
      ((m5IntRecvArmC S F opk).eval (.cons xAtom (.cons sA (.cons ((authCodec S).qenc t) .nil))) >>= kA) =
        (((fun p => (p.1.1, (p.1.2, p.2))) <$> prfMuRun jt (muARecvBody muA prepPrim) prfSt) >>= kS) := by
    intro opk k j x3 msg xAtom prepPrim h0 h1 h2 hx hPrepEval hPrepProps
    obtain ⟨hOn, hRo1, hRo2, hCap⟩ := hInv.ctr.online_step_bounds h0 hroom
    have hB0 : bumpPred (authSimPred S) c t 0 = c 0 + 1 := by simp [bumpPred, h0]
    have hB1 : bumpPred (authSimPred S) c t 1 = c 1 := by simp [bumpPred, h1]
    have hB2 : bumpPred (authSimPred S) c t 2 = c 2 := by simp [bumpPred, h2]
    dsimp only [m5IntRecvArmC]
    refine m5IntOnlineArm_sim_bind F.K_cap (c 0) (c 0 + c 1) (c 0 + c 2) (c 0 + 1) (c 0 + c 1 + 1) (c 0 + c 2 + 1) (m5IntRecvKC S F opk) t
      xAtom sA _ muA.mst (.inl (armAStToVal jt muA prfSt)) (k.val, (j.val, (x3, preKeyMsgToVal msg)))
      _ (fun st => st.1.mst) (fun st => .inl (armAStToVal jt st.1 st.2)) hInv.shadow hInv.arm_eq hx
      (m5IntRecvKC_eval_A S F opk jt muA prfSt k j x3 msg prepPrim hPrepEval (fun p hp => let h := hPrepProps p hp; ⟨h.1, h.2.1⟩)
        (hInv.shadow.lists.mono (by dsimp only [F]; omega) (by dsimp only [F]; omega) (by dsimp only [F]; omega))
        (Nat.le_trans hInv.sendKeys_le (by dsimp only [F]; omega)) (Nat.le_trans hInv.saltKeys_le (by dsimp only [F]; omega))
        (hInv.mu_bnd.mono (by dsimp only [F]; omega)))
      (fun pS hpS => by
        obtain ⟨hL', hRoS, hRtS, _, _, _⟩ :=
          fuseStep_muA_recv_bounded jt muA prfSt _ hPrepProps hInv.shadow.lists hInv.sendKeys_le hInv.saltKeys_le hInv.mu_bnd hpS
        exact ⟨hL', hRoS, hRtS⟩)
      (by dsimp only [F]; omega) (by dsimp only [F]; omega) kA kS fun pA pS hpS hR hSh hArm' => by
        obtain ⟨_, _, _, hSk', hSa', hMu'⟩ := fuseStep_muA_recv_bounded jt muA prfSt _ hPrepProps hInv.shadow.lists hInv.sendKeys_le hInv.saltKeys_le hInv.mu_bnd hpS
        exact hK pA pS hR ⟨hCtr', by rw [hB0, hB1, hB2]; exact hSh.mono (le_refl _) (by omega) (by omega), hArm', by rw [hB0]; exact hSk', by rw [hB0]; exact hSa', by rw [hB0]; exact hMu'⟩
  unfold prfHmacM5HandleC; rw [dispatchAuthQ_eval_qenc _ _ t rfl]
  cases t with
  | initPrin u =>
    obtain ⟨hOn, _, _, _⟩ := hInv.ctr.online_step_bounds (t := .initPrin u) trivial hroom
    exact hBaseArm (fun mst u => m5InitPrin1KeyB false F.K_on mst u) u.val u.val trivial (fun h => nomatch h) (fun h => nomatch h) (fun _ h => nomatch h) (fun _ _ h => nomatch h) rfl
      (m5InitPrin1KeyB_eval false S F.K_on _ _ _ muA.mst u rfl rfl (Nat.le_trans hInv.shadow.lists.principals_le (by dsimp only [F]; omega)))
  | corruptIK u =>
    obtain ⟨hOn, _, _, _⟩ := hInv.ctr.online_step_bounds (t := .corruptIK u) trivial hroom
    exact hBaseArm (fun mst u => m5CorruptB false F.K_on mst u) u.val u.val trivial (fun h => nomatch h) (fun h => nomatch h) (fun _ h => nomatch h) (fun _ _ h => nomatch h) rfl
      (m5CorruptB_eval false S F.K_on _ _ _ muA.mst u rfl rfl (Nat.le_trans hInv.shadow.lists.principals_le (by dsimp only [F]; omega)))
  | genSPK u j =>
    obtain ⟨hOn, _, _, _⟩ := hInv.ctr.online_step_bounds (t := .genSPK u j) trivial hroom
    exact hBaseArm (fun mst x => m5GenSpkB false F.K_on mst x) (u.val, j.val) (u.val, j.val) trivial (fun h => nomatch h) (fun h => nomatch h) (fun _ h => nomatch h) (fun _ _ h => nomatch h) rfl
      (m5GenSpkB_eval false S F.K_on _ _ _ muA.mst u j rfl rfl (Nat.le_trans hInv.shadow.lists.principals_le (by dsimp only [F]; omega)) (Nat.le_trans hInv.shadow.lists.spkBundles_le (by dsimp only [F]; omega)))
  | genOPK u j o =>
    obtain ⟨hOn, _, _, _⟩ := hInv.ctr.online_step_bounds (t := .genOPK u j o) trivial hroom
    exact hBaseArm (fun mst x => m5GenOpkB false F.K_on mst x) (u.val, (j.val, o.val)) (u.val, (j.val, o.val)) trivial (fun h => nomatch h) (fun h => nomatch h) (fun _ h => nomatch h) (fun _ _ h => nomatch h) rfl
      (m5GenOpkB_eval false S F.K_on _ _ _ muA.mst u j o rfl rfl (Nat.le_trans hInv.shadow.lists.opkEntries_le (by dsimp only [F]; omega)))
  | registerKey sk =>
    exact hBaseArm (fun mst sk => m5RegisterB false mst sk) sk sk trivial (fun h => nomatch h) (fun h => nomatch h) (fun _ h => nomatch h) (fun _ _ h => nomatch h) rfl
      (m5RegisterB_eval false S _ _ _ muA.mst sk rfl rfl)
  | revealDhSecrets =>
    dsimp only [dispatchAuthQEval, fuseStep, stepAuthM5MuAPrim, stepAuthM5OtherPrim]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Comp.eval, Expr.eval, Expr.v1, Env.get, prfMuRun_bind,
        prfMuRun_embedPrimMu, prfMuRun_pure]
    exact hK (aNoneAtomicE.eval ((.cons () (.cons sA (.cons ((authCodec S).qenc .revealDhSecrets) .nil))) : Env [.unit, intShadowStTy, (authCodec S).Q]), sA)
      (.noneResp, (muA, prfSt)) rfl
      ⟨hCtr', by simp only [bumpPred, authSimPred, isAuthOnlineQuery, isAuthRoQuery, isAuthRoRootQuery, ↓reduceIte]; exact hInv.shadow.mono (Nat.le_succ _) (by omega) (by omega),
        hInv.arm_eq, by simp [bumpPred, authSimPred, isAuthOnlineQuery]; exact Nat.le_succ_of_le hInv.sendKeys_le,
        by simp [bumpPred, authSimPred, isAuthOnlineQuery]; exact Nat.le_succ_of_le hInv.saltKeys_le,
        by simp [bumpPred, authSimPred, isAuthOnlineQuery]; exact hInv.mu_bnd.mono (Nat.le_succ _)⟩
  | roQuery sec =>
    obtain ⟨hRo1, _, hCap⟩ := hInv.ctr.ro_step_bounds (t := .roQuery sec) trivial hroom
    dsimp only [dispatchAuthQEval, authCodec, _root_.SignalPqxdh.Costed.authQenc, fuseStep, stepAuthM5MuAPrim,
        stepAuthM5OtherPrim]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Comp.eval, prfMuRun_bind, prfMuRun_embedPrimMu,
        embedPrim_bind, embedPrim_pure, prfMuRun_pure, bind_map_left, pure_bind, bind_assoc]
    have hSim := roM5ShadowArmC_sim_bind (I := _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface) (A := aiPrfHmac)
      rfl false F.K_cap (.fst .v1) .v0 ((.cons sec (.cons sA (.cons ((authCodec S).qenc
          (.roQuery sec)) .nil))) : Env [PB 192, intShadowStTy, (authCodec S).Q])
      muA.mst sA.1 sec rfl rfl hInv.shadow (by dsimp only [F]; omega)
      (fun pA => kA (pA.1, (pA.2, sA.2))) (fun pS => kS (pS.1, ({ muA with mst := pS.2 }, prfSt)))
      (fun pA pS hR hSh => hK (pA.1, (pA.2, sA.2)) (pS.1, ({ muA with mst := pS.2 }, prfSt)) hR
        ⟨hCtr', by simp only [bumpPred, authSimPred, isAuthOnlineQuery, isAuthRoQuery, isAuthRoRootQuery, ↓reduceIte]; exact hSh.mono (le_refl _) (by omega) (by omega), hInv.arm_eq,
          by simp [bumpPred, authSimPred, isAuthOnlineQuery]; exact hInv.sendKeys_le,
          by simp [bumpPred, authSimPred, isAuthOnlineQuery]; exact hInv.saltKeys_le,
          by simp [bumpPred, authSimPred, isAuthOnlineQuery]; exact hInv.mu_bnd⟩)
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, pqChalIface_liftP_eq (C := hmacPrfOracle)] at hSim
    refine (bind_assoc _ _ _).trans ((congrArg _ (funext fun _ => by simp only [Expr.eval, Expr.v0, Expr.v2, Env.get]; exact pure_bind _ _)).trans
      (hSim.trans ((bind_assoc _ _ _).trans (congrArg _ (funext fun _ => pure_bind _ _)))))
  | roRootQuery rk dh =>
    obtain ⟨hRo2, _, hCap⟩ := hInv.ctr.roRoot_step_bounds (t := .roRootQuery rk dh) trivial hroom
    dsimp only [dispatchAuthQEval, authCodec, _root_.SignalPqxdh.Costed.authQenc, fuseStep, stepAuthM5MuAPrim,
        stepAuthM5OtherPrim]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Comp.eval, prfMuRun_bind, prfMuRun_embedPrimMu,
        embedPrim_bind, embedPrim_pure, prfMuRun_pure, bind_map_left, pure_bind, bind_assoc]
    have hSim := roRootM5ShadowArmC_sim_bind (I := _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface) (A := aiPrfHmac)
      rfl false F.K_cap (.fst .v1) .v0 ((.cons (rk, dh) (.cons sA (.cons ((authCodec S).qenc
          (.roRootQuery rk dh)) .nil))) : Env [.prod (PB 32) (PB 32), intShadowStTy, (authCodec S).Q])
      muA.mst sA.1 rk dh rfl rfl hInv.shadow (by dsimp only [F]; omega)
      (fun pA => kA (pA.1, (pA.2, (addNonB2IfSBAtomicE (.snd .v2) (.fst .v1)).eval
        ((.cons pA (.cons (rk, dh) (.cons sA (.cons ((authCodec S).qenc (.roRootQuery rk dh)) .nil)))) :
          Env [.prod authRespAtomicTy authM5ShadowStTy, .prod (PB 32) (PB 32), intShadowStTy, (authCodec S).Q]))))
      (fun pS => kS (pS.1, ({ muA with mst := pS.2 }, prfSt)))
      (fun pA pS hR hSh => by
        rw [addNonB2IfSBAtomicE_eval_inl (.snd .v2) (.fst .v1)
          ((.cons pA (.cons (rk, dh) (.cons sA (.cons ((authCodec S).qenc (.roRootQuery rk dh)) .nil)))) :
            Env [.prod authRespAtomicTy authM5ShadowStTy, .prod (PB 32) (PB 32), intShadowStTy, (authCodec S).Q])
          (armAStToVal jt muA prfSt) rk hInv.arm_eq rfl]
        exact hK _ (pS.1, ({ muA with mst := pS.2 }, prfSt)) hR
          ⟨hCtr', by simp only [bumpPred, authSimPred, isAuthOnlineQuery, isAuthRoQuery, isAuthRoRootQuery, ↓reduceIte]; exact hSh.mono (le_refl _) (by omega) (by omega), rfl,
            by simp [bumpPred, authSimPred, isAuthOnlineQuery]; exact hInv.sendKeys_le,
            by simp [bumpPred, authSimPred, isAuthOnlineQuery]; exact hInv.saltKeys_le,
            by simp [bumpPred, authSimPred, isAuthOnlineQuery]; exact hInv.mu_bnd⟩)
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, pqChalIface_liftP_eq (C := hmacPrfOracle)] at hSim
    refine (bind_assoc _ _ _).trans ((congrArg _ (funext fun _ => by simp only [Expr.eval, Expr.v0, Env.get]; exact pure_bind _ _)).trans
      (hSim.trans ((bind_assoc _ _ _).trans (congrArg _ (funext fun _ => pure_bind _ _)))))
  | sendOPK u i bu m0 m1 => exact hSendArm true u i.val (.sendOPK u i) bu m0 m1 trivial (fun h => nomatch h) (fun h => nomatch h) rfl
  | sendNoOPK u i bu m0 m1 => exact hSendArm false u i.val (.sendNoOPK u i) bu m0 m1 trivial (fun h => nomatch h) (fun h => nomatch h) rfl
  | recvOPK k j o msg =>
    obtain ⟨hOn, _, _, _⟩ := hInv.ctr.online_step_bounds (t := .recvOPK k j o msg) trivial hroom
    exact hRecvArm true k j o.val msg _ (prepareAuthM5RecvOPKPrim false S k j o msg muA.mst) trivial (fun h => nomatch h) (fun h => nomatch h)
      (by rcases msg with ⟨⟨_, _, _, _ | _, _, _⟩, _, _, _⟩ <;> rfl)
      (prepareAuthM5RecvKC_eval_opk false S F.K_on _ _ _ muA.mst k j o msg rfl rfl (hInv.shadow.lists.mono (by dsimp only [F]; omega) (le_refl _) (le_refl _)))
      (fun _ hp => prepareAuthM5RecvOPKPrim_props false k j o msg muA.mst hp)
  | recvNoOPK k j l msg =>
    obtain ⟨hOn, _, _, _⟩ := hInv.ctr.online_step_bounds (t := .recvNoOPK k j l msg) trivial hroom
    exact hRecvArm false k j l.val msg _ (prepareAuthM5RecvNoOPKPrim false S k j l msg muA.mst) trivial (fun h => nomatch h) (fun h => nomatch h)
      (by rcases msg with ⟨⟨_, _, _, _ | _, _, _⟩, _, _, _⟩ <;> rfl)
      (prepareAuthM5RecvKC_eval_noOpk false S F.K_on _ _ _ muA.mst k j l msg rfl rfl (hInv.shadow.lists.mono (by dsimp only [F]; omega) (le_refl _) (le_refl _)))
      (fun _ hp => prepareAuthM5RecvNoOPKPrim_props false k j l msg muA.mst hp)

/-- Full Branch-A simulation from post-init state to final `Bool`, matching `prfAfterRun jt`
    conditioned on `secb`. -/
theorem prfHmacM5_branchA_eval (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) (jt : ℕ) (secb : Bool) :
    ((simulateQ (handlerImpl (prfHmacM5HandleC S (AuthKindFuels.ofBudget S b))) A.1.run).run
        ((embedVal authM5StateTy (authM5StateToVal (AuthM5State.empty S secb)),
          (emptyRoBothAvlE.eval (.nil : Env []))),
         embedVal intArmStateTy (.inl (armAStToVal jt (AuthM5MuAState.empty S secb) {}))) >>=
      fun p => (prfHmacM5FinishC (AuthKindFuels.ofBudget S b)).eval (.cons p.2 (.cons p.1 .nil))) =
    (prfMuRun jt (runWithMuStep (stepAuthM5MuAPrim S) A.1.run (AuthM5MuAState.empty S secb)) {} >>=
      fun (_, st) =>
        prfHmacFinish jt st.pending (st.pending.map (fun e => (e.1, e.2.1))).dedup >>=
        fun hit => pure (st.bad || hit)) := by
  set F := AuthKindFuels.ofBudget S b
  have hMain := simulateQ_handlerImpl_eq_runWithChalStepM5 (S := S) (b := b)
    (I := pqPrfHmacIface) pqPrfHmacIface_fwdU_eq
    (prfHmacM5HandleC S F) (fuseStep jt (stepAuthM5MuAPrim S)) (IntArmAInv S b · jt)
    (fun c sA sS t _ hroom hInv kA kS hK => prfHmacM5HandleC_step_A S b jt c sA sS t hroom hInv kA kS hK)
    A.1.run (fun _ => 0)
    ((embedVal authM5StateTy (authM5StateToVal (AuthM5State.empty S secb)),
      (emptyRoBothAvlE.eval (.nil : Env []))),
     embedVal intArmStateTy (.inl (armAStToVal jt (AuthM5MuAState.empty S secb) {})))
    (AuthM5MuAState.empty S secb, {})
    (fun _ => Nat.zero_le _)
    (fun j => by simpa [Nat.sub_zero] using boundedAdv_isQueryBoundP_auth S b A j)
    ⟨AuthCounterInv.zero b, AuthM5ShadowInv.empty S secb F.K_cap, rfl,
     by simp [AuthM5MuAState.empty], by simp [AuthM5MuAState.empty], ⟨by simp, by simp, by simp⟩⟩
    (fun p => (prfHmacM5FinishC F).eval (.cons p.2 (.cons p.1 .nil)))
    (fun p => prfHmacFinish jt p.2.2.pending (p.2.2.pending.map (fun e => (e.1, e.2.1))).dedup >>= fun hit => pure
        (p.2.2.bad || hit))
    (fun c' a sA' sS' hc' hInv' => by
      dsimp only [prfHmacM5FinishC]
      refine (liftM5Comp1_prfHmac_eval (m5IntFinishLegC F.K_on) (.snd .v0) ((.cons sA' (.cons a .nil)) : Env [intShadowStTy, .bool])).trans ?_
      have hProj : projVal intArmStateTy ((Expr.snd .v0 : Expr pqAtomicOps [intShadowStTy, .bool] _).eval (.cons sA' (.cons a .nil))) =
          .inl (armAStToVal jt sS'.1 sS'.2) := by simp only [Expr.eval, Expr.v0, Env.get, hInv'.arm_eq, projVal_embedVal]
      have hOn : c' 0 ≤ F.K_on := by have h0 := hc' 0; simp only [authSimBounds] at h0; dsimp only [F, AuthKindFuels.ofBudget]; omega
      rw [hProj]; dsimp only [m5IntFinishLegC]; simp only [caseSumV, Comp.eval, Expr.eval, Env.get_zero]
      rw [m5IntAFinishC_eval F.K_on (v (.zero : Var [armAStTy, intArmStateTy] armAStTy)) _ jt sS'.1 sS'.2 rfl (hInv'.mu_bnd.mono hOn).pending_le]
      exact id_map _)
  refine hMain.trans ?_
  have hRun : (runWithChalStepM5 (CSpec := prfHmacSpec) (fuseStep jt (stepAuthM5MuAPrim S)) A.1.run
      (AuthM5MuAState.empty S secb, {}) >>= fun p =>
        prfHmacFinish jt p.2.2.pending (p.2.2.pending.map (fun e => (e.1, e.2.1))).dedup >>=
          fun hit => pure (p.2.2.bad || hit)) =
      (prfMuRun jt (runWithMuStep (stepAuthM5MuAPrim S) A.1.run (AuthM5MuAState.empty S secb)) {} >>=
        fun (_, st) =>
          prfHmacFinish jt st.pending (st.pending.map (fun e => (e.1, e.2.1))).dedup >>=
            fun hit => pure (st.bad || hit)) := by
    rw [← runWithPrfHmacStep_eq_runWithChalStepM5, prfMuRun_runWithMuStep, bind_map_left]
  exact hRun

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntSimA
