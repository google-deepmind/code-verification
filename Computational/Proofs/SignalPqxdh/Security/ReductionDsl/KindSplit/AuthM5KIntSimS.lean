/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntSimA -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfHmacMu
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfSharedEval

/-!
# SendTag Arm Simulation for `prfHmacM5_1KeyKindProg`

Proves `prfHmacM5_branchS_eval`: running `prfHmacM5HandleC` + `prfHmacM5FinishC` from an initial
SendTag state `(empty, inr (inl (armSStToVal sIdx (AuthM5MonBState.empty S secb))))` reproduces
`runWithChalStepM5 (prfHmacSendTagStep S sIdx) A.1.run (AuthM5MonBState.empty S secb) >>=
fun (_, st) => pure st.forgedBNoHit`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntSimS

open OracleSpec OracleComp
open _root_.SignalPqxdh (Setup QueryBudget Bytes AuthQuery AuthResponse AuthAdversary BoundedAdv
  SessionId PreKeyBundleInput PreKeyMsg DRKey MessageKeys authSpec
  PrimBaseSpec prfHmacSpec sampleBytes32 sampleMessageKeys80
  firstMsgAD aeadMacInput authMaxMsgLen authMaxWireLen
  isAuthOnlineQuery isAuthRoQuery isAuthRoRootQuery)
open _root_.SignalPqxdh.Costed (authCodec pqPrfHmacIface)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface pqChalIface hmacPrfOracle PTag PSamp B
  drKeyV bundleV preKeyMsgV msgKeysV authRenc)
open _root_.SignalPqxdh.Security (PrfHmacSimSpec sameSaltKey etmBody
  prfHmacUnif prfHmacPrimQ prfHmacEvalQ embedUnif embedPrim primQ)
open _root_.Proofs.SignalPqxdh.Security (
  AuthM5State AuthM5MonBState PreparedAuthM5Send PreparedAuthM5Recv
  AuthM5RecvTag AuthM5RecvScheduleRes
  runWithChalStepM5 stepAuthM5OtherPrim prepareAuthM5SendPrim finishAuthM5SendNoP
  prepareAuthM5RecvOPKPrim prepareAuthM5RecvNoOPKPrim evalCorruptedTailMuPrim
  evalIdealRootCache evalAuthM5MonBRecvSchedulePrim finishSendTagChal prfHmacSendTagStep)
open _root_.SignalPqxdh.Security.AuthSubHops1to3 (evalHkdfRoPure evalRootKdfRoPure)
open _root_.ReductionDsl (Ty Var Expr Comp Env Iface handlerImpl pqAtomicSig pqAtomicOps PB)
open _root_.Computational.Proofs.ReductionDsl.StepSim (bumpPred)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (
  embedTy embedVal projVal tlPrfHmac aiPrfHmac projVal_embedVal)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (
  AuthKindFuels emptyRoBothAvlE authRespAtomicTy aNoneAtomicE)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase (
  authSimPred authSimBounds AuthCounterInv CacheStepAtMostOne dispatchAuthQ_eval_qenc dispatchAuthQEval)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (
  PT Ext v bindV letV caseOptV caseSumV eAny
  natEq natLt boolOr bytesBeq widenB catB takeKB
  sampleChal queryPrim liftPrimComp pqChalIface_liftP_eq
  sessionIdTy sessionIdToVal preKeyBundleTy preKeyBundleToVal preKeyMsgToVal
  drKeyTy drKeyToVal msgKeysTy msgKeysToVal principalEntryToVal idealAuthSessionTy idealAuthSessionToVal
  authRespTy authRespToVal authStateTy authStateToVal authHybridStateToVal
  sendQTy recvQTy peIkAPk pkbIkB pkbOpkB? pkmPqRatchetMsg pkmAeadCt
  iasSid iasSpqrSalt? iasDrKey iasRk1 iasCk1_1 asRoCache asRootRoCache ahsBase aNone
  eval_letC Ext.step_wk Ext.refl_wk Env.get_succ Env.get_zero
  queryPrim_eval evalPrimQ evalPrimOp
  boolOr_eval natEq_eval natLt_expr_eval bytesBeq_eval isSomeE isSomeE_eval
  firstMsgADE firstMsgADE_eval sameSaltKeyE sameSaltKeyE_eval widenB_eval catB_eval takeKB_eval
  hkdfRoC_eval rootRoC_eval)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac (
  embedPrim_bind embedPrim_map liftPrimComp_prfHmac_eval
  etmBodyE etmBody24E macInputE etmBodyE_eval etmBody24E_eval macInputE_eval queryHmacEval_eval)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (
  authM5StateTy authM5StateToVal RSM5 authM5ShadowStTy
  m5Irc m5Mkc iasAd iasAeadCt iasMsgPlainWire
  m5PersistPreparedSendE finishAuthM5SendNoPE
  preparedM5SendTy preparedM5SendToVal preparedM5RecvTy preparedM5RecvToVal
  m5RecvSchedResTy m5RecvSchedResToVal
  pmsUEntry pmsIsIdeal pmsBundle pmsDrKey pmsCk1_0 pmsSpqrCoins pmsEphAPk pmsMsgPlain pmsKeys7
  pmrSecrets pmrDhR pmrAd pmrMsg pmrIsUncorr pmrMatched? pmrSameEph pmrHstDec pmrTag
  m5InitPrin1KeyB m5CorruptB m5GenSpkB m5GenOpkB m5RegisterB)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseSim (
  boundedAdv_isQueryBoundP_auth simulateQ_handlerImpl_eq_runWithChalStepM5
  AuthM5ListsBounded AuthM5ShadowInv
  roM5ShadowArmC_sim_bind roRootM5ShadowArmC_sim_bind
  m5PersistPreparedSendE_eval finishAuthM5SendNoPE_eval
  m5InitPrin1KeyB_eval m5CorruptB_eval m5GenSpkB_eval m5GenOpkB_eval m5RegisterB_eval
  prepareAuthM5SendKC_eval
  prepareAuthM5RecvKC_eval_opk prepareAuthM5RecvKC_eval_noOpk finishAuthM5RecvKC_eval
  evalIdealRootCacheKC_eval evalCorruptedTailKC_eval
  evalHkdfRoPure_cacheStep evalRootKdfRoPure_cacheStep
  stepAuthM5OtherPrim_online_bounded prepareAuthM5SendPrim_cacheStep
  finishAuthM5SendNoP_bounded
  prepareAuthM5RecvOPKPrim_props prepareAuthM5RecvNoOPKPrim_props
  evalIdealRootCache_length_le authM5RecvTag_finishPrim_bounded)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt (
  armSStTy armBStTy intArmStateTy intShadowStTy armSStToVal
  armSSIdx armSSendCount armSNonB2 armSForged armSMk
  addNonB2IfSBAtomicE m5IntSSendTailC m5IntSCheckDecC m5IntSRecvSchedC
  m5IntSendKC m5IntRecvKC m5IntFinishLegC
  m5IntBaseArmC m5IntSendArmC m5IntRecvArmC prfHmacM5HandleC prfHmacM5FinishC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntSimA (
  pqPrfHmacIface_fwdU_eq sampleChal_prfHmac_bytes32_eval sampleChal_prfHmac_msgKeys80_eval
  embedPrim_pure mem_support_embedPrim mem_support_embedUnif
  liftM5Comp1_prfHmac_eval
  bumpSendCountIfSE_eval_inr_inl addNonB2IfSBAtomicE_eval_inr_inl
  m5IntBaseArmC_sim_bind m5IntOnlineArm_sim_bind)

/-! ## Section 1: Small Helpers and SendTag Invariant -/

theorem list_any_beq_eq_contains {α : Type} [BEq α] [LawfulBEq α] (l : List α) (x : α) :
    l.any (fun k => k == x) = l.contains x := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.any_cons, List.contains_cons, ih]
    by_cases h : a = x <;> simp [h, beq_false_of_ne, Ne.symm]

private theorem evalCorruptedTailMuPrim_bind_monB {S : Setup}
    (drKey : DRKey) (rk1 ck1_0 : Bytes) (p : PreparedAuthM5Recv S)
    (rc' : List (Bytes × DRKey)) (rrc' : List ((Bytes × Bytes) × Bytes × Bytes))
    (irc' : List ((SessionId S × Bytes) × Bytes × Bytes))
    (mkc' : List ((SessionId S × List.Vector UInt8 32) × MessageKeys)) (nonB2' : List Bytes) :
    (evalCorruptedTailMuPrim drKey rk1 ck1_0 p >>= fun opt => pure ((opt, rc', rrc', irc', mkc'), nonB2', false)) =
      (primQ (.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg) >>= fun sp? =>
        match sp? with
        | none => pure ((none, rc', rrc', irc', mkc'), nonB2', false)
        | some (_, spqrSalt?) =>
          primQ (.chainKdfSeed ck1_0) >>= fun mkSeed => primQ (.chainKdfNext ck1_0) >>= fun ck1_1 =>
          primQ (.deriveMsgKeys mkSeed spqrSalt?) >>= fun mk => primQ (.aeadDec mk p.ad p.msg.aeadCt) >>= fun dec? =>
          match dec? with
          | none => pure ((none, rc', rrc', irc', mkc'), nonB2', false)
          | some pt => pure ((some (drKey, rk1, ck1_1, pt), rc', rrc', irc', mkc'), nonB2', false)) := by
  unfold evalCorruptedTailMuPrim; simp only [bind_assoc]
  refine bind_congr fun sp? => ?_; rcases sp? with _ | ⟨_, _⟩
  · exact pure_bind _ _
  · simp only [bind_assoc]; exact bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => bind_congr fun dec? => by cases dec? <;> exact pure_bind _ _

/-- SendTag simulation invariant relating atomic shadow state `sA` and `AuthM5MonBState`. -/
structure IntArmSInv (S : Setup) (b : QueryBudget) (c : Fin 4 → ℕ) (sIdx : ℕ)
    (sA : intShadowStTy.denote) (bSt : AuthM5MonBState S) : Prop where
  ctr : AuthCounterInv b c
  shadow : AuthM5ShadowInv (AuthKindFuels.ofBudget S b).K_cap (c 0) (c 0 + c 1) (c 0 + c 2)
    bSt.mst sA.1
  arm_eq : sA.2 = embedVal intArmStateTy (.inr (.inl (armSStToVal sIdx bSt)))
  nonB2_le : bSt.nonB2RootKeys.length ≤ c 0 + c 2

/-! ## Section 2: SendTag DSL Component Evaluation Lemmas -/

theorem m5IntSSendTailC_eval {S : Setup} {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy) (sSt : Var Γ₃ armSStTy)
    [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] [h₃ : Ext Γ₃ Δ]
    (env : Env Δ) (sIdx : ℕ) (pv : PreparedAuthM5Send S) (bSt : AuthM5MonBState S)
    (hp : Env.get env (h₁.wk p) = preparedM5SendToVal pv)
    (hm : Env.get env (h₂.wk mst) = authM5StateToVal bSt.mst)
    (hs : Env.get env (h₃.wk sSt) = armSStToVal sIdx bSt) :
    (m5IntSSendTailC p mst sSt (Δ := Δ)).eval env =
      (fun r : AuthResponse × AuthM5MonBState S =>
        ((authRespToVal r.1, authM5StateToVal r.2.mst), armSStToVal sIdx r.2)) <$>
      finishSendTagChal sIdx pv bSt := by
  unfold m5IntSSendTailC finishSendTagChal
  set nonB2' : List Bytes := if pv.isIdealSend then bSt.nonB2RootKeys else pv.drKey.rootKey :: bSt.nonB2RootKeys
  have hNbEval : (Expr.ite (pmsIsIdeal (v p)) (armSNonB2 (v sSt)) (Expr.cons (Expr.fst (pmsDrKey (v p))) (armSNonB2 (v sSt)))).eval env = nonB2' := by
    simp only [Expr.eval, v, hp, hs, preparedM5SendToVal, drKeyToVal, drKeyV, armSStToVal, nonB2']
  have hScEval : (Expr.add (armSSendCount (v sSt)) (.nat 1)).eval (.cons nonB2' env : Env (.list (B 32) :: Δ)) = bSt.sendCount + 1 := by
    simp [v, Ext.step_wk, Expr.eval, Env.get_succ, hs, armSStToVal]
  simp only [letV, eval_letC, hNbEval, hScEval, bindV, Comp.eval]
  have hIdEval : (pmsIsIdeal (v p)).eval (.cons (bSt.sendCount + 1) (.cons nonB2' env) : Env (.nat :: .list (B 32) :: Δ)) = pv.isIdealSend := by
    simp [v, Ext.step_wk, Expr.eval, Env.get_succ, hp, preparedM5SendToVal]
  have hCkEq :
      ((Comp.ite (pmsIsIdeal (v p))
          (bindV (sampleChal .bytes32) fun ms => bindV (sampleChal .bytes32) fun cn => .ret (.pair (v ms) (v cn)))
          (bindV (liftPrimComp (queryPrim .chainKdfSeed (pmsCk1_0 (v p)))) fun ms =>
           bindV (liftPrimComp (queryPrim .chainKdfNext (pmsCk1_0 (v p)))) fun cn => .ret (.pair (v ms) (v cn))) :
          Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface (.nat :: .list (B 32) :: Δ) (.prod (B 32)
              (B 32))).eval
          (.cons (bSt.sendCount + 1) (.cons nonB2' env))) =
        (if pv.isIdealSend then do let ms ← prfHmacUnif sampleBytes32; let cn ← prfHmacUnif sampleBytes32; pure (ms, cn)
          else do let ms ← prfHmacPrimQ (.chainKdfSeed pv.ck1_0); let cn ← prfHmacPrimQ (.chainKdfNext pv.ck1_0); pure (ms, cn)) := by
    simp only [Comp.eval, hIdEval]; cases pv.isIdealSend with
    | true =>
      simp only [↓reduceIte, bindV, Comp.eval, sampleChal_prfHmac_bytes32_eval]
      exact bind_congr fun _ => bind_congr fun _ => by simp [v, Ext.step_wk, Ext.refl_wk, Expr.eval, Env.get_zero, Env.get_succ]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, bindV, Comp.eval, liftPrimComp_prfHmac_eval, queryPrim_eval,
          evalPrimQ, evalPrimOp]
      rw [show (pmsCk1_0 (v p)).eval (.cons (bSt.sendCount + 1) (.cons nonB2' env) : Env (.nat :: .list (B 32) :: Δ)) = pv.ck1_0 by simp [v, Ext.step_wk, Expr.eval, Env.get_succ, hp, preparedM5SendToVal]]
      refine bind_congr fun ms => ?_
      rw [show (pmsCk1_0 (v p)).eval (.cons ms (.cons (bSt.sendCount + 1) (.cons nonB2' env)) : Env (B 32 :: .nat :: .list (B 32) :: Δ)) = pv.ck1_0 by simp [v, Ext.step_wk, Expr.eval, Env.get_succ, hp, preparedM5SendToVal]]
      exact bind_congr fun _ => by simp only [v, Ext.step_wk, Ext.refl_wk, Expr.eval, Env.get_zero, Env.get_succ]
  rw [map_bind]; refine (congrArg (· >>= _) hCkEq).trans (bind_congr fun ⟨mkSeed, ck1_1⟩ => ?_)
  let ΔCk : List PT := .prod (B 32) (B 32) :: .nat :: .list (B 32) :: Δ
  let envCk : Env ΔCk := .cons (mkSeed, ck1_1) (.cons (bSt.sendCount + 1) (.cons nonB2' env))
  simp only [liftPrimComp_prfHmac_eval, queryPrim_eval, evalPrimQ, evalPrimOp, map_bind]
  have hPair : (Expr.pair (Expr.snd (Expr.snd (pmsDrKey (v p)))) (pmsSpqrCoins (v p))).eval envCk = (pv.drKey.pqrKey, pv.spqrCoins) := by
    simp [envCk, v, Ext.step_wk, Expr.eval, Env.get_succ, hp, preparedM5SendToVal, drKeyToVal, drKeyV]
  dsimp only [envCk] at hPair; rw [hPair]
  refine bind_congr fun sp? => ?_; rcases sp? with _ | ⟨pqrStA, spqrSalt?, pqMsg⟩
  · simp only [caseOptV, Comp.eval, v, Ext.step_wk, Ext.refl_wk, Expr.eval, Env.get_zero, Env.get_succ, aNone,
        authRespToVal, authRenc, hs, armSStToVal, map_pure]
    rw [m5PersistPreparedSendE_eval _ _ _ bSt.mst pv (by simp [Expr.eval, Env.get_succ, hm]) (by simp [Expr.eval, Env.get_succ, hp])]; rfl
  · set ad := firstMsgAD pv.uEntry.ikAPk pv.bundle.ikB pv.ephAPk pqMsg
    let ΔSp : List PT := .prod (B 32) (.prod (.opt (B 32)) (B authMaxWireLen)) :: .opt (.prod (B 32) (.prod (.opt
        (B 32)) (B authMaxWireLen))) :: ΔCk
    let envSp : Env ΔSp := .cons (pqrStA, (spqrSalt?, pqMsg)) (.cons (some (pqrStA, (spqrSalt?, pqMsg))) envCk)
    have hAd : (firstMsgADE (peIkAPk (pmsUEntry (v p))) (pkbIkB (pmsBundle (v p))) (pmsEphAPk (v p)) (.snd (.snd (v (.zero : Var ΔSp _))))).eval envSp = ad := by
      simp only [envSp, envCk, firstMsgADE_eval, peIkAPk, pkbIkB, pmsUEntry, pmsBundle, pmsEphAPk, pmsKeys7,
        v, Expr.eval, Ext.step_wk, Ext.refl_wk, Env.get_succ, Env.get_zero, hp, preparedM5SendToVal, principalEntryToVal, preKeyBundleToVal, bundleV, ad]
    have hId2 : (pmsIsIdeal (v p)).eval (.cons ad envSp : Env (B 8318 :: ΔSp)) = pv.isIdealSend := by
      simp [envSp, envCk, v, Ext.step_wk, Expr.eval, Env.get_succ, hp, preparedM5SendToVal]
    dsimp only [envSp, envCk] at hAd hId2
    simp only [caseOptV, Comp.eval, eval_letC]
    have hV0 : (v (.zero : Var (.opt (.prod (B 32) (.prod (.opt (B 32)) (B authMaxWireLen))) :: ΔCk) _)).eval
        ((.cons (some (pqrStA, (spqrSalt?, pqMsg))) envCk) : Env (.opt (.prod (B 32) (.prod (.opt (B 32))
            (B authMaxWireLen))) :: ΔCk)) = some (pqrStA, (spqrSalt?, pqMsg)) := rfl
    dsimp only [envCk] at hV0; rw [hV0]; dsimp only; rw [hAd, hId2]
    have hEncArg : ∀ mk : MessageKeys,
        (Expr.pair (v (.zero : Var (msgKeysTy :: B 8318 :: ΔSp) _)) (Expr.pair (v (.zero : Var (B 8318 :: ΔSp) _)) (pmsMsgPlain (v p)))).eval
          (.cons (msgKeysToVal mk) (.cons ad envSp) : Env (msgKeysTy :: B 8318 :: ΔSp)) = (msgKeysToVal mk, (ad, pv.msgPlain)) := fun _ => by
      simp [envSp, envCk, v, Ext.step_wk, Ext.refl_wk, Expr.eval, Env.get_zero, Env.get_succ, hp, preparedM5SendToVal]
    cases hId : pv.isIdealSend with
    | true =>
      simp only [↓reduceIte, sampleChal_prfHmac_msgKeys80_eval, liftPrimComp_prfHmac_eval, queryPrim_eval, evalPrimQ,
          evalPrimOp, map_bind]
      refine (bind_map_left _ _ _).trans (bind_congr fun mk => ?_)
      have hEA := hEncArg mk; dsimp only [envSp, envCk] at hEA; rw [hEA]
      refine bind_congr fun ct0 => ?_
      let ΔCt0 : List PT := B 8184 :: msgKeysTy :: B 8318 :: ΔSp
      let envCt0 : Env ΔCt0 := .cons ct0 (.cons (msgKeysToVal mk) (.cons ad envSp))
      have hLt : (natLt (armSSendCount (v sSt)) (armSSIdx (v sSt))).eval envCt0 = decide (bSt.sendCount < sIdx) := by
        rw [natLt_expr_eval]; simp [envCt0, envSp, envCk, v, Ext.step_wk, Expr.eval, Env.get_succ, hs, armSStToVal]
      have hEqN : (natEq (armSSendCount (v sSt)) (armSSIdx (v sSt))).eval envCt0 = (bSt.sendCount == sIdx) := by
        rw [natEq_eval]; simp [envCt0, envSp, envCk, v, Ext.step_wk, Expr.eval, Env.get_succ, hs, armSStToVal]
      have hFinish : ∀ aeadCt : Bytes,
          (finishAuthM5SendNoPE (v p) (.fst (v (.zero : Var ΔCk _))) (.snd (v (.zero : Var ΔCk _)))
              (.fst (.snd (v (.zero : Var ΔSp _)))) (.snd (.snd (v (.zero : Var ΔSp _))))
              (v (.zero : Var (msgKeysTy :: B 8318 :: ΔSp) _)) (v (.zero : Var (B 8318 :: ΔSp) _))
              (v (.zero : Var (B (8184 + 8) :: ΔCt0) _)) (pmsMsgPlain (v p)) (v mst)).eval (.cons aeadCt envCt0 : Env
                  (B (8184 + 8) :: ΔCt0)) =
          (fun r => (authRespToVal r.1, authM5StateToVal r.2))
            (finishAuthM5SendNoP pv.sid pv.uEntry pv.peerPrincipal? pv.isFreshPeer true pv.bundle pv.m0 pv.m1 pv.ekASk pv.ekAPk pv.ss pv.kemCt
              pv.ephASk pv.ephAPk pv.spkHon pv.opkHon pv.pqspkHon pv.drKey pv.rk1 pv.ck1_0 mkSeed ck1_1 spqrSalt? pqMsg mk ad aeadCt pv.msgPlain pv.roCache' pv.rootRoCache' bSt.mst) := fun aeadCt => by
        have hF := finishAuthM5SendNoPE_eval (v p) (.fst (v (.zero : Var ΔCk _))) (.snd (v (.zero : Var ΔCk _)))
          (.fst (.snd (v (.zero : Var ΔSp _)))) (.snd (.snd (v (.zero : Var ΔSp _))))
          (v (.zero : Var (msgKeysTy :: B 8318 :: ΔSp) _)) (v (.zero : Var (B 8318 :: ΔSp) _))
          (v (.zero : Var (B (8184 + 8) :: ΔCt0) _)) (pmsMsgPlain (v p)) (v mst) (.cons aeadCt envCt0 : Env (B
              (8184 + 8) :: ΔCt0))
          pv mkSeed ck1_1 spqrSalt? pqMsg mk ad aeadCt pv.msgPlain bSt.mst
          (by simp [envCt0, envSp, envCk, v, Ext.step_wk, Expr.eval, Env.get_succ, hp]) rfl rfl rfl rfl rfl rfl rfl
          (by simp [envCt0, envSp, envCk, v, Ext.step_wk, Expr.eval, Env.get_succ, hp, preparedM5SendToVal])
          (by simp [envCt0, envSp, envCk, v, Ext.step_wk, Expr.eval, Env.get_succ, hm])
        rwa [hId] at hF
      have hTagV : ∀ t : Bytes, (catB 8184 8 (etmBody24E (v (.zero : Var ΔCt0 _))) (takeKB 32 8 (v (.zero : Var
          (B 32 :: ΔCt0) _)))).eval
          (.cons t envCt0 : Env (B 32 :: ΔCt0)) = etmBody ct0 ++ t.take 8 := fun _ => by
        simp [envCt0, catB_eval, etmBody24E_eval, takeKB_eval, v, Ext.step_wk, Ext.refl_wk, Expr.eval, Env.get_zero,
            Env.get_succ]
      dsimp only [envCt0, envSp, envCk] at hLt hEqN hFinish hTagV; simp only [hLt, hEqN]
      by_cases hScLt : bSt.sendCount < sIdx
      · simp only [hScLt, decide_true, ↓reduceIte, sampleChal_prfHmac_bytes32_eval, bind_assoc]
        refine (bind_assoc _ _ _).trans (bind_congr fun t => (pure_bind _ _).trans ?_)
        rw [hTagV t, pure_bind]; simp only [Expr.eval]; rw [hFinish]
        simp only [v, Ext.step_wk, Ext.refl_wk, Expr.eval, Env.get_zero, Env.get_succ, hs, armSStToVal, map_pure]; rfl
      · simp only [hScLt, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hScEq : bSt.sendCount = sIdx
        · simp only [beq_iff_eq.mpr hScEq, ↓reduceIte, bind_assoc, queryHmacEval_eval]
          have hMacArg : (macInputE (v (.zero : Var (B 8318 :: ΔSp) _)) (etmBodyE (widenB 8184 8 (v (.zero : Var ΔCt0 _))))).eval envCt0 = aeadMacInput ad (etmBody ct0) := by
            rw [macInputE_eval]; exact congrArg₂ aeadMacInput rfl ((etmBodyE_eval _ envCt0).trans (congrArg etmBody (widenB_eval _ _ _ envCt0)))
          dsimp only [envCt0, envSp, envCk] at hMacArg; rw [hMacArg]
          refine (bind_assoc _ _ _).trans (bind_congr fun t => (pure_bind _ _).trans ?_)
          rw [hTagV t, pure_bind]; simp only [Expr.eval]; rw [hFinish]
          simp only [v, Ext.step_wk, Ext.refl_wk, Expr.eval, Env.get_zero, Env.get_succ, hs, armSStToVal, map_pure]; rfl
        · simp only [beq_false_of_ne hScEq, Bool.false_eq_true, ↓reduceIte]
          have hW : (widenB 8184 8 (v (.zero : Var ΔCt0 _))).eval envCt0 = ct0 := by simp [envCt0, widenB_eval, v, Ext.refl_wk, Expr.eval, Env.get_zero]
          dsimp only [envCt0, envSp, envCk] at hW; rw [hW]
          refine (pure_bind ct0 _).trans ?_; rw [pure_bind]; simp only [Expr.eval]; rw [hFinish]
          simp only [v, Ext.step_wk, Ext.refl_wk, Expr.eval, Env.get_zero, Env.get_succ, hs, armSStToVal, map_pure]; rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, liftPrimComp_prfHmac_eval, queryPrim_eval, evalPrimQ, evalPrimOp,
          embedPrim_map, map_bind]
      have hDmArg : (Expr.pair (.fst (v (.zero : Var ΔCk _))) (.fst (.snd (v (.zero : Var ΔSp _))))).eval (.cons ad envSp : Env (B 8318 :: ΔSp)) = (mkSeed, spqrSalt?) := by
        simp [envSp, envCk, v, Ext.step_wk, Ext.refl_wk, Expr.eval, Env.get_zero, Env.get_succ]
      dsimp only [envSp, envCk] at hDmArg; rw [hDmArg]
      refine (bind_map_left _ _ _).trans (bind_congr fun mk => ?_)
      have hEA := hEncArg mk; dsimp only [envSp, envCk] at hEA; rw [hEA]
      refine bind_congr fun ct => ?_
      let ΔCt : List PT := B authMaxWireLen :: msgKeysTy :: B 8318 :: ΔSp
      let envCt : Env ΔCt := .cons ct (.cons (msgKeysToVal mk) (.cons ad envSp))
      have hF := finishAuthM5SendNoPE_eval (v p) (.fst (v (.zero : Var ΔCk _))) (.snd (v (.zero : Var ΔCk _)))
        (.fst (.snd (v (.zero : Var ΔSp _)))) (.snd (.snd (v (.zero : Var ΔSp _))))
        (v (.zero : Var (msgKeysTy :: B 8318 :: ΔSp) _)) (v (.zero : Var (B 8318 :: ΔSp) _))
        (v (.zero : Var ΔCt _)) (pmsMsgPlain (v p)) (v mst) envCt
        pv mkSeed ck1_1 spqrSalt? pqMsg mk ad ct pv.msgPlain bSt.mst
        (by simp [envCt, envSp, envCk, v, Ext.step_wk, Expr.eval, Env.get_succ, hp]) rfl rfl rfl rfl rfl rfl rfl
        (by simp [envCt, envSp, envCk, v, Ext.step_wk, Expr.eval, Env.get_succ, hp, preparedM5SendToVal])
        (by simp [envCt, envSp, envCk, v, Ext.step_wk, Expr.eval, Env.get_succ, hm])
      rw [hId] at hF; dsimp only [envCt, envSp, envCk] at hF; simp only [Expr.eval]; rw [hF]
      simp only [v, Ext.step_wk, Ext.refl_wk, Expr.eval, Env.get_zero, Env.get_succ, hs, armSStToVal, map_pure]; rfl

theorem m5IntSCheckDecC_eval {Δ : List PT}
    (pqrKey ck0 : Expr pqxdhOps Δ (B 32)) (ad : Expr pqxdhOps Δ (B 8318))
    (pqMsg aeadCt : Expr pqxdhOps Δ (B authMaxWireLen)) (env : Env Δ) :
    (m5IntSCheckDecC pqrKey ck0 ad pqMsg aeadCt).eval env =
      (primQ (.spqrInitRecv (pqrKey.eval env) (pqMsg.eval env)) >>= fun sp? =>
        match sp? with
        | none => pure false
        | some (_, spqrSalt?) =>
          primQ (.chainKdfSeed (ck0.eval env)) >>= fun mkSeed =>
          primQ (.deriveMsgKeys mkSeed spqrSalt?) >>= fun mk =>
          primQ (.aeadDec mk (ad.eval env) (aeadCt.eval env)) >>= fun dec => pure dec.isSome) := by
  unfold m5IntSCheckDecC
  simp only [letV, bindV, caseOptV, eval_letC, Comp.eval, queryPrim_eval, evalPrimQ, evalPrimOp, v, Ext.step_wk,
      Ext.refl_wk, Expr.eval, Env.get_zero, Env.get_succ]
  refine bind_congr fun sp? => ?_; rcases sp? with _ | ⟨_, _⟩
  · rfl
  · refine bind_congr fun _ => (bind_map_left _ _ _).trans (bind_congr fun _ => ?_)
    simp only [msgKeysToVal, msgKeysV]
    exact bind_congr fun _ => by simp [isSomeE_eval, Expr.eval, Env.get_zero]

theorem m5IntSRecvSchedC_eval {S : Setup} (K_on K_ro : ℕ) {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (p : Var Γ₂ preparedM5RecvTy) (sSt : Var Γ₃ armSStTy)
    [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] [h₃ : Ext Γ₃ Δ]
    (env : Env Δ) (sIdx : ℕ) (bSt : AuthM5MonBState S) (pv : PreparedAuthM5Recv S)
    (hm : Env.get env (h₁.wk mst) = authM5StateToVal bSt.mst)
    (hp : Env.get env (h₂.wk p) = preparedM5RecvToVal pv)
    (hs : Env.get env (h₃.wk sSt) = armSStToVal sIdx bSt)
    (hRo : pv.hstDec.base.roCache.length ≤ K_ro) (hRt : pv.hstDec.base.rootRoCache.length ≤ K_ro)
    (hIrc : bSt.mst.idealRootCache.length ≤ K_on) (hNb : bSt.nonB2RootKeys.length ≤ K_ro) :
    (m5IntSRecvSchedC K_on K_ro mst p sSt (Δ := Δ)).eval env =
      (fun r : AuthM5RecvScheduleRes S × List Bytes × Bool =>
        (m5RecvSchedResToVal r.1,
            armSStToVal sIdx { bSt with nonB2RootKeys := r.2.1, forgedBNoHit := bSt.forgedBNoHit || r.2.2 })) <$>
      evalAuthM5MonBRecvSchedulePrim bSt pv := by
  have hPq : (env.get (h₂.wk p)).2.2.2.2.2.2.1.2.2.1 = pv.msg.pqRatchetMsg := by simp [hp, preparedM5RecvToVal, preKeyMsgToVal, preKeyMsgV]
  have hAd : (env.get (h₂.wk p)).2.2.2.2.2.1 = pv.ad := by simp [hp, preparedM5RecvToVal]
  have hCt : (env.get (h₂.wk p)).2.2.2.2.2.2.1.2.2.2 = pv.msg.aeadCt := by simp [hp, preparedM5RecvToVal, preKeyMsgToVal, preKeyMsgV]
  unfold m5IntSRecvSchedC evalAuthM5MonBRecvSchedulePrim
  simp only [letV, caseOptV, eval_letC, Comp.eval, ahsBase, pmrHstDec, pmrMatched?, v, Expr.eval, Ext.step_wk,
      Env.get_succ, hp, preparedM5RecvToVal, authHybridStateToVal]
  cases hM : pv.matchedSess? with
  | none =>
    simp only [Option.map_none, bindV, Comp.eval, map_bind]
    rw [hkdfRoC_eval S K_ro (.zero : Var (authStateTy :: Δ) authStateTy) (pmrSecrets (.var (h₂.wk p).succ)) (.cons (authStateToVal pv.hstDec.base) env) pv.hstDec.base rfl hRo,
      show (pmrSecrets (.var (h₂.wk p).succ)).eval ((.cons (authStateToVal pv.hstDec.base) env) : Env (authStateTy :: Δ)) = pv.secrets by simp [Expr.eval, Env.get_succ, hp, preparedM5RecvToVal], bind_map_left]
    refine bind_congr fun rDr => ?_
    let ΔDr : List PT := .prod drKeyTy (.list (.prod (B 192) drKeyTy)) :: authStateTy :: Δ
    let envDr : Env ΔDr := .cons (Prod.map drKeyToVal (List.map (Prod.map id drKeyToVal)) rDr) (.cons
        (authStateToVal pv.hstDec.base) env)
    simp only [Ext.refl_wk]
    have hRoot := rootRoC_eval S K_ro (.zero : Var (authStateTy :: Δ) authStateTy) (.fst (.fst (.var (.zero : Var ΔDr _)))) (pmrDhR (.var (h₂.wk p).succ.succ)) envDr pv.hstDec.base rfl hRt
    rw [show (Expr.fst (Expr.fst (.var (.zero : Var ΔDr _))) : Expr pqxdhOps ΔDr (B 32)).eval envDr = rDr.1.rootKey by simp [envDr, Expr.eval, Env.get_zero, drKeyToVal, drKeyV],
      show (pmrDhR (.var (h₂.wk p).succ.succ)).eval envDr = pv.dhRatchet by simp [envDr, Expr.eval, Env.get_succ, hp, preparedM5RecvToVal]] at hRoot
    dsimp only [envDr] at hRoot; rw [hRoot]
    refine bind_congr fun rRk => ?_; simp only [Expr.eval, Env.get_succ, hp, preparedM5RecvToVal]
    cases pv.isUncorruptedHonestSender with
    | true =>
      simp only [↓reduceIte, eAny, Expr.eval, Env.get_succ, Env.get_zero, bytesBeq_eval, hs, armSStToVal, Prod.map,
          drKeyToVal, drKeyV, List.take_of_length_le hNb, list_any_beq_eq_contains, map_bind]
      cases bSt.nonB2RootKeys.contains rDr.1.rootKey
      · simp only [Bool.false_eq_true, ↓reduceIte]; rw [m5IntSCheckDecC_eval]
        simp only [Expr.eval, Env.get_succ, Env.get_zero, pkmPqRatchetMsg, pkmAeadCt, pmrMsg, pmrAd]; rw [hPq]
        exact congrArg₂ (· >>= ·) (bind_congr fun sp? => by rcases sp? with _ | ⟨_, _⟩; rfl; exact bind_congr fun _ => bind_congr fun _ => by rw [hAd, hCt])
          (funext fun _ => by simp only [Expr.eval, Env.get_succ, Env.get_zero, boolOr_eval, hm, hs, authM5StateToVal, armSStToVal, map_pure, m5RecvSchedResToVal]; rfl)
      · simp only [↓reduceIte, pure_bind, Expr.eval, Env.get_succ, Env.get_zero, boolOr_eval, hm, hs,
            authM5StateToVal, armSStToVal, map_pure, m5RecvSchedResToVal]
        rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine Eq.trans ?_ (congrArg ((fun r : AuthM5RecvScheduleRes S × List Bytes × Bool =>
          (m5RecvSchedResToVal r.1,
              armSStToVal sIdx { bSt with nonB2RootKeys := r.2.1, forgedBNoHit := bSt.forgedBNoHit || r.2.2 })) <$> ·)
        ((evalCorruptedTailMuPrim_bind_monB rDr.1 rRk.1.1 rRk.1.2 pv rDr.2 rRk.2 bSt.mst.idealRootCache bSt.mst.mkSaltCache (rDr.1.rootKey :: bSt.nonB2RootKeys)).trans
          (bind_congr fun sp? => by rcases sp? with _ | ⟨_, _⟩; rfl; exact bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => bind_congr fun dec? => by cases dec? <;> rfl)))
      rw [map_bind, evalCorruptedTailKC_eval _ _ _ _ _ _ _ rDr.1 rRk.1.1 rRk.1.2 pv rfl rfl rfl
          (by simp [Expr.eval, Env.get_succ, hp, preparedM5RecvToVal])
          (by simp [pkmPqRatchetMsg, pmrMsg, Expr.eval, Env.get_succ, hp, preparedM5RecvToVal, preKeyMsgToVal, preKeyMsgV])
          (by simp [pkmAeadCt, pmrMsg, Expr.eval, Env.get_succ, hp, preparedM5RecvToVal, preKeyMsgToVal, preKeyMsgV]), bind_map_left]
      exact bind_congr fun opt => by simp only [Env.get_zero, hm, hs, authM5StateToVal, armSStToVal, drKeyToVal, drKeyV, Bool.or_false, map_pure, m5RecvSchedResToVal]; cases opt <;> rfl
  | some s =>
    simp only [Option.map_some]; cases pv.sameEph with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, bindV, Comp.eval, map_bind]
      rw [evalIdealRootCacheKC_eval K_on _ _ _ _ bSt.mst.idealRootCache s.sid pv.dhRatchet
          (by simp [Expr.eval, Env.get_succ, hm, authM5StateToVal]) (by simp [iasSid, Expr.eval, Env.get_zero, idealAuthSessionToVal])
          (by simp [Expr.eval, Env.get_succ, hp, preparedM5RecvToVal]) hIrc, bind_map_left]
      refine bind_congr fun _ => ?_; rw [m5IntSCheckDecC_eval]
      simp only [Prod.map, id_eq, Ext.refl_wk, Expr.eval, Env.get_succ, Env.get_zero, iasDrKey, pkmPqRatchetMsg,
          pkmAeadCt, pmrMsg, pmrAd, idealAuthSessionToVal, drKeyToVal, drKeyV]
      rw [hPq]
      exact congrArg₂ (· >>= ·) (bind_congr fun sp? => by rcases sp? with _ | ⟨_, _⟩; rfl; exact bind_congr fun _ => bind_congr fun _ => by rw [hAd, hCt])
        (funext fun _ => by simp only [Expr.eval, Env.get_succ, Env.get_zero, boolOr_eval, asRoCache, asRootRoCache, hm, hs, authM5StateToVal, authStateToVal, armSStToVal, map_pure, m5RecvSchedResToVal]; rfl)
    | true =>
      simp only [↓reduceIte, bindV, Comp.eval, queryPrim_eval, evalPrimQ, evalPrimOp, iasDrKey, pkmPqRatchetMsg,
          pmrMsg, Expr.eval, Ext.refl_wk, Env.get_succ, Env.get_zero, idealAuthSessionToVal, drKeyToVal, drKeyV, map_bind]
      rw [hPq]; refine bind_congr fun sp? => ?_; rcases sp? with _ | ⟨pqrStB, spqrSalt?⟩
      · simp only [Expr.eval, Env.get_succ, Env.get_zero, asRoCache, asRootRoCache, hm, hs, authM5StateToVal, authStateToVal, armSStToVal, Bool.or_false, map_pure, m5RecvSchedResToVal]; rfl
      · let ΔSp : List PT := .prod (B 32) (.opt (B 32)) :: .opt (.prod (B 32) (.opt (B 32))) :: idealAuthSessionTy :: authStateTy :: Δ
        let envSp : Env ΔSp := .cons (pqrStB, spqrSalt?) (.cons (some (pqrStB, spqrSalt?)) (.cons (idealAuthSessionToVal s) (.cons (authStateToVal pv.hstDec.base) env)))
        have hSaltEq : (sameSaltKeyE (.snd (.var .zero)) (iasSpqrSalt? (.var (.succ (.succ .zero))))).eval envSp = sameSaltKey spqrSalt? s.spqrSalt? := by
          rw [sameSaltKeyE_eval]; simp [envSp, iasSpqrSalt?, Expr.eval, Env.get_zero, Env.get_succ, idealAuthSessionToVal]
        have hAdEq : (bytesBeq 8318 (pmrAd (v p)) (iasAd (.var (.succ (.succ .zero))))).eval envSp = (pv.ad == s.ad) := by
          rw [bytesBeq_eval]; simp [envSp, iasAd, v, Expr.eval, Ext.step_wk, Env.get_succ, hp, preparedM5RecvToVal, idealAuthSessionToVal]
        have hCtEq : (bytesBeq authMaxWireLen (pkmAeadCt (pmrMsg (v p))) (iasAeadCt (.var (.succ (.succ .zero))))).eval envSp = (pv.msg.aeadCt == s.aeadCt) := by
          rw [bytesBeq_eval]; simp [envSp, pkmAeadCt, pmrMsg, iasAeadCt, v, Expr.eval, Ext.step_wk, Env.get_succ, hp, preparedM5RecvToVal, preKeyMsgToVal, preKeyMsgV, idealAuthSessionToVal]
        simp only [envSp, v, Ext.step_wk, idealAuthSessionToVal, drKeyToVal, drKeyV] at hSaltEq hAdEq hCtEq
        simp only [hSaltEq, hAdEq, hCtEq]
        cases (sameSaltKey spqrSalt? s.spqrSalt? && (pv.ad == s.ad) && (pv.msg.aeadCt == s.aeadCt)) <;>
          (simp only [Bool.false_eq_true, ↓reduceIte, Expr.eval, Env.get_succ, Env.get_zero, asRoCache, asRootRoCache, hm, hs, authM5StateToVal, authStateToVal, armSStToVal, Bool.or_false, map_pure, m5RecvSchedResToVal]; rfl)

/-! ## Section 3: Support-Boundedness Lemmas for SendTag -/

private theorem prfHmacSendTagStep_send_bounded {S : Setup} {nOn nRo nRoot nNb : ℕ}
    (sIdx : ℕ) (sid : SessionId S) (u : Fin S.N_id) (bu : PreKeyBundleInput) (m0 m1 : Bytes) (bSt : AuthM5MonBState S)
    (hB : AuthM5ListsBounded nOn nRo nRoot bSt.mst) (hNb : bSt.nonB2RootKeys.length ≤ nNb)
    {r : AuthResponse × AuthM5MonBState S}
    (hr : r ∈ support (embedPrim (prepareAuthM5SendPrim false false S sid u bu m0 m1 bSt.mst) >>= fun p? =>
      match p? with | none => pure (.noneResp, { bSt with sendCount := bSt.sendCount + 1 }) | some p => finishSendTagChal sIdx p bSt)) :
    AuthM5ListsBounded (nOn + 1) (nRo + 1) (nRoot + 1) r.2.mst ∧
    CacheStepAtMostOne bSt.mst.hyb.base.roCache r.2.mst.hyb.base.roCache ∧
    CacheStepAtMostOne bSt.mst.hyb.base.rootRoCache r.2.mst.hyb.base.rootRoCache ∧
    r.2.nonB2RootKeys.length ≤ nNb + 1 := by
  simp only [mem_support_bind_iff] at hr; rcases hr with ⟨p?, hp?, hr⟩
  cases p? with
  | none => rw [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨hB.mono (Nat.le_succ _) (Nat.le_succ _) (Nat.le_succ _), Or.inl rfl, Or.inl rfl, Nat.le_succ_of_le hNb⟩
  | some p =>
    obtain ⟨hRoS, hRtS⟩ :=
      prepareAuthM5SendPrim_cacheStep false false sid u bu m0 m1 bSt.mst (mem_support_embedPrim _ hp?)
    have hRo' : p.roCache'.length ≤ nRo + 1 := Nat.le_trans hRoS.length_le (Nat.add_le_add_right hB.roCache_le 1)
    have hRt' : p.rootRoCache'.length ≤ nRoot + 1 :=
      Nat.le_trans hRtS.length_le (Nat.add_le_add_right hB.rootRoCache_le 1)
    have hNb' : (if p.isIdealSend then bSt.nonB2RootKeys else p.drKey.rootKey :: bSt.nonB2RootKeys).length ≤ nNb + 1 := by cases p.isIdealSend <;> simp <;> omega
    unfold finishSendTagChal at hr; dsimp only at hr; simp only [mem_support_bind_iff] at hr
    rcases hr with ⟨⟨_, _⟩, _, sp?, _, hr⟩; rcases sp? with _ | ⟨_, _, _⟩
    · rw [support_pure, Set.mem_singleton_iff] at hr; subst hr
      exact ⟨(hB.withCaches hRo' hRt').mono (Nat.le_succ _) (le_refl _) (le_refl _), hRoS, hRtS, hNb'⟩
    · dsimp only at hr; cases hId : p.isIdealSend <;> simp only [hId, Bool.false_eq_true, ↓reduceIte, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
      · rcases hr with ⟨_, _, _, _, rfl⟩
        exact ⟨finishAuthM5SendNoP_bounded _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hB hRo' hRt',
          by unfold finishAuthM5SendNoP; cases p.peerPrincipal?.isSome <;> exact hRoS,
          by unfold finishAuthM5SendNoP; cases p.peerPrincipal?.isSome <;> exact hRtS, by simp; omega⟩
      · rcases hr with ⟨_, _, _, _, _, _, rfl⟩
        exact ⟨finishAuthM5SendNoP_bounded _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hB hRo' hRt',
          by unfold finishAuthM5SendNoP; cases p.peerPrincipal?.isSome <;> exact hRoS,
          by unfold finishAuthM5SendNoP; cases p.peerPrincipal?.isSome <;> exact hRtS, Nat.le_succ_of_le hNb⟩

private theorem evalAuthM5MonBRecvSchedulePrim_bounded {S : Setup} {nOn nRo nRoot nNb : ℕ}
    (bSt : AuthM5MonBState S) (p : PreparedAuthM5Recv S)
    (hB : AuthM5ListsBounded nOn nRo nRoot bSt.mst) (hBase : p.hstDec.base = bSt.mst.hyb.base)
    (hNb : bSt.nonB2RootKeys.length ≤ nNb)
    {r : AuthM5RecvScheduleRes S × List Bytes × Bool} (hr : r ∈ support (evalAuthM5MonBRecvSchedulePrim bSt p)) :
    CacheStepAtMostOne bSt.mst.hyb.base.roCache r.1.2.1 ∧ CacheStepAtMostOne bSt.mst.hyb.base.rootRoCache r.1.2.2.1 ∧
    r.1.2.2.2.1.length ≤ nOn + 1 ∧ r.1.2.2.2.2.length ≤ nOn + 1 ∧ r.2.1.length ≤ nNb + 1 := by
  unfold evalAuthM5MonBRecvSchedulePrim at hr; dsimp only at hr
  cases hM : p.matchedSess? with
  | some s =>
    simp only [hM] at hr; cases hEph : p.sameEph <;> simp only [hEph, Bool.false_eq_true, ↓reduceIte, mem_support_bind_iff] at hr
    · rcases hr with ⟨rIrc, hrIrc, _, _, hr⟩; rw [support_pure, Set.mem_singleton_iff] at hr; subst hr
      exact ⟨hBase ▸ Or.inl rfl, hBase ▸ Or.inl rfl,
          evalIdealRootCache_length_le bSt.mst.idealRootCache s.sid p.dhRatchet hB.irc_le (mem_support_embedUnif _ hrIrc), Nat.le_succ_of_le hB.mkc_le, Nat.le_succ_of_le hNb⟩
    · rcases hr with ⟨sp?, _, hr⟩; rcases sp? with _ | ⟨_, _⟩
      · rw [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨hBase ▸ Or.inl rfl, hBase ▸ Or.inl rfl, Nat.le_succ_of_le hB.irc_le, Nat.le_succ_of_le hB.mkc_le, Nat.le_succ_of_le hNb⟩
      · dsimp only at hr; split_ifs at hr <;> (rw [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨hBase ▸ Or.inl rfl, hBase ▸ Or.inl rfl, Nat.le_succ_of_le hB.irc_le, Nat.le_succ_of_le hB.mkc_le, Nat.le_succ_of_le hNb⟩)
  | none =>
    simp only [hM, mem_support_bind_iff] at hr; rcases hr with ⟨rDr, hrDr, rRk, hrRk, hr⟩
    have hRoS := hBase ▸ evalHkdfRoPure_cacheStep p.hstDec.base.roCache p.secrets (mem_support_embedUnif _ hrDr)
    have hRtS := hBase ▸ evalRootKdfRoPure_cacheStep p.hstDec.base.rootRoCache rDr.1.rootKey p.dhRatchet (mem_support_embedUnif _ hrRk)
    cases hUnc : p.isUncorruptedHonestSender <;> simp only [hUnc, Bool.false_eq_true, ↓reduceIte, mem_support_bind_iff] at hr
    · rcases hr with ⟨sp?, _, hr⟩; rcases sp? with _ | ⟨_, _⟩
      · rw [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨hRoS, hRtS, Nat.le_succ_of_le hB.irc_le, Nat.le_succ_of_le hB.mkc_le, by simp; omega⟩
      · dsimp only at hr; simp only [mem_support_bind_iff] at hr; rcases hr with ⟨_, _, _, _, _, _, dec?, _, hr⟩
        cases dec? <;> (rw [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨hRoS, hRtS, Nat.le_succ_of_le hB.irc_le, Nat.le_succ_of_le hB.mkc_le, by simp; omega⟩)
    · rcases hr with ⟨_, _, hr⟩; rw [support_pure, Set.mem_singleton_iff] at hr; subst hr
      exact ⟨hRoS, hRtS, Nat.le_succ_of_le hB.irc_le, Nat.le_succ_of_le hB.mkc_le, Nat.le_succ_of_le hNb⟩

private theorem prfHmacSendTagStep_recv_bounded {S : Setup} {nOn nRo nRoot nNb : ℕ}
    (bSt : AuthM5MonBState S) (prepPrim : OracleComp PrimBaseSpec (Option (PreparedAuthM5Recv S)))
    (hPrepProps : ∀ p, some p ∈ support prepPrim →
      p.hstDec.base = bSt.mst.hyb.base ∧ p.tag.hstDec = p.hstDec ∧
      p.hstDec.recvKemRecs.length = bSt.mst.hyb.recvKemRecs.length + 1 ∧
      p.hstDec.initKemRecs = bSt.mst.hyb.initKemRecs ∧ p.hstDec.idealSessions = bSt.mst.hyb.idealSessions ∧
      (match p.tag with | .opk _ _ _ _ _ _ ut _ _ => ut.length ≤ bSt.mst.hyb.base.seenKyberBaseKeys.length + 1
                        | .noOpk _ _ _ _ _ ut _ _ => ut.length ≤ bSt.mst.hyb.base.seenKyberBaseKeys.length + 1))
    (hB : AuthM5ListsBounded nOn nRo nRoot bSt.mst) (hNb : bSt.nonB2RootKeys.length ≤ nNb)
    {r : AuthResponse × AuthM5MonBState S}
    (hr : r ∈ support (embedPrim (spec := prfHmacSpec) prepPrim >>= fun p? =>
      match p? with
      | none => pure (.noneResp, { bSt with recvCount := bSt.recvCount + 1 })
      | some p => embedPrim (spec := prfHmacSpec) (evalAuthM5MonBRecvSchedulePrim bSt p) >>= fun (schedRes, nonB2', fB) =>
        embedPrim (spec := prfHmacSpec) (p.tag.finishPrim false schedRes) >>= fun (resp, mst') =>
        pure (resp, { mst := mst', sendCount := bSt.sendCount, recvCount := bSt.recvCount + 1, nonB2RootKeys := nonB2', forgedBNoHit := bSt.forgedBNoHit || fB }))) :
    AuthM5ListsBounded (nOn + 1) (nRo + 1) (nRoot + 1) r.2.mst ∧
    CacheStepAtMostOne bSt.mst.hyb.base.roCache r.2.mst.hyb.base.roCache ∧
    CacheStepAtMostOne bSt.mst.hyb.base.rootRoCache r.2.mst.hyb.base.rootRoCache ∧
    r.2.nonB2RootKeys.length ≤ nNb + 1 := by
  simp only [mem_support_bind_iff] at hr; rcases hr with ⟨p?, hp?, hr⟩; have hp0 := mem_support_embedPrim _ hp?
  cases p? with
  | none => rw [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨hB.mono (Nat.le_succ _) (Nat.le_succ _) (Nat.le_succ _), Or.inl rfl, Or.inl rfl, Nat.le_succ_of_le hNb⟩
  | some p =>
    obtain ⟨hBase, hTagHst, hRecvR, hInitR, hIdeal, hUt⟩ := hPrepProps p hp0
    simp only [mem_support_bind_iff] at hr; rcases hr with ⟨⟨⟨res?, rc', rrc', irc', mkc'⟩, nonB2', fB⟩, hrSched, ⟨resp, mst'⟩, hout, hr⟩
    rw [support_pure, Set.mem_singleton_iff] at hr; subst hr
    obtain ⟨hRoS, hRtS, hIrc', hMkc', hNb'⟩ :=
      evalAuthM5MonBRecvSchedulePrim_bounded bSt p hB hBase hNb (mem_support_embedPrim _ hrSched)
    have hout0 := mem_support_embedPrim _ hout
    have hRes : AuthM5ListsBounded (nOn + 1) (nRo + 1) (nRoot + 1) mst' ∧
        CacheStepAtMostOne bSt.mst.hyb.base.roCache mst'.hyb.base.roCache ∧
        CacheStepAtMostOne bSt.mst.hyb.base.rootRoCache mst'.hyb.base.rootRoCache := by
      cases hT : p.tag <;>
        (rw [hT] at hTagHst hUt hout0
         exact authM5RecvTag_finishPrim_bounded false bSt.mst _ res? rc' rrc' irc' mkc' hB (hTagHst ▸ hBase)
           (by rw [hTagHst, hRecvR]; exact Nat.add_le_add_right hB.recvKemRecs_le 1)
           (by rw [hTagHst, hInitR]; exact Nat.le_succ_of_le hB.initKemRecs_le)
           (by rw [hTagHst, hIdeal]; exact Nat.le_succ_of_le hB.idealSessions_le)
           (Nat.le_trans hUt (Nat.add_le_add_right hB.usedKyberTriples_le 1)) hRoS hRtS hIrc' hMkc' hout0)
    exact ⟨hRes.1, hRes.2.1, hRes.2.2, hNb'⟩

/-! ## Section 4: SendTag Unified Send/Recv & 12-Arm Step Simulation -/

private theorem m5IntSendKC_eval_S (S : Setup) (F : AuthKindFuels) (opk : Bool) (sIdx : ℕ) (bSt : AuthM5MonBState S)
    (u : Fin S.N_id) (iv : ℕ) (sid : SessionId S) (bu : PreKeyBundleInput) (m0 m1 : Bytes)
    (hSidVal : (if opk then (Sum.inl (u.val, iv) : sessionIdTy.denote) else Sum.inr (Sum.inl (u.val,
        iv))) = sessionIdToVal sid)
    (hLists : AuthM5ListsBounded F.K_on F.K_ro F.K_ro bSt.mst) :
    (m5IntSendKC S F opk).eval (.cons ((authM5StateToVal bSt.mst, .inr (.inl (armSStToVal sIdx bSt))), (u.val, (iv,
        (preKeyBundleToVal bu, (m0, m1))))) .nil) =
      (fun r : AuthResponse × AuthM5MonBState S => ((authRespToVal r.1, authM5StateToVal r.2.mst), .inr (.inl
          (armSStToVal sIdx r.2)))) <$>
      (if (if opk then bu.opkB?.isNone else bu.opkB?.isSome) then pure (.noneResp,
          { bSt with sendCount := bSt.sendCount + 1 })
       else embedPrim (prepareAuthM5SendPrim false false S sid u bu m0 m1 bSt.mst) >>= fun p? =>
         match p? with | none => pure (.noneResp, { bSt with sendCount := bSt.sendCount + 1 }) | some p => finishSendTagChal sIdx p bSt) := by
  unfold m5IntSendKC; simp only [letV, eval_letC, Comp.eval, Expr.eval, Env.get_succ, Env.get_zero, v, Ext.step_wk, Ext.refl_wk]
  have hCondEval : (if opk = true then Expr.not (isSomeE (pkbOpkB? (.var .zero))) else isSomeE (pkbOpkB? (.var .zero))).eval
      ((.cons (preKeyBundleToVal bu) (.cons (u.val, (iv, (preKeyBundleToVal bu, (m0, m1)))) (.cons (Sum.inr (Sum.inl (armSStToVal sIdx bSt)))
        (.cons (authM5StateToVal bSt.mst) (.cons ((authM5StateToVal bSt.mst, Sum.inr (Sum.inl (armSStToVal sIdx bSt))), (u.val, (iv, (preKeyBundleToVal bu, (m0, m1))))) .nil))))) :
        Env [preKeyBundleTy, sendQTy, intArmStateTy, authM5StateTy,
            .prod (.prod authM5StateTy intArmStateTy) sendQTy]) =
      (if opk = true then bu.opkB?.isNone else bu.opkB?.isSome) := by
    cases opk <;> cases hO : bu.opkB? <;> simp [isSomeE_eval, pkbOpkB?, preKeyBundleToVal, bundleV, hO, Expr.eval, Env.get_zero]
  simp only [hCondEval]
  cases (if opk = true then bu.opkB?.isNone else bu.opkB?.isSome)
  · simp only [Bool.false_eq_true, ↓reduceIte, bindV, caseOptV, Comp.eval, liftPrimComp_prfHmac_eval, map_bind]
    rw [prepareAuthM5SendKC_eval false S F.K_on F.K_ro opk (.bool false) (.zero : Var _ authM5StateTy) (.zero : Var _ sendQTy) _ bSt.mst false u iv sid bu m0 m1 rfl rfl rfl hSidVal hLists, embedPrim_map]
    refine (bind_map_left _ _ _).trans (bind_congr fun p? => ?_)
    cases p? with
    | none => simp only [Option.map_none, Expr.eval, Env.get_succ, aNone, authRespToVal, authRenc, map_pure]; rw [bumpSendCountIfSE_eval_inr_inl _ _ sIdx bSt rfl]; rfl
    | some pv =>
      simp only [Option.map_some, caseSumV, Comp.eval, Expr.eval, Env.get_zero, Env.get_succ]
      let ΔTail : List PT := [armSStTy, .sum armSStTy armBStTy, preparedM5SendTy, .opt preparedM5SendTy,
          preKeyBundleTy, sendQTy, intArmStateTy, authM5StateTy, .prod (.prod authM5StateTy intArmStateTy) sendQTy]
      have hTail := m5IntSSendTailC_eval
        (.zero : Var [preparedM5SendTy, .opt preparedM5SendTy, preKeyBundleTy, sendQTy, intArmStateTy, authM5StateTy, .prod (.prod authM5StateTy intArmStateTy) sendQTy] preparedM5SendTy)
        (.zero : Var [authM5StateTy, .prod (.prod authM5StateTy intArmStateTy) sendQTy] authM5StateTy) (.zero : Var ΔTail armSStTy)
        ((.cons (armSStToVal sIdx bSt) (.cons (Sum.inl (armSStToVal sIdx bSt)) (.cons (preparedM5SendToVal pv) (.cons (some (preparedM5SendToVal pv)) (.cons (preKeyBundleToVal bu)
          (.cons (u.val, (iv, (preKeyBundleToVal bu, (m0, m1)))) (.cons (Sum.inr (Sum.inl (armSStToVal sIdx bSt))) (.cons (authM5StateToVal bSt.mst)
            (.cons ((authM5StateToVal bSt.mst, Sum.inr (Sum.inl (armSStToVal sIdx bSt))), (u.val, (iv, (preKeyBundleToVal bu, (m0, m1))))) .nil))))))))) : Env ΔTail) sIdx pv bSt rfl rfl rfl
      exact (congrArg (· >>= _) hTail).trans ((bind_map_left _ _ _).trans (by rw [map_eq_bind_pure_comp]; exact bind_congr fun _ => rfl))
  · simp only [↓reduceIte, Expr.eval, aNone, authRespToVal, authRenc, map_pure]; rw [bumpSendCountIfSE_eval_inr_inl _ _ sIdx bSt rfl]; rfl

private theorem m5IntRecvKC_eval_S (S : Setup) (F : AuthKindFuels) (opk : Bool) (sIdx : ℕ) (bSt : AuthM5MonBState S)
    (k : Fin S.N_id) (j : Fin S.N_recv) (x3 : ℕ) (msg : PreKeyMsg)
    (prepPrim : OracleComp PrimBaseSpec (Option (PreparedAuthM5Recv S)))
    (hPrepEval : (AuthM5KBase.prepareAuthM5RecvKC false S F.K_on opk
        (.zero : Var [authM5StateTy, .prod (.prod authM5StateTy intArmStateTy) recvQTy] authM5StateTy)
        (.zero : Var [recvQTy, intArmStateTy, authM5StateTy, .prod (.prod authM5StateTy intArmStateTy) recvQTy] recvQTy)).eval
          ((.cons (k.val, (j.val, (x3, preKeyMsgToVal msg))) (.cons (Sum.inr (Sum.inl (armSStToVal sIdx bSt)))
            (.cons (authM5StateToVal bSt.mst) (.cons ((authM5StateToVal bSt.mst, Sum.inr (Sum.inl
                (armSStToVal sIdx bSt))), (k.val, (j.val, (x3, preKeyMsgToVal msg)))) .nil)))) :
            Env [recvQTy, intArmStateTy, authM5StateTy,
                .prod (.prod authM5StateTy intArmStateTy) recvQTy]) = Option.map preparedM5RecvToVal <$> prepPrim)
    (hPrepProps : ∀ p, some p ∈ support prepPrim → p.hstDec.base = bSt.mst.hyb.base ∧ p.tag.hstDec = p.hstDec)
    (hLists : AuthM5ListsBounded F.K_on F.K_ro F.K_ro bSt.mst) (hNb : bSt.nonB2RootKeys.length ≤ F.K_ro) :
    (m5IntRecvKC S F opk).eval (.cons ((authM5StateToVal bSt.mst, .inr (.inl (armSStToVal sIdx bSt))), (k.val, (j.val,
        (x3, preKeyMsgToVal msg)))) .nil) =
      (fun r : AuthResponse × AuthM5MonBState S => ((authRespToVal r.1, authM5StateToVal r.2.mst), .inr (.inl
          (armSStToVal sIdx r.2)))) <$>
      (embedPrim prepPrim >>= fun p? => match p? with
        | none => pure (.noneResp, { bSt with recvCount := bSt.recvCount + 1 })
        | some p => embedPrim (evalAuthM5MonBRecvSchedulePrim bSt p) >>= fun (schedRes, nonB2', fB) =>
          embedPrim (p.tag.finishPrim false schedRes) >>= fun (resp, mst') =>
          pure (resp, { mst := mst', sendCount := bSt.sendCount, recvCount := bSt.recvCount + 1, nonB2RootKeys := nonB2', forgedBNoHit := bSt.forgedBNoHit || fB })) := by
  unfold m5IntRecvKC
  simp only [letV, bindV, caseOptV, eval_letC, Comp.eval, Expr.eval, Env.get_succ, Env.get_zero,
      liftPrimComp_prfHmac_eval, map_bind]
  rw [hPrepEval, embedPrim_map]
  refine (bind_map_left _ _ _).trans (bind_congr_of_forall_mem_support _ fun p? hp? => ?_)
  cases p? with
  | none => simp only [Option.map_none, Expr.eval, aNone, authRespToVal, authRenc, map_pure]; rfl
  | some pv =>
    obtain ⟨hBase, hTagHst⟩ := hPrepProps pv (mem_support_embedPrim _ hp?)
    simp only [Option.map_some, caseSumV, Comp.eval, Expr.eval, liftPrimComp_prfHmac_eval, map_bind]
    let ΔSched : List PT := [armSStTy, .sum armSStTy armBStTy, preparedM5RecvTy, .opt preparedM5RecvTy, recvQTy,
        intArmStateTy, authM5StateTy, .prod (.prod authM5StateTy intArmStateTy) recvQTy]
    have hSched := congrArg (embedPrim (spec := prfHmacSpec)) (m5IntSRecvSchedC_eval F.K_on F.K_ro
      (.zero : Var [authM5StateTy, .prod (.prod authM5StateTy intArmStateTy) recvQTy] authM5StateTy)
      (.zero : Var [preparedM5RecvTy, .opt preparedM5RecvTy, recvQTy, intArmStateTy, authM5StateTy,
          .prod (.prod authM5StateTy intArmStateTy) recvQTy] preparedM5RecvTy)
      (.zero : Var ΔSched armSStTy)
      ((.cons (armSStToVal sIdx bSt) (.cons (Sum.inl (armSStToVal sIdx bSt)) (.cons (preparedM5RecvToVal pv) (.cons
          (some (preparedM5RecvToVal pv))
        (.cons (k.val, (j.val, (x3, preKeyMsgToVal msg))) (.cons (Sum.inr (Sum.inl (armSStToVal sIdx bSt))) (.cons
            (authM5StateToVal bSt.mst)
          (.cons ((authM5StateToVal bSt.mst, Sum.inr (Sum.inl (armSStToVal sIdx bSt))), (k.val, (j.val, (x3,
              preKeyMsgToVal msg)))) .nil)))))))) : Env ΔSched)
      sIdx bSt pv rfl rfl rfl (hBase ▸ hLists.roCache_le) (hBase ▸ hLists.rootRoCache_le) hLists.irc_le hNb)
    rw [embedPrim_map] at hSched
    refine (bind_assoc _ _ _).trans ((congrArg (· >>= _) hSched).trans ((bind_map_left _ _ _).trans
        (bind_congr fun ⟨schedRes, _, _⟩ => ?_)))
    simp only [Expr.eval, Env.get_succ, Env.get_zero, pure_bind, v, Ext.step_wk, Ext.refl_wk, preparedM5RecvToVal]
    rw [finishAuthM5RecvKC_eval false S F.K_on _ _ _ pv.tag schedRes rfl rfl (hTagHst ▸ hBase ▸ hLists.principals_le)
      (hTagHst ▸ hBase ▸ hLists.opkEntries_le) (hTagHst ▸ hBase ▸ hLists.sentOPKEvents_le) (hTagHst ▸ hBase ▸ hLists.sentNoOPKEvents_le), embedPrim_map]
    exact (bind_map_left _ _ _).trans (bind_congr fun _ => by simp only [Prod.map, map_pure]; rfl)

private theorem prfHmacM5HandleC_step_S (S : Setup) (b : QueryBudget) (sIdx : ℕ)
    {β : Type} (c : Fin 4 → ℕ) (sA : intShadowStTy.denote) (bSt : AuthM5MonBState S) (t : AuthQuery S)
    (hroom : ∀ j, authSimPred S j t → c j + 1 ≤ authSimBounds b j) (hInv : IntArmSInv S b c sIdx sA bSt)
    (kA : (authCodec S).R.denote × intShadowStTy.denote → OracleComp PrfHmacSimSpec β)
    (kS : AuthResponse × AuthM5MonBState S → OracleComp PrfHmacSimSpec β)
    (hK : ∀ pA pS, (authCodec S).rdec t pA.1 = pS.1 → IntArmSInv S b (bumpPred (authSimPred S) c t) sIdx pA.2 pS.2 →
      kA pA = kS pS) :
    ((prfHmacM5HandleC S (AuthKindFuels.ofBudget S b)).eval (.cons sA (.cons ((authCodec S).qenc t) .nil)) >>= kA) =
    (prfHmacSendTagStep S sIdx t bSt >>= kS) := by
  let F := AuthKindFuels.ofBudget S b
  have hCtr' : AuthCounterInv b (bumpPred (authSimPred S) c t) := hInv.ctr.bump t hroom
  have mkSInv : ∀ (hOn : authSimPred S 0 t) {pA : intShadowStTy.denote} {pS : AuthM5MonBState S},
      AuthM5ShadowInv F.K_cap (c 0 + 1) (c 0 + c 1 + 1) (c 0 + c 2 + 1) pS.mst pA.1 →
      pA.2 = embedVal intArmStateTy (.inr (.inl (armSStToVal sIdx pS))) → pS.nonB2RootKeys.length ≤ c 0 + c 2 + 1 →
      IntArmSInv S b (bumpPred (authSimPred S) c t) sIdx pA pS := fun hOn {pA} {pS} hSh hArm hNb => by
    have h1 : ¬ authSimPred S 1 t := by cases t <;> simp [authSimPred, isAuthOnlineQuery, isAuthRoQuery] at hOn ⊢
    have h2 : ¬ authSimPred S 2 t := by cases t <;> simp [authSimPred, isAuthOnlineQuery, isAuthRoRootQuery] at hOn ⊢
    have hb0 : bumpPred (authSimPred S) c t 0 = c 0 + 1 := by simp [bumpPred, hOn]
    have hb1 : bumpPred (authSimPred S) c t 1 = c 1 := by simp [bumpPred, h1]
    have hb2 : bumpPred (authSimPred S) c t 2 = c 2 := by simp [bumpPred, h2]
    exact ⟨hCtr', by rw [hb0, hb1, hb2]; exact hSh.mono (le_refl _) (by omega) (by omega), hArm, by rw [hb0, hb2]; omega⟩
  have hBaseArm : ∀ {arg : PT} (stepC : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ], Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5)
      (xA : (embedTy arg).denote) (xV : arg.denote) (hOn : authSimPred S 0 t)
      (hNotRo : ∀ sec, t ≠ .roQuery sec) (hNotRt : ∀ rk dh, t ≠ .roRootQuery rk dh) (hProj : xA = embedVal arg xV)
      (hStepEval : (stepC (Γ₁ := [authM5StateTy, .prod authM5StateTy arg]) (Γ₂ := [arg, authM5StateTy,
          .prod authM5StateTy arg]) .zero .zero).eval
        (.cons xV (.cons (authM5StateToVal bSt.mst) (@Env.cons _ _ (.prod authM5StateTy arg) (authM5StateToVal bSt.mst, xV) .nil))) =
        Prod.map authRespToVal authM5StateToVal <$> stepAuthM5OtherPrim false S t bSt.mst),
      ((m5IntBaseArmC S stepC).eval (.cons xA (.cons sA (.cons ((authCodec S).qenc t) .nil))) >>= kA) =
      ((embedPrim (stepAuthM5OtherPrim false S t bSt.mst) >>= fun (resp, mst') => pure (resp,
          { bSt with mst := mst' })) >>= kS) :=
    fun stepC xA xV hOn hNRo hNRt hProj hEv => by
      rw [bind_assoc]
      refine m5IntBaseArmC_sim_bind stepC F.K_cap (c 0) (c 0 + c 1) (c 0 + c 2) t xA sA _ bSt.mst xV hNRo hNRt hProj hInv.shadow hEv kA _ fun pA pS hR hSh hArm' => ?_
      rw [pure_bind]
      exact hK pA (pS.1, { bSt with mst := pS.2 }) hR (mkSInv hOn (hSh.mono (le_refl _) (Nat.le_succ _) (Nat.le_succ _)) (hArm'.trans hInv.arm_eq) (by dsimp only; have := hInv.nonB2_le; omega))
  have hSendArm : ∀ (opk : Bool) (u : Fin S.N_id) (iv : ℕ) (sid : SessionId S) (bu : PreKeyBundleInput) (m0 m1 : Bytes)
      (hOn : authSimPred S 0 t) (hSidVal : (if opk then (Sum.inl (u.val, iv) : sessionIdTy.denote) else Sum.inr
          (Sum.inl (u.val, iv))) = sessionIdToVal sid),
      ((m5IntSendArmC S F opk).eval (.cons (u.val, (iv, (_root_.ReductionDsl.bundleV bu, (m0, m1)))) (.cons sA (.cons
          ((authCodec S).qenc t) .nil))) >>= kA) =
      ((if (if opk then bu.opkB?.isNone else bu.opkB?.isSome) then pure (.noneResp,
          { bSt with sendCount := bSt.sendCount + 1 })
        else embedPrim (prepareAuthM5SendPrim false false S sid u bu m0 m1 bSt.mst) >>= fun p? =>
          match p? with | none => pure (.noneResp, { bSt with sendCount := bSt.sendCount + 1 }) | some p => finishSendTagChal sIdx p bSt) >>= kS) := by
    intro opk u iv sid bu m0 m1 hOn hSidVal
    obtain ⟨_, _, _, _⟩ := hInv.ctr.online_step_bounds hOn hroom; dsimp only [m5IntSendArmC]
    refine m5IntOnlineArm_sim_bind F.K_cap (c 0) (c 0 + c 1) (c 0 + c 2) (c 0 + 1) (c 0 + c 1 + 1) (c 0 + c 2 + 1)
      (m5IntSendKC S F opk) t _ sA _ bSt.mst (.inr (.inl (armSStToVal sIdx bSt))) (u.val, (iv, (preKeyBundleToVal bu,
          (m0, m1))))
      _ (fun st => st.mst) (fun st => .inr (.inl (armSStToVal sIdx st))) hInv.shadow hInv.arm_eq
      (by rcases bu with ⟨_, _, _, _, _ | ⟨_, _⟩, _, _, _⟩ <;> rfl)
      (m5IntSendKC_eval_S S F opk sIdx bSt u iv sid bu m0 m1 hSidVal (hInv.shadow.lists.mono (by dsimp only [F]; omega) (by dsimp only [F]; omega) (by dsimp only [F]; omega)))
      (fun _ hpS => by
        by_cases hN : (if opk then bu.opkB?.isNone else bu.opkB?.isSome) = true
        · simp only [hN, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hpS; subst hpS
          exact ⟨hInv.shadow.lists.mono (Nat.le_succ _) (Nat.le_succ _) (Nat.le_succ _), Or.inl rfl, Or.inl rfl⟩
        · simp only [hN] at hpS
          obtain ⟨hL', hRoS, hRtS, _⟩ :=
            prfHmacSendTagStep_send_bounded sIdx sid u bu m0 m1 bSt hInv.shadow.lists hInv.nonB2_le hpS
          exact ⟨hL', hRoS, hRtS⟩)
      (by dsimp only [F]; omega) (by dsimp only [F]; omega) kA kS fun pA pS hpS hR hSh hArm' => by
        by_cases hN : (if opk then bu.opkB?.isNone else bu.opkB?.isSome) = true
        · simp only [hN, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hpS; subst hpS
          exact hK pA _ hR (mkSInv hOn hSh hArm' (by dsimp only; have := hInv.nonB2_le; omega))
        · simp only [hN] at hpS; obtain ⟨_, _, _,
              hNb'⟩ := prfHmacSendTagStep_send_bounded sIdx sid u bu m0 m1 bSt hInv.shadow.lists hInv.nonB2_le hpS
          exact hK pA pS hR (mkSInv hOn hSh hArm' hNb')
  have hRecvArm : ∀ (opk : Bool) (k : Fin S.N_id) (j : Fin S.N_recv) (x3 : ℕ) (msg : PreKeyMsg)
      (xA : (embedTy recvQTy).denote) (prepPrim : OracleComp PrimBaseSpec (Option (PreparedAuthM5Recv S)))
      (hOn : authSimPred S 0 t) (hx : xA = embedVal recvQTy (k.val, (j.val, (x3, preKeyMsgToVal msg))))
      (hPrepEval : (AuthM5KBase.prepareAuthM5RecvKC false S F.K_on opk
          (.zero : Var [authM5StateTy, .prod (.prod authM5StateTy intArmStateTy) recvQTy] authM5StateTy)
          (.zero : Var [recvQTy, intArmStateTy, authM5StateTy,
              .prod (.prod authM5StateTy intArmStateTy) recvQTy] recvQTy)).eval
            ((.cons (k.val, (j.val, (x3, preKeyMsgToVal msg))) (.cons (Sum.inr (Sum.inl (armSStToVal sIdx bSt)))
              (.cons (authM5StateToVal bSt.mst) (.cons ((authM5StateToVal bSt.mst, Sum.inr (Sum.inl
                  (armSStToVal sIdx bSt))), (k.val, (j.val, (x3, preKeyMsgToVal msg)))) .nil)))) :
              Env [recvQTy, intArmStateTy, authM5StateTy,
                  .prod (.prod authM5StateTy intArmStateTy) recvQTy]) = Option.map preparedM5RecvToVal <$> prepPrim)
      (hPrepProps : ∀ p, some p ∈ support prepPrim →
        p.hstDec.base = bSt.mst.hyb.base ∧ p.tag.hstDec = p.hstDec ∧
          p.hstDec.recvKemRecs.length = bSt.mst.hyb.recvKemRecs.length + 1 ∧
        p.hstDec.initKemRecs = bSt.mst.hyb.initKemRecs ∧ p.hstDec.idealSessions = bSt.mst.hyb.idealSessions ∧
        (match p.tag with | .opk _ _ _ _ _ _ ut _ _ => ut.length ≤ bSt.mst.hyb.base.seenKyberBaseKeys.length + 1
                          | .noOpk _ _ _ _ _ ut _ _ => ut.length ≤ bSt.mst.hyb.base.seenKyberBaseKeys.length + 1)),
      ((m5IntRecvArmC S F opk).eval (.cons xA (.cons sA (.cons ((authCodec S).qenc t) .nil))) >>= kA) =
      ((embedPrim prepPrim >>= fun p? => match p? with
        | none => pure (.noneResp, { bSt with recvCount := bSt.recvCount + 1 })
        | some p => embedPrim (evalAuthM5MonBRecvSchedulePrim bSt p) >>= fun (schedRes, nonB2', fB) =>
          embedPrim (p.tag.finishPrim false schedRes) >>= fun (resp, mst') =>
          pure (resp, { mst := mst', sendCount := bSt.sendCount, recvCount := bSt.recvCount + 1, nonB2RootKeys := nonB2', forgedBNoHit := bSt.forgedBNoHit || fB })) >>= kS) := by
    intro opk k j x3 msg xA prepPrim hOn hx hPrepEval hPrepProps
    obtain ⟨_, _, _, _⟩ := hInv.ctr.online_step_bounds hOn hroom; dsimp only [m5IntRecvArmC]
    refine m5IntOnlineArm_sim_bind F.K_cap (c 0) (c 0 + c 1) (c 0 + c 2) (c 0 + 1) (c 0 + c 1 + 1) (c 0 + c 2 + 1)
      (m5IntRecvKC S F opk) t xA sA _ bSt.mst (.inr (.inl (armSStToVal sIdx bSt))) (k.val, (j.val, (x3,
          preKeyMsgToVal msg)))
      _ (fun st => st.mst) (fun st => .inr (.inl (armSStToVal sIdx st))) hInv.shadow hInv.arm_eq hx
      (m5IntRecvKC_eval_S S F opk sIdx bSt k j x3 msg prepPrim hPrepEval (fun p hp => let h := hPrepProps p hp; ⟨h.1, h.2.1⟩)
        (hInv.shadow.lists.mono (by dsimp only [F]; omega) (by dsimp only [F]; omega) (by dsimp only [F]; omega))
        (Nat.le_trans hInv.nonB2_le (by dsimp only [F]; omega)))
      (fun _ hpS => let ⟨hL', hRoS, hRtS, _⟩ := prfHmacSendTagStep_recv_bounded bSt _ hPrepProps hInv.shadow.lists hInv.nonB2_le hpS; ⟨hL', hRoS, hRtS⟩)
      (by dsimp only [F]; omega) (by dsimp only [F]; omega) kA kS fun pA pS hpS hR hSh hArm' =>
        let ⟨_, _, _, hNb'⟩ := prfHmacSendTagStep_recv_bounded bSt _ hPrepProps hInv.shadow.lists hInv.nonB2_le hpS
        hK pA pS hR (mkSInv hOn hSh hArm' hNb')
  unfold prfHmacM5HandleC; rw [dispatchAuthQ_eval_qenc _ _ t rfl]
  cases t with
  | initPrin u =>
    have ⟨_, _, _, _⟩ := hInv.ctr.online_step_bounds (t := .initPrin u) trivial hroom
    exact hBaseArm (fun mst u => m5InitPrin1KeyB false F.K_on mst u) u.val u.val trivial (fun _ h => nomatch h) (fun _ _ h => nomatch h) rfl
      (m5InitPrin1KeyB_eval false S F.K_on _ _ _ bSt.mst u rfl rfl (Nat.le_trans hInv.shadow.lists.principals_le (by dsimp only [F]; omega)))
  | corruptIK u =>
    have ⟨_, _, _, _⟩ := hInv.ctr.online_step_bounds (t := .corruptIK u) trivial hroom
    exact hBaseArm (fun mst u => m5CorruptB false F.K_on mst u) u.val u.val trivial (fun _ h => nomatch h) (fun _ _ h => nomatch h) rfl
      (m5CorruptB_eval false S F.K_on _ _ _ bSt.mst u rfl rfl (Nat.le_trans hInv.shadow.lists.principals_le (by dsimp only [F]; omega)))
  | genSPK u j =>
    have ⟨_, _, _, _⟩ := hInv.ctr.online_step_bounds (t := .genSPK u j) trivial hroom
    exact hBaseArm (fun mst x => m5GenSpkB false F.K_on mst x) (u.val, j.val) (u.val, j.val) trivial (fun _ h => nomatch h) (fun _ _ h => nomatch h) rfl
      (m5GenSpkB_eval false S F.K_on _ _ _ bSt.mst u j rfl rfl (Nat.le_trans hInv.shadow.lists.principals_le (by dsimp only [F]; omega)) (Nat.le_trans hInv.shadow.lists.spkBundles_le (by dsimp only [F]; omega)))
  | genOPK u j o =>
    have ⟨_, _, _, _⟩ := hInv.ctr.online_step_bounds (t := .genOPK u j o) trivial hroom
    exact hBaseArm (fun mst x => m5GenOpkB false F.K_on mst x) (u.val, (j.val, o.val)) (u.val, (j.val, o.val)) trivial (fun _ h => nomatch h) (fun _ _ h => nomatch h) rfl
      (m5GenOpkB_eval false S F.K_on _ _ _ bSt.mst u j o rfl rfl (Nat.le_trans hInv.shadow.lists.opkEntries_le (by dsimp only [F]; omega)))
  | registerKey sk =>
    exact hBaseArm (fun mst sk => m5RegisterB false mst sk) sk sk trivial (fun _ h => nomatch h) (fun _ _ h => nomatch h) rfl (m5RegisterB_eval false S _ _ _ bSt.mst sk rfl rfl)
  | revealDhSecrets =>
    dsimp only [dispatchAuthQEval, prfHmacSendTagStep, stepAuthM5OtherPrim]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Comp.eval, Expr.eval, Expr.v1, Env.get, embedPrim_pure,
        pure_bind]
    exact hK (aNoneAtomicE.eval ((.cons () (.cons sA (.cons ((authCodec S).qenc .revealDhSecrets) .nil))) : Env [.unit, intShadowStTy, (authCodec S).Q]), sA)
      (.noneResp, bSt) rfl (mkSInv trivial (hInv.shadow.mono (Nat.le_succ _) (by omega) (by omega)) hInv.arm_eq (by dsimp only; have := hInv.nonB2_le; omega))
  | roQuery sec =>
    obtain ⟨_, _, _⟩ := hInv.ctr.ro_step_bounds (t := .roQuery sec) trivial hroom
    dsimp only [dispatchAuthQEval, authCodec, _root_.SignalPqxdh.Costed.authQenc, prfHmacSendTagStep,
        stepAuthM5OtherPrim]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Comp.eval, embedPrim_bind, embedPrim_pure, pure_bind,
        bind_assoc]
    have hSim := roM5ShadowArmC_sim_bind (I := _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface) (A := aiPrfHmac)
      rfl false F.K_cap (.fst .v1) .v0 ((.cons sec (.cons sA (.cons ((authCodec S).qenc
          (.roQuery sec)) .nil))) : Env [PB 192, intShadowStTy, (authCodec S).Q])
      bSt.mst sA.1 sec rfl rfl hInv.shadow (by dsimp only [F]; omega)
      (fun pA => kA (pA.1, (pA.2, sA.2))) (fun pS => kS (pS.1, { bSt with mst := pS.2 }))
      fun pA pS hR hSh => hK (pA.1, (pA.2, sA.2)) (pS.1, { bSt with mst := pS.2 }) hR
        ⟨hCtr', by simp only [bumpPred, authSimPred, isAuthOnlineQuery, isAuthRoQuery, isAuthRoRootQuery, ↓reduceIte]; exact hSh.mono (le_refl _) (by omega) (by omega),
          hInv.arm_eq,
          by simp only [bumpPred, authSimPred, isAuthOnlineQuery, isAuthRoRootQuery, ↓reduceIte]; exact hInv.nonB2_le⟩
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, pqChalIface_liftP_eq (C := hmacPrfOracle)] at hSim
    exact (bind_assoc _ _ _).trans ((congrArg _ (funext fun _ => by simp only [Expr.eval, Expr.v0, Expr.v2, Env.get]; exact pure_bind _ _)).trans (hSim.trans ((bind_assoc _ _ _).trans (congrArg _ (funext fun _ => pure_bind _ _)))))
  | roRootQuery rk dh =>
    obtain ⟨_, _, _⟩ := hInv.ctr.roRoot_step_bounds (t := .roRootQuery rk dh) trivial hroom
    dsimp only [dispatchAuthQEval, authCodec, _root_.SignalPqxdh.Costed.authQenc, prfHmacSendTagStep,
        stepAuthM5OtherPrim]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Comp.eval, embedPrim_bind, embedPrim_pure, pure_bind,
        bind_assoc]
    have hSim := roRootM5ShadowArmC_sim_bind (I := _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface) (A := aiPrfHmac)
      rfl false F.K_cap (.fst .v1) .v0 ((.cons (rk, dh) (.cons sA (.cons ((authCodec S).qenc
          (.roRootQuery rk dh)) .nil))) : Env [.prod (PB 32) (PB 32), intShadowStTy, (authCodec S).Q])
      bSt.mst sA.1 rk dh rfl rfl hInv.shadow (by dsimp only [F]; omega)
      (fun pA => kA (pA.1, (pA.2, (addNonB2IfSBAtomicE (.snd .v2) (.fst .v1)).eval
        ((.cons pA (.cons (rk, dh) (.cons sA (.cons ((authCodec S).qenc
            (.roRootQuery rk dh)) .nil)))) : Env [.prod authRespAtomicTy authM5ShadowStTy, .prod (PB 32) (PB 32),
                intShadowStTy, (authCodec S).Q]))))
      (fun pS => kS (pS.1, { bSt with mst := pS.2, nonB2RootKeys := rk :: bSt.nonB2RootKeys }))
      fun pA pS hR hSh => by
        rw [addNonB2IfSBAtomicE_eval_inr_inl (.snd .v2) (.fst .v1) ((.cons pA (.cons (rk, dh) (.cons sA (.cons ((authCodec S).qenc (.roRootQuery rk dh)) .nil)))) : Env [.prod authRespAtomicTy authM5ShadowStTy, .prod (PB 32) (PB 32), intShadowStTy, (authCodec S).Q]) sIdx bSt rk hInv.arm_eq rfl]
        exact hK _ _ hR ⟨hCtr', by simp only [bumpPred, authSimPred, isAuthOnlineQuery, isAuthRoQuery, isAuthRoRootQuery, ↓reduceIte]; exact hSh.mono (le_refl _) (by omega) (by omega),
          rfl, by simp only [bumpPred, authSimPred, isAuthOnlineQuery, isAuthRoRootQuery, ↓reduceIte, List.length_cons]; have := hInv.nonB2_le; omega⟩
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, pqChalIface_liftP_eq (C := hmacPrfOracle)] at hSim
    exact (bind_assoc _ _ _).trans ((congrArg _ (funext fun _ => by simp only [Expr.eval, Expr.v0, Env.get]; exact pure_bind _ _)).trans (hSim.trans ((bind_assoc _ _ _).trans (congrArg _ (funext fun _ => pure_bind _ _)))))
  | sendOPK u i bu m0 m1 => exact hSendArm true u i.val (.sendOPK u i) bu m0 m1 trivial rfl
  | sendNoOPK u i bu m0 m1 => exact hSendArm false u i.val (.sendNoOPK u i) bu m0 m1 trivial rfl
  | recvOPK k j o msg =>
    obtain ⟨_, _, _, _⟩ := hInv.ctr.online_step_bounds (t := .recvOPK k j o msg) trivial hroom
    exact hRecvArm true k j o.val msg _ (prepareAuthM5RecvOPKPrim false S k j o msg bSt.mst) trivial
      (by rcases msg with ⟨⟨_, _, _, _ | _, _, _⟩, _, _, _⟩ <;> rfl)
      (prepareAuthM5RecvKC_eval_opk false S F.K_on _ _ _ bSt.mst k j o msg rfl rfl (hInv.shadow.lists.mono (by dsimp only [F]; omega) (le_refl _) (le_refl _)))
      (fun _ hp => prepareAuthM5RecvOPKPrim_props false k j o msg bSt.mst hp)
  | recvNoOPK k j l msg =>
    obtain ⟨_, _, _, _⟩ := hInv.ctr.online_step_bounds (t := .recvNoOPK k j l msg) trivial hroom
    exact hRecvArm false k j l.val msg _ (prepareAuthM5RecvNoOPKPrim false S k j l msg bSt.mst) trivial
      (by rcases msg with ⟨⟨_, _, _, _ | _, _, _⟩, _, _, _⟩ <;> rfl)
      (prepareAuthM5RecvKC_eval_noOpk false S F.K_on _ _ _ bSt.mst k j l msg rfl rfl (hInv.shadow.lists.mono (by dsimp only [F]; omega) (le_refl _) (le_refl _)))
      (fun _ hp => prepareAuthM5RecvNoOPKPrim_props false k j l msg bSt.mst hp)

/-! ## Section 5: Full SendTag Arm Simulation Theorem -/

/-- Full SendTag arm simulation from post-init state to final `Bool`, matching `prfHmacSendTagArm`
    conditioned on `secb`. -/
theorem prfHmacM5_branchS_eval (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) (sIdx : ℕ) (secb : Bool) :
    ((simulateQ (handlerImpl (prfHmacM5HandleC S (AuthKindFuels.ofBudget S b))) A.1.run).run
        ((embedVal authM5StateTy (authM5StateToVal (AuthM5State.empty S secb)),
          (emptyRoBothAvlE.eval (.nil : Env []))),
         embedVal intArmStateTy (.inr (.inl (armSStToVal sIdx (AuthM5MonBState.empty S secb))))) >>=
      fun p => (prfHmacM5FinishC (AuthKindFuels.ofBudget S b)).eval (.cons p.2 (.cons p.1 .nil))) =
    (runWithChalStepM5 (prfHmacSendTagStep S sIdx) A.1.run (AuthM5MonBState.empty S secb) >>=
      fun (_, st) => pure st.forgedBNoHit) := by
  set F := AuthKindFuels.ofBudget S b
  exact simulateQ_handlerImpl_eq_runWithChalStepM5 (S := S) (b := b) (I := pqPrfHmacIface) pqPrfHmacIface_fwdU_eq
    (prfHmacM5HandleC S F) (prfHmacSendTagStep S sIdx) (IntArmSInv S b · sIdx)
    (fun c sA sS t _ hroom hInv kA kS hK => prfHmacM5HandleC_step_S S b sIdx c sA sS t hroom hInv kA kS hK)
    A.1.run (fun _ => 0)
    ((embedVal authM5StateTy (authM5StateToVal (AuthM5State.empty S secb)), (emptyRoBothAvlE.eval (.nil : Env []))),
     embedVal intArmStateTy (.inr (.inl (armSStToVal sIdx (AuthM5MonBState.empty S secb)))))
    (AuthM5MonBState.empty S secb) (fun _ => Nat.zero_le _)
    (fun j => by simpa [Nat.sub_zero] using boundedAdv_isQueryBoundP_auth S b A j)
    ⟨AuthCounterInv.zero b, AuthM5ShadowInv.empty S secb F.K_cap, rfl, by simp [AuthM5MonBState.empty]⟩
    (fun p => (prfHmacM5FinishC F).eval (.cons p.2 (.cons p.1 .nil))) (fun p => pure p.2.forgedBNoHit)
    fun _ a sA' bSt' _ hInv' => by
      dsimp only [prfHmacM5FinishC]
      refine (liftM5Comp1_prfHmac_eval (m5IntFinishLegC F.K_on) (.snd .v0) ((.cons sA' (.cons a .nil)) : Env [intShadowStTy, .bool])).trans ?_
      rw [show projVal intArmStateTy ((Expr.snd .v0 : Expr pqAtomicOps [intShadowStTy, .bool] _).eval (.cons sA' (.cons a .nil))) =
          .inr (.inl (armSStToVal sIdx bSt')) by simp only [Expr.eval, Expr.v0, Env.get, hInv'.arm_eq, projVal_embedVal]]
      dsimp only [m5IntFinishLegC]
      simp only [caseSumV, Comp.eval, Expr.eval, Env.get_zero, armSForged, armSStToVal]
      rfl

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntSimS
