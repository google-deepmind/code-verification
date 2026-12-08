/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntSimA -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntSimS
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfHmacMu
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfSharedEval

/-!
# Branch-B Arm Simulation for `prfHmacM5_1KeyKindProg`

Proves `prfHmacM5_branchB_eval`: running `prfHmacM5HandleC` + `prfHmacM5FinishC` from an initial
Branch-B state `(empty, inr (inr (armBStToVal j_mk (AuthM5PrfBState.empty S secb))))` reproduces
`runWithChalStepM5 (prfHmacBStep S j_mk) A.1.run (AuthM5PrfBState.empty S secb) >>=
fun (_, st) => pure st.forgedMk`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntSimB

open OracleSpec OracleComp
open _root_.SignalPqxdh (Setup QueryBudget Bytes AuthQuery AuthResponse AuthAdversary BoundedAdv
  SessionId PreKeyBundleInput PreKeyMsg DRKey MessageKeys authSpec
  PrimBaseSpec prfHmacSpec sampleBytes32 sampleMessageKeys80
  firstMsgAD aeadMacInput effectiveHkdfSaltBytes authMaxMsgLen authMaxWireLen
  isAuthOnlineQuery isAuthRoQuery isAuthRoRootQuery)
open _root_.SignalPqxdh.Costed (authCodec pqPrfHmacIface)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface pqChalIface hmacPrfOracle PTag PSamp B
  drKeyV bundleV preKeyMsgV authRenc)
open _root_.SignalPqxdh.Security (PrfHmacSimSpec sameSaltKey etmBody etmTag
  prfHmacUnif prfHmacPrimQ prfHmacEvalQ embedUnif embedPrim primQ)
open _root_.Proofs.SignalPqxdh.Security (
  AuthM5State AuthM5PrfBState PreparedAuthM5Send PreparedAuthM5Recv
  AuthM5RecvTag AuthM5RecvScheduleRes BKey MkKey
  runWithChalStepM5 stepAuthM5OtherPrim prepareAuthM5SendPrim finishUnifSendPrim
  prepareAuthM5RecvOPKPrim prepareAuthM5RecvNoOPKPrim evalCorruptedTailMuPrim
  evalIdealRootCache evalMkBirthTagChal evalAuthM5PrfBRecvSchedulePrim prfHmacBStep)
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
  PT Ext v bindV letV caseOptV caseSumV eCaseOpt eAny
  natEq boolOr bytesBeq bytesLen pqChalIface_liftP_eq
  sessionIdTy sessionIdToVal preKeyBundleTy preKeyBundleToVal preKeyMsgToVal
  drKeyTy drKeyToVal msgKeysToVal idealAuthSessionTy idealAuthSessionToVal
  authRespTy authRespToVal authStateTy authStateToVal authHybridStateToVal
  sendQTy recvQTy pkbOpkB? pkmPqRatchetMsg pkmAeadCt
  iasSid iasSpqrSalt? iasDrKey iasRk1 iasCk1_1 asRoCache asRootRoCache ahsBase aNone
  eval_letC Ext.step_wk Ext.refl_wk Env.get_succ Env.get_zero
  queryPrim_eval evalPrimQ evalPrimOp
  boolOr_eval natEq_eval bytesBeq_eval bytesLen_eval isSomeE isSomeE_eval
  sameSaltKeyE sameSaltKeyE_eval saltBytesE_eval hkdfRoC_eval rootRoC_eval)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac (
  embedPrim_bind embedPrim_map liftPrimComp_prfHmac_eval
  etmBodyE_eval etmTagE_eval macInputE_eval queryHmacEval_eval bytesTake_eval natLe_eval)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (
  authM5StateTy authM5StateToVal RSM5 authM5ShadowStTy
  mkKeyTy mkKeyToVal mkKeyEq m5Irc m5Mkc iasAd iasAeadCt iasMsgPlainWire
  preparedM5SendTy preparedM5SendToVal preparedM5RecvTy preparedM5RecvToVal
  m5RecvSchedResTy m5RecvSchedResToVal
  pmrSecrets pmrDhR pmrAd pmrMsg pmrIsUncorr pmrMatched? pmrSameEph pmrHstDec pmrTag
  m5InitPrin1KeyB m5CorruptB m5GenSpkB m5GenOpkB m5RegisterB)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseSim (
  boundedAdv_isQueryBoundP_auth simulateQ_handlerImpl_eq_runWithChalStepM5
  AuthM5ListsBounded AuthM5ShadowInv
  roM5ShadowArmC_sim_bind roRootM5ShadowArmC_sim_bind mkKeyEq_eval
  m5InitPrin1KeyB_eval m5CorruptB_eval m5GenSpkB_eval m5GenOpkB_eval m5RegisterB_eval
  prepareAuthM5SendKC_eval finishUnifSendKC_eval
  prepareAuthM5RecvKC_eval_opk prepareAuthM5RecvKC_eval_noOpk finishAuthM5RecvKC_eval
  evalIdealRootCacheKC_eval evalCorruptedTailKC_eval
  evalHkdfRoPure_cacheStep evalRootKdfRoPure_cacheStep
  prepareAuthM5SendPrim_cacheStep finishUnifSendPrim_bounded
  prepareAuthM5RecvOPKPrim_props prepareAuthM5RecvNoOPKPrim_props
  evalIdealRootCache_length_le authM5RecvTag_finishPrim_bounded)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt (
  armSStTy armBStTy intArmStateTy intShadowStTy armBStToVal
  armBJmk armBNonB2 armBBornMk armBTargetMk? armBForged armBMk
  addNonB2IfSBAtomicE m5IntBSendTailC m5IntBTagChalC m5IntBRecvPreC m5IntBRecvSchedC
  m5IntSendKC m5IntRecvKC m5IntFinishLegC
  m5IntBaseArmC m5IntSendArmC m5IntRecvArmC prfHmacM5HandleC prfHmacM5FinishC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntSimA (
  pqPrfHmacIface_fwdU_eq embedPrim_pure mem_support_embedPrim mem_support_embedUnif
  liftM5Comp1_prfHmac_eval bumpSendCountIfSE_eval_inr_inr addNonB2IfSBAtomicE_eval_inr_inr
  m5IntBaseArmC_sim_bind m5IntOnlineArm_sim_bind)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntSimS (
  list_any_beq_eq_contains)

/-! ## Section 1: Invariant and Pre-Challenge Branch-B Receive Schedule -/

/-- Branch-B simulation invariant relating atomic shadow state `sA` and `AuthM5PrfBState`. -/
structure IntArmBInv (S : Setup) (b : QueryBudget) (c : Fin 4 → ℕ) (j_mk : ℕ)
    (sA : intShadowStTy.denote) (bSt : AuthM5PrfBState S) : Prop where
  ctr : AuthCounterInv b c
  shadow : AuthM5ShadowInv (AuthKindFuels.ofBudget S b).K_cap (c 0) (c 0 + c 1) (c 0 + c 2)
    bSt.mst sA.1
  arm_eq : sA.2 = embedVal intArmStateTy (.inr (.inr (armBStToVal j_mk bSt)))
  nonB2_le : bSt.nonB2RootKeys.length ≤ c 0 + c 2
  bornMk_le : bSt.bornMkKeys.length ≤ c 0

private theorem list_any_map_eq_contains {α β : Type} [BEq α] [LawfulBEq α]
    (l : List α) (g : α → β) (x : α) (f : β → Bool) (hf : ∀ a, f (g a) = (a == x)) :
    (l.map g).any f = l.contains x := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.map_cons, List.any_cons, List.contains_cons, hf, ih]
    by_cases h : a = x <;> simp [h, beq_false_of_ne, Ne.symm]

private def evalAuthM5PrfBRecvPrePrim {S : Setup} (bSt : AuthM5PrfBState S)
    (p : PreparedAuthM5Recv S) :
    OracleComp PrimBaseSpec (AuthM5RecvScheduleRes S × List Bytes × Option (MkKey S)) :=
  let mst := bSt.mst; let st := p.hstDec.base
  match p.matchedSess? with
  | some s =>
    let drKey := s.drKey
    if p.sameEph then
      primQ (.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg) >>= fun sp? =>
      match sp? with
      | none => pure ((none, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache), bSt.nonB2RootKeys, none)
      | some (_, spqrSalt?) =>
        if sameSaltKey spqrSalt? s.spqrSalt? && p.ad == s.ad && p.msg.aeadCt == s.aeadCt then
          pure ((some (drKey, s.rk1, s.ck1_1, s.msgPlain), st.roCache, st.rootRoCache, mst.idealRootCache,
              mst.mkSaltCache), bSt.nonB2RootKeys, none)
        else pure ((none, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache), bSt.nonB2RootKeys, none)
    else
      embedUnif (evalIdealRootCache mst.idealRootCache s.sid p.dhRatchet) >>= fun (_, irc') =>
      primQ (.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg) >>= fun sp? =>
      match sp? with
      | none => pure ((none, st.roCache, st.rootRoCache, irc', mst.mkSaltCache), bSt.nonB2RootKeys, none)
      | some (_, spqrSalt?) =>
        pure ((none, st.roCache, st.rootRoCache, irc', mst.mkSaltCache), bSt.nonB2RootKeys, some (.inl (s.sid,
            p.dhRatchet), effectiveHkdfSaltBytes spqrSalt?))
  | none =>
    embedUnif (evalHkdfRoPure st.roCache p.secrets) >>= fun (drKey, roCache') =>
    embedUnif (evalRootKdfRoPure st.rootRoCache drKey.rootKey p.dhRatchet) >>= fun ((rk1, ck1_0), rootRoCache') =>
    if p.isUncorruptedHonestSender then
      if bSt.nonB2RootKeys.contains drKey.rootKey then
        pure ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache), bSt.nonB2RootKeys, none)
      else
        primQ (.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg) >>= fun sp? =>
        match sp? with
        | none => pure ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache), bSt.nonB2RootKeys, none)
        | some (_, spqrSalt?) =>
          pure ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache), bSt.nonB2RootKeys, some (.inr
              (drKey.rootKey, p.dhRatchet), effectiveHkdfSaltBytes spqrSalt?))
    else
      evalCorruptedTailMuPrim drKey rk1 ck1_0 p >>= fun opt =>
      pure ((opt, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache), drKey.rootKey :: bSt.nonB2RootKeys,
          none)

private theorem evalAuthM5PrfBRecvPrePrim_factor {S : Setup} (j_mk : ℕ)
    (bSt : AuthM5PrfBState S) (p : PreparedAuthM5Recv S) :
    (embedPrim (spec := prfHmacSpec) (evalAuthM5PrfBRecvPrePrim bSt p) >>= fun (schedRes, nonB2', mk?) =>
      match mk? with
      | none => pure (schedRes, nonB2', bSt.bornMkKeys, bSt.targetMkKey?, false)
      | some mkK =>
        evalMkBirthTagChal j_mk bSt.bornMkKeys bSt.targetMkKey? mkK p.ad p.msg.aeadCt >>= fun (born', tk', fMk) =>
        pure (schedRes, nonB2', born', tk', fMk)) =
    evalAuthM5PrfBRecvSchedulePrim j_mk bSt p := by
  unfold evalAuthM5PrfBRecvPrePrim evalAuthM5PrfBRecvSchedulePrim; dsimp only
  cases p.matchedSess? with
  | some s =>
    cases p.sameEph with
    | true =>
      simp only [↓reduceIte, embedPrim_bind, bind_assoc]
      refine bind_congr fun sp? => ?_; rcases sp? with _ | ⟨_, _⟩
      · simp [pure_bind]
      · dsimp only; split_ifs <;> simp [pure_bind]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, embedPrim_bind, bind_assoc]
      exact bind_congr fun _ => bind_congr fun sp? => by cases sp? <;> simp [pure_bind]
  | none =>
    simp only [embedPrim_bind, bind_assoc]
    refine bind_congr fun rDr => bind_congr fun _ => ?_
    cases p.isUncorruptedHonestSender with
    | true =>
      simp only [↓reduceIte]; cases bSt.nonB2RootKeys.contains rDr.1.rootKey
      · simp only [Bool.false_eq_true, ↓reduceIte, embedPrim_bind, bind_assoc]
        exact bind_congr fun sp? => by cases sp? <;> simp [pure_bind]
      · simp [pure_bind]
    | false => simp only [Bool.false_eq_true, ↓reduceIte, embedPrim_bind, bind_assoc]; exact bind_congr fun _ => by simp [pure_bind]

private theorem evalAuthM5PrfBRecvPrePrim_nonB2_eq_of_some {S : Setup}
    (bSt : AuthM5PrfBState S) (p : PreparedAuthM5Recv S)
    {schedRes : AuthM5RecvScheduleRes S} {nonB2' : List Bytes} {mkK : MkKey S}
    (hr : (schedRes, nonB2', some mkK) ∈ support (evalAuthM5PrfBRecvPrePrim bSt p)) :
    nonB2' = bSt.nonB2RootKeys := by
  unfold evalAuthM5PrfBRecvPrePrim at hr; dsimp only at hr
  cases hM : p.matchedSess? with
  | some s =>
    simp only [hM] at hr; cases hEph : p.sameEph <;> simp only [hEph, Bool.false_eq_true, ↓reduceIte, mem_support_bind_iff] at hr
    · rcases hr with ⟨_, _, sp?, _, hr⟩; cases sp? <;> rw [support_pure, Set.mem_singleton_iff] at hr
      · cases hr
      · exact (Prod.mk.inj (Prod.mk.inj hr).2).1
    · rcases hr with ⟨sp?, _, hr⟩; rcases sp? with _ | ⟨_, _⟩
      · rw [support_pure, Set.mem_singleton_iff] at hr; cases hr
      · dsimp only at hr; split_ifs at hr <;> (rw [support_pure, Set.mem_singleton_iff] at hr; cases hr)
  | none =>
    simp only [hM, mem_support_bind_iff] at hr; rcases hr with ⟨_, _, _, _, hr⟩
    cases hUnc : p.isUncorruptedHonestSender <;> simp only [hUnc, Bool.false_eq_true, ↓reduceIte] at hr
    · simp only [mem_support_bind_iff] at hr; rcases hr with ⟨_, _, hr⟩; rw [support_pure, Set.mem_singleton_iff] at hr; cases hr
    · split_ifs at hr
      · rw [support_pure, Set.mem_singleton_iff] at hr; cases hr
      · simp only [mem_support_bind_iff] at hr; rcases hr with ⟨sp?, _, hr⟩; cases sp? <;> rw [support_pure, Set.mem_singleton_iff] at hr
        · cases hr
        · exact (Prod.mk.inj (Prod.mk.inj hr).2).1

/-! ## Section 2: Branch-B DSL Component Evaluation Lemmas -/

theorem m5IntBSendTailC_eval {S : Setup} {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy) (bStV : Var Γ₃ armBStTy)
    [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] [h₃ : Ext Γ₃ Δ]
    (env : Env Δ) (j_mk : ℕ) (pv : PreparedAuthM5Send S) (bSt : AuthM5PrfBState S)
    (hp : Env.get env (h₁.wk p) = preparedM5SendToVal pv)
    (hm : Env.get env (h₂.wk mst) = authM5StateToVal bSt.mst)
    (hb : Env.get env (h₃.wk bStV) = armBStToVal j_mk bSt) :
    (m5IntBSendTailC p mst bStV (Δ := Δ)).eval env =
      (fun r : AuthResponse × AuthM5State S × List Bytes =>
        ((authRespToVal r.1, authM5StateToVal r.2.1),
          armBStToVal j_mk { bSt with mst := r.2.1, nonB2RootKeys := r.2.2 })) <$>
      finishUnifSendPrim pv bSt.mst bSt.nonB2RootKeys := by
  unfold m5IntBSendTailC
  simp only [letV, bindV, eval_letC, Comp.eval, Expr.eval, Env.get_succ, Env.get_zero, v, Ext.step_wk, Ext.refl_wk,
      hb, armBStToVal]
  rw [finishUnifSendKC_eval p mst (.zero : Var (.list (B 32) :: Δ) (.list (B 32))) (.cons bSt.nonB2RootKeys env : Env (.list (B 32) :: Δ)) pv bSt.mst bSt.nonB2RootKeys
    (by simp [Ext.step_wk, Env.get_succ, hp]) (by simp [Ext.step_wk, Env.get_succ, hm]) rfl, bind_map_left, map_eq_bind_pure_comp]; rfl

theorem m5IntBTagChalC_eval {S : Setup} (K_on : ℕ) {Γ₁ Δ : List PT}
    (bStV : Var Γ₁ armBStTy) (mkKeyE : Expr pqxdhOps Δ mkKeyTy)
    (adE : Expr pqxdhOps Δ (B 8318)) (aeadCtE : Expr pqxdhOps Δ (B authMaxWireLen))
    [h₁ : Ext Γ₁ Δ] (env : Env Δ) (j_mk : ℕ) (bSt : AuthM5PrfBState S)
    (mkKey : MkKey S) (ad aeadCt : Bytes)
    (hb : Env.get env (h₁.wk bStV) = armBStToVal j_mk bSt)
    (hmk : mkKeyE.eval env = mkKeyToVal mkKey) (had : adE.eval env = ad) (hct : aeadCtE.eval env = aeadCt)
    (hBorn : bSt.bornMkKeys.length ≤ K_on) :
    (m5IntBTagChalC K_on bStV mkKeyE adE aeadCtE (Δ := Δ)).eval env =
      (fun r : List (MkKey S) × Option (MkKey S) × Bool =>
        armBStToVal j_mk { bSt with bornMkKeys := r.1, targetMkKey? := r.2.1, forgedMk := bSt.forgedMk || r.2.2 }) <$>
      evalMkBirthTagChal j_mk bSt.bornMkKeys bSt.targetMkKey? mkKey ad aeadCt := by
  unfold m5IntBTagChalC evalMkBirthTagChal
  simp only [letV, eval_letC, Comp.eval, Expr.eval, Env.get_succ, Env.get_zero, v, Ext.step_wk, Ext.refl_wk, hb, hmk,
      had, hct, armBStToVal]
  let Δ5 : List PT := .opt mkKeyTy :: .list mkKeyTy :: B authMaxWireLen :: B 8318 :: mkKeyTy :: .prod mkKeyTy (.prod
      (B 8318) (B authMaxWireLen)) :: Δ
  let env5 : Env Δ5 := .cons (bSt.targetMkKey?.map mkKeyToVal) (.cons (bSt.bornMkKeys.map mkKeyToVal)
    (.cons aeadCt (.cons ad (.cons (mkKeyToVal mkKey) (.cons (mkKeyToVal mkKey, (ad, aeadCt)) env)))))
  have hAnyEval : (eAny K_on (.var (.succ .zero)) (fun e => mkKeyEq (.var e) (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))).eval env5 = bSt.bornMkKeys.contains mkKey := by
    simp only [eAny, Expr.eval, Env.get_zero, Env.get_succ, env5]
    rw [List.take_of_length_le (by rw [List.length_map]; exact hBorn)]
    exact list_any_map_eq_contains bSt.bornMkKeys mkKeyToVal mkKey _ fun a => mkKeyEq_eval _ _ _ a mkKey rfl rfl
  have hTkEq : (eCaseOpt (.var .zero) (.bool false) (fun tk => mkKeyEq (.var tk) (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))).eval env5 = (bSt.targetMkKey? == some mkKey) := by
    cases hTk : bSt.targetMkKey? with
    | none => simp [eCaseOpt, Expr.eval, Env.get_zero, env5, hTk]
    | some tk =>
      simp only [eCaseOpt, Expr.eval, Env.get_zero, env5, hTk, Option.map_some]
      rw [mkKeyEq_eval _ _ _ tk mkKey rfl rfl]; by_cases h : tk = mkKey <;> simp [h, beq_false_of_ne]
  have hLenEq : (natEq (.len (.var (.succ .zero))) (armBJmk (.var (h₁.wk bStV).succ.succ.succ.succ.succ.succ))).eval env5 = (bSt.bornMkKeys.length == j_mk) := by
    rw [natEq_eval]; simp [env5, Expr.eval, Env.get_succ, hb, armBStToVal]
  dsimp only [env5] at hAnyEval hTkEq hLenEq; simp only [hAnyEval, hTkEq, hLenEq]
  cases bSt.bornMkKeys.contains mkKey
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases (bSt.bornMkKeys.length == j_mk)
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, List.map_cons, Bool.or_false, map_pure]; rfl
    · simp only [↓reduceIte, Bool.true_and, natLe_eval, bytesLen_eval, Expr.eval, Env.get_zero, Env.get_succ]
      by_cases h24 : 24 ≤ aeadCt.length
      · simp only [h24, decide_true, ↓reduceIte, bindV, Comp.eval, queryHmacEval_eval, macInputE_eval, etmBodyE_eval,
            Expr.eval, Env.get_zero, Env.get_succ, map_bind]
        exact bind_congr fun _ => by simp only [Expr.eval, Env.get_zero, Env.get_succ, boolOr_eval, bytesBeq_eval, etmTagE_eval, bytesTake_eval, hb, armBStToVal, List.map_cons, Option.map_some, map_pure]; rfl
      · simp only [h24, decide_false, Bool.false_eq_true, ↓reduceIte, List.map_cons, Option.map_some, Bool.or_false,
            map_pure]
        rfl
  · simp only [↓reduceIte]
    cases (bSt.targetMkKey? == some mkKey)
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.or_false, map_pure]; rfl
    · simp only [↓reduceIte, Bool.true_and, natLe_eval, bytesLen_eval, Expr.eval, Env.get_zero, Env.get_succ]
      by_cases h24 : 24 ≤ aeadCt.length
      · simp only [h24, decide_true, ↓reduceIte, bindV, Comp.eval, queryHmacEval_eval, macInputE_eval, etmBodyE_eval,
            Expr.eval, Env.get_zero, Env.get_succ, map_bind]
        exact bind_congr fun _ => by simp only [Expr.eval, Env.get_zero, Env.get_succ, boolOr_eval, bytesBeq_eval, etmTagE_eval, bytesTake_eval, hb, armBStToVal, map_pure]; rfl
      · simp only [h24, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.or_false, map_pure]; rfl

private theorem m5IntBRecvPreC_eval {S : Setup} (K_on K_ro : ℕ) {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (p : Var Γ₂ preparedM5RecvTy) (bStV : Var Γ₃ armBStTy)
    [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] [h₃ : Ext Γ₃ Δ]
    (env : Env Δ) (j_mk : ℕ) (bSt : AuthM5PrfBState S) (pv : PreparedAuthM5Recv S)
    (hm : Env.get env (h₁.wk mst) = authM5StateToVal bSt.mst)
    (hp : Env.get env (h₂.wk p) = preparedM5RecvToVal pv)
    (hb : Env.get env (h₃.wk bStV) = armBStToVal j_mk bSt)
    (hRo : pv.hstDec.base.roCache.length ≤ K_ro) (hRt : pv.hstDec.base.rootRoCache.length ≤ K_ro)
    (hIrc : bSt.mst.idealRootCache.length ≤ K_on) (hNb : bSt.nonB2RootKeys.length ≤ K_ro) :
    (m5IntBRecvPreC K_on K_ro mst p bStV (Δ := Δ)).eval env =
      (fun r : AuthM5RecvScheduleRes S × List Bytes × Option (MkKey S) =>
        (m5RecvSchedResToVal r.1, (r.2.1, r.2.2.map mkKeyToVal))) <$> evalAuthM5PrfBRecvPrePrim bSt pv := by
  have hPq : (env.get (h₂.wk p)).2.2.2.2.2.2.1.2.2.1 = pv.msg.pqRatchetMsg := by simp [hp, preparedM5RecvToVal, preKeyMsgToVal, preKeyMsgV]
  unfold m5IntBRecvPreC evalAuthM5PrfBRecvPrePrim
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
      simp only [↓reduceIte, eAny, Expr.eval, Env.get_succ, Env.get_zero, bytesBeq_eval, hb, armBStToVal, Prod.map,
          drKeyToVal, drKeyV, List.take_of_length_le hNb, list_any_beq_eq_contains]
      cases bSt.nonB2RootKeys.contains rDr.1.rootKey
      · simp only [Bool.false_eq_true, ↓reduceIte, queryPrim_eval, evalPrimQ, evalPrimOp, pkmPqRatchetMsg, pmrMsg,
            Expr.eval, Env.get_succ, Env.get_zero, map_bind]
        rw [hPq]; refine bind_congr fun sp? => ?_; rcases sp? with _ | ⟨_, _⟩
        · simp only [hm, authM5StateToVal, map_pure, m5RecvSchedResToVal]; rfl
        · simp only [Expr.eval, Env.get_zero, saltBytesE_eval, hm, authM5StateToVal, drKeyToVal, drKeyV, map_pure,
              m5RecvSchedResToVal]
          rfl
      · simp only [↓reduceIte, hm, authM5StateToVal, map_pure, m5RecvSchedResToVal]; rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, map_bind]
      rw [evalCorruptedTailKC_eval _ _ _ _ _ _ _ rDr.1 rRk.1.1 rRk.1.2 pv rfl rfl rfl
          (by simp [Expr.eval, Env.get_succ, hp, preparedM5RecvToVal])
          (by simp [pkmPqRatchetMsg, pmrMsg, Expr.eval, Env.get_succ, hp, preparedM5RecvToVal, preKeyMsgToVal, preKeyMsgV])
          (by simp [pkmAeadCt, pmrMsg, Expr.eval, Env.get_succ, hp, preparedM5RecvToVal, preKeyMsgToVal, preKeyMsgV]), bind_map_left]
      exact bind_congr fun opt => by simp only [Env.get_zero, hm, hb, authM5StateToVal, armBStToVal, drKeyToVal, drKeyV, map_pure, m5RecvSchedResToVal]; cases opt <;> rfl
  | some s =>
    simp only [Option.map_some]; cases pv.sameEph with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, bindV, Comp.eval, map_bind]
      rw [evalIdealRootCacheKC_eval K_on _ _ _ _ bSt.mst.idealRootCache s.sid pv.dhRatchet
          (by simp [Expr.eval, Env.get_succ, hm, authM5StateToVal]) (by simp [iasSid, Expr.eval, Env.get_zero, idealAuthSessionToVal])
          (by simp [Expr.eval, Env.get_succ, hp, preparedM5RecvToVal]) hIrc, bind_map_left]
      refine bind_congr fun _ => ?_
      simp only [queryPrim_eval, evalPrimQ, evalPrimOp, iasDrKey, pkmPqRatchetMsg, pmrMsg, Expr.eval, Ext.refl_wk,
          Env.get_succ, Env.get_zero, idealAuthSessionToVal, drKeyToVal, drKeyV]
      rw [hPq]; refine bind_congr fun sp? => ?_; rcases sp? with _ | ⟨_, _⟩
      · simp only [Expr.eval, Env.get_succ, Env.get_zero, asRoCache, asRootRoCache, hm, hb, authM5StateToVal,
            authStateToVal, armBStToVal, map_pure, m5RecvSchedResToVal]
        rfl
      · simp only [Expr.eval, Env.get_succ, Env.get_zero, saltBytesE_eval, asRoCache, asRootRoCache, hm, hp, hb,
            authM5StateToVal, authStateToVal, preparedM5RecvToVal, armBStToVal, map_pure, m5RecvSchedResToVal]
        rfl
    | true =>
      simp only [↓reduceIte, bindV, Comp.eval, queryPrim_eval, evalPrimQ, evalPrimOp, iasDrKey, pkmPqRatchetMsg,
          pmrMsg, Expr.eval, Ext.refl_wk, Env.get_succ, Env.get_zero, idealAuthSessionToVal, drKeyToVal, drKeyV, map_bind]
      rw [hPq]; refine bind_congr fun sp? => ?_; rcases sp? with _ | ⟨pqrStB, spqrSalt?⟩
      · simp only [Expr.eval, Env.get_succ, Env.get_zero, asRoCache, asRootRoCache, hm, hb, authM5StateToVal, authStateToVal, armBStToVal, map_pure, m5RecvSchedResToVal]; rfl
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
          (simp only [Bool.false_eq_true, ↓reduceIte, Expr.eval, Env.get_succ, Env.get_zero, asRoCache, asRootRoCache, hm, hb, authM5StateToVal, authStateToVal, armBStToVal, map_pure, m5RecvSchedResToVal]; rfl)

theorem m5IntBRecvSchedC_eval {S : Setup} (K_on K_ro : ℕ) {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (p : Var Γ₂ preparedM5RecvTy) (bStV : Var Γ₃ armBStTy)
    [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] [h₃ : Ext Γ₃ Δ]
    (env : Env Δ) (j_mk : ℕ) (bSt : AuthM5PrfBState S) (pv : PreparedAuthM5Recv S)
    (hm : Env.get env (h₁.wk mst) = authM5StateToVal bSt.mst)
    (hp : Env.get env (h₂.wk p) = preparedM5RecvToVal pv)
    (hb : Env.get env (h₃.wk bStV) = armBStToVal j_mk bSt)
    (hRo : pv.hstDec.base.roCache.length ≤ K_ro) (hRt : pv.hstDec.base.rootRoCache.length ≤ K_ro)
    (hIrc : bSt.mst.idealRootCache.length ≤ K_on) (hNb : bSt.nonB2RootKeys.length ≤ K_ro)
    (hBorn : bSt.bornMkKeys.length ≤ K_on) :
    (m5IntBRecvSchedC K_on K_ro mst p bStV (Δ := Δ)).eval env =
      (fun r : AuthM5RecvScheduleRes S × List Bytes × List (MkKey S) × Option (MkKey S) × Bool =>
        (m5RecvSchedResToVal r.1, armBStToVal j_mk
          { mst := bSt.mst, nonB2RootKeys := r.2.1, bornMkKeys := r.2.2.1,
            targetMkKey? := r.2.2.2.1, forgedMk := bSt.forgedMk || r.2.2.2.2 })) <$>
      evalAuthM5PrfBRecvSchedulePrim j_mk bSt pv := by
  rw [← evalAuthM5PrfBRecvPrePrim_factor j_mk bSt pv]; unfold m5IntBRecvSchedC
  simp only [bindV, caseOptV, Comp.eval, liftPrimComp_prfHmac_eval, map_bind]
  rw [m5IntBRecvPreC_eval K_on K_ro mst p bStV env j_mk bSt pv hm hp hb hRo hRt hIrc hNb, embedPrim_map]
  refine (bind_map_left _ _ _).trans (bind_congr_of_forall_mem_support _ fun ⟨schedRes, nonB2', mk?⟩ hpre => ?_)
  cases mk? with
  | none => simp only [Option.map_none, v, Ext.step_wk, Ext.refl_wk, Expr.eval, Env.get_zero, Env.get_succ, hb, armBStToVal, Bool.or_false, map_pure]; rfl
  | some mkK =>
    have hNbEq := evalAuthM5PrfBRecvPrePrim_nonB2_eq_of_some bSt pv (mem_support_embedPrim _ hpre); subst hNbEq
    simp only [Option.map_some, v, Ext.step_wk, Ext.refl_wk, Expr.eval, Env.get_zero, map_bind]
    let ΔMk : List PT := mkKeyTy :: .prod m5RecvSchedResTy (.prod (.list (B 32)) (.opt mkKeyTy)) :: Δ
    let envMk : Env ΔMk := .cons (mkKeyToVal mkK) (.cons (m5RecvSchedResToVal schedRes, (bSt.nonB2RootKeys, some
        (mkKeyToVal mkK))) env)
    have hTag := m5IntBTagChalC_eval K_on bStV (.var (.zero : Var ΔMk _)) (pmrAd (v p)) (pkmAeadCt (pmrMsg (v p)))
      envMk j_mk bSt mkK pv.ad pv.msg.aeadCt (by simp [envMk, Env.get_succ, hb]) rfl
      (by simp [envMk, v, Ext.step_wk, Expr.eval, Env.get_succ, hp, preparedM5RecvToVal])
      (by simp [envMk, pkmAeadCt, pmrMsg, v, Ext.step_wk, Expr.eval, Env.get_succ, hp, preparedM5RecvToVal, preKeyMsgToVal, preKeyMsgV]) hBorn
    dsimp only [envMk] at hTag
    exact (congrArg (· >>= _) hTag).trans ((bind_map_left _ _ _).trans (bind_congr fun _ => by simp only [map_pure]; rfl))

/-! ## Section 3: Support-Boundedness Lemmas for Branch B -/

private theorem evalMkBirthTagChal_bounded {S : Setup} {nBorn : ℕ}
    (j_mk : ℕ) (born : List (MkKey S)) (tk? : Option
        (MkKey S)) (mkKey : MkKey S) (ad ct : Bytes) (hBorn : born.length ≤ nBorn)
    {r : List (MkKey S) × Option (MkKey S) × Bool} (hr : r ∈ support (evalMkBirthTagChal j_mk born tk? mkKey ad ct)) :
    r.1.length ≤ nBorn + 1 := by
  unfold evalMkBirthTagChal at hr; dsimp only at hr
  split_ifs at hr <;> (try (rw [mem_support_bind_iff] at hr; rcases hr with ⟨_, _, hr⟩)) <;>
    (rw [support_pure, Set.mem_singleton_iff] at hr; subst hr; simp; omega)

private theorem evalAuthM5PrfBRecvSchedulePrim_bounded {S : Setup} {nOn nRo nRoot nNb nBorn : ℕ}
    (j_mk : ℕ) (bSt : AuthM5PrfBState S) (p : PreparedAuthM5Recv S)
    (hB : AuthM5ListsBounded nOn nRo nRoot bSt.mst) (hBase : p.hstDec.base = bSt.mst.hyb.base)
    (hNb : bSt.nonB2RootKeys.length ≤ nNb) (hBorn : bSt.bornMkKeys.length ≤ nBorn)
    {r : AuthM5RecvScheduleRes S × List Bytes × List (MkKey S) × Option (MkKey S) × Bool}
    (hr : r ∈ support (evalAuthM5PrfBRecvSchedulePrim j_mk bSt p)) :
    CacheStepAtMostOne bSt.mst.hyb.base.roCache r.1.2.1 ∧ CacheStepAtMostOne bSt.mst.hyb.base.rootRoCache r.1.2.2.1 ∧
    r.1.2.2.2.1.length ≤ nOn + 1 ∧ r.1.2.2.2.2.length ≤ nOn + 1 ∧ r.2.1.length ≤ nNb + 1 ∧ r.2.2.1.length ≤ nBorn + 1 := by
  unfold evalAuthM5PrfBRecvSchedulePrim at hr; dsimp only at hr
  cases hM : p.matchedSess? with
  | some s =>
    simp only [hM] at hr; cases hEph : p.sameEph <;> simp only [hEph, Bool.false_eq_true, ↓reduceIte, mem_support_bind_iff] at hr
    · rcases hr with ⟨rIrc, hrIrc, sp?, _, hr⟩
      have hIrc' := evalIdealRootCache_length_le bSt.mst.idealRootCache s.sid p.dhRatchet hB.irc_le (mem_support_embedUnif _ (mem_support_embedPrim _ hrIrc))
      cases sp? with
      | none => rw [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨hBase ▸ Or.inl rfl, hBase ▸ Or.inl rfl, hIrc', Nat.le_succ_of_le hB.mkc_le, Nat.le_succ_of_le hNb, Nat.le_succ_of_le hBorn⟩
      | some _ =>
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr; rcases hr with ⟨_, hrTag, rfl⟩
        exact ⟨hBase ▸ Or.inl rfl, hBase ▸ Or.inl rfl, hIrc', Nat.le_succ_of_le hB.mkc_le, Nat.le_succ_of_le hNb,
            evalMkBirthTagChal_bounded j_mk _ _ _ _ _ hBorn hrTag⟩
    · rcases hr with ⟨sp?, _, hr⟩; rcases sp? with _ | ⟨_, _⟩
      · rw [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨hBase ▸ Or.inl rfl, hBase ▸ Or.inl rfl, Nat.le_succ_of_le hB.irc_le, Nat.le_succ_of_le hB.mkc_le, Nat.le_succ_of_le hNb, Nat.le_succ_of_le hBorn⟩
      · dsimp only at hr; split_ifs at hr <;> (rw [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨hBase ▸ Or.inl rfl, hBase ▸ Or.inl rfl, Nat.le_succ_of_le hB.irc_le, Nat.le_succ_of_le hB.mkc_le, Nat.le_succ_of_le hNb, Nat.le_succ_of_le hBorn⟩)
  | none =>
    simp only [hM, mem_support_bind_iff] at hr; rcases hr with ⟨rDr, hrDr, rRk, hrRk, hr⟩
    have hRoS := hBase ▸ evalHkdfRoPure_cacheStep p.hstDec.base.roCache p.secrets (mem_support_embedUnif _
        (mem_support_embedPrim _ hrDr))
    have hRtS := hBase ▸ evalRootKdfRoPure_cacheStep p.hstDec.base.rootRoCache rDr.1.rootKey p.dhRatchet (mem_support_embedUnif _ (mem_support_embedPrim _ hrRk))
    cases hUnc : p.isUncorruptedHonestSender <;> simp only [hUnc, Bool.false_eq_true, ↓reduceIte] at hr
    · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr; rcases hr with ⟨_, _, rfl⟩
      exact ⟨hRoS, hRtS, Nat.le_succ_of_le hB.irc_le, Nat.le_succ_of_le hB.mkc_le, by simp; omega, Nat.le_succ_of_le hBorn⟩
    · split_ifs at hr
      · rw [support_pure, Set.mem_singleton_iff] at hr
        subst hr
        exact ⟨hRoS, hRtS, Nat.le_succ_of_le hB.irc_le, Nat.le_succ_of_le hB.mkc_le, Nat.le_succ_of_le hNb,
            Nat.le_succ_of_le hBorn⟩
      · simp only [mem_support_bind_iff] at hr; rcases hr with ⟨sp?, _, hr⟩; cases sp? with
        | none => rw [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨hRoS, hRtS, Nat.le_succ_of_le hB.irc_le, Nat.le_succ_of_le hB.mkc_le, Nat.le_succ_of_le hNb, Nat.le_succ_of_le hBorn⟩
        | some _ =>
          simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr; rcases hr with ⟨_, hrTag, rfl⟩
          exact ⟨hRoS, hRtS, Nat.le_succ_of_le hB.irc_le, Nat.le_succ_of_le hB.mkc_le, Nat.le_succ_of_le hNb,
              evalMkBirthTagChal_bounded j_mk _ _ _ _ _ hBorn hrTag⟩

private theorem prfHmacBStep_send_bounded {S : Setup} {nOn nRo nRoot nNb : ℕ}
    (sid : SessionId S) (u : Fin S.N_id) (bu : PreKeyBundleInput) (m0 m1 : Bytes) (bSt : AuthM5PrfBState S)
    (hB : AuthM5ListsBounded nOn nRo nRoot bSt.mst) (hNb : bSt.nonB2RootKeys.length ≤ nNb)
    {r : AuthResponse × AuthM5PrfBState S}
    (hr : r ∈ support (embedPrim (spec := prfHmacSpec) (prepareAuthM5SendPrim false false S sid u bu m0 m1 bSt.mst) >>= fun p? =>
      match p? with
      | none => pure (.noneResp, bSt)
      | some p => embedPrim (spec := prfHmacSpec) (finishUnifSendPrim p bSt.mst bSt.nonB2RootKeys) >>= fun (resp, mst', nonB2') =>
        pure (resp, { bSt with mst := mst', nonB2RootKeys := nonB2' }))) :
    AuthM5ListsBounded (nOn + 1) (nRo + 1) (nRoot + 1) r.2.mst ∧
    CacheStepAtMostOne bSt.mst.hyb.base.roCache r.2.mst.hyb.base.roCache ∧
    CacheStepAtMostOne bSt.mst.hyb.base.rootRoCache r.2.mst.hyb.base.rootRoCache ∧
    r.2.nonB2RootKeys.length ≤ nNb + 1 ∧ r.2.bornMkKeys = bSt.bornMkKeys := by
  simp only [mem_support_bind_iff] at hr; rcases hr with ⟨p?, hp?, hr⟩
  cases p? with
  | none => rw [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨hB.mono (Nat.le_succ _) (Nat.le_succ _) (Nat.le_succ _), Or.inl rfl, Or.inl rfl, Nat.le_succ_of_le hNb, rfl⟩
  | some p =>
    obtain ⟨hRoS, hRtS⟩ :=
      prepareAuthM5SendPrim_cacheStep false false sid u bu m0 m1 bSt.mst (mem_support_embedPrim _ hp?)
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr; rcases hr with ⟨rU, hrU, rfl⟩
    have hrU0 := mem_support_embedPrim _ hrU
    obtain ⟨hL', hRo', hRt'⟩ := finishUnifSendPrim_bounded p bSt.mst bSt.nonB2RootKeys hB hRoS hRtS hrU0
    have hNb' : rU.2.2.length ≤ nNb + 1 := by
      have h0 : (if p.isIdealSend then bSt.nonB2RootKeys else p.drKey.rootKey :: bSt.nonB2RootKeys).length ≤ nNb + 1 := by cases p.isIdealSend <;> simp <;> omega
      unfold finishUnifSendPrim at hrU0; dsimp only at hrU0; simp only [mem_support_bind_iff] at hrU0
      rcases hrU0 with ⟨_, _, sp?, _, hrU0⟩; cases sp? with
      | none => rw [support_pure, Set.mem_singleton_iff] at hrU0; subst hrU0; exact h0
      | some _ =>
        cases hId : p.isIdealSend <;> simp only [hId, Bool.false_eq_true, ↓reduceIte, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hrU0
        · rcases hrU0 with ⟨_, _, _, _, rfl⟩; simp; omega
        · rcases hrU0 with ⟨_, _, _, _, _, _, rfl⟩; exact Nat.le_succ_of_le hNb
    exact ⟨hL', hRo', hRt', hNb', rfl⟩

private theorem prfHmacBStep_recv_bounded {S : Setup} {nOn nRo nRoot nNb nBorn : ℕ}
    (j_mk : ℕ) (bSt : AuthM5PrfBState S) (prepPrim : OracleComp PrimBaseSpec (Option (PreparedAuthM5Recv S)))
    (hPrepProps : ∀ p, some p ∈ support prepPrim →
      p.hstDec.base = bSt.mst.hyb.base ∧ p.tag.hstDec = p.hstDec ∧
      p.hstDec.recvKemRecs.length = bSt.mst.hyb.recvKemRecs.length + 1 ∧
      p.hstDec.initKemRecs = bSt.mst.hyb.initKemRecs ∧ p.hstDec.idealSessions = bSt.mst.hyb.idealSessions ∧
      (match p.tag with | .opk _ _ _ _ _ _ ut _ _ => ut.length ≤ bSt.mst.hyb.base.seenKyberBaseKeys.length + 1
                        | .noOpk _ _ _ _ _ ut _ _ => ut.length ≤ bSt.mst.hyb.base.seenKyberBaseKeys.length + 1))
    (hB : AuthM5ListsBounded nOn nRo nRoot bSt.mst) (hNb : bSt.nonB2RootKeys.length ≤ nNb) (hBorn : bSt.bornMkKeys.length ≤ nBorn)
    {r : AuthResponse × AuthM5PrfBState S}
    (hr : r ∈ support (embedPrim (spec := prfHmacSpec) prepPrim >>= fun p? =>
      match p? with
      | none => pure (.noneResp, bSt)
      | some p => evalAuthM5PrfBRecvSchedulePrim j_mk bSt p >>= fun (schedRes, nonB2', bornMk', tk', fMk) =>
        embedPrim (spec := prfHmacSpec) (p.tag.finishPrim false schedRes) >>= fun (resp, mst') =>
        pure (resp, { mst := mst', nonB2RootKeys := nonB2', bornMkKeys := bornMk', targetMkKey? := tk', forgedMk := bSt.forgedMk || fMk }))) :
    AuthM5ListsBounded (nOn + 1) (nRo + 1) (nRoot + 1) r.2.mst ∧
    CacheStepAtMostOne bSt.mst.hyb.base.roCache r.2.mst.hyb.base.roCache ∧
    CacheStepAtMostOne bSt.mst.hyb.base.rootRoCache r.2.mst.hyb.base.rootRoCache ∧
    r.2.nonB2RootKeys.length ≤ nNb + 1 ∧ r.2.bornMkKeys.length ≤ nBorn + 1 := by
  simp only [mem_support_bind_iff] at hr; rcases hr with ⟨p?, hp?, hr⟩; have hp0 := mem_support_embedPrim _ hp?
  cases p? with
  | none => rw [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨hB.mono (Nat.le_succ _) (Nat.le_succ _) (Nat.le_succ _), Or.inl rfl, Or.inl rfl, Nat.le_succ_of_le hNb, Nat.le_succ_of_le hBorn⟩
  | some p =>
    obtain ⟨hBase, hTagHst, hRecvR, hInitR, hIdeal, hUt⟩ := hPrepProps p hp0
    simp only [mem_support_bind_iff] at hr; rcases hr with ⟨⟨⟨res?, rc', rrc', irc', mkc'⟩, nonB2', bornMk', tk', fMk⟩, hrSched, ⟨resp, mst'⟩, hout, hr⟩
    rw [support_pure, Set.mem_singleton_iff] at hr; subst hr
    obtain ⟨hRoS, hRtS, hIrc', hMkc', hNb', hBorn'⟩ :=
      evalAuthM5PrfBRecvSchedulePrim_bounded j_mk bSt p hB hBase hNb hBorn hrSched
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
    exact ⟨hRes.1, hRes.2.1, hRes.2.2, hNb', hBorn'⟩

/-! ## Section 4: Branch-B Unified Send/Recv & 12-Arm Step Simulation -/

private theorem m5IntSendKC_eval_B (S : Setup) (F : AuthKindFuels) (opk : Bool) (j_mk : ℕ) (bSt : AuthM5PrfBState S)
    (u : Fin S.N_id) (iv : ℕ) (sid : SessionId S) (bu : PreKeyBundleInput) (m0 m1 : Bytes)
    (hSidVal : (if opk then (Sum.inl (u.val, iv) : sessionIdTy.denote) else Sum.inr (Sum.inl (u.val,
        iv))) = sessionIdToVal sid)
    (hLists : AuthM5ListsBounded F.K_on F.K_ro F.K_ro bSt.mst) :
    (m5IntSendKC S F opk).eval (.cons ((authM5StateToVal bSt.mst, .inr (.inr (armBStToVal j_mk bSt))), (u.val, (iv,
        (preKeyBundleToVal bu, (m0, m1))))) .nil) =
      (fun r : AuthResponse × AuthM5PrfBState S => ((authRespToVal r.1, authM5StateToVal r.2.mst), .inr (.inr
          (armBStToVal j_mk r.2)))) <$>
      (if (if opk then bu.opkB?.isNone else bu.opkB?.isSome) then pure (.noneResp, bSt)
       else embedPrim (prepareAuthM5SendPrim false false S sid u bu m0 m1 bSt.mst) >>= fun p? =>
         match p? with
         | none => pure (.noneResp, bSt)
         | some p => embedPrim (finishUnifSendPrim p bSt.mst bSt.nonB2RootKeys) >>= fun (resp, mst', nonB2') =>
           pure (resp, { bSt with mst := mst', nonB2RootKeys := nonB2' })) := by
  unfold m5IntSendKC
  simp only [letV, eval_letC, Comp.eval, Expr.eval, Env.get_succ, Env.get_zero, v, Ext.step_wk, Ext.refl_wk]
  have hCondEval : (if opk = true then Expr.not (isSomeE (pkbOpkB? (.var .zero))) else isSomeE (pkbOpkB?
      (.var .zero))).eval
      ((.cons (preKeyBundleToVal bu) (.cons (u.val, (iv, (preKeyBundleToVal bu, (m0, m1)))) (.cons (Sum.inr (Sum.inr
          (armBStToVal j_mk bSt)))
        (.cons (authM5StateToVal bSt.mst) (.cons ((authM5StateToVal bSt.mst, Sum.inr (Sum.inr (armBStToVal j_mk bSt))), (u.val, (iv, (preKeyBundleToVal bu, (m0, m1))))) .nil))))) :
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
    | none => simp only [Option.map_none, Expr.eval, Env.get_succ, aNone, authRespToVal, authRenc, map_pure]; rw [bumpSendCountIfSE_eval_inr_inr _ _ (armBStToVal j_mk bSt) rfl]; rfl
    | some pv =>
      simp only [Option.map_some, caseSumV, Comp.eval, Expr.eval, Env.get_zero, Env.get_succ,
          liftPrimComp_prfHmac_eval, map_bind]
      let ΔTail : List PT := [armBStTy, .sum armSStTy armBStTy, preparedM5SendTy, .opt preparedM5SendTy,
          preKeyBundleTy, sendQTy, intArmStateTy, authM5StateTy, .prod (.prod authM5StateTy intArmStateTy) sendQTy]
      have hTail := congrArg (embedPrim (spec := prfHmacSpec)) (m5IntBSendTailC_eval
        (.zero : Var [preparedM5SendTy, .opt preparedM5SendTy, preKeyBundleTy, sendQTy, intArmStateTy, authM5StateTy,
            .prod (.prod authM5StateTy intArmStateTy) sendQTy] preparedM5SendTy)
        (.zero : Var [authM5StateTy,
            .prod (.prod authM5StateTy intArmStateTy) sendQTy] authM5StateTy) (.zero : Var ΔTail armBStTy)
        ((.cons (armBStToVal j_mk bSt) (.cons (Sum.inr (armBStToVal j_mk bSt)) (.cons (preparedM5SendToVal pv) (.cons
            (some (preparedM5SendToVal pv)) (.cons (preKeyBundleToVal bu)
          (.cons (u.val, (iv, (preKeyBundleToVal bu, (m0, m1)))) (.cons (Sum.inr (Sum.inr (armBStToVal j_mk bSt)))
              (.cons (authM5StateToVal bSt.mst)
            (.cons ((authM5StateToVal bSt.mst, Sum.inr (Sum.inr (armBStToVal j_mk bSt))), (u.val, (iv,
                (preKeyBundleToVal bu, (m0, m1))))) .nil))))))))) : Env ΔTail) j_mk pv bSt rfl rfl rfl)
      rw [embedPrim_map] at hTail
      exact (congrArg (· >>= _) hTail).trans ((bind_map_left _ _ _).trans (bind_congr fun _ => by simp only [map_pure]; rfl))
  · simp only [↓reduceIte, Expr.eval, aNone, authRespToVal, authRenc, map_pure]; rw [bumpSendCountIfSE_eval_inr_inr _ _ (armBStToVal j_mk bSt) rfl]

private theorem m5IntRecvKC_eval_B (S : Setup) (F : AuthKindFuels) (opk : Bool) (j_mk : ℕ) (bSt : AuthM5PrfBState S)
    (k : Fin S.N_id) (j : Fin S.N_recv) (x3 : ℕ) (msg : PreKeyMsg)
    (prepPrim : OracleComp PrimBaseSpec (Option (PreparedAuthM5Recv S)))
    (hPrepEval : (AuthM5KBase.prepareAuthM5RecvKC false S F.K_on opk
        (.zero : Var [authM5StateTy, .prod (.prod authM5StateTy intArmStateTy) recvQTy] authM5StateTy)
        (.zero : Var [recvQTy, intArmStateTy, authM5StateTy, .prod (.prod authM5StateTy intArmStateTy) recvQTy] recvQTy)).eval
          ((.cons (k.val, (j.val, (x3, preKeyMsgToVal msg))) (.cons (Sum.inr (Sum.inr (armBStToVal j_mk bSt)))
            (.cons (authM5StateToVal bSt.mst) (.cons ((authM5StateToVal bSt.mst, Sum.inr (Sum.inr
                (armBStToVal j_mk bSt))), (k.val, (j.val, (x3, preKeyMsgToVal msg)))) .nil)))) :
            Env [recvQTy, intArmStateTy, authM5StateTy,
                .prod (.prod authM5StateTy intArmStateTy) recvQTy]) = Option.map preparedM5RecvToVal <$> prepPrim)
    (hPrepProps : ∀ p, some p ∈ support prepPrim → p.hstDec.base = bSt.mst.hyb.base ∧ p.tag.hstDec = p.hstDec)
    (hLists : AuthM5ListsBounded F.K_on F.K_ro F.K_ro bSt.mst) (hNb : bSt.nonB2RootKeys.length ≤ F.K_ro) (hBorn : bSt.bornMkKeys.length ≤ F.K_on) :
    (m5IntRecvKC S F opk).eval (.cons ((authM5StateToVal bSt.mst, .inr (.inr (armBStToVal j_mk bSt))), (k.val, (j.val,
        (x3, preKeyMsgToVal msg)))) .nil) =
      (fun r : AuthResponse × AuthM5PrfBState S => ((authRespToVal r.1, authM5StateToVal r.2.mst), .inr (.inr
          (armBStToVal j_mk r.2)))) <$>
      (embedPrim prepPrim >>= fun p? => match p? with
        | none => pure (.noneResp, bSt)
        | some p => evalAuthM5PrfBRecvSchedulePrim j_mk bSt p >>= fun (schedRes, nonB2', bornMk', tk', fMk) =>
          embedPrim (p.tag.finishPrim false schedRes) >>= fun (resp, mst') =>
          pure (resp, { mst := mst', nonB2RootKeys := nonB2', bornMkKeys := bornMk', targetMkKey? := tk', forgedMk := bSt.forgedMk || fMk })) := by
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
    let ΔSched : List PT := [armBStTy, .sum armSStTy armBStTy, preparedM5RecvTy, .opt preparedM5RecvTy, recvQTy,
        intArmStateTy, authM5StateTy, .prod (.prod authM5StateTy intArmStateTy) recvQTy]
    have hSched := m5IntBRecvSchedC_eval F.K_on F.K_ro
      (.zero : Var [authM5StateTy, .prod (.prod authM5StateTy intArmStateTy) recvQTy] authM5StateTy)
      (.zero : Var [preparedM5RecvTy, .opt preparedM5RecvTy, recvQTy, intArmStateTy, authM5StateTy,
          .prod (.prod authM5StateTy intArmStateTy) recvQTy] preparedM5RecvTy)
      (.zero : Var ΔSched armBStTy)
      ((.cons (armBStToVal j_mk bSt) (.cons (Sum.inr (armBStToVal j_mk bSt)) (.cons (preparedM5RecvToVal pv) (.cons
          (some (preparedM5RecvToVal pv))
        (.cons (k.val, (j.val, (x3, preKeyMsgToVal msg))) (.cons (Sum.inr (Sum.inr (armBStToVal j_mk bSt))) (.cons
            (authM5StateToVal bSt.mst)
          (.cons ((authM5StateToVal bSt.mst, Sum.inr (Sum.inr (armBStToVal j_mk bSt))), (k.val, (j.val, (x3,
              preKeyMsgToVal msg)))) .nil)))))))) : Env ΔSched)
      j_mk bSt pv rfl rfl rfl (hBase ▸ hLists.roCache_le) (hBase ▸ hLists.rootRoCache_le) hLists.irc_le hNb hBorn
    refine (bind_assoc _ _ _).trans ((congrArg (· >>= _) hSched).trans ((bind_map_left _ _ _).trans
        (bind_congr fun ⟨schedRes, _, _, _, _⟩ => ?_)))
    simp only [Expr.eval, Env.get_succ, Env.get_zero, pure_bind, v, Ext.step_wk, Ext.refl_wk, preparedM5RecvToVal]
    rw [finishAuthM5RecvKC_eval false S F.K_on _ _ _ pv.tag schedRes rfl rfl (hTagHst ▸ hBase ▸ hLists.principals_le)
      (hTagHst ▸ hBase ▸ hLists.opkEntries_le) (hTagHst ▸ hBase ▸ hLists.sentOPKEvents_le) (hTagHst ▸ hBase ▸ hLists.sentNoOPKEvents_le), embedPrim_map]
    exact (bind_map_left _ _ _).trans (bind_congr fun _ => by simp only [Prod.map, map_pure]; rfl)

private theorem prfHmacM5HandleC_step_B (S : Setup) (b : QueryBudget) (j_mk : ℕ)
    {β : Type} (c : Fin 4 → ℕ) (sA : intShadowStTy.denote) (bSt : AuthM5PrfBState S) (t : AuthQuery S)
    (hroom : ∀ j, authSimPred S j t → c j + 1 ≤ authSimBounds b j) (hInv : IntArmBInv S b c j_mk sA bSt)
    (kA : (authCodec S).R.denote × intShadowStTy.denote → OracleComp PrfHmacSimSpec β)
    (kS : AuthResponse × AuthM5PrfBState S → OracleComp PrfHmacSimSpec β)
    (hK : ∀ pA pS, (authCodec S).rdec t pA.1 = pS.1 → IntArmBInv S b (bumpPred (authSimPred S) c t) j_mk pA.2 pS.2 →
      kA pA = kS pS) :
    ((prfHmacM5HandleC S (AuthKindFuels.ofBudget S b)).eval (.cons sA (.cons ((authCodec S).qenc t) .nil)) >>= kA) =
    (prfHmacBStep S j_mk t bSt >>= kS) := by
  let F := AuthKindFuels.ofBudget S b
  have hCtr' : AuthCounterInv b (bumpPred (authSimPred S) c t) := hInv.ctr.bump t hroom
  have mkBInv : ∀ (hOn : authSimPred S 0 t) {pA : intShadowStTy.denote} {pS : AuthM5PrfBState S},
      AuthM5ShadowInv F.K_cap (c 0 + 1) (c 0 + c 1 + 1) (c 0 + c 2 + 1) pS.mst pA.1 →
      pA.2 = embedVal intArmStateTy (.inr (.inr (armBStToVal j_mk pS))) →
      pS.nonB2RootKeys.length ≤ c 0 + c 2 + 1 → pS.bornMkKeys.length ≤ c 0 + 1 →
      IntArmBInv S b (bumpPred (authSimPred S) c t) j_mk pA pS := fun hOn {pA} {pS} hSh hArm hNb hBn => by
    have h1 : ¬ authSimPred S 1 t := by cases t <;> simp [authSimPred, isAuthOnlineQuery, isAuthRoQuery] at hOn ⊢
    have h2 : ¬ authSimPred S 2 t := by cases t <;> simp [authSimPred, isAuthOnlineQuery, isAuthRoRootQuery] at hOn ⊢
    have hb0 : bumpPred (authSimPred S) c t 0 = c 0 + 1 := by simp [bumpPred, hOn]
    have hb1 : bumpPred (authSimPred S) c t 1 = c 1 := by simp [bumpPred, h1]
    have hb2 : bumpPred (authSimPred S) c t 2 = c 2 := by simp [bumpPred, h2]
    exact ⟨hCtr', by rw [hb0, hb1, hb2]; exact hSh.mono (le_refl _) (by omega) (by omega), hArm, by rw [hb0, hb2]; omega, by rw [hb0]; exact hBn⟩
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
      exact hK pA (pS.1, { bSt with mst := pS.2 }) hR (mkBInv hOn (hSh.mono (le_refl _) (Nat.le_succ _) (Nat.le_succ _)) (hArm'.trans hInv.arm_eq) (by dsimp only; have := hInv.nonB2_le; omega) (Nat.le_succ_of_le hInv.bornMk_le))
  have hSendArm : ∀ (opk : Bool) (u : Fin S.N_id) (iv : ℕ) (sid : SessionId S) (bu : PreKeyBundleInput) (m0 m1 : Bytes)
      (hOn : authSimPred S 0 t) (hSidVal : (if opk then (Sum.inl (u.val, iv) : sessionIdTy.denote) else Sum.inr
          (Sum.inl (u.val, iv))) = sessionIdToVal sid),
      ((m5IntSendArmC S F opk).eval (.cons (u.val, (iv, (_root_.ReductionDsl.bundleV bu, (m0, m1)))) (.cons sA (.cons
          ((authCodec S).qenc t) .nil))) >>= kA) =
      ((if (if opk then bu.opkB?.isNone else bu.opkB?.isSome) then pure (.noneResp, bSt)
        else embedPrim (prepareAuthM5SendPrim false false S sid u bu m0 m1 bSt.mst) >>= fun p? =>
          match p? with
          | none => pure (.noneResp, bSt)
          | some p =>
            embedPrim (finishUnifSendPrim p bSt.mst bSt.nonB2RootKeys) >>= fun (resp, mst', nonB2') =>
            pure (resp, { bSt with mst := mst', nonB2RootKeys := nonB2' })) >>= kS) := by
    intro opk u iv sid bu m0 m1 hOn hSidVal
    obtain ⟨_, _, _, _⟩ := hInv.ctr.online_step_bounds hOn hroom; dsimp only [m5IntSendArmC]
    refine m5IntOnlineArm_sim_bind F.K_cap (c 0) (c 0 + c 1) (c 0 + c 2) (c 0 + 1) (c 0 + c 1 + 1) (c 0 + c 2 + 1)
      (m5IntSendKC S F opk) t _ sA _ bSt.mst (.inr (.inr (armBStToVal j_mk bSt))) (u.val, (iv, (preKeyBundleToVal bu,
          (m0, m1))))
      _ (fun st => st.mst) (fun st => .inr (.inr (armBStToVal j_mk st))) hInv.shadow hInv.arm_eq
      (by rcases bu with ⟨_, _, _, _, _ | ⟨_, _⟩, _, _, _⟩ <;> rfl)
      (m5IntSendKC_eval_B S F opk j_mk bSt u iv sid bu m0 m1 hSidVal (hInv.shadow.lists.mono (by dsimp only [F]; omega) (by dsimp only [F]; omega) (by dsimp only [F]; omega)))
      (fun _ hpS => by
        by_cases hN : (if opk then bu.opkB?.isNone else bu.opkB?.isSome) = true
        · simp only [hN, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hpS; subst hpS
          exact ⟨hInv.shadow.lists.mono (Nat.le_succ _) (Nat.le_succ _) (Nat.le_succ _), Or.inl rfl, Or.inl rfl⟩
        · simp only [hN] at hpS
          obtain ⟨hL', hRoS, hRtS, _, _⟩ :=
            prfHmacBStep_send_bounded sid u bu m0 m1 bSt hInv.shadow.lists hInv.nonB2_le hpS
          exact ⟨hL', hRoS, hRtS⟩)
      (by dsimp only [F]; omega) (by dsimp only [F]; omega) kA kS fun pA pS hpS hR hSh hArm' => by
        by_cases hN : (if opk then bu.opkB?.isNone else bu.opkB?.isSome) = true
        · simp only [hN, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hpS; subst hpS
          exact hK pA _ hR (mkBInv hOn hSh hArm' (by dsimp only; have := hInv.nonB2_le; omega) (Nat.le_succ_of_le hInv.bornMk_le))
        · simp only [hN] at hpS; obtain ⟨_, _, _, hNb', hBornEq⟩ := prfHmacBStep_send_bounded sid u bu m0 m1 bSt hInv.shadow.lists hInv.nonB2_le hpS
          exact hK pA pS hR (mkBInv hOn hSh hArm' hNb' (hBornEq ▸ Nat.le_succ_of_le hInv.bornMk_le))
  have hRecvArm : ∀ (opk : Bool) (k : Fin S.N_id) (j : Fin S.N_recv) (x3 : ℕ) (msg : PreKeyMsg)
      (xA : (embedTy recvQTy).denote) (prepPrim : OracleComp PrimBaseSpec (Option (PreparedAuthM5Recv S)))
      (hOn : authSimPred S 0 t) (hx : xA = embedVal recvQTy (k.val, (j.val, (x3, preKeyMsgToVal msg))))
      (hPrepEval : (AuthM5KBase.prepareAuthM5RecvKC false S F.K_on opk
          (.zero : Var [authM5StateTy, .prod (.prod authM5StateTy intArmStateTy) recvQTy] authM5StateTy)
          (.zero : Var [recvQTy, intArmStateTy, authM5StateTy,
              .prod (.prod authM5StateTy intArmStateTy) recvQTy] recvQTy)).eval
            ((.cons (k.val, (j.val, (x3, preKeyMsgToVal msg))) (.cons (Sum.inr (Sum.inr (armBStToVal j_mk bSt)))
              (.cons (authM5StateToVal bSt.mst) (.cons ((authM5StateToVal bSt.mst, Sum.inr (Sum.inr
                  (armBStToVal j_mk bSt))), (k.val, (j.val, (x3, preKeyMsgToVal msg)))) .nil)))) :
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
        | none => pure (.noneResp, bSt)
        | some p => evalAuthM5PrfBRecvSchedulePrim j_mk bSt p >>= fun (schedRes, nonB2', bornMk', tk', fMk) =>
          embedPrim (p.tag.finishPrim false schedRes) >>= fun (resp, mst') =>
          pure (resp, { mst := mst', nonB2RootKeys := nonB2', bornMkKeys := bornMk', targetMkKey? := tk', forgedMk := bSt.forgedMk || fMk })) >>= kS) := by
    intro opk k j x3 msg xA prepPrim hOn hx hPrepEval hPrepProps
    obtain ⟨_, _, _, _⟩ := hInv.ctr.online_step_bounds hOn hroom; dsimp only [m5IntRecvArmC]
    refine m5IntOnlineArm_sim_bind F.K_cap (c 0) (c 0 + c 1) (c 0 + c 2) (c 0 + 1) (c 0 + c 1 + 1) (c 0 + c 2 + 1)
      (m5IntRecvKC S F opk) t xA sA _ bSt.mst (.inr (.inr (armBStToVal j_mk bSt))) (k.val, (j.val, (x3,
          preKeyMsgToVal msg)))
      _ (fun st => st.mst) (fun st => .inr (.inr (armBStToVal j_mk st))) hInv.shadow hInv.arm_eq hx
      (m5IntRecvKC_eval_B S F opk j_mk bSt k j x3 msg prepPrim hPrepEval (fun p hp => let h := hPrepProps p hp; ⟨h.1, h.2.1⟩)
        (hInv.shadow.lists.mono (by dsimp only [F]; omega) (by dsimp only [F]; omega) (by dsimp only [F]; omega))
        (Nat.le_trans hInv.nonB2_le (by dsimp only [F]; omega)) (Nat.le_trans hInv.bornMk_le (by dsimp only [F]; omega)))
      (fun _ hpS => let ⟨hL', hRoS, hRtS, _, _⟩ := prfHmacBStep_recv_bounded j_mk bSt _ hPrepProps hInv.shadow.lists hInv.nonB2_le hInv.bornMk_le hpS; ⟨hL', hRoS, hRtS⟩)
      (by dsimp only [F]; omega) (by dsimp only [F]; omega) kA kS fun pA pS hpS hR hSh hArm' =>
        let ⟨_, _, _, hNb', hBorn'⟩ :=
          prfHmacBStep_recv_bounded j_mk bSt _ hPrepProps hInv.shadow.lists hInv.nonB2_le hInv.bornMk_le hpS
        hK pA pS hR (mkBInv hOn hSh hArm' hNb' hBorn')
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
    dsimp only [dispatchAuthQEval, prfHmacBStep, stepAuthM5OtherPrim]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Comp.eval, Expr.eval, Expr.v1, Env.get, embedPrim_pure,
        pure_bind]
    exact hK (aNoneAtomicE.eval ((.cons () (.cons sA (.cons ((authCodec S).qenc .revealDhSecrets) .nil))) : Env [.unit, intShadowStTy, (authCodec S).Q]), sA)
      (.noneResp, bSt) rfl (mkBInv trivial (hInv.shadow.mono (Nat.le_succ _) (by omega) (by omega)) hInv.arm_eq (by dsimp only; have := hInv.nonB2_le; omega) (Nat.le_succ_of_le hInv.bornMk_le))
  | roQuery sec =>
    obtain ⟨_, _, _⟩ := hInv.ctr.ro_step_bounds (t := .roQuery sec) trivial hroom
    dsimp only [dispatchAuthQEval, authCodec, _root_.SignalPqxdh.Costed.authQenc, prfHmacBStep, stepAuthM5OtherPrim]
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
          by simp only [bumpPred, authSimPred, isAuthOnlineQuery, isAuthRoRootQuery, ↓reduceIte]; exact hInv.nonB2_le,
          by simp only [bumpPred, authSimPred, isAuthOnlineQuery, ↓reduceIte]; exact hInv.bornMk_le⟩
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, pqChalIface_liftP_eq (C := hmacPrfOracle)] at hSim
    exact (bind_assoc _ _ _).trans ((congrArg _ (funext fun _ => by simp only [Expr.eval, Expr.v0, Expr.v2, Env.get]; exact pure_bind _ _)).trans (hSim.trans ((bind_assoc _ _ _).trans (congrArg _ (funext fun _ => pure_bind _ _)))))
  | roRootQuery rk dh =>
    obtain ⟨_, _, _⟩ := hInv.ctr.roRoot_step_bounds (t := .roRootQuery rk dh) trivial hroom
    dsimp only [dispatchAuthQEval, authCodec, _root_.SignalPqxdh.Costed.authQenc, prfHmacBStep, stepAuthM5OtherPrim]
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
        rw [addNonB2IfSBAtomicE_eval_inr_inr (.snd .v2) (.fst .v1) ((.cons pA (.cons (rk, dh) (.cons sA (.cons ((authCodec S).qenc (.roRootQuery rk dh)) .nil)))) : Env [.prod authRespAtomicTy authM5ShadowStTy, .prod (PB 32) (PB 32), intShadowStTy, (authCodec S).Q]) j_mk bSt rk hInv.arm_eq rfl]
        exact hK _ _ hR ⟨hCtr', by simp only [bumpPred, authSimPred, isAuthOnlineQuery, isAuthRoQuery, isAuthRoRootQuery, ↓reduceIte]; exact hSh.mono (le_refl _) (by omega) (by omega),
          rfl, by simp only [bumpPred, authSimPred, isAuthOnlineQuery, isAuthRoRootQuery, ↓reduceIte, List.length_cons]; have := hInv.nonB2_le; omega,
          by simp only [bumpPred, authSimPred, isAuthOnlineQuery, ↓reduceIte]; exact hInv.bornMk_le⟩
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

/-! ## Section 5: Full Branch-B Arm Simulation Theorem -/

/-- Full Branch-B arm simulation from post-init state to final `Bool`, matching `prfHmacBArm`
    conditioned on `secb`. -/
theorem prfHmacM5_branchB_eval (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) (j_mk : ℕ) (secb : Bool) :
    ((simulateQ (handlerImpl (prfHmacM5HandleC S (AuthKindFuels.ofBudget S b))) A.1.run).run
        ((embedVal authM5StateTy (authM5StateToVal (AuthM5State.empty S secb)),
          (emptyRoBothAvlE.eval (.nil : Env []))),
         embedVal intArmStateTy (.inr (.inr (armBStToVal j_mk (AuthM5PrfBState.empty S secb))))) >>=
      fun p => (prfHmacM5FinishC (AuthKindFuels.ofBudget S b)).eval (.cons p.2 (.cons p.1 .nil))) =
    (runWithChalStepM5 (prfHmacBStep S j_mk) A.1.run (AuthM5PrfBState.empty S secb) >>=
      fun (_, st) => pure st.forgedMk) := by
  set F := AuthKindFuels.ofBudget S b
  exact simulateQ_handlerImpl_eq_runWithChalStepM5 (S := S) (b := b) (I := pqPrfHmacIface) pqPrfHmacIface_fwdU_eq
    (prfHmacM5HandleC S F) (prfHmacBStep S j_mk) (IntArmBInv S b · j_mk)
    (fun c sA sS t _ hroom hInv kA kS hK => prfHmacM5HandleC_step_B S b j_mk c sA sS t hroom hInv kA kS hK)
    A.1.run (fun _ => 0)
    ((embedVal authM5StateTy (authM5StateToVal (AuthM5State.empty S secb)), (emptyRoBothAvlE.eval (.nil : Env []))),
     embedVal intArmStateTy (.inr (.inr (armBStToVal j_mk (AuthM5PrfBState.empty S secb)))))
    (AuthM5PrfBState.empty S secb) (fun _ => Nat.zero_le _)
    (fun j => by simpa [Nat.sub_zero] using boundedAdv_isQueryBoundP_auth S b A j)
    ⟨AuthCounterInv.zero b, AuthM5ShadowInv.empty S secb F.K_cap, rfl,
        by simp [AuthM5PrfBState.empty], by simp [AuthM5PrfBState.empty]⟩
    (fun p => (prfHmacM5FinishC F).eval (.cons p.2 (.cons p.1 .nil))) (fun p => pure p.2.forgedMk)
    fun _ a sA' bSt' _ hInv' => by
      dsimp only [prfHmacM5FinishC]
      refine (liftM5Comp1_prfHmac_eval (m5IntFinishLegC F.K_on) (.snd .v0) ((.cons sA' (.cons a .nil)) : Env [intShadowStTy, .bool])).trans ?_
      rw [show projVal intArmStateTy ((Expr.snd .v0 : Expr pqAtomicOps [intShadowStTy, .bool] _).eval (.cons sA' (.cons a .nil))) =
          .inr (.inr (armBStToVal j_mk bSt')) by simp only [Expr.eval, Expr.v0, Env.get, hInv'.arm_eq, projVal_embedVal]]
      dsimp only [m5IntFinishLegC]
      simp only [caseSumV, Comp.eval, Expr.eval, Env.get_zero, armBForged, armBStToVal]
      rfl

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntSimB
