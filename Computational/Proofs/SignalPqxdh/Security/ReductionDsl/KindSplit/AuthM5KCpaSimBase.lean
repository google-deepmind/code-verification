/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpa -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseSim -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfSharedEval

/-!
# `pqxdhOps` Evaluation & Boundedness Layer for `aeadCpaM5_1KeyKindProg`

Proves evaluation equivalence and list-length / cache-step preservation for every `pqxdhOps`
CPA subroutine defined in `AuthM5KCpa.lean`, including the key freshness property
`prepareAuthM5SendPrim_fresh_roCaches_eq` (which guarantees `resume` preserves both RO caches
verbatim and therefore needs no post-resume AVL synchronization).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaSimBase

open OracleSpec OracleComp
open _root_.SignalPqxdh (Setup QueryBudget Bytes AuthQuery AuthResponse SessionId
  PreKeyBundleInput PreKeyMsg DRKey MessageKeys PrimBaseSpec firstMsgAD
  authMaxMsgLen authMaxWireLen)
open _root_.SignalPqxdh.LegacyCosted (pqxdhOps pqPrimIface B)
open _root_.SignalPqxdh.Security (primQ embedUnif sameSaltKey)
open _root_.SignalPqxdh.Security.RoKem (sampleIndexRange)
open _root_.Proofs.SignalPqxdh.Security (
  AuthM5State PreparedAuthM5Send PreparedAuthM5Recv AuthM5RecvTag AuthM5RecvScheduleRes
  prepareAuthM5SendPrim prepareAuthM5RecvOPKPrim prepareAuthM5RecvNoOPKPrim
  sampleSendDrKeyPrim sampleSendRkPrim finishAuthM5SendNoP
  finishRecvScheduleG3_7TailPrim
  AuthM5CpaState AuthM5CpaPauseData
  evalAuthM5RecvScheduleForcedNonePrim sampleCkCpaPrim authM5WithCaches authM5EraseEvents
  finishPreparedSendCpaNormalPrim cpaNormalStepPrim tryPauseSendCpaPrim cpaChooseStepPrim)
open _root_.ReductionDsl (Var Expr Comp Env)
open _root_.Computational.Proofs.ReductionDsl.StepSim (mem_support_simulateQ)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase (
  CacheStepAtMostOne)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (
  PT Ext v bindV letV caseOptV eLet eCaseOpt litB natLt natEq isSomeE firstMsgADE
  preKeyBundleToVal preKeyMsgToVal drKeyToVal msgKeysToVal authRespToVal
  authStateToVal authHybridStateToVal idealAuthSessionToVal
  sendQTy recvQTy
  peIkAPk pkbIkB pkbOpkB? pkmPqRatchetMsg pkmAeadCt
  iasSid iasSpqrSalt? iasDrKey iasRk1 iasCk1_1
  asSecb asHasWonAuth asPrincipals asSpkBundles asOpkEntries asSessions
  asUsedSendSessions asUsedRecvOPK asUsedRecvNoOPK asUsedKyberTriples
  asSentOPKEvents asSentNoOPKEvents asRecvdOPKEvents asRecvdNoOPKEvents
  asRoCache asRootRoCache asAdvKeys stMk stUpd
  ahsBase ahsInitKemRecs ahsRecvKemRecs ahsIdealSessions ahsMk ahsUpd aNone
  eval_letC Ext.step_wk Ext.refl_wk Env.get_succ Env.get_zero queryPrim_eval evalPrimQ evalPrimOp
  bytesBeq_eval natEq_eval natLt_expr_eval isSomeE_eval sameSaltKeyE_eval widenB_eval
  firstMsgADE_eval
  samplePrim_bool_eval samplePrim_bytes32_eval samplePrim_msgKeys80_eval samplePrim_index_eval
  hkdfRoC_eval rootRoC_eval)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (
  authM5StateTy RSM5 authM5StateToVal idealRootCacheToVal m5MkSaltCacheToVal
  m5Hyb m5Irc m5Mkc m5Base m5Upd m5SetBase
  emptyAuthM5StateE dummyMsgKeysE iasAd iasAeadCt iasMsgPlain iasMsgPlainWire
  preparedM5SendTy preparedM5SendToVal
  pmsUEntry pmsIsFresh pmsIsIdeal pmsFlags pmsBundle pmsM01 pmsEphAPk pmsSpqrCoins
  pmsDrKey pmsCk1_0 pmsRkCk pmsKeys7 pmsMsgPlain
  m5PersistPreparedSendE finishAuthM5SendNoPE prepareAuthM5SendKC
  m5RecvSchedResTy preparedM5RecvTy preparedM5RecvToVal m5RecvSchedResToVal
  pmrSecrets pmrDhR pmrAd pmrMsg pmrIsUncorr pmrMatched? pmrSameEph pmrHstDec pmrTag
  prepareAuthM5RecvKC finishAuthM5RecvKC evalIdealRootCacheKC finishRecvG3_7TailKC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseSim (
  AuthM5ListsBounded
  m5PersistPreparedSendE_eval finishAuthM5SendNoPE_eval
  prepareAuthM5SendKC_eval prepareAuthM5RecvKC_eval_opk prepareAuthM5RecvKC_eval_noOpk
  finishAuthM5RecvKC_eval evalIdealRootCacheKC_eval finishRecvG3_7TailKC_eval
  evalHkdfRoPure_cacheStep evalRootKdfRoPure_cacheStep
  prepareAuthM5SendPrim_cacheStep finishAuthM5SendNoP_bounded
  prepareAuthM5RecvOPKPrim_props prepareAuthM5RecvNoOPKPrim_props
  evalIdealRootCache_length_le authM5RecvTag_finishPrim_bounded)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpa (
  m5CpaMetaTy m5CpaPayloadTy m5CpaChOutLegTy m5CpaResLegTy m5CpaPreLegTy
  m5CpaMetaToVal m5CpaPauseDataToVal
  cmIdx cmSendCount cmSecb cmIncSend m5CpaEraseEventsE m5GetDBytesE
  m5CpaSampleCkKC evalRecvScheduleForcedNoneKC m5CpaRecvKC m5CpaRecvClosedKC
  m5CpaFinishNormalSendKC m5CpaFinishPreSendKC m5CpaSendPreKC m5CpaSendPostKC
  m5CpaSendPreClosedKC m5CpaSendPostClosedKC
  m5CpaInitLegC m5CpaChDoneLegC m5CpaResumeLegC)

/-! ## Section 1: Pure `Expr` Evaluators and Value Helpers -/

/-- Encodes `(resp, s')` for a normal CPA step into `m5CpaResLegTy.denote`. -/
@[expose, simp] def m5CpaResToVal {S : Setup} (idx : ℕ) (secb : Bool)
    (r : AuthResponse × AuthM5CpaState S) : m5CpaResLegTy.denote :=
  ((authRespToVal r.1, authM5StateToVal r.2.mst), m5CpaMetaToVal idx secb r.2)

/-- Encodes a pre-stage CPA step result into `m5CpaPreLegTy.denote`. -/
@[expose, simp] def m5CpaPreResToVal {S : Setup} (idx : ℕ) (secb : Bool) :
    Sum (AuthResponse × AuthM5CpaState S) (Bytes × Bytes × Bytes × AuthM5CpaPauseData S) →
      m5CpaPreLegTy.denote
  | .inl r => .inl (m5CpaResToVal idx secb r)
  | .inr (ad, m0, m1, pd) => .inr ((ad, (m0, m1)), m5CpaPauseDataToVal pd)

theorem m5CpaEraseEventsE_eval {S : Setup} {Γ : List PT}
    (m : Expr pqxdhOps Γ authM5StateTy) (env : Env Γ) (mst : AuthM5State S)
    (hm : m.eval env = authM5StateToVal mst) :
    (m5CpaEraseEventsE m).eval env = authM5StateToVal (authM5EraseEvents mst) := by
  simp only [m5CpaEraseEventsE, authM5EraseEvents, m5SetBase, m5Upd, m5Base, m5Hyb, m5Irc, m5Mkc,
    ahsUpd, ahsMk, ahsBase, ahsInitKemRecs, ahsRecvKemRecs, ahsIdealSessions,
    stUpd, stMk, asSecb, asPrincipals, asSpkBundles, asOpkEntries, asSessions,
    asUsedSendSessions, asUsedRecvOPK, asUsedRecvNoOPK, asUsedKyberTriples,
    asRoCache, asRootRoCache, asAdvKeys, eLet, v, Ext.wk, Expr.eval, Env.get,
    hm, authM5StateToVal, authHybridStateToVal, authStateToVal, List.map_nil]

theorem m5GetDBytesE_eval {w : ℕ+} {Γ : List PT}
    (o : Expr pqxdhOps Γ (.opt (B w))) (env : Env Γ) :
    (m5GetDBytesE o).eval env = (o.eval env).getD [] := by
  unfold m5GetDBytesE
  simp only [eCaseOpt, litB, v, Ext.wk, Expr.eval, Env.get]
  cases o.eval env <;> rfl

theorem dummyMsgKeysE_eval {Γ : List PT} (env : Env Γ) :
    (dummyMsgKeysE (Γ := Γ)).eval env = msgKeysToVal default := rfl

theorem iasMsgPlainWire_eval {S : Setup} {Γ : List PT}
    (s : Expr pqxdhOps Γ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealAuthSessionTy)
    (env : Env Γ) (sv : _root_.SignalPqxdh.Security.IdealAuthSession S)
    (hs : s.eval env = idealAuthSessionToVal sv) :
    (iasMsgPlainWire s).eval env = sv.msgPlain := by
  exact (widenB_eval authMaxMsgLen 4096 (iasMsgPlain s) env).trans
    (by simp only [iasMsgPlain, Expr.eval, hs, idealAuthSessionToVal])

theorem emptyAuthM5StateE_eval (S : Setup) {Γ : List PT}
    (secbE : Expr pqxdhOps Γ .bool) (env : Env Γ) (secb : Bool)
    (h : secbE.eval env = secb) :
    (emptyAuthM5StateE secbE).eval env = authM5StateToVal (AuthM5State.empty S secb) := by
  simp only [emptyAuthM5StateE,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.emptyAuthHybridStE,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.emptyAuthStE,
    Expr.eval, h, authM5StateToVal, authHybridStateToVal, authStateToVal,
    idealRootCacheToVal, m5MkSaltCacheToVal,
    AuthM5State.empty, _root_.SignalPqxdh.Security.AuthHybridState.empty,
    _root_.SignalPqxdh.AuthState.empty, List.map_nil]

/-! ## Section 2: `pqxdhOps` Subroutine Evaluation Equivalence -/

theorem m5CpaSampleCkKC_eval {Γ : List PT}
    (isIdealE : Expr pqxdhOps Γ .bool) (ck1_0E : Expr pqxdhOps Γ (B 32))
    (env : Env Γ) (isIdeal : Bool) (ck1_0 : Bytes)
    (hi : isIdealE.eval env = isIdeal) (hc : ck1_0E.eval env = ck1_0) :
    (m5CpaSampleCkKC isIdealE ck1_0E).eval env = sampleCkCpaPrim isIdeal ck1_0 := by
  unfold m5CpaSampleCkKC sampleCkCpaPrim
  simp only [letV, eval_letC, Expr.eval, hi, hc]
  cases isIdeal
  · simp only [Bool.false_eq_true, ↓reduceIte, bindV, Comp.eval, queryPrim_eval,
      v, Ext.step_wk, Ext.refl_wk, Env.get_succ, Env.get_zero, Expr.eval]
    simp only [evalPrimQ, evalPrimOp]
  · simp only [↓reduceIte, bindV, Comp.eval, samplePrim_bytes32_eval,
      v, Ext.step_wk, Ext.refl_wk, Env.get_succ, Env.get_zero, Expr.eval]

theorem evalRecvScheduleForcedNoneKC_eval {S : Setup} (K_on K_ro : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (p : Var Γ₂ preparedM5RecvTy) [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ]
    (env : Env Δ) (m : AuthM5State S) (pv : PreparedAuthM5Recv S)
    (hm : Env.get env (h₁.wk mst) = authM5StateToVal m)
    (hp : Env.get env (h₂.wk p) = preparedM5RecvToVal pv)
    (hBase : pv.hstDec.base = m.hyb.base)
    (hIrc : m.idealRootCache.length ≤ K_on)
    (hRo : m.hyb.base.roCache.length ≤ K_ro)
    (hRt : m.hyb.base.rootRoCache.length ≤ K_ro) :
    (evalRecvScheduleForcedNoneKC K_on K_ro mst p (Δ := Δ)).eval env =
      m5RecvSchedResToVal <$> evalAuthM5RecvScheduleForcedNonePrim m pv := by
  unfold evalRecvScheduleForcedNoneKC evalAuthM5RecvScheduleForcedNonePrim
  simp only [letV, caseOptV, eval_letC, ahsBase, pmrHstDec, pmrMatched?,
    v, Ext.step_wk, Ext.refl_wk, Comp.eval, Expr.eval, Env.get_succ,
    hp, preparedM5RecvToVal, authHybridStateToVal, hBase]
  cases pv.matchedSess? with
  | none =>
    simp only [Option.map, bindV, Comp.eval]
    rw [hkdfRoC_eval S K_ro (.zero : Var _ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authStateTy)
      _ _ m.hyb.base rfl hRo]
    simp only [Expr.eval, Env.get_succ, hp, preparedM5RecvToVal,
      map_bind, bind_map_left]
    refine congrArg (_ >>= ·) (funext fun rDr => ?_)
    rw [rootRoC_eval S K_ro (.zero : Var _ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authStateTy)
      _ _ _ m.hyb.base rfl hRt]
    simp only [Expr.eval, Env.get_succ, Env.get_zero, hp, preparedM5RecvToVal,
      Prod.map, drKeyToVal, _root_.SignalPqxdh.LegacyCosted.drKeyV]
    refine congrArg (_ >>= ·) (funext fun rRk => ?_)
    cases pv.isUncorruptedHonestSender with
    | true =>
      simp only [↓reduceIte, hm, authM5StateToVal, m5RecvSchedResToVal, map_pure, Option.map_none]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, queryPrim_eval, Expr.eval, Env.get_succ, Env.get_zero]
      simp only [evalPrimQ, evalPrimOp, map_bind]
      refine congrArg (_ >>= ·) (funext fun mkSeed => ?_)
      refine congrArg (_ >>= ·) (funext fun ck1_1 => ?_)
      exact finishRecvG3_7TailKC_eval _ _ _ _ _ _ _ _ _ _ _ _
        rDr.1 rRk.1.1 mkSeed ck1_1 pv.ad pv.msg.pqRatchetMsg pv.msg.aeadCt
        rDr.2 rRk.2 m.idealRootCache m.mkSaltCache
        (by simp [Expr.eval]) rfl rfl rfl
        (by simp [Expr.eval, hp])
        (by simp [pkmPqRatchetMsg, pmrMsg, Expr.eval, hp,
          _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.preKeyMsgToVal,
          _root_.SignalPqxdh.LegacyCosted.preKeyMsgV])
        (by simp [pkmAeadCt, pmrMsg, Expr.eval, hp,
          _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.preKeyMsgToVal,
          _root_.SignalPqxdh.LegacyCosted.preKeyMsgV])
        (by simp [Expr.eval]) rfl
        (by simp [Expr.eval, hm])
        (by simp [Expr.eval, hm])
  | some s =>
    simp only [Option.map]
    cases pv.sameEph with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, bindV, Comp.eval]
      rw [evalIdealRootCacheKC_eval K_on _ _ _ _ m.idealRootCache s.sid pv.dhRatchet
        (by simp [Expr.eval, hm])
        (by simp [iasSid, Expr.eval, idealAuthSessionToVal])
        (by simp [Expr.eval, hp]) hIrc]
      simp only [map_bind, bind_map_left]
      refine congrArg (_ >>= ·) (funext fun rIrc => ?_)
      simp only [Expr.eval, Env.get_succ, Env.get_zero,
        asRoCache, asRootRoCache, hm, authM5StateToVal, authStateToVal,
        m5RecvSchedResToVal, Prod.map, map_pure, Option.map_none]
    | true =>
      simp only [↓reduceIte, bindV, Comp.eval, queryPrim_eval,
        iasDrKey, pkmPqRatchetMsg, pmrMsg, Expr.eval, Env.get_succ, Env.get_zero,
        hp, preparedM5RecvToVal, idealAuthSessionToVal, drKeyToVal,
        _root_.SignalPqxdh.LegacyCosted.drKeyV,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.preKeyMsgToVal,
        _root_.SignalPqxdh.LegacyCosted.preKeyMsgV]
      simp only [evalPrimQ, evalPrimOp, map_bind]
      refine congrArg (_ >>= ·) (funext fun sp? => ?_)
      cases sp? with
      | none =>
        simp only [Expr.eval, Env.get_succ, Env.get_zero,
          asRoCache, asRootRoCache, hm, authM5StateToVal, authStateToVal,
          m5RecvSchedResToVal, map_pure, Option.map_none]
      | some sp =>
        rcases sp with ⟨sp0, spSalt?⟩
        simp only [Expr.eval, Env.get_succ, Env.get_zero,
          sameSaltKeyE_eval, bytesBeq_eval, iasSpqrSalt?, iasAd, iasAeadCt,
          pmrAd, pkmAeadCt, hp, preparedM5RecvToVal,
          _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.preKeyMsgToVal,
          _root_.SignalPqxdh.LegacyCosted.preKeyMsgV]
        cases (sameSaltKey spSalt? s.spqrSalt? && pv.ad == s.ad && pv.msg.aeadCt == s.aeadCt)
        · simp only [Bool.false_eq_true, ↓reduceIte, Expr.eval, Env.get_succ, Env.get_zero,
            asRoCache, asRootRoCache, hm, authM5StateToVal, authStateToVal,
            m5RecvSchedResToVal, map_pure, Option.map_none]
        · let envSp : Env (.prod (B 32) (.opt (B 32)) :: .opt (.prod (B 32) (.opt (B 32))) ::
              _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealAuthSessionTy ::
              _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authStateTy :: Δ) :=
            .cons (sp0, spSalt?) (.cons (some (sp0, spSalt?))
              (.cons (idealAuthSessionToVal s) (.cons (authStateToVal m.hyb.base) env)))
          have hMp := iasMsgPlainWire_eval (.var (.succ (.succ .zero))) envSp s rfl
          dsimp only [envSp, idealAuthSessionToVal, drKeyToVal, _root_.SignalPqxdh.LegacyCosted.drKeyV] at hMp
          simp only [↓reduceIte]
          rw [hMp]
          simp only [Expr.eval, Env.get_succ, Env.get_zero,
            iasRk1, iasCk1_1, asRoCache, asRootRoCache,
            hm, authM5StateToVal, authStateToVal, m5RecvSchedResToVal,
            drKeyToVal, _root_.SignalPqxdh.LegacyCosted.drKeyV,
            map_pure, Option.map_some]

set_option hygiene false in
local macro "cpa_recv_closed_tac" evalFn:ident "," propsFn:ident "," arg3:ident : tactic => `(tactic| (
  unfold m5CpaRecvClosedKC m5CpaRecvKC cpaNormalStepPrim
  simp only [letV, bindV, caseOptV, eval_letC, Comp.eval, Expr.eval, Env.get_zero, Env.get_succ]
  rw [$evalFn false S K_on _ _ _ s.mst k j $arg3 msg rfl rfl hLists]
  simp only [map_bind, bind_map_left]
  refine bind_congr_of_forall_mem_support _ fun prep? hprep? => ?_
  cases prep? with
  | none =>
    simp [aNone, authRespToVal, _root_.SignalPqxdh.LegacyCosted.authRenc,
      v, Ext.step_wk, Ext.refl_wk, Expr.eval, Env.get_succ, Prod.map]
  | some p =>
    obtain ⟨hBase, hTagHst, _, _, _, _⟩ := $propsFn false k j $arg3 msg s.mst hprep?
    simp only [Option.map_some, v, Ext.step_wk, Ext.refl_wk, Expr.eval, Env.get_zero, Env.get_succ]
    have hMstDec :
        ((preparedM5RecvToVal p).2.2.2.2.2.2.2.2.2.2.1,
          (authM5StateToVal s.mst).2.1, (authM5StateToVal s.mst).2.2) =
        authM5StateToVal { s.mst with hyb := p.hstDec } := by
      simp [authM5StateToVal, preparedM5RecvToVal]
    rw [hMstDec, evalRecvScheduleForcedNoneKC_eval K_on K_ro _ _ _ { s.mst with hyb := p.hstDec } p
      rfl rfl rfl hLists.irc_le (hBase ▸ hLists.roCache_le) (hBase ▸ hLists.rootRoCache_le)]
    simp only [map_bind, bind_map_left]
    refine bind_congr fun sr => ?_
    rw [finishAuthM5RecvKC_eval false S K_on _ _ _ p.tag sr (by simp [preparedM5RecvToVal]) rfl
      (by rw [hTagHst, hBase]; exact hLists.principals_le)
      (by rw [hTagHst, hBase]; exact hLists.opkEntries_le)
      (by rw [hTagHst, hBase]; exact hLists.sentOPKEvents_le)
      (by rw [hTagHst, hBase]; exact hLists.sentNoOPKEvents_le)]
    simp only [bind_map_left]
    refine bind_congr fun res => ?_
    simp only [Prod.map, map_pure]
    rw [m5CpaEraseEventsE_eval (.snd (.var .zero)) _ res.2 rfl]))

theorem m5CpaRecvClosedKC_eval_opk (S : Setup) (K_on K_ro : ℕ) (idx : ℕ)
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (msg : PreKeyMsg)
    (s : AuthM5CpaState S) (hLists : AuthM5ListsBounded K_on K_ro K_ro s.mst) :
    (m5CpaRecvClosedKC S K_on K_ro true).eval
      (.cons (authM5StateToVal s.mst, (k.val, (j.val, (o.val, preKeyMsgToVal msg)))) .nil) =
      Prod.map authRespToVal (fun s' => authM5StateToVal s'.mst) <$>
        cpaNormalStepPrim S idx (.recvOPK k j o msg) s := by
  cpa_recv_closed_tac prepareAuthM5RecvKC_eval_opk, prepareAuthM5RecvOPKPrim_props, o

theorem m5CpaRecvClosedKC_eval_noOpk (S : Setup) (K_on K_ro : ℕ) (idx : ℕ)
    (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk) (msg : PreKeyMsg)
    (s : AuthM5CpaState S) (hLists : AuthM5ListsBounded K_on K_ro K_ro s.mst) :
    (m5CpaRecvClosedKC S K_on K_ro false).eval
      (.cons (authM5StateToVal s.mst, (k.val, (j.val, (l.val, preKeyMsgToVal msg)))) .nil) =
      Prod.map authRespToVal (fun s' => authM5StateToVal s'.mst) <$>
        cpaNormalStepPrim S idx (.recvNoOPK k j l msg) s := by
  cpa_recv_closed_tac prepareAuthM5RecvKC_eval_noOpk, prepareAuthM5RecvNoOPKPrim_props, l

theorem m5CpaFinishNormalSendKC_eval {S : Setup} {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy) (metaV : Var Γ₃ m5CpaMetaTy)
    [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] [h₃ : Ext Γ₃ Δ]
    (env : Env Δ) (idx : ℕ) (secb : Bool) (pv : PreparedAuthM5Send S) (s : AuthM5CpaState S)
    (hp : Env.get env (h₁.wk p) = preparedM5SendToVal pv)
    (hm : Env.get env (h₂.wk mst) = authM5StateToVal s.mst)
    (hmeta : Env.get env (h₃.wk metaV) = m5CpaMetaToVal idx secb s) :
    (m5CpaFinishNormalSendKC p mst metaV (Δ := Δ)).eval env =
      m5CpaResToVal idx secb <$> finishPreparedSendCpaNormalPrim pv s := by
  unfold m5CpaFinishNormalSendKC finishPreparedSendCpaNormalPrim
  simp only [bindV, Comp.eval, map_bind]
  rw [m5CpaSampleCkKC_eval _ _ env pv.isIdealSend pv.ck1_0
    (by simp [v, Expr.eval, hp]) (by simp [v, Expr.eval, hp])]
  refine bind_congr fun ckPair => ?_
  simp only [queryPrim_eval, v, Ext.step_wk, Ext.refl_wk, Expr.eval, Env.get_succ, hp, preparedM5SendToVal, drKeyToVal,
    _root_.SignalPqxdh.LegacyCosted.drKeyV]
  simp only [evalPrimQ, evalPrimOp]
  refine bind_congr fun sp? => ?_
  cases sp? with
  | none =>
    simp only [caseOptV, Comp.eval, Expr.eval, Env.get_succ, Env.get_zero,
      aNone, cmIncSend, cmIdx, cmSendCount, cmSecb,
      authRespToVal, _root_.SignalPqxdh.LegacyCosted.authRenc,
      m5CpaResToVal, m5CpaMetaToVal, authM5WithCaches, hmeta, map_pure]
    rw [m5PersistPreparedSendE_eval _ _ _ s.mst pv
      (by simp [Expr.eval, Env.get_succ, hm]) (by simp [Expr.eval, Env.get_succ, hp])]
  | some sp =>
    rcases sp with ⟨sp0, spqrSalt?, pqRatchetMsg⟩
    let spTy : PT := .prod (B 32) (.prod (.opt (B 32)) (B authMaxWireLen))
    let envSp : Env (spTy :: .opt spTy :: .prod (B 32) (B 32) :: Δ) :=
      .cons (sp0, (spqrSalt?, pqRatchetMsg)) (.cons (some (sp0, (spqrSalt?, pqRatchetMsg))) (.cons ckPair env))
    simp only [caseOptV, letV, eval_letC, Comp.eval, Expr.eval, Env.get_succ, Env.get_zero, hp, preparedM5SendToVal]
    have hAdEval : ∀ mk,
        (firstMsgADE (peIkAPk (pmsUEntry (Expr.var (h₁.wk p).succ.succ.succ.succ)))
          (pkbIkB (pmsBundle (Expr.var (h₁.wk p).succ.succ.succ.succ)))
          (pmsEphAPk (Expr.var (h₁.wk p).succ.succ.succ.succ))
          (.snd (.snd (.var (.succ .zero))))).eval (.cons (msgKeysToVal mk) envSp) =
        firstMsgAD pv.uEntry.ikAPk pv.bundle.ikB pv.ephAPk pqRatchetMsg := fun mk => by
      rw [firstMsgADE_eval]; simp [envSp, peIkAPk, pkbIkB, pmsUEntry, pmsBundle, Expr.eval, Env.get_succ, Env.get_zero,
        hp, preparedM5SendToVal, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.principalEntryToVal,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.preKeyBundleToVal]
    have hFinEval : ∀ mk aeadCt,
        (finishAuthM5SendNoPE (.var (.succ (.succ (.succ (.succ (.succ (.succ (h₁.wk p))))))))
          (.fst (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))
          (.snd (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))
          (.fst (.snd (.var (.succ (.succ (.succ .zero))))))
          (.snd (.snd (.var (.succ (.succ (.succ .zero))))))
          dummyMsgKeysE (.var (.succ .zero)) (.var .zero) (litB authMaxMsgLen [])
          (.var (.succ (.succ (.succ (.succ (.succ (.succ (h₂.wk mst))))))))).eval
          (.cons aeadCt (.cons (firstMsgAD pv.uEntry.ikAPk pv.bundle.ikB pv.ephAPk pqRatchetMsg) (.cons
              (msgKeysToVal mk) envSp))) =
        Prod.map authRespToVal authM5StateToVal
          (finishAuthM5SendNoP pv.sid pv.uEntry pv.peerPrincipal? pv.isFreshPeer pv.isIdealSend pv.bundle pv.m0 pv.m1
            pv.ekASk pv.ekAPk pv.ss pv.kemCt pv.ephASk pv.ephAPk pv.spkHon pv.opkHon pv.pqspkHon pv.drKey pv.rk1 pv.ck1_0
            ckPair.1 ckPair.2 spqrSalt? pqRatchetMsg default (firstMsgAD pv.uEntry.ikAPk pv.bundle.ikB pv.ephAPk pqRatchetMsg)
            aeadCt [] pv.roCache' pv.rootRoCache' s.mst) := fun _ _ =>
      finishAuthM5SendNoPE_eval _ _ _ _ _ _ _ _ _ _ _ pv ckPair.1 ckPair.2 spqrSalt? pqRatchetMsg default
        (firstMsgAD pv.uEntry.ikAPk pv.bundle.ikB pv.ephAPk pqRatchetMsg) _ [] s.mst hp rfl rfl rfl rfl rfl rfl rfl rfl hm
    dsimp only [envSp] at hAdEval hFinEval
    cases hI : pv.isIdealSend
    all_goals
      simp only [Bool.false_eq_true, ↓reduceIte, samplePrim_msgKeys80_eval]
      try (conv_lhs => arg 1; simp only [queryPrim_eval, Expr.eval, Env.get_succ, Env.get_zero, evalPrimQ, evalPrimOp])
      simp only [map_bind, bind_map_left]
      refine bind_congr fun mk => ?_
      simp only [hAdEval mk, queryPrim_eval, Expr.eval, Env.get_succ, Env.get_zero, hp, preparedM5SendToVal]
      simp only [evalPrimQ, evalPrimOp, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.valToMsgKeys_msgKeysToVal]
      refine bind_congr fun aeadCt => ?_
      rw [hFinEval mk aeadCt]
      simp only [hmeta, m5CpaMetaToVal, m5CpaResToVal, map_pure, Prod.map, hI]
      rw [m5CpaEraseEventsE_eval _ _ _ rfl]

theorem m5CpaFinishPreSendKC_eval_eq {S : Setup} {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy) (metaV : Var Γ₃ m5CpaMetaTy)
    [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] [h₃ : Ext Γ₃ Δ]
    (env : Env Δ) (idx : ℕ) (secb : Bool) (pv : PreparedAuthM5Send S) (s : AuthM5CpaState S)
    (hp : Env.get env (h₁.wk p) = preparedM5SendToVal pv)
    (hm : Env.get env (h₂.wk mst) = authM5StateToVal s.mst)
    (hmeta : Env.get env (h₃.wk metaV) = m5CpaMetaToVal idx secb s) :
    (m5CpaFinishPreSendKC p mst metaV (Δ := Δ)).eval env =
      m5CpaPreResToVal idx secb <$>
        (sampleCkCpaPrim pv.isIdealSend pv.ck1_0 >>= fun ckPair =>
         primQ (.spqrInitSend pv.drKey.pqrKey pv.spqrCoins) >>= fun sp? =>
           match sp? with
           | none =>
             pure (.inl (.noneResp,
               { mst := authM5WithCaches s.mst pv.roCache' pv.rootRoCache',
                 sendCount := s.sendCount + 1 }))
           | some (_, spqrSalt?, pqRatchetMsg) =>
             let ad := firstMsgAD pv.uEntry.ikAPk pv.bundle.ikB pv.ephAPk pqRatchetMsg
             if pv.isFreshPeer && s.sendCount == idx then
               pure (.inr (ad, pv.m0, pv.msgPlain,
                 { p := pv, mkSeed := ckPair.1, ck1_1 := ckPair.2,
                   spqrSalt? := spqrSalt?, pqRatchetMsg := pqRatchetMsg, ad := ad }))
             else
               (if pv.isIdealSend then embedUnif _root_.SignalPqxdh.sampleMessageKeys80
                else primQ (.deriveMsgKeys ckPair.1 spqrSalt?)) >>= fun mk =>
                 primQ (.aeadEnc mk ad pv.msgPlain) >>= fun aeadCt =>
                   let (resp, mst') :=
                     finishAuthM5SendNoP pv.sid pv.uEntry pv.peerPrincipal? pv.isFreshPeer pv.isIdealSend
                       pv.bundle pv.m0 pv.m1 pv.ekASk pv.ekAPk pv.ss pv.kemCt pv.ephASk pv.ephAPk
                       pv.spkHon pv.opkHon pv.pqspkHon pv.drKey pv.rk1 pv.ck1_0 ckPair.1 ckPair.2
                       spqrSalt? pqRatchetMsg default ad aeadCt [] pv.roCache' pv.rootRoCache' s.mst
                   pure (.inl (resp, { mst := authM5EraseEvents mst', sendCount := s.sendCount + 1 }))) := by
  unfold m5CpaFinishPreSendKC
  simp only [bindV, Comp.eval, map_bind]
  rw [m5CpaSampleCkKC_eval _ _ env pv.isIdealSend pv.ck1_0
    (by simp [v, Expr.eval, hp]) (by simp [v, Expr.eval, hp])]
  refine bind_congr fun ckPair => ?_
  simp only [queryPrim_eval, v, Ext.step_wk, Ext.refl_wk, Expr.eval, Env.get_succ, hp, preparedM5SendToVal, drKeyToVal,
    _root_.SignalPqxdh.LegacyCosted.drKeyV]
  simp only [evalPrimQ, evalPrimOp]
  refine bind_congr fun sp? => ?_
  cases sp? with
  | none =>
    simp only [caseOptV, Comp.eval, Expr.eval, Env.get_succ, Env.get_zero,
      aNone, cmIncSend, cmIdx, cmSendCount, cmSecb,
      authRespToVal, _root_.SignalPqxdh.LegacyCosted.authRenc,
      m5CpaPreResToVal, m5CpaResToVal, m5CpaMetaToVal, authM5WithCaches, hmeta, map_pure]
    rw [m5PersistPreparedSendE_eval _ _ _ s.mst pv
      (by simp [Expr.eval, Env.get_succ, hm]) (by simp [Expr.eval, Env.get_succ, hp])]
  | some sp =>
    rcases sp with ⟨sp0, spqrSalt?, pqRatchetMsg⟩
    let spTy : PT := .prod (B 32) (.prod (.opt (B 32)) (B authMaxWireLen))
    let envSp : Env (spTy :: .opt spTy :: .prod (B 32) (B 32) :: Δ) :=
      .cons (sp0, (spqrSalt?, pqRatchetMsg)) (.cons (some (sp0, (spqrSalt?, pqRatchetMsg))) (.cons ckPair env))
    have hAdEval :
        (firstMsgADE (peIkAPk (pmsUEntry (Expr.var (h₁.wk p).succ.succ.succ)))
          (pkbIkB (pmsBundle (Expr.var (h₁.wk p).succ.succ.succ)))
          (pmsEphAPk (Expr.var (h₁.wk p).succ.succ.succ))
          (.snd (.snd (.var .zero)))).eval envSp =
        firstMsgAD pv.uEntry.ikAPk pv.bundle.ikB pv.ephAPk pqRatchetMsg := by
      rw [firstMsgADE_eval]; simp [envSp, peIkAPk, pkbIkB, pmsUEntry, pmsBundle, Expr.eval, Env.get_succ, Env.get_zero,
        hp, preparedM5SendToVal, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.principalEntryToVal,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.preKeyBundleToVal]
    have hFinEval : ∀ mk aeadCt,
        (finishAuthM5SendNoPE (.var (.succ (.succ (.succ (.succ (.succ (.succ (h₁.wk p))))))))
          (.fst (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))
          (.snd (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))
          (.fst (.snd (.var (.succ (.succ (.succ .zero))))))
          (.snd (.snd (.var (.succ (.succ (.succ .zero))))))
          dummyMsgKeysE (.var (.succ (.succ .zero))) (.var .zero) (litB authMaxMsgLen [])
          (.var (.succ (.succ (.succ (.succ (.succ (.succ (h₂.wk mst))))))))).eval
          (.cons aeadCt (.cons (msgKeysToVal mk) (.cons
              (firstMsgAD pv.uEntry.ikAPk pv.bundle.ikB pv.ephAPk pqRatchetMsg) envSp))) =
        Prod.map authRespToVal authM5StateToVal
          (finishAuthM5SendNoP pv.sid pv.uEntry pv.peerPrincipal? pv.isFreshPeer pv.isIdealSend pv.bundle pv.m0 pv.m1
            pv.ekASk pv.ekAPk pv.ss pv.kemCt pv.ephASk pv.ephAPk pv.spkHon pv.opkHon pv.pqspkHon pv.drKey pv.rk1 pv.ck1_0
            ckPair.1 ckPair.2 spqrSalt? pqRatchetMsg default (firstMsgAD pv.uEntry.ikAPk pv.bundle.ikB pv.ephAPk pqRatchetMsg)
            aeadCt [] pv.roCache' pv.rootRoCache' s.mst) := fun _ _ =>
      finishAuthM5SendNoPE_eval _ _ _ _ _ _ _ _ _ _ _ pv ckPair.1 ckPair.2 spqrSalt? pqRatchetMsg default
        (firstMsgAD pv.uEntry.ikAPk pv.bundle.ikB pv.ephAPk pqRatchetMsg) _ [] s.mst hp rfl rfl rfl rfl rfl rfl rfl rfl hm
    dsimp only [envSp] at hAdEval hFinEval
    simp only [caseOptV, letV, eval_letC, Comp.eval, Expr.eval, Env.get_succ, Env.get_zero,
      hAdEval, natEq_eval, hp, hmeta, preparedM5SendToVal, m5CpaMetaToVal]
    cases (pv.isFreshPeer && (s.sendCount == idx)) with
    | true => simp only [↓reduceIte, m5CpaPreResToVal, m5CpaPauseDataToVal, preparedM5SendToVal, map_pure]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hI : pv.isIdealSend
      all_goals
        simp only [Bool.false_eq_true, ↓reduceIte, samplePrim_msgKeys80_eval]
        try (conv_lhs => arg 1; simp only [queryPrim_eval, Expr.eval, Env.get_succ, Env.get_zero, evalPrimQ, evalPrimOp])
        simp only [map_bind, bind_map_left]
        refine bind_congr fun mk => ?_
        simp only [queryPrim_eval, Expr.eval, Env.get_succ, Env.get_zero, hp, preparedM5SendToVal]
        simp only [evalPrimQ, evalPrimOp, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.valToMsgKeys_msgKeysToVal]
        refine bind_congr fun aeadCt => ?_
        rw [hFinEval mk aeadCt]
        simp only [m5CpaPreResToVal, m5CpaMetaToVal, m5CpaResToVal, map_pure, Prod.map, hI]
        rw [m5CpaEraseEventsE_eval _ _ _ rfl]

theorem m5CpaFinishPreSendKC_eval_ne {S : Setup} {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy) (metaV : Var Γ₃ m5CpaMetaTy)
    [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] [h₃ : Ext Γ₃ Δ]
    (env : Env Δ) (idx : ℕ) (secb : Bool) (pv : PreparedAuthM5Send S) (s : AuthM5CpaState S)
    (hp : Env.get env (h₁.wk p) = preparedM5SendToVal pv)
    (hm : Env.get env (h₂.wk mst) = authM5StateToVal s.mst)
    (hmeta : Env.get env (h₃.wk metaV) = m5CpaMetaToVal idx secb s)
    (hNe : s.sendCount ≠ idx) :
    (m5CpaFinishPreSendKC p mst metaV (Δ := Δ)).eval env =
      m5CpaPreResToVal idx secb <$> (Sum.inl <$> finishPreparedSendCpaNormalPrim pv s) := by
  rw [m5CpaFinishPreSendKC_eval_eq p mst metaV env idx secb pv s hp hm hmeta]
  unfold finishPreparedSendCpaNormalPrim
  rw [beq_false_of_ne hNe]
  refine congrArg (m5CpaPreResToVal idx secb <$> ·) ?_
  simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, map_bind]
  refine bind_congr fun _ => bind_congr fun sp? => ?_
  cases sp? with
  | none => rfl
  | some sp => rcases sp with ⟨_, _, _⟩; simp only [map_bind, map_pure]

set_option hygiene false in
local macro "cpa_send_post_tac" opk:term "," sid:term : tactic => `(tactic| (
  unfold m5CpaSendPostClosedKC m5CpaSendPostKC cpaNormalStepPrim
  simp only [Bool.false_eq_true, ↓reduceIte, letV, bindV, caseOptV, eval_letC, Comp.eval, Expr.eval,
    Env.get_zero, Env.get_succ, isSomeE_eval, pkbOpkB?, v, Ext.step_wk, Ext.refl_wk,
    preKeyBundleToVal, _root_.SignalPqxdh.LegacyCosted.bundleV]
  cases hOpk : bu.opkB? with
  | none | some _ =>
    first
    | (simp [Option.isSome, Option.isNone, aNone, authRespToVal,
        _root_.SignalPqxdh.LegacyCosted.authRenc, m5CpaResToVal, m5CpaMetaToVal, Expr.eval]; done)
    | (simp only [Option.isSome, Option.isNone, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
       rw [prepareAuthM5SendKC_eval false S K_on K_ro $opk _ _ _ _ s.mst (decide (s.sendCount < idx))
         u i.val $sid bu m0 m1
         (by simp only [natLt_expr_eval, Expr.eval, Env.get_succ, Env.get_zero, m5CpaMetaToVal]; rfl)
         rfl (by simp [preKeyBundleToVal, _root_.SignalPqxdh.LegacyCosted.bundleV, hOpk]) rfl hLists]
       simp only [map_bind, bind_map_left]
       refine bind_congr fun p? => ?_
       cases p? with
       | none => simp [aNone, authRespToVal, _root_.SignalPqxdh.LegacyCosted.authRenc, m5CpaResToVal, m5CpaMetaToVal, Expr.eval]
       | some pv => exact m5CpaFinishNormalSendKC_eval _ _ _ _ idx secb pv s rfl rfl rfl)))

theorem m5CpaSendPostClosedKC_eval_opk (S : Setup) (K_on K_ro : ℕ) (idx : ℕ) (secb : Bool)
    (u : Fin S.N_id) (i : Fin S.N_send_opk) (bu : PreKeyBundleInput) (m0 m1 : Bytes)
    (s : AuthM5CpaState S) (hLists : AuthM5ListsBounded K_on K_ro K_ro s.mst) :
    (m5CpaSendPostClosedKC S K_on K_ro true).eval
      (.cons ((authM5StateToVal s.mst, m5CpaMetaToVal idx secb s),
        (u.val, (i.val, (preKeyBundleToVal bu, (m0, m1))))) .nil) =
      m5CpaResToVal idx secb <$> cpaNormalStepPrim S idx (.sendOPK u i bu m0 m1) s := by
  cpa_send_post_tac true, (.sendOPK u i)

theorem m5CpaSendPostClosedKC_eval_noOpk (S : Setup) (K_on K_ro : ℕ) (idx : ℕ) (secb : Bool)
    (u : Fin S.N_id) (i : Fin S.N_send_no_opk) (bu : PreKeyBundleInput) (m0 m1 : Bytes)
    (s : AuthM5CpaState S) (hLists : AuthM5ListsBounded K_on K_ro K_ro s.mst) :
    (m5CpaSendPostClosedKC S K_on K_ro false).eval
      (.cons ((authM5StateToVal s.mst, m5CpaMetaToVal idx secb s),
        (u.val, (i.val, (preKeyBundleToVal bu, (m0, m1))))) .nil) =
      m5CpaResToVal idx secb <$> cpaNormalStepPrim S idx (.sendNoOPK u i bu m0 m1) s := by
  cpa_send_post_tac false, (.sendNoOPK u i)

set_option hygiene false in
local macro "cpa_send_pre_tac" opk:term "," sid:term : tactic => `(tactic| (
  unfold m5CpaSendPreClosedKC m5CpaSendPreKC cpaChooseStepPrim
  simp only [Bool.false_eq_true, ↓reduceIte, letV, bindV, caseOptV, eval_letC, Comp.eval, Expr.eval,
    Env.get_zero, Env.get_succ, isSomeE_eval, pkbOpkB?, v, Ext.step_wk, Ext.refl_wk,
    preKeyBundleToVal, _root_.SignalPqxdh.LegacyCosted.bundleV]
  by_cases hEq : s.sendCount = idx
  · have hBeq : (s.sendCount == idx) = true := beq_iff_eq.mpr hEq
    have hLt : decide (s.sendCount < idx) = false := by simp [hEq]
    simp only [hBeq, ↓reduceIte]
    cases hOpk : bu.opkB? with
    | none | some _ =>
      first
      | (simp [Option.isSome, Option.isNone, aNone, authRespToVal,
          _root_.SignalPqxdh.LegacyCosted.authRenc, m5CpaPreResToVal, m5CpaResToVal, m5CpaMetaToVal, Expr.eval]; done)
      | (simp only [Option.isSome, Option.isNone, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
         unfold tryPauseSendCpaPrim
         rw [prepareAuthM5SendKC_eval false S K_on K_ro $opk _ _ _ _ s.mst false u i.val $sid bu m0 m1
           (by simp only [natLt_expr_eval, Expr.eval, Env.get_succ, Env.get_zero, m5CpaMetaToVal]; exact hLt)
           rfl (by simp [preKeyBundleToVal, _root_.SignalPqxdh.LegacyCosted.bundleV, hOpk]) rfl hLists]
         simp only [map_bind, bind_map_left]
         refine bind_congr fun p? => ?_
         cases p? with
         | none => simp [aNone, authRespToVal, _root_.SignalPqxdh.LegacyCosted.authRenc, m5CpaPreResToVal, m5CpaResToVal, m5CpaMetaToVal, Expr.eval]
         | some pv => exact m5CpaFinishPreSendKC_eval_eq _ _ _ _ idx secb pv s rfl rfl rfl)
  · have hBeq : (s.sendCount == idx) = false := beq_false_of_ne hEq
    simp only [hBeq, Bool.false_eq_true, ↓reduceIte]
    unfold cpaNormalStepPrim
    cases hOpk : bu.opkB? with
    | none | some _ =>
      first
      | (simp [hOpk, Option.isSome, Option.isNone, aNone, authRespToVal,
          _root_.SignalPqxdh.LegacyCosted.authRenc, m5CpaPreResToVal, m5CpaResToVal, m5CpaMetaToVal, Expr.eval]; done)
      | (simp only [hOpk, Option.isSome, Option.isNone, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
         rw [prepareAuthM5SendKC_eval false S K_on K_ro $opk _ _ _ _ s.mst (decide
             (s.sendCount < idx)) u i.val $sid bu m0 m1
           (by simp only [natLt_expr_eval, Expr.eval, Env.get_succ, Env.get_zero, m5CpaMetaToVal]; rfl)
           rfl (by simp [preKeyBundleToVal, _root_.SignalPqxdh.LegacyCosted.bundleV, hOpk]) rfl hLists]
         rw [← comp_map]; simp only [map_bind, bind_map_left]
         refine bind_congr fun p? => ?_
         cases p? with
         | none => simp [aNone, authRespToVal, _root_.SignalPqxdh.LegacyCosted.authRenc, m5CpaPreResToVal, m5CpaResToVal, m5CpaMetaToVal, Expr.eval]
         | some pv => rw [comp_map]; exact m5CpaFinishPreSendKC_eval_ne _ _ _ _ idx secb pv s rfl rfl rfl hEq)))

theorem m5CpaSendPreClosedKC_eval_opk (S : Setup) (K_on K_ro : ℕ) (idx : ℕ) (secb : Bool)
    (u : Fin S.N_id) (i : Fin S.N_send_opk) (bu : PreKeyBundleInput) (m0 m1 : Bytes)
    (s : AuthM5CpaState S) (hLists : AuthM5ListsBounded K_on K_ro K_ro s.mst) :
    (m5CpaSendPreClosedKC S K_on K_ro true).eval
      (.cons ((authM5StateToVal s.mst, m5CpaMetaToVal idx secb s),
        (u.val, (i.val, (preKeyBundleToVal bu, (m0, m1))))) .nil) =
      m5CpaPreResToVal idx secb <$> cpaChooseStepPrim S idx (.sendOPK u i bu m0 m1) s := by
  cpa_send_pre_tac true, (.sendOPK u i)

theorem m5CpaSendPreClosedKC_eval_noOpk (S : Setup) (K_on K_ro : ℕ) (idx : ℕ) (secb : Bool)
    (u : Fin S.N_id) (i : Fin S.N_send_no_opk) (bu : PreKeyBundleInput) (m0 m1 : Bytes)
    (s : AuthM5CpaState S) (hLists : AuthM5ListsBounded K_on K_ro K_ro s.mst) :
    (m5CpaSendPreClosedKC S K_on K_ro false).eval
      (.cons ((authM5StateToVal s.mst, m5CpaMetaToVal idx secb s),
        (u.val, (i.val, (preKeyBundleToVal bu, (m0, m1))))) .nil) =
      m5CpaPreResToVal idx secb <$> cpaChooseStepPrim S idx (.sendNoOPK u i bu m0 m1) s := by
  cpa_send_pre_tac false, (.sendNoOPK u i)

theorem m5CpaInitLegC_eval (S : Setup) (qTot : ℕ) :
    (m5CpaInitLegC S qTot).eval (.cons () .nil) =
      (embedUnif (sampleIndexRange (min qTot S.N_send_tot)) >>= fun idx =>
       embedUnif ($ᵗ Bool) >>= fun secb =>
         pure ((), (authM5StateToVal (AuthM5State.empty S secb),
           m5CpaMetaToVal idx secb (AuthM5CpaState.empty S secb)))) := by
  unfold m5CpaInitLegC
  simp only [bindV, Comp.eval, samplePrim_index_eval, samplePrim_bool_eval]
  refine bind_congr fun idx => ?_
  refine bind_congr fun secb => ?_
  simp only [Expr.eval, Env.get_zero, Env.get_succ, v, Ext.step_wk, Ext.refl_wk,
    m5CpaMetaToVal, AuthM5CpaState.empty]
  rw [emptyAuthM5StateE_eval S (.var .zero) _ secb rfl]

theorem m5CpaChDoneLegC_eval :
    m5CpaChDoneLegC.eval (.cons () .nil) = pure ([], ([], [])) := rfl

theorem m5CpaResumeLegC_eval {S : Setup} (idx : ℕ) (secb : Bool)
    (s : AuthM5CpaState S) (pd : AuthM5CpaPauseData S) (ct? : Option Bytes) :
    m5CpaResumeLegC.eval
      (.cons ((authM5StateToVal s.mst, m5CpaMetaToVal idx secb s),
        (m5CpaPauseDataToVal pd, ct?)) .nil) =
      let aeadCt := ct?.getD []
      let p := pd.p
      let r :=
        finishAuthM5SendNoP p.sid p.uEntry p.peerPrincipal? p.isFreshPeer p.isIdealSend
          p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt p.ephASk p.ephAPk
          p.spkHon p.opkHon p.pqspkHon p.drKey p.rk1 p.ck1_0 pd.mkSeed pd.ck1_1
          pd.spqrSalt? pd.pqRatchetMsg default pd.ad aeadCt [] p.roCache' p.rootRoCache' s.mst
      pure (m5CpaResToVal idx secb (r.1, { mst := authM5EraseEvents r.2, sendCount := s.sendCount + 1 })) := by
  unfold m5CpaResumeLegC
  simp only [letV, eval_letC, Comp.eval, m5GetDBytesE_eval, Expr.eval, Env.get_zero, Env.get_succ,
    v, Ext.step_wk, Ext.refl_wk, m5CpaPauseDataToVal]
  let envRes : Env [B 8318, B authMaxWireLen, .opt (B 32), B 32, B 32, preparedM5SendTy,
      B authMaxWireLen, .opt (B authMaxWireLen), m5CpaPayloadTy, m5CpaMetaTy, authM5StateTy,
      .prod (.prod authM5StateTy m5CpaMetaTy) (.prod m5CpaPayloadTy (.opt (B authMaxWireLen)))] :=
    .cons pd.ad (.cons pd.pqRatchetMsg (.cons pd.spqrSalt? (.cons pd.ck1_1 (.cons pd.mkSeed
      (.cons (preparedM5SendToVal pd.p) (.cons (ct?.getD []) (.cons ct?
        (.cons (m5CpaPauseDataToVal pd) (.cons (m5CpaMetaToVal idx secb s)
          (.cons (authM5StateToVal s.mst)
            (.cons ((authM5StateToVal s.mst, m5CpaMetaToVal idx secb s),
              (m5CpaPauseDataToVal pd, ct?)) .nil)))))))))))
  have hFin :
      (finishAuthM5SendNoPE
        (.var (.succ (.succ (.succ (.succ (.succ .zero))))))
        (.var (.succ (.succ (.succ (.succ .zero)))))
        (.var (.succ (.succ (.succ .zero))))
        (.var (.succ (.succ .zero)))
        (.var (.succ .zero))
        dummyMsgKeysE
        (.var .zero)
        (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))
        (litB authMaxMsgLen [])
        (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))).eval
        envRes =
      Prod.map authRespToVal authM5StateToVal
        (finishAuthM5SendNoP pd.p.sid pd.p.uEntry pd.p.peerPrincipal?
          pd.p.isFreshPeer pd.p.isIdealSend pd.p.bundle pd.p.m0 pd.p.m1 pd.p.ekASk pd.p.ekAPk
          pd.p.ss pd.p.kemCt pd.p.ephASk pd.p.ephAPk pd.p.spkHon pd.p.opkHon pd.p.pqspkHon
          pd.p.drKey pd.p.rk1 pd.p.ck1_0 pd.mkSeed pd.ck1_1 pd.spqrSalt? pd.pqRatchetMsg default
          pd.ad (ct?.getD []) [] pd.p.roCache' pd.p.rootRoCache' s.mst) :=
    finishAuthM5SendNoPE_eval _ _ _ _ _ _ _ _ _ _ _
      pd.p pd.mkSeed pd.ck1_1 pd.spqrSalt? pd.pqRatchetMsg default pd.ad (ct?.getD []) [] s.mst
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  dsimp only [envRes, m5CpaPauseDataToVal] at hFin
  rw [hFin]
  simp only [m5CpaMetaToVal, m5CpaResToVal, Prod.map]
  rw [m5CpaEraseEventsE_eval (.snd (.var .zero)) _ _ rfl]

/-! ## Section 3: Freshness, List-Length, and Cache-Step Preservation -/

theorem authM5EraseEvents_bounded {S : Setup} {nOn nRo nRoot : ℕ}
    {mst : AuthM5State S} (hB : AuthM5ListsBounded nOn nRo nRoot mst) :
    AuthM5ListsBounded nOn nRo nRoot (authM5EraseEvents mst) := by
  exact { hB with
    sentOPKEvents_le := by simp [authM5EraseEvents]
    sentNoOPKEvents_le := by simp [authM5EraseEvents] }

/-- Key freshness invariant for zero-sync `resume`: any prepared send with `p.isFreshPeer = true`
    necessarily has `p.isIdealSend = true`, so both RO caches are returned unchanged. -/
theorem prepareAuthM5SendPrim_fresh_roCaches_eq {S : Setup} (checkAuth idealFreshAead : Bool)
    (sid : SessionId S) (u : Fin S.N_id) (bu : PreKeyBundleInput) (m0 m1 : Bytes)
    (mst : AuthM5State S) {p : PreparedAuthM5Send S}
    (hp : some p ∈ support (prepareAuthM5SendPrim checkAuth idealFreshAead S sid u bu m0 m1 mst))
    (hFresh : p.isFreshPeer = true) :
    p.roCache' = mst.hyb.base.roCache ∧ p.rootRoCache' = mst.hyb.base.rootRoCache := by
  unfold prepareAuthM5SendPrim at hp; dsimp only at hp
  iterate 3 (split at hp; · (rw [support_pure, Set.mem_singleton_iff] at hp; cases hp))
  cases hP : mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
  | none => simp [hP] at hp
  | some _ =>
    rw [hP] at hp; dsimp only at hp
    rw [mem_support_bind_iff] at hp; rcases hp with ⟨peer?, _, hp⟩
    cases peer? <;> dsimp only at hp
    all_goals
      split at hp; · (rw [support_pure, Set.mem_singleton_iff] at hp; cases hp)
      rw [mem_support_bind_iff] at hp; rcases hp with ⟨_, _, hp⟩
      split at hp; · (rw [support_pure, Set.mem_singleton_iff] at hp; cases hp)
      simp only [mem_support_bind_iff] at hp; rcases hp with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hp⟩
      split at hp; · (rw [support_pure, Set.mem_singleton_iff] at hp; cases hp)
      rw [mem_support_bind_iff] at hp; rcases hp with ⟨enc?, _, hp⟩
      cases enc? with
      | none => rw [support_pure, Set.mem_singleton_iff] at hp; cases hp
      | some _ =>
        simp only [mem_support_bind_iff] at hp
        rcases hp with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hdrPair, _, _, _, _, _, hrkPair, hp⟩
        rw [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hp; subst hp
        dsimp only at hFresh ⊢
        simp only [hFresh, Bool.true_or, ↓reduceIte, sampleSendDrKeyPrim, sampleSendRkPrim,
          mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hdrPair hrkPair
        rcases hdrPair with ⟨_, _, hDrEq⟩; rcases hrkPair with ⟨_, _, _, _, hRkEq⟩
        exact ⟨congrArg Prod.snd hDrEq, congrArg Prod.snd hRkEq⟩

theorem evalAuthM5RecvScheduleForcedNonePrim_bounded {S : Setup} {nOn : ℕ}
    (mst : AuthM5State S) (p : PreparedAuthM5Recv S)
    (hIrc : mst.idealRootCache.length ≤ nOn) (hMkc : mst.mkSaltCache.length ≤ nOn)
    {r : AuthM5RecvScheduleRes S}
    (hr : r ∈ support (evalAuthM5RecvScheduleForcedNonePrim mst p)) :
    CacheStepAtMostOne mst.hyb.base.roCache r.2.1 ∧
    CacheStepAtMostOne mst.hyb.base.rootRoCache r.2.2.1 ∧
    r.2.2.2.1.length ≤ nOn + 1 ∧ r.2.2.2.2.length ≤ nOn + 1 := by
  have hTail : ∀ drKey rk1 mkSeed ck1_1 ad pqMsg aeadCt rc' rrc' irc' mkc'
      {res : AuthM5RecvScheduleRes S},
      res ∈ support (finishRecvScheduleG3_7TailPrim drKey rk1 mkSeed ck1_1 ad pqMsg aeadCt
        rc' rrc' irc' mkc') →
      res.2 = (rc', rrc', irc', mkc') := by
    intro drKey rk1 mkSeed ck1_1 ad pqMsg aeadCt rc' rrc' irc' mkc' res hres
    unfold finishRecvScheduleG3_7TailPrim at hres
    rw [mem_support_bind_iff] at hres; rcases hres with ⟨sp?, _, hres⟩
    cases sp? with
    | none => rw [support_pure, Set.mem_singleton_iff] at hres; subst hres; rfl
    | some sp =>
      simp only [mem_support_bind_iff] at hres; rcases hres with ⟨_, _, pt?, _, hres⟩
      cases pt? <;> (rw [support_pure, Set.mem_singleton_iff] at hres; subst hres; rfl)
  unfold evalAuthM5RecvScheduleForcedNonePrim at hr; dsimp only at hr
  cases hM : p.matchedSess? with
  | some s =>
    rw [hM] at hr; dsimp only at hr
    split_ifs at hr
    · rw [mem_support_bind_iff] at hr; rcases hr with ⟨sp?, _, hr⟩
      cases sp? with
      | none =>
        rw [support_pure, Set.mem_singleton_iff] at hr; subst hr
        exact ⟨Or.inl rfl, Or.inl rfl, Nat.le_succ_of_le hIrc, Nat.le_succ_of_le hMkc⟩
      | some sp =>
        dsimp only at hr
        split_ifs at hr <;>
          (rw [support_pure, Set.mem_singleton_iff] at hr; subst hr;
           exact ⟨Or.inl rfl, Or.inl rfl, Nat.le_succ_of_le hIrc, Nat.le_succ_of_le hMkc⟩)
    · rw [mem_support_bind_iff] at hr; rcases hr with ⟨rIrc, hrIrc, hr⟩
      rw [support_pure, Set.mem_singleton_iff] at hr; subst hr
      exact ⟨Or.inl rfl, Or.inl rfl,
        evalIdealRootCache_length_le _ _ _ hIrc (mem_support_simulateQ _ _ hrIrc),
        Nat.le_succ_of_le hMkc⟩
  | none =>
    rw [hM] at hr; dsimp only at hr
    simp only [mem_support_bind_iff] at hr
    rcases hr with ⟨rDr, hrDr, rRk, hrRk, hr⟩
    split_ifs at hr
    · rw [support_pure, Set.mem_singleton_iff] at hr; subst hr
      exact ⟨evalHkdfRoPure_cacheStep _ _ (mem_support_simulateQ _ _ hrDr),
        evalRootKdfRoPure_cacheStep _ _ _ (mem_support_simulateQ _ _ hrRk),
        Nat.le_succ_of_le hIrc, Nat.le_succ_of_le hMkc⟩
    · simp only [mem_support_bind_iff] at hr
      rcases hr with ⟨_, _, _, _, hres⟩
      have h2 := hTail _ _ _ _ _ _ _ _ _ _ _ hres
      rw [h2]
      exact ⟨evalHkdfRoPure_cacheStep _ _ (mem_support_simulateQ _ _ hrDr),
        evalRootKdfRoPure_cacheStep _ _ _ (mem_support_simulateQ _ _ hrRk),
        Nat.le_succ_of_le hIrc, Nat.le_succ_of_le hMkc⟩

theorem finishPreparedSendCpaNormalPrim_bounded {S : Setup} {nOn nRo nRoot : ℕ}
    (p : PreparedAuthM5Send S) (s : AuthM5CpaState S)
    (hB : AuthM5ListsBounded nOn nRo nRoot s.mst)
    (hRoS : CacheStepAtMostOne s.mst.hyb.base.roCache p.roCache')
    (hRtS : CacheStepAtMostOne s.mst.hyb.base.rootRoCache p.rootRoCache')
    {r : AuthResponse × AuthM5CpaState S}
    (hr : r ∈ support (finishPreparedSendCpaNormalPrim p s)) :
    AuthM5ListsBounded (nOn + 1) (nRo + 1) (nRoot + 1) r.2.mst ∧
    CacheStepAtMostOne s.mst.hyb.base.roCache r.2.mst.hyb.base.roCache ∧
    CacheStepAtMostOne s.mst.hyb.base.rootRoCache r.2.mst.hyb.base.rootRoCache := by
  have hRo' : p.roCache'.length ≤ nRo + 1 :=
    Nat.le_trans hRoS.length_le (Nat.add_le_add_right hB.roCache_le 1)
  have hRt' : p.rootRoCache'.length ≤ nRoot + 1 :=
    Nat.le_trans hRtS.length_le (Nat.add_le_add_right hB.rootRoCache_le 1)
  unfold finishPreparedSendCpaNormalPrim at hr
  simp only [mem_support_bind_iff] at hr
  rcases hr with ⟨ckP, _, sp?, _, hr⟩
  cases sp? with
  | none =>
    rw [support_pure, Set.mem_singleton_iff] at hr; subst hr
    exact ⟨(hB.withCaches hRo' hRt').mono (Nat.le_succ _) (le_refl _) (le_refl _), hRoS, hRtS⟩
  | some sp =>
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
    rcases hr with ⟨mk, _, aeadCt, _, rfl⟩
    refine ⟨authM5EraseEvents_bounded
      (finishAuthM5SendNoP_bounded _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hB hRo' hRt'),
      by unfold authM5EraseEvents finishAuthM5SendNoP; cases p.peerPrincipal?.isSome <;> exact hRoS,
      by unfold authM5EraseEvents finishAuthM5SendNoP; cases p.peerPrincipal?.isSome <;> exact hRtS⟩

theorem cpaNormalStepPrim_send_recv_bounded {S : Setup} (idx : ℕ) {nOn nRo nRoot : ℕ}
    (q : AuthQuery S) (s : AuthM5CpaState S)
    (hB : AuthM5ListsBounded nOn nRo nRoot s.mst)
    (hSR : (∃ u i bu m0 m1, q = .sendOPK u i bu m0 m1) ∨
           (∃ u i bu m0 m1, q = .sendNoOPK u i bu m0 m1) ∨
           (∃ k j o msg, q = .recvOPK k j o msg) ∨
           (∃ k j l msg, q = .recvNoOPK k j l msg))
    {r : AuthResponse × AuthM5CpaState S}
    (hr : r ∈ support (cpaNormalStepPrim S idx q s)) :
    AuthM5ListsBounded (nOn + 1) (nRo + 1) (nRoot + 1) r.2.mst ∧
    CacheStepAtMostOne s.mst.hyb.base.roCache r.2.mst.hyb.base.roCache ∧
    CacheStepAtMostOne s.mst.hyb.base.rootRoCache r.2.mst.hyb.base.rootRoCache := by
  have hNoop : AuthM5ListsBounded (nOn + 1) (nRo + 1) (nRoot + 1) s.mst ∧
      CacheStepAtMostOne s.mst.hyb.base.roCache s.mst.hyb.base.roCache ∧
      CacheStepAtMostOne s.mst.hyb.base.rootRoCache s.mst.hyb.base.rootRoCache :=
    ⟨hB.mono (Nat.le_succ _) (Nat.le_succ _) (Nat.le_succ _), Or.inl rfl, Or.inl rfl⟩
  have hRecvBody : ∀ (prep : PreparedAuthM5Recv S),
      prep.hstDec.base = s.mst.hyb.base → prep.tag.hstDec = prep.hstDec →
      prep.hstDec.recvKemRecs.length = s.mst.hyb.recvKemRecs.length + 1 →
      prep.hstDec.initKemRecs = s.mst.hyb.initKemRecs →
      prep.hstDec.idealSessions = s.mst.hyb.idealSessions →
      (match prep.tag with
        | .opk _ _ _ _ _ _ ut _ _ => ut.length ≤ s.mst.hyb.base.seenKyberBaseKeys.length + 1
        | .noOpk _ _ _ _ _ ut _ _ => ut.length ≤ s.mst.hyb.base.seenKyberBaseKeys.length + 1) →
      r ∈ support (evalAuthM5RecvScheduleForcedNonePrim { s.mst with hyb := prep.hstDec } prep >>= fun schedRes =>
        prep.tag.finishPrim false schedRes >>= fun (resp, mst') =>
        pure (resp, { mst := authM5EraseEvents mst', sendCount := s.sendCount })) →
      AuthM5ListsBounded (nOn + 1) (nRo + 1) (nRoot + 1) r.2.mst ∧
      CacheStepAtMostOne s.mst.hyb.base.roCache r.2.mst.hyb.base.roCache ∧
      CacheStepAtMostOne s.mst.hyb.base.rootRoCache r.2.mst.hyb.base.rootRoCache := by
    intro prep hBase hTagHst hRecvR hInitR hIdeal hUt hr'
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr'
    rcases hr' with ⟨⟨res?, rc', rrc', irc', mkc'⟩, hsr, res, hres, rfl⟩
    obtain ⟨hRoS, hRtS, hIrc', hMkc'⟩ :=
      evalAuthM5RecvScheduleForcedNonePrim_bounded { s.mst with hyb := prep.hstDec } prep hB.irc_le hB.mkc_le hsr
    rw [hBase] at hRoS hRtS
    have hBase' : prep.tag.hstDec.base = s.mst.hyb.base := by rw [hTagHst, hBase]
    have hRecvR' : prep.tag.hstDec.recvKemRecs.length ≤ nOn + 1 := by rw [hTagHst, hRecvR]; exact Nat.succ_le_succ hB.recvKemRecs_le
    have hInitR' : prep.tag.hstDec.initKemRecs.length ≤ nOn + 1 := by rw [hTagHst, hInitR]; exact Nat.le_succ_of_le hB.initKemRecs_le
    have hIdeal' : prep.tag.hstDec.idealSessions.length ≤ nOn + 1 := by rw [hTagHst, hIdeal]; exact Nat.le_succ_of_le hB.idealSessions_le
    generalize prep.tag = tag at hBase' hRecvR' hInitR' hIdeal' hUt hres
    cases tag <;> (
      obtain ⟨hFinB, hFinRo, hFinRt⟩ := authM5RecvTag_finishPrim_bounded false s.mst _ res? rc' rrc' irc' mkc'
        hB hBase' hRecvR' hInitR' hIdeal' (hUt.trans
            (Nat.succ_le_succ hB.usedKyberTriples_le)) hRoS hRtS hIrc' hMkc' hres
      exact ⟨authM5EraseEvents_bounded hFinB, hFinRo, hFinRt⟩)
  rcases hSR with ⟨u, i, bu, m0, m1, rfl⟩ | ⟨u, i, bu, m0, m1, rfl⟩ | ⟨k, j, o, msg, rfl⟩ | ⟨k, j, l, msg, rfl⟩
  · unfold cpaNormalStepPrim at hr; dsimp only at hr
    split_ifs at hr
    · rw [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hNoop
    · rw [mem_support_bind_iff] at hr; rcases hr with ⟨p?, hp?, hr⟩
      cases p? with
      | none => rw [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hNoop
      | some p => obtain ⟨hRoS, hRtS⟩ := prepareAuthM5SendPrim_cacheStep _ _ _ _ _ _ _ _ hp?; exact finishPreparedSendCpaNormalPrim_bounded p s hB hRoS hRtS hr
  · unfold cpaNormalStepPrim at hr; dsimp only at hr
    split_ifs at hr
    · rw [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hNoop
    · rw [mem_support_bind_iff] at hr; rcases hr with ⟨p?, hp?, hr⟩
      cases p? with
      | none => rw [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hNoop
      | some p => obtain ⟨hRoS, hRtS⟩ := prepareAuthM5SendPrim_cacheStep _ _ _ _ _ _ _ _ hp?; exact finishPreparedSendCpaNormalPrim_bounded p s hB hRoS hRtS hr
  · unfold cpaNormalStepPrim at hr; dsimp only at hr
    rw [mem_support_bind_iff] at hr; rcases hr with ⟨prep?, hprep?, hr⟩
    cases prep? with
    | none => rw [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hNoop
    | some prep =>
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := prepareAuthM5RecvOPKPrim_props false k j o msg s.mst hprep?
      exact hRecvBody prep h1 h2 h3 h4 h5 h6 hr
  · unfold cpaNormalStepPrim at hr; dsimp only at hr
    rw [mem_support_bind_iff] at hr; rcases hr with ⟨prep?, hprep?, hr⟩
    cases prep? with
    | none => rw [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hNoop
    | some prep =>
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := prepareAuthM5RecvNoOPKPrim_props false k j l msg s.mst hprep?
      exact hRecvBody prep h1 h2 h3 h4 h5 h6 hr

theorem tryPauseSendCpaPrim_bounded {S : Setup} (idx : ℕ) {nOn nRo nRoot : ℕ}
    (sid : SessionId S) (u : Fin S.N_id) (bu : PreKeyBundleInput) (m0 m1 : Bytes)
    (s : AuthM5CpaState S) (hB : AuthM5ListsBounded nOn nRo nRoot s.mst)
    {out : Sum (AuthResponse × AuthM5CpaState S) (Bytes × Bytes × Bytes × AuthM5CpaPauseData S)}
    (hout : out ∈ support (tryPauseSendCpaPrim S idx sid u bu m0 m1 s)) :
    (∀ resp s', out = .inl (resp, s') →
      AuthM5ListsBounded (nOn + 1) (nRo + 1) (nRoot + 1) s'.mst ∧
      CacheStepAtMostOne s.mst.hyb.base.roCache s'.mst.hyb.base.roCache ∧
      CacheStepAtMostOne s.mst.hyb.base.rootRoCache s'.mst.hyb.base.rootRoCache) ∧
    (∀ ad m0' m1' pd, out = .inr (ad, m0', m1', pd) →
      pd.p.roCache' = s.mst.hyb.base.roCache ∧
      pd.p.rootRoCache' = s.mst.hyb.base.rootRoCache) := by
  unfold tryPauseSendCpaPrim at hout
  rw [mem_support_bind_iff] at hout; rcases hout with ⟨p?, hp?, hout⟩
  cases p? with
  | none =>
    rw [support_pure, Set.mem_singleton_iff] at hout; subst hout
    refine ⟨fun _ _ h => ?_, fun _ _ _ _ h => nomatch h⟩
    cases h
    exact ⟨hB.mono (Nat.le_succ _) (Nat.le_succ _) (Nat.le_succ _), Or.inl rfl, Or.inl rfl⟩
  | some p =>
    obtain ⟨hRoS, hRtS⟩ := prepareAuthM5SendPrim_cacheStep _ _ _ _ _ _ _ _ hp?
    have hRo' : p.roCache'.length ≤ nRo + 1 :=
      Nat.le_trans hRoS.length_le (Nat.add_le_add_right hB.roCache_le 1)
    have hRt' : p.rootRoCache'.length ≤ nRoot + 1 :=
      Nat.le_trans hRtS.length_le (Nat.add_le_add_right hB.rootRoCache_le 1)
    simp only [mem_support_bind_iff] at hout
    rcases hout with ⟨ckP, _, sp?, _, hout⟩
    cases sp? with
    | none =>
      rw [support_pure, Set.mem_singleton_iff] at hout; subst hout
      refine ⟨fun _ _ h => ?_, fun _ _ _ _ h => nomatch h⟩
      cases h
      exact ⟨(hB.withCaches hRo' hRt').mono (Nat.le_succ _) (le_refl _) (le_refl _), hRoS, hRtS⟩
    | some sp =>
      dsimp only at hout
      by_cases hPause : (p.isFreshPeer && (s.sendCount == idx)) = true
      · simp only [hPause, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hout; subst hout
        refine ⟨(fun _ _ h => nomatch h), fun _ _ _ _ h => ?_⟩
        cases h
        have hFresh : p.isFreshPeer = true := (Bool.and_eq_true _ _ |>.mp hPause).1
        exact prepareAuthM5SendPrim_fresh_roCaches_eq _ _ _ _ _ _ _ _ hp? hFresh
      · have hPauseF : (p.isFreshPeer && (s.sendCount == idx)) = false :=
          Bool.eq_false_iff.mpr hPause
        simp only [hPauseF, Bool.false_eq_true, ↓reduceIte, mem_support_bind_iff,
          support_pure, Set.mem_singleton_iff] at hout
        rcases hout with ⟨mk, _, aeadCt, _, rfl⟩
        refine ⟨fun _ _ h => ?_, fun _ _ _ _ h => nomatch h⟩
        cases h
        refine ⟨authM5EraseEvents_bounded
          (finishAuthM5SendNoP_bounded _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hB hRo' hRt'),
          by unfold authM5EraseEvents finishAuthM5SendNoP; cases p.peerPrincipal?.isSome <;> exact hRoS,
          by unfold authM5EraseEvents finishAuthM5SendNoP; cases p.peerPrincipal?.isSome <;> exact hRtS⟩

theorem cpaChooseStepPrim_send_bounded {S : Setup} (idx : ℕ) {nOn nRo nRoot : ℕ}
    (q : AuthQuery S) (s : AuthM5CpaState S)
    (hB : AuthM5ListsBounded nOn nRo nRoot s.mst)
    (hSend : (∃ u i bu m0 m1, q = .sendOPK u i bu m0 m1) ∨
             (∃ u i bu m0 m1, q = .sendNoOPK u i bu m0 m1))
    {out : Sum (AuthResponse × AuthM5CpaState S) (Bytes × Bytes × Bytes × AuthM5CpaPauseData S)}
    (hout : out ∈ support (cpaChooseStepPrim S idx q s)) :
    (∀ resp s', out = .inl (resp, s') →
      AuthM5ListsBounded (nOn + 1) (nRo + 1) (nRoot + 1) s'.mst ∧
      CacheStepAtMostOne s.mst.hyb.base.roCache s'.mst.hyb.base.roCache ∧
      CacheStepAtMostOne s.mst.hyb.base.rootRoCache s'.mst.hyb.base.rootRoCache) ∧
    (∀ ad m0' m1' pd, out = .inr (ad, m0', m1', pd) →
      pd.p.roCache' = s.mst.hyb.base.roCache ∧
      pd.p.rootRoCache' = s.mst.hyb.base.rootRoCache) := by
  rcases hSend with ⟨u, i, bu, m0, m1, rfl⟩ | ⟨u, i, bu, m0, m1, rfl⟩
  all_goals
    unfold cpaChooseStepPrim at hout; dsimp only at hout
    split_ifs at hout
    · rw [support_pure, Set.mem_singleton_iff] at hout; subst hout
      exact ⟨fun _ _ h => by cases h; exact ⟨hB.mono (Nat.le_succ _) (Nat.le_succ _) (Nat.le_succ _), Or.inl rfl, Or.inl rfl⟩,
        fun _ _ _ _ h => nomatch h⟩
    · exact tryPauseSendCpaPrim_bounded idx _ u bu m0 m1 s hB hout
    · rw [map_eq_bind_pure_comp, mem_support_bind_iff] at hout
      rcases hout with ⟨r, hr, hout⟩; rw [Function.comp_apply, support_pure, Set.mem_singleton_iff] at hout; subst hout
      exact ⟨fun _ _ h => by cases h; exact cpaNormalStepPrim_send_recv_bounded idx _ s hB (by simp) hr,
        fun _ _ _ _ h => nomatch h⟩

theorem cpaResume_bounded {S : Setup} {nOn nRo nRoot : ℕ}
    (s : AuthM5CpaState S) (pd : AuthM5CpaPauseData S) (aeadCt : Bytes)
    (hB : AuthM5ListsBounded nOn nRo nRoot s.mst)
    (hRoEq : pd.p.roCache' = s.mst.hyb.base.roCache)
    (hRtEq : pd.p.rootRoCache' = s.mst.hyb.base.rootRoCache) :
    let p := pd.p
    let mst' := authM5EraseEvents
      (finishAuthM5SendNoP p.sid p.uEntry p.peerPrincipal? p.isFreshPeer p.isIdealSend
        p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt p.ephASk p.ephAPk
        p.spkHon p.opkHon p.pqspkHon p.drKey p.rk1 p.ck1_0 pd.mkSeed pd.ck1_1
        pd.spqrSalt? pd.pqRatchetMsg default pd.ad aeadCt [] p.roCache' p.rootRoCache' s.mst).2
    AuthM5ListsBounded (nOn + 1) nRo nRoot mst' ∧
    mst'.hyb.base.roCache = s.mst.hyb.base.roCache ∧
    mst'.hyb.base.rootRoCache = s.mst.hyb.base.rootRoCache := by
  dsimp only
  have hFin := finishAuthM5SendNoP_bounded pd.p.sid pd.p.uEntry pd.p.peerPrincipal?
    pd.p.isFreshPeer pd.p.isIdealSend pd.p.bundle pd.p.m0 pd.p.m1 pd.p.ekASk pd.p.ekAPk
    pd.p.ss pd.p.kemCt pd.p.ephASk pd.p.ephAPk pd.p.spkHon pd.p.opkHon pd.p.pqspkHon
    pd.p.drKey pd.p.rk1 pd.p.ck1_0 pd.mkSeed pd.ck1_1 pd.spqrSalt? pd.pqRatchetMsg
    default pd.ad aeadCt [] pd.p.roCache' pd.p.rootRoCache' s.mst hB
    (by rw [hRoEq]; exact Nat.le_succ_of_le hB.roCache_le)
    (by rw [hRtEq]; exact Nat.le_succ_of_le hB.rootRoCache_le)
  have hRoOut : (authM5EraseEvents
      (finishAuthM5SendNoP pd.p.sid pd.p.uEntry pd.p.peerPrincipal? pd.p.isFreshPeer pd.p.isIdealSend
        pd.p.bundle pd.p.m0 pd.p.m1 pd.p.ekASk pd.p.ekAPk pd.p.ss pd.p.kemCt pd.p.ephASk pd.p.ephAPk
        pd.p.spkHon pd.p.opkHon pd.p.pqspkHon pd.p.drKey pd.p.rk1 pd.p.ck1_0 pd.mkSeed pd.ck1_1
        pd.spqrSalt? pd.pqRatchetMsg default pd.ad aeadCt [] pd.p.roCache' pd.p.rootRoCache' s.mst).2).hyb.base.roCache =
      s.mst.hyb.base.roCache := by
    unfold authM5EraseEvents finishAuthM5SendNoP
    cases pd.p.peerPrincipal?.isSome <;> exact hRoEq
  have hRtOut : (authM5EraseEvents
      (finishAuthM5SendNoP pd.p.sid pd.p.uEntry pd.p.peerPrincipal? pd.p.isFreshPeer pd.p.isIdealSend
        pd.p.bundle pd.p.m0 pd.p.m1 pd.p.ekASk pd.p.ekAPk pd.p.ss pd.p.kemCt pd.p.ephASk pd.p.ephAPk
        pd.p.spkHon pd.p.opkHon pd.p.pqspkHon pd.p.drKey pd.p.rk1 pd.p.ck1_0 pd.mkSeed pd.ck1_1
        pd.spqrSalt? pd.pqRatchetMsg default pd.ad aeadCt [] pd.p.roCache' pd.p.rootRoCache' s.mst).2).hyb.base.rootRoCache =
      s.mst.hyb.base.rootRoCache := by
    unfold authM5EraseEvents finishAuthM5SendNoP
    cases pd.p.peerPrincipal?.isSome <;> exact hRtEq
  have hEr := authM5EraseEvents_bounded hFin
  refine ⟨⟨hEr.principals_le, hEr.spkBundles_le, hEr.opkEntries_le, hEr.sessions_le,
      hEr.usedSendSessions_le, hEr.usedRecvOPK_le, hEr.usedRecvNoOPK_le, hEr.usedKyberTriples_le,
      hEr.advKeys_le, hEr.initKemRecs_le, hEr.recvKemRecs_le, hEr.sentOPKEvents_le,
      hEr.sentNoOPKEvents_le, hEr.idealSessions_le, hEr.irc_le, hEr.mkc_le,
      by rw [hRoOut]; exact hB.roCache_le, by rw [hRtOut]; exact hB.rootRoCache_le⟩,
    hRoOut, hRtOut⟩

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaSimBase
