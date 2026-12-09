/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlot -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseSim -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5SlotPrf -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfSharedEval
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfMkEval

/-!
# Base Simulation & Invariant Lemmas for `AuthM5KSlot` (`ckRecv` & `mkRecv`)

Defines the slot-tracking shadow invariant `AuthM5SlotInv` and proves evaluation equivalence and
invariant preservation for all `pqxdhOps` blocks (`m5SlotSendKC`, `evalSlotRecvSchedPreKC`,
`evalSlotTargetForgedPrimKC`, `evalSlotTargetForgedChalKC`, `m5SlotRecvPrimKC`, `m5SlotRecvChalKC`)
against `prfCkRecvStepPrim` and `prfMkRecvStepChal`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotSimBase

open OracleSpec OracleComp
open _root_.SignalPqxdh (Setup QueryBudget Bytes AuthQuery AuthResponse SessionId
  PreKeyBundleInput PreKeyMsg DRKey MessageKeys PrimBaseSpec prfMsgKeysSpec
  sampleBytes32 authMaxMsgLen authMaxWireLen)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface pqChalIface msgKeyPrfOracle B)
open _root_.SignalPqxdh.Security (AuthHybridState IdealAuthSession primQ embedUnif sameSaltKey)
open _root_.SignalPqxdh.Security.AuthSubHops1to3 (evalHkdfRoPure evalRootKdfRoPure)
open _root_.SignalPqxdh.Security.FgGapDh (embedPrim)
open _root_.Proofs.SignalPqxdh.Security (
  AuthM5State PreparedAuthM5Send PreparedAuthM5Recv AuthM5RecvTag AuthM5RecvScheduleRes
  BKey AuthM5SlotState isTargetB2RootKey evalIdealRootCache mkChalQ
  stepAuthM5OtherPrim prepareAuthM5SendPrim sampleSendRkPrim finishAuthM5SendNoP
  finishUnifSendPrim prepareAuthM5RecvOPKPrim prepareAuthM5RecvNoOPKPrim
  evalSlotTargetForgedPrim evalAuthM5SlotHaltRecvSchedulePrim prfCkRecvStepPrim
  evalSlotTargetForgedChal evalAuthM5SlotHaltRecvScheduleChal prfMkRecvStepChal)
open _root_.ReductionDsl (Ty Var Expr Comp Env)
open _root_.Computational.Proofs.ReductionDsl.StepSim (bumpPred bumpPred_apply mem_support_simulateQ)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (embedTy embedVal projVal)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (
  AuthKindFuels emptyRoBothAvlE)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase (
  authSimPred authSimBounds AuthCounterInv CacheStepAtMostOne)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (
  PT Ext v boolOr bindV letV caseOptV eLet eCaseOpt eAny litB bytesBeq natEq isSomeE
  sameSaltKeyE samplePrim queryPrim queryDeriveMk liftPrimComp
  drKeyTy drKeyToVal msgKeysToVal authRespTy authRespToVal preKeyBundleToVal preKeyMsgToVal
  sessionIdToVal idealAuthSessionToVal authHybridStateToVal authStateToVal
  sendQTy recvQTy pkbOpkB? pkmPqRatchetMsg pkmAeadCt
  iasSid iasSpqrSalt? iasDrKey iasRk1 iasCk1_1 asRoCache asRootRoCache ahsBase aNone
  hkdfRoC rootRoC eval_letC Ext.step_wk Ext.refl_wk Env.get_succ Env.get_zero
  queryPrim_eval evalPrimQ evalPrimOp valToMsgKeys_msgKeysToVal eval_liftPrimComp
  boolOr_eval natEq_eval bytesBeq_eval isSomeE_eval sameSaltKeyE_eval widenB_eval
  samplePrim_bytes32_eval hkdfRoC_eval rootRoC_eval
  toDslMk toDslMk_pure toDslMk_bind toDslMk_map queryDeriveMk_eval')
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (
  authM5StateTy authM5StateToVal bKeyTy bKeyToVal bKeyEq isTargetB2RootKeyE
  emptyAuthM5StateE iasAd iasAeadCt iasMsgPlain iasMsgPlainWire
  pmsIsIdeal pmsDrKey preparedM5SendTy preparedM5SendToVal preparedM5RecvTy preparedM5RecvToVal
  m5RecvSchedResTy m5RecvSchedResToVal m5RecvTagToVal idealRootCacheToVal m5MkSaltCacheToVal
  pmrSecrets pmrDhR pmrAd pmrMsg pmrIsUncorr pmrMatched? pmrSameEph pmrHstDec pmrTag
  m5Irc m5Mkc prepareAuthM5SendKC finishUnifSendKC prepareAuthM5RecvKC finishAuthM5RecvKC
  evalIdealRootCacheKC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseSim (
  AuthM5ListsBounded AuthM5ShadowInv bKeyEq_eval isTargetB2RootKeyE_eval
  prepareAuthM5SendKC_eval finishUnifSendKC_eval
  prepareAuthM5RecvKC_eval_opk prepareAuthM5RecvKC_eval_noOpk finishAuthM5RecvKC_eval
  evalIdealRootCacheKC_eval evalHkdfRoPure_cacheStep evalRootKdfRoPure_cacheStep
  prepareAuthM5SendPrim_cacheStep finishUnifSendPrim_bounded
  prepareAuthM5RecvOPKPrim_props prepareAuthM5RecvNoOPKPrim_props
  evalIdealRootCache_length_le authM5RecvTag_finishPrim_bounded)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlot (
  m5SlotMetaTy m5SlotResLegTy m5SlotRecvPreTy m5SlotShadowStTy m5SlotMetaToVal
  smHalted smForged smTargetKey? smNonB2 smCSlot smMkSeed smBornKeys smBornCount smUpd
  emptyM5SlotMetaE optBKeyEqSomeE m5SlotSendKC evalSlotRecvSchedPreKC
  evalSlotTargetForgedPrimKC evalSlotTargetForgedChalKC m5SlotRecvPrimKC m5SlotRecvChalKC)

/-! ## Section 1: Slot Value Encoders & Shadow-State Invariant -/

/-- Encodes `(resp, sSt')` into `m5SlotResLegTy.denote`. -/
@[expose, simp] def slotResToVal {S : Setup} (cSlot : ℕ) (mkSeedChal : Bytes)
    (p : AuthResponse × AuthM5SlotState S) : m5SlotResLegTy.denote :=
  ((authRespToVal p.1, authM5StateToVal p.2.mst), m5SlotMetaToVal cSlot mkSeedChal p.2)

/-- Full step-coupling invariant for `prfCkRecv1KeyKindProg` (`isCk = true`) and
    `prfMkRecv1KeyKindProg` (`isCk = false`). -/
structure AuthM5SlotInv (isCk : Bool) {S : Setup} (b : QueryBudget) (cSlot : ℕ)
    (mkSeedChal : Bytes) (c : Fin 4 → ℕ)
    (sA : m5SlotShadowStTy.denote) (sSt : AuthM5SlotState S) : Prop where
  counter_inv    : AuthCounterInv b c
  shadow         : AuthM5ShadowInv (AuthKindFuels.ofBudget S b).K_cap
                     (c 0) (c 0 + c 1) (c 0 + c 2) sSt.mst sA.1
  nonB2_le       : sSt.nonB2RootKeys.length ≤ c 0 + c 2
  born_le        : sSt.bornKeys.length ≤ c 0
  rootRo_tracked : ∀ e ∈ sSt.mst.hyb.base.rootRoCache,
                     e.1.1 ∈ sSt.nonB2RootKeys ∨ (Sum.inr e.1 : BKey S) ∈ sSt.bornKeys
  mkCache_nil    : sSt.targetMkCache = []
  targetSeed_ok  : if isCk then (sSt.targetKey?.isSome = true → sSt.targetMkSeed? = some mkSeedChal)
                   else sSt.targetMkSeed? = none
  meta_eq        : sA.2 = embedVal m5SlotMetaTy (m5SlotMetaToVal cSlot mkSeedChal sSt)

theorem AuthM5SlotInv.empty (isCk : Bool) (S : Setup) (b : QueryBudget)
    (cSlot : ℕ) (mkSeedChal : Bytes) (secb : Bool) :
    AuthM5SlotInv isCk b cSlot mkSeedChal 0
      ((embedVal authM5StateTy (authM5StateToVal (AuthM5State.empty S secb)),
        emptyRoBothAvlE.eval (.nil : Env [])),
       embedVal m5SlotMetaTy (m5SlotMetaToVal cSlot mkSeedChal (AuthM5SlotState.empty S secb)))
      (AuthM5SlotState.empty S secb) where
  counter_inv    := AuthCounterInv.zero b
  shadow         := AuthM5ShadowInv.empty S secb (AuthKindFuels.ofBudget S b).K_cap
  nonB2_le       := Nat.zero_le _
  born_le        := Nat.zero_le _
  rootRo_tracked := fun _ he => by simp [AuthM5SlotState.empty, AuthM5State.empty,
    AuthHybridState.empty, _root_.SignalPqxdh.AuthState.empty] at he
  mkCache_nil    := rfl
  targetSeed_ok  := by cases isCk <;> simp [AuthM5SlotState.empty]
  meta_eq        := rfl

private theorem bumpPred_mono {S : Setup} (c : Fin 4 → ℕ) (t : AuthQuery S) (j : Fin 4) :
    c j ≤ bumpPred (authSimPred S) c t j := by
  simp only [bumpPred_apply]; split_ifs <;> omega

theorem AuthM5SlotInv.noop_bump {isCk : Bool} {S : Setup} {b : QueryBudget}
    {cSlot : ℕ} {mkSeedChal : Bytes} {c : Fin 4 → ℕ}
    {sA : m5SlotShadowStTy.denote} {sSt : AuthM5SlotState S}
    (t : AuthQuery S) (hInv : AuthM5SlotInv isCk b cSlot mkSeedChal c sA sSt)
    (hroom : ∀ j : Fin 4, authSimPred S j t → c j + 1 ≤ authSimBounds b j) :
    AuthM5SlotInv isCk b cSlot mkSeedChal (bumpPred (authSimPred S) c t) sA sSt := by
  have h0 := bumpPred_mono c t 0
  have h1 := bumpPred_mono c t 1
  have h2 := bumpPred_mono c t 2
  exact {
    counter_inv    := hInv.counter_inv.bump t hroom
    shadow         := hInv.shadow.mono h0 (by omega) (by omega)
    nonB2_le       := Nat.le_trans hInv.nonB2_le (by omega)
    born_le        := Nat.le_trans hInv.born_le h0
    rootRo_tracked := hInv.rootRo_tracked
    mkCache_nil    := hInv.mkCache_nil
    targetSeed_ok  := hInv.targetSeed_ok
    meta_eq        := hInv.meta_eq
  }

/-! ## Section 2: `pqxdhOps` Expression & Pure Helper Eval Lemmas -/

theorem emptyM5SlotMetaE_eval {S : Setup} {Γ : List PT}
    (cSlotE : Expr pqxdhOps Γ .nat) (mkSeedE : Expr pqxdhOps Γ (B 32)) (env : Env Γ)
    (cSlot : ℕ) (mkSeed : Bytes) (secb : Bool)
    (hc : cSlotE.eval env = cSlot) (hm : mkSeedE.eval env = mkSeed) :
    (emptyM5SlotMetaE cSlotE mkSeedE).eval env =
      m5SlotMetaToVal cSlot mkSeed (AuthM5SlotState.empty S secb) := by
  simp [emptyM5SlotMetaE, m5SlotMetaToVal, AuthM5SlotState.empty, Expr.eval, hc, hm]

theorem optBKeyEqSomeE_eval {S : Setup} {Γ : List PT}
    (tk? : Expr pqxdhOps Γ (.opt bKeyTy)) (bk : Expr pqxdhOps Γ bKeyTy) (env : Env Γ)
    (target? : Option (BKey S)) (bkVal : BKey S)
    (htk : tk?.eval env = target?.map bKeyToVal) (hbk : bk.eval env = bKeyToVal bkVal) :
    (optBKeyEqSomeE tk? bk).eval env = (target? == some bkVal) := by
  simp only [optBKeyEqSomeE, eLet, eCaseOpt, Expr.eval, Env.get, v, Ext.wk, htk, hbk]
  cases target? with
  | none => rfl
  | some tk =>
    simp only [Option.map_some]
    rw [bKeyEq_eval (S := S) (.var .zero) (.snd (.var (.succ .zero))) _ tk bkVal rfl rfl]
    rfl

theorem iasMsgPlainWire_eval {S : Setup} {Γ : List PT}
    (s : Expr pqxdhOps Γ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealAuthSessionTy)
    (env : Env Γ) (sv : IdealAuthSession S)
    (hs : s.eval env = idealAuthSessionToVal sv) :
    (iasMsgPlainWire s).eval env = sv.msgPlain := by
  change (iasMsgPlain s).eval env = sv.msgPlain
  simp [iasMsgPlain, Expr.eval, hs, idealAuthSessionToVal]

private theorem list_any_beq_comm {α : Type} [BEq α] [LawfulBEq α] (xs : List α) (x : α) :
    xs.any (fun a => a == x) = xs.contains x := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.any_cons, List.contains_cons, ih]
    by_cases h : hd = x
    · subst h; simp
    · simp [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr (Ne.symm h)]

private theorem eAny_bytesBeq_eval {Γ : List PT} (K : ℕ)
    (xsE : Expr pqxdhOps Γ (.list (B 32))) (xE : Expr pqxdhOps (B 32 :: Γ) (B 32)) (env : Env Γ)
    (xs : List Bytes) (x : Bytes)
    (hxs : xsE.eval env = xs) (hx : ∀ a : Bytes, xE.eval (.cons a env) = x) (hLen : xs.length ≤ K) :
    (eAny K xsE (fun r => bytesBeq 32 (.var r) xE)).eval env = xs.contains x := by
  have hTake : xs.take K = xs := List.take_of_length_le hLen
  simp only [eAny, Expr.eval, hxs, hTake]
  have hPred : ∀ a : Bytes,
      (bytesBeq 32 (.var (.zero : Var (B 32 :: Γ) (B 32))) xE).eval (.cons a env) = (a == x) := by
    intro a
    rw [bytesBeq_eval, hx a]
    rfl
  simp only [hPred]
  exact list_any_beq_comm xs x

private theorem eAny_bKeyEq_eval {S : Setup} {Γ : List PT} (K : ℕ)
    (xsE : Expr pqxdhOps Γ (.list bKeyTy)) (xE : Expr pqxdhOps (bKeyTy :: Γ) bKeyTy) (env : Env Γ)
    (xs : List (BKey S)) (x : BKey S)
    (hxs : xsE.eval env = xs.map bKeyToVal) (hx : ∀ a, xE.eval (.cons a env) = bKeyToVal x)
    (hLen : xs.length ≤ K) :
    (eAny K xsE (fun r => bKeyEq (.var r) xE)).eval env = xs.contains x := by
  have hTake : (xs.map bKeyToVal).take K = xs.map bKeyToVal :=
    List.take_of_length_le (by simpa using hLen)
  simp only [eAny, Expr.eval, hxs, hTake, List.any_map]
  have hPred : ∀ a : BKey S,
      (bKeyEq (.var (.zero : Var (bKeyTy :: Γ) bKeyTy)) xE).eval (.cons (bKeyToVal a) env) =
      (a == x) := by
    intro a
    exact bKeyEq_eval (S := S) _ _ (.cons (bKeyToVal a) env) a x rfl (hx (bKeyToVal a))
  have hComp : (fun a : BKey S =>
      (bKeyEq (.var (.zero : Var (bKeyTy :: Γ) bKeyTy)) xE).eval (.cons (bKeyToVal a) env)) =
      (fun a => a == x) := funext hPred
  change (xs.any (fun a =>
      (bKeyEq (.var (.zero : Var (bKeyTy :: Γ) bKeyTy)) xE).eval (.cons (bKeyToVal a) env))) =
      xs.contains x
  rw [hComp]
  exact list_any_beq_comm xs x

private theorem secEmbedPrim_pure {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type} (a : α) :
    _root_.SignalPqxdh.Security.embedPrim (spec := spec) (pure a) = pure a := rfl

private theorem secEmbedPrim_bind {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β : Type}
    (m : OracleComp PrimBaseSpec α) (k : α → OracleComp PrimBaseSpec β) :
    _root_.SignalPqxdh.Security.embedPrim (spec := spec) (m >>= k) =
      _root_.SignalPqxdh.Security.embedPrim (spec := spec) m >>= fun a =>
        _root_.SignalPqxdh.Security.embedPrim (spec := spec) (k a) :=
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.embedPrim_bind m k

private theorem secEmbedPrim_map {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β : Type}
    (f : α → β) (m : OracleComp PrimBaseSpec α) :
    _root_.SignalPqxdh.Security.embedPrim (spec := spec) (f <$> m) =
      f <$> _root_.SignalPqxdh.Security.embedPrim (spec := spec) m :=
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.embedPrim_map f m

private theorem liftPrimComp_eval_dslMk {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps pqPrimIface Γ t) (env : Env Γ) :
    (liftPrimComp (C := msgKeyPrfOracle) c).eval env =
      toDslMk (_root_.SignalPqxdh.Security.embedPrim (spec := prfMsgKeysSpec) (c.eval env)) :=
  eval_liftPrimComp c env

theorem mem_support_secEmbedPrim {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type}
    (m : OracleComp PrimBaseSpec α) {a : α}
    (ha : a ∈ support (_root_.SignalPqxdh.Security.embedPrim (spec := spec) m)) :
    a ∈ support m := by
  induction m using OracleComp.inductionOn with
  | pure x => simpa [_root_.SignalPqxdh.Security.embedPrim] using ha
  | query_bind q k ih =>
    change a ∈ support (liftM (OracleSpec.query (spec := PrimBaseSpec + spec) (Sum.inl q)) >>=
      fun u => _root_.SignalPqxdh.Security.embedPrim (spec := spec) (k u)) at ha
    rw [mem_support_bind_iff] at ha
    rcases ha with ⟨u, _, hu⟩
    exact (mem_support_bind_iff ..).mpr ⟨u, mem_support_query .., ih u hu⟩

/-! ## Section 3: `pqxdhOps` Send & Recv Evaluation Equivalence -/

private theorem isTargetB2RootKeyE_eval' {S : Setup} {Γ : List PT}
    (tk? : Expr pqxdhOps Γ (.opt bKeyTy)) (rk : Expr pqxdhOps Γ (B 32)) (env : Env Γ)
    (target? : Option (BKey S)) (rkVal : Bytes)
    (htk : tk?.eval env = target?.map bKeyToVal) (hrk : rk.eval env = rkVal) :
    (isTargetB2RootKeyE tk? rk).eval env = isTargetB2RootKey target? rkVal := by
  simp only [isTargetB2RootKeyE, isTargetB2RootKey,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eLet,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eCaseOpt,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eCaseSum,
    Expr.eval, Env.get, v, Ext.wk, htk, hrk]
  cases target? with
  | none => rfl
  | some bk =>
    cases bk with
    | inl _ => rfl
    | inr p =>
      rcases p with ⟨rkT, dhT⟩
      simp [bKeyToVal, bytesBeq_eval, Expr.eval]

theorem m5SlotSendKC_eval (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (metaV : Var Γ₂ m5SlotMetaTy) (x : Var Γ₃ sendQTy)
    [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] [h₃ : Ext Γ₃ Δ]
    (env : Env Δ) (cSlot : ℕ) (mkSeedChal : Bytes) (sSt : AuthM5SlotState S)
    (uv : Fin S.N_id) (iv : ℕ) (sid : SessionId S) (bu : PreKeyBundleInput) (m0 m1 : Bytes)
    (hm : Env.get env (h₁.wk mst) = authM5StateToVal sSt.mst)
    (hmeta : Env.get env (h₂.wk metaV) = m5SlotMetaToVal cSlot mkSeedChal sSt)
    (hx : Env.get env (h₃.wk x) = (uv.val, (iv, (preKeyBundleToVal bu, (m0, m1)))))
    (hSidVal : (if opk then (Sum.inl (uv.val, iv) : _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sessionIdTy.denote)
                else Sum.inr (Sum.inl (uv.val, iv))) = sessionIdToVal sid)
    (hLists : AuthM5ListsBounded K_on K_ro K_ro sSt.mst) :
    (m5SlotSendKC S K_on K_ro opk mst metaV x (Δ := Δ)).eval env =
      slotResToVal cSlot mkSeedChal <$>
        (if (if opk then bu.opkB?.isNone else bu.opkB?.isSome) then
           pure (.noneResp, sSt)
         else
           prepareAuthM5SendPrim false false S sid uv bu m0 m1 sSt.mst >>= fun p? =>
           match p? with
           | none => pure (.noneResp, sSt)
           | some p =>
             if !p.isIdealSend && isTargetB2RootKey sSt.targetKey? p.drKey.rootKey then
               pure (.noneResp, { sSt with halted := true })
             else
               finishUnifSendPrim p sSt.mst sSt.nonB2RootKeys >>= fun (resp, mst', nonB2') =>
               pure (resp, { sSt with mst := mst', nonB2RootKeys := nonB2' })) := by
  unfold m5SlotSendKC
  cases opk
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte, letV, eval_letC, Comp.eval, Expr.eval, v,
      Ext.step_wk, Ext.refl_wk, Env.get_succ, Env.get_zero, hx, pkbOpkB?,
      preKeyBundleToVal, _root_.SignalPqxdh.LegacyCosted.bundleV, isSomeE_eval]
    have hOpkCond : (!bu.opkB?.isSome) = bu.opkB?.isNone := by cases bu.opkB? <;> rfl
    try rw [hOpkCond]
    split_ifs with hSkip
    · simp [Expr.eval, hm, hmeta, aNone, authRespToVal,
        _root_.SignalPqxdh.LegacyCosted.authRenc, slotResToVal]
    · simp only [bindV, caseOptV, Comp.eval]
      rw [prepareAuthM5SendKC_eval false S K_on K_ro _ (.bool false) mst x _ sSt.mst false
        uv iv sid bu m0 m1 rfl (by simp [Env.get_succ, hm]) (by simp [Env.get_succ, hx]) hSidVal hLists]
      rw [map_bind, bind_map_left]
      refine bind_congr fun p? => ?_
      cases p? with
      | none =>
        simp [Expr.eval, hm, hmeta, aNone, authRespToVal,
          _root_.SignalPqxdh.LegacyCosted.authRenc, slotResToVal]
      | some p =>
        simp only [Option.map_some]
        let envP : Env (preparedM5SendTy :: .opt preparedM5SendTy ::
            _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.preKeyBundleTy :: Δ) :=
          .cons (preparedM5SendToVal p) (@Env.cons _ _ (.opt preparedM5SendTy) (some (preparedM5SendToVal p))
            (.cons (preKeyBundleToVal bu) env))
        have hCond : (((pmsIsIdeal (.var .zero)).not.and
            (isTargetB2RootKeyE (smTargetKey? (Expr.var (h₂.wk metaV).succ.succ.succ))
              (.fst (pmsDrKey (.var .zero))))).eval envP) =
            (!p.isIdealSend && isTargetB2RootKey sSt.targetKey? p.drKey.rootKey) := by
          simp only [Expr.eval]
          rw [isTargetB2RootKeyE_eval' (S := S) _ _ envP sSt.targetKey? p.drKey.rootKey
            (by simp [envP, Expr.eval, Env.get_succ, hmeta, m5SlotMetaToVal])
            (by simp [envP, Expr.eval, Env.get_zero, preparedM5SendToVal, drKeyToVal,
              _root_.SignalPqxdh.LegacyCosted.drKeyV])]
          rfl
        change (if (((pmsIsIdeal (.var .zero)).not.and
            (isTargetB2RootKeyE (smTargetKey? (Expr.var (h₂.wk metaV).succ.succ.succ))
              (.fst (pmsDrKey (.var .zero))))).eval envP) = true then _ else _) = _
        rw [ite_congr (congrArg (· = true) hCond) (fun _ => rfl) (fun _ => rfl)]
        split_ifs with hHalt
        · simp [Expr.eval, Env.get_succ, hm, hmeta, aNone, authRespToVal,
            _root_.SignalPqxdh.LegacyCosted.authRenc, slotResToVal, m5SlotMetaToVal]
        · simp only [eval_letC, Comp.eval]
          rw [finishUnifSendKC_eval _ mst _ _ p sSt.mst sSt.nonB2RootKeys rfl
            (by simp [Env.get_succ, hm])
            (by simp [Expr.eval, Env.get_succ, hmeta, m5SlotMetaToVal])]
          rw [map_bind, bind_map_left]
          refine bind_congr fun r => ?_
          rcases r with ⟨resp, mst', nonB2'⟩
          simp [Expr.eval, Env.get_succ, Env.get_zero, hmeta, slotResToVal, m5SlotMetaToVal]

theorem evalSlotTargetForgedPrimKC_eval {S : Setup} {Γ : List PT}
    (mkSeedE : Expr pqxdhOps Γ (B 32))
    (drKeyE : Expr pqxdhOps Γ drKeyTy)
    (pE : Expr pqxdhOps Γ preparedM5RecvTy)
    (env : Env Γ) (mkSeed : Bytes) (drKey : DRKey) (pv : PreparedAuthM5Recv S)
    (hms : mkSeedE.eval env = mkSeed)
    (hdk : drKeyE.eval env = drKeyToVal drKey)
    (hp : pE.eval env = preparedM5RecvToVal pv) :
    (evalSlotTargetForgedPrimKC mkSeedE drKeyE pE).eval env =
      evalSlotTargetForgedPrim mkSeed drKey pv := by
  unfold evalSlotTargetForgedPrimKC evalSlotTargetForgedPrim
  simp only [letV, bindV, caseOptV, eval_letC, Comp.eval, queryPrim_eval, evalPrimQ, evalPrimOp,
    v, Expr.eval, Ext.step_wk, Ext.refl_wk, Env.get_succ, Env.get_zero,
    pmrAd, pmrMsg, pkmPqRatchetMsg, pkmAeadCt, hms, hdk, hp,
    drKeyToVal, _root_.SignalPqxdh.LegacyCosted.drKeyV, preparedM5RecvToVal,
    preKeyMsgToVal, _root_.SignalPqxdh.LegacyCosted.preKeyMsgV]
  refine bind_congr fun sp? => ?_
  cases sp? with
  | none => rfl
  | some sp =>
    rcases sp with ⟨_, salt?⟩
    simp only [bind_map_left, valToMsgKeys_msgKeysToVal]
    refine bind_congr fun mk => ?_
    refine bind_congr fun dec? => ?_
    cases dec? <;> rfl

theorem evalSlotTargetForgedChalKC_eval {S : Setup} {Γ : List PT}
    (drKeyE : Expr pqxdhOps Γ drKeyTy)
    (pE : Expr pqxdhOps Γ preparedM5RecvTy)
    (env : Env Γ) (drKey : DRKey) (pv : PreparedAuthM5Recv S)
    (hdk : drKeyE.eval env = drKeyToVal drKey)
    (hp : pE.eval env = preparedM5RecvToVal pv) :
    (evalSlotTargetForgedChalKC drKeyE pE).eval env =
      evalSlotTargetForgedChal drKey pv := by
  change (evalSlotTargetForgedChalKC drKeyE pE).eval env =
    toDslMk (evalSlotTargetForgedChal drKey pv)
  unfold evalSlotTargetForgedChalKC evalSlotTargetForgedChal
  simp only [letV, bindV, caseOptV, eval_letC, Comp.eval, liftPrimComp_eval_dslMk,
    toDslMk_bind, queryPrim_eval, evalPrimQ, evalPrimOp,
    v, Expr.eval, Ext.step_wk, Ext.refl_wk, Env.get_succ, Env.get_zero,
    pmrAd, pmrMsg, pkmPqRatchetMsg, pkmAeadCt, hdk, hp,
    drKeyToVal, _root_.SignalPqxdh.LegacyCosted.drKeyV, preparedM5RecvToVal,
    preKeyMsgToVal, _root_.SignalPqxdh.LegacyCosted.preKeyMsgV]
  refine bind_congr fun sp? => ?_
  cases sp? with
  | none => rfl
  | some sp =>
    rcases sp with ⟨_, salt?⟩
    dsimp only
    have hDer : toDslMk (mkChalQ (_root_.SignalPqxdh.effectiveHkdfSaltBytes salt?)) =
        toDslMk (_root_.SignalPqxdh.Security.AuthSubHops1to3.deriveMkQ salt?) := rfl
    rw [toDslMk_bind, hDer]
    simp only [queryDeriveMk_eval', Expr.eval, Env.get_zero,
      map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind, valToMsgKeys_msgKeysToVal]
    refine bind_congr fun mk => ?_
    rw [toDslMk_bind]
    refine bind_congr fun dec? => ?_
    cases dec? <;> rfl

/-- Pure `PrimBaseSpec` specification matching `evalSlotRecvSchedPreKC` exactly. -/
@[expose] def evalSlotRecvSchedPrePrim {S : Setup} (cSlot : ℕ)
    (sSt : AuthM5SlotState S) (p : PreparedAuthM5Recv S) :
    OracleComp PrimBaseSpec
      (Option (AuthM5RecvScheduleRes S × List Bytes × List (BKey S) × Option (BKey S) × Option DRKey)) :=
  let mst := sSt.mst
  let st := p.hstDec.base
  match p.matchedSess? with
  | some s =>
    let drKey := s.drKey
    if p.sameEph then
      primQ (.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg) >>= fun sp? =>
      match sp? with
      | none =>
        pure (some ((none, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
          sSt.nonB2RootKeys, sSt.bornKeys, sSt.targetKey?, none))
      | some (_, spqrSalt?) =>
        if sameSaltKey spqrSalt? s.spqrSalt? && p.ad == s.ad && p.msg.aeadCt == s.aeadCt then
          pure (some ((some (drKey, s.rk1, s.ck1_1, s.msgPlain),
            st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
            sSt.nonB2RootKeys, sSt.bornKeys, sSt.targetKey?, none))
        else
          pure (some ((none, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
            sSt.nonB2RootKeys, sSt.bornKeys, sSt.targetKey?, none))
    else
      let bk : BKey S := .inl (s.sid, p.dhRatchet)
      if sSt.bornKeys.contains bk then
        if sSt.targetKey? == some bk then
          pure (some ((none, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
            sSt.nonB2RootKeys, sSt.bornKeys, sSt.targetKey?, some drKey))
        else
          embedUnif (evalIdealRootCache mst.idealRootCache s.sid p.dhRatchet) >>= fun (_, irc') =>
          pure (some ((none, st.roCache, st.rootRoCache, irc', mst.mkSaltCache),
            sSt.nonB2RootKeys, sSt.bornKeys, sSt.targetKey?, none))
      else
        let bornKeys' := bk :: sSt.bornKeys
        if sSt.bornKeys.length == cSlot then
          embedUnif sampleBytes32 >>= fun r =>
          let irc' := ((s.sid, p.dhRatchet), (r, [])) :: mst.idealRootCache
          pure (some ((none, st.roCache, st.rootRoCache, irc', mst.mkSaltCache),
            sSt.nonB2RootKeys, bornKeys', some bk, some drKey))
        else
          embedUnif (evalIdealRootCache mst.idealRootCache s.sid p.dhRatchet) >>= fun (_, irc') =>
          pure (some ((none, st.roCache, st.rootRoCache, irc', mst.mkSaltCache),
            sSt.nonB2RootKeys, bornKeys', sSt.targetKey?, none))
  | none =>
    embedUnif (evalHkdfRoPure st.roCache p.secrets) >>= fun (drKey, roCache') =>
    if p.isUncorruptedHonestSender then
      if sSt.nonB2RootKeys.contains drKey.rootKey then
        embedUnif (evalRootKdfRoPure st.rootRoCache drKey.rootKey p.dhRatchet) >>= fun (_, rootRoCache') =>
        pure (some ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
          sSt.nonB2RootKeys, sSt.bornKeys, sSt.targetKey?, none))
      else
        let bk : BKey S := .inr (drKey.rootKey, p.dhRatchet)
        if sSt.bornKeys.contains bk then
          if sSt.targetKey? == some bk then
            pure (some ((none, roCache', st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
              sSt.nonB2RootKeys, sSt.bornKeys, sSt.targetKey?, some drKey))
          else
            embedUnif (evalRootKdfRoPure st.rootRoCache drKey.rootKey p.dhRatchet) >>= fun (_, rootRoCache') =>
            pure (some ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
              sSt.nonB2RootKeys, sSt.bornKeys, sSt.targetKey?, none))
        else
          let bornKeys' := bk :: sSt.bornKeys
          if sSt.bornKeys.length == cSlot then
            embedUnif sampleBytes32 >>= fun r =>
            let rootRoCache' := ((drKey.rootKey, p.dhRatchet), (r, [])) :: st.rootRoCache
            pure (some ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
              sSt.nonB2RootKeys, bornKeys', some bk, some drKey))
          else
            embedUnif (evalRootKdfRoPure st.rootRoCache drKey.rootKey p.dhRatchet) >>= fun (_, rootRoCache') =>
            pure (some ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
              sSt.nonB2RootKeys, bornKeys', sSt.targetKey?, none))
    else
      if isTargetB2RootKey sSt.targetKey? drKey.rootKey then
        pure none
      else
        embedUnif (evalRootKdfRoPure st.rootRoCache drKey.rootKey p.dhRatchet) >>= fun ((rk1, ck1_0), rootRoCache') =>
        let nonB2' := drKey.rootKey :: sSt.nonB2RootKeys
        primQ (.chainKdfSeed ck1_0) >>= fun (mkSeed : Bytes) =>
        primQ (.chainKdfNext ck1_0) >>= fun (ck1_1 : Bytes) =>
        primQ (.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg) >>= fun (sp? : Option (Bytes × Option Bytes)) =>
        match sp? with
        | none =>
          pure (some ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
            nonB2', sSt.bornKeys, sSt.targetKey?, none))
        | some (_, spqrSalt?) =>
          primQ (.deriveMsgKeys mkSeed spqrSalt?) >>= fun (mk : MessageKeys) =>
          primQ (.aeadDec mk p.ad p.msg.aeadCt) >>= fun (dec? : Option Bytes) =>
          match dec? with
          | none =>
            pure (some ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
              nonB2', sSt.bornKeys, sSt.targetKey?, none))
          | some pt =>
            pure (some ((some (drKey, rk1, ck1_1, pt),
              roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
              nonB2', sSt.bornKeys, sSt.targetKey?, none))

/-- Encodes `evalSlotRecvSchedPrePrim` outputs into `m5SlotRecvPreTy.denote`. -/
@[expose] def slotRecvPreToVal {S : Setup} (cSlot : ℕ) (mkSeedChal : Bytes)
    (sSt : AuthM5SlotState S)
    (o : Option (AuthM5RecvScheduleRes S × List Bytes × List (BKey S) × Option (BKey S) × Option DRKey)) :
    m5SlotRecvPreTy.denote :=
  o.map fun (schedRes, nonB2', born', tk', targetDk?) =>
    (m5RecvSchedResToVal schedRes,
      (m5SlotMetaToVal cSlot mkSeedChal
        { sSt with nonB2RootKeys := nonB2', bornKeys := born', targetKey? := tk' },
       targetDk?.map drKeyToVal))

set_option maxHeartbeats 800000 in
theorem evalSlotRecvSchedPreKC_eval {S : Setup} (K_on K_ro : ℕ)
    {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (metaV : Var Γ₂ m5SlotMetaTy) (p : Var Γ₃ preparedM5RecvTy)
    [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] [h₃ : Ext Γ₃ Δ]
    (env : Env Δ) (cSlot : ℕ) (mkSeedChal : Bytes)
    (sSt : AuthM5SlotState S) (pv : PreparedAuthM5Recv S)
    (hm : Env.get env (h₁.wk mst) = authM5StateToVal sSt.mst)
    (hmeta : Env.get env (h₂.wk metaV) = m5SlotMetaToVal cSlot mkSeedChal sSt)
    (hp : Env.get env (h₃.wk p) = preparedM5RecvToVal pv)
    (hBase : pv.hstDec.base = sSt.mst.hyb.base)
    (hIrc : sSt.mst.idealRootCache.length ≤ K_on)
    (hRo : sSt.mst.hyb.base.roCache.length ≤ K_ro)
    (hRt : sSt.mst.hyb.base.rootRoCache.length ≤ K_ro)
    (hNB : sSt.nonB2RootKeys.length ≤ K_ro)
    (hBorn : sSt.bornKeys.length ≤ K_on) :
    (evalSlotRecvSchedPreKC K_on K_ro mst metaV p (Δ := Δ)).eval env =
      slotRecvPreToVal cSlot mkSeedChal sSt <$> evalSlotRecvSchedPrePrim cSlot sSt pv := by
  unfold evalSlotRecvSchedPreKC evalSlotRecvSchedPrePrim
  simp only [letV, caseOptV, eval_letC, ahsBase, pmrHstDec, pmrMatched?,
    v, Ext.step_wk, Ext.refl_wk, Comp.eval, Expr.eval, Env.get_succ,
    hp, preparedM5RecvToVal, authHybridStateToVal, hBase]
  cases pv.matchedSess? with
  | some s =>
    simp only [Option.map_some, iasDrKey, Expr.eval, Env.get_zero, idealAuthSessionToVal]
    cases pv.sameEph with
    | true =>
      simp only [↓reduceIte, bindV, Comp.eval, queryPrim_eval, evalPrimQ, evalPrimOp,
        pkmPqRatchetMsg, pmrMsg, Expr.eval, Env.get_succ, Env.get_zero,
        drKeyToVal, _root_.SignalPqxdh.LegacyCosted.drKeyV, map_bind]
      rw [hp]
      simp only [preparedM5RecvToVal, preKeyMsgToVal, _root_.SignalPqxdh.LegacyCosted.preKeyMsgV]
      refine bind_congr fun sp? => ?_
      cases sp? with
      | none =>
        simp [Expr.eval, Env.get_succ, hm, hmeta, asRoCache, asRootRoCache,
          authStateToVal, authM5StateToVal, slotRecvPreToVal, m5RecvSchedResToVal]
      | some sp =>
        rcases sp with ⟨_, spqrSalt?⟩
        simp only [Expr.eval, Env.get_succ, Env.get_zero,
          sameSaltKeyE_eval, bytesBeq_eval, iasSpqrSalt?, iasAd, iasAeadCt, pmrAd,
          pkmAeadCt, hp, preparedM5RecvToVal,
          preKeyMsgToVal, _root_.SignalPqxdh.LegacyCosted.preKeyMsgV]
        split_ifs
        · rw [iasMsgPlainWire_eval _ _ s (by simp [Expr.eval, Env.get_succ])]
          simp [Expr.eval, Env.get_succ, hm, hmeta, asRoCache, asRootRoCache,
            iasRk1, iasCk1_1, authStateToVal, authM5StateToVal,
            slotRecvPreToVal, m5RecvSchedResToVal]
        · simp [Expr.eval, Env.get_succ, hm, hmeta, asRoCache, asRootRoCache,
            authStateToVal, authM5StateToVal, slotRecvPreToVal, m5RecvSchedResToVal]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      set bk : BKey S := .inl (s.sid, pv.dhRatchet)
      let envBk : Env (bKeyTy :: drKeyTy ::
          _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealAuthSessionTy ::
          _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authStateTy :: Δ) :=
        .cons (bKeyToVal bk) (.cons (drKeyToVal s.drKey) (.cons (idealAuthSessionToVal s)
          (.cons (authStateToVal sSt.mst.hyb.base) env)))
      have hAnyB : (eAny K_on (smBornKeys (v metaV)) fun e => bKeyEq (.var e) (.var (.succ .zero))).eval
          envBk = sSt.bornKeys.contains bk := by
        exact eAny_bKeyEq_eval (S := S) K_on (smBornKeys (v metaV)) (.var (.succ .zero)) envBk
          sSt.bornKeys bk
          (by simp [envBk, v, Expr.eval, Ext.step_wk, Env.get_succ, hmeta, m5SlotMetaToVal])
          (fun _ => rfl) hBorn
      change (if (eAny K_on (smBornKeys (v metaV)) fun e => bKeyEq (.var e) (.var (.succ .zero))).eval envBk = true
          then _ else _) = _
      rw [hAnyB]
      by_cases hB : sSt.bornKeys.contains bk = true
      · simp only [hB, ↓reduceIte]
        have hOpt : (optBKeyEqSomeE (smTargetKey? (v metaV)) (.var .zero)).eval envBk =
            (sSt.targetKey? == some bk) := by
          refine optBKeyEqSomeE_eval (S := S) _ _ envBk sSt.targetKey? bk ?_ rfl
          simp [envBk, v, Expr.eval, Ext.step_wk, Env.get_succ, hmeta, m5SlotMetaToVal]
        change (if (optBKeyEqSomeE (smTargetKey? (v metaV)) (.var .zero)).eval envBk = true then _ else _) = _
        rw [hOpt]
        by_cases hTk : (sSt.targetKey? == some bk) = true
        · simp only [hTk, ↓reduceIte]
          simp [Expr.eval, Env.get_succ, Env.get_zero, hm, hmeta,
            asRoCache, asRootRoCache, authStateToVal, authM5StateToVal,
            slotRecvPreToVal, m5RecvSchedResToVal]
        · simp only [hTk, Bool.false_eq_true, ↓reduceIte, bindV, Comp.eval]
          rw [evalIdealRootCacheKC_eval K_on _ _ _ _ sSt.mst.idealRootCache s.sid pv.dhRatchet
            (by simp [Expr.eval, Env.get_succ, hm, authM5StateToVal])
            (by simp [iasSid, Expr.eval, Env.get_succ])
            (by simp [Expr.eval, Env.get_succ, hp, preparedM5RecvToVal])
            hIrc]
          simp only [map_bind, bind_map_left]
          refine bind_congr fun rIrc => ?_
          simp [Expr.eval, Env.get_succ, Env.get_zero, hm, hmeta,
            asRoCache, asRootRoCache, authStateToVal, authM5StateToVal,
            slotRecvPreToVal, m5RecvSchedResToVal]
      · simp only [hB, Bool.false_eq_true, ↓reduceIte, natEq_eval, Expr.eval, Env.get_succ,
          hmeta, m5SlotMetaToVal]
        by_cases hC : (sSt.bornKeys.length == cSlot) = true
        · simp only [hC, ↓reduceIte, bindV, Comp.eval, samplePrim_bytes32_eval, map_bind]
          refine bind_congr fun r => ?_
          simp [Comp.eval, Expr.eval, Env.get_succ, Env.get_zero, hm, hmeta,
            asRoCache, asRootRoCache, iasSid, pmrDhR, litB,
            authStateToVal, authM5StateToVal,
            preparedM5RecvToVal, hp, slotRecvPreToVal, m5RecvSchedResToVal,
            idealRootCacheToVal, m5SlotMetaToVal, bk]
          rfl
        · simp only [hC, Bool.false_eq_true, ↓reduceIte, bindV, Comp.eval]
          rw [evalIdealRootCacheKC_eval K_on _ _ _ _ sSt.mst.idealRootCache s.sid pv.dhRatchet
            (by simp [Expr.eval, Env.get_succ, hm, authM5StateToVal])
            (by simp [iasSid, Expr.eval, Env.get_succ])
            (by simp [Expr.eval, Env.get_succ, hp, preparedM5RecvToVal])
            hIrc]
          simp only [map_bind, bind_map_left]
          refine bind_congr fun rIrc => ?_
          simp [Expr.eval, Env.get_succ, Env.get_zero, hm, hmeta,
            asRoCache, asRootRoCache, iasSid, authStateToVal, authM5StateToVal,
            slotRecvPreToVal, m5RecvSchedResToVal, m5SlotMetaToVal, bk]
  | none =>
    simp only [Option.map_none, bindV, Comp.eval]
    rw [hkdfRoC_eval S K_ro (.zero : Var _ _) _ _ sSt.mst.hyb.base rfl hRo]
    simp only [Expr.eval, Env.get_succ, hp, preparedM5RecvToVal,
      map_bind, bind_map_left]
    refine bind_congr fun ⟨drKey, roCache'⟩ => ?_
    simp only [eval_letC, Comp.eval, pmrIsUncorr, Expr.eval, Env.get_succ, Env.get_zero,
      hp, preparedM5RecvToVal, Prod.map]
    cases pv.isUncorruptedHonestSender with
    | true =>
      simp only [↓reduceIte]
      rw [eAny_bytesBeq_eval K_ro _ _ _ sSt.nonB2RootKeys drKey.rootKey
        (by simp [Expr.eval, Env.get_succ, hmeta, m5SlotMetaToVal])
        (fun _ => by simp [Expr.eval, Env.get_succ, drKeyToVal,
          _root_.SignalPqxdh.LegacyCosted.drKeyV]) hNB]
      by_cases hNBHit : sSt.nonB2RootKeys.contains drKey.rootKey = true
      · simp only [hNBHit, ↓reduceIte]
        rw [rootRoC_eval S K_ro (.zero : Var _ _) _ _ _ sSt.mst.hyb.base rfl hRt]
        simp only [Expr.eval, Env.get_succ, Env.get_zero, hp, preparedM5RecvToVal,
          drKeyToVal, _root_.SignalPqxdh.LegacyCosted.drKeyV, map_bind]
        refine bind_congr fun rRk => ?_
        simp [hm, hmeta, authM5StateToVal, slotRecvPreToVal, m5RecvSchedResToVal]
      · simp only [hNBHit, Bool.false_eq_true, ↓reduceIte]
        set bk : BKey S := .inr (drKey.rootKey, pv.dhRatchet)
        rw [eAny_bKeyEq_eval (S := S) K_on _ _ _ sSt.bornKeys bk
          (by simp [Expr.eval, Env.get_succ, hmeta, m5SlotMetaToVal])
          (fun _ => by simp [Expr.eval, Env.get_succ,
            drKeyToVal, _root_.SignalPqxdh.LegacyCosted.drKeyV, bKeyToVal, bk]) hBorn]
        by_cases hB : sSt.bornKeys.contains bk = true
        · simp only [hB, ↓reduceIte]
          rw [optBKeyEqSomeE_eval (S := S) _ _ _ sSt.targetKey? bk
            (by simp [Expr.eval, Env.get_succ, hmeta, m5SlotMetaToVal])
            (by simp [Expr.eval, Env.get_zero,
              drKeyToVal, _root_.SignalPqxdh.LegacyCosted.drKeyV, bKeyToVal, bk])]
          by_cases hTk : (sSt.targetKey? == some bk) = true
          · simp only [hTk, ↓reduceIte]
            simp [Expr.eval, Env.get_succ, Env.get_zero, hm, hmeta,
              asRootRoCache, authStateToVal, authM5StateToVal,
              slotRecvPreToVal, m5RecvSchedResToVal]
          · simp only [hTk, Bool.false_eq_true, ↓reduceIte]
            rw [rootRoC_eval S K_ro (.zero : Var _ _) _ _ _ sSt.mst.hyb.base rfl hRt]
            simp only [Expr.eval, Env.get_succ, Env.get_zero, hp, preparedM5RecvToVal,
              drKeyToVal, _root_.SignalPqxdh.LegacyCosted.drKeyV, map_bind]
            refine bind_congr fun rRk => ?_
            simp [hm, hmeta, authM5StateToVal, slotRecvPreToVal, m5RecvSchedResToVal]
        · simp only [hB, Bool.false_eq_true, ↓reduceIte, natEq_eval, Expr.eval, Env.get_succ,
            hmeta, m5SlotMetaToVal]
          by_cases hC : (sSt.bornKeys.length == cSlot) = true
          · simp only [hC, ↓reduceIte, samplePrim_bytes32_eval, map_bind]
            refine bind_congr fun r => ?_
            simp [Expr.eval, Env.get_succ, Env.get_zero, hm,
              asRootRoCache, litB, authStateToVal, authM5StateToVal,
              drKeyToVal, _root_.SignalPqxdh.LegacyCosted.drKeyV,
              slotRecvPreToVal, m5RecvSchedResToVal, m5SlotMetaToVal, bk]
            rfl
          · simp only [hC, Bool.false_eq_true, ↓reduceIte]
            rw [rootRoC_eval S K_ro (.zero : Var _ _) _ _ _ sSt.mst.hyb.base rfl hRt]
            simp only [Expr.eval, Env.get_succ, Env.get_zero, hp, preparedM5RecvToVal,
              drKeyToVal, _root_.SignalPqxdh.LegacyCosted.drKeyV, map_bind]
            refine bind_congr fun rRk => ?_
            simp [hm, authM5StateToVal, slotRecvPreToVal, m5RecvSchedResToVal,
              m5SlotMetaToVal, drKeyToVal, _root_.SignalPqxdh.LegacyCosted.drKeyV, bk]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [isTargetB2RootKeyE_eval' (S := S) _ _ _ sSt.targetKey? drKey.rootKey
        (by simp [Expr.eval, Env.get_succ, hmeta, m5SlotMetaToVal])
        (by simp [Expr.eval, Env.get_succ, drKeyToVal, _root_.SignalPqxdh.LegacyCosted.drKeyV])]
      by_cases hHalt : isTargetB2RootKey sSt.targetKey? drKey.rootKey = true
      · simp [hHalt, slotRecvPreToVal]
      · simp only [hHalt, Bool.false_eq_true, ↓reduceIte]
        rw [rootRoC_eval S K_ro (.zero : Var _ _) _ _ _ sSt.mst.hyb.base rfl hRt]
        simp only [Expr.eval, Env.get_succ, Env.get_zero, hp, preparedM5RecvToVal,
          drKeyToVal, _root_.SignalPqxdh.LegacyCosted.drKeyV, map_bind]
        refine bind_congr fun ⟨⟨rk1, ck1_0⟩, rootRoCache'⟩ => ?_
        simp only [queryPrim_eval, evalPrimQ, evalPrimOp,
          pkmPqRatchetMsg, pmrMsg, Expr.eval, Env.get_succ, Env.get_zero]
        rw [hp]
        simp only [preparedM5RecvToVal, preKeyMsgToVal, _root_.SignalPqxdh.LegacyCosted.preKeyMsgV]
        refine bind_congr fun mkSeed => ?_
        refine bind_congr fun ck1_1 => ?_
        refine bind_congr fun sp? => ?_
        cases sp? with
        | none =>
          simp [hm, hmeta, authM5StateToVal, slotRecvPreToVal, m5RecvSchedResToVal,
            m5SlotMetaToVal, drKeyToVal, _root_.SignalPqxdh.LegacyCosted.drKeyV]
        | some sp =>
          rcases sp with ⟨_, spqrSalt?⟩
          simp only [pkmAeadCt, Expr.eval, Env.get_succ, map_bind, bind_map_left,
            valToMsgKeys_msgKeysToVal]
          refine bind_congr fun mk => ?_
          rw [hp]
          simp only [preparedM5RecvToVal, preKeyMsgToVal, _root_.SignalPqxdh.LegacyCosted.preKeyMsgV]
          refine bind_congr fun dec? => ?_
          cases dec? with
          | none =>
            simp [hm, hmeta, authM5StateToVal, slotRecvPreToVal, m5RecvSchedResToVal,
              m5SlotMetaToVal, drKeyToVal, _root_.SignalPqxdh.LegacyCosted.drKeyV]
          | some pt =>
            simp [hm, hmeta, authM5StateToVal, slotRecvPreToVal, m5RecvSchedResToVal,
              m5SlotMetaToVal, drKeyToVal, _root_.SignalPqxdh.LegacyCosted.drKeyV]

theorem evalSlotRecvSchedPrePrim_bind_prim {S : Setup} (cSlot : ℕ) (mkSeedChal : Bytes)
    (sSt : AuthM5SlotState S) (p : PreparedAuthM5Recv S)
    (hSeed : sSt.targetKey?.isSome = true → sSt.targetMkSeed? = some mkSeedChal) :
    (evalSlotRecvSchedPrePrim cSlot sSt p >>= fun pre? =>
      match pre? with
      | none => pure none
      | some (schedRes, nonB2', born', tk', targetDk?) =>
        (match targetDk? with
         | none => pure false
         | some dk => evalSlotTargetForgedPrim mkSeedChal dk p) >>= fun fS =>
        pure (some (schedRes, nonB2', born', tk',
          if targetDk?.isSome then some mkSeedChal else sSt.targetMkSeed?,
          sSt.targetMkCache, fS))) =
      evalAuthM5SlotHaltRecvSchedulePrim cSlot mkSeedChal sSt p := by
  unfold evalSlotRecvSchedPrePrim evalAuthM5SlotHaltRecvSchedulePrim
  dsimp only
  cases p.matchedSess? with
  | some s =>
    dsimp only
    cases p.sameEph with
    | true =>
      simp only [↓reduceIte, bind_assoc]
      refine bind_congr fun sp? => ?_
      cases sp? with
      | none => simp
      | some sp => rcases sp with ⟨_, _⟩; dsimp only; split_ifs <;> simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs with hB hTk hC
      · have hTkSome : sSt.targetKey?.isSome = true := by
          cases hT : sSt.targetKey? with
          | none => simp [hT] at hTk
          | some _ => rfl
        have hMs := hSeed hTkSome
        simp only [pure_bind, hMs, Option.getD_some, Option.isSome_some, ↓reduceIte]
      · simp
      · simp
      · simp
  | none =>
    simp only [bind_assoc]
    refine bind_congr fun ⟨drKey, roCache'⟩ => ?_
    cases p.isUncorruptedHonestSender with
    | true =>
      simp only [↓reduceIte]
      split_ifs with hNB hB hTk hC
      · simp
      · have hTkSome : sSt.targetKey?.isSome = true := by
          cases hT : sSt.targetKey? with
          | none => simp [hT] at hTk
          | some _ => rfl
        have hMs := hSeed hTkSome
        simp only [pure_bind, hMs, Option.getD_some, Option.isSome_some, ↓reduceIte]
      · simp
      · simp
      · simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs with hHalt
      · simp
      · simp only [bind_assoc]
        refine bind_congr fun ⟨⟨rk1, ck1_0⟩, rootRoCache'⟩ => ?_
        refine bind_congr fun mkSeed => ?_
        refine bind_congr fun ck1_1 => ?_
        refine bind_congr fun sp? => ?_
        cases sp? with
        | none => simp
        | some sp =>
          rcases sp with ⟨_, _⟩; dsimp only
          simp only [bind_assoc]
          refine bind_congr fun mk => ?_
          refine bind_congr fun dec? => ?_
          cases dec? <;> simp

theorem evalSlotRecvSchedPrePrim_bind_chal {S : Setup} (cSlot : ℕ)
    (sSt : AuthM5SlotState S) (p : PreparedAuthM5Recv S)
    (hSeed : sSt.targetMkSeed? = none) :
    (_root_.SignalPqxdh.Security.embedPrim (spec := prfMsgKeysSpec) (evalSlotRecvSchedPrePrim cSlot sSt p) >>= fun pre? =>
      match pre? with
      | none => pure none
      | some (schedRes, nonB2', born', tk', targetDk?) =>
        (match targetDk? with
         | none => pure false
         | some dk => evalSlotTargetForgedChal dk p) >>= fun fS =>
        pure (some (schedRes, nonB2', born', tk', none, sSt.targetMkCache, fS))) =
      evalAuthM5SlotHaltRecvScheduleChal cSlot sSt p := by
  unfold evalSlotRecvSchedPrePrim evalAuthM5SlotHaltRecvScheduleChal
  dsimp only
  cases p.matchedSess? with
  | some s =>
    dsimp only
    cases p.sameEph with
    | true =>
      simp only [↓reduceIte, secEmbedPrim_bind, bind_assoc]
      refine bind_congr fun sp? => ?_
      cases sp? with
      | none => simp [hSeed]
      | some sp => rcases sp with ⟨_, _⟩; dsimp only; split_ifs <;> simp [hSeed]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs with hB hTk hC
      · simp [hSeed]
      · simp [hSeed]
      · simp
      · simp [hSeed]
  | none =>
    simp only [secEmbedPrim_bind, bind_assoc]
    refine bind_congr fun ⟨drKey, roCache'⟩ => ?_
    cases p.isUncorruptedHonestSender with
    | true =>
      simp only [↓reduceIte]
      split_ifs with hNB hB hTk hC
      · simp [hSeed]
      · simp [hSeed]
      · simp [hSeed]
      · simp
      · simp [hSeed]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs with hHalt
      · simp
      · simp only [secEmbedPrim_bind, bind_assoc]
        refine bind_congr fun ⟨⟨rk1, ck1_0⟩, rootRoCache'⟩ => ?_
        refine bind_congr fun mkSeed => ?_
        refine bind_congr fun ck1_1 => ?_
        refine bind_congr fun sp? => ?_
        cases sp? with
        | none => simp [hSeed]
        | some sp =>
          rcases sp with ⟨_, _⟩; dsimp only
          simp only [secEmbedPrim_bind, bind_assoc]
          refine bind_congr fun mk => ?_
          refine bind_congr fun dec? => ?_
          cases dec? <;> simp [hSeed]

private theorem m5SlotRecvPrimKC_tail_eval {S : Setup} (K_on K_ro : ℕ)
    {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (metaV : Var Γ₂ m5SlotMetaTy)
    [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ]
    (env : Env Δ) (cSlot : ℕ) (mkSeedChal : Bytes)
    (sSt : AuthM5SlotState S) (p : PreparedAuthM5Recv S)
    (hm : Env.get env (h₁.wk mst) = authM5StateToVal sSt.mst)
    (hmeta : Env.get env (h₂.wk metaV) = m5SlotMetaToVal cSlot mkSeedChal sSt)
    (hNotHalt : sSt.halted = false)
    (hBase : p.hstDec.base = sSt.mst.hyb.base)
    (hTagHst : p.tag.hstDec = p.hstDec)
    (hLists : AuthM5ListsBounded K_on K_ro K_ro sSt.mst)
    (hNB : sSt.nonB2RootKeys.length ≤ K_ro)
    (hBorn : sSt.bornKeys.length ≤ K_on)
    (hSeed : sSt.targetKey?.isSome = true → sSt.targetMkSeed? = some mkSeedChal) :
    (bindV (evalSlotRecvSchedPreKC K_on K_ro mst metaV (.zero : Var (preparedM5RecvTy :: .opt preparedM5RecvTy :: Δ) _))
      fun pre? =>
      caseOptV (v pre?)
        (.ret (.pair (.pair aNone (v mst)) (smUpd (v metaV) (halted := .bool true)))) fun pre =>
      letV (.fst (v pre)) fun schedRes =>
      letV (.fst (.snd (v pre))) fun meta' =>
      letV (.snd (.snd (v pre))) fun targetDk? =>
      bindV (caseOptV (v targetDk?) (.ret (.bool false)) fun dk =>
          evalSlotTargetForgedPrimKC (smMkSeed (v meta')) (v dk) (v (.zero : Var (preparedM5RecvTy :: .opt preparedM5RecvTy :: Δ) _)))
        fun fS =>
      letV (pmrTag (v (.zero : Var (preparedM5RecvTy :: .opt preparedM5RecvTy :: Δ) _))) fun tag =>
      bindV (finishAuthM5RecvKC false S K_on tag (v schedRes)) fun fin =>
      .ret (.pair (v fin) (smUpd (v meta') (forged := boolOr (smForged (v meta')) (v fS))))).eval
      (.cons (preparedM5RecvToVal p) (@Env.cons _ _ (.opt preparedM5RecvTy) (some (preparedM5RecvToVal p)) env)) =
      slotResToVal cSlot mkSeedChal <$>
        (evalAuthM5SlotHaltRecvSchedulePrim cSlot mkSeedChal sSt p >>= fun res? =>
          match res? with
          | none => pure (.noneResp, { sSt with halted := true })
          | some (schedRes, nonB2', born', tk', ms', mkc', fS) =>
            p.tag.finishPrim false schedRes >>= fun (resp, mst') =>
            pure (resp, {
              mst := mst', nonB2RootKeys := nonB2', bornKeys := born',
              targetKey? := tk', targetMkSeed? := ms', targetMkCache := mkc',
              halted := false, forgedSlot := sSt.forgedSlot || fS })) := by
  rw [← evalSlotRecvSchedPrePrim_bind_prim cSlot mkSeedChal sSt p hSeed, bind_assoc]
  simp only [bindV, caseOptV, Comp.eval]
  rw [evalSlotRecvSchedPreKC_eval K_on K_ro mst metaV (.zero : Var _ _) _ cSlot mkSeedChal sSt p
    (by simp [Env.get_succ, hm]) (by simp [Env.get_succ, hmeta]) rfl hBase
    hLists.irc_le hLists.roCache_le hLists.rootRoCache_le hNB hBorn]
  rw [map_bind, bind_map_left]
  refine congrArg (_ >>= ·) (funext fun pre? => ?_)
  cases pre? with
  | none =>
    simp [slotRecvPreToVal, Expr.eval, hm, hmeta, aNone,
      authRespToVal, _root_.SignalPqxdh.LegacyCosted.authRenc, slotResToVal,
      m5SlotMetaToVal, v, Ext.step_wk, Ext.refl_wk]
  | some tup =>
    rcases tup with ⟨schedRes, nonB2', born', tk', targetDk?⟩
    simp only [slotRecvPreToVal, Option.map_some, letV, eval_letC, v, Ext.step_wk, Ext.refl_wk,
      Comp.eval, Expr.eval, Env.get_succ, Env.get_zero, bind_assoc, pure_bind]
    cases targetDk? with
    | none =>
      simp only [Option.map_none, pure_bind]
      rw [finishAuthM5RecvKC_eval false S K_on _ _ _ p.tag schedRes
        (by simp [preparedM5RecvToVal])
        (by simp [Expr.eval, Env.get_succ])
        (by rw [hTagHst, hBase]; exact hLists.principals_le)
        (by rw [hTagHst, hBase]; exact hLists.opkEntries_le)
        (by rw [hTagHst, hBase]; exact hLists.sentOPKEvents_le)
        (by rw [hTagHst, hBase]; exact hLists.sentNoOPKEvents_le)]
      rw [map_bind, bind_map_left]
      refine congrArg (_ >>= ·) (funext fun ⟨resp, mst'⟩ => ?_)
      simp [Expr.eval, Env.get_succ, Env.get_zero, boolOr_eval,
        smForged, slotResToVal, m5SlotMetaToVal, hNotHalt]
    | some dk =>
      simp only [Option.map_some]
      rw [evalSlotTargetForgedPrimKC_eval _ _ _ _ mkSeedChal dk p
        (by simp [Expr.eval, Env.get_succ, m5SlotMetaToVal])
        rfl (by simp [Expr.eval, Env.get_succ])]
      rw [map_bind]
      refine congrArg (_ >>= ·) (funext fun fS => ?_)
      rw [finishAuthM5RecvKC_eval false S K_on _ _ _ p.tag schedRes
        (by simp [preparedM5RecvToVal])
        (by simp [Expr.eval, Env.get_succ])
        (by rw [hTagHst, hBase]; exact hLists.principals_le)
        (by rw [hTagHst, hBase]; exact hLists.opkEntries_le)
        (by rw [hTagHst, hBase]; exact hLists.sentOPKEvents_le)
        (by rw [hTagHst, hBase]; exact hLists.sentNoOPKEvents_le)]
      rw [map_bind, bind_map_left]
      refine congrArg (_ >>= ·) (funext fun ⟨resp, mst'⟩ => ?_)
      simp [Expr.eval, Env.get_succ, Env.get_zero, boolOr_eval,
        smForged, slotResToVal, m5SlotMetaToVal, hNotHalt]

private theorem m5SlotRecvChalKC_tail_eval {S : Setup} (K_on K_ro : ℕ)
    {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (metaV : Var Γ₂ m5SlotMetaTy)
    [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ]
    (env : Env Δ) (cSlot : ℕ) (mkSeedChal : Bytes)
    (sSt : AuthM5SlotState S) (p : PreparedAuthM5Recv S)
    (hm : Env.get env (h₁.wk mst) = authM5StateToVal sSt.mst)
    (hmeta : Env.get env (h₂.wk metaV) = m5SlotMetaToVal cSlot mkSeedChal sSt)
    (hNotHalt : sSt.halted = false)
    (hBase : p.hstDec.base = sSt.mst.hyb.base)
    (hTagHst : p.tag.hstDec = p.hstDec)
    (hLists : AuthM5ListsBounded K_on K_ro K_ro sSt.mst)
    (hNB : sSt.nonB2RootKeys.length ≤ K_ro)
    (hBorn : sSt.bornKeys.length ≤ K_on)
    (hSeed : sSt.targetMkSeed? = none) :
    (bindV (liftPrimComp (C := msgKeyPrfOracle)
        (evalSlotRecvSchedPreKC K_on K_ro mst metaV (.zero : Var (preparedM5RecvTy :: .opt preparedM5RecvTy :: Δ) _)))
      fun pre? =>
      caseOptV (v pre?)
        (.ret (.pair (.pair aNone (v mst)) (smUpd (v metaV) (halted := .bool true)))) fun pre =>
      letV (.fst (v pre)) fun schedRes =>
      letV (.fst (.snd (v pre))) fun meta' =>
      letV (.snd (.snd (v pre))) fun targetDk? =>
      bindV (caseOptV (v targetDk?) (.ret (.bool false)) fun dk =>
          evalSlotTargetForgedChalKC (v dk) (v (.zero : Var (preparedM5RecvTy :: .opt preparedM5RecvTy :: Δ) _)))
        fun fS =>
      letV (pmrTag (v (.zero : Var (preparedM5RecvTy :: .opt preparedM5RecvTy :: Δ) _))) fun tag =>
      bindV (liftPrimComp (C := msgKeyPrfOracle) (finishAuthM5RecvKC false S K_on tag (v schedRes))) fun fin =>
      .ret (.pair (v fin) (smUpd (v meta') (forged := boolOr (smForged (v meta')) (v fS))))).eval
      (.cons (preparedM5RecvToVal p) (@Env.cons _ _ (.opt preparedM5RecvTy) (some (preparedM5RecvToVal p)) env)) =
      slotResToVal cSlot mkSeedChal <$>
        toDslMk (evalAuthM5SlotHaltRecvScheduleChal cSlot sSt p >>= fun res? =>
          match res? with
          | none => pure (.noneResp, { sSt with halted := true })
          | some (schedRes, nonB2', born', tk', ms', mkc', fS) =>
            _root_.SignalPqxdh.Security.embedPrim (p.tag.finishPrim false schedRes) >>= fun (resp, mst') =>
            pure (resp, {
              mst := mst', nonB2RootKeys := nonB2', bornKeys := born',
              targetKey? := tk', targetMkSeed? := ms', targetMkCache := mkc',
              halted := false, forgedSlot := sSt.forgedSlot || fS })) := by
  rw [← evalSlotRecvSchedPrePrim_bind_chal cSlot sSt p hSeed, bind_assoc, toDslMk_bind]
  simp only [bindV, caseOptV, Comp.eval, liftPrimComp_eval_dslMk]
  rw [evalSlotRecvSchedPreKC_eval K_on K_ro mst metaV (.zero : Var _ _) _ cSlot mkSeedChal sSt p
    (by simp [Env.get_succ, hm]) (by simp [Env.get_succ, hmeta]) rfl hBase
    hLists.irc_le hLists.roCache_le hLists.rootRoCache_le hNB hBorn]
  rw [secEmbedPrim_map, toDslMk_map, map_bind, bind_map_left]
  refine bind_congr fun pre? => ?_
  cases pre? with
  | none =>
    simp [slotRecvPreToVal, Expr.eval, hm, hmeta, aNone,
      authRespToVal, _root_.SignalPqxdh.LegacyCosted.authRenc, slotResToVal,
      m5SlotMetaToVal, v, Ext.step_wk, Ext.refl_wk]
  | some tup =>
    rcases tup with ⟨schedRes, nonB2', born', tk', targetDk?⟩
    simp only [slotRecvPreToVal, Option.map_some, letV, eval_letC, v, Ext.step_wk, Ext.refl_wk,
      Comp.eval, Expr.eval, Env.get_succ, Env.get_zero, bind_assoc, pure_bind, toDslMk_bind]
    cases targetDk? with
    | none =>
      simp only [Option.map_none, pure_bind, toDslMk_pure, liftPrimComp_eval_dslMk]
      rw [finishAuthM5RecvKC_eval false S K_on _ _ _ p.tag schedRes
        (by simp [preparedM5RecvToVal])
        (by simp [Expr.eval, Env.get_succ])
        (by rw [hTagHst, hBase]; exact hLists.principals_le)
        (by rw [hTagHst, hBase]; exact hLists.opkEntries_le)
        (by rw [hTagHst, hBase]; exact hLists.sentOPKEvents_le)
        (by rw [hTagHst, hBase]; exact hLists.sentNoOPKEvents_le)]
      rw [secEmbedPrim_map, toDslMk_map, map_bind, bind_map_left]
      refine bind_congr fun ⟨resp, mst'⟩ => ?_
      simp [Expr.eval, Env.get_succ, Env.get_zero, boolOr_eval,
        smForged, slotResToVal, m5SlotMetaToVal, hNotHalt]
    | some dk =>
      simp only [Option.map_some]
      rw [evalSlotTargetForgedChalKC_eval _ _ _ dk p rfl
        (by simp [Expr.eval, Env.get_succ])]
      change (toDslMk (evalSlotTargetForgedChal dk p) >>= _) = _
      rw [map_bind]
      refine bind_congr fun fS => ?_
      simp only [liftPrimComp_eval_dslMk]
      rw [finishAuthM5RecvKC_eval false S K_on _ _ _ p.tag schedRes
        (by simp [preparedM5RecvToVal])
        (by simp [Expr.eval, Env.get_succ])
        (by rw [hTagHst, hBase]; exact hLists.principals_le)
        (by rw [hTagHst, hBase]; exact hLists.opkEntries_le)
        (by rw [hTagHst, hBase]; exact hLists.sentOPKEvents_le)
        (by rw [hTagHst, hBase]; exact hLists.sentNoOPKEvents_le)]
      rw [secEmbedPrim_map, toDslMk_map, map_bind, bind_map_left]
      refine bind_congr fun ⟨resp, mst'⟩ => ?_
      simp [Expr.eval, Env.get_succ, Env.get_zero, boolOr_eval,
        smForged, slotResToVal, m5SlotMetaToVal, hNotHalt]

theorem m5SlotRecvPrimKC_eval_opk (S : Setup) (K_on K_ro : ℕ)
    {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (metaV : Var Γ₂ m5SlotMetaTy) (x : Var Γ₃ recvQTy)
    [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] [h₃ : Ext Γ₃ Δ]
    (env : Env Δ) (cSlot : ℕ) (mkSeedChal : Bytes) (sSt : AuthM5SlotState S)
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (msg : PreKeyMsg)
    (hm : Env.get env (h₁.wk mst) = authM5StateToVal sSt.mst)
    (hmeta : Env.get env (h₂.wk metaV) = m5SlotMetaToVal cSlot mkSeedChal sSt)
    (hx : Env.get env (h₃.wk x) = (k.val, (j.val, (o.val, preKeyMsgToVal msg))))
    (hNotHalt : sSt.halted = false)
    (hLists : AuthM5ListsBounded K_on K_ro K_ro sSt.mst)
    (hNB : sSt.nonB2RootKeys.length ≤ K_ro)
    (hBorn : sSt.bornKeys.length ≤ K_on)
    (hSeed : sSt.targetKey?.isSome = true → sSt.targetMkSeed? = some mkSeedChal) :
    (m5SlotRecvPrimKC S K_on K_ro true mst metaV x (Δ := Δ)).eval env =
      slotResToVal cSlot mkSeedChal <$>
        prfCkRecvStepPrim S cSlot mkSeedChal (.recvOPK k j o msg) sSt := by
  unfold m5SlotRecvPrimKC prfCkRecvStepPrim
  simp only [hNotHalt, Bool.false_eq_true, ↓reduceIte, bindV, caseOptV, Comp.eval]
  rw [prepareAuthM5RecvKC_eval_opk false S K_on mst x env sSt.mst k j o msg hm hx hLists]
  rw [map_bind, bind_map_left]
  refine bind_congr_of_forall_mem_support _ fun p? hp? => ?_
  cases p? with
  | none =>
    simp [Expr.eval, Env.get_succ, hm, hmeta, aNone, authRespToVal,
      _root_.SignalPqxdh.LegacyCosted.authRenc, slotResToVal, v, Ext.step_wk, Ext.refl_wk]
  | some p =>
    obtain ⟨hBase, hTagHst, _, _, _, _⟩ := prepareAuthM5RecvOPKPrim_props false k j o msg sSt.mst hp?
    exact m5SlotRecvPrimKC_tail_eval K_on K_ro mst metaV env cSlot mkSeedChal sSt p
      hm hmeta hNotHalt hBase hTagHst hLists hNB hBorn hSeed

theorem m5SlotRecvPrimKC_eval_noOpk (S : Setup) (K_on K_ro : ℕ)
    {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (metaV : Var Γ₂ m5SlotMetaTy) (x : Var Γ₃ recvQTy)
    [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] [h₃ : Ext Γ₃ Δ]
    (env : Env Δ) (cSlot : ℕ) (mkSeedChal : Bytes) (sSt : AuthM5SlotState S)
    (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk) (msg : PreKeyMsg)
    (hm : Env.get env (h₁.wk mst) = authM5StateToVal sSt.mst)
    (hmeta : Env.get env (h₂.wk metaV) = m5SlotMetaToVal cSlot mkSeedChal sSt)
    (hx : Env.get env (h₃.wk x) = (k.val, (j.val, (l.val, preKeyMsgToVal msg))))
    (hNotHalt : sSt.halted = false)
    (hLists : AuthM5ListsBounded K_on K_ro K_ro sSt.mst)
    (hNB : sSt.nonB2RootKeys.length ≤ K_ro)
    (hBorn : sSt.bornKeys.length ≤ K_on)
    (hSeed : sSt.targetKey?.isSome = true → sSt.targetMkSeed? = some mkSeedChal) :
    (m5SlotRecvPrimKC S K_on K_ro false mst metaV x (Δ := Δ)).eval env =
      slotResToVal cSlot mkSeedChal <$>
        prfCkRecvStepPrim S cSlot mkSeedChal (.recvNoOPK k j l msg) sSt := by
  unfold m5SlotRecvPrimKC prfCkRecvStepPrim
  simp only [hNotHalt, Bool.false_eq_true, ↓reduceIte, bindV, caseOptV, Comp.eval]
  rw [prepareAuthM5RecvKC_eval_noOpk false S K_on mst x env sSt.mst k j l msg hm hx hLists]
  rw [map_bind, bind_map_left]
  refine bind_congr_of_forall_mem_support _ fun p? hp? => ?_
  cases p? with
  | none =>
    simp [Expr.eval, Env.get_succ, hm, hmeta, aNone, authRespToVal,
      _root_.SignalPqxdh.LegacyCosted.authRenc, slotResToVal, v, Ext.step_wk, Ext.refl_wk]
  | some p =>
    obtain ⟨hBase, hTagHst, _, _, _, _⟩ := prepareAuthM5RecvNoOPKPrim_props false k j l msg sSt.mst hp?
    exact m5SlotRecvPrimKC_tail_eval K_on K_ro mst metaV env cSlot mkSeedChal sSt p
      hm hmeta hNotHalt hBase hTagHst hLists hNB hBorn hSeed

theorem m5SlotRecvChalKC_eval_opk (S : Setup) (K_on K_ro : ℕ)
    {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (metaV : Var Γ₂ m5SlotMetaTy) (x : Var Γ₃ recvQTy)
    [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] [h₃ : Ext Γ₃ Δ]
    (env : Env Δ) (cSlot : ℕ) (mkSeedChal : Bytes) (sSt : AuthM5SlotState S)
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (msg : PreKeyMsg)
    (hm : Env.get env (h₁.wk mst) = authM5StateToVal sSt.mst)
    (hmeta : Env.get env (h₂.wk metaV) = m5SlotMetaToVal cSlot mkSeedChal sSt)
    (hx : Env.get env (h₃.wk x) = (k.val, (j.val, (o.val, preKeyMsgToVal msg))))
    (hNotHalt : sSt.halted = false)
    (hLists : AuthM5ListsBounded K_on K_ro K_ro sSt.mst)
    (hNB : sSt.nonB2RootKeys.length ≤ K_ro)
    (hBorn : sSt.bornKeys.length ≤ K_on)
    (hSeed : sSt.targetMkSeed? = none) :
    (m5SlotRecvChalKC S K_on K_ro true mst metaV x (Δ := Δ)).eval env =
      slotResToVal cSlot mkSeedChal <$>
        prfMkRecvStepChal S cSlot (.recvOPK k j o msg) sSt := by
  change (m5SlotRecvChalKC S K_on K_ro true mst metaV x (Δ := Δ)).eval env =
    slotResToVal cSlot mkSeedChal <$>
      toDslMk (prfMkRecvStepChal S cSlot (.recvOPK k j o msg) sSt)
  unfold m5SlotRecvChalKC prfMkRecvStepChal
  simp only [hNotHalt, Bool.false_eq_true, ↓reduceIte, toDslMk_bind]
  rw [bindV, Comp.eval, liftPrimComp_eval_dslMk]
  rw [prepareAuthM5RecvKC_eval_opk false S K_on mst x env sSt.mst k j o msg hm hx hLists]
  rw [secEmbedPrim_map, toDslMk_map, map_bind, bind_map_left]
  refine bind_congr_of_forall_mem_support _ fun p? hp? => ?_
  have hp?' : p? ∈ support (prepareAuthM5RecvOPKPrim false S k j o msg sSt.mst) :=
    mem_support_secEmbedPrim _ hp?
  cases p? with
  | none =>
    simp [caseOptV, Comp.eval, Expr.eval, Env.get_succ, hm, hmeta, aNone, authRespToVal,
      _root_.SignalPqxdh.LegacyCosted.authRenc, slotResToVal, v, Ext.step_wk, Ext.refl_wk]
  | some p =>
    obtain ⟨hBase, hTagHst, _, _, _, _⟩ := prepareAuthM5RecvOPKPrim_props false k j o msg sSt.mst hp?'
    simp only [caseOptV, Comp.eval, Expr.eval, v, Ext.refl_wk, Env.get_zero, Option.map_some]
    exact m5SlotRecvChalKC_tail_eval K_on K_ro mst metaV env cSlot mkSeedChal sSt p
      hm hmeta hNotHalt hBase hTagHst hLists hNB hBorn hSeed

theorem m5SlotRecvChalKC_eval_noOpk (S : Setup) (K_on K_ro : ℕ)
    {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (metaV : Var Γ₂ m5SlotMetaTy) (x : Var Γ₃ recvQTy)
    [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] [h₃ : Ext Γ₃ Δ]
    (env : Env Δ) (cSlot : ℕ) (mkSeedChal : Bytes) (sSt : AuthM5SlotState S)
    (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk) (msg : PreKeyMsg)
    (hm : Env.get env (h₁.wk mst) = authM5StateToVal sSt.mst)
    (hmeta : Env.get env (h₂.wk metaV) = m5SlotMetaToVal cSlot mkSeedChal sSt)
    (hx : Env.get env (h₃.wk x) = (k.val, (j.val, (l.val, preKeyMsgToVal msg))))
    (hNotHalt : sSt.halted = false)
    (hLists : AuthM5ListsBounded K_on K_ro K_ro sSt.mst)
    (hNB : sSt.nonB2RootKeys.length ≤ K_ro)
    (hBorn : sSt.bornKeys.length ≤ K_on)
    (hSeed : sSt.targetMkSeed? = none) :
    (m5SlotRecvChalKC S K_on K_ro false mst metaV x (Δ := Δ)).eval env =
      slotResToVal cSlot mkSeedChal <$>
        prfMkRecvStepChal S cSlot (.recvNoOPK k j l msg) sSt := by
  change (m5SlotRecvChalKC S K_on K_ro false mst metaV x (Δ := Δ)).eval env =
    slotResToVal cSlot mkSeedChal <$>
      toDslMk (prfMkRecvStepChal S cSlot (.recvNoOPK k j l msg) sSt)
  unfold m5SlotRecvChalKC prfMkRecvStepChal
  simp only [hNotHalt, Bool.false_eq_true, ↓reduceIte, toDslMk_bind]
  rw [bindV, Comp.eval, liftPrimComp_eval_dslMk]
  rw [prepareAuthM5RecvKC_eval_noOpk false S K_on mst x env sSt.mst k j l msg hm hx hLists]
  rw [secEmbedPrim_map, toDslMk_map, map_bind, bind_map_left]
  refine bind_congr_of_forall_mem_support _ fun p? hp? => ?_
  have hp?' : p? ∈ support (prepareAuthM5RecvNoOPKPrim false S k j l msg sSt.mst) :=
    mem_support_secEmbedPrim _ hp?
  cases p? with
  | none =>
    simp [caseOptV, Comp.eval, Expr.eval, Env.get_succ, hm, hmeta, aNone, authRespToVal,
      _root_.SignalPqxdh.LegacyCosted.authRenc, slotResToVal, v, Ext.step_wk, Ext.refl_wk]
  | some p =>
    obtain ⟨hBase, hTagHst, _, _, _, _⟩ := prepareAuthM5RecvNoOPKPrim_props false k j l msg sSt.mst hp?'
    simp only [caseOptV, Comp.eval, Expr.eval, v, Ext.refl_wk, Env.get_zero, Option.map_some]
    exact m5SlotRecvChalKC_tail_eval K_on K_ro mst metaV env cSlot mkSeedChal sSt p
      hm hmeta hNotHalt hBase hTagHst hLists hNB hBorn hSeed

/-! ## Section 4: Support & Invariant Preservation Lemmas -/

theorem evalRootKdfRoPure_mem_or (rrc : List ((Bytes × Bytes) × (Bytes × Bytes))) (rk dh : Bytes)
    {p : (Bytes × Bytes) × List ((Bytes × Bytes) × (Bytes × Bytes))}
    (hp : p ∈ support (evalRootKdfRoPure rrc rk dh)) :
    ∀ e ∈ p.2, e ∈ rrc ∨ e.1 = (rk, dh) := by
  rcases evalRootKdfRoPure_cacheStep rrc rk dh hp with hEq | ⟨k, v, _, hEq⟩
  · intro e he; exact Or.inl (hEq ▸ he)
  · unfold evalRootKdfRoPure at hp
    cases hF : rrc.find? (fun (k, _) => k == (rk, dh)) with
    | some _ =>
      rw [hF, support_pure, Set.mem_singleton_iff] at hp; subst hp
      intro e he; exact Or.inl he
    | none =>
      rw [hF] at hp
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
      rcases hp with ⟨_, _, _, _, rfl⟩
      intro e he
      rcases List.mem_cons.mp he with rfl | he'
      · exact Or.inr rfl
      · exact Or.inl he'

theorem prepareAuthM5SendPrim_rootRo_tracked {S : Setup} (checkAuth idealFreshAead : Bool)
    (sid : SessionId S) (u : Fin S.N_id) (bu : PreKeyBundleInput) (m0 m1 : Bytes)
    (mst : AuthM5State S) {p : PreparedAuthM5Send S}
    (hp : some p ∈ support (prepareAuthM5SendPrim checkAuth idealFreshAead S sid u bu m0 m1 mst)) :
    ∀ e ∈ p.rootRoCache', e ∈ mst.hyb.base.rootRoCache ∨
      (p.isIdealSend = false ∧ e.1.1 = p.drKey.rootKey) := by
  unfold prepareAuthM5SendPrim at hp; dsimp only at hp
  by_cases hG1 : (checkAuth && mst.hyb.base.hasWonAuth) = true
  · simp only [hG1, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hp; cases hp
  simp only [hG1, Bool.false_eq_true, ↓reduceIte] at hp
  by_cases hG2 : (m0.length != m1.length) = true
  · simp only [hG2, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hp; cases hp
  simp only [hG2, Bool.false_eq_true, ↓reduceIte] at hp
  by_cases hG3 : mst.hyb.base.usedSendSessions.contains sid = true
  · simp only [hG3, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hp; cases hp
  simp only [hG3, Bool.false_eq_true, ↓reduceIte] at hp
  cases hP : mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
  | none => simp [hP] at hp
  | some up =>
    rw [hP] at hp; dsimp only at hp
    rw [mem_support_bind_iff] at hp; rcases hp with ⟨peer?, _, hp⟩
    cases peer? <;> dsimp only at hp
    all_goals
      split at hp
      · rw [support_pure, Set.mem_singleton_iff] at hp; cases hp
      · rw [mem_support_bind_iff] at hp; rcases hp with ⟨koskOk, _, hp⟩
        split at hp
        · rw [support_pure, Set.mem_singleton_iff] at hp; cases hp
        · simp only [mem_support_bind_iff] at hp
          rcases hp with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hp⟩
          split at hp
          · rw [support_pure, Set.mem_singleton_iff] at hp; cases hp
          · rw [mem_support_bind_iff] at hp; rcases hp with ⟨enc?, _, hp⟩
            cases enc? with
            | none => rw [support_pure, Set.mem_singleton_iff] at hp; cases hp
            | some ssCt =>
              simp only [mem_support_bind_iff] at hp
              rcases hp with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _,
                drPair, _, _, _, dhR, _, rkPair, hrkPair, hp⟩
              rw [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hp
              subst hp; dsimp only
              unfold sampleSendRkPrim at hrkPair
              split_ifs at hrkPair with hId
              · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hrkPair
                rcases hrkPair with ⟨_, _, _, _, rfl⟩
                intro e he; exact Or.inl he
              · have hMem := evalRootKdfRoPure_mem_or mst.hyb.base.rootRoCache drPair.1.rootKey dhR
                  (mem_support_simulateQ _ _ hrkPair)
                intro e he
                rcases hMem e he with he' | hEq
                · exact Or.inl he'
                · exact Or.inr ⟨Bool.eq_false_iff.mpr hId, congrArg Prod.fst hEq⟩

theorem finishUnifSendPrim_slot_props {S : Setup} {nOn nRo nRoot : ℕ}
    (p : PreparedAuthM5Send S) (sSt : AuthM5SlotState S)
    (hB : AuthM5ListsBounded nOn nRo nRoot sSt.mst)
    (hRoS : CacheStepAtMostOne sSt.mst.hyb.base.roCache p.roCache')
    (hRtS : CacheStepAtMostOne sSt.mst.hyb.base.rootRoCache p.rootRoCache')
    (hTr : ∀ e ∈ sSt.mst.hyb.base.rootRoCache,
      e.1.1 ∈ sSt.nonB2RootKeys ∨ (Sum.inr e.1 : BKey S) ∈ sSt.bornKeys)
    (hPTr : ∀ e ∈ p.rootRoCache', e ∈ sSt.mst.hyb.base.rootRoCache ∨
      (p.isIdealSend = false ∧ e.1.1 = p.drKey.rootKey))
    {r : AuthResponse × AuthM5State S × List Bytes}
    (hr : r ∈ support (finishUnifSendPrim p sSt.mst sSt.nonB2RootKeys)) :
    AuthM5ListsBounded (nOn + 1) (nRo + 1) (nRoot + 1) r.2.1 ∧
    CacheStepAtMostOne sSt.mst.hyb.base.roCache r.2.1.hyb.base.roCache ∧
    CacheStepAtMostOne sSt.mst.hyb.base.rootRoCache r.2.1.hyb.base.rootRoCache ∧
    r.2.2.length ≤ sSt.nonB2RootKeys.length + 1 ∧
    (∀ e ∈ r.2.1.hyb.base.rootRoCache, e.1.1 ∈ r.2.2 ∨ (Sum.inr e.1 : BKey S) ∈ sSt.bornKeys) := by
  obtain ⟨hB', hRo', hRt'⟩ :=
    finishUnifSendPrim_bounded p sSt.mst sSt.nonB2RootKeys hB hRoS hRtS hr
  have hTail : r.2.1.hyb.base.rootRoCache = p.rootRoCache' ∧
      r.2.2 = (if p.isIdealSend then sSt.nonB2RootKeys else p.drKey.rootKey :: sSt.nonB2RootKeys) := by
    unfold finishUnifSendPrim at hr; dsimp only at hr
    simp only [mem_support_bind_iff] at hr
    rcases hr with ⟨_, _, sp?, _, hr⟩
    cases sp? with
    | none =>
      rw [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨rfl, rfl⟩
    | some sp =>
      split_ifs at hr with hId
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
        rcases hr with ⟨_, _, _, _, _, _, rfl⟩
        exact ⟨by unfold finishAuthM5SendNoP; cases p.peerPrincipal?.isSome <;> rfl, by simp [hId]⟩
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
        rcases hr with ⟨_, _, _, _, rfl⟩
        exact ⟨by unfold finishAuthM5SendNoP; cases p.peerPrincipal?.isSome <;> rfl, by simp [hId]⟩
  refine ⟨hB', hRo', hRt', ?_, ?_⟩
  · rw [hTail.2]; split_ifs <;> simp
  · rw [hTail.1, hTail.2]
    intro e he
    rcases hPTr e he with hOld | ⟨hNotId, hRk⟩
    · rcases hTr e hOld with hInNB | hInBorn
      · left
        split_ifs
        · exact hInNB
        · exact List.mem_cons_of_mem _ hInNB
      · exact Or.inr hInBorn
    · left; simp [hNotId, hRk]

theorem stepAuthM5OtherPrim_online_caches_eq {S : Setup} (checkAuth : Bool)
    (q : AuthQuery S) (hOn : authSimPred S 0 q) (mst : AuthM5State S)
    {p : AuthResponse × AuthM5State S}
    (hp : p ∈ support (stepAuthM5OtherPrim checkAuth S q mst)) :
    p.2.hyb.base.roCache = mst.hyb.base.roCache ∧
    p.2.hyb.base.rootRoCache = mst.hyb.base.rootRoCache := by
  unfold stepAuthM5OtherPrim at hp
  dsimp only at hp
  split_ifs at hp
  · rw [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact ⟨rfl, rfl⟩
  · cases q with
    | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ | recvOPK _ _ _ _ | recvNoOPK _ _ _ _
    | revealDhSecrets =>
      rw [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact ⟨rfl, rfl⟩
    | roQuery _ | roRootQuery _ _ => exact False.elim hOn
    | initPrin u =>
      dsimp only at hp; split_ifs at hp
      · rw [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact ⟨rfl, rfl⟩
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
        rcases hp with ⟨_, _, _, _, _, _, _, _, rfl⟩; exact ⟨rfl, rfl⟩
    | corruptIK u =>
      dsimp only at hp
      cases hF : mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
      | none => simp [hF] at hp; subst hp; exact ⟨rfl, rfl⟩
      | some _ => simp [hF] at hp; subst hp; exact ⟨rfl, rfl⟩
    | genSPK u j =>
      dsimp only at hp; split_ifs at hp
      · rw [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact ⟨rfl, rfl⟩
      · cases hF : mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
        | none => simp [hF] at hp; subst hp; exact ⟨rfl, rfl⟩
        | some _ =>
          simp only [hF, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
          rcases hp with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩; exact ⟨rfl, rfl⟩
    | genOPK u j o =>
      dsimp only at hp; split_ifs at hp
      · rw [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact ⟨rfl, rfl⟩
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
        rcases hp with ⟨_, _, _, _, rfl⟩; exact ⟨rfl, rfl⟩
    | registerKey sk =>
      dsimp only at hp; split_ifs at hp
      · rw [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact ⟨rfl, rfl⟩
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
        rcases hp with ⟨_, _, _, _, rfl⟩; exact ⟨rfl, rfl⟩

theorem evalSlotRecvSchedPrePrim_slot_props {S : Setup} {nOn nRo nRoot : ℕ}
    (cSlot : ℕ) (sSt : AuthM5SlotState S) (p : PreparedAuthM5Recv S)
    (hBase : p.hstDec.base = sSt.mst.hyb.base)
    (hB : AuthM5ListsBounded nOn nRo nRoot sSt.mst)
    (hTr : ∀ e ∈ sSt.mst.hyb.base.rootRoCache,
      e.1.1 ∈ sSt.nonB2RootKeys ∨ (Sum.inr e.1 : BKey S) ∈ sSt.bornKeys)
    {schedRes : AuthM5RecvScheduleRes S} {nonB2' : List Bytes} {born' : List (BKey S)}
    {tk' : Option (BKey S)} {targetDk? : Option DRKey}
    (hr : some (schedRes, nonB2', born', tk', targetDk?) ∈
      support (evalSlotRecvSchedPrePrim cSlot sSt p)) :
    CacheStepAtMostOne sSt.mst.hyb.base.roCache schedRes.2.1 ∧
    CacheStepAtMostOne sSt.mst.hyb.base.rootRoCache schedRes.2.2.1 ∧
    schedRes.2.2.2.1.length ≤ nOn + 1 ∧
    schedRes.2.2.2.2.length ≤ nOn + 1 ∧
    nonB2'.length ≤ sSt.nonB2RootKeys.length + 1 ∧
    born'.length ≤ sSt.bornKeys.length + 1 ∧
    (∀ e ∈ schedRes.2.2.1, e.1.1 ∈ nonB2' ∨ (Sum.inr e.1 : BKey S) ∈ born') ∧
    (tk'.isSome = true → targetDk?.isSome = true ∨ sSt.targetKey?.isSome = true) := by
  unfold evalSlotRecvSchedPrePrim at hr
  dsimp only at hr
  rw [hBase] at hr
  cases hM : p.matchedSess? with
  | some s =>
    rw [hM] at hr; dsimp only at hr
    cases hEph : p.sameEph with
    | true =>
      rw [hEph] at hr; simp only [↓reduceIte, mem_support_bind_iff] at hr
      rcases hr with ⟨sp?, _, hr⟩
      cases sp? with
      | none =>
        rw [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hr
        rcases hr with ⟨rfl, rfl, rfl, rfl, rfl⟩
        exact ⟨Or.inl rfl, Or.inl rfl, Nat.le_succ_of_le hB.irc_le, Nat.le_succ_of_le hB.mkc_le,
          Nat.le_succ _, Nat.le_succ _, hTr, fun h => Or.inr h⟩
      | some sp =>
        rcases sp with ⟨_, _⟩; dsimp only at hr
        split_ifs at hr <;>
          (rw [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hr;
           rcases hr with ⟨rfl, rfl, rfl, rfl, rfl⟩;
           exact ⟨Or.inl rfl, Or.inl rfl, Nat.le_succ_of_le hB.irc_le, Nat.le_succ_of_le hB.mkc_le,
             Nat.le_succ _, Nat.le_succ _, hTr, fun h => Or.inr h⟩)
    | false =>
      rw [hEph] at hr; simp only [Bool.false_eq_true, ↓reduceIte] at hr
      split_ifs at hr with hBHit hTk hC
      · rw [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hr
        rcases hr with ⟨rfl, rfl, rfl, rfl, rfl⟩
        exact ⟨Or.inl rfl, Or.inl rfl, Nat.le_succ_of_le hB.irc_le, Nat.le_succ_of_le hB.mkc_le,
          Nat.le_succ _, Nat.le_succ _, hTr, fun _ => Or.inl rfl⟩
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff, Option.some.injEq] at hr
        rcases hr with ⟨rIrc, hrIrc, rfl, rfl, rfl, rfl, rfl⟩
        exact ⟨Or.inl rfl, Or.inl rfl,
          evalIdealRootCache_length_le _ _ _ hB.irc_le (mem_support_simulateQ _ _ hrIrc),
          Nat.le_succ_of_le hB.mkc_le, Nat.le_succ _, Nat.le_succ _, hTr, fun h => Or.inr h⟩
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff, Option.some.injEq] at hr
        rcases hr with ⟨r, _, rfl, rfl, rfl, rfl, rfl⟩
        exact ⟨Or.inl rfl, Or.inl rfl, Nat.succ_le_succ hB.irc_le, Nat.le_succ_of_le hB.mkc_le,
          Nat.le_succ _, le_refl _,
          fun e he => (hTr e he).elim Or.inl (fun h => Or.inr (List.mem_cons_of_mem _ h)),
          fun _ => Or.inl rfl⟩
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff, Option.some.injEq] at hr
        rcases hr with ⟨rIrc, hrIrc, rfl, rfl, rfl, rfl, rfl⟩
        exact ⟨Or.inl rfl, Or.inl rfl,
          evalIdealRootCache_length_le _ _ _ hB.irc_le (mem_support_simulateQ _ _ hrIrc),
          Nat.le_succ_of_le hB.mkc_le, Nat.le_succ _, le_refl _,
          fun e he => (hTr e he).elim Or.inl (fun h => Or.inr (List.mem_cons_of_mem _ h)),
          fun h => Or.inr h⟩
  | none =>
    rw [hM] at hr; dsimp only at hr
    rw [mem_support_bind_iff] at hr
    rcases hr with ⟨⟨drKey, roCache'⟩, hDr, hr⟩
    have hRoS := evalHkdfRoPure_cacheStep _ _ (mem_support_simulateQ _ _ hDr)
    cases hU : p.isUncorruptedHonestSender with
    | true =>
      rw [hU] at hr; simp only [↓reduceIte] at hr
      split_ifs at hr with hNBHit hBHit hTk hC
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff, Option.some.injEq] at hr
        rcases hr with ⟨rRk, hrRk, rfl, rfl, rfl, rfl, rfl⟩
        have hMem := evalRootKdfRoPure_mem_or _ _ _ (mem_support_simulateQ _ _ hrRk)
        refine ⟨hRoS, evalRootKdfRoPure_cacheStep _ _ _ (mem_support_simulateQ _ _ hrRk),
          Nat.le_succ_of_le hB.irc_le, Nat.le_succ_of_le hB.mkc_le,
          Nat.le_succ _, Nat.le_succ _, ?_, fun h => Or.inr h⟩
        intro e he
        rcases hMem e he with he' | hEq
        · exact hTr e he'
        · left; rw [congrArg Prod.fst hEq]; exact List.contains_iff_mem.mp hNBHit
      · rw [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hr
        rcases hr with ⟨rfl, rfl, rfl, rfl, rfl⟩
        exact ⟨hRoS, Or.inl rfl, Nat.le_succ_of_le hB.irc_le, Nat.le_succ_of_le hB.mkc_le,
          Nat.le_succ _, Nat.le_succ _, hTr, fun _ => Or.inl rfl⟩
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff, Option.some.injEq] at hr
        rcases hr with ⟨rRk, hrRk, rfl, rfl, rfl, rfl, rfl⟩
        have hMem := evalRootKdfRoPure_mem_or _ _ _ (mem_support_simulateQ _ _ hrRk)
        refine ⟨hRoS, evalRootKdfRoPure_cacheStep _ _ _ (mem_support_simulateQ _ _ hrRk),
          Nat.le_succ_of_le hB.irc_le, Nat.le_succ_of_le hB.mkc_le,
          Nat.le_succ _, Nat.le_succ _, ?_, fun h => Or.inr h⟩
        intro e he
        rcases hMem e he with he' | hEq
        · exact hTr e he'
        · right; rw [hEq]; exact List.contains_iff_mem.mp hBHit
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff, Option.some.injEq] at hr
        rcases hr with ⟨r, _, rfl, rfl, rfl, rfl, rfl⟩
        have hMiss : (sSt.mst.hyb.base.rootRoCache.find?
            (fun e => e.1 == (drKey.rootKey, p.dhRatchet))).isNone = true := by
          cases hF : sSt.mst.hyb.base.rootRoCache.find?
              (fun e => e.1 == (drKey.rootKey, p.dhRatchet)) with
          | none => rfl
          | some e =>
            have hIn := List.mem_of_find?_eq_some hF
            have hBeq := List.find?_some hF
            have hEq : e.1 = (drKey.rootKey, p.dhRatchet) := beq_iff_eq.mp hBeq
            have hEq1 : e.1.1 = drKey.rootKey := congrArg Prod.fst hEq
            rcases hTr e hIn with h1 | h2
            · exact False.elim (hNBHit (List.contains_iff_mem.mpr (hEq1 ▸ h1)))
            · exact False.elim (hBHit (List.contains_iff_mem.mpr (hEq ▸ h2)))
        refine ⟨hRoS, Or.inr ⟨(drKey.rootKey, p.dhRatchet), (r, []), hMiss, rfl⟩,
          Nat.le_succ_of_le hB.irc_le, Nat.le_succ_of_le hB.mkc_le,
          Nat.le_succ _, le_refl _, ?_, fun _ => Or.inl rfl⟩
        intro e he
        rcases List.mem_cons.mp he with rfl | he'
        · exact Or.inr (List.mem_cons_self ..)
        · exact (hTr e he').elim Or.inl (fun h => Or.inr (List.mem_cons_of_mem _ h))
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff, Option.some.injEq] at hr
        rcases hr with ⟨rRk, hrRk, rfl, rfl, rfl, rfl, rfl⟩
        have hMem := evalRootKdfRoPure_mem_or _ _ _ (mem_support_simulateQ _ _ hrRk)
        refine ⟨hRoS, evalRootKdfRoPure_cacheStep _ _ _ (mem_support_simulateQ _ _ hrRk),
          Nat.le_succ_of_le hB.irc_le, Nat.le_succ_of_le hB.mkc_le,
          Nat.le_succ _, le_refl _, ?_, fun h => Or.inr h⟩
        intro e he
        rcases hMem e he with he' | hEq
        · exact (hTr e he').elim Or.inl (fun h => Or.inr (List.mem_cons_of_mem _ h))
        · right; rw [hEq]; exact List.mem_cons_self ..
    | false =>
      rw [hU] at hr; simp only [Bool.false_eq_true, ↓reduceIte] at hr
      split_ifs at hr with hHalt
      · rw [support_pure, Set.mem_singleton_iff] at hr; cases hr
      · simp only [mem_support_bind_iff] at hr
        rcases hr with ⟨rRk, hrRk, _, _, _, _, sp?, _, hr⟩
        have hRtS := evalRootKdfRoPure_cacheStep _ _ _ (mem_support_simulateQ _ _ hrRk)
        have hMem := evalRootKdfRoPure_mem_or _ _ _ (mem_support_simulateQ _ _ hrRk)
        have hTr' : ∀ e ∈ rRk.2, e.1.1 ∈ drKey.rootKey :: sSt.nonB2RootKeys ∨
            (Sum.inr e.1 : BKey S) ∈ sSt.bornKeys := by
          intro e he
          rcases hMem e he with he' | hEq
          · exact (hTr e he').elim (fun h => Or.inl (List.mem_cons_of_mem _ h)) Or.inr
          · left; rw [congrArg Prod.fst hEq]; exact List.mem_cons_self ..
        cases sp? with
        | none =>
          rw [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hr
          rcases hr with ⟨rfl, rfl, rfl, rfl, rfl⟩
          exact ⟨hRoS, hRtS, Nat.le_succ_of_le hB.irc_le, Nat.le_succ_of_le hB.mkc_le,
            le_refl _, Nat.le_succ _, hTr', fun h => Or.inr h⟩
        | some sp =>
          simp only [mem_support_bind_iff] at hr
          rcases hr with ⟨_, _, dec?, _, hr⟩
          cases dec? with
          | none =>
            rw [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hr
            rcases hr with ⟨rfl, rfl, rfl, rfl, rfl⟩
            exact ⟨hRoS, hRtS, Nat.le_succ_of_le hB.irc_le, Nat.le_succ_of_le hB.mkc_le,
              le_refl _, Nat.le_succ _, hTr', fun h => Or.inr h⟩
          | some pt =>
            rw [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hr
            rcases hr with ⟨rfl, rfl, rfl, rfl, rfl⟩
            exact ⟨hRoS, hRtS, Nat.le_succ_of_le hB.irc_le, Nat.le_succ_of_le hB.mkc_le,
              le_refl _, Nat.le_succ _, hTr', fun h => Or.inr h⟩

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotSimBase
