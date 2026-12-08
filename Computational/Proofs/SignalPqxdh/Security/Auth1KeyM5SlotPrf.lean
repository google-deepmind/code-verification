/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5SlotBase -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5MkSend -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.SaltKey
import VCVio.EvalDist.Monad.Basic
import VCVio.OracleComp.EvalDist.Measure

/-!
# Audit M5: Recv-Side `PrfChainKey`, `PrfMsgKeys`, and Global MK-Table Sum Swap

Completes the recv-side PRF hops on top of `runAuthM5SlotHalt` (`Auth1KeyM5SlotBase.lean`):

- **Section 1 (`PrfChainKey` recv reduction):** `prfCkRecvReductionAuth1Key` and
  `sum_slotHalt_real_sub_idealCk_le`, switching the target slot's `mkSeed` from
  `P.chainKdfSeed ck` (`realCkSeedDist P`) to uniform `sampleBytes32`.
- **Section 2 (`PrfMsgKeys` recv reduction):** `prfMkRecvReductionAuth1Key` and
  `sum_slotHalt_idealCk_sub_idealMk_le`, switching the target slot's message keys
  `P.deriveMsgKeys mkSeed spqrSalt?` to lazy uniform `MessageKeys` indexed by
  `effectiveHkdfSaltBytes spqrSalt?`.
- **Section 3 (Unhalt + Global MK-Table Sum Swap):** `runAuthM5GlobalMk`, `runAuthM5MkBirth`,
  `evalDist_slotHalt_idealMk_eq_globalMk`, `evalDist_mkBirth_eq_globalMk`,
  `sum_slotHalt_idealMk_le_sum_mkBirth`, and the assembled bound `authM5_monB_unifSend_le`.
-/

public section

set_option autoImplicit false

open scoped ENNReal BigOperators
open OracleSpec OracleComp MeasureTheory
open SignalPqxdh SignalPqxdh.Security
open SignalPqxdh.Security.AuthSubHops1to3
open SignalPqxdh.Security.FgGapDh hiding primQ embedUnif embedPrim

namespace Proofs.SignalPqxdh.Security

/-! ## Section 0: Shared `AuthM5SlotState` caching and validity helpers -/

/-- Caches `P.pow8` in `advKeys` inside `AuthM5SlotState`. -/
@[expose] def cacheAuthAdvKeysSlot {S : Setup} (P : Primitives) (sSt : AuthM5SlotState S) :
    AuthM5SlotState S :=
  { sSt with mst := cacheAuthAdvKeysM5 P sSt.mst }

@[simp] theorem cacheAuthAdvKeysSlot_empty (S : Setup) (P : Primitives) (secb : Bool) :
    cacheAuthAdvKeysSlot P (AuthM5SlotState.empty S secb) = AuthM5SlotState.empty S secb := by
  simp [cacheAuthAdvKeysSlot, AuthM5SlotState.empty, cacheAuthAdvKeysM5, AuthM5State.empty,
    AuthHybridState.empty, AuthState.empty]

private theorem evalRootKdfRoPure_eq_orRo (P : Primitives) :
    AuthSubHops1to3.evalRootKdfRoPure = evalRootKdfOrRo true P := by
  funext c r d
  unfold AuthSubHops1to3.evalRootKdfRoPure evalRootKdfOrRo
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem evalHkdfRoPure_eq_orRo (P : Primitives) :
    AuthSubHops1to3.evalHkdfRoPure = evalHkdfOrRo true P := by
  funext c s
  unfold AuthSubHops1to3.evalHkdfRoPure evalHkdfOrRo
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem authM5RecvTag_mapHst_lengths {S : Setup} (P : Primitives)
    (tag : AuthM5RecvTag S) (hstDec : AuthHybridState S)
    (hTag : tag.hstDec = hstDec) (hVP : ValidAuthM5 S P { hyb := hstDec }) :
    let fH : AuthHybridState S → AuthHybridState S := fun h =>
      { h with base := { h.base with advKeys := h.base.advKeys.map (fun (_, pk) => (P.pow8 pk, pk)) } }
    (tag.mapHst fH).hstDec.base.principals.length ≤ S.N_dh ∧
    (tag.mapHst fH).hstDec.base.sentOPKEvents.length ≤ S.N_dh ∧
    (tag.mapHst fH).hstDec.base.sentNoOPKEvents.length ≤ S.N_dh := by
  intro fH
  have h1 : hstDec.base.principals.length ≤ S.N_dh := hVP.principals_le
  have h2 : hstDec.base.sentOPKEvents.length ≤ S.N_dh := le_trans hVP.sentOPK_le hVP.usedSend_le
  have h3 : hstDec.base.sentNoOPKEvents.length ≤ S.N_dh := le_trans hVP.sentNoOPK_le hVP.usedSend_le
  rw [← hTag] at h1 h2 h3
  cases tag <;> exact ⟨h1, h2, h3⟩

private theorem evalAuthM5SlotHaltRecvSchedule_valid {S : Setup} (P : Primitives)
    (mode : SlotTargetMode) (cSlot : Nat) (sSt : AuthM5SlotState S) (p : PreparedAuthM5Recv S)
    (hTag : p.tag.hstDec = p.hstDec) (hVP : ValidAuthM5 S P { hyb := p.hstDec }) :
    ∀ r? ∈ support (evalAuthM5SlotHaltRecvSchedule P mode cSlot sSt p),
      match r? with
      | none => True
      | some (schedRes, _, _, _, _, _, _) => ValidAuthM5 S P (p.tag.finishPure false P schedRes).2 := by
  intro r? hr?
  cases r? with
  | none => trivial
  | some r =>
    rcases r with ⟨schedRes, _, _, _, _, _, _⟩
    exact authM5RecvTag_finishPure_preserves_valid false P p.tag schedRes (by rw [hTag]; exact hVP)

theorem authM5SlotHaltStep_preserves_valid (mode : SlotTargetMode) (S : Setup) (P : Primitives)
    (cSlot : Nat) (q : AuthQuery S) (sSt : AuthM5SlotState S) (hV : ValidAuthM5 S P sSt.mst) :
    ∀ x ∈ support (authM5SlotHaltStep mode S P cSlot q sSt), ValidAuthM5 S P x.2.mst := by
  intro x hx
  unfold authM5SlotHaltStep at hx
  split at hx
  · simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact hV
  · have hSend : ∀ sid (_ : IsSendSessionId S sid) u bundle m0 m1,
        ∀ y ∈ support (prepareAuthM5SendPure false false P sid u bundle m0 m1 sSt.mst >>= fun p? =>
          match p? with
          | none => pure (.noneResp, sSt)
          | some p =>
            if !p.isIdealSend && isTargetB2RootKey sSt.targetKey? p.drKey.rootKey then
              pure (.noneResp, { sSt with halted := true })
            else
              finishUnifSendPure P p sSt.mst sSt.nonB2RootKeys >>= fun (resp, mst', nonB2') =>
              pure (resp, { sSt with mst := mst', nonB2RootKeys := nonB2' })),
          ValidAuthM5 S P y.2.mst := by
      intro sid hIs u bundle m0 m1 y hy
      rw [MonadAttach.mem_support_bind] at hy; rcases hy with ⟨p?, hp?, hy⟩
      cases p? with
      | none => simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy; exact hV
      | some p =>
        dsimp only at hy; split at hy
        · simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy; exact hV
        · simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hy
          rcases hy with ⟨r, hr, rfl⟩
          have ⟨hSid, hFresh⟩ := prepareAuthM5SendPure_notUsed false false P sid u bundle m0 m1 sSt.mst hp?
          rw [← hSid] at hFresh
          exact finishUnifSendPure_valid P p sSt.mst sSt.nonB2RootKeys hV (by rw [hSid]; exact hIs) hFresh r hr
    have hRecv : ∀ (p : PreparedAuthM5Recv S), p.tag.hstDec = p.hstDec → ValidAuthM5 S P { hyb := p.hstDec } →
        x ∈ support (evalAuthM5SlotHaltRecvSchedule P mode cSlot sSt p >>= fun res? =>
          match res? with
          | none => pure (AuthResponse.noneResp, { sSt with halted := true })
          | some (schedRes, nonB2', born', tk', ms', mkc', fS) =>
            let (resp, mst') := p.tag.finishPure false P schedRes
            pure (resp, ({
              mst := mst', nonB2RootKeys := nonB2', bornKeys := born',
              targetKey? := tk', targetMkSeed? := ms', targetMkCache := mkc',
              halted := false, forgedSlot := sSt.forgedSlot || fS } : AuthM5SlotState S))) →
        ValidAuthM5 S P x.2.mst := by
      intro p hTag hVP hq
      rw [MonadAttach.mem_support_bind] at hq; rcases hq with ⟨r?, hr?, hq⟩
      have hR := evalAuthM5SlotHaltRecvSchedule_valid P mode cSlot sSt p hTag hVP r? hr?
      cases r? with
      | none => simp only [support_pure, Set.mem_singleton_iff] at hq; subst hq; exact hV
      | some r => simp only [support_pure, Set.mem_singleton_iff] at hq; subst hq; exact hR
    cases q with
    | sendOPK u i bundle m0 m1 =>
      dsimp only at hx; split at hx
      · simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact hV
      · exact hSend (.sendOPK u i) trivial u bundle m0 m1 x hx
    | sendNoOPK u i bundle m0 m1 =>
      dsimp only at hx; split at hx
      · simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact hV
      · exact hSend (.sendNoOPK u i) trivial u bundle m0 m1 x hx
    | recvOPK k j o msg =>
      dsimp only at hx
      cases hp : prepareAuthM5RecvOPKPure false P k j o msg sSt.mst with
      | none => rw [hp] at hx; simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact hV
      | some p =>
        rw [hp] at hx; obtain ⟨hTag, hVP⟩ := prepareAuthM5RecvOPKPure_valid false P k j o msg sSt.mst hV hp
        exact hRecv p hTag hVP hx
    | recvNoOPK k j l msg =>
      dsimp only at hx
      cases hp : prepareAuthM5RecvNoOPKPure false P k j l msg sSt.mst with
      | none => rw [hp] at hx; simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact hV
      | some p =>
        rw [hp] at hx; obtain ⟨hTag, hVP⟩ := prepareAuthM5RecvNoOPKPure_valid false P k j l msg sSt.mst hV hp
        exact hRecv p hTag hVP hx
    | roRootQuery rk dh =>
      dsimp only at hx; split at hx
      · simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact hV
      · simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
        rcases hx with ⟨r, hr, rfl⟩
        exact authM5Step_other_preserves_valid .g4_fn false P (.roRootQuery rk dh) sSt.mst
          ⟨by simp [isAuthSendQuery], by simp [isAuthRecvQuery]⟩ hV r hr
    | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
    | roQuery _ | revealDhSecrets =>
      dsimp only at hx; simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
      rcases hx with ⟨r, hr, rfl⟩
      exact authM5Step_other_preserves_valid .g4_fn false P _ sSt.mst
        ⟨by simp [isAuthSendQuery], by simp [isAuthRecvQuery]⟩ hV r hr

private theorem isQueryBoundP_runWithChalStepM5_pred {ι ιC α St : Type}
    {QSpec : OracleSpec.{0, 0} ι} {CSpec : OracleSpec.{0, 0} ιC}
    (step : (q : ι) → St → OracleComp (PrimBaseSpec + CSpec) (QSpec.Range q × St))
    (pred : (unifSpec + QSpec).Domain → Prop) [DecidablePred pred]
    (hHit : ∀ q st, pred (.inr q) →
      OracleComp.IsQueryBoundP (step q st) (fun q => q.isRight = true) 1)
    (hMiss : ∀ q st, ¬ pred (.inr q) →
      OracleComp.IsQueryBoundP (step q st) (fun q => q.isRight = true) 0)
    (oa : OracleComp (unifSpec + QSpec) α) :
    ∀ (n : Nat), OracleComp.IsQueryBoundP oa pred n →
      ∀ st, OracleComp.IsQueryBoundP (runWithChalStepM5 step oa st)
        (fun q => q.isRight = true) n := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro n _ st; rw [runWithChalStepM5_pure]
    exact (OracleComp.isQueryBoundP_pure _ _ 0).mono (Nat.zero_le _)
  | query_bind q k ih =>
    intro n hq st
    rw [OracleComp.isQueryBoundP_query_bind_iff] at hq
    rcases hq with ⟨hFirst, hCont⟩
    rcases q with uq | gq
    · rw [runWithChalStepM5_query_bind_inl]
      by_cases hp : pred (.inl uq)
      · have hPos : 0 < n := hFirst.elim (fun h => False.elim (h hp)) id
        simp only [hp, ↓reduceIte] at hCont
        exact (isQueryBoundP_bind_le (n - 1) (isQueryBoundP_embedPrim_right (embedUnif _))
          (fun u => ih u (n - 1) (hCont u) st) (by omega))
      · simp only [hp, ↓reduceIte] at hCont
        exact isQueryBoundP_bind_le n (isQueryBoundP_embedPrim_right (embedUnif _))
          (fun u => ih u n (hCont u) st) (by omega)
    · rw [runWithChalStepM5_query_bind_inr]
      by_cases hp : pred (.inr gq)
      · have hPos : 0 < n := hFirst.elim (fun h => False.elim (h hp)) id
        simp only [hp, ↓reduceIte] at hCont
        exact isQueryBoundP_bind_le (n - 1) (hHit gq st hp)
          (fun x => ih x.1 (n - 1) (hCont x.1) x.2) (by omega)
      · simp only [hp, ↓reduceIte] at hCont
        exact isQueryBoundP_bind_le n (hMiss gq st hp)
          (fun x => ih x.1 n (hCont x.1) x.2) (by omega)

/-! ## Section 1: Recv-side `PrfChainKey` reduction (`prfCkRecvReductionAuth1Key`) -/

/-- Evaluates target-slot AEAD forgery over `PrimBaseSpec` given `mkSeed`. -/
@[expose] def evalSlotTargetForgedPrim {S : Setup} (mkSeed : Bytes) (drKey : DRKey)
    (p : PreparedAuthM5Recv S) : OracleComp PrimBaseSpec Bool :=
  primQ (.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg) >>= fun sp? =>
  match sp? with
  | none => pure false
  | some (_, spqrSalt?) =>
    primQ (.deriveMsgKeys mkSeed spqrSalt?) >>= fun mk =>
    primQ (.aeadDec mk p.ad p.msg.aeadCt) >>= fun dec? =>
    pure dec?.isSome

private theorem primBounded_evalSlotTargetForgedPrim {S : Setup} (mkSeed : Bytes) (drKey : DRKey)
    (p : PreparedAuthM5Recv S) :
    PrimBounded (evalSlotTargetForgedPrim mkSeed drKey p) 3 := by
  unfold evalSlotTargetForgedPrim
  refine primBounded_bind_le 2 (primBounded_primQ _) (fun sp? => ?_) (by omega)
  cases sp? with
  | none => exact (primBounded_pure' : PrimBounded _ 0).mono (by omega)
  | some sp =>
    rcases sp with ⟨_, spqrSalt?⟩; dsimp only
    refine primBounded_bind_le 1 (primBounded_primQ _) (fun _ => ?_) (by omega)
    exact primBounded_bind_le 0 (primBounded_primQ _) (fun _ => primBounded_pure') (by omega)

private theorem evalSlotTargetForgedPrim_mk {S : Setup} (mkSeed : Bytes) (drKey : DRKey)
    (kE : PrincipalEntry) (bE : SpkBundleEntry) (opkPk? : Option Bytes) (sec dhR ad : Bytes)
    (msg : PreKeyMsg) (isU : Bool) (m? : Option (IdealAuthSession S)) (sE : Bool)
    (h1 : AuthHybridState S) (t1 : AuthM5RecvTag S) (h2 : AuthHybridState S) (t2 : AuthM5RecvTag S) :
    evalSlotTargetForgedPrim mkSeed drKey ⟨kE, bE, opkPk?, sec, dhR, ad, msg, isU, m?, sE, h1, t1⟩ =
    evalSlotTargetForgedPrim mkSeed drKey ⟨kE, bE, opkPk?, sec, dhR, ad, msg, isU, m?, sE, h2, t2⟩ := by
  simp only [evalSlotTargetForgedPrim]; congr 1; funext sp?; cases sp? <;> rfl

private theorem simulateQ_evalSlotTargetForgedPrim {S : Setup} (P : Primitives)
    (mkSeed mkSeedChal : Bytes) (drKey : DRKey) (p : PreparedAuthM5Recv S)
    (mkSeed? : Option Bytes) (hEq : mkSeed?.getD [] = mkSeed)
    (mkCache : List (List.Vector UInt8 32 × MessageKeys)) :
    (·, mkCache) <$> simulateQ (primBaseImpl P) (evalSlotTargetForgedPrim mkSeed drKey p) =
      evalSlotTargetForged P (.eagerMkSeed mkSeedChal) drKey p mkSeed? mkCache := by
  unfold evalSlotTargetForgedPrim evalSlotTargetForged
  rw [simulateQ_bind, simulateQ_primQ_spqrInitRecv_m5, pure_bind]
  cases P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
  | none => simp
  | some sp =>
    rcases sp with ⟨_, spqrSalt?⟩; dsimp only
    rw [simulateQ_bind, simulateQ_primQ_deriveMsgKeys_m5, pure_bind,
      simulateQ_bind, simulateQ_primQ_aeadDec_m5, pure_bind, simulateQ_pure, map_pure, hEq]

/-- `PrimBaseSpec` receive schedule for `prfCkRecvStepPrim`. -/
@[expose] def evalAuthM5SlotHaltRecvSchedulePrim {S : Setup} (cSlot : Nat) (mkSeedChal : Bytes)
    (sSt : AuthM5SlotState S) (p : PreparedAuthM5Recv S) :
    OracleComp PrimBaseSpec (Option (AuthM5RecvScheduleRes S × List Bytes × List (BKey S) ×
      Option (BKey S) × Option Bytes × List (List.Vector UInt8 32 × MessageKeys) × Bool)) :=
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
          sSt.nonB2RootKeys, sSt.bornKeys, sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, false))
      | some (_, spqrSalt?) =>
        if sameSaltKey spqrSalt? s.spqrSalt? && p.ad == s.ad && p.msg.aeadCt == s.aeadCt then
          pure (some ((some (drKey, s.rk1, s.ck1_1, s.msgPlain),
            st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
            sSt.nonB2RootKeys, sSt.bornKeys, sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, false))
        else
          pure (some ((none, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
            sSt.nonB2RootKeys, sSt.bornKeys, sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, false))
    else
      let bk : BKey S := .inl (s.sid, p.dhRatchet)
      if sSt.bornKeys.contains bk then
        if sSt.targetKey? == some bk then
          evalSlotTargetForgedPrim (sSt.targetMkSeed?.getD []) drKey p >>= fun fS =>
          pure (some ((none, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
            sSt.nonB2RootKeys, sSt.bornKeys, sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, fS))
        else
          embedUnif (evalIdealRootCache mst.idealRootCache s.sid p.dhRatchet) >>= fun (_, irc') =>
          pure (some ((none, st.roCache, st.rootRoCache, irc', mst.mkSaltCache),
            sSt.nonB2RootKeys, sSt.bornKeys, sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, false))
      else
        let bornKeys' := bk :: sSt.bornKeys
        if sSt.bornKeys.length == cSlot then
          embedUnif sampleBytes32 >>= fun r =>
          let irc' := ((s.sid, p.dhRatchet), (r, [])) :: mst.idealRootCache
          evalSlotTargetForgedPrim mkSeedChal drKey p >>= fun fS =>
          pure (some ((none, st.roCache, st.rootRoCache, irc', mst.mkSaltCache),
            sSt.nonB2RootKeys, bornKeys', some bk, some mkSeedChal, sSt.targetMkCache, fS))
        else
          embedUnif (evalIdealRootCache mst.idealRootCache s.sid p.dhRatchet) >>= fun (_, irc') =>
          pure (some ((none, st.roCache, st.rootRoCache, irc', mst.mkSaltCache),
            sSt.nonB2RootKeys, bornKeys', sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, false))
  | none =>
    embedUnif (AuthSubHops1to3.evalHkdfRoPure st.roCache p.secrets) >>= fun (drKey, roCache') =>
    if p.isUncorruptedHonestSender then
      if sSt.nonB2RootKeys.contains drKey.rootKey then
        embedUnif (AuthSubHops1to3.evalRootKdfRoPure st.rootRoCache drKey.rootKey p.dhRatchet) >>= fun (_, rootRoCache') =>
        pure (some ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
          sSt.nonB2RootKeys, sSt.bornKeys, sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, false))
      else
        let bk : BKey S := .inr (drKey.rootKey, p.dhRatchet)
        if sSt.bornKeys.contains bk then
          if sSt.targetKey? == some bk then
            evalSlotTargetForgedPrim (sSt.targetMkSeed?.getD []) drKey p >>= fun fS =>
            pure (some ((none, roCache', st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
              sSt.nonB2RootKeys, sSt.bornKeys, sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, fS))
          else
            embedUnif (AuthSubHops1to3.evalRootKdfRoPure st.rootRoCache drKey.rootKey p.dhRatchet) >>= fun (_, rootRoCache') =>
            pure (some ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
              sSt.nonB2RootKeys, sSt.bornKeys, sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, false))
        else
          let bornKeys' := bk :: sSt.bornKeys
          if sSt.bornKeys.length == cSlot then
            embedUnif sampleBytes32 >>= fun r =>
            let rootRoCache' := ((drKey.rootKey, p.dhRatchet), (r, [])) :: st.rootRoCache
            evalSlotTargetForgedPrim mkSeedChal drKey p >>= fun fS =>
            pure (some ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
              sSt.nonB2RootKeys, bornKeys', some bk, some mkSeedChal, sSt.targetMkCache, fS))
          else
            embedUnif (AuthSubHops1to3.evalRootKdfRoPure st.rootRoCache drKey.rootKey p.dhRatchet) >>= fun (_, rootRoCache') =>
            pure (some ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
              sSt.nonB2RootKeys, bornKeys', sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, false))
    else
      if isTargetB2RootKey sSt.targetKey? drKey.rootKey then
        pure none
      else
        embedUnif (AuthSubHops1to3.evalRootKdfRoPure st.rootRoCache drKey.rootKey p.dhRatchet) >>= fun ((rk1, ck1_0), rootRoCache') =>
        let nonB2' := drKey.rootKey :: sSt.nonB2RootKeys
        primQ (.chainKdfSeed ck1_0) >>= fun (mkSeed : Bytes) =>
        primQ (.chainKdfNext ck1_0) >>= fun (ck1_1 : Bytes) =>
        primQ (.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg) >>= fun (sp? : Option (Bytes × Option Bytes)) =>
        match sp? with
        | none =>
          pure (some ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
            nonB2', sSt.bornKeys, sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, false))
        | some (_, spqrSalt?) =>
          primQ (.deriveMsgKeys mkSeed spqrSalt?) >>= fun (mk : MessageKeys) =>
          primQ (.aeadDec mk p.ad p.msg.aeadCt) >>= fun (dec? : Option Bytes) =>
          match dec? with
          | none =>
            pure (some ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
              nonB2', sSt.bornKeys, sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, false))
          | some pt =>
            pure (some ((some (drKey, rk1, ck1_1, pt),
              roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
              nonB2', sSt.bornKeys, sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, false))

private theorem primBounded_evalAuthM5SlotHaltRecvSchedulePrim {S : Setup} (cSlot : Nat)
    (mkSeedChal : Bytes) (sSt : AuthM5SlotState S) (p : PreparedAuthM5Recv S) :
    PrimBounded (evalAuthM5SlotHaltRecvSchedulePrim cSlot mkSeedChal sSt p) 5 := by
  have hUnif : ∀ {α β : Type} (u : ProbComp α) (k : α → β), PrimBounded (embedUnif u >>= fun x => pure (k x)) 5 :=
    fun _ _ => primBounded_bind_le 0 (primBounded_embedUnif _ 0) (fun _ => primBounded_pure') (by omega)
  have hSlot : ∀ {α : Type} (ms : Bytes) (drKey : DRKey) (k : Bool → α),
      PrimBounded (evalSlotTargetForgedPrim ms drKey p >>= fun fS => pure (k fS)) 5 :=
    fun _ _ _ => primBounded_bind_le 0 (primBounded_evalSlotTargetForgedPrim _ _ _) (fun _ => primBounded_pure') (by omega)
  have hBirth : ∀ {α : Type} (drKey : DRKey) (k : Bytes → Bool → α),
      PrimBounded (embedUnif sampleBytes32 >>= fun r => evalSlotTargetForgedPrim mkSeedChal drKey p >>= fun fS => pure
          (k r fS)) 5 :=
    fun _ _ => primBounded_bind_le 3 (primBounded_embedUnif _ 0) (fun _ =>
      primBounded_bind_le 0 (primBounded_evalSlotTargetForgedPrim _ _ _) (fun _ => primBounded_pure') (by omega)) (by omega)
  unfold evalAuthM5SlotHaltRecvSchedulePrim; dsimp only
  cases p.matchedSess? with
  | some s =>
    dsimp only; cases p.sameEph
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split <;> split
      · exact hSlot _ _ _
      · exact hUnif _ _
      · exact hBirth _ _
      · exact hUnif _ _
    · simp only [↓reduceIte]
      refine primBounded_bind_le 0 (primBounded_primQ _) (fun sp? => ?_) (by omega)
      cases sp? with
      | none => exact primBounded_pure'
      | some sp => rcases sp with ⟨_, _⟩; dsimp only; split_ifs <;> exact primBounded_pure'
  | none =>
    dsimp only
    refine primBounded_bind_le 5 (primBounded_embedUnif _ 0) (fun ⟨drKey, roCache'⟩ => ?_) (by omega)
    cases p.isUncorruptedHonestSender
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · exact (primBounded_pure' : PrimBounded _ 0).mono (by omega)
      · refine primBounded_bind_le 5 (primBounded_embedUnif _ 0) (fun ⟨⟨_, _⟩, _⟩ => ?_) (by omega)
        refine primBounded_bind_le 4 (primBounded_primQ _) (fun _ =>
          primBounded_bind_le 3 (primBounded_primQ _) (fun _ =>
          primBounded_bind_le 2 (primBounded_primQ _) (fun sp? => ?_) (by omega)) (by omega)) (by omega)
        cases sp? with
        | none => exact (primBounded_pure' : PrimBounded _ 0).mono (by omega)
        | some _ =>
          refine primBounded_bind_le 1 (primBounded_primQ _) (fun _ =>
            primBounded_bind_le 0 (primBounded_primQ _) (fun r => by cases r <;> exact primBounded_pure') (by omega)) (by omega)
    · simp only [↓reduceIte]
      split
      · exact hUnif _ _
      · split <;> split
        · exact hSlot _ _ _
        · exact hUnif _ _
        · exact hBirth _ _
        · exact hUnif _ _

private theorem simulateQ_evalAuthM5SlotHaltRecvSchedulePrim {S : Setup} (P : Primitives)
    (cSlot : Nat) (mkSeedChal : Bytes) (sSt : AuthM5SlotState S) (p : PreparedAuthM5Recv S) :
    let fH : AuthHybridState S → AuthHybridState S := fun h =>
      { h with base := { h.base with advKeys := h.base.advKeys.map (fun (_, pk) => (P.pow8 pk, pk)) } }
    let pC : PreparedAuthM5Recv S := { p with hstDec := fH p.hstDec, tag := p.tag.mapHst fH }
    simulateQ (primBaseImpl P)
      (evalAuthM5SlotHaltRecvSchedulePrim cSlot mkSeedChal (cacheAuthAdvKeysSlot P sSt) pC) =
    evalAuthM5SlotHaltRecvSchedule P (.eagerMkSeed mkSeedChal) cSlot sSt p := by
  intro fH pC
  rcases p with ⟨kE, bE, opkPk?, sec, dhR, ad, msg, isU, matched?, sameEph, hstDec, tag⟩
  have hForg : ∀ (drKey : DRKey) (ms : Bytes) (ms? : Option Bytes) (_ : ms?.getD [] = ms),
      (·, sSt.targetMkCache) <$> simulateQ (primBaseImpl P)
        (evalSlotTargetForgedPrim ms drKey ⟨kE, bE, opkPk?, sec, dhR, ad, msg, isU, matched?, sameEph, fH hstDec,
            tag.mapHst fH⟩) =
      evalSlotTargetForged P (.eagerMkSeed mkSeedChal) drKey
        ⟨kE, bE, opkPk?, sec, dhR, ad, msg, isU, matched?, sameEph, hstDec, tag⟩ ms? sSt.targetMkCache :=
    fun drKey ms ms? hEq => by
      rw [evalSlotTargetForgedPrim_mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ hstDec tag]
      exact simulateQ_evalSlotTargetForgedPrim P ms mkSeedChal drKey _ ms? hEq sSt.targetMkCache
  unfold evalAuthM5SlotHaltRecvSchedulePrim evalAuthM5SlotHaltRecvSchedule
  dsimp only [pC, fH, cacheAuthAdvKeysSlot, cacheAuthAdvKeysM5]
  cases matched? with
  | some s =>
    dsimp only; cases sameEph
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hC : sSt.bornKeys.contains (.inl (s.sid, dhR)) = true
      · simp only [hC, ↓reduceIte]
        by_cases hT : (sSt.targetKey? == some (.inl (s.sid, dhR))) = true
        · simp only [hT, ↓reduceIte, simulateQ_bind, simulateQ_pure]
          rw [← hForg s.drKey _ sSt.targetMkSeed? rfl, bind_map_left]
        · simp only [hT, Bool.false_eq_true, ↓reduceIte, simulateQ_bind, simulateQ_embedUnif, simulateQ_pure]
      · simp only [hC, Bool.false_eq_true, ↓reduceIte]
        by_cases hL : (sSt.bornKeys.length == cSlot) = true
        · simp only [hL, ↓reduceIte, sampleSlotBirthMkSeed, simulateQ_bind, simulateQ_embedUnif, simulateQ_pure,
              pure_bind]
          refine bind_congr fun r => ?_; rw [← hForg s.drKey mkSeedChal (some mkSeedChal) rfl, bind_map_left]
        · simp only [hL, Bool.false_eq_true, ↓reduceIte, simulateQ_bind, simulateQ_embedUnif, simulateQ_pure]
    · simp only [↓reduceIte]; rw [simulateQ_bind, simulateQ_primQ_spqrInitRecv_m5, pure_bind]
      cases P.spqrInitRecv s.drKey.pqrKey msg.pqRatchetMsg with
      | none => rfl | some _ => dsimp only; split_ifs <;> rfl
  | none =>
    dsimp only
    rw [evalHkdfRoPure_eq_orRo P, evalRootKdfRoPure_eq_orRo P, simulateQ_bind, simulateQ_embedUnif]
    refine bind_congr fun ⟨drKey, roCache'⟩ => ?_
    cases isU
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hK : isTargetB2RootKey sSt.targetKey? drKey.rootKey = true
      · simp only [hK, ↓reduceIte, simulateQ_pure]
      · simp only [hK, Bool.false_eq_true, ↓reduceIte, simulateQ_bind, simulateQ_embedUnif]
        refine bind_congr fun ⟨⟨rk1, ck1_0⟩, rootRoCache'⟩ => ?_
        rw [simulateQ_primQ_chainKdfSeed_m5, pure_bind, simulateQ_primQ_chainKdfNext_m5, pure_bind,
          simulateQ_primQ_spqrInitRecv_m5, pure_bind]
        cases P.spqrInitRecv drKey.pqrKey msg.pqRatchetMsg with
        | none => rfl
        | some sp =>
          rcases sp with ⟨_, spqrSalt?⟩
          dsimp only; rw [simulateQ_bind, simulateQ_primQ_deriveMsgKeys_m5, pure_bind,
            simulateQ_bind, simulateQ_primQ_aeadDec_m5, pure_bind]
          cases P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?) ad msg.aeadCt <;> rfl
    · simp only [↓reduceIte]
      by_cases hNon : sSt.nonB2RootKeys.contains drKey.rootKey = true
      · simp only [hNon, ↓reduceIte, simulateQ_bind, simulateQ_embedUnif, simulateQ_pure]
      · simp only [hNon, Bool.false_eq_true, ↓reduceIte]
        by_cases hC : sSt.bornKeys.contains (.inr (drKey.rootKey, dhR)) = true
        · simp only [hC, ↓reduceIte]
          by_cases hT : (sSt.targetKey? == some (.inr (drKey.rootKey, dhR))) = true
          · simp only [hT, ↓reduceIte, simulateQ_bind, simulateQ_pure]
            rw [← hForg drKey _ sSt.targetMkSeed? rfl, bind_map_left]
          · simp only [hT, Bool.false_eq_true, ↓reduceIte, simulateQ_bind, simulateQ_embedUnif, simulateQ_pure]
        · simp only [hC, Bool.false_eq_true, ↓reduceIte]
          by_cases hL : (sSt.bornKeys.length == cSlot) = true
          · simp only [hL, ↓reduceIte, sampleSlotBirthMkSeed, simulateQ_bind, simulateQ_embedUnif, simulateQ_pure,
                pure_bind]
            refine bind_congr fun r => ?_; rw [← hForg drKey mkSeedChal (some mkSeedChal) rfl, bind_map_left]
          · simp only [hL, Bool.false_eq_true, ↓reduceIte, simulateQ_bind, simulateQ_embedUnif, simulateQ_pure]

/-- Per-query `PrimBaseSpec` step of `prfCkRecvReductionAuth1Key`. -/
@[expose] def prfCkRecvStepPrim (S : Setup) (cSlot : Nat) (mkSeedChal : Bytes)
    (q : AuthQuery S) (sSt : AuthM5SlotState S) :
    OracleComp PrimBaseSpec (AuthResponse × AuthM5SlotState S) :=
  if sSt.halted then pure (.noneResp, sSt)
  else match q with
  | .sendOPK u i bundle m0 m1 =>
    if bundle.opkB?.isNone then pure (.noneResp, sSt)
    else
      prepareAuthM5SendPrim false false S (.sendOPK u i) u bundle m0 m1 sSt.mst >>= fun p? =>
      match p? with
      | none => pure (.noneResp, sSt)
      | some p =>
        if !p.isIdealSend && isTargetB2RootKey sSt.targetKey? p.drKey.rootKey then
          pure (.noneResp, { sSt with halted := true })
        else
          finishUnifSendPrim p sSt.mst sSt.nonB2RootKeys >>= fun (resp, mst', nonB2') =>
          pure (resp, { sSt with mst := mst', nonB2RootKeys := nonB2' })
  | .sendNoOPK u i bundle m0 m1 =>
    if bundle.opkB?.isSome then pure (.noneResp, sSt)
    else
      prepareAuthM5SendPrim false false S (.sendNoOPK u i) u bundle m0 m1 sSt.mst >>= fun p? =>
      match p? with
      | none => pure (.noneResp, sSt)
      | some p =>
        if !p.isIdealSend && isTargetB2RootKey sSt.targetKey? p.drKey.rootKey then
          pure (.noneResp, { sSt with halted := true })
        else
          finishUnifSendPrim p sSt.mst sSt.nonB2RootKeys >>= fun (resp, mst', nonB2') =>
          pure (resp, { sSt with mst := mst', nonB2RootKeys := nonB2' })
  | .recvOPK k j o msg =>
    prepareAuthM5RecvOPKPrim false S k j o msg sSt.mst >>= fun p? =>
    match p? with
    | none => pure (.noneResp, sSt)
    | some p =>
      evalAuthM5SlotHaltRecvSchedulePrim cSlot mkSeedChal sSt p >>= fun res? =>
      match res? with
      | none => pure (.noneResp, { sSt with halted := true })
      | some (schedRes, nonB2', born', tk', ms', mkc', fS) =>
        p.tag.finishPrim false schedRes >>= fun (resp, mst') =>
        pure (resp, {
          mst := mst', nonB2RootKeys := nonB2', bornKeys := born',
          targetKey? := tk', targetMkSeed? := ms', targetMkCache := mkc',
          halted := false, forgedSlot := sSt.forgedSlot || fS })
  | .recvNoOPK k j l msg =>
    prepareAuthM5RecvNoOPKPrim false S k j l msg sSt.mst >>= fun p? =>
    match p? with
    | none => pure (.noneResp, sSt)
    | some p =>
      evalAuthM5SlotHaltRecvSchedulePrim cSlot mkSeedChal sSt p >>= fun res? =>
      match res? with
      | none => pure (.noneResp, { sSt with halted := true })
      | some (schedRes, nonB2', born', tk', ms', mkc', fS) =>
        p.tag.finishPrim false schedRes >>= fun (resp, mst') =>
        pure (resp, {
          mst := mst', nonB2RootKeys := nonB2', bornKeys := born',
          targetKey? := tk', targetMkSeed? := ms', targetMkCache := mkc',
          halted := false, forgedSlot := sSt.forgedSlot || fS })
  | .roRootQuery rk dh =>
    if isTargetB2RootKey sSt.targetKey? rk then
      pure (.noneResp, { sSt with halted := true })
    else
      stepAuthM5OtherPrim false S (.roRootQuery rk dh) sSt.mst >>= fun (resp, mst') =>
      pure (resp, { sSt with mst := mst', nonB2RootKeys := rk :: sSt.nonB2RootKeys })
  | q_other =>
    stepAuthM5OtherPrim false S q_other sSt.mst >>= fun (resp, mst') =>
    pure (resp, { sSt with mst := mst' })

private theorem primBounded_prfCkRecvStepPrim (S : Setup) (cSlot : Nat) (mkSeedChal : Bytes)
    (q : AuthQuery S) (sSt : AuthM5SlotState S) :
    PrimBounded (prfCkRecvStepPrim S cSlot mkSeedChal q sSt) (S.N_dh * 26 + 18) := by
  have hRecvCont : ∀ (p? : Option (PreparedAuthM5Recv S)),
      PrimBounded (match p? with
        | none => pure (AuthResponse.noneResp, sSt)
        | some p => evalAuthM5SlotHaltRecvSchedulePrim cSlot mkSeedChal sSt p >>= fun res? =>
          match res? with
          | none => pure (.noneResp, { sSt with halted := true })
          | some (schedRes, nonB2', born', tk', ms', mkc', fS) =>
            p.tag.finishPrim false schedRes >>= fun (resp, mst') =>
            pure (resp, ({
              mst := mst', nonB2RootKeys := nonB2', bornKeys := born',
              targetKey? := tk', targetMkSeed? := ms', targetMkCache := mkc',
              halted := false, forgedSlot := sSt.forgedSlot || fS } : AuthM5SlotState S))) (S.N_dh * 12 + 5) := by
    intro p?; cases p? with
    | none => exact primBounded_pure'
    | some p =>
      refine primBounded_bind_le (S.N_dh * 12) (primBounded_evalAuthM5SlotHaltRecvSchedulePrim cSlot mkSeedChal sSt p)
        (fun res? => ?_) (by omega)
      cases res? with
      | none => exact primBounded_pure'
      | some r =>
        rcases r with ⟨schedRes, _, _, _, _, _, _⟩
        exact primBounded_bind_le 0 (primBounded_authM5RecvTag_finishPrim false p.tag schedRes)
          (fun _ => primBounded_pure') (by omega)
  unfold prfCkRecvStepPrim
  split; · exact primBounded_pure'
  cases q with
  | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
    dsimp only; split; · exact primBounded_pure'
    refine primBounded_bind_le 5
      (primBounded_prepareAuthM5SendPrim false false S _ u bundle m0 m1 sSt.mst) (fun p? => ?_) (by omega)
    cases p? with
    | none => exact primBounded_pure'
    | some p =>
      dsimp only; split; · exact primBounded_pure'
      exact primBounded_bind_le 0 (primBounded_finishUnifSendPrim p sSt.mst sSt.nonB2RootKeys)
        (fun _ => primBounded_pure') (by omega)
  | recvOPK k j o msg =>
    exact primBounded_bind_le (S.N_dh * 12 + 5)
      (primBounded_prepareAuthM5RecvOPKPrim false S k j o msg sSt.mst) hRecvCont (by omega)
  | recvNoOPK k j l msg =>
    exact primBounded_bind_le (S.N_dh * 12 + 5)
      (primBounded_prepareAuthM5RecvNoOPKPrim false S k j l msg sSt.mst) hRecvCont (by omega)
  | roRootQuery rk dh =>
    dsimp only; split; · exact primBounded_pure'
    exact primBounded_bind_le 0 (primBounded_stepAuthM5OtherPrim false S (.roRootQuery rk dh) sSt.mst)
      (fun _ => primBounded_pure') (by omega)
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
  | roQuery _ | revealDhSecrets =>
    exact primBounded_bind_le 0 (primBounded_stepAuthM5OtherPrim false S _ sSt.mst)
      (fun _ => primBounded_pure') (by omega)

/-- Recv-side `PrfChainKey` reduction for Branch-B slots (`q_prf = 1`). -/
@[expose] def prfCkRecvReductionAuth1Key (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) : PrfCkAdv where
  dist := fun mkSeedChal _ck1_1Chal => do
    let cSlot ← embedUnif (sampleIndexRange S.N_recv_tot)
    let secb ← embedUnif ($ᵗ Bool)
    let (_, finalSt) ← runWithPrimStepM5
      (prfCkRecvStepPrim S cSlot mkSeedChal) A.1.run (AuthM5SlotState.empty S secb)
    pure finalSt.forgedSlot
  q_prf := 1
  q_prim := primQueryBudget S b

theorem prfCkRecvReductionAuth1Key_bounded (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    (prfCkRecvReductionAuth1Key S b A).Bounded := by
  intro mkSeedChal ck1_1Chal
  change PrimBounded ((prfCkRecvReductionAuth1Key S b A).dist mkSeedChal ck1_1Chal) (primQueryBudget S b)
  unfold prfCkRecvReductionAuth1Key; dsimp only
  refine primBounded_bind_le (primQueryBudget S b) (primBounded_embedUnif _ 0) (fun cSlot => ?_) (by omega)
  refine primBounded_bind_le (primQueryBudget S b) (primBounded_embedUnif _ 0) (fun secb => ?_) (by omega)
  exact primBounded_bind_le 0
    (primBounded_runWithPrimStepM5 (prfCkRecvStepPrim S cSlot mkSeedChal)
      (S.N_dh * 26 + 18) (primBounded_prfCkRecvStepPrim S cSlot mkSeedChal)
      A.1.run b.q_total A.2.2.2.2.2.1 (AuthM5SlotState.empty S secb))
    (fun _ => primBounded_pure') (by have := primQueryBudget_ge_m5 S b; omega)

private theorem simulateQ_prfCkRecvStepPrim (S : Setup) (P : Primitives) (cSlot : Nat)
    (mkSeedChal : Bytes) (q : AuthQuery S) (sSt : AuthM5SlotState S)
    (hV : ValidAuthM5 S P sSt.mst) :
    simulateQ (primBaseImpl P)
      (prfCkRecvStepPrim S cSlot mkSeedChal q (cacheAuthAdvKeysSlot P sSt)) =
    Prod.map id (cacheAuthAdvKeysSlot P) <$>
      authM5SlotHaltStep (.eagerMkSeed mkSeedChal) S P cSlot q sSt := by
  unfold prfCkRecvStepPrim authM5SlotHaltStep
  have hVC : ValidAuthM5 S P (cacheAuthAdvKeysM5 P sSt.mst) :=
    ⟨hV.validEc, hV.sess_le, hV.ideal_le, hV.sentOPK_le, hV.sentNoOPK_le, hV.validKem⟩
  have hAdvC : ValidAdvKeysPow8 P (cacheAuthAdvKeysM5 P sSt.mst).hyb.base.advKeys :=
    validAdvKeysPow8_cacheAuthAdvKeysM5 P sSt.mst
  have hRecvCont : ∀ (p : PreparedAuthM5Recv S), p.tag.hstDec = p.hstDec → ValidAuthM5 S P { hyb := p.hstDec } →
      let fH : AuthHybridState S → AuthHybridState S := fun h =>
        { h with base := { h.base with advKeys := h.base.advKeys.map (fun (_, pk) => (P.pow8 pk, pk)) } }
      let pC : PreparedAuthM5Recv S := { p with hstDec := fH p.hstDec, tag := p.tag.mapHst fH }
      simulateQ (primBaseImpl P)
        (evalAuthM5SlotHaltRecvSchedulePrim cSlot mkSeedChal (cacheAuthAdvKeysSlot P sSt) pC >>= fun res? =>
          match res? with
          | none => pure (.noneResp, { cacheAuthAdvKeysSlot P sSt with halted := true })
          | some (schedRes, nonB2', born', tk', ms', mkc', fS) =>
            pC.tag.finishPrim false schedRes >>= fun (resp, mst') =>
            pure (resp, ({
              mst := mst', nonB2RootKeys := nonB2', bornKeys := born',
              targetKey? := tk', targetMkSeed? := ms', targetMkCache := mkc',
              halted := false, forgedSlot := sSt.forgedSlot || fS } : AuthM5SlotState S))) =
      Prod.map id (cacheAuthAdvKeysSlot P) <$>
        (evalAuthM5SlotHaltRecvSchedule P (.eagerMkSeed mkSeedChal) cSlot sSt p >>= fun res? =>
          match res? with
          | none => pure (.noneResp, { sSt with halted := true })
          | some (schedRes, nonB2', born', tk', ms', mkc', fS) =>
            let (resp, mst') := p.tag.finishPure false P schedRes
            pure (resp, ({
              mst := mst', nonB2RootKeys := nonB2', bornKeys := born',
              targetKey? := tk', targetMkSeed? := ms', targetMkCache := mkc',
              halted := false, forgedSlot := sSt.forgedSlot || fS } : AuthM5SlotState S))) := by
    intro p hTag hVP fH pC
    rw [simulateQ_bind, simulateQ_evalAuthM5SlotHaltRecvSchedulePrim P cSlot mkSeedChal sSt p, map_bind]
    refine bind_congr fun res? => ?_
    cases res? with
    | none => simp [cacheAuthAdvKeysSlot]
    | some r =>
      rcases r with ⟨schedRes, nonB2', born', tk', ms', mkc', fS⟩
      obtain ⟨hP', hS1', hS2'⟩ := authM5RecvTag_mapHst_lengths P p.tag p.hstDec hTag hVP
      rw [simulateQ_bind, simulateQ_authM5RecvTag_finishPrim false P _ schedRes hP' hS1' hS2',
        pure_bind, simulateQ_pure, authM5RecvTag_finishPure_cache false P p.tag schedRes]
      simp [cacheAuthAdvKeysSlot]
  by_cases hH : sSt.halted = true
  · simp [cacheAuthAdvKeysSlot, hH]
  · rw [ite_eq_right (by simpa [cacheAuthAdvKeysSlot] using hH), ite_eq_right hH]
    cases q with
    | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
      dsimp only; split
      · simp [cacheAuthAdvKeysSlot]
      · simp only [cacheAuthAdvKeysSlot]
        rw [simulateQ_bind,
          simulateQ_prepareAuthM5SendPrim false false S P _ u bundle m0 m1 (cacheAuthAdvKeysM5 P sSt.mst) hVC hAdvC,
          prepareAuthM5SendPure_cache false false P _ u bundle m0 m1 sSt.mst, map_bind]
        refine bind_congr fun p? => ?_
        cases p? with
        | none => simp [cacheAuthAdvKeysSlot]
        | some p =>
          dsimp only
          by_cases hK : (!p.isIdealSend && isTargetB2RootKey sSt.targetKey? p.drKey.rootKey) = true
          · simp [hK, cacheAuthAdvKeysSlot]
          · simp only [hK, Bool.false_eq_true, ↓reduceIte, simulateQ_bind, simulateQ_finishUnifSendPrim,
              finishUnifSendPure_cache, bind_map_left, map_bind]
            refine bind_congr fun _ => by simp [cacheAuthAdvKeysSlot]
    | recvOPK k j o msg =>
      dsimp only
      rw [simulateQ_bind, show (cacheAuthAdvKeysSlot P sSt).mst = cacheAuthAdvKeysM5 P sSt.mst from rfl,
        simulateQ_prepareAuthM5RecvOPKPrim false S P k j o msg (cacheAuthAdvKeysM5 P sSt.mst) hVC hAdvC,
        pure_bind, prepareAuthM5RecvOPKPure_cache false P k j o msg sSt.mst]
      cases hp : prepareAuthM5RecvOPKPure false P k j o msg sSt.mst with
      | none => simp [cacheAuthAdvKeysSlot]
      | some p =>
        obtain ⟨hTag, hVP⟩ := prepareAuthM5RecvOPKPure_valid false P k j o msg sSt.mst hV hp
        exact hRecvCont p hTag hVP
    | recvNoOPK k j l msg =>
      dsimp only
      rw [simulateQ_bind, show (cacheAuthAdvKeysSlot P sSt).mst = cacheAuthAdvKeysM5 P sSt.mst from rfl,
        simulateQ_prepareAuthM5RecvNoOPKPrim false S P k j l msg (cacheAuthAdvKeysM5 P sSt.mst) hVC hAdvC,
        pure_bind, prepareAuthM5RecvNoOPKPure_cache false P k j l msg sSt.mst]
      cases hp : prepareAuthM5RecvNoOPKPure false P k j l msg sSt.mst with
      | none => simp [cacheAuthAdvKeysSlot]
      | some p =>
        obtain ⟨hTag, hVP⟩ := prepareAuthM5RecvNoOPKPure_valid false P k j l msg sSt.mst hV hp
        exact hRecvCont p hTag hVP
    | roRootQuery rk dh =>
      dsimp only [cacheAuthAdvKeysSlot]
      by_cases hK : isTargetB2RootKey sSt.targetKey? rk = true
      · simp [hK, cacheAuthAdvKeysSlot]
      · simp only [hK, Bool.false_eq_true, ↓reduceIte, simulateQ_bind, map_bind]
        rw [simulateQ_stepAuthM5OtherPrim false P .g4_fn (.roRootQuery rk dh) sSt.mst
            ⟨by simp [isAuthSendQuery], by simp [isAuthRecvQuery]⟩, bind_map_left]
        refine bind_congr fun _ => by simp [cacheAuthAdvKeysSlot]
    | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
    | roQuery _ | revealDhSecrets =>
      dsimp only [cacheAuthAdvKeysSlot]
      rw [simulateQ_bind, simulateQ_stepAuthM5OtherPrim false P .g4_fn _ sSt.mst
          ⟨by simp [isAuthSendQuery], by simp [isAuthRecvQuery]⟩, bind_map_left, map_bind]
      refine bind_congr fun _ => by simp [cacheAuthAdvKeysSlot]

private theorem simulateQ_prfCkRecvReduction_dist (S : Setup) (P : Primitives) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) (mkSeedChal ck1_1Chal : Bytes) :
    𝒟[simulateQ (primBaseImpl P) ((prfCkRecvReductionAuth1Key S b A).dist mkSeedChal ck1_1Chal)] =
      𝒟[sampleIndexRange S.N_recv_tot >>= fun cSlot =>
          runAuthM5SlotHalt (.eagerMkSeed mkSeedChal) S P A.1 cSlot] := by
  unfold prfCkRecvReductionAuth1Key runAuthM5SlotHalt; dsimp only
  rw [simulateQ_bind, simulateQ_embedUnif]
  apply OracleComp.evalDist_bind_congr_of_support; intro cSlot _
  rw [simulateQ_bind, simulateQ_embedUnif]
  apply OracleComp.evalDist_bind_congr_of_support ($ᵗ Bool); intro secb _
  rw [simulateQ_bind, simulateQ_runWithPrimStepM5 P (prfCkRecvStepPrim S cSlot mkSeedChal)]
  simp only [simulateQ_pure]
  have hProj := evalDist_proj_inv_obs_m5
    (proj := cacheAuthAdvKeysSlot P)
    (Inv := fun sSt : AuthM5SlotState S => ValidAuthM5 S P sSt.mst)
    (impl1 := fun q => StateT.mk (authM5SlotHaltStep (.eagerMkSeed mkSeedChal) S P cSlot q))
    (impl2 := fun q => StateT.mk (fun s => simulateQ (primBaseImpl P) (prfCkRecvStepPrim S cSlot mkSeedChal q s)))
    (fun gq sSt hV => ⟨fun f => by
      simp only [StateT.run_mk, simulateQ_prfCkRecvStepPrim S P cSlot mkSeedChal gq sSt hV, bind_map_left]; rfl,
      authM5SlotHaltStep_preserves_valid (.eagerMkSeed mkSeedChal) S P cSlot gq sSt hV⟩)
    A.1.run (AuthM5SlotState.empty S secb) (validAuthM5_empty S P secb)
    (fun x => pure x.2.forgedSlot) (fun x => pure x.2.forgedSlot)
    (fun _ _ => rfl)
  simpa only [cacheAuthAdvKeysSlot_empty] using hProj

private theorem sum_sub_le_mul_of_div_abs (n : Nat) (hn : 0 < n) (a b : ℝ) :
    a - b ≤ (n : ℝ) * |a / (n : ℝ) - b / (n : ℝ)| := by
  have hNPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hMul := mul_le_mul_of_nonneg_left (le_abs_self (a / (n : ℝ) - b / (n : ℝ))) (le_of_lt hNPos)
  have hEq : (n : ℝ) * (a / (n : ℝ) - b / (n : ℝ)) = a - b := by field_simp [ne_of_gt hNPos]
  linarith

/-- **Recv-side `PrfChainKey` bound:** switches the target slot's `mkSeed` from `realCkSeedDist P`
    to uniform `sampleBytes32` across all `S.N_recv_tot` slots. -/
theorem sum_slotHalt_real_sub_idealCk_le (S : Setup) (P : Primitives) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    ∑ cSlot ∈ Finset.range S.N_recv_tot,
        (𝒟[runAuthM5SlotHalt (.sampleMkSeed (realCkSeedDist P)) S P A.1 cSlot] {true}).toReal -
      ∑ cSlot ∈ Finset.range S.N_recv_tot,
        (𝒟[runAuthM5SlotHalt (.sampleMkSeed sampleBytes32) S P A.1 cSlot] {true}).toReal ≤
      (S.N_recv_tot : ℝ) * (PrfChainKey P (prfCkRecvReductionAuth1Key S b A)).toReal := by
  by_cases hN : S.N_recv_tot = 0
  · simp [hN]
  · have hPos : 0 < S.N_recv_tot := Nat.pos_of_ne_zero hN
    let fBranch : Bool → ProbComp Bool := fun bit =>
      if bit then do
        let ck ← sampleBytes32
        simulateQ (primBaseImpl P)
          ((prfCkRecvReductionAuth1Key S b A).dist (P.chainKdfSeed ck) (P.chainKdfNext ck))
      else do
        let r1 ← sampleBytes32
        let r2 ← sampleBytes32
        simulateQ (primBaseImpl P) ((prfCkRecvReductionAuth1Key S b A).dist r1 r2)
    have hExp : PrfChainKey P (prfCkRecvReductionAuth1Key S b A) =
        𝒟[do let bit ← $ᵗ Bool; let b' ← fBranch bit; return (b' == bit)].boolBias := by
      unfold PrfChainKey prfCkExp; congr 1
      apply OracleComp.evalDist_bind_congr_of_support ($ᵗ Bool); intro bit _
      cases bit
      · simp only [fBranch, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
        rw [OracleComp.evalDist_bind_const sampleBytes32]
      · simp only [fBranch, ↓reduceIte, bind_assoc, pure_bind]
    have hTrue : 𝒟[fBranch true] =
        𝒟[sampleIndexRange S.N_recv_tot >>= fun cSlot =>
            runAuthM5SlotHalt (.sampleMkSeed (realCkSeedDist P)) S P A.1 cSlot] := by
      simp only [fBranch, ↓reduceIte]
      have h1 : 𝒟[sampleBytes32 >>= fun ck => simulateQ (primBaseImpl P)
            ((prfCkRecvReductionAuth1Key S b A).dist (P.chainKdfSeed ck) (P.chainKdfNext ck))] =
          𝒟[realCkSeedDist P >>= fun ms => sampleIndexRange S.N_recv_tot >>= fun cSlot =>
            runAuthM5SlotHalt (.eagerMkSeed ms) S P A.1 cSlot] := by
        unfold realCkSeedDist; simp only [bind_assoc, pure_bind]
        exact OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ (fun ck _ =>
          simulateQ_prfCkRecvReduction_dist S P b A (P.chainKdfSeed ck) (P.chainKdfNext ck))
      rw [h1, OracleComp.evalDist_bind_bind_swap (realCkSeedDist P) (sampleIndexRange S.N_recv_tot)]
      exact OracleComp.evalDist_bind_congr_of_support (sampleIndexRange S.N_recv_tot) _ _
        (fun cSlot _ => evalDist_slotEager_eq_slotHalt (realCkSeedDist P) S P A.1 cSlot)
    have hFalse : 𝒟[fBranch false] =
        𝒟[sampleIndexRange S.N_recv_tot >>= fun cSlot =>
            runAuthM5SlotHalt (.sampleMkSeed sampleBytes32) S P A.1 cSlot] := by
      simp only [fBranch, Bool.false_eq_true, ↓reduceIte]
      have h1 : 𝒟[sampleBytes32 >>= fun r1 => sampleBytes32 >>= fun r2 =>
            simulateQ (primBaseImpl P) ((prfCkRecvReductionAuth1Key S b A).dist r1 r2)] =
          𝒟[sampleBytes32 >>= fun r1 => sampleIndexRange S.N_recv_tot >>= fun cSlot =>
            runAuthM5SlotHalt (.eagerMkSeed r1) S P A.1 cSlot] := by
        apply OracleComp.evalDist_bind_congr_of_support sampleBytes32; intro r1 _
        rw [OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _
          (fun r2 _ => simulateQ_prfCkRecvReduction_dist S P b A r1 r2)]
        exact OracleComp.evalDist_bind_const sampleBytes32 _
      rw [h1, OracleComp.evalDist_bind_bind_swap sampleBytes32 (sampleIndexRange S.N_recv_tot)]
      exact OracleComp.evalDist_bind_congr_of_support (sampleIndexRange S.N_recv_tot) _ _
        (fun cSlot _ => evalDist_slotEager_eq_slotHalt sampleBytes32 S P A.1 cSlot)
    have hBias := evalDist_bool_coin_eq_abs_sub fBranch
    rw [hTrue, hFalse,
      evalDist_sampleIndexRange_bind_true S.N_recv_tot hPos,
      evalDist_sampleIndexRange_bind_true S.N_recv_tot hPos] at hBias
    rw [hExp, hBias]; exact sum_sub_le_mul_of_div_abs S.N_recv_tot hPos _ _

/-! ## Section 2: Recv-side `PrfMsgKeys` reduction (`prfMkRecvReductionAuth1Key`) -/

/-- Evaluates target-slot AEAD forgery using the `prfMsgKeysSpec` challenger oracle. -/
@[expose] def evalSlotTargetForgedChal {S : Setup} (drKey : DRKey) (p : PreparedAuthM5Recv S) :
    OracleComp (PrimBaseSpec + prfMsgKeysSpec) Bool :=
  embedPrim (primQ (.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg)) >>= fun sp? =>
  match sp? with
  | none => pure false
  | some (_, spqrSalt?) =>
    mkChalQ (effectiveHkdfSaltBytes spqrSalt?) >>= fun mk =>
    embedPrim (primQ (.aeadDec mk p.ad p.msg.aeadCt)) >>= fun dec? =>
    pure dec?.isSome

private theorem evalSlotTargetForgedChal_mk {S : Setup} (drKey : DRKey)
    (kE : PrincipalEntry) (bE : SpkBundleEntry) (opkPk? : Option Bytes) (sec dhR ad : Bytes)
    (msg : PreKeyMsg) (isU : Bool) (m? : Option (IdealAuthSession S)) (sE : Bool)
    (h1 : AuthHybridState S) (t1 : AuthM5RecvTag S) (h2 : AuthHybridState S) (t2 : AuthM5RecvTag S) :
    evalSlotTargetForgedChal drKey ⟨kE, bE, opkPk?, sec, dhR, ad, msg, isU, m?, sE, h1, t1⟩ =
    evalSlotTargetForgedChal drKey ⟨kE, bE, opkPk?, sec, dhR, ad, msg, isU, m?, sE, h2, t2⟩ := by
  simp only [evalSlotTargetForgedChal]; congr 1; funext sp?; cases sp? <;> rfl

private theorem isQueryBoundP_mkChalQ_prim (salt : List.Vector UInt8 32) :
    OracleComp.IsQueryBoundP (mkChalQ salt) (fun q => isPrimQuery q = true) 0 := by
  unfold mkChalQ
  change OracleComp.IsQueryBoundP
    (liftM (OracleSpec.query (spec := PrimBaseSpec + prfMsgKeysSpec) (Sum.inr (.derive salt))) >>= pure)
    (fun q => isPrimQuery q = true) 0
  rw [isQueryBoundP_query_bind_iff]
  exact ⟨Or.inl (by simp [isPrimQuery]), fun _ => OracleComp.isQueryBoundP_pure _ _ 0⟩

private theorem isQueryBoundP_mkChalQ_right (salt : List.Vector UInt8 32) :
    OracleComp.IsQueryBoundP (mkChalQ salt) (fun q => q.isRight = true) 1 := by
  unfold mkChalQ
  change OracleComp.IsQueryBoundP
    (liftM (OracleSpec.query (spec := PrimBaseSpec + prfMsgKeysSpec) (Sum.inr (.derive salt))) >>= pure)
    (fun q => Sum.isRight q = true) 1
  rw [isQueryBoundP_query_bind_iff]
  exact ⟨Or.inr (by omega), fun _ => OracleComp.isQueryBoundP_pure _ _ 0⟩

private theorem isQueryBoundP_evalSlotTargetForgedChal_prim {S : Setup} (drKey : DRKey)
    (p : PreparedAuthM5Recv S) :
    OracleComp.IsQueryBoundP (evalSlotTargetForgedChal drKey p)
      (fun q => isPrimQuery q = true) 2 := by
  unfold evalSlotTargetForgedChal
  refine isQueryBoundP_bind_le 1 (isQueryBoundP_embedPrim_prim (primBounded_primQ _)) (fun sp? => ?_) (by omega)
  cases sp? with
  | none => exact (OracleComp.isQueryBoundP_pure _ _ 0).mono (by omega)
  | some sp =>
    rcases sp with ⟨_, spqrSalt?⟩; dsimp only
    refine isQueryBoundP_bind_le 1 (isQueryBoundP_mkChalQ_prim _) (fun _ => ?_) (by omega)
    exact isQueryBoundP_bind_le 0 (isQueryBoundP_embedPrim_prim (primBounded_primQ _))
      (fun _ => OracleComp.isQueryBoundP_pure _ _ 0) (by omega)

private theorem isQueryBoundP_evalSlotTargetForgedChal_right {S : Setup} (drKey : DRKey)
    (p : PreparedAuthM5Recv S) :
    OracleComp.IsQueryBoundP (evalSlotTargetForgedChal drKey p)
      (fun q => q.isRight = true) 1 := by
  unfold evalSlotTargetForgedChal
  refine isQueryBoundP_bind_le 1 (isQueryBoundP_embedPrim_right _) (fun sp? => ?_) (by omega)
  cases sp? with
  | none => exact (OracleComp.isQueryBoundP_pure _ _ 0).mono (by omega)
  | some sp =>
    rcases sp with ⟨_, spqrSalt?⟩; dsimp only
    refine isQueryBoundP_bind_le 0 (isQueryBoundP_mkChalQ_right _) (fun _ => ?_) (by omega)
    exact isQueryBoundP_bind_le 0 (isQueryBoundP_embedPrim_right _)
      (fun _ => OracleComp.isQueryBoundP_pure _ _ 0) (by omega)

/-- `PrimBaseSpec + prfMsgKeysSpec` receive schedule for `prfMkRecvStepChal`. -/
@[expose] def evalAuthM5SlotHaltRecvScheduleChal {S : Setup} (cSlot : Nat)
    (sSt : AuthM5SlotState S) (p : PreparedAuthM5Recv S) :
    OracleComp (PrimBaseSpec + prfMsgKeysSpec)
      (Option (AuthM5RecvScheduleRes S × List Bytes × List (BKey S) ×
        Option (BKey S) × Option Bytes × List (List.Vector UInt8 32 × MessageKeys) × Bool)) :=
  let mst := sSt.mst
  let st := p.hstDec.base
  match p.matchedSess? with
  | some s =>
    let drKey := s.drKey
    if p.sameEph then
      embedPrim (primQ (.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg)) >>= fun sp? =>
      match sp? with
      | none =>
        pure (some ((none, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
          sSt.nonB2RootKeys, sSt.bornKeys, sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, false))
      | some (_, spqrSalt?) =>
        if sameSaltKey spqrSalt? s.spqrSalt? && p.ad == s.ad && p.msg.aeadCt == s.aeadCt then
          pure (some ((some (drKey, s.rk1, s.ck1_1, s.msgPlain),
            st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
            sSt.nonB2RootKeys, sSt.bornKeys, sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, false))
        else
          pure (some ((none, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
            sSt.nonB2RootKeys, sSt.bornKeys, sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, false))
    else
      let bk : BKey S := .inl (s.sid, p.dhRatchet)
      if sSt.bornKeys.contains bk then
        if sSt.targetKey? == some bk then
          evalSlotTargetForgedChal drKey p >>= fun fS =>
          pure (some ((none, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
            sSt.nonB2RootKeys, sSt.bornKeys, sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, fS))
        else
          embedPrim (embedUnif (evalIdealRootCache mst.idealRootCache s.sid p.dhRatchet)) >>= fun (_, irc') =>
          pure (some ((none, st.roCache, st.rootRoCache, irc', mst.mkSaltCache),
            sSt.nonB2RootKeys, sSt.bornKeys, sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, false))
      else
        let bornKeys' := bk :: sSt.bornKeys
        if sSt.bornKeys.length == cSlot then
          embedPrim (embedUnif sampleBytes32) >>= fun r =>
          let irc' := ((s.sid, p.dhRatchet), (r, [])) :: mst.idealRootCache
          evalSlotTargetForgedChal drKey p >>= fun fS =>
          pure (some ((none, st.roCache, st.rootRoCache, irc', mst.mkSaltCache),
            sSt.nonB2RootKeys, bornKeys', some bk, none, sSt.targetMkCache, fS))
        else
          embedPrim (embedUnif (evalIdealRootCache mst.idealRootCache s.sid p.dhRatchet)) >>= fun (_, irc') =>
          pure (some ((none, st.roCache, st.rootRoCache, irc', mst.mkSaltCache),
            sSt.nonB2RootKeys, bornKeys', sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, false))
  | none =>
    embedPrim (embedUnif (AuthSubHops1to3.evalHkdfRoPure st.roCache p.secrets)) >>= fun (drKey, roCache') =>
    if p.isUncorruptedHonestSender then
      if sSt.nonB2RootKeys.contains drKey.rootKey then
        embedPrim (embedUnif (AuthSubHops1to3.evalRootKdfRoPure st.rootRoCache drKey.rootKey p.dhRatchet)) >>= fun (_, rootRoCache') =>
        pure (some ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
          sSt.nonB2RootKeys, sSt.bornKeys, sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, false))
      else
        let bk : BKey S := .inr (drKey.rootKey, p.dhRatchet)
        if sSt.bornKeys.contains bk then
          if sSt.targetKey? == some bk then
            evalSlotTargetForgedChal drKey p >>= fun fS =>
            pure (some ((none, roCache', st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
              sSt.nonB2RootKeys, sSt.bornKeys, sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, fS))
          else
            embedPrim (embedUnif (AuthSubHops1to3.evalRootKdfRoPure st.rootRoCache drKey.rootKey p.dhRatchet)) >>= fun (_, rootRoCache') =>
            pure (some ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
              sSt.nonB2RootKeys, sSt.bornKeys, sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, false))
        else
          let bornKeys' := bk :: sSt.bornKeys
          if sSt.bornKeys.length == cSlot then
            embedPrim (embedUnif sampleBytes32) >>= fun r =>
            let rootRoCache' := ((drKey.rootKey, p.dhRatchet), (r, [])) :: st.rootRoCache
            evalSlotTargetForgedChal drKey p >>= fun fS =>
            pure (some ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
              sSt.nonB2RootKeys, bornKeys', some bk, none, sSt.targetMkCache, fS))
          else
            embedPrim (embedUnif (AuthSubHops1to3.evalRootKdfRoPure st.rootRoCache drKey.rootKey p.dhRatchet)) >>= fun (_, rootRoCache') =>
            pure (some ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
              sSt.nonB2RootKeys, bornKeys', sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, false))
    else
      if isTargetB2RootKey sSt.targetKey? drKey.rootKey then
        pure none
      else
        embedPrim (embedUnif (AuthSubHops1to3.evalRootKdfRoPure st.rootRoCache drKey.rootKey p.dhRatchet)) >>= fun ((rk1, ck1_0), rootRoCache') =>
        let nonB2' := drKey.rootKey :: sSt.nonB2RootKeys
        embedPrim (primQ (.chainKdfSeed ck1_0)) >>= fun (mkSeed : Bytes) =>
        embedPrim (primQ (.chainKdfNext ck1_0)) >>= fun (ck1_1 : Bytes) =>
        embedPrim (primQ (.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg)) >>= fun (sp? : Option (Bytes × Option Bytes)) =>
        match sp? with
        | none =>
          pure (some ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
            nonB2', sSt.bornKeys, sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, false))
        | some (_, spqrSalt?) =>
          embedPrim (primQ (.deriveMsgKeys mkSeed spqrSalt?)) >>= fun (mk : MessageKeys) =>
          embedPrim (primQ (.aeadDec mk p.ad p.msg.aeadCt)) >>= fun (dec? : Option Bytes) =>
          match dec? with
          | none =>
            pure (some ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
              nonB2', sSt.bornKeys, sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, false))
          | some pt =>
            pure (some ((some (drKey, rk1, ck1_1, pt),
              roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
              nonB2', sSt.bornKeys, sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, false))

private theorem isQueryBoundP_evalAuthM5SlotHaltRecvScheduleChal_gen {S : Setup} (cSlot : Nat)
    (sSt : AuthM5SlotState S) (p : PreparedAuthM5Recv S)
    (pred : (PrimBaseSpec + prfMsgKeysSpec).Domain → Prop) [DecidablePred pred]
    (kTarget kPrim kTot : Nat)
    (hUnif : ∀ {α : Type} (u : ProbComp α), OracleComp.IsQueryBoundP (embedPrim (spec := prfMsgKeysSpec)
        (embedUnif u)) pred 0)
    (hPrim : ∀ (q : PrimQuery), OracleComp.IsQueryBoundP (embedPrim (spec := prfMsgKeysSpec) (primQ q)) pred kPrim)
    (hTarget : ∀ (drKey : DRKey), OracleComp.IsQueryBoundP (evalSlotTargetForgedChal drKey p) pred kTarget)
    (hk1 : kTarget ≤ kTot) (hk2 : 5 * kPrim ≤ kTot) :
    OracleComp.IsQueryBoundP (evalAuthM5SlotHaltRecvScheduleChal cSlot sSt p) pred kTot := by
  have hPure : ∀ {α : Type} (a : α) (n : Nat),
      OracleComp.IsQueryBoundP (pure a : OracleComp (PrimBaseSpec + prfMsgKeysSpec) α) pred n :=
    fun _ _ => (OracleComp.isQueryBoundP_pure _ _ 0).mono (Nat.zero_le _)
  have hUnifBind : ∀ {α β : Type} (u : ProbComp α) (f : α → β),
      OracleComp.IsQueryBoundP (embedPrim (spec := prfMsgKeysSpec) (embedUnif u) >>= fun x => pure (f x)) pred kTot :=
    fun u _ => isQueryBoundP_bind_le 0 (hUnif u) (fun _ => hPure _ 0) (by omega)
  have hSlotBind : ∀ {α : Type} (drKey : DRKey) (f : Bool → α),
      OracleComp.IsQueryBoundP (evalSlotTargetForgedChal drKey p >>= fun fS => pure (f fS)) pred kTot :=
    fun drKey _ => isQueryBoundP_bind_le 0 (hTarget drKey) (fun _ => hPure _ 0) (by omega)
  have hBirthBind : ∀ {α : Type} (drKey : DRKey) (f : Bytes → Bool → α),
      OracleComp.IsQueryBoundP (embedPrim (spec := prfMsgKeysSpec) (embedUnif sampleBytes32) >>= fun r =>
        evalSlotTargetForgedChal drKey p >>= fun fS => pure (f r fS)) pred kTot :=
    fun drKey _ => isQueryBoundP_bind_le kTarget (hUnif _) (fun _ =>
      isQueryBoundP_bind_le 0 (hTarget drKey) (fun _ => hPure _ 0) (by omega)) (by omega)
  unfold evalAuthM5SlotHaltRecvScheduleChal; dsimp only
  cases p.matchedSess? with
  | some s =>
    dsimp only; cases p.sameEph
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split <;> split
      · exact hSlotBind _ _
      · exact hUnifBind _ _
      · exact hBirthBind _ _
      · exact hUnifBind _ _
    · simp only [↓reduceIte]
      refine isQueryBoundP_bind_le 0 (hPrim _) (fun sp? => ?_) (by omega)
      cases sp? with
      | none => exact hPure _ 0
      | some _ => dsimp only; split_ifs <;> exact hPure _ 0
  | none =>
    dsimp only
    refine isQueryBoundP_bind_le kTot (hUnif _) (fun ⟨drKey, _⟩ => ?_) (by omega)
    cases p.isUncorruptedHonestSender
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · exact hPure _ _
      · refine isQueryBoundP_bind_le kTot (hUnif _) (fun ⟨⟨_, _⟩, _⟩ => ?_) (by omega)
        refine isQueryBoundP_bind_le (4 * kPrim) (hPrim _) (fun _ =>
          isQueryBoundP_bind_le (3 * kPrim) (hPrim _) (fun _ =>
          isQueryBoundP_bind_le (2 * kPrim) (hPrim _) (fun sp? => ?_) (by omega)) (by omega)) (by omega)
        cases sp? with
        | none => exact hPure _ _
        | some _ =>
          refine isQueryBoundP_bind_le kPrim (hPrim _) (fun _ =>
            isQueryBoundP_bind_le 0 (hPrim _) (fun r => by cases r <;> exact hPure _ 0) (by omega)) (by omega)
    · simp only [↓reduceIte]
      split
      · exact hUnifBind _ _
      · split <;> split
        · exact hSlotBind _ _
        · exact hUnifBind _ _
        · exact hBirthBind _ _
        · exact hUnifBind _ _

private theorem isQueryBoundP_evalAuthM5SlotHaltRecvScheduleChal_prim {S : Setup} (cSlot : Nat)
    (sSt : AuthM5SlotState S) (p : PreparedAuthM5Recv S) :
    OracleComp.IsQueryBoundP (evalAuthM5SlotHaltRecvScheduleChal cSlot sSt p)
      (fun q => isPrimQuery q = true) 5 :=
  isQueryBoundP_evalAuthM5SlotHaltRecvScheduleChal_gen cSlot sSt p _ 2 1 5
    (fun _ => isQueryBoundP_embedPrim_prim (primBounded_embedUnif _ 0))
    (fun _ => isQueryBoundP_embedPrim_prim (primBounded_primQ _))
    (fun _ => isQueryBoundP_evalSlotTargetForgedChal_prim _ _) (by omega) (by omega)

private theorem isQueryBoundP_evalAuthM5SlotHaltRecvScheduleChal_right {S : Setup} (cSlot : Nat)
    (sSt : AuthM5SlotState S) (p : PreparedAuthM5Recv S) :
    OracleComp.IsQueryBoundP (evalAuthM5SlotHaltRecvScheduleChal cSlot sSt p)
      (fun q => q.isRight = true) 1 :=
  isQueryBoundP_evalAuthM5SlotHaltRecvScheduleChal_gen cSlot sSt p _ 1 0 1
    (fun _ => isQueryBoundP_embedPrim_right _)
    (fun _ => isQueryBoundP_embedPrim_right _)
    (fun _ => isQueryBoundP_evalSlotTargetForgedChal_right _ _) (by omega) (by omega)

/-- Per-query step of `prfMkRecvReductionAuth1Key`. -/
@[expose] def prfMkRecvStepChal (S : Setup) (cSlot : Nat) (q : AuthQuery S)
    (sSt : AuthM5SlotState S) :
    OracleComp (PrimBaseSpec + prfMsgKeysSpec) (AuthResponse × AuthM5SlotState S) :=
  if sSt.halted then pure (.noneResp, sSt)
  else match q with
  | .sendOPK u i bundle m0 m1 =>
    if bundle.opkB?.isNone then pure (.noneResp, sSt)
    else
      embedPrim (prepareAuthM5SendPrim false false S (.sendOPK u i) u bundle m0 m1 sSt.mst) >>= fun p? =>
      match p? with
      | none => pure (.noneResp, sSt)
      | some p =>
        if !p.isIdealSend && isTargetB2RootKey sSt.targetKey? p.drKey.rootKey then
          pure (.noneResp, { sSt with halted := true })
        else
          embedPrim (finishUnifSendPrim p sSt.mst sSt.nonB2RootKeys) >>= fun (resp, mst', nonB2') =>
          pure (resp, { sSt with mst := mst', nonB2RootKeys := nonB2' })
  | .sendNoOPK u i bundle m0 m1 =>
    if bundle.opkB?.isSome then pure (.noneResp, sSt)
    else
      embedPrim (prepareAuthM5SendPrim false false S (.sendNoOPK u i) u bundle m0 m1 sSt.mst) >>= fun p? =>
      match p? with
      | none => pure (.noneResp, sSt)
      | some p =>
        if !p.isIdealSend && isTargetB2RootKey sSt.targetKey? p.drKey.rootKey then
          pure (.noneResp, { sSt with halted := true })
        else
          embedPrim (finishUnifSendPrim p sSt.mst sSt.nonB2RootKeys) >>= fun (resp, mst', nonB2') =>
          pure (resp, { sSt with mst := mst', nonB2RootKeys := nonB2' })
  | .recvOPK k j o msg =>
    embedPrim (prepareAuthM5RecvOPKPrim false S k j o msg sSt.mst) >>= fun p? =>
    match p? with
    | none => pure (.noneResp, sSt)
    | some p =>
      evalAuthM5SlotHaltRecvScheduleChal cSlot sSt p >>= fun res? =>
      match res? with
      | none => pure (.noneResp, { sSt with halted := true })
      | some (schedRes, nonB2', born', tk', ms', mkc', fS) =>
        embedPrim (p.tag.finishPrim false schedRes) >>= fun (resp, mst') =>
        pure (resp, {
          mst := mst', nonB2RootKeys := nonB2', bornKeys := born',
          targetKey? := tk', targetMkSeed? := ms', targetMkCache := mkc',
          halted := false, forgedSlot := sSt.forgedSlot || fS })
  | .recvNoOPK k j l msg =>
    embedPrim (prepareAuthM5RecvNoOPKPrim false S k j l msg sSt.mst) >>= fun p? =>
    match p? with
    | none => pure (.noneResp, sSt)
    | some p =>
      evalAuthM5SlotHaltRecvScheduleChal cSlot sSt p >>= fun res? =>
      match res? with
      | none => pure (.noneResp, { sSt with halted := true })
      | some (schedRes, nonB2', born', tk', ms', mkc', fS) =>
        embedPrim (p.tag.finishPrim false schedRes) >>= fun (resp, mst') =>
        pure (resp, {
          mst := mst', nonB2RootKeys := nonB2', bornKeys := born',
          targetKey? := tk', targetMkSeed? := ms', targetMkCache := mkc',
          halted := false, forgedSlot := sSt.forgedSlot || fS })
  | .roRootQuery rk dh =>
    if isTargetB2RootKey sSt.targetKey? rk then
      pure (.noneResp, { sSt with halted := true })
    else
      embedPrim (stepAuthM5OtherPrim false S (.roRootQuery rk dh) sSt.mst) >>= fun (resp, mst') =>
      pure (resp, { sSt with mst := mst', nonB2RootKeys := rk :: sSt.nonB2RootKeys })
  | q_other =>
    embedPrim (stepAuthM5OtherPrim false S q_other sSt.mst) >>= fun (resp, mst') =>
    pure (resp, { sSt with mst := mst' })

/-- Recv-side `PrfMsgKeys` reduction for Branch-B slots. -/
@[expose] def prfMkRecvReductionAuth1Key (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) : PrfMsgKeysAdv where
  run := do
    let cSlot ← embedPrim (embedUnif (sampleIndexRange S.N_recv_tot))
    let secb ← embedPrim (embedUnif ($ᵗ Bool))
    let (_, finalSt) ← runWithChalStepM5 (prfMkRecvStepChal S cSlot) A.1.run
      (AuthM5SlotState.empty S secb)
    pure finalSt.forgedSlot
  q_prf := S.N_recv_tot + 1
  q_prim := primQueryBudget S b

private theorem isQueryBoundP_prfMkRecvStepChal_prim (S : Setup) (cSlot : Nat)
    (q : AuthQuery S) (sSt : AuthM5SlotState S) :
    OracleComp.IsQueryBoundP (prfMkRecvStepChal S cSlot q sSt)
      (fun q => isPrimQuery q = true) (S.N_dh * 26 + 18) := by
  have hPure : ∀ {α : Type} (a : α) (n : Nat),
      OracleComp.IsQueryBoundP (pure a : OracleComp
          (PrimBaseSpec + prfMsgKeysSpec) α) (fun q => isPrimQuery q = true) n :=
    fun _ _ => (OracleComp.isQueryBoundP_pure _ _ 0).mono (Nat.zero_le _)
  have hRecvCont : ∀ (p? : Option (PreparedAuthM5Recv S)),
      OracleComp.IsQueryBoundP (match p? with
        | none => pure (AuthResponse.noneResp, sSt)
        | some p => evalAuthM5SlotHaltRecvScheduleChal cSlot sSt p >>= fun res? =>
          match res? with
          | none => pure (.noneResp, { sSt with halted := true })
          | some (schedRes, nonB2', born', tk', ms', mkc', fS) =>
            embedPrim (p.tag.finishPrim false schedRes) >>= fun (resp, mst') =>
            pure (resp, ({
              mst := mst', nonB2RootKeys := nonB2', bornKeys := born',
              targetKey? := tk', targetMkSeed? := ms', targetMkCache := mkc',
              halted := false, forgedSlot := sSt.forgedSlot || fS } : AuthM5SlotState S)))
        (fun q => isPrimQuery q = true) (S.N_dh * 12 + 5) := by
    intro p?; cases p? with
    | none => exact hPure _ _
    | some p =>
      refine isQueryBoundP_bind_le (S.N_dh * 12) (isQueryBoundP_evalAuthM5SlotHaltRecvScheduleChal_prim cSlot sSt p)
        (fun res? => ?_) (by omega)
      cases res? with
      | none => exact hPure _ _
      | some r =>
        rcases r with ⟨schedRes, _, _, _, _, _, _⟩
        exact isQueryBoundP_bind_le 0 (isQueryBoundP_embedPrim_prim
            (primBounded_authM5RecvTag_finishPrim false p.tag schedRes))
          (fun _ => hPure _ 0) (by omega)
  unfold prfMkRecvStepChal
  split; · exact hPure _ _
  cases q with
  | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
    dsimp only; split; · exact hPure _ _
    refine isQueryBoundP_bind_le 5
      (isQueryBoundP_embedPrim_prim (primBounded_prepareAuthM5SendPrim false false S _ u bundle m0 m1 sSt.mst))
      (fun p? => ?_) (by omega)
    cases p? with
    | none => exact hPure _ _
    | some p =>
      dsimp only; split; · exact hPure _ _
      exact isQueryBoundP_bind_le 0
        (isQueryBoundP_embedPrim_prim (primBounded_finishUnifSendPrim p sSt.mst sSt.nonB2RootKeys))
        (fun _ => hPure _ 0) (by omega)
  | recvOPK k j o msg =>
    exact isQueryBoundP_bind_le (S.N_dh * 12 + 5)
      (isQueryBoundP_embedPrim_prim (primBounded_prepareAuthM5RecvOPKPrim false S k j o msg sSt.mst)) hRecvCont (by omega)
  | recvNoOPK k j l msg =>
    exact isQueryBoundP_bind_le (S.N_dh * 12 + 5)
      (isQueryBoundP_embedPrim_prim (primBounded_prepareAuthM5RecvNoOPKPrim false S k j l msg sSt.mst)) hRecvCont (by omega)
  | roRootQuery rk dh =>
    dsimp only; split; · exact hPure _ _
    exact isQueryBoundP_bind_le 0
      (isQueryBoundP_embedPrim_prim (primBounded_stepAuthM5OtherPrim false S (.roRootQuery rk dh) sSt.mst))
      (fun _ => hPure _ 0) (by omega)
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
  | roQuery _ | revealDhSecrets =>
    exact isQueryBoundP_bind_le 0
      (isQueryBoundP_embedPrim_prim (primBounded_stepAuthM5OtherPrim false S _ sSt.mst))
      (fun _ => hPure _ 0) (by omega)

theorem prfMkRecvReductionAuth1Key_bounded (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    (prfMkRecvReductionAuth1Key S b A).Bounded := by
  unfold PrfMsgKeysAdv.Bounded prfMkRecvReductionAuth1Key; dsimp only
  constructor
  · refine isQueryBoundP_bind_le (S.N_recv_tot + 1) (isQueryBoundP_embedPrim_right _) (fun cSlot => ?_) (by omega)
    refine isQueryBoundP_bind_le (S.N_recv_tot + 1) (isQueryBoundP_embedPrim_right _) (fun secb => ?_) (by omega)
    refine isQueryBoundP_bind_le 0
      (isQueryBoundP_runWithChalStepM5_pred (prfMkRecvStepChal S cSlot) isAuthRecvQuery
        (fun q sSt hR => by
          unfold prfMkRecvStepChal; split; · exact (OracleComp.isQueryBoundP_pure _ _ 0).mono (by omega)
          cases q with
          | recvOPK k j o msg | recvNoOPK k j l msg =>
            dsimp only
            refine isQueryBoundP_bind_le 1 (isQueryBoundP_embedPrim_right _) (fun p? => ?_) (by omega)
            cases p? with
            | none => exact (OracleComp.isQueryBoundP_pure _ _ 0).mono (by omega)
            | some p =>
              refine isQueryBoundP_bind_le 0 (isQueryBoundP_evalAuthM5SlotHaltRecvScheduleChal_right cSlot sSt p)
                (fun res? => ?_) (by omega)
              cases res? with
              | none => exact OracleComp.isQueryBoundP_pure _ _ 0
              | some r =>
                rcases r with ⟨_, _, _, _, _, _, _⟩; dsimp only
                exact isQueryBoundP_bind_le 0 (isQueryBoundP_embedPrim_right _)
                  (fun _ => OracleComp.isQueryBoundP_pure _ _ 0) (by omega)
          | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ | initPrin _ | corruptIK _ | genSPK _ _
          | genOPK _ _ _ | registerKey _ | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
            exact False.elim hR)
        (fun q sSt hNR => by
          unfold prfMkRecvStepChal; split; · exact OracleComp.isQueryBoundP_pure _ _ 0
          cases q with
          | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => exact False.elim (hNR trivial)
          | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ =>
            dsimp only; split; · exact OracleComp.isQueryBoundP_pure _ _ 0
            refine isQueryBoundP_bind_le 0 (isQueryBoundP_embedPrim_right _) (fun p? => ?_) (by omega)
            cases p? with
            | none => exact OracleComp.isQueryBoundP_pure _ _ 0
            | some p =>
              dsimp only; split; · exact OracleComp.isQueryBoundP_pure _ _ 0
              exact isQueryBoundP_bind_le 0 (isQueryBoundP_embedPrim_right _)
                (fun _ => OracleComp.isQueryBoundP_pure _ _ 0) (by omega)
          | roRootQuery _ _ =>
            dsimp only; split; · exact OracleComp.isQueryBoundP_pure _ _ 0
            exact isQueryBoundP_bind_le 0 (isQueryBoundP_embedPrim_right _)
              (fun _ => OracleComp.isQueryBoundP_pure _ _ 0) (by omega)
          | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
          | roQuery _ | revealDhSecrets =>
            exact isQueryBoundP_bind_le 0 (isQueryBoundP_embedPrim_right _)
              (fun _ => OracleComp.isQueryBoundP_pure _ _ 0) (by omega))
        A.1.run S.N_recv_tot A.2.2.2.1 (AuthM5SlotState.empty S secb))
      (fun _ => OracleComp.isQueryBoundP_pure _ _ 0) (by omega)
  · refine isQueryBoundP_bind_le (primQueryBudget S b)
      (isQueryBoundP_embedPrim_prim (primBounded_embedUnif _ 0)) (fun cSlot => ?_) (by omega)
    refine isQueryBoundP_bind_le (primQueryBudget S b)
      (isQueryBoundP_embedPrim_prim (primBounded_embedUnif _ 0)) (fun secb => ?_) (by omega)
    exact isQueryBoundP_bind_le 0
      (isQueryBoundP_runWithChalStepM5_prim (prfMkRecvStepChal S cSlot) (S.N_dh * 26 + 18)
        (isQueryBoundP_prfMkRecvStepChal_prim S cSlot)
        A.1.run b.q_total A.2.2.2.2.2.1 (AuthM5SlotState.empty S secb))
      (fun _ => OracleComp.isQueryBoundP_pure _ _ 0) (by have := primQueryBudget_ge_m5 S b; omega)

private theorem simulateQ_liftTarget_stateT_add {ι₁ ι₂ : Type} {S₁ : OracleSpec ι₁} {S₂ : OracleSpec ι₂}
    {σ α : Type} (i₁ : QueryImpl S₁ ProbComp) (i₂ : QueryImpl S₂ ProbComp)
    (m : OracleComp (S₁ + S₂) α) (c : σ) :
    (simulateQ (i₁.liftTarget (StateT σ ProbComp) + i₂.liftTarget (StateT σ ProbComp)) m).run c =
    (·, c) <$> simulateQ (i₁ + i₂) m := by
  induction m using OracleComp.inductionOn with
  | pure a => simp [simulateQ_pure, StateT.run_pure]
  | query_bind q k ih =>
    rcases q with q1 | q2 <;>
      (simp only [simulateQ_bind, StateT.run_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map, QueryImpl.add_apply,
        QueryImpl.liftTarget_apply, StateT.run_monadLift, monadLift_self, map_bind, bind_assoc, pure_bind];
       exact bind_congr fun u => ih u)

private theorem simulateQ_prfMkRecvStepChal_gen (S : Setup) (P : Primitives)
    (mode : SlotTargetMode) (mkcMap : List (List.Vector UInt8 32 × MessageKeys) → List
        (List.Vector UInt8 32 × MessageKeys))
    (chal : QueryImpl prfMsgKeysSpec (StateT (List (List.Vector UInt8 32 × MessageKeys)) ProbComp))
    (cSlot : Nat) (q : AuthQuery S) (sSt : AuthM5SlotState S) (hV : ValidAuthM5 S P sSt.mst)
    (msBirth : Option Bytes) (hBirthEq : sampleSlotBirthMkSeed mode = pure msBirth)
    (hForgedHit : ∀ drKey (p : PreparedAuthM5Recv S), sSt.targetKey?.isSome = true →
      (fun r => ((r.1, mkcMap sSt.targetMkCache), r.2)) <$>
        (simulateQ ((primBaseImpl P).liftTarget (StateT (List (List.Vector UInt8 32 × MessageKeys)) ProbComp) + chal)
          (evalSlotTargetForgedChal drKey p)).run sSt.targetMkCache =
      (fun r => ((r.1, mkcMap r.2), r.2)) <$>
        evalSlotTargetForged P mode drKey p sSt.targetMkSeed? sSt.targetMkCache)
    (hForgedBirth : ∀ drKey (p : PreparedAuthM5Recv S),
      (fun r => ((r.1, mkcMap sSt.targetMkCache), r.2)) <$>
        (simulateQ ((primBaseImpl P).liftTarget (StateT (List (List.Vector UInt8 32 × MessageKeys)) ProbComp) + chal)
          (evalSlotTargetForgedChal drKey p)).run sSt.targetMkCache =
      (fun r => ((r.1, mkcMap r.2), r.2)) <$>
        evalSlotTargetForged P mode drKey p msBirth sSt.targetMkCache) :
    let fullImpl := (primBaseImpl P).liftTarget
        (StateT (List (List.Vector UInt8 32 × MessageKeys)) ProbComp) + chal
    let proj : AuthM5SlotState S → AuthM5SlotState S × List (List.Vector UInt8 32 × MessageKeys) :=
      fun st => ({ cacheAuthAdvKeysSlot P st with targetMkSeed? := none, targetMkCache := mkcMap st.targetMkCache },
                 st.targetMkCache)
    (fun y => (y.1.1, (y.1.2, y.2))) <$>
      (simulateQ fullImpl (prfMkRecvStepChal S cSlot q (proj sSt).1)).run (proj sSt).2 =
    Prod.map id proj <$> authM5SlotHaltStep mode S P cSlot q sSt := by
  intro fullImpl proj
  have hRecvSched : ∀ (p : PreparedAuthM5Recv S),
      let fH : AuthHybridState S → AuthHybridState S := fun h =>
        { h with base := { h.base with advKeys := h.base.advKeys.map (fun (_, pk) => (P.pow8 pk, pk)) } }
      let pC : PreparedAuthM5Recv S := { p with hstDec := fH p.hstDec, tag := p.tag.mapHst fH }
      (simulateQ fullImpl (evalAuthM5SlotHaltRecvScheduleChal cSlot (proj sSt).1 pC)).run (proj sSt).2 =
      (fun r? => match r? with
        | none => (none, sSt.targetMkCache)
        | some (sr, nb, bk, tk, _, mkc, fS) => (some (sr, nb, bk, tk, none, mkcMap mkc, fS), mkc)) <$>
        evalAuthM5SlotHaltRecvSchedule P mode cSlot sSt p := by
    intro p fH pC
    rcases p with ⟨kE, bE, opkPk?, sec, dhR, ad, msg, isU, matched?, sameEph, hstDec, tag⟩
    let SchedOut := AuthM5RecvScheduleRes S × List Bytes × List (BKey S) ×
      Option (BKey S) × Option Bytes × List (List.Vector UInt8 32 × MessageKeys) × Bool
    let mapOut : Option SchedOut → Option SchedOut × List (List.Vector UInt8 32 × MessageKeys) := fun r? =>
      match r? with
      | none => (none, sSt.targetMkCache)
      | some (sr, nb, bk, tk, _, mkc, fS) => (some (sr, nb, bk, tk, none, mkcMap mkc, fS), mkc)
    have hUnifSim : ∀ {α : Type} (u : ProbComp α) (k1 k2 : α → Option SchedOut),
        (∀ x, (k1 x, sSt.targetMkCache) = mapOut (k2 x)) →
        (simulateQ fullImpl (embedPrim (embedUnif u) >>= fun x => pure (k1 x))).run sSt.targetMkCache =
        mapOut <$> (u >>= fun x => pure (k2 x)) := by
      intro α u k1 k2 hk
      rw [simulateQ_bind, StateT.run_bind, simulateQ_embedPrim_stateT P chal, simulateQ_embedUnif, bind_map_left,
          map_bind]
      refine bind_congr fun x => by simp [simulateQ_pure, StateT.run_pure, hk x]
    have hForgedLift : ∀ (drKey : DRKey) (p' : PreparedAuthM5Recv S) (ms? : Option Bytes)
        (sr : AuthM5RecvScheduleRes S) (nb : List Bytes) (bk : List (BKey S)) (tk : Option (BKey S))
        (msOut : Option Bytes),
        (fun r => ((r.1, mkcMap sSt.targetMkCache), r.2)) <$>
          (simulateQ fullImpl (evalSlotTargetForgedChal drKey p')).run sSt.targetMkCache =
        (fun r => ((r.1, mkcMap r.2), r.2)) <$>
          evalSlotTargetForged P mode drKey p' ms? sSt.targetMkCache →
        (simulateQ fullImpl (evalSlotTargetForgedChal drKey p' >>= fun fS =>
          pure (some (sr, nb, bk, tk, none, mkcMap sSt.targetMkCache, fS)))).run sSt.targetMkCache =
        mapOut <$> (evalSlotTargetForged P mode drKey p' ms? sSt.targetMkCache >>= fun (fS, mkc') =>
          pure (some (sr, nb, bk, tk, msOut, mkc', fS))) := by
      intro drKey p' ms? sr nb bk tk msOut hF
      have hL : (simulateQ fullImpl (evalSlotTargetForgedChal drKey p' >>= fun fS =>
            pure (some (sr, nb, bk, tk, (none : Option Bytes), mkcMap sSt.targetMkCache, fS)))).run sSt.targetMkCache =
          (fun x : (Bool × List (List.Vector UInt8 32 × MessageKeys)) × List (List.Vector UInt8 32 × MessageKeys) =>
            (some (sr, nb, bk, tk, (none : Option Bytes), x.1.2, x.1.1), x.2)) <$>
            ((fun r => ((r.1, mkcMap sSt.targetMkCache), r.2)) <$>
              (simulateQ fullImpl (evalSlotTargetForgedChal drKey p')).run sSt.targetMkCache) := by
        simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure,
          map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp]
      rw [hL, hF]; simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp, mapOut]
    unfold evalAuthM5SlotHaltRecvScheduleChal evalAuthM5SlotHaltRecvSchedule
    dsimp only [proj, pC, fH, cacheAuthAdvKeysSlot, cacheAuthAdvKeysM5]
    change _ = mapOut <$> _
    cases matched? with
    | some s =>
      dsimp only; cases sameEph
      · simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hC : sSt.bornKeys.contains (.inl (s.sid, dhR)) = true
        · simp only [hC, ↓reduceIte]
          by_cases hIsTk : (sSt.targetKey? == some (.inl (s.sid, dhR))) = true
          · simp only [hIsTk, ↓reduceIte]
            rw [evalSlotTargetForgedChal_mk _ _ _ _ _ _ _ _ _ _ _ _ _ hstDec tag]
            exact hForgedLift s.drKey _ sSt.targetMkSeed? _ _ _ _ _
              (hForgedHit s.drKey _ (by rw [beq_iff_eq.mp hIsTk]; rfl))
          · simp only [hIsTk, Bool.false_eq_true, ↓reduceIte]
            exact hUnifSim _ _ _ fun _ => rfl
        · simp only [hC, Bool.false_eq_true, ↓reduceIte]
          by_cases hL : (sSt.bornKeys.length == cSlot) = true
          · simp only [hL, ↓reduceIte]
            rw [hBirthEq, simulateQ_bind, StateT.run_bind, simulateQ_embedPrim_stateT P chal,
              simulateQ_embedUnif, bind_map_left, map_bind]
            refine bind_congr fun _ => ?_
            rw [pure_bind, evalSlotTargetForgedChal_mk _ _ _ _ _ _ _ _ _ _ _ _ _ hstDec tag]
            exact hForgedLift s.drKey _ msBirth _ _ _ _ _ (hForgedBirth s.drKey _)
          · simp only [hL, Bool.false_eq_true, ↓reduceIte]
            exact hUnifSim _ _ _ fun _ => rfl
      · simp only [↓reduceIte]
        rw [simulateQ_bind, StateT.run_bind, simulateQ_embedPrim_stateT P chal, simulateQ_primQ_spqrInitRecv_m5,
            map_pure, pure_bind]
        cases P.spqrInitRecv s.drKey.pqrKey msg.pqRatchetMsg with
        | none => simp [mapOut] | some _ => dsimp only; split_ifs <;> simp [mapOut]
    | none =>
      dsimp only
      rw [evalHkdfRoPure_eq_orRo P, evalRootKdfRoPure_eq_orRo P, simulateQ_bind, StateT.run_bind,
        simulateQ_embedPrim_stateT P chal, simulateQ_embedUnif, bind_map_left, map_bind]
      refine bind_congr fun ⟨drKey, roCache'⟩ => ?_
      cases isU
      · simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hK : isTargetB2RootKey sSt.targetKey? drKey.rootKey = true
        · simp [hK, mapOut]
        · simp only [hK, Bool.false_eq_true, ↓reduceIte]
          rw [simulateQ_bind, StateT.run_bind, simulateQ_embedPrim_stateT P chal, simulateQ_embedUnif, bind_map_left,
              map_bind]
          refine bind_congr fun ⟨⟨rk1, ck1_0⟩, rootRoCache'⟩ => ?_
          rw [simulateQ_bind, StateT.run_bind, simulateQ_embedPrim_stateT P chal, simulateQ_primQ_chainKdfSeed_m5,
              map_pure, pure_bind,
            simulateQ_bind, StateT.run_bind, simulateQ_embedPrim_stateT P chal, simulateQ_primQ_chainKdfNext_m5, map_pure, pure_bind,
            simulateQ_bind, StateT.run_bind, simulateQ_embedPrim_stateT P chal, simulateQ_primQ_spqrInitRecv_m5, map_pure, pure_bind]
          cases P.spqrInitRecv drKey.pqrKey msg.pqRatchetMsg with
          | none => simp [mapOut]
          | some sp =>
            rcases sp with ⟨_, spqrSalt?⟩
            dsimp only
            rw [simulateQ_bind, StateT.run_bind, simulateQ_embedPrim_stateT P chal, simulateQ_primQ_deriveMsgKeys_m5,
                map_pure, pure_bind,
              simulateQ_bind, StateT.run_bind, simulateQ_embedPrim_stateT P chal, simulateQ_primQ_aeadDec_m5, map_pure, pure_bind]
            cases P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?) ad msg.aeadCt <;> simp [mapOut]
      · simp only [↓reduceIte]
        by_cases hNon : sSt.nonB2RootKeys.contains drKey.rootKey = true
        · simp only [hNon, ↓reduceIte]
          exact hUnifSim _ _ _ fun _ => rfl
        · simp only [hNon, Bool.false_eq_true, ↓reduceIte]
          by_cases hC : sSt.bornKeys.contains (.inr (drKey.rootKey, dhR)) = true
          · simp only [hC, ↓reduceIte]
            by_cases hIsTk : (sSt.targetKey? == some (.inr (drKey.rootKey, dhR))) = true
            · simp only [hIsTk, ↓reduceIte]
              rw [evalSlotTargetForgedChal_mk _ _ _ _ _ _ _ _ _ _ _ _ _ hstDec tag]
              exact hForgedLift drKey _ sSt.targetMkSeed? _ _ _ _ _
                (hForgedHit drKey _ (by rw [beq_iff_eq.mp hIsTk]; rfl))
            · simp only [hIsTk, Bool.false_eq_true, ↓reduceIte]
              exact hUnifSim _ _ _ fun _ => rfl
          · simp only [hC, Bool.false_eq_true, ↓reduceIte]
            by_cases hL : (sSt.bornKeys.length == cSlot) = true
            · simp only [hL, ↓reduceIte]
              rw [hBirthEq, simulateQ_bind, StateT.run_bind, simulateQ_embedPrim_stateT P chal,
                simulateQ_embedUnif, bind_map_left, map_bind]
              refine bind_congr fun _ => ?_
              rw [pure_bind, evalSlotTargetForgedChal_mk _ _ _ _ _ _ _ _ _ _ _ _ _ hstDec tag]
              exact hForgedLift drKey _ msBirth _ _ _ _ _ (hForgedBirth drKey _)
            · simp only [hL, Bool.false_eq_true, ↓reduceIte]
              exact hUnifSim _ _ _ fun _ => rfl
  unfold prfMkRecvStepChal authM5SlotHaltStep
  have hVC : ValidAuthM5 S P (cacheAuthAdvKeysM5 P sSt.mst) :=
    ⟨hV.validEc, hV.sess_le, hV.ideal_le, hV.sentOPK_le, hV.sentNoOPK_le, hV.validKem⟩
  have hAdvC : ValidAdvKeysPow8 P (cacheAuthAdvKeysM5 P sSt.mst).hyb.base.advKeys :=
    validAdvKeysPow8_cacheAuthAdvKeysM5 P sSt.mst
  have hSend : ∀ (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes),
      (fun y => (y.1.1, (y.1.2, y.2))) <$>
        (simulateQ fullImpl
          (embedPrim (prepareAuthM5SendPrim false false S sid u bundle m0 m1 (proj sSt).1.mst) >>= fun p? =>
            match p? with
            | none => pure (AuthResponse.noneResp, (proj sSt).1)
            | some p =>
              if !p.isIdealSend && isTargetB2RootKey (proj sSt).1.targetKey? p.drKey.rootKey then
                pure (AuthResponse.noneResp, { (proj sSt).1 with halted := true })
              else
                embedPrim (finishUnifSendPrim p (proj sSt).1.mst (proj sSt).1.nonB2RootKeys) >>= fun r =>
                pure (r.1, { (proj sSt).1 with mst := r.2.1, nonB2RootKeys := r.2.2 }))).run sSt.targetMkCache =
      Prod.map id proj <$>
        (prepareAuthM5SendPure false false P sid u bundle m0 m1 sSt.mst >>= fun p? =>
          match p? with
          | none => pure (.noneResp, sSt)
          | some p =>
            if !p.isIdealSend && isTargetB2RootKey sSt.targetKey? p.drKey.rootKey then
              pure (.noneResp, { sSt with halted := true })
            else
              finishUnifSendPure P p sSt.mst sSt.nonB2RootKeys >>= fun r =>
              pure (r.1, { sSt with mst := r.2.1, nonB2RootKeys := r.2.2 })) := by
    intro sid u bundle m0 m1
    rw [simulateQ_bind, StateT.run_bind, simulateQ_embedPrim_stateT P chal,
      show (proj sSt).1.mst = cacheAuthAdvKeysM5 P sSt.mst from rfl,
      simulateQ_prepareAuthM5SendPrim false false S P sid u bundle m0 m1 (cacheAuthAdvKeysM5 P sSt.mst) hVC hAdvC,
      prepareAuthM5SendPure_cache false false P sid u bundle m0 m1 sSt.mst, bind_map_left, map_bind, map_bind]
    refine bind_congr fun p? => ?_
    cases p? with
    | none => simp [proj, cacheAuthAdvKeysSlot]
    | some p =>
      dsimp only
      by_cases hT : (!p.isIdealSend && isTargetB2RootKey sSt.targetKey? p.drKey.rootKey) = true
      · simp [proj, cacheAuthAdvKeysSlot, hT]
      · simp only [proj, cacheAuthAdvKeysSlot, hT, Bool.false_eq_true, ↓reduceIte]
        rw [simulateQ_bind, StateT.run_bind, simulateQ_embedPrim_stateT P chal,
          simulateQ_finishUnifSendPrim, finishUnifSendPure_cache]
        simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp,
          simulateQ_pure, StateT.run_pure]; rfl
  have hRecvCont : ∀ (p : PreparedAuthM5Recv S),
      p.tag.hstDec = p.hstDec → ValidAuthM5 S P { hyb := p.hstDec } →
      let fH : AuthHybridState S → AuthHybridState S := fun h =>
        { h with base := { h.base with advKeys := h.base.advKeys.map (fun (_, pk) => (P.pow8 pk, pk)) } }
      let pC : PreparedAuthM5Recv S := { p with hstDec := fH p.hstDec, tag := p.tag.mapHst fH }
      (fun y => (y.1.1, (y.1.2, y.2))) <$>
        (simulateQ fullImpl
          (evalAuthM5SlotHaltRecvScheduleChal cSlot (proj sSt).1 pC >>= fun res? =>
            match res? with
            | none => pure (.noneResp, { (proj sSt).1 with halted := true })
            | some (schedRes, nonB2', born', tk', ms', mkc', fS) =>
              embedPrim (pC.tag.finishPrim false schedRes) >>= fun (resp, mst') =>
              pure (resp, ({
                mst := mst', nonB2RootKeys := nonB2', bornKeys := born',
                targetKey? := tk', targetMkSeed? := ms', targetMkCache := mkc',
                halted := false, forgedSlot := sSt.forgedSlot || fS } : AuthM5SlotState S)))).run sSt.targetMkCache =
      Prod.map id proj <$>
        (evalAuthM5SlotHaltRecvSchedule P mode cSlot sSt p >>= fun res? =>
          match res? with
          | none => pure (.noneResp, { sSt with halted := true })
          | some (schedRes, nonB2', born', tk', ms', mkc', fS) =>
            let (resp, mst') := p.tag.finishPure false P schedRes
            pure (resp, ({
              mst := mst', nonB2RootKeys := nonB2', bornKeys := born',
              targetKey? := tk', targetMkSeed? := ms', targetMkCache := mkc',
              halted := false, forgedSlot := sSt.forgedSlot || fS } : AuthM5SlotState S))) := by
    intro p hTag hVP fH pC
    rw [simulateQ_bind, StateT.run_bind, hRecvSched p, bind_map_left, map_bind, map_bind]
    refine bind_congr fun res? => ?_
    cases res? with
    | none => simp [proj, cacheAuthAdvKeysSlot]
    | some r =>
      rcases r with ⟨schedRes, nonB2', born', tk', ms', mkc', fS⟩; dsimp only
      obtain ⟨hP', hS1', hS2'⟩ := authM5RecvTag_mapHst_lengths P p.tag p.hstDec hTag hVP
      rw [simulateQ_bind, StateT.run_bind, simulateQ_embedPrim_stateT P chal,
        simulateQ_authM5RecvTag_finishPrim false P _ schedRes hP' hS1' hS2',
        map_pure, pure_bind, simulateQ_pure, StateT.run_pure,
        authM5RecvTag_finishPure_cache false P p.tag schedRes]
      simp [proj, cacheAuthAdvKeysSlot]
  by_cases hH : sSt.halted = true
  · simp [proj, cacheAuthAdvKeysSlot, hH]
  · rw [ite_eq_right (by simpa [proj, cacheAuthAdvKeysSlot] using hH), ite_eq_right hH]
    cases q with
    | sendOPK u i bundle m0 m1 =>
      dsimp only
      cases bundle.opkB?.isNone
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact hSend (.sendOPK u i) u bundle m0 m1
      · simp [proj, cacheAuthAdvKeysSlot]
    | sendNoOPK u i bundle m0 m1 =>
      dsimp only
      cases bundle.opkB?.isSome
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact hSend (.sendNoOPK u i) u bundle m0 m1
      · simp [proj, cacheAuthAdvKeysSlot]
    | recvOPK k j o msg =>
      dsimp only
      rw [simulateQ_bind, StateT.run_bind, simulateQ_embedPrim_stateT P chal,
        show (proj sSt).1.mst = cacheAuthAdvKeysM5 P sSt.mst from rfl,
        simulateQ_prepareAuthM5RecvOPKPrim false S P k j o msg (cacheAuthAdvKeysM5 P sSt.mst) hVC hAdvC,
        map_pure, pure_bind, prepareAuthM5RecvOPKPure_cache false P k j o msg sSt.mst]
      cases hp : prepareAuthM5RecvOPKPure false P k j o msg sSt.mst with
      | none => simp [proj, cacheAuthAdvKeysSlot]
      | some p => obtain ⟨hTag, hVP⟩ := prepareAuthM5RecvOPKPure_valid false P k j o msg sSt.mst hV hp; exact hRecvCont p hTag hVP
    | recvNoOPK k j l msg =>
      dsimp only
      rw [simulateQ_bind, StateT.run_bind, simulateQ_embedPrim_stateT P chal,
        show (proj sSt).1.mst = cacheAuthAdvKeysM5 P sSt.mst from rfl,
        simulateQ_prepareAuthM5RecvNoOPKPrim false S P k j l msg (cacheAuthAdvKeysM5 P sSt.mst) hVC hAdvC,
        map_pure, pure_bind, prepareAuthM5RecvNoOPKPure_cache false P k j l msg sSt.mst]
      cases hp : prepareAuthM5RecvNoOPKPure false P k j l msg sSt.mst with
      | none => simp [proj, cacheAuthAdvKeysSlot]
      | some p => obtain ⟨hTag, hVP⟩ := prepareAuthM5RecvNoOPKPure_valid false P k j l msg sSt.mst hV hp; exact hRecvCont p hTag hVP
    | roRootQuery rk dh =>
      dsimp only [proj, cacheAuthAdvKeysSlot]
      by_cases hK : isTargetB2RootKey sSt.targetKey? rk = true
      · simp [hK]
      · simp only [hK, Bool.false_eq_true, ↓reduceIte]
        rw [simulateQ_bind, StateT.run_bind, simulateQ_embedPrim_stateT P chal,
          simulateQ_stepAuthM5OtherPrim false P .g4_fn (.roRootQuery rk dh) sSt.mst
            ⟨by simp [isAuthSendQuery], by simp [isAuthRecvQuery]⟩]
        simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp, simulateQ_pure, StateT.run_pure]; rfl
    | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
    | roQuery _ | revealDhSecrets =>
      dsimp only [proj, cacheAuthAdvKeysSlot]
      rw [simulateQ_bind, StateT.run_bind, simulateQ_embedPrim_stateT P chal,
        simulateQ_stepAuthM5OtherPrim false P .g4_fn _ sSt.mst
          ⟨by simp [isAuthSendQuery], by simp [isAuthRecvQuery]⟩]
      simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp, simulateQ_pure, StateT.run_pure]; rfl

/-- Real-challenger branch of `prfMkRecvStepChal` matches `authM5SlotHaltStep (.eagerMkSeed mkSeed)`. -/
private theorem simulateQ_prfMkRecvStepChal_real (S : Setup) (P : Primitives)
    (hWF : WellFormedPrimitivesδ P) (cSlot : Nat) (mkSeed : Bytes)
    (q : AuthQuery S) (sSt : AuthM5SlotState S)
    (hV : ValidAuthM5 S P sSt.mst)
    (hSeed : sSt.targetKey?.isSome = true → sSt.targetMkSeed? = some mkSeed) :
    let realChal : QueryImpl prfMsgKeysSpec ProbComp :=
      fun (.derive salt) => pure (P.deriveMsgKeys mkSeed (some salt.toList))
    let proj : AuthM5SlotState S → AuthM5SlotState S := fun st =>
      { cacheAuthAdvKeysSlot P st with targetMkSeed? := none }
    simulateQ (primBaseImpl P + realChal) (prfMkRecvStepChal S cSlot q (proj sSt)) =
      Prod.map id proj <$> authM5SlotHaltStep (.eagerMkSeed mkSeed) S P cSlot q sSt := by
  intro realChal proj
  have hForged : ∀ (drKey : DRKey) (p : PreparedAuthM5Recv S) (ms? : Option Bytes), ms? = some mkSeed →
      (fun r : Bool × List (List.Vector UInt8 32 × MessageKeys) => ((r.1, sSt.targetMkCache), r.2)) <$>
        (simulateQ ((primBaseImpl P).liftTarget (StateT (List (List.Vector UInt8 32 × MessageKeys)) ProbComp) +
          realChal.liftTarget (StateT (List (List.Vector UInt8 32 × MessageKeys)) ProbComp))
          (evalSlotTargetForgedChal drKey p)).run sSt.targetMkCache =
      (fun r : Bool × List (List.Vector UInt8 32 × MessageKeys) => ((r.1, r.2), r.2)) <$>
        evalSlotTargetForged P (.eagerMkSeed mkSeed) drKey p ms? sSt.targetMkCache := by
    intro drKey p ms? hMs
    rw [simulateQ_liftTarget_stateT_add]
    unfold evalSlotTargetForgedChal evalSlotTargetForged
    rw [simulateQ_bind, simulateQ_embedPrim, simulateQ_primQ_spqrInitRecv_m5, pure_bind]
    cases hSp : P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
    | none => simp
    | some sp =>
      rcases sp with ⟨_, spqrSalt?⟩; dsimp only
      have hEff := deriveMsgKeys_saltKeyB hWF mkSeed spqrSalt? (saltOK_of_spqrInitRecv hWF hSp)
      have hQ : simulateQ (primBaseImpl P + realChal) (mkChalQ (effectiveHkdfSaltBytes spqrSalt?)) =
          pure (P.deriveMsgKeys mkSeed (some (effectiveHkdfSaltBytes spqrSalt?).toList)) := by
        simp only [mkChalQ, simulateQ_query, QueryImpl.add_apply, OracleSpec.query_def,
          OracleQuery.cont_mk, OracleQuery.input_mk, id_map, realChal]
      rw [simulateQ_bind, hQ, pure_bind, simulateQ_bind, simulateQ_embedPrim, simulateQ_primQ_aeadDec_m5,
        pure_bind, simulateQ_pure, map_pure, map_pure, map_pure, hEff, hMs, Option.getD_some]
  have hG := simulateQ_prfMkRecvStepChal_gen S P (.eagerMkSeed mkSeed) id
    (realChal.liftTarget (StateT (List (List.Vector UInt8 32 × MessageKeys)) ProbComp))
    cSlot q sSt hV (some mkSeed) rfl
    (fun drKey p hSome => hForged drKey p sSt.targetMkSeed? (hSeed hSome))
    (fun drKey p => hForged drKey p (some mkSeed) rfl)
  have hProj := congrArg (Prod.map id Prod.fst <$> ·) hG
  have hId : ∀ {α : Type} (m : ProbComp α), (fun a => a) <$> m = m := fun m => id_map m
  have hM : Prod.map (α₁ := AuthResponse) id proj = fun a => (a.1, proj a.2) := rfl
  rw [hM]
  simpa only [proj, cacheAuthAdvKeysSlot, simulateQ_liftTarget_stateT_add, Functor.map_map, Function.comp, Prod.map,
      id_eq, Prod.mk.eta, hId] using hProj

private theorem authM5SlotHaltStep_eager_preserves_seed (S : Setup) (P : Primitives)
    (cSlot : Nat) (mkSeed : Bytes) (q : AuthQuery S) (sSt : AuthM5SlotState S)
    (hSeed : sSt.targetKey?.isSome = true → sSt.targetMkSeed? = some mkSeed) :
    ∀ x ∈ support (authM5SlotHaltStep (.eagerMkSeed mkSeed) S P cSlot q sSt),
      x.2.targetKey?.isSome = true → x.2.targetMkSeed? = some mkSeed := by
  intro x hx; unfold authM5SlotHaltStep at hx
  cases hH : sSt.halted
  · rw [hH] at hx; simp only [Bool.false_eq_true, ↓reduceIte] at hx
    have hRecv : ∀ p : PreparedAuthM5Recv S,
        ∀ res? ∈ support (evalAuthM5SlotHaltRecvSchedule P (.eagerMkSeed mkSeed) cSlot sSt p),
          match res? with
          | none => True
          | some (_, _, _, tk', ms', _, _) => tk'.isSome = true → ms' = some mkSeed := by
      intro p res? hres?; unfold evalAuthM5SlotHaltRecvSchedule at hres?; dsimp only at hres?
      cases hM : p.matchedSess? with
      | some s =>
        rw [hM] at hres?; dsimp only at hres?; cases hSE : p.sameEph
        · rw [hSE] at hres?; simp only [Bool.false_eq_true, ↓reduceIte] at hres?
          split at hres?
          · split at hres? <;> (simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hres?; rcases hres? with ⟨_, _, rfl⟩; exact hSeed)
          · split at hres?
            · simp only [MonadAttach.mem_support_bind, sampleSlotBirthMkSeed, support_pure, Set.mem_singleton_iff] at hres?
              rcases hres? with ⟨_, _, _, rfl, _, _, rfl⟩; intro _; rfl
            · simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hres?
              rcases hres? with ⟨_, _, rfl⟩; exact hSeed
        · rw [hSE] at hres?; simp only [↓reduceIte] at hres?
          cases hSp : P.spqrInitRecv s.drKey.pqrKey p.msg.pqRatchetMsg with
          | none => rw [hSp] at hres?; simp only [support_pure, Set.mem_singleton_iff] at hres?; subst hres?; exact hSeed
          | some sp => rcases sp with ⟨_, _⟩; rw [hSp] at hres?; dsimp only at hres?
                       split at hres? <;> (simp only [support_pure, Set.mem_singleton_iff] at hres?; subst hres?; exact hSeed)
      | none =>
        rw [hM] at hres?; dsimp only at hres?; rw [MonadAttach.mem_support_bind] at hres?
        rcases hres? with ⟨⟨drKey, _⟩, _, hres?⟩; dsimp only at hres?; cases hU : p.isUncorruptedHonestSender
        · rw [hU] at hres?; simp only [Bool.false_eq_true, ↓reduceIte] at hres?
          split at hres?
          · simp only [support_pure, Set.mem_singleton_iff] at hres?; subst hres?; trivial
          · rw [MonadAttach.mem_support_bind] at hres?; rcases hres? with ⟨_, _, hres?⟩
            cases hSp : P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
            | none => rw [hSp] at hres?; simp only [support_pure, Set.mem_singleton_iff] at hres?; subst hres?; exact hSeed
            | some sp => rcases sp with ⟨_, _⟩; rw [hSp] at hres?; dsimp only at hres?
                         cases hD : P.aeadDec _ _ _ <;> (rw [hD] at hres?; simp only [support_pure, Set.mem_singleton_iff] at hres?; subst hres?; exact hSeed)
        · rw [hU] at hres?; simp only [↓reduceIte] at hres?
          split at hres?
          · simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hres?; rcases hres? with ⟨_, _, rfl⟩; exact hSeed
          · split at hres?
            · split at hres? <;> (simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hres?; rcases hres? with ⟨_, _, rfl⟩; exact hSeed)
            · split at hres?
              · simp only [MonadAttach.mem_support_bind, sampleSlotBirthMkSeed, support_pure, Set.mem_singleton_iff] at hres?
                rcases hres? with ⟨_, _, _, rfl, _, _, rfl⟩; intro _; rfl
              · simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hres?; rcases hres? with ⟨_, _, rfl⟩; exact hSeed
    have hRecvQ : ∀ p? : Option (PreparedAuthM5Recv S),
        x ∈ support (match p? with
          | none => pure (AuthResponse.noneResp, sSt)
          | some p => evalAuthM5SlotHaltRecvSchedule P (.eagerMkSeed mkSeed) cSlot sSt p >>= fun res? =>
            match res? with
            | none => pure (AuthResponse.noneResp, { sSt with halted := true })
            | some (schedRes, nonB2', born', tk', ms', mkc', fS) =>
              let (resp, mst') := p.tag.finishPure false P schedRes
              pure (resp, ({
                mst := mst', nonB2RootKeys := nonB2', bornKeys := born',
                targetKey? := tk', targetMkSeed? := ms', targetMkCache := mkc',
                halted := false, forgedSlot := sSt.forgedSlot || fS } : AuthM5SlotState S))) →
        x.2.targetKey?.isSome = true → x.2.targetMkSeed? = some mkSeed := by
      intro p? hq
      cases p? with
      | none => simp only [support_pure, Set.mem_singleton_iff] at hq; subst hq; exact hSeed
      | some p =>
        rw [MonadAttach.mem_support_bind] at hq; rcases hq with ⟨r?, hr?, hq⟩
        have hR := hRecv p r? hr?
        cases r? with
        | none => simp only [support_pure, Set.mem_singleton_iff] at hq; subst hq; exact hSeed
        | some r => simp only [support_pure, Set.mem_singleton_iff] at hq; subst hq; exact hR
    cases q with
    | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ =>
      dsimp only at hx; split at hx
      · simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact hSeed
      · rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨p?, _, hx⟩
        cases p? with
        | none => simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact hSeed
        | some p =>
          dsimp only at hx; split at hx
          · simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact hSeed
          · rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨_, _, hx⟩
            simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact hSeed
    | recvOPK k j o msg => exact hRecvQ (prepareAuthM5RecvOPKPure false P k j o msg sSt.mst) hx
    | recvNoOPK k j l msg => exact hRecvQ (prepareAuthM5RecvNoOPKPure false P k j l msg sSt.mst) hx
    | roRootQuery _ _ =>
      dsimp only at hx; split at hx
      · simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact hSeed
      · rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨_, _, hx⟩
        simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact hSeed
    | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
    | roQuery _ | revealDhSecrets =>
      dsimp only at hx; rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨_, _, hx⟩
      simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact hSeed
  · rw [hH] at hx; simp only [↓reduceIte, support_pure, Set.mem_singleton_iff] at hx; subst hx; exact hSeed

/-- Ideal-challenger (`randChal`) branch of `prfMkRecvStepChal` matches `authM5SlotHaltStep .idealMk`. -/
private theorem simulateQ_prfMkRecvStepChal_ideal (S : Setup) (P : Primitives) (cSlot : Nat)
    (q : AuthQuery S) (sSt : AuthM5SlotState S) (hV : ValidAuthM5 S P sSt.mst) :
    let randChal : QueryImpl prfMsgKeysSpec
        (StateT (List (List.Vector UInt8 32 × MessageKeys)) ProbComp) :=
      fun (.derive salt) => do
        let cache ← get
        match cache.find? (fun (s, _) => s == salt) with
        | some (_, out) => return out
        | none =>
          let out ← liftM sampleMessageKeys80
          set ((salt, out) :: cache)
          return out
    let fullImpl := (primBaseImpl P).liftTarget
        (StateT (List (List.Vector UInt8 32 × MessageKeys)) ProbComp) + randChal
    let proj : AuthM5SlotState S → AuthM5SlotState S × List (List.Vector UInt8 32 × MessageKeys) :=
      fun st => ({ cacheAuthAdvKeysSlot P st with targetMkSeed? := none, targetMkCache := [] },
                 st.targetMkCache)
    (fun y => (y.1.1, (y.1.2, y.2))) <$>
      (simulateQ fullImpl (prfMkRecvStepChal S cSlot q (proj sSt).1)).run (proj sSt).2 =
    Prod.map id proj <$> authM5SlotHaltStep .idealMk S P cSlot q sSt := by
  intro randChal fullImpl proj
  have hForged : ∀ (drKey : DRKey) (p : PreparedAuthM5Recv S) (ms? : Option Bytes),
      (simulateQ fullImpl (evalSlotTargetForgedChal drKey p)).run sSt.targetMkCache =
      evalSlotTargetForged P .idealMk drKey p ms? sSt.targetMkCache := by
    intro drKey p _; unfold evalSlotTargetForgedChal evalSlotTargetForged
    rw [simulateQ_bind, StateT.run_bind, simulateQ_embedPrim_stateT P randChal,
      simulateQ_primQ_spqrInitRecv_m5, map_pure, pure_bind]
    cases P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
    | none => simp
    | some sp =>
      rcases sp with ⟨_, spqrSalt?⟩; dsimp only
      rw [simulateQ_bind, StateT.run_bind, simulateQ_mkChalQ_stateT P randChal]
      dsimp only [randChal, evalTargetMkCache]; rw [StateT.run_bind, StateT.run_get, pure_bind]
      cases sSt.targetMkCache.find? (fun (s, _) => s == effectiveHkdfSaltBytes spqrSalt?) with
      | some e =>
        rcases e with ⟨_, mk⟩
        rw [StateT.run_pure, pure_bind, simulateQ_bind, StateT.run_bind,
          simulateQ_embedPrim_stateT P randChal, simulateQ_primQ_aeadDec_m5, map_pure, pure_bind,
          simulateQ_pure, StateT.run_pure]; simp
      | none =>
        simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
          StateT.run_pure, bind_assoc, pure_bind]
        refine bind_congr fun mk => ?_
        rw [simulateQ_bind, StateT.run_bind, simulateQ_embedPrim_stateT P randChal,
          simulateQ_primQ_aeadDec_m5, map_pure, pure_bind, simulateQ_pure, StateT.run_pure]
  exact simulateQ_prfMkRecvStepChal_gen S P .idealMk (fun _ => []) randChal cSlot q sSt hV none rfl
    (fun drKey p _ => congrArg ((fun r => ((r.1, []), r.2)) <$> ·) (hForged drKey p sSt.targetMkSeed?))
    (fun drKey p => congrArg ((fun r => ((r.1, []), r.2)) <$> ·) (hForged drKey p none))

/-- **Recv-side `PrfMsgKeys` bound:** switches the target slot's message keys from
    `P.deriveMsgKeys mkSeed spqrSalt?` (uniform `mkSeed`) to lazy uniform `MessageKeys`. -/
theorem sum_slotHalt_idealCk_sub_idealMk_le (S : Setup) (P : Primitives)
    (hWF : WellFormedPrimitivesδ P) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b) :
    ∑ cSlot ∈ Finset.range S.N_recv_tot,
        (𝒟[runAuthM5SlotHalt (.sampleMkSeed sampleBytes32) S P A.1 cSlot] {true}).toReal -
      ∑ cSlot ∈ Finset.range S.N_recv_tot,
        (𝒟[runAuthM5SlotHalt .idealMk S P A.1 cSlot] {true}).toReal ≤
      (S.N_recv_tot : ℝ) * (PrfMsgKeys P (prfMkRecvReductionAuth1Key S b A)).toReal := by
  by_cases hN : S.N_recv_tot = 0
  · simp [hN]
  · have hPos : 0 < S.N_recv_tot := Nat.pos_of_ne_zero hN
    let randChal : QueryImpl prfMsgKeysSpec
        (StateT (List (List.Vector UInt8 32 × MessageKeys)) ProbComp) :=
      fun (.derive salt) => do
        let cache ← get
        match cache.find? (fun (s, _) => s == salt) with
        | some (_, out) => return out
        | none =>
          let out ← liftM sampleMessageKeys80
          set ((salt, out) :: cache)
          return out
    let fBranch : Bool → ProbComp Bool := fun coin =>
      if coin then do
        let mkSeed ← sampleBytes32
        let impl : QueryImpl prfMsgKeysSpec
            (StateT (List (List.Vector UInt8 32 × MessageKeys)) ProbComp) :=
          fun (.derive salt) => pure (P.deriveMsgKeys mkSeed (some salt.toList))
        let fullImpl := (primBaseImpl P).liftTarget
            (StateT (List (List.Vector UInt8 32 × MessageKeys)) ProbComp) + impl
        let (b', _) ← (simulateQ fullImpl (prfMkRecvReductionAuth1Key S b A).run).run []
        pure b'
      else do
        let _mkSeed ← sampleBytes32
        let fullImpl := (primBaseImpl P).liftTarget
            (StateT (List (List.Vector UInt8 32 × MessageKeys)) ProbComp) + randChal
        let (b', _) ← (simulateQ fullImpl (prfMkRecvReductionAuth1Key S b A).run).run []
        pure b'
    have hExp : prfMsgKeysExp P (prfMkRecvReductionAuth1Key S b A) =
        (do let coin ← $ᵗ Bool; let b' ← fBranch coin; return (b' == coin)) := by
      unfold prfMsgKeysExp
      refine bind_congr fun coin => ?_
      cases coin
      · simp only [fBranch, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]; rfl
      · simp only [fBranch, ↓reduceIte, bind_assoc, pure_bind]
    have hTrue : 𝒟[fBranch true] =
        𝒟[sampleIndexRange S.N_recv_tot >>= fun cSlot =>
            runAuthM5SlotHalt (.sampleMkSeed sampleBytes32) S P A.1 cSlot] := by
      simp only [fBranch, ↓reduceIte]
      have h1 : ∀ mkSeed : Bytes,
          𝒟[(let impl : QueryImpl prfMsgKeysSpec
                (StateT (List (List.Vector UInt8 32 × MessageKeys)) ProbComp) :=
              fun (.derive salt) => pure (P.deriveMsgKeys mkSeed (some salt.toList))
             let fullImpl := (primBaseImpl P).liftTarget
                (StateT (List (List.Vector UInt8 32 × MessageKeys)) ProbComp) + impl
             (simulateQ fullImpl (prfMkRecvReductionAuth1Key S b A).run).run [] >>= fun x => pure x.1)] =
          𝒟[sampleIndexRange S.N_recv_tot >>= fun cSlot =>
              runAuthM5SlotHalt (.eagerMkSeed mkSeed) S P A.1 cSlot] := by
        intro mkSeed
        let realChal : QueryImpl prfMsgKeysSpec ProbComp :=
          fun (.derive salt) => pure (P.deriveMsgKeys mkSeed (some salt.toList))
        have hLift : (fun (.derive salt) => (pure (P.deriveMsgKeys mkSeed (some salt.toList)) :
            StateT (List (List.Vector UInt8 32 × MessageKeys)) ProbComp MessageKeys)) =
            realChal.liftTarget (StateT (List (List.Vector UInt8 32 × MessageKeys)) ProbComp) := by
          funext q; cases q; rfl
        dsimp only; rw [hLift, simulateQ_liftTarget_stateless_m5 P realChal, bind_map_left, bind_pure]
        unfold prfMkRecvReductionAuth1Key runAuthM5SlotHalt; dsimp only
        rw [simulateQ_bind, simulateQ_embedPrim, simulateQ_embedUnif]
        apply OracleComp.evalDist_bind_congr_of_support; intro cSlot _
        rw [simulateQ_bind, simulateQ_embedPrim, simulateQ_embedUnif]
        apply OracleComp.evalDist_bind_congr_of_support ($ᵗ Bool); intro secb _
        rw [simulateQ_bind, simulateQ_runWithChalStepM5_stateless P realChal]
        simp only [simulateQ_pure]
        let proj : AuthM5SlotState S → AuthM5SlotState S := fun st =>
          { cacheAuthAdvKeysSlot P st with targetMkSeed? := none }
        have hProj := evalDist_proj_inv_obs_m5
          (proj := proj)
          (Inv := fun sSt : AuthM5SlotState S => ValidAuthM5 S P sSt.mst ∧
            (sSt.targetKey?.isSome = true → sSt.targetMkSeed? = some mkSeed))
          (impl1 := fun q => StateT.mk (authM5SlotHaltStep (.eagerMkSeed mkSeed) S P cSlot q))
          (impl2 := fun q => StateT.mk (fun s => simulateQ (primBaseImpl P + realChal) (prfMkRecvStepChal S cSlot q s)))
          (fun gq sSt hI => ⟨fun f => by
            have hSim := simulateQ_prfMkRecvStepChal_real S P hWF cSlot mkSeed gq sSt hI.1 hI.2
            dsimp only at hSim
            simp only [StateT.run_mk]
            rw [show simulateQ (primBaseImpl P + realChal) (prfMkRecvStepChal S cSlot gq (proj sSt)) =
                Prod.map id proj <$> authM5SlotHaltStep (.eagerMkSeed mkSeed) S P cSlot gq sSt from hSim,
              bind_map_left]; rfl,
            fun x hx => by
              rw [StateT.run_mk] at hx
              exact ⟨authM5SlotHaltStep_preserves_valid (.eagerMkSeed mkSeed) S P cSlot gq sSt hI.1 x hx,
                authM5SlotHaltStep_eager_preserves_seed S P cSlot mkSeed gq sSt hI.2 x hx⟩⟩)
          A.1.run (AuthM5SlotState.empty S secb)
          ⟨validAuthM5_empty S P secb, by simp [AuthM5SlotState.empty]⟩
          (fun x => pure x.2.forgedSlot) (fun x => pure x.2.forgedSlot)
          (fun _ _ => rfl)
        have hEmp : proj (AuthM5SlotState.empty S secb) = AuthM5SlotState.empty S secb := by
          dsimp only [proj]; rw [cacheAuthAdvKeysSlot_empty]; rfl
        simpa only [hEmp] using hProj
      rw [OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ (fun mkSeed _ => h1 mkSeed),
        OracleComp.evalDist_bind_bind_swap sampleBytes32 (sampleIndexRange S.N_recv_tot)]
      exact OracleComp.evalDist_bind_congr_of_support (sampleIndexRange S.N_recv_tot) _ _
        (fun cSlot _ => evalDist_slotEager_eq_slotHalt sampleBytes32 S P A.1 cSlot)
    have hFalse : 𝒟[fBranch false] =
        𝒟[sampleIndexRange S.N_recv_tot >>= fun cSlot =>
            runAuthM5SlotHalt .idealMk S P A.1 cSlot] := by
      simp only [fBranch, Bool.false_eq_true, ↓reduceIte]
      rw [OracleComp.evalDist_bind_const sampleBytes32]
      let fullImpl := (primBaseImpl P).liftTarget
          (StateT (List (List.Vector UInt8 32 × MessageKeys)) ProbComp) + randChal
      unfold prfMkRecvReductionAuth1Key runAuthM5SlotHalt; dsimp only
      rw [simulateQ_bind, StateT.run_bind, simulateQ_embedPrim_stateT P randChal,
        simulateQ_embedUnif, bind_map_left, bind_assoc]
      apply OracleComp.evalDist_bind_congr_of_support; intro cSlot _
      rw [simulateQ_bind, StateT.run_bind, simulateQ_embedPrim_stateT P randChal,
        simulateQ_embedUnif, bind_map_left, bind_assoc]
      apply OracleComp.evalDist_bind_congr_of_support ($ᵗ Bool); intro secb _
      rw [simulateQ_bind, StateT.run_bind,
        simulateQ_runWithChalStepM5_stateT P randChal (prfMkRecvStepChal S cSlot),
        bind_map_left, bind_assoc]
      simp only [simulateQ_pure, StateT.run_pure, pure_bind]
      let proj : AuthM5SlotState S → AuthM5SlotState S × List (List.Vector UInt8 32 × MessageKeys) :=
        fun st => ({ cacheAuthAdvKeysSlot P st with targetMkSeed? := none, targetMkCache := [] },
                   st.targetMkCache)
      have hProj := evalDist_proj_inv_obs_m5
        (proj := proj)
        (Inv := fun sSt : AuthM5SlotState S => ValidAuthM5 S P sSt.mst)
        (impl1 := fun q => StateT.mk (authM5SlotHaltStep .idealMk S P cSlot q))
        (impl2 := fun q => StateT.mk fun s =>
          (fun y => (y.1.1, (y.1.2, y.2))) <$> (simulateQ fullImpl (prfMkRecvStepChal S cSlot q s.1)).run s.2)
        (fun gq sSt hV => ⟨fun f => by
          have hSim := simulateQ_prfMkRecvStepChal_ideal S P cSlot gq sSt hV
          dsimp only at hSim
          simp only [StateT.run_mk]
          rw [show (fun y => (y.1.1, (y.1.2, y.2))) <$> (simulateQ fullImpl (prfMkRecvStepChal S cSlot gq (proj sSt).1)).run (proj sSt).2 =
              Prod.map id proj <$> authM5SlotHaltStep .idealMk S P cSlot gq sSt from hSim, bind_map_left]; rfl,
          fun x hx => by
            rw [StateT.run_mk] at hx
            exact authM5SlotHaltStep_preserves_valid .idealMk S P cSlot gq sSt hV x hx⟩)
        A.1.run (AuthM5SlotState.empty S secb) (validAuthM5_empty S P secb)
        (fun x => pure x.2.forgedSlot) (fun x => pure x.2.1.forgedSlot)
        (fun _ _ => rfl)
      have hEmp : proj (AuthM5SlotState.empty S secb) = (AuthM5SlotState.empty S secb, []) := by
        dsimp only [proj]; rw [cacheAuthAdvKeysSlot_empty]; rfl
      simpa only [hEmp] using hProj
    have hBias := evalDist_bool_coin_eq_abs_sub fBranch
    rw [hTrue, hFalse,
      evalDist_sampleIndexRange_bind_true S.N_recv_tot hPos,
      evalDist_sampleIndexRange_bind_true S.N_recv_tot hPos] at hBias
    unfold PrfMsgKeys; rw [hExp, hBias]; exact sum_sub_le_mul_of_div_abs S.N_recv_tot hPos _ _

/-! ## Section 3: Global MK-table (`runAuthM5GlobalMk`), single-MK-birth game (`runAuthM5MkBirth`), and sum swap -/

/-- Records `mkKey` in `bornMkKeys` (assigning birth index `bornMkKeys.length` if new) and returns its index. -/
@[expose] def recordMkKey {S : Setup} (bornMkKeys : List (MkKey S × Nat)) (mkKey : MkKey S) :
    Nat × List (MkKey S × Nat) :=
  match bornMkKeys.find? (fun p => p.1 == mkKey) with
  | some (_, idx) => (idx, bornMkKeys)
  | none => (bornMkKeys.length, (mkKey, bornMkKeys.length) :: bornMkKeys)

/-- Lazy random table of message keys indexed by `(BKey S, effectiveHkdfSalt)`. -/
@[expose] def evalGlobalMkCache {S : Setup}
    (cache : List (MkKey S × MessageKeys)) (mkKey : MkKey S) :
    ProbComp (MessageKeys × List (MkKey S × MessageKeys)) :=
  match cache.find? (fun (k, _) => k == mkKey) with
  | some (_, mk) => pure (mk, cache)
  | none => do
    let mk ← sampleMessageKeys80
    pure (mk, (mkKey, mk) :: cache)

/-- State for the global Branch-B ideal-MK game (`runAuthM5GlobalMk`). -/
structure AuthM5GlobalMkState (S : Setup) where
  mst             : AuthM5State S
  nonB2RootKeys   : List Bytes := []
  bornKeys        : List (BKey S × Nat) := []
  bornMkKeys      : List (MkKey S × Nat) := []
  globalMkCache   : List (MkKey S × MessageKeys) := []
  forgedSlots     : List Nat := []
  forgedMkIndices : List Nat := []

@[expose] def AuthM5GlobalMkState.empty (S : Setup) (secb : Bool) : AuthM5GlobalMkState S :=
  { mst := AuthM5State.empty S secb }

@[expose] def evalAuthM5GlobalMkRecvSchedule {S : Setup} (P : Primitives)
    (gSt : AuthM5GlobalMkState S) (p : PreparedAuthM5Recv S) :
    ProbComp (AuthM5RecvScheduleRes S × List Bytes × List (BKey S × Nat) ×
      List (MkKey S × Nat) × List (MkKey S × MessageKeys) × List Nat × List Nat) :=
  let mst := gSt.mst
  let st := p.hstDec.base
  match p.matchedSess? with
  | some s =>
    let drKey := s.drKey
    if p.sameEph then
      match P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
      | none =>
        pure ((none, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
          gSt.nonB2RootKeys, gSt.bornKeys, gSt.bornMkKeys, gSt.globalMkCache,
          gSt.forgedSlots, gSt.forgedMkIndices)
      | some (_, spqrSalt?) =>
        if sameSaltKey spqrSalt? s.spqrSalt? && p.ad == s.ad && p.msg.aeadCt == s.aeadCt then
          pure ((some (drKey, s.rk1, s.ck1_1, s.msgPlain),
            st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
            gSt.nonB2RootKeys, gSt.bornKeys, gSt.bornMkKeys, gSt.globalMkCache,
            gSt.forgedSlots, gSt.forgedMkIndices)
        else
          pure ((none, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
            gSt.nonB2RootKeys, gSt.bornKeys, gSt.bornMkKeys, gSt.globalMkCache,
            gSt.forgedSlots, gSt.forgedMkIndices)
    else
      let bk : BKey S := .inl (s.sid, p.dhRatchet)
      let (slotIdx, bornKeys') := recordBKey gSt.bornKeys bk
      evalIdealRootCache mst.idealRootCache s.sid p.dhRatchet >>= fun (_, irc') =>
      match P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
      | none =>
        pure ((none, st.roCache, st.rootRoCache, irc', mst.mkSaltCache),
          gSt.nonB2RootKeys, bornKeys', gSt.bornMkKeys, gSt.globalMkCache,
          gSt.forgedSlots, gSt.forgedMkIndices)
      | some (_, spqrSalt?) =>
        let mkKey : MkKey S := (bk, effectiveHkdfSaltBytes spqrSalt?)
        let (mkIdx, bornMkKeys') := recordMkKey gSt.bornMkKeys mkKey
        evalGlobalMkCache gSt.globalMkCache mkKey >>= fun (mk, mkCache') =>
        let fB := (P.aeadDec mk p.ad p.msg.aeadCt).isSome
        let forgedSlots' := if fB then slotIdx :: gSt.forgedSlots else gSt.forgedSlots
        let forgedMk' := if fB then mkIdx :: gSt.forgedMkIndices else gSt.forgedMkIndices
        pure ((none, st.roCache, st.rootRoCache, irc', mst.mkSaltCache),
          gSt.nonB2RootKeys, bornKeys', bornMkKeys', mkCache', forgedSlots', forgedMk')
  | none =>
    evalHkdfOrRo true P st.roCache p.secrets >>= fun (drKey, roCache') =>
    evalRootKdfOrRo true P st.rootRoCache drKey.rootKey p.dhRatchet >>= fun ((rk1, ck1_0), rootRoCache') =>
    if p.isUncorruptedHonestSender then
      if gSt.nonB2RootKeys.contains drKey.rootKey then
        pure ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
          gSt.nonB2RootKeys, gSt.bornKeys, gSt.bornMkKeys, gSt.globalMkCache,
          gSt.forgedSlots, gSt.forgedMkIndices)
      else
        let bk : BKey S := .inr (drKey.rootKey, p.dhRatchet)
        let (slotIdx, bornKeys') := recordBKey gSt.bornKeys bk
        match P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
        | none =>
          pure ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
            gSt.nonB2RootKeys, bornKeys', gSt.bornMkKeys, gSt.globalMkCache,
            gSt.forgedSlots, gSt.forgedMkIndices)
        | some (_, spqrSalt?) =>
          let mkKey : MkKey S := (bk, effectiveHkdfSaltBytes spqrSalt?)
          let (mkIdx, bornMkKeys') := recordMkKey gSt.bornMkKeys mkKey
          evalGlobalMkCache gSt.globalMkCache mkKey >>= fun (mk, mkCache') =>
          let fB := (P.aeadDec mk p.ad p.msg.aeadCt).isSome
          let forgedSlots' := if fB then slotIdx :: gSt.forgedSlots else gSt.forgedSlots
          let forgedMk' := if fB then mkIdx :: gSt.forgedMkIndices else gSt.forgedMkIndices
          pure ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
            gSt.nonB2RootKeys, bornKeys', bornMkKeys', mkCache', forgedSlots', forgedMk')
    else
      let nonB2' := drKey.rootKey :: gSt.nonB2RootKeys
      let mkSeed := P.chainKdfSeed ck1_0
      let ck1_1 := P.chainKdfNext ck1_0
      match P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
      | none =>
        pure ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
          nonB2', gSt.bornKeys, gSt.bornMkKeys, gSt.globalMkCache,
          gSt.forgedSlots, gSt.forgedMkIndices)
      | some (_, spqrSalt?) =>
        match P.aeadDec (P.deriveMsgKeys mkSeed spqrSalt?) p.ad p.msg.aeadCt with
        | none =>
          pure ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
            nonB2', gSt.bornKeys, gSt.bornMkKeys, gSt.globalMkCache,
            gSt.forgedSlots, gSt.forgedMkIndices)
        | some pt =>
          pure ((some (drKey, rk1, ck1_1, pt),
            roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
            nonB2', gSt.bornKeys, gSt.bornMkKeys, gSt.globalMkCache,
            gSt.forgedSlots, gSt.forgedMkIndices)

@[expose] def authM5GlobalMkStep (S : Setup) (P : Primitives) (q : AuthQuery S)
    (gSt : AuthM5GlobalMkState S) : ProbComp (AuthResponse × AuthM5GlobalMkState S) :=
  match q with
  | .sendOPK u i bundle m0 m1 =>
    if bundle.opkB?.isNone then pure (.noneResp, gSt)
    else
      prepareAuthM5SendPure false false P (.sendOPK u i) u bundle m0 m1 gSt.mst >>= fun p? =>
      match p? with
      | none => pure (.noneResp, gSt)
      | some p =>
        finishUnifSendPure P p gSt.mst gSt.nonB2RootKeys >>= fun (resp, mst', nonB2') =>
        pure (resp, { gSt with mst := mst', nonB2RootKeys := nonB2' })
  | .sendNoOPK u i bundle m0 m1 =>
    if bundle.opkB?.isSome then pure (.noneResp, gSt)
    else
      prepareAuthM5SendPure false false P (.sendNoOPK u i) u bundle m0 m1 gSt.mst >>= fun p? =>
      match p? with
      | none => pure (.noneResp, gSt)
      | some p =>
        finishUnifSendPure P p gSt.mst gSt.nonB2RootKeys >>= fun (resp, mst', nonB2') =>
        pure (resp, { gSt with mst := mst', nonB2RootKeys := nonB2' })
  | .recvOPK k j o msg =>
    match prepareAuthM5RecvOPKPure false P k j o msg gSt.mst with
    | none => pure (.noneResp, gSt)
    | some p =>
      evalAuthM5GlobalMkRecvSchedule P gSt p >>= fun (schedRes, nonB2', born', bornMk', mkc', fS', fMk') =>
      let (resp, mst') := p.tag.finishPure false P schedRes
      pure (resp, {
        mst := mst', nonB2RootKeys := nonB2', bornKeys := born', bornMkKeys := bornMk',
        globalMkCache := mkc', forgedSlots := fS', forgedMkIndices := fMk' })
  | .recvNoOPK k j l msg =>
    match prepareAuthM5RecvNoOPKPure false P k j l msg gSt.mst with
    | none => pure (.noneResp, gSt)
    | some p =>
      evalAuthM5GlobalMkRecvSchedule P gSt p >>= fun (schedRes, nonB2', born', bornMk', mkc', fS', fMk') =>
      let (resp, mst') := p.tag.finishPure false P schedRes
      pure (resp, {
        mst := mst', nonB2RootKeys := nonB2', bornKeys := born', bornMkKeys := bornMk',
        globalMkCache := mkc', forgedSlots := fS', forgedMkIndices := fMk' })
  | .roRootQuery rk dh =>
    authM5Step .g4_fn false S P (.roRootQuery rk dh) gSt.mst >>= fun (resp, mst') =>
    pure (resp, { gSt with mst := mst', nonB2RootKeys := rk :: gSt.nonB2RootKeys })
  | q_other =>
    authM5Step .g4_fn false S P q_other gSt.mst >>= fun (resp, mst') =>
    pure (resp, { gSt with mst := mst' })

@[expose] def runAuthM5GlobalMk (S : Setup) (P : Primitives) (A : AuthAdversary S) :
    ProbComp (AuthM5GlobalMkState S) := do
  let secb ← $ᵗ Bool
  let impl :=
    (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5GlobalMkState S) ProbComp) +
    (fun q => StateT.mk (authM5GlobalMkStep S P q))
  let (_, finalSt) ← (simulateQ impl A.run).run (AuthM5GlobalMkState.empty S secb)
  return finalSt

/-- Single-MK-birth-index Branch-B forgery state on top of `G4_unifSend` (uses ONE fresh
    `sampleMessageKeys80` for MK birth index `j_mk`, never halts). -/
structure AuthM5MkBirthState (S : Setup) where
  mst           : AuthM5State S
  nonB2RootKeys : List Bytes := []
  bornMkKeys    : List (MkKey S) := []
  targetMkKey?  : Option (MkKey S) := none
  targetMk?     : Option MessageKeys := none
  forgedMk      : Bool := false

@[expose] def AuthM5MkBirthState.empty (S : Setup) (secb : Bool) : AuthM5MkBirthState S :=
  { mst := AuthM5State.empty S secb }

@[expose] def evalAuthM5MkBirthRecvSchedule {S : Setup} (P : Primitives) (j_mk : Nat)
    (mSt : AuthM5MkBirthState S) (p : PreparedAuthM5Recv S) :
    ProbComp (AuthM5RecvScheduleRes S × List Bytes × List (MkKey S) ×
      Option (MkKey S) × Option MessageKeys × Bool) :=
  let mst := mSt.mst
  let st := p.hstDec.base
  match p.matchedSess? with
  | some s =>
    let drKey := s.drKey
    if p.sameEph then
      match P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
      | none =>
        pure ((none, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
          mSt.nonB2RootKeys, mSt.bornMkKeys, mSt.targetMkKey?, mSt.targetMk?, false)
      | some (_, spqrSalt?) =>
        if sameSaltKey spqrSalt? s.spqrSalt? && p.ad == s.ad && p.msg.aeadCt == s.aeadCt then
          pure ((some (drKey, s.rk1, s.ck1_1, s.msgPlain),
            st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
            mSt.nonB2RootKeys, mSt.bornMkKeys, mSt.targetMkKey?, mSt.targetMk?, false)
        else
          pure ((none, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
            mSt.nonB2RootKeys, mSt.bornMkKeys, mSt.targetMkKey?, mSt.targetMk?, false)
    else
      let bk : BKey S := .inl (s.sid, p.dhRatchet)
      evalIdealRootCache mst.idealRootCache s.sid p.dhRatchet >>= fun (_, irc') =>
      match P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
      | none =>
        pure ((none, st.roCache, st.rootRoCache, irc', mst.mkSaltCache),
          mSt.nonB2RootKeys, mSt.bornMkKeys, mSt.targetMkKey?, mSt.targetMk?, false)
      | some (_, spqrSalt?) =>
        let mkKey : MkKey S := (bk, effectiveHkdfSaltBytes spqrSalt?)
        if mSt.bornMkKeys.contains mkKey then
          if mSt.targetMkKey? == some mkKey then
            let fMk := match mSt.targetMk? with
              | some mk => (P.aeadDec mk p.ad p.msg.aeadCt).isSome
              | none => false
            pure ((none, st.roCache, st.rootRoCache, irc', mst.mkSaltCache),
              mSt.nonB2RootKeys, mSt.bornMkKeys, mSt.targetMkKey?, mSt.targetMk?, fMk)
          else
            pure ((none, st.roCache, st.rootRoCache, irc', mst.mkSaltCache),
              mSt.nonB2RootKeys, mSt.bornMkKeys, mSt.targetMkKey?, mSt.targetMk?, false)
        else
          let bornMk' := mkKey :: mSt.bornMkKeys
          if mSt.bornMkKeys.length == j_mk then
            sampleMessageKeys80 >>= fun mk =>
            let fMk := (P.aeadDec mk p.ad p.msg.aeadCt).isSome
            pure ((none, st.roCache, st.rootRoCache, irc', mst.mkSaltCache),
              mSt.nonB2RootKeys, bornMk', some mkKey, some mk, fMk)
          else
            pure ((none, st.roCache, st.rootRoCache, irc', mst.mkSaltCache),
              mSt.nonB2RootKeys, bornMk', mSt.targetMkKey?, mSt.targetMk?, false)
  | none =>
    evalHkdfOrRo true P st.roCache p.secrets >>= fun (drKey, roCache') =>
    evalRootKdfOrRo true P st.rootRoCache drKey.rootKey p.dhRatchet >>= fun ((rk1, ck1_0), rootRoCache') =>
    if p.isUncorruptedHonestSender then
      if mSt.nonB2RootKeys.contains drKey.rootKey then
        pure ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
          mSt.nonB2RootKeys, mSt.bornMkKeys, mSt.targetMkKey?, mSt.targetMk?, false)
      else
        let bk : BKey S := .inr (drKey.rootKey, p.dhRatchet)
        match P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
        | none =>
          pure ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
            mSt.nonB2RootKeys, mSt.bornMkKeys, mSt.targetMkKey?, mSt.targetMk?, false)
        | some (_, spqrSalt?) =>
          let mkKey : MkKey S := (bk, effectiveHkdfSaltBytes spqrSalt?)
          if mSt.bornMkKeys.contains mkKey then
            if mSt.targetMkKey? == some mkKey then
              let fMk := match mSt.targetMk? with
                | some mk => (P.aeadDec mk p.ad p.msg.aeadCt).isSome
                | none => false
              pure ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
                mSt.nonB2RootKeys, mSt.bornMkKeys, mSt.targetMkKey?, mSt.targetMk?, fMk)
            else
              pure ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
                mSt.nonB2RootKeys, mSt.bornMkKeys, mSt.targetMkKey?, mSt.targetMk?, false)
          else
            let bornMk' := mkKey :: mSt.bornMkKeys
            if mSt.bornMkKeys.length == j_mk then
              sampleMessageKeys80 >>= fun mk =>
              let fMk := (P.aeadDec mk p.ad p.msg.aeadCt).isSome
              pure ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
                mSt.nonB2RootKeys, bornMk', some mkKey, some mk, fMk)
            else
              pure ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
                mSt.nonB2RootKeys, bornMk', mSt.targetMkKey?, mSt.targetMk?, false)
    else
      let nonB2' := drKey.rootKey :: mSt.nonB2RootKeys
      let mkSeed := P.chainKdfSeed ck1_0
      let ck1_1 := P.chainKdfNext ck1_0
      match P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
      | none =>
        pure ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
          nonB2', mSt.bornMkKeys, mSt.targetMkKey?, mSt.targetMk?, false)
      | some (_, spqrSalt?) =>
        match P.aeadDec (P.deriveMsgKeys mkSeed spqrSalt?) p.ad p.msg.aeadCt with
        | none =>
          pure ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
            nonB2', mSt.bornMkKeys, mSt.targetMkKey?, mSt.targetMk?, false)
        | some pt =>
          pure ((some (drKey, rk1, ck1_1, pt),
            roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
            nonB2', mSt.bornMkKeys, mSt.targetMkKey?, mSt.targetMk?, false)

@[expose] def authM5MkBirthStep (S : Setup) (P : Primitives) (j_mk : Nat) (q : AuthQuery S)
    (mSt : AuthM5MkBirthState S) : ProbComp (AuthResponse × AuthM5MkBirthState S) :=
  match q with
  | .sendOPK u i bundle m0 m1 =>
    if bundle.opkB?.isNone then pure (.noneResp, mSt)
    else
      prepareAuthM5SendPure false false P (.sendOPK u i) u bundle m0 m1 mSt.mst >>= fun p? =>
      match p? with
      | none => pure (.noneResp, mSt)
      | some p =>
        finishUnifSendPure P p mSt.mst mSt.nonB2RootKeys >>= fun (resp, mst', nonB2') =>
        pure (resp, { mSt with mst := mst', nonB2RootKeys := nonB2' })
  | .sendNoOPK u i bundle m0 m1 =>
    if bundle.opkB?.isSome then pure (.noneResp, mSt)
    else
      prepareAuthM5SendPure false false P (.sendNoOPK u i) u bundle m0 m1 mSt.mst >>= fun p? =>
      match p? with
      | none => pure (.noneResp, mSt)
      | some p =>
        finishUnifSendPure P p mSt.mst mSt.nonB2RootKeys >>= fun (resp, mst', nonB2') =>
        pure (resp, { mSt with mst := mst', nonB2RootKeys := nonB2' })
  | .recvOPK k j o msg =>
    match prepareAuthM5RecvOPKPure false P k j o msg mSt.mst with
    | none => pure (.noneResp, mSt)
    | some p =>
      evalAuthM5MkBirthRecvSchedule P j_mk mSt p >>= fun (schedRes, nonB2', bornMk', tk', mk', fMk) =>
      let (resp, mst') := p.tag.finishPure false P schedRes
      pure (resp, {
        mst := mst', nonB2RootKeys := nonB2', bornMkKeys := bornMk',
        targetMkKey? := tk', targetMk? := mk', forgedMk := mSt.forgedMk || fMk })
  | .recvNoOPK k j l msg =>
    match prepareAuthM5RecvNoOPKPure false P k j l msg mSt.mst with
    | none => pure (.noneResp, mSt)
    | some p =>
      evalAuthM5MkBirthRecvSchedule P j_mk mSt p >>= fun (schedRes, nonB2', bornMk', tk', mk', fMk) =>
      let (resp, mst') := p.tag.finishPure false P schedRes
      pure (resp, {
        mst := mst', nonB2RootKeys := nonB2', bornMkKeys := bornMk',
        targetMkKey? := tk', targetMk? := mk', forgedMk := mSt.forgedMk || fMk })
  | .roRootQuery rk dh =>
    authM5Step .g4_fn false S P (.roRootQuery rk dh) mSt.mst >>= fun (resp, mst') =>
    pure (resp, { mSt with mst := mst', nonB2RootKeys := rk :: mSt.nonB2RootKeys })
  | q_other =>
    authM5Step .g4_fn false S P q_other mSt.mst >>= fun (resp, mst') =>
    pure (resp, { mSt with mst := mst' })

@[expose] def runAuthM5MkBirth (S : Setup) (P : Primitives) (A : AuthAdversary S)
    (j_mk : Nat) : ProbComp Bool := do
  let secb ← $ᵗ Bool
  let impl :=
    (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5MkBirthState S) ProbComp) +
    (fun q => StateT.mk (authM5MkBirthStep S P j_mk q))
  let (_, finalSt) ← (simulateQ impl A.run).run (AuthM5MkBirthState.empty S secb)
  return finalSt.forgedMk

private theorem recordMkKey_spec {S : Setup} (born : List (MkKey S × Nat)) (mkKey : MkKey S)
    (hLt : ∀ p ∈ born, p.2 < born.length)
    (hBij : ∀ k1 i1 k2 i2, (k1, i1) ∈ born → (k2, i2) ∈ born → (k1 = k2 ↔ i1 = i2)) :
    let r := recordMkKey born mkKey
    r.1 < r.2.length ∧
    (r.2.length = born.length ∨ r.2.length = born.length + 1) ∧
    (∀ p ∈ r.2, p.2 < r.2.length) ∧
    (∀ k1 i1 k2 i2, (k1, i1) ∈ r.2 → (k2, i2) ∈ r.2 → (k1 = k2 ↔ i1 = i2)) ∧
    r.2.map Prod.fst = (if (born.map Prod.fst).contains mkKey then born.map Prod.fst else mkKey :: born.map Prod.fst) ∧
    (∀ j, (r.2.find? (fun p => p.2 == j)).map Prod.fst =
      if (born.map Prod.fst).contains mkKey then (born.find? (fun p => p.2 == j)).map Prod.fst
      else if born.length == j then some mkKey else (born.find? (fun p => p.2 == j)).map Prod.fst) ∧
    (∀ j, (r.1 == j) = ((r.2.find? (fun p => p.2 == j)).map Prod.fst == some mkKey)) ∧
    (mkKey, r.1) ∈ r.2 ∧
    (∀ p ∈ born, p ∈ r.2) := by
  unfold recordMkKey
  cases hF : born.find? (fun p => p.1 == mkKey) with
  | some p =>
    rcases p with ⟨k0, idx⟩
    have hMem : (k0, idx) ∈ born := List.mem_of_find?_eq_some hF
    have hEq : k0 = mkKey := by have h := List.find?_some hF; exact beq_iff_eq.mp h
    subst hEq
    have hCont : (born.map Prod.fst).contains k0 = true :=
      List.contains_iff_mem.mpr (List.mem_map.mpr ⟨(k0, idx), hMem, rfl⟩)
    refine ⟨hLt _ hMem, Or.inl rfl, hLt, hBij, by simp only [hCont, ↓reduceIte], fun j => by simp only [hCont, ↓reduceIte], fun j => ?_, hMem, fun _ h => h⟩
    by_cases hJ : idx = j
    · subst hJ
      have hFind : ∃ p', born.find? (fun p => p.2 == idx) = some p' :=
        Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨(k0, idx), hMem, by simp⟩)
      rcases hFind with ⟨⟨k', i'⟩, hF'⟩
      have hMem' := List.mem_of_find?_eq_some hF'
      have hi' : i' = idx := by have h := List.find?_some hF'; exact beq_iff_eq.mp h
      have hk' : k' = k0 := (hBij k' i' k0 idx hMem' hMem).mpr hi'
      subst hk'; simp [hF']
    · have hNe : (idx == j) = false := beq_false_of_ne hJ
      rw [hNe]
      cases hG : born.find? (fun p => p.2 == j) with
      | none => simp
      | some q =>
        have hqMem := List.mem_of_find?_eq_some hG
        have hqJ : q.2 = j := by have h := List.find?_some hG; exact beq_iff_eq.mp h
        have hqNe : q.1 ≠ k0 := fun h => hJ ((hBij q.1 q.2 k0 idx hqMem hMem).mp h |>.symm.trans hqJ)
        simp [hqNe]
  | none =>
    have hNotMem : ∀ p ∈ born, p.1 ≠ mkKey := fun p hp hEq => by
      have hB := List.find?_eq_none.mp hF p hp
      exact hB (beq_iff_eq.mpr hEq)
    have hNotCont : (born.map Prod.fst).contains mkKey = false := by
      rw [Bool.eq_false_iff]; intro h
      rcases List.mem_map.mp (List.contains_iff_mem.mp h) with ⟨p, hp, hEq⟩
      exact hNotMem p hp hEq
    refine ⟨by simp, Or.inr rfl, ?_, ?_, by simp only [List.map_cons, hNotCont, Bool.false_eq_true, ↓reduceIte], fun j => ?_, fun j => ?_,
      List.mem_cons_self .., fun _ h => List.mem_cons_of_mem _ h⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · simp
      · have := hLt p hp'; simp; omega
    · intro k1 i1 k2 i2 h1 h2
      rcases List.mem_cons.mp h1 with h1' | h1' <;> rcases List.mem_cons.mp h2 with h2' | h2'
      · cases h1'; cases h2'; simp
      · cases h1'
        have hne1 : mkKey ≠ k2 := (hNotMem _ h2').symm
        have hne2 : born.length ≠ i2 := Nat.ne_of_gt (hLt _ h2')
        simp [hne1, hne2]
      · cases h2'
        have hne1 : k1 ≠ mkKey := hNotMem _ h1'
        have hne2 : i1 ≠ born.length := Nat.ne_of_lt (hLt _ h1')
        simp [hne1, hne2]
      · exact hBij k1 i1 k2 i2 h1' h2'
    · simp only [hNotCont, Bool.false_eq_true, ↓reduceIte, List.find?_cons]
      cases (born.length == j) <;> simp
    · simp only [List.find?_cons]
      by_cases hC : born.length = j
      · subst hC; simp
      · have hNe : (born.length == j) = false := beq_false_of_ne hC
        simp only [hNe]
        cases hG : born.find? (fun p => p.2 == j) with
        | none => simp
        | some q =>
          have hqMem := List.mem_of_find?_eq_some hG
          have hqNe : q.1 ≠ mkKey := hNotMem q hqMem
          simp [hqNe]

private theorem recordBKey_mem {S : Setup} (born : List (BKey S × Nat)) (bk : BKey S) :
    (bk, (recordBKey born bk).1) ∈ (recordBKey born bk).2 ∧
    (∀ p ∈ born, p ∈ (recordBKey born bk).2) := by
  unfold recordBKey
  cases hF : born.find? (fun p => p.1 == bk) with
  | some p =>
    rcases p with ⟨k0, idx⟩
    have hMem := List.mem_of_find?_eq_some hF
    have hEq : k0 = bk := by have h := List.find?_some hF; exact beq_iff_eq.mp h
    subst hEq; exact ⟨hMem, fun _ h => h⟩
  | none => exact ⟨List.mem_cons_self .., fun _ h => List.mem_cons_of_mem _ h⟩

/-- Frozen predicate for `runAuthM5GlobalMk`: `cSlot` has been killed by a non-B2 use of its root key. -/
@[expose] def frozenGlobalMk {S : Setup} (cSlot : Nat) (gSt : AuthM5GlobalMkState S) : Prop :=
  (∀ p ∈ gSt.bornKeys, p.2 < gSt.bornKeys.length) ∧
  (∀ bk1 i1 bk2 i2, (bk1, i1) ∈ gSt.bornKeys → (bk2, i2) ∈ gSt.bornKeys → (bk1 = bk2 ↔ i1 = i2)) ∧
  match (gSt.bornKeys.find? (fun p => p.2 == cSlot)).map Prod.fst with
  | some (.inr (rk, _)) => gSt.nonB2RootKeys.contains rk = true
  | _ => False

private theorem authM5GlobalMkStep_frozen {S : Setup} (P : Primitives) (cSlot : Nat)
    (q : AuthQuery S) (gSt : AuthM5GlobalMkState S) (hF : frozenGlobalMk cSlot gSt) :
    ∀ x ∈ support (authM5GlobalMkStep S P q gSt),
      frozenGlobalMk cSlot x.2 ∧ x.2.forgedSlots.contains cSlot = gSt.forgedSlots.contains cSlot := by
  rcases hF with ⟨hLt, hBij, hKill⟩
  cases hTk : (gSt.bornKeys.find? (fun p => p.2 == cSlot)).map Prod.fst with
  | none => rw [hTk] at hKill; exact False.elim hKill
  | some bk0 =>
    cases bk0 with
    | inl _ => rw [hTk] at hKill; exact False.elim hKill
    | inr p2 =>
      rcases p2 with ⟨rk0, dh0⟩; rw [hTk] at hKill
      have hC0 : cSlot < gSt.bornKeys.length := by
        cases hG : gSt.bornKeys.find? (fun p => p.2 == cSlot) with
        | none => rw [hG] at hTk; cases hTk
        | some q0 =>
          have hqEq : q0.2 = cSlot := beq_iff_eq.mp (by simpa using List.find?_some hG)
          exact hqEq ▸ hLt q0 (List.mem_of_find?_eq_some hG)
      have hRecBk : ∀ (p : PreparedAuthM5Recv S) (bk : BKey S) (pqrKey : Bytes)
          (res : AuthM5RecvScheduleRes S)
          (r : AuthM5RecvScheduleRes S × List Bytes × List (BKey S × Nat) × List (MkKey S × Nat) ×
            List (MkKey S × MessageKeys) × List Nat × List Nat),
          bk ≠ .inr (rk0, dh0) →
          r ∈ support (match P.spqrInitRecv pqrKey p.msg.pqRatchetMsg with
            | none => pure (res, gSt.nonB2RootKeys, (recordBKey gSt.bornKeys bk).2, gSt.bornMkKeys, gSt.globalMkCache, gSt.forgedSlots, gSt.forgedMkIndices)
            | some (_, spqrSalt?) =>
              let mkKey : MkKey S := (bk, effectiveHkdfSaltBytes spqrSalt?)
              let (mkIdx, bornMk') := recordMkKey gSt.bornMkKeys mkKey
              evalGlobalMkCache gSt.globalMkCache mkKey >>= fun (mk, mkc') =>
              let fB := (P.aeadDec mk p.ad p.msg.aeadCt).isSome
              pure (res, gSt.nonB2RootKeys, (recordBKey gSt.bornKeys bk).2, bornMk', mkc',
                if fB then (recordBKey gSt.bornKeys bk).1 :: gSt.forgedSlots else gSt.forgedSlots,
                if fB then mkIdx :: gSt.forgedMkIndices else gSt.forgedMkIndices)) →
          let st' : AuthM5GlobalMkState S := {
            mst := (p.tag.finishPure false P r.1).2, nonB2RootKeys := r.2.1,
            bornKeys := r.2.2.1, bornMkKeys := r.2.2.2.1, globalMkCache := r.2.2.2.2.1,
            forgedSlots := r.2.2.2.2.2.1, forgedMkIndices := r.2.2.2.2.2.2 }
          frozenGlobalMk cSlot st' ∧ st'.forgedSlots.contains cSlot = gSt.forgedSlots.contains cSlot := by
        intro p bk pqrKey res r hNeBk hr
        obtain ⟨_, _, hLt', hBij', _, hTk', hIdx'⟩ := recordBKey_spec gSt.bornKeys bk hLt hBij
        have hTkNew : ((recordBKey gSt.bornKeys bk).2.find? (fun p => p.2 == cSlot)).map Prod.fst = some (.inr (rk0, dh0)) := by
          rw [hTk' cSlot]; cases (gSt.bornKeys.map Prod.fst).contains bk <;> simp [beq_false_of_ne (by omega : gSt.bornKeys.length ≠ cSlot), hTk]
        have hIdxNe : (recordBKey gSt.bornKeys bk).1 ≠ cSlot := fun hEq => by
          have h1 := hIdx' cSlot; rw [beq_iff_eq.mpr hEq, hTkNew] at h1
          exact hNeBk (Option.some.inj (beq_iff_eq.mp h1.symm)).symm
        cases hSp : P.spqrInitRecv pqrKey p.msg.pqRatchetMsg with
        | none =>
          rw [hSp] at hr; simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr
          exact ⟨⟨hLt', hBij', by dsimp only; rw [hTkNew]; exact hKill⟩, rfl⟩
        | some sp =>
          rcases sp with ⟨_, spqrSalt?⟩; rw [hSp] at hr; dsimp only at hr
          simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hr; rcases hr with ⟨_, _, rfl⟩
          refine ⟨⟨hLt', hBij', by dsimp only; rw [hTkNew]; exact hKill⟩, ?_⟩
          dsimp only; split_ifs
          · exact Bool.eq_iff_iff.mpr (by simp [Ne.symm hIdxNe])
          · rfl
      have hSame : frozenGlobalMk cSlot gSt := ⟨hLt, hBij, by rw [hTk]; exact hKill⟩
      have hRecv : ∀ p : PreparedAuthM5Recv S,
          ∀ r ∈ support (evalAuthM5GlobalMkRecvSchedule P gSt p),
            let st' : AuthM5GlobalMkState S := {
              mst := (p.tag.finishPure false P r.1).2, nonB2RootKeys := r.2.1,
              bornKeys := r.2.2.1, bornMkKeys := r.2.2.2.1, globalMkCache := r.2.2.2.2.1,
              forgedSlots := r.2.2.2.2.2.1, forgedMkIndices := r.2.2.2.2.2.2 }
            frozenGlobalMk cSlot st' ∧ st'.forgedSlots.contains cSlot = gSt.forgedSlots.contains cSlot := by
        intro p r hr; unfold evalAuthM5GlobalMkRecvSchedule at hr; dsimp only at hr
        cases hM : p.matchedSess? with
        | some s =>
          rw [hM] at hr; dsimp only at hr; cases hSE : p.sameEph
          · rw [hSE] at hr; simp only [Bool.false_eq_true, ↓reduceIte, MonadAttach.mem_support_bind] at hr
            rcases hr with ⟨_, _, hr⟩; exact hRecBk p (.inl (s.sid, p.dhRatchet)) s.drKey.pqrKey _ r (by simp) hr
          · rw [hSE] at hr; simp only [↓reduceIte] at hr
            cases hSp : P.spqrInitRecv s.drKey.pqrKey p.msg.pqRatchetMsg with
            | none => rw [hSp] at hr; simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨⟨hLt, hBij, by dsimp only; rw [hTk]; exact hKill⟩, rfl⟩
            | some sp => rcases sp with ⟨_, _⟩; rw [hSp] at hr; dsimp only at hr
                         split at hr <;> (simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨⟨hLt, hBij, by dsimp only; rw [hTk]; exact hKill⟩, rfl⟩)
        | none =>
          rw [hM] at hr; dsimp only at hr; simp only [MonadAttach.mem_support_bind] at hr
          rcases hr with ⟨⟨drKey, _⟩, _, _, _, hr⟩; dsimp only at hr; cases hU : p.isUncorruptedHonestSender
          · rw [hU] at hr; simp only [Bool.false_eq_true, ↓reduceIte] at hr
            have hK' : (drKey.rootKey :: gSt.nonB2RootKeys).contains rk0 = true := by simp only [List.contains_cons, hKill, Bool.or_true]
            cases hSp : P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
            | none => rw [hSp] at hr; simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨⟨hLt, hBij, by dsimp only; rw [hTk]; exact hK'⟩, rfl⟩
            | some sp => rcases sp with ⟨_, _⟩; rw [hSp] at hr; dsimp only at hr
                         cases hD : P.aeadDec _ _ _ <;> (rw [hD] at hr; simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨⟨hLt, hBij, by dsimp only; rw [hTk]; exact hK'⟩, rfl⟩)
          · rw [hU] at hr; simp only [↓reduceIte] at hr; cases hC : gSt.nonB2RootKeys.contains drKey.rootKey
            · rw [hC] at hr; simp only [Bool.false_eq_true, ↓reduceIte] at hr
              exact hRecBk p (.inr (drKey.rootKey, p.dhRatchet)) drKey.pqrKey _ r
                (fun h => by dsimp only at hKill; have hR : drKey.rootKey = rk0 := congrArg Prod.fst (Sum.inr.inj h); rw [hR, hKill] at hC; cases hC) hr
            · rw [hC] at hr; simp only [↓reduceIte, support_pure, Set.mem_singleton_iff] at hr; subst hr
              exact ⟨⟨hLt, hBij, by dsimp only; rw [hTk]; exact hKill⟩, rfl⟩
      intro x hx
      cases q with
      | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ =>
        unfold authM5GlobalMkStep at hx; dsimp only at hx
        split at hx; · simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨hSame, rfl⟩
        rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨p?, _, hx⟩
        cases p? with
        | none => simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨hSame, rfl⟩
        | some p =>
          simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx; rcases hx with ⟨r, hr, rfl⟩
          have hK' : r.2.2.contains rk0 = true := by
            unfold finishUnifSendPure at hr; dsimp only at hr; simp only [MonadAttach.mem_support_bind] at hr
            rcases hr with ⟨_, _, hr⟩
            cases hSp : P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
            | none => rw [hSp] at hr; simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr
                      cases p.isIdealSend <;> simp only [Bool.false_eq_true, ↓reduceIte, List.contains_cons, hKill, Bool.or_true]
            | some sp =>
              rcases sp with ⟨_, _, _⟩; rw [hSp] at hr; dsimp only at hr; cases hIs : p.isIdealSend
              · rw [hIs] at hr; simp only [Bool.false_eq_true, ↓reduceIte, support_pure,
                    Set.mem_singleton_iff] at hr; subst hr
                simp only [List.contains_cons, hKill, Bool.or_true]
              · rw [hIs] at hr; simp only [↓reduceIte, MonadAttach.mem_support_bind, support_pure,
                    Set.mem_singleton_iff] at hr
                rcases hr with ⟨_, _, _, _, rfl⟩; exact hKill
          exact ⟨⟨hLt, hBij, by dsimp only; rw [hTk]; exact hK'⟩, rfl⟩
      | recvOPK k j o msg =>
        unfold authM5GlobalMkStep at hx; dsimp only at hx
        cases hp : prepareAuthM5RecvOPKPure false P k j o msg gSt.mst with
        | none => rw [hp] at hx; simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨hSame, rfl⟩
        | some p => rw [hp] at hx; simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx; rcases hx with ⟨r, hr, rfl⟩; exact hRecv p r hr
      | recvNoOPK k j l msg =>
        unfold authM5GlobalMkStep at hx; dsimp only at hx
        cases hp : prepareAuthM5RecvNoOPKPure false P k j l msg gSt.mst with
        | none => rw [hp] at hx; simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨hSame, rfl⟩
        | some p => rw [hp] at hx; simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx; rcases hx with ⟨r, hr, rfl⟩; exact hRecv p r hr
      | roRootQuery rk dh =>
        unfold authM5GlobalMkStep at hx; dsimp only at hx
        simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx; rcases hx with ⟨_, _, rfl⟩
        exact ⟨⟨hLt, hBij, by dsimp only; rw [hTk]; simp only [List.contains_cons, hKill, Bool.or_true]⟩, rfl⟩
      | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
      | roQuery _ | revealDhSecrets =>
        unfold authM5GlobalMkStep at hx; dsimp only at hx
        simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx; rcases hx with ⟨_, _, rfl⟩
        exact ⟨⟨hLt, hBij, by dsimp only; rw [hTk]; exact hKill⟩, rfl⟩

/-- Coupling relation between `AuthM5GlobalMkState` and `AuthM5SlotState` (under `.idealMk`). -/
private structure SlotGlobalRel {S : Setup} (cSlot : Nat)
    (gSt : AuthM5GlobalMkState S) (sSt : AuthM5SlotState S) : Prop where
  mst_eq       : sSt.mst = eraseTargetCkM5 sSt.targetKey? gSt.mst
  nonB2_eq     : sSt.nonB2RootKeys = gSt.nonB2RootKeys
  born_eq      : sSt.bornKeys = gSt.bornKeys.map Prod.fst
  tk_eq        : sSt.targetKey? = (gSt.bornKeys.find? (fun p => p.2 == cSlot)).map Prod.fst
  forged_eq    : sSt.forgedSlot = gSt.forgedSlots.contains cSlot
  not_halted   : sSt.halted = false
  not_frozen   : ¬ frozenGlobalMk cSlot gSt
  born_lt      : ∀ p ∈ gSt.bornKeys, p.2 < gSt.bornKeys.length
  born_bij     : ∀ bk1 i1 bk2 i2, (bk1, i1) ∈ gSt.bornKeys → (bk2, i2) ∈ gSt.bornKeys → (bk1 = bk2 ↔ i1 = i2)
  mkCache_eq   : ∀ bk salt, sSt.targetKey? = some bk →
    (sSt.targetMkCache.find? (fun e => e.1 == salt)).map Prod.snd =
      (gSt.globalMkCache.find? (fun e => e.1 == (bk, salt))).map Prod.snd
  mkCache_born : ∀ e ∈ gSt.globalMkCache, (gSt.bornKeys.map Prod.fst).contains e.1.1 = true
  mkCache_none : sSt.targetKey? = none → sSt.targetMkCache = []
  b1_inv       : ∀ sid dh,
    (gSt.mst.idealRootCache.find? (fun (k, _) => k == (sid, dh))).isSome =
      (gSt.bornKeys.map Prod.fst).contains (.inl (sid, dh))
  b2_inv       : ∀ rk dh, gSt.nonB2RootKeys.contains rk = false →
    (gSt.mst.hyb.base.rootRoCache.find? (fun (k, _) => k == (rk, dh))).isSome =
      (gSt.bornKeys.map Prod.fst).contains (.inr (rk, dh))

/-- Exact equivalence between `runAuthM5SlotHalt .idealMk` at slot `cSlot` and the `cSlot`-projection
    of `runAuthM5GlobalMk`. -/
theorem evalDist_slotHalt_idealMk_eq_globalMk (S : Setup) (P : Primitives)
    (A : AuthAdversary S) (cSlot : Nat) :
    𝒟[runAuthM5SlotHalt .idealMk S P A cSlot] =
      𝒟[runAuthM5GlobalMk S P A >>= fun gSt => pure (gSt.forgedSlots.contains cSlot)] := by
  symm
  unfold runAuthM5GlobalMk runAuthM5SlotHalt
  simp only [bind_assoc, pure_bind]
  refine OracleComp.evalDist_bind_congr_of_support ($ᵗ Bool) _ _ (fun secb _ => ?_)
  refine evalDist_frozen_bisim_m5
    (R := SlotGlobalRel cSlot)
    (frozen1 := frozenGlobalMk cSlot)
    (frozen2 := fun sSt => sSt.halted = true)
    (obs1 := fun gSt => gSt.forgedSlots.contains cSlot)
    (obs2 := fun sSt => sSt.forgedSlot)
    (impl1 := fun q => StateT.mk (authM5GlobalMkStep S P q))
    (impl2 := fun q => StateT.mk (authM5SlotHaltStep .idealMk S P cSlot q))
    (fun gq gSt hF x hx => authM5GlobalMkStep_frozen P cSlot gq gSt hF x hx)
    (fun gq sSt hF x hx => by
      simp only [StateT.run_mk, authM5SlotHaltStep, hF, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hx
      subst hx; exact ⟨hF, rfl⟩)
    (fun _ _ hR => hR.forged_eq.symm)
    ?_ A.run (AuthM5GlobalMkState.empty S secb) (AuthM5SlotState.empty S secb)
    { mst_eq := rfl, nonB2_eq := rfl, born_eq := rfl, tk_eq := rfl, forged_eq := rfl,
      not_halted := rfl,
      not_frozen := by intro ⟨_, _, h⟩; simp [AuthM5GlobalMkState.empty] at h,
      born_lt := by simp [AuthM5GlobalMkState.empty],
      born_bij := by simp [AuthM5GlobalMkState.empty],
      mkCache_eq := by simp [AuthM5SlotState.empty],
      mkCache_born := by simp [AuthM5GlobalMkState.empty],
      mkCache_none := fun _ => rfl,
      b1_inv := by simp [AuthM5GlobalMkState.empty, AuthM5State.empty],
      b2_inv := by simp [AuthM5GlobalMkState.empty, AuthM5State.empty, AuthHybridState.empty, AuthState.empty] }
  intro gq gSt sSt hR f1 f2 hContR hContF
  simp only [StateT.run_mk]
  have hTkSomeLt : ∀ bk, sSt.targetKey? = some bk →
      (gSt.bornKeys.map Prod.fst).contains bk = true ∧ cSlot < gSt.bornKeys.length := by
    intro bk hTk; rw [hR.tk_eq] at hTk
    cases hG : gSt.bornKeys.find? (fun p => p.2 == cSlot) with
    | none => rw [hG] at hTk; cases hTk
    | some q0 =>
      rw [hG] at hTk; injection hTk with hEq; subst hEq
      have hMem := List.mem_of_find?_eq_some hG
      have hC : q0.2 = cSlot := beq_iff_eq.mp (by simpa using List.find?_some hG)
      exact ⟨List.contains_iff_mem.mpr (List.mem_map.mpr ⟨q0, hMem, rfl⟩), hC ▸ hR.born_lt q0 hMem⟩
  have hNonKillRrc : ∀ (rk0 dh0 : Bytes) (hNotRk : isTargetB2RootKey sSt.targetKey? rk0 = false)
      (rkp : (Bytes × Bytes) × List ((Bytes × Bytes) × Bytes × Bytes))
      (_hrkp : rkp ∈ support (evalRootKdfOrRo true P gSt.mst.hyb.base.rootRoCache rk0 dh0)),
      (∀ mst' : AuthM5State S,
          ¬ frozenGlobalMk cSlot { gSt with mst := mst', nonB2RootKeys := rk0 :: gSt.nonB2RootKeys }) ∧
      (∀ r0 d0, (rk0 :: gSt.nonB2RootKeys).contains r0 = false →
        (rkp.2.find? (fun (k, _) => k == (r0, d0))).isSome = (gSt.bornKeys.map Prod.fst).contains (.inr (r0, d0))) := by
    intro rk0 dh0 hNotRk rkp hrkp
    refine ⟨fun _ ⟨hL, hB, hM⟩ => ?_, fun r0 d0 hC => ?_⟩
    · dsimp only at hM; rw [← hR.tk_eq] at hM
      cases hTk : sSt.targetKey? with
      | none => rw [hTk] at hM; exact hM
      | some bk =>
        cases bk with
        | inl _ => rw [hTk] at hM; exact hM
        | inr p2 =>
          rw [hTk] at hM hNotRk; simp only [isTargetB2RootKey, beq_eq_false_iff_ne] at hNotRk
          simp only [List.contains_cons, Bool.or_eq_true, beq_iff_eq] at hM
          exact hM.elim hNotRk (fun hOld => hR.not_frozen ⟨hL, hB, by rw [← hR.tk_eq, hTk]; exact hOld⟩)
    · simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hC
      rw [evalRootKdfOrRo_true_find?_ne P gSt.mst.hyb.base.rootRoCache rk0 dh0 r0 d0
        (fun h => hC.1 (congrArg Prod.fst h).symm) rkp hrkp]
      exact hR.b2_inv r0 d0 hC.2
  have hSendHelper : ∀ (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes),
      𝒟[(prepareAuthM5SendPure false false P sid u bundle m0 m1 gSt.mst >>= fun p? =>
          match p? with
          | none => pure (.noneResp, gSt)
          | some p =>
            finishUnifSendPure P p gSt.mst gSt.nonB2RootKeys >>= fun (resp, mst', nonB2') =>
            pure (resp, { gSt with mst := mst', nonB2RootKeys := nonB2' })) >>= f1] =
      𝒟[(prepareAuthM5SendPure false false P sid u bundle m0 m1 sSt.mst >>= fun p? =>
          match p? with
          | none => pure (.noneResp, sSt)
          | some p =>
            if !p.isIdealSend && isTargetB2RootKey sSt.targetKey? p.drKey.rootKey then
              pure (.noneResp, { sSt with halted := true })
            else
              finishUnifSendPure P p sSt.mst sSt.nonB2RootKeys >>= fun (resp, mst', nonB2') =>
              pure (resp, { sSt with mst := mst', nonB2RootKeys := nonB2', halted := false })) >>= f2] := by
    intro sid u bundle m0 m1
    set sKillSt : AuthM5SlotState S := { sSt with halted := true }
    rw [hR.mst_eq, hR.nonB2_eq]
    have hF := eraseTargetCkM5_base_fields sSt.targetKey? gSt.mst
    have hSecb : (eraseTargetCkM5 sSt.targetKey? gSt.mst).hyb.base.secb = gSt.mst.hyb.base.secb := by
      cases sSt.targetKey? with | none => rfl | some bk => cases bk <;> rfl
    unfold prepareAuthM5SendPure; dsimp only
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1,
      hF.2.2.2.2.1, hF.2.2.2.2.2.2.2.2.1, hSecb]
    split; · simp only [pure_bind]; exact hContR _ _ _ hR
    split; · simp only [pure_bind]; exact hContR _ _ _ hR
    cases gSt.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
    | none => simp only [pure_bind]; exact hContR _ _ _ hR
    | some up =>
      rcases up with ⟨_, uEntry⟩; dsimp only
      have hNonIdeal : ∀ (peerP? : Option (ℕ × PrincipalEntry)) (isFreshPeer : Bool)
          (ekASk ephASk spqrCoins ss kemCt msgPlain : Bytes),
          let dh1 := P.x25519 uEntry.secIKA0 bundle.spkB
          let dh2 := P.x25519 ekASk bundle.ikB
          let dh3 := P.x25519 ekASk bundle.spkB
          let dh4? := bundle.opkB?.map (fun (_, opkPk) => P.x25519 ekASk opkPk)
          let secrets := buildSecrets dh1 dh2 dh3 dh4? ss
          let mkP (dk : DRKey) (rc : List (Bytes × DRKey))
              (rkp : (Bytes × Bytes) × List ((Bytes × Bytes) × Bytes × Bytes)) : PreparedAuthM5Send S := {
            sid := sid, uEntry := uEntry, peerPrincipal? := peerP?, isFreshPeer := isFreshPeer,
            isIdealSend := false, bundle := bundle, m0 := m0, m1 := m1,
            ekASk := ekASk, ekAPk := P.x25519Base ekASk, ss := ss, kemCt := kemCt,
            ephASk := ephASk, ephAPk := P.x25519Base ephASk, spqrCoins := spqrCoins,
            spkHon := (checkBundleProvenanceExact P gSt.mst.hyb.base.principals gSt.mst.hyb.base.spkBundles gSt.mst.hyb.base.opkEntries bundle).1,
            opkHon := (checkBundleProvenanceExact P gSt.mst.hyb.base.principals gSt.mst.hyb.base.spkBundles gSt.mst.hyb.base.opkEntries bundle).2.1,
            pqspkHon := (checkBundleProvenanceExact P gSt.mst.hyb.base.principals gSt.mst.hyb.base.spkBundles gSt.mst.hyb.base.opkEntries bundle).2.2,
            drKey := dk, rk1 := rkp.1.1, ck1_0 := rkp.1.2, msgPlain := msgPlain,
            roCache' := rc, rootRoCache' := rkp.2 }
          𝒟[evalHkdfOrRo true P gSt.mst.hyb.base.roCache secrets >>= fun dkp =>
              evalRootKdfOrRo true P gSt.mst.hyb.base.rootRoCache dkp.1.rootKey (P.x25519 ephASk bundle.spkB) >>= fun rkp =>
              finishUnifSendPure P (mkP dkp.1 dkp.2 rkp) gSt.mst gSt.nonB2RootKeys >>= fun r =>
              f1 (r.1, { gSt with mst := r.2.1, nonB2RootKeys := r.2.2 })] =
          𝒟[evalHkdfOrRo true P gSt.mst.hyb.base.roCache secrets >>= fun dkp =>
              evalRootKdfOrRo true P (eraseTargetCkM5 sSt.targetKey? gSt.mst).hyb.base.rootRoCache dkp.1.rootKey (P.x25519 ephASk bundle.spkB) >>= fun rkp =>
              (if isTargetB2RootKey sSt.targetKey? dkp.1.rootKey = true then
                pure (.noneResp, sKillSt)
              else
                finishUnifSendPure P (mkP dkp.1 dkp.2 rkp) (eraseTargetCkM5 sSt.targetKey? gSt.mst) gSt.nonB2RootKeys >>= fun r =>
                pure (r.1, { sSt with mst := r.2.1, nonB2RootKeys := r.2.2, halted := false })) >>= f2] := by
        intro peerP? isFreshPeer ekASk ephASk spqrCoins ss kemCt msgPlain dh1 dh2 dh3 dh4? secrets mkP
        refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun dkp _ => ?_
        rcases dkp with ⟨drKey, roCache'⟩; dsimp only
        by_cases hIsRk : isTargetB2RootKey sSt.targetKey? drKey.rootKey = true
        · simp only [hIsRk, ↓reduceIte, pure_bind]
          rcases (slotBase_isTargetB2RootKey_eq_true_iff _ _).mp hIsRk with ⟨dh0, hTk0⟩
          have hTkG : (gSt.bornKeys.find? (fun p => p.2 == cSlot)).map Prod.fst = some (.inr (drKey.rootKey, dh0)) := by
            rw [← hR.tk_eq, hTk0]
          have hLeft : ∀ rkp : (Bytes × Bytes) × List ((Bytes × Bytes) × Bytes × Bytes),
              𝒟[finishUnifSendPure P (mkP drKey roCache' rkp) gSt.mst gSt.nonB2RootKeys >>= fun r =>
                f1 (r.1, { gSt with mst := r.2.1, nonB2RootKeys := r.2.2 })] = 𝒟[f2 (.noneResp, sKillSt)] := by
            intro rkp
            have hSupp : ∀ r ∈ support (finishUnifSendPure P (mkP drKey roCache' rkp) gSt.mst gSt.nonB2RootKeys),
                𝒟[f1 (r.1, { gSt with mst := r.2.1, nonB2RootKeys := r.2.2 })] = 𝒟[f2 (.noneResp, sKillSt)] := by
              intro r hr
              have hMem : r.2.2.contains drKey.rootKey = true := by
                unfold finishUnifSendPure at hr
                dsimp only [mkP] at hr
                simp only [Bool.false_eq_true, ↓reduceIte, pure_bind] at hr
                cases hSp : P.spqrInitSend drKey.pqrKey spqrCoins with
                | none => rw [hSp] at hr; simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; simp
                | some sp => rcases sp with ⟨_, _, _⟩; rw [hSp] at hr; simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; simp
              exact hContF r.1 .noneResp { gSt with mst := r.2.1, nonB2RootKeys := r.2.2 }
                sKillSt ⟨hR.born_lt, hR.born_bij, by dsimp only; rw [hTkG]; exact hMem⟩ rfl hR.forged_eq.symm
            rw [OracleComp.evalDist_bind_congr_of_support _ _ _ hSupp, OracleComp.evalDist_bind_const]
          rw [OracleComp.evalDist_bind_congr_of_support _ _ _ (fun rkp _ => hLeft rkp),
            OracleComp.evalDist_bind_const, OracleComp.evalDist_bind_const]
        · have hNotRk : isTargetB2RootKey sSt.targetKey? drKey.rootKey = false := Bool.eq_false_iff.mpr hIsRk
          have hNeTk : sSt.targetKey? ≠ some (.inr (drKey.rootKey, P.x25519 ephASk bundle.spkB)) :=
            fun hEq => by rw [hEq] at hNotRk; simp [isTargetB2RootKey] at hNotRk
          simp only [hNotRk, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
          rw [evalRootKdfOrRo_erase_ne P sSt.targetKey? drKey.rootKey (P.x25519 ephASk bundle.spkB) hNeTk gSt.mst,
              bind_map_left]
          refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun rkp hrkp => ?_
          obtain ⟨hNotFrz', hRrcInv⟩ := hNonKillRrc drKey.rootKey (P.x25519 ephASk bundle.spkB) hNotRk rkp hrkp
          rcases rkp with ⟨⟨rk1, ck1_0⟩, rootRoCache'⟩; dsimp only [Prod.map, id] at hRrcInv ⊢
          simp only [finishUnifSendPure, mkP, Bool.false_eq_true, ↓reduceIte, pure_bind]
          cases P.spqrInitSend drKey.pqrKey spqrCoins with
          | none =>
            simp only [pure_bind]
            exact hContR .noneResp _ _ { hR with
              mst_eq := by cases hTk : sSt.targetKey? with | none => rfl | some bk => cases bk <;> rfl
              nonB2_eq := rfl, not_halted := rfl, not_frozen := hNotFrz' _, b2_inv := hRrcInv }
          | some sp =>
            rcases sp with ⟨_, spqrSalt?, pqRatchetMsg⟩; dsimp only; simp only [pure_bind]
            rw [slotBase_finishAuthM5SendNoP_erase]; dsimp only [Prod.map, id]
            exact hContR _ _ _ { hR with
              mst_eq := rfl, nonB2_eq := rfl, not_halted := rfl, not_frozen := hNotFrz' _,
              b1_inv := fun s0 d0 => by rw [(slotBase_finishAuthM5SendNoP_caches ..).1]; exact hR.b1_inv s0 d0,
              b2_inv := fun r0 d0 hc => by rw [(slotBase_finishAuthM5SendNoP_caches ..).2]; exact hRrcInv r0 d0 hc }
      have hIdeal : ∀ (peerP? : Option (ℕ × PrincipalEntry)) (isFreshPeer : Bool)
          (ekASk ephASk spqrCoins ss kemCt msgPlain : Bytes),
          let mkP (dk : DRKey) (rk1 ck1_0 : Bytes) (rrc : List
              ((Bytes × Bytes) × Bytes × Bytes)) : PreparedAuthM5Send S := {
            sid := sid, uEntry := uEntry, peerPrincipal? := peerP?, isFreshPeer := isFreshPeer,
            isIdealSend := true, bundle := bundle, m0 := m0, m1 := m1,
            ekASk := ekASk, ekAPk := P.x25519Base ekASk, ss := ss, kemCt := kemCt,
            ephASk := ephASk, ephAPk := P.x25519Base ephASk, spqrCoins := spqrCoins,
            spkHon := (checkBundleProvenanceExact P gSt.mst.hyb.base.principals gSt.mst.hyb.base.spkBundles gSt.mst.hyb.base.opkEntries bundle).1,
            opkHon := (checkBundleProvenanceExact P gSt.mst.hyb.base.principals gSt.mst.hyb.base.spkBundles gSt.mst.hyb.base.opkEntries bundle).2.1,
            pqspkHon := (checkBundleProvenanceExact P gSt.mst.hyb.base.principals gSt.mst.hyb.base.spkBundles gSt.mst.hyb.base.opkEntries bundle).2.2,
            drKey := dk, rk1 := rk1, ck1_0 := ck1_0, msgPlain := msgPlain,
            roCache' := gSt.mst.hyb.base.roCache, rootRoCache' := rrc }
          𝒟[sampleDRKey96 >>= fun drKey => sampleBytes32 >>= fun rk1 => sampleBytes32 >>= fun ck1_0 =>
              finishUnifSendPure P (mkP drKey rk1 ck1_0 gSt.mst.hyb.base.rootRoCache) gSt.mst gSt.nonB2RootKeys >>= fun r =>
              f1 (r.1, { gSt with mst := r.2.1, nonB2RootKeys := r.2.2 })] =
          𝒟[sampleDRKey96 >>= fun drKey => sampleBytes32 >>= fun rk1 => sampleBytes32 >>= fun ck1_0 =>
              finishUnifSendPure P (mkP drKey rk1 ck1_0 (eraseTargetCkM5 sSt.targetKey? gSt.mst).hyb.base.rootRoCache)
                (eraseTargetCkM5 sSt.targetKey? gSt.mst) gSt.nonB2RootKeys >>= fun r =>
              f2 (r.1, { sSt with mst := r.2.1, nonB2RootKeys := r.2.2, halted := false })] := by
        intro peerP? isFreshPeer ekASk ephASk spqrCoins ss kemCt msgPlain mkP
        refine OracleComp.evalDist_bind_congr_of_support sampleDRKey96 _ _ fun drKey _ =>
          OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun rk1 _ =>
          OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun ck1_0 _ => ?_
        simp only [finishUnifSendPure, mkP, ↓reduceIte, bind_assoc, pure_bind]
        refine OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun ms _ =>
          OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun cn _ => ?_
        cases P.spqrInitSend drKey.pqrKey spqrCoins with
        | none =>
          exact hContR .noneResp _ _ { hR with
            mst_eq := by cases hTk : sSt.targetKey? with | none => rfl | some bk => cases bk <;> rfl
            nonB2_eq := rfl, not_halted := rfl }
        | some sp =>
          rcases sp with ⟨_, spqrSalt?, pqRatchetMsg⟩; dsimp only; simp only [bind_assoc]
          refine OracleComp.evalDist_bind_congr_of_support sampleMessageKeys80 _ _ fun mk _ =>
            OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun t _ => ?_
          simp only [pure_bind]
          have hEraseIdRrc : (eraseTargetCkM5 sSt.targetKey? gSt.mst).hyb.base.rootRoCache =
              (eraseTargetCkM5 sSt.targetKey? { gSt.mst with hyb := { gSt.mst.hyb with
                base := { gSt.mst.hyb.base with rootRoCache := gSt.mst.hyb.base.rootRoCache } } }).hyb.base.rootRoCache := rfl
          rw [hEraseIdRrc, slotBase_finishAuthM5SendNoP_erase]; dsimp only [Prod.map, id]
          exact hContR _ _ _ { hR with
            mst_eq := rfl, nonB2_eq := rfl, not_halted := rfl,
            b1_inv := fun s0 d0 => by rw [(slotBase_finishAuthM5SendNoP_caches ..).1]; exact hR.b1_inv s0 d0,
            b2_inv := fun r0 d0 hc => by rw [(slotBase_finishAuthM5SendNoP_caches ..).2]; exact hR.b2_inv r0 d0 hc }
      generalize findHonestPrincipal P gSt.mst.hyb.base.principals bundle.ikB = peerP?
      rcases peerP? with _ | ⟨pIdx, pE⟩
      · dsimp only
        split; · simp only [pure_bind]; exact hContR _ _ _ hR
        split; · simp only [pure_bind]; exact hContR _ _ _ hR
        simp only [bind_assoc]
        refine OracleComp.evalDist_bind_congr_of_support sampleScalar32 _ _ fun ekASk _ =>
          OracleComp.evalDist_bind_congr_of_support sampleCoins32 _ _ fun kemCoins _ =>
          OracleComp.evalDist_bind_congr_of_support sampleScalar32 _ _ fun ephASk _ =>
          OracleComp.evalDist_bind_congr_of_support sampleCoins32 _ _ fun spqrCoins _ => ?_
        split; · simp only [pure_bind]; exact hContR _ _ _ hR
        cases P.kemEncaps bundle.pqspkB kemCoins with
        | none => simp only [pure_bind]; exact hContR _ _ _ hR
        | some km =>
          rcases km with ⟨ss, kemCt⟩; dsimp only; unfold sampleSendDrKeyPure sampleSendRkPure
          simp only [Option.isSome_none, Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
              Bool.not_false, Bool.true_and, bind_assoc, pure_bind]
          exact hNonIdeal none false ekASk ephASk spqrCoins ss kemCt m0
      · dsimp only
        split; · simp only [pure_bind]; exact hContR _ _ _ hR
        split; · simp only [pure_bind]; exact hContR _ _ _ hR
        simp only [bind_assoc]
        refine OracleComp.evalDist_bind_congr_of_support sampleScalar32 _ _ fun ekASk _ =>
          OracleComp.evalDist_bind_congr_of_support sampleCoins32 _ _ fun kemCoins _ =>
          OracleComp.evalDist_bind_congr_of_support sampleScalar32 _ _ fun ephASk _ =>
          OracleComp.evalDist_bind_congr_of_support sampleCoins32 _ _ fun spqrCoins _ => ?_
        split; · simp only [pure_bind]; exact hContR _ _ _ hR
        cases P.kemEncaps bundle.pqspkB kemCoins with
        | none => simp only [pure_bind]; exact hContR _ _ _ hR
        | some km =>
          rcases km with ⟨ss, kemCt⟩; dsimp only; unfold sampleSendDrKeyPure sampleSendRkPure
          simp only [Option.isSome_some, Bool.true_and]
          generalize (!pE.corrupted ||
              (checkBundleSpkHonIdeal P gSt.mst.hyb.base.principals gSt.mst.hyb.base.spkBundles bundle &&
            (checkBundleProvenanceExact P gSt.mst.hyb.base.principals gSt.mst.hyb.base.spkBundles gSt.mst.hyb.base.opkEntries bundle).2.2)) = isId
          cases isId
          · simp only [Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
            exact hNonIdeal (some (pIdx, pE)) (!pE.corrupted) ekASk ephASk spqrCoins ss kemCt
              (if !pE.corrupted then (if gSt.mst.hyb.base.secb then m1 else m0) else m0)
          · simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
            exact hIdeal (some (pIdx, pE)) (!pE.corrupted) ekASk ephASk spqrCoins ss kemCt
              (if !pE.corrupted then (if gSt.mst.hyb.base.secb then m1 else m0) else m0)
  have hRecvHelper : ∀ (p : PreparedAuthM5Recv S), p.hstDec.base = gSt.mst.hyb.base →
      (let pE : PreparedAuthM5Recv S :=
        { p with hstDec := eraseTargetCkHyb sSt.targetKey? p.hstDec,
                 tag := p.tag.mapHst (eraseTargetCkHyb sSt.targetKey?) }
       𝒟[(evalAuthM5GlobalMkRecvSchedule P gSt p >>= fun (schedRes, nonB2', born', bornMk', mkc', fS', fMk') =>
            let (resp, mst') := p.tag.finishPure false P schedRes
            pure (resp, ({
              mst := mst', nonB2RootKeys := nonB2', bornKeys := born', bornMkKeys := bornMk',
              globalMkCache := mkc', forgedSlots := fS', forgedMkIndices := fMk' } : AuthM5GlobalMkState S))) >>= f1] =
       𝒟[(evalAuthM5SlotHaltRecvSchedule P .idealMk cSlot sSt pE >>= fun res? =>
            match res? with
            | none => pure (.noneResp, { sSt with halted := true })
            | some (schedRes, nonB2', born', tk', ms', mkc', fS) =>
              let (resp, mst') := pE.tag.finishPure false P schedRes
              pure (resp, ({
                mst := mst', nonB2RootKeys := nonB2', bornKeys := born',
                targetKey? := tk', targetMkSeed? := ms', targetMkCache := mkc',
                halted := false, forgedSlot := sSt.forgedSlot || fS } : AuthM5SlotState S))) >>= f2]) := by
    intro p hBaseEq; dsimp only
    set sKillSt : AuthM5SlotState S := { sSt with halted := true }
    have hBaseE : (eraseTargetCkHyb sSt.targetKey? p.hstDec).base.roCache = gSt.mst.hyb.base.roCache ∧
        (eraseTargetCkHyb sSt.targetKey? p.hstDec).base.rootRoCache =
          (eraseTargetCkM5 sSt.targetKey? gSt.mst).hyb.base.rootRoCache := by
      unfold eraseTargetCkHyb eraseTargetCkM5
      cases sSt.targetKey? with
      | none => exact ⟨by rw [hBaseEq], by rw [hBaseEq]⟩
      | some bk => cases bk <;> exact ⟨by rw [hBaseEq], by rw [hBaseEq]⟩
    have hMkcE : (eraseTargetCkM5 sSt.targetKey? gSt.mst).mkSaltCache = gSt.mst.mkSaltCache :=
      (eraseTargetCkM5_base_fields sSt.targetKey? gSt.mst).2.2.2.2.2.2.2.2.2.2
    have hResErase : ∀ opt rc' rrc' irc',
        (opt, rc',
          (eraseTargetCkM5 sSt.targetKey? { gSt.mst with hyb := { gSt.mst.hyb with base := { gSt.mst.hyb.base with rootRoCache := rrc' } } }).hyb.base.rootRoCache,
          (eraseTargetCkM5 sSt.targetKey? { gSt.mst with idealRootCache := irc' }).idealRootCache, gSt.mst.mkSaltCache) =
        eraseTargetCkRes sSt.targetKey? (opt, rc', rrc', irc', gSt.mst.mkSaltCache) := fun _ _ _ _ => by
      cases sSt.targetKey? with | none => rfl | some bk0 => cases bk0 <;> rfl
    have hFinishPlain : ∀ opt rc' rrc' irc' nonB2'
        (hNF : ¬ frozenGlobalMk cSlot { gSt with mst := (p.tag.finishPure false P (opt, rc', rrc', irc', gSt.mst.mkSaltCache)).2, nonB2RootKeys := nonB2' })
        (hB1 : ∀ s0 d0, (irc'.find? (fun (k, _) => k == (s0, d0))).isSome = (gSt.bornKeys.map Prod.fst).contains (.inl
            (s0, d0)))
        (hB2 : ∀ r0 d0, nonB2'.contains r0 = false → (rrc'.find? (fun (k, _) => k == (r0, d0))).isSome =
            (gSt.bornKeys.map Prod.fst).contains (.inr (r0, d0))),
        let res : AuthM5RecvScheduleRes S := (opt, rc', rrc', irc', gSt.mst.mkSaltCache)
        let resE : AuthM5RecvScheduleRes S := (opt, rc',
          (eraseTargetCkM5 sSt.targetKey? { gSt.mst with hyb := { gSt.mst.hyb with base := { gSt.mst.hyb.base with rootRoCache := rrc' } } }).hyb.base.rootRoCache,
          (eraseTargetCkM5 sSt.targetKey? { gSt.mst with idealRootCache := irc' }).idealRootCache, gSt.mst.mkSaltCache)
        𝒟[f1 ((p.tag.finishPure false P res).1,
            { gSt with mst := (p.tag.finishPure false P res).2, nonB2RootKeys := nonB2' })] =
        𝒟[f2 (((p.tag.mapHst (eraseTargetCkHyb sSt.targetKey?)).finishPure false P resE).1,
          { mst := ((p.tag.mapHst (eraseTargetCkHyb sSt.targetKey?)).finishPure false P resE).2,
            nonB2RootKeys := nonB2', bornKeys := gSt.bornKeys.map Prod.fst,
            targetKey? := sSt.targetKey?, targetMkSeed? := sSt.targetMkSeed?,
            targetMkCache := sSt.targetMkCache, halted := false,
            forgedSlot := gSt.forgedSlots.contains cSlot })] := by
      intro opt rc' rrc' irc' nonB2' hNF hB1 hB2
      dsimp only; rw [hResErase, authM5RecvTag_finishPure_erase]; dsimp only [Prod.map, id]
      have hFC := slotBase_authM5RecvTag_finishPure_caches P p.tag (opt, rc', rrc', irc', gSt.mst.mkSaltCache)
      exact hContR _ _ _ {
        mst_eq := rfl, nonB2_eq := rfl, born_eq := rfl, tk_eq := hR.tk_eq, forged_eq := rfl,
        not_halted := rfl, not_frozen := hNF, born_lt := hR.born_lt, born_bij := hR.born_bij,
        mkCache_eq := hR.mkCache_eq, mkCache_born := hR.mkCache_born, mkCache_none := hR.mkCache_none,
        b1_inv := fun s0 d0 => by rw [hFC.1]; exact hB1 s0 d0,
        b2_inv := fun r0 d0 hc => by rw [hFC.2]; exact hB2 r0 d0 hc }
    have hNonTargetMkStep : ∀ (bk : BKey S) (slotIdx : Nat) (born' : List (BKey S × Nat))
        (drKey : DRKey) (res : AuthM5RecvScheduleRes S)
        (hIdxNe : slotIdx ≠ cSlot) (hTkNe : sSt.targetKey? ≠ some bk)
        (hBornLt' : ∀ q ∈ born', q.2 < born'.length)
        (hBornBij' : ∀ bk1 i1 bk2 i2, (bk1, i1) ∈ born' → (bk2, i2) ∈ born' → (bk1 = bk2 ↔ i1 = i2))
        (hBornEq' : (if (gSt.bornKeys.map Prod.fst).contains bk then gSt.bornKeys.map Prod.fst else bk :: gSt.bornKeys.map Prod.fst) = born'.map Prod.fst)
        (hTkEq' : sSt.targetKey? = (born'.find? (fun q => q.2 == cSlot)).map Prod.fst)
        (hSubBorn : ∀ k0, (gSt.bornKeys.map Prod.fst).contains k0 = true → (born'.map Prod.fst).contains k0 = true)
        (hBkInBorn : (born'.map Prod.fst).contains bk = true)
        (hNotFrz' : ¬ frozenGlobalMk cSlot { gSt with mst := (p.tag.finishPure false P res).2, bornKeys := born' })
        (hB1' : ∀ s0 d0, ((p.tag.finishPure false P res).2.idealRootCache.find? (fun (k, _) => k == (s0, d0))).isSome = (born'.map Prod.fst).contains (.inl (s0, d0)))
        (hB2' : ∀ r0 d0, gSt.nonB2RootKeys.contains r0 = false → ((p.tag.finishPure false P res).2.hyb.base.rootRoCache.find? (fun (k, _) => k == (r0, d0))).isSome = (born'.map Prod.fst).contains (.inr (r0, d0))),
        𝒟[(match P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
            | none => pure (res, gSt.nonB2RootKeys, born', gSt.bornMkKeys, gSt.globalMkCache, gSt.forgedSlots, gSt.forgedMkIndices)
            | some (_, spqrSalt?) =>
              let mkKey : MkKey S := (bk, effectiveHkdfSaltBytes spqrSalt?)
              let (mkIdx, bornMk') := recordMkKey gSt.bornMkKeys mkKey
              evalGlobalMkCache gSt.globalMkCache mkKey >>= fun (mk, mkc') =>
              let fB := (P.aeadDec mk p.ad p.msg.aeadCt).isSome
              pure (res, gSt.nonB2RootKeys, born', bornMk', mkc',
                if fB then slotIdx :: gSt.forgedSlots else gSt.forgedSlots,
                if fB then mkIdx :: gSt.forgedMkIndices else gSt.forgedMkIndices)) >>= fun r =>
            let (resp, mst') := p.tag.finishPure false P r.1
            f1 (resp, ({
              mst := mst', nonB2RootKeys := r.2.1, bornKeys := r.2.2.1,
              bornMkKeys := r.2.2.2.1, globalMkCache := r.2.2.2.2.1,
              forgedSlots := r.2.2.2.2.2.1, forgedMkIndices := r.2.2.2.2.2.2 } : AuthM5GlobalMkState S))] =
        𝒟[f2 ((p.tag.finishPure false P res).1,
            { mst := eraseTargetCkM5 sSt.targetKey? (p.tag.finishPure false P res).2,
              nonB2RootKeys := gSt.nonB2RootKeys,
              bornKeys := if (gSt.bornKeys.map Prod.fst).contains bk then gSt.bornKeys.map Prod.fst else bk :: gSt.bornKeys.map Prod.fst,
              targetKey? := sSt.targetKey?, targetMkSeed? := sSt.targetMkSeed?,
              targetMkCache := sSt.targetMkCache, halted := false,
              forgedSlot := gSt.forgedSlots.contains cSlot })] := by
      intro bk slotIdx born' drKey res hIdxNe hTkNe hBornLt' hBornBij' hBornEq' hTkEq' hSubBorn hBkInBorn hNotFrz' hB1' hB2'
      cases P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
      | none =>
        simp only [pure_bind]
        exact hContR _ _ _ {
          mst_eq := rfl, nonB2_eq := rfl, born_eq := hBornEq', tk_eq := hTkEq',
          forged_eq := rfl, not_halted := rfl, not_frozen := hNotFrz',
          born_lt := hBornLt', born_bij := hBornBij', mkCache_eq := hR.mkCache_eq,
          mkCache_born := fun e he => hSubBorn e.1.1 (hR.mkCache_born e he),
          mkCache_none := hR.mkCache_none, b1_inv := hB1', b2_inv := hB2' }
      | some sp =>
        rcases sp with ⟨_, spqrSalt?⟩; dsimp only; simp only [bind_assoc, pure_bind]
        refine (OracleComp.evalDist_bind_congr_of_support _ _ _ fun mkp hmkp => ?_).trans (OracleComp.evalDist_bind_const ..)
        have hMkcShape : mkp.2 = gSt.globalMkCache ∨ ∃ mk, mkp.2 = ((bk, effectiveHkdfSaltBytes spqrSalt?), mk) :: gSt.globalMkCache := by
          unfold evalGlobalMkCache at hmkp
          cases hF : gSt.globalMkCache.find? (fun (k, _) => k == (bk, effectiveHkdfSaltBytes spqrSalt?)) with
          | some _ => rw [hF] at hmkp; simp only [support_pure, Set.mem_singleton_iff] at hmkp; subst hmkp; exact Or.inl rfl
          | none => rw [hF] at hmkp; simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hmkp; rcases hmkp with ⟨mk, _, rfl⟩; exact Or.inr ⟨mk, rfl⟩
        exact hContR _ _ _ {
          mst_eq := rfl, nonB2_eq := rfl, born_eq := hBornEq', tk_eq := hTkEq',
          forged_eq := by
            dsimp only
            split_ifs
            · exact (Bool.eq_iff_iff.mpr (by simp [Ne.symm hIdxNe])).symm
            · rfl,
          not_halted := rfl, not_frozen := hNotFrz', born_lt := hBornLt', born_bij := hBornBij',
          mkCache_eq := fun bk0 salt0 hTk0 => by
            rcases hMkcShape with hEq | ⟨mk, hEq⟩
            · rw [hEq]; exact hR.mkCache_eq bk0 salt0 hTk0
            · have hNePair : (bk, effectiveHkdfSaltBytes spqrSalt?) ≠ (bk0, salt0) := fun h => hTkNe (by cases h; exact hTk0)
              rw [hEq]; simp only [List.find?_cons, beq_false_of_ne hNePair]; exact hR.mkCache_eq bk0 salt0 hTk0,
          mkCache_born := fun e he => by
            rcases hMkcShape with hEq | ⟨mk, hEq⟩
            · rw [hEq] at he; exact hSubBorn e.1.1 (hR.mkCache_born e he)
            · rw [hEq] at he; rcases List.mem_cons.mp he with rfl | he'
              · exact hBkInBorn
              · exact hSubBorn e.1.1 (hR.mkCache_born e he'),
          mkCache_none := hR.mkCache_none, b1_inv := hB1', b2_inv := hB2' }
    have hTargetMkStep : ∀ (bk : BKey S) (born' : List (BKey S × Nat))
        (drKey : DRKey) (resG resS : AuthM5RecvScheduleRes S)
        (pS : PreparedAuthM5Recv S) (ms? : Option Bytes)
        (hAd : pS.ad = p.ad) (hMsg : pS.msg = p.msg)
        (hRespEq : (p.tag.finishPure false P resG).1 = ((p.tag.mapHst (eraseTargetCkHyb sSt.targetKey?)).finishPure false P resS).1)
        (hMstEq : ((p.tag.mapHst (eraseTargetCkHyb sSt.targetKey?)).finishPure false P resS).2 =
            eraseTargetCkM5 (some bk) (p.tag.finishPure false P resG).2)
        (hBornLt' : ∀ q ∈ born', q.2 < born'.length)
        (hBornBij' : ∀ bk1 i1 bk2 i2, (bk1, i1) ∈ born' → (bk2, i2) ∈ born' → (bk1 = bk2 ↔ i1 = i2))
        (hBornEq' : (if (gSt.bornKeys.map Prod.fst).contains bk then gSt.bornKeys.map Prod.fst else bk :: gSt.bornKeys.map Prod.fst) = born'.map Prod.fst)
        (hTkEq' : some bk = (born'.find? (fun q => q.2 == cSlot)).map Prod.fst)
        (hSubBorn : ∀ k0, (gSt.bornKeys.map Prod.fst).contains k0 = true → (born'.map Prod.fst).contains k0 = true)
        (hBkInBorn : (born'.map Prod.fst).contains bk = true)
        (hNotFrz' : ¬ frozenGlobalMk cSlot { gSt with mst := (p.tag.finishPure false P resG).2, bornKeys := born' })
        (hCachePre : ∀ salt, (sSt.targetMkCache.find? (fun e => e.1 == salt)).map Prod.snd =
            (gSt.globalMkCache.find? (fun e => e.1 == (bk, salt))).map Prod.snd)
        (hB1' : ∀ s0 d0, ((p.tag.finishPure false P resG).2.idealRootCache.find? (fun (k, _) => k == (s0, d0))).isSome = (born'.map Prod.fst).contains (.inl (s0, d0)))
        (hB2' : ∀ r0 d0, gSt.nonB2RootKeys.contains r0 = false → ((p.tag.finishPure false P resG).2.hyb.base.rootRoCache.find? (fun (k, _) => k == (r0, d0))).isSome = (born'.map Prod.fst).contains (.inr (r0, d0))),
        𝒟[(match P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
            | none => pure (resG, gSt.nonB2RootKeys, born', gSt.bornMkKeys, gSt.globalMkCache, gSt.forgedSlots, gSt.forgedMkIndices)
            | some (_, spqrSalt?) =>
              let mkKey : MkKey S := (bk, effectiveHkdfSaltBytes spqrSalt?)
              let (mkIdx, bornMk') := recordMkKey gSt.bornMkKeys mkKey
              evalGlobalMkCache gSt.globalMkCache mkKey >>= fun (mk, mkc') =>
              let fB := (P.aeadDec mk p.ad p.msg.aeadCt).isSome
              pure (resG, gSt.nonB2RootKeys, born', bornMk', mkc',
                if fB then cSlot :: gSt.forgedSlots else gSt.forgedSlots,
                if fB then mkIdx :: gSt.forgedMkIndices else gSt.forgedMkIndices)) >>= fun r =>
            let (resp, mst') := p.tag.finishPure false P r.1
            f1 (resp, ({
              mst := mst', nonB2RootKeys := r.2.1, bornKeys := r.2.2.1,
              bornMkKeys := r.2.2.2.1, globalMkCache := r.2.2.2.2.1,
              forgedSlots := r.2.2.2.2.2.1, forgedMkIndices := r.2.2.2.2.2.2 } : AuthM5GlobalMkState S))] =
        𝒟[evalSlotTargetForged P .idealMk drKey pS ms? sSt.targetMkCache >>= fun (fS, mkc') =>
            let (resp, mst') := (p.tag.mapHst (eraseTargetCkHyb sSt.targetKey?)).finishPure false P resS
            f2 (resp, ({
              mst := mst', nonB2RootKeys := gSt.nonB2RootKeys,
              bornKeys := if (gSt.bornKeys.map Prod.fst).contains bk then gSt.bornKeys.map Prod.fst else bk :: gSt.bornKeys.map Prod.fst,
              targetKey? := some bk, targetMkSeed? := ms?, targetMkCache := mkc',
              halted := false, forgedSlot := gSt.forgedSlots.contains cSlot || fS } : AuthM5SlotState S))] := by
      intro bk born' drKey resG resS pS ms? hAd hMsg hRespEq hMstEq hBornLt' hBornBij' hBornEq' hTkEq' hSubBorn hBkInBorn hNotFrz' hCachePre hB1' hB2'
      have mkRel : ∀ (bMk : List (MkKey S × Nat)) (gMkc : List (MkKey S × MessageKeys))
          (tMkc : List (List.Vector UInt8 32 × MessageKeys)) (fS : Bool) (fSlots fMk : List Nat),
          (gSt.forgedSlots.contains cSlot || fS) = fSlots.contains cSlot →
          (∀ salt0, (tMkc.find? (fun e => e.1 == salt0)).map Prod.snd = (gMkc.find? (fun e => e.1 == (bk,
              salt0))).map Prod.snd) →
          (∀ e ∈ gMkc, (born'.map Prod.fst).contains e.1.1 = true) →
          SlotGlobalRel cSlot
            { mst := (p.tag.finishPure false P resG).2, nonB2RootKeys := gSt.nonB2RootKeys, bornKeys := born',
              bornMkKeys := bMk, globalMkCache := gMkc, forgedSlots := fSlots, forgedMkIndices := fMk }
            { mst := ((p.tag.mapHst (eraseTargetCkHyb sSt.targetKey?)).finishPure false P resS).2,
              nonB2RootKeys := gSt.nonB2RootKeys,
              bornKeys := if (gSt.bornKeys.map Prod.fst).contains bk then gSt.bornKeys.map Prod.fst else bk :: gSt.bornKeys.map Prod.fst,
              targetKey? := some bk, targetMkSeed? := ms?, targetMkCache := tMkc,
              halted := false, forgedSlot := gSt.forgedSlots.contains cSlot || fS } :=
        fun _ _ _ _ _ _ hF hMC hMB =>
          { mst_eq := hMstEq, nonB2_eq := rfl, born_eq := hBornEq', tk_eq := hTkEq',
            forged_eq := hF, not_halted := rfl, not_frozen := hNotFrz', born_lt := hBornLt', born_bij := hBornBij',
            mkCache_eq := fun _ salt0 hEq => by injection hEq with hB; subst hB; exact hMC salt0,
            mkCache_born := hMB, mkCache_none := fun h => (by cases h), b1_inv := hB1', b2_inv := hB2' }
      unfold evalSlotTargetForged; rw [hAd, hMsg]
      cases P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
      | none =>
        simp only [pure_bind]; rw [← hRespEq]
        exact hContR _ _ _ (mkRel _ _ _ false _ _ (by simp) hCachePre (fun e he => hSubBorn e.1.1 (hR.mkCache_born e he)))
      | some sp =>
        rcases sp with ⟨_, spqrSalt?⟩
        dsimp only; unfold evalGlobalMkCache evalTargetMkCache
        have hPre := hCachePre (effectiveHkdfSaltBytes spqrSalt?)
        cases hG : gSt.globalMkCache.find? (fun (k, _) => k == (bk, effectiveHkdfSaltBytes spqrSalt?)) with
        | some eG =>
          rcases eG with ⟨_, mkG⟩
          cases hS : sSt.targetMkCache.find? (fun (s, _) => s == effectiveHkdfSaltBytes spqrSalt?) with
          | none => rw [hG, hS] at hPre; cases hPre
          | some eS =>
            rcases eS with ⟨_, mkS⟩
            rw [hG, hS] at hPre; simp only [Option.map_some, Option.some.injEq] at hPre; subst hPre
            simp only [pure_bind]; rw [← hRespEq]
            exact hContR _ _ _ (mkRel _ _ _ _ _ _ (by cases (P.aeadDec mkS p.ad p.msg.aeadCt).isSome <;> simp)
              hCachePre (fun e he => hSubBorn e.1.1 (hR.mkCache_born e he)))
        | none =>
          cases hS : sSt.targetMkCache.find? (fun (s, _) => s == effectiveHkdfSaltBytes spqrSalt?) with
          | some _ => rw [hG, hS] at hPre; cases hPre
          | none =>
            simp only [bind_assoc, pure_bind]
            refine OracleComp.evalDist_bind_congr_of_support sampleMessageKeys80 _ _ fun mk _ => ?_
            rw [← hRespEq]
            exact hContR _ _ _ (mkRel _ _ _ _ _ _ (by cases (P.aeadDec mk p.ad p.msg.aeadCt).isSome <;> simp)
              (fun salt0 => by
                by_cases hEqS : effectiveHkdfSaltBytes spqrSalt? = salt0
                · subst hEqS; simp
                · have hNePair : (bk, effectiveHkdfSaltBytes spqrSalt?) ≠ (bk,
                      salt0) := fun h => hEqS (congrArg Prod.snd h)
                  simp only [List.find?_cons, beq_false_of_ne hEqS, beq_false_of_ne hNePair]; exact hCachePre salt0)
              (fun e he => by
                rcases List.mem_cons.mp he with rfl | he'
                · exact hBkInBorn
                · exact hSubBorn e.1.1 (hR.mkCache_born e he')))
    have hBornMeta : ∀ (bk : BKey S),
        let born' := (recordBKey gSt.bornKeys bk).2
        (∀ q ∈ born', q.2 < born'.length) ∧
        (∀ bk1 i1 bk2 i2, (bk1, i1) ∈ born' → (bk2, i2) ∈ born' → (bk1 = bk2 ↔ i1 = i2)) ∧
        (born'.map Prod.fst = if
            (gSt.bornKeys.map Prod.fst).contains bk then gSt.bornKeys.map Prod.fst else bk :: gSt.bornKeys.map Prod.fst) ∧
        (∀ c, (born'.find? (fun q => q.2 == c)).map Prod.fst =
          if (gSt.bornKeys.map Prod.fst).contains bk then (gSt.bornKeys.find? (fun q => q.2 == c)).map Prod.fst
          else if gSt.bornKeys.length == c then some bk else (gSt.bornKeys.find? (fun q => q.2 == c)).map Prod.fst) ∧
        (∀ c, ((recordBKey gSt.bornKeys bk).1 == c) = ((born'.find? (fun q => q.2 == c)).map Prod.fst == some bk)) ∧
        (∀ k0, (gSt.bornKeys.map Prod.fst).contains k0 = true → (born'.map Prod.fst).contains k0 = true) ∧
        ((born'.map Prod.fst).contains bk = true) := by
      intro bk; obtain ⟨_, _, h1, h2, h3, h4, h5⟩ := recordBKey_spec gSt.bornKeys bk hR.born_lt hR.born_bij
      refine ⟨h1, h2, h3, h4, h5, fun k0 hk0 => by
        rw [h3]; cases (gSt.bornKeys.map Prod.fst).contains bk
        · simp only [Bool.false_eq_true, ↓reduceIte, List.contains_cons, hk0, Bool.or_true]
        · simpa only [↓reduceIte] using hk0, by
        rw [h3]; cases hC : (gSt.bornKeys.map Prod.fst).contains bk
        · simp
        · simpa only [↓reduceIte] using hC⟩
    have hFreshTargetCache : ∀ bk, (gSt.bornKeys.map Prod.fst).contains bk = false → sSt.targetKey? = none →
        ∀ salt, (sSt.targetMkCache.find? (fun e => e.1 == salt)).map Prod.snd =
          (gSt.globalMkCache.find? (fun e => e.1 == (bk, salt))).map Prod.snd := fun bk hBorn hTkNone salt => by
      rw [hR.mkCache_none hTkNone]
      have hNoneG : gSt.globalMkCache.find? (fun e => e.1 == (bk, salt)) = none := by
        rw [List.find?_eq_none]; intro e he hEq
        have hB := hR.mkCache_born e he; rw [congrArg Prod.fst (beq_iff_eq.mp hEq), hBorn] at hB; cases hB
      rw [hNoneG]; rfl
    have hBornNewEqMeta : ∀ bk, (gSt.bornKeys.map Prod.fst).contains bk = false → gSt.bornKeys.length = cSlot →
        sSt.targetKey? = none ∧ (gSt.bornKeys.length == cSlot) = true ∧
        some bk = ((recordBKey gSt.bornKeys bk).2.find? (fun q => q.2 == cSlot)).map Prod.fst ∧
        (recordBKey gSt.bornKeys bk).1 = cSlot := fun bk hBorn hLenEq => by
      obtain ⟨_, _, _, hTkMap', hIdxMap', _, _⟩ := hBornMeta bk
      have hTkNone : sSt.targetKey? = none := by
        cases hTk : sSt.targetKey? with | none => rfl | some bk0 => have := (hTkSomeLt bk0 hTk).2; omega
      have hLenBeq : (gSt.bornKeys.length == cSlot) = true := beq_iff_eq.mpr hLenEq
      have hTkNew : some bk = ((recordBKey gSt.bornKeys bk).2.find? (fun q => q.2 == cSlot)).map Prod.fst := by
        rw [hTkMap' cSlot, hBorn, hLenBeq]; simp
      exact ⟨hTkNone, hLenBeq, hTkNew, beq_iff_eq.mp (by simpa [← hTkNew] using hIdxMap' cSlot)⟩
    have hBornNewNeMeta : ∀ bk, (gSt.bornKeys.map Prod.fst).contains bk = false → gSt.bornKeys.length ≠ cSlot →
        (gSt.bornKeys.length == cSlot) = false ∧ sSt.targetKey? ≠ some bk ∧
        sSt.targetKey? = ((recordBKey gSt.bornKeys bk).2.find? (fun q => q.2 == cSlot)).map Prod.fst ∧
        (recordBKey gSt.bornKeys bk).1 ≠ cSlot := fun bk hBorn hLenEq => by
      obtain ⟨_, _, _, hTkMap', hIdxMap', _, _⟩ := hBornMeta bk
      have hLenBeq : (gSt.bornKeys.length == cSlot) = false := beq_false_of_ne hLenEq
      have hTkNe : sSt.targetKey? ≠ some bk := fun h => by have hC := (hTkSomeLt bk h).1; rw [hBorn] at hC; cases hC
      have hTkNew : sSt.targetKey? = ((recordBKey gSt.bornKeys bk).2.find? (fun q => q.2 == cSlot)).map Prod.fst := by
        rw [hTkMap' cSlot, hBorn, hLenBeq, hR.tk_eq]; simp
      exact ⟨hLenBeq, hTkNe, hTkNew, fun hEq => by have h1 := hIdxMap' cSlot; rw [beq_iff_eq.mpr hEq, ← hTkNew] at h1; exact hTkNe (beq_iff_eq.mp h1.symm)⟩
    have hBornHitMeta : ∀ bk, (gSt.bornKeys.map Prod.fst).contains bk = true →
        let born' := (recordBKey gSt.bornKeys bk).2
        sSt.targetKey? = (born'.find? (fun q => q.2 == cSlot)).map Prod.fst ∧
        (sSt.targetKey? = some bk → (recordBKey gSt.bornKeys bk).1 = cSlot) ∧
        (sSt.targetKey? ≠ some bk → (recordBKey gSt.bornKeys bk).1 ≠ cSlot) := fun bk hBorn => by
      obtain ⟨_, _, _, hTkMap', hIdxMap', _, _⟩ := hBornMeta bk
      have hTkNew : sSt.targetKey? = ((recordBKey gSt.bornKeys bk).2.find? (fun q => q.2 == cSlot)).map Prod.fst := by
        rw [hTkMap' cSlot, hBorn, hR.tk_eq]; simp
      exact ⟨hTkNew, fun h => beq_iff_eq.mp (by simpa [← hTkNew, h] using hIdxMap' cSlot),
        fun h hEq => by have h1 := hIdxMap' cSlot; rw [beq_iff_eq.mpr hEq, ← hTkNew] at h1; exact h (beq_iff_eq.mp h1.symm)⟩
    unfold evalAuthM5GlobalMkRecvSchedule evalAuthM5SlotHaltRecvSchedule; dsimp only
    rw [hR.mst_eq, hR.nonB2_eq, hR.born_eq, hR.forged_eq, hBaseE.1, hBaseE.2, hBaseEq, hMkcE]
    cases p.matchedSess? with
    | some s =>
      dsimp only; cases p.sameEph
      · simp only [Bool.false_eq_true, ↓reduceIte]
        set bk : BKey S := .inl (s.sid, p.dhRatchet)
        obtain ⟨hBornLt', hBornBij', hBornMap', _, _, hSubBorn, hBkInBorn⟩ := hBornMeta bk
        cases hBorn : (gSt.bornKeys.map Prod.fst).contains bk
        · have hNoneIrc : gSt.mst.idealRootCache.find? (fun (k, _) => k == (s.sid, p.dhRatchet)) = none := by
            have hIs := hR.b1_inv s.sid p.dhRatchet; rw [hBorn] at hIs
            exact Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp hIs)
          simp only [Bool.false_eq_true, ↓reduceIte, List.length_map]
          by_cases hLenEq : gSt.bornKeys.length = cSlot
          · obtain ⟨hTkNone, hLenBeq, hTkNew, hIdxEq⟩ := hBornNewEqMeta bk hBorn hLenEq
            have hMapNone : p.tag.mapHst (eraseTargetCkHyb none) = p.tag := by cases p.tag <;> rfl
            simp only [hLenBeq, ↓reduceIte, hTkNone, eraseTargetCkM5, hMapNone,
              evalIdealRootCache, hNoneIrc, sampleSlotBirthMkSeed, hIdxEq, bind_assoc, pure_bind]
            refine OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun r _ =>
              (OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun ck _ => ?_).trans (OracleComp.evalDist_bind_const ..)
            have hFC := slotBase_authM5RecvTag_finishPure_caches P p.tag
              (none, gSt.mst.hyb.base.roCache, gSt.mst.hyb.base.rootRoCache, ((s.sid, p.dhRatchet), (r,
                  ck)) :: gSt.mst.idealRootCache, gSt.mst.mkSaltCache)
            have hRes1 := hTargetMkStep bk (recordBKey gSt.bornKeys bk).2 s.drKey
              (none, gSt.mst.hyb.base.roCache, gSt.mst.hyb.base.rootRoCache,
                ((s.sid, p.dhRatchet), (r, ck)) :: gSt.mst.idealRootCache, gSt.mst.mkSaltCache)
              (none, gSt.mst.hyb.base.roCache, gSt.mst.hyb.base.rootRoCache,
                ((s.sid, p.dhRatchet), (r, [])) :: gSt.mst.idealRootCache, gSt.mst.mkSaltCache)
              { p with matchedSess? := some s, sameEph := false, hstDec := eraseTargetCkHyb none p.hstDec, tag := p.tag } none rfl rfl
              (by rw [hTkNone, hMapNone]; cases p.tag <;> rfl)
              (by rw [hTkNone, hMapNone]; cases p.tag <;> (simp only [AuthM5RecvTag.finishPure, finishAuthM5RecvOPK, finishAuthM5RecvNoOPK, eraseTargetCkM5, bk]; rw [eraseTargetCkCache_cons_eq, eraseTargetCkCache_eq_of_find?_none _ _ hNoneIrc]))
              hBornLt' hBornBij' hBornMap'.symm hTkNew hSubBorn hBkInBorn
              (by intro ⟨_, _, hM⟩; dsimp only at hM; rw [← hTkNew] at hM; exact hM)
              (hFreshTargetCache bk hBorn hTkNone)
              (fun s0 d0 => by
                rw [hFC.1, hBornMap', hBorn]; simp only [Bool.false_eq_true, ↓reduceIte]
                by_cases hEq : (s.sid, p.dhRatchet) = (s0, d0)
                · cases hEq; simp [bk]
                · simp only [List.find?_cons, beq_false_of_ne hEq, List.contains_cons, bk,
                    beq_false_of_ne (fun h => hEq (Sum.inl.inj h).symm), Bool.false_or, hR.b1_inv s0 d0])
              (fun r0 d0 hc => by rw [hFC.2, hBornMap', hBorn]; simp [bk, hR.b2_inv r0 d0 hc])
            simpa only [hTkNone, hMapNone, hBorn, Bool.false_eq_true, ↓reduceIte] using hRes1
          · obtain ⟨hLenBeq, hTkNe, hTkNew, hIdxNe⟩ := hBornNewNeMeta bk hBorn hLenEq
            simp only [hLenBeq, Bool.false_eq_true, ↓reduceIte]
            rw [evalIdealRootCache_erase_ne sSt.targetKey? s.sid p.dhRatchet hTkNe gSt.mst, bind_map_left]
            simp only [bind_assoc]
            refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun ⟨⟨rk1, ck1_0⟩, irc'⟩ hx => ?_
            dsimp only [Prod.map, id]; simp only [pure_bind]
            rw [hResErase, authM5RecvTag_finishPure_erase]; dsimp only [Prod.map, id]
            have hIrcNew : irc' = ((s.sid, p.dhRatchet), (rk1, ck1_0)) :: gSt.mst.idealRootCache := by
              unfold evalIdealRootCache at hx; rw [hNoneIrc] at hx
              simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
              rcases hx with ⟨_, _, _, _, hEq⟩; injection hEq with h1 h2; injection h1 with h11 h12; subst h11; subst h12; exact h2
            have hFC := slotBase_authM5RecvTag_finishPure_caches P p.tag
              (none, gSt.mst.hyb.base.roCache, gSt.mst.hyb.base.rootRoCache, irc', gSt.mst.mkSaltCache)
            have hRes := hNonTargetMkStep bk (recordBKey gSt.bornKeys bk).1 (recordBKey gSt.bornKeys bk).2 s.drKey
              (none, gSt.mst.hyb.base.roCache, gSt.mst.hyb.base.rootRoCache, irc', gSt.mst.mkSaltCache)
              hIdxNe hTkNe hBornLt' hBornBij' hBornMap'.symm hTkNew hSubBorn hBkInBorn
              (by intro ⟨_, _, hM⟩; dsimp only at hM; rw [← hTkNew, hR.tk_eq] at hM; exact hR.not_frozen ⟨hR.born_lt, hR.born_bij, hM⟩)
              (fun s0 d0 => by
                rw [hFC.1, hIrcNew, hBornMap', hBorn]; simp only [Bool.false_eq_true, ↓reduceIte]
                by_cases hEq : (s.sid, p.dhRatchet) = (s0, d0)
                · cases hEq; simp [bk]
                · simp only [List.find?_cons, beq_false_of_ne hEq, List.contains_cons, bk,
                    beq_false_of_ne (fun h => hEq (Sum.inl.inj h).symm), Bool.false_or, hR.b1_inv s0 d0])
              (fun r0 d0 hc => by rw [hFC.2, hBornMap', hBorn]; simp [bk, hR.b2_inv r0 d0 hc])
            simpa only [hBorn, Bool.false_eq_true, ↓reduceIte, Bool.or_false] using hRes
        · have hIsSome := hR.b1_inv s.sid p.dhRatchet; rw [hBorn] at hIsSome
          obtain ⟨⟨_, _⟩, hFind0⟩ := Option.isSome_iff_exists.mp hIsSome
          obtain ⟨hTkNew, hIdxEqOf, hIdxNeOf⟩ := hBornHitMeta bk hBorn
          have hFC := slotBase_authM5RecvTag_finishPure_caches P p.tag
            (none, gSt.mst.hyb.base.roCache, gSt.mst.hyb.base.rootRoCache, gSt.mst.idealRootCache, gSt.mst.mkSaltCache)
          simp only [↓reduceIte]
          by_cases hIsTk : sSt.targetKey? = some bk
          · have hFin := authM5RecvTag_finishPure_erase P (some bk) p.tag
              (none, gSt.mst.hyb.base.roCache, gSt.mst.hyb.base.rootRoCache, gSt.mst.idealRootCache, gSt.mst.mkSaltCache)
            simp only [hIsTk, beq_self_eq_true, ↓reduceIte, evalIdealRootCache, hFind0, hIdxEqOf hIsTk, bind_assoc,
                pure_bind]
            simpa only [hIsTk, hBorn, ↓reduceIte] using hTargetMkStep bk (recordBKey gSt.bornKeys bk).2 s.drKey _ _
              { p with matchedSess? := some s, sameEph := false, hstDec := eraseTargetCkHyb (some bk) p.hstDec, tag := p.tag.mapHst (eraseTargetCkHyb (some bk)) }
              sSt.targetMkSeed? rfl rfl (by rw [hIsTk]; exact (congrArg Prod.fst hFin).symm) (by rw [hIsTk]; exact congrArg Prod.snd hFin)
              hBornLt' hBornBij' hBornMap'.symm (hIsTk ▸ hTkNew) hSubBorn hBkInBorn
              (by intro ⟨_, _, hM⟩; dsimp only at hM; rw [← hTkNew, hR.tk_eq] at hM; exact hR.not_frozen ⟨hR.born_lt, hR.born_bij, hM⟩)
              (fun salt => hR.mkCache_eq bk salt hIsTk)
              (fun s0 d0 => by rw [hFC.1, hBornMap', hBorn]; exact hR.b1_inv s0 d0)
              (fun r0 d0 hc => by rw [hFC.2, hBornMap', hBorn]; exact hR.b2_inv r0 d0 hc)
          · simp only [beq_false_of_ne hIsTk, Bool.false_eq_true, ↓reduceIte]
            rw [evalIdealRootCache_erase_ne sSt.targetKey? s.sid p.dhRatchet hIsTk gSt.mst, bind_map_left]
            simp only [evalIdealRootCache, hFind0, bind_assoc, pure_bind]; dsimp only [Prod.map, id]
            rw [hResErase, authM5RecvTag_finishPure_erase]; dsimp only [Prod.map, id]
            simpa only [hBorn, ↓reduceIte,
                Bool.or_false] using hNonTargetMkStep bk (recordBKey gSt.bornKeys bk).1 (recordBKey gSt.bornKeys bk).2 s.drKey _
              (hIdxNeOf hIsTk) hIsTk hBornLt' hBornBij' hBornMap'.symm hTkNew hSubBorn hBkInBorn
              (by intro ⟨_, _, hM⟩; dsimp only at hM; rw [← hTkNew, hR.tk_eq] at hM; exact hR.not_frozen ⟨hR.born_lt, hR.born_bij, hM⟩)
              (fun s0 d0 => by rw [hFC.1, hBornMap', hBorn]; exact hR.b1_inv s0 d0)
              (fun r0 d0 hc => by rw [hFC.2, hBornMap', hBorn]; exact hR.b2_inv r0 d0 hc)
      · simp only [↓reduceIte]
        have hSame := fun opt => hFinishPlain opt gSt.mst.hyb.base.roCache gSt.mst.hyb.base.rootRoCache
          gSt.mst.idealRootCache gSt.nonB2RootKeys (by intro ⟨_, _, hM⟩; exact hR.not_frozen ⟨hR.born_lt, hR.born_bij, hM⟩) hR.b1_inv hR.b2_inv
        cases P.spqrInitRecv s.drKey.pqrKey p.msg.pqRatchetMsg with
        | none => simp only [pure_bind, Bool.or_false]; exact hSame none
        | some _ => dsimp only; split_ifs <;> (simp only [pure_bind, Bool.or_false]; exact hSame _)
    | none =>
      dsimp only; simp only [bind_assoc]
      refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun ⟨drKey, roCache'⟩ _ => ?_
      cases p.isUncorruptedHonestSender
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases hKill : isTargetB2RootKey sSt.targetKey? drKey.rootKey
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hNeTk : sSt.targetKey? ≠ some (.inr (drKey.rootKey, p.dhRatchet)) :=
            fun h => by rw [h] at hKill; simp [isTargetB2RootKey] at hKill
          rw [evalRootKdfOrRo_erase_ne P sSt.targetKey? drKey.rootKey p.dhRatchet hNeTk gSt.mst, bind_map_left]
          simp only [bind_assoc]
          refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun rkp hrkp => ?_
          obtain ⟨hNotFrz', hRrcInv⟩ := hNonKillRrc drKey.rootKey p.dhRatchet hKill rkp hrkp
          rcases rkp with ⟨⟨rk1, ck1_0⟩, rootRoCache'⟩; dsimp only [Prod.map, id] at hRrcInv ⊢
          have hCorr := fun opt => hFinishPlain opt roCache' rootRoCache' gSt.mst.idealRootCache
            (drKey.rootKey :: gSt.nonB2RootKeys) (hNotFrz' _) hR.b1_inv hRrcInv
          cases P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
          | none => simp only [pure_bind, Bool.or_false]; exact hCorr none
          | some _ => dsimp only; cases P.aeadDec _ _ _ <;> (simp only [pure_bind, Bool.or_false]; exact hCorr _)
        · simp only [↓reduceIte, pure_bind]
          rcases (slotBase_isTargetB2RootKey_eq_true_iff _ _).mp hKill with ⟨dh0, hTk0⟩
          have hTkG : (gSt.bornKeys.find? (fun p => p.2 == cSlot)).map Prod.fst = some (.inr (drKey.rootKey, dh0)) := by
            rw [← hR.tk_eq, hTk0]
          refine (OracleComp.evalDist_bind_congr_of_support _ _ _ fun rkp _ => ?_).trans (OracleComp.evalDist_bind_const ..)
          have hCall : ∀ opt,
              𝒟[f1 ((p.tag.finishPure false P (opt, roCache', rkp.2, gSt.mst.idealRootCache, gSt.mst.mkSaltCache)).1,
                { gSt with
                    mst := (p.tag.finishPure false P (opt, roCache', rkp.2, gSt.mst.idealRootCache, gSt.mst.mkSaltCache)).2,
                    nonB2RootKeys := drKey.rootKey :: gSt.nonB2RootKeys })] = 𝒟[f2 (.noneResp, sKillSt)] := fun opt =>
            hContF _ .noneResp _ sKillSt ⟨hR.born_lt, hR.born_bij, by dsimp only; rw [hTkG]; simp⟩ rfl hR.forged_eq.symm
          cases P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
          | none => simp only [pure_bind]; exact hCall none
          | some _ => dsimp only; cases P.aeadDec _ _ _ <;> (simp only [pure_bind]; exact hCall _)
      · simp only [↓reduceIte]
        cases hInNonB2 : gSt.nonB2RootKeys.contains drKey.rootKey
        · simp only [Bool.false_eq_true, ↓reduceIte]
          set bk : BKey S := .inr (drKey.rootKey, p.dhRatchet)
          obtain ⟨hBornLt', hBornBij', hBornMap', _, _, hSubBorn, hBkInBorn⟩ := hBornMeta bk
          cases hBorn : (gSt.bornKeys.map Prod.fst).contains bk
          · have hNoneRrc : gSt.mst.hyb.base.rootRoCache.find? (fun (k, _) => k == (drKey.rootKey, p.dhRatchet)) = none := by
              have hIs := hR.b2_inv drKey.rootKey p.dhRatchet hInNonB2; rw [hBorn] at hIs
              exact Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp hIs)
            simp only [Bool.false_eq_true, ↓reduceIte, List.length_map]
            by_cases hLenEq : gSt.bornKeys.length = cSlot
            · obtain ⟨hTkNone, hLenBeq, hTkNew, hIdxEq⟩ := hBornNewEqMeta bk hBorn hLenEq
              have hMapNone : p.tag.mapHst (eraseTargetCkHyb none) = p.tag := by cases p.tag <;> rfl
              simp only [hLenBeq, ↓reduceIte, hTkNone, eraseTargetCkM5, hMapNone,
                evalRootKdfOrRo, Bool.not_true, Bool.false_eq_true, hNoneRrc, sampleSlotBirthMkSeed, hIdxEq, bind_assoc, pure_bind]
              refine OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun r _ =>
                (OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun ck _ => ?_).trans (OracleComp.evalDist_bind_const ..)
              have hFC := slotBase_authM5RecvTag_finishPure_caches P p.tag
                (none, roCache', ((drKey.rootKey, p.dhRatchet), (r, ck)) :: gSt.mst.hyb.base.rootRoCache,
                    gSt.mst.idealRootCache, gSt.mst.mkSaltCache)
              have hRes1 := hTargetMkStep bk (recordBKey gSt.bornKeys bk).2 drKey
                (none, roCache', ((drKey.rootKey, p.dhRatchet), (r, ck)) :: gSt.mst.hyb.base.rootRoCache,
                  gSt.mst.idealRootCache, gSt.mst.mkSaltCache)
                (none, roCache', ((drKey.rootKey, p.dhRatchet), (r, [])) :: gSt.mst.hyb.base.rootRoCache,
                  gSt.mst.idealRootCache, gSt.mst.mkSaltCache)
                { p with isUncorruptedHonestSender := true, matchedSess? := none, hstDec := eraseTargetCkHyb none p.hstDec, tag := p.tag } none rfl rfl
                (by rw [hTkNone, hMapNone]; cases p.tag <;> rfl)
                (by rw [hTkNone, hMapNone]; cases p.tag <;> (simp only [AuthM5RecvTag.finishPure, finishAuthM5RecvOPK, finishAuthM5RecvNoOPK, eraseTargetCkM5, bk]; rw [eraseTargetCkCache_cons_eq, eraseTargetCkCache_eq_of_find?_none _ _ hNoneRrc]))
                hBornLt' hBornBij' hBornMap'.symm hTkNew hSubBorn hBkInBorn
                (by intro ⟨_, _, hM⟩; dsimp only at hM; rw [← hTkNew] at hM; dsimp only [bk] at hM; rw [hInNonB2] at hM; cases hM)
                (hFreshTargetCache bk hBorn hTkNone)
                (fun s0 d0 => by rw [hFC.1, hBornMap', hBorn]; simp [bk, hR.b1_inv s0 d0])
                (fun r0 d0 hc => by
                  rw [hFC.2, hBornMap', hBorn]; simp only [Bool.false_eq_true, ↓reduceIte]
                  by_cases hEq : (drKey.rootKey, p.dhRatchet) = (r0, d0)
                  · cases hEq; simp [bk]
                  · simp only [List.find?_cons, beq_false_of_ne hEq, List.contains_cons, bk,
                      beq_false_of_ne (fun h => hEq (Sum.inr.inj h).symm), Bool.false_or, hR.b2_inv r0 d0 hc])
              simpa only [hTkNone, hMapNone, hBorn, Bool.false_eq_true, ↓reduceIte] using hRes1
            · obtain ⟨hLenBeq, hTkNe, hTkNew, hIdxNe⟩ := hBornNewNeMeta bk hBorn hLenEq
              simp only [hLenBeq, Bool.false_eq_true, ↓reduceIte]
              rw [evalRootKdfOrRo_erase_ne P sSt.targetKey? drKey.rootKey p.dhRatchet hTkNe gSt.mst, bind_map_left]
              simp only [bind_assoc]
              refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun ⟨⟨rk1, ck1_0⟩, rrc'⟩ hx => ?_
              dsimp only [Prod.map, id]; simp only [pure_bind]
              rw [hResErase, authM5RecvTag_finishPure_erase]; dsimp only [Prod.map, id]
              have hRrcNew : rrc' = ((drKey.rootKey, p.dhRatchet), (rk1, ck1_0)) :: gSt.mst.hyb.base.rootRoCache :=
                evalRootKdfOrRo_true_none_cons P gSt.mst.hyb.base.rootRoCache drKey.rootKey p.dhRatchet hNoneRrc _ hx
              have hFC := slotBase_authM5RecvTag_finishPure_caches P p.tag
                (none, roCache', rrc', gSt.mst.idealRootCache, gSt.mst.mkSaltCache)
              have hRes := hNonTargetMkStep bk (recordBKey gSt.bornKeys bk).1 (recordBKey gSt.bornKeys bk).2 drKey
                (none, roCache', rrc', gSt.mst.idealRootCache, gSt.mst.mkSaltCache)
                hIdxNe hTkNe hBornLt' hBornBij' hBornMap'.symm hTkNew hSubBorn hBkInBorn
                (by intro ⟨_, _, hM⟩; dsimp only at hM; rw [← hTkNew, hR.tk_eq] at hM; exact hR.not_frozen ⟨hR.born_lt, hR.born_bij, hM⟩)
                (fun s0 d0 => by rw [hFC.1, hBornMap', hBorn]; simp [bk, hR.b1_inv s0 d0])
                (fun r0 d0 hc => by
                  rw [hFC.2, hRrcNew, hBornMap', hBorn]; simp only [Bool.false_eq_true, ↓reduceIte]
                  by_cases hEq : (drKey.rootKey, p.dhRatchet) = (r0, d0)
                  · cases hEq; simp [bk]
                  · simp only [List.find?_cons, beq_false_of_ne hEq, List.contains_cons, bk,
                      beq_false_of_ne (fun h => hEq (Sum.inr.inj h).symm), Bool.false_or, hR.b2_inv r0 d0 hc])
              simpa only [hBorn, Bool.false_eq_true, ↓reduceIte, Bool.or_false] using hRes
          · have hIsSome := hR.b2_inv drKey.rootKey p.dhRatchet hInNonB2; rw [hBorn] at hIsSome
            obtain ⟨⟨_, _⟩, hFind0⟩ := Option.isSome_iff_exists.mp hIsSome
            obtain ⟨hTkNew, hIdxEqOf, hIdxNeOf⟩ := hBornHitMeta bk hBorn
            have hFC := slotBase_authM5RecvTag_finishPure_caches P p.tag
              (none, roCache', gSt.mst.hyb.base.rootRoCache, gSt.mst.idealRootCache, gSt.mst.mkSaltCache)
            simp only [↓reduceIte]
            by_cases hIsTk : sSt.targetKey? = some bk
            · have hFin := authM5RecvTag_finishPure_erase P (some bk) p.tag
                (none, roCache', gSt.mst.hyb.base.rootRoCache, gSt.mst.idealRootCache, gSt.mst.mkSaltCache)
              simp only [hIsTk, beq_self_eq_true, ↓reduceIte, evalRootKdfOrRo, Bool.not_true,
                Bool.false_eq_true, hFind0, hIdxEqOf hIsTk, bind_assoc, pure_bind]
              simpa only [hIsTk, hBorn, ↓reduceIte] using hTargetMkStep bk (recordBKey gSt.bornKeys bk).2 drKey _ _
                { p with isUncorruptedHonestSender := true, matchedSess? := none, hstDec := eraseTargetCkHyb (some bk) p.hstDec, tag := p.tag.mapHst (eraseTargetCkHyb (some bk)) }
                sSt.targetMkSeed? rfl rfl (by rw [hIsTk]; exact (congrArg Prod.fst hFin).symm) (by rw [hIsTk]; exact congrArg Prod.snd hFin)
                hBornLt' hBornBij' hBornMap'.symm (hIsTk ▸ hTkNew) hSubBorn hBkInBorn
                (by intro ⟨_, _, hM⟩; dsimp only at hM; rw [← hTkNew, hR.tk_eq] at hM; exact hR.not_frozen ⟨hR.born_lt, hR.born_bij, hM⟩)
                (fun salt => hR.mkCache_eq bk salt hIsTk)
                (fun s0 d0 => by rw [hFC.1, hBornMap', hBorn]; exact hR.b1_inv s0 d0)
                (fun r0 d0 hc => by rw [hFC.2, hBornMap', hBorn]; exact hR.b2_inv r0 d0 hc)
            · simp only [beq_false_of_ne hIsTk, Bool.false_eq_true, ↓reduceIte]
              rw [evalRootKdfOrRo_erase_ne P sSt.targetKey? drKey.rootKey p.dhRatchet hIsTk gSt.mst, bind_map_left]
              simp only [evalRootKdfOrRo, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hFind0, pure_bind]; dsimp only [Prod.map, id]
              rw [hResErase, authM5RecvTag_finishPure_erase]; dsimp only [Prod.map, id]
              simpa only [hBorn, ↓reduceIte,
                  Bool.or_false] using hNonTargetMkStep bk (recordBKey gSt.bornKeys bk).1 (recordBKey gSt.bornKeys bk).2 drKey _
                (hIdxNeOf hIsTk) hIsTk hBornLt' hBornBij' hBornMap'.symm hTkNew hSubBorn hBkInBorn
                (by intro ⟨_, _, hM⟩; dsimp only at hM; rw [← hTkNew, hR.tk_eq] at hM; exact hR.not_frozen ⟨hR.born_lt, hR.born_bij, hM⟩)
                (fun s0 d0 => by rw [hFC.1, hBornMap', hBorn]; exact hR.b1_inv s0 d0)
                (fun r0 d0 hc => by rw [hFC.2, hBornMap', hBorn]; exact hR.b2_inv r0 d0 hc)
        · simp only [↓reduceIte]
          have hNeTk : sSt.targetKey? ≠ some (.inr (drKey.rootKey, p.dhRatchet)) := fun hTk =>
            hR.not_frozen ⟨hR.born_lt, hR.born_bij, by rw [← hR.tk_eq, hTk]; exact hInNonB2⟩
          rw [evalRootKdfOrRo_erase_ne P sSt.targetKey? drKey.rootKey p.dhRatchet hNeTk gSt.mst, bind_map_left]
          simp only [bind_assoc]
          refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun ⟨⟨rk1, ck1_0⟩, rrc'⟩ hx => ?_
          dsimp only [Prod.map, id]; simp only [pure_bind, Bool.or_false]
          exact hFinishPlain none roCache' rrc' gSt.mst.idealRootCache gSt.nonB2RootKeys
            (by intro ⟨_, _, hM⟩; exact hR.not_frozen ⟨hR.born_lt, hR.born_bij, hM⟩) hR.b1_inv
            (fun r0 d0 hc => by
              have hNeRk : drKey.rootKey ≠ r0 := fun h => by rw [h, hc] at hInNonB2; cases hInNonB2
              rw [evalRootKdfOrRo_true_find?_ne P gSt.mst.hyb.base.rootRoCache drKey.rootKey p.dhRatchet r0 d0
                (fun h => hNeRk (congrArg Prod.fst h)) ((rk1, ck1_0), rrc') hx]
              exact hR.b2_inv r0 d0 hc)
  unfold authM5GlobalMkStep authM5SlotHaltStep
  simp only [hR.not_halted, Bool.false_eq_true, ↓reduceIte]
  have hOtherStep :
      (¬ isAuthSendQuery (.inr gq) ∧ ¬ isAuthRecvQuery (.inr gq) ∧ ∀ rk dh, gq ≠ AuthQuery.roRootQuery rk dh) →
      𝒟[(authM5Step .g4_fn false S P gq gSt.mst >>= fun x => pure (x.1, { gSt with mst := x.2 })) >>= f1] =
      𝒟[(authM5Step .g4_fn false S P gq sSt.mst >>= fun x => pure (x.1, { sSt with mst := x.2, halted := false })) >>= f2] := by
    intro hOth
    rw [hR.mst_eq, authM5Step_other_erase P sSt.targetKey? _ gSt.mst hOth, bind_map_left, bind_assoc, bind_assoc]
    refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun x hx => ?_
    simp only [pure_bind]; dsimp only [Prod.map, id]
    obtain ⟨hIrc, hRrc⟩ := authM5Step_other_preserves_caches P _ gSt.mst hOth x hx
    exact hContR x.1 _ _ { hR with
      mst_eq := rfl, not_halted := rfl,
      not_frozen := by intro ⟨_, _, hM⟩; exact hR.not_frozen ⟨hR.born_lt, hR.born_bij, hM⟩,
      b1_inv := fun s0 d0 => by rw [hIrc]; exact hR.b1_inv s0 d0,
      b2_inv := fun r0 d0 hc => by rw [hRrc]; exact hR.b2_inv r0 d0 hc }
  cases gq with
  | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
    dsimp only; split; · simp only [pure_bind]; exact hContR _ _ _ hR
    exact hSendHelper _ u bundle m0 m1
  | recvOPK k j o msg =>
    dsimp only; have hP' := prepareAuthM5RecvOPKPure_erase P sSt.targetKey? k j o msg gSt.mst
    rw [← hR.mst_eq] at hP'; rw [hP']
    cases hP : prepareAuthM5RecvOPKPure false P k j o msg gSt.mst with
    | none => simp only [Option.map_none, pure_bind]; exact hContR _ _ _ hR
    | some p => exact hRecvHelper p (slotBase_prepareAuthM5RecvOPKPure_hstDec_base P k j o msg gSt.mst p hP)
  | recvNoOPK k j l msg =>
    dsimp only; have hP' := prepareAuthM5RecvNoOPKPure_erase P sSt.targetKey? k j l msg gSt.mst
    rw [← hR.mst_eq] at hP'; rw [hP']
    cases hP : prepareAuthM5RecvNoOPKPure false P k j l msg gSt.mst with
    | none => simp only [Option.map_none, pure_bind]; exact hContR _ _ _ hR
    | some p => exact hRecvHelper p (slotBase_prepareAuthM5RecvNoOPKPure_hstDec_base P k j l msg gSt.mst p hP)
  | roRootQuery rk dh =>
    dsimp only
    cases hKill : isTargetB2RootKey sSt.targetKey? rk
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hNeTk : sSt.targetKey? ≠ some (.inr (rk, dh)) := fun h => by rw [h] at hKill; simp [isTargetB2RootKey] at hKill
      rw [hR.mst_eq]
      have hStepE : authM5Step .g4_fn false S P (.roRootQuery rk dh) (eraseTargetCkM5 sSt.targetKey? gSt.mst) =
          Prod.map id (eraseTargetCkM5 sSt.targetKey?) <$> authM5Step .g4_fn false S P (.roRootQuery rk dh) gSt.mst := by
        unfold authM5Step pqxdhAuthImpl1KeyG; dsimp only
        rw [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_bind, StateT.run_get, pure_bind]
        simp only [Bool.false_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind, map_bind]
        rw [evalRootKdfOrRo_erase_ne P sSt.targetKey? rk dh hNeTk gSt.mst, bind_map_left]
        refine bind_congr fun ⟨⟨_, _⟩, _⟩ => ?_
        dsimp only [Prod.map, id]; simp only [map_pure, Prod.map_apply, id_eq]
        congr 1; cases sSt.targetKey? with | none => rfl | some bk0 => cases bk0 <;> rfl
      rw [hStepE, bind_map_left, bind_assoc, bind_assoc]
      refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun x hx => ?_
      simp only [pure_bind]; dsimp only [Prod.map, id]
      unfold authM5Step pqxdhAuthImpl1KeyG at hx; dsimp only at hx
      rw [StateT.run_bind, StateT.run_get, pure_bind] at hx
      simp only [Bool.false_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure,
        bind_assoc, pure_bind, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
      rcases hx with ⟨rkp, hrkp, rfl⟩
      obtain ⟨hNotFrz', hRrcInv⟩ := hNonKillRrc rk dh hKill rkp hrkp
      exact hContR _ _ _ { hR with
        mst_eq := rfl, nonB2_eq := by dsimp only; rw [hR.nonB2_eq], not_halted := rfl,
        not_frozen := hNotFrz' _, b2_inv := hRrcInv }
    · simp only [↓reduceIte, pure_bind, bind_assoc]
      rcases (slotBase_isTargetB2RootKey_eq_true_iff _ _).mp hKill with ⟨dh0, hTk0⟩
      have hTkG : (gSt.bornKeys.find? (fun p => p.2 == cSlot)).map Prod.fst = some (.inr (rk, dh0)) := by rw [← hR.tk_eq, hTk0]
      rw [OracleComp.evalDist_bind_congr_of_support _ _ _ (fun x _ =>
        hContF x.1 .noneResp { gSt with mst := x.2, nonB2RootKeys := rk :: gSt.nonB2RootKeys }
          { sSt with halted := true } ⟨hR.born_lt, hR.born_bij, by dsimp only; rw [hTkG]; simp⟩ rfl hR.forged_eq.symm),
        OracleComp.evalDist_bind_const]
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
  | roQuery _ | revealDhSecrets =>
    dsimp only; exact hOtherStep ⟨by simp [isAuthSendQuery], by simp [isAuthRecvQuery], by intro _ _ h; cases h⟩

/-- Exact equivalence between `runAuthM5MkBirth` at index `j_mk` and the `j_mk`-projection of
    `runAuthM5GlobalMk`. -/
theorem evalDist_mkBirth_eq_globalMk (S : Setup) (P : Primitives) (A : AuthAdversary S)
    (j_mk : Nat) :
    𝒟[runAuthM5MkBirth S P A j_mk] =
      𝒟[runAuthM5GlobalMk S P A >>= fun gSt => pure (gSt.forgedMkIndices.contains j_mk)] := by
  unfold runAuthM5MkBirth runAuthM5GlobalMk
  simp only [bind_assoc, pure_bind]
  refine OracleComp.evalDist_bind_congr_of_support ($ᵗ Bool) _ _ (fun secb _ => ?_)
  let proj : AuthM5GlobalMkState S → AuthM5MkBirthState S := fun gSt =>
    let tk? := (gSt.bornMkKeys.find? (fun p => p.2 == j_mk)).map Prod.fst
    { mst := gSt.mst, nonB2RootKeys := gSt.nonB2RootKeys,
      bornMkKeys := gSt.bornMkKeys.map Prod.fst,
      targetMkKey? := tk?,
      targetMk? := tk?.bind (fun k => (gSt.globalMkCache.find? (fun e => e.1 == k)).map Prod.snd),
      forgedMk := gSt.forgedMkIndices.contains j_mk }
  let Inv : AuthM5GlobalMkState S → Prop := fun gSt =>
    (∀ p ∈ gSt.bornMkKeys, p.2 < gSt.bornMkKeys.length) ∧
    (∀ k1 i1 k2 i2, (k1, i1) ∈ gSt.bornMkKeys → (k2, i2) ∈ gSt.bornMkKeys → (k1 = k2 ↔ i1 = i2)) ∧
    (∀ mkKey, (gSt.globalMkCache.find? (fun e => e.1 == mkKey)).isSome =
      (gSt.bornMkKeys.map Prod.fst).contains mkKey)
  refine evalDist_proj_inv_obs_m5 (proj := proj) (Inv := Inv)
    (impl1 := fun q => StateT.mk (authM5GlobalMkStep S P q))
    (impl2 := fun q => StateT.mk (authM5MkBirthStep S P j_mk q))
    ?_ A.run (AuthM5GlobalMkState.empty S secb)
    ⟨by simp [AuthM5GlobalMkState.empty], by simp [AuthM5GlobalMkState.empty], by simp [AuthM5GlobalMkState.empty]⟩
    (fun x => pure (x.2.forgedMkIndices.contains j_mk)) (fun x => pure x.2.forgedMk) (fun _ _ => rfl)
  intro gq gSt ⟨hLt, hBij, hCacheIff⟩
  have hMkBranch : ∀ (mkKey : MkKey S) (slotIdx : Nat) (born' : List (BKey S × Nat))
      (res : AuthM5RecvScheduleRes S) (p : PreparedAuthM5Recv S)
      (f : AuthResponse × AuthM5MkBirthState S → ProbComp Bool),
      let (mkIdx, bornMk') := recordMkKey gSt.bornMkKeys mkKey
      let tk? := (gSt.bornMkKeys.find? (fun q => q.2 == j_mk)).map Prod.fst
      let tmk? := tk?.bind (fun k => (gSt.globalMkCache.find? (fun e => e.1 == k)).map Prod.snd)
      𝒟[(if (gSt.bornMkKeys.map Prod.fst).contains mkKey then
            if tk? == some mkKey then
              let fMk := match tmk? with | some mk => (P.aeadDec mk p.ad p.msg.aeadCt).isSome | none => false
              pure (res, gSt.nonB2RootKeys, gSt.bornMkKeys.map Prod.fst, tk?, tmk?, fMk)
            else pure (res, gSt.nonB2RootKeys, gSt.bornMkKeys.map Prod.fst, tk?, tmk?, false)
          else
            let bornMkL' := mkKey :: gSt.bornMkKeys.map Prod.fst
            if gSt.bornMkKeys.length == j_mk then
              sampleMessageKeys80 >>= fun mk =>
              pure (res, gSt.nonB2RootKeys, bornMkL', some mkKey, some mk, (P.aeadDec mk p.ad p.msg.aeadCt).isSome)
            else pure (res, gSt.nonB2RootKeys, bornMkL', tk?, tmk?, false)) >>= fun r =>
          let (resp, mst') := p.tag.finishPure false P r.1
          f (resp, {
            mst := mst', nonB2RootKeys := r.2.1, bornMkKeys := r.2.2.1,
            targetMkKey? := r.2.2.2.1, targetMk? := r.2.2.2.2.1,
            forgedMk := gSt.forgedMkIndices.contains j_mk || r.2.2.2.2.2 })] =
      𝒟[(evalGlobalMkCache gSt.globalMkCache mkKey >>= fun (mk, mkc') =>
          let fB := (P.aeadDec mk p.ad p.msg.aeadCt).isSome
          let (resp, mst') := p.tag.finishPure false P res
          f (resp, proj {
            mst := mst', nonB2RootKeys := gSt.nonB2RootKeys, bornKeys := born',
            bornMkKeys := bornMk', globalMkCache := mkc',
            forgedSlots := if fB then slotIdx :: gSt.forgedSlots else gSt.forgedSlots,
            forgedMkIndices := if fB then mkIdx :: gSt.forgedMkIndices else gSt.forgedMkIndices }))] := by
    intro mkKey slotIdx born' res p f; dsimp only
    obtain ⟨_, _, _, _, hMap', hTk', hIdx', _, _⟩ := recordMkKey_spec gSt.bornMkKeys mkKey hLt hBij
    have hForgEq : ∀ (b : Bool), (recordMkKey gSt.bornMkKeys mkKey).1 = j_mk →
        (gSt.forgedMkIndices.contains j_mk || b) =
        (if b then (recordMkKey gSt.bornMkKeys mkKey).1 :: gSt.forgedMkIndices else gSt.forgedMkIndices).contains j_mk :=
      fun b h => by rw [h]; cases b <;> simp
    have hForgNe : ∀ (b : Bool), (recordMkKey gSt.bornMkKeys mkKey).1 ≠ j_mk →
        (if b then (recordMkKey gSt.bornMkKeys mkKey).1 :: gSt.forgedMkIndices else gSt.forgedMkIndices).contains j_mk =
        gSt.forgedMkIndices.contains j_mk :=
      fun b h => by
        cases b
        · rfl
        · exact Bool.eq_iff_iff.mpr (by simp [Ne.symm h])
    cases hCont : (gSt.bornMkKeys.map Prod.fst).contains mkKey
    · have hNoneC : gSt.globalMkCache.find? (fun e => e.1 == mkKey) = none := by
        have h := hCacheIff mkKey; rw [hCont] at h; exact Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp h)
      have hMapN : (recordMkKey gSt.bornMkKeys mkKey).2.map Prod.fst = mkKey :: gSt.bornMkKeys.map Prod.fst := by rw [hMap', hCont]; rfl
      simp only [Bool.false_eq_true, ↓reduceIte, evalGlobalMkCache, hNoneC, bind_assoc, pure_bind]
      by_cases hLen : gSt.bornMkKeys.length = j_mk
      · have hLenB : (gSt.bornMkKeys.length == j_mk) = true := beq_iff_eq.mpr hLen
        have hTkN : ((recordMkKey gSt.bornMkKeys mkKey).2.find? (fun q => q.2 == j_mk)).map Prod.fst = some mkKey := by
          rw [hTk' j_mk, hCont, hLenB]; simp
        have hIdxEq : (recordMkKey gSt.bornMkKeys mkKey).1 = j_mk := by
          have h1 := hIdx' j_mk; rw [hTkN] at h1; exact beq_iff_eq.mp (by simpa using h1)
        simp only [hLenB, ↓reduceIte, bind_assoc, pure_bind]
        refine OracleComp.evalDist_bind_congr_of_support sampleMessageKeys80 _ _ fun mk _ => ?_
        congr 2; dsimp only [proj]
        simp only [hTkN, hMapN, hForgEq _ hIdxEq, Option.bind_some, List.find?_cons, beq_self_eq_true, Option.map_some]
      · have hLenB : (gSt.bornMkKeys.length == j_mk) = false := beq_false_of_ne hLen
        have hTkN : ((recordMkKey gSt.bornMkKeys mkKey).2.find? (fun q => q.2 == j_mk)).map Prod.fst =
            (gSt.bornMkKeys.find? (fun q => q.2 == j_mk)).map Prod.fst := by rw [hTk' j_mk, hCont, hLenB]; simp
        have hIdxNe : (recordMkKey gSt.bornMkKeys mkKey).1 ≠ j_mk := fun hEq => by
          have h1 := hIdx' j_mk; rw [beq_iff_eq.mpr hEq, hTkN] at h1
          cases hG : gSt.bornMkKeys.find? (fun q => q.2 == j_mk) with
          | none => rw [hG] at h1; simp at h1
          | some q0 =>
            rw [hG] at h1
            have hIn : (gSt.bornMkKeys.map Prod.fst).contains mkKey = true :=
              List.contains_iff_mem.mpr (List.mem_map.mpr ⟨q0, List.mem_of_find?_eq_some hG, Option.some.inj
                  (beq_iff_eq.mp h1.symm)⟩)
            rw [hCont] at hIn; cases hIn
        simp only [hLenB, Bool.false_eq_true, ↓reduceIte, pure_bind]
        refine ((OracleComp.evalDist_bind_congr_of_support sampleMessageKeys80 _ _ fun mk _ => ?_).trans
          (OracleComp.evalDist_bind_const sampleMessageKeys80 _)).symm
        congr 2; dsimp only [proj]
        have hTmkEq : ((gSt.bornMkKeys.find? (fun q => q.2 == j_mk)).map Prod.fst).bind
              (fun k => (((mkKey, mk) :: gSt.globalMkCache).find? (fun e => e.1 == k)).map Prod.snd) =
            ((gSt.bornMkKeys.find? (fun q => q.2 == j_mk)).map Prod.fst).bind
              (fun k => (gSt.globalMkCache.find? (fun e => e.1 == k)).map Prod.snd) := by
          cases hG : gSt.bornMkKeys.find? (fun q => q.2 == j_mk) with
          | none => rfl
          | some q0 =>
            have hNeK : mkKey ≠ q0.1 := fun h => by
              have hIn : (gSt.bornMkKeys.map Prod.fst).contains mkKey = true :=
                List.contains_iff_mem.mpr (List.mem_map.mpr ⟨q0, List.mem_of_find?_eq_some hG, h.symm⟩)
              rw [hCont] at hIn; cases hIn
            simp [beq_false_of_ne hNeK]
        simp only [hTkN, hMapN, hForgNe _ hIdxNe, hTmkEq, Bool.or_false]
    · have hIsSome := hCacheIff mkKey; rw [hCont] at hIsSome
      obtain ⟨⟨k0, mk0⟩, hFindC⟩ := Option.isSome_iff_exists.mp hIsSome
      have hTkN : ((recordMkKey gSt.bornMkKeys mkKey).2.find? (fun q => q.2 == j_mk)).map Prod.fst =
          (gSt.bornMkKeys.find? (fun q => q.2 == j_mk)).map Prod.fst := by rw [hTk' j_mk, hCont]; rfl
      have hMapN : (recordMkKey gSt.bornMkKeys mkKey).2.map Prod.fst = gSt.bornMkKeys.map Prod.fst := by rw [hMap', hCont]; rfl
      simp only [↓reduceIte, evalGlobalMkCache, hFindC, pure_bind]
      by_cases hIsTk : (gSt.bornMkKeys.find? (fun q => q.2 == j_mk)).map Prod.fst = some mkKey
      · have hIdxEq : (recordMkKey gSt.bornMkKeys mkKey).1 = j_mk := by
          have h1 := hIdx' j_mk; rw [hTkN, hIsTk] at h1; exact beq_iff_eq.mp (by simpa using h1)
        simp only [hIsTk, beq_self_eq_true, ↓reduceIte, Option.bind_some, hFindC, Option.map_some, pure_bind]
        congr 2; dsimp only [proj]
        simp only [hTkN, hMapN, hIsTk, hFindC, Option.bind_some, Option.map_some, hForgEq _ hIdxEq]
      · have hIdxNe : (recordMkKey gSt.bornMkKeys mkKey).1 ≠ j_mk := fun hEq => by
          have h1 := hIdx' j_mk; rw [beq_iff_eq.mpr hEq, hTkN] at h1; exact hIsTk (beq_iff_eq.mp h1.symm)
        simp only [beq_false_of_ne hIsTk, Bool.false_eq_true, ↓reduceIte, pure_bind, Bool.or_false]
        congr 2; dsimp only [proj]
        simp only [hTkN, hMapN, hForgNe _ hIdxNe]
  have hMkBranchSupp : ∀ (mkKey : MkKey S),
      let bornMk' := (recordMkKey gSt.bornMkKeys mkKey).2
      ∀ mkp ∈ support (evalGlobalMkCache gSt.globalMkCache mkKey),
        (∀ q ∈ bornMk', q.2 < bornMk'.length) ∧
        (∀ k1 i1 k2 i2, (k1, i1) ∈ bornMk' → (k2, i2) ∈ bornMk' → (k1 = k2 ↔ i1 = i2)) ∧
        (∀ k0, (mkp.2.find? (fun e => e.1 == k0)).isSome = (bornMk'.map Prod.fst).contains k0) := by
    intro mkKey bornMk' mkp hmkp
    obtain ⟨_, _, hLt', hBij', hMap', _, _, _, _⟩ := recordMkKey_spec gSt.bornMkKeys mkKey hLt hBij
    refine ⟨hLt', hBij', fun k0 => ?_⟩; unfold evalGlobalMkCache at hmkp
    cases hF : gSt.globalMkCache.find? (fun e => e.1 == mkKey) with
    | some _ =>
      rw [hF] at hmkp; simp only [support_pure, Set.mem_singleton_iff] at hmkp; subst hmkp
      rw [hMap', show (gSt.bornMkKeys.map Prod.fst).contains mkKey = true from by rw [← hCacheIff mkKey, hF]; rfl]
      exact hCacheIff k0
    | none =>
      rw [hF] at hmkp; simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hmkp
      rcases hmkp with ⟨_, _, rfl⟩
      rw [hMap', show (gSt.bornMkKeys.map Prod.fst).contains mkKey = false from by rw [← hCacheIff mkKey, hF]; rfl]; dsimp only
      by_cases hEq : mkKey = k0
      · subst hEq; simp
      · simp only [List.find?_cons, beq_false_of_ne hEq, Bool.false_eq_true, ↓reduceIte, List.contains_cons,
          beq_false_of_ne (Ne.symm hEq), Bool.false_or, hCacheIff k0]
  have hRecvStep : ∀ (p : PreparedAuthM5Recv S),
      (∀ (f : AuthResponse × AuthM5MkBirthState S → ProbComp Bool),
        𝒟[(evalAuthM5MkBirthRecvSchedule P j_mk (proj gSt) p >>= fun r =>
            let (resp, mst') := p.tag.finishPure false P r.1
            pure (resp, ({
              mst := mst', nonB2RootKeys := r.2.1, bornMkKeys := r.2.2.1,
              targetMkKey? := r.2.2.2.1, targetMk? := r.2.2.2.2.1,
              forgedMk := (proj gSt).forgedMk || r.2.2.2.2.2 } : AuthM5MkBirthState S))) >>= f] =
        𝒟[(evalAuthM5GlobalMkRecvSchedule P gSt p >>= fun r =>
            let (resp, mst') := p.tag.finishPure false P r.1
            pure (resp, ({
              mst := mst', nonB2RootKeys := r.2.1, bornKeys := r.2.2.1,
              bornMkKeys := r.2.2.2.1, globalMkCache := r.2.2.2.2.1,
              forgedSlots := r.2.2.2.2.2.1, forgedMkIndices := r.2.2.2.2.2.2 } : AuthM5GlobalMkState S))) >>= fun x =>
          f (x.1, proj x.2)]) ∧
      (∀ r ∈ support (evalAuthM5GlobalMkRecvSchedule P gSt p),
        Inv { mst := (p.tag.finishPure false P r.1).2, nonB2RootKeys := r.2.1,
              bornKeys := r.2.2.1, bornMkKeys := r.2.2.2.1, globalMkCache := r.2.2.2.2.1,
              forgedSlots := r.2.2.2.2.2.1, forgedMkIndices := r.2.2.2.2.2.2 }) := by
    intro p; constructor
    · intro f; unfold evalAuthM5MkBirthRecvSchedule evalAuthM5GlobalMkRecvSchedule; dsimp only [proj]
      cases p.matchedSess? with
      | some s =>
        dsimp only; cases p.sameEph
        · simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc, List.length_map]
          refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun _ _ => ?_
          cases P.spqrInitRecv s.drKey.pqrKey p.msg.pqRatchetMsg with
          | none => simp
          | some sp => rcases sp with ⟨_, spqrSalt?⟩; dsimp only; simp only [bind_assoc, pure_bind]
                       exact hMkBranch (.inl (s.sid, p.dhRatchet), effectiveHkdfSaltBytes spqrSalt?)
                         (recordBKey gSt.bornKeys (.inl (s.sid, p.dhRatchet))).1
                         (recordBKey gSt.bornKeys (.inl (s.sid, p.dhRatchet))).2 _ p f
        · simp only [↓reduceIte]
          cases P.spqrInitRecv s.drKey.pqrKey p.msg.pqRatchetMsg with
          | none => simp | some sp => rcases sp with ⟨_, _⟩; dsimp only; split_ifs <;> simp
      | none =>
        dsimp only; simp only [bind_assoc]
        refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun dkp _ =>
          OracleComp.evalDist_bind_congr_of_support _ _ _ fun _ _ => ?_
        cases p.isUncorruptedHonestSender
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases P.spqrInitRecv dkp.1.pqrKey p.msg.pqRatchetMsg with
          | none => simp | some sp => rcases sp with ⟨_, _⟩; dsimp only; cases P.aeadDec _ _ _ <;> simp
        · simp only [↓reduceIte]; cases gSt.nonB2RootKeys.contains dkp.1.rootKey
          · simp only [Bool.false_eq_true, ↓reduceIte, List.length_map]
            cases P.spqrInitRecv dkp.1.pqrKey p.msg.pqRatchetMsg with
            | none => simp
            | some sp => rcases sp with ⟨_, spqrSalt?⟩; dsimp only; simp only [bind_assoc, pure_bind]
                         exact hMkBranch (.inr (dkp.1.rootKey, p.dhRatchet), effectiveHkdfSaltBytes spqrSalt?)
                           (recordBKey gSt.bornKeys (.inr (dkp.1.rootKey, p.dhRatchet))).1
                           (recordBKey gSt.bornKeys (.inr (dkp.1.rootKey, p.dhRatchet))).2 _ p f
          · simp
    · intro r hr; unfold evalAuthM5GlobalMkRecvSchedule at hr; dsimp only at hr
      cases hM : p.matchedSess? with
      | some s =>
        rw [hM] at hr; dsimp only at hr; cases hSE : p.sameEph
        · rw [hSE] at hr; simp only [Bool.false_eq_true, ↓reduceIte, MonadAttach.mem_support_bind] at hr; rcases hr with ⟨_, _, hr⟩
          cases hSp : P.spqrInitRecv s.drKey.pqrKey p.msg.pqRatchetMsg with
          | none => rw [hSp] at hr; simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨hLt, hBij, hCacheIff⟩
          | some sp => rcases sp with ⟨_, spqrSalt?⟩; rw [hSp] at hr; dsimp only at hr
                       simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hr
                       rcases hr with ⟨mkp, hmkp, rfl⟩; exact hMkBranchSupp (.inl (s.sid, p.dhRatchet), effectiveHkdfSaltBytes spqrSalt?) mkp hmkp
        · rw [hSE] at hr; simp only [↓reduceIte] at hr
          cases hSp : P.spqrInitRecv s.drKey.pqrKey p.msg.pqRatchetMsg with
          | none => rw [hSp] at hr; simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨hLt, hBij, hCacheIff⟩
          | some sp => rcases sp with ⟨_, _⟩; rw [hSp] at hr; dsimp only at hr
                       split at hr <;> (simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨hLt, hBij, hCacheIff⟩)
      | none =>
        rw [hM] at hr; dsimp only at hr; simp only [MonadAttach.mem_support_bind] at hr
        rcases hr with ⟨⟨drKey, _⟩, _, _, _, hr⟩; dsimp only at hr; cases hU : p.isUncorruptedHonestSender
        · rw [hU] at hr; simp only [Bool.false_eq_true, ↓reduceIte] at hr
          cases hSp : P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
          | none => rw [hSp] at hr; simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨hLt, hBij, hCacheIff⟩
          | some sp => rcases sp with ⟨_, _⟩; rw [hSp] at hr; dsimp only at hr
                       cases hD : P.aeadDec _ _ _ <;> (rw [hD] at hr; simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨hLt, hBij, hCacheIff⟩)
        · rw [hU] at hr; simp only [↓reduceIte] at hr; cases hC : gSt.nonB2RootKeys.contains drKey.rootKey
          · rw [hC] at hr; simp only [Bool.false_eq_true, ↓reduceIte] at hr
            cases hSp : P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
            | none => rw [hSp] at hr; simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨hLt, hBij, hCacheIff⟩
            | some sp => rcases sp with ⟨_, spqrSalt?⟩; rw [hSp] at hr; dsimp only at hr
                         simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hr
                         rcases hr with ⟨mkp, hmkp, rfl⟩; exact hMkBranchSupp (.inr (drKey.rootKey, p.dhRatchet), effectiveHkdfSaltBytes spqrSalt?) mkp hmkp
          · rw [hC] at hr; simp only [↓reduceIte, support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨hLt, hBij, hCacheIff⟩
  simp only [StateT.run_mk]
  cases gq with
  | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
    refine ⟨fun f => ?_, fun x hx => ?_⟩
    · unfold authM5MkBirthStep authM5GlobalMkStep; dsimp only [proj]
      split; · simp
      simp only [bind_assoc]; refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun p? _ => ?_
      cases p? with | none => simp | some _ => simp only [bind_assoc]; exact OracleComp.evalDist_bind_congr_of_support _ _ _ fun _ _ => by simp
    · unfold authM5GlobalMkStep at hx; dsimp only at hx
      split at hx; · simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨hLt, hBij, hCacheIff⟩
      rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨p?, _, hx⟩
      cases p? with
      | none => simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨hLt, hBij, hCacheIff⟩
      | some _ => simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx; rcases hx with ⟨_, _, rfl⟩; exact ⟨hLt, hBij, hCacheIff⟩
  | recvOPK k j o msg =>
    refine ⟨fun f => ?_, fun x hx => ?_⟩
    · unfold authM5MkBirthStep authM5GlobalMkStep; dsimp only [proj]
      cases prepareAuthM5RecvOPKPure false P k j o msg gSt.mst with | none => simp | some p => exact (hRecvStep p).1 f
    · unfold authM5GlobalMkStep at hx; dsimp only at hx
      cases hp : prepareAuthM5RecvOPKPure false P k j o msg gSt.mst with
      | none => rw [hp] at hx; simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨hLt, hBij, hCacheIff⟩
      | some p => rw [hp] at hx; simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx; rcases hx with ⟨r, hr, rfl⟩; exact (hRecvStep p).2 r hr
  | recvNoOPK k j l msg =>
    refine ⟨fun f => ?_, fun x hx => ?_⟩
    · unfold authM5MkBirthStep authM5GlobalMkStep; dsimp only [proj]
      cases prepareAuthM5RecvNoOPKPure false P k j l msg gSt.mst with | none => simp | some p => exact (hRecvStep p).1 f
    · unfold authM5GlobalMkStep at hx; dsimp only at hx
      cases hp : prepareAuthM5RecvNoOPKPure false P k j l msg gSt.mst with
      | none => rw [hp] at hx; simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨hLt, hBij, hCacheIff⟩
      | some p => rw [hp] at hx; simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx; rcases hx with ⟨r, hr, rfl⟩; exact (hRecvStep p).2 r hr
  | roRootQuery _ _ | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
  | roQuery _ | revealDhSecrets =>
    refine ⟨fun f => by unfold authM5MkBirthStep authM5GlobalMkStep; dsimp only [proj]; simp only [bind_assoc]; exact OracleComp.evalDist_bind_congr_of_support _ _ _ fun _ _ => by simp,
      fun x hx => by unfold authM5GlobalMkStep at hx; dsimp only at hx; simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx; rcases hx with ⟨_, _, rfl⟩; exact ⟨hLt, hBij, hCacheIff⟩⟩

/-- Pointwise surjection invariant on `support (runAuthM5GlobalMk S P A.1)`: every forged slot index
    in `forgedSlots` comes from a forged MK birth index `< S.N_recv_tot` via `mkKey ↦ bk`. -/
private theorem support_runAuthM5GlobalMk_card_le {S : Setup} (P : Primitives) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    ∀ gSt ∈ support (runAuthM5GlobalMk S P A.1),
      ∑ cSlot ∈ Finset.range S.N_recv_tot, 𝒟[(pure (gSt.forgedSlots.contains cSlot) : ProbComp Bool)] {true} ≤
      ∑ j_mk ∈ Finset.range S.N_recv_tot, 𝒟[(pure (gSt.forgedMkIndices.contains j_mk) : ProbComp Bool)] {true} := by
  let Inv : Nat → AuthM5GlobalMkState S → Prop := fun k gSt =>
    gSt.bornKeys.length + k ≤ S.N_recv_tot ∧ gSt.bornMkKeys.length + k ≤ S.N_recv_tot ∧
    (∀ p ∈ gSt.bornKeys, p.2 < gSt.bornKeys.length) ∧
    (∀ bk1 i1 bk2 i2, (bk1, i1) ∈ gSt.bornKeys → (bk2, i2) ∈ gSt.bornKeys → (bk1 = bk2 ↔ i1 = i2)) ∧
    (∀ p ∈ gSt.bornMkKeys, p.2 < gSt.bornMkKeys.length) ∧
    (∀ k1 i1 k2 i2, (k1, i1) ∈ gSt.bornMkKeys → (k2, i2) ∈ gSt.bornMkKeys → (k1 = k2 ↔ i1 = i2)) ∧
    (∀ c ∈ gSt.forgedSlots, ∃ bk salt j, (bk, c) ∈ gSt.bornKeys ∧ ((bk, salt), j) ∈ gSt.bornMkKeys ∧
      j ∈ gSt.forgedMkIndices)
  have hMain : ∀ {α : Type} (oa : OracleComp (unifSpec + authSpec S) α) (k : Nat),
      OracleComp.IsQueryBoundP oa isAuthRecvQuery k →
      ∀ (gSt : AuthM5GlobalMkState S), Inv k gSt →
        ∀ x ∈ support ((simulateQ
            ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5GlobalMkState S) ProbComp) +
             (fun q => StateT.mk (authM5GlobalMkStep S P q))) oa).run gSt),
          Inv 0 x.2 := by
    intro α oa; induction oa using OracleComp.inductionOn with
    | pure a =>
      intro k _ gSt ⟨h1, h2, h3, h4, h5, h6, h7⟩ x hx
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx; subst hx
      exact ⟨by dsimp only; omega, by dsimp only; omega, h3, h4, h5, h6, h7⟩
    | query_bind q mx ih =>
      intro k hk gSt hI x hx; rw [OracleComp.isQueryBoundP_query_bind_iff] at hk; rcases hk with ⟨hFirst, hCont⟩
      rcases q with uq | gq
      · rw [simulateQ_run_query_inl_m5 (impl := (fun q => StateT.mk (authM5GlobalMkStep S P q) : QueryImpl
            (authSpec S) (StateT (AuthM5GlobalMkState S) ProbComp))),
          MonadAttach.mem_support_bind] at hx
        rcases hx with ⟨u, _, hx⟩; have hContU := hCont u; simp only [isAuthRecvQuery, ↓reduceIte] at hContU
        exact ih u k hContU gSt hI x hx
      · rw [simulateQ_run_query_inr_m5 (impl := (fun q => StateT.mk (authM5GlobalMkStep S P q) : QueryImpl
            (authSpec S) (StateT (AuthM5GlobalMkState S) ProbComp))),
          MonadAttach.mem_support_bind] at hx
        rcases hx with ⟨y, hy, hx⟩; simp only [StateT.run_mk] at hy
        rcases hI with ⟨hLen1, hLen2, hLt1, hBij1, hLt2, hBij2, hPair⟩
        have hStepI : Inv (if isAuthRecvQuery (.inr gq) then k - 1 else k) y.2 := by
          have hRecvCase : ∀ p : PreparedAuthM5Recv S, 0 < k →
              ∀ r ∈ support (evalAuthM5GlobalMkRecvSchedule P gSt p),
                Inv (k - 1) {
                  mst := (p.tag.finishPure false P r.1).2, nonB2RootKeys := r.2.1,
                  bornKeys := r.2.2.1, bornMkKeys := r.2.2.2.1, globalMkCache := r.2.2.2.2.1,
                  forgedSlots := r.2.2.2.2.2.1, forgedMkIndices := r.2.2.2.2.2.2 } := by
            intro p hkPos r hr
            have hKeep : Inv (k - 1) { gSt with mst := (p.tag.finishPure false P r.1).2, nonB2RootKeys := r.2.1 } :=
              ⟨by dsimp only; omega, by dsimp only; omega, hLt1, hBij1, hLt2, hBij2, hPair⟩
            have hRecordBoth : ∀ (bk : BKey S) (spqrSalt? : Option Bytes) (fB : Bool),
                let (slotIdx, born') := recordBKey gSt.bornKeys bk
                let mkKey : MkKey S := (bk, effectiveHkdfSaltBytes spqrSalt?)
                let (mkIdx, bornMk') := recordMkKey gSt.bornMkKeys mkKey
                Inv (k - 1) {
                  mst := (p.tag.finishPure false P r.1).2, nonB2RootKeys := r.2.1,
                  bornKeys := born', bornMkKeys := bornMk', globalMkCache := r.2.2.2.2.1,
                  forgedSlots := if fB then slotIdx :: gSt.forgedSlots else gSt.forgedSlots,
                  forgedMkIndices := if fB then mkIdx :: gSt.forgedMkIndices else gSt.forgedMkIndices } := by
              intro bk spqrSalt? fB
              have hR1 := recordBKey_spec gSt.bornKeys bk hLt1 hBij1
              have hM1 := recordBKey_mem gSt.bornKeys bk
              have hR2 := recordMkKey_spec gSt.bornMkKeys (bk, effectiveHkdfSaltBytes spqrSalt?) hLt2 hBij2
              dsimp only at hR1 hR2
              refine ⟨by change (recordBKey gSt.bornKeys bk).2.length + (k - 1) ≤ S.N_recv_tot; rcases hR1.2.1 with h | h <;> omega,
                by change (recordMkKey gSt.bornMkKeys (bk, effectiveHkdfSaltBytes spqrSalt?)).2.length + (k - 1) ≤ S.N_recv_tot; rcases hR2.2.1 with h | h <;> omega,
                hR1.2.2.1, hR1.2.2.2.1, hR2.2.2.1, hR2.2.2.2.1, ?_⟩
              intro c hc; dsimp only at hc ⊢; cases fB
              · simp only [Bool.false_eq_true, ↓reduceIte] at hc ⊢
                rcases hPair c hc with ⟨bk0, salt0, j0, hb1, hb2, hf⟩; exact ⟨bk0, salt0, j0, hM1.2 _ hb1, hR2.2.2.2.2.2.2.2.2 _ hb2, hf⟩
              · simp only [↓reduceIte] at hc ⊢
                rcases List.mem_cons.mp hc with rfl | hc'
                · exact ⟨bk, effectiveHkdfSaltBytes spqrSalt?, _, hM1.1, hR2.2.2.2.2.2.2.2.1, List.mem_cons_self ..⟩
                · rcases hPair c hc' with ⟨bk0, salt0, j0, hb1, hb2, hf⟩; exact ⟨bk0, salt0, j0, hM1.2 _ hb1, hR2.2.2.2.2.2.2.2.2 _ hb2, List.mem_cons_of_mem _ hf⟩
            have hRecordOnlyB : ∀ (bk : BKey S),
                Inv (k - 1) {
                  mst := (p.tag.finishPure false P r.1).2, nonB2RootKeys := r.2.1,
                  bornKeys := (recordBKey gSt.bornKeys bk).2, bornMkKeys := gSt.bornMkKeys, globalMkCache :=
                    gSt.globalMkCache,
                  forgedSlots := gSt.forgedSlots, forgedMkIndices := gSt.forgedMkIndices } := by
              intro bk
              have hR1 := recordBKey_spec gSt.bornKeys bk hLt1 hBij1
              have hM1 := recordBKey_mem gSt.bornKeys bk
              dsimp only at hR1
              refine ⟨by dsimp only; rcases hR1.2.1 with h | h <;> omega, by dsimp only; omega, hR1.2.2.1, hR1.2.2.2.1, hLt2, hBij2, ?_⟩
              intro c hc; rcases hPair c hc with ⟨bk0, salt0, j0, hb1, hb2, hf⟩; exact ⟨bk0, salt0, j0, hM1.2 _ hb1, hb2, hf⟩
            unfold evalAuthM5GlobalMkRecvSchedule at hr; dsimp only at hr
            cases hM : p.matchedSess? with
            | some s =>
              rw [hM] at hr; dsimp only at hr; cases hSE : p.sameEph
              · rw [hSE] at hr; simp only [Bool.false_eq_true, ↓reduceIte, MonadAttach.mem_support_bind] at hr; rcases hr with ⟨_, _, hr⟩
                cases hSp : P.spqrInitRecv s.drKey.pqrKey p.msg.pqRatchetMsg with
                | none => rw [hSp] at hr; simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hRecordOnlyB (.inl (s.sid, p.dhRatchet))
                | some sp => rcases sp with ⟨_, spqrSalt?⟩; rw [hSp] at hr; dsimp only at hr
                             simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hr
                             rcases hr with ⟨⟨mk, _⟩, _, rfl⟩; exact hRecordBoth (.inl (s.sid, p.dhRatchet)) spqrSalt? (P.aeadDec mk p.ad p.msg.aeadCt).isSome
              · rw [hSE] at hr; simp only [↓reduceIte] at hr
                cases hSp : P.spqrInitRecv s.drKey.pqrKey p.msg.pqRatchetMsg with
                | none => rw [hSp] at hr; simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hKeep
                | some sp => rcases sp with ⟨_, _⟩; rw [hSp] at hr; dsimp only at hr
                             split at hr <;> (simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hKeep)
            | none =>
              rw [hM] at hr; dsimp only at hr; simp only [MonadAttach.mem_support_bind] at hr
              rcases hr with ⟨⟨drKey, _⟩, _, _, _, hr⟩; dsimp only at hr; cases hU : p.isUncorruptedHonestSender
              · rw [hU] at hr; simp only [Bool.false_eq_true, ↓reduceIte] at hr
                cases hSp : P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
                | none => rw [hSp] at hr; simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hKeep
                | some sp => rcases sp with ⟨_, _⟩; rw [hSp] at hr; dsimp only at hr
                             cases hD : P.aeadDec _ _ _ <;> (rw [hD] at hr; simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hKeep)
              · rw [hU] at hr; simp only [↓reduceIte] at hr; cases hC : gSt.nonB2RootKeys.contains drKey.rootKey
                · rw [hC] at hr; simp only [Bool.false_eq_true, ↓reduceIte] at hr
                  cases hSp : P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
                  | none => rw [hSp] at hr; simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hRecordOnlyB (.inr (drKey.rootKey, p.dhRatchet))
                  | some sp => rcases sp with ⟨_, spqrSalt?⟩; rw [hSp] at hr; dsimp only at hr
                               simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hr
                               rcases hr with ⟨⟨mk, _⟩, _, rfl⟩; exact hRecordBoth (.inr (drKey.rootKey, p.dhRatchet)) spqrSalt? (P.aeadDec mk p.ad p.msg.aeadCt).isSome
                · rw [hC] at hr; simp only [↓reduceIte, support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hKeep
          cases gq with
          | recvOPK k' j' o' msg' =>
            have hkPos : 0 < k := hFirst.elim (fun h => False.elim (h trivial)) id
            simp only [isAuthRecvQuery, ↓reduceIte]; unfold authM5GlobalMkStep at hy; dsimp only at hy
            cases hP : prepareAuthM5RecvOPKPure false P k' j' o' msg' gSt.mst with
            | none => rw [hP] at hy; simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy; exact ⟨by dsimp only; omega, by dsimp only; omega, hLt1, hBij1, hLt2, hBij2, hPair⟩
            | some p => rw [hP] at hy; simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hy; rcases hy with ⟨r, hr, rfl⟩; exact hRecvCase p hkPos r hr
          | recvNoOPK k' j' l' msg' =>
            have hkPos : 0 < k := hFirst.elim (fun h => False.elim (h trivial)) id
            simp only [isAuthRecvQuery, ↓reduceIte]; unfold authM5GlobalMkStep at hy; dsimp only at hy
            cases hP : prepareAuthM5RecvNoOPKPure false P k' j' l' msg' gSt.mst with
            | none => rw [hP] at hy; simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy; exact ⟨by dsimp only; omega, by dsimp only; omega, hLt1, hBij1, hLt2, hBij2, hPair⟩
            | some p => rw [hP] at hy; simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hy; rcases hy with ⟨r, hr, rfl⟩; exact hRecvCase p hkPos r hr
          | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ =>
            simp only [isAuthRecvQuery, ↓reduceIte]; unfold authM5GlobalMkStep at hy; dsimp only at hy
            split at hy; · simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy; exact ⟨hLen1, hLen2, hLt1,
                hBij1, hLt2, hBij2, hPair⟩
            rw [MonadAttach.mem_support_bind] at hy; rcases hy with ⟨p?, _, hy⟩
            cases p? with
            | none => simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy; exact ⟨hLen1, hLen2, hLt1, hBij1, hLt2, hBij2, hPair⟩
            | some _ => simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hy; rcases hy with ⟨_, _, rfl⟩; exact ⟨hLen1, hLen2, hLt1, hBij1, hLt2, hBij2, hPair⟩
          | roRootQuery _ _ | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
          | roQuery _ | revealDhSecrets =>
            simp only [isAuthRecvQuery, ↓reduceIte]; unfold authM5GlobalMkStep at hy; dsimp only at hy
            simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hy; rcases hy with ⟨_, _, rfl⟩
            exact ⟨hLen1, hLen2, hLt1, hBij1, hLt2, hBij2, hPair⟩
        exact ih y.1 (if isAuthRecvQuery (.inr gq) then k - 1 else k) (hCont y.1) y.2 hStepI x hx
  intro gSt hgSt; unfold runAuthM5GlobalMk at hgSt
  simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hgSt
  rcases hgSt with ⟨secb, _, res, hRes, rfl⟩
  have hI0 := hMain A.1.run S.N_recv_tot A.2.2.2.1 (AuthM5GlobalMkState.empty S secb)
    ⟨by simp [AuthM5GlobalMkState.empty], by simp [AuthM5GlobalMkState.empty],
     by simp [AuthM5GlobalMkState.empty], by simp [AuthM5GlobalMkState.empty],
     by simp [AuthM5GlobalMkState.empty], by simp [AuthM5GlobalMkState.empty],
     by simp [AuthM5GlobalMkState.empty]⟩ res hRes
  rcases hI0 with ⟨_, hLenMk, _, hBij1, hLt2, hBij2, hPair⟩
  have hSumEqCard : ∀ (l : List Nat),
      ∑ i ∈ Finset.range S.N_recv_tot, 𝒟[(pure (l.contains i) : ProbComp Bool)] {true} =
        (((Finset.range S.N_recv_tot).filter (fun i => l.contains i)).card : ℝ≥0∞) := fun l => by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ => by cases l.contains i <;> simp
  rw [hSumEqCard, hSumEqCard]; norm_cast
  let slotOfMk : Nat → Nat := fun j =>
    match res.2.bornMkKeys.find? (fun p => p.2 == j) with
    | none => 0
    | some ((bk, _), _) => match res.2.bornKeys.find? (fun p => p.1 == bk) with | none => 0 | some (_, c) => c
  have hSub : (Finset.range S.N_recv_tot).filter (fun i => res.2.forgedSlots.contains i) ⊆
      ((Finset.range S.N_recv_tot).filter (fun j => res.2.forgedMkIndices.contains j)).image slotOfMk := by
    intro c hc; simp only [Finset.mem_filter, Finset.mem_range, List.contains_iff_mem] at hc
    rcases hPair c hc.2 with ⟨bk, salt, j, hMem1, hMem2, hMemF⟩
    refine Finset.mem_image.mpr ⟨j, by simp only [Finset.mem_filter, Finset.mem_range, List.contains_iff_mem]; exact ⟨Nat.lt_of_lt_of_le (hLt2 _ hMem2) (by omega), hMemF⟩, ?_⟩
    dsimp only [slotOfMk]
    have hSome2 : (res.2.bornMkKeys.find? (fun p => p.2 == j)).isSome = true :=
      List.find?_isSome.mpr ⟨((bk, salt), j), hMem2, by simp⟩
    rcases Option.isSome_iff_exists.mp hSome2 with ⟨⟨⟨bk', s'⟩, j'⟩, hF2⟩
    have hBkEq : bk' = bk := congrArg Prod.fst ((hBij2 (bk', s') j' (bk, salt) j (List.mem_of_find?_eq_some hF2) hMem2).mpr (beq_iff_eq.mp (by simpa using List.find?_some hF2)))
    rw [hF2, hBkEq]
    have hSome1 : (res.2.bornKeys.find? (fun p => p.1 == bk)).isSome = true :=
      List.find?_isSome.mpr ⟨(bk, c), hMem1, by simp⟩
    rcases Option.isSome_iff_exists.mp hSome1 with ⟨⟨bk1, c1⟩, hF1⟩
    dsimp only; rw [hF1]; exact (hBij1 bk1 c1 bk c (List.mem_of_find?_eq_some hF1) hMem1).mp (beq_iff_eq.mp (by simpa using List.find?_some hF1))
  exact (Finset.card_le_card hSub).trans Finset.card_image_le

/-- **Global MK-table sum swap:**
    `∑ cSlot < N_recv_tot, Pr[SlotHalt .idealMk cSlot] ≤ ∑ j_mk < N_recv_tot, Pr[MkBirth j_mk]`. -/
theorem sum_slotHalt_idealMk_le_sum_mkBirth (S : Setup) (P : Primitives) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    ∑ cSlot ∈ Finset.range S.N_recv_tot,
        (𝒟[runAuthM5SlotHalt .idealMk S P A.1 cSlot] {true}).toReal ≤
      ∑ j_mk ∈ Finset.range S.N_recv_tot,
        (𝒟[runAuthM5MkBirth S P A.1 j_mk] {true}).toReal := by
  have hENN :
      ∑ cSlot ∈ Finset.range S.N_recv_tot, 𝒟[runAuthM5SlotHalt .idealMk S P A.1 cSlot] {true} ≤
      ∑ j_mk ∈ Finset.range S.N_recv_tot, 𝒟[runAuthM5MkBirth S P A.1 j_mk] {true} := by
    simp_rw [evalDist_slotHalt_idealMk_eq_globalMk, evalDist_mkBirth_eq_globalMk,
      evalDist_bind_true_eq_probExpect]
    rw [← probExpect_finset_sum, ← probExpect_finset_sum]
    exact probExpect_mono_of_support (runAuthM5GlobalMk S P A.1) _ _
      (support_runAuthM5GlobalMk_card_le P b A)
  have hTop : (∑ j_mk ∈ Finset.range S.N_recv_tot,
      𝒟[runAuthM5MkBirth S P A.1 j_mk] {true}) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr (fun _ _ => MeasureTheory.measure_ne_top _ _)
  rw [← ENNReal.toReal_sum (fun _ _ => MeasureTheory.measure_ne_top _ _),
      ← ENNReal.toReal_sum (fun _ _ => MeasureTheory.measure_ne_top _ _)]
  exact ENNReal.toReal_mono hTop hENN

/-- **Assembled recv-side PRF + sum-swap bound for `runAuthM5MonB S.N_send_tot` (`G4_unifSend`):**
    Bounds `Pr[runAuthM5MonB S.N_send_tot = true]` by `N_recv_tot * PrfChainKey(ckRecv) +
    N_recv_tot * PrfMsgKeys(mkRecv) + ∑ j_mk < N_recv_tot, Pr[runAuthM5MkBirth j_mk = true]`. -/
theorem authM5_monB_unifSend_le (S : Setup) (P : Primitives) (hWF : WellFormedPrimitivesδ P)
    (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b) :
    (𝒟[runAuthM5MonB S.N_send_tot S P A.1] {true}).toReal ≤
      (S.N_recv_tot : ℝ) * (PrfChainKey P (prfCkRecvReductionAuth1Key S b A)).toReal +
      (S.N_recv_tot : ℝ) * (PrfMsgKeys P (prfMkRecvReductionAuth1Key S b A)).toReal +
      ∑ j_mk ∈ Finset.range S.N_recv_tot,
        (𝒟[runAuthM5MkBirth S P A.1 j_mk] {true}).toReal := by
  have h1 : (𝒟[runAuthM5MonB S.N_send_tot S P A.1] {true}).toReal =
      (𝒟[runAuthM5UnifSend S P A.1] {true}).toReal := by
    rw [evalDist_monB_end_eq_unifSend S P b A]
  have h2 := prob_unifSend_le_sum_slotTrack S P b A
  have h3 : ∑ cSlot ∈ Finset.range S.N_recv_tot,
      (𝒟[runAuthM5SlotTrack S P A.1 cSlot] {true}).toReal =
      ∑ cSlot ∈ Finset.range S.N_recv_tot,
        (𝒟[runAuthM5SlotHalt (.sampleMkSeed (realCkSeedDist P)) S P A.1 cSlot] {true}).toReal := by
    refine Finset.sum_congr rfl fun cSlot _ => ?_
    rw [evalDist_slotTrack_eq_slotHalt_real]
  have h4 := sum_slotHalt_real_sub_idealCk_le S P b A
  have h5 := sum_slotHalt_idealCk_sub_idealMk_le S P hWF b A
  have h6 := sum_slotHalt_idealMk_le_sum_mkBirth S P b A
  linarith

end Proofs.SignalPqxdh.Security
