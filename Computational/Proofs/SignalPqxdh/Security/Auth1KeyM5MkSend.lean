/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5CkSend -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.SaltKey -- proof-setup: allow-public-import

/-!
# M5 Auth Hop `G3.7_send → G3.8_send`: `PrfMsgKeys` on Ideal Send Sessions

**Checked by Lean.** Proves the `PrfMsgKeys` hybrid hop on persisted-RO M5 states:

- `prfMkSendReductionAuth1Key`: explicit `PrfMsgKeysAdv` (`q_prf := S.N_recv_tot + 1`,
  `q_prim := primQueryBudget S b`).
- `prfMkSendReductionAuth1Key_bounded`: query-budget compliance.
- `authM5_hop_G3_7_G3_8_le`:
  `|authM5Adv .g3_7_send S P A.1 - authM5Adv .g3_8_send S P A.1| ≤
    2 * (S.N_send_tot : ℝ) * (PrfMsgKeys P (prfMkSendReductionAuth1Key S b A)).toReal`.

Also provides the reusable stateful challenger-oracle lifting lemmas
`simulateQ_liftTarget_stateless_m5` and `simulateQ_runWithChalStepM5_stateT`.
-/

public section

set_option autoImplicit false

open scoped ENNReal BigOperators
open SignalPqxdh SignalPqxdh.Security
open SignalPqxdh.Security.AuthSubHops1to3
open SignalPqxdh.Security.FgGapDh
open OracleSpec OracleComp ENNReal MeasureTheory

namespace Proofs.SignalPqxdh.Security

/-! ## Reusable `StateT` challenger-oracle lifting lemmas -/

private theorem bind_congr_of_support {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β : Type}
    (mx : OracleComp spec α) (f g : α → OracleComp spec β)
    (h : ∀ x ∈ support mx, f x = g x) : mx >>= f = mx >>= g := by
  induction mx using OracleComp.inductionOn with
  | pure a =>
    simp only [pure_bind]
    exact h a (by simp)
  | query_bind q k ih =>
    simp only [bind_assoc]
    refine bind_congr fun u => ih u (fun x hx => h x (by simp; exact ⟨u, hx⟩))

private theorem validAuthM5_cacheAuthAdvKeysM5 {S : Setup} (P : Primitives) (mst : AuthM5State S)
    (h : ValidAuthM5 S P mst) : ValidAuthM5 S P (cacheAuthAdvKeysM5 P mst) :=
  ⟨h.validEc, h.sess_le, h.ideal_le, h.sentOPK_le, h.sentNoOPK_le, h.validKem⟩

private theorem advKeys_map_eq_self_of_valid (P : Primitives)
    (l : List (Bytes × Bytes)) (h : ValidAdvKeysPow8 P l) :
    l.map (fun (_, pk) => (P.pow8 pk, pk)) = l := by
  induction l with
  | nil => rfl
  | cons e es ih =>
    have h1 := h e (List.mem_cons_self ..)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rcases e with ⟨p8, pk⟩
    dsimp only at h1 ⊢
    simp only [List.map_cons, ← h1, h2]

private theorem advKeys_map_snd_eq_self_of_valid (P : Primitives)
    (l : List (Bytes × Bytes)) (h : ValidAdvKeysPow8 P l) :
    l.map (fun x => (P.pow8 x.2, x.2)) = l :=
  advKeys_map_eq_self_of_valid P l h

private theorem cacheAuthAdvKeysM5_eq_self_of_valid {S : Setup} (P : Primitives)
    (mst : AuthM5State S) (h : ValidAdvKeysPow8 P mst.hyb.base.advKeys) :
    cacheAuthAdvKeysM5 P mst = mst := by
  unfold cacheAuthAdvKeysM5
  have hMap := advKeys_map_eq_self_of_valid P mst.hyb.base.advKeys h
  cases mst with
  | mk hyb irc mkc =>
    cases hyb with
    | mk base ik rk is =>
      dsimp only at hMap ⊢
      rw [hMap]

/-- Lifting a stateless challenger oracle `chalImpl : QueryImpl CSpec ProbComp` into
    `StateT CSt ProbComp` preserves the state `cst` verbatim. -/
theorem simulateQ_liftTarget_stateless_m5
    {Chal : Type} {CSpec : OracleSpec Chal} {CSt α : Type}
    (P : Primitives) (chalImpl : QueryImpl CSpec ProbComp)
    (oa : OracleComp (PrimBaseSpec + CSpec) α) (cst : CSt) :
    (simulateQ ((primBaseImpl P).liftTarget (StateT CSt ProbComp) +
        chalImpl.liftTarget (StateT CSt ProbComp)) oa).run cst =
      (·, cst) <$> simulateQ (primBaseImpl P + chalImpl) oa := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind q mx ih =>
    simp only [simulateQ_bind, StateT.run_bind, map_bind]
    rcases q with pq | cq
    · simp only [simulateQ_query, QueryImpl.add_apply, OracleSpec.query_def,
        OracleQuery.cont_mk, OracleQuery.input_mk, id_map, QueryImpl.liftTarget_apply,
        StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind]
      refine bind_congr fun x => ih x
    · simp only [simulateQ_query, QueryImpl.add_apply, OracleSpec.query_def,
        OracleQuery.cont_mk, OracleQuery.input_mk, id_map, QueryImpl.liftTarget_apply,
        StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind]
      refine bind_congr fun x => ih x

/-- Evaluating `embedPrim oc` under a stateless challenger `primBaseImpl P + chalImpl`. -/
theorem simulateQ_embedPrim {Chal : Type} {CSpec : OracleSpec Chal} {α : Type}
    (P : Primitives) (chalImpl : QueryImpl CSpec ProbComp)
    (oc : OracleComp PrimBaseSpec α) :
    simulateQ (primBaseImpl P + chalImpl) (embedPrim oc) =
      simulateQ (primBaseImpl P) oc := by
  induction oc using OracleComp.inductionOn with
  | pure a => rw [embedPrim_pure]; simp only [simulateQ_pure]
  | query_bind q mx ih =>
    rw [embedPrim_query_bind, simulateQ_bind, simulateQ_bind]
    simp only [simulateQ_query, QueryImpl.add_apply, OracleSpec.query_def,
      OracleQuery.cont_mk, OracleQuery.input_mk, id_map]
    refine bind_congr fun x => ih x

/-- Evaluating `runWithChalStepM5` under a stateless challenger `primBaseImpl P + chalImpl`. -/
theorem simulateQ_runWithChalStepM5_stateless
    {ι Chal : Type} {QSpec : OracleSpec ι} {CSpec : OracleSpec Chal}
    {St α : Type} (P : Primitives)
    (chalImpl : QueryImpl CSpec ProbComp)
    (step : (q : QSpec.Domain) → St → OracleComp (PrimBaseSpec + CSpec) (QSpec.Range q × St))
    (oa : OracleComp (unifSpec + QSpec) α) (st : St) :
    simulateQ (primBaseImpl P + chalImpl) (runWithChalStepM5 step oa st) =
      (simulateQ
        ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St ProbComp) +
         (fun q => StateT.mk fun s => simulateQ (primBaseImpl P + chalImpl) (step q s)))
        oa).run st := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure a =>
    rw [runWithChalStepM5_pure]; simp only [simulateQ_pure, StateT.run_pure]
  | query_bind q mx ih =>
    rcases q with uq | gq
    · rw [runWithChalStepM5_query_bind_inl, simulateQ_bind, simulateQ_embedPrim, simulateQ_embedUnif]
      simp only [simulateQ_bind, StateT.run_bind, simulateQ_query, QueryImpl.add_apply,
        OracleSpec.query_def, OracleQuery.cont_mk, OracleQuery.input_mk, id_map,
        QueryImpl.liftTarget_apply, StateT.run_monadLift, monadLift_self,
        QueryImpl.ofLift_apply, bind_assoc, pure_bind]
      refine bind_congr fun u => ih u st
    · rw [runWithChalStepM5_query_bind_inr, simulateQ_bind]
      simp only [simulateQ_bind, StateT.run_bind, simulateQ_query, QueryImpl.add_apply,
        OracleSpec.query_def, OracleQuery.cont_mk, OracleQuery.input_mk, id_map]
      dsimp only [StateT.run]
      refine bind_congr fun x => ih x.1 x.2

/-- Evaluating `embedPrim oc` inside `StateT CSt ProbComp` with `(primBaseImpl P).liftTarget + chalImpl`
    does not touch `cst`. -/
theorem simulateQ_embedPrim_stateT {Chal : Type} {CSpec : OracleSpec Chal} {CSt α : Type}
    (P : Primitives) (chalImpl : QueryImpl CSpec (StateT CSt ProbComp))
    (oc : OracleComp PrimBaseSpec α) (cst : CSt) :
    (simulateQ ((primBaseImpl P).liftTarget (StateT CSt ProbComp) + chalImpl)
      (embedPrim oc)).run cst =
    (·, cst) <$> simulateQ (primBaseImpl P) oc := by
  induction oc using OracleComp.inductionOn with
  | pure a => rw [embedPrim_pure]; simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind q mx ih =>
    rw [embedPrim_query_bind, simulateQ_bind, StateT.run_bind, simulateQ_bind, map_bind]
    simp only [simulateQ_query, QueryImpl.add_apply, OracleSpec.query_def,
      OracleQuery.cont_mk, OracleQuery.input_mk, id_map, QueryImpl.liftTarget_apply,
      StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind]
    refine bind_congr fun x => ih x

/-- Evaluating `runWithChalStepM5` under a stateful challenger oracle
    `(primBaseImpl P).liftTarget (StateT CSt ProbComp) + chalImpl` flattens into a single
    `StateT (St × CSt) ProbComp` simulation over `unifSpec + QSpec`. -/
theorem simulateQ_runWithChalStepM5_stateT
    {ι Chal : Type} {QSpec : OracleSpec ι} {CSpec : OracleSpec Chal}
    {St CSt α : Type} (P : Primitives)
    (chalImpl : QueryImpl CSpec (StateT CSt ProbComp))
    (step : (q : QSpec.Domain) → St → OracleComp (PrimBaseSpec + CSpec) (QSpec.Range q × St))
    (oa : OracleComp (unifSpec + QSpec) α) (st : St) (cst : CSt) :
    (simulateQ ((primBaseImpl P).liftTarget (StateT CSt ProbComp) + chalImpl)
      (runWithChalStepM5 step oa st)).run cst =
    (fun x => ((x.1, x.2.1), x.2.2)) <$>
      (simulateQ
        ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (St × CSt) ProbComp) +
         (fun q => StateT.mk fun s =>
           (fun y => (y.1.1, (y.1.2, y.2))) <$>
             (simulateQ ((primBaseImpl P).liftTarget (StateT CSt ProbComp) + chalImpl)
               (step q s.1)).run s.2))
        oa).run (st, cst) := by
  induction oa using OracleComp.inductionOn generalizing st cst with
  | pure a =>
    rw [runWithChalStepM5_pure]
    simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind q mx ih =>
    rcases q with uq | gq
    · rw [runWithChalStepM5_query_bind_inl, simulateQ_bind, StateT.run_bind,
        simulateQ_embedPrim_stateT P chalImpl, simulateQ_embedUnif, bind_map_left]
      simp only [simulateQ_bind, StateT.run_bind, simulateQ_query, QueryImpl.add_apply,
        OracleSpec.query_def, OracleQuery.cont_mk, OracleQuery.input_mk, id_map,
        QueryImpl.liftTarget_apply, StateT.run_monadLift, monadLift_self,
        QueryImpl.ofLift_apply, map_bind, bind_assoc, pure_bind]
      refine bind_congr fun u => ih u st cst
    · rw [runWithChalStepM5_query_bind_inr, simulateQ_bind, StateT.run_bind]
      simp only [simulateQ_bind, StateT.run_bind, simulateQ_query, QueryImpl.add_apply,
        OracleSpec.query_def, OracleQuery.cont_mk, OracleQuery.input_mk, id_map, map_bind]
      dsimp only [StateT.run, StateT.mk]
      rw [bind_map_left]
      refine bind_congr fun x => ih x.1.1 x.1.2 x.2

/-- Query helper for `prfMsgKeysSpec`. -/
@[expose] def mkChalQ (salt : List.Vector UInt8 32) :
    OracleComp (PrimBaseSpec + prfMsgKeysSpec) MessageKeys :=
  liftM (OracleSpec.query (spec := PrimBaseSpec + prfMsgKeysSpec) (Sum.inr (.derive salt)))

/-- Evaluating `mkChalQ salt` inside `StateT CSt ProbComp`. -/
theorem simulateQ_mkChalQ_stateT {CSt : Type}
    (P : Primitives) (chalImpl : QueryImpl prfMsgKeysSpec (StateT CSt ProbComp))
    (salt : List.Vector UInt8 32) (cst : CSt) :
    (simulateQ ((primBaseImpl P).liftTarget (StateT CSt ProbComp) + chalImpl)
      (mkChalQ salt)).run cst =
    (chalImpl (.derive salt)).run cst := by
  simp only [mkChalQ, simulateQ_query, QueryImpl.add_apply, OracleSpec.query_def,
    OracleQuery.cont_mk, OracleQuery.input_mk, id_map]

/-! ## State, helpers, and `PrfMsgKeys` send-side reduction -/

/-- State for the `G3.7_send → G3.8_send` message-key PRF cutoff and reduction. -/
structure AuthM5MkState (S : Setup) where
  mst       : AuthM5State S
  sendCount : Nat := 0
  slotOfSid : List (SessionId S × Nat) := []

@[expose] def AuthM5MkState.empty (S : Setup) (secb : Bool) : AuthM5MkState S :=
  { mst := AuthM5State.empty S secb, sendCount := 0, slotOfSid := [] }

@[expose] def lookupMkSlot {S : Setup} (tbl : List (SessionId S × Nat))
    (sid : SessionId S) : Option Nat :=
  (tbl.find? (fun e => e.1 == sid)).map Prod.snd

/-- Derives or samples `MessageKeys` on an accepted send at send index `sendCount` vs `idx`. -/
@[expose] def sampleMkSendChal (idx sendCount : Nat) (isIdealSend : Bool)
    (mkSeed : Bytes) (spqrSalt? : Option Bytes) :
    OracleComp (PrimBaseSpec + prfMsgKeysSpec) MessageKeys :=
  if isIdealSend then
    if sendCount < idx then
      embedPrim (embedUnif sampleMessageKeys80)
    else if sendCount == idx then
      mkChalQ (effectiveHkdfSaltBytes spqrSalt?)
    else
      embedPrim (primQ (.deriveMsgKeys mkSeed spqrSalt?))
  else
    embedPrim (primQ (.deriveMsgKeys mkSeed spqrSalt?))

/-- Finishes a prepared send in `prfMkSendStepChal`. -/
@[expose] def finishPreparedSendMkChal {S : Setup} (idx sendCount : Nat)
    (p : PreparedAuthM5Send S) (mkSeed ck1_1 : Bytes) (mkSt : AuthM5MkState S) :
    OracleComp (PrimBaseSpec + prfMsgKeysSpec) (AuthResponse × AuthM5MkState S) :=
  embedPrim (primQ (.spqrInitSend p.drKey.pqrKey p.spqrCoins)) >>= fun sp? =>
    match sp? with
    | none =>
      let st := mkSt.mst.hyb.base
      let mstPersisted : AuthM5State S :=
        { mkSt.mst with
          hyb := { mkSt.mst.hyb with
            base := { st with roCache := p.roCache', rootRoCache := p.rootRoCache' } } }
      pure (.noneResp, { mkSt with mst := mstPersisted, sendCount := sendCount + 1 })
    | some (_, spqrSalt?, pqRatchetMsg) =>
      sampleMkSendChal idx sendCount p.isIdealSend mkSeed spqrSalt? >>= fun mk =>
        let ad := firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg
        embedPrim (primQ (.aeadEnc mk ad p.msgPlain)) >>= fun aeadCt =>
          let (resp, mst') :=
            finishAuthM5SendNoP p.sid p.uEntry p.peerPrincipal? p.isFreshPeer p.isIdealSend
              p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt p.ephASk p.ephAPk
              p.spkHon p.opkHon p.pqspkHon p.drKey p.rk1 p.ck1_0 mkSeed ck1_1 spqrSalt?
              pqRatchetMsg mk ad aeadCt p.msgPlain p.roCache' p.rootRoCache' mkSt.mst
          let slotOfSid' :=
            if p.isIdealSend then (p.sid, sendCount) :: mkSt.slotOfSid else mkSt.slotOfSid
          pure (resp, { mst := mst', sendCount := sendCount + 1, slotOfSid := slotOfSid' })

/-- Samples `(mkSeed, ck1_1)` for `.g3_7_send` / `.g3_8_send` sends over `PrimBaseSpec`. -/
@[expose] def sampleCkG3_7Prim (isIdealSend : Bool) (ck1_0 : Bytes) :
    OracleComp PrimBaseSpec (Bytes × Bytes) :=
  if isIdealSend then do
    let ms ← embedUnif sampleBytes32
    let cn ← embedUnif sampleBytes32
    pure (ms, cn)
  else do
    let ms ← primQ (.chainKdfSeed ck1_0)
    let cn ← primQ (.chainKdfNext ck1_0)
    pure (ms, cn)

/-- Pure `ProbComp` version of `sampleCkG3_7Prim`. -/
@[expose] def sampleCkG3_7Pure (P : Primitives) (isIdealSend : Bool) (ck1_0 : Bytes) :
    ProbComp (Bytes × Bytes) :=
  if isIdealSend then do
    let ms ← sampleBytes32
    let cn ← sampleBytes32
    pure (ms, cn)
  else
    pure (P.chainKdfSeed ck1_0, P.chainKdfNext ck1_0)

theorem primBounded_sampleCkG3_7Prim (isIdealSend : Bool) (ck1_0 : Bytes) :
    PrimBounded (sampleCkG3_7Prim isIdealSend ck1_0) 2 := by
  unfold sampleCkG3_7Prim
  cases isIdealSend
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine primBounded_bind_le 1 (primBounded_primQ _) (fun _ => ?_) (by omega)
    exact primBounded_bind_le 0 (primBounded_primQ _) (fun _ => primBounded_pure') (by omega)
  · simp only [↓reduceIte]
    refine primBounded_bind_le 0 (primBounded_embedUnif _ 0) (fun _ => ?_) (by omega)
    exact primBounded_bind_le 0 (primBounded_embedUnif _ 0) (fun _ => primBounded_pure') (by omega)

theorem simulateQ_sampleCkG3_7Prim (P : Primitives) (isIdealSend : Bool) (ck1_0 : Bytes) :
    simulateQ (primBaseImpl P) (sampleCkG3_7Prim isIdealSend ck1_0) =
      sampleCkG3_7Pure P isIdealSend ck1_0 := by
  unfold sampleCkG3_7Prim sampleCkG3_7Pure
  cases isIdealSend
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [simulateQ_bind, simulateQ_primQ_chainKdfSeed_m5, pure_bind,
      simulateQ_bind, simulateQ_primQ_chainKdfNext_m5, pure_bind, simulateQ_pure]
  · simp only [↓reduceIte, simulateQ_bind, simulateQ_embedUnif, simulateQ_pure]

/-- Derives or samples `MessageKeys` on a Type (a) receive matching ideal session `s`. -/
@[expose] def evalTypeAMkChal {S : Setup} (idx : Nat) (mkSt : AuthM5MkState S)
    (s : IdealAuthSession S) (spqrSalt? : Option Bytes) :
    OracleComp (PrimBaseSpec + prfMsgKeysSpec)
      (MessageKeys × List ((SessionId S × List.Vector UInt8 32) × MessageKeys)) :=
  match lookupMkSlot mkSt.slotOfSid s.sid with
  | some c =>
    if c < idx then
      if sameSaltKey spqrSalt? s.spqrSalt? then
        pure (s.deriveMessageKeys, mkSt.mst.mkSaltCache)
      else
        embedPrim (embedUnif (evalMkSaltCache mkSt.mst.mkSaltCache s.sid
          (effectiveHkdfSaltBytes spqrSalt?)))
    else if c == idx then
      mkChalQ (effectiveHkdfSaltBytes spqrSalt?) >>= fun mk =>
        pure (mk, mkSt.mst.mkSaltCache)
    else
      embedPrim (primQ (.deriveMsgKeys s.mkSeed spqrSalt?)) >>= fun mk =>
        pure (mk, mkSt.mst.mkSaltCache)
  | none =>
    embedPrim (primQ (.deriveMsgKeys s.mkSeed spqrSalt?)) >>= fun mk =>
      pure (mk, mkSt.mst.mkSaltCache)

/-- Tail of Type (a) receive in `prfMkSendStepChal`. -/
@[expose] def evalTypeARecvMkChal {S : Setup} (idx : Nat) (mkSt : AuthM5MkState S)
    (p : PreparedAuthM5Recv S) (s : IdealAuthSession S) :
    OracleComp (PrimBaseSpec + prfMsgKeysSpec) (AuthM5RecvScheduleRes S) :=
  let st := mkSt.mst.hyb.base
  embedPrim (primQ (.spqrInitRecv s.drKey.pqrKey p.msg.pqRatchetMsg)) >>= fun sp? =>
    match sp? with
    | none => pure (none, st.roCache, st.rootRoCache, mkSt.mst.idealRootCache, mkSt.mst.mkSaltCache)
    | some (_, spqrSalt?) =>
      evalTypeAMkChal idx mkSt s spqrSalt? >>= fun mkPair =>
        embedPrim (primQ (.aeadDec mkPair.1 p.ad p.msg.aeadCt)) >>= fun pt? =>
          match pt? with
          | none => pure (none, st.roCache, st.rootRoCache, mkSt.mst.idealRootCache, mkPair.2)
          | some pt =>
            pure (some (s.drKey, s.rk1, s.ck1_1, pt),
              st.roCache, st.rootRoCache, mkSt.mst.idealRootCache, mkPair.2)

/-- Receive schedule over `PrimBaseSpec + prfMsgKeysSpec` for `prfMkSendStepChal`. -/
@[expose] def evalAuthM5RecvScheduleMkChal {S : Setup} (idx : Nat)
    (mkSt : AuthM5MkState S) (p : PreparedAuthM5Recv S) :
    OracleComp (PrimBaseSpec + prfMsgKeysSpec) (AuthM5RecvScheduleRes S) :=
  match p.matchedSess? with
  | some s =>
    if p.sameEph then
      evalTypeARecvMkChal idx mkSt p s
    else
      embedPrim (evalAuthM5RecvScheduleG3_7Prim { mkSt.mst with hyb := p.hstDec } p)
  | none =>
    embedPrim (evalAuthM5RecvScheduleG3_7Prim { mkSt.mst with hyb := p.hstDec } p)

/-- Per-query step of the `PrfMsgKeys` send-side reduction at target send index `idx`. -/
@[expose] def prfMkSendStepChal (S : Setup) (idx : Nat)
    (q : AuthQuery S) (mkSt : AuthM5MkState S) :
    OracleComp (PrimBaseSpec + prfMsgKeysSpec) (AuthResponse × AuthM5MkState S) :=
  match q with
  | .sendOPK u i bundle m0 m1 =>
    let mkSt' := { mkSt with sendCount := mkSt.sendCount + 1 }
    if bundle.opkB?.isNone then pure (.noneResp, mkSt')
    else
      embedPrim (prepareAuthM5SendPrim true false S (.sendOPK u i) u bundle m0 m1 mkSt.mst) >>= fun p? =>
        match p? with
        | none => pure (.noneResp, mkSt')
        | some p =>
          embedPrim (sampleCkG3_7Prim p.isIdealSend p.ck1_0) >>= fun ckPair =>
            finishPreparedSendMkChal idx mkSt.sendCount p ckPair.1 ckPair.2 mkSt
  | .sendNoOPK u i bundle m0 m1 =>
    let mkSt' := { mkSt with sendCount := mkSt.sendCount + 1 }
    if bundle.opkB?.isSome then pure (.noneResp, mkSt')
    else
      embedPrim (prepareAuthM5SendPrim true false S (.sendNoOPK u i) u bundle m0 m1 mkSt.mst) >>= fun p? =>
        match p? with
        | none => pure (.noneResp, mkSt')
        | some p =>
          embedPrim (sampleCkG3_7Prim p.isIdealSend p.ck1_0) >>= fun ckPair =>
            finishPreparedSendMkChal idx mkSt.sendCount p ckPair.1 ckPair.2 mkSt
  | .recvOPK k j o msg =>
    embedPrim (prepareAuthM5RecvOPKPrim true S k j o msg mkSt.mst) >>= fun p? =>
      match p? with
      | none => pure (.noneResp, mkSt)
      | some p =>
        evalAuthM5RecvScheduleMkChal idx mkSt p >>= fun schedRes =>
          embedPrim (p.tag.finishPrim true schedRes) >>= fun r =>
            pure (r.1, { mkSt with mst := r.2 })
  | .recvNoOPK k j l msg =>
    embedPrim (prepareAuthM5RecvNoOPKPrim true S k j l msg mkSt.mst) >>= fun p? =>
      match p? with
      | none => pure (.noneResp, mkSt)
      | some p =>
        evalAuthM5RecvScheduleMkChal idx mkSt p >>= fun schedRes =>
          embedPrim (p.tag.finishPrim true schedRes) >>= fun r =>
            pure (r.1, { mkSt with mst := r.2 })
  | .initPrin _ | .corruptIK _ | .genSPK _ _ | .genOPK _ _ _ | .registerKey _
  | .roQuery _ | .roRootQuery _ _ | .revealDhSecrets =>
    embedPrim (stepAuthM5OtherPrim true S q mkSt.mst) >>= fun r =>
      pure (r.1, { mkSt with mst := r.2 })

/-- Explicit `PrfMsgKeysAdv` for the M5 `G3.7_send → G3.8_send` hop (`q_prf := S.N_recv_tot + 1`,
    `q_prim := primQueryBudget S b`). -/
@[expose] def prfMkSendReductionAuth1Key (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) : PrfMsgKeysAdv where
  run := do
    let idx ← embedPrim (embedUnif (sampleIndexRange S.N_send_tot))
    let secb ← embedPrim (embedUnif ($ᵗ Bool))
    let (b', finalSt) ← runWithChalStepM5 (prfMkSendStepChal S idx) A.1.run (AuthM5MkState.empty S secb)
    embedPrim (finalizeAuthM5Prim S true secb b' finalSt.mst)
  q_prf := S.N_recv_tot + 1
  q_prim := primQueryBudget S b

/-! ## Query-budget compliance (`prfMkSendReductionAuth1Key_bounded`) -/

/-- Reusable `IsQueryBoundP` bind helper with explicit second bound `n2`. -/
theorem isQueryBoundP_bind_le {ι α β : Type} {spec : OracleSpec.{0, 0} ι}
    {p : spec.Domain → Prop} [DecidablePred p]
    {oa : OracleComp spec α} {f : α → OracleComp spec β}
    {n1 n : Nat} (n2 : Nat)
    (h1 : OracleComp.IsQueryBoundP oa p n1)
    (h2 : ∀ x, OracleComp.IsQueryBoundP (f x) p n2)
    (hle : n1 + n2 ≤ n) :
    OracleComp.IsQueryBoundP (oa >>= f) p n :=
  (OracleComp.isQueryBoundP_bind h1 (fun x _ => h2 x)).mono hle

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

private theorem isQueryBoundP_sampleMkSendChal_prim (idx sendCount : Nat) (isIdealSend : Bool)
    (mkSeed : Bytes) (spqrSalt? : Option Bytes) :
    OracleComp.IsQueryBoundP (sampleMkSendChal idx sendCount isIdealSend mkSeed spqrSalt?)
      (fun q => isPrimQuery q = true) 1 := by
  unfold sampleMkSendChal
  cases isIdealSend
  · exact isQueryBoundP_embedPrim_prim (primBounded_primQ _)
  · simp only [↓reduceIte]
    split
    · exact (isQueryBoundP_embedPrim_prim (primBounded_embedUnif _ 0)).mono (by omega)
    · split
      · exact (isQueryBoundP_mkChalQ_prim _).mono (by omega)
      · exact isQueryBoundP_embedPrim_prim (primBounded_primQ _)

private theorem isQueryBoundP_sampleMkSendChal_right (idx sendCount : Nat) (isIdealSend : Bool)
    (mkSeed : Bytes) (spqrSalt? : Option Bytes) :
    OracleComp.IsQueryBoundP (sampleMkSendChal idx sendCount isIdealSend mkSeed spqrSalt?)
      (fun q => q.isRight = true) (if sendCount == idx then 1 else 0) := by
  unfold sampleMkSendChal
  cases isIdealSend
  · exact (isQueryBoundP_embedPrim_right _).mono (by omega)
  · simp only [↓reduceIte]
    split
    · exact (isQueryBoundP_embedPrim_right _).mono (by omega)
    · cases hEq : (sendCount == idx)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact isQueryBoundP_embedPrim_right _
      · simp only [↓reduceIte]
        exact isQueryBoundP_mkChalQ_right _

private theorem isQueryBoundP_finishPreparedSendMkChal_prim {S : Setup} (idx sendCount : Nat)
    (p : PreparedAuthM5Send S) (mkSeed ck1_1 : Bytes) (mkSt : AuthM5MkState S) :
    OracleComp.IsQueryBoundP (finishPreparedSendMkChal idx sendCount p mkSeed ck1_1 mkSt)
      (fun q => isPrimQuery q = true) 3 := by
  unfold finishPreparedSendMkChal
  refine isQueryBoundP_bind_le 2 (isQueryBoundP_embedPrim_prim (primBounded_primQ _)) (fun sp? => ?_) (by omega)
  cases sp? with
  | none => exact (OracleComp.isQueryBoundP_pure _ _ 0).mono (by omega)
  | some sp =>
    rcases sp with ⟨_, spqrSalt?, pqRatchetMsg⟩; dsimp only
    refine isQueryBoundP_bind_le 1
      (isQueryBoundP_sampleMkSendChal_prim idx sendCount p.isIdealSend mkSeed spqrSalt?)
      (fun _ => ?_) (by omega)
    exact isQueryBoundP_bind_le 0 (isQueryBoundP_embedPrim_prim (primBounded_primQ _))
      (fun _ => OracleComp.isQueryBoundP_pure _ _ 0) (by omega)

private theorem isQueryBoundP_finishPreparedSendMkChal_right {S : Setup} (idx sendCount : Nat)
    (p : PreparedAuthM5Send S) (mkSeed ck1_1 : Bytes) (mkSt : AuthM5MkState S) :
    OracleComp.IsQueryBoundP (finishPreparedSendMkChal idx sendCount p mkSeed ck1_1 mkSt)
      (fun q => q.isRight = true) (if sendCount == idx then 1 else 0) := by
  unfold finishPreparedSendMkChal
  refine isQueryBoundP_bind_le (if sendCount == idx then 1 else 0)
    (isQueryBoundP_embedPrim_right _) (fun sp? => ?_) (by omega)
  cases sp? with
  | none => exact (OracleComp.isQueryBoundP_pure _ _ 0).mono (by omega)
  | some sp =>
    rcases sp with ⟨_, spqrSalt?, pqRatchetMsg⟩; dsimp only
    refine isQueryBoundP_bind_le 0
      (isQueryBoundP_sampleMkSendChal_right idx sendCount p.isIdealSend mkSeed spqrSalt?)
      (fun _ => ?_) (by omega)
    exact isQueryBoundP_bind_le 0 (isQueryBoundP_embedPrim_right _)
      (fun _ => OracleComp.isQueryBoundP_pure _ _ 0) (by omega)

private theorem isQueryBoundP_evalAuthM5RecvScheduleMkChal_prim {S : Setup} (idx : Nat)
    (mkSt : AuthM5MkState S) (p : PreparedAuthM5Recv S) :
    OracleComp.IsQueryBoundP (evalAuthM5RecvScheduleMkChal idx mkSt p)
      (fun q => isPrimQuery q = true) 5 := by
  unfold evalAuthM5RecvScheduleMkChal
  cases p.matchedSess? with
  | none => exact isQueryBoundP_embedPrim_prim (primBounded_evalAuthM5RecvScheduleG3_7Prim _ _)
  | some s =>
    cases p.sameEph
    · exact isQueryBoundP_embedPrim_prim (primBounded_evalAuthM5RecvScheduleG3_7Prim _ _)
    · simp only [↓reduceIte]
      unfold evalTypeARecvMkChal
      refine isQueryBoundP_bind_le 2 (isQueryBoundP_embedPrim_prim (primBounded_primQ _)) (fun sp? => ?_) (by omega)
      cases sp? with
      | none => exact (OracleComp.isQueryBoundP_pure _ _ 0).mono (by omega)
      | some sp =>
        rcases sp with ⟨_, spqrSalt?⟩; dsimp only
        have hMk : OracleComp.IsQueryBoundP (evalTypeAMkChal idx mkSt s spqrSalt?)
            (fun q => isPrimQuery q = true) 1 := by
          unfold evalTypeAMkChal
          cases hL : lookupMkSlot mkSt.slotOfSid s.sid with
          | none =>
            exact isQueryBoundP_bind_le 0 (isQueryBoundP_embedPrim_prim (primBounded_primQ _))
              (fun _ => OracleComp.isQueryBoundP_pure _ _ 0) (by omega)
          | some c =>
            dsimp only
            by_cases hLt : c < idx
            · simp only [hLt, ↓reduceIte]
              cases sameSaltKey spqrSalt? s.spqrSalt?
              · simp only [Bool.false_eq_true, ↓reduceIte]
                exact (isQueryBoundP_embedPrim_prim (primBounded_embedUnif _ 0)).mono (by omega)
              · simp only [↓reduceIte]
                exact (OracleComp.isQueryBoundP_pure _ _ 0).mono (by omega)
            · simp only [hLt, ↓reduceIte]
              cases (c == idx)
              · simp only [Bool.false_eq_true, ↓reduceIte]
                exact isQueryBoundP_bind_le 0 (isQueryBoundP_embedPrim_prim (primBounded_primQ _))
                  (fun _ => OracleComp.isQueryBoundP_pure _ _ 0) (by omega)
              · simp only [↓reduceIte]
                exact isQueryBoundP_bind_le 0 (isQueryBoundP_mkChalQ_prim _)
                  (fun _ => OracleComp.isQueryBoundP_pure _ _ 0) (by omega)
        refine isQueryBoundP_bind_le 1 hMk (fun _ => ?_) (by omega)
        exact isQueryBoundP_bind_le 0 (isQueryBoundP_embedPrim_prim (primBounded_primQ _))
          (fun r => by cases r <;> exact OracleComp.isQueryBoundP_pure _ _ 0) (by omega)

private theorem isQueryBoundP_evalAuthM5RecvScheduleMkChal_right {S : Setup} (idx : Nat)
    (mkSt : AuthM5MkState S) (p : PreparedAuthM5Recv S) :
    OracleComp.IsQueryBoundP (evalAuthM5RecvScheduleMkChal idx mkSt p)
      (fun q => q.isRight = true) 1 := by
  unfold evalAuthM5RecvScheduleMkChal
  cases p.matchedSess? with
  | none => exact (isQueryBoundP_embedPrim_right _).mono (by omega)
  | some s =>
    cases p.sameEph
    · exact (isQueryBoundP_embedPrim_right _).mono (by omega)
    · simp only [↓reduceIte]
      unfold evalTypeARecvMkChal
      refine isQueryBoundP_bind_le 1 (isQueryBoundP_embedPrim_right _) (fun sp? => ?_) (by omega)
      cases sp? with
      | none => exact (OracleComp.isQueryBoundP_pure _ _ 0).mono (by omega)
      | some sp =>
        rcases sp with ⟨_, spqrSalt?⟩; dsimp only
        have hMk : OracleComp.IsQueryBoundP (evalTypeAMkChal idx mkSt s spqrSalt?)
            (fun q => q.isRight = true) 1 := by
          unfold evalTypeAMkChal
          cases hL : lookupMkSlot mkSt.slotOfSid s.sid with
          | none =>
            exact isQueryBoundP_bind_le 0 (isQueryBoundP_embedPrim_right _)
              (fun _ => OracleComp.isQueryBoundP_pure _ _ 0) (by omega)
          | some c =>
            dsimp only
            by_cases hLt : c < idx
            · simp only [hLt, ↓reduceIte]
              cases sameSaltKey spqrSalt? s.spqrSalt?
              · simp only [Bool.false_eq_true, ↓reduceIte]
                exact (isQueryBoundP_embedPrim_right _).mono (by omega)
              · simp only [↓reduceIte]
                exact (OracleComp.isQueryBoundP_pure _ _ 0).mono (by omega)
            · simp only [hLt, ↓reduceIte]
              cases (c == idx)
              · simp only [Bool.false_eq_true, ↓reduceIte]
                exact isQueryBoundP_bind_le 0 (isQueryBoundP_embedPrim_right _)
                  (fun _ => OracleComp.isQueryBoundP_pure _ _ 0) (by omega)
              · simp only [↓reduceIte]
                exact isQueryBoundP_bind_le 0 (isQueryBoundP_mkChalQ_right _)
                  (fun _ => OracleComp.isQueryBoundP_pure _ _ 0) (by omega)
        refine isQueryBoundP_bind_le 0 hMk (fun _ => ?_) (by omega)
        exact isQueryBoundP_bind_le 0 (isQueryBoundP_embedPrim_right _)
          (fun r => by cases r <;> exact OracleComp.isQueryBoundP_pure _ _ 0) (by omega)

private theorem isQueryBoundP_prfMkSendStepChal_prim (S : Setup) (idx : Nat)
    (q : AuthQuery S) (mkSt : AuthM5MkState S) :
    OracleComp.IsQueryBoundP (prfMkSendStepChal S idx q mkSt)
      (fun q => isPrimQuery q = true) (S.N_dh * 26 + 18) := by
  unfold prfMkSendStepChal
  cases q with
  | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
    dsimp only; split
    · exact (OracleComp.isQueryBoundP_pure _ _ 0).mono (by omega)
    · refine isQueryBoundP_bind_le 5
        (isQueryBoundP_embedPrim_prim (primBounded_prepareAuthM5SendPrim true false S _ u bundle m0 m1 mkSt.mst))
        (fun p? => ?_) (by omega)
      cases p? with
      | none => exact (OracleComp.isQueryBoundP_pure _ _ 0).mono (by omega)
      | some p =>
        exact isQueryBoundP_bind_le 3
          (isQueryBoundP_embedPrim_prim (primBounded_sampleCkG3_7Prim p.isIdealSend p.ck1_0))
          (fun ckPair => isQueryBoundP_finishPreparedSendMkChal_prim idx mkSt.sendCount p ckPair.1 ckPair.2 mkSt)
          (by omega)
  | recvOPK k j o msg | recvNoOPK k j l msg =>
    dsimp only
    refine isQueryBoundP_bind_le (S.N_dh * 12 + 5)
      (by first
        | exact isQueryBoundP_embedPrim_prim (primBounded_prepareAuthM5RecvOPKPrim true S k j o msg mkSt.mst)
        | exact isQueryBoundP_embedPrim_prim (primBounded_prepareAuthM5RecvNoOPKPrim true S k j l msg mkSt.mst))
      (fun p? => ?_) (by omega)
    cases p? with
    | none => exact (OracleComp.isQueryBoundP_pure _ _ 0).mono (by omega)
    | some p =>
      exact isQueryBoundP_bind_le (S.N_dh * 12)
        (isQueryBoundP_evalAuthM5RecvScheduleMkChal_prim idx mkSt p)
        (fun schedRes =>
          isQueryBoundP_bind_le 0
            (isQueryBoundP_embedPrim_prim (primBounded_authM5RecvTag_finishPrim true p.tag schedRes))
            (fun _ => OracleComp.isQueryBoundP_pure _ _ 0) (by omega))
        (by omega)
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
  | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
    exact isQueryBoundP_bind_le 0
      (isQueryBoundP_embedPrim_prim (primBounded_stepAuthM5OtherPrim true S _ mkSt.mst))
      (fun _ => OracleComp.isQueryBoundP_pure _ _ 0) (by omega)

private theorem prfMkSendStepChal_sendCount_eq (S : Setup) (idx : Nat)
    (q : AuthQuery S) (mkSt : AuthM5MkState S) :
    ∀ x ∈ support (prfMkSendStepChal S idx q mkSt),
      x.2.sendCount = if isAuthSendQuery (.inr q) then mkSt.sendCount + 1 else mkSt.sendCount := by
  unfold prfMkSendStepChal
  cases q with
  | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
    intro x hx; dsimp only at hx; simp only [isAuthSendQuery, ↓reduceIte]
    split at hx
    · simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; rfl
    · simp only [MonadAttach.mem_support_bind] at hx
      rcases hx with ⟨p?, _, hx⟩
      cases p? with
      | none => simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; rfl
      | some p =>
        simp only [MonadAttach.mem_support_bind] at hx
        rcases hx with ⟨ckPair, _, hx⟩
        unfold finishPreparedSendMkChal at hx
        simp only [MonadAttach.mem_support_bind] at hx
        rcases hx with ⟨sp?, _, hx⟩
        cases sp? with
        | none => simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; rfl
        | some sp =>
          rcases sp with ⟨_, _, _⟩
          simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
          rcases hx with ⟨_, _, _, _, rfl⟩; rfl
  | recvOPK k j o msg | recvNoOPK k j l msg =>
    intro x hx; dsimp only at hx; simp only [isAuthSendQuery, ↓reduceIte]
    simp only [MonadAttach.mem_support_bind] at hx
    rcases hx with ⟨p?, _, hx⟩
    cases p? with
    | none => simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; rfl
    | some p =>
      simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
      rcases hx with ⟨_, _, _, _, rfl⟩; rfl
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
  | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
    intro x hx; simp only [isAuthSendQuery, ↓reduceIte]
    simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
    rcases hx with ⟨_, _, rfl⟩; rfl

theorem prfMkSendReductionAuth1Key_bounded (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    (prfMkSendReductionAuth1Key S b A).Bounded := by
  unfold PrfMsgKeysAdv.Bounded prfMkSendReductionAuth1Key; dsimp only
  constructor
  · refine isQueryBoundP_bind_le (S.N_recv_tot + 1) (isQueryBoundP_embedPrim_right _) (fun idx => ?_) (by omega)
    refine isQueryBoundP_bind_le (S.N_recv_tot + 1) (isQueryBoundP_embedPrim_right _) (fun secb => ?_) (by omega)
    have hRun : OracleComp.IsQueryBoundP
        (runWithChalStepM5 (prfMkSendStepChal S idx) A.1.run (AuthM5MkState.empty S secb))
        (fun q => q.isRight = true)
        (if decide (idx < (AuthM5MkState.empty S secb).sendCount) then S.N_recv_tot else S.N_recv_tot + 1) := by
      have hSendRightZero : ∀ (q : AuthQuery S) (s : AuthM5MkState S),
          ¬isAuthRecvQuery (.inr q) → (s.sendCount == idx) = false →
          OracleComp.IsQueryBoundP (prfMkSendStepChal S idx q s) (fun q => q.isRight = true) 0 := by
        intro q s hNotRecv hNe
        cases q with
        | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
          unfold prfMkSendStepChal; dsimp only; split
          · exact OracleComp.isQueryBoundP_pure _ _ 0
          · refine isQueryBoundP_bind_le 0 (isQueryBoundP_embedPrim_right _) (fun p? => ?_) (by omega)
            cases p? with
            | none => exact OracleComp.isQueryBoundP_pure _ _ 0
            | some p =>
              refine isQueryBoundP_bind_le 0 (isQueryBoundP_embedPrim_right _) (fun ckPair => ?_) (by omega)
              have hFin := isQueryBoundP_finishPreparedSendMkChal_right idx s.sendCount p ckPair.1 ckPair.2 s
              simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hFin; exact hFin
        | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => exact False.elim (hNotRecv trivial)
        | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
        | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
          unfold prfMkSendStepChal; dsimp only
          exact isQueryBoundP_bind_le 0 (isQueryBoundP_embedPrim_right _)
            (fun _ => OracleComp.isQueryBoundP_pure _ _ 0) (by omega)
      refine isQueryBoundP_runWithChalStepM5_once_plus_pred
        (prfMkSendStepChal S idx) isAuthRecvQuery
        (fun s : AuthM5MkState S => decide (idx < s.sendCount))
        ?_ ?_ ?_ A.1.run S.N_recv_tot A.2.2.2.1 (AuthM5MkState.empty S secb)
      · intro q s hRecv
        constructor
        · cases q with
          | recvOPK k j o msg | recvNoOPK k j l msg =>
            unfold prfMkSendStepChal; dsimp only
            refine isQueryBoundP_bind_le 1 (isQueryBoundP_embedPrim_right _) (fun p? => ?_) (by omega)
            cases p? with
            | none => exact (OracleComp.isQueryBoundP_pure _ _ 0).mono (by omega)
            | some p =>
              exact isQueryBoundP_bind_le 0 (isQueryBoundP_evalAuthM5RecvScheduleMkChal_right idx s p)
                (fun _ => isQueryBoundP_bind_le 0 (isQueryBoundP_embedPrim_right _)
                  (fun _ => OracleComp.isQueryBoundP_pure _ _ 0) (by omega))
                (by omega)
          | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ | initPrin _ | corruptIK _ | genSPK _ _
          | genOPK _ _ _ | registerKey _ | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
            exact False.elim hRecv
        · intro hf x hx
          have hGt : idx < s.sendCount := decide_eq_true_eq.mp hf
          have hCnt := prfMkSendStepChal_sendCount_eq S idx q s x hx
          exact decide_eq_true_eq.mpr (by split at hCnt <;> omega)
      · intro q s hNotRecv hf
        have hGt : idx < s.sendCount := decide_eq_true_eq.mp hf
        refine ⟨hSendRightZero q s hNotRecv (beq_false_of_ne (by omega)), fun x hx => ?_⟩
        have hCnt := prfMkSendStepChal_sendCount_eq S idx q s x hx
        exact decide_eq_true_eq.mpr (by split at hCnt <;> omega)
      · intro q s hNotRecv hf
        have hNotGt : ¬ (idx < s.sendCount) := of_decide_eq_false hf
        cases q with
        | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
          by_cases hEq : s.sendCount = idx
          · right
            constructor
            · unfold prfMkSendStepChal; dsimp only; split
              · exact (OracleComp.isQueryBoundP_pure _ _ 0).mono (by omega)
              · refine isQueryBoundP_bind_le 1 (isQueryBoundP_embedPrim_right _) (fun p? => ?_) (by omega)
                cases p? with
                | none => exact (OracleComp.isQueryBoundP_pure _ _ 0).mono (by omega)
                | some p =>
                  refine isQueryBoundP_bind_le 1 (isQueryBoundP_embedPrim_right _) (fun ckPair => ?_) (by omega)
                  exact (isQueryBoundP_finishPreparedSendMkChal_right idx s.sendCount p ckPair.1 ckPair.2 s).mono
                    (by split <;> omega)
            · intro x hx
              have hCnt := prfMkSendStepChal_sendCount_eq S idx _ s x hx
              simp only [isAuthSendQuery, ↓reduceIte] at hCnt
              exact decide_eq_true_eq.mpr (by omega)
          · exact Or.inl (hSendRightZero _ s hNotRecv (beq_false_of_ne hEq))
        | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => exact False.elim (hNotRecv trivial)
        | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
        | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
          left
          unfold prfMkSendStepChal; dsimp only
          exact isQueryBoundP_bind_le 0 (isQueryBoundP_embedPrim_right _)
            (fun _ => OracleComp.isQueryBoundP_pure _ _ 0) (by omega)
    refine isQueryBoundP_bind_le 0 hRun (fun _ => isQueryBoundP_embedPrim_right _) ?_
    simp only [AuthM5MkState.empty, Nat.not_lt_zero, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    exact le_rfl
  · refine isQueryBoundP_bind_le (primQueryBudget S b)
      (isQueryBoundP_embedPrim_prim (primBounded_embedUnif _ 0)) (fun idx => ?_) (by omega)
    refine isQueryBoundP_bind_le (primQueryBudget S b)
      (isQueryBoundP_embedPrim_prim (primBounded_embedUnif _ 0)) (fun secb => ?_) (by omega)
    exact isQueryBoundP_bind_le (S.N_dh * 5)
      (isQueryBoundP_runWithChalStepM5_prim (prfMkSendStepChal S idx) (S.N_dh * 26 + 18)
        (isQueryBoundP_prfMkSendStepChal_prim S idx)
        A.1.run b.q_total A.2.2.2.2.2.1 (AuthM5MkState.empty S secb))
      (fun res => isQueryBoundP_embedPrim_prim (primBounded_finalizeAuthM5Prim S true secb res.1 res.2.mst))
      (primQueryBudget_ge_m5 S b)

/-! ## Pure cutoff game and slot invariants -/

/-- Pure `ProbComp` message-key derivation/sampling on send at threshold `idx`. -/
@[expose] def sampleMkSendPure (P : Primitives) (idx sendCount : Nat) (isIdealSend : Bool)
    (mkSeed : Bytes) (spqrSalt? : Option Bytes) : ProbComp MessageKeys :=
  if isIdealSend && decide (sendCount < idx) then
    sampleMessageKeys80
  else
    pure (P.deriveMsgKeys mkSeed spqrSalt?)

/-- Finishes a prepared send in the pure `G3.7_send → G3.8_send` cutoff game. -/
@[expose] def finishPreparedSendMkPure {S : Setup} (P : Primitives) (idx sendCount : Nat)
    (p : PreparedAuthM5Send S) (mkSeed ck1_1 : Bytes) (mkSt : AuthM5MkState S) :
    ProbComp (AuthResponse × AuthM5MkState S) :=
  match P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
  | none =>
    let st := mkSt.mst.hyb.base
    let mstPersisted : AuthM5State S :=
      { mkSt.mst with
        hyb := { mkSt.mst.hyb with
          base := { st with roCache := p.roCache', rootRoCache := p.rootRoCache' } } }
    pure (.noneResp, { mkSt with mst := mstPersisted, sendCount := sendCount + 1 })
  | some (_, spqrSalt?, pqRatchetMsg) =>
    sampleMkSendPure P idx sendCount p.isIdealSend mkSeed spqrSalt? >>= fun mk =>
      let ad := firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg
      let aeadCt := P.aeadEnc mk ad p.msgPlain
      let (resp, mst') :=
        finishAuthM5SendNoP p.sid p.uEntry p.peerPrincipal? p.isFreshPeer p.isIdealSend
          p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt p.ephASk p.ephAPk
          p.spkHon p.opkHon p.pqspkHon p.drKey p.rk1 p.ck1_0 mkSeed ck1_1 spqrSalt?
          pqRatchetMsg mk ad aeadCt p.msgPlain p.roCache' p.rootRoCache' mkSt.mst
      let slotOfSid' :=
        if p.isIdealSend then (p.sid, sendCount) :: mkSt.slotOfSid else mkSt.slotOfSid
      pure (resp, { mst := mst', sendCount := sendCount + 1, slotOfSid := slotOfSid' })

/-- Pure `ProbComp` Type (a) message-key lookup/sampling at threshold `idx`. -/
@[expose] def evalTypeAMkPure {S : Setup} (P : Primitives) (idx : Nat) (mkSt : AuthM5MkState S)
    (s : IdealAuthSession S) (spqrSalt? : Option Bytes) :
    ProbComp (MessageKeys × List ((SessionId S × List.Vector UInt8 32) × MessageKeys)) :=
  match lookupMkSlot mkSt.slotOfSid s.sid with
  | some c =>
    if c < idx then
      if sameSaltKey spqrSalt? s.spqrSalt? then
        pure (s.deriveMessageKeys, mkSt.mst.mkSaltCache)
      else
        evalMkSaltCache mkSt.mst.mkSaltCache s.sid (effectiveHkdfSaltBytes spqrSalt?)
    else
      pure (P.deriveMsgKeys s.mkSeed spqrSalt?, mkSt.mst.mkSaltCache)
  | none =>
    pure (P.deriveMsgKeys s.mkSeed spqrSalt?, mkSt.mst.mkSaltCache)

/-- Pure `ProbComp` receive schedule at threshold `idx`. -/
@[expose] def evalAuthM5RecvScheduleMkPure {S : Setup} (P : Primitives) (idx : Nat)
    (mkSt : AuthM5MkState S) (p : PreparedAuthM5Recv S) : ProbComp (AuthM5RecvScheduleRes S) :=
  let st := mkSt.mst.hyb.base
  match p.matchedSess? with
  | some s =>
    if p.sameEph then
      match P.spqrInitRecv s.drKey.pqrKey p.msg.pqRatchetMsg with
      | none => pure (none, st.roCache, st.rootRoCache, mkSt.mst.idealRootCache, mkSt.mst.mkSaltCache)
      | some (_, spqrSalt?) =>
        evalTypeAMkPure P idx mkSt s spqrSalt? >>= fun mkPair =>
          match P.aeadDec mkPair.1 p.ad p.msg.aeadCt with
          | none => pure (none, st.roCache, st.rootRoCache, mkSt.mst.idealRootCache, mkPair.2)
          | some pt =>
            pure (some (s.drKey, s.rk1, s.ck1_1, pt),
              st.roCache, st.rootRoCache, mkSt.mst.idealRootCache, mkPair.2)
    else
      evalAuthM5RecvSchedule .g3_7_send P { mkSt.mst with hyb := p.hstDec }
        p.kEntry p.bEntry p.opkPk? p.secrets p.msg
  | none =>
    evalAuthM5RecvSchedule .g3_7_send P { mkSt.mst with hyb := p.hstDec }
      p.kEntry p.bEntry p.opkPk? p.secrets p.msg

/-- Pure `ProbComp` step of the `G3.7_send → G3.8_send` cutoff game at threshold `idx`. -/
@[expose] def authM5MkCutStep (S : Setup) (P : Primitives) (idx : Nat)
    (q : AuthQuery S) (mkSt : AuthM5MkState S) : ProbComp (AuthResponse × AuthM5MkState S) :=
  match q with
  | .sendOPK u i bundle m0 m1 =>
    let mkSt' := { mkSt with sendCount := mkSt.sendCount + 1 }
    if bundle.opkB?.isNone then pure (.noneResp, mkSt')
    else
      prepareAuthM5SendPure true false P (.sendOPK u i) u bundle m0 m1 mkSt.mst >>= fun p? =>
        match p? with
        | none => pure (.noneResp, mkSt')
        | some p =>
          sampleCkG3_7Pure P p.isIdealSend p.ck1_0 >>= fun ckPair =>
            finishPreparedSendMkPure P idx mkSt.sendCount p ckPair.1 ckPair.2 mkSt
  | .sendNoOPK u i bundle m0 m1 =>
    let mkSt' := { mkSt with sendCount := mkSt.sendCount + 1 }
    if bundle.opkB?.isSome then pure (.noneResp, mkSt')
    else
      prepareAuthM5SendPure true false P (.sendNoOPK u i) u bundle m0 m1 mkSt.mst >>= fun p? =>
        match p? with
        | none => pure (.noneResp, mkSt')
        | some p =>
          sampleCkG3_7Pure P p.isIdealSend p.ck1_0 >>= fun ckPair =>
            finishPreparedSendMkPure P idx mkSt.sendCount p ckPair.1 ckPair.2 mkSt
  | .recvOPK k j o msg =>
    match prepareAuthM5RecvOPKPure true P k j o msg mkSt.mst with
    | none => pure (.noneResp, mkSt)
    | some p =>
      evalAuthM5RecvScheduleMkPure P idx mkSt p >>= fun schedRes =>
        let (resp, mst') := p.tag.finishPure true P schedRes
        pure (resp, { mkSt with mst := mst' })
  | .recvNoOPK k j l msg =>
    match prepareAuthM5RecvNoOPKPure true P k j l msg mkSt.mst with
    | none => pure (.noneResp, mkSt)
    | some p =>
      evalAuthM5RecvScheduleMkPure P idx mkSt p >>= fun schedRes =>
        let (resp, mst') := p.tag.finishPure true P schedRes
        pure (resp, { mkSt with mst := mst' })
  | .initPrin _ | .corruptIK _ | .genSPK _ _ | .genOPK _ _ _ | .registerKey _
  | .roQuery _ | .roRootQuery _ _ | .revealDhSecrets =>
    authM5Step .g3_7_send true S P q mkSt.mst >>= fun r =>
      pure (r.1, { mkSt with mst := r.2 })

@[expose] def authM5MkCutImpl (S : Setup) (P : Primitives) (idx : Nat) :
    QueryImpl (authSpec S) (StateT (AuthM5MkState S) ProbComp) :=
  fun q => StateT.mk fun s => authM5MkCutStep S P idx q s

@[expose] def authM5MkCutExp (S : Setup) (P : Primitives) (idx : Nat)
    (A : AuthAdversary S) : ProbComp Bool := do
  let secb ← $ᵗ Bool
  let fullImpl :=
    (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5MkState S) ProbComp) +
    authM5MkCutImpl S P idx
  let (b', finalSt) ← (simulateQ fullImpl A.run).run (AuthM5MkState.empty S secb)
  finalizeAuthM5 S P true secb b' finalSt.mst

/-- Structural invariant linking `usedSendSessions`, `idealSessions`, `slotOfSid`, and
    `mkSaltCache` across `authM5MkCutStep` and the reduction steps. -/
structure MkSlotInv {S : Setup} (st : AuthM5MkState S) : Prop where
  ideal_used     : ∀ s ∈ st.mst.hyb.idealSessions, st.mst.hyb.base.usedSendSessions.contains s.sid = true
  slot_used      : ∀ e ∈ st.slotOfSid, st.mst.hyb.base.usedSendSessions.contains e.1 = true
  slot_lt        : ∀ e ∈ st.slotOfSid, e.2 < st.sendCount
  slot_inj       : ∀ e1 ∈ st.slotOfSid, ∀ e2 ∈ st.slotOfSid, e1.2 = e2.2 → e1.1 = e2.1
  ideal_has_slot : ∀ s ∈ st.mst.hyb.idealSessions, ∃ c, lookupMkSlot st.slotOfSid s.sid = some c ∧ c < st.sendCount
  ideal_sid_inj  : ∀ s1 ∈ st.mst.hyb.idealSessions, ∀ s2 ∈ st.mst.hyb.idealSessions, s1.sid = s2.sid → s1 = s2
  mkc_used       : ∀ e ∈ st.mst.mkSaltCache, st.mst.hyb.base.usedSendSessions.contains e.1.1 = true

private theorem mkSlotInv_empty (S : Setup) (secb : Bool) :
    MkSlotInv (AuthM5MkState.empty S secb) where
  ideal_used _ h := by cases h
  slot_used _ h := by cases h
  slot_lt _ h := by cases h
  slot_inj _ h := by cases h
  ideal_has_slot _ h := by cases h
  ideal_sid_inj _ h := by cases h
  mkc_used _ h := by cases h

private theorem mkSlotInv_incSend {S : Setup} {st : AuthM5MkState S} (hI : MkSlotInv st)
    (mst' : AuthM5State S)
    (hUsed : mst'.hyb.base.usedSendSessions = st.mst.hyb.base.usedSendSessions)
    (hIdeal : mst'.hyb.idealSessions = st.mst.hyb.idealSessions)
    (hMkc : mst'.mkSaltCache = st.mst.mkSaltCache) :
    MkSlotInv { st with mst := mst', sendCount := st.sendCount + 1 } where
  ideal_used s hs := by rw [hUsed]; rw [hIdeal] at hs; exact hI.ideal_used s hs
  slot_used e he := by rw [hUsed]; exact hI.slot_used e he
  slot_lt e he := Nat.lt_succ_of_lt (hI.slot_lt e he)
  slot_inj := hI.slot_inj
  ideal_has_slot s hs := by
    rw [hIdeal] at hs
    obtain ⟨c, hc, hlt⟩ := hI.ideal_has_slot s hs
    exact ⟨c, hc, Nat.lt_succ_of_lt hlt⟩
  ideal_sid_inj s1 hs1 s2 hs2 := by
    rw [hIdeal] at hs1 hs2; exact hI.ideal_sid_inj s1 hs1 s2 hs2
  mkc_used e he := by rw [hUsed]; rw [hMkc] at he; exact hI.mkc_used e he

private theorem mkSlotInv_finishSend {S : Setup} {st : AuthM5MkState S} (hI : MkSlotInv st)
    (p : PreparedAuthM5Send S)
    (hNotUsed : st.mst.hyb.base.usedSendSessions.contains p.sid = false)
    (mkSeed ck1_1 : Bytes) (spqrSalt? : Option Bytes) (pqRatchetMsg : Bytes)
    (mk : MessageKeys) (ad aeadCt : Bytes) :
    let mst' := (finishAuthM5SendNoP p.sid p.uEntry p.peerPrincipal? p.isFreshPeer p.isIdealSend
      p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt p.ephASk p.ephAPk
      p.spkHon p.opkHon p.pqspkHon p.drKey p.rk1 p.ck1_0 mkSeed ck1_1 spqrSalt?
      pqRatchetMsg mk ad aeadCt p.msgPlain p.roCache' p.rootRoCache' st.mst).2
    let slotOfSid' := if p.isIdealSend then (p.sid, st.sendCount) :: st.slotOfSid else st.slotOfSid
    MkSlotInv { mst := mst', sendCount := st.sendCount + 1, slotOfSid := slotOfSid' } := by
  intro mst' slotOfSid'
  have hUsedEq : mst'.hyb.base.usedSendSessions = p.sid :: st.mst.hyb.base.usedSendSessions := by
    dsimp only [mst', finishAuthM5SendNoP]; cases p.peerPrincipal?.isSome <;> rfl
  have hMkcEq : mst'.mkSaltCache = st.mst.mkSaltCache := by
    dsimp only [mst', finishAuthM5SendNoP]; cases p.peerPrincipal?.isSome <;> rfl
  have hContMono : ∀ x, st.mst.hyb.base.usedSendSessions.contains x = true →
      mst'.hyb.base.usedSendSessions.contains x = true := by
    intro x hx; rw [hUsedEq, List.contains_cons, hx, Bool.or_true]
  have hContNew : mst'.hyb.base.usedSendSessions.contains p.sid = true := by
    rw [hUsedEq, List.contains_cons, beq_self_eq_true, Bool.true_or]
  have hNeSlot : ∀ e ∈ st.slotOfSid, e.1 ≠ p.sid := by
    intro e he hEq
    have h1 := hI.slot_used e he; rw [hEq, hNotUsed] at h1; cases h1
  have hNeIdeal : ∀ s ∈ st.mst.hyb.idealSessions, s.sid ≠ p.sid := by
    intro s hs hEq
    have h1 := hI.ideal_used s hs; rw [hEq, hNotUsed] at h1; cases h1
  cases hId : p.isIdealSend
  · have hIdealEq : mst'.hyb.idealSessions = st.mst.hyb.idealSessions := by
      dsimp only [mst', finishAuthM5SendNoP]; rw [hId]; cases p.peerPrincipal?.isSome <;> rfl
    have hSlotEq : slotOfSid' = st.slotOfSid := by dsimp only [slotOfSid']; rw [hId]; rfl
    exact {
      ideal_used := fun s hs => hContMono s.sid (hI.ideal_used s (hIdealEq ▸ hs))
      slot_used := fun e he => hContMono e.1 (hI.slot_used e (hSlotEq ▸ he))
      slot_lt := fun e he => Nat.lt_succ_of_lt (hI.slot_lt e (hSlotEq ▸ he))
      slot_inj := fun e1 h1 e2 h2 => hI.slot_inj e1 (hSlotEq ▸ h1) e2 (hSlotEq ▸ h2)
      ideal_has_slot := fun s hs => by
        rw [hIdealEq] at hs; rw [hSlotEq]
        obtain ⟨c, hc, hlt⟩ := hI.ideal_has_slot s hs
        exact ⟨c, hc, Nat.lt_succ_of_lt hlt⟩
      ideal_sid_inj := fun s1 h1 s2 h2 =>
        hI.ideal_sid_inj s1 (hIdealEq ▸ h1) s2 (hIdealEq ▸ h2)
      mkc_used := fun e he => hContMono e.1.1 (hI.mkc_used e (hMkcEq ▸ he))
    }
  · let sNew : IdealAuthSession S := {
      sid := p.sid, ikAPk := p.uEntry.ikAPk, peerIkPk := p.bundle.ikB,
      peerSpkPk := p.bundle.spkB, peerOpkPk? := p.bundle.opkB?.map Prod.snd,
      ekAPk := p.ekAPk, peerPqspkPk := p.bundle.pqspkB, kemCt := p.kemCt,
      ephAPk := p.ephAPk, spqrSalt? := spqrSalt?, pqRatchetMsg := pqRatchetMsg,
      ad := ad, aeadCt := aeadCt, msgPlain := p.msgPlain, drKey := p.drKey,
      rk1 := p.rk1, ck1_0 := p.ck1_0, mkSeed := mkSeed, ck1_1 := ck1_1,
      deriveMessageKeys := mk }
    have hIdealEq : mst'.hyb.idealSessions = sNew :: st.mst.hyb.idealSessions := by
      dsimp only [mst', finishAuthM5SendNoP, sNew]; rw [hId]; cases p.peerPrincipal?.isSome <;> rfl
    have hSlotEq : slotOfSid' = (p.sid, st.sendCount) :: st.slotOfSid := by
      dsimp only [slotOfSid']; rw [hId]; rfl
    exact {
      ideal_used := fun s hs => by
        rw [hIdealEq] at hs
        rcases List.mem_cons.mp hs with rfl | hs'
        · exact hContNew
        · exact hContMono s.sid (hI.ideal_used s hs')
      slot_used := fun e he => by
        rw [hSlotEq] at he
        rcases List.mem_cons.mp he with rfl | he'
        · exact hContNew
        · exact hContMono e.1 (hI.slot_used e he')
      slot_lt := fun e he => by
        rw [hSlotEq] at he
        rcases List.mem_cons.mp he with rfl | he'
        · exact Nat.lt_succ_self _
        · exact Nat.lt_succ_of_lt (hI.slot_lt e he')
      slot_inj := fun e1 h1 e2 h2 hEq => by
        rw [hSlotEq] at h1 h2
        rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
        · rfl
        · exact False.elim (Nat.ne_of_lt (hI.slot_lt e2 h2') hEq.symm)
        · exact False.elim (Nat.ne_of_lt (hI.slot_lt e1 h1') hEq)
        · exact hI.slot_inj e1 h1' e2 h2' hEq
      ideal_has_slot := fun s hs => by
        rw [hIdealEq] at hs; rw [hSlotEq]
        rcases List.mem_cons.mp hs with rfl | hs'
        · refine ⟨st.sendCount, ?_, Nat.lt_succ_self _⟩
          simp [lookupMkSlot, sNew]
        · obtain ⟨c, hc, hlt⟩ := hI.ideal_has_slot s hs'
          refine ⟨c, ?_, Nat.lt_succ_of_lt hlt⟩
          have hNe : (p.sid == s.sid) = false := beq_false_of_ne (Ne.symm (hNeIdeal s hs'))
          simp only [lookupMkSlot, List.find?_cons, hNe]
          exact hc
      ideal_sid_inj := fun s1 h1 s2 h2 hEq => by
        rw [hIdealEq] at h1 h2
        rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
        · rfl
        · exact False.elim (hNeIdeal s2 h2' hEq.symm)
        · exact False.elim (hNeIdeal s1 h1' hEq)
        · exact hI.ideal_sid_inj s1 h1' s2 h2' hEq
      mkc_used := fun e he => hContMono e.1.1 (hI.mkc_used e (hMkcEq ▸ he))
    }

private theorem authM5RecvTag_finishPure_fields {S : Setup} (P : Primitives)
    (tag : AuthM5RecvTag S) (schedRes : AuthM5RecvScheduleRes S) :
    (tag.finishPure true P schedRes).2.hyb.base.usedSendSessions = tag.hstDec.base.usedSendSessions ∧
    (tag.finishPure true P schedRes).2.hyb.base.advKeys = tag.hstDec.base.advKeys ∧
    (tag.finishPure true P schedRes).2.hyb.idealSessions = tag.hstDec.idealSessions ∧
    (tag.finishPure true P schedRes).2.mkSaltCache = schedRes.2.2.2.2 := by
  rcases schedRes with ⟨res?, _, _, _, _⟩
  cases tag with
  | opk _ _ _ _ _ _ _ _ hstDec =>
    unfold AuthM5RecvTag.finishPure AuthM5RecvTag.hstDec finishAuthM5RecvOPK; dsimp only
    cases res? with
    | none => exact ⟨rfl, rfl, rfl, rfl⟩
    | some val =>
      rcases val with ⟨_, _, _, _⟩; dsimp only
      cases findHonestPrincipal P hstDec.base.principals _ with
      | none => exact ⟨rfl, rfl, rfl, rfl⟩
      | some _ => dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩
  | noOpk _ _ _ _ _ _ _ hstDec =>
    unfold AuthM5RecvTag.finishPure AuthM5RecvTag.hstDec finishAuthM5RecvNoOPK; dsimp only
    cases res? with
    | none => exact ⟨rfl, rfl, rfl, rfl⟩
    | some val =>
      rcases val with ⟨_, _, _, _⟩; dsimp only
      cases findHonestPrincipal P hstDec.base.principals _ with
      | none => exact ⟨rfl, rfl, rfl, rfl⟩
      | some _ => dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩

private theorem authM5RecvTag_finishPure_mkc_irrel {S : Setup} (P : Primitives)
    (tag : AuthM5RecvTag S) (res? : Option (DRKey × Bytes × Bytes × Bytes))
    (rc' : List (Bytes × DRKey)) (rrc' : List ((Bytes × Bytes) × (Bytes × Bytes)))
    (irc' : List ((SessionId S × Bytes) × (Bytes × Bytes)))
    (mkc' : List ((SessionId S × List.Vector UInt8 32) × MessageKeys)) :
    let r1 := tag.finishPure true P (res?, rc', rrc', irc', [])
    let r2 := tag.finishPure true P (res?, rc', rrc', irc', mkc')
    r1.1 = r2.1 ∧ r1.2.hyb = r2.2.hyb ∧ r1.2.idealRootCache = r2.2.idealRootCache := by
  cases tag with
  | opk _ _ _ _ _ _ _ _ hstDec =>
    unfold AuthM5RecvTag.finishPure finishAuthM5RecvOPK; dsimp only
    cases res? with
    | none => exact ⟨rfl, rfl, rfl⟩
    | some val =>
      rcases val with ⟨_, _, _, _⟩; dsimp only
      cases findHonestPrincipal P hstDec.base.principals _ with
      | none => exact ⟨rfl, rfl, rfl⟩
      | some _ => dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl⟩
  | noOpk _ _ _ _ _ _ _ hstDec =>
    unfold AuthM5RecvTag.finishPure finishAuthM5RecvNoOPK; dsimp only
    cases res? with
    | none => exact ⟨rfl, rfl, rfl⟩
    | some val =>
      rcases val with ⟨_, _, _, _⟩; dsimp only
      cases findHonestPrincipal P hstDec.base.principals _ with
      | none => exact ⟨rfl, rfl, rfl⟩
      | some _ => dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl⟩

private theorem authM5RecvTag_mapHst_advKeys_finishPure {S : Setup} (P : Primitives)
    (tag : AuthM5RecvTag S) (schedRes : AuthM5RecvScheduleRes S) :
    let rL := (tag.mapHst (fun h => { h with base := { h.base with
        advKeys := h.base.advKeys.map (fun (_, pk) => (P.pow8 pk, pk)) } })).finishPure true P schedRes
    let rR := tag.finishPure true P schedRes
    rL.1 = rR.1 ∧ cacheAuthAdvKeysM5 P rL.2 = cacheAuthAdvKeysM5 P rR.2 ∧
      rL.2.idealRootCache = rR.2.idealRootCache := by
  rcases schedRes with ⟨res?, _, _, _, _⟩
  cases tag with
  | opk _ _ _ _ _ _ _ _ hstDec =>
    unfold AuthM5RecvTag.mapHst AuthM5RecvTag.finishPure finishAuthM5RecvOPK cacheAuthAdvKeysM5; dsimp only
    cases res? with
    | none => simp [List.map_map, Function.comp_def]
    | some val =>
      rcases val with ⟨_, _, _, _⟩; dsimp only
      cases findHonestPrincipal P hstDec.base.principals _ with
      | none => simp [List.map_map, Function.comp_def]
      | some _ => dsimp only; split_ifs <;> simp [List.map_map, Function.comp_def]
  | noOpk _ _ _ _ _ _ _ hstDec =>
    unfold AuthM5RecvTag.mapHst AuthM5RecvTag.finishPure finishAuthM5RecvNoOPK cacheAuthAdvKeysM5; dsimp only
    cases res? with
    | none => simp [List.map_map, Function.comp_def]
    | some val =>
      rcases val with ⟨_, _, _, _⟩; dsimp only
      cases findHonestPrincipal P hstDec.base.principals _ with
      | none => simp [List.map_map, Function.comp_def]
      | some _ => dsimp only; split_ifs <;> simp [List.map_map, Function.comp_def]

private theorem authM5RecvTag_mapHst_ideal_finishPure {S : Setup} (P : Primitives)
    (f : List (IdealAuthSession S) → List (IdealAuthSession S))
    (tag : AuthM5RecvTag S) (schedRes : AuthM5RecvScheduleRes S) :
    let rL := (tag.mapHst (fun h => { h with idealSessions := f h.idealSessions })).finishPure true P schedRes
    let rR := tag.finishPure true P schedRes
    rL.1 = rR.1 ∧ rL.2 = { rR.2 with hyb := { rR.2.hyb with idealSessions := f rR.2.hyb.idealSessions } } := by
  rcases schedRes with ⟨res?, _, _, _, _⟩
  cases tag with
  | opk _ _ _ _ _ _ _ _ hstDec =>
    unfold AuthM5RecvTag.mapHst AuthM5RecvTag.finishPure finishAuthM5RecvOPK; dsimp only
    cases res? with
    | none => exact ⟨rfl, rfl⟩
    | some val =>
      rcases val with ⟨_, _, _, _⟩; dsimp only
      cases findHonestPrincipal P hstDec.base.principals _ with
      | none => exact ⟨rfl, rfl⟩
      | some _ => dsimp only; split_ifs <;> exact ⟨rfl, rfl⟩
  | noOpk _ _ _ _ _ _ _ hstDec =>
    unfold AuthM5RecvTag.mapHst AuthM5RecvTag.finishPure finishAuthM5RecvNoOPK; dsimp only
    cases res? with
    | none => exact ⟨rfl, rfl⟩
    | some val =>
      rcases val with ⟨_, _, _, _⟩; dsimp only
      cases findHonestPrincipal P hstDec.base.principals _ with
      | none => exact ⟨rfl, rfl⟩
      | some _ => dsimp only; split_ifs <;> exact ⟨rfl, rfl⟩

private theorem mkSlotInv_unique_target {S : Setup} {s : AuthM5MkState S} (hI : MkSlotInv s) (idx : Nat) :
    ∀ s1 s2, s1 ∈ s.mst.hyb.idealSessions → s2 ∈ s.mst.hyb.idealSessions →
      lookupMkSlot s.slotOfSid s1.sid = some idx → lookupMkSlot s.slotOfSid s2.sid = some idx → s1 = s2 := by
  intro s1 s2 h1 h2 hs1 hs2
  unfold lookupMkSlot at hs1 hs2
  cases hf1 : s.slotOfSid.find? (fun e => e.1 == s1.sid) with
  | none => rw [hf1] at hs1; cases hs1
  | some e1 =>
    rw [hf1] at hs1; injection hs1 with he1
    cases hf2 : s.slotOfSid.find? (fun e => e.1 == s2.sid) with
    | none => rw [hf2] at hs2; cases hs2
    | some e2 =>
      rw [hf2] at hs2; injection hs2 with he2
      have hSid1 := beq_iff_eq.mp (List.find?_eq_some_iff_append.mp hf1).1
      have hSid2 := beq_iff_eq.mp (List.find?_eq_some_iff_append.mp hf2).1
      have hEq1 := hI.slot_inj e1 (List.mem_of_find?_eq_some hf1) e2 (List.mem_of_find?_eq_some hf2)
        (he1.trans he2.symm)
      exact hI.ideal_sid_inj s1 h1 s2 h2 (hSid1.symm.trans (hEq1.trans hSid2))

private theorem mkSlotInv_recvFinish {S : Setup} {st : AuthM5MkState S} (hI : MkSlotInv st)
    (P : Primitives) (tag : AuthM5RecvTag S) (schedRes : AuthM5RecvScheduleRes S)
    (hUsedTag : tag.hstDec.base.usedSendSessions = st.mst.hyb.base.usedSendSessions)
    (hIdealTag : tag.hstDec.idealSessions = st.mst.hyb.idealSessions)
    (hMkcRes : ∀ e ∈ schedRes.2.2.2.2, st.mst.hyb.base.usedSendSessions.contains e.1.1 = true) :
    MkSlotInv { st with mst := (tag.finishPure true P schedRes).2 } := by
  obtain ⟨hU, _, hId, hM⟩ := authM5RecvTag_finishPure_fields P tag schedRes
  rw [hUsedTag] at hU; rw [hIdealTag] at hId
  exact {
    ideal_used := fun s hs => by rw [hU]; exact hI.ideal_used s (hId ▸ hs)
    slot_used := fun e he => by rw [hU]; exact hI.slot_used e he
    slot_lt := hI.slot_lt
    slot_inj := hI.slot_inj
    ideal_has_slot := fun s hs => hI.ideal_has_slot s (hId ▸ hs)
    ideal_sid_inj := fun s1 h1 s2 h2 => hI.ideal_sid_inj s1 (hId ▸ h1) s2 (hId ▸ h2)
    mkc_used := fun e he => by rw [hU]; exact hMkcRes e (hM ▸ he)
  }

private theorem pqxdhAuthImpl1KeyG_other_usedSend_eq {S : Setup} (P : Primitives)
    (q : AuthQuery S) (hOther : ¬isAuthSendQuery (.inr q) ∧ ¬isAuthRecvQuery (.inr q))
    (st : AuthState S) {y : AuthResponse × AuthState S}
    (hy : y ∈ support ((pqxdhAuthImpl1KeyG true true S P q).run st)) :
    y.2.usedSendSessions = st.usedSendSessions := by
  unfold pqxdhAuthImpl1KeyG at hy
  rw [StateT.run_bind, StateT.run_get, pure_bind] at hy
  cases q with
  | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ => exact False.elim (hOther.1 trivial)
  | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => exact False.elim (hOther.2 trivial)
  | initPrin u =>
    dsimp only at hy
    split at hy
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy; subst hy; rfl
    · simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
        StateT.run_pure, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hy
      rcases hy with ⟨_, _, _, rfl, rfl⟩; rfl
  | corruptIK u =>
    dsimp only at hy
    cases hF : st.principals.find? (fun (idx, _) => idx == u.val) with
    | none => rw [hF] at hy; simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy; subst hy; rfl
    | some _ =>
      rw [hF] at hy
      simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
        support_pure, Set.mem_singleton_iff] at hy
      subst hy; rfl
  | genSPK u j =>
    dsimp only at hy
    split at hy
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy; subst hy; rfl
    · cases hF : st.principals.find? (fun (idx, _) => idx == u.val) with
      | none => rw [hF] at hy; simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy; subst hy; rfl
      | some _ =>
        rw [hF] at hy
        simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
          StateT.run_pure, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hy
        rcases hy with ⟨_, _, _, _, ⟨_, _⟩, _, _, _, _, rfl, rfl⟩; rfl
  | genOPK u j o =>
    dsimp only at hy
    split at hy
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy; subst hy; rfl
    · simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
        StateT.run_pure, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hy
      rcases hy with ⟨_, _, _, rfl, rfl⟩; rfl
  | registerKey sk =>
    dsimp only at hy
    cases hR : registerAdvKey P st.advKeys sk with
    | none => rw [hR] at hy; simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy; subst hy; rfl
    | some p =>
      rw [hR] at hy
      simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
        support_pure, Set.mem_singleton_iff] at hy
      subst hy; rfl
  | roQuery secrets =>
    dsimp only at hy
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
      monadLift_self, StateT.run_set, StateT.run_pure, MonadAttach.mem_support_bind,
      support_pure, Set.mem_singleton_iff] at hy
    rcases hy with ⟨_, _, _, rfl, rfl⟩; rfl
  | roRootQuery rk dh =>
    dsimp only at hy
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
      monadLift_self, StateT.run_set, StateT.run_pure, MonadAttach.mem_support_bind,
      support_pure, Set.mem_singleton_iff] at hy
    rcases hy with ⟨_, _, _, rfl, rfl⟩; rfl
  | revealDhSecrets =>
    dsimp only at hy
    subst hy; rfl

private theorem mkSlotInv_other {S : Setup} {P : Primitives} {st : AuthM5MkState S} (hI : MkSlotInv st)
    (q : AuthQuery S) (hOther : ¬isAuthSendQuery (.inr q) ∧ ¬isAuthRecvQuery (.inr q)) :
    ∀ x ∈ support (authM5Step .g3_7_send true S P q st.mst),
      MkSlotInv { st with mst := x.2 } := by
  intro x hx
  unfold authM5Step at hx; dsimp only at hx
  cases hWon : (true && st.mst.hyb.base.hasWonAuth)
  · rw [hWon] at hx; simp only [Bool.false_eq_true, ↓reduceIte] at hx
    cases q with
    | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ => exact False.elim (hOther.1 trivial)
    | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => exact False.elim (hOther.2 trivial)
    | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
    | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
      simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
      rcases hx with ⟨y, hy, rfl⟩
      have hUsedEq : y.2.usedSendSessions = st.mst.hyb.base.usedSendSessions :=
        pqxdhAuthImpl1KeyG_other_usedSend_eq P _ hOther st.mst.hyb.base hy
      exact {
        ideal_used := fun s hs => by dsimp only; rw [hUsedEq]; exact hI.ideal_used s hs
        slot_used := fun e he => by dsimp only; rw [hUsedEq]; exact hI.slot_used e he
        slot_lt := hI.slot_lt
        slot_inj := hI.slot_inj
        ideal_has_slot := hI.ideal_has_slot
        ideal_sid_inj := hI.ideal_sid_inj
        mkc_used := fun e he => by dsimp only; rw [hUsedEq]; exact hI.mkc_used e he
      }
  · rw [hWon] at hx; simp only [↓reduceIte, support_pure, Set.mem_singleton_iff] at hx
    subst hx; exact hI

private theorem prepareAuthM5RecvOPKPure_tag_fields {S : Setup} (P : Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (msg : PreKeyMsg)
    (mst : AuthM5State S) {p : PreparedAuthM5Recv S}
    (hp : prepareAuthM5RecvOPKPure true P k j o msg mst = some p) :
    p.tag.hstDec.base = mst.hyb.base ∧ p.tag.hstDec.idealSessions = mst.hyb.idealSessions ∧
    p.hstDec = p.tag.hstDec ∧
    p.matchedSess? = mst.hyb.idealSessions.find?
      (matchIdealAuthHandshake P p.kEntry.ikAPk p.bEntry.spkPk p.opkPk? p.bEntry.pqspkPk p.msg.hdr) ∧
    p.sameEph = (match p.matchedSess? with | some s => P.pow8 p.msg.ephAPk == P.pow8 s.ephAPk | none => false) ∧
    p.dhRatchet = P.x25519 p.bEntry.spkSk p.msg.ephAPk ∧
    p.ad = firstMsgAD p.msg.hdr.ikAPk p.kEntry.ikAPk p.msg.ephAPk p.msg.pqRatchetMsg := by
  unfold prepareAuthM5RecvOPKPure at hp; dsimp only at hp
  split at hp; · cases hp
  split at hp; · cases hp
  split at hp; · cases hp
  split at hp; · cases hp
  split at hp
  · split at hp; · cases hp
    split at hp; · cases hp
    split at hp
    · cases hp
    · injection hp with hP; subst hP
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · cases hp

private theorem prepareAuthM5RecvNoOPKPure_tag_fields {S : Setup} (P : Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk) (msg : PreKeyMsg)
    (mst : AuthM5State S) {p : PreparedAuthM5Recv S}
    (hp : prepareAuthM5RecvNoOPKPure true P k j l msg mst = some p) :
    p.tag.hstDec.base = mst.hyb.base ∧ p.tag.hstDec.idealSessions = mst.hyb.idealSessions ∧
    p.hstDec = p.tag.hstDec ∧
    p.matchedSess? = mst.hyb.idealSessions.find?
      (matchIdealAuthHandshake P p.kEntry.ikAPk p.bEntry.spkPk p.opkPk? p.bEntry.pqspkPk p.msg.hdr) ∧
    p.sameEph = (match p.matchedSess? with | some s => P.pow8 p.msg.ephAPk == P.pow8 s.ephAPk | none => false) ∧
    p.dhRatchet = P.x25519 p.bEntry.spkSk p.msg.ephAPk ∧
    p.ad = firstMsgAD p.msg.hdr.ikAPk p.kEntry.ikAPk p.msg.ephAPk p.msg.pqRatchetMsg := by
  unfold prepareAuthM5RecvNoOPKPure at hp; dsimp only at hp
  split at hp; · cases hp
  split at hp; · cases hp
  split at hp; · cases hp
  split at hp; · cases hp
  split at hp
  · split at hp; · cases hp
    split at hp
    · cases hp
    · injection hp with hP; subst hP
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · cases hp

private theorem evalMkSaltCache_support_mem {S : Setup}
    (cache : List ((SessionId S × List.Vector UInt8 32) × MessageKeys))
    (sid : SessionId S) (salt : List.Vector UInt8 32)
    {r : MessageKeys × List ((SessionId S × List.Vector UInt8 32) × MessageKeys)}
    (hr : r ∈ support (evalMkSaltCache cache sid salt)) :
    ∀ e ∈ r.2, e ∈ cache ∨ e.1 = (sid, salt) := by
  unfold evalMkSaltCache at hr
  cases h : cache.find? (fun k => k.1 == (sid, salt)) with
  | some p =>
    rw [h] at hr; simp only [support_pure, Set.mem_singleton_iff] at hr
    subst hr; intro e he; exact Or.inl he
  | none =>
    rw [h] at hr; simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hr
    rcases hr with ⟨out, _, rfl⟩
    intro e he; rcases List.mem_cons.mp he with rfl | he'
    · exact Or.inr rfl
    · exact Or.inl he'

private theorem evalAuthM5RecvSchedule_g3_7_mkc_eq {S : Setup} (P : Primitives)
    (mst : AuthM5State S) (kE : PrincipalEntry) (bE : SpkBundleEntry)
    (opk? : Option Bytes) (secrets : Bytes) (msg : PreKeyMsg)
    {r : AuthM5RecvScheduleRes S}
    (hr : r ∈ support (evalAuthM5RecvSchedule .g3_7_send P mst kE bE opk? secrets msg)) :
    r.2.2.2.2 = mst.mkSaltCache := by
  unfold evalAuthM5RecvSchedule at hr
  simp only [AuthM5Stage.idealRkSend, AuthM5Stage.idealCkSend, AuthM5Stage.idealMkSend,
    AuthM5Stage.forcedNone, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hr
  cases hFind : mst.hyb.idealSessions.find?
      (matchIdealAuthHandshake P kE.ikAPk bE.spkPk opk? bE.pqspkPk msg.hdr) with
  | none =>
    rw [hFind] at hr
    simp only [MonadAttach.mem_support_bind] at hr
    rcases hr with ⟨_, _, _, _, hr⟩
    cases hSp : P.spqrInitRecv _ msg.pqRatchetMsg with
    | none => rw [hSp] at hr; simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; rfl
    | some sp =>
      rw [hSp] at hr; rcases sp with ⟨_, _⟩; dsimp only at hr
      cases hDec : P.aeadDec _ _ msg.aeadCt with
      | none => rw [hDec] at hr; simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; rfl
      | some _ => rw [hDec] at hr; simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; rfl
  | some s =>
    rw [hFind] at hr; dsimp only at hr
    cases hE : (P.pow8 msg.ephAPk == P.pow8 s.ephAPk)
    · rw [hE] at hr
      simp only [Bool.false_eq_true, ↓reduceIte, MonadAttach.mem_support_bind, pure_bind] at hr
      rcases hr with ⟨_, _, hr⟩
      cases hSp : P.spqrInitRecv _ msg.pqRatchetMsg with
      | none => rw [hSp] at hr; simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; rfl
      | some sp =>
        rw [hSp] at hr; rcases sp with ⟨_, _⟩; dsimp only at hr
        cases hDec : P.aeadDec _ _ msg.aeadCt with
        | none => rw [hDec] at hr; simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; rfl
        | some _ => rw [hDec] at hr; simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; rfl
    · rw [hE] at hr
      simp only [↓reduceIte, pure_bind] at hr
      cases hSp : P.spqrInitRecv _ msg.pqRatchetMsg with
      | none => rw [hSp] at hr; simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; rfl
      | some sp =>
        rw [hSp] at hr; rcases sp with ⟨_, _⟩; dsimp only at hr
        cases hDec : P.aeadDec _ _ msg.aeadCt with
        | none => rw [hDec] at hr; simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; rfl
        | some _ => rw [hDec] at hr; simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; rfl

private theorem evalAuthM5RecvSchedule_g3_7_mkc_clear {S : Setup} (P : Primitives)
    (mst : AuthM5State S) (hst : AuthHybridState S) (adv' : List (Bytes × Bytes))
    (kE : PrincipalEntry) (bE : SpkBundleEntry)
    (opk? : Option Bytes) (secrets : Bytes) (msg : PreKeyMsg) :
    evalAuthM5RecvSchedule .g3_7_send P
        { hyb := { hst with base := { hst.base with advKeys := adv' } },
          idealRootCache := mst.idealRootCache, mkSaltCache := [] }
        kE bE opk? secrets msg =
      (fun r => (r.1, r.2.1, r.2.2.1, r.2.2.2.1, [])) <$>
        evalAuthM5RecvSchedule .g3_7_send P { mst with hyb := hst }
          kE bE opk? secrets msg := by
  unfold evalAuthM5RecvSchedule
  dsimp only [AuthM5Stage.idealRkSend, AuthM5Stage.idealCkSend, AuthM5Stage.idealMkSend,
    AuthM5Stage.forcedNone]
  cases hst.idealSessions.find? _ with
  | none =>
    simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, map_bind]
    refine bind_congr fun dkp => bind_congr fun rkp => ?_
    cases P.spqrInitRecv dkp.1.pqrKey msg.pqRatchetMsg with
    | none => simp [map_pure]
    | some sp =>
      rcases sp with ⟨_, _⟩; dsimp only
      cases P.aeadDec _ _ msg.aeadCt <;> simp [map_pure]
  | some sess =>
    dsimp only
    cases (P.pow8 msg.ephAPk == P.pow8 sess.ephAPk)
    · simp only [Bool.false_eq_true, ↓reduceIte, map_bind, pure_bind]
      refine bind_congr fun rkp => ?_
      cases P.spqrInitRecv sess.drKey.pqrKey msg.pqRatchetMsg with
      | none => simp [map_pure]
      | some sp =>
        rcases sp with ⟨_, _⟩; dsimp only
        cases P.aeadDec _ _ msg.aeadCt <;> simp [map_pure]
    · simp only [↓reduceIte, Bool.false_eq_true, pure_bind]
      cases P.spqrInitRecv sess.drKey.pqrKey msg.pqRatchetMsg with
      | none => simp [map_pure]
      | some sp =>
        rcases sp with ⟨_, _⟩; dsimp only
        cases P.aeadDec _ _ msg.aeadCt <;> simp [map_pure]

private theorem evalAuthM5RecvScheduleMkPure_mkc_used {S : Setup} (P : Primitives) (idx : Nat)
    (mkSt : AuthM5MkState S) (p : PreparedAuthM5Recv S)
    (hMkcUsed : ∀ e ∈ mkSt.mst.mkSaltCache, mkSt.mst.hyb.base.usedSendSessions.contains e.1.1 = true)
    (hMatchUsed : ∀ s, p.matchedSess? = some s → mkSt.mst.hyb.base.usedSendSessions.contains s.sid = true)
    {schedRes : AuthM5RecvScheduleRes S}
    (hSched : schedRes ∈ support (evalAuthM5RecvScheduleMkPure P idx mkSt p)) :
    ∀ e ∈ schedRes.2.2.2.2, mkSt.mst.hyb.base.usedSendSessions.contains e.1.1 = true := by
  unfold evalAuthM5RecvScheduleMkPure at hSched
  cases hm : p.matchedSess? with
  | none =>
    rw [hm] at hSched
    have hEq := evalAuthM5RecvSchedule_g3_7_mkc_eq P _ _ _ _ _ _ hSched
    intro e he; rw [hEq] at he; exact hMkcUsed e he
  | some s =>
    rw [hm] at hSched
    have hsUsed := hMatchUsed s hm
    cases heph : p.sameEph
    · rw [heph] at hSched; simp only [Bool.false_eq_true, ↓reduceIte] at hSched
      have hEq := evalAuthM5RecvSchedule_g3_7_mkc_eq P _ _ _ _ _ _ hSched
      intro e he; rw [hEq] at he; exact hMkcUsed e he
    · rw [heph] at hSched; simp only [↓reduceIte] at hSched
      cases hSpqr : P.spqrInitRecv s.drKey.pqrKey p.msg.pqRatchetMsg with
      | none =>
        rw [hSpqr] at hSched
        simp only [support_pure, Set.mem_singleton_iff] at hSched; subst hSched; exact hMkcUsed
      | some sp =>
        rw [hSpqr] at hSched; rcases sp with ⟨_, spqrSalt?⟩; dsimp only at hSched
        simp only [MonadAttach.mem_support_bind] at hSched
        rcases hSched with ⟨mkPair, hMk, hDec⟩
        have hMkcPair : ∀ e ∈ mkPair.2, mkSt.mst.hyb.base.usedSendSessions.contains e.1.1 = true := by
          unfold evalTypeAMkPure at hMk
          cases hSl : lookupMkSlot mkSt.slotOfSid s.sid with
          | none => rw [hSl] at hMk; simp only [support_pure, Set.mem_singleton_iff] at hMk; subst hMk; exact hMkcUsed
          | some c =>
            rw [hSl] at hMk
            by_cases hLt : c < idx
            · simp only [hLt, ↓reduceIte] at hMk
              cases hSame : sameSaltKey spqrSalt? s.spqrSalt?
              · rw [hSame] at hMk; simp only [Bool.false_eq_true, ↓reduceIte] at hMk
                intro e he
                rcases evalMkSaltCache_support_mem _ _ _ hMk e he with he' | hEq
                · exact hMkcUsed e he'
                · rw [hEq]; exact hsUsed
              · rw [hSame] at hMk; simp only [↓reduceIte, support_pure, Set.mem_singleton_iff] at hMk
                subst hMk; exact hMkcUsed
            · simp only [hLt, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hMk
              subst hMk; exact hMkcUsed
        cases hDecC : P.aeadDec mkPair.1 p.ad p.msg.aeadCt <;>
          (rw [hDecC] at hDec; simp only [support_pure, Set.mem_singleton_iff] at hDec; subst hDec; exact hMkcPair)

private theorem authM5MkCutStep_sendCount_eq (S : Setup) (P : Primitives) (idx : Nat)
    (q : AuthQuery S) (mkSt : AuthM5MkState S) :
    ∀ x ∈ support (authM5MkCutStep S P idx q mkSt),
      x.2.sendCount = if isAuthSendQuery (.inr q) then mkSt.sendCount + 1 else mkSt.sendCount := by
  unfold authM5MkCutStep
  cases q with
  | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
    intro x hx; dsimp only at hx; simp only [isAuthSendQuery, ↓reduceIte]
    split at hx
    · simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; rfl
    · simp only [MonadAttach.mem_support_bind] at hx
      rcases hx with ⟨p?, _, hx⟩
      cases p? with
      | none => simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; rfl
      | some p =>
        simp only [MonadAttach.mem_support_bind] at hx
        rcases hx with ⟨ckPair, _, hx⟩
        unfold finishPreparedSendMkPure at hx
        cases hSp : P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
        | none => rw [hSp] at hx; simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; rfl
        | some sp =>
          rw [hSp] at hx; rcases sp with ⟨_, _, _⟩; dsimp only at hx
          simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
          rcases hx with ⟨_, _, rfl⟩; rfl
  | recvOPK k j o msg =>
    intro x hx; dsimp only at hx; simp only [isAuthSendQuery, ↓reduceIte]
    cases h : prepareAuthM5RecvOPKPure true P k j o msg mkSt.mst with
    | none => rw [h] at hx; simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; rfl
    | some p =>
      rw [h] at hx; simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
      rcases hx with ⟨_, _, rfl⟩; rfl
  | recvNoOPK k j l msg =>
    intro x hx; dsimp only at hx; simp only [isAuthSendQuery, ↓reduceIte]
    cases h : prepareAuthM5RecvNoOPKPure true P k j l msg mkSt.mst with
    | none => rw [h] at hx; simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; rfl
    | some p =>
      rw [h] at hx; simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
      rcases hx with ⟨_, _, rfl⟩; rfl
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
  | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
    intro x hx; simp only [isAuthSendQuery, ↓reduceIte]
    simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
    rcases hx with ⟨_, _, rfl⟩; rfl

private theorem authM5MkCutStep_preserves_valid_slot (S : Setup) (P : Primitives) (idx : Nat)
    (q : AuthQuery S) (mkSt : AuthM5MkState S)
    (hV : ValidAuthM5 S P mkSt.mst) (hI : MkSlotInv mkSt) :
    ∀ x ∈ support (authM5MkCutStep S P idx q mkSt), ValidAuthM5 S P x.2.mst ∧ MkSlotInv x.2 := by
  unfold authM5MkCutStep
  cases q with
  | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
    dsimp only; split
    · intro x hx; simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx
      exact ⟨hV, mkSlotInv_incSend hI mkSt.mst rfl rfl rfl⟩
    · intro x hx
      simp only [MonadAttach.mem_support_bind] at hx
      rcases hx with ⟨p?, hp?, hx⟩
      cases p? with
      | none =>
        simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx
        exact ⟨hV, mkSlotInv_incSend hI mkSt.mst rfl rfl rfl⟩
      | some p =>
        obtain ⟨hSid, hNotUsed⟩ := prepareAuthM5SendPure_notUsed true false P _ u bundle m0 m1 mkSt.mst hp?
        simp only [MonadAttach.mem_support_bind] at hx
        rcases hx with ⟨ckPair, _, hx⟩
        unfold finishPreparedSendMkPure at hx
        cases hSpqr : P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
        | none =>
          rw [hSpqr] at hx
          simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx
          exact ⟨hV.withCaches _ _ _ _, mkSlotInv_incSend hI _ rfl rfl rfl⟩
        | some sp =>
          rw [hSpqr] at hx
          rcases sp with ⟨_, spqrSalt?, pqRatchetMsg⟩; dsimp only at hx
          simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
          rcases hx with ⟨mk, _, rfl⟩
          have hIs : IsSendSessionId S p.sid := by rw [hSid]; exact trivial
          have hNU : mkSt.mst.hyb.base.usedSendSessions.contains p.sid = false := by
            rw [hSid]; exact hNotUsed
          constructor
          · rw [finishAuthM5SendNoP_eq P]
            exact hV.finishSend p.sid hIs hNU p.uEntry p.peerPrincipal? p.isFreshPeer p.isIdealSend
              p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt p.ephASk p.ephAPk p.spkHon p.opkHon
              p.pqspkHon p.drKey p.rk1 p.ck1_0 ckPair.1 ckPair.2 spqrSalt? pqRatchetMsg mk _ _
              p.msgPlain p.roCache' p.rootRoCache'
          · exact mkSlotInv_finishSend hI p hNU ckPair.1 ckPair.2 spqrSalt? pqRatchetMsg mk _ _
  | recvOPK k j o msg =>
    dsimp only
    cases hp : prepareAuthM5RecvOPKPure true P k j o msg mkSt.mst with
    | none => intro x hx; simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨hV, hI⟩
    | some p =>
      obtain ⟨hTag, hVP⟩ := prepareAuthM5RecvOPKPure_valid true P k j o msg mkSt.mst hV hp
      obtain ⟨hBase, hIdeal, _, hMatch, _, _, _⟩ := prepareAuthM5RecvOPKPure_tag_fields P k j o msg mkSt.mst hp
      intro x hx; simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
      rcases hx with ⟨schedRes, hSched, rfl⟩
      exact ⟨authM5RecvTag_finishPure_preserves_valid true P p.tag schedRes (hTag ▸ hVP),
        mkSlotInv_recvFinish hI P p.tag schedRes (by rw [hBase]) hIdeal
          (evalAuthM5RecvScheduleMkPure_mkc_used P idx mkSt p hI.mkc_used
            (fun s hm => hI.ideal_used s (List.mem_of_find?_eq_some (hm ▸ hMatch).symm)) hSched)⟩
  | recvNoOPK k j l msg =>
    dsimp only
    cases hp : prepareAuthM5RecvNoOPKPure true P k j l msg mkSt.mst with
    | none => intro x hx; simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨hV, hI⟩
    | some p =>
      obtain ⟨hTag, hVP⟩ := prepareAuthM5RecvNoOPKPure_valid true P k j l msg mkSt.mst hV hp
      obtain ⟨hBase, hIdeal, _, hMatch, _, _, _⟩ := prepareAuthM5RecvNoOPKPure_tag_fields P k j l msg mkSt.mst hp
      intro x hx; simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
      rcases hx with ⟨schedRes, hSched, rfl⟩
      exact ⟨authM5RecvTag_finishPure_preserves_valid true P p.tag schedRes (hTag ▸ hVP),
        mkSlotInv_recvFinish hI P p.tag schedRes (by rw [hBase]) hIdeal
          (evalAuthM5RecvScheduleMkPure_mkc_used P idx mkSt p hI.mkc_used
            (fun s hm => hI.ideal_used s (List.mem_of_find?_eq_some (hm ▸ hMatch).symm)) hSched)⟩
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
  | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
    dsimp only
    intro x hx
    simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
    rcases hx with ⟨y, hy, rfl⟩
    exact ⟨authM5Step_other_preserves_valid .g3_7_send true P _ mkSt.mst
        ⟨by simp [isAuthSendQuery], by simp [isAuthRecvQuery]⟩ hV y hy,
      mkSlotInv_other hI _ ⟨by simp [isAuthSendQuery], by simp [isAuthRecvQuery]⟩ y hy⟩

/-! ## Cutoff endpoints (`idx = 0` equals `.g3_7_send`; `idx = N_send_tot` equals `.g3_8_send`) -/

private theorem authM5Step_recvOPK_eq_prepared (stage : AuthM5Stage) {S : Setup} (P : Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (msg : PreKeyMsg) (mst : AuthM5State S) :
    authM5Step stage true S P (.recvOPK k j o msg) mst =
      match prepareAuthM5RecvOPKPure true P k j o msg mst with
      | none => pure (.noneResp, mst)
      | some p =>
        evalAuthM5RecvSchedule stage P { mst with hyb := p.hstDec }
            p.kEntry p.bEntry p.opkPk? p.secrets p.msg >>= fun r =>
          pure (p.tag.finishPure true P r) := by
  unfold authM5Step prepareAuthM5RecvOPKPure; dsimp only
  split; · rfl
  split; · rfl
  split; · rfl
  split; · rfl
  cases mst.hyb.base.principals.find? (fun (idx, _) => idx == k.val) with
  | none => rfl
  | some pk =>
    cases mst.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
    | none => rfl
    | some pb =>
      cases mst.hyb.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with
      | none => rfl
      | some po =>
        dsimp only
        split; · rfl
        split; · rfl
        cases P.kemDecaps pb.2.pqspkSk msg.hdr.kemCt with
        | none => rfl
        | some ss => rfl

private theorem authM5Step_recvNoOPK_eq_prepared (stage : AuthM5Stage) {S : Setup} (P : Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk) (msg : PreKeyMsg) (mst : AuthM5State S) :
    authM5Step stage true S P (.recvNoOPK k j l msg) mst =
      match prepareAuthM5RecvNoOPKPure true P k j l msg mst with
      | none => pure (.noneResp, mst)
      | some p =>
        evalAuthM5RecvSchedule stage P { mst with hyb := p.hstDec }
            p.kEntry p.bEntry p.opkPk? p.secrets p.msg >>= fun r =>
          pure (p.tag.finishPure true P r) := by
  unfold authM5Step prepareAuthM5RecvNoOPKPure; dsimp only
  split; · rfl
  split; · rfl
  split; · rfl
  split; · rfl
  cases mst.hyb.base.principals.find? (fun (idx, _) => idx == k.val) with
  | none => rfl
  | some pk =>
    cases mst.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
    | none => rfl
    | some pb =>
      dsimp only
      split; · rfl
      cases P.kemDecaps pb.2.pqspkSk msg.hdr.kemCt with
      | none => rfl
      | some ss => rfl

private theorem authM5SendStep_eq_prepare_g3_7_8 (stage : AuthM5Stage) (S : Setup) (P : Primitives)
    (cut : Nat) (mkSt : AuthM5MkState S) (sid : SessionId S) (u : Fin S.N_id)
    (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (hNotWon : (true && mkSt.mst.hyb.base.hasWonAuth) = false)
    (hRk : stage.idealRkSend = true) (hCk : stage.idealCkSend = true)
    (hAead : stage.idealFreshAead = false)
    (hCut : stage.idealMkSend = decide (mkSt.sendCount < cut)) :
    authM5SendStep stage S P sid u bundle m0 m1 mkSt.mst =
      Prod.map id AuthM5MkState.mst <$> (
        prepareAuthM5SendPure true false P sid u bundle m0 m1 mkSt.mst >>= fun p? =>
          match p? with
          | none => pure (.noneResp, { mkSt with sendCount := mkSt.sendCount + 1 })
          | some p =>
            sampleCkG3_7Pure P p.isIdealSend p.ck1_0 >>= fun ckPair =>
              finishPreparedSendMkPure P cut mkSt.sendCount p ckPair.1 ckPair.2 mkSt) := by
  unfold authM5SendStep prepareAuthM5SendPure
  simp only [hAead, hRk, hCk, hNotWon, Bool.false_eq_true, ↓reduceIte, Bool.and_true]
  cases (m0.length != m1.length)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases mkSt.mst.hyb.base.usedSendSessions.contains sid
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases mkSt.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
      | none => simp [map_pure]
      | some up =>
        rcases up with ⟨_, uEntry⟩; dsimp only
        cases hPeer : findHonestPrincipal P mkSt.mst.hyb.base.principals bundle.ikB with
        | none =>
          dsimp only
          cases (!false && (m0 != m1))
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases koskBundleOk P mkSt.mst.hyb.base.principals mkSt.mst.hyb.base.spkBundles
                mkSt.mst.hyb.base.opkEntries mkSt.mst.hyb.base.advKeys bundle
            · simp [map_pure]
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              rw [map_bind, bind_assoc]; refine bind_congr fun ekASk => ?_
              rw [bind_assoc]; refine bind_congr fun kemCoins => ?_
              rw [bind_assoc]; refine bind_congr fun ephASk => ?_
              rw [bind_assoc]; refine bind_congr fun spqrCoins => ?_
              cases (P.sigVerify (resolveSigPk P mkSt.mst.hyb.base.principals bundle.ikB)
                    (encodeEC bundle.spkB) bundle.spkSig &&
                  P.sigVerify (resolveSigPk P mkSt.mst.hyb.base.principals bundle.ikB)
                    (encodeKEM bundle.pqspkB) bundle.pqspkSig)
              · simp [map_pure]
              · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                cases P.kemEncaps bundle.pqspkB kemCoins with
                | none => simp [map_pure]
                | some km =>
                  rcases km with ⟨ss, kemCt⟩; dsimp only
                  simp only [Option.isSome_none, Bool.false_and, Bool.false_or, Bool.false_eq_true,
                    ↓reduceIte, sampleSendDrKeyPure, sampleSendRkPure, sampleCkG3_7Pure,
                    bind_assoc, pure_bind]
                  refine bind_congr fun dkp => ?_
                  refine bind_congr fun rkp => ?_
                  unfold finishPreparedSendMkPure sampleMkSendPure; dsimp only
                  cases P.spqrInitSend dkp.1.pqrKey spqrCoins with
                  | none => simp [map_pure]
                  | some sp =>
                    rcases sp with ⟨_, _, _⟩
                    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, pure_bind, map_pure]
                    rfl
          · simp [map_pure]
        | some pe =>
          rcases pe with ⟨fst, pEntry⟩; dsimp only
          cases (!!pEntry.corrupted && (m0 != m1))
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases koskBundleOk P mkSt.mst.hyb.base.principals mkSt.mst.hyb.base.spkBundles
                mkSt.mst.hyb.base.opkEntries mkSt.mst.hyb.base.advKeys bundle
            · simp [map_pure]
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              rw [map_bind, bind_assoc]; refine bind_congr fun ekASk => ?_
              rw [bind_assoc]; refine bind_congr fun kemCoins => ?_
              rw [bind_assoc]; refine bind_congr fun ephASk => ?_
              rw [bind_assoc]; refine bind_congr fun spqrCoins => ?_
              cases (P.sigVerify (resolveSigPk P mkSt.mst.hyb.base.principals bundle.ikB)
                    (encodeEC bundle.spkB) bundle.spkSig &&
                  P.sigVerify (resolveSigPk P mkSt.mst.hyb.base.principals bundle.ikB)
                    (encodeKEM bundle.pqspkB) bundle.pqspkSig)
              · simp [map_pure]
              · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                cases P.kemEncaps bundle.pqspkB kemCoins with
                | none => simp [map_pure]
                | some km =>
                  rcases km with ⟨ss, kemCt⟩; dsimp only
                  cases (!pEntry.corrupted || ((some (fst, pEntry)).isSome &&
                    checkBundleSpkHonIdeal P mkSt.mst.hyb.base.principals mkSt.mst.hyb.base.spkBundles bundle &&
                    (checkBundleProvenanceExact P mkSt.mst.hyb.base.principals mkSt.mst.hyb.base.spkBundles
                      mkSt.mst.hyb.base.opkEntries bundle).2.2))
                  · simp only [Bool.false_eq_true, ↓reduceIte, sampleSendDrKeyPure, sampleSendRkPure,
                      sampleCkG3_7Pure, bind_assoc, pure_bind]
                    refine bind_congr fun dkp => ?_
                    refine bind_congr fun rkp => ?_
                    unfold finishPreparedSendMkPure sampleMkSendPure; dsimp only
                    cases P.spqrInitSend dkp.1.pqrKey spqrCoins with
                    | none => simp [map_pure]
                    | some sp =>
                      rcases sp with ⟨_, _, _⟩
                      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, pure_bind, map_pure]
                      rfl
                  · simp only [↓reduceIte, sampleSendDrKeyPure, sampleSendRkPure,
                      sampleCkG3_7Pure, map_bind, bind_assoc, pure_bind]
                    refine bind_congr fun dk => ?_
                    refine bind_congr fun r => ?_
                    refine bind_congr fun c => ?_
                    refine bind_congr fun ms => ?_
                    refine bind_congr fun cn => ?_
                    unfold finishPreparedSendMkPure sampleMkSendPure; dsimp only
                    cases P.spqrInitSend dk.pqrKey spqrCoins with
                    | none => simp [map_pure]
                    | some sp =>
                      rcases sp with ⟨_, _, _⟩
                      rw [hCut]
                      by_cases hLt : mkSt.sendCount < cut
                      · simp only [hLt, Bool.true_and, ↓reduceIte, map_bind, map_pure]
                        rfl
                      · simp only [hLt, ↓reduceIte]
                        rfl
          · simp [map_pure]
    · simp [map_pure]
  · simp [map_pure]

private theorem prepareAuthM5RecvOPKPure_cache_mkc {S : Setup} (P : Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (msg : PreKeyMsg)
    (mst : AuthM5State S) (mkc' : List ((SessionId S × List.Vector UInt8 32) × MessageKeys)) :
    prepareAuthM5RecvOPKPure true P k j o msg { (cacheAuthAdvKeysM5 P mst) with mkSaltCache := mkc' } =
      (prepareAuthM5RecvOPKPure true P k j o msg mst).map (fun p =>
        { p with
          hstDec := { p.hstDec with base := { p.hstDec.base with
            advKeys := p.hstDec.base.advKeys.map (fun (_, pk) => (P.pow8 pk, pk)) } }
          tag := p.tag.mapHst (fun h => { h with base := { h.base with
            advKeys := h.base.advKeys.map (fun (_, pk) => (P.pow8 pk, pk)) } }) }) := by
  unfold prepareAuthM5RecvOPKPure cacheAuthAdvKeysM5; dsimp only
  rw [koskSenderOk_cacheM5]
  split; · rfl
  split; · rfl
  split; · rfl
  split; · rfl
  cases mst.hyb.base.principals.find? (fun (i, _) => i == k.val) with
  | none => rfl
  | some _ =>
    cases mst.hyb.base.spkBundles.find? (fun (i, _) => i == (k.val, j.val)) with
    | none => rfl
    | some pb =>
      cases mst.hyb.base.opkEntries.find? (fun (i, _) => i == (k.val, j.val, o.val)) with
      | none => rfl
      | some _ =>
        dsimp only
        split; · rfl
        split; · rfl
        cases P.kemDecaps pb.2.pqspkSk msg.hdr.kemCt <;> rfl

private theorem prepareAuthM5RecvNoOPKPure_cache_mkc {S : Setup} (P : Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk) (msg : PreKeyMsg)
    (mst : AuthM5State S) (mkc' : List ((SessionId S × List.Vector UInt8 32) × MessageKeys)) :
    prepareAuthM5RecvNoOPKPure true P k j l msg { (cacheAuthAdvKeysM5 P mst) with mkSaltCache := mkc' } =
      (prepareAuthM5RecvNoOPKPure true P k j l msg mst).map (fun p =>
        { p with
          hstDec := { p.hstDec with base := { p.hstDec.base with
            advKeys := p.hstDec.base.advKeys.map (fun (_, pk) => (P.pow8 pk, pk)) } }
          tag := p.tag.mapHst (fun h => { h with base := { h.base with
            advKeys := h.base.advKeys.map (fun (_, pk) => (P.pow8 pk, pk)) } }) }) := by
  unfold prepareAuthM5RecvNoOPKPure cacheAuthAdvKeysM5; dsimp only
  rw [koskSenderOk_cacheM5]
  split; · rfl
  split; · rfl
  split; · rfl
  split; · rfl
  cases mst.hyb.base.principals.find? (fun (i, _) => i == k.val) with
  | none => rfl
  | some _ =>
    cases mst.hyb.base.spkBundles.find? (fun (i, _) => i == (k.val, j.val)) with
    | none => rfl
    | some pb =>
      dsimp only
      split; · rfl
      cases P.kemDecaps pb.2.pqspkSk msg.hdr.kemCt <;> rfl

private theorem authM5MkCutStep_won_eq (stage : AuthM5Stage) {S : Setup} (P : Primitives) (idx : Nat)
    (gq : AuthQuery S) (mkSt : AuthM5MkState S) (hWon : (true && mkSt.mst.hyb.base.hasWonAuth) = true) :
    authM5Step stage true S P gq mkSt.mst =
      Prod.map id AuthM5MkState.mst <$> authM5MkCutStep S P idx gq mkSt := by
  unfold authM5Step authM5MkCutStep
  cases gq with
  | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ =>
    simp only [hWon, ↓reduceIte]; split
    · simp [map_pure]
    · unfold prepareAuthM5SendPure; simp only [hWon, ↓reduceIte, pure_bind, map_pure, Prod.map, id_eq]
  | recvOPK _ _ _ _ => unfold prepareAuthM5RecvOPKPure; simp only [hWon, ↓reduceIte, map_pure, Prod.map, id_eq]
  | recvNoOPK _ _ _ _ => unfold prepareAuthM5RecvNoOPKPure; simp only [hWon, ↓reduceIte, map_pure, Prod.map, id_eq]
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
  | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
    simp only [authM5Step, hWon, ↓reduceIte, pure_bind, map_pure, Prod.map, id_eq]

private theorem authM5MkCutExp_zero_eq_g3_7 (S : Setup) (P : Primitives) (A : AuthAdversary S) :
    authM5MkCutExp S P 0 A = authM5Exp .g3_7_send S P A := by
  unfold authM5MkCutExp authM5Exp authM5ExpWith
  refine bind_congr fun secb => ?_
  symm
  refine simulateQ_proj_inv_obs_m5 (fun s : AuthM5MkState S => s.mst)
    (fun _ => True)
    (authM5MkCutImpl S P 0) (pqxdhAuthM5Impl1Key .g3_7_send true S P)
    (fun gq mkSt _ => ?_) A.run (AuthM5MkState.empty S secb) trivial
    (fun x => finalizeAuthM5 S P true secb x.1 x.2.mst)
    (fun x => finalizeAuthM5 S P true secb x.1 x.2)
    (fun _ _ => rfl)
  refine ⟨?_, fun _ _ => trivial⟩
  change authM5Step .g3_7_send true S P gq mkSt.mst =
    Prod.map id AuthM5MkState.mst <$> authM5MkCutStep S P 0 gq mkSt
  have hSendEq : ∀ (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
      (hNotWon : (true && mkSt.mst.hyb.base.hasWonAuth) = false),
      authM5SendStep .g3_7_send S P sid u bundle m0 m1 mkSt.mst =
        Prod.map id AuthM5MkState.mst <$> (
          prepareAuthM5SendPure true false P sid u bundle m0 m1 mkSt.mst >>= fun p? =>
            match p? with
            | none => pure (.noneResp, { mkSt with sendCount := mkSt.sendCount + 1 })
            | some p =>
              sampleCkG3_7Pure P p.isIdealSend p.ck1_0 >>= fun ckPair =>
                finishPreparedSendMkPure P 0 mkSt.sendCount p ckPair.1 ckPair.2 mkSt) :=
    fun sid u bundle m0 m1 hNotWon =>
      authM5SendStep_eq_prepare_g3_7_8 .g3_7_send S P 0 mkSt sid u bundle m0 m1 hNotWon rfl rfl rfl
        (by simp [AuthM5Stage.idealMkSend])
  have hRecvZero : ∀ (p : PreparedAuthM5Recv S),
      p.matchedSess? = mkSt.mst.hyb.idealSessions.find?
        (matchIdealAuthHandshake P p.kEntry.ikAPk p.bEntry.spkPk p.opkPk? p.bEntry.pqspkPk p.msg.hdr) →
      p.sameEph = (match p.matchedSess? with | some s => P.pow8 p.msg.ephAPk == P.pow8 s.ephAPk | none => false) →
      p.dhRatchet = P.x25519 p.bEntry.spkSk p.msg.ephAPk →
      p.ad = firstMsgAD p.msg.hdr.ikAPk p.kEntry.ikAPk p.msg.ephAPk p.msg.pqRatchetMsg →
      p.hstDec.base = mkSt.mst.hyb.base →
      p.hstDec.idealSessions = mkSt.mst.hyb.idealSessions →
      evalAuthM5RecvSchedule .g3_7_send P { mkSt.mst with hyb := p.hstDec }
          p.kEntry p.bEntry p.opkPk? p.secrets p.msg =
        evalAuthM5RecvScheduleMkPure P 0 mkSt p := by
    intro p hMatch hSameEph hDhR hAd hBase hIdeal
    unfold evalAuthM5RecvScheduleMkPure
    cases hm : p.matchedSess? with
    | none => rfl
    | some s =>
      rw [hm] at hSameEph; dsimp only at hSameEph; rw [hSameEph]; clear hSameEph
      cases hE : (P.pow8 p.msg.ephAPk == P.pow8 s.ephAPk)
      · simp only [Bool.false_eq_true, ↓reduceIte]
      · simp only [↓reduceIte]
        unfold evalAuthM5RecvSchedule
        dsimp only [AuthM5Stage.idealRkSend, AuthM5Stage.idealCkSend, AuthM5Stage.idealMkSend,
          AuthM5Stage.forcedNone]
        rw [hBase, hIdeal, ← hMatch, hm, ← hAd]
        dsimp only
        simp only [hE, ↓reduceIte, Bool.false_eq_true, pure_bind]
        cases P.spqrInitRecv s.drKey.pqrKey p.msg.pqRatchetMsg with
        | none => rfl
        | some sp =>
          rcases sp with ⟨_, spqrSalt?⟩; dsimp only
          unfold evalTypeAMkPure
          cases lookupMkSlot mkSt.slotOfSid s.sid with
          | none => simp only [pure_bind]; rfl
          | some c => simp only [Nat.not_lt_zero, ↓reduceIte, pure_bind]; rfl
  cases hWon : (true && mkSt.mst.hyb.base.hasWonAuth)
  · cases gq with
    | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
      unfold authM5Step authM5MkCutStep
      simp only [hWon, Bool.false_eq_true, ↓reduceIte]
      split
      · simp [map_pure]
      · exact hSendEq _ u bundle m0 m1 hWon
    | recvOPK k j o msg =>
      rw [authM5Step_recvOPK_eq_prepared]
      unfold authM5MkCutStep; dsimp only
      cases hp : prepareAuthM5RecvOPKPure true P k j o msg mkSt.mst with
      | none => simp [map_pure]
      | some p =>
        dsimp only
        obtain ⟨hBase, hIdeal, hHst, hMatch, hSameEph, hDhR, hAd⟩ :=
          prepareAuthM5RecvOPKPure_tag_fields P k j o msg mkSt.mst hp
        rw [hRecvZero p hMatch hSameEph hDhR hAd (hHst ▸ hBase) (hHst ▸ hIdeal), map_bind]
        refine bind_congr fun r => by simp [map_pure]
    | recvNoOPK k j l msg =>
      rw [authM5Step_recvNoOPK_eq_prepared]
      unfold authM5MkCutStep; dsimp only
      cases hp : prepareAuthM5RecvNoOPKPure true P k j l msg mkSt.mst with
      | none => simp [map_pure]
      | some p =>
        dsimp only
        obtain ⟨hBase, hIdeal, hHst, hMatch, hSameEph, hDhR, hAd⟩ :=
          prepareAuthM5RecvNoOPKPure_tag_fields P k j l msg mkSt.mst hp
        rw [hRecvZero p hMatch hSameEph hDhR hAd (hHst ▸ hBase) (hHst ▸ hIdeal), map_bind]
        refine bind_congr fun r => by simp [map_pure]
    | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
    | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
      unfold authM5MkCutStep
      simp only [authM5Step, hWon, Bool.false_eq_true, ↓reduceIte, map_bind,
        map_pure, Prod.map, id_eq, Prod.mk.eta, bind_pure]
  · exact authM5MkCutStep_won_eq .g3_7_send P 0 gq mkSt hWon

private theorem authM5MkCutExp_end_eq_g3_8 (S : Setup) (P : Primitives) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    authM5MkCutExp S P S.N_send_tot A.1 = authM5Exp .g3_8_send S P A.1 := by
  unfold authM5MkCutExp authM5Exp authM5ExpWith
  refine bind_congr fun secb => ?_
  symm
  refine simulateQ_proj_bound_obs_m5 isAuthSendQuery
    (fun s : AuthM5MkState S => s.mst)
    (fun k s => s.sendCount + k ≤ S.N_send_tot ∧ ValidAuthM5 S P s.mst ∧ MkSlotInv s)
    (authM5MkCutImpl S P S.N_send_tot)
    (pqxdhAuthM5Impl1Key .g3_8_send true S P)
    (fun hLe hI => ⟨by omega, hI.2.1, hI.2.2⟩)
    (fun gq k mkSt hInv hPos => ?_)
    A.1.run S.N_send_tot A.2.2.1 (AuthM5MkState.empty S secb)
    ⟨by simp [AuthM5MkState.empty], validAuthM5_empty S P secb, mkSlotInv_empty S secb⟩
    (fun x => finalizeAuthM5 S P true secb x.1 x.2.mst)
    (fun x => finalizeAuthM5 S P true secb x.1 x.2)
    (fun _ _ _ => rfl)
  obtain ⟨hCntLe, hV, hSlot⟩ := hInv
  have hSupp : ∀ x ∈ support (authM5MkCutStep S P S.N_send_tot gq mkSt),
      x.2.sendCount + (if isAuthSendQuery (.inr gq) then k - 1 else k) ≤ S.N_send_tot ∧
      ValidAuthM5 S P x.2.mst ∧ MkSlotInv x.2 := by
    intro x hx
    obtain ⟨hVx, hIx⟩ := authM5MkCutStep_preserves_valid_slot S P S.N_send_tot gq mkSt hV hSlot x hx
    have hEq := authM5MkCutStep_sendCount_eq S P S.N_send_tot gq mkSt x hx
    refine ⟨?_, hVx, hIx⟩
    by_cases hs : isAuthSendQuery (.inr gq)
    · have hKPos := hPos hs; simp only [hs, ↓reduceIte] at hEq ⊢; omega
    · simp only [hs, ↓reduceIte] at hEq ⊢; omega
  refine ⟨?_, hSupp⟩
  change authM5Step .g3_8_send true S P gq mkSt.mst =
    Prod.map id AuthM5MkState.mst <$> authM5MkCutStep S P S.N_send_tot gq mkSt
  have hSendEq : ∀ (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
      (hNotWon : (true && mkSt.mst.hyb.base.hasWonAuth) = false) (hLt : mkSt.sendCount < S.N_send_tot),
      authM5SendStep .g3_8_send S P sid u bundle m0 m1 mkSt.mst =
        Prod.map id AuthM5MkState.mst <$> (
          prepareAuthM5SendPure true false P sid u bundle m0 m1 mkSt.mst >>= fun p? =>
            match p? with
            | none => pure (.noneResp, { mkSt with sendCount := mkSt.sendCount + 1 })
            | some p =>
              sampleCkG3_7Pure P p.isIdealSend p.ck1_0 >>= fun ckPair =>
                finishPreparedSendMkPure P S.N_send_tot mkSt.sendCount p ckPair.1 ckPair.2 mkSt) :=
    fun sid u bundle m0 m1 hNotWon hLt =>
      authM5SendStep_eq_prepare_g3_7_8 .g3_8_send S P S.N_send_tot mkSt sid u bundle m0 m1
        hNotWon rfl rfl rfl (by simp [AuthM5Stage.idealMkSend, hLt])
  have hRecvEnd : ∀ (p : PreparedAuthM5Recv S),
      p.matchedSess? = mkSt.mst.hyb.idealSessions.find?
        (matchIdealAuthHandshake P p.kEntry.ikAPk p.bEntry.spkPk p.opkPk? p.bEntry.pqspkPk p.msg.hdr) →
      p.sameEph = (match p.matchedSess? with | some s => P.pow8 p.msg.ephAPk == P.pow8 s.ephAPk | none => false) →
      p.dhRatchet = P.x25519 p.bEntry.spkSk p.msg.ephAPk →
      p.ad = firstMsgAD p.msg.hdr.ikAPk p.kEntry.ikAPk p.msg.ephAPk p.msg.pqRatchetMsg →
      p.hstDec.base = mkSt.mst.hyb.base →
      p.hstDec.idealSessions = mkSt.mst.hyb.idealSessions →
      evalAuthM5RecvSchedule .g3_8_send P { mkSt.mst with hyb := p.hstDec }
          p.kEntry p.bEntry p.opkPk? p.secrets p.msg =
        evalAuthM5RecvScheduleMkPure P S.N_send_tot mkSt p := by
    intro p hMatch hSameEph hDhR hAd hBase hIdeal
    unfold evalAuthM5RecvScheduleMkPure
    cases hm : p.matchedSess? with
    | none =>
      unfold evalAuthM5RecvSchedule
      simp only [AuthM5Stage.idealRkSend, AuthM5Stage.idealCkSend, AuthM5Stage.idealMkSend,
        AuthM5Stage.forcedNone, Bool.and_false, ↓reduceIte, Bool.false_eq_true]
      rw [hIdeal, ← hMatch, hm]
    | some s =>
      rw [hm] at hSameEph hMatch; dsimp only at hSameEph; rw [hSameEph]; clear hSameEph
      have hsMem : s ∈ mkSt.mst.hyb.idealSessions := List.mem_of_find?_eq_some hMatch.symm
      obtain ⟨c, hcSlot, hcLt⟩ := hSlot.ideal_has_slot s hsMem
      have hcLtN : c < S.N_send_tot := by omega
      cases hE : (P.pow8 p.msg.ephAPk == P.pow8 s.ephAPk)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        unfold evalAuthM5RecvSchedule
        simp only [AuthM5Stage.idealRkSend, AuthM5Stage.idealCkSend, AuthM5Stage.idealMkSend,
          AuthM5Stage.forcedNone, ↓reduceIte, Bool.false_eq_true]
        rw [hIdeal, ← hMatch]; dsimp only; simp only [hE, Bool.false_eq_true, ↓reduceIte]
      · simp only [↓reduceIte]
        unfold evalAuthM5RecvSchedule
        simp only [AuthM5Stage.idealRkSend, AuthM5Stage.idealCkSend, AuthM5Stage.idealMkSend,
          AuthM5Stage.forcedNone, ↓reduceIte, Bool.false_eq_true]
        rw [hBase, hIdeal, ← hMatch, ← hAd]
        dsimp only
        simp only [hE, ↓reduceIte, pure_bind]
        cases P.spqrInitRecv s.drKey.pqrKey p.msg.pqRatchetMsg with
        | none => rfl
        | some sp =>
          rcases sp with ⟨_, spqrSalt?⟩; dsimp only
          unfold evalTypeAMkPure
          rw [hcSlot]; simp only [hcLtN, ↓reduceIte]
          cases sameSaltKey spqrSalt? s.spqrSalt? <;> simp only [↓reduceIte, Bool.false_eq_true, pure_bind] <;> rfl
  cases hWon : (true && mkSt.mst.hyb.base.hasWonAuth)
  · cases gq with
    | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
      have hKPos : 0 < k := hPos trivial
      have hLt : mkSt.sendCount < S.N_send_tot := by omega
      unfold authM5Step authM5MkCutStep
      simp only [hWon, Bool.false_eq_true, ↓reduceIte]
      split
      · simp [map_pure]
      · exact hSendEq _ u bundle m0 m1 hWon hLt
    | recvOPK k j o msg =>
      rw [authM5Step_recvOPK_eq_prepared]
      unfold authM5MkCutStep; dsimp only
      cases hp : prepareAuthM5RecvOPKPure true P k j o msg mkSt.mst with
      | none => simp [map_pure]
      | some p =>
        dsimp only
        obtain ⟨hBase, hIdeal, hHst, hMatch, hSameEph, hDhR, hAd⟩ :=
          prepareAuthM5RecvOPKPure_tag_fields P k j o msg mkSt.mst hp
        rw [hRecvEnd p hMatch hSameEph hDhR hAd (hHst ▸ hBase) (hHst ▸ hIdeal), map_bind]
        refine bind_congr fun r => by simp [map_pure]
    | recvNoOPK k j l msg =>
      rw [authM5Step_recvNoOPK_eq_prepared]
      unfold authM5MkCutStep; dsimp only
      cases hp : prepareAuthM5RecvNoOPKPure true P k j l msg mkSt.mst with
      | none => simp [map_pure]
      | some p =>
        dsimp only
        obtain ⟨hBase, hIdeal, hHst, hMatch, hSameEph, hDhR, hAd⟩ :=
          prepareAuthM5RecvNoOPKPure_tag_fields P k j l msg mkSt.mst hp
        rw [hRecvEnd p hMatch hSameEph hDhR hAd (hHst ▸ hBase) (hHst ▸ hIdeal), map_bind]
        refine bind_congr fun r => by simp [map_pure]
    | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
    | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
      unfold authM5MkCutStep
      simp only [authM5Step, hWon, Bool.false_eq_true, ↓reduceIte, map_bind,
        map_pure, Prod.map, id_eq, Prod.mk.eta, bind_pure]
  · exact authM5MkCutStep_won_eq .g3_8_send P S.N_send_tot gq mkSt hWon

/-! ## Real-oracle branch (`b = true`): equals `authM5MkCutExp idx` -/

/-- Pure `ProbComp` step identical to `authM5MkCutStep idx`, except that at `sendCount = idx` on an
    ideal send it uses the injected `mkSeedChal` (storing `mkSeedChal` in `s.mkSeed`) while still
    drawing and discarding the dummy `sampleBytes32`. -/
private def authM5MkEagerRealStep (S : Setup) (P : Primitives) (idx : Nat) (mkSeedChal : Bytes)
    (q : AuthQuery S) (mkSt : AuthM5MkState S) : ProbComp (AuthResponse × AuthM5MkState S) :=
  match q with
  | .sendOPK u i bundle m0 m1 =>
    let mkSt' := { mkSt with sendCount := mkSt.sendCount + 1 }
    if bundle.opkB?.isNone then pure (.noneResp, mkSt')
    else
      prepareAuthM5SendPure true false P (.sendOPK u i) u bundle m0 m1 mkSt.mst >>= fun p? =>
        match p? with
        | none => pure (.noneResp, mkSt')
        | some p =>
          sampleCkG3_7Pure P p.isIdealSend p.ck1_0 >>= fun ckPair =>
            let effSeed := if p.isIdealSend && (mkSt.sendCount == idx) then mkSeedChal else ckPair.1
            finishPreparedSendMkPure P idx mkSt.sendCount p effSeed ckPair.2 mkSt
  | .sendNoOPK u i bundle m0 m1 =>
    let mkSt' := { mkSt with sendCount := mkSt.sendCount + 1 }
    if bundle.opkB?.isSome then pure (.noneResp, mkSt')
    else
      prepareAuthM5SendPure true false P (.sendNoOPK u i) u bundle m0 m1 mkSt.mst >>= fun p? =>
        match p? with
        | none => pure (.noneResp, mkSt')
        | some p =>
          sampleCkG3_7Pure P p.isIdealSend p.ck1_0 >>= fun ckPair =>
            let effSeed := if p.isIdealSend && (mkSt.sendCount == idx) then mkSeedChal else ckPair.1
            finishPreparedSendMkPure P idx mkSt.sendCount p effSeed ckPair.2 mkSt
  | .recvOPK _ _ _ _ | .recvNoOPK _ _ _ _
  | .initPrin _ | .corruptIK _ | .genSPK _ _ | .genOPK _ _ _ | .registerKey _
  | .roQuery _ | .roRootQuery _ _ | .revealDhSecrets =>
    authM5MkCutStep S P idx q mkSt

private theorem authM5MkEagerRealStep_sendCount_eq (S : Setup) (P : Primitives) (idx : Nat)
    (mkSeedChal : Bytes) (q : AuthQuery S) (mkSt : AuthM5MkState S) :
    ∀ x ∈ support (authM5MkEagerRealStep S P idx mkSeedChal q mkSt),
      x.2.sendCount = if isAuthSendQuery (.inr q) then mkSt.sendCount + 1 else mkSt.sendCount := by
  unfold authM5MkEagerRealStep
  cases q with
  | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
    intro x hx; dsimp only at hx; simp only [isAuthSendQuery, ↓reduceIte]
    split at hx
    · simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; rfl
    · simp only [MonadAttach.mem_support_bind] at hx
      rcases hx with ⟨p?, _, hx⟩
      cases p? with
      | none => simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; rfl
      | some p =>
        simp only [MonadAttach.mem_support_bind] at hx
        rcases hx with ⟨ckPair, _, hx⟩
        unfold finishPreparedSendMkPure at hx
        cases hSp : P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
        | none => rw [hSp] at hx; simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; rfl
        | some sp =>
          rw [hSp] at hx; rcases sp with ⟨_, _, _⟩; dsimp only at hx
          simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
          rcases hx with ⟨_, _, rfl⟩; rfl
  | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ | initPrin _ | corruptIK _ | genSPK _ _
  | genOPK _ _ _ | registerKey _ | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
    exact authM5MkCutStep_sendCount_eq S P idx _ mkSt

/-- Replaces `s.mkSeed` by `mkSeedChal` on the unique ideal session at slot `idx`, and caches
    `advKeys` (`pow8`) — exact projection from `prfMkSendStepChal` (under `b = true`) to
    `authM5MkEagerRealStep`. -/
private def setSlotMkSeed {S : Setup} (P : Primitives) (idx : Nat) (mkSeedChal : Bytes)
    (mkSt : AuthM5MkState S) : AuthM5MkState S :=
  let mstC := cacheAuthAdvKeysM5 P mkSt.mst
  let ideal' := mstC.hyb.idealSessions.map (fun s =>
    if lookupMkSlot mkSt.slotOfSid s.sid == some idx then { s with mkSeed := mkSeedChal } else s)
  { mkSt with mst := { mstC with hyb := { mstC.hyb with idealSessions := ideal' } } }

private theorem setSlotMkSeed_mk {S : Setup} (P : Primitives) (idx : Nat) (mkSeedChal : Bytes)
    (mst : AuthM5State S) (sc : Nat) (tbl : List (SessionId S × Nat))
    (hAdv : ValidAdvKeysPow8 P mst.hyb.base.advKeys) :
    setSlotMkSeed P idx mkSeedChal { mst := mst, sendCount := sc, slotOfSid := tbl } =
      { mst := { mst with hyb := { mst.hyb with
          idealSessions := mst.hyb.idealSessions.map (fun s =>
            if lookupMkSlot tbl s.sid == some idx then { s with mkSeed := mkSeedChal } else s) } }
        sendCount := sc, slotOfSid := tbl } := by
  unfold setSlotMkSeed; dsimp only
  rw [cacheAuthAdvKeysM5_eq_self_of_valid P mst hAdv]

private theorem find?_map_setSlotMkSeed {S : Setup} (idx : Nat) (mkSeedChal : Bytes)
    (tbl : List (SessionId S × Nat)) (pred : IdealAuthSession S → Bool)
    (hPred : ∀ s, pred { s with mkSeed := mkSeedChal } = pred s)
    (l : List (IdealAuthSession S)) :
    (l.map (fun s => if lookupMkSlot tbl s.sid == some idx then { s with mkSeed := mkSeedChal } else s)).find? pred =
      (l.find? pred).map (fun s => if lookupMkSlot tbl s.sid == some idx then { s with mkSeed := mkSeedChal } else s) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.find?_cons, List.find?_cons]
    have hEq : pred (if lookupMkSlot tbl x.sid == some idx then { x with mkSeed := mkSeedChal } else x) = pred x := by
      split <;> [exact hPred x; rfl]
    rw [hEq]
    cases pred x
    · exact ih
    · rfl

private theorem evalAuthM5RecvSchedule_g3_7_setSlotMkSeed {S : Setup} (P : Primitives)
    (idx : Nat) (mkSeedChal : Bytes) (tbl : List (SessionId S × Nat))
    (mst : AuthM5State S) (kE : PrincipalEntry) (bE : SpkBundleEntry)
    (opk? : Option Bytes) (secrets : Bytes) (msg : PreKeyMsg)
    (hNotSameEph : ∀ s, mst.hyb.idealSessions.find?
        (matchIdealAuthHandshake P kE.ikAPk bE.spkPk opk? bE.pqspkPk msg.hdr) = some s →
        (P.pow8 msg.ephAPk == P.pow8 s.ephAPk) = false) :
    let ideal' := mst.hyb.idealSessions.map (fun s =>
      if lookupMkSlot tbl s.sid == some idx then { s with mkSeed := mkSeedChal } else s)
    evalAuthM5RecvSchedule .g3_7_send P { mst with hyb := { mst.hyb with idealSessions := ideal' } }
        kE bE opk? secrets msg =
      evalAuthM5RecvSchedule .g3_7_send P mst kE bE opk? secrets msg := by
  intro ideal'
  unfold evalAuthM5RecvSchedule
  dsimp only [AuthM5Stage.idealRkSend, AuthM5Stage.idealCkSend, AuthM5Stage.idealMkSend,
    AuthM5Stage.forcedNone]
  rw [find?_map_setSlotMkSeed idx mkSeedChal tbl _ (fun _ => rfl)]
  cases hm : mst.hyb.idealSessions.find?
      (matchIdealAuthHandshake P kE.ikAPk bE.spkPk opk? bE.pqspkPk msg.hdr) with
  | none => rfl
  | some s =>
    have hE := hNotSameEph s hm
    dsimp only [Option.map_some]
    split
    · dsimp only; simp only [hE, Bool.false_eq_true, ↓reduceIte]
    · simp only [hE, Bool.false_eq_true, ↓reduceIte]

private theorem cacheAuthAdvKeysM5_idem {S : Setup} (P : Primitives) (mst : AuthM5State S) :
    cacheAuthAdvKeysM5 P (cacheAuthAdvKeysM5 P mst) = cacheAuthAdvKeysM5 P mst := by
  unfold cacheAuthAdvKeysM5; simp [List.map_map, Function.comp_def]

private theorem authM5Step_other_cache (stage : AuthM5Stage) {S : Setup} (P : Primitives)
    (q : AuthQuery S) (mst : AuthM5State S)
    (hOther : ¬isAuthSendQuery (.inr q) ∧ ¬isAuthRecvQuery (.inr q)) :
    Prod.map id (cacheAuthAdvKeysM5 P) <$> authM5Step stage true S P q (cacheAuthAdvKeysM5 P mst) =
      Prod.map id (cacheAuthAdvKeysM5 P) <$> authM5Step stage true S P q mst := by
  rw [← simulateQ_stepAuthM5OtherPrim true P stage q (cacheAuthAdvKeysM5 P mst) hOther,
    cacheAuthAdvKeysM5_idem, simulateQ_stepAuthM5OtherPrim true P stage q mst hOther]

private theorem authM5Step_other_mkSaltCache_irrel (stage : AuthM5Stage) {S : Setup} (P : Primitives)
    (q : AuthQuery S) (mst : AuthM5State S)
    (mkc : List ((SessionId S × List.Vector UInt8 32) × MessageKeys))
    (hOther : ¬isAuthSendQuery (.inr q) ∧ ¬isAuthRecvQuery (.inr q)) :
    (fun r => (r.1, { r.2 with mkSaltCache := [] })) <$>
        authM5Step stage true S P q { mst with mkSaltCache := mkc } =
      (fun r => (r.1, { r.2 with mkSaltCache := [] })) <$>
        authM5Step stage true S P q mst := by
  unfold authM5Step
  cases hWon : (true && mst.hyb.base.hasWonAuth)
  · simp only [hWon, Bool.false_eq_true, ↓reduceIte]
    cases q with
    | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ => exact False.elim (hOther.1 trivial)
    | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => exact False.elim (hOther.2 trivial)
    | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
    | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
      simp only [map_bind, map_pure]
  · simp only [hWon, ↓reduceIte, map_pure]

set_option maxHeartbeats 800000 in
private theorem prfMkSend_real_branch_step1 (S : Setup) (P : Primitives)
    (hWF : WellFormedPrimitivesδ P) (idx : Nat) (A : AuthAdversary S)
    (secb : Bool) (mkSeedChal : Bytes) :
    (do
      let realChal : QueryImpl prfMsgKeysSpec ProbComp :=
        fun (.derive salt) => pure (P.deriveMsgKeys mkSeedChal (some salt.toList))
      let (b', finalSt) ← simulateQ (primBaseImpl P + realChal)
        (runWithChalStepM5 (prfMkSendStepChal S idx) A.run (AuthM5MkState.empty S secb))
      simulateQ (primBaseImpl P) (finalizeAuthM5Prim S true secb b' finalSt.mst)) =
    ((simulateQ
        ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5MkState S) ProbComp) +
         (fun q => StateT.mk fun s => authM5MkEagerRealStep S P idx mkSeedChal q s))
        A.run).run (AuthM5MkState.empty S secb) >>=
      fun x => finalizeAuthM5 S P true secb x.1 x.2.mst) := by
  let realChal : QueryImpl prfMsgKeysSpec ProbComp :=
    fun (.derive salt) => pure (P.deriveMsgKeys mkSeedChal (some salt.toList))
  dsimp only
  rw [simulateQ_runWithChalStepM5_stateless P realChal (prfMkSendStepChal S idx) A.run (AuthM5MkState.empty S secb)]
  let proj : AuthM5MkState S → AuthM5MkState S := setSlotMkSeed P idx mkSeedChal
  let projEager : AuthM5MkState S → AuthM5MkState S :=
    fun s => { s with mst := cacheAuthAdvKeysM5 P s.mst }
  have hEagerCache :
      ((simulateQ
          ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5MkState S) ProbComp) +
           (fun q => StateT.mk fun s =>
             simulateQ (primBaseImpl P + realChal) (prfMkSendStepChal S idx q s)))
          A.run).run (AuthM5MkState.empty S secb) >>=
        fun x => simulateQ (primBaseImpl P) (finalizeAuthM5Prim S true secb x.1 x.2.mst)) =
      ((simulateQ
          ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5MkState S) ProbComp) +
           (fun q => StateT.mk fun s => authM5MkEagerRealStep S P idx mkSeedChal q s))
          A.run).run (AuthM5MkState.empty S secb) >>=
        fun x => finalizeAuthM5 S P true secb x.1 x.2.mst) := by
      -- Project from `prfMkSendStepChal` (under `realChal`) directly to `authM5MkEagerRealStep`
      -- via `setSlotMkSeed` — Wait: `authM5MkEagerRealStep` doesn't cache `advKeys`, while
      -- `prfMkSendStepChal` maintains `ValidAdvKeysPow8` in `mst.hyb.base.advKeys`!
      -- So project BOTH onto `authM5MkEagerRealStep` by clearing/caching `advKeys`:
      -- `proj` maps `s` (from `prfMkSendStepChal`, which already has `ValidAdvKeysPow8`) to
      -- `{ s with idealSessions := setSlotMkSeed ... }` — wait: `setSlotMkSeed` ALSO caches `advKeys`,
      -- so we compare `prfMkSendStepChal` (with `ValidAdvKeysPow8`) against `authM5MkEagerRealStep`
      -- with `proj2 : s ↦ { s with mst := cacheAuthAdvKeysM5 P s.mst }`!
      let implEagerCache : QueryImpl (authSpec S) (StateT (AuthM5MkState S) ProbComp) :=
        fun q => StateT.mk fun s => Prod.map id projEager <$> authM5MkEagerRealStep S P idx mkSeedChal q s
      have h1 :
          ((simulateQ
              ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5MkState S) ProbComp) +
               (fun q => StateT.mk fun s =>
                 simulateQ (primBaseImpl P + realChal) (prfMkSendStepChal S idx q s)))
              A.run).run (AuthM5MkState.empty S secb) >>=
            fun x => simulateQ (primBaseImpl P) (finalizeAuthM5Prim S true secb x.1 x.2.mst)) =
          ((simulateQ
              ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5MkState S) ProbComp) +
               implEagerCache)
              A.run).run (AuthM5MkState.empty S secb) >>=
            fun x => finalizeAuthM5 S P true secb x.1 x.2.mst) := by
        symm
        refine simulateQ_proj_inv_obs_m5 proj
          (fun s => ValidAuthM5 S P s.mst ∧ ValidAdvKeysPow8 P s.mst.hyb.base.advKeys ∧ MkSlotInv s)
          (fun q => StateT.mk fun s => simulateQ (primBaseImpl P + realChal) (prfMkSendStepChal S idx q s))
          implEagerCache
          (fun gq s hInv => ?_)
          A.run (AuthM5MkState.empty S secb)
          ⟨validAuthM5_empty S P secb, (fun _ h => by cases h), mkSlotInv_empty S secb⟩
          (fun x => simulateQ (primBaseImpl P) (finalizeAuthM5Prim S true secb x.1 x.2.mst))
          (fun x => finalizeAuthM5 S P true secb x.1 x.2.mst)
          (fun r hInv => by
            rw [simulateQ_finalizeAuthM5Prim S P true secb r.1 r.2.mst hInv.1]
            unfold finalizeAuthM5 proj setSlotMkSeed cacheAuthAdvKeysM5; rfl)
        obtain ⟨hV, hAdv, hSlot⟩ := hInv
        have hCacheSelf : cacheAuthAdvKeysM5 P s.mst = s.mst :=
          cacheAuthAdvKeysM5_eq_self_of_valid P s.mst hAdv
        have hMapAdvSelf : s.mst.hyb.base.advKeys.map (fun (_, pk) => (P.pow8 pk, pk)) = s.mst.hyb.base.advKeys :=
          advKeys_map_eq_self_of_valid P s.mst.hyb.base.advKeys hAdv
        have hVProj : ValidAuthM5 S P (proj s).mst := by
          dsimp only [proj, setSlotMkSeed]; rw [hCacheSelf]
          exact {
            validEc := hV.validEc
            sess_le := hV.sess_le
            ideal_le := by simp [hV.ideal_le]
            sentOPK_le := hV.sentOPK_le
            sentNoOPK_le := hV.sentNoOPK_le
            validKem := hV.validKem
          }
        -- Step comparison + invariant preservation
        have hStepSend : ∀ (sid : SessionId S) (hIsSid : IsSendSessionId S sid)
            (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes),
            let lhs := simulateQ (primBaseImpl P + realChal) (
              embedPrim (prepareAuthM5SendPrim true false S sid u bundle m0 m1 s.mst) >>= fun p? =>
                match p? with
                | none => pure (.noneResp, { s with sendCount := s.sendCount + 1 })
                | some p =>
                  embedPrim (sampleCkG3_7Prim p.isIdealSend p.ck1_0) >>= fun ckPair =>
                    finishPreparedSendMkChal idx s.sendCount p ckPair.1 ckPair.2 s)
            let rhs := Prod.map id projEager <$> (
              prepareAuthM5SendPure true false P sid u bundle m0 m1 (proj s).mst >>= fun p? =>
                match p? with
                | none => pure (.noneResp, { proj s with sendCount := (proj s).sendCount + 1 })
                | some p =>
                  sampleCkG3_7Pure P p.isIdealSend p.ck1_0 >>= fun ckPair =>
                    let effSeed := if p.isIdealSend && ((proj s).sendCount == idx) then mkSeedChal else ckPair.1
                    finishPreparedSendMkPure P idx (proj s).sendCount p effSeed ckPair.2 (proj s))
            (rhs = Prod.map id proj <$> lhs) ∧
            (∀ x ∈ support lhs, ValidAuthM5 S P x.2.mst ∧ ValidAdvKeysPow8 P x.2.mst.hyb.base.advKeys ∧ MkSlotInv x.2) := by
          intro sid hIsSid u bundle m0 m1
          have hPrepEq : prepareAuthM5SendPure true false P sid u bundle m0 m1 (proj s).mst =
              prepareAuthM5SendPure true false P sid u bundle m0 m1 s.mst := by
            dsimp only [proj, setSlotMkSeed]; rw [hCacheSelf]; rfl
          have hLhsSimp :
              simulateQ (primBaseImpl P + realChal) (
                embedPrim (prepareAuthM5SendPrim true false S sid u bundle m0 m1 s.mst) >>= fun p? =>
                  match p? with
                  | none => pure (.noneResp, { s with sendCount := s.sendCount + 1 })
                  | some p =>
                    embedPrim (sampleCkG3_7Prim p.isIdealSend p.ck1_0) >>= fun ckPair =>
                      finishPreparedSendMkChal idx s.sendCount p ckPair.1 ckPair.2 s) =
              (prepareAuthM5SendPure true false P sid u bundle m0 m1 s.mst >>= fun p? =>
                match p? with
                | none => pure (.noneResp, { s with sendCount := s.sendCount + 1 })
                | some p =>
                  sampleCkG3_7Pure P p.isIdealSend p.ck1_0 >>= fun ckPair =>
                    match P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
                    | none =>
                      pure (.noneResp, { s with
                        mst := { s.mst with hyb := { s.mst.hyb with base :=
                          { s.mst.hyb.base with roCache := p.roCache', rootRoCache := p.rootRoCache' } } }
                        sendCount := s.sendCount + 1 })
                    | some (_, spqrSalt?, pqRatchetMsg) =>
                      (if p.isIdealSend then
                        if s.sendCount < idx then sampleMessageKeys80
                        else if s.sendCount == idx then pure (P.deriveMsgKeys mkSeedChal spqrSalt?)
                        else pure (P.deriveMsgKeys ckPair.1 spqrSalt?)
                       else pure (P.deriveMsgKeys ckPair.1 spqrSalt?)) >>= fun mk =>
                        let ad := firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg
                        let aeadCt := P.aeadEnc mk ad p.msgPlain
                        let (resp, mst') :=
                          finishAuthM5SendNoP p.sid p.uEntry p.peerPrincipal? p.isFreshPeer p.isIdealSend
                            p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt p.ephASk p.ephAPk
                            p.spkHon p.opkHon p.pqspkHon p.drKey p.rk1 p.ck1_0 ckPair.1 ckPair.2 spqrSalt?
                            pqRatchetMsg mk ad aeadCt p.msgPlain p.roCache' p.rootRoCache' s.mst
                        let slotOfSid' := if p.isIdealSend then (p.sid, s.sendCount) :: s.slotOfSid else s.slotOfSid
                        pure (resp, { mst := mst', sendCount := s.sendCount + 1, slotOfSid := slotOfSid' })) := by
            rw [simulateQ_bind, simulateQ_embedPrim, simulateQ_prepareAuthM5SendPrim _ _ _ _ _ _ _ _ _ _ hV hAdv]
            refine bind_congr fun p? => ?_
            cases p? with
            | none => simp
            | some p =>
              rw [simulateQ_bind, simulateQ_embedPrim, simulateQ_sampleCkG3_7Prim]
              refine bind_congr fun ckPair => ?_
              unfold finishPreparedSendMkChal
              rw [simulateQ_bind, simulateQ_embedPrim, simulateQ_primQ_spqrInitSend_m5, pure_bind]
              cases hSpqr : P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
              | none => simp
              | some sp =>
                rcases sp with ⟨_, spqrSalt?, pqRatchetMsg⟩; dsimp only
                rw [simulateQ_bind]
                have hMk : simulateQ (primBaseImpl P + realChal)
                    (sampleMkSendChal idx s.sendCount p.isIdealSend ckPair.1 spqrSalt?) =
                    (if p.isIdealSend then
                      if s.sendCount < idx then sampleMessageKeys80
                      else if s.sendCount == idx then pure (P.deriveMsgKeys mkSeedChal spqrSalt?)
                      else pure (P.deriveMsgKeys ckPair.1 spqrSalt?)
                     else pure (P.deriveMsgKeys ckPair.1 spqrSalt?)) := by
                  unfold sampleMkSendChal
                  cases hId : p.isIdealSend
                  · simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_embedPrim]
                    exact simulateQ_primQ_deriveMsgKeys_m5 P ckPair.1 spqrSalt?
                  · simp only [↓reduceIte]
                    split
                    · simp only [simulateQ_embedPrim, simulateQ_embedUnif]
                    · split
                      · unfold mkChalQ
                        simp only [simulateQ_query, QueryImpl.add_apply, OracleSpec.query_def,
                          OracleQuery.cont_mk, OracleQuery.input_mk, id_map, realChal]
                        congr 1
                        exact deriveMsgKeysEff_eq hWF mkSeedChal (saltOK_of_spqrInitSend hWF hSpqr)
                      · simp only [simulateQ_embedPrim]
                        exact simulateQ_primQ_deriveMsgKeys_m5 P ckPair.1 spqrSalt?
                rw [hMk]; refine bind_congr fun mk => ?_
                rw [simulateQ_bind, simulateQ_embedPrim, simulateQ_primQ_aeadEnc_m5, pure_bind, simulateQ_pure]
          dsimp only; rw [hLhsSimp, hPrepEq]
          constructor
          · rw [map_bind, map_bind]
            refine bind_congr_of_support (prepareAuthM5SendPure true false P sid u bundle m0 m1 s.mst) _ _ (fun p? hp? => ?_)
            cases p? with
            | none => simp [map_pure, proj, projEager, setSlotMkSeed, cacheAuthAdvKeysM5, hMapAdvSelf]
            | some p =>
              obtain ⟨hSid, hNotUsed⟩ := prepareAuthM5SendPure_notUsed true false P sid u bundle m0 m1 s.mst hp?
              rw [map_bind, map_bind]; refine bind_congr fun ckPair => ?_
              unfold finishPreparedSendMkPure
              cases P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
              | none => simp [map_pure, proj, projEager, setSlotMkSeed, cacheAuthAdvKeysM5, hMapAdvSelf]
              | some sp =>
                rcases sp with ⟨_, spqrSalt?, pqRatchetMsg⟩; dsimp only
                have hSample : sampleMkSendPure P idx s.sendCount p.isIdealSend
                    (if p.isIdealSend && (s.sendCount == idx) then mkSeedChal else ckPair.1) spqrSalt? =
                    (if p.isIdealSend then
                      if s.sendCount < idx then sampleMessageKeys80
                      else if s.sendCount == idx then pure (P.deriveMsgKeys mkSeedChal spqrSalt?)
                      else pure (P.deriveMsgKeys ckPair.1 spqrSalt?)
                     else pure (P.deriveMsgKeys ckPair.1 spqrSalt?)) := by
                  unfold sampleMkSendPure
                  cases hId : p.isIdealSend
                  · simp
                  · by_cases hLt : s.sendCount < idx
                    · simp [hLt]
                    · by_cases hEq : s.sendCount = idx
                      · simp [hEq]
                      · have hNe : (s.sendCount == idx) = false := beq_false_of_ne hEq
                        simp [hLt, hNe]
                have hSc : (proj s).sendCount = s.sendCount := rfl
                rw [hSc, hSample, map_bind, map_bind]; refine bind_congr fun mk => ?_
                simp only [map_pure, Prod.map, id_eq, projEager]
                have hOldSlot : ∀ x ∈ s.mst.hyb.idealSessions,
                    lookupMkSlot ((p.sid, s.sendCount) :: s.slotOfSid) x.sid = lookupMkSlot s.slotOfSid x.sid := by
                  intro x hx
                  have hNe : p.sid ≠ x.sid := by
                    intro hEq; have h1 := hSlot.ideal_used x hx
                    rw [← hEq, hSid, hNotUsed] at h1; cases h1
                  simp [lookupMkSlot, beq_false_of_ne hNe]
                have hRhsAdv : ValidAdvKeysPow8 P (finishAuthM5SendNoP p.sid p.uEntry p.peerPrincipal?
                    p.isFreshPeer p.isIdealSend p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt p.ephASk
                    p.ephAPk p.spkHon p.opkHon p.pqspkHon p.drKey p.rk1 p.ck1_0 ckPair.1 ckPair.2 spqrSalt?
                    pqRatchetMsg mk (firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg)
                    (P.aeadEnc mk (firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg) p.msgPlain)
                    p.msgPlain p.roCache' p.rootRoCache' s.mst).2.hyb.base.advKeys := by
                  unfold finishAuthM5SendNoP; dsimp only; cases p.peerPrincipal?.isSome <;> exact hAdv
                have hLhsAdv : ValidAdvKeysPow8 P (finishAuthM5SendNoP p.sid p.uEntry p.peerPrincipal?
                    p.isFreshPeer p.isIdealSend p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt p.ephASk
                    p.ephAPk p.spkHon p.opkHon p.pqspkHon p.drKey p.rk1 p.ck1_0
                    (if (p.isIdealSend && s.sendCount == idx) = true then mkSeedChal else ckPair.1)
                    ckPair.2 spqrSalt? pqRatchetMsg mk
                    (firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg)
                    (P.aeadEnc mk (firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg) p.msgPlain)
                    p.msgPlain p.roCache' p.rootRoCache' (proj s).mst).2.hyb.base.advKeys := by
                  unfold finishAuthM5SendNoP proj setSlotMkSeed; dsimp only
                  rw [hCacheSelf]; cases p.peerPrincipal?.isSome <;> exact hAdv
                rw [cacheAuthAdvKeysM5_eq_self_of_valid P _ hLhsAdv]
                dsimp only [proj]; rw [setSlotMkSeed_mk P idx mkSeedChal _ _ _ hRhsAdv]
                dsimp only [setSlotMkSeed]; rw [hCacheSelf]
                unfold finishAuthM5SendNoP; dsimp only
                cases hId : p.isIdealSend
                · cases p.peerPrincipal?.isSome <;> simp only [Bool.false_eq_true, ↓reduceIte]
                · cases p.peerPrincipal?.isSome <;> (
                    simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_and, List.map_cons]
                    congr 1; congr 1; congr 1; congr 1; congr 1; congr 1
                    · rw [show lookupMkSlot ((p.sid, s.sendCount) :: s.slotOfSid) p.sid = some s.sendCount by
                        simp [lookupMkSlot]]
                      simp only [Option.some_beq_some]
                      by_cases hEqIdx : (s.sendCount == idx) = true <;>
                        simp only [hEqIdx, ↓reduceIte, Bool.false_eq_true]
                    · exact List.map_congr_left (fun x hx => by rw [hOldSlot x hx]))
          · intro x hx
            simp only [MonadAttach.mem_support_bind] at hx
            rcases hx with ⟨p?, hp?, hx⟩
            cases p? with
            | none =>
              simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx
              exact ⟨hV, hAdv, mkSlotInv_incSend hSlot s.mst rfl rfl rfl⟩
            | some p =>
              obtain ⟨hSid, hNotUsed⟩ := prepareAuthM5SendPure_notUsed true false P sid u bundle m0 m1 s.mst hp?
              simp only [MonadAttach.mem_support_bind] at hx
              rcases hx with ⟨ckPair, _, hx⟩
              cases hSp : P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
              | none =>
                rw [hSp] at hx
                simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx
                exact ⟨hV.withCaches _ _ _ _, hAdv, mkSlotInv_incSend hSlot _ rfl rfl rfl⟩
              | some sp =>
                rw [hSp] at hx
                rcases sp with ⟨_, spqrSalt?, pqRatchetMsg⟩; dsimp only at hx
                simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
                rcases hx with ⟨mk, _, rfl⟩
                have hIs : IsSendSessionId S p.sid := by rw [hSid]; exact hIsSid
                have hNU : s.mst.hyb.base.usedSendSessions.contains p.sid = false := by
                  rw [hSid]; exact hNotUsed
                refine ⟨?_, ?_, mkSlotInv_finishSend hSlot p hNU ckPair.1 ckPair.2 spqrSalt? pqRatchetMsg mk _ _⟩
                · rw [finishAuthM5SendNoP_eq P]
                  exact hV.finishSend p.sid hIs hNU p.uEntry p.peerPrincipal? p.isFreshPeer p.isIdealSend
                    p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt p.ephASk p.ephAPk p.spkHon p.opkHon
                    p.pqspkHon p.drKey p.rk1 p.ck1_0 ckPair.1 ckPair.2 spqrSalt? pqRatchetMsg mk _ _
                    p.msgPlain p.roCache' p.rootRoCache'
                · unfold finishAuthM5SendNoP; dsimp only; cases p.peerPrincipal?.isSome <;> exact hAdv
        have hStepOtherH1 : ∀ (q : AuthQuery S),
            ¬isAuthSendQuery (.inr q) ∧ ¬isAuthRecvQuery (.inr q) →
            ((implEagerCache q).run (proj s) =
              Prod.map id proj <$> simulateQ (primBaseImpl P + realChal) (prfMkSendStepChal S idx q s)) ∧
            (∀ x ∈ support (simulateQ (primBaseImpl P + realChal) (prfMkSendStepChal S idx q s)),
              ValidAuthM5 S P x.2.mst ∧ ValidAdvKeysPow8 P x.2.mst.hyb.base.advKeys ∧ MkSlotInv x.2) := by
          intro q hOtherP
          have hUnf : authM5MkEagerRealStep S P idx mkSeedChal q (proj s) =
              (authM5Step .g3_7_send true S P q (proj s).mst >>= fun r => pure (r.1, { proj s with mst := r.2 })) ∧
              prfMkSendStepChal S idx q s =
              (embedPrim (stepAuthM5OtherPrim true S q s.mst) >>= fun r => pure (r.1, { s with mst := r.2 })) := by
            cases q with
            | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ => exact False.elim (hOtherP.1 trivial)
            | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => exact False.elim (hOtherP.2 trivial)
            | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
            | roQuery _ | roRootQuery _ _ | revealDhSecrets => exact ⟨rfl, rfl⟩
          dsimp only [implEagerCache, StateT.run, StateT.mk]
          rw [hUnf.1, hUnf.2]
          rw [simulateQ_bind, simulateQ_embedPrim, ← hCacheSelf,
            simulateQ_stepAuthM5OtherPrim true P .g3_7_send q s.mst hOtherP]
          have hStepCache : authM5Step .g3_7_send true S P q (proj s).mst =
              (fun y =>
                (y.1, { y.2 with
                  hyb := { y.2.hyb with
                    idealSessions :=
                      y.2.hyb.idealSessions.map (fun x =>
                        if lookupMkSlot s.slotOfSid x.sid == some idx then { x with mkSeed := mkSeedChal } else x) } })) <$>
                authM5Step .g3_7_send true S P q s.mst := by
            unfold authM5Step; dsimp only [proj, setSlotMkSeed]; rw [hCacheSelf]
            cases hWon : (true && s.mst.hyb.base.hasWonAuth)
            · simp only [Bool.false_eq_true, ↓reduceIte]
              cases q with
              | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ => exact False.elim (hOtherP.1 trivial)
              | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => exact False.elim (hOtherP.2 trivial)
              | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
              | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
                simp only [map_bind, map_pure]
            · simp only [↓reduceIte, map_pure]
          rw [hStepCache]
          constructor
          · simp only [map_bind, bind_map_left, map_pure, Prod.map, id_eq,
              proj, projEager, setSlotMkSeed, simulateQ_pure, cacheAuthAdvKeysM5_idem]
            refine bind_congr fun y => rfl
          · intro x hx
            simp only [MonadAttach.mem_support_bind, support_map, support_pure,
              Set.mem_singleton_iff, simulateQ_pure] at hx
            rcases hx with ⟨y, ⟨z, hz, rfl⟩, rfl⟩
            refine ⟨?_, ?_, ?_⟩
            · exact validAuthM5_cacheAuthAdvKeysM5 P _
                (authM5Step_other_preserves_valid .g3_7_send true P q s.mst hOtherP hV z hz)
            · exact validAdvKeysPow8_cacheAuthAdvKeysM5 P z.2
            · have hS := mkSlotInv_other hSlot q hOtherP z hz
              exact {
                ideal_used := hS.ideal_used
                ideal_has_slot := hS.ideal_has_slot
                slot_used := hS.slot_used
                slot_lt := hS.slot_lt
                slot_inj := hS.slot_inj
                ideal_sid_inj := hS.ideal_sid_inj
                mkc_used := hS.mkc_used }
        have hStepRecv : ∀ (p : PreparedAuthM5Recv S),
            p.tag.hstDec = p.hstDec → ValidAuthM5 S P { hyb := p.hstDec } →
            p.tag.hstDec.base = s.mst.hyb.base → p.tag.hstDec.idealSessions = s.mst.hyb.idealSessions →
            p.hstDec = p.tag.hstDec →
            p.matchedSess? = s.mst.hyb.idealSessions.find?
              (matchIdealAuthHandshake P p.kEntry.ikAPk p.bEntry.spkPk p.opkPk? p.bEntry.pqspkPk p.msg.hdr) →
            p.sameEph = (match p.matchedSess? with | some x => P.pow8 p.msg.ephAPk == P.pow8 x.ephAPk | none => false) →
            p.dhRatchet = P.x25519 p.bEntry.spkSk p.msg.ephAPk →
            p.ad = firstMsgAD p.msg.hdr.ikAPk p.kEntry.ikAPk p.msg.ephAPk p.msg.pqRatchetMsg →
            let fId : List (IdealAuthSession S) → List (IdealAuthSession S) :=
              List.map (fun x => if lookupMkSlot s.slotOfSid x.sid == some idx then { x with mkSeed := mkSeedChal } else x)
            let p' : PreparedAuthM5Recv S :=
              { p with
                matchedSess? := p.matchedSess?.map (fun x =>
                  if lookupMkSlot s.slotOfSid x.sid == some idx then { x with mkSeed := mkSeedChal } else x)
                hstDec := { p.hstDec with idealSessions := fId p.hstDec.idealSessions }
                tag := p.tag.mapHst (fun h => { h with idealSessions := fId h.idealSessions }) }
            let lhs := simulateQ (primBaseImpl P + realChal)
              (evalAuthM5RecvScheduleMkChal idx s p >>= fun schedRes =>
                embedPrim (p.tag.finishPrim true schedRes) >>= fun r => pure (r.1, { s with mst := r.2 }))
            let rhs := Prod.map id projEager <$>
              (evalAuthM5RecvScheduleMkPure P idx (proj s) p' >>= fun schedRes =>
                let (resp, mst') := p'.tag.finishPure true P schedRes
                pure (resp, { proj s with mst := mst' }))
            (rhs = Prod.map id proj <$> lhs) ∧
            (∀ x ∈ support lhs, ValidAuthM5 S P x.2.mst ∧ ValidAdvKeysPow8 P x.2.mst.hyb.base.advKeys ∧ MkSlotInv x.2) := by
          intro p hTag hVP hBase hIdeal hHst hMatch hSameEph hDhR hAd fId p'
          have hSchedSim : simulateQ (primBaseImpl P + realChal) (evalAuthM5RecvScheduleMkChal idx s p) =
              evalAuthM5RecvScheduleMkPure P idx (proj s) p' := by
            unfold evalAuthM5RecvScheduleMkChal evalAuthM5RecvScheduleMkPure
            dsimp only [p', fId, proj, setSlotMkSeed]; rw [hCacheSelf]
            cases hm : p.matchedSess? with
            | none =>
              dsimp only [Option.map_none]
              rw [simulateQ_embedPrim, simulateQ_evalAuthM5RecvScheduleG3_7Prim P _ p
                (by rw [hHst, hIdeal, hMatch]) hSameEph hDhR hAd]
              exact (evalAuthM5RecvSchedule_g3_7_setSlotMkSeed P idx mkSeedChal s.slotOfSid
                { s.mst with hyb := p.hstDec } p.kEntry p.bEntry p.opkPk? p.secrets p.msg
                (fun _ h => by rw [hHst, hIdeal, ← hMatch, hm] at h; cases h)).symm
            | some sess =>
              dsimp only [Option.map_some]
              cases heph : p.sameEph
              · simp only [Bool.false_eq_true, ↓reduceIte]
                rw [simulateQ_embedPrim, simulateQ_evalAuthM5RecvScheduleG3_7Prim P _ p
                  (by rw [hHst, hIdeal, hMatch]) hSameEph hDhR hAd]
                exact (evalAuthM5RecvSchedule_g3_7_setSlotMkSeed P idx mkSeedChal s.slotOfSid
                  { s.mst with hyb := p.hstDec } p.kEntry p.bEntry p.opkPk? p.secrets p.msg
                  (fun s' h => by
                    rw [hHst, hIdeal, ← hMatch, hm] at h; injection h with hEq; subst hEq
                    rw [hm, heph] at hSameEph; exact hSameEph.symm)).symm
              · simp only [↓reduceIte]
                unfold evalTypeARecvMkChal
                rw [simulateQ_bind, simulateQ_embedPrim, simulateQ_primQ_spqrInitRecv_m5, pure_bind]
                have hPqr : (if lookupMkSlot s.slotOfSid sess.sid == some idx
                    then { sess with mkSeed := mkSeedChal } else sess).drKey = sess.drKey := by split <;> rfl
                have hRk1 : (if lookupMkSlot s.slotOfSid sess.sid == some idx
                    then { sess with mkSeed := mkSeedChal } else sess).rk1 = sess.rk1 := by split <;> rfl
                have hCk1 : (if lookupMkSlot s.slotOfSid sess.sid == some idx
                    then { sess with mkSeed := mkSeedChal } else sess).ck1_1 = sess.ck1_1 := by split <;> rfl
                rw [hPqr, hRk1, hCk1]
                cases hSpqr : P.spqrInitRecv sess.drKey.pqrKey p.msg.pqRatchetMsg with
                | none => simp
                | some sp =>
                  rcases sp with ⟨_, spqrSalt?⟩; dsimp only; rw [simulateQ_bind]
                  have hTypeA : simulateQ (primBaseImpl P + realChal) (evalTypeAMkChal idx s sess spqrSalt?) =
                      evalTypeAMkPure P idx { s with mst := { s.mst with hyb := { s.mst.hyb with
                          idealSessions := fId s.mst.hyb.idealSessions } } }
                        (if lookupMkSlot s.slotOfSid sess.sid == some idx
                          then { sess with mkSeed := mkSeedChal } else sess) spqrSalt? := by
                    unfold evalTypeAMkChal evalTypeAMkPure
                    have hSidE : (if lookupMkSlot s.slotOfSid sess.sid == some idx
                        then { sess with mkSeed := mkSeedChal } else sess).sid = sess.sid := by split <;> rfl
                    rw [hSidE]
                    cases hSl : lookupMkSlot s.slotOfSid sess.sid with
                    | none =>
                      simp only [simulateQ_bind, simulateQ_embedPrim, simulateQ_pure,
                        Option.none_beq_some, Bool.false_eq_true, ↓reduceIte]
                      rw [simulateQ_primQ_deriveMsgKeys_m5, pure_bind]
                    | some c =>
                      by_cases hLt : c < idx
                      · have hNe : (some c == some idx) = false := by simp [Nat.ne_of_lt hLt]
                        simp only [hLt, ↓reduceIte, hNe, Bool.false_eq_true]
                        split
                        · simp
                        · simp only [simulateQ_embedPrim, simulateQ_embedUnif]
                      · by_cases hEq : c = idx
                        · subst hEq
                          simp only [Nat.lt_irrefl, ↓reduceIte, beq_self_eq_true, simulateQ_bind, simulateQ_pure]
                          unfold mkChalQ
                          simp only [simulateQ_query, QueryImpl.add_apply, OracleSpec.query_def,
                            OracleQuery.cont_mk, OracleQuery.input_mk, id_map, realChal, pure_bind]
                          congr 1; congr 1
                          exact deriveMsgKeysEff_eq hWF mkSeedChal (saltOK_of_spqrInitRecv hWF hSpqr)
                        · have hNeB : (c == idx) = false := beq_false_of_ne hEq
                          have hNeO : (some c == some idx) = false := by simp [hEq]
                          simp only [hLt, hNeB, hNeO, Bool.false_eq_true, ↓reduceIte,
                            simulateQ_bind, simulateQ_embedPrim, simulateQ_pure]
                          rw [simulateQ_primQ_deriveMsgKeys_m5, pure_bind]
                  rw [hTypeA]; refine bind_congr fun mkPair => ?_
                  rw [simulateQ_bind, simulateQ_embedPrim, simulateQ_primQ_aeadDec_m5, pure_bind]
                  cases P.aeadDec mkPair.1 p.ad p.msg.aeadCt <;> simp
          have hLhsEq : simulateQ (primBaseImpl P + realChal)
              (evalAuthM5RecvScheduleMkChal idx s p >>= fun schedRes =>
                embedPrim (p.tag.finishPrim true schedRes) >>= fun r => pure (r.1, { s with mst := r.2 })) =
              (evalAuthM5RecvScheduleMkPure P idx (proj s) p' >>= fun schedRes =>
                let r := p.tag.finishPure true P schedRes
                pure (r.1, { s with mst := r.2 })) := by
            rw [simulateQ_bind, hSchedSim]; refine bind_congr fun schedRes => ?_
            have hVTag : ValidAuthM5 S P { hyb := p.tag.hstDec } := hTag ▸ hVP
            have hSum := hVTag.sum_lengths_le
            rw [simulateQ_bind, simulateQ_embedPrim,
              simulateQ_authM5RecvTag_finishPrim true P p.tag schedRes
                hVTag.principals_le (Nat.le_trans hVTag.sentOPK_le (by omega))
                (Nat.le_trans hVTag.sentNoOPK_le (by omega)),
              pure_bind, simulateQ_pure]
          dsimp only; rw [hLhsEq]
          constructor
          · rw [map_bind, map_bind]; refine bind_congr fun schedRes => ?_
            obtain ⟨hR1, hR2⟩ := authM5RecvTag_mapHst_ideal_finishPure P fId p.tag schedRes
            obtain ⟨_, hAdvEq, _, _⟩ := authM5RecvTag_finishPure_fields P p.tag schedRes
            have hAdv' : ValidAdvKeysPow8 P (p.tag.finishPure true P schedRes).2.hyb.base.advKeys := by
              rw [hAdvEq, hBase]; exact hAdv
            have hCS := cacheAuthAdvKeysM5_eq_self_of_valid P _ hAdv'
            simp only [map_pure, Prod.map, id_eq, p', proj, projEager, setSlotMkSeed]
            dsimp only at hR1 hR2; rw [hR1, hR2, hCS]
            unfold cacheAuthAdvKeysM5; dsimp only
            rw [advKeys_map_eq_self_of_valid P _ hAdv']
          · intro x hx
            simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
            rcases hx with ⟨schedRes, hSched, rfl⟩
            obtain ⟨_, hAdvEq, _, _⟩ := authM5RecvTag_finishPure_fields P p.tag schedRes
            refine ⟨authM5RecvTag_finishPure_preserves_valid true P p.tag schedRes (hTag ▸ hVP),
              by rw [hAdvEq, hBase]; exact hAdv,
              mkSlotInv_recvFinish hSlot P p.tag schedRes (by rw [hBase]) hIdeal ?_⟩
            have hUsedProj : (proj s).mst.hyb.base.usedSendSessions = s.mst.hyb.base.usedSendSessions := by
              dsimp only [proj, setSlotMkSeed, cacheAuthAdvKeysM5]
            have hMkcProj : (proj s).mst.mkSaltCache = s.mst.mkSaltCache := by
              dsimp only [proj, setSlotMkSeed, cacheAuthAdvKeysM5]
            have hU := evalAuthM5RecvScheduleMkPure_mkc_used P idx (proj s) p'
              (fun e he => by rw [hUsedProj]; rw [hMkcProj] at he; exact hSlot.mkc_used e he)
              (fun sess' hm' => by
                rw [hUsedProj]; dsimp only [p'] at hm'
                cases hm0 : p.matchedSess? with
                | none => rw [hm0] at hm'; cases hm'
                | some sess0 =>
                  rw [hm0] at hm' hMatch; dsimp only [Option.map_some] at hm'; injection hm' with hEqS; subst hEqS
                  have hSidEq : (if (lookupMkSlot s.slotOfSid sess0.sid == some idx) = true
                      then { sess0 with mkSeed := mkSeedChal } else sess0).sid = sess0.sid := by split <;> rfl
                  rw [hSidEq]; exact hSlot.ideal_used sess0 (List.mem_of_find?_eq_some hMatch.symm))
              hSched
            simpa only [hUsedProj] using hU
        -- Now dispatch on `gq`:
        cases gq with
        | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
          dsimp only [implEagerCache, authM5MkEagerRealStep, prfMkSendStepChal, StateT.run, StateT.mk]
          split
          · exact ⟨by simp [map_pure, proj, projEager, setSlotMkSeed, cacheAuthAdvKeysM5, hMapAdvSelf],
              fun x hx => by simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hx; subst hx
                             exact ⟨hV, hAdv, mkSlotInv_incSend hSlot s.mst rfl rfl rfl⟩⟩
          · refine hStepSend _ ?_ u bundle m0 m1; trivial
        | recvOPK k j o msg =>
          dsimp only [implEagerCache, authM5MkEagerRealStep, authM5MkCutStep, prfMkSendStepChal, StateT.run, StateT.mk]
          rw [simulateQ_bind, simulateQ_embedPrim,
            simulateQ_prepareAuthM5RecvOPKPrim true S P k j o msg s.mst hV hAdv, pure_bind]
          have hPrepProj : prepareAuthM5RecvOPKPure true P k j o msg (proj s).mst =
              (prepareAuthM5RecvOPKPure true P k j o msg s.mst).map (fun p =>
                { p with
                  matchedSess? := p.matchedSess?.map (fun x =>
                    if lookupMkSlot s.slotOfSid x.sid == some idx then { x with mkSeed := mkSeedChal } else x)
                  hstDec := { p.hstDec with idealSessions := p.hstDec.idealSessions.map (fun x =>
                    if lookupMkSlot s.slotOfSid x.sid == some idx then { x with mkSeed := mkSeedChal } else x) }
                  tag := p.tag.mapHst (fun h => { h with idealSessions := h.idealSessions.map (fun x =>
                    if lookupMkSlot s.slotOfSid x.sid == some idx then { x with mkSeed := mkSeedChal } else x) }) }) := by
            unfold prepareAuthM5RecvOPKPure; dsimp only [proj, setSlotMkSeed]; rw [hCacheSelf]
            split; · rfl
            split; · rfl
            split; · rfl
            split; · rfl
            cases s.mst.hyb.base.principals.find? (fun (i, _) => i == k.val) with
            | none => rfl
            | some _ =>
              cases s.mst.hyb.base.spkBundles.find? (fun (i, _) => i == (k.val, j.val)) with
              | none => rfl
              | some pb =>
                cases s.mst.hyb.base.opkEntries.find? (fun (i, _) => i == (k.val, j.val, o.val)) with
                | none => rfl
                | some _ =>
                  dsimp only
                  split; · rfl
                  split; · rfl
                  cases P.kemDecaps pb.2.pqspkSk msg.hdr.kemCt with
                  | none => rfl
                  | some _ =>
                    dsimp only; rw [find?_map_setSlotMkSeed idx mkSeedChal s.slotOfSid _ (fun _ => rfl)]
                    cases s.mst.hyb.idealSessions.find? _ with
                    | none => rfl
                    | some x =>
                      simp only [Option.map_some, AuthM5RecvTag.mapHst]
                      have hEph : (if (lookupMkSlot s.slotOfSid x.sid == some idx) = true then
                          { x with mkSeed := mkSeedChal } else x).ephAPk = x.ephAPk := by split <;> rfl
                      rw [hEph]
          rw [hPrepProj]
          cases hp : prepareAuthM5RecvOPKPure true P k j o msg s.mst with
          | none =>
            exact ⟨by simp [map_pure, proj, projEager, setSlotMkSeed, cacheAuthAdvKeysM5, hMapAdvSelf],
              fun x hx => by simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨hV, hAdv, hSlot⟩⟩
          | some p =>
            obtain ⟨hTag, hVP⟩ := prepareAuthM5RecvOPKPure_valid true P k j o msg s.mst hV hp
            obtain ⟨hBase, hIdeal, hHst, hMatch, hSameEph, hDhR, hAd⟩ :=
              prepareAuthM5RecvOPKPure_tag_fields P k j o msg s.mst hp
            exact hStepRecv p hTag hVP hBase hIdeal hHst hMatch hSameEph hDhR hAd
        | recvNoOPK k j l msg =>
          dsimp only [implEagerCache, authM5MkEagerRealStep, authM5MkCutStep, prfMkSendStepChal, StateT.run, StateT.mk]
          rw [simulateQ_bind, simulateQ_embedPrim,
            simulateQ_prepareAuthM5RecvNoOPKPrim true S P k j l msg s.mst hV hAdv, pure_bind]
          have hPrepProj : prepareAuthM5RecvNoOPKPure true P k j l msg (proj s).mst =
              (prepareAuthM5RecvNoOPKPure true P k j l msg s.mst).map (fun p =>
                { p with
                  matchedSess? := p.matchedSess?.map (fun x =>
                    if lookupMkSlot s.slotOfSid x.sid == some idx then { x with mkSeed := mkSeedChal } else x)
                  hstDec := { p.hstDec with idealSessions := p.hstDec.idealSessions.map (fun x =>
                    if lookupMkSlot s.slotOfSid x.sid == some idx then { x with mkSeed := mkSeedChal } else x) }
                  tag := p.tag.mapHst (fun h => { h with idealSessions := h.idealSessions.map (fun x =>
                    if lookupMkSlot s.slotOfSid x.sid == some idx then { x with mkSeed := mkSeedChal } else x) }) }) := by
            unfold prepareAuthM5RecvNoOPKPure; dsimp only [proj, setSlotMkSeed]; rw [hCacheSelf]
            split; · rfl
            split; · rfl
            split; · rfl
            split; · rfl
            cases s.mst.hyb.base.principals.find? (fun (i, _) => i == k.val) with
            | none => rfl
            | some _ =>
              cases s.mst.hyb.base.spkBundles.find? (fun (i, _) => i == (k.val, j.val)) with
              | none => rfl
              | some pb =>
                dsimp only
                split; · rfl
                cases P.kemDecaps pb.2.pqspkSk msg.hdr.kemCt with
                | none => rfl
                | some _ =>
                  dsimp only; rw [find?_map_setSlotMkSeed idx mkSeedChal s.slotOfSid _ (fun _ => rfl)]
                  cases s.mst.hyb.idealSessions.find? _ with
                  | none => rfl
                  | some x =>
                    simp only [Option.map_some, AuthM5RecvTag.mapHst]
                    have hEph : (if (lookupMkSlot s.slotOfSid x.sid == some idx) = true then
                        { x with mkSeed := mkSeedChal } else x).ephAPk = x.ephAPk := by split <;> rfl
                    rw [hEph]
          rw [hPrepProj]
          cases hp : prepareAuthM5RecvNoOPKPure true P k j l msg s.mst with
          | none =>
            exact ⟨by simp [map_pure, proj, projEager, setSlotMkSeed, cacheAuthAdvKeysM5, hMapAdvSelf],
              fun x hx => by simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨hV, hAdv, hSlot⟩⟩
          | some p =>
            obtain ⟨hTag, hVP⟩ := prepareAuthM5RecvNoOPKPure_valid true P k j l msg s.mst hV hp
            obtain ⟨hBase, hIdeal, hHst, hMatch, hSameEph, hDhR, hAd⟩ :=
              prepareAuthM5RecvNoOPKPure_tag_fields P k j l msg s.mst hp
            exact hStepRecv p hTag hVP hBase hIdeal hHst hMatch hSameEph hDhR hAd
        | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
        | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
          exact hStepOtherH1 _ ⟨by simp [isAuthSendQuery], by simp [isAuthRecvQuery]⟩
      -- Now strip `projEager` (caching `advKeys` is invisible to `authM5MkEagerRealStep`)!
      have h2 :
          ((simulateQ
              ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5MkState S) ProbComp) +
               implEagerCache)
              A.run).run (AuthM5MkState.empty S secb) >>=
            fun x => finalizeAuthM5 S P true secb x.1 x.2.mst) =
          ((simulateQ
              ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5MkState S) ProbComp) +
               (fun q => StateT.mk fun s => authM5MkEagerRealStep S P idx mkSeedChal q s))
              A.run).run (AuthM5MkState.empty S secb) >>=
            fun x => finalizeAuthM5 S P true secb x.1 x.2.mst) := by
        refine simulateQ_proj_inv_obs_m5 projEager (fun _ => True)
          (fun q => StateT.mk fun s => authM5MkEagerRealStep S P idx mkSeedChal q s)
          implEagerCache
          (fun gq s _ => ⟨?_, fun _ _ => trivial⟩)
          A.run (AuthM5MkState.empty S secb) trivial
          (fun x => finalizeAuthM5 S P true secb x.1 x.2.mst)
          (fun x => finalizeAuthM5 S P true secb x.1 x.2.mst)
          (fun _ _ => by unfold finalizeAuthM5 projEager cacheAuthAdvKeysM5; rfl)
        change Prod.map id projEager <$> authM5MkEagerRealStep S P idx mkSeedChal gq (projEager s) =
          Prod.map id projEager <$> authM5MkEagerRealStep S P idx mkSeedChal gq s
        have hOtherH2 : ∀ (q : AuthQuery S),
            ¬isAuthSendQuery (.inr q) ∧ ¬isAuthRecvQuery (.inr q) →
            Prod.map id projEager <$> authM5MkEagerRealStep S P idx mkSeedChal q (projEager s) =
              Prod.map id projEager <$> authM5MkEagerRealStep S P idx mkSeedChal q s := by
          intro q hOtherP
          have hUnf : authM5MkEagerRealStep S P idx mkSeedChal q (projEager s) =
              (authM5Step .g3_7_send true S P q (cacheAuthAdvKeysM5 P s.mst) >>= fun r =>
                pure (r.1, { projEager s with mst := r.2 })) ∧
              authM5MkEagerRealStep S P idx mkSeedChal q s =
              (authM5Step .g3_7_send true S P q s.mst >>= fun r => pure (r.1, { s with mst := r.2 })) := by
            cases q with
            | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ => exact False.elim (hOtherP.1 trivial)
            | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => exact False.elim (hOtherP.2 trivial)
            | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
            | roQuery _ | roRootQuery _ _ | revealDhSecrets => exact ⟨rfl, rfl⟩
          rw [hUnf.1, hUnf.2]
          have hStepC := authM5Step_other_cache .g3_7_send P q s.mst hOtherP
          have hL : (Prod.map id projEager <$>
              (authM5Step .g3_7_send true S P q (cacheAuthAdvKeysM5 P s.mst) >>= fun r =>
                pure (r.1, { projEager s with mst := r.2 }))) =
              (fun r => (r.1, { s with mst := r.2 })) <$>
                (Prod.map id (cacheAuthAdvKeysM5 P) <$> authM5Step .g3_7_send true S P q (cacheAuthAdvKeysM5 P s.mst)) := by
            simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def, Prod.map, id_eq, projEager]
          have hR : (Prod.map id projEager <$>
              (authM5Step .g3_7_send true S P q s.mst >>= fun r =>
                pure (r.1, { s with mst := r.2 }))) =
              (fun r => (r.1, { s with mst := r.2 })) <$>
                (Prod.map id (cacheAuthAdvKeysM5 P) <$> authM5Step .g3_7_send true S P q s.mst) := by
            simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def, Prod.map, id_eq, projEager]
          rw [hL, hStepC, ← hR]
        have hRecvH2 : ∀ (p : PreparedAuthM5Recv S),
            let pC := { p with
              hstDec := { p.hstDec with base := { p.hstDec.base with
                advKeys := p.hstDec.base.advKeys.map (fun (_, pk) => (P.pow8 pk, pk)) } }
              tag := p.tag.mapHst (fun h => { h with base := { h.base with
                advKeys := h.base.advKeys.map (fun (_, pk) => (P.pow8 pk, pk)) } }) }
            Prod.map id projEager <$>
              (evalAuthM5RecvScheduleMkPure P idx { s with mst := cacheAuthAdvKeysM5 P s.mst } pC >>= fun schedRes =>
                let (resp, mst') := pC.tag.finishPure true P schedRes
                pure (resp, { s with mst := mst' })) =
            Prod.map id projEager <$>
              (evalAuthM5RecvScheduleMkPure P idx s p >>= fun schedRes =>
                let (resp, mst') := p.tag.finishPure true P schedRes
                pure (resp, { s with mst := mst' })) := by
          intro p pC
          have hSchedC : evalAuthM5RecvScheduleMkPure P idx { s with mst := cacheAuthAdvKeysM5 P s.mst } pC =
              evalAuthM5RecvScheduleMkPure P idx s p := by
            unfold evalAuthM5RecvScheduleMkPure evalAuthM5RecvSchedule evalTypeAMkPure cacheAuthAdvKeysM5
            cases p.matchedSess? <;> rfl
          rw [hSchedC, map_bind, map_bind]; refine bind_congr fun schedRes => ?_
          obtain ⟨hR1, hR2, _⟩ := authM5RecvTag_mapHst_advKeys_finishPure P p.tag schedRes
          simp only [map_pure, Prod.map, id_eq, projEager, pC]; dsimp only at hR1 hR2; rw [hR1, hR2]
        cases gq with
        | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
          unfold authM5MkEagerRealStep; dsimp only [projEager]; split
          · simp only [map_pure, Prod.map, id_eq, cacheAuthAdvKeysM5, List.map_map, Function.comp_def]
          · rw [prepareAuthM5SendPure_cache, map_bind, map_bind]; refine bind_congr fun p? => ?_
            cases p? with
            | none => simp [map_pure, cacheAuthAdvKeysM5, List.map_map, Function.comp_def]
            | some p =>
              rw [map_bind, map_bind]; refine bind_congr fun ckPair => ?_
              unfold finishPreparedSendMkPure
              cases P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
              | none => simp [map_pure, cacheAuthAdvKeysM5, List.map_map, Function.comp_def]
              | some sp =>
                rcases sp with ⟨_, _, _⟩; dsimp only
                rw [map_bind, map_bind]; refine bind_congr fun mk => ?_
                simp only [map_pure, Prod.map, id_eq, finishAuthM5SendNoP]
                cases p.peerPrincipal?.isSome <;>
                  simp [cacheAuthAdvKeysM5, List.map_map, Function.comp_def]
        | recvOPK k j o msg =>
          unfold authM5MkEagerRealStep authM5MkCutStep; dsimp only [projEager]
          rw [show cacheAuthAdvKeysM5 P s.mst = { (cacheAuthAdvKeysM5 P s.mst) with mkSaltCache := s.mst.mkSaltCache } from rfl,
            prepareAuthM5RecvOPKPure_cache_mkc]
          cases prepareAuthM5RecvOPKPure true P k j o msg s.mst with
          | none => simp [map_pure, cacheAuthAdvKeysM5, List.map_map, Function.comp_def]
          | some p => exact hRecvH2 p
        | recvNoOPK k j l msg =>
          unfold authM5MkEagerRealStep authM5MkCutStep; dsimp only [projEager]
          rw [show cacheAuthAdvKeysM5 P s.mst = { (cacheAuthAdvKeysM5 P s.mst) with mkSaltCache := s.mst.mkSaltCache } from rfl,
            prepareAuthM5RecvNoOPKPure_cache_mkc]
          cases prepareAuthM5RecvNoOPKPure true P k j l msg s.mst with
          | none => simp [map_pure, cacheAuthAdvKeysM5, List.map_map, Function.comp_def]
          | some p => exact hRecvH2 p
        | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
        | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
          exact hOtherH2 _ ⟨by simp [isAuthSendQuery], by simp [isAuthRecvQuery]⟩
      exact h1.trans h2
  exact hEagerCache

set_option maxHeartbeats 800000 in
private theorem prfMkSend_real_branch_eq (S : Setup) (P : Primitives) (hWF : WellFormedPrimitivesδ P)
    (idx : Nat) (A : AuthAdversary S) :
    𝒟[do
        let mkSeedChal ← sampleBytes32
        let secb ← $ᵗ Bool
        let realChal : QueryImpl prfMsgKeysSpec ProbComp :=
          fun (.derive salt) => pure (P.deriveMsgKeys mkSeedChal (some salt.toList))
        let (b', finalSt) ← simulateQ (primBaseImpl P + realChal)
          (runWithChalStepM5 (prfMkSendStepChal S idx) A.run (AuthM5MkState.empty S secb))
        simulateQ (primBaseImpl P) (finalizeAuthM5Prim S true secb b' finalSt.mst)] =
      𝒟[authM5MkCutExp S P idx A] := by
  unfold authM5MkCutExp
  rw [OracleComp.evalDist_bind_bind_swap sampleBytes32 ($ᵗ Bool)]
  apply OracleComp.evalDist_bind_congr_of_support ($ᵗ Bool)
  intro secb _
  have hLHS :
      (sampleBytes32 >>= fun mkSeedChal =>
        let realChal : QueryImpl prfMsgKeysSpec ProbComp :=
          fun (.derive salt) => pure (P.deriveMsgKeys mkSeedChal (some salt.toList))
        simulateQ (primBaseImpl P + realChal)
          (runWithChalStepM5 (prfMkSendStepChal S idx) A.run (AuthM5MkState.empty S secb)) >>=
          fun x => simulateQ (primBaseImpl P) (finalizeAuthM5Prim S true secb x.1 x.2.mst)) =
      (sampleBytes32 >>= fun mkSeedChal =>
        (simulateQ
          ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5MkState S) ProbComp) +
           (fun q => StateT.mk fun s => authM5MkEagerRealStep S P idx mkSeedChal q s))
          A.run).run (AuthM5MkState.empty S secb) >>=
        fun x => finalizeAuthM5 S P true secb x.1 x.2.mst) := by
    refine bind_congr fun mkSeedChal => prfMkSend_real_branch_step1 S P hWF idx A secb mkSeedChal
  rw [hLHS]
  -- Step 2: Defer the sampling of `mkSeedChal` to the `idx`-th send query using `evalDist_defer_once_m5`!
  have hStepSendDist : ∀ (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput)
      (m0 m1 : Bytes) (s : AuthM5MkState S) (cont : AuthResponse × AuthM5MkState S → ProbComp Bool),
      s.sendCount = idx →
      𝒟[sampleBytes32 >>= fun mkSeedChal =>
          (prepareAuthM5SendPure true false P sid u bundle m0 m1 s.mst >>= fun p? =>
            match p? with
            | none => pure (.noneResp, { s with sendCount := s.sendCount + 1 })
            | some p =>
              sampleCkG3_7Pure P p.isIdealSend p.ck1_0 >>= fun ckPair =>
                let effSeed := if p.isIdealSend && (s.sendCount == idx) then mkSeedChal else ckPair.1
                finishPreparedSendMkPure P idx s.sendCount p effSeed ckPair.2 s) >>= cont] =
      𝒟[(prepareAuthM5SendPure true false P sid u bundle m0 m1 s.mst >>= fun p? =>
            match p? with
            | none => pure (.noneResp, { s with sendCount := s.sendCount + 1 })
            | some p =>
              sampleCkG3_7Pure P p.isIdealSend p.ck1_0 >>= fun ckPair =>
                finishPreparedSendMkPure P idx s.sendCount p ckPair.1 ckPair.2 s) >>= cont] := by
    intro sid u bundle m0 m1 s cont hIdx
    subst hIdx
    simp only [bind_assoc]
    rw [OracleComp.evalDist_bind_bind_swap sampleBytes32
      (prepareAuthM5SendPure true false P sid u bundle m0 m1 s.mst)]
    apply OracleComp.evalDist_bind_congr_of_support; intro p? _
    cases p? with
    | none => simp only [pure_bind]; exact OracleComp.evalDist_bind_const sampleBytes32 _
    | some p =>
      unfold sampleCkG3_7Pure
      cases hId : p.isIdealSend
      · simp only [hId, Bool.false_eq_true, Bool.false_and, ↓reduceIte, pure_bind]
        exact OracleComp.evalDist_bind_const sampleBytes32 _
      · simp only [hId, ↓reduceIte, Bool.true_and, beq_self_eq_true, bind_assoc, pure_bind]
        rw [OracleComp.evalDist_bind_bind_swap sampleBytes32 sampleBytes32]
        exact OracleComp.evalDist_bind_const sampleBytes32 _
  refine (evalDist_defer_once_m5 sampleBytes32
    (fun s : AuthM5MkState S => decide (idx < s.sendCount))
    (fun _ => True)
    (fun mkSeedChal q => StateT.mk fun s => authM5MkEagerRealStep S P idx mkSeedChal q s)
    (authM5MkCutImpl S P idx)
    ?_ ?_ A.run (fun x => finalizeAuthM5 S P true secb x.1 x.2.mst)).2
    (AuthM5MkState.empty S secb) trivial (by simp [AuthM5MkState.empty])
  · intro mkSeedChal gq s _ hUsed
    have hGt : idx < s.sendCount := decide_eq_true_eq.mp hUsed
    have hNe : (s.sendCount == idx) = false := beq_false_of_ne (by omega)
    constructor
    · change authM5MkEagerRealStep S P idx mkSeedChal gq s = authM5MkCutStep S P idx gq s
      cases gq with
      | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ =>
        unfold authM5MkEagerRealStep authM5MkCutStep
        simp only [hNe, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ | initPrin _ | corruptIK _ | genSPK _ _
      | genOPK _ _ _ | registerKey _ | roQuery _ | roRootQuery _ _ | revealDhSecrets => rfl
    · intro x hx
      refine ⟨trivial, decide_eq_true_eq.mpr ?_⟩
      have hCnt := authM5MkCutStep_sendCount_eq S P idx gq s x hx
      split at hCnt <;> omega
  · intro gq s _ hUnused
    have hLe : s.sendCount ≤ idx := Nat.not_lt.mp (of_decide_eq_false hUnused)
    by_cases hSend : isAuthSendQuery (.inr gq)
    · by_cases hEq : s.sendCount = idx
      · right
        refine ⟨fun cont => ?_, fun mkSeedChal x hx => ?_, fun x hx => ?_⟩
        · cases gq with
          | sendOPK u i bundle m0 m1 =>
            change 𝒟[sampleBytes32 >>= fun mkSeedChal =>
                authM5MkEagerRealStep S P idx mkSeedChal (.sendOPK u i bundle m0 m1) s >>= cont] =
              𝒟[authM5MkCutStep S P idx (.sendOPK u i bundle m0 m1) s >>= cont]
            unfold authM5MkEagerRealStep authM5MkCutStep; dsimp only
            split
            · simp only [pure_bind]; exact OracleComp.evalDist_bind_const sampleBytes32 _
            · exact hStepSendDist (.sendOPK u i) u bundle m0 m1 s cont hEq
          | sendNoOPK u i bundle m0 m1 =>
            change 𝒟[sampleBytes32 >>= fun mkSeedChal =>
                authM5MkEagerRealStep S P idx mkSeedChal (.sendNoOPK u i bundle m0 m1) s >>= cont] =
              𝒟[authM5MkCutStep S P idx (.sendNoOPK u i bundle m0 m1) s >>= cont]
            unfold authM5MkEagerRealStep authM5MkCutStep; dsimp only
            split
            · simp only [pure_bind]; exact OracleComp.evalDist_bind_const sampleBytes32 _
            · exact hStepSendDist (.sendNoOPK u i) u bundle m0 m1 s cont hEq
          | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ | initPrin _ | corruptIK _ | genSPK _ _
          | genOPK _ _ _ | registerKey _ | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
            exact False.elim hSend
        · refine ⟨trivial, decide_eq_true_eq.mpr ?_⟩
          have hCnt := authM5MkEagerRealStep_sendCount_eq S P idx mkSeedChal gq s x hx
          simp only [hSend, ↓reduceIte] at hCnt; omega
        · refine ⟨trivial, decide_eq_true_eq.mpr ?_⟩
          have hCnt := authM5MkCutStep_sendCount_eq S P idx gq s x hx
          simp only [hSend, ↓reduceIte] at hCnt; omega
      · left
        have hNe : (s.sendCount == idx) = false := beq_false_of_ne hEq
        refine ⟨fun mkSeedChal => ?_, fun x hx => ⟨trivial, decide_eq_false (by
          have hCnt := authM5MkCutStep_sendCount_eq S P idx gq s x hx
          simp only [hSend, ↓reduceIte] at hCnt; omega)⟩⟩
        change authM5MkEagerRealStep S P idx mkSeedChal gq s = authM5MkCutStep S P idx gq s
        cases gq with
        | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ =>
          unfold authM5MkEagerRealStep authM5MkCutStep
          simp only [hNe, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ | initPrin _ | corruptIK _ | genSPK _ _
        | genOPK _ _ _ | registerKey _ | roQuery _ | roRootQuery _ _ | revealDhSecrets => rfl
    · left
      refine ⟨fun mkSeedChal => ?_, fun x hx => ⟨trivial, decide_eq_false (by
        have hCnt := authM5MkCutStep_sendCount_eq S P idx gq s x hx
        simp only [hSend, ↓reduceIte] at hCnt; omega)⟩⟩
      cases gq with
      | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ => exact False.elim (hSend trivial)
      | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ | initPrin _ | corruptIK _ | genSPK _ _
      | genOPK _ _ _ | registerKey _ | roQuery _ | roRootQuery _ _ | revealDhSecrets => rfl

/-! ## Random-oracle branch (`b = false`): equals `authM5MkCutExp (idx + 1)` -/

/-- Canonicalized state replacing the list `mkSaltCache` by a lookup function
    `(SessionId S × List.Vector UInt8 32) → Option MessageKeys`, so list insertion order between
    the PRF oracle's cache and `mkSaltCache` is erased cleanly. -/
private structure AuthM5MkCanonState (S : Setup) where
  hyb            : AuthHybridState S
  idealRootCache : List ((SessionId S × Bytes) × (Bytes × Bytes))
  mkSaltFn       : (SessionId S × List.Vector UInt8 32) → Option MessageKeys
  sendCount      : Nat
  slotOfSid      : List (SessionId S × Nat)

private def evalMkSaltFn {S : Setup}
    (fn : (SessionId S × List.Vector UInt8 32) → Option MessageKeys)
    (sid : SessionId S) (salt : List.Vector UInt8 32) :
    ProbComp (MessageKeys × ((SessionId S × List.Vector UInt8 32) → Option MessageKeys)) :=
  match fn (sid, salt) with
  | some mk => pure (mk, fn)
  | none => do
    let out ← sampleMessageKeys80
    pure (out, fun k => if k == (sid, salt) then some out else fn k)

private def AuthM5MkCanonState.toM5Dummy {S : Setup} (cs : AuthM5MkCanonState S) : AuthM5State S :=
  { hyb := cs.hyb, idealRootCache := cs.idealRootCache, mkSaltCache := [] }

private def authM5MkCanonRecvTail {S : Setup} (P : Primitives) (idx : Nat)
    (cs : AuthM5MkCanonState S) (p : PreparedAuthM5Recv S) :
    ProbComp (AuthResponse × AuthM5MkCanonState S) :=
  let mstD := cs.toM5Dummy
  let sched : ProbComp (Option (DRKey × Bytes × Bytes × Bytes) ×
      List (Bytes × DRKey) × List ((Bytes × Bytes) × (Bytes × Bytes)) ×
      List ((SessionId S × Bytes) × (Bytes × Bytes)) ×
      ((SessionId S × List.Vector UInt8 32) → Option MessageKeys)) :=
    match p.matchedSess? with
    | some s =>
      if p.sameEph then
        match P.spqrInitRecv s.drKey.pqrKey p.msg.pqRatchetMsg with
        | none => pure (none, cs.hyb.base.roCache, cs.hyb.base.rootRoCache, cs.idealRootCache, cs.mkSaltFn)
        | some (_, spqrSalt?) =>
          (match lookupMkSlot cs.slotOfSid s.sid with
           | some c =>
             if c < idx then
               if sameSaltKey spqrSalt? s.spqrSalt? then pure (s.deriveMessageKeys, cs.mkSaltFn)
               else evalMkSaltFn cs.mkSaltFn s.sid (effectiveHkdfSaltBytes spqrSalt?)
             else pure (P.deriveMsgKeys s.mkSeed spqrSalt?, cs.mkSaltFn)
           | none => pure (P.deriveMsgKeys s.mkSeed spqrSalt?, cs.mkSaltFn)) >>= fun mkPair =>
            match P.aeadDec mkPair.1 p.ad p.msg.aeadCt with
            | none => pure (none, cs.hyb.base.roCache, cs.hyb.base.rootRoCache, cs.idealRootCache, mkPair.2)
            | some pt =>
              pure (some (s.drKey, s.rk1, s.ck1_1, pt),
                cs.hyb.base.roCache, cs.hyb.base.rootRoCache, cs.idealRootCache, mkPair.2)
      else
        (fun r => (r.1, r.2.1, r.2.2.1, r.2.2.2.1, cs.mkSaltFn)) <$>
          evalAuthM5RecvSchedule .g3_7_send P { mstD with hyb := p.hstDec }
            p.kEntry p.bEntry p.opkPk? p.secrets p.msg
    | none =>
      (fun r => (r.1, r.2.1, r.2.2.1, r.2.2.2.1, cs.mkSaltFn)) <$>
        evalAuthM5RecvSchedule .g3_7_send P { mstD with hyb := p.hstDec }
          p.kEntry p.bEntry p.opkPk? p.secrets p.msg
  sched >>= fun sr =>
    let (resp, mst') := p.tag.finishPure true P (sr.1, sr.2.1, sr.2.2.1, sr.2.2.2.1, [])
    pure (resp, {
      hyb := mst'.hyb
      idealRootCache := mst'.idealRootCache
      mkSaltFn := sr.2.2.2.2
      sendCount := cs.sendCount
      slotOfSid := cs.slotOfSid
    })

private def authM5MkCanonStep (S : Setup) (P : Primitives) (idx : Nat)
    (q : AuthQuery S) (cs : AuthM5MkCanonState S) :
    ProbComp (AuthResponse × AuthM5MkCanonState S) :=
  let mstD := cs.toM5Dummy
  let mkStD : AuthM5MkState S := { mst := mstD, sendCount := cs.sendCount, slotOfSid := cs.slotOfSid }
  match q with
  | .sendOPK u i bundle m0 m1 =>
    let cs' := { cs with sendCount := cs.sendCount + 1 }
    if bundle.opkB?.isNone then pure (.noneResp, cs')
    else
      prepareAuthM5SendPure true false P (.sendOPK u i) u bundle m0 m1 mstD >>= fun p? =>
        match p? with
        | none => pure (.noneResp, cs')
        | some p =>
          sampleCkG3_7Pure P p.isIdealSend p.ck1_0 >>= fun ckPair =>
            finishPreparedSendMkPure P idx cs.sendCount p ckPair.1 ckPair.2 mkStD >>= fun r =>
              pure (r.1, {
                hyb := r.2.mst.hyb
                idealRootCache := r.2.mst.idealRootCache
                mkSaltFn := cs.mkSaltFn
                sendCount := r.2.sendCount
                slotOfSid := r.2.slotOfSid
              })
  | .sendNoOPK u i bundle m0 m1 =>
    let cs' := { cs with sendCount := cs.sendCount + 1 }
    if bundle.opkB?.isSome then pure (.noneResp, cs')
    else
      prepareAuthM5SendPure true false P (.sendNoOPK u i) u bundle m0 m1 mstD >>= fun p? =>
        match p? with
        | none => pure (.noneResp, cs')
        | some p =>
          sampleCkG3_7Pure P p.isIdealSend p.ck1_0 >>= fun ckPair =>
            finishPreparedSendMkPure P idx cs.sendCount p ckPair.1 ckPair.2 mkStD >>= fun r =>
              pure (r.1, {
                hyb := r.2.mst.hyb
                idealRootCache := r.2.mst.idealRootCache
                mkSaltFn := cs.mkSaltFn
                sendCount := r.2.sendCount
                slotOfSid := r.2.slotOfSid
              })
  | .recvOPK k j o msg =>
    match prepareAuthM5RecvOPKPure true P k j o msg mstD with
    | none => pure (.noneResp, cs)
    | some p => authM5MkCanonRecvTail P idx cs p
  | .recvNoOPK k j l msg =>
    match prepareAuthM5RecvNoOPKPure true P k j l msg mstD with
    | none => pure (.noneResp, cs)
    | some p => authM5MkCanonRecvTail P idx cs p
  | .initPrin _ | .corruptIK _ | .genSPK _ _ | .genOPK _ _ _ | .registerKey _
  | .roQuery _ | .roRootQuery _ _ | .revealDhSecrets =>
    authM5Step .g3_7_send true S P q mstD >>= fun r =>
      pure (r.1, {
        hyb := r.2.hyb
        idealRootCache := r.2.idealRootCache
        mkSaltFn := cs.mkSaltFn
        sendCount := cs.sendCount
        slotOfSid := cs.slotOfSid
      })

private def listToMkSaltFn {S : Setup}
    (mkc : List ((SessionId S × List.Vector UInt8 32) × MessageKeys)) :
    (SessionId S × List.Vector UInt8 32) → Option MessageKeys :=
  fun k => (mkc.find? (fun e => e.1 == k)).map Prod.snd

/-- Projection of `AuthM5MkState` (from `authM5MkCutStep`) to `AuthM5MkCanonState` with cached
    `advKeys`. -/
private def projCutToCanon {S : Setup} (P : Primitives) (s : AuthM5MkState S) :
    AuthM5MkCanonState S :=
  let mstC := cacheAuthAdvKeysM5 P s.mst
  { hyb := mstC.hyb, idealRootCache := mstC.idealRootCache,
    mkSaltFn := listToMkSaltFn mstC.mkSaltCache,
    sendCount := s.sendCount, slotOfSid := s.slotOfSid }

/-- Projection of `(AuthM5MkState, prfCache)` (from `prfMkSendStepChal` under random PRF oracle)
    to `AuthM5MkCanonState` with cached `advKeys`. -/
private def projRandToCanon {S : Setup} (P : Primitives) (idx : Nat)
    (pair : AuthM5MkState S × List (List.Vector UInt8 32 × MessageKeys)) :
    AuthM5MkCanonState S :=
  let s := pair.1
  let prfCache := pair.2
  let mstC := cacheAuthAdvKeysM5 P s.mst
  let targetSess? := s.mst.hyb.idealSessions.find? (fun sess => lookupMkSlot s.slotOfSid sess.sid == some idx)
  let fn : (SessionId S × List.Vector UInt8 32) → Option MessageKeys := fun k =>
    match targetSess? with
    | some sStar =>
      if k.1 == sStar.sid && (k.2 != effectiveHkdfSaltBytes sStar.spqrSalt?) then
        (prfCache.find? (fun e => e.1 == k.2)).map Prod.snd
      else
        listToMkSaltFn mstC.mkSaltCache k
    | none => listToMkSaltFn mstC.mkSaltCache k
  { hyb := mstC.hyb, idealRootCache := mstC.idealRootCache,
    mkSaltFn := fn, sendCount := s.sendCount, slotOfSid := s.slotOfSid }

/-- Invariant for the `b = false` random-oracle execution `(s, prfCache)`. -/
private structure MkRandCacheInv {S : Setup} (P : Primitives) (idx : Nat)
    (s : AuthM5MkState S) (prfCache : List (List.Vector UInt8 32 × MessageKeys)) : Prop where
  valid      : ValidAuthM5 S P s.mst
  advPow8    : ValidAdvKeysPow8 P s.mst.hyb.base.advKeys
  slotInv    : MkSlotInv s
  empty_if   : (∀ sess ∈ s.mst.hyb.idealSessions, lookupMkSlot s.slotOfSid sess.sid ≠ some idx) → prfCache = []
  has_salt0  : ∀ sess ∈ s.mst.hyb.idealSessions, lookupMkSlot s.slotOfSid sess.sid = some idx →
                 prfCache.find? (fun e => e.1 == effectiveHkdfSaltBytes sess.spqrSalt?) =
                   some (effectiveHkdfSaltBytes sess.spqrSalt?, sess.deriveMessageKeys)
  no_mkc_idx : ∀ sess ∈ s.mst.hyb.idealSessions, lookupMkSlot s.slotOfSid sess.sid = some idx →
                 ∀ e ∈ s.mst.mkSaltCache, e.1.1 ≠ sess.sid

private theorem authM5MkCut_eq_canon_other (S : Setup) (P : Primitives) (idx : Nat)
    (gq : AuthQuery S) (s : AuthM5MkState S)
    (hOther : ¬isAuthSendQuery (.inr gq) ∧ ¬isAuthRecvQuery (.inr gq)) :
    (fun r => (r.1, { r.2 with hyb := (cacheAuthAdvKeysM5 P r.2.toM5Dummy).hyb })) <$>
        authM5MkCanonStep S P idx gq (projCutToCanon P s) =
      Prod.map id (projCutToCanon P) <$> authM5MkCutStep S P idx gq s := by
  have hUnfold : authM5MkCanonStep S P idx gq (projCutToCanon P s) =
      (authM5Step .g3_7_send true S P gq { (cacheAuthAdvKeysM5 P s.mst) with mkSaltCache := [] } >>= fun r =>
        pure (r.1, {
          hyb := r.2.hyb
          idealRootCache := r.2.idealRootCache
          mkSaltFn := listToMkSaltFn s.mst.mkSaltCache
          sendCount := s.sendCount
          slotOfSid := s.slotOfSid
        })) ∧
      authM5MkCutStep S P idx gq s =
      (authM5Step .g3_7_send true S P gq s.mst >>= fun r => pure (r.1, { s with mst := r.2 })) := by
    cases gq with
    | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ => exact False.elim (hOther.1 trivial)
    | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => exact False.elim (hOther.2 trivial)
    | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
    | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
      exact ⟨rfl, rfl⟩
  rw [hUnfold.1, hUnfold.2]
  have hC := authM5Step_other_cache .g3_7_send P gq s.mst hOther
  have hM := authM5Step_other_mkSaltCache_irrel .g3_7_send P gq (cacheAuthAdvKeysM5 P s.mst) [] hOther
  have hLHS :
      ((fun r : AuthResponse × AuthM5MkCanonState S =>
          (r.1, { r.2 with hyb := (cacheAuthAdvKeysM5 P r.2.toM5Dummy).hyb })) <$>
        (authM5Step .g3_7_send true S P gq { (cacheAuthAdvKeysM5 P s.mst) with mkSaltCache := [] } >>= fun r =>
          pure (r.1, {
            hyb := r.2.hyb
            idealRootCache := r.2.idealRootCache
            mkSaltFn := listToMkSaltFn s.mst.mkSaltCache
            sendCount := s.sendCount
            slotOfSid := s.slotOfSid
          }))) =
      ((fun r : AuthResponse × AuthM5State S =>
          (r.1, {
            hyb := r.2.hyb
            idealRootCache := r.2.idealRootCache
            mkSaltFn := listToMkSaltFn s.mst.mkSaltCache
            sendCount := s.sendCount
            slotOfSid := s.slotOfSid
          })) <$>
        (Prod.map id (cacheAuthAdvKeysM5 P) <$>
          ((fun r : AuthResponse × AuthM5State S => (r.1, { r.2 with mkSaltCache := [] })) <$>
            authM5Step .g3_7_send true S P gq { (cacheAuthAdvKeysM5 P s.mst) with mkSaltCache := [] }))) := by
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def, Prod.map, id_eq,
      AuthM5MkCanonState.toM5Dummy, cacheAuthAdvKeysM5]
  have hMid :
      (Prod.map id (cacheAuthAdvKeysM5 P) <$>
        ((fun r : AuthResponse × AuthM5State S => (r.1, { r.2 with mkSaltCache := [] })) <$>
          authM5Step .g3_7_send true S P gq (cacheAuthAdvKeysM5 P s.mst))) =
      ((fun r : AuthResponse × AuthM5State S => (r.1, { r.2 with mkSaltCache := [] })) <$>
        (Prod.map id (cacheAuthAdvKeysM5 P) <$> authM5Step .g3_7_send true S P gq (cacheAuthAdvKeysM5 P s.mst))) := by
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def, Prod.map, id_eq, cacheAuthAdvKeysM5]
  have hMkcSupp : ∀ r ∈ support (authM5Step .g3_7_send true S P gq s.mst),
      r.2.mkSaltCache = s.mst.mkSaltCache := by
    intro r hr
    unfold authM5Step at hr; dsimp only at hr
    cases hWon : (true && s.mst.hyb.base.hasWonAuth)
    · rw [hWon] at hr; simp only [Bool.false_eq_true, ↓reduceIte] at hr
      cases gq with
      | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ => exact False.elim (hOther.1 trivial)
      | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => exact False.elim (hOther.2 trivial)
      | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
      | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
        simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hr
        rcases hr with ⟨_, _, rfl⟩; rfl
    · rw [hWon] at hr; simp only [↓reduceIte, support_pure, Set.mem_singleton_iff] at hr
      subst hr; rfl
  rw [hLHS, hM, hMid, hC]
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def, Prod.map, id_eq,
    projCutToCanon, cacheAuthAdvKeysM5]
  exact bind_congr_of_support (authM5Step .g3_7_send true S P gq s.mst) _ _ (fun r hr => by
    rw [hMkcSupp r hr])

private theorem authM5MkCut_eq_canon (S : Setup) (P : Primitives) (idx : Nat) (secb : Bool)
    (A : AuthAdversary S) :
    ((simulateQ
        ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5MkState S) ProbComp) +
         authM5MkCutImpl S P idx)
        A.run).run (AuthM5MkState.empty S secb) >>=
      fun x => finalizeAuthM5 S P true secb x.1 x.2.mst) =
    ((simulateQ
        ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5MkCanonState S) ProbComp) +
         (fun q => StateT.mk fun cs =>
           (fun r => (r.1, { r.2 with hyb := (cacheAuthAdvKeysM5 P r.2.toM5Dummy).hyb })) <$>
             authM5MkCanonStep S P idx q cs))
        A.run).run (projCutToCanon P (AuthM5MkState.empty S secb)) >>=
      fun x => finalizeAuthM5 S P true secb x.1 x.2.toM5Dummy) := by
  let stepCanonCache : QueryImpl (authSpec S) (StateT (AuthM5MkCanonState S) ProbComp) :=
    fun q => StateT.mk fun cs =>
      (fun r => (r.1, { r.2 with hyb := (cacheAuthAdvKeysM5 P r.2.toM5Dummy).hyb })) <$>
        authM5MkCanonStep S P idx q cs
  symm
  refine simulateQ_proj_inv_obs_m5 (projCutToCanon P) (fun _ => True)
    (authM5MkCutImpl S P idx) stepCanonCache
    (fun gq s _ => ⟨?_, fun _ _ => trivial⟩)
    A.run (AuthM5MkState.empty S secb) trivial
    (fun x => finalizeAuthM5 S P true secb x.1 x.2.mst)
    (fun x => finalizeAuthM5 S P true secb x.1 x.2.toM5Dummy)
    (fun _ _ => by unfold finalizeAuthM5 projCutToCanon AuthM5MkCanonState.toM5Dummy cacheAuthAdvKeysM5; rfl)
  change (fun r => (r.1, { r.2 with hyb := (cacheAuthAdvKeysM5 P r.2.toM5Dummy).hyb })) <$>
      authM5MkCanonStep S P idx gq (projCutToCanon P s) =
    Prod.map id (projCutToCanon P) <$> authM5MkCutStep S P idx gq s
  have hEvalMkc : ∀ (mkc : List ((SessionId S × List.Vector UInt8 32) × MessageKeys))
      (sid : SessionId S) (salt : List.Vector UInt8 32),
      evalMkSaltFn (listToMkSaltFn mkc) sid salt =
        Prod.map id listToMkSaltFn <$> evalMkSaltCache mkc sid salt := by
    intro mkc sid salt
    unfold evalMkSaltFn evalMkSaltCache listToMkSaltFn
    cases hF : mkc.find? (fun e => e.1 == (sid, salt)) with
    | some p => simp [map_pure]
    | none =>
      simp only [Option.map_none, map_bind, map_pure, Prod.map, id_eq]
      refine bind_congr fun out => ?_
      congr 1; congr 1; funext k
      simp only [List.find?_cons]
      cases hEq : ((sid, salt) == k)
      · have hEq' : (k == (sid, salt)) = false := by
          cases h2 : (k == (sid, salt))
          · rfl
          · have hk := beq_iff_eq.mp h2; rw [hk, beq_self_eq_true] at hEq; cases hEq
        simp only [hEq', Bool.false_eq_true, ↓reduceIte]
      · have hk := beq_iff_eq.mp hEq; subst hk
        simp only [beq_self_eq_true, ↓reduceIte, Option.map_some]
  have hRecvCanon : ∀ (p : PreparedAuthM5Recv S),
      let pC := { p with
        hstDec := { p.hstDec with base := { p.hstDec.base with
          advKeys := p.hstDec.base.advKeys.map (fun (_, pk) => (P.pow8 pk, pk)) } }
        tag := p.tag.mapHst (fun h => { h with base := { h.base with
          advKeys := h.base.advKeys.map (fun (_, pk) => (P.pow8 pk, pk)) } }) }
      (fun r => (r.1, { r.2 with hyb := (cacheAuthAdvKeysM5 P r.2.toM5Dummy).hyb })) <$>
          authM5MkCanonRecvTail P idx (projCutToCanon P s) pC =
        Prod.map id (projCutToCanon P) <$>
          (evalAuthM5RecvScheduleMkPure P idx s p >>= fun schedRes =>
            let (resp, mst') := p.tag.finishPure true P schedRes
            pure (resp, { s with mst := mst' })) := by
    intro p pC
    have hFin : ∀ (res? : Option (DRKey × Bytes × Bytes × Bytes))
        (rc' : List (Bytes × DRKey)) (rrc' : List ((Bytes × Bytes) × (Bytes × Bytes)))
        (irc' : List ((SessionId S × Bytes) × (Bytes × Bytes)))
        (mkc' : List ((SessionId S × List.Vector UInt8 32) × MessageKeys)),
        let rL := pC.tag.finishPure true P (res?, rc', rrc', irc', [])
        let rR := p.tag.finishPure true P (res?, rc', rrc', irc', mkc')
        (rL.1, {
          hyb := (cacheAuthAdvKeysM5 P { hyb := rL.2.hyb, idealRootCache := rL.2.idealRootCache, mkSaltCache := [] }).hyb
          idealRootCache := rL.2.idealRootCache
          mkSaltFn := listToMkSaltFn mkc'
          sendCount := s.sendCount
          slotOfSid := s.slotOfSid
        }) = (rR.1, projCutToCanon P { s with mst := rR.2 }) := by
      intro res? rc' rrc' irc' mkc'
      obtain ⟨hA1, hA2, hA3⟩ := authM5RecvTag_mapHst_advKeys_finishPure P p.tag (res?, rc', rrc', irc', [])
      obtain ⟨hM1, hM2, hM3⟩ := authM5RecvTag_finishPure_mkc_irrel P p.tag res? rc' rrc' irc' mkc'
      obtain ⟨_, _, _, hMkcEq⟩ := authM5RecvTag_finishPure_fields P p.tag (res?, rc', rrc', irc', mkc')
      have hHyb : (cacheAuthAdvKeysM5 P (pC.tag.finishPure true P (res?, rc', rrc', irc', [])).2).hyb =
          (cacheAuthAdvKeysM5 P (p.tag.finishPure true P (res?, rc', rrc', irc', mkc')).2).hyb := by
        dsimp only [pC]; rw [hA2]; unfold cacheAuthAdvKeysM5; dsimp only; rw [hM2]
      dsimp only [pC, projCutToCanon] at hA1 hA3 hM1 hM3 hHyb ⊢
      have hHyb' : (cacheAuthAdvKeysM5 P {
          hyb := (pC.tag.finishPure true P (res?, rc', rrc', irc', [])).2.hyb,
          idealRootCache := (pC.tag.finishPure true P (res?, rc', rrc', irc', [])).2.idealRootCache,
          mkSaltCache := [] }).hyb =
          (cacheAuthAdvKeysM5 P (p.tag.finishPure true P (res?, rc', rrc', irc', mkc')).2).hyb := hHyb
      rw [hA1, hM1, hHyb', hA3, hM3]
      dsimp only [cacheAuthAdvKeysM5]; rw [hMkcEq]
    have hNonTypeA :
        (fun r : AuthResponse × AuthM5MkCanonState S => (r.1,
            { r.2 with hyb := (cacheAuthAdvKeysM5 P r.2.toM5Dummy).hyb })) <$>
          (((fun r => (r.1, r.2.1, r.2.2.1, r.2.2.2.1, (projCutToCanon P s).mkSaltFn)) <$>
            evalAuthM5RecvSchedule .g3_7_send P { (projCutToCanon P s).toM5Dummy with hyb := pC.hstDec }
              p.kEntry p.bEntry p.opkPk? p.secrets p.msg) >>= fun sr =>
            let (resp, mst') := pC.tag.finishPure true P (sr.1, sr.2.1, sr.2.2.1, sr.2.2.2.1, [])
            pure (resp, ({
              hyb := mst'.hyb, idealRootCache := mst'.idealRootCache, mkSaltFn := sr.2.2.2.2,
              sendCount := s.sendCount, slotOfSid := s.slotOfSid } : AuthM5MkCanonState S))) =
        Prod.map id (projCutToCanon P) <$>
          (evalAuthM5RecvSchedule .g3_7_send P { s.mst with hyb := p.hstDec }
            p.kEntry p.bEntry p.opkPk? p.secrets p.msg >>= fun schedRes =>
            let (resp, mst') := p.tag.finishPure true P schedRes
            pure (resp, { s with mst := mst' })) := by
      have hEqS := evalAuthM5RecvSchedule_g3_7_mkc_clear P s.mst p.hstDec
        (p.hstDec.base.advKeys.map (fun (_, pk) => (P.pow8 pk, pk)))
        p.kEntry p.bEntry p.opkPk? p.secrets p.msg
      dsimp only [projCutToCanon, AuthM5MkCanonState.toM5Dummy, cacheAuthAdvKeysM5, pC] at hEqS ⊢
      rw [hEqS]
      simp only [map_bind, bind_map_left, map_pure, Prod.map, id_eq]
      refine bind_congr_of_support (evalAuthM5RecvSchedule .g3_7_send P { s.mst with hyb := p.hstDec }
        p.kEntry p.bEntry p.opkPk? p.secrets p.msg) _ _ (fun sr hsr => ?_)
      have hMkcEq := evalAuthM5RecvSchedule_g3_7_mkc_eq P _ _ _ _ _ _ hsr
      rcases sr with ⟨res?, rc', rrc', irc', mkc'⟩; dsimp only at hMkcEq; subst hMkcEq
      exact congrArg pure (hFin res? rc' rrc' irc' s.mst.mkSaltCache)
    unfold authM5MkCanonRecvTail evalAuthM5RecvScheduleMkPure; dsimp only [pC]
    cases p.matchedSess? with
    | none => exact hNonTypeA
    | some sess =>
      cases p.sameEph
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact hNonTypeA
      · simp only [↓reduceIte]
        cases P.spqrInitRecv sess.drKey.pqrKey p.msg.pqRatchetMsg with
        | none =>
          simp only [pure_bind, map_pure, Prod.map, id_eq, projCutToCanon, cacheAuthAdvKeysM5]
          exact congrArg pure (hFin none _ _ _ s.mst.mkSaltCache)
        | some sp =>
          rcases sp with ⟨_, spqrSalt?⟩; dsimp only [projCutToCanon, cacheAuthAdvKeysM5]
          have hTypeA :
              (match lookupMkSlot s.slotOfSid sess.sid with
               | some c =>
                 if c < idx then
                   if sameSaltKey spqrSalt? sess.spqrSalt? then
                     pure (sess.deriveMessageKeys, listToMkSaltFn s.mst.mkSaltCache)
                   else evalMkSaltFn (listToMkSaltFn s.mst.mkSaltCache) sess.sid (effectiveHkdfSaltBytes spqrSalt?)
                 else pure (P.deriveMsgKeys sess.mkSeed spqrSalt?, listToMkSaltFn s.mst.mkSaltCache)
               | none => pure (P.deriveMsgKeys sess.mkSeed spqrSalt?, listToMkSaltFn s.mst.mkSaltCache)) =
              Prod.map id listToMkSaltFn <$> evalTypeAMkPure P idx s sess spqrSalt? := by
            unfold evalTypeAMkPure
            cases lookupMkSlot s.slotOfSid sess.sid with
            | none => simp [map_pure]
            | some c =>
              by_cases hLt : c < idx
              · simp only [hLt, ↓reduceIte]
                cases sameSaltKey spqrSalt? sess.spqrSalt?
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  exact hEvalMkc s.mst.mkSaltCache sess.sid (effectiveHkdfSaltBytes spqrSalt?)
                · simp [map_pure]
              · simp [hLt, map_pure]
          rw [hTypeA]
          simp only [bind_map_left, map_bind, bind_assoc, map_pure, Prod.map, id_eq]
          refine bind_congr fun mkPair => ?_
          cases P.aeadDec mkPair.1 p.ad p.msg.aeadCt with
          | none => simp only [pure_bind]; exact congrArg pure (hFin none _ _ _ mkPair.2)
          | some pt =>
            simp only [pure_bind]
            exact congrArg pure (hFin (some (sess.drKey, sess.rk1, sess.ck1_1, pt)) _ _ _ mkPair.2)
  have hSendCanon : ∀ (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes),
      let cs := projCutToCanon P s
      let cs' := { cs with sendCount := cs.sendCount + 1 }
      let mkStD : AuthM5MkState S := { mst := cs.toM5Dummy, sendCount := cs.sendCount, slotOfSid := cs.slotOfSid }
      let s' := { s with sendCount := s.sendCount + 1 }
      (fun r : AuthResponse × AuthM5MkCanonState S => (r.1,
          { r.2 with hyb := (cacheAuthAdvKeysM5 P r.2.toM5Dummy).hyb })) <$>
        (prepareAuthM5SendPure true false P sid u bundle m0 m1 cs.toM5Dummy >>= fun p? =>
          match p? with
          | none => pure (.noneResp, cs')
          | some p => sampleCkG3_7Pure P p.isIdealSend p.ck1_0 >>= fun ckPair =>
              finishPreparedSendMkPure P idx cs.sendCount p ckPair.1 ckPair.2 mkStD >>= fun r =>
                pure (r.1, {
                  hyb := r.2.mst.hyb
                  idealRootCache := r.2.mst.idealRootCache
                  mkSaltFn := cs.mkSaltFn
                  sendCount := r.2.sendCount
                  slotOfSid := r.2.slotOfSid
                })) =
      Prod.map id (projCutToCanon P) <$>
        (prepareAuthM5SendPure true false P sid u bundle m0 m1 s.mst >>= fun p? =>
          match p? with
          | none => pure (.noneResp, s')
          | some p => sampleCkG3_7Pure P p.isIdealSend p.ck1_0 >>= fun ckPair =>
              finishPreparedSendMkPure P idx s.sendCount p ckPair.1 ckPair.2 s) := by
    intro sid u bundle m0 m1 cs cs' mkStD s'
    dsimp only [cs, cs', mkStD, s', projCutToCanon, AuthM5MkCanonState.toM5Dummy]
    rw [show prepareAuthM5SendPure true false P sid u bundle m0 m1
          { hyb := (cacheAuthAdvKeysM5 P s.mst).hyb, idealRootCache := (cacheAuthAdvKeysM5 P s.mst).idealRootCache, mkSaltCache := [] } =
        prepareAuthM5SendPure true false P sid u bundle m0 m1 s.mst from by
          unfold prepareAuthM5SendPure cacheAuthAdvKeysM5; dsimp only; rw [koskBundleOk_cacheM5],
      map_bind, map_bind]
    refine bind_congr fun p? => ?_
    cases p? with
    | none => simp [map_pure, projCutToCanon, cacheAuthAdvKeysM5, List.map_map, Function.comp_def]
    | some p =>
      rw [map_bind, map_bind]; refine bind_congr fun ckPair => ?_
      unfold finishPreparedSendMkPure
      cases P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
      | none => simp [map_pure, projCutToCanon, cacheAuthAdvKeysM5, List.map_map, Function.comp_def]
      | some sp =>
        rcases sp with ⟨_, _, _⟩; dsimp only
        simp only [map_bind, bind_assoc, pure_bind, map_pure, Prod.map, id_eq]
        refine bind_congr fun mk => ?_
        simp only [finishAuthM5SendNoP]
        cases p.peerPrincipal?.isSome <;>
          simp [projCutToCanon, cacheAuthAdvKeysM5, List.map_map, Function.comp_def]
  cases gq with
  | sendOPK u i bundle m0 m1 =>
    unfold authM5MkCanonStep authM5MkCutStep; dsimp only
    cases hOpk : bundle.opkB? with
    | none =>
      simp [Option.isNone, map_pure, projCutToCanon, AuthM5MkCanonState.toM5Dummy, cacheAuthAdvKeysM5, List.map_map,
          Function.comp_def]
    | some _ =>
      simp only [Option.isNone, Bool.false_eq_true, ↓reduceIte]; exact hSendCanon (.sendOPK u i) u bundle m0 m1
  | sendNoOPK u i bundle m0 m1 =>
    unfold authM5MkCanonStep authM5MkCutStep; dsimp only
    cases hOpk : bundle.opkB? with
    | some _ =>
      simp [Option.isSome, map_pure, projCutToCanon, AuthM5MkCanonState.toM5Dummy, cacheAuthAdvKeysM5, List.map_map,
          Function.comp_def]
    | none =>
      simp only [Option.isSome, Bool.false_eq_true, ↓reduceIte]; exact hSendCanon (.sendNoOPK u i) u bundle m0 m1
  | recvOPK k j o msg =>
    unfold authM5MkCanonStep authM5MkCutStep; dsimp only [projCutToCanon, AuthM5MkCanonState.toM5Dummy]
    rw [show ({
          hyb := (cacheAuthAdvKeysM5 P s.mst).hyb, idealRootCache := (cacheAuthAdvKeysM5 P s.mst).idealRootCache,
          mkSaltCache := [] } : AuthM5State S) = { (cacheAuthAdvKeysM5 P s.mst) with mkSaltCache := [] } from rfl,
      prepareAuthM5RecvOPKPure_cache_mkc]
    cases prepareAuthM5RecvOPKPure true P k j o msg s.mst with
    | none => simp [map_pure, projCutToCanon, cacheAuthAdvKeysM5, List.map_map, Function.comp_def]
    | some p => exact hRecvCanon p
  | recvNoOPK k j l msg =>
    unfold authM5MkCanonStep authM5MkCutStep; dsimp only [projCutToCanon, AuthM5MkCanonState.toM5Dummy]
    rw [show ({
          hyb := (cacheAuthAdvKeysM5 P s.mst).hyb, idealRootCache := (cacheAuthAdvKeysM5 P s.mst).idealRootCache,
          mkSaltCache := [] } : AuthM5State S) = { (cacheAuthAdvKeysM5 P s.mst) with mkSaltCache := [] } from rfl,
      prepareAuthM5RecvNoOPKPure_cache_mkc]
    cases prepareAuthM5RecvNoOPKPure true P k j l msg s.mst with
    | none => simp [map_pure, projCutToCanon, cacheAuthAdvKeysM5, List.map_map, Function.comp_def]
    | some p => exact hRecvCanon p
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
  | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
    exact authM5MkCut_eq_canon_other S P idx _ s ⟨by simp [isAuthSendQuery], by simp [isAuthRecvQuery]⟩

private def prfMkRandChal :
    QueryImpl prfMsgKeysSpec (StateT (List (List.Vector UInt8 32 × MessageKeys)) ProbComp) :=
  fun (.derive salt) => do
    let cache ← get
    match cache.find? (fun (s, _) => s == salt) with
    | some (_, out) => return out
    | none =>
      let out ← liftM sampleMessageKeys80
      set ((salt, out) :: cache)
      return out

set_option maxHeartbeats 600000 in
private theorem prfMkSend_rand_branch_recv {S : Setup} (P : Primitives) (idx : Nat)
    (s : AuthM5MkState S) (prfCache : List (List.Vector UInt8 32 × MessageKeys))
    (hInv : MkRandCacheInv P idx s prfCache)
    (p : PreparedAuthM5Recv S)
    (hTag : p.tag.hstDec = p.hstDec)
    (hVP : ValidAuthM5 S P { hyb := p.hstDec })
    (hBase : p.tag.hstDec.base = s.mst.hyb.base)
    (hIdeal : p.tag.hstDec.idealSessions = s.mst.hyb.idealSessions)
    (hHst : p.hstDec = p.tag.hstDec)
    (hMatch : p.matchedSess? = s.mst.hyb.idealSessions.find?
      (matchIdealAuthHandshake P p.kEntry.ikAPk p.bEntry.spkPk p.opkPk? p.bEntry.pqspkPk p.msg.hdr))
    (hSameEph : p.sameEph = match p.matchedSess? with
      | some sess => P.pow8 p.msg.ephAPk == P.pow8 sess.ephAPk
      | none => false)
    (hDhR : p.dhRatchet = P.x25519 p.bEntry.spkSk p.msg.ephAPk)
    (hAd : p.ad = firstMsgAD p.msg.hdr.ikAPk p.kEntry.ikAPk p.msg.ephAPk p.msg.pqRatchetMsg) :
    let randChal := prfMkRandChal
    let fullImpl :=
      (primBaseImpl P).liftTarget (StateT (List (List.Vector UInt8 32 × MessageKeys)) ProbComp) + randChal
    let cs := projRandToCanon P idx (s, prfCache)
    let lhs := (fun y => (y.1.1, (y.1.2, y.2))) <$>
      (simulateQ fullImpl (evalAuthM5RecvScheduleMkChal idx s p >>= fun schedRes =>
        embedPrim (p.tag.finishPrim true schedRes) >>= fun r =>
          pure (r.1, { s with mst := r.2 }))).run prfCache
    let rhs := (fun r : AuthResponse × AuthM5MkCanonState S =>
        (r.1, { r.2 with hyb := (cacheAuthAdvKeysM5 P r.2.toM5Dummy).hyb })) <$>
      authM5MkCanonRecvTail P (idx + 1) cs p
    (rhs = Prod.map id (projRandToCanon P idx) <$> lhs) ∧
    (∀ x ∈ support lhs, MkRandCacheInv P idx x.2.1 x.2.2) := by
  intro randChal fullImpl cs lhs rhs
  dsimp only [lhs, rhs, cs]
  have hCacheSelf : cacheAuthAdvKeysM5 P s.mst = s.mst :=
    cacheAuthAdvKeysM5_eq_self_of_valid P s.mst hInv.advPow8
  have hMapAdvSelf : s.mst.hyb.base.advKeys.map (fun (_, pk) => (P.pow8 pk, pk)) = s.mst.hyb.base.advKeys :=
    advKeys_map_eq_self_of_valid P s.mst.hyb.base.advKeys hInv.advPow8
  have hUniqueTarget := mkSlotInv_unique_target hInv.slotInv idx
  have hFinAdv : ∀ schedRes,
      ValidAdvKeysPow8 P (p.tag.finishPure true P schedRes).2.hyb.base.advKeys ∧
      (p.tag.finishPure true P schedRes).2.hyb.base.advKeys.map (fun (_, pk) => (P.pow8 pk, pk)) =
        (p.tag.finishPure true P schedRes).2.hyb.base.advKeys ∧
      (p.tag.finishPure true P schedRes).2.hyb.idealSessions = s.mst.hyb.idealSessions ∧
      (p.tag.finishPure true P schedRes).2.mkSaltCache = schedRes.2.2.2.2 := by
    intro schedRes
    obtain ⟨_, hAdvEq, hIdEq, hMkEq⟩ := authM5RecvTag_finishPure_fields P p.tag schedRes
    rw [hAdvEq, hBase, hIdEq, hIdeal]
    exact ⟨hInv.advPow8, hMapAdvSelf, rfl, hMkEq⟩
  have hFinHybEq := authM5RecvTag_finishPure_mkc_irrel P p.tag
  have hInvOfUnchSr : ∀ (sr : AuthM5RecvScheduleRes S), sr.2.2.2.2 = s.mst.mkSaltCache →
      MkRandCacheInv P idx { s with mst := (p.tag.finishPure true P sr).2 } prfCache := by
    intro sr hMkcEq
    obtain ⟨hAdv', _, hIdEq, hMkEq⟩ := hFinAdv sr
    exact {
      valid := authM5RecvTag_finishPure_preserves_valid true P p.tag sr (hTag ▸ hVP),
      advPow8 := hAdv',
      slotInv := mkSlotInv_recvFinish hInv.slotInv P p.tag sr (by rw [hBase]) hIdeal
        (fun e he => by rw [hMkcEq] at he; exact hInv.slotInv.mkc_used e he),
      empty_if := fun hNo => hInv.empty_if (fun sess' hs => hNo sess' (hIdEq.symm ▸ hs)),
      has_salt0 := fun sess' hs hSl => hInv.has_salt0 sess' (hIdEq ▸ hs) hSl,
      no_mkc_idx := fun sess' hs hSl e he => by
        rw [hMkEq, hMkcEq] at he; exact hInv.no_mkc_idx sess' (hIdEq ▸ hs) hSl e he }
  rw [simulateQ_bind, StateT.run_bind]
  have hContSim : ∀ sr c',
      (simulateQ fullImpl (embedPrim (p.tag.finishPrim true sr) >>= fun r => pure (r.1, { s with mst := r.2 }))).run c' =
      pure (((p.tag.finishPure true P sr).1, { s with mst := (p.tag.finishPure true P sr).2 }), c') := by
    intro sr c'
    have hVTag : ValidAuthM5 S P { hyb := p.tag.hstDec } := hTag ▸ hVP
    have hSum := hVTag.sum_lengths_le
    rw [simulateQ_bind, StateT.run_bind, simulateQ_embedPrim_stateT P randChal,
      simulateQ_authM5RecvTag_finishPrim true P p.tag sr
        hVTag.principals_le (Nat.le_trans hVTag.sentOPK_le (by omega))
        (Nat.le_trans hVTag.sentNoOPK_le (by omega)),
      map_pure, pure_bind, simulateQ_pure, StateT.run_pure]
  simp_rw [hContSim, map_bind, map_pure]
  have hNonTypeA :
      (let lhsN := (simulateQ fullImpl (embedPrim
          (evalAuthM5RecvScheduleG3_7Prim { s.mst with hyb := p.hstDec } p))).run prfCache >>=
          fun x => pure ((p.tag.finishPure true P x.1).1, ({ s with mst := (p.tag.finishPure true P x.1).2 }, x.2))
       let rhsN := (fun r : AuthResponse × AuthM5MkCanonState S =>
            (r.1, { r.2 with hyb := (cacheAuthAdvKeysM5 P r.2.toM5Dummy).hyb })) <$>
          (((fun r => (r.1, r.2.1, r.2.2.1, r.2.2.2.1, (projRandToCanon P idx (s, prfCache)).mkSaltFn)) <$>
            evalAuthM5RecvSchedule .g3_7_send P { (projRandToCanon P idx (s, prfCache)).toM5Dummy with hyb := p.hstDec }
              p.kEntry p.bEntry p.opkPk? p.secrets p.msg) >>= fun sr =>
            let (resp, mst') := p.tag.finishPure true P (sr.1, sr.2.1, sr.2.2.1, sr.2.2.2.1, [])
            pure (resp, ({
              hyb := mst'.hyb, idealRootCache := mst'.idealRootCache, mkSaltFn := sr.2.2.2.2,
              sendCount := (projRandToCanon P idx (s, prfCache)).sendCount,
              slotOfSid := (projRandToCanon P idx (s, prfCache)).slotOfSid } : AuthM5MkCanonState S)))
       (rhsN = Prod.map id (projRandToCanon P idx) <$> lhsN) ∧
       (∀ x ∈ support lhsN, MkRandCacheInv P idx x.2.1 x.2.2)) := by
    dsimp only
    rw [simulateQ_embedPrim_stateT P randChal,
      simulateQ_evalAuthM5RecvScheduleG3_7Prim P _ p (by rw [hHst, hIdeal, hMatch]) hSameEph hDhR hAd]
    have hSchedD : evalAuthM5RecvSchedule .g3_7_send P
        { (projRandToCanon P idx (s, prfCache)).toM5Dummy with hyb := p.hstDec }
        p.kEntry p.bEntry p.opkPk? p.secrets p.msg =
        (fun r => (r.1, r.2.1, r.2.2.1, r.2.2.2.1, [])) <$>
          evalAuthM5RecvSchedule .g3_7_send P { s.mst with hyb := p.hstDec }
            p.kEntry p.bEntry p.opkPk? p.secrets p.msg := by
      have h1 := evalAuthM5RecvSchedule_g3_7_mkc_clear P s.mst p.hstDec p.hstDec.base.advKeys
        p.kEntry p.bEntry p.opkPk? p.secrets p.msg
      dsimp only [projRandToCanon, AuthM5MkCanonState.toM5Dummy]
      rw [hCacheSelf]; exact h1
    constructor
    · rw [hSchedD, map_bind, map_bind, bind_map_left, bind_map_left, bind_map_left]
      refine bind_congr_of_support (evalAuthM5RecvSchedule .g3_7_send P { s.mst with hyb := p.hstDec }
        p.kEntry p.bEntry p.opkPk? p.secrets p.msg) _ _ (fun sr hsr => ?_)
      have hMkcEq := evalAuthM5RecvSchedule_g3_7_mkc_eq P _ _ _ _ _ _ hsr
      rcases sr with ⟨res?, rc', rrc', irc', mkc'⟩; dsimp only at hMkcEq; subst hMkcEq
      obtain ⟨hF1, hF2, hF3⟩ := hFinHybEq res? rc' rrc' irc' s.mst.mkSaltCache
      obtain ⟨_, hAdvM, hIdEq, hMkEq⟩ := hFinAdv (res?, rc', rrc', irc', s.mst.mkSaltCache)
      simp only [map_pure, Prod.map, id_eq, projRandToCanon, AuthM5MkCanonState.toM5Dummy, cacheAuthAdvKeysM5]
      dsimp only at hF1 hF2 hF3 hAdvM hIdEq hMkEq
      rw [hF1, hF2, hF3, hAdvM, hIdEq, hMkEq]
    · intro x hx
      rw [bind_map_left] at hx
      simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
      rcases hx with ⟨sr, hsr, rfl⟩
      exact hInvOfUnchSr sr (evalAuthM5RecvSchedule_g3_7_mkc_eq P { s.mst with hyb := p.hstDec } _ _ _ _ _ hsr)
  -- Dispatch on `p.matchedSess?` and `p.sameEph`:
  unfold evalAuthM5RecvScheduleMkChal authM5MkCanonRecvTail
  cases hm : p.matchedSess? with
  | none => simpa only [map_bind, map_pure] using hNonTypeA
  | some sess =>
    rw [hm] at hMatch
    have hsMem : sess ∈ s.mst.hyb.idealSessions := List.mem_of_find?_eq_some hMatch.symm
    cases heph : p.sameEph
    · simp only [Bool.false_eq_true, ↓reduceIte]; simpa only [map_bind, map_pure] using hNonTypeA
    · -- Type (a) receive matching `sess`: the key branch!
      simp only [↓reduceIte]
      unfold evalTypeARecvMkChal
      rw [simulateQ_bind, StateT.run_bind, simulateQ_embedPrim_stateT P randChal,
        simulateQ_primQ_spqrInitRecv_m5, map_pure, pure_bind]
      cases P.spqrInitRecv sess.drKey.pqrKey p.msg.pqRatchetMsg with
      | none =>
        simp only [simulateQ_pure, StateT.run_pure, pure_bind, map_pure, Prod.map, id_eq]
        obtain ⟨hF1, hF2, hF3⟩ := hFinHybEq none s.mst.hyb.base.roCache s.mst.hyb.base.rootRoCache
          s.mst.idealRootCache s.mst.mkSaltCache
        obtain ⟨_, hAdvM, hIdEq, hMkEq⟩ := hFinAdv (none, s.mst.hyb.base.roCache,
          s.mst.hyb.base.rootRoCache, s.mst.idealRootCache, s.mst.mkSaltCache)
        constructor
        · simp only [projRandToCanon, AuthM5MkCanonState.toM5Dummy, cacheAuthAdvKeysM5]
          dsimp only at hF1 hF2 hF3 hAdvM hIdEq hMkEq; rw [hF1, hF2, hF3, hAdvM, hIdEq, hMkEq]
        · intro x hx; simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx
          exact hInvOfUnchSr _ rfl
      | some sp =>
        rcases sp with ⟨_, spqrSalt?⟩; dsimp only
        rw [simulateQ_bind, StateT.run_bind]
        have hAeadSim : ∀ (mkPair : MessageKeys × List ((SessionId S × List.Vector UInt8 32) × MessageKeys)) c',
            (simulateQ fullImpl (embedPrim (primQ (.aeadDec mkPair.1 p.ad p.msg.aeadCt)) >>= fun pt? =>
              match pt? with
              | none => pure (none, s.mst.hyb.base.roCache, s.mst.hyb.base.rootRoCache, s.mst.idealRootCache, mkPair.2)
              | some pt => pure (some (sess.drKey, sess.rk1, sess.ck1_1, pt),
                  s.mst.hyb.base.roCache, s.mst.hyb.base.rootRoCache, s.mst.idealRootCache, mkPair.2))).run c' =
            pure ((match P.aeadDec mkPair.1 p.ad p.msg.aeadCt with
              | none => (none, s.mst.hyb.base.roCache, s.mst.hyb.base.rootRoCache, s.mst.idealRootCache, mkPair.2)
              | some pt => (some (sess.drKey, sess.rk1, sess.ck1_1, pt),
                  s.mst.hyb.base.roCache, s.mst.hyb.base.rootRoCache, s.mst.idealRootCache, mkPair.2)), c') := by
          intro mkPair c'
          rw [simulateQ_bind, StateT.run_bind, simulateQ_embedPrim_stateT P randChal,
            simulateQ_primQ_aeadDec_m5, map_pure, pure_bind]
          cases P.aeadDec mkPair.1 p.ad p.msg.aeadCt <;> simp [StateT.run_pure]
        simp_rw [hAeadSim, bind_assoc, pure_bind]
        have hPostEq : ∀ (mk : MessageKeys) (mkc' : List ((SessionId S × List.Vector UInt8 32) × MessageKeys))
            (prfCache' : List (List.Vector UInt8 32 × MessageKeys))
            (fn' : (SessionId S × List.Vector UInt8 32) → Option MessageKeys),
            (∀ k, fn' k = (projRandToCanon P idx ({ s with mst := { s.mst with mkSaltCache := mkc' } }, prfCache')).mkSaltFn k) →
            (let res? := (P.aeadDec mk p.ad p.msg.aeadCt).map (fun pt => (sess.drKey, sess.rk1, sess.ck1_1, pt))
             let rL := p.tag.finishPure true P (res?, s.mst.hyb.base.roCache, s.mst.hyb.base.rootRoCache, s.mst.idealRootCache, [])
             let rR := p.tag.finishPure true P (res?, s.mst.hyb.base.roCache, s.mst.hyb.base.rootRoCache, s.mst.idealRootCache, mkc')
             (rL.1, {
               hyb := (cacheAuthAdvKeysM5 P { hyb := rL.2.hyb, idealRootCache := rL.2.idealRootCache, mkSaltCache := [] }).hyb
               idealRootCache := rL.2.idealRootCache
               mkSaltFn := fn'
               sendCount := s.sendCount
               slotOfSid := s.slotOfSid
             }) = (rR.1, projRandToCanon P idx ({ s with mst := rR.2 }, prfCache'))) := by
          intro mk mkc' prfCache' fn' hFnEq; dsimp only
          let res? := (P.aeadDec mk p.ad p.msg.aeadCt).map (fun pt => (sess.drKey, sess.rk1, sess.ck1_1, pt))
          obtain ⟨hF1, hF2, hF3⟩ :=
            hFinHybEq res? s.mst.hyb.base.roCache s.mst.hyb.base.rootRoCache s.mst.idealRootCache mkc'
          obtain ⟨_, _, hIdEq, hMkEq⟩ := hFinAdv (res?, s.mst.hyb.base.roCache, s.mst.hyb.base.rootRoCache,
              s.mst.idealRootCache, mkc')
          dsimp only at hF1 hF2 hF3 hIdEq hMkEq
          have hFn' : fn' = (projRandToCanon P idx ({ s with mst := (p.tag.finishPure true P
              (res?, s.mst.hyb.base.roCache, s.mst.hyb.base.rootRoCache, s.mst.idealRootCache, mkc')).2 }, prfCache')).mkSaltFn := by
            funext k; rw [hFnEq k]; unfold projRandToCanon cacheAuthAdvKeysM5; dsimp only; rw [hIdEq, hMkEq]
          rw [hF1, hF2, hF3, hFn']; unfold projRandToCanon cacheAuthAdvKeysM5; dsimp only
        have hCloseDet : ∀ (mk : MessageKeys),
            let resSr := match P.aeadDec mk p.ad p.msg.aeadCt with
              | none =>
                (none, s.mst.hyb.base.roCache, s.mst.hyb.base.rootRoCache, s.mst.idealRootCache, s.mst.mkSaltCache)
              | some pt => (some (sess.drKey, sess.rk1, sess.ck1_1, pt),
                  s.mst.hyb.base.roCache, s.mst.hyb.base.rootRoCache, s.mst.idealRootCache, s.mst.mkSaltCache)
            (((match P.aeadDec mk p.ad p.msg.aeadCt with
              | none => pure (none, (cacheAuthAdvKeysM5 P s.mst).hyb.base.roCache,
                  (cacheAuthAdvKeysM5 P s.mst).hyb.base.rootRoCache,
                  (cacheAuthAdvKeysM5 P s.mst).idealRootCache, (projRandToCanon P idx (s, prfCache)).mkSaltFn)
              | some pt => pure (some (sess.drKey, sess.rk1, sess.ck1_1, pt),
                  (cacheAuthAdvKeysM5 P s.mst).hyb.base.roCache, (cacheAuthAdvKeysM5 P s.mst).hyb.base.rootRoCache,
                  (cacheAuthAdvKeysM5 P s.mst).idealRootCache, (projRandToCanon P idx (s,
                      prfCache)).mkSaltFn)) : ProbComp _) >>= fun sr =>
                let rL := p.tag.finishPure true P (sr.1, sr.2.1, sr.2.2.1, sr.2.2.2.1, [])
                pure (rL.1, ({
                  hyb := (cacheAuthAdvKeysM5 P { hyb := rL.2.hyb, idealRootCache := rL.2.idealRootCache, mkSaltCache := [] }).hyb,
                  idealRootCache := rL.2.idealRootCache, mkSaltFn := sr.2.2.2.2, sendCount := s.sendCount, slotOfSid := s.slotOfSid } : AuthM5MkCanonState S))) =
            Prod.map id (projRandToCanon P idx) <$> (pure ((p.tag.finishPure true P resSr).1,
                ({ s with mst := (p.tag.finishPure true P resSr).2 }, prfCache)) : ProbComp _) ∧
            (∀ x ∈ support (pure ((p.tag.finishPure true P resSr).1,
                ({ s with mst := (p.tag.finishPure true P resSr).2 }, prfCache)) : ProbComp _),
              MkRandCacheInv P idx x.2.1 x.2.2) := by
          intro mk; dsimp only
          have hP := hPostEq mk s.mst.mkSaltCache prfCache (projRandToCanon P idx (s, prfCache)).mkSaltFn (fun _ => rfl)
          constructor
          · cases hDec : P.aeadDec mk p.ad p.msg.aeadCt <;>
              (simp only [hDec, Option.map_none, Option.map_some] at hP
               simp only [pure_bind, map_pure, hCacheSelf, Prod.map, id_eq]; exact congrArg pure hP)
          · intro x hx; simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx
            exact hInvOfUnchSr _ (by cases P.aeadDec mk p.ad p.msg.aeadCt <;> rfl)
        obtain ⟨c, hcSlot, _⟩ := hInv.slotInv.ideal_has_slot sess hsMem
        unfold evalTypeAMkChal
        dsimp only [projRandToCanon, AuthM5MkCanonState.toM5Dummy]
        rw [hcSlot]
        by_cases hLt : c < idx
        · have hLt1 : c < idx + 1 := Nat.lt_succ_of_lt hLt
          simp only [hLt, hLt1, ↓reduceIte]
          cases hSame : sameSaltKey spqrSalt? sess.spqrSalt?
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [simulateQ_embedPrim_stateT P randChal, simulateQ_embedUnif, bind_map_left]
            have hNotTgt : ∀ sStar, s.mst.hyb.idealSessions.find?
                (fun x => lookupMkSlot s.slotOfSid x.sid == some idx) = some sStar →
                (sess.sid == sStar.sid) = false := by
              intro sStar hFind
              have hSl := beq_iff_eq.mp (List.find?_eq_some_iff_append.mp hFind).1
              apply beq_false_of_ne; intro hEqSid
              rw [hEqSid, hSl] at hcSlot; injection hcSlot with hC; omega
            have hEvalFn : evalMkSaltFn (projRandToCanon P idx (s, prfCache)).mkSaltFn
                sess.sid (effectiveHkdfSaltBytes spqrSalt?) =
                (fun mkPair => (mkPair.1, (projRandToCanon P idx
                  ({ s with mst := { s.mst with mkSaltCache := mkPair.2 } }, prfCache)).mkSaltFn)) <$>
                  evalMkSaltCache s.mst.mkSaltCache sess.sid (effectiveHkdfSaltBytes spqrSalt?) := by
              unfold evalMkSaltFn evalMkSaltCache projRandToCanon listToMkSaltFn
              dsimp only [cacheAuthAdvKeysM5]
              cases hFind : s.mst.hyb.idealSessions.find? (fun x => lookupMkSlot s.slotOfSid x.sid == some idx) with
              | none =>
                cases s.mst.mkSaltCache.find? (fun e => e.1 == (sess.sid, effectiveHkdfSaltBytes spqrSalt?)) with
                | some _ => simp [map_pure]
                | none =>
                  simp only [Option.map_none, map_bind, map_pure]
                  refine bind_congr fun out => ?_
                  congr 1; congr 1; funext k; simp only [List.find?_cons]
                  cases h1 : ((sess.sid, effectiveHkdfSaltBytes spqrSalt?) == k)
                  · have h2 : (k == (sess.sid, effectiveHkdfSaltBytes spqrSalt?)) = false := by
                      cases h3 : (k == (sess.sid, effectiveHkdfSaltBytes spqrSalt?))
                      · rfl
                      · rw [beq_iff_eq.mp h3, beq_self_eq_true] at h1; cases h1
                    simp only [h2, Bool.false_eq_true, ↓reduceIte]
                  · rw [beq_iff_eq.mp h1]; simp
              | some sStar =>
                have hNeS := hNotTgt sStar hFind
                simp only [hNeS, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                cases s.mst.mkSaltCache.find? (fun e => e.1 == (sess.sid, effectiveHkdfSaltBytes spqrSalt?)) with
                | some _ => simp [map_pure]
                | none =>
                  simp only [Option.map_none, map_bind, map_pure]
                  refine bind_congr fun out => ?_
                  congr 1; congr 1; funext k
                  cases h1 : (k == (sess.sid, effectiveHkdfSaltBytes spqrSalt?))
                  · have h2 : ((sess.sid, effectiveHkdfSaltBytes spqrSalt?) == k) = false := by
                      cases h3 : ((sess.sid, effectiveHkdfSaltBytes spqrSalt?) == k)
                      · rfl
                      · rw [beq_iff_eq.mp h3, beq_self_eq_true] at h1; cases h1
                    simp only [Bool.false_eq_true, ↓reduceIte, List.find?_cons, h2]
                  · have hEqK := beq_iff_eq.mp h1; subst hEqK
                    simp only [↓reduceIte, hNeS, Bool.false_and, Bool.false_eq_true,
                      List.find?_cons, beq_self_eq_true, Option.map_some]
            constructor
            · dsimp only [projRandToCanon] at hEvalFn
              rw [hEvalFn]; simp only [bind_map_left, map_bind]
              refine bind_congr fun mkPair => ?_
              have hP := hPostEq mkPair.1 mkPair.2 prfCache
                (projRandToCanon P idx ({ s with mst := { s.mst with mkSaltCache := mkPair.2 } }, prfCache)).mkSaltFn
                (fun _ => rfl)
              cases hDec : P.aeadDec mkPair.1 p.ad p.msg.aeadCt <;>
                (simp only [hDec, Option.map_none, Option.map_some] at hP
                 simp only [pure_bind, map_pure, Prod.map, id_eq, hCacheSelf]; exact congrArg pure hP)
            · intro x hx
              simp only [MonadAttach.mem_support_bind, support_map, Set.mem_image,
                support_pure, Set.mem_singleton_iff] at hx
              rcases hx with ⟨_, ⟨mkPair, hMkP, rfl⟩, rfl⟩
              let hSr := match P.aeadDec mkPair.1 p.ad p.msg.aeadCt with
                | none => (none, s.mst.hyb.base.roCache, s.mst.hyb.base.rootRoCache, s.mst.idealRootCache, mkPair.2)
                | some pt => (some (sess.drKey, sess.rk1, sess.ck1_1, pt),
                    s.mst.hyb.base.roCache, s.mst.hyb.base.rootRoCache, s.mst.idealRootCache, mkPair.2)
              obtain ⟨hAdv', _, hIdEq, hMkEq⟩ := hFinAdv hSr
              have hMkcSub := evalMkSaltCache_support_mem _ _ _ hMkP
              have hMkc2Eq : hSr.2.2.2.2 = mkPair.2 := by
                dsimp only [hSr]; cases P.aeadDec mkPair.1 p.ad p.msg.aeadCt <;> rfl
              exact {
                valid := authM5RecvTag_finishPure_preserves_valid true P p.tag hSr (hTag ▸ hVP),
                advPow8 := hAdv',
                slotInv := mkSlotInv_recvFinish hInv.slotInv P p.tag hSr (by rw [hBase]) hIdeal
                  (fun e he => by
                    rw [hMkc2Eq] at he
                    rcases hMkcSub e he with he' | hEq
                    · exact hInv.slotInv.mkc_used e he'
                    · rw [hEq]; exact hInv.slotInv.ideal_used sess hsMem),
                empty_if := fun hNo => hInv.empty_if (fun sess' hs => hNo sess' (hIdEq.symm ▸ hs)),
                has_salt0 := fun sess' hs hSl => hInv.has_salt0 sess' (hIdEq ▸ hs) hSl,
                no_mkc_idx := fun sess' hs hSl e he => by
                  rw [hMkEq, hMkc2Eq] at he
                  rcases hMkcSub e he with he' | hEq
                  · exact hInv.no_mkc_idx sess' (hIdEq ▸ hs) hSl e he'
                  · rw [hEq]; dsimp only; intro hSidEq
                    rw [hSidEq, hSl] at hcSlot; injection hcSlot with hC; omega }
          · simp only [↓reduceIte, simulateQ_pure, StateT.run_pure, pure_bind, map_bind, map_pure]
            simpa only [projRandToCanon, AuthM5MkCanonState.toM5Dummy, map_pure] using hCloseDet sess.deriveMessageKeys
        · by_cases hEq : c = idx
          · subst hEq
            have hFindSess : s.mst.hyb.idealSessions.find?
                (fun x => lookupMkSlot s.slotOfSid x.sid == some c) = some sess := by
              cases hf : s.mst.hyb.idealSessions.find? (fun x => lookupMkSlot s.slotOfSid x.sid == some c) with
              | none => have hNo := (List.find?_eq_none.mp hf) sess hsMem; simp [hcSlot] at hNo
              | some sStar =>
                have hSl := beq_iff_eq.mp (List.find?_eq_some_iff_append.mp hf).1
                congr 1; exact hUniqueTarget sStar sess (List.mem_of_find?_eq_some hf) hsMem hSl hcSlot
            simp only [Nat.lt_irrefl, Nat.lt_succ_self, beq_self_eq_true, ↓reduceIte,
              simulateQ_bind, StateT.run_bind]
            rw [simulateQ_mkChalQ_stateT P randChal]
            cases hSame : sameSaltKey spqrSalt? sess.spqrSalt?
            · have hNeSalt : (effectiveHkdfSaltBytes spqrSalt? != effectiveHkdfSaltBytes sess.spqrSalt?) = true := by
                simp only [sameSaltKey, beq_eq_false_iff_ne] at hSame; exact bne_iff_ne.mpr hSame
              simp only [Bool.false_eq_true, ↓reduceIte]
              dsimp only [randChal, prfMkRandChal]
              simp only [StateT.run_bind, StateT.run_get, StateT.run_pure, simulateQ_pure, bind_assoc, pure_bind]
              have hEvalFn : evalMkSaltFn (projRandToCanon P c (s, prfCache)).mkSaltFn
                  sess.sid (effectiveHkdfSaltBytes spqrSalt?) =
                  (match prfCache.find? (fun e => e.1 == effectiveHkdfSaltBytes spqrSalt?) with
                   | some (_, out) => pure (out, (projRandToCanon P c (s, prfCache)).mkSaltFn)
                   | none =>
                     sampleMessageKeys80 >>= fun out =>
                       pure (out, (projRandToCanon P c
                         (s, (effectiveHkdfSaltBytes spqrSalt?, out) :: prfCache)).mkSaltFn)) := by
                unfold evalMkSaltFn projRandToCanon
                simp only [hFindSess, beq_self_eq_true, hNeSalt, Bool.and_self, ↓reduceIte]
                cases hP : prfCache.find? (fun e => e.1 == effectiveHkdfSaltBytes spqrSalt?) with
                | some _ => simp
                | none =>
                  simp only [Option.map_none]
                  refine bind_congr fun out => ?_
                  congr 1; congr 1; funext k
                  cases h1 : (k == (sess.sid, effectiveHkdfSaltBytes spqrSalt?))
                  · simp only [Bool.false_eq_true, ↓reduceIte]
                    cases hK1 : (k.1 == sess.sid)
                    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                    · cases hK2 : (k.2 != effectiveHkdfSaltBytes sess.spqrSalt?)
                      · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                      · simp only [Bool.true_and, ↓reduceIte, List.find?_cons]
                        have hNeK2 : (effectiveHkdfSaltBytes spqrSalt? == k.2) = false := by
                          cases h3 : (effectiveHkdfSaltBytes spqrSalt? == k.2)
                          · rfl
                          · have hKeq : k = (sess.sid, effectiveHkdfSaltBytes spqrSalt?) :=
                              Prod.ext (beq_iff_eq.mp hK1) (beq_iff_eq.mp h3).symm
                            rw [hKeq, beq_self_eq_true] at h1; cases h1
                        simp only [hNeK2]
                  · have hEqK := beq_iff_eq.mp h1; subst hEqK
                    simp only [↓reduceIte, beq_self_eq_true, hNeSalt, Bool.and_self, List.find?_cons, Option.map_some]
              dsimp only [projRandToCanon] at hEvalFn
              rw [hEvalFn]
              cases hP : prfCache.find? (fun e => e.1 == effectiveHkdfSaltBytes spqrSalt?) with
              | some pair =>
                simp only [StateT.run_pure, pure_bind, map_bind, map_pure]
                simpa only [projRandToCanon, AuthM5MkCanonState.toM5Dummy, map_pure] using hCloseDet pair.2
              | none =>
                simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
                  StateT.run_pure, bind_assoc, pure_bind, map_bind]
                constructor
                · refine bind_congr fun out => ?_
                  have hPost := hPostEq out s.mst.mkSaltCache
                    ((effectiveHkdfSaltBytes spqrSalt?, out) :: prfCache)
                    (projRandToCanon P c (s, (effectiveHkdfSaltBytes spqrSalt?, out) :: prfCache)).mkSaltFn
                    (fun _ => rfl)
                  cases hDec : P.aeadDec out p.ad p.msg.aeadCt <;>
                    (simp only [hDec, Option.map_none, Option.map_some] at hPost
                     simp only [pure_bind, map_pure, Prod.map, id_eq, hCacheSelf]; exact congrArg pure hPost)
                · intro x hx
                  simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
                  rcases hx with ⟨out, _, rfl⟩
                  let hSr := match P.aeadDec out p.ad p.msg.aeadCt with
                    | none => (none, s.mst.hyb.base.roCache, s.mst.hyb.base.rootRoCache, s.mst.idealRootCache, s.mst.mkSaltCache)
                    | some pt => (some (sess.drKey, sess.rk1, sess.ck1_1, pt),
                        s.mst.hyb.base.roCache, s.mst.hyb.base.rootRoCache, s.mst.idealRootCache, s.mst.mkSaltCache)
                  obtain ⟨hAdv', _, hIdEq, hMkEq⟩ := hFinAdv hSr
                  have hMkc2Eq : hSr.2.2.2.2 = s.mst.mkSaltCache := by
                    dsimp only [hSr]; cases P.aeadDec out p.ad p.msg.aeadCt <;> rfl
                  exact {
                    valid := authM5RecvTag_finishPure_preserves_valid true P p.tag hSr (hTag ▸ hVP),
                    advPow8 := hAdv',
                    slotInv := mkSlotInv_recvFinish hInv.slotInv P p.tag hSr (by rw [hBase]) hIdeal
                      (fun e he => by rw [hMkc2Eq] at he; exact hInv.slotInv.mkc_used e he),
                    empty_if := fun hNo => False.elim (hNo sess (hIdEq.symm ▸ hsMem) hcSlot),
                    has_salt0 := fun sess' hs hSl => by
                      rw [hUniqueTarget sess' sess (hIdEq ▸ hs) hsMem hSl hcSlot]
                      have hNeS0 : (effectiveHkdfSaltBytes spqrSalt? == effectiveHkdfSaltBytes sess.spqrSalt?) = false := hSame
                      simp only [List.find?_cons, hNeS0]; exact hInv.has_salt0 sess hsMem hcSlot,
                    no_mkc_idx := fun sess' hs hSl e he => by
                      rw [hMkEq, hMkc2Eq] at he; exact hInv.no_mkc_idx sess' (hIdEq ▸ hs) hSl e he }
            · have hEqSalt : effectiveHkdfSaltBytes spqrSalt? = effectiveHkdfSaltBytes sess.spqrSalt? :=
                beq_iff_eq.mp hSame
              have hHit := hInv.has_salt0 sess hsMem hcSlot
              rw [← hEqSalt] at hHit
              simp only [↓reduceIte, randChal, prfMkRandChal, StateT.run_bind, StateT.run_get, StateT.run_pure,
                hHit, simulateQ_pure, pure_bind, map_bind, map_pure]
              simpa only [projRandToCanon, AuthM5MkCanonState.toM5Dummy,
                  map_pure] using hCloseDet sess.deriveMessageKeys
          · have hNotLt1 : ¬ c < idx + 1 := by omega
            have hNeB : (c == idx) = false := beq_false_of_ne hEq
            simp only [hLt, hNotLt1, hNeB, Bool.false_eq_true, ↓reduceIte, simulateQ_bind, StateT.run_bind]
            rw [simulateQ_embedPrim_stateT P randChal, simulateQ_primQ_deriveMsgKeys_m5, map_pure]
            simp only [pure_bind, simulateQ_pure, StateT.run_pure, map_bind, map_pure]
            simpa only [projRandToCanon, AuthM5MkCanonState.toM5Dummy,
                map_pure] using hCloseDet (P.deriveMsgKeys sess.mkSeed spqrSalt?)

set_option maxHeartbeats 800000 in
private theorem prfMkSend_rand_branch_eq (S : Setup) (P : Primitives) (idx : Nat)
    (A : AuthAdversary S) :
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
    (do
      let secb ← $ᵗ Bool
      let fullImpl :=
        (primBaseImpl P).liftTarget (StateT (List (List.Vector UInt8 32 × MessageKeys)) ProbComp) + randChal
      let ((b', finalSt), _) ←
        (simulateQ fullImpl (runWithChalStepM5 (prfMkSendStepChal S idx) A.run (AuthM5MkState.empty S secb))).run []
      let (res, _) ← (simulateQ fullImpl (embedPrim (finalizeAuthM5Prim S true secb b' finalSt.mst))).run []
      pure res) =
    authM5MkCutExp S P (idx + 1) A := by
  intro randChal
  unfold authM5MkCutExp
  refine bind_congr fun secb => ?_
  let fullImpl :=
    (primBaseImpl P).liftTarget (StateT (List (List.Vector UInt8 32 × MessageKeys)) ProbComp) + randChal
  dsimp only
  rw [simulateQ_runWithChalStepM5_stateT P randChal (prfMkSendStepChal S idx) A.run (AuthM5MkState.empty S secb) []]
  rw [bind_map_left]
  rw [authM5MkCut_eq_canon S P (idx + 1) secb A]
  let stepCanonCache : QueryImpl (authSpec S) (StateT (AuthM5MkCanonState S) ProbComp) :=
    fun q => StateT.mk fun cs =>
      (fun r => (r.1, { r.2 with hyb := (cacheAuthAdvKeysM5 P r.2.toM5Dummy).hyb })) <$>
        authM5MkCanonStep S P (idx + 1) q cs
  let flatRandImpl : QueryImpl (authSpec S)
      (StateT (AuthM5MkState S × List (List.Vector UInt8 32 × MessageKeys)) ProbComp) :=
    fun q => StateT.mk fun pair =>
      (fun y => (y.1.1, (y.1.2, y.2))) <$>
        (simulateQ fullImpl (prfMkSendStepChal S idx q pair.1)).run pair.2
  symm
  refine simulateQ_proj_inv_obs_m5 (projRandToCanon P idx)
    (fun pair => MkRandCacheInv P idx pair.1 pair.2)
    flatRandImpl stepCanonCache
    (fun gq pair hInv => ?_)
    A.run (AuthM5MkState.empty S secb, [])
    ⟨validAuthM5_empty S P secb, (fun _ h => by cases h), mkSlotInv_empty S secb,
      fun _ => rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩
    (fun x => (simulateQ fullImpl (embedPrim (finalizeAuthM5Prim S true secb x.1 x.2.1.mst))).run [] >>= fun y => pure y.1)
    (fun x => finalizeAuthM5 S P true secb x.1 x.2.toM5Dummy)
    (fun x hInv => by
      rw [simulateQ_embedPrim_stateT P randChal, bind_map_left,
        simulateQ_finalizeAuthM5Prim S P true secb x.1 x.2.1.mst hInv.valid]
      have hC := cacheAuthAdvKeysM5_eq_self_of_valid P x.2.1.mst hInv.advPow8
      simp only [finalizeAuthM5, projRandToCanon, AuthM5MkCanonState.toM5Dummy, hC, bind_pure])
  rcases pair with ⟨s, prfCache⟩
  dsimp only at hInv
  have hCacheSelf : cacheAuthAdvKeysM5 P s.mst = s.mst :=
    cacheAuthAdvKeysM5_eq_self_of_valid P s.mst hInv.advPow8
  have hMapAdvSelf : s.mst.hyb.base.advKeys.map (fun (_, pk) => (P.pow8 pk, pk)) = s.mst.hyb.base.advKeys :=
    advKeys_map_eq_self_of_valid P s.mst.hyb.base.advKeys hInv.advPow8
  have hRunMk : ∀ {σ : Type} {α : Type} (f : σ → ProbComp (α × σ)) (st : σ),
      (StateT.mk f).run st = f st := fun _ _ => rfl
  have hStepSend : ∀ (sid : SessionId S) (hIsSid : IsSendSessionId S sid)
      (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes),
      let lhs := (fun y => (y.1.1, (y.1.2, y.2))) <$> (simulateQ fullImpl (
        embedPrim (prepareAuthM5SendPrim true false S sid u bundle m0 m1 s.mst) >>= fun p? =>
          match p? with
          | none => pure (.noneResp, { s with sendCount := s.sendCount + 1 })
          | some p =>
            embedPrim (sampleCkG3_7Prim p.isIdealSend p.ck1_0) >>= fun ckPair =>
              finishPreparedSendMkChal idx s.sendCount p ckPair.1 ckPair.2 s)).run prfCache
      let cs := projRandToCanon P idx (s, prfCache)
      let rhs := (fun r => (r.1, { r.2 with hyb := (cacheAuthAdvKeysM5 P r.2.toM5Dummy).hyb })) <$> (
        prepareAuthM5SendPure true false P sid u bundle m0 m1 cs.toM5Dummy >>= fun p? =>
          match p? with
          | none => pure (.noneResp, { cs with sendCount := cs.sendCount + 1 })
          | some p =>
            sampleCkG3_7Pure P p.isIdealSend p.ck1_0 >>= fun ckPair =>
              finishPreparedSendMkPure P (idx + 1) cs.sendCount p ckPair.1 ckPair.2
                { mst := cs.toM5Dummy, sendCount := cs.sendCount, slotOfSid := cs.slotOfSid } >>= fun r =>
                pure (r.1, {
                  hyb := r.2.mst.hyb
                  idealRootCache := r.2.mst.idealRootCache
                  mkSaltFn := cs.mkSaltFn
                  sendCount := r.2.sendCount
                  slotOfSid := r.2.slotOfSid
                }))
      (rhs = Prod.map id (projRandToCanon P idx) <$> lhs) ∧
      (∀ x ∈ support lhs, MkRandCacheInv P idx x.2.1 x.2.2) := by
    intro sid hIsSid u bundle m0 m1
    have hPrepC : prepareAuthM5SendPure true false P sid u bundle m0 m1 (projRandToCanon P idx (s, prfCache)).toM5Dummy =
        prepareAuthM5SendPure true false P sid u bundle m0 m1 s.mst := by
      dsimp only [projRandToCanon, AuthM5MkCanonState.toM5Dummy]; rw [hCacheSelf]; rfl
    have hLhsEq :
        (fun y => (y.1.1, (y.1.2, y.2))) <$> (simulateQ fullImpl (
          embedPrim (prepareAuthM5SendPrim true false S sid u bundle m0 m1 s.mst) >>= fun p? =>
            match p? with
            | none => pure (.noneResp, { s with sendCount := s.sendCount + 1 })
            | some p =>
              embedPrim (sampleCkG3_7Prim p.isIdealSend p.ck1_0) >>= fun ckPair =>
                finishPreparedSendMkChal idx s.sendCount p ckPair.1 ckPair.2 s)).run prfCache =
        (prepareAuthM5SendPure true false P sid u bundle m0 m1 s.mst >>= fun p? =>
          match p? with
          | none => pure (.noneResp, ({ s with sendCount := s.sendCount + 1 }, prfCache))
          | some p =>
            sampleCkG3_7Pure P p.isIdealSend p.ck1_0 >>= fun ckPair =>
              match P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
              | none =>
                pure (.noneResp, ({ s with
                  mst := { s.mst with hyb := { s.mst.hyb with base :=
                    { s.mst.hyb.base with roCache := p.roCache', rootRoCache := p.rootRoCache' } } }
                  sendCount := s.sendCount + 1 }, prfCache))
              | some (_, spqrSalt?, pqRatchetMsg) =>
                (if p.isIdealSend then
                  if s.sendCount < idx then (·, prfCache) <$> sampleMessageKeys80
                  else if s.sendCount == idx then
                    (randChal (.derive (effectiveHkdfSaltBytes spqrSalt?))).run prfCache
                  else pure (P.deriveMsgKeys ckPair.1 spqrSalt?, prfCache)
                 else pure (P.deriveMsgKeys ckPair.1 spqrSalt?, prfCache)) >>= fun mkPair =>
                  let ad := firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg
                  let aeadCt := P.aeadEnc mkPair.1 ad p.msgPlain
                  let (resp, mst') :=
                    finishAuthM5SendNoP p.sid p.uEntry p.peerPrincipal? p.isFreshPeer p.isIdealSend
                      p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt p.ephASk p.ephAPk
                      p.spkHon p.opkHon p.pqspkHon p.drKey p.rk1 p.ck1_0 ckPair.1 ckPair.2 spqrSalt?
                      pqRatchetMsg mkPair.1 ad aeadCt p.msgPlain p.roCache' p.rootRoCache' s.mst
                  let slotOfSid' := if p.isIdealSend then (p.sid, s.sendCount) :: s.slotOfSid else s.slotOfSid
                  pure (resp, ({ mst := mst', sendCount := s.sendCount + 1, slotOfSid := slotOfSid' }, mkPair.2))) := by
      rw [simulateQ_bind, StateT.run_bind, simulateQ_embedPrim_stateT P randChal,
        simulateQ_prepareAuthM5SendPrim _ _ _ _ _ _ _ _ _ _ hInv.valid hInv.advPow8,
        bind_map_left, map_bind]
      refine bind_congr fun p? => ?_
      cases p? with
      | none => simp [map_pure]
      | some p =>
        rw [simulateQ_bind, StateT.run_bind, simulateQ_embedPrim_stateT P randChal,
          simulateQ_sampleCkG3_7Prim, bind_map_left, map_bind]
        refine bind_congr fun ckPair => ?_
        unfold finishPreparedSendMkChal
        rw [simulateQ_bind, StateT.run_bind, simulateQ_embedPrim_stateT P randChal,
          simulateQ_primQ_spqrInitSend_m5, map_pure, pure_bind]
        cases P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
        | none => simp [map_pure]
        | some sp =>
          rcases sp with ⟨_, spqrSalt?, pqRatchetMsg⟩; dsimp only
          rw [simulateQ_bind, StateT.run_bind]
          have hMk : (simulateQ fullImpl (sampleMkSendChal idx s.sendCount p.isIdealSend ckPair.1 spqrSalt?)).run prfCache =
              (if p.isIdealSend then
                if s.sendCount < idx then (·, prfCache) <$> sampleMessageKeys80
                else if s.sendCount == idx then
                  (randChal (.derive (effectiveHkdfSaltBytes spqrSalt?))).run prfCache
                else pure (P.deriveMsgKeys ckPair.1 spqrSalt?, prfCache)
               else pure (P.deriveMsgKeys ckPair.1 spqrSalt?, prfCache)) := by
            unfold sampleMkSendChal
            cases hId : p.isIdealSend
            · simp only [Bool.false_eq_true, ↓reduceIte]
              rw [simulateQ_embedPrim_stateT P randChal, simulateQ_primQ_deriveMsgKeys_m5, map_pure]
            · simp only [↓reduceIte]
              split
              · rw [simulateQ_embedPrim_stateT P randChal, simulateQ_embedUnif]
              · split
                · exact simulateQ_mkChalQ_stateT P randChal _ prfCache
                · rw [simulateQ_embedPrim_stateT P randChal, simulateQ_primQ_deriveMsgKeys_m5, map_pure]
          rw [hMk, map_bind]; refine bind_congr fun mkPair => ?_
          rw [simulateQ_bind, StateT.run_bind, simulateQ_embedPrim_stateT P randChal,
            simulateQ_primQ_aeadEnc_m5, map_pure, pure_bind, simulateQ_pure, StateT.run_pure, map_pure]
    dsimp only; rw [hLhsEq, hPrepC]
    constructor
    · rw [map_bind, map_bind]
      refine bind_congr_of_support (prepareAuthM5SendPure true false P sid u bundle m0 m1 s.mst) _ _ (fun p? hp? => ?_)
      cases p? with
      | none => simp [map_pure, projRandToCanon, AuthM5MkCanonState.toM5Dummy, cacheAuthAdvKeysM5, hMapAdvSelf]
      | some p =>
        obtain ⟨hSid, hNotUsed⟩ := prepareAuthM5SendPure_notUsed true false P sid u bundle m0 m1 s.mst hp?
        rw [map_bind, map_bind]; refine bind_congr fun ckPair => ?_
        unfold finishPreparedSendMkPure
        cases P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
        | none =>
          simp only [pure_bind, map_pure, Prod.map, id_eq, projRandToCanon, AuthM5MkCanonState.toM5Dummy,
            cacheAuthAdvKeysM5, hMapAdvSelf]
        | some sp =>
          rcases sp with ⟨_, spqrSalt?, pqRatchetMsg⟩; dsimp only
          have hOldSlot : ∀ x ∈ s.mst.hyb.idealSessions,
              lookupMkSlot ((p.sid, s.sendCount) :: s.slotOfSid) x.sid = lookupMkSlot s.slotOfSid x.sid := by
            intro x hx
            have hNe : p.sid ≠ x.sid := by
              intro hEq; have h1 := hInv.slotInv.ideal_used x hx
              rw [← hEq, hSid, hNotUsed] at h1; cases h1
            simp [lookupMkSlot, beq_false_of_ne hNe]
          cases hIdeal : p.isIdealSend
          · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, sampleMkSendPure, pure_bind,
              map_pure, Prod.map, id_eq, projRandToCanon, AuthM5MkCanonState.toM5Dummy, finishAuthM5SendNoP,
              cacheAuthAdvKeysM5, hMapAdvSelf]
            cases p.peerPrincipal?.isSome <;> rfl
          · by_cases hLt : s.sendCount < idx
            · have hLt1 : s.sendCount < idx + 1 := Nat.lt_succ_of_lt hLt
              have hNeIdx : (some s.sendCount == some idx) = false := by simp [Nat.ne_of_lt hLt]
              simp only [hLt, decide_eq_true_eq.mpr hLt1, Bool.true_and, ↓reduceIte, sampleMkSendPure,
                bind_assoc, bind_map_left, map_bind, pure_bind, map_pure, Prod.map, id_eq, projRandToCanon,
                AuthM5MkCanonState.toM5Dummy, finishAuthM5SendNoP, cacheAuthAdvKeysM5,
                advKeys_map_snd_eq_self_of_valid P _ hInv.advPow8]
              refine bind_congr fun mk => ?_
              have hFindEq :
                  (List.find? (fun sess => lookupMkSlot ((p.sid, s.sendCount) :: s.slotOfSid) sess.sid == some idx)
                    s.mst.hyb.idealSessions) =
                  (List.find? (fun sess => lookupMkSlot s.slotOfSid sess.sid == some idx)
                    s.mst.hyb.idealSessions) :=
                List.find?_congr (fun x hx => by rw [hOldSlot x hx])
              cases p.peerPrincipal?.isSome <;> (
                simp only [Bool.false_eq_true, ↓reduceIte, List.find?_cons]
                rw [show lookupMkSlot ((p.sid, s.sendCount) :: s.slotOfSid) p.sid = some s.sendCount by
                  simp [lookupMkSlot]]
                rw [hNeIdx]; dsimp only; rw [hFindEq])
            · by_cases hEq : s.sendCount = idx
              · subst hEq
                have hNoTarget : ∀ sess ∈ s.mst.hyb.idealSessions,
                    lookupMkSlot s.slotOfSid sess.sid ≠ some s.sendCount := by
                  intro sess hsess hEqS
                  obtain ⟨c, hc, hlt⟩ := hInv.slotInv.ideal_has_slot sess hsess
                  rw [hc] at hEqS; injection hEqS with hEqC; omega
                have hCacheEmpty : prfCache = [] := hInv.empty_if hNoTarget
                have hFindNone : s.mst.hyb.idealSessions.find?
                    (fun sess => lookupMkSlot s.slotOfSid sess.sid == some s.sendCount) = none := by
                  rw [List.find?_eq_none]
                  intro sess hsess hEqB
                  exact hNoTarget sess hsess (beq_iff_eq.mp hEqB)
                simp only [Nat.lt_irrefl, Nat.lt_succ_self, decide_true, Bool.true_and, beq_self_eq_true,
                  ↓reduceIte, sampleMkSendPure, hCacheEmpty, randChal, StateT.run_bind, StateT.run_get,
                  StateT.run_set, StateT.run_monadLift, monadLift_self, StateT.run_pure, List.find?_nil,
                  bind_assoc, pure_bind, map_bind, map_pure, Prod.map, id_eq, projRandToCanon,
                  AuthM5MkCanonState.toM5Dummy, finishAuthM5SendNoP, cacheAuthAdvKeysM5,
                  advKeys_map_snd_eq_self_of_valid P _ hInv.advPow8, hFindNone]
                refine bind_congr fun mk => ?_
                have hFnEq : (fun k : SessionId S × List.Vector UInt8 32 =>
                    if (k.1 == p.sid && (k.2 != effectiveHkdfSaltBytes spqrSalt?)) = true then
                      Option.map Prod.snd (List.find? (fun e => e.1 == k.2) [(effectiveHkdfSaltBytes spqrSalt?, mk)])
                    else listToMkSaltFn s.mst.mkSaltCache k) = listToMkSaltFn s.mst.mkSaltCache := by
                  funext k
                  cases hK1 : (k.1 == p.sid)
                  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                  · cases hK2 : (k.2 != effectiveHkdfSaltBytes spqrSalt?)
                    · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                    · simp only [Bool.true_and, ↓reduceIte, List.find?_cons]
                      have hNeS : (effectiveHkdfSaltBytes spqrSalt? == k.2) = false := by
                        simp only [bne_iff_ne, ne_eq] at hK2
                        exact beq_false_of_ne (Ne.symm hK2)
                      simp only [hNeS, List.find?_nil, Option.map_none]
                      symm; unfold listToMkSaltFn
                      have hNone : s.mst.mkSaltCache.find? (fun e => e.1 == k) = none := by
                        rw [List.find?_eq_none]
                        intro e he hEqE
                        have hKe := beq_iff_eq.mp hEqE
                        have hUsed := hInv.slotInv.mkc_used e he
                        have hK1Eq := beq_iff_eq.mp hK1
                        rw [hKe, hK1Eq, hSid, hNotUsed] at hUsed; cases hUsed
                      rw [hNone]; rfl
                cases p.peerPrincipal?.isSome <;> (
                  simp only [Bool.false_eq_true, ↓reduceIte, List.find?_cons]
                  rw [show lookupMkSlot ((p.sid, s.sendCount) :: s.slotOfSid) p.sid = some s.sendCount by
                    simp [lookupMkSlot]]
                  simp only [beq_self_eq_true]
                  exact congrArg pure (congrArg (Prod.mk _) (by congr 1; exact hFnEq.symm)))
              · have hNotLt1 : ¬ s.sendCount < idx + 1 := by omega
                have hNeB : (s.sendCount == idx) = false := beq_false_of_ne hEq
                have hNeO : (some s.sendCount == some idx) = false := by simp [hEq]
                simp only [hLt, hNotLt1, decide_false, Bool.and_false, hNeB, Bool.false_eq_true,
                  ↓reduceIte, sampleMkSendPure, pure_bind, map_pure, Prod.map, id_eq, projRandToCanon,
                  AuthM5MkCanonState.toM5Dummy, finishAuthM5SendNoP, cacheAuthAdvKeysM5,
                  advKeys_map_snd_eq_self_of_valid P _ hInv.advPow8]
                have hFindEq :
                    (List.find? (fun sess => lookupMkSlot ((p.sid, s.sendCount) :: s.slotOfSid) sess.sid == some idx)
                      s.mst.hyb.idealSessions) =
                    (List.find? (fun sess => lookupMkSlot s.slotOfSid sess.sid == some idx)
                      s.mst.hyb.idealSessions) :=
                  List.find?_congr (fun x hx => by rw [hOldSlot x hx])
                cases p.peerPrincipal?.isSome <;> (
                  simp only [Bool.false_eq_true, ↓reduceIte, List.find?_cons]
                  rw [show lookupMkSlot ((p.sid, s.sendCount) :: s.slotOfSid) p.sid = some s.sendCount by
                    simp [lookupMkSlot]]
                  rw [hNeO]; dsimp only; rw [hFindEq])
    · intro x hx
      simp only [MonadAttach.mem_support_bind] at hx
      rcases hx with ⟨p?, hp?, hx⟩
      cases p? with
      | none =>
        simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx
        exact {
          valid := hInv.valid, advPow8 := hInv.advPow8,
          slotInv := mkSlotInv_incSend hInv.slotInv s.mst rfl rfl rfl,
          empty_if := hInv.empty_if, has_salt0 := hInv.has_salt0, no_mkc_idx := hInv.no_mkc_idx }
      | some p =>
        obtain ⟨hSid, hNotUsed⟩ := prepareAuthM5SendPure_notUsed true false P sid u bundle m0 m1 s.mst hp?
        simp only [MonadAttach.mem_support_bind] at hx
        rcases hx with ⟨ckPair, _, hx⟩
        cases hSp : P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
        | none =>
          rw [hSp] at hx
          simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx
          exact {
            valid := hInv.valid.withCaches _ _ _ _, advPow8 := hInv.advPow8,
            slotInv := mkSlotInv_incSend hInv.slotInv _ rfl rfl rfl,
            empty_if := hInv.empty_if, has_salt0 := hInv.has_salt0, no_mkc_idx := hInv.no_mkc_idx }
        | some sp =>
          rw [hSp] at hx
          rcases sp with ⟨_, spqrSalt?, pqRatchetMsg⟩; dsimp only at hx
          simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
          rcases hx with ⟨mkPair, hMkP, rfl⟩
          have hIs : IsSendSessionId S p.sid := by rw [hSid]; exact hIsSid
          have hNU : s.mst.hyb.base.usedSendSessions.contains p.sid = false := by rw [hSid]; exact hNotUsed
          have hVal' := hInv.valid.finishSend p.sid hIs hNU p.uEntry p.peerPrincipal? p.isFreshPeer p.isIdealSend
            p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt p.ephASk p.ephAPk p.spkHon p.opkHon
            p.pqspkHon p.drKey p.rk1 p.ck1_0 ckPair.1 ckPair.2 spqrSalt? pqRatchetMsg mkPair.1
            (firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg)
            (P.aeadEnc mkPair.1 (firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg) p.msgPlain)
            p.msgPlain p.roCache' p.rootRoCache'
          rw [← finishAuthM5SendNoP_eq P] at hVal'
          have hAdv' : ValidAdvKeysPow8 P (finishAuthM5SendNoP p.sid p.uEntry p.peerPrincipal? p.isFreshPeer
              p.isIdealSend p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt p.ephASk p.ephAPk p.spkHon
              p.opkHon p.pqspkHon p.drKey p.rk1 p.ck1_0 ckPair.1 ckPair.2 spqrSalt? pqRatchetMsg mkPair.1
              (firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg)
              (P.aeadEnc mkPair.1 (firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg) p.msgPlain)
              p.msgPlain p.roCache' p.rootRoCache' s.mst).2.hyb.base.advKeys := by
            unfold finishAuthM5SendNoP; dsimp only; cases p.peerPrincipal?.isSome <;> exact hInv.advPow8
          have hSlot' := mkSlotInv_finishSend hInv.slotInv p hNU ckPair.1 ckPair.2 spqrSalt? pqRatchetMsg mkPair.1
            (firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg)
            (P.aeadEnc mkPair.1 (firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg) p.msgPlain)
          have hMkcEq : (finishAuthM5SendNoP p.sid p.uEntry p.peerPrincipal? p.isFreshPeer p.isIdealSend
              p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt p.ephASk p.ephAPk p.spkHon p.opkHon
              p.pqspkHon p.drKey p.rk1 p.ck1_0 ckPair.1 ckPair.2 spqrSalt? pqRatchetMsg mkPair.1
              (firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg)
              (P.aeadEnc mkPair.1 (firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg) p.msgPlain)
              p.msgPlain p.roCache' p.rootRoCache' s.mst).2.mkSaltCache = s.mst.mkSaltCache := by
            unfold finishAuthM5SendNoP; cases p.peerPrincipal?.isSome <;> rfl
          have hOldSlot : ∀ x ∈ s.mst.hyb.idealSessions,
              lookupMkSlot ((p.sid, s.sendCount) :: s.slotOfSid) x.sid = lookupMkSlot s.slotOfSid x.sid := by
            intro x hx
            have hNe : p.sid ≠ x.sid := by
              intro hEq; have h1 := hInv.slotInv.ideal_used x hx
              rw [← hEq, hSid, hNotUsed] at h1; cases h1
            simp [lookupMkSlot, beq_false_of_ne hNe]
          cases hIdeal : p.isIdealSend
          · rw [hIdeal] at hMkP hVal' hAdv' hSlot' hMkcEq
            simp only [Bool.false_eq_true, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hMkP
            have hC2 : mkPair.2 = prfCache := congrArg Prod.snd hMkP
            have hIdEq : (finishAuthM5SendNoP p.sid p.uEntry p.peerPrincipal? p.isFreshPeer false
                p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt p.ephASk p.ephAPk p.spkHon p.opkHon
                p.pqspkHon p.drKey p.rk1 p.ck1_0 ckPair.1 ckPair.2 spqrSalt? pqRatchetMsg mkPair.1
                (firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg)
                (P.aeadEnc mkPair.1 (firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg) p.msgPlain)
                p.msgPlain p.roCache' p.rootRoCache' s.mst).2.hyb.idealSessions = s.mst.hyb.idealSessions := by
              unfold finishAuthM5SendNoP; cases p.peerPrincipal?.isSome <;> rfl
            exact {
              valid := hVal', advPow8 := hAdv', slotInv := hSlot',
              empty_if := fun hNo => by rw [hC2]; apply hInv.empty_if; intro sess hs; exact hNo sess (by simp [hIdEq, hs]),
              has_salt0 := fun sess hs hSl => by
                rw [hC2]; simp only [hIdEq, Bool.false_eq_true, ↓reduceIte] at hs hSl
                exact hInv.has_salt0 sess hs hSl,
              no_mkc_idx := fun sess hs hSl e he => by
                rw [hMkcEq] at he; simp only [hIdEq, Bool.false_eq_true, ↓reduceIte] at hs hSl
                exact hInv.no_mkc_idx sess hs hSl e he }
          · rw [hIdeal] at hMkP hVal' hAdv' hSlot' hMkcEq
            simp only [↓reduceIte] at hMkP
            have hIdCons : (finishAuthM5SendNoP p.sid p.uEntry p.peerPrincipal? p.isFreshPeer true
                p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt p.ephASk p.ephAPk p.spkHon p.opkHon
                p.pqspkHon p.drKey p.rk1 p.ck1_0 ckPair.1 ckPair.2 spqrSalt? pqRatchetMsg mkPair.1
                (firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg)
                (P.aeadEnc mkPair.1 (firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg) p.msgPlain)
                p.msgPlain p.roCache' p.rootRoCache' s.mst).2.hyb.idealSessions =
                { sid := p.sid, ikAPk := p.uEntry.ikAPk, peerIkPk := p.bundle.ikB,
                  peerSpkPk := p.bundle.spkB, peerOpkPk? := p.bundle.opkB?.map Prod.snd,
                  ekAPk := p.ekAPk, peerPqspkPk := p.bundle.pqspkB, kemCt := p.kemCt,
                  ephAPk := p.ephAPk, spqrSalt? := spqrSalt?, pqRatchetMsg := pqRatchetMsg,
                  ad := firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg,
                  aeadCt := P.aeadEnc mkPair.1 (firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg) p.msgPlain,
                  msgPlain := p.msgPlain, drKey := p.drKey, rk1 := p.rk1, ck1_0 := p.ck1_0,
                  mkSeed := ckPair.1, ck1_1 := ckPair.2, deriveMessageKeys := mkPair.1 } ::
                s.mst.hyb.idealSessions := by
              unfold finishAuthM5SendNoP; cases p.peerPrincipal?.isSome <;> rfl
            by_cases hEq : s.sendCount = idx
            · subst hEq
              have hNoTarget : ∀ sess ∈ s.mst.hyb.idealSessions,
                  lookupMkSlot s.slotOfSid sess.sid ≠ some s.sendCount := by
                intro sess hsess hEqS
                obtain ⟨c, hc, hlt⟩ := hInv.slotInv.ideal_has_slot sess hsess
                rw [hc] at hEqS; injection hEqS with hEqC; omega
              have hCacheEmpty : prfCache = [] := hInv.empty_if hNoTarget
              simp only [Nat.lt_irrefl, ↓reduceIte, beq_self_eq_true, hCacheEmpty, randChal,
                StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_monadLift, monadLift_self,
                StateT.run_pure, List.find?_nil, bind_assoc, pure_bind,
                MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hMkP
              rcases hMkP with ⟨out, _, hMkEq⟩; subst hMkEq
              exact {
                valid := hVal', advPow8 := hAdv', slotInv := hSlot',
                empty_if := fun hNo =>
                  False.elim (hNo _ (by rw [hIdCons]; exact List.mem_cons_self ..) (by simp [lookupMkSlot])),
                has_salt0 := fun sess hs hSl => by
                  simp only [hIdCons, ↓reduceIte, List.mem_cons] at hs hSl
                  rcases hs with rfl | hs'
                  · simp
                  · rw [hOldSlot sess hs'] at hSl; exact False.elim (hNoTarget sess hs' hSl),
                no_mkc_idx := fun sess hs hSl e he => by
                  rw [hMkcEq] at he
                  simp only [hIdCons, ↓reduceIte, List.mem_cons] at hs hSl
                  rcases hs with rfl | hs'
                  · intro hEqE; have hU := hInv.slotInv.mkc_used e he
                    rw [hEqE, hSid, hNotUsed] at hU; cases hU
                  · rw [hOldSlot sess hs'] at hSl; exact False.elim (hNoTarget sess hs' hSl) }
            · have hC2 : mkPair.2 = prfCache := by
                by_cases hLt : s.sendCount < idx
                · simp only [hLt, ↓reduceIte, support_map] at hMkP
                  rcases hMkP with ⟨_, _, hEqP⟩; exact congrArg Prod.snd hEqP.symm
                · have hNeB : (s.sendCount == idx) = false := beq_false_of_ne hEq
                  simp only [hLt, hNeB, Bool.false_eq_true, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hMkP
                  exact congrArg Prod.snd hMkP
              exact {
                valid := hVal', advPow8 := hAdv', slotInv := hSlot',
                empty_if := fun hNo => by
                  rw [hC2]; apply hInv.empty_if; intro sess hs hSl
                  exact hNo sess (by simp [hIdCons, hs]) (by simp only [↓reduceIte, hOldSlot sess hs, hSl]),
                has_salt0 := fun sess hs hSl => by
                  rw [hC2]; simp only [hIdCons, ↓reduceIte, List.mem_cons] at hs hSl
                  rcases hs with rfl | hs'
                  · simp [lookupMkSlot] at hSl; exact False.elim (hEq hSl)
                  · rw [hOldSlot sess hs'] at hSl; exact hInv.has_salt0 sess hs' hSl,
                no_mkc_idx := fun sess hs hSl e he => by
                  rw [hMkcEq] at he; simp only [hIdCons, ↓reduceIte, List.mem_cons] at hs hSl
                  rcases hs with rfl | hs'
                  · simp [lookupMkSlot] at hSl; exact False.elim (hEq hSl)
                  · rw [hOldSlot sess hs'] at hSl; exact hInv.no_mkc_idx sess hs' hSl e he }
  have hStepOther : ∀ (q : AuthQuery S),
      ¬isAuthSendQuery (.inr q) ∧ ¬isAuthRecvQuery (.inr q) →
      ((stepCanonCache q).run (projRandToCanon P idx (s, prfCache)) =
        Prod.map id (projRandToCanon P idx) <$> (flatRandImpl q).run (s, prfCache)) ∧
      (∀ x ∈ support ((flatRandImpl q).run (s, prfCache)), MkRandCacheInv P idx x.2.1 x.2.2) := by
    intro q hOtherP
    have hUnf : authM5MkCanonStep S P (idx + 1) q (projRandToCanon P idx (s, prfCache)) =
        (authM5Step .g3_7_send true S P q (projRandToCanon P idx (s, prfCache)).toM5Dummy >>= fun r =>
          pure (r.1, {
            hyb := r.2.hyb
            idealRootCache := r.2.idealRootCache
            mkSaltFn := (projRandToCanon P idx (s, prfCache)).mkSaltFn
            sendCount := s.sendCount
            slotOfSid := s.slotOfSid
          })) ∧
        prfMkSendStepChal S idx q s =
        (embedPrim (stepAuthM5OtherPrim true S q s.mst) >>= fun r =>
          pure (r.1, { s with mst := r.2 })) := by
      cases q with
      | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ => exact False.elim (hOtherP.1 trivial)
      | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => exact False.elim (hOtherP.2 trivial)
      | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
      | roQuery _ | roRootQuery _ _ | revealDhSecrets => exact ⟨rfl, rfl⟩
    dsimp only [flatRandImpl, stepCanonCache]; simp only [hRunMk]
    rw [hUnf.1, hUnf.2]
    have hStepPrim : simulateQ (primBaseImpl P) (stepAuthM5OtherPrim true S q s.mst) =
        Prod.map id (cacheAuthAdvKeysM5 P) <$> authM5Step .g3_7_send true S P q s.mst := by
      rw [← hCacheSelf, simulateQ_stepAuthM5OtherPrim true P .g3_7_send q s.mst hOtherP, hCacheSelf]
    rw [simulateQ_bind, StateT.run_bind, simulateQ_embedPrim_stateT P randChal,
      hStepPrim, bind_map_left]
    have hStepD : authM5Step .g3_7_send true S P q (projRandToCanon P idx (s, prfCache)).toM5Dummy =
        (fun r => (r.1, { r.2 with mkSaltCache := [] })) <$> authM5Step .g3_7_send true S P q s.mst := by
      have h1 : (projRandToCanon P idx (s, prfCache)).toM5Dummy = { s.mst with mkSaltCache := [] } := by
        dsimp only [projRandToCanon, AuthM5MkCanonState.toM5Dummy]; rw [hCacheSelf]
      rw [h1]
      unfold authM5Step
      cases hWon : (true && s.mst.hyb.base.hasWonAuth)
      · simp only [hWon, Bool.false_eq_true, ↓reduceIte]
        cases q with
        | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ => exact False.elim (hOtherP.1 trivial)
        | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => exact False.elim (hOtherP.2 trivial)
        | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
        | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
          simp only [map_bind, map_pure]
      · simp only [hWon, ↓reduceIte, map_pure]
    rw [hStepD]
    have hIdMkc : ∀ z ∈ support (authM5Step .g3_7_send true S P q s.mst),
        z.2.hyb.idealSessions = s.mst.hyb.idealSessions ∧ z.2.mkSaltCache = s.mst.mkSaltCache := by
      intro z hz; unfold authM5Step at hz; dsimp only at hz
      cases hWon : (true && s.mst.hyb.base.hasWonAuth)
      · rw [hWon] at hz; simp only [Bool.false_eq_true, ↓reduceIte] at hz
        cases q with
        | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ => exact False.elim (hOtherP.1 trivial)
        | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => exact False.elim (hOtherP.2 trivial)
        | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
        | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
          simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hz
          rcases hz with ⟨_, _, rfl⟩; exact ⟨rfl, rfl⟩
      · rw [hWon] at hz; simp only [↓reduceIte, support_pure, Set.mem_singleton_iff] at hz
        subst hz; exact ⟨rfl, rfl⟩
    constructor
    · simp only [map_bind, bind_map_left, simulateQ_pure, StateT.run_pure,
        map_pure, Prod.map, id_eq]
      refine bind_congr_of_support (authM5Step .g3_7_send true S P q s.mst) _ _ (fun z hz => ?_)
      obtain ⟨hId, hMkc⟩ := hIdMkc z hz
      unfold projRandToCanon AuthM5MkCanonState.toM5Dummy cacheAuthAdvKeysM5; dsimp only
      rw [hId, hMkc]
      simp only [List.map_map, Function.comp_def]
    · intro x hx
      rw [bind_map_left] at hx
      simp only [simulateQ_pure, StateT.run_pure, map_bind, map_pure, Prod.map, id_eq,
        MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
      rcases hx with ⟨z, hz, rfl⟩
      obtain ⟨hId, hMkc⟩ := hIdMkc z hz
      have hSlot' := mkSlotInv_other hInv.slotInv q hOtherP z hz
      exact {
        valid := validAuthM5_cacheAuthAdvKeysM5 P _
          (authM5Step_other_preserves_valid .g3_7_send true P q s.mst hOtherP hInv.valid z hz),
        advPow8 := validAdvKeysPow8_cacheAuthAdvKeysM5 P z.2,
        slotInv := {
          ideal_used := hSlot'.ideal_used
          ideal_has_slot := hSlot'.ideal_has_slot
          slot_used := hSlot'.slot_used
          slot_lt := hSlot'.slot_lt
          slot_inj := hSlot'.slot_inj
          ideal_sid_inj := hSlot'.ideal_sid_inj
          mkc_used := hSlot'.mkc_used },
        empty_if := fun hNo => hInv.empty_if (fun sess hs => hNo sess (by unfold cacheAuthAdvKeysM5; rw [hId]; exact hs)),
        has_salt0 := fun sess hs hSl => hInv.has_salt0 sess (by unfold cacheAuthAdvKeysM5 at hs; rw [← hId]; exact hs) hSl,
        no_mkc_idx := fun sess hs hSl e he => by
          unfold cacheAuthAdvKeysM5 at hs he; rw [hMkc] at he; rw [hId] at hs
          exact hInv.no_mkc_idx sess hs hSl e he }
  -- Now dispatch on `gq`:
  cases gq with
  | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
    dsimp only [flatRandImpl, stepCanonCache]; simp only [hRunMk]
    dsimp only [authM5MkCanonStep, prfMkSendStepChal]
    split
    · exact ⟨by simp [map_pure, projRandToCanon, AuthM5MkCanonState.toM5Dummy, cacheAuthAdvKeysM5, hMapAdvSelf],
        fun x hx => by
          simp only [simulateQ_pure, StateT.run_pure, map_pure, support_pure, Set.mem_singleton_iff] at hx
          subst hx
          exact {
            valid := hInv.valid, advPow8 := hInv.advPow8,
            slotInv := mkSlotInv_incSend hInv.slotInv s.mst rfl rfl rfl,
            empty_if := hInv.empty_if, has_salt0 := hInv.has_salt0, no_mkc_idx := hInv.no_mkc_idx }⟩
    · refine hStepSend _ ?_ u bundle m0 m1; trivial
  | recvOPK k j o msg =>
    dsimp only [flatRandImpl, stepCanonCache]; simp only [hRunMk]
    dsimp only [authM5MkCanonStep, prfMkSendStepChal]
    rw [simulateQ_bind, StateT.run_bind, simulateQ_embedPrim_stateT P randChal,
      simulateQ_prepareAuthM5RecvOPKPrim true S P k j o msg s.mst hInv.valid hInv.advPow8,
      map_pure, pure_bind]
    have hPrepD : prepareAuthM5RecvOPKPure true P k j o msg (projRandToCanon P idx (s, prfCache)).toM5Dummy =
        prepareAuthM5RecvOPKPure true P k j o msg s.mst := by
      dsimp only [projRandToCanon, AuthM5MkCanonState.toM5Dummy]; rw [hCacheSelf]; rfl
    rw [hPrepD]
    cases hp : prepareAuthM5RecvOPKPure true P k j o msg s.mst with
    | none =>
      exact ⟨by simp [map_pure, projRandToCanon, AuthM5MkCanonState.toM5Dummy, cacheAuthAdvKeysM5, hMapAdvSelf],
        fun x hx => by simp only [simulateQ_pure, StateT.run_pure, map_pure, support_pure, Set.mem_singleton_iff] at hx
                       subst hx; exact hInv⟩
    | some p =>
      obtain ⟨hTag, hVP⟩ := prepareAuthM5RecvOPKPure_valid true P k j o msg s.mst hInv.valid hp
      obtain ⟨hBase, hIdeal, hHst, hMatch, hSameEph, hDhR, hAd⟩ :=
        prepareAuthM5RecvOPKPure_tag_fields P k j o msg s.mst hp
      exact prfMkSend_rand_branch_recv P idx s prfCache hInv p hTag hVP hBase hIdeal hHst hMatch hSameEph hDhR hAd
  | recvNoOPK k j l msg =>
    dsimp only [flatRandImpl, stepCanonCache]; simp only [hRunMk]
    dsimp only [authM5MkCanonStep, prfMkSendStepChal]
    rw [simulateQ_bind, StateT.run_bind, simulateQ_embedPrim_stateT P randChal,
      simulateQ_prepareAuthM5RecvNoOPKPrim true S P k j l msg s.mst hInv.valid hInv.advPow8,
      map_pure, pure_bind]
    have hPrepD : prepareAuthM5RecvNoOPKPure true P k j l msg (projRandToCanon P idx (s, prfCache)).toM5Dummy =
        prepareAuthM5RecvNoOPKPure true P k j l msg s.mst := by
      dsimp only [projRandToCanon, AuthM5MkCanonState.toM5Dummy]; rw [hCacheSelf]; rfl
    rw [hPrepD]
    cases hp : prepareAuthM5RecvNoOPKPure true P k j l msg s.mst with
    | none =>
      exact ⟨by simp [map_pure, projRandToCanon, AuthM5MkCanonState.toM5Dummy, cacheAuthAdvKeysM5, hMapAdvSelf],
        fun x hx => by simp only [simulateQ_pure, StateT.run_pure, map_pure, support_pure, Set.mem_singleton_iff] at hx
                       subst hx; exact hInv⟩
    | some p =>
      obtain ⟨hTag, hVP⟩ := prepareAuthM5RecvNoOPKPure_valid true P k j l msg s.mst hInv.valid hp
      obtain ⟨hBase, hIdeal, hHst, hMatch, hSameEph, hDhR, hAd⟩ :=
        prepareAuthM5RecvNoOPKPure_tag_fields P k j l msg s.mst hp
      exact prfMkSend_rand_branch_recv P idx s prfCache hInv p hTag hVP hBase hIdeal hHst hMatch hSameEph hDhR hAd
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
  | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
    exact hStepOther _ ⟨by simp [isAuthSendQuery], by simp [isAuthRecvQuery]⟩

/-! ## Main Theorem: `authM5_hop_G3_7_G3_8_le` -/

/-- `PrfMsgKeys` hybrid hop on M5 persisted-RO states:
    `|authM5Adv .g3_7_send - authM5Adv .g3_8_send| ≤
      2 * S.N_send_tot * (PrfMsgKeys P (prfMkSendReductionAuth1Key S b A)).toReal`. -/
theorem authM5_hop_G3_7_G3_8_le (S : Setup) (P : Primitives) (hWF : WellFormedPrimitivesδ P)
    (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b) :
    |authM5Adv .g3_7_send S P A.1 - authM5Adv .g3_8_send S P A.1| ≤
      2 * (S.N_send_tot : ℝ) * (PrfMsgKeys P (prfMkSendReductionAuth1Key S b A)).toReal := by
  by_cases hN : S.N_send_tot = 0
  · have hEq0 : authM5Exp .g3_7_send S P A.1 = authM5Exp .g3_8_send S P A.1 := by
      rw [← authM5MkCutExp_zero_eq_g3_7 S P A.1, ← authM5MkCutExp_end_eq_g3_8 S P b A, hN]
    unfold authM5Adv; rw [hEq0, sub_self, abs_zero]
    positivity
  · have hNPos : 0 < S.N_send_tot := Nat.pos_of_ne_zero hN
    let f : Nat → ℝ := fun i => (𝒟[authM5MkCutExp S P i A.1] {true}).toReal
    have hBias0 : authM5Adv .g3_7_send S P A.1 = |2 * f 0 - 1| := by
      unfold authM5Adv; rw [← authM5MkCutExp_zero_eq_g3_7 S P A.1]
      exact boolBias_toReal_eq_abs_two_mul_sub_one _
    have hBiasN : authM5Adv .g3_8_send S P A.1 = |2 * f S.N_send_tot - 1| := by
      unfold authM5Adv; rw [← authM5MkCutExp_end_eq_g3_8 S P b A]
      exact boolBias_toReal_eq_abs_two_mul_sub_one _
    -- Evaluate `PrfMsgKeys P (prfMkSendReductionAuth1Key S b A)` into the telescoping average:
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
    have hTrue : (𝒟[do
        let mkSeed ← sampleBytes32
        let impl : QueryImpl prfMsgKeysSpec
            (StateT (List (List.Vector UInt8 32 × MessageKeys)) ProbComp) :=
          fun (.derive salt) => pure (P.deriveMsgKeys mkSeed (some salt.toList))
        let fullImpl := (primBaseImpl P).liftTarget
            (StateT (List (List.Vector UInt8 32 × MessageKeys)) ProbComp) + impl
        let (b', _) ← (simulateQ fullImpl (prfMkSendReductionAuth1Key S b A).run).run []
        pure b'] {true}).toReal =
        (∑ i ∈ Finset.range S.N_send_tot, f i) / (S.N_send_tot : ℝ) := by
      -- Swap `sampleBytes32` and `sampleIndexRange` at `evalDist` level:
      have hDistSwap :
          𝒟[do
            let mkSeed ← sampleBytes32
            let impl : QueryImpl prfMsgKeysSpec
                (StateT (List (List.Vector UInt8 32 × MessageKeys)) ProbComp) :=
              fun (.derive salt) => pure (P.deriveMsgKeys mkSeed (some salt.toList))
            let fullImpl := (primBaseImpl P).liftTarget
                (StateT (List (List.Vector UInt8 32 × MessageKeys)) ProbComp) + impl
            let (b', _) ← (simulateQ fullImpl (prfMkSendReductionAuth1Key S b A).run).run []
            pure b'] =
          𝒟[sampleIndexRange S.N_send_tot >>= fun idx => authM5MkCutExp S P idx A.1] := by
        have h1 : ∀ mkSeed : Bytes,
            (let impl : QueryImpl prfMsgKeysSpec
                (StateT (List (List.Vector UInt8 32 × MessageKeys)) ProbComp) :=
              fun (.derive salt) => pure (P.deriveMsgKeys mkSeed (some salt.toList))
             let fullImpl := (primBaseImpl P).liftTarget
                (StateT (List (List.Vector UInt8 32 × MessageKeys)) ProbComp) + impl
             (simulateQ fullImpl (prfMkSendReductionAuth1Key S b A).run).run [] >>= fun x => pure x.1) =
            (sampleIndexRange S.N_send_tot >>= fun idx => do
              let secb ← $ᵗ Bool
              let realChal : QueryImpl prfMsgKeysSpec ProbComp :=
                fun (.derive salt) => pure (P.deriveMsgKeys mkSeed (some salt.toList))
              let (b', finalSt) ← simulateQ (primBaseImpl P + realChal)
                (runWithChalStepM5 (prfMkSendStepChal S idx) A.1.run (AuthM5MkState.empty S secb))
              simulateQ (primBaseImpl P) (finalizeAuthM5Prim S true secb b' finalSt.mst)) := by
          intro mkSeed
          let realChal : QueryImpl prfMsgKeysSpec ProbComp :=
            fun (.derive salt) => pure (P.deriveMsgKeys mkSeed (some salt.toList))
          have hImpl : (fun (.derive salt) => (pure (P.deriveMsgKeys mkSeed (some salt.toList)) :
              StateT (List (List.Vector UInt8 32 × MessageKeys)) ProbComp MessageKeys)) =
              realChal.liftTarget (StateT (List (List.Vector UInt8 32 × MessageKeys)) ProbComp) := by
            funext q; cases q; rfl
          dsimp only; rw [hImpl, simulateQ_liftTarget_stateless_m5 P realChal, bind_map_left, bind_pure]
          unfold prfMkSendReductionAuth1Key; dsimp only
          rw [simulateQ_bind, simulateQ_embedPrim, simulateQ_embedUnif]
          refine bind_congr fun idx => ?_
          rw [simulateQ_bind, simulateQ_embedPrim, simulateQ_embedUnif]
          refine bind_congr fun secb => ?_
          rw [simulateQ_bind]
          refine bind_congr fun res => ?_
          rw [simulateQ_embedPrim]
        have hEq1 :
            (do
              let mkSeed ← sampleBytes32
              let impl : QueryImpl prfMsgKeysSpec
                  (StateT (List (List.Vector UInt8 32 × MessageKeys)) ProbComp) :=
                fun (.derive salt) => pure (P.deriveMsgKeys mkSeed (some salt.toList))
              let fullImpl := (primBaseImpl P).liftTarget
                  (StateT (List (List.Vector UInt8 32 × MessageKeys)) ProbComp) + impl
              let (b', _) ← (simulateQ fullImpl (prfMkSendReductionAuth1Key S b A).run).run []
              pure b') =
            (sampleBytes32 >>= fun mkSeed => sampleIndexRange S.N_send_tot >>= fun idx => do
              let secb ← $ᵗ Bool
              let realChal : QueryImpl prfMsgKeysSpec ProbComp :=
                fun (.derive salt) => pure (P.deriveMsgKeys mkSeed (some salt.toList))
              let (b', finalSt) ← simulateQ (primBaseImpl P + realChal)
                (runWithChalStepM5 (prfMkSendStepChal S idx) A.1.run (AuthM5MkState.empty S secb))
              simulateQ (primBaseImpl P) (finalizeAuthM5Prim S true secb b' finalSt.mst)) :=
          bind_congr h1
        rw [hEq1, OracleComp.evalDist_bind_bind_swap sampleBytes32 (sampleIndexRange S.N_send_tot)]
        apply OracleComp.evalDist_bind_congr_of_support (sampleIndexRange S.N_send_tot)
        intro idx _
        exact prfMkSend_real_branch_eq S P hWF idx A.1
      rw [hDistSwap]
      exact evalDist_sampleIndexRange_bind_true S.N_send_tot hNPos (fun i => authM5MkCutExp S P i A.1)
    have hFalse : (𝒟[do
        let _mkSeed ← sampleBytes32
        let fullImpl := (primBaseImpl P).liftTarget
            (StateT (List (List.Vector UInt8 32 × MessageKeys)) ProbComp) + randChal
        let (b', _) ← (simulateQ fullImpl (prfMkSendReductionAuth1Key S b A).run).run []
        pure b'] {true}).toReal =
        (∑ i ∈ Finset.range S.N_send_tot, f (i + 1)) / (S.N_send_tot : ℝ) := by
      rw [OracleComp.evalDist_bind_const sampleBytes32]
      have hEqF :
          ((simulateQ ((primBaseImpl P).liftTarget
              (StateT (List (List.Vector UInt8 32 × MessageKeys)) ProbComp) + randChal)
            (prfMkSendReductionAuth1Key S b A).run).run [] >>= fun x => pure x.1) =
          (sampleIndexRange S.N_send_tot >>= fun idx => authM5MkCutExp S P (idx + 1) A.1) := by
        let fullImpl := (primBaseImpl P).liftTarget
            (StateT (List (List.Vector UInt8 32 × MessageKeys)) ProbComp) + randChal
        unfold prfMkSendReductionAuth1Key; dsimp only
        rw [simulateQ_bind, StateT.run_bind, simulateQ_embedPrim_stateT P randChal,
          simulateQ_embedUnif, bind_map_left, bind_assoc]
        refine bind_congr fun idx => ?_
        rw [← prfMkSend_rand_branch_eq S P idx A.1]
        rw [simulateQ_bind, StateT.run_bind, simulateQ_embedPrim_stateT P randChal,
          simulateQ_embedUnif, bind_map_left, bind_assoc]
        refine bind_congr fun secb => ?_
        rw [simulateQ_bind, StateT.run_bind, bind_assoc]
        refine bind_congr fun res => ?_
        rcases res with ⟨⟨b', finalSt⟩, _⟩; dsimp only
        rw [simulateQ_embedPrim_stateT P _, simulateQ_embedPrim_stateT P _]
        simp only [bind_map_left, bind_pure]
      rw [hEqF]
      exact evalDist_sampleIndexRange_bind_true S.N_send_tot hNPos (fun i => authM5MkCutExp S P (i + 1) A.1)
    have hPrfEq : (PrfMsgKeys P (prfMkSendReductionAuth1Key S b A)).toReal =
        |(∑ i ∈ Finset.range S.N_send_tot, f i) / (S.N_send_tot : ℝ) -
         (∑ i ∈ Finset.range S.N_send_tot, f (i + 1)) / (S.N_send_tot : ℝ)| := by
      unfold PrfMsgKeys
      let fBranch : Bool → ProbComp Bool := fun coin =>
        if coin then do
          let mkSeed ← sampleBytes32
          let impl : QueryImpl prfMsgKeysSpec
              (StateT (List (List.Vector UInt8 32 × MessageKeys)) ProbComp) :=
            fun (.derive salt) => pure (P.deriveMsgKeys mkSeed (some salt.toList))
          let fullImpl := (primBaseImpl P).liftTarget
              (StateT (List (List.Vector UInt8 32 × MessageKeys)) ProbComp) + impl
          let (b', _) ← (simulateQ fullImpl (prfMkSendReductionAuth1Key S b A).run).run []
          pure b'
        else do
          let _mkSeed ← sampleBytes32
          let fullImpl := (primBaseImpl P).liftTarget
              (StateT (List (List.Vector UInt8 32 × MessageKeys)) ProbComp) + randChal
          let (b', _) ← (simulateQ fullImpl (prfMkSendReductionAuth1Key S b A).run).run []
          pure b'
      have hExp : prfMsgKeysExp P (prfMkSendReductionAuth1Key S b A) =
          (do let coin ← $ᵗ Bool; let b' ← fBranch coin; return (b' == coin)) := by
        unfold prfMsgKeysExp
        refine bind_congr fun coin => ?_
        cases coin
        · simp only [fBranch, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]; rfl
        · simp only [fBranch, ↓reduceIte, bind_assoc, pure_bind]
      rw [hExp, evalDist_bool_coin_eq_abs_sub fBranch]
      simp only [fBranch, ↓reduceIte, Bool.false_eq_true, hTrue, hFalse]
    rw [hBias0, hBiasN, hPrfEq]
    have hNNe : (S.N_send_tot : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    calc |(|2 * f 0 - 1|) - (|2 * f S.N_send_tot - 1|)|
        ≤ 2 * |f 0 - f S.N_send_tot| := by
          have h1 : |(|2 * f 0 - 1|) - (|2 * f S.N_send_tot - 1|)| ≤ |(2 * f 0 - 1) - (2 * f S.N_send_tot - 1)| :=
            abs_abs_sub_abs_le_abs_sub _ _
          have h2 : (2 * f 0 - 1) - (2 * f S.N_send_tot - 1) = 2 * (f 0 - f S.N_send_tot) := by ring
          rw [h2, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h1
          exact h1
      _ = 2 * ((S.N_send_tot : ℝ) * (|f 0 - f S.N_send_tot| / (S.N_send_tot : ℝ))) := by
          field_simp [hNNe]
      _ = 2 * (S.N_send_tot : ℝ) * |(∑ i ∈ Finset.range S.N_send_tot, f i) / (S.N_send_tot : ℝ) -
            (∑ i ∈ Finset.range S.N_send_tot, f (i + 1)) / (S.N_send_tot : ℝ)| := by
          have hTel := sum_range_sub_eq_first_sub_last S.N_send_tot f
          have hSub : (∑ i ∈ Finset.range S.N_send_tot, f i) / (S.N_send_tot : ℝ) -
              (∑ i ∈ Finset.range S.N_send_tot, f (i + 1)) / (S.N_send_tot : ℝ) =
              (f 0 - f S.N_send_tot) / (S.N_send_tot : ℝ) := by
            rw [← sub_div, ← Finset.sum_sub_distrib, hTel]
          rw [hSub, abs_div, abs_of_pos (show (0 : ℝ) < (S.N_send_tot : ℝ) from Nat.cast_pos.mpr hNPos)]
          ring
      _ ≤ 2 * (S.N_send_tot : ℝ) * |(∑ i ∈ Finset.range S.N_send_tot, f i) / (S.N_send_tot : ℝ) -
            (∑ i ∈ Finset.range S.N_send_tot, f (i + 1)) / (S.N_send_tot : ℝ)| := le_rfl

end Proofs.SignalPqxdh.Security
