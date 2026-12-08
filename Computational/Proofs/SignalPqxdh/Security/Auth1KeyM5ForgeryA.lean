/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5Mon -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5CkSend -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.AuthPrfHmacD -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.AuthPrfHmacHA2Base -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.AuthMuBounded -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.AuthPrfHmacA
import Computational.Proofs.SignalPqxdh.Security.AuthPrfHmacHB
import Computational.Proofs.SignalPqxdh.Security.AuthPrfHmacHC
import Computational.Proofs.SignalPqxdh.Security.AuthPrfHmacHD
import VCVio.EvalDist.Monad.Basic
import VCVio.OracleComp.EvalDist.Measure

/-!
# Audit M5: Branch-A Multi-User AEAD INT-CTXT Reduction (`runAuthM5MonA`)

Reduces the Branch-A forgery monitor `runAuthM5MonA` (`Auth1KeyM5Mon.lean`) to the multi-user
AEAD INT-CTXT game `AeadMuIntCtxt`, proves query bounds (`q_enc = S.N_send_tot`,
`q_dec = S.N_recv_tot`, `q_prim = b.q_total * (S.N_dh * 26 + 18)`) and semantic MAC-input
discipline (`MacInputDisciplined'`), and telescopes through `prfW` (`AuthPrfHmacHB`/`HC`) up to
the all-random last hybrid `gProb P false (· ≤ S.N_sess_tot - 1) unifTag`.
-/

public section

set_option autoImplicit false

open scoped ENNReal BigOperators
open OracleSpec OracleComp MeasureTheory
open SignalPqxdh SignalPqxdh.Security
open SignalPqxdh.Security.AuthSubHops1to3
open SignalPqxdh.Security.FgGapDh hiding primQ embedUnif embedPrim

namespace Proofs.SignalPqxdh.Security

/-! ## Section 1: `AuthM5MuAState` and `aeadMuIntReductionAuthM5_A` -/

/-- Placeholder `MessageKeys` stored in `IdealAuthSession.deriveMessageKeys` inside
    `aeadMuIntReductionAuthM5_A` (never read because Case A1/A2 forgeries query `tryForgeMuQ`). -/
@[expose] def dummyMsgKeysA : MessageKeys := ⟨[], [], []⟩

/-- Simulator state for `aeadMuIntReductionAuthM5_A`. -/
structure AuthM5MuAState (S : Setup) where
  mst      : AuthM5State S
  sendKeys : List (SessionId S × Nat) := []
  saltKeys : List ((SessionId S × List.Vector UInt8 32) × Nat) := []
  nextKey  : Nat := 0

@[expose] def AuthM5MuAState.empty (S : Setup) (secb : Bool) : AuthM5MuAState S :=
  { mst := AuthM5State.empty S secb }

/-- Non-ideal send completion in `PrimBaseSpec` (uses ≤ 5 primitive queries). -/
@[expose] def finishNonIdealSendPrim {S : Setup} (p : PreparedAuthM5Send S) (mst : AuthM5State S) :
    OracleComp PrimBaseSpec (AuthResponse × AuthM5State S) := do
  let mstPersisted : AuthM5State S :=
    { mst with
      hyb := { mst.hyb with
        base := { mst.hyb.base with roCache := p.roCache', rootRoCache := p.rootRoCache' } } }
  let mkSeed ← primQ (.chainKdfSeed p.ck1_0)
  let ck1_1 ← primQ (.chainKdfNext p.ck1_0)
  match ← primQ (.spqrInitSend p.drKey.pqrKey p.spqrCoins) with
  | none => return (.noneResp, mstPersisted)
  | some (_pqrStA, spqrSalt?, pqRatchetMsg) =>
    let ad := firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg
    let mk ← primQ (.deriveMsgKeys mkSeed spqrSalt?)
    let aeadCt ← primQ (.aeadEnc mk ad p.msgPlain)
    return finishAuthM5SendNoP p.sid p.uEntry p.peerPrincipal?
      p.isFreshPeer false p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt
      p.ephASk p.ephAPk p.spkHon p.opkHon p.pqspkHon p.drKey p.rk1 p.ck1_0
      mkSeed ck1_1 spqrSalt? pqRatchetMsg mk ad aeadCt p.msgPlain
      p.roCache' p.rootRoCache' mst

theorem primBounded_finishNonIdealSendPrim {S : Setup} (p : PreparedAuthM5Send S)
    (mst : AuthM5State S) :
    PrimBounded (finishNonIdealSendPrim p mst) 5 := by
  unfold finishNonIdealSendPrim
  refine primBounded_bind_le 4 (primBounded_primQ _) (fun _ => ?_) (by omega)
  refine primBounded_bind_le 3 (primBounded_primQ _) (fun _ => ?_) (by omega)
  refine primBounded_bind_le 2 (primBounded_primQ _) (fun sp? => ?_) (by omega)
  cases sp? with
  | none => exact primBounded_pure'
  | some sp =>
    rcases sp with ⟨_, _, _⟩; dsimp only
    refine primBounded_bind_le 1 (primBounded_primQ _) (fun _ => ?_) (by omega)
    exact primBounded_bind_le 0 (primBounded_primQ _) (fun _ => primBounded_pure') (by omega)

theorem simulateQ_finishNonIdealSendPrim {S : Setup} (P : Primitives)
    (p : PreparedAuthM5Send S) (mst : AuthM5State S) :
    simulateQ (primBaseImpl P) (finishNonIdealSendPrim p mst) =
      let mstPersisted : AuthM5State S :=
        { mst with
          hyb := { mst.hyb with
            base := { mst.hyb.base with roCache := p.roCache', rootRoCache := p.rootRoCache' } } }
      let mkSeed := P.chainKdfSeed p.ck1_0
      let ck1_1 := P.chainKdfNext p.ck1_0
      match P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
      | none => pure (.noneResp, mstPersisted)
      | some (_pqrStA, spqrSalt?, pqRatchetMsg) =>
        let ad := firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg
        let mk := P.deriveMsgKeys mkSeed spqrSalt?
        let aeadCt := P.aeadEnc mk ad p.msgPlain
        pure (finishAuthM5SendNoP p.sid p.uEntry p.peerPrincipal?
          p.isFreshPeer false p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt
          p.ephASk p.ephAPk p.spkHon p.opkHon p.pqspkHon p.drKey p.rk1 p.ck1_0
          mkSeed ck1_1 spqrSalt? pqRatchetMsg mk ad aeadCt p.msgPlain
          p.roCache' p.rootRoCache' mst) := by
  unfold finishNonIdealSendPrim
  rw [simulateQ_bind, simulateQ_primQ_chainKdfSeed_m5, pure_bind,
    simulateQ_bind, simulateQ_primQ_chainKdfNext_m5, pure_bind,
    simulateQ_bind, simulateQ_primQ_spqrInitSend_m5, pure_bind]
  cases P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
  | none => rfl
  | some sp =>
    rcases sp with ⟨_, _, _⟩; dsimp only
    rw [simulateQ_bind, simulateQ_primQ_deriveMsgKeys_m5, pure_bind,
      simulateQ_bind, simulateQ_primQ_aeadEnc_m5, pure_bind, simulateQ_pure]

/-- Corrupted-sender receive tail in `PrimBaseSpec` (uses ≤ 5 primitive queries). -/
@[expose] def evalCorruptedTailMuPrim {S : Setup} (drKey : DRKey) (rk1 ck1_0 : Bytes)
    (p : PreparedAuthM5Recv S) :
    OracleComp PrimBaseSpec (Option (DRKey × Bytes × Bytes × Bytes)) :=
  primQ (.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg) >>= fun (sp? : Option (Bytes × Option Bytes)) =>
  match sp? with
  | none => pure none
  | some (_pqrStB, spqrSalt?) =>
    primQ (.chainKdfSeed ck1_0) >>= fun (mkSeed : Bytes) =>
    primQ (.chainKdfNext ck1_0) >>= fun (ck1_1 : Bytes) =>
    primQ (.deriveMsgKeys mkSeed spqrSalt?) >>= fun (mk : MessageKeys) =>
    primQ (.aeadDec mk p.ad p.msg.aeadCt) >>= fun (dec? : Option Bytes) =>
    match dec? with
    | none => pure none
    | some pt => pure (some (drKey, rk1, ck1_1, pt))

theorem primBounded_evalCorruptedTailMuPrim {S : Setup} (drKey : DRKey) (rk1 ck1_0 : Bytes)
    (p : PreparedAuthM5Recv S) :
    PrimBounded (evalCorruptedTailMuPrim drKey rk1 ck1_0 p) 5 := by
  unfold evalCorruptedTailMuPrim
  refine primBounded_bind_le 4 (primBounded_primQ _) (fun sp? => ?_) (by omega)
  cases sp? with
  | none => exact (primBounded_pure' : PrimBounded _ 0).mono (by omega)
  | some sp =>
    rcases sp with ⟨_, _⟩; dsimp only
    refine primBounded_bind_le 3 (primBounded_primQ _) (fun _ => ?_) (by omega)
    refine primBounded_bind_le 2 (primBounded_primQ _) (fun _ => ?_) (by omega)
    refine primBounded_bind_le 1 (primBounded_primQ _) (fun _ => ?_) (by omega)
    refine primBounded_bind_le 0 (primBounded_primQ _) (fun dec? => ?_) (by omega)
    cases dec? <;> exact primBounded_pure'

theorem simulateQ_evalCorruptedTailMuPrim {S : Setup} (P : Primitives)
    (drKey : DRKey) (rk1 ck1_0 : Bytes) (p : PreparedAuthM5Recv S) :
    simulateQ (primBaseImpl P) (evalCorruptedTailMuPrim drKey rk1 ck1_0 p) =
      pure (match P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
        | none => none
        | some (_pqrStB, spqrSalt?) =>
          match P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?) p.ad p.msg.aeadCt with
          | none => none
          | some pt => some (drKey, rk1, P.chainKdfNext ck1_0, pt)) := by
  unfold evalCorruptedTailMuPrim
  rw [simulateQ_bind, simulateQ_primQ_spqrInitRecv_m5, pure_bind]
  cases P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
  | none => rfl
  | some sp =>
    rcases sp with ⟨_, spqrSalt?⟩; dsimp only
    rw [simulateQ_bind, simulateQ_primQ_chainKdfSeed_m5, pure_bind,
      simulateQ_bind, simulateQ_primQ_chainKdfNext_m5, pure_bind,
      simulateQ_bind, simulateQ_primQ_deriveMsgKeys_m5, pure_bind,
      simulateQ_bind, simulateQ_primQ_aeadDec_m5, pure_bind]
    cases P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?) p.ad p.msg.aeadCt <;>
      simp

/-- Receive schedule for `aeadMuIntReductionAuthM5_A` (≤ 0 enc, ≤ 1 forge, ≤ 5 prim queries). -/
@[expose] def evalAuthM5MonARecvScheduleMuPrim {S : Setup} (muSt : AuthM5MuAState S)
    (p : PreparedAuthM5Recv S) :
    OracleComp AeadMuIntSimSpec
      (AuthM5RecvScheduleRes S × List ((SessionId S × List.Vector UInt8 32) × Nat) × Nat) :=
  let mst := { muSt.mst with hyb := p.hstDec }
  let st := p.hstDec.base
  match p.matchedSess? with
  | some s =>
    let drKey := s.drKey
    if p.sameEph then
      primMuQ (.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg) >>= fun sp? =>
      match sp? with
      | none =>
        pure ((none, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
          muSt.saltKeys, muSt.nextKey)
      | some (_pqrStB, spqrSalt?) =>
        if sameSaltKey spqrSalt? s.spqrSalt? then
          if p.ad == s.ad && p.msg.aeadCt == s.aeadCt then
            pure ((some (drKey, s.rk1, s.ck1_1, s.msgPlain),
                st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
              muSt.saltKeys, muSt.nextKey)
          else
            match muSt.sendKeys.lookup s.sid with
            | some idx =>
              tryForgeMuQ idx p.ad p.msg.aeadCt >>= fun _ =>
              pure ((none, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
                muSt.saltKeys, muSt.nextKey)
            | none =>
              pure ((none, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
                muSt.saltKeys, muSt.nextKey)
        else
          let effSalt := effectiveHkdfSaltBytes spqrSalt?
          match muSt.saltKeys.lookup (s.sid, effSalt) with
          | some idx =>
            tryForgeMuQ idx p.ad p.msg.aeadCt >>= fun _ =>
            pure ((none, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
              muSt.saltKeys, muSt.nextKey)
          | none =>
            let idx := muSt.nextKey
            tryForgeMuQ idx p.ad p.msg.aeadCt >>= fun _ =>
            pure ((none, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
              ((s.sid, effSalt), idx) :: muSt.saltKeys, idx + 1)
    else
      unifMu (evalIdealRootCache mst.idealRootCache s.sid p.dhRatchet) >>= fun (_, irc') =>
      pure ((none, st.roCache, st.rootRoCache, irc', mst.mkSaltCache),
        muSt.saltKeys, muSt.nextKey)
  | none =>
    unifMu (AuthSubHops1to3.evalHkdfRoPure st.roCache p.secrets) >>= fun (drKey, roCache') =>
    unifMu (AuthSubHops1to3.evalRootKdfRoPure st.rootRoCache drKey.rootKey p.dhRatchet) >>= fun ((rk1, ck1_0), rootRoCache') =>
    if p.isUncorruptedHonestSender then
      pure ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
        muSt.saltKeys, muSt.nextKey)
    else
      embedPrimMu (evalCorruptedTailMuPrim drKey rk1 ck1_0 p) >>= fun opt =>
      pure ((opt, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
        muSt.saltKeys, muSt.nextKey)

/-- Single-query step of `aeadMuIntReductionAuthM5_A`. -/
@[expose] def stepAuthM5MuAPrim (S : Setup) (q : AuthQuery S) (muSt : AuthM5MuAState S) :
    OracleComp AeadMuIntSimSpec (AuthResponse × AuthM5MuAState S) :=
  match q with
  | .sendOPK u i bundle m0 m1 =>
    if bundle.opkB?.isNone then pure (.noneResp, muSt)
    else
      embedPrimMu (prepareAuthM5SendPrim false false S (.sendOPK u i) u bundle m0 m1 muSt.mst) >>= fun p? =>
      match p? with
      | none => pure (.noneResp, muSt)
      | some p =>
        if p.isIdealSend then
          let mstPersisted : AuthM5State S :=
            { muSt.mst with
              hyb := { muSt.mst.hyb with
                base := { muSt.mst.hyb.base with roCache := p.roCache', rootRoCache := p.rootRoCache' } } }
          unifMu sampleBytes32 >>= fun mkSeed =>
          unifMu sampleBytes32 >>= fun ck1_1 =>
          primMuQ (.spqrInitSend p.drKey.pqrKey p.spqrCoins) >>= fun sp? =>
          match sp? with
          | none => pure (.noneResp, { muSt with mst := mstPersisted })
          | some (_pqrStA, spqrSalt?, pqRatchetMsg) =>
            let ad := firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg
            let idx := muSt.nextKey
            encOnceMuQ idx ad p.msgPlain >>= fun ct? =>
            match ct? with
            | none => pure (.noneResp, { muSt with mst := mstPersisted })
            | some aeadCt =>
              let r := finishAuthM5SendNoP p.sid p.uEntry p.peerPrincipal?
                p.isFreshPeer true p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt
                p.ephASk p.ephAPk p.spkHon p.opkHon p.pqspkHon p.drKey p.rk1 p.ck1_0
                mkSeed ck1_1 spqrSalt? pqRatchetMsg dummyMsgKeysA ad aeadCt p.msgPlain
                p.roCache' p.rootRoCache' muSt.mst
              pure (r.1, {
                mst := r.2, sendKeys := (p.sid, idx) :: muSt.sendKeys,
                saltKeys := muSt.saltKeys, nextKey := idx + 1 })
        else
          embedPrimMu (finishNonIdealSendPrim p muSt.mst) >>= fun (resp, mst') =>
          pure (resp, { muSt with mst := mst' })
  | .sendNoOPK u i bundle m0 m1 =>
    if bundle.opkB?.isSome then pure (.noneResp, muSt)
    else
      embedPrimMu (prepareAuthM5SendPrim false false S (.sendNoOPK u i) u bundle m0 m1 muSt.mst) >>= fun p? =>
      match p? with
      | none => pure (.noneResp, muSt)
      | some p =>
        if p.isIdealSend then
          let mstPersisted : AuthM5State S :=
            { muSt.mst with
              hyb := { muSt.mst.hyb with
                base := { muSt.mst.hyb.base with roCache := p.roCache', rootRoCache := p.rootRoCache' } } }
          unifMu sampleBytes32 >>= fun mkSeed =>
          unifMu sampleBytes32 >>= fun ck1_1 =>
          primMuQ (.spqrInitSend p.drKey.pqrKey p.spqrCoins) >>= fun sp? =>
          match sp? with
          | none => pure (.noneResp, { muSt with mst := mstPersisted })
          | some (_pqrStA, spqrSalt?, pqRatchetMsg) =>
            let ad := firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg
            let idx := muSt.nextKey
            encOnceMuQ idx ad p.msgPlain >>= fun ct? =>
            match ct? with
            | none => pure (.noneResp, { muSt with mst := mstPersisted })
            | some aeadCt =>
              let r := finishAuthM5SendNoP p.sid p.uEntry p.peerPrincipal?
                p.isFreshPeer true p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt
                p.ephASk p.ephAPk p.spkHon p.opkHon p.pqspkHon p.drKey p.rk1 p.ck1_0
                mkSeed ck1_1 spqrSalt? pqRatchetMsg dummyMsgKeysA ad aeadCt p.msgPlain
                p.roCache' p.rootRoCache' muSt.mst
              pure (r.1, {
                mst := r.2, sendKeys := (p.sid, idx) :: muSt.sendKeys,
                saltKeys := muSt.saltKeys, nextKey := idx + 1 })
        else
          embedPrimMu (finishNonIdealSendPrim p muSt.mst) >>= fun (resp, mst') =>
          pure (resp, { muSt with mst := mst' })
  | .recvOPK k j o msg =>
    embedPrimMu (prepareAuthM5RecvOPKPrim false S k j o msg muSt.mst) >>= fun p? =>
    match p? with
    | none => pure (.noneResp, muSt)
    | some p =>
      evalAuthM5MonARecvScheduleMuPrim muSt p >>= fun (schedRes, saltKeys', nextKey') =>
      embedPrimMu (p.tag.finishPrim false schedRes) >>= fun (resp, mst') =>
      pure (resp, { mst := mst', sendKeys := muSt.sendKeys, saltKeys := saltKeys', nextKey := nextKey' })
  | .recvNoOPK k j l msg =>
    embedPrimMu (prepareAuthM5RecvNoOPKPrim false S k j l msg muSt.mst) >>= fun p? =>
    match p? with
    | none => pure (.noneResp, muSt)
    | some p =>
      evalAuthM5MonARecvScheduleMuPrim muSt p >>= fun (schedRes, saltKeys', nextKey') =>
      embedPrimMu (p.tag.finishPrim false schedRes) >>= fun (resp, mst') =>
      pure (resp, { mst := mst', sendKeys := muSt.sendKeys, saltKeys := saltKeys', nextKey := nextKey' })
  | .initPrin _ | .corruptIK _ | .genSPK _ _ | .genOPK _ _ _ | .registerKey _
  | .roQuery _ | .roRootQuery _ _ | .revealDhSecrets =>
    embedPrimMu (stepAuthM5OtherPrim false S q muSt.mst) >>= fun (resp, mst') =>
    pure (resp, { muSt with mst := mst' })

/-- Branch-A multi-user AEAD INT-CTXT reduction (`q_enc = S.N_send_tot`, `q_dec = S.N_recv_tot`,
    `q_prim = b.q_total * (S.N_dh * 26 + 18)`). -/
@[expose] def aeadMuIntReductionAuthM5_A (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) : AeadMuIntCtxtAdv where
  run :=
    unifMu ($ᵗ Bool) >>= fun secb =>
    runWithMuStep (stepAuthM5MuAPrim S) A.1.run (AuthM5MuAState.empty S secb) >>= fun _ =>
    pure ()
  q_enc := S.N_send_tot
  q_dec := S.N_recv_tot
  q_prim := b.q_total * (S.N_dh * 26 + 18)

/-! ## Section 2: Query bounds for `aeadMuIntReductionAuthM5_A` and `prfAfterRun` -/

theorem muBounded_evalAuthM5MonARecvScheduleMuPrim {S : Setup} (muSt : AuthM5MuAState S)
    (p : PreparedAuthM5Recv S) :
    MuBounded (evalAuthM5MonARecvScheduleMuPrim muSt p) 0 1 5 := by
  unfold evalAuthM5MonARecvScheduleMuPrim; dsimp only
  cases p.matchedSess? with
  | some s =>
    dsimp only
    cases p.sameEph
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact muBounded_bind_le 0 1 5 (muBounded_unifMu _ 0 0 0) (fun _ => muBounded_pure')
    · simp only [↓reduceIte]
      refine muBounded_bind_le 0 1 4 (muBounded_primMuQ _) (fun sp? => ?_)
      cases sp? with
      | none => exact muBounded_pure'
      | some sp =>
        rcases sp with ⟨_, spqrSalt?⟩; dsimp only
        split_ifs
        · exact muBounded_pure'
        · cases muSt.sendKeys.lookup s.sid with
          | none => exact muBounded_pure'
          | some idx =>
            exact muBounded_bind_le 0 0 4 (muBounded_tryForgeMuQ idx _ _) (fun _ => muBounded_pure')
        · cases muSt.saltKeys.lookup (s.sid, effectiveHkdfSaltBytes spqrSalt?) with
          | none =>
            exact muBounded_bind_le 0 0 4 (muBounded_tryForgeMuQ _ _ _) (fun _ => muBounded_pure')
          | some idx =>
            exact muBounded_bind_le 0 0 4 (muBounded_tryForgeMuQ idx _ _) (fun _ => muBounded_pure')
  | none =>
    dsimp only
    refine muBounded_bind_le 0 1 5 (muBounded_unifMu _ 0 0 0) (fun x1 => ?_)
    rcases x1 with ⟨drKey, _⟩; dsimp only
    refine muBounded_bind_le 0 1 5 (muBounded_unifMu _ 0 0 0) (fun x2 => ?_)
    rcases x2 with ⟨⟨rk1, ck1_0⟩, _⟩; dsimp only
    cases p.isUncorruptedHonestSender
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact muBounded_bind_le 0 1 0
        (muBounded_embedPrimMu _ 0 0 5 (primBounded_evalCorruptedTailMuPrim drKey rk1 ck1_0 p))
        (fun _ => muBounded_pure')
    · simp only [↓reduceIte]; exact muBounded_pure'

private abbrev sendMuABody (S : Setup) (sid : SessionId S) (u : Fin S.N_id)
    (bundle : PreKeyBundleInput) (m0 m1 : Bytes) (muSt : AuthM5MuAState S) :
    OracleComp AeadMuIntSimSpec (AuthResponse × AuthM5MuAState S) :=
  embedPrimMu (prepareAuthM5SendPrim false false S sid u bundle m0 m1 muSt.mst) >>= fun p? =>
  match p? with
  | none => pure (.noneResp, muSt)
  | some p =>
    if p.isIdealSend then
      let mstPersisted : AuthM5State S :=
        { muSt.mst with
          hyb := { muSt.mst.hyb with
            base := { muSt.mst.hyb.base with roCache := p.roCache', rootRoCache := p.rootRoCache' } } }
      unifMu sampleBytes32 >>= fun mkSeed =>
      unifMu sampleBytes32 >>= fun ck1_1 =>
      primMuQ (.spqrInitSend p.drKey.pqrKey p.spqrCoins) >>= fun sp? =>
      match sp? with
      | none => pure (.noneResp, { muSt with mst := mstPersisted })
      | some (_pqrStA, spqrSalt?, pqRatchetMsg) =>
        let ad := firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg
        let idx := muSt.nextKey
        encOnceMuQ idx ad p.msgPlain >>= fun ct? =>
        match ct? with
        | none => pure (.noneResp, { muSt with mst := mstPersisted })
        | some aeadCt =>
          let r := finishAuthM5SendNoP p.sid p.uEntry p.peerPrincipal?
            p.isFreshPeer true p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt
            p.ephASk p.ephAPk p.spkHon p.opkHon p.pqspkHon p.drKey p.rk1 p.ck1_0
            mkSeed ck1_1 spqrSalt? pqRatchetMsg dummyMsgKeysA ad aeadCt p.msgPlain
            p.roCache' p.rootRoCache' muSt.mst
          pure (r.1, {
            mst := r.2, sendKeys := (p.sid, idx) :: muSt.sendKeys,
            saltKeys := muSt.saltKeys, nextKey := idx + 1 })
    else
      embedPrimMu (finishNonIdealSendPrim p muSt.mst) >>= fun (resp, mst') =>
      pure (resp, { muSt with mst := mst' })

theorem muBounded_stepAuthM5MuAPrim (S : Setup) (q : AuthQuery S) (muSt : AuthM5MuAState S) :
    MuBounded (stepAuthM5MuAPrim S q muSt)
      (if isAuthSendQuery (.inr q) then 1 else 0)
      (if isAuthRecvQuery (.inr q) then 1 else 0)
      (S.N_dh * 26 + 18) := by
  have hSendBody : ∀ (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes),
      MuBounded (sendMuABody S sid u bundle m0 m1 muSt) 1 0 (S.N_dh * 26 + 18) := by
    intro sid u bundle m0 m1
    refine muBounded_bind_le 1 0 5
      (muBounded_embedPrimMu _ 0 0 (S.N_dh * 26 + 13)
        ((primBounded_prepareAuthM5SendPrim false false S sid u bundle m0 m1 muSt.mst).mono (by omega)))
      fun p? => ?_
    cases p? with
    | none => exact muBounded_pure'
    | some p =>
      by_cases hI : p.isIdealSend = true
      · simp only [hI, ↓reduceIte]
        refine muBounded_bind_le 1 0 5 (muBounded_unifMu _ 0 0 0) fun _ =>
          muBounded_bind_le 1 0 5 (muBounded_unifMu _ 0 0 0) fun _ =>
          muBounded_bind_le 1 0 4 (muBounded_primMuQ _) fun sp? => ?_
        cases sp? with
        | none => exact muBounded_pure'
        | some sp =>
          rcases sp with ⟨_, _, _⟩; dsimp only
          refine muBounded_bind_le 0 0 4 (muBounded_encOnceMuQ _ _ _) fun ct? => ?_
          cases ct? <;> exact muBounded_pure'
      · simp only [hI, Bool.false_eq_true, ↓reduceIte]
        exact muBounded_bind_le 1 0 0
          (muBounded_embedPrimMu _ 0 0 5 (primBounded_finishNonIdealSendPrim p muSt.mst))
          fun _ => muBounded_pure'
  have hRecvCont : ∀ p? : Option (PreparedAuthM5Recv S),
      MuBounded (match p? with
        | none => pure (.noneResp, muSt)
        | some p =>
          evalAuthM5MonARecvScheduleMuPrim muSt p >>= fun (schedRes, saltKeys', nextKey') =>
          embedPrimMu (p.tag.finishPrim false schedRes) >>= fun (resp, mst') =>
          pure (resp, { mst := mst', sendKeys := muSt.sendKeys, saltKeys := saltKeys', nextKey := nextKey' }))
        0 1 (S.N_dh * 12 + 5) := fun p? => by
    cases p? with
    | none => exact muBounded_pure'
    | some p =>
      refine muBounded_bind_le 0 0 (S.N_dh * 12) (muBounded_evalAuthM5MonARecvScheduleMuPrim muSt p)
        fun ⟨schedRes, _, _⟩ => muBounded_bind_le 0 0 0
          (muBounded_embedPrimMu _ 0 0 (S.N_dh * 12)
            ((primBounded_authM5RecvTag_finishPrim false p.tag schedRes).mono (by omega)))
          fun _ => muBounded_pure'
  unfold stepAuthM5MuAPrim
  cases q with
  | sendOPK u i bundle m0 m1 =>
    simp only [isAuthSendQuery, isAuthRecvQuery, ↓reduceIte]
    split_ifs
    · exact muBounded_pure'
    · exact hSendBody (.sendOPK u i) u bundle m0 m1
  | sendNoOPK u i bundle m0 m1 =>
    simp only [isAuthSendQuery, isAuthRecvQuery, ↓reduceIte]
    split_ifs
    · exact muBounded_pure'
    · exact hSendBody (.sendNoOPK u i) u bundle m0 m1
  | recvOPK k j o msg =>
    simp only [isAuthSendQuery, isAuthRecvQuery, ↓reduceIte]
    exact muBounded_bind_le 0 1 (S.N_dh * 12 + 5)
      (muBounded_embedPrimMu _ 0 0 (S.N_dh * 14 + 13)
        ((primBounded_prepareAuthM5RecvOPKPrim false S k j o msg muSt.mst).mono (by omega))) hRecvCont
  | recvNoOPK k j l msg =>
    simp only [isAuthSendQuery, isAuthRecvQuery, ↓reduceIte]
    exact muBounded_bind_le 0 1 (S.N_dh * 12 + 5)
      (muBounded_embedPrimMu _ 0 0 (S.N_dh * 14 + 13)
        ((primBounded_prepareAuthM5RecvNoOPKPrim false S k j l msg muSt.mst).mono (by omega))) hRecvCont
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
  | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
    simp only [isAuthSendQuery, isAuthRecvQuery, ↓reduceIte]
    exact muBounded_bind_le 0 0 0
      (muBounded_embedPrimMu _ 0 0 (S.N_dh * 26 + 18)
        ((primBounded_stepAuthM5OtherPrim false S _ muSt.mst).mono (by omega))) fun _ => muBounded_pure'

theorem aeadMuIntReductionAuthM5_A_bounded (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    (aeadMuIntReductionAuthM5_A S b A).Bounded := by
  change MuBounded (aeadMuIntReductionAuthM5_A S b A).run
    S.N_send_tot S.N_recv_tot (b.q_total * (S.N_dh * 26 + 18))
  unfold aeadMuIntReductionAuthM5_A; dsimp only
  refine muBounded_bind_le S.N_send_tot S.N_recv_tot (b.q_total * (S.N_dh * 26 + 18))
    (muBounded_unifMu _ 0 0 0) (fun secb => ?_)
  have hRun : MuBounded
      (runWithMuStep (stepAuthM5MuAPrim S) A.1.run (AuthM5MuAState.empty S secb))
      S.N_send_tot S.N_recv_tot (b.q_total * (S.N_dh * 26 + 18)) :=
    ⟨isQueryBoundP_runWithMuStep_counted isMuEncQuery (fun _ h => by cases h)
      isAuthSendQuery (fun _ h => by cases h) (stepAuthM5MuAPrim S)
      (fun gq st => (muBounded_stepAuthM5MuAPrim S gq st).1)
      A.1.run S.N_send_tot A.2.2.1 (AuthM5MuAState.empty S secb),
     isQueryBoundP_runWithMuStep_counted isMuForgeQuery (fun _ h => by cases h)
      isAuthRecvQuery (fun _ h => by cases h) (stepAuthM5MuAPrim S)
      (fun gq st => (muBounded_stepAuthM5MuAPrim S gq st).2.1)
      A.1.run S.N_recv_tot A.2.2.2.1 (AuthM5MuAState.empty S secb),
     isQueryBoundP_runWithMuStep_prim (stepAuthM5MuAPrim S) (S.N_dh * 26 + 18)
      (fun gq st => (muBounded_stepAuthM5MuAPrim S gq st).2.2)
      A.1.run b.q_total A.2.2.2.2.2.1 (AuthM5MuAState.empty S secb)⟩
  exact muBounded_bind_le 0 0 0 hRun (fun _ => muBounded_pure')

/-- Per-rank `prfHmacSpec` query bound for `prfAfterRun j B` (`j < B.q_enc + B.q_dec`). -/
theorem isQueryBoundP_prfAfterRun_prf (j : ℕ) (B : AeadMuIntCtxtAdv) (hB : B.Bounded)
    (hj : j < B.q_enc + B.q_dec) :
    IsQueryBoundP (prfAfterRun j B) (fun q => q.isRight = true) (B.q_dec + 1) := by
  have hAll := prfHmacOfMu_prf B hB
  change IsQueryBoundP
    (prfHmacUnif (sampleIndexRange (B.q_enc + B.q_dec)) >>= fun r => prfAfterRun r B)
    (fun q => q.isRight = true) (B.q_dec + 1) at hAll
  have hPos : 0 < B.q_enc + B.q_dec := Nat.lt_of_le_of_lt (Nat.zero_le _) hj
  have hStep : ∀ (oa : ProbComp ℕ) (f : ℕ → OracleComp PrfHmacSimSpec Bool) (n : ℕ),
      IsQueryBoundP (prfHmacUnif oa >>= f) (fun q => q.isRight = true) n →
      ∀ r ∈ support oa, IsQueryBoundP (f r) (fun q => q.isRight = true) n := by
    intro oa f n h r hr
    induction oa using OracleComp.inductionOn with
    | pure a =>
      simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr
      change IsQueryBoundP (pure r >>= f) (fun q => q.isRight = true) n at h
      simpa only [pure_bind] using h
    | query_bind t k ih =>
      simp only [support_bind, support_query, Set.mem_iUnion] at hr
      rcases hr with ⟨u, _, hru⟩
      change IsQueryBoundP
        ((liftM (OracleSpec.query (spec := PrfHmacSimSpec) (Sum.inl (Sum.inl t))) >>=
          fun u => prfHmacUnif (k u)) >>= f) (fun q => q.isRight = true) n at h
      rw [bind_assoc, isQueryBoundP_query_bind_iff] at h
      have hu := h.2 u
      simp only [Sum.isRight_inl, Bool.false_eq_true, ↓reduceIte] at hu
      exact ih u hu hru
  have hMem : j ∈ support (sampleIndexRange (B.q_enc + B.q_dec)) := by
    unfold sampleIndexRange
    simp only [hPos, ↓reduceDIte, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff]
    exact ⟨⟨j, hj⟩, by simp, rfl⟩
  exact hStep _ _ _ hAll j hMem

/-- Per-rank primitive query bound for `prfAfterRun j B`. -/
theorem isQueryBoundP_prfAfterRun_prim (j : ℕ) (B : AeadMuIntCtxtAdv) (hB : B.Bounded) :
    IsQueryBoundP (prfAfterRun j B) (fun q => isPrimQuery q = true) (B.q_prim + B.q_enc + B.q_dec) := by
  unfold prfAfterRun
  rw [prfHmacOfMuRunAt_eq]
  refine (isQueryBoundP_bind (m := 0) (prfMuRun_prim j B.run B.q_prim B.q_enc B.q_dec hB.2.2 hB.1 hB.2.1 {})
    (fun p _ => ?_)).mono (by omega)
  exact (isQueryBoundP_bind (m := 0) (prfHmacFinish_prim j _ _ 0)
    (fun _ _ => isQueryBoundP_pure _ _ 0)).mono (by omega)

/-! ## Section 3: Semantic MAC-input discipline (`MacInputDisciplined'`) -/

/-- Honest-principal key-derivation invariant: every entry in `principals` has `ikAPk = P.x25519Base sk`. -/
private def PrinInvM5 {S : Setup} (P : Primitives) (mst : AuthM5State S) : Prop :=
  ∀ e ∈ mst.hyb.base.principals, ∃ sk, e.2.ikAPk = P.x25519Base sk

/-- Combined structural invariant preserved by `stepAuthM5MuAPrim` under `primDetImpl P`. -/
private def MuAInv {S : Setup} (P : Primitives) (muSt : AuthM5MuAState S) : Prop :=
  ValidAuthM5 S P muSt.mst ∧ ValidAdvKeysPow8 P muSt.mst.hyb.base.advKeys ∧ PrinInvM5 P muSt.mst

theorem cacheAuthAdvKeysM5_eq_self {S : Setup} (P : Primitives) (mst : AuthM5State S)
    (hAdv : ValidAdvKeysPow8 P mst.hyb.base.advKeys) :
    cacheAuthAdvKeysM5 P mst = mst := by
  have hMap : ∀ l : List (Bytes × Bytes), ValidAdvKeysPow8 P l →
      l.map (fun (e : Bytes × Bytes) => (P.pow8 e.2, e.2)) = l := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons e es ih =>
      intro hL
      rcases e with ⟨p8, pk⟩
      have hHead := hL (p8, pk) List.mem_cons_self
      have hTail : ValidAdvKeysPow8 P es := fun x hx => hL x (List.mem_cons_of_mem _ hx)
      dsimp only at hHead
      simp only [List.map_cons, ih hTail, ← hHead]
  have hAk := hMap mst.hyb.base.advKeys hAdv
  rcases mst with ⟨⟨base, ik, rk, idS⟩, irc, mkc⟩
  rcases base with ⟨secb, hw, pr, spk, opk, sess, us, ur1, ur2, skb, so, sn, ro, rn, rc, rrc, ak⟩
  dsimp only [cacheAuthAdvKeysM5] at hAk ⊢
  rw [hAk]

private theorem authM5Step_other_fields {S : Setup} (P : Primitives) (q : AuthQuery S)
    (mst : AuthM5State S)
    (hOther : ¬ isAuthSendQuery (.inr q) ∧ ¬ isAuthRecvQuery (.inr q))
    (hPrin : PrinInvM5 P mst) :
    ∀ x ∈ support (authM5Step .g4_fn false S P q mst),
      PrinInvM5 P x.2 ∧
      x.2.hyb.base.usedSendSessions = mst.hyb.base.usedSendSessions ∧
      x.2.hyb.idealSessions = mst.hyb.idealSessions ∧
      x.2.mkSaltCache = mst.mkSaltCache := by
  intro x hx
  unfold authM5Step at hx
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hx
  cases q with
  | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ => exact False.elim (hOther.1 trivial)
  | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => exact False.elim (hOther.2 trivial)
  | initPrin u =>
    simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
    rcases hx with ⟨⟨_, st'⟩, hq, rfl⟩
    unfold pqxdhAuthImpl1KeyG at hq; dsimp only at hq
    rw [StateT.run_bind, StateT.run_get, pure_bind] at hq
    by_cases hA : (mst.hyb.base.principals.any (fun (idx, _) => idx == u.val)) = true
    · simp only [hA, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hq
      rw [(Prod.mk.inj hq).2]; exact ⟨hPrin, rfl, rfl, rfl⟩
    · simp only [Bool.eq_false_iff.mpr hA, Bool.false_eq_true, ↓reduceIte,
        StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure,
        pure_bind, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hq
      rcases hq with ⟨_, ⟨secIKA0, _, rfl⟩, hEq⟩; rw [(Prod.mk.inj hEq).2]
      exact ⟨fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ ⟨secIKA0, rfl⟩) (hPrin e), rfl, rfl, rfl⟩
  | corruptIK u =>
    simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
    rcases hx with ⟨⟨_, st'⟩, hq, rfl⟩
    unfold pqxdhAuthImpl1KeyG at hq; dsimp only at hq
    rw [StateT.run_bind, StateT.run_get, pure_bind] at hq
    cases hF : mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
    | none =>
      simp only [hF, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hq
      rw [(Prod.mk.inj hq).2]; exact ⟨hPrin, rfl, rfl, rfl⟩
    | some _ =>
      simp only [hF, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
        support_pure, Set.mem_singleton_iff] at hq
      rw [(Prod.mk.inj hq).2]
      exact ⟨fun e he => by rcases List.mem_map.mp he with ⟨e0, he0, rfl⟩; split_ifs <;> exact hPrin e0 he0,
        rfl, rfl, rfl⟩
  | genSPK u j =>
    simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
    rcases hx with ⟨⟨_, st'⟩, hq, rfl⟩
    unfold pqxdhAuthImpl1KeyG at hq; dsimp only at hq
    rw [StateT.run_bind, StateT.run_get, pure_bind] at hq
    by_cases hA : (mst.hyb.base.spkBundles.any (fun (k, _) => k == (u.val, j.val))) = true
    · simp only [hA, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hq
      rw [(Prod.mk.inj hq).2]; exact ⟨hPrin, rfl, rfl, rfl⟩
    · simp only [Bool.eq_false_iff.mpr hA, Bool.false_eq_true, ↓reduceIte] at hq
      cases hF : mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
      | none =>
        simp only [hF, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hq
        rw [(Prod.mk.inj hq).2]; exact ⟨hPrin, rfl, rfl, rfl⟩
      | some _ =>
        simp only [hF, StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
          StateT.run_pure, pure_bind, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hq
        rcases hq with ⟨_, ⟨_, _, rfl⟩, _, _, _, _, _, _, hEq⟩
        rw [(Prod.mk.inj hEq).2]; exact ⟨hPrin, rfl, rfl, rfl⟩
  | genOPK k j o =>
    simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
    rcases hx with ⟨⟨_, st'⟩, hq, rfl⟩
    unfold pqxdhAuthImpl1KeyG at hq; dsimp only at hq
    rw [StateT.run_bind, StateT.run_get, pure_bind] at hq
    by_cases hA : (mst.hyb.base.opkEntries.any (fun (idx, _) => idx == (k.val, j.val, o.val))) = true
    · simp only [hA, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hq
      rw [(Prod.mk.inj hq).2]; exact ⟨hPrin, rfl, rfl, rfl⟩
    · simp only [Bool.eq_false_iff.mpr hA, Bool.false_eq_true, ↓reduceIte,
        StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure,
        pure_bind, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hq
      rcases hq with ⟨_, ⟨_, _, rfl⟩, hEq⟩; rw [(Prod.mk.inj hEq).2]; exact ⟨hPrin, rfl, rfl, rfl⟩
  | registerKey pk =>
    simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
    rcases hx with ⟨⟨_, st'⟩, hq, rfl⟩
    unfold pqxdhAuthImpl1KeyG at hq; dsimp only at hq
    rw [StateT.run_bind, StateT.run_get, pure_bind] at hq
    cases hReg : registerAdvKey P mst.hyb.base.advKeys pk with
    | none =>
      simp only [hReg, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hq
      rw [(Prod.mk.inj hq).2]; exact ⟨hPrin, rfl, rfl, rfl⟩
    | some _ =>
      simp only [hReg, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
        support_pure, Set.mem_singleton_iff] at hq
      rw [(Prod.mk.inj hq).2]; exact ⟨hPrin, rfl, rfl, rfl⟩
  | roQuery _ | roRootQuery _ _ =>
    simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
    rcases hx with ⟨⟨_, st'⟩, hq, rfl⟩
    unfold pqxdhAuthImpl1KeyG at hq; dsimp only at hq
    rw [StateT.run_bind, StateT.run_get, pure_bind] at hq
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure,
      pure_bind, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hq
    rcases hq with ⟨_, _, hEq⟩; rw [(Prod.mk.inj hEq).2]; exact ⟨hPrin, rfl, rfl, rfl⟩
  | revealDhSecrets =>
    simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
    rcases hx with ⟨⟨_, st'⟩, hq, rfl⟩
    unfold pqxdhAuthImpl1KeyG at hq; dsimp only at hq
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hq
    rw [(Prod.mk.inj hq).2]; exact ⟨hPrin, rfl, rfl, rfl⟩

private theorem authM5RecvTag_finishPure_fields {S : Setup} (P : Primitives)
    (tag : AuthM5RecvTag S) (schedRes : AuthM5RecvScheduleRes S) :
    let st' := (tag.finishPure false P schedRes).2
    st'.hyb.base.principals = tag.hstDec.base.principals ∧
    st'.hyb.base.advKeys = tag.hstDec.base.advKeys ∧
    st'.hyb.base.usedSendSessions = tag.hstDec.base.usedSendSessions ∧
    st'.hyb.idealSessions = tag.hstDec.idealSessions ∧
    st'.mkSaltCache = schedRes.2.2.2.2 := by
  rcases schedRes with ⟨opt, rc, rrc, irc, mkc⟩
  cases tag with
  | opk k j o kEntry bEntry oEntry usedTriples' msg hstDec
  | noOpk k j l kEntry bEntry usedTriples' msg hstDec =>
    dsimp only [AuthM5RecvTag.finishPure, AuthM5RecvTag.hstDec, finishAuthM5RecvOPK, finishAuthM5RecvNoOPK]
    cases opt with
    | none => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | some val =>
      rcases val with ⟨_, _, _, _⟩; dsimp only
      cases findHonestPrincipal P hstDec.base.principals msg.hdr.ikAPk with
      | none => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      | some sp => rcases sp with ⟨_, pE⟩; dsimp only; cases pE.corrupted <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem validAuthM5_cacheAuthAdvKeysM5 {S : Setup} (P : Primitives) (mst : AuthM5State S)
    (hV : ValidAuthM5 S P mst) : ValidAuthM5 S P (cacheAuthAdvKeysM5 P mst) :=
  ⟨hV.validEc, hV.sess_le, hV.ideal_le, hV.sentOPK_le, hV.sentNoOPK_le, hV.validKem⟩

private theorem prepareAuthM5SendPure_goodAd {S : Setup} (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (mst : AuthM5State S) (hPrin : PrinInvM5 P mst) :
    ∀ p? ∈ support (prepareAuthM5SendPure false false P sid u bundle m0 m1 mst),
      ∀ p, p? = some p →
        p.sid = sid ∧
        mst.hyb.base.usedSendSessions.contains sid = false ∧
        (p.isIdealSend = true →
          ∀ pqMsg : Bytes, goodFirstMsgAD (firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqMsg) = true) := by
  intro p? hp? p hEq; subst hEq
  have hNU := prepareAuthM5SendPure_notUsed false false P sid u bundle m0 m1 mst hp?
  refine ⟨hNU.1, hNU.2, fun hIdeal pqMsg => ?_⟩
  unfold prepareAuthM5SendPure at hp?; dsimp only at hp?
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hp?
  cases hLen : (m0.length != m1.length)
  · rw [hLen] at hp?; simp only [Bool.false_eq_true, hNU.2, ↓reduceIte] at hp?
    cases hU : mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
    | none => rw [hU] at hp?; simp only [support_pure, Set.mem_singleton_iff] at hp?; cases hp?
    | some up =>
      rcases up with ⟨_, uEntry⟩; rw [hU] at hp?; dsimp only at hp?
      have hULen : uEntry.ikAPk.length = 32 := by
        obtain ⟨sk, hsk⟩ := hPrin _ (List.mem_of_find?_eq_some hU); rw [hsk]; exact hP.x25519Base_len sk
      have hBody : ∀ (peer? : Option (ℕ × PrincipalEntry)) (isFresh : Bool) (msgPlain : Bytes)
          (hPeerEq : peer? = findHonestPrincipal P mst.hyb.base.principals bundle.ikB)
          (hFLink : isFresh = true → peer?.isSome = true),
          some p ∈ support
            (if !koskBundleOk P mst.hyb.base.principals mst.hyb.base.spkBundles mst.hyb.base.opkEntries mst.hyb.base.advKeys bundle then pure none
             else do
               let ekASk ← sampleScalar32; let kemCoins ← sampleCoins32; let ephASk ← sampleScalar32; let spqrCoins ← sampleCoins32
               let sigPkB := resolveSigPk P mst.hyb.base.principals bundle.ikB
               if !(P.sigVerify sigPkB (encodeEC bundle.spkB) bundle.spkSig && P.sigVerify sigPkB
                   (encodeKEM bundle.pqspkB) bundle.pqspkSig) then pure none
               else match P.kemEncaps bundle.pqspkB kemCoins with
                 | none => pure none
                 | some (ss, kemCt) =>
                   let ekAPk := P.x25519Base ekASk
                   let (spkHon, opkHon, pqspkHon) :=
                     checkBundleProvenanceExact P mst.hyb.base.principals mst.hyb.base.spkBundles mst.hyb.base.opkEntries bundle
                   let spkHonIdeal := checkBundleSpkHonIdeal P mst.hyb.base.principals mst.hyb.base.spkBundles bundle
                   let isIdealSend : Bool := isFresh || (peer?.isSome && spkHonIdeal && pqspkHon)
                   let secrets := buildSecrets (P.x25519 uEntry.secIKA0 bundle.spkB) (P.x25519 ekASk bundle.ikB)
                     (P.x25519 ekASk bundle.spkB) (bundle.opkB?.map (fun ((_,
                         opkPk) : KeyId × Bytes) => P.x25519 ekASk opkPk)) ss
                   let (drKey, roCache') ← sampleSendDrKeyPure P isIdealSend mst.hyb.base.roCache secrets
                   let ephAPk := P.x25519Base ephASk
                   let dhRatchet := P.x25519 ephASk bundle.spkB
                   let ((rk1, ck1_0),
                       rootRoCache') ← sampleSendRkPure P isIdealSend mst.hyb.base.rootRoCache drKey.rootKey dhRatchet
                   pure (some ({
                     sid := sid, uEntry := uEntry, peerPrincipal? := peer?,
                     isFreshPeer := isFresh, isIdealSend := isIdealSend, bundle := bundle, m0 := m0, m1 := m1,
                     ekASk := ekASk, ekAPk := ekAPk, ss := ss, kemCt := kemCt, ephASk := ephASk, ephAPk := ephAPk,
                     spqrCoins := spqrCoins, spkHon := spkHon, opkHon := opkHon, pqspkHon := pqspkHon,
                     drKey := drKey, rk1 := rk1, ck1_0 := ck1_0, roCache' := roCache', rootRoCache' := rootRoCache',
                     msgPlain := msgPlain } : PreparedAuthM5Send S))) →
          goodFirstMsgAD (firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqMsg) = true := by
        intro peer? isFresh msgPlain hPeerEq hFLink hp
        split_ifs at hp
        · simp only [support_pure, Set.mem_singleton_iff] at hp; cases hp
        · simp only [mem_support_bind_iff] at hp
          rcases hp with ⟨ekASk, _, kemCoins, _, ephASk, _, spqrCoins, _, hp⟩
          split_ifs at hp
          · simp only [support_pure, Set.mem_singleton_iff] at hp; cases hp
          · cases hKem : P.kemEncaps bundle.pqspkB kemCoins with
            | none => rw [hKem] at hp; simp only [support_pure, Set.mem_singleton_iff] at hp; cases hp
            | some km =>
              rcases km with ⟨ss, kemCt⟩; rw [hKem] at hp
              simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
              rcases hp with ⟨_, _, _, _, hEqP⟩; injection hEqP with hP'; subst hP'; dsimp only at hIdeal ⊢
              have hPeerSome : (findHonestPrincipal P mst.hyb.base.principals bundle.ikB).isSome = true := by
                rw [← hPeerEq]
                rcases Bool.or_eq_true _ _ |>.mp hIdeal with hF | hR
                · exact hFLink hF
                · exact (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hR).1).1
              obtain ⟨⟨_, pEntry⟩, hFindP⟩ := Option.isSome_iff_exists.mp hPeerSome
              unfold findHonestPrincipal at hFindP
              have hFindSome := List.find?_some hFindP; dsimp only at hFindSome
              have hPow8Eq : P.pow8 pEntry.ikAPk = P.pow8 bundle.ikB := (beq_iff_eq.mp hFindSome).symm
              obtain ⟨skB, hSkB⟩ := hPrin _ (List.mem_of_find?_eq_some hFindP)
              exact goodFirstMsgAD_of _ _ _ _ hULen (hP.pow8_base_len bundle.ikB skB (by rw [← hSkB, hPow8Eq])) (hP.x25519Base_len ephASk)
      cases hFP : findHonestPrincipal P mst.hyb.base.principals bundle.ikB with
      | none =>
        rw [hFP] at hp?; dsimp only at hp?
        by_cases hM : (m0 != m1) = true
        · simp only [hM, Bool.not_false, Bool.true_and, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hp?; cases hp?
        · simp only [Bool.eq_false_iff.mpr hM, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hp?
          exact hBody none false m0 hFP.symm (fun h => by cases h) hp?
      | some pp =>
        rcases pp with ⟨kP, pEntry⟩; rw [hFP] at hp?; dsimp only at hp?
        cases hC : pEntry.corrupted
        · simp only [hC, Bool.not_false, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hp?
          exact hBody (some (kP, pEntry)) true (if mst.hyb.base.secb then m1 else m0) hFP.symm (fun _ => rfl) hp?
        · simp only [hC, Bool.not_true, Bool.not_false, Bool.true_and] at hp?
          by_cases hM : (m0 != m1) = true
          · simp only [hM, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hp?; cases hp?
          · simp only [Bool.eq_false_iff.mpr hM, Bool.false_eq_true, ↓reduceIte] at hp?
            exact hBody (some (kP, pEntry)) false m0 hFP.symm (fun h => by cases h) hp?
  · rw [hLen] at hp?; simp only [↓reduceIte, support_pure, Set.mem_singleton_iff] at hp?; cases hp?

private theorem prepareAuthM5RecvOPKPure_goodAd {S : Setup} (P : Primitives)
    (hP : WellFormedPrimitivesδ P) (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk)
    (msg : PreKeyMsg) (mst : AuthM5State S) (hPrin : PrinInvM5 P mst) {p : PreparedAuthM5Recv S}
    (hEq : prepareAuthM5RecvOPKPure false P k j o msg mst = some p) :
    goodFirstMsgAD p.ad = true := by
  unfold prepareAuthM5RecvOPKPure at hEq; dsimp only at hEq
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hEq
  cases hHdr : (msg.hdr.spkId == UInt32.ofNat j.val && msg.hdr.pqspkId == UInt32.ofNat j.val &&
      msg.hdr.opkId? == some (UInt32.ofNat o.val) && msg.hdr.ikAPk.length == 32 &&
      msg.hdr.ekAPk.length == 32 && msg.ephAPk.length == 32)
  · rw [hHdr] at hEq; simp at hEq
  · rw [hHdr] at hEq; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hEq
    simp only [Bool.and_eq_true, beq_iff_eq] at hHdr
    split at hEq
    · cases hEq
    · split at hEq
      · cases hEq
      · cases hK : mst.hyb.base.principals.find? (fun (idx, _) => idx == k.val) with
        | none => rw [hK] at hEq; cases hEq
        | some kp =>
          rcases kp with ⟨_, kEntry⟩; rw [hK] at hEq
          have hIkBLen : kEntry.ikAPk.length = 32 := by
            obtain ⟨sk, hsk⟩ := hPrin _ (List.mem_of_find?_eq_some hK); rw [hsk]; exact hP.x25519Base_len sk
          cases hB : mst.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
          | none => rw [hB] at hEq; cases hEq
          | some bp =>
            rw [hB] at hEq
            cases hO : mst.hyb.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with
            | none => rw [hO] at hEq; cases hEq
            | some op =>
              rw [hO] at hEq; dsimp only at hEq
              repeat (split at hEq <;> try cases hEq)
              all_goals exact goodFirstMsgAD_of _ _ _ _ hHdr.1.1.2 hIkBLen hHdr.2

private theorem prepareAuthM5RecvNoOPKPure_goodAd {S : Setup} (P : Primitives)
    (hP : WellFormedPrimitivesδ P) (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk)
    (msg : PreKeyMsg) (mst : AuthM5State S) (hPrin : PrinInvM5 P mst) {p : PreparedAuthM5Recv S}
    (hEq : prepareAuthM5RecvNoOPKPure false P k j l msg mst = some p) :
    goodFirstMsgAD p.ad = true := by
  unfold prepareAuthM5RecvNoOPKPure at hEq; dsimp only at hEq
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hEq
  cases hHdr : (msg.hdr.spkId == UInt32.ofNat j.val && msg.hdr.pqspkId == UInt32.ofNat j.val &&
      msg.hdr.opkId? == none && msg.hdr.ikAPk.length == 32 &&
      msg.hdr.ekAPk.length == 32 && msg.ephAPk.length == 32)
  · rw [hHdr] at hEq; simp at hEq
  · rw [hHdr] at hEq; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hEq
    simp only [Bool.and_eq_true, beq_iff_eq] at hHdr
    split at hEq
    · cases hEq
    · split at hEq
      · cases hEq
      · cases hK : mst.hyb.base.principals.find? (fun (idx, _) => idx == k.val) with
        | none => rw [hK] at hEq; cases hEq
        | some kp =>
          rcases kp with ⟨_, kEntry⟩; rw [hK] at hEq
          have hIkBLen : kEntry.ikAPk.length = 32 := by
            obtain ⟨sk, hsk⟩ := hPrin _ (List.mem_of_find?_eq_some hK); rw [hsk]; exact hP.x25519Base_len sk
          cases hB : mst.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
          | none => rw [hB] at hEq; cases hEq
          | some bp =>
            rw [hB] at hEq; dsimp only at hEq
            repeat (split at hEq <;> try cases hEq)
            all_goals exact goodFirstMsgAD_of _ _ _ _ hHdr.1.1.2 hIkBLen hHdr.2

private theorem muOK_unifMu (P : Primitives) {α : Type} (oa : ProbComp α) :
    MuOK P (unifMu oa) (fun _ => True) :=
  muOK_embedPrimMu P _ _ (fun _ _ => trivial)

private theorem muOK_evalAuthM5MonARecvScheduleMuPrim {S : Setup} (P : Primitives)
    (muSt : AuthM5MuAState S) (p : PreparedAuthM5Recv S) (hAd : goodFirstMsgAD p.ad = true) :
    MuOK P (evalAuthM5MonARecvScheduleMuPrim muSt p) (fun _ => True) := by
  unfold evalAuthM5MonARecvScheduleMuPrim; dsimp only
  cases p.matchedSess? with
  | some s =>
    dsimp only; cases p.sameEph
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact muOK_bind_any P _ _ _ (muOK_unifMu P _) fun _ => muOK_pure P _ _ trivial
    · simp only [↓reduceIte]
      refine muOK_bind_any P _ _ _ (muOK_primMuQ P _) fun sp? => ?_
      cases sp? with
      | none => exact muOK_pure P _ _ trivial
      | some sp =>
        rcases sp with ⟨_, spqrSalt?⟩; dsimp only
        split_ifs
        · exact muOK_pure P _ _ trivial
        · cases muSt.sendKeys.lookup s.sid with
          | none => exact muOK_pure P _ _ trivial
          | some idx => exact muOK_bind_any P _ _ _ (muOK_tryForgeMuQ P idx p.ad p.msg.aeadCt hAd) fun _ => muOK_pure P _ _ trivial
        · cases muSt.saltKeys.lookup (s.sid, effectiveHkdfSaltBytes spqrSalt?) <;>
            exact muOK_bind_any P _ _ _ (muOK_tryForgeMuQ P _ p.ad p.msg.aeadCt hAd) fun _ => muOK_pure P _ _ trivial
  | none =>
    dsimp only
    refine muOK_bind_any P _ _ _ (muOK_unifMu P _) fun _ => muOK_bind_any P _ _ _ (muOK_unifMu P _) fun _ => ?_
    cases p.isUncorruptedHonestSender
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact muOK_bind_any P _ _ _ (muOK_embedPrimMu P _ _ fun _ _ => trivial) fun _ => muOK_pure P _ _ trivial
    · simp only [↓reduceIte]; exact muOK_pure P _ _ trivial

private theorem muOK_stepAuthM5MuAPrim {S : Setup} (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (q : AuthQuery S) (muSt : AuthM5MuAState S)
    (hInv : MuAInv P muSt) :
    MuOK P (stepAuthM5MuAPrim S q muSt) (fun r => MuAInv P r.2) := by
  rcases hInv with ⟨hV, hAdv, hPrin⟩
  have hSendHelper : ∀ (sid : SessionId S) (hSid : IsSendSessionId S sid)
      (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes),
      MuOK P (sendMuABody S sid u bundle m0 m1 muSt) (fun r => MuAInv P r.2) := by
    intro sid hSid u bundle m0 m1
    refine muOK_bind P _ _
      (fun p? => ∀ p, p? = some p → p.sid = sid ∧ muSt.mst.hyb.base.usedSendSessions.contains sid = false ∧
        (p.isIdealSend = true → ∀ pqMsg, goodFirstMsgAD (firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqMsg) = true))
      _ (muOK_embedPrimMu P _ _ fun p? hp? => by
        rw [simulateQ_prepareAuthM5SendPrim false false S P sid u bundle m0 m1 muSt.mst hV hAdv] at hp?
        exact prepareAuthM5SendPure_goodAd P hP sid u bundle m0 m1 muSt.mst hPrin p? hp?)
      fun p? hp? => ?_
    cases p? with
    | none => exact muOK_pure P _ _ ⟨hV, hAdv, hPrin⟩
    | some p =>
      obtain ⟨hPSid, hNotUsed, hGood⟩ := hp? p rfl
      by_cases hIdeal : p.isIdealSend = true
      · simp only [hIdeal, ↓reduceIte]
        refine muOK_bind_any P _ _ _ (muOK_unifMu P _) fun _ =>
          muOK_bind_any P _ _ _ (muOK_unifMu P _) fun _ =>
          muOK_bind_any P _ _ _ (muOK_primMuQ P _) fun sp? => ?_
        cases sp? with
        | none => exact muOK_pure P _ _ ⟨hV.withCaches _ _ _ _, hAdv, hPrin⟩
        | some sp =>
          rcases sp with ⟨_, _, pqRatchetMsg⟩; dsimp only
          refine muOK_bind_any P _ _ _ (muOK_encOnceMuQ P _ _ _ (hGood hIdeal pqRatchetMsg)) fun ct? => ?_
          cases ct? with
          | none => exact muOK_pure P _ _ ⟨hV.withCaches _ _ _ _, hAdv, hPrin⟩
          | some _ =>
            refine muOK_pure P _ _ ⟨?_, by dsimp only [finishAuthM5SendNoP]; split_ifs <;> exact hAdv,
              by dsimp only [finishAuthM5SendNoP]; split_ifs <;> exact hPrin⟩
            dsimp only; rw [finishAuthM5SendNoP_eq P, hPSid]
            exact hV.finishSend sid hSid hNotUsed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      · simp only [hIdeal, Bool.false_eq_true, ↓reduceIte]
        refine muOK_bind P _ _ (fun (r : AuthResponse × AuthM5State S) => MuAInv P { muSt with mst := r.2 }) _
          (muOK_embedPrimMu P _ _ fun r hr => ?_) (fun r hr => muOK_pure P _ _ hr)
        rw [simulateQ_finishNonIdealSendPrim] at hr
        cases hSp : P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
        | none =>
          rw [hSp] at hr; simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr
          exact ⟨hV.withCaches _ _ _ _, hAdv, hPrin⟩
        | some sp =>
          rcases sp with ⟨_, _, _⟩
          rw [hSp] at hr; simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr
          refine ⟨?_, by dsimp only [finishAuthM5SendNoP]; split_ifs <;> exact hAdv,
            by dsimp only [finishAuthM5SendNoP]; split_ifs <;> exact hPrin⟩
          dsimp only; rw [finishAuthM5SendNoP_eq P, hPSid]
          exact hV.finishSend sid hSid hNotUsed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hRecvFinish : ∀ (p : PreparedAuthM5Recv S)
      (hTagHst : p.tag.hstDec = p.hstDec) (hVP : ValidAuthM5 S P { hyb := p.hstDec })
      (hBase : p.tag.hstDec.base = muSt.mst.hyb.base) (hAd : goodFirstMsgAD p.ad = true),
      MuOK P
        (evalAuthM5MonARecvScheduleMuPrim muSt p >>= fun (schedRes, saltKeys', nextKey') =>
          embedPrimMu (p.tag.finishPrim false schedRes) >>= fun (resp, mst') =>
          pure (resp, { mst := mst', sendKeys := muSt.sendKeys, saltKeys := saltKeys', nextKey := nextKey' }))
        (fun r => MuAInv P r.2) := by
    intro p hTagHst hVP hBase hAd
    refine muOK_bind_any P _ _ _ (muOK_evalAuthM5MonARecvScheduleMuPrim P muSt p hAd) fun ⟨schedRes, _, _⟩ => ?_
    refine muOK_bind P _ _ (fun x => x = p.tag.finishPure false P schedRes) _
      (muOK_embedPrimMu P _ _ fun x hx => by
        rw [simulateQ_authM5RecvTag_finishPrim false P p.tag schedRes
          (hBase ▸ hV.principals_le) (hBase ▸ hV.sentOPKEvents_le) (hBase ▸ hV.sentNoOPKEvents_le)] at hx
        simp only [support_pure, Set.mem_singleton_iff] at hx; exact hx)
      fun x hx => ?_
    subst hx
    have hF := authM5RecvTag_finishPure_fields P p.tag schedRes
    refine muOK_pure P _ _
      ⟨authM5RecvTag_finishPure_preserves_valid false P p.tag schedRes (hTagHst ▸ hVP),
       by change ValidAdvKeysPow8 P (p.tag.finishPure false P schedRes).2.hyb.base.advKeys
          unfold ValidAdvKeysPow8; rw [hF.2.1, hBase]; exact hAdv,
       by change PrinInvM5 P (p.tag.finishPure false P schedRes).2
          unfold PrinInvM5; intro e he; rw [hF.1, hBase] at he; exact hPrin e he⟩
  have hOtherHelper : ∀ (q' : AuthQuery S),
      ¬ isAuthSendQuery (.inr q') ∧ ¬ isAuthRecvQuery (.inr q') →
      MuOK P (embedPrimMu (stepAuthM5OtherPrim false S q' muSt.mst) >>= fun (resp, mst') =>
        pure (resp, { muSt with mst := mst' })) (fun r => MuAInv P r.2) := by
    intro q' hOth
    refine muOK_bind P _ _ (fun x => MuAInv P { muSt with mst := x.2 }) _
      (muOK_embedPrimMu P _ _ fun x hx => ?_) (fun x hx => muOK_pure P _ _ hx)
    rw [← cacheAuthAdvKeysM5_eq_self P muSt.mst hAdv,
      simulateQ_stepAuthM5OtherPrim false P .g4_fn q' muSt.mst hOth, support_map, Set.mem_image] at hx
    rcases hx with ⟨y, hy, rfl⟩
    exact ⟨validAuthM5_cacheAuthAdvKeysM5 P _
        (authM5Step_other_preserves_valid .g4_fn false P q' muSt.mst hOth hV y hy),
      validAdvKeysPow8_cacheAuthAdvKeysM5 P _, (authM5Step_other_fields P q' muSt.mst hOth hPrin y hy).1⟩
  cases q with
  | sendOPK u i bundle m0 m1 =>
    unfold stepAuthM5MuAPrim; dsimp only; split_ifs
    · exact muOK_pure P _ _ ⟨hV, hAdv, hPrin⟩
    · exact hSendHelper (.sendOPK u i) trivial u bundle m0 m1
  | sendNoOPK u i bundle m0 m1 =>
    unfold stepAuthM5MuAPrim; dsimp only; split_ifs
    · exact muOK_pure P _ _ ⟨hV, hAdv, hPrin⟩
    · exact hSendHelper (.sendNoOPK u i) trivial u bundle m0 m1
  | recvOPK k j o msg =>
    unfold stepAuthM5MuAPrim; dsimp only
    refine muOK_bind P _ _ (fun p? => p? = prepareAuthM5RecvOPKPure false P k j o msg muSt.mst) _
      (muOK_embedPrimMu P _ _ fun x hx => by
        rw [simulateQ_prepareAuthM5RecvOPKPrim false S P k j o msg muSt.mst hV hAdv] at hx
        simp only [support_pure, Set.mem_singleton_iff] at hx; exact hx)
      fun p? hp? => ?_
    cases p? with
    | none => exact muOK_pure P _ _ ⟨hV, hAdv, hPrin⟩
    | some p =>
      have hPrep := hp?.symm
      have ⟨hTagHst, hVP⟩ := prepareAuthM5RecvOPKPure_valid false P k j o msg muSt.mst hV hPrep
      have hBase : p.tag.hstDec.base = muSt.mst.hyb.base := by
        unfold prepareAuthM5RecvOPKPure at hPrep; dsimp only at hPrep
        repeat (split at hPrep <;> try cases hPrep)
        all_goals rfl
      exact hRecvFinish p hTagHst hVP hBase
        (prepareAuthM5RecvOPKPure_goodAd P hP.toWellFormedPrimitivesδ k j o msg muSt.mst hPrin hPrep)
  | recvNoOPK k j l msg =>
    unfold stepAuthM5MuAPrim; dsimp only
    refine muOK_bind P _ _ (fun p? => p? = prepareAuthM5RecvNoOPKPure false P k j l msg muSt.mst) _
      (muOK_embedPrimMu P _ _ fun x hx => by
        rw [simulateQ_prepareAuthM5RecvNoOPKPrim false S P k j l msg muSt.mst hV hAdv] at hx
        simp only [support_pure, Set.mem_singleton_iff] at hx; exact hx)
      fun p? hp? => ?_
    cases p? with
    | none => exact muOK_pure P _ _ ⟨hV, hAdv, hPrin⟩
    | some p =>
      have hPrep := hp?.symm
      have ⟨hTagHst, hVP⟩ := prepareAuthM5RecvNoOPKPure_valid false P k j l msg muSt.mst hV hPrep
      have hBase : p.tag.hstDec.base = muSt.mst.hyb.base := by
        unfold prepareAuthM5RecvNoOPKPure at hPrep; dsimp only at hPrep
        repeat (split at hPrep <;> try cases hPrep)
        all_goals rfl
      exact hRecvFinish p hTagHst hVP hBase
        (prepareAuthM5RecvNoOPKPure_goodAd P hP.toWellFormedPrimitivesδ k j l msg muSt.mst hPrin hPrep)
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
  | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
    exact hOtherHelper _ ⟨by simp [isAuthSendQuery], by simp [isAuthRecvQuery]⟩

private theorem muOK_runWithMuStep_m5 {S : Setup} (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) {α : Type}
    (oa : OracleComp (unifSpec + authSpec S) α) :
    ∀ muSt : AuthM5MuAState S, MuAInv P muSt →
      MuOK P (runWithMuStep (stepAuthM5MuAPrim S) oa muSt) (fun _ => True) := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro _ _; exact muOK_pure P _ _ trivial
  | query_bind t k ih =>
    intro muSt hInv
    rcases t with n | gq
    · rw [runWithMuStep_query_inl]
      refine muOK_bind_any P _ _ _ ⟨?_, fun _ _ => trivial⟩ (fun u => ih u muSt hInv)
      simp [primDetImpl, badAdQuery]
    · rw [runWithMuStep_query_inr]
      exact muOK_bind P _ _ _ _ (muOK_stepAuthM5MuAPrim P hP gq muSt hInv)
        (fun p hp => ih p.1 p.2 hp)

theorem aeadMuIntReductionAuthM5_A_disciplined (S : Setup) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    MacInputDisciplined' P goodFirstMsgAD (aeadMuIntReductionAuthM5_A S b A) := by
  unfold MacInputDisciplined' aeadMuIntReductionAuthM5_A; dsimp only
  have hInv0 : ∀ secb : Bool, MuAInv P (AuthM5MuAState.empty S secb) := fun secb =>
    ⟨validAuthM5_empty S P secb, fun _ h => (by cases h), fun _ h => (by cases h)⟩
  exact (muOK_bind_any P _ _ (fun _ => True) (muOK_unifMu P _) (fun secb =>
    muOK_bind_any P _ _ (fun _ => True)
      (muOK_runWithMuStep_m5 P hP A.1.run (AuthM5MuAState.empty S secb) (hInv0 secb))
      (fun _ => muOK_pure P _ _ trivial))).1

/-! ## Section 4: Exact equivalence `prob_monA_eq_aeadMuIntCtxt` -/

/-- Erases `deriveMessageKeys` on an `IdealAuthSession`. -/
@[expose] def eraseIdealSessionMk {S : Setup} (s : IdealAuthSession S) : IdealAuthSession S :=
  { s with deriveMessageKeys := dummyMsgKeysA }

/-- Strips `deriveMessageKeys` on `idealSessions`, clears `mkSaltCache`, and caches `advKeys`. -/
@[expose] def stripMonAMst {S : Setup} (P : Primitives) (mst : AuthM5State S) : AuthM5State S :=
  let mstC := cacheAuthAdvKeysM5 P mst
  { mstC with
    hyb := { mstC.hyb with idealSessions := mstC.hyb.idealSessions.map eraseIdealSessionMk },
    mkSaltCache := [] }

theorem stripMonAMst_valid {S : Setup} (P : Primitives) (mst : AuthM5State S)
    (hV : ValidAuthM5 S P mst) : ValidAuthM5 S P (stripMonAMst P mst) := by
  have hC := validAuthM5_cacheAuthAdvKeysM5 P mst hV
  exact ⟨hC.validEc, hC.sess_le, by simpa [stripMonAMst] using hC.ideal_le,
    hC.sentOPK_le, hC.sentNoOPK_le, hC.validKem⟩

theorem stripMonAMst_adv {S : Setup} (P : Primitives) (mst : AuthM5State S) :
    ValidAdvKeysPow8 P (stripMonAMst P mst).hyb.base.advKeys :=
  validAdvKeysPow8_cacheAuthAdvKeysM5 P mst

theorem stripMonAMst_cache {S : Setup} (P : Primitives) (mst : AuthM5State S) :
    cacheAuthAdvKeysM5 P (stripMonAMst P mst) = stripMonAMst P mst :=
  cacheAuthAdvKeysM5_eq_self P _ (stripMonAMst_adv P mst)

theorem prepareAuthM5SendPure_strip {S : Setup} (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (mst : AuthM5State S) :
    prepareAuthM5SendPure false false P sid u bundle m0 m1 (stripMonAMst P mst) =
      prepareAuthM5SendPure false false P sid u bundle m0 m1 mst := by
  unfold prepareAuthM5SendPure stripMonAMst cacheAuthAdvKeysM5; dsimp only
  rw [koskBundleOk_cacheM5]

theorem list_find?_map_eraseIdeal {S : Setup} (P : Primitives)
    (ikB spkB : Bytes) (opkB? : Option Bytes) (pqspkB : Bytes) (hdr : HandshakeHdr)
    (l : List (IdealAuthSession S)) :
    (l.map eraseIdealSessionMk).find? (matchIdealAuthHandshake P ikB spkB opkB? pqspkB hdr) =
      (l.find? (matchIdealAuthHandshake P ikB spkB opkB? pqspkB hdr)).map eraseIdealSessionMk := by
  induction l with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.map_cons, List.find?_cons]
    have hEq : matchIdealAuthHandshake P ikB spkB opkB? pqspkB hdr (eraseIdealSessionMk s) =
        matchIdealAuthHandshake P ikB spkB opkB? pqspkB hdr s := rfl
    rw [hEq]
    cases matchIdealAuthHandshake P ikB spkB opkB? pqspkB hdr s <;> simp [ih]

@[expose] def stripMonAHyb {S : Setup} (P : Primitives) (hst : AuthHybridState S) : AuthHybridState S :=
  { hst with
    base := { hst.base with advKeys := hst.base.advKeys.map (fun (_, pk) => (P.pow8 pk, pk)) },
    idealSessions := hst.idealSessions.map eraseIdealSessionMk }

@[expose] def stripMonAPrep {S : Setup} (P : Primitives) (p : PreparedAuthM5Recv S) : PreparedAuthM5Recv S :=
  { p with
    matchedSess? := p.matchedSess?.map eraseIdealSessionMk,
    hstDec := stripMonAHyb P p.hstDec,
    tag := p.tag.mapHst (stripMonAHyb P) }

theorem prepareAuthM5RecvOPKPure_strip {S : Setup} (P : Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (msg : PreKeyMsg) (mst : AuthM5State S) :
    prepareAuthM5RecvOPKPure false P k j o msg (stripMonAMst P mst) =
      (prepareAuthM5RecvOPKPure false P k j o msg mst).map (stripMonAPrep P) := by
  unfold prepareAuthM5RecvOPKPure stripMonAMst cacheAuthAdvKeysM5; dsimp only
  rw [koskSenderOk_cacheM5]; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  split; · rfl
  split; · rfl
  split; · rfl
  cases mst.hyb.base.principals.find? (fun (idx, _) => idx == k.val) with
  | none => rfl
  | some kp =>
    rcases kp with ⟨_, kE⟩
    cases mst.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
    | none => rfl
    | some bp =>
      rcases bp with ⟨_, bE⟩
      cases mst.hyb.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with
      | none => rfl
      | some op =>
        rcases op with ⟨_, oE⟩; dsimp only
        split; · rfl
        split; · rfl
        cases P.kemDecaps bE.pqspkSk msg.hdr.kemCt with
        | none => rfl
        | some ss =>
          dsimp only [Option.map_some, stripMonAPrep, stripMonAHyb, AuthM5RecvTag.mapHst]
          rw [list_find?_map_eraseIdeal]; cases mst.hyb.idealSessions.find? _ <;> rfl

theorem prepareAuthM5RecvNoOPKPure_strip {S : Setup} (P : Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk) (msg : PreKeyMsg) (mst : AuthM5State S) :
    prepareAuthM5RecvNoOPKPure false P k j l msg (stripMonAMst P mst) =
      (prepareAuthM5RecvNoOPKPure false P k j l msg mst).map (stripMonAPrep P) := by
  unfold prepareAuthM5RecvNoOPKPure stripMonAMst cacheAuthAdvKeysM5; dsimp only
  rw [koskSenderOk_cacheM5]; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  split; · rfl
  split; · rfl
  split; · rfl
  cases mst.hyb.base.principals.find? (fun (idx, _) => idx == k.val) with
  | none => rfl
  | some kp =>
    rcases kp with ⟨_, kE⟩
    cases mst.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
    | none => rfl
    | some bp =>
      rcases bp with ⟨_, bE⟩; dsimp only
      split; · rfl
      cases P.kemDecaps bE.pqspkSk msg.hdr.kemCt with
      | none => rfl
      | some ss =>
        dsimp only [Option.map_some, stripMonAPrep, stripMonAHyb, AuthM5RecvTag.mapHst]
        rw [list_find?_map_eraseIdeal]; cases mst.hyb.idealSessions.find? _ <;> rfl

theorem authM5RecvTag_finishPure_strip {S : Setup} (P : Primitives)
    (tag : AuthM5RecvTag S) (opt : Option (DRKey × Bytes × Bytes × Bytes))
    (rc : List (Bytes × DRKey)) (rrc : List ((Bytes × Bytes) × Bytes × Bytes))
    (irc : List ((SessionId S × Bytes) × Bytes × Bytes))
    (mkc : List ((SessionId S × List.Vector UInt8 32) × MessageKeys)) :
    (tag.mapHst (stripMonAHyb P)).finishPure false P (opt, rc, rrc, irc, []) =
      Prod.map id (stripMonAMst P) (tag.finishPure false P (opt, rc, rrc, irc, mkc)) := by
  cases tag with
  | opk k j o kEntry bEntry oEntry usedTriples' msg hstDec
  | noOpk k j l kEntry bEntry usedTriples' msg hstDec =>
    unfold AuthM5RecvTag.mapHst AuthM5RecvTag.finishPure finishAuthM5RecvOPK finishAuthM5RecvNoOPK
      stripMonAMst cacheAuthAdvKeysM5 stripMonAHyb
    cases opt with
    | none => simp
    | some _ =>
      cases hF : findHonestPrincipal P hstDec.base.principals msg.hdr.ikAPk with
      | none => simp [hF]
      | some sp => cases hC : sp.2.corrupted <;> simp [hF, hC]

/-- Coupling relation between `AuthM5MonAState S` and `(AuthM5MuAState S, AeadMuIntState)`. -/
private structure MonAMuRel {S : Setup} (P : Primitives)
    (mSt : AuthM5MonAState S) (muSt : AuthM5MuAState S) (chalSt : AeadMuIntState) : Prop where
  mst_eq      : muSt.mst = stripMonAMst P mSt.mst
  forged_eq   : mSt.forgedA = chalSt.2.2
  valid       : ValidAuthM5 S P mSt.mst
  prin        : PrinInvM5 P mSt.mst
  send_lt     : ∀ e ∈ muSt.sendKeys, e.2 < muSt.nextKey ∧ mSt.mst.hyb.base.usedSendSessions.contains e.1 = true
  salt_lt     : ∀ e ∈ muSt.saltKeys, e.2 < muSt.nextKey
  fresh_ge    : ∀ idx, muSt.nextKey ≤ idx → chalSt.1.lookup idx = none ∧ chalSt.2.1.lookup idx = none
  ideal_map   : ∀ s ∈ mSt.mst.hyb.idealSessions,
    ∃ idx, muSt.sendKeys.lookup s.sid = some idx ∧
      chalSt.1.lookup idx = some s.deriveMessageKeys ∧
      chalSt.2.1.lookup idx = some (s.ad, s.aeadCt)
  salt_map    : ∀ k,
    match muSt.saltKeys.lookup k with
    | some idx =>
      chalSt.2.1.lookup idx = none ∧
      ∃ mk, mSt.mst.mkSaltCache.find? (fun e => e.1 == k) = some (k, mk) ∧
        chalSt.1.lookup idx = some mk
    | none =>
      mSt.mst.mkSaltCache.find? (fun e => e.1 == k) = none

private theorem simulateQ_runWithMuStep_ha {S : Setup} (P : Primitives) {α : Type}
    (step : (q : AuthQuery S) → AuthM5MuAState S → OracleComp AeadMuIntSimSpec ((authSpec S).Range q × AuthM5MuAState S))
    (oa : OracleComp (unifSpec + authSpec S) α) (muSt : AuthM5MuAState S) (chalSt : AeadMuIntState) :
    (simulateQ (haMuFull P) (runWithMuStep step oa muSt)).run chalSt =
      (fun p => ((p.1, p.2.1), p.2.2)) <$>
        (simulateQ
          ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5MuAState S × AeadMuIntState) ProbComp) +
            (fun q => StateT.mk fun s =>
              (simulateQ (haMuFull P) (step q s.1)).run s.2 >>= fun z =>
                pure (z.1.1, (z.1.2, z.2)))) oa).run (muSt, chalSt) := by
  induction oa using OracleComp.inductionOn generalizing muSt chalSt with
  | pure a =>
    simp only [runWithMuStep_pure, simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind t k ih =>
    rcases t with n | gq
    · rw [runWithMuStep_query_inl]
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, StateT.run_bind, haMuFull, QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply,
        primBaseImpl, QueryImpl.ofLift_apply, StateT.run_monadLift, monadLift_self, map_bind,
        bind_assoc, pure_bind]
      refine bind_congr fun u => ih u muSt chalSt
    · rw [runWithMuStep_query_inr]
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, StateT.run_bind, QueryImpl.add_apply_inr, map_bind]
      change ((simulateQ (haMuFull P) (step gq muSt)).run chalSt >>= fun p =>
          (simulateQ (haMuFull P) (runWithMuStep step (k p.1.1) p.1.2)).run p.2) =
        (((simulateQ (haMuFull P) (step gq muSt)).run chalSt >>= fun z =>
          pure (z.1.1, (z.1.2, z.2))) >>= fun a =>
          (fun p => ((p.1, p.2.1), p.2.2)) <$>
            (simulateQ
              ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5MuAState S × AeadMuIntState) ProbComp) +
                (fun q => StateT.mk fun s =>
                  (simulateQ (haMuFull P) (step q s.1)).run s.2 >>= fun z =>
                    pure (z.1.1, (z.1.2, z.2)))) (k a.1)).run a.2)
      rw [bind_assoc]
      refine bind_congr fun z => ?_
      simp only [pure_bind]
      exact ih z.1.1 z.1.2 z.2

private theorem haMuFull_embedPrimMu_run (P : Primitives) {α : Type}
    (oa : OracleComp PrimBaseSpec α) (chalSt : AeadMuIntState) :
    (simulateQ (haMuFull P) (embedPrimMu oa)).run chalSt =
      (fun a => (a, chalSt)) <$> simulateQ (primBaseImpl P) oa := by
  unfold embedPrimMu haMuFull
  exact simulateQ_embedPrim_run P (haMuImpl P) oa chalSt

private theorem haMuFull_unifMu_run (P : Primitives) {α : Type}
    (oa : ProbComp α) (chalSt : AeadMuIntState) :
    (simulateQ (haMuFull P) (unifMu oa)).run chalSt =
      (fun a => (a, chalSt)) <$> oa := by
  unfold unifMu
  rw [haMuFull_embedPrimMu_run, simulateQ_embedUnif]

private theorem haMuFull_primMuQ_run (P : Primitives) (op : PrimQuery) (chalSt : AeadMuIntState) :
    (simulateQ (haMuFull P) (primMuQ op)).run chalSt =
      pure (primAns P op, chalSt) := by
  unfold primMuQ
  rw [haMuFull_embedPrimMu_run, simulateQ_primQ, primImpl_eq_pure, map_pure]

private theorem haMuFull_primMuQ_spqrInitSend_run (P : Primitives) (k c : Bytes)
    (chalSt : AeadMuIntState) :
    (simulateQ (haMuFull P) (primMuQ (.spqrInitSend k c))).run chalSt =
      pure (P.spqrInitSend k c, chalSt) :=
  haMuFull_primMuQ_run P (.spqrInitSend k c) chalSt

private theorem haMuFull_primMuQ_spqrInitRecv_run (P : Primitives) (k m : Bytes)
    (chalSt : AeadMuIntState) :
    (simulateQ (haMuFull P) (primMuQ (.spqrInitRecv k m))).run chalSt =
      pure (P.spqrInitRecv k m, chalSt) :=
  haMuFull_primMuQ_run P (.spqrInitRecv k m) chalSt

private theorem haMuFull_tryForgeMuQ_some_run (P : Primitives) (idx : ℕ) (ad ct : Bytes)
    (chalSt : AeadMuIntState) (mk : MessageKeys)
    (hAd : goodFirstMsgAD ad = true)
    (hNotChal : (chalSt.2.1.lookup idx == some (ad, ct)) = false)
    (hKey : chalSt.1.lookup idx = some mk) :
    (simulateQ (haMuFull P) (tryForgeMuQ idx ad ct)).run chalSt =
      let fA := (P.aeadDec mk ad ct).isSome
      pure (fA, (chalSt.1, chalSt.2.1, chalSt.2.2 || fA)) := by
  rcases chalSt with ⟨keys, chal, w⟩
  dsimp only at hKey hNotChal
  unfold tryForgeMuQ haMuFull haMuImpl aeadMuIntKey
  simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
    QueryImpl.add_apply_inr, hAd, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    StateT.run_bind, StateT.run_get, StateT.run_pure, hNotChal, hKey, pure_bind]
  cases P.aeadDec mk ad ct <;> simp

private theorem authM5SendStep_g4_eq_prepare {S : Setup} (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (mst : AuthM5State S) :
    authM5SendStep .g4_fn S P sid u bundle m0 m1 mst =
      (prepareAuthM5SendPure false false P sid u bundle m0 m1 mst >>= fun p? =>
        match p? with
        | none => pure (.noneResp, mst)
        | some p =>
          let mstPersisted : AuthM5State S :=
            { mst with
              hyb := { mst.hyb with
                base := { mst.hyb.base with roCache := p.roCache', rootRoCache := p.rootRoCache' } } }
          (if p.isIdealSend then do
              let ms ← sampleBytes32
              let cn ← sampleBytes32
              pure (ms, cn)
            else
              pure (P.chainKdfSeed p.ck1_0, P.chainKdfNext p.ck1_0)) >>= fun (mkSeed, ck1_1) =>
          match P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
          | none => pure (.noneResp, mstPersisted)
          | some (_pqrStA, spqrSalt?, pqRatchetMsg) =>
            let ad := firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg
            (if p.isIdealSend then sampleMessageKeys80
              else pure (P.deriveMsgKeys mkSeed spqrSalt?)) >>= fun mk =>
            let aeadCt := P.aeadEnc mk ad p.msgPlain
            pure (finishAuthM5SendNoP p.sid p.uEntry p.peerPrincipal?
              p.isFreshPeer p.isIdealSend p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt
              p.ephASk p.ephAPk p.spkHon p.opkHon p.pqspkHon p.drKey p.rk1 p.ck1_0
              mkSeed ck1_1 spqrSalt? pqRatchetMsg mk ad aeadCt p.msgPlain
              p.roCache' p.rootRoCache' mst)) := by
  unfold authM5SendStep prepareAuthM5SendPure
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  cases (m0.length != m1.length)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases (mst.hyb.base.usedSendSessions.contains sid)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
      | none => simp only [pure_bind]
      | some up =>
        rcases up with ⟨_, uEntry⟩; dsimp only
        cases hFP : findHonestPrincipal P mst.hyb.base.principals bundle.ikB with
        | none =>
          dsimp only; cases (m0 != m1)
          · simp only [Bool.not_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            cases koskBundleOk P mst.hyb.base.principals mst.hyb.base.spkBundles mst.hyb.base.opkEntries mst.hyb.base.advKeys bundle
            · simp only [Bool.not_false, ↓reduceIte, pure_bind]
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind_assoc]
              refine bind_congr fun ekASk => bind_congr fun kemCoins => bind_congr fun ephASk => bind_congr fun spqrCoins => ?_
              cases (P.sigVerify (resolveSigPk P mst.hyb.base.principals bundle.ikB) (encodeEC bundle.spkB) bundle.spkSig &&
                  P.sigVerify (resolveSigPk P mst.hyb.base.principals bundle.ikB) (encodeKEM bundle.pqspkB) bundle.pqspkSig)
              · simp only [Bool.not_false, ↓reduceIte, pure_bind]
              · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                cases P.kemEncaps bundle.pqspkB kemCoins with
                | none => simp only [pure_bind]
                | some km =>
                  rcases km with ⟨ss, kemCt⟩
                  simp only [Option.isSome_none, Bool.false_and, Bool.false_or, Bool.false_eq_true,
                    ↓reduceIte, sampleSendDrKeyPure, sampleSendRkPure, bind_assoc, pure_bind]
                  refine bind_congr fun _ => bind_congr fun _ => ?_
                  cases P.spqrInitSend _ spqrCoins with
                  | none => rfl
                  | some sp => rcases sp with ⟨_, _, _⟩; rfl
          · simp only [Bool.not_false, Bool.true_and, ↓reduceIte, pure_bind]
        | some pp =>
          rcases pp with ⟨_, pEntry⟩; dsimp only
          rcases Bool.eq_false_or_eq_true pEntry.corrupted with hC | hC
          · simp only [hC, Bool.not_false, Bool.not_true, Bool.true_and]
            cases (m0 != m1)
            · simp only [Bool.false_eq_true, ↓reduceIte]
              cases koskBundleOk P mst.hyb.base.principals mst.hyb.base.spkBundles mst.hyb.base.opkEntries mst.hyb.base.advKeys bundle
              · simp only [Bool.not_false, ↓reduceIte, pure_bind]
              · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind_assoc]
                refine bind_congr fun ekASk => bind_congr fun kemCoins => bind_congr fun ephASk => bind_congr fun spqrCoins => ?_
                cases (P.sigVerify (resolveSigPk P mst.hyb.base.principals bundle.ikB) (encodeEC bundle.spkB) bundle.spkSig &&
                    P.sigVerify (resolveSigPk P mst.hyb.base.principals bundle.ikB) (encodeKEM bundle.pqspkB) bundle.pqspkSig)
                · simp only [Bool.not_false, ↓reduceIte, pure_bind]
                · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  cases P.kemEncaps bundle.pqspkB kemCoins with
                  | none => simp only [pure_bind]
                  | some km =>
                    rcases km with ⟨ss, kemCt⟩
                    simp only [Option.isSome_some, Bool.true_and, Bool.false_or]
                    cases (checkBundleSpkHonIdeal P mst.hyb.base.principals mst.hyb.base.spkBundles bundle &&
                        (checkBundleProvenanceExact P mst.hyb.base.principals mst.hyb.base.spkBundles mst.hyb.base.opkEntries bundle).2.2)
                    · simp only [Bool.false_eq_true, ↓reduceIte, sampleSendDrKeyPure, sampleSendRkPure, bind_assoc,
                          pure_bind]
                      refine bind_congr fun _ => bind_congr fun _ => ?_
                      cases P.spqrInitSend _ spqrCoins with
                      | none => rfl
                      | some sp => rcases sp with ⟨_, _, _⟩; rfl
                    · simp only [↓reduceIte, sampleSendDrKeyPure, sampleSendRkPure, bind_assoc, pure_bind]
                      refine bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => ?_
                      cases P.spqrInitSend _ spqrCoins with
                      | none => rfl
                      | some sp => rcases sp with ⟨_, _, _⟩; refine bind_congr fun _ => rfl
            · simp only [↓reduceIte, pure_bind]
          · simp only [hC, Bool.not_false, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            cases koskBundleOk P mst.hyb.base.principals mst.hyb.base.spkBundles mst.hyb.base.opkEntries mst.hyb.base.advKeys bundle
            · simp only [Bool.not_false, ↓reduceIte, pure_bind]
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind_assoc]
              refine bind_congr fun ekASk => bind_congr fun kemCoins => bind_congr fun ephASk => bind_congr fun spqrCoins => ?_
              cases (P.sigVerify (resolveSigPk P mst.hyb.base.principals bundle.ikB) (encodeEC bundle.spkB) bundle.spkSig &&
                  P.sigVerify (resolveSigPk P mst.hyb.base.principals bundle.ikB) (encodeKEM bundle.pqspkB) bundle.pqspkSig)
              · simp only [Bool.not_false, ↓reduceIte, pure_bind]
              · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                cases P.kemEncaps bundle.pqspkB kemCoins with
                | none => simp only [pure_bind]
                | some km =>
                  rcases km with ⟨ss, kemCt⟩
                  simp only [Option.isSome_some, Bool.true_and, Bool.true_or, ↓reduceIte,
                    sampleSendDrKeyPure, sampleSendRkPure, bind_assoc, pure_bind]
                  refine bind_congr fun _ => bind_congr fun _ => ?_
                  cases P.spqrInitSend _ spqrCoins with
                  | none => rfl
                  | some sp => rcases sp with ⟨_, _, _⟩; rfl
    · simp only [↓reduceIte, pure_bind]
  · simp only [↓reduceIte, pure_bind]

private theorem authM5MonAStep_recvOPK_eq_prepare {S : Setup} (P : Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (msg : PreKeyMsg)
    (mSt : AuthM5MonAState S) :
    authM5MonAStep S P (.recvOPK k j o msg) mSt =
      match prepareAuthM5RecvOPKPure false P k j o msg mSt.mst with
      | none => pure (.noneResp, mSt)
      | some p =>
        evalAuthM5MonARecvSchedule P { mSt.mst with hyb := p.hstDec }
          p.kEntry p.bEntry p.opkPk? p.secrets p.msg >>= fun (schedRes, fA) =>
        let (resp, mst') := p.tag.finishPure false P schedRes
        pure (resp, { mst := mst', forgedA := mSt.forgedA || fA }) := by
  unfold authM5MonAStep prepareAuthM5RecvOPKPure; dsimp only
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  cases !(msg.hdr.spkId == UInt32.ofNat j.val && msg.hdr.pqspkId == UInt32.ofNat j.val &&
      msg.hdr.opkId? == some (UInt32.ofNat o.val) && msg.hdr.ikAPk.length == 32 &&
      msg.hdr.ekAPk.length == 32 && msg.ephAPk.length == 32)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases mSt.mst.hyb.base.usedRecvOPK.contains (k.val, j.val, o.val)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases koskSenderOk P mSt.mst.hyb.base.principals mSt.mst.hyb.base.advKeys msg.hdr.ikAPk
      · rfl
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases mSt.mst.hyb.base.principals.find? (fun (idx, _) => idx == k.val) with | none => rfl | some _ =>
        cases mSt.mst.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with | none => rfl | some bp =>
        rcases bp with ⟨_, bE⟩
        cases mSt.mst.hyb.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with | none => rfl | some op =>
        rcases op with ⟨_, oE⟩; dsimp only; cases oE.consumed
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases (!(checkAndMarkKyberBaseKeySeen mSt.mst.hyb.base.seenKyberBaseKeys k.val msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk).1 ||
              !P.isCanonical msg.hdr.ekAPk || !P.isCanonical msg.ephAPk)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases P.kemDecaps bE.pqspkSk msg.hdr.kemCt with | none => rfl | some _ => rfl
          · rfl
        · rfl
    · rfl
  · rfl

private theorem authM5MonAStep_recvNoOPK_eq_prepare {S : Setup} (P : Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk) (msg : PreKeyMsg)
    (mSt : AuthM5MonAState S) :
    authM5MonAStep S P (.recvNoOPK k j l msg) mSt =
      match prepareAuthM5RecvNoOPKPure false P k j l msg mSt.mst with
      | none => pure (.noneResp, mSt)
      | some p =>
        evalAuthM5MonARecvSchedule P { mSt.mst with hyb := p.hstDec }
          p.kEntry p.bEntry p.opkPk? p.secrets p.msg >>= fun (schedRes, fA) =>
        let (resp, mst') := p.tag.finishPure false P schedRes
        pure (resp, { mst := mst', forgedA := mSt.forgedA || fA }) := by
  unfold authM5MonAStep prepareAuthM5RecvNoOPKPure; dsimp only
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  cases !(msg.hdr.spkId == UInt32.ofNat j.val && msg.hdr.pqspkId == UInt32.ofNat j.val &&
      msg.hdr.opkId? == none && msg.hdr.ikAPk.length == 32 &&
      msg.hdr.ekAPk.length == 32 && msg.ephAPk.length == 32)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases mSt.mst.hyb.base.usedRecvNoOPK.contains (k.val, j.val, l.val)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases koskSenderOk P mSt.mst.hyb.base.principals mSt.mst.hyb.base.advKeys msg.hdr.ikAPk
      · rfl
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases mSt.mst.hyb.base.principals.find? (fun (idx, _) => idx == k.val) with | none => rfl | some _ =>
        cases mSt.mst.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with | none => rfl | some bp =>
        rcases bp with ⟨_, bE⟩; dsimp only
        cases (!(checkAndMarkKyberBaseKeySeen mSt.mst.hyb.base.seenKyberBaseKeys k.val msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk).1 ||
            !P.isCanonical msg.hdr.ekAPk || !P.isCanonical msg.ephAPk)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases P.kemDecaps bE.pqspkSk msg.hdr.kemCt with | none => rfl | some _ => rfl
        · rfl
    · rfl
  · rfl

theorem lookup_cons_ne_m5 {α β : Type} [BEq α] [LawfulBEq α] {k k' : α} (hNe : k ≠ k')
    (v : β) (l : List (α × β)) : ((k', v) :: l).lookup k = l.lookup k := by
  simp only [List.lookup_cons, beq_false_of_ne hNe]

theorem mem_of_lookup_eq_some_m5 {α β : Type} [BEq α] [LawfulBEq α] {k : α} {v : β}
    {l : List (α × β)} (h : l.lookup k = some v) : (k, v) ∈ l := by
  induction l with
  | nil => cases h
  | cons e es ih =>
    rcases e with ⟨k', v'⟩
    simp only [List.lookup_cons] at h
    cases hEq : (k == k')
    · rw [hEq] at h; exact List.mem_cons_of_mem _ (ih h)
    · rw [hEq] at h; cases h; rw [beq_iff_eq.mp hEq]; exact List.mem_cons_self

structure PrepRecvFields {S : Setup} (P : Primitives) (mst : AuthM5State S)
    (p : PreparedAuthM5Recv S) : Prop where
  hstBase  : p.hstDec.base = mst.hyb.base
  hstIdeal : p.hstDec.idealSessions = mst.hyb.idealSessions
  tagBase  : p.tag.hstDec.base = mst.hyb.base
  tagPrin  : ∀ schedRes, (p.tag.finishPure false P schedRes).2.hyb.base.principals = mst.hyb.base.principals
  tagUsed  : ∀ schedRes, (p.tag.finishPure false P schedRes).2.hyb.base.usedSendSessions = mst.hyb.base.usedSendSessions
  tagIdeal : ∀ schedRes, (p.tag.finishPure false P schedRes).2.hyb.idealSessions = mst.hyb.idealSessions
  tagMkc   : ∀ schedRes, (p.tag.finishPure false P schedRes).2.mkSaltCache = schedRes.2.2.2.2
  matched  : p.matchedSess? = mst.hyb.idealSessions.find?
    (matchIdealAuthHandshake P p.kEntry.ikAPk p.bEntry.spkPk p.opkPk? p.bEntry.pqspkPk p.msg.hdr)
  dhEq     : p.dhRatchet = P.x25519 p.bEntry.spkSk p.msg.ephAPk
  adEq     : p.ad = firstMsgAD p.msg.hdr.ikAPk p.kEntry.ikAPk p.msg.ephAPk p.msg.pqRatchetMsg
  uncEq    : p.isUncorruptedHonestSender = match findHonestPrincipal P mst.hyb.base.principals p.msg.hdr.ikAPk with
    | some (_, sE) => !sE.corrupted | none => false
  sameEph  : ∀ s, p.matchedSess? = some s → p.sameEph = (P.pow8 p.msg.ephAPk == P.pow8 s.ephAPk)

theorem prepareAuthM5RecvOPKPure_fieldsA {S : Setup} (P : Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (msg : PreKeyMsg)
    (mst : AuthM5State S) {p : PreparedAuthM5Recv S}
    (hPrep : prepareAuthM5RecvOPKPure false P k j o msg mst = some p) :
    PrepRecvFields P mst p := by
  unfold prepareAuthM5RecvOPKPure at hPrep; dsimp only at hPrep
  repeat (split at hPrep <;> try cases hPrep)
  all_goals
    exact ⟨rfl, rfl, rfl,
      fun r => (authM5RecvTag_finishPure_fields P _ r).1,
      fun r => (authM5RecvTag_finishPure_fields P _ r).2.2.1,
      fun r => (authM5RecvTag_finishPure_fields P _ r).2.2.2.1,
      fun r => (authM5RecvTag_finishPure_fields P _ r).2.2.2.2,
      rfl, rfl, rfl, rfl, fun s hM => by dsimp only at hM ⊢; rw [hM]⟩

theorem prepareAuthM5RecvNoOPKPure_fieldsA {S : Setup} (P : Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk) (msg : PreKeyMsg)
    (mst : AuthM5State S) {p : PreparedAuthM5Recv S}
    (hPrep : prepareAuthM5RecvNoOPKPure false P k j l msg mst = some p) :
    PrepRecvFields P mst p := by
  unfold prepareAuthM5RecvNoOPKPure at hPrep; dsimp only at hPrep
  repeat (split at hPrep <;> try cases hPrep)
  all_goals
    exact ⟨rfl, rfl, rfl,
      fun r => (authM5RecvTag_finishPure_fields P _ r).1,
      fun r => (authM5RecvTag_finishPure_fields P _ r).2.2.1,
      fun r => (authM5RecvTag_finishPure_fields P _ r).2.2.2.1,
      fun r => (authM5RecvTag_finishPure_fields P _ r).2.2.2.2,
      rfl, rfl, rfl, rfl, fun s hM => by dsimp only at hM ⊢; rw [hM]⟩

set_option maxHeartbeats 400000 in
/-- Exact distribution equivalence between `runAuthM5MonA` and `aeadMuIntCtxtExp P (aeadMuIntReductionAuthM5_A S b A)`. -/
theorem evalDist_monA_eq_aeadMuIntCtxtExp (S : Setup) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    𝒟[runAuthM5MonA S P A.1] = 𝒟[aeadMuIntCtxtExp P (aeadMuIntReductionAuthM5_A S b A)] := by
  rw [ha_exp_eq]
  unfold runAuthM5MonA aeadMuIntReductionAuthM5_A; dsimp only
  rw [simulateQ_bind, StateT.run_bind, haMuFull_unifMu_run, bind_map_left, bind_assoc]
  refine OracleComp.evalDist_bind_congr_of_support ($ᵗ Bool) _ _ fun secb _ => ?_
  rw [simulateQ_bind, StateT.run_bind, simulateQ_runWithMuStep_ha, bind_map_left, bind_assoc]
  simp only [simulateQ_pure, StateT.run_pure, pure_bind]
  have hRelStep : ∀ (q : AuthQuery S) (mSt : AuthM5MonAState S) (muSt : AuthM5MuAState S)
      (chalSt : AeadMuIntState),
      MonAMuRel P mSt muSt chalSt →
      Cpl (fun a b => a.1 = b.1 ∧ MonAMuRel P a.2 b.2.1 b.2.2)
        (authM5MonAStep S P q mSt)
        ((simulateQ (haMuFull P) (stepAuthM5MuAPrim S q muSt)).run chalSt >>= fun z =>
          pure (z.1.1, (z.1.2, z.2))) := by
    intro q mSt muSt chalSt hR
    have hSendStep : ∀ (sid : SessionId S) (hSid : IsSendSessionId S sid)
        (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes),
        Cpl (fun a b => a.1 = b.1 ∧ MonAMuRel P a.2 b.2.1 b.2.2)
          (authM5SendStep .g4_fn S P sid u bundle m0 m1 mSt.mst >>= fun (resp, mst') =>
            pure (resp, { mSt with mst := mst' }))
          ((simulateQ (haMuFull P) (sendMuABody S sid u bundle m0 m1 muSt)).run chalSt >>= fun z =>
            pure (z.1.1, (z.1.2, z.2))) := by
      intro sid hSid u bundle m0 m1
      rw [authM5SendStep_g4_eq_prepare, bind_assoc, simulateQ_bind, StateT.run_bind,
        haMuFull_embedPrimMu_run, hR.mst_eq,
        simulateQ_prepareAuthM5SendPrim false false S P sid u bundle m0 m1 (stripMonAMst P mSt.mst)
          (stripMonAMst_valid P mSt.mst hR.valid) (stripMonAMst_adv P mSt.mst),
        prepareAuthM5SendPure_strip, bind_map_left, bind_assoc]
      refine Cpl_same _ fun p? hp? => ?_
      cases p? with
      | none => simp only [simulateQ_pure, StateT.run_pure, pure_bind]; exact Cpl_pure ⟨rfl, hR⟩
      | some p =>
        obtain ⟨hPSid, hNotUsed, hGood⟩ := prepareAuthM5SendPure_goodAd P hP sid u bundle m0 m1 mSt.mst hR.prin _ hp? p rfl
        have hRelPers : MonAMuRel P
            { mSt with mst := { mSt.mst with hyb := { mSt.mst.hyb with base :=
              { mSt.mst.hyb.base with roCache := p.roCache', rootRoCache := p.rootRoCache' } } } }
            { muSt with mst := { stripMonAMst P mSt.mst with hyb := { (stripMonAMst P mSt.mst).hyb with base :=
              { (stripMonAMst P mSt.mst).hyb.base with roCache := p.roCache', rootRoCache := p.rootRoCache' } } } }
            chalSt :=
          { mst_eq := rfl, forged_eq := hR.forged_eq, valid := hR.valid.withCaches _ _ _ _, prin := hR.prin,
            send_lt := hR.send_lt, salt_lt := hR.salt_lt, fresh_ge := hR.fresh_ge,
            ideal_map := hR.ideal_map, salt_map := hR.salt_map }
        cases hIdeal : p.isIdealSend
        · simp only [hIdeal, Bool.false_eq_true, ↓reduceIte, pure_bind, simulateQ_bind, StateT.run_bind,
            haMuFull_embedPrimMu_run, simulateQ_finishNonIdealSendPrim, bind_map_left, bind_assoc]
          cases hSp : P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
          | none => simp only [pure_bind, simulateQ_pure, StateT.run_pure]; exact Cpl_pure ⟨rfl, hRelPers⟩
          | some sp =>
            rcases sp with ⟨_, spqrSalt?, pqRatchetMsg⟩
            simp only [pure_bind, simulateQ_pure, StateT.run_pure]
            have hFinStrip :
                finishAuthM5SendNoP p.sid p.uEntry p.peerPrincipal? p.isFreshPeer false p.bundle p.m0 p.m1
                  p.ekASk p.ekAPk p.ss p.kemCt p.ephASk p.ephAPk p.spkHon p.opkHon p.pqspkHon p.drKey
                  p.rk1 p.ck1_0 (P.chainKdfSeed p.ck1_0) (P.chainKdfNext p.ck1_0) spqrSalt? pqRatchetMsg
                  (P.deriveMsgKeys (P.chainKdfSeed p.ck1_0) spqrSalt?)
                  (firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg)
                  (P.aeadEnc (P.deriveMsgKeys (P.chainKdfSeed p.ck1_0) spqrSalt?)
                    (firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg) p.msgPlain)
                  p.msgPlain p.roCache' p.rootRoCache' (stripMonAMst P mSt.mst) =
                Prod.map id (stripMonAMst P)
                  (finishAuthM5SendNoP p.sid p.uEntry p.peerPrincipal? p.isFreshPeer false p.bundle p.m0 p.m1
                    p.ekASk p.ekAPk p.ss p.kemCt p.ephASk p.ephAPk p.spkHon p.opkHon p.pqspkHon p.drKey
                    p.rk1 p.ck1_0 (P.chainKdfSeed p.ck1_0) (P.chainKdfNext p.ck1_0) spqrSalt? pqRatchetMsg
                    (P.deriveMsgKeys (P.chainKdfSeed p.ck1_0) spqrSalt?)
                    (firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg)
                    (P.aeadEnc (P.deriveMsgKeys (P.chainKdfSeed p.ck1_0) spqrSalt?)
                      (firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg) p.msgPlain)
                    p.msgPlain p.roCache' p.rootRoCache' mSt.mst) := by
              unfold finishAuthM5SendNoP stripMonAMst cacheAuthAdvKeysM5
              cases p.peerPrincipal? <;> cases p.bundle.opkB? <;> rfl
            rw [hFinStrip]
            refine Cpl_pure ⟨rfl,
              { mst_eq := rfl, forged_eq := hR.forged_eq,
                valid := by rw [finishAuthM5SendNoP_eq P, hPSid]; exact hR.valid.finishSend sid hSid hNotUsed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _,
                prin := by unfold finishAuthM5SendNoP; split_ifs <;> exact hR.prin,
                send_lt := fun e he => ⟨(hR.send_lt e he).1, by
                  unfold finishAuthM5SendNoP; dsimp only; split_ifs <;>
                    exact List.contains_iff_mem.mpr (List.mem_cons_of_mem _ (List.contains_iff_mem.mp (hR.send_lt e he).2))⟩,
                salt_lt := hR.salt_lt, fresh_ge := hR.fresh_ge,
                ideal_map := by unfold finishAuthM5SendNoP; simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> exact hR.ideal_map,
                salt_map := by unfold finishAuthM5SendNoP; split_ifs <;> exact hR.salt_map }⟩
        · simp only [hIdeal, ↓reduceIte, bind_assoc, simulateQ_bind, StateT.run_bind, haMuFull_unifMu_run,
            bind_map_left, pure_bind]
          refine Cpl_same sampleBytes32 fun mkSeed _ => Cpl_same sampleBytes32 fun ck1_1 _ => ?_
          rw [haMuFull_primMuQ_spqrInitSend_run, pure_bind]
          cases hSp : P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
          | none => simp only [pure_bind, simulateQ_pure, StateT.run_pure]; exact Cpl_pure ⟨rfl, hRelPers⟩
          | some sp =>
            rcases sp with ⟨_, spqrSalt?, pqRatchetMsg⟩; dsimp only
            rw [simulateQ_bind, StateT.run_bind]
            set ad := firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg
            have hAdGood : goodFirstMsgAD ad = true := hGood hIdeal pqRatchetMsg
            have hFresh := hR.fresh_ge muSt.nextKey le_rfl
            have hEncRun :
                (simulateQ (haMuFull P) (encOnceMuQ muSt.nextKey ad p.msgPlain)).run chalSt =
                  sampleMessageKeys80 >>= fun mk =>
                    let ct := P.aeadEnc mk ad p.msgPlain
                    pure (some ct,
                      ((muSt.nextKey, mk) :: chalSt.1, (muSt.nextKey, (ad, ct)) :: chalSt.2.1, chalSt.2.2)) := by
              rcases chalSt with ⟨keys, chal, w⟩; dsimp only at hFresh
              unfold encOnceMuQ haMuFull haMuImpl aeadMuIntKey
              simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
                QueryImpl.add_apply_inr, hAdGood, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure, StateT.run_monadLift,
                monadLift_self, hFresh.1, hFresh.2, bind_assoc, pure_bind]
            rw [hEncRun]; simp only [bind_assoc]
            refine Cpl_same sampleMessageKeys80 fun mk _ => ?_
            simp only [pure_bind, simulateQ_pure, StateT.run_pure]
            set ct := P.aeadEnc mk ad p.msgPlain
            have hFinStrip :
                finishAuthM5SendNoP p.sid p.uEntry p.peerPrincipal? p.isFreshPeer true p.bundle p.m0 p.m1
                  p.ekASk p.ekAPk p.ss p.kemCt p.ephASk p.ephAPk p.spkHon p.opkHon p.pqspkHon p.drKey
                  p.rk1 p.ck1_0 mkSeed ck1_1 spqrSalt? pqRatchetMsg dummyMsgKeysA ad ct p.msgPlain
                  p.roCache' p.rootRoCache' (stripMonAMst P mSt.mst) =
                Prod.map id (stripMonAMst P)
                  (finishAuthM5SendNoP p.sid p.uEntry p.peerPrincipal? p.isFreshPeer true p.bundle p.m0 p.m1
                    p.ekASk p.ekAPk p.ss p.kemCt p.ephASk p.ephAPk p.spkHon p.opkHon p.pqspkHon p.drKey
                    p.rk1 p.ck1_0 mkSeed ck1_1 spqrSalt? pqRatchetMsg mk ad ct p.msgPlain
                    p.roCache' p.rootRoCache' mSt.mst) := by
              unfold finishAuthM5SendNoP stripMonAMst cacheAuthAdvKeysM5 eraseIdealSessionMk
              cases p.peerPrincipal? <;> cases p.bundle.opkB? <;> rfl
            rw [hFinStrip]
            refine Cpl_pure ⟨rfl,
              { mst_eq := rfl, forged_eq := hR.forged_eq,
                valid := by rw [finishAuthM5SendNoP_eq P, hPSid]; exact hR.valid.finishSend sid hSid hNotUsed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _,
                prin := by unfold finishAuthM5SendNoP; split_ifs <;> exact hR.prin,
                send_lt := fun e he => by
                  rcases List.mem_cons.mp he with rfl | he'
                  · refine ⟨Nat.lt_succ_self _, ?_⟩
                    unfold finishAuthM5SendNoP; dsimp only; split_ifs <;>
                      exact List.contains_iff_mem.mpr (List.mem_cons_self ..)
                  · refine ⟨Nat.lt_succ_of_lt (hR.send_lt e he').1, ?_⟩
                    unfold finishAuthM5SendNoP; dsimp only; split_ifs <;>
                      exact List.contains_iff_mem.mpr (List.mem_cons_of_mem _ (List.contains_iff_mem.mp (hR.send_lt e he').2)),
                salt_lt := fun e he => Nat.lt_succ_of_lt (hR.salt_lt e he),
                fresh_ge := fun idx hGe => by
                  have hNe : idx ≠ muSt.nextKey := by dsimp only at hGe; omega
                  have hOld := hR.fresh_ge idx (by dsimp only at hGe; omega)
                  exact ⟨by rw [lookup_cons_ne_m5 hNe]; exact hOld.1, by rw [lookup_cons_ne_m5 hNe]; exact hOld.2⟩,
                ideal_map := fun s hs => by
                  unfold finishAuthM5SendNoP at hs; dsimp only at hs
                  cases hPeer : p.peerPrincipal?.isSome <;>
                    simp only [hPeer, Bool.false_eq_true, ↓reduceIte] at hs
                  all_goals
                    rcases List.mem_cons.mp hs with rfl | hs''
                    · exact ⟨muSt.nextKey, by simp, by simp, by simp⟩
                    · obtain ⟨idx, hL1, hL2, hL3⟩ := hR.ideal_map s hs''
                      have hMem1 := mem_of_lookup_eq_some_m5 hL1
                      have hLt := (hR.send_lt _ hMem1).1
                      have hSidNe : s.sid ≠ p.sid := fun hEq => by
                        rw [hEq, hPSid] at hMem1; have hC := (hR.send_lt _ hMem1).2; rw [hNotUsed] at hC; cases hC
                      exact ⟨idx, by rw [lookup_cons_ne_m5 hSidNe]; exact hL1,
                        by rw [lookup_cons_ne_m5 (Nat.ne_of_lt hLt)]; exact hL2,
                        by rw [lookup_cons_ne_m5 (Nat.ne_of_lt hLt)]; exact hL3⟩,
                salt_map := fun k => by
                  have hOld := hR.salt_map k
                  cases hLk : muSt.saltKeys.lookup k with
                  | none => rw [hLk] at hOld; unfold finishAuthM5SendNoP; split_ifs <;> exact hOld
                  | some idx =>
                    rw [hLk] at hOld; rcases hOld with ⟨hC0, mk0, hF0, hK0⟩
                    have hLt := hR.salt_lt _ (mem_of_lookup_eq_some_m5 hLk)
                    unfold finishAuthM5SendNoP; split_ifs <;>
                      exact ⟨by rw [lookup_cons_ne_m5 (Nat.ne_of_lt hLt)]; exact hC0,
                        mk0, hF0, by rw [lookup_cons_ne_m5 (Nat.ne_of_lt hLt)]; exact hK0⟩ }⟩
    have hRecvStep : ∀ (p : PreparedAuthM5Recv S) (hAd : goodFirstMsgAD p.ad = true)
        (hFlds : PrepRecvFields P mSt.mst p)
        (hTagV : ∀ schedRes, ValidAuthM5 S P (p.tag.finishPure false P schedRes).2),
        Cpl (fun a b => a.1 = b.1 ∧ MonAMuRel P a.2 b.2.1 b.2.2)
          (evalAuthM5MonARecvSchedule P { mSt.mst with hyb := p.hstDec }
              p.kEntry p.bEntry p.opkPk? p.secrets p.msg >>= fun (schedRes, fA) =>
            let (resp, mst') := p.tag.finishPure false P schedRes
            pure (resp, { mst := mst', forgedA := mSt.forgedA || fA }))
          ((simulateQ (haMuFull P)
              (evalAuthM5MonARecvScheduleMuPrim muSt (stripMonAPrep P p) >>= fun (schedRes, saltKeys', nextKey') =>
                embedPrimMu ((stripMonAPrep P p).tag.finishPrim false schedRes) >>= fun (resp, mst') =>
                pure (resp, { mst := mst', sendKeys := muSt.sendKeys, saltKeys := saltKeys', nextKey := nextKey' }))).run chalSt >>= fun z =>
            pure (z.1.1, (z.1.2, z.2))) := by
      intro p hAd hFlds hTagV
      have hFinStep : ∀ (opt : Option (DRKey × Bytes × Bytes × Bytes))
          (rc : List (Bytes × DRKey)) (rrc : List ((Bytes × Bytes) × Bytes × Bytes))
          (irc : List ((SessionId S × Bytes) × Bytes × Bytes))
          (mkc : List ((SessionId S × List.Vector UInt8 32) × MessageKeys))
          (fA : Bool) (saltKeys' : List ((SessionId S × List.Vector UInt8 32) × Nat))
          (nextKey' : Nat) (chalSt' : AeadMuIntState),
          (mSt.forgedA || fA) = chalSt'.2.2 →
          (∀ e ∈ muSt.sendKeys, e.2 < nextKey' ∧ mSt.mst.hyb.base.usedSendSessions.contains e.1 = true) →
          (∀ e ∈ saltKeys', e.2 < nextKey') →
          (∀ idx, nextKey' ≤ idx → chalSt'.1.lookup idx = none ∧ chalSt'.2.1.lookup idx = none) →
          (∀ s ∈ mSt.mst.hyb.idealSessions, ∃ idx, muSt.sendKeys.lookup s.sid = some idx ∧
            chalSt'.1.lookup idx = some s.deriveMessageKeys ∧ chalSt'.2.1.lookup idx = some (s.ad, s.aeadCt)) →
          (∀ k, match saltKeys'.lookup k with
            | some idx => chalSt'.2.1.lookup idx = none ∧
                ∃ mk, mkc.find? (fun e => e.1 == k) = some (k, mk) ∧ chalSt'.1.lookup idx = some mk
            | none => mkc.find? (fun e => e.1 == k) = none) →
          Cpl (fun a b => a.1 = b.1 ∧ MonAMuRel P a.2 b.2.1 b.2.2)
            (pure ((p.tag.finishPure false P (opt, rc, rrc, irc, mkc)).1,
              { mst := (p.tag.finishPure false P (opt, rc, rrc, irc, mkc)).2, forgedA := mSt.forgedA || fA }))
            ((simulateQ (haMuFull P)
                (embedPrimMu ((p.tag.mapHst (stripMonAHyb P)).finishPrim false (opt, rc, rrc, irc, [])))).run chalSt' >>= fun x =>
              pure (x.1.1, ({ mst := x.1.2, sendKeys := muSt.sendKeys, saltKeys := saltKeys', nextKey := nextKey' }, x.2))) := by
        intro opt rc rrc irc mkc fA saltKeys' nextKey' chalSt' hF hSLt hSkLt hFr hIdM hSkM
        simp only [haMuFull_embedPrimMu_run, bind_map_left]
        have hTagStripBase : (p.tag.mapHst (stripMonAHyb P)).hstDec.base.principals = p.tag.hstDec.base.principals ∧
            (p.tag.mapHst (stripMonAHyb P)).hstDec.base.sentOPKEvents = p.tag.hstDec.base.sentOPKEvents ∧
            (p.tag.mapHst (stripMonAHyb P)).hstDec.base.sentNoOPKEvents = p.tag.hstDec.base.sentNoOPKEvents := by
          cases p.tag <;> simp [AuthM5RecvTag.mapHst, AuthM5RecvTag.hstDec, stripMonAHyb]
        rw [simulateQ_authM5RecvTag_finishPrim false P (p.tag.mapHst (stripMonAHyb P)) _
          (by rw [hTagStripBase.1, hFlds.tagBase]; exact hR.valid.principals_le)
          (by rw [hTagStripBase.2.1, hFlds.tagBase]; exact hR.valid.sentOPKEvents_le)
          (by rw [hTagStripBase.2.2, hFlds.tagBase]; exact hR.valid.sentNoOPKEvents_le),
          pure_bind, authM5RecvTag_finishPure_strip P p.tag opt rc rrc irc mkc]
        exact Cpl_pure ⟨rfl,
          { mst_eq := rfl, forged_eq := hF, valid := hTagV _,
            prin := fun e he => by rw [hFlds.tagPrin _] at he; exact hR.prin e he,
            send_lt := fun e he => by rw [hFlds.tagUsed _]; exact hSLt e he,
            salt_lt := hSkLt, fresh_ge := hFr,
            ideal_map := by rw [hFlds.tagIdeal _]; exact hIdM,
            salt_map := by rw [hFlds.tagMkc _]; exact hSkM }⟩
      have hFinNoForge := fun opt rc rrc irc =>
        hFinStep opt rc rrc irc mSt.mst.mkSaltCache false muSt.saltKeys muSt.nextKey chalSt
          (by simpa using hR.forged_eq) hR.send_lt hR.salt_lt hR.fresh_ge hR.ideal_map hR.salt_map
      have hIrcStrip : muSt.mst.idealRootCache = mSt.mst.idealRootCache := by rw [hR.mst_eq]; rfl
      have hMkcStrip : muSt.mst.mkSaltCache = [] := by rw [hR.mst_eq]; rfl
      unfold evalAuthM5MonARecvSchedule evalAuthM5MonARecvScheduleMuPrim stripMonAPrep stripMonAHyb; dsimp only
      rw [hFlds.hstBase, hFlds.hstIdeal, ← hFlds.matched, ← hFlds.dhEq, ← hFlds.adEq, hIrcStrip, hMkcStrip]
      cases hM : p.matchedSess? with
      | some s =>
        have hsMem : s ∈ mSt.mst.hyb.idealSessions := List.mem_of_find?_eq_some (hFlds.matched.symm.trans hM)
        dsimp only [Option.map_some, eraseIdealSessionMk]; rw [← hFlds.sameEph s hM]
        rcases Bool.eq_false_or_eq_true p.sameEph with hSEVal | hSEVal
        · simp only [hSEVal, ↓reduceIte, simulateQ_bind, StateT.run_bind]
          rw [haMuFull_primMuQ_spqrInitRecv_run, pure_bind]
          cases hSp : P.spqrInitRecv s.drKey.pqrKey p.msg.pqRatchetMsg with
          | none =>
            simp only [bind_assoc, pure_bind, simulateQ_pure, StateT.run_pure]
            exact hFinNoForge none _ _ _
          | some sp =>
            rcases sp with ⟨_, spqrSalt?⟩; dsimp only
            by_cases hSalt : sameSaltKey spqrSalt? s.spqrSalt? = true
            · simp only [hSalt, ↓reduceIte]
              by_cases hRep : (p.ad == s.ad && p.msg.aeadCt == s.aeadCt) = true
              · simp only [hRep, ↓reduceIte, bind_assoc, pure_bind, simulateQ_pure, StateT.run_pure]
                exact hFinNoForge (some (s.drKey, s.rk1, s.ck1_1, s.msgPlain)) _ _ _
              · have hRepF : (p.ad == s.ad && p.msg.aeadCt == s.aeadCt) = false := Bool.eq_false_iff.mpr hRep
                simp only [hRepF, Bool.false_eq_true, ↓reduceIte]
                obtain ⟨idx, hIdxS, hIdxK, hIdxC⟩ := hR.ideal_map s hsMem
                rw [hIdxS]; dsimp only
                have hNotChal : (chalSt.2.1.lookup idx == some (p.ad, p.msg.aeadCt)) = false := by
                  rw [hIdxC]; refine beq_false_of_ne fun hEq => hRep ?_
                  injection hEq with hPair; injection hPair with h1 h2; simp [h1, h2]
                simp only [simulateQ_bind, StateT.run_bind,
                  haMuFull_tryForgeMuQ_some_run P idx p.ad p.msg.aeadCt chalSt s.deriveMessageKeys hAd hNotChal hIdxK,
                  bind_assoc, pure_bind, simulateQ_pure, StateT.run_pure]
                exact hFinStep none _ _ _ mSt.mst.mkSaltCache
                  (P.aeadDec s.deriveMessageKeys p.ad p.msg.aeadCt).isSome
                  muSt.saltKeys muSt.nextKey (chalSt.1, chalSt.2.1, chalSt.2.2 || (P.aeadDec s.deriveMessageKeys p.ad p.msg.aeadCt).isSome)
                  (by rw [hR.forged_eq]) hR.send_lt hR.salt_lt hR.fresh_ge hR.ideal_map hR.salt_map
            · simp only [Bool.eq_false_iff.mpr hSalt, Bool.false_eq_true, ↓reduceIte]
              set effSalt := effectiveHkdfSaltBytes spqrSalt?
              have hSk := hR.salt_map (s.sid, effSalt)
              cases hLk : muSt.saltKeys.lookup (s.sid, effSalt) with
              | some idx =>
                rw [hLk] at hSk; rcases hSk with ⟨hChalNone, mk, hFind, hKeyEq⟩
                unfold evalMkSaltCache; rw [hFind]
                simp only [bind_assoc, pure_bind, simulateQ_bind, StateT.run_bind,
                  haMuFull_tryForgeMuQ_some_run P idx p.ad p.msg.aeadCt chalSt mk hAd
                    (by rw [hChalNone]; rfl) hKeyEq,
                  simulateQ_pure, StateT.run_pure]
                exact hFinStep none _ _ _ mSt.mst.mkSaltCache (P.aeadDec mk p.ad p.msg.aeadCt).isSome
                  muSt.saltKeys muSt.nextKey (chalSt.1, chalSt.2.1, chalSt.2.2 ||
                      (P.aeadDec mk p.ad p.msg.aeadCt).isSome)
                  (by rw [hR.forged_eq]) hR.send_lt hR.salt_lt hR.fresh_ge hR.ideal_map hR.salt_map
              | none =>
                rw [hLk] at hSk; have hFr := hR.fresh_ge muSt.nextKey le_rfl
                have hNeNone : (none == some (p.ad, p.msg.aeadCt)) = false := rfl
                have hTryRun :
                    (simulateQ (haMuFull P) (tryForgeMuQ muSt.nextKey p.ad p.msg.aeadCt)).run chalSt =
                      sampleMessageKeys80 >>= fun mk =>
                        let fA := (P.aeadDec mk p.ad p.msg.aeadCt).isSome
                        pure (fA, ((muSt.nextKey, mk) :: chalSt.1, chalSt.2.1, chalSt.2.2 || fA)) := by
                  rcases chalSt with ⟨keys, chal, w⟩; dsimp only at hFr
                  unfold tryForgeMuQ haMuFull haMuImpl aeadMuIntKey
                  simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
                    QueryImpl.add_apply_inr, hAd, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                    StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure, StateT.run_monadLift,
                    monadLift_self, hFr.1, hFr.2, hNeNone, bind_assoc, pure_bind]
                  refine bind_congr fun mk => ?_; cases P.aeadDec mk p.ad p.msg.aeadCt <;> simp
                unfold evalMkSaltCache; rw [hSk]
                simp only [bind_assoc, simulateQ_bind, StateT.run_bind, hTryRun]
                refine Cpl_same sampleMessageKeys80 fun mk _ => ?_
                simp only [pure_bind, simulateQ_pure, StateT.run_pure]
                exact hFinStep none _ _ _ (((s.sid, effSalt), mk) :: mSt.mst.mkSaltCache)
                  (P.aeadDec mk p.ad p.msg.aeadCt).isSome
                  (((s.sid, effSalt), muSt.nextKey) :: muSt.saltKeys) (muSt.nextKey + 1)
                  ((muSt.nextKey, mk) :: chalSt.1, chalSt.2.1, chalSt.2.2 || (P.aeadDec mk p.ad p.msg.aeadCt).isSome)
                  (by rw [hR.forged_eq])
                  (fun e he => ⟨Nat.lt_succ_of_lt (hR.send_lt e he).1, (hR.send_lt e he).2⟩)
                  (fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ Nat.lt_succ_self _)
                    (fun he' => Nat.lt_succ_of_lt (hR.salt_lt e he')))
                  (fun i hi => ⟨by rw [lookup_cons_ne_m5 (by omega)]; exact (hR.fresh_ge i (by omega)).1,
                    (hR.fresh_ge i (by omega)).2⟩)
                  (fun s0 hs0 => by
                    obtain ⟨i0, h1, h2, h3⟩ := hR.ideal_map s0 hs0
                    have hLt := (hR.send_lt _ (mem_of_lookup_eq_some_m5 h1)).1
                    exact ⟨i0, h1, by rw [lookup_cons_ne_m5 (Nat.ne_of_lt hLt)]; exact h2, h3⟩)
                  (fun k0 => by
                    by_cases hkEq : k0 = (s.sid, effSalt)
                    · subst hkEq; simp [hFr.2]
                    · rw [lookup_cons_ne_m5 hkEq]
                      have hOld := hR.salt_map k0
                      simp only [List.find?_cons, beq_false_of_ne (Ne.symm hkEq)]
                      cases hLk0 : muSt.saltKeys.lookup k0 with
                      | none => rw [hLk0] at hOld; exact hOld
                      | some i0 =>
                        rw [hLk0] at hOld; rcases hOld with ⟨hC0, mk0, hF0, hK0⟩
                        have hLt := hR.salt_lt _ (mem_of_lookup_eq_some_m5 hLk0)
                        exact ⟨hC0, mk0, hF0, by rw [lookup_cons_ne_m5 (Nat.ne_of_lt hLt)]; exact hK0⟩)
        · simp only [hSEVal, Bool.false_eq_true, ↓reduceIte, simulateQ_bind, StateT.run_bind,
            haMuFull_unifMu_run, bind_map_left, bind_assoc]
          refine Cpl_same (evalIdealRootCache mSt.mst.idealRootCache s.sid p.dhRatchet) fun x _ => ?_
          simp only [pure_bind, simulateQ_pure, StateT.run_pure]; exact hFinNoForge none _ _ x.2
      | none =>
        dsimp only [Option.map_none]
        simp only [evalHkdfOrRo, evalRootKdfOrRo, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          simulateQ_bind, StateT.run_bind, haMuFull_unifMu_run, bind_map_left, bind_assoc]
        refine Cpl_same (AuthSubHops1to3.evalHkdfRoPure mSt.mst.hyb.base.roCache p.secrets) fun ⟨drKey, roCache'⟩ _ =>
          Cpl_same (AuthSubHops1to3.evalRootKdfRoPure mSt.mst.hyb.base.rootRoCache drKey.rootKey p.dhRatchet) fun ⟨⟨rk1, ck1_0⟩, rootRoCache'⟩ _ => ?_
        have hCorrTail :
            Cpl (fun a b => a.1 = b.1 ∧ MonAMuRel P a.2 b.2.1 b.2.2)
              ((match P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
                | none => pure ((none, roCache', rootRoCache', mSt.mst.idealRootCache, mSt.mst.mkSaltCache), false)
                | some (_pqrStB, spqrSalt?) =>
                  match P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?) p.ad p.msg.aeadCt with
                  | none => pure ((none, roCache', rootRoCache', mSt.mst.idealRootCache, mSt.mst.mkSaltCache), false)
                  | some pt => pure ((some (drKey, rk1, P.chainKdfNext ck1_0, pt), roCache', rootRoCache',
                      mSt.mst.idealRootCache, mSt.mst.mkSaltCache), false)) >>= fun (schedRes, fA) =>
                let (resp, mst') := p.tag.finishPure false P schedRes
                pure (resp, { mst := mst', forgedA := mSt.forgedA || fA }))
              ((simulateQ (haMuFull P) (embedPrimMu (evalCorruptedTailMuPrim drKey rk1 ck1_0
                  { p with matchedSess? := none, hstDec := stripMonAHyb P p.hstDec, tag := p.tag.mapHst (stripMonAHyb P) }))).run chalSt >>= fun x =>
                (simulateQ (haMuFull P)
                  (embedPrimMu ((p.tag.mapHst (stripMonAHyb P)).finishPrim false
                    (x.1, roCache', rootRoCache', mSt.mst.idealRootCache, [])))).run x.2 >>= fun z =>
                  pure (z.1.1, ({ mst := z.1.2, sendKeys := muSt.sendKeys, saltKeys := muSt.saltKeys, nextKey := muSt.nextKey }, z.2))) := by
          rw [haMuFull_embedPrimMu_run, simulateQ_evalCorruptedTailMuPrim, map_pure, pure_bind]
          cases P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
          | none => simp only [pure_bind]; exact hFinNoForge none roCache' rootRoCache' _
          | some sp =>
            rcases sp with ⟨_, spqrSalt?⟩
            dsimp only
            cases P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?) p.ad p.msg.aeadCt with
            | none => simp only [pure_bind]; exact hFinNoForge none roCache' rootRoCache' _
            | some pt => simp only [pure_bind]; exact hFinNoForge (some (drKey, rk1, P.chainKdfNext ck1_0, pt)) roCache' rootRoCache' _
        have hUnc := hFlds.uncEq
        cases hFP : findHonestPrincipal P mSt.mst.hyb.base.principals p.msg.hdr.ikAPk with
        | none =>
          rw [hFP] at hUnc; dsimp only at hUnc ⊢
          simp only [hUnc, Bool.false_eq_true, ↓reduceIte, simulateQ_bind, StateT.run_bind, bind_assoc, pure_bind,
            simulateQ_pure, StateT.run_pure]; exact hCorrTail
        | some sp =>
          rcases sp with ⟨_, sEntry⟩
          rw [hFP] at hUnc; dsimp only at hUnc ⊢
          rcases Bool.eq_false_or_eq_true sEntry.corrupted with hC | hC
          · rw [hC] at hUnc
            simp only [hC, hUnc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, simulateQ_bind, StateT.run_bind,
              bind_assoc, pure_bind, simulateQ_pure, StateT.run_pure]; exact hCorrTail
          · rw [hC] at hUnc
            simp only [hC, hUnc, Bool.not_false, ↓reduceIte, pure_bind, simulateQ_pure, StateT.run_pure]
            exact hFinNoForge none roCache' rootRoCache' _
    have hOtherStep : ∀ (q' : AuthQuery S),
        ¬ isAuthSendQuery (.inr q') ∧ ¬ isAuthRecvQuery (.inr q') →
        Cpl (fun a b => a.1 = b.1 ∧ MonAMuRel P a.2 b.2.1 b.2.2)
          (authM5Step .g4_fn false S P q' mSt.mst >>= fun (resp, mst') =>
            pure (resp, { mSt with mst := mst' }))
          ((simulateQ (haMuFull P)
              (embedPrimMu (stepAuthM5OtherPrim false S q' muSt.mst) >>= fun (resp, mst') =>
                pure (resp, { muSt with mst := mst' }))).run chalSt >>= fun z =>
            pure (z.1.1, (z.1.2, z.2))) := by
      intro q' hOth
      rw [simulateQ_bind, StateT.run_bind, haMuFull_embedPrimMu_run, hR.mst_eq,
        ← stripMonAMst_cache P mSt.mst,
        simulateQ_stepAuthM5OtherPrim false P .g4_fn q' (stripMonAMst P mSt.mst) hOth,
        bind_map_left, bind_assoc]
      have hStepStrip :
          Prod.map id (cacheAuthAdvKeysM5 P) <$> authM5Step .g4_fn false S P q' (stripMonAMst P mSt.mst) =
          Prod.map id (stripMonAMst P) <$> authM5Step .g4_fn false S P q' mSt.mst := by
        cases q' with
        | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ => exact False.elim (hOth.1 trivial)
        | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => exact False.elim (hOth.2 trivial)
        | registerKey sk =>
          unfold authM5Step pqxdhAuthImpl1KeyG stripMonAMst cacheAuthAdvKeysM5 registerAdvKey; dsimp only
          simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind]
          cases (sk.length != 32) <;> simp [StateT.run_set, StateT.run_pure, List.map_map, Function.comp_def]
        | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _
        | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
          unfold authM5Step pqxdhAuthImpl1KeyG stripMonAMst cacheAuthAdvKeysM5; dsimp only
          simp only [Bool.false_and, Bool.false_eq_true, Bool.not_true, ↓reduceIte,
            StateT.run_bind, StateT.run_get, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure,
            map_bind, map_pure, bind_assoc, pure_bind]
          repeat' (first | split_ifs | split)
          all_goals (
            try simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure,
              bind_assoc, pure_bind]
            repeat' (refine bind_congr fun _ => ?_)
            try simp [List.map_map, Function.comp_def, Prod.map, id_eq]
            try rfl)
      rw [hStepStrip, bind_map_left]
      refine Cpl_same _ fun x hx => ?_
      simp only [pure_bind, simulateQ_pure, StateT.run_pure]
      have hFlds := authM5Step_other_fields P q' mSt.mst hOth hR.prin x hx
      exact Cpl_pure ⟨rfl,
        { mst_eq := rfl, forged_eq := hR.forged_eq,
          valid := authM5Step_other_preserves_valid .g4_fn false P q' mSt.mst hOth hR.valid x hx,
          prin := hFlds.1,
          send_lt := fun e he => by rw [hFlds.2.1]; exact hR.send_lt e he,
          salt_lt := hR.salt_lt, fresh_ge := hR.fresh_ge,
          ideal_map := by rw [hFlds.2.2.1]; exact hR.ideal_map,
          salt_map := by rw [hFlds.2.2.2]; exact hR.salt_map }⟩
    cases q with
    | sendOPK u i bundle m0 m1 =>
      unfold authM5MonAStep stepAuthM5MuAPrim authM5Step; dsimp only
      cases bundle.opkB?.isNone
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact hSendStep (.sendOPK u i) trivial u bundle m0 m1
      · simp only [↓reduceIte, simulateQ_pure, StateT.run_pure, pure_bind]; exact Cpl_pure ⟨rfl, hR⟩
    | sendNoOPK u i bundle m0 m1 =>
      unfold authM5MonAStep stepAuthM5MuAPrim authM5Step; dsimp only
      cases bundle.opkB?.isSome
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact hSendStep (.sendNoOPK u i) trivial u bundle m0 m1
      · simp only [↓reduceIte, simulateQ_pure, StateT.run_pure, pure_bind]; exact Cpl_pure ⟨rfl, hR⟩
    | recvOPK k j o msg =>
      rw [authM5MonAStep_recvOPK_eq_prepare]; unfold stepAuthM5MuAPrim; dsimp only
      rw [simulateQ_bind, StateT.run_bind, haMuFull_embedPrimMu_run, hR.mst_eq,
        simulateQ_prepareAuthM5RecvOPKPrim false S P k j o msg (stripMonAMst P mSt.mst)
          (stripMonAMst_valid P mSt.mst hR.valid) (stripMonAMst_adv P mSt.mst),
        prepareAuthM5RecvOPKPure_strip, map_pure, pure_bind]
      cases hPrep : prepareAuthM5RecvOPKPure false P k j o msg mSt.mst with
      | none => simp only [Option.map_none, simulateQ_pure, StateT.run_pure, pure_bind]; exact Cpl_pure ⟨rfl, hR⟩
      | some p =>
        have ⟨hTagHst, hVP⟩ := prepareAuthM5RecvOPKPure_valid false P k j o msg mSt.mst hR.valid hPrep
        exact hRecvStep p (prepareAuthM5RecvOPKPure_goodAd P hP.toWellFormedPrimitivesδ k j o msg mSt.mst hR.prin hPrep)
          (prepareAuthM5RecvOPKPure_fieldsA P k j o msg mSt.mst hPrep)
          (fun r => authM5RecvTag_finishPure_preserves_valid false P p.tag r (hTagHst ▸ hVP))
    | recvNoOPK k j l msg =>
      rw [authM5MonAStep_recvNoOPK_eq_prepare]; unfold stepAuthM5MuAPrim; dsimp only
      rw [simulateQ_bind, StateT.run_bind, haMuFull_embedPrimMu_run, hR.mst_eq,
        simulateQ_prepareAuthM5RecvNoOPKPrim false S P k j l msg (stripMonAMst P mSt.mst)
          (stripMonAMst_valid P mSt.mst hR.valid) (stripMonAMst_adv P mSt.mst),
        prepareAuthM5RecvNoOPKPure_strip, map_pure, pure_bind]
      cases hPrep : prepareAuthM5RecvNoOPKPure false P k j l msg mSt.mst with
      | none => simp only [Option.map_none, simulateQ_pure, StateT.run_pure, pure_bind]; exact Cpl_pure ⟨rfl, hR⟩
      | some p =>
        have ⟨hTagHst, hVP⟩ := prepareAuthM5RecvNoOPKPure_valid false P k j l msg mSt.mst hR.valid hPrep
        exact hRecvStep p (prepareAuthM5RecvNoOPKPure_goodAd P hP.toWellFormedPrimitivesδ k j l msg mSt.mst hR.prin hPrep)
          (prepareAuthM5RecvNoOPKPure_fieldsA P k j l msg mSt.mst hPrep)
          (fun r => authM5RecvTag_finishPure_preserves_valid false P p.tag r (hTagHst ▸ hVP))
    | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
    | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
      unfold authM5MonAStep stepAuthM5MuAPrim; dsimp only
      exact hOtherStep _ ⟨by simp [isAuthSendQuery], by simp [isAuthRecvQuery]⟩
  have hCpl := Cpl_simulateQ
    ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5MonAState S) ProbComp) +
      pqxdhAuthM5MonAImpl S P)
    ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5MuAState S × AeadMuIntState) ProbComp) +
      (fun q => StateT.mk fun s =>
        (simulateQ (haMuFull P) (stepAuthM5MuAPrim S q s.1)).run s.2 >>= fun z =>
          pure (z.1.1, (z.1.2, z.2))))
    (fun mSt p => MonAMuRel P mSt p.1 p.2)
    (fun t s1 s2 hI => by
      rcases t with n | gq
      · simp only [QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply,
          StateT.run_monadLift, monadLift_self]
        exact Cpl_same ($ᵗ Fin (n + 1)) fun u _ => Cpl_pure ⟨rfl, hI⟩
      · exact hRelStep gq s1 s2.1 s2.2 hI)
    A.1.run (AuthM5MonAState.empty S secb) (AuthM5MuAState.empty S secb, ([], [], false))
    { mst_eq := rfl, forged_eq := rfl, valid := validAuthM5_empty S P secb,
      prin := fun _ h => (by cases h), send_lt := fun _ h => (by cases h),
      salt_lt := fun _ h => (by cases h), fresh_ge := fun _ _ => ⟨rfl, rfl⟩,
      ideal_map := fun _ h => (by cases h), salt_map := fun _ => rfl }
  exact hCpl (fun a => pure a.2.forgedA) (fun b => pure b.2.2.2.2) (fun a b h => by rw [h.2.forged_eq])

theorem prob_monA_eq_aeadMuIntCtxt (S : Setup) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    (𝒟[runAuthM5MonA S P A.1] {true}).toReal =
      AeadMuIntCtxt P (aeadMuIntReductionAuthM5_A S b A) := by
  unfold AeadMuIntCtxt
  rw [evalDist_monA_eq_aeadMuIntCtxtExp S P hP b A]

/-! ## Section 5: Telescoping `runAuthM5MonA` through `prfW` up to the all-random last hybrid -/

theorem aeadMuIntCtxt_monA_le_sum_prfW (S : Setup) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    (𝒟[runAuthM5MonA S P A.1] {true}).toReal ≤
      ∑ r ∈ Finset.range S.N_sess_tot,
        ((𝒟[prfW P true (aeadMuIntReductionAuthM5_A S b A) r] {true}).toReal -
         (𝒟[prfW P false (aeadMuIntReductionAuthM5_A S b A) r] {true}).toReal) +
      if 0 < S.N_sess_tot then
        gProb P false (fun r => r ≤ S.N_sess_tot - 1) unifTag (aeadMuIntReductionAuthM5_A S b A)
      else 0 := by
  set B := aeadMuIntReductionAuthM5_A S b A
  have hEq := prob_monA_eq_aeadMuIntCtxt S P hP b A
  rw [hEq]
  have hB : B.Bounded := aeadMuIntReductionAuthM5_A_bounded S b A
  have hQ : B.q_enc + B.q_dec = S.N_sess_tot := rfl
  rcases Nat.eq_zero_or_pos S.N_sess_tot with h0 | hPos
  · simp only [h0, Finset.range_zero, Finset.sum_empty, lt_irrefl, ↓reduceIte, add_zero]
    exact aeadMuIntCtxt_zero P B hB (hQ.trans h0)
  · simp only [hPos, ↓reduceIte]
    obtain ⟨n, hn⟩ : ∃ n, S.N_sess_tot = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hPos).symm⟩
    have hA : AeadMuIntCtxt P B ≤ gProb P false (fun _ => False) unifTag B :=
      aeadMuIntCtxt_le_gProb_allReal' P hP.toWellFormedPrimitivesδ B goodFirstMsgAD
        macAdGood_goodFirstMsgAD (fun _ h => h)
        (aeadMuIntReductionAuthM5_A_disciplined S P hP b A)
    have h0' : AeadMuIntCtxt P B ≤ (𝒟[prfW P true B 0] {true}).toReal := by
      rw [prfW_eq_gProb]
      exact hA.trans (gProb_unif_le_hmac P hP.toWellFormedPrimitivesδ B 0 (fun _ => False) (fun _ => by simp))
    have hStep : ∀ j, j < n →
        (𝒟[prfW P false B j] {true}).toReal ≤ (𝒟[prfW P true B (j + 1)] {true}).toReal := by
      intro j _
      rw [prfW_eq_gProb, prfW_eq_gProb, gProb_rf_eq_unif]
      exact gProb_unif_le_hmac P hP.toWellFormedPrimitivesδ B (j + 1) (fun r => r ≤ j)
        (fun r => Nat.lt_succ_iff.symm)
    have hTel := prf_telescope (fun j => (𝒟[prfW P true B j] {true}).toReal)
      (fun j => (𝒟[prfW P false B j] {true}).toReal) n hStep
    have hLast : (𝒟[prfW P false B n] {true}).toReal =
        gProb P false (fun r => r ≤ S.N_sess_tot - 1) unifTag B := by
      rw [prfW_eq_gProb, gProb_rf_eq_unif, hn, Nat.add_sub_cancel]
    rw [← hLast, hn]
    linarith

end Proofs.SignalPqxdh.Security

