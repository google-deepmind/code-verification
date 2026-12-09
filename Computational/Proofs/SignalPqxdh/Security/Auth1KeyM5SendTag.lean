/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5Mon -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.AuthPrfHmacHB -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5MkSend
import VCVio.EvalDist.Monad.Basic
import VCVio.OracleComp.EvalDist.Measure

/-!
# Audit M5: `PrfHmac` ideal-send tag switch (`runAuthM5MonB 0 → runAuthM5MonB S.N_send_tot`)

Switches the ideal-send AEAD tags in `runAuthM5MonB` from real `P.aeadEnc` tags to uniform 8-byte
tags across all `S.N_send_tot` send slots via `S.N_send_tot` single-query `PrfHmac` arms:

- `prfHmacSendTagArm S sIdx oa`: `OracleComp PrfHmacSimSpec Bool` using at most `1` `prfHmacSpec`
  query and at most `b.q_total * (S.N_dh * 26 + 18)` primitive queries.
- `evalDist_prfHmacSendTagArm_real`: real HMAC challenger reproduces `runAuthM5MonB sIdx`.
- `evalDist_prfHmacSendTagArm_ideal`: lazy RF challenger reproduces `runAuthM5MonB (sIdx + 1)`.
- `authM5_monB_to_unifSend_eq`: telescoping identity from `runAuthM5MonB 0` to
  `runAuthM5MonB S.N_send_tot` (`G4_unifSend`).

Also exports reusable `ValidAuthM5` and `cacheAuthAdvKeysM5` helpers for `AuthM5MonBState` and
`evalAuthM5MonBRecvSchedulePrim`.
-/

public section

set_option autoImplicit false

open scoped ENNReal BigOperators
open OracleSpec OracleComp MeasureTheory
open SignalPqxdh SignalPqxdh.Security
open SignalPqxdh.Security.AuthSubHops1to3
open SignalPqxdh.Security.FgGapDh hiding primQ embedUnif embedPrim

namespace Proofs.SignalPqxdh.Security

/-! ## Section 1: Reusable `PrimBaseSpec` & `PrfHmacSimSpec` helpers for `MonB` -/

/-- `PrimBaseSpec` version of `evalAuthM5MonBRecvSchedule` (uses ≤ 5 primitive queries). -/
@[expose] def evalAuthM5MonBRecvSchedulePrim {S : Setup} (bSt : AuthM5MonBState S)
    (p : PreparedAuthM5Recv S) :
    OracleComp PrimBaseSpec (AuthM5RecvScheduleRes S × List Bytes × Bool) :=
  let mst := { bSt.mst with hyb := p.hstDec }
  let st := p.hstDec.base
  match p.matchedSess? with
  | some s =>
    let drKey := s.drKey
    if p.sameEph then
      primQ (.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg) >>= fun sp? =>
      match sp? with
      | none =>
        pure ((none, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
          bSt.nonB2RootKeys, false)
      | some (_pqrStB, spqrSalt?) =>
        if sameSaltKey spqrSalt? s.spqrSalt? && p.ad == s.ad && p.msg.aeadCt == s.aeadCt then
          pure ((some (drKey, s.rk1, s.ck1_1, s.msgPlain),
              st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
            bSt.nonB2RootKeys, false)
        else
          pure ((none, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
            bSt.nonB2RootKeys, false)
    else
      embedUnif (evalIdealRootCache mst.idealRootCache s.sid p.dhRatchet) >>= fun ((_, ck1_0), irc') =>
      (primQ (.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg) >>= fun sp? =>
        match sp? with
        | none => pure false
        | some (_pqrStB, spqrSalt?) =>
          primQ (.chainKdfSeed ck1_0) >>= fun mkSeed =>
          primQ (.deriveMsgKeys mkSeed spqrSalt?) >>= fun mk =>
          primQ (.aeadDec mk p.ad p.msg.aeadCt) >>= fun dec =>
          pure dec.isSome) >>= fun fB =>
      pure ((none, st.roCache, st.rootRoCache, irc', mst.mkSaltCache),
        bSt.nonB2RootKeys, fB)
  | none =>
    embedUnif (AuthSubHops1to3.evalHkdfRoPure st.roCache p.secrets) >>= fun (drKey, roCache') =>
    embedUnif (AuthSubHops1to3.evalRootKdfRoPure st.rootRoCache drKey.rootKey p.dhRatchet) >>= fun ((rk1, ck1_0), rootRoCache') =>
    if p.isUncorruptedHonestSender then
      (if bSt.nonB2RootKeys.contains drKey.rootKey then pure false
        else
          primQ (.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg) >>= fun sp? =>
          match sp? with
          | none => pure false
          | some (_pqrStB, spqrSalt?) =>
            primQ (.chainKdfSeed ck1_0) >>= fun mkSeed =>
            primQ (.deriveMsgKeys mkSeed spqrSalt?) >>= fun mk =>
            primQ (.aeadDec mk p.ad p.msg.aeadCt) >>= fun dec =>
            pure dec.isSome) >>= fun fB =>
      pure ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
        bSt.nonB2RootKeys, fB)
    else
      let nonB2' := drKey.rootKey :: bSt.nonB2RootKeys
      primQ (.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg) >>= fun (sp? : Option (Bytes × Option Bytes)) =>
      match sp? with
      | none =>
        pure ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache), nonB2', false)
      | some (_pqrStB, spqrSalt?) =>
        primQ (.chainKdfSeed ck1_0) >>= fun (mkSeed : Bytes) =>
        primQ (.chainKdfNext ck1_0) >>= fun (ck1_1 : Bytes) =>
        primQ (.deriveMsgKeys mkSeed spqrSalt?) >>= fun (mk : MessageKeys) =>
        primQ (.aeadDec mk p.ad p.msg.aeadCt) >>= fun (dec? : Option Bytes) =>
        match dec? with
        | none =>
          pure ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache), nonB2', false)
        | some pt =>
          pure ((some (drKey, rk1, ck1_1, pt), roCache', rootRoCache',
              mst.idealRootCache, mst.mkSaltCache), nonB2', false)

theorem primBounded_evalAuthM5MonBRecvSchedulePrim {S : Setup} (bSt : AuthM5MonBState S)
    (p : PreparedAuthM5Recv S) :
    PrimBounded (evalAuthM5MonBRecvSchedulePrim bSt p) 5 := by
  unfold evalAuthM5MonBRecvSchedulePrim; dsimp only
  cases p.matchedSess? with
  | some s =>
    dsimp only
    cases p.sameEph
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine primBounded_bind_le 5 (primBounded_embedUnif _ 0) (fun x => ?_) (by omega)
      rcases x with ⟨⟨_, ck1_0⟩, _⟩; dsimp only
      refine primBounded_bind_le 0
        (primBounded_bind_le 3 (primBounded_primQ _) (fun sp? => ?_) (by omega) : PrimBounded _ 4)
        (fun _ => primBounded_pure') (by omega)
      cases sp? with
      | none => exact (primBounded_pure' : PrimBounded _ 0).mono (by omega)
      | some sp =>
        rcases sp with ⟨_, spqrSalt?⟩; dsimp only
        refine primBounded_bind_le 2 (primBounded_primQ _) (fun _ => ?_) (by omega)
        refine primBounded_bind_le 1 (primBounded_primQ _) (fun _ => ?_) (by omega)
        exact primBounded_bind_le 0 (primBounded_primQ _) (fun _ => primBounded_pure') (by omega)
    · simp only [↓reduceIte]
      refine primBounded_bind_le 4 (primBounded_primQ _) (fun sp? => ?_) (by omega)
      cases sp? with
      | none => exact primBounded_pure'
      | some sp => rcases sp with ⟨_, spqrSalt?⟩; dsimp only; split_ifs <;> exact primBounded_pure'
  | none =>
    dsimp only
    refine primBounded_bind_le 5 (primBounded_embedUnif _ 0) (fun x1 => ?_) (by omega)
    rcases x1 with ⟨drKey, _⟩; dsimp only
    refine primBounded_bind_le 5 (primBounded_embedUnif _ 0) (fun x2 => ?_) (by omega)
    rcases x2 with ⟨⟨_, ck1_0⟩, _⟩; dsimp only
    cases p.isUncorruptedHonestSender
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine primBounded_bind_le 4 (primBounded_primQ _) (fun sp? => ?_) (by omega)
      cases sp? with
      | none => exact primBounded_pure'
      | some sp =>
        rcases sp with ⟨_, spqrSalt?⟩; dsimp only
        refine primBounded_bind_le 3 (primBounded_primQ _) (fun _ => ?_) (by omega)
        refine primBounded_bind_le 2 (primBounded_primQ _) (fun _ => ?_) (by omega)
        refine primBounded_bind_le 1 (primBounded_primQ _) (fun _ => ?_) (by omega)
        refine primBounded_bind_le 0 (primBounded_primQ _) (fun dec? => ?_) (by omega)
        cases dec? <;> exact primBounded_pure'
    · simp only [↓reduceIte]
      refine primBounded_bind_le 0 (by
        cases bSt.nonB2RootKeys.contains drKey.rootKey
        · simp only [Bool.false_eq_true, ↓reduceIte]
          refine primBounded_bind_le 3 (primBounded_primQ _) (fun sp? => ?_) (by omega)
          cases sp? with
          | none => exact (primBounded_pure' : PrimBounded _ 0).mono (by omega)
          | some sp =>
            rcases sp with ⟨_, spqrSalt?⟩; dsimp only
            refine primBounded_bind_le 2 (primBounded_primQ _) (fun _ => ?_) (by omega)
            refine primBounded_bind_le 1 (primBounded_primQ _) (fun _ => ?_) (by omega)
            exact primBounded_bind_le 0 (primBounded_primQ _) (fun _ => primBounded_pure') (by omega)
        · simp only [↓reduceIte]
          exact (primBounded_pure' : PrimBounded _ 0).mono (by omega) : PrimBounded _ 4)
        (fun _ => primBounded_pure') (by omega)

theorem simulateQ_evalAuthM5MonBRecvSchedulePrim {S : Setup} (P : Primitives)
    (bSt : AuthM5MonBState S) (p : PreparedAuthM5Recv S)
    (hDH : p.dhRatchet = P.x25519 p.bEntry.spkSk p.msg.ephAPk)
    (hAd : p.ad = firstMsgAD p.msg.hdr.ikAPk p.kEntry.ikAPk p.msg.ephAPk p.msg.pqRatchetMsg)
    (hMatch : p.matchedSess? =
      p.hstDec.idealSessions.find?
        (matchIdealAuthHandshake P p.kEntry.ikAPk p.bEntry.spkPk p.opkPk? p.bEntry.pqspkPk p.msg.hdr))
    (hEph : p.sameEph =
      match p.matchedSess? with
      | some s => P.pow8 p.msg.ephAPk == P.pow8 s.ephAPk
      | none => false)
    (hHon : p.isUncorruptedHonestSender =
      match findHonestPrincipal P p.hstDec.base.principals p.msg.hdr.ikAPk with
      | some (_, sEntry) => !sEntry.corrupted
      | none => false) :
    simulateQ (primBaseImpl P) (evalAuthM5MonBRecvSchedulePrim bSt p) =
      evalAuthM5MonBRecvSchedule P { bSt with mst := { bSt.mst with hyb := p.hstDec } }
        p.kEntry p.bEntry p.opkPk? p.secrets p.msg := by
  unfold evalAuthM5MonBRecvSchedulePrim evalAuthM5MonBRecvSchedule; dsimp only
  rw [← hMatch, ← hDH, ← hAd]
  cases hM : p.matchedSess? with
  | some s =>
    dsimp only
    rw [hM] at hEph; dsimp only at hEph; rw [hEph]
    cases hEq : (P.pow8 p.msg.ephAPk == P.pow8 s.ephAPk)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [simulateQ_bind, simulateQ_embedUnif]
      refine bind_congr fun ⟨⟨_, ck1_0⟩, irc'⟩ => ?_
      rw [simulateQ_bind, simulateQ_bind, simulateQ_primQ_spqrInitRecv_m5, pure_bind]
      cases P.spqrInitRecv s.drKey.pqrKey p.msg.pqRatchetMsg with
      | none => simp only [simulateQ_pure, pure_bind]
      | some sp =>
        rcases sp with ⟨_, spqrSalt?⟩; dsimp only
        rw [simulateQ_bind, simulateQ_primQ_chainKdfSeed_m5, pure_bind,
          simulateQ_bind, simulateQ_primQ_deriveMsgKeys_m5, pure_bind,
          simulateQ_bind, simulateQ_primQ_aeadDec_m5, pure_bind,
          simulateQ_pure, pure_bind, simulateQ_pure]
    · simp only [↓reduceIte]
      rw [simulateQ_bind, simulateQ_primQ_spqrInitRecv_m5, pure_bind]
      cases P.spqrInitRecv s.drKey.pqrKey p.msg.pqRatchetMsg with
      | none => simp only [simulateQ_pure]
      | some sp => rcases sp with ⟨_, spqrSalt?⟩; dsimp only; split_ifs <;> simp only [simulateQ_pure]
  | none =>
    rw [simulateQ_bind, simulateQ_embedUnif]
    simp only [evalHkdfOrRo, evalRootKdfOrRo, AuthSubHops1to3.evalHkdfRoPure,
      AuthSubHops1to3.evalRootKdfRoPure, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine bind_congr fun ⟨drKey, roCache'⟩ => ?_
    rw [simulateQ_bind, simulateQ_embedUnif]
    refine bind_congr fun ⟨⟨rk1, ck1_0⟩, rootRoCache'⟩ => ?_
    cases hFP : findHonestPrincipal P p.hstDec.base.principals p.msg.hdr.ikAPk with
    | none =>
      rw [hFP] at hHon; dsimp only at hHon; rw [hHon]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [simulateQ_bind, simulateQ_primQ_spqrInitRecv_m5, pure_bind]
      cases P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
      | none => simp only [simulateQ_pure]
      | some sp =>
        rcases sp with ⟨_, spqrSalt?⟩; dsimp only
        rw [simulateQ_bind, simulateQ_primQ_chainKdfSeed_m5, pure_bind,
          simulateQ_bind, simulateQ_primQ_chainKdfNext_m5, pure_bind,
          simulateQ_bind, simulateQ_primQ_deriveMsgKeys_m5, pure_bind,
          simulateQ_bind, simulateQ_primQ_aeadDec_m5, pure_bind]
        cases P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?) p.ad p.msg.aeadCt <;>
          simp only [simulateQ_pure]
    | some sP =>
      rw [hFP] at hHon; dsimp only at hHon; rw [hHon]
      cases hC : (!sP.2.corrupted)
      · simp only [hC, Bool.false_eq_true, ↓reduceIte]
        rw [simulateQ_bind, simulateQ_primQ_spqrInitRecv_m5, pure_bind]
        cases P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
        | none => simp only [simulateQ_pure]
        | some sp =>
          rcases sp with ⟨_, spqrSalt?⟩; dsimp only
          rw [simulateQ_bind, simulateQ_primQ_chainKdfSeed_m5, pure_bind,
            simulateQ_bind, simulateQ_primQ_chainKdfNext_m5, pure_bind,
            simulateQ_bind, simulateQ_primQ_deriveMsgKeys_m5, pure_bind,
            simulateQ_bind, simulateQ_primQ_aeadDec_m5, pure_bind]
          cases P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?) p.ad p.msg.aeadCt <;>
            simp only [simulateQ_pure]
      · simp only [hC, ↓reduceIte]
        rw [simulateQ_bind]
        cases hMem : bSt.nonB2RootKeys.contains drKey.rootKey
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [simulateQ_bind, simulateQ_primQ_spqrInitRecv_m5, pure_bind]
          cases hSp : P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
          | none => simp only [simulateQ_pure, pure_bind]
          | some sp =>
            rcases sp with ⟨_, spqrSalt?⟩; dsimp only
            rw [simulateQ_bind, simulateQ_primQ_chainKdfSeed_m5, pure_bind,
              simulateQ_bind, simulateQ_primQ_deriveMsgKeys_m5, pure_bind,
              simulateQ_bind, simulateQ_primQ_aeadDec_m5, pure_bind,
              simulateQ_pure, pure_bind, simulateQ_pure]
        · simp only [↓reduceIte, simulateQ_pure, pure_bind]

/-- Field-extraction lemma for `prepareAuthM5RecvOPKPure`. -/
theorem prepareAuthM5RecvOPKPure_fields {S : Setup} (checkAuth : Bool) (P : Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (msg : PreKeyMsg)
    (mst : AuthM5State S) {p : PreparedAuthM5Recv S}
    (hp : prepareAuthM5RecvOPKPure checkAuth P k j o msg mst = some p) :
    p.dhRatchet = P.x25519 p.bEntry.spkSk p.msg.ephAPk ∧
    p.ad = firstMsgAD p.msg.hdr.ikAPk p.kEntry.ikAPk p.msg.ephAPk p.msg.pqRatchetMsg ∧
    p.matchedSess? = p.hstDec.idealSessions.find?
      (matchIdealAuthHandshake P p.kEntry.ikAPk p.bEntry.spkPk p.opkPk? p.bEntry.pqspkPk p.msg.hdr) ∧
    p.sameEph = (match p.matchedSess? with | some s => P.pow8 p.msg.ephAPk == P.pow8 s.ephAPk | none => false) ∧
    p.isUncorruptedHonestSender = (match findHonestPrincipal P p.hstDec.base.principals p.msg.hdr.ikAPk with
      | some (_, sEntry) => !sEntry.corrupted | none => false) := by
  unfold prepareAuthM5RecvOPKPure at hp; dsimp only at hp
  split at hp; · cases hp
  split at hp; · cases hp
  split at hp; · cases hp
  split at hp; · cases hp
  rcases h1 : mst.hyb.base.principals.find? (fun (idx, _) => idx == k.val) with _ | ⟨_, kE⟩
  · rw [h1] at hp; cases hp
  rcases h2 : mst.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with _ | ⟨_, bE⟩
  · rw [h1, h2] at hp; cases hp
  rcases h3 : mst.hyb.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with _ | ⟨_, oE⟩
  · rw [h1, h2, h3] at hp; cases hp
  rw [h1, h2, h3] at hp; dsimp only at hp
  split at hp; · cases hp
  split at hp; · cases hp
  cases hK : P.kemDecaps bE.pqspkSk msg.hdr.kemCt with
  | none => rw [hK] at hp; cases hp
  | some ss =>
    rw [hK] at hp; injection hp with hp'; subst hp'
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Field-extraction lemma for `prepareAuthM5RecvNoOPKPure`. -/
theorem prepareAuthM5RecvNoOPKPure_fields {S : Setup} (checkAuth : Bool) (P : Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk) (msg : PreKeyMsg)
    (mst : AuthM5State S) {p : PreparedAuthM5Recv S}
    (hp : prepareAuthM5RecvNoOPKPure checkAuth P k j l msg mst = some p) :
    p.dhRatchet = P.x25519 p.bEntry.spkSk p.msg.ephAPk ∧
    p.ad = firstMsgAD p.msg.hdr.ikAPk p.kEntry.ikAPk p.msg.ephAPk p.msg.pqRatchetMsg ∧
    p.matchedSess? = p.hstDec.idealSessions.find?
      (matchIdealAuthHandshake P p.kEntry.ikAPk p.bEntry.spkPk p.opkPk? p.bEntry.pqspkPk p.msg.hdr) ∧
    p.sameEph = (match p.matchedSess? with | some s => P.pow8 p.msg.ephAPk == P.pow8 s.ephAPk | none => false) ∧
    p.isUncorruptedHonestSender = (match findHonestPrincipal P p.hstDec.base.principals p.msg.hdr.ikAPk with
      | some (_, sEntry) => !sEntry.corrupted | none => false) := by
  unfold prepareAuthM5RecvNoOPKPure at hp; dsimp only at hp
  split at hp; · cases hp
  split at hp; · cases hp
  split at hp; · cases hp
  split at hp; · cases hp
  rcases h1 : mst.hyb.base.principals.find? (fun (idx, _) => idx == k.val) with _ | ⟨_, kE⟩
  · rw [h1] at hp; cases hp
  rcases h2 : mst.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with _ | ⟨_, bE⟩
  · rw [h1, h2] at hp; cases hp
  rw [h1, h2] at hp; dsimp only at hp
  split at hp; · cases hp
  cases hK : P.kemDecaps bE.pqspkSk msg.hdr.kemCt with
  | none => rw [hK] at hp; cases hp
  | some ss =>
    rw [hK] at hp; injection hp with hp'; subst hp'
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Cache `advKeys` pow8 projection on `AuthM5MonBState`. -/
@[expose] def cacheAuthAdvKeysMonB {S : Setup} (P : Primitives) (bSt : AuthM5MonBState S) :
    AuthM5MonBState S :=
  { bSt with mst := cacheAuthAdvKeysM5 P bSt.mst }

/-- Erase `IdealAuthSession.deriveMessageKeys` (unused in `MonB`) so `resample_macKey` applies. -/
@[expose] def eraseMkIdeal {S : Setup} (s : IdealAuthSession S) : IdealAuthSession S :=
  { s with deriveMessageKeys := { cipherKey := [], macKey := [], iv := [] } }

@[expose] def eraseMkM5 {S : Setup} (mst : AuthM5State S) : AuthM5State S :=
  { mst with hyb := { mst.hyb with idealSessions := mst.hyb.idealSessions.map eraseMkIdeal } }

@[expose] def eraseMkMonB {S : Setup} (bSt : AuthM5MonBState S) : AuthM5MonBState S :=
  { bSt with mst := eraseMkM5 bSt.mst }

private theorem find?_eraseMkIdeal {S : Setup} (P : Primitives)
    (ikBPk spkBPk : Bytes) (opkBPk? : Option Bytes) (pqspkBPk : Bytes) (hdr : HandshakeHdr)
    (l : List (IdealAuthSession S)) :
    (l.map eraseMkIdeal).find? (matchIdealAuthHandshake P ikBPk spkBPk opkBPk? pqspkBPk hdr) =
      (l.find? (matchIdealAuthHandshake P ikBPk spkBPk opkBPk? pqspkBPk hdr)).map eraseMkIdeal := by
  induction l with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.map_cons, List.find?_cons]
    have hEq : matchIdealAuthHandshake P ikBPk spkBPk opkBPk? pqspkBPk hdr (eraseMkIdeal s) =
        matchIdealAuthHandshake P ikBPk spkBPk opkBPk? pqspkBPk hdr s := rfl
    rw [hEq]
    cases matchIdealAuthHandshake P ikBPk spkBPk opkBPk? pqspkBPk hdr s
    · exact ih
    · rfl

private theorem finishAuthM5Send_cache_erase {S : Setup} (P : Primitives)
    (sid : SessionId S) (uE : PrincipalEntry) (pp : Option (Nat × PrincipalEntry))
    (isF isId : Bool) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (ek ekP ss ct eph ephP : Bytes) (sH oH pH : Bool)
    (dk : DRKey) (rk ck ms cn : Bytes) (sq : Option Bytes) (pq : Bytes)
    (mk : MessageKeys) (ad act mp : Bytes)
    (rc : List (Bytes × DRKey)) (rrc : List ((Bytes × Bytes) × (Bytes × Bytes)))
    (mst : AuthM5State S) :
    finishAuthM5Send P sid uE pp isF isId bundle m0 m1 ek ekP ss ct eph ephP sH oH pH
      dk rk ck ms cn sq pq mk ad act mp rc rrc (cacheAuthAdvKeysM5 P mst) =
    Prod.map id (cacheAuthAdvKeysM5 P)
      (finishAuthM5Send P sid uE pp isF isId bundle m0 m1 ek ekP ss ct eph ephP sH oH pH
        dk rk ck ms cn sq pq mk ad act mp rc rrc mst) := by
  unfold finishAuthM5Send cacheAuthAdvKeysM5; dsimp only
  cases pp.isSome <;> rfl

private theorem finishAuthM5Send_eraseMk {S : Setup} (P : Primitives)
    (sid : SessionId S) (uE : PrincipalEntry) (pp : Option (Nat × PrincipalEntry))
    (isF isId : Bool) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (ek ekP ss ct eph ephP : Bytes) (sH oH pH : Bool)
    (dk : DRKey) (rk ck ms cn : Bytes) (sq : Option Bytes) (pq : Bytes)
    (mk mk' : MessageKeys) (ad act mp : Bytes)
    (rc : List (Bytes × DRKey)) (rrc : List ((Bytes × Bytes) × (Bytes × Bytes)))
    (mst : AuthM5State S) :
    Prod.map id eraseMkM5
      (finishAuthM5Send P sid uE pp isF isId bundle m0 m1 ek ekP ss ct eph ephP sH oH pH
        dk rk ck ms cn sq pq mk ad act mp rc rrc mst) =
    Prod.map id eraseMkM5
      (finishAuthM5Send P sid uE pp isF isId bundle m0 m1 ek ekP ss ct eph ephP sH oH pH
        dk rk ck ms cn sq pq mk' ad act mp rc rrc (eraseMkM5 mst)) := by
  unfold finishAuthM5Send eraseMkM5 eraseMkIdeal; dsimp only
  cases pp.isSome <;> cases isId <;> simp

private theorem validAuthM5_finishAuthM5Send_m5 {S : Setup} (P : Primitives)
    (sid : SessionId S) (hIs : IsSendSessionId S sid)
    (uE : PrincipalEntry) (pp : Option (Nat × PrincipalEntry))
    (isF isId : Bool) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (ek ekP ss ct eph ephP : Bytes) (sH oH pH : Bool)
    (dk : DRKey) (rk ck ms cn : Bytes) (sq : Option Bytes) (pq : Bytes)
    (mk : MessageKeys) (ad act mp : Bytes)
    (rc : List (Bytes × DRKey)) (rrc : List ((Bytes × Bytes) × (Bytes × Bytes)))
    (mst : AuthM5State S) (hV : ValidAuthM5 S P mst)
    (hFresh : mst.hyb.base.usedSendSessions.contains sid = false) :
    ValidAuthM5 S P
      (finishAuthM5Send P sid uE pp isF isId bundle m0 m1 ek ekP ss ct eph ephP sH oH pH
        dk rk ck ms cn sq pq mk ad act mp rc rrc mst).2 :=
  hV.finishSend sid hIs hFresh uE pp isF isId bundle m0 m1 ek ekP ss ct eph ephP sH oH pH
    dk rk ck ms cn sq pq mk ad act mp rc rrc

/-! ## Section 2: Single-slot `PrfHmac` send-tag arm (`prfHmacSendTagArm`) -/

/-- Completes a prepared M5 send inside `PrfHmacSimSpec`, querying the `PrfHmac` challenger once
    when `p.isIdealSend` and `sendCount == sIdx`, using uniform tags for `sendCount < sIdx`, and
    real `aeadEnc` tags for `sIdx < sendCount`. -/
@[expose] def finishSendTagChal {S : Setup} (sIdx : Nat) (p : PreparedAuthM5Send S)
    (bSt : AuthM5MonBState S) :
    OracleComp PrfHmacSimSpec (AuthResponse × AuthM5MonBState S) :=
  let mst := bSt.mst
  let nonB2' := if p.isIdealSend then bSt.nonB2RootKeys else p.drKey.rootKey :: bSt.nonB2RootKeys
  let mstPersisted : AuthM5State S :=
    { mst with hyb := { mst.hyb with base := { mst.hyb.base with
        roCache := p.roCache', rootRoCache := p.rootRoCache' } } }
  (if p.isIdealSend then do
      let ms ← prfHmacUnif sampleBytes32
      let cn ← prfHmacUnif sampleBytes32
      pure (ms, cn)
    else do
      let ms ← prfHmacPrimQ (.chainKdfSeed p.ck1_0)
      let cn ← prfHmacPrimQ (.chainKdfNext p.ck1_0)
      pure (ms, cn)) >>= fun (mkSeed, ck1_1) =>
  prfHmacPrimQ (.spqrInitSend p.drKey.pqrKey p.spqrCoins) >>= fun sp? =>
  match sp? with
  | none =>
    pure (.noneResp,
      { bSt with mst := mstPersisted, sendCount := bSt.sendCount + 1, nonB2RootKeys := nonB2' })
  | some (_pqrStA, spqrSalt?, pqRatchetMsg) =>
    let ad := firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg
    if p.isIdealSend then
      prfHmacUnif sampleMessageKeys80 >>= fun mk =>
      prfHmacPrimQ (.aeadEnc mk ad p.msgPlain) >>= fun ct0 =>
      (if bSt.sendCount < sIdx then do
          let t ← prfHmacUnif sampleBytes32
          pure (etmBody ct0 ++ t.take 8)
        else if bSt.sendCount == sIdx then do
          let t ← prfHmacEvalQ (aeadMacInput ad (etmBody ct0))
          pure (etmBody ct0 ++ t.take 8)
        else
          pure ct0) >>= fun aeadCt =>
      let r := finishAuthM5SendNoP p.sid p.uEntry p.peerPrincipal?
        p.isFreshPeer p.isIdealSend p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt
        p.ephASk p.ephAPk p.spkHon p.opkHon p.pqspkHon p.drKey p.rk1 p.ck1_0
        mkSeed ck1_1 spqrSalt? pqRatchetMsg mk ad aeadCt p.msgPlain
        p.roCache' p.rootRoCache' mst
      pure (r.1, { bSt with mst := r.2, sendCount := bSt.sendCount + 1, nonB2RootKeys := nonB2' })
    else
      prfHmacPrimQ (.deriveMsgKeys mkSeed spqrSalt?) >>= fun mk =>
      prfHmacPrimQ (.aeadEnc mk ad p.msgPlain) >>= fun aeadCt =>
      let r := finishAuthM5SendNoP p.sid p.uEntry p.peerPrincipal?
        p.isFreshPeer p.isIdealSend p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt
        p.ephASk p.ephAPk p.spkHon p.opkHon p.pqspkHon p.drKey p.rk1 p.ck1_0
        mkSeed ck1_1 spqrSalt? pqRatchetMsg mk ad aeadCt p.msgPlain
        p.roCache' p.rootRoCache' mst
      pure (r.1, { bSt with mst := r.2, sendCount := bSt.sendCount + 1, nonB2RootKeys := nonB2' })

/-- Step function for `prfHmacSendTagArm S sIdx`. -/
@[expose] def prfHmacSendTagStep (S : Setup) (sIdx : Nat) (q : AuthQuery S)
    (bSt : AuthM5MonBState S) :
    OracleComp PrfHmacSimSpec (AuthResponse × AuthM5MonBState S) := do
  match q with
  | .sendOPK u i bundle m0 m1 =>
    let bBump := { bSt with sendCount := bSt.sendCount + 1 }
    if bundle.opkB?.isNone then return (.noneResp, bBump)
    else
      match ← embedPrim (prepareAuthM5SendPrim false false S (.sendOPK u i) u bundle m0 m1 bSt.mst) with
      | none => return (.noneResp, bBump)
      | some p => finishSendTagChal sIdx p bSt
  | .sendNoOPK u i bundle m0 m1 =>
    let bBump := { bSt with sendCount := bSt.sendCount + 1 }
    if bundle.opkB?.isSome then return (.noneResp, bBump)
    else
      match ← embedPrim (prepareAuthM5SendPrim false false S (.sendNoOPK u i) u bundle m0 m1 bSt.mst) with
      | none => return (.noneResp, bBump)
      | some p => finishSendTagChal sIdx p bSt
  | .recvOPK k j o msg =>
    match ← embedPrim (prepareAuthM5RecvOPKPrim false S k j o msg bSt.mst) with
    | none => return (.noneResp, { bSt with recvCount := bSt.recvCount + 1 })
    | some p =>
      let (schedRes, nonB2', fB) ← embedPrim (evalAuthM5MonBRecvSchedulePrim bSt p)
      let (resp, mst') ← embedPrim (p.tag.finishPrim false schedRes)
      return (resp, {
        mst := mst', sendCount := bSt.sendCount, recvCount := bSt.recvCount + 1,
        nonB2RootKeys := nonB2', forgedBNoHit := bSt.forgedBNoHit || fB })
  | .recvNoOPK k j l msg =>
    match ← embedPrim (prepareAuthM5RecvNoOPKPrim false S k j l msg bSt.mst) with
    | none => return (.noneResp, { bSt with recvCount := bSt.recvCount + 1 })
    | some p =>
      let (schedRes, nonB2', fB) ← embedPrim (evalAuthM5MonBRecvSchedulePrim bSt p)
      let (resp, mst') ← embedPrim (p.tag.finishPrim false schedRes)
      return (resp, {
        mst := mst', sendCount := bSt.sendCount, recvCount := bSt.recvCount + 1,
        nonB2RootKeys := nonB2', forgedBNoHit := bSt.forgedBNoHit || fB })
  | .roRootQuery rk dh =>
    let (resp, mst') ← embedPrim (stepAuthM5OtherPrim false S (.roRootQuery rk dh) bSt.mst)
    return (resp, { bSt with mst := mst', nonB2RootKeys := rk :: bSt.nonB2RootKeys })
  | q_other =>
    let (resp, mst') ← embedPrim (stepAuthM5OtherPrim false S q_other bSt.mst)
    return (resp, { bSt with mst := mst' })

/-- Single-slot `PrfHmac` arm switching ideal send `sIdx` from real AEAD tag to uniform 8-byte tag. -/
@[expose] def prfHmacSendTagArm (S : Setup) (sIdx : Nat) (A : AuthAdversary S) :
    OracleComp PrfHmacSimSpec Bool := do
  let secb ← prfHmacUnif ($ᵗ Bool)
  let (_, finalSt) ← runWithChalStepM5 (prfHmacSendTagStep S sIdx) A.run (AuthM5MonBState.empty S secb)
  return finalSt.forgedBNoHit

/-- `ProbComp` execution of `prfHmacSendTagArm` against `PrfHmac` oracle bit `bit`. -/
@[expose] def prfHmacSendTagExp (bit : Bool) (S : Setup) (P : Primitives) (sIdx : Nat)
    (A : AuthAdversary S) : ProbComp Bool := do
  let k ← sampleBytes32
  let (z, _) ← (simulateQ (prfFullImpl P bit k) (prfHmacSendTagArm S sIdx A)).run []
  return z

/-! ## Section 3: Query bounds for `prfHmacSendTagArm` -/

private theorem isQueryBoundP_prfHmacPrimQ_prim (op : PrimQuery) :
    OracleComp.IsQueryBoundP (prfHmacPrimQ op) (fun q => isPrimQuery q = true) 1 :=
  isQueryBoundP_embedPrim_prim (primBounded_primQ op)

private theorem isQueryBoundP_prfHmacUnif_prim {α : Type} (mx : ProbComp α) :
    OracleComp.IsQueryBoundP (prfHmacUnif mx) (fun q => isPrimQuery q = true) 0 :=
  isQueryBoundP_embedPrim_prim (primBounded_embedUnif mx 0)

private theorem isQueryBoundP_prfHmacEvalQ_prim (x : Bytes) :
    OracleComp.IsQueryBoundP (prfHmacEvalQ x) (fun q => isPrimQuery q = true) 0 := by
  unfold prfHmacEvalQ
  rw [show liftM (OracleSpec.query (spec := PrfHmacSimSpec) (Sum.inr (.eval x))) =
      (liftM (OracleSpec.query (spec := PrfHmacSimSpec) (Sum.inr (.eval x))) >>= pure) by simp]
  rw [isQueryBoundP_query_bind_iff]
  refine ⟨Or.inl (by simp [isPrimQuery]), fun _ => ?_⟩
  simp only [isPrimQuery, Bool.false_eq_true, ↓reduceIte]
  exact isQueryBoundP_pure _ _ 0

private theorem isQueryBoundP_prfHmacEvalQ_right (x : Bytes) :
    OracleComp.IsQueryBoundP (prfHmacEvalQ x) (fun q => q.isRight = true) 1 := by
  unfold prfHmacEvalQ
  rw [show liftM (OracleSpec.query (spec := PrfHmacSimSpec) (Sum.inr (.eval x))) =
      (liftM (OracleSpec.query (spec := PrfHmacSimSpec) (Sum.inr (.eval x))) >>= pure) by simp]
  rw [isQueryBoundP_query_bind_iff]
  refine ⟨Or.inr (by omega), fun _ => ?_⟩
  simp only [Sum.isRight_inr, ↓reduceIte]
  exact isQueryBoundP_pure _ _ 0

private theorem isQueryBoundP_finishSendTagChal_prim {S : Setup} (sIdx : Nat)
    (p : PreparedAuthM5Send S) (bSt : AuthM5MonBState S) :
    OracleComp.IsQueryBoundP (finishSendTagChal sIdx p bSt)
      (fun q => isPrimQuery q = true) 5 := by
  unfold finishSendTagChal; dsimp only
  have h1 : OracleComp.IsQueryBoundP
      (if p.isIdealSend then do let ms ← prfHmacUnif sampleBytes32; let cn ← prfHmacUnif sampleBytes32; pure (ms, cn)
       else do let ms ← prfHmacPrimQ (.chainKdfSeed p.ck1_0); let cn ← prfHmacPrimQ (.chainKdfNext p.ck1_0); pure (ms, cn))
      (fun q => isPrimQuery q = true) 2 := by
    cases p.isIdealSend
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact (isQueryBoundP_bind (isQueryBoundP_prfHmacPrimQ_prim _) (fun _ _ =>
        isQueryBoundP_bind (isQueryBoundP_prfHmacPrimQ_prim _) (fun _ _ =>
          isQueryBoundP_pure _ _ 0))).mono (by omega)
    · simp only [↓reduceIte]
      exact (isQueryBoundP_bind (isQueryBoundP_prfHmacUnif_prim _) (fun _ _ =>
        isQueryBoundP_bind (isQueryBoundP_prfHmacUnif_prim _) (fun _ _ =>
          isQueryBoundP_pure _ _ 0))).mono (by omega)
  refine isQueryBoundP_bind_le 3 h1 (fun _ => ?_) (by omega)
  refine isQueryBoundP_bind_le 2 (isQueryBoundP_prfHmacPrimQ_prim _) (fun sp? => ?_) (by omega)
  cases sp? with
  | none => exact (isQueryBoundP_pure _ _ 0).mono (by omega)
  | some sp =>
    rcases sp with ⟨_, spqrSalt?, pqRatchetMsg⟩; dsimp only
    cases p.isIdealSend
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact (isQueryBoundP_bind (isQueryBoundP_prfHmacPrimQ_prim _) (fun _ _ =>
        isQueryBoundP_bind (isQueryBoundP_prfHmacPrimQ_prim _) (fun _ _ =>
          isQueryBoundP_pure _ _ 0))).mono (by omega)
    · simp only [↓reduceIte]
      refine isQueryBoundP_bind_le 2 (isQueryBoundP_prfHmacUnif_prim _) (fun _ => ?_) (by omega)
      refine isQueryBoundP_bind_le 1 (isQueryBoundP_prfHmacPrimQ_prim _) (fun ct0 => ?_) (by omega)
      have hTag : OracleComp.IsQueryBoundP
          (if bSt.sendCount < sIdx then do let t ← prfHmacUnif sampleBytes32; pure (etmBody ct0 ++ t.take 8)
           else if bSt.sendCount == sIdx then do
             let t ← prfHmacEvalQ (aeadMacInput (firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg) (etmBody ct0))
             pure (etmBody ct0 ++ t.take 8)
           else pure ct0) (fun q => isPrimQuery q = true) 0 := by
        split_ifs
        · exact (isQueryBoundP_bind (isQueryBoundP_prfHmacUnif_prim _) (fun _ _ => isQueryBoundP_pure _ _ 0)).mono (by omega)
        · exact (isQueryBoundP_bind (isQueryBoundP_prfHmacEvalQ_prim _) (fun _ _ => isQueryBoundP_pure _ _ 0)).mono (by omega)
        · exact isQueryBoundP_pure _ _ 0
      exact isQueryBoundP_bind_le 0 hTag (fun _ => isQueryBoundP_pure _ _ 0) (by omega)

private theorem isQueryBoundP_finishSendTagChal_right {S : Setup} (sIdx : Nat)
    (p : PreparedAuthM5Send S) (bSt : AuthM5MonBState S) :
    OracleComp.IsQueryBoundP (finishSendTagChal sIdx p bSt)
      (fun q => q.isRight = true) (if bSt.sendCount == sIdx then 1 else 0) := by
  unfold finishSendTagChal; dsimp only
  have h1 : OracleComp.IsQueryBoundP
      (if p.isIdealSend then do let ms ← prfHmacUnif sampleBytes32; let cn ← prfHmacUnif sampleBytes32; pure (ms, cn)
       else do let ms ← prfHmacPrimQ (.chainKdfSeed p.ck1_0); let cn ← prfHmacPrimQ (.chainKdfNext p.ck1_0); pure (ms, cn))
      (fun q => q.isRight = true) 0 := by
    cases p.isIdealSend
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact (isQueryBoundP_bind (isQueryBoundP_embedPrim_right _) (fun _ _ =>
        isQueryBoundP_bind (isQueryBoundP_embedPrim_right _) (fun _ _ =>
          isQueryBoundP_pure _ _ 0))).mono (by omega)
    · simp only [↓reduceIte]
      exact (isQueryBoundP_bind (isQueryBoundP_embedPrim_right _) (fun _ _ =>
        isQueryBoundP_bind (isQueryBoundP_embedPrim_right _) (fun _ _ =>
          isQueryBoundP_pure _ _ 0))).mono (by omega)
  refine isQueryBoundP_bind_le (if bSt.sendCount == sIdx then 1 else 0) h1 (fun _ => ?_) (by omega)
  refine isQueryBoundP_bind_le (if bSt.sendCount == sIdx then 1 else 0) (isQueryBoundP_embedPrim_right _) (fun sp? => ?_) (by omega)
  cases sp? with
  | none => exact (isQueryBoundP_pure _ _ 0).mono (Nat.zero_le _)
  | some sp =>
    rcases sp with ⟨_, spqrSalt?, pqRatchetMsg⟩; dsimp only
    cases p.isIdealSend
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact (isQueryBoundP_bind (isQueryBoundP_embedPrim_right _) (fun _ _ =>
        isQueryBoundP_bind (isQueryBoundP_embedPrim_right _) (fun _ _ =>
          isQueryBoundP_pure _ _ 0))).mono (Nat.zero_le _)
    · simp only [↓reduceIte]
      refine isQueryBoundP_bind_le (if bSt.sendCount == sIdx then 1 else 0) (isQueryBoundP_embedPrim_right _) (fun _ => ?_) (by omega)
      refine isQueryBoundP_bind_le (if bSt.sendCount == sIdx then 1 else 0) (isQueryBoundP_embedPrim_right _) (fun ct0 => ?_) (by omega)
      have hTag : OracleComp.IsQueryBoundP
          (if bSt.sendCount < sIdx then do let t ← prfHmacUnif sampleBytes32; pure (etmBody ct0 ++ t.take 8)
           else if bSt.sendCount == sIdx then do
             let t ← prfHmacEvalQ (aeadMacInput (firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg) (etmBody ct0))
             pure (etmBody ct0 ++ t.take 8)
           else pure ct0) (fun q => q.isRight = true) (if bSt.sendCount == sIdx then 1 else 0) := by
        by_cases hLt : bSt.sendCount < sIdx
        · simp only [hLt, ↓reduceIte]
          exact (isQueryBoundP_bind (isQueryBoundP_embedPrim_right _) (fun _ _ => isQueryBoundP_pure _ _ 0)).mono (Nat.zero_le _)
        · simp only [hLt, ↓reduceIte]
          cases hEq : (bSt.sendCount == sIdx)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact isQueryBoundP_pure _ _ 0
          · simp only [↓reduceIte]
            exact (isQueryBoundP_bind (isQueryBoundP_prfHmacEvalQ_right _) (fun _ _ => isQueryBoundP_pure _ _ 0)).mono (by omega)
      exact isQueryBoundP_bind_le 0 hTag (fun _ => isQueryBoundP_pure _ _ 0) (by omega)

private theorem finishSendTagChal_sendCount {S : Setup} (sIdx : Nat)
    (p : PreparedAuthM5Send S) (bSt : AuthM5MonBState S) :
    ∀ x ∈ support (finishSendTagChal sIdx p bSt), x.2.sendCount = bSt.sendCount + 1 := by
  intro x hx
  unfold finishSendTagChal at hx; dsimp only at hx
  rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨_, _, hx⟩
  rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨sp?, _, hx⟩
  cases sp? with
  | none => rw [mem_support_pure_iff] at hx; rw [hx]
  | some sp =>
    rcases sp with ⟨_, spqrSalt?, pqRatchetMsg⟩; dsimp only at hx
    cases hId : p.isIdealSend
    · simp only [hId, Bool.false_eq_true, ↓reduceIte] at hx
      rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨_, _, hx⟩
      rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨_, _, hx⟩
      rw [mem_support_pure_iff] at hx; rw [hx]
    · simp only [hId, ↓reduceIte] at hx
      rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨_, _, hx⟩
      rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨_, _, hx⟩
      rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨_, _, hx⟩
      rw [mem_support_pure_iff] at hx; rw [hx]

private theorem prfHmacSendTagStep_sendCount {S : Setup} (sIdx : Nat)
    (q : AuthQuery S) (bSt : AuthM5MonBState S) :
    ∀ x ∈ support (prfHmacSendTagStep S sIdx q bSt),
      x.2.sendCount = if isAuthSendQuery (.inr q) then bSt.sendCount + 1 else bSt.sendCount := by
  intro x hx
  unfold prfHmacSendTagStep at hx
  cases q with
  | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
    simp only [isAuthSendQuery, ↓reduceIte]; dsimp only at hx
    split_ifs at hx
    · rw [mem_support_pure_iff] at hx; rw [hx]
    · rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨p?, _, hx⟩
      cases p? with
      | none => rw [mem_support_pure_iff] at hx; rw [hx]
      | some p => exact finishSendTagChal_sendCount sIdx p bSt x hx
  | recvOPK k j o msg | recvNoOPK k j l msg =>
    simp only [isAuthSendQuery, ↓reduceIte]
    rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨p?, _, hx⟩
    cases p? with
    | none => rw [mem_support_pure_iff] at hx; rw [hx]
    | some p =>
      rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨_, _, hx⟩
      rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨_, _, hx⟩
      rw [mem_support_pure_iff] at hx; rw [hx]
  | roRootQuery _ _ | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
  | roQuery _ | revealDhSecrets =>
    simp only [isAuthSendQuery, ↓reduceIte]
    rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨_, _, hx⟩
    rw [mem_support_pure_iff] at hx; rw [hx]

private theorem isQueryBoundP_prfHmacSendTagStep_prim (S : Setup) (sIdx : Nat)
    (q : AuthQuery S) (bSt : AuthM5MonBState S) :
    OracleComp.IsQueryBoundP (prfHmacSendTagStep S sIdx q bSt)
      (fun q => isPrimQuery q = true) (S.N_dh * 26 + 18) := by
  unfold prfHmacSendTagStep
  cases q with
  | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
    dsimp only; split_ifs
    · exact (isQueryBoundP_pure _ _ 0).mono (Nat.zero_le _)
    · refine isQueryBoundP_bind_le 5
        (isQueryBoundP_embedPrim_prim (primBounded_prepareAuthM5SendPrim false false S _ u bundle m0 m1 bSt.mst))
        (fun p? => ?_) (by omega)
      cases p? with
      | none => exact (isQueryBoundP_pure _ _ 0).mono (Nat.zero_le _)
      | some p => exact isQueryBoundP_finishSendTagChal_prim sIdx p bSt
  | recvOPK k j o msg | recvNoOPK k j l msg =>
    dsimp only
    refine isQueryBoundP_bind_le (5 + S.N_dh * 12)
      (isQueryBoundP_embedPrim_prim (by
        first | exact primBounded_prepareAuthM5RecvOPKPrim false S k j o msg bSt.mst
              | exact primBounded_prepareAuthM5RecvNoOPKPrim false S k j l msg bSt.mst))
      (fun p? => ?_) (by omega)
    cases p? with
    | none => exact (isQueryBoundP_pure _ _ 0).mono (Nat.zero_le _)
    | some p =>
      exact (isQueryBoundP_bind (isQueryBoundP_embedPrim_prim (primBounded_evalAuthM5MonBRecvSchedulePrim bSt p))
        (fun res _ => isQueryBoundP_bind (isQueryBoundP_embedPrim_prim
            (primBounded_authM5RecvTag_finishPrim false p.tag res.1))
          (fun _ _ => isQueryBoundP_pure _ _ 0))).mono (by omega)
  | roRootQuery _ _ | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
  | roQuery _ | revealDhSecrets =>
    exact (isQueryBoundP_bind (isQueryBoundP_embedPrim_prim (primBounded_stepAuthM5OtherPrim false S _ bSt.mst))
      (fun _ _ => isQueryBoundP_pure _ _ 0)).mono (by omega)

theorem isQueryBoundP_prfHmacSendTagArm_right (S : Setup) (sIdx : Nat) (A : AuthAdversary S) :
    OracleComp.IsQueryBoundP (prfHmacSendTagArm S sIdx A)
      (fun q => q.isRight = true) 1 := by
  have hStepRight : ∀ (q : AuthQuery S) (st : AuthM5MonBState S),
      OracleComp.IsQueryBoundP (prfHmacSendTagStep S sIdx q st)
        (fun q => q.isRight = true) (if isAuthSendQuery (.inr q) && (st.sendCount == sIdx) then 1 else 0) := by
    intro q st; unfold prfHmacSendTagStep
    cases q with
    | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
      simp only [isAuthSendQuery, decide_true, Bool.true_and]
      split
      · exact (isQueryBoundP_pure _ _ 0).mono (Nat.zero_le _)
      · refine isQueryBoundP_bind_le (if (st.sendCount == sIdx) = true then 1 else 0)
          (isQueryBoundP_embedPrim_right _) (fun p? => ?_) (by omega)
        cases p? with
        | none => exact (isQueryBoundP_pure _ _ 0).mono (Nat.zero_le _)
        | some p => exact isQueryBoundP_finishSendTagChal_right sIdx p st
    | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ =>
      simp only [isAuthSendQuery]
      refine isQueryBoundP_bind_le 0 (isQueryBoundP_embedPrim_right _) (fun p? => ?_) (by omega)
      cases p? with
      | none => exact isQueryBoundP_pure _ _ 0
      | some _ =>
        exact (isQueryBoundP_bind (isQueryBoundP_embedPrim_right _) (fun _ _ =>
          isQueryBoundP_bind (isQueryBoundP_embedPrim_right _) (fun _ _ =>
            isQueryBoundP_pure _ _ 0))).mono (by omega)
    | roRootQuery _ _ | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
    | roQuery _ | revealDhSecrets =>
      simp only [isAuthSendQuery]
      exact (isQueryBoundP_bind (isQueryBoundP_embedPrim_right _) (fun _ _ =>
        isQueryBoundP_pure _ _ 0)).mono (by omega)
  unfold prfHmacSendTagArm
  refine isQueryBoundP_bind_le 1 (isQueryBoundP_embedPrim_right _) (fun secb => ?_) (by omega)
  have hRun := isQueryBoundP_runWithChalStepM5_once_plus_pred
    (prfHmacSendTagStep S sIdx) (fun _ => False) (fun st => decide (sIdx < st.sendCount))
    (fun _ _ h => False.elim h)
    (fun q st _ hF => by
      have hGt : sIdx < st.sendCount := of_decide_eq_true hF
      have hNe : (st.sendCount == sIdx) = false := beq_false_of_ne (by omega)
      refine ⟨by simpa [hNe] using hStepRight q st, fun x hx => decide_eq_true_eq.mpr (by
        have hC := prfHmacSendTagStep_sendCount sIdx q st x hx; split_ifs at hC <;> omega)⟩)
    (fun q st _ hU => by
      by_cases hSend : isAuthSendQuery (.inr q)
      · by_cases hEq : st.sendCount = sIdx
        · right
          refine ⟨by simpa [hSend, beq_iff_eq.mpr hEq] using hStepRight q st,
            fun x hx => decide_eq_true_eq.mpr (by
              have hC := prfHmacSendTagStep_sendCount sIdx q st x hx; simp only [hSend, ↓reduceIte] at hC; omega)⟩
        · left; simpa [beq_false_of_ne hEq] using hStepRight q st
      · left; simpa [hSend] using hStepRight q st)
    A.run 0 (by
      have hZ : ∀ (oa : OracleComp (unifSpec + authSpec S) Bool), OracleComp.IsQueryBoundP oa (fun _ => False) 0 := by
        intro oa; induction oa using OracleComp.inductionOn with
        | pure a => exact isQueryBoundP_pure _ a 0
        | query_bind q k ih =>
          rw [isQueryBoundP_query_bind_iff]
          exact ⟨Or.inl id, fun u => by simp only [↓reduceIte]; exact ih u⟩
      exact hZ A.run)
    (AuthM5MonBState.empty S secb)
  have hInit : decide (sIdx < (AuthM5MonBState.empty S secb).sendCount) = false := by simp [AuthM5MonBState.empty]
  rw [hInit] at hRun; simp only [Bool.false_eq_true, ↓reduceIte] at hRun
  exact (isQueryBoundP_bind hRun (fun _ _ => isQueryBoundP_pure _ _ 0)).mono (by omega)

theorem isQueryBoundP_prfHmacSendTagArm_prim (S : Setup) (b : QueryBudget) (sIdx : Nat)
    (A : BoundedAdv (AuthAdversary S) b) :
    OracleComp.IsQueryBoundP (prfHmacSendTagArm S sIdx A.1)
      (fun q => isPrimQuery q = true) (primQueryBudget S b) := by
  unfold prfHmacSendTagArm
  refine isQueryBoundP_bind_le (primQueryBudget S b) (isQueryBoundP_prfHmacUnif_prim _) (fun secb => ?_) (by omega)
  refine (isQueryBoundP_bind
    (isQueryBoundP_runWithChalStepM5_prim (prfHmacSendTagStep S sIdx) (S.N_dh * 26 + 18)
      (isQueryBoundP_prfHmacSendTagStep_prim S sIdx) A.1.run b.q_total A.2.2.2.2.2.1
      (AuthM5MonBState.empty S secb))
    (fun _ _ => isQueryBoundP_pure _ _ 0)).mono ?_
  have hB := primQueryBudget_ge_m5 S b
  omega

/-! ## Section 4: Pure simulation & exactness of `prfHmacSendTagArm` -/

/-- Pure send-completion helper parameterized by `unifCutoff` and optional HMAC override
    `kAt? = some (sIdx, k)` at `bSt.sendCount == sIdx`. -/
private def finishMonBSendTagPure {S : Setup} (P : Primitives) (unifCutoff : Nat)
    (kAt? : Option (Nat × Bytes)) (p : PreparedAuthM5Send S) (bSt : AuthM5MonBState S) :
    ProbComp (AuthResponse × AuthM5MonBState S) :=
  let nonB2' := if p.isIdealSend then bSt.nonB2RootKeys else p.drKey.rootKey :: bSt.nonB2RootKeys
  let mstPersisted : AuthM5State S :=
    { bSt.mst with hyb := { bSt.mst.hyb with base := { bSt.mst.hyb.base with
        roCache := p.roCache', rootRoCache := p.rootRoCache' } } }
  (if p.isIdealSend then do let ms ← sampleBytes32; let cn ← sampleBytes32; pure (ms, cn)
   else pure (P.chainKdfSeed p.ck1_0, P.chainKdfNext p.ck1_0)) >>= fun (mkSeed, ck1_1) =>
  match P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
  | none => pure (.noneResp,
      { bSt with mst := mstPersisted, sendCount := bSt.sendCount + 1, nonB2RootKeys := nonB2' })
  | some (_, spqrSalt?, pqRatchetMsg) =>
    let ad := firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg
    if p.isIdealSend then
      sampleMessageKeys80 >>= fun mk =>
      let ct0 := P.aeadEnc mk ad p.msgPlain
      (if bSt.sendCount < unifCutoff then do
          let t ← sampleBytes32; pure (etmBody ct0 ++ t.take 8)
        else match kAt? with
        | some (sIdx, k) =>
          if bSt.sendCount == sIdx then
            pure (etmBody ct0 ++ (hmacSha256Ref P k (aeadMacInput ad (etmBody ct0))).take 8)
          else pure ct0
        | none => pure ct0) >>= fun aeadCt =>
      let r := finishAuthM5Send P p.sid p.uEntry p.peerPrincipal?
        p.isFreshPeer p.isIdealSend p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt
        p.ephASk p.ephAPk p.spkHon p.opkHon p.pqspkHon p.drKey p.rk1 p.ck1_0
        mkSeed ck1_1 spqrSalt? pqRatchetMsg mk ad aeadCt p.msgPlain
        p.roCache' p.rootRoCache' bSt.mst
      pure (r.1, { bSt with mst := r.2, sendCount := bSt.sendCount + 1, nonB2RootKeys := nonB2' })
    else
      let mk := P.deriveMsgKeys mkSeed spqrSalt?
      let aeadCt := P.aeadEnc mk ad p.msgPlain
      let r := finishAuthM5Send P p.sid p.uEntry p.peerPrincipal?
        p.isFreshPeer p.isIdealSend p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt
        p.ephASk p.ephAPk p.spkHon p.opkHon p.pqspkHon p.drKey p.rk1 p.ck1_0
        mkSeed ck1_1 spqrSalt? pqRatchetMsg mk ad aeadCt p.msgPlain
        p.roCache' p.rootRoCache' bSt.mst
      pure (r.1, { bSt with mst := r.2, sendCount := bSt.sendCount + 1, nonB2RootKeys := nonB2' })

/-- Pure `ProbComp` step using `finishMonBSendTagPure` for send queries and `authM5MonBStep` otherwise. -/
private def monBSendTagPureStep (S : Setup) (P : Primitives) (unifCutoff : Nat)
    (kAt? : Option (Nat × Bytes)) (q : AuthQuery S) (bSt : AuthM5MonBState S) :
    ProbComp (AuthResponse × AuthM5MonBState S) :=
  match q with
  | .sendOPK u i bundle m0 m1 =>
    if bundle.opkB?.isNone then pure (.noneResp, { bSt with sendCount := bSt.sendCount + 1 })
    else
      prepareAuthM5SendPure false false P (.sendOPK u i) u bundle m0 m1 bSt.mst >>= fun p? =>
      match p? with
      | none => pure (.noneResp, { bSt with sendCount := bSt.sendCount + 1 })
      | some p => finishMonBSendTagPure P unifCutoff kAt? p bSt
  | .sendNoOPK u i bundle m0 m1 =>
    if bundle.opkB?.isSome then pure (.noneResp, { bSt with sendCount := bSt.sendCount + 1 })
    else
      prepareAuthM5SendPure false false P (.sendNoOPK u i) u bundle m0 m1 bSt.mst >>= fun p? =>
      match p? with
      | none => pure (.noneResp, { bSt with sendCount := bSt.sendCount + 1 })
      | some p => finishMonBSendTagPure P unifCutoff kAt? p bSt
  | q_rest => authM5MonBStep unifCutoff S P q_rest bSt

private theorem authM5MonBSendStep_eq_prep (unifCutoff : Nat) {S : Setup} (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (bSt : AuthM5MonBState S) :
    authM5MonBSendStep unifCutoff S P sid u bundle m0 m1 bSt =
    (prepareAuthM5SendPure false false P sid u bundle m0 m1 bSt.mst >>= fun p? =>
      match p? with
      | none => pure (.noneResp, { bSt with sendCount := bSt.sendCount + 1 })
      | some p => finishMonBSendTagPure P unifCutoff none p bSt) := by
  unfold prepareAuthM5SendPure authM5MonBSendStep finishMonBSendTagPure
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  by_cases h1 : (m0.length != m1.length) = true
  · simp only [h1, ↓reduceIte, pure_bind]
  simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte]
  by_cases h2 : bSt.mst.hyb.base.usedSendSessions.contains sid = true
  · simp only [h2, ↓reduceIte, pure_bind]
  simp only [Bool.eq_false_iff.mpr h2, Bool.false_eq_true, ↓reduceIte]
  cases bSt.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
  | none => simp only [pure_bind]
  | some pu =>
    dsimp only
    cases hFP : findHonestPrincipal P bSt.mst.hyb.base.principals bundle.ikB with
    | none =>
      dsimp only
      by_cases h3 : ((!false) && (m0 != m1)) = true
      · simp only [h3, ↓reduceIte, pure_bind]
      simp only [Bool.eq_false_iff.mpr h3, Bool.false_eq_true, ↓reduceIte]
      by_cases h4 : (!koskBundleOk P bSt.mst.hyb.base.principals bSt.mst.hyb.base.spkBundles
          bSt.mst.hyb.base.opkEntries bSt.mst.hyb.base.advKeys bundle) = true
      · simp only [h4, ↓reduceIte, pure_bind]
      simp only [Bool.eq_false_iff.mpr h4, Bool.false_eq_true, ↓reduceIte, bind_assoc]
      refine bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => ?_
      by_cases h5 : (!(P.sigVerify (resolveSigPk P bSt.mst.hyb.base.principals bundle.ikB)
          (encodeEC bundle.spkB) bundle.spkSig &&
          P.sigVerify (resolveSigPk P bSt.mst.hyb.base.principals bundle.ikB)
          (encodeKEM bundle.pqspkB) bundle.pqspkSig)) = true
      · simp only [h5, ↓reduceIte, pure_bind]
      simp only [Bool.eq_false_iff.mpr h5, Bool.false_eq_true, ↓reduceIte]
      cases P.kemEncaps bundle.pqspkB _ with
      | none => simp only [pure_bind]
      | some sc =>
        simp only [Option.isSome_none, Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
          sampleSendDrKeyPure, sampleSendRkPure, bind_assoc, pure_bind]
        refine bind_congr fun drP => bind_congr fun rkP => ?_
        cases P.spqrInitSend drP.1.pqrKey _ with
        | none => rfl
        | some sp => rcases sp with ⟨_, spqrSalt?, pqRatchetMsg⟩; rfl
    | some fp =>
      dsimp only
      by_cases h3 : ((!(!fp.2.corrupted)) && (m0 != m1)) = true
      · simp only [h3, ↓reduceIte, pure_bind]
      simp only [Bool.eq_false_iff.mpr h3, Bool.false_eq_true, ↓reduceIte]
      by_cases h4 : (!koskBundleOk P bSt.mst.hyb.base.principals bSt.mst.hyb.base.spkBundles
          bSt.mst.hyb.base.opkEntries bSt.mst.hyb.base.advKeys bundle) = true
      · simp only [h4, ↓reduceIte, pure_bind]
      simp only [Bool.eq_false_iff.mpr h4, Bool.false_eq_true, ↓reduceIte, bind_assoc]
      refine bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => ?_
      by_cases h5 : (!(P.sigVerify (resolveSigPk P bSt.mst.hyb.base.principals bundle.ikB)
          (encodeEC bundle.spkB) bundle.spkSig &&
          P.sigVerify (resolveSigPk P bSt.mst.hyb.base.principals bundle.ikB)
          (encodeKEM bundle.pqspkB) bundle.pqspkSig)) = true
      · simp only [h5, ↓reduceIte, pure_bind]
      simp only [Bool.eq_false_iff.mpr h5, Bool.false_eq_true, ↓reduceIte]
      cases P.kemEncaps bundle.pqspkB _ with
      | none => simp only [pure_bind]
      | some sc =>
        simp only [Option.isSome_some, Bool.true_and]
        by_cases hId : (!fp.2.corrupted ||
            (checkBundleSpkHonIdeal P bSt.mst.hyb.base.principals bSt.mst.hyb.base.spkBundles bundle &&
             (checkBundleProvenanceExact P bSt.mst.hyb.base.principals bSt.mst.hyb.base.spkBundles
               bSt.mst.hyb.base.opkEntries bundle).2.2)) = true
        · simp only [hId, ↓reduceIte, Bool.true_and, sampleSendDrKeyPure, sampleSendRkPure,
            bind_assoc, pure_bind]
          refine bind_congr fun dk => bind_congr fun r => bind_congr fun c =>
            bind_congr fun ms => bind_congr fun cn => ?_
          cases P.spqrInitSend dk.pqrKey _ with
          | none => rfl
          | some sp =>
            rcases sp with ⟨_, spqrSalt?, pqRatchetMsg⟩; dsimp only
            refine bind_congr fun mk => ?_
            by_cases hLt : bSt.sendCount < unifCutoff
            · simp only [hLt, decide_true, ↓reduceIte, bind_assoc, pure_bind]
            · simp only [hLt, decide_false, Bool.false_eq_true, ↓reduceIte, pure_bind]
        · have hIdF := Bool.eq_false_iff.mpr hId
          simp only [hIdF, Bool.false_eq_true, ↓reduceIte, Bool.false_and, sampleSendDrKeyPure,
            sampleSendRkPure, bind_assoc, pure_bind]
          refine bind_congr fun drP => bind_congr fun rkP => ?_
          cases P.spqrInitSend drP.1.pqrKey _ with
          | none => rfl
          | some sp => rcases sp with ⟨_, spqrSalt?, pqRatchetMsg⟩; rfl

private theorem monBSendTagPureStep_none_eq (unifCutoff : Nat) (S : Setup) (P : Primitives)
    (q : AuthQuery S) (bSt : AuthM5MonBState S) :
    monBSendTagPureStep S P unifCutoff none q bSt = authM5MonBStep unifCutoff S P q bSt := by
  cases q with
  | sendOPK u i bundle m0 m1 =>
    unfold monBSendTagPureStep authM5MonBStep; dsimp only
    cases bundle.opkB?.isNone
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact (authM5MonBSendStep_eq_prep unifCutoff P (.sendOPK u i) u bundle m0 m1 bSt).symm
    · rfl
  | sendNoOPK u i bundle m0 m1 =>
    unfold monBSendTagPureStep authM5MonBStep; dsimp only
    cases bundle.opkB?.isSome
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact (authM5MonBSendStep_eq_prep unifCutoff P (.sendNoOPK u i) u bundle m0 m1 bSt).symm
    · rfl
  | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ | initPrin _ | corruptIK _ | genSPK _ _
  | genOPK _ _ _ | registerKey _ | roQuery _ | roRootQuery _ _ | revealDhSecrets => rfl

private theorem authM5MonBStep_recvOPK_eq_prep (unifCutoff : Nat) {S : Setup} (P : Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (msg : PreKeyMsg)
    (bSt : AuthM5MonBState S) :
    authM5MonBStep unifCutoff S P (.recvOPK k j o msg) bSt =
    (match prepareAuthM5RecvOPKPure false P k j o msg bSt.mst with
    | none => pure (.noneResp, { bSt with recvCount := bSt.recvCount + 1 })
    | some p =>
      evalAuthM5MonBRecvSchedule P { bSt with mst := { bSt.mst with hyb := p.hstDec } }
        p.kEntry p.bEntry p.opkPk? p.secrets p.msg >>= fun (schedRes, nonB2', fB) =>
      let (resp, mst') := p.tag.finishPure false P schedRes
      pure (resp, { mst := mst', sendCount := bSt.sendCount, recvCount := bSt.recvCount + 1,
                    nonB2RootKeys := nonB2', forgedBNoHit := bSt.forgedBNoHit || fB })) := by
  unfold authM5MonBStep prepareAuthM5RecvOPKPure
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  by_cases h1 : (!(msg.hdr.spkId == UInt32.ofNat j.val && msg.hdr.pqspkId == UInt32.ofNat j.val &&
      msg.hdr.opkId? == some (UInt32.ofNat o.val) && msg.hdr.ikAPk.length == 32 &&
      msg.hdr.ekAPk.length == 32 && msg.ephAPk.length == 32)) = true
  · simp only [h1, ↓reduceIte]
  simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte]
  by_cases h2 : bSt.mst.hyb.base.usedRecvOPK.contains (k.val, j.val, o.val) = true
  · simp only [h2, ↓reduceIte]
  simp only [Bool.eq_false_iff.mpr h2, Bool.false_eq_true, ↓reduceIte]
  by_cases h3 : (!koskSenderOk P bSt.mst.hyb.base.principals bSt.mst.hyb.base.advKeys msg.hdr.ikAPk) = true
  · simp only [h3, ↓reduceIte]
  simp only [Bool.eq_false_iff.mpr h3, Bool.false_eq_true, ↓reduceIte]
  cases bSt.mst.hyb.base.principals.find? (fun (idx, _) => idx == k.val) with
  | none => rfl
  | some kP =>
    cases bSt.mst.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
    | none => rfl
    | some bP =>
      cases bSt.mst.hyb.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with
      | none => rfl
      | some oP =>
        dsimp only
        by_cases h4 : oP.2.consumed = true
        · simp only [h4, ↓reduceIte]
        simp only [Bool.eq_false_iff.mpr h4, Bool.false_eq_true, ↓reduceIte]
        by_cases h5 : (!(checkAndMarkKyberBaseKeySeen bSt.mst.hyb.base.seenKyberBaseKeys k.val
            msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk).1 ||
            !P.isCanonical msg.hdr.ekAPk || !P.isCanonical msg.ephAPk) = true
        · simp only [h5, ↓reduceIte]
        simp only [Bool.eq_false_iff.mpr h5, Bool.false_eq_true, ↓reduceIte]
        cases P.kemDecaps bP.2.pqspkSk msg.hdr.kemCt <;> rfl

private theorem authM5MonBStep_recvNoOPK_eq_prep (unifCutoff : Nat) {S : Setup} (P : Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk) (msg : PreKeyMsg)
    (bSt : AuthM5MonBState S) :
    authM5MonBStep unifCutoff S P (.recvNoOPK k j l msg) bSt =
    (match prepareAuthM5RecvNoOPKPure false P k j l msg bSt.mst with
    | none => pure (.noneResp, { bSt with recvCount := bSt.recvCount + 1 })
    | some p =>
      evalAuthM5MonBRecvSchedule P { bSt with mst := { bSt.mst with hyb := p.hstDec } }
        p.kEntry p.bEntry p.opkPk? p.secrets p.msg >>= fun (schedRes, nonB2', fB) =>
      let (resp, mst') := p.tag.finishPure false P schedRes
      pure (resp, { mst := mst', sendCount := bSt.sendCount, recvCount := bSt.recvCount + 1,
                    nonB2RootKeys := nonB2', forgedBNoHit := bSt.forgedBNoHit || fB })) := by
  unfold authM5MonBStep prepareAuthM5RecvNoOPKPure
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  by_cases h1 : (!(msg.hdr.spkId == UInt32.ofNat j.val && msg.hdr.pqspkId == UInt32.ofNat j.val &&
      msg.hdr.opkId? == none && msg.hdr.ikAPk.length == 32 &&
      msg.hdr.ekAPk.length == 32 && msg.ephAPk.length == 32)) = true
  · simp only [h1, ↓reduceIte]
  simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte]
  by_cases h2 : bSt.mst.hyb.base.usedRecvNoOPK.contains (k.val, j.val, l.val) = true
  · simp only [h2, ↓reduceIte]
  simp only [Bool.eq_false_iff.mpr h2, Bool.false_eq_true, ↓reduceIte]
  by_cases h3 : (!koskSenderOk P bSt.mst.hyb.base.principals bSt.mst.hyb.base.advKeys msg.hdr.ikAPk) = true
  · simp only [h3, ↓reduceIte]
  simp only [Bool.eq_false_iff.mpr h3, Bool.false_eq_true, ↓reduceIte]
  cases bSt.mst.hyb.base.principals.find? (fun (idx, _) => idx == k.val) with
  | none => rfl
  | some kP =>
    cases bSt.mst.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
    | none => rfl
    | some bP =>
      dsimp only
      by_cases h5 : (!(checkAndMarkKyberBaseKeySeen bSt.mst.hyb.base.seenKyberBaseKeys k.val
          msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk).1 ||
          !P.isCanonical msg.hdr.ekAPk || !P.isCanonical msg.ephAPk) = true
      · simp only [h5, ↓reduceIte]
      simp only [Bool.eq_false_iff.mpr h5, Bool.false_eq_true, ↓reduceIte]
      cases P.kemDecaps bP.2.pqspkSk msg.hdr.kemCt <;> rfl

private theorem monBSendTagPureStep_preserves_valid (S : Setup) (P : Primitives) (unifCutoff : Nat)
    (kAt? : Option (Nat × Bytes)) (q : AuthQuery S) (bSt : AuthM5MonBState S)
    (hV : ValidAuthM5 S P bSt.mst) :
    ∀ x ∈ support (monBSendTagPureStep S P unifCutoff kAt? q bSt), ValidAuthM5 S P x.2.mst := by
  have hSend : ∀ sid (_ : IsSendSessionId S sid) u bundle m0 m1,
      ∀ y ∈ support (prepareAuthM5SendPure false false P sid u bundle m0 m1 bSt.mst >>= fun p? =>
        match p? with
        | none => pure (AuthResponse.noneResp, { bSt with sendCount := bSt.sendCount + 1 })
        | some p => finishMonBSendTagPure P unifCutoff kAt? p bSt),
        ValidAuthM5 S P y.2.mst := by
    intro sid hIs u bundle m0 m1 y hy
    rw [MonadAttach.mem_support_bind] at hy; rcases hy with ⟨p?, hp?, hy⟩
    cases p? with
    | none => rw [mem_support_pure_iff] at hy; rw [hy]; exact hV
    | some p =>
      have ⟨hSid, hFresh⟩ := prepareAuthM5SendPure_notUsed false false P sid u bundle m0 m1 bSt.mst hp?
      rw [← hSid] at hFresh
      have hIsP : IsSendSessionId S p.sid := by rw [hSid]; exact hIs
      unfold finishMonBSendTagPure at hy; dsimp only at hy
      rw [MonadAttach.mem_support_bind] at hy; rcases hy with ⟨⟨ms, cn⟩, _, hy⟩
      cases hSp : P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
      | none =>
        rw [hSp, mem_support_pure_iff] at hy; rw [hy]
        exact ⟨hV.validEc, hV.sess_le, hV.ideal_le, hV.sentOPK_le, hV.sentNoOPK_le, hV.validKem⟩
      | some sp =>
        rw [hSp] at hy; dsimp only at hy
        cases hId : p.isIdealSend
        · simp only [hId, Bool.false_eq_true, ↓reduceIte, mem_support_pure_iff] at hy; rw [hy]
          exact validAuthM5_finishAuthM5Send_m5 P _ hIsP _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ bSt.mst hV hFresh
        · simp only [hId, ↓reduceIte, MonadAttach.mem_support_bind] at hy
          rcases hy with ⟨mk, _, _, _, hy⟩
          rw [mem_support_pure_iff] at hy; rw [hy]
          exact validAuthM5_finishAuthM5Send_m5 P _ hIsP _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ bSt.mst hV hFresh
  intro x hx
  cases q with
  | sendOPK u i bundle m0 m1 =>
    unfold monBSendTagPureStep at hx; dsimp only at hx
    split_ifs at hx
    · rw [mem_support_pure_iff] at hx; rw [hx]; exact hV
    · exact hSend (.sendOPK u i) trivial u bundle m0 m1 x hx
  | sendNoOPK u i bundle m0 m1 =>
    unfold monBSendTagPureStep at hx; dsimp only at hx
    split_ifs at hx
    · rw [mem_support_pure_iff] at hx; rw [hx]; exact hV
    · exact hSend (.sendNoOPK u i) trivial u bundle m0 m1 x hx
  | recvOPK k j o msg =>
    unfold monBSendTagPureStep at hx; dsimp only at hx
    rw [authM5MonBStep_recvOPK_eq_prep] at hx
    split at hx
    · rw [mem_support_pure_iff] at hx; rw [hx]; exact hV
    · rename_i p hP
      rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨⟨sr, _, _⟩, _, hx⟩
      rw [mem_support_pure_iff] at hx; rw [hx]
      have ⟨hT, hVp⟩ := prepareAuthM5RecvOPKPure_valid false P k j o msg bSt.mst hV hP
      exact authM5RecvTag_finishPure_preserves_valid false P p.tag sr (by rw [hT]; exact hVp)
  | recvNoOPK k j l msg =>
    unfold monBSendTagPureStep at hx; dsimp only at hx
    rw [authM5MonBStep_recvNoOPK_eq_prep] at hx
    split at hx
    · rw [mem_support_pure_iff] at hx; rw [hx]; exact hV
    · rename_i p hP
      rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨⟨sr, _, _⟩, _, hx⟩
      rw [mem_support_pure_iff] at hx; rw [hx]
      have ⟨hT, hVp⟩ := prepareAuthM5RecvNoOPKPure_valid false P k j l msg bSt.mst hV hP
      exact authM5RecvTag_finishPure_preserves_valid false P p.tag sr (by rw [hT]; exact hVp)
  | roRootQuery _ _ | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
  | roQuery _ | revealDhSecrets =>
    unfold monBSendTagPureStep authM5MonBStep at hx
    rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨r, hr, hx⟩
    rw [mem_support_pure_iff] at hx; rw [hx]
    exact authM5Step_other_preserves_valid .g4_fn false P _ bSt.mst ⟨id, id⟩ hV r hr

private theorem monBSendTagPureStep_sendCount (S : Setup) (P : Primitives) (unifCutoff : Nat)
    (kAt? : Option (Nat × Bytes)) (q : AuthQuery S) (bSt : AuthM5MonBState S) :
    ∀ x ∈ support (monBSendTagPureStep S P unifCutoff kAt? q bSt),
      x.2.sendCount = if isAuthSendQuery (.inr q) then bSt.sendCount + 1 else bSt.sendCount := by
  have hSend : ∀ sid u bundle m0 m1,
      ∀ y ∈ support (prepareAuthM5SendPure false false P sid u bundle m0 m1 bSt.mst >>= fun p? =>
        match p? with
        | none => pure (AuthResponse.noneResp, { bSt with sendCount := bSt.sendCount + 1 })
        | some p => finishMonBSendTagPure P unifCutoff kAt? p bSt),
        y.2.sendCount = bSt.sendCount + 1 := by
    intro sid u bundle m0 m1 y hy
    rw [MonadAttach.mem_support_bind] at hy; rcases hy with ⟨p?, _, hy⟩
    cases p? with
    | none => rw [mem_support_pure_iff] at hy; rw [hy]
    | some p =>
      unfold finishMonBSendTagPure at hy; dsimp only at hy
      rw [MonadAttach.mem_support_bind] at hy; rcases hy with ⟨_, _, hy⟩
      cases hSp : P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
      | none => rw [hSp, mem_support_pure_iff] at hy; rw [hy]
      | some _ =>
        rw [hSp] at hy; dsimp only at hy
        cases hId : p.isIdealSend
        · simp only [hId, Bool.false_eq_true, ↓reduceIte, mem_support_pure_iff] at hy; rw [hy]
        · simp only [hId, ↓reduceIte, MonadAttach.mem_support_bind] at hy
          rcases hy with ⟨_, _, _, _, hy⟩; rw [mem_support_pure_iff] at hy; rw [hy]
  intro x hx
  cases q with
  | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
    simp only [isAuthSendQuery, ↓reduceIte]
    unfold monBSendTagPureStep at hx; dsimp only at hx
    split_ifs at hx
    · rw [mem_support_pure_iff] at hx; rw [hx]
    · exact hSend _ u bundle m0 m1 x hx
  | recvOPK k j o msg | recvNoOPK k j l msg =>
    simp only [isAuthSendQuery, ↓reduceIte]
    unfold monBSendTagPureStep at hx; dsimp only at hx
    first | rw [authM5MonBStep_recvOPK_eq_prep] at hx | rw [authM5MonBStep_recvNoOPK_eq_prep] at hx
    split at hx
    · rw [mem_support_pure_iff] at hx; rw [hx]
    · rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨_, _, hx⟩
      rw [mem_support_pure_iff] at hx; rw [hx]
  | roRootQuery _ _ | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
  | roQuery _ | revealDhSecrets =>
    simp only [isAuthSendQuery, ↓reduceIte]
    unfold monBSendTagPureStep authM5MonBStep at hx
    rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨_, _, hx⟩
    rw [mem_support_pure_iff] at hx; rw [hx]

private theorem evalAuthM5MonBRecvSchedule_eraseMk {S : Setup} (P : Primitives)
    (bSt : AuthM5MonBState S) (kE : PrincipalEntry) (bE : SpkBundleEntry) (opkPk? : Option Bytes)
    (secrets : Bytes) (msg : PreKeyMsg) (hstDec : AuthHybridState S) :
    evalAuthM5MonBRecvSchedule P { eraseMkMonB bSt with mst := { (eraseMkMonB bSt).mst with
        hyb := { hstDec with idealSessions := hstDec.idealSessions.map eraseMkIdeal } } }
      kE bE opkPk? secrets msg =
    evalAuthM5MonBRecvSchedule P { bSt with mst := { bSt.mst with hyb := hstDec } }
      kE bE opkPk? secrets msg := by
  unfold evalAuthM5MonBRecvSchedule eraseMkMonB eraseMkM5; dsimp only
  rw [find?_eraseMkIdeal]
  cases hstDec.idealSessions.find? (matchIdealAuthHandshake P kE.ikAPk bE.spkPk opkPk? bE.pqspkPk msg.hdr) with
  | none => rfl
  | some s => rfl

private theorem eraseMkIdeal_idem {S : Setup} (s : IdealAuthSession S) :
    eraseMkIdeal (eraseMkIdeal s) = eraseMkIdeal s := rfl

private theorem monBSendTagPureStep_eraseMk (S : Setup) (P : Primitives) (unifCutoff : Nat)
    (kAt? : Option (Nat × Bytes)) (q : AuthQuery S) (bSt : AuthM5MonBState S) :
    Prod.map id eraseMkMonB <$> monBSendTagPureStep S P unifCutoff kAt? q (eraseMkMonB bSt) =
      Prod.map id eraseMkMonB <$> monBSendTagPureStep S P unifCutoff kAt? q bSt := by
  have hSend : ∀ sid u bundle m0 m1,
      Prod.map id eraseMkMonB <$>
        (prepareAuthM5SendPure false false P sid u bundle m0 m1 (eraseMkM5 bSt.mst) >>= fun p? =>
          match p? with
          | none => pure (AuthResponse.noneResp, { eraseMkMonB bSt with sendCount := bSt.sendCount + 1 })
          | some p => finishMonBSendTagPure P unifCutoff kAt? p (eraseMkMonB bSt)) =
      Prod.map id eraseMkMonB <$>
        (prepareAuthM5SendPure false false P sid u bundle m0 m1 bSt.mst >>= fun p? =>
          match p? with
          | none => pure (AuthResponse.noneResp, { bSt with sendCount := bSt.sendCount + 1 })
          | some p => finishMonBSendTagPure P unifCutoff kAt? p bSt) := by
    intro sid u bundle m0 m1
    have hPrepEq : prepareAuthM5SendPure false false P sid u bundle m0 m1 (eraseMkM5 bSt.mst) =
        prepareAuthM5SendPure false false P sid u bundle m0 m1 bSt.mst := rfl
    rw [hPrepEq, map_bind, map_bind]
    refine bind_congr fun p? => ?_
    cases p? with
    | none => simp [eraseMkMonB, eraseMkM5, eraseMkIdeal_idem]
    | some p =>
      unfold finishMonBSendTagPure; dsimp only [eraseMkMonB]
      rw [map_bind, map_bind]
      refine bind_congr fun ⟨mkSeed, ck1_1⟩ => ?_
      cases P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
      | none => simp [eraseMkMonB, eraseMkM5, eraseMkIdeal_idem]
      | some sp =>
        rcases sp with ⟨_, spqrSalt?, pqRatchetMsg⟩; dsimp only
        cases p.isIdealSend
        · simp only [Bool.false_eq_true, ↓reduceIte, map_pure]
          unfold finishAuthM5Send eraseMkMonB eraseMkM5
          cases p.peerPrincipal? <;> simp [eraseMkIdeal_idem]
        · simp only [↓reduceIte, map_bind]
          refine bind_congr fun mk => ?_
          refine bind_congr fun aeadCt => ?_
          rw [map_pure, map_pure]; unfold finishAuthM5Send eraseMkMonB eraseMkM5
          cases p.peerPrincipal? <;> simp [eraseMkIdeal_idem]
  cases q with
  | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
    unfold monBSendTagPureStep; dsimp only [eraseMkMonB]
    split
    · simp [eraseMkMonB, eraseMkM5, eraseMkIdeal_idem]
    · exact hSend _ u bundle m0 m1
  | recvOPK k j o msg =>
    unfold monBSendTagPureStep; dsimp only
    rw [authM5MonBStep_recvOPK_eq_prep, authM5MonBStep_recvOPK_eq_prep]
    let eraseP : PreparedAuthM5Recv S → PreparedAuthM5Recv S := fun p =>
      { p with
        matchedSess? := p.matchedSess?.map eraseMkIdeal
        hstDec := { p.hstDec with idealSessions := p.hstDec.idealSessions.map eraseMkIdeal }
        tag := p.tag.mapHst (fun h => { h with idealSessions := h.idealSessions.map eraseMkIdeal }) }
    have hPrep : prepareAuthM5RecvOPKPure false P k j o msg (eraseMkMonB bSt).mst =
        Option.map eraseP (prepareAuthM5RecvOPKPure false P k j o msg bSt.mst) := by
      unfold prepareAuthM5RecvOPKPure eraseMkMonB eraseMkM5; dsimp only
      repeat (split; · rfl)
      cases bSt.mst.hyb.base.principals.find? _ with | none => rfl | some _ =>
      cases bSt.mst.hyb.base.spkBundles.find? _ with | none => rfl | some bP =>
      cases bSt.mst.hyb.base.opkEntries.find? _ with | none => rfl | some _ =>
      dsimp only
      split
      · rfl
      split
      · rfl
      cases P.kemDecaps bP.2.pqspkSk msg.hdr.kemCt with | none => rfl | some _ =>
      dsimp only; rw [find?_eraseMkIdeal]
      cases bSt.mst.hyb.idealSessions.find? _ <;>
        simp only [Option.map_none, Option.map_some, eraseP, AuthM5RecvTag.mapHst, eraseMkIdeal]
    rw [hPrep]
    cases prepareAuthM5RecvOPKPure false P k j o msg bSt.mst with
    | none => simp [eraseMkMonB, eraseMkM5, eraseMkIdeal_idem]
    | some p =>
      dsimp only [Option.map_some, eraseP]
      rw [evalAuthM5MonBRecvSchedule_eraseMk, map_bind, map_bind]
      refine bind_congr fun ⟨⟨res?, _, _, _, _⟩, _, _⟩ => ?_
      rw [map_pure, map_pure]
      cases p.tag <;> (
        unfold AuthM5RecvTag.mapHst AuthM5RecvTag.finishPure finishAuthM5RecvOPK finishAuthM5RecvNoOPK
          eraseMkMonB eraseMkM5; dsimp only
        cases res? with
        | none => simp [eraseMkIdeal_idem]
        | some r =>
          rcases r with ⟨_, _, _, _⟩; dsimp only
          cases findHonestPrincipal P _ _ with
          | none => simp [eraseMkIdeal_idem]
          | some sp => cases hC : sp.2.corrupted <;> simp [hC, eraseMkIdeal_idem])
  | recvNoOPK k j l msg =>
    unfold monBSendTagPureStep; dsimp only
    rw [authM5MonBStep_recvNoOPK_eq_prep, authM5MonBStep_recvNoOPK_eq_prep]
    let eraseP : PreparedAuthM5Recv S → PreparedAuthM5Recv S := fun p =>
      { p with
        matchedSess? := p.matchedSess?.map eraseMkIdeal
        hstDec := { p.hstDec with idealSessions := p.hstDec.idealSessions.map eraseMkIdeal }
        tag := p.tag.mapHst (fun h => { h with idealSessions := h.idealSessions.map eraseMkIdeal }) }
    have hPrep : prepareAuthM5RecvNoOPKPure false P k j l msg (eraseMkMonB bSt).mst =
        Option.map eraseP (prepareAuthM5RecvNoOPKPure false P k j l msg bSt.mst) := by
      unfold prepareAuthM5RecvNoOPKPure eraseMkMonB eraseMkM5; dsimp only
      repeat (split; · rfl)
      cases bSt.mst.hyb.base.principals.find? _ with | none => rfl | some _ =>
      cases bSt.mst.hyb.base.spkBundles.find? _ with | none => rfl | some bP =>
      dsimp only
      split
      · rfl
      cases P.kemDecaps bP.2.pqspkSk msg.hdr.kemCt with | none => rfl | some _ =>
      dsimp only; rw [find?_eraseMkIdeal]
      cases bSt.mst.hyb.idealSessions.find? _ <;>
        simp only [Option.map_none, Option.map_some, eraseP, AuthM5RecvTag.mapHst, eraseMkIdeal]
    rw [hPrep]
    cases prepareAuthM5RecvNoOPKPure false P k j l msg bSt.mst with
    | none => simp [eraseMkMonB, eraseMkM5, eraseMkIdeal_idem]
    | some p =>
      dsimp only [Option.map_some, eraseP]
      rw [evalAuthM5MonBRecvSchedule_eraseMk, map_bind, map_bind]
      refine bind_congr fun ⟨⟨res?, _, _, _, _⟩, _, _⟩ => ?_
      rw [map_pure, map_pure]
      cases p.tag <;> (
        unfold AuthM5RecvTag.mapHst AuthM5RecvTag.finishPure finishAuthM5RecvOPK finishAuthM5RecvNoOPK
          eraseMkMonB eraseMkM5; dsimp only
        cases res? with
        | none => simp [eraseMkIdeal_idem]
        | some r =>
          rcases r with ⟨_, _, _, _⟩; dsimp only
          cases findHonestPrincipal P _ _ with
          | none => simp [eraseMkIdeal_idem]
          | some sp => cases hC : sp.2.corrupted <;> simp [hC, eraseMkIdeal_idem])
  | roRootQuery _ _ | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
  | roQuery _ | revealDhSecrets =>
    unfold monBSendTagPureStep authM5MonBStep authM5Step
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, eraseMkMonB, eraseMkM5,
      map_bind, bind_assoc, pure_bind, map_pure]
    refine bind_congr fun _ => by simp [Prod.map, eraseMkMonB, eraseMkM5, eraseMkIdeal_idem]

private theorem sim_prfFull_embedPrim {α : Type} (P : Primitives) (bit : Bool) (k : Bytes)
    (mx : OracleComp PrimBaseSpec α) (c : List (Bytes × Bytes)) :
    (simulateQ (prfFullImpl P bit k) (embedPrim mx)).run c =
      (·, c) <$> simulateQ (primBaseImpl P) mx :=
  simulateQ_embedPrim_run P (prfEvalImpl P bit k) mx c

private theorem sim_prfHmac_chainKdfSeed (P : Primitives) (bit : Bool) (k ck : Bytes)
    (c : List (Bytes × Bytes)) :
    (simulateQ (prfFullImpl P bit k) (prfHmacPrimQ (.chainKdfSeed ck))).run c =
      pure (P.chainKdfSeed ck, c) := by
  unfold prfHmacPrimQ; rw [sim_prfFull_embedPrim, simulateQ_primQ_chainKdfSeed_m5, map_pure]

private theorem sim_prfHmac_chainKdfNext (P : Primitives) (bit : Bool) (k ck : Bytes)
    (c : List (Bytes × Bytes)) :
    (simulateQ (prfFullImpl P bit k) (prfHmacPrimQ (.chainKdfNext ck))).run c =
      pure (P.chainKdfNext ck, c) := by
  unfold prfHmacPrimQ; rw [sim_prfFull_embedPrim, simulateQ_primQ_chainKdfNext_m5, map_pure]

private theorem sim_prfHmac_spqrInitSend (P : Primitives) (bit : Bool) (k pqrKey coins : Bytes)
    (c : List (Bytes × Bytes)) :
    (simulateQ (prfFullImpl P bit k) (prfHmacPrimQ (.spqrInitSend pqrKey coins))).run c =
      pure (P.spqrInitSend pqrKey coins, c) := by
  unfold prfHmacPrimQ; rw [sim_prfFull_embedPrim, simulateQ_primQ_spqrInitSend_m5, map_pure]

private theorem sim_prfHmac_deriveMsgKeys (P : Primitives) (bit : Bool) (k mkSeed : Bytes)
    (salt? : Option Bytes) (c : List (Bytes × Bytes)) :
    (simulateQ (prfFullImpl P bit k) (prfHmacPrimQ (.deriveMsgKeys mkSeed salt?))).run c =
      pure (P.deriveMsgKeys mkSeed salt?, c) := by
  unfold prfHmacPrimQ; rw [sim_prfFull_embedPrim, simulateQ_primQ_deriveMsgKeys_m5, map_pure]

private theorem sim_prfHmac_aeadEnc (P : Primitives) (bit : Bool) (k : Bytes)
    (mk : MessageKeys) (ad pt : Bytes) (c : List (Bytes × Bytes)) :
    (simulateQ (prfFullImpl P bit k) (prfHmacPrimQ (.aeadEnc mk ad pt))).run c =
      pure (P.aeadEnc mk ad pt, c) := by
  unfold prfHmacPrimQ; rw [sim_prfFull_embedPrim, simulateQ_primQ_aeadEnc_m5, map_pure]

private theorem sim_prfHmac_evalQ_true (P : Primitives) (k x : Bytes) (c : List (Bytes × Bytes)) :
    (simulateQ (prfFullImpl P true k) (prfHmacEvalQ x)).run c =
      pure (hmacSha256Ref P k x, c) := by
  unfold prfHmacEvalQ prfFullImpl prfEvalImpl
  simp [simulateQ_query]

private theorem sim_prfHmac_evalQ_false_nil (P : Primitives) (k x : Bytes) :
    (simulateQ (prfFullImpl P false k) (prfHmacEvalQ x)).run [] =
      sampleBytes32 >>= fun t => pure (t, [(x, t)]) := by
  unfold prfHmacEvalQ prfFullImpl prfEvalImpl
  simp [simulateQ_query]

private theorem authM5RecvTag_mapHst_hst {S : Setup} (f : AuthHybridState S → AuthHybridState S)
    (tag : AuthM5RecvTag S) : (tag.mapHst f).hstDec = f tag.hstDec := by
  cases tag <;> rfl

private theorem simulateQ_evalAuthM5MonBRecvSchedulePrim_cache {S : Setup} (P : Primitives)
    (bSt : AuthM5MonBState S) (p : PreparedAuthM5Recv S)
    (hDH : p.dhRatchet = P.x25519 p.bEntry.spkSk p.msg.ephAPk)
    (hAd : p.ad = firstMsgAD p.msg.hdr.ikAPk p.kEntry.ikAPk p.msg.ephAPk p.msg.pqRatchetMsg)
    (hMatch : p.matchedSess? =
      p.hstDec.idealSessions.find?
        (matchIdealAuthHandshake P p.kEntry.ikAPk p.bEntry.spkPk p.opkPk? p.bEntry.pqspkPk p.msg.hdr))
    (hEph : p.sameEph =
      match p.matchedSess? with
      | some s => P.pow8 p.msg.ephAPk == P.pow8 s.ephAPk
      | none => false)
    (hHon : p.isUncorruptedHonestSender =
      match findHonestPrincipal P p.hstDec.base.principals p.msg.hdr.ikAPk with
      | some (_, sEntry) => !sEntry.corrupted
      | none => false) :
    simulateQ (primBaseImpl P)
      (evalAuthM5MonBRecvSchedulePrim (cacheAuthAdvKeysMonB P bSt)
        { p with
          hstDec := { p.hstDec with base := { p.hstDec.base with
            advKeys := p.hstDec.base.advKeys.map (fun (_, pk) => (P.pow8 pk, pk)) } },
          tag := p.tag.mapHst (fun h => { h with base := { h.base with
            advKeys := h.base.advKeys.map (fun (_, pk) => (P.pow8 pk, pk)) } }) }) =
      evalAuthM5MonBRecvSchedule P { bSt with mst := { bSt.mst with hyb := p.hstDec } }
        p.kEntry p.bEntry p.opkPk? p.secrets p.msg :=
  simulateQ_evalAuthM5MonBRecvSchedulePrim P (cacheAuthAdvKeysMonB P bSt) _ hDH hAd hMatch hEph hHon

private theorem sim_prfHmac_ckPair (P : Primitives) (bit : Bool) (k : Bytes)
    {S : Setup} (p : PreparedAuthM5Send S) (c : List (Bytes × Bytes)) :
    (simulateQ (prfFullImpl P bit k)
      (if p.isIdealSend then do let ms ← prfHmacUnif sampleBytes32; let cn ← prfHmacUnif sampleBytes32; pure (ms, cn)
       else do let ms ← prfHmacPrimQ (.chainKdfSeed p.ck1_0); let cn ← prfHmacPrimQ (.chainKdfNext p.ck1_0); pure (ms, cn))).run c =
      (·, c) <$> (if p.isIdealSend then do let ms ← sampleBytes32; let cn ← sampleBytes32; pure (ms, cn)
       else pure (P.chainKdfSeed p.ck1_0, P.chainKdfNext p.ck1_0)) := by
  cases p.isIdealSend
  · simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_bind, StateT.run_bind]
    rw [sim_prfHmac_chainKdfSeed, pure_bind, sim_prfHmac_chainKdfNext, pure_bind]
    simp only [simulateQ_pure, StateT.run_pure, map_pure]
  · simp only [↓reduceIte, simulateQ_bind, StateT.run_bind, prfHmacUnif,
      sim_prfFull_embedPrim, simulateQ_embedUnif, bind_map_left, map_bind,
      simulateQ_pure, StateT.run_pure, map_pure]

private theorem sim_prfHmacSendTagStep_nonSend (S : Setup) (P : Primitives) (sIdx : Nat)
    (k : Bytes) (q : AuthQuery S) (hNS : ¬ isAuthSendQuery (.inr q))
    (bSt : AuthM5MonBState S) (c : List (Bytes × Bytes)) :
    (simulateQ (prfFullImpl P false k) (prfHmacSendTagStep S sIdx q bSt)).run c =
      (simulateQ (prfFullImpl P true k) (prfHmacSendTagStep S sIdx q bSt)).run c := by
  cases q with
  | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ => exact False.elim (hNS trivial)
  | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ =>
    unfold prfHmacSendTagStep
    simp only [simulateQ_bind, StateT.run_bind, sim_prfFull_embedPrim, bind_map_left]
    refine bind_congr fun p? => ?_
    cases p? with
    | none => simp
    | some _ =>
      simp only [simulateQ_bind, StateT.run_bind, sim_prfFull_embedPrim, bind_map_left]
      exact bind_congr fun _ => bind_congr fun _ => by simp
  | roRootQuery _ _ | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
  | roQuery _ | revealDhSecrets =>
    unfold prfHmacSendTagStep
    simp only [simulateQ_bind, StateT.run_bind, sim_prfFull_embedPrim, bind_map_left]
    exact bind_congr fun _ => by simp

private theorem simulateQ_prfHmacSendTagStep_real (S : Setup) (P : Primitives) (sIdx : Nat)
    (k : Bytes) (q : AuthQuery S) (bSt : AuthM5MonBState S)
    (hV : ValidAuthM5 S P bSt.mst) (c : List (Bytes × Bytes)) :
    (simulateQ (prfFullImpl P true k) (prfHmacSendTagStep S sIdx q (cacheAuthAdvKeysMonB P bSt))).run c =
      (fun x => ((x.1, cacheAuthAdvKeysMonB P x.2), c)) <$>
        monBSendTagPureStep S P sIdx (some (sIdx, k)) q bSt := by
  have hSend : ∀ sid u bundle m0 m1,
      (simulateQ (prfFullImpl P true k)
        (embedPrim (prepareAuthM5SendPrim false false S sid u bundle m0 m1 (cacheAuthAdvKeysM5 P bSt.mst)) >>= fun p? =>
          match p? with
          | none => pure (AuthResponse.noneResp, { cacheAuthAdvKeysMonB P bSt with sendCount := bSt.sendCount + 1 })
          | some p => finishSendTagChal sIdx p (cacheAuthAdvKeysMonB P bSt))).run c =
      (fun x => ((x.1, cacheAuthAdvKeysMonB P x.2), c)) <$>
        (prepareAuthM5SendPure false false P sid u bundle m0 m1 bSt.mst >>= fun p? =>
          match p? with
          | none => pure (AuthResponse.noneResp, { bSt with sendCount := bSt.sendCount + 1 })
          | some p => finishMonBSendTagPure P sIdx (some (sIdx, k)) p bSt) := by
    intro sid u bundle m0 m1
    rw [simulateQ_bind, StateT.run_bind, sim_prfFull_embedPrim,
      simulateQ_prepareAuthM5SendPrim false false S P sid u bundle m0 m1 (cacheAuthAdvKeysM5 P bSt.mst)
        ⟨hV.validEc, hV.sess_le, hV.ideal_le, hV.sentOPK_le, hV.sentNoOPK_le, hV.validKem⟩
        (validAdvKeysPow8_cacheAuthAdvKeysM5 P bSt.mst),
      prepareAuthM5SendPure_cache, bind_map_left, map_bind]
    refine bind_congr fun p? => ?_
    cases p? with
    | none => simp [cacheAuthAdvKeysMonB]
    | some p =>
      unfold finishSendTagChal finishMonBSendTagPure; dsimp only [cacheAuthAdvKeysMonB]
      rw [simulateQ_bind, StateT.run_bind, sim_prfHmac_ckPair, bind_map_left, map_bind]
      refine bind_congr fun ⟨mkSeed, ck1_1⟩ => ?_
      rw [simulateQ_bind, StateT.run_bind, sim_prfHmac_spqrInitSend, pure_bind]
      cases P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
      | none => simp [cacheAuthAdvKeysM5]
      | some sp =>
        rcases sp with ⟨_, spqrSalt?, pqRatchetMsg⟩; dsimp only
        cases p.isIdealSend
        · simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_bind, StateT.run_bind]
          rw [sim_prfHmac_deriveMsgKeys, pure_bind, sim_prfHmac_aeadEnc, pure_bind]
          simp only [simulateQ_pure, StateT.run_pure, map_pure,
            finishAuthM5SendNoP_eq P, finishAuthM5Send_cache_erase]
          rfl
        · simp only [↓reduceIte]
          rw [simulateQ_bind, StateT.run_bind, prfHmacUnif, sim_prfFull_embedPrim,
            simulateQ_embedUnif, bind_map_left, map_bind]
          refine bind_congr fun mk => ?_
          dsimp only
          rw [simulateQ_bind, StateT.run_bind, sim_prfHmac_aeadEnc, pure_bind]
          dsimp only
          by_cases hLt : bSt.sendCount < sIdx
          · simp only [hLt, ↓reduceIte, simulateQ_bind, StateT.run_bind, prfHmacUnif,
              sim_prfFull_embedPrim, simulateQ_embedUnif, bind_map_left, map_bind,
              simulateQ_pure, StateT.run_pure, map_pure,
              finishAuthM5SendNoP_eq P, finishAuthM5Send_cache_erase]
            rfl
          · simp only [hLt, ↓reduceIte]
            by_cases hEq : (bSt.sendCount == sIdx) = true
            · simp only [hEq, ↓reduceIte, simulateQ_bind, StateT.run_bind]
              rw [sim_prfHmac_evalQ_true, pure_bind]
              simp only [simulateQ_pure, StateT.run_pure, pure_bind, map_pure,
                finishAuthM5SendNoP_eq P, finishAuthM5Send_cache_erase]
              rfl
            · simp only [Bool.eq_false_iff.mpr hEq, Bool.false_eq_true, ↓reduceIte,
                simulateQ_pure, StateT.run_pure, pure_bind, map_pure,
                finishAuthM5SendNoP_eq P, finishAuthM5Send_cache_erase]
              rfl
  cases q with
  | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
    unfold prfHmacSendTagStep monBSendTagPureStep; dsimp only [cacheAuthAdvKeysMonB]
    split
    · simp
    · exact hSend _ u bundle m0 m1
  | recvOPK kId j o msg =>
    unfold prfHmacSendTagStep monBSendTagPureStep; dsimp only [cacheAuthAdvKeysMonB]
    rw [simulateQ_bind, StateT.run_bind, sim_prfFull_embedPrim,
      simulateQ_prepareAuthM5RecvOPKPrim false S P kId j o msg (cacheAuthAdvKeysM5 P bSt.mst)
        ⟨hV.validEc, hV.sess_le, hV.ideal_le, hV.sentOPK_le, hV.sentNoOPK_le, hV.validKem⟩
        (validAdvKeysPow8_cacheAuthAdvKeysM5 P bSt.mst),
      prepareAuthM5RecvOPKPure_cache, map_pure, pure_bind, authM5MonBStep_recvOPK_eq_prep]
    cases hP : prepareAuthM5RecvOPKPure false P kId j o msg bSt.mst with
    | none => simp
    | some p =>
      dsimp only [Option.map_some]
      have ⟨hT, hVp⟩ := prepareAuthM5RecvOPKPure_valid false P kId j o msg bSt.mst hV hP
      have ⟨hDH, hAd, hM, hEph, hHon⟩ := prepareAuthM5RecvOPKPure_fields false P kId j o msg bSt.mst hP
      have hSched := simulateQ_evalAuthM5MonBRecvSchedulePrim_cache P bSt p hDH hAd hM hEph hHon
      dsimp only [cacheAuthAdvKeysMonB] at hSched
      rw [simulateQ_bind, StateT.run_bind, sim_prfFull_embedPrim, hSched, bind_map_left, map_bind]
      refine bind_congr fun ⟨sr, nb, fB⟩ => ?_
      rw [simulateQ_bind, StateT.run_bind, sim_prfFull_embedPrim,
        simulateQ_authM5RecvTag_finishPrim false P _ sr
          (by rw [authM5RecvTag_mapHst_hst, hT]; exact hVp.principals_le)
          (by rw [authM5RecvTag_mapHst_hst, hT]; exact hVp.sentOPKEvents_le)
          (by rw [authM5RecvTag_mapHst_hst, hT]; exact hVp.sentNoOPKEvents_le),
        authM5RecvTag_finishPure_cache, map_pure, pure_bind, simulateQ_pure, StateT.run_pure, map_pure]
      rfl
  | recvNoOPK kId j l msg =>
    unfold prfHmacSendTagStep monBSendTagPureStep; dsimp only [cacheAuthAdvKeysMonB]
    rw [simulateQ_bind, StateT.run_bind, sim_prfFull_embedPrim,
      simulateQ_prepareAuthM5RecvNoOPKPrim false S P kId j l msg (cacheAuthAdvKeysM5 P bSt.mst)
        ⟨hV.validEc, hV.sess_le, hV.ideal_le, hV.sentOPK_le, hV.sentNoOPK_le, hV.validKem⟩
        (validAdvKeysPow8_cacheAuthAdvKeysM5 P bSt.mst),
      prepareAuthM5RecvNoOPKPure_cache, map_pure, pure_bind, authM5MonBStep_recvNoOPK_eq_prep]
    cases hP : prepareAuthM5RecvNoOPKPure false P kId j l msg bSt.mst with
    | none => simp
    | some p =>
      dsimp only [Option.map_some]
      have ⟨hT, hVp⟩ := prepareAuthM5RecvNoOPKPure_valid false P kId j l msg bSt.mst hV hP
      have ⟨hDH, hAd, hM, hEph, hHon⟩ := prepareAuthM5RecvNoOPKPure_fields false P kId j l msg bSt.mst hP
      have hSched := simulateQ_evalAuthM5MonBRecvSchedulePrim_cache P bSt p hDH hAd hM hEph hHon
      dsimp only [cacheAuthAdvKeysMonB] at hSched
      rw [simulateQ_bind, StateT.run_bind, sim_prfFull_embedPrim, hSched, bind_map_left, map_bind]
      refine bind_congr fun ⟨sr, nb, fB⟩ => ?_
      rw [simulateQ_bind, StateT.run_bind, sim_prfFull_embedPrim,
        simulateQ_authM5RecvTag_finishPrim false P _ sr
          (by rw [authM5RecvTag_mapHst_hst, hT]; exact hVp.principals_le)
          (by rw [authM5RecvTag_mapHst_hst, hT]; exact hVp.sentOPKEvents_le)
          (by rw [authM5RecvTag_mapHst_hst, hT]; exact hVp.sentNoOPKEvents_le),
        authM5RecvTag_finishPure_cache, map_pure, pure_bind, simulateQ_pure, StateT.run_pure, map_pure]
      rfl
  | roRootQuery _ _ | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
  | roQuery _ | revealDhSecrets =>
    unfold prfHmacSendTagStep monBSendTagPureStep authM5MonBStep; dsimp only [cacheAuthAdvKeysMonB]
    rw [simulateQ_bind, StateT.run_bind, sim_prfFull_embedPrim,
      simulateQ_stepAuthM5OtherPrim false P .g4_fn _ bSt.mst ⟨id, id⟩,
      bind_map_left, bind_map_left, map_bind]
    refine bind_congr fun _ => by simp

/-- Coupling relation for `prfHmacSendTagStep` under `bit = false` (lazy RF) vs `authM5MonBStep (sIdx + 1)`. -/
private def IdealTagCpl {S : Setup} (P : Primitives) (sIdx : Nat)
    (a : AuthM5MonBState S × List (Bytes × Bytes)) (b : AuthM5MonBState S) : Prop :=
  a.1 = cacheAuthAdvKeysMonB P b ∧ ValidAuthM5 S P b.mst ∧ (b.sendCount ≤ sIdx → a.2 = [])

private theorem cpl_of_map_eq {α β : Type} {mx : ProbComp α} {my : ProbComp β}
    {R : α → β → Prop} (f : β → α) (hEq : mx = f <$> my) (hR : ∀ y ∈ support my, R (f y) y) :
    ∀ (FL : α → ProbComp Bool) (FR : β → ProbComp Bool),
      (∀ a b, R a b → 𝒟[FL a] = 𝒟[FR b]) → 𝒟[mx >>= FL] = 𝒟[my >>= FR] := by
  intro FL FR hF
  rw [hEq, bind_map_left]
  exact OracleComp.evalDist_bind_congr_of_support my _ _ (fun y hy => hF (f y) y (hR y hy))

private theorem cpl_prfHmacSendTagStep_ideal (S : Setup) (P : Primitives) (sIdx : Nat)
    (k : Bytes) (q : AuthQuery S) (bSt : AuthM5MonBState S) (c : List (Bytes × Bytes))
    (hV : ValidAuthM5 S P bSt.mst) (hEmpty : bSt.sendCount ≤ sIdx → c = []) :
    ∀ (FL : AuthResponse × (AuthM5MonBState S × List (Bytes × Bytes)) → ProbComp Bool)
      (FR : AuthResponse × AuthM5MonBState S → ProbComp Bool),
      (∀ a b, a.1 = b.1 ∧ IdealTagCpl P sIdx a.2 b.2 → 𝒟[FL a] = 𝒟[FR b]) →
      𝒟[((simulateQ (prfFullImpl P false k) (prfHmacSendTagStep S sIdx q (cacheAuthAdvKeysMonB P bSt))).run c >>=
          fun z => pure (z.1.1, (z.1.2, z.2))) >>= FL] =
      𝒟[authM5MonBStep (sIdx + 1) S P q bSt >>= FR] := by
  intro FL FR hF
  rw [← monBSendTagPureStep_none_eq (sIdx + 1)]
  have hSend : ∀ sid (_ : IsSendSessionId S sid) u bundle m0 m1,
      𝒟[((simulateQ (prfFullImpl P false k)
        (embedPrim (prepareAuthM5SendPrim false false S sid u bundle m0 m1 (cacheAuthAdvKeysM5 P bSt.mst)) >>= fun p? =>
          match p? with
          | none => pure (AuthResponse.noneResp, { cacheAuthAdvKeysMonB P bSt with sendCount := bSt.sendCount + 1 })
          | some p => finishSendTagChal sIdx p (cacheAuthAdvKeysMonB P bSt))).run c >>=
          fun z => pure (z.1.1, (z.1.2, z.2))) >>= FL] =
      𝒟[(prepareAuthM5SendPure false false P sid u bundle m0 m1 bSt.mst >>= fun p? =>
        match p? with
        | none => pure (AuthResponse.noneResp, { bSt with sendCount := bSt.sendCount + 1 })
        | some p => finishMonBSendTagPure P (sIdx + 1) none p bSt) >>= FR] := by
    intro sid hIs u bundle m0 m1
    rw [simulateQ_bind, StateT.run_bind, sim_prfFull_embedPrim,
      simulateQ_prepareAuthM5SendPrim false false S P sid u bundle m0 m1 (cacheAuthAdvKeysM5 P bSt.mst)
        ⟨hV.validEc, hV.sess_le, hV.ideal_le, hV.sentOPK_le, hV.sentNoOPK_le, hV.validKem⟩
        (validAdvKeysPow8_cacheAuthAdvKeysM5 P bSt.mst),
      prepareAuthM5SendPure_cache, bind_map_left, bind_assoc, bind_assoc, bind_assoc]
    apply OracleComp.evalDist_bind_congr_of_support
    intro p? hp?
    cases p? with
    | none =>
      simp only [simulateQ_pure, StateT.run_pure, pure_bind]
      exact hF _ _ ⟨rfl, rfl, hV, fun hLe => hEmpty (by dsimp only at hLe; omega)⟩
    | some p =>
      have ⟨hSid, hFresh⟩ := prepareAuthM5SendPure_notUsed false false P sid u bundle m0 m1 bSt.mst hp?
      rw [← hSid] at hFresh
      have hIsP : IsSendSessionId S p.sid := by rw [hSid]; exact hIs
      unfold finishSendTagChal finishMonBSendTagPure; dsimp only [cacheAuthAdvKeysMonB]
      rw [simulateQ_bind, StateT.run_bind, sim_prfHmac_ckPair, bind_map_left, bind_assoc, bind_assoc]
      apply OracleComp.evalDist_bind_congr_of_support; intro ⟨mkSeed, ck1_1⟩ _
      rw [simulateQ_bind, StateT.run_bind, sim_prfHmac_spqrInitSend, pure_bind]
      cases P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
      | none =>
        simp only [simulateQ_pure, StateT.run_pure, pure_bind]
        exact hF _ _ ⟨rfl, rfl,
          ⟨hV.validEc, hV.sess_le, hV.ideal_le, hV.sentOPK_le, hV.sentNoOPK_le, hV.validKem⟩,
          fun hLe => hEmpty (by dsimp only at hLe; omega)⟩
      | some sp =>
        rcases sp with ⟨_, spqrSalt?, pqRatchetMsg⟩; dsimp only
        cases p.isIdealSend
        · simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_bind, StateT.run_bind]
          rw [sim_prfHmac_deriveMsgKeys, pure_bind, sim_prfHmac_aeadEnc, pure_bind]
          simp only [simulateQ_pure, StateT.run_pure,
            finishAuthM5SendNoP_eq P, finishAuthM5Send_cache_erase]
          exact hF _ _ ⟨rfl, rfl,
            validAuthM5_finishAuthM5Send_m5 P _ hIsP _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ bSt.mst hV hFresh,
            fun hLe => hEmpty (by dsimp only at hLe; omega)⟩
        · simp only [↓reduceIte, simulateQ_bind, StateT.run_bind, prfHmacUnif,
            sim_prfFull_embedPrim, simulateQ_embedUnif, bind_map_left, bind_assoc]
          apply OracleComp.evalDist_bind_congr_of_support; intro mk _
          rw [sim_prfHmac_aeadEnc, pure_bind]
          by_cases hLt : bSt.sendCount < sIdx
          · have hLtS : bSt.sendCount < sIdx + 1 := by omega
            simp only [hLt, hLtS, ↓reduceIte, simulateQ_bind, StateT.run_bind,
              sim_prfFull_embedPrim, simulateQ_embedUnif, bind_map_left, bind_assoc,
              simulateQ_pure, StateT.run_pure, pure_bind,
              finishAuthM5SendNoP_eq P, finishAuthM5Send_cache_erase]
            apply OracleComp.evalDist_bind_congr_of_support; intro t _
            exact hF _ _ ⟨rfl, rfl,
              validAuthM5_finishAuthM5Send_m5 P _ hIsP _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ bSt.mst hV hFresh,
              fun hLe => hEmpty (by dsimp only at hLe; omega)⟩
          · simp only [hLt, ↓reduceIte]
            by_cases hEq : (bSt.sendCount == sIdx) = true
            · have hEqN : bSt.sendCount = sIdx := beq_iff_eq.mp hEq
              have hLtS : bSt.sendCount < sIdx + 1 := by omega
              have hcNil : c = [] := hEmpty (by omega)
              subst hcNil
              simp only [hEq, hLtS, ↓reduceIte, simulateQ_bind, StateT.run_bind]
              rw [sim_prfHmac_evalQ_false_nil]
              simp only [bind_assoc, pure_bind, simulateQ_pure, StateT.run_pure,
                finishAuthM5SendNoP_eq P, finishAuthM5Send_cache_erase]
              apply OracleComp.evalDist_bind_congr_of_support; intro t _
              exact hF _ _ ⟨rfl, rfl,
                validAuthM5_finishAuthM5Send_m5 P _ hIsP _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ bSt.mst hV hFresh,
                fun hLe => absurd hLe (by dsimp only; omega)⟩
            · have hNe : bSt.sendCount ≠ sIdx := fun h => hEq (beq_iff_eq.mpr h)
              have hNLtS : ¬ (bSt.sendCount < sIdx + 1) := by omega
              simp only [Bool.eq_false_iff.mpr hEq, hNLtS, Bool.false_eq_true, ↓reduceIte,
                simulateQ_pure, StateT.run_pure, pure_bind,
                finishAuthM5SendNoP_eq P, finishAuthM5Send_cache_erase]
              exact hF _ _ ⟨rfl, rfl,
                validAuthM5_finishAuthM5Send_m5 P _ hIsP _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ bSt.mst hV hFresh,
                fun hLe => hEmpty (by dsimp only at hLe; omega)⟩
  by_cases hSendQ : isAuthSendQuery (.inr q)
  · cases q with
    | sendOPK u i bundle m0 m1 =>
      unfold prfHmacSendTagStep monBSendTagPureStep; dsimp only [cacheAuthAdvKeysMonB]
      split
      · simp only [simulateQ_pure, StateT.run_pure, pure_bind]
        exact hF _ _ ⟨rfl, rfl, hV, fun hLe => hEmpty (by dsimp only at hLe; omega)⟩
      · exact hSend (.sendOPK u i) trivial u bundle m0 m1
    | sendNoOPK u i bundle m0 m1 =>
      unfold prfHmacSendTagStep monBSendTagPureStep; dsimp only [cacheAuthAdvKeysMonB]
      split
      · simp only [simulateQ_pure, StateT.run_pure, pure_bind]
        exact hF _ _ ⟨rfl, rfl, hV, fun hLe => hEmpty (by dsimp only at hLe; omega)⟩
      · exact hSend (.sendNoOPK u i) trivial u bundle m0 m1
    | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ | roRootQuery _ _ | initPrin _ | corruptIK _
    | genSPK _ _ | genOPK _ _ _ | registerKey _ | roQuery _ | revealDhSecrets =>
      exact False.elim hSendQ
  · rw [sim_prfHmacSendTagStep_nonSend S P sIdx k q hSendQ (cacheAuthAdvKeysMonB P bSt) c,
      simulateQ_prfHmacSendTagStep_real S P sIdx k q bSt hV c]
    have hStepEq : monBSendTagPureStep S P sIdx (some (sIdx, k)) q bSt =
        monBSendTagPureStep S P (sIdx + 1) none q bSt := by
      cases q with
      | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ => exact False.elim (hSendQ trivial)
      | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ | roRootQuery _ _ | initPrin _ | corruptIK _
      | genSPK _ _ | genOPK _ _ _ | registerKey _ | roQuery _ | revealDhSecrets => rfl
    have hMapEq : ((fun x => ((x.1, cacheAuthAdvKeysMonB P x.2), c)) <$>
          monBSendTagPureStep S P sIdx (some (sIdx, k)) q bSt >>=
          fun z => pure (z.1.1, (z.1.2, z.2))) =
        (fun x => (x.1, (cacheAuthAdvKeysMonB P x.2, c))) <$>
          monBSendTagPureStep S P (sIdx + 1) none q bSt := by
      rw [hStepEq, bind_map_left, map_eq_bind_pure_comp]; rfl
    refine cpl_of_map_eq (fun x => (x.1, (cacheAuthAdvKeysMonB P x.2, c))) hMapEq (fun x hx => ?_) FL FR hF
    have hV' := monBSendTagPureStep_preserves_valid S P (sIdx + 1) none q bSt hV x hx
    have hSc := monBSendTagPureStep_sendCount S P (sIdx + 1) none q bSt x hx
    simp only [hSendQ, ↓reduceIte] at hSc
    exact ⟨rfl, rfl, hV', fun hLe => hEmpty (by rw [← hSc]; exact hLe)⟩

private theorem simulateQ_run_query_inl_st {ι σ α : Type} {spec : OracleSpec.{0, 0} ι}
    (impl : QueryImpl spec (StateT σ ProbComp)) (uq : ℕ)
    (mx : (unifSpec + spec).Range (.inl uq) → OracleComp (unifSpec + spec) α) (st : σ) :
    (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + impl)
      (liftM (OracleSpec.query (Sum.inl uq)) >>= mx)).run st =
      (($ᵗ Fin (uq + 1)) >>= fun u =>
        (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + impl)
          (mx u)).run st) := by
  simp only [simulateQ_bind, StateT.run_bind, simulateQ_query, QueryImpl.add_apply,
    OracleSpec.query_def, OracleQuery.cont_mk, OracleQuery.input_mk, id_map,
    QueryImpl.liftTarget_apply, StateT.run_monadLift, monadLift_self, QueryImpl.ofLift_apply,
    bind_assoc, pure_bind]; rfl

private theorem simulateQ_run_query_inr_st {ι σ α : Type} {spec : OracleSpec.{0, 0} ι}
    (impl : QueryImpl spec (StateT σ ProbComp)) (gq : ι)
    (mx : (unifSpec + spec).Range (.inr gq) → OracleComp (unifSpec + spec) α) (st : σ) :
    (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + impl)
      (liftM (OracleSpec.query (Sum.inr gq)) >>= mx)).run st =
      ((impl gq).run st >>= fun x =>
        (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + impl)
          (mx x.1)).run x.2) := by
  simp only [simulateQ_bind, StateT.run_bind, simulateQ_query, QueryImpl.add_apply,
    OracleSpec.query_def, OracleQuery.cont_mk, OracleQuery.input_mk, id_map]; rfl

private theorem simulateQ_cpl_ideal (S : Setup) (P : Primitives) (sIdx : Nat) (k : Bytes) :
    ∀ (oa : OracleComp (unifSpec + authSpec S) Bool)
      (st : AuthM5MonBState S) (c : List (Bytes × Bytes)),
      ValidAuthM5 S P st.mst → (st.sendCount ≤ sIdx → c = []) →
      𝒟[(simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5MonBState S × List (Bytes × Bytes)) ProbComp) +
          (fun gq => StateT.mk fun (s, cs) => do
            let ((r, s'), cs') ← (simulateQ (prfFullImpl P false k) (prfHmacSendTagStep S sIdx gq s)).run cs
            pure (r, (s', cs')))) oa).run (cacheAuthAdvKeysMonB P st, c) >>= fun x => pure x.2.1.forgedBNoHit] =
      𝒟[(simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5MonBState S) ProbComp) +
          (fun q => StateT.mk (authM5MonBStep (sIdx + 1) S P q))) oa).run st >>= fun x => pure x.2.forgedBNoHit] := by
  let implL : QueryImpl (authSpec S) (StateT (AuthM5MonBState S × List (Bytes × Bytes)) ProbComp) :=
    fun gq => StateT.mk fun (s, cs) => do
      let ((r, s'), cs') ← (simulateQ (prfFullImpl P false k) (prfHmacSendTagStep S sIdx gq s)).run cs
      pure (r, (s', cs'))
  let implR : QueryImpl (authSpec S) (StateT (AuthM5MonBState S) ProbComp) :=
    fun q => StateT.mk (authM5MonBStep (sIdx + 1) S P q)
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro st c _ _; simp [cacheAuthAdvKeysMonB]
  | query_bind q mx ih =>
    intro st c hV hEmpty
    rcases q with uq | gq
    · rw [simulateQ_run_query_inl_st implL, simulateQ_run_query_inl_st implR, bind_assoc, bind_assoc]
      exact OracleComp.evalDist_bind_congr_of_support _ _ _ (fun u _ => ih u st c hV hEmpty)
    · rw [simulateQ_run_query_inr_st implL, simulateQ_run_query_inr_st implR, bind_assoc, bind_assoc]
      exact cpl_prfHmacSendTagStep_ideal S P sIdx k gq st c hV hEmpty _ _
        (fun a b ⟨hR, hA1, hVb, hEc⟩ => by
          rcases a with ⟨ar, a1, a2⟩; dsimp only at hR hA1 hVb hEc
          rw [hR, hA1]; exact ih b.1 b.2 a2 hVb hEc)

private theorem finishMonBSendTagPure_some_eq_none_of_ne {S : Setup} (P : Primitives)
    (sIdx : Nat) (k : Bytes) (p : PreparedAuthM5Send S) (bSt : AuthM5MonBState S)
    (hNe : bSt.sendCount ≠ sIdx) :
    finishMonBSendTagPure P sIdx (some (sIdx, k)) p bSt =
      finishMonBSendTagPure P sIdx none p bSt := by
  have hBeq : (bSt.sendCount == sIdx) = false := beq_false_of_ne hNe
  unfold finishMonBSendTagPure; dsimp only
  refine bind_congr fun ⟨mkSeed, ck1_1⟩ => ?_
  cases P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
  | none => rfl
  | some sp =>
    rcases sp with ⟨_, spqrSalt?, pqRatchetMsg⟩; dsimp only
    cases p.isIdealSend
    · rfl
    · simp only [↓reduceIte]
      refine bind_congr fun mk => ?_
      by_cases hLt : bSt.sendCount < sIdx
      · simp only [hLt, ↓reduceIte]
      · simp only [hLt, hBeq, Bool.false_eq_true, ↓reduceIte]

private theorem finishMonBSendTagPure_at_eq_resample {S : Setup} (P : Primitives)
    (hWF : WellFormedPrimitivesδ P) (sIdx : Nat) (p : PreparedAuthM5Send S)
    (bSt : AuthM5MonBState S) (cont : AuthResponse × AuthM5MonBState S → ProbComp Bool)
    (hEq : bSt.sendCount = sIdx) :
    𝒟[sampleBytes32 >>= fun k =>
        (Prod.map id eraseMkMonB <$> finishMonBSendTagPure P sIdx (some (sIdx, k)) p bSt) >>= cont] =
    𝒟[(Prod.map id eraseMkMonB <$> finishMonBSendTagPure P sIdx none p bSt) >>= cont] := by
  have hNLt : ¬ (bSt.sendCount < sIdx) := by omega
  have hBeq : (bSt.sendCount == sIdx) = true := beq_iff_eq.mpr hEq
  unfold finishMonBSendTagPure
  simp only [bind_map_left, bind_assoc]
  rw [OracleComp.evalDist_bind_bind_swap sampleBytes32]
  apply OracleComp.evalDist_bind_congr_of_support; intro ⟨mkSeed, ck1_1⟩ _
  cases P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
  | none => exact OracleComp.evalDist_bind_const sampleBytes32 _
  | some sp =>
    rcases sp with ⟨_, spqrSalt?, pqRatchetMsg⟩; dsimp only
    cases p.isIdealSend
    · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
      exact OracleComp.evalDist_bind_const sampleBytes32 _
    · simp only [↓reduceIte, hNLt, hBeq, pure_bind, bind_assoc]
      let ad := firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg
      let H : MessageKeys → ProbComp Bool := fun mk =>
        let aeadCt := P.aeadEnc mk ad p.msgPlain
        let r := finishAuthM5Send P p.sid p.uEntry p.peerPrincipal?
          p.isFreshPeer true p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt
          p.ephASk p.ephAPk p.spkHon p.opkHon p.pqspkHon p.drKey p.rk1 p.ck1_0
          mkSeed ck1_1 spqrSalt? pqRatchetMsg mk ad aeadCt p.msgPlain
          p.roCache' p.rootRoCache' bSt.mst
        cont (Prod.map id eraseMkMonB (r.1,
          { bSt with mst := r.2, sendCount := bSt.sendCount + 1, nonB2RootKeys := bSt.nonB2RootKeys }))
      have hL : (sampleBytes32 >>= fun k => sampleMessageKeys80 >>= fun mk =>
          let ct0 := P.aeadEnc mk ad p.msgPlain
          let aeadCt := etmBody ct0 ++ (hmacSha256Ref P k (aeadMacInput ad (etmBody ct0))).take 8
          let r := finishAuthM5Send P p.sid p.uEntry p.peerPrincipal?
            p.isFreshPeer true p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt
            p.ephASk p.ephAPk p.spkHon p.opkHon p.pqspkHon p.drKey p.rk1 p.ck1_0
            mkSeed ck1_1 spqrSalt? pqRatchetMsg mk ad aeadCt p.msgPlain
            p.roCache' p.rootRoCache' bSt.mst
          cont (Prod.map id eraseMkMonB (r.1,
            { bSt with mst := r.2, sendCount := bSt.sendCount + 1, nonB2RootKeys := bSt.nonB2RootKeys }))) =
          (sampleBytes32 >>= fun k => sampleMessageKeys80 >>= fun mk => H { mk with macKey := k }) := by
        refine bind_congr fun k => bind_congr fun mk => ?_
        dsimp only [H]
        rw [← enc_eq P hWF mk k ad p.msgPlain]
        congr 1; apply Prod.ext
        · unfold finishAuthM5Send; cases p.peerPrincipal?.isSome <;> rfl
        · unfold finishAuthM5Send eraseMkMonB eraseMkM5 eraseMkIdeal
          cases p.peerPrincipal?.isSome <;> simp
      rw [hL]
      exact resample_macKey H

/-- Real HMAC branch of `prfHmacSendTagArm` equals `runAuthM5MonB sIdx`. -/
theorem evalDist_prfHmacSendTagArm_real (S : Setup) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (sIdx : Nat) (A : AuthAdversary S) :
    𝒟[prfHmacSendTagExp true S P sIdx A] = 𝒟[runAuthM5MonB sIdx S P A] := by
  have hWF := hP.toWellFormedPrimitivesδ
  unfold prfHmacSendTagExp prfHmacSendTagArm runAuthM5MonB
  have hStep1 : ∀ k : Bytes,
      ((simulateQ (prfFullImpl P true k)
        (prfHmacUnif ($ᵗ Bool) >>= fun secb =>
          runWithChalStepM5 (prfHmacSendTagStep S sIdx) A.run (AuthM5MonBState.empty S secb) >>= fun res =>
            pure res.2.forgedBNoHit)).run [] >>= fun z => pure z.1) =
      (($ᵗ Bool) >>= fun secb =>
        (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5MonBState S) ProbComp) +
          (fun q => StateT.mk (monBSendTagPureStep S P sIdx (some (sIdx, k)) q))) A.run).run
            (AuthM5MonBState.empty S secb) >>= fun x => pure x.2.forgedBNoHit) := by
    intro k
    rw [simulateQ_bind, StateT.run_bind, prfHmacUnif, prfFullImpl, simulateQ_embedPrim_run,
      simulateQ_embedUnif, bind_map_left, bind_assoc]
    refine bind_congr fun secb => ?_
    rw [simulateQ_bind, StateT.run_bind, simulateQ_runWithChalStepM5 P (prfEvalImpl P true k)
      (prfHmacSendTagStep S sIdx) A.run (AuthM5MonBState.empty S secb) []]
    simp only [bind_assoc, pure_bind, simulateQ_pure, StateT.run_pure]
    exact simulateQ_proj_inv_obs_m5
      (proj := fun st : AuthM5MonBState S => (cacheAuthAdvKeysMonB P st, ([] : List (Bytes × Bytes))))
      (Inv := fun st : AuthM5MonBState S => ValidAuthM5 S P st.mst)
      (impl1 := fun q => StateT.mk (monBSendTagPureStep S P sIdx (some (sIdx, k)) q))
      (impl2 := fun gq => StateT.mk fun (s, cs) => do
        let ((r, s'), cs') ← (simulateQ (prfFullImpl P true k) (prfHmacSendTagStep S sIdx gq s)).run cs
        pure (r, (s', cs')))
      (fun gq st hV => ⟨by
        simp only [StateT.run_mk]
        rw [simulateQ_prfHmacSendTagStep_real S P sIdx k gq st hV [], bind_map_left, map_eq_bind_pure_comp]
        rfl,
        monBSendTagPureStep_preserves_valid S P sIdx (some (sIdx, k)) gq st hV⟩)
      A.run (AuthM5MonBState.empty S secb)
      (validAuthM5_empty S P secb)
      (fun x => pure x.2.forgedBNoHit)
      (fun x => pure x.2.1.forgedBNoHit)
      (fun _ _ => rfl)
  conv_lhs => arg 1; arg 2; ext k; rw [hStep1 k]
  rw [OracleComp.evalDist_bind_bind_swap sampleBytes32 ($ᵗ Bool)]
  apply OracleComp.evalDist_bind_congr_of_support ($ᵗ Bool); intro secb _
  have hWrapL : ∀ k : Bytes,
      ((simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5MonBState S) ProbComp) +
          (fun q => StateT.mk (monBSendTagPureStep S P sIdx (some (sIdx, k)) q))) A.run).run
            (AuthM5MonBState.empty S secb) >>= fun x => pure x.2.forgedBNoHit) =
      ((simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5MonBState S) ProbComp) +
          (fun q => StateT.mk fun s => Prod.map id eraseMkMonB <$> monBSendTagPureStep S P sIdx (some (sIdx, k)) q s)) A.run).run
            (eraseMkMonB (AuthM5MonBState.empty S secb)) >>= fun x => pure x.2.forgedBNoHit) := fun k =>
    (simulateQ_proj_inv_obs_m5 (proj := eraseMkMonB) (Inv := fun _ => True)
      (impl1 := fun q => StateT.mk (monBSendTagPureStep S P sIdx (some (sIdx, k)) q))
      (impl2 := fun q => StateT.mk fun s => Prod.map id eraseMkMonB <$> monBSendTagPureStep S P sIdx (some (sIdx, k)) q s)
      (fun gq st _ => ⟨by
        simp only [StateT.run_mk]
        exact monBSendTagPureStep_eraseMk S P sIdx (some (sIdx, k)) gq st, fun _ _ => trivial⟩)
      A.run (AuthM5MonBState.empty S secb) trivial
      (fun x => pure x.2.forgedBNoHit) (fun x => pure x.2.forgedBNoHit) (fun _ _ => rfl)).symm
  have hWrapR :
      ((simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5MonBState S) ProbComp) +
          (fun q => StateT.mk (authM5MonBStep sIdx S P q))) A.run).run
            (AuthM5MonBState.empty S secb) >>= fun x => pure x.2.forgedBNoHit) =
      ((simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5MonBState S) ProbComp) +
          (fun q => StateT.mk fun s => Prod.map id eraseMkMonB <$> monBSendTagPureStep S P sIdx none q s)) A.run).run
            (eraseMkMonB (AuthM5MonBState.empty S secb)) >>= fun x => pure x.2.forgedBNoHit) :=
    (simulateQ_proj_inv_obs_m5 (proj := eraseMkMonB) (Inv := fun _ => True)
      (impl1 := fun q => StateT.mk (authM5MonBStep sIdx S P q))
      (impl2 := fun q => StateT.mk fun s => Prod.map id eraseMkMonB <$> monBSendTagPureStep S P sIdx none q s)
      (fun gq st _ => ⟨by
        simp only [StateT.run_mk]
        rw [← monBSendTagPureStep_none_eq sIdx]
        exact monBSendTagPureStep_eraseMk S P sIdx none gq st,
        fun _ _ => trivial⟩)
      A.run (AuthM5MonBState.empty S secb) trivial
      (fun x => pure x.2.forgedBNoHit) (fun x => pure x.2.forgedBNoHit) (fun _ _ => rfl)).symm
  have hStepNe : ∀ (k : Bytes) (gq : AuthQuery S) (st : AuthM5MonBState S), st.sendCount ≠ sIdx →
      monBSendTagPureStep S P sIdx (some (sIdx, k)) gq st =
        monBSendTagPureStep S P sIdx none gq st := by
    intro k gq st hNe
    cases gq with
    | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
      unfold monBSendTagPureStep; dsimp only
      split
      · rfl
      · refine bind_congr fun p? => ?_
        cases p? with
        | none => rfl
        | some p => exact finishMonBSendTagPure_some_eq_none_of_ne P sIdx k p st hNe
    | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ | initPrin _ | corruptIK _ | genSPK _ _
    | genOPK _ _ _ | registerKey _ | roQuery _ | roRootQuery _ _ | revealDhSecrets => rfl
  have hSendCntMap : ∀ (kAt? : Option (Nat × Bytes)) (gq : AuthQuery S) (st : AuthM5MonBState S),
      ∀ x ∈ support (Prod.map id eraseMkMonB <$> monBSendTagPureStep S P sIdx kAt? gq st),
        x.2.sendCount = if isAuthSendQuery (.inr gq) then st.sendCount + 1 else st.sendCount := by
    intro kAt? gq st x hx
    rw [support_map] at hx; rcases hx with ⟨y, hy, rfl⟩
    exact monBSendTagPureStep_sendCount S P sIdx kAt? gq st y hy
  conv_lhs => arg 1; arg 2; ext k; rw [hWrapL k]
  unfold pqxdhAuthM5MonBImpl
  rw [hWrapR]
  have hDefer := (evalDist_defer_once_m5 (D := sampleBytes32)
    (used := fun st : AuthM5MonBState S => decide (sIdx < st.sendCount))
    (Inv := fun _ => True)
    (eager := fun k q => StateT.mk fun s => Prod.map id eraseMkMonB <$> monBSendTagPureStep S P sIdx (some (sIdx, k)) q s)
    (lazy := fun q => StateT.mk fun s => Prod.map id eraseMkMonB <$> monBSendTagPureStep S P sIdx none q s)
    (fun k gq st _ hUsed => by
      have hGt : sIdx < st.sendCount := of_decide_eq_true hUsed
      have hNe : st.sendCount ≠ sIdx := by omega
      exact ⟨by simp only [StateT.run_mk]; rw [hStepNe k gq st hNe], fun x hx => ⟨trivial, decide_eq_true_eq.mpr (by
        have hC := hSendCntMap none gq st x hx; split_ifs at hC <;> omega)⟩⟩)
    (fun gq st _ hUnused => by
      have hLe : st.sendCount ≤ sIdx := Nat.not_lt.mp (of_decide_eq_false hUnused)
      by_cases hSend : isAuthSendQuery (.inr gq)
      · by_cases hEq : st.sendCount = sIdx
        · right
          refine ⟨fun cont => ?_,
            fun k x hx => ⟨trivial, decide_eq_true_eq.mpr (by
              have hC := hSendCntMap (some (sIdx, k)) gq st x hx; simp only [hSend, ↓reduceIte] at hC; omega)⟩,
            fun x hx => ⟨trivial, decide_eq_true_eq.mpr (by
              have hC := hSendCntMap none gq st x hx; simp only [hSend, ↓reduceIte] at hC; omega)⟩⟩
          cases gq with
          | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
            simp only [StateT.run_mk]; unfold monBSendTagPureStep; dsimp only
            split
            · simp only [map_pure]; exact OracleComp.evalDist_bind_const sampleBytes32 _
            · simp only [map_bind, bind_assoc]
              rw [OracleComp.evalDist_bind_bind_swap sampleBytes32]
              apply OracleComp.evalDist_bind_congr_of_support; intro p? _
              cases p? with
              | none => exact OracleComp.evalDist_bind_const sampleBytes32 _
              | some p => exact finishMonBSendTagPure_at_eq_resample P hWF sIdx p st cont hEq
          | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ | initPrin _ | corruptIK _ | genSPK _ _
          | genOPK _ _ _ | registerKey _ | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
            exact False.elim hSend
        · left
          exact ⟨fun k => by simp only [StateT.run_mk]; rw [hStepNe k gq st hEq],
            fun x hx => ⟨trivial, decide_eq_false (by
              have hC := hSendCntMap none gq st x hx; simp only [hSend, ↓reduceIte] at hC; omega)⟩⟩
      · left
        exact ⟨fun k => by
            simp only [StateT.run_mk]; congr 1
            cases gq with
            | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ => exact False.elim (hSend trivial)
            | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ | initPrin _ | corruptIK _ | genSPK _ _
            | genOPK _ _ _ | registerKey _ | roQuery _ | roRootQuery _ _ | revealDhSecrets => rfl,
          fun x hx => ⟨trivial, decide_eq_false (by
            have hC := hSendCntMap none gq st x hx; simp only [hSend, ↓reduceIte] at hC; omega)⟩⟩)
    A.run (fun x => pure x.2.forgedBNoHit)).2
  exact hDefer (eraseMkMonB (AuthM5MonBState.empty S secb)) trivial (by simp [eraseMkMonB, AuthM5MonBState.empty])

/-- Ideal lazy-RF branch of `prfHmacSendTagArm` equals `runAuthM5MonB (sIdx + 1)`. -/
theorem evalDist_prfHmacSendTagArm_ideal (S : Setup) (P : Primitives) (sIdx : Nat)
    (A : AuthAdversary S) :
    𝒟[prfHmacSendTagExp false S P sIdx A] = 𝒟[runAuthM5MonB (sIdx + 1) S P A] := by
  unfold prfHmacSendTagExp prfHmacSendTagArm runAuthM5MonB
  have hStep : ∀ k : Bytes,
      𝒟[(simulateQ (prfFullImpl P false k)
        (prfHmacUnif ($ᵗ Bool) >>= fun secb =>
          runWithChalStepM5 (prfHmacSendTagStep S sIdx) A.run (AuthM5MonBState.empty S secb) >>= fun res =>
            pure res.2.forgedBNoHit)).run [] >>= fun z => pure z.1] =
      𝒟[($ᵗ Bool) >>= fun secb =>
        (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5MonBState S) ProbComp) +
          (fun q => StateT.mk (authM5MonBStep (sIdx + 1) S P q))) A.run).run
            (AuthM5MonBState.empty S secb) >>= fun x => pure x.2.forgedBNoHit] := by
    intro k
    rw [simulateQ_bind, StateT.run_bind, prfHmacUnif, sim_prfFull_embedPrim,
      simulateQ_embedUnif, bind_map_left, bind_assoc]
    apply OracleComp.evalDist_bind_congr_of_support ($ᵗ Bool); intro secb _
    rw [simulateQ_bind, StateT.run_bind, prfFullImpl, simulateQ_runWithChalStepM5 P (prfEvalImpl P false k)
      (prfHmacSendTagStep S sIdx) A.run (AuthM5MonBState.empty S secb) []]
    simp only [bind_assoc, pure_bind, simulateQ_pure, StateT.run_pure]
    exact simulateQ_cpl_ideal S P sIdx k A.run (AuthM5MonBState.empty S secb) []
      (validAuthM5_empty S P secb) (fun _ => rfl)
  rw [OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ (fun k _ => hStep k)]
  exact OracleComp.evalDist_bind_const sampleBytes32 _

/-- **Telescoping identity (`runAuthM5MonB 0 → runAuthM5MonB S.N_send_tot`):**
    The difference in `forgedBNoHit` probability between real ideal-send AEAD tags (`unifCutoff = 0`)
    and uniform ideal-send AEAD tags (`unifCutoff = S.N_send_tot`, `G4_unifSend`) equals the exact
    sum over `sIdx < S.N_send_tot` of the `PrfHmac` distinguisher gaps of `prfHmacSendTagArm`. -/
theorem authM5_monB_to_unifSend_eq (S : Setup) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (A : AuthAdversary S) :
    (𝒟[runAuthM5MonB 0 S P A] {true}).toReal -
      (𝒟[runAuthM5MonB S.N_send_tot S P A] {true}).toReal =
    ∑ sIdx ∈ Finset.range S.N_send_tot,
      ((𝒟[prfHmacSendTagExp true S P sIdx A] {true}).toReal -
       (𝒟[prfHmacSendTagExp false S P sIdx A] {true}).toReal) := by
  have hTerm : ∀ sIdx,
      (𝒟[prfHmacSendTagExp true S P sIdx A] {true}).toReal -
        (𝒟[prfHmacSendTagExp false S P sIdx A] {true}).toReal =
      (𝒟[runAuthM5MonB sIdx S P A] {true}).toReal -
        (𝒟[runAuthM5MonB (sIdx + 1) S P A] {true}).toReal := by
    intro sIdx
    rw [evalDist_prfHmacSendTagArm_real S P hP sIdx A, evalDist_prfHmacSendTagArm_ideal S P sIdx A]
  simp_rw [hTerm]
  exact (sum_range_sub_eq_first_sub_last S.N_send_tot (fun i => (𝒟[runAuthM5MonB i S P A] {true}).toReal)).symm

end Proofs.SignalPqxdh.Security
