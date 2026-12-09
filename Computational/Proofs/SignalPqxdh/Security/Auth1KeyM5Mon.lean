/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5BadRootRecvC -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5G4ToG5 -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.AuthPrfHmacHB -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.CollisionsB
import VCVio.EvalDist.Monad.Basic
import VCVio.OracleComp.EvalDist.Measure

/-!
# Audit M5 `G3.8_send → G4_fn` Up-to-Bad Coupling & Branch A / B Monitors

Defines the lightweight Branch-A forgery monitor (`runAuthM5MonA`) and the `unifCutoff`-parameterised
Branch-B no-hit forgery monitor (`runAuthM5MonB unifCutoff`), and proves the 6-way simultaneous
up-to-bad coupling `authM5_g3_8_to_monA_monB_le`:

```
|authM5Adv .g3_8_send S P A.1 - authM5Adv .g4_fn S P A.1| ≤
  2 * N_spk_tot * N_id * GapDhWithSignReal P P.isValidDhTriple P.pow8 (fgAuth1KeyGapDhRecvAdv S b A) +
  2 * N_recv_tot * (q_roRoot + N_sess_tot) / 2^256 +
  2 * Pr[runAuthM5MonA S P A.1] +
  2 * Pr[runAuthM5MonB 0 S P A.1].
```
-/

public section

set_option autoImplicit false

open scoped ENNReal BigOperators
open MeasureTheory
open OracleSpec OracleComp
open SignalPqxdh SignalPqxdh.Security
open Proofs.SignalPqxdh.Security.FgGapDh

namespace Proofs.SignalPqxdh.Security

/-! ## Section 1: Branch-A monitor (`runAuthM5MonA`) and Branch-B monitor (`runAuthM5MonB`) -/

/-- State for the Branch-A forgery monitor (`.g4_fn` responses + passive `mkSaltCache` update on
    Case A2 + sticky `forgedA`). -/
structure AuthM5MonAState (S : Setup) where
  mst     : AuthM5State S
  forgedA : Bool := false

@[expose] def AuthM5MonAState.empty (S : Setup) (secb : Bool) : AuthM5MonAState S :=
  { mst := AuthM5State.empty S secb }

/-- Receive schedule for `AuthM5MonAState`: mirrors `.g4_fn` responses, updates `mkSaltCache` on
    Case A2 identically to `.g3_8_send`, and flags any Case A1 non-replay or Case A2 forgery. -/
@[expose] def evalAuthM5MonARecvSchedule {S : Setup} (P : Primitives)
    (mst : AuthM5State S) (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry)
    (opkPk? : Option Bytes) (secrets : Bytes) (msg : PreKeyMsg) :
    ProbComp (AuthM5RecvScheduleRes S × Bool) := do
  let st := mst.hyb.base
  let senderPrincipal? := findHonestPrincipal P st.principals msg.hdr.ikAPk
  let isUncorruptedHonestSender : Bool :=
    match senderPrincipal? with
    | some (_, sEntry) => !sEntry.corrupted
    | none             => false
  let matchedSess? : Option (IdealAuthSession S) :=
    mst.hyb.idealSessions.find?
      (matchIdealAuthHandshake P kEntry.ikAPk bEntry.spkPk opkPk? bEntry.pqspkPk msg.hdr)
  let dhRatchet := P.x25519 bEntry.spkSk msg.ephAPk
  let ad := firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg
  match matchedSess? with
  | some s =>
    let drKey := s.drKey
    let sameEph : Bool := P.pow8 msg.ephAPk == P.pow8 s.ephAPk
    if sameEph then
      match P.spqrInitRecv drKey.pqrKey msg.pqRatchetMsg with
      | none =>
        return ((none, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache), false)
      | some (_pqrStB, spqrSalt?) =>
        if sameSaltKey spqrSalt? s.spqrSalt? then
          if ad == s.ad && msg.aeadCt == s.aeadCt then
            return ((some (drKey, s.rk1, s.ck1_1, s.msgPlain),
              st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache), false)
          else
            let fA := (P.aeadDec s.deriveMessageKeys ad msg.aeadCt).isSome
            return ((none, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache), fA)
        else
          let (mk, mkSaltCache') ←
            evalMkSaltCache mst.mkSaltCache s.sid (effectiveHkdfSaltBytes spqrSalt?)
          let fA := (P.aeadDec mk ad msg.aeadCt).isSome
          return ((none, st.roCache, st.rootRoCache, mst.idealRootCache, mkSaltCache'), fA)
    else
      let (_, irc') ← evalIdealRootCache mst.idealRootCache s.sid dhRatchet
      return ((none, st.roCache, st.rootRoCache, irc', mst.mkSaltCache), false)
  | none =>
    let (drKey, roCache') ← evalHkdfOrRo true P st.roCache secrets
    let ((rk1, ck1_0), rootRoCache') ← evalRootKdfOrRo true P st.rootRoCache drKey.rootKey dhRatchet
    if isUncorruptedHonestSender then
      return ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache), false)
    else
      let mkSeed := P.chainKdfSeed ck1_0
      let ck1_1 := P.chainKdfNext ck1_0
      match P.spqrInitRecv drKey.pqrKey msg.pqRatchetMsg with
      | none =>
        return ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache), false)
      | some (_pqrStB, spqrSalt?) =>
        let mk := P.deriveMsgKeys mkSeed spqrSalt?
        match P.aeadDec mk ad msg.aeadCt with
        | none =>
          return ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache), false)
        | some pt =>
          return ((some (drKey, rk1, ck1_1, pt),
            roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache), false)

@[expose] def authM5MonAStep (S : Setup) (P : Primitives) (q : AuthQuery S)
    (mSt : AuthM5MonAState S) : ProbComp (AuthResponse × AuthM5MonAState S) := do
  let mst := mSt.mst
  let hst := mst.hyb
  let st := hst.base
  match q with
  | .recvOPK k j o msg =>
    if !(msg.hdr.spkId == UInt32.ofNat j.val &&
         msg.hdr.pqspkId == UInt32.ofNat j.val &&
         msg.hdr.opkId? == some (UInt32.ofNat o.val) &&
         msg.hdr.ikAPk.length == 32 &&
         msg.hdr.ekAPk.length == 32 &&
         msg.ephAPk.length == 32) then
      return (.noneResp, mSt)
    if st.usedRecvOPK.contains (k.val, j.val, o.val) then return (.noneResp, mSt)
    if !koskSenderOk P st.principals st.advKeys msg.hdr.ikAPk then return (.noneResp, mSt)
    let some (_, kEntry) := st.principals.find? (fun (idx, _) => idx == k.val)
      | return (.noneResp, mSt)
    let some (_, bEntry) := st.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val))
      | return (.noneResp, mSt)
    let some (_, oEntry) := st.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val))
      | return (.noneResp, mSt)
    if oEntry.consumed then return (.noneResp, mSt)
    let (replayOk, usedTriples') :=
      checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys k.val msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk
    if !replayOk || !P.isCanonical msg.hdr.ekAPk || !P.isCanonical msg.ephAPk then
      return (.noneResp, mSt)
    let some ss := P.kemDecaps bEntry.pqspkSk msg.hdr.kemCt | return (.noneResp, mSt)
    let rRec : _root_.SignalPqxdh.Security.RecvKemRecord := {
      k := k.val, j := j.val, pqspkPk := bEntry.pqspkPk,
      pqspkSk := bEntry.pqspkSk, kemCt := msg.hdr.kemCt, kemSs := ss
    }
    let hstDec := { hst with recvKemRecs := rRec :: hst.recvKemRecs }
    let mstDec := { mst with hyb := hstDec }
    let dh1 := P.x25519 bEntry.spkSk msg.hdr.ikAPk
    let dh2 := P.x25519 kEntry.secIKA0 msg.hdr.ekAPk
    let dh3 := P.x25519 bEntry.spkSk msg.hdr.ekAPk
    let dh4 := P.x25519 oEntry.opkSk msg.hdr.ekAPk
    let secrets := buildSecrets dh1 dh2 dh3 (some dh4) ss
    let (schedRes, fA) ←
      evalAuthM5MonARecvSchedule P mstDec kEntry bEntry (some oEntry.opkPk) secrets msg
    let (resp, mst') :=
      finishAuthM5RecvOPK false P k j o kEntry bEntry oEntry usedTriples' msg hstDec schedRes
    return (resp, { mst := mst', forgedA := mSt.forgedA || fA })
  | .recvNoOPK k j l msg =>
    if !(msg.hdr.spkId == UInt32.ofNat j.val &&
         msg.hdr.pqspkId == UInt32.ofNat j.val &&
         msg.hdr.opkId? == none &&
         msg.hdr.ikAPk.length == 32 &&
         msg.hdr.ekAPk.length == 32 &&
         msg.ephAPk.length == 32) then
      return (.noneResp, mSt)
    if st.usedRecvNoOPK.contains (k.val, j.val, l.val) then return (.noneResp, mSt)
    if !koskSenderOk P st.principals st.advKeys msg.hdr.ikAPk then return (.noneResp, mSt)
    let some (_, kEntry) := st.principals.find? (fun (idx, _) => idx == k.val)
      | return (.noneResp, mSt)
    let some (_, bEntry) := st.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val))
      | return (.noneResp, mSt)
    let (replayOk, usedTriples') :=
      checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys k.val msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk
    if !replayOk || !P.isCanonical msg.hdr.ekAPk || !P.isCanonical msg.ephAPk then
      return (.noneResp, mSt)
    let some ss := P.kemDecaps bEntry.pqspkSk msg.hdr.kemCt | return (.noneResp, mSt)
    let rRec : _root_.SignalPqxdh.Security.RecvKemRecord := {
      k := k.val, j := j.val, pqspkPk := bEntry.pqspkPk,
      pqspkSk := bEntry.pqspkSk, kemCt := msg.hdr.kemCt, kemSs := ss
    }
    let hstDec := { hst with recvKemRecs := rRec :: hst.recvKemRecs }
    let mstDec := { mst with hyb := hstDec }
    let dh1 := P.x25519 bEntry.spkSk msg.hdr.ikAPk
    let dh2 := P.x25519 kEntry.secIKA0 msg.hdr.ekAPk
    let dh3 := P.x25519 bEntry.spkSk msg.hdr.ekAPk
    let secrets := buildSecrets dh1 dh2 dh3 none ss
    let (schedRes, fA) ←
      evalAuthM5MonARecvSchedule P mstDec kEntry bEntry none secrets msg
    let (resp, mst') :=
      finishAuthM5RecvNoOPK false P k j l kEntry bEntry usedTriples' msg hstDec schedRes
    return (resp, { mst := mst', forgedA := mSt.forgedA || fA })
  | q_other =>
    let (resp, mst') ← authM5Step .g4_fn false S P q_other mst
    return (resp, { mSt with mst := mst' })

@[expose] def pqxdhAuthM5MonAImpl (S : Setup) (P : Primitives) :
    QueryImpl (authSpec S) (StateT (AuthM5MonAState S) ProbComp) :=
  fun q => StateT.mk (authM5MonAStep S P q)

@[expose] def runAuthM5MonA (S : Setup) (P : Primitives) (A : AuthAdversary S) : ProbComp Bool := do
  let secb ← $ᵗ Bool
  let impl :=
    (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5MonAState S) ProbComp) +
    pqxdhAuthM5MonAImpl S P
  let (_, finalSt) ← (simulateQ impl A.run).run (AuthM5MonAState.empty S secb)
  return finalSt.forgedA

/-- State for the Branch-B no-hit forgery monitor, parameterised by `unifCutoff` (ideal sends with
    `sendCount < unifCutoff` replace the 8-byte AEAD tag with uniform `t.take 8`). -/
structure AuthM5MonBState (S : Setup) where
  mst           : AuthM5State S
  sendCount     : ℕ := 0
  recvCount     : ℕ := 0
  nonB2RootKeys : List Bytes := []
  forgedBNoHit  : Bool := false

@[expose] def AuthM5MonBState.empty (S : Setup) (secb : Bool) : AuthM5MonBState S :=
  { mst := AuthM5State.empty S secb }

/-- Send step for `AuthM5MonBState`: replaces ideal-send AEAD tags with `t.take 8` when
    `bSt.sendCount < unifCutoff`, records `drKey.rootKey` in `nonB2RootKeys` on non-ideal sends,
    and increments `sendCount` on every send call. -/
@[expose] def authM5MonBSendStep (unifCutoff : ℕ) (S : Setup) (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (bSt : AuthM5MonBState S) : ProbComp (AuthResponse × AuthM5MonBState S) := do
  let mst := bSt.mst
  let hst := mst.hyb
  let st := hst.base
  let bBump : AuthM5MonBState S := { bSt with sendCount := bSt.sendCount + 1 }
  if m0.length != m1.length then return (.noneResp, bBump)
  if st.usedSendSessions.contains sid then return (.noneResp, bBump)
  let some (_, uEntry) := st.principals.find? (fun (idx, _) => idx == u.val)
    | return (.noneResp, bBump)
  let peerPrincipal? := findHonestPrincipal P st.principals bundle.ikB
  let isFreshPeer : Bool :=
    match peerPrincipal? with
    | some (_, pEntry) => !pEntry.corrupted
    | none             => false
  if !isFreshPeer && m0 != m1 then return (.noneResp, bBump)
  let msgPlain := if isFreshPeer then (if st.secb then m1 else m0) else m0
  if !koskBundleOk P st.principals st.spkBundles st.opkEntries st.advKeys bundle then
    return (.noneResp, bBump)
  let ekASk ← sampleScalar32
  let kemCoins ← sampleCoins32
  let ephASk ← sampleScalar32
  let spqrCoins ← sampleCoins32
  let sigPkB := resolveSigPk P st.principals bundle.ikB
  if !(P.sigVerify sigPkB (encodeEC bundle.spkB) bundle.spkSig &&
       P.sigVerify sigPkB (encodeKEM bundle.pqspkB) bundle.pqspkSig) then
    return (.noneResp, bBump)
  let some (ss, kemCt) := P.kemEncaps bundle.pqspkB kemCoins
    | return (.noneResp, bBump)
  let ekAPk := P.x25519Base ekASk
  let (spkHon, opkHon, pqspkHon) :=
    checkBundleProvenanceExact P st.principals st.spkBundles st.opkEntries bundle
  let spkHonIdeal := checkBundleSpkHonIdeal P st.principals st.spkBundles bundle
  let isIdealSend : Bool := isFreshPeer || (peerPrincipal?.isSome && spkHonIdeal && pqspkHon)
  let dh1 := P.x25519 uEntry.secIKA0 bundle.spkB
  let dh2 := P.x25519 ekASk bundle.ikB
  let dh3 := P.x25519 ekASk bundle.spkB
  let dh4? := bundle.opkB?.map (fun (_, opkPk) => P.x25519 ekASk opkPk)
  let secrets := buildSecrets dh1 dh2 dh3 dh4? ss
  let (drKey, roCache') ←
    if isIdealSend then do
      let dk ← sampleDRKey96
      pure (dk, st.roCache)
    else
      evalHkdfOrRo true P st.roCache secrets
  let ephAPk := P.x25519Base ephASk
  let dhRatchet := P.x25519 ephASk bundle.spkB
  let ((rk1, ck1_0), rootRoCache') ←
    if isIdealSend then do
      let r ← sampleBytes32
      let c ← sampleBytes32
      pure ((r, c), st.rootRoCache)
    else
      evalRootKdfOrRo true P st.rootRoCache drKey.rootKey dhRatchet
  let nonB2' := if isIdealSend then bSt.nonB2RootKeys else drKey.rootKey :: bSt.nonB2RootKeys
  let mstPersisted : AuthM5State S :=
    { mst with hyb := { hst with base := { st with roCache := roCache', rootRoCache := rootRoCache' } } }
  let (mkSeed, ck1_1) ←
    if isIdealSend then do
      let ms ← sampleBytes32
      let cn ← sampleBytes32
      pure (ms, cn)
    else
      pure (P.chainKdfSeed ck1_0, P.chainKdfNext ck1_0)
  let some (_pqrStA, spqrSalt?, pqRatchetMsg) := P.spqrInitSend drKey.pqrKey spqrCoins
    | return (.noneResp, { bBump with mst := mstPersisted, nonB2RootKeys := nonB2' })
  let deriveMessageKeys ←
    if isIdealSend then sampleMessageKeys80 else pure (P.deriveMsgKeys mkSeed spqrSalt?)
  let ad := firstMsgAD uEntry.ikAPk bundle.ikB ephAPk pqRatchetMsg
  let ct0 := P.aeadEnc deriveMessageKeys ad msgPlain
  let aeadCt ←
    if isIdealSend && bSt.sendCount < unifCutoff then do
      let t ← sampleBytes32
      pure (etmBody ct0 ++ t.take 8)
    else
      pure ct0
  let (resp, mst') := finishAuthM5Send P sid uEntry peerPrincipal? isFreshPeer isIdealSend bundle m0 m1
    ekASk ekAPk ss kemCt ephASk ephAPk spkHon opkHon pqspkHon
    drKey rk1 ck1_0 mkSeed ck1_1 spqrSalt? pqRatchetMsg deriveMessageKeys ad aeadCt msgPlain
    roCache' rootRoCache' mst
  return (resp, { bBump with mst := mst', nonB2RootKeys := nonB2' })

/-- Receive schedule for `AuthM5MonBState`: mirrors `.g4_fn` responses and sets `fB = true` on any
    Branch-B1 forgery or Branch-B2 forgery with `drKey.rootKey ∉ nonB2RootKeys`. -/
@[expose] def evalAuthM5MonBRecvSchedule {S : Setup} (P : Primitives)
    (bSt : AuthM5MonBState S) (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry)
    (opkPk? : Option Bytes) (secrets : Bytes) (msg : PreKeyMsg) :
    ProbComp (AuthM5RecvScheduleRes S × List Bytes × Bool) := do
  let mst := bSt.mst
  let st := mst.hyb.base
  let senderPrincipal? := findHonestPrincipal P st.principals msg.hdr.ikAPk
  let isUncorruptedHonestSender : Bool :=
    match senderPrincipal? with
    | some (_, sEntry) => !sEntry.corrupted
    | none             => false
  let matchedSess? : Option (IdealAuthSession S) :=
    mst.hyb.idealSessions.find?
      (matchIdealAuthHandshake P kEntry.ikAPk bEntry.spkPk opkPk? bEntry.pqspkPk msg.hdr)
  let dhRatchet := P.x25519 bEntry.spkSk msg.ephAPk
  let ad := firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg
  match matchedSess? with
  | some s =>
    let drKey := s.drKey
    let sameEph : Bool := P.pow8 msg.ephAPk == P.pow8 s.ephAPk
    if sameEph then
      match P.spqrInitRecv drKey.pqrKey msg.pqRatchetMsg with
      | none =>
        return ((none, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
          bSt.nonB2RootKeys, false)
      | some (_pqrStB, spqrSalt?) =>
        if sameSaltKey spqrSalt? s.spqrSalt? && ad == s.ad && msg.aeadCt == s.aeadCt then
          return ((some (drKey, s.rk1, s.ck1_1, s.msgPlain),
            st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
            bSt.nonB2RootKeys, false)
        else
          return ((none, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
            bSt.nonB2RootKeys, false)
    else
      let ((_, ck1_0), irc') ← evalIdealRootCache mst.idealRootCache s.sid dhRatchet
      let fB : Bool :=
        match P.spqrInitRecv drKey.pqrKey msg.pqRatchetMsg with
        | none => false
        | some (_, spqrSalt?) =>
          (P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?) ad msg.aeadCt).isSome
      return ((none, st.roCache, st.rootRoCache, irc', mst.mkSaltCache),
        bSt.nonB2RootKeys, fB)
  | none =>
    let (drKey, roCache') ← evalHkdfOrRo true P st.roCache secrets
    let ((rk1, ck1_0), rootRoCache') ← evalRootKdfOrRo true P st.rootRoCache drKey.rootKey dhRatchet
    if isUncorruptedHonestSender then
      let fB : Bool :=
        if bSt.nonB2RootKeys.contains drKey.rootKey then false
        else
          match P.spqrInitRecv drKey.pqrKey msg.pqRatchetMsg with
          | none => false
          | some (_, spqrSalt?) =>
            (P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?) ad msg.aeadCt).isSome
      return ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
        bSt.nonB2RootKeys, fB)
    else
      let nonB2' := drKey.rootKey :: bSt.nonB2RootKeys
      let mkSeed := P.chainKdfSeed ck1_0
      let ck1_1 := P.chainKdfNext ck1_0
      match P.spqrInitRecv drKey.pqrKey msg.pqRatchetMsg with
      | none =>
        return ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
          nonB2', false)
      | some (_pqrStB, spqrSalt?) =>
        let mk := P.deriveMsgKeys mkSeed spqrSalt?
        match P.aeadDec mk ad msg.aeadCt with
        | none =>
          return ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
            nonB2', false)
        | some pt =>
          return ((some (drKey, rk1, ck1_1, pt),
            roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
            nonB2', false)

@[expose] def authM5MonBStep (unifCutoff : ℕ) (S : Setup) (P : Primitives) (q : AuthQuery S)
    (bSt : AuthM5MonBState S) : ProbComp (AuthResponse × AuthM5MonBState S) := do
  let mst := bSt.mst
  let hst := mst.hyb
  let st := hst.base
  match q with
  | .sendOPK u i bundle m0 m1 =>
    if bundle.opkB?.isNone then return (.noneResp, { bSt with sendCount := bSt.sendCount + 1 })
    authM5MonBSendStep unifCutoff S P (.sendOPK u i) u bundle m0 m1 bSt
  | .sendNoOPK u i bundle m0 m1 =>
    if bundle.opkB?.isSome then return (.noneResp, { bSt with sendCount := bSt.sendCount + 1 })
    authM5MonBSendStep unifCutoff S P (.sendNoOPK u i) u bundle m0 m1 bSt
  | .recvOPK k j o msg =>
    let bBump : AuthM5MonBState S := { bSt with recvCount := bSt.recvCount + 1 }
    if !(msg.hdr.spkId == UInt32.ofNat j.val &&
         msg.hdr.pqspkId == UInt32.ofNat j.val &&
         msg.hdr.opkId? == some (UInt32.ofNat o.val) &&
         msg.hdr.ikAPk.length == 32 &&
         msg.hdr.ekAPk.length == 32 &&
         msg.ephAPk.length == 32) then
      return (.noneResp, bBump)
    if st.usedRecvOPK.contains (k.val, j.val, o.val) then return (.noneResp, bBump)
    if !koskSenderOk P st.principals st.advKeys msg.hdr.ikAPk then return (.noneResp, bBump)
    let some (_, kEntry) := st.principals.find? (fun (idx, _) => idx == k.val)
      | return (.noneResp, bBump)
    let some (_, bEntry) := st.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val))
      | return (.noneResp, bBump)
    let some (_, oEntry) := st.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val))
      | return (.noneResp, bBump)
    if oEntry.consumed then return (.noneResp, bBump)
    let (replayOk, usedTriples') :=
      checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys k.val msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk
    if !replayOk || !P.isCanonical msg.hdr.ekAPk || !P.isCanonical msg.ephAPk then
      return (.noneResp, bBump)
    let some ss := P.kemDecaps bEntry.pqspkSk msg.hdr.kemCt | return (.noneResp, bBump)
    let rRec : _root_.SignalPqxdh.Security.RecvKemRecord := {
      k := k.val, j := j.val, pqspkPk := bEntry.pqspkPk,
      pqspkSk := bEntry.pqspkSk, kemCt := msg.hdr.kemCt, kemSs := ss
    }
    let hstDec := { hst with recvKemRecs := rRec :: hst.recvKemRecs }
    let bDec : AuthM5MonBState S := { bSt with mst := { mst with hyb := hstDec } }
    let dh1 := P.x25519 bEntry.spkSk msg.hdr.ikAPk
    let dh2 := P.x25519 kEntry.secIKA0 msg.hdr.ekAPk
    let dh3 := P.x25519 bEntry.spkSk msg.hdr.ekAPk
    let dh4 := P.x25519 oEntry.opkSk msg.hdr.ekAPk
    let secrets := buildSecrets dh1 dh2 dh3 (some dh4) ss
    let (schedRes, nonB2', fB) ←
      evalAuthM5MonBRecvSchedule P bDec kEntry bEntry (some oEntry.opkPk) secrets msg
    let (resp, mst') :=
      finishAuthM5RecvOPK false P k j o kEntry bEntry oEntry usedTriples' msg hstDec schedRes
    return (resp,
      { mst := mst', sendCount := bSt.sendCount, recvCount := bSt.recvCount + 1,
        nonB2RootKeys := nonB2', forgedBNoHit := bSt.forgedBNoHit || fB })
  | .recvNoOPK k j l msg =>
    let bBump : AuthM5MonBState S := { bSt with recvCount := bSt.recvCount + 1 }
    if !(msg.hdr.spkId == UInt32.ofNat j.val &&
         msg.hdr.pqspkId == UInt32.ofNat j.val &&
         msg.hdr.opkId? == none &&
         msg.hdr.ikAPk.length == 32 &&
         msg.hdr.ekAPk.length == 32 &&
         msg.ephAPk.length == 32) then
      return (.noneResp, bBump)
    if st.usedRecvNoOPK.contains (k.val, j.val, l.val) then return (.noneResp, bBump)
    if !koskSenderOk P st.principals st.advKeys msg.hdr.ikAPk then return (.noneResp, bBump)
    let some (_, kEntry) := st.principals.find? (fun (idx, _) => idx == k.val)
      | return (.noneResp, bBump)
    let some (_, bEntry) := st.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val))
      | return (.noneResp, bBump)
    let (replayOk, usedTriples') :=
      checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys k.val msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk
    if !replayOk || !P.isCanonical msg.hdr.ekAPk || !P.isCanonical msg.ephAPk then
      return (.noneResp, bBump)
    let some ss := P.kemDecaps bEntry.pqspkSk msg.hdr.kemCt | return (.noneResp, bBump)
    let rRec : _root_.SignalPqxdh.Security.RecvKemRecord := {
      k := k.val, j := j.val, pqspkPk := bEntry.pqspkPk,
      pqspkSk := bEntry.pqspkSk, kemCt := msg.hdr.kemCt, kemSs := ss
    }
    let hstDec := { hst with recvKemRecs := rRec :: hst.recvKemRecs }
    let bDec : AuthM5MonBState S := { bSt with mst := { mst with hyb := hstDec } }
    let dh1 := P.x25519 bEntry.spkSk msg.hdr.ikAPk
    let dh2 := P.x25519 kEntry.secIKA0 msg.hdr.ekAPk
    let dh3 := P.x25519 bEntry.spkSk msg.hdr.ekAPk
    let secrets := buildSecrets dh1 dh2 dh3 none ss
    let (schedRes, nonB2', fB) ←
      evalAuthM5MonBRecvSchedule P bDec kEntry bEntry none secrets msg
    let (resp, mst') :=
      finishAuthM5RecvNoOPK false P k j l kEntry bEntry usedTriples' msg hstDec schedRes
    return (resp,
      { mst := mst', sendCount := bSt.sendCount, recvCount := bSt.recvCount + 1,
        nonB2RootKeys := nonB2', forgedBNoHit := bSt.forgedBNoHit || fB })
  | .roRootQuery rk dh =>
    let (resp, mst') ← authM5Step .g4_fn false S P (.roRootQuery rk dh) mst
    return (resp, { bSt with mst := mst', nonB2RootKeys := rk :: bSt.nonB2RootKeys })
  | q_other =>
    let (resp, mst') ← authM5Step .g4_fn false S P q_other mst
    return (resp, { bSt with mst := mst' })

@[expose] def pqxdhAuthM5MonBImpl (unifCutoff : ℕ) (S : Setup) (P : Primitives) :
    QueryImpl (authSpec S) (StateT (AuthM5MonBState S) ProbComp) :=
  fun q => StateT.mk (authM5MonBStep unifCutoff S P q)

@[expose] def runAuthM5MonB (unifCutoff : ℕ) (S : Setup) (P : Primitives)
    (A : AuthAdversary S) : ProbComp Bool := do
  let secb ← $ᵗ Bool
  let impl :=
    (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5MonBState S) ProbComp) +
    pqxdhAuthM5MonBImpl unifCutoff S P
  let (_, finalSt) ← (simulateQ impl A.run).run (AuthM5MonBState.empty S secb)
  return finalSt.forgedBNoHit

/-! ## Section 2: Helper measure inequalities, stickiness, and `ValidIdealAeadM5` -/

private theorem evalDist_bind_true_eq_probExpect_m {α : Type} (mx : ProbComp α)
    (f : α → ProbComp Bool) :
    𝒟[mx >>= f] {true} = probExpect mx (fun a => 𝒟[f a] {true}) := by
  let _ : MeasurableSpace α := ⊤
  have _ : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  rw [evalDist_bind_of_discrete, MeasureTheory.Measure.bind_apply MeasurableSet.of_discrete
    Measurable.of_discrete.aemeasurable]
  rfl

private theorem evalDist_bind_true_le_sum5 {α : Type} (mx : ProbComp α)
    (f g h1 h2 h3 h4 : α → ProbComp Bool)
    (h : ∀ a ∈ support mx,
      𝒟[f a] {true} ≤
        𝒟[g a] {true} + 𝒟[h1 a] {true} + 𝒟[h2 a] {true} + 𝒟[h3 a] {true} + 𝒟[h4 a] {true}) :
    𝒟[mx >>= f] {true} ≤
      𝒟[mx >>= g] {true} + 𝒟[mx >>= h1] {true} + 𝒟[mx >>= h2] {true} +
      𝒟[mx >>= h3] {true} + 𝒟[mx >>= h4] {true} := by
  let _ : MeasurableSpace α := ⊤
  have _ : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  simp_rw [evalDist_bind_true_eq_probExpect_m]
  have hAdd : ∀ (p q : α → ℝ≥0∞),
      probExpect mx (fun a => p a + q a) = probExpect mx p + probExpect mx q := by
    intro p q; unfold probExpect; exact lintegral_add_left Measurable.of_discrete _
  calc probExpect mx (fun a => 𝒟[f a] {true})
      ≤ probExpect mx (fun a =>
          𝒟[g a] {true} + 𝒟[h1 a] {true} + 𝒟[h2 a] {true} + 𝒟[h3 a] {true} + 𝒟[h4 a] {true}) :=
        probExpect_mono_of_support mx _ _ h
    _ = probExpect mx (fun a => 𝒟[g a] {true}) + probExpect mx (fun a => 𝒟[h1 a] {true}) +
        probExpect mx (fun a => 𝒟[h2 a] {true}) + probExpect mx (fun a => 𝒟[h3 a] {true}) +
        probExpect mx (fun a => 𝒟[h4 a] {true}) := by
        rw [hAdd, hAdd, hAdd, hAdd]

private theorem evalDist_const_bind_eq {α : Type} (mx : ProbComp α) (b : ProbComp Bool) :
    𝒟[mx >>= fun _ => b] {true} = 𝒟[b] {true} :=
  congrArg (fun μ => μ {true}) (OracleComp.evalDist_bind_const mx b)

private theorem evalDist_bind_true_eq_one_of_support_m {α : Type}
    (mx : ProbComp α) (f : α → ProbComp Bool)
    (h : ∀ a ∈ support mx, 𝒟[f a] {true} = 1) :
    𝒟[mx >>= f] {true} = 1 := by
  refine le_antisymm MeasureTheory.prob_le_one ?_
  rw [evalDist_bind_true_eq_probExpect_m]
  calc (1 : ℝ≥0∞) = probExpect mx (fun _ => 1) := (probExpect_const mx 1).symm
    _ ≤ probExpect mx (fun a => 𝒟[f a] {true}) :=
        probExpect_mono_of_support mx _ _ (fun a ha => by rw [h a ha])

private theorem evalDist_bind_true_eq_half_of_support_m {α : Type}
    (mx : ProbComp α) (f : α → ProbComp Bool)
    (h : ∀ a ∈ support mx, 𝒟[f a] {true} = (2 : ℝ≥0∞)⁻¹) :
    𝒟[mx >>= f] {true} = (2 : ℝ≥0∞)⁻¹ := by
  rw [evalDist_bind_true_eq_probExpect_m]
  refine le_antisymm ?_ ?_
  · exact probExpect_const_le_of_support mx _ _ (fun a ha => le_of_eq (h a ha))
  · calc (2 : ℝ≥0∞)⁻¹ = probExpect mx (fun _ => (2 : ℝ≥0∞)⁻¹) := (probExpect_const mx _).symm
      _ ≤ probExpect mx (fun a => 𝒟[f a] {true}) :=
          probExpect_mono_of_support mx _ _ (fun a ha => by rw [h a ha])

private theorem evalDist_unifBool_true : 𝒟[($ᵗ Bool : ProbComp Bool)] {true} = (2 : ℝ≥0∞)⁻¹ := by
  simp [SampleableType.evalDist_uniformSample_singleton]

private theorem simulateQ_run_query_inl_m {ι σ α : Type} {spec : OracleSpec.{0, 0} ι}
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

private theorem simulateQ_run_query_inr_m {ι σ α : Type} {spec : OracleSpec.{0, 0} ι}
    (impl : QueryImpl spec (StateT σ ProbComp)) (gq : ι)
    (mx : (unifSpec + spec).Range (.inr gq) → OracleComp (unifSpec + spec) α) (st : σ) :
    (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + impl)
      (liftM (OracleSpec.query (Sum.inr gq)) >>= mx)).run st =
      ((impl gq).run st >>= fun x =>
        (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + impl)
          (mx x.1)).run x.2) := by
  simp only [simulateQ_bind, StateT.run_bind, simulateQ_query, QueryImpl.add_apply,
    OracleSpec.query_def, OracleQuery.cont_mk, OracleQuery.input_mk, id_map]; rfl

/-- Every recorded ideal session's `aeadCt` equals `P.aeadEnc s.deriveMessageKeys s.ad s.msgPlain`. -/
@[expose] def ValidIdealAeadM5 {S : Setup} (P : Primitives) (hst : AuthHybridState S) : Prop :=
  ∀ s ∈ hst.idealSessions, s.aeadCt = P.aeadEnc s.deriveMessageKeys s.ad s.msgPlain

/-- Monotonicity of `forgedA` in `authM5MonAStep`. -/
private theorem forgedA_mono_step {S : Setup} (P : Primitives) (q : AuthQuery S)
    (mSt : AuthM5MonAState S) (hF : mSt.forgedA = true) :
    ∀ x ∈ support (authM5MonAStep S P q mSt), x.2.forgedA = true := by
  intro x hx
  cases q with
  | recvOPK k j o msg =>
    unfold authM5MonAStep at hx; dsimp only at hx
    split at hx; · rw [mem_support_pure_iff] at hx; rw [hx]; exact hF
    split at hx; · rw [mem_support_pure_iff] at hx; rw [hx]; exact hF
    split at hx; · rw [mem_support_pure_iff] at hx; rw [hx]; exact hF
    cases h1 : mSt.mst.hyb.base.principals.find? (fun (idx, _) => idx == k.val) with
    | none => rw [h1] at hx; rw [mem_support_pure_iff] at hx; rw [hx]; exact hF
    | some kP =>
      rw [h1] at hx
      cases h2 : mSt.mst.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
      | none => rw [h2] at hx; rw [mem_support_pure_iff] at hx; rw [hx]; exact hF
      | some bP =>
        rw [h2] at hx
        cases h3 : mSt.mst.hyb.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with
        | none => rw [h3] at hx; rw [mem_support_pure_iff] at hx; rw [hx]; exact hF
        | some oP =>
          rw [h3] at hx; dsimp only at hx
          split at hx; · rw [mem_support_pure_iff] at hx; rw [hx]; exact hF
          split at hx; · rw [mem_support_pure_iff] at hx; rw [hx]; exact hF
          cases h4 : P.kemDecaps bP.2.pqspkSk msg.hdr.kemCt with
          | none => rw [h4] at hx; rw [mem_support_pure_iff] at hx; rw [hx]; exact hF
          | some ss =>
            rw [h4] at hx; dsimp only at hx
            rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨_, _, hx⟩
            rw [mem_support_pure_iff] at hx; rw [hx]; simp [hF]
  | recvNoOPK k j l msg =>
    unfold authM5MonAStep at hx; dsimp only at hx
    split at hx; · rw [mem_support_pure_iff] at hx; rw [hx]; exact hF
    split at hx; · rw [mem_support_pure_iff] at hx; rw [hx]; exact hF
    split at hx; · rw [mem_support_pure_iff] at hx; rw [hx]; exact hF
    cases h1 : mSt.mst.hyb.base.principals.find? (fun (idx, _) => idx == k.val) with
    | none => rw [h1] at hx; rw [mem_support_pure_iff] at hx; rw [hx]; exact hF
    | some kP =>
      rw [h1] at hx
      cases h2 : mSt.mst.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
      | none => rw [h2] at hx; rw [mem_support_pure_iff] at hx; rw [hx]; exact hF
      | some bP =>
        rw [h2] at hx; dsimp only at hx
        split at hx; · rw [mem_support_pure_iff] at hx; rw [hx]; exact hF
        cases h4 : P.kemDecaps bP.2.pqspkSk msg.hdr.kemCt with
        | none => rw [h4] at hx; rw [mem_support_pure_iff] at hx; rw [hx]; exact hF
        | some ss =>
          rw [h4] at hx; dsimp only at hx
          rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨_, _, hx⟩
          rw [mem_support_pure_iff] at hx; rw [hx]; simp [hF]
  | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ | initPrin _ | corruptIK _ | genSPK _ _
    | genOPK _ _ _ | registerKey _ | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
    unfold authM5MonAStep at hx; dsimp only at hx
    rw [MonadAttach.mem_support_bind] at hx
    rcases hx with ⟨_, _, hx⟩; rw [mem_support_pure_iff] at hx; rw [hx]; exact hF

private theorem evalDist_monA_eq_one_of_forged {S : Setup} (P : Primitives) :
    ∀ {α : Type} (oa : OracleComp (unifSpec + authSpec S) α) (mSt : AuthM5MonAState S),
      mSt.forgedA = true →
      𝒟[(simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
            (StateT (AuthM5MonAState S) ProbComp) + pqxdhAuthM5MonAImpl S P) oa).run mSt >>=
        fun p => pure p.2.forgedA] {true} = 1 := by
  intro α oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro mSt hF; rw [simulateQ_pure, StateT.run_pure, pure_bind, hF]; simp
  | query_bind t mx ih =>
    intro mSt hF
    rcases t with uq | gq
    · rw [simulateQ_run_query_inl_m, bind_assoc]
      exact evalDist_bind_true_eq_one_of_support_m _ _ (fun u _ => ih u mSt hF)
    · rw [simulateQ_run_query_inr_m, bind_assoc]
      exact evalDist_bind_true_eq_one_of_support_m _ _ (fun x hx =>
        ih x.1 x.2 (forgedA_mono_step P gq mSt hF x hx))

/-- Monotonicity of `forgedBNoHit` in `authM5MonBSendStep` and `authM5MonBStep`. -/
private theorem forgedBNoHit_mono_sendStep {S : Setup} (unifCutoff : ℕ) (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (bSt : AuthM5MonBState S) (hF : bSt.forgedBNoHit = true) :
    ∀ x ∈ support (authM5MonBSendStep unifCutoff S P sid u bundle m0 m1 bSt),
      x.2.forgedBNoHit = true := by
  intro x hx
  unfold authM5MonBSendStep at hx; dsimp only at hx
  by_cases h1 : (m0.length != m1.length) = true
  · simp only [h1, ↓reduceIte, mem_support_pure_iff] at hx; rw [hx]; exact hF
  simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte] at hx
  by_cases h2 : bSt.mst.hyb.base.usedSendSessions.contains sid = true
  · simp only [h2, ↓reduceIte, mem_support_pure_iff] at hx; rw [hx]; exact hF
  simp only [Bool.eq_false_iff.mpr h2, Bool.false_eq_true, ↓reduceIte] at hx
  cases hU : bSt.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
  | none => rw [hU] at hx; rw [mem_support_pure_iff] at hx; rw [hx]; exact hF
  | some pu =>
    rw [hU] at hx; dsimp only at hx
    by_cases h3 : ((!(match findHonestPrincipal P bSt.mst.hyb.base.principals bundle.ikB with
        | some (_, pEntry) => !pEntry.corrupted | none => false)) && m0 != m1) = true
    · simp only [h3, ↓reduceIte, mem_support_pure_iff] at hx; rw [hx]; exact hF
    simp only [Bool.eq_false_iff.mpr h3, Bool.false_eq_true, ↓reduceIte] at hx
    by_cases h4 : (!koskBundleOk P bSt.mst.hyb.base.principals bSt.mst.hyb.base.spkBundles
        bSt.mst.hyb.base.opkEntries bSt.mst.hyb.base.advKeys bundle) = true
    · simp only [h4, ↓reduceIte, mem_support_pure_iff] at hx; rw [hx]; exact hF
    simp only [Bool.eq_false_iff.mpr h4, Bool.false_eq_true, ↓reduceIte] at hx
    rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨_, _, hx⟩
    rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨_, _, hx⟩
    rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨_, _, hx⟩
    rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨_, _, hx⟩
    by_cases h5 : (!(P.sigVerify (resolveSigPk P bSt.mst.hyb.base.principals bundle.ikB)
        (encodeEC bundle.spkB) bundle.spkSig &&
      P.sigVerify (resolveSigPk P bSt.mst.hyb.base.principals bundle.ikB)
        (encodeKEM bundle.pqspkB) bundle.pqspkSig)) = true
    · simp only [h5, ↓reduceIte, mem_support_pure_iff] at hx; rw [hx]; exact hF
    simp only [Bool.eq_false_iff.mpr h5, Bool.false_eq_true, ↓reduceIte] at hx
    cases hE : P.kemEncaps bundle.pqspkB _ with
    | none => rw [hE] at hx; rw [mem_support_pure_iff] at hx; rw [hx]; exact hF
    | some sc =>
      rw [hE] at hx; dsimp only at hx
      let isId : Bool :=
        (match findHonestPrincipal P bSt.mst.hyb.base.principals bundle.ikB with
          | some (_, pEntry) => !pEntry.corrupted | none => false) ||
        ((findHonestPrincipal P bSt.mst.hyb.base.principals bundle.ikB).isSome &&
          checkBundleSpkHonIdeal P bSt.mst.hyb.base.principals bSt.mst.hyb.base.spkBundles bundle &&
          (checkBundleProvenanceExact P bSt.mst.hyb.base.principals bSt.mst.hyb.base.spkBundles
            bSt.mst.hyb.base.opkEntries bundle).2.2)
      by_cases hId : isId = true
      · simp only [isId] at hId
        simp only [hId, ↓reduceIte, Bool.true_and, pure_bind] at hx
        rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨_, _, hx⟩
        rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨_, _, hx⟩
        rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨_, _, hx⟩
        rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨_, _, hx⟩
        rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨_, _, hx⟩
        cases hSp : P.spqrInitSend _ _ with
        | none => rw [hSp] at hx; rw [mem_support_pure_iff] at hx; rw [hx]; exact hF
        | some sp =>
          rw [hSp] at hx; dsimp only at hx
          rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨_, _, hx⟩
          by_cases hCut : decide (bSt.sendCount < unifCutoff) = true
          · simp only [hCut, ↓reduceIte] at hx
            rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨_, _, hx⟩
            rw [mem_support_pure_iff] at hx; rw [hx]; exact hF
          · simp only [Bool.eq_false_iff.mpr hCut, Bool.false_eq_true, ↓reduceIte] at hx
            rw [mem_support_pure_iff] at hx; rw [hx]; exact hF
      · have hIdF := Bool.eq_false_iff.mpr hId
        simp only [isId] at hIdF
        simp only [hIdF, Bool.false_eq_true, ↓reduceIte, Bool.false_and, pure_bind] at hx
        rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨_, _, hx⟩
        rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨_, _, hx⟩
        cases hSp : P.spqrInitSend _ _ with
        | none => rw [hSp] at hx; rw [mem_support_pure_iff] at hx; rw [hx]; exact hF
        | some sp =>
          rw [hSp] at hx; dsimp only at hx
          rw [mem_support_pure_iff] at hx; rw [hx]; exact hF

private theorem forgedBNoHit_mono_step {S : Setup} (unifCutoff : ℕ) (P : Primitives)
    (q : AuthQuery S) (bSt : AuthM5MonBState S) (hF : bSt.forgedBNoHit = true) :
    ∀ x ∈ support (authM5MonBStep unifCutoff S P q bSt), x.2.forgedBNoHit = true := by
  intro x hx
  cases q with
  | sendOPK u i bundle m0 m1 =>
    unfold authM5MonBStep at hx; dsimp only at hx
    split at hx
    · rw [mem_support_pure_iff] at hx; rw [hx]; exact hF
    · exact forgedBNoHit_mono_sendStep unifCutoff P _ u bundle m0 m1 bSt hF x hx
  | sendNoOPK u i bundle m0 m1 =>
    unfold authM5MonBStep at hx; dsimp only at hx
    split at hx
    · rw [mem_support_pure_iff] at hx; rw [hx]; exact hF
    · exact forgedBNoHit_mono_sendStep unifCutoff P _ u bundle m0 m1 bSt hF x hx
  | recvOPK k j o msg =>
    unfold authM5MonBStep at hx; dsimp only at hx
    split at hx; · rw [mem_support_pure_iff] at hx; rw [hx]; exact hF
    split at hx; · rw [mem_support_pure_iff] at hx; rw [hx]; exact hF
    split at hx; · rw [mem_support_pure_iff] at hx; rw [hx]; exact hF
    cases h1 : bSt.mst.hyb.base.principals.find? (fun (idx, _) => idx == k.val) with
    | none => rw [h1] at hx; rw [mem_support_pure_iff] at hx; rw [hx]; exact hF
    | some kP =>
      rw [h1] at hx
      cases h2 : bSt.mst.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
      | none => rw [h2] at hx; rw [mem_support_pure_iff] at hx; rw [hx]; exact hF
      | some bP =>
        rw [h2] at hx
        cases h3 : bSt.mst.hyb.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with
        | none => rw [h3] at hx; rw [mem_support_pure_iff] at hx; rw [hx]; exact hF
        | some oP =>
          rw [h3] at hx; dsimp only at hx
          split at hx; · rw [mem_support_pure_iff] at hx; rw [hx]; exact hF
          split at hx; · rw [mem_support_pure_iff] at hx; rw [hx]; exact hF
          cases h4 : P.kemDecaps bP.2.pqspkSk msg.hdr.kemCt with
          | none => rw [h4] at hx; rw [mem_support_pure_iff] at hx; rw [hx]; exact hF
          | some ss =>
            rw [h4] at hx; dsimp only at hx
            rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨_, _, hx⟩
            rw [mem_support_pure_iff] at hx; rw [hx]; simp [hF]
  | recvNoOPK k j l msg =>
    unfold authM5MonBStep at hx; dsimp only at hx
    split at hx; · rw [mem_support_pure_iff] at hx; rw [hx]; exact hF
    split at hx; · rw [mem_support_pure_iff] at hx; rw [hx]; exact hF
    split at hx; · rw [mem_support_pure_iff] at hx; rw [hx]; exact hF
    cases h1 : bSt.mst.hyb.base.principals.find? (fun (idx, _) => idx == k.val) with
    | none => rw [h1] at hx; rw [mem_support_pure_iff] at hx; rw [hx]; exact hF
    | some kP =>
      rw [h1] at hx
      cases h2 : bSt.mst.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
      | none => rw [h2] at hx; rw [mem_support_pure_iff] at hx; rw [hx]; exact hF
      | some bP =>
        rw [h2] at hx; dsimp only at hx
        split at hx; · rw [mem_support_pure_iff] at hx; rw [hx]; exact hF
        cases h4 : P.kemDecaps bP.2.pqspkSk msg.hdr.kemCt with
        | none => rw [h4] at hx; rw [mem_support_pure_iff] at hx; rw [hx]; exact hF
        | some ss =>
          rw [h4] at hx; dsimp only at hx
          rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨_, _, hx⟩
          rw [mem_support_pure_iff] at hx; rw [hx]; simp [hF]
  | roRootQuery _ _ | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _
    | registerKey _ | roQuery _ | revealDhSecrets =>
    unfold authM5MonBStep at hx; dsimp only at hx
    rw [MonadAttach.mem_support_bind] at hx
    rcases hx with ⟨_, _, hx⟩; rw [mem_support_pure_iff] at hx; rw [hx]; exact hF

private theorem evalDist_monB_eq_one_of_forged {S : Setup} (unifCutoff : ℕ) (P : Primitives) :
    ∀ {α : Type} (oa : OracleComp (unifSpec + authSpec S) α) (bSt : AuthM5MonBState S),
      bSt.forgedBNoHit = true →
      𝒟[(simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
            (StateT (AuthM5MonBState S) ProbComp) + pqxdhAuthM5MonBImpl unifCutoff S P) oa).run bSt >>=
        fun p => pure p.2.forgedBNoHit] {true} = 1 := by
  intro α oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro bSt hF; rw [simulateQ_pure, StateT.run_pure, pure_bind, hF]; simp
  | query_bind t mx ih =>
    intro bSt hF
    rcases t with uq | gq
    · rw [simulateQ_run_query_inl_m, bind_assoc]
      exact evalDist_bind_true_eq_one_of_support_m _ _ (fun u _ => ih u bSt hF)
    · rw [simulateQ_run_query_inr_m, bind_assoc]
      exact evalDist_bind_true_eq_one_of_support_m _ _ (fun x hx =>
        ih x.1 x.2 (forgedBNoHit_mono_step unifCutoff P gq bSt hF x hx))

/-- Monotonicity of `badAuthM5Dh1StrongLatched` along `runAuthM5B2Trace` (`lazyB2 = false`). -/
private theorem evalDist_b2_badDh1_eq_one {S : Setup} (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) :
    ∀ {α : Type} (oa : OracleComp (unifSpec + authSpec S) α)
      (remT remRR remS remR : ℕ) (bs : AuthM5B2TraceState S),
      OracleComp.IsQueryBoundP oa (fun q => isGameQuery q = true) remT →
      OracleComp.IsQueryBoundP oa (isAuthRoRootQuery (S := S)) remRR →
      OracleComp.IsQueryBoundP oa (isAuthSendQuery (S := S)) remS →
      OracleComp.IsQueryBoundP oa (isAuthRecvQuery (S := S)) remR →
      AuthM5B2RunInv S b P remT remRR remS remR bs →
      badAuthM5Dh1StrongLatched P b.q_total bs.tr = true →
      𝒟[(simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
            (StateT (AuthM5B2TraceState S) ProbComp) +
          pqxdhAuthM5B2ImplCore false none sampleBytes32 S P) oa).run bs >>=
        fun p => pure (badAuthM5Dh1StrongLatched P b.q_total p.2.tr)] {true} = 1 := by
  intro α oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro _ _ _ _ bs _ _ _ _ _ hDh
    rw [simulateQ_pure, StateT.run_pure, pure_bind, hDh]; simp
  | query_bind t mx ih =>
    intro remT remRR remS remR bs hT hRR hS hR hInv hDh
    rw [OracleComp.isQueryBoundP_query_bind_iff] at hT hRR hS hR
    rcases t with uq | gq
    · rw [simulateQ_run_query_inl_m, bind_assoc]
      refine evalDist_bind_true_eq_one_of_support_m _ _ (fun u _ => ?_)
      have hT' := hT.2 u; have hRR' := hRR.2 u; have hS' := hS.2 u; have hR' := hR.2 u
      simp only [isGameQuery, isAuthRoRootQuery, isAuthSendQuery, isAuthRecvQuery,
        Bool.false_eq_true, ↓reduceIte] at hT' hRR' hS' hR'
      exact ih u remT remRR remS remR bs hT' hRR' hS' hR' hInv hDh
    · rw [simulateQ_run_query_inr_m, bind_assoc]
      have hTPos : 0 < remT := hT.1.resolve_left (fun h => h rfl)
      obtain ⟨remT', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : remT ≠ 0)
      have hSubIf : ∀ (Q : Prop) [Decidable Q] (n : ℕ),
          (n - if Q then 1 else 0) = if Q then n - 1 else n := by
        intro Q _ n; split_ifs <;> omega
      refine evalDist_bind_true_eq_one_of_support_m _ _ (fun x hx => ?_)
      rcases authM5B2StepCore_preserves_inv b P hP false none sampleBytes32 gq
        remT' remRR remS remR bs hInv
        (fun h => hRR.1.resolve_left (fun hn => hn h))
        (fun h => hS.1.resolve_left (fun hn => hn h))
        (fun h => hR.1.resolve_left (fun hn => hn h)) hx with
        ⟨hI', _, _, _, _, _, hDh', _⟩
      rw [hSubIf, hSubIf, hSubIf] at hI'
      have hT' := hT.2 x.1; have hTG : isGameQuery (Sum.inr gq : Nat ⊕ AuthQuery S) = true := rfl
      simp only [hTG, ↓reduceIte, Nat.succ_sub_one] at hT'
      exact ih x.1 remT' _ _ _ x.2 hT' (hRR.2 x.1) (hS.2 x.1) (hR.2 x.1) hI' (hDh' hDh)

/-- Once `b2RootHitAtRec` is non-empty, `pqxdhAuthM5B2ImplStop` freezes the state forever. -/
private theorem evalDist_b2Stop_eq_one_of_hit {S : Setup} (b : QueryBudget) (P : Primitives) :
    ∀ {α : Type} (oa : OracleComp (unifSpec + authSpec S) α) (bs : AuthM5B2TraceState S),
      isAuthG3Abort P bs.tr.mst.hyb = false →
      badAuthM5Dh1StrongLatched P b.q_total bs.tr = false →
      (!bs.b2RootHitAtRec.isEmpty) = true →
      𝒟[(simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
            (StateT (AuthM5B2TraceState S) ProbComp) +
          pqxdhAuthM5B2ImplStop false none sampleBytes32 S P) oa).run bs >>=
        fun p => pure (!isAuthG3Abort P p.2.tr.mst.hyb &&
          !badAuthM5Dh1StrongLatched P b.q_total p.2.tr &&
          !p.2.b2RootHitAtRec.isEmpty)] {true} = 1 := by
  intro α oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro bs hAb hDh hNE
    rw [simulateQ_pure, StateT.run_pure, pure_bind, hAb, hDh, hNE]; simp
  | query_bind t mx ih =>
    intro bs hAb hDh hNE
    rcases t with uq | gq
    · rw [simulateQ_run_query_inl_m, bind_assoc]
      exact evalDist_bind_true_eq_one_of_support_m _ _ (fun u _ => ih u bs hAb hDh hNE)
    · rw [simulateQ_run_query_inr_m, bind_assoc]
      dsimp only [pqxdhAuthM5B2ImplStop, StateT.run_mk]
      unfold authM5B2StepStop
      simp only [hNE, ↓reduceIte, pure_bind]
      exact ih .noneResp bs hAb hDh hNE

private theorem authM5State_ext {S : Setup} {a b : AuthM5State S}
    (h1 : a.hyb = b.hyb) (h2 : a.idealRootCache = b.idealRootCache) (h3 : a.mkSaltCache = b.mkSaltCache) :
    a = b := by
  cases a; cases b; cases h1; cases h2; cases h3; rfl

/-- Any output state of `authM5SendStep` extends `mst.hyb` and preserves `ValidIdealAeadM5`. -/
private theorem authM5SendStep_ext_and_valid (stage : AuthM5Stage) {S : Setup} (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (mst : AuthM5State S) :
    ∀ x ∈ support (authM5SendStep stage S P sid u bundle m0 m1 mst),
      AuthHybridExtends P mst.hyb x.2.hyb ∧
      (ValidIdealAeadM5 P mst.hyb → ValidIdealAeadM5 P x.2.hyb) := by
  intro x hx
  have hRefl : AuthHybridExtends P mst.hyb mst.hyb := AuthHybridExtends.refl P mst.hyb
  have hIfSup : ∀ {α : Type} (c : Bool) (t e : ProbComp α) (y : α),
      y ∈ support (if c then t else e) → y ∈ support t ∨ y ∈ support e := by
    intro α c t e y hy; cases c <;> simp only [↓reduceIte, Bool.false_eq_true] at hy
    · exact Or.inr hy
    · exact Or.inl hy
  unfold authM5SendStep at hx; dsimp only at hx
  by_cases h1 : (m0.length != m1.length) = true
  · simp only [h1, ↓reduceIte, mem_support_pure_iff] at hx; rw [hx]; exact ⟨hRefl, id⟩
  simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte] at hx
  by_cases h2 : mst.hyb.base.usedSendSessions.contains sid = true
  · simp only [h2, ↓reduceIte, mem_support_pure_iff] at hx; rw [hx]; exact ⟨hRefl, id⟩
  simp only [Bool.eq_false_iff.mpr h2, Bool.false_eq_true, ↓reduceIte] at hx
  cases hU : mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
  | none => rw [hU] at hx; rw [mem_support_pure_iff] at hx; rw [hx]; exact ⟨hRefl, id⟩
  | some pu =>
    rw [hU] at hx; dsimp only at hx
    rcases hIfSup _ _ _ _ hx with hx | hx
    · rw [mem_support_pure_iff] at hx; rw [hx]; exact ⟨hRefl, id⟩
    rcases hIfSup _ _ _ _ hx with hx | hx
    · rw [mem_support_pure_iff] at hx; rw [hx]; exact ⟨hRefl, id⟩
    rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨_, _, hx⟩
    rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨_, _, hx⟩
    rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨_, _, hx⟩
    rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨_, _, hx⟩
    rcases hIfSup _ _ _ _ hx with hx | hx
    · rw [mem_support_pure_iff] at hx; rw [hx]; exact ⟨hRefl, id⟩
    cases hE : P.kemEncaps bundle.pqspkB _ with
    | none => rw [hE] at hx; rw [mem_support_pure_iff] at hx; rw [hx]; exact ⟨hRefl, id⟩
    | some sc =>
      rw [hE] at hx; dsimp only at hx
      have hFin : ∀ peerPrincipal? isFreshPeer isIdealSend ekASk ekAPk ss kemCt ephASk ephAPk
          spkHon opkHon pqspkHon drKey rk1 ck1_0 mkSeed ck1_1 spqrSalt? pqRatchetMsg mk ad
          msgPlain roCache' rootRoCache',
          let y := finishAuthM5Send P sid pu.2 peerPrincipal? isFreshPeer isIdealSend bundle m0 m1
            ekASk ekAPk ss kemCt ephASk ephAPk spkHon opkHon pqspkHon
            drKey rk1 ck1_0 mkSeed ck1_1 spqrSalt? pqRatchetMsg mk ad
            (P.aeadEnc mk ad msgPlain) msgPlain roCache' rootRoCache' mst
          AuthHybridExtends P mst.hyb y.2.hyb ∧
          (ValidIdealAeadM5 P mst.hyb → ValidIdealAeadM5 P y.2.hyb) := by
        intro peerPrincipal? isFreshPeer isIdealSend ekASk ekAPk ss kemCt ephASk ephAPk
          spkHon opkHon pqspkHon drKey rk1 ck1_0 mkSeed ck1_1 spqrSalt? pqRatchetMsg mk ad
          msgPlain roCache' rootRoCache'
        unfold finishAuthM5Send; dsimp only
        cases peerPrincipal?.isSome <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
        · constructor
          · exact ⟨List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _,
              List.Sublist.refl _, List.sublist_cons_self _ _, List.sublist_cons_self _ _,
              List.Sublist.refl _⟩
          · intro hV s hs
            cases isIdealSend
            · exact hV s hs
            · rcases List.mem_cons.mp hs with rfl | hs'
              · rfl
              · exact hV s hs'
      have hPersist : ∀ rc rrc,
          AuthHybridExtends P mst.hyb
            { mst.hyb with base := { mst.hyb.base with roCache := rc, rootRoCache := rrc } } ∧
          (ValidIdealAeadM5 P mst.hyb → ValidIdealAeadM5 P
            { mst.hyb with base := { mst.hyb.base with roCache := rc, rootRoCache := rrc } }) :=
        fun _ _ => ⟨⟨List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _,
          List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _⟩, id⟩
      have hClose : ∀ {α : Type} (mx : ProbComp α) (k : α → ProbComp (AuthResponse × AuthM5State S)),
          x ∈ support (mx >>= k) → ∃ a, x ∈ support (k a) := by
        intro α mx k h; rw [MonadAttach.mem_support_bind] at h; exact ⟨h.choose, h.choose_spec.2⟩
      cases hFP : findHonestPrincipal P mst.hyb.base.principals bundle.ikB with
      | none =>
        rw [hFP] at hx
        simp only [Option.isSome_none, Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte, pure_bind] at hx
        rcases hClose _ _ hx with ⟨_, hx⟩; rcases hClose _ _ hx with ⟨_, hx⟩
        cases hSp : P.spqrInitSend _ _ with
        | none => rw [hSp, mem_support_pure_iff] at hx; rw [hx]; exact hPersist _ _
        | some sp => rw [hSp, mem_support_pure_iff] at hx; rw [hx]; exact hFin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      | some fp =>
        rw [hFP] at hx; dsimp only at hx
        simp only [Option.isSome_some, Bool.true_and] at hx
        by_cases hId : (!fp.2.corrupted ||
            (checkBundleSpkHonIdeal P mst.hyb.base.principals mst.hyb.base.spkBundles bundle &&
             (checkBundleProvenanceExact P mst.hyb.base.principals mst.hyb.base.spkBundles
               mst.hyb.base.opkEntries bundle).2.2)) = true
        · simp only [hId, ↓reduceIte, Bool.true_and, pure_bind] at hx
          rcases hClose _ _ hx with ⟨_, hx⟩
          cases hR : stage.idealRkSend <;> simp only [hR, ↓reduceIte, Bool.false_eq_true] at hx <;>
          · rcases hClose _ _ hx with ⟨_, hx⟩
            try (rcases hClose _ _ hx with ⟨_, hx⟩)
            cases hC : stage.idealCkSend <;> simp only [hC, ↓reduceIte, Bool.false_eq_true] at hx <;>
            · try (rcases hClose _ _ hx with ⟨_, hx⟩; rcases hClose _ _ hx with ⟨_, hx⟩)
              cases hSp : P.spqrInitSend _ _ with
              | none => rw [hSp, mem_support_pure_iff] at hx; rw [hx]; exact hPersist _ _
              | some sp =>
                rw [hSp] at hx; dsimp only at hx
                cases hM : stage.idealMkSend <;> simp only [hM, ↓reduceIte, Bool.false_eq_true] at hx
                · rw [mem_support_pure_iff] at hx; rw [hx]; exact hFin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                · rcases hClose _ _ hx with ⟨_, hx⟩; rw [mem_support_pure_iff] at hx; rw [hx]; exact hFin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        · have hIdF := Bool.eq_false_iff.mpr hId
          simp only [hIdF, Bool.false_eq_true, ↓reduceIte, Bool.false_and, pure_bind] at hx
          rcases hClose _ _ hx with ⟨_, hx⟩; rcases hClose _ _ hx with ⟨_, hx⟩
          cases hSp : P.spqrInitSend _ _ with
          | none => rw [hSp, mem_support_pure_iff] at hx; rw [hx]; exact hPersist _ _
          | some sp => rw [hSp, mem_support_pure_iff] at hx; rw [hx]; exact hFin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- `isAuthG3Abort` is monotone along any `authM5Step stage checkAuth`. -/
private theorem isAuthG3Abort_mono_authM5Step (stage : AuthM5Stage) (checkAuth : Bool)
    {S : Setup} (P : Primitives) (q : AuthQuery S) (mst : AuthM5State S)
    (hAb : isAuthG3Abort P mst.hyb = true) :
    ∀ x ∈ support (authM5Step stage checkAuth S P q mst),
      isAuthG3Abort P x.2.hyb = true := by
  intro x hx
  have hRefl : AuthHybridExtends P mst.hyb mst.hyb := AuthHybridExtends.refl P mst.hyb
  have hExt : AuthHybridExtends P mst.hyb x.2.hyb := by
    unfold authM5Step at hx
    by_cases hW : (checkAuth && mst.hyb.base.hasWonAuth) = true
    · simp only [hW, ↓reduceIte, mem_support_pure_iff] at hx; rw [hx]; exact hRefl
    · simp only [hW, Bool.false_eq_true, ↓reduceIte] at hx
      cases q with
      | sendOPK u i bundle m0 m1 =>
        dsimp only at hx
        split at hx
        · rw [mem_support_pure_iff] at hx; rw [hx]; exact hRefl
        · exact (authM5SendStep_ext_and_valid stage P _ u bundle m0 m1 mst x hx).1
      | sendNoOPK u i bundle m0 m1 =>
        dsimp only at hx
        split at hx
        · rw [mem_support_pure_iff] at hx; rw [hx]; exact hRefl
        · exact (authM5SendStep_ext_and_valid stage P _ u bundle m0 m1 mst x hx).1
      | recvOPK k j o msg =>
        dsimp only at hx
        split at hx; · rw [mem_support_pure_iff] at hx; rw [hx]; exact hRefl
        split at hx; · rw [mem_support_pure_iff] at hx; rw [hx]; exact hRefl
        split at hx; · rw [mem_support_pure_iff] at hx; rw [hx]; exact hRefl
        cases h1 : mst.hyb.base.principals.find? (fun (idx, _) => idx == k.val) with
        | none => rw [h1] at hx; rw [mem_support_pure_iff] at hx; rw [hx]; exact hRefl
        | some kP =>
          rw [h1] at hx
          cases h2 : mst.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
          | none => rw [h2] at hx; rw [mem_support_pure_iff] at hx; rw [hx]; exact hRefl
          | some bP =>
            rw [h2] at hx
            cases h3 : mst.hyb.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with
            | none => rw [h3] at hx; rw [mem_support_pure_iff] at hx; rw [hx]; exact hRefl
            | some oP =>
              rw [h3] at hx; dsimp only at hx
              split at hx; · rw [mem_support_pure_iff] at hx; rw [hx]; exact hRefl
              split at hx; · rw [mem_support_pure_iff] at hx; rw [hx]; exact hRefl
              cases h4 : P.kemDecaps bP.2.pqspkSk msg.hdr.kemCt with
              | none => rw [h4] at hx; rw [mem_support_pure_iff] at hx; rw [hx]; exact hRefl
              | some ss =>
                rw [h4] at hx; dsimp only at hx
                rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨⟨res?, _, _, _, _⟩, _, hx⟩
                rw [mem_support_pure_iff] at hx; rw [hx]
                have hOpkMapEq :
                    (mst.hyb.base.opkEntries.map (fun (idx, e) =>
                      if idx == (k.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e))).map
                      (fun (_, e) => P.pow8 e.opkPk) =
                    mst.hyb.base.opkEntries.map (fun (_, e) => P.pow8 e.opkPk) := by
                  rw [List.map_map]
                  refine List.map_congr_left (fun ⟨idx, e⟩ _ => ?_)
                  dsimp only [Function.comp]; split_ifs <;> rfl
                unfold finishAuthM5RecvOPK; dsimp only
                cases res? with
                | none =>
                  exact ⟨List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _,
                    List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _, List.sublist_cons_self _ _⟩
                | some _ =>
                  cases findHonestPrincipal P mst.hyb.base.principals msg.hdr.ikAPk with
                  | none =>
                    exact ⟨List.Sublist.refl _, List.Sublist.refl _, hOpkMapEq ▸ List.Sublist.refl _,
                      List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _, List.sublist_cons_self _ _⟩
                  | some sp =>
                    dsimp only; split_ifs <;>
                      exact ⟨List.Sublist.refl _, List.Sublist.refl _, hOpkMapEq ▸ List.Sublist.refl _,
                        List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _, List.sublist_cons_self _ _⟩
      | recvNoOPK k j l msg =>
        dsimp only at hx
        split at hx; · rw [mem_support_pure_iff] at hx; rw [hx]; exact hRefl
        split at hx; · rw [mem_support_pure_iff] at hx; rw [hx]; exact hRefl
        split at hx; · rw [mem_support_pure_iff] at hx; rw [hx]; exact hRefl
        cases h1 : mst.hyb.base.principals.find? (fun (idx, _) => idx == k.val) with
        | none => rw [h1] at hx; rw [mem_support_pure_iff] at hx; rw [hx]; exact hRefl
        | some kP =>
          rw [h1] at hx
          cases h2 : mst.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
          | none => rw [h2] at hx; rw [mem_support_pure_iff] at hx; rw [hx]; exact hRefl
          | some bP =>
            rw [h2] at hx; dsimp only at hx
            split at hx; · rw [mem_support_pure_iff] at hx; rw [hx]; exact hRefl
            cases h4 : P.kemDecaps bP.2.pqspkSk msg.hdr.kemCt with
            | none => rw [h4] at hx; rw [mem_support_pure_iff] at hx; rw [hx]; exact hRefl
            | some ss =>
              rw [h4] at hx; dsimp only at hx
              rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨⟨res?, _, _, _, _⟩, _, hx⟩
              rw [mem_support_pure_iff] at hx; rw [hx]
              unfold finishAuthM5RecvNoOPK; dsimp only
              cases res? with
              | none =>
                exact ⟨List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _,
                  List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _, List.sublist_cons_self _ _⟩
              | some _ =>
                cases findHonestPrincipal P mst.hyb.base.principals msg.hdr.ikAPk with
                | none =>
                  exact ⟨List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _,
                    List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _, List.sublist_cons_self _ _⟩
                | some sp =>
                  dsimp only; split_ifs <;>
                    exact ⟨List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _,
                      List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _, List.sublist_cons_self _ _⟩
      | initPrin u =>
        rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨⟨_, st'⟩, hq, hx⟩
        rw [mem_support_pure_iff] at hx; rw [hx]
        unfold pqxdhAuthImpl1KeyG at hq; rw [StateT.run_bind, StateT.run_get, pure_bind] at hq
        by_cases hA : (mst.hyb.base.principals.any (fun (idx, _) => idx == u.val)) = true
        · simp only [hA, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hq; rw [(Prod.mk.inj hq).2]; exact hRefl
        · simp only [Bool.eq_false_iff.mpr hA, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
            StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure, pure_bind,
            MonadAttach.mem_support_bind, mem_support_pure_iff] at hq
          rcases hq with ⟨_, _, hEq⟩; rw [(Prod.mk.inj hEq).2]
          exact ⟨List.sublist_cons_self _ _, List.Sublist.refl _, List.Sublist.refl _,
            List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _⟩
      | corruptIK u =>
        rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨⟨_, st'⟩, hq, hx⟩
        rw [mem_support_pure_iff] at hx; rw [hx]
        unfold pqxdhAuthImpl1KeyG at hq; rw [StateT.run_bind, StateT.run_get, pure_bind] at hq
        cases hF : mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
        | none =>
          simp only [hF, StateT.run_pure, mem_support_pure_iff] at hq; rw [(Prod.mk.inj hq).2]; exact hRefl
        | some _ =>
          simp only [hF, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
            mem_support_pure_iff] at hq; rw [(Prod.mk.inj hq).2]
          have hPrinMapEq :
              (mst.hyb.base.principals.map (fun (idx, e) =>
                if idx == u.val then (idx, { e with corrupted := true }) else (idx, e))).map
                (fun (_, e) => P.pow8 e.ikAPk) =
              mst.hyb.base.principals.map (fun (_, e) => P.pow8 e.ikAPk) := by
            rw [List.map_map]
            refine List.map_congr_left (fun ⟨idx, e⟩ _ => ?_)
            dsimp only [Function.comp]; split_ifs <;> rfl
          exact ⟨hPrinMapEq ▸ List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _,
            List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _⟩
      | genSPK u j =>
        rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨⟨_, st'⟩, hq, hx⟩
        rw [mem_support_pure_iff] at hx; rw [hx]
        unfold pqxdhAuthImpl1KeyG at hq; rw [StateT.run_bind, StateT.run_get, pure_bind] at hq
        by_cases hA : (mst.hyb.base.spkBundles.any (fun (k, _) => k == (u.val, j.val))) = true
        · simp only [hA, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hq; rw [(Prod.mk.inj hq).2]; exact hRefl
        · simp only [Bool.eq_false_iff.mpr hA, Bool.false_eq_true, ↓reduceIte] at hq
          cases hF : mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
          | none =>
            simp only [hF, StateT.run_pure, mem_support_pure_iff] at hq; rw [(Prod.mk.inj hq).2]; exact hRefl
          | some _ =>
            simp only [hF, StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
              StateT.run_pure, pure_bind, MonadAttach.mem_support_bind, mem_support_pure_iff] at hq
            rcases hq with ⟨_, _, _, _, _, _, _, _, hEq⟩; rw [(Prod.mk.inj hEq).2]
            exact ⟨List.Sublist.refl _, List.sublist_cons_self _ _, List.Sublist.refl _,
              List.sublist_cons_self _ _, List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _⟩
      | genOPK u j o =>
        rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨⟨_, st'⟩, hq, hx⟩
        rw [mem_support_pure_iff] at hx; rw [hx]
        unfold pqxdhAuthImpl1KeyG at hq; rw [StateT.run_bind, StateT.run_get, pure_bind] at hq
        by_cases hA : (mst.hyb.base.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val))) = true
        · simp only [hA, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hq; rw [(Prod.mk.inj hq).2]; exact hRefl
        · simp only [Bool.eq_false_iff.mpr hA, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
            StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure, pure_bind,
            MonadAttach.mem_support_bind, mem_support_pure_iff] at hq
          rcases hq with ⟨_, _, hEq⟩; rw [(Prod.mk.inj hEq).2]
          exact ⟨List.Sublist.refl _, List.Sublist.refl _, List.sublist_cons_self _ _,
            List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _⟩
      | registerKey sk =>
        rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨⟨_, st'⟩, hq, hx⟩
        rw [mem_support_pure_iff] at hx; rw [hx]
        unfold pqxdhAuthImpl1KeyG at hq; rw [StateT.run_bind, StateT.run_get, pure_bind] at hq
        cases hR : registerAdvKey P mst.hyb.base.advKeys sk with
        | none =>
          simp only [hR, StateT.run_pure, mem_support_pure_iff] at hq; rw [(Prod.mk.inj hq).2]; exact hRefl
        | some _ =>
          simp only [hR, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
            mem_support_pure_iff] at hq; rw [(Prod.mk.inj hq).2]
          exact ⟨List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _,
            List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _⟩
      | roQuery _ | roRootQuery _ _ =>
        rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨⟨_, st'⟩, hq, hx⟩
        rw [mem_support_pure_iff] at hx; rw [hx]
        unfold pqxdhAuthImpl1KeyG at hq; rw [StateT.run_bind, StateT.run_get, pure_bind] at hq
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
          StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure, pure_bind,
          MonadAttach.mem_support_bind, mem_support_pure_iff] at hq
        rcases hq with ⟨_, _, hEq⟩; rw [(Prod.mk.inj hEq).2]
        exact ⟨List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _,
          List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _⟩
      | revealDhSecrets =>
        rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨⟨_, st'⟩, hq, hx⟩
        rw [mem_support_pure_iff] at hx; rw [hx]
        unfold pqxdhAuthImpl1KeyG at hq; rw [StateT.run_bind, StateT.run_get, pure_bind] at hq
        simp only [↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hq; rw [(Prod.mk.inj hq).2]
        exact hRefl
  exact isAuthG3Abort_mono_of_extends P hExt hAb

private theorem evalDist_authM5_eq_half_of_abort (stage : AuthM5Stage) (checkAuth : Bool)
    {S : Setup} (P : Primitives) (secb : Bool) :
    ∀ (oa : OracleComp (unifSpec + authSpec S) Bool) (mst : AuthM5State S),
      isAuthG3Abort P mst.hyb = true →
      𝒟[(simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
            (StateT (AuthM5State S) ProbComp) + pqxdhAuthM5Impl1Key stage checkAuth S P) oa).run mst >>=
        fun p => finalizeAuthM5 S P checkAuth secb p.1 p.2] {true} = (2 : ℝ≥0∞)⁻¹ := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure b' =>
    intro mst hAb
    rw [simulateQ_pure, StateT.run_pure, pure_bind]
    unfold finalizeAuthM5
    unfold isAuthG3Abort at hAb
    simp only [hAb, ↓reduceIte, evalDist_unifBool_true]
  | query_bind t mx ih =>
    intro mst hAb
    rcases t with uq | gq
    · rw [simulateQ_run_query_inl_m, bind_assoc]
      exact evalDist_bind_true_eq_half_of_support_m _ _ (fun u _ => ih u mst hAb)
    · rw [simulateQ_run_query_inr_m, bind_assoc]
      exact evalDist_bind_true_eq_half_of_support_m _ _ (fun x hx =>
        ih x.1 x.2 (isAuthG3Abort_mono_authM5Step stage checkAuth P gq mst hAb x hx))

/-! ## Section 3: Six-way simultaneous up-to-bad coupling -/

/-- Synchronisation invariant across the 6 parallel executions before any abort or bad event:
    `mst1` (`.g3_8_send`, `checkAuth = true`), `mst2` (`.g4_fn`, `checkAuth = false`),
    `bs` (`runAuthM5B2Trace`), `bsStop` (`runAuthM5B2TraceStop`), `monA`, and `monB` (`unifCutoff = 0`). -/
structure SixWaySyncM5 {S : Setup} (b : QueryBudget) (P : Primitives)
    (remT remRR remS remR : ℕ)
    (mst1 mst2 : AuthM5State S) (bs bsStop : AuthM5B2TraceState S)
    (monA : AuthM5MonAState S) (monB : AuthM5MonBState S) : Prop where
  mst1_eq_monA : mst1 = monA.mst
  hyb_2        : mst2.hyb = mst1.hyb
  irc_2        : mst2.idealRootCache = mst1.idealRootCache
  hyb_bs       : bs.tr.mst.hyb = mst1.hyb
  irc_bs       : bs.tr.mst.idealRootCache = mst1.idealRootCache
  bsStop_eq    : bsStop = bs
  hyb_monB     : monB.mst.hyb = mst1.hyb
  irc_monB     : monB.mst.idealRootCache = mst1.idealRootCache
  nonB2_eq     : monB.nonB2RootKeys = bs.nonB2RootKeys
  invB2        : AuthM5B2RunInv S b P remT remRR remS remR bs
  clean        : AuthCleanSessionInvM5 P S mst1
  validAead    : ValidIdealAeadM5 P mst1.hyb
  notAbort     : isAuthG3Abort P mst1.hyb = false
  notDh1       : badAuthM5Dh1StrongLatched P b.q_total bs.tr = false
  b2HitEmpty   : bs.b2RootHitAtRec.isEmpty = true
  notForgedA   : monA.forgedA = false
  notForgedB   : monB.forgedBNoHit = false

private theorem sixWaySyncM5_hasWon_false {S : Setup} {b : QueryBudget} {P : Primitives}
    {remT remRR remS remR : ℕ} {mst1 mst2 : AuthM5State S} {bs bsStop : AuthM5B2TraceState S}
    {monA : AuthM5MonAState S} {monB : AuthM5MonBState S}
    (h : SixWaySyncM5 b P remT remRR remS remR mst1 mst2 bs bsStop monA monB) :
    hasBadSigAuth mst1.hyb = false ∧ hasKemPkCollisionAuth mst1.hyb = false ∧
      mst1.hyb.base.hasWonAuth = false := by
  have hAb := h.notAbort
  unfold isAuthG3Abort at hAb
  simp only [Bool.or_eq_false_iff] at hAb
  exact ⟨hAb.1.1.2, hAb.1.2, h.clean.no_false_win hAb.1.1.2 hAb.1.2⟩

/-- Core post-step dispatch: if any of the 5 terminal conditions fired (`isAuthG3Abort`,
    `badAuthM5Dh1StrongLatched`, `!b2RootHitAtRec.isEmpty`, `forgedA`, `forgedBNoHit`), close
    immediately; otherwise invoke the synchronous continuation `hSync`. -/
private theorem sixWay_dispatch_le {S : Setup} (b : QueryBudget) (P : Primitives)
    (dir : Bool)
    (e1 e2 eDh eStop eA eB : ProbComp Bool)
    (mst1' mst2' : AuthM5State S) (bs' bsStop' : AuthM5B2TraceState S)
    (monA' : AuthM5MonAState S) (monB' : AuthM5MonBState S)
    (remT' remRR' remS' remR' : ℕ)
    (hSyncEq :
      mst1' = monA'.mst → mst2'.hyb = mst1'.hyb → mst2'.idealRootCache = mst1'.idealRootCache →
      bs'.tr.mst.hyb = mst1'.hyb → bs'.tr.mst.idealRootCache = mst1'.idealRootCache →
      bsStop' = bs' → monB'.mst.hyb = mst1'.hyb → monB'.mst.idealRootCache = mst1'.idealRootCache →
      monB'.nonB2RootKeys = bs'.nonB2RootKeys →
      AuthM5B2RunInv S b P remT' remRR' remS' remR' bs' →
      AuthCleanSessionInvM5 P S mst1' →
      ValidIdealAeadM5 P mst1'.hyb →
      isAuthG3Abort P mst1'.hyb = false →
      badAuthM5Dh1StrongLatched P b.q_total bs'.tr = false →
      bs'.b2RootHitAtRec.isEmpty = true →
      monA'.forgedA = false →
      monB'.forgedBNoHit = false →
      𝒟[if dir then e1 else e2] {true} ≤
        𝒟[if dir then e2 else e1] {true} + 𝒟[eDh] {true} + 𝒟[eStop] {true} +
        𝒟[eA] {true} + 𝒟[eB] {true})
    (hAbort1 : isAuthG3Abort P mst1'.hyb = true → 𝒟[e1] {true} = (2 : ℝ≥0∞)⁻¹)
    (hAbort2 : isAuthG3Abort P mst2'.hyb = true → 𝒟[e2] {true} = (2 : ℝ≥0∞)⁻¹)
    (hDh1 : badAuthM5Dh1StrongLatched P b.q_total bs'.tr = true → 𝒟[eDh] {true} = 1)
    (hStop1 : isAuthG3Abort P bsStop'.tr.mst.hyb = false →
      badAuthM5Dh1StrongLatched P b.q_total bsStop'.tr = false →
      (!bsStop'.b2RootHitAtRec.isEmpty) = true → 𝒟[eStop] {true} = 1)
    (hFA1 : monA'.forgedA = true → 𝒟[eA] {true} = 1)
    (hFB1 : monB'.forgedBNoHit = true → 𝒟[eB] {true} = 1)
    (hE1 : mst1' = monA'.mst)
    (hE2 : mst2'.hyb = mst1'.hyb) (hI2 : mst2'.idealRootCache = mst1'.idealRootCache)
    (hEB : bs'.tr.mst.hyb = mst1'.hyb) (hIB : bs'.tr.mst.idealRootCache = mst1'.idealRootCache)
    (hBS : bsStop' = bs')
    (hEM : monB'.mst.hyb = mst1'.hyb) (hIM : monB'.mst.idealRootCache = mst1'.idealRootCache)
    (hNB : monB'.nonB2RootKeys = bs'.nonB2RootKeys)
    (hInvB2' : AuthM5B2RunInv S b P remT' remRR' remS' remR' bs')
    (hCl' : AuthCleanSessionInvM5 P S mst1')
    (hVA' : ValidIdealAeadM5 P mst1'.hyb) :
    𝒟[if dir then e1 else e2] {true} ≤
      𝒟[if dir then e2 else e1] {true} + 𝒟[eDh] {true} + 𝒟[eStop] {true} +
      𝒟[eA] {true} + 𝒟[eB] {true} := by
  by_cases hAb : isAuthG3Abort P mst1'.hyb = true
  · have hAb2 : isAuthG3Abort P mst2'.hyb = true := by rw [hE2]; exact hAb
    have h1 := hAbort1 hAb; have h2 := hAbort2 hAb2
    cases dir <;> simp only [↓reduceIte, Bool.false_eq_true, h1, h2] <;>
      exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
        (le_add_of_le_of_nonneg le_rfl zero_le) zero_le) zero_le) zero_le
  have hAbF : isAuthG3Abort P mst1'.hyb = false := Bool.eq_false_iff.mpr hAb
  by_cases hDh : badAuthM5Dh1StrongLatched P b.q_total bs'.tr = true
  · rw [hDh1 hDh]
    calc 𝒟[if dir then e1 else e2] {true} ≤ 1 := MeasureTheory.prob_le_one
      _ ≤ 𝒟[if dir then e2 else e1] {true} + 1 + 𝒟[eStop] {true} + 𝒟[eA] {true} + 𝒟[eB] {true} := by
          exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
            (le_add_of_nonneg_left zero_le) zero_le) zero_le) zero_le
  have hDhF : badAuthM5Dh1StrongLatched P b.q_total bs'.tr = false := Bool.eq_false_iff.mpr hDh
  by_cases hHit : bs'.b2RootHitAtRec.isEmpty = false
  · have hNE : (!bsStop'.b2RootHitAtRec.isEmpty) = true := by rw [hBS, hHit]; rfl
    have hAbS : isAuthG3Abort P bsStop'.tr.mst.hyb = false := by rw [hBS, hEB]; exact hAbF
    have hDhS : badAuthM5Dh1StrongLatched P b.q_total bsStop'.tr = false := by rw [hBS]; exact hDhF
    rw [hStop1 hAbS hDhS hNE]
    calc 𝒟[if dir then e1 else e2] {true} ≤ 1 := MeasureTheory.prob_le_one
      _ ≤ 𝒟[if dir then e2 else e1] {true} + 𝒟[eDh] {true} + 1 + 𝒟[eA] {true} + 𝒟[eB] {true} := by
          exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
            (le_add_of_nonneg_left zero_le) zero_le) zero_le
  have hHitT : bs'.b2RootHitAtRec.isEmpty = true := Bool.eq_true_of_not_eq_false hHit
  by_cases hA : monA'.forgedA = true
  · rw [hFA1 hA]
    calc 𝒟[if dir then e1 else e2] {true} ≤ 1 := MeasureTheory.prob_le_one
      _ ≤ 𝒟[if dir then e2 else e1] {true} + 𝒟[eDh] {true} + 𝒟[eStop] {true} + 1 + 𝒟[eB] {true} := by
          exact le_add_of_le_of_nonneg (le_add_of_nonneg_left zero_le) zero_le
  have hAF : monA'.forgedA = false := Bool.eq_false_iff.mpr hA
  by_cases hB : monB'.forgedBNoHit = true
  · rw [hFB1 hB]
    calc 𝒟[if dir then e1 else e2] {true} ≤ 1 := MeasureTheory.prob_le_one
      _ ≤ 𝒟[if dir then e2 else e1] {true} + 𝒟[eDh] {true} + 𝒟[eStop] {true} + 𝒟[eA] {true} + 1 :=
          le_add_of_nonneg_left zero_le
  have hBF : monB'.forgedBNoHit = false := Bool.eq_false_iff.mpr hB
  exact hSyncEq hE1 hE2 hI2 hEB hIB hBS hEM hIM hNB hInvB2' hCl' hVA' hAbF hDhF hHitT hAF hBF

private theorem validIdealAead_of_same_ideal {S : Setup} {P : Primitives}
    {h1 h2 : AuthHybridState S} (hEq : h2.idealSessions = h1.idealSessions)
    (hV : ValidIdealAeadM5 P h1) : ValidIdealAeadM5 P h2 := by
  intro s hs; rw [hEq] at hs; exact hV s hs

private theorem authCleanSessionInvM5_of_hyb_eq {S : Setup} {P : Primitives}
    {m1 m2 : AuthM5State S} (hEq : m2.hyb = m1.hyb)
    (hC : AuthCleanSessionInvM5 P S m1) : AuthCleanSessionInvM5 P S m2 where
  bundles_canon := by rw [hEq]; exact hC.bundles_canon
  bundles_nodup := by rw [hEq]; exact hC.bundles_nodup
  principals_nodup := by rw [hEq]; exact hC.principals_nodup
  sessions_inv := by rw [hEq]; exact hC.sessions_inv
  no_false_win := by rw [hEq]; exact hC.no_false_win

private theorem validIdealAead_sendStep {S : Setup} (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (mst : AuthM5State S) (hV : ValidIdealAeadM5 P mst.hyb) :
    ∀ x ∈ support (authM5SendStep .g4_fn S P sid u bundle m0 m1 mst),
      ValidIdealAeadM5 P x.2.hyb :=
  fun x hx => (authM5SendStep_ext_and_valid .g4_fn P sid u bundle m0 m1 mst x hx).2 hV

private theorem authM5Step_g4_ignore_mkc_other (S : Setup) (P : Primitives)
    (q : AuthQuery S)
    (hOther : ¬isAuthSendQuery (.inr q) ∧ ¬isAuthRecvQuery (.inr q))
    (m1 m2 : AuthM5State S) (hH : m2.hyb = m1.hyb) :
    authM5Step .g4_fn false S P q m2 =
      (fun x => (x.1, { x.2 with idealRootCache := m2.idealRootCache, mkSaltCache := m2.mkSaltCache })) <$>
        authM5Step .g4_fn false S P q m1 := by
  cases q with
  | sendOPK _ _ _ _ _ => exact (hOther.1 trivial).elim
  | sendNoOPK _ _ _ _ _ => exact (hOther.1 trivial).elim
  | recvOPK _ _ _ _ => exact (hOther.2 trivial).elim
  | recvNoOPK _ _ _ _ => exact (hOther.2 trivial).elim
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
    | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
    unfold authM5Step
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, hH, map_bind, map_pure]

/-- `authM5MonBSendStep 0` matches `authM5B2SendStep` on `(resp, hyb, idealRootCache, nonB2RootKeys)`. -/
private theorem authM5MonBSendStep_zero_eq_map (S : Setup) (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (bs : AuthM5B2TraceState S) (bSt : AuthM5MonBState S)
    (hH : bSt.mst.hyb = bs.tr.mst.hyb) (hNB : bSt.nonB2RootKeys = bs.nonB2RootKeys) :
    authM5MonBSendStep 0 S P sid u bundle m0 m1 bSt =
      (fun x => (x.1, {
        mst := { x.2.tr.mst with idealRootCache := bSt.mst.idealRootCache, mkSaltCache := bSt.mst.mkSaltCache }
        sendCount := bSt.sendCount + 1
        recvCount := bSt.recvCount
        nonB2RootKeys := x.2.nonB2RootKeys
        forgedBNoHit := bSt.forgedBNoHit })) <$>
      authM5B2SendStep S P sid u bundle m0 m1 bs := by
  let f : AuthResponse × AuthM5B2TraceState S → AuthResponse × AuthM5MonBState S :=
    fun x => (x.1, {
      mst := { x.2.tr.mst with idealRootCache := bSt.mst.idealRootCache, mkSaltCache := bSt.mst.mkSaltCache }
      sendCount := bSt.sendCount + 1
      recvCount := bSt.recvCount
      nonB2RootKeys := x.2.nonB2RootKeys
      forgedBNoHit := bSt.forgedBNoHit })
  have hIfEq : ∀ (c : Bool) (t1 e1 : ProbComp (AuthResponse × AuthM5MonBState S))
      (t2 e2 : ProbComp (AuthResponse × AuthM5B2TraceState S)),
      t1 = f <$> t2 → e1 = f <$> e2 → (if c then t1 else e1) = f <$> (if c then t2 else e2) := by
    intro c t1 e1 t2 e2 ht he; cases c <;> simp only [↓reduceIte, Bool.false_eq_true] <;> assumption
  have hPureBump : (pure (AuthResponse.noneResp,
      { bSt with sendCount := bSt.sendCount + 1, nonB2RootKeys := bs.nonB2RootKeys }) : ProbComp _) =
      f <$> pure (AuthResponse.noneResp, bs) := by
    rw [map_pure]; dsimp only [f]
    congr 1; congr 1; congr 1
    exact authM5State_ext hH rfl rfl
  have hFin : ∀ uE pp isF isId ek ekP ss ct eph ephP sH oH pH dk rk ck ms cn sq pq mk ad act mp rc rrc,
      finishAuthM5Send P sid uE pp isF isId bundle m0 m1 ek ekP ss ct eph ephP sH oH pH
        dk rk ck ms cn sq pq mk ad act mp rc rrc bSt.mst =
      (fun x => (x.1, { x.2 with idealRootCache := bSt.mst.idealRootCache, mkSaltCache := bSt.mst.mkSaltCache }))
        (finishAuthM5Send P sid uE pp isF isId bundle m0 m1 ek ekP ss ct eph ephP sH oH pH
          dk rk ck ms cn sq pq mk ad act mp rc rrc bs.tr.mst) := by
    intro uE pp isF isId ek ekP ss ct eph ephP sH oH pH dk rk ck ms cn sq pq mk ad act mp rc rrc
    unfold finishAuthM5Send; rw [hH]; cases pp.isSome <;> rfl
  change authM5MonBSendStep 0 S P sid u bundle m0 m1 bSt = f <$> authM5B2SendStep S P sid u bundle m0 m1 bs
  unfold authM5MonBSendStep authM5B2SendStep; dsimp only
  rw [hH, hNB]
  refine hIfEq _ _ _ _ _ hPureBump (hIfEq _ _ _ _ _ hPureBump ?_)
  cases bs.tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
  | none => exact hPureBump
  | some pu =>
    dsimp only
    refine hIfEq _ _ _ _ _ hPureBump (hIfEq _ _ _ _ _ hPureBump ?_)
    simp only [map_bind]
    refine bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => ?_
    refine hIfEq _ _ _ _ _ hPureBump ?_
    cases P.kemEncaps bundle.pqspkB _ with
    | none => exact hPureBump
    | some sc =>
      dsimp only
      cases hFP : findHonestPrincipal P bs.tr.mst.hyb.base.principals bundle.ikB with
      | none =>
        simp only [Option.isSome_none, Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
          map_bind, pure_bind]
        refine bind_congr fun drP => bind_congr fun rkP => ?_
        cases P.spqrInitSend drP.1.pqrKey _ with
        | none => rw [map_pure]
        | some sp =>
          rcases sp with ⟨_, spqrSalt?, pqRatchetMsg⟩; dsimp only
          rw [map_pure]; dsimp only [f]; rw [hFin]
      | some fp =>
        simp only [Option.isSome_some, Bool.true_and]
        by_cases hId : (!fp.2.corrupted ||
            (checkBundleSpkHonIdeal P bs.tr.mst.hyb.base.principals bs.tr.mst.hyb.base.spkBundles bundle &&
             (checkBundleProvenanceExact P bs.tr.mst.hyb.base.principals bs.tr.mst.hyb.base.spkBundles
               bs.tr.mst.hyb.base.opkEntries bundle).2.2)) = true
        · simp only [hId, ↓reduceIte, map_bind, pure_bind]
          refine bind_congr fun dk => bind_congr fun r => bind_congr fun c =>
            bind_congr fun ms => bind_congr fun cn => ?_
          cases P.spqrInitSend dk.pqrKey _ with
          | none => rw [map_pure]
          | some sp =>
            rcases sp with ⟨_, spqrSalt?, pqRatchetMsg⟩; dsimp only
            simp only [map_bind]
            refine bind_congr fun mk => ?_
            simp only [Nat.not_lt_zero, decide_false, Bool.and_false, Bool.false_eq_true,
              ↓reduceIte, map_pure]
            dsimp only [f]; rw [hFin]
        · have hIdF := Bool.eq_false_iff.mpr hId
          simp only [hIdF, Bool.false_eq_true, ↓reduceIte, map_bind, pure_bind]
          refine bind_congr fun drP => bind_congr fun rkP => ?_
          cases P.spqrInitSend drP.1.pqrKey _ with
          | none => rw [map_pure]
          | some sp =>
            rcases sp with ⟨_, spqrSalt?, pqRatchetMsg⟩; dsimp only
            simp only [Nat.not_lt_zero, decide_false, Bool.and_false, Bool.false_eq_true,
              ↓reduceIte, map_pure]
            dsimp only [f]; rw [hFin]

/-- `authM5SendStep .g4_fn` matches `authM5B2SendStep` on `(resp, hyb, idealRootCache, mkSaltCache)`. -/
private theorem authM5SendStep_g4_eq_map_b2 (S : Setup) (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (bs : AuthM5B2TraceState S) (mst : AuthM5State S)
    (hH : mst.hyb = bs.tr.mst.hyb) :
    authM5SendStep .g4_fn S P sid u bundle m0 m1 mst =
      (fun x => (x.1, { x.2.tr.mst with idealRootCache := mst.idealRootCache, mkSaltCache := mst.mkSaltCache })) <$>
      authM5B2SendStep S P sid u bundle m0 m1 bs := by
  let f : AuthResponse × AuthM5B2TraceState S → AuthResponse × AuthM5State S :=
    fun x => (x.1, { x.2.tr.mst with idealRootCache := mst.idealRootCache, mkSaltCache := mst.mkSaltCache })
  have hIfEq : ∀ (c : Bool) (t1 e1 : ProbComp (AuthResponse × AuthM5State S))
      (t2 e2 : ProbComp (AuthResponse × AuthM5B2TraceState S)),
      t1 = f <$> t2 → e1 = f <$> e2 → (if c then t1 else e1) = f <$> (if c then t2 else e2) := by
    intro c t1 e1 t2 e2 ht he; cases c <;> simp only [↓reduceIte, Bool.false_eq_true] <;> assumption
  have hPureMst : (pure (AuthResponse.noneResp, mst) : ProbComp _) = f <$> pure (AuthResponse.noneResp, bs) := by
    rw [map_pure]; congr 1
    exact Prod.ext rfl (authM5State_ext hH rfl rfl)
  have hFin : ∀ uE pp isF isId ek ekP ss ct eph ephP sH oH pH dk rk ck ms cn sq pq mk ad act mp rc rrc,
      finishAuthM5Send P sid uE pp isF isId bundle m0 m1 ek ekP ss ct eph ephP sH oH pH
        dk rk ck ms cn sq pq mk ad act mp rc rrc mst =
      (fun x => (x.1, { x.2 with idealRootCache := mst.idealRootCache, mkSaltCache := mst.mkSaltCache }))
        (finishAuthM5Send P sid uE pp isF isId bundle m0 m1 ek ekP ss ct eph ephP sH oH pH
          dk rk ck ms cn sq pq mk ad act mp rc rrc bs.tr.mst) := by
    intro uE pp isF isId ek ekP ss ct eph ephP sH oH pH dk rk ck ms cn sq pq mk ad act mp rc rrc
    unfold finishAuthM5Send; rw [hH]; cases pp.isSome <;> rfl
  change authM5SendStep .g4_fn S P sid u bundle m0 m1 mst = f <$> authM5B2SendStep S P sid u bundle m0 m1 bs
  unfold authM5SendStep authM5B2SendStep
  simp only [AuthM5Stage.idealFreshAead, AuthM5Stage.idealRkSend, AuthM5Stage.idealCkSend,
    AuthM5Stage.idealMkSend, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
  rw [hH]
  refine hIfEq _ _ _ _ _ hPureMst (hIfEq _ _ _ _ _ hPureMst ?_)
  cases bs.tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
  | none => exact hPureMst
  | some pu =>
    dsimp only
    refine hIfEq _ _ _ _ _ hPureMst (hIfEq _ _ _ _ _ hPureMst ?_)
    simp only [map_bind]
    refine bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => ?_
    refine hIfEq _ _ _ _ _ hPureMst ?_
    cases P.kemEncaps bundle.pqspkB _ with
    | none => exact hPureMst
    | some sc =>
      dsimp only
      cases hFP : findHonestPrincipal P bs.tr.mst.hyb.base.principals bundle.ikB with
      | none =>
        simp only [Option.isSome_none, Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
          map_bind, pure_bind]
        refine bind_congr fun drP => bind_congr fun rkP => ?_
        cases P.spqrInitSend drP.1.pqrKey _ with
        | none => rw [map_pure]
        | some sp =>
          rcases sp with ⟨_, spqrSalt?, pqRatchetMsg⟩; dsimp only
          rw [map_pure]
          exact congrArg pure (hFin pu.2 _ _ _ _ _ _ _ _ _ _ _ _ drP.1 rkP.1.1 rkP.1.2 _ _ spqrSalt? pqRatchetMsg _ _ _ _ drP.2 rkP.2)
      | some fp =>
        simp only [Option.isSome_some, Bool.true_and]
        by_cases hId : (!fp.2.corrupted ||
            (checkBundleSpkHonIdeal P bs.tr.mst.hyb.base.principals bs.tr.mst.hyb.base.spkBundles bundle &&
             (checkBundleProvenanceExact P bs.tr.mst.hyb.base.principals bs.tr.mst.hyb.base.spkBundles
               bs.tr.mst.hyb.base.opkEntries bundle).2.2)) = true
        · simp only [hId, ↓reduceIte, map_bind, pure_bind]
          refine bind_congr fun dk => bind_congr fun r => bind_congr fun c =>
            bind_congr fun ms => bind_congr fun cn => ?_
          cases P.spqrInitSend dk.pqrKey _ with
          | none => rw [map_pure]
          | some sp =>
            rcases sp with ⟨_, spqrSalt?, pqRatchetMsg⟩; dsimp only
            simp only [map_bind]
            refine bind_congr fun mk => ?_
            rw [map_pure]
            exact congrArg pure (hFin pu.2 _ _ _ _ _ _ _ _ _ _ _ _ dk r c ms cn spqrSalt? pqRatchetMsg mk _ _ _ _ _)
        · have hIdF := Bool.eq_false_iff.mpr hId
          simp only [hIdF, Bool.false_eq_true, ↓reduceIte, map_bind, pure_bind]
          refine bind_congr fun drP => bind_congr fun rkP => ?_
          cases P.spqrInitSend drP.1.pqrKey _ with
          | none => rw [map_pure]
          | some sp =>
            rcases sp with ⟨_, spqrSalt?, pqRatchetMsg⟩; dsimp only
            rw [map_pure]
            exact congrArg pure (hFin pu.2 _ _ _ _ _ _ _ _ _ _ _ _ drP.1 rkP.1.1 rkP.1.2 _ _ spqrSalt? pqRatchetMsg _ _ _ _ drP.2 rkP.2)

/-- Step-level coupling for non-send, non-recv queries. -/
private theorem sixWay_step_basic_le {S : Setup} (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (dir : Bool) (q : AuthQuery S)
    (hOther : ¬isAuthSendQuery (.inr q) ∧ ¬isAuthRecvQuery (.inr q))
    (remT remRR remS remR : ℕ)
    (mst1 mst2 : AuthM5State S) (bs bsStop : AuthM5B2TraceState S)
    (monA : AuthM5MonAState S) (monB : AuthM5MonBState S)
    (hSync : SixWaySyncM5 b P (remT + 1) remRR remS remR mst1 mst2 bs bsStop monA monB)
    (hRoRootPos : isAuthRoRootQuery (.inr q) → 0 < remRR)
    (hSendPos : isAuthSendQuery (.inr q) → 0 < remS)
    (hRecvPos : isAuthRecvQuery (.inr q) → 0 < remR)
    (k1 k2 : AuthResponse × AuthM5State S → ProbComp Bool)
    (kDh kStop : AuthResponse × AuthM5B2TraceState S → ProbComp Bool)
    (kA : AuthResponse × AuthM5MonAState S → ProbComp Bool)
    (kB : AuthResponse × AuthM5MonBState S → ProbComp Bool)
    (hNext : ∀ r m1' m2' bs' bsS' mA' mB',
      SixWaySyncM5 b P remT
        (if isAuthRoRootQuery (S := S) (.inr q) then remRR - 1 else remRR)
        (if isAuthSendQuery (S := S) (.inr q) then remS - 1 else remS)
        (if isAuthRecvQuery (S := S) (.inr q) then remR - 1 else remR)
        m1' m2' bs' bsS' mA' mB' →
      𝒟[if dir then k1 (r, m1') else k2 (r, m2')] {true} ≤
        𝒟[if dir then k2 (r, m2') else k1 (r, m1')] {true} + 𝒟[kDh (r, bs')] {true} +
        𝒟[kStop (r, bsS')] {true} + 𝒟[kA (r, mA')] {true} + 𝒟[kB (r, mB')] {true})
    (hAbort1 : ∀ r m', isAuthG3Abort P m'.hyb = true → 𝒟[k1 (r, m')] {true} = (2 : ℝ≥0∞)⁻¹)
    (hAbort2 : ∀ r m', isAuthG3Abort P m'.hyb = true → 𝒟[k2 (r, m')] {true} = (2 : ℝ≥0∞)⁻¹)
    (hDh1 : ∀ r bs',
      AuthM5B2RunInv S b P remT
        (if isAuthRoRootQuery (S := S) (.inr q) then remRR - 1 else remRR)
        (if isAuthSendQuery (S := S) (.inr q) then remS - 1 else remS)
        (if isAuthRecvQuery (S := S) (.inr q) then remR - 1 else remR) bs' →
      badAuthM5Dh1StrongLatched P b.q_total bs'.tr = true → 𝒟[kDh (r, bs')] {true} = 1)
    (hStop1 : ∀ r bsS',
      isAuthG3Abort P bsS'.tr.mst.hyb = false →
      badAuthM5Dh1StrongLatched P b.q_total bsS'.tr = false →
      (!bsS'.b2RootHitAtRec.isEmpty) = true → 𝒟[kStop (r, bsS')] {true} = 1)
    (hFA1 : ∀ r mA', mA'.forgedA = true → 𝒟[kA (r, mA')] {true} = 1)
    (hFB1 : ∀ r mB', mB'.forgedBNoHit = true → 𝒟[kB (r, mB')] {true} = 1) :
    let s1 := authM5Step .g3_8_send true S P q mst1 >>= k1
    let s2 := authM5Step .g4_fn false S P q mst2 >>= k2
    𝒟[if dir then s1 else s2] {true} ≤
      𝒟[if dir then s2 else s1] {true} +
      𝒟[authM5B2StepCore false none sampleBytes32 S P q bs >>= kDh] {true} +
      𝒟[authM5B2StepStop false none sampleBytes32 S P q bsStop >>= kStop] {true} +
      𝒟[authM5MonAStep S P q monA >>= kA] {true} +
      𝒟[authM5MonBStep 0 S P q monB >>= kB] {true} := by
  have ⟨hBadF, hColF, hWonF⟩ := sixWaySyncM5_hasWon_false hSync
  have hStopEq : authM5B2StepStop false none sampleBytes32 S P q bsStop =
      authM5B2StepCore false none sampleBytes32 S P q bs := by
    rw [hSync.bsStop_eq]; unfold authM5B2StepStop
    simp only [hSync.b2HitEmpty, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [hStopEq]
  have h1Eq : authM5Step .g3_8_send true S P q mst1 = authM5Step .g4_fn false S P q mst1 := by
    cases q with
    | sendOPK _ _ _ _ _ => exact (hOther.1 trivial).elim
    | sendNoOPK _ _ _ _ _ => exact (hOther.1 trivial).elim
    | recvOPK _ _ _ _ => exact (hOther.2 trivial).elim
    | recvNoOPK _ _ _ _ => exact (hOther.2 trivial).elim
    | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
      | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
      unfold authM5Step; simp only [hWonF, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rfl
  have h2Eq : authM5Step .g4_fn false S P q mst2 =
      (fun x => (x.1, { x.2 with idealRootCache := mst2.idealRootCache, mkSaltCache := mst2.mkSaltCache })) <$>
        authM5Step .g4_fn false S P q mst1 :=
    authM5Step_g4_ignore_mkc_other S P q hOther mst1 mst2 hSync.hyb_2
  have hAEq : authM5MonAStep S P q monA =
      (fun x => (x.1, { monA with mst := x.2 })) <$> authM5Step .g4_fn false S P q mst1 := by
    cases q with
    | sendOPK _ _ _ _ _ => exact (hOther.1 trivial).elim
    | sendNoOPK _ _ _ _ _ => exact (hOther.1 trivial).elim
    | recvOPK _ _ _ _ => exact (hOther.2 trivial).elim
    | recvNoOPK _ _ _ _ => exact (hOther.2 trivial).elim
    | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
      | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
      unfold authM5MonAStep; dsimp only; rw [← hSync.mst1_eq_monA, map_eq_bind_pure_comp]
      exact bind_congr fun _ => rfl
  have hStepClean := (authM5Step_forcedNone_clean_and_eq .g4_fn rfl S P hP q mst1 hSync.clean hBadF hColF).2
  have hIdlPres : ∀ x ∈ support (authM5Step .g4_fn false S P q mst1),
      x.2.hyb.idealSessions = mst1.hyb.idealSessions := by
    intro x hx
    cases q with
    | sendOPK _ _ _ _ _ => exact (hOther.1 trivial).elim
    | sendNoOPK _ _ _ _ _ => exact (hOther.1 trivial).elim
    | recvOPK _ _ _ _ => exact (hOther.2 trivial).elim
    | recvNoOPK _ _ _ _ => exact (hOther.2 trivial).elim
    | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
      | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
      unfold authM5Step at hx
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, MonadAttach.mem_support_bind,
        mem_support_pure_iff] at hx
      rcases hx with ⟨_, _, rfl⟩; rfl
  have hBsEq : authM5Step .g4_fn false S P q bs.tr.mst =
      (fun x => (x.1, { x.2 with idealRootCache := bs.tr.mst.idealRootCache, mkSaltCache := bs.tr.mst.mkSaltCache })) <$>
        authM5Step .g4_fn false S P q mst1 :=
    authM5Step_g4_ignore_mkc_other S P q hOther mst1 bs.tr.mst hSync.hyb_bs
  have hMonBEq : authM5Step .g4_fn false S P q monB.mst =
      (fun x => (x.1, { x.2 with idealRootCache := monB.mst.idealRootCache, mkSaltCache := monB.mst.mkSaltCache })) <$>
        authM5Step .g4_fn false S P q mst1 :=
    authM5Step_g4_ignore_mkc_other S P q hOther mst1 monB.mst hSync.hyb_monB
  have hCoreWrap : ∃ (fBs : AuthResponse × AuthM5State S → AuthM5B2TraceState S)
      (fMB : AuthResponse × AuthM5State S → AuthM5MonBState S),
      authM5B2StepCore false none sampleBytes32 S P q bs =
        (fun x => (x.1, fBs x)) <$> authM5Step .g4_fn false S P q mst1 ∧
      authM5MonBStep 0 S P q monB =
        (fun x => (x.1, fMB x)) <$> authM5Step .g4_fn false S P q mst1 ∧
      (∀ x, (fBs x).tr.mst.hyb = x.2.hyb ∧
        (fBs x).tr.mst.idealRootCache = bs.tr.mst.idealRootCache ∧
        (fMB x).mst.hyb = x.2.hyb ∧
        (fMB x).mst.idealRootCache = monB.mst.idealRootCache ∧
        (fMB x).nonB2RootKeys = (fBs x).nonB2RootKeys ∧
        (fMB x).forgedBNoHit = monB.forgedBNoHit) := by
    cases q with
    | sendOPK _ _ _ _ _ => exact (hOther.1 trivial).elim
    | sendNoOPK _ _ _ _ _ => exact (hOther.1 trivial).elim
    | recvOPK _ _ _ _ => exact (hOther.2 trivial).elim
    | recvNoOPK _ _ _ _ => exact (hOther.2 trivial).elim
    | corruptIK u =>
      refine ⟨fun x => { bs with
          tr := { bs.tr with
            mst := { x.2 with idealRootCache := bs.tr.mst.idealRootCache, mkSaltCache := bs.tr.mst.mkSaltCache }
            latchedDh1 := latchDh1M5ForPrincipal S P u.val bs.tr.mst.hyb.base
              bs.tr.advRoLog bs.tr.sendRecs bs.tr.respRecs bs.tr.latchedDh1 }
          b2SrcHitLatched := match bs.tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
            | some (_, uEntry) =>
              if !uEntry.corrupted then
                ((bs.b2SrcRecs.filter (fun r =>
                  r.uIdx == u.val && bs.nonB2RootKeys.contains r.rkStar)).map (·.srcSlot)) ++ bs.b2SrcHitLatched
              else bs.b2SrcHitLatched
            | none => bs.b2SrcHitLatched },
        fun x => { monB with mst := { x.2 with idealRootCache := monB.mst.idealRootCache, mkSaltCache := monB.mst.mkSaltCache } },
        ?_, ?_, fun x => ⟨rfl, rfl, rfl, rfl, hSync.nonB2_eq, rfl⟩⟩
      · unfold authM5B2StepCore; dsimp only; rw [hBsEq]; rw [bind_map_left, map_eq_bind_pure_comp]; exact bind_congr fun _ => rfl
      · unfold authM5MonBStep; dsimp only; rw [hMonBEq]; rw [bind_map_left, map_eq_bind_pure_comp]; exact bind_congr fun _ => rfl
    | roQuery secrets =>
      refine ⟨fun x => { bs with tr := { bs.tr with
          mst := { x.2 with idealRootCache := bs.tr.mst.idealRootCache, mkSaltCache := bs.tr.mst.mkSaltCache },
          advRoLog := secrets :: bs.tr.advRoLog } },
        fun x => { monB with mst := { x.2 with idealRootCache := monB.mst.idealRootCache, mkSaltCache := monB.mst.mkSaltCache } },
        ?_, ?_, fun x => ⟨rfl, rfl, rfl, rfl, hSync.nonB2_eq, rfl⟩⟩
      · unfold authM5B2StepCore; dsimp only; rw [hBsEq]; rw [bind_map_left, map_eq_bind_pure_comp]; exact bind_congr fun _ => rfl
      · unfold authM5MonBStep; dsimp only; rw [hMonBEq]; rw [bind_map_left, map_eq_bind_pure_comp]; exact bind_congr fun _ => rfl
    | roRootQuery rk dh =>
      refine ⟨fun x => { bs with
          tr := { bs.tr with mst := { x.2 with idealRootCache := bs.tr.mst.idealRootCache, mkSaltCache := bs.tr.mst.mkSaltCache } },
          nonB2RootKeys := rk :: bs.nonB2RootKeys },
        fun x => { monB with
          mst := { x.2 with idealRootCache := monB.mst.idealRootCache, mkSaltCache := monB.mst.mkSaltCache },
          nonB2RootKeys := rk :: monB.nonB2RootKeys },
        ?_, ?_, fun x => ⟨rfl, rfl, rfl, rfl, congrArg (rk :: ·) hSync.nonB2_eq, rfl⟩⟩
      · unfold authM5B2StepCore; dsimp only; rw [hBsEq]; rw [bind_map_left, map_eq_bind_pure_comp]; exact bind_congr fun _ => rfl
      · unfold authM5MonBStep; dsimp only; rw [hMonBEq]; rw [bind_map_left, map_eq_bind_pure_comp]; exact bind_congr fun _ => rfl
    | initPrin _ | genSPK _ _ | genOPK _ _ _ | registerKey _ | revealDhSecrets =>
      refine ⟨fun x => { bs with tr := { bs.tr with
          mst := { x.2 with idealRootCache := bs.tr.mst.idealRootCache, mkSaltCache := bs.tr.mst.mkSaltCache } } },
        fun x => { monB with mst := { x.2 with idealRootCache := monB.mst.idealRootCache, mkSaltCache := monB.mst.mkSaltCache } },
        ?_, ?_, fun x => ⟨rfl, rfl, rfl, rfl, hSync.nonB2_eq, rfl⟩⟩
      · unfold authM5B2StepCore; dsimp only; rw [hBsEq]; rw [bind_map_left, map_eq_bind_pure_comp]; exact bind_congr fun _ => rfl
      · unfold authM5MonBStep; dsimp only; rw [hMonBEq]; rw [bind_map_left, map_eq_bind_pure_comp]; exact bind_congr fun _ => rfl
  rcases hCoreWrap with ⟨fBs, fMB, hB2M, hMBM, hFields⟩
  have hIrcPres : ∀ x ∈ support (authM5Step .g4_fn false S P q mst1),
      x.2.idealRootCache = mst1.idealRootCache := by
    intro x hx
    cases q with
    | sendOPK _ _ _ _ _ => exact (hOther.1 trivial).elim
    | sendNoOPK _ _ _ _ _ => exact (hOther.1 trivial).elim
    | recvOPK _ _ _ _ => exact (hOther.2 trivial).elim
    | recvNoOPK _ _ _ _ => exact (hOther.2 trivial).elim
    | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
      | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
      unfold authM5Step at hx
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, MonadAttach.mem_support_bind,
        mem_support_pure_iff] at hx
      rcases hx with ⟨_, _, rfl⟩; rfl
  dsimp only
  rw [h1Eq, h2Eq, hB2M, hAEq, hMBM]
  simp only [bind_map_left]
  have hIfPush : (if dir then authM5Step .g4_fn false S P q mst1 >>= k1
      else authM5Step .g4_fn false S P q mst1 >>= fun x => k2 (x.1, { x.2 with idealRootCache := mst2.idealRootCache, mkSaltCache := mst2.mkSaltCache })) =
      (authM5Step .g4_fn false S P q mst1 >>= fun x =>
        if dir then k1 x else k2 (x.1, { x.2 with idealRootCache := mst2.idealRootCache, mkSaltCache := mst2.mkSaltCache })) := by
    cases dir <;> rfl
  have hIfPush2 : (if dir then authM5Step .g4_fn false S P q mst1 >>= fun x => k2 (x.1, { x.2 with idealRootCache := mst2.idealRootCache, mkSaltCache := mst2.mkSaltCache })
      else authM5Step .g4_fn false S P q mst1 >>= k1) =
      (authM5Step .g4_fn false S P q mst1 >>= fun x =>
        if dir then k2 (x.1, { x.2 with idealRootCache := mst2.idealRootCache, mkSaltCache := mst2.mkSaltCache }) else k1 x) := by
    cases dir <;> rfl
  rw [hIfPush, hIfPush2]
  refine evalDist_bind_true_le_sum5 (authM5Step .g4_fn false S P q mst1) _ _ _ _ _ _ (fun x hx => ?_)
  have hB2Sup : (x.1, fBs x) ∈ support (authM5B2StepCore false none sampleBytes32 S P q bs) := by
    rw [hB2M, support_map]; exact Set.mem_image_of_mem _ hx
  have hInvB2' := (authM5B2StepCore_preserves_inv b P hP false none sampleBytes32 q
    remT remRR remS remR bs hSync.invB2 hRoRootPos hSendPos hRecvPos hB2Sup).1
  have hSubIf : ∀ (Q : Prop) [Decidable Q] (n : ℕ),
      (n - if Q then 1 else 0) = if Q then n - 1 else n := by
    intro Q _ n; split_ifs <;> omega
  rw [hSubIf, hSubIf, hSubIf] at hInvB2'
  rcases hFields x with ⟨hFBH, hFBI, hFMH, hFMI, hFNB, _⟩
  exact sixWay_dispatch_le b P dir (k1 x)
    (k2 (x.1, { x.2 with idealRootCache := mst2.idealRootCache, mkSaltCache := mst2.mkSaltCache }))
    (kDh (x.1, fBs x)) (kStop (x.1, fBs x)) (kA (x.1, { monA with mst := x.2 })) (kB (x.1, fMB x))
    x.2 { x.2 with idealRootCache := mst2.idealRootCache, mkSaltCache := mst2.mkSaltCache }
    (fBs x) (fBs x) { monA with mst := x.2 } (fMB x) _ _ _ _
    (fun h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 =>
      hNext x.1 _ _ _ _ _ _ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩)
    (hAbort1 x.1 _) (hAbort2 x.1 _) (hDh1 x.1 _ hInvB2') (hStop1 x.1 _) (hFA1 x.1 _) (hFB1 x.1 _)
    rfl rfl ((hSync.irc_2).trans (hIrcPres x hx).symm)
    hFBH (hFBI.trans ((hSync.irc_bs).trans (hIrcPres x hx).symm)) rfl
    hFMH (hFMI.trans ((hSync.irc_monB).trans (hIrcPres x hx).symm)) hFNB
    hInvB2' (hStepClean x hx) (validIdealAead_of_same_ideal (hIdlPres x hx) hSync.validAead)

/-- Step-level coupling for `sendOPK` and `sendNoOPK`. -/
private theorem sixWay_step_send_le {S : Setup} (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (dir : Bool) (q : AuthQuery S)
    (hSendQ : isAuthSendQuery (.inr q))
    (remT remRR remS remR : ℕ)
    (mst1 mst2 : AuthM5State S) (bs bsStop : AuthM5B2TraceState S)
    (monA : AuthM5MonAState S) (monB : AuthM5MonBState S)
    (hSync : SixWaySyncM5 b P (remT + 1) remRR remS remR mst1 mst2 bs bsStop monA monB)
    (hRoRootPos : isAuthRoRootQuery (.inr q) → 0 < remRR)
    (hSendPos : isAuthSendQuery (.inr q) → 0 < remS)
    (hRecvPos : isAuthRecvQuery (.inr q) → 0 < remR)
    (k1 k2 : AuthResponse × AuthM5State S → ProbComp Bool)
    (kDh kStop : AuthResponse × AuthM5B2TraceState S → ProbComp Bool)
    (kA : AuthResponse × AuthM5MonAState S → ProbComp Bool)
    (kB : AuthResponse × AuthM5MonBState S → ProbComp Bool)
    (hNext : ∀ r m1' m2' bs' bsS' mA' mB',
      SixWaySyncM5 b P remT
        (if isAuthRoRootQuery (S := S) (.inr q) then remRR - 1 else remRR)
        (if isAuthSendQuery (S := S) (.inr q) then remS - 1 else remS)
        (if isAuthRecvQuery (S := S) (.inr q) then remR - 1 else remR)
        m1' m2' bs' bsS' mA' mB' →
      𝒟[if dir then k1 (r, m1') else k2 (r, m2')] {true} ≤
        𝒟[if dir then k2 (r, m2') else k1 (r, m1')] {true} + 𝒟[kDh (r, bs')] {true} +
        𝒟[kStop (r, bsS')] {true} + 𝒟[kA (r, mA')] {true} + 𝒟[kB (r, mB')] {true})
    (hAbort1 : ∀ r m', isAuthG3Abort P m'.hyb = true → 𝒟[k1 (r, m')] {true} = (2 : ℝ≥0∞)⁻¹)
    (hAbort2 : ∀ r m', isAuthG3Abort P m'.hyb = true → 𝒟[k2 (r, m')] {true} = (2 : ℝ≥0∞)⁻¹)
    (hDh1 : ∀ r bs',
      AuthM5B2RunInv S b P remT
        (if isAuthRoRootQuery (S := S) (.inr q) then remRR - 1 else remRR)
        (if isAuthSendQuery (S := S) (.inr q) then remS - 1 else remS)
        (if isAuthRecvQuery (S := S) (.inr q) then remR - 1 else remR) bs' →
      badAuthM5Dh1StrongLatched P b.q_total bs'.tr = true → 𝒟[kDh (r, bs')] {true} = 1)
    (hStop1 : ∀ r bsS',
      isAuthG3Abort P bsS'.tr.mst.hyb = false →
      badAuthM5Dh1StrongLatched P b.q_total bsS'.tr = false →
      (!bsS'.b2RootHitAtRec.isEmpty) = true → 𝒟[kStop (r, bsS')] {true} = 1)
    (hFA1 : ∀ r mA', mA'.forgedA = true → 𝒟[kA (r, mA')] {true} = 1)
    (hFB1 : ∀ r mB', mB'.forgedBNoHit = true → 𝒟[kB (r, mB')] {true} = 1) :
    let s1 := authM5Step .g3_8_send true S P q mst1 >>= k1
    let s2 := authM5Step .g4_fn false S P q mst2 >>= k2
    𝒟[if dir then s1 else s2] {true} ≤
      𝒟[if dir then s2 else s1] {true} +
      𝒟[authM5B2StepCore false none sampleBytes32 S P q bs >>= kDh] {true} +
      𝒟[authM5B2StepStop false none sampleBytes32 S P q bsStop >>= kStop] {true} +
      𝒟[authM5MonAStep S P q monA >>= kA] {true} +
      𝒟[authM5MonBStep 0 S P q monB >>= kB] {true} := by
  have ⟨hBadF, hColF, hWonF⟩ := sixWaySyncM5_hasWon_false hSync
  have hStopEq : authM5B2StepStop false none sampleBytes32 S P q bsStop =
      authM5B2StepCore false none sampleBytes32 S P q bs := by
    rw [hSync.bsStop_eq]; unfold authM5B2StepStop
    simp only [hSync.b2HitEmpty, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [hStopEq]
  have hStepClean := (authM5Step_forcedNone_clean_and_eq .g4_fn rfl S P hP q mst1 hSync.clean hBadF hColF).2
  have hHelper : ∀ (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
      (h1 : authM5Step .g3_8_send true S P q mst1 = authM5SendStep .g4_fn S P sid u bundle m0 m1 mst1)
      (h2 : authM5Step .g4_fn false S P q mst2 = authM5SendStep .g4_fn S P sid u bundle m0 m1 mst2)
      (h3 : authM5B2StepCore false none sampleBytes32 S P q bs = authM5B2SendStep S P sid u bundle m0 m1 bs)
      (h4 : authM5MonAStep S P q monA =
        (fun x => (x.1, { monA with mst := x.2 })) <$> authM5SendStep .g4_fn S P sid u bundle m0 m1 mst1)
      (h5 : authM5MonBStep 0 S P q monB = authM5MonBSendStep 0 S P sid u bundle m0 m1 monB)
      (h6 : authM5Step .g4_fn false S P q mst1 = authM5SendStep .g4_fn S P sid u bundle m0 m1 mst1),
      𝒟[if dir then authM5Step .g3_8_send true S P q mst1 >>= k1 else authM5Step .g4_fn false S P q mst2 >>= k2] {true} ≤
        𝒟[if dir then authM5Step .g4_fn false S P q mst2 >>= k2 else authM5Step .g3_8_send true S P q mst1 >>= k1] {true} +
        𝒟[authM5B2StepCore false none sampleBytes32 S P q bs >>= kDh] {true} +
        𝒟[authM5B2StepCore false none sampleBytes32 S P q bs >>= kStop] {true} +
        𝒟[authM5MonAStep S P q monA >>= kA] {true} +
        𝒟[authM5MonBStep 0 S P q monB >>= kB] {true} := by
    intro sid u bundle m0 m1 h1 h2 h3 h4 h5 h6
    rw [h1, h2, h3, h4, h5]
    have hM1 := authM5SendStep_g4_eq_map_b2 S P sid u bundle m0 m1 bs mst1 hSync.hyb_bs.symm
    have hM2 := authM5SendStep_g4_eq_map_b2 S P sid u bundle m0 m1 bs mst2
      (hSync.hyb_2.trans hSync.hyb_bs.symm)
    have hMB := authM5MonBSendStep_zero_eq_map S P sid u bundle m0 m1 bs monB
      (hSync.hyb_monB.trans hSync.hyb_bs.symm) hSync.nonB2_eq
    rw [hM1, hM2, hMB]
    simp only [bind_map_left]
    let map1 : AuthResponse × AuthM5B2TraceState S → AuthResponse × AuthM5State S :=
      fun x => (x.1, { x.2.tr.mst with idealRootCache := mst1.idealRootCache, mkSaltCache := mst1.mkSaltCache })
    let map2 : AuthResponse × AuthM5B2TraceState S → AuthResponse × AuthM5State S :=
      fun x => (x.1, { x.2.tr.mst with idealRootCache := mst2.idealRootCache, mkSaltCache := mst2.mkSaltCache })
    let mapA : AuthResponse × AuthM5B2TraceState S → AuthResponse × AuthM5MonAState S :=
      fun x => (x.1, { monA with mst := (map1 x).2 })
    let mapB : AuthResponse × AuthM5B2TraceState S → AuthResponse × AuthM5MonBState S :=
      fun x => (x.1, {
        mst := { x.2.tr.mst with idealRootCache := monB.mst.idealRootCache, mkSaltCache := monB.mst.mkSaltCache }
        sendCount := monB.sendCount + 1
        recvCount := monB.recvCount
        nonB2RootKeys := x.2.nonB2RootKeys
        forgedBNoHit := monB.forgedBNoHit })
    have hIf1 : (if dir then authM5B2SendStep S P sid u bundle m0 m1 bs >>= fun x => k1 (map1 x)
        else authM5B2SendStep S P sid u bundle m0 m1 bs >>= fun x => k2 (map2 x)) =
        (authM5B2SendStep S P sid u bundle m0 m1 bs >>= fun x => if dir then k1 (map1 x) else k2 (map2 x)) := by
      cases dir <;> rfl
    have hIf2 : (if dir then authM5B2SendStep S P sid u bundle m0 m1 bs >>= fun x => k2 (map2 x)
        else authM5B2SendStep S P sid u bundle m0 m1 bs >>= fun x => k1 (map1 x)) =
        (authM5B2SendStep S P sid u bundle m0 m1 bs >>= fun x => if dir then k2 (map2 x) else k1 (map1 x)) := by
      cases dir <;> rfl
    rw [hIf1, hIf2]
    refine evalDist_bind_true_le_sum5 (authM5B2SendStep S P sid u bundle m0 m1 bs) _ _ _ _ _ _ (fun x hx => ?_)
    have hB2Sup : x ∈ support (authM5B2StepCore false none sampleBytes32 S P q bs) := by rw [h3]; exact hx
    have hInvB2' := (authM5B2StepCore_preserves_inv b P hP false none sampleBytes32 q
      remT remRR remS remR bs hSync.invB2 hRoRootPos hSendPos hRecvPos hB2Sup).1
    have hSubIf : ∀ (Q : Prop) [Decidable Q] (n : ℕ),
        (n - if Q then 1 else 0) = if Q then n - 1 else n := by
      intro Q _ n; split_ifs <;> omega
    rw [hSubIf, hSubIf, hSubIf] at hInvB2'
    have hM1Sup : map1 x ∈ support (authM5SendStep .g4_fn S P sid u bundle m0 m1 mst1) := by
      rw [hM1, support_map]; exact Set.mem_image_of_mem _ hx
    have hCl' : AuthCleanSessionInvM5 P S (map1 x).2 := hStepClean _ (by rw [h6]; exact hM1Sup)
    have hVA' : ValidIdealAeadM5 P (map1 x).2.hyb := validIdealAead_sendStep P sid u bundle m0 m1 mst1 hSync.validAead _ hM1Sup
    have hBsIrc : x.2.tr.mst.idealRootCache = bs.tr.mst.idealRootCache := by
      have hIfSup : ∀ {α : Type} (c : Bool) (t e : ProbComp α) (y : α),
          y ∈ support (if c then t else e) → y ∈ support t ∨ y ∈ support e := by
        intro α c t e y hy; cases c <;> simp only [↓reduceIte, Bool.false_eq_true] at hy
        · exact Or.inr hy
        · exact Or.inl hy
      unfold authM5B2SendStep at hx; dsimp only at hx
      rcases hIfSup _ _ _ _ hx with hx | hx; · rw [mem_support_pure_iff] at hx; rw [hx]
      rcases hIfSup _ _ _ _ hx with hx | hx; · rw [mem_support_pure_iff] at hx; rw [hx]
      cases hU : bs.tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
      | none => rw [hU] at hx; rw [mem_support_pure_iff] at hx; rw [hx]
      | some pu =>
        rw [hU] at hx; dsimp only at hx
        rcases hIfSup _ _ _ _ hx with hx | hx; · rw [mem_support_pure_iff] at hx; rw [hx]
        rcases hIfSup _ _ _ _ hx with hx | hx; · rw [mem_support_pure_iff] at hx; rw [hx]
        iterate 4 (rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨_, _, hx⟩)
        rcases hIfSup _ _ _ _ hx with hx | hx; · rw [mem_support_pure_iff] at hx; rw [hx]
        cases hE : P.kemEncaps bundle.pqspkB _ with
        | none => rw [hE] at hx; rw [mem_support_pure_iff] at hx; rw [hx]
        | some sc =>
          rw [hE] at hx; dsimp only at hx
          have hFinishNonId : ∀ {α β : Type} (m1 : ProbComp α) (m2 : α → ProbComp β)
              (f : α → β → ProbComp (AuthResponse × AuthM5B2TraceState S)),
              x ∈ support (m1 >>= fun a => m2 a >>= fun b => f a b) →
              (∀ a b, x ∈ support (f a b) → x.2.tr.mst.idealRootCache = bs.tr.mst.idealRootCache) →
              x.2.tr.mst.idealRootCache = bs.tr.mst.idealRootCache := by
            intro _ _ _ _ _ h hF
            rw [MonadAttach.mem_support_bind] at h; rcases h with ⟨a, _, h⟩
            rw [MonadAttach.mem_support_bind] at h; rcases h with ⟨b, _, h⟩
            exact hF a b h
          cases hFP : findHonestPrincipal P bs.tr.mst.hyb.base.principals bundle.ikB with
          | none =>
            rw [hFP] at hx
            simp only [Option.isSome_none, Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte, pure_bind] at hx
            refine hFinishNonId _ _ _ hx (fun _ _ h => ?_)
            cases hSp : P.spqrInitSend _ _ with
            | none => rw [hSp, mem_support_pure_iff] at h; rw [h]
            | some _ => rw [hSp] at h; dsimp only at h; rw [mem_support_pure_iff] at h; rw [h]; unfold finishAuthM5Send; rfl
          | some fp =>
            rw [hFP] at hx; dsimp only at hx; simp only [Option.isSome_some, Bool.true_and] at hx
            by_cases hId : (!fp.2.corrupted ||
                (checkBundleSpkHonIdeal P bs.tr.mst.hyb.base.principals bs.tr.mst.hyb.base.spkBundles bundle &&
                 (checkBundleProvenanceExact P bs.tr.mst.hyb.base.principals bs.tr.mst.hyb.base.spkBundles
                   bs.tr.mst.hyb.base.opkEntries bundle).2.2)) = true
            · simp only [hId, ↓reduceIte, pure_bind] at hx
              iterate 5 (rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨_, _, hx⟩)
              cases hSp : P.spqrInitSend _ _ with
              | none => rw [hSp, mem_support_pure_iff] at hx; rw [hx]
              | some _ =>
                rw [hSp] at hx; dsimp only at hx
                rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨_, _, hx⟩
                rw [mem_support_pure_iff] at hx; rw [hx]; unfold finishAuthM5Send; rfl
            · simp only [Bool.eq_false_iff.mpr hId, Bool.false_eq_true, ↓reduceIte, pure_bind] at hx
              refine hFinishNonId _ _ _ hx (fun _ _ h => ?_)
              cases hSp : P.spqrInitSend _ _ with
              | none => rw [hSp, mem_support_pure_iff] at h; rw [h]
              | some _ => rw [hSp] at h; dsimp only at h; rw [mem_support_pure_iff] at h; rw [h]; unfold finishAuthM5Send; rfl
    exact sixWay_dispatch_le b P dir (k1 (map1 x)) (k2 (map2 x)) (kDh x) (kStop x)
      (kA (mapA x)) (kB (mapB x)) (map1 x).2 (map2 x).2 x.2 x.2 (mapA x).2 (mapB x).2 _ _ _ _
      (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 =>
        hNext x.1 _ _ _ _ _ _ ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17⟩)
      (hAbort1 x.1 _) (hAbort2 x.1 _) (hDh1 x.1 _ hInvB2') (hStop1 x.1 _) (hFA1 x.1 _) (hFB1 x.1 _)
      rfl rfl hSync.irc_2 rfl (hBsIrc.trans hSync.irc_bs) rfl rfl hSync.irc_monB rfl
      hInvB2' hCl' hVA'
  have hEarlySend :
      authM5Step .g3_8_send true S P q mst1 = pure (.noneResp, mst1) →
      authM5Step .g4_fn false S P q mst2 = pure (.noneResp, mst2) →
      authM5B2StepCore false none sampleBytes32 S P q bs = pure (.noneResp, bs) →
      authM5MonAStep S P q monA = pure (.noneResp, monA) →
      authM5MonBStep 0 S P q monB = pure (.noneResp, { monB with sendCount := monB.sendCount + 1 }) →
      𝒟[if dir then authM5Step .g3_8_send true S P q mst1 >>= k1 else authM5Step .g4_fn false S P q mst2 >>= k2] {true} ≤
        𝒟[if dir then authM5Step .g4_fn false S P q mst2 >>= k2 else authM5Step .g3_8_send true S P q mst1 >>= k1] {true} +
        𝒟[authM5B2StepCore false none sampleBytes32 S P q bs >>= kDh] {true} +
        𝒟[authM5B2StepCore false none sampleBytes32 S P q bs >>= kStop] {true} +
        𝒟[authM5MonAStep S P q monA >>= kA] {true} +
        𝒟[authM5MonBStep 0 S P q monB >>= kB] {true} := by
    intro h1 h2 h3 h4 h5
    rw [h1, h2, h3, h4, h5]; simp only [pure_bind]
    have hInvB2' := (authM5B2StepCore_preserves_inv b P hP false none sampleBytes32 q
      remT remRR remS remR bs hSync.invB2 hRoRootPos hSendPos hRecvPos (by rw [h3, mem_support_pure_iff])).1
    have hSubIf : ∀ (Q : Prop) [Decidable Q] (n : ℕ),
        (n - if Q then 1 else 0) = if Q then n - 1 else n := by intro Q _ n; split_ifs <;> omega
    rw [hSubIf, hSubIf, hSubIf] at hInvB2'
    exact hNext .noneResp mst1 mst2 bs bs monA { monB with sendCount := monB.sendCount + 1 }
      ⟨hSync.mst1_eq_monA, hSync.hyb_2, hSync.irc_2, hSync.hyb_bs, hSync.irc_bs, rfl,
        hSync.hyb_monB, hSync.irc_monB, hSync.nonB2_eq, hInvB2', hSync.clean, hSync.validAead,
        hSync.notAbort, hSync.notDh1, hSync.b2HitEmpty, hSync.notForgedA, hSync.notForgedB⟩
  cases q with
  | sendOPK u i bundle m0 m1 =>
    by_cases hOpt : bundle.opkB?.isNone = true
    · exact hEarlySend
        (by unfold authM5Step; simp only [hWonF, Bool.true_and, Bool.false_eq_true, ↓reduceIte, hOpt])
        (by unfold authM5Step; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, hOpt])
        (by unfold authM5B2StepCore; simp only [hOpt, ↓reduceIte])
        (by unfold authM5MonAStep authM5Step; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, hOpt, pure_bind])
        (by unfold authM5MonBStep; simp only [hOpt, ↓reduceIte])
    · have hOptF : bundle.opkB?.isNone = false := Bool.eq_false_iff.mpr hOpt
      exact hHelper (.sendOPK u i) u bundle m0 m1
        (by unfold authM5Step; simp only [hWonF, Bool.true_and, Bool.false_eq_true, ↓reduceIte, hOptF]; rfl)
        (by unfold authM5Step; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, hOptF])
        (by unfold authM5B2StepCore; simp only [hOptF, Bool.false_eq_true, ↓reduceIte])
        (by unfold authM5MonAStep authM5Step; rw [← hSync.mst1_eq_monA]
            simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, hOptF,
                map_eq_bind_pure_comp]; exact bind_congr fun _ => rfl)
        (by unfold authM5MonBStep; simp only [hOptF, Bool.false_eq_true, ↓reduceIte])
        (by unfold authM5Step; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, hOptF])
  | sendNoOPK u i bundle m0 m1 =>
    by_cases hOpt : bundle.opkB?.isSome = true
    · exact hEarlySend
        (by unfold authM5Step; simp only [hWonF, Bool.true_and, Bool.false_eq_true, ↓reduceIte, hOpt])
        (by unfold authM5Step; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, hOpt])
        (by unfold authM5B2StepCore; simp only [hOpt, ↓reduceIte])
        (by unfold authM5MonAStep authM5Step; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, hOpt, pure_bind])
        (by unfold authM5MonBStep; simp only [hOpt, ↓reduceIte])
    · have hOptF : bundle.opkB?.isSome = false := Bool.eq_false_iff.mpr hOpt
      exact hHelper (.sendNoOPK u i) u bundle m0 m1
        (by unfold authM5Step; simp only [hWonF, Bool.true_and, Bool.false_eq_true, ↓reduceIte, hOptF]; rfl)
        (by unfold authM5Step; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, hOptF])
        (by unfold authM5B2StepCore; simp only [hOptF, Bool.false_eq_true, ↓reduceIte])
        (by unfold authM5MonAStep authM5Step; rw [← hSync.mst1_eq_monA]
            simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, hOptF,
                map_eq_bind_pure_comp]; exact bind_congr fun _ => rfl)
        (by unfold authM5MonBStep; simp only [hOptF, Bool.false_eq_true, ↓reduceIte])
        (by unfold authM5Step; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, hOptF])
  | _ => exact (by simp [isAuthSendQuery] at hSendQ)

/-- Shared schedule-level 6-way coupling for both `recvOPK` and `recvNoOPK` once the handshake
    header and KEM decapsulation succeed. -/
private theorem sixWay_recvSchedule_le {S : Setup} (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (dir : Bool)
    (q : AuthQuery S) (kVal jVal : ℕ) (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry)
    (opkPk? : Option Bytes) (secrets : Bytes) (msg : PreKeyMsg)
    (remT remRR remS remR : ℕ)
    (mst1 mst2 : AuthM5State S) (bs : AuthM5B2TraceState S)
    (monA : AuthM5MonAState S) (monB : AuthM5MonBState S)
    (hSync : SixWaySyncM5 b P (remT + 1) remRR remS remR mst1 mst2 bs bs monA monB)
    (hRoRootPos : isAuthRoRootQuery (.inr q) → 0 < remRR)
    (hSendPos : isAuthSendQuery (.inr q) → 0 < remS)
    (hRecvPos : isAuthRecvQuery (.inr q) → 0 < remR)
    (rKem : _root_.SignalPqxdh.Security.RecvKemRecord)
    (fin1 fin2 : AuthM5RecvScheduleRes S → AuthResponse × AuthM5State S)
    (finB2 : AuthM5B2RecvSchedRes S → AuthResponse × AuthM5B2TraceState S)
    (finA : AuthM5RecvScheduleRes S × Bool → AuthResponse × AuthM5MonAState S)
    (finB : AuthM5RecvScheduleRes S × List Bytes × Bool → AuthResponse × AuthM5MonBState S)
    (k1 k2 : AuthResponse × AuthM5State S → ProbComp Bool)
    (kDh kStop : AuthResponse × AuthM5B2TraceState S → ProbComp Bool)
    (kA : AuthResponse × AuthM5MonAState S → ProbComp Bool)
    (kB : AuthResponse × AuthM5MonBState S → ProbComp Bool)
    (hFinAgree : ∀ res? rc rrc irc mkc1 nb b2s b2h fA fB,
      let sr1 : AuthM5RecvScheduleRes S := (res?, rc, rrc, irc, mkc1)
      let sr2 : AuthM5RecvScheduleRes S := (res?, rc, rrc, irc, mst2.mkSaltCache)
      let srB2 : AuthM5RecvScheduleRes S := (res?, rc, rrc, irc, bs.tr.mst.mkSaltCache)
      let srMB : AuthM5RecvScheduleRes S := (res?, rc, rrc, irc, monB.mst.mkSaltCache)
      let f1 := fin1 sr1
      let f2 := fin2 sr2
      let fB2 := finB2 (srB2, nb, b2s, b2h)
      let fMA := finA (sr1, fA)
      let fMB := finB (srMB, nb, fB)
      (sr2 ∈ support (evalAuthM5RecvSchedule .g4_fn P
        { mst2 with hyb := { mst2.hyb with recvKemRecs := rKem :: mst2.hyb.recvKemRecs } }
        kEntry bEntry opkPk? secrets msg)) →
      ((srB2, nb, b2s, b2h) ∈ support (evalAuthM5B2RecvSchedule false none sampleBytes32 P
        { bs with tr := { bs.tr with mst := { bs.tr.mst with hyb :=
            { bs.tr.mst.hyb with recvKemRecs := rKem :: bs.tr.mst.hyb.recvKemRecs } } } }
        kVal jVal kEntry bEntry opkPk? secrets msg)) →
      f1.1 = f2.1 ∧ fB2.1 = f2.1 ∧ fMA.1 = f2.1 ∧ fMB.1 = f2.1 ∧
      f1.2 = fMA.2.mst ∧
      f2.2.hyb = f1.2.hyb ∧ f2.2.idealRootCache = f1.2.idealRootCache ∧
      fB2.2.tr.mst.hyb = f1.2.hyb ∧ fB2.2.tr.mst.idealRootCache = f1.2.idealRootCache ∧
      fMB.2.mst.hyb = f1.2.hyb ∧ fMB.2.mst.idealRootCache = f1.2.idealRootCache ∧
      fMB.2.nonB2RootKeys = fB2.2.nonB2RootKeys ∧
      fMA.2.forgedA = fA ∧ fMB.2.forgedBNoHit = fB ∧
      AuthCleanSessionInvM5 P S f1.2 ∧
      ValidIdealAeadM5 P f1.2.hyb ∧
      fB2 ∈ support (authM5B2StepCore false none sampleBytes32 S P q bs))
    (hAbFin : ∀ res1? res2? rc rrc irc mkc1,
      isAuthG3Abort P (fin1 (none, rc, rrc, irc, mkc1)).2.hyb = true →
      isAuthG3Abort P (fin1 (res1?, rc, rrc, irc, mkc1)).2.hyb = true ∧
      isAuthG3Abort P (fin2 (res2?, rc, rrc, irc, mst2.mkSaltCache)).2.hyb = true)
    (hB2HitField : ∀ res? rc rrc irc nb b2s b2h,
      (finB2 ((res?, rc, rrc, irc, bs.tr.mst.mkSaltCache), nb, b2s, b2h)).2.b2RootHitAtRec = b2h)
    (hNext : ∀ r m1' m2' bs' bsS' mA' mB',
      SixWaySyncM5 b P remT
        (if isAuthRoRootQuery (S := S) (.inr q) then remRR - 1 else remRR)
        (if isAuthSendQuery (S := S) (.inr q) then remS - 1 else remS)
        (if isAuthRecvQuery (S := S) (.inr q) then remR - 1 else remR)
        m1' m2' bs' bsS' mA' mB' →
      𝒟[if dir then k1 (r, m1') else k2 (r, m2')] {true} ≤
        𝒟[if dir then k2 (r, m2') else k1 (r, m1')] {true} + 𝒟[kDh (r, bs')] {true} +
        𝒟[kStop (r, bsS')] {true} + 𝒟[kA (r, mA')] {true} + 𝒟[kB (r, mB')] {true})
    (hAbort1 : ∀ r m', isAuthG3Abort P m'.hyb = true → 𝒟[k1 (r, m')] {true} = (2 : ℝ≥0∞)⁻¹)
    (hAbort2 : ∀ r m', isAuthG3Abort P m'.hyb = true → 𝒟[k2 (r, m')] {true} = (2 : ℝ≥0∞)⁻¹)
    (hDh1 : ∀ r bs',
      AuthM5B2RunInv S b P remT
        (if isAuthRoRootQuery (S := S) (.inr q) then remRR - 1 else remRR)
        (if isAuthSendQuery (S := S) (.inr q) then remS - 1 else remS)
        (if isAuthRecvQuery (S := S) (.inr q) then remR - 1 else remR) bs' →
      badAuthM5Dh1StrongLatched P b.q_total bs'.tr = true → 𝒟[kDh (r, bs')] {true} = 1)
    (hStop1 : ∀ r bsS',
      isAuthG3Abort P bsS'.tr.mst.hyb = false →
      badAuthM5Dh1StrongLatched P b.q_total bsS'.tr = false →
      (!bsS'.b2RootHitAtRec.isEmpty) = true → 𝒟[kStop (r, bsS')] {true} = 1)
    (hFA1 : ∀ r mA', mA'.forgedA = true → 𝒟[kA (r, mA')] {true} = 1)
    (hFB1 : ∀ r mB', mB'.forgedBNoHit = true → 𝒟[kB (r, mB')] {true} = 1) :
    let hstDec1 := { mst1.hyb with recvKemRecs := rKem :: mst1.hyb.recvKemRecs }
    let hstDec2 := { mst2.hyb with recvKemRecs := rKem :: mst2.hyb.recvKemRecs }
    let hstDecB := { bs.tr.mst.hyb with recvKemRecs := rKem :: bs.tr.mst.hyb.recvKemRecs }
    let hstDecA := { monA.mst.hyb with recvKemRecs := rKem :: monA.mst.hyb.recvKemRecs }
    let hstDecM := { monB.mst.hyb with recvKemRecs := rKem :: monB.mst.hyb.recvKemRecs }
    let s1 := evalAuthM5RecvSchedule .g3_8_send P { mst1 with hyb := hstDec1 } kEntry bEntry opkPk? secrets msg >>= fun r => k1 (fin1 r)
    let s2 := evalAuthM5RecvSchedule .g4_fn P { mst2 with hyb := hstDec2 } kEntry bEntry opkPk? secrets msg >>= fun r => k2 (fin2 r)
    𝒟[if dir then s1 else s2] {true} ≤
      𝒟[if dir then s2 else s1] {true} +
      𝒟[evalAuthM5B2RecvSchedule false none sampleBytes32 P
          { bs with tr := { bs.tr with mst := { bs.tr.mst with hyb := hstDecB } } }
          kVal jVal kEntry bEntry opkPk? secrets msg >>= fun r => kDh (finB2 r)] {true} +
      𝒟[evalAuthM5B2RecvSchedule false none sampleBytes32 P
          { bs with tr := { bs.tr with mst := { bs.tr.mst with hyb := hstDecB } } }
          kVal jVal kEntry bEntry opkPk? secrets msg >>= fun r => kStop (finB2 r)] {true} +
      𝒟[evalAuthM5MonARecvSchedule P { monA.mst with hyb := hstDecA } kEntry bEntry opkPk? secrets msg >>= fun r => kA (finA r)] {true} +
      𝒟[evalAuthM5MonBRecvSchedule P { monB with mst := { monB.mst with hyb := hstDecM } } kEntry bEntry opkPk? secrets msg >>= fun r => kB (finB r)] {true} := by
  intro hstDec1 hstDec2 hstDecB hstDecA hstDecM s1 s2
  have hSubIf : ∀ (Q : Prop) [Decidable Q] (n : ℕ),
      (n - if Q then 1 else 0) = if Q then n - 1 else n := by intro Q _ n; split_ifs <;> omega
  have hCloseSync : ∀ res? rc rrc irc mkc1 nb b2s b2h fA fB,
      ((res?, rc, rrc, irc, mst2.mkSaltCache) ∈ support (evalAuthM5RecvSchedule .g4_fn P { mst2 with hyb := hstDec2 } kEntry bEntry opkPk? secrets msg)) →
      (((res?, rc, rrc, irc, bs.tr.mst.mkSaltCache), nb, b2s, b2h) ∈ support (evalAuthM5B2RecvSchedule false none sampleBytes32 P
        { bs with tr := { bs.tr with mst := { bs.tr.mst with hyb := hstDecB } } } kVal jVal kEntry bEntry opkPk? secrets msg)) →
      𝒟[if dir then k1 (fin1 (res?, rc, rrc, irc, mkc1)) else k2 (fin2 (res?, rc, rrc, irc, mst2.mkSaltCache))] {true} ≤
        𝒟[if dir then k2 (fin2 (res?, rc, rrc, irc, mst2.mkSaltCache)) else k1 (fin1 (res?, rc, rrc, irc, mkc1))] {true} +
        𝒟[kDh (finB2 ((res?, rc, rrc, irc, bs.tr.mst.mkSaltCache), nb, b2s, b2h))] {true} +
        𝒟[kStop (finB2 ((res?, rc, rrc, irc, bs.tr.mst.mkSaltCache), nb, b2s, b2h))] {true} +
        𝒟[kA (finA ((res?, rc, rrc, irc, mkc1), fA))] {true} +
        𝒟[kB (finB ((res?, rc, rrc, irc, monB.mst.mkSaltCache), nb, fB))] {true} := by
    intro res? rc rrc irc mkc1 nb b2s b2h fA fB hSup2 hSupB2
    rcases hFinAgree res? rc rrc irc mkc1 nb b2s b2h fA fB hSup2 hSupB2 with
      ⟨hR1, hRB2, hRA, hRB, hM1A, hH2, hI2, hHB, hIB, hHM, hIM, hNB, hFAEq, hFBEq, hCl', hVA', hB2Step⟩
    have hInvB2' := (authM5B2StepCore_preserves_inv b P hP false none sampleBytes32 q
      remT remRR remS remR bs hSync.invB2 hRoRootPos hSendPos hRecvPos hB2Step).1
    rw [hSubIf, hSubIf, hSubIf] at hInvB2'
    exact sixWay_dispatch_le b P dir
      (k1 (fin1 (res?, rc, rrc, irc, mkc1))) (k2 (fin2 (res?, rc, rrc, irc, mst2.mkSaltCache)))
      (kDh (finB2 ((res?, rc, rrc, irc, bs.tr.mst.mkSaltCache), nb, b2s, b2h)))
      (kStop (finB2 ((res?, rc, rrc, irc, bs.tr.mst.mkSaltCache), nb, b2s, b2h)))
      (kA (finA ((res?, rc, rrc, irc, mkc1), fA)))
      (kB (finB ((res?, rc, rrc, irc, monB.mst.mkSaltCache), nb, fB)))
      (fin1 (res?, rc, rrc, irc, mkc1)).2 (fin2 (res?, rc, rrc, irc, mst2.mkSaltCache)).2
      (finB2 ((res?, rc, rrc, irc, bs.tr.mst.mkSaltCache), nb, b2s, b2h)).2
      (finB2 ((res?, rc, rrc, irc, bs.tr.mst.mkSaltCache), nb, b2s, b2h)).2
      (finA ((res?, rc, rrc, irc, mkc1), fA)).2
      (finB ((res?, rc, rrc, irc, monB.mst.mkSaltCache), nb, fB)).2 _ _ _ _
      (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 => by
        have hN := hNext (fin2 (res?, rc, rrc, irc, mst2.mkSaltCache)).1 _ _ _ _ _ _
          ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17⟩
        have hF1 : ((fin2 (res?, rc, rrc, irc, mst2.mkSaltCache)).1, (fin1 (res?, rc, rrc, irc, mkc1)).2) =
            fin1 (res?, rc, rrc, irc, mkc1) := Prod.ext hR1.symm rfl
        have hF2 : ((fin2 (res?, rc, rrc, irc, mst2.mkSaltCache)).1, (fin2 (res?, rc, rrc, irc, mst2.mkSaltCache)).2) =
            fin2 (res?, rc, rrc, irc, mst2.mkSaltCache) := rfl
        have hFB2' : ((fin2 (res?, rc, rrc, irc, mst2.mkSaltCache)).1, (finB2 ((res?, rc, rrc, irc, bs.tr.mst.mkSaltCache), nb, b2s, b2h)).2) =
            finB2 ((res?, rc, rrc, irc, bs.tr.mst.mkSaltCache), nb, b2s, b2h) := Prod.ext hRB2.symm rfl
        have hFMA' : ((fin2 (res?, rc, rrc, irc, mst2.mkSaltCache)).1, (finA ((res?, rc, rrc, irc, mkc1), fA)).2) =
            finA ((res?, rc, rrc, irc, mkc1), fA) := Prod.ext hRA.symm rfl
        have hFMB' : ((fin2 (res?, rc, rrc, irc, mst2.mkSaltCache)).1, (finB ((res?, rc, rrc, irc, monB.mst.mkSaltCache), nb, fB)).2) =
            finB ((res?, rc, rrc, irc, monB.mst.mkSaltCache), nb, fB) := Prod.ext hRB.symm rfl
        rw [hF1, hF2, hFB2', hFMA', hFMB'] at hN; exact hN)
      (hAbort1 _ _) (hAbort2 _ _) (hDh1 _ _ hInvB2') (hStop1 _ _) (hFA1 _ _) (hFB1 _ _)
      hM1A hH2 hI2 hHB hIB rfl hHM hIM hNB hInvB2' hCl' hVA'
  have hWinFA : ∀ res1? res2? rc rrc irc mkc1 nb b2s b2h fB,
      ((none, rc, rrc, irc, mst2.mkSaltCache) ∈ support (evalAuthM5RecvSchedule .g4_fn P { mst2 with hyb := hstDec2 } kEntry bEntry opkPk? secrets msg)) →
      (((none, rc, rrc, irc, bs.tr.mst.mkSaltCache), nb, b2s, b2h) ∈ support (evalAuthM5B2RecvSchedule false none sampleBytes32 P
        { bs with tr := { bs.tr with mst := { bs.tr.mst with hyb := hstDecB } } } kVal jVal kEntry bEntry opkPk? secrets msg)) →
      𝒟[if dir then k1 (fin1 (res1?, rc, rrc, irc, mkc1)) else k2 (fin2 (res2?, rc, rrc, irc, mst2.mkSaltCache))] {true} ≤
        𝒟[if dir then k2 (fin2 (res2?, rc, rrc, irc, mst2.mkSaltCache)) else k1 (fin1 (res1?, rc, rrc, irc, mkc1))] {true} +
        𝒟[kDh (finB2 ((none, rc, rrc, irc, bs.tr.mst.mkSaltCache), nb, b2s, b2h))] {true} +
        𝒟[kStop (finB2 ((none, rc, rrc, irc, bs.tr.mst.mkSaltCache), nb, b2s, b2h))] {true} +
        𝒟[kA (finA ((none, rc, rrc, irc, mkc1), true))] {true} +
        𝒟[kB (finB ((none, rc, rrc, irc, monB.mst.mkSaltCache), nb, fB))] {true} := by
    intro res1? res2? rc rrc irc mkc1 nb b2s b2h fB hSup2 hSupB2
    have hFAEq := (hFinAgree none rc rrc irc mkc1 nb b2s b2h true fB hSup2 hSupB2).2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hFA1 _ _ hFAEq]
    calc 𝒟[_] {true} ≤ 1 := MeasureTheory.prob_le_one
      _ ≤ _ + _ + _ + 1 + _ := le_add_of_le_of_nonneg (le_add_of_nonneg_left zero_le) zero_le
  have hWinFB : ∀ res1? res2? rc rrc irc mkc1 nb b2s b2h fA,
      ((none, rc, rrc, irc, mst2.mkSaltCache) ∈ support (evalAuthM5RecvSchedule .g4_fn P { mst2 with hyb := hstDec2 } kEntry bEntry opkPk? secrets msg)) →
      (((none, rc, rrc, irc, bs.tr.mst.mkSaltCache), nb, b2s, b2h) ∈ support (evalAuthM5B2RecvSchedule false none sampleBytes32 P
        { bs with tr := { bs.tr with mst := { bs.tr.mst with hyb := hstDecB } } } kVal jVal kEntry bEntry opkPk? secrets msg)) →
      𝒟[if dir then k1 (fin1 (res1?, rc, rrc, irc, mkc1)) else k2 (fin2 (res2?, rc, rrc, irc, mst2.mkSaltCache))] {true} ≤
        𝒟[if dir then k2 (fin2 (res2?, rc, rrc, irc, mst2.mkSaltCache)) else k1 (fin1 (res1?, rc, rrc, irc, mkc1))] {true} +
        𝒟[kDh (finB2 ((none, rc, rrc, irc, bs.tr.mst.mkSaltCache), nb, b2s, b2h))] {true} +
        𝒟[kStop (finB2 ((none, rc, rrc, irc, bs.tr.mst.mkSaltCache), nb, b2s, b2h))] {true} +
        𝒟[kA (finA ((none, rc, rrc, irc, mkc1), fA))] {true} +
        𝒟[kB (finB ((none, rc, rrc, irc, monB.mst.mkSaltCache), nb, true))] {true} := by
    intro res1? res2? rc rrc irc mkc1 nb b2s b2h fA hSup2 hSupB2
    have hFBEq := (hFinAgree none rc rrc irc mkc1 nb b2s b2h fA true hSup2 hSupB2).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hFB1 _ _ hFBEq]
    calc 𝒟[_] {true} ≤ 1 := MeasureTheory.prob_le_one
      _ ≤ _ + _ + _ + _ + 1 := le_add_of_nonneg_left zero_le
  have hWinB2Hit : ∀ res1? res2? rc rrc irc mkc1 nb b2s fA fB,
      let b2h := bs.recvCount :: bs.b2RootHitAtRec
      ((none, rc, rrc, irc, mst2.mkSaltCache) ∈ support (evalAuthM5RecvSchedule .g4_fn P { mst2 with hyb := hstDec2 } kEntry bEntry opkPk? secrets msg)) →
      (((none, rc, rrc, irc, bs.tr.mst.mkSaltCache), nb, b2s, b2h) ∈ support (evalAuthM5B2RecvSchedule false none sampleBytes32 P
        { bs with tr := { bs.tr with mst := { bs.tr.mst with hyb := hstDecB } } } kVal jVal kEntry bEntry opkPk? secrets msg)) →
      𝒟[if dir then k1 (fin1 (res1?, rc, rrc, irc, mkc1)) else k2 (fin2 (res2?, rc, rrc, irc, mst2.mkSaltCache))] {true} ≤
        𝒟[if dir then k2 (fin2 (res2?, rc, rrc, irc, mst2.mkSaltCache)) else k1 (fin1 (res1?, rc, rrc, irc, mkc1))] {true} +
        𝒟[kDh (finB2 ((none, rc, rrc, irc, bs.tr.mst.mkSaltCache), nb, b2s, b2h))] {true} +
        𝒟[kStop (finB2 ((none, rc, rrc, irc, bs.tr.mst.mkSaltCache), nb, b2s, b2h))] {true} +
        𝒟[kA (finA ((none, rc, rrc, irc, mkc1), fA))] {true} +
        𝒟[kB (finB ((none, rc, rrc, irc, monB.mst.mkSaltCache), nb, fB))] {true} := by
    intro res1? res2? rc rrc irc mkc1 nb b2s fA fB b2h hSup2 hSupB2
    rcases hFinAgree none rc rrc irc mkc1 nb b2s b2h fA fB hSup2 hSupB2 with
      ⟨_, _, _, _, _, _, _, hHB, _, _, _, _, _, _, _, _, hB2Step⟩
    have hInvB2' := (authM5B2StepCore_preserves_inv b P hP false none sampleBytes32 q
      remT remRR remS remR bs hSync.invB2 hRoRootPos hSendPos hRecvPos hB2Step).1
    rw [hSubIf, hSubIf, hSubIf] at hInvB2'
    by_cases hAb : isAuthG3Abort P (finB2 ((none, rc, rrc, irc, bs.tr.mst.mkSaltCache), nb, b2s, b2h)).2.tr.mst.hyb = true
    · rw [hHB] at hAb
      obtain ⟨hAb1, hAb2⟩ := hAbFin res1? res2? rc rrc irc mkc1 hAb
      have h1 := hAbort1 (fin1 (res1?, rc, rrc, irc, mkc1)).1 (fin1 (res1?, rc, rrc, irc, mkc1)).2 hAb1
      have h2 := hAbort2 (fin2 (res2?, rc, rrc, irc, mst2.mkSaltCache)).1 (fin2 (res2?, rc, rrc, irc, mst2.mkSaltCache)).2 hAb2
      cases dir <;> simp only [↓reduceIte, Bool.false_eq_true, h1, h2] <;>
        exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
          (le_add_of_le_of_nonneg le_rfl zero_le) zero_le) zero_le) zero_le
    · have hAbF : isAuthG3Abort P (finB2 ((none, rc, rrc, irc, bs.tr.mst.mkSaltCache), nb, b2s, b2h)).2.tr.mst.hyb = false :=
        Bool.eq_false_iff.mpr hAb
      by_cases hDh : badAuthM5Dh1StrongLatched P b.q_total
          (finB2 ((none, rc, rrc, irc, bs.tr.mst.mkSaltCache), nb, b2s, b2h)).2.tr = true
      · rw [hDh1 _ _ hInvB2' hDh]
        calc 𝒟[_] {true} ≤ 1 := MeasureTheory.prob_le_one
          _ ≤ _ + 1 + _ + _ + _ :=
            le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
              (le_add_of_nonneg_left zero_le) zero_le) zero_le) zero_le
      · have hDhF : badAuthM5Dh1StrongLatched P b.q_total
            (finB2 ((none, rc, rrc, irc, bs.tr.mst.mkSaltCache), nb, b2s, b2h)).2.tr = false :=
          Bool.eq_false_iff.mpr hDh
        have hNE : (!(finB2 ((none, rc, rrc, irc, bs.tr.mst.mkSaltCache), nb, b2s, b2h)).2.b2RootHitAtRec.isEmpty) = true := by
          rw [hB2HitField]; rfl
        rw [hStop1 _ _ hAbF hDhF hNE]
        calc 𝒟[_] {true} ≤ 1 := MeasureTheory.prob_le_one
          _ ≤ _ + _ + 1 + _ + _ :=
            le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
              (le_add_of_nonneg_left zero_le) zero_le) zero_le
  have hDec2Eq : hstDec2 = hstDec1 := by dsimp only [hstDec2, hstDec1]; rw [hSync.hyb_2]
  have hDecBEq : hstDecB = hstDec1 := by dsimp only [hstDecB, hstDec1]; rw [hSync.hyb_bs]
  have hDecAEq : hstDecA = hstDec1 := by dsimp only [hstDecA, hstDec1]; rw [← hSync.mst1_eq_monA]
  have hDecMEq : hstDecM = hstDec1 := by dsimp only [hstDecM, hstDec1]; rw [hSync.hyb_monB]
  have hMkcAEq : monA.mst.mkSaltCache = mst1.mkSaltCache := by rw [← hSync.mst1_eq_monA]
  have hIrcAEq : monA.mst.idealRootCache = mst1.idealRootCache := by rw [← hSync.mst1_eq_monA]
  have hPureClose : ∀ (res? : Option (DRKey × Bytes × Bytes × Bytes)),
      evalAuthM5RecvSchedule .g3_8_send P { mst1 with hyb := hstDec1 } kEntry bEntry opkPk? secrets msg =
        pure (res?, hstDec1.base.roCache, hstDec1.base.rootRoCache, mst1.idealRootCache, mst1.mkSaltCache) →
      evalAuthM5RecvSchedule .g4_fn P { mst2 with hyb := hstDec2 } kEntry bEntry opkPk? secrets msg =
        pure (res?, hstDec1.base.roCache, hstDec1.base.rootRoCache, mst1.idealRootCache, mst2.mkSaltCache) →
      evalAuthM5B2RecvSchedule false none sampleBytes32 P
          { bs with tr := { bs.tr with mst := { bs.tr.mst with hyb := hstDecB } } }
          kVal jVal kEntry bEntry opkPk? secrets msg =
        pure ((res?, hstDec1.base.roCache, hstDec1.base.rootRoCache, mst1.idealRootCache, bs.tr.mst.mkSaltCache),
          bs.nonB2RootKeys, bs.b2SrcRecs, bs.b2RootHitAtRec) →
      evalAuthM5MonARecvSchedule P { monA.mst with hyb := hstDecA } kEntry bEntry opkPk? secrets msg =
        pure ((res?, hstDec1.base.roCache, hstDec1.base.rootRoCache, mst1.idealRootCache, mst1.mkSaltCache), false) →
      evalAuthM5MonBRecvSchedule P { monB with mst := { monB.mst with hyb := hstDecM } }
          kEntry bEntry opkPk? secrets msg =
        pure ((res?, hstDec1.base.roCache, hstDec1.base.rootRoCache, mst1.idealRootCache, monB.mst.mkSaltCache),
          bs.nonB2RootKeys, false) →
      𝒟[if dir then s1 else s2] {true} ≤
        𝒟[if dir then s2 else s1] {true} +
        𝒟[evalAuthM5B2RecvSchedule false none sampleBytes32 P
            { bs with tr := { bs.tr with mst := { bs.tr.mst with hyb := hstDecB } } }
            kVal jVal kEntry bEntry opkPk? secrets msg >>= fun r => kDh (finB2 r)] {true} +
        𝒟[evalAuthM5B2RecvSchedule false none sampleBytes32 P
            { bs with tr := { bs.tr with mst := { bs.tr.mst with hyb := hstDecB } } }
            kVal jVal kEntry bEntry opkPk? secrets msg >>= fun r => kStop (finB2 r)] {true} +
        𝒟[evalAuthM5MonARecvSchedule P { monA.mst with hyb := hstDecA } kEntry bEntry opkPk? secrets msg >>= fun r => kA (finA r)] {true} +
        𝒟[evalAuthM5MonBRecvSchedule P { monB with mst := { monB.mst with hyb := hstDecM } } kEntry bEntry opkPk? secrets msg >>= fun r => kB (finB r)] {true} := by
    intro res? h1 h2 h3 h4 h5
    dsimp only [s1, s2]; rw [h1, h2, h3, h4, h5]; simp only [pure_bind]
    exact hCloseSync _ _ _ _ _ _ _ _ _ _ (by rw [h2, mem_support_pure_iff]) (by rw [h3, mem_support_pure_iff])
  dsimp only [s1, s2]
  cases hMatch : hstDec1.idealSessions.find?
      (matchIdealAuthHandshake P kEntry.ikAPk bEntry.spkPk opkPk? bEntry.pqspkPk msg.hdr) with
  | some s =>
    have hsMem : s ∈ mst1.hyb.idealSessions := List.mem_of_find?_eq_some hMatch
    by_cases hEph : (P.pow8 msg.ephAPk == P.pow8 s.ephAPk) = true
    · cases hSpqr : P.spqrInitRecv s.drKey.pqrKey msg.pqRatchetMsg with
      | none =>
        exact hPureClose none
          (by unfold evalAuthM5RecvSchedule; simp only [AuthM5Stage.idealRkSend, hMatch, hEph, ↓reduceIte, pure_bind, hSpqr])
          (by unfold evalAuthM5RecvSchedule; rw [hDec2Eq, hSync.irc_2]; simp only [AuthM5Stage.idealRkSend, hMatch, hEph, ↓reduceIte, pure_bind, hSpqr])
          (by unfold evalAuthM5B2RecvSchedule; dsimp only; rw [hDecBEq, hSync.irc_bs, hMatch]; simp only [hEph, ↓reduceIte, hSpqr])
          (by unfold evalAuthM5MonARecvSchedule; dsimp only; rw [hDecAEq, hIrcAEq, hMkcAEq, hMatch]; simp only [hEph, ↓reduceIte, hSpqr])
          (by unfold evalAuthM5MonBRecvSchedule; dsimp only; rw [hDecMEq, hSync.irc_monB, hSync.nonB2_eq, hMatch]; simp only [hEph, ↓reduceIte, hSpqr])
      | some sp =>
        rcases sp with ⟨pqrStB, spqrSalt?⟩
        let ad := firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg
        by_cases hSalt : sameSaltKey spqrSalt? s.spqrSalt? = true
        · by_cases hRep : (ad == s.ad && msg.aeadCt == s.aeadCt) = true
          · have hRepParts := Bool.and_eq_true_iff.mp hRep
            have hDec : P.aeadDec s.deriveMessageKeys ad msg.aeadCt = some s.msgPlain := by
              rw [beq_iff_eq.mp hRepParts.1, beq_iff_eq.mp hRepParts.2, hSync.validAead s hsMem]
              exact hP.toWellFormedPrimitivesδ.aead_corr s.deriveMessageKeys s.ad s.msgPlain
            have hAdT : (firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg == s.ad) = true :=
              hRepParts.1
            have hCtT : (msg.aeadCt == s.aeadCt) = true := hRepParts.2
            exact hPureClose (some (s.drKey, s.rk1, s.ck1_1, s.msgPlain))
              (by unfold evalAuthM5RecvSchedule
                  simp only [AuthM5Stage.idealRkSend, AuthM5Stage.idealCkSend, AuthM5Stage.forcedNone,
                    AuthM5Stage.idealMkSend, hMatch, hEph, ↓reduceIte, pure_bind, hSpqr, hSalt, Bool.false_eq_true]
                  change (match P.aeadDec s.deriveMessageKeys ad msg.aeadCt with | none => _ | some pt => _) = _; rw [hDec])
              (by unfold evalAuthM5RecvSchedule; rw [hDec2Eq, hSync.irc_2]
                  simp only [AuthM5Stage.idealRkSend, AuthM5Stage.idealCkSend, AuthM5Stage.forcedNone,
                    hMatch, hEph, ↓reduceIte, pure_bind, hSpqr, hSalt, hAdT, hCtT, Bool.and_self])
              (by unfold evalAuthM5B2RecvSchedule; dsimp only; rw [hDecBEq, hSync.irc_bs, hMatch]
                  simp only [hEph, ↓reduceIte, hSpqr, hSalt, hAdT, hCtT, Bool.and_self])
              (by unfold evalAuthM5MonARecvSchedule; dsimp only; rw [hDecAEq, hIrcAEq, hMkcAEq, hMatch]
                  simp only [hEph, ↓reduceIte, hSpqr, hSalt, hAdT, hCtT, Bool.and_self])
              (by unfold evalAuthM5MonBRecvSchedule; dsimp only; rw [hDecMEq, hSync.irc_monB, hSync.nonB2_eq, hMatch]
                  simp only [hEph, ↓reduceIte, hSpqr, hSalt, hAdT, hCtT, Bool.and_self])
          · have hRepF : (ad == s.ad && msg.aeadCt == s.aeadCt) = false := Bool.eq_false_iff.mpr hRep
            have hRepCondF : (sameSaltKey spqrSalt? s.spqrSalt? && ad == s.ad && msg.aeadCt == s.aeadCt) = false := by
              rw [hSalt, Bool.true_and]; exact hRepF
            have hS2 : evalAuthM5RecvSchedule .g4_fn P { mst2 with hyb := hstDec2 } kEntry bEntry opkPk? secrets msg =
                pure (none, hstDec1.base.roCache, hstDec1.base.rootRoCache, mst1.idealRootCache, mst2.mkSaltCache) := by
              unfold evalAuthM5RecvSchedule; rw [hDec2Eq, hSync.irc_2]
              simp only [AuthM5Stage.idealRkSend, AuthM5Stage.idealCkSend, AuthM5Stage.forcedNone,
                hMatch, hEph, ↓reduceIte, pure_bind, hSpqr]
              change (if (sameSaltKey spqrSalt? s.spqrSalt? && ad == s.ad && msg.aeadCt == s.aeadCt) = true then _ else _) = _
              simp only [hRepCondF, Bool.false_eq_true, ↓reduceIte]
            have hSB2 : evalAuthM5B2RecvSchedule false none sampleBytes32 P
                  { bs with tr := { bs.tr with mst := { bs.tr.mst with hyb := hstDecB } } }
                  kVal jVal kEntry bEntry opkPk? secrets msg =
                pure ((none, hstDec1.base.roCache, hstDec1.base.rootRoCache, mst1.idealRootCache, bs.tr.mst.mkSaltCache),
                  bs.nonB2RootKeys, bs.b2SrcRecs, bs.b2RootHitAtRec) := by
              unfold evalAuthM5B2RecvSchedule; dsimp only
              rw [hDecBEq, hSync.irc_bs, hMatch]; simp only [hEph, ↓reduceIte, hSpqr]
              change (if (sameSaltKey spqrSalt? s.spqrSalt? && ad == s.ad && msg.aeadCt == s.aeadCt) = true then _ else _) = _
              simp only [hRepCondF, Bool.false_eq_true, ↓reduceIte]
            have hSB : evalAuthM5MonBRecvSchedule P { monB with mst := { monB.mst with hyb := hstDecM } }
                  kEntry bEntry opkPk? secrets msg =
                pure ((none, hstDec1.base.roCache, hstDec1.base.rootRoCache, mst1.idealRootCache, monB.mst.mkSaltCache),
                  bs.nonB2RootKeys, false) := by
              unfold evalAuthM5MonBRecvSchedule; dsimp only
              rw [hDecMEq, hSync.irc_monB, hSync.nonB2_eq, hMatch]; simp only [hEph, ↓reduceIte, hSpqr]
              change (if (sameSaltKey spqrSalt? s.spqrSalt? && ad == s.ad && msg.aeadCt == s.aeadCt) = true then _ else _) = _
              simp only [hRepCondF, Bool.false_eq_true, ↓reduceIte]
            have hSA : evalAuthM5MonARecvSchedule P { monA.mst with hyb := hstDecA } kEntry bEntry opkPk? secrets msg =
                pure ((none, hstDec1.base.roCache, hstDec1.base.rootRoCache, mst1.idealRootCache, mst1.mkSaltCache),
                  (P.aeadDec s.deriveMessageKeys ad msg.aeadCt).isSome) := by
              unfold evalAuthM5MonARecvSchedule; dsimp only
              rw [hDecAEq, hIrcAEq, hMkcAEq, hMatch]; simp only [hEph, ↓reduceIte, hSpqr, hSalt]
              change (if (ad == s.ad && msg.aeadCt == s.aeadCt) = true then _ else pure (_,
                  (P.aeadDec s.deriveMessageKeys ad msg.aeadCt).isSome)) = _
              simp only [hRepF, Bool.false_eq_true, ↓reduceIte]
            cases hDec : P.aeadDec s.deriveMessageKeys ad msg.aeadCt with
            | none =>
              exact hPureClose none
                (by unfold evalAuthM5RecvSchedule
                    simp only [AuthM5Stage.idealRkSend, AuthM5Stage.idealCkSend, AuthM5Stage.forcedNone,
                      AuthM5Stage.idealMkSend, hMatch, hEph, ↓reduceIte, pure_bind, hSpqr, hSalt, Bool.false_eq_true]
                    change (match P.aeadDec s.deriveMessageKeys ad msg.aeadCt with | none => _ | some pt => _) = _; rw [hDec])
                hS2 hSB2 (by simpa [hDec] using hSA) hSB
            | some pt =>
              have hS1 : evalAuthM5RecvSchedule .g3_8_send P { mst1 with hyb := hstDec1 } kEntry bEntry opkPk? secrets msg =
                  pure (some (s.drKey, s.rk1, s.ck1_1, pt),
                    hstDec1.base.roCache, hstDec1.base.rootRoCache, mst1.idealRootCache, mst1.mkSaltCache) := by
                unfold evalAuthM5RecvSchedule
                simp only [AuthM5Stage.idealRkSend, AuthM5Stage.idealCkSend, AuthM5Stage.forcedNone,
                  AuthM5Stage.idealMkSend, hMatch, hEph, ↓reduceIte, pure_bind, hSpqr, hSalt, Bool.false_eq_true]
                change (match P.aeadDec s.deriveMessageKeys ad msg.aeadCt with | none => _ | some pt => _) = _; rw [hDec]
              rw [hS1, hS2, hSB2, hSA, hSB]; simp only [hDec, Option.isSome_some, pure_bind]
              exact hWinFA _ _ _ _ _ _ _ _ _ _ (by rw [hS2, mem_support_pure_iff]) (by rw [hSB2, mem_support_pure_iff])
        · have hSaltF : sameSaltKey spqrSalt? s.spqrSalt? = false := Bool.eq_false_iff.mpr hSalt
          let mx := evalMkSaltCache mst1.mkSaltCache s.sid (effectiveHkdfSaltBytes spqrSalt?)
          have hS1 : evalAuthM5RecvSchedule .g3_8_send P { mst1 with hyb := hstDec1 } kEntry bEntry opkPk? secrets msg =
              mx >>= fun (mk, mkc') =>
                pure (match P.aeadDec mk ad msg.aeadCt with
                  | none => (none, hstDec1.base.roCache, hstDec1.base.rootRoCache, mst1.idealRootCache, mkc')
                  | some pt => (some (s.drKey, s.rk1, s.ck1_1, pt),
                      hstDec1.base.roCache, hstDec1.base.rootRoCache, mst1.idealRootCache, mkc')) := by
            unfold evalAuthM5RecvSchedule
            simp only [AuthM5Stage.idealRkSend, AuthM5Stage.idealCkSend, AuthM5Stage.forcedNone,
              AuthM5Stage.idealMkSend, hMatch, hEph, ↓reduceIte, pure_bind, hSpqr, hSaltF, Bool.false_eq_true]
            exact bind_congr fun ⟨mk, _⟩ => by cases P.aeadDec mk ad msg.aeadCt <;> rfl
          have hS2 : evalAuthM5RecvSchedule .g4_fn P { mst2 with hyb := hstDec2 } kEntry bEntry opkPk? secrets msg =
              pure (none, hstDec1.base.roCache, hstDec1.base.rootRoCache, mst1.idealRootCache, mst2.mkSaltCache) := by
            unfold evalAuthM5RecvSchedule; rw [hDec2Eq, hSync.irc_2]
            simp only [AuthM5Stage.idealRkSend, AuthM5Stage.forcedNone, hMatch, hEph, ↓reduceIte,
              pure_bind, hSpqr, hSaltF, Bool.false_and, Bool.false_eq_true]
          have hSB2 : evalAuthM5B2RecvSchedule false none sampleBytes32 P
                { bs with tr := { bs.tr with mst := { bs.tr.mst with hyb := hstDecB } } }
                kVal jVal kEntry bEntry opkPk? secrets msg =
              pure ((none, hstDec1.base.roCache, hstDec1.base.rootRoCache, mst1.idealRootCache, bs.tr.mst.mkSaltCache),
                bs.nonB2RootKeys, bs.b2SrcRecs, bs.b2RootHitAtRec) := by
            unfold evalAuthM5B2RecvSchedule; dsimp only
            rw [hDecBEq, hSync.irc_bs, hMatch]
            simp only [hEph, ↓reduceIte, hSpqr, hSaltF, Bool.false_and, Bool.false_eq_true]
          have hSA : evalAuthM5MonARecvSchedule P { monA.mst with hyb := hstDecA } kEntry bEntry opkPk? secrets msg =
              mx >>= fun (mk, mkc') =>
                pure ((none, hstDec1.base.roCache, hstDec1.base.rootRoCache, mst1.idealRootCache, mkc'),
                  (P.aeadDec mk ad msg.aeadCt).isSome) := by
            unfold evalAuthM5MonARecvSchedule; dsimp only
            rw [hDecAEq, hIrcAEq, hMkcAEq, hMatch]; simp only [hEph, ↓reduceIte, hSpqr, hSaltF, Bool.false_eq_true]; rfl
          have hSB : evalAuthM5MonBRecvSchedule P { monB with mst := { monB.mst with hyb := hstDecM } }
                kEntry bEntry opkPk? secrets msg =
              pure ((none, hstDec1.base.roCache, hstDec1.base.rootRoCache, mst1.idealRootCache, monB.mst.mkSaltCache),
                bs.nonB2RootKeys, false) := by
            unfold evalAuthM5MonBRecvSchedule; dsimp only
            rw [hDecMEq, hSync.irc_monB, hSync.nonB2_eq, hMatch]
            simp only [hEph, ↓reduceIte, hSpqr, hSaltF, Bool.false_and, Bool.false_eq_true]
          have hSup2 : (none, hstDec1.base.roCache, hstDec1.base.rootRoCache, mst1.idealRootCache, mst2.mkSaltCache) ∈
              support (evalAuthM5RecvSchedule .g4_fn P { mst2 with hyb := hstDec2 } kEntry bEntry opkPk? secrets msg) := by
            rw [hS2, mem_support_pure_iff]
          have hSupB2 : ((none, hstDec1.base.roCache, hstDec1.base.rootRoCache, mst1.idealRootCache, bs.tr.mst.mkSaltCache),
              bs.nonB2RootKeys, bs.b2SrcRecs, bs.b2RootHitAtRec) ∈
              support (evalAuthM5B2RecvSchedule false none sampleBytes32 P
                { bs with tr := { bs.tr with mst := { bs.tr.mst with hyb := hstDecB } } }
                kVal jVal kEntry bEntry opkPk? secrets msg) := by
            rw [hSB2, mem_support_pure_iff]
          rw [hS1, hS2, hSB2, hSA, hSB]; simp only [bind_assoc, pure_bind]
          let f1 : MessageKeys × List ((SessionId S × List.Vector UInt8 32) × MessageKeys) → ProbComp Bool :=
            fun p => k1 (fin1 (match P.aeadDec p.1 ad msg.aeadCt with
              | none => (none, hstDec1.base.roCache, hstDec1.base.rootRoCache, mst1.idealRootCache, p.2)
              | some pt => (some (s.drKey, s.rk1, s.ck1_1, pt),
                  hstDec1.base.roCache, hstDec1.base.rootRoCache, mst1.idealRootCache, p.2)))
          let e2 := k2 (fin2 (none, hstDec1.base.roCache, hstDec1.base.rootRoCache, mst1.idealRootCache, mst2.mkSaltCache))
          let eDh := kDh (finB2 ((none, hstDec1.base.roCache, hstDec1.base.rootRoCache, mst1.idealRootCache, bs.tr.mst.mkSaltCache),
            bs.nonB2RootKeys, bs.b2SrcRecs, bs.b2RootHitAtRec))
          let eSt := kStop (finB2 ((none, hstDec1.base.roCache, hstDec1.base.rootRoCache, mst1.idealRootCache, bs.tr.mst.mkSaltCache),
            bs.nonB2RootKeys, bs.b2SrcRecs, bs.b2RootHitAtRec))
          let fA : MessageKeys × List ((SessionId S × List.Vector UInt8 32) × MessageKeys) → ProbComp Bool :=
            fun p => kA (finA ((none, hstDec1.base.roCache, hstDec1.base.rootRoCache, mst1.idealRootCache, p.2),
              (P.aeadDec p.1 ad msg.aeadCt).isSome))
          let eB := kB (finB ((none, hstDec1.base.roCache, hstDec1.base.rootRoCache, mst1.idealRootCache, monB.mst.mkSaltCache),
            bs.nonB2RootKeys, false))
          have hL : 𝒟[if dir then mx >>= f1 else e2] {true} = 𝒟[mx >>= fun p => if dir then f1 p else e2] {true} := by
            cases dir
            · exact (evalDist_const_bind_eq mx e2).symm
            · rfl
          have hR : 𝒟[if dir then e2 else mx >>= f1] {true} = 𝒟[mx >>= fun p => if dir then e2 else f1 p] {true} := by
            cases dir
            · rfl
            · exact (evalDist_const_bind_eq mx e2).symm
          change 𝒟[if dir then mx >>= f1 else e2] {true} ≤
            𝒟[if dir then e2 else mx >>= f1] {true} + 𝒟[eDh] {true} + 𝒟[eSt] {true} + 𝒟[mx >>= fA] {true} + 𝒟[eB] {true}
          rw [hL, hR, ← evalDist_const_bind_eq mx eDh, ← evalDist_const_bind_eq mx eSt, ← evalDist_const_bind_eq mx eB]
          refine evalDist_bind_true_le_sum5 mx _ _ _ _ _ _ (fun ⟨mk, mkc'⟩ _ => ?_)
          dsimp only [f1, e2, eDh, eSt, fA, eB]
          cases hDec : P.aeadDec mk ad msg.aeadCt with
          | none => simp only [Option.isSome_none]; exact hCloseSync _ _ _ _ _ _ _ _ _ _ hSup2 hSupB2
          | some pt => simp only [Option.isSome_some]; exact hWinFA _ _ _ _ _ _ _ _ _ _ hSup2 hSupB2
    · have hEphF : (P.pow8 msg.ephAPk == P.pow8 s.ephAPk) = false := Bool.eq_false_iff.mpr hEph
      let dhRatchet := P.x25519 bEntry.spkSk msg.ephAPk
      let ad := firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg
      let mx := evalIdealRootCache mst1.idealRootCache s.sid dhRatchet
      have hS1 : evalAuthM5RecvSchedule .g3_8_send P { mst1 with hyb := hstDec1 } kEntry bEntry opkPk? secrets msg =
          mx >>= fun ((rk1, ck1_0), irc') =>
            pure (match P.spqrInitRecv s.drKey.pqrKey msg.pqRatchetMsg with
              | none => (none, hstDec1.base.roCache, hstDec1.base.rootRoCache, irc', mst1.mkSaltCache)
              | some (_, spqrSalt?) =>
                match P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?) ad msg.aeadCt with
                | none => (none, hstDec1.base.roCache, hstDec1.base.rootRoCache, irc', mst1.mkSaltCache)
                | some pt => (some (s.drKey, rk1, P.chainKdfNext ck1_0, pt),
                    hstDec1.base.roCache, hstDec1.base.rootRoCache, irc', mst1.mkSaltCache)) := by
        unfold evalAuthM5RecvSchedule
        simp only [AuthM5Stage.forcedNone, hMatch, hEphF, Bool.false_eq_true, ↓reduceIte, pure_bind]
        refine bind_congr fun ⟨⟨rk1, ck1_0⟩, irc'⟩ => ?_
        cases P.spqrInitRecv s.drKey.pqrKey msg.pqRatchetMsg with
        | none => rfl
        | some sp => rcases sp with ⟨_, spqrSalt?⟩; dsimp only; cases P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?) ad msg.aeadCt <;> rfl
      have hS2 : evalAuthM5RecvSchedule .g4_fn P { mst2 with hyb := hstDec2 } kEntry bEntry opkPk? secrets msg =
          mx >>= fun (_, irc') => pure (none, hstDec1.base.roCache, hstDec1.base.rootRoCache, irc', mst2.mkSaltCache) := by
        unfold evalAuthM5RecvSchedule; rw [hDec2Eq, hSync.irc_2]
        simp only [AuthM5Stage.forcedNone, hMatch, hEphF, Bool.false_eq_true, ↓reduceIte, pure_bind]; rfl
      have hSB2 : evalAuthM5B2RecvSchedule false none sampleBytes32 P
            { bs with tr := { bs.tr with mst := { bs.tr.mst with hyb := hstDecB } } }
            kVal jVal kEntry bEntry opkPk? secrets msg =
          mx >>= fun (_, irc') =>
            pure ((none, hstDec1.base.roCache, hstDec1.base.rootRoCache, irc', bs.tr.mst.mkSaltCache),
              bs.nonB2RootKeys, bs.b2SrcRecs, bs.b2RootHitAtRec) := by
        unfold evalAuthM5B2RecvSchedule; dsimp only
        rw [hDecBEq, hSync.irc_bs, hMatch]; simp only [hEphF, Bool.false_eq_true, ↓reduceIte]; rfl
      have hSA : evalAuthM5MonARecvSchedule P { monA.mst with hyb := hstDecA } kEntry bEntry opkPk? secrets msg =
          mx >>= fun (_, irc') =>
            pure ((none, hstDec1.base.roCache, hstDec1.base.rootRoCache, irc', mst1.mkSaltCache), false) := by
        unfold evalAuthM5MonARecvSchedule; dsimp only
        rw [hDecAEq, hIrcAEq, hMkcAEq, hMatch]; simp only [hEphF, Bool.false_eq_true, ↓reduceIte]; rfl
      have hSB : evalAuthM5MonBRecvSchedule P { monB with mst := { monB.mst with hyb := hstDecM } }
            kEntry bEntry opkPk? secrets msg =
          mx >>= fun ((_, ck1_0), irc') =>
            pure ((none, hstDec1.base.roCache, hstDec1.base.rootRoCache, irc', monB.mst.mkSaltCache),
              bs.nonB2RootKeys,
              match P.spqrInitRecv s.drKey.pqrKey msg.pqRatchetMsg with
              | none => false
              | some (_, spqrSalt?) =>
                (P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?) ad msg.aeadCt).isSome) := by
        unfold evalAuthM5MonBRecvSchedule; dsimp only
        rw [hDecMEq, hSync.irc_monB, hSync.nonB2_eq, hMatch]; simp only [hEphF, Bool.false_eq_true, ↓reduceIte]; rfl
      rw [hS1, hS2, hSB2, hSA, hSB]; simp only [bind_assoc, pure_bind]
      have hIf1 : ∀ (f g : ((Bytes × Bytes) × List ((SessionId S × Bytes) × (Bytes × Bytes))) → ProbComp Bool),
          (if dir then mx >>= f else mx >>= g) = (mx >>= fun p => if dir then f p else g p) := fun _ _ => by cases dir <;> rfl
      rw [hIf1, hIf1]
      refine evalDist_bind_true_le_sum5 mx _ _ _ _ _ _ (fun ⟨⟨rk1, ck1_0⟩, irc'⟩ hMx => ?_)
      have hSup2 : (none, hstDec1.base.roCache, hstDec1.base.rootRoCache, irc', mst2.mkSaltCache) ∈
          support (evalAuthM5RecvSchedule .g4_fn P { mst2 with hyb := hstDec2 } kEntry bEntry opkPk? secrets msg) := by
        rw [hS2, MonadAttach.mem_support_bind]; exact ⟨((rk1, ck1_0), irc'), hMx, by rw [mem_support_pure_iff]⟩
      have hSupB2 : ((none, hstDec1.base.roCache, hstDec1.base.rootRoCache, irc', bs.tr.mst.mkSaltCache),
          bs.nonB2RootKeys, bs.b2SrcRecs, bs.b2RootHitAtRec) ∈
          support (evalAuthM5B2RecvSchedule false none sampleBytes32 P
            { bs with tr := { bs.tr with mst := { bs.tr.mst with hyb := hstDecB } } }
            kVal jVal kEntry bEntry opkPk? secrets msg) := by
        rw [hSB2, MonadAttach.mem_support_bind]; exact ⟨((rk1, ck1_0), irc'), hMx, by rw [mem_support_pure_iff]⟩
      cases hSpqr : P.spqrInitRecv s.drKey.pqrKey msg.pqRatchetMsg with
      | none => dsimp only; exact hCloseSync _ _ _ _ _ _ _ _ _ _ hSup2 hSupB2
      | some sp =>
        rcases sp with ⟨_, spqrSalt?⟩; dsimp only
        cases hDec : P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?) ad msg.aeadCt with
        | none => simp only [Option.isSome_none]; exact hCloseSync _ _ _ _ _ _ _ _ _ _ hSup2 hSupB2
        | some pt => simp only [Option.isSome_some]; exact hWinFB _ _ _ _ _ _ _ _ _ _ hSup2 hSupB2
  | none =>
    let dhRatchet := P.x25519 bEntry.spkSk msg.ephAPk
    let ad := firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg
    let mxPair : ProbComp ((DRKey × List (Bytes × DRKey)) × ((Bytes × Bytes) × List ((Bytes × Bytes) × (Bytes × Bytes)))) :=
      evalHkdfOrRo true P hstDec1.base.roCache secrets >>= fun p1 =>
        evalRootKdfOrRo true P hstDec1.base.rootRoCache p1.1.rootKey dhRatchet >>= fun p2 => pure (p1, p2)
    have hIf1 : ∀ (f g : ((DRKey × List (Bytes × DRKey)) × ((Bytes × Bytes) × List ((Bytes × Bytes) × (Bytes × Bytes)))) → ProbComp Bool),
        (if dir then mxPair >>= f else mxPair >>= g) = (mxPair >>= fun p => if dir then f p else g p) := fun _ _ => by cases dir <;> rfl
    let decRes : DRKey → Bytes → Bytes → Option (DRKey × Bytes × Bytes × Bytes) :=
      fun drKey rk1 ck1_0 =>
        match P.spqrInitRecv drKey.pqrKey msg.pqRatchetMsg with
        | none => none
        | some (_, spqrSalt?) =>
          match P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?) ad msg.aeadCt with
          | none => none
          | some pt => some (drKey, rk1, P.chainKdfNext ck1_0, pt)
    have hDecFold : ∀ {α : Type} (drKey : DRKey) (rk1 ck1_0 : Bytes)
        (g : Option (DRKey × Bytes × Bytes × Bytes) → α),
        (match P.spqrInitRecv drKey.pqrKey msg.pqRatchetMsg with
         | none => pure (g none)
         | some (_, spqrSalt?) =>
           match P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?) ad msg.aeadCt with
           | none => pure (g none)
           | some pt => pure (g (some (drKey, rk1, P.chainKdfNext ck1_0, pt)))) =
          (pure (g (decRes drKey rk1 ck1_0)) : ProbComp α) := by
      intro _ drKey rk1 ck1_0 g; dsimp only [decRes]
      cases P.spqrInitRecv drKey.pqrKey msg.pqRatchetMsg with
      | none => rfl
      | some sp => rcases sp with ⟨_, spqrSalt?⟩; dsimp only; cases P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?) ad msg.aeadCt <;> rfl
    have hSubB :
        (match findHonestPrincipal P hstDec1.base.principals msg.hdr.ikAPk with
         | some (_, sEntry) => !sEntry.corrupted | none => false) = false →
        𝒟[if dir then s1 else s2] {true} ≤
          𝒟[if dir then s2 else s1] {true} +
          𝒟[evalAuthM5B2RecvSchedule false none sampleBytes32 P
              { bs with tr := { bs.tr with mst := { bs.tr.mst with hyb := hstDecB } } }
              kVal jVal kEntry bEntry opkPk? secrets msg >>= fun r => kDh (finB2 r)] {true} +
          𝒟[evalAuthM5B2RecvSchedule false none sampleBytes32 P
              { bs with tr := { bs.tr with mst := { bs.tr.mst with hyb := hstDecB } } }
              kVal jVal kEntry bEntry opkPk? secrets msg >>= fun r => kStop (finB2 r)] {true} +
          𝒟[evalAuthM5MonARecvSchedule P { monA.mst with hyb := hstDecA } kEntry bEntry opkPk? secrets msg >>= fun r => kA (finA r)] {true} +
          𝒟[evalAuthM5MonBRecvSchedule P { monB with mst := { monB.mst with hyb := hstDecM } } kEntry bEntry opkPk? secrets msg >>= fun r => kB (finB r)] {true} := by
      intro hUncF
      have hS1 : evalAuthM5RecvSchedule .g3_8_send P { mst1 with hyb := hstDec1 } kEntry bEntry opkPk? secrets msg =
          mxPair >>= fun ((drKey, rc'), ((rk1, ck1_0), rrc')) =>
            pure (decRes drKey rk1 ck1_0, rc', rrc', mst1.idealRootCache, mst1.mkSaltCache) := by
        unfold evalAuthM5RecvSchedule; dsimp only [mxPair]
        cases hS : findHonestPrincipal P hstDec1.base.principals msg.hdr.ikAPk with
        | none =>
          simp only [AuthM5Stage.forcedNone, hMatch, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind_assoc,
              pure_bind]
          exact bind_congr fun ⟨drKey, rc'⟩ => bind_congr fun ⟨⟨rk1, ck1_0⟩, rrc'⟩ =>
            hDecFold drKey rk1 ck1_0 (fun o => (o, rc', rrc', mst1.idealRootCache, mst1.mkSaltCache))
        | some ps =>
          rw [hS] at hUncF
          simp only [AuthM5Stage.forcedNone, hMatch, hUncF, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
              bind_assoc, pure_bind]
          exact bind_congr fun ⟨drKey, rc'⟩ => bind_congr fun ⟨⟨rk1, ck1_0⟩, rrc'⟩ =>
            hDecFold drKey rk1 ck1_0 (fun o => (o, rc', rrc', mst1.idealRootCache, mst1.mkSaltCache))
      have hS2 : evalAuthM5RecvSchedule .g4_fn P { mst2 with hyb := hstDec2 } kEntry bEntry opkPk? secrets msg =
          mxPair >>= fun ((drKey, rc'), ((rk1, ck1_0), rrc')) =>
            pure (decRes drKey rk1 ck1_0, rc', rrc', mst1.idealRootCache, mst2.mkSaltCache) := by
        unfold evalAuthM5RecvSchedule; dsimp only [mxPair]; rw [hDec2Eq, hSync.irc_2]
        cases hS : findHonestPrincipal P hstDec1.base.principals msg.hdr.ikAPk with
        | none =>
          simp only [AuthM5Stage.forcedNone, hMatch, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind_assoc,
              pure_bind]
          exact bind_congr fun ⟨drKey, rc'⟩ => bind_congr fun ⟨⟨rk1, ck1_0⟩, rrc'⟩ =>
            hDecFold drKey rk1 ck1_0 (fun o => (o, rc', rrc', mst1.idealRootCache, mst2.mkSaltCache))
        | some ps =>
          rw [hS] at hUncF
          simp only [AuthM5Stage.forcedNone, hMatch, hUncF, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
              bind_assoc, pure_bind]
          exact bind_congr fun ⟨drKey, rc'⟩ => bind_congr fun ⟨⟨rk1, ck1_0⟩, rrc'⟩ =>
            hDecFold drKey rk1 ck1_0 (fun o => (o, rc', rrc', mst1.idealRootCache, mst2.mkSaltCache))
      have hSB2 : evalAuthM5B2RecvSchedule false none sampleBytes32 P
            { bs with tr := { bs.tr with mst := { bs.tr.mst with hyb := hstDecB } } }
            kVal jVal kEntry bEntry opkPk? secrets msg =
          mxPair >>= fun ((drKey, rc'), ((rk1, ck1_0), rrc')) =>
            pure ((decRes drKey rk1 ck1_0, rc', rrc', mst1.idealRootCache, bs.tr.mst.mkSaltCache),
              drKey.rootKey :: bs.nonB2RootKeys, bs.b2SrcRecs, bs.b2RootHitAtRec) := by
        unfold evalAuthM5B2RecvSchedule; dsimp only [mxPair]; rw [hDecBEq, hSync.irc_bs, hMatch]
        cases hS : findHonestPrincipal P hstDec1.base.principals msg.hdr.ikAPk with
        | none =>
          simp only [bind_assoc, pure_bind]
          exact bind_congr fun ⟨drKey, rc'⟩ => bind_congr fun ⟨⟨rk1, ck1_0⟩, rrc'⟩ =>
            hDecFold drKey rk1 ck1_0 (fun o => ((o, rc', rrc', mst1.idealRootCache, bs.tr.mst.mkSaltCache),
              drKey.rootKey :: bs.nonB2RootKeys, bs.b2SrcRecs, bs.b2RootHitAtRec))
        | some ps =>
          rw [hS] at hUncF; simp only [hUncF, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
          exact bind_congr fun ⟨drKey, rc'⟩ => bind_congr fun ⟨⟨rk1, ck1_0⟩, rrc'⟩ =>
            hDecFold drKey rk1 ck1_0 (fun o => ((o, rc', rrc', mst1.idealRootCache, bs.tr.mst.mkSaltCache),
              drKey.rootKey :: bs.nonB2RootKeys, bs.b2SrcRecs, bs.b2RootHitAtRec))
      have hSA : evalAuthM5MonARecvSchedule P { monA.mst with hyb := hstDecA } kEntry bEntry opkPk? secrets msg =
          mxPair >>= fun ((drKey, rc'), ((rk1, ck1_0), rrc')) =>
            pure ((decRes drKey rk1 ck1_0, rc', rrc', mst1.idealRootCache, mst1.mkSaltCache), false) := by
        unfold evalAuthM5MonARecvSchedule; dsimp only [mxPair]; rw [hDecAEq, hIrcAEq, hMkcAEq, hMatch]
        simp only [hUncF, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
        exact bind_congr fun ⟨drKey, rc'⟩ => bind_congr fun ⟨⟨rk1, ck1_0⟩, rrc'⟩ =>
          hDecFold drKey rk1 ck1_0 (fun o => ((o, rc', rrc', mst1.idealRootCache, mst1.mkSaltCache), false))
      have hSB : evalAuthM5MonBRecvSchedule P { monB with mst := { monB.mst with hyb := hstDecM } }
            kEntry bEntry opkPk? secrets msg =
          mxPair >>= fun ((drKey, rc'), ((rk1, ck1_0), rrc')) =>
            pure ((decRes drKey rk1 ck1_0, rc', rrc', mst1.idealRootCache, monB.mst.mkSaltCache),
              drKey.rootKey :: bs.nonB2RootKeys, false) := by
        unfold evalAuthM5MonBRecvSchedule; dsimp only [mxPair]; rw [hDecMEq, hSync.irc_monB, hSync.nonB2_eq, hMatch]
        simp only [hUncF, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
        exact bind_congr fun ⟨drKey, rc'⟩ => bind_congr fun ⟨⟨rk1, ck1_0⟩, rrc'⟩ =>
          hDecFold drKey rk1 ck1_0 (fun o => ((o, rc', rrc', mst1.idealRootCache, monB.mst.mkSaltCache),
            drKey.rootKey :: bs.nonB2RootKeys, false))
      dsimp only [s1, s2]; rw [hS1, hS2, hSB2, hSA, hSB]; simp only [bind_assoc, pure_bind]; rw [hIf1, hIf1]
      refine evalDist_bind_true_le_sum5 mxPair _ _ _ _ _ _ (fun ⟨⟨drKey, rc'⟩, ⟨⟨rk1, ck1_0⟩, rrc'⟩⟩ hMx => ?_)
      have hSup2 : (decRes drKey rk1 ck1_0, rc', rrc', mst1.idealRootCache, mst2.mkSaltCache) ∈
          support (evalAuthM5RecvSchedule .g4_fn P { mst2 with hyb := hstDec2 } kEntry bEntry opkPk? secrets msg) := by
        rw [hS2, MonadAttach.mem_support_bind]
        exact ⟨((drKey, rc'), ((rk1, ck1_0), rrc')), hMx, by rw [mem_support_pure_iff]⟩
      have hSupB2 : ((decRes drKey rk1 ck1_0, rc', rrc', mst1.idealRootCache, bs.tr.mst.mkSaltCache),
          drKey.rootKey :: bs.nonB2RootKeys, bs.b2SrcRecs, bs.b2RootHitAtRec) ∈
          support (evalAuthM5B2RecvSchedule false none sampleBytes32 P
            { bs with tr := { bs.tr with mst := { bs.tr.mst with hyb := hstDecB } } }
            kVal jVal kEntry bEntry opkPk? secrets msg) := by
        rw [hSB2, MonadAttach.mem_support_bind]
        exact ⟨((drKey, rc'), ((rk1, ck1_0), rrc')), hMx, by rw [mem_support_pure_iff]⟩
      exact hCloseSync _ _ _ _ _ _ _ _ _ _ hSup2 hSupB2
    cases hSender : findHonestPrincipal P hstDec1.base.principals msg.hdr.ikAPk with
    | none => exact hSubB (by rw [hSender])
    | some ps =>
      rcases ps with ⟨sIdx, sEntry⟩
      cases hCorr : sEntry.corrupted with
      | true => exact hSubB (by rw [hSender]; dsimp only; rw [hCorr]; rfl)
      | false =>
        have hS1 : evalAuthM5RecvSchedule .g3_8_send P { mst1 with hyb := hstDec1 } kEntry bEntry opkPk? secrets msg =
            mxPair >>= fun ((drKey, rc'), ((rk1, ck1_0), rrc')) =>
              pure (decRes drKey rk1 ck1_0, rc', rrc', mst1.idealRootCache, mst1.mkSaltCache) := by
          unfold evalAuthM5RecvSchedule; dsimp only [mxPair]
          simp only [AuthM5Stage.forcedNone, hMatch, hSender, hCorr, Bool.not_false, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
          exact bind_congr fun ⟨drKey, rc'⟩ => bind_congr fun ⟨⟨rk1, ck1_0⟩, rrc'⟩ =>
            hDecFold drKey rk1 ck1_0 (fun o => (o, rc', rrc', mst1.idealRootCache, mst1.mkSaltCache))
        have hS2 : evalAuthM5RecvSchedule .g4_fn P { mst2 with hyb := hstDec2 } kEntry bEntry opkPk? secrets msg =
            mxPair >>= fun ((_, rc'), (_, rrc')) =>
              pure (none, rc', rrc', mst1.idealRootCache, mst2.mkSaltCache) := by
          unfold evalAuthM5RecvSchedule; dsimp only [mxPair]; rw [hDec2Eq, hSync.irc_2]
          simp only [AuthM5Stage.forcedNone, hMatch, hSender, hCorr, Bool.not_false, Bool.and_true,
            ↓reduceIte, bind_assoc, pure_bind]
          exact bind_congr fun ⟨_, _⟩ => bind_congr fun ⟨⟨_, _⟩, _⟩ => rfl
        let wasMiss : Bool := (hstDec1.base.roCache.find? (fun (inp, _) => inp == secrets)).isNone
        have hSB2 : evalAuthM5B2RecvSchedule false none sampleBytes32 P
              { bs with tr := { bs.tr with mst := { bs.tr.mst with hyb := hstDecB } } }
              kVal jVal kEntry bEntry opkPk? secrets msg =
            mxPair >>= fun ((drKey, rc'), (_, rrc')) =>
              pure ((none, rc', rrc', mst1.idealRootCache, bs.tr.mst.mkSaltCache),
                bs.nonB2RootKeys,
                (if wasMiss then
                  { srcSlot := bs.recvCount, uIdx := sIdx, bKey := (kVal, jVal),
                    secrets := secrets, rkStar := drKey.rootKey } :: bs.b2SrcRecs
                 else bs.b2SrcRecs),
                (if bs.nonB2RootKeys.contains drKey.rootKey then bs.recvCount :: bs.b2RootHitAtRec
                 else bs.b2RootHitAtRec)) := by
          unfold evalAuthM5B2RecvSchedule; dsimp only [mxPair]
          rw [hDecBEq, hSync.irc_bs, hMatch, hSender]
          simp only [hCorr, Bool.not_false, ↓reduceIte, evalHkdfOrRo, Bool.not_true, Bool.false_eq_true, wasMiss]
          cases hRoF : hstDec1.base.roCache.find? (fun (inp, _) => inp == secrets) with
          | none =>
            have hNeq : ((none : Option ℕ) == some bs.recvCount) = false := rfl
            simp only [hNeq, Option.isNone_none, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
            exact bind_congr fun _ => bind_congr fun ⟨⟨_, _⟩, _⟩ => rfl
          | some _ =>
            simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
            exact bind_congr fun ⟨⟨_, _⟩, _⟩ => rfl
        have hSA : evalAuthM5MonARecvSchedule P { monA.mst with hyb := hstDecA } kEntry bEntry opkPk? secrets msg =
            mxPair >>= fun ((_, rc'), (_, rrc')) =>
              pure ((none, rc', rrc', mst1.idealRootCache, mst1.mkSaltCache), false) := by
          unfold evalAuthM5MonARecvSchedule; dsimp only [mxPair]
          rw [hDecAEq, hIrcAEq, hMkcAEq, hMatch, hSender]
          simp only [hCorr, Bool.not_false, ↓reduceIte, bind_assoc, pure_bind]
          exact bind_congr fun ⟨_, _⟩ => bind_congr fun ⟨⟨_, _⟩, _⟩ => rfl
        have hSB : evalAuthM5MonBRecvSchedule P { monB with mst := { monB.mst with hyb := hstDecM } }
              kEntry bEntry opkPk? secrets msg =
            mxPair >>= fun ((drKey, rc'), ((_, ck1_0), rrc')) =>
              pure ((none, rc', rrc', mst1.idealRootCache, monB.mst.mkSaltCache),
                bs.nonB2RootKeys,
                if bs.nonB2RootKeys.contains drKey.rootKey then false
                else match P.spqrInitRecv drKey.pqrKey msg.pqRatchetMsg with
                  | none => false
                  | some (_, spqrSalt?) =>
                    (P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?) ad msg.aeadCt).isSome) := by
          unfold evalAuthM5MonBRecvSchedule; dsimp only [mxPair]
          rw [hDecMEq, hSync.irc_monB, hSync.nonB2_eq, hMatch, hSender]
          simp only [hCorr, Bool.not_false, ↓reduceIte, bind_assoc, pure_bind]
          exact bind_congr fun ⟨_, _⟩ => bind_congr fun ⟨⟨_, _⟩, _⟩ => rfl
        rw [hS1, hS2, hSB2, hSA, hSB]; simp only [bind_assoc, pure_bind]; rw [hIf1, hIf1]
        refine evalDist_bind_true_le_sum5 mxPair _ _ _ _ _ _ (fun ⟨⟨drKey, rc'⟩, ⟨⟨rk1, ck1_0⟩, rrc'⟩⟩ hMx => ?_)
        have hSup2 : (none, rc', rrc', mst1.idealRootCache, mst2.mkSaltCache) ∈
            support (evalAuthM5RecvSchedule .g4_fn P { mst2 with hyb := hstDec2 } kEntry bEntry opkPk? secrets msg) := by
          rw [hS2, MonadAttach.mem_support_bind]
          exact ⟨((drKey, rc'), ((rk1, ck1_0), rrc')), hMx, by rw [mem_support_pure_iff]⟩
        have hSupB2 : ((none, rc', rrc', mst1.idealRootCache, bs.tr.mst.mkSaltCache),
            bs.nonB2RootKeys,
            (if wasMiss then
              { srcSlot := bs.recvCount, uIdx := sIdx, bKey := (kVal, jVal),
                secrets := secrets, rkStar := drKey.rootKey } :: bs.b2SrcRecs
             else bs.b2SrcRecs),
            (if bs.nonB2RootKeys.contains drKey.rootKey then bs.recvCount :: bs.b2RootHitAtRec
             else bs.b2RootHitAtRec)) ∈
            support (evalAuthM5B2RecvSchedule false none sampleBytes32 P
              { bs with tr := { bs.tr with mst := { bs.tr.mst with hyb := hstDecB } } }
              kVal jVal kEntry bEntry opkPk? secrets msg) := by
          rw [hSB2, MonadAttach.mem_support_bind]
          exact ⟨((drKey, rc'), ((rk1, ck1_0), rrc')), hMx, by rw [mem_support_pure_iff]⟩
        by_cases hHit : bs.nonB2RootKeys.contains drKey.rootKey = true
        · simp only [hHit, ↓reduceIte] at hSupB2 ⊢
          exact hWinB2Hit (decRes drKey rk1 ck1_0) none rc' rrc' mst1.idealRootCache mst1.mkSaltCache
            bs.nonB2RootKeys _ false false hSup2 hSupB2
        · have hHitF : bs.nonB2RootKeys.contains drKey.rootKey = false := Bool.eq_false_iff.mpr hHit
          simp only [hHitF, Bool.false_eq_true, ↓reduceIte] at hSupB2 ⊢; dsimp only [decRes]
          cases hSpqr : P.spqrInitRecv drKey.pqrKey msg.pqRatchetMsg with
          | none => dsimp only; exact hCloseSync _ _ _ _ _ _ _ _ _ _ hSup2 hSupB2
          | some sp =>
            rcases sp with ⟨_, spqrSalt?⟩; dsimp only
            cases hDec : P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?) ad msg.aeadCt with
            | none => simp only [Option.isSome_none]; exact hCloseSync _ _ _ _ _ _ _ _ _ _ hSup2 hSupB2
            | some pt => simp only [Option.isSome_some]; exact hWinFB _ _ _ _ _ _ _ _ _ _ hSup2 hSupB2

/-- `evalAuthM5RecvSchedule .g4_fn` ignores `mkSaltCache`, only passing it through unchanged. -/
private theorem evalAuthM5RecvSchedule_g4_ignore_mkc {S : Setup} (P : Primitives)
    (mst1 mst2 : AuthM5State S) (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry)
    (opkPk? : Option Bytes) (secrets : Bytes) (msg : PreKeyMsg)
    (hH : mst1.hyb = mst2.hyb) (hI : mst1.idealRootCache = mst2.idealRootCache) :
    evalAuthM5RecvSchedule .g4_fn P mst1 kEntry bEntry opkPk? secrets msg =
      (fun r => (r.1, r.2.1, r.2.2.1, r.2.2.2.1, mst1.mkSaltCache)) <$>
        evalAuthM5RecvSchedule .g4_fn P mst2 kEntry bEntry opkPk? secrets msg := by
  unfold evalAuthM5RecvSchedule
  simp only [AuthM5Stage.idealRkSend, AuthM5Stage.idealCkSend, AuthM5Stage.forcedNone,
    AuthM5Stage.idealMkSend, hH, hI]
  cases mst2.hyb.idealSessions.find?
      (matchIdealAuthHandshake P kEntry.ikAPk bEntry.spkPk opkPk? bEntry.pqspkPk msg.hdr) with
  | some s =>
    by_cases hEph : (P.pow8 msg.ephAPk == P.pow8 s.ephAPk) = true
    · simp only [hEph, ↓reduceIte, pure_bind]
      cases P.spqrInitRecv s.drKey.pqrKey msg.pqRatchetMsg with
      | none => rw [map_pure]
      | some sp => rcases sp with ⟨_, spqrSalt?⟩; dsimp only; split_ifs <;> rw [map_pure]
    · simp only [Bool.eq_false_iff.mpr hEph, Bool.false_eq_true, ↓reduceIte,
        pure_bind, map_bind, map_pure]
  | none =>
    simp only [map_bind]
    refine bind_congr fun ⟨drKey, rc'⟩ => ?_
    refine bind_congr fun ⟨⟨rk1, ck1_0⟩, rrc'⟩ => ?_
    cases hFP : findHonestPrincipal P mst2.hyb.base.principals msg.hdr.ikAPk with
    | none =>
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      cases P.spqrInitRecv drKey.pqrKey msg.pqRatchetMsg with
      | none => rw [map_pure]
      | some sp =>
        rcases sp with ⟨_, spqrSalt?⟩; dsimp only
        cases P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?)
          (firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg) msg.aeadCt <;>
          rw [map_pure]
    | some fp =>
      by_cases hC : (!fp.2.corrupted) = true
      · simp only [hC, Bool.true_and, ↓reduceIte, map_pure]
      · simp only [Bool.eq_false_iff.mpr hC, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        cases P.spqrInitRecv drKey.pqrKey msg.pqRatchetMsg with
        | none => rw [map_pure]
        | some sp =>
          rcases sp with ⟨_, spqrSalt?⟩; dsimp only
          cases P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?)
            (firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg) msg.aeadCt <;>
            rw [map_pure]

/-- Helper showing `finishAuthM5RecvOPK` preserves `isAuthG3Abort` across `res?` choices. -/
private theorem isAuthG3Abort_finishRecvOPK_of_none {S : Setup} (checkAuth : Bool) (P : Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk)
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry) (oEntry : OpkEntry)
    (usedTriples' : List (Nat × KeyId × KeyId × Bytes)) (msg : PreKeyMsg)
    (hstDec : AuthHybridState S) (res? : Option (DRKey × Bytes × Bytes × Bytes))
    (rc : List (Bytes × DRKey)) (rrc : List ((Bytes × Bytes) × (Bytes × Bytes)))
    (irc : List ((SessionId S × Bytes) × (Bytes × Bytes)))
    (mkc1 mkc2 : List ((SessionId S × List.Vector UInt8 32) × MessageKeys))
    (hAb : isAuthG3Abort P (finishAuthM5RecvOPK true P k j o kEntry bEntry oEntry usedTriples' msg hstDec
      (none, rc, rrc, irc, mkc1)).2.hyb = true) :
    isAuthG3Abort P (finishAuthM5RecvOPK checkAuth P k j o kEntry bEntry oEntry usedTriples' msg hstDec
      (res?, rc, rrc, irc, mkc2)).2.hyb = true := by
  have hOpkMapEq :
      (hstDec.base.opkEntries.map (fun (idx, e) =>
        if idx == (k.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e))).map
        (fun (_, e) => P.pow8 e.opkPk) =
      hstDec.base.opkEntries.map (fun (_, e) => P.pow8 e.opkPk) := by
    rw [List.map_map]
    refine List.map_congr_left (fun ⟨idx, e⟩ _ => ?_)
    dsimp only [Function.comp]; split_ifs <;> rfl
  have hExt : AuthHybridExtends P
      (finishAuthM5RecvOPK true P k j o kEntry bEntry oEntry usedTriples' msg hstDec (none, rc, rrc, irc, mkc1)).2.hyb
      (finishAuthM5RecvOPK checkAuth P k j o kEntry bEntry oEntry usedTriples' msg hstDec (res?, rc, rrc, irc, mkc2)).2.hyb := by
    unfold finishAuthM5RecvOPK; dsimp only
    cases res? with
    | none =>
      exact ⟨List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _,
        List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _⟩
    | some _ =>
      cases findHonestPrincipal P hstDec.base.principals msg.hdr.ikAPk with
      | none =>
        exact ⟨List.Sublist.refl _, List.Sublist.refl _, hOpkMapEq ▸ List.Sublist.refl _,
          List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _⟩
      | some sp =>
        dsimp only; split_ifs <;>
          exact ⟨List.Sublist.refl _, List.Sublist.refl _, hOpkMapEq ▸ List.Sublist.refl _,
            List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _⟩
  exact isAuthG3Abort_mono_of_extends P hExt hAb

/-- Helper showing `finishAuthM5RecvNoOPK` preserves `isAuthG3Abort` across `res?` choices. -/
private theorem isAuthG3Abort_finishRecvNoOPK_of_none {S : Setup} (checkAuth : Bool) (P : Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk)
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry)
    (usedTriples' : List (Nat × KeyId × KeyId × Bytes)) (msg : PreKeyMsg)
    (hstDec : AuthHybridState S) (res? : Option (DRKey × Bytes × Bytes × Bytes))
    (rc : List (Bytes × DRKey)) (rrc : List ((Bytes × Bytes) × (Bytes × Bytes)))
    (irc : List ((SessionId S × Bytes) × (Bytes × Bytes)))
    (mkc1 mkc2 : List ((SessionId S × List.Vector UInt8 32) × MessageKeys))
    (hAb : isAuthG3Abort P (finishAuthM5RecvNoOPK true P k j l kEntry bEntry usedTriples' msg hstDec
      (none, rc, rrc, irc, mkc1)).2.hyb = true) :
    isAuthG3Abort P (finishAuthM5RecvNoOPK checkAuth P k j l kEntry bEntry usedTriples' msg hstDec
      (res?, rc, rrc, irc, mkc2)).2.hyb = true := by
  have hExt : AuthHybridExtends P
      (finishAuthM5RecvNoOPK true P k j l kEntry bEntry usedTriples' msg hstDec (none, rc, rrc, irc, mkc1)).2.hyb
      (finishAuthM5RecvNoOPK checkAuth P k j l kEntry bEntry usedTriples' msg hstDec (res?, rc, rrc, irc, mkc2)).2.hyb := by
    unfold finishAuthM5RecvNoOPK; dsimp only
    cases res? with
    | none =>
      exact ⟨List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _,
        List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _⟩
    | some _ =>
      cases findHonestPrincipal P hstDec.base.principals msg.hdr.ikAPk with
      | none =>
        exact ⟨List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _,
          List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _⟩
      | some sp =>
        dsimp only; split_ifs <;>
          exact ⟨List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _,
            List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _⟩
  exact isAuthG3Abort_mono_of_extends P hExt hAb

private theorem sixWay_recv_common_le {S : Setup} (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (dir : Bool)
    (q : AuthQuery S) (kVal jVal : ℕ) (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry)
    (opkPk? : Option Bytes) (secrets : Bytes) (msg : PreKeyMsg)
    (remT remRR remS remR : ℕ)
    (mst1 mst2 : AuthM5State S) (bs bsStop : AuthM5B2TraceState S)
    (monA : AuthM5MonAState S) (monB : AuthM5MonBState S)
    (hSync : SixWaySyncM5 b P (remT + 1) remRR remS remR mst1 mst2 bs bsStop monA monB)
    (hRoRootPos : isAuthRoRootQuery (.inr q) → 0 < remRR)
    (hSendPos : isAuthSendQuery (.inr q) → 0 < remS)
    (hRecvPos : isAuthRecvQuery (.inr q) → 0 < remR)
    (rKem : _root_.SignalPqxdh.Security.RecvKemRecord)
    (respRecs' : List AuthRespRecord)
    (fin : Bool → AuthHybridState S → AuthM5RecvScheduleRes S → AuthResponse × AuthM5State S)
    (k1 k2 : AuthResponse × AuthM5State S → ProbComp Bool)
    (kDh kStop : AuthResponse × AuthM5B2TraceState S → ProbComp Bool)
    (kA : AuthResponse × AuthM5MonAState S → ProbComp Bool)
    (kB : AuthResponse × AuthM5MonBState S → ProbComp Bool)
    (h1Eq : authM5Step .g3_8_send true S P q mst1 =
      evalAuthM5RecvSchedule .g3_8_send P { mst1 with hyb := { mst1.hyb with recvKemRecs := rKem :: mst1.hyb.recvKemRecs } } kEntry bEntry opkPk? secrets msg >>=
        fun r => pure (fin true { mst1.hyb with recvKemRecs := rKem :: mst1.hyb.recvKemRecs } r))
    (h2Eq : authM5Step .g4_fn false S P q mst2 =
      evalAuthM5RecvSchedule .g4_fn P { mst2 with hyb := { mst2.hyb with recvKemRecs := rKem :: mst2.hyb.recvKemRecs } } kEntry bEntry opkPk? secrets msg >>=
        fun r => pure (fin false { mst2.hyb with recvKemRecs := rKem :: mst2.hyb.recvKemRecs } r))
    (hB2Eq : authM5B2StepCore false none sampleBytes32 S P q bs =
      evalAuthM5B2RecvSchedule false none sampleBytes32 P
        { bs with tr := { bs.tr with mst := { bs.tr.mst with hyb := { bs.tr.mst.hyb with recvKemRecs := rKem :: bs.tr.mst.hyb.recvKemRecs } } } }
        kVal jVal kEntry bEntry opkPk? secrets msg >>= fun (schedRes, nonB2', b2Src', b2Hit') =>
        let (resp, mst') := fin false { bs.tr.mst.hyb with recvKemRecs := rKem :: bs.tr.mst.hyb.recvKemRecs } schedRes
        pure (resp, { bs with
          tr := { bs.tr with mst := mst', respRecs := respRecs' },
          recvCount := bs.recvCount + 1, nonB2RootKeys := nonB2', b2SrcRecs := b2Src', b2RootHitAtRec := b2Hit' }))
    (hAEq : authM5MonAStep S P q monA =
      evalAuthM5MonARecvSchedule P { monA.mst with hyb := { monA.mst.hyb with recvKemRecs := rKem :: monA.mst.hyb.recvKemRecs } } kEntry bEntry opkPk? secrets msg >>=
        fun (schedRes, fA) =>
        let (resp, mst') := fin false { monA.mst.hyb with recvKemRecs := rKem :: monA.mst.hyb.recvKemRecs } schedRes
        pure (resp, { mst := mst', forgedA := monA.forgedA || fA }))
    (hBEq : authM5MonBStep 0 S P q monB =
      evalAuthM5MonBRecvSchedule P { monB with mst := { monB.mst with hyb := { monB.mst.hyb with recvKemRecs := rKem :: monB.mst.hyb.recvKemRecs } } }
        kEntry bEntry opkPk? secrets msg >>= fun (schedRes, nonB2', fB) =>
        let (resp, mst') := fin false { monB.mst.hyb with recvKemRecs := rKem :: monB.mst.hyb.recvKemRecs } schedRes
        pure (resp, {
          mst := mst', sendCount := monB.sendCount, recvCount := monB.recvCount + 1,
          nonB2RootKeys := nonB2', forgedBNoHit := monB.forgedBNoHit || fB }))
    (hCleanAndTF : ∀ res? rc rrc irc,
      (res?, rc, rrc, irc, mst1.mkSaltCache) ∈
        support (evalAuthM5RecvSchedule .g4_fn P { mst1 with hyb := { mst1.hyb with recvKemRecs := rKem :: mst1.hyb.recvKemRecs } } kEntry bEntry opkPk? secrets msg) →
      AuthCleanSessionInvM5 P S (fin false { mst1.hyb with recvKemRecs := rKem :: mst1.hyb.recvKemRecs } (res?, rc,
          rrc, irc, mst1.mkSaltCache)).2 ∧
      fin true { mst1.hyb with recvKemRecs := rKem :: mst1.hyb.recvKemRecs } (res?, rc, rrc, irc, mst1.mkSaltCache) =
        fin false { mst1.hyb with recvKemRecs := rKem :: mst1.hyb.recvKemRecs } (res?, rc, rrc, irc, mst1.mkSaltCache))
    (hFinMk : ∀ ch res? rc rrc irc mkc mkc',
      (fin ch { mst1.hyb with recvKemRecs := rKem :: mst1.hyb.recvKemRecs } (res?, rc, rrc, irc, mkc)).1 =
        (fin ch { mst1.hyb with recvKemRecs := rKem :: mst1.hyb.recvKemRecs } (res?, rc, rrc, irc, mkc')).1 ∧
      (fin ch { mst1.hyb with recvKemRecs := rKem :: mst1.hyb.recvKemRecs } (res?, rc, rrc, irc, mkc)).2.hyb =
        (fin ch { mst1.hyb with recvKemRecs := rKem :: mst1.hyb.recvKemRecs } (res?, rc, rrc, irc, mkc')).2.hyb ∧
      (fin ch { mst1.hyb with recvKemRecs := rKem :: mst1.hyb.recvKemRecs } (res?, rc, rrc, irc,
          mkc)).2.idealRootCache =
        (fin ch { mst1.hyb with recvKemRecs := rKem :: mst1.hyb.recvKemRecs } (res?, rc, rrc, irc,
            mkc')).2.idealRootCache ∧
      (fin ch { mst1.hyb with recvKemRecs := rKem :: mst1.hyb.recvKemRecs } (res?, rc, rrc, irc,
          mkc)).2.mkSaltCache = mkc)
    (hIdlEq : ∀ res? rc rrc irc mkc,
      (fin false { mst1.hyb with recvKemRecs := rKem :: mst1.hyb.recvKemRecs } (res?, rc, rrc, irc,
          mkc)).2.hyb.idealSessions =
        mst1.hyb.idealSessions)
    (hAbFin : ∀ ch res? rc rrc irc mkc1 mkc2,
      isAuthG3Abort P (fin true { mst1.hyb with recvKemRecs := rKem :: mst1.hyb.recvKemRecs } (none, rc, rrc, irc,
          mkc1)).2.hyb = true →
      isAuthG3Abort P (fin ch { mst1.hyb with recvKemRecs := rKem :: mst1.hyb.recvKemRecs } (res?, rc, rrc, irc,
          mkc2)).2.hyb = true)
    (hNext : ∀ r m1' m2' bs' bsS' mA' mB',
      SixWaySyncM5 b P remT
        (if isAuthRoRootQuery (S := S) (.inr q) then remRR - 1 else remRR)
        (if isAuthSendQuery (S := S) (.inr q) then remS - 1 else remS)
        (if isAuthRecvQuery (S := S) (.inr q) then remR - 1 else remR)
        m1' m2' bs' bsS' mA' mB' →
      𝒟[if dir then k1 (r, m1') else k2 (r, m2')] {true} ≤
        𝒟[if dir then k2 (r, m2') else k1 (r, m1')] {true} + 𝒟[kDh (r, bs')] {true} +
        𝒟[kStop (r, bsS')] {true} + 𝒟[kA (r, mA')] {true} + 𝒟[kB (r, mB')] {true})
    (hAbort1 : ∀ r m', isAuthG3Abort P m'.hyb = true → 𝒟[k1 (r, m')] {true} = (2 : ℝ≥0∞)⁻¹)
    (hAbort2 : ∀ r m', isAuthG3Abort P m'.hyb = true → 𝒟[k2 (r, m')] {true} = (2 : ℝ≥0∞)⁻¹)
    (hDh1 : ∀ r bs',
      AuthM5B2RunInv S b P remT
        (if isAuthRoRootQuery (S := S) (.inr q) then remRR - 1 else remRR)
        (if isAuthSendQuery (S := S) (.inr q) then remS - 1 else remS)
        (if isAuthRecvQuery (S := S) (.inr q) then remR - 1 else remR) bs' →
      badAuthM5Dh1StrongLatched P b.q_total bs'.tr = true → 𝒟[kDh (r, bs')] {true} = 1)
    (hStop1 : ∀ r bsS',
      isAuthG3Abort P bsS'.tr.mst.hyb = false →
      badAuthM5Dh1StrongLatched P b.q_total bsS'.tr = false →
      (!bsS'.b2RootHitAtRec.isEmpty) = true → 𝒟[kStop (r, bsS')] {true} = 1)
    (hFA1 : ∀ r mA', mA'.forgedA = true → 𝒟[kA (r, mA')] {true} = 1)
    (hFB1 : ∀ r mB', mB'.forgedBNoHit = true → 𝒟[kB (r, mB')] {true} = 1) :
    let s1 := authM5Step .g3_8_send true S P q mst1 >>= k1
    let s2 := authM5Step .g4_fn false S P q mst2 >>= k2
    𝒟[if dir then s1 else s2] {true} ≤
      𝒟[if dir then s2 else s1] {true} +
      𝒟[authM5B2StepCore false none sampleBytes32 S P q bs >>= kDh] {true} +
      𝒟[authM5B2StepCore false none sampleBytes32 S P q bs >>= kStop] {true} +
      𝒟[authM5MonAStep S P q monA >>= kA] {true} +
      𝒟[authM5MonBStep 0 S P q monB >>= kB] {true} := by
  intro s1 s2
  let hstDec1 := { mst1.hyb with recvKemRecs := rKem :: mst1.hyb.recvKemRecs }
  let hstDec2 := { mst2.hyb with recvKemRecs := rKem :: mst2.hyb.recvKemRecs }
  let hstDecB := { bs.tr.mst.hyb with recvKemRecs := rKem :: bs.tr.mst.hyb.recvKemRecs }
  let hstDecA := { monA.mst.hyb with recvKemRecs := rKem :: monA.mst.hyb.recvKemRecs }
  let hstDecM := { monB.mst.hyb with recvKemRecs := rKem :: monB.mst.hyb.recvKemRecs }
  have hHybA : monA.mst.hyb = mst1.hyb := by rw [← hSync.mst1_eq_monA]
  have hDec2Eq : hstDec2 = hstDec1 := by dsimp only [hstDec2, hstDec1]; rw [hSync.hyb_2]
  have hDecBEq : hstDecB = hstDec1 := by dsimp only [hstDecB, hstDec1]; rw [hSync.hyb_bs]
  have hDecAEq : hstDecA = hstDec1 := by dsimp only [hstDecA, hstDec1]; rw [hHybA]
  have hDecMEq : hstDecM = hstDec1 := by dsimp only [hstDecM, hstDec1]; rw [hSync.hyb_monB]
  let fin1 := fin true hstDec1
  let fin2 := fin false hstDec2
  let finB2 : AuthM5B2RecvSchedRes S → AuthResponse × AuthM5B2TraceState S :=
    fun (schedRes, nonB2', b2Src', b2Hit') =>
      let (resp, mst') := fin false hstDecB schedRes
      (resp,
        { bs with
          tr := { bs.tr with mst := mst', respRecs := respRecs' },
          recvCount := bs.recvCount + 1, nonB2RootKeys := nonB2', b2SrcRecs := b2Src', b2RootHitAtRec := b2Hit' })
  let finA : AuthM5RecvScheduleRes S × Bool → AuthResponse × AuthM5MonAState S :=
    fun (schedRes, fA) =>
      let (resp, mst') := fin false hstDecA schedRes
      (resp, { mst := mst', forgedA := monA.forgedA || fA })
  let finB : AuthM5RecvScheduleRes S × List Bytes × Bool → AuthResponse × AuthM5MonBState S :=
    fun (schedRes, nonB2', fB) =>
      let (resp, mst') := fin false hstDecM schedRes
      (resp,
        { mst := mst', sendCount := monB.sendCount, recvCount := monB.recvCount + 1,
          nonB2RootKeys := nonB2', forgedBNoHit := monB.forgedBNoHit || fB })
  dsimp only [s1, s2]
  rw [h1Eq, h2Eq, hB2Eq, hAEq, hBEq]; simp only [bind_assoc, pure_bind]
  refine sixWay_recvSchedule_le b P hP dir q kVal jVal kEntry bEntry opkPk? secrets msg
    remT remRR remS remR mst1 mst2 bs monA monB
    ⟨hSync.mst1_eq_monA, hSync.hyb_2, hSync.irc_2, hSync.hyb_bs, hSync.irc_bs, rfl,
      hSync.hyb_monB, hSync.irc_monB, hSync.nonB2_eq, hSync.invB2, hSync.clean, hSync.validAead,
      hSync.notAbort, hSync.notDh1, hSync.b2HitEmpty, hSync.notForgedA, hSync.notForgedB⟩
    hRoRootPos hSendPos hRecvPos rKem fin1 fin2 finB2 finA finB k1 k2 kDh kStop kA kB
    ?_ ?_ (fun _ _ _ _ _ _ _ => rfl) hNext hAbort1 hAbort2 hDh1 hStop1 hFA1 hFB1
  · intro res? rc rrc irc mkc1 nb b2s b2h fA fB sr1 sr2 srB2 srMB f1 f2 fB2 fMA fMB hSup2 hSupB2
    have hSup1 : (res?, rc, rrc, irc, mst1.mkSaltCache) ∈
        support (evalAuthM5RecvSchedule .g4_fn P { mst1 with hyb := hstDec1 } kEntry bEntry opkPk? secrets msg) := by
      rw [evalAuthM5RecvSchedule_g4_ignore_mkc P { mst1 with hyb := hstDec1 } { mst2 with hyb := hstDec2 }
        kEntry bEntry opkPk? secrets msg hDec2Eq.symm hSync.irc_2.symm, support_map]
      exact Set.mem_image_of_mem _ hSup2
    obtain ⟨hCl0, hTF0⟩ := hCleanAndTF res? rc rrc irc hSup1
    have hTFEq : fin true hstDec1 sr1 = fin false hstDec1 sr1 := by
      have h1 := hFinMk true res? rc rrc irc mkc1 mst1.mkSaltCache
      have h2 := hFinMk false res? rc rrc irc mkc1 mst1.mkSaltCache
      apply Prod.ext
      · exact h1.1.trans ((congrArg Prod.fst hTF0).trans h2.1.symm)
      · exact authM5State_ext
          (h1.2.1.trans ((congrArg (fun x => x.2.hyb) hTF0).trans h2.2.1.symm))
          (h1.2.2.1.trans ((congrArg (fun x => x.2.idealRootCache) hTF0).trans h2.2.2.1.symm))
          (h1.2.2.2.trans h2.2.2.2.symm)
    have hCl1 : AuthCleanSessionInvM5 P S f1.2 := by
      refine authCleanSessionInvM5_of_hyb_eq ?_ hCl0
      dsimp only [f1, fin1, sr1]; rw [hTFEq]; exact (hFinMk false res? rc rrc irc mkc1 mst1.mkSaltCache).2.1
    have hB2Mem : fB2 ∈ support (authM5B2StepCore false none sampleBytes32 S P q bs) := by
      rw [hB2Eq, MonadAttach.mem_support_bind]
      exact ⟨(srB2, nb, b2s, b2h), hSupB2, by rw [mem_support_pure_iff]⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_, hCl1,
      validIdealAead_of_same_ideal (by dsimp only [f1, fin1, sr1]; rw [hTFEq]; exact hIdlEq res? rc rrc irc mkc1) hSync.validAead,
      hB2Mem⟩
    · dsimp only [f1, f2, fin1, fin2, sr1, sr2]
      rw [hTFEq, hDec2Eq]
      exact (hFinMk false res? rc rrc irc mkc1 mst2.mkSaltCache).1
    · dsimp only [fB2, f2, finB2, fin2, srB2, sr2]
      rw [hDecBEq, hDec2Eq]
      exact (hFinMk false res? rc rrc irc bs.tr.mst.mkSaltCache mst2.mkSaltCache).1
    · dsimp only [fMA, f2, finA, fin2, sr1, sr2]
      rw [hDecAEq, hDec2Eq]
      exact (hFinMk false res? rc rrc irc mkc1 mst2.mkSaltCache).1
    · dsimp only [fMB, f2, finB, fin2, srMB, sr2]
      rw [hDecMEq, hDec2Eq]
      exact (hFinMk false res? rc rrc irc monB.mst.mkSaltCache mst2.mkSaltCache).1
    · dsimp only [f1, fMA, fin1, finA, sr1]; rw [hTFEq, hDecAEq]
    · dsimp only [f2, f1, fin2, fin1, sr2, sr1]
      rw [hTFEq, hDec2Eq]
      exact (hFinMk false res? rc rrc irc mst2.mkSaltCache mkc1).2.1
    · dsimp only [f2, f1, fin2, fin1, sr2, sr1]
      rw [hTFEq, hDec2Eq]
      exact (hFinMk false res? rc rrc irc mst2.mkSaltCache mkc1).2.2.1
    · dsimp only [fB2, f1, finB2, fin1, srB2, sr1]
      rw [hTFEq, hDecBEq]
      exact (hFinMk false res? rc rrc irc bs.tr.mst.mkSaltCache mkc1).2.1
    · dsimp only [fB2, f1, finB2, fin1, srB2, sr1]
      rw [hTFEq, hDecBEq]
      exact (hFinMk false res? rc rrc irc bs.tr.mst.mkSaltCache mkc1).2.2.1
    · dsimp only [fMB, f1, finB, fin1, srMB, sr1]
      rw [hTFEq, hDecMEq]
      exact (hFinMk false res? rc rrc irc monB.mst.mkSaltCache mkc1).2.1
    · dsimp only [fMB, f1, finB, fin1, srMB, sr1]
      rw [hTFEq, hDecMEq]
      exact (hFinMk false res? rc rrc irc monB.mst.mkSaltCache mkc1).2.2.1
    · dsimp only [fMA, finA]; rw [hSync.notForgedA, Bool.false_or]
    · dsimp only [fMB, finB]; rw [hSync.notForgedB, Bool.false_or]
  · intro res1? res2? rc rrc irc mkc1 hAb
    refine ⟨hAbFin true res1? rc rrc irc mkc1 mkc1 hAb, ?_⟩
    dsimp only [fin2]; rw [hDec2Eq]; exact hAbFin false res2? rc rrc irc mkc1 mst2.mkSaltCache hAb

/-- Step-level coupling for `recvOPK`. -/
private theorem sixWay_step_recvOPK_le {S : Setup} (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (dir : Bool)
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (msg : PreKeyMsg)
    (remT remRR remS remR : ℕ)
    (mst1 mst2 : AuthM5State S) (bs bsStop : AuthM5B2TraceState S)
    (monA : AuthM5MonAState S) (monB : AuthM5MonBState S)
    (hSync : SixWaySyncM5 b P (remT + 1) remRR remS remR mst1 mst2 bs bsStop monA monB)
    (hRoRootPos : isAuthRoRootQuery (.inr (.recvOPK k j o msg)) → 0 < remRR)
    (hSendPos : isAuthSendQuery (.inr (.recvOPK k j o msg)) → 0 < remS)
    (hRecvPos : isAuthRecvQuery (.inr (.recvOPK k j o msg)) → 0 < remR)
    (k1 k2 : AuthResponse × AuthM5State S → ProbComp Bool)
    (kDh kStop : AuthResponse × AuthM5B2TraceState S → ProbComp Bool)
    (kA : AuthResponse × AuthM5MonAState S → ProbComp Bool)
    (kB : AuthResponse × AuthM5MonBState S → ProbComp Bool)
    (hNext : ∀ r m1' m2' bs' bsS' mA' mB',
      SixWaySyncM5 b P remT
        (if isAuthRoRootQuery (S := S) (.inr (.recvOPK k j o msg)) then remRR - 1 else remRR)
        (if isAuthSendQuery (S := S) (.inr (.recvOPK k j o msg)) then remS - 1 else remS)
        (if isAuthRecvQuery (S := S) (.inr (.recvOPK k j o msg)) then remR - 1 else remR)
        m1' m2' bs' bsS' mA' mB' →
      𝒟[if dir then k1 (r, m1') else k2 (r, m2')] {true} ≤
        𝒟[if dir then k2 (r, m2') else k1 (r, m1')] {true} + 𝒟[kDh (r, bs')] {true} +
        𝒟[kStop (r, bsS')] {true} + 𝒟[kA (r, mA')] {true} + 𝒟[kB (r, mB')] {true})
    (hAbort1 : ∀ r m', isAuthG3Abort P m'.hyb = true → 𝒟[k1 (r, m')] {true} = (2 : ℝ≥0∞)⁻¹)
    (hAbort2 : ∀ r m', isAuthG3Abort P m'.hyb = true → 𝒟[k2 (r, m')] {true} = (2 : ℝ≥0∞)⁻¹)
    (hDh1 : ∀ r bs',
      AuthM5B2RunInv S b P remT
        (if isAuthRoRootQuery (S := S) (.inr (.recvOPK k j o msg)) then remRR - 1 else remRR)
        (if isAuthSendQuery (S := S) (.inr (.recvOPK k j o msg)) then remS - 1 else remS)
        (if isAuthRecvQuery (S := S) (.inr (.recvOPK k j o msg)) then remR - 1 else remR) bs' →
      badAuthM5Dh1StrongLatched P b.q_total bs'.tr = true → 𝒟[kDh (r, bs')] {true} = 1)
    (hStop1 : ∀ r bsS',
      isAuthG3Abort P bsS'.tr.mst.hyb = false →
      badAuthM5Dh1StrongLatched P b.q_total bsS'.tr = false →
      (!bsS'.b2RootHitAtRec.isEmpty) = true → 𝒟[kStop (r, bsS')] {true} = 1)
    (hFA1 : ∀ r mA', mA'.forgedA = true → 𝒟[kA (r, mA')] {true} = 1)
    (hFB1 : ∀ r mB', mB'.forgedBNoHit = true → 𝒟[kB (r, mB')] {true} = 1) :
    let q := AuthQuery.recvOPK k j o msg
    let s1 := authM5Step .g3_8_send true S P q mst1 >>= k1
    let s2 := authM5Step .g4_fn false S P q mst2 >>= k2
    𝒟[if dir then s1 else s2] {true} ≤
      𝒟[if dir then s2 else s1] {true} +
      𝒟[authM5B2StepCore false none sampleBytes32 S P q bs >>= kDh] {true} +
      𝒟[authM5B2StepStop false none sampleBytes32 S P q bsStop >>= kStop] {true} +
      𝒟[authM5MonAStep S P q monA >>= kA] {true} +
      𝒟[authM5MonBStep 0 S P q monB >>= kB] {true} := by
  intro q s1 s2
  have ⟨hBadF, hColF, hWonF⟩ := sixWaySyncM5_hasWon_false hSync
  have hStopEq : authM5B2StepStop false none sampleBytes32 S P q bsStop =
      authM5B2StepCore false none sampleBytes32 S P q bs := by
    rw [hSync.bsStop_eq]; unfold authM5B2StepStop
    simp only [hSync.b2HitEmpty, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [hStopEq]
  have hSubIf : ∀ (Q : Prop) [Decidable Q] (n : ℕ),
      (n - if Q then 1 else 0) = if Q then n - 1 else n := by intro Q _ n; split_ifs <;> omega
  let rRec : AuthRespRecord := { bKey := (k.val, j.val), ikAPk := msg.hdr.ikAPk, ekAPk := msg.hdr.ekAPk }
  let respRecs' := if msg.hdr.ikAPk.length == 32 && msg.hdr.ekAPk.length == 32 then rRec :: bs.tr.respRecs else bs.tr.respRecs
  let bsBump : AuthM5B2TraceState S := { bs with tr := { bs.tr with respRecs := respRecs' }, recvCount := bs.recvCount + 1 }
  let bBump : AuthM5MonBState S := { monB with recvCount := monB.recvCount + 1 }
  have hEarly :
      authM5Step .g3_8_send true S P q mst1 = pure (.noneResp, mst1) →
      authM5Step .g4_fn false S P q mst2 = pure (.noneResp, mst2) →
      authM5B2StepCore false none sampleBytes32 S P q bs = pure (.noneResp, bsBump) →
      authM5MonAStep S P q monA = pure (.noneResp, monA) →
      authM5MonBStep 0 S P q monB = pure (.noneResp, bBump) →
      𝒟[if dir then s1 else s2] {true} ≤
        𝒟[if dir then s2 else s1] {true} +
        𝒟[authM5B2StepCore false none sampleBytes32 S P q bs >>= kDh] {true} +
        𝒟[authM5B2StepCore false none sampleBytes32 S P q bs >>= kStop] {true} +
        𝒟[authM5MonAStep S P q monA >>= kA] {true} +
        𝒟[authM5MonBStep 0 S P q monB >>= kB] {true} := by
    intro h1 h2 h3 h4 h5
    dsimp only [s1, s2]; rw [h1, h2, h3, h4, h5]; simp only [pure_bind]
    have hInvB2' := (authM5B2StepCore_preserves_inv b P hP false none sampleBytes32 q
      remT remRR remS remR bs hSync.invB2 hRoRootPos hSendPos hRecvPos (by rw [h3, mem_support_pure_iff])).1
    rw [hSubIf, hSubIf, hSubIf] at hInvB2'
    exact sixWay_dispatch_le b P dir (k1 (.noneResp, mst1)) (k2 (.noneResp, mst2))
      (kDh (.noneResp, bsBump)) (kStop (.noneResp, bsBump)) (kA (.noneResp, monA)) (kB (.noneResp, bBump))
      mst1 mst2 bsBump bsBump monA bBump _ _ _ _
      (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 =>
        hNext .noneResp _ _ _ _ _ _ ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17⟩)
      (hAbort1 _ _) (hAbort2 _ _) (hDh1 _ _ hInvB2') (hStop1 _ _) (hFA1 _ _) (hFB1 _ _)
      hSync.mst1_eq_monA hSync.hyb_2 hSync.irc_2 hSync.hyb_bs hSync.irc_bs rfl
      hSync.hyb_monB hSync.irc_monB hSync.nonB2_eq hInvB2' hSync.clean hSync.validAead
  have hHybA : monA.mst.hyb = mst1.hyb := by rw [← hSync.mst1_eq_monA]
  by_cases hG1 : (!(msg.hdr.spkId == UInt32.ofNat j.val && msg.hdr.pqspkId == UInt32.ofNat j.val &&
      msg.hdr.opkId? == some (UInt32.ofNat o.val) && msg.hdr.ikAPk.length == 32 &&
      msg.hdr.ekAPk.length == 32 && msg.ephAPk.length == 32)) = true
  · exact hEarly
      (by unfold authM5Step; simp only [q, hWonF, Bool.true_and, Bool.false_eq_true, ↓reduceIte, hG1])
      (by unfold authM5Step; simp only [q, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hG1])
      (by unfold authM5B2StepCore; simp only [q, hG1, ↓reduceIte]; rfl)
      (by unfold authM5MonAStep; simp only [q, hG1, ↓reduceIte])
      (by unfold authM5MonBStep; simp only [q, hG1, ↓reduceIte]; rfl)
  have hG1F := Bool.eq_false_iff.mpr hG1
  by_cases hG2 : mst1.hyb.base.usedRecvOPK.contains (k.val, j.val, o.val) = true
  · exact hEarly
      (by unfold authM5Step; simp only [q, hWonF, Bool.true_and, Bool.false_eq_true, ↓reduceIte, hG1F, hG2])
      (by unfold authM5Step; rw [hSync.hyb_2]; simp only [q, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hG1F, hG2])
      (by unfold authM5B2StepCore; dsimp only [q]; rw [hSync.hyb_bs]; simp only [hG1F, Bool.false_eq_true, ↓reduceIte, hG2]; rfl)
      (by unfold authM5MonAStep; dsimp only [q]; rw [hHybA]; simp only [hG1F, Bool.false_eq_true, ↓reduceIte, hG2])
      (by unfold authM5MonBStep; dsimp only [q]; rw [hSync.hyb_monB]; simp only [hG1F, Bool.false_eq_true, ↓reduceIte, hG2]; rfl)
  have hG2F := Bool.eq_false_iff.mpr hG2
  by_cases hG3 : (!koskSenderOk P mst1.hyb.base.principals mst1.hyb.base.advKeys msg.hdr.ikAPk) = true
  · exact hEarly
      (by unfold authM5Step; simp only [q, hWonF, Bool.true_and, Bool.false_eq_true, ↓reduceIte, hG1F, hG2F, hG3])
      (by unfold authM5Step; rw [hSync.hyb_2]; simp only [q, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hG1F, hG2F, hG3])
      (by unfold authM5B2StepCore; dsimp only [q]; rw [hSync.hyb_bs]; simp only [hG1F, hG2F, Bool.false_eq_true, ↓reduceIte, hG3]; rfl)
      (by unfold authM5MonAStep; dsimp only [q]; rw [hHybA]; simp only [hG1F, hG2F, Bool.false_eq_true, ↓reduceIte, hG3])
      (by unfold authM5MonBStep; dsimp only [q]; rw [hSync.hyb_monB]; simp only [hG1F, hG2F, Bool.false_eq_true, ↓reduceIte, hG3]; rfl)
  have hG3F := Bool.eq_false_iff.mpr hG3
  cases hK : mst1.hyb.base.principals.find? (fun (idx, _) => idx == k.val) with
  | none =>
    exact hEarly
      (by unfold authM5Step; simp only [q, hWonF, Bool.true_and, Bool.false_eq_true, ↓reduceIte, hG1F, hG2F, hG3F, hK])
      (by unfold authM5Step; rw [hSync.hyb_2]; simp only [q, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hG1F, hG2F, hG3F, hK])
      (by unfold authM5B2StepCore; dsimp only [q]; rw [hSync.hyb_bs]; simp only [hG1F, hG2F, hG3F, Bool.false_eq_true, ↓reduceIte, hK]; rfl)
      (by unfold authM5MonAStep; dsimp only [q]; rw [hHybA]; simp only [hG1F, hG2F, hG3F, Bool.false_eq_true, ↓reduceIte, hK])
      (by unfold authM5MonBStep; dsimp only [q]; rw [hSync.hyb_monB]; simp only [hG1F, hG2F, hG3F, Bool.false_eq_true, ↓reduceIte, hK]; rfl)
  | some kPair =>
    rcases kPair with ⟨kIdx, kEntry⟩
    have hkMem : (k.val, kEntry) ∈ mst1.hyb.base.principals := by
      rw [← beq_iff_eq.mp (List.find?_eq_some_iff_append.mp hK).1]; exact List.mem_of_find?_eq_some hK
    cases hB : mst1.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
    | none =>
      exact hEarly
        (by unfold authM5Step; simp only [q, hWonF, Bool.true_and, Bool.false_eq_true, ↓reduceIte, hG1F, hG2F, hG3F, hK, hB])
        (by unfold authM5Step; rw [hSync.hyb_2]; simp only [q, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hG1F, hG2F, hG3F, hK, hB])
        (by unfold authM5B2StepCore; dsimp only [q]; rw [hSync.hyb_bs]; simp only [hG1F, hG2F, hG3F, Bool.false_eq_true, ↓reduceIte, hK, hB]; rfl)
        (by unfold authM5MonAStep; dsimp only [q]; rw [hHybA]; simp only [hG1F, hG2F, hG3F, Bool.false_eq_true, ↓reduceIte, hK, hB])
        (by unfold authM5MonBStep; dsimp only [q]; rw [hSync.hyb_monB]; simp only [hG1F, hG2F, hG3F, Bool.false_eq_true, ↓reduceIte, hK, hB]; rfl)
    | some bPair =>
      rcases bPair with ⟨bIdx, bEntry⟩
      have hbMem : ((k.val, j.val), bEntry) ∈ mst1.hyb.base.spkBundles := by
        rw [← beq_iff_eq.mp (List.find?_eq_some_iff_append.mp hB).1]; exact List.mem_of_find?_eq_some hB
      cases hO : mst1.hyb.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with
      | none =>
        exact hEarly
          (by unfold authM5Step; simp only [q, hWonF, Bool.true_and, Bool.false_eq_true, ↓reduceIte, hG1F, hG2F, hG3F, hK, hB, hO])
          (by unfold authM5Step; rw [hSync.hyb_2]; simp only [q, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hG1F, hG2F, hG3F, hK, hB, hO])
          (by unfold authM5B2StepCore; dsimp only [q]; rw [hSync.hyb_bs]; simp only [hG1F, hG2F, hG3F, Bool.false_eq_true, ↓reduceIte, hK, hB, hO]; rfl)
          (by unfold authM5MonAStep; dsimp only [q]; rw [hHybA]; simp only [hG1F, hG2F, hG3F, Bool.false_eq_true, ↓reduceIte, hK, hB, hO])
          (by unfold authM5MonBStep; dsimp only [q]; rw [hSync.hyb_monB]; simp only [hG1F, hG2F, hG3F, Bool.false_eq_true, ↓reduceIte, hK, hB, hO]; rfl)
      | some oPair =>
        rcases oPair with ⟨oIdx, oEntry⟩
        by_cases hCons : oEntry.consumed = true
        · exact hEarly
            (by unfold authM5Step; simp only [q, hWonF, Bool.true_and, Bool.false_eq_true, ↓reduceIte, hG1F, hG2F, hG3F, hK, hB, hO, hCons])
            (by unfold authM5Step; rw [hSync.hyb_2]; simp only [q, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hG1F, hG2F, hG3F, hK, hB, hO, hCons])
            (by unfold authM5B2StepCore; dsimp only [q]; rw [hSync.hyb_bs]; simp only [hG1F, hG2F, hG3F, Bool.false_eq_true, ↓reduceIte, hK, hB, hO, hCons]; rfl)
            (by unfold authM5MonAStep; dsimp only [q]; rw [hHybA]; simp only [hG1F, hG2F, hG3F, Bool.false_eq_true, ↓reduceIte, hK, hB, hO, hCons])
            (by unfold authM5MonBStep; dsimp only [q]; rw [hSync.hyb_monB]; simp only [hG1F, hG2F, hG3F, Bool.false_eq_true, ↓reduceIte, hK, hB, hO, hCons]; rfl)
        have hConsF := Bool.eq_false_iff.mpr hCons
        let replayPair := checkAndMarkKyberBaseKeySeen mst1.hyb.base.seenKyberBaseKeys k.val msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk
        by_cases hRepCan : (!replayPair.1 || !P.isCanonical msg.hdr.ekAPk || !P.isCanonical msg.ephAPk) = true
        · dsimp only [replayPair] at hRepCan
          exact hEarly
            (by unfold authM5Step; simp only [q, hWonF, Bool.true_and, Bool.false_eq_true, ↓reduceIte, hG1F, hG2F, hG3F, hK, hB, hO, hConsF]; simp only [hRepCan, ↓reduceIte])
            (by unfold authM5Step; rw [hSync.hyb_2]; simp only [q, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hG1F, hG2F, hG3F, hK, hB, hO, hConsF]; simp only [hRepCan, ↓reduceIte])
            (by unfold authM5B2StepCore; dsimp only [q]; rw [hSync.hyb_bs]; simp only [hG1F, hG2F, hG3F, Bool.false_eq_true, ↓reduceIte, hK, hB, hO, hConsF]; simp only [hRepCan, ↓reduceIte]; rfl)
            (by unfold authM5MonAStep; dsimp only [q]; rw [hHybA]; simp only [hG1F, hG2F, hG3F, Bool.false_eq_true, ↓reduceIte, hK, hB, hO, hConsF]; simp only [hRepCan, ↓reduceIte])
            (by unfold authM5MonBStep; dsimp only [q]; rw [hSync.hyb_monB]; simp only [hG1F, hG2F, hG3F, Bool.false_eq_true, ↓reduceIte, hK, hB, hO, hConsF]; simp only [hRepCan, ↓reduceIte]; rfl)
        have hRepCanF := Bool.eq_false_iff.mpr hRepCan
        have hRepCanF' : (!(checkAndMarkKyberBaseKeySeen mst1.hyb.base.seenKyberBaseKeys k.val msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk).1 ||
            !P.isCanonical msg.hdr.ekAPk || !P.isCanonical msg.ephAPk) = false := hRepCanF
        cases hDec : P.kemDecaps bEntry.pqspkSk msg.hdr.kemCt with
        | none =>
          exact hEarly
            (by unfold authM5Step; simp only [q, hWonF, Bool.true_and, Bool.false_eq_true, ↓reduceIte, hG1F, hG2F, hG3F, hK, hB, hO, hConsF]; simp only [hRepCanF', Bool.false_eq_true, ↓reduceIte]; simp only [hDec])
            (by unfold authM5Step; rw [hSync.hyb_2]; simp only [q, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hG1F, hG2F, hG3F, hK, hB, hO, hConsF]; simp only [hRepCanF', Bool.false_eq_true, ↓reduceIte]; simp only [hDec])
            (by unfold authM5B2StepCore; dsimp only [q]; rw [hSync.hyb_bs]; simp only [hG1F, hG2F, hG3F, Bool.false_eq_true, ↓reduceIte, hK, hB, hO, hConsF]; simp only [hRepCanF', Bool.false_eq_true, ↓reduceIte]; simp only [hDec]; rfl)
            (by unfold authM5MonAStep; dsimp only [q]; rw [hHybA]; simp only [hG1F, hG2F, hG3F, Bool.false_eq_true, ↓reduceIte, hK, hB, hO, hConsF]; simp only [hRepCanF', Bool.false_eq_true, ↓reduceIte]; simp only [hDec])
            (by unfold authM5MonBStep; dsimp only [q]; rw [hSync.hyb_monB]; simp only [hG1F, hG2F, hG3F, Bool.false_eq_true, ↓reduceIte, hK, hB, hO, hConsF]; simp only [hRepCanF', Bool.false_eq_true, ↓reduceIte]; simp only [hDec]; rfl)
        | some ss =>
          have hG1Parts : msg.hdr.spkId = UInt32.ofNat j.val ∧ msg.hdr.pqspkId = UInt32.ofNat j.val := by
            simp only [Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq] at hG1F; exact ⟨hG1F.1.1.1.1.1, hG1F.1.1.1.1.2⟩
          have hRepParts : replayPair.1 = true ∧ P.isCanonical msg.hdr.ekAPk = true := by
            simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hRepCanF; exact ⟨hRepCanF.1.1, hRepCanF.1.2⟩
          have hNotSeen : (k.val, msg.hdr.pqspkId, msg.hdr.spkId, msg.hdr.ekAPk) ∉ mst1.hyb.base.seenKyberBaseKeys := by
            intro hMem
            have hR := hRepParts.1
            dsimp only [replayPair, checkAndMarkKyberBaseKeySeen] at hR
            simp [hMem] at hR
          have hUsedEq : replayPair.2 = (k.val, msg.hdr.pqspkId, msg.hdr.spkId, msg.hdr.ekAPk) :: mst1.hyb.base.seenKyberBaseKeys := by
            dsimp only [replayPair, checkAndMarkKyberBaseKeySeen]; simp [hNotSeen]
          let rKem : _root_.SignalPqxdh.Security.RecvKemRecord :=
            { k := k.val, j := j.val, pqspkPk := bEntry.pqspkPk, pqspkSk := bEntry.pqspkSk, kemCt := msg.hdr.kemCt, kemSs := ss }
          let secrets := buildSecrets (P.x25519 bEntry.spkSk msg.hdr.ikAPk)
            (P.x25519 kEntry.secIKA0 msg.hdr.ekAPk) (P.x25519 bEntry.spkSk msg.hdr.ekAPk)
            (some (P.x25519 oEntry.opkSk msg.hdr.ekAPk)) ss
          refine sixWay_recv_common_le b P hP dir q k.val j.val kEntry bEntry (some oEntry.opkPk) secrets msg
            remT remRR remS remR mst1 mst2 bs bsStop monA monB hSync hRoRootPos hSendPos hRecvPos
            rKem respRecs' (fun ch hst => finishAuthM5RecvOPK ch P k j o kEntry bEntry oEntry replayPair.2 msg hst)
            k1 k2 kDh kStop kA kB ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hNext hAbort1 hAbort2 hDh1 hStop1 hFA1 hFB1
          · unfold authM5Step; simp only [q, hWonF, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
              hG1F, hG2F, hG3F, hK, hB, hO, hConsF]
            simp only [hRepCanF', Bool.false_eq_true, ↓reduceIte]
            simp only [hDec]
            rfl
          · unfold authM5Step; dsimp only [q]; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, hG1F]
            have hH2 := hSync.hyb_2; simp only [hH2, hG2F, hG3F, Bool.false_eq_true, ↓reduceIte, hK, hB, hO, hConsF]
            simp only [hRepCanF', Bool.false_eq_true, ↓reduceIte]; simp only [hDec]; rfl
          · unfold authM5B2StepCore; dsimp only [q]
            have hHB := hSync.hyb_bs
            simp only [hHB, hG1F, hG2F, hG3F, Bool.false_eq_true, ↓reduceIte, hK, hB, hO, hConsF]
            simp only [hRepCanF', Bool.false_eq_true, ↓reduceIte]; simp only [hDec]; rfl
          · unfold authM5MonAStep; dsimp only [q]
            simp only [hHybA, hG1F, hG2F, hG3F, Bool.false_eq_true, ↓reduceIte, hK, hB, hO, hConsF]
            simp only [hRepCanF', Bool.false_eq_true, ↓reduceIte]; simp only [hDec]; rfl
          · unfold authM5MonBStep; dsimp only [q]
            have hHM := hSync.hyb_monB
            simp only [hHM, hG1F, hG2F, hG3F, Bool.false_eq_true, ↓reduceIte, hK, hB, hO, hConsF]
            simp only [hRepCanF', Bool.false_eq_true, ↓reduceIte]; simp only [hDec]; rfl
          · intro res? rc rrc irc hSup1
            have hCA := authM5RecvOPK_preserves_cleanInv .g4_fn rfl false S P hP k j o msg mst1 hSync.clean
              kEntry bEntry oEntry hkMem hbMem hG1Parts.1 hG1Parts.2 hNotSeen hRepParts.2
              { mst1.hyb with recvKemRecs := rKem :: mst1.hyb.recvKemRecs } rfl rfl secrets _ hSup1
            rw [hUsedEq]; exact ⟨hCA.1, hCA.2 hBadF hColF hWonF⟩
          · intro ch res? rc rrc irc mkc mkc'; unfold finishAuthM5RecvOPK; dsimp only
            cases res? with
            | none => exact ⟨rfl, rfl, rfl, rfl⟩
            | some _ => cases findHonestPrincipal P mst1.hyb.base.principals msg.hdr.ikAPk with
              | none => exact ⟨rfl, rfl, rfl, rfl⟩
              | some _ => dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩
          · intro res? rc rrc irc mkc; unfold finishAuthM5RecvOPK; dsimp only
            cases res? with
            | none => rfl
            | some _ => cases findHonestPrincipal P mst1.hyb.base.principals msg.hdr.ikAPk with
              | none => rfl | some _ => dsimp only; split_ifs <;> rfl
          · intro ch res? rc rrc irc mkc1 mkc2 hAb
            exact isAuthG3Abort_finishRecvOPK_of_none ch P k j o kEntry bEntry oEntry replayPair.2 msg _ res? rc rrc irc mkc1 mkc2 hAb

/-- Step-level coupling for `recvNoOPK`. -/
private theorem sixWay_step_recvNoOPK_le {S : Setup} (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (dir : Bool)
    (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk) (msg : PreKeyMsg)
    (remT remRR remS remR : ℕ)
    (mst1 mst2 : AuthM5State S) (bs bsStop : AuthM5B2TraceState S)
    (monA : AuthM5MonAState S) (monB : AuthM5MonBState S)
    (hSync : SixWaySyncM5 b P (remT + 1) remRR remS remR mst1 mst2 bs bsStop monA monB)
    (hRoRootPos : isAuthRoRootQuery (.inr (.recvNoOPK k j l msg)) → 0 < remRR)
    (hSendPos : isAuthSendQuery (.inr (.recvNoOPK k j l msg)) → 0 < remS)
    (hRecvPos : isAuthRecvQuery (.inr (.recvNoOPK k j l msg)) → 0 < remR)
    (k1 k2 : AuthResponse × AuthM5State S → ProbComp Bool)
    (kDh kStop : AuthResponse × AuthM5B2TraceState S → ProbComp Bool)
    (kA : AuthResponse × AuthM5MonAState S → ProbComp Bool)
    (kB : AuthResponse × AuthM5MonBState S → ProbComp Bool)
    (hNext : ∀ r m1' m2' bs' bsS' mA' mB',
      SixWaySyncM5 b P remT
        (if isAuthRoRootQuery (S := S) (.inr (.recvNoOPK k j l msg)) then remRR - 1 else remRR)
        (if isAuthSendQuery (S := S) (.inr (.recvNoOPK k j l msg)) then remS - 1 else remS)
        (if isAuthRecvQuery (S := S) (.inr (.recvNoOPK k j l msg)) then remR - 1 else remR)
        m1' m2' bs' bsS' mA' mB' →
      𝒟[if dir then k1 (r, m1') else k2 (r, m2')] {true} ≤
        𝒟[if dir then k2 (r, m2') else k1 (r, m1')] {true} + 𝒟[kDh (r, bs')] {true} +
        𝒟[kStop (r, bsS')] {true} + 𝒟[kA (r, mA')] {true} + 𝒟[kB (r, mB')] {true})
    (hAbort1 : ∀ r m', isAuthG3Abort P m'.hyb = true → 𝒟[k1 (r, m')] {true} = (2 : ℝ≥0∞)⁻¹)
    (hAbort2 : ∀ r m', isAuthG3Abort P m'.hyb = true → 𝒟[k2 (r, m')] {true} = (2 : ℝ≥0∞)⁻¹)
    (hDh1 : ∀ r bs',
      AuthM5B2RunInv S b P remT
        (if isAuthRoRootQuery (S := S) (.inr (.recvNoOPK k j l msg)) then remRR - 1 else remRR)
        (if isAuthSendQuery (S := S) (.inr (.recvNoOPK k j l msg)) then remS - 1 else remS)
        (if isAuthRecvQuery (S := S) (.inr (.recvNoOPK k j l msg)) then remR - 1 else remR) bs' →
      badAuthM5Dh1StrongLatched P b.q_total bs'.tr = true → 𝒟[kDh (r, bs')] {true} = 1)
    (hStop1 : ∀ r bsS',
      isAuthG3Abort P bsS'.tr.mst.hyb = false →
      badAuthM5Dh1StrongLatched P b.q_total bsS'.tr = false →
      (!bsS'.b2RootHitAtRec.isEmpty) = true → 𝒟[kStop (r, bsS')] {true} = 1)
    (hFA1 : ∀ r mA', mA'.forgedA = true → 𝒟[kA (r, mA')] {true} = 1)
    (hFB1 : ∀ r mB', mB'.forgedBNoHit = true → 𝒟[kB (r, mB')] {true} = 1) :
    let q := AuthQuery.recvNoOPK k j l msg
    let s1 := authM5Step .g3_8_send true S P q mst1 >>= k1
    let s2 := authM5Step .g4_fn false S P q mst2 >>= k2
    𝒟[if dir then s1 else s2] {true} ≤
      𝒟[if dir then s2 else s1] {true} +
      𝒟[authM5B2StepCore false none sampleBytes32 S P q bs >>= kDh] {true} +
      𝒟[authM5B2StepStop false none sampleBytes32 S P q bsStop >>= kStop] {true} +
      𝒟[authM5MonAStep S P q monA >>= kA] {true} +
      𝒟[authM5MonBStep 0 S P q monB >>= kB] {true} := by
  intro q s1 s2
  have ⟨hBadF, hColF, hWonF⟩ := sixWaySyncM5_hasWon_false hSync
  have hStopEq : authM5B2StepStop false none sampleBytes32 S P q bsStop =
      authM5B2StepCore false none sampleBytes32 S P q bs := by
    rw [hSync.bsStop_eq]; unfold authM5B2StepStop
    simp only [hSync.b2HitEmpty, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [hStopEq]
  have hSubIf : ∀ (Q : Prop) [Decidable Q] (n : ℕ),
      (n - if Q then 1 else 0) = if Q then n - 1 else n := by intro Q _ n; split_ifs <;> omega
  let rRec : AuthRespRecord := { bKey := (k.val, j.val), ikAPk := msg.hdr.ikAPk, ekAPk := msg.hdr.ekAPk }
  let respRecs' := if msg.hdr.ikAPk.length == 32 && msg.hdr.ekAPk.length == 32 then rRec :: bs.tr.respRecs else bs.tr.respRecs
  let bsBump : AuthM5B2TraceState S := { bs with tr := { bs.tr with respRecs := respRecs' }, recvCount := bs.recvCount + 1 }
  let bBump : AuthM5MonBState S := { monB with recvCount := monB.recvCount + 1 }
  have hEarly :
      authM5Step .g3_8_send true S P q mst1 = pure (.noneResp, mst1) →
      authM5Step .g4_fn false S P q mst2 = pure (.noneResp, mst2) →
      authM5B2StepCore false none sampleBytes32 S P q bs = pure (.noneResp, bsBump) →
      authM5MonAStep S P q monA = pure (.noneResp, monA) →
      authM5MonBStep 0 S P q monB = pure (.noneResp, bBump) →
      𝒟[if dir then s1 else s2] {true} ≤
        𝒟[if dir then s2 else s1] {true} +
        𝒟[authM5B2StepCore false none sampleBytes32 S P q bs >>= kDh] {true} +
        𝒟[authM5B2StepCore false none sampleBytes32 S P q bs >>= kStop] {true} +
        𝒟[authM5MonAStep S P q monA >>= kA] {true} +
        𝒟[authM5MonBStep 0 S P q monB >>= kB] {true} := by
    intro h1 h2 h3 h4 h5
    dsimp only [s1, s2]; rw [h1, h2, h3, h4, h5]; simp only [pure_bind]
    have hInvB2' := (authM5B2StepCore_preserves_inv b P hP false none sampleBytes32 q
      remT remRR remS remR bs hSync.invB2 hRoRootPos hSendPos hRecvPos (by rw [h3, mem_support_pure_iff])).1
    rw [hSubIf, hSubIf, hSubIf] at hInvB2'
    exact sixWay_dispatch_le b P dir (k1 (.noneResp, mst1)) (k2 (.noneResp, mst2))
      (kDh (.noneResp, bsBump)) (kStop (.noneResp, bsBump)) (kA (.noneResp, monA)) (kB (.noneResp, bBump))
      mst1 mst2 bsBump bsBump monA bBump _ _ _ _
      (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 =>
        hNext .noneResp _ _ _ _ _ _ ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17⟩)
      (hAbort1 _ _) (hAbort2 _ _) (hDh1 _ _ hInvB2') (hStop1 _ _) (hFA1 _ _) (hFB1 _ _)
      hSync.mst1_eq_monA hSync.hyb_2 hSync.irc_2 hSync.hyb_bs hSync.irc_bs rfl
      hSync.hyb_monB hSync.irc_monB hSync.nonB2_eq hInvB2' hSync.clean hSync.validAead
  have hHybA : monA.mst.hyb = mst1.hyb := by rw [← hSync.mst1_eq_monA]
  by_cases hG1 : (!(msg.hdr.spkId == UInt32.ofNat j.val && msg.hdr.pqspkId == UInt32.ofNat j.val &&
      msg.hdr.opkId? == none && msg.hdr.ikAPk.length == 32 &&
      msg.hdr.ekAPk.length == 32 && msg.ephAPk.length == 32)) = true
  · exact hEarly
      (by unfold authM5Step; simp only [q, hWonF, Bool.true_and, Bool.false_eq_true, ↓reduceIte, hG1])
      (by unfold authM5Step; simp only [q, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hG1])
      (by unfold authM5B2StepCore; simp only [q, hG1, ↓reduceIte]; rfl)
      (by unfold authM5MonAStep; simp only [q, hG1, ↓reduceIte])
      (by unfold authM5MonBStep; simp only [q, hG1, ↓reduceIte]; rfl)
  have hG1F := Bool.eq_false_iff.mpr hG1
  by_cases hG2 : mst1.hyb.base.usedRecvNoOPK.contains (k.val, j.val, l.val) = true
  · exact hEarly
      (by unfold authM5Step; simp only [q, hWonF, Bool.true_and, Bool.false_eq_true, ↓reduceIte, hG1F, hG2])
      (by unfold authM5Step; rw [hSync.hyb_2]; simp only [q, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hG1F, hG2])
      (by unfold authM5B2StepCore; dsimp only [q]; rw [hSync.hyb_bs]; simp only [hG1F, Bool.false_eq_true, ↓reduceIte, hG2]; rfl)
      (by unfold authM5MonAStep; dsimp only [q]; rw [hHybA]; simp only [hG1F, Bool.false_eq_true, ↓reduceIte, hG2])
      (by unfold authM5MonBStep; dsimp only [q]; rw [hSync.hyb_monB]; simp only [hG1F, Bool.false_eq_true, ↓reduceIte, hG2]; rfl)
  have hG2F := Bool.eq_false_iff.mpr hG2
  by_cases hG3 : (!koskSenderOk P mst1.hyb.base.principals mst1.hyb.base.advKeys msg.hdr.ikAPk) = true
  · exact hEarly
      (by unfold authM5Step; simp only [q, hWonF, Bool.true_and, Bool.false_eq_true, ↓reduceIte, hG1F, hG2F, hG3])
      (by unfold authM5Step; rw [hSync.hyb_2]; simp only [q, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hG1F, hG2F, hG3])
      (by unfold authM5B2StepCore; dsimp only [q]; rw [hSync.hyb_bs]; simp only [hG1F, hG2F, Bool.false_eq_true, ↓reduceIte, hG3]; rfl)
      (by unfold authM5MonAStep; dsimp only [q]; rw [hHybA]; simp only [hG1F, hG2F, Bool.false_eq_true, ↓reduceIte, hG3])
      (by unfold authM5MonBStep; dsimp only [q]; rw [hSync.hyb_monB]; simp only [hG1F, hG2F, Bool.false_eq_true, ↓reduceIte, hG3]; rfl)
  have hG3F := Bool.eq_false_iff.mpr hG3
  cases hK : mst1.hyb.base.principals.find? (fun (idx, _) => idx == k.val) with
  | none =>
    exact hEarly
      (by unfold authM5Step; simp only [q, hWonF, Bool.true_and, Bool.false_eq_true, ↓reduceIte, hG1F, hG2F, hG3F, hK])
      (by unfold authM5Step; rw [hSync.hyb_2]; simp only [q, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hG1F, hG2F, hG3F, hK])
      (by unfold authM5B2StepCore; dsimp only [q]; rw [hSync.hyb_bs]; simp only [hG1F, hG2F, hG3F, Bool.false_eq_true, ↓reduceIte, hK]; rfl)
      (by unfold authM5MonAStep; dsimp only [q]; rw [hHybA]; simp only [hG1F, hG2F, hG3F, Bool.false_eq_true, ↓reduceIte, hK])
      (by unfold authM5MonBStep; dsimp only [q]; rw [hSync.hyb_monB]; simp only [hG1F, hG2F, hG3F, Bool.false_eq_true, ↓reduceIte, hK]; rfl)
  | some kPair =>
    rcases kPair with ⟨kIdx, kEntry⟩
    have hkMem : (k.val, kEntry) ∈ mst1.hyb.base.principals := by
      rw [← beq_iff_eq.mp (List.find?_eq_some_iff_append.mp hK).1]; exact List.mem_of_find?_eq_some hK
    cases hB : mst1.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
    | none =>
      exact hEarly
        (by unfold authM5Step; simp only [q, hWonF, Bool.true_and, Bool.false_eq_true, ↓reduceIte, hG1F, hG2F, hG3F, hK, hB])
        (by unfold authM5Step; rw [hSync.hyb_2]; simp only [q, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hG1F, hG2F, hG3F, hK, hB])
        (by unfold authM5B2StepCore; dsimp only [q]; rw [hSync.hyb_bs]; simp only [hG1F, hG2F, hG3F, Bool.false_eq_true, ↓reduceIte, hK, hB]; rfl)
        (by unfold authM5MonAStep; dsimp only [q]; rw [hHybA]; simp only [hG1F, hG2F, hG3F, Bool.false_eq_true, ↓reduceIte, hK, hB])
        (by unfold authM5MonBStep; dsimp only [q]; rw [hSync.hyb_monB]; simp only [hG1F, hG2F, hG3F, Bool.false_eq_true, ↓reduceIte, hK, hB]; rfl)
    | some bPair =>
      rcases bPair with ⟨bIdx, bEntry⟩
      have hbMem : ((k.val, j.val), bEntry) ∈ mst1.hyb.base.spkBundles := by
        rw [← beq_iff_eq.mp (List.find?_eq_some_iff_append.mp hB).1]; exact List.mem_of_find?_eq_some hB
      let replayPair := checkAndMarkKyberBaseKeySeen mst1.hyb.base.seenKyberBaseKeys k.val msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk
      by_cases hRepCan : (!replayPair.1 || !P.isCanonical msg.hdr.ekAPk || !P.isCanonical msg.ephAPk) = true
      · dsimp only [replayPair] at hRepCan
        exact hEarly
          (by unfold authM5Step; simp only [q, hWonF, Bool.true_and, Bool.false_eq_true, ↓reduceIte, hG1F, hG2F, hG3F, hK, hB]; simp only [hRepCan, ↓reduceIte])
          (by unfold authM5Step; rw [hSync.hyb_2]; simp only [q, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hG1F, hG2F, hG3F, hK, hB]; simp only [hRepCan, ↓reduceIte])
          (by unfold authM5B2StepCore; dsimp only [q]; rw [hSync.hyb_bs]; simp only [hG1F, hG2F, hG3F, Bool.false_eq_true, ↓reduceIte, hK, hB]; simp only [hRepCan, ↓reduceIte]; rfl)
          (by unfold authM5MonAStep; dsimp only [q]; rw [hHybA]; simp only [hG1F, hG2F, hG3F, Bool.false_eq_true, ↓reduceIte, hK, hB]; simp only [hRepCan, ↓reduceIte])
          (by unfold authM5MonBStep; dsimp only [q]; rw [hSync.hyb_monB]; simp only [hG1F, hG2F, hG3F, Bool.false_eq_true, ↓reduceIte, hK, hB]; simp only [hRepCan, ↓reduceIte]; rfl)
      have hRepCanF := Bool.eq_false_iff.mpr hRepCan
      have hRepCanF' : (!(checkAndMarkKyberBaseKeySeen mst1.hyb.base.seenKyberBaseKeys k.val msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk).1 ||
          !P.isCanonical msg.hdr.ekAPk || !P.isCanonical msg.ephAPk) = false := hRepCanF
      cases hDec : P.kemDecaps bEntry.pqspkSk msg.hdr.kemCt with
      | none =>
        exact hEarly
          (by unfold authM5Step; simp only [q, hWonF, Bool.true_and, Bool.false_eq_true, ↓reduceIte, hG1F, hG2F, hG3F, hK, hB]; simp only [hRepCanF', Bool.false_eq_true, ↓reduceIte]; simp only [hDec])
          (by unfold authM5Step; rw [hSync.hyb_2]; simp only [q, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hG1F, hG2F, hG3F, hK, hB]; simp only [hRepCanF', Bool.false_eq_true, ↓reduceIte]; simp only [hDec])
          (by unfold authM5B2StepCore; dsimp only [q]; rw [hSync.hyb_bs]; simp only [hG1F, hG2F, hG3F, Bool.false_eq_true, ↓reduceIte, hK, hB]; simp only [hRepCanF', Bool.false_eq_true, ↓reduceIte]; simp only [hDec]; rfl)
          (by unfold authM5MonAStep; dsimp only [q]; rw [hHybA]; simp only [hG1F, hG2F, hG3F, Bool.false_eq_true, ↓reduceIte, hK, hB]; simp only [hRepCanF', Bool.false_eq_true, ↓reduceIte]; simp only [hDec])
          (by unfold authM5MonBStep; dsimp only [q]; rw [hSync.hyb_monB]; simp only [hG1F, hG2F, hG3F, Bool.false_eq_true, ↓reduceIte, hK, hB]; simp only [hRepCanF', Bool.false_eq_true, ↓reduceIte]; simp only [hDec]; rfl)
      | some ss =>
        have hG1Parts : msg.hdr.spkId = UInt32.ofNat j.val ∧ msg.hdr.pqspkId = UInt32.ofNat j.val := by
          simp only [Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq] at hG1F; exact ⟨hG1F.1.1.1.1.1, hG1F.1.1.1.1.2⟩
        have hRepParts : replayPair.1 = true ∧ P.isCanonical msg.hdr.ekAPk = true := by
          simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hRepCanF; exact ⟨hRepCanF.1.1, hRepCanF.1.2⟩
        have hNotSeen : (k.val, msg.hdr.pqspkId, msg.hdr.spkId, msg.hdr.ekAPk) ∉ mst1.hyb.base.seenKyberBaseKeys := by
          intro hMem
          have hR := hRepParts.1
          dsimp only [replayPair, checkAndMarkKyberBaseKeySeen] at hR
          simp [hMem] at hR
        have hUsedEq : replayPair.2 = (k.val, msg.hdr.pqspkId, msg.hdr.spkId, msg.hdr.ekAPk) :: mst1.hyb.base.seenKyberBaseKeys := by
          dsimp only [replayPair, checkAndMarkKyberBaseKeySeen]; simp [hNotSeen]
        let rKem : _root_.SignalPqxdh.Security.RecvKemRecord :=
          { k := k.val, j := j.val, pqspkPk := bEntry.pqspkPk, pqspkSk := bEntry.pqspkSk, kemCt := msg.hdr.kemCt, kemSs := ss }
        let secrets := buildSecrets (P.x25519 bEntry.spkSk msg.hdr.ikAPk)
          (P.x25519 kEntry.secIKA0 msg.hdr.ekAPk) (P.x25519 bEntry.spkSk msg.hdr.ekAPk) none ss
        refine sixWay_recv_common_le b P hP dir q k.val j.val kEntry bEntry none secrets msg
          remT remRR remS remR mst1 mst2 bs bsStop monA monB hSync hRoRootPos hSendPos hRecvPos
          rKem respRecs' (fun ch hst => finishAuthM5RecvNoOPK ch P k j l kEntry bEntry replayPair.2 msg hst)
          k1 k2 kDh kStop kA kB ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hNext hAbort1 hAbort2 hDh1 hStop1 hFA1 hFB1
        · unfold authM5Step; simp only [q, hWonF, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
            hG1F, hG2F, hG3F, hK, hB]; simp only [hRepCanF', Bool.false_eq_true, ↓reduceIte]; simp only [hDec]; rfl
        · unfold authM5Step; dsimp only [q]; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, hG1F]
          have hH2 := hSync.hyb_2; simp only [hH2, hG2F, hG3F, Bool.false_eq_true, ↓reduceIte, hK, hB]
          simp only [hRepCanF', Bool.false_eq_true, ↓reduceIte]; simp only [hDec]; rfl
        · unfold authM5B2StepCore; dsimp only [q]
          have hHB := hSync.hyb_bs; simp only [hHB, hG1F, hG2F, hG3F, Bool.false_eq_true, ↓reduceIte, hK, hB]
          simp only [hRepCanF', Bool.false_eq_true, ↓reduceIte]; simp only [hDec]; rfl
        · unfold authM5MonAStep; dsimp only [q]
          simp only [hHybA, hG1F, hG2F, hG3F, Bool.false_eq_true, ↓reduceIte, hK, hB]
          simp only [hRepCanF', Bool.false_eq_true, ↓reduceIte]; simp only [hDec]; rfl
        · unfold authM5MonBStep; dsimp only [q]
          have hHM := hSync.hyb_monB; simp only [hHM, hG1F, hG2F, hG3F, Bool.false_eq_true, ↓reduceIte, hK, hB]
          simp only [hRepCanF', Bool.false_eq_true, ↓reduceIte]; simp only [hDec]; rfl
        · intro res? rc rrc irc hSup1
          have hCA := authM5RecvNoOPK_preserves_cleanInv .g4_fn rfl false S P hP k j l msg mst1 hSync.clean
            kEntry bEntry hkMem hbMem hG1Parts.1 hG1Parts.2 hNotSeen hRepParts.2
            { mst1.hyb with recvKemRecs := rKem :: mst1.hyb.recvKemRecs } rfl rfl secrets _ hSup1
          rw [hUsedEq]; exact ⟨hCA.1, hCA.2 hBadF hColF hWonF⟩
        · intro ch res? rc rrc irc mkc mkc'; unfold finishAuthM5RecvNoOPK; dsimp only
          cases res? with
          | none => exact ⟨rfl, rfl, rfl, rfl⟩
          | some _ => cases findHonestPrincipal P mst1.hyb.base.principals msg.hdr.ikAPk with
            | none => exact ⟨rfl, rfl, rfl, rfl⟩
            | some _ => dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩
        · intro res? rc rrc irc mkc; unfold finishAuthM5RecvNoOPK; dsimp only
          cases res? with
          | none => rfl
          | some _ => cases findHonestPrincipal P mst1.hyb.base.principals msg.hdr.ikAPk with
            | none => rfl | some _ => dsimp only; split_ifs <;> rfl
        · intro ch res? rc rrc irc mkc1 mkc2 hAb
          exact isAuthG3Abort_finishRecvNoOPK_of_none ch P k j l kEntry bEntry replayPair.2 msg _ res? rc rrc irc mkc1 mkc2 hAb

/-- Full oracle-computation 6-way coupling across `.g3_8_send` (`checkAuth = true`),
    `.g4_fn` (`checkAuth = false`), `B2` (`badAuthM5Dh1StrongLatched`), `B2Stop` (bad-root-hit),
    `MonA` (`forgedA`), and `MonB 0` (`forgedBNoHit`). -/
private theorem simulateQ_sixWay_le {S : Setup} (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (dir : Bool) (secb : Bool) :
    ∀ (oa : OracleComp (unifSpec + authSpec S) Bool)
      (remT remRR remS remR : ℕ)
      (mst1 mst2 : AuthM5State S) (bs bsStop : AuthM5B2TraceState S)
      (monA : AuthM5MonAState S) (monB : AuthM5MonBState S),
      OracleComp.IsQueryBoundP oa (fun q => isGameQuery q = true) remT →
      OracleComp.IsQueryBoundP oa (isAuthRoRootQuery (S := S)) remRR →
      OracleComp.IsQueryBoundP oa (isAuthSendQuery (S := S)) remS →
      OracleComp.IsQueryBoundP oa (isAuthRecvQuery (S := S)) remR →
      SixWaySyncM5 b P remT remRR remS remR mst1 mst2 bs bsStop monA monB →
      let e1 := (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5State S) ProbComp) +
          pqxdhAuthM5Impl1Key .g3_8_send true S P) oa).run mst1 >>=
          fun p => finalizeAuthM5 S P true secb p.1 p.2
      let e2 := (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5State S) ProbComp) +
          pqxdhAuthM5Impl1Key .g4_fn false S P) oa).run mst2 >>=
          fun p => finalizeAuthM5 S P false secb p.1 p.2
      𝒟[if dir then e1 else e2] {true} ≤
        𝒟[if dir then e2 else e1] {true} +
        𝒟[(simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5B2TraceState S) ProbComp) +
            pqxdhAuthM5B2ImplCore false none sampleBytes32 S P) oa).run bs >>=
          fun p => pure (badAuthM5Dh1StrongLatched P b.q_total p.2.tr)] {true} +
        𝒟[(simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5B2TraceState S) ProbComp) +
            pqxdhAuthM5B2ImplStop false none sampleBytes32 S P) oa).run bsStop >>=
          fun p => pure (!isAuthG3Abort P p.2.tr.mst.hyb &&
            !badAuthM5Dh1StrongLatched P b.q_total p.2.tr &&
            !p.2.b2RootHitAtRec.isEmpty)] {true} +
        𝒟[(simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5MonAState S) ProbComp) +
            pqxdhAuthM5MonAImpl S P) oa).run monA >>=
          fun p => pure p.2.forgedA] {true} +
        𝒟[(simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5MonBState S) ProbComp) +
            pqxdhAuthM5MonBImpl 0 S P) oa).run monB >>=
          fun p => pure p.2.forgedBNoHit] {true} := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure b' =>
    intro remT remRR remS remR mst1 mst2 bs bsStop monA monB _ _ _ _ hSync e1 e2
    have hWonF := (sixWaySyncM5_hasWon_false hSync).2.2
    have hFinEq : finalizeAuthM5 S P true secb b' mst1 = finalizeAuthM5 S P false secb b' mst2 := by
      unfold finalizeAuthM5; rw [hSync.hyb_2, hWonF]
      simp only [Bool.true_and, Bool.false_and]
    have hE1 : e1 = finalizeAuthM5 S P true secb b' mst1 := by
      dsimp only [e1]; rw [simulateQ_pure, StateT.run_pure, pure_bind]
    have hE2 : e2 = finalizeAuthM5 S P false secb b' mst2 := by
      dsimp only [e2]; rw [simulateQ_pure, StateT.run_pure, pure_bind]
    rw [hE1, hE2, hFinEq]
    cases dir <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
      exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
        (le_add_of_le_of_nonneg le_rfl zero_le) zero_le) zero_le) zero_le
  | query_bind t mx ih =>
    intro remT remRR remS remR mst1 mst2 bs bsStop monA monB hT hRR hS hR hSync e1 e2
    rw [OracleComp.isQueryBoundP_query_bind_iff] at hT hRR hS hR
    rcases t with uq | gq
    · dsimp only [e1, e2]
      simp only [simulateQ_run_query_inl_m, bind_assoc]
      have hIf1 : ∀ (f g : Fin (uq + 1) → ProbComp Bool),
          (if dir then ($ᵗ Fin (uq + 1)) >>= f else ($ᵗ Fin (uq + 1)) >>= g) =
          (($ᵗ Fin (uq + 1)) >>= fun u => if dir then f u else g u) := by
        intro f g; cases dir <;> rfl
      rw [hIf1, hIf1]
      refine evalDist_bind_true_le_sum5 ($ᵗ Fin (uq + 1)) _ _ _ _ _ _ (fun u _ => ?_)
      have hT' := hT.2 u; have hRR' := hRR.2 u; have hS' := hS.2 u; have hR' := hR.2 u
      simp only [isGameQuery, isAuthRoRootQuery, isAuthSendQuery, isAuthRecvQuery,
        Bool.false_eq_true, ↓reduceIte] at hT' hRR' hS' hR'
      exact ih u remT remRR remS remR mst1 mst2 bs bsStop monA monB hT' hRR' hS' hR' hSync
    · have hTPos : 0 < remT := hT.1.resolve_left (fun h => h rfl)
      obtain ⟨remT', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : remT ≠ 0)
      have hRoRootPos : isAuthRoRootQuery (.inr gq) → 0 < remRR := fun h => hRR.1.resolve_left (fun hn => hn h)
      have hSendPos : isAuthSendQuery (.inr gq) → 0 < remS := fun h => hS.1.resolve_left (fun hn => hn h)
      have hRecvPos : isAuthRecvQuery (.inr gq) → 0 < remR := fun h => hR.1.resolve_left (fun hn => hn h)
      have hTCont : ∀ r, OracleComp.IsQueryBoundP (mx r) (fun q => isGameQuery q = true) remT' := by
        intro r; have hr := hT.2 r
        have hG : isGameQuery (Sum.inr gq : Nat ⊕ AuthQuery S) = true := rfl
        simpa only [hG, ↓reduceIte, Nat.succ_sub_one] using hr
      dsimp only [e1, e2]
      simp only [simulateQ_run_query_inr_m, bind_assoc,
        pqxdhAuthM5Impl1Key, pqxdhAuthM5B2ImplCore, pqxdhAuthM5B2ImplStop,
        pqxdhAuthM5MonAImpl, pqxdhAuthM5MonBImpl, StateT.run_mk]
      have hNext : ∀ r m1' m2' bs' bsS' mA' mB',
          SixWaySyncM5 b P remT'
            (if isAuthRoRootQuery (S := S) (.inr gq) then remRR - 1 else remRR)
            (if isAuthSendQuery (S := S) (.inr gq) then remS - 1 else remS)
            (if isAuthRecvQuery (S := S) (.inr gq) then remR - 1 else remR)
            m1' m2' bs' bsS' mA' mB' →
          𝒟[if dir then
              (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5State S) ProbComp) +
                pqxdhAuthM5Impl1Key .g3_8_send true S P) (mx r)).run m1' >>= fun p => finalizeAuthM5 S P true secb p.1 p.2
            else
              (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5State S) ProbComp) +
                pqxdhAuthM5Impl1Key .g4_fn false S P) (mx r)).run m2' >>= fun p => finalizeAuthM5 S P false secb p.1 p.2] {true} ≤
          𝒟[if dir then
              (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5State S) ProbComp) +
                pqxdhAuthM5Impl1Key .g4_fn false S P) (mx r)).run m2' >>= fun p => finalizeAuthM5 S P false secb p.1 p.2
            else
              (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5State S) ProbComp) +
                pqxdhAuthM5Impl1Key .g3_8_send true S P) (mx r)).run m1' >>= fun p => finalizeAuthM5 S P true secb p.1 p.2] {true} +
          𝒟[(simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5B2TraceState S) ProbComp) +
              pqxdhAuthM5B2ImplCore false none sampleBytes32 S P) (mx r)).run bs' >>=
            fun p => pure (badAuthM5Dh1StrongLatched P b.q_total p.2.tr)] {true} +
          𝒟[(simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5B2TraceState S) ProbComp) +
              pqxdhAuthM5B2ImplStop false none sampleBytes32 S P) (mx r)).run bsS' >>=
            fun p => pure (!isAuthG3Abort P p.2.tr.mst.hyb &&
              !badAuthM5Dh1StrongLatched P b.q_total p.2.tr &&
              !p.2.b2RootHitAtRec.isEmpty)] {true} +
          𝒟[(simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5MonAState S) ProbComp) +
              pqxdhAuthM5MonAImpl S P) (mx r)).run mA' >>=
            fun p => pure p.2.forgedA] {true} +
          𝒟[(simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5MonBState S) ProbComp) +
              pqxdhAuthM5MonBImpl 0 S P) (mx r)).run mB' >>=
            fun p => pure p.2.forgedBNoHit] {true} :=
        fun r m1' m2' bs' bsS' mA' mB' hSy =>
          ih r remT' _ _ _ m1' m2' bs' bsS' mA' mB' (hTCont r) (hRR.2 r) (hS.2 r) (hR.2 r) hSy
      have hAb1 := fun r m' hAb => evalDist_authM5_eq_half_of_abort .g3_8_send true P secb (mx r) m' hAb
      have hAb2 := fun r m' hAb => evalDist_authM5_eq_half_of_abort .g4_fn false P secb (mx r) m' hAb
      have hDh1 := fun r bs' hInv hDh => evalDist_b2_badDh1_eq_one b P hP (mx r) remT' _ _ _ bs'
        (hTCont r) (hRR.2 r) (hS.2 r) (hR.2 r) hInv hDh
      have hSt1 := fun r bsS' hAb hDh hNE => evalDist_b2Stop_eq_one_of_hit b P (mx r) bsS' hAb hDh hNE
      have hFA1 := fun r mA' hF => evalDist_monA_eq_one_of_forged P (mx r) mA' hF
      have hFB1 := fun r mB' hF => evalDist_monB_eq_one_of_forged 0 P (mx r) mB' hF
      cases gq with
      | sendOPK u i bundle m0 m1 =>
        exact sixWay_step_send_le b P hP dir (.sendOPK u i bundle m0 m1) trivial
          remT' remRR remS remR mst1 mst2 bs bsStop monA monB hSync hRoRootPos hSendPos hRecvPos
          _ _ _ _ _ _ hNext hAb1 hAb2 hDh1 hSt1 hFA1 hFB1
      | sendNoOPK u i bundle m0 m1 =>
        exact sixWay_step_send_le b P hP dir (.sendNoOPK u i bundle m0 m1) trivial
          remT' remRR remS remR mst1 mst2 bs bsStop monA monB hSync hRoRootPos hSendPos hRecvPos
          _ _ _ _ _ _ hNext hAb1 hAb2 hDh1 hSt1 hFA1 hFB1
      | recvOPK k j o msg =>
        exact sixWay_step_recvOPK_le b P hP dir k j o msg
          remT' remRR remS remR mst1 mst2 bs bsStop monA monB hSync hRoRootPos hSendPos hRecvPos
          _ _ _ _ _ _ hNext hAb1 hAb2 hDh1 hSt1 hFA1 hFB1
      | recvNoOPK k j l msg =>
        exact sixWay_step_recvNoOPK_le b P hP dir k j l msg
          remT' remRR remS remR mst1 mst2 bs bsStop monA monB hSync hRoRootPos hSendPos hRecvPos
          _ _ _ _ _ _ hNext hAb1 hAb2 hDh1 hSt1 hFA1 hFB1
      | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
        | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
        exact sixWay_step_basic_le b P hP dir _ ⟨by simp [isAuthSendQuery], by simp [isAuthRecvQuery]⟩
          remT' remRR remS remR mst1 mst2 bs bsStop monA monB hSync hRoRootPos hSendPos hRecvPos
          _ _ _ _ _ _ hNext hAb1 hAb2 hDh1 hSt1 hFA1 hFB1

/-- Initial `SixWaySyncM5` holds on empty states for any `secb : Bool`. -/
private theorem sixWaySyncM5_empty (S : Setup) (b : QueryBudget) (P : Primitives) (secb : Bool) :
    SixWaySyncM5 b P b.q_total b.q_roRoot S.N_send_tot S.N_recv_tot
      (AuthM5State.empty S secb) (AuthM5State.empty S secb)
      (AuthM5B2TraceState.empty S secb) (AuthM5B2TraceState.empty S secb)
      (AuthM5MonAState.empty S secb) (AuthM5MonBState.empty S secb) where
  mst1_eq_monA := rfl
  hyb_2        := rfl
  irc_2        := rfl
  hyb_bs       := rfl
  irc_bs       := rfl
  bsStop_eq    := rfl
  hyb_monB     := rfl
  irc_monB     := rfl
  nonB2_eq     := rfl
  invB2        := authM5B2RunInv_empty S b P secb
  clean        := authCleanSessionInvM5_empty P S secb
  validAead    := fun _ hs => nomatch hs
  notAbort     := by
    unfold isAuthG3Abort hasEcPkCollisionAuth allHonestEcPksAuth hasBadSigAuth hasKemPkCollisionAuth
      allHonestKemPksAuth hasBadKemShCrAuth _root_.SignalPqxdh.Security.hasBadKemShCrRecords
    simp [AuthM5State.empty, AuthHybridState.empty, AuthState.empty, HasAuthState.toAuthState,
      HasAuthState.toInitKemRecs, HasAuthState.toRecvKemRecs, hasDuplicateBytes]
  notDh1       := by
    unfold badAuthM5Dh1StrongLatched badAuthM5Dh1StrongLatchedAt
    simp [AuthM5B2TraceState.empty, AuthM5G4TraceState.empty, badAuthM5Dh1StrongAt,
      AuthM5State.empty, AuthHybridState.empty, AuthState.empty]
  b2HitEmpty   := rfl
  notForgedA   := rfl
  notForgedB   := rfl

/-! ## Section 4: Top-level `G3.8_send → G4_fn` monitor decomposition theorem -/

/-- Up-to-bad decomposition of `|authM5Adv .g3_8_send - authM5Adv .g4_fn|` into Case-A (`DH1`)
    `GapDhWithSign`, Case-B2 bad-root collision, Branch-A forgery monitor `runAuthM5MonA`,
    and Branch-B no-hit forgery monitor `runAuthM5MonB 0`. -/
theorem authM5_g3_8_to_monA_monB_le (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (A : BoundedAdv (AuthAdversary S) b) :
    |authM5Adv .g3_8_send S P A.1 - authM5Adv .g4_fn S P A.1| ≤
      2 * ((S.N_spk_tot : ℝ) * (S.N_id : ℝ) *
        GapDhWithSignReal P P.isValidDhTriple P.pow8 (fgAuth1KeyGapDhRecvAdv S b A)) +
      2 * ((S.N_recv_tot : ℝ) * ((b.q_roRoot : ℝ) + (S.N_sess_tot : ℝ)) / (2 : ℝ) ^ 256) +
      2 * (𝒟[runAuthM5MonA S P A.1] {true}).toReal +
      2 * (𝒟[runAuthM5MonB 0 S P A.1] {true}).toReal := by
  have hDir : ∀ dir : Bool,
      𝒟[if dir then authM5ExpWith .g3_8_send true S P A.1 else authM5ExpWith .g4_fn false S P A.1] {true} ≤
        𝒟[if dir then authM5ExpWith .g4_fn false S P A.1 else authM5ExpWith .g3_8_send true S P A.1] {true} +
        𝒟[runAuthM5B2Trace S P A.1 >>= fun p => pure (badAuthM5Dh1StrongLatched P b.q_total p.2.2.tr)] {true} +
        𝒟[runAuthM5B2TraceStop S P A.1 >>= fun p =>
            pure (!isAuthG3Abort P p.2.2.tr.mst.hyb &&
              !badAuthM5Dh1StrongLatched P b.q_total p.2.2.tr &&
              !p.2.2.b2RootHitAtRec.isEmpty)] {true} +
        𝒟[runAuthM5MonA S P A.1] {true} +
        𝒟[runAuthM5MonB 0 S P A.1] {true} := by
    intro dir
    unfold authM5ExpWith runAuthM5B2Trace runAuthM5B2TraceCore runAuthM5B2TraceStop
      runAuthM5B2TraceStopCore runAuthM5MonA runAuthM5MonB
    simp only [bind_assoc, pure_bind]
    have hIf : ∀ (f g : Bool → ProbComp Bool),
        (if dir then ($ᵗ Bool) >>= f else ($ᵗ Bool) >>= g) =
        (($ᵗ Bool) >>= fun secb => if dir then f secb else g secb) := by
      intro f g; cases dir <;> rfl
    rw [hIf, hIf]
    refine evalDist_bind_true_le_sum5 ($ᵗ Bool) _ _ _ _ _ _ (fun secb _ => ?_)
    exact simulateQ_sixWay_le b P hP dir secb A.1.run b.q_total b.q_roRoot S.N_send_tot S.N_recv_tot
      (AuthM5State.empty S secb) (AuthM5State.empty S secb)
      (AuthM5B2TraceState.empty S secb) (AuthM5B2TraceState.empty S secb)
      (AuthM5MonAState.empty S secb) (AuthM5MonBState.empty S secb)
      A.2.2.2.2.2.1 A.2.2.2.2.1 A.2.2.1 A.2.2.2.1 (sixWaySyncM5_empty S b P secb)
  have hDhBound :
      (𝒟[runAuthM5B2Trace S P A.1 >>= fun p =>
          pure (badAuthM5Dh1StrongLatched P b.q_total p.2.2.tr)] {true}).toReal ≤
      (S.N_spk_tot : ℝ) * (S.N_id : ℝ) *
        GapDhWithSignReal P P.isValidDhTriple P.pow8 (fgAuth1KeyGapDhRecvAdv S b A) := by
    have hLe :
        𝒟[runAuthM5B2Trace S P A.1 >>= fun p =>
            pure (badAuthM5Dh1StrongLatched P b.q_total p.2.2.tr)] {true} ≤
        𝒟[runAuthM5G4Trace S P A.1 >>= fun x =>
            pure (badAuthM5Dh1Latched P b.q_total x.2.2)] {true} := by
      rw [← map_tr_runAuthM5B2Trace S P A.1, bind_map_left]
      rw [evalDist_bind_true_eq_probExpect, evalDist_bind_true_eq_probExpect]
      refine probExpect_mono_of_support (runAuthM5B2Trace S P A.1) _ _ (fun p _ => ?_)
      cases hS : badAuthM5Dh1StrongLatched P b.q_total p.2.2.tr
      · simp
      · simp [badAuthM5Dh1StrongLatched_imp P b.q_total p.2.2.tr hS]
    exact (ENNReal.toReal_mono (MeasureTheory.measure_ne_top _ _) hLe).trans
      (prob_badAuthM5Dh1Latched_le_gapDhWithSign S b P hP A)
  have hStopBound :
      (𝒟[runAuthM5B2TraceStop S P A.1 >>= fun p =>
          pure (!isAuthG3Abort P p.2.2.tr.mst.hyb &&
            !badAuthM5Dh1StrongLatched P b.q_total p.2.2.tr &&
            !p.2.2.b2RootHitAtRec.isEmpty)] {true}).toReal ≤
      (S.N_recv_tot : ℝ) * ((b.q_roRoot : ℝ) + (S.N_sess_tot : ℝ)) / (2 : ℝ) ^ 256 := by
    have hLe := prob_b2RootHitStopStrong_le P hP A
    have hRhsTop :
        ((S.N_recv_tot : ℝ≥0∞) * ((b.q_roRoot : ℝ≥0∞) + (S.N_sess_tot : ℝ≥0∞)) / (2 : ℝ≥0∞) ^ 256) ≠ ⊤ := by
      refine ENNReal.div_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top _, ENNReal.natCast_ne_top _⟩)) ?_
      exact pow_ne_zero 256 (by norm_num)
    have hToR := ENNReal.toReal_mono hRhsTop hLe
    refine hToR.trans_eq ?_
    rw [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_add (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _),
      ENNReal.toReal_natCast, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
      ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  have hG4Eq : authM5Adv .g4_fn S P A.1 = (𝒟[authM5ExpWith .g4_fn false S P A.1].boolBias).toReal := by
    unfold authM5Adv authM5Exp
    rw [evalDist_authM5ExpWith_forcedNone_checkAuth .g4_fn rfl S P hP A.1]
  have hG38Eq : authM5Adv .g3_8_send S P A.1 = (𝒟[authM5ExpWith .g3_8_send true S P A.1].boolBias).toReal := rfl
  rw [hG38Eq, hG4Eq]
  have hBias := abs_sub_boolBias_toReal_le_two_mul_abs_sub
    (authM5ExpWith .g3_8_send true S P A.1) (authM5ExpWith .g4_fn false S P A.1)
  have hSumTop :
      ∀ (a c d e f : ℝ≥0∞), a ≠ ⊤ → c ≠ ⊤ → d ≠ ⊤ → e ≠ ⊤ → f ≠ ⊤ →
        (a + c + d + e + f).toReal = a.toReal + c.toReal + d.toReal + e.toReal + f.toReal := by
    intro a c d e f ha hc hd he hf
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
        ⟨ENNReal.add_ne_top.mpr ⟨ha, hc⟩, hd⟩, he⟩) hf,
      ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ha, hc⟩, hd⟩) he,
      ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ha, hc⟩) hd,
      ENNReal.toReal_add ha hc]
  have hAbs :
      |(𝒟[authM5ExpWith .g3_8_send true S P A.1] {true}).toReal -
       (𝒟[authM5ExpWith .g4_fn false S P A.1] {true}).toReal| ≤
      (𝒟[runAuthM5B2Trace S P A.1 >>= fun p => pure (badAuthM5Dh1StrongLatched P b.q_total p.2.2.tr)] {true}).toReal +
      (𝒟[runAuthM5B2TraceStop S P A.1 >>= fun p =>
          pure (!isAuthG3Abort P p.2.2.tr.mst.hyb &&
            !badAuthM5Dh1StrongLatched P b.q_total p.2.2.tr &&
            !p.2.2.b2RootHitAtRec.isEmpty)] {true}).toReal +
      (𝒟[runAuthM5MonA S P A.1] {true}).toReal +
      (𝒟[runAuthM5MonB 0 S P A.1] {true}).toReal := by
    rw [abs_sub_le_iff]
    constructor
    · have h1 := hDir true; simp only [↓reduceIte] at h1
      have h1R := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
        ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨MeasureTheory.measure_ne_top _ _,
          MeasureTheory.measure_ne_top _ _⟩, MeasureTheory.measure_ne_top _ _⟩,
          MeasureTheory.measure_ne_top _ _⟩, MeasureTheory.measure_ne_top _ _⟩) h1
      rw [hSumTop _ _ _ _ _ (MeasureTheory.measure_ne_top _ _) (MeasureTheory.measure_ne_top _ _)
        (MeasureTheory.measure_ne_top _ _) (MeasureTheory.measure_ne_top _ _) (MeasureTheory.measure_ne_top _ _)] at h1R
      linarith
    · have h2 := hDir false; simp only [Bool.false_eq_true, ↓reduceIte] at h2
      have h2R := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
        ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨MeasureTheory.measure_ne_top _ _,
          MeasureTheory.measure_ne_top _ _⟩, MeasureTheory.measure_ne_top _ _⟩,
          MeasureTheory.measure_ne_top _ _⟩, MeasureTheory.measure_ne_top _ _⟩) h2
      rw [hSumTop _ _ _ _ _ (MeasureTheory.measure_ne_top _ _) (MeasureTheory.measure_ne_top _ _)
        (MeasureTheory.measure_ne_top _ _) (MeasureTheory.measure_ne_top _ _) (MeasureTheory.measure_ne_top _ _)] at h2R
      linarith
  linarith

end Proofs.SignalPqxdh.Security
