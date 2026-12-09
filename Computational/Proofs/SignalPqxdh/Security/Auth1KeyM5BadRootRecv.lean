/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5Base -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5GapDhRecv -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5RootRo -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopC2
import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopC2b
import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopC6c
import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopC6c2
import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopC6c3
import Computational.Proofs.SignalPqxdh.Security.Collisions
import Computational.Proofs.SignalPqxdh.Security.FgGapDh
import Computational.Proofs.SignalPqxdh.Security.FgGapDhC
import Computational.Proofs.SignalPqxdh.Security.RoKemHopA
import VCVio.EvalDist.Monad.Basic
import VCVio.OracleComp.EvalDist.Measure

/-!
# Audit M5 Type-(b2) `RootKdfRO` collision bound (`Auth1KeyM5BadRootRecv`)

Defines the traced `.g4_fn` (`checkAuth = false`) experiment `runAuthM5B2Trace` tracking:
- `recvCount`: per-receive query slot counter (`0 .. N_recv_tot - 1`),
- `nonB2RootKeys`: every `rk` passed to `evalRootKdfOrRo` by a non-(b2) query (`roRootQuery`,
  non-ideal `send*`, or non-(b2) `recv*`),
- `b2SrcRecs`: every Type-(b2) `recv*` cache miss in `roCache`,
- `b2RootHitAtRec`: receive slots `j` where a Type-(b2) `recv*` observes `drKey.rootKey ∈
  nonB2RootKeys`, and
- `b2SrcHitLatched`: source slots latched on `corruptIK` of their sender.

Proves:
1. Exact **Lazy RO Discard Elimination** (`evalDist_runAuthM5B2Trace_eq_lazy`): removing the
   discarded `evalRootKdfOrRo` write on Type-(b2) receives leaves the joint distribution of all
   non-`rootRoCache` state identically unchanged.
2. **RO-Cache Isolation** under `¬isAuthG3Abort ∧ ¬badAuthM5Dh1Latched`: every `b2RootHitAtRec`
   witnesses a source slot `srcSlot < N_recv_tot` with `badRootHitB2FromSrc srcSlot = true`.
3. **Top-level bound** `prob_b2RootHitAny_le`:
   `Pr[!b2RootHitAtRec.isEmpty ∧ ¬isAuthG3Abort ∧ ¬badAuthM5Dh1Latched] ≤
     N_recv_tot * (q_roRoot + N_sess_tot) / 2^256`.
-/

public section

set_option autoImplicit false

open scoped ENNReal BigOperators
open MeasureTheory
open OracleSpec OracleComp
open SignalPqxdh SignalPqxdh.Security
open Proofs.SignalPqxdh.Security.FgGapDh

namespace Proofs.SignalPqxdh.Security

/-! ## Traced `.g4_fn` state and parameterised step -/

/-- Record of a Type-(b2) receive query that missed `roCache` and sampled a fresh `drKey`. -/
structure AuthM5B2SrcRec where
  srcSlot : ℕ
  uIdx    : ℕ
  bKey    : ℕ × ℕ
  secrets : Bytes
  rkStar  : Bytes
  deriving DecidableEq, Repr

/-- Traced `.g4_fn` (`checkAuth = false`) state augmenting `AuthM5G4TraceState S` with
    Type-(b2) root-key collision tracking. -/
structure AuthM5B2TraceState (S : Setup) where
  tr              : AuthM5G4TraceState S
  recvCount       : ℕ := 0
  nonB2RootKeys   : List Bytes := []
  b2SrcRecs       : List AuthM5B2SrcRec := []
  b2RootHitAtRec  : List ℕ := []
  b2SrcHitLatched : List ℕ := []

@[expose] def AuthM5B2TraceState.empty (S : Setup) (secb : Bool) : AuthM5B2TraceState S :=
  { tr := AuthM5G4TraceState.empty S secb }

/-- Sticky per-source-slot bad event: `srcSlot` was a Type-(b2) `roCache` miss with sender `uIdx`
    and root key `rkStar`, and `rkStar ∈ nonB2RootKeys` occurred before `corruptIK uIdx`. -/
@[expose] def badRootHitB2FromSrc {S : Setup} (srcSlot : ℕ) (bs : AuthM5B2TraceState S) : Bool :=
  bs.b2SrcHitLatched.contains srcSlot ||
  bs.b2SrcRecs.any (fun r =>
    r.srcSlot == srcSlot &&
    (match bs.tr.mst.hyb.base.principals.find? (fun (u, _) => u == r.uIdx) with
     | some (_, uEntry) => !uEntry.corrupted
     | none             => false) &&
    bs.nonB2RootKeys.contains r.rkStar)

/-- Replace only `tr.mst.hyb.base.rootRoCache` in `AuthM5B2TraceState S`. -/
@[expose] def withB2RootCache {S : Setup}
    (c : List ((Bytes × Bytes) × (Bytes × Bytes)))
    (bs : AuthM5B2TraceState S) : AuthM5B2TraceState S :=
  { bs with tr := { bs.tr with mst := { bs.tr.mst with
      hyb := { bs.tr.mst.hyb with base := { bs.tr.mst.hyb.base with rootRoCache := c } } } } }

/-- Lookup-equivalence of two `rootRoCache` lists. -/
@[expose] def RootCacheEq
    (c1 c2 : List ((Bytes × Bytes) × (Bytes × Bytes))) : Prop :=
  ∀ k, c1.find? (fun p => p.1 == k) = c2.find? (fun p => p.1 == k)

/-- Traced `send` step (adds `drKey.rootKey` to `nonB2RootKeys` on non-ideal sends). -/
@[expose] def authM5B2SendStep (S : Setup) (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (bs : AuthM5B2TraceState S) : ProbComp (AuthResponse × AuthM5B2TraceState S) := do
  let tr := bs.tr
  let mst := tr.mst
  let hst := mst.hyb
  let st := hst.base
  if m0.length != m1.length then return (.noneResp, bs)
  if st.usedSendSessions.contains sid then return (.noneResp, bs)
  let some (_, uEntry) := st.principals.find? (fun (idx, _) => idx == u.val)
    | return (.noneResp, bs)
  let peerPrincipal? := findHonestPrincipal P st.principals bundle.ikB
  let isFreshPeer : Bool :=
    match peerPrincipal? with
    | some (_, pEntry) => !pEntry.corrupted
    | none             => false
  if !isFreshPeer && m0 != m1 then
    return (.noneResp, bs)
  let msgPlain := if isFreshPeer then (if st.secb then m1 else m0) else m0
  if !koskBundleOk P st.principals st.spkBundles st.opkEntries st.advKeys bundle then
    return (.noneResp, bs)
  let ekASk ← sampleScalar32
  let kemCoins ← sampleCoins32
  let ephASk ← sampleScalar32
  let spqrCoins ← sampleCoins32
  let sigPkB := resolveSigPk P st.principals bundle.ikB
  if !(P.sigVerify sigPkB (encodeEC bundle.spkB) bundle.spkSig &&
       P.sigVerify sigPkB (encodeKEM bundle.pqspkB) bundle.pqspkSig) then
    return (.noneResp, bs)
  let some (ss, kemCt) := P.kemEncaps bundle.pqspkB kemCoins
    | return (.noneResp, bs)
  let ekAPk := P.x25519Base ekASk
  let (spkHon, opkHon, pqspkHon) :=
    checkBundleProvenanceExact P st.principals st.spkBundles st.opkEntries bundle
  let spkHonIdeal := checkBundleSpkHonIdeal P st.principals st.spkBundles bundle
  let isIdealSend : Bool := isFreshPeer || (peerPrincipal?.isSome && spkHonIdeal && pqspkHon)
  let sendRecs' := if isIdealSend then tr.sendRecs else (u.val, bundle.spkB) :: tr.sendRecs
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
  let nonB2' := if isIdealSend then bs.nonB2RootKeys else drKey.rootKey :: bs.nonB2RootKeys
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
    | return (.noneResp,
        { bs with tr := { tr with mst := mstPersisted, sendRecs := sendRecs' },
                  nonB2RootKeys := nonB2' })
  let deriveMessageKeys ←
    if isIdealSend then
      sampleMessageKeys80
    else
      pure (P.deriveMsgKeys mkSeed spqrSalt?)
  let ad := firstMsgAD uEntry.ikAPk bundle.ikB ephAPk pqRatchetMsg
  let aeadCt := P.aeadEnc deriveMessageKeys ad msgPlain
  let (resp, mst') := finishAuthM5Send P sid uEntry peerPrincipal? isFreshPeer isIdealSend bundle m0 m1
    ekASk ekAPk ss kemCt ephASk ephAPk spkHon opkHon pqspkHon
    drKey rk1 ck1_0 mkSeed ck1_1 spqrSalt? pqRatchetMsg deriveMessageKeys ad aeadCt msgPlain
    roCache' rootRoCache' mst
  return (resp,
    { bs with tr := { tr with mst := mst', sendRecs := sendRecs' },
              nonB2RootKeys := nonB2' })

/-- Output of `evalAuthM5B2RecvSchedule`: standard `AuthM5RecvScheduleRes` plus updated
    `nonB2RootKeys`, `b2SrcRecs`, and `b2RootHitAtRec`. -/
abbrev AuthM5B2RecvSchedRes (S : Setup) :=
  AuthM5RecvScheduleRes S × List Bytes × List AuthM5B2SrcRec × List ℕ

/-- Parameterised `.g4_fn` receive schedule tracking `nonB2RootKeys`, `b2SrcRecs`, and
    `b2RootHitAtRec`. When `lazyB2 = true`, Type-(b2) receives omit the discarded `evalRootKdfOrRo`
    call; when `targetSrc = some s` and `bs.recvCount == s`, a Type-(b2) `roCache` miss samples
    `drKey.rootKey` from `sampRk`. -/
@[expose] def evalAuthM5B2RecvSchedule {S : Setup} (lazyB2 : Bool) (targetSrc : Option ℕ)
    (sampRk : ProbComp Bytes) (P : Primitives)
    (bs : AuthM5B2TraceState S) (kVal jVal : ℕ) (kEntry : PrincipalEntry)
    (bEntry : SpkBundleEntry) (opkPk? : Option Bytes) (secrets : Bytes) (msg : PreKeyMsg) :
    ProbComp (AuthM5B2RecvSchedRes S) := do
  let mst := bs.tr.mst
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
          bs.nonB2RootKeys, bs.b2SrcRecs, bs.b2RootHitAtRec)
      | some (_pqrStB, spqrSalt?) =>
        if sameSaltKey spqrSalt? s.spqrSalt? && ad == s.ad && msg.aeadCt == s.aeadCt then
          return ((some (drKey, s.rk1, s.ck1_1, s.msgPlain),
              st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
            bs.nonB2RootKeys, bs.b2SrcRecs, bs.b2RootHitAtRec)
        else
          return ((none, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
            bs.nonB2RootKeys, bs.b2SrcRecs, bs.b2RootHitAtRec)
    else
      let (_, irc') ← evalIdealRootCache mst.idealRootCache s.sid dhRatchet
      return ((none, st.roCache, st.rootRoCache, irc', mst.mkSaltCache),
        bs.nonB2RootKeys, bs.b2SrcRecs, bs.b2RootHitAtRec)
  | none =>
    match senderPrincipal? with
    | some (sIdx, sEntry) =>
      if !sEntry.corrupted then
        let (drKey, roCache', wasMiss) ←
          match st.roCache.find? (fun (inp, _) => inp == secrets) with
          | some (_, dk) => pure (dk, st.roCache, false)
          | none => do
            let dk ←
              if targetSrc == some bs.recvCount then do
                let rk ← sampRk
                let ck ← sampleBytes32
                let pk ← sampleBytes32
                pure { rootKey := rk, chainKey := ck, pqrKey := pk }
              else
                sampleDRKey96
            pure (dk, (secrets, dk) :: st.roCache, true)
        let rootRoCache' ←
          if lazyB2 then
            pure st.rootRoCache
          else do
            let (_, rrc') ← evalRootKdfOrRo true P st.rootRoCache drKey.rootKey dhRatchet
            pure rrc'
        let b2SrcRecs' :=
          if wasMiss then
            { srcSlot := bs.recvCount, uIdx := sIdx, bKey := (kVal, jVal),
              secrets := secrets, rkStar := drKey.rootKey } :: bs.b2SrcRecs
          else
            bs.b2SrcRecs
        let b2Hit' :=
          if bs.nonB2RootKeys.contains drKey.rootKey then
            bs.recvCount :: bs.b2RootHitAtRec
          else
            bs.b2RootHitAtRec
        return ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
          bs.nonB2RootKeys, b2SrcRecs', b2Hit')
      else
        let (drKey, roCache') ← evalHkdfOrRo true P st.roCache secrets
        let ((rk1, ck1_0), rootRoCache') ← evalRootKdfOrRo true P st.rootRoCache drKey.rootKey dhRatchet
        let nonB2' := drKey.rootKey :: bs.nonB2RootKeys
        let mkSeed := P.chainKdfSeed ck1_0
        let ck1_1 := P.chainKdfNext ck1_0
        match P.spqrInitRecv drKey.pqrKey msg.pqRatchetMsg with
        | none =>
          return ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
            nonB2', bs.b2SrcRecs, bs.b2RootHitAtRec)
        | some (_pqrStB, spqrSalt?) =>
          let mk := P.deriveMsgKeys mkSeed spqrSalt?
          match P.aeadDec mk ad msg.aeadCt with
          | none =>
            return ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
              nonB2', bs.b2SrcRecs, bs.b2RootHitAtRec)
          | some pt =>
            return ((some (drKey, rk1, ck1_1, pt),
                roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
              nonB2', bs.b2SrcRecs, bs.b2RootHitAtRec)
    | none =>
      let _ := isUncorruptedHonestSender
      let (drKey, roCache') ← evalHkdfOrRo true P st.roCache secrets
      let ((rk1, ck1_0), rootRoCache') ← evalRootKdfOrRo true P st.rootRoCache drKey.rootKey dhRatchet
      let nonB2' := drKey.rootKey :: bs.nonB2RootKeys
      let mkSeed := P.chainKdfSeed ck1_0
      let ck1_1 := P.chainKdfNext ck1_0
      match P.spqrInitRecv drKey.pqrKey msg.pqRatchetMsg with
      | none =>
        return ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
          nonB2', bs.b2SrcRecs, bs.b2RootHitAtRec)
      | some (_pqrStB, spqrSalt?) =>
        let mk := P.deriveMsgKeys mkSeed spqrSalt?
        match P.aeadDec mk ad msg.aeadCt with
        | none =>
          return ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
            nonB2', bs.b2SrcRecs, bs.b2RootHitAtRec)
        | some pt =>
          return ((some (drKey, rk1, ck1_1, pt),
              roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
            nonB2', bs.b2SrcRecs, bs.b2RootHitAtRec)

/-- Parameterised traced `.g4_fn` (`checkAuth = false`) step. -/
@[expose] def authM5B2StepCore (lazyB2 : Bool) (targetSrc : Option ℕ)
    (sampRk : ProbComp Bytes) (S : Setup) (P : Primitives) (q : AuthQuery S)
    (bs : AuthM5B2TraceState S) : ProbComp (AuthResponse × AuthM5B2TraceState S) := do
  let tr := bs.tr
  let mst := tr.mst
  let hst := mst.hyb
  let st := hst.base
  match q with
  | .corruptIK u =>
    let latched' :=
      latchDh1M5ForPrincipal S P u.val st tr.advRoLog tr.sendRecs tr.respRecs tr.latchedDh1
    let b2Latched' :=
      match st.principals.find? (fun (idx, _) => idx == u.val) with
      | some (_, uEntry) =>
        if !uEntry.corrupted then
          ((bs.b2SrcRecs.filter (fun r =>
            r.uIdx == u.val && bs.nonB2RootKeys.contains r.rkStar)).map (·.srcSlot)) ++
          bs.b2SrcHitLatched
        else bs.b2SrcHitLatched
      | none => bs.b2SrcHitLatched
    let (resp, mst') ← authM5Step .g4_fn false S P (.corruptIK u) mst
    return (resp,
      { bs with tr := { tr with mst := mst', latchedDh1 := latched' },
                b2SrcHitLatched := b2Latched' })
  | .sendOPK u i bundle m0 m1 =>
    if bundle.opkB?.isNone then return (.noneResp, bs)
    authM5B2SendStep S P (.sendOPK u i) u bundle m0 m1 bs
  | .sendNoOPK u i bundle m0 m1 =>
    if bundle.opkB?.isSome then return (.noneResp, bs)
    authM5B2SendStep S P (.sendNoOPK u i) u bundle m0 m1 bs
  | .recvOPK k j o msg =>
    let rRec : AuthRespRecord :=
      { bKey := (k.val, j.val), ikAPk := msg.hdr.ikAPk, ekAPk := msg.hdr.ekAPk }
    let respRecs' :=
      if msg.hdr.ikAPk.length == 32 && msg.hdr.ekAPk.length == 32 then
        rRec :: tr.respRecs
      else tr.respRecs
    let bsBump : AuthM5B2TraceState S :=
      { bs with tr := { tr with respRecs := respRecs' }, recvCount := bs.recvCount + 1 }
    if !(msg.hdr.spkId == UInt32.ofNat j.val &&
         msg.hdr.pqspkId == UInt32.ofNat j.val &&
         msg.hdr.opkId? == some (UInt32.ofNat o.val) &&
         msg.hdr.ikAPk.length == 32 &&
         msg.hdr.ekAPk.length == 32 &&
         msg.ephAPk.length == 32) then
      return (.noneResp, bsBump)
    if st.usedRecvOPK.contains (k.val, j.val, o.val) then return (.noneResp, bsBump)
    if !koskSenderOk P st.principals st.advKeys msg.hdr.ikAPk then return (.noneResp, bsBump)
    let some (_, kEntry) := st.principals.find? (fun (idx, _) => idx == k.val)
      | return (.noneResp, bsBump)
    let some (_, bEntry) := st.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val))
      | return (.noneResp, bsBump)
    let some (_, oEntry) := st.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val))
      | return (.noneResp, bsBump)
    if oEntry.consumed then return (.noneResp, bsBump)
    let (replayOk, usedTriples') :=
      checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys k.val msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk
    if !replayOk || !P.isCanonical msg.hdr.ekAPk || !P.isCanonical msg.ephAPk then
      return (.noneResp, bsBump)
    let some ss := P.kemDecaps bEntry.pqspkSk msg.hdr.kemCt | return (.noneResp, bsBump)
    let rKem : _root_.SignalPqxdh.Security.RecvKemRecord := {
      k := k.val, j := j.val, pqspkPk := bEntry.pqspkPk,
      pqspkSk := bEntry.pqspkSk, kemCt := msg.hdr.kemCt, kemSs := ss
    }
    let hstDec := { hst with recvKemRecs := rKem :: hst.recvKemRecs }
    let bsDec := { bs with tr := { tr with mst := { mst with hyb := hstDec } } }
    let dh1 := P.x25519 bEntry.spkSk msg.hdr.ikAPk
    let dh2 := P.x25519 kEntry.secIKA0 msg.hdr.ekAPk
    let dh3 := P.x25519 bEntry.spkSk msg.hdr.ekAPk
    let dh4 := P.x25519 oEntry.opkSk msg.hdr.ekAPk
    let secrets := buildSecrets dh1 dh2 dh3 (some dh4) ss
    let (schedRes, nonB2', b2Src', b2Hit') ←
      evalAuthM5B2RecvSchedule lazyB2 targetSrc sampRk P bsDec k.val j.val kEntry bEntry
        (some oEntry.opkPk) secrets msg
    let (resp, mst') :=
      finishAuthM5RecvOPK false P k j o kEntry bEntry oEntry usedTriples' msg hstDec schedRes
    return (resp,
      { bs with
        tr := { tr with mst := mst', respRecs := respRecs' }
        recvCount := bs.recvCount + 1
        nonB2RootKeys := nonB2'
        b2SrcRecs := b2Src'
        b2RootHitAtRec := b2Hit' })
  | .recvNoOPK k j l msg =>
    let rRec : AuthRespRecord :=
      { bKey := (k.val, j.val), ikAPk := msg.hdr.ikAPk, ekAPk := msg.hdr.ekAPk }
    let respRecs' :=
      if msg.hdr.ikAPk.length == 32 && msg.hdr.ekAPk.length == 32 then
        rRec :: tr.respRecs
      else tr.respRecs
    let bsBump : AuthM5B2TraceState S :=
      { bs with tr := { tr with respRecs := respRecs' }, recvCount := bs.recvCount + 1 }
    if !(msg.hdr.spkId == UInt32.ofNat j.val &&
         msg.hdr.pqspkId == UInt32.ofNat j.val &&
         msg.hdr.opkId? == none &&
         msg.hdr.ikAPk.length == 32 &&
         msg.hdr.ekAPk.length == 32 &&
         msg.ephAPk.length == 32) then
      return (.noneResp, bsBump)
    if st.usedRecvNoOPK.contains (k.val, j.val, l.val) then return (.noneResp, bsBump)
    if !koskSenderOk P st.principals st.advKeys msg.hdr.ikAPk then return (.noneResp, bsBump)
    let some (_, kEntry) := st.principals.find? (fun (idx, _) => idx == k.val)
      | return (.noneResp, bsBump)
    let some (_, bEntry) := st.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val))
      | return (.noneResp, bsBump)
    let (replayOk, usedTriples') :=
      checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys k.val msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk
    if !replayOk || !P.isCanonical msg.hdr.ekAPk || !P.isCanonical msg.ephAPk then
      return (.noneResp, bsBump)
    let some ss := P.kemDecaps bEntry.pqspkSk msg.hdr.kemCt | return (.noneResp, bsBump)
    let rKem : _root_.SignalPqxdh.Security.RecvKemRecord := {
      k := k.val, j := j.val, pqspkPk := bEntry.pqspkPk,
      pqspkSk := bEntry.pqspkSk, kemCt := msg.hdr.kemCt, kemSs := ss
    }
    let hstDec := { hst with recvKemRecs := rKem :: hst.recvKemRecs }
    let bsDec := { bs with tr := { tr with mst := { mst with hyb := hstDec } } }
    let dh1 := P.x25519 bEntry.spkSk msg.hdr.ikAPk
    let dh2 := P.x25519 kEntry.secIKA0 msg.hdr.ekAPk
    let dh3 := P.x25519 bEntry.spkSk msg.hdr.ekAPk
    let secrets := buildSecrets dh1 dh2 dh3 none ss
    let (schedRes, nonB2', b2Src', b2Hit') ←
      evalAuthM5B2RecvSchedule lazyB2 targetSrc sampRk P bsDec k.val j.val kEntry bEntry
        none secrets msg
    let (resp, mst') :=
      finishAuthM5RecvNoOPK false P k j l kEntry bEntry usedTriples' msg hstDec schedRes
    return (resp,
      { bs with
        tr := { tr with mst := mst', respRecs := respRecs' }
        recvCount := bs.recvCount + 1
        nonB2RootKeys := nonB2'
        b2SrcRecs := b2Src'
        b2RootHitAtRec := b2Hit' })
  | .roQuery secrets =>
    let (resp, mst') ← authM5Step .g4_fn false S P (.roQuery secrets) mst
    return (resp, { bs with tr := { tr with mst := mst', advRoLog := secrets :: tr.advRoLog } })
  | .roRootQuery rk dh =>
    let (resp, mst') ← authM5Step .g4_fn false S P (.roRootQuery rk dh) mst
    return (resp, { bs with tr := { tr with mst := mst' }, nonB2RootKeys := rk :: bs.nonB2RootKeys })
  | q_other =>
    let (resp, mst') ← authM5Step .g4_fn false S P q_other mst
    return (resp, { bs with tr := { tr with mst := mst' } })

@[expose] def pqxdhAuthM5B2ImplCore (lazyB2 : Bool) (targetSrc : Option ℕ)
    (sampRk : ProbComp Bytes) (S : Setup) (P : Primitives) :
    QueryImpl (authSpec S) (StateT (AuthM5B2TraceState S) ProbComp) :=
  fun q => StateT.mk (authM5B2StepCore lazyB2 targetSrc sampRk S P q)

@[expose] def runAuthM5B2TraceCore (lazyB2 : Bool) (targetSrc : Option ℕ)
    (sampRk : ProbComp Bytes) (S : Setup) (P : Primitives) (A : AuthAdversary S) :
    ProbComp (Bool × Bool × AuthM5B2TraceState S) := do
  let secb ← $ᵗ Bool
  let initSt := AuthM5B2TraceState.empty S secb
  let impl :=
    (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5B2TraceState S) ProbComp) +
    pqxdhAuthM5B2ImplCore lazyB2 targetSrc sampRk S P
  let (b', finalBs) ← (simulateQ impl A.run).run initSt
  return (secb, b', finalBs)

/-- Live traced `.g4_fn` (`checkAuth = false`) experiment with Type-(b2) root-key tracking. -/
@[expose] def runAuthM5B2Trace (S : Setup) (P : Primitives) (A : AuthAdversary S) :
    ProbComp (Bool × Bool × AuthM5B2TraceState S) :=
  runAuthM5B2TraceCore false none sampleBytes32 S P A

/-- Lazy-B2 traced `.g4_fn` experiment (omits discarded `evalRootKdfOrRo` writes on Type-(b2)
    receives). -/
@[expose] def runAuthM5B2TraceLazy (S : Setup) (P : Primitives) (A : AuthAdversary S) :
    ProbComp (Bool × Bool × AuthM5B2TraceState S) :=
  runAuthM5B2TraceCore true none sampleBytes32 S P A

/-- Helper: sampling a 64-byte root-KDF output `(r, c)`. -/
@[expose] def sampleRootPairM5 : ProbComp (Bytes × Bytes) := do
  let r ← sampleBytes32
  let c ← sampleBytes32
  pure (r, c)

/-! ## Stopping on first Type-(b2) root-key hit (`runAuthM5B2TraceStop`) -/

/-- Step function that freezes state immediately once `b2RootHitAtRec` becomes non-empty. -/
@[expose] def authM5B2StepStop (lazyB2 : Bool) (targetSrc : Option ℕ)
    (sampRk : ProbComp Bytes) (S : Setup) (P : Primitives) (q : AuthQuery S)
    (bs : AuthM5B2TraceState S) : ProbComp (AuthResponse × AuthM5B2TraceState S) :=
  if !bs.b2RootHitAtRec.isEmpty then pure (.noneResp, bs)
  else authM5B2StepCore lazyB2 targetSrc sampRk S P q bs

@[expose] def pqxdhAuthM5B2ImplStop (lazyB2 : Bool) (targetSrc : Option ℕ)
    (sampRk : ProbComp Bytes) (S : Setup) (P : Primitives) :
    QueryImpl (authSpec S) (StateT (AuthM5B2TraceState S) ProbComp) :=
  fun q => StateT.mk (authM5B2StepStop lazyB2 targetSrc sampRk S P q)

@[expose] def runAuthM5B2TraceStopCore (lazyB2 : Bool) (targetSrc : Option ℕ)
    (sampRk : ProbComp Bytes) (S : Setup) (P : Primitives) (A : AuthAdversary S) :
    ProbComp (Bool × Bool × AuthM5B2TraceState S) := do
  let secb ← $ᵗ Bool
  let initSt := AuthM5B2TraceState.empty S secb
  let impl :=
    (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5B2TraceState S) ProbComp) +
    pqxdhAuthM5B2ImplStop lazyB2 targetSrc sampRk S P
  let (b', finalBs) ← (simulateQ impl A.run).run initSt
  return (secb, b', finalBs)

@[expose] def runAuthM5B2TraceStop (S : Setup) (P : Primitives) (A : AuthAdversary S) :
    ProbComp (Bool × Bool × AuthM5B2TraceState S) :=
  runAuthM5B2TraceStopCore false none sampleBytes32 S P A

@[expose] def runAuthM5B2TraceStopLazy (S : Setup) (P : Primitives) (A : AuthAdversary S) :
    ProbComp (Bool × Bool × AuthM5B2TraceState S) :=
  runAuthM5B2TraceStopCore true none sampleBytes32 S P A

/-! ## Unified receive-step structural decomposition -/

private theorem withB2RootCache_self {S : Setup} (bs : AuthM5B2TraceState S) :
    withB2RootCache bs.tr.mst.hyb.base.rootRoCache bs = bs := rfl

private theorem withB2RootCache_withB2RootCache {S : Setup}
    (c1 c2 : List ((Bytes × Bytes) × (Bytes × Bytes))) (bs : AuthM5B2TraceState S) :
    withB2RootCache c1 (withB2RootCache c2 bs) = withB2RootCache c1 bs := rfl

private theorem finishAuthM5RecvOPK_withRoot {S : Setup} (checkAuth : Bool) (P : Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk)
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry) (oEntry : OpkEntry)
    (usedTriples' : List (ℕ × UInt32 × UInt32 × Bytes)) (msg : PreKeyMsg)
    (hst : AuthHybridState S) (res? : Option (DRKey × Bytes × Bytes × Bytes))
    (roC ca cb : List ((Bytes × Bytes) × (Bytes × Bytes)))
    (roC' : List (Bytes × DRKey))
    (irc : List ((SessionId S × Bytes) × (Bytes × Bytes)))
    (mkc : List ((SessionId S × List.Vector UInt8 32) × MessageKeys)) :
    let hstA := { hst with base := { hst.base with rootRoCache := ca } }
    let rB := finishAuthM5RecvOPK checkAuth P k j o kEntry bEntry oEntry usedTriples' msg
      hst (res?, roC', cb, irc, mkc)
    finishAuthM5RecvOPK checkAuth P k j o kEntry bEntry oEntry usedTriples' msg
      hstA (res?, roC', roC, irc, mkc) =
    (rB.1, { rB.2 with hyb := { rB.2.hyb with base := { rB.2.hyb.base with rootRoCache := roC } } }) := by
  unfold finishAuthM5RecvOPK
  cases res? with
  | none => rfl
  | some r =>
    rcases r with ⟨dk, rk1, ck1_1, pt⟩; dsimp only
    cases findHonestPrincipal P hst.base.principals msg.hdr.ikAPk with
    | none => rfl
    | some sp => dsimp only; split <;> rfl

private theorem finishAuthM5RecvNoOPK_withRoot {S : Setup} (checkAuth : Bool) (P : Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk)
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry)
    (usedTriples' : List (ℕ × UInt32 × UInt32 × Bytes)) (msg : PreKeyMsg)
    (hst : AuthHybridState S) (res? : Option (DRKey × Bytes × Bytes × Bytes))
    (roC ca cb : List ((Bytes × Bytes) × (Bytes × Bytes)))
    (roC' : List (Bytes × DRKey))
    (irc : List ((SessionId S × Bytes) × (Bytes × Bytes)))
    (mkc : List ((SessionId S × List.Vector UInt8 32) × MessageKeys)) :
    let hstA := { hst with base := { hst.base with rootRoCache := ca } }
    let rB := finishAuthM5RecvNoOPK checkAuth P k j l kEntry bEntry usedTriples' msg
      hst (res?, roC', cb, irc, mkc)
    finishAuthM5RecvNoOPK checkAuth P k j l kEntry bEntry usedTriples' msg
      hstA (res?, roC', roC, irc, mkc) =
    (rB.1, { rB.2 with hyb := { rB.2.hyb with base := { rB.2.hyb.base with rootRoCache := roC } } }) := by
  unfold finishAuthM5RecvNoOPK
  cases res? with
  | none => rfl
  | some r =>
    rcases r with ⟨dk, rk1, ck1_1, pt⟩; dsimp only
    cases findHonestPrincipal P hst.base.principals msg.hdr.ikAPk with
    | none => rfl
    | some sp => dsimp only; split <;> rfl

private theorem authM5B2StepCore_recv_cases {S : Setup} (P : Primitives)
    (q : AuthQuery S) (hq : isAuthRecvQuery (S := S) (.inr q)) (bs : AuthM5B2TraceState S) :
    (∃ bsBump : AuthM5B2TraceState S,
      bsBump.recvCount = bs.recvCount + 1 ∧
      bsBump.tr.mst.hyb.base.rootRoCache = bs.tr.mst.hyb.base.rootRoCache ∧
      (∀ c lazyB2 targetSrc sampRk,
        authM5B2StepCore lazyB2 targetSrc sampRk S P q (withB2RootCache c bs) =
          pure (.noneResp, withB2RootCache c bsBump))) ∨
    (∃ (bs0 : AuthM5B2TraceState S) (kVal jVal : ℕ) (kEntry : PrincipalEntry)
        (bEntry : SpkBundleEntry) (opkPk? : Option Bytes) (secrets : Bytes) (msg : PreKeyMsg)
        (kF : AuthM5B2RecvSchedRes S → AuthResponse × AuthM5B2TraceState S),
      bs0.recvCount = bs.recvCount ∧
      bs0.tr.mst.hyb.base.rootRoCache = bs.tr.mst.hyb.base.rootRoCache ∧
      (∀ c lazyB2 targetSrc sampRk,
        authM5B2StepCore lazyB2 targetSrc sampRk S P q (withB2RootCache c bs) =
          evalAuthM5B2RecvSchedule lazyB2 targetSrc sampRk P (withB2RootCache c bs0)
            kVal jVal kEntry bEntry opkPk? secrets msg >>= fun r => pure (kF r)) ∧
      (∀ r, (kF r).2.recvCount = bs.recvCount + 1) ∧
      (∀ res? roC rrc irc mkc nb b2s b2h,
        (kF ((res?, roC, rrc, irc, mkc), nb, b2s, b2h)).2.tr.mst.hyb.base.rootRoCache = rrc) ∧
      (∀ res? roC ca cb irc mkc nb b2s b2h,
        (kF ((res?, roC, ca, irc, mkc), nb, b2s, b2h)).1 =
          (kF ((res?, roC, cb, irc, mkc), nb, b2s, b2h)).1 ∧
        (kF ((res?, roC, ca, irc, mkc), nb, b2s, b2h)).2 =
          withB2RootCache ca (kF ((res?, roC, cb, irc, mkc), nb, b2s, b2h)).2) ∧
      (∀ roC rrc irc mkc nb b2s b2h,
        kF ((none, roC, rrc, irc, mkc), nb, b2s, b2h) =
          (.noneResp, withB2RootCache rrc
            (kF ((none, roC, bs0.tr.mst.hyb.base.rootRoCache, irc, mkc), nb, b2s, b2h)).2))) := by
  cases q with
  | recvOPK k j o msg =>
    let rRec : AuthRespRecord := { bKey := (k.val, j.val), ikAPk := msg.hdr.ikAPk, ekAPk := msg.hdr.ekAPk }
    let respRecs' := if msg.hdr.ikAPk.length == 32 && msg.hdr.ekAPk.length == 32 then rRec :: bs.tr.respRecs else bs.tr.respRecs
    let bsBump : AuthM5B2TraceState S :=
      { bs with tr := { bs.tr with respRecs := respRecs' }, recvCount := bs.recvCount + 1 }
    by_cases h1 : (!(msg.hdr.spkId == UInt32.ofNat j.val && msg.hdr.pqspkId == UInt32.ofNat j.val &&
        msg.hdr.opkId? == some (UInt32.ofNat o.val) && msg.hdr.ikAPk.length == 32 &&
        msg.hdr.ekAPk.length == 32 && msg.ephAPk.length == 32)) = true
    · exact Or.inl ⟨bsBump, rfl, rfl,
          fun c _ _ _ => by simp only [authM5B2StepCore, withB2RootCache, h1, ↓reduceIte]; rfl⟩
    by_cases h2 : bs.tr.mst.hyb.base.usedRecvOPK.contains (k.val, j.val, o.val) = true
    · exact Or.inl ⟨bsBump, rfl, rfl,
          fun c _ _ _ => by simp only [authM5B2StepCore, withB2RootCache, h1, h2, Bool.false_eq_true, ↓reduceIte]; rfl⟩
    by_cases h3 : (!koskSenderOk P bs.tr.mst.hyb.base.principals bs.tr.mst.hyb.base.advKeys msg.hdr.ikAPk) = true
    · exact Or.inl ⟨bsBump, rfl, rfl,
          fun c _ _ _ => by simp only [authM5B2StepCore, withB2RootCache, h1, h2, h3, Bool.false_eq_true, ↓reduceIte]; rfl⟩
    cases hP1 : bs.tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == k.val) with
    | none =>
      exact Or.inl ⟨bsBump, rfl, rfl,
          fun c _ _ _ => by simp only [authM5B2StepCore, withB2RootCache, h1, h2, h3, hP1, Bool.false_eq_true, ↓reduceIte]; rfl⟩
    | some pk =>
      cases hP2 : bs.tr.mst.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
      | none =>
        exact Or.inl ⟨bsBump, rfl, rfl,
            fun c _ _ _ => by simp only [authM5B2StepCore, withB2RootCache, h1, h2, h3, hP1, hP2, Bool.false_eq_true, ↓reduceIte]; rfl⟩
      | some pb =>
        cases hP3 : bs.tr.mst.hyb.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with
        | none =>
          exact Or.inl ⟨bsBump, rfl, rfl,
              fun c _ _ _ => by simp only [authM5B2StepCore, withB2RootCache, h1, h2, h3, hP1, hP2, hP3, Bool.false_eq_true, ↓reduceIte]; rfl⟩
        | some po =>
          by_cases h4 : po.2.consumed = true
          · exact Or.inl ⟨bsBump, rfl, rfl,
                fun c _ _ _ => by simp only [authM5B2StepCore, withB2RootCache, h1, h2, h3, hP1, hP2, hP3, h4, Bool.false_eq_true, ↓reduceIte]; rfl⟩
          by_cases h5 : (!(checkAndMarkKyberBaseKeySeen bs.tr.mst.hyb.base.seenKyberBaseKeys k.val
              msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk).1 ||
              !P.isCanonical msg.hdr.ekAPk || !P.isCanonical msg.ephAPk) = true
          · exact Or.inl ⟨bsBump, rfl, rfl,
                fun c _ _ _ => by simp only [authM5B2StepCore, withB2RootCache, h1, h2, h3, hP1, hP2, hP3, h4, h5, Bool.false_eq_true, ↓reduceIte]; rfl⟩
          cases hDec : P.kemDecaps pb.2.pqspkSk msg.hdr.kemCt with
          | none =>
            exact Or.inl ⟨bsBump, rfl, rfl,
                fun c _ _ _ => by simp only [authM5B2StepCore, withB2RootCache, h1, h2, h3, hP1, hP2, hP3, h4, h5, hDec, Bool.false_eq_true, ↓reduceIte]; rfl⟩
          | some ss =>
            let rKem : _root_.SignalPqxdh.Security.RecvKemRecord :=
              { k := k.val, j := j.val, pqspkPk := pb.2.pqspkPk, pqspkSk := pb.2.pqspkSk, kemCt := msg.hdr.kemCt, kemSs := ss }
            let hstDec := { bs.tr.mst.hyb with recvKemRecs := rKem :: bs.tr.mst.hyb.recvKemRecs }
            let bs0 : AuthM5B2TraceState S := { bs with tr := { bs.tr with mst := { bs.tr.mst with hyb := hstDec } } }
            let ut' := (checkAndMarkKyberBaseKeySeen bs.tr.mst.hyb.base.seenKyberBaseKeys k.val msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk).2
            let kF : AuthM5B2RecvSchedRes S → AuthResponse × AuthM5B2TraceState S := fun x =>
              let finR := finishAuthM5RecvOPK false P k j o pk.2 pb.2 po.2 ut' msg hstDec x.1
              (finR.1, { bs with
                tr := { bs.tr with mst := finR.2, respRecs := respRecs' },
                recvCount := bs.recvCount + 1, nonB2RootKeys := x.2.1,
                b2SrcRecs := x.2.2.1, b2RootHitAtRec := x.2.2.2 })
            refine Or.inr ⟨bs0, k.val, j.val, pk.2, pb.2, some po.2.opkPk,
              buildSecrets (P.x25519 pb.2.spkSk msg.hdr.ikAPk) (P.x25519 pk.2.secIKA0 msg.hdr.ekAPk)
                (P.x25519 pb.2.spkSk msg.hdr.ekAPk) (some (P.x25519 po.2.opkSk msg.hdr.ekAPk)) ss,
              msg, kF, rfl, rfl, ?_, fun _ => rfl, ?_, ?_, fun _ _ _ _ _ _ _ => rfl⟩
            · intro c lazyB2 targetSrc sampRk
              simp only [authM5B2StepCore, withB2RootCache, h1, h2, h3, hP1, hP2, hP3, h4, h5, hDec,
                Bool.false_eq_true, ↓reduceIte]
              refine bind_congr fun x => ?_
              rcases x with ⟨⟨res?, roC, rrc, irc, mkc⟩, nb, b2s, b2h⟩
              have hEq := finishAuthM5RecvOPK_withRoot false P k j o pk.2 pb.2 po.2 ut' msg hstDec
                res? rrc c rrc roC irc mkc
              have hEq2 := finishAuthM5RecvOPK_withRoot false P k j o pk.2 pb.2 po.2 ut' msg hstDec
                res? rrc bs.tr.mst.hyb.base.rootRoCache rrc roC irc mkc
              dsimp only [kF]; rw [hEq, ← hEq2]
            · intro res? roC rrc irc mkc nb b2s b2h
              have hEq := finishAuthM5RecvOPK_withRoot false P k j o pk.2 pb.2 po.2 ut' msg hstDec
                res? rrc bs.tr.mst.hyb.base.rootRoCache rrc roC irc mkc
              dsimp only [kF]; rw [hEq]
            · intro res? roC ca cb irc mkc nb b2s b2h
              have hEq := finishAuthM5RecvOPK_withRoot false P k j o pk.2 pb.2 po.2 ut' msg hstDec
                res? ca bs.tr.mst.hyb.base.rootRoCache cb roC irc mkc
              dsimp only [kF, withB2RootCache]; rw [hEq]; exact ⟨rfl, rfl⟩
  | recvNoOPK k j l msg =>
    let rRec : AuthRespRecord := { bKey := (k.val, j.val), ikAPk := msg.hdr.ikAPk, ekAPk := msg.hdr.ekAPk }
    let respRecs' := if msg.hdr.ikAPk.length == 32 && msg.hdr.ekAPk.length == 32 then rRec :: bs.tr.respRecs else bs.tr.respRecs
    let bsBump : AuthM5B2TraceState S :=
      { bs with tr := { bs.tr with respRecs := respRecs' }, recvCount := bs.recvCount + 1 }
    by_cases h1 : (!(msg.hdr.spkId == UInt32.ofNat j.val && msg.hdr.pqspkId == UInt32.ofNat j.val &&
        msg.hdr.opkId? == none && msg.hdr.ikAPk.length == 32 &&
        msg.hdr.ekAPk.length == 32 && msg.ephAPk.length == 32)) = true
    · exact Or.inl ⟨bsBump, rfl, rfl,
          fun c _ _ _ => by simp only [authM5B2StepCore, withB2RootCache, h1, ↓reduceIte]; rfl⟩
    by_cases h2 : bs.tr.mst.hyb.base.usedRecvNoOPK.contains (k.val, j.val, l.val) = true
    · exact Or.inl ⟨bsBump, rfl, rfl,
          fun c _ _ _ => by simp only [authM5B2StepCore, withB2RootCache, h1, h2, Bool.false_eq_true, ↓reduceIte]; rfl⟩
    by_cases h3 : (!koskSenderOk P bs.tr.mst.hyb.base.principals bs.tr.mst.hyb.base.advKeys msg.hdr.ikAPk) = true
    · exact Or.inl ⟨bsBump, rfl, rfl,
          fun c _ _ _ => by simp only [authM5B2StepCore, withB2RootCache, h1, h2, h3, Bool.false_eq_true, ↓reduceIte]; rfl⟩
    cases hP1 : bs.tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == k.val) with
    | none =>
      exact Or.inl ⟨bsBump, rfl, rfl,
          fun c _ _ _ => by simp only [authM5B2StepCore, withB2RootCache, h1, h2, h3, hP1, Bool.false_eq_true, ↓reduceIte]; rfl⟩
    | some pk =>
      cases hP2 : bs.tr.mst.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
      | none =>
        exact Or.inl ⟨bsBump, rfl, rfl,
            fun c _ _ _ => by simp only [authM5B2StepCore, withB2RootCache, h1, h2, h3, hP1, hP2, Bool.false_eq_true, ↓reduceIte]; rfl⟩
      | some pb =>
        by_cases h5 : (!(checkAndMarkKyberBaseKeySeen bs.tr.mst.hyb.base.seenKyberBaseKeys k.val
            msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk).1 ||
            !P.isCanonical msg.hdr.ekAPk || !P.isCanonical msg.ephAPk) = true
        · exact Or.inl ⟨bsBump, rfl, rfl,
              fun c _ _ _ => by simp only [authM5B2StepCore, withB2RootCache, h1, h2, h3, hP1, hP2, h5, Bool.false_eq_true, ↓reduceIte]; rfl⟩
        cases hDec : P.kemDecaps pb.2.pqspkSk msg.hdr.kemCt with
        | none =>
          exact Or.inl ⟨bsBump, rfl, rfl,
              fun c _ _ _ => by simp only [authM5B2StepCore, withB2RootCache, h1, h2, h3, hP1, hP2, h5, hDec, Bool.false_eq_true, ↓reduceIte]; rfl⟩
        | some ss =>
          let rKem : _root_.SignalPqxdh.Security.RecvKemRecord :=
            { k := k.val, j := j.val, pqspkPk := pb.2.pqspkPk, pqspkSk := pb.2.pqspkSk, kemCt := msg.hdr.kemCt, kemSs := ss }
          let hstDec := { bs.tr.mst.hyb with recvKemRecs := rKem :: bs.tr.mst.hyb.recvKemRecs }
          let bs0 : AuthM5B2TraceState S := { bs with tr := { bs.tr with mst := { bs.tr.mst with hyb := hstDec } } }
          let ut' := (checkAndMarkKyberBaseKeySeen bs.tr.mst.hyb.base.seenKyberBaseKeys k.val msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk).2
          let kF : AuthM5B2RecvSchedRes S → AuthResponse × AuthM5B2TraceState S := fun x =>
            let finR := finishAuthM5RecvNoOPK false P k j l pk.2 pb.2 ut' msg hstDec x.1
            (finR.1, { bs with
              tr := { bs.tr with mst := finR.2, respRecs := respRecs' },
              recvCount := bs.recvCount + 1, nonB2RootKeys := x.2.1,
              b2SrcRecs := x.2.2.1, b2RootHitAtRec := x.2.2.2 })
          refine Or.inr ⟨bs0, k.val, j.val, pk.2, pb.2, none,
            buildSecrets (P.x25519 pb.2.spkSk msg.hdr.ikAPk) (P.x25519 pk.2.secIKA0 msg.hdr.ekAPk)
              (P.x25519 pb.2.spkSk msg.hdr.ekAPk) none ss,
            msg, kF, rfl, rfl, ?_, fun _ => rfl, ?_, ?_, fun _ _ _ _ _ _ _ => rfl⟩
          · intro c lazyB2 targetSrc sampRk
            simp only [authM5B2StepCore, withB2RootCache, h1, h2, h3, hP1, hP2, h5, hDec,
              Bool.false_eq_true, ↓reduceIte]
            refine bind_congr fun x => ?_
            rcases x with ⟨⟨res?, roC, rrc, irc, mkc⟩, nb, b2s, b2h⟩
            have hEq := finishAuthM5RecvNoOPK_withRoot false P k j l pk.2 pb.2 ut' msg hstDec
              res? rrc c rrc roC irc mkc
            have hEq2 := finishAuthM5RecvNoOPK_withRoot false P k j l pk.2 pb.2 ut' msg hstDec
              res? rrc bs.tr.mst.hyb.base.rootRoCache rrc roC irc mkc
            dsimp only [kF]; rw [hEq, ← hEq2]
          · intro res? roC rrc irc mkc nb b2s b2h
            have hEq := finishAuthM5RecvNoOPK_withRoot false P k j l pk.2 pb.2 ut' msg hstDec
              res? rrc bs.tr.mst.hyb.base.rootRoCache rrc roC irc mkc
            dsimp only [kF]; rw [hEq]
          · intro res? roC ca cb irc mkc nb b2s b2h
            have hEq := finishAuthM5RecvNoOPK_withRoot false P k j l pk.2 pb.2 ut' msg hstDec
              res? ca bs.tr.mst.hyb.base.rootRoCache cb roC irc mkc
            dsimp only [kF, withB2RootCache]; rw [hEq]; exact ⟨rfl, rfl⟩
  | _ => exact hq.elim

/-! ## Projection from `runAuthM5B2Trace` to `runAuthM5G4Trace` -/

theorem map_tr_authM5B2SendStep (S : Setup) (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (bs : AuthM5B2TraceState S) :
    Prod.map id AuthM5B2TraceState.tr <$> authM5B2SendStep S P sid u bundle m0 m1 bs =
      authM5G4TraceSendStep S P sid u bundle m0 m1 bs.tr := by
  have hIf : ∀ {α β : Type} (f : α → β) (c : Bool) (x1 y1 : α) (x2 y2 : β),
      (c = true → f x1 = x2) → (c = false → f y1 = y2) →
      f (if c then x1 else y1) = if c then x2 else y2 := by
    intro _ _ f c _ _ _ _ hT hF; cases c <;> [exact hF rfl; exact hT rfl]
  unfold authM5B2SendStep authM5G4TraceSendStep; dsimp only
  refine hIf _ _ _ _ _ _ (fun _ => rfl) fun _ => hIf _ _ _ _ _ _ (fun _ => rfl) fun _ => ?_
  cases bs.tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
  | none => rfl
  | some pu =>
    dsimp only
    cases findHonestPrincipal P bs.tr.mst.hyb.base.principals bundle.ikB <;> (
      dsimp only
      refine hIf _ _ _ _ _ _ (fun _ => rfl) fun _ => hIf _ _ _ _ _ _ (fun _ => rfl) fun _ => ?_
      simp only [map_bind]
      refine bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => bind_congr fun _ =>
        hIf _ _ _ _ _ _ (fun _ => rfl) fun _ => ?_
      cases P.kemEncaps bundle.pqspkB _ with
      | none => rfl
      | some sc =>
        dsimp only
        refine hIf _ _ _ _ _ _ (fun hId => ?_) (fun hId => ?_)
        · simp only [hId, ↓reduceIte, map_bind, pure_bind]
          refine bind_congr fun dk => bind_congr fun _ => bind_congr fun _ =>
            bind_congr fun _ => bind_congr fun _ => ?_
          cases P.spqrInitSend dk.pqrKey _ with
          | none => rfl
          | some sp => dsimp only; simp only [map_bind]; exact bind_congr fun _ => rfl
        · simp only [hId, Bool.false_eq_true, ↓reduceIte, map_bind, pure_bind]
          refine bind_congr fun dkp => bind_congr fun _ => ?_
          cases P.spqrInitSend dkp.1.pqrKey _ <;> rfl)

private theorem map_fst_evalAuthM5B2RecvSchedule_real {S : Setup} (P : Primitives)
    (bs : AuthM5B2TraceState S) (kVal jVal : ℕ) (kEntry : PrincipalEntry)
    (bEntry : SpkBundleEntry) (opkPk? : Option Bytes) (secrets : Bytes) (msg : PreKeyMsg) :
    Prod.fst <$> evalAuthM5B2RecvSchedule false none sampleBytes32 P bs kVal jVal kEntry bEntry
        opkPk? secrets msg =
      evalAuthM5RecvSchedule .g4_fn P bs.tr.mst kEntry bEntry opkPk? secrets msg := by
  unfold evalAuthM5B2RecvSchedule evalAuthM5RecvSchedule
  dsimp only [AuthM5Stage.idealRkSend, AuthM5Stage.idealCkSend, AuthM5Stage.idealMkSend,
    AuthM5Stage.forcedNone]
  cases bs.tr.mst.hyb.idealSessions.find?
      (matchIdealAuthHandshake P kEntry.ikAPk bEntry.spkPk opkPk? bEntry.pqspkPk msg.hdr) with
  | some s =>
    dsimp only
    cases (P.pow8 msg.ephAPk == P.pow8 s.ephAPk)
    · simp only [Bool.false_eq_true, ↓reduceIte, map_bind, map_pure]; exact bind_congr fun _ => by simp
    · simp only [↓reduceIte, pure_bind]
      cases P.spqrInitRecv s.drKey.pqrKey msg.pqRatchetMsg with
      | none => simp
      | some sp => dsimp only; split <;> simp
  | none =>
    dsimp only
    have hNonB2 :
        Prod.fst <$> (evalHkdfOrRo true P bs.tr.mst.hyb.base.roCache secrets >>= fun x =>
          evalRootKdfOrRo true P bs.tr.mst.hyb.base.rootRoCache x.1.rootKey
              (P.x25519 bEntry.spkSk msg.ephAPk) >>= fun y =>
            match P.spqrInitRecv x.1.pqrKey msg.pqRatchetMsg with
            | none => pure ((none, x.2, y.2, bs.tr.mst.idealRootCache, bs.tr.mst.mkSaltCache),
                x.1.rootKey :: bs.nonB2RootKeys, bs.b2SrcRecs, bs.b2RootHitAtRec)
            | some (_, spqrSalt?) =>
              match P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed y.1.2) spqrSalt?)
                  (firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg) msg.aeadCt with
              | none => pure ((none, x.2, y.2, bs.tr.mst.idealRootCache, bs.tr.mst.mkSaltCache),
                  x.1.rootKey :: bs.nonB2RootKeys, bs.b2SrcRecs, bs.b2RootHitAtRec)
              | some pt => pure ((some (x.1, y.1.1, P.chainKdfNext y.1.2, pt), x.2, y.2,
                  bs.tr.mst.idealRootCache, bs.tr.mst.mkSaltCache),
                  x.1.rootKey :: bs.nonB2RootKeys, bs.b2SrcRecs, bs.b2RootHitAtRec)) =
        (evalHkdfOrRo true P bs.tr.mst.hyb.base.roCache secrets >>= fun x =>
          evalRootKdfOrRo true P bs.tr.mst.hyb.base.rootRoCache x.1.rootKey
              (P.x25519 bEntry.spkSk msg.ephAPk) >>= fun y =>
            match P.spqrInitRecv x.1.pqrKey msg.pqRatchetMsg with
            | none => pure (none, x.2, y.2, bs.tr.mst.idealRootCache, bs.tr.mst.mkSaltCache)
            | some (_, spqrSalt?) =>
              match P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed y.1.2) spqrSalt?)
                  (firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg) msg.aeadCt with
              | none => pure (none, x.2, y.2, bs.tr.mst.idealRootCache, bs.tr.mst.mkSaltCache)
              | some pt => pure (some (x.1, y.1.1, P.chainKdfNext y.1.2, pt), x.2, y.2,
                  bs.tr.mst.idealRootCache, bs.tr.mst.mkSaltCache)) := by
      simp only [map_bind]
      refine bind_congr fun dkp => bind_congr fun rkp => ?_
      cases P.spqrInitRecv dkp.1.pqrKey msg.pqRatchetMsg with
      | none => simp
      | some sp =>
        dsimp only
        cases P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed rkp.1.2) sp.2)
            (firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg) msg.aeadCt <;> simp
    cases findHonestPrincipal P bs.tr.mst.hyb.base.principals msg.hdr.ikAPk with
    | none => simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact hNonB2
    | some spH =>
      rcases spH with ⟨sIdx, sEntry⟩; dsimp only
      by_cases hC : sEntry.corrupted = true
      · simp only [hC, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact hNonB2
      · have hCF : sEntry.corrupted = false := Bool.eq_false_iff.mpr hC
        simp only [hCF, Bool.not_false, Bool.true_and, ↓reduceIte,
          Bool.false_eq_true, pure_bind, evalHkdfOrRo, Bool.not_true]
        cases bs.tr.mst.hyb.base.roCache.find? (fun (inp, _) => inp == secrets) with
        | some p => simp only [pure_bind, map_bind]; exact bind_congr fun _ => by simp
        | none =>
          simp only [Option.none_beq_some, Bool.false_eq_true, ↓reduceIte, bind_assoc,
            pure_bind, map_bind]
          exact bind_congr fun _ => bind_congr fun _ => by simp

theorem map_tr_authM5B2StepCore_real (S : Setup) (P : Primitives) (q : AuthQuery S)
    (bs : AuthM5B2TraceState S) :
    Prod.map id AuthM5B2TraceState.tr <$> authM5B2StepCore false none sampleBytes32 S P q bs =
      authM5G4TraceStep S P q bs.tr := by
  cases q with
  | sendOPK u i bundle m0 m1 =>
    unfold authM5B2StepCore authM5G4TraceStep; dsimp only
    split; · simp [Prod.map]
    exact map_tr_authM5B2SendStep S P (.sendOPK u i) u bundle m0 m1 bs
  | sendNoOPK u i bundle m0 m1 =>
    unfold authM5B2StepCore authM5G4TraceStep; dsimp only
    split; · simp [Prod.map]
    exact map_tr_authM5B2SendStep S P (.sendNoOPK u i) u bundle m0 m1 bs
  | recvOPK k j o msg =>
    unfold authM5B2StepCore authM5G4TraceStep authM5Step
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    split; · simp [Prod.map]
    split; · simp [Prod.map]
    split; · simp [Prod.map]
    cases bs.tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == k.val) with
    | none => simp [Prod.map]
    | some pk =>
      cases bs.tr.mst.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
      | none => simp [Prod.map]
      | some pb =>
        cases bs.tr.mst.hyb.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with
        | none => simp [Prod.map]
        | some po =>
          dsimp only
          split; · simp [Prod.map]
          split; · simp [Prod.map]
          cases P.kemDecaps pb.2.pqspkSk msg.hdr.kemCt with
          | none => simp [Prod.map]
          | some ss =>
            dsimp only
            let rKem : _root_.SignalPqxdh.Security.RecvKemRecord :=
              { k := k.val, j := j.val, pqspkPk := pb.2.pqspkPk, pqspkSk := pb.2.pqspkSk,
                kemCt := msg.hdr.kemCt, kemSs := ss }
            simp only [map_bind]
            rw [← map_fst_evalAuthM5B2RecvSchedule_real P
              { bs with tr := { bs.tr with mst := { bs.tr.mst with hyb := { bs.tr.mst.hyb with
                recvKemRecs := rKem :: bs.tr.mst.hyb.recvKemRecs } } } }
              k.val j.val pk.2 pb.2 (some po.2.opkPk) _ msg, bind_map_left]
            simp only [bind_assoc, pure_bind, map_pure]; exact bind_congr fun _ => rfl
  | recvNoOPK k j l msg =>
    unfold authM5B2StepCore authM5G4TraceStep authM5Step
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    split; · simp [Prod.map]
    split; · simp [Prod.map]
    split; · simp [Prod.map]
    cases bs.tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == k.val) with
    | none => simp [Prod.map]
    | some pk =>
      cases bs.tr.mst.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
      | none => simp [Prod.map]
      | some pb =>
        dsimp only; split; · simp [Prod.map]
        cases P.kemDecaps pb.2.pqspkSk msg.hdr.kemCt with
        | none => simp [Prod.map]
        | some ss =>
          dsimp only
          let rKem : _root_.SignalPqxdh.Security.RecvKemRecord :=
            { k := k.val, j := j.val, pqspkPk := pb.2.pqspkPk, pqspkSk := pb.2.pqspkSk,
              kemCt := msg.hdr.kemCt, kemSs := ss }
          simp only [map_bind]
          rw [← map_fst_evalAuthM5B2RecvSchedule_real P
            { bs with tr := { bs.tr with mst := { bs.tr.mst with hyb := { bs.tr.mst.hyb with
              recvKemRecs := rKem :: bs.tr.mst.hyb.recvKemRecs } } } }
            k.val j.val pk.2 pb.2 none _ msg, bind_map_left]
          simp only [bind_assoc, pure_bind, map_pure]; exact bind_congr fun _ => rfl
  | corruptIK _ | roQuery _ | roRootQuery _ _ | initPrin _ | genSPK _ _ | genOPK _ _ _
    | registerKey _ | revealDhSecrets =>
    unfold authM5B2StepCore authM5G4TraceStep; simp only [map_bind]
    exact bind_congr fun _ => by simp [Prod.map]

private theorem simulateQ_map_tr_b2_real (S : Setup) (P : Primitives) :
    ∀ {α : Type} (oa : OracleComp (unifSpec + authSpec S) α) (bs : AuthM5B2TraceState S),
      Prod.map id AuthM5B2TraceState.tr <$>
        (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
            (StateT (AuthM5B2TraceState S) ProbComp) +
          pqxdhAuthM5B2ImplCore false none sampleBytes32 S P) oa).run bs =
      (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
            (StateT (AuthM5G4TraceState S) ProbComp) +
          pqxdhAuthM5G4TraceImpl S P) oa).run bs.tr := by
  intro α oa
  induction oa using OracleComp.inductionOn with
  | pure a => intro bs; simp [Prod.map]
  | query_bind t mx ih =>
    intro bs; rcases t with uq | gq
    · simp only [simulateQ_run_query_inl, map_bind]; exact bind_congr fun u => ih u bs
    · simp only [simulateQ_run_query_inr, map_bind]
      change ((authM5B2StepCore false none sampleBytes32 S P gq bs) >>= fun p =>
          Prod.map id AuthM5B2TraceState.tr <$> _) =
        (authM5G4TraceStep S P gq bs.tr >>= _)
      rw [← map_tr_authM5B2StepCore_real S P gq bs, bind_map_left]
      exact bind_congr fun p => ih p.1 p.2

theorem map_tr_runAuthM5B2Trace (S : Setup) (P : Primitives) (A : AuthAdversary S) :
    (fun x => (x.1, x.2.1, x.2.2.tr)) <$> runAuthM5B2Trace S P A =
      runAuthM5G4Trace S P A := by
  unfold runAuthM5B2Trace runAuthM5B2TraceCore runAuthM5G4Trace; dsimp only
  rw [map_bind]; refine bind_congr fun secb => ?_
  rw [map_bind]
  have hSim := simulateQ_map_tr_b2_real S P A.run (AuthM5B2TraceState.empty S secb)
  change _ = ((simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (AuthM5G4TraceState S) ProbComp) +
    pqxdhAuthM5G4TraceImpl S P) A.run).run (AuthM5B2TraceState.empty S secb).tr >>=
    fun p => pure (secb, p.1, p.2))
  rw [← hSim, bind_map_left]; exact bind_congr fun _ => by simp [Prod.map]

/-! ## Section 2: Unified `rootRoCache` relational invariance (equivalence + deferral) -/

private theorem rootCacheEq_cons_same {k : Bytes × Bytes} {v : Bytes × Bytes}
    {c1 c2 : List ((Bytes × Bytes) × (Bytes × Bytes))}
    (hEq : RootCacheEq c1 c2) : RootCacheEq ((k, v) :: c1) ((k, v) :: c2) := by
  intro x; simp only [List.find?_cons]; cases (k == x) <;> [exact hEq x; rfl]

private theorem rootCacheEq_cons_swap {k1 k2 : Bytes × Bytes} {v1 v2 : Bytes × Bytes}
    {c1 c2 : List ((Bytes × Bytes) × (Bytes × Bytes))}
    (hNe : k1 ≠ k2) (hEq : RootCacheEq c1 ((k2, v2) :: c2)) :
    RootCacheEq ((k1, v1) :: c1) ((k2, v2) :: (k1, v1) :: c2) := by
  intro x; simp only [List.find?_cons]
  cases h1 : (k1 == x)
  · cases h2 : (k2 == x) <;> (have hx := hEq x; simp only [List.find?_cons, h2] at hx; exact hx)
  · have h2 : (k2 == x) = false := beq_eq_false_iff_ne.mpr (fun h => hNe ((beq_iff_eq.mp h1).trans h.symm))
    simp only [h2]

private theorem evalRootKdfOrRo_true_rootCacheEq (P : Primitives) (rk dh : Bytes)
    {c1 c2 : List ((Bytes × Bytes) × (Bytes × Bytes))} (hEq : RootCacheEq c1 c2)
    {β : Type} [MeasurableSpace β]
    (k1 k2 : (Bytes × Bytes) × List ((Bytes × Bytes) × (Bytes × Bytes)) → ProbComp β)
    (hCont : ∀ out c1' c2', RootCacheEq c1' c2' → 𝒟[k1 (out, c1')] = 𝒟[k2 (out, c2')]) :
    𝒟[evalRootKdfOrRo true P c1 rk dh >>= k1] =
      𝒟[evalRootKdfOrRo true P c2 rk dh >>= k2] := by
  unfold evalRootKdfOrRo; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rw [hEq (rk, dh)]
  cases c2.find? (fun p => p.1 == (rk, dh)) with
  | some p => simp only [pure_bind]; exact hCont p.2 c1 c2 hEq
  | none =>
    simp only [bind_assoc, pure_bind]
    refine OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun r _ =>
      OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun c _ =>
        hCont (r, c) _ _ (rootCacheEq_cons_same hEq)

private theorem evalDist_defer_evalRootKdfOrRo (P : Primitives) (rk dh : Bytes)
    (kStar : Bytes × Bytes) (c2 : List ((Bytes × Bytes) × (Bytes × Bytes)))
    (hNone : c2.find? (fun p => p.1 == kStar) = none)
    {β : Type} [MeasurableSpace β]
    (k : (Bytes × Bytes) × List ((Bytes × Bytes) × (Bytes × Bytes)) → ProbComp β)
    (hEqK : ∀ out ca cb, RootCacheEq ca cb → 𝒟[k (out, ca)] = 𝒟[k (out, cb)])
    (hDeferK : ∀ out c2', c2'.find? (fun p => p.1 == kStar) = none →
      𝒟[sampleRootPairM5 >>= fun vStar => k (out, (kStar, vStar) :: c2')] = 𝒟[k (out, c2')]) :
    𝒟[sampleRootPairM5 >>= fun vStar =>
        evalRootKdfOrRo true P ((kStar, vStar) :: c2) rk dh >>= k] =
      𝒟[evalRootKdfOrRo true P c2 rk dh >>= k] := by
  unfold evalRootKdfOrRo
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.find?_cons]
  by_cases hHit : kStar = (rk, dh)
  · subst hHit; simp only [beq_self_eq_true, hNone, pure_bind, bind_assoc, sampleRootPairM5]
  · simp only [beq_eq_false_iff_ne.mpr hHit]
    cases hF : c2.find? (fun p => p.1 == (rk, dh)) with
    | some p => simp only [pure_bind]; exact hDeferK p.2 c2 hNone
    | none =>
      simp only [bind_assoc, pure_bind]
      have hLhs :
          (sampleRootPairM5 >>= fun vStar => sampleBytes32 >>= fun r => sampleBytes32 >>= fun c =>
            k ((r, c), ((rk, dh), (r, c)) :: (kStar, vStar) :: c2)) =
          (sampleRootPairM5 >>= fun vStar => sampleRootPairM5 >>= fun vNew =>
            k (vNew, ((rk, dh), vNew) :: (kStar, vStar) :: c2)) := by
        unfold sampleRootPairM5; simp only [bind_assoc, pure_bind]
      have hRhs :
          (sampleBytes32 >>= fun r => sampleBytes32 >>= fun c => k ((r, c), ((rk, dh), (r, c)) :: c2)) =
          (sampleRootPairM5 >>= fun vNew => k (vNew, ((rk, dh), vNew) :: c2)) := by
        unfold sampleRootPairM5; simp only [bind_assoc, pure_bind]
      rw [hLhs, hRhs, OracleComp.evalDist_bind_bind_swap sampleRootPairM5 sampleRootPairM5]
      refine OracleComp.evalDist_bind_congr_of_support sampleRootPairM5 _ _ fun vNew _ => ?_
      have hNone' : (((rk, dh), vNew) :: c2).find? (fun p => p.1 == kStar) = none := by
        rw [List.find?_cons]; simp [beq_eq_false_iff_ne.mpr (Ne.symm hHit), hNone]
      refine (OracleComp.evalDist_bind_congr_of_support sampleRootPairM5 _ _ fun vStar _ =>
        hEqK vNew _ _ (rootCacheEq_cons_swap (Ne.symm hHit) (fun _ => rfl))).trans
        (hDeferK vNew _ hNone')

private abbrev RootCacheEntries := List ((Bytes × Bytes) × (Bytes × Bytes))

private def DeferOrEqRel (kStar : Bytes × Bytes)
    (f : Bytes × Bytes → RootCacheEntries) (c2 : RootCacheEntries) : Prop :=
  ((∀ v, f v = (kStar, v) :: c2) ∧ c2.find? (fun p => p.1 == kStar) = none) ∨
  (∃ c1, (∀ v, f v = c1) ∧ RootCacheEq c1 c2)

private theorem deferOrEqRel_rootKdf (P : Primitives) (kStar : Bytes × Bytes)
    {β : Type} [MeasurableSpace β] (rk dh : Bytes)
    (f : Bytes × Bytes → RootCacheEntries) (c2 : RootCacheEntries) (hR : DeferOrEqRel kStar f c2)
    (kR : (Bytes × Bytes) × RootCacheEntries → ProbComp β)
    (hCont : ∀ out g c2', DeferOrEqRel kStar g c2' →
      𝒟[sampleRootPairM5 >>= fun v => kR (out, g v)] = 𝒟[kR (out, c2')]) :
    𝒟[sampleRootPairM5 >>= fun v => evalRootKdfOrRo true P (f v) rk dh >>= kR] =
      𝒟[evalRootKdfOrRo true P c2 rk dh >>= kR] := by
  have hEqK : ∀ out ca cb, RootCacheEq ca cb → 𝒟[kR (out, ca)] = 𝒟[kR (out, cb)] := by
    intro out ca cb hEq
    have h0 := hCont out (fun _ => ca) cb (Or.inr ⟨ca, fun _ => rfl, hEq⟩)
    rw [OracleComp.evalDist_bind_const] at h0; exact h0
  rcases hR with ⟨hf, hNone⟩ | ⟨c1, hf, hEq⟩
  · simp only [hf]
    exact evalDist_defer_evalRootKdfOrRo P rk dh kStar c2 hNone kR hEqK
      (fun out c2' hNone' => hCont out (fun v => (kStar, v) :: c2') c2' (Or.inl ⟨fun _ => rfl, hNone'⟩))
  · simp only [hf]; rw [OracleComp.evalDist_bind_const]
    exact evalRootKdfOrRo_true_rootCacheEq P rk dh hEq kR kR hEqK

private theorem finishAuthM5Send_withRoot {S : Setup} (P : Primitives)
    (sid : SessionId S) (uEntry : PrincipalEntry)
    (peerPrincipal? : Option (Nat × PrincipalEntry)) (isFreshPeer isIdealSend : Bool)
    (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (ekASk ekAPk ss kemCt ephASk ephAPk : Bytes)
    (spkHon opkHon pqspkHon : Bool)
    (drKey : DRKey) (rk1 ck1_0 mkSeed ck1_1 : Bytes)
    (spqrSalt? : Option Bytes) (pqRatchetMsg : Bytes)
    (deriveMessageKeys : MessageKeys) (ad aeadCt msgPlain : Bytes)
    (roCache' : List (Bytes × DRKey))
    (ca cInA cb cInB : RootCacheEntries) (mst : AuthM5State S) :
    let mA := { mst with hyb := { mst.hyb with base := { mst.hyb.base with rootRoCache := cInA } } }
    let mB := { mst with hyb := { mst.hyb with base := { mst.hyb.base with rootRoCache := cInB } } }
    let resB := finishAuthM5Send P sid uEntry peerPrincipal? isFreshPeer isIdealSend bundle m0 m1
      ekASk ekAPk ss kemCt ephASk ephAPk spkHon opkHon pqspkHon drKey rk1 ck1_0 mkSeed ck1_1
      spqrSalt? pqRatchetMsg deriveMessageKeys ad aeadCt msgPlain roCache' cb mB
    finishAuthM5Send P sid uEntry peerPrincipal? isFreshPeer isIdealSend bundle m0 m1
      ekASk ekAPk ss kemCt ephASk ephAPk spkHon opkHon pqspkHon drKey rk1 ck1_0 mkSeed ck1_1
      spqrSalt? pqRatchetMsg deriveMessageKeys ad aeadCt msgPlain roCache' ca mA =
    (resB.1, { resB.2 with hyb := { resB.2.hyb with base := { resB.2.hyb.base with rootRoCache := ca } } }) := by
  unfold finishAuthM5Send; cases peerPrincipal? <;> cases bundle.opkB? <;> rfl

private theorem finishAuthM5Send_ignore_inRoot {S : Setup} (P : Primitives)
    (sid : SessionId S) (uEntry : PrincipalEntry)
    (peerPrincipal? : Option (Nat × PrincipalEntry)) (isFreshPeer isIdealSend : Bool)
    (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (ekASk ekAPk ss kemCt ephASk ephAPk : Bytes)
    (spkHon opkHon pqspkHon : Bool)
    (drKey : DRKey) (rk1 ck1_0 mkSeed ck1_1 : Bytes)
    (spqrSalt? : Option Bytes) (pqRatchetMsg : Bytes)
    (deriveMessageKeys : MessageKeys) (ad aeadCt msgPlain : Bytes)
    (roCache' : List (Bytes × DRKey))
    (ca cInA cInB : RootCacheEntries) (mst : AuthM5State S) :
    finishAuthM5Send P sid uEntry peerPrincipal? isFreshPeer isIdealSend bundle m0 m1
      ekASk ekAPk ss kemCt ephASk ephAPk spkHon opkHon pqspkHon drKey rk1 ck1_0 mkSeed ck1_1
      spqrSalt? pqRatchetMsg deriveMessageKeys ad aeadCt msgPlain roCache' ca
      { mst with hyb := { mst.hyb with base := { mst.hyb.base with rootRoCache := cInA } } } =
    finishAuthM5Send P sid uEntry peerPrincipal? isFreshPeer isIdealSend bundle m0 m1
      ekASk ekAPk ss kemCt ephASk ephAPk spkHon opkHon pqspkHon drKey rk1 ck1_0 mkSeed ck1_1
      spqrSalt? pqRatchetMsg deriveMessageKeys ad aeadCt msgPlain roCache' ca
      { mst with hyb := { mst.hyb with base := { mst.hyb.base with rootRoCache := cInB } } } := by
  unfold finishAuthM5Send; cases peerPrincipal? <;> cases bundle.opkB? <;> rfl

private theorem finishAuthM5Send_rootRoCache {S : Setup} (P : Primitives)
    (sid : SessionId S) (uEntry : PrincipalEntry)
    (peerPrincipal? : Option (Nat × PrincipalEntry)) (isFreshPeer isIdealSend : Bool)
    (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (ekASk ekAPk ss kemCt ephASk ephAPk : Bytes)
    (spkHon opkHon pqspkHon : Bool)
    (drKey : DRKey) (rk1 ck1_0 mkSeed ck1_1 : Bytes)
    (spqrSalt? : Option Bytes) (pqRatchetMsg : Bytes)
    (deriveMessageKeys : MessageKeys) (ad aeadCt msgPlain : Bytes)
    (roCache' : List (Bytes × DRKey)) (rootRoCache' : RootCacheEntries) (mst : AuthM5State S) :
    (finishAuthM5Send P sid uEntry peerPrincipal? isFreshPeer isIdealSend bundle m0 m1
      ekASk ekAPk ss kemCt ephASk ephAPk spkHon opkHon pqspkHon drKey rk1 ck1_0 mkSeed ck1_1
      spqrSalt? pqRatchetMsg deriveMessageKeys ad aeadCt msgPlain roCache' rootRoCache'
      mst).2.hyb.base.rootRoCache = rootRoCache' := by
  unfold finishAuthM5Send; cases peerPrincipal? <;> cases bundle.opkB? <;> rfl

private theorem authM5B2SendStep_rootCacheRel {S : Setup} (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    {γ β : Type} [MeasurableSpace β] (mu : ProbComp γ)
    (R : (γ → RootCacheEntries) → RootCacheEntries → Prop)
    (hRoot : ∀ rk dh f c2, R f c2 →
      ∀ (kR : (Bytes × Bytes) × RootCacheEntries → ProbComp β),
      (∀ out g c2', R g c2' → 𝒟[mu >>= fun v => kR (out, g v)] = 𝒟[kR (out, c2')]) →
      𝒟[mu >>= fun v => evalRootKdfOrRo true P (f v) rk dh >>= kR] =
        𝒟[evalRootKdfOrRo true P c2 rk dh >>= kR])
    (f : γ → RootCacheEntries) (c2 : RootCacheEntries) (hR : R f c2)
    (bs : AuthM5B2TraceState S) (k : AuthResponse × AuthM5B2TraceState S → ProbComp β)
    (hK : ∀ r (bs1 : γ → AuthM5B2TraceState S) (bs2 : AuthM5B2TraceState S) g c2',
      R g c2' → (∀ v, bs1 v = withB2RootCache (g v) bs2) →
      bs2.tr.mst.hyb.base.rootRoCache = c2' →
      𝒟[mu >>= fun v => k (r, bs1 v)] = 𝒟[k (r, bs2)]) :
    𝒟[mu >>= fun v => authM5B2SendStep S P sid u bundle m0 m1 (withB2RootCache (f v) bs) >>= k] =
      𝒟[authM5B2SendStep S P sid u bundle m0 m1 (withB2RootCache c2 bs) >>= k] := by
  unfold authM5B2SendStep; dsimp only [withB2RootCache]
  by_cases h1 : (m0.length != m1.length) = true
  · simp only [h1, ↓reduceIte, pure_bind]; exact hK _ _ _ f c2 hR (fun _ => rfl) rfl
  simp only [h1, Bool.false_eq_true, ↓reduceIte]
  by_cases h2 : bs.tr.mst.hyb.base.usedSendSessions.contains sid = true
  · simp only [h2, ↓reduceIte, pure_bind]; exact hK _ _ _ f c2 hR (fun _ => rfl) rfl
  simp only [h2, Bool.false_eq_true, ↓reduceIte]
  cases bs.tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
  | none => simp only [pure_bind]; exact hK _ _ _ f c2 hR (fun _ => rfl) rfl
  | some pu =>
    dsimp only
    let isFresh : Bool := match findHonestPrincipal P bs.tr.mst.hyb.base.principals bundle.ikB with
      | some (_, pE) => !pE.corrupted | none => false
    by_cases h3 : (!isFresh && m0 != m1) = true
    · simp only [isFresh] at h3; simp only [h3, ↓reduceIte, pure_bind]
      exact hK _ _ _ f c2 hR (fun _ => rfl) rfl
    simp only [isFresh] at h3; simp only [h3, Bool.false_eq_true, ↓reduceIte]
    by_cases h4 : (!koskBundleOk P bs.tr.mst.hyb.base.principals bs.tr.mst.hyb.base.spkBundles
        bs.tr.mst.hyb.base.opkEntries bs.tr.mst.hyb.base.advKeys bundle) = true
    · simp only [h4, ↓reduceIte, pure_bind]; exact hK _ _ _ f c2 hR (fun _ => rfl) rfl
    simp only [h4, Bool.false_eq_true, ↓reduceIte, bind_assoc]
    rw [OracleComp.evalDist_bind_bind_swap mu sampleScalar32]
    refine OracleComp.evalDist_bind_congr_of_support sampleScalar32 _ _ fun _ _ => ?_
    rw [OracleComp.evalDist_bind_bind_swap mu sampleCoins32]
    refine OracleComp.evalDist_bind_congr_of_support sampleCoins32 _ _ fun _ _ => ?_
    rw [OracleComp.evalDist_bind_bind_swap mu sampleScalar32]
    refine OracleComp.evalDist_bind_congr_of_support sampleScalar32 _ _ fun _ _ => ?_
    rw [OracleComp.evalDist_bind_bind_swap mu sampleCoins32]
    refine OracleComp.evalDist_bind_congr_of_support sampleCoins32 _ _ fun _ _ => ?_
    by_cases h5 : (!(P.sigVerify (resolveSigPk P bs.tr.mst.hyb.base.principals bundle.ikB)
        (encodeEC bundle.spkB) bundle.spkSig &&
      P.sigVerify (resolveSigPk P bs.tr.mst.hyb.base.principals bundle.ikB)
        (encodeKEM bundle.pqspkB) bundle.pqspkSig)) = true
    · simp only [h5, ↓reduceIte, pure_bind]; exact hK _ _ _ f c2 hR (fun _ => rfl) rfl
    simp only [h5, Bool.false_eq_true, ↓reduceIte]
    cases P.kemEncaps bundle.pqspkB _ with
    | none => simp only [pure_bind]; exact hK _ _ _ f c2 hR (fun _ => rfl) rfl
    | some sc =>
      dsimp only
      by_cases hId : (isFresh || ((findHonestPrincipal P bs.tr.mst.hyb.base.principals bundle.ikB).isSome &&
        checkBundleSpkHonIdeal P bs.tr.mst.hyb.base.principals bs.tr.mst.hyb.base.spkBundles bundle &&
        (checkBundleProvenanceExact P bs.tr.mst.hyb.base.principals bs.tr.mst.hyb.base.spkBundles
          bs.tr.mst.hyb.base.opkEntries bundle).2.2)) = true
      · simp only [isFresh] at hId; simp only [hId, ↓reduceIte, bind_assoc, pure_bind]
        rw [OracleComp.evalDist_bind_bind_swap mu sampleDRKey96]
        refine OracleComp.evalDist_bind_congr_of_support sampleDRKey96 _ _ fun dk _ => ?_
        rw [OracleComp.evalDist_bind_bind_swap mu sampleBytes32]
        refine OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun _ _ => ?_
        rw [OracleComp.evalDist_bind_bind_swap mu sampleBytes32]
        refine OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun _ _ => ?_
        rw [OracleComp.evalDist_bind_bind_swap mu sampleBytes32]
        refine OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun _ _ => ?_
        rw [OracleComp.evalDist_bind_bind_swap mu sampleBytes32]
        refine OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun _ _ => ?_
        cases P.spqrInitSend dk.pqrKey _ with
        | none => simp only [pure_bind]; exact hK _ _ _ f c2 hR (fun _ => rfl) rfl
        | some sp =>
          dsimp only; simp only [bind_assoc]
          rw [OracleComp.evalDist_bind_bind_swap mu sampleMessageKeys80]
          refine OracleComp.evalDist_bind_congr_of_support sampleMessageKeys80 _ _ fun _ _ => ?_
          simp only [pure_bind]
          refine (OracleComp.evalDist_bind_congr_of_support mu _ _ fun v _ => ?_).trans
            (hK _ _ _ f c2 hR (fun _ => rfl) (by dsimp only; rw [finishAuthM5Send_rootRoCache]))
          rw [finishAuthM5Send_withRoot P sid pu.2 _ _ _ bundle m0 m1
            _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (f v) (f v) c2 c2 bs.tr.mst]; rfl
      · simp only [isFresh] at hId; simp only [hId, Bool.false_eq_true, ↓reduceIte, bind_assoc]
        rw [OracleComp.evalDist_bind_bind_swap mu (evalHkdfOrRo true P _ _)]
        refine OracleComp.evalDist_bind_congr_of_support (evalHkdfOrRo true P _ _) _ _ fun dkp _ => ?_
        refine (OracleComp.evalDist_bind_congr_of_support mu _ _ fun v _ => ?_).trans
          (hRoot dkp.1.rootKey _ f c2 hR _ ?_)
        · refine OracleComp.evalDist_bind_congr_of_support (evalRootKdfOrRo true P _ _ _) _ _ fun rkp _ => ?_
          simp only [pure_bind]
          cases P.spqrInitSend dkp.1.pqrKey _ with
          | none => rfl
          | some sp =>
            dsimp only; simp only [pure_bind]
            rw [finishAuthM5Send_ignore_inRoot P sid pu.2 _ _ _ bundle m0 m1
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rkp.2 (f v) c2 bs.tr.mst]
        · intro out g c2' hR'
          simp only [pure_bind]
          cases P.spqrInitSend dkp.1.pqrKey _ with
          | none => simp only [pure_bind]; exact hK _ _ _ g c2' hR' (fun _ => rfl) rfl
          | some sp =>
            dsimp only; simp only [pure_bind]
            refine (OracleComp.evalDist_bind_congr_of_support mu _ _ fun v _ => ?_).trans
              (hK _ _ _ g c2' hR' (fun _ => rfl) (by dsimp only; rw [finishAuthM5Send_rootRoCache]))
            rw [finishAuthM5Send_withRoot P sid pu.2 _ _ _ bundle m0 m1
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (g v) c2 c2' c2 bs.tr.mst]; rfl

private theorem evalAuthM5B2RecvSchedule_lazy_rootCacheRel {S : Setup} (P : Primitives)
    (targetSrc : Option ℕ) (sampRk : ProbComp Bytes)
    {γ β : Type} [MeasurableSpace β] (mu : ProbComp γ)
    (R : (γ → RootCacheEntries) → RootCacheEntries → Prop)
    (hRoot : ∀ rk dh f c2, R f c2 →
      ∀ (kR : (Bytes × Bytes) × RootCacheEntries → ProbComp β),
      (∀ out g c2', R g c2' → 𝒟[mu >>= fun v => kR (out, g v)] = 𝒟[kR (out, c2')]) →
      𝒟[mu >>= fun v => evalRootKdfOrRo true P (f v) rk dh >>= kR] =
        𝒟[evalRootKdfOrRo true P c2 rk dh >>= kR])
    (f : γ → RootCacheEntries) (c2 : RootCacheEntries) (hR : R f c2)
    (bs0 : AuthM5B2TraceState S) (kVal jVal : ℕ) (kEntry : PrincipalEntry)
    (bEntry : SpkBundleEntry) (opkPk? : Option Bytes) (secrets : Bytes) (msg : PreKeyMsg)
    (kR : AuthM5B2RecvSchedRes S → ProbComp β)
    (hKR : ∀ res? roC irc mkc nb b2s b2h g c2', R g c2' →
      𝒟[mu >>= fun v => kR ((res?, roC, g v, irc, mkc), nb, b2s, b2h)] =
        𝒟[kR ((res?, roC, c2', irc, mkc), nb, b2s, b2h)]) :
    𝒟[mu >>= fun v => evalAuthM5B2RecvSchedule true targetSrc sampRk P
        (withB2RootCache (f v) bs0) kVal jVal kEntry bEntry opkPk? secrets msg >>= kR] =
      𝒟[evalAuthM5B2RecvSchedule true targetSrc sampRk P
        (withB2RootCache c2 bs0) kVal jVal kEntry bEntry opkPk? secrets msg >>= kR] := by
  unfold evalAuthM5B2RecvSchedule; dsimp only [withB2RootCache]
  have hNonB2 :
      𝒟[mu >>= fun v =>
        (evalHkdfOrRo true P bs0.tr.mst.hyb.base.roCache secrets >>= fun x =>
          evalRootKdfOrRo true P (f v) x.1.rootKey (P.x25519 bEntry.spkSk msg.ephAPk) >>= fun y =>
            match P.spqrInitRecv x.1.pqrKey msg.pqRatchetMsg with
            | none => pure ((none, x.2, y.2, bs0.tr.mst.idealRootCache, bs0.tr.mst.mkSaltCache),
                x.1.rootKey :: bs0.nonB2RootKeys, bs0.b2SrcRecs, bs0.b2RootHitAtRec)
            | some (_, spqrSalt?) =>
              match P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed y.1.2) spqrSalt?)
                  (firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg) msg.aeadCt with
              | none => pure ((none, x.2, y.2, bs0.tr.mst.idealRootCache, bs0.tr.mst.mkSaltCache),
                  x.1.rootKey :: bs0.nonB2RootKeys, bs0.b2SrcRecs, bs0.b2RootHitAtRec)
              | some pt => pure ((some (x.1, y.1.1, P.chainKdfNext y.1.2, pt), x.2, y.2,
                  bs0.tr.mst.idealRootCache, bs0.tr.mst.mkSaltCache),
                  x.1.rootKey :: bs0.nonB2RootKeys, bs0.b2SrcRecs, bs0.b2RootHitAtRec)) >>= kR] =
      𝒟[(evalHkdfOrRo true P bs0.tr.mst.hyb.base.roCache secrets >>= fun x =>
          evalRootKdfOrRo true P c2 x.1.rootKey (P.x25519 bEntry.spkSk msg.ephAPk) >>= fun y =>
            match P.spqrInitRecv x.1.pqrKey msg.pqRatchetMsg with
            | none => pure ((none, x.2, y.2, bs0.tr.mst.idealRootCache, bs0.tr.mst.mkSaltCache),
                x.1.rootKey :: bs0.nonB2RootKeys, bs0.b2SrcRecs, bs0.b2RootHitAtRec)
            | some (_, spqrSalt?) =>
              match P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed y.1.2) spqrSalt?)
                  (firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg) msg.aeadCt with
              | none => pure ((none, x.2, y.2, bs0.tr.mst.idealRootCache, bs0.tr.mst.mkSaltCache),
                  x.1.rootKey :: bs0.nonB2RootKeys, bs0.b2SrcRecs, bs0.b2RootHitAtRec)
              | some pt => pure ((some (x.1, y.1.1, P.chainKdfNext y.1.2, pt), x.2, y.2,
                  bs0.tr.mst.idealRootCache, bs0.tr.mst.mkSaltCache),
                  x.1.rootKey :: bs0.nonB2RootKeys, bs0.b2SrcRecs, bs0.b2RootHitAtRec)) >>= kR] := by
    simp only [bind_assoc]
    rw [OracleComp.evalDist_bind_bind_swap mu (evalHkdfOrRo true P _ _)]
    refine OracleComp.evalDist_bind_congr_of_support (evalHkdfOrRo true P _ _) _ _ fun dkp _ => ?_
    refine hRoot dkp.1.rootKey _ f c2 hR _ fun out g c2' hR' => ?_
    cases P.spqrInitRecv dkp.1.pqrKey msg.pqRatchetMsg with
    | none => simp only [pure_bind]; exact hKR _ _ _ _ _ _ _ g c2' hR'
    | some sp =>
      dsimp only
      cases P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed out.2) sp.2)
          (firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg) msg.aeadCt <;>
        (simp only [pure_bind]; exact hKR _ _ _ _ _ _ _ g c2' hR')
  cases bs0.tr.mst.hyb.idealSessions.find?
      (matchIdealAuthHandshake P kEntry.ikAPk bEntry.spkPk opkPk? bEntry.pqspkPk msg.hdr) with
  | some s =>
    dsimp only
    by_cases hEph : (P.pow8 msg.ephAPk == P.pow8 s.ephAPk) = true
    · simp only [hEph, ↓reduceIte]
      cases P.spqrInitRecv s.drKey.pqrKey msg.pqRatchetMsg with
      | none => simp only [pure_bind]; exact hKR _ _ _ _ _ _ _ f c2 hR
      | some sp => dsimp only; split <;> (simp only [pure_bind]; exact hKR _ _ _ _ _ _ _ f c2 hR)
    · simp only [hEph, Bool.false_eq_true, ↓reduceIte, bind_assoc]
      rw [OracleComp.evalDist_bind_bind_swap mu (evalIdealRootCache _ _ _)]
      refine OracleComp.evalDist_bind_congr_of_support (evalIdealRootCache _ _ _) _ _ fun _ _ => ?_
      simp only [pure_bind]; exact hKR _ _ _ _ _ _ _ f c2 hR
  | none =>
    dsimp only
    cases findHonestPrincipal P bs0.tr.mst.hyb.base.principals msg.hdr.ikAPk with
    | none => exact hNonB2
    | some spH =>
      rcases spH with ⟨sIdx, sEntry⟩; dsimp only
      by_cases hNC : (!sEntry.corrupted) = true
      · simp only [hNC, ↓reduceIte, pure_bind]
        cases bs0.tr.mst.hyb.base.roCache.find? (fun (inp, _) => inp == secrets) with
        | some p =>
          simp only [pure_bind, Bool.false_eq_true, ↓reduceIte]
          exact hKR none bs0.tr.mst.hyb.base.roCache bs0.tr.mst.idealRootCache bs0.tr.mst.mkSaltCache
            bs0.nonB2RootKeys bs0.b2SrcRecs
            (if bs0.nonB2RootKeys.contains p.2.rootKey then bs0.recvCount :: bs0.b2RootHitAtRec else bs0.b2RootHitAtRec)
            f c2 hR
        | none =>
          by_cases hT : (targetSrc == some bs0.recvCount) = true
          · simp only [hT, ↓reduceIte, bind_assoc, pure_bind]
            rw [OracleComp.evalDist_bind_bind_swap mu sampRk]
            refine OracleComp.evalDist_bind_congr_of_support sampRk _ _ fun rk _ => ?_
            rw [OracleComp.evalDist_bind_bind_swap mu sampleBytes32]
            refine OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun ck _ => ?_
            rw [OracleComp.evalDist_bind_bind_swap mu sampleBytes32]
            refine OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun pk _ => ?_
            exact hKR none ((secrets, { rootKey := rk, chainKey := ck, pqrKey := pk }) :: bs0.tr.mst.hyb.base.roCache)
              bs0.tr.mst.idealRootCache bs0.tr.mst.mkSaltCache bs0.nonB2RootKeys
              ({ srcSlot := bs0.recvCount, uIdx := sIdx, bKey := (kVal, jVal), secrets := secrets, rkStar := rk } :: bs0.b2SrcRecs)
              (if bs0.nonB2RootKeys.contains rk then bs0.recvCount :: bs0.b2RootHitAtRec else bs0.b2RootHitAtRec)
              f c2 hR
          · simp only [hT, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
            rw [OracleComp.evalDist_bind_bind_swap mu sampleDRKey96]
            refine OracleComp.evalDist_bind_congr_of_support sampleDRKey96 _ _ fun dk _ => ?_
            exact hKR none ((secrets, dk) :: bs0.tr.mst.hyb.base.roCache)
              bs0.tr.mst.idealRootCache bs0.tr.mst.mkSaltCache bs0.nonB2RootKeys
              ({ srcSlot := bs0.recvCount, uIdx := sIdx, bKey := (kVal, jVal), secrets := secrets, rkStar := dk.rootKey } :: bs0.b2SrcRecs)
              (if bs0.nonB2RootKeys.contains dk.rootKey then bs0.recvCount :: bs0.b2RootHitAtRec else bs0.b2RootHitAtRec)
              f c2 hR
      · simp only [hNC, Bool.false_eq_true, ↓reduceIte]; exact hNonB2

private theorem authM5B2StepCore_lazy_rootCacheRel {S : Setup} (P : Primitives)
    (targetSrc : Option ℕ) (sampRk : ProbComp Bytes) (q : AuthQuery S)
    {γ β : Type} [MeasurableSpace β] (mu : ProbComp γ)
    (R : (γ → RootCacheEntries) → RootCacheEntries → Prop)
    (hRoot : ∀ rk dh f c2, R f c2 →
      ∀ (kR : (Bytes × Bytes) × RootCacheEntries → ProbComp β),
      (∀ out g c2', R g c2' → 𝒟[mu >>= fun v => kR (out, g v)] = 𝒟[kR (out, c2')]) →
      𝒟[mu >>= fun v => evalRootKdfOrRo true P (f v) rk dh >>= kR] =
        𝒟[evalRootKdfOrRo true P c2 rk dh >>= kR])
    (f : γ → RootCacheEntries) (c2 : RootCacheEntries) (hR : R f c2)
    (bs : AuthM5B2TraceState S) (k : AuthResponse × AuthM5B2TraceState S → ProbComp β)
    (hK : ∀ r (bs1 : γ → AuthM5B2TraceState S) (bs2 : AuthM5B2TraceState S) g c2',
      R g c2' → (∀ v, bs1 v = withB2RootCache (g v) bs2) →
      bs2.tr.mst.hyb.base.rootRoCache = c2' →
      𝒟[mu >>= fun v => k (r, bs1 v)] = 𝒟[k (r, bs2)]) :
    𝒟[mu >>= fun v => authM5B2StepCore true targetSrc sampRk S P q (withB2RootCache (f v) bs) >>= k] =
      𝒟[authM5B2StepCore true targetSrc sampRk S P q (withB2RootCache c2 bs) >>= k] := by
  by_cases hRecv : isAuthRecvQuery (S := S) (.inr q)
  · rcases authM5B2StepCore_recv_cases P q hRecv bs with
      ⟨bsBump, _, _, hEarly⟩ | ⟨bs0, kVal, jVal, kEntry, bEntry, opkPk?, secrets, msg, kF, _, _, hStep, _, hRC, hWith,
          _⟩
    · simp only [hEarly, pure_bind]; exact hK _ _ _ f c2 hR (fun _ => rfl) rfl
    · simp only [hStep, bind_assoc, pure_bind]
      refine evalAuthM5B2RecvSchedule_lazy_rootCacheRel P targetSrc sampRk mu R hRoot f c2 hR bs0
        kVal jVal kEntry bEntry opkPk? secrets msg _ fun res? roC irc mkc nb b2s b2h g c2' hR' => ?_
      have h12 : ∀ v, kF ((res?, roC, g v, irc, mkc), nb, b2s, b2h) =
          ((kF ((res?, roC, c2', irc, mkc), nb, b2s, b2h)).1,
           withB2RootCache (g v) (kF ((res?, roC, c2', irc, mkc), nb, b2s, b2h)).2) :=
        fun v => Prod.ext (hWith res? roC (g v) c2' irc mkc nb b2s b2h).1
          (hWith res? roC (g v) c2' irc mkc nb b2s b2h).2
      simp only [h12]
      exact hK _ _ _ g c2' hR' (fun _ => rfl) (hRC res? roC c2' irc mkc nb b2s b2h)
  · cases q with
    | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => exact (hRecv trivial).elim
    | sendOPK u i bundle m0 m1 =>
      unfold authM5B2StepCore; dsimp only [withB2RootCache]
      by_cases hOpt : bundle.opkB?.isNone = true
      · simp only [hOpt, ↓reduceIte, pure_bind]; exact hK _ _ _ f c2 hR (fun _ => rfl) rfl
      · simp only [hOpt, Bool.false_eq_true, ↓reduceIte]
        exact authM5B2SendStep_rootCacheRel P (.sendOPK u i) u bundle m0 m1 mu R hRoot f c2 hR bs k hK
    | sendNoOPK u i bundle m0 m1 =>
      unfold authM5B2StepCore; dsimp only [withB2RootCache]
      by_cases hOpt : bundle.opkB?.isSome = true
      · simp only [hOpt, ↓reduceIte, pure_bind]; exact hK _ _ _ f c2 hR (fun _ => rfl) rfl
      · simp only [hOpt, Bool.false_eq_true, ↓reduceIte]
        exact authM5B2SendStep_rootCacheRel P (.sendNoOPK u i) u bundle m0 m1 mu R hRoot f c2 hR bs k hK
    | roRootQuery rk dh =>
      unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_true, withB2RootCache,
        StateT.run_bind, StateT.run_get, StateT.run_monadLift, monadLift_self, StateT.run_set,
        StateT.run_pure, pure_bind, bind_assoc]
      exact hRoot rk dh f c2 hR _ fun out g c2' hR' =>
        hK (.rootKdfResp out.1 out.2) _ _ g c2' hR' (fun _ => rfl) rfl
    | corruptIK u =>
      unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, withB2RootCache,
        StateT.run_bind, StateT.run_get, pure_bind, bind_assoc]
      cases bs.tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) <;>
        (simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind];
         exact hK _ _ _ f c2 hR (fun _ => rfl) rfl)
    | initPrin u =>
      unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, withB2RootCache,
        StateT.run_bind, StateT.run_get, pure_bind, bind_assoc]
      by_cases h1 : (bs.tr.mst.hyb.base.principals.any (fun (idx, _) => idx == u.val)) = true
      · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind]; exact hK _ _ _ f c2 hR (fun _ => rfl) rfl
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
          monadLift_self, StateT.run_set, StateT.run_pure, pure_bind, bind_assoc]
        rw [OracleComp.evalDist_bind_bind_swap mu sampleScalar32]
        exact OracleComp.evalDist_bind_congr_of_support sampleScalar32 _ _ fun _ _ =>
          hK _ _ _ f c2 hR (fun _ => rfl) rfl
    | genSPK u j =>
      unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, withB2RootCache,
        StateT.run_bind, StateT.run_get, pure_bind, bind_assoc]
      by_cases h1 : (bs.tr.mst.hyb.base.spkBundles.any (fun (idx, _) => idx == (u.val, j.val))) = true
      · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind]; exact hK _ _ _ f c2 hR (fun _ => rfl) rfl
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        cases bs.tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
        | none => simp only [StateT.run_pure, pure_bind]; exact hK _ _ _ f c2 hR (fun _ => rfl) rfl
        | some _ =>
          simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
            StateT.run_pure, pure_bind, bind_assoc]
          rw [OracleComp.evalDist_bind_bind_swap mu sampleScalar32]
          refine OracleComp.evalDist_bind_congr_of_support sampleScalar32 _ _ fun _ _ => ?_
          rw [OracleComp.evalDist_bind_bind_swap mu sampleRandom64]
          refine OracleComp.evalDist_bind_congr_of_support sampleRandom64 _ _ fun _ _ => ?_
          rw [OracleComp.evalDist_bind_bind_swap mu (sampleKemKeyGen P)]
          refine OracleComp.evalDist_bind_congr_of_support (sampleKemKeyGen P) _ _ fun _ _ => ?_
          rw [OracleComp.evalDist_bind_bind_swap mu sampleRandom64]
          exact OracleComp.evalDist_bind_congr_of_support sampleRandom64 _ _ fun _ _ =>
            hK _ _ _ f c2 hR (fun _ => rfl) rfl
    | genOPK u j o =>
      unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, withB2RootCache,
        StateT.run_bind, StateT.run_get, pure_bind, bind_assoc]
      by_cases h1 : (bs.tr.mst.hyb.base.opkEntries.any (fun (idx, _) => idx == (u.val, j.val, o.val))) = true
      · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind]; exact hK _ _ _ f c2 hR (fun _ => rfl) rfl
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
          monadLift_self, StateT.run_set, StateT.run_pure, pure_bind, bind_assoc]
        rw [OracleComp.evalDist_bind_bind_swap mu sampleScalar32]
        exact OracleComp.evalDist_bind_congr_of_support sampleScalar32 _ _ fun _ _ =>
          hK _ _ _ f c2 hR (fun _ => rfl) rfl
    | registerKey sk =>
      unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, withB2RootCache,
        StateT.run_bind, StateT.run_get, pure_bind, bind_assoc]
      cases registerAdvKey P bs.tr.mst.hyb.base.advKeys sk <;>
        (simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind];
         exact hK _ _ _ f c2 hR (fun _ => rfl) rfl)
    | roQuery secrets =>
      unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_true, withB2RootCache,
        StateT.run_bind, StateT.run_get, StateT.run_monadLift, monadLift_self, StateT.run_set,
        StateT.run_pure, pure_bind, bind_assoc]
      rw [OracleComp.evalDist_bind_bind_swap mu (evalHkdfOrRo true P _ _)]
      exact OracleComp.evalDist_bind_congr_of_support (evalHkdfOrRo true P _ _) _ _ fun _ _ =>
        hK _ _ _ f c2 hR (fun _ => rfl) rfl
    | revealDhSecrets =>
      unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, withB2RootCache,
        StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind]
      exact hK _ _ _ f c2 hR (fun _ => rfl) rfl

/-! ## Unified Core/Stop simulation oracle & theorems -/

private def pqxdhAuthM5B2ImplParam (stopOnHit lazyB2 : Bool) (targetSrc : Option ℕ)
    (sampRk : ProbComp Bytes) (S : Setup) (P : Primitives) :
    QueryImpl (authSpec S) (StateT (AuthM5B2TraceState S) ProbComp) :=
  if stopOnHit then pqxdhAuthM5B2ImplStop lazyB2 targetSrc sampRk S P
  else pqxdhAuthM5B2ImplCore lazyB2 targetSrc sampRk S P

private theorem pqxdhAuthM5B2ImplParam_run {S : Setup} (stopOnHit lazyB2 : Bool)
    (targetSrc : Option ℕ) (sampRk : ProbComp Bytes) (P : Primitives)
    (gq : AuthQuery S) (bs : AuthM5B2TraceState S) :
    (pqxdhAuthM5B2ImplParam stopOnHit lazyB2 targetSrc sampRk S P gq).run bs =
      if stopOnHit && !bs.b2RootHitAtRec.isEmpty then pure (.noneResp, bs)
      else authM5B2StepCore lazyB2 targetSrc sampRk S P gq bs := by
  cases stopOnHit <;> simp [pqxdhAuthM5B2ImplParam, pqxdhAuthM5B2ImplCore,
    pqxdhAuthM5B2ImplStop, authM5B2StepStop]

private theorem evalDist_simulateQ_b2_param_rootCacheRel {S : Setup} (P : Primitives)
    (stopOnHit : Bool) (targetSrc : Option ℕ) (sampRk : ProbComp Bytes)
    {γ β : Type} [MeasurableSpace β] (mu : ProbComp γ)
    (R : (γ → RootCacheEntries) → RootCacheEntries → Prop)
    (hRoot : ∀ rk dh f c2, R f c2 →
      ∀ (kR : (Bytes × Bytes) × RootCacheEntries → ProbComp β),
      (∀ out g c2', R g c2' → 𝒟[mu >>= fun v => kR (out, g v)] = 𝒟[kR (out, c2')]) →
      𝒟[mu >>= fun v => evalRootKdfOrRo true P (f v) rk dh >>= kR] =
        𝒟[evalRootKdfOrRo true P c2 rk dh >>= kR]) :
    ∀ {α : Type} (oa : OracleComp (unifSpec + authSpec S) α)
      (bs : AuthM5B2TraceState S) (f : γ → RootCacheEntries) (c2 : RootCacheEntries)
      (_hR : R f c2) (fin : α × AuthM5B2TraceState S → ProbComp β)
      (_hFin : ∀ a bs0 ca cb, fin (a, withB2RootCache ca bs0) = fin (a, withB2RootCache cb bs0)),
      𝒟[mu >>= fun v =>
          (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
              (StateT (AuthM5B2TraceState S) ProbComp) +
            pqxdhAuthM5B2ImplParam stopOnHit true targetSrc sampRk S P) oa).run
            (withB2RootCache (f v) bs) >>= fin] =
      𝒟[(simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
            (StateT (AuthM5B2TraceState S) ProbComp) +
          pqxdhAuthM5B2ImplParam stopOnHit true targetSrc sampRk S P) oa).run
          (withB2RootCache c2 bs) >>= fin] := by
  intro α oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro bs f c2 _ fin hFin; simp only [simulateQ_pure, StateT.run_pure, pure_bind]
    refine (OracleComp.evalDist_bind_congr_of_support mu _ _ fun v _ => ?_).trans
      (OracleComp.evalDist_bind_const mu _)
    rw [hFin a bs (f v) c2]
  | query_bind t mx ih =>
    intro bs f c2 hR fin hFin; rcases t with uq | gq
    · simp only [simulateQ_run_query_inl, bind_assoc]
      rw [OracleComp.evalDist_bind_bind_swap mu]
      exact OracleComp.evalDist_bind_congr_of_support _ _ _ fun u _ => ih u bs f c2 hR fin hFin
    · simp only [simulateQ_run_query_inr, bind_assoc, pqxdhAuthM5B2ImplParam_run]
      by_cases hStop : (stopOnHit && !bs.b2RootHitAtRec.isEmpty) = true
      · have hS1 : ∀ v, (stopOnHit && !(withB2RootCache (f v) bs).b2RootHitAtRec.isEmpty) = true := fun _ => hStop
        have hS2 : (stopOnHit && !(withB2RootCache c2 bs).b2RootHitAtRec.isEmpty) = true := hStop
        simp only [hS1, hS2, ↓reduceIte, pure_bind]; exact ih .noneResp bs f c2 hR fin hFin
      · have hS1 : ∀ v, (stopOnHit && !(withB2RootCache (f v) bs).b2RootHitAtRec.isEmpty) = false :=
          fun _ => Bool.eq_false_iff.mpr hStop
        have hS2 : (stopOnHit && !(withB2RootCache c2 bs).b2RootHitAtRec.isEmpty) = false := Bool.eq_false_iff.mpr hStop
        simp only [hS1, hS2, Bool.false_eq_true, ↓reduceIte]
        refine authM5B2StepCore_lazy_rootCacheRel P targetSrc sampRk gq mu R hRoot f c2 hR bs _
          fun r bs1 bs2 g c2' hR' hAg hC2 => ?_
        have hL : (mu >>= fun v =>
            (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
                (StateT (AuthM5B2TraceState S) ProbComp) +
              pqxdhAuthM5B2ImplParam stopOnHit true targetSrc sampRk S P) (mx r)).run (bs1 v) >>= fin) =
            (mu >>= fun v =>
            (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
                (StateT (AuthM5B2TraceState S) ProbComp) +
              pqxdhAuthM5B2ImplParam stopOnHit true targetSrc sampRk S P) (mx r)).run
              (withB2RootCache (g v) bs2) >>= fin) := bind_congr fun v => by rw [hAg v]
        rw [hL]
        have hRhs : withB2RootCache c2' bs2 = bs2 := by rw [← hC2]; rfl
        rw [← hRhs]; exact ih r bs2 g c2' hR' fin hFin

private theorem evalDist_defer_rootRo_entry_b2_param {S : Setup} (P : Primitives)
    (stopOnHit : Bool) (targetSrc : Option ℕ) (sampRk : ProbComp Bytes) (kStar : Bytes × Bytes) :
    ∀ {α β : Type} [MeasurableSpace β] (oa : OracleComp (unifSpec + authSpec S) α)
      (bs : AuthM5B2TraceState S) (c2 : RootCacheEntries)
      (_hNone : c2.find? (fun p => p.1 == kStar) = none)
      (fin : α × AuthM5B2TraceState S → ProbComp β)
      (_hFin : ∀ a bs0 ca cb, fin (a, withB2RootCache ca bs0) = fin (a, withB2RootCache cb bs0)),
      𝒟[sampleRootPairM5 >>= fun vStar =>
          (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
              (StateT (AuthM5B2TraceState S) ProbComp) +
            pqxdhAuthM5B2ImplParam stopOnHit true targetSrc sampRk S P) oa).run
            (withB2RootCache ((kStar, vStar) :: c2) bs) >>= fin] =
      𝒟[(simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
            (StateT (AuthM5B2TraceState S) ProbComp) +
          pqxdhAuthM5B2ImplParam stopOnHit true targetSrc sampRk S P) oa).run
          (withB2RootCache c2 bs) >>= fin] :=
  fun oa bs c2 hNone fin hFin =>
    evalDist_simulateQ_b2_param_rootCacheRel P stopOnHit targetSrc sampRk sampleRootPairM5
      (DeferOrEqRel kStar) (deferOrEqRel_rootKdf P kStar) oa bs (fun v => (kStar, v) :: c2) c2
      (Or.inl ⟨fun _ => rfl, hNone⟩) fin hFin

/-- Deferring a single unobserved `rootRoCache` entry across an entire `simulateQ` run of the
    lazy-B2 oracle. -/
theorem evalDist_defer_rootRo_entry_b2 {S : Setup} (P : Primitives)
    (targetSrc : Option ℕ) (sampRk : ProbComp Bytes) (kStar : Bytes × Bytes) :
    ∀ {α β : Type} [MeasurableSpace β] (oa : OracleComp (unifSpec + authSpec S) α)
      (bs : AuthM5B2TraceState S) (c2 : List ((Bytes × Bytes) × (Bytes × Bytes)))
      (_hNone : c2.find? (fun p => p.1 == kStar) = none)
      (fin : α × AuthM5B2TraceState S → ProbComp β)
      (_hFin : ∀ a bs0 ca cb, fin (a, withB2RootCache ca bs0) = fin (a, withB2RootCache cb bs0)),
      𝒟[sampleRootPairM5 >>= fun vStar =>
          (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
              (StateT (AuthM5B2TraceState S) ProbComp) +
            pqxdhAuthM5B2ImplCore true targetSrc sampRk S P) oa).run
            (withB2RootCache ((kStar, vStar) :: c2) bs) >>= fin] =
      𝒟[(simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
            (StateT (AuthM5B2TraceState S) ProbComp) +
          pqxdhAuthM5B2ImplCore true targetSrc sampRk S P) oa).run
          (withB2RootCache c2 bs) >>= fin] :=
  evalDist_defer_rootRo_entry_b2_param P false targetSrc sampRk kStar

private theorem evalDist_simulateQ_b2_param_real_eq_lazy {S : Setup} (P : Primitives)
    (stopOnHit : Bool) :
    ∀ {α β : Type} [MeasurableSpace β] (oa : OracleComp (unifSpec + authSpec S) α)
      (bs : AuthM5B2TraceState S) (fin : α × AuthM5B2TraceState S → ProbComp β)
      (_hFin : ∀ a bs0 ca cb, fin (a, withB2RootCache ca bs0) = fin (a, withB2RootCache cb bs0)),
      𝒟[(simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
            (StateT (AuthM5B2TraceState S) ProbComp) +
          pqxdhAuthM5B2ImplParam stopOnHit false none sampleBytes32 S P) oa).run bs >>= fin] =
      𝒟[(simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
            (StateT (AuthM5B2TraceState S) ProbComp) +
          pqxdhAuthM5B2ImplParam stopOnHit true none sampleBytes32 S P) oa).run bs >>= fin] := by
  intro α β _ oa
  induction oa using OracleComp.inductionOn with
  | pure a => intro _ _ _; simp only [simulateQ_pure, StateT.run_pure, pure_bind]
  | query_bind t mx ih =>
    intro bs fin hFin; rcases t with uq | gq
    · simp only [simulateQ_run_query_inl, bind_assoc]
      exact OracleComp.evalDist_bind_congr_of_support _ _ _ fun u _ => ih u bs fin hFin
    · simp only [simulateQ_run_query_inr, bind_assoc, pqxdhAuthM5B2ImplParam_run]
      by_cases hStop : (stopOnHit && !bs.b2RootHitAtRec.isEmpty) = true
      · simp only [hStop, ↓reduceIte, pure_bind]; exact ih .noneResp bs fin hFin
      · simp only [hStop, Bool.false_eq_true, ↓reduceIte]
        by_cases hR : isAuthRecvQuery (S := S) (.inr gq)
        · rcases authM5B2StepCore_recv_cases P gq hR bs with
            ⟨bsBump, _, _, hEarly⟩ | ⟨bs0, kVal, jVal, kEntry, bEntry, opkPk?, secrets, msg, kF, _, hRC0, hStep, _, _,
                _, hB2F⟩
          · rw [← withB2RootCache_self bs, hEarly, hEarly]; simp only [pure_bind]; exact ih _ _ fin hFin
          · rw [← withB2RootCache_self bs, hStep, hStep]
            have hBs0Self : withB2RootCache bs.tr.mst.hyb.base.rootRoCache bs0 = bs0 := by
              rw [← hRC0]; rfl
            rw [hBs0Self]
            simp only [bind_assoc, pure_bind]
            unfold evalAuthM5B2RecvSchedule; dsimp only
            have hNonB2 :
                𝒟[(evalHkdfOrRo true P bs0.tr.mst.hyb.base.roCache secrets >>= fun x =>
                    evalRootKdfOrRo true P bs0.tr.mst.hyb.base.rootRoCache x.1.rootKey
                        (P.x25519 bEntry.spkSk msg.ephAPk) >>= fun y =>
                      match P.spqrInitRecv x.1.pqrKey msg.pqRatchetMsg with
                      | none => pure ((none, x.2, y.2, bs0.tr.mst.idealRootCache, bs0.tr.mst.mkSaltCache),
                          x.1.rootKey :: bs0.nonB2RootKeys, bs0.b2SrcRecs, bs0.b2RootHitAtRec)
                      | some (_, spqrSalt?) =>
                        match P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed y.1.2) spqrSalt?)
                            (firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg) msg.aeadCt with
                        | none => pure ((none, x.2, y.2, bs0.tr.mst.idealRootCache, bs0.tr.mst.mkSaltCache),
                            x.1.rootKey :: bs0.nonB2RootKeys, bs0.b2SrcRecs, bs0.b2RootHitAtRec)
                        | some pt => pure ((some (x.1, y.1.1, P.chainKdfNext y.1.2, pt), x.2, y.2,
                            bs0.tr.mst.idealRootCache, bs0.tr.mst.mkSaltCache),
                            x.1.rootKey :: bs0.nonB2RootKeys, bs0.b2SrcRecs, bs0.b2RootHitAtRec)) >>= fun r =>
                  (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
                      (StateT (AuthM5B2TraceState S) ProbComp) +
                    pqxdhAuthM5B2ImplParam stopOnHit false none sampleBytes32 S P) (mx
                        (kF r).1)).run (kF r).2 >>= fin] =
                𝒟[(evalHkdfOrRo true P bs0.tr.mst.hyb.base.roCache secrets >>= fun x =>
                    evalRootKdfOrRo true P bs0.tr.mst.hyb.base.rootRoCache x.1.rootKey
                        (P.x25519 bEntry.spkSk msg.ephAPk) >>= fun y =>
                      match P.spqrInitRecv x.1.pqrKey msg.pqRatchetMsg with
                      | none => pure ((none, x.2, y.2, bs0.tr.mst.idealRootCache, bs0.tr.mst.mkSaltCache),
                          x.1.rootKey :: bs0.nonB2RootKeys, bs0.b2SrcRecs, bs0.b2RootHitAtRec)
                      | some (_, spqrSalt?) =>
                        match P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed y.1.2) spqrSalt?)
                            (firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg) msg.aeadCt with
                        | none => pure ((none, x.2, y.2, bs0.tr.mst.idealRootCache, bs0.tr.mst.mkSaltCache),
                            x.1.rootKey :: bs0.nonB2RootKeys, bs0.b2SrcRecs, bs0.b2RootHitAtRec)
                        | some pt => pure ((some (x.1, y.1.1, P.chainKdfNext y.1.2, pt), x.2, y.2,
                            bs0.tr.mst.idealRootCache, bs0.tr.mst.mkSaltCache),
                            x.1.rootKey :: bs0.nonB2RootKeys, bs0.b2SrcRecs, bs0.b2RootHitAtRec)) >>= fun r =>
                  (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
                      (StateT (AuthM5B2TraceState S) ProbComp) +
                    pqxdhAuthM5B2ImplParam stopOnHit true none sampleBytes32 S P) (mx (kF r).1)).run (kF r).2 >>= fin] := by
              simp only [bind_assoc]
              refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun dkp _ =>
                OracleComp.evalDist_bind_congr_of_support _ _ _ fun rkp _ => ?_
              cases P.spqrInitRecv dkp.1.pqrKey msg.pqRatchetMsg with
              | none => simp only [pure_bind]; exact ih _ _ fin hFin
              | some sp =>
                dsimp only
                cases P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed rkp.1.2) sp.2)
                    (firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg) msg.aeadCt <;>
                  (simp only [pure_bind]; exact ih _ _ fin hFin)
            cases bs0.tr.mst.hyb.idealSessions.find?
                (matchIdealAuthHandshake P kEntry.ikAPk bEntry.spkPk opkPk? bEntry.pqspkPk msg.hdr) with
            | some s =>
              dsimp only; split
              · cases P.spqrInitRecv s.drKey.pqrKey msg.pqRatchetMsg with
                | none => simp only [pure_bind]; exact ih _ _ fin hFin
                | some sp => dsimp only; split <;> (simp only [pure_bind]; exact ih _ _ fin hFin)
              · simp only [bind_assoc]
                refine OracleComp.evalDist_bind_congr_of_support (evalIdealRootCache _ _ _) _ _ fun _ _ => ?_
                simp only [pure_bind]; exact ih _ _ fin hFin
            | none =>
              dsimp only
              cases findHonestPrincipal P bs0.tr.mst.hyb.base.principals msg.hdr.ikAPk with
              | none => exact hNonB2
              | some spH =>
                rcases spH with ⟨sIdx, sEntry⟩; dsimp only
                by_cases hNC : (!sEntry.corrupted) = true
                · simp only [hNC, ↓reduceIte, Bool.false_eq_true, pure_bind]
                  have hStepDk : ∀ (dk : DRKey) (roC : List (Bytes × DRKey)) (wasMiss : Bool),
                      let srcRec : AuthM5B2SrcRec :=
                        { srcSlot := bs0.recvCount, uIdx := sIdx, bKey := (kVal, jVal),
                          secrets := secrets, rkStar := dk.rootKey }
                      let b2Src' := if wasMiss then srcRec :: bs0.b2SrcRecs else bs0.b2SrcRecs
                      let b2Hit' :=
                        if bs0.nonB2RootKeys.contains dk.rootKey then bs0.recvCount :: bs0.b2RootHitAtRec
                        else bs0.b2RootHitAtRec
                      𝒟[(do
                          let __x ← evalRootKdfOrRo true P bs0.tr.mst.hyb.base.rootRoCache dk.rootKey
                            (P.x25519 bEntry.spkSk msg.ephAPk)
                          let r := ((none, roC, __x.2, bs0.tr.mst.idealRootCache, bs0.tr.mst.mkSaltCache),
                            bs0.nonB2RootKeys, b2Src', b2Hit')
                          (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
                              (StateT (AuthM5B2TraceState S) ProbComp) +
                            pqxdhAuthM5B2ImplParam stopOnHit false none sampleBytes32 S P)
                            (mx (kF r).1)).run (kF r).2 >>= fin)] =
                      𝒟[(simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
                            (StateT (AuthM5B2TraceState S) ProbComp) +
                          pqxdhAuthM5B2ImplParam stopOnHit true none sampleBytes32 S P)
                          (mx (kF ((none, roC, bs0.tr.mst.hyb.base.rootRoCache,
                            bs0.tr.mst.idealRootCache, bs0.tr.mst.mkSaltCache),
                            bs0.nonB2RootKeys, b2Src', b2Hit')).1)).run
                          (kF ((none, roC, bs0.tr.mst.hyb.base.rootRoCache,
                            bs0.tr.mst.idealRootCache, bs0.tr.mst.mkSaltCache),
                            bs0.nonB2RootKeys, b2Src', b2Hit')).2 >>= fin] := by
                    intro dk roC wasMiss srcRec b2Src' b2Hit'
                    unfold evalRootKdfOrRo; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                    cases hRF : bs0.tr.mst.hyb.base.rootRoCache.find?
                        (fun (inp, _) => inp == (dk.rootKey, P.x25519 bEntry.spkSk msg.ephAPk)) with
                    | some _ => simp only [pure_bind]; exact ih _ _ fin hFin
                    | none =>
                      simp only [bind_assoc, pure_bind]
                      have hIhStep :
                          𝒟[sampleBytes32 >>= fun r => sampleBytes32 >>= fun c =>
                              (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
                                  (StateT (AuthM5B2TraceState S) ProbComp) +
                                pqxdhAuthM5B2ImplParam stopOnHit false none sampleBytes32 S P)
                                (mx (kF ((none, roC,
                                  ((dk.rootKey, P.x25519 bEntry.spkSk msg.ephAPk), (r, c)) ::
                                    bs0.tr.mst.hyb.base.rootRoCache,
                                  bs0.tr.mst.idealRootCache, bs0.tr.mst.mkSaltCache),
                                  bs0.nonB2RootKeys, b2Src', b2Hit')).1)).run
                                (kF ((none, roC,
                                  ((dk.rootKey, P.x25519 bEntry.spkSk msg.ephAPk), (r, c)) ::
                                    bs0.tr.mst.hyb.base.rootRoCache,
                                  bs0.tr.mst.idealRootCache, bs0.tr.mst.mkSaltCache),
                                  bs0.nonB2RootKeys, b2Src', b2Hit')).2 >>= fin] =
                          𝒟[sampleRootPairM5 >>= fun vStar =>
                              (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
                                  (StateT (AuthM5B2TraceState S) ProbComp) +
                                pqxdhAuthM5B2ImplParam stopOnHit true none sampleBytes32 S P)
                                (mx .noneResp)).run
                                (withB2RootCache (((dk.rootKey, P.x25519 bEntry.spkSk msg.ephAPk), vStar) ::
                                    bs0.tr.mst.hyb.base.rootRoCache)
                                  (kF ((none, roC, bs0.tr.mst.hyb.base.rootRoCache,
                                    bs0.tr.mst.idealRootCache, bs0.tr.mst.mkSaltCache),
                                    bs0.nonB2RootKeys, b2Src', b2Hit')).2) >>= fin] := by
                        unfold sampleRootPairM5; simp only [bind_assoc, pure_bind]
                        refine OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun r _ =>
                          OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun c _ => ?_
                        rw [hB2F]; exact ih _ _ fin hFin
                      rw [hIhStep, evalDist_defer_rootRo_entry_b2_param P stopOnHit none sampleBytes32
                        (dk.rootKey, P.x25519 bEntry.spkSk msg.ephAPk) (mx .noneResp) _
                        bs0.tr.mst.hyb.base.rootRoCache hRF fin hFin,
                        hB2F roC bs0.tr.mst.hyb.base.rootRoCache]
                      simp only [withB2RootCache_withB2RootCache]
                  cases bs0.tr.mst.hyb.base.roCache.find? (fun (inp, _) => inp == secrets) with
                  | some p => simp only [pure_bind, bind_assoc]; exact hStepDk p.2 _ false
                  | none =>
                    simp only [Option.none_beq_some, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
                    exact OracleComp.evalDist_bind_congr_of_support sampleDRKey96 _ _ fun dk _ =>
                      hStepDk dk _ true
                · simp only [hNC, Bool.false_eq_true, ↓reduceIte]; exact hNonB2
        · have hSame : authM5B2StepCore false none sampleBytes32 S P gq bs =
              authM5B2StepCore true none sampleBytes32 S P gq bs := by
            cases gq <;> first | rfl | exact (hR trivial).elim
          rw [hSame]
          exact OracleComp.evalDist_bind_congr_of_support _ _ _ fun p _ => ih p.1 p.2 fin hFin

/-- Exact Lazy RO Discard Elimination: `runAuthM5B2Trace` and `runAuthM5B2TraceLazy` induce the
    exact same distribution on any observer independent of `rootRoCache`. -/
theorem evalDist_simulateQ_b2_real_eq_lazy {S : Setup} (P : Primitives) :
    ∀ {α β : Type} [MeasurableSpace β] (oa : OracleComp (unifSpec + authSpec S) α)
      (bs : AuthM5B2TraceState S) (fin : α × AuthM5B2TraceState S → ProbComp β)
      (_hFin : ∀ a bs0 ca cb, fin (a, withB2RootCache ca bs0) = fin (a, withB2RootCache cb bs0)),
      𝒟[(simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
            (StateT (AuthM5B2TraceState S) ProbComp) +
          pqxdhAuthM5B2ImplCore false none sampleBytes32 S P) oa).run bs >>= fin] =
      𝒟[(simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
            (StateT (AuthM5B2TraceState S) ProbComp) +
          pqxdhAuthM5B2ImplCore true none sampleBytes32 S P) oa).run bs >>= fin] :=
  evalDist_simulateQ_b2_param_real_eq_lazy P false

theorem evalDist_runAuthM5B2Trace_eq_lazy {S : Setup} (P : Primitives) (A : AuthAdversary S)
    {β : Type} [MeasurableSpace β] (obs : Bool × Bool × AuthM5B2TraceState S → ProbComp β)
    (hObs : ∀ secb b' bs ca cb,
      obs (secb, b', withB2RootCache ca bs) = obs (secb, b', withB2RootCache cb bs)) :
    𝒟[runAuthM5B2Trace S P A >>= obs] = 𝒟[runAuthM5B2TraceLazy S P A >>= obs] := by
  unfold runAuthM5B2Trace runAuthM5B2TraceLazy runAuthM5B2TraceCore
  simp only [bind_assoc, pure_bind]
  exact OracleComp.evalDist_bind_congr_of_support ($ᵗ Bool) _ _ fun secb _ =>
    evalDist_simulateQ_b2_real_eq_lazy P A.run (AuthM5B2TraceState.empty S secb)
      (fun p => obs (secb, p.1, p.2)) (fun b' bs ca cb => hObs secb b' bs ca cb)

theorem evalDist_simulateQ_b2_stop_real_eq_lazy {S : Setup} (P : Primitives) :
    ∀ {α β : Type} [MeasurableSpace β] (oa : OracleComp (unifSpec + authSpec S) α)
      (bs : AuthM5B2TraceState S) (fin : α × AuthM5B2TraceState S → ProbComp β)
      (_hFin : ∀ a bs0 ca cb, fin (a, withB2RootCache ca bs0) = fin (a, withB2RootCache cb bs0)),
      𝒟[(simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
            (StateT (AuthM5B2TraceState S) ProbComp) +
          pqxdhAuthM5B2ImplStop false none sampleBytes32 S P) oa).run bs >>= fin] =
      𝒟[(simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
            (StateT (AuthM5B2TraceState S) ProbComp) +
          pqxdhAuthM5B2ImplStop true none sampleBytes32 S P) oa).run bs >>= fin] :=
  evalDist_simulateQ_b2_param_real_eq_lazy P true

theorem evalDist_runAuthM5B2TraceStop_eq_lazy {S : Setup} (P : Primitives) (A : AuthAdversary S)
    {β : Type} [MeasurableSpace β] (obs : Bool × Bool × AuthM5B2TraceState S → ProbComp β)
    (hObs : ∀ secb b' bs ca cb,
      obs (secb, b', withB2RootCache ca bs) = obs (secb, b', withB2RootCache cb bs)) :
    𝒟[runAuthM5B2TraceStop S P A >>= obs] = 𝒟[runAuthM5B2TraceStopLazy S P A >>= obs] := by
  unfold runAuthM5B2TraceStop runAuthM5B2TraceStopLazy runAuthM5B2TraceStopCore
  simp only [bind_assoc, pure_bind]
  exact OracleComp.evalDist_bind_congr_of_support ($ᵗ Bool) _ _ fun secb _ =>
    evalDist_simulateQ_b2_stop_real_eq_lazy P A.run (AuthM5B2TraceState.empty S secb)
      (fun p => obs (secb, p.1, p.2)) (fun b' bs ca cb => hObs secb b' bs ca cb)

/-! ## Section 3: Pre-sampling `rkStar` at a single source slot `srcSlot` -/

private theorem authM5B2SendStep_recvCount_eq {S : Setup} (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (bs : AuthM5B2TraceState S) {x : AuthResponse × AuthM5B2TraceState S}
    (hx : x ∈ support (authM5B2SendStep S P sid u bundle m0 m1 bs)) :
    x.2.recvCount = bs.recvCount := by
  unfold authM5B2SendStep at hx; dsimp only at hx
  by_cases h1 : (m0.length != m1.length) = true
  · simp only [h1, ↓reduceIte, mem_support_pure_iff] at hx; rcases hx with ⟨_, rfl⟩; rfl
  simp only [h1, Bool.false_eq_true, ↓reduceIte] at hx
  by_cases h2 : bs.tr.mst.hyb.base.usedSendSessions.contains sid = true
  · simp only [h2, ↓reduceIte, mem_support_pure_iff] at hx; rcases hx with ⟨_, rfl⟩; rfl
  simp only [h2, Bool.false_eq_true, ↓reduceIte] at hx
  cases hF : bs.tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
  | none => rw [hF] at hx; rw [mem_support_pure_iff] at hx; rcases hx with ⟨_, rfl⟩; rfl
  | some pu =>
    rw [hF] at hx; dsimp only at hx
    let isFresh : Bool := match findHonestPrincipal P bs.tr.mst.hyb.base.principals bundle.ikB with
      | some (_, pE) => !pE.corrupted | none => false
    by_cases h3 : (!isFresh && m0 != m1) = true
    · simp only [isFresh] at h3; simp only [h3, ↓reduceIte, mem_support_pure_iff] at hx; rcases hx with ⟨_, rfl⟩; rfl
    simp only [isFresh] at h3; simp only [h3, Bool.false_eq_true, ↓reduceIte] at hx
    by_cases h4 : (!koskBundleOk P bs.tr.mst.hyb.base.principals bs.tr.mst.hyb.base.spkBundles
        bs.tr.mst.hyb.base.opkEntries bs.tr.mst.hyb.base.advKeys bundle) = true
    · simp only [h4, ↓reduceIte, mem_support_pure_iff] at hx; rcases hx with ⟨_, rfl⟩; rfl
    simp only [h4, Bool.false_eq_true, ↓reduceIte, MonadAttach.mem_support_bind] at hx
    rcases hx with ⟨_, _, _, _, _, _, _, _, hRest⟩
    by_cases h5 : (!(P.sigVerify (resolveSigPk P bs.tr.mst.hyb.base.principals bundle.ikB)
        (encodeEC bundle.spkB) bundle.spkSig &&
      P.sigVerify (resolveSigPk P bs.tr.mst.hyb.base.principals bundle.ikB)
        (encodeKEM bundle.pqspkB) bundle.pqspkSig)) = true
    · simp only [h5, ↓reduceIte, mem_support_pure_iff] at hRest; rcases hRest with ⟨_, rfl⟩; rfl
    simp only [h5, Bool.false_eq_true, ↓reduceIte] at hRest
    cases hE : P.kemEncaps bundle.pqspkB _ with
    | none => rw [hE] at hRest; rw [mem_support_pure_iff] at hRest; rcases hRest with ⟨_, rfl⟩; rfl
    | some sc =>
      rw [hE] at hRest; dsimp only at hRest
      by_cases hId : (isFresh || ((findHonestPrincipal P bs.tr.mst.hyb.base.principals bundle.ikB).isSome &&
        checkBundleSpkHonIdeal P bs.tr.mst.hyb.base.principals bs.tr.mst.hyb.base.spkBundles bundle &&
        (checkBundleProvenanceExact P bs.tr.mst.hyb.base.principals bs.tr.mst.hyb.base.spkBundles
          bs.tr.mst.hyb.base.opkEntries bundle).2.2)) = true
      · simp only [isFresh] at hId; simp only [hId, ↓reduceIte, pure_bind, MonadAttach.mem_support_bind] at hRest
        rcases hRest with ⟨_, _, _, _, _, _, _, _, _, _, hSp⟩
        cases hS : P.spqrInitSend _ _ with
        | none => rw [hS] at hSp; rw [mem_support_pure_iff] at hSp; rcases hSp with ⟨_, rfl⟩; rfl
        | some sp =>
          rw [hS] at hSp; dsimp only at hSp
          simp only [MonadAttach.mem_support_bind, mem_support_pure_iff] at hSp
          rcases hSp with ⟨_, _, rfl⟩; rfl
      · simp only [isFresh] at hId; simp only [hId, Bool.false_eq_true, ↓reduceIte, pure_bind,
          MonadAttach.mem_support_bind] at hRest
        rcases hRest with ⟨_, _, _, _, hSp⟩
        cases hS : P.spqrInitSend _ _ with
        | none => rw [hS] at hSp; rw [mem_support_pure_iff] at hSp; rcases hSp with ⟨_, rfl⟩; rfl
        | some sp =>
          rw [hS] at hSp; dsimp only at hSp; simp only [mem_support_pure_iff] at hSp
          rcases hSp with ⟨_, rfl⟩; rfl

private theorem authM5B2StepCore_recvCount_ge {S : Setup} (lazyB2 : Bool) (targetSrc : Option ℕ)
    (sampRk : ProbComp Bytes) (P : Primitives) (q : AuthQuery S) (bs : AuthM5B2TraceState S)
    {x : AuthResponse × AuthM5B2TraceState S}
    (hx : x ∈ support (authM5B2StepCore lazyB2 targetSrc sampRk S P q bs)) :
    bs.recvCount ≤ x.2.recvCount := by
  by_cases hR : isAuthRecvQuery (S := S) (.inr q)
  · rcases authM5B2StepCore_recv_cases P q hR bs with
      ⟨bsBump, hRc, _, hEarly⟩ | ⟨bs0, _, _, _, _, _, _, _, kF, _, _, hStep, hRcF, _, _, _⟩
    · rw [← withB2RootCache_self bs, hEarly, mem_support_pure_iff] at hx
      rcases hx with ⟨_, rfl⟩; dsimp only [withB2RootCache]; omega
    · rw [← withB2RootCache_self bs, hStep] at hx
      simp only [MonadAttach.mem_support_bind, mem_support_pure_iff] at hx
      rcases hx with ⟨r, _, rfl⟩; rw [hRcF]; exact Nat.le_succ _
  · cases q with
    | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => exact (hR trivial).elim
    | sendOPK u i bundle m0 m1 =>
      unfold authM5B2StepCore at hx; dsimp only at hx; split at hx
      · rw [mem_support_pure_iff] at hx; rcases hx with ⟨_, rfl⟩; exact Nat.le_refl _
      · rw [authM5B2SendStep_recvCount_eq P (.sendOPK u i) u bundle m0 m1 bs hx]
    | sendNoOPK u i bundle m0 m1 =>
      unfold authM5B2StepCore at hx; dsimp only at hx; split at hx
      · rw [mem_support_pure_iff] at hx; rcases hx with ⟨_, rfl⟩; exact Nat.le_refl _
      · rw [authM5B2SendStep_recvCount_eq P (.sendNoOPK u i) u bundle m0 m1 bs hx]
    | corruptIK _ | initPrin _ | genSPK _ _ | genOPK _ _ _ | registerKey _ | roQuery _
      | roRootQuery _ _ | revealDhSecrets =>
      unfold authM5B2StepCore at hx
      simp only [MonadAttach.mem_support_bind, mem_support_pure_iff] at hx
      rcases hx with ⟨_, _, rfl⟩; exact Nat.le_refl _

private theorem authM5B2StepCore_eq_of_ne_src {S : Setup} (lazyB2 : Bool) (srcSlot : ℕ)
    (sampRk : ProbComp Bytes) (P : Primitives) (q : AuthQuery S) (bs : AuthM5B2TraceState S)
    (hNe : bs.recvCount ≠ srcSlot) :
    authM5B2StepCore lazyB2 (some srcSlot) sampRk S P q bs =
      authM5B2StepCore lazyB2 none sampleBytes32 S P q bs := by
  by_cases hR : isAuthRecvQuery (S := S) (.inr q)
  · rcases authM5B2StepCore_recv_cases P q hR bs with
      ⟨_, _, _, hEarly⟩ | ⟨bs0, _, _, _, _, _, _, _, _, hRc0, _, hStep, _, _, _, _⟩
    · rw [← withB2RootCache_self bs, hEarly, hEarly]
    · rw [← withB2RootCache_self bs, hStep, hStep]; congr 1
      have hBeq : (some srcSlot == some (withB2RootCache bs.tr.mst.hyb.base.rootRoCache bs0).recvCount) = false :=
        beq_eq_false_iff_ne.mpr (fun h => hNe (hRc0.symm.trans (Option.some.inj h).symm))
      unfold evalAuthM5B2RecvSchedule
      simp only [hBeq, Option.none_beq_some, Bool.false_eq_true, ↓reduceIte]
  · cases q <;> first | rfl | exact (hR trivial).elim

private theorem simulateQ_b2_param_eq_of_gt {S : Setup} (stopOnHit lazyB2 : Bool) (srcSlot : ℕ)
    (sampRk : ProbComp Bytes) (P : Primitives) :
    ∀ {α : Type} (oa : OracleComp (unifSpec + authSpec S) α)
      (bs : AuthM5B2TraceState S), srcSlot < bs.recvCount →
      (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
          (StateT (AuthM5B2TraceState S) ProbComp) +
        pqxdhAuthM5B2ImplParam stopOnHit lazyB2 (some srcSlot) sampRk S P) oa).run bs =
      (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
          (StateT (AuthM5B2TraceState S) ProbComp) +
        pqxdhAuthM5B2ImplParam stopOnHit lazyB2 none sampleBytes32 S P) oa).run bs := by
  intro α oa
  induction oa using OracleComp.inductionOn with
  | pure a => intro _ _; rfl
  | query_bind t mx ih =>
    intro bs hGt; rcases t with uq | gq
    · rw [simulateQ_run_query_inl, simulateQ_run_query_inl]; exact bind_congr fun u => ih u bs hGt
    · simp only [simulateQ_run_query_inr, pqxdhAuthM5B2ImplParam_run]
      by_cases hStop : (stopOnHit && !bs.b2RootHitAtRec.isEmpty) = true
      · simp only [hStop, ↓reduceIte, pure_bind]; exact ih .noneResp bs hGt
      · simp only [hStop, Bool.false_eq_true, ↓reduceIte]
        rw [authM5B2StepCore_eq_of_ne_src lazyB2 srcSlot sampRk P gq bs (by omega)]
        refine bind_congr_of_support _ _ _ fun x hx => ?_
        exact ih x.1 x.2 (Nat.lt_of_lt_of_le hGt (authM5B2StepCore_recvCount_ge lazyB2 none sampleBytes32 P gq bs hx))

private theorem sampleDRKey96_eq_bind_m5 :
    sampleDRKey96 = (sampleBytes32 >>= fun rk => sampleBytes32 >>= fun ck =>
      sampleBytes32 >>= fun pk => pure { rootKey := rk, chainKey := ck, pqrKey := pk }) := rfl

private theorem evalDist_preSample_b2_sched {S : Setup} (P : Primitives) (srcSlot : ℕ)
    (bs0 : AuthM5B2TraceState S) (hRc : bs0.recvCount = srcSlot)
    (kVal jVal : ℕ) (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry)
    (opkPk? : Option Bytes) (secrets : Bytes) (msg : PreKeyMsg)
    {β : Type} [MeasurableSpace β]
    (kL : Bytes → AuthM5B2RecvSchedRes S → ProbComp β)
    (kR : AuthM5B2RecvSchedRes S → ProbComp β)
    (hPost : ∀ rkStar r, kL rkStar r = kR r) :
    𝒟[sampleBytes32 >>= fun rkStar =>
        evalAuthM5B2RecvSchedule true (some srcSlot) (pure rkStar) P bs0 kVal jVal
          kEntry bEntry opkPk? secrets msg >>= kL rkStar] =
      𝒟[evalAuthM5B2RecvSchedule true none sampleBytes32 P bs0 kVal jVal
          kEntry bEntry opkPk? secrets msg >>= kR] := by
  have hConst : ∀ (c : ProbComp (AuthM5B2RecvSchedRes S)),
      𝒟[sampleBytes32 >>= fun rkStar => c >>= kL rkStar] = 𝒟[c >>= kR] := fun c =>
    (OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun rkStar _ => by
      congr 2; funext r; exact hPost rkStar r).trans (OracleComp.evalDist_bind_const sampleBytes32 _)
  unfold evalAuthM5B2RecvSchedule; dsimp only
  cases bs0.tr.mst.hyb.idealSessions.find?
      (matchIdealAuthHandshake P kEntry.ikAPk bEntry.spkPk opkPk? bEntry.pqspkPk msg.hdr) with
  | some s => dsimp only; exact hConst _
  | none =>
    dsimp only
    cases findHonestPrincipal P bs0.tr.mst.hyb.base.principals msg.hdr.ikAPk with
    | none => exact hConst _
    | some spH =>
      rcases spH with ⟨sIdx, sEntry⟩; dsimp only
      by_cases hNC : (!sEntry.corrupted) = true
      · simp only [hNC, ↓reduceIte, hRc, beq_self_eq_true, Option.none_beq_some,
          Bool.false_eq_true, pure_bind]
        cases bs0.tr.mst.hyb.base.roCache.find? (fun (inp, _) => inp == secrets) with
        | some p =>
          simp only [pure_bind]
          refine (OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun rkStar _ => ?_).trans
            (OracleComp.evalDist_bind_const sampleBytes32 _)
          rw [hPost rkStar]
        | none =>
          rw [sampleDRKey96_eq_bind_m5]; simp only [bind_assoc, pure_bind]
          refine OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun rkStar _ =>
            OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun _ _ =>
            OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun _ _ => ?_
          rw [hPost rkStar]
      · simp only [hNC, Bool.false_eq_true, ↓reduceIte]; exact hConst _

private theorem evalDist_preSample_b2_param_rkStar_eq {S : Setup} (P : Primitives)
    (stopOnHit : Bool) (srcSlot : ℕ) :
    ∀ {α β : Type} [MeasurableSpace β] (oa : OracleComp (unifSpec + authSpec S) α)
      (bs : AuthM5B2TraceState S) (fin : α × AuthM5B2TraceState S → ProbComp β),
      𝒟[sampleBytes32 >>= fun rkStar =>
          (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
              (StateT (AuthM5B2TraceState S) ProbComp) +
            pqxdhAuthM5B2ImplParam stopOnHit true (some srcSlot) (pure rkStar) S P) oa).run bs >>= fin] =
      𝒟[(simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
            (StateT (AuthM5B2TraceState S) ProbComp) +
          pqxdhAuthM5B2ImplParam stopOnHit true none sampleBytes32 S P) oa).run bs >>= fin] := by
  intro α β _ oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro _ _
    simp only [simulateQ_pure, StateT.run_pure, pure_bind]
    exact OracleComp.evalDist_bind_const sampleBytes32 _
  | query_bind t mx ih =>
    intro bs fin
    by_cases hGt : srcSlot < bs.recvCount
    · refine (OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun rkStar _ => ?_).trans
        (OracleComp.evalDist_bind_const sampleBytes32 _)
      rw [simulateQ_b2_param_eq_of_gt stopOnHit true srcSlot (pure rkStar) P _ bs hGt]
    · rcases t with uq | gq
      · simp only [simulateQ_run_query_inl, bind_assoc]
        rw [OracleComp.evalDist_bind_bind_swap sampleBytes32]
        exact OracleComp.evalDist_bind_congr_of_support _ _ _ fun u _ => ih u bs fin
      · simp only [simulateQ_run_query_inr, bind_assoc, pqxdhAuthM5B2ImplParam_run]
        by_cases hStop : (stopOnHit && !bs.b2RootHitAtRec.isEmpty) = true
        · simp only [hStop, ↓reduceIte, pure_bind]; exact ih .noneResp bs fin
        · simp only [hStop, Bool.false_eq_true, ↓reduceIte]
          by_cases hEqIdx : bs.recvCount = srcSlot
          · by_cases hR : isAuthRecvQuery (S := S) (.inr gq)
            · rcases authM5B2StepCore_recv_cases P gq hR bs with
                ⟨bsBump, hRc, _, hEarly⟩ | ⟨bs0, kVal, jVal, kEntry, bEntry, opkPk?, secrets, msg, kF, hRc0, _, hStep,
                    hRcF, _, _, _⟩
              · have hE1 : ∀ rkStar, authM5B2StepCore true (some srcSlot) (pure rkStar) S P gq bs =
                    pure (.noneResp, withB2RootCache bs.tr.mst.hyb.base.rootRoCache bsBump) :=
                  fun _ => hEarly bs.tr.mst.hyb.base.rootRoCache true (some srcSlot) _
                have hE2 : authM5B2StepCore true none sampleBytes32 S P gq bs =
                    pure (.noneResp, withB2RootCache bs.tr.mst.hyb.base.rootRoCache bsBump) :=
                  hEarly bs.tr.mst.hyb.base.rootRoCache true none sampleBytes32
                simp only [hE1, hE2, pure_bind]
                refine (OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun rkStar _ => ?_).trans
                  (OracleComp.evalDist_bind_const sampleBytes32 _)
                rw [simulateQ_b2_param_eq_of_gt stopOnHit true srcSlot (pure rkStar) P _ _ (by dsimp [withB2RootCache]; omega)]
              · have hS1 : ∀ rkStar, authM5B2StepCore true (some srcSlot) (pure rkStar) S P gq bs =
                    evalAuthM5B2RecvSchedule true (some srcSlot) (pure rkStar) P
                      (withB2RootCache bs.tr.mst.hyb.base.rootRoCache bs0) kVal jVal kEntry bEntry
                      opkPk? secrets msg >>= fun r => pure (kF r) :=
                  fun _ => hStep bs.tr.mst.hyb.base.rootRoCache true (some srcSlot) _
                have hS2 : authM5B2StepCore true none sampleBytes32 S P gq bs =
                    evalAuthM5B2RecvSchedule true none sampleBytes32 P
                      (withB2RootCache bs.tr.mst.hyb.base.rootRoCache bs0) kVal jVal kEntry bEntry
                      opkPk? secrets msg >>= fun r => pure (kF r) :=
                  hStep bs.tr.mst.hyb.base.rootRoCache true none sampleBytes32
                simp only [hS1, hS2, bind_assoc, pure_bind]
                refine evalDist_preSample_b2_sched (β := β) P srcSlot
                  (withB2RootCache bs.tr.mst.hyb.base.rootRoCache bs0)
                  (by dsimp [withB2RootCache]; omega) kVal jVal kEntry bEntry opkPk? secrets msg _ _ ?_
                intro rkStar r
                rw [simulateQ_b2_param_eq_of_gt stopOnHit true srcSlot (pure rkStar) P _ _ (by rw [hRcF]; omega)]
            · have hStep : ∀ rkStar,
                  authM5B2StepCore true (some srcSlot) (pure rkStar) S P gq bs =
                  authM5B2StepCore true none sampleBytes32 S P gq bs :=
                fun _ => by cases gq <;> first | rfl | exact (hR trivial).elim
              simp only [hStep]; rw [OracleComp.evalDist_bind_bind_swap sampleBytes32]
              exact OracleComp.evalDist_bind_congr_of_support _ _ _ fun p _ => ih p.1 p.2 fin
          · have hStep : ∀ rkStar,
                authM5B2StepCore true (some srcSlot) (pure rkStar) S P gq bs =
                authM5B2StepCore true none sampleBytes32 S P gq bs :=
              fun rkStar => authM5B2StepCore_eq_of_ne_src true srcSlot (pure rkStar) P gq bs hEqIdx
            simp only [hStep]; rw [OracleComp.evalDist_bind_bind_swap sampleBytes32]
            exact OracleComp.evalDist_bind_congr_of_support _ _ _ fun p _ => ih p.1 p.2 fin

theorem evalDist_runAuthM5B2TraceLazy_eq_preSample {S : Setup} (P : Primitives)
    (A : AuthAdversary S) (srcSlot : ℕ) {β : Type} [MeasurableSpace β]
    (obs : Bool × Bool × AuthM5B2TraceState S → ProbComp β) :
    𝒟[sampleBytes32 >>= fun rkStar =>
        runAuthM5B2TraceCore true (some srcSlot) (pure rkStar) S P A >>= obs] =
      𝒟[runAuthM5B2TraceLazy S P A >>= obs] := by
  unfold runAuthM5B2TraceLazy runAuthM5B2TraceCore
  simp only [bind_assoc, pure_bind]
  rw [OracleComp.evalDist_bind_bind_swap sampleBytes32 ($ᵗ Bool)]
  exact OracleComp.evalDist_bind_congr_of_support ($ᵗ Bool) _ _ fun secb _ =>
    evalDist_preSample_b2_param_rkStar_eq P false srcSlot A.run (AuthM5B2TraceState.empty S secb)
      (fun p => obs (secb, p.1, p.2))

theorem evalDist_runAuthM5B2TraceStopLazy_eq_preSample {S : Setup} (P : Primitives)
    (A : AuthAdversary S) (srcSlot : ℕ) {β : Type} [MeasurableSpace β]
    (obs : Bool × Bool × AuthM5B2TraceState S → ProbComp β) :
    𝒟[sampleBytes32 >>= fun rkStar =>
        runAuthM5B2TraceStopCore true (some srcSlot) (pure rkStar) S P A >>= obs] =
      𝒟[runAuthM5B2TraceStopLazy S P A >>= obs] := by
  unfold runAuthM5B2TraceStopLazy runAuthM5B2TraceStopCore
  simp only [bind_assoc, pure_bind]
  rw [OracleComp.evalDist_bind_bind_swap sampleBytes32 ($ᵗ Bool)]
  exact OracleComp.evalDist_bind_congr_of_support ($ᵗ Bool) _ _ fun secb _ =>
    evalDist_preSample_b2_param_rkStar_eq P true srcSlot A.run (AuthM5B2TraceState.empty S secb)
      (fun p => obs (secb, p.1, p.2))

end Proofs.SignalPqxdh.Security
