/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Pqxdh.Game.State

/-!
# PQXDH `KeyInd` Session Entries, Freshness, Queries, and State

**Trusted: definitions used by the statement.** Part 2 of `Pqxdh/Game.lean`: `KeyIndInitiatorEntry`, `KeyIndRespEntry`, freshness predicates (`isKeyIndInitStillFresh`, `isKeyIndRespStillFresh`), `KeyIndQuery`, `KeyIndResponse`, `keyIndSpec`, and `KeyIndState`.
-/

@[expose] public section

set_option autoImplicit false

namespace SignalPqxdh

open OracleComp OracleSpec ENNReal

/-! ## Key-indistinguishability game (`KeyInd`) -/

/-- Initiator session record in `KeyInd`. -/
structure KeyIndInitiatorEntry (S : Setup) where
  sid         : SessionId S
  honestPeer  : Option Nat -- `some k` iff target `ikB` was honest and uncorrupted at initiation time
  peerIkPk    : Bytes
  peerSpkPk   : Bytes
  peerOpkPk?  : Option Bytes
  peerPqspkPk : Bytes
  spkHonest   : Bool
  opkHonest   : Bool
  pqspkHonest : Bool
  ekASk       : Bytes
  fresh       : Bool
  drKeyReal   : DRKey
  drKeyRand   : DRKey
  hdr         : HandshakeHdr
  tested      : Bool       -- true once `testSession sid` has been queried
  revealed    : Bool := false -- true once `revealSessionKey sid` has been queried
  deriving DecidableEq, Repr

/-- Responder session record in `KeyInd`, created on successful `acceptOPK` or `acceptNoOPK`. -/
structure KeyIndRespEntry (S : Setup) where
  sid          : SessionId S
  respIkPk     : Bytes          -- responder's wire identity key
  spkPk        : Bytes          -- responder's SPK used
  opkPk?       : Option Bytes   -- responder's OPK used (if any)
  pqspkPk      : Bytes          -- responder's PQSPK used
  hdr          : HandshakeHdr   -- received header
  senderHonest : Bool
  drKeyReal    : DRKey
  drKeyRand    : DRKey
  tested       : Bool := false
  revealed     : Bool := false
  deriving DecidableEq, Repr

/-- Partnering between initiator session `s` and responder session `r`: agreement on all
KDF-determining keys (`ikAPk`, `peerIkPk`/`respIkPk`, `spkPk`, and `opkPk?` modulo `pow8`, plus
byte-exact `ekAPk`, `pqspkPk`, and `kemCt`). Malleable header key IDs are ignored. -/
def keyIndPartner {S : Setup} (P : Primitives) (s : KeyIndInitiatorEntry S) (r : KeyIndRespEntry S) :
    Bool :=
  P.pow8 s.hdr.ikAPk == P.pow8 r.hdr.ikAPk &&
  P.pow8 s.peerIkPk == P.pow8 r.respIkPk &&
  P.pow8 s.peerSpkPk == P.pow8 r.spkPk &&
  s.peerOpkPk?.map P.pow8 == r.opkPk?.map P.pow8 &&
  s.hdr.ekAPk == r.hdr.ekAPk &&
  s.peerPqspkPk == r.pqspkPk &&
  s.hdr.kemCt == r.hdr.kemCt

/-- Whether `pk` matches (modulo `pow8`) a game-generated SPK whose secret was revealed via
`revealSpkSk`. -/
def isSpkRevealed (P : Primitives) (spkBundles : List ((Nat × Nat) × SpkBundleEntry)) (pk : Bytes) :
    Bool :=
  spkBundles.any (fun (_, b) => b.revealed && P.pow8 b.spkPk == P.pow8 pk)

/-- Post-game key-compromise freshness clause for an initiator session `s` that was fresh at
initiation (`s.fresh = true`):
- Classical (`useRo = true`): either the peer identity key remains uncorrupted, an unrevealed
  honest SPK was used, or an honest OPK was used (`pqspkHonest` is excluded because the classical
  bound does not assume KEM IND-CCA).
- Post-quantum HNDL (`useRo = false`, where `.revealDhSecrets` exposes X25519 scalars):
  `s.pqspkHonest`. -/
def keyIndInitCorruptionClause {S : Setup} (P : Primitives) (useRo : Bool)
    (principals : List (Nat × PrincipalEntry))
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry)) (s : KeyIndInitiatorEntry S) : Bool :=
  s.fresh &&
  (if useRo then
     (isHonestUncorruptedPeer P principals s.peerIkPk).isSome ||
     (s.spkHonest && !isSpkRevealed P spkBundles s.peerSpkPk) || s.opkHonest
   else
     s.pqspkHonest)

/-- End-of-game freshness of a tested initiator session `s`: `keyIndInitCorruptionClause` holds,
`s` is unrevealed, and every partnered responder session is unrevealed with `senderHonest = true`
(dishonest-sender accepts return `.drKeyResp` immediately). -/
def isKeyIndInitStillFresh {S : Setup} (P : Primitives) (useRo : Bool)
    (principals : List (Nat × PrincipalEntry))
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry)) (respSessions : List (KeyIndRespEntry S))
    (s : KeyIndInitiatorEntry S) : Bool :=
  keyIndInitCorruptionClause P useRo principals spkBundles s && !s.revealed &&
  respSessions.all (fun r => !(keyIndPartner P s r) || (r.senderHonest && !r.revealed))

/-- End-of-game freshness of a tested responder session `r`: `r` is unrevealed with
`r.senderHonest = true`, and if `r` has any partnered initiator session then every partner is
unrevealed and satisfies `keyIndInitCorruptionClause`; otherwise (unpartnered) `useRo = true`, the
claimed sender remains uncorrupted, and `r.spkPk` has not been revealed via `revealSpkSk`. -/
def isKeyIndRespStillFresh {S : Setup} (P : Primitives) (useRo : Bool)
    (principals : List (Nat × PrincipalEntry))
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry)) (sessions : List (KeyIndInitiatorEntry S))
    (r : KeyIndRespEntry S) : Bool :=
  !r.revealed && r.senderHonest &&
  (if sessions.any (fun s => keyIndPartner P s r) then
     sessions.all (fun s =>
       !(keyIndPartner P s r) ||
       (!s.revealed && keyIndInitCorruptionClause P useRo principals spkBundles s))
   else
     useRo && (isHonestUncorruptedPeer P principals r.hdr.ikAPk).isSome &&
     !isSpkRevealed P spkBundles r.spkPk)

/-- Oracle queries of the `KeyInd` game. Includes KOSK registration (`registerKey`, DEV-PQ15) and
signed-pre-key secret reveal (`revealSpkSk`, used when composing with the Double Ratchet SM game
where Bob's SPK serves as his initial ratchet key). -/
inductive KeyIndQuery (S : Setup) where
  | initPrin        (u : Fin S.N_id)
  | corruptIK       (u : Fin S.N_id)
  | genSPK          (u : Fin S.N_id) (j : Fin S.N_recv)
  | genOPK          (u : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk)
  | initiateOPK     (u : Fin S.N_id) (i : Fin S.N_send_opk) (bundle : PreKeyBundleInput)
  | initiateNoOPK   (u : Fin S.N_id) (i : Fin S.N_send_no_opk) (bundle : PreKeyBundleInput)
  | acceptOPK       (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (hdr : HandshakeHdr)
  | acceptNoOPK     (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk) (hdr : HandshakeHdr)
  | testSession     (sid : SessionId S)
  | roQuery         (secrets : Bytes)
  | revealDhSecrets
  | revealSessionKey (sid : SessionId S)
  | registerKey     (sk : Bytes) -- KOSK registration (DEV-PQ15)
  | revealSpkSk     (u : Fin S.N_id) (j : Fin S.N_recv) -- SPK secret reveal
  deriving DecidableEq, Repr

/-- Oracle responses of the `KeyInd` game. -/
inductive KeyIndResponse where
  | noneResp
  | initPrinResp    (ikAPk ikSignPk : Bytes)
  | pkResp          (pk : Bytes)
  | corrResp        (ikSk sigSk : Bytes)
  | bundleResp      (bundle : PreKeyBundleInput)
  | hdrResp         (hdr : HandshakeHdr)
  | initUnfreshResp (drKey : DRKey) (hdr : HandshakeHdr)
  | acceptFreshResp
  | drKeyResp       (drKey : DRKey)
  | dhSecretsResp   (ikDhSks spkSks opkSks ekSks : List Bytes)
  | spkSkResp       (spkSk : Bytes)
  deriving DecidableEq, Repr

/-- Oracle signature for `KeyIndQuery S`, returning `KeyIndResponse` for every query. -/
@[reducible] def keyIndSpec (S : Setup) : OracleSpec (KeyIndQuery S) :=
  fun _ => KeyIndResponse

/-- Adversary in the `KeyInd` game. -/
structure KeyIndAdversary (S : Setup) where
  run : OracleComp (unifSpec + keyIndSpec S) Bool

/-- Mutable game state for `KeyInd`.

Note on initiator/responder asymmetry (BJKS24): `sessions` records initiator sessions created by
`initiateOPK` / `initiateNoOPK`, whereas `respSessions` records responder sessions created by
`acceptOPK` / `acceptNoOPK`. Partnering and `testSession` consult both lists so initiator and
responder sessions share random-world challenge keys when partnered while enforcing their distinct
freshness clauses (`isKeyIndInitStillFresh` vs `isKeyIndRespStillFresh`). -/
structure KeyIndState (S : Setup) where
  /-- Secret real-vs-random challenge bit (`true` = real, `false` = random). -/
  secb             : Bool
  /-- Registered honest principals indexed by principal id. -/
  principals       : List (Nat × PrincipalEntry)
  /-- Published signed + Kyber pre-key bundles indexed by `(principalId, spkId)`. -/
  spkBundles       : List ((Nat × Nat) × SpkBundleEntry)
  /-- Published one-time X25519 pre-keys indexed by `(principalId, spkId, opkId)`. -/
  opkEntries       : List ((Nat × Nat × Nat) × OpkEntry)
  /-- Initiator session records (`initiateOPK` / `initiateNoOPK`). -/
  sessions         : List (KeyIndInitiatorEntry S)
  /-- Responder session records (`acceptOPK` / `acceptNoOPK`), separate from `sessions` per BJKS24. -/
  respSessions     : List (KeyIndRespEntry S) := []
  /-- Consumed `(principalId, spkId, opkId)` receive slots for OPK handshakes. -/
  usedRecvOPK      : List (Nat × Nat × Nat)
  /-- Consumed `(principalId, spkId, recvSlot)` receive slots for no-OPK handshakes. -/
  usedRecvNoOPK    : List (Nat × Nat × Nat)
  /-- Observed `(principalId, spkId, pqspkId, ekAPk)` tuples preventing Kyber base-key replay. -/
  seenKyberBaseKeys : List (Nat × KeyId × KeyId × Bytes)
  /-- Lazy random-oracle table mapping `ikm` to `DRKey` when `useRo = true`. -/
  roCache          : List (Bytes × DRKey)
  /-- Registered adversarial `(sk, pk)` pairs under KOSK (`DEV-PQ15`). -/
  advKeys          : List (Bytes × Bytes) := []

/-- Initial empty `KeyIndState S` with challenge bit `secb`. -/
def KeyIndState.empty (S : Setup) (secb : Bool) : KeyIndState S :=
  { secb             := secb
    principals       := []
    spkBundles       := []
    opkEntries       := []
    sessions         := []
    respSessions     := []
    usedRecvOPK      := []
    usedRecvNoOPK    := []
    seenKyberBaseKeys := []
    roCache          := []
    advKeys          := [] }

/-- Whether `testSession sid` is permitted: `sid` must be unrevealed, untested, and initiated
toward an uncorrupted honest peer (`e.fresh`, initiator) or accepted from an honest claimed sender
(`r.senderHonest`, responder). -/
def isKeyIndSessionTestable {S : Setup} (st : KeyIndState S) (sid : SessionId S) : Bool :=
  match st.sessions.find? (fun e => e.sid == sid) with
  | some e => e.fresh && !e.tested && !e.revealed
  | none   =>
    match st.respSessions.find? (fun r => r.sid == sid) with
    | some r => r.senderHonest && !r.tested && !r.revealed
    | none   => false

/-- Record an accepted responder session; reuses a partnered initiator's `drKeyRand` when one
exists so partnered sessions share one random-world key, and samples a fresh key otherwise. -/
def recordKeyIndResp (S : Setup) (P : Primitives) (r : KeyIndRespEntry S) :
    StateT (KeyIndState S) ProbComp Unit := do
  let st ← get
  let drKeyRand ← match st.sessions.find? (fun s => keyIndPartner P s r) with
    | some s => pure s.drKeyRand
    | none   => liftM sampleDRKey96
  set { st with respSessions := { r with drKeyRand := drKeyRand } :: st.respSessions }

/-- Random-world key of an already recorded responder session partnered with `s`, if any. -/
def keyIndPartnerRandKey? {S : Setup} (P : Primitives) (respSessions : List (KeyIndRespEntry S))
    (s : KeyIndInitiatorEntry S) : Option DRKey :=
  (respSessions.find? (fun r => keyIndPartner P s r)).map (fun r => r.drKeyRand)

end SignalPqxdh
