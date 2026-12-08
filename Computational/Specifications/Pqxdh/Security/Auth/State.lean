/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Pqxdh.Security.Auth.Assumptions

/-!
# PQXDH `Auth` Game Events, Queries, and State

**Trusted in part.** See `Computational/docs/TRUSTED_BASE.md`. Part 2 of `Pqxdh/Security/Auth/Game.lean`: sent/received event logs, `AuthInitiatorEntry`, `AuthQuery`, `AuthResponse`, `authSpec`, `AuthAdversary`, and `AuthState`.
-/

@[expose] public section

set_option autoImplicit false

namespace SignalPqxdh

open scoped ENNReal
open OracleComp OracleSpec ENNReal

/-! ## First-message authentication and privacy game -/

/-- Recorded honest with-OPK send event for injective authentication matching. -/
structure SentOPKEvent where
  a0      : Bytes -- Sender identity public key
  b0      : Bytes -- Peer identity public key
  sb      : Bytes -- Peer signed EC pre-key
  ob      : Bytes -- Peer one-time EC pre-key
  a1      : Bytes -- Sender ephemeral public key
  pk1     : Bytes -- Peer Kyber-1024 pre-key
  ct      : Bytes -- Kyber-1024 ciphertext
  m       : Bytes -- Encrypted plaintext
  matched : Bool  -- Consumed by a matching `RecvdOPKEvent`
  deriving DecidableEq, Repr

/-- Recorded honest no-OPK send event for injective authentication matching. -/
structure SentNoOPKEvent where
  a0      : Bytes
  b0      : Bytes
  sb      : Bytes
  a1      : Bytes
  pk1     : Bytes
  ct      : Bytes
  m       : Bytes
  matched : Bool
  deriving DecidableEq, Repr

/-- Recorded honest with-OPK receive event. -/
structure RecvdOPKEvent where
  bCorr : Bool  -- Receiver corrupted at `recvOPK` time (KCI when `true`)
  a0    : Bytes -- Claimed sender identity public key
  b0    : Bytes -- Receiver identity public key
  sb    : Bytes -- Receiver signed EC pre-key
  ob    : Bytes -- Receiver one-time EC pre-key
  a1    : Bytes -- Sender ephemeral public key
  pk1   : Bytes -- Receiver Kyber-1024 pre-key
  ct    : Bytes -- Kyber-1024 ciphertext
  m     : Bytes -- Decrypted plaintext
  deriving DecidableEq, Repr

/-- Recorded honest no-OPK receive event. -/
structure RecvdNoOPKEvent where
  bCorr : Bool
  a0    : Bytes
  b0    : Bytes
  sb    : Bytes
  a1    : Bytes
  pk1   : Bytes
  ct    : Bytes
  m     : Bytes
  deriving DecidableEq, Repr

/-- Correspondence predicate between a `RecvdOPKEvent` and an unconsumed `SentOPKEvent`: compares
    EC keys up to cofactor (`pow8`), requires exact `sb` equality unless the receiver is corrupted
    (`bCorr`), and compares fixed-length `pk1`, `ct`, and `m` by byte equality. -/
def matchSentOPK (P : Primitives) (r : RecvdOPKEvent) (s : SentOPKEvent) : Bool :=
  !s.matched &&
  P.pow8 r.a0 == P.pow8 s.a0 &&
  P.pow8 r.b0 == P.pow8 s.b0 &&
  P.pow8 r.ob == P.pow8 s.ob &&
  P.pow8 r.a1 == P.pow8 s.a1 &&
  P.pow8 r.sb == P.pow8 s.sb &&
  (r.bCorr || r.sb == s.sb) &&
  r.pk1 == s.pk1 &&
  r.ct == s.ct &&
  r.m == s.m

/-- No-OPK counterpart of `matchSentOPK` (injective via `(pqspkId, spkId, ekAPk)` replay
    deduplication on receive). -/
def matchSentNoOPK (P : Primitives) (r : RecvdNoOPKEvent) (s : SentNoOPKEvent) : Bool :=
  !s.matched &&
  P.pow8 r.a0 == P.pow8 s.a0 &&
  P.pow8 r.b0 == P.pow8 s.b0 &&
  P.pow8 r.a1 == P.pow8 s.a1 &&
  P.pow8 r.sb == P.pow8 s.sb &&
  (r.bCorr || r.sb == s.sb) &&
  r.pk1 == s.pk1 &&
  r.ct == s.ct &&
  r.m == s.m

/-- Recorded initiator session metadata in `AuthState`. -/
structure AuthInitiatorEntry (S : Setup) where
  sid         : SessionId S
  peerIkPk    : Bytes
  peerSpkPk   : Bytes
  peerOpkPk?  : Option Bytes
  peerPqspkPk : Bytes
  spkHonest   : Bool
  opkHonest   : Bool
  pqspkHonest : Bool
  ekASk       : Bytes
  ephASk      : Bytes
  fresh       : Bool
  challenged  : Bool
  deriving DecidableEq, Repr

/-- Post-game confidentiality freshness for a challenged initiator session: the peer was an
    uncorrupted honest principal at send time (`s.fresh`), and at game end either `useRo = true`
    and the peer identity key remains uncorrupted or one of `(spk, opk, pqspk)` was honestly
    generated, or `useRo = false` and `pqspk` was honestly generated. -/
def authInitCorruptionClause {S : Setup} (P : Primitives) (useRo : Bool)
    (principals : List (Nat × PrincipalEntry)) (s : AuthInitiatorEntry S) : Bool :=
  s.fresh &&
  (if useRo then
     (isHonestUncorruptedPeer P principals s.peerIkPk).isSome ||
     s.spkHonest || s.opkHonest || s.pqspkHonest
   else
     s.pqspkHonest)

/-- Maximum application-message length (bytes) of `sendOPK` / `sendNoOPK` messages `m0`, `m1` in
the `Auth` statement. -/
def authMaxMsgLen : ℕ+ := 4096

/-- Maximum length (bytes) of the first-message wire fields `pqRatchetMsg` and `aeadCt` and of the
decrypted plaintext in the `Auth` statement; covers `authMaxMsgLen` plus AEAD expansion. The
step-cost budgets in `Pqxdh/Security/BoundsNative.lean` scale with it. -/
def authMaxWireLen : ℕ+ := 8192

/-- Nominal byte width of the first-message associated data `firstMsgAD`: 126 bytes of fixed and
varint framing fields (`encodeEC` keys 33 bytes each, `0x44`, field 1 with a 10-byte varint slot,
`0x10 0x00 0x18 0x00`, field-5 key byte and 10-byte varint slot) plus `authMaxWireLen` bytes of
`pqRatchetMsg`. -/
def authMaxAdLen : ℕ+ := 126 + authMaxWireLen

/-- Adversary oracle queries in the `Auth` game: principal and pre-key management, left-or-right
    sends (`sendOPK`, `sendNoOPK`), responder receives (`recvOPK`, `recvNoOPK`), random-oracle
    queries (`roQuery`, `roRootQuery`), HNDL secret reveal (`revealDhSecrets`), and KOSK key
    registration (`registerKey`, DEV-PQ15). -/
inductive AuthQuery (S : Setup) where
  | initPrin        (u : Fin S.N_id)
  | corruptIK       (u : Fin S.N_id)
  | genSPK          (u : Fin S.N_id) (j : Fin S.N_recv)
  | genOPK          (u : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk)
  | sendOPK         (u : Fin S.N_id) (i : Fin S.N_send_opk) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
  | sendNoOPK       (u : Fin S.N_id) (i : Fin S.N_send_no_opk) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
  | recvOPK         (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (msg : PreKeyMsg)
  | recvNoOPK       (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk) (msg : PreKeyMsg)
  | roQuery         (secrets : Bytes)
  | roRootQuery     (rk dh : Bytes)
  | revealDhSecrets
  | registerKey     (sk : Bytes) -- KOSK registration (DEV-PQ15)
  deriving DecidableEq, Repr

/-- Oracle responses in the `Auth` game. -/
inductive AuthResponse where
  | noneResp
  | initPrinResp    (ikAPk ikSignPk : Bytes)
  | pkResp          (pk : Bytes)
  | corrResp        (ikSk sigSk : Bytes)
  | bundleResp      (bundle : PreKeyBundleInput)
  | sendFreshResp   (msg : PreKeyMsg)
  | sendUnfreshResp (drKey : DRKey) (rk1 ck1_1 : Bytes) (msg : PreKeyMsg)
  | recvHonestResp
  | recvUnfreshResp (drKey : DRKey) (rk1 ck1_1 pt : Bytes)
  | drKeyResp       (drKey : DRKey)
  | rootKdfResp     (rk1 ck1_0 : Bytes)
  | dhSecretsResp   (ikDhSks spkSks opkSks ekSks : List Bytes)
  deriving DecidableEq, Repr

/-- Oracle signature for `AuthQuery S`, returning `AuthResponse` for every query. -/
@[reducible] def authSpec (S : Setup) : OracleSpec (AuthQuery S) :=
  fun _ => AuthResponse

/-- Adversary against the `Auth` game at setup `S`. -/
structure AuthAdversary (S : Setup) where
  run : OracleComp (unifSpec + authSpec S) Bool

/-- Mutable state of the `Auth` game. -/
structure AuthState (S : Setup) where
  secb             : Bool
  hasWonAuth       : Bool
  principals       : List (Nat × PrincipalEntry)
  spkBundles       : List ((Nat × Nat) × SpkBundleEntry)
  opkEntries       : List ((Nat × Nat × Nat) × OpkEntry)
  sessions         : List (AuthInitiatorEntry S)
  usedSendSessions : List (SessionId S)
  usedRecvOPK      : List (Nat × Nat × Nat)
  usedRecvNoOPK    : List (Nat × Nat × Nat)
  seenKyberBaseKeys : List (Nat × KeyId × KeyId × Bytes)
  sentOPKEvents    : List SentOPKEvent
  sentNoOPKEvents  : List SentNoOPKEvent
  recvdOPKEvents   : List RecvdOPKEvent
  recvdNoOPKEvents : List RecvdNoOPKEvent
  roCache          : List (Bytes × DRKey)
  rootRoCache      : List ((Bytes × Bytes) × (Bytes × Bytes))
  advKeys          : List (Bytes × Bytes) := [] -- KOSK-registered `(sk, pk)` pairs

/-- Initial empty `AuthState S` with challenge bit `secb`. -/
def AuthState.empty (S : Setup) (secb : Bool) : AuthState S :=
  { secb             := secb
    hasWonAuth       := false
    principals       := []
    spkBundles       := []
    opkEntries       := []
    sessions         := []
    usedSendSessions := []
    usedRecvOPK      := []
    usedRecvNoOPK    := []
    seenKyberBaseKeys := []
    sentOPKEvents    := []
    sentNoOPKEvents  := []
    recvdOPKEvents   := []
    recvdNoOPKEvents := []
    roCache          := []
    rootRoCache      := []
    advKeys          := [] }

end SignalPqxdh
