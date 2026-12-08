/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalPqxdh.Model
public import VCVio.OracleComp.Constructions.SampleableType.Basic
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic

/-!
# PQXDH Game Sampling, Replication Bounds, Principals, and KOSK State

**Trusted: definitions used by the statement.** Part 1 of `Pqxdh/Game.lean`: uniform byte samplers, `Setup`, `SessionId`, principal/bundle/pre-key records, and KOSK registration (`DEV-PQ15`).
-/

@[expose] public section

set_option autoImplicit false

namespace SignalPqxdh

/-- 32-bit unsigned identifier for signed pre-keys, Kyber pre-keys, and one-time pre-keys. -/
abbrev KeyId := UInt32

open OracleComp OracleSpec ENNReal

/-! ## Uniform byte sampling -/

/-- Little-endian 32-byte encoding of `w`. -/
def word256ToBytes (w : BitVec 256) : Bytes :=
  List.ofFn (fun (i : Fin 32) => UInt8.ofNat ((w.toNat >>> (8 * i.val)) % 256))

/-- Little-endian 16-byte encoding of `w`. -/
def word128ToBytes (w : BitVec 128) : Bytes :=
  List.ofFn (fun (i : Fin 16) => UInt8.ofNat ((w.toNat >>> (8 * i.val)) % 256))

/-- Samples 32 uniform random bytes (`BitVec 256` encoded little-endian). -/
def sampleBytes32 : ProbComp Bytes :=
  word256ToBytes <$> ($ᵗ BitVec 256)

/-- Samples a uniform 32-byte X25519 / XEdDSA secret scalar. -/
def sampleScalar32 : ProbComp Bytes :=
  sampleBytes32

/-- Samples 32 uniform random coin bytes (e.g., for XEdDSA signing or KEM encapsulation). -/
def sampleCoins32 : ProbComp Bytes :=
  sampleBytes32

/-- Samples 64 uniform random bytes (two independent 32-byte draws, e.g., Kyber keygen seed). -/
def sampleRandom64 : ProbComp Bytes := do
  let b1 ← sampleBytes32
  let b2 ← sampleBytes32
  return (b1 ++ b2)

/-- Samples a uniform 96-byte `DRKey` (`rootKey`, `chainKey`, `pqrKey`). -/
def sampleDRKey96 : ProbComp DRKey := do
  let rk ← sampleBytes32
  let ck ← sampleBytes32
  let pk ← sampleBytes32
  return { rootKey := rk, chainKey := ck, pqrKey := pk }

/-- Samples uniform 80-byte `MessageKeys` (32-byte `cipherKey`, 32-byte `macKey`, 16-byte `iv`). -/
def sampleMessageKeys80 : ProbComp MessageKeys := do
  let ck ← sampleBytes32
  let mk ← sampleBytes32
  let iv ← word128ToBytes <$> ($ᵗ BitVec 128)
  return { cipherKey := ck, macKey := mk, iv := iv }

/-- Generates a fresh KEM keypair `(pk, sk)` by running `P.kemKeyGen` on 64 uniform seed bytes. -/
def sampleKemKeyGen (P : Primitives) : ProbComp (Bytes × Bytes) := do
  let seed ← sampleRandom64
  return P.kemKeyGen seed

/-! ## Replication bounds and session identifiers -/

/-- Multi-user, multi-session replication bounds on principals, pre-key bundles, one-time
pre-keys, and sessions (`PQXDH.m4.ocv`). -/
structure Setup where
  /-- Max honest principals (`initPrin`). -/
  N_id          : Nat
  /-- Max SPK + PQSPK bundles per principal (`genSPK`). -/
  N_recv        : Nat
  /-- Max OPKs / `recvOPK` sessions per bundle (`genOPK`). -/
  N_opk         : Nat
  /-- Max `recvNoOPK` sessions per bundle. -/
  N_no_opk      : Nat
  /-- Max initiator With-OPK sessions per principal. -/
  N_send_opk    : Nat
  /-- Max initiator No-OPK sessions per principal. -/
  N_send_no_opk : Nat
  deriving DecidableEq, Repr

namespace Setup

/-- Total SPK + PQSPK bundle slots across all principals (`N_id * N_recv`). -/
def N_spk_tot (S : Setup) : Nat := S.N_id * S.N_recv

/-- Total one-time pre-key / `recvOPK` session slots (`N_spk_tot * N_opk`). -/
def N_opk_tot (S : Setup) : Nat := S.N_spk_tot * S.N_opk

/-- Total `recvNoOPK` responder session slots (`N_spk_tot * N_no_opk`). -/
def N_no_opk_tot (S : Setup) : Nat := S.N_spk_tot * S.N_no_opk

/-- Total responder session slots (`N_opk_tot + N_no_opk_tot`). -/
def N_recv_tot (S : Setup) : Nat := S.N_opk_tot + S.N_no_opk_tot

/-- Total With-OPK initiator session slots (`N_id * N_send_opk`). -/
def N_send_opk_tot (S : Setup) : Nat := S.N_id * S.N_send_opk

/-- Total No-OPK initiator session slots (`N_id * N_send_no_opk`). -/
def N_send_no_opk_tot (S : Setup) : Nat := S.N_id * S.N_send_no_opk

/-- Total initiator session slots (`N_send_opk_tot + N_send_no_opk_tot`). -/
def N_send_tot (S : Setup) : Nat := S.N_send_opk_tot + S.N_send_no_opk_tot

/-- Total initiator plus responder session slots (`N_send_tot + N_recv_tot`). -/
def N_sess_tot (S : Setup) : Nat := S.N_send_tot + S.N_recv_tot

/-- Total honestly generated X25519 keypairs across the game. -/
def N_dh (S : Setup) : Nat := S.N_id + S.N_spk_tot + S.N_opk_tot + S.N_send_tot

end Setup

/-- Session slot identifier for initiator (`sendOPK`, `sendNoOPK`) and responder (`recvOPK`,
`recvNoOPK`) sessions. -/
inductive SessionId (S : Setup) where
  | sendOPK   (u : Fin S.N_id) (i : Fin S.N_send_opk)
  | sendNoOPK (u : Fin S.N_id) (i : Fin S.N_send_no_opk)
  | recvOPK   (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk)
  | recvNoOPK (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk)
  deriving DecidableEq, Repr

/-! ## Principal, bundle, and pre-key state -/

/-- State of an initialized honest principal `u : Fin S.N_id`. The one-key headline games set
`secIKAsign := secIKA0` and `ikSignPk := ikAPk` from a single scalar; the fields remain separate so
the standalone two-key game can share `pqxdhKeyIndImpl`. -/
structure PrincipalEntry where
  /-- 32-byte X25519 identity secret scalar. -/
  secIKA0    : Bytes
  /-- 32-byte wire identity public key. -/
  ikAPk      : Bytes
  /-- 32-byte XEdDSA signing secret scalar. -/
  secIKAsign : Bytes
  /-- 32-byte XEdDSA verification public key. -/
  ikSignPk   : Bytes
  /-- `true` iff `corruptIK u` has been called. -/
  corrupted  : Bool
  deriving DecidableEq, Repr

/-- Honestly generated signed EC pre-key and Kyber-1024 pre-key bundle `(u, j)`. -/
structure SpkBundleEntry where
  /-- 32-byte `SPK_B.sk`. -/
  spkSk    : Bytes
  /-- 32-byte `SPK_B.pk`. -/
  spkPk    : Bytes
  /-- 64-byte XEdDSA signature over `encodeEC spkPk`. -/
  spkSig   : Bytes
  /-- 3168-byte `PQSPK_B.sk`. -/
  pqspkSk  : Bytes
  /-- 1568-byte `PQSPK_B.pk`. -/
  pqspkPk  : Bytes
  /-- 64-byte XEdDSA signature over `encodeKEM pqspkPk`. -/
  pqspkSig : Bytes
  /-- `true` once `revealSpkSk u j` has been queried. -/
  revealed : Bool := false
  deriving DecidableEq, Repr

/-- Honestly generated one-time EC pre-key `(u, j, o)`. -/
structure OpkEntry where
  /-- 32-byte `OPK_B.sk`. -/
  opkSk    : Bytes
  /-- 32-byte `OPK_B.pk`. -/
  opkPk    : Bytes
  /-- `true` once consumed by `acceptOPK`. -/
  consumed : Bool
  deriving DecidableEq, Repr

/-- First honest principal whose `ikAPk` matches `ikB` modulo the cofactor projection `pow8`. -/
def findHonestPrincipal (P : Primitives) (principals : List (Nat × PrincipalEntry))
    (ikB : Bytes) : Option (Nat × PrincipalEntry) :=
  principals.find? (fun (_, entry) => P.pow8 ikB == P.pow8 entry.ikAPk)

/-- XEdDSA verification key for `ikB`: `entry.ikSignPk` if `ikB` belongs to an honest principal,
and `ikB` otherwise. -/
def resolveSigPk (P : Primitives) (principals : List (Nat × PrincipalEntry)) (ikB : Bytes) : Bytes :=
  match findHonestPrincipal P principals ikB with
  | some (_, entry) => entry.ikSignPk
  | none            => ikB

/-- Index of the honest principal matching `ikB` if currently uncorrupted, or `none`. -/
def isHonestUncorruptedPeer (P : Primitives) (principals : List (Nat × PrincipalEntry))
    (ikB : Bytes) : Option Nat :=
  match findHonestPrincipal P principals ikB with
  | some (k, entry) => if !entry.corrupted then some k else none
  | none            => none

/-- Whether `(spkB, opkB?, pqspkB)` in `bundle` were honestly generated by the principal owning
`bundle.ikB` (with EC keys compared modulo `pow8`). -/
def checkBundleProvenance (P : Primitives)
    (principals : List (Nat × PrincipalEntry))
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (opkEntries : List ((Nat × Nat × Nat) × OpkEntry))
    (bundle : PreKeyBundleInput) : Bool × Bool × Bool :=
  match findHonestPrincipal P principals bundle.ikB with
  | none => (false, false, false)
  | some (k, _) =>
    let spkHon := spkBundles.any (fun ((u, _), b) =>
      u == k && P.pow8 b.spkPk == P.pow8 bundle.spkB)
    let pqspkHon := spkBundles.any (fun ((u, _), b) =>
      u == k && b.pqspkPk == bundle.pqspkB)
    let opkHon :=
      match bundle.opkB? with
      | none => false
      | some (_, opkPk) =>
        opkEntries.any (fun ((u, _, _), e) =>
          u == k && P.pow8 e.opkPk == P.pow8 opkPk)
    (spkHon, opkHon, pqspkHon)

/-! ### Known-secret-key (KOSK) registration (DEV-PQ15)

Every X25519 public key supplied to an honest session in an identity, signed-pre-key, or
one-time-pre-key position must either be a game-generated key of the same role or be registered
with its 32-byte secret scalar via `registerKey sk` (all comparisons modulo `pow8`; `ekAPk` and
`pqspkB` are unrestricted). Without KOSK, adversarial keys with unknown discrete logs induce a
4-point DH relation on `DH1` that a 3-point GapDH oracle cannot test. Registration weakens the
model by disallowing unregistered unknown-secret public keys, while remaining pure bookkeeping that
does not mark keys honest or affect freshness or partnering. -/

/-- Returns `true` iff `pk` matches an adversary-registered KOSK key modulo `pow8`. -/
def isAdvRegistered (P : Primitives) (advKeys : List (Bytes × Bytes)) (pk : Bytes) : Bool :=
  advKeys.any (fun (_, pk') => P.pow8 pk == P.pow8 pk')

/-- Returns `true` iff `pk` matches an honest principal's identity key modulo `pow8`. -/
def isGameIdKey (P : Primitives) (principals : List (Nat × PrincipalEntry)) (pk : Bytes) : Bool :=
  (findHonestPrincipal P principals pk).isSome

/-- Returns `true` iff `pk` matches an honest signed pre-key `spkPk` modulo `pow8`. -/
def isGameSpk (P : Primitives) (spkBundles : List ((Nat × Nat) × SpkBundleEntry)) (pk : Bytes) :
    Bool :=
  spkBundles.any (fun (_, b) => P.pow8 b.spkPk == P.pow8 pk)

/-- Returns `true` iff `pk` matches an honest one-time pre-key `opkPk` modulo `pow8`. -/
def isGameOpk (P : Primitives) (opkEntries : List ((Nat × Nat × Nat) × OpkEntry)) (pk : Bytes) :
    Bool :=
  opkEntries.any (fun (_, e) => P.pow8 e.opkPk == P.pow8 pk)

/-- Role-strict KOSK check on an initiator's peer bundle (`ikB`, `spkB`, and `opkB?` modulo
`pow8`). -/
def koskBundleOk (P : Primitives) (principals : List (Nat × PrincipalEntry))
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (opkEntries : List ((Nat × Nat × Nat) × OpkEntry))
    (advKeys : List (Bytes × Bytes)) (bundle : PreKeyBundleInput) : Bool :=
  (isGameIdKey P principals bundle.ikB || isAdvRegistered P advKeys bundle.ikB) &&
  (isGameSpk P spkBundles bundle.spkB || isAdvRegistered P advKeys bundle.spkB) &&
  (match bundle.opkB? with
   | none => true
   | some (_, opkPk) => isGameOpk P opkEntries opkPk || isAdvRegistered P advKeys opkPk)

/-- Role-strict KOSK check on a responder's claimed sender identity key `ikAPk`. -/
def koskSenderOk (P : Primitives) (principals : List (Nat × PrincipalEntry))
    (advKeys : List (Bytes × Bytes)) (ikAPk : Bytes) : Bool :=
  isGameIdKey P principals ikAPk || isAdvRegistered P advKeys ikAPk

/-- Register a 32-byte adversarial secret scalar `sk` as `(P.x25519Base sk, (sk, pk) :: advKeys)`. -/
def registerAdvKey (P : Primitives) (advKeys : List (Bytes × Bytes)) (sk : Bytes) :
    Option (Bytes × List (Bytes × Bytes)) :=
  if sk.length != 32 then none
  else
    let pk := P.x25519Base sk
    some (pk, (sk, pk) :: advKeys)

/-- Evaluate the 96-byte handshake KDF via the lazy caching random oracle `roCache` when
`useRo = true` (DEV-PQ14) or via `P.hkdfDerive96` when `useRo = false`. -/
def evalHkdfOrRo (useRo : Bool) (P : Primitives) (roCache : List (Bytes × DRKey))
    (secrets : Bytes) : ProbComp (DRKey × List (Bytes × DRKey)) := do
  if !useRo then
    return (P.hkdfDerive96 secrets, roCache)
  else
    match roCache.find? (fun (s, _) => s == secrets) with
    | some (_, dk) => return (dk, roCache)
    | none =>
      let dk ← sampleDRKey96
      return (dk, (secrets, dk) :: roCache)

/-- Insert `(k, pqspkId, spkId, ekAPk)` into Bob's seen-base-key set if absent; the `Bool` result
is `true` iff the tuple is fresh. -/
def checkAndMarkKyberBaseKeySeen (usedTriples : List (Nat × KeyId × KeyId × Bytes))
    (k : Nat) (pqspkId spkId : KeyId) (ekAPk : Bytes) :
    Bool × List (Nat × KeyId × KeyId × Bytes) :=
  let entry := (k, pqspkId, spkId, ekAPk)
  if usedTriples.contains entry then
    (false, usedTriples)
  else
    (true, entry :: usedTriples)

end SignalPqxdh
