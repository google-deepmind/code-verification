/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Specifications.Refinement.CliAddresses
public import Symbolic.Specifications.Refinement.Concretization
public import Symbolic.Specifications.Refinement.ModelTraces
public import Symbolic.Specifications.Concrete.SessionRecord

/-!
# CLI `keygen` Coin-Tape Layout and Multi-Key Model Setup

**Trusted in part.** Part 1 of `Symbolic/Specifications/Refinement/Statement.lean`: exact `libsignal-cli keygen` coin-tape layout (`452 + 352 * n` B) and multi-key symbolic setup (`setupActN`, `KeygenSetup`).
-/

public section

set_option autoImplicit false

namespace DY.Libsignal.Composed.Refinement.Keygen

open DY DY.Comparse
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (RunEvent EnvEvent)
open DY.Libsignal.Rust (RecordRec recordBytes KeyInRecord EligibleForSessionPromotion)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open DY.Libsignal.Refinement (slice x25519PublicKeySymbol ExternCryptoLawsHold)
open DY.Libsignal.PQXDH (PQXDHEvent HandshakeKeys pqxdhKdf pqxdhIkm agree errToOption serializedIk)
open DY.Libsignal.PQXDH.Refinement (
  PreKeyFields parsePreKeyWire preKeyWire preKeySpqrIndex decodeLe32
  bundleBlob parseBundleFiles preKeyBundleByteLength
  kyberEncapsSymbol kyberDecapsSymbol X25519TorsionShiftsRejected
)
open DY.Libsignal.TripleRatchet (
  messageVersion findRecvChain recvHalfStep consumeMessageKey skippedSeeds
  computeMac RecvChain createChain TRState TRSignalMsg parseTrSignalMsg trMsgKeys
)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.Composed.Refinement (
  Step StepClass VisEventKind VisByteLayout VisEntry
  OpaqueSymbolSemantics Ghost ConcretizedTerm clamp gamma gamma'
  randTerm newIndices newRandoms ecKey kyberKey pubBytes
  stepView runSteps StepsWF
)
open DY.Libsignal.Composed.Refinement.Cli (
  DirectorySnapshot emptyDir emptyDirs ValidCliAddress ValidAddressPair
  addrOfPair peerOfPair peerNameOfPair sessionPathOfPair serializeAddresses
)
open CryptoVerification.SignalSession (
  Address Cmd Inputs Outcome CliRun filesOf le32 stdioPaths partyDirs bundleDir coinsFile
  identityFile oneTimePreKeyFile oneTimeKyberPreKeyFile
)

/-! ## 1. Exact `keygen` Coin-Tape Layout (`452 + 352 * n` B) -/

/-- Exact CSPRNG byte consumption of `libsignal-cli keygen <addr> <n>`:
`32 (IK) + 4 (regId) + 32 (SPK) + 64 (SPK sig) + 256 (LR-Kyber stride-4) + 64 (LR-Kyber sig) = 452`
plus `32 (OPK) + 256 (OT-Kyber stride-4) + 64 (OT-Kyber sig) = 352` per `k < n`. -/
@[expose] def keygenCoinsLen (n : Nat) : Nat := 452 + 352 * n

/-- Extract `k` bytes sampled via `rand 0.9.5` `StandardUniform` for `[u8; k]` (byte `0` of each
4-byte little-endian `Coins::next_u32` draw starting at `off`). -/
@[expose] def stride4Bytes (coins : HwBytes) (off k : Nat) : HwBytes :=
  (List.range k).map fun j => (coins[off + 4 * j]?).getD 0#8

/-- Clamped 32-byte identity private key generated from `coins[0..32)`. -/
@[expose] def keygenIkSec (coins : HwBytes) : HwBytes := clamp (slice coins 0 32)

/-- 32-bit little-endian registration ID generated from `coins[32..36)`. -/
@[expose] def keygenRegId (coins : HwBytes) : BitVec 32 := decodeLe32 (slice coins 32 4)

/-- Clamped 32-byte signed pre-key (`id = 1`) private key generated from `coins[36..68)`. -/
@[expose] def keygenSpkSec (coins : HwBytes) : HwBytes := clamp (slice coins 36 32)

/-- 64-byte XEdDSA signing randomizer for signed pre-key `id = 1` (`coins[68..132)`). -/
@[expose] def keygenSpkNonce (coins : HwBytes) : HwBytes := slice coins 68 64

/-- 64-byte Round-3 Kyber-1024 seed for last-resort pre-key `id = 1` (`coins[132..388)` stride 4). -/
@[expose] def keygenLrKyberSeed (coins : HwBytes) : HwBytes := stride4Bytes coins 132 64

/-- 64-byte XEdDSA signing randomizer for last-resort Kyber pre-key `id = 1` (`coins[388..452)`). -/
@[expose] def keygenLrKyberNonce (coins : HwBytes) : HwBytes := slice coins 388 64

/-- Clamped 32-byte one-time pre-key (`id = k + 1`) private key (`coins[452 + 352*k .. +32)`). -/
@[expose] def keygenOpkSec (coins : HwBytes) (k : Nat) : HwBytes :=
  clamp (slice coins (452 + 352 * k) 32)

/-- 64-byte Round-3 Kyber-1024 seed for one-time Kyber pre-key `id = k + 2`. -/
@[expose] def keygenOtKyberSeed (coins : HwBytes) (k : Nat) : HwBytes :=
  stride4Bytes coins (452 + 352 * k + 32) 64

/-- 64-byte XEdDSA signing randomizer for one-time Kyber pre-key `id = k + 2`. -/
@[expose] def keygenOtKyberNonce (coins : HwBytes) (k : Nat) : HwBytes :=
  slice coins (452 + 352 * k + 288) 64

/-- Lookup the 64-byte Kyber seed for pre-key ID `kpkId` (`1` = last-resort, `2..=n+1` = one-time). -/
@[expose] def keygenKyberSeed? (coins : HwBytes) (n : Nat) (kpkId : BitVec 32) : Option HwBytes :=
  if kpkId = 1#32 then some (keygenLrKyberSeed coins)
  else if 2 ≤ kpkId.toNat ∧ kpkId.toNat ≤ n + 1 then
    some (keygenOtKyberSeed coins (kpkId.toNat - 2))
  else none

/-- Lookup the clamped 32-byte one-time pre-key secret for `opkId ∈ 1..=n`. -/
@[expose] def keygenOpkSec? (coins : HwBytes) (n : Nat) (opkId : BitVec 32) : Option HwBytes :=
  if 1 ≤ opkId.toNat ∧ opkId.toNat ≤ n then
    some (keygenOpkSec coins (opkId.toNat - 1))
  else none

/-- All clamped 32-byte X25519 secrets drawn by one party's `keygen <addr> <n>`. -/
@[expose] def partyCoins32 (coins : HwBytes) (n : Nat) : List HwBytes :=
  [keygenIkSec coins, keygenSpkSec coins] ++ (List.range n).map (keygenOpkSec coins)

/-- All 64-byte signing nonces and Kyber seeds drawn by one party's `keygen <addr> <n>`. -/
@[expose] def partyCoins64 (coins : HwBytes) (n : Nat) : List HwBytes :=
  [keygenSpkNonce coins, keygenLrKyberSeed coins, keygenLrKyberNonce coins] ++
    (List.range n).flatMap fun k => [keygenOtKyberSeed coins k, keygenOtKyberNonce coins k]

/-- All 64-byte Kyber seeds (`1` last-resort + `n` one-time) drawn by one party's `keygen`. -/
@[expose] def partyKemSeeds (coins : HwBytes) (n : Nat) : List HwBytes :=
  keygenLrKyberSeed coins :: (List.range n).map (keygenOtKyberSeed coins)

/-! ## 2. Multi-Key Model Setup (`setupActN` and `KeygenSetup`) -/

/-- Provision `n` pairs `(oneTimePrekey, pqPrekey)` for participant `p` with identity handle `hId`.
Recurses first on `n` so pair `k < n` is appended at offset `+ 10 * k` (4 entries for
`genOneTimePrekey`, 6 entries for `genPQPrekey`). -/
@[expose] def genPrekeyPairs (p : Participant) (hId : Nat) : Nat → Traceful Unit
  | 0 => pure ()
  | n + 1 => do
    genPrekeyPairs p hId n
    let _ ← DY.Libsignal.PQXDH.genOneTimePrekey p
    let _ ← DY.Libsignal.PQXDH.genPQPrekey p hId
    pure ()

/-- Provision Alice and Bob identities plus Bob's signed pre-key, last-resort Kyber pre-key, `nB`
one-time `(OPK, OT-Kyber)` pairs, and Alice's signed pre-key, last-resort Kyber pre-key, and `nA`
one-time pairs. Bob's base keys occupy trace indices `0..21` identically to `setupAct`, and Bob's
first OPK (`k = 0`) occupies index `22` identically to `setupAct` with `withOpk = true`. -/
@[expose] def setupActN (a b : Participant) (nA nB : Nat) : Traceful Unit := do
  let hA ← DY.Libsignal.PQXDH.registerIdentity a
  let hB ← DY.Libsignal.PQXDH.registerIdentity b
  let _ ← DY.Libsignal.PQXDH.genSignedPrekey b hB
  let _ ← DY.Libsignal.PQXDH.genPQPrekey b hB
  genPrekeyPairs b hB nB
  let _ ← DY.Libsignal.PQXDH.genSignedPrekey a hA
  let _ ← DY.Libsignal.PQXDH.genPQPrekey a hA
  genPrekeyPairs a hA nA

/-- Parameters of a directory-opaque two-party `keygen` session: distinct participants, arbitrary
valid ACI addresses (`DeviceId ∈ 1..=127`), pre-key counts `0 ≤ nA, nB ≤ 100`, and raw CSPRNG
coin tapes for Alice and Bob. Contains zero pre-provisioned keys, signatures, or codecs. -/
structure KeygenSetup where
  alice : Participant
  bob : Participant
  aliceAddr : Address
  bobAddr : Address
  nA : Nat
  nB : Nat
  coinsA : HwBytes
  coinsB : HwBytes

/-- Well-formedness of `KeygenSetup`: distinct participants, valid distinct-account ACI address
pair, `0 ≤ nA, nB ≤ 100`, and exact coin-tape lengths `452 + 352 * n`. -/
@[expose] def KeygenSetupWF (ks : KeygenSetup) : Prop :=
  ks.alice ≠ ks.bob ∧
  ValidAddressPair ks.aliceAddr ks.bobAddr ∧
  ks.nA ≤ 100 ∧
  ks.nB ≤ 100 ∧
  ks.coinsA.length = keygenCoinsLen ks.nA ∧
  ks.coinsB.length = keygenCoinsLen ks.nB

/-- Initial composed-model trace produced by `setupActN` on `Trace.nil`. -/
@[expose] def setupTraceN (ks : KeygenSetup) : ExecTrace :=
  ((setupActN ks.alice ks.bob ks.nA ks.nB).run Trace.nil).2.val

/-- `(timestamp, length)` entries of all `Random` draws in `setupTraceN ks`. -/
@[expose] def setupRandomsAtN (ks : KeygenSetup) : List (Nat × Nat) :=
  (newIndices Trace.nil (setupTraceN ks)).filterMap fun i =>
    ((setupTraceN ks).at? i : Option DY.Random.ExecEntryT).map fun e => (i, e.length)

/-- All `Random` terms drawn in `setupTraceN ks`. -/
@[expose] def setupRandomsN (ks : KeygenSetup) : List DY.Bytes :=
  (newRandoms Trace.nil (setupTraceN ks)).map (·.1)

/-- All public setup messages published in `setupTraceN ks`. -/
@[expose] def setupSentN (ks : KeygenSetup) : List DY.Bytes :=
  (newIndices Trace.nil (setupTraceN ks)).filterMap fun i => (setupTraceN ks).getMessageSentAt i

/-- Deterministic concrete bytes for each `(ts, sz)` random draw in `setupTraceN ks`, extracted
directly from `ks.coinsA` and `ks.coinsB` (with RFC 7748 clamping on X25519 keys). -/
@[expose] def KeygenSetup.fresh (ks : KeygenSetup) (ts _sz : Nat) : HwBytes :=
  let baseA := 22 + 10 * ks.nB
  if ts = 0 then keygenIkSec ks.coinsA
  else if ts = 5 then keygenIkSec ks.coinsB
  else if ts = 10 then keygenSpkSec ks.coinsB
  else if ts = 11 then keygenSpkNonce ks.coinsB
  else if ts = 16 then keygenLrKyberSeed ks.coinsB
  else if ts = 17 then keygenLrKyberNonce ks.coinsB
  else if ts < baseA then
    let off := ts - 22
    let k := off / 10
    let r := off % 10
    if r = 0 then keygenOpkSec ks.coinsB k
    else if r = 4 then keygenOtKyberSeed ks.coinsB k
    else if r = 5 then keygenOtKyberNonce ks.coinsB k
    else []
  else if ts = baseA then keygenSpkSec ks.coinsA
  else if ts = baseA + 1 then keygenSpkNonce ks.coinsA
  else if ts = baseA + 6 then keygenLrKyberSeed ks.coinsA
  else if ts = baseA + 7 then keygenLrKyberNonce ks.coinsA
  else
    let off := ts - (baseA + 12)
    let k := off / 10
    let r := off % 10
    if r = 0 then keygenOpkSec ks.coinsA k
    else if r = 4 then keygenOtKyberSeed ks.coinsA k
    else if r = 5 then keygenOtKyberNonce ks.coinsA k
    else []

/-- Symbolic seed term for Bob's Kyber pre-key `kpkId` (`1` = last-resort at timestamp 16;
`k + 2` = one-time at timestamp `26 + 10 * k`). -/
@[expose] def bobPqskTerm? (ks : KeygenSetup) (kpkId : BitVec 32) : Option DY.Bytes :=
  if kpkId = 1#32 then some (randTerm 16 64)
  else if 2 ≤ kpkId.toNat ∧ kpkId.toNat ≤ ks.nB + 1 then
    some (randTerm (26 + 10 * (kpkId.toNat - 2)) 64)
  else none

/-- Symbolic secret term for Bob's one-time pre-key `opkId ∈ 1..=ks.nB` (timestamp `22 + 10 * k`). -/
@[expose] def bobOpkTerm? (ks : KeygenSetup) (opkId : BitVec 32) : Option DY.Bytes :=
  if 1 ≤ opkId.toNat ∧ opkId.toNat ≤ ks.nB then
    some (randTerm (22 + 10 * (opkId.toNat - 1)) 32)
  else none

/-- Trace produced by running `ss` starting from `setupTraceN ks`. -/
@[expose] def runTraceN (ks : KeygenSetup) (ss : List Step) : ExecTrace :=
  runSteps ss (setupTraceN ks)

@[expose] def storedStatesN (ks : KeygenSetup) (tr : ExecTrace) :
    List (PersistentLocalState.LocalState TRState) :=
  (newIndices (setupTraceN ks) tr).filterMap (tr.getLocalStateAt TRState)

/-- Linear consumption of stored session snapshots after `setupTraceN ks`. -/
@[expose] def StepsStateFaithfulN (ks : KeygenSetup) (ss : List Step) : Prop :=
  ∀ (i j : Nat) (si sj : Step) (p : Participant) (k : Nat) (b : Bool), i < j →
    ss[i]? = some si → ss[j]? = some sj →
    si.stateLoad? = some (p, k, true) →
    si.ok (runTraceN ks (ss.take i)) = true →
    sj.stateLoad? = some (p, k, b) → False

/-- Faithful composed-model run starting from `setupTraceN ks`. -/
@[expose] def ModelRunWFN (ks : KeygenSetup) (ss : List Step) : Prop :=
  (setupRandomsN ks).length = 10 + 3 * ks.nA + 3 * ks.nB ∧
  (setupTraceN ks).Reachable DY.Libsignal.Composed.reachability ∧
  StepsWF ss (setupTraceN ks) ∧
  StepsStateFaithfulN ks ss

end DY.Libsignal.Composed.Refinement.Keygen
