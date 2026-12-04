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
public import Symbolic.Specifications.Concrete.SessionRecordDecidable

/-!
# Directory-Opaque CLI `keygen` Refinement and Hardware-Attacker Statement

**Trusted: definitions used by the statement (`STATEMENT_ROOTS`, zero `CryptoGames.*`, zero
`RecordCodecs/Proto.lean`, zero `PqDir.lean`, zero `CliElf.lean`).**

Defines the directory-opaque two-party CLI execution model starting from `emptyDirs`:
1. Exact `libsignal-cli keygen <addr> <n>` (`0 ≤ n ≤ 100`) coin-tape layout (`452 + 352 * n` B,
   including `rand 0.9.5` stride-4 256-byte Kyber-1024 draws and RFC 7748 clamped X25519 keys);
2. Multi-key symbolic setup `setupActN` (`1` last-resort Kyber + `nB` OPKs + `nB` one-time Kyber
   keys for Bob, plus Alice's pre-keys, reusing indices `0..21` identically to `setupAct`);
3. Directory-opaque bootstrap `KeygenBoot` running `Rel` from `emptyDir` for Alice and Bob,
   followed by raw byte-copy out-of-band identity pinning (`pinPeerIdentity`:
   `public/identity-key → identities/<peer>`) and raw bundle assembly (`bundleFromPublic`);
4. Dual-list coin freshness (`CoinsFreshKeygen`: 32-byte clamped `Nodup` ∧ 64-byte `Nodup`),
   multi-Kyber `InvertsGuardedKeygen`, `KeyInDirKeygen`, `bobTrialsKeygen`, and
   `KyberMismatchOnKeygen`;
5. Closed-semantics refinement `CompRefinesCliKeygen` (no `∃ T : SetupSymbolSemantics`).
   Hardware-attacker security queries live in `Symbolic/Specifications/Security/AsmSecure.lean`.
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

/-! ## 3. Directory-Opaque Boot (`KeygenBoot`), OOB Pinning, and Bundle Construction -/

/-- Path equivalence up to `Arm64.normalizePath`. -/
@[expose] def samePath (p q : String) : Bool := Arm64.normalizePath p == Arm64.normalizePath q

/-- Remove `coins` and `bundle/` entries after a CLI invocation. -/
@[expose] def scrubDir (d : DirectorySnapshot) : DirectorySnapshot := fun p =>
  if samePath p coinsFile || (Arm64.normalizePath p).head? == some bundleDir then none else d p

/-- Loader-admissibility and `filesOf` visibility for input file entries. -/
@[expose] def FilesVisibleKg (files : List (String × HwBytes)) : Prop :=
  ∀ f ∈ files, Arm64.normalizePath f.1 ≠ [] ∧
    Arm64.normalizePath f.1 ∉ stdioPaths.map Arm64.normalizePath ∧
    Arm64.hasLeadingSlash f.1 = false ∧ Arm64.hasDotDot f.1 = false ∧
    f.2.length ≤ Arm64.MAX_LFS_FILESIZE

/-- Every bundle entry is a flat `bundle/<name>` path smaller than `2^31` bytes. -/
@[expose] def BundleFilesFlatKg (files : List (String × HwBytes)) : Prop :=
  ∀ f ∈ files, (∃ name, Arm64.normalizePath f.1 = [bundleDir, name]) ∧ f.2.length < 2 ^ 31

/-- Command-line arguments for `keygen <me> <n>`. -/
@[expose] def keygenArgv (me : Address) (n : Nat) : List String :=
  ["keygen", me.text, toString n]

/-- Process `Inputs` for running `keygen <me> <n>` from an empty working directory (`emptyDir`)
with `coins` installed and `partyDirs` present. -/
@[expose] def KeygenInputsFor (me : Address) (n : Nat) (coins : HwBytes) (i : Inputs) : Prop :=
  i.argv = keygenArgv me n ∧
  i.dirs = partyDirs ∧
  i.stdin = [] ∧
  (∀ p, p ∉ stdioPaths → filesOf i.files p = filesOf [(coinsFile, coins)] p) ∧
  FilesVisibleKg i.files

/-- Directory-opaque out-of-band identity pinning (Signal Safety Number verification): copies raw
bytes from `peerDir "public/identity-key"` into `myDir ("identities/" ++ peerName)`. -/
@[expose] def pinPeerIdentity (peerName : String) (peerDir myDir : DirectorySnapshot) :
    DirectorySnapshot :=
  fun path =>
    if samePath path (identityFile peerName) then peerDir "public/identity-key"
    else myDir path

/-- Directory-opaque bundle construction from Bob's `public/` directory (`cli/src/public.rs:10-23`):
raw byte copy of `identity-key`, `registration-id`, `signed-pre-keys/1`, either
`last-resort-kyber-pre-keys/1` (`Sum.inl ()`) or `one-time-kyber-pre-keys/<id>` (`Sum.inr id`),
and optionally `one-time-pre-keys/<id>`. -/
@[expose] def bundleFromPublic (bobDir : DirectorySnapshot)
    (kpkChoice : Sum Unit Nat) (opkChoice : Option Nat) : List (String × HwBytes) :=
  let get (p : String) := (bobDir p).getD []
  let kpkSrc := match kpkChoice with
    | .inl () => "public/last-resort-kyber-pre-keys/1"
    | .inr id => "public/one-time-kyber-pre-keys/" ++ toString id
  [ (bundleDir ++ "/identity-key", get "public/identity-key")
  , (bundleDir ++ "/registration-id", get "public/registration-id")
  , (bundleDir ++ "/signed-pre-key", get "public/signed-pre-keys/1")
  , (bundleDir ++ "/kyber-pre-key", get kpkSrc) ] ++
  match opkChoice with
  | some id => [(bundleDir ++ "/one-time-pre-key", get ("public/one-time-pre-keys/" ++ toString id))]
  | none => []

/-- Valid pre-key selection indices for `bundleFromPublic` given Bob's `nB` one-time pre-keys. -/
@[expose] def ValidBundleChoice (nB : Nat) (kpkChoice : Sum Unit Nat)
    (opkChoice : Option Nat) : Prop :=
  (match kpkChoice with
   | .inl () => True
   | .inr id => 2 ≤ id ∧ id ≤ nB + 1) ∧
  (match opkChoice with
   | none => True
   | some id => 1 ≤ id ∧ id ≤ nB)

/-- Two-party `keygen` bootstrap executing `Rel` from `emptyDir` for Alice and Bob with exit code
`0` and empty `stdout`. -/
structure KeygenBoot (Rel : Inputs → Option Outcome → Prop) (ks : KeygenSetup) where
  inA : Inputs
  inB : Inputs
  rawDirA : DirectorySnapshot
  rawDirB : DirectorySnapshot
  inputsA : KeygenInputsFor ks.aliceAddr ks.nA ks.coinsA inA
  inputsB : KeygenInputsFor ks.bobAddr ks.nB ks.coinsB inB
  runA : Rel inA (some (.exited 0 [] rawDirA))
  runB : Rel inB (some (.exited 0 [] rawDirB))

/-- Initial two-party directories obtained from `KeygenBoot` by scrubbing `coins` and applying
out-of-band identity pinning (`pinPeerIdentity`) in both directions. -/
@[expose] def KeygenBoot.initDirs {Rel : Inputs → Option Outcome → Prop} {ks : KeygenSetup}
    (kb : KeygenBoot Rel ks) (p : Participant) : DirectorySnapshot :=
  if p = ks.alice then
    pinPeerIdentity ks.bobAddr.name (scrubDir kb.rawDirB) (scrubDir kb.rawDirA)
  else if p = ks.bob then
    pinPeerIdentity ks.aliceAddr.name (scrubDir kb.rawDirA) (scrubDir kb.rawDirB)
  else
    emptyDir

/-- Flat byte-level fidelity of a party's `public/*` directory (`cli/src/public.rs`, zero protobuf)
against `(interp, S)` evaluated on `coins`. -/
@[expose] def PartyPublicMatches (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (coins : HwBytes) (n : Nat) (d : DirectorySnapshot) : Prop :=
  let ikSec := keygenIkSec coins
  let spkPub := ecKey (pubBytes interp (keygenSpkSec coins))
  let lrPub := kyberKey (S.kemPk (keygenLrKyberSeed coins))
  d "public/identity-key" = some (ecKey (pubBytes interp ikSec)) ∧
  d "public/registration-id" = some (le32 (keygenRegId coins)) ∧
  d "public/signed-pre-keys/1" =
    some (le32 1#32 ++ spkPub ++ S.sign ikSec (keygenSpkNonce coins) spkPub) ∧
  d "public/last-resort-kyber-pre-keys/1" =
    some (le32 1#32 ++ lrPub ++ S.sign ikSec (keygenLrKyberNonce coins) lrPub) ∧
  (∀ k, k < n →
    let opkId := BitVec.ofNat 32 (k + 1)
    let otKpkId := BitVec.ofNat 32 (k + 2)
    let opkPub := ecKey (pubBytes interp (keygenOpkSec coins k))
    let otPub := kyberKey (S.kemPk (keygenOtKyberSeed coins k))
    d ("public/one-time-pre-keys/" ++ toString (k + 1)) = some (le32 opkId ++ opkPub) ∧
    d ("public/one-time-kyber-pre-keys/" ++ toString (k + 2)) =
      some (le32 otKpkId ++ otPub ++ S.sign ikSec (keygenOtKyberNonce coins k) otPub))

/-- Both Alice's and Bob's `public/*` outputs from `KeygenBoot` match `(interp, S)`. -/
@[expose] def KeygenPublicMatches {Rel : Inputs → Option Outcome → Prop}
    (interp : ExternInterpretation) (ks : KeygenSetup) (S : OpaqueSymbolSemantics)
    (kb : KeygenBoot Rel ks) : Prop :=
  PartyPublicMatches interp S ks.coinsA ks.nA kb.rawDirA ∧
  PartyPublicMatches interp S ks.coinsB ks.nB kb.rawDirB

/-! ## 4. Post-Boot CLI Turns, Guarded Calls, Traces, Inverts, and Dual-List `CoinsFreshKeygen` -/

/-- Parameters of a single post-boot `signal-session` CLI invocation. -/
structure CliCallKg where
  party : Participant
  cmd : Cmd
  bundle : List (String × HwBytes)
  stdin : HwBytes
  coins : HwBytes

@[expose] def CliCallKg.extra (c : CliCallKg) : List (String × HwBytes) :=
  c.bundle ++ [(coinsFile, c.coins)]

/-- Process `Inputs` `i` corresponding to CLI call `c` over directory snapshot `d`. -/
@[expose] def InputsForKg (c : CliCallKg) (d : DirectorySnapshot) (i : Inputs) : Prop :=
  i.argv = c.cmd.argv ∧
  i.dirs = partyDirs ++ (match c.cmd with | .init _ dir => [dir] | _ => []) ∧
  i.stdin = c.stdin ∧
  (∀ p, p ∉ stdioPaths → filesOf i.files p = (filesOf c.extra p).or (d p)) ∧
  FilesVisibleKg i.files

/-- Inter-call environment state for directory-opaque `keygen` runs. -/
structure CliTurnKg where
  dirs : Participant → DirectorySnapshot
  sent : List HwBytes
  bobOff : Bool

@[expose] def CliTurnKg.init (d : Participant → DirectorySnapshot) : CliTurnKg := ⟨d, [], false⟩

/-- Non-empty session record of `p` with its peer at turn `t`. -/
@[expose] def CliTurnKg.records (t : CliTurnKg) (ks : KeygenSetup) (p : Participant) :
    Option HwBytes :=
  match t.dirs p (sessionPathOfPair ks.alice ks.aliceAddr ks.bobAddr p) with
  | some rec_ => if rec_ = [] then none else some rec_
  | none => none

/-- Inner `SignalMessage` body of a sent whisper or `PreKeySignalMessage` wire frame. -/
@[expose] def sentBodyKg (msg : HwBytes) : Option HwBytes :=
  match msg with
  | t :: body => if t = wireWhisperTag then some body else (parsePreKeyWire msg).map (·.message)
  | [] => none

/-- If `body` decodes as a `SignalMessage`, its `pq_ratchet` field matches some earlier sent body. -/
@[expose] def PqFromHonestKg (sent : List HwBytes) (body : HwBytes) : Prop :=
  ∀ m : CryptoGames.LibsignalSession.SignalMessage,
    CryptoGames.LibsignalSession.SignalMessage.tryFrom protoSignalCodec body = .ok m →
    ∃ b ∈ sent, ∃ m' : CryptoGames.LibsignalSession.SignalMessage,
      CryptoGames.LibsignalSession.SignalMessage.tryFrom protoSignalCodec b = .ok m' ∧
      m'.pqRatchet = m.pqRatchet

/-- Bob `recv` of a non-whisper message while holding an existing session not eligible for promotion. -/
@[expose] def PreKeyNoMatchKg (ks : KeygenSetup) (t : CliTurnKg) (c : CliCallKg) : Prop :=
  c.party = ks.bob ∧ (∃ peer, c.cmd = .recv peer) ∧ c.stdin.head? ≠ some wireWhisperTag ∧
    ∃ rec_, t.records ks ks.bob = some rec_ ∧ ¬ EligibleForSessionPromotion rec_ c.stdin

instance instDecidablePreKeyNoMatchKg (ks : KeygenSetup) (t : CliTurnKg) (c : CliCallKg) :
    Decidable (PreKeyNoMatchKg ks t c) :=
  letI : Decidable (∃ peer, c.cmd = .recv peer) :=
    match c.cmd with
    | .recv peer => isTrue ⟨peer, rfl⟩
    | .keygen _ _ => isFalse fun ⟨_, h⟩ => by nomatch h
    | .init _ _ => isFalse fun ⟨_, h⟩ => by nomatch h
    | .send _ => isFalse fun ⟨_, h⟩ => by nomatch h
  letI : Decidable (∃ rec_, t.records ks ks.bob = some rec_ ∧
      ¬ EligibleForSessionPromotion rec_ c.stdin) :=
    match t.records ks ks.bob with
    | none => isFalse fun ⟨_, h, _⟩ => by nomatch h
    | some rec_ =>
      if h : ¬ EligibleForSessionPromotion rec_ c.stdin then
        isTrue ⟨rec_, rfl, h⟩
      else
        isFalse fun ⟨_, hsome, hp⟩ => h (Option.some.inj hsome ▸ hp)
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- Updated `CliTurnKg` after call `c` exits with `code`, `out`, and `files`. -/
@[expose] def CliTurnKg.after (t : CliTurnKg) (ks : KeygenSetup) (c : CliCallKg) (code : Nat)
    (out : HwBytes) (files : DirectorySnapshot) : CliTurnKg :=
  { dirs := fun q => if q = c.party then scrubDir files else t.dirs q
    sent := t.sent ++ (match code, c.cmd with
      | 0, .send _ => (sentBodyKg out).toList
      | _, _ => [])
    bobOff := t.bobOff || decide (code = 0 ∧ PreKeyNoMatchKg ks t c) }

/-- Delete `p`'s session file (re-enabling Bob when `p = ks.bob`). -/
@[expose] def CliTurnKg.clearSession (t : CliTurnKg) (ks : KeygenSetup) (p : Participant) :
    CliTurnKg :=
  { dirs := fun q => if q = p then
      (fun path =>
        if samePath path (sessionPathOfPair ks.alice ks.aliceAddr ks.bobAddr p) then none
        else t.dirs q path)
      else t.dirs q
    sent := t.sent
    bobOff := t.bobOff && !decide (p = ks.bob) }

@[expose] def BobCallAllowedKg (ks : KeygenSetup) (t : CliTurnKg) (c : CliCallKg) : Prop :=
  t.bobOff = true → c.party ≠ ks.bob

/-- Long-term and pre-key secrets currently live in a party's directory (one-time pre-keys and
one-time Kyber pre-keys are leakable only while their store file is non-empty). -/
@[expose] def PartyPreKeyInDir (kemKeyGen : HwBytes → HwBytes × HwBytes) (coins : HwBytes)
    (n : Nat) (d : DirectorySnapshot) (k : HwBytes) : Prop :=
  k = keygenIkSec coins ∨
  k = keygenSpkSec coins ∨
  k = kyberKey (kemKeyGen (keygenLrKyberSeed coins)).2 ∨
  (∃ idx, idx < n ∧
    ((d (oneTimePreKeyFile (BitVec.ofNat 32 (idx + 1)))).getD []).isEmpty = false ∧
    k = keygenOpkSec coins idx) ∨
  (∃ idx, idx < n ∧
    ((d (oneTimeKyberPreKeyFile (BitVec.ofNat 32 (idx + 2)))).getD []).isEmpty = false ∧
    k = kyberKey (kemKeyGen (keygenOtKyberSeed coins idx)).2)

/-- Secrets currently present in `p`'s directory at turn `t` (long-term/pre-key secrets derived from
`keygen` coins while present on disk, plus secrets in `p`'s active session record). -/
@[expose] def KeyInDirKeygen (kemKeyGen : HwBytes → HwBytes × HwBytes) (ks : KeygenSetup)
    (t : CliTurnKg) (p : Participant) (k : HwBytes) : Prop :=
  (p = ks.alice ∧ PartyPreKeyInDir kemKeyGen ks.coinsA ks.nA (t.dirs ks.alice) k) ∨
  (p = ks.bob ∧ PartyPreKeyInDir kemKeyGen ks.coinsB ks.nB (t.dirs ks.bob) k) ∨
  ∃ rec, t.records ks p = some (recordBytes rec) ∧ KeyInRecord rec k

/-- Keygen-local event alphabet extending `CliEvent` with an explicit `.clear party` marker
emitted whenever the environment clears `party`'s session file (`CliTracesKeygen.clear`). -/
inductive CliEventKg where
  | run (e : RunEvent)
  | env (e : EnvEvent)
  | clear (party : Participant)

@[expose] def LeaksFromKeygen (kemKeyGen : HwBytes → HwBytes × HwBytes) (ks : KeygenSetup)
    (t : CliTurnKg) (leaks : List CliEventKg) : Prop :=
  ∀ e ∈ leaks, ∃ p k, KeyInDirKeygen kemKeyGen ks t p k ∧ e = .env (.leak p k)

@[expose] def runInputKg (c : CliCallKg) : HwBytes :=
  match c.cmd with
  | .init _ _ => ((parseBundleFiles (filesOf c.bundle)).map bundleBlob).getD []
  | _ => c.stdin

@[expose] def runEventOfKg (c : CliCallKg) (exit : Option (Nat × HwBytes)) : RunEvent :=
  { party := c.party, cmd := c.cmd, input := runInputKg c, coins := c.coins, exit }

/-- Expected `coins` byte length for each CLI subcommand. -/
@[expose] def coinsLenKg : Cmd → Nat
  | .keygen _ n => keygenCoinsLen n
  | .init _ _ => 192
  | .send _ => 64
  | .recv _ => 32

@[expose] def StdinBoundedKg (c : CliCallKg) : Prop :=
  match c.cmd with
  | .keygen _ _ => c.stdin = []
  | .init _ _ => True
  | .send _ => c.stdin.length < 2 ^ 32
  | .recv _ =>
    (∀ body, c.stdin = wireWhisperTag :: body → body.length < 2 ^ 32) ∧
    (c.stdin.head? ≠ some wireWhisperTag → c.stdin.length < 2 ^ 32) ∧
    (∀ q, parsePreKeyWire c.stdin = some q → q.message.length + 2048 < 2 ^ 32) ∧
    (∀ (preKeyId : Option (BitVec 32)) (spkId kpkId regId : BitVec 32) (ik ek ct msg : HwBytes),
      ik.length = 32 → ek.length = 32 → ct.length = 1568 →
      c.stdin = preKeyWire preKeyId spkId kpkId regId (ecKey ik) ek ct msg →
      msg.length + 2048 < 2 ^ 32)

@[expose] def FilesBoundedKg (d : DirectorySnapshot) : Prop :=
  ∀ path b, d path = some b → b.length < 2 ^ 31

/-- Preconditions for a guarded post-boot CLI call `c` at turn `t`: on `init`, the bundle is
assembled directory-opaquely from Bob's `public/` directory (`bundleFromPublic`) for any valid
Kyber/OPK choice (zero `HonestBundleFiles` protobuf checks!). -/
@[expose] def ValidCallKeygen (ks : KeygenSetup) (bobPublicDir : DirectorySnapshot)
    (t : CliTurnKg) (c : CliCallKg) : Prop :=
  c.coins.length = coinsLenKg c.cmd ∧ StdinBoundedKg c ∧ FilesBoundedKg (t.dirs c.party) ∧
  BobCallAllowedKg ks t c ∧
  match c.cmd with
  | .keygen _ _ => False
  | .init peer dir =>
    c.party = ks.alice ∧
    peer = peerOfPair ks.alice ks.aliceAddr ks.bobAddr ks.alice ∧
    dir = bundleDir ∧ c.stdin = [] ∧
    t.records ks ks.alice = none ∧
    ∃ kpkChoice opkChoice,
      ValidBundleChoice ks.nB kpkChoice opkChoice ∧
      c.bundle = bundleFromPublic bobPublicDir kpkChoice opkChoice
  | .send peer =>
    (c.party = ks.alice ∨ c.party = ks.bob) ∧
    peer = peerOfPair ks.alice ks.aliceAddr ks.bobAddr c.party ∧
    c.bundle = [] ∧
    t.sent.length < 2 ^ 32 - 1 ∧
    t.records ks c.party ≠ none
  | .recv peer =>
    (c.party = ks.alice ∨ c.party = ks.bob) ∧
    peer = peerOfPair ks.alice ks.aliceAddr ks.bobAddr c.party ∧
    c.bundle = [] ∧
    ((t.records ks c.party ≠ none ∧
        ∃ body, c.stdin = wireWhisperTag :: body ∧ PqFromHonestKg t.sent body) ∨
      (c.party = ks.bob ∧ (c.stdin.head? ≠ some wireWhisperTag ∨ t.records ks ks.bob = none) ∧
        ∀ q, parsePreKeyWire c.stdin = some q → PqFromHonestKg t.sent q.message))

/-- Guarded post-boot CLI event traces generated by `Rel` starting from `KeygenBoot.initDirs`. -/
inductive CliTracesKeygen (Rel : Inputs → Option Outcome → Prop)
    (kemKeyGen : HwBytes → HwBytes × HwBytes) (ks : KeygenSetup)
    (bobPublicDir : DirectorySnapshot) : CliTurnKg → List CliEventKg → Prop
  | done (t : CliTurnKg) : CliTracesKeygen Rel kemKeyGen ks bobPublicDir t []
  | clear {t : CliTurnKg} {evs : List CliEventKg} (p : Participant) :
      CliTracesKeygen Rel kemKeyGen ks bobPublicDir (t.clearSession ks p) evs →
      CliTracesKeygen Rel kemKeyGen ks bobPublicDir t (.clear p :: evs)
  | breakInvert {t : CliTurnKg} {e : EnvEvent} {evs : List CliEventKg} :
      e.IsBreakInvert →
      CliTracesKeygen Rel kemKeyGen ks bobPublicDir t evs →
      CliTracesKeygen Rel kemKeyGen ks bobPublicDir t (.env e :: evs)
  | step {t : CliTurnKg} {leaks : List CliEventKg} {c : CliCallKg} {i : Inputs} {code : Nat}
      {out : HwBytes} {files : DirectorySnapshot} {evs : List CliEventKg} :
      LeaksFromKeygen kemKeyGen ks t leaks →
      ValidCallKeygen ks bobPublicDir t c →
      InputsForKg c (t.dirs c.party) i →
      Rel i (some (.exited code out files)) →
      CliTracesKeygen Rel kemKeyGen ks bobPublicDir (t.after ks c code out files) evs →
      CliTracesKeygen Rel kemKeyGen ks bobPublicDir t
        (leaks ++ .run (runEventOfKg c (some (code, out))) :: evs)
  | stop {t : CliTurnKg} {leaks : List CliEventKg} {c : CliCallKg} {i : Inputs}
      {o : Option Outcome} :
      LeaksFromKeygen kemKeyGen ks t leaks →
      ValidCallKeygen ks bobPublicDir t c →
      InputsForKg c (t.dirs c.party) i →
      Rel i o → o = some .aborted →
      CliTracesKeygen Rel kemKeyGen ks bobPublicDir t (leaks ++ [.run (runEventOfKg c none)])

/-- Inter-call turns reachable from `t₀` after `KeygenBoot`. -/
inductive CliReachableKeygen (Rel : Inputs → Option Outcome → Prop) (ks : KeygenSetup)
    (bobPublicDir : DirectorySnapshot) (t₀ : CliTurnKg) : CliTurnKg → Prop
  | init : CliReachableKeygen Rel ks bobPublicDir t₀ t₀
  | clear {t : CliTurnKg} (p : Participant) :
      CliReachableKeygen Rel ks bobPublicDir t₀ t →
      CliReachableKeygen Rel ks bobPublicDir t₀ (t.clearSession ks p)
  | step {t : CliTurnKg} {c : CliCallKg} {i : Inputs} {code : Nat} {out : HwBytes}
      {files : DirectorySnapshot} :
      CliReachableKeygen Rel ks bobPublicDir t₀ t →
      ValidCallKeygen ks bobPublicDir t c →
      InputsForKg c (t.dirs c.party) i →
      Rel i (some (.exited code out files)) →
      CliReachableKeygen Rel ks bobPublicDir t₀ (t.after ks c code out files)

/-- 32-byte X25519 private-key slices read from post-boot `ev.coins`. -/
@[expose] def dhCoinSecretsKg (ev : RunEvent) : List HwBytes :=
  match ev.cmd with
  | .keygen _ _ => []
  | .init _ _ => [slice ev.coins 0 32, slice ev.coins 160 32]
  | .recv _ => [slice ev.coins 0 32]
  | .send _ => []

/-- All clamped 32-byte DH secrets generated in `KeygenBoot` (for Alice and Bob). -/
@[expose] def keygenCoins32 (ks : KeygenSetup) : List HwBytes :=
  partyCoins32 ks.coinsA ks.nA ++ partyCoins32 ks.coinsB ks.nB

/-- All 64-byte XEdDSA signing nonces and Kyber seeds generated in `KeygenBoot`. -/
@[expose] def keygenCoins64 (ks : KeygenSetup) : List HwBytes :=
  partyCoins64 ks.coinsA ks.nA ++ partyCoins64 ks.coinsB ks.nB

/-- All 64-byte Kyber seeds (`2 + nA + nB` keys) generated in `KeygenBoot`. -/
@[expose] def allKeygenKemSeeds (ks : KeygenSetup) : List HwBytes :=
  partyKemSeeds ks.coinsA ks.nA ++ partyKemSeeds ks.coinsB ks.nB

/-- Whether `sk` is an honest clamped `keygen` DH secret or a post-boot exit-0 DH coin draw. -/
@[expose] def HonestDHSecretKeygen (ks : KeygenSetup) (evs : List CliEventKg) (sk : HwBytes) :
    Prop :=
  sk ∈ keygenCoins32 ks ∨
    ∃ ev out, .run ev ∈ evs ∧ ev.exit = some (0, out) ∧ sk ∈ dhCoinSecretsKg ev

/-- Multi-key history guard on `invertDH` and `invertKEM` events across all `2 + nA + nB` Kyber
keys and all honest DH secrets. -/
@[expose] def InvertsGuardedKeygen (interp : ExternInterpretation)
    (kemKeyGen : HwBytes → HwBytes × HwBytes) (ks : KeygenSetup) (evs : List CliEventKg) : Prop :=
  ∀ (pre post : List CliEventKg) (e : EnvEvent), evs = pre ++ .env e :: post →
    match e with
    | .invertDH pk sk =>
      .env .breakDH ∈ pre ∧ HonestDHSecretKeygen ks pre sk ∧ pk = pubBytes interp sk
    | .invertKEM pk sk =>
      .env .breakKEM ∈ pre ∧
      ∃ seed ∈ allKeygenKemSeeds ks, pk = (kemKeyGen seed).1 ∧ sk = kyberKey (kemKeyGen seed).2
    | _ => True

/-- 32-byte Kyber encapsulation entropy extracted from an `init` call's `coins` at `32 + 4 * j`. -/
@[expose] def kyberCoinEntropyKg (coins : HwBytes) : HwBytes :=
  (List.range 32).map fun j => (coins[32 + 4 * j]?).getD 0#8

/-- Clamped 32-byte secret draws consumed by post-boot run `ev`. -/
@[expose] def coinDrawsKg (ev : RunEvent) : List HwBytes :=
  match ev.cmd with
  | .keygen _ _ => []
  | .init _ _ => (dhCoinSecretsKg ev ++ [kyberCoinEntropyKg ev.coins]).map clamp
  | .recv _ => (dhCoinSecretsKg ev).map clamp
  | .send _ => []

@[expose] def exitedZeroDrawsKg (ev : RunEvent) : List HwBytes :=
  match ev.exit with
  | some (0, _) => coinDrawsKg ev
  | _ => []

/-- Dual-list CSPRNG coin-freshness premise:
1. All clamped 32-byte X25519 secrets from `keygen` (`ik`, `spk`, `opk_1..n`) and post-boot exit-0
   `init`/`recv` draws are pairwise distinct (`List.Nodup`), excluding X25519 clamping collisions;
2. All 64-byte XEdDSA signing nonces and Kyber-1024 seeds from `keygen` are pairwise distinct
   (`List.Nodup`), excluding XEdDSA nonce reuse and Kyber seed reuse. -/
@[expose] def CoinsFreshKeygen (ks : KeygenSetup) (evs : List CliEventKg) : Prop :=
  (keygenCoins32 ks ++ evs.flatMap fun
    | .run ev => exitedZeroDrawsKg ev
    | .env _ => []
    | .clear _ => []).Nodup ∧
  (keygenCoins64 ks).Nodup

instance instDecidableCoinsFreshKeygen (ks : KeygenSetup) (evs : List CliEventKg) :
    Decidable (CoinsFreshKeygen ks evs) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-! ## 5. Multi-Key Trace Explanation, Collision Excuses, and Security Queries -/

/-- Agreement between `(S, g)` and `KeygenSetup` `ks` on all `setupRandomsAtN ks` draws and on
`S.kemPk` / `S.kemDecap` for all `2 + nA + nB` Kyber seeds (using `seed64`-keyed `S.kemDecap`). -/
@[expose] def GhostAndSemMatchKeygenSetup (interp : ExternInterpretation)
    (kemKeyGen : HwBytes → HwBytes × HwBytes) (ks : KeygenSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) : Prop :=
  (∀ p ∈ setupRandomsAtN ks, g.σ p.1 p.2 = ks.fresh p.1 p.2) ∧
  (∀ seed ∈ allKeygenKemSeeds ks,
    S.kemPk seed = (kemKeyGen seed).1 ∧
    ∀ ct, ct.length = 1568 →
      S.kemDecap seed ct = (interp kyberDecapsSymbol [(kemKeyGen seed).2, ct]).getD [])

abbrev BundlePreKeyIdsKg := Option (BitVec 32) × BitVec 32 × BitVec 32

@[expose] def bundlePreKeyIdsKg (b : HwBytes) : BundlePreKeyIdsKg :=
  (DY.Libsignal.PQXDH.Refinement.BundleBlob.opkId b, DY.Libsignal.PQXDH.Refinement.BundleBlob.spkId b, DY.Libsignal.PQXDH.Refinement.BundleBlob.kpkId b)

@[expose] def BundleSignedKeysMatchKg (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (b : HwBytes) (spk spkSig pqpk pqpkSig : DY.Bytes) : Prop :=
  let γ := gamma interp S g
  b.length = preKeyBundleByteLength ∧ DY.Libsignal.PQXDH.Refinement.BundleBlob.spkPub b = ecKey (γ spk) ∧
    DY.Libsignal.PQXDH.Refinement.BundleBlob.spkSig b = γ spkSig ∧ DY.Libsignal.PQXDH.Refinement.BundleBlob.kpkPub b = kyberKey (γ pqpk) ∧
    DY.Libsignal.PQXDH.Refinement.BundleBlob.kpkSig b = γ pqpkSig

@[expose] def PreKeyBundleLayoutMatchesKg (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (b : HwBytes) : List DY.Bytes → Prop
  | [spk, spkSig, pqpk, pqpkSig] =>
    BundleSignedKeysMatchKg interp S g b spk spkSig pqpk pqpkSig ∧
      DY.Libsignal.PQXDH.Refinement.BundleBlob.hasOpkByte b = some 0#8
  | [spk, spkSig, pqpk, pqpkSig, opk] =>
    BundleSignedKeysMatchKg interp S g b spk spkSig pqpk pqpkSig ∧
      DY.Libsignal.PQXDH.Refinement.BundleBlob.hasOpkByte b = some 1#8 ∧
      DY.Libsignal.PQXDH.Refinement.BundleBlob.opkPub b = ecKey (gamma interp S g opk)
  | _ => False

/-- Alice's sent `PreKeySignalMessage` `b` matches `[ek, ct, msg]` under `initIds` and `ks`. -/
@[expose] def SendMatchesKeygen (interp : ExternInterpretation) (ks : KeygenSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (initIds : Option BundlePreKeyIdsKg)
    (b : HwBytes) : List DY.Bytes → Prop
  | [ek, ct, msg] =>
    let γ := gamma interp S g
    ∃ preKeyId spkId kpkId,
      initIds = some (preKeyId, spkId, kpkId) ∧
      b = preKeyWire preKeyId spkId kpkId (keygenRegId ks.coinsA)
        (ecKey (pubBytes interp (keygenIkSec ks.coinsA))) (γ ek) (γ ct) (γ msg)
  | _ => False

/-- One-time pre-key header check for `0 ≤ nB ≤ 100`. -/
@[expose] def OpkNamedKeygen (ks : KeygenSetup) (b : HwBytes) (used : Bool) : Prop :=
  ∃ p, parsePreKeyWire b = some p ∧
    if used then ∃ id, p.preKeyId = some id ∧ 1 ≤ id.toNat ∧ id.toNat ≤ ks.nB
    else p.preKeyId = none

/-- Bob's received `PreKeySignalMessage` `b` matches `[ek, ct, msg]`, `spkId = 1`, and any of Bob's
`1 + nB` Kyber pre-keys (`kpkId ∈ 1..=nB+1`). -/
@[expose] def PreKeyRecvMatchesKeygen (interp : ExternInterpretation) (ks : KeygenSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (b : HwBytes) : List DY.Bytes → Prop
  | [ek, ct, msg] =>
    let γ := gamma interp S g
    ∃ p, parsePreKeyWire b = some p ∧
      p.baseKey.take 33 = ecKey (γ ek) ∧
      p.kyberCiphertext = some (kyberKey (γ ct)) ∧
      p.message = γ msg ∧
      p.version = 4 ∧
      p.signedPreKeyId = 1#32 ∧
      (∃ kid, p.kyberPreKeyId = some kid ∧ 1 ≤ kid.toNat ∧ kid.toNat ≤ ks.nB + 1) ∧
      p.identityKey.take 33 = ecKey (pubBytes interp (keygenIkSec ks.coinsA)) ∧
      (∃ used, OpkNamedKeygen ks b used)
  | _ => False

@[expose] def PreKeyRecvOpkMatchesKeygen (interp : ExternInterpretation) (ks : KeygenSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (b : HwBytes) : List DY.Bytes → Prop
  | [ek, ct, msg] =>
    PreKeyRecvMatchesKeygen interp ks S g b [ek, ct, msg] ∧ OpkNamedKeygen ks b false
  | [ek, ct, msg, opk] =>
    PreKeyRecvMatchesKeygen interp ks S g b [ek, ct, msg] ∧
    ∃ p id, parsePreKeyWire b = some p ∧ p.preKeyId = some id ∧
      1 ≤ id.toNat ∧ id.toNat ≤ ks.nB ∧
      gamma interp S g opk = pubBytes interp (keygenOpkSec ks.coinsB (id.toNat - 1))
  | _ => False

/-- Concrete bytes `b` of kind `k` match observable model entry `v` for multi-key `keygen` runs.
For `.leakPq true`, matches `kyberKey (kemKeyGen (γ t)).2` for the specific compromised Kyber key
term `t`; for `.leakPq false`, accepts both `γ t` and `clamp (γ t)`. -/
@[expose] def BytesMatchEntryKeygen (interp : ExternInterpretation)
    (kemKeyGen : HwBytes → HwBytes × HwBytes) (ks : KeygenSetup) (S : OpaqueSymbolSemantics)
    (g : Ghost) (k : VisEventKind) (b : HwBytes) (v : VisEntry)
    (initIds : Option BundlePreKeyIdsKg := none) : Prop :=
  k = v.kind ∧
    let γ := gamma interp S g
    match v.layout with
    | .single => v.terms.map γ = [b]
    | .whisper => ∃ t, v.terms = [t] ∧ b = wireWhisperTag :: γ t
    | .bundle => PreKeyBundleLayoutMatchesKg interp S g b v.terms
    | .preKeySend => SendMatchesKeygen interp ks S g initIds b v.terms
    | .preKeyRecv => PreKeyRecvOpkMatchesKeygen interp ks S g b v.terms
    | .preKeyInner eks =>
      ∃ t p, v.terms = [t] ∧ parsePreKeyWire b = some p ∧ p.version = 4 ∧
        p.identityKey.take 33 = ecKey (pubBytes interp (keygenIkSec ks.coinsA)) ∧
        (∃ ek ∈ eks, p.baseKey.take 33 = ecKey (γ ek)) ∧ p.message = γ t
    | .fresh n => b.length = n
    | .kyberCoin j =>
      b.length = 4 ∧ ∃ t, v.terms = [t] ∧ (γ t).length = 32 ∧ b.head? = (γ t)[j]?
    | .unconstrained => True
    | .leakPq pq =>
      if pq then ∃ t, v.terms = [t] ∧ b = kyberKey (kemKeyGen (γ t)).2
      else ∃ t, v.terms = [t] ∧ (b = γ t ∨ b = clamp (γ t))
    | .leakRecord =>
      ∃ t, v.terms = [t] ∧ (b = γ t ∨ b = clamp (γ t))

/-- Ghost well-formedness parameterized over arbitrary valid `(ks.aliceAddr, ks.bobAddr)`. -/
@[expose] def GhostWFKeygen (ks : KeygenSetup) (g : Ghost) (vis : List VisEntry) : Prop :=
  (∀ v ∈ vis, v.kind = .rng → ∀ ts n, n ≠ 0 → randTerm ts n ∈ v.terms → (g.σ ts n).length = n) ∧
  (∀ t, g.addr t = [] ∨ g.addr t = serializeAddresses ks.aliceAddr ks.bobAddr) ∧
  (∀ v ∈ vis, v.kind = .send →
    (v.layout = .preKeySend →
      ∀ ek ct msg pm, v.terms = [ek, ct, msg] → parseTrSignalMsg msg = some pm →
        g.addr pm.wire = serializeAddresses ks.aliceAddr ks.bobAddr) ∧
    (v.layout = .whisper →
      ∀ msg pm, v.terms = [msg] → parseTrSignalMsg msg = some pm →
        g.addr pm.wire = []))

@[expose] def spqrHeadedKg (t : DY.Bytes) : Bool :=
  (t.view? DY.Spqr.InitState.SubF).isSome || (t.view? DY.Spqr.SendState.SubF).isSome ||
    (t.view? DY.Spqr.SendKey.SubF).isSome || (t.view? DY.Spqr.SendMsg.SubF).isSome ||
    (t.view? DY.Spqr.RecvState.SubF).isSome || (t.view? DY.Spqr.RecvKey.SubF).isSome ||
    (t.view? DY.Spqr.ChainKey.SubF).isSome

abbrev FaithfulWireMacAndKg (γ : DY.Bytes → HwBytes) (msg : TRSignalMsg) (raw : HwBytes)
    (P : Prop) : Prop :=
  γ msg.wire = raw.take (raw.length - 8) ∧
  γ msg.mac = raw.drop (raw.length - 8) ∧
  spqrHeadedKg msg.mac = false ∧
  P

abbrev FaithfulDecodedSignalMsgKg (γ : DY.Bytes → HwBytes) (msg : TRSignalMsg)
    (m : CryptoGames.LibsignalSession.SignalMessage) : Prop :=
  γ msg.ciphertext = m.ciphertext ∧
  γ msg.ratchetKey = m.senderRatchetKey.bytes.toList ∧
  γ msg.pqRatchet = m.pqRatchet ∧
  msg.counter.toNat = m.counter.toNat ∧ msg.version.toNat = m.messageVersion.toNat

abbrev FaithfulSignalMsgFieldsKg (γ : DY.Bytes → HwBytes) (msg : TRSignalMsg)
    (raw : HwBytes) (m : CryptoGames.LibsignalSession.SignalMessage) : Prop :=
  FaithfulWireMacAndKg γ msg raw (FaithfulDecodedSignalMsgKg γ msg m)

@[expose] def recvRepresentationsOnKg (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (tr : ExecTrace) (b : HwBytes) : Set DY.Bytes :=
  let γ := gamma interp S g
  {t | t.AttackerKnows tr ∧ γ t = b ∧
    (parseTrSignalMsg t).isSome = true ∧
    ∀ msg, parseTrSignalMsg t = some msg →
      FaithfulWireMacAndKg γ msg b
        (∀ m : CryptoGames.LibsignalSession.SignalMessage,
          CryptoGames.LibsignalSession.SignalMessage.tryFrom protoSignalCodec b = .ok m →
          FaithfulDecodedSignalMsgKg γ msg m)}

structure PreKeyRepKg where
  ek : DY.Bytes
  ct : DY.Bytes
  msg : DY.Bytes

@[expose] def FaithfulInnerKg (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (t : DY.Bytes) (p : PreKeyFields) : Prop :=
  ∃ msg, parseTrSignalMsg t = some msg ∧
    FaithfulSignalMsgFieldsKg (gamma interp S g) msg p.message p.inner

@[expose] def preKeyRepresentationsOnKeygen (interp : ExternInterpretation) (ks : KeygenSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (tr : ExecTrace) (b : HwBytes) : Set PreKeyRepKg :=
  {x | x.ek.AttackerKnows tr ∧ x.ct.AttackerKnows tr ∧ x.msg.AttackerKnows tr ∧
    PreKeyRecvMatchesKeygen interp ks S g b [x.ek, x.ct, x.msg] ∧
    ∃ p, parsePreKeyWire b = some p ∧ FaithfulInnerKg interp S g x.msg p}

@[expose] def bobDoneBaseKeysKg (tr : ExecTrace) : List DY.Bytes :=
  (List.range tr.length).filterMap fun i =>
    match tr.getEventAt PQXDHEvent i with
    | some (.BobDone _ _ _ _ _ _ _ ek _ _) => some ek
    | _ => none

@[expose] def bobDoneLrBaseKeysKg (tr : ExecTrace) : List DY.Bytes :=
  (List.range tr.length).filterMap fun i =>
    match tr.getEventAt PQXDHEvent i with
    | some (.BobDone _ _ _ _ _ pqpk _ ek _ _) =>
      if pqpk = DY.PQKem.kemPk (randTerm 16 64) then some ek else none
    | _ => none

@[expose] def bobDonePqPksKg (tr : ExecTrace) : List DY.Bytes :=
  (List.range tr.length).filterMap fun i =>
    match tr.getEventAt PQXDHEvent i with
    | some (.BobDone _ _ _ _ _ pqpk _ _ _ _) => some pqpk
    | _ => none

@[expose] def assumedInjectiveKg (t : DY.Bytes) : Bool :=
  ((t.view? DY.Random.Random).map (·.size != 0)).getD false ||
    (t.view? DY.DiffieHellman.DhPk.SubF).isSome || (t.view? DY.DiffieHellman.Dh.SubF).isSome ||
    (t.view? DY.KdfExtract.KdfExtract.SubF).isSome || (t.view? DY.SymEnc.Enc.SubF).isSome ||
    (t.view? DY.Trunc.Trunc8.SubF).isSome ||
    (t.view? DY.PQKem.Encap.SubF).isSome || (t.view? DY.PQKem.SharedSecret.SubF).isSome

@[expose] def honestKeysOfKg : ExecTrace → List Step → List DY.Bytes
  | _, [] => []
  | tr, s :: ss => (s.publishedSpqrKey? tr).toList ++ honestKeysOfKg (s.next tr) ss

@[expose] def honestSaltsOfKeygen (ks : KeygenSetup) (ss : List Step) : List DY.Bytes :=
  DY.Spqr.zeroKey :: honestKeysOfKg (setupTraceN ks) ss

@[expose] def availableStatesKeygen (ks : KeygenSetup) (tr : ExecTrace) : List TRState :=
  (storedStatesN ks tr).map (·.state)

@[expose] def ownKeysKeygen (ks : KeygenSetup) (tr : ExecTrace) (st : TRState)
    (msg : TRSignalMsg) : List DY.Bytes :=
  ((availableStatesKeygen ks tr).filter (·.initiator == st.initiator)).map fun st' =>
    ({st := st'.spqr, msg := msg.pqRatchet} : DY.Spqr.RecvKey.SubF DY.Bytes).pack

@[expose] def storedSecretsKg (tr : ExecTrace) : List DY.Bytes :=
  (List.range tr.length).filterMap fun i =>
    (tr.getLocalStateAt DY.Libsignal.PQXDH.PQXDHState i).map serialize

@[expose] def principalTermsKeygen (ks : KeygenSetup) (tr : ExecTrace) (vis : List VisEntry) :
    List DY.Bytes :=
  (vis.filter (·.kind == .send)).flatMap (·.terms) ++
    (storedStatesN ks tr).map (fun ls => serialize ls) ++ storedSecretsKg tr

@[expose] def plaintextTermsKg (vis : List VisEntry) : List DY.Bytes :=
  (vis.filter (·.kind == .pt)).flatMap (·.terms)

@[expose] def prefixTermsKeygen (ks : KeygenSetup) (tr : ExecTrace) (vis : List VisEntry) :
    List DY.Bytes :=
  principalTermsKeygen ks tr vis ++ plaintextTermsKg vis

@[expose] def MemoCollisionOnKeygen (interp : ExternInterpretation) (ks : KeygenSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (known : DY.Bytes → Prop) (tr : ExecTrace)
    (vis : List VisEntry) (newTerms newPts : List DY.Bytes) : Prop :=
  let memo := fun t => (gamma' interp S g t).memo
  let new := newTerms.flatMap memo
  let terms := ((prefixTermsKeygen ks tr vis).flatMap memo) ++ new
  let pts := plaintextTermsKg vis ++ newPts
  ∃ x₁ ∈ new, ∃ x₂ ∈ terms,
    x₁.2.1 ≠ x₂.2.1 ∧
    (assumedInjectiveKg x₁.1 ∨ assumedInjectiveKg x₂.1) ∧
    (x₁.1 ∈ pts → x₂.1 ∉ pts ∧ assumedInjectiveKg x₂.1 ∧ ¬ known x₂.1) ∧
    (x₂.1 ∈ pts → x₁.1 ∉ pts ∧ assumedInjectiveKg x₁.1 ∧ ¬ known x₁.1) ∧
    x₁.2.2 = x₂.2.2

structure TrialCtxKg where
  peerIk : DY.Bytes
  myIk : DY.Bytes
  extra : List DY.Bytes
  ownSalts : List DY.Bytes
  seed? : Option DY.Bytes

@[expose] def whisperTrialsKeygen (interp : ExternInterpretation) (ks : KeygenSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (tr : ExecTrace) (msg : TRSignalMsg) :
    List TrialCtxKg :=
  if msg.version = messageVersion then
    let γ := gamma interp S g
    (availableStatesKeygen ks tr).flatMap fun st =>
      let own := ownKeysKeygen ks tr st msg
      let chains :=
        (st.toDRState.recv.filter fun c => decide (γ c.ratchetKey = γ msg.ratchetKey)) ++
        match findRecvChain st.recv msg.ratchetKey, recvHalfStep st.toDRState msg.ratchetKey with
        | none, some (_, c) => [c]
        | _, _ => []
      (chains.map fun c =>
        match consumeMessageKey c msg.counter with
        | none =>
          { peerIk := st.peerIk, myIk := st.myIk, extra := [c.chainKey],
            ownSalts := [], seed? := none }
        | some (seed, c') =>
          { peerIk := st.peerIk, myIk := st.myIk,
            extra := [c.chainKey, c'.chainKey] ++ skippedSeeds c msg.counter,
            ownSalts := own, seed? := some seed }) ++
      (List.range tr.length).filterMap fun i =>
        match tr.getEventAt DY.Libsignal.TripleRatchet.TREvent i with
        | some (.SkippedKeyStored s pk n seed _ _) =>
          if (DY.Libsignal.TripleRatchet.findRecvChain st.toDRState.recv pk).isSome ∧
              γ pk = γ msg.ratchetKey ∧ n = msg.counter then
            some { peerIk := st.peerIk, myIk := st.myIk, extra := [],
                   ownSalts := if st.sessionInfo s.me = s then own else [],
                   seed? := some seed }
          else none
        | _ => none
  else []

/-- Bob's initial decryption trial dispatching across all `nB` OPKs (`1..=nB`) and all `1 + nB`
Kyber pre-keys (`1` last-resort + `2..=nB+1` one-time). -/
@[expose] def bobTrialsKeygen (ks : KeygenSetup) (tr : ExecTrace) (p : PreKeyFields)
    (x : PreKeyRepKg) (msg : TRSignalMsg) : List TrialCtxKg :=
  let opk? : Option (Option DY.Bytes) :=
    match p.preKeyId with
    | none => some none
    | some id => (bobOpkTerm? ks id).map some
  let pqsk? : Option DY.Bytes :=
    p.kyberPreKeyId.bind (bobPqskTerm? ks)
  match opk?, pqsk? with
  | some opk, some pqsk =>
    let ekBytes := ((p.baseKey.take 33).drop 1).map BitVec.toNat
    let rkBytes := p.inner.senderRatchetKey.bytes.toList.map BitVec.toNat
    if !(decide (DY.X25519.leValue ekBytes < DY.X25519.p25519) &&
          !DY.X25519.isLowOrderKey ekBytes &&
          !DY.Libsignal.PQXDH.x25519LowOrder x.ek &&
          decide (msg.version = messageVersion) &&
          !DY.X25519.isLowOrderKey rkBytes &&
          !DY.Libsignal.TripleRatchet.x25519LowOrder msg.ratchetKey &&
          opk.all fun s => !DY.Libsignal.PQXDH.opkUsedB tr ks.bob (DY.DiffieHellman.dhPk s)) then
      []
    else
      let ikA := DY.DiffieHellman.dhPk (randTerm 0 32)
      let ikB := randTerm 5 32
      let ikBPub := DY.DiffieHellman.dhPk ikB
      let spk := randTerm 10 32
      let ss := (errToOption (DY.PQKem.kemDecap pqsk x.ct)).getD
        (DY.PQKem.kemRejKey pqsk x.ct)
      let keys := pqxdhKdf (pqxdhIkm (agree ikA spk) (agree x.ek ikB)
        (agree x.ek spk) (opk.map (agree x.ek ·)) ss)
      let c : RecvChain :=
        { ratchetKey := msg.ratchetKey,
          chainKey := (createChain keys.rk msg.ratchetKey spk).2,
          index := 0, rIdx := 2 }
      let peerIk := serializedIk ikA
      let myIk := serializedIk ikBPub
      match consumeMessageKey c msg.counter with
      | none =>
        [{ peerIk, myIk, extra := [keys.rk, keys.ck, keys.pqr, c.chainKey],
           ownSalts := [], seed? := none }]
      | some (seed, c') =>
        let own := ((DY.Spqr.spqrRecv
          (DY.Spqr.spqrInit keys.pqr DY.Libsignal.TripleRatchet.spqrB2A)
          msg.pqRatchet (preKeySpqrIndex p)).map (·.2)).toList
        [{ peerIk, myIk,
           extra := [keys.rk, keys.ck, keys.pqr, c.chainKey, c'.chainKey] ++
             skippedSeeds c msg.counter,
           ownSalts := own, seed? := some seed }]
  | _, _ => []

@[expose] def trialTermsKg (salts : List DY.Bytes) (msg : TRSignalMsg) (ctx : TrialCtxKg) :
    List DY.Bytes :=
  ctx.extra ++
    match ctx.seed? with
    | none => []
    | some seed =>
      salts.flatMap fun salt =>
        let mk := trMsgKeys salt seed
        [mk.cipherKey, mk.macKey, mk.iv,
          computeMac mk.macKey ctx.peerIk ctx.myIk msg.wire] ++
        (DY.SymEnc.symDec mk.cipherKey mk.iv msg.ciphertext).toList

@[expose] def UnknownSeedMacGuessKg (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (known : DY.Bytes → Prop) (honest : List DY.Bytes) (msg : TRSignalMsg)
    (ctxs : List TrialCtxKg) : Prop :=
  let γ := gamma interp S g
  ∃ ctx ∈ ctxs, ∃ seed, ctx.seed? = some seed ∧ ∃ k ∈ ctx.ownSalts,
    let mk := trMsgKeys k seed
    γ (computeMac mk.macKey ctx.peerIk ctx.myIk msg.wire) = γ msg.mac ∧
    ¬ known seed ∧
    ∀ salt ∈ honest,
      let hmk := trMsgKeys salt seed
      (γ hmk.cipherKey, γ hmk.macKey, γ hmk.iv) ≠
        (γ mk.cipherKey, γ mk.macKey, γ mk.iv)

@[expose] def TruncatedMacSeedCollisionKg (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (honest : List DY.Bytes) (msg : TRSignalMsg)
    (ctxs : List TrialCtxKg) : Prop :=
  let γ := gamma interp S g
  ∃ ctx ∈ ctxs, ∃ seed, ctx.seed? = some seed ∧ ∃ k ∈ ctx.ownSalts,
    let mk := trMsgKeys k seed
    γ (computeMac mk.macKey ctx.peerIk ctx.myIk msg.wire) = γ msg.mac ∧
    ∃ ctx₀ ∈ ctxs, ∃ seed₀, ctx₀.seed? = some seed₀ ∧ γ seed ≠ γ seed₀ ∧
      ((∃ salt₀ ∈ ctx₀.ownSalts ++ honest,
          γ (computeMac (trMsgKeys salt₀ seed₀).macKey ctx₀.peerIk ctx₀.myIk msg.wire) =
            γ msg.mac) ∨
        ∃ peerIk₀ myIk₀ salt₀ w,
          msg.mac = computeMac (trMsgKeys salt₀ seed₀).macKey peerIk₀ myIk₀ w ∧
          γ w = γ msg.wire)

@[expose] def MacTagForgeryOrCollisionKg (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (known : DY.Bytes → Prop) (honest : List DY.Bytes)
    (msg : TRSignalMsg) (ctxs : List TrialCtxKg) : Prop :=
  UnknownSeedMacGuessKg interp S g known honest msg ctxs ∨
    TruncatedMacSeedCollisionKg interp S g honest msg ctxs

@[expose] def RecvCollisionOnKeygen (interp : ExternInterpretation) (ks : KeygenSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (tr : ExecTrace) (vis : List VisEntry)
    (salts : List DY.Bytes) (t : DY.Bytes) : Prop :=
  let known := fun u : DY.Bytes => u.AttackerKnows tr
  match parseTrSignalMsg t with
  | none => MemoCollisionOnKeygen interp ks S g known tr vis [t] []
  | some msg =>
    let ctxs := whisperTrialsKeygen interp ks S g tr msg
    MemoCollisionOnKeygen interp ks S g known tr vis
        (t :: ctxs.flatMap (trialTermsKg salts msg)) [] ∨
      MacTagForgeryOrCollisionKg interp S g known salts msg ctxs

@[expose] def storedRatchetKeysKeygen (ks : KeygenSetup) (tr : ExecTrace) (msg : TRSignalMsg) :
    List DY.Bytes :=
  ((availableStatesKeygen ks tr).flatMap fun st => st.toDRState.recv.map (·.ratchetKey)) ++
    (List.range tr.length).filterMap fun i =>
      match tr.getEventAt DY.Libsignal.TripleRatchet.TREvent i with
      | some (.SkippedKeyStored _ pk n _ _ _) =>
        if ((availableStatesKeygen ks tr).any fun st =>
            (DY.Libsignal.TripleRatchet.findRecvChain st.toDRState.recv pk).isSome) ∧
            n = msg.counter then some pk
        else none
      | _ => none

@[expose] def ReselectsToKg (msg msg' : TRSignalMsg) (rk : DY.Bytes) : Prop :=
  msg'.ratchetKey = rk ∧ msg'.version = msg.version ∧ msg'.counter = msg.counter ∧
    msg'.ciphertext = msg.ciphertext ∧ msg'.pqRatchet = msg.pqRatchet

@[expose] def ReselectCollisionOnKeygen (interp : ExternInterpretation) (ks : KeygenSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (tr : ExecTrace) (vis : List VisEntry)
    (salts : List DY.Bytes) (t : DY.Bytes) : Prop :=
  let γ := gamma interp S g
  ∃ msg, parseTrSignalMsg t = some msg ∧
    ∃ rk ∈ storedRatchetKeysKeygen ks tr msg, γ rk = γ msg.ratchetKey ∧ rk ≠ msg.ratchetKey ∧
      (∃ t' ∈ recvRepresentationsOnKg interp S g tr (γ t),
        ∃ msg', parseTrSignalMsg t' = some msg' ∧ ReselectsToKg msg msg' rk) ∧
      ∀ t' ∈ recvRepresentationsOnKg interp S g tr (γ t),
        ∀ msg', parseTrSignalMsg t' = some msg' → ReselectsToKg msg msg' rk →
          RecvCollisionOnKeygen interp ks S g tr vis salts t'

/-- Representation-scoped Kyber-1024 correctness failure across all `1 + ks.nB` Bob Kyber keys
(`kpkId = 1` last-resort and `kpkId ∈ 2..=ks.nB+1` one-time). -/
@[expose] def KyberMismatchOnKeygen (interp : ExternInterpretation)
    (kemKeyGen : HwBytes → HwBytes × HwBytes) (ks : KeygenSetup) (S : OpaqueSymbolSemantics)
    (g : Ghost) (p : PreKeyFields) (x : PreKeyRepKg) : Prop :=
  ∃ kid pqskTerm seed eTerm ct ss,
    p.kyberPreKeyId = some kid ∧
    bobPqskTerm? ks kid = some pqskTerm ∧
    keygenKyberSeed? ks.coinsB ks.nB kid = some seed ∧
    x.ct = (DY.PQKem.kemEncap (DY.PQKem.kemPk pqskTerm) eTerm).1 ∧
    (gamma interp S g eTerm).length = 32 ∧
    p.kyberCiphertext = some (kyberKey ct) ∧
    (interp kyberEncapsSymbol [(kemKeyGen seed).1, gamma interp S g eTerm]).map
      (fun out => (out.take 1568, out.drop 1568)) = some (ct, ss) ∧
    interp kyberDecapsSymbol [(kemKeyGen seed).2, ct] ≠ some ss

@[expose] def BobSessionStartCollidesOrImplicitRejectsOnKeygen (interp : ExternInterpretation)
    (kemKeyGen : HwBytes → HwBytes × HwBytes) (ks : KeygenSetup) (S : OpaqueSymbolSemantics)
    (g : Ghost) (tr : ExecTrace) (vis : List VisEntry) (salts : List DY.Bytes)
    (p : PreKeyFields) (x : PreKeyRepKg) : Prop :=
  let known := fun u : DY.Bytes => u.AttackerKnows tr
  KyberMismatchOnKeygen interp kemKeyGen ks S g p x ∨
    match parseTrSignalMsg x.msg with
    | none => MemoCollisionOnKeygen interp ks S g known tr vis [x.ek, x.ct, x.msg] []
    | some msg =>
      let ctxs := bobTrialsKeygen ks tr p x msg
      MemoCollisionOnKeygen interp ks S g known tr vis
          ([x.ek, x.ct, x.msg] ++ ctxs.flatMap (trialTermsKg salts msg)) [] ∨
        MacTagForgeryOrCollisionKg interp S g known salts msg ctxs

@[expose] def KnownBaseKeyOnKg (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (tr : ExecTrace) (p : PreKeyFields) : Prop :=
  ∃ ek ∈ bobDoneBaseKeysKg tr, p.baseKey.take 33 = ecKey (gamma interp S g ek)

@[expose] def FreshKyberPreKeyOnKg (interp : ExternInterpretation) (ks : KeygenSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (tr : ExecTrace) (p : PreKeyFields) : Prop :=
  match p.kyberPreKeyId with
  | some kid =>
    if kid = 1#32 then
      ∀ ek ∈ bobDoneLrBaseKeysKg tr, p.baseKey.take 33 ≠ ecKey (gamma interp S g ek)
    else
      match bobPqskTerm? ks kid with
      | some pqskTerm => DY.PQKem.kemPk pqskTerm ∉ bobDonePqPksKg tr
      | none => False
  | none => False

@[expose] def ptEntryAtKg (tr : ExecTrace) : VisEntry :=
  ⟨.pt, [randTerm tr.length 32], .single, none⟩

@[expose] def FitsCmdKg : Step → Cmd → Prop
  | .aliceStart .., .init _ _ => True
  | .messageEncrypt .., .send _ => True
  | .messageEncryptAbort .., .send _ => True
  | .bobStart .., .recv _ => True
  | .messageDecrypt .., .recv _ => True
  | .messageDecryptSkipped .., .recv _ => True
  | _, _ => False

@[expose] def MatchesSetupPeerKg (ks : KeygenSetup) : Step → Prop
  | .aliceStart _ b .. => b = ks.bob
  | .bobStart _ a .. => a = ks.alice
  | _ => True

@[expose] def runWrappedKg (ev : RunEvent) : Bool :=
  match ev.cmd, ev.exit with
  | .send _, some (_, out) => out.head? == some DY.Libsignal.PQXDH.Refinement.wirePrekeyTag
  | .send _, none => false
  | _, _ => ev.input.head? != some wireWhisperTag

@[expose] def inputKindKg (ev : RunEvent) : VisEventKind :=
  match ev.cmd with
  | .send _ => .pt
  | _ => .recv

@[expose] def ReadsFaithfullyKeygen (interp : ExternInterpretation) (ks : KeygenSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (tr : ExecTrace) (v : VisEntry) (b : HwBytes) :
    Prop :=
  match v.layout, v.terms, b with
  | .whisper, [t], _ :: body => t ∈ recvRepresentationsOnKg interp S g tr body
  | .preKeyInner _, [t], b =>
    ∀ p, parsePreKeyWire b = some p → t ∈ recvRepresentationsOnKg interp S g tr p.message
  | .preKeyRecv, ek :: ct :: msg :: _, b =>
    ⟨ek, ct, msg⟩ ∈ preKeyRepresentationsOnKeygen interp ks S g tr b
  | _, _, _ => True

/-- Whether Bob's currently active on-disk session (not cleared since the last exit-0 Bob pre-key
`recv`) matches pre-key wire message `p` for session promotion (`session.rs:97-120`: version 4 and
`alice_base_key = p.baseKey.take 33`). -/
@[expose] def ActiveBobBaseKeyMatchesKg (bobBk : Option HwBytes) (p : PreKeyFields) : Prop :=
  bobBk = some (p.baseKey.take 33) ∧ p.version = 4

@[expose] def PathFaithfulAtKg (interp : ExternInterpretation) (ks : KeygenSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (tr : ExecTrace) (bobBk : Option HwBytes)
    (s : Step) (b : HwBytes) : Prop :=
  ∀ p, parsePreKeyWire b = some p →
    let active := ActiveBobBaseKeyMatchesKg bobBk p
    let known := ∃ ek ∈ bobDoneBaseKeysKg tr, ecKey (gamma interp S g ek) = p.baseKey.take 33
    match s with
    | .messageDecrypt .. | .messageDecryptSkipped .. => active ∧ known
    | .bobStart _ _ kh _ _ _ _ =>
      ¬ active ∧ FreshKyberPreKeyOnKg interp ks S g tr p ∧
      (∀ kid pqskTerm, p.kyberPreKeyId = some kid → bobPqskTerm? ks kid = some pqskTerm →
        ((DY.Libsignal.PQXDH.getKey ks.bob kh.pqspk .pqPrekey).run tr).1 = some pqskTerm) ∧
      (∀ id opkTerm, p.preKeyId = some id → bobOpkTerm? ks id = some opkTerm →
        ∃ h, kh.opk = some h ∧
          ((DY.Libsignal.PQXDH.getKey ks.bob h .oneTimePrekey).run tr).1 = some opkTerm)
    | _ => True

@[expose] def DrawsMatchKeygen (interp : ExternInterpretation)
    (kemKeyGen : HwBytes → HwBytes × HwBytes) (ks : KeygenSetup) (S : OpaqueSymbolSemantics)
    (g : Ghost) (drs : List VisEntry) (coins : HwBytes) : Prop :=
  ∃ pieces : List HwBytes,
    (∀ p ∈ pieces, p ≠ []) ∧ pieces.flatten <+: coins ∧
    List.Forall₂ (fun p v => BytesMatchEntryKeygen interp kemKeyGen ks S g .rng p v) pieces drs

@[expose] def OutputsMatchKeygen (interp : ExternInterpretation)
    (kemKeyGen : HwBytes → HwBytes × HwBytes) (ks : KeygenSetup) (S : OpaqueSymbolSemantics)
    (g : Ghost) (ev : RunEvent) (outs : List VisEntry)
    (initIds : Option BundlePreKeyIdsKg := none) : Prop :=
  match ev.exit, ev.cmd with
  | some (0, out), .send _ =>
    ∃ v, outs = [v] ∧ BytesMatchEntryKeygen interp kemKeyGen ks S g .send out v initIds
  | some (0, out), .recv _ =>
    ∃ v, outs = [v] ∧ BytesMatchEntryKeygen interp kemKeyGen ks S g .accept out v
  | _, _ => outs = []

@[expose] def RunMatchesKeygen (interp : ExternInterpretation)
    (kemKeyGen : HwBytes → HwBytes × HwBytes) (ks : KeygenSetup) (S : OpaqueSymbolSemantics)
    (g : Ghost) (tr : ExecTrace) (s : Step) (ev : RunEvent) (vis : List VisEntry)
    (initIds : Option BundlePreKeyIdsKg := none) (bobBk : Option HwBytes := none) : Prop :=
  s.cls = .party ∧ s.party? = some ev.party ∧ FitsCmdKg s ev.cmd ∧ MatchesSetupPeerKg ks s ∧
    s.ok tr = true ∧ (∃ out, ev.exit = some (0, out)) ∧
    vis = stepView s tr (runWrappedKg ev) ∧
    ∃ inp drs outs, vis = inp :: (drs ++ outs) ∧
      BytesMatchEntryKeygen interp kemKeyGen ks S g (inputKindKg ev) ev.input inp ∧
      DrawsMatchKeygen interp kemKeyGen ks S g drs ev.coins ∧
      OutputsMatchKeygen interp kemKeyGen ks S g ev outs initIds ∧
      ReadsFaithfullyKeygen interp ks S g tr inp ev.input ∧
      PathFaithfulAtKg interp ks S g tr bobBk s ev.input

@[expose] def RunRejectedKg (ev : RunEvent) : Prop := ∀ out, ev.exit ≠ some (0, out)

@[expose] def IsLeakKg : Step → Prop
  | .compromiseIK .. | .compromiseSPK .. | .compromisePQSPK .. | .compromiseOPK .. => True
  | .exposeKey .. | .exposeSpqr .. | .exposeSkipped .. => True
  | _ => False

@[expose] def invertEntryKg (s : Step) (tr : ExecTrace) (layout : VisByteLayout) :
    List VisEntry :=
  ((DY.Libsignal.Composed.Refinement.lastSent tr (s.next tr)).map fun sk =>
    (⟨.leak, [sk], layout, none⟩ : VisEntry)).toList

@[expose] def EnvMatchesKeygen (interp : ExternInterpretation)
    (kemKeyGen : HwBytes → HwBytes × HwBytes) (ks : KeygenSetup) (S : OpaqueSymbolSemantics)
    (g : Ghost) (tr : ExecTrace) (s : Step) (ev : EnvEvent) (vis : List VisEntry) : Prop :=
  match ev with
  | .leak p k =>
    s.cls = .env ∧ IsLeakKg s ∧ (∀ q, s.party? = some q → q = p) ∧
      vis = stepView s tr false ∧
      ∃ v, vis = [v] ∧ BytesMatchEntryKeygen interp kemKeyGen ks S g .leak k v
  | .breakDH => s = .breakDH ∧ vis = []
  | .breakKEM => s = .breakKEM ∧ vis = []
  | .invertDH pk sk =>
    ∃ h, s = .invertDH h ∧ s.ok tr = true ∧
      (tr.getMessageSentAt h).map (gamma interp S g) = some pk ∧
      vis = invertEntryKg s tr .leakRecord ∧
      ∃ v, vis = [v] ∧ BytesMatchEntryKeygen interp kemKeyGen ks S g .leak sk v
  | .invertKEM pk sk =>
    ∃ h, s = .invertKEM h ∧ s.ok tr = true ∧
      (tr.getMessageSentAt h).map (gamma interp S g) = some pk ∧
      vis = invertEntryKg s tr (.leakPq true) ∧
      ∃ v, vis = [v] ∧ BytesMatchEntryKeygen interp kemKeyGen ks S g .leak sk v
  | .registerCorrupt .. => False

@[expose] def nextBundleIdsKg (initIds : Option BundlePreKeyIdsKg) (ev : RunEvent) :
    Option BundlePreKeyIdsKg :=
  match ev.cmd with
  | .init _ _ => some (bundlePreKeyIdsKg ev.input)
  | _ => initIds

/-- Pure transition tracking Bob's active on-disk `current_session.alice_base_key` across
`CliEventKg` events (cleared to `none` on `.clear ks.bob`, set to `some (p.baseKey.take 33)` on
exit-0 Bob pre-key `recv`, unchanged on all other events). -/
@[expose] def nextBobBaseKeyKg (ks : KeygenSetup) (bobBk : Option HwBytes) :
    CliEventKg → Option HwBytes
  | .clear p => if p = ks.bob then none else bobBk
  | .env _ => bobBk
  | .run ev =>
    match ev.exit, ev.cmd with
    | some (0, _), .recv _ =>
      if ev.party = ks.bob then
        match parsePreKeyWire ev.input with
        | some p => some (p.baseKey.take 33)
        | none => bobBk
      else bobBk
    | _, _ => bobBk

/-- Bob's active on-disk `current_session.alice_base_key` after prefix `evs`. -/
@[expose] def activeBobBaseKeyKg (ks : KeygenSetup) (evs : List CliEventKg) : Option HwBytes :=
  evs.foldl (nextBobBaseKeyKg ks) none

inductive MatchesEventsAtKeygen (interp : ExternInterpretation)
    (kemKeyGen : HwBytes → HwBytes × HwBytes) (ks : KeygenSetup) (S : OpaqueSymbolSemantics)
    (g : Ghost) : Option BundlePreKeyIdsKg → Option HwBytes → ExecTrace → List Step →
      List CliEventKg → List VisEntry → Prop
  | nil {initIds : Option BundlePreKeyIdsKg} {bobBk : Option HwBytes} {tr : ExecTrace}
      {ss : List Step} :
      (∀ x ∈ ss, x.cls = .invisible) →
      MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss [] []
  | run1 {initIds : Option BundlePreKeyIdsKg} {bobBk : Option HwBytes} {tr : ExecTrace}
      {pre : List Step} {s : Step} {ss : List Step} {ev : RunEvent}
      {evs : List CliEventKg} {v vs : List VisEntry} :
      (∀ x ∈ pre, x.cls = .invisible) →
      RunMatchesKeygen interp kemKeyGen ks S g (runSteps pre tr) s ev v initIds bobBk →
      MatchesEventsAtKeygen interp kemKeyGen ks S g (nextBundleIdsKg initIds ev)
        (nextBobBaseKeyKg ks bobBk (.run ev)) (s.next (runSteps pre tr)) ss evs vs →
      MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr (pre ++ s :: ss)
        (.run ev :: evs) (v ++ vs)
  | run0 {initIds : Option BundlePreKeyIdsKg} {bobBk : Option HwBytes} {tr : ExecTrace}
      {pre ss : List Step} {ev : RunEvent} {evs : List CliEventKg} {vs : List VisEntry} :
      (∀ x ∈ pre, x.cls = .invisible) →
      RunRejectedKg ev →
      MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk (runSteps pre tr) ss evs vs →
      MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr (pre ++ ss)
        (.run ev :: evs) vs
  | env {initIds : Option BundlePreKeyIdsKg} {bobBk : Option HwBytes} {tr : ExecTrace}
      {pre : List Step} {s : Step} {ss : List Step} {ev : EnvEvent}
      {evs : List CliEventKg} {v vs : List VisEntry} :
      (∀ x ∈ pre, x.cls = .invisible) →
      EnvMatchesKeygen interp kemKeyGen ks S g (runSteps pre tr) s ev v →
      MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk
        (s.next (runSteps pre tr)) ss evs vs →
      MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr (pre ++ s :: ss)
        (.env ev :: evs) (v ++ vs)
  | clear {initIds : Option BundlePreKeyIdsKg} {bobBk : Option HwBytes} {tr : ExecTrace}
      {ss : List Step} {p : Participant} {evs : List CliEventKg} {vs : List VisEntry} :
      MatchesEventsAtKeygen interp kemKeyGen ks S g initIds
        (nextBobBaseKeyKg ks bobBk (.clear p)) tr ss evs vs →
      MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss (.clear p :: evs) vs

abbrev MatchesEventsKeygen (interp : ExternInterpretation)
    (kemKeyGen : HwBytes → HwBytes × HwBytes) (ks : KeygenSetup) (S : OpaqueSymbolSemantics)
    (g : Ghost) : ExecTrace → List Step → List CliEventKg → List VisEntry → Prop :=
  MatchesEventsAtKeygen interp kemKeyGen ks S g none none

/-- Whole-trace explanation for directory-opaque `keygen`-bootstrapped runs: requires both
`KeygenPublicMatches` on the `keygen` bootstrap directories and faithful event-by-event alignment
of all post-boot interactive events `evs`. -/
@[expose] def ExplainsKeygen {Rel : Inputs → Option Outcome → Prop}
    (interp : ExternInterpretation) (kemKeyGen : HwBytes → HwBytes × HwBytes) (ks : KeygenSetup)
    (kb : KeygenBoot Rel ks) (S : OpaqueSymbolSemantics) (g : Ghost)
    (ss : List Step) (vis : List VisEntry) (evs : List CliEventKg) : Prop :=
  KeygenPublicMatches interp ks S kb ∧
  GhostAndSemMatchKeygenSetup interp kemKeyGen ks S g ∧
  GhostWFKeygen ks g vis ∧
  ModelRunWFN ks ss ∧
  MatchesEventsKeygen interp kemKeyGen ks S g (setupTraceN ks) ss evs vis

@[expose] def RecvBodyKg (input b : HwBytes) : Prop :=
  match input with
  | tag :: body =>
    (tag = wireWhisperTag ∧ b = body) ∨ ∃ p, parsePreKeyWire (tag :: body) = some p ∧ b = p.message
  | [] => False

@[expose] def StepReadsCollisionOnKeygen (interp : ExternInterpretation)
    (kemKeyGen : HwBytes → HwBytes × HwBytes) (ks : KeygenSetup) (S : OpaqueSymbolSemantics)
    (g : Ghost) (tr : ExecTrace) (vis₁ : List VisEntry) (salts : List DY.Bytes)
    (input : HwBytes) : Step → Prop
  | .messageDecrypt _ _ msgIdx .. | .messageDecryptSkipped _ _ msgIdx .. =>
    ∃ (b : HwBytes) (t : DY.Bytes), RecvBodyKg input b ∧
      tr.getMessageSentAt msgIdx = some t ∧
      RecvCollisionOnKeygen interp ks S g tr vis₁ salts t
  | .bobStart _ _ _ _ mh .. =>
    ∃ (p : PreKeyFields) (ek ct msg : DY.Bytes),
      parsePreKeyWire input = some p ∧
      tr.getMessageSentAt mh.ek = some ek ∧
      tr.getMessageSentAt mh.ct = some ct ∧
      tr.getMessageSentAt mh.msg = some msg ∧
      KyberMismatchOnKeygen interp kemKeyGen ks S g p ⟨ek, ct, msg⟩
  | _ => False

@[expose] def ReadCollisionKeygen (interp : ExternInterpretation)
    (kemKeyGen : HwBytes → HwBytes × HwBytes) (ks : KeygenSetup) (S : OpaqueSymbolSemantics)
    (g : Ghost) (ss : List Step) (evs : List CliEventKg) : Prop :=
  ∃ (evs₁ : List CliEventKg) (ev : RunEvent) (evs₂ : List CliEventKg) (ss₁ ss₂ : List Step) (m : Step)
    (vis₁ : List VisEntry) (out : HwBytes),
    evs = evs₁ ++ .run ev :: evs₂ ∧ ss = ss₁ ++ m :: ss₂ ∧
    (∃ peer, ev.cmd = .recv peer) ∧ ev.exit = some (0, out) ∧
    MatchesEventsKeygen interp kemKeyGen ks S g (setupTraceN ks) ss₁ evs₁ vis₁ ∧
    StepReadsCollisionOnKeygen interp kemKeyGen ks S g (runTraceN ks ss₁) vis₁
      (honestSaltsOfKeygen ks ss₁) ev.input m

@[expose] def ModelAcceptsTermAfterAttackerSendsKg {Rel : Inputs → Option Outcome → Prop}
    (interp : ExternInterpretation) (kemKeyGen : HwBytes → HwBytes × HwBytes) (ks : KeygenSetup)
    (kb : KeygenBoot Rel ks) (S : OpaqueSymbolSemantics) (g : Ghost)
    (ss : List Step) (evs₁ : List CliEventKg) (ev : RunEvent) (t : DY.Bytes) : Prop :=
  ∃ (ext : List DY.Bytes) (m : Step) (msgIdx : Nat) (g₁ : Ghost) (vis₁ : List VisEntry),
    (∀ x ∈ ext, x.AttackerKnows (runTraceN ks ss)) ∧
    m.decryptMsgIdx? = some msgIdx ∧
    g₁.addr = g.addr ∧ (∀ i, i < (runTraceN ks ss).length → g₁.σ i = g.σ i) ∧
    (runTraceN ks (ss ++ ext.map .network)).getMessageSentAt msgIdx = some t ∧
    ExplainsKeygen interp kemKeyGen ks kb S g₁ (ss ++ ext.map .network ++ [m]) vis₁
      (evs₁ ++ [.run ev])

@[expose] def RepresentationsCollideOrAcceptedCollideKg {Rel : Inputs → Option Outcome → Prop}
    (interp : ExternInterpretation) (kemKeyGen : HwBytes → HwBytes × HwBytes) (ks : KeygenSetup)
    (kb : KeygenBoot Rel ks) (S : OpaqueSymbolSemantics) (evs₁ : List CliEventKg) (g' : Ghost)
    (ss' : List Step) (vis' : List VisEntry) (ev : RunEvent) (b : HwBytes) : Prop :=
  let tr := runTraceN ks ss'
  let salts := honestSaltsOfKeygen ks ss'
  let reps := recvRepresentationsOnKg interp S g' tr b
  let accepts := ModelAcceptsTermAfterAttackerSendsKg interp kemKeyGen ks kb S g' ss' evs₁ ev
  (∀ t ∈ reps, RecvCollisionOnKeygen interp ks S g' tr vis' salts t ∨
      ReselectCollisionOnKeygen interp ks S g' tr vis' salts t) ∨
    ((∃ t ∈ reps, accepts t) ∧
      ∀ t ∈ reps, accepts t → RecvCollisionOnKeygen interp ks S g' tr vis' salts t)

@[expose] def SignalMsgAcceptedOnlyViaCollisionKg {Rel : Inputs → Option Outcome → Prop}
    (interp : ExternInterpretation) (kemKeyGen : HwBytes → HwBytes × HwBytes) (ks : KeygenSetup)
    (kb : KeygenBoot Rel ks) (S : OpaqueSymbolSemantics) (g : Ghost) (ss : List Step)
    (evs₁ : List CliEventKg) (ev : RunEvent) (b : HwBytes) : Prop :=
  (∃ t, t ∈ recvRepresentationsOnKg interp S g (runTraceN ks ss) b) ∧
    ∀ g' ss' vis', ExplainsKeygen interp kemKeyGen ks kb S g' ss' vis' evs₁ →
      ¬ ReadCollisionKeygen interp kemKeyGen ks S g' ss' evs₁ →
      RepresentationsCollideOrAcceptedCollideKg interp kemKeyGen ks kb S evs₁ g' ss' vis' ev b

@[expose] def PreKeyStartCollidesOrRejectsKg {Rel : Inputs → Option Outcome → Prop}
    (interp : ExternInterpretation) (kemKeyGen : HwBytes → HwBytes × HwBytes) (ks : KeygenSetup)
    (kb : KeygenBoot Rel ks) (S : OpaqueSymbolSemantics) (g : Ghost) (ss : List Step)
    (evs₁ : List CliEventKg) (b : HwBytes) (p : PreKeyFields) : Prop :=
  (∃ x, x ∈ preKeyRepresentationsOnKeygen interp ks S g (runTraceN ks ss) b) ∧
    ∀ g' ss' vis', ExplainsKeygen interp kemKeyGen ks kb S g' ss' vis' evs₁ →
      ¬ ReadCollisionKeygen interp kemKeyGen ks S g' ss' evs₁ →
      ∀ x ∈ preKeyRepresentationsOnKeygen interp ks S g' (runTraceN ks ss') b,
        BobSessionStartCollidesOrImplicitRejectsOnKeygen interp kemKeyGen ks S g'
          (runTraceN ks ss') vis' (honestSaltsOfKeygen ks ss') p x

@[expose] def PrefixExplainingGhostsKg {Rel : Inputs → Option Outcome → Prop}
    (interp : ExternInterpretation) (kemKeyGen : HwBytes → HwBytes × HwBytes) (ks : KeygenSetup)
    (kb : KeygenBoot Rel ks) (S : OpaqueSymbolSemantics) (g : Ghost) (ss : List Step)
    (evs₁ : List CliEventKg) : Set Ghost :=
  {g' | g'.σ = g.σ ∧ ∃ vis', ExplainsKeygen interp kemKeyGen ks kb S g' ss vis' evs₁}

@[expose] def NextEventCollidesKeygen {Rel : Inputs → Option Outcome → Prop}
    (interp : ExternInterpretation) (kemKeyGen : HwBytes → HwBytes × HwBytes) (ks : KeygenSetup)
    (kb : KeygenBoot Rel ks) (S : OpaqueSymbolSemantics) (g : Ghost) (ss : List Step)
    (vis : List VisEntry) (evs₁ : List CliEventKg) (ev : RunEvent) : Prop :=
  let tr := runTraceN ks ss
  let bobBk := activeBobBaseKeyKg ks evs₁
  match ev.cmd with
  | .keygen _ _ => False
  | .recv _ =>
    (∃ out, ev.exit = some (0, out)) ∧
    match ev.input with
    | tag :: body =>
      (tag = wireWhisperTag ∧
        SignalMsgAcceptedOnlyViaCollisionKg interp kemKeyGen ks kb S g ss evs₁ ev body) ∨
      (∃ p, parsePreKeyWire (tag :: body) = some p ∧
        ((ActiveBobBaseKeyMatchesKg bobBk p ∧ KnownBaseKeyOnKg interp S g tr p ∧
            p.identityKey.take 33 = ecKey (pubBytes interp (keygenIkSec ks.coinsA)) ∧
            SignalMsgAcceptedOnlyViaCollisionKg interp kemKeyGen ks kb S g ss evs₁ ev p.message) ∨
         (¬ ActiveBobBaseKeyMatchesKg bobBk p ∧ FreshKyberPreKeyOnKg interp ks S g tr p ∧
            PreKeyStartCollidesOrRejectsKg interp kemKeyGen ks kb S g ss evs₁ (tag :: body) p)))
    | [] => False
  | .send _ =>
    let v := ptEntryAtKg tr
    BytesMatchEntryKeygen interp kemKeyGen ks S g .pt ev.input v ∧
      ∀ g' ∈ PrefixExplainingGhostsKg interp kemKeyGen ks kb S g ss evs₁,
        MemoCollisionOnKeygen interp ks S g' (fun u => u.AttackerKnows tr) tr vis v.terms v.terms
  | .init _ _ => False

@[expose] def CollisionAfterExplainedPrefixKeygen {Rel : Inputs → Option Outcome → Prop}
    (interp : ExternInterpretation) (kemKeyGen : HwBytes → HwBytes × HwBytes) (ks : KeygenSetup)
    (kb : KeygenBoot Rel ks) (S : OpaqueSymbolSemantics) (evs : List CliEventKg) : Prop :=
  ∃ (evs₁ : List CliEventKg) (ev : RunEvent) (evs₂ : List CliEventKg) (g : Ghost) (ss : List Step)
    (vis : List VisEntry),
    evs = evs₁ ++ .run ev :: evs₂ ∧
    ExplainsKeygen interp kemKeyGen ks kb S g ss vis evs₁ ∧
    NextEventCollidesKeygen interp kemKeyGen ks kb S g ss vis evs₁ ev

/-- Machine-independent external crypto contracts for directory-opaque `keygen` statements:
`ExternCryptoLawsHold`, canonical X25519 public keys, and rejection of X25519 torsion shifts. -/
@[expose] def X25519PubCanonicalKg (interp : ExternInterpretation) : Prop :=
  ∀ s : HwBytes,
    DY.X25519.leValue (((interp x25519PublicKeySymbol [s]).getD []).map BitVec.toNat) <
      DY.X25519.p25519

@[expose] def ExternContractsHoldKeygen (interp : ExternInterpretation) : Prop :=
  ExternCryptoLawsHold interp ∧ X25519PubCanonicalKg interp ∧
    X25519TorsionShiftsRejected interp

/-- Generic closed-semantics directory-opaque CLI trace refinement over run relation `R` starting
from `emptyDirs` + `KeygenBoot` + `pinPeerIdentity` (zero existential `SetupSymbolSemantics`!). -/
@[expose] def CompRefinesCliKeygen
    (Agree : ExternInterpretation → Prop)
    (kemKeyGen : HwBytes → HwBytes × HwBytes)
    (semOf : ExternInterpretation → OpaqueSymbolSemantics)
    (R : Inputs → Option Outcome → Prop) : Prop :=
  ∀ interp : ExternInterpretation, ExternContractsHoldKeygen interp → Agree interp →
  ∀ ks : KeygenSetup, KeygenSetupWF ks →
  ∀ kb : KeygenBoot R ks,
    let S := semOf interp
    ∀ evs : List CliEventKg,
      CliTracesKeygen R kemKeyGen ks kb.rawDirB (CliTurnKg.init kb.initDirs) evs →
      InvertsGuardedKeygen interp kemKeyGen ks evs →
        (∃ g ss vis, ExplainsKeygen interp kemKeyGen ks kb S g ss vis evs) ∨
          CollisionAfterExplainedPrefixKeygen interp kemKeyGen ks kb S evs

@[expose] def runFnToRelationKg (run : CliRun) : Inputs → Option Outcome → Prop :=
  fun i o => run i = o

end DY.Libsignal.Composed.Refinement.Keygen
