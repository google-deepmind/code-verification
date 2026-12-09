/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Specifications.Refinement.Statement.KeygenTape

/-!
# Directory-Opaque CLI `keygen` Boot and Bundle Assembly

**Trusted in part.** Part 2 of `Symbolic/Specifications/Refinement/Statement.lean`: directory-opaque bootstrap (`KeygenBoot`), out-of-band identity pinning (`pinPeerIdentity`), and raw bundle assembly (`bundleFromPublic`).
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

end DY.Libsignal.Composed.Refinement.Keygen
