/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Game.GenericGame
public import Computational.Specifications.Game.StatementPqOomFlag
public import Computational.Specifications.Pqxdh.Security.AbstractInSec
public import LibsignalBinary.Specifications.SignalSession.CliElfRun
public import VCVio.EvalDist.ProbabilityNotation

/-!
# `keygen`-Realizable Setups and Opaque Directory Helpers

**Trusted: definitions used by the statement.** Part 1 of `StatementPqKeygen.lean`: `SetupMatchesKeygen`, `cliKeygenTapeLen`, opaque file-map readers, and verbatim `public/` → `bundle/` copying.
-/

set_option autoImplicit false

@[expose] public section

open scoped ENNReal
open OracleComp OracleSpec MeasureTheory

namespace CryptoVerification.E2E

open CryptoGames (Party SMSchemeR)
open CryptoGames.CBC (Plain)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (PublicKey SignalMessage)
open CryptoGames.Ratchet (padOrTruncatePlain)
open CryptoGames.SM (ConfigR GameState)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (coinBytes)
open CryptoVerification.LibsignalTripleRatchetRepr (utf8)
open CryptoVerification.SignalSession (
  Address CliRun Cmd Inputs Outcome addressFile baseKeysFile bundleDir coinsFile identityFile
  identityKeyPairFile lastResortKyberPreKeyFile msgTypePreKey msgTypeWhisper oneTimeKyberPreKeyFile
  oneTimePreKeyFile partyDirs publicIdentityKeyFile publicLastResortKyberPreKeyFile
  publicOneTimeKyberPreKeyFile publicOneTimePreKeyFile publicRegistrationIdFile
  publicSignedPreKeyFile registrationIdFile sessionFile signedPreKeyFile
)
open SignalPqxdh.Security.Abstract (SetupFits32)

/-! ## 1. `keygen`-realizable setups, tape length, and directory paths -/

/-- Setups realizable by stock `libsignal-cli keygen <address> <n>`: 32-bit counters, a single
signed / last-resort Kyber pre-key slot (`N_recv = 1`), and at most `100` one-time pre-keys. -/
def SetupMatchesKeygen (S : SignalPqxdh.Setup) : Prop :=
  SetupFits32 S ∧ S.N_recv = 1 ∧ S.N_opk ≤ 100

/-- Exact coin-tape byte length consumed by `libsignal-cli keygen <address> <n>` under `rand 0.9.5`
(stride-4 `next_u32() as u8` for each 64-byte Kyber-1024 seed): `452 + 352 * n` bytes. -/
def cliKeygenTapeLen (n : Nat) : Nat :=
  452 + 352 * n

/-- Canonical two-party CLI address (`SmDir.partyAddress` without importing `SmDir.lean`). -/
def keygenPartyAddress (P : Party) : Address :=
  ⟨partyAddressName P, 1⟩

/-- Inputs of a `keygen <addr> <n>` call starting from an empty party directory (`partyDirs`) with
coin tape `t` of exact length `452 + 352 * n`. -/
def cliKeygenInputs (addr : Address) (n : Nat)
    (t : List.Vector (BitVec 8) (cliKeygenTapeLen n)) : Inputs :=
  { argv := (Cmd.keygen addr n).argv
    dirs := partyDirs
    files := [(coinsFile, t.toList)]
    stdin := [] }

/-- Candidate relative file paths written by `keygen <addr> <n>` (both private store files and
`public/*` files, plus `last-resort-kyber-pre-keys/1.base-keys`). -/
def cliKeygenAllPaths (n : Nat) : List String :=
  [addressFile, identityKeyPairFile, registrationIdFile,
   signedPreKeyFile 1#32, lastResortKyberPreKeyFile 1#32, baseKeysFile 1#32] ++
  (List.range n).map (fun k => oneTimePreKeyFile (BitVec.ofNat 32 (k + 1))) ++
  (List.range n).map (fun k => oneTimeKyberPreKeyFile (BitVec.ofNat 32 (k + 2))) ++
  [publicIdentityKeyFile, publicRegistrationIdFile,
   publicSignedPreKeyFile 1#32, publicLastResortKyberPreKeyFile 1#32] ++
  (List.range n).map (fun k => publicOneTimePreKeyFile (BitVec.ofNat 32 (k + 1))) ++
  (List.range n).map (fun k => publicOneTimeKyberPreKeyFile (BitVec.ofNat 32 (k + 2)))

/-- Candidate relative file paths retained for party `party` across `init`/`send`/`recv` after
`keygen <addr> <n>`. -/
def cliKeygenPartyPaths (party : Party) (n : Nat) : List String :=
  [identityFile (partyAddressName party.other),
   sessionFile (keygenPartyAddress party.other)] ++
  cliKeygenAllPaths n

/-- Read back present regular files along `paths` from `fs`, omitting missing paths while keeping
empty files. -/
def cliKeygenReadBack (paths : List String)
    (fs : String → Option (List (BitVec 8))) : List (String × List (BitVec 8)) :=
  paths.filterMap fun p => (fs p).map fun bs => (p, bs)

/-- Build CLI `Inputs` for `cmd` from a retained party directory `dir`, extra files, coin bytes,
and `stdin`. -/
def cliKeygenDirInputs (dir : List (String × List (BitVec 8))) (cmd : Cmd)
    (extra : List (String × List (BitVec 8))) (coins stdin : List (BitVec 8)) : Inputs :=
  { argv := cmd.argv
    dirs := partyDirs ++ (match cmd with | .init _ d => [d] | _ => [])
    files := dir ++ extra ++ [(coinsFile, coins)]
    stdin := stdin }

/-! ## 2. Opaque file-map readers and verbatim `public/` → `bundle/` copying -/

/-- Last-entry-wins file lookup in a directory snapshot (matching `filesOf` semantics). -/
def keygenDirLookup (dir : List (String × List (BitVec 8))) (p : String) :
    Option (List (BitVec 8)) :=
  (dir.reverse.find? (·.1 == p)).map (·.2)

/-- Decode a 4-byte little-endian `u32` as `BitVec 32`. -/
def keygenLe32ToBitVec32 : List (BitVec 8) → Option (BitVec 32)
  | [b0, b1, b2, b3] =>
      some (BitVec.ofNat 32
        (b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat))
  | _ => none

/-- Decode a 4-byte little-endian `u32` as `UInt32`. -/
def keygenLe32ToUInt32 (bs : List (BitVec 8)) : Option UInt32 :=
  (keygenLe32ToBitVec32 bs).map UInt32.ofBitVec

/-- Read the 32-byte X25519 identity public key from `public/identity-key` (`0x05 ‖ pk[32]`). -/
def keygenPubIdentityKey? (dir : List (String × List (BitVec 8))) :
    Option SignalPqxdh.Bytes := do
  let bs ← keygenDirLookup dir publicIdentityKeyFile
  if bs.length == 33 && bs[0]? == some 0x05#8 then
    some (toU8 (bs.drop 1))
  else none

/-- Read the 32-bit `registration_id` from `public/registration-id` (4 bytes LE). -/
def keygenPubRegId? (dir : List (String × List (BitVec 8))) : Option (BitVec 32) := do
  let bs ← keygenDirLookup dir publicRegistrationIdFile
  keygenLe32ToBitVec32 bs

/-- Read `(spkId, spkPk[32], spkSig[64])` from `public/signed-pre-keys/1`
(`id[4] ‖ 0x05 ‖ pk[32] ‖ sig[64]`, 101 bytes). -/
def keygenPubSignedPreKey? (dir : List (String × List (BitVec 8))) :
    Option (UInt32 × SignalPqxdh.Bytes × SignalPqxdh.Bytes) := do
  let bs ← keygenDirLookup dir (publicSignedPreKeyFile 1#32)
  if bs.length == 101 && bs[4]? == some 0x05#8 then
    let id ← keygenLe32ToUInt32 (bs.take 4)
    some (id, toU8 ((bs.drop 5).take 32), toU8 (bs.drop 37))
  else none

/-- Read `(kpkId, kpkPk[1568], kpkSig[64])` from `public/last-resort-kyber-pre-keys/1`
(`id[4] ‖ 0x08 ‖ pk[1568] ‖ sig[64]`, 1,637 bytes). -/
def keygenPubLastResortKyber? (dir : List (String × List (BitVec 8))) :
    Option (UInt32 × SignalPqxdh.Bytes × SignalPqxdh.Bytes) := do
  let bs ← keygenDirLookup dir (publicLastResortKyberPreKeyFile 1#32)
  if bs.length == 1637 && bs[4]? == some 0x08#8 then
    let id ← keygenLe32ToUInt32 (bs.take 4)
    some (id, toU8 ((bs.drop 5).take 1568), toU8 (bs.drop 1573))
  else none

/-- Read `(opkId, opkPk[32])` from `public/one-time-pre-keys/<id>`
(`id[4] ‖ 0x05 ‖ pk[32]`, 37 bytes). -/
def keygenPubOneTimePreKey? (dir : List (String × List (BitVec 8))) (id : Nat) :
    Option (UInt32 × SignalPqxdh.Bytes) := do
  let bs ← keygenDirLookup dir (publicOneTimePreKeyFile (BitVec.ofNat 32 id))
  if bs.length == 37 && bs[4]? == some 0x05#8 then
    let idU32 ← keygenLe32ToUInt32 (bs.take 4)
    some (idU32, toU8 (bs.drop 5))
  else none

/-- Extract the clamped 32-byte identity private scalar from `identity-key-pair` (69 bytes:
`0x0a 0x21 0x05 pk[32] 0x12 0x20 sk[32]`), without importing `RecordCodecs/Proto.lean`. -/
def keygenPrivIdentitySk? (dir : List (String × List (BitVec 8))) :
    Option SignalPqxdh.Bytes := do
  let bs ← keygenDirLookup dir identityKeyPairFile
  if bs.length == 69 && bs[0]? == some 0x0a#8 && bs[1]? == some 0x21#8 &&
      bs[35]? == some 0x12#8 && bs[36]? == some 0x20#8 then
    some (toU8 ((bs.drop 37).take 32))
  else none

/-- Extract the clamped 32-byte signed pre-key private scalar from `signed-pre-keys/1` (137 bytes:
`0x08 0x01 0x12 0x21 0x05 pk[32] 0x1a 0x20 sk[32] 0x22 0x40 sig[64]`). -/
def keygenPrivSignedPreKeySk? (dir : List (String × List (BitVec 8))) :
    Option SignalPqxdh.Bytes := do
  let bs ← keygenDirLookup dir (signedPreKeyFile 1#32)
  if bs.length == 137 && bs[0]? == some 0x08#8 && bs[1]? == some 0x01#8 &&
      bs[37]? == some 0x1a#8 && bs[38]? == some 0x20#8 then
    some (toU8 ((bs.drop 39).take 32))
  else none

/-- Extract the clamped 32-byte one-time pre-key private scalar from `one-time-pre-keys/<id>`
(`1 ≤ id ≤ 100`, 71 bytes: `0x08 <id> 0x12 0x21 0x05 pk[32] 0x1a 0x20 sk[32]`). -/
def keygenPrivOneTimePreKeySk? (dir : List (String × List (BitVec 8))) (id : Nat) :
    Option SignalPqxdh.Bytes := do
  let bs ← keygenDirLookup dir (oneTimePreKeyFile (BitVec.ofNat 32 id))
  if bs.length == 71 && bs[0]? == some 0x08#8 && bs[37]? == some 0x1a#8 &&
      bs[38]? == some 0x20#8 then
    some (toU8 ((bs.drop 39).take 32))
  else none

/-- Extract the 3,168-byte last-resort Kyber-1024 secret key from `last-resort-kyber-pre-keys/1`
(4,812 bytes: `0x08 0x01 0x12 0xa1 0x0c 0x08 pk[1568] 0x1a 0xe1 0x18 0x08 sk[3168] ...`). -/
def keygenPrivLastResortKyberSk? (dir : List (String × List (BitVec 8))) :
    Option SignalPqxdh.Bytes := do
  let bs ← keygenDirLookup dir (lastResortKyberPreKeyFile 1#32)
  if bs.length == 4812 && bs[0]? == some 0x08#8 && bs[1]? == some 0x01#8 &&
      bs[1574]? == some 0x1a#8 && bs[1575]? == some 0xe1#8 && bs[1576]? == some 0x18#8 &&
      bs[1577]? == some 0x08#8 then
    some (toU8 ((bs.drop 1578).take 3168))
  else none

/-- Assemble `"bundle/"` by verbatim raw-byte file copy from a party's `keygen`-produced `public/`
files (`cli/src/public.rs:18-22`), selecting last-resort Kyber pre-key `1` and optionally one-time
pre-key `opkId`. Zero protobuf encoding or `PqDir` dependency. -/
def copyPublicBundle (dir : List (String × List (BitVec 8)))
    (opkId? : Option UInt32) : Option (List (String × List (BitVec 8))) := do
  let ik ← keygenDirLookup dir publicIdentityKeyFile
  let reg ← keygenDirLookup dir publicRegistrationIdFile
  let spk ← keygenDirLookup dir (publicSignedPreKeyFile 1#32)
  let kpk ← keygenDirLookup dir (publicLastResortKyberPreKeyFile 1#32)
  let opkEntries ← match opkId? with
    | none => some []
    | some id => do
        let f ← keygenDirLookup dir (publicOneTimePreKeyFile id.toBitVec)
        some [(bundleDir ++ "/one-time-pre-key", f)]
  some ([(bundleDir ++ "/identity-key", ik),
         (bundleDir ++ "/registration-id", reg),
         (bundleDir ++ "/signed-pre-key", spk),
         (bundleDir ++ "/kyber-pre-key", kpk)] ++ opkEntries)

end CryptoVerification.E2E
