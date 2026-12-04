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
public import LibsignalBinary.Specifications.LibsignalSpqrV1.KemFailFind
public import LibsignalBinary.Specifications.SignalSession.CliElfRun
public import VCVio.EvalDist.ProbabilityNotation

/-!
# Directory-Opaque CLI Security Game with `libsignal-cli keygen` (`StatementPqKeygen`)

**Trusted: the statement.** Read with `Run.lean`, `CliElfRun.lean`, `PqxdhModelLink.lean`, and
`GenericGame.lean`. Its import closure contains nothing from `ReductionDsl/`, `CliElf.lean`,
`PqDir.lean`, `PqDirNoMatch.lean`, `RecordCodecs/Proto.lean`, `SmDir.lean`, or `CliBinaryPq.lean`
(checked by `scripts/check_dsl_free_closure.py` and `scripts/TrustedClosure.lean`).

Defines the `keygen`-backed multi-session CLI security experiment `cliPqExpWithKeygen` over setups
realizable by stock `libsignal-cli keygen <address> <n>` (`SetupMatchesKeygen S`: `SetupFits32 S`,
`S.N_recv = 1`, `S.N_opk ≤ 100`):
* On `.initPrin u`, the game starts from an empty directory (`partyDirs`) with a uniform
  `452 + 352 * S.N_opk`-byte coin tape (`cliKeygenTapeLen`) and invokes `run` on
  `Cmd.keygen (keygenPartyAddress .B) S.N_opk`, caching the resulting party directory `dir_u`.
* `.genSPK u j` and `.genOPK u j o` read the signed pre-key (`id = 1`), last-resort Kyber pre-key
  (`id = 1`), and one-time X25519 pre-keys (`id = 1..=S.N_opk`) directly from `dir_u`'s `public/`
  files without exposing `public/one-time-kyber-pre-keys/*`.
* `.corruptIK u` and `.revealSpkSk u j` return the clamped 32-byte private scalars written by
  `keygen` into `identity-key-pair` and `signed-pre-keys/1`.
* `.startDR sid` builds `"bundle/"` by verbatim file copy from the responder's `public/` directory
  (`copyPublicBundle`), seeds Alice and Bob directly from their `keygen`-produced directories with
  out-of-band identity pinning (`public/identity-key → identities/<peer>`), and invokes `run` on
  `init <Bob> bundle` (`192` coin bytes), with zero calls to `encodeDir` or `RecordCodecs/Proto`.
* Also defines the input-logged experiment `cliPqxdhExpFlaggedWithKeygen`, excused-abort probability
  `CliPqxdhWithKeygenFlagProb` / `withExcusedAbortTermWithKeygen`, and `CliKemFailProbWithKeygen`.
-/

set_option autoImplicit false

public section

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
@[expose] def SetupMatchesKeygen (S : SignalPqxdh.Setup) : Prop :=
  SetupFits32 S ∧ S.N_recv = 1 ∧ S.N_opk ≤ 100

/-- Exact coin-tape byte length consumed by `libsignal-cli keygen <address> <n>` under `rand 0.9.5`
(stride-4 `next_u32() as u8` for each 64-byte Kyber-1024 seed): `452 + 352 * n` bytes. -/
@[expose] def cliKeygenTapeLen (n : Nat) : Nat :=
  452 + 352 * n

/-- Canonical two-party CLI address (`SmDir.partyAddress` without importing `SmDir.lean`). -/
@[expose] def keygenPartyAddress (P : Party) : Address :=
  ⟨partyAddressName P, 1⟩

/-- Inputs of a `keygen <addr> <n>` call starting from an empty party directory (`partyDirs`) with
coin tape `t` of exact length `452 + 352 * n`. -/
@[expose] def cliKeygenInputs (addr : Address) (n : Nat)
    (t : List.Vector (BitVec 8) (cliKeygenTapeLen n)) : Inputs :=
  { argv := (Cmd.keygen addr n).argv
    dirs := partyDirs
    files := [(coinsFile, t.toList)]
    stdin := [] }

/-- Candidate relative file paths written by `keygen <addr> <n>` (both private store files and
`public/*` files, plus `last-resort-kyber-pre-keys/1.base-keys`). -/
@[expose] def cliKeygenAllPaths (n : Nat) : List String :=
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
@[expose] def cliKeygenPartyPaths (party : Party) (n : Nat) : List String :=
  [identityFile (partyAddressName party.other),
   sessionFile (keygenPartyAddress party.other)] ++
  cliKeygenAllPaths n

/-- Read back present regular files along `paths` from `fs`, omitting missing paths while keeping
empty files. -/
@[expose] def cliKeygenReadBack (paths : List String)
    (fs : String → Option (List (BitVec 8))) : List (String × List (BitVec 8)) :=
  paths.filterMap fun p => (fs p).map fun bs => (p, bs)

/-- Build CLI `Inputs` for `cmd` from a retained party directory `dir`, extra files, coin bytes,
and `stdin`. -/
@[expose] def cliKeygenDirInputs (dir : List (String × List (BitVec 8))) (cmd : Cmd)
    (extra : List (String × List (BitVec 8))) (coins stdin : List (BitVec 8)) : Inputs :=
  { argv := cmd.argv
    dirs := partyDirs ++ (match cmd with | .init _ d => [d] | _ => [])
    files := dir ++ extra ++ [(coinsFile, coins)]
    stdin := stdin }

/-! ## 2. Opaque file-map readers and verbatim `public/` → `bundle/` copying -/

/-- Last-entry-wins file lookup in a directory snapshot (matching `filesOf` semantics). -/
@[expose] def keygenDirLookup (dir : List (String × List (BitVec 8))) (p : String) :
    Option (List (BitVec 8)) :=
  (dir.reverse.find? (·.1 == p)).map (·.2)

/-- Decode a 4-byte little-endian `u32` as `BitVec 32`. -/
@[expose] def keygenLe32ToBitVec32 : List (BitVec 8) → Option (BitVec 32)
  | [b0, b1, b2, b3] =>
      some (BitVec.ofNat 32
        (b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat))
  | _ => none

/-- Decode a 4-byte little-endian `u32` as `UInt32`. -/
@[expose] def keygenLe32ToUInt32 (bs : List (BitVec 8)) : Option UInt32 :=
  (keygenLe32ToBitVec32 bs).map UInt32.ofBitVec

/-- Read the 32-byte X25519 identity public key from `public/identity-key` (`0x05 ‖ pk[32]`). -/
@[expose] def keygenPubIdentityKey? (dir : List (String × List (BitVec 8))) :
    Option SignalPqxdh.Bytes := do
  let bs ← keygenDirLookup dir publicIdentityKeyFile
  if bs.length == 33 && bs[0]? == some 0x05#8 then
    some (toU8 (bs.drop 1))
  else none

/-- Read the 32-bit `registration_id` from `public/registration-id` (4 bytes LE). -/
@[expose] def keygenPubRegId? (dir : List (String × List (BitVec 8))) : Option (BitVec 32) := do
  let bs ← keygenDirLookup dir publicRegistrationIdFile
  keygenLe32ToBitVec32 bs

/-- Read `(spkId, spkPk[32], spkSig[64])` from `public/signed-pre-keys/1`
(`id[4] ‖ 0x05 ‖ pk[32] ‖ sig[64]`, 101 bytes). -/
@[expose] def keygenPubSignedPreKey? (dir : List (String × List (BitVec 8))) :
    Option (UInt32 × SignalPqxdh.Bytes × SignalPqxdh.Bytes) := do
  let bs ← keygenDirLookup dir (publicSignedPreKeyFile 1#32)
  if bs.length == 101 && bs[4]? == some 0x05#8 then
    let id ← keygenLe32ToUInt32 (bs.take 4)
    some (id, toU8 ((bs.drop 5).take 32), toU8 (bs.drop 37))
  else none

/-- Read `(kpkId, kpkPk[1568], kpkSig[64])` from `public/last-resort-kyber-pre-keys/1`
(`id[4] ‖ 0x08 ‖ pk[1568] ‖ sig[64]`, 1,637 bytes). -/
@[expose] def keygenPubLastResortKyber? (dir : List (String × List (BitVec 8))) :
    Option (UInt32 × SignalPqxdh.Bytes × SignalPqxdh.Bytes) := do
  let bs ← keygenDirLookup dir (publicLastResortKyberPreKeyFile 1#32)
  if bs.length == 1637 && bs[4]? == some 0x08#8 then
    let id ← keygenLe32ToUInt32 (bs.take 4)
    some (id, toU8 ((bs.drop 5).take 1568), toU8 (bs.drop 1573))
  else none

/-- Read `(opkId, opkPk[32])` from `public/one-time-pre-keys/<id>`
(`id[4] ‖ 0x05 ‖ pk[32]`, 37 bytes). -/
@[expose] def keygenPubOneTimePreKey? (dir : List (String × List (BitVec 8))) (id : Nat) :
    Option (UInt32 × SignalPqxdh.Bytes) := do
  let bs ← keygenDirLookup dir (publicOneTimePreKeyFile (BitVec.ofNat 32 id))
  if bs.length == 37 && bs[4]? == some 0x05#8 then
    let idU32 ← keygenLe32ToUInt32 (bs.take 4)
    some (idU32, toU8 (bs.drop 5))
  else none

/-- Extract the clamped 32-byte identity private scalar from `identity-key-pair` (69 bytes:
`0x0a 0x21 0x05 pk[32] 0x12 0x20 sk[32]`), without importing `RecordCodecs/Proto.lean`. -/
@[expose] def keygenPrivIdentitySk? (dir : List (String × List (BitVec 8))) :
    Option SignalPqxdh.Bytes := do
  let bs ← keygenDirLookup dir identityKeyPairFile
  if bs.length == 69 && bs[0]? == some 0x0a#8 && bs[1]? == some 0x21#8 &&
      bs[35]? == some 0x12#8 && bs[36]? == some 0x20#8 then
    some (toU8 ((bs.drop 37).take 32))
  else none

/-- Extract the clamped 32-byte signed pre-key private scalar from `signed-pre-keys/1` (137 bytes:
`0x08 0x01 0x12 0x21 0x05 pk[32] 0x1a 0x20 sk[32] 0x22 0x40 sig[64]`). -/
@[expose] def keygenPrivSignedPreKeySk? (dir : List (String × List (BitVec 8))) :
    Option SignalPqxdh.Bytes := do
  let bs ← keygenDirLookup dir (signedPreKeyFile 1#32)
  if bs.length == 137 && bs[0]? == some 0x08#8 && bs[1]? == some 0x01#8 &&
      bs[37]? == some 0x1a#8 && bs[38]? == some 0x20#8 then
    some (toU8 ((bs.drop 39).take 32))
  else none

/-- Extract the clamped 32-byte one-time pre-key private scalar from `one-time-pre-keys/<id>`
(`1 ≤ id ≤ 100`, 71 bytes: `0x08 <id> 0x12 0x21 0x05 pk[32] 0x1a 0x20 sk[32]`). -/
@[expose] def keygenPrivOneTimePreKeySk? (dir : List (String × List (BitVec 8))) (id : Nat) :
    Option SignalPqxdh.Bytes := do
  let bs ← keygenDirLookup dir (oneTimePreKeyFile (BitVec.ofNat 32 id))
  if bs.length == 71 && bs[0]? == some 0x08#8 && bs[37]? == some 0x1a#8 &&
      bs[38]? == some 0x20#8 then
    some (toU8 ((bs.drop 39).take 32))
  else none

/-- Extract the 3,168-byte last-resort Kyber-1024 secret key from `last-resort-kyber-pre-keys/1`
(4,812 bytes: `0x08 0x01 0x12 0xa1 0x0c 0x08 pk[1568] 0x1a 0xe1 0x18 0x08 sk[3168] ...`). -/
@[expose] def keygenPrivLastResortKyberSk? (dir : List (String × List (BitVec 8))) :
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
@[expose] def copyPublicBundle (dir : List (String × List (BitVec 8)))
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

/-! ## 3. Party states, promoted instances, and driver state -/

/-- Per-party state in a promoted `keygen`-backed CLI instance (`DEV-CLI18`): leaked `BinState`
session record `bin`, candidate readback paths `paths`, and retained directory snapshot `dir`. -/
structure KeygenCliPartyState where
  bin : BinState
  paths : List String
  dir : List (String × List (BitVec 8))
  deriving DecidableEq

/-- Promoted Double Ratchet instance in the `keygen`-backed CLI game (no `LocalIdentity`,
`ResponderPreKeySecrets`, or `encodeDir`). -/
structure KeygenCliInst (S : SignalPqxdh.Setup) (l : Nat) where
  sid : SignalPqxdh.SessionId S
  hdr : SignalPqxdh.HandshakeHdr
  idBBytes : SignalPqxdh.Bytes
  respSlot : Fin S.N_id × Fin S.N_recv
  regIdA : BitVec 32
  regIdB : BitVec 32
  gs : Option (GameState KeygenCliPartyState (Plain l) Bytes)

/-- Driver state of the `keygen`-backed CLI game. -/
structure KeygenCliDriverState (S : SignalPqxdh.Setup) (l : Nat)
    extends ModelDriverBase S where
  prinDirs : List (Fin S.N_id × List (String × List (BitVec 8))) := []
  prinRegIds : List (Fin S.N_id × BitVec 32) := []
  insts : List (KeygenCliInst S l) := []
  instMeta : List (ModelDriverInstanceMeta S) := []
  initTapes : List (SignalPqxdh.SessionId S × Fin S.N_id × SignalPqxdh.PreKeyBundleInput ×
    List.Vector (BitVec 8) 160) := []
  corrPrins : List (Fin S.N_id) := []
  revealedSpks : List (Fin S.N_id × Fin S.N_recv) := []
  consumedOpks : List (Fin S.N_id × Fin S.N_recv × Fin S.N_opk) := []

/-- Monad transformer of the `keygen`-backed CLI driver over `M`. -/
abbrev KeygenCliDrvMT (S : SignalPqxdh.Setup) (l : Nat) (M : Type → Type) :=
  StateT (KeygenCliDriverState S l) (StateT (SignalPqxdh.KeyIndState S) M)

/-- `ProbComp` specialization of `KeygenCliDrvMT`. -/
abbrev KeygenCliDrvM (S : SignalPqxdh.Setup) (l : Nat) :=
  KeygenCliDrvMT S l ProbComp

/-- Lift a pure `CliRun` into `ProbComp`. -/
@[expose] def cliKeygenRunPure (run : CliRun) (i : Inputs) : ProbComp (Option Outcome) :=
  pure (run i)

/-- Ciphertext length gate (`DEV-CLI14`). -/
@[expose] def cliKeygenLenOk (c : List (BitVec 8)) : Bool :=
  shortCiphertext c &&
  match bhDecodePreKeyMsgE c with
  | some m => decide (m.inner.length + 2048 < 2 ^ 32)
  | none => true

/-- Map `f` over the per-party states of an `GameState`, keeping all metadata unchanged. -/
@[expose] def cliKeygenMapGameState {St' St Msg C : Type} (f : St' → St)
    (gs : GameState St' Msg C) : GameState St Msg C :=
  { st := fun P => f (gs.st P)
    epoch := gs.epoch
    idx := gs.idx
    tL := gs.tL
    trans := gs.trans
    chall := gs.chall
    comp := gs.comp
    maxAcc := gs.maxAcc
    b := gs.b
    win := gs.win
    leaks := gs.leaks }

/-- Lift `bhConfigSpkS` (`ConfigR BinState Msg Bytes`) to `KeygenCliPartyState`. -/
@[expose] def cliKeygenConfigSpkS {Pt : Type} (decT : PublicKey → Option Pt)
    (encT : Pt → PublicKey) {Msg : Type} : ConfigR KeygenCliPartyState Msg Bytes :=
  let c := bhConfigSpkS (Msg := Msg) decT encT
  let toBin : GameState KeygenCliPartyState Msg Bytes → GameState BinState Msg Bytes :=
    cliKeygenMapGameState (fun _ => ⟨.A, [], ⟨0, []⟩⟩)
  { base := c.base
    r1 := c.r1
    must := fun gs => c.must (toBin gs)
    sendOK := fun gs => c.sendOK (toBin gs)
    corrOK := fun gs => c.corrOK (toBin gs)
    injOK := c.injOK }

/-- Inputs for `send <peer>` from retained `KeygenCliPartyState`. -/
abbrev cliKeygenSendInp (s : KeygenCliPartyState) (m : List (BitVec 8))
    (rs : BitVec 512) : Inputs :=
  cliKeygenDirInputs s.dir (.send (keygenPartyAddress s.bin.party.other)) [] (coinBytes rs) m

/-- Inputs for `recv <peer>` from retained `KeygenCliPartyState`. -/
abbrev cliKeygenRecvInp (s : KeygenCliPartyState) (c : List (BitVec 8))
    (rc : BitVec 256) : Inputs :=
  cliKeygenDirInputs s.dir (.recv (keygenPartyAddress s.bin.party.other)) [] (keyToBytes32 rc) c

/-- Inputs for Alice's `init <Bob> bundle` from retained directory `dirA` and verbatim bundle
files `bundleFiles`. -/
abbrev cliKeygenInitInp (dirA bundleFiles : List (String × List (BitVec 8)))
    (t : List.Vector (BitVec 8) initiateTapeLen) : Inputs :=
  cliKeygenDirInputs dirA (.init (keygenPartyAddress .B) bundleDir) bundleFiles t.toList []

/-! ## 4. Single-call CLI steps (`init`, `send`, `recv`) -/

/-- Extract `(cliKeygenReadBack paths fs, sessions/<peer>, stdout)` on `exited 0`, or `none` on
any other outcome (`DEV-CLI18`). -/
@[expose] def cliKeygenAfter (P : Party) (paths : List String) :
    Option Outcome → Option (List (String × List (BitVec 8)) × List (BitVec 8) × List (BitVec 8))
  | some (.exited 0 out fs) =>
      some (cliKeygenReadBack paths fs, (fs (sessionFile (keygenPartyAddress P.other))).getD [], out)
  | _ => none

/-- Run Alice's `init <Bob> bundle` call via `runM`, returning her initial `KeygenCliPartyState`
on `exited 0`. -/
@[expose] def cliKeygenInitM {M : Type → Type} [Monad M] (runM : Inputs → M (Option Outcome))
    (pathsA : List String) (dirA bundleFiles : List (String × List (BitVec 8)))
    (spkPub : List.Vector (BitVec 8) 32) (t : List.Vector (BitVec 8) initiateTapeLen) :
    M (Option KeygenCliPartyState) :=
  (fun out =>
    (cliKeygenAfter .A pathsA out).map fun (dir', recA, _) =>
      { bin := { party := .A, bytes := recA, epochs := { epoch := 0, chains := [(⟨spkPub⟩, 0)] } }
        paths := pathsA
        dir := dir' }) <$> runM (cliKeygenInitInp dirA bundleFiles t)

/-- Run `send <peer>` on `s.dir` via `runM`. -/
@[expose] def cliKeygenSendM {M : Type → Type} [Monad M] (runM : Inputs → M (Option Outcome))
    (s : KeygenCliPartyState) (m : List (BitVec 8)) (rs : BitVec 512) :
    M (KeygenCliPartyState × List (BitVec 8)) :=
  (fun out =>
    match cliKeygenAfter s.bin.party s.paths out with
    | some (dir', recB, wire) =>
        ({ bin := { party := s.bin.party, bytes := recB, epochs := s.bin.epochs.send s.bin.party }
           paths := s.paths
           dir := dir' }, wire)
    | none => (s, [])) <$> runM (cliKeygenSendInp s m rs)

/-- Run `recv <peer>` on `s.dir` via `runM`. -/
@[expose] def cliKeygenRecvM {M : Type → Type} [Monad M] (runM : Inputs → M (Option Outcome))
    (s : KeygenCliPartyState) (c : List (BitVec 8)) (rc : BitVec 256) :
    M (Option (KeygenCliPartyState × Nat × Nat × List (BitVec 8))) :=
  (fun out =>
    (cliKeygenAfter s.bin.party s.paths out).map fun (dir', recB, pt) =>
      match (bhWireInnerBytes c).map (SignalMessage.tryFrom protoSignalCodec) with
      | some (.ok msg) =>
          let (t, ep') := s.bin.epochs.recv msg.senderRatchetKey
          ({ bin := { party := s.bin.party, bytes := recB, epochs := ep' }
             paths := s.paths, dir := dir' }, t, msg.counter.toNat + 1, pt)
      | _ =>
          ({ bin := { party := s.bin.party, bytes := recB, epochs := s.bin.epochs }
             paths := s.paths, dir := dir' }, s.bin.epochs.epoch, 0, pt)) <$>
    runM (cliKeygenRecvInp s c rc)

/-- Receive step of a promoted `keygen`-backed instance (`DEV-CLI13`, `DEV-CLI14`). -/
@[expose] def cliKeygenReceiveM {M : Type → Type} [Monad M] (runM : Inputs → M (Option Outcome))
    (l : Nat) (regIdA : BitVec 32) (hdr : SignalPqxdh.HandshakeHdr)
    (s : KeygenCliPartyState) (c : List (BitVec 8)) (rc : BitVec 256) :
    M (Option (KeygenCliPartyState × Nat × Nat × Plain l)) :=
  let call := fun _ : Unit =>
    (fun r => r.map fun x => (x.1, x.2.1, x.2.2.1, padOrTruncatePlain l x.2.2.2)) <$>
      cliKeygenRecvM runM s c rc
  if !cliKeygenLenOk c then pure none
  else
    match s.bin.party with
    | .A => if c.head? == some msgTypePreKey then pure none else call ()
    | .B =>
      match bhDecodePreKeyMsgE c with
      | some m =>
        if s.bin.bytes.isEmpty || s.bin.epochs.epoch == 0 then
          if c == msgTypePreKey :: (bhExpectedPreKeyMsg regIdA hdr m.inner).bytes then call ()
          else pure none
        else if bhHdrOfPreKeyMsg m == hdr then call ()
        else pure none
      | none =>
        if s.bin.bytes.isEmpty || s.bin.epochs.epoch == 0 then pure none
        else if c.head? == some msgTypeWhisper then call ()
        else pure none

/-- Monadic `SMSchemeRM` of a promoted `keygen`-backed instance. -/
@[expose] def cliKeygenSchemeM {M : Type → Type} [Monad M] (runM : Inputs → M (Option Outcome))
    (l : Nat) (regIdA : BitVec 32) (hdr : SignalPqxdh.HandshakeHdr)
    (stA0 stB0 : KeygenCliPartyState) :
    SMSchemeRM M Unit KeygenCliPartyState (Plain l) (BitVec 512) (BitVec 256) Bytes where
  initA _ := stA0
  initB _ := stB0
  send s m rs := cliKeygenSendM runM s m.toList rs
  receive s c rc := cliKeygenReceiveM runM l regIdA hdr s c rc

/-! ## 5. Guards, freshness bookkeeping, and `KeyInd` oracle backed by `cliRun keygen` -/

/-- Whether `bnd.opkB?` matches a mirrored 1-based OPK (`id = o.val + 1`) of `(u, j)`. -/
@[expose] def keygenBaseOpkOk {S : SignalPqxdh.Setup} (ds : ModelDriverBase S)
    (u : Fin S.N_id) (j : Fin S.N_recv) (bnd : SignalPqxdh.PreKeyBundleInput) : Bool :=
  match bnd.opkB? with
  | none => true
  | some (opkId, opkPk) =>
      ds.opks.any (fun ((u', j', o), pk) =>
        u' == u && j' == j && UInt32.ofNat (o.val + 1) == opkId &&
        o.val + 1 == opkId.toNat && pk == opkPk)

/-- Whether OPK `(u, j, o)` (1-based `opkId = o.val + 1`) is already allocated to a promoted
Double Ratchet instance (`DEV-C20`). -/
@[expose] def keygenOpkRespPromoted {S : SignalPqxdh.Setup}
    (instMeta : List (ModelDriverInstanceMeta S))
    (u : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) : Bool :=
  instMeta.any (fun im =>
    im.respPrin == some u && im.respSpkIdx == some j &&
      match im.instOpkId? with | some opkId => opkId.toNat == o.val + 1 | none => false)

/-- Whether `bnd.opkB?` (if present, 1-based `opkId = o.val + 1`) has not yet been consumed by
either an already-promoted DR instance (`instMeta`) or a prior `acceptOPK` query (`consumedOpks`)
(`DEV-C20`). -/
@[expose] def keygenOpkAvailable {S : SignalPqxdh.Setup}
    (instMeta : List (ModelDriverInstanceMeta S))
    (consumedOpks : List (Fin S.N_id × Fin S.N_recv × Fin S.N_opk))
    (u : Fin S.N_id) (j : Fin S.N_recv)
    (bnd : SignalPqxdh.PreKeyBundleInput) : Bool :=
  match bnd.opkB? with
  | none => true
  | some (opkId, _) =>
      !instMeta.any (fun im =>
          im.respPrin == some u && im.respSpkIdx == some j && im.instOpkId? == some opkId) &&
      !consumedOpks.any (fun (u', j', o) =>
          u' == u && j' == j && o.val + 1 == opkId.toNat)

/-- Session-promotion guard for `startDR sid` using 1-based `keygen` pre-key IDs
(`spkId = j.val + 1`, `pqspkId = j.val + 1`, `opkId = o.val + 1`). -/
@[expose] def keygenDrvGuard {S : SignalPqxdh.Setup} {l : Nat}
    (ds : KeygenCliDriverState S l) (sid : SignalPqxdh.SessionId S) :
    Option (SignalPqxdh.HandshakeHdr × SignalPqxdh.PreKeyBundleInput ×
      (Fin S.N_id × Fin S.N_recv)) :=
  if ds.insts.any (fun bi => bi.sid == sid) then none
  else
    match ds.sends.find? (fun (s, _, _) => s == sid) with
    | none => none
    | some (_, bnd, hdr) =>
      if ds.insts.any (fun bi => bi.hdr.ekAPk == hdr.ekAPk) then none
      else
        match ds.bundles.find? (fun ((_, j), (spkB, pqspkB)) =>
            spkB == bnd.spkB && pqspkB == bnd.pqspkB &&
            hdr.spkId == UInt32.ofNat (j.val + 1) &&
            hdr.pqspkId == UInt32.ofNat (j.val + 1)) with
        | none => none
        | some ((u, j), _) =>
          if ds.prins.any (fun (u', pk) => u' == u && pk == bnd.ikB) &&
             keygenBaseOpkOk ds.toModelDriverBase u j bnd &&
             keygenOpkAvailable ds.instMeta ds.consumedOpks u j bnd &&
             (bnd.opkB?.isSome || !ds.corrPrins.contains u) then
            some (hdr, bnd, (u, j))
          else none

/-- Whether the initiator identity key of promoted instance `bi` belongs to a corrupted principal. -/
@[expose] def keygenInstIkACorrupted {S : SignalPqxdh.Setup} {l : Nat}
    (ds : KeygenCliDriverState S l) (bi : KeygenCliInst S l) : Bool :=
  (match bhDrvSessionInitPrin? bi.sid with | some u => ds.corrPrins.contains u | none => true) ||
  ds.prins.any (fun (u, pk) => pk == bi.hdr.ikAPk && ds.corrPrins.contains u)

/-- Per-instance cleanliness check (`DEV-C17`): requires an initiator principal, uncorrupted `ikA`
at Bob's first accept, and no pre-accept adversarial `revealSpkSk` on `bi.respSlot` (post-accept
SPK reveals do not invalidate an already-accepted session). -/
@[expose] def keygenDrvInstClean {S : SignalPqxdh.Setup} {l : Nat}
    (ds : KeygenCliDriverState S l) (i : Nat) : Bool :=
  match ds.insts[i]?, ds.instMeta[i]? with
  | some bi, some im =>
      (bhDrvSessionInitPrin? bi.sid).isSome && !im.ikACorrAtAccept &&
        (im.bobAccepted || !ds.revealedSpks.contains bi.respSlot)
  | _, _ => true

/-- Whether some promoted instance with challenge bit `b` recorded `gs.win = true`. -/
@[expose] def keygenDriverSomeInstanceWon {S : SignalPqxdh.Setup} {l : Nat}
    (ds : KeygenCliDriverState S l) (b : Bool) : Bool :=
  ds.insts.any (fun bi => match bi.gs with | some gs => gs.b == b && gs.win | none => false)

/-- Update `bobAccepted` / `ikACorrAtAccept` on Bob's first accepted message (`DEV-C17`). -/
@[expose] def keygenMetaAfterSM {S : SignalPqxdh.Setup} {l : Nat} {PQC : Type}
    (ds : KeygenCliDriverState S l) (bi : KeygenCliInst S l) (im : ModelDriverInstanceMeta S)
    (q : (cliGameSmSpec l PQC).Domain) (r : (cliGameSmSpec l PQC).Range q) :
    ModelDriverInstanceMeta S :=
  if !im.bobAccepted && bhIsBobAcceptSMResp q r then
    { im with bobAccepted := true, ikACorrAtAccept := keygenInstIkACorrupted ds bi }
  else im

/-- Record public `KeyInd` responses, corruptions, adversarial SPK reveals, and `acceptOPK`-consumed
OPK slots in `KeygenCliDriverState`. -/
@[expose] def keygenDrvMirror {S : SignalPqxdh.Setup} {l : Nat}
    (ds : KeygenCliDriverState S l) (q : SignalPqxdh.KeyIndQuery S)
    (r : SignalPqxdh.KeyIndResponse) : KeygenCliDriverState S l :=
  let dsBase := bhBaseMirror ds.toModelDriverBase q r
  let corrPrins' :=
    match q, r with | .corruptIK u, .corrResp _ _ => u :: ds.corrPrins | _, _ => ds.corrPrins
  let revSpks' :=
    match q, r with
    | .revealSpkSk u j, .spkSkResp _ => (u, j) :: ds.revealedSpks
    | _, _ => ds.revealedSpks
  let consumedOpks' :=
    match q, r with
    | .acceptOPK k j o _, .acceptFreshResp => (k, j, o) :: ds.consumedOpks
    | .acceptOPK k j o _, .drKeyResp _ => (k, j, o) :: ds.consumedOpks
    | _, _ => ds.consumedOpks
  { ds with toModelDriverBase := dsBase, corrPrins := corrPrins', revealedSpks := revSpks',
            consumedOpks := consumedOpks' }

/-- Initiator handshake step inside `KeygenCliDrvMT`, mirroring `bhRunInitiate` (`useRo = false`). -/
@[expose] def cliDrvKeygenInitiateM {M : Type → Type} [Monad M] [MonadLiftT ProbComp M]
    (S : SignalPqxdh.Setup) {l : Nat} (P : SignalPqxdh.Primitives)
    (sid : SignalPqxdh.SessionId S) (u : Fin S.N_id) (bundle : SignalPqxdh.PreKeyBundleInput) :
    KeygenCliDrvMT S l M SignalPqxdh.KeyIndResponse := do
  let st ← StateT.lift get
  if st.sessions.any (fun e => e.sid == sid) then return .noneResp
  let some (_, uEntry) := st.principals.find? (fun (idx, _) => idx == u.val) | return .noneResp
  if !(match SignalPqxdh.findHonestPrincipal P st.principals bundle.ikB with
       | some (_, e) => e.ikAPk == bundle.ikB | none => true) then
    return .noneResp
  if !SignalPqxdh.koskBundleOk P st.principals st.spkBundles st.opkEntries st.advKeys bundle then
    return .noneResp
  let t_init ← StateT.lift (liftM ($ᵗ List.Vector (BitVec 8) 160))
  let ekASk := tapeEkASk t_init
  let kemCoins := tapeKemCoins t_init
  let sigPkB := SignalPqxdh.resolveSigPk P st.principals bundle.ikB
  if !(P.sigVerify sigPkB (SignalPqxdh.encodeEC bundle.spkB) bundle.spkSig &&
       P.sigVerify sigPkB (SignalPqxdh.encodeKEM bundle.pqspkB) bundle.pqspkSig) then
    return .noneResp
  let some (ss, kemCt) := P.kemEncaps bundle.pqspkB kemCoins | return .noneResp
  let ekAPk := P.x25519Base ekASk
  let dh1 := P.x25519 uEntry.secIKA0 bundle.spkB
  let dh2 := P.x25519 ekASk bundle.ikB
  let dh3 := P.x25519 ekASk bundle.spkB
  let dh4? := bundle.opkB?.map (fun (_, opkPk) => P.x25519 ekASk opkPk)
  let secrets := SignalPqxdh.buildSecrets dh1 dh2 dh3 dh4? ss
  let (drKeyReal, roCache') ←
    StateT.lift (liftM (SignalPqxdh.evalHkdfOrRo false P st.roCache secrets))
  let hdr : SignalPqxdh.HandshakeHdr :=
    { ikAPk := uEntry.ikAPk, ekAPk := ekAPk, spkId := bundle.spkId,
      opkId? := bundle.opkB?.map Prod.fst, pqspkId := bundle.pqspkId, kemCt := kemCt }
  let honestPeer := SignalPqxdh.isHonestUncorruptedPeer P st.principals bundle.ikB
  let (spkHon, opkHon, pqspkHon) :=
    SignalPqxdh.checkBundleProvenance P st.principals st.spkBundles st.opkEntries bundle
  let sessEntry : SignalPqxdh.KeyIndInitiatorEntry S :=
    { sid := sid, honestPeer := honestPeer, peerIkPk := bundle.ikB, peerSpkPk := bundle.spkB,
      peerOpkPk? := bundle.opkB?.map Prod.snd, peerPqspkPk := bundle.pqspkB, spkHonest := spkHon,
      opkHonest := opkHon, pqspkHonest := pqspkHon, ekASk := ekASk, fresh := honestPeer.isSome,
      drKeyReal := drKeyReal, drKeyRand := drKeyReal, hdr := hdr, tested := false }
  let drKeyRand ← match SignalPqxdh.keyIndPartnerRandKey? P st.respSessions sessEntry with
    | some dk => pure dk
    | none => StateT.lift (liftM SignalPqxdh.sampleDRKey96)
  let entry := { sessEntry with drKeyRand := drKeyRand }
  StateT.lift (set { st with sessions := entry :: st.sessions, roCache := roCache' })
  modify fun ds => { ds with initTapes := (sid, u, bundle, t_init) :: ds.initTapes }
  match SignalPqxdh.findHonestPrincipal P st.principals bundle.ikB with
  | some _ => return .hdrResp hdr
  | none => return .initUnfreshResp drKeyReal hdr

/-- Responder `acceptOPK` step with 1-based `keygen` pre-key IDs (`j.val + 1`, `o.val + 1`). -/
@[expose] def cliDrvKeygenAcceptOpkM {M : Type → Type} [Monad M] [MonadLiftT ProbComp M]
    (S : SignalPqxdh.Setup) {l : Nat} (P : SignalPqxdh.Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (hdr : SignalPqxdh.HandshakeHdr) :
    KeygenCliDrvMT S l M SignalPqxdh.KeyIndResponse := do
  let st ← StateT.lift get
  if !(hdr.spkId == UInt32.ofNat (j.val + 1) &&
       hdr.pqspkId == UInt32.ofNat (j.val + 1) &&
       hdr.opkId? == some (UInt32.ofNat (o.val + 1)) &&
       hdr.ikAPk.length == 32 &&
       hdr.ekAPk.length == 32) then
    return .noneResp
  if st.usedRecvOPK.contains (k.val, j.val, o.val) then return .noneResp
  if !SignalPqxdh.koskSenderOk P st.principals st.advKeys hdr.ikAPk then return .noneResp
  let some (_, kEntry) := st.principals.find? (fun (idx, _) => idx == k.val) | return .noneResp
  let some (_, bEntry) := st.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val))
    | return .noneResp
  let some (_, oEntry) := st.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val))
    | return .noneResp
  if oEntry.consumed then return .noneResp
  let (replayOk, usedTriples') :=
    SignalPqxdh.checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys k.val hdr.pqspkId hdr.spkId
      hdr.ekAPk
  let accInp : SignalPqxdh.AcceptKeysInput :=
    { ikBSk := kEntry.secIKA0, ikBPk := kEntry.ikAPk, spkBSk := bEntry.spkSk,
      spkBPk := bEntry.spkPk, opkBSk? := some oEntry.opkSk, pqspkBSk := bEntry.pqspkSk,
      pqspkBPk := bEntry.pqspkPk, trustedPeer := true, replayOk := replayOk, hdr := hdr }
  let some _ := SignalPqxdh.Model.acceptKeys P accInp | return .noneResp
  let some ss := P.kemDecaps bEntry.pqspkSk hdr.kemCt | return .noneResp
  let dh1 := P.x25519 bEntry.spkSk hdr.ikAPk
  let dh2 := P.x25519 kEntry.secIKA0 hdr.ekAPk
  let dh3 := P.x25519 bEntry.spkSk hdr.ekAPk
  let dh4 := P.x25519 oEntry.opkSk hdr.ekAPk
  let secrets := SignalPqxdh.buildSecrets dh1 dh2 dh3 (some dh4) ss
  let (drKey, roCache') ←
    StateT.lift (liftM (SignalPqxdh.evalHkdfOrRo false P st.roCache secrets))
  let opkEntries' := st.opkEntries.map (fun (idx, e) =>
    if idx == (k.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e))
  StateT.lift (set { st with
    opkEntries := opkEntries'
    usedRecvOPK := (k.val, j.val, o.val) :: st.usedRecvOPK
    seenKyberBaseKeys := usedTriples'
    roCache := roCache' })
  let senderHonest := (SignalPqxdh.findHonestPrincipal P st.principals hdr.ikAPk).isSome
  StateT.lift (liftStateT (SignalPqxdh.recordKeyIndResp S P
    { sid := .recvOPK k j o, respIkPk := kEntry.ikAPk, spkPk := bEntry.spkPk,
      opkPk? := some oEntry.opkPk, pqspkPk := bEntry.pqspkPk, hdr := hdr,
      senderHonest := senderHonest, drKeyReal := drKey, drKeyRand := drKey }))
  match SignalPqxdh.findHonestPrincipal P st.principals hdr.ikAPk with
  | some _ => return .acceptFreshResp
  | none => return .drKeyResp drKey

/-- Responder `acceptNoOPK` step with 1-based `keygen` pre-key IDs (`j.val + 1`). -/
@[expose] def cliDrvKeygenAcceptNoOpkM {M : Type → Type} [Monad M] [MonadLiftT ProbComp M]
    (S : SignalPqxdh.Setup) {l : Nat} (P : SignalPqxdh.Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (rIdx : Fin S.N_no_opk) (hdr : SignalPqxdh.HandshakeHdr) :
    KeygenCliDrvMT S l M SignalPqxdh.KeyIndResponse := do
  let st ← StateT.lift get
  if !(hdr.spkId == UInt32.ofNat (j.val + 1) &&
       hdr.pqspkId == UInt32.ofNat (j.val + 1) &&
       hdr.opkId? == none &&
       hdr.ikAPk.length == 32 &&
       hdr.ekAPk.length == 32) then
    return .noneResp
  if st.usedRecvNoOPK.contains (k.val, j.val, rIdx.val) then return .noneResp
  if !SignalPqxdh.koskSenderOk P st.principals st.advKeys hdr.ikAPk then return .noneResp
  let some (_, kEntry) := st.principals.find? (fun (idx, _) => idx == k.val) | return .noneResp
  let some (_, bEntry) := st.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val))
    | return .noneResp
  let (replayOk, usedTriples') :=
    SignalPqxdh.checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys k.val hdr.pqspkId hdr.spkId
      hdr.ekAPk
  let accInp : SignalPqxdh.AcceptKeysInput :=
    { ikBSk := kEntry.secIKA0, ikBPk := kEntry.ikAPk, spkBSk := bEntry.spkSk,
      spkBPk := bEntry.spkPk, opkBSk? := none, pqspkBSk := bEntry.pqspkSk,
      pqspkBPk := bEntry.pqspkPk, trustedPeer := true, replayOk := replayOk, hdr := hdr }
  let some _ := SignalPqxdh.Model.acceptKeys P accInp | return .noneResp
  let some ss := P.kemDecaps bEntry.pqspkSk hdr.kemCt | return .noneResp
  let dh1 := P.x25519 bEntry.spkSk hdr.ikAPk
  let dh2 := P.x25519 kEntry.secIKA0 hdr.ekAPk
  let dh3 := P.x25519 bEntry.spkSk hdr.ekAPk
  let secrets := SignalPqxdh.buildSecrets dh1 dh2 dh3 none ss
  let (drKey, roCache') ←
    StateT.lift (liftM (SignalPqxdh.evalHkdfOrRo false P st.roCache secrets))
  StateT.lift (set { st with
    usedRecvNoOPK := (k.val, j.val, rIdx.val) :: st.usedRecvNoOPK
    seenKyberBaseKeys := usedTriples'
    roCache := roCache' })
  let senderHonest := (SignalPqxdh.findHonestPrincipal P st.principals hdr.ikAPk).isSome
  StateT.lift (liftStateT (SignalPqxdh.recordKeyIndResp S P
    { sid := .recvNoOPK k j rIdx, respIkPk := kEntry.ikAPk, spkPk := bEntry.spkPk,
      opkPk? := none, pqspkPk := bEntry.pqspkPk, hdr := hdr,
      senderHonest := senderHonest, drKeyReal := drKey, drKeyRand := drKey }))
  match SignalPqxdh.findHonestPrincipal P st.principals hdr.ikAPk with
  | some _ => return .acceptFreshResp
  | none => return .drKeyResp drKey

/-- `KeyInd` oracle handler backed by `cliRun keygen` on `.initPrin u`:
* `.initPrin u` draws `452 + 352 * S.N_opk` uniform coin bytes and executes `runM` on
  `Cmd.keygen (keygenPartyAddress .B) S.N_opk` from empty directories (`partyDirs`), caching `dir_u`.
* `.genSPK u j` and `.genOPK u j o` reveal the pre-keys already generated by `keygen` from `dir_u`
  (leaving `public/one-time-kyber-pre-keys/*` unexposed).
* `.corruptIK u` and `.revealSpkSk u j` leak the clamped 32-byte private scalars persisted on disk. -/
@[expose] def cliDrvKeygenKiM {M : Type → Type} [Monad M] [MonadLiftT ProbComp M]
    (S : SignalPqxdh.Setup) (l : Nat) (P : SignalPqxdh.Primitives)
    (runM : Inputs → M (Option Outcome)) :
    QueryImpl (SignalPqxdh.keyIndSpec S) (KeygenCliDrvMT S l M) := fun q =>
  match q with
  | .testSession _ | .revealDhSecrets => return .noneResp
  | .initPrin u => do
      let st ← StateT.lift get
      if st.principals.any (fun (idx, _) => idx == u.val) then return .noneResp
      let tape ← StateT.lift (liftM ($ᵗ List.Vector (BitVec 8) (cliKeygenTapeLen S.N_opk)))
      let out ← StateT.lift (StateT.lift (runM (cliKeygenInputs (keygenPartyAddress .B) S.N_opk tape)))
      match out with
      | some (.exited 0 _ fs) =>
          let dir_u := cliKeygenReadBack (cliKeygenAllPaths S.N_opk) fs
          let some ikPk := keygenPubIdentityKey? dir_u | return .noneResp
          let some regId := keygenPubRegId? dir_u | return .noneResp
          let some ikSk := keygenPrivIdentitySk? dir_u | return .noneResp
          let entry : SignalPqxdh.PrincipalEntry :=
            { secIKA0 := ikSk, ikAPk := ikPk, secIKAsign := ikSk, ikSignPk := ikPk,
              corrupted := false }
          StateT.lift (set { st with principals := (u.val, entry) :: st.principals })
          modify fun ds =>
            { keygenDrvMirror ds (.initPrin u) (.initPrinResp ikPk ikPk) with
              prinDirs := (u, dir_u) :: ds.prinDirs
              prinRegIds := (u, regId) :: ds.prinRegIds }
          return .initPrinResp ikPk ikPk
      | _ => return .noneResp
  | .genSPK u j => do
      let st ← StateT.lift get
      if st.spkBundles.any (fun (k, _) => k == (u.val, j.val)) then return .noneResp
      let some (_, uEntry) := st.principals.find? (fun (idx, _) => idx == u.val) | return .noneResp
      let ds ← get
      let some (_, dir_u) := ds.prinDirs.find? (fun (u', _) => u' == u) | return .noneResp
      let some (spkId, spkPk, spkSig) := keygenPubSignedPreKey? dir_u | return .noneResp
      let some (pqspkId, pqspkPk, pqspkSig) := keygenPubLastResortKyber? dir_u | return .noneResp
      let some spkSk := keygenPrivSignedPreKeySk? dir_u | return .noneResp
      let some pqspkSk := keygenPrivLastResortKyberSk? dir_u | return .noneResp
      let bEntry : SignalPqxdh.SpkBundleEntry :=
        { spkSk := spkSk, spkPk := spkPk, spkSig := spkSig,
          pqspkSk := pqspkSk, pqspkPk := pqspkPk, pqspkSig := pqspkSig }
      StateT.lift (set { st with spkBundles := ((u.val, j.val), bEntry) :: st.spkBundles })
      let bnd : SignalPqxdh.PreKeyBundleInput :=
        { ikB := uEntry.ikAPk, spkId := spkId, spkB := spkPk, spkSig := spkSig,
          opkB? := none, pqspkId := pqspkId, pqspkB := pqspkPk, pqspkSig := pqspkSig }
      let r := SignalPqxdh.KeyIndResponse.bundleResp bnd
      modify (fun ds => keygenDrvMirror ds (.genSPK u j) r)
      return r
  | .genOPK u j o => do
      let st ← StateT.lift get
      if st.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val)) then return .noneResp
      let ds ← get
      let some (_, dir_u) := ds.prinDirs.find? (fun (u', _) => u' == u) | return .noneResp
      let some (_, opkPk) := keygenPubOneTimePreKey? dir_u (o.val + 1) | return .noneResp
      let some opkSk := keygenPrivOneTimePreKeySk? dir_u (o.val + 1) | return .noneResp
      let oEntry : SignalPqxdh.OpkEntry := { opkSk := opkSk, opkPk := opkPk, consumed := false }
      StateT.lift (set { st with opkEntries := ((u.val, j.val, o.val), oEntry) :: st.opkEntries })
      let r := SignalPqxdh.KeyIndResponse.pkResp opkPk
      modify (fun ds => keygenDrvMirror ds (.genOPK u j o) r)
      return r
  | .initiateOPK u i bnd => do
      let ds ← get
      if bnd.opkB?.isNone || !bhDrvInitiateIkOk P ds.toModelDriverBase bnd then return .noneResp
      let r ← cliDrvKeygenInitiateM S P (.sendOPK u i) u bnd
      modify (fun ds => keygenDrvMirror ds (.initiateOPK u i bnd) r)
      return r
  | .initiateNoOPK u i bnd => do
      let ds ← get
      if bnd.opkB?.isSome || !bhDrvInitiateIkOk P ds.toModelDriverBase bnd then return .noneResp
      let r ← cliDrvKeygenInitiateM S P (.sendNoOPK u i) u bnd
      modify (fun ds => keygenDrvMirror ds (.initiateNoOPK u i bnd) r)
      return r
  | .acceptOPK k j o hdr => do
      let ds ← get
      if !bhDrvAcceptIkOk ds.toModelDriverBase hdr || keygenOpkRespPromoted ds.instMeta k j o then
        return .noneResp
      let r ← cliDrvKeygenAcceptOpkM S P k j o hdr
      modify (fun ds => keygenDrvMirror ds (.acceptOPK k j o hdr) r)
      return r
  | .acceptNoOPK k j rIdx hdr => do
      let ds ← get
      if !bhDrvAcceptIkOk ds.toModelDriverBase hdr then return .noneResp
      let r ← cliDrvKeygenAcceptNoOpkM S P k j rIdx hdr
      modify (fun ds => keygenDrvMirror ds (.acceptNoOPK k j rIdx hdr) r)
      return r
  | .roQuery secrets => do
      let st ← StateT.lift get
      let (dk, roCache') ←
        StateT.lift (liftM (SignalPqxdh.evalHkdfOrRo false P st.roCache secrets))
      StateT.lift (set { st with roCache := roCache' })
      return .drKeyResp dk
  | .corruptIK u => do
      let ds ← get
      if bhNoOpkRespPromoted ds.instMeta u then return .noneResp
      let r ← StateT.lift (liftStateT (SignalPqxdh.pqxdhKeyIndImpl false S P (.corruptIK u)))
      modify (fun ds => keygenDrvMirror ds (.corruptIK u) r)
      return r
  | q => do
      let r ← StateT.lift (liftStateT (SignalPqxdh.pqxdhKeyIndImpl false S P q))
      modify (fun ds => keygenDrvMirror ds q r)
      return r

/-! ## 6. Directory-opaque `startDR`, SM oracles, and composed game `cliPqExpWithKeygen` -/

/-- Promote initiator session `sid` to a Double Ratchet CLI instance directly from the `keygen`
directories `dirA_raw`, `dirB_raw`:
* builds `"bundle/"` by verbatim `public/` copy (`copyPublicBundle`);
* pins peer identities by verbatim copy of `public/identity-key → identities/<peer>`;
* runs Alice's `init <Bob> bundle` via `cliKeygenInitM`;
* starts Bob directly at his `keygen` directory (no `encodeDir`, `PqParty`, or `RecordCodecs`). -/
@[expose] def cliDrvKeygenStartM {M : Type → Type} [Monad M] [MonadLiftT ProbComp M]
    (S : SignalPqxdh.Setup) (l : Nat) (P : SignalPqxdh.Primitives)
    (runM : Inputs → M (Option Outcome)) (mode : BHDrvMode S)
    (sid : SignalPqxdh.SessionId S) : KeygenCliDrvMT S l M (Option Nat) := do
  let ds ← get
  let some (hdr, bnd, (u_resp, j_resp)) := keygenDrvGuard ds sid | return none
  let st0 ← StateT.lift get
  let (.drKeyResp _, st1) ←
    StateT.lift (liftM ((SignalPqxdh.pqxdhKeyIndImpl false S P (.testSession sid)).run st0))
    | return none
  let (.spkSkResp spkSk, st) ←
    StateT.lift (liftM ((SignalPqxdh.pqxdhKeyIndImpl false S P (.revealSpkSk u_resp j_resp)).run st1))
    | return none
  let t_dr ← StateT.lift (liftM ($ᵗ List.Vector (BitVec 8) 32))
  let some (_, u_init, _, t_init) := ds.initTapes.find? (fun (s, _, _, _) => s == sid) | return none
  let some (_, dirA_raw) := ds.prinDirs.find? (fun (u', _) => u' == u_init) | return none
  let some (_, dirB_raw) := ds.prinDirs.find? (fun (u', _) => u' == u_resp) | return none
  let opkOk : Bool := match hdr.opkId? with
    | none => true
    | some opkId =>
        if opkId.toNat == 0 then false
        else
          match st.opkEntries.find? (fun (idx, _) =>
              idx == (u_resp.val, j_resp.val, opkId.toNat - 1)) with
          | some (_, oe) => !oe.consumed
          | none => false
  if !opkOk then return none
  let some (_, regIdA) := ds.prinRegIds.find? (fun (u', _) => u' == u_init) | return none
  let some (_, regIdB) := ds.prinRegIds.find? (fun (u', _) => u' == u_resp) | return none
  let some ikA_pubFile := keygenDirLookup dirA_raw publicIdentityKeyFile | return none
  let some ikB_pubFile := keygenDirLookup dirB_raw publicIdentityKeyFile | return none
  let some (_, spkPubU8, _) := keygenPubSignedPreKey? dirB_raw | return none
  let some bundleFiles := copyPublicBundle dirB_raw hdr.opkId? | return none
  let dirA_init : List (String × List (BitVec 8)) :=
    dirA_raw.filter (·.1 != addressFile) ++
      [(addressFile, utf8 (keygenPartyAddress .A).text),
       (identityFile (partyAddressName .B), ikB_pubFile)]
  let dirB_init : List (String × List (BitVec 8)) :=
    dirB_raw ++ [(identityFile (partyAddressName .A), ikA_pubFile)]
  let pathsA := cliKeygenPartyPaths .A S.N_opk
  let pathsB := cliKeygenPartyPaths .B S.N_opk
  let some stA0 ← StateT.lift (StateT.lift
    (cliKeygenInitM runM pathsA dirA_init bundleFiles (u8Vec 32 spkPubU8)
      (appendInitiateTape t_init t_dr)))
    | return none
  let stB0 : KeygenCliPartyState :=
    { bin := { party := .B, bytes := [], epochs := { epoch := 0, chains := [] } }
      paths := pathsB
      dir := dirB_init }
  let scheme := cliKeygenSchemeM runM l regIdA hdr stA0 stB0
  let gsDir : Option (GameState KeygenCliPartyState (Plain l) Bytes) :=
    (mode sid (u_resp, j_resp) hdr.ikAPk bnd.ikB spkSk).map (fun b => scheme.initState () b)
  let bi : KeygenCliInst S l :=
    { sid := sid, hdr := hdr, idBBytes := bnd.ikB, respSlot := (u_resp, j_resp),
      regIdA := regIdA, regIdB := regIdB, gs := gsDir }
  let im0 : ModelDriverInstanceMeta S :=
    { respPrin := some u_resp, respSpkIdx := some j_resp, instOpkId? := bnd.opkB?.map Prod.fst }
  let st' : SignalPqxdh.KeyIndState S := match hdr.opkId? with
    | none => st
    | some opkId =>
        if opkId.toNat == 0 then st
        else
          { st with opkEntries := st.opkEntries.map (fun (idx, (e : SignalPqxdh.OpkEntry)) =>
              if idx == (u_resp.val, j_resp.val, opkId.toNat - 1) then
                (idx, { e with consumed := true })
              else (idx, e)) }
  StateT.lift (set st')
  set { ds with insts := ds.insts ++ [bi], instMeta := ds.instMeta ++ [im0] }
  return some ds.insts.length

/-- Execute an admissible SM query `q` on promoted instance `i` via `cliOracleImplRM`. -/
@[expose] def cliRunStdSMKeygenM {M : Type → Type} [Monad M] [MonadLiftT ProbComp M]
    (S : SignalPqxdh.Setup) (l : Nat) {Pt : Type}
    (runM : Inputs → M (Option Outcome)) (qep : Nat)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ds : KeygenCliDriverState S l) (i : Nat) (bi : KeygenCliInst S l)
    (im : ModelDriverInstanceMeta S)
    (gs : GameState KeygenCliPartyState (Plain l) Bytes)
    (q : (cliGameSmSpec l (BitVec 512)).Domain) :
    KeygenCliDrvMT S l M ((cliGameSmSpec l (BitVec 512)).Range q) := do
  let scheme := cliKeygenSchemeM runM l bi.regIdA bi.hdr (gs.st .A) (gs.st .B)
  let cfg := cliKeygenConfigSpkS (Msg := Plain l) decT encT
  let gsIn : GameState KeygenCliPartyState (Plain l) Bytes := match q with
    | .inl (.inl (.inr (.B, c))) => bhAlignTransForBob im.bobAccepted bi.regIdA bi.hdr c gs
    | _ => gs
  let (r, gsOut) ←
    StateT.lift (StateT.lift
      ((cliOracleImplRM KeygenCliPartyState.bin scheme (2 + 1) qep cfg q).run gsIn))
  let gs' : GameState KeygenCliPartyState (Plain l) Bytes := match q, r with
    | .inl (.inl (.inr (.B, c))), some (.accepted _ _ _) =>
        match gsIn.inTransit .A c with
        | some rMatched =>
            { gsOut with trans := gs.trans.filter (fun rec => rec.pos != rMatched.pos) }
        | none => { gsOut with trans := gs.trans }
    | .inl (.inl (.inr (.B, _))), _ => { gsOut with trans := gs.trans }
    | _, _ => gsOut
  let im' := keygenMetaAfterSM ds bi im q r
  set { ds with insts := ds.insts.set i { bi with gs := some gs' },
                instMeta := ds.instMeta.set i im' }
  return r

/-- Pre-filter canonical pre-key wires to Alice and unpartnered or duplicate-in-transit wires to Bob
before calling `cliRunStdSMKeygenM`. -/
@[expose] def cliStepLocalSMKeygenM {M : Type → Type} [Monad M] [MonadLiftT ProbComp M]
    (S : SignalPqxdh.Setup) (l : Nat) {Pt : Type}
    (runM : Inputs → M (Option Outcome)) (qep : Nat)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ds : KeygenCliDriverState S l) (i : Nat) (bi : KeygenCliInst S l)
    (im : ModelDriverInstanceMeta S)
    (gs : GameState KeygenCliPartyState (Plain l) Bytes) :
    (q : (cliGameSmSpec l (BitVec 512)).Domain) →
      KeygenCliDrvMT S l M ((cliGameSmSpec l (BitVec 512)).Range q)
  | .inl (.inl (.inr (.A, c))) => do
      if (bhDecodePreKeyMsgE c).isSome then return none
      else cliRunStdSMKeygenM S l runM qep decT encT ds i bi im gs (.inl (.inl (.inr (.A, c))))
  | .inl (.inr (.A, c)) => do
      if (bhDecodePreKeyMsgE c).isSome then return none
      else cliRunStdSMKeygenM S l runM qep decT encT ds i bi im gs (.inl (.inr (.A, c)))
  | .inl (.inl (.inr (.B, c))) => do
      if (bhPartneredInnerBytes im.bobAccepted bi.regIdA bi.hdr c).isNone then return none
      else cliRunStdSMKeygenM S l runM qep decT encT ds i bi im gs (.inl (.inl (.inr (.B, c))))
  | .inl (.inr (.B, c)) => do
      if !im.bobAccepted then return none
      else if (bhPartneredInnerBytes true bi.regIdA bi.hdr c).isNone ||
          bhPartneredInTransitA true bi.regIdA bi.hdr c gs then return none
      else cliRunStdSMKeygenM S l runM qep decT encT ds i bi im gs (.inl (.inr (.B, c)))
  | q => cliRunStdSMKeygenM S l runM qep decT encT ds i bi im gs q

/-- Per-instance SM oracle handler for `cliPqExpWithKeygen`. -/
@[expose] def cliDrvSMKeygenM {M : Type → Type} [Monad M] [MonadLiftT ProbComp M]
    (S : SignalPqxdh.Setup) (l : Nat) {Pt : Type}
    (runM : Inputs → M (Option Outcome)) (qep : Nat)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ext : QueryImpl (cliGameSmSpec l (BitVec 512)) (KeygenCliDrvMT S l M)) :
    QueryImpl (cliGameDrSpec l (BitVec 512)) (KeygenCliDrvMT S l M) := fun ⟨i, q⟩ => do
  let ds ← get
  if !keygenDrvInstClean ds i then return bhSmDefaultWithSpqr q
  else
    match ds.insts[i]?, ds.instMeta[i]? with
    | some bi, some im =>
        if !im.bobAccepted && bhIsBobRecvSMQuery q && keygenInstIkACorrupted ds bi then
          let imCorr : ModelDriverInstanceMeta S :=
            { im with bobAccepted := true, ikACorrAtAccept := true }
          set { ds with instMeta := ds.instMeta.set i imCorr }
          return bhSmDefaultWithSpqr q
        else
          match bi.gs with
          | some gs => cliStepLocalSMKeygenM S l runM qep decT encT ds i bi im gs q
          | none =>
              let r ← ext q
              set { ds with instMeta := ds.instMeta.set i (keygenMetaAfterSM ds bi im q r) }
              return r
    | _, _ => return bhSmDefaultWithSpqr q

/-- Control oracle handler dispatching `startDR` to `cliDrvKeygenStartM`. -/
@[expose] def cliDrvCtlKeygenM {M : Type → Type} [Monad M] [MonadLiftT ProbComp M]
    (S : SignalPqxdh.Setup) (l : Nat) (P : SignalPqxdh.Primitives)
    (runM : Inputs → M (Option Outcome)) (mode : BHDrvMode S) :
    QueryImpl (bhDrCtlSpec S) (KeygenCliDrvMT S l M)
  | .startDR sid => cliDrvKeygenStartM S l P runM mode sid

/-- Full composed-game oracle handler for `cliPqExpWithKeygen` over monad `M`. -/
@[expose] def cliDrvImplKeygenM {M : Type → Type} [Monad M] [MonadLiftT ProbComp M]
    (S : SignalPqxdh.Setup) (l : Nat) {Pt : Type}
    (P : SignalPqxdh.Primitives) (runM : Inputs → M (Option Outcome)) (qep : Nat)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ext : QueryImpl (cliGameSmSpec l (BitVec 512)) (KeygenCliDrvMT S l M)) (mode : BHDrvMode S) :
    QueryImpl (cliGameSpec S l (BitVec 512)) (KeygenCliDrvMT S l M) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (KeygenCliDrvMT S l M) +
    cliDrvKeygenKiM S l P runM +
    cliDrvCtlKeygenM S l P runM mode +
    cliDrvSMKeygenM S l runM qep decT encT ext

/-- Composed protocol interface `Σ_bin^keygen` for runner `run`, mathematical oracles `M`, and
`keygen`-extended binary primitives `W`. -/
@[expose] def cliKeygenIface (S : SignalPqxdh.Setup) (run : CliRun) (M : MathPqxdhOracles)
    (W : PEParamsWithKeygen) (l qep : Nat) {Pt : Type} (decT : PublicKey → Option Pt)
    (encT : Pt → PublicKey) : ComposedIface S l where
  St := BinState
  prims := modelPrimsWithKeygen M W
  Drv := KeygenCliDriverState S l
  init _ := {}
  impl b := cliDrvImplKeygenM S l (modelPrimsWithKeygen M W) (cliKeygenRunPure run) qep decT encT
    bhNoExtWithSpqr (fun _ _ _ _ _ => some b)
  won ds b := keygenDriverSomeInstanceWon ds b

/-- Directory-opaque multi-session CLI security experiment `G(Σ_bin^keygen)` starting from empty
directories and running `cliRun` on `keygen`, `init`, `send`, and `recv`. -/
@[expose] def cliPqExpWithKeygen (S : SignalPqxdh.Setup) (run : CliRun) (M : MathPqxdhOracles)
    (W : PEParamsWithKeygen) (l qep : Nat) {Pt : Type} (decT : PublicKey → Option Pt)
    (encT : Pt → PublicKey) (A : CliGameAdversary S l (BitVec 512)) : ProbComp Bool :=
  composedExp (cliKeygenIface S run M W l qep decT encT) A.run

/-- Distinguishing advantage `2 |Pr[cliPqExpWithKeygen … = true] - 1/2|` (`boolBias`). -/
@[expose] noncomputable def CliPqxdhWithKeygenAdvantage (S : SignalPqxdh.Setup) (run : CliRun)
    (M : MathPqxdhOracles) (W : PEParamsWithKeygen) (l qep : Nat) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S l (BitVec 512)) : ℝ≥0∞ :=
  𝒟[cliPqExpWithKeygen S run M W l qep decT encT A].boolBias

/-! ## 7. Input-logged game, excused aborts, and ML-KEM failure probability -/

/-- Append `[i]` to the `WriterT` log and return `run i`. -/
@[expose] def cliKeygenRunLogged (run : CliRun) (i : Inputs) :
    WriterT (List Inputs) ProbComp (Option Outcome) := do
  MonadWriter.tell [i]
  return run i

/-- Run `A` against `cliDrvImplKeygenM` over `WriterT (List Inputs) ProbComp`. -/
@[expose] def runCliKeygenDriverLogged (S : SignalPqxdh.Setup) (l : Nat) {Pt : Type}
    (P : SignalPqxdh.Primitives) (run : CliRun) (qep : Nat)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ext : QueryImpl (cliGameSmSpec l (BitVec 512)) (KeygenCliDrvM S l)) (mode : BHDrvMode S)
    (A : CliGameAdversary S l (BitVec 512)) :
    StateT (SignalPqxdh.KeyIndState S) (WriterT (List Inputs) ProbComp)
      (Bool × KeygenCliDriverState S l) :=
  (simulateQ (cliDrvImplKeygenM S l P (cliKeygenRunLogged run) qep decT encT
    (liftQueryImplStateT2 (n := WriterT (List Inputs) ProbComp) ext) mode) A.run).run {}

/-- Input-logged counterpart of `cliPqExpWithKeygen` in `ProbComp (Bool × List Inputs)`. -/
@[expose] def cliPqxdhExpFlaggedWithKeygen (S : SignalPqxdh.Setup) (run : CliRun)
    (M : MathPqxdhOracles) (W : PEParamsWithKeygen) (l qep : Nat) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S l (BitVec 512)) : ProbComp (Bool × List Inputs) :=
  WriterT.run do
    let P := modelPrimsWithKeygen M W
    let b ← liftM ($ᵗ Bool : ProbComp Bool)
    let ((b', ds), st) ←
      (runCliKeygenDriverLogged S l P run qep decT encT bhNoExtWithSpqr (fun _ _ _ _ _ => some b)
        A).run (SignalPqxdh.KeyIndState.empty S true)
    if !allTestedSessionsFresh P st then liftM ($ᵗ Bool : ProbComp Bool)
    else return (b' == b || keygenDriverSomeInstanceWon ds b)

/-- Probability under `cliPqxdhExpFlaggedWithKeygen` that some logged `run` input satisfies `bad`. -/
@[expose] noncomputable def CliPqxdhWithKeygenFlagProb (S : SignalPqxdh.Setup) (run : CliRun)
    (M : MathPqxdhOracles) (W : PEParamsWithKeygen) (l qep : Nat) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S l (BitVec 512)) (bad : Inputs → Prop) : ℝ≥0∞ :=
  Pr{let z ← cliPqxdhExpFlaggedWithKeygen S run M W l qep decT encT A}[∃ i ∈ z.2, bad i]

/-- Holds when `i` is excused by `exc` and `run i` has no outcome or aborts (`DEV-CLI22`).
Decoupled from `PqDir.lean` (`CliPqxdhInputs`). -/
@[expose] def CliKeygenExcusedAbort (exc : Inputs → Prop) (run : CliRun) (i : Inputs) : Prop :=
  exc i ∧ (run i = none ∨ run i = some .aborted)

/-- Adds `2 * CliPqxdhWithKeygenFlagProb … (CliKeygenExcusedAbort exc run)` when `exc? = some exc`,
or leaves `rhs` unchanged when `exc? = none`. -/
noncomputable abbrev withExcusedAbortTermWithKeygen {Pt : Type} (S : SignalPqxdh.Setup)
    (run : CliRun) (M : MathPqxdhOracles) (W : PEParamsWithKeygen) (l qep : Nat)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S l (BitVec 512)) : Option (Inputs → Prop) → ℝ≥0∞ → ℝ≥0∞
  | none, rhs => rhs
  | some exc, rhs =>
      rhs + 2 * CliPqxdhWithKeygenFlagProb S run M W l qep decT encT A
        (CliKeygenExcusedAbort exc run)

/-- Contents of the last `coinsFile` entry in `i` (64 B on `send`, 32 B on `recv`, 192 B on `init`,
`452 + 352 * n ≥ 452` B on `keygen`), or `none` if absent. -/
@[expose] def cliKeygenCoinsTape? (i : Inputs) : Option (List (BitVec 8)) :=
  (i.files.reverse.find? (·.1 == coinsFile)).map (·.2)

/-- Probability in `cliPqxdhExpFlaggedWithKeygen` that some ordered pair of logged 64-byte coins
tapes forms a failing honest ML-KEM-768 exchange for `W.base.Q.K`. -/
@[expose] noncomputable def CliKemFailProbWithKeygen (S : SignalPqxdh.Setup) (run : CliRun)
    (M : MathPqxdhOracles) (W : PEParamsWithKeygen) (l qep : Nat) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S l (BitVec 512)) : ℝ≥0∞ :=
  Pr{let z ← cliPqxdhExpFlaggedWithKeygen S run M W l qep decT encT
      A}[W.base.Q.K.KemFailBad (z.2.filterMap cliKeygenCoinsTape?) = true]

end CryptoVerification.E2E
