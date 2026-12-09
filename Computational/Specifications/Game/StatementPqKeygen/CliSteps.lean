/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Game.StatementPqKeygen.DirModel

/-!
# Directory-Opaque Party States and Single-Call CLI Steps

**Trusted: definitions used by the statement.** Part 2 of `StatementPqKeygen.lean`: party states, promoted instances, driver state, and single-call CLI `init`/`send`/`recv` transitions.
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
def cliKeygenRunPure (run : CliRun) (i : Inputs) : ProbComp (Option Outcome) :=
  pure (run i)

/-- Ciphertext length gate (`DEV-CLI14`). -/
def cliKeygenLenOk (c : List (BitVec 8)) : Bool :=
  shortCiphertext c &&
  match bhDecodePreKeyMsgE c with
  | some m => decide (m.inner.length + 2048 < 2 ^ 32)
  | none => true

/-- Map `f` over the per-party states of an `GameState`, keeping all metadata unchanged. -/
def cliKeygenMapGameState {St' St Msg C : Type} (f : St' → St)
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
def cliKeygenConfigSpkS {Pt : Type} (decT : PublicKey → Option Pt)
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
def cliKeygenAfter (P : Party) (paths : List String) :
    Option Outcome → Option (List (String × List (BitVec 8)) × List (BitVec 8) × List (BitVec 8))
  | some (.exited 0 out fs) =>
      some (cliKeygenReadBack paths fs, (fs (sessionFile (keygenPartyAddress P.other))).getD [], out)
  | _ => none

/-- Run Alice's `init <Bob> bundle` call via `runM`, returning her initial `KeygenCliPartyState`
on `exited 0`. -/
def cliKeygenInitM {M : Type → Type} [Monad M] (runM : Inputs → M (Option Outcome))
    (pathsA : List String) (dirA bundleFiles : List (String × List (BitVec 8)))
    (spkPub : List.Vector (BitVec 8) 32) (t : List.Vector (BitVec 8) initiateTapeLen) :
    M (Option KeygenCliPartyState) :=
  (fun out =>
    (cliKeygenAfter .A pathsA out).map fun (dir', recA, _) =>
      { bin := { party := .A, bytes := recA, epochs := { epoch := 0, chains := [(⟨spkPub⟩, 0)] } }
        paths := pathsA
        dir := dir' }) <$> runM (cliKeygenInitInp dirA bundleFiles t)

/-- Run `send <peer>` on `s.dir` via `runM`. -/
def cliKeygenSendM {M : Type → Type} [Monad M] (runM : Inputs → M (Option Outcome))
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
def cliKeygenRecvM {M : Type → Type} [Monad M] (runM : Inputs → M (Option Outcome))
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
def cliKeygenReceiveM {M : Type → Type} [Monad M] (runM : Inputs → M (Option Outcome))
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
        if bhMalformedPreKeyForBob (!s.bin.bytes.isEmpty) hdr c then
          call ()
        else if s.bin.bytes.isEmpty || s.bin.epochs.epoch == 0 then pure none
        else if c.head? == some msgTypeWhisper then call ()
        else pure none

/-- Monadic `SMSchemeRM` of a promoted `keygen`-backed instance. -/
def cliKeygenSchemeM {M : Type → Type} [Monad M] (runM : Inputs → M (Option Outcome))
    (l : Nat) (regIdA : BitVec 32) (hdr : SignalPqxdh.HandshakeHdr)
    (stA0 stB0 : KeygenCliPartyState) :
    SMSchemeRM M Unit KeygenCliPartyState (Plain l) (BitVec 512) (BitVec 256) Bytes where
  initA _ := stA0
  initB _ := stB0
  send s m rs := cliKeygenSendM runM s m.toList rs
  receive s c rc := cliKeygenReceiveM runM l regIdA hdr s c rc

end CryptoVerification.E2E
