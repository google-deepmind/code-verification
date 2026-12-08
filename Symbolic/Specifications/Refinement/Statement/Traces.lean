/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Specifications.Refinement.Statement.Boot

/-!
# Post-Boot CLI Turns, Traces, Inverts, and `CoinsFreshKeygen`

**Trusted: definitions used by the statement.** Part 3 of `Symbolic/Specifications/Refinement/Statement.lean`: post-boot CLI turns, guarded calls, `CliTracesKeygen`, `InvertsGuardedKeygen`, and dual-list coin freshness (`CoinsFreshKeygen`).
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

noncomputable instance instDecidablePreKeyNoMatchKg (ks : KeygenSetup) (t : CliTurnKg) (c : CliCallKg) :
    Decidable (PreKeyNoMatchKg ks t c) :=
  Classical.propDecidable _

/-- Updated `CliTurnKg` after call `c` exits with `code`, `out`, and `files`. -/
@[expose] noncomputable def CliTurnKg.after (t : CliTurnKg) (ks : KeygenSetup) (c : CliCallKg) (code : Nat)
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

end DY.Libsignal.Composed.Refinement.Keygen
