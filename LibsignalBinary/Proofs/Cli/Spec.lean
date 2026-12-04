/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import LibsignalBinary.Proofs.SpecLemmas.SignalSession.RunProofDefs
public import LibsignalBinary.Proofs.SignalSession.Cli.Parity.FilesExtParity -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SignalSession.Cli.Run.Proofs.PksmTryFrom.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.AddressParamDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.LinkBase

/-!
# `libsignal-cli` CLI Harness, I/O, Handshake & Ratchet Subsystem Specification

States `CliExtendedElfCorrect` and `CliSatisfiesModule pl` for `GeneratedLean.CliAtoms` (`main`,
`libsignal_cli_io`, `libsignal_cli_handshake`, `libsignal_cli_ratchet`, `log`, `hex`) composed over
the full `LibsignalCliStaticLoaded` / `LibsignalCliStaticWritable` bundles (`LibsignalBinary`).

`CliExtendedElfCorrect` packages baseline `CliPqxdhElfCorrect` and `CliRejectsMalformedCommandLine`
together with the 10 pure bounded-I/O `OutcomeOrExcusedAbort (CliReachesSampleNttStuck elf)` clauses
at `realPEParams` (archived non-matching session record bytes, `stdinCapBytes` pre-key rejection,
general `Pksm.pksmParse` pre-key `recv` paths, and flat-bundle `init` paths) plus `InputsEquivRaw`
extensionality corollaries (`cliRun_eq_of_inputsEquivRaw`,
`cliReachesSampleNttStuck_iff_of_inputsEquivRaw`), enabling `ElfRefinementBridge` to derive
`CompRefinesCliBinary` purely in `Symbolic` with zero `Arm64.Step` proofs.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.Spec

open Arm64
open Arm64.Process (ElfImage ProcessInputs STACK_BASE_MIN initFsState)
open Carbon (SepProp memPool)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (MuslRustTlsPhdrLayout)
open CryptoGames.LibsignalSession (GhostState SessionState)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage Session)
open CryptoVerification.E2E (
  PEParams PreKeyBundleFields PreKeyMessageFields RecordExtras UnreachedPqxdhPrimitives
  encStateUnderExtras encodeRecordUnderExtras initiateTapeLen lenField pqxdhSessionParams
  pqxdhSpqrSession wirePrekey wireWhisper
)
open CryptoVerification.SignalSession (
  Address CliPqxdhElfCorrect CliReachesSampleNttStuck CliReachesSampleNttStuckKeygen
  CliRejectsMalformedCommandLine CliRunsTo FsReadEquiv Inputs InputsFsValid Outcome
  OutcomeDirReadEquiv OutcomeMatchesModelExceptPath OutcomeOrExcusedAbort PqParty PqSessionMatches
  PqxdhPartyInSpecDomain PublicBundle bundleDir cliProcessInputs cliRun fileCapBytes filesOf
  maxPlaintextBytes partyAddress pqInitModel pqInputs pqRecvInputs pqRecvPrekeyModel
  pqxdhExpectedOutcome publicBundleOf realPEParams sessionFile stdinCapBytes
)
open CryptoVerification.SignalSession.Cli.RunProofs.Pksm (pksmParse)
open LibsignalBinary.Proofs.SignalSession.Cli.Parity (
  FilesVisibleRaw InputsEquivRaw LoadableFile loadState_eq_of_inputsEquiv_of_visible_of_loadable
)
open LibsignalBinary.Proofs.Crypto.Spec (CryptoSampleNttSymtab)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  CliSpecPqxdhKeygenForOrExcusedAbort NoMatchSessionFilePureFor OutcomeMatchesModelExceptPathFor
  PqxdhPartyInSpecDomainFor ValidAddressPair addrOfParty pqInitInputsFRawFor pqInitModelFor
  pqRecvInputsFor pqRecvMatchingPmModelFor pqRecvPrekeyModelFor pqRecvWhisperModelFor
  pqSendInputsFor pqSendModelFor pqxdhExpectedOutcomeFor
)
open LibsignalBinary.Proofs.Cli.Base (CliPlacement)
open LibsignalBinary.Proofs.LinkBase (
  LibsignalCliFullPlacement LibsignalCliStaticLoaded LibsignalCliStaticWritable
)

/-! ## Pure Pre-Key `recv` and Flat-Bundle `init` Models -/

/-- Strips leading tag byte `tag` and packages the remaining `n` bytes as a vector, or `none` on
mismatch. -/
@[expose] def pkVecTag? (tag : BitVec 8) (n : Nat) (l : List (BitVec 8)) :
    Option (List.Vector (BitVec 8) n) :=
  match l with
  | t :: rest => if h : t = tag ∧ rest.length = n then some ⟨rest, h.2⟩ else none
  | [] => none

/-- Extracts `PreKeyMessageFields` from a version-4 `PreKeySignalMessage` carrying a 1568-byte
`0x08`-prefixed Kyber ciphertext. -/
@[expose] def pkToE? (pm : PreKeySignalMessage) : Option PreKeyMessageFields :=
  if pm.messageVersion ≠ 4#8 then none
  else
    match pm.kyberPayload with
    | none => none
    | some kp =>
      match pkVecTag? 8#8 1568 kp.ciphertext with
      | none => none
      | some ct =>
        some { regId := pm.registrationId, opkId := pm.preKeyId, spkId := pm.signedPreKeyId,
               kpkId := kp.preKeyId, kyberCt := ct, baseKey := pm.baseKey.bytes,
               idPub := pm.identityKey.publicKey.bytes, inner := pm.message.serialized }

/-- Reconstructs the `Session` stored on disk for a PQXDH domain session `(x, g)`. -/
@[expose] def pqSessionOf (x : RecordExtras) (g : GhostState (List (BitVec 8))) :
    Session (List (BitVec 8)) where
  state := g.session
  pendingPreKey := if g.session.pendingPreKey then some x.pending else none
  pendingKyberPreKey := if g.session.pendingPreKey then x.kyber else none
  localRegistrationId := x.localRegistrationId
  remoteRegistrationId := x.remoteRegistrationId
  aliceBaseKey := x.aliceBaseKey

/-- Session-matching predicate (`promote_matching_session`): `s.state.version` equals the message
version and `s.aliceBaseKey` equals the serialized base key. -/
@[expose] def SessMatchesPm (s : Session (List (BitVec 8))) (pm : PreKeySignalMessage) : Prop :=
  s.state.version = pm.messageVersion.zeroExtend 32 ∧ s.aliceBaseKey = pm.baseKey.serialize

instance instDecidableSessMatchesPm (s : Session (List (BitVec 8))) (pm : PreKeySignalMessage) :
    Decidable (SessMatchesPm s pm) := by
  unfold SessMatchesPm; infer_instance

/-- Pure Path-B matching-session pre-key `recv` model on an arbitrary parsed `PreKeySignalMessage`. -/
@[expose] def pqRecvMatchingPmModel (W : PEParams) (st : PqParty)
    (x : RecordExtras) (g : GhostState (List (BitVec 8)))
    (pm : PreKeySignalMessage) (rc : BitVec 256) :
    Option (Option (PqParty × List (BitVec 8))) :=
  let idA := pm.identityKey
  if !st.trusts idA then some none
  else if g.session.remoteIdentity ≠ some idA then some none
  else
    match SessionState.tryDecryptFromRecord W.C (pqxdhSpqrSession W)
        ((pqxdhSessionParams W).expectedAddrs g.party) pm.message .preKey rc g.session with
    | (.ok pt, s') =>
      some (some ({ st with peerId := some idA, session := some (x, { g with session := s' }) }, pt))
    | (.error .panic, _) => none
    | (.error _, _) => some none

/-- Serialized `RecordStructure` written when establishing `(x', g')` over a non-matching session
`(x, g)` (clearing `pendingPreKey` on the archived session). -/
@[expose] def noMatchRecordBytes (x : RecordExtras) (g : GhostState (List (BitVec 8)))
    (x' : RecordExtras) (g' : GhostState (List (BitVec 8))) : List (BitVec 8) :=
  encodeRecordUnderExtras (fun _ => x') g' ++
    lenField 2 (encStateUnderExtras x { g.session with pendingPreKey := false })

/-- Session-file content postcondition on an accepted non-matching pre-key `recv` over `(x, g)`. -/
@[expose] def NoMatchSessionFilePure (X : UnreachedPqxdhPrimitives) (P : PEParams) (st : PqParty)
    (x : RecordExtras) (g : GhostState (List (BitVec 8))) (m : PreKeyMessageFields)
    (rc : BitVec 256) (o : Outcome) : Prop :=
  ∀ st' out x' g',
    pqRecvPrekeyModel X P { st with session := none } m rc = some (some (st', out)) →
    st'.session = some (x', g') →
    ∀ code out' fs, o = .exited code out' fs →
      fs (sessionFile (partyAddress st.party.other)) = some (noMatchRecordBytes x g x' g')

/-- 32-bit unsigned integer assembled from little-endian bytes `b0 b1 b2 b3`. -/
@[expose] def ofLe32 (b0 b1 b2 b3 : BitVec 8) : BitVec 32 := b3 ++ b2 ++ b1 ++ b0

/-- 4-byte little-endian `u32` parser (`registration-id`). -/
@[expose] def readU32LE : List (BitVec 8) → Option (BitVec 32)
  | [b0, b1, b2, b3] => some (ofLe32 b0 b1 b2 b3)
  | _ => none

/-- Pure model of `split_id(file)`: splits a 4-byte little-endian `u32` ID from the remaining slice. -/
@[expose] def splitId : List (BitVec 8) → Option (BitVec 32 × List (BitVec 8))
  | b0 :: b1 :: b2 :: b3 :: rest => some (ofLe32 b0 b1 b2 b3, rest)
  | _ => none

/-- Pure model of `split_signed(file)`: splits a 4-byte ID, key slice, and 64-byte trailing
signature. -/
@[expose] def splitSigned (file : List (BitVec 8)) :
    Option (BitVec 32 × List (BitVec 8) × List (BitVec 8)) :=
  match splitId file with
  | none => none
  | some (id, rest) =>
    if 64 ≤ rest.length then some (id, rest.take (rest.length - 64), rest.drop (rest.length - 64))
    else none

/-- Normalizes a serialized Curve25519 public key (`0x05 :: rest` with `32 ≤ rest.length`). -/
@[expose] def normDjbKey : List (BitVec 8) → Option (List (BitVec 8))
  | b :: rest => if b = 5#8 ∧ 32 ≤ rest.length then some (5#8 :: rest.take 32) else none
  | [] => none

/-- Normalizes a serialized Kyber-1024 public key (`0x08 :: rest` with `rest.length = 1568`). -/
@[expose] def normKyberKey : List (BitVec 8) → Option (List (BitVec 8))
  | b :: rest => if b = 8#8 ∧ rest.length = 1568 then some (8#8 :: rest) else none
  | [] => none

/-- Byte-level bundle directory parser matching `read_bundle` at `device = 1#8`. -/
@[expose] def parseBundleDir (d : String → Option (List (BitVec 8))) (dirName : String) :
    Option PublicBundle :=
  let fileBytes (name : String) : List (BitVec 8) := (d (dirName ++ "/" ++ name)).getD []
  do
    let identityKey ← normDjbKey (fileBytes "identity-key")
    let registrationId ← readU32LE (fileBytes "registration-id")
    let (signedId, spkKeyRaw, signedSig) ← splitSigned (fileBytes "signed-pre-key")
    let signedKey ← normDjbKey spkKeyRaw
    let (kyberId, kpkKeyRaw, kyberSig) ← splitSigned (fileBytes "kyber-pre-key")
    let kyberKey ← normKyberKey kpkKeyRaw
    let oneTime ← (if (fileBytes "one-time-pre-key").isEmpty then some none else do
        let (opkId, opkKeyRaw) ← splitId (fileBytes "one-time-pre-key")
        let opkKey ← normDjbKey opkKeyRaw
        some (some (opkId, opkKey)))
    some { identityKey, registrationId, signedId, signedKey, signedSig,
           kyberId, kyberKey, kyberSig, oneTime }

/-- The five bundle filenames opened by `read_bundle`. -/
@[expose] def bundleReadNames : List String :=
  ["identity-key", "registration-id", "signed-pre-key", "kyber-pre-key", "one-time-pre-key"]

/-- Every bundle directory entry read by `read_bundle` has size at most `fileCapBytes` (`2 ^ 21`). -/
@[expose] def BundleReadWithinCap (d : String → Option (List (BitVec 8))) (dirName : String) :
    Prop :=
  ∀ name ∈ bundleReadNames, ((d (dirName ++ "/" ++ name)).getD []).length ≤ fileCapBytes

instance instDecidableBundleReadWithinCap (d : String → Option (List (BitVec 8)))
    (dirName : String) : Decidable (BundleReadWithinCap d dirName) := by
  unfold BundleReadWithinCap; infer_instance

/-- Flat bundle file entries: every path normalizes to `[bundleDir, name]` and has length `< 2^31`. -/
@[expose] def BundleFilesFlatRaw (files : List (String × List (BitVec 8))) : Prop :=
  ∀ f ∈ files, (∃ name, Arm64.normalizePath f.1 = [bundleDir, name]) ∧ f.2.length < 2 ^ 31

/-- CLI `init` input for party `st` over an arbitrary flat bundle file list `files` and 192-byte
randomness tape `t`. -/
@[expose] def pqInitInputsFRaw (P : PEParams) (st : PqParty)
    (files : List (String × List (BitVec 8)))
    (t : List.Vector (BitVec 8) initiateTapeLen) : Inputs :=
  pqInputs P st (.init (partyAddress st.party.other) bundleDir) files t.toList []

/-! ## `InputsEquivRaw` Extensionality for `cliRun` and `CliReachesSampleNttStuck` -/

/-- Under `InputsEquivRaw`, `FilesVisibleRaw`, and `LoadableFile`, `cliRun elf` produces identical
outcomes on `i` and `i'`. -/
theorem cliRun_eq_of_inputsEquivRaw (elf : ElfImage) {i i' : Inputs}
    (heq : InputsEquivRaw i i') (hvis : FilesVisibleRaw i.files) (hvis' : FilesVisibleRaw i'.files)
    (hload : ∀ f ∈ i.files, LoadableFile f) (hload' : ∀ f ∈ i'.files, LoadableFile f) :
    cliRun elf i = cliRun elf i' := by
  have hls := loadState_eq_of_inputsEquiv_of_visible_of_loadable elf heq hvis hvis' hload hload'
  unfold cliRun CliRunsTo
  rw [hls]

/-- Under `InputsEquivRaw`, `FilesVisibleRaw`, and `LoadableFile`, `CliReachesSampleNttStuck elf`
is invariant between `i` and `i'`. -/
theorem cliReachesSampleNttStuck_iff_of_inputsEquivRaw (elf : ElfImage) {i i' : Inputs}
    (heq : InputsEquivRaw i i') (hvis : FilesVisibleRaw i.files) (hvis' : FilesVisibleRaw i'.files)
    (hload : ∀ f ∈ i.files, LoadableFile f) (hload' : ∀ f ∈ i'.files, LoadableFile f) :
    CliReachesSampleNttStuck elf i ↔ CliReachesSampleNttStuck elf i' := by
  have hls := loadState_eq_of_inputsEquiv_of_visible_of_loadable elf heq hvis hvis' hload hload'
  unfold CliReachesSampleNttStuck
  simp only [hls]

/-- Under `InputsEquivRaw`, `FilesVisibleRaw`, and `LoadableFile`,
`CliReachesSampleNttStuckKeygen elf` is invariant between `i` and `i'`. -/
theorem cliReachesSampleNttStuckKeygen_iff_of_inputsEquivRaw (elf : ElfImage) {i i' : Inputs}
    (heq : InputsEquivRaw i i') (hvis : FilesVisibleRaw i.files) (hvis' : FilesVisibleRaw i'.files)
    (hload : ∀ f ∈ i.files, LoadableFile f) (hload' : ∀ f ∈ i'.files, LoadableFile f) :
    CliReachesSampleNttStuckKeygen elf i ↔ CliReachesSampleNttStuckKeygen elf i' := by
  have hls := loadState_eq_of_inputsEquiv_of_visible_of_loadable elf heq hvis hvis' hload hload'
  unfold CliReachesSampleNttStuckKeygen
  simp only [hls]

/-! ## Extended Whole-Process Functional Correctness and Subsystem Contract -/

/-- `i₂` is a directory-read-equivalent filesystem twin of canonical input `inp`: valid for
`ElfImage.loadState` (`InputsFsValid`), identical `argv`/`stdin`, and `FsReadEquiv` on initial
filesystem states (allowing omitted empty `.base-keys` and arbitrary untouched `public/*`). -/
@[expose] def IsFsTwin (inp i₂ : Inputs) : Prop :=
  InputsFsValid i₂ ∧ i₂.argv = inp.argv ∧ i₂.stdin = inp.stdin ∧
    FsReadEquiv (initFsState (cliProcessInputs inp)) (initFsState (cliProcessInputs i₂))

/-- Address-parametric, Plan-3 `FsReadEquiv`-lifted whole-process clauses over arbitrary
`ValidAddressPair aA aB` and `PqxdhPartyInSpecDomainFor realPEParams aA aB st` (`OA-1e`).
Every clause directly concludes `OutcomeOrExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) i₂`
modulo `OutcomeDirReadEquiv (filesOf inp.files) (filesOf i₂.files)` against the canonical expected
outcome on `inp`. -/
structure CliExtendedForTwins (elf : ElfImage) : Prop where
  sendFor :
    ∀ {aA aB : Address}, ValidAddressPair aA aB →
    ∀ (st : PqParty), PqxdhPartyInSpecDomainFor realPEParams aA aB st →
    ∀ (m : List (BitVec 8)) (r : List.Vector (BitVec 8) 64) (i₂ : Inputs),
      m.length < 2 ^ 32 →
      let inp := pqSendInputsFor realPEParams aA aB st m r
      IsFsTwin inp i₂ →
      let e :=
        if m.length > stdinCapBytes then .exited 2 [] (filesOf inp.files)
        else if m.length > maxPlaintextBytes then .exited 1 [] (filesOf inp.files)
        else pqxdhExpectedOutcomeFor realPEParams aA aB inp
          (pqSendModelFor realPEParams aA aB st m r.toList)
      OutcomeOrExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) i₂
        (OutcomeDirReadEquiv (filesOf inp.files) (filesOf i₂.files) e)
  recvWhisperFor :
    ∀ {aA aB : Address}, ValidAddressPair aA aB →
    ∀ (st : PqParty), PqxdhPartyInSpecDomainFor realPEParams aA aB st →
    ∀ (body : List (BitVec 8)) (rc : BitVec 256) (i₂ : Inputs),
      body.length < 2 ^ 32 →
      let inp := pqRecvInputsFor realPEParams aA aB st (wireWhisper :: body) rc
      IsFsTwin inp i₂ →
      let e :=
        if (wireWhisper :: body).length > stdinCapBytes then .exited 2 [] (filesOf inp.files)
        else pqxdhExpectedOutcomeFor realPEParams aA aB inp
          (pqRecvWhisperModelFor realPEParams aA aB st body rc)
      OutcomeOrExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) i₂
        (OutcomeDirReadEquiv (filesOf inp.files) (filesOf i₂.files) e)
  recvOtherFor :
    ∀ {aA aB : Address}, ValidAddressPair aA aB →
    ∀ (st : PqParty), PqxdhPartyInSpecDomainFor realPEParams aA aB st →
    ∀ (c : List (BitVec 8)) (rc : BitVec 256) (i₂ : Inputs),
      c.length < 2 ^ 32 → c.head? ≠ some wireWhisper → c.head? ≠ some wirePrekey →
      let inp := pqRecvInputsFor realPEParams aA aB st c rc
      IsFsTwin inp i₂ →
      let e :=
        if c.length > stdinCapBytes then .exited 2 [] (filesOf inp.files)
        else .exited 1 [] (filesOf inp.files)
      OutcomeOrExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) i₂
        (OutcomeDirReadEquiv (filesOf inp.files) (filesOf i₂.files) e)
  recvOverStdinCapFor :
    ∀ {aA aB : Address}, ValidAddressPair aA aB →
    ∀ (st : PqParty), PqxdhPartyInSpecDomainFor realPEParams aA aB st →
    ∀ (body : List (BitVec 8)) (rc : BitVec 256) (i₂ : Inputs),
      (wirePrekey :: body).length ≤ 2 ^ 32 →
      (wirePrekey :: body).length > stdinCapBytes →
      let inp := pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc
      IsFsTwin inp i₂ →
      OutcomeOrExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) i₂
        (OutcomeDirReadEquiv (filesOf inp.files) (filesOf i₂.files)
          (.exited 2 [] (filesOf inp.files)))
  pksmParseNoneFor :
    ∀ {aA aB : Address}, ValidAddressPair aA aB →
    ∀ (st : PqParty), PqxdhPartyInSpecDomainFor realPEParams aA aB st →
    ∀ (body : List (BitVec 8)) (rc : BitVec 256) (i₂ : Inputs),
      body.length < 2 ^ 32 → pksmParse body = none →
      let inp := pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc
      IsFsTwin inp i₂ →
      let e :=
        if (wirePrekey :: body).length > stdinCapBytes then .exited 2 [] (filesOf inp.files)
        else .exited 1 [] (filesOf inp.files)
      OutcomeOrExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) i₂
        (OutcomeDirReadEquiv (filesOf inp.files) (filesOf i₂.files) e)
  untypedRejectFor :
    ∀ {aA aB : Address}, ValidAddressPair aA aB →
    ∀ (st : PqParty), PqxdhPartyInSpecDomainFor realPEParams aA aB st →
    ∀ (body : List (BitVec 8)) (pm : PreKeySignalMessage) (rc : BitVec 256) (i₂ : Inputs),
      body.length < 2 ^ 32 → pksmParse body = some pm → pkToE? pm = none →
      (∀ x g, st.session = some (x, g) → ¬ SessMatchesPm (pqSessionOf x g) pm) →
      let inp := pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc
      IsFsTwin inp i₂ →
      let e :=
        if (wirePrekey :: body).length > stdinCapBytes then .exited 2 [] (filesOf inp.files)
        else .exited 1 [] (filesOf inp.files)
      OutcomeOrExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) i₂
        (OutcomeDirReadEquiv (filesOf inp.files) (filesOf i₂.files) e)
  matchingPathBFor :
    ∀ {aA aB : Address}, ValidAddressPair aA aB →
    ∀ (st : PqParty) (x : RecordExtras) (g : GhostState (List (BitVec 8)))
      (body : List (BitVec 8)) (pm : PreKeySignalMessage) (rc : BitVec 256) (i₂ : Inputs),
      PqxdhPartyInSpecDomainFor realPEParams aA aB st → st.session = some (x, g) →
      body.length < 2 ^ 32 →
      pksmParse body = some pm → SessMatchesPm (pqSessionOf x g) pm →
      let inp := pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc
      IsFsTwin inp i₂ →
      let e :=
        if (wirePrekey :: body).length > stdinCapBytes then .exited 2 [] (filesOf inp.files)
        else pqxdhExpectedOutcomeFor realPEParams aA aB inp
          (pqRecvMatchingPmModelFor realPEParams aA aB st x g pm rc)
      OutcomeOrExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) i₂
        (OutcomeDirReadEquiv (filesOf inp.files) (filesOf i₂.files) e)
  validMatchFor :
    ∀ (X : UnreachedPqxdhPrimitives) {aA aB : Address}, ValidAddressPair aA aB →
    ∀ (st : PqParty), PqxdhPartyInSpecDomainFor realPEParams aA aB st →
    ∀ (body : List (BitVec 8)) (pm : PreKeySignalMessage) (m : PreKeyMessageFields)
      (rc : BitVec 256) (i₂ : Inputs),
      body.length < 2 ^ 32 → pksmParse body = some pm → pkToE? pm = some m →
      m.inner.length + 2048 < 2 ^ 32 →
      (∀ x g, st.session = some (x, g) → PqSessionMatches x g m) →
      let inp := pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc
      IsFsTwin inp i₂ →
      let e :=
        if (wirePrekey :: body).length > stdinCapBytes then .exited 2 [] (filesOf inp.files)
        else pqxdhExpectedOutcomeFor realPEParams aA aB inp
          (pqRecvPrekeyModelFor X realPEParams aA aB st m rc)
      OutcomeOrExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) i₂
        (OutcomeDirReadEquiv (filesOf inp.files) (filesOf i₂.files) e)
  validOverFor :
    ∀ (X : UnreachedPqxdhPrimitives) {aA aB : Address}, ValidAddressPair aA aB →
    ∀ (st : PqParty), PqxdhPartyInSpecDomainFor realPEParams aA aB st →
    ∀ (x : RecordExtras) (g : GhostState (List (BitVec 8))), st.session = some (x, g) →
    ∀ (body : List (BitVec 8)) (pm : PreKeySignalMessage) (m : PreKeyMessageFields)
      (rc : BitVec 256) (i₂ : Inputs),
      body.length < 2 ^ 32 → pksmParse body = some pm → pkToE? pm = some m →
      m.inner.length + 2048 < 2 ^ 32 → ¬ PqSessionMatches x g m →
      let inp := pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc
      IsFsTwin inp i₂ →
      OutcomeOrExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) i₂
        (fun o₂ => ∃ o₁,
          (if (wirePrekey :: body).length > stdinCapBytes then
             o₁ = .exited 2 [] (filesOf inp.files)
           else
             OutcomeMatchesModelExceptPathFor realPEParams aA aB inp
               (sessionFile (addrOfParty aA aB st.party.other))
               (pqRecvPrekeyModelFor X realPEParams aA aB { st with session := none } m rc) o₁ ∧
             NoMatchSessionFilePureFor X realPEParams aA aB st x g m rc o₁) ∧
          OutcomeDirReadEquiv (filesOf inp.files) (filesOf i₂.files) o₁ o₂)
  initFilesFor :
    ∀ (X : UnreachedPqxdhPrimitives) {aA aB : Address}, ValidAddressPair aA aB →
    ∀ (st : PqParty) (files : List (String × List (BitVec 8))) (b : PreKeyBundleFields)
      (t : List.Vector (BitVec 8) initiateTapeLen) (i₂ : Inputs),
      PqxdhPartyInSpecDomainFor realPEParams aA aB st →
      st.session = none →
      BundleFilesFlatRaw files →
      BundleReadWithinCap (filesOf files) bundleDir →
      parseBundleDir (filesOf files) bundleDir = some (publicBundleOf b) →
      let inp := pqInitInputsFRawFor realPEParams aA aB st files t
      IsFsTwin inp i₂ →
      OutcomeOrExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) i₂
        (OutcomeDirReadEquiv (filesOf inp.files) (filesOf i₂.files)
          (pqxdhExpectedOutcomeFor realPEParams aA aB inp
            (pqInitModelFor X realPEParams st b t)))
  initOverFileCapFor :
    ∀ {aA aB : Address}, ValidAddressPair aA aB →
    ∀ (st : PqParty) (files : List (String × List (BitVec 8)))
      (t : List.Vector (BitVec 8) initiateTapeLen) (i₂ : Inputs),
      PqxdhPartyInSpecDomainFor realPEParams aA aB st →
      st.session = none →
      BundleFilesFlatRaw files →
      ¬ BundleReadWithinCap (filesOf files) bundleDir →
      let inp := pqInitInputsFRawFor realPEParams aA aB st files t
      IsFsTwin inp i₂ →
      OutcomeOrExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) i₂
        (OutcomeDirReadEquiv (filesOf inp.files) (filesOf i₂.files)
          (.exited 1 [] (filesOf inp.files)))
  initRejectFor :
    ∀ {aA aB : Address}, ValidAddressPair aA aB →
    ∀ (st : PqParty) (files : List (String × List (BitVec 8)))
      (t : List.Vector (BitVec 8) initiateTapeLen) (i₂ : Inputs),
      PqxdhPartyInSpecDomainFor realPEParams aA aB st →
      st.session = none →
      BundleFilesFlatRaw files →
      parseBundleDir (filesOf files) bundleDir = none →
      let inp := pqInitInputsFRawFor realPEParams aA aB st files t
      IsFsTwin inp i₂ →
      OutcomeOrExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) i₂
        (OutcomeDirReadEquiv (filesOf inp.files) (filesOf i₂.files)
          (.exited 1 [] (filesOf inp.files)))

/-- Extended whole-process functional correctness and bounded-I/O totality contract of `elf`
consumed by both the computational binary headline (`CliPqxdhElfCorrect elf`) and the
symbolic refinement bridge (`ElfRefinementBridge`). -/
structure CliExtendedElfCorrect (elf : ElfImage) : Prop where
  pqxdh_correct : CliPqxdhElfCorrect elf
  rejects_malformed : CliRejectsMalformedCommandLine (cliRun elf)
  recvOverStdinCap :
    ∀ (st : PqParty), PqxdhPartyInSpecDomain realPEParams st →
      ∀ (body : List (BitVec 8)) (rc : BitVec 256),
        (wirePrekey :: body).length < 2 ^ 32 →
        (wirePrekey :: body).length > stdinCapBytes →
        let inp := pqRecvInputs realPEParams st (wirePrekey :: body) rc
        OutcomeOrExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) inp
          (· = .exited 2 [] (filesOf inp.files))
  canonicalNoMatch :
    ∀ (X : UnreachedPqxdhPrimitives) (st : PqParty),
      PqxdhPartyInSpecDomain realPEParams st →
      ∀ (x : RecordExtras) (g : GhostState (List (BitVec 8))), st.session = some (x, g) →
      ∀ (m : PreKeyMessageFields) (rc : BitVec 256),
        m.inner.length + 2048 < 2 ^ 32 → ¬ PqSessionMatches x g m →
        let inp := pqRecvInputs realPEParams st (wirePrekey :: m.bytes) rc
        OutcomeOrExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) inp
          (fun o => if (wirePrekey :: m.bytes).length > stdinCapBytes then
              o = .exited 2 [] (filesOf inp.files)
            else
              OutcomeMatchesModelExceptPath realPEParams inp
                (sessionFile (partyAddress st.party.other))
                (pqRecvPrekeyModel X realPEParams { st with session := none } m rc) o ∧
              NoMatchSessionFilePure X realPEParams st x g m rc o)
  pksmParseNone :
    ∀ (st : PqParty), PqxdhPartyInSpecDomain realPEParams st →
      ∀ (body : List (BitVec 8)) (rc : BitVec 256),
        body.length < 2 ^ 32 → pksmParse body = none →
        let inp := pqRecvInputs realPEParams st (wirePrekey :: body) rc
        OutcomeOrExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) inp
          (· = if (wirePrekey :: body).length > stdinCapBytes then
              .exited 2 [] (filesOf inp.files)
            else
              .exited 1 [] (filesOf inp.files))
  untypedReject :
    ∀ (st : PqParty), PqxdhPartyInSpecDomain realPEParams st →
      ∀ (body : List (BitVec 8)) (pm : PreKeySignalMessage) (rc : BitVec 256),
        body.length < 2 ^ 32 → pksmParse body = some pm → pkToE? pm = none →
        (∀ x g, st.session = some (x, g) → ¬ SessMatchesPm (pqSessionOf x g) pm) →
        let inp := pqRecvInputs realPEParams st (wirePrekey :: body) rc
        OutcomeOrExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) inp
          (· = if (wirePrekey :: body).length > stdinCapBytes then
              .exited 2 [] (filesOf inp.files)
            else
              .exited 1 [] (filesOf inp.files))
  matchingPathB :
    ∀ (st : PqParty) (x : RecordExtras) (g : GhostState (List (BitVec 8)))
      (body : List (BitVec 8)) (pm : PreKeySignalMessage) (rc : BitVec 256),
      PqxdhPartyInSpecDomain realPEParams st → st.session = some (x, g) →
      body.length < 2 ^ 32 →
      pksmParse body = some pm → SessMatchesPm (pqSessionOf x g) pm →
      let inp := pqRecvInputs realPEParams st (wirePrekey :: body) rc
      OutcomeOrExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) inp
        (· = if (wirePrekey :: body).length > stdinCapBytes then
            .exited 2 [] (filesOf inp.files)
          else
            pqxdhExpectedOutcome realPEParams inp
              (pqRecvMatchingPmModel realPEParams st x g pm rc))
  validMatch :
    ∀ (X : UnreachedPqxdhPrimitives) (st : PqParty),
      PqxdhPartyInSpecDomain realPEParams st →
      ∀ (body : List (BitVec 8)) (pm : PreKeySignalMessage) (m : PreKeyMessageFields)
        (rc : BitVec 256),
        body.length < 2 ^ 32 → pksmParse body = some pm → pkToE? pm = some m →
        m.inner.length + 2048 < 2 ^ 32 →
        (∀ x g, st.session = some (x, g) → PqSessionMatches x g m) →
        let inp := pqRecvInputs realPEParams st (wirePrekey :: body) rc
        OutcomeOrExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) inp
          (· = if (wirePrekey :: body).length > stdinCapBytes then
              .exited 2 [] (filesOf inp.files)
            else
              pqxdhExpectedOutcome realPEParams inp
                (pqRecvPrekeyModel X realPEParams st m rc))
  validOver :
    ∀ (X : UnreachedPqxdhPrimitives) (st : PqParty),
      PqxdhPartyInSpecDomain realPEParams st →
      ∀ (x : RecordExtras) (g : GhostState (List (BitVec 8))), st.session = some (x, g) →
      ∀ (body : List (BitVec 8)) (pm : PreKeySignalMessage) (m : PreKeyMessageFields)
        (rc : BitVec 256),
        body.length < 2 ^ 32 → pksmParse body = some pm → pkToE? pm = some m →
        m.inner.length + 2048 < 2 ^ 32 → ¬ PqSessionMatches x g m →
        let inp := pqRecvInputs realPEParams st (wirePrekey :: body) rc
        OutcomeOrExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) inp
          (fun o => if (wirePrekey :: body).length > stdinCapBytes then
              o = .exited 2 [] (filesOf inp.files)
            else
              OutcomeMatchesModelExceptPath realPEParams inp
                (sessionFile (partyAddress st.party.other))
                (pqRecvPrekeyModel X realPEParams { st with session := none } m rc) o ∧
              NoMatchSessionFilePure X realPEParams st x g m rc o)
  initFiles :
    ∀ (X : UnreachedPqxdhPrimitives) (st : PqParty)
      (files : List (String × List (BitVec 8))) (b : PreKeyBundleFields)
      (t : List.Vector (BitVec 8) initiateTapeLen) (i : Inputs),
      InputsEquivRaw i (pqInitInputsFRaw realPEParams st files t) →
      FilesVisibleRaw i.files →
      (∀ f ∈ i.files, LoadableFile f) →
      PqxdhPartyInSpecDomain realPEParams st →
      st.session = none →
      BundleFilesFlatRaw files →
      BundleReadWithinCap (filesOf files) bundleDir →
      parseBundleDir (filesOf files) bundleDir = some (publicBundleOf b) →
      OutcomeOrExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) i
        (· = pqxdhExpectedOutcome realPEParams (pqInitInputsFRaw realPEParams st files t)
          (pqInitModel X realPEParams st b t))
  initOverFileCap :
    ∀ (st : PqParty) (files : List (String × List (BitVec 8)))
      (t : List.Vector (BitVec 8) initiateTapeLen) (i : Inputs),
      InputsEquivRaw i (pqInitInputsFRaw realPEParams st files t) →
      FilesVisibleRaw i.files →
      (∀ f ∈ i.files, LoadableFile f) →
      PqxdhPartyInSpecDomain realPEParams st →
      st.session = none →
      BundleFilesFlatRaw files →
      ¬ BundleReadWithinCap (filesOf files) bundleDir →
      OutcomeOrExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) i
        (· = .exited 1 [] (filesOf (pqInitInputsFRaw realPEParams st files t).files))
  initReject :
    ∀ (st : PqParty) (files : List (String × List (BitVec 8)))
      (t : List.Vector (BitVec 8) initiateTapeLen) (i : Inputs),
      InputsEquivRaw i (pqInitInputsFRaw realPEParams st files t) →
      FilesVisibleRaw i.files →
      (∀ f ∈ i.files, LoadableFile f) →
      PqxdhPartyInSpecDomain realPEParams st →
      st.session = none →
      BundleFilesFlatRaw files →
      parseBundleDir (filesOf files) bundleDir = none →
      OutcomeOrExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) i
        (· = .exited 1 [] (filesOf (pqInitInputsFRaw realPEParams st files t).files))
  keygenFor :
    CliSpecPqxdhKeygenForOrExcusedAbort (CliReachesSampleNttStuckKeygen elf) (cliRun elf)
      realPEParams
  extendedFor : CliExtendedForTwins elf

/-- Existential byte-level wrapper pairing `ElfImage.parse bytes = .ok elf` with
`CliExtendedElfCorrect elf`. -/
@[expose] def CliExtendedBinaryCorrect (bytes : List (BitVec 8)) : Prop :=
  ∃ elf : ElfImage, ElfImage.parse bytes = .ok elf ∧ CliExtendedElfCorrect elf

/-- Abstract `SatisfiesModule` contract for the CLI subsystem (`CliAtoms` `main` +
`libsignal_cli_io` + `libsignal_cli_{handshake,ratchet}` composed over `MuslRust`, `Mallocng`,
`RustStd`, `Runtime`, `Wire`, `Crypto`, `Protocol`, and `Spqr` in `LibsignalBinary`). -/
structure CliSatisfiesModule (pl : LinkPlacement) : Prop where
  placement : CliPlacement pl
  /-- Whole-process functional correctness and totality for any `ET_EXEC` ELF `elf` carved at `pl`
      whose loaded/writable segments satisfy `LibsignalCliStaticLoaded` and
      `LibsignalCliStaticWritable`. -/
  elf_extended_correct :
    ∀ {elf : ElfImage} {phdrAddr entryAddr tdataVaddr : BitVec 64} {phnum tlsIdx : Nat}
      {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx WritableInit : SepProp},
      LibsignalCliFullPlacement pl entryAddr →
      elf.WellFormed = true →
      elf.entry = entryAddr →
      elf.phdrVaddr = phdrAddr →
      elf.phent = 56 →
      elf.phnum = phnum →
      elf.brkStart.toNat ≤ STACK_BASE_MIN →
      (∀ {inputs : ProcessInputs} {s0 : State},
        elf.loadState inputs = .ok s0 →
        memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
          |==> (LoadedCtx ∗ WritableInit)) →
      MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes tdataBytes →
      (LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) →
      (WritableInit ⊢ LibsignalCliStaticWritable pl) →
      CryptoSampleNttSymtab elf pl →
      CliExtendedElfCorrect elf

end LibsignalBinary.Proofs.Cli.Spec
