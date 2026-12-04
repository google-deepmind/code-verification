/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.LegacyFromInit.Statement
public import LibsignalBinary.Specifications.SignalSession.PqDirNoMatch
public import LibsignalBinary.Proofs.Cli.AddressParamDefs -- proof-setup: allow-public-import

/-!
# Machine-Free PQXDH CLI Model Target

Instantiates `CompRefinesCli` with model-level primitive parameters `P : PEParams`, primitive
agreement `ModelAgree`, and the PQXDH run relation `PqModelRel`, forming the machine-free
intermediate target `CompRefinesCliModel`.
-/

public section

set_option autoImplicit false

namespace DY.Libsignal.Composed.Refinement

/-- Zero-pads or truncates `b` to 32 bytes. -/
@[expose] def vec32 (b : HwBytes) : List.Vector (BitVec 8) 32 := ⟨(b ++ List.replicate 32 0).take 32, by simp⟩

end DY.Libsignal.Composed.Refinement

namespace DY.Libsignal.Composed.Refinement.Cli

open CryptoProofLib.Refinement (ByteString ExternInterpretation)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Refinement (sha256CompressFunction x25519AgreementSymbol x25519PublicKeySymbol
  aesCbcEncryptSymbol aesCbcDecryptSymbol)
open DY.Libsignal.PQXDH.Refinement (kyberEncapsSymbol kyberDecapsSymbol)
open CryptoGames.LibsignalSession (GhostState)
open CryptoVerification.E2E (PreKeyBundleFields PreKeyMessageFields UnreachedPqxdhPrimitives PEParams RecordExtras initiateTapeLen
  wireWhisper wirePrekey)
open CryptoVerification.SignalSession (Inputs Outcome PqParty filesOf pqInitInputs pqSendInputs
  pqRecvInputs pqxdhExpectedOutcome pqInitModel pqSendModel pqRecvWhisperModel pqRecvPrekeyModel
  PqSessionMatches PqxdhPartyInSpecDomain OutcomeMatchesModelExceptPath sessionFile partyAddress)

/-- Agreement between `interp` and the model primitives `P` on SHA-256 compression, AES-256-CBC,
X25519, and Kyber-1024. -/
@[expose] def ModelAgree (interp : ExternInterpretation) (P : PEParams) : Prop :=
  P.C.F = sha256CompressFunction interp ∧
  (∀ p k iv : ByteString, k.length = 32 → iv.length = 16 →
    interp aesCbcEncryptSymbol [p, k, iv] =
      some (CryptoGames.LibsignalSession.aesCbcEncrypt P.C.E (CryptoGames.HKDF.bytesToKey32 k)
        (CryptoGames.CBC.bytesToBlock iv) p)) ∧
  (∀ c k iv : ByteString, k.length = 32 → iv.length = 16 →
    interp aesCbcDecryptSymbol [c, k, iv] =
      CryptoGames.LibsignalSession.aesCbcDecrypt P.C.D (CryptoGames.HKDF.bytesToKey32 k)
        (CryptoGames.CBC.bytesToBlock iv) c) ∧
  (∀ a b : List.Vector (BitVec 8) 32,
    interp x25519AgreementSymbol [a.toList, b.toList] = some (P.C.X a b).toList) ∧
  (∀ a : List.Vector (BitVec 8) 32,
    interp x25519PublicKeySymbol [a.toList] = some (P.C.pubKey a).toList) ∧
  (∀ (pk : List.Vector (BitVec 8) 1568) (rand : List.Vector (BitVec 8) 32),
    interp kyberEncapsSymbol [pk.toList, rand.toList] =
      some ((P.Q.encaps pk rand).1.toList ++ (P.Q.encaps pk rand).2.toList)) ∧
  (∀ (sk : List.Vector (BitVec 8) 3168) (ct : List.Vector (BitVec 8) 1568),
    interp kyberDecapsSymbol [sk.toList, ct.toList] = some (P.Q.decaps sk ct).toList)

/-- Equivalence of CLI `Inputs` up to directory-snapshot extensionality under `filesOf`. -/
@[expose] def InputsEquiv (i i' : Inputs) : Prop :=
  i.argv = i'.argv ∧ i.dirs = i'.dirs ∧ i.stdin = i'.stdin ∧
    ∀ p, filesOf i.files p = filesOf i'.files p

/-! ## Extended PQXDH model outcomes -/

open CryptoVerification.E2E (encodeRecordUnderExtras encStateUnderExtras lenField)

/-- Serialized `RecordStructure` produced when promoting a non-matching session `(x, g)` beneath
a newly established session `(x', g')`, clearing `pendingPreKey` on the archived session. -/
@[expose] def noMatchRecordBytes (x : RecordExtras) (g : GhostState HwBytes) (x' : RecordExtras)
    (g' : GhostState HwBytes) : HwBytes :=
  encodeRecordUnderExtras (fun _ => x') g' ++
    lenField 2 (encStateUnderExtras x { g.session with pendingPreKey := false })

/-- Specifies that when `pqRecvPrekeyModel` accepts on a cleared session and produces `(x', g')`,
an exited run writes `noMatchRecordBytes x g x' g'` to the peer session file. -/
@[expose] def NoMatchSessionFile (X : UnreachedPqxdhPrimitives) (P : PEParams) (st : PqParty) (x : RecordExtras)
    (g : GhostState HwBytes) (m : PreKeyMessageFields) (rc : BitVec 256) (o : Outcome) : Prop :=
  ∀ st' out x' g', pqRecvPrekeyModel X P { st with session := none } m rc = some (some (st', out)) →
    st'.session = some (x', g') →
    ∀ code out' fs, o = .exited code out' fs →
      fs (sessionFile (partyAddress st.party.other)) = some (noMatchRecordBytes x g x' g')

open CryptoGames.LibsignalSession (IdentityKey SessionState)
open CryptoVerification.E2E (pqxdhSpqrSession pqxdhSessionParams)

/-- Extracts `PreKeyMessageFields` from a pre-key message body when `parsePreKey` succeeds at
version 4 with a 1568-byte Kyber ciphertext prefixed by `0x08`. -/
@[expose] def preKeyOfBody? (body : HwBytes) : Option PreKeyMessageFields :=
  match parsePreKey body, decodePreKey (body.drop 1) with
  | some q, some raw =>
    if q.version = 4 then
      match q.kyberPreKeyId, q.kyberCiphertext with
      | some kid, some (t :: ct) =>
        if h : t = 0x08#8 ∧ ct.length = 1568 then
          some { regId := raw.registrationId.getD 0, opkId := q.preKeyId, spkId := q.signedPreKeyId,
                 kpkId := kid, kyberCt := ⟨ct, h.2⟩, baseKey := vec32 (q.baseKey.drop 1),
                 idPub := vec32 (q.identityKey.drop 1), inner := q.message }
        else none
      | _, _ => none
    else none
  | _, _ => none

/-- Checks whether an existing session `(x, g)` matches parsed pre-key fields `q` on
`aliceBaseKey` and `sessionVersion`. -/
@[expose] def PqFieldsMatch (x : RecordExtras) (g : GhostState HwBytes) (q : PreKeyFields) : Prop :=
  x.aliceBaseKey = q.baseKey.take 33 ∧ g.session.sessionVersion.toNat = q.version

/-- Model transition for decrypting a parsed pre-key message `q` against a matching existing
session `(x, g)`. -/
@[expose] def pqRecvMatchingFieldsModel (P : PEParams) (st : PqParty) (x : RecordExtras)
    (g : GhostState HwBytes) (q : PreKeyFields) (rc : BitVec 256) :
    Option (Option (PqParty × HwBytes)) :=
  let idA : IdentityKey := ⟨⟨vec32 (q.identityKey.drop 1)⟩⟩
  if !st.trusts idA then some none
  else if g.session.remoteIdentity ≠ some idA then some none
  else
    match SessionState.tryDecryptFromRecord P.C (pqxdhSpqrSession P)
        ((pqxdhSessionParams P).expectedAddrs g.party) q.inner .preKey rc g.session with
    | (.ok pt, s) =>
      some (some ({ st with peerId := some idA, session := some (x, { g with session := s }) }, pt))
    | (.error .panic, _) => none
    | (.error _, _) => some none

open CryptoVerification.SignalSession (pqInputs publicBundleOf bundleDir)

/-- CLI `init` inputs for party `st` over an arbitrary bundle file list `files` and 192-byte
randomness tape `t`. -/
@[expose] def pqInitInputsF (P : PEParams) (st : PqParty) (files : List (String × HwBytes))
    (t : List.Vector (BitVec 8) initiateTapeLen) : Inputs :=
  pqInputs P st (.init (partyAddress st.party.other) bundleDir) files t.toList []

/-- Outcome equivalence up to `scrub` on directory snapshots. -/
@[expose] def ScrubAgree : Outcome → Outcome → Prop
  | .aborted, .aborted => True
  | .exited c out fs, .exited c' out' fs' => c = c' ∧ out = out' ∧ ∀ p, scrub fs p = scrub fs' p
  | _, _ => False

/-- Postcondition on an outcome `o` for CLI input `i` combining `CliSpecPqxdh`,
`CliSpecPqxdhNoMatch`, archived session-file contents, general pre-key `recv` cases, and
flat-bundle `init` cases. -/
structure PqModelPost (_interp : ExternInterpretation) (P : PEParams) (i : Inputs)
    (o : Outcome) : Prop where
  init : ∀ (X : UnreachedPqxdhPrimitives) (st : PqParty) (b : PreKeyBundleFields)
      (t : List.Vector (BitVec 8) initiateTapeLen),
    PqxdhPartyInSpecDomain P st → st.session = none →
    InputsEquiv i (pqInitInputs P st b t) →
    o = pqxdhExpectedOutcome P (pqInitInputs P st b t) (pqInitModel X P st b t)
  send : ∀ (st : PqParty) (m : HwBytes) (coins : List.Vector (BitVec 8) 64),
    PqxdhPartyInSpecDomain P st → m.length < 2 ^ 32 →
    InputsEquiv i (pqSendInputs P st m coins) →
    o = pqxdhExpectedOutcome P (pqSendInputs P st m coins) (pqSendModel P st m coins.toList)
  recvWhisper : ∀ (st : PqParty) (body : HwBytes) (rc : BitVec 256),
    PqxdhPartyInSpecDomain P st → body.length < 2 ^ 32 →
    InputsEquiv i (pqRecvInputs P st (wireWhisper :: body) rc) →
    o = pqxdhExpectedOutcome P (pqRecvInputs P st (wireWhisper :: body) rc) (pqRecvWhisperModel P st body rc)
  recvPrekey : ∀ (X : UnreachedPqxdhPrimitives) (st : PqParty) (m : PreKeyMessageFields) (rc : BitVec 256),
    PqxdhPartyInSpecDomain P st → m.inner.length + 2048 < 2 ^ 32 →
    (∀ x g, st.session = some (x, g) → PqSessionMatches x g m) →
    InputsEquiv i (pqRecvInputs P st (wirePrekey :: m.bytes) rc) →
    o = pqxdhExpectedOutcome P (pqRecvInputs P st (wirePrekey :: m.bytes) rc) (pqRecvPrekeyModel X P st m rc)
  recvPrekeyNoMatch : ∀ (X : UnreachedPqxdhPrimitives) (st : PqParty) (x : RecordExtras)
      (g : GhostState HwBytes) (m : PreKeyMessageFields) (rc : BitVec 256),
    PqxdhPartyInSpecDomain P st → st.session = some (x, g) → m.inner.length + 2048 < 2 ^ 32 →
    ¬ PqSessionMatches x g m →
    InputsEquiv i (pqRecvInputs P st (wirePrekey :: m.bytes) rc) →
    OutcomeMatchesModelExceptPath P (pqRecvInputs P st (wirePrekey :: m.bytes) rc)
      (sessionFile (partyAddress st.party.other))
      (pqRecvPrekeyModel X P { st with session := none } m rc) o
  recvOther : ∀ (st : PqParty) (c : HwBytes) (rc : BitVec 256),
    PqxdhPartyInSpecDomain P st → c.length < 2 ^ 32 →
    c.head? ≠ some wireWhisper → c.head? ≠ some wirePrekey →
    InputsEquiv i (pqRecvInputs P st c rc) →
    o = .exited 1 [] (filesOf (pqRecvInputs P st c rc).files)
  recvPrekeyNoMatchSession : ∀ (X : UnreachedPqxdhPrimitives) (st : PqParty) (x : RecordExtras)
      (g : GhostState HwBytes) (m : PreKeyMessageFields) (rc : BitVec 256),
    PqxdhPartyInSpecDomain P st → st.session = some (x, g) → m.inner.length + 2048 < 2 ^ 32 →
    ¬ PqSessionMatches x g m →
    InputsEquiv i (pqRecvInputs P st (wirePrekey :: m.bytes) rc) →
    NoMatchSessionFile X P st x g m rc o
  recvPrekeyReject : ∀ (st : PqParty) (body : HwBytes) (rc : BitVec 256),
    PqxdhPartyInSpecDomain P st → body.length < 2 ^ 32 → parsePreKey body = none →
    InputsEquiv i (pqRecvInputs P st (wirePrekey :: body) rc) →
    o = .exited 1 [] (filesOf (pqRecvInputs P st (wirePrekey :: body) rc).files)
  recvPrekeyUntyped : ∀ (st : PqParty) (body : HwBytes) (q : PreKeyFields) (rc : BitVec 256),
    PqxdhPartyInSpecDomain P st → body.length < 2 ^ 32 → parsePreKey body = some q → preKeyOfBody? body = none →
    (∀ x g, st.session = some (x, g) → ¬ PqFieldsMatch x g q) →
    InputsEquiv i (pqRecvInputs P st (wirePrekey :: body) rc) →
    o = .exited 1 [] (filesOf (pqRecvInputs P st (wirePrekey :: body) rc).files)
  recvPrekeyMatching : ∀ (st : PqParty) (x : RecordExtras) (g : GhostState HwBytes)
      (body : HwBytes) (q : PreKeyFields) (rc : BitVec 256),
    PqxdhPartyInSpecDomain P st → st.session = some (x, g) → body.length < 2 ^ 32 → parsePreKey body = some q →
    PqFieldsMatch x g q →
    InputsEquiv i (pqRecvInputs P st (wirePrekey :: body) rc) →
    o = pqxdhExpectedOutcome P (pqRecvInputs P st (wirePrekey :: body) rc)
      (pqRecvMatchingFieldsModel P st x g q rc)
  recvPrekeyParsed : ∀ (X : UnreachedPqxdhPrimitives) (st : PqParty) (body : HwBytes) (m : PreKeyMessageFields)
      (rc : BitVec 256),
    PqxdhPartyInSpecDomain P st → body.length < 2 ^ 32 → preKeyOfBody? body = some m →
    m.inner.length + 2048 < 2 ^ 32 →
    (∀ x g, st.session = some (x, g) → PqSessionMatches x g m) →
    InputsEquiv i (pqRecvInputs P st (wirePrekey :: body) rc) →
    o = pqxdhExpectedOutcome P (pqRecvInputs P st (wirePrekey :: body) rc) (pqRecvPrekeyModel X P st m rc)
  recvPrekeyParsedNoMatch : ∀ (X : UnreachedPqxdhPrimitives) (st : PqParty) (x : RecordExtras)
      (g : GhostState HwBytes) (body : HwBytes) (m : PreKeyMessageFields) (rc : BitVec 256),
    PqxdhPartyInSpecDomain P st → st.session = some (x, g) → body.length < 2 ^ 32 →
    preKeyOfBody? body = some m → m.inner.length + 2048 < 2 ^ 32 → ¬ PqSessionMatches x g m →
    InputsEquiv i (pqRecvInputs P st (wirePrekey :: body) rc) →
    OutcomeMatchesModelExceptPath P (pqRecvInputs P st (wirePrekey :: body) rc)
        (sessionFile (partyAddress st.party.other))
        (pqRecvPrekeyModel X P { st with session := none } m rc) o ∧
      NoMatchSessionFile X P st x g m rc o
  initFiles : ∀ (X : UnreachedPqxdhPrimitives) (st : PqParty) (files : List (String × HwBytes)) (b : PreKeyBundleFields)
      (t : List.Vector (BitVec 8) initiateTapeLen),
    PqxdhPartyInSpecDomain P st → st.session = none → BundleFilesFlat files →
    parseBundleFiles (filesOf files) = some (publicBundleOf b) →
    InputsEquiv i (pqInitInputsF P st files t) →
    ScrubAgree o (pqxdhExpectedOutcome P (pqInitInputsF P st files t) (pqInitModel X P st b t))
  initReject : ∀ (st : PqParty) (files : List (String × HwBytes))
      (t : List.Vector (BitVec 8) initiateTapeLen),
    PqxdhPartyInSpecDomain P st → st.session = none → BundleFilesFlat files → parseBundleFiles (filesOf files) = none →
    InputsEquiv i (pqInitInputsF P st files t) →
    o = .exited 1 [] (filesOf (pqInitInputsF P st files t).files)

/-- Run relation satisfied when execution aborts or exits in a state satisfying `PqModelPost`. -/
@[expose] def PqModelRel (interp : ExternInterpretation) (P : PEParams) (i : Inputs)
    (o : Option Outcome) : Prop :=
  o = some .aborted ∨ ∃ out_o, o = some out_o ∧ PqModelPost interp P i out_o

/-- Whole-protocol CLI refinement instantiated with `ModelAgree` and `PqModelRel`. -/
@[expose] def CompRefinesCliModel : Prop :=
  CompRefinesCli ModelAgree PqModelRel

/-! ## Address-Parametric (`ValidAddressPair aA aB`) Generalizations (`OA-3c`) -/

open CryptoVerification.SignalSession (Address)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  OutcomeMatchesModelExceptPathFor PqxdhPartyInSpecDomainFor addrOfParty addrOfParty_partyAddress
  pqInitInputsFor pqInitInputsFor_partyAddress pqInitInputsFRawFor pqInitModelFor pqInitModelFor_eq
  pqInputsFor pqInputsFor_partyAddress pqRecvInputsFor pqRecvInputsFor_partyAddress
  pqRecvPrekeyModelFor pqRecvPrekeyModelFor_partyAddress pqRecvWhisperModelFor
  pqRecvWhisperModelFor_partyAddress pqSendInputsFor pqSendInputsFor_partyAddress pqSendModelFor
  pqSendModelFor_partyAddress pqxdhExpectedOutcomeFor pqxdhExpectedOutcomeFor_partyAddress
  pqxdhPartyInSpecDomainFor_partyAddress_iff pqxdhSessionParamsFor
  outcomeMatchesModelExceptPathFor_partyAddress
)

/-- Address-parametric `NoMatchSessionFile` for arbitrary `(aA, aB)`. -/
@[expose] def NoMatchSessionFileFor (X : UnreachedPqxdhPrimitives) (P : PEParams) (aA aB : Address)
    (st : PqParty) (x : RecordExtras) (g : GhostState HwBytes) (m : PreKeyMessageFields)
    (rc : BitVec 256) (o : Outcome) : Prop :=
  ∀ st' out x' g', pqRecvPrekeyModelFor X P aA aB { st with session := none } m rc = some (some (st', out)) →
    st'.session = some (x', g') →
    ∀ code out' fs, o = .exited code out' fs →
      fs (sessionFile (addrOfParty aA aB st.party.other)) = some (noMatchRecordBytes x g x' g')

theorem noMatchSessionFileFor_partyAddress (X : UnreachedPqxdhPrimitives) (P : PEParams)
    (st : PqParty) (x : RecordExtras) (g : GhostState HwBytes) (m : PreKeyMessageFields)
    (rc : BitVec 256) (o : Outcome) :
    NoMatchSessionFileFor X P (partyAddress .A) (partyAddress .B) st x g m rc o ↔
      NoMatchSessionFile X P st x g m rc o := by
  unfold NoMatchSessionFileFor NoMatchSessionFile
  rw [addrOfParty_partyAddress, pqRecvPrekeyModelFor_partyAddress]

/-- Address-parametric matching-session pre-key `recv` model on parsed `PreKeyFields`. -/
@[expose] def pqRecvMatchingFieldsModelFor (P : PEParams) (aA aB : Address) (st : PqParty)
    (x : RecordExtras) (g : GhostState HwBytes) (q : PreKeyFields) (rc : BitVec 256) :
    Option (Option (PqParty × HwBytes)) :=
  let idA : IdentityKey := ⟨⟨vec32 (q.identityKey.drop 1)⟩⟩
  if !st.trusts idA then some none
  else if g.session.remoteIdentity ≠ some idA then some none
  else
    match SessionState.tryDecryptFromRecord P.C (pqxdhSpqrSession P)
        ((pqxdhSessionParamsFor P aA aB).expectedAddrs g.party) q.inner .preKey rc g.session with
    | (.ok pt, s) =>
      some (some ({ st with peerId := some idA, session := some (x, { g with session := s }) }, pt))
    | (.error .panic, _) => none
    | (.error _, _) => some none

theorem pqRecvMatchingFieldsModelFor_partyAddress (P : PEParams) (st : PqParty) (x : RecordExtras)
    (g : GhostState HwBytes) (q : PreKeyFields) (rc : BitVec 256) :
    pqRecvMatchingFieldsModelFor P (partyAddress .A) (partyAddress .B) st x g q rc =
      pqRecvMatchingFieldsModel P st x g q rc :=
  rfl

/-- Address-parametric CLI `init` inputs over an arbitrary flat bundle file list `files`. -/
@[expose] def pqInitInputsFFor (P : PEParams) (aA aB : Address) (st : PqParty)
    (files : List (String × HwBytes)) (t : List.Vector (BitVec 8) initiateTapeLen) : Inputs :=
  pqInitInputsFRawFor P aA aB st files t

theorem pqInitInputsFFor_partyAddress (P : PEParams) (st : PqParty)
    (files : List (String × HwBytes)) (t : List.Vector (BitVec 8) initiateTapeLen) :
    pqInitInputsFFor P (partyAddress .A) (partyAddress .B) st files t = pqInitInputsF P st files t := by
  unfold pqInitInputsFFor pqInitInputsFRawFor pqInitInputsF
  rw [addrOfParty_partyAddress, pqInputsFor_partyAddress]

/-- Address-parametric `PqModelPost` for arbitrary `(aA, aB)`. -/
structure PqModelPostFor (_interp : ExternInterpretation) (P : PEParams) (aA aB : Address)
    (i : Inputs) (o : Outcome) : Prop where
  init : ∀ (X : UnreachedPqxdhPrimitives) (st : PqParty) (b : PreKeyBundleFields)
      (t : List.Vector (BitVec 8) initiateTapeLen),
    PqxdhPartyInSpecDomainFor P aA aB st → st.session = none →
    InputsEquiv i (pqInitInputsFor P aA aB st b t) →
    o = pqxdhExpectedOutcomeFor P aA aB (pqInitInputsFor P aA aB st b t) (pqInitModelFor X P st b t)
  send : ∀ (st : PqParty) (m : HwBytes) (coins : List.Vector (BitVec 8) 64),
    PqxdhPartyInSpecDomainFor P aA aB st → m.length < 2 ^ 32 →
    InputsEquiv i (pqSendInputsFor P aA aB st m coins) →
    o = pqxdhExpectedOutcomeFor P aA aB (pqSendInputsFor P aA aB st m coins)
      (pqSendModelFor P aA aB st m coins.toList)
  recvWhisper : ∀ (st : PqParty) (body : HwBytes) (rc : BitVec 256),
    PqxdhPartyInSpecDomainFor P aA aB st → body.length < 2 ^ 32 →
    InputsEquiv i (pqRecvInputsFor P aA aB st (wireWhisper :: body) rc) →
    o = pqxdhExpectedOutcomeFor P aA aB (pqRecvInputsFor P aA aB st (wireWhisper :: body) rc)
      (pqRecvWhisperModelFor P aA aB st body rc)
  recvPrekey : ∀ (X : UnreachedPqxdhPrimitives) (st : PqParty) (m : PreKeyMessageFields)
      (rc : BitVec 256),
    PqxdhPartyInSpecDomainFor P aA aB st → m.inner.length + 2048 < 2 ^ 32 →
    (∀ x g, st.session = some (x, g) → PqSessionMatches x g m) →
    InputsEquiv i (pqRecvInputsFor P aA aB st (wirePrekey :: m.bytes) rc) →
    o = pqxdhExpectedOutcomeFor P aA aB (pqRecvInputsFor P aA aB st (wirePrekey :: m.bytes) rc)
      (pqRecvPrekeyModelFor X P aA aB st m rc)
  recvPrekeyNoMatch : ∀ (X : UnreachedPqxdhPrimitives) (st : PqParty) (x : RecordExtras)
      (g : GhostState HwBytes) (m : PreKeyMessageFields) (rc : BitVec 256),
    PqxdhPartyInSpecDomainFor P aA aB st → st.session = some (x, g) → m.inner.length + 2048 < 2 ^ 32 →
    ¬ PqSessionMatches x g m →
    InputsEquiv i (pqRecvInputsFor P aA aB st (wirePrekey :: m.bytes) rc) →
    OutcomeMatchesModelExceptPathFor P aA aB (pqRecvInputsFor P aA aB st (wirePrekey :: m.bytes) rc)
      (sessionFile (addrOfParty aA aB st.party.other))
      (pqRecvPrekeyModelFor X P aA aB { st with session := none } m rc) o
  recvOther : ∀ (st : PqParty) (c : HwBytes) (rc : BitVec 256),
    PqxdhPartyInSpecDomainFor P aA aB st → c.length < 2 ^ 32 →
    c.head? ≠ some wireWhisper → c.head? ≠ some wirePrekey →
    InputsEquiv i (pqRecvInputsFor P aA aB st c rc) →
    o = .exited 1 [] (filesOf (pqRecvInputsFor P aA aB st c rc).files)
  recvPrekeyNoMatchSession : ∀ (X : UnreachedPqxdhPrimitives) (st : PqParty) (x : RecordExtras)
      (g : GhostState HwBytes) (m : PreKeyMessageFields) (rc : BitVec 256),
    PqxdhPartyInSpecDomainFor P aA aB st → st.session = some (x, g) → m.inner.length + 2048 < 2 ^ 32 →
    ¬ PqSessionMatches x g m →
    InputsEquiv i (pqRecvInputsFor P aA aB st (wirePrekey :: m.bytes) rc) →
    NoMatchSessionFileFor X P aA aB st x g m rc o
  recvPrekeyReject : ∀ (st : PqParty) (body : HwBytes) (rc : BitVec 256),
    PqxdhPartyInSpecDomainFor P aA aB st → body.length < 2 ^ 32 → parsePreKey body = none →
    InputsEquiv i (pqRecvInputsFor P aA aB st (wirePrekey :: body) rc) →
    o = .exited 1 [] (filesOf (pqRecvInputsFor P aA aB st (wirePrekey :: body) rc).files)
  recvPrekeyUntyped : ∀ (st : PqParty) (body : HwBytes) (q : PreKeyFields) (rc : BitVec 256),
    PqxdhPartyInSpecDomainFor P aA aB st → body.length < 2 ^ 32 → parsePreKey body = some q →
    preKeyOfBody? body = none →
    (∀ x g, st.session = some (x, g) → ¬ PqFieldsMatch x g q) →
    InputsEquiv i (pqRecvInputsFor P aA aB st (wirePrekey :: body) rc) →
    o = .exited 1 [] (filesOf (pqRecvInputsFor P aA aB st (wirePrekey :: body) rc).files)
  recvPrekeyMatching : ∀ (st : PqParty) (x : RecordExtras) (g : GhostState HwBytes)
      (body : HwBytes) (q : PreKeyFields) (rc : BitVec 256),
    PqxdhPartyInSpecDomainFor P aA aB st → st.session = some (x, g) → body.length < 2 ^ 32 →
    parsePreKey body = some q → PqFieldsMatch x g q →
    InputsEquiv i (pqRecvInputsFor P aA aB st (wirePrekey :: body) rc) →
    o = pqxdhExpectedOutcomeFor P aA aB (pqRecvInputsFor P aA aB st (wirePrekey :: body) rc)
      (pqRecvMatchingFieldsModelFor P aA aB st x g q rc)
  recvPrekeyParsed : ∀ (X : UnreachedPqxdhPrimitives) (st : PqParty) (body : HwBytes)
      (m : PreKeyMessageFields) (rc : BitVec 256),
    PqxdhPartyInSpecDomainFor P aA aB st → body.length < 2 ^ 32 → preKeyOfBody? body = some m →
    m.inner.length + 2048 < 2 ^ 32 →
    (∀ x g, st.session = some (x, g) → PqSessionMatches x g m) →
    InputsEquiv i (pqRecvInputsFor P aA aB st (wirePrekey :: body) rc) →
    o = pqxdhExpectedOutcomeFor P aA aB (pqRecvInputsFor P aA aB st (wirePrekey :: body) rc)
      (pqRecvPrekeyModelFor X P aA aB st m rc)
  recvPrekeyParsedNoMatch : ∀ (X : UnreachedPqxdhPrimitives) (st : PqParty) (x : RecordExtras)
      (g : GhostState HwBytes) (body : HwBytes) (m : PreKeyMessageFields) (rc : BitVec 256),
    PqxdhPartyInSpecDomainFor P aA aB st → st.session = some (x, g) → body.length < 2 ^ 32 →
    preKeyOfBody? body = some m → m.inner.length + 2048 < 2 ^ 32 → ¬ PqSessionMatches x g m →
    InputsEquiv i (pqRecvInputsFor P aA aB st (wirePrekey :: body) rc) →
    OutcomeMatchesModelExceptPathFor P aA aB (pqRecvInputsFor P aA aB st (wirePrekey :: body) rc)
        (sessionFile (addrOfParty aA aB st.party.other))
        (pqRecvPrekeyModelFor X P aA aB { st with session := none } m rc) o ∧
      NoMatchSessionFileFor X P aA aB st x g m rc o
  initFiles : ∀ (X : UnreachedPqxdhPrimitives) (st : PqParty) (files : List (String × HwBytes))
      (b : PreKeyBundleFields) (t : List.Vector (BitVec 8) initiateTapeLen),
    PqxdhPartyInSpecDomainFor P aA aB st → st.session = none → BundleFilesFlat files →
    parseBundleFiles (filesOf files) = some (publicBundleOf b) →
    InputsEquiv i (pqInitInputsFFor P aA aB st files t) →
    ScrubAgree o (pqxdhExpectedOutcomeFor P aA aB (pqInitInputsFFor P aA aB st files t)
      (pqInitModelFor X P st b t))
  initReject : ∀ (st : PqParty) (files : List (String × HwBytes))
      (t : List.Vector (BitVec 8) initiateTapeLen),
    PqxdhPartyInSpecDomainFor P aA aB st → st.session = none → BundleFilesFlat files →
    parseBundleFiles (filesOf files) = none →
    InputsEquiv i (pqInitInputsFFor P aA aB st files t) →
    o = .exited 1 [] (filesOf (pqInitInputsFFor P aA aB st files t).files)

/-- Address-parametric `PqModelRel` for arbitrary `(aA, aB)`. -/
@[expose] def PqModelRelFor (interp : ExternInterpretation) (P : PEParams) (aA aB : Address)
    (i : Inputs) (o : Option Outcome) : Prop :=
  o = some .aborted ∨ ∃ out_o, o = some out_o ∧ PqModelPostFor interp P aA aB i out_o

theorem pqModelPostFor_partyAddress_iff {interp : ExternInterpretation} {P : PEParams}
    {i : Inputs} {o : Outcome} :
    PqModelPostFor interp P (partyAddress .A) (partyAddress .B) i o ↔
      PqModelPost interp P i o := by
  constructor
  · intro h
    refine
      { init := fun X st b t hdom hs heq => by
          simpa [pqInitInputsFor_partyAddress, pqxdhExpectedOutcomeFor_partyAddress,
            pqInitModelFor_eq] using
            h.init X st b t (pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr hdom) hs
              (by simpa [pqInitInputsFor_partyAddress] using heq)
        send := fun st m c hdom hlt heq => by
          simpa [pqSendInputsFor_partyAddress, pqxdhExpectedOutcomeFor_partyAddress,
            pqSendModelFor_partyAddress] using
            h.send st m c (pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr hdom) hlt
              (by simpa [pqSendInputsFor_partyAddress] using heq)
        recvWhisper := fun st body rc hdom hlt heq => by
          simpa [pqRecvInputsFor_partyAddress, pqxdhExpectedOutcomeFor_partyAddress,
            pqRecvWhisperModelFor_partyAddress] using
            h.recvWhisper st body rc (pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr hdom) hlt
              (by simpa [pqRecvInputsFor_partyAddress] using heq)
        recvPrekey := fun X st m rc hdom hlt hm heq => by
          simpa [pqRecvInputsFor_partyAddress, pqxdhExpectedOutcomeFor_partyAddress,
            pqRecvPrekeyModelFor_partyAddress] using
            h.recvPrekey X st m rc (pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr hdom) hlt hm
              (by simpa [pqRecvInputsFor_partyAddress] using heq)
        recvPrekeyNoMatch := fun X st x g m rc hdom hs hlt hnm heq => by
          simpa [pqRecvInputsFor_partyAddress, addrOfParty_partyAddress,
            outcomeMatchesModelExceptPathFor_partyAddress, pqRecvPrekeyModelFor_partyAddress] using
            h.recvPrekeyNoMatch X st x g m rc (pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr hdom)
              hs hlt hnm (by simpa [pqRecvInputsFor_partyAddress] using heq)
        recvOther := fun st c rc hdom hlt hw hp heq => by
          simpa [pqRecvInputsFor_partyAddress] using
            h.recvOther st c rc (pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr hdom) hlt hw hp
              (by simpa [pqRecvInputsFor_partyAddress] using heq)
        recvPrekeyNoMatchSession := fun X st x g m rc hdom hs hlt hnm heq =>
          (noMatchSessionFileFor_partyAddress X P st x g m rc o).mp
            (h.recvPrekeyNoMatchSession X st x g m rc
              (pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr hdom) hs hlt hnm
              (by simpa [pqRecvInputsFor_partyAddress] using heq))
        recvPrekeyReject := fun st body rc hdom hlt hp heq => by
          simpa [pqRecvInputsFor_partyAddress] using
            h.recvPrekeyReject st body rc (pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr hdom)
              hlt hp (by simpa [pqRecvInputsFor_partyAddress] using heq)
        recvPrekeyUntyped := fun st body q rc hdom hlt hp hu hnm heq => by
          simpa [pqRecvInputsFor_partyAddress] using
            h.recvPrekeyUntyped st body q rc (pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr hdom)
              hlt hp hu hnm (by simpa [pqRecvInputsFor_partyAddress] using heq)
        recvPrekeyMatching := fun st x g body q rc hdom hs hlt hp hm heq => by
          simpa [pqRecvInputsFor_partyAddress, pqxdhExpectedOutcomeFor_partyAddress,
            pqRecvMatchingFieldsModelFor_partyAddress] using
            h.recvPrekeyMatching st x g body q rc
              (pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr hdom) hs hlt hp hm
              (by simpa [pqRecvInputsFor_partyAddress] using heq)
        recvPrekeyParsed := fun X st body m rc hdom hlt hm hlt' hsm heq => by
          simpa [pqRecvInputsFor_partyAddress, pqxdhExpectedOutcomeFor_partyAddress,
            pqRecvPrekeyModelFor_partyAddress] using
            h.recvPrekeyParsed X st body m rc
              (pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr hdom) hlt hm hlt' hsm
              (by simpa [pqRecvInputsFor_partyAddress] using heq)
        recvPrekeyParsedNoMatch := fun X st x g body m rc hdom hs hlt hm hlt' hnm heq => by
          have ⟨h1, h2⟩ := h.recvPrekeyParsedNoMatch X st x g body m rc
            (pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr hdom) hs hlt hm hlt' hnm
            (by simpa [pqRecvInputsFor_partyAddress] using heq)
          exact ⟨by simpa [pqRecvInputsFor_partyAddress, addrOfParty_partyAddress,
            outcomeMatchesModelExceptPathFor_partyAddress, pqRecvPrekeyModelFor_partyAddress] using h1,
            (noMatchSessionFileFor_partyAddress X P st x g m rc o).mp h2⟩
        initFiles := fun X st files b t hdom hs hf hp heq => by
          simpa [pqInitInputsFFor_partyAddress, pqxdhExpectedOutcomeFor_partyAddress,
            pqInitModelFor_eq] using
            h.initFiles X st files b t (pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr hdom) hs hf hp
              (by simpa [pqInitInputsFFor_partyAddress] using heq)
        initReject := fun st files t hdom hs hf hp heq => by
          simpa [pqInitInputsFFor_partyAddress] using
            h.initReject st files t (pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr hdom) hs hf hp
              (by simpa [pqInitInputsFFor_partyAddress] using heq) }
  · intro h
    refine
      { init := fun X st b t hdom hs heq => by
          simpa [pqInitInputsFor_partyAddress, pqxdhExpectedOutcomeFor_partyAddress,
            pqInitModelFor_eq] using
            h.init X st b t (pqxdhPartyInSpecDomainFor_partyAddress_iff.mp hdom) hs
              (by simpa [pqInitInputsFor_partyAddress] using heq)
        send := fun st m c hdom hlt heq => by
          simpa [pqSendInputsFor_partyAddress, pqxdhExpectedOutcomeFor_partyAddress,
            pqSendModelFor_partyAddress] using
            h.send st m c (pqxdhPartyInSpecDomainFor_partyAddress_iff.mp hdom) hlt
              (by simpa [pqSendInputsFor_partyAddress] using heq)
        recvWhisper := fun st body rc hdom hlt heq => by
          simpa [pqRecvInputsFor_partyAddress, pqxdhExpectedOutcomeFor_partyAddress,
            pqRecvWhisperModelFor_partyAddress] using
            h.recvWhisper st body rc (pqxdhPartyInSpecDomainFor_partyAddress_iff.mp hdom) hlt
              (by simpa [pqRecvInputsFor_partyAddress] using heq)
        recvPrekey := fun X st m rc hdom hlt hm heq => by
          simpa [pqRecvInputsFor_partyAddress, pqxdhExpectedOutcomeFor_partyAddress,
            pqRecvPrekeyModelFor_partyAddress] using
            h.recvPrekey X st m rc (pqxdhPartyInSpecDomainFor_partyAddress_iff.mp hdom) hlt hm
              (by simpa [pqRecvInputsFor_partyAddress] using heq)
        recvPrekeyNoMatch := fun X st x g m rc hdom hs hlt hnm heq => by
          simpa [pqRecvInputsFor_partyAddress, addrOfParty_partyAddress,
            outcomeMatchesModelExceptPathFor_partyAddress, pqRecvPrekeyModelFor_partyAddress] using
            h.recvPrekeyNoMatch X st x g m rc (pqxdhPartyInSpecDomainFor_partyAddress_iff.mp hdom)
              hs hlt hnm (by simpa [pqRecvInputsFor_partyAddress] using heq)
        recvOther := fun st c rc hdom hlt hw hp heq => by
          simpa [pqRecvInputsFor_partyAddress] using
            h.recvOther st c rc (pqxdhPartyInSpecDomainFor_partyAddress_iff.mp hdom) hlt hw hp
              (by simpa [pqRecvInputsFor_partyAddress] using heq)
        recvPrekeyNoMatchSession := fun X st x g m rc hdom hs hlt hnm heq =>
          (noMatchSessionFileFor_partyAddress X P st x g m rc o).mpr
            (h.recvPrekeyNoMatchSession X st x g m rc
              (pqxdhPartyInSpecDomainFor_partyAddress_iff.mp hdom) hs hlt hnm
              (by simpa [pqRecvInputsFor_partyAddress] using heq))
        recvPrekeyReject := fun st body rc hdom hlt hp heq => by
          simpa [pqRecvInputsFor_partyAddress] using
            h.recvPrekeyReject st body rc (pqxdhPartyInSpecDomainFor_partyAddress_iff.mp hdom)
              hlt hp (by simpa [pqRecvInputsFor_partyAddress] using heq)
        recvPrekeyUntyped := fun st body q rc hdom hlt hp hu hnm heq => by
          simpa [pqRecvInputsFor_partyAddress] using
            h.recvPrekeyUntyped st body q rc (pqxdhPartyInSpecDomainFor_partyAddress_iff.mp hdom)
              hlt hp hu hnm (by simpa [pqRecvInputsFor_partyAddress] using heq)
        recvPrekeyMatching := fun st x g body q rc hdom hs hlt hp hm heq => by
          simpa [pqRecvInputsFor_partyAddress, pqxdhExpectedOutcomeFor_partyAddress,
            pqRecvMatchingFieldsModelFor_partyAddress] using
            h.recvPrekeyMatching st x g body q rc
              (pqxdhPartyInSpecDomainFor_partyAddress_iff.mp hdom) hs hlt hp hm
              (by simpa [pqRecvInputsFor_partyAddress] using heq)
        recvPrekeyParsed := fun X st body m rc hdom hlt hm hlt' hsm heq => by
          simpa [pqRecvInputsFor_partyAddress, pqxdhExpectedOutcomeFor_partyAddress,
            pqRecvPrekeyModelFor_partyAddress] using
            h.recvPrekeyParsed X st body m rc
              (pqxdhPartyInSpecDomainFor_partyAddress_iff.mp hdom) hlt hm hlt' hsm
              (by simpa [pqRecvInputsFor_partyAddress] using heq)
        recvPrekeyParsedNoMatch := fun X st x g body m rc hdom hs hlt hm hlt' hnm heq => by
          have ⟨h1, h2⟩ := h.recvPrekeyParsedNoMatch X st x g body m rc
            (pqxdhPartyInSpecDomainFor_partyAddress_iff.mp hdom) hs hlt hm hlt' hnm
            (by simpa [pqRecvInputsFor_partyAddress] using heq)
          exact ⟨by simpa [pqRecvInputsFor_partyAddress, addrOfParty_partyAddress,
            outcomeMatchesModelExceptPathFor_partyAddress, pqRecvPrekeyModelFor_partyAddress] using h1,
            (noMatchSessionFileFor_partyAddress X P st x g m rc o).mpr h2⟩
        initFiles := fun X st files b t hdom hs hf hp heq => by
          simpa [pqInitInputsFFor_partyAddress, pqxdhExpectedOutcomeFor_partyAddress,
            pqInitModelFor_eq] using
            h.initFiles X st files b t (pqxdhPartyInSpecDomainFor_partyAddress_iff.mp hdom) hs hf hp
              (by simpa [pqInitInputsFFor_partyAddress] using heq)
        initReject := fun st files t hdom hs hf hp heq => by
          simpa [pqInitInputsFFor_partyAddress] using
            h.initReject st files t (pqxdhPartyInSpecDomainFor_partyAddress_iff.mp hdom) hs hf hp
              (by simpa [pqInitInputsFFor_partyAddress] using heq) }

theorem pqModelRelFor_partyAddress_iff {interp : ExternInterpretation} {P : PEParams}
    {i : Inputs} {o : Option Outcome} :
    PqModelRelFor interp P (partyAddress .A) (partyAddress .B) i o ↔
      PqModelRel interp P i o := by
  unfold PqModelRelFor PqModelRel
  simp only [pqModelPostFor_partyAddress_iff]

end DY.Libsignal.Composed.Refinement.Cli
