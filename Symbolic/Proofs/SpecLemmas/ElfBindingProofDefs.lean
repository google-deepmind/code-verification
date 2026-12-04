/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.LegacyFromInit.ElfBinding
public import Symbolic.Proofs.SpecLemmas.ExternInterpretationProofDefs

/-!
# CLI extern-contract satisfiability predicates and ELF guard helpers

Defines `CompExternsSatisfiableCli`, `RealAes256ContractsSatisfiable`, `RealSpqrMatch`,
`CompRefinesCliForAt`, `HooksMatchPlaced`, the per-call primitive-agreement guard (`ElfGuard.*`,
`RealHooksAgreeOnInput`), the guarded ELF run relation (`elfRelGuarded`), and the guarded progress
predicate (`CliElfProgressGuarded`).
-/

public section

set_option autoImplicit false

namespace DY.Libsignal.Composed.Refinement.Cli

open Arm64 Arm64.Process
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement
open CryptoGames.LibsignalSession (GhostState IdentityKey SessionState)
open CryptoVerification.E2E (PEParams PreKeyBundleFields PreKeyMessageFields RecordExtras
  UnreachedPqxdhPrimitives initiateTapeLen pqxdhSessionParams pqxdhSpqrSession wirePrekey
  wireWhisper)
open CryptoVerification.SignalSession (CliHooks CliReachesSampleNttStuck Inputs Outcome
  PqParty PqSessionMatches PqxdhPartyInSpecDomain bundleDir cliRun encodeDir filesOf
  partyAddress pqInitModel pqInputs pqRecvInputs pqRecvPrekeyModel pqRecvWhisperModel
  pqSendInputs pqSendModel publicBundleOf)

/-- Agreement of `S : OpaqueSymbolSemantics` on the seven SPQR operations (`init`, `chainKey`,
`sendState`, `sendKey`, `sendMsg`, `recvState`, `recvKey`) with the SPQR V1 byte model
(`realSpqr*`). -/
@[expose] def RealSpqrMatch (S : OpaqueSymbolSemantics) : Prop :=
  S.init = realSpqrInit ∧
  S.chainKey = realSpqrChainKey ∧
  S.sendState = realSpqrSendState ∧
  S.sendKey = realSpqrSendKey ∧
  S.sendMsg = realSpqrSendMsg ∧
  S.recvState = realSpqrRecvState ∧
  S.recvKey = realSpqrRecvKey

theorem realSpqrMatch_withRealSpqr (interp : ExternInterpretation) (T : SetupSymbolSemantics) :
    RealSpqrMatch (withRealSpqr interp T) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem exists_withRealSpqr_iff (interp : ExternInterpretation)
    (P : OpaqueSymbolSemantics → Prop) :
    (∃ T : SetupSymbolSemantics, P (withRealSpqr interp T)) ↔
      (∃ S : OpaqueSymbolSemantics, RealSpqrMatch S ∧ S.vk = pubBytes interp ∧ P S) := by
  constructor
  · rintro ⟨T, hP⟩
    exact ⟨withRealSpqr interp T, realSpqrMatch_withRealSpqr interp T, rfl, hP⟩
  · rintro ⟨⟨_, _, _, _, _, _, _, kemPk, kemDecap, _, sign⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, hP⟩
    exact ⟨⟨kemPk, kemDecap, sign⟩, hP⟩

/-- `ExternInterpretation`-indexed variant of `CompRefinesCliForLegacy` for model and guarded-ELF
relations that depend on `interp` (`PqModelRel`, `PqModelRelB2`, `elfRelPlainPanPlaced`,
`elfRelGuarded`). -/
@[expose] def CompRefinesCliForAt
    (R : ExternInterpretation → Inputs → Option Outcome → Prop) : Prop :=
  ∀ interp : ExternInterpretation, ExternContractsHoldCli interp → RealPrimsMatch interp →
  ∀ r : ProtocolSetup, ProtocolSetupWF r →
  ∃ T : SetupSymbolSemantics,
    let S := withRealSpqr interp T
    ∀ evs : List DY.Libsignal.HwEvents.CliEvent,
      CliTraces (R interp) interp r (CliTurn.init (initDirs interp r)) evs →
      InvertsGuarded interp r evs →
        (∃ g ss vis, Explains interp r S g ss vis evs) ∨
          CollisionAfterExplainedPrefix interp r S evs

abbrev CompRefinesCliRealAt := @CompRefinesCliForAt

/-- Binary primitive agreement: `HooksMatchInterpretation interp W` with `W.C.E` and `W.C.D`
fixed to the closed FIPS 197 AES-256 block cipher (`CryptoGames.AES256.aes256Enc`,
`CryptoGames.AES256.aes256Dec`) executed by the linked ELF code. -/
@[expose] def HooksMatchPlaced (interp : ExternInterpretation) (W : CliHooks) : Prop :=
  HooksMatchInterpretation interp W ∧
  W.C.E = CryptoGames.AES256.aes256Enc ∧ W.C.D = CryptoGames.AES256.aes256Dec

/-- Joint satisfiability of extern totality, CLI extern contracts, and hook agreement. -/
@[expose] def CompExternsSatisfiableCli : Prop :=
  ∃ (interp : ExternInterpretation) (W : CliHooks),
    ExternInterpretationTotalOnUsedSymbols interp ∧ ExternContractsHoldCli interp ∧ HooksMatchInterpretation interp W

/-- Joint satisfiability of extern totality, CLI extern contracts, and placed hook agreement
(`HooksMatchPlaced`, pinning `W.C.E = CryptoGames.AES256.aes256Enc` and
`W.C.D = CryptoGames.AES256.aes256Dec`). -/
@[expose] def RealAes256ContractsSatisfiable : Prop :=
  ∃ (interp : ExternInterpretation) (W : CliHooks),
    ExternInterpretationTotalOnUsedSymbols interp ∧ ExternContractsHoldCli interp ∧ HooksMatchPlaced interp W

namespace ElfGuard

/-- Zero-pads or truncates `b` to 32 bytes. -/
@[expose] def vec32 (b : HwBytes) : List.Vector (BitVec 8) 32 :=
  ⟨(b ++ List.replicate 32 0).take 32, by simp⟩

/-- Equivalence of CLI `Inputs` up to directory-snapshot extensionality under `filesOf`. -/
@[expose] def InputsEquiv (i i' : Inputs) : Prop :=
  i.argv = i'.argv ∧ i.dirs = i'.dirs ∧ i.stdin = i'.stdin ∧
    ∀ p, filesOf i.files p = filesOf i'.files p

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

/-- Agreement between an existing session `(x, g)` and parsed pre-key fields `q` on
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

/-- CLI `init` inputs for party `st` over an arbitrary bundle file list `files` and 192-byte
randomness tape `t`. -/
@[expose] def pqInitInputsF (P : PEParams) (st : PqParty) (files : List (String × HwBytes))
    (t : List.Vector (BitVec 8) initiateTapeLen) : Inputs :=
  pqInputs P st (.init (partyAddress st.party.other) bundleDir) files t.toList []

/-- Per-call party-directory and spec-domain agreement guard between primitive parameters `P`
and `P₀` on input `i`. -/
abbrev DirsAgreeOnInput (P P₀ : PEParams) (i : Inputs) : Prop :=
  ∀ st cmd extra coins stdin, PqxdhPartyInSpecDomain P st →
    (match cmd with | .init _ d => d = bundleDir ∧ BundleFilesFlat extra | _ => extra = []) →
    InputsEquiv i (pqInputs P st cmd extra coins stdin) →
    encodeDir P st = encodeDir P₀ st ∧ PqxdhPartyInSpecDomain P₀ st

/-- Per-call model-agreement guard between primitive parameters `P` and `P₀` on input `i`. -/
abbrev ModelAgreesOnInput (P P₀ : PEParams) (i : Inputs) : Prop :=
  (∀ (X : UnreachedPqxdhPrimitives) (st : PqParty) (files : List (String × HwBytes))
      (b : PreKeyBundleFields) (t : List.Vector (BitVec 8) initiateTapeLen),
    PqxdhPartyInSpecDomain P st → st.session = none →
    (files = (publicBundleOf b).files bundleDir ∨
      (BundleFilesFlat files ∧ parseBundleFiles (filesOf files) = some (publicBundleOf b))) →
    InputsEquiv i (pqInitInputsF P st files t) →
    pqInitModel X P st b t = pqInitModel X P₀ st b t) ∧
  (∀ (st : PqParty) (m : HwBytes) (coins : List.Vector (BitVec 8) 64),
    PqxdhPartyInSpecDomain P st → m.length < 2 ^ 32 →
    InputsEquiv i (pqSendInputs P st m coins) →
    pqSendModel P st m coins.toList = pqSendModel P₀ st m coins.toList) ∧
  (∀ (st : PqParty) (body : HwBytes) (rc : BitVec 256),
    PqxdhPartyInSpecDomain P st → body.length < 2 ^ 32 →
    InputsEquiv i (pqRecvInputs P st (wireWhisper :: body) rc) →
    pqRecvWhisperModel P st body rc = pqRecvWhisperModel P₀ st body rc) ∧
  (∀ (X : UnreachedPqxdhPrimitives) (st : PqParty) (body : HwBytes) (m : PreKeyMessageFields)
      (rc : BitVec 256),
    PqxdhPartyInSpecDomain P st → m.inner.length + 2048 < 2 ^ 32 →
    (body = m.bytes ∨ (body.length < 2 ^ 32 ∧ preKeyOfBody? body = some m)) →
    InputsEquiv i (pqRecvInputs P st (wirePrekey :: body) rc) →
    ((∀ x g, st.session = some (x, g) → PqSessionMatches x g m) →
      pqRecvPrekeyModel X P st m rc = pqRecvPrekeyModel X P₀ st m rc) ∧
    (∀ x g, st.session = some (x, g) → ¬ PqSessionMatches x g m →
      pqRecvPrekeyModel X P { st with session := none } m rc =
        pqRecvPrekeyModel X P₀ { st with session := none } m rc)) ∧
  (∀ (st : PqParty) (x : RecordExtras) (g : GhostState HwBytes) (body : HwBytes)
      (q : PreKeyFields) (rc : BitVec 256),
    PqxdhPartyInSpecDomain P st → st.session = some (x, g) → body.length < 2 ^ 32 →
    parsePreKey body = some q → PqFieldsMatch x g q →
    InputsEquiv i (pqRecvInputs P st (wirePrekey :: body) rc) →
    pqRecvMatchingFieldsModel P st x g q rc =
      pqRecvMatchingFieldsModel P₀ st x g q rc)

end ElfGuard

/-- Per-call domain guard: on every spec-domain transition matching `i`, the calling party's
encoded key files, spec-domain membership, and protocol model transition at `W` agree with
`realCliHooks`. -/
abbrev RealHooksAgreeOnInput (W : CliHooks) (i : Inputs) : Prop :=
  ElfGuard.DirsAgreeOnInput ⟨W.C, W.Q⟩ ⟨realCliHooks.C, realCliHooks.Q⟩ i ∧
    ElfGuard.ModelAgreesOnInput ⟨W.C, W.Q⟩ ⟨realCliHooks.C, realCliHooks.Q⟩ i

/-- Whole-process ARM64 ELF run relation of `elf` under `Program.pureMem` and hooks `W`, guarded by
per-call agreement with the executed primitives (`RealHooksAgreeOnInput W i`). -/
@[expose] def elfRelGuarded (elf : ElfImage) (_interp : ExternInterpretation) (W : CliHooks) :
    Inputs → Option Outcome → Prop :=
  fun i o => runFnToRelation (cliRun elf) i o ∧ RealHooksAgreeOnInput W i

/-- Progress on every `CliCall` satisfying `RealHooksAgreeOnInput W i` at any turn reachable from
`initDirs` under `elfRelGuarded elf`. -/
@[expose] def CliElfProgressGuarded (elf : ElfImage) : Prop :=
  ∀ interp : ExternInterpretation, ExternContractsHoldCli interp →
  ∀ W : CliHooks, HooksMatchPlaced interp W →
  ∀ r : ProtocolSetup, ProtocolSetupWF r →
  ∀ t : CliTurn,
    CliReachable (elfRelGuarded elf interp W) interp r
      (CliTurn.init (initDirs interp r)) t →
  ∀ (c : CliCall) (i : CryptoVerification.SignalSession.Inputs),
    ValidCall interp r t c → InputsFor c (t.dirs c.party) i →
    RealHooksAgreeOnInput W i →
    cliRun elf i ≠ none ∨ CliReachesSampleNttStuck elf i

end DY.Libsignal.Composed.Refinement.Cli
