/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.MainBridge7 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainBridge8 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.SpecLemmas.SignalSession.Run

/-!
# CLI Top-Level Pure Model ↔ `cliRunEval` / `cliExecEval` Bridge (`Cli.MainBridge`)

Completes the pre-key `recv` `cliExecEval` bridges (`untypedReject`, `matchingPathB`, `validMatch`,
`validOver`, and their address-parametric `*_for` generalizations), assembles the Plan-3
`FsReadEquiv`-lifted `CliExtendedForTwins` bridge (`cliExtendedForTwins_of_exec_adequacy`), and
assembles `cliExtendedElfCorrect_of_exec_adequacy` covering every clause of
`CliExtendedElfCorrect` in `LibsignalBinary/Proofs/Cli/Spec.lean` for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainBridge

open Arm64
open Arm64.Process (ElfImage bytesOfString initFsState)
open Carbon (cStringOfBytes)
open CryptoGames (Party)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (GhostState SignalMessage)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.E2E (
  PreKeyMessageFields RecordExtras UnreachedPqxdhPrimitives initiateTapeLen wirePrekey wireWhisper
)
open CryptoVerification.SignalSession (
  Address ArgvFitsInitialStack CliReachesSampleNttStuck CliReachesSampleNttStuckKeygen
  CliRejectsMalformedCommandLine CliSpecDirReadEquiv Cmd Inputs LoadablePath Outcome
  OutcomeDirReadEquiv OutcomeMatchesModelExceptPath OutcomeOrExcusedAbort PqParty PqSessionMatches
  PqxdhPartyInSpecDomain PrintableAsciiArg bundleDir cliProcessInputs cliRun filesOf fsView
  fsView_initFsState observe partyAddress pqInputs pqRecvInputs pqRecvPrekeyModel
  pqxdhExpectedOutcome publicBundleOf realPEParams sessionFile stdinCapBytes
)
open CryptoVerification.SignalSession.Cli.RunProofs.Pksm (pksmParse)
open LibsignalBinary.Proofs.SignalSession.Cli.Parity (
  FilesVisibleRaw InputsEquivRaw LoadableFile initFsState_eq_of_inputsEquiv_of_visible
)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  CliSpecPqxdhKeygenForOrExcusedAbort NoMatchSessionFilePureFor OutcomeMatchesModelExceptPathFor
  PqxdhPartyInSpecDomainFor ValidAddressPair ValidCliAddress addrOfParty cliSpecPqxdhKeygen_of_for
  pqInputsFor pqRecvInputsFor pqRecvMatchingPmModelFor pqRecvPrekeyModelFor pqxdhExpectedOutcomeFor
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.MainExecDefs (coinsPathBytes commitStoresEntries)
open LibsignalBinary.Proofs.Cli.MainRunDefs (cliRunDom cliRunEval)
open LibsignalBinary.Proofs.Cli.Spec (
  BundleFilesFlatRaw CliExtendedElfCorrect CliExtendedForTwins IsFsTwin NoMatchSessionFilePure
  SessMatchesPm pkToE? pqInitInputsFRaw pqRecvMatchingPmModel pqSessionOf
)
open LibsignalBinary.Proofs.Cli.MainBridge2 (
  bundleFilesFlat_publicBundle filesVisibleRaw_of_flat flatTwoTierFiles_pqInputs
)
open LibsignalBinary.Proofs.Cli.MainBridge3 (
  publicBundleOf_withinCap_and_parse readBundleData?_eq_none_of_not_withinCap
  readBundleData?_eq_none_of_not_withinCapFor readBundleData?_eq_none_of_parse_none
  readBundleData?_eq_none_of_parse_noneFor
)
open LibsignalBinary.Proofs.Cli.MainBridge5 (
  CliProtocolFullLaws CliProtocolFullLawsFor canonical_bytes_length_le pksmParse_canonical_bytes
)
open LibsignalBinary.Proofs.Cli.MainBridge6 (bundleFlat_nil eq_self_ex)
open LibsignalBinary.Proofs.Cli.MainBridge7 (
  handshakeDecPrekey_matchingPathB handshakeDecPrekey_matchingPathB_for
  handshakeDecPrekey_nonMatching_typed handshakeDecPrekey_nonMatching_typed_for
  handshakeDecPrekey_untypedReject handshakeDecPrekey_untypedReject_for
  handshakeDecPrekey_validMatch handshakeDecPrekey_validMatch_for
)
open LibsignalBinary.Proofs.Cli.MainBridge8 (
  cliExecEval cliExecPre cliExec_fsReadEquiv_transfer cliExec_initFiles cliExec_initFiles_for
  cliExec_initNone cliExec_initNone_for cliExec_pksmParseNone cliExec_pksmParseNone_for
  cliExec_pqRecvOther cliExec_pqRecvOther_for cliExec_pqRecvWhisper cliExec_pqRecvWhisper_for
  cliExec_pqSend cliExec_pqSend_for cliExec_prekey_of_hrm cliExec_prekey_of_hrm_for
  cliExec_recvOverStdinCap cliExec_recvOverStdinCap_for concreteHrmModelOps
  fsReadEquiv_coins_entry inputsFsValid_iff_loadable pqCmd_argv_valid pqCmd_argv_valid_for
  pqInputsFor_coins_entry pqInputs_coins_entry pqInputs_dirs_loadable pqInputs_files_loadable
  publicBundle_files_loadable stores_rebuild_eq
)

/-! ## 1. Pre-Key `recv` `cliExecPre` & `cliExecEval` Bridges -/

theorem cliExec_untypedReject {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLaws pops sops) (initPhys initSlots : Nat)
    (hrmPhys hrmSlots : Nat → Nat) (hrmStack : Nat)
    {st : PqParty} (hdom : PqxdhPartyInSpecDomain realPEParams st)
    {body : List (BitVec 8)} {pm : PreKeySignalMessage} (rc : BitVec 256)
    (hcap : (wirePrekey :: body).length ≤ stdinCapBytes) (hparse : pksmParse body = some pm)
    (huntyped : pkToE? pm = none)
    (hno_match : ∀ x g, st.session = some (x, g) → ¬ SessMatchesPm (pqSessionOf x g) pm) :
    let hops := concreteHrmModelOps pops sops initPhys initSlots hrmPhys hrmSlots hrmStack
    let inp := pqRecvInputs realPEParams st (wirePrekey :: body) rc
    let fs0 := initFsState (cliProcessInputs inp)
    let cmd := Cmd.recv (partyAddress st.party.other)
    cliExecPre (cliRunDom hops) (cliRunEval hops) cmd fs0.entries (keyToBytes32 rc) (wirePrekey :: body) ∧
    cliExecEval (cliRunEval hops) cmd fs0 (keyToBytes32 rc) (wirePrekey :: body) =
      .exited 1 [] (filesOf inp.files) := by
  obtain ⟨hd, hev⟩ := handshakeDecPrekey_untypedReject hlaws hdom rc hcap hparse huntyped hno_match
  have h := cliExec_prekey_of_hrm initPhys initSlots hrmPhys hrmSlots hrmStack hdom rc hcap hparse hd (by rw [hev]; nofun)
  exact ⟨h.1, by rw [h.2, hev]⟩

theorem cliExec_matchingPathB {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLaws pops sops) (initPhys initSlots : Nat)
    (hrmPhys hrmSlots : Nat → Nat) (hrmStack : Nat)
    {st : PqParty} {x : RecordExtras} {g : GhostState (List (BitVec 8))}
    {body : List (BitVec 8)} {pm : PreKeySignalMessage} (rc : BitVec 256)
    (hdom : PqxdhPartyInSpecDomain realPEParams st) (hs : st.session = some (x, g))
    (hcap : (wirePrekey :: body).length ≤ stdinCapBytes) (hparse : pksmParse body = some pm)
    (hmatch : SessMatchesPm (pqSessionOf x g) pm) :
    let hops := concreteHrmModelOps pops sops initPhys initSlots hrmPhys hrmSlots hrmStack
    let inp := pqRecvInputs realPEParams st (wirePrekey :: body) rc
    let fs0 := initFsState (cliProcessInputs inp)
    let cmd := Cmd.recv (partyAddress st.party.other)
    cliExecPre (cliRunDom hops) (cliRunEval hops) cmd fs0.entries (keyToBytes32 rc) (wirePrekey :: body) ∧
    cliExecEval (cliRunEval hops) cmd fs0 (keyToBytes32 rc) (wirePrekey :: body) =
      pqxdhExpectedOutcome realPEParams inp (pqRecvMatchingPmModel realPEParams st x g pm rc) := by
  obtain ⟨hd, hbr⟩ := handshakeDecPrekey_matchingPathB hlaws rc hdom hs hcap hparse hmatch
  have h := cliExec_prekey_of_hrm initPhys initSlots hrmPhys hrmSlots hrmStack hdom rc hcap hparse hd fun st' out hok => by
    rcases hpq : pqRecvMatchingPmModel realPEParams st x g pm rc with _ | (_ | ⟨st_m, pt⟩) <;>
      rw [hpq] at hbr
    · rw [hbr] at hok; cases hok
    · rw [hbr] at hok; cases hok
    · obtain ⟨stS, hs0, hev, hcv, _⟩ := hbr
      rw [hev] at hok; injection hok with h'; rcases Prod.mk.inj h' with ⟨rfl, _⟩
      rwa [stores_rebuild_eq stS hs0]
  refine ⟨h.1, ?_⟩; rw [h.2]; unfold pqxdhExpectedOutcome observe
  rcases hpq : pqRecvMatchingPmModel realPEParams st x g pm rc with _ | (_ | ⟨st_m, pt⟩) <;>
    rw [hpq] at hbr
  · rw [hbr]; rfl
  · rw [hbr]; rfl
  · obtain ⟨stS, hs0, hev, _, hfs⟩ := hbr; rw [hev]; dsimp only [Option.map]
    rw [stores_rebuild_eq stS hs0, hfs]

theorem cliExec_validMatch {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLaws pops sops) (initPhys initSlots : Nat)
    (hrmPhys hrmSlots : Nat → Nat) (hrmStack : Nat)
    (X : UnreachedPqxdhPrimitives) {st : PqParty} (hdom : PqxdhPartyInSpecDomain realPEParams st)
    {body : List (BitVec 8)} {pm : PreKeySignalMessage} {m : PreKeyMessageFields} (rc : BitVec 256)
    (hcap : (wirePrekey :: body).length ≤ stdinCapBytes) (hparse : pksmParse body = some pm)
    (hpk : pkToE? pm = some m)
    (hmatch_all : ∀ x g, st.session = some (x, g) → PqSessionMatches x g m) :
    let hops := concreteHrmModelOps pops sops initPhys initSlots hrmPhys hrmSlots hrmStack
    let inp := pqRecvInputs realPEParams st (wirePrekey :: body) rc
    let fs0 := initFsState (cliProcessInputs inp)
    let cmd := Cmd.recv (partyAddress st.party.other)
    cliExecPre (cliRunDom hops) (cliRunEval hops) cmd fs0.entries (keyToBytes32 rc) (wirePrekey :: body) ∧
    cliExecEval (cliRunEval hops) cmd fs0 (keyToBytes32 rc) (wirePrekey :: body) =
      pqxdhExpectedOutcome realPEParams inp (pqRecvPrekeyModel X realPEParams st m rc) := by
  obtain ⟨hd, hbr⟩ := handshakeDecPrekey_validMatch hlaws X hdom rc hcap hparse hpk hmatch_all
  have h := cliExec_prekey_of_hrm initPhys initSlots hrmPhys hrmSlots hrmStack hdom rc hcap hparse hd fun st' out hok => by
    rcases hpq : pqRecvPrekeyModel X realPEParams st m rc with _ | (_ | ⟨st_m, pt⟩) <;>
      rw [hpq] at hbr
    · rw [hbr] at hok; cases hok
    · rw [hbr] at hok; cases hok
    · obtain ⟨stS, hs0, hev, hcv, _⟩ := hbr
      rw [hev] at hok; injection hok with h'; rcases Prod.mk.inj h' with ⟨rfl, _⟩
      rwa [stores_rebuild_eq stS hs0]
  refine ⟨h.1, ?_⟩; rw [h.2]; unfold pqxdhExpectedOutcome observe
  rcases hpq : pqRecvPrekeyModel X realPEParams st m rc with _ | (_ | ⟨st_m, pt⟩) <;>
    rw [hpq] at hbr
  · rw [hbr]; rfl
  · rw [hbr]; rfl
  · obtain ⟨stS, hs0, hev, _, hfs⟩ := hbr; rw [hev]; dsimp only [Option.map]
    rw [stores_rebuild_eq stS hs0, hfs]

theorem cliExec_validOver {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLaws pops sops) (initPhys initSlots : Nat)
    (hrmPhys hrmSlots : Nat → Nat) (hrmStack : Nat)
    (X : UnreachedPqxdhPrimitives) {st : PqParty} (hdom : PqxdhPartyInSpecDomain realPEParams st)
    {x : RecordExtras} {g : GhostState (List (BitVec 8))} (hs : st.session = some (x, g))
    {body : List (BitVec 8)} {pm : PreKeySignalMessage} {m : PreKeyMessageFields} (rc : BitVec 256)
    (hcap : (wirePrekey :: body).length ≤ stdinCapBytes) (hparse : pksmParse body = some pm)
    (hpk : pkToE? pm = some m) (hno_match : ¬ PqSessionMatches x g m) :
    let hops := concreteHrmModelOps pops sops initPhys initSlots hrmPhys hrmSlots hrmStack
    let inp := pqRecvInputs realPEParams st (wirePrekey :: body) rc
    let fs0 := initFsState (cliProcessInputs inp)
    let cmd := Cmd.recv (partyAddress st.party.other)
    let o := cliExecEval (cliRunEval hops) cmd fs0 (keyToBytes32 rc) (wirePrekey :: body)
    cliExecPre (cliRunDom hops) (cliRunEval hops) cmd fs0.entries (keyToBytes32 rc) (wirePrekey :: body) ∧
    OutcomeMatchesModelExceptPath realPEParams inp (sessionFile (partyAddress st.party.other))
      (pqRecvPrekeyModel X realPEParams { st with session := none } m rc) o ∧
    NoMatchSessionFilePure X realPEParams st x g m rc o := by
  have hnm_all : ∀ x1 g1, st.session = some (x1, g1) → ¬ PqSessionMatches x1 g1 m := by
    intro x1 g1 h1; rw [hs] at h1; injection h1 with h'; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩; exact hno_match
  obtain ⟨hd, hbr⟩ := handshakeDecPrekey_nonMatching_typed hlaws X hdom rc hcap hparse hpk hnm_all
  have h := cliExec_prekey_of_hrm initPhys initSlots hrmPhys hrmSlots hrmStack hdom rc hcap hparse hd fun st' out hok => by
    rcases hpq : pqRecvPrekeyModel X realPEParams { st with session := none } m rc with _ | (_ | ⟨st_m, pt⟩) <;>
      rw [hpq] at hbr
    · rw [hbr] at hok; cases hok
    · rw [hbr] at hok; cases hok
    · obtain ⟨stS, _, _, hs0, _, hev, hcv, _, _⟩ := hbr
      rw [hev] at hok; injection hok with h'; rcases Prod.mk.inj h' with ⟨rfl, _⟩
      rwa [stores_rebuild_eq stS hs0]
  refine ⟨h.1, ?_⟩
  set o := cliExecEval (cliRunEval (concreteHrmModelOps pops sops initPhys initSlots hrmPhys hrmSlots hrmStack))
    (.recv (partyAddress st.party.other))
    (initFsState (cliProcessInputs (pqRecvInputs realPEParams st (wirePrekey :: body) rc)))
    (keyToBytes32 rc) (wirePrekey :: body)
  obtain ⟨_ | (_ | ⟨st_m, pt⟩), hpq⟩ := eq_self_ex (pqRecvPrekeyModel X realPEParams { st with session := none } m rc)
  · rw [hpq] at hbr ⊢; have ho : o = .aborted := by rw [h.2, hbr]
    rw [ho]
    exact ⟨by unfold OutcomeMatchesModelExceptPath pqxdhExpectedOutcome observe; rfl,
      fun _ _ _ _ hm1 => by rw [hpq] at hm1; cases hm1⟩
  · rw [hpq] at hbr ⊢
    have ho : o = .exited 1 [] (filesOf (pqRecvInputs realPEParams st (wirePrekey :: body) rc).files) := by
      rw [h.2, hbr]
    rw [ho]
    exact ⟨by unfold OutcomeMatchesModelExceptPath pqxdhExpectedOutcome observe; rfl,
      fun _ _ _ _ hm1 => by rw [hpq] at hm1; cases hm1⟩
  · rw [hpq] at hbr ⊢
    obtain ⟨stS, x', g', hs0, hs_m, hev, _, _, hover⟩ := hbr
    obtain ⟨hsess_at, hexcept⟩ := hover x g hs
    let fs0 := initFsState (cliProcessInputs (pqRecvInputs realPEParams st (wirePrekey :: body) rc))
    have ho : o = .exited 0 pt (fsView { fs0 with entries := commitStoresEntries fs0.entries stS }) := by
      rw [h.2, hev]; dsimp only; rw [stores_rebuild_eq stS hs0]
    rw [ho]; constructor
    · unfold OutcomeMatchesModelExceptPath pqxdhExpectedOutcome observe; dsimp only [Option.map]
      exact ⟨rfl, rfl, hexcept⟩
    · intro st1 out1 x1 g1 hm1 hs1 code1 out1' fs1 hoeq
      rw [hpq] at hm1; cases hm1
      rw [hs_m] at hs1; cases hs1
      injection hoeq with _ _ hfs1; rw [← hfs1]; exact hsess_at

/-! ## 2. Address-Parametric Pre-Key `recv` `cliExecPre` & `cliExecEval` Bridges -/

theorem cliExec_untypedReject_for {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLawsFor pops sops) (initPhys initSlots : Nat)
    (hrmPhys hrmSlots : Nat → Nat) (hrmStack : Nat)
    {aA aB : Address} (hpair : ValidAddressPair aA aB)
    {st : PqParty} (hdom : PqxdhPartyInSpecDomainFor realPEParams aA aB st)
    {body : List (BitVec 8)} {pm : PreKeySignalMessage} (rc : BitVec 256)
    (hcap : (wirePrekey :: body).length ≤ stdinCapBytes) (hparse : pksmParse body = some pm)
    (huntyped : pkToE? pm = none)
    (hno_match : ∀ x g, st.session = some (x, g) → ¬ SessMatchesPm (pqSessionOf x g) pm) :
    let hops := concreteHrmModelOps pops sops initPhys initSlots hrmPhys hrmSlots hrmStack
    let inp := pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc
    let fs0 := initFsState (cliProcessInputs inp)
    let cmd := Cmd.recv (addrOfParty aA aB st.party.other)
    cliExecPre (cliRunDom hops) (cliRunEval hops) cmd fs0.entries (keyToBytes32 rc) (wirePrekey :: body) ∧
    cliExecEval (cliRunEval hops) cmd fs0 (keyToBytes32 rc) (wirePrekey :: body) =
      .exited 1 [] (filesOf inp.files) := by
  obtain ⟨hd, hev⟩ := handshakeDecPrekey_untypedReject_for hlaws hpair hdom rc hcap hparse huntyped hno_match
  have h := cliExec_prekey_of_hrm_for initPhys initSlots hrmPhys hrmSlots hrmStack hpair hdom rc hcap hparse hd
    (by rw [hev]; nofun)
  exact ⟨h.1, by rw [h.2, hev]⟩

theorem cliExec_matchingPathB_for {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLawsFor pops sops) (initPhys initSlots : Nat)
    (hrmPhys hrmSlots : Nat → Nat) (hrmStack : Nat)
    {aA aB : Address} (hpair : ValidAddressPair aA aB)
    {st : PqParty} {x : RecordExtras} {g : GhostState (List (BitVec 8))}
    {body : List (BitVec 8)} {pm : PreKeySignalMessage} (rc : BitVec 256)
    (hdom : PqxdhPartyInSpecDomainFor realPEParams aA aB st) (hs : st.session = some (x, g))
    (hcap : (wirePrekey :: body).length ≤ stdinCapBytes) (hparse : pksmParse body = some pm)
    (hmatch : SessMatchesPm (pqSessionOf x g) pm) :
    let hops := concreteHrmModelOps pops sops initPhys initSlots hrmPhys hrmSlots hrmStack
    let inp := pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc
    let fs0 := initFsState (cliProcessInputs inp)
    let cmd := Cmd.recv (addrOfParty aA aB st.party.other)
    cliExecPre (cliRunDom hops) (cliRunEval hops) cmd fs0.entries (keyToBytes32 rc) (wirePrekey :: body) ∧
    cliExecEval (cliRunEval hops) cmd fs0 (keyToBytes32 rc) (wirePrekey :: body) =
      pqxdhExpectedOutcomeFor realPEParams aA aB inp
        (pqRecvMatchingPmModelFor realPEParams aA aB st x g pm rc) := by
  obtain ⟨hd, hbr⟩ := handshakeDecPrekey_matchingPathB_for hlaws hpair rc hdom hs hcap hparse hmatch
  have h := cliExec_prekey_of_hrm_for initPhys initSlots hrmPhys hrmSlots hrmStack hpair hdom rc hcap hparse hd
    fun st' out hok => by
      rcases hpq : pqRecvMatchingPmModelFor realPEParams aA aB st x g pm rc with _ | (_ | ⟨st_m, pt⟩) <;>
        rw [hpq] at hbr
      · rw [hbr] at hok; cases hok
      · rw [hbr] at hok; cases hok
      · obtain ⟨stS, hs0, hev, hcv, _⟩ := hbr
        rw [hev] at hok; injection hok with h'; rcases Prod.mk.inj h' with ⟨rfl, _⟩
        rwa [stores_rebuild_eq stS hs0]
  refine ⟨h.1, ?_⟩; rw [h.2]; unfold pqxdhExpectedOutcomeFor observe
  rcases hpq : pqRecvMatchingPmModelFor realPEParams aA aB st x g pm rc with _ | (_ | ⟨st_m, pt⟩) <;>
    rw [hpq] at hbr
  · rw [hbr]; rfl
  · rw [hbr]; rfl
  · obtain ⟨stS, hs0, hev, _, hfs⟩ := hbr; rw [hev]; dsimp only [Option.map]
    rw [stores_rebuild_eq stS hs0, hfs]

theorem cliExec_validMatch_for {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLawsFor pops sops) (initPhys initSlots : Nat)
    (hrmPhys hrmSlots : Nat → Nat) (hrmStack : Nat)
    (X : UnreachedPqxdhPrimitives) {aA aB : Address} (hpair : ValidAddressPair aA aB)
    {st : PqParty} (hdom : PqxdhPartyInSpecDomainFor realPEParams aA aB st)
    {body : List (BitVec 8)} {pm : PreKeySignalMessage} {m : PreKeyMessageFields} (rc : BitVec 256)
    (hcap : (wirePrekey :: body).length ≤ stdinCapBytes) (hparse : pksmParse body = some pm)
    (hpk : pkToE? pm = some m)
    (hmatch_all : ∀ x g, st.session = some (x, g) → PqSessionMatches x g m) :
    let hops := concreteHrmModelOps pops sops initPhys initSlots hrmPhys hrmSlots hrmStack
    let inp := pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc
    let fs0 := initFsState (cliProcessInputs inp)
    let cmd := Cmd.recv (addrOfParty aA aB st.party.other)
    cliExecPre (cliRunDom hops) (cliRunEval hops) cmd fs0.entries (keyToBytes32 rc) (wirePrekey :: body) ∧
    cliExecEval (cliRunEval hops) cmd fs0 (keyToBytes32 rc) (wirePrekey :: body) =
      pqxdhExpectedOutcomeFor realPEParams aA aB inp (pqRecvPrekeyModelFor X realPEParams aA aB st m rc) := by
  obtain ⟨hd, hbr⟩ := handshakeDecPrekey_validMatch_for hlaws X hpair hdom rc hcap hparse hpk hmatch_all
  have h := cliExec_prekey_of_hrm_for initPhys initSlots hrmPhys hrmSlots hrmStack hpair hdom rc hcap hparse hd
    fun st' out hok => by
      rcases hpq : pqRecvPrekeyModelFor X realPEParams aA aB st m rc with _ | (_ | ⟨st_m, pt⟩) <;>
        rw [hpq] at hbr
      · rw [hbr] at hok; cases hok
      · rw [hbr] at hok; cases hok
      · obtain ⟨stS, hs0, hev, hcv, _⟩ := hbr
        rw [hev] at hok; injection hok with h'; rcases Prod.mk.inj h' with ⟨rfl, _⟩
        rwa [stores_rebuild_eq stS hs0]
  refine ⟨h.1, ?_⟩; rw [h.2]; unfold pqxdhExpectedOutcomeFor observe
  rcases hpq : pqRecvPrekeyModelFor X realPEParams aA aB st m rc with _ | (_ | ⟨st_m, pt⟩) <;>
    rw [hpq] at hbr
  · rw [hbr]; rfl
  · rw [hbr]; rfl
  · obtain ⟨stS, hs0, hev, _, hfs⟩ := hbr; rw [hev]; dsimp only [Option.map]
    rw [stores_rebuild_eq stS hs0, hfs]

theorem cliExec_validOver_for {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLawsFor pops sops) (initPhys initSlots : Nat)
    (hrmPhys hrmSlots : Nat → Nat) (hrmStack : Nat)
    (X : UnreachedPqxdhPrimitives) {aA aB : Address} (hpair : ValidAddressPair aA aB)
    {st : PqParty} (hdom : PqxdhPartyInSpecDomainFor realPEParams aA aB st)
    {x : RecordExtras} {g : GhostState (List (BitVec 8))} (hs : st.session = some (x, g))
    {body : List (BitVec 8)} {pm : PreKeySignalMessage} {m : PreKeyMessageFields} (rc : BitVec 256)
    (hcap : (wirePrekey :: body).length ≤ stdinCapBytes) (hparse : pksmParse body = some pm)
    (hpk : pkToE? pm = some m) (hno_match : ¬ PqSessionMatches x g m) :
    let hops := concreteHrmModelOps pops sops initPhys initSlots hrmPhys hrmSlots hrmStack
    let inp := pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc
    let fs0 := initFsState (cliProcessInputs inp)
    let cmd := Cmd.recv (addrOfParty aA aB st.party.other)
    let o := cliExecEval (cliRunEval hops) cmd fs0 (keyToBytes32 rc) (wirePrekey :: body)
    cliExecPre (cliRunDom hops) (cliRunEval hops) cmd fs0.entries (keyToBytes32 rc) (wirePrekey :: body) ∧
    OutcomeMatchesModelExceptPathFor realPEParams aA aB inp (sessionFile (addrOfParty aA aB st.party.other))
      (pqRecvPrekeyModelFor X realPEParams aA aB { st with session := none } m rc) o ∧
    NoMatchSessionFilePureFor X realPEParams aA aB st x g m rc o := by
  have hnm_all : ∀ x1 g1, st.session = some (x1, g1) → ¬ PqSessionMatches x1 g1 m := by
    intro x1 g1 h1; rw [hs] at h1; injection h1 with h'; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩; exact hno_match
  obtain ⟨hd, hbr⟩ := handshakeDecPrekey_nonMatching_typed_for hlaws X hpair hdom rc hcap hparse hpk hnm_all
  have h := cliExec_prekey_of_hrm_for initPhys initSlots hrmPhys hrmSlots hrmStack hpair hdom rc hcap hparse hd
    fun st' out hok => by
      rcases hpq : pqRecvPrekeyModelFor X realPEParams aA aB { st with session := none } m rc with
          _ | (_ | ⟨st_m, pt⟩) <;>
        rw [hpq] at hbr
      · rw [hbr] at hok; cases hok
      · rw [hbr] at hok; cases hok
      · obtain ⟨stS, _, _, hs0, _, hev, hcv, _, _⟩ := hbr
        rw [hev] at hok; injection hok with h'; rcases Prod.mk.inj h' with ⟨rfl, _⟩
        rwa [stores_rebuild_eq stS hs0]
  refine ⟨h.1, ?_⟩
  set o := cliExecEval (cliRunEval (concreteHrmModelOps pops sops initPhys initSlots hrmPhys hrmSlots hrmStack))
    (.recv (addrOfParty aA aB st.party.other))
    (initFsState (cliProcessInputs (pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc)))
    (keyToBytes32 rc) (wirePrekey :: body)
  obtain ⟨_ | (_ | ⟨st_m, pt⟩), hpq⟩ :=
    eq_self_ex (pqRecvPrekeyModelFor X realPEParams aA aB { st with session := none } m rc)
  · rw [hpq] at hbr ⊢; have ho : o = .aborted := by rw [h.2, hbr]
    rw [ho]
    exact ⟨by unfold OutcomeMatchesModelExceptPathFor pqxdhExpectedOutcomeFor observe; rfl,
      fun _ _ _ _ hm1 => by rw [hpq] at hm1; cases hm1⟩
  · rw [hpq] at hbr ⊢
    have ho : o = .exited 1 [] (filesOf (pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc).files) := by
      rw [h.2, hbr]
    rw [ho]
    exact ⟨by unfold OutcomeMatchesModelExceptPathFor pqxdhExpectedOutcomeFor observe; rfl,
      fun _ _ _ _ hm1 => by rw [hpq] at hm1; cases hm1⟩
  · rw [hpq] at hbr ⊢
    obtain ⟨stS, x', g', hs0, hs_m, hev, _, _, hover⟩ := hbr
    obtain ⟨hsess_at, hexcept⟩ := hover x g hs
    let fs0 := initFsState (cliProcessInputs (pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc))
    have ho : o = .exited 0 pt (fsView { fs0 with entries := commitStoresEntries fs0.entries stS }) := by
      rw [h.2, hev]; dsimp only; rw [stores_rebuild_eq stS hs0]
    rw [ho]; constructor
    · unfold OutcomeMatchesModelExceptPathFor pqxdhExpectedOutcomeFor observe; dsimp only [Option.map]
      exact ⟨rfl, rfl, hexcept⟩
    · intro st1 out1 x1 g1 hm1 hs1 code1 out1' fs1 hoeq
      rw [hpq] at hm1; cases hm1
      rw [hs_m] at hs1; cases hs1
      injection hoeq with _ _ hfs1; rw [← hfs1]; exact hsess_at

/-! ## 3. Plan-3 `FsReadEquiv`-Lifted `CliExtendedForTwins` Assembly -/

/-- Assembles `CliExtendedForTwins elf` over arbitrary `ValidAddressPair aA aB` and filesystem
twins `IsFsTwin inp i₂` from the address-parametric `MainBridge` equivalences and
`cliExec_fsReadEquiv_transfer`. -/
theorem cliExtendedForTwins_of_exec_adequacy {elf : ElfImage}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLawsFor pops sops) (initPhys initSlots : Nat)
    (hrmPhys hrmSlots : Nat → Nat) (hrmStack : Nat)
    (hexec : ∀ (i : Inputs) (peer : Address) (dir : String) (cmd : Cmd) (coins : List (BitVec 8))
        (Q : Outcome → Prop),
      let hops := concreteHrmModelOps pops sops initPhys initSlots hrmPhys hrmSlots hrmStack
      let fs0 := initFsState (cliProcessInputs i)
      i.argv = cmd.argv →
      (cmd = .init peer dir ∨ cmd = .send peer ∨ cmd = .recv peer) →
      (∀ a ∈ i.argv, PrintableAsciiArg a) → ArgvFitsInitialStack i.argv →
      (∀ d ∈ i.dirs, LoadablePath d) → (∀ f ∈ i.files, LoadableFile f) →
      i.stdin.length ≤ 2 ^ 32 →
      fs0.entries (normalizePath (cStringOfBytes coinsPathBytes)) = some (.file coins) →
      cliExecPre (cliRunDom hops) (cliRunEval hops) cmd fs0.entries coins i.stdin →
      Q (cliExecEval (cliRunEval hops) cmd fs0 coins i.stdin) →
      OutcomeOrExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) i Q) :
    CliExtendedForTwins elf := by
  let hops := concreteHrmModelOps pops sops initPhys initSlots hrmPhys hrmSlots hrmStack
  have hrun_twin {aA aB : Address} (hpair : ValidAddressPair aA aB) (st : PqParty)
      (cmd : Cmd) (extra : List (String × List (BitVec 8))) (coins stdin : List (BitVec 8))
      (i₂ : Inputs) {Q : Outcome → Prop}
      (hcmd : cmd = .init (addrOfParty aA aB st.party.other) bundleDir ∨
        cmd = .send (addrOfParty aA aB st.party.other) ∨
        cmd = .recv (addrOfParty aA aB st.party.other))
      (hflat : BundleFilesFlatRaw extra) (hstdin_le : stdin.length ≤ 2 ^ 32)
      (htwin : IsFsTwin (pqInputsFor realPEParams aA aB st cmd extra coins stdin) i₂)
      (hpre₁ : cliExecPre (cliRunDom hops) (cliRunEval hops) cmd
        (initFsState (cliProcessInputs (pqInputsFor realPEParams aA aB st cmd extra coins stdin))).entries
        coins stdin)
      (hq : ∀ o₂,
        OutcomeDirReadEquiv
          (filesOf (pqInputsFor realPEParams aA aB st cmd extra coins stdin).files)
          (filesOf i₂.files)
          (cliExecEval (cliRunEval hops) cmd
            (initFsState (cliProcessInputs (pqInputsFor realPEParams aA aB st cmd extra coins stdin)))
            coins stdin) o₂ → Q o₂) :
      OutcomeOrExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) i₂ Q := by
    obtain ⟨hvalid₂, hargv₂, hstdin₂, hfeq⟩ := htwin
    have hvPeer : ValidCliAddress (addrOfParty aA aB st.party.other) := by
      cases st.party
      · exact hpair.2.1
      · exact hpair.1
    obtain ⟨hascii, hfit, _⟩ := pqCmd_argv_valid_for hvPeer cmd hcmd
    obtain ⟨hd_load₂, hf_load₂⟩ := (inputsFsValid_iff_loadable i₂).mp hvalid₂
    have hcoins₁ := pqInputsFor_coins_entry realPEParams hpair st cmd hflat coins stdin
    have hcoins₂ := fsReadEquiv_coins_entry hfeq hcoins₁
    have hcmd_ex : (∃ peer, cmd = .init peer bundleDir) ∨ (∃ peer, cmd = .send peer) ∨
        (∃ peer, cmd = .recv peer) :=
      hcmd.imp (fun h => ⟨_, h⟩) (fun h => h.imp (fun h => ⟨_, h⟩) (fun h => ⟨_, h⟩))
    obtain ⟨hpre₂, hdir_ev⟩ := cliExec_fsReadEquiv_transfer (pops := pops) (sops := sops)
      initPhys initSlots hrmPhys hrmSlots hrmStack hcmd_ex hfeq hpre₁
    rw [fsView_initFsState, fsView_initFsState] at hdir_ev
    have hargv_cmd : i₂.argv = cmd.argv := hargv₂
    have hstdin_eq : i₂.stdin = stdin := hstdin₂
    refine hexec i₂ (addrOfParty aA aB st.party.other) bundleDir cmd coins Q hargv_cmd hcmd
      (hargv_cmd ▸ hascii) (hargv_cmd ▸ hfit) hd_load₂ hf_load₂
      (hstdin_eq ▸ hstdin_le) hcoins₂ (hstdin_eq ▸ hpre₂) ?_
    rw [hstdin_eq]
    exact hq _ hdir_ev
  have hrecv_over_twin {aA aB : Address} (hpair : ValidAddressPair aA aB) (st : PqParty)
      (body : List (BitVec 8)) (rc : BitVec 256) (i₂ : Inputs)
      (hlen : (wirePrekey :: body).length ≤ 2 ^ 32)
      (hgt : (wirePrekey :: body).length > stdinCapBytes)
      {Q : Outcome → Prop}
      (htwin : IsFsTwin (pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc) i₂)
      (hq : ∀ o₂,
        OutcomeDirReadEquiv
          (filesOf (pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc).files)
          (filesOf i₂.files)
          (.exited 2 [] (filesOf (pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc).files)) o₂ →
        Q o₂) :
      OutcomeOrExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) i₂ Q := by
    obtain ⟨hp, hev⟩ := cliExec_recvOverStdinCap_for (pops := pops) (sops := sops)
      initPhys initSlots hrmPhys hrmSlots hrmStack hpair st (wirePrekey :: body) rc hgt
    exact hrun_twin hpair st (.recv (addrOfParty aA aB st.party.other)) [] (keyToBytes32 rc)
      (wirePrekey :: body) i₂ (.inr (.inr rfl)) bundleFlat_nil hlen htwin hp
      (fun o₂ hdir => hq o₂ (hev ▸ hdir))
  refine {
    sendFor := fun {aA aB} hpair st hdom m r i₂ hm_lt htwin => by
      obtain ⟨hp, hev⟩ := cliExec_pqSend_for hlaws initPhys initSlots hrmPhys hrmSlots hrmStack
        hpair hdom m r hm_lt
      exact hrun_twin hpair st (.send (addrOfParty aA aB st.party.other)) [] r.toList m i₂
        (.inr (.inl rfl)) bundleFlat_nil (Nat.le_of_lt hm_lt) htwin hp (fun _ hdir => hev ▸ hdir)
    recvWhisperFor := fun {aA aB} hpair st hdom body rc i₂ hblt htwin => by
      have hlen : (wireWhisper :: body).length ≤ 2 ^ 32 := by simp only [List.length_cons]; omega
      by_cases hgt : (wireWhisper :: body).length > stdinCapBytes
      · obtain ⟨hp, hev⟩ := cliExec_recvOverStdinCap_for (pops := pops) (sops := sops)
          initPhys initSlots hrmPhys hrmSlots hrmStack hpair st (wireWhisper :: body) rc hgt
        refine hrun_twin hpair st (.recv (addrOfParty aA aB st.party.other)) [] (keyToBytes32 rc)
          (wireWhisper :: body) i₂ (.inr (.inr rfl)) bundleFlat_nil hlen htwin hp ?_
        simp only [hgt, ↓reduceIte]; exact fun _ hdir => hev ▸ hdir
      · obtain ⟨hp, hev⟩ := cliExec_pqRecvWhisper_for hlaws initPhys initSlots hrmPhys hrmSlots hrmStack
          hpair hdom body rc (Nat.le_of_not_lt hgt)
        refine hrun_twin hpair st (.recv (addrOfParty aA aB st.party.other)) [] (keyToBytes32 rc)
          (wireWhisper :: body) i₂ (.inr (.inr rfl)) bundleFlat_nil hlen htwin hp ?_
        simp only [hgt, ↓reduceIte]; exact fun _ hdir => hev ▸ hdir
    recvOtherFor := fun {aA aB} hpair st hdom c rc i₂ hc_lt hn2 hn3 htwin => by
      by_cases hgt : c.length > stdinCapBytes
      · obtain ⟨hp, hev⟩ := cliExec_recvOverStdinCap_for (pops := pops) (sops := sops)
          initPhys initSlots hrmPhys hrmSlots hrmStack hpair st c rc hgt
        refine hrun_twin hpair st (.recv (addrOfParty aA aB st.party.other)) [] (keyToBytes32 rc)
          c i₂ (.inr (.inr rfl)) bundleFlat_nil (Nat.le_of_lt hc_lt) htwin hp ?_
        simp only [hgt, ↓reduceIte]; exact fun _ hdir => hev ▸ hdir
      · obtain ⟨hp, hev⟩ := cliExec_pqRecvOther_for (pops := pops) (sops := sops)
          initPhys initSlots hrmPhys hrmSlots hrmStack hpair hdom c rc (Nat.le_of_not_lt hgt) hn2 hn3
        refine hrun_twin hpair st (.recv (addrOfParty aA aB st.party.other)) [] (keyToBytes32 rc)
          c i₂ (.inr (.inr rfl)) bundleFlat_nil (Nat.le_of_lt hc_lt) htwin hp ?_
        simp only [hgt, ↓reduceIte]; exact fun _ hdir => hev ▸ hdir
    recvOverStdinCapFor := fun {_ _} hpair st _hdom body rc i₂ hlen hgt htwin =>
      hrecv_over_twin hpair st body rc i₂ hlen hgt htwin (fun _ h => h)
    pksmParseNoneFor := fun {aA aB} hpair st hdom body rc i₂ hblt hnone htwin => by
      have hlen : (wirePrekey :: body).length ≤ 2 ^ 32 := by simp only [List.length_cons]; omega
      by_cases hgt : (wirePrekey :: body).length > stdinCapBytes
      · refine hrecv_over_twin hpair st body rc i₂ hlen hgt htwin ?_
        simp only [hgt, ↓reduceIte]; exact fun _ h => h
      · obtain ⟨hp, hev⟩ := cliExec_pksmParseNone_for (pops := pops) (sops := sops)
          initPhys initSlots hrmPhys hrmSlots hrmStack hpair hdom body rc (Nat.le_of_not_lt hgt) hnone
        refine hrun_twin hpair st (.recv (addrOfParty aA aB st.party.other)) [] (keyToBytes32 rc)
          (wirePrekey :: body) i₂ (.inr (.inr rfl)) bundleFlat_nil hlen htwin hp ?_
        simp only [hgt, ↓reduceIte]; exact fun _ hdir => hev ▸ hdir
    untypedRejectFor := fun {aA aB} hpair st hdom body pm rc i₂ hblt hparse huntyped hnm htwin => by
      have hlen : (wirePrekey :: body).length ≤ 2 ^ 32 := by simp only [List.length_cons]; omega
      by_cases hgt : (wirePrekey :: body).length > stdinCapBytes
      · refine hrecv_over_twin hpair st body rc i₂ hlen hgt htwin ?_
        simp only [hgt, ↓reduceIte]; exact fun _ h => h
      · obtain ⟨hp, hev⟩ := cliExec_untypedReject_for hlaws initPhys initSlots hrmPhys hrmSlots hrmStack
          hpair hdom rc (Nat.le_of_not_lt hgt) hparse huntyped hnm
        refine hrun_twin hpair st (.recv (addrOfParty aA aB st.party.other)) [] (keyToBytes32 rc)
          (wirePrekey :: body) i₂ (.inr (.inr rfl)) bundleFlat_nil hlen htwin hp ?_
        simp only [hgt, ↓reduceIte]; exact fun _ hdir => hev ▸ hdir
    matchingPathBFor := fun {aA aB} hpair st x g body pm rc i₂ hdom hs hblt hparse hmatch htwin => by
      have hlen : (wirePrekey :: body).length ≤ 2 ^ 32 := by simp only [List.length_cons]; omega
      by_cases hgt : (wirePrekey :: body).length > stdinCapBytes
      · refine hrecv_over_twin hpair st body rc i₂ hlen hgt htwin ?_
        simp only [hgt, ↓reduceIte]; exact fun _ h => h
      · obtain ⟨hp, hev⟩ := cliExec_matchingPathB_for hlaws initPhys initSlots hrmPhys hrmSlots hrmStack
          hpair rc hdom hs (Nat.le_of_not_lt hgt) hparse hmatch
        refine hrun_twin hpair st (.recv (addrOfParty aA aB st.party.other)) [] (keyToBytes32 rc)
          (wirePrekey :: body) i₂ (.inr (.inr rfl)) bundleFlat_nil hlen htwin hp ?_
        simp only [hgt, ↓reduceIte]; exact fun _ hdir => hev ▸ hdir
    validMatchFor := fun X {aA aB} hpair st hdom body pm m rc i₂ hblt hparse hpk _ hm_all htwin => by
      have hlen : (wirePrekey :: body).length ≤ 2 ^ 32 := by simp only [List.length_cons]; omega
      by_cases hgt : (wirePrekey :: body).length > stdinCapBytes
      · refine hrecv_over_twin hpair st body rc i₂ hlen hgt htwin ?_
        simp only [hgt, ↓reduceIte]; exact fun _ h => h
      · obtain ⟨hp, hev⟩ := cliExec_validMatch_for hlaws initPhys initSlots hrmPhys hrmSlots hrmStack
          X hpair hdom rc (Nat.le_of_not_lt hgt) hparse hpk hm_all
        refine hrun_twin hpair st (.recv (addrOfParty aA aB st.party.other)) [] (keyToBytes32 rc)
          (wirePrekey :: body) i₂ (.inr (.inr rfl)) bundleFlat_nil hlen htwin hp ?_
        simp only [hgt, ↓reduceIte]; exact fun _ hdir => hev ▸ hdir
    validOverFor := fun X {aA aB} hpair st hdom x g hs body pm m rc i₂ hblt hparse hpk _ hnm htwin => by
      have hlen : (wirePrekey :: body).length ≤ 2 ^ 32 := by simp only [List.length_cons]; omega
      by_cases hgt : (wirePrekey :: body).length > stdinCapBytes
      · refine hrecv_over_twin hpair st body rc i₂ hlen hgt htwin ?_
        exact fun _ hdir => ⟨_, by simp only [hgt, ↓reduceIte], hdir⟩
      · obtain ⟨hp, hom, hnm_f⟩ := cliExec_validOver_for hlaws initPhys initSlots hrmPhys hrmSlots hrmStack
          X hpair hdom hs rc (Nat.le_of_not_lt hgt) hparse hpk hnm
        refine hrun_twin hpair st (.recv (addrOfParty aA aB st.party.other)) [] (keyToBytes32 rc)
          (wirePrekey :: body) i₂ (.inr (.inr rfl)) bundleFlat_nil hlen htwin hp ?_
        exact fun _ hdir => ⟨_, by simp only [hgt, ↓reduceIte]; exact ⟨hom, hnm_f⟩, hdir⟩
    initFilesFor := fun X {aA aB} hpair st files b t i₂ hdom hs_none hflat_f hcap hparse htwin => by
      obtain ⟨hp, hev⟩ := cliExec_initFiles_for hlaws initPhys initSlots hrmPhys hrmSlots hrmStack
        X hpair hdom hs_none hflat_f hcap hparse t
      exact hrun_twin hpair st (.init (addrOfParty aA aB st.party.other) bundleDir) files t.toList []
        i₂ (.inl rfl) hflat_f (by simp) htwin hp (fun _ hdir => hev ▸ hdir)
    initOverFileCapFor := fun {aA aB} hpair st files t i₂ hdom _hs_none hflat_f hncap htwin => by
      have hrd_n := readBundleData?_eq_none_of_not_withinCapFor (W := realPEParams) (aA := aA) (aB := aB)
        (st := st) (peer := addrOfParty aA aB st.party.other) (coins := t.toList) (stdin := [])
        hpair hflat_f hncap (BitVec.ofNat 8 (addrOfParty aA aB st.party.other).device)
      obtain ⟨hp, hev⟩ := cliExec_initNone_for (pops := pops) (sops := sops)
        initPhys initSlots hrmPhys hrmSlots hrmStack hpair hdom hflat_f t hrd_n
      exact hrun_twin hpair st (.init (addrOfParty aA aB st.party.other) bundleDir) files t.toList []
        i₂ (.inl rfl) hflat_f (by simp) htwin hp (fun _ hdir => hev ▸ hdir)
    initRejectFor := fun {aA aB} hpair st files t i₂ hdom _hs_none hflat_f hparse_n htwin => by
      have hrd_n := readBundleData?_eq_none_of_parse_noneFor (W := realPEParams) (aA := aA) (aB := aB)
        (st := st) (peer := addrOfParty aA aB st.party.other) (coins := t.toList) (stdin := [])
        hpair hflat_f hparse_n (BitVec.ofNat 8 (addrOfParty aA aB st.party.other).device)
      obtain ⟨hp, hev⟩ := cliExec_initNone_for (pops := pops) (sops := sops)
        initPhys initSlots hrmPhys hrmSlots hrmStack hpair hdom hflat_f t hrd_n
      exact hrun_twin hpair st (.init (addrOfParty aA aB st.party.other) bundleDir) files t.toList []
        i₂ (.inl rfl) hflat_f (by simp) htwin hp (fun _ hdir => hev ▸ hdir)
  }

/-! ## 4. Master Whole-Process Assembly Theorem (`cliExtendedElfCorrect_of_exec_adequacy`) -/

/-- Assembles `CliExtendedElfCorrect elf` from pure `MainBridge` equivalences plus a single
whole-process adequacy callback on valid `init`/`send`/`recv` calls and `CliRejectsMalformedCommandLine`. -/
theorem cliExtendedElfCorrect_of_exec_adequacy {elf : ElfImage}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLawsFor pops sops) (initPhys initSlots : Nat)
    (hrmPhys hrmSlots : Nat → Nat) (hrmStack : Nat)
    (hmal : CliRejectsMalformedCommandLine (cliRun elf))
    (hkeygen : CliSpecPqxdhKeygenForOrExcusedAbort (CliReachesSampleNttStuckKeygen elf) (cliRun elf) realPEParams)
    (hdirEq : CliExtendedForTwins elf →
      ∀ X : UnreachedPqxdhPrimitives,
        CliSpecDirReadEquiv (CliReachesSampleNttStuck elf) (cliRun elf) X realPEParams)
    (hexec : ∀ (i : Inputs) (peer : Address) (dir : String) (cmd : Cmd) (coins : List (BitVec 8))
        (Q : Outcome → Prop),
      let hops := concreteHrmModelOps pops sops initPhys initSlots hrmPhys hrmSlots hrmStack
      let fs0 := initFsState (cliProcessInputs i)
      i.argv = cmd.argv →
      (cmd = .init peer dir ∨ cmd = .send peer ∨ cmd = .recv peer) →
      (∀ a ∈ i.argv, PrintableAsciiArg a) → ArgvFitsInitialStack i.argv →
      (∀ d ∈ i.dirs, LoadablePath d) → (∀ f ∈ i.files, LoadableFile f) →
      i.stdin.length ≤ 2 ^ 32 →
      fs0.entries (normalizePath (cStringOfBytes coinsPathBytes)) = some (.file coins) →
      cliExecPre (cliRunDom hops) (cliRunEval hops) cmd fs0.entries coins i.stdin →
      Q (cliExecEval (cliRunEval hops) cmd fs0 coins i.stdin) →
      OutcomeOrExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) i Q) :
    CliExtendedElfCorrect elf := by
  have hextFor : CliExtendedForTwins elf :=
    cliExtendedForTwins_of_exec_adequacy hlaws initPhys initSlots hrmPhys hrmSlots hrmStack hexec
  let hlawsL := hlaws.toLegacy
  let hexecL : ∀ (i : Inputs) (P : Party) (cmd : Cmd) (coins : List (BitVec 8))
      (Q : Outcome → Prop),
      let hops := concreteHrmModelOps pops sops initPhys initSlots hrmPhys hrmSlots hrmStack
      let fs0 := initFsState (cliProcessInputs i)
      i.argv = cmd.argv →
      (cmd = .init (partyAddress P) bundleDir ∨ cmd = .send (partyAddress P) ∨
        cmd = .recv (partyAddress P)) →
      (∀ a ∈ i.argv, PrintableAsciiArg a) → ArgvFitsInitialStack i.argv →
      (∀ d ∈ i.dirs, LoadablePath d) → (∀ f ∈ i.files, LoadableFile f) →
      i.stdin.length ≤ 2 ^ 32 →
      fs0.entries (normalizePath (cStringOfBytes coinsPathBytes)) = some (.file coins) →
      cliExecPre (cliRunDom hops) (cliRunEval hops) cmd fs0.entries coins i.stdin →
      Q (cliExecEval (cliRunEval hops) cmd fs0 coins i.stdin) →
      OutcomeOrExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) i Q :=
    fun i P cmd coins Q => hexec i (partyAddress P) bundleDir cmd coins Q
  let hops := concreteHrmModelOps pops sops initPhys initSlots hrmPhys hrmSlots hrmStack
  have hrun_pq (st : PqParty) (hdom : PqxdhPartyInSpecDomain realPEParams st)
      (cmd : Cmd) (extra : List (String × List (BitVec 8))) (coins stdin : List (BitVec 8))
      {Q : Outcome → Prop}
      (hcmd : cmd = .init (partyAddress st.party.other) bundleDir ∨
        cmd = .send (partyAddress st.party.other) ∨ cmd = .recv (partyAddress st.party.other))
      (hflat : BundleFilesFlatRaw extra) (hex_load : ∀ f ∈ extra, LoadableFile f)
      (hc_len : coins.length < 2 ^ 31) (hstdin_le : stdin.length ≤ 2 ^ 32)
      (hpre : cliExecPre (cliRunDom hops) (cliRunEval hops) cmd
        (initFsState (cliProcessInputs (pqInputs realPEParams st cmd extra coins stdin))).entries coins stdin)
      (hq : Q (cliExecEval (cliRunEval hops) cmd
        (initFsState (cliProcessInputs (pqInputs realPEParams st cmd extra coins stdin))) coins stdin)) :
      OutcomeOrExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf)
        (pqInputs realPEParams st cmd extra coins stdin) Q := by
    have hd : ∀ d ∈ (match cmd with | .init _ dir => [dir] | _ => []), d = bundleDir := by
      rcases hcmd with rfl | rfl | rfl <;> simp
    obtain ⟨hascii, hfit, _⟩ := pqCmd_argv_valid st.party.other cmd hcmd
    exact hexecL (pqInputs realPEParams st cmd extra coins stdin) st.party.other cmd coins Q rfl hcmd
      hascii hfit (pqInputs_dirs_loadable realPEParams st cmd extra coins stdin hd)
      (pqInputs_files_loadable hdom cmd hex_load hc_len stdin) hstdin_le
      (pqInputs_coins_entry realPEParams st cmd hflat coins stdin) hpre hq
  have hrc_lt (rc : BitVec 256) : (keyToBytes32 rc).length < 2 ^ 31 := by simp [keyToBytes32]
  have ht_lt (t : List.Vector (BitVec 8) initiateTapeLen) : t.toList.length < 2 ^ 31 := by
    rw [t.toList_length]; decide
  have hr_lt (r : List.Vector (BitVec 8) 64) : r.toList.length < 2 ^ 31 := by
    rw [r.toList_length]; decide
  have hrecv_over (st : PqParty) (hdom : PqxdhPartyInSpecDomain realPEParams st)
      (body : List (BitVec 8)) (rc : BitVec 256)
      (hlen : (wirePrekey :: body).length ≤ 2 ^ 32) (hgt : (wirePrekey :: body).length > stdinCapBytes)
      {Q : Outcome → Prop}
      (hq : Q (.exited 2 [] (filesOf (pqRecvInputs realPEParams st (wirePrekey :: body) rc).files))) :
      OutcomeOrExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf)
        (pqRecvInputs realPEParams st (wirePrekey :: body) rc) Q := by
    obtain ⟨hp, hev⟩ := cliExec_recvOverStdinCap (pops := pops) (sops := sops)
      initPhys initSlots hrmPhys hrmSlots hrmStack st (wirePrekey :: body) rc hgt
    exact hrun_pq st hdom (.recv (partyAddress st.party.other)) [] (keyToBytes32 rc)
      (wirePrekey :: body) (.inr (.inr rfl)) bundleFlat_nil nofun
      (hrc_lt rc) hlen hp (hev.symm ▸ hq)
  have hvalid_over (X : UnreachedPqxdhPrimitives) (st : PqParty)
      (hdom : PqxdhPartyInSpecDomain realPEParams st) (x : RecordExtras) (g : GhostState (List (BitVec 8)))
      (hs : st.session = some (x, g)) (body : List (BitVec 8)) (pm : PreKeySignalMessage)
      (m : PreKeyMessageFields) (rc : BitVec 256) (hblt : body.length < 2 ^ 32)
      (hparse : pksmParse body = some pm) (hpk : pkToE? pm = some m) (hnm : ¬ PqSessionMatches x g m) :
      let inp := pqRecvInputs realPEParams st (wirePrekey :: body) rc
      OutcomeOrExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) inp
        (fun o => if (wirePrekey :: body).length > stdinCapBytes then o = .exited 2 [] (filesOf inp.files)
          else OutcomeMatchesModelExceptPath realPEParams inp (sessionFile (partyAddress st.party.other))
              (pqRecvPrekeyModel X realPEParams { st with session := none } m rc) o ∧
            NoMatchSessionFilePure X realPEParams st x g m rc o) := by
    have hlen : (wirePrekey :: body).length ≤ 2 ^ 32 := by simp only [List.length_cons]; omega
    by_cases hgt : (wirePrekey :: body).length > stdinCapBytes
    · refine hrecv_over st hdom body rc hlen hgt ?_
      simp only [hgt, ↓reduceIte]
    · obtain ⟨hp, hom, hnm_f⟩ := cliExec_validOver hlawsL initPhys initSlots hrmPhys hrmSlots hrmStack X hdom hs
        rc (Nat.le_of_not_lt hgt) hparse hpk hnm
      refine hrun_pq st hdom (.recv (partyAddress st.party.other)) [] (keyToBytes32 rc)
        (wirePrekey :: body) (.inr (.inr rfl)) bundleFlat_nil nofun (hrc_lt rc) hlen hp ?_
      simp only [hgt, ↓reduceIte]; exact ⟨hom, hnm_f⟩
  have hcanon_over (X : UnreachedPqxdhPrimitives) (st : PqParty)
      (hdom : PqxdhPartyInSpecDomain realPEParams st) (x : RecordExtras) (g : GhostState (List (BitVec 8)))
      (hs : st.session = some (x, g)) (m : PreKeyMessageFields) (rc : BitVec 256)
      (hin : m.inner.length + 2048 < 2 ^ 32) (hnm : ¬ PqSessionMatches x g m) :
      let inp := pqRecvInputs realPEParams st (wirePrekey :: m.bytes) rc
      OutcomeOrExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) inp
        (fun o => if (wirePrekey :: m.bytes).length > stdinCapBytes then o = .exited 2 [] (filesOf inp.files)
          else OutcomeMatchesModelExceptPath realPEParams inp (sessionFile (partyAddress st.party.other))
              (pqRecvPrekeyModel X realPEParams { st with session := none } m rc) o ∧
            NoMatchSessionFilePure X realPEParams st x g m rc o) := by
    have hblt := canonical_bytes_length_le m hin
    have hlen : (wirePrekey :: m.bytes).length ≤ 2 ^ 32 := by simp only [List.length_cons]; omega
    by_cases hgt : (wirePrekey :: m.bytes).length > stdinCapBytes
    · refine hrecv_over st hdom m.bytes rc hlen hgt ?_
      simp only [hgt, ↓reduceIte]
    · obtain ⟨hcan_err, hcan_ok⟩ := pksmParse_canonical_bytes m (by omega)
      rcases htf : SignalMessage.tryFrom protoSignalCodec m.inner with e | inner
      · obtain ⟨hp, hev⟩ := cliExec_pksmParseNone (pops := pops) (sops := sops)
          initPhys initSlots hrmPhys hrmSlots hrmStack hdom m.bytes rc (Nat.le_of_not_lt hgt) (hcan_err e htf)
        have hmod_e : pqRecvPrekeyModel X realPEParams { st with session := none } m rc = some none := by
          unfold pqRecvPrekeyModel; rw [htf]
        refine hrun_pq st hdom (.recv (partyAddress st.party.other)) [] (keyToBytes32 rc)
          (wirePrekey :: m.bytes) (.inr (.inr rfl)) bundleFlat_nil nofun (hrc_lt rc) hlen hp ?_
        simp only [hgt, ↓reduceIte]; rw [hmod_e]
        exact ⟨by unfold OutcomeMatchesModelExceptPath pqxdhExpectedOutcome observe; exact hev,
          fun _ _ _ _ hm1 => by rw [hmod_e] at hm1; cases hm1⟩
      · obtain ⟨pm, hparse, hpk, _⟩ := hcan_ok inner htf
        exact hvalid_over X st hdom x g hs m.bytes pm m rc hblt hparse hpk hnm
  have hvalid_match (X : UnreachedPqxdhPrimitives) (st : PqParty)
      (hdom : PqxdhPartyInSpecDomain realPEParams st) (body : List (BitVec 8))
      (pm : PreKeySignalMessage) (m : PreKeyMessageFields) (rc : BitVec 256)
      (hblt : body.length < 2 ^ 32) (hparse : pksmParse body = some pm) (hpk : pkToE? pm = some m)
      (hm_all : ∀ x g, st.session = some (x, g) → PqSessionMatches x g m) :
      let inp := pqRecvInputs realPEParams st (wirePrekey :: body) rc
      OutcomeOrExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) inp
        (· = if (wirePrekey :: body).length > stdinCapBytes then .exited 2 [] (filesOf inp.files)
          else pqxdhExpectedOutcome realPEParams inp (pqRecvPrekeyModel X realPEParams st m rc)) := by
    have hlen : (wirePrekey :: body).length ≤ 2 ^ 32 := by simp only [List.length_cons]; omega
    by_cases hgt : (wirePrekey :: body).length > stdinCapBytes
    · refine hrecv_over st hdom body rc hlen hgt ?_
      simp only [hgt, ↓reduceIte]
    · obtain ⟨hp, hev⟩ := cliExec_validMatch hlawsL initPhys initSlots hrmPhys hrmSlots hrmStack X hdom rc
        (Nat.le_of_not_lt hgt) hparse hpk hm_all
      refine hrun_pq st hdom (.recv (partyAddress st.party.other)) [] (keyToBytes32 rc)
        (wirePrekey :: body) (.inr (.inr rfl)) bundleFlat_nil nofun (hrc_lt rc) hlen hp ?_
      simp only [hgt, ↓reduceIte]; exact hev
  have hinit_fraw (st : PqParty) (files : List (String × List (BitVec 8)))
      (t : List.Vector (BitVec 8) initiateTapeLen) (i : Inputs) {Q : Outcome → Prop}
      (heq : InputsEquivRaw i (pqInitInputsFRaw realPEParams st files t))
      (hvis : FilesVisibleRaw i.files) (hload : ∀ f ∈ i.files, LoadableFile f)
      (hflat_f : BundleFilesFlatRaw files)
      (hpre : cliExecPre (cliRunDom hops) (cliRunEval hops)
        (.init (partyAddress st.party.other) bundleDir)
        (initFsState (cliProcessInputs (pqInitInputsFRaw realPEParams st files t))).entries t.toList [])
      (hq : Q (cliExecEval (cliRunEval hops) (.init (partyAddress st.party.other) bundleDir)
        (initFsState (cliProcessInputs (pqInitInputsFRaw realPEParams st files t))) t.toList [])) :
      OutcomeOrExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) i Q := by
    have hvis_f := filesVisibleRaw_of_flat (flatTwoTierFiles_pqInputs realPEParams st
      (.init (partyAddress st.party.other) bundleDir) hflat_f t.toList [])
    have hfs_eq := initFsState_eq_of_inputsEquiv_of_visible heq hvis hvis_f
    obtain ⟨hargv, hdirs, hstdin, _⟩ := heq
    obtain ⟨hascii, hfit, _⟩ := pqCmd_argv_valid st.party.other
      (.init (partyAddress st.party.other) bundleDir) (.inl rfl)
    have hd_load : ∀ d ∈ i.dirs, LoadablePath d := by
      rw [hdirs]; exact pqInputs_dirs_loadable realPEParams st
        (.init (partyAddress st.party.other) bundleDir) files t.toList [] (by simp)
    have hstdin_nil : i.stdin = [] := hstdin
    refine hexecL i st.party.other (.init (partyAddress st.party.other) bundleDir) t.toList Q
      hargv (.inl rfl) (hargv ▸ hascii) (hargv ▸ hfit) hd_load hload (by rw [hstdin_nil]; simp)
      ?_ ?_ ?_
    · rw [hfs_eq]; exact pqInputs_coins_entry realPEParams st _ hflat_f t.toList []
    · rw [hfs_eq, hstdin_nil]; exact hpre
    · rw [hfs_eq, hstdin_nil]; exact hq
  refine {
    pqxdh_correct := fun X =>
      ⟨fun st hdom => ⟨?_, ?_, ?_, ?_, ?_⟩, fun st hdom x g hs m rc hin hnm => ?_,
        cliSpecPqxdhKeygen_of_for hkeygen, hdirEq hextFor X⟩
    rejects_malformed := hmal
    recvOverStdinCap := fun st hdom body rc hlt hgt =>
      hrecv_over st hdom body rc (Nat.le_of_lt hlt) hgt rfl
    canonicalNoMatch := fun X st hdom x g hs m rc hin hnm => hcanon_over X st hdom x g hs m rc hin hnm
    pksmParseNone := fun st hdom body rc hblt hnone => by
      have hlen : (wirePrekey :: body).length ≤ 2 ^ 32 := by simp only [List.length_cons]; omega
      by_cases hgt : (wirePrekey :: body).length > stdinCapBytes
      · refine hrecv_over st hdom body rc hlen hgt ?_
        simp only [hgt, ↓reduceIte]
      · obtain ⟨hp, hev⟩ := cliExec_pksmParseNone (pops := pops) (sops := sops)
          initPhys initSlots hrmPhys hrmSlots hrmStack hdom body rc (Nat.le_of_not_lt hgt) hnone
        refine hrun_pq st hdom (.recv (partyAddress st.party.other)) [] (keyToBytes32 rc)
          (wirePrekey :: body) (.inr (.inr rfl)) bundleFlat_nil nofun (hrc_lt rc) hlen hp ?_
        simp only [hgt, ↓reduceIte]; exact hev
    untypedReject := fun st hdom body pm rc hblt hparse huntyped hnm => by
      have hlen : (wirePrekey :: body).length ≤ 2 ^ 32 := by simp only [List.length_cons]; omega
      by_cases hgt : (wirePrekey :: body).length > stdinCapBytes
      · refine hrecv_over st hdom body rc hlen hgt ?_
        simp only [hgt, ↓reduceIte]
      · obtain ⟨hp, hev⟩ := cliExec_untypedReject hlawsL initPhys initSlots hrmPhys hrmSlots hrmStack hdom rc
          (Nat.le_of_not_lt hgt) hparse huntyped hnm
        refine hrun_pq st hdom (.recv (partyAddress st.party.other)) [] (keyToBytes32 rc)
          (wirePrekey :: body) (.inr (.inr rfl)) bundleFlat_nil nofun (hrc_lt rc) hlen hp ?_
        simp only [hgt, ↓reduceIte]; exact hev
    matchingPathB := fun st x g body pm rc hdom hs hblt hparse hmatch => by
      have hlen : (wirePrekey :: body).length ≤ 2 ^ 32 := by simp only [List.length_cons]; omega
      by_cases hgt : (wirePrekey :: body).length > stdinCapBytes
      · refine hrecv_over st hdom body rc hlen hgt ?_
        simp only [hgt, ↓reduceIte]
      · obtain ⟨hp, hev⟩ := cliExec_matchingPathB hlawsL initPhys initSlots hrmPhys hrmSlots hrmStack rc
          hdom hs (Nat.le_of_not_lt hgt) hparse hmatch
        refine hrun_pq st hdom (.recv (partyAddress st.party.other)) [] (keyToBytes32 rc)
          (wirePrekey :: body) (.inr (.inr rfl)) bundleFlat_nil nofun (hrc_lt rc) hlen hp ?_
        simp only [hgt, ↓reduceIte]; exact hev
    validMatch := fun X st hdom body pm m rc hblt hparse hpk _ hm_all =>
      hvalid_match X st hdom body pm m rc hblt hparse hpk hm_all
    validOver := fun X st hdom x g hs body pm m rc hblt hparse hpk _ hnm =>
      hvalid_over X st hdom x g hs body pm m rc hblt hparse hpk hnm
    initFiles := fun X st files b t i heq hvis hload hdom hs_none hflat_f hcap hparse => by
      obtain ⟨hp, hev⟩ := cliExec_initFiles hlawsL initPhys initSlots hrmPhys hrmSlots hrmStack X hdom hs_none
        hflat_f hcap hparse t
      refine hinit_fraw st files t i heq hvis hload hflat_f hp ?_; exact hev
    initOverFileCap := fun st files t i heq hvis hload hdom _ hflat_f hncap => by
      have hrd_n := readBundleData?_eq_none_of_not_withinCap (W := realPEParams) (st := st)
        (peer := partyAddress st.party.other) (coins := t.toList) (stdin := []) hflat_f hncap 1#8
      obtain ⟨hp, hev⟩ := cliExec_initNone (pops := pops) (sops := sops)
        initPhys initSlots hrmPhys hrmSlots hrmStack hdom hflat_f t hrd_n
      refine hinit_fraw st files t i heq hvis hload hflat_f hp ?_; exact hev
    initReject := fun st files t i heq hvis hload hdom _ hflat_f hparse_n => by
      have hrd_n := readBundleData?_eq_none_of_parse_none (W := realPEParams) (st := st)
        (peer := partyAddress st.party.other) (coins := t.toList) (stdin := []) hflat_f hparse_n 1#8
      obtain ⟨hp, hev⟩ := cliExec_initNone (pops := pops) (sops := sops)
        initPhys initSlots hrmPhys hrmSlots hrmStack hdom hflat_f t hrd_n
      refine hinit_fraw st files t i heq hvis hload hflat_f hp ?_; exact hev
    keygenFor := hkeygen
    extendedFor := hextFor
  }
  · intro b t hs_none
    obtain ⟨hcap, hparse⟩ := publicBundleOf_withinCap_and_parse b
    obtain ⟨hp, hev⟩ := cliExec_initFiles hlawsL initPhys initSlots hrmPhys hrmSlots hrmStack X hdom hs_none
      (bundleFilesFlat_publicBundle b) hcap hparse t
    refine hrun_pq st hdom (.init (partyAddress st.party.other) bundleDir)
      ((publicBundleOf b).files bundleDir) t.toList [] (.inl rfl)
      (bundleFilesFlat_publicBundle b) (publicBundle_files_loadable b) (ht_lt t) (by simp) hp ?_
    exact hev
  · intro m r hm_lt
    obtain ⟨hp, hev⟩ := cliExec_pqSend hlawsL initPhys initSlots hrmPhys hrmSlots hrmStack hdom m r hm_lt
    refine hrun_pq st hdom (.send (partyAddress st.party.other)) [] r.toList m
      (.inr (.inl rfl)) bundleFlat_nil nofun (hr_lt r) (Nat.le_of_lt hm_lt) hp ?_
    exact hev
  · intro c rc hc_lt
    have hlen : (wireWhisper :: c).length ≤ 2 ^ 32 := by simp only [List.length_cons]; omega
    by_cases hgt : (wireWhisper :: c).length > stdinCapBytes
    · obtain ⟨hp, hev⟩ := cliExec_recvOverStdinCap (pops := pops) (sops := sops)
        initPhys initSlots hrmPhys hrmSlots hrmStack st (wireWhisper :: c) rc hgt
      refine hrun_pq st hdom (.recv (partyAddress st.party.other)) [] (keyToBytes32 rc)
        (wireWhisper :: c) (.inr (.inr rfl)) bundleFlat_nil nofun (hrc_lt rc) hlen hp ?_
      simp only [hgt, ↓reduceIte]; exact hev
    · obtain ⟨hp, hev⟩ := cliExec_pqRecvWhisper hlawsL initPhys initSlots hrmPhys hrmSlots hrmStack hdom c rc
        (Nat.le_of_not_lt hgt)
      refine hrun_pq st hdom (.recv (partyAddress st.party.other)) [] (keyToBytes32 rc)
        (wireWhisper :: c) (.inr (.inr rfl)) bundleFlat_nil nofun (hrc_lt rc) hlen hp ?_
      simp only [hgt, ↓reduceIte]; exact hev
  · intro m rc hin hm_all
    have hblt := canonical_bytes_length_le m hin
    have hlen : (wirePrekey :: m.bytes).length ≤ 2 ^ 32 := by simp only [List.length_cons]; omega
    by_cases hgt : (wirePrekey :: m.bytes).length > stdinCapBytes
    · refine hrecv_over st hdom m.bytes rc hlen hgt ?_
      simp only [hgt, ↓reduceIte]
    · obtain ⟨hcan_err, hcan_ok⟩ := pksmParse_canonical_bytes m (by omega)
      rcases htf : SignalMessage.tryFrom protoSignalCodec m.inner with e | inner
      · obtain ⟨hp, hev⟩ := cliExec_pksmParseNone (pops := pops) (sops := sops)
          initPhys initSlots hrmPhys hrmSlots hrmStack hdom m.bytes rc (Nat.le_of_not_lt hgt) (hcan_err e htf)
        have hmod_e : pqRecvPrekeyModel X realPEParams st m rc = some none := by
          unfold pqRecvPrekeyModel; rw [htf]
        refine hrun_pq st hdom (.recv (partyAddress st.party.other)) [] (keyToBytes32 rc)
          (wirePrekey :: m.bytes) (.inr (.inr rfl)) bundleFlat_nil nofun (hrc_lt rc) hlen hp ?_
        simp only [hgt, ↓reduceIte]; rw [hmod_e]; unfold pqxdhExpectedOutcome observe; exact hev
      · obtain ⟨pm, hparse, hpk, _⟩ := hcan_ok inner htf
        exact hvalid_match X st hdom m.bytes pm m rc hblt hparse hpk hm_all
  · intro c rc hc_lt hn2 hn3
    by_cases hgt : c.length > stdinCapBytes
    · obtain ⟨hp, hev⟩ := cliExec_recvOverStdinCap (pops := pops) (sops := sops)
        initPhys initSlots hrmPhys hrmSlots hrmStack st c rc hgt
      refine hrun_pq st hdom (.recv (partyAddress st.party.other)) [] (keyToBytes32 rc) c
        (.inr (.inr rfl)) bundleFlat_nil nofun (hrc_lt rc) (Nat.le_of_lt hc_lt) hp ?_
      simp only [hgt, ↓reduceIte]; exact hev
    · obtain ⟨hp, hev⟩ := cliExec_pqRecvOther (pops := pops) (sops := sops)
        initPhys initSlots hrmPhys hrmSlots hrmStack hdom c rc (Nat.le_of_not_lt hgt) hn2 hn3
      refine hrun_pq st hdom (.recv (partyAddress st.party.other)) [] (keyToBytes32 rc) c
        (.inr (.inr rfl)) bundleFlat_nil nofun (hrc_lt rc) (Nat.le_of_lt hc_lt) hp ?_
      simp only [hgt, ↓reduceIte]; exact hev
  · rcases hcanon_over X st hdom x g hs m rc hin hnm with ⟨o, hrun_o, hpost⟩ | hexc
    · refine Or.inl ⟨o, hrun_o, ?_⟩
      by_cases hgt : (wirePrekey :: m.bytes).length > stdinCapBytes
      · simp only [hgt, ↓reduceIte] at hpost ⊢; exact hpost
      · simp only [hgt, ↓reduceIte] at hpost ⊢; exact hpost.1
    · exact Or.inr hexc

end LibsignalBinary.Proofs.Cli.MainBridge
