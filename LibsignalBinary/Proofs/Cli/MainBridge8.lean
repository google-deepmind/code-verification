/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.MainBridge6 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetEncrypt8a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.AddressParamDefs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.BundlePure
import LibsignalBinary.Proofs.SignalSession.SessionCap.PqSessionCap
import LibsignalBinary.Proofs.SpecLemmas.SignalSession.Run
import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
import LibsignalBinary.Proofs.Cli.ParseDefs

/-!
# CLI Pure `cliExecPre` / `cliExecEval` Helpers, `.gib2` Budgets, & Non-PreKey Clause Bridges (`Cli.MainBridge8`)

Defines `concreteHrmModelOps`, `defaultHrmModelOps`, `mainValidPhys_default_le`,
`mainValidSlots_default_le`, `cliExecPre`, `cliExecEval`, VFS/argv loadability lemmas on `pqInputs`,
and pure model-to-`cliExecEval` bridges for `initFiles`, `initNone`, `pqSend`, `recvOverStdinCap`,
`pqRecvWhisper`, `pqRecvOther`, `cliExec_prekey_of_hrm`, and `pksmParseNone` for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainBridge8

open Arm64
open Arm64.Process (ProcessInputs bytesOfString initFsState)
open Carbon (cStringOfBytes)
open CryptoGames (Party)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (Mut OutgoingTripleRatchet SessionState SignalMessage)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalTripleRatchetRepr (serviceIdParse uuidTryParse)
open CryptoVerification.LibsignalSpqrV1 (sendPanicsB sendPanicsPureB spqrDeps spqrHkdfWith spqrV1 toSpqrModel)
open CryptoVerification.E2E (PEParams PreKeyBundleFields UnreachedPqxdhPrimitives initiateTapeLen partyAddressName pqxdhSpqrSession wirePrekey wireWhisper)
open CryptoVerification.SignalSession (Address ArgvFitsInitialStack Cmd DirReadEquiv FsReadEquiv Inputs InputsFsValid LoadablePath Outcome OutcomeDirReadEquiv PqParty PqxdhPartyInSpecDomain PrintableAsciiArg PublicBundle baseKeysFile bundleDir cliProcessInputs coinsFile dirsFold fileCapBytes filesFold filesOf fsView fsView_initFsState isBaseKeysPath isPublicPath maxPlaintextBytes observe partyAddress pqInitModel pqInputs pqRecvInputs pqRecvWhisperModel pqSendInputs pqSendModel pqxdhExpectedOutcome publicBundleOf realCrypto realPEParams realPqxdhPrims stdinCapBytes stdioPaths)
open CryptoVerification.SignalSession.Cli.RunProofs.Pksm (pksmParse)
open LibsignalBinary.Proofs.SignalSession.SessionCap.PqSessionCap (reachPq_topStateTight)
open LibsignalBinary.Proofs.SignalSession.Cli.Parity (LoadableFile normalizePath_head_slash splitSlash_go_append_slash)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP IO_CALL_PHYS IO_CALL_SLOTS IO_STEP_PHYS IO_STEP_SLOTS STDIN_CAP)
open LibsignalBinary.Proofs.Cli.StoresDefs (DIR_GET_PHYS DIR_GET_SLOTS DirValidRead SpkFileBounded baseKeysSuffixBytes dirEffectivePath dirGetOpt dirLookup idKeyPairFileBytes identitiesDirBytes lastResortKyberDirBytes oneTimeKyberDirBytes oneTimePreKeysDirBytes regIdFileBytes sessionsDirBytes signedPreKeysDirBytes)
open LibsignalBinary.Proofs.Cli.ParseDefs (pathBytes)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliCallVal StoresState parseCliAddress parseDecimalU8Digits parseDeviceIdBytes)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (evalGetIdentityKeyPair evalGetKyberPreKey evalGetLocalRegId evalGetPreKey evalGetSignedPreKey evalLoadSession evalMarkKyberUsed evalPeerIdentity)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps coinsTapePad)
open LibsignalBinary.Proofs.Cli.HrmSpecs (CliHrmModelOps DirChanges HrmEval)
open LibsignalBinary.Proofs.Cli.RatchetDefs (ratchetDecSignalDom ratchetDecSignalEval ratchetEncDom ratchetEncEval ratchetEncFinish ratchetPhys ratchetSlots)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt8a (ratchetEncFullDom)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate0 (handshakeInitDom handshakeInitEval handshakeInitPhys handshakeInitSlots)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (handshakeDecPrekeyDom handshakeDecPrekeyEval handshakeDecPrekeyPhys handshakeDecPrekeySlots handshakeProcessPrekeyEval)
open LibsignalBinary.Proofs.Cli.MainExecDefs (COMMIT_PHYS COMMIT_SLOTS CommitDirValid CommitEntryValid CommitStoresValid coinsPathBytes commitDirChanges commitStoresEntries mainValidPhys mainValidSlots pubDirBytes)
open LibsignalBinary.Proofs.Cli.MainRunDefs (BundleAllValidRead BundleFileValidRead CLI_RUN_FIXED_PHYS CLI_RUN_FIXED_SLOTS addressFileBytes bundleReadFileOpt cliRunDom cliRunEval cliRunInitPhys cliRunInitSlots cliRunMsgSlots cliRunPhys cliRunRecvPhys cliRunSendPhys cliRunSlots idKeyFileBytes kpkFileBytes opkFileBytes readBundleData? resolveOwnAddress? spkFileBytes)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (PqxdhPartyInSpecDomainFor ValidAddressPair ValidCliAddress addrOfParty argv_valid_of_validCliAddress bytesOfString_validCliAddress_drop_37 bytesOfString_validCliAddress_take_36 findLastByte_validCliAddress parseDecimalU8Acc parseDecimalU8Acc_toString_device pqInitInputsFRawFor pqInitModelFor pqInputsFor pqRecvInputsFor pqRecvWhisperModelFor pqSendInputsFor pqSendModelFor pqxdhExpectedOutcomeFor serviceIdParse_isAciUuid_isSome)
open LibsignalBinary.Proofs.Cli.Spec (BundleFilesFlatRaw BundleReadWithinCap parseBundleDir pqInitInputsFRaw pqSessionOf)
open LibsignalBinary.Proofs.Cli.MainBridge1 (ValidComp cStringOfBytes_pathBytes cStringOfBytes_static filesFold_entries_of_flat normalizePath_single revLookup revLookup_append splitSlash_single validComp_storeDirs)
open LibsignalBinary.Proofs.Cli.MainBridge2 (bundleFilesFlat_publicBundle flatTwoTierFiles_pqInputs flatTwoTierFiles_pqInputsFor loadableFile_coins loadableFiles_encodeDir loadableFiles_encodeDirFor parseCliAddress_partyAddressText partyAddress_A_text partyAddress_B_text reachPqFor_topStateTight validComp_rootFiles)
open LibsignalBinary.Proofs.Cli.MainBridge2b (dirValidRead_pqInputs dirValidRead_pqInputsFor)
open LibsignalBinary.Proofs.Cli.MainBridge3 (bundleAllValidRead_pqInit bundleAllValidRead_pqInitFor readBundleData?_eq_some_of_parse_publicBundle readBundleData?_eq_some_of_parse_publicBundleFor)
open LibsignalBinary.Proofs.Cli.MainBridge3b (commit_peer_session_fsView commit_peer_session_fsView_for storesEval_pqInputs storesEval_pqInputsFor)
open LibsignalBinary.Proofs.Cli.MainBridge4 (sendPanicsB_eq_sendPanicsPureB send_fst_coinsTapePad_64)
open LibsignalBinary.Proofs.Cli.MainBridge5 (CliProtocolFullLaws CliProtocolFullLawsFor evalLoadSession_pqInputs evalLoadSession_pqInputsFor mut_exec_bind reachPqFor_spqr_send_some_or_panic reachPq_spqr_send_some_or_panic)
open LibsignalBinary.Proofs.Cli.MainBridge5b (ratchetDecSignal_bridge ratchetDecSignal_bridge_for ratchetEnc_bridge ratchetEnc_bridge_for reachPqFor_senderChainClamped)
open LibsignalBinary.Proofs.Protocol.BundlePure (reachPq_senderChainClamped)
open LibsignalBinary.Proofs.Cli.MainBridge6 (bundleFlat_nil handshakeInitDom_of_readBundleData? handshakeInitDom_of_readBundleData?_for handshakeInitiate_bridge handshakeInitiate_bridge_for nil_dirs_bundle)

/-! ## 1. `concreteHrmModelOps`, `.gib2` Whole-CLI Budget Bounds, & Pure `cliExecEval` -/

/-- Concrete `CliHrmModelOps` wiring `HandshakeInitiate0`, `HandshakeDecryptPrekey0`, and
`RatchetDefs` over `pops` and `sops`. -/
@[expose] noncomputable def concreteHrmModelOps (pops : CliProtocolModelOps)
    (sops : CliStoresSpqrOps) (initPhys initSlots : Nat)
    (hrmPhys hrmSlots : Nat → Nat) (hrmStack : Nat) :
    CliHrmModelOps where
  initDom := handshakeInitDom realCrypto.F realPqxdhPrims.K pops sops
  initEval := handshakeInitEval realCrypto.F realPqxdhPrims.K pops sops
  decPrekeyDom := handshakeDecPrekeyDom realCrypto.F realPqxdhPrims.K pops sops
  decPrekeyEval := handshakeDecPrekeyEval realCrypto.F realPqxdhPrims.K pops sops
  encDom := ratchetEncFullDom realCrypto.F realPqxdhPrims.K pops sops
  encEval := ratchetEncEval realCrypto.F realPqxdhPrims.K pops sops
  decSignalDom := ratchetDecSignalDom realCrypto.F realPqxdhPrims.K pops sops
  decSignalEval := ratchetDecSignalEval realCrypto.F realPqxdhPrims.K pops sops
  initPhys := initPhys
  initSlots := initSlots
  hrmPhys := hrmPhys
  hrmSlots := hrmSlots
  hrmStack := hrmStack

/-- Canonical `CliHrmModelOps` instantiating `initPhys`, `initSlots`, `hrmPhys`, and `hrmSlots`
to `HandshakeInitiate0`, `HandshakeDecryptPrekey0`, and `RatchetDefs` budgets. -/
@[expose] noncomputable def defaultHrmModelOps (pops : CliProtocolModelOps)
    (sops : CliStoresSpqrOps) (hrmStack : Nat) : CliHrmModelOps :=
  concreteHrmModelOps pops sops
    (handshakeInitPhys pops sops) (handshakeInitSlots pops sops)
    (fun n => Nat.max (handshakeDecPrekeyPhys pops sops n) (ratchetPhys pops sops n))
    (fun n => Nat.max (handshakeDecPrekeySlots pops sops n) (ratchetSlots pops sops n))
    hrmStack

private theorem nmax_le {a b c : Nat} (h1 : a ≤ c) (h2 : b ≤ c) : Nat.max a b ≤ c := by
  change max a b ≤ c; omega
private theorem nmax_mono {a1 a2 b1 b2 : Nat} (h1 : a1 ≤ a2) (h2 : b1 ≤ b2) :
    Nat.max a1 b1 ≤ Nat.max a2 b2 := by change max a1 b1 ≤ max a2 b2; omega
private theorem le_nmax_l (a b : Nat) : a ≤ Nat.max a b := by change a ≤ max a b; omega
private theorem le_nmax_r (a b : Nat) : b ≤ Nat.max a b := by change b ≤ max a b; omega

/-- Closed-form whole-CLI `.gib2` physical-memory bound (`≤ 2 ^ 30`) across all `stdinLen`. -/
theorem mainValidPhys_default_le (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (hrmStack otrMaxPhys : Nat)
    (hotr : ∀ n ≤ STDIN_CAP, sops.otrPhys n ≤ otrMaxPhys)
    (hbound :
      4 * IO_STEP_PHYS + 2 * IO_CALL_PHYS + COMMIT_PHYS +
        Nat.max
          (CLI_RUN_FIXED_PHYS + handshakeInitPhys pops sops)
          (DIR_GET_PHYS + 6 * 1200000 +
            Nat.max (STDIN_CAP + 65537) pops.tryFromPhys +
            Nat.max (handshakeDecPrekeyPhys pops sops STDIN_CAP)
              (48000000 + 6 * pops.callPhys +
                Nat.max otrMaxPhys
                  (pops.consumeMkPhys + pops.spqrRecvPhys + 7 * pops.callPhys + 5500000 + STDIN_CAP) +
                2 * sops.sessPollPhys + 2 * sops.pollPhys)) ≤ 2 ^ 30)
    (stdinLen : Nat) :
    mainValidPhys (cliRunPhys pops (defaultHrmModelOps pops sops hrmStack)) stdinLen ≤ 2 ^ 30 := by
  set rhs := Nat.max
    (CLI_RUN_FIXED_PHYS + handshakeInitPhys pops sops)
    (DIR_GET_PHYS + 6 * 1200000 +
      Nat.max (STDIN_CAP + 65537) pops.tryFromPhys +
      Nat.max (handshakeDecPrekeyPhys pops sops STDIN_CAP)
        (48000000 + 6 * pops.callPhys +
          Nat.max otrMaxPhys
            (pops.consumeMkPhys + pops.spqrRecvPhys + 7 * pops.callPhys + 5500000 + STDIN_CAP) +
          2 * sops.sessPollPhys + 2 * sops.pollPhys))
  have hk_hrm : ∀ m ≤ STDIN_CAP,
      Nat.max (handshakeDecPrekeyPhys pops sops m) (ratchetPhys pops sops m) ≤
        Nat.max (handshakeDecPrekeyPhys pops sops STDIN_CAP)
          (48000000 + 6 * pops.callPhys +
            Nat.max otrMaxPhys
              (pops.consumeMkPhys + pops.spqrRecvPhys + 7 * pops.callPhys + 5500000 + STDIN_CAP) +
            2 * sops.sessPollPhys + 2 * sops.pollPhys) := fun m hm =>
    nmax_mono
      (by
        unfold handshakeDecPrekeyPhys
        exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
          (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
            (Nat.max_le.mpr ⟨Nat.le_max_left _ _,
              Nat.le_trans (Nat.add_le_add_left hm _) (Nat.le_max_right _ _)⟩) _) _) _) _) _) _)
      (by
        unfold ratchetPhys
        exact Nat.add_le_add_right (Nat.add_le_add_right
          (Nat.add_le_add_left (nmax_mono (hotr m hm) (Nat.add_le_add_left hm _)) _) _) _)
  have hk_run : ∀ k ≤ STDIN_CAP,
      cliRunPhys pops (defaultHrmModelOps pops sops hrmStack) k ≤ rhs := by
    intro k hk
    unfold cliRunPhys cliRunInitPhys cliRunSendPhys cliRunRecvPhys defaultHrmModelOps concreteHrmModelOps
    dsimp only
    refine nmax_le (le_nmax_l _ _) (nmax_le ?_ ?_)
    · refine Nat.le_trans ?_ (le_nmax_r _ _)
      rw [Nat.add_assoc (DIR_GET_PHYS + 6 * 1200000) k 65537]
      exact Nat.add_le_add (Nat.add_le_add_left (Nat.le_trans (Nat.add_le_add_right hk 65537) (le_nmax_l _ _)) _) (hk_hrm k hk)
    · refine Nat.le_trans ?_ (le_nmax_r _ _)
      exact Nat.add_le_add (Nat.add_le_add_left (le_nmax_r _ _) _) (hk_hrm (k - 1) (Nat.le_trans (Nat.sub_le _ _) hk))
  have hmax := nmax_le (hk_run 0 (Nat.zero_le _)) (hk_run (Nat.min STDIN_CAP stdinLen) (Nat.min_le_left _ _))
  unfold mainValidPhys
  exact Nat.le_trans (by rw [Nat.add_right_comm _ _ COMMIT_PHYS]; exact Nat.add_le_add_left hmax _) hbound

/-- Closed-form whole-CLI `.gib2` VA-slot bound (`≤ 130,800`) across all `stdinLen`. -/
theorem mainValidSlots_default_le (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (hrmStack otrMaxSlots : Nat)
    (hotr : ∀ n ≤ STDIN_CAP, sops.otrSlots n ≤ otrMaxSlots)
    (hbound :
      4 * IO_STEP_SLOTS + 2 * IO_CALL_SLOTS + COMMIT_SLOTS +
        Nat.max
          (CLI_RUN_FIXED_SLOTS + handshakeInitSlots pops sops)
          (DIR_GET_SLOTS + 6 * 32 + pops.tryFromSlots +
            Nat.max (handshakeDecPrekeySlots pops sops 0)
              (18000 + 6 * pops.callSlots +
                Nat.max otrMaxSlots
                  (pops.consumeMkSlots + pops.spqrRecvSlots + 7 * pops.callSlots + 320) +
                2 * sops.sessPollSlots + 2 * sops.pollSlots)) ≤ 130800)
    (stdinLen : Nat) :
    mainValidSlots (cliRunSlots pops (defaultHrmModelOps pops sops hrmStack)) stdinLen ≤ 130800 := by
  set rhs := Nat.max
    (CLI_RUN_FIXED_SLOTS + handshakeInitSlots pops sops)
    (DIR_GET_SLOTS + 6 * 32 + pops.tryFromSlots +
      Nat.max (handshakeDecPrekeySlots pops sops 0)
        (18000 + 6 * pops.callSlots +
          Nat.max otrMaxSlots
            (pops.consumeMkSlots + pops.spqrRecvSlots + 7 * pops.callSlots + 320) +
          2 * sops.sessPollSlots + 2 * sops.pollSlots))
  have hk_hrm : ∀ m ≤ STDIN_CAP,
      Nat.max (handshakeDecPrekeySlots pops sops m) (ratchetSlots pops sops m) ≤
        Nat.max (handshakeDecPrekeySlots pops sops 0)
          (18000 + 6 * pops.callSlots +
            Nat.max otrMaxSlots
              (pops.consumeMkSlots + pops.spqrRecvSlots + 7 * pops.callSlots + 320) +
            2 * sops.sessPollSlots + 2 * sops.pollSlots) := fun m hm =>
    nmax_mono (Nat.le_refl _)
      (by
        unfold ratchetSlots
        exact Nat.add_le_add_right (Nat.add_le_add_right
          (Nat.add_le_add_left (nmax_mono (hotr m hm) (Nat.le_refl _)) _) _) _)
  have hk_run : ∀ k ≤ STDIN_CAP,
      cliRunSlots pops (defaultHrmModelOps pops sops hrmStack) k ≤ rhs := by
    intro k hk
    unfold cliRunSlots cliRunInitSlots cliRunMsgSlots defaultHrmModelOps concreteHrmModelOps
    dsimp only
    refine nmax_le (le_nmax_l _ _) (Nat.le_trans ?_ (le_nmax_r _ _))
    exact Nat.add_le_add_left (nmax_le (hk_hrm (k - 1) (Nat.le_trans (Nat.sub_le _ _) hk)) (hk_hrm k hk)) _
  have hmax := nmax_le (hk_run 0 (Nat.zero_le _)) (hk_run (Nat.min STDIN_CAP stdinLen) (Nat.min_le_left _ _))
  unfold mainValidSlots
  exact Nat.le_trans (by rw [Nat.add_right_comm _ _ COMMIT_SLOTS]; exact Nat.add_le_add_left hmax _) hbound

@[expose] def cmdAddrBytes : Cmd → List (BitVec 8)
  | .init peer _ | .send peer | .recv peer | .keygen peer _ => bytesOfString peer.text

@[expose] def cmdEffInput (cmd : Cmd) (origStdin : List (BitVec 8)) : List (BitVec 8) :=
  match cmd with | .init _ _ | .keygen _ _ => [] | .send _ | .recv _ => origStdin

@[expose] def cmdWithinStdinCap (cmd : Cmd) (origStdin : List (BitVec 8)) : Bool :=
  match cmd with | .init _ _ | .keygen _ _ => true | .send _ | .recv _ => decide (origStdin.length ≤ STDIN_CAP)

@[expose] def cmdIsSend : Cmd → Bool
  | .send _ => true | _ => false

@[expose] def cmdToCallVal (cmd : Cmd) (peerName : List (BitVec 8)) (peerDev : BitVec 8) :
    CliCallVal :=
  match cmd with
  | .init _ b => .init peerName peerDev (bytesOfString b)
  | .send _ => .send peerName peerDev
  | .recv _ => .recv peerName peerDev
  | .keygen _ n => .keygen peerName peerDev (BitVec.ofNat 32 n)

/-- Pure `cliMainSpec` run-domain & commit-validity obligation for `cmd`. -/
@[expose] def cliExecPre
    (rd : (FsPath → Option FsEntry) → CliCallVal → StoresState →
      List (BitVec 8) → List (BitVec 8) → Prop)
    (re : (FsPath → Option FsEntry) → CliCallVal → StoresState →
      List (BitVec 8) → List (BitVec 8) → HrmEval (StoresState × List (BitVec 8)))
    (cmd : Cmd) (entries : FsPath → Option FsEntry)
    (coins origStdin : List (BitVec 8)) : Prop :=
  ∀ peerName peerDev, parseCliAddress uuidTryParse (cmdAddrBytes cmd) = some (peerName, peerDev) →
    coins.length ≤ FILE_CAP → cmdWithinStdinCap cmd origStdin = true →
    ¬ (cmdIsSend cmd = true ∧ maxPlaintextBytes < origStdin.length) →
    rd entries (cmdToCallVal cmd peerName peerDev) {} (cmdEffInput cmd origStdin) coins ∧
    (∀ st' out,
      re entries (cmdToCallVal cmd peerName peerDev) {} (cmdEffInput cmd origStdin) coins =
        .ok (st', out) → CommitStoresValid entries st')

/-- Pure whole-CLI outcome evaluator matching `cliMainPost` on `ValidCliArgv`. -/
@[expose] def cliExecEval
    (re : (FsPath → Option FsEntry) → CliCallVal → StoresState →
      List (BitVec 8) → List (BitVec 8) → HrmEval (StoresState × List (BitVec 8)))
    (cmd : Cmd) (fs0 : FsState) (coins origStdin : List (BitVec 8)) : Outcome :=
  match parseCliAddress uuidTryParse (cmdAddrBytes cmd) with
  | none => .exited 2 [] (fsView fs0)
  | some (peerName, peerDev) =>
    if coins.length ≤ FILE_CAP ∧ cmdWithinStdinCap cmd origStdin = true then
      if cmdIsSend cmd = true ∧ maxPlaintextBytes < origStdin.length then
        .exited 1 [] (fsView fs0)
      else
        match re fs0.entries (cmdToCallVal cmd peerName peerDev) {} (cmdEffInput cmd origStdin) coins with
        | .panic => .aborted
        | .err => .exited 1 [] (fsView fs0)
        | .ok (st', out) =>
          .exited 0 out (fsView { fs0 with entries := commitStoresEntries fs0.entries st' })
    else .exited 2 [] (fsView fs0)

/-! ## 2. Command-Line, VFS Loadability, & `"coins"` Entry Bridges on `pqInputs` -/

theorem pqCmd_argv_valid (P : Party) (cmd : Cmd)
    (hc : cmd = .init (partyAddress P) bundleDir ∨ cmd = .send (partyAddress P) ∨ cmd = .recv (partyAddress P)) :
    (∀ a ∈ cmd.argv, PrintableAsciiArg a) ∧ ArgvFitsInitialStack cmd.argv ∧
    parseCliAddress uuidTryParse (cmdAddrBytes cmd) = some (bytesOfString (partyAddressName P), 1#8) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold PrintableAsciiArg; rcases hc with rfl | rfl | rfl <;> cases P <;> simp only [Cmd.argv, bundleDir, partyAddress_A_text, partyAddress_B_text] <;> decide
  · unfold ArgvFitsInitialStack; rcases hc with rfl | rfl | rfl <;> cases P <;> simp only [Cmd.argv, bundleDir, partyAddress_A_text, partyAddress_B_text] <;> decide
  · rcases hc with rfl | rfl | rfl <;> exact parseCliAddress_partyAddressText P

theorem pqInputs_dirs_loadable (W : PEParams) (st : PqParty) (cmd : Cmd)
    (extra : List (String × List (BitVec 8))) (coins stdin : List (BitVec 8))
    (hd : ∀ d ∈ (match cmd with | .init _ dir => [dir] | _ => []), d = bundleDir) :
    ∀ d ∈ (pqInputs W st cmd extra coins stdin).dirs, LoadablePath d := by
  intro d hmem; dsimp only [pqInputs] at hmem; rw [List.mem_append] at hmem; unfold LoadablePath
  rcases hmem with hp | hex; · revert d hp; decide
  · rw [hd d hex, bundleDir]; decide

theorem publicBundle_files_loadable (b : PreKeyBundleFields) :
    ∀ f ∈ (publicBundleOf b).files bundleDir, LoadableFile f := by
  intro f hf; have hlt := (bundleFilesFlat_publicBundle b f hf).2
  refine ⟨?_, by unfold MAX_LFS_FILESIZE; omega⟩
  unfold PublicBundle.files publicBundleOf bundleDir at hf; unfold LoadablePath
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with (rfl | rfl | rfl | rfl) | hf_opk <;> try (dsimp only; decide)
  cases hopk : b.opk with
  | none => simp [hopk] at hf_opk
  | some ik => rcases ik with ⟨_, _⟩; simp only [hopk, Option.map, List.mem_singleton] at hf_opk; subst hf_opk; dsimp only; decide

theorem pqInputs_files_loadable {st : PqParty} (hdom : PqxdhPartyInSpecDomain realPEParams st)
    (cmd : Cmd) {extra : List (String × List (BitVec 8))} (hex : ∀ f ∈ extra, LoadableFile f)
    {coins : List (BitVec 8)} (hc : coins.length < 2 ^ 31) (stdin : List (BitVec 8)) :
    ∀ f ∈ (pqInputs realPEParams st cmd extra coins stdin).files, LoadableFile f := by
  intro f hf; dsimp only [pqInputs] at hf; simp only [List.mem_append, List.mem_singleton] at hf
  rcases hf with (he | hx) | rfl
  · exact loadableFiles_encodeDir hdom f he
  · exact hex f hx
  · exact loadableFile_coins hc

private theorem initFsState_entries (i : ProcessInputs) :
    (initFsState i).entries = (filesFold i.files (dirsFold i.dirs {})).entries := rfl

theorem pqInputs_coins_entry (W : PEParams) (st : PqParty) (cmd : Cmd)
    {extra : List (String × List (BitVec 8))} (hex : BundleFilesFlatRaw extra)
    (coins stdin : List (BitVec 8)) :
    (initFsState (cliProcessInputs (pqInputs W st cmd extra coins stdin))).entries
      (normalizePath (cStringOfBytes coinsPathBytes)) = some (.file coins) := by
  have hflat := flatTwoTierFiles_pqInputs W st cmd hex coins stdin
  have hnorm_c : normalizePath (cStringOfBytes coinsPathBytes) = ["coins"] := by
    rw [cStringOfBytes_static.2.2.2.1]; exact normalizePath_single validComp_rootFiles.2.2.2
  have hfq : MainBridge1.IsFileQueryPath ["coins"] := by
    refine ⟨by simp, fun d hd he => ?_, fun _ he => by simp at he⟩
    rw [List.singleton_inj] at he; subst he
    simp only [MainBridge1.pqTopDirNames, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with h | h | h | h | h | h | h <;> exact absurd h (by decide)
  rw [hnorm_c, initFsState_entries]
  have hfiles_eq : (cliProcessInputs (pqInputs W st cmd extra coins stdin)).files =
      (pqInputs W st cmd extra coins stdin).files := rfl
  rw [hfiles_eq, (filesFold_entries_of_flat hflat _).2.1 ["coins"] hfq]
  have hrev : revLookup (pqInputs W st cmd extra coins stdin).files ["coins"] = some coins := by
    dsimp only [pqInputs]; rw [revLookup_append]
    have hc1 : revLookup [(coinsFile, coins)] ["coins"] = some coins := by
      unfold revLookup coinsFile; rw [normalizePath_single validComp_rootFiles.2.2.2]; simp; rfl
    rw [hc1]; rfl
  rw [hrev]

/-! ## 3. Clause-by-Clause `cliExecPre` & `cliExecEval` Equivalence Bridges -/

private theorem file_cap_val : FILE_CAP = 2097152 := rfl
private theorem stdin_cap_eq : STDIN_CAP = stdinCapBytes := rfl

theorem cliExec_initFiles {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLaws pops sops) (initPhys initSlots : Nat)
    (hrmPhys hrmSlots : Nat → Nat) (hrmStack : Nat)
    (X : UnreachedPqxdhPrimitives) {st : PqParty} (hdom : PqxdhPartyInSpecDomain realPEParams st)
    (hs_none : st.session = none) {files : List (String × List (BitVec 8))}
    (hflat_f : BundleFilesFlatRaw files) (hcap : BundleReadWithinCap (filesOf files) bundleDir)
    {b : PreKeyBundleFields} (hparse : parseBundleDir (filesOf files) bundleDir = some (publicBundleOf b))
    (t : List.Vector (BitVec 8) initiateTapeLen) :
    let hops := concreteHrmModelOps pops sops initPhys initSlots hrmPhys hrmSlots hrmStack
    let fRaw := pqInitInputsFRaw realPEParams st files t
    let fs0 := initFsState (cliProcessInputs fRaw)
    let cmd := Cmd.init (partyAddress st.party.other) bundleDir
    cliExecPre (cliRunDom hops) (cliRunEval hops) cmd fs0.entries t.toList [] ∧
    cliExecEval (cliRunEval hops) cmd fs0 t.toList [] =
      pqxdhExpectedOutcome realPEParams fRaw (pqInitModel X realPEParams st b t) := by
  intro hops fRaw fs0 cmd
  have hdvr := dirValidRead_pqInputs (W := realPEParams) (st := st) (cmd := cmd) (coins := t.toList) (stdin := []) (by simp [cmd]) hflat_f
  have hres_own := (storesEval_pqInputs hdom (cmd := cmd) (coins := t.toList) (stdin := []) (by simp [cmd]) hflat_f).1
  have hb_all := bundleAllValidRead_pqInit (W := realPEParams) (st := st) (peer := partyAddress st.party.other) (coins := t.toList) (stdin := []) hflat_f
  have hrd := readBundleData?_eq_some_of_parse_publicBundle (W := realPEParams) (st := st) (peer := partyAddress st.party.other) (coins := t.toList) (stdin := []) hflat_f hcap hparse 1#8
  have hinit_br := handshakeInitiate_bridge hlaws X hdom hs_none hflat_f b t
  have ht_cap : t.toList.length ≤ FILE_CAP := by rw [t.toList_length, file_cap_val]; decide
  have hadr := parseCliAddress_partyAddressText st.party.other
  have hdom_init := handshakeInitDom_of_readBundleData? hlaws hdom hs_none hflat_f t hrd
  dsimp only [fs0, fRaw, pqInitInputsFRaw, cmd] at hdvr hres_own hb_all hrd hinit_br ⊢
  constructor
  · intro pn pd hp _ _ _
    dsimp only [cmdAddrBytes] at hp; rw [hadr] at hp; injection hp with hp'; rcases Prod.mk.inj hp' with ⟨rfl, rfl⟩
    dsimp only [cmdToCallVal, cmdEffInput, cliRunDom, cliRunEval, hops, concreteHrmModelOps]; rw [hres_own, hrd]; dsimp only
    refine ⟨⟨hdvr.1 [] nofun, hb_all, fun bd hbd => ?_⟩, fun st' out hok => ?_⟩
    · injection hbd with hbd'; subst hbd'; exact hdom_init
    · rcases hpq : pqInitModel X realPEParams st b t with _ | (_ | ⟨st_m, out_m⟩) <;> rw [hpq] at hinit_br
      · rw [hinit_br] at hok; cases hok
      · rw [hinit_br] at hok; cases hok
      · obtain ⟨_, x, g, hev, _, hrec_le⟩ := hinit_br
        rw [hev] at hok; injection hok with h'; rcases Prod.mk.inj h' with ⟨rfl, _⟩
        exact (commit_peer_session_fsView (W := realPEParams) (st := st) (cmd := .init (partyAddress st.party.other) bundleDir) (coins := t.toList) (stdin := []) (by simp) hflat_f ⟨⟨b.idPub⟩⟩ x g hrec_le).1
  · unfold cliExecEval; dsimp only [cmdAddrBytes]; rw [hadr]
    simp only [ht_cap, cmdWithinStdinCap, and_self, ↓reduceIte, cmdIsSend, Bool.false_eq_true, false_and]
    dsimp only [cmdToCallVal, cmdEffInput, cliRunEval, hops, concreteHrmModelOps]; rw [hres_own, hrd]; dsimp only
    unfold pqxdhExpectedOutcome observe
    rcases hpq : pqInitModel X realPEParams st b t with _ | (_ | ⟨st_m, out_m⟩) <;> rw [hpq] at hinit_br
    · rw [hinit_br]; rfl
    · rw [hinit_br]; dsimp only [Option.map]; rw [fsView_initFsState]; rfl
    · obtain ⟨rfl, x, g, hev, rfl, hrec_le⟩ := hinit_br; rw [hev]; dsimp only [Option.map]
      rw [(commit_peer_session_fsView (W := realPEParams) (st := st) (cmd := .init (partyAddress st.party.other) bundleDir) (coins := t.toList) (stdin := []) (by simp) hflat_f ⟨⟨b.idPub⟩⟩ x g hrec_le).2]

theorem cliExec_initNone {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (initPhys initSlots : Nat) (hrmPhys hrmSlots : Nat → Nat) (hrmStack : Nat)
    {st : PqParty} (hdom : PqxdhPartyInSpecDomain realPEParams st)
    {files : List (String × List (BitVec 8))} (hflat_f : BundleFilesFlatRaw files)
    (t : List.Vector (BitVec 8) initiateTapeLen)
    (hrd_none : readBundleData?
      (initFsState (cliProcessInputs (pqInitInputsFRaw realPEParams st files t))).entries
      (bytesOfString bundleDir) 1#8 = none) :
    let hops := concreteHrmModelOps pops sops initPhys initSlots hrmPhys hrmSlots hrmStack
    let fRaw := pqInitInputsFRaw realPEParams st files t
    let fs0 := initFsState (cliProcessInputs fRaw)
    let cmd := Cmd.init (partyAddress st.party.other) bundleDir
    cliExecPre (cliRunDom hops) (cliRunEval hops) cmd fs0.entries t.toList [] ∧
    cliExecEval (cliRunEval hops) cmd fs0 t.toList [] = .exited 1 [] (filesOf fRaw.files) := by
  intro hops fRaw fs0 cmd
  have hdvr := dirValidRead_pqInputs (W := realPEParams) (st := st) (cmd := cmd)
    (coins := t.toList) (stdin := []) (by simp [cmd]) hflat_f
  have hres_own := (storesEval_pqInputs hdom (cmd := cmd) (coins := t.toList)
    (stdin := []) (by simp [cmd]) hflat_f).1
  have hb_all := bundleAllValidRead_pqInit (W := realPEParams) (st := st)
    (peer := partyAddress st.party.other) (coins := t.toList) (stdin := []) hflat_f
  have ht_cap : t.toList.length ≤ FILE_CAP := by rw [t.toList_length, file_cap_val]; decide
  have hadr := parseCliAddress_partyAddressText st.party.other
  dsimp only [fs0, fRaw, pqInitInputsFRaw, cmd] at hdvr hres_own hb_all hrd_none ⊢
  constructor
  · intro pn pd hp _ _ _
    dsimp only [cmdAddrBytes] at hp; rw [hadr] at hp
    injection hp with hp'; rcases Prod.mk.inj hp' with ⟨rfl, rfl⟩
    dsimp only [cmdToCallVal, cmdEffInput, cliRunDom, cliRunEval, hops, concreteHrmModelOps]
    rw [hres_own, hrd_none]; exact ⟨⟨hdvr.1 [] nofun, hb_all, nofun⟩, nofun⟩
  · unfold cliExecEval; dsimp only [cmdAddrBytes]; rw [hadr]
    simp only [ht_cap, cmdWithinStdinCap, and_self, ↓reduceIte, cmdIsSend, Bool.false_eq_true, false_and]
    dsimp only [cmdToCallVal, cmdEffInput, cliRunEval, hops, concreteHrmModelOps]
    rw [hres_own, hrd_none, fsView_initFsState]; rfl

private theorem otrFromSessionState_pqrState {s : SessionState (List (BitVec 8))}
    {otr : OutgoingTripleRatchet (List (BitVec 8))}
    (h : (Mut.exec OutgoingTripleRatchet.fromSessionState s).1 = .ok otr) :
    otr.pqrState = s.pqRatchetState := by
  rcases s with ⟨sv, lid, rid, rk, pc, _ | sc, rcs, ppk, pqs⟩; · nomatch h
  unfold OutgoingTripleRatchet.fromSessionState at h
  simp only [mut_exec_bind, show (get : Mut (SessionState _) _).exec _ = (.ok _, _) from rfl,
    show SessionState.takePqRatchetState.exec ⟨sv, lid, rid, rk, pc, some sc, rcs, ppk, pqs⟩ =
      (.ok pqs, ⟨sv, lid, rid, rk, pc, some sc, rcs, ppk, []⟩) from rfl] at h
  split at h
  · nomatch h
  · rcases rid with _ | rem <;> simp only at h
    · nomatch h
    · injection h with h'; rw [← h']

theorem cliExec_pqSend {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLaws pops sops) (initPhys initSlots : Nat)
    (hrmPhys hrmSlots : Nat → Nat) (hrmStack : Nat)
    {st : PqParty} (hdom : PqxdhPartyInSpecDomain realPEParams st)
    (m : List (BitVec 8)) (r : List.Vector (BitVec 8) 64) (_hm_lt : m.length < 2 ^ 32) :
    let hops := concreteHrmModelOps pops sops initPhys initSlots hrmPhys hrmSlots hrmStack
    let inp := pqSendInputs realPEParams st m r
    let fs0 := initFsState (cliProcessInputs inp)
    let cmd := Cmd.send (partyAddress st.party.other)
    cliExecPre (cliRunDom hops) (cliRunEval hops) cmd fs0.entries r.toList m ∧
    cliExecEval (cliRunEval hops) cmd fs0 r.toList m =
      if m.length > stdinCapBytes then .exited 2 [] (filesOf inp.files)
      else if m.length > maxPlaintextBytes then .exited 1 [] (filesOf inp.files)
      else pqxdhExpectedOutcome realPEParams inp (pqSendModel realPEParams st m r.toList) := by
  intro hops inp fs0 cmd
  have hr_cap : r.toList.length ≤ FILE_CAP := by rw [r.toList_length, file_cap_val]; decide
  have hadr := parseCliAddress_partyAddressText st.party.other
  by_cases hgt_in : m.length > stdinCapBytes
  · have hwin_f : cmdWithinStdinCap cmd m = false := by
      dsimp only [cmdWithinStdinCap, cmd]; rw [stdin_cap_eq]; exact decide_eq_false (by omega)
    refine ⟨fun _ _ _ _ hw _ => (by rw [hwin_f] at hw; cases hw), ?_⟩
    unfold cliExecEval; dsimp only [fs0, cmdAddrBytes, cmd] at hwin_f ⊢; rw [hadr]
    simp only [hwin_f, Bool.false_eq_true, and_false, ↓reduceIte, hgt_in, fsView_initFsState]; rfl
  · have hle_in_cap : m.length ≤ stdinCapBytes := Nat.le_of_not_lt hgt_in
    have hle_in : m.length ≤ STDIN_CAP := by rw [stdin_cap_eq]; exact hle_in_cap
    have hwin_t : cmdWithinStdinCap cmd m = true := by simp [cmdWithinStdinCap, cmd, hle_in]
    by_cases hgt_pt : m.length > maxPlaintextBytes
    · refine ⟨fun _ _ _ _ _ hn => absurd ⟨rfl, hgt_pt⟩ hn, ?_⟩
      unfold cliExecEval; dsimp only [fs0, cmdAddrBytes, cmd]; rw [hadr]
      have hw' : cmdWithinStdinCap (.send (partyAddress st.party.other)) m = true := hwin_t
      simp only [hr_cap, hw', and_self, ↓reduceIte, cmdIsSend, hgt_in,
        show maxPlaintextBytes < m.length from hgt_pt, fsView_initFsState]; rfl
    · have hn_gt : ¬ (maxPlaintextBytes < m.length) := hgt_pt
      have hdvr := dirValidRead_pqInputs (W := realPEParams) (st := st) (cmd := cmd)
        (coins := r.toList) (stdin := m) nil_dirs_bundle bundleFlat_nil
      have hres_own := (storesEval_pqInputs hdom (cmd := cmd) (coins := r.toList)
        (stdin := m) nil_dirs_bundle bundleFlat_nil).1
      obtain ⟨hdom_enc, hcm_len, henc_br⟩ := ratchetEnc_bridge hlaws hdom m r hle_in_cap
      dsimp only [fs0, inp, pqSendInputs, cmd] at hdvr hres_own hdom_enc hcm_len henc_br ⊢
      constructor
      · intro pn pd hp _ _ _
        dsimp only [cmdAddrBytes] at hp; rw [hadr] at hp
        injection hp with hp'; rcases Prod.mk.inj hp' with ⟨rfl, rfl⟩
        dsimp only [cmdToCallVal, cmdEffInput, cliRunDom, cliRunEval, hops, concreteHrmModelOps]
        rw [hres_own]; dsimp only
        refine ⟨⟨hdvr.1 [] nofun, ⟨hdom_enc, fun prev sd otr hls hotr => ?_⟩, hcm_len⟩, fun st' out hok => ?_⟩
        · have hload := evalLoadSession_pqInputs hlaws.toCliProtocolPureLaws hdom
            (cmd := .send (partyAddress st.party.other)) (coins := r.toList) (stdin := m) nil_dirs_bundle bundleFlat_nil
          rw [hload] at hls
          cases hs : st.session with
          | none => simp [hs] at hls
          | some xg =>
            rcases xg with ⟨x, g⟩; simp only [hs, Option.map, Option.some.injEq, Prod.mk.injEq] at hls
            rcases hls with ⟨_, rfl⟩
            obtain ⟨⟨g₀, hR, _, hsess⟩, _, _⟩ := hdom.1 x g hs
            rw [hlaws.otrExtract_ofSession x g (hsess ▸ reachPq_senderChainClamped hR)] at hotr
            have hpqr : otr.pqrState = g₀.session.pqRatchetState :=
              (otrFromSessionState_pqrState hotr).trans (congrArg SessionState.pqRatchetState hsess.symm)
            refine ⟨hlaws.otrPqrValid_topStateTight _ (hpqr ▸ reachPq_topStateTight hR), fun _ => ?_⟩
            have h64 : 64 ≤ r.toList.length := by simp [List.Vector.toList_length]
            by_cases hpan : sendPanicsB (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F) otr.pqrState (coinsTapePad r.toList) = true
            · exact Or.inl hpan
            · right; rw [Bool.not_eq_true] at hpan
              have hpan0 : (pqxdhSpqrSession realPEParams).sendPanics g₀.session.pqRatchetState r.toList = false := by
                rw [sendPanicsB_eq_sendPanicsPureB] at hpan; change sendPanicsPureB _ _ _ _ = false
                unfold sendPanicsPureB at hpan ⊢; rwa [← send_fst_coinsTapePad_64 _ _ _ _ h64, ← hpqr]
              have hsm := reachPq_spqr_send_some_or_panic hR h64 hpan0
              change ((toSpqrModel _ _).send _ _).isSome = true at hsm ⊢
              unfold toSpqrModel at hsm ⊢; dsimp only at hsm ⊢; rwa [send_fst_coinsTapePad_64 _ _ _ _ h64, hpqr]
        · rcases hpq : pqSendModel realPEParams st m r.toList with _ | (_ | ⟨st_m, wire⟩) <;>
            rw [hpq] at henc_br
          · rw [henc_br] at hok; cases hok
          · rw [henc_br] at hok; cases hok
          · obtain ⟨_, remIk, x, g', hev, _, _, hrec_le⟩ := henc_br
            rw [hev] at hok; injection hok with h'; rcases Prod.mk.inj h' with ⟨rfl, _⟩
            exact (commit_peer_session_fsView (W := realPEParams) (st := st)
              (cmd := .send (partyAddress st.party.other)) (coins := r.toList) (stdin := m)
              nil_dirs_bundle bundleFlat_nil remIk x g' hrec_le).1
      · unfold cliExecEval; dsimp only [cmdAddrBytes]; rw [hadr]
        have hw' : cmdWithinStdinCap (.send (partyAddress st.party.other)) m = true := hwin_t
        simp only [hr_cap, hw', and_self, ↓reduceIte, cmdIsSend, true_and, hn_gt, hgt_in]
        dsimp only [cmdToCallVal, cmdEffInput, cliRunEval, hops, concreteHrmModelOps]
        rw [hres_own]; dsimp only
        unfold pqxdhExpectedOutcome observe
        rcases hpq : pqSendModel realPEParams st m r.toList with _ | (_ | ⟨st_m, wire⟩) <;>
          rw [hpq] at henc_br
        · rw [henc_br]; rfl
        · rw [henc_br]; dsimp only [Option.map]; rw [fsView_initFsState]; rfl
        · obtain ⟨cm, remIk, x, g', hev, hwire, rfl, hrec_le⟩ := henc_br
          rw [hev]; dsimp only [Option.map]; rw [hwire]
          have hcom := (commit_peer_session_fsView (W := realPEParams) (st := st)
            (cmd := .send (partyAddress st.party.other)) (coins := r.toList) (stdin := m)
            nil_dirs_bundle bundleFlat_nil remIk x g' hrec_le).2
          rw [hcom]

theorem cliExec_recvOverStdinCap {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (initPhys initSlots : Nat) (hrmPhys hrmSlots : Nat → Nat) (hrmStack : Nat)
    (st : PqParty) (c : List (BitVec 8)) (rc : BitVec 256) (hgt : c.length > stdinCapBytes) :
    let hops := concreteHrmModelOps pops sops initPhys initSlots hrmPhys hrmSlots hrmStack
    let inp := pqRecvInputs realPEParams st c rc
    let fs0 := initFsState (cliProcessInputs inp)
    let cmd := Cmd.recv (partyAddress st.party.other)
    cliExecPre (cliRunDom hops) (cliRunEval hops) cmd fs0.entries (keyToBytes32 rc) c ∧
    cliExecEval (cliRunEval hops) cmd fs0 (keyToBytes32 rc) c = .exited 2 [] (filesOf inp.files) := by
  intro hops inp fs0 cmd
  have hwin_f : cmdWithinStdinCap cmd c = false := by
    dsimp only [cmdWithinStdinCap, cmd]; rw [stdin_cap_eq]; exact decide_eq_false (by omega)
  refine ⟨fun _ _ _ _ hw _ => (by rw [hwin_f] at hw; cases hw), ?_⟩
  unfold cliExecEval; dsimp only [fs0, cmdAddrBytes, cmd] at hwin_f ⊢
  rw [parseCliAddress_partyAddressText st.party.other]
  simp only [hwin_f, Bool.false_eq_true, and_false, ↓reduceIte, fsView_initFsState]; rfl

private theorem cliRun_recv_2 (hops : CliHrmModelOps) (entries : FsPath → Option FsEntry)
    (rName lName : List (BitVec 8)) (rDev lDev : BitVec 8) (body tape : List (BitVec 8))
    (hres : MainRunDefs.resolveOwnAddress? entries [] = some (lName, lDev)) :
    cliRunDom hops entries (.recv rName rDev) {} (2#8 :: body) tape =
      (StoresDefs.DirValidRead entries [] [] MainRunDefs.addressFileBytes ∧
        ∀ sm, SignalMessage.tryFrom protoSignalCodec body = .ok sm →
          hops.decSignalDom entries sm rName rDev lName lDev [] [] [] tape) ∧
    cliRunEval hops entries (.recv rName rDev) {} (2#8 :: body) tape =
      (match SignalMessage.tryFrom protoSignalCodec body with
       | .error _ => .err
       | .ok sm =>
         match hops.decSignalEval entries sm rName rDev lName lDev [] [] [] tape with
         | .panic => .panic | .err => .err
         | .ok (pt, c1, c2, c3) =>
           .ok ({ identityOwn := c1, identityPeers := c2, sessions := c3 }, pt)) := by
  unfold cliRunDom cliRunEval; rw [hres]; exact ⟨rfl, rfl⟩

private theorem cliRun_recv_3 (hops : CliHrmModelOps) (entries : FsPath → Option FsEntry)
    (rName lName : List (BitVec 8)) (rDev lDev : BitVec 8) (body tape : List (BitVec 8))
    (hres : MainRunDefs.resolveOwnAddress? entries [] = some (lName, lDev)) :
    cliRunDom hops entries (.recv rName rDev) {} (3#8 :: body) tape =
      (StoresDefs.DirValidRead entries [] [] MainRunDefs.addressFileBytes ∧
        ∀ pm, pksmParse body = some pm →
          hops.decPrekeyDom entries pm rName rDev lName lDev [] [] [] [] [] [] [] tape) ∧
    cliRunEval hops entries (.recv rName rDev) {} (3#8 :: body) tape =
      (match pksmParse body with
       | none => .err
       | some pm =>
         match hops.decPrekeyEval entries pm rName rDev lName lDev [] [] [] [] [] [] [] tape with
         | .panic => .panic | .err => .err
         | .ok (pt, c1, c2, c3, c4, c5, c6) =>
           .ok ({ identityOwn := c1, identityPeers := c2, kyberOneTime := c3,
                  kyberLastResort := c4, oneTime := c5, sessions := c6 }, pt)) := by
  unfold cliRunDom cliRunEval; rw [hres]; exact ⟨rfl, rfl⟩

private theorem cliRun_recv_other (hops : CliHrmModelOps) (entries : FsPath → Option FsEntry)
    (rName lName : List (BitVec 8)) (rDev lDev : BitVec 8) (c tape : List (BitVec 8))
    (hdvr : StoresDefs.DirValidRead entries [] [] MainRunDefs.addressFileBytes)
    (hres : MainRunDefs.resolveOwnAddress? entries [] = some (lName, lDev))
    (hn2 : c.head? ≠ some 2#8) (hn3 : c.head? ≠ some 3#8) :
    cliRunDom hops entries (.recv rName rDev) {} c tape ∧
    cliRunEval hops entries (.recv rName rDev) {} c tape = .err := by
  unfold cliRunDom cliRunEval; rw [hres]; dsimp only
  refine ⟨⟨hdvr, ?_⟩, ?_⟩
  · split <;> [exact absurd rfl hn2; exact absurd rfl hn3; exact trivial]
  · split <;> [exact absurd rfl hn2; exact absurd rfl hn3; rfl]

theorem cliExec_pqRecvWhisper {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLaws pops sops)
    (initPhys initSlots : Nat) (hrmPhys hrmSlots : Nat → Nat) (hrmStack : Nat)
    {st : PqParty} (hdom : PqxdhPartyInSpecDomain realPEParams st)
    (body : List (BitVec 8)) (rc : BitVec 256) (hcap : (wireWhisper :: body).length ≤ stdinCapBytes) :
    let hops := concreteHrmModelOps pops sops initPhys initSlots hrmPhys hrmSlots hrmStack
    let inp := pqRecvInputs realPEParams st (wireWhisper :: body) rc
    let fs0 := initFsState (cliProcessInputs inp)
    let cmd := Cmd.recv (partyAddress st.party.other)
    cliExecPre (cliRunDom hops) (cliRunEval hops) cmd fs0.entries (keyToBytes32 rc) (wireWhisper :: body) ∧
    cliExecEval (cliRunEval hops) cmd fs0 (keyToBytes32 rc) (wireWhisper :: body) =
      pqxdhExpectedOutcome realPEParams inp (pqRecvWhisperModel realPEParams st body rc) := by
  intro hops inp fs0 cmd
  have hrc_cap : (keyToBytes32 rc).length ≤ FILE_CAP := by simp [keyToBytes32, file_cap_val]
  have hwin_t : cmdWithinStdinCap cmd (wireWhisper :: body) = true := by
    dsimp only [cmdWithinStdinCap, cmd]; rw [stdin_cap_eq]; exact decide_eq_true hcap
  have hbody_le : body.length ≤ stdinCapBytes := by simp only [List.length_cons] at hcap; omega
  have hadr := parseCliAddress_partyAddressText st.party.other
  have hdvr := dirValidRead_pqInputs (W := realPEParams) (st := st) (cmd := cmd)
    (coins := keyToBytes32 rc) (stdin := wireWhisper :: body) nil_dirs_bundle bundleFlat_nil
  have hres_own := (storesEval_pqInputs hdom (cmd := cmd) (coins := keyToBytes32 rc)
    (stdin := wireWhisper :: body) nil_dirs_bundle bundleFlat_nil).1
  dsimp only [fs0, inp, pqRecvInputs, cmd, wireWhisper] at hwin_t hdvr hres_own ⊢
  obtain ⟨hdom2, hev2⟩ := cliRun_recv_2 hops _ (bytesOfString (partyAddressName st.party.other))
    (bytesOfString (partyAddressName st.party)) 1#8 1#8 body (keyToBytes32 rc) hres_own
  constructor
  · intro pn pd hp _ _ _
    dsimp only [cmdAddrBytes] at hp; rw [hadr] at hp
    injection hp with hp'; rcases Prod.mk.inj hp' with ⟨rfl, rfl⟩
    dsimp only [cmdToCallVal, cmdEffInput, wireWhisper]
    rw [hdom2, hev2]; dsimp only [hops, concreteHrmModelOps]
    refine ⟨⟨hdvr.1 [] nofun, fun sm htf => (ratchetDecSignal_bridge hlaws hdom rc hbody_le htf).1⟩,
      fun st' out hok => ?_⟩
    rcases htf : SignalMessage.tryFrom protoSignalCodec body with _ | sm <;> rw [htf] at hok
    · cases hok
    · dsimp only at hok
      have hbr := (ratchetDecSignal_bridge hlaws hdom rc hbody_le htf).2
      dsimp only [pqRecvInputs, wireWhisper] at hbr
      rcases hpq : pqRecvWhisperModel realPEParams st body rc with _ | (_ | ⟨st_m, pt⟩) <;>
        rw [hpq] at hbr
      · rw [hbr] at hok; cases hok
      · rw [hbr] at hok; cases hok
      · obtain ⟨remIk, x, g', hev, _, hrec_le⟩ := hbr
        rw [hev] at hok; injection hok with h'; rcases Prod.mk.inj h' with ⟨rfl, _⟩
        exact (commit_peer_session_fsView (W := realPEParams) (st := st)
          (cmd := .recv (partyAddress st.party.other)) (coins := keyToBytes32 rc)
          (stdin := 2#8 :: body) nil_dirs_bundle bundleFlat_nil remIk x g' hrec_le).1
  · unfold cliExecEval; dsimp only [cmdAddrBytes]; rw [hadr]
    simp only [hrc_cap, hwin_t, and_self, ↓reduceIte, cmdIsSend, Bool.false_eq_true, false_and]
    dsimp only [cmdToCallVal, cmdEffInput]; rw [hev2]; dsimp only [hops, concreteHrmModelOps]
    rcases htf : SignalMessage.tryFrom protoSignalCodec body with _ | sm
    · have hmod_err : pqRecvWhisperModel realPEParams st body rc = some none := by
        unfold pqRecvWhisperModel; cases st.session <;> simp [htf]
      rw [hmod_err]; unfold pqxdhExpectedOutcome observe; dsimp only [Option.map]
      rw [fsView_initFsState]; rfl
    · dsimp only
      have hbr := (ratchetDecSignal_bridge hlaws hdom rc hbody_le htf).2
      dsimp only [pqRecvInputs, wireWhisper] at hbr
      unfold pqxdhExpectedOutcome observe
      rcases hpq : pqRecvWhisperModel realPEParams st body rc with _ | (_ | ⟨st_m, pt⟩) <;>
        rw [hpq] at hbr
      · rw [hbr]; rfl
      · rw [hbr]; dsimp only [Option.map]; rw [fsView_initFsState]; rfl
      · obtain ⟨remIk, x, g', hev, rfl, hrec_le⟩ := hbr
        rw [hev]; dsimp only [Option.map]
        have hcom := (commit_peer_session_fsView (W := realPEParams) (st := st)
          (cmd := .recv (partyAddress st.party.other)) (coins := keyToBytes32 rc)
          (stdin := 2#8 :: body) nil_dirs_bundle bundleFlat_nil remIk x g' hrec_le).2
        rw [hcom]

theorem cliExec_pqRecvOther {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (initPhys initSlots : Nat) (hrmPhys hrmSlots : Nat → Nat) (hrmStack : Nat)
    {st : PqParty} (hdom : PqxdhPartyInSpecDomain realPEParams st)
    (c : List (BitVec 8)) (rc : BitVec 256) (hcap : c.length ≤ stdinCapBytes)
    (hn2 : c.head? ≠ some wireWhisper) (hn3 : c.head? ≠ some wirePrekey) :
    let hops := concreteHrmModelOps pops sops initPhys initSlots hrmPhys hrmSlots hrmStack
    let inp := pqRecvInputs realPEParams st c rc
    let fs0 := initFsState (cliProcessInputs inp)
    let cmd := Cmd.recv (partyAddress st.party.other)
    cliExecPre (cliRunDom hops) (cliRunEval hops) cmd fs0.entries (keyToBytes32 rc) c ∧
    cliExecEval (cliRunEval hops) cmd fs0 (keyToBytes32 rc) c = .exited 1 [] (filesOf inp.files) := by
  intro hops inp fs0 cmd
  have hrc_cap : (keyToBytes32 rc).length ≤ FILE_CAP := by simp [keyToBytes32, file_cap_val]
  have hwin_t : cmdWithinStdinCap cmd c = true := by
    dsimp only [cmdWithinStdinCap, cmd]; rw [stdin_cap_eq]; exact decide_eq_true hcap
  have hadr := parseCliAddress_partyAddressText st.party.other
  have hdvr := dirValidRead_pqInputs (W := realPEParams) (st := st) (cmd := cmd)
    (coins := keyToBytes32 rc) (stdin := c) nil_dirs_bundle bundleFlat_nil
  have hres_own := (storesEval_pqInputs hdom (cmd := cmd) (coins := keyToBytes32 rc)
    (stdin := c) nil_dirs_bundle bundleFlat_nil).1
  dsimp only [fs0, inp, pqRecvInputs, cmd] at hwin_t hdvr hres_own ⊢
  obtain ⟨hdom_o, hev_o⟩ := cliRun_recv_other hops _ (bytesOfString (partyAddressName st.party.other))
    (bytesOfString (partyAddressName st.party)) 1#8 1#8 c (keyToBytes32 rc) (hdvr.1 [] nofun) hres_own hn2 hn3
  constructor
  · intro pn pd hp _ _ _
    dsimp only [cmdAddrBytes] at hp; rw [hadr] at hp
    injection hp with hp'; rcases Prod.mk.inj hp' with ⟨rfl, rfl⟩
    dsimp only [cmdToCallVal, cmdEffInput]; rw [hev_o]; exact ⟨hdom_o, nofun⟩
  · unfold cliExecEval; dsimp only [cmdAddrBytes]; rw [hadr]
    simp only [hrc_cap, hwin_t, and_self, ↓reduceIte, cmdIsSend, Bool.false_eq_true, false_and]
    dsimp only [cmdToCallVal, cmdEffInput]; rw [hev_o, fsView_initFsState]; rfl

theorem cliExec_prekey_of_hrm {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (initPhys initSlots : Nat) (hrmPhys hrmSlots : Nat → Nat) (hrmStack : Nat)
    {st : PqParty} (hdom : PqxdhPartyInSpecDomain realPEParams st)
    {body : List (BitVec 8)} {pm : PreKeySignalMessage} (rc : BitVec 256)
    (hcap : (wirePrekey :: body).length ≤ stdinCapBytes) (hparse : pksmParse body = some pm)
    (hdom_pk : handshakeDecPrekeyDom realCrypto.F realPqxdhPrims.K pops sops
      (initFsState (cliProcessInputs (pqRecvInputs realPEParams st (wirePrekey :: body) rc))).entries
      pm (bytesOfString (partyAddressName st.party.other)) 1#8
      (bytesOfString (partyAddressName st.party)) 1#8 [] [] [] [] [] [] [] (keyToBytes32 rc)) :
    let hops := concreteHrmModelOps pops sops initPhys initSlots hrmPhys hrmSlots hrmStack
    let inp := pqRecvInputs realPEParams st (wirePrekey :: body) rc
    let fs0 := initFsState (cliProcessInputs inp)
    let cmd := Cmd.recv (partyAddress st.party.other)
    let evalRes := handshakeDecPrekeyEval realCrypto.F realPqxdhPrims.K pops sops fs0.entries pm
      (bytesOfString (partyAddressName st.party.other)) 1#8 (bytesOfString (partyAddressName st.party)) 1#8 [] [] [] [] [] [] [] (keyToBytes32 rc)
    (∀ st' out, (match evalRes with
       | .panic => HrmEval.panic | .err => .err
       | .ok (pt, c1, c2, c3, c4, c5, c6) =>
         .ok (({ identityOwn := c1, identityPeers := c2, kyberOneTime := c3, kyberLastResort := c4, oneTime := c5, sessions := c6 } : StoresState), pt)) = .ok (st', out) →
      CommitStoresValid fs0.entries st') →
    cliExecPre (cliRunDom hops) (cliRunEval hops) cmd fs0.entries (keyToBytes32 rc) (wirePrekey :: body) ∧
    cliExecEval (cliRunEval hops) cmd fs0 (keyToBytes32 rc) (wirePrekey :: body) =
      match evalRes with
      | .panic => .aborted | .err => .exited 1 [] (filesOf inp.files)
      | .ok (pt, c1, c2, c3, c4, c5, c6) =>
        .exited 0 pt (fsView { fs0 with entries := (commitStoresEntries fs0.entries
          { identityOwn := c1, identityPeers := c2, kyberOneTime := c3, kyberLastResort := c4, oneTime := c5, sessions := c6 }) }) := by
  intro hops inp fs0 cmd evalRes hcom_ok
  have hrc_cap : (keyToBytes32 rc).length ≤ FILE_CAP := by simp [keyToBytes32, file_cap_val]
  have hwin_t : cmdWithinStdinCap cmd (wirePrekey :: body) = true := by
    dsimp only [cmdWithinStdinCap, cmd]; rw [stdin_cap_eq]; exact decide_eq_true hcap
  have hadr := parseCliAddress_partyAddressText st.party.other
  have hdvr := dirValidRead_pqInputs (W := realPEParams) (st := st) (cmd := cmd) (coins := keyToBytes32 rc) (stdin := wirePrekey :: body) nil_dirs_bundle bundleFlat_nil
  have hres_own := (storesEval_pqInputs hdom (cmd := cmd) (coins := keyToBytes32 rc) (stdin := wirePrekey :: body) nil_dirs_bundle bundleFlat_nil).1
  dsimp only [fs0, inp, pqRecvInputs, cmd, wirePrekey, evalRes] at hwin_t hdvr hres_own hdom_pk hcom_ok ⊢
  obtain ⟨hdom3, hev3⟩ := cliRun_recv_3 hops _ (bytesOfString (partyAddressName st.party.other)) (bytesOfString (partyAddressName st.party)) 1#8 1#8 body (keyToBytes32 rc) hres_own
  constructor
  · intro pn pd hp _ _ _
    dsimp only [cmdAddrBytes] at hp; rw [hadr] at hp; injection hp with hp'; rcases Prod.mk.inj hp' with ⟨rfl, rfl⟩
    dsimp only [cmdToCallVal, cmdEffInput]; rw [hdom3, hev3, hparse]; dsimp only [hops, concreteHrmModelOps]
    exact ⟨⟨hdvr.1 [] nofun, fun pm' hpm' => Option.some.inj hpm' ▸ hdom_pk⟩, hcom_ok⟩
  · unfold cliExecEval; dsimp only [cmdAddrBytes]; rw [hadr]
    simp only [hrc_cap, hwin_t, and_self, ↓reduceIte, cmdIsSend, Bool.false_eq_true, false_and]
    dsimp only [cmdToCallVal, cmdEffInput]; rw [hev3, hparse]; dsimp only [hops, concreteHrmModelOps]
    rcases handshakeDecPrekeyEval realCrypto.F realPqxdhPrims.K pops sops
        (initFsState (cliProcessInputs (pqInputs realPEParams st (.recv (partyAddress st.party.other)) [] (keyToBytes32 rc) (3#8 :: body)))).entries
        pm (bytesOfString (partyAddressName st.party.other)) 1#8 (bytesOfString (partyAddressName st.party)) 1#8 [] [] [] [] [] [] [] (keyToBytes32 rc) with
      _ | _ | ⟨_, _, _, _, _, _, _⟩ <;> [rfl; (rw [fsView_initFsState]; rfl); rfl]

theorem cliExec_pksmParseNone {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (initPhys initSlots : Nat) (hrmPhys hrmSlots : Nat → Nat) (hrmStack : Nat)
    {st : PqParty} (hdom : PqxdhPartyInSpecDomain realPEParams st)
    (body : List (BitVec 8)) (rc : BitVec 256) (hcap : (wirePrekey :: body).length ≤ stdinCapBytes)
    (hnone : pksmParse body = none) :
    let hops := concreteHrmModelOps pops sops initPhys initSlots hrmPhys hrmSlots hrmStack
    let inp := pqRecvInputs realPEParams st (wirePrekey :: body) rc
    let fs0 := initFsState (cliProcessInputs inp)
    let cmd := Cmd.recv (partyAddress st.party.other)
    cliExecPre (cliRunDom hops) (cliRunEval hops) cmd fs0.entries (keyToBytes32 rc) (wirePrekey :: body) ∧
    cliExecEval (cliRunEval hops) cmd fs0 (keyToBytes32 rc) (wirePrekey :: body) =
      .exited 1 [] (filesOf inp.files) := by
  intro hops inp fs0 cmd
  have hrc_cap : (keyToBytes32 rc).length ≤ FILE_CAP := by simp [keyToBytes32, file_cap_val]
  have hwin_t : cmdWithinStdinCap cmd (wirePrekey :: body) = true := by
    dsimp only [cmdWithinStdinCap, cmd]; rw [stdin_cap_eq]; exact decide_eq_true hcap
  have hadr := parseCliAddress_partyAddressText st.party.other
  have hdvr := dirValidRead_pqInputs (W := realPEParams) (st := st) (cmd := cmd)
    (coins := keyToBytes32 rc) (stdin := wirePrekey :: body) nil_dirs_bundle bundleFlat_nil
  have hres_own := (storesEval_pqInputs hdom (cmd := cmd) (coins := keyToBytes32 rc)
    (stdin := wirePrekey :: body) nil_dirs_bundle bundleFlat_nil).1
  dsimp only [fs0, inp, pqRecvInputs, cmd, wirePrekey] at hwin_t hdvr hres_own ⊢
  obtain ⟨hdom3, hev3⟩ := cliRun_recv_3 hops _ (bytesOfString (partyAddressName st.party.other))
    (bytesOfString (partyAddressName st.party)) 1#8 1#8 body (keyToBytes32 rc) hres_own
  constructor
  · intro pn pd hp _ _ _
    dsimp only [cmdAddrBytes] at hp; rw [hadr] at hp
    injection hp with hp'; rcases Prod.mk.inj hp' with ⟨rfl, rfl⟩
    dsimp only [cmdToCallVal, cmdEffInput]; rw [hdom3, hev3, hnone]
    exact ⟨⟨hdvr.1 [] nofun, nofun⟩, nofun⟩
  · unfold cliExecEval; dsimp only [cmdAddrBytes]; rw [hadr]
    simp only [hrc_cap, hwin_t, and_self, ↓reduceIte, cmdIsSend, Bool.false_eq_true, false_and]
    dsimp only [cmdToCallVal, cmdEffInput]; rw [hev3, hnone, fsView_initFsState]; rfl

theorem stores_rebuild_eq (s : StoresState)
    (hs0 : s.signed = [] ∧ s.pubDir = []) :
    ({ identityOwn := s.identityOwn, identityPeers := s.identityPeers,
       kyberOneTime := s.kyberOneTime, kyberLastResort := s.kyberLastResort,
       oneTime := s.oneTime, sessions := s.sessions } : StoresState) = s := by
  cases s; dsimp only at hs0 ⊢; rw [hs0.1, hs0.2]

/-! ## 4. Address-Parametric Argv/Loadability & Plan-3 `FsReadEquiv` Transfer Engine -/

theorem inputsFsValid_iff_loadable (i : Inputs) :
    InputsFsValid i ↔ (∀ d ∈ i.dirs, LoadablePath d) ∧ (∀ f ∈ i.files, LoadableFile f) := by
  unfold InputsFsValid LoadablePath LoadableFile
  simp only [List.any_eq_false, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    not_or, Bool.not_eq_true, not_not]
  constructor
  · rintro ⟨hd, hf⟩
    exact ⟨hd, fun f hm => ⟨(hf f hm).1, (hf f hm).2⟩⟩
  · rintro ⟨hd, hf⟩
    exact ⟨hd, fun f hm => ⟨(hf f hm).1, (hf f hm).2⟩⟩

private theorem parseDecimalU8Digits_eq_acc (acc : Nat) (bs : List (BitVec 8)) :
    parseDecimalU8Digits acc bs = parseDecimalU8Acc acc bs := by
  induction bs generalizing acc with
  | nil => rfl
  | cons b rest ih =>
    unfold parseDecimalU8Digits parseDecimalU8Acc
    dsimp only
    split
    · rfl
    · split
      · rfl
      · exact ih _

theorem parseCliAddress_validCliAddress {addr : Address} (hv : ValidCliAddress addr) :
    parseCliAddress uuidTryParse (bytesOfString addr.text) =
      some (bytesOfString addr.name, BitVec.ofNat 8 addr.device) := by
  unfold parseCliAddress
  rw [findLastByte_validCliAddress hv]; dsimp only
  rw [bytesOfString_validCliAddress_take_36 hv, bytesOfString_validCliAddress_drop_37 hv]
  have hsid := serviceIdParse_isAciUuid_isSome hv.1
  cases hsp : serviceIdParse uuidTryParse (bytesOfString addr.name) with
  | none => simp [hsp] at hsid
  | some _ =>
    dsimp only
    obtain ⟨hacc, b0, rest, hcons, hb_plus, hb_minus⟩ :=
      parseDecimalU8Acc_toString_device hv.2.1 hv.2.2
    have hdev : parseDeviceIdBytes (bytesOfString (toString addr.device)) =
        some (BitVec.ofNat 8 addr.device) := by
      have hd : parseDecimalU8Digits 0 (b0 :: rest) = some addr.device :=
        (parseDecimalU8Digits_eq_acc 0 (b0 :: rest)).trans (hcons ▸ hacc)
      rw [hcons]
      cases rest with
      | nil =>
        unfold parseDeviceIdBytes
        split
        · contradiction
        · rename_i h1; exact absurd (List.cons.inj h1).1 hb_plus
        · rename_i h2; exact absurd (List.cons.inj h2).1 hb_minus
        · rename_i b0' rest' _ _ h3
          obtain ⟨rfl, rfl⟩ := List.cons.inj h3
          simp only [hb_plus, ↓reduceIte, hd, hv.2.1, hv.2.2, and_self]
      | cons b1 rest' =>
        unfold parseDeviceIdBytes
        simp only [hb_plus, ↓reduceIte, hd, hv.2.1, hv.2.2, and_self]
    rw [hdev]

theorem pqCmd_argv_valid_for {addr : Address} (hv : ValidCliAddress addr) (cmd : Cmd)
    (hc : cmd = .init addr bundleDir ∨ cmd = .send addr ∨ cmd = .recv addr) :
    (∀ a ∈ cmd.argv, PrintableAsciiArg a) ∧ ArgvFitsInitialStack cmd.argv ∧
    parseCliAddress uuidTryParse (cmdAddrBytes cmd) =
      some (bytesOfString addr.name, BitVec.ofNat 8 addr.device) := by
  obtain ⟨ha, hf⟩ := argv_valid_of_validCliAddress hv cmd (hc.imp id (fun h => h.imp id Or.inl))
  refine ⟨ha, hf, ?_⟩
  rcases hc with rfl | rfl | rfl <;> exact parseCliAddress_validCliAddress hv

theorem pqInputsFor_dirs_loadable (W : PEParams) (aA aB : Address) (st : PqParty) (cmd : Cmd)
    (extra : List (String × List (BitVec 8))) (coins stdin : List (BitVec 8))
    (hd : ∀ d ∈ (match cmd with | .init _ dir => [dir] | _ => []), d = bundleDir) :
    ∀ d ∈ (pqInputsFor W aA aB st cmd extra coins stdin).dirs, LoadablePath d := by
  intro d hmem; dsimp only [pqInputsFor] at hmem; rw [List.mem_append] at hmem; unfold LoadablePath
  rcases hmem with hp | hex
  · revert d hp; decide
  · rw [hd d hex, bundleDir]; decide

theorem cliExec_recvOverStdinCap_for {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (initPhys initSlots : Nat) (hrmPhys hrmSlots : Nat → Nat) (hrmStack : Nat)
    {aA aB : Address} (hpair : ValidAddressPair aA aB) (st : PqParty)
    (c : List (BitVec 8)) (rc : BitVec 256) (hgt : c.length > stdinCapBytes) :
    let hops := concreteHrmModelOps pops sops initPhys initSlots hrmPhys hrmSlots hrmStack
    let inp := pqRecvInputsFor realPEParams aA aB st c rc
    let fs0 := initFsState (cliProcessInputs inp)
    let cmd := Cmd.recv (addrOfParty aA aB st.party.other)
    cliExecPre (cliRunDom hops) (cliRunEval hops) cmd fs0.entries (keyToBytes32 rc) c ∧
    cliExecEval (cliRunEval hops) cmd fs0 (keyToBytes32 rc) c = .exited 2 [] (filesOf inp.files) := by
  intro hops inp fs0 cmd
  have hvPeer : ValidCliAddress (addrOfParty aA aB st.party.other) := by
    cases st.party <;> [exact hpair.2.1; exact hpair.1]
  have hwin_f : cmdWithinStdinCap cmd c = false := by
    dsimp only [cmdWithinStdinCap, cmd]; rw [stdin_cap_eq]; exact decide_eq_false (by omega)
  refine ⟨fun _ _ _ _ hw _ => (by rw [hwin_f] at hw; cases hw), ?_⟩
  unfold cliExecEval; dsimp only [fs0, cmdAddrBytes, cmd] at hwin_f ⊢
  rw [parseCliAddress_validCliAddress hvPeer]
  simp only [hwin_f, Bool.false_eq_true, and_false, ↓reduceIte, fsView_initFsState]; rfl

private abbrev EntriesReadEquiv (e₁ e₂ : FsPath → Option FsEntry) : Prop :=
  FsReadEquiv { entries := e₁ } { entries := e₂ }

private theorem entriesReadEquiv_of_fsReadEquiv {fs₁ fs₂ : FsState}
    (h : FsReadEquiv fs₁ fs₂) : EntriesReadEquiv fs₁.entries fs₂.entries := h

private theorem entriesReadEquiv_symm {e₁ e₂ : FsPath → Option FsEntry}
    (h : EntriesReadEquiv e₁ e₂) : EntriesReadEquiv e₂ e₁ :=
  ⟨fun p hnp hbk => (h.1 p hnp hbk).symm,
   fun i => (h.2 i).elim (fun he => Or.inl he.symm) (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩)⟩

private theorem fsState_files_of_ne_nil (e : FsPath → Option FsEntry) {p : String}
    (hne : normalizePath p ≠ []) :
    ({ entries := e } : FsState).files p = e (normalizePath p) := by
  unfold FsState.files FsState.getEntry
  cases hn : normalizePath p with
  | nil => exact absurd hn hne
  | cons _ _ => rfl

private theorem entriesReadEquiv_files_props {e₁ e₂ : FsPath → Option FsEntry}
    (heq : EntriesReadEquiv e₁ e₂) {p : String} (hnp : isPublicPath p = false) :
    (({ entries := e₁ } : FsState).files p ≠ some .dir ↔
      ({ entries := e₂ } : FsState).files p ≠ some .dir) ∧
    (({ entries := e₁ } : FsState).files p = some .dir →
      ({ entries := e₂ } : FsState).files p = some .dir) ∧
    ((match ({ entries := e₁ } : FsState).files p with
      | none => some []
      | some (.file c) => if c.length ≤ FILE_CAP then some c else none
      | some .dir => none) =
     (match ({ entries := e₂ } : FsState).files p with
      | none => some []
      | some (.file c) => if c.length ≤ FILE_CAP then some c else none
      | some .dir => none)) := by
  by_cases hbk : isBaseKeysPath p
  · rcases hbk with ⟨i, hi⟩
    have hfiles (e : FsPath → Option FsEntry) :
        ({ entries := e } : FsState).files p = ({ entries := e } : FsState).files (baseKeysFile i) := by
      unfold FsState.files; rw [hi]
    rw [hfiles e₁, hfiles e₂]
    rcases heq.2 i with h | ⟨h1, h2⟩
    · rw [h]; exact ⟨Iff.rfl, id, rfl⟩
    · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]
  · rw [heq.1 p hnp hbk]; exact ⟨Iff.rfl, id, rfl⟩

private theorem entriesReadEquiv_props {e₁ e₂ : FsPath → Option FsEntry}
    (heq : EntriesReadEquiv e₁ e₂) {p : String} (hnp : isPublicPath p = false)
    (hne : normalizePath p ≠ []) :
    (e₁ (normalizePath p) ≠ some .dir ↔ e₂ (normalizePath p) ≠ some .dir) ∧
    (e₁ (normalizePath p) = some .dir → e₂ (normalizePath p) = some .dir) ∧
    ((match e₁ (normalizePath p) with
      | none => some []
      | some (.file c) => if c.length ≤ FILE_CAP then some c else none
      | some .dir => none) =
     (match e₂ (normalizePath p) with
      | none => some []
      | some (.file c) => if c.length ≤ FILE_CAP then some c else none
      | some .dir => none)) := by
  have h := entriesReadEquiv_files_props heq hnp
  rwa [fsState_files_of_ne_nil e₁ hne, fsState_files_of_ne_nil e₂ hne] at h

theorem fsReadEquiv_coins_entry {fs₁ fs₂ : FsState} {coins : List (BitVec 8)}
    (heq : FsReadEquiv fs₁ fs₂)
    (h : fs₁.entries (normalizePath (cStringOfBytes coinsPathBytes)) = some (.file coins)) :
    fs₂.entries (normalizePath (cStringOfBytes coinsPathBytes)) = some (.file coins) := by
  have hnp : isPublicPath (cStringOfBytes coinsPathBytes) = false := by
    rw [cStringOfBytes_static.2.2.2.1]; decide
  have hne : normalizePath (cStringOfBytes coinsPathBytes) ≠ [] := by
    rw [cStringOfBytes_static.2.2.2.1]; decide
  have hnbk : ¬ isBaseKeysPath (cStringOfBytes coinsPathBytes) := by
    rintro ⟨i, hi⟩
    rw [cStringOfBytes_static.2.2.2.1] at hi
    have hc : normalizePath "coins" = ["coins"] := by decide
    have hbk : (normalizePath (baseKeysFile i)).head? = some "last-resort-kyber-pre-keys" := by
      unfold baseKeysFile
      exact normalizePath_head_slash "last-resort-kyber-pre-keys" (toString i.toNat ++ ".base-keys")
        (by decide) (by decide)
    rw [hc] at hi; rw [← hi] at hbk; simp at hbk
  have he := heq.1 (cStringOfBytes coinsPathBytes) hnp hnbk
  have h1 : fs₁.files (cStringOfBytes coinsPathBytes) =
      fs₁.entries (normalizePath (cStringOfBytes coinsPathBytes)) :=
    fsState_files_of_ne_nil fs₁.entries hne
  have h2 : fs₂.files (cStringOfBytes coinsPathBytes) =
      fs₂.entries (normalizePath (cStringOfBytes coinsPathBytes)) :=
    fsState_files_of_ne_nil fs₂.entries hne
  rw [h1, h2] at he
  exact he.symm.trans h

private theorem splitSlash_go_mem_no_slash (cs : List Char) :
    ∀ (cur : List Char), '/' ∉ cur →
      ∀ s ∈ splitSlash.go cur cs, '/' ∉ s.toList := by
  induction cs with
  | nil =>
    intro cur hcur s hs
    unfold splitSlash.go at hs
    simp only [List.mem_singleton] at hs; subst hs
    rw [String.toList_ofList]
    intro hmem; exact hcur (List.mem_reverse.mp hmem)
  | cons c rest ih =>
    intro cur hcur s hs
    by_cases hc : c = '/'
    · subst hc
      conv at hs => unfold splitSlash.go
      simp only [List.mem_cons] at hs
      rcases hs with rfl | hs'
      · rw [String.toList_ofList]; intro hmem; exact hcur (List.mem_reverse.mp hmem)
      · exact ih [] (by simp) s hs'
    · have hstep : splitSlash.go cur (c :: rest) = splitSlash.go (c :: cur) rest := by
        conv_lhs => unfold splitSlash.go
        split
        · contradiction
        · rename_i heq'; injection heq' with hc' _; exact absurd hc' hc
        · rename_i heq'; injection heq' with h1 h2; subst h1 h2; rfl
      rw [hstep] at hs
      exact ih (c :: cur)
        (fun hm => by simp only [List.mem_cons] at hm; exact hm.elim (fun h => hc h.symm) hcur)
        s hs

private theorem normalizePath_cons_slash {x : String} (t : String)
    (hne : x ≠ "") (hndot : x ≠ ".") (hns : '/' ∉ x.toList) :
    normalizePath (x ++ "/" ++ t) = x :: normalizePath t := by
  have hsplit : splitSlash (x ++ "/" ++ t) = x :: splitSlash t := by
    unfold splitSlash
    have hl : (x ++ "/" ++ t).toList = x.toList ++ '/' :: t.toList := by
      rw [String.toList_append, String.toList_append]; simp
    rw [hl, splitSlash_go_append_slash x.toList [] t.toList hns]
    simp [String.ofList_toList]
  have hne' : x.isEmpty = false := by
    cases hb : x.isEmpty <;> [rfl; exact absurd (String.isEmpty_iff.mp hb) hne]
  unfold normalizePath; rw [hsplit]
  simp [hne', hndot]

private theorem exists_string_normalizePath (q : FsPath) :
    (∀ s ∈ q, s ≠ "" ∧ s ≠ "." ∧ '/' ∉ s.toList) →
      ∃ p : String, normalizePath p = q := by
  induction q with
  | nil => intro _; exact ⟨"", by decide⟩
  | cons x rest ih =>
    intro hq
    obtain ⟨hne, hndot, hns⟩ := hq x (List.mem_cons_self ..)
    cases rest with
    | nil =>
      refine ⟨x, ?_⟩
      have hne' : x.isEmpty = false := by
        cases hb : x.isEmpty <;> [rfl; exact absurd (String.isEmpty_iff.mp hb) hne]
      unfold normalizePath; rw [splitSlash_single hns]; simp [hne', hndot]
    | cons y rest' =>
      obtain ⟨t, ht⟩ := ih (fun s hs => hq s (List.mem_cons_of_mem _ hs))
      exact ⟨x ++ "/" ++ t, by rw [normalizePath_cons_slash t hne hndot hns, ht]⟩

private theorem head_ne_public_of_prefix {q p : FsPath} (hpref : q <+: p)
    (hp : p.head? ≠ some "public") : q.head? ≠ some "public" := by
  rcases hpref with ⟨t, rfl⟩
  cases q with
  | nil => simp
  | cons a tl => simpa using hp

private theorem isPublicPath_false_of_head_ne {p : String}
    (h : (normalizePath p).head? ≠ some "public") : isPublicPath p = false := by
  unfold isPublicPath
  cases hn : normalizePath p with
  | nil => rfl
  | cons a tl =>
    rw [hn] at h
    have hne : a ≠ "public" := fun ha => h (by simp [ha])
    simp [hne]

private theorem walk_fsReadEquiv {e₁ e₂ : FsPath → Option FsEntry}
    (heq : EntriesReadEquiv e₁ e₂) (xs : List String) :
    ∀ (cur : List String),
      (∀ s ∈ cur, s ≠ "" ∧ s ≠ "." ∧ '/' ∉ s.toList) →
      (∀ s ∈ xs, s ≠ "" ∧ '/' ∉ s.toList) →
      (cur ++ xs.filter (· != ".")).head? ≠ some "public" →
      ancestorWalkErrno?.walk { entries := e₁ } cur xs = none →
      ancestorWalkErrno?.walk { entries := e₂ } cur xs = none := by
  induction xs with
  | nil => intro _ _ _ _ _; rfl
  | cons seg rest ih =>
    intro cur hcur hxs hpub hwalk
    obtain ⟨hseg_ne, hseg_ns⟩ := hxs seg (List.mem_cons_self ..)
    have hrest_xs : ∀ s ∈ rest, s ≠ "" ∧ '/' ∉ s.toList :=
      fun s hs => hxs s (List.mem_cons_of_mem _ hs)
    unfold ancestorWalkErrno?.walk at hwalk ⊢
    split at hwalk
    · cases hwalk
    · next hlen =>
      simp only [hlen, ↓reduceIte]
      set cur' := if seg == "." then cur else cur ++ [seg]
      have hcur' : ∀ s ∈ cur', s ≠ "" ∧ s ≠ "." ∧ '/' ∉ s.toList := by
        intro s hs
        by_cases hd : seg = "."
        · simp only [cur', hd, beq_self_eq_true, ↓reduceIte] at hs; exact hcur s hs
        · simp only [cur', beq_iff_eq, hd, ↓reduceIte, List.mem_append, List.mem_singleton] at hs
          exact hs.elim (hcur s) (fun h => h ▸ ⟨hseg_ne, hd, hseg_ns⟩)
      have hcat_eq : cur' ++ rest.filter (· != ".") = cur ++ (seg :: rest).filter (· != ".") := by
        by_cases hd : seg = "."
        · simp [cur', hd]
        · simp [cur', hd, List.append_assoc]
      have hpub' : cur'.head? ≠ some "public" :=
        head_ne_public_of_prefix (by rw [← hcat_eq]; exact List.prefix_append _ _) hpub
      obtain ⟨pStr, hpStr⟩ := exists_string_normalizePath cur' hcur'
      have hnp : isPublicPath pStr = false :=
        isPublicPath_false_of_head_ne (hpStr.symm ▸ hpub')
      have hdir1 : ({ entries := e₁ } : FsState).getEntry cur' = some .dir := by
        cases hget : ({ entries := e₁ } : FsState).getEntry cur' with
        | none => simp [hget] at hwalk
        | some ent =>
          cases ent with
          | file _ => simp [hget] at hwalk
          | dir => rfl
      have hdir2 : ({ entries := e₂ } : FsState).getEntry cur' = some .dir := by
        have h1 : ({ entries := e₁ } : FsState).files pStr = some .dir := by
          unfold FsState.files; rwa [hpStr]
        have h2 := (entriesReadEquiv_files_props heq hnp).2.1 h1
        unfold FsState.files at h2; rwa [hpStr] at h2
      rw [hdir2]
      have hwalk' : ancestorWalkErrno?.walk { entries := e₁ } cur' rest = none := by
        simpa [hdir1] using hwalk
      exact ih cur' hcur' hrest_xs (hcat_eq.symm ▸ hpub) hwalk'

private theorem ancestorWalkErrno_fsReadEquiv {e₁ e₂ : FsPath → Option FsEntry}
    (heq : EntriesReadEquiv e₁ e₂) {rawPath : String} (hnp : isPublicPath rawPath = false) :
    ancestorWalkErrno? { entries := e₁ } rawPath = none ↔
      ancestorWalkErrno? { entries := e₂ } rawPath = none := by
  have himp : ∀ {a b : FsPath → Option FsEntry}, EntriesReadEquiv a b →
      ancestorWalkErrno? { entries := a } rawPath = none →
      ancestorWalkErrno? { entries := b } rawPath = none := by
    intro a b hab h1
    unfold ancestorWalkErrno? at h1 ⊢
    dsimp only at h1 ⊢
    set segs := (splitSlash rawPath).filter (!·.isEmpty)
    have hsegs_mem : ∀ s ∈ segs, s ≠ "" ∧ '/' ∉ s.toList := by
      intro s hs
      rw [List.mem_filter] at hs
      refine ⟨fun h => by subst h; simp at hs,
        splitSlash_go_mem_no_slash rawPath.toList [] (by simp) s hs.1⟩
    have hdrop_mem : ∀ s ∈ segs.dropLast, s ≠ "" ∧ '/' ∉ s.toList :=
      fun s hs => hsegs_mem s (List.dropLast_prefix segs |>.subset hs)
    have hfilt_pref : (segs.dropLast).filter (· != ".") <+: normalizePath rawPath := by
      have hnorm_eq : normalizePath rawPath = segs.filter (· != ".") := by
        unfold normalizePath; simp only [segs, List.filter_filter]
        congr 1; funext s; exact Bool.and_comm _ _
      rw [hnorm_eq]
      exact (List.dropLast_prefix segs).filter _
    have hhead_np : (normalizePath rawPath).head? ≠ some "public" := by
      intro h; unfold isPublicPath at hnp
      cases hn : normalizePath rawPath with
      | nil => rw [hn] at h; cases h
      | cons hd tl =>
        rw [hn] at h hnp; injection h with hh; subst hh; simp at hnp
    have hpub_drop : ([] ++ (segs.dropLast).filter (· != ".")).head? ≠ some "public" :=
      head_ne_public_of_prefix (by simpa using hfilt_pref) hhead_np
    cases hw : ancestorWalkErrno?.walk { entries := a } [] segs.dropLast with
    | some err => simp [hw] at h1
    | none =>
      have hw2 := walk_fsReadEquiv hab segs.dropLast [] (by simp) hdrop_mem hpub_drop hw
      rw [hw] at h1; rw [hw2]; exact h1
  exact ⟨himp heq, himp (entriesReadEquiv_symm heq)⟩

private theorem isPublicPath_dir_slash {dirStr : String} (hcomp : ValidComp dirStr)
    (hnePub : dirStr ≠ "public") (rest : String) :
    isPublicPath (dirStr ++ "/" ++ rest) = false ∧
    normalizePath (dirStr ++ "/" ++ rest) ≠ [] := by
  rcases hcomp with ⟨hne, hndot, _, hns, _⟩
  have hne' : (!dirStr.isEmpty && dirStr != ".") = true := by
    have he : dirStr.isEmpty = false := by
      cases hb : dirStr.isEmpty <;> [rfl; exact absurd (String.isEmpty_iff.mp hb) hne]
    simp [he, hndot]
  have hhd := normalizePath_head_slash dirStr rest hns hne'
  refine ⟨isPublicPath_false_of_head_ne (by rw [hhd]; simp [hnePub]), fun h => by rw [h] at hhd; simp at hhd⟩

private theorem isPublicPath_storeDir_eff {dirBytes : List (BitVec 8)} {dirStr : String}
    (hne : dirBytes.isEmpty = false) (hstr : cStringOfBytes dirBytes = dirStr)
    (hcomp : ValidComp dirStr) (hnePub : dirStr ≠ "public") (nameBytes : List (BitVec 8)) :
    isPublicPath (cStringOfBytes (dirEffectivePath dirBytes nameBytes)) = false ∧
    normalizePath (cStringOfBytes (dirEffectivePath dirBytes nameBytes)) ≠ [] := by
  simp only [dirEffectivePath, hne, Bool.false_eq_true, ↓reduceIte, cStringOfBytes_pathBytes, hstr]
  exact isPublicPath_dir_slash hcomp hnePub _

private theorem dirValidRead_dirGetOpt_fsReadEquiv {e₁ e₂ : FsPath → Option FsEntry}
    (heq : EntriesReadEquiv e₁ e₂) {dirBytes nameBytes : List (BitVec 8)}
    (ch : DirChanges)
    (hnp : isPublicPath (cStringOfBytes (dirEffectivePath dirBytes nameBytes)) = false ∧
      normalizePath (cStringOfBytes (dirEffectivePath dirBytes nameBytes)) ≠ []) :
    (DirValidRead e₁ dirBytes ch nameBytes ↔ DirValidRead e₂ dirBytes ch nameBytes) ∧
    dirGetOpt e₁ dirBytes ch nameBytes = dirGetOpt e₂ dirBytes ch nameBytes := by
  unfold DirValidRead dirGetOpt
  cases dirLookup ch nameBytes with
  | some v => exact ⟨Iff.rfl, rfl⟩
  | none =>
    have hp := entriesReadEquiv_props heq hnp.1 hnp.2
    have hw := ancestorWalkErrno_fsReadEquiv heq hnp.1
    exact ⟨by simp only [hp.1, hw], hp.2.2⟩

private theorem ext_dirValidRead_dirGetOpt_fsReadEquiv {e₁ e₂ : FsPath → Option FsEntry}
    (heq : EntriesReadEquiv e₁ e₂) {dirBytes nameBytes : List (BitVec 8)}
    (ch : DirChanges)
    (hnp : isPublicPath (cStringOfBytes (dirEffectivePath dirBytes nameBytes)) = false ∧
      normalizePath (cStringOfBytes (dirEffectivePath dirBytes nameBytes)) ≠ []) :
    (ExtDepsStoresLayout.DirValidRead e₁ dirBytes ch nameBytes ↔
      ExtDepsStoresLayout.DirValidRead e₂ dirBytes ch nameBytes) ∧
    ExtDepsStoresLayout.dirGetOpt e₁ dirBytes ch nameBytes =
      ExtDepsStoresLayout.dirGetOpt e₂ dirBytes ch nameBytes := by
  unfold ExtDepsStoresLayout.DirValidRead ExtDepsStoresLayout.dirGetOpt
  cases ExtDepsStoresLayout.dirLookup ch nameBytes with
  | some v => exact ⟨Iff.rfl, rfl⟩
  | none =>
    have hp := entriesReadEquiv_props heq hnp.1 hnp.2
    have hw := ancestorWalkErrno_fsReadEquiv heq hnp.1
    have hde : ExtDepsStoresLayout.dirEffectivePath dirBytes nameBytes =
        dirEffectivePath dirBytes nameBytes := rfl
    exact ⟨by simp only [hde, hp.1, hw], by simp only [hde]; exact hp.2.2⟩

private theorem isPublicPath_static_root :
    (isPublicPath (cStringOfBytes (dirEffectivePath [] addressFileBytes)) = false ∧
      normalizePath (cStringOfBytes (dirEffectivePath [] addressFileBytes)) ≠ []) ∧
    (isPublicPath (cStringOfBytes (dirEffectivePath [] idKeyPairFileBytes)) = false ∧
      normalizePath (cStringOfBytes (dirEffectivePath [] idKeyPairFileBytes)) ≠ []) ∧
    (isPublicPath (cStringOfBytes (dirEffectivePath [] regIdFileBytes)) = false ∧
      normalizePath (cStringOfBytes (dirEffectivePath [] regIdFileBytes)) ≠ []) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp only [dirEffectivePath, List.isEmpty_nil, ↓reduceIte, cStringOfBytes_static] <;> decide

private theorem isPublicPath_nonPub_dirs (nm : List (BitVec 8)) :
    (isPublicPath (cStringOfBytes (dirEffectivePath identitiesDirBytes nm)) = false ∧
      normalizePath (cStringOfBytes (dirEffectivePath identitiesDirBytes nm)) ≠ []) ∧
    (isPublicPath (cStringOfBytes (dirEffectivePath sessionsDirBytes nm)) = false ∧
      normalizePath (cStringOfBytes (dirEffectivePath sessionsDirBytes nm)) ≠ []) ∧
    (isPublicPath (cStringOfBytes (dirEffectivePath signedPreKeysDirBytes nm)) = false ∧
      normalizePath (cStringOfBytes (dirEffectivePath signedPreKeysDirBytes nm)) ≠ []) ∧
    (isPublicPath (cStringOfBytes (dirEffectivePath oneTimePreKeysDirBytes nm)) = false ∧
      normalizePath (cStringOfBytes (dirEffectivePath oneTimePreKeysDirBytes nm)) ≠ []) ∧
    (isPublicPath (cStringOfBytes (dirEffectivePath oneTimeKyberDirBytes nm)) = false ∧
      normalizePath (cStringOfBytes (dirEffectivePath oneTimeKyberDirBytes nm)) ≠ []) ∧
    (isPublicPath (cStringOfBytes (dirEffectivePath lastResortKyberDirBytes nm)) = false ∧
      normalizePath (cStringOfBytes (dirEffectivePath lastResortKyberDirBytes nm)) ≠ []) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, _⟩ := validComp_storeDirs
  exact ⟨
    isPublicPath_storeDir_eff (by decide) cStringOfBytes_static.2.2.2.2.1 h1 (by decide) nm,
    isPublicPath_storeDir_eff (by decide) cStringOfBytes_static.2.2.2.2.2.1 h2 (by decide) nm,
    isPublicPath_storeDir_eff (by decide) cStringOfBytes_static.2.2.2.2.2.2.1 h3 (by decide) nm,
    isPublicPath_storeDir_eff (by decide) cStringOfBytes_static.2.2.2.2.2.2.2.1 h4 (by decide) nm,
    isPublicPath_storeDir_eff (by decide) cStringOfBytes_static.2.2.2.2.2.2.2.2.1 h5 (by decide) nm,
    isPublicPath_storeDir_eff (by decide) cStringOfBytes_static.2.2.2.2.2.2.2.2.2.1 h6 (by decide) nm⟩

private theorem isPublicPath_ext_static_root :
    (isPublicPath (cStringOfBytes (dirEffectivePath [] ExtDepsStoresLayout.idKeyPairFileBytes)) = false ∧
      normalizePath (cStringOfBytes (dirEffectivePath [] ExtDepsStoresLayout.idKeyPairFileBytes)) ≠ []) ∧
    (isPublicPath (cStringOfBytes (dirEffectivePath [] ExtDepsStoresLayout.regIdFileBytes)) = false ∧
      normalizePath (cStringOfBytes (dirEffectivePath [] ExtDepsStoresLayout.regIdFileBytes)) ≠ []) :=
  ⟨isPublicPath_static_root.2.1, isPublicPath_static_root.2.2⟩

private theorem isPublicPath_ext_nonPub_dirs (nm : List (BitVec 8)) :
    (isPublicPath (cStringOfBytes (dirEffectivePath ExtDepsStoresLayout.identitiesDirBytes nm)) = false ∧
      normalizePath (cStringOfBytes (dirEffectivePath ExtDepsStoresLayout.identitiesDirBytes nm)) ≠ []) ∧
    (isPublicPath (cStringOfBytes (dirEffectivePath ExtDepsStoresLayout.sessionsDirBytes nm)) = false ∧
      normalizePath (cStringOfBytes (dirEffectivePath ExtDepsStoresLayout.sessionsDirBytes nm)) ≠ []) ∧
    (isPublicPath (cStringOfBytes (dirEffectivePath ExtDepsStoresLayout.signedPreKeysDirBytes nm)) = false ∧
      normalizePath (cStringOfBytes (dirEffectivePath ExtDepsStoresLayout.signedPreKeysDirBytes nm)) ≠ []) ∧
    (isPublicPath (cStringOfBytes (dirEffectivePath ExtDepsStoresLayout.oneTimePreKeysDirBytes nm)) = false ∧
      normalizePath (cStringOfBytes (dirEffectivePath ExtDepsStoresLayout.oneTimePreKeysDirBytes nm)) ≠ []) ∧
    (isPublicPath (cStringOfBytes (dirEffectivePath ExtDepsStoresLayout.oneTimeKyberDirBytes nm)) = false ∧
      normalizePath (cStringOfBytes (dirEffectivePath ExtDepsStoresLayout.oneTimeKyberDirBytes nm)) ≠ []) ∧
    (isPublicPath (cStringOfBytes (dirEffectivePath ExtDepsStoresLayout.lastResortKyberDirBytes nm)) = false ∧
      normalizePath (cStringOfBytes (dirEffectivePath ExtDepsStoresLayout.lastResortKyberDirBytes nm)) ≠ []) :=
  isPublicPath_nonPub_dirs nm

private theorem evalStores_fsReadEquiv {e₁ e₂ : FsPath → Option FsEntry}
    (heq : EntriesReadEquiv e₁ e₂) :
    (∀ sdec ch n d, evalLoadSession sdec e₁ ch n d = evalLoadSession sdec e₂ ch n d) ∧
    (∀ ch n, evalPeerIdentity e₁ ch n = evalPeerIdentity e₂ ch n) ∧
    (∀ ch, evalGetIdentityKeyPair e₁ ch = evalGetIdentityKeyPair e₂ ch) ∧
    (∀ ch, evalGetLocalRegId e₁ ch = evalGetLocalRegId e₂ ch) ∧
    (∀ ch id, evalGetSignedPreKey e₁ ch id = evalGetSignedPreKey e₂ ch id) ∧
    (∀ ch id, evalGetPreKey e₁ ch id = evalGetPreKey e₂ ch id) ∧
    (∀ chOt chLr id, evalGetKyberPreKey e₁ chOt chLr id = evalGetKyberPreKey e₂ chOt chLr id) ∧
    (∀ chOt chLr id sid bk,
      evalMarkKyberUsed e₁ chOt chLr id sid bk = evalMarkKyberUsed e₂ chOt chLr id sid bk) ∧
    (∀ ch, resolveOwnAddress? e₁ ch = resolveOwnAddress? e₂ ch) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro sdec ch n d; unfold evalLoadSession
    rw [(ext_dirValidRead_dirGetOpt_fsReadEquiv heq ch (isPublicPath_ext_nonPub_dirs _).2.1).2]
  · intro ch n; unfold evalPeerIdentity
    rw [(ext_dirValidRead_dirGetOpt_fsReadEquiv heq ch (isPublicPath_ext_nonPub_dirs _).1).2]
  · intro ch; unfold evalGetIdentityKeyPair
    rw [(ext_dirValidRead_dirGetOpt_fsReadEquiv heq ch isPublicPath_ext_static_root.1).2]
  · intro ch; unfold evalGetLocalRegId
    rw [(ext_dirValidRead_dirGetOpt_fsReadEquiv heq ch isPublicPath_ext_static_root.2).2]
  · intro ch id; unfold evalGetSignedPreKey
    rw [(ext_dirValidRead_dirGetOpt_fsReadEquiv heq ch (isPublicPath_ext_nonPub_dirs _).2.2.1).2]
  · intro ch id; unfold evalGetPreKey
    rw [(ext_dirValidRead_dirGetOpt_fsReadEquiv heq ch (isPublicPath_ext_nonPub_dirs _).2.2.2.1).2]
  · intro chOt chLr id; unfold evalGetKyberPreKey; dsimp only
    rw [(ext_dirValidRead_dirGetOpt_fsReadEquiv heq chOt (isPublicPath_ext_nonPub_dirs _).2.2.2.2.1).2,
        (ext_dirValidRead_dirGetOpt_fsReadEquiv heq chLr (isPublicPath_ext_nonPub_dirs _).2.2.2.2.2).2]
  · intro chOt chLr id sid bk; unfold evalMarkKyberUsed; dsimp only
    simp only [(ext_dirValidRead_dirGetOpt_fsReadEquiv heq chOt (isPublicPath_ext_nonPub_dirs _).2.2.2.2.1).2,
        (ext_dirValidRead_dirGetOpt_fsReadEquiv heq chLr (isPublicPath_ext_nonPub_dirs _).2.2.2.2.2).2]
  · intro ch; unfold resolveOwnAddress?
    rw [(dirValidRead_dirGetOpt_fsReadEquiv heq ch isPublicPath_static_root.1).2]

private theorem bundle_fsReadEquiv {e₁ e₂ : FsPath → Option FsEntry}
    (heq : EntriesReadEquiv e₁ e₂) :
    (BundleAllValidRead e₁ (bytesOfString bundleDir) ↔
      BundleAllValidRead e₂ (bytesOfString bundleDir)) ∧
    (∀ rDev, readBundleData? e₁ (bytesOfString bundleDir) rDev =
      readBundleData? e₂ (bytesOfString bundleDir) rDev) := by
  have hfile : ∀ nm,
      (BundleFileValidRead e₁ (bytesOfString bundleDir) nm ↔
        BundleFileValidRead e₂ (bytesOfString bundleDir) nm) ∧
      bundleReadFileOpt e₁ (bytesOfString bundleDir) nm =
        bundleReadFileOpt e₂ (bytesOfString bundleDir) nm := by
    intro nm
    have hnp : isPublicPath (cStringOfBytes (pathBytes (bytesOfString bundleDir) nm)) = false ∧
        normalizePath (cStringOfBytes (pathBytes (bytesOfString bundleDir) nm)) ≠ [] := by
      rw [cStringOfBytes_pathBytes, show cStringOfBytes (bytesOfString bundleDir) = "bundle" by decide]
      exact isPublicPath_dir_slash validComp_storeDirs.2.2.2.2.2.2 (by decide) _
    have hp := entriesReadEquiv_props heq hnp.1 hnp.2
    have hw := ancestorWalkErrno_fsReadEquiv heq hnp.1
    exact ⟨by unfold BundleFileValidRead; simp only [hp.1, hw],
           by unfold bundleReadFileOpt; exact hp.2.2⟩
  refine ⟨?_, ?_⟩
  · unfold BundleAllValidRead
    simp only [(hfile idKeyFileBytes).1, (hfile regIdFileBytes).1, (hfile spkFileBytes).1,
      (hfile kpkFileBytes).1, (hfile opkFileBytes).1]
  · intro rDev; unfold readBundleData?
    simp only [(hfile idKeyFileBytes).2, (hfile regIdFileBytes).2, (hfile spkFileBytes).2,
      (hfile kpkFileBytes).2, (hfile opkFileBytes).2]

private theorem hrm_fsReadEquiv {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {e₁ e₂ : FsPath → Option FsEntry} (heq : EntriesReadEquiv e₁ e₂) :
    (∀ rN rD lN lD c1 c2 c3 b tp,
      (handshakeInitDom realCrypto.F realPqxdhPrims.K pops sops e₁ rN rD lN lD c1 c2 c3 b tp ↔
        handshakeInitDom realCrypto.F realPqxdhPrims.K pops sops e₂ rN rD lN lD c1 c2 c3 b tp) ∧
      handshakeInitEval realCrypto.F realPqxdhPrims.K pops sops e₁ rN rD lN lD c1 c2 c3 b tp =
        handshakeInitEval realCrypto.F realPqxdhPrims.K pops sops e₂ rN rD lN lD c1 c2 c3 b tp) ∧
    (∀ pt rN rD lN lD c1 c2 c3 tp,
      (ratchetEncFullDom realCrypto.F realPqxdhPrims.K pops sops e₁ pt rN rD lN lD c1 c2 c3 tp ↔
        ratchetEncFullDom realCrypto.F realPqxdhPrims.K pops sops e₂ pt rN rD lN lD c1 c2 c3 tp) ∧
      ratchetEncEval realCrypto.F realPqxdhPrims.K pops sops e₁ pt rN rD lN lD c1 c2 c3 tp =
        ratchetEncEval realCrypto.F realPqxdhPrims.K pops sops e₂ pt rN rD lN lD c1 c2 c3 tp) ∧
    (∀ sm rN rD lN lD c1 c2 c3 tp,
      (ratchetDecSignalDom realCrypto.F realPqxdhPrims.K pops sops e₁ sm rN rD lN lD c1 c2 c3 tp ↔
        ratchetDecSignalDom realCrypto.F realPqxdhPrims.K pops sops e₂ sm rN rD lN lD c1 c2 c3 tp) ∧
      ratchetDecSignalEval realCrypto.F realPqxdhPrims.K pops sops e₁ sm rN rD lN lD c1 c2 c3 tp =
        ratchetDecSignalEval realCrypto.F realPqxdhPrims.K pops sops e₂ sm rN rD lN lD c1 c2 c3 tp) ∧
    (∀ pm rN rD lN lD c1 c2 c3 c4 c5 c6 c7 tp,
      (handshakeDecPrekeyDom realCrypto.F realPqxdhPrims.K pops sops e₁ pm rN rD lN lD c1 c2 c3 c4 c5 c6 c7 tp ↔
        handshakeDecPrekeyDom realCrypto.F realPqxdhPrims.K pops sops e₂ pm rN rD lN lD c1 c2 c3 c4 c5 c6 c7 tp) ∧
      handshakeDecPrekeyEval realCrypto.F realPqxdhPrims.K pops sops e₁ pm rN rD lN lD c1 c2 c3 c4 c5 c6 c7 tp =
        handshakeDecPrekeyEval realCrypto.F realPqxdhPrims.K pops sops e₂ pm rN rD lN lD c1 c2 c3 c4 c5 c6 c7 tp) := by
  obtain ⟨hLoad, hPeer, hIdKp, hReg, hSpk, hOpk, hKpk, hMark, _⟩ := evalStores_fsReadEquiv heq
  have hd_idKp := fun ch => ext_dirValidRead_dirGetOpt_fsReadEquiv heq ch isPublicPath_ext_static_root.1
  have hd_reg := fun ch => ext_dirValidRead_dirGetOpt_fsReadEquiv heq ch isPublicPath_ext_static_root.2
  have hd_peer_v := fun ch nm => (ext_dirValidRead_dirGetOpt_fsReadEquiv heq ch (isPublicPath_ext_nonPub_dirs nm).1).1
  have hd_sess_v := fun ch nm => (ext_dirValidRead_dirGetOpt_fsReadEquiv heq ch (isPublicPath_ext_nonPub_dirs nm).2.1).1
  have hd_sess_g := fun ch nm => (ext_dirValidRead_dirGetOpt_fsReadEquiv heq ch (isPublicPath_ext_nonPub_dirs nm).2.1).2
  have hd_spk_v := fun ch nm => (ext_dirValidRead_dirGetOpt_fsReadEquiv heq ch (isPublicPath_ext_nonPub_dirs nm).2.2.1).1
  have hd_spk_g := fun ch nm => (ext_dirValidRead_dirGetOpt_fsReadEquiv heq ch (isPublicPath_ext_nonPub_dirs nm).2.2.1).2
  have hd_opk_v := fun ch nm => (ext_dirValidRead_dirGetOpt_fsReadEquiv heq ch (isPublicPath_ext_nonPub_dirs nm).2.2.2.1).1
  have hd_kot_v := fun ch nm => (ext_dirValidRead_dirGetOpt_fsReadEquiv heq ch (isPublicPath_ext_nonPub_dirs nm).2.2.2.2.1).1
  have hd_kot_g := fun ch nm => (ext_dirValidRead_dirGetOpt_fsReadEquiv heq ch (isPublicPath_ext_nonPub_dirs nm).2.2.2.2.1).2
  have hd_klr_v := fun ch nm => (ext_dirValidRead_dirGetOpt_fsReadEquiv heq ch (isPublicPath_ext_nonPub_dirs nm).2.2.2.2.2).1
  have hd_klr_g := fun ch nm => (ext_dirValidRead_dirGetOpt_fsReadEquiv heq ch (isPublicPath_ext_nonPub_dirs nm).2.2.2.2.2).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro rN rD lN lD c1 c2 c3 b tp
    constructor
    · unfold handshakeInitDom
      simp only [(hd_idKp c1).1, (hd_reg c1).1, hd_peer_v, hd_sess_v, hd_sess_g, hLoad, hIdKp, hReg]
    · unfold handshakeInitEval
      simp only [hPeer, hLoad, hIdKp, hReg]
  · intro pt rN rD lN lD c1 c2 c3 tp
    constructor
    · unfold ratchetEncFullDom ratchetEncDom
      simp only [hd_sess_v, hd_peer_v, hd_sess_g, hLoad]
    · unfold ratchetEncEval ratchetEncFinish
      simp only [hLoad, hPeer]
  · intro sm rN rD lN lD c1 c2 c3 tp
    constructor
    · unfold ratchetDecSignalDom
      simp only [hd_sess_v, hd_peer_v, hd_sess_g, hLoad]
    · unfold ratchetDecSignalEval
      simp only [hLoad, hPeer]
  · intro pm rN rD lN lD c1 c2 c3 c4 c5 c6 c7 tp
    have hproc : ∀ curr,
        handshakeProcessPrekeyEval pops e₁ pm rN lN c1 c2 c3 c4 c5 c6 curr =
          handshakeProcessPrekeyEval pops e₂ pm rN lN c1 c2 c3 c4 c5 c6 curr := by
      intro curr; unfold handshakeProcessPrekeyEval
      simp only [hPeer, hSpk, hKpk, hOpk, hIdKp, hReg]
    constructor
    · unfold handshakeDecPrekeyDom ExtDepsStoresLayout.SpkFileBounded
      simp only [hd_sess_v, hd_peer_v, (hd_idKp c1).1, (hd_reg c1).1,
        hd_spk_v, hd_spk_g, hd_opk_v, hd_kot_v, hd_kot_g, hd_klr_v, hd_klr_g,
        hd_sess_g, hLoad, hproc]
    · unfold handshakeDecPrekeyEval
      simp only [hLoad, hproc, hMark]

private theorem cliRun_recv_other_eq (hops : CliHrmModelOps) (entries : FsPath → Option FsEntry)
    (rName lName : List (BitVec 8)) (rDev lDev : BitVec 8) (c tape : List (BitVec 8))
    (hres : MainRunDefs.resolveOwnAddress? entries [] = some (lName, lDev))
    (hn2 : c.head? ≠ some 2#8) (hn3 : c.head? ≠ some 3#8) :
    cliRunDom hops entries (.recv rName rDev) {} c tape =
      (StoresDefs.DirValidRead entries [] [] MainRunDefs.addressFileBytes ∧ True) ∧
    cliRunEval hops entries (.recv rName rDev) {} c tape = .err := by
  unfold cliRunDom cliRunEval; rw [hres]; dsimp only
  constructor
  · congr 1; split <;> [exact absurd rfl hn2; exact absurd rfl hn3; rfl]
  · split <;> [exact absurd rfl hn2; exact absurd rfl hn3; rfl]

private theorem cliRunEval_empty_st_invariants {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (initPhys initSlots : Nat) (hrmPhys hrmSlots : Nat → Nat) (hrmStack : Nat)
    (entries : FsPath → Option FsEntry) (call : CliCallVal) (input tape : List (BitVec 8))
    {st' : StoresState} {out : List (BitVec 8)}
    (hok : cliRunEval (concreteHrmModelOps pops sops initPhys initSlots hrmPhys hrmSlots hrmStack)
      entries call {} input tape = .ok (st', out)) :
    st'.identityOwn = [] ∧ st'.signed = [] ∧ st'.pubDir = [] := by
  cases call with
  | keygen _ _ _ => simp [cliRunEval] at hok
  | init rN rD bDir =>
    unfold cliRunEval concreteHrmModelOps at hok; dsimp only at hok
    cases hres : resolveOwnAddress? entries [] with
    | none => rw [hres] at hok; cases hok
    | some lAddr =>
      rw [hres] at hok; dsimp only at hok
      cases hbd : readBundleData? entries bDir rD with
      | none => rw [hbd] at hok; cases hok
      | some bd =>
        rw [hbd] at hok; dsimp only at hok
        have hown : ∀ c1 c2 c3,
            handshakeInitEval realCrypto.F realPqxdhPrims.K pops sops entries rN rD lAddr.1 lAddr.2 [] [] [] bd tape =
              .ok (c1, c2, c3) → c1 = [] := by
          intro c1 c2 c3
          dsimp only [handshakeInitEval]
          repeat' split
          all_goals intro he; cases he
          all_goals rfl
        cases he : handshakeInitEval realCrypto.F realPqxdhPrims.K pops sops entries rN rD lAddr.1 lAddr.2 [] [] [] bd tape with
        | panic => simp [he] at hok
        | err => simp [he] at hok
        | ok res =>
          rcases res with ⟨c1, c2, c3⟩
          simp only [he, HrmEval.ok.injEq, Prod.mk.injEq] at hok
          rcases hok with ⟨rfl, _⟩
          exact ⟨hown c1 c2 c3 he, rfl, rfl⟩
  | send rN rD =>
    unfold cliRunEval concreteHrmModelOps at hok; dsimp only at hok
    cases hres : resolveOwnAddress? entries [] with
    | none => rw [hres] at hok; cases hok
    | some lAddr =>
      rw [hres] at hok; dsimp only at hok
      have hown : ∀ cm c1 c2 c3,
          ratchetEncEval realCrypto.F realPqxdhPrims.K pops sops entries input rN rD lAddr.1 lAddr.2 [] [] [] tape =
            .ok (cm, c1, c2, c3) → c1 = [] := by
        intro cm c1 c2 c3
        dsimp only [ratchetEncEval, ratchetEncFinish]
        repeat' split
        all_goals intro he; cases he
        all_goals rfl
      cases he : ratchetEncEval realCrypto.F realPqxdhPrims.K pops sops entries input rN rD lAddr.1 lAddr.2 [] [] [] tape with
      | panic => simp [he] at hok
      | err => simp [he] at hok
      | ok res =>
        rcases res with ⟨cm, c1, c2, c3⟩
        simp only [he, HrmEval.ok.injEq, Prod.mk.injEq] at hok
        rcases hok with ⟨rfl, _⟩
        exact ⟨hown cm c1 c2 c3 he, rfl, rfl⟩
  | recv rN rD =>
    have hok0 := hok
    unfold cliRunEval concreteHrmModelOps at hok; dsimp only at hok
    cases hres : resolveOwnAddress? entries [] with
    | none => rw [hres] at hok; cases hok
    | some lAddr =>
      rw [hres] at hok; dsimp only at hok
      cases input with
      | nil => simp at hok
      | cons b body =>
        by_cases hb2 : b = 2#8
        · subst hb2
          cases htf : SignalMessage.tryFrom protoSignalCodec body with
          | error _ => simp [htf] at hok
          | ok sm =>
            simp only [htf] at hok
            have hown : ∀ pt c1 c2 c3,
                ratchetDecSignalEval realCrypto.F realPqxdhPrims.K pops sops entries sm rN rD lAddr.1 lAddr.2 [] [] [] tape =
                  .ok (pt, c1, c2, c3) → c1 = [] := by
              intro pt c1 c2 c3
              dsimp only [ratchetDecSignalEval]
              repeat' split
              all_goals intro he; cases he
              all_goals rfl
            cases he : ratchetDecSignalEval realCrypto.F realPqxdhPrims.K pops sops entries sm rN rD lAddr.1 lAddr.2 [] [] [] tape with
            | panic => simp [he] at hok
            | err => simp [he] at hok
            | ok res =>
              rcases res with ⟨pt, c1, c2, c3⟩
              simp only [he, HrmEval.ok.injEq, Prod.mk.injEq] at hok
              rcases hok with ⟨rfl, _⟩
              exact ⟨hown pt c1 c2 c3 he, rfl, rfl⟩
        · by_cases hb3 : b = 3#8
          · subst hb3
            cases hp : pksmParse body with
            | none => simp [hp] at hok
            | some pm =>
              simp only [hp] at hok
              have hown : ∀ pt c1 c2 c3 c4 c5 c6,
                  handshakeDecPrekeyEval realCrypto.F realPqxdhPrims.K pops sops entries pm rN rD lAddr.1 lAddr.2 [] [] [] [] [] [] [] tape =
                    .ok (pt, c1, c2, c3, c4, c5, c6) → c1 = [] := by
                intro pt c1 c2 c3 c4 c5 c6
                dsimp only [handshakeDecPrekeyEval]
                repeat' split
                all_goals intro he; cases he
                all_goals rfl
              cases he : handshakeDecPrekeyEval realCrypto.F realPqxdhPrims.K pops sops entries pm rN rD lAddr.1 lAddr.2 [] [] [] [] [] [] [] tape with
              | panic => simp [he] at hok
              | err => simp [he] at hok
              | ok res =>
                rcases res with ⟨pt, c1, c2, c3, c4, c5, c6⟩
                simp only [he, HrmEval.ok.injEq, Prod.mk.injEq] at hok
                rcases hok with ⟨rfl, _⟩
                exact ⟨hown pt c1 c2 c3 c4 c5 c6 he, rfl, rfl⟩
          · have hn2 : (b :: body).head? ≠ some 2#8 := fun h => hb2 (Option.some.inj h)
            have hn3 : (b :: body).head? ≠ some 3#8 := fun h => hb3 (Option.some.inj h)
            rw [(cliRun_recv_other_eq (concreteHrmModelOps pops sops initPhys initSlots hrmPhys hrmSlots hrmStack)
              entries rN lAddr.1 rD lAddr.2 (b :: body) tape hres hn2 hn3).2] at hok0
            cases hok0

private theorem entriesReadEquiv_update_nonPub {e₁ e₂ : FsPath → Option FsEntry}
    (heq : EntriesReadEquiv e₁ e₂) {q : FsPath} (hq : q.head? ≠ some "public") (v : List (BitVec 8)) :
    EntriesReadEquiv (Carbon.updateFsEntries e₁ q (some (.file v)))
      (Carbon.updateFsEntries e₂ q (some (.file v))) ∧
    (∀ p, isPublicPath p = true →
      ({ entries := Carbon.updateFsEntries e₁ q (some (.file v)) } : FsState).files p =
        ({ entries := e₁ } : FsState).files p ∧
      ({ entries := Carbon.updateFsEntries e₂ q (some (.file v)) } : FsState).files p =
        ({ entries := e₂ } : FsState).files p) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro p hnp hbk
    unfold FsState.files FsState.getEntry
    cases hn : normalizePath p with
    | nil => rfl
    | cons hd tl =>
      dsimp only [List.isEmpty]
      by_cases hpq : hd :: tl = q
      · have hbeq : (hd :: tl == q) = true := beq_iff_eq.mpr hpq
        simp only [Carbon.updateFsEntries, hbeq, ↓reduceIte]
      · rw [Carbon.updateFsEntries_ne _ _ hpq, Carbon.updateFsEntries_ne _ _ hpq]
        have h1 := heq.1 p hnp hbk
        unfold FsState.files FsState.getEntry at h1
        simpa [hn] using h1
  · intro i
    have hbk_ne : normalizePath (baseKeysFile i) ≠ [] := by
      have hhd := normalizePath_head_slash "last-resort-kyber-pre-keys"
        (toString i.toNat ++ ".base-keys") (by decide) (by decide)
      have hstr : baseKeysFile i = "last-resort-kyber-pre-keys" ++ "/" ++ (toString i.toNat ++ ".base-keys") := by
        unfold baseKeysFile; simp [String.append_assoc]
      intro h; rw [hstr] at h; rw [h] at hhd; simp at hhd
    rw [fsState_files_of_ne_nil _ hbk_ne, fsState_files_of_ne_nil _ hbk_ne]
    by_cases hpq : normalizePath (baseKeysFile i) = q
    · rw [hpq]; left; simp [Carbon.updateFsEntries]
    · rw [Carbon.updateFsEntries_ne _ _ hpq, Carbon.updateFsEntries_ne _ _ hpq]
      have h2 := heq.2 i
      rwa [fsState_files_of_ne_nil _ hbk_ne, fsState_files_of_ne_nil _ hbk_ne] at h2
  · intro p hp
    have hpq : normalizePath p ≠ q := by
      intro h; rw [← h] at hq
      unfold isPublicPath at hp
      cases hn : normalizePath p with
      | nil => simp [hn] at hp
      | cons a tl =>
        rw [hn] at hp hq
        have ha : a = "public" := by
          by_contra hne; simp [hne] at hp
        exact hq (by simp [ha])
    unfold FsState.files FsState.getEntry
    cases hn : normalizePath p with
    | nil => exact ⟨rfl, rfl⟩
    | cons hd tl =>
      rw [hn] at hpq
      dsimp only [List.isEmpty]
      exact ⟨Carbon.updateFsEntries_ne _ _ hpq, Carbon.updateFsEntries_ne _ _ hpq⟩

private theorem commitDir_fsReadEquiv {dirBytes : List (BitVec 8)} {dirStr : String}
    (hne : dirBytes.isEmpty = false) (hstr : cStringOfBytes dirBytes = dirStr)
    (hcomp : ValidComp dirStr) (hnePub : dirStr ≠ "public") (ch : DirChanges) :
    ∀ {e₁ e₂ : FsPath → Option FsEntry},
      EntriesReadEquiv e₁ e₂ →
      CommitDirValid dirBytes e₁ ch →
      CommitDirValid dirBytes e₂ ch ∧
      EntriesReadEquiv (commitDirChanges dirBytes e₁ ch) (commitDirChanges dirBytes e₂ ch) ∧
      (∀ p, isPublicPath p = true →
        ({ entries := commitDirChanges dirBytes e₁ ch } : FsState).files p =
          ({ entries := e₁ } : FsState).files p ∧
        ({ entries := commitDirChanges dirBytes e₂ ch } : FsState).files p =
          ({ entries := e₂ } : FsState).files p) := by
  induction ch with
  | nil => intro _ _ heq _; exact ⟨trivial, heq, fun _ _ => ⟨rfl, rfl⟩⟩
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    intro e₁ e₂ heq ⟨h1, hrest⟩
    have hnp := isPublicPath_storeDir_eff hne hstr hcomp hnePub k
    have h1' : CommitEntryValid e₂ dirBytes k v := by
      unfold CommitEntryValid at h1 ⊢
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h1
      exact ⟨a1, a2, a3, a4, a5, a6, a7,
        (entriesReadEquiv_props heq hnp.1 hnp.2).1.mp a8,
        (ancestorWalkErrno_fsReadEquiv heq hnp.1).mp a9⟩
    have hq_np : (normalizePath (cStringOfBytes (dirEffectivePath dirBytes k))).head? ≠ some "public" := by
      intro h; have hnp1 := hnp.1; unfold isPublicPath at hnp1
      cases hn : normalizePath (cStringOfBytes (dirEffectivePath dirBytes k)) with
      | nil => rw [hn] at h; cases h
      | cons hd tl =>
        rw [hn] at h hnp1; injection h with hh; subst hh; simp at hnp1
    obtain ⟨heq', hpub_step⟩ := entriesReadEquiv_update_nonPub heq hq_np v
    obtain ⟨hrest', heq_fin, hpub_rest⟩ := ih heq' hrest
    refine ⟨⟨h1', hrest'⟩, heq_fin, fun p hp => ?_⟩
    obtain ⟨r1, r2⟩ := hpub_rest p hp
    obtain ⟨s1, s2⟩ := hpub_step p hp
    exact ⟨r1.trans s1, r2.trans s2⟩

private theorem commitStores_fsReadEquiv {e₁ e₂ : FsPath → Option FsEntry} {st' : StoresState}
    (heq : EntriesReadEquiv e₁ e₂)
    (hinv : st'.identityOwn = [] ∧ st'.signed = [] ∧ st'.pubDir = [])
    (hcv : CommitStoresValid e₁ st') :
    CommitStoresValid e₂ st' ∧
    EntriesReadEquiv (commitStoresEntries e₁ st') (commitStoresEntries e₂ st') ∧
    (∀ p, isPublicPath p = true →
      ({ entries := commitStoresEntries e₁ st' } : FsState).files p =
        ({ entries := e₁ } : FsState).files p ∧
      ({ entries := commitStoresEntries e₂ st' } : FsState).files p =
        ({ entries := e₂ } : FsState).files p) := by
  obtain ⟨hown, hsgn, hpub⟩ := hinv
  obtain ⟨h1, h2, _, h4, h5, h6, _⟩ := validComp_storeDirs
  unfold CommitStoresValid at hcv ⊢
  unfold commitStoresEntries
  rw [hown, hsgn, hpub] at hcv ⊢
  simp only [commitDirChanges, CommitDirValid, true_and, and_true] at hcv ⊢
  obtain ⟨htot, hvPeers, hvKot, hvKlr, hvOpk, hvSess⟩ := hcv
  obtain ⟨hvP2, heq1, hp1⟩ := commitDir_fsReadEquiv (by decide)
    cStringOfBytes_static.2.2.2.2.1 h1 (by decide) st'.identityPeers heq hvPeers
  obtain ⟨hvKot2, heq2, hp2⟩ := commitDir_fsReadEquiv (by decide)
    cStringOfBytes_static.2.2.2.2.2.2.2.2.1 h5 (by decide) st'.kyberOneTime heq1 hvKot
  obtain ⟨hvKlr2, heq3, hp3⟩ := commitDir_fsReadEquiv (by decide)
    cStringOfBytes_static.2.2.2.2.2.2.2.2.2.1 h6 (by decide) st'.kyberLastResort heq2 hvKlr
  obtain ⟨hvOpk2, heq4, hp4⟩ := commitDir_fsReadEquiv (by decide)
    cStringOfBytes_static.2.2.2.2.2.2.2.1 h4 (by decide) st'.oneTime heq3 hvOpk
  obtain ⟨hvSess2, heq5, hp5⟩ := commitDir_fsReadEquiv (by decide)
    cStringOfBytes_static.2.2.2.2.2.1 h2 (by decide) st'.sessions heq4 hvSess
  refine ⟨⟨htot, hvP2, hvKot2, hvKlr2, hvOpk2, hvSess2⟩, heq5, fun p hp => ?_⟩
  obtain ⟨a1, b1⟩ := hp1 p hp
  obtain ⟨a2, b2⟩ := hp2 p hp
  obtain ⟨a3, b3⟩ := hp3 p hp
  obtain ⟨a4, b4⟩ := hp4 p hp
  obtain ⟨a5, b5⟩ := hp5 p hp
  exact ⟨a5.trans (a4.trans (a3.trans (a2.trans a1))),
         b5.trans (b4.trans (b3.trans (b2.trans b1)))⟩

private theorem dirReadEquiv_of_entriesReadEquiv {fs₁ fs₂ : FsState}
    (heq : EntriesReadEquiv fs₁.entries fs₂.entries) :
    DirReadEquiv (fsView fs₁) (fsView fs₂) := by
  refine ⟨?_, ?_⟩
  · intro p hnp hbk
    unfold fsView
    have h1 : fs₁.files p = fs₂.files p := heq.1 p hnp hbk
    rw [h1]
  · intro i
    unfold fsView
    split
    · rfl
    · rcases heq.2 i with h | ⟨h1, h2⟩
      · change (match fs₁.files (baseKeysFile i) with | some (.file bs) => some bs | _ => none).getD [] =
            (match fs₂.files (baseKeysFile i) with | some (.file bs) => some bs | _ => none).getD []
        rw [show fs₁.files (baseKeysFile i) = fs₂.files (baseKeysFile i) from h]
      · change (match fs₁.files (baseKeysFile i) with | some (.file bs) => some bs | _ => none).getD [] =
            (match fs₂.files (baseKeysFile i) with | some (.file bs) => some bs | _ => none).getD []
        have h1' : fs₁.files (baseKeysFile i) = none ∨ fs₁.files (baseKeysFile i) = some (.file []) := h1
        have h2' : fs₂.files (baseKeysFile i) = none ∨ fs₂.files (baseKeysFile i) = some (.file []) := h2
        rcases h1' with h1' | h1' <;> rcases h2' with h2' | h2' <;> simp [h1', h2']

private theorem outcomeDirReadEquiv_exited {fs₁ fs₂ fs₁' fs₂' : FsState}
    (c : Nat) (out : List (BitVec 8))
    (heq : EntriesReadEquiv fs₁'.entries fs₂'.entries)
    (hpub : ∀ p, isPublicPath p = true →
      fs₁'.files p = fs₁.files p ∧ fs₂'.files p = fs₂.files p) :
    OutcomeDirReadEquiv (fsView fs₁) (fsView fs₂)
      (.exited c out (fsView fs₁')) (.exited c out (fsView fs₂')) := by
  refine ⟨rfl, rfl, dirReadEquiv_of_entriesReadEquiv heq, fun p hp => ?_⟩
  obtain ⟨h1, h2⟩ := hpub p hp
  unfold fsView
  rw [h1, h2]; exact ⟨rfl, rfl⟩

/-- Plan-3 directory-read-equivalence transfer for `cliExecPre` and `cliExecEval` on any
`init`/`send`/`recv` command (`bundleDir = "bundle"`): given `FsReadEquiv fs₁ fs₂`, `cliExecPre`
transfers verbatim from `fs₁` to `fs₂` and `cliExecEval` produces `OutcomeDirReadEquiv`-matching
outcomes (leaving `public/*` untouched and preserving `DirReadEquiv` on all outputs). -/
theorem cliExec_fsReadEquiv_transfer {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (initPhys initSlots : Nat) (hrmPhys hrmSlots : Nat → Nat) (hrmStack : Nat)
    {cmd : Cmd} {fs₁ fs₂ : FsState} {coins origStdin : List (BitVec 8)}
    (hcmd : (∃ peer, cmd = .init peer bundleDir) ∨
            (∃ peer, cmd = .send peer) ∨
            (∃ peer, cmd = .recv peer))
    (heq : FsReadEquiv fs₁ fs₂)
    (hpre : cliExecPre
      (cliRunDom (concreteHrmModelOps pops sops initPhys initSlots hrmPhys hrmSlots hrmStack))
      (cliRunEval (concreteHrmModelOps pops sops initPhys initSlots hrmPhys hrmSlots hrmStack))
      cmd fs₁.entries coins origStdin) :
    let hops := concreteHrmModelOps pops sops initPhys initSlots hrmPhys hrmSlots hrmStack
    cliExecPre (cliRunDom hops) (cliRunEval hops) cmd fs₂.entries coins origStdin ∧
    OutcomeDirReadEquiv (fsView fs₁) (fsView fs₂)
      (cliExecEval (cliRunEval hops) cmd fs₁ coins origStdin)
      (cliExecEval (cliRunEval hops) cmd fs₂ coins origStdin) := by
  intro hops
  have heqE : EntriesReadEquiv fs₁.entries fs₂.entries := entriesReadEquiv_of_fsReadEquiv heq
  have hrun_eq : ∀ pn pd,
      (cliRunDom hops fs₁.entries (cmdToCallVal cmd pn pd) {} (cmdEffInput cmd origStdin) coins ↔
        cliRunDom hops fs₂.entries (cmdToCallVal cmd pn pd) {} (cmdEffInput cmd origStdin) coins) ∧
      cliRunEval hops fs₁.entries (cmdToCallVal cmd pn pd) {} (cmdEffInput cmd origStdin) coins =
        cliRunEval hops fs₂.entries (cmdToCallVal cmd pn pd) {} (cmdEffInput cmd origStdin) coins := by
    intro pn pd
    have haddr_dvr := (dirValidRead_dirGetOpt_fsReadEquiv heqE [] isPublicPath_static_root.1).1
    have hres_eq := (evalStores_fsReadEquiv heqE).2.2.2.2.2.2.2.2 []
    obtain ⟨hInit, hEnc, hDecS, hDecP⟩ := hrm_fsReadEquiv (pops := pops) (sops := sops) heqE
    obtain ⟨hbDom, hbEval⟩ := bundle_fsReadEquiv heqE
    rcases hcmd with ⟨peer, rfl⟩ | ⟨peer, rfl⟩ | ⟨peer, rfl⟩
    · dsimp only [cmdToCallVal, cmdEffInput]
      unfold cliRunDom cliRunEval hops concreteHrmModelOps; dsimp only
      rw [hres_eq]
      cases resolveOwnAddress? fs₂.entries [] with
      | none => exact ⟨by simp only [haddr_dvr], rfl⟩
      | some lAddr =>
        rcases lAddr with ⟨lName, lDev⟩
        constructor
        · simp only [haddr_dvr, hbDom, hbEval]
          refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun b =>
            imp_congr_right fun _ => (hInit pn pd lName lDev [] [] [] b coins).1
        · rw [hbEval]
          cases readBundleData? fs₂.entries (bytesOfString bundleDir) pd with
          | none => rfl
          | some b =>
            dsimp only
            rw [(hInit pn pd lName lDev [] [] [] b coins).2]
    · dsimp only [cmdToCallVal, cmdEffInput]
      unfold cliRunDom cliRunEval hops concreteHrmModelOps; dsimp only
      rw [hres_eq]
      cases resolveOwnAddress? fs₂.entries [] with
      | none => exact ⟨by simp only [haddr_dvr], rfl⟩
      | some lAddr =>
        rcases lAddr with ⟨lName, lDev⟩
        obtain ⟨h1, h2⟩ := hEnc origStdin pn pd lName lDev [] [] [] coins
        exact ⟨by simp only [haddr_dvr, h1, h2], by dsimp only; rw [h2]⟩
    · dsimp only [cmdToCallVal, cmdEffInput]
      cases hres2 : resolveOwnAddress? fs₂.entries [] with
      | none =>
        unfold cliRunDom cliRunEval hops concreteHrmModelOps; dsimp only
        rw [hres_eq, hres2]; exact ⟨by simp only [haddr_dvr], rfl⟩
      | some lAddr =>
        rcases lAddr with ⟨lName, lDev⟩
        have hres1 : resolveOwnAddress? fs₁.entries [] = some (lName, lDev) := hres_eq.trans hres2
        cases origStdin with
        | nil =>
          unfold cliRunDom cliRunEval hops concreteHrmModelOps; dsimp only
          rw [hres1, hres2]; exact ⟨by simp only [haddr_dvr], rfl⟩
        | cons b body =>
          by_cases hb2 : b = 2#8
          · subst hb2
            obtain ⟨hd1, he1⟩ := cliRun_recv_2 hops fs₁.entries pn lName pd lDev body coins hres1
            obtain ⟨hd2, he2⟩ := cliRun_recv_2 hops fs₂.entries pn lName pd lDev body coins hres2
            rw [hd1, hd2, he1, he2]; dsimp only [hops, concreteHrmModelOps]
            constructor
            · simp only [haddr_dvr]
              exact and_congr_right fun _ => forall_congr' fun sm =>
                imp_congr_right fun _ => (hDecS sm pn pd lName lDev [] [] [] coins).1
            · cases SignalMessage.tryFrom protoSignalCodec body with
              | error _ => rfl
              | ok sm => dsimp only; rw [(hDecS sm pn pd lName lDev [] [] [] coins).2]
          · by_cases hb3 : b = 3#8
            · subst hb3
              obtain ⟨hd1, he1⟩ := cliRun_recv_3 hops fs₁.entries pn lName pd lDev body coins hres1
              obtain ⟨hd2, he2⟩ := cliRun_recv_3 hops fs₂.entries pn lName pd lDev body coins hres2
              rw [hd1, hd2, he1, he2]; dsimp only [hops, concreteHrmModelOps]
              constructor
              · simp only [haddr_dvr]
                exact and_congr_right fun _ => forall_congr' fun pm =>
                  imp_congr_right fun _ => (hDecP pm pn pd lName lDev [] [] [] [] [] [] [] coins).1
              · cases pksmParse body with
                | none => rfl
                | some pm => dsimp only; rw [(hDecP pm pn pd lName lDev [] [] [] [] [] [] [] coins).2]
            · have hn2 : (b :: body).head? ≠ some 2#8 := fun h => hb2 (Option.some.inj h)
              have hn3 : (b :: body).head? ≠ some 3#8 := fun h => hb3 (Option.some.inj h)
              obtain ⟨hd1, he1⟩ := cliRun_recv_other_eq hops fs₁.entries pn lName pd lDev (b :: body) coins hres1 hn2 hn3
              obtain ⟨hd2, he2⟩ := cliRun_recv_other_eq hops fs₂.entries pn lName pd lDev (b :: body) coins hres2 hn2 hn3
              rw [hd1, hd2, he1, he2]
              exact ⟨by simp only [haddr_dvr], rfl⟩
  constructor
  · intro pn pd hp hc hw hns
    obtain ⟨hdom1, hcom1⟩ := hpre pn pd hp hc hw hns
    obtain ⟨hdom_iff, hev_eq⟩ := hrun_eq pn pd
    refine ⟨hdom_iff.mp hdom1, fun st' out hok2 => ?_⟩
    have hok1 : cliRunEval hops fs₁.entries (cmdToCallVal cmd pn pd) {}
        (cmdEffInput cmd origStdin) coins = .ok (st', out) := hev_eq.trans hok2
    have hinv := cliRunEval_empty_st_invariants initPhys initSlots hrmPhys hrmSlots hrmStack
      fs₁.entries _ _ _ hok1
    exact (commitStores_fsReadEquiv heqE hinv (hcom1 st' out hok1)).1
  · unfold cliExecEval
    cases hp : parseCliAddress uuidTryParse (cmdAddrBytes cmd) with
    | none =>
      exact outcomeDirReadEquiv_exited 2 [] heqE (fun _ _ => ⟨rfl, rfl⟩)
    | some p =>
      rcases p with ⟨pn, pd⟩; dsimp only
      by_cases hcap : coins.length ≤ FILE_CAP ∧ cmdWithinStdinCap cmd origStdin = true
      · simp only [hcap]
        by_cases hsend : cmdIsSend cmd = true ∧ maxPlaintextBytes < origStdin.length
        · simp only [hsend]
          exact outcomeDirReadEquiv_exited 1 [] heqE (fun _ _ => ⟨rfl, rfl⟩)
        · simp only [hsend]
          obtain ⟨_, hev_eq⟩ := hrun_eq pn pd
          rw [← hev_eq]
          cases hev : cliRunEval hops fs₁.entries (cmdToCallVal cmd pn pd) {}
              (cmdEffInput cmd origStdin) coins with
          | panic => trivial
          | err => exact outcomeDirReadEquiv_exited 1 [] heqE (fun _ _ => ⟨rfl, rfl⟩)
          | ok res =>
            rcases res with ⟨st', out⟩
            have hcv1 := (hpre pn pd hp hcap.1 hcap.2 hsend).2 st' out hev
            have hinv := cliRunEval_empty_st_invariants initPhys initSlots hrmPhys hrmSlots hrmStack
              fs₁.entries _ _ _ hev
            obtain ⟨_, heq_fin, hpub_fin⟩ := commitStores_fsReadEquiv heqE hinv hcv1
            exact outcomeDirReadEquiv_exited 0 out heq_fin hpub_fin
      · simp only [hcap, ↓reduceIte]
        exact outcomeDirReadEquiv_exited 2 [] heqE (fun _ _ => ⟨rfl, rfl⟩)

/-! ## 5. Address-Parametric `pqInputsFor` & Clause-by-Clause `cliExecEval` Bridges (`OA-1e`) -/

theorem pqInputsFor_files_loadable {aA aB : Address} (hpair : ValidAddressPair aA aB)
    {st : PqParty} (hdom : PqxdhPartyInSpecDomainFor realPEParams aA aB st)
    (cmd : Cmd) {extra : List (String × List (BitVec 8))} (hex : ∀ f ∈ extra, LoadableFile f)
    {coins : List (BitVec 8)} (hc : coins.length < 2 ^ 31) (stdin : List (BitVec 8)) :
    ∀ f ∈ (pqInputsFor realPEParams aA aB st cmd extra coins stdin).files, LoadableFile f := by
  intro f hf; dsimp only [pqInputsFor] at hf; simp only [List.mem_append, List.mem_singleton] at hf
  rcases hf with (he | hx) | rfl
  · exact loadableFiles_encodeDirFor hpair hdom f he
  · exact hex f hx
  · exact loadableFile_coins hc

theorem pqInputsFor_coins_entry (W : PEParams) {aA aB : Address} (hpair : ValidAddressPair aA aB)
    (st : PqParty) (cmd : Cmd)
    {extra : List (String × List (BitVec 8))} (hex : BundleFilesFlatRaw extra)
    (coins stdin : List (BitVec 8)) :
    (initFsState (cliProcessInputs (pqInputsFor W aA aB st cmd extra coins stdin))).entries
      (normalizePath (cStringOfBytes coinsPathBytes)) = some (.file coins) := by
  have hflat := flatTwoTierFiles_pqInputsFor W hpair st cmd hex coins stdin
  have hnorm_c : normalizePath (cStringOfBytes coinsPathBytes) = ["coins"] := by
    rw [cStringOfBytes_static.2.2.2.1]; exact normalizePath_single validComp_rootFiles.2.2.2
  have hfq : MainBridge1.IsFileQueryPath ["coins"] := by
    refine ⟨by simp, fun d hd he => ?_, fun _ he => by simp at he⟩
    rw [List.singleton_inj] at he; subst he
    simp only [MainBridge1.pqTopDirNames, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with h | h | h | h | h | h | h <;> exact absurd h (by decide)
  rw [hnorm_c, initFsState_entries]
  have hfiles_eq : (cliProcessInputs (pqInputsFor W aA aB st cmd extra coins stdin)).files =
      (pqInputsFor W aA aB st cmd extra coins stdin).files := rfl
  rw [hfiles_eq, (filesFold_entries_of_flat hflat _).2.1 ["coins"] hfq]
  have hrev : revLookup (pqInputsFor W aA aB st cmd extra coins stdin).files ["coins"] = some coins := by
    dsimp only [pqInputsFor]; rw [revLookup_append]
    have hc1 : revLookup [(coinsFile, coins)] ["coins"] = some coins := by
      unfold revLookup coinsFile; rw [normalizePath_single validComp_rootFiles.2.2.2]; simp; rfl
    rw [hc1]; rfl
  rw [hrev]

theorem cliExec_initNone_for {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (initPhys initSlots : Nat) (hrmPhys hrmSlots : Nat → Nat) (hrmStack : Nat)
    {aA aB : Address} (hpair : ValidAddressPair aA aB)
    {st : PqParty} (hdom : PqxdhPartyInSpecDomainFor realPEParams aA aB st)
    {files : List (String × List (BitVec 8))} (hflat_f : BundleFilesFlatRaw files)
    (t : List.Vector (BitVec 8) initiateTapeLen)
    (hrd_none : readBundleData?
      (initFsState (cliProcessInputs (pqInitInputsFRawFor realPEParams aA aB st files t))).entries
      (bytesOfString bundleDir) (BitVec.ofNat 8 (addrOfParty aA aB st.party.other).device) = none) :
    let hops := concreteHrmModelOps pops sops initPhys initSlots hrmPhys hrmSlots hrmStack
    let fRaw := pqInitInputsFRawFor realPEParams aA aB st files t
    let fs0 := initFsState (cliProcessInputs fRaw)
    let cmd := Cmd.init (addrOfParty aA aB st.party.other) bundleDir
    cliExecPre (cliRunDom hops) (cliRunEval hops) cmd fs0.entries t.toList [] ∧
    cliExecEval (cliRunEval hops) cmd fs0 t.toList [] = .exited 1 [] (filesOf fRaw.files) := by
  intro hops fRaw fs0 cmd
  have hvPeer : ValidCliAddress (addrOfParty aA aB st.party.other) := by
    cases st.party <;> [exact hpair.2.1; exact hpair.1]
  have hdvr := dirValidRead_pqInputsFor (W := realPEParams) (aA := aA) (aB := aB) (st := st)
    (cmd := cmd) (coins := t.toList) (stdin := []) hpair (by simp [cmd]) hflat_f
  have hres_own := (storesEval_pqInputsFor hpair hdom (cmd := cmd) (coins := t.toList)
    (stdin := []) (by simp [cmd]) hflat_f).1
  have hb_all := bundleAllValidRead_pqInitFor (W := realPEParams) (aA := aA) (aB := aB) (st := st)
    (peer := addrOfParty aA aB st.party.other) (coins := t.toList) (stdin := []) hpair hflat_f
  have ht_cap : t.toList.length ≤ FILE_CAP := by rw [t.toList_length, file_cap_val]; decide
  have hadr := parseCliAddress_validCliAddress hvPeer
  dsimp only [fs0, fRaw, pqInitInputsFRawFor, cmd] at hdvr hres_own hb_all hrd_none ⊢
  constructor
  · intro pn pd hp _ _ _
    dsimp only [cmdAddrBytes] at hp; rw [hadr] at hp
    injection hp with hp'; rcases Prod.mk.inj hp' with ⟨rfl, rfl⟩
    dsimp only [cmdToCallVal, cmdEffInput, cliRunDom, cliRunEval, hops, concreteHrmModelOps]
    rw [hres_own, hrd_none]; exact ⟨⟨hdvr.1 [] nofun, hb_all, nofun⟩, nofun⟩
  · unfold cliExecEval; dsimp only [cmdAddrBytes]; rw [hadr]
    simp only [ht_cap, cmdWithinStdinCap, and_self, ↓reduceIte, cmdIsSend, Bool.false_eq_true, false_and]
    dsimp only [cmdToCallVal, cmdEffInput, cliRunEval, hops, concreteHrmModelOps]
    rw [hres_own, hrd_none, fsView_initFsState]; rfl

theorem cliExec_pqRecvOther_for {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (initPhys initSlots : Nat) (hrmPhys hrmSlots : Nat → Nat) (hrmStack : Nat)
    {aA aB : Address} (hpair : ValidAddressPair aA aB)
    {st : PqParty} (hdom : PqxdhPartyInSpecDomainFor realPEParams aA aB st)
    (c : List (BitVec 8)) (rc : BitVec 256) (hcap : c.length ≤ stdinCapBytes)
    (hn2 : c.head? ≠ some wireWhisper) (hn3 : c.head? ≠ some wirePrekey) :
    let hops := concreteHrmModelOps pops sops initPhys initSlots hrmPhys hrmSlots hrmStack
    let inp := pqRecvInputsFor realPEParams aA aB st c rc
    let fs0 := initFsState (cliProcessInputs inp)
    let cmd := Cmd.recv (addrOfParty aA aB st.party.other)
    cliExecPre (cliRunDom hops) (cliRunEval hops) cmd fs0.entries (keyToBytes32 rc) c ∧
    cliExecEval (cliRunEval hops) cmd fs0 (keyToBytes32 rc) c = .exited 1 [] (filesOf inp.files) := by
  intro hops inp fs0 cmd
  have hvPeer : ValidCliAddress (addrOfParty aA aB st.party.other) := by
    cases st.party <;> [exact hpair.2.1; exact hpair.1]
  have hrc_cap : (keyToBytes32 rc).length ≤ FILE_CAP := by simp [keyToBytes32, file_cap_val]
  have hwin_t : cmdWithinStdinCap cmd c = true := by
    dsimp only [cmdWithinStdinCap, cmd]; rw [stdin_cap_eq]; exact decide_eq_true hcap
  have hadr := parseCliAddress_validCliAddress hvPeer
  have hdvr := dirValidRead_pqInputsFor (W := realPEParams) (aA := aA) (aB := aB) (st := st)
    (cmd := cmd) (coins := keyToBytes32 rc) (stdin := c) hpair nil_dirs_bundle bundleFlat_nil
  have hres_own := (storesEval_pqInputsFor hpair hdom (cmd := cmd) (coins := keyToBytes32 rc)
    (stdin := c) nil_dirs_bundle bundleFlat_nil).1
  dsimp only [fs0, inp, pqRecvInputsFor, cmd] at hwin_t hdvr hres_own ⊢
  obtain ⟨hdom_o, hev_o⟩ := cliRun_recv_other hops _
    (bytesOfString (addrOfParty aA aB st.party.other).name)
    (bytesOfString (addrOfParty aA aB st.party).name)
    (BitVec.ofNat 8 (addrOfParty aA aB st.party.other).device)
    (BitVec.ofNat 8 (addrOfParty aA aB st.party).device) c (keyToBytes32 rc) (hdvr.1 [] nofun) hres_own hn2 hn3
  constructor
  · intro pn pd hp _ _ _
    dsimp only [cmdAddrBytes] at hp; rw [hadr] at hp
    injection hp with hp'; rcases Prod.mk.inj hp' with ⟨rfl, rfl⟩
    dsimp only [cmdToCallVal, cmdEffInput]; rw [hev_o]; exact ⟨hdom_o, nofun⟩
  · unfold cliExecEval; dsimp only [cmdAddrBytes]; rw [hadr]
    simp only [hrc_cap, hwin_t, and_self, ↓reduceIte, cmdIsSend, Bool.false_eq_true, false_and]
    dsimp only [cmdToCallVal, cmdEffInput]; rw [hev_o, fsView_initFsState]; rfl

theorem cliExec_prekey_of_hrm_for {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (initPhys initSlots : Nat) (hrmPhys hrmSlots : Nat → Nat) (hrmStack : Nat)
    {aA aB : Address} (hpair : ValidAddressPair aA aB)
    {st : PqParty} (hdom : PqxdhPartyInSpecDomainFor realPEParams aA aB st)
    {body : List (BitVec 8)} {pm : PreKeySignalMessage} (rc : BitVec 256)
    (hcap : (wirePrekey :: body).length ≤ stdinCapBytes) (hparse : pksmParse body = some pm)
    (hdom_pk : handshakeDecPrekeyDom realCrypto.F realPqxdhPrims.K pops sops
      (initFsState (cliProcessInputs (pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc))).entries
      pm (bytesOfString (addrOfParty aA aB st.party.other).name)
      (BitVec.ofNat 8 (addrOfParty aA aB st.party.other).device)
      (bytesOfString (addrOfParty aA aB st.party).name)
      (BitVec.ofNat 8 (addrOfParty aA aB st.party).device) [] [] [] [] [] [] [] (keyToBytes32 rc)) :
    let hops := concreteHrmModelOps pops sops initPhys initSlots hrmPhys hrmSlots hrmStack
    let inp := pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc
    let fs0 := initFsState (cliProcessInputs inp)
    let cmd := Cmd.recv (addrOfParty aA aB st.party.other)
    let evalRes := handshakeDecPrekeyEval realCrypto.F realPqxdhPrims.K pops sops fs0.entries pm
      (bytesOfString (addrOfParty aA aB st.party.other).name)
      (BitVec.ofNat 8 (addrOfParty aA aB st.party.other).device)
      (bytesOfString (addrOfParty aA aB st.party).name)
      (BitVec.ofNat 8 (addrOfParty aA aB st.party).device) [] [] [] [] [] [] [] (keyToBytes32 rc)
    (∀ st' out, (match evalRes with
       | .panic => HrmEval.panic | .err => .err
       | .ok (pt, c1, c2, c3, c4, c5, c6) =>
         .ok (({ identityOwn := c1, identityPeers := c2, kyberOneTime := c3, kyberLastResort := c4, oneTime := c5, sessions := c6 } : StoresState), pt)) = .ok (st', out) →
      CommitStoresValid fs0.entries st') →
    cliExecPre (cliRunDom hops) (cliRunEval hops) cmd fs0.entries (keyToBytes32 rc) (wirePrekey :: body) ∧
    cliExecEval (cliRunEval hops) cmd fs0 (keyToBytes32 rc) (wirePrekey :: body) =
      match evalRes with
      | .panic => .aborted | .err => .exited 1 [] (filesOf inp.files)
      | .ok (pt, c1, c2, c3, c4, c5, c6) =>
        .exited 0 pt (fsView { fs0 with entries := (commitStoresEntries fs0.entries
          { identityOwn := c1, identityPeers := c2, kyberOneTime := c3, kyberLastResort := c4, oneTime := c5, sessions := c6 }) }) := by
  intro hops inp fs0 cmd evalRes hcom_ok
  have hvPeer : ValidCliAddress (addrOfParty aA aB st.party.other) := by
    cases st.party <;> [exact hpair.2.1; exact hpair.1]
  have hrc_cap : (keyToBytes32 rc).length ≤ FILE_CAP := by simp [keyToBytes32, file_cap_val]
  have hwin_t : cmdWithinStdinCap cmd (wirePrekey :: body) = true := by
    dsimp only [cmdWithinStdinCap, cmd]; rw [stdin_cap_eq]; exact decide_eq_true hcap
  have hadr := parseCliAddress_validCliAddress hvPeer
  have hdvr := dirValidRead_pqInputsFor (W := realPEParams) (aA := aA) (aB := aB) (st := st)
    (cmd := cmd) (coins := keyToBytes32 rc) (stdin := wirePrekey :: body) hpair nil_dirs_bundle bundleFlat_nil
  have hres_own := (storesEval_pqInputsFor hpair hdom (cmd := cmd) (coins := keyToBytes32 rc)
    (stdin := wirePrekey :: body) nil_dirs_bundle bundleFlat_nil).1
  dsimp only [fs0, inp, pqRecvInputsFor, cmd, wirePrekey, evalRes] at hwin_t hdvr hres_own hdom_pk hcom_ok ⊢
  obtain ⟨hdom3, hev3⟩ := cliRun_recv_3 hops _
    (bytesOfString (addrOfParty aA aB st.party.other).name)
    (bytesOfString (addrOfParty aA aB st.party).name)
    (BitVec.ofNat 8 (addrOfParty aA aB st.party.other).device)
    (BitVec.ofNat 8 (addrOfParty aA aB st.party).device) body (keyToBytes32 rc) hres_own
  constructor
  · intro pn pd hp _ _ _
    dsimp only [cmdAddrBytes] at hp; rw [hadr] at hp; injection hp with hp'; rcases Prod.mk.inj hp' with ⟨rfl, rfl⟩
    dsimp only [cmdToCallVal, cmdEffInput]; rw [hdom3, hev3, hparse]; dsimp only [hops, concreteHrmModelOps]
    exact ⟨⟨hdvr.1 [] nofun, fun pm' hpm' => Option.some.inj hpm' ▸ hdom_pk⟩, hcom_ok⟩
  · unfold cliExecEval; dsimp only [cmdAddrBytes]; rw [hadr]
    simp only [hrc_cap, hwin_t, and_self, ↓reduceIte, cmdIsSend, Bool.false_eq_true, false_and]
    dsimp only [cmdToCallVal, cmdEffInput]; rw [hev3, hparse]; dsimp only [hops, concreteHrmModelOps]
    rcases handshakeDecPrekeyEval realCrypto.F realPqxdhPrims.K pops sops
        (initFsState (cliProcessInputs (pqInputsFor realPEParams aA aB st (.recv (addrOfParty aA aB st.party.other)) [] (keyToBytes32 rc) (3#8 :: body)))).entries
        pm (bytesOfString (addrOfParty aA aB st.party.other).name)
        (BitVec.ofNat 8 (addrOfParty aA aB st.party.other).device)
        (bytesOfString (addrOfParty aA aB st.party).name)
        (BitVec.ofNat 8 (addrOfParty aA aB st.party).device) [] [] [] [] [] [] [] (keyToBytes32 rc) with
      _ | _ | ⟨_, _, _, _, _, _, _⟩ <;> [rfl; (rw [fsView_initFsState]; rfl); rfl]

theorem cliExec_pksmParseNone_for {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (initPhys initSlots : Nat) (hrmPhys hrmSlots : Nat → Nat) (hrmStack : Nat)
    {aA aB : Address} (hpair : ValidAddressPair aA aB)
    {st : PqParty} (hdom : PqxdhPartyInSpecDomainFor realPEParams aA aB st)
    (body : List (BitVec 8)) (rc : BitVec 256) (hcap : (wirePrekey :: body).length ≤ stdinCapBytes)
    (hnone : pksmParse body = none) :
    let hops := concreteHrmModelOps pops sops initPhys initSlots hrmPhys hrmSlots hrmStack
    let inp := pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc
    let fs0 := initFsState (cliProcessInputs inp)
    let cmd := Cmd.recv (addrOfParty aA aB st.party.other)
    cliExecPre (cliRunDom hops) (cliRunEval hops) cmd fs0.entries (keyToBytes32 rc) (wirePrekey :: body) ∧
    cliExecEval (cliRunEval hops) cmd fs0 (keyToBytes32 rc) (wirePrekey :: body) =
      .exited 1 [] (filesOf inp.files) := by
  intro hops inp fs0 cmd
  have hvPeer : ValidCliAddress (addrOfParty aA aB st.party.other) := by
    cases st.party <;> [exact hpair.2.1; exact hpair.1]
  have hrc_cap : (keyToBytes32 rc).length ≤ FILE_CAP := by simp [keyToBytes32, file_cap_val]
  have hwin_t : cmdWithinStdinCap cmd (wirePrekey :: body) = true := by
    dsimp only [cmdWithinStdinCap, cmd]; rw [stdin_cap_eq]; exact decide_eq_true hcap
  have hadr := parseCliAddress_validCliAddress hvPeer
  have hdvr := dirValidRead_pqInputsFor (W := realPEParams) (aA := aA) (aB := aB) (st := st)
    (cmd := cmd) (coins := keyToBytes32 rc) (stdin := wirePrekey :: body) hpair nil_dirs_bundle bundleFlat_nil
  have hres_own := (storesEval_pqInputsFor hpair hdom (cmd := cmd) (coins := keyToBytes32 rc)
    (stdin := wirePrekey :: body) nil_dirs_bundle bundleFlat_nil).1
  dsimp only [fs0, inp, pqRecvInputsFor, cmd, wirePrekey] at hwin_t hdvr hres_own ⊢
  obtain ⟨hdom3, hev3⟩ := cliRun_recv_3 hops _
    (bytesOfString (addrOfParty aA aB st.party.other).name)
    (bytesOfString (addrOfParty aA aB st.party).name)
    (BitVec.ofNat 8 (addrOfParty aA aB st.party.other).device)
    (BitVec.ofNat 8 (addrOfParty aA aB st.party).device) body (keyToBytes32 rc) hres_own
  constructor
  · intro pn pd hp _ _ _
    dsimp only [cmdAddrBytes] at hp; rw [hadr] at hp
    injection hp with hp'; rcases Prod.mk.inj hp' with ⟨rfl, rfl⟩
    dsimp only [cmdToCallVal, cmdEffInput]; rw [hdom3, hev3, hnone]
    exact ⟨⟨hdvr.1 [] nofun, nofun⟩, nofun⟩
  · unfold cliExecEval; dsimp only [cmdAddrBytes]; rw [hadr]
    simp only [hrc_cap, hwin_t, and_self, ↓reduceIte, cmdIsSend, Bool.false_eq_true, false_and]
    dsimp only [cmdToCallVal, cmdEffInput]; rw [hev3, hnone, fsView_initFsState]; rfl

theorem cliExec_initFiles_for {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLawsFor pops sops) (initPhys initSlots : Nat)
    (hrmPhys hrmSlots : Nat → Nat) (hrmStack : Nat)
    (X : UnreachedPqxdhPrimitives) {aA aB : Address} (hpair : ValidAddressPair aA aB)
    {st : PqParty} (hdom : PqxdhPartyInSpecDomainFor realPEParams aA aB st)
    (hs_none : st.session = none) {files : List (String × List (BitVec 8))}
    (hflat_f : BundleFilesFlatRaw files) (hcap : BundleReadWithinCap (filesOf files) bundleDir)
    {b : PreKeyBundleFields} (hparse : parseBundleDir (filesOf files) bundleDir = some (publicBundleOf b))
    (t : List.Vector (BitVec 8) initiateTapeLen) :
    let hops := concreteHrmModelOps pops sops initPhys initSlots hrmPhys hrmSlots hrmStack
    let fRaw := pqInitInputsFRawFor realPEParams aA aB st files t
    let fs0 := initFsState (cliProcessInputs fRaw)
    let cmd := Cmd.init (addrOfParty aA aB st.party.other) bundleDir
    cliExecPre (cliRunDom hops) (cliRunEval hops) cmd fs0.entries t.toList [] ∧
    cliExecEval (cliRunEval hops) cmd fs0 t.toList [] =
      pqxdhExpectedOutcomeFor realPEParams aA aB fRaw (pqInitModelFor X realPEParams st b t) := by
  intro hops fRaw fs0 cmd
  have hvPeer : ValidCliAddress (addrOfParty aA aB st.party.other) := by
    cases st.party <;> [exact hpair.2.1; exact hpair.1]
  have hdvr := dirValidRead_pqInputsFor (W := realPEParams) (aA := aA) (aB := aB) (st := st)
    (cmd := cmd) (coins := t.toList) (stdin := []) hpair (by simp [cmd]) hflat_f
  have hres_own := (storesEval_pqInputsFor hpair hdom (cmd := cmd) (coins := t.toList)
    (stdin := []) (by simp [cmd]) hflat_f).1
  have hb_all := bundleAllValidRead_pqInitFor (W := realPEParams) (aA := aA) (aB := aB) (st := st)
    (peer := addrOfParty aA aB st.party.other) (coins := t.toList) (stdin := []) hpair hflat_f
  have hrd := readBundleData?_eq_some_of_parse_publicBundleFor (W := realPEParams) (aA := aA)
    (aB := aB) (st := st) (peer := addrOfParty aA aB st.party.other) (coins := t.toList)
    (stdin := []) hpair hflat_f hcap hparse (BitVec.ofNat 8 (addrOfParty aA aB st.party.other).device)
  have hinit_br := handshakeInitiate_bridge_for hlaws X hpair hdom hs_none hflat_f b t
  have ht_cap : t.toList.length ≤ FILE_CAP := by rw [t.toList_length, file_cap_val]; decide
  have hadr := parseCliAddress_validCliAddress hvPeer
  have hdom_init := handshakeInitDom_of_readBundleData?_for hlaws hpair hdom hs_none hflat_f t hrd
  dsimp only [fs0, fRaw, pqInitInputsFRawFor, cmd] at hdvr hres_own hb_all hrd hinit_br hdom_init ⊢
  constructor
  · intro pn pd hp _ _ _
    dsimp only [cmdAddrBytes] at hp; rw [hadr] at hp; injection hp with hp'; rcases Prod.mk.inj hp' with ⟨rfl, rfl⟩
    dsimp only [cmdToCallVal, cmdEffInput, cliRunDom, cliRunEval, hops, concreteHrmModelOps]; rw [hres_own, hrd]; dsimp only
    refine ⟨⟨hdvr.1 [] nofun, hb_all, fun bd hbd => ?_⟩, fun st' out hok => ?_⟩
    · injection hbd with hbd'; subst hbd'; exact hdom_init
    · rcases hpq : pqInitModelFor X realPEParams st b t with _ | (_ | ⟨st_m, out_m⟩) <;> rw [hpq] at hinit_br
      · rw [hinit_br] at hok; cases hok
      · rw [hinit_br] at hok; cases hok
      · obtain ⟨_, x, g, hev, _, hrec_le⟩ := hinit_br
        rw [hev] at hok; injection hok with h'; rcases Prod.mk.inj h' with ⟨rfl, _⟩
        exact (commit_peer_session_fsView_for (W := realPEParams) (aA := aA) (aB := aB) (st := st)
          (cmd := .init (addrOfParty aA aB st.party.other) bundleDir) (coins := t.toList)
          (stdin := []) hpair (by simp) hflat_f ⟨⟨b.idPub⟩⟩ x g hrec_le).1
  · unfold cliExecEval; dsimp only [cmdAddrBytes]; rw [hadr]
    simp only [ht_cap, cmdWithinStdinCap, and_self, ↓reduceIte, cmdIsSend, Bool.false_eq_true, false_and]
    dsimp only [cmdToCallVal, cmdEffInput, cliRunEval, hops, concreteHrmModelOps]; rw [hres_own, hrd]; dsimp only
    unfold pqxdhExpectedOutcomeFor observe
    rcases hpq : pqInitModelFor X realPEParams st b t with _ | (_ | ⟨st_m, out_m⟩) <;> rw [hpq] at hinit_br
    · rw [hinit_br]; rfl
    · rw [hinit_br]; dsimp only [Option.map]; rw [fsView_initFsState]; rfl
    · obtain ⟨rfl, x, g, hev, rfl, hrec_le⟩ := hinit_br; rw [hev]; dsimp only [Option.map]
      rw [(commit_peer_session_fsView_for (W := realPEParams) (aA := aA) (aB := aB) (st := st)
        (cmd := .init (addrOfParty aA aB st.party.other) bundleDir) (coins := t.toList)
        (stdin := []) hpair (by simp) hflat_f ⟨⟨b.idPub⟩⟩ x g hrec_le).2]

theorem cliExec_pqSend_for {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLawsFor pops sops) (initPhys initSlots : Nat)
    (hrmPhys hrmSlots : Nat → Nat) (hrmStack : Nat)
    {aA aB : Address} (hpair : ValidAddressPair aA aB)
    {st : PqParty} (hdom : PqxdhPartyInSpecDomainFor realPEParams aA aB st)
    (m : List (BitVec 8)) (r : List.Vector (BitVec 8) 64) (_hm_lt : m.length < 2 ^ 32) :
    let hops := concreteHrmModelOps pops sops initPhys initSlots hrmPhys hrmSlots hrmStack
    let inp := pqSendInputsFor realPEParams aA aB st m r
    let fs0 := initFsState (cliProcessInputs inp)
    let cmd := Cmd.send (addrOfParty aA aB st.party.other)
    cliExecPre (cliRunDom hops) (cliRunEval hops) cmd fs0.entries r.toList m ∧
    cliExecEval (cliRunEval hops) cmd fs0 r.toList m =
      if m.length > stdinCapBytes then .exited 2 [] (filesOf inp.files)
      else if m.length > maxPlaintextBytes then .exited 1 [] (filesOf inp.files)
      else pqxdhExpectedOutcomeFor realPEParams aA aB inp
        (pqSendModelFor realPEParams aA aB st m r.toList) := by
  intro hops inp fs0 cmd
  have hvPeer : ValidCliAddress (addrOfParty aA aB st.party.other) := by
    cases st.party <;> [exact hpair.2.1; exact hpair.1]
  have hr_cap : r.toList.length ≤ FILE_CAP := by rw [r.toList_length, file_cap_val]; decide
  have hadr := parseCliAddress_validCliAddress hvPeer
  by_cases hgt_in : m.length > stdinCapBytes
  · have hwin_f : cmdWithinStdinCap cmd m = false := by
      dsimp only [cmdWithinStdinCap, cmd]; rw [stdin_cap_eq]; exact decide_eq_false (by omega)
    refine ⟨fun _ _ _ _ hw _ => (by rw [hwin_f] at hw; cases hw), ?_⟩
    unfold cliExecEval; dsimp only [fs0, cmdAddrBytes, cmd] at hwin_f ⊢; rw [hadr]
    simp only [hwin_f, Bool.false_eq_true, and_false, ↓reduceIte, hgt_in, fsView_initFsState]; rfl
  · have hle_in_cap : m.length ≤ stdinCapBytes := Nat.le_of_not_lt hgt_in
    have hle_in : m.length ≤ STDIN_CAP := by rw [stdin_cap_eq]; exact hle_in_cap
    have hwin_t : cmdWithinStdinCap cmd m = true := by simp [cmdWithinStdinCap, cmd, hle_in]
    by_cases hgt_pt : m.length > maxPlaintextBytes
    · refine ⟨fun _ _ _ _ _ hn => absurd ⟨rfl, hgt_pt⟩ hn, ?_⟩
      unfold cliExecEval; dsimp only [fs0, cmdAddrBytes, cmd]; rw [hadr]
      have hw' : cmdWithinStdinCap (.send (addrOfParty aA aB st.party.other)) m = true := hwin_t
      simp only [hr_cap, hw', and_self, ↓reduceIte, cmdIsSend, hgt_in,
        show maxPlaintextBytes < m.length from hgt_pt, fsView_initFsState]; rfl
    · have hn_gt : ¬ (maxPlaintextBytes < m.length) := hgt_pt
      have hdvr := dirValidRead_pqInputsFor (W := realPEParams) (aA := aA) (aB := aB) (st := st)
        (cmd := cmd) (coins := r.toList) (stdin := m) hpair nil_dirs_bundle bundleFlat_nil
      have hres_own := (storesEval_pqInputsFor hpair hdom (cmd := cmd) (coins := r.toList)
        (stdin := m) nil_dirs_bundle bundleFlat_nil).1
      obtain ⟨hdom_enc, hcm_len, henc_br⟩ := ratchetEnc_bridge_for hlaws hpair hdom m r hle_in_cap
      dsimp only [fs0, inp, pqSendInputsFor, cmd] at hdvr hres_own hdom_enc hcm_len henc_br ⊢
      constructor
      · intro pn pd hp _ _ _
        dsimp only [cmdAddrBytes] at hp; rw [hadr] at hp
        injection hp with hp'; rcases Prod.mk.inj hp' with ⟨rfl, rfl⟩
        dsimp only [cmdToCallVal, cmdEffInput, cliRunDom, cliRunEval, hops, concreteHrmModelOps]
        rw [hres_own]; dsimp only
        refine ⟨⟨hdvr.1 [] nofun, ⟨hdom_enc, fun prev sd otr hls hotr => ?_⟩, hcm_len⟩, fun st' out hok => ?_⟩
        · have hload := evalLoadSession_pqInputsFor hlaws.toCliProtocolPureLawsFor hpair hdom
            (cmd := .send (addrOfParty aA aB st.party.other)) (coins := r.toList) (stdin := m)
            nil_dirs_bundle bundleFlat_nil
          rw [hload] at hls
          cases hs : st.session with
          | none => simp [hs] at hls
          | some xg =>
            rcases xg with ⟨x, g⟩; simp only [hs, Option.map, Option.some.injEq, Prod.mk.injEq] at hls
            rcases hls with ⟨_, rfl⟩
            obtain ⟨⟨g₀, hR, _, hsess⟩, _, _⟩ := hdom.1 x g hs
            rw [hlaws.otrExtract_ofSession x g (hsess ▸ reachPqFor_senderChainClamped hR)] at hotr
            have hpqr : otr.pqrState = g₀.session.pqRatchetState :=
              (otrFromSessionState_pqrState hotr).trans (congrArg SessionState.pqRatchetState hsess.symm)
            refine ⟨hlaws.otrPqrValid_topStateTight _ (hpqr ▸ reachPqFor_topStateTight hR), fun _ => ?_⟩
            have h64 : 64 ≤ r.toList.length := by simp [List.Vector.toList_length]
            by_cases hpan : sendPanicsB (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F) otr.pqrState (coinsTapePad r.toList) = true
            · exact Or.inl hpan
            · right; rw [Bool.not_eq_true] at hpan
              have hpan0 : (pqxdhSpqrSession realPEParams).sendPanics g₀.session.pqRatchetState r.toList = false := by
                rw [sendPanicsB_eq_sendPanicsPureB] at hpan; change sendPanicsPureB _ _ _ _ = false
                unfold sendPanicsPureB at hpan ⊢; rwa [← send_fst_coinsTapePad_64 _ _ _ _ h64, ← hpqr]
              have hsm := reachPqFor_spqr_send_some_or_panic hR h64 hpan0
              change ((toSpqrModel _ _).send _ _).isSome = true at hsm ⊢
              unfold toSpqrModel at hsm ⊢; dsimp only at hsm ⊢; rwa [send_fst_coinsTapePad_64 _ _ _ _ h64, hpqr]
        · rcases hpq : pqSendModelFor realPEParams aA aB st m r.toList with _ | (_ | ⟨st_m, wire⟩) <;>
            rw [hpq] at henc_br
          · rw [henc_br] at hok; cases hok
          · rw [henc_br] at hok; cases hok
          · obtain ⟨_, remIk, x, g', hev, _, _, hrec_le⟩ := henc_br
            rw [hev] at hok; injection hok with h'; rcases Prod.mk.inj h' with ⟨rfl, _⟩
            exact (commit_peer_session_fsView_for (W := realPEParams) (aA := aA) (aB := aB) (st := st)
              (cmd := .send (addrOfParty aA aB st.party.other)) (coins := r.toList) (stdin := m)
              hpair nil_dirs_bundle bundleFlat_nil remIk x g' hrec_le).1
      · unfold cliExecEval; dsimp only [cmdAddrBytes]; rw [hadr]
        have hw' : cmdWithinStdinCap (.send (addrOfParty aA aB st.party.other)) m = true := hwin_t
        simp only [hr_cap, hw', and_self, ↓reduceIte, cmdIsSend, true_and, hn_gt, hgt_in]
        dsimp only [cmdToCallVal, cmdEffInput, cliRunEval, hops, concreteHrmModelOps]
        rw [hres_own]; dsimp only
        unfold pqxdhExpectedOutcomeFor observe
        rcases hpq : pqSendModelFor realPEParams aA aB st m r.toList with _ | (_ | ⟨st_m, wire⟩) <;>
          rw [hpq] at henc_br
        · rw [henc_br]; rfl
        · rw [henc_br]; dsimp only [Option.map]; rw [fsView_initFsState]; rfl
        · obtain ⟨cm, remIk, x, g', hev, hwire, rfl, hrec_le⟩ := henc_br
          rw [hev]; dsimp only [Option.map]; rw [hwire]
          have hcom := (commit_peer_session_fsView_for (W := realPEParams) (aA := aA) (aB := aB)
            (st := st) (cmd := .send (addrOfParty aA aB st.party.other)) (coins := r.toList)
            (stdin := m) hpair nil_dirs_bundle bundleFlat_nil remIk x g' hrec_le).2
          rw [hcom]

theorem cliExec_pqRecvWhisper_for {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLawsFor pops sops)
    (initPhys initSlots : Nat) (hrmPhys hrmSlots : Nat → Nat) (hrmStack : Nat)
    {aA aB : Address} (hpair : ValidAddressPair aA aB)
    {st : PqParty} (hdom : PqxdhPartyInSpecDomainFor realPEParams aA aB st)
    (body : List (BitVec 8)) (rc : BitVec 256) (hcap : (wireWhisper :: body).length ≤ stdinCapBytes) :
    let hops := concreteHrmModelOps pops sops initPhys initSlots hrmPhys hrmSlots hrmStack
    let inp := pqRecvInputsFor realPEParams aA aB st (wireWhisper :: body) rc
    let fs0 := initFsState (cliProcessInputs inp)
    let cmd := Cmd.recv (addrOfParty aA aB st.party.other)
    cliExecPre (cliRunDom hops) (cliRunEval hops) cmd fs0.entries (keyToBytes32 rc) (wireWhisper :: body) ∧
    cliExecEval (cliRunEval hops) cmd fs0 (keyToBytes32 rc) (wireWhisper :: body) =
      pqxdhExpectedOutcomeFor realPEParams aA aB inp
        (pqRecvWhisperModelFor realPEParams aA aB st body rc) := by
  intro hops inp fs0 cmd
  have hvPeer : ValidCliAddress (addrOfParty aA aB st.party.other) := by
    cases st.party <;> [exact hpair.2.1; exact hpair.1]
  have hrc_cap : (keyToBytes32 rc).length ≤ FILE_CAP := by simp [keyToBytes32, file_cap_val]
  have hwin_t : cmdWithinStdinCap cmd (wireWhisper :: body) = true := by
    dsimp only [cmdWithinStdinCap, cmd]; rw [stdin_cap_eq]; exact decide_eq_true hcap
  have hbody_le : body.length ≤ stdinCapBytes := by simp only [List.length_cons] at hcap; omega
  have hadr := parseCliAddress_validCliAddress hvPeer
  have hdvr := dirValidRead_pqInputsFor (W := realPEParams) (aA := aA) (aB := aB) (st := st)
    (cmd := cmd) (coins := keyToBytes32 rc) (stdin := wireWhisper :: body) hpair nil_dirs_bundle bundleFlat_nil
  have hres_own := (storesEval_pqInputsFor hpair hdom (cmd := cmd) (coins := keyToBytes32 rc)
    (stdin := wireWhisper :: body) nil_dirs_bundle bundleFlat_nil).1
  dsimp only [fs0, inp, pqRecvInputsFor, cmd, wireWhisper] at hwin_t hdvr hres_own ⊢
  obtain ⟨hdom2, hev2⟩ := cliRun_recv_2 hops _
    (bytesOfString (addrOfParty aA aB st.party.other).name)
    (bytesOfString (addrOfParty aA aB st.party).name)
    (BitVec.ofNat 8 (addrOfParty aA aB st.party.other).device)
    (BitVec.ofNat 8 (addrOfParty aA aB st.party).device) body (keyToBytes32 rc) hres_own
  constructor
  · intro pn pd hp _ _ _
    dsimp only [cmdAddrBytes] at hp; rw [hadr] at hp
    injection hp with hp'; rcases Prod.mk.inj hp' with ⟨rfl, rfl⟩
    dsimp only [cmdToCallVal, cmdEffInput, wireWhisper]
    rw [hdom2, hev2]; dsimp only [hops, concreteHrmModelOps]
    refine ⟨⟨hdvr.1 [] nofun, fun sm htf => (ratchetDecSignal_bridge_for hlaws hpair hdom rc hbody_le htf).1⟩,
      fun st' out hok => ?_⟩
    rcases htf : SignalMessage.tryFrom protoSignalCodec body with _ | sm <;> rw [htf] at hok
    · cases hok
    · dsimp only at hok
      have hbr := (ratchetDecSignal_bridge_for hlaws hpair hdom rc hbody_le htf).2
      dsimp only [pqRecvInputsFor, wireWhisper] at hbr
      rcases hpq : pqRecvWhisperModelFor realPEParams aA aB st body rc with _ | (_ | ⟨st_m, pt⟩) <;>
        rw [hpq] at hbr
      · rw [hbr] at hok; cases hok
      · rw [hbr] at hok; cases hok
      · obtain ⟨remIk, x, g', hev, _, hrec_le⟩ := hbr
        rw [hev] at hok; injection hok with h'; rcases Prod.mk.inj h' with ⟨rfl, _⟩
        exact (commit_peer_session_fsView_for (W := realPEParams) (aA := aA) (aB := aB) (st := st)
          (cmd := .recv (addrOfParty aA aB st.party.other)) (coins := keyToBytes32 rc)
          (stdin := 2#8 :: body) hpair nil_dirs_bundle bundleFlat_nil remIk x g' hrec_le).1
  · unfold cliExecEval; dsimp only [cmdAddrBytes]; rw [hadr]
    simp only [hrc_cap, hwin_t, and_self, ↓reduceIte, cmdIsSend, Bool.false_eq_true, false_and]
    dsimp only [cmdToCallVal, cmdEffInput]; rw [hev2]; dsimp only [hops, concreteHrmModelOps]
    rcases htf : SignalMessage.tryFrom protoSignalCodec body with _ | sm
    · have hmod_err : pqRecvWhisperModelFor realPEParams aA aB st body rc = some none := by
        unfold pqRecvWhisperModelFor; cases st.session <;> simp [htf]
      rw [hmod_err]; unfold pqxdhExpectedOutcomeFor observe; dsimp only [Option.map]
      rw [fsView_initFsState]; rfl
    · dsimp only
      have hbr := (ratchetDecSignal_bridge_for hlaws hpair hdom rc hbody_le htf).2
      dsimp only [pqRecvInputsFor, wireWhisper] at hbr
      unfold pqxdhExpectedOutcomeFor observe
      rcases hpq : pqRecvWhisperModelFor realPEParams aA aB st body rc with _ | (_ | ⟨st_m, pt⟩) <;>
        rw [hpq] at hbr
      · rw [hbr]; rfl
      · rw [hbr]; dsimp only [Option.map]; rw [fsView_initFsState]; rfl
      · obtain ⟨remIk, x, g', hev, rfl, hrec_le⟩ := hbr
        rw [hev]; dsimp only [Option.map]
        have hcom := (commit_peer_session_fsView_for (W := realPEParams) (aA := aA) (aB := aB)
          (st := st) (cmd := .recv (addrOfParty aA aB st.party.other)) (coins := keyToBytes32 rc)
          (stdin := 2#8 :: body) hpair nil_dirs_bundle bundleFlat_nil remIk x g' hrec_le).2
        rw [hcom]

end LibsignalBinary.Proofs.Cli.MainBridge8
