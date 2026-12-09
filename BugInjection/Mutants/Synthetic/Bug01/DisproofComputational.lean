/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.ComputationalDisproof
public import GeneratedLean.BugInjectionMutant
public meta import GeneratedLean.BugInjectionMutant
import ProofLib
import VerifiedLibraries.MuslRust
import VerifiedLibraries.Mallocng
import LibsignalBinary.Proofs.LinkBase
import LibsignalBinary.Proofs.Runtime.Top
import LibsignalBinary.Proofs.Wire.Top
import LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures
import LibsignalBinary.Proofs.Spqr.Spec
import LibsignalBinary.Proofs.Spqr.Gf16Accel
import LibsignalBinary.Proofs.Protocol.SessionEncode1
import LibsignalBinary.Proofs.Protocol.SessionRecord1
import LibsignalBinary.Proofs.Protocol.PoolAlloc3
import LibsignalBinary.Proofs.Protocol.PoolAlloc5a
import LibsignalBinary.Proofs.Protocol.PoolAlloc4d
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5
import LibsignalBinary.Proofs.Cli.Coins
import LibsignalBinary.Proofs.Cli.IoDefs
import LibsignalBinary.Proofs.Cli.Parse
import LibsignalBinary.Proofs.Cli.Stores1
import LibsignalBinary.Proofs.Cli.HrmSpecs
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a
import LibsignalBinary.Proofs.Cli.Handshake
import LibsignalBinary.Proofs.Cli.Ratchet
import LibsignalBinary.Proofs.Cli.MainRun
import LibsignalBinary.Proofs.Cli.MainExec
import LibsignalBinary.Proofs.Cli.MainExecStartup1
import LibsignalBinary.Proofs.Cli.MainExecStartup2
import LibsignalBinary.Proofs.Cli.MainExecStartup
import LibsignalBinary.Proofs.Cli.MainBridge2
import LibsignalBinary.Proofs.Cli.MainBridge8
import LibsignalBinary.Proofs.Cli.MainDeps
import LibsignalBinary.Proofs.Cli.LinkBudgets
import LibsignalBinary.Proofs.Cli.LinkExtExtraProjections
import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv
import LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3
import LibsignalBinary.Proofs.Cli.LinkExtSpqrSend
import LibsignalBinary.Proofs.Cli.LinkExtProtocol1
import LibsignalBinary.Proofs.Cli.LinkExtProtocol
import BugInjection.Proofs.Computational.Tier1b.RoundtripRefute
import BugInjection.Proofs.Computational.Tier1b.MutantStartup
import BugInjection.Proofs.Computational.Tier1b.Bug01Witness
import BugInjection.Proofs.Computational.Bug01.Carve
import BugInjection.Proofs.Computational.Bug01.SignalMessageNew

/-!
# Computational Disproof of `Synthetic/Bug01` (`synthetic-addr-key-leak`)

Unconditionally proves `BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes`
(`0` `sorry`, standard axioms only) on the stock-linked AArch64 `libsignal-cli` mutant ELF for
`synthetic-addr-key-leak` (`SignalMessage::new` writes the 32-byte MAC key into the protobuf
`addresses` field instead of `serialize_addresses(sender, recipient)`).

## Proof Structure
1. **Static ELF64 carving (`Bug01.Carve`):** carves `mutantCliElfBytes` against the mutant
   `place-elf` placement `bug01Pl`, aliasing the 24 recompiled `Protocol` atoms and transferring
   the 4 byte-identical functions (`compute_mac`, `PreKeySignalMessage::new`, `encoded_len`×2).
2. **Patched machine-code contract (`Bug01.SignalMessageNew`):** proves `bug01_signal_message_new_ok`
   matching `signalMessageNewCallSpec` with `smBuild := bug01SignalMessageNew realCrypto.F`.
3. **Whole-process execution (`MutantStartup` + `MainExec`):** reuses `Cli` (`Handshake`,
   `Ratchet`, `MainRun`, `MainExec`) with `allowSampleNttExcuse := False`,
   `allowSignalMsgVerifyMac := False`, and `spqrRecvTerminates := fun _ _ => False` to drive
   `_start → __init_libc → .init_array → main → .fini_array → exit` on `bug01SendInp`,
   establishing unconditional `cliRun elf bug01SendInp = some oBug`.
4. **Pure separation (`Bug01Witness` + `RoundtripRefute`):** the 32-byte leaked MAC key produces
   a strictly shorter `PreKeySignalMessage` wire body than the 36-byte serialized addresses, so
   `oBug ≠ pqxdhExpectedOutcome realPEParams bug01SendInp ...`, refuting `CliPqxdhElfCorrect`.
-/

@[expose] public section

set_option autoImplicit false

namespace BugInjection.Mutants.Synthetic.Bug01.DisproofComputational

open Arm64
open Arm64.Process (bytesOfString initFsState)
open AtomSep (
  SepProp Entails VaGranularity emp stdoutStream stderrStream fsEntries
  false_elim pure_elim pure_intro pure_sepConj_elim_left pure_sepConj_intro_left
  sepExists_intro sepExists_elim sepConj_emp sepConj_mono sepConj_mono_right
  sepConj_elim_left sepExists_sepConj_left
)
open AtomSep.Process (execveArgvPtr)
open VerifiedLibraries.MuslRust (builtin_tlsAtom)
open VerifiedLibraries.MuslRust.Pure (copyTlsTp8)
open CryptoVerification.BugInjection (
  mutantCliElfBytes mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes
  mutantCliBinTlsVaddr mutantCliBinTlsIdx
)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open CryptoVerification.SignalSession (
  Cmd Outcome OutcomeMatchesProcess cliProcessInputs cliRun fsView
  maxPlaintextBytes partyAddress realCrypto realPEParams realPqxdhPrims
)
open LibsignalBinary.Proofs.Runtime.StartupCli.Defs (transparentArgvPairs)
open LibsignalBinary.Proofs.Runtime.StartupCli.Top (transparent_argvPtr_tail_bound)
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (sessEnc)
open LibsignalBinary.Proofs.Protocol.SessionRecord1 (sessDec)
open LibsignalBinary.Proofs.Protocol.PoolAlloc3 (PoolSerializeBounded)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (PoolDeserializeBounded)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4d (abiCallOk_conseq)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5 (smNewStackNeed)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (parseCliAddress CliHwStorageInv)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  CliHrmContracts cliAllLoadedCtx_to_parse cliAllLoadedCtx_to_stores
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate0 (handshakeInitPhys handshakeInitSlots)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (
  handshakeDecPrekeyPhys handshakeDecPrekeySlots
)
open LibsignalBinary.Proofs.Cli.RatchetDefs (ratchetPhys ratchetSlots)
open LibsignalBinary.Proofs.Cli.MainRunDefs (
  cliRunDom cliRunEval cliRunPhys cliRunSlots cliRunStack
)
open LibsignalBinary.Proofs.Cli.MainExecDefs (
  coinsPathBytes commitStoresEntries mainStackNeed MainCalleeDeps
)
open LibsignalBinary.Proofs.Cli.MainExecStartup1 (
  cliInputs0 cliInputs0_valid cli_loadState_sp_and_cap
  transparentArgvPairs_cliInputs0_length transparentArgvPairs_cliInputs0_snd
)
open LibsignalBinary.Proofs.Cli.MainExecStartup2 (
  CliAbortEnv CliAbortTidEnv CliAbortRunEnv CliAbortPre
  cliAbortTidEnv_to_runEnv cliAbortRunEnv_with_fsEntries
  CliMainStartupCtx CliMainSpatialPre
)
open LibsignalBinary.Proofs.Cli.MainExecStartup (cliShaHwStorageInv cliMkMallocngGib2)
open LibsignalBinary.Proofs.Cli.MainBridge2 (
  parseCliAddress_validCliAddress validCliAddress_of_pair
)
open LibsignalBinary.Proofs.Cli.MainBridge8 (
  cliExecEval mainValidPhys_default_le mainValidSlots_default_le
  pqCmd_argv_valid_for pqInputs_dirs_loadable pqInputsFor_files_loadable pqInputsFor_coins_entry
)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  pqSendInputsFor_partyAddress pqxdhPartyInSpecDomainFor_partyAddress_iff
  validAddressPair_partyAddress
)
open LibsignalBinary.Proofs.Cli.MainDeps (
  CliExternalSubsystemDeps hrmStack_bounds
  mkCliParseExtDeps mkCliStoresExtDeps mkCliExtStoresSpqr
)
open LibsignalBinary.Proofs.Cli.LinkBudgets (
  cliAddEpochMaxPhys cliAddEpochMaxSlots cliCallocStack cliDecodeMaxPhys cliDecodeMaxSlots
  cliHookStack cliKeyCodecPhys cliKeyCodecSlots cliOtrMaxPhys cliOtrMaxSlots
  cliSessCodecPhys cliSessCodecSlots cliSpqrSendBudgets
  cli_add_phys_le cli_add_slots_le cli_dec_phys_le cli_dec_slots_le
  cli_otr_phys_le cli_otr_slots_le cli_phys_gib2_le cli_slots_gib2_le cli_stack_main_le
)
open LibsignalBinary.Proofs.Cli.LinkExtExtraProjections (
  cliRuntimeFmtPlacement_of_full nonProtocol_to_cliRuntimeFmt
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  cliPanicLocContracts_of_nonProtocol cliStartupPlacement_of_full
  cli_memcpy_uninit_of_nonProtocol cli_memset_uninit_of_nonProtocol
  nonProtocol_to_cliAll nonProtocol_to_core nonProtocol_to_runtime nonProtocol_to_wire
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3 (
  cli_spqr_initial_state_b2a_bounded_of_nonProtocol cli_spqr_initial_state_of_nonProtocol
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrSend (
  cliSpqrSendExtDeps_of_nonProtocol cliSpqrSendPanicExtDeps_of_nonProtocol
  cli_sha256_compress_of_nonProtocol
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (
  mainCtx_to_loaded mainCtx_to_mCtx mainCtx_to_maxLogOff
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (
  cliExtProtocol_of_nonProtocol cli_decode_varint_slow_of_nonProtocol
  cli_identity_key_decode_of_nonProtocol cli_identity_key_pair_try_from_of_nonProtocol
  cli_kem_pub_key_len_of_nonProtocol cli_pre_key_record_deserialize_of_nonProtocol
  cli_protocolExtWire_of_nonProtocol cli_protocol_addr_fmt_of_nonProtocol
  cli_public_key_eq_of_nonProtocol cli_public_key_serialize_of_nonProtocol
  cli_service_id_parse_of_nonProtocol cli_session_record_deserialize_of_nonProtocol
  cli_session_record_serialize_of_nonProtocol
)
open BugInjection.Proofs.Computational.Tier1b.RoundtripRefute (
  binaryRefinementRefuted_of_send_ne
)
open BugInjection.Proofs.Computational.Tier1b.MutantStartup (
  MutantCliStartupPlacement cliAllLoadedCtx_to_mutantStartupCli cli_mutant_runsTo_of_main_gib2
)
open BugInjection.Proofs.Computational.Tier1b.Bug01Witness (
  bug01Hops bug01HrmStack bug01Plaintext bug01ProtocolOps bug01SendInp bug01SendInp_argv
  bug01SendSeed bug01SignalMessageNew bug01StA1 bug01StoresSpqrOps bug01_send_exec_and_ne
  bug01_stA1_in_domain
)
open BugInjection.Proofs.Computational.Bug01.Carve (
  bug01FullPlacement bug01LoadedCtx bug01Pl bug01TlsLayout bug01WritableInit
  bug01_carve_static bug01_cliHrm_loaded_ok bug01_cliHandshakeInit_loaded_ok
  bug01_cliStoresDirPut_ok bug01_cliTryDecrypt_loaded_ok bug01_computeMac_loaded_ok bug01_edwardsTorsionFree_ok
  bug01_findRecvChain_ok bug01_mutantSmNew_loaded_ok bug01_nonProtocol_loaded_ok bug01_parse_ok
  bug01_pqxdhCanon_ok bug01_protocolCodecsCore_ok bug01_protocolCoreSubCtxs_ok
  bug01_protocolRatchetPqxdh_ok bug01_protocolSession_ok bug01_ratchetPanicLoc_ok
  bug01_sessionSerialize_ok bug01_setSessionState_ok bug01_writable_ok
)
open BugInjection.Proofs.Computational.Bug01.SignalMessageNew (
  bug01_signal_message_new_ok
)

-- Guard against building against any image or ELF other than `synthetic-addr-key-leak`.
#guard CryptoVerification.BugInjection.mutant == "synthetic-addr-key-leak"
#guard CryptoVerification.BugInjection.sessionCodeSha256 !=
  CryptoVerification.BugInjection.cleanCodeSha256
#guard CryptoVerification.BugInjection.mutantCliElfSha256 !=
  CryptoVerification.BugInjection.cleanCliElfSha256

private theorem list_getElem_congr {α : Type} {l1 l2 : List α} (h : l1 = l2) (k : Nat)
    (hk1 : k < l1.length) (hk2 : k < l2.length) : l1[k] = l2[k] := by
  subst h; rfl

set_option maxRecDepth 4000000 in
/-- **The computational disproof**: unconditionally refutes `CliPqxdhElfCorrect`
(`BinaryRefinementRefuted`) on `Synthetic/Bug01`'s stock-linked mutant ELF. -/
theorem disproof : BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes := by
  obtain ⟨elf, hparse, hwf, hentry, hphdr, hphent, hphnum, hbrk⟩ := bug01_parse_ok
  let cmd : Cmd := .send (partyAddress .B)
  let fs0 := initFsState (cliProcessInputs bug01SendInp)
  let oBug : Outcome := cliExecEval (cliRunEval bug01Hops) cmd fs0
    bug01SendSeed.toList bug01Plaintext
  obtain ⟨hpre_exec, hne_out⟩ := bug01_send_exec_and_ne
  have hpair := validAddressPair_partyAddress
  have hvB := validCliAddress_of_pair hpair .B
  obtain ⟨hascii, hfit, hparse_addr⟩ := pqCmd_argv_valid_for hvB cmd (Or.inr (Or.inl rfl))
  have hascii_inp : ∀ a ∈ bug01SendInp.argv, CryptoVerification.SignalSession.PrintableAsciiArg a := by
    rw [bug01SendInp_argv]; exact hascii
  have hfit_inp : CryptoVerification.SignalSession.ArgvFitsInitialStack bug01SendInp.argv := by
    rw [bug01SendInp_argv]; exact hfit
  have hdomFor := (pqxdhPartyInSpecDomainFor_partyAddress_iff).mpr bug01_stA1_in_domain
  have hdirs : ∀ d ∈ bug01SendInp.dirs, CryptoVerification.SignalSession.LoadablePath d :=
    pqInputs_dirs_loadable realPEParams bug01StA1 cmd [] bug01SendSeed.toList bug01Plaintext
      (by intro _ h; cases h)
  have hfiles : ∀ f ∈ bug01SendInp.files,
      LibsignalBinary.Proofs.SignalSession.Cli.Parity.LoadableFile f := by
    have hEq := pqSendInputsFor_partyAddress realPEParams bug01StA1 bug01Plaintext bug01SendSeed
    change ∀ f ∈ (CryptoVerification.SignalSession.pqSendInputs realPEParams bug01StA1
      bug01Plaintext bug01SendSeed).files, _
    rw [← hEq]
    exact pqInputsFor_files_loadable hpair hdomFor cmd (by intro _ h; cases h)
      (by decide) bug01Plaintext
  have hcoins_ent : fs0.entries
      (Arm64.normalizePath (AtomSep.cStringOfBytes coinsPathBytes)) =
      some (.file bug01SendSeed.toList) := by
    have hEq := pqSendInputsFor_partyAddress realPEParams bug01StA1 bug01Plaintext bug01SendSeed
    dsimp only [fs0, bug01SendInp]
    rw [← hEq]
    exact pqInputsFor_coins_entry realPEParams hpair bug01StA1 cmd (extra := [])
      (by intro _ h; cases h) bug01SendSeed.toList bug01Plaintext
  let rName := bytesOfString (partyAddress .B).name
  let rDev := BitVec.ofNat 8 (partyAddress .B).device
  let v : LibsignalBinary.Proofs.Cli.MainExec.ValidCliArgv := .send (partyAddress .B).text
  have hparse_v : parseCliAddress uuidTryParse v.addrBytes = some (rName, rDev) := hparse_addr
  let t : List (BitVec 8) × (FsPath → Option FsEntry) × Bool :=
    match cliRunEval bug01Hops fs0.entries (.send rName rDev) {}
        bug01Plaintext bug01SendSeed.toList with
    | .panic => ([], fs0.entries, true)
    | .err => ([], fs0.entries, false)
    | .ok (st', out) => (out, commitStoresEntries fs0.entries st', false)
  let hplStart := cliStartupPlacement_of_full bug01FullPlacement
  let hplFmt := cliRuntimeFmtPlacement_of_full bug01FullPlacement
  let hplMut : MutantCliStartupPlacement bug01Pl 0x241a70#64 :=
    { startup := bug01FullPlacement.startup, mallocng := bug01FullPlacement.mallocng,
      cliAll := hplStart.cliAll, entry_eq := bug01FullPlacement.entry_eq,
      entry_ge_mmap_min := bug01FullPlacement.entry_ge_mmap_min,
      reg_frame_zero := bug01FullPlacement.reg_frame_zero,
      cxa_fin_zero := bug01FullPlacement.cxa_fin_zero,
      dereg_frame_zero := bug01FullPlacement.dereg_frame_zero,
      init_arr0 := bug01FullPlacement.init_arr0, init_arr1 := bug01FullPlacement.init_arr1,
      init_arr2 := bug01FullPlacement.init_arr2, fini_arr0 := bug01FullPlacement.fini_arr0,
      sym_errno := hplStart.sym_errno, sym_getauxval := hplStart.sym_getauxval,
      ven_getauxval_errno := hplStart.ven_getauxval_errno, sym_memset := hplStart.sym_memset }
  have hrt := LibsignalBinary.Proofs.Runtime.Top.runtime_satisfies bug01FullPlacement.runtime
  have hwire := LibsignalBinary.Proofs.Wire.Top.wire_satisfies bug01FullPlacement.wire
  have hfmt_load : bug01LoadedCtx ⊢ LibsignalBinary.Proofs.Cli.LinkExtProtocol1.CliRuntimeFmtCtx bug01Pl :=
    nonProtocol_to_cliRuntimeFmt bug01_nonProtocol_loaded_ok
  have hrun_res := cli_mutant_runsTo_of_main_gib2 (elf := elf) (i := bug01SendInp) (o := oBug)
    (finalOut := t.1) (finalEntries := t.2.1) hplMut bug01TlsLayout hwf hentry hphdr hphent hphnum
    hbrk hascii_inp hfit_inp hdirs hfiles (fun _ hl => bug01_carve_static hparse hl)
    (nonProtocol_to_core bug01_nonProtocol_loaded_ok)
    (Entails.trans (nonProtocol_to_cliAll bug01_nonProtocol_loaded_ok) cliAllLoadedCtx_to_mutantStartupCli)
    bug01_writable_ok
    fun s0 hload γ lseFlag featWord _hnz => ?_
  · exact binaryRefinementRefuted_of_send_ne hparse bug01StA1 bug01_stA1_in_domain bug01Plaintext
      (by decide) bug01SendSeed hrun_res.2 hne_out
  · let Q0 : Outcome → Prop := (· = oBug)
    let onExit := fun out => ∃ o, Q0 o ∧ OutcomeMatchesProcess o out
    let tp := copyTlsTp8 (bug01Pl.atomAddr builtin_tlsAtom.id)
    let m := cliMkMallocngGib2 hplStart s0.sp bug01SendInp Q0 0x200040#64 9 γ
    let mainCtx := CliMainStartupCtx m (bug01LoadedCtx ∗ emp) s0.sp bug01SendInp
      0x200040#64 0x241a70#64 tp 9 lseFlag featWord
    let abortEnv := CliAbortEnv bug01Pl tp mutantCliBinPtTlsInitBytes
    let abortTidEnv := CliAbortTidEnv bug01Pl Q0 tp mutantCliBinPtTlsInitBytes
    have hload_proj : mainCtx ⊢ bug01LoadedCtx := by
      dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
    have hnp : mainCtx ⊢ LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv.CliNonProtocolLoaded
        bug01Pl 0x200040#64 mutantCliBinTlsVaddr mutantCliBinPhdrBytes
        mutantCliBinPtTlsInitBytes :=
      Entails.trans hload_proj bug01_nonProtocol_loaded_ok
    have hcli_ctx : mainCtx ⊢ LibsignalBinary.Proofs.LinkBase.CliAllLoadedCtx bug01Pl :=
      nonProtocol_to_cliAll hnp
    have hm_ctx : mainCtx ⊢ m.Ctx := mainCtx_to_mCtx
    have hlse : mainCtx ⊢ AtomSep.ptsToU8 (bug01Pl.symAddr "__aarch64_have_lse_atomics")
        .discarded lseFlag := by
      dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
    have hms : m.mallocStackNeed = 4880 := rfl
    have hfs : m.freeStackNeed = 1680 := rfl
    have hproto : LibsignalBinary.Proofs.Cli.ExtDepsProtocol.CliExtProtocol
        onExit bug01Pl mainCtx m realCrypto.F realPqxdhPrims.K bug01ProtocolOps
        (CliAbortPre abortTidEnv) :=
      cliExtProtocol_of_nonProtocol (ExtraCtx := emp) (allowExcuse := False)
        (allowVerifyMac := False) (spqrRecvTerm := fun _ _ => False)
        hplStart hplFmt hrt hwire {} {} bug01TlsLayout rfl bug01_nonProtocol_loaded_ok
        bug01_protocolCoreSubCtxs_ok bug01_protocolCodecsCore_ok bug01_protocolSession_ok
        bug01_pqxdhCanon_ok bug01_edwardsTorsionFree_ok bug01_protocolRatchetPqxdh_ok
        bug01_setSessionState_ok bug01_findRecvChain_ok bug01_ratchetPanicLoc_ok hfmt_load
        (fun h => False.elim h) (fun h => False.elim h)
        (fun pP aP sP dqP dqK u aK pa sa =>
          cli_spqr_initial_state_b2a_bounded_of_nonProtocol bug01FullPlacement hrt
            bug01SendInp Q0 s0.sp γ hnp mainCtx_to_maxLogOff hm_ctx 1572864 384
            (by decide) (by decide) pP aP sP dqP dqK u aK pa sa)
        (fun pP aP sP dqP dqK params ePre pa sa =>
          cli_spqr_initial_state_of_nonProtocol bug01FullPlacement hrt
            bug01SendInp Q0 s0.sp γ hnp mainCtx_to_maxLogOff hm_ctx
            pP aP sP dqP dqK params ePre pa sa)
        (fun _ _ _ _ _ _ _ _ _ =>
          LibsignalBinary.Proofs.Cli.Stores1.abiCallOk_of_pre_false fun _ =>
            (sepConj_elim_left _ _).trans
              (pure_elim fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hterm, _, _⟩ =>
                pure_intro hterm))
        (fun h => False.elim h)
    have hsm_new : ∀ macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr
        remoteIkPtr pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey
        addrOwn serializedAddrs srk counter prevCounter ct pqMsg localIk remoteIk pa sa,
        LibsignalBinary.Proofs.Cli.SpqrSendExtDeps.OtrValidAddrs m.Block localAddrOptPtr
          remoteAddrPtr serializedAddrs addrOwn →
        AtomSep.AbiCallOk onExit
          (bug01Pl.symAddr LibsignalBinary.Proofs.Cli.SpqrSendPlacement.signalMessageNewSym) mainCtx
          (LibsignalBinary.Proofs.Cli.SpqrSendExtDeps.signalMessageNewCallSpec realCrypto.F
            m.Heap m.Block macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr
            remoteIkPtr pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey addrOwn
            serializedAddrs srk counter prevCounter ct pqMsg localIk remoteIk pa sa
            (cliSpqrSendBudgets.signalMsgNewPhys ct.length pqMsg.length)
            (cliSpqrSendBudgets.signalMsgNewSlots ct.length pqMsg.length)
            cliSpqrSendBudgets.signalMsgNewStack (bug01SignalMessageNew realCrypto.F)) :=
      fun macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr
          sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey addrOwn serializedAddrs srk
          counter prevCounter ct pqMsg localIk remoteIk pa sa _ =>
        abiCallOk_conseq
          (bug01_signal_message_new_ok realCrypto.F m macKeyPtr localAddrOptPtr remoteAddrPtr
            srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq
            ver macKey addrOwn serializedAddrs srk counter prevCounter ct pqMsg localIk remoteIk
            pa sa bug01FullPlacement.protocolFull.core hrt
            (mainCtx_to_loaded bug01_protocolCoreSubCtxs_ok.core)
            (mainCtx_to_loaded bug01_protocolCoreSubCtxs_ok.crypto)
            (mainCtx_to_loaded bug01_protocolCoreSubCtxs_ok.codecsCore)
            (mainCtx_to_loaded bug01_computeMac_loaded_ok)
            (mainCtx_to_loaded bug01_mutantSmNew_loaded_ok)
            (nonProtocol_to_runtime hnp) hm_ctx
            (by decide) (fun _ => rfl) (by decide) (by decide) (by decide)
            (cli_sha256_compress_of_nonProtocol bug01FullPlacement bug01SendInp Q0 s0.sp γ hnp hm_ctx)
            (cli_memcpy_uninit_of_nonProtocol bug01FullPlacement hnp)
            (cli_memset_uninit_of_nonProtocol bug01FullPlacement hnp))
          (show smNewStackNeed m ≤ cliSpqrSendBudgets.signalMsgNewStack by
            dsimp only [smNewStackNeed, cliSpqrSendBudgets]; rw [hms, hfs]; decide)
          (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    let ext : CliExternalSubsystemDeps onExit bug01Pl mainCtx m realCrypto.F realPqxdhPrims.K
        bug01ProtocolOps bug01StoresSpqrOps cliSpqrSendBudgets cliSessCodecPhys cliSessCodecSlots
        cliKeyCodecPhys cliKeyCodecSlots cliCallocStack cliHookStack (CliAbortPre abortTidEnv)
        (bug01SignalMessageNew realCrypto.F) :=
      { runtime := hrt
        runtimeCtx := nonProtocol_to_runtime hnp
        wire := hwire
        wireCtx := nonProtocol_to_wire hnp
        protocolWire := cli_protocolExtWire_of_nonProtocol (ExtraCtx := emp) hplStart hrt hwire
          bug01_nonProtocol_loaded_ok bug01_protocolCoreSubCtxs_ok.core
        protocol := hproto
        spqrSend := cliSpqrSendExtDeps_of_nonProtocol bug01FullPlacement hrt bug01SendInp Q0
          s0.sp γ lseFlag hnp
          (fun _ => mainCtx_to_loaded bug01_protocolCoreSubCtxs_ok.crypto)
          (fun _ => mainCtx_to_loaded bug01_protocolRatchetPqxdh_ok)
          hlse mainCtx_to_maxLogOff hm_ctx (smBuild := bug01SignalMessageNew realCrypto.F) (fun _ => hsm_new)
        spqrSendPanic := cliSpqrSendPanicExtDeps_of_nonProtocol bug01FullPlacement hrt
          bug01SendInp Q0 s0.sp γ lseFlag hnp
          (fun _ => mainCtx_to_loaded bug01_protocolCoreSubCtxs_ok.crypto)
          (fun _ => mainCtx_to_loaded bug01_protocolRatchetPqxdh_ok) hlse hm_ctx
          (cliPanicLocContracts_of_nonProtocol bug01FullPlacement bug01TlsLayout bug01SendInp Q0
            s0.sp γ lseFlag featWord (Entails.trans (sepConj_elim_left _ _)
              bug01_nonProtocol_loaded_ok))
        decode_varint_slow_ok := cli_decode_varint_slow_of_nonProtocol (ExtraCtx := emp)
          hplStart hrt hwire bug01_nonProtocol_loaded_ok bug01_protocolCoreSubCtxs_ok.core
        kem_pub_key_len_ok := cli_kem_pub_key_len_of_nonProtocol (ExtraCtx := emp)
          hplStart hrt hwire bug01_nonProtocol_loaded_ok bug01_protocolCoreSubCtxs_ok.core
        service_id_parse_ok := cli_service_id_parse_of_nonProtocol (ExtraCtx := emp)
          hplStart hrt hwire bug01_nonProtocol_loaded_ok bug01_protocolCoreSubCtxs_ok.core
        protocol_addr_fmt_ok := cli_protocol_addr_fmt_of_nonProtocol (ExtraCtx := emp)
          hplStart hplFmt hrt bug01_nonProtocol_loaded_ok hfmt_load
          bug01_protocolCoreSubCtxs_ok.fmtPrimary
        identity_key_decode_ok := cli_identity_key_decode_of_nonProtocol (ExtraCtx := emp)
          hplStart bug01_protocolCoreSubCtxs_ok.core
        public_key_eq_ok := cli_public_key_eq_of_nonProtocol (ExtraCtx := emp)
          hplStart hwire bug01_nonProtocol_loaded_ok bug01_protocolCoreSubCtxs_ok.core
        public_key_serialize_ok := cli_public_key_serialize_of_nonProtocol (ExtraCtx := emp)
          hplStart hrt bug01_nonProtocol_loaded_ok bug01_protocolCoreSubCtxs_ok.core
        identity_key_pair_try_from_ok := cli_identity_key_pair_try_from_of_nonProtocol
          (ExtraCtx := emp) hplStart hrt hwire bug01_nonProtocol_loaded_ok
          bug01_protocolCoreSubCtxs_ok
        session_record_deserialize_ok := cli_session_record_deserialize_of_nonProtocol
          (ExtraCtx := emp) hplStart hrt hwire bug01_nonProtocol_loaded_ok
          bug01_protocolCoreSubCtxs_ok
        session_record_serialize_ok := cli_session_record_serialize_of_nonProtocol
          (ExtraCtx := emp) hplStart hrt hwire bug01_nonProtocol_loaded_ok
          bug01_protocolCoreSubCtxs_ok bug01_sessionSerialize_ok
        pre_key_record_deserialize_ok := cli_pre_key_record_deserialize_of_nonProtocol
          (ExtraCtx := emp) hplStart hrt hwire bug01_nonProtocol_loaded_ok
          bug01_protocolCoreSubCtxs_ok
        spqr_recv_panic := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hterm _ _ =>
          False.elim hterm }
    have hpExt := mkCliParseExtDeps hplStart.cliAll hcli_ctx hm_ctx ext
    have hsExt := mkCliStoresExtDeps hplStart.cliAll hcli_ctx hm_ctx ext
    have hs := mkCliExtStoresSpqr hplStart.cliAll bug01FullPlacement.cliStoresSyms hcli_ctx
      (Entails.trans hload_proj bug01_cliStoresDirPut_ok) hm_ctx
      bug01FullPlacement.protocolFull.log_align cli_dec_phys_le cli_dec_slots_le
      cli_add_phys_le cli_add_slots_le ext
    have hleaf := LibsignalBinary.Proofs.Cli.Stores1.cliMainRunLeafDeps_mk
      hplStart.cliAll.parse (cliAllLoadedCtx_to_parse hcli_ctx) hpExt
      hplStart.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx) hsExt
      fun s dP nP dqD dqN d n pa sa =>
        LibsignalBinary.Proofs.Cli.Parse.path_stores_ok m s dP nP dqD dqN d n pa sa
          hplStart.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx) ext.runtimeCtx hm_ctx
    obtain ⟨hstk_init, hstk_dec, hstk_rt⟩ := hrmStack_bounds m bug01ProtocolOps bug01StoresSpqrOps
    have hhrm_ctx : mainCtx ⊢ LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliHrmLoadedCtx bug01Pl :=
      Entails.trans hload_proj bug01_cliHrm_loaded_ok
    have hhinit_ctx : mainCtx ⊢ LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliHandshakeInitCodeCtx bug01Pl :=
      Entails.trans hload_proj bug01_cliHandshakeInit_loaded_ok
    have htry_ctx : mainCtx ⊢ LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliTryDecryptCodeCtx bug01Pl :=
      Entails.trans hload_proj bug01_cliTryDecrypt_loaded_ok
    have hpool_hs : LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a.HandshakeSmallPool
        onExit bug01Pl mainCtx m :=
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a.handshakeSmallPool_withFrame
        (LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a.handshakeSmallPool_of_mkMallocngIface
          bug01FullPlacement.mallocng _ _ _ _ _ 0#8 γ hplStart.cliAll.hrm hwire
          hhrm_ctx (nonProtocol_to_wire hnp) ext.runtimeCtx hm_ctx)
        (cliShaHwStorageInv bug01Pl) hplStart.cliAll.hrm hwire
        (nonProtocol_to_wire hnp) ext.runtimeCtx
    have hpool_rt : LibsignalBinary.Proofs.Cli.Ratchet.RatchetSmallPool onExit bug01Pl mainCtx m :=
      LibsignalBinary.Proofs.Cli.Ratchet.ratchetSmallPool_withFrame
        (LibsignalBinary.Proofs.Cli.Ratchet.ratchetSmallPool_of_mkMallocngIface
          bug01FullPlacement.mallocng _ _ _ _ _ 0#8 γ hplStart.cliAll.hrm
          hhrm_ctx ext.runtimeCtx hm_ctx)
        (cliShaHwStorageInv bug01Pl)
    have hhs_c := LibsignalBinary.Proofs.Cli.Handshake.cliHandshakeContracts_ok m hpool_hs
      realCrypto.F realPqxdhPrims.K bug01ProtocolOps bug01StoresSpqrOps bug01Hops
      (CliAbortRunEnv abortTidEnv) hplStart.cliAll.hrm bug01FullPlacement.ndef_memcpy
      hhrm_ctx hhinit_ctx htry_ctx hm_ctx ext.protocol hs
      (cliAbortRunEnv_with_fsEntries abortTidEnv) rfl rfl rfl rfl
      (Nat.le_refl _) (Nat.le_refl _) hstk_init
      (fun _ => Nat.le_max_left _ _) (fun _ => Nat.le_max_left _ _) hstk_dec
    have hrt_c := LibsignalBinary.Proofs.Cli.Ratchet.cliRatchetContracts_ok m hpool_rt
      realCrypto.F realPqxdhPrims.K bug01ProtocolOps bug01StoresSpqrOps bug01Hops
      (CliAbortRunEnv abortTidEnv) hplStart.cliAll.hrm bug01FullPlacement.ndef_memcpy
      hhrm_ctx htry_ctx hm_ctx ext.protocol hs
      (cliAbortRunEnv_with_fsEntries abortTidEnv) rfl rfl rfl rfl
      (fun _ => Nat.le_max_right _ _) (fun _ => Nat.le_max_right _ _) hstk_rt
    have hrm : CliHrmContracts onExit bug01Pl mainCtx m bug01Hops (CliAbortRunEnv abortTidEnv) :=
      ⟨hhs_c.initiate_ok, hhs_c.decrypt_prekey_ok, hrt_c.encrypt_ok, hrt_c.decrypt_signal_ok⟩
    have hmain_deps : MainCalleeDeps onExit bug01Pl mainCtx m
        (LibsignalBinary.Proofs.Cli.MainExec.BoundedRunDom (cliRunDom bug01Hops))
        (cliRunEval bug01Hops) (cliRunPhys bug01ProtocolOps bug01Hops)
        (cliRunSlots bug01ProtocolOps bug01Hops) (cliRunStack m bug01ProtocolOps bug01Hops)
        (CliAbortRunEnv abortTidEnv) :=
      { placement := hplStart.cliAll, loadedCtx := hcli_ctx
        mainCode := Entails.trans (nonProtocol_to_core hnp)
          (by unfold LibsignalBinary.Proofs.LinkBase.LibsignalCliCoreLoaded
                LibsignalBinary.Proofs.Cli.Base.CliLoadedCtx; sep_cancel)
        runtime := hrt
        runtimeCtx := ext.runtimeCtx, mallocCtx := hm_ctx, address_ok := hleaf.cli_address_ok
        run_ok := fun sr cp sp ip np di df dt ent c st inp tp' pa sa =>
          LibsignalBinary.Proofs.Cli.MainRun.cli_run_ok m bug01ProtocolOps bug01Hops ext.protocol
            hleaf hrm hplStart.cliAll hcli_ctx ext.runtimeCtx hm_ctx
            sr cp sp ip np di df dt ent c st inp tp' pa sa }
    let pairs := transparentArgvPairs (cliInputs0 bug01SendInp)
    refine ⟨LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec m
        (cliRunDom bug01Hops) (cliRunEval bug01Hops)
        (cliRunPhys bug01ProtocolOps bug01Hops) (cliRunSlots bug01ProtocolOps bug01Hops)
        (cliRunStack m bug01ProtocolOps bug01Hops) abortTidEnv (execveArgvPtr s0.sp) v pairs
        fs0.entries (some bug01SendSeed.toList) bug01Plaintext [] (2 ^ 30) 130800,
      t.2.2, emp,
      LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec_frameX30 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _,
      ?_,
      LibsignalBinary.Proofs.Cli.MainExec.cli_exec_main_ok hmain_deps (execveArgvPtr s0.sp) v pairs
        fs0.entries (some bug01SendSeed.toList) bug01Plaintext []
        (cliAbortTidEnv_to_runEnv abortTidEnv) (2 ^ 30) 130800,
      ?_, ?_⟩
    · dsimp only [LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec]
      unfold mainStackNeed cliRunStack
      have := m.mallocStackNeed_le; have := m.reallocStackNeed_le; have := m.freeStackNeed_le
      change _ ≤ 6283264
      have hsm : 143152 + bug01ProtocolOps.callStack + bug01HrmStack ≤ 6283264 := cli_stack_main_le
      have hhs : bug01Hops.hrmStack = bug01HrmStack := rfl
      rw [hhs]; omega
    · intro rb_in hx0 hx1
      obtain ⟨_, hsp_eq, _, _⟩ := cli_loadState_sp_and_cap hbrk hascii_inp hfit_inp hload
      have htail_bnd : (execveArgvPtr s0.sp + 8#64).toNat + 8 * pairs.length ≤ 2 ^ 64 := by
        rw [hsp_eq]; exact transparent_argvPtr_tail_bound (cliInputs0_valid hascii_inp hfit_inp)
      have hplen : pairs.length = v.rawArgs.length := by
        dsimp only [pairs]
        rw [transparentArgvPairs_cliInputs0_length bug01SendInp, bug01SendInp_argv]
        rfl
      have hpbs : ∀ k (hk : k < pairs.length) (_ : k < v.rawArgs.length),
          pairs[k].2 = bytesOfString v.rawArgs[k] := fun k hk hk' => by
        dsimp only [pairs] at hk ⊢
        exact (transparentArgvPairs_cliInputs0_snd bug01SendInp k hk).trans
          (congrArg bytesOfString (list_getElem_congr bug01SendInp_argv k
            (transparentArgvPairs_cliInputs0_length bug01SendInp ▸ hk) hk'))
      have hpa_ok := mainValidPhys_default_le bug01ProtocolOps bug01StoresSpqrOps bug01HrmStack
        cliOtrMaxPhys cli_otr_phys_le cli_phys_gib2_le bug01Plaintext.length
      have hsa_ok := mainValidSlots_default_le bug01ProtocolOps bug01StoresSpqrOps bug01HrmStack
        cliOtrMaxSlots cli_otr_slots_le cli_slots_gib2_le bug01Plaintext.length
      have hpre_v : ∀ pn pd, parseCliAddress uuidTryParse v.addrBytes = some (pn, pd) →
          bug01SendSeed.toList.length ≤ FILE_CAP →
          LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap v bug01Plaintext = true →
          ¬ (LibsignalBinary.Proofs.Cli.MainExec.validIsSend v = true ∧
             LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT < bug01Plaintext.length) →
          cliRunDom bug01Hops fs0.entries (v.toCallVal pn pd) {}
            (LibsignalBinary.Proofs.Cli.MainExec.validEffInput v bug01Plaintext)
            bug01SendSeed.toList ∧
          (∀ st' out, cliRunEval bug01Hops fs0.entries (v.toCallVal pn pd) {}
            (LibsignalBinary.Proofs.Cli.MainExec.validEffInput v bug01Plaintext)
            bug01SendSeed.toList = .ok (st', out) →
            LibsignalBinary.Proofs.Cli.MainExec.CommitStoresValid fs0.entries st') :=
        fun pn pd had hcf hwin hnover => hpre_exec pn pd had hcf hwin hnover
      rw [sepConj_emp]
      dsimp only [LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec, Option.getD,
        CliMainSpatialPre, VaGranularity.initSupply]
      refine pure_sepConj_intro_left
        ⟨hx0, hx1, hplen, hpbs, hascii, hfit, htail_bnd, hcoins_ent, hpa_ok, hsa_ok, hpre_v⟩ ?_
      have hab_al : (if t.2.2 then abortEnv else emp) ⊢
          (match parseCliAddress uuidTryParse v.addrBytes with
           | some (pn, pd) =>
             if bug01SendSeed.toList.length ≤ FILE_CAP ∧
                LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap v bug01Plaintext = true ∧
                ¬ (LibsignalBinary.Proofs.Cli.MainExec.validIsSend v = true ∧
                   LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT < bug01Plaintext.length) ∧
                (cliRunEval bug01Hops fs0.entries (v.toCallVal pn pd) {}
                  (LibsignalBinary.Proofs.Cli.MainExec.validEffInput v bug01Plaintext)
                  bug01SendSeed.toList).isPanic
               then ⌜Q0 .aborted⌝ ∗ abortEnv else emp
           | none => emp) := by
        rw [hparse_v]
        dsimp only
        have hcap : bug01SendSeed.toList.length ≤ FILE_CAP := by decide
        have hwin : LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap v bug01Plaintext = true := by
          decide
        have hnover : ¬ (LibsignalBinary.Proofs.Cli.MainExec.validIsSend v = true ∧
            LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT < bug01Plaintext.length) := by
          decide
        have hwin_cmd : LibsignalBinary.Proofs.Cli.MainBridge8.cmdWithinStdinCap cmd bug01Plaintext = true := by
          decide
        have hnover_cmd : ¬ (LibsignalBinary.Proofs.Cli.MainBridge8.cmdIsSend cmd = true ∧
            maxPlaintextBytes < bug01Plaintext.length) := by
          decide
        rw [show v.toCallVal rName rDev = .send rName rDev from rfl,
          show LibsignalBinary.Proofs.Cli.MainExec.validEffInput v bug01Plaintext = bug01Plaintext from rfl]
        cases hre : cliRunEval bug01Hops fs0.entries (.send rName rDev) {}
            bug01Plaintext bug01SendSeed.toList with
        | panic =>
          have ht2 : t.2.2 = true := by dsimp only [t]; rw [hre]
          have ho : oBug = .aborted := by
            dsimp only [oBug]; unfold cliExecEval
            change (match parseCliAddress uuidTryParse (LibsignalBinary.Proofs.Cli.MainBridge8.cmdAddrBytes cmd) with | _ => _) = _
            rw [hparse_addr]
            simp only [hcap, hwin_cmd, hnover_cmd, and_self, ↓reduceIte]
            dsimp only [cmd, LibsignalBinary.Proofs.Cli.MainBridge8.cmdToCallVal,
              LibsignalBinary.Proofs.Cli.MainBridge8.cmdEffInput,
              LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty]
            change (match cliRunEval bug01Hops fs0.entries (.send rName rDev) {}
              bug01Plaintext bug01SendSeed.toList with | _ => _) = _
            rw [hre]
          rw [ht2]; simp only [hcap, hwin, hnover, true_and, ↓reduceIte,
            LibsignalBinary.Proofs.Cli.HrmSpecs.HrmEval.isPanic]
          exact pure_sepConj_intro_left ho.symm Entails.rfl
        | err =>
          have ht2 : t.2.2 = false := by dsimp only [t]; rw [hre]
          rw [ht2]; simp only [Bool.false_eq_true, ↓reduceIte,
            LibsignalBinary.Proofs.Cli.HrmSpecs.HrmEval.isPanic]
          exact Entails.rfl
        | ok val =>
          have ht2 : t.2.2 = false := by dsimp only [t]; rw [hre]
          rw [ht2]; simp only [Bool.false_eq_true, ↓reduceIte,
            LibsignalBinary.Proofs.Cli.HrmSpecs.HrmEval.isPanic]
          exact Entails.rfl
      refine Entails.trans (sepConj_mono (Entails.trans (by sep_cancel : _ ⊢
        LibsignalBinary.Proofs.Cli.MainExecParse1.CliArgvCstrsOwn (execveArgvPtr s0.sp + 8#64) pairs ∗
          LibsignalBinary.Proofs.Cli.Coins.CoinsGlobalsOwn bug01Pl 1#64 0 ∗
          AtomSep.stdinStream bug01Plaintext ∗
          LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures.AesHwStorageInv bug01Pl ∗
          LibsignalBinary.Proofs.Spqr.Spec.SpqrWritableInit bug01Pl ∗ AtomSep.fdCredit 1 ∗
          fsEntries .full fs0.entries ∗ stdoutStream [] ∗ m.Heap (2 ^ 30) 130800)
        (by
          sep_rw [LibsignalBinary.Proofs.Spqr.Gf16Accel.spqrOnceStorageInv_of_init bug01Pl]
          dsimp only [CliHwStorageInv]; sep_cancel : _ ⊢
          LibsignalBinary.Proofs.Cli.MainExecParse1.CliArgvCstrsOwn (execveArgvPtr s0.sp + 8#64) pairs ∗
            LibsignalBinary.Proofs.Cli.Coins.CoinsGlobalsOwn bug01Pl 1#64 0 ∗
            AtomSep.stdinStream bug01Plaintext ∗ CliHwStorageInv bug01Pl ∗ AtomSep.fdCredit 1 ∗
            fsEntries .full fs0.entries ∗ stdoutStream [] ∗ m.Heap (2 ^ 30) 130800)) hab_al) ?_
      dsimp only [abortEnv, abortTidEnv, CliAbortTidEnv]
      repeat rw [AtomSep.sepConj_assoc]
      exact Entails.rfl
    · intro _ rb_out _ _ _
      have herr_stream : abortEnv ⊢ stderrStream [] := by dsimp only [abortEnv, CliAbortEnv]; sep_cancel
      have hcap : bug01SendSeed.toList.length ≤ FILE_CAP := by decide
      have hwin : LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap v bug01Plaintext = true := by
        decide
      have hnover : ¬ (LibsignalBinary.Proofs.Cli.MainExec.validIsSend v = true ∧
          LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT < bug01Plaintext.length) := by
        decide
      have hwin_cmd : LibsignalBinary.Proofs.Cli.MainBridge8.cmdWithinStdinCap cmd bug01Plaintext = true := by
        decide
      have hnover_cmd : ¬ (LibsignalBinary.Proofs.Cli.MainBridge8.cmdIsSend cmd = true ∧
          maxPlaintextBytes < bug01Plaintext.length) := by
        decide
      dsimp only [LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec]
      unfold LibsignalBinary.Proofs.Cli.MainExec.cliMainPost
      dsimp only [Option.getD, List.nil_append]
      rw [hparse_v]
      simp only [hcap, hwin, hnover, and_self, ↓reduceDIte, ↓reduceIte]
      rw [show v.toCallVal rName rDev = .send rName rDev from rfl,
        show LibsignalBinary.Proofs.Cli.MainExec.validEffInput v bug01Plaintext = bug01Plaintext from rfl]
      cases hre : cliRunEval bug01Hops fs0.entries (.send rName rDev) {}
          bug01Plaintext bug01SendSeed.toList with
      | panic =>
        have ht2 : t.2.2 = true := by dsimp only [t]; rw [hre]
        rw [ht2]; simp only [↓reduceIte]
        exact Entails.trans (by sep_cancel : _ ⊢ ⌜False⌝) (false_elim _)
      | err =>
        have ht : t = ([], fs0.entries, false) := by dsimp only [t]; rw [hre]
        have ho : oBug = .exited 1 [] (fsView fs0) := by
          dsimp only [oBug]; unfold cliExecEval; rw [hparse_addr]
          simp only [hcap, hwin_cmd, hnover_cmd, and_self, ↓reduceIte]
          dsimp only [cmd, LibsignalBinary.Proofs.Cli.MainBridge8.cmdToCallVal,
            LibsignalBinary.Proofs.Cli.MainBridge8.cmdEffInput,
            LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty]
          change (match cliRunEval bug01Hops fs0.entries (.send rName rDev) {}
            bug01Plaintext bug01SendSeed.toList with | _ => _) = _
          rw [hre]
        rw [ht]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [sepExists_sepConj_left]; refine sepExists_elim fun pa' => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun sa' => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun np' => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun tp' => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun stdinRem => ?_
        refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ herr_stream)) ?_
        refine Entails.trans (by sep_cancel : _ ⊢
          ⌜(2 ^ 30) - LibsignalBinary.Proofs.Cli.MainExec.mainValidPhys
              (cliRunPhys bug01ProtocolOps bug01Hops) bug01Plaintext.length ≤ pa' ∧
            130800 - LibsignalBinary.Proofs.Cli.MainExec.mainValidSlots
              (cliRunSlots bug01ProtocolOps bug01Hops) bug01Plaintext.length ≤ sa' ∧
            rb_out.x0 = 1#64⌝ ∗
          (stdoutStream [] ∗ stderrStream [] ∗ fsEntries .full fs0.entries)) ?_
        exact pure_sepConj_elim_left fun ⟨_, _, hr0⟩ => by
          refine Entails.trans ?_ (sepExists_intro _ 1)
          exact pure_sepConj_intro_left ⟨by decide, hr0, ho.symm⟩ Entails.rfl
      | ok val =>
        rcases val with ⟨st', out⟩
        have ht : t = (out, commitStoresEntries fs0.entries st', false) := by dsimp only [t]; rw [hre]
        have ho : oBug = .exited 0 out (fsView { fs0 with entries := commitStoresEntries fs0.entries st' }) := by
          dsimp only [oBug]; unfold cliExecEval; rw [hparse_addr]
          simp only [hcap, hwin_cmd, hnover_cmd, and_self, ↓reduceIte]
          dsimp only [cmd, LibsignalBinary.Proofs.Cli.MainBridge8.cmdToCallVal,
            LibsignalBinary.Proofs.Cli.MainBridge8.cmdEffInput,
            LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty]
          change (match cliRunEval bug01Hops fs0.entries (.send rName rDev) {}
            bug01Plaintext bug01SendSeed.toList with | _ => _) = _
          rw [hre]
        rw [ht]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [sepExists_sepConj_left]; refine sepExists_elim fun pa' => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun sa' => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun np' => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun tp' => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun stdinRem => ?_
        refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ herr_stream)) ?_
        refine Entails.trans (by sep_cancel : _ ⊢
          ⌜(2 ^ 30) - LibsignalBinary.Proofs.Cli.MainExec.mainValidPhys
              (cliRunPhys bug01ProtocolOps bug01Hops) bug01Plaintext.length ≤ pa' ∧
            130800 - LibsignalBinary.Proofs.Cli.MainExec.mainValidSlots
              (cliRunSlots bug01ProtocolOps bug01Hops) bug01Plaintext.length ≤ sa' ∧
            rb_out.x0 = 0#64⌝ ∗
          (stdoutStream out ∗ stderrStream [] ∗ fsEntries .full (commitStoresEntries fs0.entries st'))) ?_
        exact pure_sepConj_elim_left fun ⟨_, _, hr0⟩ => by
          refine Entails.trans ?_ (sepExists_intro _ 0)
          exact pure_sepConj_intro_left ⟨by decide, hr0, ho.symm⟩ Entails.rfl

-- Name-resolution check: `disproof` has the fully qualified target type.
example : BugInjection.Computational.BinaryRefinementRefuted
    CryptoVerification.BugInjection.mutantCliElfBytes := disproof

#print axioms disproof

end BugInjection.Mutants.Synthetic.Bug01.DisproofComputational
