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
import GeneratedLean.BugInjectionMutantAtoms
import ProofLib
import VerifiedLibraries.MuslRust
import VerifiedLibraries.Mallocng
import LibsignalBinary.Proofs.LinkBase
import LibsignalBinary.Proofs.Runtime.Top
import LibsignalBinary.Proofs.Wire.Top
import LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures
import LibsignalBinary.Proofs.Spqr.Spec
import LibsignalBinary.Proofs.Spqr.Gf16Accel
import LibsignalBinary.Proofs.Protocol.PoolAlloc4d
import LibsignalBinary.Proofs.Protocol.CodecsProst
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5
import LibsignalBinary.Proofs.Cli.Coins
import LibsignalBinary.Proofs.Cli.IoDefs
import LibsignalBinary.Proofs.Cli.Parse
import LibsignalBinary.Proofs.Cli.Stores1
import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
import LibsignalBinary.Proofs.Cli.HandshakeBase
import LibsignalBinary.Proofs.Cli.HandshakeDrops3
import LibsignalBinary.Proofs.Cli.HrmSpecs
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
import BugInjection.Proofs.Computational.Tier1b.Bug02Witness
import BugInjection.Proofs.Computational.Bug02.Carve
import BugInjection.Proofs.Computational.Bug02.Initiate1
import BugInjection.Proofs.Computational.Bug02.Initiate4

/-!
# Computational Disproof of `Synthetic/Bug02` (`synthetic-unack-prekey-omitted`)

Unconditionally proves `BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes`
(`0` `sorry`, standard axioms only) on the stock-linked AArch64 `libsignal-cli` mutant ELF for
`synthetic-unack-prekey-omitted` (`process_prekey_bundle` omits `set_unacknowledged_pre_key_message`
and `set_unacknowledged_kyber_pre_key_id`, so `libsignal-cli init` writes a session record missing
`pendingPreKey` and carrying the sentinel `pendingKyberPreKey.preKeyId = 0xffffffff`).

## Proof Structure
1. **Static ELF64 carving (`Bug02.Carve`):** carves `mutantCliElfBytes` against `bug02Pl`, aliasing
   the 7 recompiled `libsignal_cli_handshake` atoms and projecting `CliNonProtocolLoaded`,
   `CliHrmLoadedCtx`, `ProtocolCoreSubCtxs` (via `ProtocolSessionCoreCtx`, omitting the two
   linker-stripped `set_unacknowledged_*` functions), and `bug02InitiateAtom`.
2. **Patched machine-code contract (`Bug02.Initiate1`–`Initiate4`):** proves
   `bug02_handshake_initiate_ok` on the mutated `libsignal_cli_handshake::initiate` binary atom,
   matching `handshakeInitiateSpec` at `bug02InitDom`/`bug02InitEval`.
3. **Whole-process execution (`MutantStartup` + `MainExec`):** instantiates
   `cliExtProtocol_of_ratchetCore` with `allowSetUnack := False`, `allowSampleNttExcuse := False`,
   `allowSignalMsgVerifyMac := False`, and `spqrRecvTerminates := fun _ _ => False`, with vacuous
   contracts for the 3 unreached HRM operations, establishing `cliRun elf bug02InitInp = some oBug`.
4. **Pure separation (`Bug02Witness` + `RoundtripRefute`):** the mutated `sessions/<bob>` record
   is strictly shorter than the clean `pqInitModel` record, refuting `CliPqxdhElfCorrect` via
   `binaryRefinementRefuted_of_init_ne`.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 4000000

namespace BugInjection.Mutants.Synthetic.Bug02.DisproofComputational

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
  Cmd Outcome OutcomeMatchesProcess bundleDir cliProcessInputs fsView
  maxPlaintextBytes partyAddress publicBundleOf realCrypto realPEParams realPqxdhPrims
)
open LibsignalBinary.Proofs.Runtime.StartupCli.Defs (transparentArgvPairs)
open LibsignalBinary.Proofs.Runtime.StartupCli.Top (transparent_argvPtr_tail_bound)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  protocolRatchetPqxdhCtx_to_consumeMk protocolRatchetPqxdhCtx_to_handshakeKeysDerive
  protocolRatchetPqxdhCtx_to_initBobSession protocolRatchetPqxdhCtx_to_mkgGen
  protocolRatchetPqxdhCtx_to_pqxdhAccept protocolRatchetPqxdhCtx_to_rootKeyCreateChain
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4d (abiCallOk_conseq)
open LibsignalBinary.Proofs.Protocol.CodecsProst (protocolProstPrimitives_ok)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5 (
  signal_message_new_valid_sym_ok smNewStackNeed
)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (parseCliAddress CliHwStorageInv)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (handshakeInitiateSym)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (stores_trait_vtables_of_hrm_ctx)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  handshakeDropGlueSessionStructureAtom handshakeKemPubSerializeAtom
  hrm_ctx_coins hrm_ctx_memcpy kem_public_key_serialize_hrm_ok
)
open LibsignalBinary.Proofs.Cli.HandshakeDrops3 (
  handshake_drop_glue_session_structure_hrm_ok
)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  CliHrmContracts cliAllLoadedCtx_to_parse cliAllLoadedCtx_to_stores
)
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
  cliAbortTidEnv_to_runEnv CliMainStartupCtx CliMainSpatialPre
)
open LibsignalBinary.Proofs.Cli.MainExecStartup (cliMkMallocngGib2)
open LibsignalBinary.Proofs.Cli.MainBridge2 (
  bundleFilesFlat_publicBundle validCliAddress_of_pair
)
open LibsignalBinary.Proofs.Cli.MainBridge8 (
  cliExecEval mainValidPhys_default_le mainValidSlots_default_le
  pqCmd_argv_valid_for pqInputs_dirs_loadable pqInputsFor_files_loadable pqInputsFor_coins_entry
  publicBundle_files_loadable
)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  pqInitInputsFor_partyAddress pqxdhPartyInSpecDomainFor_partyAddress_iff
  validAddressPair_partyAddress
)
open LibsignalBinary.Proofs.Cli.MainDeps (
  CliExternalSubsystemDeps hrmStack_bounds
  mkCliParseExtDeps mkCliStoresExtDeps mkCliExtStoresSpqr
)
open LibsignalBinary.Proofs.Cli.LinkBudgets (
  cliAddEpochMaxPhys cliAddEpochMaxSlots cliCallocStack cliDecodeMaxPhys cliDecodeMaxSlots
  cliHookStack cliKeyCodecPhys cliKeyCodecSlots cliOtrMaxPhys cliOtrMaxSlots
  cliProtocolOps cliSessCodecPhys cliSessCodecSlots cliSpqrSendBudgets cliStoresSpqrOps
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
  mainCtx_to_loaded mainCtx_to_mCtx mainCtx_to_maxLogOff protocolExtWire_of_loaded
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (
  cliExtProtocol_of_ratchetCore cli_decode_varint_slow_of_nonProtocol
  cli_handshake_keys_derive_of_ctx cli_identity_key_decode_of_nonProtocol
  cli_identity_key_pair_try_from_of_nonProtocol cli_initialize_bob_session_of_ctxs
  cli_kem_pub_key_len_of_nonProtocol cli_pksm_try_from_of_ctx
  cli_pre_key_record_deserialize_of_nonProtocol cli_protocolExtWire_of_nonProtocol
  cli_protocol_addr_fmt_of_nonProtocol cli_public_key_eq_of_nonProtocol
  cli_public_key_serialize_of_nonProtocol cli_ratchet_consume_mk_of_ctxs
  cli_ratchet_find_recv_ck_of_ctx cli_root_key_create_chain_of_ctx
  cli_service_id_parse_of_nonProtocol cli_session_record_deserialize_of_nonProtocol
  cli_session_record_serialize_of_nonProtocol cli_set_session_state_of_ctx
  cli_signal_msg_try_from_of_ctx
)
open BugInjection.Proofs.Computational.Tier1b.RoundtripRefute (
  binaryRefinementRefuted_of_init_ne
)
open BugInjection.Proofs.Computational.Tier1b.MutantStartup (
  MutantCliStartupPlacement cliAllLoadedCtx_to_mutantStartupCli cli_mutant_runsTo_of_main_gib2
)
open BugInjection.Proofs.Computational.Tier1b.Bug02Witness (
  bug02Bundle bug02Hops bug02HrmStack bug02InitInp bug02ProtocolOps bug02StA0 bug02Tape bug02X
  bug02_init_exec_and_ne bug02_stA0_in_domain
)
open BugInjection.Proofs.Computational.Bug02.Carve (
  bug02FullPlacement bug02InitiateAtom bug02LoadedCtx bug02Pl bug02TlsLayout bug02WritableInit
  bug02_carve_static bug02_cliHandshakeData1_ok bug02_cliHrm_loaded_ok
  bug02_cliStoresDirPut_ok bug02_edwardsTorsionFree_ok bug02_findRecvChain_ok bug02_mutantInitiate_loaded_ok
  bug02_nonProtocol_loaded_ok bug02_parse_ok bug02_pqxdhCanon_ok bug02_protocolCodecsCore_ok
  bug02_protocolCodecs_ok bug02_protocolCoreSubCtxs_ok bug02_protocolRatchetPqxdh_ok
  bug02_ratchetPanicLoc_ok bug02_sessionSerialize_ok bug02_setSessionState_ok bug02_writable_ok
)
open BugInjection.Proofs.Computational.Bug02.Initiate1 (Bug02InitiateEnv)
open BugInjection.Proofs.Computational.Bug02.Initiate4 (bug02_handshake_initiate_ok)

-- Guard against building against any image or ELF other than `synthetic-unack-prekey-omitted`.
#guard CryptoVerification.BugInjection.mutant == "synthetic-unack-prekey-omitted"
#guard CryptoVerification.BugInjection.sessionCodeSha256 !=
  CryptoVerification.BugInjection.cleanCodeSha256
#guard CryptoVerification.BugInjection.mutantCliElfSha256 !=
  CryptoVerification.BugInjection.cleanCliElfSha256

private theorem list_getElem_congr {α : Type} {l1 l2 : List α} (h : l1 = l2) (k : Nat)
    (hk1 : k < l1.length) (hk2 : k < l2.length) : l1[k] = l2[k] := by
  subst h; rfl

private theorem fsView_entries_eq (fs : Arm64.FsState) :
    fsView { entries := fs.entries } = fsView fs := rfl

private theorem fsView_with_entries_eq (fs : Arm64.FsState) (e : FsPath → Option FsEntry) :
    fsView { fs with entries := e } = fsView { entries := e } := rfl

/-- **The computational disproof**: unconditionally refutes `CliPqxdhElfCorrect`
(`BinaryRefinementRefuted`) on `Synthetic/Bug02`'s stock-linked mutant ELF. -/
theorem disproof : BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes := by
  obtain ⟨elf, hparse, hwf, hentry, hphdr, hphent, hphnum, hbrk⟩ := bug02_parse_ok
  let cmd : Cmd := .init (partyAddress .B) bundleDir
  let bdlBytes : List (BitVec 8) := bytesOfString bundleDir
  let fs0 := initFsState (cliProcessInputs bug02InitInp)
  let oBug : Outcome := cliExecEval (cliRunEval bug02Hops) cmd fs0 bug02Tape.toList []
  obtain ⟨hpre_exec, hne_out⟩ := bug02_init_exec_and_ne
  have hpair := validAddressPair_partyAddress
  have hvB := validCliAddress_of_pair hpair .B
  obtain ⟨hascii, hfit, hparse_addr⟩ := pqCmd_argv_valid_for hvB cmd (Or.inl rfl)
  have hargv_eq : bug02InitInp.argv = cmd.argv := rfl
  have hascii_inp : ∀ a ∈ bug02InitInp.argv, CryptoVerification.SignalSession.PrintableAsciiArg a := by
    rw [hargv_eq]; exact hascii
  have hfit_inp : CryptoVerification.SignalSession.ArgvFitsInitialStack bug02InitInp.argv := by
    rw [hargv_eq]; exact hfit
  have hdomFor := pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr bug02_stA0_in_domain
  have hdirs : ∀ d ∈ bug02InitInp.dirs, CryptoVerification.SignalSession.LoadablePath d :=
    pqInputs_dirs_loadable realPEParams bug02StA0 cmd
      (CryptoVerification.SignalSession.PublicBundle.files bundleDir (publicBundleOf bug02Bundle))
      bug02Tape.toList [] (by simp [cmd])
  have hfiles : ∀ f ∈ bug02InitInp.files,
      LibsignalBinary.Proofs.SignalSession.Cli.Parity.LoadableFile f := by
    have hEq := pqInitInputsFor_partyAddress realPEParams bug02StA0 bug02Bundle bug02Tape
    change ∀ f ∈ (CryptoVerification.SignalSession.pqInitInputs realPEParams bug02StA0
      bug02Bundle bug02Tape).files, _
    rw [← hEq]
    exact pqInputsFor_files_loadable hpair hdomFor cmd (publicBundle_files_loadable bug02Bundle)
      (by rw [bug02Tape.toList_length]; decide) []
  have hcoins_ent : fs0.entries
      (Arm64.normalizePath (AtomSep.cStringOfBytes coinsPathBytes)) =
      some (.file bug02Tape.toList) := by
    have hEq := pqInitInputsFor_partyAddress realPEParams bug02StA0 bug02Bundle bug02Tape
    dsimp only [fs0, bug02InitInp]
    rw [← hEq]
    exact pqInputsFor_coins_entry realPEParams hpair bug02StA0 cmd
      (bundleFilesFlat_publicBundle bug02Bundle) bug02Tape.toList []
  let rName := bytesOfString (partyAddress .B).name
  let rDev := BitVec.ofNat 8 (partyAddress .B).device
  let v : LibsignalBinary.Proofs.Cli.MainExec.ValidCliArgv := .init (partyAddress .B).text bundleDir
  have hparse_v : parseCliAddress uuidTryParse v.addrBytes = some (rName, rDev) := hparse_addr
  let t : List (BitVec 8) × (FsPath → Option FsEntry) × Bool :=
    match cliRunEval bug02Hops fs0.entries (.init rName rDev bdlBytes) {} [] bug02Tape.toList with
    | .panic => ([], fs0.entries, true)
    | .err => ([], fs0.entries, false)
    | .ok (st', out) => (out, commitStoresEntries fs0.entries st', false)
  let hplStart := cliStartupPlacement_of_full bug02FullPlacement
  let hplFmt := cliRuntimeFmtPlacement_of_full bug02FullPlacement
  let hplMut : MutantCliStartupPlacement bug02Pl 0x241a20#64 :=
    { startup := bug02FullPlacement.startup, mallocng := bug02FullPlacement.mallocng,
      cliAll := hplStart.cliAll, entry_eq := bug02FullPlacement.entry_eq,
      entry_ge_mmap_min := bug02FullPlacement.entry_ge_mmap_min,
      reg_frame_zero := bug02FullPlacement.reg_frame_zero,
      cxa_fin_zero := bug02FullPlacement.cxa_fin_zero,
      dereg_frame_zero := bug02FullPlacement.dereg_frame_zero,
      init_arr0 := bug02FullPlacement.init_arr0, init_arr1 := bug02FullPlacement.init_arr1,
      init_arr2 := bug02FullPlacement.init_arr2, fini_arr0 := bug02FullPlacement.fini_arr0,
      sym_errno := hplStart.sym_errno, sym_getauxval := hplStart.sym_getauxval,
      ven_getauxval_errno := hplStart.ven_getauxval_errno, sym_memset := hplStart.sym_memset }
  have hrt := LibsignalBinary.Proofs.Runtime.Top.runtime_satisfies bug02FullPlacement.runtime
  have hwire := LibsignalBinary.Proofs.Wire.Top.wire_satisfies bug02FullPlacement.wire
  have hfmt_load : bug02LoadedCtx ⊢ LibsignalBinary.Proofs.Cli.LinkExtProtocol1.CliRuntimeFmtCtx bug02Pl :=
    nonProtocol_to_cliRuntimeFmt bug02_nonProtocol_loaded_ok
  have hrun_res := cli_mutant_runsTo_of_main_gib2 (elf := elf) (i := bug02InitInp) (o := oBug)
    (finalOut := t.1) (finalEntries := t.2.1) hplMut bug02TlsLayout hwf hentry hphdr hphent hphnum
    hbrk hascii_inp hfit_inp hdirs hfiles (fun _ hl => bug02_carve_static hparse hl)
    (nonProtocol_to_core bug02_nonProtocol_loaded_ok)
    (Entails.trans (nonProtocol_to_cliAll bug02_nonProtocol_loaded_ok) cliAllLoadedCtx_to_mutantStartupCli)
    bug02_writable_ok
    fun s0 hload γ lseFlag featWord _hnz => ?_
  · exact binaryRefinementRefuted_of_init_ne hparse bug02X bug02StA0 bug02_stA0_in_domain rfl
      bug02Bundle bug02Tape hrun_res.2 hne_out
  · let Q0 : Outcome → Prop := (· = oBug)
    let onExit := fun out => ∃ o, Q0 o ∧ OutcomeMatchesProcess o out
    let tp := copyTlsTp8 (bug02Pl.atomAddr builtin_tlsAtom.id)
    let m := cliMkMallocngGib2 hplStart s0.sp bug02InitInp Q0 0x200040#64 9 γ
    let mainCtx := CliMainStartupCtx m (bug02LoadedCtx ∗ emp) s0.sp bug02InitInp
      0x200040#64 0x241a20#64 tp 9 lseFlag featWord
    let abortEnv := CliAbortEnv bug02Pl tp mutantCliBinPtTlsInitBytes
    let abortTidEnv := CliAbortTidEnv bug02Pl Q0 tp mutantCliBinPtTlsInitBytes
    have hload_proj : mainCtx ⊢ bug02LoadedCtx := by
      dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
    have hnp : mainCtx ⊢ LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv.CliNonProtocolLoaded
        bug02Pl 0x200040#64 mutantCliBinTlsVaddr mutantCliBinPhdrBytes
        mutantCliBinPtTlsInitBytes :=
      Entails.trans hload_proj bug02_nonProtocol_loaded_ok
    have hcli_ctx : mainCtx ⊢ LibsignalBinary.Proofs.LinkBase.CliAllLoadedCtx bug02Pl :=
      nonProtocol_to_cliAll hnp
    have hm_ctx : mainCtx ⊢ m.Ctx := mainCtx_to_mCtx
    have hlse : mainCtx ⊢ AtomSep.ptsToU8 (bug02Pl.symAddr "__aarch64_have_lse_atomics")
        .discarded lseFlag := by
      dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
    have hms : m.mallocStackNeed = 4880 := rfl
    have hrs : m.reallocStackNeed = 4960 := rfl
    have hfs : m.freeStackNeed = 1680 := rfl
    have hwire_ext := protocolExtWire_of_loaded hrt (nonProtocol_to_runtime hnp) hwire
      (nonProtocol_to_wire hnp) m hm_ctx (by rw [hrs]; decide)
    have hprost := protocolProstPrimitives_ok m bug02FullPlacement.protocolFull.core
      (mainCtx_to_loaded bug02_protocolCoreSubCtxs_ok.codecsCore)
      (mainCtx_to_loaded bug02_protocolCoreSubCtxs_ok.allocDrop)
      (nonProtocol_to_runtime hnp) hm_ctx hwire_ext
      (cli_decode_varint_slow_of_nonProtocol (ExtraCtx := emp) hplStart hrt hwire
        bug02_nonProtocol_loaded_ok bug02_protocolCoreSubCtxs_ok.core)
    have hproto : LibsignalBinary.Proofs.Cli.ExtDepsProtocol.CliExtProtocol
        onExit bug02Pl mainCtx m realCrypto.F realPqxdhPrims.K bug02ProtocolOps
        (CliAbortPre abortTidEnv) :=
      cliExtProtocol_of_ratchetCore (ExtraCtx := emp)
        (allowExcuse := False) (allowVerifyMac := False)
        (spqrRecvTerm := fun _ _ => False)
        (allowSetSessionState := True) (allowAllocFormat := True) (allowConsumeMk := True)
        (dhRatchetEvict := true) (tryDecryptPred := cliProtocolOps.tryDecryptPred)
        (bobPre := cliProtocolOps.bobPre) (bobEval := cliProtocolOps.bobEval)
        (createChainEval := cliProtocolOps.createChainEval)
        (consumeMk := ⟨cliProtocolOps.consumeMkEval, cliProtocolOps.consumeMk_seed_len_lt⟩)
        (consumeMkDom := cliProtocolOps.consumeMkDom)
        (verifyMacEval := cliProtocolOps.verifyMacEval)
        (deriveKeys := cliProtocolOps.deriveKeys)
        (commitSpqrState := true)
        (signalMsgTryFromDom := cliProtocolOps.signalMsgTryFromDom)
        (signalMsgTryFromEval := cliProtocolOps.signalMsgTryFromEval)
        (signalMsgTryFrom_ser_len := cliProtocolOps.signalMsgTryFrom_ser_len)
        (allowPksmTryFrom := True) (allowSetUnack := False)
        hplStart hplFmt hrt hwire rfl bug02_nonProtocol_loaded_ok bug02_protocolCoreSubCtxs_ok
        (fun _ => hfmt_load) (fun h => False.elim h)
        (fun sretPtr slicePtr dq bs pa sa _ =>
          cli_signal_msg_try_from_of_ctx (ExtraCtx := emp) hplStart hrt hwire
            bug02_nonProtocol_loaded_ok bug02_protocolCoreSubCtxs_ok bug02_protocolCodecsCore_ok
            sretPtr slicePtr dq bs pa sa)
        (fun _ =>
          cli_pksm_try_from_of_ctx (ExtraCtx := emp) hplStart hrt hwire
            bug02_nonProtocol_loaded_ok bug02_protocolCoreSubCtxs_ok bug02_protocolCodecsCore_ok)
        (fun h => False.elim h)
        (fun _ =>
          cli_set_session_state_of_ctx (ExtraCtx := emp) hplStart
            bug02_nonProtocol_loaded_ok bug02_protocolCoreSubCtxs_ok bug02_setSessionState_ok)
        (fun h => False.elim h)
        (cli_handshake_keys_derive_of_ctx (ExtraCtx := emp) hplStart
          bug02_nonProtocol_loaded_ok bug02_protocolCoreSubCtxs_ok
          (bug02_protocolRatchetPqxdh_ok.trans protocolRatchetPqxdhCtx_to_handshakeKeysDerive))
        (cli_initialize_bob_session_of_ctxs (ExtraCtx := emp) (bobPre := cliProtocolOps.bobPre)
          hplStart hrt hwire {} {} bug02_nonProtocol_loaded_ok bug02_protocolCoreSubCtxs_ok
          (bug02_protocolRatchetPqxdh_ok.trans protocolRatchetPqxdhCtx_to_pqxdhAccept)
          (bug02_protocolRatchetPqxdh_ok.trans protocolRatchetPqxdhCtx_to_initBobSession)
          bug02_pqxdhCanon_ok bug02_edwardsTorsionFree_ok
          (fun pP aP sP dqP dqK u aK pa sa =>
            cli_spqr_initial_state_b2a_bounded_of_nonProtocol bug02FullPlacement hrt
              bug02InitInp Q0 s0.sp γ hnp mainCtx_to_maxLogOff hm_ctx 1572864 384
              (by decide) (by decide) pP aP sP dqP dqK u aK pa sa))
        (fun h => False.elim h)
        (cli_root_key_create_chain_of_ctx (ExtraCtx := emp) hplStart hrt hwire
          bug02_nonProtocol_loaded_ok bug02_protocolCoreSubCtxs_ok
          (bug02_protocolRatchetPqxdh_ok.trans protocolRatchetPqxdhCtx_to_rootKeyCreateChain))
        (fun h => False.elim h)
        (cli_ratchet_find_recv_ck_of_ctx (ExtraCtx := emp) hplStart hwire
          bug02_nonProtocol_loaded_ok bug02_protocolCoreSubCtxs_ok bug02_findRecvChain_ok)
        (fun _ =>
          cli_ratchet_consume_mk_of_ctxs (ExtraCtx := emp)
            (consumeMkDom := cliProtocolOps.consumeMkDom)
            hplStart hrt hwire bug02TlsLayout rfl bug02_nonProtocol_loaded_ok
            bug02_protocolCoreSubCtxs_ok bug02_findRecvChain_ok
            (bug02_protocolRatchetPqxdh_ok.trans protocolRatchetPqxdhCtx_to_consumeMk)
            bug02_ratchetPanicLoc_ok)
        (fun pP aP sP dqP dqK params ePre pa sa =>
          cli_spqr_initial_state_of_nonProtocol bug02FullPlacement hrt
            bug02InitInp Q0 s0.sp γ hnp mainCtx_to_maxLogOff hm_ctx
            pP aP sP dqP dqK params ePre pa sa)
        (fun _ _ _ _ _ _ _ _ _ =>
          LibsignalBinary.Proofs.Cli.Stores1.abiCallOk_of_pre_false fun _ =>
            (sepConj_elim_left _ _).trans
              (pure_elim fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hterm, _, _⟩ =>
                pure_intro hterm))
        (fun h => False.elim h)
    let ext : CliExternalSubsystemDeps onExit bug02Pl mainCtx m realCrypto.F realPqxdhPrims.K
        bug02ProtocolOps cliStoresSpqrOps cliSpqrSendBudgets cliSessCodecPhys cliSessCodecSlots
        cliKeyCodecPhys cliKeyCodecSlots cliCallocStack cliHookStack (CliAbortPre abortTidEnv) :=
      { runtime := hrt
        runtimeCtx := nonProtocol_to_runtime hnp
        wire := hwire
        wireCtx := nonProtocol_to_wire hnp
        protocolWire := cli_protocolExtWire_of_nonProtocol (ExtraCtx := emp) hplStart hrt hwire
          bug02_nonProtocol_loaded_ok bug02_protocolCoreSubCtxs_ok.core
        protocol := hproto
        spqrSend := cliSpqrSendExtDeps_of_nonProtocol bug02FullPlacement hrt bug02InitInp Q0
          s0.sp γ lseFlag hnp
          (fun _ => mainCtx_to_loaded bug02_protocolCoreSubCtxs_ok.crypto)
          (fun _ => mainCtx_to_loaded bug02_protocolRatchetPqxdh_ok)
          hlse mainCtx_to_maxLogOff hm_ctx fun _ macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr
            ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver
            macKey addrOwn serializedAddrs srk counter prevCounter ct pqMsg localIk remoteIk
            pa sa haddr =>
          abiCallOk_conseq
            (signal_message_new_valid_sym_ok realCrypto.F m hwire_ext hprost
              macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr
              sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey addrOwn serializedAddrs srk
              counter prevCounter ct pqMsg localIk remoteIk pa sa haddr
              bug02FullPlacement.protocolFull.core hrt
              (mainCtx_to_loaded bug02_protocolCoreSubCtxs_ok.core)
              (mainCtx_to_loaded bug02_protocolCoreSubCtxs_ok.crypto)
              (mainCtx_to_loaded bug02_protocolCodecs_ok)
              (nonProtocol_to_runtime hnp) hm_ctx
              (cli_sha256_compress_of_nonProtocol bug02FullPlacement bug02InitInp Q0 s0.sp γ hnp hm_ctx)
              (cli_memcpy_uninit_of_nonProtocol bug02FullPlacement hnp)
              (cli_memset_uninit_of_nonProtocol bug02FullPlacement hnp))
            (show smNewStackNeed m ≤ cliSpqrSendBudgets.signalMsgNewStack by
              dsimp only [smNewStackNeed, cliSpqrSendBudgets]; rw [hms, hfs]; decide)
            (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        spqrSendPanic := cliSpqrSendPanicExtDeps_of_nonProtocol bug02FullPlacement hrt
          bug02InitInp Q0 s0.sp γ lseFlag hnp
          (fun _ => mainCtx_to_loaded bug02_protocolCoreSubCtxs_ok.crypto)
          (fun _ => mainCtx_to_loaded bug02_protocolRatchetPqxdh_ok) hlse hm_ctx
          (cliPanicLocContracts_of_nonProtocol bug02FullPlacement bug02TlsLayout bug02InitInp Q0
            s0.sp γ lseFlag featWord (Entails.trans (sepConj_elim_left _ _)
              bug02_nonProtocol_loaded_ok))
        decode_varint_slow_ok := cli_decode_varint_slow_of_nonProtocol (ExtraCtx := emp)
          hplStart hrt hwire bug02_nonProtocol_loaded_ok bug02_protocolCoreSubCtxs_ok.core
        kem_pub_key_len_ok := cli_kem_pub_key_len_of_nonProtocol (ExtraCtx := emp)
          hplStart hrt hwire bug02_nonProtocol_loaded_ok bug02_protocolCoreSubCtxs_ok.core
        service_id_parse_ok := cli_service_id_parse_of_nonProtocol (ExtraCtx := emp)
          hplStart hrt hwire bug02_nonProtocol_loaded_ok bug02_protocolCoreSubCtxs_ok.core
        protocol_addr_fmt_ok := cli_protocol_addr_fmt_of_nonProtocol (ExtraCtx := emp)
          hplStart hplFmt hrt bug02_nonProtocol_loaded_ok hfmt_load
          bug02_protocolCoreSubCtxs_ok.fmtPrimary
        identity_key_decode_ok := cli_identity_key_decode_of_nonProtocol (ExtraCtx := emp)
          hplStart bug02_protocolCoreSubCtxs_ok.core
        public_key_eq_ok := cli_public_key_eq_of_nonProtocol (ExtraCtx := emp)
          hplStart hwire bug02_nonProtocol_loaded_ok bug02_protocolCoreSubCtxs_ok.core
        public_key_serialize_ok := cli_public_key_serialize_of_nonProtocol (ExtraCtx := emp)
          hplStart hrt bug02_nonProtocol_loaded_ok bug02_protocolCoreSubCtxs_ok.core
        identity_key_pair_try_from_ok := cli_identity_key_pair_try_from_of_nonProtocol
          (ExtraCtx := emp) hplStart hrt hwire bug02_nonProtocol_loaded_ok
          bug02_protocolCoreSubCtxs_ok
        session_record_deserialize_ok := cli_session_record_deserialize_of_nonProtocol
          (ExtraCtx := emp) hplStart hrt hwire bug02_nonProtocol_loaded_ok
          bug02_protocolCoreSubCtxs_ok
        session_record_serialize_ok := cli_session_record_serialize_of_nonProtocol
          (ExtraCtx := emp) hplStart hrt hwire bug02_nonProtocol_loaded_ok
          bug02_protocolCoreSubCtxs_ok bug02_sessionSerialize_ok
        pre_key_record_deserialize_ok := cli_pre_key_record_deserialize_of_nonProtocol
          (ExtraCtx := emp) hplStart hrt hwire bug02_nonProtocol_loaded_ok
          bug02_protocolCoreSubCtxs_ok
        spqr_recv_panic := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hterm _ _ =>
          False.elim hterm }
    have hpExt := mkCliParseExtDeps hplStart.cliAll hcli_ctx hm_ctx ext
    have hsExt := mkCliStoresExtDeps hplStart.cliAll hcli_ctx hm_ctx ext
    have hs := mkCliExtStoresSpqr hplStart.cliAll bug02FullPlacement.cliStoresSyms hcli_ctx
      (Entails.trans hload_proj bug02_cliStoresDirPut_ok) hm_ctx
      bug02FullPlacement.protocolFull.log_align cli_dec_phys_le cli_dec_slots_le
      cli_add_phys_le cli_add_slots_le ext
    have hleaf := LibsignalBinary.Proofs.Cli.Stores1.cliMainRunLeafDeps_mk
      hplStart.cliAll.parse (cliAllLoadedCtx_to_parse hcli_ctx) hpExt
      hplStart.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx) hsExt
      fun s dP nP dqD dqN d n pa sa =>
        LibsignalBinary.Proofs.Cli.Parse.path_stores_ok m s dP nP dqD dqN d n pa sa
          hplStart.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx) ext.runtimeCtx hm_ctx
    obtain ⟨hstk_init, _, _⟩ := hrmStack_bounds m bug02ProtocolOps cliStoresSpqrOps
    have hhrm_ctx : mainCtx ⊢ LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliHrmLoadedCtx bug02Pl :=
      Entails.trans hload_proj bug02_cliHrm_loaded_ok
    have hinit_env : Bug02InitiateEnv onExit bug02Pl mainCtx m realCrypto.F realPqxdhPrims.K
        bug02ProtocolOps cliStoresSpqrOps (CliAbortPre abortTidEnv) :=
      { hpl := hplStart.cliAll.hrm
        hcode := Entails.trans hload_proj bug02_mutantInitiate_loaded_ok
        hmemcpy := hrm_ctx_memcpy hhrm_ctx
        hcoins := hrm_ctx_coins hhrm_ctx
        hhsData1 := Entails.trans hload_proj bug02_cliHandshakeData1_ok
        hvtStores := stores_trait_vtables_of_hrm_ctx hhrm_ctx
        hmaxLogOff := mainCtx_to_maxLogOff
        hrt := ext.runtimeCtx
        hm := hm_ctx
        hs := hs
        hkemPubSer := fun rawPtr dq rawBs pa sa =>
          (by decide : bug02Pl.atomAddr
            CryptoVerification.BugInjection.MutantAtoms.rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCsluRIhIFoUaA_23libsignal_cli_handshakeAtomId =
            bug02Pl.atomAddr handshakeKemPubSerializeAtom.id) ▸
            kem_public_key_serialize_hrm_ok m rawPtr dq rawBs pa sa hplStart.cliAll.hrm
              hhrm_ctx ext.runtimeCtx hm_ctx hrt
        hdropSs := fun selfPtr sd pa sa =>
          (by decide : bug02Pl.atomAddr
            CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId =
            bug02Pl.atomAddr handshakeDropGlueSessionStructureAtom.id) ▸
            handshake_drop_glue_session_structure_hrm_ok m selfPtr sd pa sa hplStart.cliAll.hrm
              hhrm_ctx ext.runtimeCtx hm_ctx
        hcst8Addr := by decide
        archiveCurrBounded_none := hproto.archiveCurrBounded_none
        encaps_len := hproto.encaps_len
        public_key_serialize_ok := hproto.public_key_serialize_ok
        public_key_verify_sig_ok := hproto.public_key_verify_sig_ok
        private_key_derive_pub_ok := hproto.private_key_derive_pub_ok
        x25519_static_drop_ok := hproto.x25519_static_drop_ok
        identity_key_same_account_ok := hproto.identity_key_same_account_ok
        private_key_calc_agr_ok := hproto.private_key_calc_agr_ok
        kyber_encaps_ok := hproto.kyber_encaps_ok trivial
        kem_ct_serialize_ok := hproto.kem_ct_serialize_ok
        handshake_keys_derive_ok := hproto.handshake_keys_derive_ok
        root_key_create_chain_ok := hproto.root_key_create_chain_ok
        spqr_chain_params_ok := hproto.spqr_chain_params_ok
        spqr_initial_state_ok := hproto.spqr_initial_state_ok
        session_state_new_ok := hproto.session_state_new_ok
        session_state_with_recv_ok := hproto.session_state_with_recv_ok
        session_state_with_send_ok := hproto.session_state_with_send_ok
        session_state_set_kyber_ct_ok := hproto.session_state_set_kyber_ct_ok
        session_record_promote_state_ok := hproto.session_record_promote_state_ok }
    have hinit_sym : bug02Pl.symAddr handshakeInitiateSym = bug02Pl.atomAddr bug02InitiateAtom.id := by
      decide
    have hrm : CliHrmContracts onExit bug02Pl mainCtx m bug02Hops (CliAbortRunEnv abortTidEnv) :=
      { initiate_ok := fun sr rp lp sp ip bp np dr dl db df dt dsp ent rn rd ln ld c1 c2 c3 bdl tp pa sa =>
          hinit_sym.symm ▸
            bug02_handshake_initiate_ok m bug02ProtocolOps cliStoresSpqrOps bug02Hops
              (CliAbortRunEnv abortTidEnv) sr rp lp sp ip bp np dr dl db df dt dsp
              ent rn rd ln ld c1 c2 c3 bdl tp pa sa hinit_env rfl rfl rfl
              (Nat.le_refl _) (Nat.le_refl _) hstk_init
        decrypt_prekey_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
          LibsignalBinary.Proofs.Cli.Stores1.abiCallOk_of_pre_false fun _ => by
            dsimp only [LibsignalBinary.Proofs.Cli.HrmSpecs.handshakeDecryptPrekeySpec, bug02Hops]
            exact (sepConj_elim_left _ _).trans (pure_elim fun h =>
              pure_intro h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        encrypt_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
          LibsignalBinary.Proofs.Cli.Stores1.abiCallOk_of_pre_false fun _ => by
            dsimp only [LibsignalBinary.Proofs.Cli.HrmSpecs.ratchetEncryptSpec, bug02Hops]
            exact (sepConj_elim_left _ _).trans (pure_elim fun h =>
              pure_intro h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        decrypt_signal_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
          LibsignalBinary.Proofs.Cli.Stores1.abiCallOk_of_pre_false fun _ => by
            dsimp only [LibsignalBinary.Proofs.Cli.HrmSpecs.ratchetDecryptSignalSpec, bug02Hops]
            exact (sepConj_elim_left _ _).trans (pure_elim fun h =>
              pure_intro h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) }
    have hmain_deps : MainCalleeDeps onExit bug02Pl mainCtx m
        (LibsignalBinary.Proofs.Cli.MainExec.BoundedRunDom (cliRunDom bug02Hops))
        (cliRunEval bug02Hops) (cliRunPhys bug02ProtocolOps bug02Hops)
        (cliRunSlots bug02ProtocolOps bug02Hops) (cliRunStack m bug02ProtocolOps bug02Hops)
        (CliAbortRunEnv abortTidEnv) :=
      { placement := hplStart.cliAll, loadedCtx := hcli_ctx
        mainCode := Entails.trans (nonProtocol_to_core hnp)
          (by unfold LibsignalBinary.Proofs.LinkBase.LibsignalCliCoreLoaded
                LibsignalBinary.Proofs.Cli.Base.CliLoadedCtx; sep_cancel)
        runtime := hrt
        runtimeCtx := ext.runtimeCtx, mallocCtx := hm_ctx, address_ok := hleaf.cli_address_ok
        run_ok := fun sr cp sp ip np di df dt ent c st inp tp' pa sa =>
          LibsignalBinary.Proofs.Cli.MainRun.cli_run_ok m bug02ProtocolOps bug02Hops ext.protocol
            hleaf hrm hplStart.cliAll hcli_ctx ext.runtimeCtx hm_ctx
            sr cp sp ip np di df dt ent c st inp tp' pa sa }
    let pairs := transparentArgvPairs (cliInputs0 bug02InitInp)
    refine ⟨LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec m
        (cliRunDom bug02Hops) (cliRunEval bug02Hops)
        (cliRunPhys bug02ProtocolOps bug02Hops) (cliRunSlots bug02ProtocolOps bug02Hops)
        (cliRunStack m bug02ProtocolOps bug02Hops) abortTidEnv (execveArgvPtr s0.sp) v pairs
        fs0.entries (some bug02Tape.toList) [] [] (2 ^ 30) 130800,
      t.2.2, emp,
      LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec_frameX30 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _,
      ?_,
      LibsignalBinary.Proofs.Cli.MainExec.cli_exec_main_ok hmain_deps (execveArgvPtr s0.sp) v pairs
        fs0.entries (some bug02Tape.toList) [] []
        (cliAbortTidEnv_to_runEnv abortTidEnv) (2 ^ 30) 130800,
      ?_, ?_⟩
    · dsimp only [LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec]
      unfold mainStackNeed cliRunStack
      have := m.mallocStackNeed_le; have := m.reallocStackNeed_le; have := m.freeStackNeed_le
      change _ ≤ 6283264
      have hsm : 143152 + bug02ProtocolOps.callStack + bug02HrmStack ≤ 6283264 := cli_stack_main_le
      have hhs : bug02Hops.hrmStack = bug02HrmStack := rfl
      rw [hhs]; omega
    · intro rb_in hx0 hx1
      obtain ⟨_, hsp_eq, _, _⟩ := cli_loadState_sp_and_cap hbrk hascii_inp hfit_inp hload
      have htail_bnd : (execveArgvPtr s0.sp + 8#64).toNat + 8 * pairs.length ≤ 2 ^ 64 := by
        rw [hsp_eq]; exact transparent_argvPtr_tail_bound (cliInputs0_valid hascii_inp hfit_inp)
      have hplen : pairs.length = v.rawArgs.length := by
        dsimp only [pairs]
        rw [transparentArgvPairs_cliInputs0_length bug02InitInp, hargv_eq]
        rfl
      have hpbs : ∀ k (hk : k < pairs.length) (_ : k < v.rawArgs.length),
          pairs[k].2 = bytesOfString v.rawArgs[k] := fun k hk hk' => by
        dsimp only [pairs] at hk ⊢
        exact (transparentArgvPairs_cliInputs0_snd bug02InitInp k hk).trans
          (congrArg bytesOfString (list_getElem_congr hargv_eq k
            (transparentArgvPairs_cliInputs0_length bug02InitInp ▸ hk) hk'))
      have hpa_ok := mainValidPhys_default_le bug02ProtocolOps cliStoresSpqrOps bug02HrmStack
        cliOtrMaxPhys cli_otr_phys_le cli_phys_gib2_le ([] : List (BitVec 8)).length
      have hsa_ok := mainValidSlots_default_le bug02ProtocolOps cliStoresSpqrOps bug02HrmStack
        cliOtrMaxSlots cli_otr_slots_le cli_slots_gib2_le ([] : List (BitVec 8)).length
      have hpre_v : ∀ pn pd, parseCliAddress uuidTryParse v.addrBytes = some (pn, pd) →
          bug02Tape.toList.length ≤ FILE_CAP →
          LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap v [] = true →
          ¬ (LibsignalBinary.Proofs.Cli.MainExec.validIsSend v = true ∧
             LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT < ([] : List (BitVec 8)).length) →
          cliRunDom bug02Hops fs0.entries (v.toCallVal pn pd) {}
            (LibsignalBinary.Proofs.Cli.MainExec.validEffInput v []) bug02Tape.toList ∧
          (∀ st' out, cliRunEval bug02Hops fs0.entries (v.toCallVal pn pd) {}
            (LibsignalBinary.Proofs.Cli.MainExec.validEffInput v []) bug02Tape.toList =
              .ok (st', out) →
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
             if bug02Tape.toList.length ≤ FILE_CAP ∧
                LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap v [] = true ∧
                ¬ (LibsignalBinary.Proofs.Cli.MainExec.validIsSend v = true ∧
                   LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT < ([] : List (BitVec 8)).length) ∧
                (cliRunEval bug02Hops fs0.entries (v.toCallVal pn pd) {}
                  (LibsignalBinary.Proofs.Cli.MainExec.validEffInput v [])
                  bug02Tape.toList).isPanic
               then ⌜Q0 .aborted⌝ ∗ abortEnv else emp
           | none => emp) := by
        rw [hparse_v]
        dsimp only
        have hcap : bug02Tape.toList.length ≤ FILE_CAP := by rw [bug02Tape.toList_length]; decide
        have hwin : LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap v [] = true := by decide
        have hnover : ¬ (LibsignalBinary.Proofs.Cli.MainExec.validIsSend v = true ∧
            LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT < ([] : List (BitVec 8)).length) := by
          decide
        have hwin_cmd : LibsignalBinary.Proofs.Cli.MainBridge8.cmdWithinStdinCap cmd [] = true := by
          decide
        have hnover_cmd : ¬ (LibsignalBinary.Proofs.Cli.MainBridge8.cmdIsSend cmd = true ∧
            maxPlaintextBytes < ([] : List (BitVec 8)).length) := by
          decide
        rw [show v.toCallVal rName rDev = .init rName rDev bdlBytes from rfl,
          show LibsignalBinary.Proofs.Cli.MainExec.validEffInput v [] = [] from rfl]
        cases hre : cliRunEval bug02Hops fs0.entries (.init rName rDev bdlBytes) {} [] bug02Tape.toList with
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
            change (match cliRunEval bug02Hops fs0.entries (.init rName rDev bdlBytes) {}
              [] bug02Tape.toList with | _ => _) = _
            rw [hre]
          rw [ht2]; simp only [hcap, hwin, hnover, true_and, ↓reduceIte,
            LibsignalBinary.Proofs.Cli.HrmSpecs.HrmEval.isPanic]
          exact pure_sepConj_intro_left ho.symm Entails.rfl
        | err =>
          have ht2 : t.2.2 = false := by dsimp only [t]; rw [hre]
          rw [ht2]; simp only [LibsignalBinary.Proofs.Cli.HrmSpecs.HrmEval.isPanic,
            Bool.false_eq_true, and_false, ↓reduceIte]
          exact Entails.rfl
        | ok val =>
          have ht2 : t.2.2 = false := by dsimp only [t]; rw [hre]
          rw [ht2]; simp only [LibsignalBinary.Proofs.Cli.HrmSpecs.HrmEval.isPanic,
            Bool.false_eq_true, and_false, ↓reduceIte]
          exact Entails.rfl
      refine Entails.trans (sepConj_mono (Entails.trans (by sep_cancel : _ ⊢
        LibsignalBinary.Proofs.Cli.MainExecParse1.CliArgvCstrsOwn (execveArgvPtr s0.sp + 8#64) pairs ∗
          LibsignalBinary.Proofs.Cli.Coins.CoinsGlobalsOwn bug02Pl 1#64 0 ∗
          AtomSep.stdinStream [] ∗
          LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures.AesHwStorageInv bug02Pl ∗
          LibsignalBinary.Proofs.Spqr.Spec.SpqrWritableInit bug02Pl ∗ AtomSep.fdCredit 1 ∗
          fsEntries .full fs0.entries ∗ stdoutStream [] ∗ m.Heap (2 ^ 30) 130800)
        (by
          sep_rw [LibsignalBinary.Proofs.Spqr.Gf16Accel.spqrOnceStorageInv_of_init bug02Pl]
          dsimp only [CliHwStorageInv]; sep_cancel : _ ⊢
          LibsignalBinary.Proofs.Cli.MainExecParse1.CliArgvCstrsOwn (execveArgvPtr s0.sp + 8#64) pairs ∗
            LibsignalBinary.Proofs.Cli.Coins.CoinsGlobalsOwn bug02Pl 1#64 0 ∗
            AtomSep.stdinStream [] ∗ CliHwStorageInv bug02Pl ∗ AtomSep.fdCredit 1 ∗
            fsEntries .full fs0.entries ∗ stdoutStream [] ∗ m.Heap (2 ^ 30) 130800)) hab_al) ?_
      dsimp only [abortEnv, abortTidEnv, CliAbortTidEnv]
      repeat rw [AtomSep.sepConj_assoc]
      exact Entails.rfl
    · intro _ rb_out _ _ _
      have herr_stream : abortEnv ⊢ stderrStream [] := by dsimp only [abortEnv, CliAbortEnv]; sep_cancel
      have hcap : bug02Tape.toList.length ≤ FILE_CAP := by rw [bug02Tape.toList_length]; decide
      have hwin : LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap v [] = true := by decide
      have hnover : ¬ (LibsignalBinary.Proofs.Cli.MainExec.validIsSend v = true ∧
          LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT < ([] : List (BitVec 8)).length) := by
        decide
      have hwin_cmd : LibsignalBinary.Proofs.Cli.MainBridge8.cmdWithinStdinCap cmd [] = true := by
        decide
      have hnover_cmd : ¬ (LibsignalBinary.Proofs.Cli.MainBridge8.cmdIsSend cmd = true ∧
          maxPlaintextBytes < ([] : List (BitVec 8)).length) := by
        decide
      dsimp only [LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec]
      unfold LibsignalBinary.Proofs.Cli.MainExec.cliMainPost
      dsimp only [Option.getD, List.nil_append]
      rw [hparse_v]
      simp only [hcap, hwin, hnover, and_self, ↓reduceDIte, ↓reduceIte]
      rw [show v.toCallVal rName rDev = .init rName rDev bdlBytes from rfl,
        show LibsignalBinary.Proofs.Cli.MainExec.validEffInput v [] = [] from rfl]
      cases hre : cliRunEval bug02Hops fs0.entries (.init rName rDev bdlBytes) {} [] bug02Tape.toList with
      | panic =>
        have ht2 : t.2.2 = true := by dsimp only [t]; rw [hre]
        rw [ht2]; simp only [↓reduceIte]
        exact Entails.trans (by sep_cancel : _ ⊢ ⌜False⌝) (false_elim _)
      | err =>
        have ht : t = ([], fs0.entries, false) := by dsimp only [t]; rw [hre]
        have ho : oBug = .exited 1 [] (fsView { entries := fs0.entries }) := by
          rw [fsView_entries_eq fs0]
          dsimp only [oBug]; unfold cliExecEval; rw [hparse_addr]
          simp only [hcap, hwin_cmd, hnover_cmd, and_self, ↓reduceIte]
          dsimp only [cmd, LibsignalBinary.Proofs.Cli.MainBridge8.cmdToCallVal,
            LibsignalBinary.Proofs.Cli.MainBridge8.cmdEffInput,
            LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty]
          change (match cliRunEval bug02Hops fs0.entries (.init rName rDev bdlBytes) {}
            [] bug02Tape.toList with | _ => _) = _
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
              (cliRunPhys bug02ProtocolOps bug02Hops) ([] : List (BitVec 8)).length ≤ pa' ∧
            130800 - LibsignalBinary.Proofs.Cli.MainExec.mainValidSlots
              (cliRunSlots bug02ProtocolOps bug02Hops) ([] : List (BitVec 8)).length ≤ sa' ∧
            rb_out.x0 = 1#64⌝ ∗
          (stdoutStream [] ∗ stderrStream [] ∗ fsEntries .full fs0.entries)) ?_
        exact pure_sepConj_elim_left fun ⟨_, _, hr0⟩ => by
          refine Entails.trans ?_ (sepExists_intro _ 1)
          exact pure_sepConj_intro_left ⟨by decide, hr0, ho.symm⟩ Entails.rfl
      | ok val =>
        rcases val with ⟨st', out⟩
        have ht : t = (out, commitStoresEntries fs0.entries st', false) := by dsimp only [t]; rw [hre]
        have ho : oBug = .exited 0 out (fsView { entries := commitStoresEntries fs0.entries st' }) := by
          rw [← fsView_with_entries_eq fs0]
          dsimp only [oBug]; unfold cliExecEval; rw [hparse_addr]
          simp only [hcap, hwin_cmd, hnover_cmd, and_self, ↓reduceIte]
          dsimp only [cmd, LibsignalBinary.Proofs.Cli.MainBridge8.cmdToCallVal,
            LibsignalBinary.Proofs.Cli.MainBridge8.cmdEffInput,
            LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty]
          change (match cliRunEval bug02Hops fs0.entries (.init rName rDev bdlBytes) {}
            [] bug02Tape.toList with | _ => _) = _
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
              (cliRunPhys bug02ProtocolOps bug02Hops) ([] : List (BitVec 8)).length ≤ pa' ∧
            130800 - LibsignalBinary.Proofs.Cli.MainExec.mainValidSlots
              (cliRunSlots bug02ProtocolOps bug02Hops) ([] : List (BitVec 8)).length ≤ sa' ∧
            rb_out.x0 = 0#64⌝ ∗
          (stdoutStream out ∗ stderrStream [] ∗ fsEntries .full (commitStoresEntries fs0.entries st'))) ?_
        exact pure_sepConj_elim_left fun ⟨_, _, hr0⟩ => by
          refine Entails.trans ?_ (sepExists_intro _ 0)
          exact pure_sepConj_intro_left ⟨by decide, hr0, ho.symm⟩ Entails.rfl

-- Name-resolution check: `disproof` has the fully qualified target type.
example : BugInjection.Computational.BinaryRefinementRefuted
    CryptoVerification.BugInjection.mutantCliElfBytes := disproof

#print axioms disproof

end BugInjection.Mutants.Synthetic.Bug02.DisproofComputational
