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
import LibsignalBinary.Proofs.Crypto.BundleSpec
import LibsignalBinary.Proofs.Crypto.Top
import LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures
import LibsignalBinary.Proofs.Spqr.Spec
import LibsignalBinary.Proofs.Spqr.Gf16Accel
import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf
import LibsignalBinary.Proofs.Protocol.CodecsProst
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5c
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5
import LibsignalBinary.Proofs.Protocol.PoolAlloc4d
import LibsignalBinary.Proofs.Protocol.Pqxdh3a
import LibsignalBinary.Proofs.Protocol.Pqxdh4a
import LibsignalBinary.Proofs.Protocol.SessionBuild5a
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
import BugInjection.Proofs.Computational.Tier1b.SpqrRecvNoDecaps
import BugInjection.Proofs.Computational.Tier1b.Bug09Witness
import BugInjection.Proofs.Computational.Bug09.Carve
import BugInjection.Proofs.Computational.Bug09.PqxdhAccept
import BugInjection.Proofs.Computational.Bug09.InitBob

/-!
# Computational Disproof of `Synthetic/Bug09` (`synthetic-zero-base-key-pqxdh`)

Unconditionally proves `BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes`
(`0` `sorry`, standard axioms only) on the stock-linked AArch64 `libsignal-cli` mutant ELF for
`synthetic-zero-base-key-pqxdh` (`<Pqxdh as Handshake>::accept` skips `PublicKey::is_canonical`
on `their_ephemeral_key` and replaces low-order `calculate_agreement` errors on DH2/DH3/DH4 with
`[0u8; 32]`).

## Proof Structure
1. **Static ELF64 carving (`Bug09.Carve`):** carves `mutantCliElfBytes` against `bug09Pl`,
   projecting `CliNonProtocolLoaded` (`CryptoFullLoadedCtx`), `ProtocolCoreSubCtxs`, focused
   clean `Protocol` sub-contexts, and the mutated `bug09PqxdhAcceptAtom`.
2. **Patched machine-code contract (`Bug09.PqxdhAccept` + `Bug09.InitBob`):** proves
   `bug09_pqxdh_accept_sym_ok` matching `pqxdhAcceptSpecWith bug09BobPreDecapsOk
   (bug09AcceptEval F kyberDecaps)`, plugged into `Bug09.InitBob.initialize_bob_session_with_ok`
   and `cliExtProtocol_of_ratchetCore`.
3. **Whole-process execution (`MutantStartup` + `MainExec` + `SpqrRecvNoDecaps`):** drives
   `_start → main → exit` on `bug09RecvInp` with `allowSampleNttExcuse := False` and
   `cli_spqr_recv_noDecaps_pool_of_nonProtocol` (zero `SampleNttExcuseCtx`), establishing
   unconditional `cliRun elf bug09RecvInp = some oBug`.
4. **Pure separation (`Bug09Witness` + `RoundtripRefute`):** `oBug` exits `0` with `[0x42#8]`
   whereas clean `pqRecvPrekeyModel` returns `some none` (`exit 1`), refuting `CliPqxdhElfCorrect`.
-/

@[expose] public section

set_option autoImplicit false

namespace BugInjection.Mutants.Synthetic.Bug09.DisproofComputational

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
open CryptoGames.HMAC (keyToBytes32)
open CryptoVerification.E2E (wirePrekey)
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
open LibsignalBinary.Proofs.Crypto.BundleSpec (
  cryptoFullLoadedCtx_curve25519 cryptoFullLoadedCtx_mlkem
)
open LibsignalBinary.Proofs.Protocol.CodecsProst (protocolProstPrimitives_ok)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5c (smNewStackNeed)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5 (signal_message_new_valid_sym_ok)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (ProtocolExtSpqr)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4d (abiCallOk_conseq)
open LibsignalBinary.Proofs.Protocol.Pqxdh3a (
  pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed pqxdhAcceptSubStack
)
open LibsignalBinary.Proofs.Protocol.Pqxdh4a (
  initBobPostAcceptSubStack initializeBobSessionSpec
)
open LibsignalBinary.Proofs.Protocol.Placement2 (ProtocolExtRoCtx)
open LibsignalBinary.Proofs.Protocol.SessionBuild5a (sessionStateWithSenderChainStackNeed)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (parseCliAddress CliHwStorageInv)
open LibsignalBinary.Proofs.Cli.Stores1 (abiCallOk_of_pre_false)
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
  cliAbortTidEnv_to_runEnv cliAbortRunEnv_with_fsEntries
  CliMainStartupCtx CliMainSpatialPre
)
open LibsignalBinary.Proofs.Cli.MainExecStartup (cliShaHwStorageInv cliMkMallocngGib2)
open LibsignalBinary.Proofs.Cli.MainBridge2 (validCliAddress_of_pair)
open LibsignalBinary.Proofs.Cli.MainBridge8 (
  cliExecEval mainValidPhys_default_le mainValidSlots_default_le
  pqCmd_argv_valid_for pqInputs_dirs_loadable pqInputsFor_files_loadable pqInputsFor_coins_entry
)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  pqRecvInputsFor_partyAddress pqxdhPartyInSpecDomainFor_partyAddress_iff
  validAddressPair_partyAddress
)
open LibsignalBinary.Proofs.Cli.MainDeps (
  CliExternalSubsystemDeps hrmStack_bounds
  mkCliParseExtDeps mkCliStoresExtDeps mkCliExtStoresSpqr
)
open LibsignalBinary.Proofs.Cli.LinkBudgets (
  cliAddEpochMaxPhys cliAddEpochMaxSlots cliCallocStack cliDecodeMaxPhys cliDecodeMaxSlots
  cliHookStack cliKeyCodecPhys cliKeyCodecSlots cliOtrMaxPhys cliOtrMaxSlots
  cliProtocolOps cliSessCodecPhys cliSessCodecSlots cliSpqrInitB2A cliSpqrSendBudgets
  cli_add_phys_le cli_add_slots_le cli_dec_phys_le cli_dec_slots_le
  cli_otr_phys_le cli_otr_slots_le cli_phys_gib2_le cli_slots_gib2_le cli_stack_main_le
)
open LibsignalBinary.Proofs.Cli.LinkExtExtraProjections (
  cliRuntimeFmtPlacement_of_full nonProtocol_to_cliRuntimeFmt
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  cliPanicLocContracts_of_nonProtocol cliStartupPlacement_of_full
  cli_memcpy_uninit_of_nonProtocol cli_memset_uninit_of_nonProtocol
  cli_rust_alloc_zeroed_gib2_10908_of_nonProtocol
  nonProtocol_to_cliAll nonProtocol_to_core nonProtocol_to_cryptoFull
  nonProtocol_to_protocolExtRo nonProtocol_to_runtime nonProtocol_to_wire
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3 (
  cli_decode_varint_slow_gib2_ok
  cli_spqr_initial_state_b2a_bounded_of_nonProtocol cli_spqr_initial_state_of_nonProtocol
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrSend (
  cliProtocolExtCrypto_of_nonProtocol cliSpqrSendExtDeps_of_core
  cliSpqrSendPanicExtDeps_of_ckNext cli_ck_message_keys_of_ctx cli_ck_next_chain_key_of_ctx
  cli_sha256_compress_of_nonProtocol
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (
  mainCtx_to_loaded mainCtx_to_mCtx mainCtx_to_maxLogOff protocolExtWire_of_loaded
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (
  cliExtProtocol_of_ratchetCore cli_decode_varint_slow_of_nonProtocol
  cli_handshake_keys_derive_of_ctx cli_identity_key_decode_of_nonProtocol
  cli_identity_key_pair_try_from_of_nonProtocol cli_kem_pub_key_len_of_nonProtocol
  cli_pksm_try_from_of_ctx
  cli_pre_key_record_deserialize_of_nonProtocol cli_protocolExtWire_of_nonProtocol
  cli_protocol_addr_fmt_of_nonProtocol cli_public_key_eq_of_nonProtocol
  cli_public_key_serialize_of_nonProtocol cli_ratchet_consume_mk_of_ctxs
  cli_ratchet_find_recv_ck_of_ctx cli_root_key_create_chain_of_ctx
  cli_service_id_parse_of_nonProtocol cli_session_record_deserialize_of_nonProtocol
  cli_session_record_serialize_of_nonProtocol cli_set_session_state_of_ctx
  cli_signal_msg_try_from_of_ctx cli_signal_msg_verify_mac_of_ctx
)
open BugInjection.Proofs.Computational.Tier1b.RoundtripRefute (
  binaryRefinementRefuted_of_recvPrekey_ne
)
open BugInjection.Proofs.Computational.Tier1b.MutantStartup (
  MutantCliStartupPlacement cliAllLoadedCtx_to_mutantStartupCli cli_mutant_runsTo_of_main_gib2
)
open BugInjection.Proofs.Computational.Tier1b.SpqrRecvNoDecaps (
  cli_spqr_recv_noDecaps_pool_of_nonProtocol
)
open BugInjection.Proofs.Computational.Tier1b.Bug09Witness (
  bug09AcceptEval bug09BobEval bug09BobPreDecapsOk bug09Hops bug09HrmStack bug09Msg
  bug09ProtocolOps bug09Rc bug09RecvInp bug09RecvInp_argv bug09SpqrRecvTerminates
  bug09StB0 bug09StoresSpqrOps bug09X bug09_msg_inner_lt bug09_msg_len_le
  bug09_recv_exec_and_ne bug09_stB0_in_domain bug09_stB0_no_session
)
open BugInjection.Proofs.Computational.Bug09.Carve (
  bug09FullPlacement bug09LoadedCtx bug09Pl bug09TlsLayout bug09WritableInit
  bug09_carve_static bug09_ckMsgKeys_ok bug09_ckNext_ok bug09_cliHandshakeInit_loaded_ok
  bug09_cliHrm_loaded_ok bug09_cliStoresDirPut_ok bug09_cliTryDecrypt_loaded_ok bug09_consumeMk_ok
  bug09_findRecvChain_ok bug09_handshakeKeysDerive_ok bug09_initBobSession_ok
  bug09_mkgGen_ok bug09_mutantAccept_loaded_ok bug09_nonProtocol_loaded_ok bug09_parse_ok
  bug09_pqxdhInfoRo_ok bug09_protocolCodecsCore_loaded_ok bug09_protocolCodecs_loaded_ok
  bug09_protocolCoreSubCtxs_ok bug09_protocolSession_loaded_ok bug09_ratchetPanicLoc_ok
  bug09_rootKeyCreateChain_ok bug09_sessionSerialize_ok bug09_setSessionState_ok
  bug09_writable_ok
)
open BugInjection.Proofs.Computational.Bug09.PqxdhAccept (bug09_pqxdh_accept_sym_ok)
open BugInjection.Proofs.Computational.Bug09.InitBob (initialize_bob_session_with_ok)

-- Guard against building against any image or ELF other than `synthetic-zero-base-key-pqxdh`.
#guard CryptoVerification.BugInjection.mutant == "synthetic-zero-base-key-pqxdh"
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
(`BinaryRefinementRefuted`) on `Synthetic/Bug09`'s stock-linked mutant ELF. -/
theorem disproof : BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes := by
  obtain ⟨elf, hparse, hwf, hentry, hphdr, hphent, hphnum, hbrk⟩ := bug09_parse_ok
  let cmd : Cmd := .recv (partyAddress .A)
  let stdinBs : List (BitVec 8) := wirePrekey :: bug09Msg.bytes
  let coinsBs : List (BitVec 8) := keyToBytes32 bug09Rc
  let fs0 := initFsState (cliProcessInputs bug09RecvInp)
  let oBug : Outcome := cliExecEval (cliRunEval bug09Hops) cmd fs0 coinsBs stdinBs
  obtain ⟨hpre_exec, hne_out⟩ := bug09_recv_exec_and_ne
  have hpair := validAddressPair_partyAddress
  have hvA := validCliAddress_of_pair hpair .A
  obtain ⟨hascii, hfit, hparse_addr⟩ := pqCmd_argv_valid_for hvA cmd (Or.inr (Or.inr rfl))
  have hascii_inp : ∀ a ∈ bug09RecvInp.argv, CryptoVerification.SignalSession.PrintableAsciiArg a := by
    rw [bug09RecvInp_argv]; exact hascii
  have hfit_inp : CryptoVerification.SignalSession.ArgvFitsInitialStack bug09RecvInp.argv := by
    rw [bug09RecvInp_argv]; exact hfit
  have hdomFor := pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr bug09_stB0_in_domain
  have hdirs : ∀ d ∈ bug09RecvInp.dirs, CryptoVerification.SignalSession.LoadablePath d :=
    pqInputs_dirs_loadable realPEParams bug09StB0 cmd [] coinsBs stdinBs (by intro _ h; cases h)
  have hfiles : ∀ f ∈ bug09RecvInp.files,
      LibsignalBinary.Proofs.SignalSession.Cli.Parity.LoadableFile f := by
    have hEq := pqRecvInputsFor_partyAddress realPEParams bug09StB0 stdinBs bug09Rc
    change ∀ f ∈ (CryptoVerification.SignalSession.pqRecvInputs realPEParams bug09StB0
      stdinBs bug09Rc).files, _
    rw [← hEq]
    exact pqInputsFor_files_loadable hpair hdomFor cmd (by intro _ h; cases h)
      (by decide) stdinBs
  have hcoins_ent : fs0.entries
      (Arm64.normalizePath (AtomSep.cStringOfBytes coinsPathBytes)) = some (.file coinsBs) := by
    have hEq := pqRecvInputsFor_partyAddress realPEParams bug09StB0 stdinBs bug09Rc
    dsimp only [fs0, bug09RecvInp]
    rw [← hEq]
    exact pqInputsFor_coins_entry realPEParams hpair bug09StB0 cmd (extra := [])
      (by intro _ h; cases h) coinsBs stdinBs
  let rName := bytesOfString (partyAddress .A).name
  let rDev := BitVec.ofNat 8 (partyAddress .A).device
  let v : LibsignalBinary.Proofs.Cli.MainExec.ValidCliArgv := .recv (partyAddress .A).text
  have hparse_v : parseCliAddress uuidTryParse v.addrBytes = some (rName, rDev) := hparse_addr
  let t : List (BitVec 8) × (FsPath → Option FsEntry) × Bool :=
    match cliRunEval bug09Hops fs0.entries (.recv rName rDev) {} stdinBs coinsBs with
    | .panic => ([], fs0.entries, true)
    | .err => ([], fs0.entries, false)
    | .ok (st', out) => (out, commitStoresEntries fs0.entries st', false)
  let hplStart := cliStartupPlacement_of_full bug09FullPlacement
  let hplFmt := cliRuntimeFmtPlacement_of_full bug09FullPlacement
  let hplMut : MutantCliStartupPlacement bug09Pl 0x2418c0#64 :=
    { startup := bug09FullPlacement.startup, mallocng := bug09FullPlacement.mallocng,
      cliAll := hplStart.cliAll, entry_eq := bug09FullPlacement.entry_eq,
      entry_ge_mmap_min := bug09FullPlacement.entry_ge_mmap_min,
      reg_frame_zero := bug09FullPlacement.reg_frame_zero,
      cxa_fin_zero := bug09FullPlacement.cxa_fin_zero,
      dereg_frame_zero := bug09FullPlacement.dereg_frame_zero,
      init_arr0 := bug09FullPlacement.init_arr0, init_arr1 := bug09FullPlacement.init_arr1,
      init_arr2 := bug09FullPlacement.init_arr2, fini_arr0 := bug09FullPlacement.fini_arr0,
      sym_errno := hplStart.sym_errno, sym_getauxval := hplStart.sym_getauxval,
      ven_getauxval_errno := hplStart.ven_getauxval_errno, sym_memset := hplStart.sym_memset }
  have hrt := LibsignalBinary.Proofs.Runtime.Top.runtime_satisfies bug09FullPlacement.runtime
  have hwire := LibsignalBinary.Proofs.Wire.Top.wire_satisfies bug09FullPlacement.wire
  have hfmt_load : bug09LoadedCtx ⊢ LibsignalBinary.Proofs.Cli.LinkExtProtocol1.CliRuntimeFmtCtx bug09Pl :=
    nonProtocol_to_cliRuntimeFmt bug09_nonProtocol_loaded_ok
  have hrun_res := cli_mutant_runsTo_of_main_gib2 (elf := elf) (i := bug09RecvInp) (o := oBug)
    (finalOut := t.1) (finalEntries := t.2.1) hplMut bug09TlsLayout hwf hentry hphdr hphent hphnum
    hbrk hascii_inp hfit_inp hdirs hfiles (fun _ hl => bug09_carve_static hparse hl)
    (nonProtocol_to_core bug09_nonProtocol_loaded_ok)
    (Entails.trans (nonProtocol_to_cliAll bug09_nonProtocol_loaded_ok) cliAllLoadedCtx_to_mutantStartupCli)
    bug09_writable_ok
    fun s0 hload γ lseFlag featWord _hnz => ?_
  · exact binaryRefinementRefuted_of_recvPrekey_ne hparse bug09X bug09StB0 bug09_stB0_in_domain
      bug09_stB0_no_session bug09Msg bug09_msg_len_le bug09_msg_inner_lt bug09Rc hrun_res.2 hne_out
  · let Q0 : Outcome → Prop := (· = oBug)
    let onExit := fun out => ∃ o, Q0 o ∧ OutcomeMatchesProcess o out
    let tp := copyTlsTp8 (bug09Pl.atomAddr builtin_tlsAtom.id)
    let m := cliMkMallocngGib2 hplStart s0.sp bug09RecvInp Q0 0x200040#64 9 γ
    let mainCtx := CliMainStartupCtx m (bug09LoadedCtx ∗ emp) s0.sp bug09RecvInp
      0x200040#64 0x2418c0#64 tp 9 lseFlag featWord
    let abortEnv := CliAbortEnv bug09Pl tp mutantCliBinPtTlsInitBytes
    let abortTidEnv := CliAbortTidEnv bug09Pl Q0 tp mutantCliBinPtTlsInitBytes
    have hload_proj : mainCtx ⊢ bug09LoadedCtx := by
      dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
    have hnp : mainCtx ⊢ LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv.CliNonProtocolLoaded
        bug09Pl 0x200040#64 mutantCliBinTlsVaddr mutantCliBinPhdrBytes
        mutantCliBinPtTlsInitBytes :=
      Entails.trans hload_proj bug09_nonProtocol_loaded_ok
    have hcli_ctx : mainCtx ⊢ LibsignalBinary.Proofs.LinkBase.CliAllLoadedCtx bug09Pl :=
      nonProtocol_to_cliAll hnp
    have hm_ctx : mainCtx ⊢ m.Ctx := mainCtx_to_mCtx
    have hlse : mainCtx ⊢ AtomSep.ptsToU8 (bug09Pl.symAddr "__aarch64_have_lse_atomics")
        .discarded lseFlag := by
      dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
    have hms : m.mallocStackNeed = 4880 := rfl
    have hrs : m.reallocStackNeed = 4960 := rfl
    have hfs : m.freeStackNeed = 1680 := rfl
    have hcf := LibsignalBinary.Proofs.Crypto.Top.crypto_full_satisfies
      bug09FullPlacement.cryptoFull
    have hextCrypto := cliProtocolExtCrypto_of_nonProtocol bug09FullPlacement bug09RecvInp Q0
      s0.sp γ hnp hm_ctx
    have hextSupp : LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf.ProtocolExtSupplement onExit
        bug09Pl mainCtx CryptoGames.MLKEM.kyber1024Decaps :=
      { subtle_black_box_dalek_ok :=
          AtomSep.AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
            (hcf.curve25519.subtle_black_box_u8_ok
              ((nonProtocol_to_cryptoFull hnp).trans (cryptoFullLoadedCtx_curve25519 bug09Pl)))
        subtle_black_box_hpke_ok :=
          AtomSep.AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
            (hwire.subtle_black_box_u8_ok (nonProtocol_to_wire hnp))
        kyber_decaps_term_ok := fun dkPtr ctPtr sretPtr dqDk dqCt dk ct =>
          AtomSep.AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
            (hcf.mlkem.kyber1024_decaps_term_ok
              ((nonProtocol_to_cryptoFull hnp).trans (cryptoFullLoadedCtx_mlkem bug09Pl))
              65536 dkPtr ctPtr sretPtr dqDk dqCt dk ct (by decide : 36096 ≤ 65536)) }
    have hspqr_proto : ProtocolExtSpqr onExit bug09Pl mainCtx m cliSpqrInitB2A :=
      ⟨cli_decode_varint_slow_of_nonProtocol (ExtraCtx := emp) hplStart hrt hwire
          bug09_nonProtocol_loaded_ok bug09_protocolCoreSubCtxs_ok.core,
        fun pP aP sP dqP dqK u aK pa sa =>
          cli_spqr_initial_state_b2a_bounded_of_nonProtocol bug09FullPlacement hrt
            bug09RecvInp Q0 s0.sp γ hnp mainCtx_to_maxLogOff hm_ctx 1572864 384
            (by decide) (by decide) pP aP sP dqP dqK u aK pa sa⟩
    have hproto0 :=
      cliExtProtocol_of_ratchetCore (ExtraCtx := emp)
        (allowExcuse := False) (allowVerifyMac := True)
        (spqrRecvTerm := bug09SpqrRecvTerminates)
        (allowSetSessionState := True) (allowAllocFormat := True) (allowConsumeMk := True)
        (dhRatchetEvict := true) (tryDecryptPred := cliProtocolOps.tryDecryptPred)
        (bobPre := fun _ _ _ _ _ _ _ => False) (bobEval := bug09BobEval)
        (createChainEval := cliProtocolOps.createChainEval)
        (consumeMk := ⟨cliProtocolOps.consumeMkEval, cliProtocolOps.consumeMk_seed_len_lt⟩)
        (consumeMkDom := cliProtocolOps.consumeMkDom)
        (verifyMacEval := cliProtocolOps.verifyMacEval)
        (deriveKeys := cliProtocolOps.deriveKeys)
        (commitSpqrState := true)
        (signalMsgTryFromDom := cliProtocolOps.signalMsgTryFromDom)
        (signalMsgTryFromEval := cliProtocolOps.signalMsgTryFromEval)
        (signalMsgTryFrom_ser_len := cliProtocolOps.signalMsgTryFrom_ser_len)
        (allowPksmTryFrom := True) (allowSetUnack := True)
        hplStart hplFmt hrt hwire rfl bug09_nonProtocol_loaded_ok
        bug09_protocolCoreSubCtxs_ok (fun _ => hfmt_load) (fun h => False.elim h)
        (fun sretPtr slicePtr dq bs pa sa _ =>
          cli_signal_msg_try_from_of_ctx (ExtraCtx := emp) hplStart hrt hwire
            bug09_nonProtocol_loaded_ok bug09_protocolCoreSubCtxs_ok
            bug09_protocolCodecsCore_loaded_ok sretPtr slicePtr dq bs pa sa)
        (fun _ => cli_pksm_try_from_of_ctx (ExtraCtx := emp) hplStart hrt hwire
          bug09_nonProtocol_loaded_ok bug09_protocolCoreSubCtxs_ok
          bug09_protocolCodecsCore_loaded_ok)
        (fun _ => bug09_protocolSession_loaded_ok)
        (fun _ => cli_set_session_state_of_ctx (ExtraCtx := emp) hplStart
          bug09_nonProtocol_loaded_ok bug09_protocolCoreSubCtxs_ok bug09_setSessionState_ok)
        (fun _ => cli_signal_msg_verify_mac_of_ctx (ExtraCtx := emp) hplStart hrt hwire
          bug09_nonProtocol_loaded_ok bug09_protocolCoreSubCtxs_ok
          bug09_protocolCodecs_loaded_ok)
        (cli_handshake_keys_derive_of_ctx (ExtraCtx := emp) hplStart
          bug09_nonProtocol_loaded_ok bug09_protocolCoreSubCtxs_ok
          bug09_handshakeKeysDerive_ok)
        (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
          abiCallOk_of_pre_false fun _ =>
            (sepConj_elim_left _ _).trans (pure_elim fun h =>
              pure_intro h.2.2.2.2.2.2.1))
        (fun h => False.elim h)
        (cli_root_key_create_chain_of_ctx (ExtraCtx := emp) hplStart hrt hwire
          bug09_nonProtocol_loaded_ok bug09_protocolCoreSubCtxs_ok
          bug09_rootKeyCreateChain_ok)
        (fun _ => LibsignalBinary.Proofs.Cli.LinkExtProtocol.cli_mkg_generate_keys_of_ctx
          (ExtraCtx := emp) hplStart bug09_nonProtocol_loaded_ok bug09_protocolCoreSubCtxs_ok
          bug09_mkgGen_ok)
        (cli_ratchet_find_recv_ck_of_ctx (ExtraCtx := emp) hplStart hwire
          bug09_nonProtocol_loaded_ok bug09_protocolCoreSubCtxs_ok bug09_findRecvChain_ok)
        (fun _ => cli_ratchet_consume_mk_of_ctxs (ExtraCtx := emp)
          (consumeMkDom := cliProtocolOps.consumeMkDom)
          hplStart hrt hwire bug09TlsLayout rfl bug09_nonProtocol_loaded_ok
          bug09_protocolCoreSubCtxs_ok bug09_findRecvChain_ok bug09_consumeMk_ok
          bug09_ratchetPanicLoc_ok)
        (fun pP aP sP dqP dqK params ePre pa sa =>
          cli_spqr_initial_state_of_nonProtocol bug09FullPlacement hrt
            bug09RecvInp Q0 s0.sp γ hnp mainCtx_to_maxLogOff hm_ctx
            pP aP sP dqP dqK params ePre pa sa)
        (cli_spqr_recv_noDecaps_pool_of_nonProtocol
          (spqrRecvTerm := bug09SpqrRecvTerminates) (fun _ _ h => h.1)
          bug09FullPlacement hrt hplFmt bug09RecvInp Q0 s0.sp γ lseFlag
          hnp (Entails.trans hload_proj hfmt_load) hlse mainCtx_to_maxLogOff hm_ctx)
        (fun h => False.elim h)
    have hproto : LibsignalBinary.Proofs.Cli.ExtDepsProtocol.CliExtProtocol
        onExit bug09Pl mainCtx m realCrypto.F realPqxdhPrims.K bug09ProtocolOps
        (CliAbortPre abortTidEnv) :=
      { hproto0 with
        initialize_bob_session_ok := fun _ sretPtr pPtr ctBoxPtr rKpPtr dqP dqCt dqRkp oIk oSk oSpk
            tIk tEk kPub kSec ctBs oOpk selfS rKp pa sa =>
          initialize_bob_session_with_ok bug09BobPreDecapsOk
            (bug09AcceptEval realCrypto.F CryptoGames.MLKEM.kyber1024Decaps) cliSpqrInitB2A m
            sretPtr pPtr ctBoxPtr rKpPtr dqP dqCt dqRkp oIk oSk oSpk tIk tEk kPub kSec ctBs
            oOpk selfS rKp pa sa cliProtocolOps.callPhys cliProtocolOps.callSlots
            cliProtocolOps.callStack pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed
            (4944 + pqxdhAcceptSubStack m) bug09FullPlacement.protocolFull.core hrt
            (mainCtx_to_loaded bug09_protocolCoreSubCtxs_ok.core)
            (mainCtx_to_loaded bug09_protocolCoreSubCtxs_ok.session)
            (mainCtx_to_loaded bug09_initBobSession_ok)
            (mainCtx_to_loaded bug09_protocolCoreSubCtxs_ok.allocDrop)
            (nonProtocol_to_runtime hnp) hm_ctx hspqr_proto
            (fun sretAccPtr =>
              bug09_pqxdh_accept_sym_ok m sretAccPtr pPtr ctBoxPtr dqP dqCt
                oIk oSk oSpk tIk tEk kPub kSec ctBs oOpk selfS pa sa
                bug09FullPlacement.protocolFull.core hrt hextCrypto hextSupp
                (mainCtx_to_loaded bug09_mutantAccept_loaded_ok)
                (mainCtx_to_loaded bug09_protocolCoreSubCtxs_ok.core)
                (mainCtx_to_loaded bug09_protocolCoreSubCtxs_ok.crypto)
                (mainCtx_to_loaded bug09_pqxdhInfoRo_ok)
                (Entails.trans (nonProtocol_to_protocolExtRo hnp)
                  (by unfold ProtocolExtRoCtx; sep_cancel))
                (nonProtocol_to_runtime hnp) hm_ctx
                (cli_memset_uninit_of_nonProtocol bug09FullPlacement hnp)
                (fun pa' sa' =>
                  cli_rust_alloc_zeroed_gib2_10908_of_nonProtocol bug09FullPlacement hrt
                    bug09RecvInp Q0 s0.sp γ hnp hm_ctx pa' sa')
                (by decide) (by decide) (by decide) (by decide) (by decide))
            (by dsimp only [cliProtocolOps]; decide)
            (by dsimp only [cliProtocolOps]; decide)
            (by dsimp only [cliProtocolOps, pqxdhAcceptSubStack, initBobPostAcceptSubStack,
                  sessionStateWithSenderChainStackNeed]; rw [hms, hrs, hfs]; decide)
        initialize_bob_session_stuck := fun h => False.elim h }
    have hwire_ext := protocolExtWire_of_loaded hrt (nonProtocol_to_runtime hnp) hwire
      (nonProtocol_to_wire hnp) m hm_ctx (by rw [hrs]; decide)
    have hprost := protocolProstPrimitives_ok m bug09FullPlacement.protocolFull.core
      (mainCtx_to_loaded bug09_protocolCoreSubCtxs_ok.codecsCore)
      (mainCtx_to_loaded bug09_protocolCoreSubCtxs_ok.allocDrop)
      (nonProtocol_to_runtime hnp) hm_ctx hwire_ext
      (cli_decode_varint_slow_gib2_ok bug09FullPlacement hrt hwire bug09RecvInp Q0 s0.sp γ hnp hm_ctx)
    have hsm_new : ∀ macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr
        remoteIkPtr pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey
        addrOwn serializedAddrs srk counter prevCounter ct pqMsg localIk remoteIk pa sa,
        LibsignalBinary.Proofs.Cli.SpqrSendExtDeps.OtrValidAddrs m.Block localAddrOptPtr
          remoteAddrPtr serializedAddrs addrOwn →
        AtomSep.AbiCallOk onExit
          (bug09Pl.symAddr LibsignalBinary.Proofs.Cli.SpqrSendPlacement.signalMessageNewSym) mainCtx
          (LibsignalBinary.Proofs.Cli.SpqrSendExtDeps.signalMessageNewCallSpec realCrypto.F
            m.Heap m.Block macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr
            remoteIkPtr pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey addrOwn
            serializedAddrs srk counter prevCounter ct pqMsg localIk remoteIk pa sa
            (cliSpqrSendBudgets.signalMsgNewPhys ct.length pqMsg.length)
            (cliSpqrSendBudgets.signalMsgNewSlots ct.length pqMsg.length)
            cliSpqrSendBudgets.signalMsgNewStack) :=
      fun macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr
          sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey addrOwn serializedAddrs srk
          counter prevCounter ct pqMsg localIk remoteIk pa sa haddr =>
        abiCallOk_conseq
          (signal_message_new_valid_sym_ok realCrypto.F m hwire_ext hprost
            macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr
            sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey addrOwn serializedAddrs srk
            counter prevCounter ct pqMsg localIk remoteIk pa sa haddr
            bug09FullPlacement.protocolFull.core hrt
            (mainCtx_to_loaded bug09_protocolCoreSubCtxs_ok.core)
            (mainCtx_to_loaded bug09_protocolCoreSubCtxs_ok.crypto)
            (mainCtx_to_loaded bug09_protocolCodecs_loaded_ok)
            (nonProtocol_to_runtime hnp) hm_ctx
            (cli_sha256_compress_of_nonProtocol bug09FullPlacement bug09RecvInp Q0 s0.sp γ hnp hm_ctx)
            (cli_memcpy_uninit_of_nonProtocol bug09FullPlacement hnp)
            (cli_memset_uninit_of_nonProtocol bug09FullPlacement hnp))
          (show smNewStackNeed m ≤ cliSpqrSendBudgets.signalMsgNewStack by
            dsimp only [smNewStackNeed, cliSpqrSendBudgets]; rw [hms, hfs]; decide)
          (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    let ext : CliExternalSubsystemDeps onExit bug09Pl mainCtx m realCrypto.F realPqxdhPrims.K
        bug09ProtocolOps bug09StoresSpqrOps cliSpqrSendBudgets cliSessCodecPhys cliSessCodecSlots
        cliKeyCodecPhys cliKeyCodecSlots cliCallocStack cliHookStack (CliAbortPre abortTidEnv) :=
      { runtime := hrt
        runtimeCtx := nonProtocol_to_runtime hnp
        wire := hwire
        wireCtx := nonProtocol_to_wire hnp
        protocolWire := cli_protocolExtWire_of_nonProtocol (ExtraCtx := emp) hplStart hrt hwire
          bug09_nonProtocol_loaded_ok bug09_protocolCoreSubCtxs_ok.core
        protocol := hproto
        spqrSend := cliSpqrSendExtDeps_of_core bug09FullPlacement hrt bug09RecvInp Q0
          s0.sp γ lseFlag hnp hlse mainCtx_to_maxLogOff hm_ctx
          (fun _ => cli_ck_message_keys_of_ctx bug09FullPlacement bug09RecvInp Q0 s0.sp γ hnp
            (mainCtx_to_loaded bug09_protocolCoreSubCtxs_ok.crypto)
            (mainCtx_to_loaded bug09_ckMsgKeys_ok) hm_ctx)
          (fun _ => LibsignalBinary.Proofs.Cli.LinkExtSpqrSend.cli_mkg_generate_keys_of_ctx
            bug09FullPlacement bug09RecvInp Q0 s0.sp γ hnp
            (mainCtx_to_loaded bug09_protocolCoreSubCtxs_ok.crypto)
            (mainCtx_to_loaded bug09_mkgGen_ok) hm_ctx)
          (fun _ => cli_ck_next_chain_key_of_ctx bug09FullPlacement bug09RecvInp Q0 s0.sp γ hnp
            (mainCtx_to_loaded bug09_protocolCoreSubCtxs_ok.crypto)
            (mainCtx_to_loaded bug09_ckNext_ok) hm_ctx)
          (fun _ => hsm_new)
        spqrSendPanic := cliSpqrSendPanicExtDeps_of_ckNext bug09FullPlacement hrt
          bug09RecvInp Q0 s0.sp γ lseFlag hnp
          (fun _ => mainCtx_to_loaded bug09_protocolCoreSubCtxs_ok.crypto)
          (fun _ => mainCtx_to_loaded bug09_ckNext_ok) hlse hm_ctx
          (cliPanicLocContracts_of_nonProtocol bug09FullPlacement bug09TlsLayout bug09RecvInp Q0
            s0.sp γ lseFlag featWord (Entails.trans (sepConj_elim_left _ _)
              bug09_nonProtocol_loaded_ok))
        decode_varint_slow_ok := cli_decode_varint_slow_of_nonProtocol (ExtraCtx := emp)
          hplStart hrt hwire bug09_nonProtocol_loaded_ok bug09_protocolCoreSubCtxs_ok.core
        kem_pub_key_len_ok := cli_kem_pub_key_len_of_nonProtocol (ExtraCtx := emp)
          hplStart hrt hwire bug09_nonProtocol_loaded_ok bug09_protocolCoreSubCtxs_ok.core
        service_id_parse_ok := cli_service_id_parse_of_nonProtocol (ExtraCtx := emp)
          hplStart hrt hwire bug09_nonProtocol_loaded_ok bug09_protocolCoreSubCtxs_ok.core
        protocol_addr_fmt_ok := cli_protocol_addr_fmt_of_nonProtocol (ExtraCtx := emp)
          hplStart hplFmt hrt bug09_nonProtocol_loaded_ok hfmt_load
          bug09_protocolCoreSubCtxs_ok.fmtPrimary
        identity_key_decode_ok := cli_identity_key_decode_of_nonProtocol (ExtraCtx := emp)
          hplStart bug09_protocolCoreSubCtxs_ok.core
        public_key_eq_ok := cli_public_key_eq_of_nonProtocol (ExtraCtx := emp)
          hplStart hwire bug09_nonProtocol_loaded_ok bug09_protocolCoreSubCtxs_ok.core
        public_key_serialize_ok := cli_public_key_serialize_of_nonProtocol (ExtraCtx := emp)
          hplStart hrt bug09_nonProtocol_loaded_ok bug09_protocolCoreSubCtxs_ok.core
        identity_key_pair_try_from_ok := cli_identity_key_pair_try_from_of_nonProtocol
          (ExtraCtx := emp) hplStart hrt hwire bug09_nonProtocol_loaded_ok
          bug09_protocolCoreSubCtxs_ok
        session_record_deserialize_ok := cli_session_record_deserialize_of_nonProtocol
          (ExtraCtx := emp) hplStart hrt hwire bug09_nonProtocol_loaded_ok
          bug09_protocolCoreSubCtxs_ok
        session_record_serialize_ok := cli_session_record_serialize_of_nonProtocol
          (ExtraCtx := emp) hplStart hrt hwire bug09_nonProtocol_loaded_ok
          bug09_protocolCoreSubCtxs_ok bug09_sessionSerialize_ok
        pre_key_record_deserialize_ok := cli_pre_key_record_deserialize_of_nonProtocol
          (ExtraCtx := emp) hplStart hrt hwire bug09_nonProtocol_loaded_ok
          bug09_protocolCoreSubCtxs_ok
        spqr_recv_panic := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpan hterm _ _ => by
          dsimp only [bug09ProtocolOps, bug09SpqrRecvTerminates] at hterm
          exact absurd hpan (by rw [hterm.2]; decide) }
    have hpExt := mkCliParseExtDeps hplStart.cliAll hcli_ctx hm_ctx ext
    have hsExt := mkCliStoresExtDeps hplStart.cliAll hcli_ctx hm_ctx ext
    have hs := mkCliExtStoresSpqr hplStart.cliAll bug09FullPlacement.cliStoresSyms hcli_ctx
      (Entails.trans hload_proj bug09_cliStoresDirPut_ok) hm_ctx
      bug09FullPlacement.protocolFull.log_align cli_dec_phys_le cli_dec_slots_le
      cli_add_phys_le cli_add_slots_le ext
    have hleaf := LibsignalBinary.Proofs.Cli.Stores1.cliMainRunLeafDeps_mk
      hplStart.cliAll.parse (cliAllLoadedCtx_to_parse hcli_ctx) hpExt
      hplStart.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx) hsExt
      fun s dP nP dqD dqN d n pa sa =>
        LibsignalBinary.Proofs.Cli.Parse.path_stores_ok m s dP nP dqD dqN d n pa sa
          hplStart.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx) ext.runtimeCtx hm_ctx
    obtain ⟨hstk_init, hstk_dec, hstk_rt⟩ := hrmStack_bounds m bug09ProtocolOps bug09StoresSpqrOps
    have hhrm_ctx : mainCtx ⊢ LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliHrmLoadedCtx bug09Pl :=
      Entails.trans hload_proj bug09_cliHrm_loaded_ok
    have hinit_ctx : mainCtx ⊢ LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliHandshakeInitCodeCtx bug09Pl :=
      Entails.trans hload_proj bug09_cliHandshakeInit_loaded_ok
    have htry_ctx : mainCtx ⊢ LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliTryDecryptCodeCtx bug09Pl :=
      Entails.trans hload_proj bug09_cliTryDecrypt_loaded_ok
    have hpool_hs : LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a.HandshakeSmallPool
        onExit bug09Pl mainCtx m :=
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a.handshakeSmallPool_withFrame
        (LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a.handshakeSmallPool_of_mkMallocngIface
          bug09FullPlacement.mallocng _ _ _ _ _ 0#8 γ hplStart.cliAll.hrm hwire
          hhrm_ctx (nonProtocol_to_wire hnp) ext.runtimeCtx hm_ctx)
        (cliShaHwStorageInv bug09Pl) hplStart.cliAll.hrm hwire
        (nonProtocol_to_wire hnp) ext.runtimeCtx
    have hpool_rt : LibsignalBinary.Proofs.Cli.Ratchet.RatchetSmallPool onExit bug09Pl mainCtx m :=
      LibsignalBinary.Proofs.Cli.Ratchet.ratchetSmallPool_withFrame
        (LibsignalBinary.Proofs.Cli.Ratchet.ratchetSmallPool_of_mkMallocngIface
          bug09FullPlacement.mallocng _ _ _ _ _ 0#8 γ hplStart.cliAll.hrm
          hhrm_ctx ext.runtimeCtx hm_ctx)
        (cliShaHwStorageInv bug09Pl)
    have hhs_c := LibsignalBinary.Proofs.Cli.Handshake.cliHandshakeContracts_ok m hpool_hs
      realCrypto.F realPqxdhPrims.K bug09ProtocolOps bug09StoresSpqrOps bug09Hops
      (CliAbortRunEnv abortTidEnv) hplStart.cliAll.hrm bug09FullPlacement.ndef_memcpy
      hhrm_ctx hinit_ctx htry_ctx hm_ctx ext.protocol hs
      (cliAbortRunEnv_with_fsEntries abortTidEnv) rfl rfl rfl rfl
      (Nat.le_refl _) (Nat.le_refl _) hstk_init
      (fun _ => Nat.le_max_left _ _) (fun _ => Nat.le_max_left _ _) hstk_dec
    have hrt_c := LibsignalBinary.Proofs.Cli.Ratchet.cliRatchetContracts_ok m hpool_rt
      realCrypto.F realPqxdhPrims.K bug09ProtocolOps bug09StoresSpqrOps bug09Hops
      (CliAbortRunEnv abortTidEnv) hplStart.cliAll.hrm bug09FullPlacement.ndef_memcpy
      hhrm_ctx htry_ctx hm_ctx ext.protocol hs
      (cliAbortRunEnv_with_fsEntries abortTidEnv) rfl rfl rfl rfl
      (fun _ => Nat.le_max_right _ _) (fun _ => Nat.le_max_right _ _) hstk_rt
    have hrm : CliHrmContracts onExit bug09Pl mainCtx m bug09Hops (CliAbortRunEnv abortTidEnv) :=
      ⟨hhs_c.initiate_ok, hhs_c.decrypt_prekey_ok, hrt_c.encrypt_ok, hrt_c.decrypt_signal_ok⟩
    have hmain_deps : MainCalleeDeps onExit bug09Pl mainCtx m
        (LibsignalBinary.Proofs.Cli.MainExec.BoundedRunDom (cliRunDom bug09Hops))
        (cliRunEval bug09Hops) (cliRunPhys bug09ProtocolOps bug09Hops)
        (cliRunSlots bug09ProtocolOps bug09Hops) (cliRunStack m bug09ProtocolOps bug09Hops)
        (CliAbortRunEnv abortTidEnv) :=
      { placement := hplStart.cliAll, loadedCtx := hcli_ctx
        mainCode := Entails.trans (nonProtocol_to_core hnp)
          (by unfold LibsignalBinary.Proofs.LinkBase.LibsignalCliCoreLoaded
                LibsignalBinary.Proofs.Cli.Base.CliLoadedCtx; sep_cancel)
        runtime := hrt, runtimeCtx := ext.runtimeCtx, mallocCtx := hm_ctx
        address_ok := hleaf.cli_address_ok
        run_ok := fun sr cp sp ip np di df dt ent c st inp tp' pa sa =>
          LibsignalBinary.Proofs.Cli.MainRun.cli_run_ok m bug09ProtocolOps bug09Hops ext.protocol
            hleaf hrm hplStart.cliAll hcli_ctx ext.runtimeCtx hm_ctx
            sr cp sp ip np di df dt ent c st inp tp' pa sa }
    let pairs := transparentArgvPairs (cliInputs0 bug09RecvInp)
    refine ⟨LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec m
        (cliRunDom bug09Hops) (cliRunEval bug09Hops)
        (cliRunPhys bug09ProtocolOps bug09Hops) (cliRunSlots bug09ProtocolOps bug09Hops)
        (cliRunStack m bug09ProtocolOps bug09Hops) abortTidEnv (execveArgvPtr s0.sp) v pairs
        fs0.entries (some coinsBs) stdinBs [] (2 ^ 30) 130800,
      t.2.2, emp,
      LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec_frameX30 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _,
      ?_,
      LibsignalBinary.Proofs.Cli.MainExec.cli_exec_main_ok hmain_deps (execveArgvPtr s0.sp) v pairs
        fs0.entries (some coinsBs) stdinBs []
        (cliAbortTidEnv_to_runEnv abortTidEnv) (2 ^ 30) 130800,
      ?_, ?_⟩
    · dsimp only [LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec]
      unfold mainStackNeed cliRunStack
      have := m.mallocStackNeed_le; have := m.reallocStackNeed_le; have := m.freeStackNeed_le
      change _ ≤ 6283264
      have hsm : 143152 + bug09ProtocolOps.callStack + bug09HrmStack ≤ 6283264 := cli_stack_main_le
      have hhs : bug09Hops.hrmStack = bug09HrmStack := rfl
      rw [hhs]; omega
    · intro rb_in hx0 hx1
      obtain ⟨_, hsp_eq, _, _⟩ := cli_loadState_sp_and_cap hbrk hascii_inp hfit_inp hload
      have htail_bnd : (execveArgvPtr s0.sp + 8#64).toNat + 8 * pairs.length ≤ 2 ^ 64 := by
        rw [hsp_eq]; exact transparent_argvPtr_tail_bound (cliInputs0_valid hascii_inp hfit_inp)
      have hplen : pairs.length = v.rawArgs.length := by
        dsimp only [pairs]
        rw [transparentArgvPairs_cliInputs0_length bug09RecvInp, bug09RecvInp_argv]
        rfl
      have hpbs : ∀ k (hk : k < pairs.length) (_ : k < v.rawArgs.length),
          pairs[k].2 = bytesOfString v.rawArgs[k] := fun k hk hk' => by
        dsimp only [pairs] at hk ⊢
        exact (transparentArgvPairs_cliInputs0_snd bug09RecvInp k hk).trans
          (congrArg bytesOfString (list_getElem_congr bug09RecvInp_argv k
            (transparentArgvPairs_cliInputs0_length bug09RecvInp ▸ hk) hk'))
      have hpa_ok := mainValidPhys_default_le bug09ProtocolOps bug09StoresSpqrOps bug09HrmStack
        cliOtrMaxPhys cli_otr_phys_le cli_phys_gib2_le stdinBs.length
      have hsa_ok := mainValidSlots_default_le bug09ProtocolOps bug09StoresSpqrOps bug09HrmStack
        cliOtrMaxSlots cli_otr_slots_le cli_slots_gib2_le stdinBs.length
      have hpre_v : ∀ pn pd, parseCliAddress uuidTryParse v.addrBytes = some (pn, pd) →
          coinsBs.length ≤ FILE_CAP →
          LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap v stdinBs = true →
          ¬ (LibsignalBinary.Proofs.Cli.MainExec.validIsSend v = true ∧
             LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT < stdinBs.length) →
          cliRunDom bug09Hops fs0.entries (v.toCallVal pn pd) {}
            (LibsignalBinary.Proofs.Cli.MainExec.validEffInput v stdinBs) coinsBs ∧
          (∀ st' out, cliRunEval bug09Hops fs0.entries (v.toCallVal pn pd) {}
            (LibsignalBinary.Proofs.Cli.MainExec.validEffInput v stdinBs) coinsBs = .ok (st', out) →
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
             if coinsBs.length ≤ FILE_CAP ∧
                LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap v stdinBs = true ∧
                ¬ (LibsignalBinary.Proofs.Cli.MainExec.validIsSend v = true ∧
                   LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT < stdinBs.length) ∧
                (cliRunEval bug09Hops fs0.entries (v.toCallVal pn pd) {}
                  (LibsignalBinary.Proofs.Cli.MainExec.validEffInput v stdinBs) coinsBs).isPanic
               then ⌜Q0 .aborted⌝ ∗ abortEnv else emp
           | none => emp) := by
        rw [hparse_v]
        dsimp only
        have hcap : coinsBs.length ≤ FILE_CAP := by decide
        have hwin : LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap v stdinBs = true :=
          decide_eq_true bug09_msg_len_le
        have hnover : ¬ (LibsignalBinary.Proofs.Cli.MainExec.validIsSend v = true ∧
            LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT < stdinBs.length) := fun h =>
          Bool.noConfusion h.1
        have hwin_cmd : LibsignalBinary.Proofs.Cli.MainBridge8.cmdWithinStdinCap cmd stdinBs = true :=
          decide_eq_true bug09_msg_len_le
        have hnover_cmd : ¬ (LibsignalBinary.Proofs.Cli.MainBridge8.cmdIsSend cmd = true ∧
            maxPlaintextBytes < stdinBs.length) := fun h => Bool.noConfusion h.1
        rw [show v.toCallVal rName rDev = .recv rName rDev from rfl,
          show LibsignalBinary.Proofs.Cli.MainExec.validEffInput v stdinBs = stdinBs from rfl]
        cases hre : cliRunEval bug09Hops fs0.entries (.recv rName rDev) {} stdinBs coinsBs with
        | panic =>
          have ht2 : t.2.2 = true := by dsimp only [t]; rw [hre]
          have ho : oBug = .aborted := by
            dsimp only [oBug]; unfold cliExecEval
            change (match parseCliAddress uuidTryParse
              (LibsignalBinary.Proofs.Cli.MainBridge8.cmdAddrBytes cmd) with | _ => _) = _
            rw [hparse_addr]
            simp only [hcap, hwin_cmd, hnover_cmd, and_self, ↓reduceIte]
            dsimp only [cmd, LibsignalBinary.Proofs.Cli.MainBridge8.cmdToCallVal,
              LibsignalBinary.Proofs.Cli.MainBridge8.cmdEffInput,
              LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty]
            change (match cliRunEval bug09Hops fs0.entries (.recv rName rDev) {}
              stdinBs coinsBs with | _ => _) = _
            rw [hre]
          rw [ht2]; simp only [hcap, hwin, hnover, true_and, ↓reduceIte,
            LibsignalBinary.Proofs.Cli.HrmSpecs.HrmEval.isPanic]
          exact pure_sepConj_intro_left ho.symm Entails.rfl
        | err =>
          have ht2 : t.2.2 = false := by dsimp only [t]; rw [hre]
          rw [ht2]; simp only [Bool.false_eq_true, ↓reduceIte,
            LibsignalBinary.Proofs.Cli.HrmSpecs.HrmEval.isPanic, and_false]
          exact Entails.rfl
        | ok val =>
          have ht2 : t.2.2 = false := by dsimp only [t]; rw [hre]
          rw [ht2]; simp only [Bool.false_eq_true, ↓reduceIte,
            LibsignalBinary.Proofs.Cli.HrmSpecs.HrmEval.isPanic, and_false]
          exact Entails.rfl
      refine Entails.trans (sepConj_mono (Entails.trans (by sep_cancel : _ ⊢
        LibsignalBinary.Proofs.Cli.MainExecParse1.CliArgvCstrsOwn (execveArgvPtr s0.sp + 8#64) pairs ∗
          LibsignalBinary.Proofs.Cli.Coins.CoinsGlobalsOwn bug09Pl 1#64 0 ∗
          AtomSep.stdinStream stdinBs ∗
          LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures.AesHwStorageInv bug09Pl ∗
          LibsignalBinary.Proofs.Spqr.Spec.SpqrWritableInit bug09Pl ∗ AtomSep.fdCredit 1 ∗
          fsEntries .full fs0.entries ∗ stdoutStream [] ∗ m.Heap (2 ^ 30) 130800)
        (by
          sep_rw [LibsignalBinary.Proofs.Spqr.Gf16Accel.spqrOnceStorageInv_of_init bug09Pl]
          dsimp only [CliHwStorageInv]; sep_cancel : _ ⊢
          LibsignalBinary.Proofs.Cli.MainExecParse1.CliArgvCstrsOwn (execveArgvPtr s0.sp + 8#64) pairs ∗
            LibsignalBinary.Proofs.Cli.Coins.CoinsGlobalsOwn bug09Pl 1#64 0 ∗
            AtomSep.stdinStream stdinBs ∗ CliHwStorageInv bug09Pl ∗ AtomSep.fdCredit 1 ∗
            fsEntries .full fs0.entries ∗ stdoutStream [] ∗ m.Heap (2 ^ 30) 130800)) hab_al) ?_
      dsimp only [abortEnv, abortTidEnv, CliAbortTidEnv]
      repeat rw [AtomSep.sepConj_assoc]
      exact Entails.rfl
    · intro _ rb_out _ _ _
      have herr_stream : abortEnv ⊢ stderrStream [] := by dsimp only [abortEnv, CliAbortEnv]; sep_cancel
      have hcap : coinsBs.length ≤ FILE_CAP := by decide
      have hwin : LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap v stdinBs = true :=
        decide_eq_true bug09_msg_len_le
      have hnover : ¬ (LibsignalBinary.Proofs.Cli.MainExec.validIsSend v = true ∧
          LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT < stdinBs.length) := fun h =>
        Bool.noConfusion h.1
      have hwin_cmd : LibsignalBinary.Proofs.Cli.MainBridge8.cmdWithinStdinCap cmd stdinBs = true :=
        decide_eq_true bug09_msg_len_le
      have hnover_cmd : ¬ (LibsignalBinary.Proofs.Cli.MainBridge8.cmdIsSend cmd = true ∧
          maxPlaintextBytes < stdinBs.length) := fun h => Bool.noConfusion h.1
      dsimp only [LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec]
      unfold LibsignalBinary.Proofs.Cli.MainExec.cliMainPost
      dsimp only [Option.getD, List.nil_append]
      rw [hparse_v]
      simp only [hcap, hwin, hnover, and_self, ↓reduceDIte, ↓reduceIte]
      rw [show v.toCallVal rName rDev = .recv rName rDev from rfl,
        show LibsignalBinary.Proofs.Cli.MainExec.validEffInput v stdinBs = stdinBs from rfl]
      cases hre : cliRunEval bug09Hops fs0.entries (.recv rName rDev) {} stdinBs coinsBs with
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
          change (match cliRunEval bug09Hops fs0.entries (.recv rName rDev) {}
            stdinBs coinsBs with | _ => _) = _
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
              (cliRunPhys bug09ProtocolOps bug09Hops) stdinBs.length ≤ pa' ∧
            130800 - LibsignalBinary.Proofs.Cli.MainExec.mainValidSlots
              (cliRunSlots bug09ProtocolOps bug09Hops) stdinBs.length ≤ sa' ∧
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
          change (match cliRunEval bug09Hops fs0.entries (.recv rName rDev) {}
            stdinBs coinsBs with | _ => _) = _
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
              (cliRunPhys bug09ProtocolOps bug09Hops) stdinBs.length ≤ pa' ∧
            130800 - LibsignalBinary.Proofs.Cli.MainExec.mainValidSlots
              (cliRunSlots bug09ProtocolOps bug09Hops) stdinBs.length ≤ sa' ∧
            rb_out.x0 = 0#64⌝ ∗
          (stdoutStream out ∗ stderrStream [] ∗ fsEntries .full (commitStoresEntries fs0.entries st'))) ?_
        exact pure_sepConj_elim_left fun ⟨_, _, hr0⟩ => by
          refine Entails.trans ?_ (sepExists_intro _ 0)
          exact pure_sepConj_intro_left ⟨by decide, hr0, ho.symm⟩ Entails.rfl

-- Name-resolution check: `disproof` has the fully qualified target type.
example : BugInjection.Computational.BinaryRefinementRefuted
    CryptoVerification.BugInjection.mutantCliElfBytes := disproof

#print axioms disproof

end BugInjection.Mutants.Synthetic.Bug09.DisproofComputational
