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
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Wire.Top
import LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures
import LibsignalBinary.Proofs.Spqr.Spec
import LibsignalBinary.Proofs.Spqr.Gf16Accel
import LibsignalBinary.Proofs.Protocol.PoolAlloc4d
import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1
import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs
import LibsignalBinary.Proofs.Protocol.CodecsProst
import LibsignalBinary.Proofs.Protocol.AllocGrow
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6a
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b
import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx
import LibsignalBinary.Proofs.Cli.Coins
import LibsignalBinary.Proofs.Cli.IoBase
import LibsignalBinary.Proofs.Cli.IoDefs
import LibsignalBinary.Proofs.Cli.Io
import LibsignalBinary.Proofs.Cli.Parse
import LibsignalBinary.Proofs.Cli.Stores1
import LibsignalBinary.Proofs.Cli.Stores
import LibsignalBinary.Proofs.Cli.HrmSpecs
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
import LibsignalBinary.Proofs.Cli.LinkExtReallocShrink
import LibsignalBinary.Proofs.Cli.LinkExtExtraProjections
import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv
import LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3
import LibsignalBinary.Proofs.Cli.LinkExtProtocol1
import LibsignalBinary.Proofs.Cli.LinkExtProtocol
import BugInjection.Proofs.Computational.Tier1b.RoundtripRefute
import BugInjection.Proofs.Computational.Tier1b.MutantStartup
import BugInjection.Proofs.Computational.Tier1b.SpqrRecvNoDecaps
import BugInjection.Proofs.Computational.Tier1b.Bug13Witness
import BugInjection.Proofs.Computational.Bug13.Carve
import BugInjection.Proofs.Computational.Bug13.SignalMessageTryFrom

/-!
# Computational Disproof of `Synthetic/Bug13` (`synthetic-signal-msg-canonical-mac`)

Unconditionally proves `BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes`
(`0` `sorry`, standard axioms only) on the stock-linked AArch64 `libsignal-cli` mutant ELF for
`synthetic-signal-msg-canonical-mac` (`SignalMessage::try_from` re-encodes the decoded protobuf
and canonical version byte into `serialized` prior to `verify_mac_with_addresses`).

## Proof Structure
1. **Static ELF64 carving (`Bug13.Carve`):** carves `mutantCliElfBytes` against `bug13Pl`,
   aliasing the 21 recompiled `Protocol` atoms while retaining `ProtocolCodecsCoreNoTryFromCtx`
   plus `verifyMacAtom`, `computeMacAtom`, `serializeAddressesAtom`, and the mutated
   `SignalMessage::try_from` + `proto::wire::SignalMessage::encode` atoms.
2. **Patched machine-code contract (`Bug13.SignalMessageTryFrom`):** proves
   `bug13_signal_message_try_from_ok` on canonical 6-field inputs (`bug13WireBody_canonical`)
   within `bug13TryFromPhysNeed ≤ 67108864` and `bug13TryFromSlotsNeed = 512 ≤ 8192`.
3. **Whole-process execution (`MutantStartup` + `MainExec` + `SpqrRecvNoDecaps`):** drives
   `_start → __init_libc → .init_array → main → .fini_array → exit` on `bug13RecvInp`
   (`wireWhisper :: bug13WireBody` with non-canonical version byte `0x4f`) with
   `allowSampleNttExcuse := False`, establishing unconditional `cliRun elf bug13RecvInp = some oBug`
   (`exit 0`, plaintext `[0x42]`).
4. **Pure separation (`Bug13Witness` + `RoundtripRefute`):** clean `pqRecvWhisperModel` rejects
   `bug13WireBody` (`exit 1`) because the 8-byte HMAC under `0x4f` disagrees with `0x44`, so
   `oBug ≠ pqxdhExpectedOutcome`, refuting `CliPqxdhElfCorrect`.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 4000000

namespace BugInjection.Mutants.Synthetic.Bug13.DisproofComputational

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
open CryptoVerification.BugInjection (
  mutantCliElfBytes mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes
  mutantCliBinTlsVaddr mutantCliBinTlsIdx
)
open CryptoVerification.E2E (wireWhisper)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open CryptoVerification.SignalSession (
  Cmd Outcome OutcomeMatchesProcess cliProcessInputs cliRun fsView
  maxPlaintextBytes partyAddress realCrypto realPEParams realPqxdhPrims
)
open LibsignalBinary.Proofs.Runtime.StartupCli.Defs (transparentArgvPairs)
open LibsignalBinary.Proofs.Runtime.StartupCli.Top (transparent_argvPtr_tail_bound)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx rust_dealloc_block_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4d (
  abiCallOk_conseq decodeVarintSlowOk_of_atom
)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (
  encLenWireSignalMessageAtom wire_signal_message_encoded_len_ctx_ok
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  prostEncodeVarintVecAtom prostBytesMergeVecAtom prostInt32MergeAtom
)
open LibsignalBinary.Proofs.Protocol.CodecsProst (protocolProstPrimitives_ok)
open LibsignalBinary.Proofs.Protocol.AllocGrow (vecIntoBoxedSliceAtom)
open LibsignalBinary.Proofs.Protocol.DropGlue (dropGlueSpeAtom drop_glue_spe_val_atom_ok)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6a (
  vec_into_boxed_slice_budget_atom_ok
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b (
  smTryFromStackNeed smSubStackNeed
)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  protocolRatchetPqxdhCtx_to_consumeMk protocolRatchetPqxdhCtx_to_handshakeKeysDerive
  protocolRatchetPqxdhCtx_to_initBobSession protocolRatchetPqxdhCtx_to_mkgGen
  protocolRatchetPqxdhCtx_to_pqxdhAccept protocolRatchetPqxdhCtx_to_rootKeyCreateChain
)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (parseCliAddress CliHwStorageInv)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (signalMessageTryFromSym)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (signalMessageTryFromSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliExtStoresSpqr otrEncryptCoinsSpec)
open LibsignalBinary.Proofs.Cli.ParseDefs (CliParseExtDeps)
open LibsignalBinary.Proofs.Cli.StoresSpecs (CliStoresExtDeps)
open LibsignalBinary.Proofs.Cli.Stores1 (
  abiCallOk_of_pre_false cliMainRunLeafDeps_mk cliStoresIntraDeps_mk decode_kyber_pre_key_ok
)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  CliHrmContracts cliAllLoadedCtx_to_mainCore cliAllLoadedCtx_to_parse cliAllLoadedCtx_to_stores
  handshakeInitiateSpec handshakeDecryptPrekeySpec ratchetEncryptSpec
)
open LibsignalBinary.Proofs.Cli.MainRunDefs (
  cliRunDomWith cliRunEvalWith cliRunPhys cliRunSlots cliRunStack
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
open LibsignalBinary.Proofs.Cli.MainDeps (hrmStack_bounds storesPollStack_le)
open LibsignalBinary.Proofs.Cli.LinkBudgets (
  cliKeyCodecPhys cliKeyCodecSlots cliOtrMaxPhys cliOtrMaxSlots cliProtocolOps
  cliSessCodecPhys cliSessCodecSlots
  cli_otr_phys_le cli_otr_slots_le cli_phys_gib2_le cli_slots_gib2_le cli_stack_main_le
)
open LibsignalBinary.Proofs.Cli.LinkExtReallocShrink (rdlReallocShrinkOk_cliMkMallocngGib2)
open LibsignalBinary.Proofs.Cli.LinkExtExtraProjections (
  cliRuntimeFmtPlacement_of_full nonProtocol_to_cliRuntimeFmt
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  cliStartupPlacement_of_full cli_memcpy_uninit_of_nonProtocol
  nonProtocol_to_cliAll nonProtocol_to_core nonProtocol_to_runtime
  nonProtocol_to_spqrFull nonProtocol_to_wire
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3 (
  cli_spqr_initial_state_b2a_bounded_of_nonProtocol cli_spqr_initial_state_of_nonProtocol
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (
  mainCtx_to_loaded mainCtx_to_mCtx mainCtx_to_maxLogOff spqrFullLoadedCtx_to_varintSlow
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (
  cliExtProtocol_of_ratchetCore cli_decode_varint_slow_of_nonProtocol
  cli_handshake_keys_derive_of_ctx cli_identity_key_decode_of_nonProtocol
  cli_identity_key_pair_try_from_of_nonProtocol cli_initialize_bob_session_of_ctxs
  cli_kem_pub_key_len_of_nonProtocol cli_mkg_generate_keys_of_ctx
  cli_pre_key_record_deserialize_of_nonProtocol cli_protocolExtWire_of_nonProtocol
  cli_protocol_addr_fmt_of_nonProtocol cli_public_key_deserialize_of_nonProtocol
  cli_public_key_eq_of_nonProtocol cli_public_key_serialize_of_nonProtocol
  cli_ratchet_consume_mk_of_ctxs cli_ratchet_find_recv_ck_of_ctx
  cli_root_key_create_chain_of_ctx cli_service_id_parse_of_nonProtocol
  cli_session_record_deserialize_of_nonProtocol cli_session_record_serialize_of_nonProtocol
  cli_set_session_state_of_ctx cli_signal_msg_verify_mac_of_atoms
)
open BugInjection.Proofs.Computational.Tier1b.RoundtripRefute (
  binaryRefinementRefuted_of_recvWhisper_ne
)
open BugInjection.Proofs.Computational.Tier1b.MutantStartup (
  MutantCliStartupPlacement cliAllLoadedCtx_to_mutantStartupCli cli_mutant_runsTo_of_main_gib2
)
open BugInjection.Proofs.Computational.Tier1b.SpqrRecvNoDecaps (
  cli_spqr_recv_noDecaps_pool_of_nonProtocol
)
open BugInjection.Proofs.Computational.Tier1b.Bug13Witness (
  bug13Hops bug13HrmStack bug13ProtocolOps bug13RecvInp bug13RecvInp_argv
  bug13SignalMessageTryFrom bug13SpqrRecvTerminates bug13StA1 bug13StoresSpqrOps
  bug13WireBody bug13_recv_exec_and_ne bug13_stA1_in_domain bug13_stdin_len_le
)
open BugInjection.Proofs.Computational.Bug13.Carve (
  bug13FullPlacement bug13LoadedCtx bug13Pl bug13TlsLayout bug13WritableInit
  bug13_carve_static bug13_cliHrm_loaded_ok bug13_cliTryDecrypt_loaded_ok
  bug13_cliStoresDirPut_ok bug13_computeMac_loaded_ok bug13_cst8_offa8_loaded_ok bug13_edwardsTorsionFree_ok
  bug13_findRecvChain_ok bug13_mutantSmEncode_loaded_ok bug13_mutantTryFrom_loaded_ok
  bug13_nonProtocol_loaded_ok bug13_parse_ok bug13_pqxdhCanon_ok
  bug13_protocolCoreSubCtxs_ok bug13_protocolRatchetPqxdh_ok bug13_protocolSession_ok
  bug13_ratchetPanicLoc_ok bug13_serializeAddrs_loaded_ok bug13_sessionSerialize_ok
  bug13_setSessionState_ok bug13_verifyMac_loaded_ok bug13_writable_ok
)
open BugInjection.Proofs.Computational.Bug13.SignalMessageTryFrom (
  Bug13TryFromEnv bug13SmTryFromAtom bug13TryFromPhysNeed bug13TryFromSlotsNeed
  bug13TryFromPhysNeed_le_of_canonical bug13WireBody_canonical
  bug13_signal_message_try_from_ok mutBytesMergeAtomId mutDropGlueSpeAtomId
  mutEncLenWireSmAtomId mutEncodeVarintAtomId mutInt32MergeAtomId mutIntoBoxedSliceAtomId
)

-- Guard against building against any image or ELF other than `synthetic-signal-msg-canonical-mac`.
#guard CryptoVerification.BugInjection.mutant == "synthetic-signal-msg-canonical-mac"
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

private theorem bug13_addr_encLen :
    bug13Pl.atomAddr mutEncLenWireSmAtomId =
      bug13Pl.atomAddr encLenWireSignalMessageAtom.id := by decide

private theorem bug13_addr_encodeVarint :
    bug13Pl.atomAddr mutEncodeVarintAtomId =
      bug13Pl.atomAddr prostEncodeVarintVecAtom.id := by decide

private theorem bug13_addr_bytesMerge :
    bug13Pl.atomAddr mutBytesMergeAtomId =
      bug13Pl.atomAddr prostBytesMergeVecAtom.id := by decide

private theorem bug13_addr_int32Merge :
    bug13Pl.atomAddr mutInt32MergeAtomId =
      bug13Pl.atomAddr prostInt32MergeAtom.id := by decide

private theorem bug13_addr_dropSpe :
    bug13Pl.atomAddr mutDropGlueSpeAtomId =
      bug13Pl.atomAddr dropGlueSpeAtom.id := by decide

private theorem bug13_addr_intoBoxed :
    bug13Pl.atomAddr mutIntoBoxedSliceAtomId =
      bug13Pl.atomAddr vecIntoBoxedSliceAtom.id := by decide

private theorem bug13_addr_smTryFrom :
    bug13Pl.symAddr signalMessageTryFromSym =
      bug13Pl.atomAddr bug13SmTryFromAtom.id := by decide

set_option maxHeartbeats 800000 in
/-- **The computational disproof**: unconditionally refutes `CliPqxdhElfCorrect`
(`BinaryRefinementRefuted`) on `Synthetic/Bug13`'s stock-linked mutant ELF. -/
theorem disproof : BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes := by
  obtain ⟨elf, hparse, hwf, hentry, hphdr, hphent, hphnum, hbrk⟩ := bug13_parse_ok
  let cmd : Cmd := .recv (partyAddress .B)
  let stdinBs : List (BitVec 8) := wireWhisper :: bug13WireBody
  let coinsBs : List (BitVec 8) := keyToBytes32 0#256
  let fs0 := initFsState (cliProcessInputs bug13RecvInp)
  let oBug : Outcome := cliExecEval (cliRunEvalWith bug13ProtocolOps bug13Hops) cmd fs0
    coinsBs stdinBs
  obtain ⟨hpre_exec, hne_out⟩ := bug13_recv_exec_and_ne
  have hpair := validAddressPair_partyAddress
  have hvB := validCliAddress_of_pair hpair .B
  obtain ⟨hascii, hfit, hparse_addr⟩ := pqCmd_argv_valid_for hvB cmd (Or.inr (Or.inr rfl))
  have hascii_inp : ∀ a ∈ bug13RecvInp.argv, CryptoVerification.SignalSession.PrintableAsciiArg a := by
    rw [bug13RecvInp_argv]; exact hascii
  have hfit_inp : CryptoVerification.SignalSession.ArgvFitsInitialStack bug13RecvInp.argv := by
    rw [bug13RecvInp_argv]; exact hfit
  have hdomFor := (pqxdhPartyInSpecDomainFor_partyAddress_iff).mpr bug13_stA1_in_domain
  have hdirs : ∀ d ∈ bug13RecvInp.dirs, CryptoVerification.SignalSession.LoadablePath d :=
    pqInputs_dirs_loadable realPEParams bug13StA1 cmd [] coinsBs stdinBs
      (by intro _ h; cases h)
  have hfiles : ∀ f ∈ bug13RecvInp.files,
      LibsignalBinary.Proofs.SignalSession.Cli.Parity.LoadableFile f := by
    have hEq := pqRecvInputsFor_partyAddress realPEParams bug13StA1 stdinBs 0#256
    change ∀ f ∈ (CryptoVerification.SignalSession.pqRecvInputs realPEParams bug13StA1
      stdinBs 0#256).files, _
    rw [← hEq]
    exact pqInputsFor_files_loadable hpair hdomFor cmd (by intro _ h; cases h)
      (by decide) stdinBs
  have hcoins_ent : fs0.entries
      (Arm64.normalizePath (AtomSep.cStringOfBytes coinsPathBytes)) =
      some (.file coinsBs) := by
    have hEq := pqRecvInputsFor_partyAddress realPEParams bug13StA1 stdinBs 0#256
    dsimp only [fs0, bug13RecvInp]
    rw [← hEq]
    exact pqInputsFor_coins_entry realPEParams hpair bug13StA1 cmd (extra := [])
      (by intro _ h; cases h) coinsBs stdinBs
  let rName := bytesOfString (partyAddress .B).name
  let rDev := BitVec.ofNat 8 (partyAddress .B).device
  let v : LibsignalBinary.Proofs.Cli.MainExec.ValidCliArgv := .recv (partyAddress .B).text
  have hparse_v : parseCliAddress uuidTryParse v.addrBytes = some (rName, rDev) := hparse_addr
  let t : List (BitVec 8) × (FsPath → Option FsEntry) × Bool :=
    match cliRunEvalWith bug13ProtocolOps bug13Hops fs0.entries (.recv rName rDev) {}
        stdinBs coinsBs with
    | .panic => ([], fs0.entries, true)
    | .err => ([], fs0.entries, false)
    | .ok (st', out) => (out, commitStoresEntries fs0.entries st', false)
  let hplStart := cliStartupPlacement_of_full bug13FullPlacement
  let hplFmt := cliRuntimeFmtPlacement_of_full bug13FullPlacement
  let hplMut : MutantCliStartupPlacement bug13Pl 0x241b50#64 :=
    { startup := bug13FullPlacement.startup, mallocng := bug13FullPlacement.mallocng,
      cliAll := hplStart.cliAll, entry_eq := bug13FullPlacement.entry_eq,
      entry_ge_mmap_min := bug13FullPlacement.entry_ge_mmap_min,
      reg_frame_zero := bug13FullPlacement.reg_frame_zero,
      cxa_fin_zero := bug13FullPlacement.cxa_fin_zero,
      dereg_frame_zero := bug13FullPlacement.dereg_frame_zero,
      init_arr0 := bug13FullPlacement.init_arr0, init_arr1 := bug13FullPlacement.init_arr1,
      init_arr2 := bug13FullPlacement.init_arr2, fini_arr0 := bug13FullPlacement.fini_arr0,
      sym_errno := hplStart.sym_errno, sym_getauxval := hplStart.sym_getauxval,
      ven_getauxval_errno := hplStart.ven_getauxval_errno, sym_memset := hplStart.sym_memset }
  have hrt := LibsignalBinary.Proofs.Runtime.Top.runtime_satisfies bug13FullPlacement.runtime
  have hwire := LibsignalBinary.Proofs.Wire.Top.wire_satisfies bug13FullPlacement.wire
  have hfmt_load : bug13LoadedCtx ⊢ LibsignalBinary.Proofs.Cli.LinkExtProtocol1.CliRuntimeFmtCtx bug13Pl :=
    nonProtocol_to_cliRuntimeFmt bug13_nonProtocol_loaded_ok
  have hrun_res := cli_mutant_runsTo_of_main_gib2 (elf := elf) (i := bug13RecvInp) (o := oBug)
    (finalOut := t.1) (finalEntries := t.2.1) hplMut bug13TlsLayout hwf hentry hphdr hphent hphnum
    hbrk hascii_inp hfit_inp hdirs hfiles (fun _ hl => bug13_carve_static hparse hl)
    (nonProtocol_to_core bug13_nonProtocol_loaded_ok)
    (Entails.trans (nonProtocol_to_cliAll bug13_nonProtocol_loaded_ok) cliAllLoadedCtx_to_mutantStartupCli)
    bug13_writable_ok
    fun s0 hload γ lseFlag featWord _hnz => ?_
  · exact binaryRefinementRefuted_of_recvWhisper_ne hparse bug13StA1 bug13_stA1_in_domain
      bug13WireBody bug13_stdin_len_le 0#256 hrun_res.2 hne_out
  · let Q0 : Outcome → Prop := (· = oBug)
    let onExit := fun out => ∃ o, Q0 o ∧ OutcomeMatchesProcess o out
    let tp := copyTlsTp8 (bug13Pl.atomAddr builtin_tlsAtom.id)
    let m := cliMkMallocngGib2 hplStart s0.sp bug13RecvInp Q0 0x200040#64 9 γ
    let mainCtx := CliMainStartupCtx m (bug13LoadedCtx ∗ emp) s0.sp bug13RecvInp
      0x200040#64 0x241b50#64 tp 9 lseFlag featWord
    let abortEnv := CliAbortEnv bug13Pl tp mutantCliBinPtTlsInitBytes
    let abortTidEnv := CliAbortTidEnv bug13Pl Q0 tp mutantCliBinPtTlsInitBytes
    have hload_proj : mainCtx ⊢ bug13LoadedCtx := by
      dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
    have hnp : mainCtx ⊢ LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv.CliNonProtocolLoaded
        bug13Pl 0x200040#64 mutantCliBinTlsVaddr mutantCliBinPhdrBytes
        mutantCliBinPtTlsInitBytes :=
      Entails.trans hload_proj bug13_nonProtocol_loaded_ok
    have hcli_ctx : mainCtx ⊢ LibsignalBinary.Proofs.LinkBase.CliAllLoadedCtx bug13Pl :=
      nonProtocol_to_cliAll hnp
    have hm_ctx : mainCtx ⊢ m.Ctx := mainCtx_to_mCtx
    have hlse : mainCtx ⊢ AtomSep.ptsToU8 (bug13Pl.symAddr "__aarch64_have_lse_atomics")
        .discarded lseFlag := by
      dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
    have hrtCtx : mainCtx ⊢ LibsignalBinary.Proofs.Runtime.Spec.RuntimeLoadedCtx bug13Pl :=
      nonProtocol_to_runtime hnp
    have hwireCtx : mainCtx ⊢ LibsignalBinary.Proofs.Wire.Spec.WireLoadedCtx bug13Pl :=
      nonProtocol_to_wire hnp
    have hprotoWire := cli_protocolExtWire_of_nonProtocol (sp0 := s0.sp) (tp := tp)
      (i := bug13RecvInp) (P := Q0) (phnum := 9) (γ := γ) (lseFlag := lseFlag)
      (featWord := featWord) (ExtraCtx := emp) hplStart hrt hwire
      bug13_nonProtocol_loaded_ok bug13_protocolCoreSubCtxs_ok.core
    have hslow := decodeVarintSlowOk_of_atom hprotoWire
      (spqrFullLoadedCtx_to_varintSlow (nonProtocol_to_spqrFull hnp))
    have hprost := protocolProstPrimitives_ok m bug13FullPlacement.protocolFull.core
      (mainCtx_to_loaded bug13_protocolCoreSubCtxs_ok.codecsCore)
      (mainCtx_to_loaded bug13_protocolCoreSubCtxs_ok.allocDrop)
      hrtCtx hm_ctx hprotoWire hslow
    have htryEnv : Bug13TryFromEnv (ctx := mainCtx) m :=
      { hcode := mainCtx_to_loaded bug13_mutantTryFrom_loaded_ok
        hcodeEnc := mainCtx_to_loaded bug13_mutantSmEncode_loaded_ok
        hroA8 := mainCtx_to_loaded bug13_cst8_offa8_loaded_ok
        hno_ven := fun _ => rfl
        hno_venEnc := fun _ => rfl
        henclen := fun ptr dq msg =>
          bug13_addr_encLen ▸
            wire_signal_message_encoded_len_ctx_ok ptr dq msg
              (mainCtx_to_loaded bug13_protocolCoreSubCtxs_ok.codecsCore)
        hvarint := fun val vPtr bPtr c bs =>
          bug13_addr_encodeVarint ▸
            hprost.encode_varint_cap_ok val vPtr bPtr c bs
        hmemcpy := cli_memcpy_uninit_of_nonProtocol bug13FullPlacement hnp
        hbytesMerge := fun wt vP bPP sP dP dq oldBs bs pa sa =>
          bug13_addr_bytesMerge ▸
            hprost.bytes_merge_vec_ok wt vP bPP sP dP dq oldBs bs pa sa
        hint32Merge := fun wt vP bPP sP dP dq oldV bs pa sa =>
          bug13_addr_int32Merge ▸
            hprost.int32_merge_ok wt vP bPP sP dP dq oldV bs pa sa
        hnoAllocShim := rust_no_alloc_shim_in_runtime_ctx bug13FullPlacement.runtime hrtCtx
        halloc := fun pa sa =>
          rust_alloc_in_runtime_ctx m pa sa bug13FullPlacement.runtime hrtCtx hm_ctx
        hdropSpe := fun selfPtr rv pa sa =>
          bug13_addr_dropSpe ▸
            drop_glue_spe_val_atom_ok m selfPtr rv pa sa bug13FullPlacement.protocolFull.core
              (mainCtx_to_loaded bug13_protocolCoreSubCtxs_ok.allocDrop) hrtCtx hm_ctx
        hpkDeser := cli_public_key_deserialize_of_nonProtocol (ExtraCtx := emp) hplStart
          bug13_protocolCoreSubCtxs_ok.core
        hintoBoxed := fun selfPtr bs pa sa =>
          bug13_addr_intoBoxed ▸
            vec_into_boxed_slice_budget_atom_ok m selfPtr bs pa sa
              bug13FullPlacement.protocolFull.core
              (mainCtx_to_loaded bug13_protocolCoreSubCtxs_ok.allocDrop) hrtCtx hm_ctx
              (rdlReallocShrinkOk_cliMkMallocngGib2 hplStart s0.sp bug13RecvInp Q0
                0x200040#64 9 γ hrtCtx hm_ctx)
        hdealloc := fun ptr req pa sa =>
          abiCallOk_conseq
            (rust_dealloc_block_in_runtime_ctx m ptr req pa sa bug13FullPlacement.runtime
              hrtCtx hm_ctx)
            (Nat.le_refl _) (fun _ => Entails.rfl)
            (fun _ _ => m.Heap_mono (Nat.le_add_right _ _) (Nat.le_refl _)) }
    have hsm_tf_sym := bug13_addr_smTryFrom
    have hsm_tf_stk : smTryFromStackNeed m ≤ cliProtocolOps.callStack := by
      have := m.mallocStackNeed_le; have := m.reallocStackNeed_le; have := m.freeStackNeed_le
      dsimp only [smTryFromStackNeed, smSubStackNeed, cliProtocolOps]
      omega
    have hsm_tf_phys : bug13TryFromPhysNeed bug13WireBody.length ≤ cliProtocolOps.tryFromPhys :=
      bug13TryFromPhysNeed_le_of_canonical bug13WireBody_canonical
    have hsm_tf_slots : bug13TryFromSlotsNeed ≤ cliProtocolOps.tryFromSlots := by decide
    have hsm_try_from : ∀ sretPtr slicePtr dq bs pa sa,
        bs = bug13WireBody →
        AtomSep.AbiCallOk onExit (bug13Pl.symAddr signalMessageTryFromSym) mainCtx
          (signalMessageTryFromSpec m.Heap m.Block sretPtr slicePtr dq bs pa sa
            cliProtocolOps.tryFromPhys cliProtocolOps.tryFromSlots cliProtocolOps.callStack
            bug13SignalMessageTryFrom) := by
      intro sretPtr slicePtr dq bs pa sa hbs
      subst hbs
      rw [hsm_tf_sym]
      refine abiCallOk_conseq
        (bug13_signal_message_try_from_ok m htryEnv sretPtr slicePtr dq bug13WireBody
          bug13WireBody_canonical pa sa)
        hsm_tf_stk (fun _ => ?_) (fun _ _ => ?_)
      · dsimp only [signalMessageTryFromSpec,
          BugInjection.Proofs.Computational.Bug13.SignalMessageTryFrom.bug13SignalMessageTryFromSpec]
        exact AtomSep.sepConj_mono_left _ (pure_elim fun
          ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ =>
          pure_intro ⟨h1, h2, h3, h4, h5, h6, h7,
            Nat.le_trans hsm_tf_phys h8, Nat.le_trans hsm_tf_slots h9⟩)
      · dsimp only [signalMessageTryFromSpec,
          BugInjection.Proofs.Computational.Bug13.SignalMessageTryFrom.bug13SignalMessageTryFromSpec]
        refine sepExists_elim fun pa' => sepExists_elim fun sa' => pure_sepConj_elim_left fun
          ⟨hpa', hsa'⟩ => ?_
        refine Entails.trans ?_ (sepExists_intro _ pa')
        refine Entails.trans ?_ (sepExists_intro _ sa')
        exact pure_sepConj_intro_left
          ⟨Nat.le_trans (Nat.sub_le_sub_left hsm_tf_phys pa) hpa',
           Nat.le_trans (Nat.sub_le_sub_left hsm_tf_slots sa) hsa'⟩ Entails.rfl
    have hproto : LibsignalBinary.Proofs.Cli.ExtDepsProtocol.CliExtProtocol
        onExit bug13Pl mainCtx m realCrypto.F realPqxdhPrims.K bug13ProtocolOps
        (CliAbortPre abortTidEnv) :=
      cliExtProtocol_of_ratchetCore (ExtraCtx := emp)
        (allowExcuse := False) (allowVerifyMac := True)
        (spqrRecvTerm := bug13SpqrRecvTerminates)
        (allowSetSessionState := True) (allowAllocFormat := True) (allowConsumeMk := True)
        (dhRatchetEvict := true) (tryDecryptPred := cliProtocolOps.tryDecryptPred)
        (bobPre := cliProtocolOps.bobPre) (bobEval := cliProtocolOps.bobEval)
        (createChainEval := cliProtocolOps.createChainEval)
        (consumeMk := ⟨cliProtocolOps.consumeMkEval, cliProtocolOps.consumeMk_seed_len_lt⟩)
        (consumeMkDom := cliProtocolOps.consumeMkDom)
        (verifyMacEval := cliProtocolOps.verifyMacEval)
        (deriveKeys := cliProtocolOps.deriveKeys)
        (commitSpqrState := true)
        (signalMsgTryFromDom := fun bs => bs = bug13WireBody)
        (signalMsgTryFromEval := bug13SignalMessageTryFrom)
        (signalMsgTryFrom_ser_len := bug13ProtocolOps.signalMsgTryFrom_ser_len)
        (allowPksmTryFrom := False) (allowSetUnack := True)
        hplStart hplFmt hrt hwire rfl bug13_nonProtocol_loaded_ok
        bug13_protocolCoreSubCtxs_ok (fun _ => hfmt_load) (fun h => False.elim h)
        hsm_try_from (fun h => False.elim h) (fun _ => bug13_protocolSession_ok)
        (fun _ => cli_set_session_state_of_ctx (ExtraCtx := emp) hplStart
          bug13_nonProtocol_loaded_ok bug13_protocolCoreSubCtxs_ok bug13_setSessionState_ok)
        (fun _ => cli_signal_msg_verify_mac_of_atoms (ExtraCtx := emp) hplStart hrt hwire
          bug13_nonProtocol_loaded_ok bug13_protocolCoreSubCtxs_ok
          bug13_verifyMac_loaded_ok bug13_computeMac_loaded_ok bug13_serializeAddrs_loaded_ok)
        (cli_handshake_keys_derive_of_ctx (ExtraCtx := emp) hplStart
          bug13_nonProtocol_loaded_ok bug13_protocolCoreSubCtxs_ok
          (bug13_protocolRatchetPqxdh_ok.trans protocolRatchetPqxdhCtx_to_handshakeKeysDerive))
        (cli_initialize_bob_session_of_ctxs (ExtraCtx := emp) (bobPre := cliProtocolOps.bobPre)
          hplStart hrt hwire {} {} bug13_nonProtocol_loaded_ok bug13_protocolCoreSubCtxs_ok
          (bug13_protocolRatchetPqxdh_ok.trans protocolRatchetPqxdhCtx_to_pqxdhAccept)
          (bug13_protocolRatchetPqxdh_ok.trans protocolRatchetPqxdhCtx_to_initBobSession)
          bug13_pqxdhCanon_ok bug13_edwardsTorsionFree_ok
          (fun pP aP sP dqP dqK u aK pa sa =>
            cli_spqr_initial_state_b2a_bounded_of_nonProtocol bug13FullPlacement hrt
              bug13RecvInp Q0 s0.sp γ hnp mainCtx_to_maxLogOff hm_ctx 1572864 384
              (by decide) (by decide) pP aP sP dqP dqK u aK pa sa))
        (fun h => False.elim h)
        (cli_root_key_create_chain_of_ctx (ExtraCtx := emp) hplStart hrt hwire
          bug13_nonProtocol_loaded_ok bug13_protocolCoreSubCtxs_ok
          (bug13_protocolRatchetPqxdh_ok.trans protocolRatchetPqxdhCtx_to_rootKeyCreateChain))
        (fun _ => cli_mkg_generate_keys_of_ctx (ExtraCtx := emp) hplStart
          bug13_nonProtocol_loaded_ok bug13_protocolCoreSubCtxs_ok
          (bug13_protocolRatchetPqxdh_ok.trans protocolRatchetPqxdhCtx_to_mkgGen))
        (cli_ratchet_find_recv_ck_of_ctx (ExtraCtx := emp) hplStart hwire
          bug13_nonProtocol_loaded_ok bug13_protocolCoreSubCtxs_ok bug13_findRecvChain_ok)
        (fun _ => cli_ratchet_consume_mk_of_ctxs (ExtraCtx := emp)
          (consumeMkDom := cliProtocolOps.consumeMkDom)
          hplStart hrt hwire bug13TlsLayout rfl bug13_nonProtocol_loaded_ok
          bug13_protocolCoreSubCtxs_ok bug13_findRecvChain_ok
          (bug13_protocolRatchetPqxdh_ok.trans protocolRatchetPqxdhCtx_to_consumeMk)
          bug13_ratchetPanicLoc_ok)
        (fun pP aP sP dqP dqK params ePre pa sa =>
          cli_spqr_initial_state_of_nonProtocol bug13FullPlacement hrt
            bug13RecvInp Q0 s0.sp γ hnp mainCtx_to_maxLogOff hm_ctx
            pP aP sP dqP dqK params ePre pa sa)
        (cli_spqr_recv_noDecaps_pool_of_nonProtocol
          (spqrRecvTerm := bug13SpqrRecvTerminates) (fun _ _ h => h.1)
          bug13FullPlacement hrt hplFmt bug13RecvInp Q0 s0.sp γ lseFlag
          hnp (Entails.trans hload_proj hfmt_load) hlse mainCtx_to_maxLogOff hm_ctx)
        (fun h => False.elim h)
    have hioCtx : mainCtx ⊢ LibsignalBinary.Proofs.Cli.IoBase.IoLoadedCtx bug13Pl :=
      Entails.trans (cliAllLoadedCtx_to_mainCore hcli_ctx)
        (by unfold LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliMainCoreLoadedCtx; sep_cancel)
    have hpExt : CliParseExtDeps onExit bug13Pl mainCtx m :=
      { runtime := hrt, runtimeCtx := hrtCtx, mallocCtx := hm_ctx, wire := hprotoWire
        decode_varint_slow_ok := cli_decode_varint_slow_of_nonProtocol (ExtraCtx := emp)
          hplStart hrt hwire bug13_nonProtocol_loaded_ok bug13_protocolCoreSubCtxs_ok.core
        kem_pub_key_len_ok := cli_kem_pub_key_len_of_nonProtocol (ExtraCtx := emp)
          hplStart hrt hwire bug13_nonProtocol_loaded_ok bug13_protocolCoreSubCtxs_ok.core
        service_id_parse_ok := cli_service_id_parse_of_nonProtocol (ExtraCtx := emp)
          hplStart hrt hwire bug13_nonProtocol_loaded_ok bug13_protocolCoreSubCtxs_ok.core
        read_file_missing_ok := fun sr pp df dp ent pb =>
          LibsignalBinary.Proofs.Cli.Io.read_file_missing_sym_ok sr pp df dp ent pb
            hplStart.cliAll.io hioCtx
        read_file_existing_ok := fun sr pp df dp ent pb ct pa sa =>
          LibsignalBinary.Proofs.Cli.Io.read_file_existing_sym_ok m sr pp df dp ent pb ct pa sa
            hplStart.cliAll.io hioCtx hm_ctx }
    have hsExt : CliStoresExtDeps onExit bug13Pl mainCtx m
        bug13StoresSpqrOps.sessDec bug13StoresSpqrOps.sessEnc
        bug13StoresSpqrOps.sessDeserBounded bug13StoresSpqrOps.sessSerBounded
        cliSessCodecPhys cliSessCodecSlots cliKeyCodecPhys cliKeyCodecSlots :=
      { runtime := hrt, runtimeCtx := hrtCtx, mallocCtx := hm_ctx
        read_file_missing_ok := hpExt.read_file_missing_ok
        read_file_existing_ok := hpExt.read_file_existing_ok
        identity_key_decode_ok := cli_identity_key_decode_of_nonProtocol (ExtraCtx := emp)
          hplStart bug13_protocolCoreSubCtxs_ok.core
        public_key_eq_ok := cli_public_key_eq_of_nonProtocol (ExtraCtx := emp)
          hplStart hwire bug13_nonProtocol_loaded_ok bug13_protocolCoreSubCtxs_ok.core
        public_key_serialize_ok := cli_public_key_serialize_of_nonProtocol (ExtraCtx := emp)
          hplStart hrt bug13_nonProtocol_loaded_ok bug13_protocolCoreSubCtxs_ok.core
        identity_key_pair_try_from_ok := cli_identity_key_pair_try_from_of_nonProtocol
          (ExtraCtx := emp) hplStart hrt hwire bug13_nonProtocol_loaded_ok
          bug13_protocolCoreSubCtxs_ok
        session_record_deserialize_ok := cli_session_record_deserialize_of_nonProtocol
          (ExtraCtx := emp) hplStart hrt hwire bug13_nonProtocol_loaded_ok
          bug13_protocolCoreSubCtxs_ok
        session_record_serialize_ok := cli_session_record_serialize_of_nonProtocol
          (ExtraCtx := emp) hplStart hrt hwire bug13_nonProtocol_loaded_ok
          bug13_protocolCoreSubCtxs_ok bug13_sessionSerialize_ok
        pre_key_record_deserialize_ok := cli_pre_key_record_deserialize_of_nonProtocol
          (ExtraCtx := emp) hplStart hrt hwire bug13_nonProtocol_loaded_ok
          bug13_protocolCoreSubCtxs_ok }
    have hintra := cliStoresIntraDeps_mk hplStart.cliAll.stores
      (cliAllLoadedCtx_to_stores hcli_ctx) (Entails.trans hload_proj bug13_cliStoresDirPut_ok) hsExt
      (fun s dP nP dqD dqN d n pa sa =>
        LibsignalBinary.Proofs.Cli.Parse.path_stores_ok m s dP nP dqD dqN d n pa sa
          hplStart.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx) hrtCtx hm_ctx)
      (fun s sP dq bs pa sa hne =>
        decode_kyber_pre_key_ok m hplStart.cliAll.parse
          (cliAllLoadedCtx_to_parse hcli_ctx) hpExt s sP dq bs pa sa hne)
    have hstores := LibsignalBinary.Proofs.Cli.Stores.cliStoresContracts_of_intra
      (sops := bug13StoresSpqrOps) hplStart.cliAll.stores bug13FullPlacement.cliStoresSyms
      (cliAllLoadedCtx_to_stores hcli_ctx) hsExt hintra (storesPollStack_le m)
      (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
      (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
    have hs : CliExtStoresSpqr onExit bug13Pl mainCtx m realCrypto.F realPqxdhPrims.K
        bug13ProtocolOps bug13StoresSpqrOps (CliAbortPre abortTidEnv) :=
      { runtime := hrt, runtimeCtx := hrtCtx, wire := hwire, wireCtx := hwireCtx
        decode_varint_slow_ok := hpExt.decode_varint_slow_ok
        protocol_addr_fmt_ok := cli_protocol_addr_fmt_of_nonProtocol (ExtraCtx := emp)
          hplStart hplFmt hrt bug13_nonProtocol_loaded_ok hfmt_load
          bug13_protocolCoreSubCtxs_ok.fmtPrimary
        fut_drop_noop_ok := hstores.fut_drop_noop_ok
        vt_load_session := hstores.vt_load_session, vt_store_session := hstores.vt_store_session
        vt_get_id_kp := hstores.vt_get_id_kp, vt_get_local_reg := hstores.vt_get_local_reg
        vt_save_identity := hstores.vt_save_identity, vt_is_trusted_id := hstores.vt_is_trusted_id
        vt_get_identity := hstores.vt_get_identity, vt_get_spk := hstores.vt_get_spk
        vt_get_opk := hstores.vt_get_opk, vt_remove_opk := hstores.vt_remove_opk
        vt_get_kpk := hstores.vt_get_kpk, vt_mark_kpk := hstores.vt_mark_kpk
        load_session_ok := hstores.load_session_ok, store_session_ok := hstores.store_session_ok
        get_id_kp_ok := hstores.get_id_kp_ok, get_local_reg_ok := hstores.get_local_reg_ok
        save_identity_ok := hstores.save_identity_ok, is_trusted_id_ok := hstores.is_trusted_id_ok
        get_identity_ok := hstores.get_identity_ok, get_spk_ok := hstores.get_spk_ok
        get_opk_ok := hstores.get_opk_ok, remove_opk_ok := hstores.remove_opk_ok
        get_kpk_ok := hstores.get_kpk_ok, mark_kpk_ok := hstores.mark_kpk_ok
        poll_load_session_ok := hstores.poll_load_session_ok
        poll_store_session_ok := hstores.poll_store_session_ok trivial
        poll_get_id_kp_ok := hstores.poll_get_id_kp_ok
        poll_get_local_reg_ok := hstores.poll_get_local_reg_ok
        poll_save_identity_ok := hstores.poll_save_identity_ok trivial
        poll_is_trusted_id_ok := hstores.poll_is_trusted_id_ok
        poll_get_identity_ok := hstores.poll_get_identity_ok
        poll_get_spk_ok := hstores.poll_get_spk_ok
        poll_get_opk_ok := hstores.poll_get_opk_ok
        poll_remove_opk_ok := hstores.poll_remove_opk_ok trivial
        poll_get_kpk_ok := hstores.poll_get_kpk_ok
        poll_mark_kpk_ok := hstores.poll_mark_kpk_ok trivial
        otr_encrypt_coins_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
          abiCallOk_of_pre_false fun _ => by
            dsimp only [otrEncryptCoinsSpec, bug13StoresSpqrOps]
            exact (sepConj_elim_left _ _).trans (pure_elim fun
              ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpre, _, _⟩ => pure_intro hpre)
        otr_encrypt_coins_stuck := fun hexc => False.elim hexc
        otr_encrypt_coins_panic := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
            _ _ _ _ _ _ hpre _ _ => False.elim hpre
        spqr_recv_panic := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpan hterm
            _ _ => False.elim (by
              dsimp only [bug13ProtocolOps, bug13SpqrRecvTerminates] at hterm
              rw [hpan] at hterm; cases hterm.2) }
    have hleaf := cliMainRunLeafDeps_mk
      hplStart.cliAll.parse (cliAllLoadedCtx_to_parse hcli_ctx) hpExt
      hplStart.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx) hsExt
      fun s dP nP dqD dqN d n pa sa =>
        LibsignalBinary.Proofs.Cli.Parse.path_stores_ok m s dP nP dqD dqN d n pa sa
          hplStart.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx) hrtCtx hm_ctx
    obtain ⟨_, _, hstk_rt⟩ := hrmStack_bounds m bug13ProtocolOps bug13StoresSpqrOps
    have hhrm_ctx : mainCtx ⊢ LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliHrmLoadedCtx bug13Pl :=
      Entails.trans hload_proj bug13_cliHrm_loaded_ok
    have htry_ctx : mainCtx ⊢ LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliTryDecryptCodeCtx bug13Pl :=
      Entails.trans hload_proj bug13_cliTryDecrypt_loaded_ok
    have hpool_rt : LibsignalBinary.Proofs.Cli.Ratchet.RatchetSmallPool onExit bug13Pl mainCtx m :=
      LibsignalBinary.Proofs.Cli.Ratchet.ratchetSmallPool_withFrame
        (LibsignalBinary.Proofs.Cli.Ratchet.ratchetSmallPool_of_mkMallocngIface
          bug13FullPlacement.mallocng _ _ _ _ _ 0#8 γ hplStart.cliAll.hrm
          hhrm_ctx hrtCtx hm_ctx)
        (cliShaHwStorageInv bug13Pl)
    have hrm : CliHrmContracts onExit bug13Pl mainCtx m bug13Hops (CliAbortRunEnv abortTidEnv) :=
      { initiate_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
          abiCallOk_of_pre_false fun _ => by
            dsimp only [handshakeInitiateSpec, bug13Hops]
            exact (sepConj_elim_left _ _).trans (pure_elim fun h =>
              pure_intro h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        decrypt_prekey_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
          abiCallOk_of_pre_false fun _ => by
            dsimp only [handshakeDecryptPrekeySpec, bug13Hops]
            exact (sepConj_elim_left _ _).trans (pure_elim fun h =>
              pure_intro h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        encrypt_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
          abiCallOk_of_pre_false fun _ => by
            dsimp only [ratchetEncryptSpec, bug13Hops]
            exact (sepConj_elim_left _ _).trans (pure_elim fun h =>
              pure_intro h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        decrypt_signal_ok := fun sr smp rp lp sp ip np dsm dr dl df dt ent sm saOpt rn rd ln ld
            c1 c2 c3 tp' pa sa =>
          LibsignalBinary.Proofs.Cli.Ratchet.ratchet_decrypt_signal_ok m hpool_rt
            realCrypto.F realPqxdhPrims.K bug13ProtocolOps bug13StoresSpqrOps bug13Hops
            (CliAbortRunEnv abortTidEnv) sr smp rp lp sp ip np dsm dr dl df dt ent sm saOpt
            rn rd ln ld c1 c2 c3 tp' pa sa
            hplStart.cliAll.hrm bug13FullPlacement.ndef_memcpy hhrm_ctx htry_ctx hm_ctx hproto hs
            (cliAbortRunEnv_with_fsEntries abortTidEnv) rfl rfl
            (Nat.le_max_right _ _) (Nat.le_max_right _ _) hstk_rt }
    have hmain_deps : MainCalleeDeps onExit bug13Pl mainCtx m
        (LibsignalBinary.Proofs.Cli.MainExec.BoundedRunDom (cliRunDomWith bug13ProtocolOps bug13Hops))
        (cliRunEvalWith bug13ProtocolOps bug13Hops) (cliRunPhys bug13ProtocolOps bug13Hops)
        (cliRunSlots bug13ProtocolOps bug13Hops) (cliRunStack m bug13ProtocolOps bug13Hops)
        (CliAbortRunEnv abortTidEnv) :=
      { placement := hplStart.cliAll, loadedCtx := hcli_ctx
        mainCode := Entails.trans (nonProtocol_to_core hnp)
          (by unfold LibsignalBinary.Proofs.LinkBase.LibsignalCliCoreLoaded
                LibsignalBinary.Proofs.Cli.Base.CliLoadedCtx; sep_cancel)
        runtime := hrt, runtimeCtx := hrtCtx, mallocCtx := hm_ctx
        address_ok := hleaf.cli_address_ok
        run_ok := fun sr cp sp ip np di df dt ent c st inp tp' pa sa =>
          LibsignalBinary.Proofs.Cli.MainRun.cli_run_with_ok m bug13ProtocolOps bug13Hops hproto
            hleaf hrm hplStart.cliAll hcli_ctx hrtCtx hm_ctx
            sr cp sp ip np di df dt ent c st inp tp' pa sa }
    let pairs := transparentArgvPairs (cliInputs0 bug13RecvInp)
    refine ⟨LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec m
        (cliRunDomWith bug13ProtocolOps bug13Hops) (cliRunEvalWith bug13ProtocolOps bug13Hops)
        (cliRunPhys bug13ProtocolOps bug13Hops) (cliRunSlots bug13ProtocolOps bug13Hops)
        (cliRunStack m bug13ProtocolOps bug13Hops) abortTidEnv (execveArgvPtr s0.sp) v pairs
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
      have hsm : 143152 + bug13ProtocolOps.callStack + bug13HrmStack ≤ 6283264 := cli_stack_main_le
      have hhs : bug13Hops.hrmStack = bug13HrmStack := rfl
      rw [hhs]; omega
    · intro rb_in hx0 hx1
      obtain ⟨_, hsp_eq, _, _⟩ := cli_loadState_sp_and_cap hbrk hascii_inp hfit_inp hload
      have htail_bnd : (execveArgvPtr s0.sp + 8#64).toNat + 8 * pairs.length ≤ 2 ^ 64 := by
        rw [hsp_eq]; exact transparent_argvPtr_tail_bound (cliInputs0_valid hascii_inp hfit_inp)
      have hplen : pairs.length = v.rawArgs.length := by
        dsimp only [pairs]
        rw [transparentArgvPairs_cliInputs0_length bug13RecvInp, bug13RecvInp_argv]
        rfl
      have hpbs : ∀ k (hk : k < pairs.length) (_ : k < v.rawArgs.length),
          pairs[k].2 = bytesOfString v.rawArgs[k] := fun k hk hk' => by
        dsimp only [pairs] at hk ⊢
        exact (transparentArgvPairs_cliInputs0_snd bug13RecvInp k hk).trans
          (congrArg bytesOfString (list_getElem_congr bug13RecvInp_argv k
            (transparentArgvPairs_cliInputs0_length bug13RecvInp ▸ hk) hk'))
      have hpa_ok := mainValidPhys_default_le bug13ProtocolOps bug13StoresSpqrOps bug13HrmStack
        cliOtrMaxPhys cli_otr_phys_le cli_phys_gib2_le stdinBs.length
      have hsa_ok := mainValidSlots_default_le bug13ProtocolOps bug13StoresSpqrOps bug13HrmStack
        cliOtrMaxSlots cli_otr_slots_le cli_slots_gib2_le stdinBs.length
      have hpre_v : ∀ pn pd, parseCliAddress uuidTryParse v.addrBytes = some (pn, pd) →
          coinsBs.length ≤ FILE_CAP →
          LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap v stdinBs = true →
          ¬ (LibsignalBinary.Proofs.Cli.MainExec.validIsSend v = true ∧
             LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT < stdinBs.length) →
          cliRunDomWith bug13ProtocolOps bug13Hops fs0.entries (v.toCallVal pn pd) {}
            (LibsignalBinary.Proofs.Cli.MainExec.validEffInput v stdinBs) coinsBs ∧
          (∀ st' out, cliRunEvalWith bug13ProtocolOps bug13Hops fs0.entries (v.toCallVal pn pd) {}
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
                (cliRunEvalWith bug13ProtocolOps bug13Hops fs0.entries (v.toCallVal pn pd) {}
                  (LibsignalBinary.Proofs.Cli.MainExec.validEffInput v stdinBs) coinsBs).isPanic
               then ⌜Q0 .aborted⌝ ∗ abortEnv else emp
           | none => emp) := by
        rw [hparse_v]; dsimp only
        have hcap : coinsBs.length ≤ FILE_CAP := by decide
        have hwin : LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap v stdinBs = true := by
          dsimp only [LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap, v]
          exact decide_eq_true bug13_stdin_len_le
        have hnover : ¬ (LibsignalBinary.Proofs.Cli.MainExec.validIsSend v = true ∧
            LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT < stdinBs.length) :=
          fun h => Bool.noConfusion h.1
        have hwin_cmd : LibsignalBinary.Proofs.Cli.MainBridge8.cmdWithinStdinCap cmd stdinBs = true := by
          dsimp only [LibsignalBinary.Proofs.Cli.MainBridge8.cmdWithinStdinCap, cmd]
          exact decide_eq_true bug13_stdin_len_le
        have hnover_cmd : ¬ (LibsignalBinary.Proofs.Cli.MainBridge8.cmdIsSend cmd = true ∧
            maxPlaintextBytes < stdinBs.length) := fun h => Bool.noConfusion h.1
        rw [show v.toCallVal rName rDev = .recv rName rDev from rfl,
          show LibsignalBinary.Proofs.Cli.MainExec.validEffInput v stdinBs = stdinBs from rfl]
        cases hre : cliRunEvalWith bug13ProtocolOps bug13Hops fs0.entries (.recv rName rDev) {}
            stdinBs coinsBs with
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
            change (match cliRunEvalWith bug13ProtocolOps bug13Hops fs0.entries (.recv rName rDev) {}
              stdinBs coinsBs with | _ => _) = _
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
          LibsignalBinary.Proofs.Cli.Coins.CoinsGlobalsOwn bug13Pl 1#64 0 ∗
          AtomSep.stdinStream stdinBs ∗
          LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures.AesHwStorageInv bug13Pl ∗
          LibsignalBinary.Proofs.Spqr.Spec.SpqrWritableInit bug13Pl ∗ AtomSep.fdCredit 1 ∗
          fsEntries .full fs0.entries ∗ stdoutStream [] ∗ m.Heap (2 ^ 30) 130800)
        (by
          sep_rw [LibsignalBinary.Proofs.Spqr.Gf16Accel.spqrOnceStorageInv_of_init bug13Pl]
          dsimp only [CliHwStorageInv]; sep_cancel : _ ⊢
          LibsignalBinary.Proofs.Cli.MainExecParse1.CliArgvCstrsOwn (execveArgvPtr s0.sp + 8#64) pairs ∗
            LibsignalBinary.Proofs.Cli.Coins.CoinsGlobalsOwn bug13Pl 1#64 0 ∗
            AtomSep.stdinStream stdinBs ∗ CliHwStorageInv bug13Pl ∗ AtomSep.fdCredit 1 ∗
            fsEntries .full fs0.entries ∗ stdoutStream [] ∗ m.Heap (2 ^ 30) 130800)) hab_al) ?_
      dsimp only [abortEnv, abortTidEnv, CliAbortTidEnv]
      repeat rw [AtomSep.sepConj_assoc]
      exact Entails.rfl
    · intro _ rb_out _ _ _
      have herr_stream : abortEnv ⊢ stderrStream [] := by dsimp only [abortEnv, CliAbortEnv]; sep_cancel
      have hcap : coinsBs.length ≤ FILE_CAP := by decide
      have hwin : LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap v stdinBs = true := by
        dsimp only [LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap, v]
        exact decide_eq_true bug13_stdin_len_le
      have hnover : ¬ (LibsignalBinary.Proofs.Cli.MainExec.validIsSend v = true ∧
          LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT < stdinBs.length) :=
        fun h => Bool.noConfusion h.1
      have hwin_cmd : LibsignalBinary.Proofs.Cli.MainBridge8.cmdWithinStdinCap cmd stdinBs = true := by
        dsimp only [LibsignalBinary.Proofs.Cli.MainBridge8.cmdWithinStdinCap, cmd]
        exact decide_eq_true bug13_stdin_len_le
      have hnover_cmd : ¬ (LibsignalBinary.Proofs.Cli.MainBridge8.cmdIsSend cmd = true ∧
          maxPlaintextBytes < stdinBs.length) := fun h => Bool.noConfusion h.1
      dsimp only [LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec]
      unfold LibsignalBinary.Proofs.Cli.MainExec.cliMainPost
      dsimp only [Option.getD, List.nil_append]
      rw [hparse_v]
      simp only [hcap, hwin, hnover, and_self, ↓reduceDIte, ↓reduceIte]
      rw [show v.toCallVal rName rDev = .recv rName rDev from rfl,
        show LibsignalBinary.Proofs.Cli.MainExec.validEffInput v stdinBs = stdinBs from rfl]
      cases hre : cliRunEvalWith bug13ProtocolOps bug13Hops fs0.entries (.recv rName rDev) {}
          stdinBs coinsBs with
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
          change (match cliRunEvalWith bug13ProtocolOps bug13Hops fs0.entries (.recv rName rDev) {}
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
              (cliRunPhys bug13ProtocolOps bug13Hops) stdinBs.length ≤ pa' ∧
            130800 - LibsignalBinary.Proofs.Cli.MainExec.mainValidSlots
              (cliRunSlots bug13ProtocolOps bug13Hops) stdinBs.length ≤ sa' ∧
            rb_out.x0 = 1#64⌝ ∗
          (stdoutStream [] ∗ stderrStream [] ∗ fsEntries .full fs0.entries)) ?_
        exact pure_sepConj_elim_left fun ⟨_, _, hr0⟩ => by
          refine Entails.trans ?_ (sepExists_intro _ 1)
          exact pure_sepConj_intro_left ⟨by decide, hr0, ho.symm⟩ Entails.rfl
      | ok val =>
        rcases val with ⟨st', out⟩
        have ht : t = (out, commitStoresEntries fs0.entries st', false) := by
          dsimp only [t]; rw [hre]
        have ho : oBug = .exited 0 out (fsView { entries := commitStoresEntries fs0.entries st' }) := by
          rw [← fsView_with_entries_eq fs0]
          dsimp only [oBug]; unfold cliExecEval; rw [hparse_addr]
          simp only [hcap, hwin_cmd, hnover_cmd, and_self, ↓reduceIte]
          dsimp only [cmd, LibsignalBinary.Proofs.Cli.MainBridge8.cmdToCallVal,
            LibsignalBinary.Proofs.Cli.MainBridge8.cmdEffInput,
            LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty]
          change (match cliRunEvalWith bug13ProtocolOps bug13Hops fs0.entries (.recv rName rDev) {}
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
              (cliRunPhys bug13ProtocolOps bug13Hops) stdinBs.length ≤ pa' ∧
            130800 - LibsignalBinary.Proofs.Cli.MainExec.mainValidSlots
              (cliRunSlots bug13ProtocolOps bug13Hops) stdinBs.length ≤ sa' ∧
            rb_out.x0 = 0#64⌝ ∗
          (stdoutStream out ∗ stderrStream [] ∗ fsEntries .full (commitStoresEntries fs0.entries st'))) ?_
        exact pure_sepConj_elim_left fun ⟨_, _, hr0⟩ => by
          refine Entails.trans ?_ (sepExists_intro _ 0)
          exact pure_sepConj_intro_left ⟨by decide, hr0, ho.symm⟩ Entails.rfl

-- Name-resolution check: `disproof` has the fully qualified target type.
example : BugInjection.Computational.BinaryRefinementRefuted
    CryptoVerification.BugInjection.mutantCliElfBytes := disproof

#print axioms disproof

end BugInjection.Mutants.Synthetic.Bug13.DisproofComputational
