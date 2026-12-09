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
import LibsignalBinary.Proofs.Crypto.Top
import LibsignalBinary.Proofs.Crypto.BundleSpec
import LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures
import LibsignalBinary.Proofs.Spqr.Spec
import LibsignalBinary.Proofs.Spqr.Gf16Accel
import LibsignalBinary.Proofs.Protocol.BundleLoadedCtx
import LibsignalBinary.Proofs.Protocol.CoreVerify1
import LibsignalBinary.Proofs.Protocol.Pqxdh3a
import LibsignalBinary.Proofs.Protocol.Pqxdh4a
import LibsignalBinary.Proofs.Protocol.Pqxdh4
import LibsignalBinary.Proofs.Protocol.SessionBuild5a
import LibsignalBinary.Proofs.Protocol.PoolAlloc4d
import LibsignalBinary.Proofs.Protocol.CodecsProst
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5
import LibsignalBinary.Proofs.Cli.Coins
import LibsignalBinary.Proofs.Cli.IoDefs
import LibsignalBinary.Proofs.Cli.Parse
import LibsignalBinary.Proofs.Cli.Stores1
import LibsignalBinary.Proofs.Cli.HrmSpecs
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey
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
import BugInjection.Proofs.Computational.Tier1b.MutantStartup
import BugInjection.Proofs.Computational.SynPqxdh.RefuteHelpers
import BugInjection.Proofs.Computational.SynPqxdh.CommonWitness
import BugInjection.Proofs.Computational.SynPqxdh.SpqrZeroChunk
import BugInjection.Proofs.Computational.SynPqxdh.SpqrRecvNoDecaps
import BugInjection.Proofs.Computational.SynPqxdh.AcceptDefs
import BugInjection.Proofs.Computational.SynPqxdh.Bug10Accept
import BugInjection.Proofs.Computational.SynPqxdh.Bug10Witness
import BugInjection.Proofs.Computational.SynPqxdh.Bug10Carve

/-!
# Computational Disproof of `Synthetic/Bug10` (`synthetic-pqxdh-kem-ss-omitted`)

Unconditionally proves `BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes`
(`0` `sorry`, standard axioms only) on the stock-linked AArch64 `libsignal-cli` mutant ELF for
`synthetic-pqxdh-kem-ss-omitted` (`Pqxdh::accept` omits the 32-byte ML-KEM-1024 shared secret from
`HandshakeKeys::derive`, deriving wrong root/chain/SPQR keys so Bob rejects Alice's clean
`PreKeySignalMessage` with exit `1`, whereas clean `libsignal` decrypts and exits `0`).

## Proof Structure
1. **Static ELF64 carving (`Bug10Carve`):** carves `mutantCliElfBytes` against `bug10Pl`, aliasing
   `Runtime → RustStd`, `Cli → MutantAtoms`, and `Protocol → MutantAtoms` overlapping atoms and
   projecting clean `CliHrmLoadedCtx`, `CliTryDecryptCodeCtx`, `ProtocolInitBobSessionCtx`, and
   mutated `bug10AcceptAtom`.
2. **Patched machine-code contracts (`Bug10Accept`, `SpqrRecvNoDecaps`):** plugs
   `bug10_pqxdh_accept_sym_ok` into clean `initialize_bob_session_sym_of_ctx_ok` at
   `kyberDecaps := fun _ _ => []` (definitionally matching `bug10BobEval`) and discharges
   `spqr::recv` excuse-free via `cli_spqr_recv_zeroChunk_pool_of_nonProtocol`.
3. **Whole-process execution (`MutantStartup` + `MainExec`):** drives
   `_start → __init_libc → .init_array → main → .fini_array → exit` on `bug10RecvInp` with
   vacuous `initiate_ok` (`initDom := False`).
4. **Pure separation (`Bug10Witness` + `RefuteHelpers`):** mutant exits `1` (MAC rejection) vs
   clean exit `0`, refuting `CliPqxdhElfCorrect` via Clause 4 (`recv` pre-key).
-/

@[expose] public section

set_option autoImplicit false

namespace BugInjection.Mutants.Synthetic.Bug10.DisproofComputational

open Arm64
open Arm64.Process (bytesOfString initFsState)
open AtomSep (
  AbiCallOk SepProp Entails VaGranularity emp stdoutStream stderrStream fsEntries
  false_elim pure_elim pure_intro pure_sepConj_elim_left pure_sepConj_intro_left
  sepExists_intro sepExists_elim sepConj_emp sepConj_mono sepConj_mono_left sepConj_mono_right
  sepConj_elim_left sepExists_sepConj_left
)
open AtomSep.Process (execveArgvPtr)
open VerifiedLibraries.MuslRust (builtin_tlsAtom)
open VerifiedLibraries.MuslRust.Pure (copyTlsTp8)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.RFC7748 (x25519Ref)
open CryptoVerification.BugInjection (
  mutantCliElfBytes mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes
  mutantCliBinTlsVaddr mutantCliBinTlsIdx
)
open CryptoVerification.LibsignalSpqrV1 (spqrV1Init)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open CryptoVerification.E2E (wirePrekey)
open CryptoVerification.SignalSession (
  Cmd Outcome OutcomeMatchesProcess cliProcessInputs fsView maxPlaintextBytes partyAddress
  realCrypto realPEParams realPqxdhPrims stdinCapBytes
)
open LibsignalBinary.Proofs.Runtime.StartupCli.Defs (transparentArgvPairs)
open LibsignalBinary.Proofs.Runtime.StartupCli.Top (transparent_argvPtr_tail_bound)
open LibsignalBinary.Proofs.Crypto.Curve25519.Top (Ed51Rep)
open LibsignalBinary.Proofs.Crypto.BundleSpec (
  cryptoFullLoadedCtx_curve25519 cryptoFullLoadedCtx_mlkem
)
open LibsignalBinary.Proofs.Crypto.Top (crypto_full_satisfies)
open LibsignalBinary.Proofs.Protocol.BundleLoadedCtx (protocolExtRoCtx_to_mergedRo)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (
  ProtocolExtSupplement publicKeyIsCanonicalAtom publicKeyIsCanonicalPure publicKeyIsCanonicalSpec
)
open LibsignalBinary.Proofs.Protocol.CoreVerify1 (public_key_is_canonical_sym_ok)
open LibsignalBinary.Proofs.Protocol.Pqxdh1a (pqxdhAcceptEval pqxdhBobEval)
open LibsignalBinary.Proofs.Protocol.Pqxdh3a (
  pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed pqxdhAcceptSubStack
)
open LibsignalBinary.Proofs.Protocol.Pqxdh4a (
  initBobPostAcceptPhysNeed initBobPostAcceptSlotsNeed initBobPostAcceptSubStack
)
open LibsignalBinary.Proofs.Protocol.Pqxdh4 (initialize_bob_session_sym_of_ctx_ok)
open LibsignalBinary.Proofs.Protocol.SessionBuild5a (sessionStateWithSenderChainStackNeed)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4d (abiCallOk_conseq)
open LibsignalBinary.Proofs.Protocol.CodecsProst (protocolProstPrimitives_ok)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5 (smNewStackNeed signal_message_new_valid_sym_ok)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP STDIN_CAP)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (parseCliAddress CliHwStorageInv)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliExtProtocol)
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
  cliStoresSpqrOps cli_add_phys_le cli_add_slots_le cli_dec_phys_le cli_dec_slots_le
  cli_otr_phys_le cli_otr_slots_le cli_phys_gib2_le cli_slots_gib2_le cli_stack_main_le
)
open LibsignalBinary.Proofs.Cli.LinkExtExtraProjections (
  cliRuntimeFmtPlacement_of_full nonProtocol_to_cliRuntimeFmt
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  cliPanicLocContracts_of_nonProtocol cliStartupPlacement_of_full
  cli_memcpy_uninit_of_nonProtocol cli_memset_uninit_of_nonProtocol
  nonProtocol_to_cliAll nonProtocol_to_core nonProtocol_to_cryptoFull
  nonProtocol_to_protocolExtRo nonProtocol_to_runtime nonProtocol_to_wire
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3 (
  cli_spqr_initial_state_b2a_bounded_of_nonProtocol cli_spqr_initial_state_of_nonProtocol
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrSend (
  cliProtocolExtCrypto_of_nonProtocol cliSpqrSendExtDeps_of_core
  cliSpqrSendPanicExtDeps_of_ckNext cli_ck_message_keys_of_ctx cli_ck_next_chain_key_of_ctx
  cli_mkg_generate_keys_of_ctx cli_sha256_compress_of_nonProtocol
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (
  mainCtx_to_loaded mainCtx_to_mCtx mainCtx_to_maxLogOff protocolExtWire_of_loaded
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (
  cliExtProtocol_of_ratchetCore cli_decode_varint_slow_of_nonProtocol
  cli_handshake_keys_derive_of_ctx cli_identity_key_decode_of_nonProtocol
  cli_identity_key_pair_try_from_of_nonProtocol cli_kem_pub_key_len_of_nonProtocol
  cli_mkg_generate_keys_of_ctx cli_pksm_try_from_of_ctx
  cli_pre_key_record_deserialize_of_nonProtocol
  cli_protocolExtWire_of_nonProtocol cli_protocol_addr_fmt_of_nonProtocol
  cli_public_key_eq_of_nonProtocol cli_public_key_serialize_of_nonProtocol
  cli_ratchet_consume_mk_of_ctxs cli_ratchet_find_recv_ck_of_ctx
  cli_root_key_create_chain_of_ctx cli_service_id_parse_of_nonProtocol
  cli_session_record_deserialize_of_nonProtocol cli_session_record_serialize_of_nonProtocol
  cli_set_session_state_of_ctx cli_signal_msg_try_from_of_ctx cli_signal_msg_verify_mac_of_ctx
)
open BugInjection.Proofs.Computational.Tier1b.MutantStartup (
  MutantCliStartupPlacement cliAllLoadedCtx_to_mutantStartupCli cli_mutant_runsTo_of_main_gib2
)
open BugInjection.Proofs.Computational.SynPqxdh.RefuteHelpers (
  binaryRefinementRefuted_of_recv_prekey_ne
)
open BugInjection.Proofs.Computational.SynPqxdh.CommonWitness (
  synStB0 synStB0_in_domain synX
)
open BugInjection.Proofs.Computational.SynPqxdh.SpqrZeroChunk (synPqMsg0)
open BugInjection.Proofs.Computational.SynPqxdh.SpqrRecvNoDecaps (
  cli_spqr_recv_zeroChunk_pool_of_nonProtocol spqr_recv_zeroChunk_not_panic
)
open BugInjection.Proofs.Computational.SynPqxdh.AcceptDefs (
  bug10AcceptEval bug10AcceptPre bug10BobEval
)
open BugInjection.Proofs.Computational.SynPqxdh.Bug10Accept (bug10_pqxdh_accept_sym_ok)
open BugInjection.Proofs.Computational.SynPqxdh.Bug10Witness (
  bug10Hops bug10HrmStack bug10ProtocolOps bug10RecvInp bug10RecvInp_argv bug10_recv_exec
  synCleanMsg synCleanMsg_bytes_le_cap synCleanMsg_inner_lt synRc
)
open BugInjection.Proofs.Computational.SynPqxdh.Bug10Carve (
  bug10FullPlacement bug10LoadedCtx bug10Pl bug10TlsLayout bug10WritableInit
  bug10_carve_static bug10_ckMsgKeys_ok bug10_ckNext_ok bug10_cliHrm_loaded_ok
  bug10_cliStoresDirPut_ok bug10_cliTryDecrypt_loaded_ok bug10_codecs_ok bug10_consumeMk_ok
  bug10_derive_ok bug10_edwardsTorsionFree_ok bug10_findRecvChain_ok bug10_initBobSession_ok
  bug10_mkgGen_ok bug10_mutantAccept_loaded_ok bug10_nonProtocol_loaded_ok bug10_parse_ok
  bug10_pqxdhCanon_ok bug10_protocolCodecsCore_ok bug10_protocolCoreSubCtxs_ok
  bug10_protocolSession_ok bug10_ratchetPanicLoc_ok
  bug10_ro362_loaded_ok bug10_rootKeyCreateChain_ok bug10_sessionSerialize_ok
  bug10_setSessionState_ok bug10_writable_ok
)

-- Guard against building against any image or ELF other than `synthetic-pqxdh-kem-ss-omitted`.
#guard CryptoVerification.BugInjection.mutant == "synthetic-pqxdh-kem-ss-omitted"
#guard CryptoVerification.BugInjection.sessionCodeSha256 !=
  CryptoVerification.BugInjection.cleanCodeSha256
#guard CryptoVerification.BugInjection.mutantCliElfSha256 !=
  CryptoVerification.BugInjection.cleanCliElfSha256

private theorem list_getElem_congr {α : Type} {l1 l2 : List α} (h : l1 = l2) (k : Nat)
    (hk1 : k < l1.length) (hk2 : k < l2.length) : l1[k] = l2[k] := by
  subst h; rfl

private theorem pqxdhAcceptEval_nil_eq_bug10
    (F : CryptoGames.LibsignalSession.ShaCompress)
    (kd : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (oSk oSpk tIk tEk kSec ctBs oOpk) :
    pqxdhAcceptEval F (fun _ _ => []) oSk oSpk tIk tEk kSec ctBs oOpk =
      bug10AcceptEval F kd oSk oSpk tIk tEk kSec ctBs oOpk := by
  unfold pqxdhAcceptEval bug10AcceptEval
  by_cases h0 : (!publicKeyIsCanonicalPure tEk) = true <;> simp only [h0, ↓reduceIte]
  by_cases h1 : ((x25519Ref oSpk.privateKey.bytes tIk.publicKey.bytes).toList ==
      List.replicate 32 0#8) = true <;> simp only [h1, ↓reduceIte]
  by_cases h2 : ((x25519Ref oSk.bytes tEk.bytes).toList ==
      List.replicate 32 0#8) = true <;> simp only [h2, ↓reduceIte]
  by_cases h3 : ((x25519Ref oSpk.privateKey.bytes tEk.bytes).toList ==
      List.replicate 32 0#8) = true <;> simp only [h3, ↓reduceIte]
  cases oOpk with
  | none =>
    cases ctBs with
    | nil => rfl
    | cons b0 rest => simp only [List.append_nil]
  | some opk =>
    by_cases h4 : ((x25519Ref opk.privateKey.bytes tEk.bytes).toList ==
        List.replicate 32 0#8) = true
    · simp only [h4, ↓reduceIte]
    · simp only [h4, Bool.false_eq_true, ↓reduceIte]
      cases ctBs with
      | nil => rfl
      | cons b0 rest => simp only [List.append_nil]

private theorem pqxdhBobEval_nil_eq_bug10
    (F : CryptoGames.LibsignalSession.ShaCompress)
    (kd : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (spqr : Bool → List (BitVec 8) → List (BitVec 8)) :
    pqxdhBobEval F (fun _ _ => []) spqr = bug10BobEval F kd spqr := by
  funext oIk oSk oSpk tIk tEk kPub kSec ctBs oOpk selfS rKp
  unfold pqxdhBobEval bug10BobEval
  rw [pqxdhAcceptEval_nil_eq_bug10 F kd]
  cases bug10AcceptEval F kd oSk oSpk tIk tEk kSec ctBs oOpk <;> rfl

private theorem bug10_pqxdhCanon_pl :
    LibsignalBinary.Proofs.Protocol.Placement.ProtocolPqxdhCanonPlacement bug10Pl := {}

set_option maxRecDepth 4096 in
private theorem bug10_edwardsTf_pl :
    LibsignalBinary.Proofs.Crypto.Curve25519.Edwards.EdwardsTorsionFreePlacement bug10Pl := {}

/-- **The computational disproof**: unconditionally refutes `CliPqxdhElfCorrect`
(`BinaryRefinementRefuted`) on `Synthetic/Bug10`'s stock-linked mutant ELF. -/
theorem disproof : BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes := by
  obtain ⟨elf, hparse, hwf, hentry, hphdr, hphent, hphnum, hbrk⟩ := bug10_parse_ok
  let cmd : Cmd := .recv (partyAddress .A)
  let stdinBs : List (BitVec 8) := wirePrekey :: synCleanMsg.bytes
  let coinsBs : List (BitVec 8) := keyToBytes32 synRc
  let fs0 := initFsState (cliProcessInputs bug10RecvInp)
  let oBug : Outcome := cliExecEval (cliRunEval bug10Hops) cmd fs0 coinsBs stdinBs
  obtain ⟨hpre_exec, hne_out⟩ := bug10_recv_exec
  have hpair := validAddressPair_partyAddress
  have hvA := validCliAddress_of_pair hpair .A
  obtain ⟨hascii, hfit, hparse_addr⟩ := pqCmd_argv_valid_for hvA cmd (Or.inr (Or.inr rfl))
  have hascii_inp : ∀ a ∈ bug10RecvInp.argv, CryptoVerification.SignalSession.PrintableAsciiArg a := by
    rw [bug10RecvInp_argv]; exact hascii
  have hfit_inp : CryptoVerification.SignalSession.ArgvFitsInitialStack bug10RecvInp.argv := by
    rw [bug10RecvInp_argv]; exact hfit
  have hdomFor := pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr synStB0_in_domain
  have hdirs : ∀ d ∈ bug10RecvInp.dirs, CryptoVerification.SignalSession.LoadablePath d :=
    pqInputs_dirs_loadable realPEParams synStB0 cmd [] coinsBs stdinBs (by intro _ h; cases h)
  have hfiles : ∀ f ∈ bug10RecvInp.files,
      LibsignalBinary.Proofs.SignalSession.Cli.Parity.LoadableFile f := by
    have hEq := pqRecvInputsFor_partyAddress realPEParams synStB0 stdinBs synRc
    change ∀ f ∈ (CryptoVerification.SignalSession.pqRecvInputs realPEParams synStB0
      stdinBs synRc).files, _
    rw [← hEq]
    exact pqInputsFor_files_loadable hpair hdomFor cmd (by intro _ h; cases h)
      (by simp [keyToBytes32]) stdinBs
  have hcoins_ent : fs0.entries
      (Arm64.normalizePath (AtomSep.cStringOfBytes coinsPathBytes)) = some (.file coinsBs) := by
    have hEq := pqRecvInputsFor_partyAddress realPEParams synStB0 stdinBs synRc
    dsimp only [fs0, bug10RecvInp]
    rw [← hEq]
    exact pqInputsFor_coins_entry realPEParams hpair synStB0 cmd (by intro _ h; cases h)
      coinsBs stdinBs
  let rName := bytesOfString (partyAddress .A).name
  let rDev := BitVec.ofNat 8 (partyAddress .A).device
  let v : LibsignalBinary.Proofs.Cli.MainExec.ValidCliArgv := .recv (partyAddress .A).text
  have hparse_v : parseCliAddress uuidTryParse v.addrBytes = some (rName, rDev) := hparse_addr
  let t : List (BitVec 8) × (FsPath → Option FsEntry) × Bool :=
    match cliRunEval bug10Hops fs0.entries (.recv rName rDev) {} stdinBs coinsBs with
    | .panic => ([], fs0.entries, true)
    | .err => ([], fs0.entries, false)
    | .ok (st', out) => (out, commitStoresEntries fs0.entries st', false)
  let hplStart := cliStartupPlacement_of_full bug10FullPlacement
  let hplFmt := cliRuntimeFmtPlacement_of_full bug10FullPlacement
  let hplMut : MutantCliStartupPlacement bug10Pl 0x241ad0#64 :=
    { startup := bug10FullPlacement.startup, mallocng := bug10FullPlacement.mallocng,
      cliAll := hplStart.cliAll, entry_eq := bug10FullPlacement.entry_eq,
      entry_ge_mmap_min := bug10FullPlacement.entry_ge_mmap_min,
      reg_frame_zero := bug10FullPlacement.reg_frame_zero,
      cxa_fin_zero := bug10FullPlacement.cxa_fin_zero,
      dereg_frame_zero := bug10FullPlacement.dereg_frame_zero,
      init_arr0 := bug10FullPlacement.init_arr0, init_arr1 := bug10FullPlacement.init_arr1,
      init_arr2 := bug10FullPlacement.init_arr2, fini_arr0 := bug10FullPlacement.fini_arr0,
      sym_errno := hplStart.sym_errno, sym_getauxval := hplStart.sym_getauxval,
      ven_getauxval_errno := hplStart.ven_getauxval_errno, sym_memset := hplStart.sym_memset }
  have hrt := LibsignalBinary.Proofs.Runtime.Top.runtime_satisfies bug10FullPlacement.runtime
  have hwire := LibsignalBinary.Proofs.Wire.Top.wire_satisfies bug10FullPlacement.wire
  have hfmt_load : bug10LoadedCtx ⊢ LibsignalBinary.Proofs.Cli.LinkExtProtocol1.CliRuntimeFmtCtx bug10Pl :=
    nonProtocol_to_cliRuntimeFmt bug10_nonProtocol_loaded_ok
  have hrun_res := cli_mutant_runsTo_of_main_gib2 (elf := elf) (i := bug10RecvInp) (o := oBug)
    (finalOut := t.1) (finalEntries := t.2.1) hplMut bug10TlsLayout hwf hentry hphdr hphent hphnum
    hbrk hascii_inp hfit_inp hdirs hfiles (fun _ hl => bug10_carve_static hparse hl)
    (nonProtocol_to_core bug10_nonProtocol_loaded_ok)
    (Entails.trans (nonProtocol_to_cliAll bug10_nonProtocol_loaded_ok) cliAllLoadedCtx_to_mutantStartupCli)
    bug10_writable_ok
    fun s0 hload γ lseFlag featWord _hnz => ?_
  · exact binaryRefinementRefuted_of_recv_prekey_ne hparse synX synStB0 synStB0_in_domain
      synCleanMsg synRc synCleanMsg_bytes_le_cap synCleanMsg_inner_lt
      (fun _ _ h => by cases h) hrun_res.2 hne_out
  · let Q0 : Outcome → Prop := (· = oBug)
    let onExit := fun out => ∃ o, Q0 o ∧ OutcomeMatchesProcess o out
    let tp := copyTlsTp8 (bug10Pl.atomAddr builtin_tlsAtom.id)
    let m := cliMkMallocngGib2 hplStart s0.sp bug10RecvInp Q0 0x200040#64 9 γ
    let mainCtx := CliMainStartupCtx m (bug10LoadedCtx ∗ emp) s0.sp bug10RecvInp
      0x200040#64 0x241ad0#64 tp 9 lseFlag featWord
    let abortEnv := CliAbortEnv bug10Pl tp mutantCliBinPtTlsInitBytes
    let abortTidEnv := CliAbortTidEnv bug10Pl Q0 tp mutantCliBinPtTlsInitBytes
    have hload_proj : mainCtx ⊢ bug10LoadedCtx := by
      dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
    have hnp : mainCtx ⊢ LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv.CliNonProtocolLoaded
        bug10Pl 0x200040#64 mutantCliBinTlsVaddr mutantCliBinPhdrBytes
        mutantCliBinPtTlsInitBytes :=
      Entails.trans hload_proj bug10_nonProtocol_loaded_ok
    have hcli_ctx : mainCtx ⊢ LibsignalBinary.Proofs.LinkBase.CliAllLoadedCtx bug10Pl :=
      nonProtocol_to_cliAll hnp
    have hm_ctx : mainCtx ⊢ m.Ctx := mainCtx_to_mCtx
    have hlse : mainCtx ⊢ AtomSep.ptsToU8 (bug10Pl.symAddr "__aarch64_have_lse_atomics")
        .discarded lseFlag := by
      dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
    have hms : m.mallocStackNeed = 4880 := rfl
    have hrs : m.reallocStackNeed = 4960 := rfl
    have hfs : m.freeStackNeed = 1680 := rfl
    have hwire_ext := protocolExtWire_of_loaded hrt (nonProtocol_to_runtime hnp) hwire
      (nonProtocol_to_wire hnp) m hm_ctx (by rw [hrs]; decide)
    have hprost := protocolProstPrimitives_ok m bug10FullPlacement.protocolFull.core
      (mainCtx_to_loaded bug10_protocolCoreSubCtxs_ok.codecsCore)
      (mainCtx_to_loaded bug10_protocolCoreSubCtxs_ok.allocDrop)
      (nonProtocol_to_runtime hnp) hm_ctx hwire_ext
      (cli_decode_varint_slow_of_nonProtocol (ExtraCtx := emp) hplStart hrt hwire
        bug10_nonProtocol_loaded_ok bug10_protocolCoreSubCtxs_ok.core)
    have hcrypto_ext := cliProtocolExtCrypto_of_nonProtocol bug10FullPlacement bug10RecvInp Q0
      s0.sp γ hnp hm_ctx
    have cf := crypto_full_satisfies bug10FullPlacement.cryptoFull
    have hcfull := nonProtocol_to_cryptoFull hnp
    have hsupp_ext : ProtocolExtSupplement
        onExit bug10Pl mainCtx CryptoGames.MLKEM.kyber1024Decaps :=
      { subtle_black_box_dalek_ok :=
          AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
            (cf.curve25519.subtle_black_box_u8_ok
              (Entails.trans hcfull (cryptoFullLoadedCtx_curve25519 bug10Pl)))
        subtle_black_box_hpke_ok :=
          AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
            (hwire.subtle_black_box_u8_ok (nonProtocol_to_wire hnp))
        kyber_decaps_term_ok := fun dkPtr ctPtr sretPtr dqDk dqCt dk ct =>
          AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
            (cf.mlkem.kyber1024_decaps_term_ok
              (Entails.trans hcfull (cryptoFullLoadedCtx_mlkem bug10Pl))
              65536 dkPtr ctPtr sretPtr dqDk dqCt dk ct (by decide : 36096 ≤ 65536)) }
    have hcanon : ∀ pkPtr dq pk,
        AbiCallOk onExit (bug10Pl.atomAddr publicKeyIsCanonicalAtom.id) mainCtx
          (publicKeyIsCanonicalSpec pkPtr dq pk) :=
      fun pkPtr dq pk => bug10_pqxdhCanon_pl.sym_22 ▸
        public_key_is_canonical_sym_ok (Rep := Ed51Rep) pkPtr dq pk
          bug10FullPlacement.protocolFull.core bug10_pqxdhCanon_pl
          (mainCtx_to_loaded bug10_pqxdhCanon_ok)
          hcrypto_ext.mont_to_ed_ok
          (fun ptPtr dqPt pt Pt => hcrypto_ext.ed_torsion_free_ok ptPtr dqPt pt Pt
            bug10_edwardsTf_pl (mainCtx_to_loaded bug10_edwardsTorsionFree_ok))
    have hspqr_proto : LibsignalBinary.Proofs.Protocol.DefsSpecsWire.ProtocolExtSpqr
        onExit bug10Pl mainCtx m cliSpqrInitB2A :=
      ⟨cli_decode_varint_slow_of_nonProtocol (ExtraCtx := emp) hplStart hrt hwire
          bug10_nonProtocol_loaded_ok bug10_protocolCoreSubCtxs_ok.core,
        cli_spqr_initial_state_b2a_bounded_of_nonProtocol bug10FullPlacement hrt bug10RecvInp Q0
          s0.sp γ hnp mainCtx_to_maxLogOff hm_ctx 1572864 384 (by decide) (by decide)⟩
    have hproto : CliExtProtocol onExit bug10Pl mainCtx m realCrypto.F realPqxdhPrims.K
        bug10ProtocolOps (CliAbortPre abortTidEnv) :=
      cliExtProtocol_of_ratchetCore (ExtraCtx := emp) (allowExcuse := False)
        (allowVerifyMac := True)
        (spqrRecvTerm := fun s ms =>
          ms = synPqMsg0 ∧ ∃ pqr0, s = spqrV1Init realCrypto.F realPqxdhPrims.K .b2a pqr0)
        (allowSetSessionState := True) (allowAllocFormat := True) (allowConsumeMk := True)
        (dhRatchetEvict := true) (tryDecryptPred := cliProtocolOps.tryDecryptPred)
        (bobPre := bug10AcceptPre) (bobEval := bug10ProtocolOps.bobEval)
        (consumeMk := ⟨cliProtocolOps.consumeMkEval, cliProtocolOps.consumeMk_seed_len_lt⟩)
        (consumeMkDom := cliProtocolOps.consumeMkDom)
        (verifyMacEval := cliProtocolOps.verifyMacEval)
        (deriveKeys := cliProtocolOps.deriveKeys)
        (commitSpqrState := true)
        (signalMsgTryFromDom := cliProtocolOps.signalMsgTryFromDom)
        (signalMsgTryFromEval := cliProtocolOps.signalMsgTryFromEval)
        (signalMsgTryFrom_ser_len := cliProtocolOps.signalMsgTryFrom_ser_len)
        (allowPksmTryFrom := True) (allowSetUnack := True)
        hplStart hplFmt hrt hwire rfl bug10_nonProtocol_loaded_ok bug10_protocolCoreSubCtxs_ok
        (fun _ => hfmt_load) (fun h => False.elim h)
        (fun sretPtr slicePtr dq bs pa sa _ =>
          cli_signal_msg_try_from_of_ctx (ExtraCtx := emp) hplStart hrt hwire
            bug10_nonProtocol_loaded_ok bug10_protocolCoreSubCtxs_ok
            bug10_protocolCodecsCore_ok sretPtr slicePtr dq bs pa sa)
        (fun _ => cli_pksm_try_from_of_ctx (ExtraCtx := emp) hplStart hrt hwire
          bug10_nonProtocol_loaded_ok bug10_protocolCoreSubCtxs_ok
          bug10_protocolCodecsCore_ok)
        (fun _ => bug10_protocolSession_ok)
        (fun _ => cli_set_session_state_of_ctx (ExtraCtx := emp) hplStart
          bug10_nonProtocol_loaded_ok bug10_protocolCoreSubCtxs_ok bug10_setSessionState_ok)
        (fun _ => cli_signal_msg_verify_mac_of_ctx (ExtraCtx := emp) hplStart hrt hwire
          bug10_nonProtocol_loaded_ok bug10_protocolCoreSubCtxs_ok bug10_codecs_ok)
        (cli_handshake_keys_derive_of_ctx (ExtraCtx := emp) hplStart
          bug10_nonProtocol_loaded_ok bug10_protocolCoreSubCtxs_ok bug10_derive_ok)
        (fun sretPtr pPtr ctBoxPtr rKpPtr dqP dqCt dqRkp oIk oSk oSpk tIk tEk kPub kSec ctBs oOpk
            selfS rKp pa sa => by
          by_cases hpre : bug10AcceptPre oIk oSk oSpk tIk tEk ctBs oOpk
          · have hbob_eq := pqxdhBobEval_nil_eq_bug10 realCrypto.F
              CryptoGames.MLKEM.kyber1024Decaps cliSpqrInitB2A
            have h1 := initialize_bob_session_sym_of_ctx_ok realCrypto.F (fun _ _ => [])
              cliSpqrInitB2A m sretPtr pPtr ctBoxPtr rKpPtr dqP dqCt dqRkp oIk oSk oSpk tIk tEk
              kPub kSec ctBs oOpk selfS rKp pa sa cliProtocolOps.callPhys cliProtocolOps.callSlots
              cliProtocolOps.callStack pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed
              (4944 + pqxdhAcceptSubStack m) bug10FullPlacement.protocolFull.core hrt
              (mainCtx_to_loaded bug10_protocolCoreSubCtxs_ok.core)
              (mainCtx_to_loaded bug10_protocolCoreSubCtxs_ok.session)
              (mainCtx_to_loaded bug10_initBobSession_ok)
              (mainCtx_to_loaded bug10_protocolCoreSubCtxs_ok.allocDrop)
              (nonProtocol_to_runtime hnp) hm_ctx hspqr_proto
              (fun sretAccPtr =>
                abiCallOk_conseq
                  (bug10_pqxdh_accept_sym_ok realCrypto.F CryptoGames.MLKEM.kyber1024Decaps m
                    sretAccPtr pPtr ctBoxPtr dqP dqCt oIk oSk oSpk tIk tEk kPub kSec ctBs oOpk selfS
                    pa sa pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed (4944 + pqxdhAcceptSubStack m)
                    (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
                    bug10FullPlacement.protocolFull.core bug10_pqxdhCanon_pl (by decide)
                    (mainCtx_to_loaded bug10_mutantAccept_loaded_ok)
                    (mainCtx_to_loaded bug10_ro362_loaded_ok)
                    (by decide) (by decide) (by decide) (fun _ => rfl)
                    hcrypto_ext hsupp_ext
                    (mainCtx_to_loaded bug10_protocolCoreSubCtxs_ok.core)
                    (mainCtx_to_loaded bug10_protocolCoreSubCtxs_ok.crypto)
                    (protocolExtRoCtx_to_mergedRo (nonProtocol_to_protocolExtRo hnp))
                    (nonProtocol_to_runtime hnp) hm_ctx
                    (cli_memset_uninit_of_nonProtocol bug10FullPlacement hnp) hcanon)
                  (Nat.le_refl _)
                  (fun _ => sepConj_mono_left _ (pure_elim fun
                    ⟨h1, h2, h3, h4, h5, h6, h7⟩ =>
                    pure_intro ⟨h1, h2, h3, h4, hpre, h5, h6, h7⟩))
                  (fun _ _ => by
                    dsimp only [BugInjection.Proofs.Computational.SynPqxdh.AcceptDefs.pqxdhAcceptSpecWith,
                      LibsignalBinary.Proofs.Protocol.Pqxdh2.pqxdhAcceptSpec]
                    rw [pqxdhAcceptEval_nil_eq_bug10 realCrypto.F CryptoGames.MLKEM.kyber1024Decaps]
                    exact Entails.rfl))
              (by dsimp only [cliProtocolOps, pqxdhAcceptPhysNeed, initBobPostAcceptPhysNeed]; decide)
              (by dsimp only [cliProtocolOps, pqxdhAcceptSlotsNeed, initBobPostAcceptSlotsNeed]; decide)
              (by dsimp only [cliProtocolOps, pqxdhAcceptSubStack, initBobPostAcceptSubStack,
                    sessionStateWithSenderChainStackNeed]; rw [hms, hrs, hfs]; decide)
              bug10AcceptPre
            dsimp only [bug10ProtocolOps]
            rw [← hbob_eq]
            exact h1
          · exact LibsignalBinary.Proofs.Cli.Stores1.abiCallOk_of_pre_false fun _ =>
              (sepConj_elim_left _ _).trans
                (pure_elim fun ⟨_, _, _, _, _, _, hp, _, _⟩ => pure_intro (hpre hp)))
        (fun h => False.elim h)
        (cli_root_key_create_chain_of_ctx (ExtraCtx := emp) hplStart hrt hwire
          bug10_nonProtocol_loaded_ok bug10_protocolCoreSubCtxs_ok bug10_rootKeyCreateChain_ok)
        (fun _ => cli_mkg_generate_keys_of_ctx (ExtraCtx := emp) hplStart
          bug10_nonProtocol_loaded_ok bug10_protocolCoreSubCtxs_ok bug10_mkgGen_ok)
        (cli_ratchet_find_recv_ck_of_ctx (ExtraCtx := emp) hplStart hwire
          bug10_nonProtocol_loaded_ok bug10_protocolCoreSubCtxs_ok bug10_findRecvChain_ok)
        (fun _ => cli_ratchet_consume_mk_of_ctxs (ExtraCtx := emp) hplStart hrt hwire
          bug10TlsLayout rfl bug10_nonProtocol_loaded_ok bug10_protocolCoreSubCtxs_ok
          bug10_findRecvChain_ok bug10_consumeMk_ok bug10_ratchetPanicLoc_ok)
        (fun pP aP sP dqP dqK params ePre pa sa =>
          cli_spqr_initial_state_of_nonProtocol bug10FullPlacement hrt
            bug10RecvInp Q0 s0.sp γ hnp mainCtx_to_maxLogOff hm_ctx
            pP aP sP dqP dqK params ePre pa sa)
        (fun stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa =>
          cli_spqr_recv_zeroChunk_pool_of_nonProtocol bug10FullPlacement hrt hplFmt
            bug10RecvInp Q0 s0.sp γ lseFlag hnp (mainCtx_to_loaded hfmt_load) hlse
            mainCtx_to_maxLogOff hm_ctx stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa)
        (fun h => False.elim h)
    let ext : CliExternalSubsystemDeps onExit bug10Pl mainCtx m realCrypto.F realPqxdhPrims.K
        bug10ProtocolOps cliStoresSpqrOps cliSpqrSendBudgets cliSessCodecPhys cliSessCodecSlots
        cliKeyCodecPhys cliKeyCodecSlots cliCallocStack cliHookStack (CliAbortPre abortTidEnv) :=
      { runtime := hrt
        runtimeCtx := nonProtocol_to_runtime hnp
        wire := hwire
        wireCtx := nonProtocol_to_wire hnp
        protocolWire := cli_protocolExtWire_of_nonProtocol (ExtraCtx := emp) hplStart hrt hwire
          bug10_nonProtocol_loaded_ok bug10_protocolCoreSubCtxs_ok.core
        protocol := hproto
        spqrSend := cliSpqrSendExtDeps_of_core bug10FullPlacement hrt bug10RecvInp Q0
          s0.sp γ lseFlag hnp hlse mainCtx_to_maxLogOff hm_ctx
          (fun _ => cli_ck_message_keys_of_ctx bug10FullPlacement bug10RecvInp Q0 s0.sp γ hnp
            (mainCtx_to_loaded bug10_protocolCoreSubCtxs_ok.crypto)
            (mainCtx_to_loaded bug10_ckMsgKeys_ok) hm_ctx)
          (fun _ => cli_mkg_generate_keys_of_ctx bug10FullPlacement bug10RecvInp Q0 s0.sp γ hnp
            (mainCtx_to_loaded bug10_protocolCoreSubCtxs_ok.crypto)
            (mainCtx_to_loaded bug10_mkgGen_ok) hm_ctx)
          (fun _ => cli_ck_next_chain_key_of_ctx bug10FullPlacement bug10RecvInp Q0 s0.sp γ hnp
            (mainCtx_to_loaded bug10_protocolCoreSubCtxs_ok.crypto)
            (mainCtx_to_loaded bug10_ckNext_ok) hm_ctx)
          (fun _ macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr
              pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey addrOwn serializedAddrs
              srk counter prevCounter ct pqMsg localIk remoteIk pa sa haddr =>
            abiCallOk_conseq
              (signal_message_new_valid_sym_ok realCrypto.F m hwire_ext hprost
                macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr
                sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey addrOwn serializedAddrs srk
                counter prevCounter ct pqMsg localIk remoteIk pa sa haddr
                bug10FullPlacement.protocolFull.core hrt
                (mainCtx_to_loaded bug10_protocolCoreSubCtxs_ok.core)
                (mainCtx_to_loaded bug10_protocolCoreSubCtxs_ok.crypto)
                (mainCtx_to_loaded bug10_codecs_ok) (nonProtocol_to_runtime hnp) hm_ctx
                (cli_sha256_compress_of_nonProtocol bug10FullPlacement bug10RecvInp Q0 s0.sp γ hnp hm_ctx)
                (cli_memcpy_uninit_of_nonProtocol bug10FullPlacement hnp)
                (cli_memset_uninit_of_nonProtocol bug10FullPlacement hnp))
              (show smNewStackNeed m ≤ cliSpqrSendBudgets.signalMsgNewStack by
                dsimp only [smNewStackNeed, cliSpqrSendBudgets]; rw [hms, hfs]; decide)
              (fun _ => Entails.rfl) (fun _ _ => Entails.rfl))
        spqrSendPanic := cliSpqrSendPanicExtDeps_of_ckNext bug10FullPlacement hrt
          bug10RecvInp Q0 s0.sp γ lseFlag hnp
          (fun _ => mainCtx_to_loaded bug10_protocolCoreSubCtxs_ok.crypto)
          (fun _ => mainCtx_to_loaded bug10_ckNext_ok) hlse hm_ctx
          (cliPanicLocContracts_of_nonProtocol bug10FullPlacement bug10TlsLayout
            bug10RecvInp Q0 s0.sp γ lseFlag featWord
            (Entails.trans (sepConj_elim_left _ _) bug10_nonProtocol_loaded_ok))
        decode_varint_slow_ok := cli_decode_varint_slow_of_nonProtocol (ExtraCtx := emp)
          hplStart hrt hwire bug10_nonProtocol_loaded_ok bug10_protocolCoreSubCtxs_ok.core
        kem_pub_key_len_ok := cli_kem_pub_key_len_of_nonProtocol (ExtraCtx := emp)
          hplStart hrt hwire bug10_nonProtocol_loaded_ok bug10_protocolCoreSubCtxs_ok.core
        service_id_parse_ok := cli_service_id_parse_of_nonProtocol (ExtraCtx := emp)
          hplStart hrt hwire bug10_nonProtocol_loaded_ok bug10_protocolCoreSubCtxs_ok.core
        protocol_addr_fmt_ok := cli_protocol_addr_fmt_of_nonProtocol (ExtraCtx := emp)
          hplStart hplFmt hrt bug10_nonProtocol_loaded_ok hfmt_load
          bug10_protocolCoreSubCtxs_ok.fmtPrimary
        identity_key_decode_ok := cli_identity_key_decode_of_nonProtocol (ExtraCtx := emp)
          hplStart bug10_protocolCoreSubCtxs_ok.core
        public_key_eq_ok := cli_public_key_eq_of_nonProtocol (ExtraCtx := emp)
          hplStart hwire bug10_nonProtocol_loaded_ok bug10_protocolCoreSubCtxs_ok.core
        public_key_serialize_ok := cli_public_key_serialize_of_nonProtocol (ExtraCtx := emp)
          hplStart hrt bug10_nonProtocol_loaded_ok bug10_protocolCoreSubCtxs_ok.core
        identity_key_pair_try_from_ok := cli_identity_key_pair_try_from_of_nonProtocol
          (ExtraCtx := emp) hplStart hrt hwire bug10_nonProtocol_loaded_ok
          bug10_protocolCoreSubCtxs_ok
        session_record_deserialize_ok := cli_session_record_deserialize_of_nonProtocol
          (ExtraCtx := emp) hplStart hrt hwire bug10_nonProtocol_loaded_ok
          bug10_protocolCoreSubCtxs_ok
        session_record_serialize_ok := cli_session_record_serialize_of_nonProtocol
          (ExtraCtx := emp) hplStart hrt hwire bug10_nonProtocol_loaded_ok
          bug10_protocolCoreSubCtxs_ok bug10_sessionSerialize_ok
        pre_key_record_deserialize_ok := cli_pre_key_record_deserialize_of_nonProtocol
          (ExtraCtx := emp) hplStart hrt hwire bug10_nonProtocol_loaded_ok
          bug10_protocolCoreSubCtxs_ok
        spqr_recv_panic := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpan hterm _ _ =>
          False.elim (spqr_recv_zeroChunk_not_panic hterm hpan) }
    have hpExt := mkCliParseExtDeps hplStart.cliAll hcli_ctx hm_ctx ext
    have hsExt := mkCliStoresExtDeps hplStart.cliAll hcli_ctx hm_ctx ext
    have hs := mkCliExtStoresSpqr hplStart.cliAll bug10FullPlacement.cliStoresSyms hcli_ctx
      (Entails.trans hload_proj bug10_cliStoresDirPut_ok) hm_ctx
      bug10FullPlacement.protocolFull.log_align cli_dec_phys_le cli_dec_slots_le
      cli_add_phys_le cli_add_slots_le ext
    have hleaf := LibsignalBinary.Proofs.Cli.Stores1.cliMainRunLeafDeps_mk
      hplStart.cliAll.parse (cliAllLoadedCtx_to_parse hcli_ctx) hpExt
      hplStart.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx) hsExt
      fun s dP nP dqD dqN d n pa sa =>
        LibsignalBinary.Proofs.Cli.Parse.path_stores_ok m s dP nP dqD dqN d n pa sa
          hplStart.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx) ext.runtimeCtx hm_ctx
    obtain ⟨_, hstk_dec, hstk_rt⟩ := hrmStack_bounds m bug10ProtocolOps cliStoresSpqrOps
    have hhrm_ctx : mainCtx ⊢ LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliHrmLoadedCtx bug10Pl :=
      Entails.trans hload_proj bug10_cliHrm_loaded_ok
    have htry_ctx : mainCtx ⊢ LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliTryDecryptCodeCtx bug10Pl :=
      Entails.trans hload_proj bug10_cliTryDecrypt_loaded_ok
    have hpool_hs : LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a.HandshakeSmallPool
        onExit bug10Pl mainCtx m :=
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a.handshakeSmallPool_withFrame
        (LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a.handshakeSmallPool_of_mkMallocngIface
          bug10FullPlacement.mallocng _ _ _ _ _ 0#8 γ hplStart.cliAll.hrm hwire
          hhrm_ctx (nonProtocol_to_wire hnp) ext.runtimeCtx hm_ctx)
        (cliShaHwStorageInv bug10Pl) hplStart.cliAll.hrm hwire
        (nonProtocol_to_wire hnp) ext.runtimeCtx
    have hpool_rt : LibsignalBinary.Proofs.Cli.Ratchet.RatchetSmallPool onExit bug10Pl mainCtx m :=
      LibsignalBinary.Proofs.Cli.Ratchet.ratchetSmallPool_withFrame
        (LibsignalBinary.Proofs.Cli.Ratchet.ratchetSmallPool_of_mkMallocngIface
          bug10FullPlacement.mallocng _ _ _ _ _ 0#8 γ hplStart.cliAll.hrm
          hhrm_ctx ext.runtimeCtx hm_ctx)
        (cliShaHwStorageInv bug10Pl)
    have hdec_pk := fun sr cp rp lp sp ip op skp kp np dct dr dl dsk df dt dsp
        ent pm ia rn rd ln ld c1 c2 c3 c4 c5 c6 c7 tp pa sa =>
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey.handshake_decrypt_prekey_ok m hpool_hs
        realCrypto.F realPqxdhPrims.K bug10ProtocolOps cliStoresSpqrOps bug10Hops
        (CliAbortRunEnv abortTidEnv) sr cp rp lp sp ip op skp kp np dct dr dl dsk df dt dsp
        ent pm ia rn rd ln ld c1 c2 c3 c4 c5 c6 c7 tp pa sa
        hplStart.cliAll.hrm bug10FullPlacement.ndef_memcpy hhrm_ctx htry_ctx hm_ctx
        ext.protocol hs rfl rfl (Nat.le_max_left _ _) (Nat.le_max_left _ _) hstk_dec
        ⟨emp, by rw [sepConj_emp]; exact cliAbortRunEnv_with_fsEntries abortTidEnv ent⟩
    have hrt_c := LibsignalBinary.Proofs.Cli.Ratchet.cliRatchetContracts_ok m hpool_rt
      realCrypto.F realPqxdhPrims.K bug10ProtocolOps cliStoresSpqrOps bug10Hops
      (CliAbortRunEnv abortTidEnv) hplStart.cliAll.hrm bug10FullPlacement.ndef_memcpy
      hhrm_ctx htry_ctx hm_ctx ext.protocol hs
      (cliAbortRunEnv_with_fsEntries abortTidEnv) rfl rfl rfl rfl
      (fun _ => Nat.le_max_right _ _) (fun _ => Nat.le_max_right _ _) hstk_rt
    have hrm : CliHrmContracts onExit bug10Pl mainCtx m bug10Hops (CliAbortRunEnv abortTidEnv) :=
      ⟨fun sr rp lp sp ip bp np dr dl db df dt dsp ent rn rd ln ld c1 c2 c3 bdl tp pa sa =>
        LibsignalBinary.Proofs.Cli.Stores1.abiCallOk_of_pre_false fun _ =>
          (sepConj_elim_left _ _).trans
            (pure_elim fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hdom, _, _⟩ =>
              pure_intro hdom),
       hdec_pk, hrt_c.encrypt_ok, hrt_c.decrypt_signal_ok⟩
    have hmain_deps : MainCalleeDeps onExit bug10Pl mainCtx m
        (LibsignalBinary.Proofs.Cli.MainExec.BoundedRunDom (cliRunDom bug10Hops))
        (cliRunEval bug10Hops) (cliRunPhys bug10ProtocolOps bug10Hops)
        (cliRunSlots bug10ProtocolOps bug10Hops) (cliRunStack m bug10ProtocolOps bug10Hops)
        (CliAbortRunEnv abortTidEnv) :=
      { placement := hplStart.cliAll, loadedCtx := hcli_ctx
        mainCode := Entails.trans (nonProtocol_to_core hnp)
          (by unfold LibsignalBinary.Proofs.LinkBase.LibsignalCliCoreLoaded
                LibsignalBinary.Proofs.Cli.Base.CliLoadedCtx; sep_cancel)
        runtime := hrt
        runtimeCtx := ext.runtimeCtx, mallocCtx := hm_ctx, address_ok := hleaf.cli_address_ok
        run_ok := fun sr cp sp ip np di df dt ent c st inp tp' pa sa =>
          LibsignalBinary.Proofs.Cli.MainRun.cli_run_ok m bug10ProtocolOps bug10Hops
            ext.protocol hleaf hrm hplStart.cliAll hcli_ctx ext.runtimeCtx hm_ctx
            sr cp sp ip np di df dt ent c st inp tp' pa sa }
    let pairs := transparentArgvPairs (cliInputs0 bug10RecvInp)
    refine ⟨LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec m
        (cliRunDom bug10Hops) (cliRunEval bug10Hops)
        (cliRunPhys bug10ProtocolOps bug10Hops) (cliRunSlots bug10ProtocolOps bug10Hops)
        (cliRunStack m bug10ProtocolOps bug10Hops) abortTidEnv (execveArgvPtr s0.sp) v pairs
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
      have hsm : 143152 + bug10ProtocolOps.callStack + bug10HrmStack ≤ 6283264 :=
        cli_stack_main_le
      have hhs : bug10Hops.hrmStack = bug10HrmStack := rfl
      rw [hhs]; omega
    · intro rb_in hx0 hx1
      obtain ⟨_, hsp_eq, _, _⟩ := cli_loadState_sp_and_cap hbrk hascii_inp hfit_inp hload
      have htail_bnd : (execveArgvPtr s0.sp + 8#64).toNat + 8 * pairs.length ≤ 2 ^ 64 := by
        rw [hsp_eq]; exact transparent_argvPtr_tail_bound (cliInputs0_valid hascii_inp hfit_inp)
      have hplen : pairs.length = v.rawArgs.length := by
        dsimp only [pairs]
        rw [transparentArgvPairs_cliInputs0_length bug10RecvInp, bug10RecvInp_argv]
        rfl
      have hpbs : ∀ k (hk : k < pairs.length) (_ : k < v.rawArgs.length),
          pairs[k].2 = bytesOfString v.rawArgs[k] := fun k hk hk' => by
        dsimp only [pairs] at hk ⊢
        exact (transparentArgvPairs_cliInputs0_snd bug10RecvInp k hk).trans
          (congrArg bytesOfString (list_getElem_congr bug10RecvInp_argv k
            (transparentArgvPairs_cliInputs0_length bug10RecvInp ▸ hk) hk'))
      have hpa_ok := mainValidPhys_default_le bug10ProtocolOps cliStoresSpqrOps bug10HrmStack
        cliOtrMaxPhys cli_otr_phys_le cli_phys_gib2_le stdinBs.length
      have hsa_ok := mainValidSlots_default_le bug10ProtocolOps cliStoresSpqrOps bug10HrmStack
        cliOtrMaxSlots cli_otr_slots_le cli_slots_gib2_le stdinBs.length
      have hpre_v : ∀ pn pd, parseCliAddress uuidTryParse v.addrBytes = some (pn, pd) →
          coinsBs.length ≤ FILE_CAP →
          LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap v stdinBs = true →
          ¬ (LibsignalBinary.Proofs.Cli.MainExec.validIsSend v = true ∧
             LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT < stdinBs.length) →
          cliRunDom bug10Hops fs0.entries (v.toCallVal pn pd) {}
            (LibsignalBinary.Proofs.Cli.MainExec.validEffInput v stdinBs) coinsBs ∧
          (∀ st' out, cliRunEval bug10Hops fs0.entries (v.toCallVal pn pd) {}
            (LibsignalBinary.Proofs.Cli.MainExec.validEffInput v stdinBs) coinsBs = .ok (st', out) →
            LibsignalBinary.Proofs.Cli.MainExec.CommitStoresValid fs0.entries st') :=
        fun pn pd had hcf hwin hnover => hpre_exec pn pd had hcf hwin hnover
      rw [sepConj_emp]
      dsimp only [LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec, Option.getD,
        CliMainSpatialPre, VaGranularity.initSupply]
      refine pure_sepConj_intro_left
        ⟨hx0, hx1, hplen, hpbs, hascii, hfit, htail_bnd, hcoins_ent, hpa_ok, hsa_ok, hpre_v⟩ ?_
      have hcap : coinsBs.length ≤ FILE_CAP := by simp [coinsBs, keyToBytes32]; decide
      have hwin : LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap v stdinBs = true := by
        dsimp only [v, LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap, STDIN_CAP]
        exact decide_eq_true (by have := synCleanMsg_bytes_le_cap; dsimp only [stdinBs, stdinCapBytes] at this ⊢; omega)
      have hnover : ¬ (LibsignalBinary.Proofs.Cli.MainExec.validIsSend v = true ∧
          LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT < stdinBs.length) := by
        intro h; cases h.1
      have hwin_cmd : LibsignalBinary.Proofs.Cli.MainBridge8.cmdWithinStdinCap cmd stdinBs = true := by
        dsimp only [cmd, LibsignalBinary.Proofs.Cli.MainBridge8.cmdWithinStdinCap, STDIN_CAP]
        exact decide_eq_true (by have := synCleanMsg_bytes_le_cap; dsimp only [stdinBs, stdinCapBytes] at this ⊢; omega)
      have hnover_cmd : ¬ (LibsignalBinary.Proofs.Cli.MainBridge8.cmdIsSend cmd = true ∧
          maxPlaintextBytes < stdinBs.length) := by
        intro h; cases h.1
      have hab_al : (if t.2.2 then abortEnv else emp) ⊢
          (match parseCliAddress uuidTryParse v.addrBytes with
           | some (pn, pd) =>
             if coinsBs.length ≤ FILE_CAP ∧
                LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap v stdinBs = true ∧
                ¬ (LibsignalBinary.Proofs.Cli.MainExec.validIsSend v = true ∧
                   LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT < stdinBs.length) ∧
                (cliRunEval bug10Hops fs0.entries (v.toCallVal pn pd) {}
                  (LibsignalBinary.Proofs.Cli.MainExec.validEffInput v stdinBs)
                  coinsBs).isPanic
               then ⌜Q0 .aborted⌝ ∗ abortEnv else emp
           | none => emp) := by
        rw [hparse_v]
        dsimp only
        rw [show v.toCallVal rName rDev = .recv rName rDev from rfl,
          show LibsignalBinary.Proofs.Cli.MainExec.validEffInput v stdinBs = stdinBs from rfl]
        cases hre : cliRunEval bug10Hops fs0.entries (.recv rName rDev) {} stdinBs coinsBs with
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
            change (match cliRunEval bug10Hops fs0.entries (.recv rName rDev) {} stdinBs coinsBs with | _ => _) = _
            rw [hre]
          rw [ht2]; simp only [hcap, hwin, hnover, true_and, ↓reduceIte,
            LibsignalBinary.Proofs.Cli.HrmSpecs.HrmEval.isPanic]
          exact pure_sepConj_intro_left ho.symm Entails.rfl
        | err =>
          have ht2 : t.2.2 = false := by dsimp only [t]; rw [hre]
          rw [ht2]; simp only [Bool.false_eq_true, and_false, ↓reduceIte,
            LibsignalBinary.Proofs.Cli.HrmSpecs.HrmEval.isPanic]
          exact Entails.rfl
        | ok val =>
          have ht2 : t.2.2 = false := by dsimp only [t]; rw [hre]
          rw [ht2]; simp only [Bool.false_eq_true, and_false, ↓reduceIte,
            LibsignalBinary.Proofs.Cli.HrmSpecs.HrmEval.isPanic]
          exact Entails.rfl
      refine Entails.trans (sepConj_mono (Entails.trans (by sep_cancel : _ ⊢
        LibsignalBinary.Proofs.Cli.MainExecParse1.CliArgvCstrsOwn (execveArgvPtr s0.sp + 8#64) pairs ∗
          LibsignalBinary.Proofs.Cli.Coins.CoinsGlobalsOwn bug10Pl 1#64 0 ∗
          AtomSep.stdinStream stdinBs ∗
          LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures.AesHwStorageInv bug10Pl ∗
          LibsignalBinary.Proofs.Spqr.Spec.SpqrWritableInit bug10Pl ∗ AtomSep.fdCredit 1 ∗
          fsEntries .full fs0.entries ∗ stdoutStream [] ∗ m.Heap (2 ^ 30) 130800)
        (by
          sep_rw [LibsignalBinary.Proofs.Spqr.Gf16Accel.spqrOnceStorageInv_of_init bug10Pl]
          dsimp only [CliHwStorageInv]; sep_cancel : _ ⊢
          LibsignalBinary.Proofs.Cli.MainExecParse1.CliArgvCstrsOwn (execveArgvPtr s0.sp + 8#64) pairs ∗
            LibsignalBinary.Proofs.Cli.Coins.CoinsGlobalsOwn bug10Pl 1#64 0 ∗
            AtomSep.stdinStream stdinBs ∗ CliHwStorageInv bug10Pl ∗ AtomSep.fdCredit 1 ∗
            fsEntries .full fs0.entries ∗ stdoutStream [] ∗ m.Heap (2 ^ 30) 130800)) hab_al) ?_
      dsimp only [abortEnv, abortTidEnv, CliAbortTidEnv]
      repeat rw [AtomSep.sepConj_assoc]
      exact Entails.rfl
    · intro _ rb_out _ _ _
      have herr_stream : abortEnv ⊢ stderrStream [] := by dsimp only [abortEnv, CliAbortEnv]; sep_cancel
      have hcap : coinsBs.length ≤ FILE_CAP := by simp [coinsBs, keyToBytes32]; decide
      have hwin : LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap v stdinBs = true := by
        dsimp only [v, LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap, STDIN_CAP]
        exact decide_eq_true (by have := synCleanMsg_bytes_le_cap; dsimp only [stdinBs, stdinCapBytes] at this ⊢; omega)
      have hnover : ¬ (LibsignalBinary.Proofs.Cli.MainExec.validIsSend v = true ∧
          LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT < stdinBs.length) := by
        intro h; cases h.1
      have hwin_cmd : LibsignalBinary.Proofs.Cli.MainBridge8.cmdWithinStdinCap cmd stdinBs = true := by
        dsimp only [cmd, LibsignalBinary.Proofs.Cli.MainBridge8.cmdWithinStdinCap, STDIN_CAP]
        exact decide_eq_true (by have := synCleanMsg_bytes_le_cap; dsimp only [stdinBs, stdinCapBytes] at this ⊢; omega)
      have hnover_cmd : ¬ (LibsignalBinary.Proofs.Cli.MainBridge8.cmdIsSend cmd = true ∧
          maxPlaintextBytes < stdinBs.length) := by
        intro h; cases h.1
      dsimp only [LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec]
      unfold LibsignalBinary.Proofs.Cli.MainExec.cliMainPost
      dsimp only [Option.getD, List.nil_append]
      rw [hparse_v]
      simp only [hcap, hwin, hnover, and_self, ↓reduceDIte, ↓reduceIte]
      rw [show v.toCallVal rName rDev = .recv rName rDev from rfl,
        show LibsignalBinary.Proofs.Cli.MainExec.validEffInput v stdinBs = stdinBs from rfl]
      cases hre : cliRunEval bug10Hops fs0.entries (.recv rName rDev) {} stdinBs coinsBs with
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
          change (match cliRunEval bug10Hops fs0.entries (.recv rName rDev) {} stdinBs coinsBs with | _ => _) = _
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
              (cliRunPhys bug10ProtocolOps bug10Hops) stdinBs.length ≤ pa' ∧
            130800 - LibsignalBinary.Proofs.Cli.MainExec.mainValidSlots
              (cliRunSlots bug10ProtocolOps bug10Hops) stdinBs.length ≤ sa' ∧
            rb_out.x0 = 1#64⌝ ∗
          (stdoutStream [] ∗ stderrStream [] ∗ fsEntries .full fs0.entries)) ?_
        exact pure_sepConj_elim_left fun ⟨_, _, hr0⟩ => by
          refine Entails.trans ?_ (sepExists_intro _ 1)
          refine pure_sepConj_intro_left ⟨by decide, hr0, ?_⟩ Entails.rfl
          rw [LibsignalBinary.Proofs.Cli.MainExecStartup2.fsView_eq_of_entries_eq (fs2 := fs0) rfl]
          exact ho.symm
      | ok val =>
        rcases val with ⟨st', out⟩
        have ht : t = (out, commitStoresEntries fs0.entries st', false) := by dsimp only [t]; rw [hre]
        have ho : oBug = .exited 0 out (fsView { fs0 with entries := commitStoresEntries fs0.entries st' }) := by
          dsimp only [oBug]; unfold cliExecEval; rw [hparse_addr]
          simp only [hcap, hwin_cmd, hnover_cmd, and_self, ↓reduceIte]
          dsimp only [cmd, LibsignalBinary.Proofs.Cli.MainBridge8.cmdToCallVal,
            LibsignalBinary.Proofs.Cli.MainBridge8.cmdEffInput,
            LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty]
          change (match cliRunEval bug10Hops fs0.entries (.recv rName rDev) {} stdinBs coinsBs with | _ => _) = _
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
              (cliRunPhys bug10ProtocolOps bug10Hops) stdinBs.length ≤ pa' ∧
            130800 - LibsignalBinary.Proofs.Cli.MainExec.mainValidSlots
              (cliRunSlots bug10ProtocolOps bug10Hops) stdinBs.length ≤ sa' ∧
            rb_out.x0 = 0#64⌝ ∗
          (stdoutStream out ∗ stderrStream [] ∗ fsEntries .full (commitStoresEntries fs0.entries st'))) ?_
        exact pure_sepConj_elim_left fun ⟨_, _, hr0⟩ => by
          refine Entails.trans ?_ (sepExists_intro _ 0)
          refine pure_sepConj_intro_left ⟨by decide, hr0, ?_⟩ Entails.rfl
          rw [LibsignalBinary.Proofs.Cli.MainExecStartup2.fsView_eq_of_entries_eq
            (fs2 := { fs0 with entries := commitStoresEntries fs0.entries st' }) rfl]
          exact ho.symm

-- Name-resolution check: `disproof` has the fully qualified target type.
example : BugInjection.Computational.BinaryRefinementRefuted
    CryptoVerification.BugInjection.mutantCliElfBytes := disproof

#print axioms disproof

end BugInjection.Mutants.Synthetic.Bug10.DisproofComputational
