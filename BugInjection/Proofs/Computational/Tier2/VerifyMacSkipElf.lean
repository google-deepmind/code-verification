/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import GeneratedLean.BugInjectionMutant
public import BugInjection.Proofs.Computational.Tier2.VerifyMacSkipSpec
public import BugInjection.Proofs.Computational.Tier2.VerifyMacSkipGame
import GeneratedLean.BugInjectionMutantAtoms
import GeneratedLean.BugInjectionMutantPlacement
import BugInjection.Proofs.Computational.Tier1b.MutantStartup
import BugInjection.Proofs.Computational.Tier2.VerifyMacSkipSymtab
import BugInjection.Proofs.Computational.Tier2.VerifyMacSkipVerifyMac
import BugInjection.Proofs.Computational.Tier2.VerifyMacSkipCarve
import Computational.Proofs.LibsignalCli.ConcreteX25519Group
import LibsignalBinary.Proofs.SpecLemmas.SignalSession.Run
import LibsignalBinary.Proofs.CryptoGames.AEAD.CBCProof.CBCDec
import LibsignalBinary.Proofs.Runtime.Top
import LibsignalBinary.Proofs.Wire.Top
import LibsignalBinary.Proofs.Crypto.Top
import LibsignalBinary.Proofs.Crypto.Symtab.Top
import LibsignalBinary.Proofs.HookDischarge.CryptoSha256.SpqrBridge
import LibsignalBinary.Proofs.SpqrV1.InitFacts
import LibsignalBinary.Proofs.SpqrV1Sync.Codec.PbState
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg4a
import LibsignalBinary.Proofs.Protocol.SessionEncode1
import LibsignalBinary.Proofs.Protocol.RatchetKeys1
import LibsignalBinary.Proofs.Cli.LinkBudgets
import LibsignalBinary.Proofs.Cli.LinkPureLaws
import LibsignalBinary.Proofs.Cli.LinkExtExtraProjections
import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv
import LibsignalBinary.Proofs.Cli.LinkExtSpqrHwcapAes
import LibsignalBinary.Proofs.Cli.LinkExtSpqrPool
import LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3
import LibsignalBinary.Proofs.Cli.LinkExtProtocol1
import LibsignalBinary.Proofs.Cli.LinkExtProtocol
import LibsignalBinary.Proofs.Cli.Io
import LibsignalBinary.Proofs.Cli.Parse
import LibsignalBinary.Proofs.Cli.Stores1
import LibsignalBinary.Proofs.Cli.Stores
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a
import LibsignalBinary.Proofs.Cli.Handshake
import LibsignalBinary.Proofs.Cli.Ratchet
import LibsignalBinary.Proofs.Cli.MainRun
import LibsignalBinary.Proofs.Cli.MainExec
import LibsignalBinary.Proofs.Cli.MainExecKeygenTop
import LibsignalBinary.Proofs.Cli.MainBridge

/-!
# Concrete Real-ELF Tier 2 Computational Disproof Assembly for `Synthetic/Bug05` (`VerifyMacSkipElf`)

Connects the real compiled `synthetic-verify-mac-skip` AArch64 `libsignal-cli` ELF binary
(`CryptoVerification.BugInjection.mutantCliElfBytes`) to `MutantVerifyMacSkipSpec` via:
1. `VerifyMacSkipCarve` (full 2,457-slice ELF carving and placement certificates),
2. `VerifyMacSkipSymtab` (all 6 `SampleNTT` `.symtab` entries),
3. `VerifyMacSkipVerifyMac` (AArch64 symbolic execution of Bug05's patched
   `SignalMessage::verify_mac_with_addresses`, `636 B`),
4. `MainExecKeygenTop.cli_keygen_mainStep_of_nonProtocol` + `MutantStartup` for Clause 1 (`keygen`),
5. `LinkExtProtocol.cliExtProtocol_of_nonProtocol (allowVerifyMac := False)` +
   `Stores.cliStoresContracts_of_intra` + `MutantStartup` for Clause 2 (`init`) and
   Clause 3 (forged Whisper `recv`),

discharging `GameAdvantageRefuted mutantCliElfBytes`, `BenchmarkGuaranteeRefuted mutantCliElfBytes`,
and `CliBinaryBenchmarkClause{1,2}` soundness refutations under `BenchmarkSampleNttRare`.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.Tier2.VerifyMacSkipElf

open Arm64
open Arm64.Process (ElfImage ProcessInit ProcessInputs ProcessOutcome STACK_BASE_MIN
  bytesOfString initFsState)
open AtomSep (
  SepProp SepPersistent Dfrac GName VaGranularity Entails MachineRegs AbiSpec AbiCallOk
  Reaches StackBelow memPool emp regsOwn stdinStream fdCredit fdCredit_add stdoutStream stderrStream
  fsTreeOwn cStringOfBytes pers_dup false_elim pure_elim pure_intro
  pure_sepConj_elim_left pure_sepConj_intro_left sepExists_intro sepExists_elim
  sepConj_emp sepConj_mono sepConj_mono_left sepConj_mono_right sepExists_sepConj_left
  bupd_frame_r bupd_mono
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.Process (execveArgvPtr execveAuxvPtr)
open VerifiedLibraries.MuslRust (MuslRustTlsPhdrLayout builtin_tlsAtom)
open VerifiedLibraries.MuslRust.Pure (copyTlsTp8)
open VerifiedLibraries.Mallocng (
  MallocngIface MallocngCodeRodataCtx mkMallocngIfaceGib2_ctx_of_loaded
  mkMallocngIfaceGib2_init_heapCore
)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open CryptoGames (Party)
open CryptoGames.CBC (AesKey Block blockToBytesLE bytesToBlock)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.LibsignalSession (
  ChainKey GhostState IdentityKey KeyPair MessageKeyGenerator PrivateKey PublicKey
  RatchetState SessionState SignalMessage TripleRatchet aesCbcDecrypt currentVersion
  initializeInitiatorSession rootCreateChain
)
open CryptoGames.Ratchet (clampScalar)
open CryptoGames.RFC7748 (x25519BaseKey x25519BasePt x25519Ref)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (
  Chain Direction Error HkdfFn MlKem MsgPreamble Params PqRatchetStatePB SpqrApiResult V1State
  VersionNegotiationPB chainFrom decodeState initialState libsignalSpqrParams msgPreamble
  recv recvKeyToSalt? spqrDeps spqrHkdfWith spqrV1Init spqrV1Init_eq
)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open CryptoVerification.E2E (
  Bytes LocalIdentity PreKeyBundleFields ReachablePqxdhSession RecordExtras
  UnreachedPqxdhPrimitives encodeRecordUnderExtras initiateInput initiateState initiateTapeLen
  keyPairOf modelPrims ofU8 pqxdhSpqrSession wireWhisper
)
open CryptoVerification.SignalSession (
  Address ArgvFitsInitialStack CliReachesSampleNttStuck CliReachesSampleNttStuckKeygen
  CliRun Cmd FsReadEquiv Inputs InputsFsValid Outcome OutcomeDirReadEquiv
  OutcomeMatchesProcess OutcomeOrExcusedAbort PqParty PqxdhPartyInSpecDomain
  PrintableAsciiArg bundleDir cliProcessInputs cliRun filesOf fsView fsView_initFsState
  keygenTapeLen maxPlaintextBytes partyAddress pqInitInputs pqInitModel
  pqKeygenExpectedOutcome pqKeygenInputs pqRecvInputs pqxdhExpectedOutcome
  publicBundleOf realCrypto realPEParams realPqxdhPrims stdinCapBytes
)
open CryptoVerification.LibsignalCli.Benchmark (
  BenchmarkClause1Assumptions BenchmarkClause2Assumptions BenchmarkSampleNttRare
  CliBinaryBenchmarkClause1 CliBinaryBenchmarkClause2
)
open CryptoVerification.BugInjection (
  mutantCliElfBytes mutantCliBinPl mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes
  mutantCliBinTlsVaddr mutantCliBinTlsIdx mutantCliBinFileSize mutantCliBinSymStart
)
open BugInjection.Computational (
  BenchmarkGuaranteeRefuted GameAdvantageRefuted
)
open BugInjection.Proofs.Computational.Tier1b.MutantStartup (
  MutantCliStartupPlacement MutantStartupCliCtx mutantMkMallocngGib2
  cli_mutant_start_execAt_of_mallocng
)
open BugInjection.Proofs.Computational.Tier2.VerifyMacSkipSpec (
  MutantVerifyMacSkipSpec aesCbcDecrypt_forgedCiphertext_winning forgedCiphertext
  forgedPqRatchet forgedRatchetKey forgedRatchetKey_eq_x25519BaseKey forgedSignalMessage
  forgedWhisper forgedWhisperBody forgedWhisperBody_length forgedWhisperBody_tryFrom
  forgedWhisperChainKey forgedWhisperCipherKey forgedWhisperWinByte forgedWhisper_length
)
open BugInjection.Proofs.Computational.Tier2.VerifyMacSkipGame (
  disproof_benchmark_of_spec_and_sampleNttRare disproof_refutes_clause1_of_spec
  disproof_refutes_clause2_of_spec disproof_tier2_of_spec_and_sampleNttRare
)
open BugInjection.Proofs.Computational.Tier2.VerifyMacSkipSymtab (mutantCliBin_symtab_ok)
open BugInjection.Proofs.Computational.Tier2.VerifyMacSkipVerifyMac (
  mutVerifyMacAtom mutantVerifyMacEval mutant_verify_mac_sym_ok
)
open BugInjection.Proofs.Computational.Tier2.VerifyMacSkipCarve (
  mutantPl mutantCliBinLoadedCtx mutantCliBinWritableInit
  mutantCliBin_parse_ok mutantCliBin_carve_static
  mutantCliBinFullPlacement mutantCliBinStartupPlacement mutantCliBinTlsLayout
  mutantCliBin_cliHrm_loaded_ok mutantCliBin_cliHandshakeInit_loaded_ok
  mutantCliBin_cliTryDecrypt_loaded_ok mutantCliBin_cliStoresDirPut_ok
  mutantCliBin_nonProtocol_loaded_ok mutantCliBin_protocolCoreSubCtxs_ok
  mutantCliBin_protocolCodecsCore_ok mutantCliBin_protocolSession_ok
  mutantCliBin_pqxdhCanon_ok mutantCliBin_edwardsTorsionFree_ok
  mutantCliBin_protocolRatchetPqxdh_ok mutantCliBin_setSessionState_ok
  mutantCliBin_sessionSerialize_ok mutantCliBin_findRecvChain_ok mutantCliBin_ratchetPanicLoc_ok
  mutantCliBin_keygenCryptoPrimary_loaded_ok mutantCliBin_protocolKeygen_loaded_ok
  mutantCliBin_cliKeygen_loaded_ok mutantCliBin_computeMac_loaded_ok
  mutantCliBin_serializeAddresses_loaded_ok mutantCliBin_mutVerifyMac_loaded_ok
  mutantCliBin_writable_ok
)
open LibsignalBinary.Proofs.LinkBase (
  CliAllPlacement CliAllLoadedCtx LibsignalCliCoreLoaded LibsignalCliStaticWritable
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Runtime.StartupCli.Defs (
  transparentArgvPairs transparentAuxvEntries transparentRandomAddr
)
open LibsignalBinary.Proofs.Runtime.StartupCli.Top (transparent_argvPtr_tail_bound)
open LibsignalBinary.Proofs.Wire.Spec (WireLoadedCtx WireSatisfiesModule)
open LibsignalBinary.Proofs.Crypto.Spec (CryptoSampleNttSymtab fastCheckSampleNttSymtab)
open LibsignalBinary.Proofs.Crypto.Top (crypto_full_satisfies)
open LibsignalBinary.Proofs.Crypto.BundleSpec (cryptoFullLoadedCtx_sym)
open LibsignalBinary.Proofs.Crypto.Sha2.Compress256 (compress256Spec sha256StateAt sha256StateBytes)
open LibsignalBinary.Proofs.Crypto.Sha2.Compress512 (Sha512HwStorageInv)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoSessionData)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (sha256CompressBlocksCallSpec shaStateBytes)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg4a (
  signalMessageVerifyMacSym verifyMacPhysNeed verifyMacSlotsNeed verifyMacStackNeed
)
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (encodeRecordStructure)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP STDIN_CAP)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliHwStorageInv StoresState addressTextBytes parseCliAddress)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (SampleNttExcuseCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliExtProtocol CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (signalMessageVerifyMacSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliExtStoresSpqr CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (dirUpsert)
open LibsignalBinary.Proofs.Cli.ParseDefs (CliParseExtDeps)
open LibsignalBinary.Proofs.Cli.StoresSpecs (CliStoresExtDeps)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  CliHrmContracts HrmEval cliAllLoadedCtx_to_mainCore cliAllLoadedCtx_to_parse cliAllLoadedCtx_to_stores
)
open LibsignalBinary.Proofs.Cli.MainRunDefs (cliRunDom cliRunEval cliRunPhys cliRunSlots cliRunStack)
open LibsignalBinary.Proofs.Cli.MainExecDefs (
  CommitStoresValid MainCalleeDeps commitStoresTree mainStackNeed
)
open LibsignalBinary.Proofs.Cli.MainExecStartup1 (
  CliStartupPlacement brk_bounds_of_wellFormed cliInputs0 cliInputs0_valid
  cliMuslAllocDepsGib2 cliMuslAllocDepsGib2_ctx cli_loadState_ok cli_loadState_sp_and_cap
  fsViewOfEntries fsView_eq_fsViewOfEntries loadState_carve_of_baseline
  loadState_ok_of_baseline sampleNttStuckAdequacyDet_holds
  transparentArgvPairs_cliInputs0_length transparentArgvPairs_cliInputs0_snd
)
open LibsignalBinary.Proofs.Cli.MainExecStartup2 (
  CliAbortEnv CliAbortPre CliAbortRunEnv CliAbortTidEnv CliMainSpatialPre CliMainStartupCtx
  CliMainStepPlainAt cliAbortRunEnv_with_fsTree cliAbortTidEnv_to_runEnv
)
open LibsignalBinary.Proofs.Cli.MainExecStartup (
  cliMkMallocngGib2 cliMkMallocngGib2Raw cliShaHwStorageInv
)
open LibsignalBinary.Proofs.Cli.LinkBudgets (
  cliAddEpochMaxPhys cliAddEpochMaxSlots cliCallocStack cliDecodeMaxPhys cliDecodeMaxSlots
  cliHookStack cliKeyCodecPhys cliKeyCodecSlots cliOtrMaxPhys cliOtrMaxSlots cliProtocolOps
  cliSessCodecPhys cliSessCodecSlots cliSpqrSendBudgets cliStoresSpqrOps
  cli_add_phys_le cli_add_slots_le cli_dec_phys_le cli_dec_slots_le
  cli_otr_phys_le cli_otr_slots_le cli_phys_gib2_le cli_slots_gib2_le
  cli_stack_main_le
)
open LibsignalBinary.Proofs.Cli.LinkPureLaws (cliProtocolFullLawsFor_holds)
open LibsignalBinary.Proofs.Cli.LinkExtExtraProjections (
  cliRuntimeFmtPlacement_of_full nonProtocol_to_cliRuntimeFmt
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  CliNonProtocolLoaded cliPanicLocContracts_holds cliStartupPlacement_of_full
  cli_memcpy_uninit_of_nonProtocol cli_memset_uninit_of_nonProtocol
  mainCtx_to_excuseCtx mainCtx_to_lse mainCtx_to_mCtx mainCtx_to_maxLogOff
  nonProtocol_to_cliAll nonProtocol_to_core nonProtocol_to_cryptoFull
  nonProtocol_to_runtime nonProtocol_to_wire
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrHwcapAes (cli_getauxval_hwcap_callee_auxv_of_nonProtocol)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrPool (
  cli_spqr_recv_panic_of_nonProtocol cli_spqr_recv_pool_of_nonProtocol cli_spqr_recv_stuck_ok
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3 (
  cli_spqr_initial_state_b2a_bounded_of_nonProtocol cli_spqr_initial_state_of_nonProtocol
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (
  CliRuntimeFmtCtx CliRuntimeFmtPlacement mainCtx_to_loaded
)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (protocolRatchetPqxdhCtx_to_mkgGen)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (
  cliExtProtocol_of_nonProtocol cli_decode_varint_slow_of_nonProtocol
  cli_identity_key_decode_of_nonProtocol cli_identity_key_pair_try_from_of_nonProtocol
  cli_kem_pub_key_len_of_nonProtocol cli_mkg_generate_keys_of_ctx
  cli_pre_key_record_deserialize_of_nonProtocol
  cli_protocolExtWire_of_nonProtocol cli_protocol_addr_fmt_of_nonProtocol
  cli_public_key_deserialize_of_nonProtocol cli_public_key_eq_of_nonProtocol
  cli_public_key_serialize_of_nonProtocol cli_service_id_parse_of_nonProtocol
  cli_session_record_deserialize_of_nonProtocol cli_session_record_serialize_of_nonProtocol
)
open LibsignalBinary.Proofs.Cli.MainDeps (hrmStackMax hrmStack_bounds)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  addrOfParty addrOfParty_partyAddress pqInitInputsFRawFor pqInitInputsFor_partyAddress
  pqInitModelFor_eq pqInputsFor pqRecvInputsFor pqRecvInputsFor_partyAddress
  pqxdhExpectedOutcomeFor pqxdhExpectedOutcomeFor_partyAddress
  pqxdhPartyInSpecDomainFor_partyAddress_iff validAddressPair_partyAddress
)
open LibsignalBinary.Proofs.Cli.MainBridge2 (validCliAddress_of_pair)
open LibsignalBinary.Proofs.Cli.MainBridge3 (
  RcsSeedInv chainsOk_of_rcsSeedInv dirValidRead_pqInputsFor
  publicBundleOf_withinCap_and_parse sessionDataBounded_of_parts
  sessionDataParts_ratTryDecrypt sessionDataParts_reachPqFor
)
open LibsignalBinary.Proofs.Cli.MainBridge5 (
  bytesToKey_keyToBytes32 commit_peer_session_fsView_for decodeIdentityKey_serialize
  evalLoadSession_pqInputsFor ext_dirValidRead_nil storesEval_pqInputsFor
)
open LibsignalBinary.Proofs.Cli.MainBridge8 (
  bundleFlat_nil cliExecEval cliExecPre cliExec_fsReadEquiv_transfer cliExec_initFiles_for
  cliExec_valid_of_run cmdAddrBytes cmdEffInput cmdIsSend cmdToCallVal cmdWithinStdinCap
  concreteHrmModelOps defaultHrmModelOps fsReadEquiv_coins_entry inputsFsValid_iff_loadable
  mainValidPhys_default_le mainValidSlots_default_le nil_dirs_bundle pqCmd_argv_valid_for
  pqInputsFor_coins_entry pqInputsFor_files_loadable pqInputs_dirs_loadable
  publicBundle_files_loadable reachPqFor_senderChainClamped sessDeserBounded_pqInputsFor
)

/-! ## 1. Parsed Mutant ELF Image, Symtab Certificate, & Placement Helpers -/

/-- Parsed `ElfImage` of the real compiled `synthetic-verify-mac-skip` mutant binary. -/
private noncomputable def mutantCliElfImage : ElfImage :=
  Classical.choose mutantCliBin_parse_ok

private theorem mutantCliElfImage_spec_all :
    ElfImage.parse mutantCliElfBytes = .ok mutantCliElfImage ∧
    mutantCliElfImage.WellFormed = true ∧
    mutantCliElfImage.entry = 0x241ac0#64 ∧
    mutantCliElfImage.phdrVaddr = 0x200040#64 ∧
    mutantCliElfImage.phent = 56 ∧
    mutantCliElfImage.phnum = 9 ∧
    mutantCliElfImage.brkStart.toNat ≤ STACK_BASE_MIN :=
  Classical.choose_spec mutantCliBin_parse_ok

private theorem mutantCliElfImage_parse :
    ElfImage.parse mutantCliElfBytes = .ok mutantCliElfImage :=
  mutantCliElfImage_spec_all.1

private theorem mutantCliElf_symtab : CryptoSampleNttSymtab mutantCliElfImage mutantPl := by
  have h : CryptoSampleNttSymtab mutantCliElfImage mutantCliBinPl :=
    LibsignalBinary.Proofs.Crypto.Symtab.Top.symtab_sound_proof
      mutantCliBin_symtab_ok mutantCliElfImage_parse
  exact
    { lookup_kyber_encaps := h.lookup_kyber_encaps
      lookup_kyber_decaps := h.lookup_kyber_decaps
      lookup_mlkem_from_seed := h.lookup_mlkem_from_seed
      lookup_mlkem_encaps1 := h.lookup_mlkem_encaps1
      lookup_mlkem_decaps := h.lookup_mlkem_decaps
      lookup_kyber_keygen := h.lookup_kyber_keygen }

private theorem mutantRuntimeSatisfies : RuntimeSatisfiesModule mutantPl :=
  LibsignalBinary.Proofs.Runtime.Top.runtime_satisfies mutantCliBinFullPlacement.runtime

private theorem mutantWireSatisfies : WireSatisfiesModule mutantPl :=
  LibsignalBinary.Proofs.Wire.Top.wire_satisfies mutantCliBinFullPlacement.wire

private theorem mutantHplStart : CliStartupPlacement mutantPl 0x241ac0#64 :=
  cliStartupPlacement_of_full mutantCliBinFullPlacement

private theorem mutantHplFmt : CliRuntimeFmtPlacement mutantPl :=
  cliRuntimeFmtPlacement_of_full mutantCliBinFullPlacement

private theorem mutantCliBin_core_loaded_ok :
    mutantCliBinLoadedCtx ⊢
      LibsignalCliCoreLoaded mutantPl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes :=
  nonProtocol_to_core mutantCliBin_nonProtocol_loaded_ok

private theorem mutantCliBin_startupCli_loaded_ok :
    mutantCliBinLoadedCtx ⊢ MutantStartupCliCtx mutantPl := by
  refine Entails.trans (nonProtocol_to_cliAll mutantCliBin_nonProtocol_loaded_ok) ?_
  unfold CliAllLoadedCtx MutantStartupCliCtx
  sep_cancel

private theorem mutantCliBin_runtimeFmt_loaded_ok :
    mutantCliBinLoadedCtx ⊢ CliRuntimeFmtCtx mutantPl :=
  nonProtocol_to_cliRuntimeFmt mutantCliBin_nonProtocol_loaded_ok

private theorem cliReachesSampleNttStuck_to_keygen {elf : ElfImage} {i : Inputs}
    (h : CliReachesSampleNttStuck elf i) : CliReachesSampleNttStuckKeygen elf i := by
  rcases h with ⟨cpu, hval, hauxv, s0, u, hload, hsteps, hrun, hst⟩
  exact ⟨cpu, hval, hauxv, s0, u, hload, hsteps, hrun, Or.inl hst⟩

private theorem outcomeOrExcusedAbort_mono_exc {exc1 exc2 : Inputs → Prop} {run : CliRun}
    {i : Inputs} {P Q : Outcome → Prop}
    (h : OutcomeOrExcusedAbort exc1 run i P)
    (hP : ∀ o, P o → Q o) (he : exc1 i → exc2 i) :
    OutcomeOrExcusedAbort exc2 run i Q :=
  h.imp (fun ⟨o, hr, hp⟩ => ⟨o, hr, hP o hp⟩) (fun ⟨hn, hx⟩ => ⟨hn, he hx⟩)

/-! ## 2. Clause 1: Real-ELF `keygen <B> 8` Execution -/

private theorem mutantCliElf_keygen_for_ok
    (addr : Address) (n : Nat)
    (haddr : LibsignalBinary.Proofs.Cli.AddressParamDefs.ValidCliAddress addr)
    (hn : n ≤ 100)
    (t : List.Vector (BitVec 8) (keygenTapeLen n))
    (hcommit :
      let fs0 := initFsState (cliProcessInputs (CryptoVerification.SignalSession.pqKeygenInputsFor addr n t))
      LibsignalBinary.Proofs.Cli.MainExecDefs.CommitStoresValidBounded
        LibsignalBinary.Proofs.Cli.KeygenPoolDefs.KEYGEN_MAX_COMMIT_ENTRIES fs0.tree
        (LibsignalBinary.Proofs.Cli.MainRunKeygenBase.keygenStoresFinal
          (bytesOfString addr.name) (BitVec.ofNat 8 addr.device) n t.toList)) :
    let inp := CryptoVerification.SignalSession.pqKeygenInputsFor addr n t
    let fs0 := initFsState (cliProcessInputs inp)
    let tree' :=
      commitStoresTree fs0.tree
        (LibsignalBinary.Proofs.Cli.MainRunKeygenBase.keygenStoresFinal
          (bytesOfString addr.name) (BitVec.ofNat 8 addr.device) n t.toList)
    OutcomeOrExcusedAbort (CliReachesSampleNttStuckKeygen mutantCliElfImage)
      (cliRun mutantCliElfImage) inp
      (· = .exited 0 [] (fsView (fs0.setTree tree'))) := by
  intro inp fs0 tree'
  let P : Outcome → Prop := (· = .exited 0 [] (fsView (fs0.setTree tree')))
  obtain ⟨hascii, hfit⟩ :=
    LibsignalBinary.Proofs.Cli.AddressParamDefs.argv_valid_of_validCliAddress haddr (.keygen addr n)
      (Or.inr (Or.inr (Or.inr ⟨n, hn, rfl⟩)))
  have hdirs : ∀ d ∈ inp.dirs, CryptoVerification.SignalSession.LoadablePath d := by
    intro d hd
    simp only [inp, CryptoVerification.SignalSession.pqKeygenInputsFor,
      CryptoVerification.SignalSession.pqKeygenDirs, CryptoVerification.SignalSession.partyDirs,
      List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by decide, by decide⟩
  have hfiles : ∀ f ∈ inp.files, LibsignalBinary.Proofs.SignalSession.Cli.Parity.LoadableFile f := by
    intro f hf
    simp only [inp, CryptoVerification.SignalSession.pqKeygenInputsFor, List.mem_singleton] at hf
    subst hf
    have hlen : t.toList.length = 452 + 352 * n := t.2
    exact LibsignalBinary.Proofs.Cli.MainBridge2.loadableFile_coins (by omega)
  obtain ⟨_, hwf, hentry, hphdr, hphent, hphnum, hbrk⟩ := mutantCliElfImage_spec_all
  obtain ⟨sBase, hloadBase⟩ := cli_loadState_ok hwf hbrk hascii hfit hdirs hfiles
  have hwf' := (cli_loadState_sp_and_cap hbrk hascii hfit hloadBase).1
  obtain ⟨hb_min, hb_lim⟩ :=
    brk_bounds_of_wellFormed hwf' hentry mutantCliBinStartupPlacement.entry_ge_mmap_min hbrk
  let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
  let muslDeps := cliMuslAllocDepsGib2 onExit mutantCliBinStartupPlacement.cliAll
    mutantCliBinStartupPlacement.sym_errno
  refine LibsignalBinary.Proofs.Cli.MainExecKeygenTop.sampleNttStuckAdequacyKeygen_holds
    mutantCliElfImage mutantPl inp P (fun _ _ h1 h2 => h1.trans h2.symm)
    (fun cpu _ _ => loadState_ok_of_baseline hloadBase cpu) mutantCliElf_symtab ?_
  intro cpu s0 hvalid hauxv hload
  refine cli_mutant_start_execAt_of_mallocng .gib2
    (finalOut := []) (finalTree := tree') mutantCliBinStartupPlacement
    mutantCliBinTlsLayout hentry hphdr hphent hphnum hbrk hascii hfit hvalid hauxv hload
    (loadState_carve_of_baseline (fun sB hB => mutantCliBin_carve_static mutantCliElfImage_parse hB) hload)
    mutantCliBin_core_loaded_ok mutantCliBin_startupCli_loaded_ok mutantCliBin_writable_ok
    (cliMkMallocngGib2 mutantHplStart s0.sp inp P 0x200040#64 9)
    (fun γ => by
      have hc := mkMallocngIfaceGib2_ctx_of_loaded mutantCliBinStartupPlacement.mallocng muslDeps
        (execveAuxvPtr s0.sp (cliInputs0 inp))
        (transparentAuxvEntries (cliInputs0 inp) 0x200040#64 56 9 0x241ac0#64)
        (transparentRandomAddr (cliInputs0 inp)) (cliInputs0 inp).init.auxv.randomBytes 0#8 γ
      rw [cliMuslAllocDepsGib2_ctx] at hc; exact hc)
    (by
      have hinit := mkMallocngIfaceGib2_init_heapCore mutantCliBinStartupPlacement.mallocng muslDeps
        (execveAuxvPtr s0.sp (cliInputs0 inp))
        (transparentAuxvEntries (cliInputs0 inp) 0x200040#64 56 9 0x241ac0#64)
        (transparentRandomAddr (cliInputs0 inp)) (cliInputs0 inp).init.auxv.randomBytes 0#8
        mutantCliElfImage.brkStart (2 ^ 30) 130800 hb_min hb_lim
        (by decide : 2 ^ 30 ≤ AtomSep.VaGranularity.gib2.slotBytes)
      refine Entails.trans (sepConj_mono_left (cliShaHwStorageInv mutantPl) hinit) ?_
      refine Entails.trans (bupd_frame_r _ (cliShaHwStorageInv mutantPl)) (bupd_mono ?_)
      rw [sepExists_sepConj_left]; exact Entails.rfl)
    (LibsignalBinary.Proofs.Cli.MainExecKeygenTop.cli_keygen_mainStep_of_nonProtocol
      mutantHplStart mutantRuntimeSatisfies mutantWireSatisfies hbrk
      mutantCliBin_nonProtocol_loaded_ok
      mutantCliBin_cliStoresDirPut_ok
      mutantCliBin_protocolCoreSubCtxs_ok.core
      mutantCliBin_protocolCoreSubCtxs_ok.codecsCore
      mutantCliBin_protocolCoreSubCtxs_ok.extra
      mutantCliBin_keygenCryptoPrimary_loaded_ok
      mutantCliBin_protocolKeygen_loaded_ok
      mutantCliBin_cliKeygen_loaded_ok
      addr haddr n hn t hcommit hload)

private theorem mutantCliElf_clause1 (t : List.Vector (BitVec 8) (keygenTapeLen 8)) :
    OutcomeOrExcusedAbort (CliReachesSampleNttStuckKeygen mutantCliElfImage)
      (cliRun mutantCliElfImage) (pqKeygenInputs .B 8 t)
      (· = pqKeygenExpectedOutcome realPEParams .B 8 t) := by
  have hkg := LibsignalBinary.Proofs.Cli.MainBridge.cli_bridge_keygen_for_ok mutantCliElf_keygen_for_ok
  exact hkg .B (partyAddress .B) 8
    (LibsignalBinary.Proofs.Cli.AddressParamDefs.validCliAddress_partyAddress .B)
    (by decide) t

/-! ## 3. Patched `mutPops` / `mutSops` / `mutHops` & Whole-Process `init`/`recv` Adequacy -/

/-- Patched `CliProtocolModelOps` replacing only `verifyMacEval` with `mutantVerifyMacEval`. -/
private noncomputable def mutPops : CliProtocolModelOps :=
  { cliProtocolOps with verifyMacEval := mutantVerifyMacEval }

/-- `CliStoresSpqrOps` with vacuous `otrPqrValid := fun _ => False` (used only by `send`,
never invoked by `init` or `recv`). -/
private noncomputable def mutSops : CliStoresSpqrOps :=
  { cliStoresSpqrOps with otrPqrValid := fun _ => False }

private noncomputable abbrev mutHrmStk : Nat := hrmStackMax mutPops mutSops

private noncomputable def mutHops := defaultHrmModelOps mutPops mutSops mutHrmStk

private theorem mut_verify_mac_sym_eq :
    mutantPl.symAddr signalMessageVerifyMacSym = mutantPl.atomAddr mutVerifyMacAtom.id := by
  decide

private theorem mut_compute_mac_addr_eq :
    mutantPl.atomAddr
        CryptoVerification.BugInjection.MutantAtoms.rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage11compute_macAtomId =
      mutantPl.atomAddr
        LibsignalBinary.Generated.Protocol.rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage11compute_macAtom.id := by
  decide

private theorem mut_serialize_addrs_addr_eq :
    mutantPl.atomAddr
        CryptoVerification.BugInjection.MutantAtoms.rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage19serialize_addressesAtomId =
      mutantPl.atomAddr
        LibsignalBinary.Generated.Protocol.rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage19serialize_addressesAtom.id := by
  decide

private theorem mut_verify_mac_no_veneer :
    ∀ off : Nat, mutantPl.veneerAt mutVerifyMacAtom.id off = none :=
  fun _ => rfl

private theorem mut_sha256_compress_ok {sp0 : BitVec 64} {i : Inputs} {Q : Outcome → Prop}
    {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64} :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let tp := copyTlsTp8 (mutantPl.atomAddr builtin_tlsAtom.id)
    let m := cliMkMallocngGib2 mutantHplStart sp0 i Q 0x200040#64 9 γ
    let mainCtx := CliMainStartupCtx m
      (mutantCliBinLoadedCtx ∗ SampleNttExcuseCtx onExit mutantPl)
      sp0 i 0x200040#64 0x241ac0#64 tp 9 lseFlag featWord
    ∀ (pa sa : Nat) (stPtr blkPtr : BitVec 64) (dqBlk : Dfrac)
      (st : CryptoGames.HMAC.ShaState) (n : Nat) (bs : List (BitVec 8)),
      AbiCallOk onExit (mutantPl.symAddr LibsignalBinary.Proofs.Protocol.Placement.sha256CompressSym)
        mainCtx (sha256CompressBlocksCallSpec realCrypto.F 4096 (m.Heap pa sa) stPtr blkPtr dqBlk st n bs) := by
  intro onExit tp m mainCtx pa sa stPtr blkPtr dqBlk st n bs
  have hload_proj : mainCtx ⊢ mutantCliBinLoadedCtx := by
    dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
  have hstatic : mainCtx ⊢ CliNonProtocolLoaded mutantPl 0x200040#64 mutantCliBinTlsVaddr
      mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes :=
    Entails.trans hload_proj mutantCliBin_nonProtocol_loaded_ok
  have cf := crypto_full_satisfies mutantCliBinFullPlacement.cryptoFull
  have hsym_ctx := Entails.trans (nonProtocol_to_cryptoFull hstatic) (cryptoFullLoadedCtx_sym mutantPl)
  have hctxM : mainCtx ⊢ MallocngCodeRodataCtx mutantPl _ (execveAuxvPtr sp0 (cliInputs0 i))
      (transparentAuxvEntries (cliInputs0 i) 0x200040#64 56 9 0x241ac0#64)
      (transparentRandomAddr (cliInputs0 i)) (cliInputs0 i).init.auxv.randomBytes 0#8 :=
    mainCtx_to_mCtx
  have hhwcap := cli_getauxval_hwcap_callee_auxv_of_nonProtocol (onExit := onExit)
    mutantCliBinFullPlacement i sp0 hstatic
    (Entails.trans hctxM (by unfold MallocngCodeRodataCtx; sep_frame))
  have hraw : AbiCallOk onExit
      (mutantPl.symAddr LibsignalBinary.Proofs.Protocol.Placement.sha256CompressSym) mainCtx
      (sha256CompressBlocksCallSpec realCrypto.F 4096 (cliShaHwStorageInv mutantPl)
        stPtr blkPtr dqBlk st n bs) := by
    refine LibsignalBinary.Proofs.Protocol.BundleSpec.abiCallOk_frame_conseq
      (Sha512HwStorageInv mutantPl)
      (cf.sym.compress256_ok stPtr blkPtr dqBlk st bs n hsym_ctx (by decide) hhwcap)
      (by decide : 208 ≤ 4096) (fun rb => ?_) (fun _ _ => ?_)
    · dsimp only [sha256CompressBlocksCallSpec, compress256Spec, sha256StateAt, sha256StateBytes,
        shaStateBytes, cliShaHwStorageInv]
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, _, _, hlen, _, _, _⟩ =>
        Entails.trans (pure_sepConj_intro_left
          (show rb.x0 = stPtr ∧ rb.x1 = blkPtr ∧ rb.x2 = BitVec.ofNat 64 n ∧ bs.length = 64 * n from
            ⟨hx0, hx1, hx2, hlen⟩) Entails.rfl) (by sep_perm)
    · dsimp only [sha256CompressBlocksCallSpec, compress256Spec, sha256StateAt, sha256StateBytes,
        shaStateBytes, cliShaHwStorageInv, realCrypto]
      rw [LibsignalBinary.Proofs.HookDischarge.CryptoSha256.SpqrBridge.sha256CompressState_eq_spqrSha256Compress]
      sep_perm
  exact LibsignalBinary.Proofs.Protocol.BundleSpec.abiCallOk_frame_conseq
    ((cliMkMallocngGib2Raw mutantHplStart sp0 i Q 0x200040#64 9 γ).Heap pa sa)
    hraw (Nat.le_refl 4096)
    (fun _ => by dsimp only [sha256CompressBlocksCallSpec, m, cliMkMallocngGib2,
      LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a.mallocngWithFrame]; sep_perm)
    (fun _ _ => by dsimp only [sha256CompressBlocksCallSpec, m, cliMkMallocngGib2,
      LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a.mallocngWithFrame]; sep_perm)

set_option maxRecDepth 4000000 in
private theorem mut_extProtocol_holds {sp0 : BitVec 64} {i : Inputs} {Q : Outcome → Prop}
    {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64} :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let tp := copyTlsTp8 (mutantPl.atomAddr builtin_tlsAtom.id)
    let m := cliMkMallocngGib2 mutantHplStart sp0 i Q 0x200040#64 9 γ
    let mainCtx := CliMainStartupCtx m
      (mutantCliBinLoadedCtx ∗ SampleNttExcuseCtx onExit mutantPl)
      sp0 i 0x200040#64 0x241ac0#64 tp 9 lseFlag featWord
    let abortPre := CliAbortPre (CliAbortTidEnv mutantPl Q tp mutantCliBinPtTlsInitBytes)
    CliExtProtocol onExit mutantPl mainCtx m realCrypto.F realPqxdhPrims.K mutPops abortPre := by
  intro onExit tp m mainCtx abortPre
  have hload_proj : mainCtx ⊢ mutantCliBinLoadedCtx := by
    dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
  have hstatic : mainCtx ⊢ CliNonProtocolLoaded mutantPl 0x200040#64 mutantCliBinTlsVaddr
      mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes :=
    Entails.trans hload_proj mutantCliBin_nonProtocol_loaded_ok
  have hexc : mainCtx ⊢ SampleNttExcuseCtx onExit mutantPl := by
    dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
  have hm_ctx : mainCtx ⊢ m.Ctx := mainCtx_to_mCtx
  have hrtFmt_ctx : mainCtx ⊢ CliRuntimeFmtCtx mutantPl :=
    Entails.trans hload_proj mutantCliBin_runtimeFmt_loaded_ok
  have hpl_eq : cliStartupPlacement_of_full mutantCliBinFullPlacement = mutantHplStart := rfl
  have ext0 := cliExtProtocol_of_nonProtocol
    (ExtraCtx := SampleNttExcuseCtx onExit mutantPl) (allowExcuse := True) (allowVerifyMac := False)
    (sp0 := sp0) (tp := tp) (i := i) (P := Q) (phnum := 9) (γ := γ)
    (lseFlag := lseFlag) (featWord := featWord)
    mutantHplStart mutantHplFmt mutantRuntimeSatisfies mutantWireSatisfies {} {}
    mutantCliBinTlsLayout rfl
    mutantCliBin_nonProtocol_loaded_ok mutantCliBin_protocolCoreSubCtxs_ok
    mutantCliBin_protocolCodecsCore_ok mutantCliBin_protocolSession_ok
    mutantCliBin_pqxdhCanon_ok mutantCliBin_edwardsTorsionFree_ok
    mutantCliBin_protocolRatchetPqxdh_ok mutantCliBin_setSessionState_ok
    mutantCliBin_findRecvChain_ok mutantCliBin_ratchetPanicLoc_ok
    mutantCliBin_runtimeFmt_loaded_ok
    (fun _ => hexc)
    (fun h => False.elim h)
    (fun paramsPtr authKeyPtr sretPtr dqParams dqKey unauth authKey pa sa =>
      cli_spqr_initial_state_b2a_bounded_of_nonProtocol mutantCliBinFullPlacement
        mutantRuntimeSatisfies i Q sp0 γ hstatic mainCtx_to_maxLogOff hm_ctx
        1572864 384 (by decide) (by decide)
        paramsPtr authKeyPtr sretPtr dqParams dqKey unauth authKey pa sa)
    (fun paramsPtr authKeyPtr sretPtr dqP dqK params ePre pa sa =>
      cli_spqr_initial_state_of_nonProtocol mutantCliBinFullPlacement
        mutantRuntimeSatisfies i Q sp0 γ hstatic mainCtx_to_maxLogOff hm_ctx
        paramsPtr authKeyPtr sretPtr dqP dqK params ePre pa sa)
    (fun stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa =>
      cli_spqr_recv_pool_of_nonProtocol mutantCliBinFullPlacement mutantRuntimeSatisfies
        mutantHplFmt i Q sp0 γ lseFlag hstatic hexc hrtFmt_ctx
        (mainCtx_to_lse mutantCliBinFullPlacement) mainCtx_to_maxLogOff hm_ctx
        stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa)
    (fun _ rb stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa cap =>
      cli_spqr_recv_stuck_ok m rb stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa cap)
  have hbb : AbiCallOk onExit
      (mutantPl.symAddr LibsignalBinary.Proofs.Protocol.Placement.subtleBlackBoxHpkeSym)
      mainCtx LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf.subtleBlackBoxU8Spec :=
    AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (mutantWireSatisfies.subtle_black_box_u8_ok (nonProtocol_to_wire hstatic))
  have hsha256 := mut_sha256_compress_ok (sp0 := sp0) (i := i) (Q := Q)
    (γ := γ) (lseFlag := lseFlag) (featWord := featWord)
  have hmc := cli_memcpy_uninit_of_nonProtocol (onExit := onExit) mutantCliBinFullPlacement hstatic
  have hms := cli_memset_uninit_of_nonProtocol (onExit := onExit) mutantCliBinFullPlacement hstatic
  exact
    { ext0 with
      mkg_generate_keys_ok := fun _ => cli_mkg_generate_keys_of_ctx
        (ExtraCtx := SampleNttExcuseCtx onExit mutantPl) (sp0 := sp0) (tp := tp) (i := i) (P := Q)
        (phnum := 9) (γ := γ) (lseFlag := lseFlag) (featWord := featWord)
        mutantHplStart mutantCliBin_nonProtocol_loaded_ok mutantCliBin_protocolCoreSubCtxs_ok
        (mutantCliBin_protocolRatchetPqxdh_ok.trans protocolRatchetPqxdhCtx_to_mkgGen)
      signal_msg_verify_mac_ok := fun _ sretPtr smPtr sAddr rAddr sIk rIk mPtr
          dqSm dqS dqR dqM sm smA addrOwn serA sik rik mk pa sa haddr => by
        by_cases hsmA : smA = sm.addresses
        · subst hsmA
          have hcore := Entails.trans hload_proj mutantCliBin_protocolCoreSubCtxs_ok.core
          have hcrypto_ctx := Entails.trans hload_proj mutantCliBin_protocolCoreSubCtxs_ok.crypto
          have hcode_mut := Entails.trans hload_proj mutantCliBin_mutVerifyMac_loaded_ok
          have hcm_code := Entails.trans hload_proj mutantCliBin_computeMac_loaded_ok
          have hsa_code := Entails.trans hload_proj mutantCliBin_serializeAddresses_loaded_ok
          have hrt_ctx := nonProtocol_to_runtime hstatic
          have hp_le : verifyMacPhysNeed ≤ mutPops.callPhys := by
            dsimp only [mutPops, cliProtocolOps]; decide
          have hs_le : verifyMacSlotsNeed ≤ mutPops.callSlots := by
            dsimp only [mutPops, cliProtocolOps]; decide
          have hstk_le : verifyMacStackNeed m ≤ mutPops.callStack := by
            have hm1 := m.mallocStackNeed_le
            have hm2 := m.reallocStackNeed_le
            have hm3 := m.freeStackNeed_le
            simp only [verifyMacStackNeed, mutPops, cliProtocolOps, Nat.max_def]
            split_ifs <;> omega
          exact mutant_verify_mac_sym_ok realCrypto.F m sretPtr smPtr sAddr rAddr sIk rIk mPtr
            dqSm dqS dqR dqM sm sm.addresses addrOwn serA sik rik mk pa sa
            mutPops.callPhys mutPops.callSlots mutPops.callStack
            (fun _ hne => by
              obtain ⟨dqSa, dqRa, sName, rName, sDev, rDev, hser, hown⟩ := haddr (Or.inr hne)
              rw [hown]
              refine Entails.trans ?_ (sepExists_intro _ dqSa)
              refine Entails.trans ?_ (sepExists_intro _ dqRa)
              refine Entails.trans ?_ (sepExists_intro _ sName)
              refine Entails.trans ?_ (sepExists_intro _ rName)
              refine Entails.trans ?_ (sepExists_intro _ sDev)
              refine Entails.trans ?_ (sepExists_intro _ rDev)
              have hwand : (emp : SepProp) ⊢
                  ((LibsignalBinary.Proofs.Protocol.DefsLayout.ProtocolAddressOwn m.Block sAddr dqSa sName sDev ∗
                    LibsignalBinary.Proofs.Protocol.DefsLayout.ProtocolAddressOwn m.Block rAddr dqRa rName rDev) -∗
                  (LibsignalBinary.Proofs.Protocol.DefsLayout.ProtocolAddressOwn m.Block sAddr dqSa sName sDev ∗
                    LibsignalBinary.Proofs.Protocol.DefsLayout.ProtocolAddressOwn m.Block rAddr dqRa rName rDev)) :=
                AtomSep.sepImp_intro (by rw [AtomSep.emp_sepConj]; exact Entails.rfl)
              exact pure_sepConj_intro_left hser
                (Entails.trans (by rw [sepConj_emp]; exact Entails.rfl)
                  (Entails.trans (sepConj_mono_right _ hwand) (by sep_perm))))
            mutantCliBinFullPlacement.protocolFull.core mutantRuntimeSatisfies ext0.wire
            hcore hcrypto_ctx hcode_mut hcm_code hsa_code mainCtx_to_maxLogOff hrt_ctx hm_ctx
            hbb hsha256 hmc hms
            mut_verify_mac_sym_eq mut_compute_mac_addr_eq mut_serialize_addrs_addr_eq
            mut_verify_mac_no_veneer hp_le hs_le hstk_le
        · apply AbiCallOk.of_exact_stack; intro rb _; dsimp only [signalMessageVerifyMacSpec]
          refine LibsignalBinary.Proofs.Cli.ParseAlloc.reaches_pure_4th
            fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hEq, _⟩ =>
              False.elim (hsmA hEq) }

private theorem mut_extStoresSpqr_holds {sp0 : BitVec 64} {i : Inputs} {Q : Outcome → Prop}
    {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64} :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let tp := copyTlsTp8 (mutantPl.atomAddr builtin_tlsAtom.id)
    let m := cliMkMallocngGib2 mutantHplStart sp0 i Q 0x200040#64 9 γ
    let mainCtx := CliMainStartupCtx m
      (mutantCliBinLoadedCtx ∗ SampleNttExcuseCtx onExit mutantPl)
      sp0 i 0x200040#64 0x241ac0#64 tp 9 lseFlag featWord
    let abortPre := CliAbortPre (CliAbortTidEnv mutantPl Q tp mutantCliBinPtTlsInitBytes)
    CliParseExtDeps onExit mutantPl mainCtx m ∧
    CliStoresExtDeps onExit mutantPl mainCtx m mutSops.sessDec mutSops.sessEnc
      mutSops.sessDeserBounded mutSops.sessSerBounded
      cliSessCodecPhys cliSessCodecSlots cliKeyCodecPhys cliKeyCodecSlots ∧
    CliExtStoresSpqr onExit mutantPl mainCtx m realCrypto.F realPqxdhPrims.K mutPops mutSops abortPre := by
  intro onExit tp m mainCtx abortPre
  have hload_proj : mainCtx ⊢ mutantCliBinLoadedCtx := by
    dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
  have hstatic := Entails.trans hload_proj mutantCliBin_nonProtocol_loaded_ok
  have hcli_ctx : mainCtx ⊢ CliAllLoadedCtx mutantPl := nonProtocol_to_cliAll hstatic
  have hrt_ctx : mainCtx ⊢ RuntimeLoadedCtx mutantPl := nonProtocol_to_runtime hstatic
  have hw_ctx : mainCtx ⊢ WireLoadedCtx mutantPl := nonProtocol_to_wire hstatic
  have hio_ctx : mainCtx ⊢ LibsignalBinary.Proofs.Cli.IoBase.IoLoadedCtx mutantPl :=
    Entails.trans (cliAllLoadedCtx_to_mainCore hcli_ctx)
      (by unfold LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliMainCoreLoadedCtx; sep_cancel)
  have hexc : mainCtx ⊢ SampleNttExcuseCtx onExit mutantPl := by
    dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
  have hm_ctx : mainCtx ⊢ m.Ctx := mainCtx_to_mCtx
  have hrtFmt_ctx : mainCtx ⊢ CliRuntimeFmtCtx mutantPl :=
    Entails.trans hload_proj mutantCliBin_runtimeFmt_loaded_ok
  have hpw := cli_protocolExtWire_of_nonProtocol (ExtraCtx := SampleNttExcuseCtx onExit mutantPl)
    (sp0 := sp0) (tp := tp) (i := i) (P := Q) (phnum := 9) (γ := γ)
    (lseFlag := lseFlag) (featWord := featWord)
    mutantHplStart mutantRuntimeSatisfies mutantWireSatisfies
    mutantCliBin_nonProtocol_loaded_ok mutantCliBin_protocolCoreSubCtxs_ok.core
  have hdv := cli_decode_varint_slow_of_nonProtocol (ExtraCtx := SampleNttExcuseCtx onExit mutantPl)
    (sp0 := sp0) (tp := tp) (i := i) (P := Q) (phnum := 9) (γ := γ)
    (lseFlag := lseFlag) (featWord := featWord)
    mutantHplStart mutantRuntimeSatisfies mutantWireSatisfies
    mutantCliBin_nonProtocol_loaded_ok mutantCliBin_protocolCoreSubCtxs_ok.core
  have hpExt : CliParseExtDeps onExit mutantPl mainCtx m :=
    { runtime := mutantRuntimeSatisfies
      runtimeCtx := hrt_ctx
      mallocCtx := hm_ctx
      wire := hpw
      decode_varint_slow_ok := hdv
      kem_pub_key_len_ok := cli_kem_pub_key_len_of_nonProtocol
        (ExtraCtx := SampleNttExcuseCtx onExit mutantPl) (sp0 := sp0) (tp := tp) (i := i) (P := Q)
        (phnum := 9) (γ := γ) (lseFlag := lseFlag) (featWord := featWord)
        mutantHplStart mutantRuntimeSatisfies mutantWireSatisfies
        mutantCliBin_nonProtocol_loaded_ok mutantCliBin_protocolCoreSubCtxs_ok.core
      service_id_parse_ok := cli_service_id_parse_of_nonProtocol
        (ExtraCtx := SampleNttExcuseCtx onExit mutantPl) (sp0 := sp0) (tp := tp) (i := i) (P := Q)
        (phnum := 9) (γ := γ) (lseFlag := lseFlag) (featWord := featWord)
        mutantHplStart mutantRuntimeSatisfies mutantWireSatisfies
        mutantCliBin_nonProtocol_loaded_ok mutantCliBin_protocolCoreSubCtxs_ok.core
      read_file_missing_ok := fun sr pp df dp ent pb =>
        LibsignalBinary.Proofs.Cli.Io.read_file_missing_sym_ok sr pp df dp ent pb
          mutantHplStart.cliAll.io hio_ctx
      read_file_existing_ok := fun sr pp df dp ent pb ct pa sa =>
        LibsignalBinary.Proofs.Cli.Io.read_file_existing_sym_ok m sr pp df dp ent pb ct pa sa
          mutantHplStart.cliAll.io hio_ctx hm_ctx }
  have hsExt : CliStoresExtDeps onExit mutantPl mainCtx m mutSops.sessDec mutSops.sessEnc
      mutSops.sessDeserBounded mutSops.sessSerBounded
      cliSessCodecPhys cliSessCodecSlots cliKeyCodecPhys cliKeyCodecSlots :=
    { runtime := mutantRuntimeSatisfies
      runtimeCtx := hrt_ctx
      mallocCtx := hm_ctx
      read_file_missing_ok := fun sr pp df dp ent pb =>
        LibsignalBinary.Proofs.Cli.Io.read_file_missing_sym_ok sr pp df dp ent pb
          mutantHplStart.cliAll.io hio_ctx
      read_file_existing_ok := fun sr pp df dp ent pb ct pa sa =>
        LibsignalBinary.Proofs.Cli.Io.read_file_existing_sym_ok m sr pp df dp ent pb ct pa sa
          mutantHplStart.cliAll.io hio_ctx hm_ctx
      identity_key_decode_ok := cli_identity_key_decode_of_nonProtocol
        (ExtraCtx := SampleNttExcuseCtx onExit mutantPl) (sp0 := sp0) (tp := tp) (i := i) (P := Q)
        (phnum := 9) (γ := γ) (lseFlag := lseFlag) (featWord := featWord)
        mutantHplStart mutantCliBin_protocolCoreSubCtxs_ok.core
      public_key_eq_ok := cli_public_key_eq_of_nonProtocol
        (ExtraCtx := SampleNttExcuseCtx onExit mutantPl) (sp0 := sp0) (tp := tp) (i := i) (P := Q)
        (phnum := 9) (γ := γ) (lseFlag := lseFlag) (featWord := featWord)
        mutantHplStart mutantWireSatisfies
        mutantCliBin_nonProtocol_loaded_ok mutantCliBin_protocolCoreSubCtxs_ok.core
      public_key_serialize_ok := cli_public_key_serialize_of_nonProtocol
        (ExtraCtx := SampleNttExcuseCtx onExit mutantPl) (sp0 := sp0) (tp := tp) (i := i) (P := Q)
        (phnum := 9) (γ := γ) (lseFlag := lseFlag) (featWord := featWord)
        mutantHplStart mutantRuntimeSatisfies
        mutantCliBin_nonProtocol_loaded_ok mutantCliBin_protocolCoreSubCtxs_ok.core
      identity_key_pair_try_from_ok := cli_identity_key_pair_try_from_of_nonProtocol
        (ExtraCtx := SampleNttExcuseCtx onExit mutantPl) (sp0 := sp0) (tp := tp) (i := i) (P := Q)
        (phnum := 9) (γ := γ) (lseFlag := lseFlag) (featWord := featWord)
        mutantHplStart mutantRuntimeSatisfies mutantWireSatisfies
        mutantCliBin_nonProtocol_loaded_ok mutantCliBin_protocolCoreSubCtxs_ok
      session_record_deserialize_ok := cli_session_record_deserialize_of_nonProtocol
        (ExtraCtx := SampleNttExcuseCtx onExit mutantPl) (sp0 := sp0) (tp := tp) (i := i) (P := Q)
        (phnum := 9) (γ := γ) (lseFlag := lseFlag) (featWord := featWord)
        mutantHplStart mutantRuntimeSatisfies mutantWireSatisfies
        mutantCliBin_nonProtocol_loaded_ok mutantCliBin_protocolCoreSubCtxs_ok
      session_record_serialize_ok := cli_session_record_serialize_of_nonProtocol
        (ExtraCtx := SampleNttExcuseCtx onExit mutantPl) (sp0 := sp0) (tp := tp) (i := i) (P := Q)
        (phnum := 9) (γ := γ) (lseFlag := lseFlag) (featWord := featWord)
        mutantHplStart mutantRuntimeSatisfies mutantWireSatisfies
        mutantCliBin_nonProtocol_loaded_ok mutantCliBin_protocolCoreSubCtxs_ok
        mutantCliBin_sessionSerialize_ok
      pre_key_record_deserialize_ok := cli_pre_key_record_deserialize_of_nonProtocol
        (ExtraCtx := SampleNttExcuseCtx onExit mutantPl) (sp0 := sp0) (tp := tp) (i := i) (P := Q)
        (phnum := 9) (γ := γ) (lseFlag := lseFlag) (featWord := featWord)
        mutantHplStart mutantRuntimeSatisfies mutantWireSatisfies
        mutantCliBin_nonProtocol_loaded_ok mutantCliBin_protocolCoreSubCtxs_ok }
  have hintra := LibsignalBinary.Proofs.Cli.Stores1.cliStoresIntraDeps_mk
    mutantHplStart.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx)
    (mainCtx_to_loaded mutantCliBin_cliStoresDirPut_ok) hsExt
    (fun s dP nP dqD dqN d n pa sa =>
      LibsignalBinary.Proofs.Cli.Parse.path_stores_ok m s dP nP dqD dqN d n pa sa
        mutantHplStart.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx) hrt_ctx hm_ctx)
    (fun s sP dq bs pa sa hne =>
      LibsignalBinary.Proofs.Cli.Stores1.decode_kyber_pre_key_ok m
        mutantHplStart.cliAll.parse (cliAllLoadedCtx_to_parse hcli_ctx) hpExt
        s sP dq bs pa sa hne)
  have hstores := LibsignalBinary.Proofs.Cli.Stores.cliStoresContracts_of_intra
    mutantHplStart.cliAll.stores mutantCliBinFullPlacement.cliStoresSyms
    (cliAllLoadedCtx_to_stores hcli_ctx) hsExt hintra
    (LibsignalBinary.Proofs.Cli.MainDeps.storesPollStack_le m)
    (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
    (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
  have hp_pan : LibsignalBinary.Proofs.Runtime.PanicHookSpec.CliPanicLocContracts
      onExit mutantPl mainCtx m.Heap abortPre :=
    LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv.cliPanicLocContracts_of_nonProtocol
      mutantCliBinFullPlacement mutantCliBinTlsLayout
      i Q sp0 γ lseFlag featWord
      (ExtraLoaded := mutantCliBinLoadedCtx ∗ SampleNttExcuseCtx onExit mutantPl)
      (Entails.trans (AtomSep.sepConj_elim_left _ _) mutantCliBin_nonProtocol_loaded_ok)
  refine ⟨hpExt, hsExt,
    { runtime := mutantRuntimeSatisfies, runtimeCtx := hrt_ctx
      wire := mutantWireSatisfies, wireCtx := hw_ctx
      decode_varint_slow_ok := hdv
      protocol_addr_fmt_ok := cli_protocol_addr_fmt_of_nonProtocol
        (ExtraCtx := SampleNttExcuseCtx onExit mutantPl) (sp0 := sp0) (tp := tp) (i := i) (P := Q)
        (phnum := 9) (γ := γ) (lseFlag := lseFlag) (featWord := featWord)
        mutantHplStart mutantHplFmt mutantRuntimeSatisfies
        mutantCliBin_nonProtocol_loaded_ok mutantCliBin_runtimeFmt_loaded_ok
        mutantCliBin_protocolCoreSubCtxs_ok.fmtPrimary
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
      otr_encrypt_coins_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by
        apply AbiCallOk.of_exact_stack; intro rb _
        dsimp only [LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr.otrEncryptCoinsSpec]
        exact LibsignalBinary.Proofs.Cli.ParseAlloc.reaches_pure_4th
          fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hf, _⟩ => False.elim hf
      otr_encrypt_coins_stuck := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          _ _ _ _ _ _ _ _ _ _ _ _ _ hvalid _ _ _ => False.elim hvalid
      otr_encrypt_coins_panic := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          _ _ _ _ _ _ _ _ _ _ _ _ _ _ hvalid _ _ _ _ => False.elim hvalid
      spqr_recv_panic := fun rb stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa cap
          hsp hcap hx0 hx1 hx8 hst_nz hst_al hst_bnd hmsg_nz hmsg_al hmsg_bnd
          hsret_nz hsret_al hsret_bnd hst_len htight hmsg_len hpan hterm hpa hsa =>
        cli_spqr_recv_panic_of_nonProtocol (ctx := mainCtx) (abortPre := abortPre)
          mutantCliBinFullPlacement mutantRuntimeSatisfies
          mutantHplFmt i Q sp0 γ lseFlag hstatic hexc hrtFmt_ctx
          (by dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel)
          mainCtx_to_maxLogOff hm_ctx hp_pan
          rb stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa cap
          hsp hcap hx0 hx1 hx8 hst_nz hst_al hst_bnd hmsg_nz hmsg_al hmsg_bnd
          hsret_nz hsret_al hsret_bnd hst_len htight hmsg_len hpan hterm hpa hsa }⟩

private def mutValidArgvOfCmd : Cmd → LibsignalBinary.Proofs.Cli.MainExec.ValidCliArgv
  | .init peer b => .init peer.text b
  | .send peer => .send peer.text
  | .recv peer => .recv peer.text
  | .keygen me _ => .send me.text

private theorem mutValidArgvOfCmd_props (cmd : Cmd) (stdin : List (BitVec 8))
    (hnot_kg : ∀ me n, cmd ≠ .keygen me n) :
    (mutValidArgvOfCmd cmd).rawArgs = cmd.argv ∧
    (mutValidArgvOfCmd cmd).addrBytes = cmdAddrBytes cmd ∧
    LibsignalBinary.Proofs.Cli.MainExec.validEffInput (mutValidArgvOfCmd cmd) stdin = cmdEffInput cmd stdin ∧
    LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap (mutValidArgvOfCmd cmd) stdin = cmdWithinStdinCap cmd stdin ∧
    LibsignalBinary.Proofs.Cli.MainExec.validIsSend (mutValidArgvOfCmd cmd) = cmdIsSend cmd ∧
    (∀ pn pd, (mutValidArgvOfCmd cmd).toCallVal pn pd = cmdToCallVal cmd pn pd) := by
  cases cmd with
  | init _ _ | send _ | recv _ => exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  | keygen me n => exact absurd rfl (hnot_kg me n)

private theorem mut_list_getElem_congr {α : Type} {l1 l2 : List α} (h : l1 = l2) (k : Nat)
    (hk1 : k < l1.length) (hk2 : k < l2.length) : l1[k] = l2[k] := by
  subst h; rfl

private def mutCliExecTarget
    (re : (FsPath → Option FsEntry) → LibsignalBinary.Proofs.Cli.ExtDepsTypes.CliCallVal →
      StoresState → List (BitVec 8) → List (BitVec 8) → HrmEval (StoresState × List (BitVec 8)))
    (cmd : Cmd) (tree0 : FsTree) (coins origStdin : List (BitVec 8)) :
    List (BitVec 8) × FsTree × Bool :=
  match parseCliAddress uuidTryParse (cmdAddrBytes cmd) with
  | none => ([], tree0, false)
  | some (pn, pd) =>
    if coins.length ≤ FILE_CAP ∧ cmdWithinStdinCap cmd origStdin = true then
      if cmdIsSend cmd = true ∧ maxPlaintextBytes < origStdin.length then ([], tree0, false)
      else match re tree0.entries (cmdToCallVal cmd pn pd) {} (cmdEffInput cmd origStdin) coins with
        | .panic => ([], tree0, true)
        | .err => ([], tree0, false)
        | .ok (st', out) => (out, commitStoresTree tree0 st', false)
    else ([], tree0, false)

private theorem mut_cliAbort_pre_align
    (re : (FsPath → Option FsEntry) → LibsignalBinary.Proofs.Cli.ExtDepsTypes.CliCallVal →
      StoresState → List (BitVec 8) → List (BitVec 8) → HrmEval (StoresState × List (BitVec 8)))
    (cmd : Cmd) (hnot_kg : ∀ me n, cmd ≠ .keygen me n)
    (fs0 : FsState) (coins origStdin : List (BitVec 8))
    {Q : Outcome → Prop} (hQ : Q (cliExecEval re cmd fs0 coins origStdin))
    (abortEnv : SepProp) (herr_stream : abortEnv ⊢ stderrStream []) :
    let v := mutValidArgvOfCmd cmd
    abortEnv ⊢
      (if LibsignalBinary.Proofs.Cli.MainExecMain3.cliMainWillPanic re v fs0.tree (some coins) origStdin
        then ⌜Q .aborted⌝ ∗ abortEnv else stderrStream []) := by
  dsimp only
  obtain ⟨_, hv_addr, hv_eff, hv_win, hv_send, hv_call⟩ := mutValidArgvOfCmd_props cmd origStdin hnot_kg
  unfold LibsignalBinary.Proofs.Cli.MainExecMain3.cliMainWillPanic; dsimp only [Option.getD]
  rw [hv_addr, hv_win, hv_send, hv_eff]
  unfold cliExecEval at hQ
  cases haddr : parseCliAddress uuidTryParse (cmdAddrBytes cmd) with
  | none =>
    simp only [Bool.false_eq_true, ↓reduceIte]; exact herr_stream
  | some p =>
    rcases p with ⟨pn, pd⟩; rw [haddr] at hQ; dsimp only at hQ ⊢; simp only [hv_call]
    by_cases hcap : coins.length ≤ FILE_CAP ∧ cmdWithinStdinCap cmd origStdin = true
    · rcases hcap with ⟨hc1, hc2⟩
      by_cases hover : cmdIsSend cmd = true ∧ maxPlaintextBytes < origStdin.length
      · have h2 : LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT < origStdin.length := hover.2
        simp only [hc1, hc2, hover.1, h2, decide_true, Bool.true_and,
          Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact herr_stream
      · have hn2 : ¬ (cmdIsSend cmd = true ∧
            LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT < origStdin.length) := hover
        have hsend_b : (cmdIsSend cmd && decide (LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT < origStdin.length)) = false := by
          cases hb : cmdIsSend cmd <;> simp [hb] at hn2 ⊢; exact hn2
        simp only [hc1, hc2, hover, hsend_b, decide_true, Bool.true_and,
          Bool.not_false, ↓reduceIte] at hQ ⊢
        cases hre : re fs0.tree.entries (cmdToCallVal cmd pn pd) {} (cmdEffInput cmd origStdin) coins with
        | panic =>
          have hre' : re fs0.entries (cmdToCallVal cmd pn pd) {} (cmdEffInput cmd origStdin) coins = .panic := hre
          rw [hre'] at hQ; simp only [HrmEval.isPanic, ↓reduceIte]
          exact pure_sepConj_intro_left hQ Entails.rfl
        | err | ok _ =>
          simp only [HrmEval.isPanic, Bool.false_eq_true, ↓reduceIte]; exact herr_stream
    · have hcap_b : (decide (coins.length ≤ FILE_CAP) && cmdWithinStdinCap cmd origStdin) = false := by
        by_cases hc1 : coins.length ≤ FILE_CAP
        · have hc2 : cmdWithinStdinCap cmd origStdin = false := by
            cases h : cmdWithinStdinCap cmd origStdin
            · rfl
            · exact False.elim (hcap ⟨hc1, h⟩)
          simp [hc1, hc2]
        · simp [hc1]
      simp only [hcap_b, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact herr_stream

private theorem mut_cliMainPost_align {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (re : (FsPath → Option FsEntry) → LibsignalBinary.Proofs.Cli.ExtDepsTypes.CliCallVal →
      StoresState → List (BitVec 8) → List (BitVec 8) → HrmEval (StoresState × List (BitVec 8)))
    (rp rs : Nat → Nat) (cmd : Cmd) (hnot_kg : ∀ me n, cmd ≠ .keygen me n) (fs0 : FsState)
    (coins origStdin : List (BitVec 8)) (pa sa : Nat) (rbOut : MachineRegs)
    {Q : Outcome → Prop} (hQ : Q (cliExecEval re cmd fs0 coins origStdin)) :
    let v := mutValidArgvOfCmd cmd
    let t := mutCliExecTarget re cmd fs0.tree coins origStdin
    (LibsignalBinary.Proofs.Cli.MainExec.cliMainPost m re rp rs v fs0.tree (some coins) origStdin
        [] [] pa sa rbOut ∗ emp ∗ emp) ⊢
      ∃ₛ code : Nat,
        ⌜code < 256 ∧ rbOut.x0 = BitVec.ofNat 64 code ∧
          Q (.exited code t.1 (fsViewOfEntries t.2.1.entries))⌝ ∗
        stdoutStream t.1 ∗ stderrStream [] ∗ fsTreeOwn .full t.2.1 := by
  dsimp only
  let bud (code : BitVec 64) (pa' sa' : Nat) : Prop :=
    pa - LibsignalBinary.Proofs.Cli.MainExec.mainValidPhys rp origStdin.length ≤ pa' ∧
    sa - LibsignalBinary.Proofs.Cli.MainExec.mainValidSlots rs origStdin.length ≤ sa' ∧
    rbOut.x0 = code
  have hmk : ∀ {Rest : SepProp} (code : Nat) (out : List (BitVec 8)) (tr : FsTree),
      code < 256 → rbOut.x0 = BitVec.ofNat 64 code →
      Q (.exited code out (fsView (fs0.setTree tr))) →
      (Rest ⊢ stdoutStream out ∗ stderrStream [] ∗ fsTreeOwn .full tr) →
      Rest ⊢ ∃ₛ c : Nat,
        ⌜c < 256 ∧ rbOut.x0 = BitVec.ofNat 64 c ∧
          Q (.exited c out (fsViewOfEntries tr.entries))⌝ ∗
        stdoutStream out ∗ stderrStream [] ∗ fsTreeOwn .full tr :=
    fun code out tr hc hr hq hsp =>
      have hfv : fsView (fs0.setTree tr) = fsViewOfEntries tr.entries :=
        fsView_eq_fsViewOfEntries (fs0.setTree tr)
      Entails.trans hsp (Entails.trans
        (pure_sepConj_intro_left (And.intro hc (And.intro hr (hfv ▸ hq))) Entails.rfl)
        (sepExists_intro (fun c =>
          ⌜c < 256 ∧ rbOut.x0 = BitVec.ofNat 64 c ∧
            Q (.exited c out (fsViewOfEntries tr.entries))⌝ ∗
          stdoutStream out ∗ stderrStream [] ∗ fsTreeOwn .full tr) code))
  obtain ⟨_, hv_addr, hv_eff, hv_win, hv_send, hv_call⟩ := mutValidArgvOfCmd_props cmd origStdin hnot_kg
  unfold LibsignalBinary.Proofs.Cli.MainExec.cliMainPost; unfold cliExecEval at hQ
  dsimp only [Option.getD, List.nil_append]
  rw [hv_addr, hv_eff, hv_win, hv_send]
  cases haddr : parseCliAddress uuidTryParse (cmdAddrBytes cmd) with
  | none =>
    have ht : mutCliExecTarget re cmd fs0.tree coins origStdin = ([], fs0.tree, false) := by
      simp [mutCliExecTarget, haddr]
    rw [ht]; rw [haddr] at hQ; dsimp only at hQ ⊢
    rw [sepExists_sepConj_left]; refine sepExists_elim fun pa' => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun sa' => ?_
    refine Entails.trans (by sep_cancel : _ ⊢ ⌜bud 2#64 pa' sa'⌝ ∗
      (stdoutStream [] ∗ stderrStream [] ∗ fsTreeOwn .full fs0.tree)) ?_
    exact pure_sepConj_elim_left fun ⟨_, _, hr0⟩ => hmk 2 [] fs0.tree (by decide) hr0 hQ Entails.rfl
  | some p =>
    rcases p with ⟨pn, pd⟩; rw [haddr] at hQ; dsimp only at hQ ⊢; rw [hv_call]
    by_cases hcap : coins.length ≤ FILE_CAP ∧ cmdWithinStdinCap cmd origStdin = true
    · simp only [hcap.1, hcap.2, and_self, ↓reduceDIte, ↓reduceIte] at hQ ⊢
      by_cases hover : cmdIsSend cmd = true ∧ maxPlaintextBytes < origStdin.length
      · have ht : mutCliExecTarget re cmd fs0.tree coins origStdin = ([], fs0.tree, false) := by
          simp [mutCliExecTarget, haddr, hcap.1, hcap.2, hover.1, hover.2]
        have hover2 : LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT < origStdin.length := hover.2
        rw [ht]; simp only [hover.1, hover.2, hover2, and_self, ↓reduceIte] at hQ ⊢
        rw [sepExists_sepConj_left]; refine sepExists_elim fun pa' => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun sa' => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun cPtr => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun stdinRem => ?_
        refine Entails.trans (by sep_cancel : _ ⊢ ⌜bud 1#64 pa' sa'⌝ ∗
          (stdoutStream [] ∗ stderrStream [] ∗ fsTreeOwn .full fs0.tree)) ?_
        exact pure_sepConj_elim_left fun ⟨_, _, hr0⟩ => hmk 1 [] fs0.tree (by decide) hr0 hQ Entails.rfl
      · have hnover' : ¬ (cmdIsSend cmd = true ∧
            LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT < origStdin.length) := hover
        simp only [hover, hnover', ↓reduceIte] at hQ ⊢
        cases hre : re fs0.tree.entries (cmdToCallVal cmd pn pd) {} (cmdEffInput cmd origStdin) coins with
        | panic =>
          exact (AtomSep.sepConj_elim_left _ _).trans (false_elim _)
        | err =>
          have ht : mutCliExecTarget re cmd fs0.tree coins origStdin = ([], fs0.tree, false) := by
            simp [mutCliExecTarget, haddr, hcap.1, hcap.2, hover, hre]
          have hre' : re fs0.entries (cmdToCallVal cmd pn pd) {} (cmdEffInput cmd origStdin) coins = .err := hre
          rw [ht]; rw [hre'] at hQ; dsimp only at hQ
          rw [sepExists_sepConj_left]; refine sepExists_elim fun pa' => ?_
          rw [sepExists_sepConj_left]; refine sepExists_elim fun sa' => ?_
          rw [sepExists_sepConj_left]; refine sepExists_elim fun np' => ?_
          rw [sepExists_sepConj_left]; refine sepExists_elim fun tp' => ?_
          rw [sepExists_sepConj_left]; refine sepExists_elim fun stdinRem => ?_
          refine Entails.trans (by sep_cancel : _ ⊢ ⌜bud 1#64 pa' sa'⌝ ∗
            (stdoutStream [] ∗ stderrStream [] ∗ fsTreeOwn .full fs0.tree)) ?_
          exact pure_sepConj_elim_left fun ⟨_, _, hr0⟩ => hmk 1 [] fs0.tree (by decide) hr0 hQ Entails.rfl
        | ok val =>
          rcases val with ⟨st', out⟩
          have ht : mutCliExecTarget re cmd fs0.tree coins origStdin =
              (out, commitStoresTree fs0.tree st', false) := by
            simp [mutCliExecTarget, haddr, hcap.1, hcap.2, hover, hre]
          have hre' : re fs0.entries (cmdToCallVal cmd pn pd) {} (cmdEffInput cmd origStdin) coins = .ok (st', out) := hre
          rw [ht]; rw [hre'] at hQ; dsimp only at hQ
          rw [sepExists_sepConj_left]; refine sepExists_elim fun pa' => ?_
          rw [sepExists_sepConj_left]; refine sepExists_elim fun sa' => ?_
          rw [sepExists_sepConj_left]; refine sepExists_elim fun np' => ?_
          rw [sepExists_sepConj_left]; refine sepExists_elim fun tp' => ?_
          rw [sepExists_sepConj_left]; refine sepExists_elim fun stdinRem => ?_
          refine Entails.trans (by sep_cancel : _ ⊢ ⌜bud 0#64 pa' sa'⌝ ∗
            (stdoutStream out ∗ stderrStream [] ∗ fsTreeOwn .full (commitStoresTree fs0.tree st'))) ?_
          exact pure_sepConj_elim_left fun ⟨_, _, hr0⟩ =>
            hmk 0 out (commitStoresTree fs0.tree st') (by decide) hr0 hQ Entails.rfl
    · have ht : mutCliExecTarget re cmd fs0.tree coins origStdin = ([], fs0.tree, false) := by
        simp [mutCliExecTarget, haddr, hcap]
      rw [ht]; simp only [hcap, ↓reduceDIte, ↓reduceIte] at hQ ⊢
      rw [sepExists_sepConj_left]; refine sepExists_elim fun pa' => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun sa' => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun stdinRem => ?_
      refine Entails.trans (by sep_cancel : _ ⊢ ⌜bud 2#64 pa' sa'⌝ ∗
        (stdoutStream [] ∗ stderrStream [] ∗ fsTreeOwn .full fs0.tree)) ?_
      exact pure_sepConj_elim_left fun ⟨_, _, hr0⟩ => hmk 2 [] fs0.tree (by decide) hr0 hQ Entails.rfl

set_option maxHeartbeats 400000 in
private theorem mut_cli_run_adequacy
    (i : Inputs) (cmd : Cmd) (coins : List (BitVec 8))
    (hargv : i.argv = cmd.argv)
    (hnot_kg : ∀ me n, cmd ≠ .keygen me n)
    (hascii : ∀ a ∈ i.argv, PrintableAsciiArg a)
    (hfit : ArgvFitsInitialStack i.argv)
    (hdirs : ∀ d ∈ i.dirs, CryptoVerification.SignalSession.LoadablePath d)
    (hfiles : ∀ f ∈ i.files, LibsignalBinary.Proofs.SignalSession.Cli.Parity.LoadableFile f)
    (hcoins_ent : (initFsState (cliProcessInputs i)).entries
      (normalizePath (cStringOfBytes LibsignalBinary.Proofs.Cli.MainExecDefs.coinsPathBytes)) =
      some (.file coins))
    (hpre : cliExecPre (cliRunDom mutHops) (cliRunEval mutHops) cmd
      (initFsState (cliProcessInputs i)).tree coins i.stdin) :
    let fs0 := initFsState (cliProcessInputs i)
    OutcomeOrExcusedAbort (CliReachesSampleNttStuck mutantCliElfImage)
      (cliRun mutantCliElfImage) i
      (· = cliExecEval (cliRunEval mutHops) cmd fs0 coins i.stdin) := by
  intro fs0
  let t := mutCliExecTarget (cliRunEval mutHops) cmd fs0.tree coins i.stdin
  let Q0 : Outcome → Prop := (· = cliExecEval (cliRunEval mutHops) cmd fs0 coins i.stdin)
  have hQ0 : Q0 (cliExecEval (cliRunEval mutHops) cmd fs0 coins i.stdin) := rfl
  obtain ⟨_, hwf, hentry, hphdr, hphent, hphnum, hbrk⟩ := mutantCliElfImage_spec_all
  obtain ⟨sBase, hloadBase⟩ := cli_loadState_ok hwf hbrk hascii hfit hdirs hfiles
  have hwf' := (cli_loadState_sp_and_cap hbrk hascii hfit hloadBase).1
  obtain ⟨hb_min, hb_lim⟩ :=
    brk_bounds_of_wellFormed hwf' hentry mutantCliBinStartupPlacement.entry_ge_mmap_min hbrk
  let onExit := fun out => ∃ o, Q0 o ∧ OutcomeMatchesProcess o out
  let muslDeps := cliMuslAllocDepsGib2 onExit mutantCliBinStartupPlacement.cliAll
    mutantCliBinStartupPlacement.sym_errno
  refine sampleNttStuckAdequacyDet_holds mutantCliElfImage mutantPl i Q0
    (fun _ _ h1 h2 => h1.trans h2.symm)
    (fun cpu _ _ => loadState_ok_of_baseline hloadBase cpu) mutantCliElf_symtab ?_
  intro cpu s0 hvalid hauxv hload
  refine cli_mutant_start_execAt_of_mallocng .gib2
    (finalOut := t.1) (finalTree := t.2.1) mutantCliBinStartupPlacement
    mutantCliBinTlsLayout hentry hphdr hphent hphnum hbrk hascii hfit hvalid hauxv hload
    (loadState_carve_of_baseline (fun sB hB => mutantCliBin_carve_static mutantCliElfImage_parse hB) hload)
    mutantCliBin_core_loaded_ok mutantCliBin_startupCli_loaded_ok mutantCliBin_writable_ok
    (cliMkMallocngGib2 mutantHplStart s0.sp i Q0 0x200040#64 9)
    (fun γ => by
      have hc := mkMallocngIfaceGib2_ctx_of_loaded mutantCliBinStartupPlacement.mallocng muslDeps
        (execveAuxvPtr s0.sp (cliInputs0 i))
        (transparentAuxvEntries (cliInputs0 i) 0x200040#64 56 9 0x241ac0#64)
        (transparentRandomAddr (cliInputs0 i)) (cliInputs0 i).init.auxv.randomBytes 0#8 γ
      rw [cliMuslAllocDepsGib2_ctx] at hc; exact hc)
    (by
      have hinit := mkMallocngIfaceGib2_init_heapCore mutantCliBinStartupPlacement.mallocng muslDeps
        (execveAuxvPtr s0.sp (cliInputs0 i))
        (transparentAuxvEntries (cliInputs0 i) 0x200040#64 56 9 0x241ac0#64)
        (transparentRandomAddr (cliInputs0 i)) (cliInputs0 i).init.auxv.randomBytes 0#8
        mutantCliElfImage.brkStart (2 ^ 30) 130800 hb_min hb_lim
        (by decide : 2 ^ 30 ≤ AtomSep.VaGranularity.gib2.slotBytes)
      refine Entails.trans (sepConj_mono_left (cliShaHwStorageInv mutantPl) hinit) ?_
      refine Entails.trans (bupd_frame_r _ (cliShaHwStorageInv mutantPl)) (bupd_mono ?_)
      rw [sepExists_sepConj_left]; exact Entails.rfl)
    ?_
  intro γ lseFlag featWord _hnz
  let tp := copyTlsTp8 (mutantPl.atomAddr builtin_tlsAtom.id)
  let m := cliMkMallocngGib2 mutantHplStart s0.sp i Q0 0x200040#64 9 γ
  let mainCtx := CliMainStartupCtx m
    (mutantCliBinLoadedCtx ∗ SampleNttExcuseCtx onExit mutantPl)
    s0.sp i 0x200040#64 0x241ac0#64 tp 9 lseFlag featWord
  let abortEnv := CliAbortEnv mutantPl tp mutantCliBinPtTlsInitBytes
  let abortTidEnv := CliAbortTidEnv mutantPl Q0 tp mutantCliBinPtTlsInitBytes
  have hload_proj : mainCtx ⊢ mutantCliBinLoadedCtx := by
    dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
  have hstatic := Entails.trans hload_proj mutantCliBin_nonProtocol_loaded_ok
  have hcli_ctx : mainCtx ⊢ CliAllLoadedCtx mutantPl := nonProtocol_to_cliAll hstatic
  have hrt_ctx : mainCtx ⊢ RuntimeLoadedCtx mutantPl := nonProtocol_to_runtime hstatic
  have hw_ctx : mainCtx ⊢ WireLoadedCtx mutantPl := nonProtocol_to_wire hstatic
  have hm_ctx : mainCtx ⊢ m.Ctx := mainCtx_to_mCtx
  have hextP := mut_extProtocol_holds (sp0 := s0.sp) (i := i) (Q := Q0) (γ := γ)
    (lseFlag := lseFlag) (featWord := featWord)
  obtain ⟨hpExt, hsExt, hs⟩ := mut_extStoresSpqr_holds (sp0 := s0.sp) (i := i) (Q := Q0) (γ := γ)
    (lseFlag := lseFlag) (featWord := featWord)
  have hleaf := LibsignalBinary.Proofs.Cli.Stores1.cliMainRunLeafDeps_mk
    mutantHplStart.cliAll.parse (cliAllLoadedCtx_to_parse hcli_ctx) hpExt
    mutantHplStart.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx) hsExt
    fun s dP nP dqD dqN d n pa sa =>
      LibsignalBinary.Proofs.Cli.Parse.path_stores_ok m s dP nP dqD dqN d n pa sa
        mutantHplStart.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx) hrt_ctx hm_ctx
  obtain ⟨hstk_init, hstk_dec, hstk_rt⟩ := hrmStack_bounds m mutPops mutSops
  have hhrm_ctx : mainCtx ⊢ LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliHrmLoadedCtx mutantPl :=
    Entails.trans hload_proj mutantCliBin_cliHrm_loaded_ok
  have hhinit_ctx : mainCtx ⊢ LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliHandshakeInitCodeCtx mutantPl :=
    Entails.trans hload_proj mutantCliBin_cliHandshakeInit_loaded_ok
  have htry_ctx : mainCtx ⊢ LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliTryDecryptCodeCtx mutantPl :=
    Entails.trans hload_proj mutantCliBin_cliTryDecrypt_loaded_ok
  have hpool_hs : LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a.HandshakeSmallPool
      onExit mutantPl mainCtx m :=
    LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a.handshakeSmallPool_withFrame
      (LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a.handshakeSmallPool_of_mkMallocngIface
        mutantCliBinFullPlacement.mallocng _ _ _ _ _ 0#8 γ
        mutantHplStart.cliAll.hrm mutantWireSatisfies hhrm_ctx
        hw_ctx hrt_ctx hm_ctx)
      (cliShaHwStorageInv mutantPl) mutantHplStart.cliAll.hrm mutantWireSatisfies hw_ctx hrt_ctx
  have hpool_rt : LibsignalBinary.Proofs.Cli.Ratchet.RatchetSmallPool onExit mutantPl mainCtx m :=
    LibsignalBinary.Proofs.Cli.Ratchet.ratchetSmallPool_withFrame
      (LibsignalBinary.Proofs.Cli.Ratchet.ratchetSmallPool_of_mkMallocngIface
        mutantCliBinFullPlacement.mallocng _ _ _ _ _ 0#8 γ
        mutantHplStart.cliAll.hrm hhrm_ctx hrt_ctx hm_ctx)
      (cliShaHwStorageInv mutantPl)
  have hhs_c := LibsignalBinary.Proofs.Cli.Handshake.cliHandshakeContracts_ok m hpool_hs
    realCrypto.F realPqxdhPrims.K mutPops mutSops mutHops (CliAbortRunEnv abortTidEnv)
    mutantHplStart.cliAll.hrm mutantCliBinFullPlacement.ndef_memcpy
    hhrm_ctx hhinit_ctx htry_ctx hm_ctx hextP hs
    (cliAbortRunEnv_with_fsTree abortTidEnv) rfl rfl rfl rfl
    (Nat.le_refl _) (Nat.le_refl _) hstk_init
    (fun _ => Nat.le_max_left _ _) (fun _ => Nat.le_max_left _ _) hstk_dec
  have hrt_c := LibsignalBinary.Proofs.Cli.Ratchet.cliRatchetContracts_ok m hpool_rt
    realCrypto.F realPqxdhPrims.K mutPops mutSops mutHops (CliAbortRunEnv abortTidEnv)
    mutantHplStart.cliAll.hrm mutantCliBinFullPlacement.ndef_memcpy
    hhrm_ctx htry_ctx hm_ctx hextP hs
    (cliAbortRunEnv_with_fsTree abortTidEnv) rfl rfl rfl rfl
    (fun _ => Nat.le_max_right _ _) (fun _ => Nat.le_max_right _ _) hstk_rt
  have hrm : CliHrmContracts onExit mutantPl mainCtx m mutHops (CliAbortRunEnv abortTidEnv) :=
    ⟨hhs_c.initiate_ok, hhs_c.decrypt_prekey_ok, hrt_c.encrypt_ok, hrt_c.decrypt_signal_ok⟩
  have hmain_deps : MainCalleeDeps onExit mutantPl mainCtx m
      (LibsignalBinary.Proofs.Cli.MainExec.BoundedRunDom (cliRunDom mutHops))
      (cliRunEval mutHops) (cliRunPhys mutPops mutHops) (cliRunSlots mutPops mutHops)
      (cliRunStack m mutPops mutHops) (CliAbortRunEnv abortTidEnv) :=
    { placement := mutantHplStart.cliAll, loadedCtx := hcli_ctx
      mainCode := Entails.trans (nonProtocol_to_core hstatic)
        (by unfold LibsignalBinary.Proofs.LinkBase.LibsignalCliCoreLoaded
              LibsignalBinary.Proofs.Cli.Base.CliLoadedCtx; sep_cancel)
      runtime := mutantRuntimeSatisfies
      runtimeCtx := hrt_ctx, mallocCtx := hm_ctx, address_ok := hleaf.cli_address_ok
      run_ok := fun sr cp sp ip np di df dt ent c st inp tp pa sa =>
        LibsignalBinary.Proofs.Cli.MainRun.cli_run_ok m mutPops mutHops hextP hleaf hrm
          mutantHplStart.cliAll hcli_ctx hrt_ctx hm_ctx sr cp sp ip np di df dt ent c st inp tp pa sa }
  let v := mutValidArgvOfCmd cmd
  let pairs := transparentArgvPairs (cliInputs0 i)
  refine ⟨LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec m
      (LibsignalBinary.Proofs.Cli.MainExec.BoundedRunDom (cliRunDom mutHops)) (cliRunEval mutHops)
      (cliRunPhys mutPops mutHops) (cliRunSlots mutPops mutHops) (cliRunStack m mutPops mutHops)
      abortTidEnv (execveArgvPtr s0.sp) v pairs fs0.tree (some coins) i.stdin [] [] (2 ^ 30) 130800,
    true, emp,
    LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec_frameX30 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _,
    ?_,
    LibsignalBinary.Proofs.Cli.MainExec.cli_exec_main_ok hmain_deps
      (execveArgvPtr s0.sp) v pairs fs0.tree (some coins) i.stdin [] []
      (2 ^ 30) 130800 (cliAbortTidEnv_to_runEnv abortTidEnv),
    ?_, ?_⟩
  · dsimp only [LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec]; unfold mainStackNeed cliRunStack
    have := m.mallocStackNeed_le; have := m.reallocStackNeed_le; have := m.freeStackNeed_le
    change _ ≤ 6283264
    have hsm : 143152 + mutPops.callStack + mutHrmStk ≤ 6283264 := cli_stack_main_le
    have hhs : mutHops.hrmStack = mutHrmStk := rfl; rw [hhs]; omega
  · intro rb_in hx0 hx1
    obtain ⟨_, hsp_eq, _, _⟩ := cli_loadState_sp_and_cap hbrk hascii hfit hload
    have htail_bnd : (execveArgvPtr s0.sp + 8#64).toNat + 8 * pairs.length ≤ 2 ^ 64 := by
      rw [hsp_eq]; exact transparent_argvPtr_tail_bound (cliInputs0_valid hascii hfit)
    obtain ⟨hv_raw, hv_addr, hv_eff, hv_win, hv_send, hv_call⟩ := mutValidArgvOfCmd_props cmd i.stdin hnot_kg
    have hplen : pairs.length = v.rawArgs.length := by
      rw [hv_raw, ← hargv]; exact transparentArgvPairs_cliInputs0_length i
    have hpbs : ∀ k (hk : k < pairs.length) (_ : k < v.rawArgs.length),
        pairs[k].2 = bytesOfString v.rawArgs[k] :=
      fun k hk hk' => by
        rw [transparentArgvPairs_cliInputs0_snd i k hk]
        exact congrArg bytesOfString (mut_list_getElem_congr (hargv.trans hv_raw.symm) k
          (transparentArgvPairs_cliInputs0_length i ▸ hk) hk')
    have hpa_ok :
        LibsignalBinary.Proofs.Cli.MainExec.mainValidPhys (cliRunPhys mutPops mutHops) i.stdin.length ≤
          2 ^ 30 :=
      mainValidPhys_default_le mutPops mutSops mutHrmStk cliOtrMaxPhys cli_otr_phys_le
        cli_phys_gib2_le i.stdin.length
    have hsa_ok :
        LibsignalBinary.Proofs.Cli.MainExec.mainValidSlots (cliRunSlots mutPops mutHops) i.stdin.length ≤
          130800 :=
      mainValidSlots_default_le mutPops mutSops mutHrmStk cliOtrMaxSlots cli_otr_slots_le
        cli_slots_gib2_le i.stdin.length
    have hcoins_tv : LibsignalBinary.Proofs.Cli.MainExecMain2.CoinsTreeValid
        fs0.tree (some coins) := by
      have hstd := LibsignalBinary.Proofs.Cli.MainBridge1.StdFsTree.initFsState
        (cliProcessInputs i)
      have hnorm : normalizePath (cStringOfBytes LibsignalBinary.Proofs.Cli.MainExecDefs.coinsPathBytes) =
          ["coins"] := by decide
      have hstr : cStringOfBytes LibsignalBinary.Proofs.Cli.MainExecDefs.coinsPathBytes = "coins" := by
        decide
      have hnorm' : normalizePath "coins" = ["coins"] := by decide
      have hcoins' : fs0.tree.entries ["coins"] = some (.file coins) :=
        hnorm ▸ hcoins_ent
      have hnd : fs0.tree.entries ["coins"] ≠ some .dir := by
        intro hd; rw [hcoins'] at hd; cases hd
      have hres := hstd.resolveAtPath_single (s := "coins")
        LibsignalBinary.Proofs.Cli.MainBridge2.validComp_rootFiles.2.2.2 hnd
      dsimp only [LibsignalBinary.Proofs.Cli.MainExecMain2.CoinsTreeValid]
      refine ⟨hcoins_ent, ?_, ?_⟩
      · rw [hstr, hnorm']; exact congrArg AtomSep.fsResolveTargetIno? hres
      · rw [hnorm]; exact (hstd.fsTreePathHasMode_file hcoins').1
    have hpre_v : ∀ pn pd, parseCliAddress uuidTryParse v.addrBytes = some (pn, pd) →
        coins.length ≤ FILE_CAP →
        LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap v i.stdin = true →
        ¬ (LibsignalBinary.Proofs.Cli.MainExec.validIsSend v = true ∧
           LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT < i.stdin.length) →
        LibsignalBinary.Proofs.Cli.MainExec.BoundedRunDom (cliRunDom mutHops) fs0.tree
          (v.toCallVal pn pd) {} (LibsignalBinary.Proofs.Cli.MainExec.validEffInput v i.stdin) coins ∧
        (∀ st' out, cliRunEval mutHops fs0.entries (v.toCallVal pn pd) {}
          (LibsignalBinary.Proofs.Cli.MainExec.validEffInput v i.stdin) coins = .ok (st', out) →
          CommitStoresValid fs0.tree st') := by
      intro pn pd had hcf hwin hnover
      have heff_le : (LibsignalBinary.Proofs.Cli.MainExec.validEffInput v i.stdin).length ≤ 2097152 := by
        have hgen : ∀ w : LibsignalBinary.Proofs.Cli.MainExec.ValidCliArgv,
            LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap w i.stdin = true →
            (LibsignalBinary.Proofs.Cli.MainExec.validEffInput w i.stdin).length ≤ 2097152 := by
          intro w hw
          cases w <;> simp only [LibsignalBinary.Proofs.Cli.MainExec.validEffInput,
            LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap, decide_eq_true_eq] at hw ⊢
          · decide
          · change i.stdin.length ≤ 1048576 at hw; omega
          · change i.stdin.length ≤ 1048576 at hw; omega
        exact hgen v hwin
      rw [hv_addr] at had; rw [hv_win] at hwin; rw [hv_send] at hnover; rw [hv_call, hv_eff]
      have hp := hpre pn pd had hcf hwin hnover
      exact ⟨⟨hv_eff ▸ heff_le, hp.1⟩, hp.2⟩
    rw [sepConj_emp]
    dsimp only [LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec, Option.getD, CliMainSpatialPre,
      VaGranularity.initSupply, ↓reduceIte]
    refine pure_sepConj_intro_left
      ⟨hx0, hx1, hplen, hpbs, by rwa [hv_raw, ← hargv], by rwa [hv_raw, ← hargv], htail_bnd,
        hcoins_tv, hpa_ok, hsa_ok, hpre_v⟩ ?_
    have hfd_join : (fdCredit 1 ∗ fdCredit (FsState.maxOpenFds - 4)) ⊢
        fdCredit (FsState.maxOpenFds - 3) := by
      rw [← fdCredit_add]; exact Entails.rfl
    have hab_al := mut_cliAbort_pre_align (cliRunEval mutHops) cmd hnot_kg fs0 coins i.stdin hQ0
      abortEnv (by dsimp only [abortEnv, CliAbortEnv]; sep_cancel)
    refine Entails.trans (sepConj_mono
      (by sep_rw [LibsignalBinary.Proofs.Spqr.Gf16Accel.spqrOnceStorageInv_of_init mutantPl]
          sep_rw [hfd_join]
          dsimp only [CliHwStorageInv]; sep_cancel : _ ⊢
        LibsignalBinary.Proofs.Cli.MainExecParse1.CliArgvCstrsOwn (execveArgvPtr s0.sp + 8#64) pairs ∗
          LibsignalBinary.Proofs.Cli.Coins.CoinsGlobalsOwn mutantPl 1#64 0 ∗
          stdinStream i.stdin ∗ CliHwStorageInv mutantPl ∗ fdCredit (FsState.maxOpenFds - 3) ∗
          fsTreeOwn .full fs0.tree ∗ stdoutStream [] ∗ m.Heap (2 ^ 30) 130800) hab_al) ?_
    dsimp only [v, abortEnv, abortTidEnv, CliAbortTidEnv]
    repeat rw [AtomSep.sepConj_assoc]
    exact Entails.rfl
  · intro _ rb_out _ _ _
    exact mut_cliMainPost_align m (cliRunEval mutHops) (cliRunPhys mutPops mutHops)
      (cliRunSlots mutPops mutHops) cmd hnot_kg fs0 coins i.stdin (2 ^ 30) 130800 rb_out hQ0

/-! ## 4. Clause 2: Real-ELF `init <B> bundle` with `FsReadEquiv` Framing -/

private noncomputable def cleanHops :=
  defaultHrmModelOps cliProtocolOps cliStoresSpqrOps (hrmStackMax cliProtocolOps cliStoresSpqrOps)

private theorem cliRun_init_mut_eq_clean (tree : FsTree) (entries : FsPath → Option FsEntry)
    (peer : Address) (dir : String) (pn : List (BitVec 8)) (pd : BitVec 8)
    (st : StoresState) (inp coins : List (BitVec 8)) :
    cliRunDom mutHops tree (cmdToCallVal (.init peer dir) pn pd) st inp coins =
      cliRunDom cleanHops tree (cmdToCallVal (.init peer dir) pn pd) st inp coins ∧
    cliRunEval mutHops entries (cmdToCallVal (.init peer dir) pn pd) st inp coins =
      cliRunEval cleanHops entries (cmdToCallVal (.init peer dir) pn pd) st inp coins :=
  ⟨rfl, rfl⟩

private theorem mutantCliElf_clause2
    (X : UnreachedPqxdhPrimitives) (st : PqParty)
    (hdom : PqxdhPartyInSpecDomain realPEParams st)
    (_hA : st.party = .A) (hs_none : st.session = none)
    (b : PreKeyBundleFields) (t : List.Vector (BitVec 8) initiateTapeLen) (i₂ : Inputs)
    (hfs2 : InputsFsValid i₂)
    (hargv : (pqInitInputs realPEParams st b t).argv = i₂.argv)
    (hstdin : (pqInitInputs realPEParams st b t).stdin = i₂.stdin)
    (heq : FsReadEquiv (initFsState (cliProcessInputs (pqInitInputs realPEParams st b t)))
      (initFsState (cliProcessInputs i₂))) :
    let i₁ := pqInitInputs realPEParams st b t
    OutcomeOrExcusedAbort (CliReachesSampleNttStuckKeygen mutantCliElfImage)
      (cliRun mutantCliElfImage) i₂
      (OutcomeDirReadEquiv (filesOf i₁.files) (filesOf i₂.files)
        (pqxdhExpectedOutcome realPEParams i₁ (pqInitModel X realPEParams st b t))) := by
  intro i₁
  let aA := partyAddress .A
  let aB := partyAddress .B
  have hpair := validAddressPair_partyAddress
  have hdomFor := pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr hdom
  let cmd := Cmd.init (addrOfParty aA aB st.party.other) bundleDir
  have hi₁_eq : i₁ = pqInitInputsFRawFor realPEParams aA aB st
      ((publicBundleOf b).files bundleDir) t := by
    dsimp only [i₁, aA, aB]
    rw [← pqInitInputsFor_partyAddress]
    rfl
  obtain ⟨hcap, hparse⟩ := publicBundleOf_withinCap_and_parse b
  obtain ⟨hpre_clean, hev_clean⟩ := cliExec_initFiles_for cliProtocolFullLawsFor_holds
    (LibsignalBinary.Proofs.Cli.HandshakeInitiate0.handshakeInitPhys cliProtocolOps cliStoresSpqrOps)
    (LibsignalBinary.Proofs.Cli.HandshakeInitiate0.handshakeInitSlots cliProtocolOps cliStoresSpqrOps)
    (fun n => Nat.max
      (LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0.handshakeDecPrekeyPhys cliProtocolOps cliStoresSpqrOps n)
      (LibsignalBinary.Proofs.Cli.RatchetDefs.ratchetPhys cliProtocolOps cliStoresSpqrOps n))
    (fun n => Nat.max
      (LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0.handshakeDecPrekeySlots cliProtocolOps cliStoresSpqrOps n)
      (LibsignalBinary.Proofs.Cli.RatchetDefs.ratchetSlots cliProtocolOps cliStoresSpqrOps n))
    (hrmStackMax cliProtocolOps cliStoresSpqrOps)
    X hpair hdomFor hs_none
    (LibsignalBinary.Proofs.Cli.MainBridge2.bundleFilesFlat_publicBundle b) hcap hparse t
  have hpre_mut1 : cliExecPre (cliRunDom mutHops) (cliRunEval mutHops) cmd
      (initFsState (cliProcessInputs i₁)).tree t.toList [] := by
    rw [hi₁_eq]
    intro pn pd hp hc hw hns
    have h1 := hpre_clean pn pd hp hc hw hns
    rw [(cliRun_init_mut_eq_clean _ (fun _ => none) _ _ pn pd {} _ t.toList).1,
        (cliRun_init_mut_eq_clean (initFsState (cliProcessInputs (pqInitInputsFRawFor realPEParams aA aB st
          ((publicBundleOf b).files bundleDir) t))).tree _ _ _ pn pd {} _ t.toList).2]
    exact h1
  have hev_mut1 : cliExecEval (cliRunEval mutHops) cmd
      (initFsState (cliProcessInputs i₁)) t.toList [] =
      pqxdhExpectedOutcome realPEParams i₁ (pqInitModel X realPEParams st b t) := by
    rw [hi₁_eq]
    have heq_eval :
        cliExecEval (cliRunEval mutHops) cmd
          (initFsState (cliProcessInputs (pqInitInputsFRawFor realPEParams aA aB st
            ((publicBundleOf b).files bundleDir) t)))
          t.toList [] =
        cliExecEval (cliRunEval cleanHops) cmd
          (initFsState (cliProcessInputs (pqInitInputsFRawFor realPEParams aA aB st
            ((publicBundleOf b).files bundleDir) t)))
          t.toList [] := by
      unfold cliExecEval
      cases parseCliAddress uuidTryParse (cmdAddrBytes cmd) with
      | none => rfl
      | some p =>
        rcases p with ⟨pn, pd⟩
        dsimp only
        rw [(cliRun_init_mut_eq_clean ({} : FsState).tree _ _ _ pn pd {} _ t.toList).2]
    have hev_clean' :
        cliExecEval (cliRunEval cleanHops) cmd
          (initFsState (cliProcessInputs (pqInitInputsFRawFor realPEParams aA aB st
            ((publicBundleOf b).files bundleDir) t)))
          t.toList [] =
        pqxdhExpectedOutcomeFor realPEParams aA aB
          (pqInitInputsFRawFor realPEParams aA aB st
            ((publicBundleOf b).files bundleDir) t)
          (LibsignalBinary.Proofs.Cli.AddressParamDefs.pqInitModelFor X realPEParams st b t) :=
      hev_clean
    rw [heq_eval, hev_clean']
    have hmod_eq := pqInitModelFor_eq X realPEParams st b t
    have hout_eq := pqxdhExpectedOutcomeFor_partyAddress realPEParams
      (pqInitInputsFRawFor realPEParams aA aB st
        ((publicBundleOf b).files bundleDir) t)
      (pqInitModel X realPEParams st b t)
    rw [hmod_eq, hout_eq]
  have hcoins1 : (initFsState (cliProcessInputs i₁)).entries
      (normalizePath (cStringOfBytes LibsignalBinary.Proofs.Cli.MainExecDefs.coinsPathBytes)) =
      some (.file t.toList) := by
    rw [hi₁_eq]
    exact pqInputsFor_coins_entry realPEParams hpair st cmd
      (LibsignalBinary.Proofs.Cli.MainBridge2.bundleFilesFlat_publicBundle b) t.toList []
  have hcoins2 := fsReadEquiv_coins_entry heq hcoins1
  have hstdin1 : i₁.stdin = [] := rfl
  have hstdin2 : i₂.stdin = [] := hstdin.symm.trans hstdin1
  have ⟨hpre2, hequiv⟩ := cliExec_fsReadEquiv_transfer (pops := mutPops) (sops := mutSops)
    (LibsignalBinary.Proofs.Cli.HandshakeInitiate0.handshakeInitPhys mutPops mutSops)
    (LibsignalBinary.Proofs.Cli.HandshakeInitiate0.handshakeInitSlots mutPops mutSops)
    (fun n => Nat.max
      (LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0.handshakeDecPrekeyPhys mutPops mutSops n)
      (LibsignalBinary.Proofs.Cli.RatchetDefs.ratchetPhys mutPops mutSops n))
    (fun n => Nat.max
      (LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0.handshakeDecPrekeySlots mutPops mutSops n)
      (LibsignalBinary.Proofs.Cli.RatchetDefs.ratchetSlots mutPops mutSops n))
    mutHrmStk (Or.inl ⟨addrOfParty aA aB st.party.other, rfl⟩)
    (LibsignalBinary.Proofs.Cli.MainBridge1.StdFsTree.initFsState _)
    (LibsignalBinary.Proofs.Cli.MainBridge1.StdFsTree.initFsState _)
    heq hpre_mut1
  obtain ⟨hdirs2, hfiles2⟩ := (inputsFsValid_iff_loadable i₂).mp hfs2
  obtain ⟨hascii1, hfit1, _⟩ := pqCmd_argv_valid_for (validCliAddress_of_pair hpair st.party.other) cmd (Or.inl rfl)
  have hargv1 : i₁.argv = cmd.argv := by
    dsimp only [i₁, pqInitInputs, CryptoVerification.SignalSession.pqInputs, cmd, aA, aB]
    rw [addrOfParty_partyAddress]
  have hargv2 : i₂.argv = cmd.argv := hargv.symm.trans hargv1
  have hrun := mut_cli_run_adequacy i₂ cmd t.toList hargv2
    (fun _ _ h => by dsimp only [cmd] at h; cases h)
    (hargv2 ▸ hascii1) (hargv2 ▸ hfit1) hdirs2 hfiles2 hcoins2
    (hstdin2 ▸ hpre2)
  refine outcomeOrExcusedAbort_mono_exc hrun (fun o ho => ?_) cliReachesSampleNttStuck_to_keygen
  rw [fsView_initFsState, fsView_initFsState] at hequiv
  rw [ho, hstdin2, ← hev_mut1]
  exact hequiv

/-! ## 5. Clause 3: Real-ELF Forged Whisper `recv` Acceptance -/

private theorem spqr_recv_forgedPqRatchet_ok_gen (F : CryptoGames.LibsignalSession.ShaCompress)
    (K : MlKem) (pqrKey : BitVec 256) :
    ∃ st', recv (spqrDeps F K) (spqrHkdfWith F)
        (spqrV1Init F K .a2b pqrKey) forgedPqRatchet = .ok { state := st', key := some [] } := by
  obtain ⟨stInit, hinit_ok, hst_eq, _⟩ := spqrV1Init_eq F K .a2b pqrKey
  rw [hst_eq]
  have hinit_v1 : ∃ v1pb : V1State,
      (spqrDeps F K).initV1Inner .a2b (keyToBytes32 pqrKey) = .ok v1pb := by
    unfold spqrDeps CryptoVerification.LibsignalSpqrV1.States.init_a
      CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.new
      CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.KeysUnsampled.new
      CryptoVerification.LibsignalSpqrV1.spqrAuthApi
    exact ⟨_, rfl⟩
  obtain ⟨v1pb, hv1⟩ := hinit_v1
  let vn : VersionNegotiationPB :=
    { authKey := keyToBytes32 pqrKey
      direction := Direction.a2b.toI32
      minVersion := CryptoVerification.LibsignalSpqrV1.Version.v1.toI32
      chainParams := some (CryptoVerification.LibsignalSpqrV1.libsignalChainParams false).intoPb }
  let pb0 : PqRatchetStatePB (spqrDeps F K).V1StatePB :=
    { inner := some v1pb, chain := none, versionNegotiation := some vn }
  have hst_enc : stInit = (spqrDeps F K).encodeState pb0 := by
    unfold initialState libsignalSpqrParams
      CryptoVerification.LibsignalSpqrV1.Direction.ofSpqrDirection
      CryptoVerification.LibsignalSpqrV1.initInner
      CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofPanic at hinit_ok
    dsimp only at hinit_ok
    rw [hv1] at hinit_ok
    exact (Except.ok.inj hinit_ok).symm
  have htight := LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight.topStateTight_init
    F K .a2b pqrKey
  have hlen_lt : stInit.length < 2 ^ 64 := by
    have hlt := LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight.topStateTight_length_le
      F K htight
    rw [hst_eq] at hlt; omega
  have hdec : decodeState (spqrDeps F K) stInit = .ok pb0 := by
    rw [hst_enc]
    exact CryptoVerification.SpqrV1Sync.Codec.decodeState_spqrDeps_encodeState
      F K pb0 (hst_enc ▸ hlen_lt)
  have hmp : msgPreamble forgedPqRatchet =
      .ok { version := 2#8, epoch := 1#64, index := 0#32, remaining := [] } := rfl
  have hch : ∃ ch0 : Chain,
      chainFrom (spqrHkdfWith F) none (some vn) = .ok ch0 := by
    unfold chainFrom CryptoVerification.LibsignalSpqrV1.chainFromVersionNegotiation
      CryptoVerification.LibsignalSpqrV1.Direction.fromI32?
      CryptoVerification.LibsignalSpqrV1.Chain.new vn
    exact ⟨_, rfl⟩
  obtain ⟨ch0, hch0⟩ := hch
  unfold recv
  rw [hmp, hdec]
  dsimp only [pb0, vn, CryptoVerification.LibsignalSpqrV1.stateVersion, Option.isSome,
    Bind.bind, Except.bind, Pure.pure, Except.pure,
    CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofError,
    CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofChainResult]
  have hlt_min : ¬ ((2#8 : BitVec 8) < CryptoVerification.LibsignalSpqrV1.Version.v1.toI32.truncate 8) := by decide
  have hne_0 : (CryptoVerification.LibsignalSpqrV1.Version.v1.toU8 == 0#8) = false := by decide
  have hne_eq : ((2#8 : BitVec 8) == CryptoVerification.LibsignalSpqrV1.Version.v1.toU8) = false := by decide
  simp only [hlt_min, hne_0, hne_eq, ↓reduceIte, Bool.false_eq_true]
  rw [hch0]
  dsimp only [Bind.bind, Except.bind]
  have hrk : ch0.recvKey (spqrHkdfWith F) 0#64 0#32 = .ok (ch0, []) := by
    unfold CryptoVerification.LibsignalSpqrV1.Chain.recvKey; rfl
  rw [hrk]
  exact ⟨_, rfl⟩

private theorem spqr_recv_forgedPqRatchet_ok (pqrKey : BitVec 256) :
    let st0 := (pqxdhSpqrSession realPEParams).init .a2b pqrKey
    ∃ st', recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F)
        st0 forgedPqRatchet = .ok { state := st', key := some [] } :=
  spqr_recv_forgedPqRatchet_ok_gen realCrypto.F realPqxdhPrims.K pqrKey

private theorem forgedWhisper_x25519_ne_zero (sk : PrivateKey) :
    (x25519Ref sk.bytes forgedRatchetKey.bytes).toList ≠ List.replicate 32 0#8 := by
  let x : BitVec 256 := bytesToKey32 sk.bytes.toList
  have hreal := Computational.Proofs.LibsignalCli.ConcreteX25519Group.x25519RealizesDh_realCrypto.1
  have hne_pt := hreal.dh_ne_zero x CryptoGames.RFC7748.x25519Dh.base hreal.base_ne_zero
  intro hzero
  apply hne_pt
  apply hreal.enc_injective
  have hhook := hreal.hook x CryptoGames.RFC7748.x25519Dh.base
  rw [hreal.enc_zero]
  have hsk_list : keyToBytes32 x = sk.bytes.toList :=
    LibsignalBinary.Proofs.Cli.MainBridge5.keyToBytes32_bytesToKey32 sk.bytes.2
  have hbase_list : CryptoGames.RFC7748.x25519EncPt CryptoGames.RFC7748.x25519Dh.base =
      forgedRatchetKey.bytes.toList := by
    have h1 : CryptoGames.RFC7748.x25519EncPt CryptoGames.RFC7748.x25519Dh.base =
        CryptoGames.CKA.x25519Base := hreal.enc_base
    have h2 : forgedRatchetKey.bytes.toList = CryptoGames.CKA.x25519Base := by decide
    exact h1.trans h2.symm
  have hvec_id : ∀ v : List.Vector (BitVec 8) 32,
      CryptoGames.Ratchet.LibsignalInst.vec32 v.toList = v := fun v => by
    apply List.Vector.eq
    change (v.toList ++ List.replicate 32 0).take 32 = v.toList
    have hv : v.toList.length = 32 := v.2
    rw [List.take_append_of_le_length (by rw [hv]), List.take_of_length_le (by rw [hv])]
  rw [hsk_list, hbase_list] at hhook
  have hlhs : (x25519Ref (CryptoGames.Ratchet.LibsignalInst.vec32 sk.bytes.toList)
      (CryptoGames.Ratchet.LibsignalInst.vec32 forgedRatchetKey.bytes.toList)).toList =
      CryptoGames.RFC7748.x25519EncPt
        (CryptoGames.RFC7748.x25519Dh.dh x CryptoGames.RFC7748.x25519Dh.base) := hhook
  rw [hvec_id sk.bytes, hvec_id forgedRatchetKey.bytes] at hlhs
  rw [← hlhs, hzero]
  rfl

private theorem forgedWhisper_createChainEval_ok (rk : CryptoGames.LibsignalSession.RootKey)
    (ourPriv : PrivateKey) :
    ∃ rk' ck,
      mutPops.createChainEval (keyToBytes32 rk) forgedRatchetKey ourPriv = .ok (keyToBytes32 rk', ck) ∧
      rootCreateChain realPEParams.C rk forgedRatchetKey ourPriv = .ok (rk', ck) := by
  have heq := cliProtocolFullLawsFor_holds.createChainEval_eq rk forgedRatchetKey ourPriv
  change mutPops.createChainEval (keyToBytes32 rk) forgedRatchetKey ourPriv = _ at heq
  have hne := forgedWhisper_x25519_ne_zero ourPriv
  have hcr : ∃ rk1Bs ck,
      LibsignalBinary.Proofs.Protocol.RatchetKeys1.createChainEval realCrypto.F (keyToBytes32 rk)
        forgedRatchetKey ourPriv = .ok (rk1Bs, ck) := by
    unfold LibsignalBinary.Proofs.Protocol.RatchetKeys1.createChainEval
    simp only [beq_iff_eq, hne, ↓reduceIte]
    exact ⟨_, _, rfl⟩
  rcases hcr with ⟨rk1Bs, ck, hok⟩
  change mutPops.createChainEval (keyToBytes32 rk) forgedRatchetKey ourPriv = .ok (rk1Bs, ck) at hok
  rw [hok] at heq
  cases hmod : rootCreateChain realCrypto rk forgedRatchetKey ourPriv with
  | error e => rw [hmod] at heq; cases heq
  | ok pair =>
    rcases pair with ⟨rk', ck'⟩
    rw [hmod] at heq
    simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at heq
    rcases heq with ⟨hrk_eq, hck_eq⟩
    subst hck_eq
    exact ⟨rk', ck, by rw [hok, hrk_eq], hmod⟩

private theorem evalMkgGenerateKeys_seed_eq (F : CryptoGames.LibsignalSession.ShaCompress)
    (mkg : MessageKeyGenerator) (salt : CryptoGames.HKDF.Salt) :
    LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.evalMkgGenerateKeys F (.seed mkg) salt =
      mkg.generateKeys F salt := rfl

private theorem blockToBytesLE_bytesToBlock_roundtrip (b : Block) :
    bytesToBlock (blockToBytesLE b) = b := by
  exact CryptoGames.CBC.bytesToBlock_blockToBytesLE b

private theorem commitStoresValid_replace_session_bytes
    {tree : FsTree} {rName sKey : List (BitVec 8)}
    {ikBs rec1 rec2 : List (BitVec 8)}
    (h1 : CommitStoresValid tree
      { identityOwn := [], identityPeers := [(rName, ikBs)], signed := [],
        kyberOneTime := [], kyberLastResort := [], oneTime := [],
        sessions := [(sKey, rec1)], pubDir := [] })
    (hlen2 : rec2.length ≤ FS_SAFE_MAX_FILESIZE) :
    CommitStoresValid tree
      { identityOwn := [], identityPeers := [(rName, ikBs)], signed := [],
        kyberOneTime := [], kyberLastResort := [], oneTime := [],
        sessions := [(sKey, rec2)], pubDir := [] } := by
  rcases h1 with ⟨htot, h0, h1p, h2, h3, h4, h5, h6, h7⟩
  refine ⟨htot, h0, h1p, h2, h3, h4, h5, ?_, h7⟩
  rcases h6 with ⟨⟨hk1, hk2, hk3, hk4, hk5, _, hk7, hk8, hk9, hk10, hk11⟩, _⟩
  exact ⟨⟨hk1, hk2, hk3, hk4, hk5, hlen2, hk7, hk8, hk9, hk10, hk11⟩, trivial⟩

set_option maxHeartbeats 600000 in
private theorem mutantCliElf_clause3
    (X : UnreachedPqxdhPrimitives) (st0 st : PqParty) (x : RecordExtras) (g : GhostState Bytes)
    (b : PreKeyBundleFields) (t : List.Vector (BitVec 8) initiateTapeLen)
    (hdom0 : PqxdhPartyInSpecDomain realPEParams st0)
    (_hA0 : st0.party = .A) (_hs_none0 : st0.session = none)
    (hinit : pqInitModel X realPEParams st0 b t = some (some (st, [])))
    (hsess : st.session = some (x, g))
    (rc : BitVec 256) (i₂ : Inputs)
    (hfs2 : InputsFsValid i₂)
    (hargv : (pqRecvInputs realPEParams st (forgedWhisper (forgedWhisperWinByte g.session)) rc).argv = i₂.argv)
    (hstdin : (pqRecvInputs realPEParams st (forgedWhisper (forgedWhisperWinByte g.session)) rc).stdin = i₂.stdin)
    (heq : FsReadEquiv
      (initFsState (cliProcessInputs (pqRecvInputs realPEParams st (forgedWhisper (forgedWhisperWinByte g.session)) rc)))
      (initFsState (cliProcessInputs i₂))) :
    OutcomeOrExcusedAbort (CliReachesSampleNttStuckKeygen mutantCliElfImage)
      (cliRun mutantCliElfImage) i₂
      (fun o => ∃ pt fs', o = .exited 0 pt fs') := by
  let aA := partyAddress .A
  let aB := partyAddress .B
  have hpair := validAddressPair_partyAddress
  -- Unpack `pqInitModel` to recover `st`, `hR`, `g.session` structure, and `PqxdhPartyInSpecDomain`.
  unfold pqInitModel at hinit
  cases htr : st0.trusts ⟨⟨b.idPub⟩⟩ with
  | false => simp [htr] at hinit
  | true =>
    simp only [htr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hinit
    cases hist : initiateState X realPEParams st0.party st0.me b t with
    | none => simp [hist] at hinit
    | some xg0 =>
      rcases xg0 with ⟨x0, g0⟩
      simp only [hist, Option.some.injEq, Prod.mk.injEq] at hinit
      rcases hinit with ⟨hst_eq, _⟩
      subst hst_eq
      simp only [Option.some.injEq, Prod.mk.injEq] at hsess
      rcases hsess with ⟨hx0_eq, hg0_eq⟩
      rw [hx0_eq, hg0_eq] at hist hargv hstdin heq
      have hR : LibsignalBinary.Proofs.Cli.AddressParamDefs.ReachablePqxdhSessionFor
          realPEParams aA aB st0.me x g :=
        .initiate X st0.party st0.me b t x g hist
      -- Extract `g.session` fields directly from `initiateState` / `initializeInitiatorSession`.
      have hinit_fields : ∃ (dk : SignalPqxdh.DRKey) (sc : CryptoGames.LibsignalSession.SenderChain),
          g.party = st0.party ∧
          g.session.sessionVersion = 4#32 ∧
          g.session.remoteIdentity = some ⟨⟨b.idPub⟩⟩ ∧
          g.session.senderChain = some sc ∧
          g.session.receiverChains =
            [⟨⟨b.spkPub⟩, some { key := bytesToKey32 (ofU8 dk.chainKey), index := 0#32 }, []⟩] ∧
          g.session.pqRatchetState =
            (pqxdhSpqrSession realPEParams).init .a2b (bytesToKey32 (ofU8 dk.pqrKey)) := by
        unfold initiateState at hist
        cases hik : SignalPqxdh.Model.initiateKeys (modelPrims X realPEParams)
            (initiateInput realPEParams st0.me b t) with
        | none => simp [hik] at hist
        | some pair =>
          rcases pair with ⟨dk, _⟩
          simp only [hik] at hist
          cases his : initializeInitiatorSession realPEParams.C (pqxdhSpqrSession realPEParams)
                ⟨(keyPairOf realPEParams.C st0.me.idPriv).publicKey⟩ ⟨⟨b.idPub⟩⟩ ⟨b.spkPub⟩
                (bytesToKey32 (ofU8 dk.rootKey)) (bytesToKey32 (ofU8 dk.chainKey))
                (bytesToKey32 (ofU8 dk.pqrKey)) (bytesToKey32 ((t.toList.drop 160).take 32)) with
          | error _ => simp [his] at hist
          | ok sess =>
            simp only [his, Option.some.injEq, Prod.mk.injEq] at hist
            rcases hist with ⟨_, hg_eq⟩
            subst hg_eq
            unfold initializeInitiatorSession at his
            simp only [Bind.bind, Except.bind] at his
            cases hrc : rootCreateChain realPEParams.C (bytesToKey32 (ofU8 dk.rootKey)) ⟨b.spkPub⟩
                (KeyPair.generate realPEParams.C (bytesToKey32 ((t.toList.drop 160).take 32))).privateKey with
            | error _ => simp [hrc] at his
            | ok pair2 =>
              rcases pair2 with ⟨rk2, ck2⟩
              simp only [hrc, Pure.pure, Except.pure, Except.ok.injEq] at his
              subst his
              dsimp only [CryptoGames.LibsignalSession.SessionState.setUnacknowledgedPreKeyMessage,
                CryptoGames.LibsignalSession.SessionState.setSenderChain,
                CryptoGames.LibsignalSession.SessionState.addReceiverChain,
                CryptoGames.LibsignalSession.SessionState.new]
              exact ⟨dk, _, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rcases hinit_fields with ⟨dk, sc, hg_party, hsv4, hrem0, hsc_eq, hrcs_eq, hpqr_init⟩
      have hdom0For := pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr hdom0
      have hrec_le0 := LibsignalBinary.Proofs.Cli.MainBridge3.reachPqFor_encodeRecord_le_1209331_of_eq
        hR rfl
      have hdomStFor : LibsignalBinary.Proofs.Cli.AddressParamDefs.PqxdhPartyInSpecDomainFor
          realPEParams aA aB { st0 with peerId := some ⟨⟨b.idPub⟩⟩, session := some (x, g) } := by
        refine ⟨?_, ?_, hdom0For.2.2.1, hdom0For.2.2.2.1, hdom0For.2.2.2.2.1, hdom0For.2.2.2.2.2⟩
        · intro x' g' hs'
          simp only [Option.some.injEq, Prod.mk.injEq] at hs'
          rcases hs' with ⟨rfl, rfl⟩
          exact ⟨⟨g, hR, rfl, rfl⟩, hg_party, by omega⟩
        · intro f hf
          unfold LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor at hf
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with ((((((hf | hf) | hf) | hf) | hf) | hf) | hf)
          · rcases hf with rfl | rfl | rfl <;>
              exact hdom0For.2.1 _ (by
                unfold LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor
                dsimp only [aA, aB]
                simp only [List.mem_append, List.mem_cons, true_or, or_true])
          · subst hf
            refine ⟨by simp [IdentityKey.serialize, PublicKey.serialize], fun _ => by
              simp [IdentityKey.serialize, PublicKey.serialize, CryptoVerification.SignalSession.fileCapBytes]⟩
          · subst hf
            refine ⟨by dsimp only; omega, fun _ => by
              dsimp only; unfold CryptoVerification.SignalSession.fileCapBytes; omega⟩
          · exact hdom0For.2.1 _ (by unfold LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor; simp [hf])
          · exact hdom0For.2.1 _ (by unfold LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor; simp [hf])
          · exact hdom0For.2.1 _ (by unfold LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor; simp [hf])
          · exact hdom0For.2.1 _ (by unfold LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor; simp [hf])
      let st1 : PqParty := { st0 with peerId := some ⟨⟨b.idPub⟩⟩, session := some (x, g) }
      let vStar := forgedWhisperWinByte g.session
      let body := forgedWhisperBody vStar
      let sm := forgedSignalMessage vStar
      have htf : SignalMessage.tryFrom protoSignalCodec body = .ok sm :=
        forgedWhisperBody_tryFrom vStar
      let cmd := Cmd.recv (addrOfParty aA aB st1.party.other)
      let i₁ := pqRecvInputsFor realPEParams aA aB st1 (wireWhisper :: body) rc
      have hi₁_eq : pqRecvInputs realPEParams st1 (forgedWhisper vStar) rc = i₁ := by
        dsimp only [i₁, forgedWhisper, body, vStar, aA, aB]
        exact (pqRecvInputsFor_partyAddress realPEParams st1 (wireWhisper :: forgedWhisperBody vStar) rc).symm
      let fs1 := initFsState (cliProcessInputs i₁)
      let rName := bytesOfString (addrOfParty aA aB st1.party.other).name
      let rDev := BitVec.ofNat 8 (addrOfParty aA aB st1.party.other).device
      let lName := bytesOfString (addrOfParty aA aB st1.party).name
      let lDev := BitVec.ofNat 8 (addrOfParty aA aB st1.party).device
      have hbody_le : body.length ≤ stdinCapBytes := by
        rw [forgedWhisperBody_length]; decide
      have hcap_in : (wireWhisper :: body).length ≤ stdinCapBytes := by
        dsimp only [body]; rw [List.length_cons, forgedWhisperBody_length]; decide
      have hdvr := dirValidRead_pqInputsFor (W := realPEParams) (aA := aA) (aB := aB) (st := st1)
        (cmd := cmd) (coins := keyToBytes32 rc) (stdin := wireWhisper :: body) hpair
        nil_dirs_bundle bundleFlat_nil
      have hres_own := (storesEval_pqInputsFor hpair hdomStFor (cmd := cmd)
        (coins := keyToBytes32 rc) (stdin := wireWhisper :: body)
        nil_dirs_bundle bundleFlat_nil).1
      have hload_s := evalLoadSession_pqInputsFor cliProtocolFullLawsFor_holds hpair hdomStFor
        (cmd := cmd) (coins := keyToBytes32 rc) (stdin := wireWhisper :: body)
        nil_dirs_bundle bundleFlat_nil
      have hpeer := (storesEval_pqInputsFor hpair hdomStFor (cmd := cmd)
        (coins := keyToBytes32 rc) (stdin := wireWhisper :: body)
        nil_dirs_bundle bundleFlat_nil).2.2.2.1
      have hp_len (Q : Party) : (bytesOfString (addrOfParty aA aB Q).name).length ≤ 8180 := by
        have hlen36 : (bytesOfString (addrOfParty aA aB Q).name).length = 36 := by
          unfold bytesOfString
          simp only [List.length_map]
          exact LibsignalBinary.Proofs.Cli.AddressParamDefs.isAciUuid_length
            (validCliAddress_of_pair hpair Q).1
        omega
      have hlaws := cliProtocolFullLawsFor_holds
      have hb := LibsignalBinary.Proofs.Cli.MainBridge3.reachPqFor_session_clone_bounds hR rfl
      have inv := LibsignalBinary.Proofs.Cli.MainBridge2.reachPqFor_invCli hR
      -- Discharge `ratchetDecSignalDom` at `(mutPops, mutSops)`.
      have hdom_dec : LibsignalBinary.Proofs.Cli.RatchetDefs.ratchetDecSignalDom
          realCrypto.F realPqxdhPrims.K mutPops mutSops fs1.tree sm
          rName rDev lName lDev [] [] [] (keyToBytes32 rc) := by
        obtain ⟨hser, hser9, hct_le, hpq_le⟩ :=
          LibsignalBinary.Proofs.Cli.MainBridge5.signalMessage_tryFrom_bounds htf
        have hcap_val : stdinCapBytes = 1048576 := rfl
        refine ⟨hp_len _, hp_len _,
          LibsignalBinary.Proofs.Cli.MainBridge2.serviceIdParse_validCliName
            (validCliAddress_of_pair hpair _),
          LibsignalBinary.Proofs.Cli.MainBridge2.serviceIdParse_validCliName
            (validCliAddress_of_pair hpair _),
          by omega, by rw [hser]; omega, by omega, by unfold MAX_MALLOC_REQ; omega,
          by rw [hser]; omega,
          ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.2.1 (addrOfParty aA aB st1.party.other)
            (validCliAddress_of_pair hpair st1.party.other) [] nofun,
          ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.1 (addrOfParty aA aB st1.party.other)
            (validCliAddress_of_pair hpair st1.party.other) [] nofun,
          by decide, by decide, fun bs hg hne => by
            dsimp only [fs1, i₁, rName, rDev, pqRecvInputsFor] at hg
            exact sessDeserBounded_pqInputsFor (cmd := cmd) (coins := keyToBytes32 rc)
              (stdin := wireWhisper :: body) hlaws hpair hdomStFor nil_dirs_bundle bundleFlat_nil hg hne,
          ?_⟩
        intro prev curr hls
        change LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalLoadSession cliStoresSpqrOps.sessDec fs1.entries [] rName rDev = _ at hls
        dsimp only [fs1, i₁, rName, rDev, pqRecvInputsFor] at hls
        rw [hload_s] at hls
        simp only [Option.map, Option.some.injEq, Prod.mk.injEq] at hls
        rcases hls with ⟨rfl, rfl⟩
        have htr_seed : ∀ selfS tr, mutPops.trExtract (.ofSession (LibsignalBinary.Proofs.Cli.Spec.pqSessionOf x g)) selfS = .ok tr →
            RcsSeedInv tr.ratchet.receiverChains ∧
            LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight.TopStateTight
              realCrypto.F realPqxdhPrims.K tr.pqrState := fun selfS tr htr => by
          obtain ⟨_, hpqr_tr, hrcs_tr, _⟩ := hlaws.trExtract_ok x g selfS tr htr
          exact ⟨⟨hrcs_tr ▸ inv.receiverChains_len, fun rc_c hrc_c => by
            rw [hrcs_tr] at hrc_c
            exact ⟨(inv.receiverChains_inv rc_c hrc_c).2.2.1, (inv.receiverChains_inv rc_c hrc_c).2.2.2⟩⟩,
            hpqr_tr ▸ LibsignalBinary.Proofs.Cli.MainBridge2.reachPqFor_topStateTight hR⟩
        refine ⟨rfl, fun sd hsd => ?_⟩; injection hsd with hsd'; subst hsd'
        refine ⟨hb.1, hb.2.1, hb.2.2.1, trivial, trivial, fun pt sd'' rik hev =>
          hlaws.sessSerBounded_of_bounded [] sd'' (by simp) nofun
            (sessionDataBounded_of_parts (sessionDataParts_ratTryDecrypt
              (sessionDataParts_reachPqFor hR rfl) htr_seed hlaws.consumeMkEval_eq hev)),
          fun selfS tr htr => ?_⟩
        obtain ⟨hrem_tr, hpqr_tr, hrcs_tr, hmfj⟩ := hlaws.trExtract_ok x g selfS tr htr
        have _ : tr.ratchet.receiverChains.length ≤ 5 := hrcs_tr ▸ inv.receiverChains_len
        have hok_tr : CryptoVerification.SessionModel.ChainsOk tr.ratchet :=
          chainsOk_of_rcsSeedInv (htr_seed selfS tr htr).1
        refine ⟨hb.2.2.2.2.2.2.1, by
            dsimp only [ProtoSessionData.ofSession, LibsignalBinary.Proofs.Cli.Spec.pqSessionOf]
            rw [hrem_tr]; exact decodeIdentityKey_serialize _,
          ⟨g.session.receiverChains, rfl⟩, hok_tr,
          fun hself => hmfj (by
            rw [hself]; unfold LibsignalBinary.Proofs.Cli.RatchetDefs.ratchetIsSelfSend
            cases LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.decodeIdentityKey
                (ProtoSessionData.ofSession (LibsignalBinary.Proofs.Cli.Spec.pqSessionOf x g)).localIdentityPublic
            · rfl
            · split_ifs
              · rfl
              · cases LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.decodeIdentityKey
                    (ProtoSessionData.ofSession (LibsignalBinary.Proofs.Cli.Spec.pqSessionOf x g)).remoteIdentityPublic
                · rfl
                · exact LibsignalBinary.Proofs.Cli.MainBridge2.isSameAccountBool_validPair hpair st1.party _ _),
          fun rs1 ck hst => (LibsignalBinary.Proofs.Cli.MainBridge3.chainsOk_of_ratEvalDhRatchetStep hok_tr hst).2,
          by have h286 : g.session.pqRatchetState.length ≤ 286196 := hb.2.2.2.1; rw [hpqr_tr]; omega,
          hlaws.trPqrValid_topStateTight _ (htr_seed selfS tr htr).2, by omega,
          fun rc_ch hrc_ch mkg hmkg => by
            rw [hrcs_tr] at hrc_ch
            have := (inv.receiverChains_inv rc_ch hrc_ch).2.2.2 mkg hmkg; omega,
          fun _ => by simp [keyToBytes32], Or.inl trivial, trivial,
          trivial, trivial, fun _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩
      -- Evaluate `ratchetDecSignalEval` at `(mutPops, mutSops)` on `sm = forgedSignalMessage vStar` → `.ok (pt, ...)`.
      have hev_dec : ∃ pt sd'',
          LibsignalBinary.Proofs.Cli.RatchetDefs.ratchetDecSignalEval
            realCrypto.F realPqxdhPrims.K mutPops mutSops fs1.entries sm
            rName rDev lName lDev [] [] [] (keyToBytes32 rc) =
            .ok (pt, [], [(rName, (⟨⟨b.idPub⟩⟩ : IdentityKey).publicKey.serialize)],
              [(addressTextBytes rName rDev, encodeRecordStructure [] (some sd''))]) ∧
          (encodeRecordStructure [] (some sd'')).length ≤ FS_SAFE_MAX_FILESIZE := by
        unfold LibsignalBinary.Proofs.Cli.RatchetDefs.ratchetDecSignalEval
        have hload_s' : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalLoadSession
            mutSops.sessDec fs1.entries [] rName rDev =
            some (some ([], some (ProtoSessionData.ofSession (LibsignalBinary.Proofs.Cli.Spec.pqSessionOf x g)))) :=
          hload_s
        rw [hload_s']
        dsimp only
        have hsd_sv : (ProtoSessionData.ofSession (LibsignalBinary.Proofs.Cli.Spec.pqSessionOf x g)).sessionVersion = 4#32 := by
          dsimp only [ProtoSessionData.ofSession, LibsignalBinary.Proofs.Cli.Spec.pqSessionOf]; exact hsv4
        rw [hsd_sv]
        have hver_f : ((if (4#32 == 0#32) = true then 2#32 else 4#32) != sm.messageVersion.zeroExtend 32) = false := by
          dsimp only [sm, forgedSignalMessage]; decide
        simp only [hver_f, Bool.false_eq_true, ↓reduceIte]
        -- Step through `RatchetDefs.evalTryDecryptWithState`.
        have htd : ∃ pt sd'',
            LibsignalBinary.Proofs.Cli.RatchetDefs.evalTryDecryptWithState
              realCrypto.F realPqxdhPrims.K mutPops
              (ProtoSessionData.ofSession (LibsignalBinary.Proofs.Cli.Spec.pqSessionOf x g))
              sm rName rDev lName lDev (keyToBytes32 rc) = .ok (pt, sd'', ⟨⟨b.idPub⟩⟩) := by
          unfold LibsignalBinary.Proofs.Cli.RatchetDefs.evalTryDecryptWithState
          have hloc_dec : LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.decodeIdentityKey
              (ProtoSessionData.ofSession (LibsignalBinary.Proofs.Cli.Spec.pqSessionOf x g)).localIdentityPublic =
              .ok g.session.localIdentity := decodeIdentityKey_serialize _
          have hrem_ne : (ProtoSessionData.ofSession (LibsignalBinary.Proofs.Cli.Spec.pqSessionOf x g)).remoteIdentityPublic.isEmpty = false := by
            dsimp only [ProtoSessionData.ofSession, LibsignalBinary.Proofs.Cli.Spec.pqSessionOf]
            rw [hrem0]; rfl
          have hrem_dec : LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.decodeIdentityKey
              (ProtoSessionData.ofSession (LibsignalBinary.Proofs.Cli.Spec.pqSessionOf x g)).remoteIdentityPublic =
              .ok ⟨⟨b.idPub⟩⟩ := by
            dsimp only [ProtoSessionData.ofSession, LibsignalBinary.Proofs.Cli.Spec.pqSessionOf]
            rw [hrem0]; exact decodeIdentityKey_serialize _
          simp only [hloc_dec, hrem_ne, hrem_dec, Bool.false_eq_true, ↓reduceIte, Except.map]
          have hself_f : LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.isSameAccountBool
              g.session.localIdentity lName ⟨⟨b.idPub⟩⟩ rName = false := by
            exact LibsignalBinary.Proofs.Cli.MainBridge2.isSameAccountBool_validPair hpair st1.party _ _
          rw [hself_f]
          have htr_eq : mutPops.trExtract
              (.ofSession (LibsignalBinary.Proofs.Cli.Spec.pqSessionOf x g)) false =
              (CryptoGames.LibsignalSession.Mut.exec TripleRatchet.fromSessionState g.session).1 :=
            hlaws.trExtract_false x g (reachPqFor_senderChainClamped hR)
          rw [htr_eq]
          have htr_ok : ∃ tr, (CryptoGames.LibsignalSession.Mut.exec TripleRatchet.fromSessionState g.session).1 = .ok tr ∧
              tr.remoteIdentityKey = ⟨⟨b.idPub⟩⟩ ∧
              tr.pqrState = g.session.pqRatchetState ∧
              tr.ratchet = { rootKey := g.session.rootKey
                             previousCounter := g.session.previousCounter
                             senderChain := g.session.senderChain
                             receiverChains := g.session.receiverChains
                             maxForwardJumps := 25000 } := by
            have hex : CryptoGames.LibsignalSession.Mut.exec TripleRatchet.fromSessionState g.session =
                match g.session.remoteIdentity with
                | none => (.error (.invalidSessionStructure .missingRemoteIdentity),
                    { g.session with receiverChains := [], pqRatchetState := [] })
                | some rem => (.ok ⟨⟨g.session.rootKey, g.session.senderChain, g.session.receiverChains,
                    g.session.previousCounter, 25000⟩, g.session.pqRatchetState, g.session.localIdentity, rem⟩,
                    { g.session with receiverChains := [], pqRatchetState := [] }) := by
              rcases g.session with ⟨_, _, _ | _, _, _, _, _, _, _⟩ <;> rfl
            rw [hex, hrem0]
            exact ⟨_, rfl, rfl, rfl, rfl⟩
          rcases htr_ok with ⟨tr, htr_val, htr_rem, htr_pqr, htr_rat⟩
          rw [htr_val]; dsimp only
          -- Common tail after obtaining `(rs1, recvCk)` with `recvCk.index = 0#32` and `recvCk = forgedWhisperChainKey g.session`.
          have htail : ∀ (rs1 : RatchetState) (recvCk : ChainKey),
              recvCk.index = 0#32 →
              recvCk = forgedWhisperChainKey g.session →
              (∃ idx c, rs1.findReceiverChainIndex forgedRatchetKey = some idx ∧
                rs1.receiverChains[idx]? = some c) →
              ∃ pt sd'',
                 (let cmk := mutPops.consumeMkEval realCrypto.F sm.senderRatchetKey recvCk sm.counter .whisper rs1
                 match cmk.1 with
                 | .error .panic => HrmEval.panic
                 | .error _ => HrmEval.err
                 | .ok mkg =>
                   match recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F)
                       tr.pqrState sm.pqRatchet with
                   | .error (.panic _) => HrmEval.panic
                   | .error (.err _) => HrmEval.err
                   | .ok rOut =>
                     match recvKeyToSalt? rOut.key with
                     | none => HrmEval.panic
                     | some salt =>
                       let mks := LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.evalMkgGenerateKeys realCrypto.F (.seed mkg) salt
                       let serAddrs :=
                         LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.serializeProtocolAddresses uuidTryParse
                           rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32)
                       if !mutPops.verifyMacEval realCrypto.F sm serAddrs
                           tr.remoteIdentityKey tr.localIdentityKey mks.macKey then HrmEval.err
                       else
                         match aesCbcDecrypt CryptoGames.AES256.aes256Dec
                             (CryptoVerification.LibsignalAesCbc.bytesToKey (keyToBytes32 mks.cipherKey))
                             (bytesToBlock (blockToBytesLE mks.iv)) sm.ciphertext with
                         | none => HrmEval.err
                         | some pt =>
                           let tr' : TripleRatchet (List (BitVec 8)) :=
                             { tr with ratchet := cmk.2, pqrState := rOut.state }
                           let sd'' : ProtoSessionData :=
                             { LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.applyTrProto tr'
                                 (ProtoSessionData.ofSession (LibsignalBinary.Proofs.Cli.Spec.pqSessionOf x g)) with
                               pendingPreKey := none
                               pendingKyberPreKey := none }
                           HrmEval.ok (pt, sd'', tr.remoteIdentityKey)) = .ok (pt, sd'', ⟨⟨b.idPub⟩⟩) := by
            intro rs1 recvCk hcmk_idx hck_eq hfind
            have hcmk : ∃ rs2,
                mutPops.consumeMkEval realCrypto.F sm.senderRatchetKey recvCk sm.counter .whisper rs1 =
                (.ok (recvCk.messageKeys realCrypto.F), rs2) := by
              rcases hfind with ⟨idx, c, hidx, hc⟩
              have hce : mutPops.consumeMkEval = RatchetState.consumeMessageKey := hlaws.consumeMkEval_eq
              rw [hce]
              unfold RatchetState.consumeMessageKey
              dsimp only [sm, forgedSignalMessage]
              rw [hcmk_idx]
              have hjump : (0#32 - 0#32 : BitVec 32).toNat = 0 := by decide
              have hnot_lt : ¬ ((0#32 : BitVec 32) < 0#32) := by decide
              have hnext : ∃ ck', recvCk.nextChainKey realCrypto.F = .ok ck' := by
                unfold ChainKey.nextChainKey
                rw [hcmk_idx]
                simp only [show (0#32 : BitVec 32) ≠ BitVec.allOnes 32 by decide, ↓reduceIte]
                exact ⟨_, rfl⟩
              rcases hnext with ⟨ck', hnext_eq⟩
              have hget : (getThe RatchetState : ExceptT CryptoGames.LibsignalSession.SignalProtocolError (StateM RatchetState) RatchetState) rs1 =
                  (Except.ok rs1, rs1) := rfl
              have hset : ∀ s', (set s' : ExceptT CryptoGames.LibsignalSession.SignalProtocolError (StateM RatchetState) PUnit) rs1 =
                  (Except.ok PUnit.unit, s') := fun _ => rfl
              simp only [hnot_lt, hjump, ↓reduceIte, Nat.not_lt_zero,
                get, MonadState.get, RatchetState.advanceChain,
                Pure.pure, Bind.bind, StateT.bind, ExceptT.bind, ExceptT.bindCont,
                StateT.pure, ExceptT.pure, ExceptT.mk, CryptoGames.LibsignalSession.liftE,
                RatchetState.setReceiverChainKey, hget, hnext_eq, hidx, hc, hset]
              exact ⟨_, rfl⟩
            rcases hcmk with ⟨rs2, hcmk_eq⟩
            dsimp only
            rw [hcmk_eq]; dsimp only
            obtain ⟨st', hspqr_ok⟩ := spqr_recv_forgedPqRatchet_ok (bytesToKey32 (ofU8 dk.pqrKey))
            have hspqr_eq : recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F)
                tr.pqrState sm.pqRatchet = .ok { state := st', key := some [] } := by
              rw [htr_pqr, hpqr_init]; exact hspqr_ok
            rw [hspqr_eq]; dsimp only
            rw [CryptoVerification.LibsignalSpqrV1.recvKeyToSalt?_some_nil]; dsimp only
            have hvm_true : mutPops.verifyMacEval realCrypto.F sm
                (LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.serializeProtocolAddresses uuidTryParse
                  rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32))
                tr.remoteIdentityKey tr.localIdentityKey
                (LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.evalMkgGenerateKeys realCrypto.F
                  (.seed (recvCk.messageKeys realCrypto.F)) none).macKey = true := rfl
            rw [hvm_true]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have hckey_eq : CryptoVerification.LibsignalAesCbc.bytesToKey (keyToBytes32
                (LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.evalMkgGenerateKeys realCrypto.F
                  (.seed (recvCk.messageKeys realCrypto.F)) none).cipherKey) =
                forgedWhisperCipherKey g.session := by
              rw [evalMkgGenerateKeys_seed_eq, bytesToKey_keyToBytes32, hck_eq]; rfl
            rw [hckey_eq, blockToBytesLE_bytesToBlock_roundtrip]
            have hwin := aesCbcDecrypt_forgedCiphertext_winning realPEParams.C.D
              (forgedWhisperCipherKey g.session)
              (LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.evalMkgGenerateKeys realCrypto.F
                (.seed (recvCk.messageKeys realCrypto.F)) none).iv
            obtain ⟨pt, hpt⟩ := Option.isSome_iff_exists.mp hwin
            have hpt' : aesCbcDecrypt CryptoGames.AES256.aes256Dec (forgedWhisperCipherKey g.session)
                (LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.evalMkgGenerateKeys realCrypto.F
                  (.seed (recvCk.messageKeys realCrypto.F)) none).iv
                (forgedCiphertext vStar) = some pt := hpt
            dsimp only [sm, forgedSignalMessage]
            rw [hpt', htr_rem]
            exact ⟨pt, _, rfl⟩
          -- Split on whether `b.spkPub` equals `forgedRatchetKey`.
          by_cases hspk : (⟨b.spkPub⟩ : PublicKey) = forgedRatchetKey
          · have hfind_ok : tr.ratchet.findReceiverChainKey forgedRatchetKey =
                .ok (some { key := bytesToKey32 (ofU8 dk.chainKey), index := 0#32 }) := by
              rw [htr_rat, hrcs_eq, hspk]
              unfold RatchetState.findReceiverChainKey RatchetState.findReceiverChainIndex
              simp
            have hfind_opt : (tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption =
                some (some { key := bytesToKey32 (ofU8 dk.chainKey), index := 0#32 }) := by
              dsimp only [sm, forgedSignalMessage]; rw [hfind_ok]; rfl
            rw [hfind_opt]; dsimp only
            have hck_eq : ({ key := bytesToKey32 (ofU8 dk.chainKey), index := 0#32 } : ChainKey) =
                forgedWhisperChainKey g.session := by
              unfold forgedWhisperChainKey
              have hf0 : ({ rootKey := g.session.rootKey
                            previousCounter := g.session.previousCounter
                            senderChain := g.session.senderChain
                            receiverChains := g.session.receiverChains
                            maxForwardJumps := 2000 } : RatchetState).findReceiverChainKey forgedRatchetKey =
                  .ok (some { key := bytesToKey32 (ofU8 dk.chainKey), index := 0#32 }) := by
                rw [hrcs_eq, hspk]
                unfold RatchetState.findReceiverChainKey RatchetState.findReceiverChainIndex
                simp
              dsimp only
              rw [hf0]
            have hfind1 : ∃ idx c, tr.ratchet.findReceiverChainIndex forgedRatchetKey = some idx ∧
                tr.ratchet.receiverChains[idx]? = some c := by
              rw [htr_rat, hrcs_eq, hspk]
              exact ⟨0, _, by unfold RatchetState.findReceiverChainIndex; simp, rfl⟩
            exact htail tr.ratchet { key := bytesToKey32 (ofU8 dk.chainKey), index := 0#32 } rfl hck_eq hfind1
          · have hbeq_f : ((⟨b.spkPub⟩ : PublicKey) == forgedRatchetKey) = false :=
              beq_false_of_ne hspk
            have hfind_ok : tr.ratchet.findReceiverChainKey forgedRatchetKey = .ok none := by
              rw [htr_rat, hrcs_eq]
              unfold RatchetState.findReceiverChainKey RatchetState.findReceiverChainIndex
              simp [hbeq_f]
            have hfind_opt : (tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption = some none := by
              dsimp only [sm, forgedSignalMessage]; rw [hfind_ok]; rfl
            rw [hfind_opt]; dsimp only
            obtain ⟨rk1, recvCk, hcc1_eval, hcc1_mod⟩ :=
              forgedWhisper_createChainEval_ok g.session.rootKey sc.ratchetKey.privateKey
            have h32 : ((keyToBytes32 rc).take 32).length = 32 := by simp [keyToBytes32]
            let clamped := clampScalar ⟨(keyToBytes32 rc).take 32, h32⟩
            obtain ⟨rk2, sendCk, hcc2_eval, _⟩ :=
              forgedWhisper_createChainEval_ok rk1 ⟨clamped⟩
            have hdh : LibsignalBinary.Proofs.Cli.RatchetDefs.evalDhRatchetStep mutPops tr.ratchet
                sm.senderRatchetKey (keyToBytes32 rc) =
                some ({ tr.ratchet with
                        rootKey := bytesToKey32 (keyToBytes32 rk2)
                        senderChain := some ⟨⟨⟨⟨CryptoGames.RFC7748.x25519Pubkey clamped.toList,
                                                LibsignalBinary.Proofs.Cli.RatchetDefs.x25519Pubkey_len clamped.toList⟩⟩,
                                              ⟨clamped⟩⟩, sendCk⟩
                        receiverChains := (tr.ratchet.receiverChains ++
                            [({ senderRatchetKey := sm.senderRatchetKey, chainKey := some recvCk, messageKeys := [] } :
                              CryptoGames.LibsignalSession.ReceiverChain)]).drop
                          ((tr.ratchet.receiverChains ++
                            [({ senderRatchetKey := sm.senderRatchetKey, chainKey := some recvCk, messageKeys := [] } :
                              CryptoGames.LibsignalSession.ReceiverChain)]).length - 5)
                        previousCounter := if sc.chainKey.index == 0#32 then 0#32 else sc.chainKey.index - 1#32 },
                      recvCk) := by
              unfold LibsignalBinary.Proofs.Cli.RatchetDefs.evalDhRatchetStep
              rw [htr_rat, hsc_eq]
              dsimp only [sm, forgedSignalMessage]
              rw [hcc1_eval]
              simp only [h32, ↓reduceDIte]
              dsimp only [clamped]
              rw [hcc2_eval]
              rfl
            rw [hdh]; dsimp only
            have hcmk_idx : recvCk.index = 0#32 := by
              unfold rootCreateChain CryptoGames.Ratchet.createChain at hcc1_mod
              dsimp only at hcc1_mod
              split at hcc1_mod
              · cases hcc1_mod
              · simp only [Except.ok.injEq, Prod.mk.injEq] at hcc1_mod
                rw [← hcc1_mod.2]; rfl
            have hck_eq : recvCk = forgedWhisperChainKey g.session := by
              unfold forgedWhisperChainKey
              have hf0 : ({ rootKey := g.session.rootKey
                            previousCounter := g.session.previousCounter
                            senderChain := g.session.senderChain
                            receiverChains := g.session.receiverChains
                            maxForwardJumps := 2000 } : RatchetState).findReceiverChainKey forgedRatchetKey = .ok none := by
                rw [hrcs_eq]
                unfold RatchetState.findReceiverChainKey RatchetState.findReceiverChainIndex
                simp [hbeq_f]
              dsimp only
              rw [hf0]
              dsimp only
              rw [hsc_eq]
              dsimp only
              rw [hcc1_mod]
            have hfind2 : ∃ idx c,
                ({ tr.ratchet with
                   rootKey := bytesToKey32 (keyToBytes32 rk2)
                   senderChain := some ⟨⟨⟨⟨CryptoGames.RFC7748.x25519Pubkey clamped.toList,
                                           LibsignalBinary.Proofs.Cli.RatchetDefs.x25519Pubkey_len clamped.toList⟩⟩,
                                         ⟨clamped⟩⟩, sendCk⟩
                   receiverChains := (tr.ratchet.receiverChains ++
                       [({ senderRatchetKey := sm.senderRatchetKey, chainKey := some recvCk, messageKeys := [] } :
                         CryptoGames.LibsignalSession.ReceiverChain)]).drop
                     ((tr.ratchet.receiverChains ++
                       [({ senderRatchetKey := sm.senderRatchetKey, chainKey := some recvCk, messageKeys := [] } :
                         CryptoGames.LibsignalSession.ReceiverChain)]).length - 5)
                   previousCounter := if sc.chainKey.index == 0#32 then 0#32 else sc.chainKey.index - 1#32 } : RatchetState).findReceiverChainIndex forgedRatchetKey = some idx ∧
                ({ tr.ratchet with
                   rootKey := bytesToKey32 (keyToBytes32 rk2)
                   senderChain := some ⟨⟨⟨⟨CryptoGames.RFC7748.x25519Pubkey clamped.toList,
                                           LibsignalBinary.Proofs.Cli.RatchetDefs.x25519Pubkey_len clamped.toList⟩⟩,
                                         ⟨clamped⟩⟩, sendCk⟩
                   receiverChains := (tr.ratchet.receiverChains ++
                       [({ senderRatchetKey := sm.senderRatchetKey, chainKey := some recvCk, messageKeys := [] } :
                         CryptoGames.LibsignalSession.ReceiverChain)]).drop
                     ((tr.ratchet.receiverChains ++
                       [({ senderRatchetKey := sm.senderRatchetKey, chainKey := some recvCk, messageKeys := [] } :
                         CryptoGames.LibsignalSession.ReceiverChain)]).length - 5)
                   previousCounter := if sc.chainKey.index == 0#32 then 0#32 else sc.chainKey.index - 1#32 } : RatchetState).receiverChains[idx]? = some c := by
              rw [htr_rat, hrcs_eq]
              dsimp only [sm, forgedSignalMessage]
              refine ⟨1, _, ?_, rfl⟩
              unfold RatchetState.findReceiverChainIndex
              simp [List.findIdx?_cons, hbeq_f]
            exact htail _ recvCk hcmk_idx hck_eq hfind2
        rcases htd with ⟨pt, sd'', htd_eq⟩
        have htr_seed : ∀ selfS tr, mutPops.trExtract (.ofSession (LibsignalBinary.Proofs.Cli.Spec.pqSessionOf x g)) selfS = .ok tr →
            RcsSeedInv tr.ratchet.receiverChains ∧
            LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight.TopStateTight
              realCrypto.F realPqxdhPrims.K tr.pqrState := fun selfS tr htr => by
          obtain ⟨_, hpqr_tr, hrcs_tr, _⟩ := hlaws.trExtract_ok x g selfS tr htr
          exact ⟨⟨hrcs_tr ▸ inv.receiverChains_len, fun rc_c hrc_c => by
            rw [hrcs_tr] at hrc_c
            exact ⟨(inv.receiverChains_inv rc_c hrc_c).2.2.1, (inv.receiverChains_inv rc_c hrc_c).2.2.2⟩⟩,
            hpqr_tr ▸ LibsignalBinary.Proofs.Cli.MainBridge2.reachPqFor_topStateTight hR⟩
        have hser_b := hlaws.sessSerBounded_of_bounded [] sd'' (by simp) nofun
          (sessionDataBounded_of_parts (sessionDataParts_ratTryDecrypt
            (sessionDataParts_reachPqFor hR rfl) htr_seed hlaws.consumeMkEval_eq htd_eq))
        have hlen_le : (encodeRecordStructure [] (some sd'')).length ≤ FS_SAFE_MAX_FILESIZE := by
          have h2fc : (encodeRecordStructure [] (some sd'')).length ≤ 2 * LibsignalBinary.Proofs.Protocol.SessionRecord1.FILE_CAP :=
            hser_b.2.2.2.1
          unfold LibsignalBinary.Proofs.Protocol.SessionRecord1.FILE_CAP at h2fc
          unfold FS_SAFE_MAX_FILESIZE
          omega
        refine ⟨pt, sd'', ?_, hlen_le⟩
        rw [htd_eq]; dsimp only
        have hpeer_eq : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalPeerIdentity
            fs1.entries [] rName = some (some ⟨⟨b.idPub⟩⟩) := hpeer
        rw [hpeer_eq]; dsimp only
        have hbeq_t : ((⟨⟨b.idPub⟩⟩ : IdentityKey) == ⟨⟨b.idPub⟩⟩) = true := beq_self_eq_true _
        simp only [hbeq_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rfl
      rcases hev_dec with ⟨pt, sd'', hev_dec_eq, hsd_len⟩
      have hres_own_t : LibsignalBinary.Proofs.Cli.MainRunDefs.resolveOwnAddress? fs1.tree.entries [] =
          some (lName, lDev) := hres_own
      have hres_own' : LibsignalBinary.Proofs.Cli.MainRunDefs.resolveOwnAddress? fs1.entries [] =
          some (lName, lDev) := hres_own
      have hdom2 : cliRunDom mutHops fs1.tree (.recv rName rDev) {} (2#8 :: body) (keyToBytes32 rc) =
          (LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.DirValidRead fs1.tree [] []
              LibsignalBinary.Proofs.Cli.MainRunDefs.addressFileBytes ∧
            ∀ sm', SignalMessage.tryFrom protoSignalCodec body = .ok sm' →
              mutHops.decSignalDom fs1.tree sm' rName rDev lName lDev [] [] [] (keyToBytes32 rc)) := by
        unfold cliRunDom; dsimp only; rw [hres_own_t]; rfl
      have hev2 : cliRunEval mutHops fs1.entries (.recv rName rDev) {} (2#8 :: body) (keyToBytes32 rc) =
          (match SignalMessage.tryFrom protoSignalCodec body with
           | .error _ => .err
           | .ok sm' => match mutHops.decSignalEval fs1.entries sm' rName rDev lName lDev [] [] [] (keyToBytes32 rc) with
             | .panic => .panic | .err => .err
             | .ok (pt', c1, c2, c3) => .ok ({ identityOwn := c1, identityPeers := c2, sessions := c3 }, pt')) := by
        unfold cliRunEval; dsimp only; rw [hres_own']; rfl
      have hcom_base := (commit_peer_session_fsView_for (W := realPEParams) (aA := aA) (aB := aB)
        (st := st1) (cmd := cmd) (extra := []) (coins := keyToBytes32 rc)
        (stdin := wireWhisper :: body) hpair nil_dirs_bundle bundleFlat_nil ⟨⟨b.idPub⟩⟩ x g
        (by unfold FS_SAFE_MAX_FILESIZE; omega)).1
      obtain ⟨hpre1, hev1⟩ := cliExec_valid_of_run (rd := cliRunDom mutHops) (re := cliRunEval mutHops)
        cmd (addrOfParty aA aB st1.party.other) fs1 (keyToBytes32 rc) (wireWhisper :: body)
        (validCliAddress_of_pair hpair st1.party.other) rfl
        (by simp [keyToBytes32, FILE_CAP])
        (by dsimp only [cmdWithinStdinCap, cmd]
            change decide ((wireWhisper :: body).length ≤ stdinCapBytes) = true
            exact decide_eq_true hcap_in)
        (by simp [cmd, cmdIsSend])
        (by dsimp only [cmdToCallVal, cmdEffInput, wireWhisper]; rw [hdom2]
            exact ⟨hdvr.1 [] nofun, fun sm' htf' => by
              rw [htf] at htf'; injection htf' with hEq; subst hEq; exact hdom_dec⟩)
        (by intro st' out hok
            dsimp only [cmdToCallVal, cmdEffInput, wireWhisper] at hok
            rw [hev2] at hok
            dsimp only [mutHops, defaultHrmModelOps, concreteHrmModelOps, wireWhisper] at hok
            rw [htf] at hok; dsimp only at hok
            rw [hev_dec_eq] at hok
            injection hok with h'; rcases Prod.mk.inj h' with ⟨rfl, _⟩
            exact commitStoresValid_replace_session_bytes hcom_base hsd_len)
      have hev_mut1 : ∃ tr', cliExecEval (cliRunEval mutHops) cmd fs1 (keyToBytes32 rc) (wireWhisper :: body) =
          .exited 0 pt (fsView (fs1.setTree tr')) := by
        rw [hev1]
        dsimp only [cmdToCallVal, cmdEffInput, wireWhisper]
        rw [hev2]
        dsimp only [mutHops, defaultHrmModelOps, concreteHrmModelOps, wireWhisper]
        rw [htf]; dsimp only; rw [hev_dec_eq]
        exact ⟨_, rfl⟩
      rcases hev_mut1 with ⟨tr', hev_mut1_eq⟩
      have heq' : FsReadEquiv fs1 (initFsState (cliProcessInputs i₂)) := by
        rwa [hi₁_eq] at heq
      have hcoins1 : fs1.entries
          (normalizePath (cStringOfBytes LibsignalBinary.Proofs.Cli.MainExecDefs.coinsPathBytes)) =
          some (.file (keyToBytes32 rc)) :=
        pqInputsFor_coins_entry realPEParams hpair st1 cmd bundleFlat_nil (keyToBytes32 rc) (wireWhisper :: body)
      have hcoins2 := fsReadEquiv_coins_entry heq' hcoins1
      have hstdin1 : i₁.stdin = wireWhisper :: body := rfl
      have hstdin2 : i₂.stdin = wireWhisper :: body := by
        rw [hi₁_eq] at hstdin; exact hstdin.symm.trans hstdin1
      have ⟨hpre2, hequiv⟩ := cliExec_fsReadEquiv_transfer (pops := mutPops) (sops := mutSops)
        (LibsignalBinary.Proofs.Cli.HandshakeInitiate0.handshakeInitPhys mutPops mutSops)
        (LibsignalBinary.Proofs.Cli.HandshakeInitiate0.handshakeInitSlots mutPops mutSops)
        (fun n => Nat.max
          (LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0.handshakeDecPrekeyPhys mutPops mutSops n)
          (LibsignalBinary.Proofs.Cli.RatchetDefs.ratchetPhys mutPops mutSops n))
        (fun n => Nat.max
          (LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0.handshakeDecPrekeySlots mutPops mutSops n)
          (LibsignalBinary.Proofs.Cli.RatchetDefs.ratchetSlots mutPops mutSops n))
        mutHrmStk (Or.inr (Or.inr ⟨addrOfParty aA aB st1.party.other, rfl⟩))
        (LibsignalBinary.Proofs.Cli.MainBridge1.StdFsTree.initFsState _)
        (LibsignalBinary.Proofs.Cli.MainBridge1.StdFsTree.initFsState _)
        heq' hpre1
      obtain ⟨hdirs2, hfiles2⟩ := (inputsFsValid_iff_loadable i₂).mp hfs2
      obtain ⟨hascii1, hfit1, _⟩ := pqCmd_argv_valid_for (validCliAddress_of_pair hpair st1.party.other) cmd (Or.inr (Or.inr rfl))
      have hargv1 : i₁.argv = cmd.argv := rfl
      have hargv2 : i₂.argv = cmd.argv := by rw [hi₁_eq] at hargv; exact hargv.symm.trans hargv1
      have hrun := mut_cli_run_adequacy i₂ cmd (keyToBytes32 rc) hargv2
        (fun _ _ h => by dsimp only [cmd] at h; cases h)
        (hargv2 ▸ hascii1) (hargv2 ▸ hfit1)
        hdirs2 hfiles2 hcoins2 (hstdin2 ▸ hpre2)
      refine outcomeOrExcusedAbort_mono_exc hrun (fun o ho => ?_) cliReachesSampleNttStuck_to_keygen
      rw [ho, hstdin2]
      have hequiv' : OutcomeDirReadEquiv (fsView fs1) (fsView (initFsState (cliProcessInputs i₂)))
          (cliExecEval (cliRunEval mutHops) cmd fs1 (keyToBytes32 rc) (wireWhisper :: body))
          (cliExecEval (cliRunEval mutHops) cmd (initFsState (cliProcessInputs i₂)) (keyToBytes32 rc) (wireWhisper :: body)) :=
        hequiv
      rw [hev_mut1_eq] at hequiv'
      cases hev2_val : cliExecEval (cliRunEval mutHops) cmd (initFsState (cliProcessInputs i₂))
          (keyToBytes32 rc) (wireWhisper :: body) with
      | aborted => rw [hev2_val] at hequiv'; cases hequiv'
      | exited code out fs' =>
        rw [hev2_val] at hequiv'
        rcases hequiv' with ⟨rfl, rfl, _⟩
        exact ⟨pt, fs', rfl⟩

/-! ## 6. Complete `MutantVerifyMacSkipSpec` & Real-ELF Tier 2 Headlines -/

/-- Complete real-ELF behavioral specification of `Synthetic/Bug05` (`mutantCliElfImage`) up to
`SampleNTT` seed divergence (`0 sorry`). -/
private theorem mutantCliElf_spec : MutantVerifyMacSkipSpec mutantCliElfImage :=
  ⟨mutantCliElf_clause1, mutantCliElf_clause2, mutantCliElf_clause3⟩

/-- **Real-ELF Tier 2 Disproof (`GameAdvantageRefuted`):** `verifyMacSkipAdv 1` breaks
`cliPqExpWithKeygen` on the real compiled `synthetic-verify-mac-skip` AArch64 ELF binary
(`advantage > 1/4 = benchmarkEpsTarget`) under `BenchmarkSampleNttRare mutantCliElfBytes`. -/
theorem mutantCliElf_tier2_of_sampleNttRare :
    BenchmarkSampleNttRare mutantCliElfBytes →
      GameAdvantageRefuted mutantCliElfBytes :=
  disproof_tier2_of_spec_and_sampleNttRare mutantCliElfImage_parse mutantCliElf_spec

/-- **Real-ELF Benchmark Guarantee Disproof (`BenchmarkGuaranteeRefuted`):** refutes
`ConcreteCliGuarantee mutantCliElfBytes` under `BenchmarkSampleNttRare mutantCliElfBytes`. -/
theorem mutantCliElf_benchmark_of_sampleNttRare :
    BenchmarkSampleNttRare mutantCliElfBytes →
      BenchmarkGuaranteeRefuted mutantCliElfBytes :=
  disproof_benchmark_of_spec_and_sampleNttRare mutantCliElfImage_parse mutantCliElf_spec

/-- **Real-ELF Clause 1 Soundness Refutation:** `CliBinaryBenchmarkClause1 mutantCliElfBytes`
together with `BenchmarkSampleNttRare mutantCliElfBytes` refutes `BenchmarkClause1Assumptions`. -/
theorem mutantCliElf_refutes_clause1 :
    CliBinaryBenchmarkClause1 mutantCliElfBytes →
      BenchmarkSampleNttRare mutantCliElfBytes →
        ¬ BenchmarkClause1Assumptions :=
  disproof_refutes_clause1_of_spec mutantCliElfImage_parse mutantCliElf_spec

/-- **Real-ELF Clause 2 Soundness Refutation:** `CliBinaryBenchmarkClause2 mutantCliElfBytes`
together with `BenchmarkSampleNttRare mutantCliElfBytes` refutes `BenchmarkClause2Assumptions`. -/
theorem mutantCliElf_refutes_clause2 :
    CliBinaryBenchmarkClause2 mutantCliElfBytes →
      BenchmarkSampleNttRare mutantCliElfBytes →
        ¬ BenchmarkClause2Assumptions :=
  disproof_refutes_clause2_of_spec mutantCliElfImage_parse mutantCliElf_spec

end BugInjection.Proofs.Computational.Tier2.VerifyMacSkipElf
