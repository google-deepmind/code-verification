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
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Common.RflKernel
import LibsignalBinary.Proofs.LinkBase
import LibsignalBinary.Proofs.Runtime.Top
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Wire.Top
import LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures
import LibsignalBinary.Proofs.Spqr.Spec
import LibsignalBinary.Proofs.Spqr.Gf16Accel
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
import LibsignalBinary.Proofs.Protocol.Placement
import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx
import LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.SessionEncode1
import LibsignalBinary.Proofs.Protocol.SessionRecord1
import LibsignalBinary.Proofs.Cli.Coins
import LibsignalBinary.Proofs.Cli.IoBase
import LibsignalBinary.Proofs.Cli.IoDefs
import LibsignalBinary.Proofs.Cli.Io
import LibsignalBinary.Proofs.Cli.ParseDefs
import LibsignalBinary.Proofs.Cli.ParseAlloc
import LibsignalBinary.Proofs.Cli.Parse
import LibsignalBinary.Proofs.Cli.AutoCliTransfer
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.StoresDropSpe
import LibsignalBinary.Proofs.Cli.StoresDefs
import LibsignalBinary.Proofs.Cli.StoresSpecs
import LibsignalBinary.Proofs.Cli.StoresDirPath
import LibsignalBinary.Proofs.Cli.Stores1
import LibsignalBinary.Proofs.Cli.Stores
import LibsignalBinary.Proofs.Cli.StoresSessionPreKey1
import LibsignalBinary.Proofs.Cli.StoresSessionPreKey2
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr
import LibsignalBinary.Proofs.Cli.HandshakeBase
import LibsignalBinary.Proofs.Cli.RatchetDefs
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetDrop3
import LibsignalBinary.Proofs.Cli.SmallClonePool1
import LibsignalBinary.Proofs.Cli.SmallClonePool2
import LibsignalBinary.Proofs.Cli.SmallClonePool
import LibsignalBinary.Proofs.Cli.HrmSpecs
import LibsignalBinary.Proofs.Cli.MainRunDefs
import LibsignalBinary.Proofs.Cli.MainExecDefs
import LibsignalBinary.Proofs.Cli.MainExecParse1
import LibsignalBinary.Proofs.Cli.MainExecParse7
import LibsignalBinary.Proofs.Cli.MainExecStartup1
import LibsignalBinary.Proofs.Cli.MainExecStartup2
import LibsignalBinary.Proofs.Cli.MainExecStartup
import LibsignalBinary.Proofs.Cli.MainBridge2
import LibsignalBinary.Proofs.Cli.MainBridge3
import LibsignalBinary.Proofs.Cli.MainBridge5
import LibsignalBinary.Proofs.Cli.MainBridge8
import LibsignalBinary.Proofs.Cli.AddressParamDefs
import LibsignalBinary.Proofs.Cli.MainDeps
import LibsignalBinary.Proofs.Cli.LinkBudgets
import LibsignalBinary.Proofs.Cli.LinkPureLaws
import LibsignalBinary.Proofs.Cli.LinkExtExtraProjections
import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv
import LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3
import LibsignalBinary.Proofs.Cli.LinkExtProtocol1
import LibsignalBinary.Proofs.Cli.LinkExtProtocol
import BugInjection.Proofs.Computational.Tier1b.MutantStartup
import BugInjection.Proofs.Computational.Tier1b.RealCryptoCerts
import BugInjection.Proofs.Computational.Tier1b.Bug09Witness
import BugInjection.Proofs.Computational.Tier1b.Bug16Witness
import BugInjection.Proofs.Computational.Bug16.StoreSession
import BugInjection.Proofs.Computational.Bug16.DecryptPrekey0
import BugInjection.Proofs.Computational.Bug16.DecryptPrekey3
import BugInjection.Proofs.Computational.Bug16.MainRecv
import BugInjection.Proofs.Computational.Bug16.Carve

/-!
# Computational Disproof of `Synthetic/Bug16` (`synthetic-exit1-eager-session-commit`)

Unconditionally proves `BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes`
(`0` `sorry`, standard axioms only) on the stock-linked AArch64 `libsignal-cli` mutant ELF for
`synthetic-exit1-eager-session-commit` (`message_decrypt_prekey` calls `store_session` before
`try_decrypt_from_record` and `Dir::put` flushes eagerly to disk via `write_file`).

## Proof Structure
1. **Static ELF64 carving (`Bug16.Carve`):** carves `mutantCliElfBytes` against `bug16Pl`,
   projecting `CliNonProtocolLoaded` (`CliAllLoadedCtx` omitting `CliStoresDirPutCtx`),
   `EdwardsTorsionFreeCtx`, `ProtocolFullLoadedCtx`, `ProtocolRatchetPanicLocRoCtx`, and the
   mutant `Dir::put<String>`, `store_session::{closure#0}`, `message_decrypt_prekey::{closure#0}`,
   `decrypt_prekey`, and local `libsignal_cli_handshake` helper atoms.
2. **Patched machine-code contracts (`Bug16.StoreSession`, `Bug16.DecryptPrekey0`–`3`,
   `Bug16.MainRecv`):** proves `bug16_cli_exec_main_recv_err_ok` through clean `main` and
   `libsignal_cli::run` calling mutated `decrypt_prekey` and `Dir::put<String>`, exiting `1`
   with empty `stdout` and `"sessions/<alice>"` eagerly committed on disk.
3. **Whole-process execution (`MutantStartup`):** drives `_start → main → exit_group(1)` on
   `bug16Inputs`, establishing `cliRun elf bug16Inputs = some (.exited 1 [] (fsView ...))`.
4. **Pure separation (`Bug16Witness`):** `bug16_refute_of_exit1_dirty_session` refutes
   `CliPqxdhElfCorrect` (`BinaryRefinementRefuted`) against clean `pqRecvPrekeyModel` (`some none`).
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 4000000

namespace BugInjection.Mutants.Synthetic.Bug16.DisproofComputational

open Arm64
open Arm64.Process (ProcessOutcome bytesOfString initFsState)
open AtomSep (
  SepProp SepPersistent Dfrac Entails VaGranularity AbiCallOk Reaches emp
  ptsTo ptsToU64 stdoutStream stderrStream fsEntries
  pure_elim pure_intro pure_sepConj_elim_left pure_sepConj_intro_left
  sepExists_intro sepExists_elim sepConj_emp sepConj_mono sepConj_mono_right
  sepConj_elim_left sepExists_sepConj_left updateFsEntries
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open AtomSep.Process (execveArgvPtr)
open VerifiedLibraries.MuslRust (builtin_tlsAtom MuslAllocVmaDepsIfaceAt)
open VerifiedLibraries.MuslRust.Pure (copyTlsTp8)
open VerifiedLibraries.Mallocng (
  MallocngIface MallocngPlacement MallocngBlock mkMallocngIfaceGib2
)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustDeallocSym)
open scoped LibsignalBinary.Proofs.Common.RflKernel
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (PublicKey IdentityKey PrivateKey KeyPair)
open CryptoVerification.E2E (djbKey kyberKey wirePrekey)
open CryptoVerification.BugInjection (
  mutantCliElfBytes mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes
  mutantCliBinTlsVaddr mutantCliBinTlsIdx
)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open CryptoVerification.SignalSession (
  Cmd Outcome OutcomeMatchesProcess cliProcessInputs fsView partyAddress
  realCrypto realPEParams realPqxdhPrims
)
open LibsignalBinary.Proofs.Runtime.StartupCli.Defs (transparentArgvPairs)
open LibsignalBinary.Proofs.Runtime.StartupCli.Top (transparent_argvPtr_tail_bound)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoSessionData ProtoChainData)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.DropGlue (dropGlueSessionStructureSpec)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  protocolRatchetPqxdhCtx_to_consumeMk protocolRatchetPqxdhCtx_to_handshakeKeysDerive
  protocolRatchetPqxdhCtx_to_initBobSession protocolRatchetPqxdhCtx_to_pqxdhAccept
  protocolRatchetPqxdhCtx_to_rootKeyCreateChain
)
open LibsignalBinary.Proofs.Protocol.BundleLoadedCtx (
  protocolFullLoadedCtx_to_codecsCore protocolFullLoadedCtx_to_findRecvChain
  protocolFullLoadedCtx_to_pqxdhCanon protocolFullLoadedCtx_to_ratchetPqxdh
  protocolFullLoadedCtx_to_sessionSerialize protocolFullLoadedCtx_to_setSessionState
)
open LibsignalBinary.Proofs.Cli.IoDefs (
  FILE_CAP IO_STEP_PHYS IO_STEP_SLOTS IO_CALL_PHYS IO_CALL_SLOTS
)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (
  freeBlockNoRefundSpec dealloc_no_refund_in_runtime_ctx
  cliDropGlueSpeAtom cliDropGlueSpeJtAtom
)
open LibsignalBinary.Proofs.Cli.StoresDropSpe (
  dropGlueSpeAnySpec cli_drop_glue_spe_val_raw_ok
)
open LibsignalBinary.Proofs.Cli.StoresDefs (
  ADDR_TEXT_PHYS ADDR_TEXT_SLOTS DIR_GET_PHYS DIR_GET_SLOTS
  DECIMAL_PHYS DECIMAL_SLOTS DECODE_SPK_PHYS DECODE_SPK_SLOTS sessionsDirBytes
)
open LibsignalBinary.Proofs.Cli.StoresSpecs (CliStoresExtDeps)
open LibsignalBinary.Proofs.Cli.Stores1 (
  abiCallOk_of_pre_false address_text_stores_ok cliMainRunLeafDeps_mk
  cliStoresIntraDeps_mk_with_put decode_kyber_pre_key_ok
)
open LibsignalBinary.Proofs.Cli.MainDeps (storesPollStack_le)
open LibsignalBinary.Proofs.Cli.LinkPureLaws (cliProtocolFullLawsFor_holds)
open LibsignalBinary.Proofs.Cli.StoresSessionPreKey1 (pers_pair store_session_vtable_loaded)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (parseCliAddress CliHwStorageInv addressTextBytes)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (handshakeDecryptPrekeySym)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  stores_trait_vtables_of_mainCore_ctx storeSessionFutVtAtom storeSessionPollAtom
)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  dropGlueProcessPrekeyImplNoopSpec tryDecryptFromRecordClosureSpec
  handshakeDropGlueChainAtom handshakeDropGlueSessionStructureAtom
)
open LibsignalBinary.Proofs.Cli.AutoCliTransfer (
  PlRemap checkTwinCodeAtom ctx_codeAtomLoaded_of_checkTwin
  ctx_roDataAtomLoaded_of_checkTwin abiCallOk_of_twin_entry
)
open LibsignalBinary.Proofs.Cli.RatchetDefs (
  chainCloneAtom dropChainAtom dropSessionStructureAtom
  amortizedProtoChainClonePhys amortizedProtoChainCloneSlots
  mallocPhysCost_le_linear mallocSlotsCost_le_const
)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (dealloc_no_refund_in_rt_ctx)
open LibsignalBinary.Proofs.Cli.RatchetDrop3 (drop_glue_session_structure_code_ok)
open LibsignalBinary.Proofs.Cli.SmallClonePool1 (
  SMALL_POOL_ENTRY_PHYS SMALL_POOL_ENTRY_SLOTS
)
open LibsignalBinary.Proofs.Cli.SmallClonePool2 (
  amortizedChainCloneSpec amortized_chain_clone_raw_ok
)
open LibsignalBinary.Proofs.Cli.SmallClonePool (
  SmallClonePoolHeap smallClonePoolHeap_mono enter_smallClonePool exit_smallClonePool
  rust_alloc_amortized_in_runtime_ctx
)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  cliRunSpec cliAllLoadedCtx_to_mainCore cliAllLoadedCtx_to_parse cliAllLoadedCtx_to_stores
  cliAllLoadedCtx_to_storesDrop
)
open LibsignalBinary.Proofs.Cli.MainExecDefs (coinsPathBytes mainStackNeed MainCalleeDeps)
open LibsignalBinary.Proofs.Cli.MainExecStartup1 (
  cliInputs0 cliInputs0_valid cli_loadState_sp_and_cap
  transparentArgvPairs_cliInputs0_length transparentArgvPairs_cliInputs0_snd
)
open LibsignalBinary.Proofs.Cli.MainExecStartup2 (
  CliAbortEnv CliAbortTidEnv CliAbortRunEnv CliAbortPre
  CliMainStartupCtx CliMainSpatialPre
)
open LibsignalBinary.Proofs.Cli.MainExecStartup (cliMkMallocngGib2)
open LibsignalBinary.Proofs.Cli.MainBridge2 (validCliAddress_of_pair)
open LibsignalBinary.Proofs.Cli.MainBridge3 (
  dirGetOpt_pqInputsFor dirValidRead_pqInputsFor spkFileBounded_pqInputsFor
)
open LibsignalBinary.Proofs.Cli.MainBridge5 (evalLoadSession_pqInputsFor storesEval_pqInputsFor)
open LibsignalBinary.Proofs.Cli.MainBridge8 (
  pqCmd_argv_valid_for pqInputs_dirs_loadable pqInputsFor_files_loadable pqInputsFor_coins_entry
)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  pqRecvInputsFor_partyAddress pqxdhPartyInSpecDomainFor_partyAddress_iff
  validAddressPair_partyAddress
)
open LibsignalBinary.Proofs.Cli.LinkBudgets (
  cliKeyCodecPhys cliKeyCodecSlots cliProtocolOps cliSessCodecPhys cliSessCodecSlots
  cliStoresSpqrOps
)
open LibsignalBinary.Proofs.Cli.LinkExtExtraProjections (
  cliRuntimeFmtPlacement_of_full nonProtocol_to_cliRuntimeFmt
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  cliStartupPlacement_of_full cli_memcpy_uninit_of_nonProtocol
  nonProtocol_to_cliAll nonProtocol_to_core nonProtocol_to_runtime nonProtocol_to_wire
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3 (
  cli_spqr_initial_state_b2a_bounded_of_nonProtocol cli_spqr_initial_state_of_nonProtocol
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (mainCtx_to_mCtx mainCtx_to_maxLogOff)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (
  cliExtProtocol_of_ratchetCore cli_decode_varint_slow_of_nonProtocol
  cli_handshake_keys_derive_of_ctx cli_identity_key_decode_of_nonProtocol
  cli_identity_key_pair_try_from_of_nonProtocol cli_initialize_bob_session_of_ctxs
  cli_kem_pub_key_len_of_nonProtocol cli_pksm_try_from_of_ctx
  cli_pre_key_record_deserialize_of_nonProtocol cli_protocolExtWire_of_nonProtocol
  cli_public_key_eq_of_nonProtocol cli_public_key_serialize_of_nonProtocol
  cli_ratchet_consume_mk_of_ctxs cli_ratchet_find_recv_ck_of_ctx
  cli_root_key_create_chain_of_ctx cli_service_id_parse_of_nonProtocol
  cli_session_record_deserialize_of_nonProtocol cli_session_record_serialize_of_nonProtocol
  cli_set_session_state_of_ctx cli_signal_msg_try_from_of_ctx
)
open BugInjection.Proofs.Computational.Tier1b.MutantStartup (
  MutantCliStartupPlacement cliAllLoadedCtx_to_mutantStartupCli cli_mutant_runsTo_of_main_gib2
)
open BugInjection.Proofs.Computational.Tier1b.RealCryptoCerts (
  certPk1 certPk3 certPk4 certPk6 certSk3 certSk4 certSk4_clamped
)
open BugInjection.Proofs.Computational.Tier1b.Bug09Witness (
  bug09KpkPub bug09KpkSec bug09KpkSec_terminates
)
open BugInjection.Proofs.Computational.Tier1b.Bug16Witness (
  bug16BobSd bug16DirtyEntries bug16Entries bug16Inputs bug16LDev bug16LName bug16Msg
  bug16PeerAddr bug16ProtocolOps bug16RDev bug16RName bug16Rc bug16SessBs bug16SessRelBytes
  bug16SpkB bug16StB0 bug16_bobEval_ok bug16_bobSd_bounded bug16_bobSd_cloneBounded
  bug16_bobSd_serBounded bug16_bobSd_shape bug16_bobSd_ver bug16_commit_sess_valid
  bug16_pksmParse bug16_refute_of_exit1_dirty_session bug16_stB0_in_domain bug16_stdin_le
  keyPairOf_certSk3 keyPairOf_certSk4
)
open BugInjection.Proofs.Computational.Bug16.StoreSession (
  BUG16_DIR_PUT_PHYS BUG16_DIR_PUT_SLOTS
  bug16DirPutStringAtom bug16StoreSessionPollAtom bug16StoreSessionPollSpec
  bug16StoreSessionPhys bug16StoreSessionSlots bug16WriteEntries
  bug16_dir_put_string_empty_ok bug16_store_session_poll_ok
)
open BugInjection.Proofs.Computational.Bug16.DecryptPrekey0 (
  b16ChainCloneAtomId b16DropPpiAtomId b16DropSpeAtomId b16DropSsAtomId
  b16TryDecClosureAtomId bug16ChainClonePhys bug16ChainCloneSlots bug16ChainCloneSpec
  bug16DecryptPrekeyAtom Bug16MdpDeps
)
open BugInjection.Proofs.Computational.Bug16.DecryptPrekey3 (
  Bug16MdpWitnessHyps bug16MdpClosurePhys bug16MdpClosureSlots bug16MdpClosureStack
  bug16Phase1Phys bug16Phase1Slots bug16Phase2Phys bug16Phase2Slots
  bug16Phase3Phys bug16Phase3Slots bug16Phase3Stack bug16Phases12Phys bug16Phases12Slots
)
open BugInjection.Proofs.Computational.Bug16.MainRecv (
  bug16CliRunPhys bug16CliRunSlots bug16CliRunStack
  bug16MainPhys bug16MainSlots bug16MainRecvSpec bug16MainRecvSpec_frameX30
  bug16_cli_exec_main_recv_err_ok
)
open BugInjection.Proofs.Computational.Bug16.Carve (
  bug16FullPlacement bug16LoadedCtx bug16Pl bug16TlsLayout bug16WritableInit
  bug16_carve_static bug16_edwardsTorsionFree_ok bug16_mutant_atoms_ok
  bug16_nonProtocol_loaded_ok bug16_parse_ok bug16_protocolCoreSubCtxs_ok
  bug16_protocolFull_loaded_ok bug16_ratchetPanicLoc_ok bug16_writable_ok
)

-- Guard against building against any image or ELF other than `synthetic-exit1-eager-session-commit`.
#guard CryptoVerification.BugInjection.mutant == "synthetic-exit1-eager-session-commit"
#guard CryptoVerification.BugInjection.sessionCodeSha256 !=
  CryptoVerification.BugInjection.cleanCodeSha256
#guard CryptoVerification.BugInjection.mutantCliElfSha256 !=
  CryptoVerification.BugInjection.cleanCliElfSha256

/-! ## 1. Local `Bug16` Handshake Helper Contracts (Zero `CliHrmLoadedCtx` Dependency) -/

private abbrev b16DropPpiAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNCNvNtCsaH01afIOROt_18libsignal_protocol7session19process_prekey_impl0ECsluRIhIFoUaA_23libsignal_cli_handshakeAtom

private abbrev b16TryDecAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1pAtom

private abbrev b16ChainCloneAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom

private abbrev b16DropSpeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom

private abbrev b16DropSpeJtAtom :=
  CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_handshake_858b7acd910a81fd_libsignal_cli_handshake_fa6610a61f9b0302_cgu_0_rcgu_rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom

private theorem b16_drop_ppi_noop_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (selfPtr : BitVec 64) (dq : Dfrac) (st : BitVec 8)
    (hcode : ctx ⊢ CodeAtomLoaded b16DropPpiAtom pl) :
    AbiCallOk onExit (pl.atomAddr b16DropPpiAtomId) ctx
      (dropGlueProcessPrekeyImplNoopSpec selfPtr dq st) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [dropGlueProcessPrekeyImplNoopSpec]
  refine LibsignalBinary.Proofs.Cli.ParseAlloc.reaches_pure_4th fun ⟨hx0, hst⟩ => ?_
  subst hx0
  have hcases : st = 0#8 ∨ st = 1#8 ∨ st = 2#8 := by
    have : st.toNat = 0 ∨ st.toNat = 1 ∨ st.toNat = 2 := by omega
    rcases this with h | h | h
    · left; exact BitVec.eq_of_toNat_eq h
    · right; left; exact BitVec.eq_of_toNat_eq h
    · right; right; exact BitVec.eq_of_toNat_eq h
  rcases hcases with rfl | rfl | rfl <;>
    (sym_stack_alloc 48; sym_steps; sym_stack_free; sym_ret)

private theorem b16_try_dec_closure_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded b16TryDecAtom pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl) :
    AbiCallOk onExit (pl.atomAddr b16TryDecClosureAtomId) ctx
      tryDecryptFromRecordClosureSpec := by
  have hlog_pts : ctx ⊢ ptsToU64 (pl.symAddr LibsignalBinary.Proofs.Protocol.Placement.maxLogLevelFilterSym)
      .discarded 0#64 := hlog
  apply AbiCallOk.mono_ctx (pers_pair hcode hlog_pts)
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [tryDecryptFromRecordClosureSpec]
  sym_stack_alloc 432; sym_steps; sym_stack_free; sym_ret

private def b16ChainCloneRemap : PlRemap :=
  { atoms := [(chainCloneAtom.id, .atom b16ChainCloneAtomId 0)] }

private theorem b16_chain_clone_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : AtomSep.GName)
    (frame : SepProp)
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded b16ChainCloneAtom pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (hmem : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (VerifiedLibraries.MuslRust.memcpyUninitSpec dq bs))
    (sr src : BitVec 64) (dq : Dfrac) (ch : ProtoChainData) (pa sa : Nat) :
    let m := LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a.mallocngWithFrame
      (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ) frame
    AbiCallOk onExit (pl.atomAddr b16ChainCloneAtomId) ctx
      (bug16ChainCloneSpec m.Heap m.Block m.Block sr src dq ch pa sa m.mallocStackNeed) := by
  dsimp only
  let m0 := mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
  let pa0 := pa - SMALL_POOL_ENTRY_PHYS
  let sa0 := sa - SMALL_POOL_ENTRY_SLOTS
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) (pl := pl) hplR hrt
  have hraw := amortized_chain_clone_raw_ok (pl := b16ChainCloneRemap.apply pl)
    (SmallClonePoolHeap γ pl) (MallocngBlock γ) 4880 m0.Block sr src dq ch pa0 sa0
    (ctx_codeAtomLoaded_of_checkTwin (m := b16ChainCloneRemap) hcode (by rfl_kernel))
    (b16ChainCloneRemap.apply_no_veneers hno_ven chainCloneAtom.id)
    hshim (hmem dq) smallClonePoolHeap_mono
    (fun pa' sa' => rust_alloc_amortized_in_runtime_ctx hplM muslDeps auxvPtr pairs randPtr rand16
      secureByte γ hplR hrt hm pa' sa')
  have hraw' := abiCallOk_of_twin_entry (m := b16ChainCloneRemap)
    (aSrc := b16ChainCloneAtom) (aDst := chainCloneAtom) (by rfl_kernel) hraw
  have hbase : AbiCallOk onExit (pl.atomAddr b16ChainCloneAtomId) ctx
      (bug16ChainCloneSpec m0.Heap m0.Block m0.Block sr src dq ch pa sa m0.mallocStackNeed) := by
    refine AbiCallOk.conseq
      (spec := amortizedChainCloneSpec (SmallClonePoolHeap γ pl) (MallocngBlock γ)
        m0.Block sr src dq ch pa0 sa0 4880)
      (by dsimp only [bug16ChainCloneSpec, amortizedChainCloneSpec]; change 208 + 4880 ≤ 208 + 4880; omega)
      (fun rb => ?_) (fun _ _ => ?_) hraw'
    · dsimp only [bug16ChainCloneSpec, amortizedChainCloneSpec]
      refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, hpa, hsa⟩ => ?_
      have hpa_eq : pa = pa0 + SMALL_POOL_ENTRY_PHYS := by
        dsimp only [pa0, bug16ChainClonePhys] at hpa ⊢; omega
      have hsa_eq : sa = sa0 + SMALL_POOL_ENTRY_SLOTS := by
        dsimp only [sa0, bug16ChainCloneSlots] at hsa ⊢; omega
      refine pure_sepConj_intro_left ⟨h1, h2, h3, h4,
        by dsimp only [pa0, bug16ChainClonePhys] at hpa ⊢; omega,
        by dsimp only [sa0, bug16ChainCloneSlots] at hsa ⊢; omega⟩ ?_
      refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
      change VerifiedLibraries.Mallocng.MallocngHeapPAt .gib2
        VerifiedLibraries.Mallocng.Gib2IfacePred γ pl pa sa ⊢ SmallClonePoolHeap γ pl pa0 sa0
      rw [hpa_eq, hsa_eq]
      exact enter_smallClonePool γ pl pa0 sa0
    · dsimp only [bug16ChainCloneSpec, amortizedChainCloneSpec]
      refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
      have hpa_sub : pa0 - amortizedProtoChainClonePhys ch = pa - bug16ChainClonePhys ch := by
        dsimp only [pa0, bug16ChainClonePhys]; omega
      have hsa_sub : sa0 - amortizedProtoChainCloneSlots ch = sa - bug16ChainCloneSlots ch := by
        dsimp only [sa0, bug16ChainCloneSlots]; omega
      rw [hpa_sub, hsa_sub]
      exact exit_smallClonePool γ pl _ _
  refine AbiCallOk.conseq
    (spec := (bug16ChainCloneSpec m0.Heap m0.Block m0.Block sr src dq ch pa sa m0.mallocStackNeed).frame frame)
    (Nat.le_refl _) (fun _ => ?_) (fun _ _ => ?_) (AbiCallOk.frame frame hbase)
  · dsimp only [AtomSep.AbiSpec.frame, bug16ChainCloneSpec,
      LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a.mallocngWithFrame]; sep_perm
  · dsimp only [AtomSep.AbiSpec.frame, bug16ChainCloneSpec,
      LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a.mallocngWithFrame]; sep_perm

private def b16DropSsRemap : PlRemap :=
  { atoms := [
      (dropSessionStructureAtom.id, .atom handshakeDropGlueSessionStructureAtom.id 0),
      (dropChainAtom.id, .atom handshakeDropGlueChainAtom.id 0)
    ] }

private theorem b16_drop_ss_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hss : ctx ⊢ CodeAtomLoaded handshakeDropGlueSessionStructureAtom pl)
    (hch : ctx ⊢ CodeAtomLoaded handshakeDropGlueChainAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (haddr : pl.atomAddr b16DropSsAtomId = pl.atomAddr handshakeDropGlueSessionStructureAtom.id)
    (selfPtr : BitVec 64) (sd : ProtoSessionData) (pa sa : Nat) :
    AbiCallOk onExit (pl.atomAddr b16DropSsAtomId) ctx
      (dropGlueSessionStructureSpec m.Heap m.Block selfPtr sd pa sa m.freeStackNeed) := by
  rw [haddr]
  have hok := drop_glue_session_structure_code_ok (b16DropSsRemap.liftMallocng m) selfPtr sd pa sa
    ⟨b16DropSsRemap.apply_no_veneers hno_ven,
     fun ptr req pa' sa' => dealloc_no_refund_in_rt_ctx m ptr req pa' sa' hplR hrt hm⟩
    (ctx_codeAtomLoaded_of_checkTwin hss (by rfl_kernel))
    (ctx_codeAtomLoaded_of_checkTwin hch (by rfl_kernel))
  have hok' := abiCallOk_of_twin_entry (m := b16DropSsRemap)
    (aSrc := handshakeDropGlueSessionStructureAtom) (aDst := dropSessionStructureAtom)
    (by decide) hok
  exact AbiCallOk.conseq
    (spec := LibsignalBinary.Proofs.Cli.RatchetDrop3.dropGlueSessionStructureSpec
      m.Heap m.Block selfPtr sd pa sa m.freeStackNeed)
    (by dsimp [LibsignalBinary.Proofs.Cli.RatchetDrop3.dropGlueSessionStructureSpec,
      dropGlueSessionStructureSpec]; omega)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hok'

private def b16DropSpeRemap : PlRemap :=
  { atoms := [
      (cliDropGlueSpeAtom.id, .atom b16DropSpeAtomId 0),
      (cliDropGlueSpeJtAtom.id, .atom b16DropSpeJtAtom.id 0)
    ] }

private theorem b16_drop_spe_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded b16DropSpeAtom pl)
    (hjt : ctx ⊢ RODataAtomLoaded b16DropSpeJtAtom pl)
    (hdealloc : ∀ ptr req pa sa, AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed))
    (selfPtr : BitVec 64) (pa sa : Nat) :
    AbiCallOk onExit (pl.atomAddr b16DropSpeAtomId) ctx
      (dropGlueSpeAnySpec m.Heap m.Block selfPtr pa sa m.freeStackNeed) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [dropGlueSpeAnySpec]
  sym_open_inv [LibsignalBinary.Proofs.Protocol.DefsLayout.SignalProtocolErrorAnyOwn]
  have hval := abiCallOk_of_twin_entry (m := b16DropSpeRemap)
    (aSrc := b16DropSpeAtom) (aDst := cliDropGlueSpeAtom) (by rfl_kernel)
    (cli_drop_glue_spe_val_raw_ok (pl := b16DropSpeRemap.apply pl)
      (b16DropSpeRemap.liftMallocng m) selfPtr rv pa sa
      (b16DropSpeRemap.apply_no_veneers hno_ven)
      (ctx_codeAtomLoaded_of_checkTwin hcode (by rfl_kernel))
      (ctx_roDataAtomLoaded_of_checkTwin hjt (by rfl_kernel))
      (fun ptr req => hdealloc ptr req pa sa))
  have hcall := hval rb0 (32 + m.freeStackNeed) hsp0 (Nat.le_refl _)
  dsimp only [LibsignalBinary.Proofs.Cli.StoresDropSpe.dropGlueSpeValSpec] at hcall
  exact Reaches.mono_pre
    (by rw [LibsignalBinary.Proofs.Cli.StoresDrop1.pure_eq_true ‹rb0.x0 = selfPtr›]; sep_frame) hcall

private theorem list_getElem_congr {α : Type} {l1 l2 : List α} (h : l1 = l2) (k : Nat)
    (hk1 : k < l1.length) (hk2 : k < l2.length) : l1[k] = l2[k] := by
  subst h; rfl

private noncomputable abbrev b16Ops :
    LibsignalBinary.Proofs.Cli.ExtDepsProtocol.CliProtocolModelOps :=
  LibsignalBinary.Proofs.Cli.LinkExtProtocol.cliProtocolOpsWith False False
    (fun _ _ => False) True True True true cliProtocolOps.tryDecryptPred cliProtocolOps.bobPre
    cliProtocolOps.bobEval cliProtocolOps.createChainEval
    ⟨cliProtocolOps.consumeMkEval, cliProtocolOps.consumeMk_seed_len_lt⟩
    cliProtocolOps.consumeMkDom cliProtocolOps.verifyMacEval cliProtocolOps.deriveKeys true
    cliProtocolOps.signalMsgTryFromDom cliProtocolOps.signalMsgTryFromEval
    cliProtocolOps.signalMsgTryFrom_ser_len True False

private theorem bug16_main_budgets_le (sd : ProtoSessionData) (sc : ProtoChainData)
    (hbd : LibsignalBinary.Proofs.Cli.MainBridge3.SessionDataBounded sd)
    (hsc_rk : sc.senderRatchetKey.length = 33) (hsc_sk : sc.senderRatchetKeyPrivate.length = 32)
    (hsc_ck : ∃ ck, sc.chainKey = some ck ∧ ck.key.length = 32)
    (hsc_mks : sc.messageKeys = []) :
    bug16MainPhys b16Ops cliStoresSpqrOps sd sc ≤ 2 ^ 30 ∧
    bug16MainSlots b16Ops cliStoresSpqrOps sd sc ≤ 130800 := by
  have hpq_le : sd.pqRatchetState.length ≤ 286196 := hbd.2.2.2.1
  have hmp_pq := mallocPhysCost_le_linear sd.pqRatchetState.length
  have hms_pq := mallocSlotsCost_le_const sd.pqRatchetState.length
  rcases hsc_ck with ⟨ck, hck_eq, hck_len⟩
  have hch_p : bug16ChainClonePhys sc ≤ 2000000 := by
    unfold bug16ChainClonePhys SMALL_POOL_ENTRY_PHYS
      LibsignalBinary.Proofs.Cli.SmallClonePool1.POOL_PHYS_POT_MAX
      LibsignalBinary.Proofs.Cli.SmallClonePool1.POOL_PHYS_RESERVE
      amortizedProtoChainClonePhys
      LibsignalBinary.Proofs.Cli.RatchetDefs.optChainKeyClonePhysCost
      LibsignalBinary.Proofs.Cli.RatchetDefs.amortizedVecMkClonePhys
    rw [hck_eq, hsc_mks]
    dsimp only
    unfold LibsignalBinary.Proofs.Cli.RatchetDefs.vecU8ClonePhysCost
    rw [hsc_rk, hsc_sk, hck_len]
    decide
  have hch_s : bug16ChainCloneSlots sc ≤ 256 := by
    unfold bug16ChainCloneSlots SMALL_POOL_ENTRY_SLOTS
      LibsignalBinary.Proofs.Cli.SmallClonePool1.POOL_SLOTS_WARMUP
      LibsignalBinary.Proofs.Cli.SmallClonePool1.POOL_SLOTS_RESERVE
      amortizedProtoChainCloneSlots
      LibsignalBinary.Proofs.Cli.RatchetDefs.optChainKeyCloneSlotsCost
      LibsignalBinary.Proofs.Cli.RatchetDefs.amortizedVecMkCloneSlots
    rw [hck_eq, hsc_mks]
    dsimp only
    unfold LibsignalBinary.Proofs.Cli.RatchetDefs.vecU8CloneSlotsCost
    rw [hsc_rk, hsc_sk, hck_len]
    decide
  have hloc : sd.localIdentityPublic.length ≤ 64 := hbd.2.2.2.2.1
  have hrem : sd.remoteIdentityPublic.length ≤ 64 := hbd.2.2.2.2.2.1
  have hrk : sd.rootKey.length ≤ 64 := hbd.2.2.2.2.2.2.1
  have habk : sd.aliceBaseKey.length ≤ 64 := hbd.2.2.2.2.2.2.2.1
  have hmp_loc := mallocPhysCost_le_linear sd.localIdentityPublic.length
  have hmp_rem := mallocPhysCost_le_linear sd.remoteIdentityPublic.length
  have hmp_rk := mallocPhysCost_le_linear sd.rootKey.length
  have hmp_abk := mallocPhysCost_le_linear sd.aliceBaseKey.length
  have hms_loc := mallocSlotsCost_le_const sd.localIdentityPublic.length
  have hms_rem := mallocSlotsCost_le_const sd.remoteIdentityPublic.length
  have hms_rk := mallocSlotsCost_le_const sd.rootKey.length
  have hms_abk := mallocSlotsCost_le_const sd.aliceBaseKey.length
  have h16p := mallocPhysCost_le_linear 16
  have h17p := mallocPhysCost_le_linear 17
  have h21p := mallocPhysCost_le_linear 21
  have h24p := mallocPhysCost_le_linear 24
  have h32p := mallocPhysCost_le_linear 32
  have h33p := mallocPhysCost_le_linear 33
  have h192p := mallocPhysCost_le_linear 192
  have h1568p := mallocPhysCost_le_linear 1568
  have h3168p := mallocPhysCost_le_linear 3168
  have h16s := mallocSlotsCost_le_const 16
  have h17s := mallocSlotsCost_le_const 17
  have h21s := mallocSlotsCost_le_const 21
  have h24s := mallocSlotsCost_le_const 24
  have h32s := mallocSlotsCost_le_const 32
  have h33s := mallocSlotsCost_le_const 33
  have h192s := mallocSlotsCost_le_const 192
  have h1568s := mallocSlotsCost_le_const 1568
  have h3168s := mallocSlotsCost_le_const 3168
  have hcPhys : cliSessCodecPhys ≤ 120000000 := by decide
  have hcSlots : cliSessCodecSlots ≤ 13000 := by decide
  have hkPhys : cliKeyCodecPhys ≤ 35000000 := by decide
  have hkSlots : cliKeyCodecSlots ≤ 2048 := by decide
  have htfP : LibsignalBinary.Proofs.Protocol.PoolAlloc4a.TRY_FROM_POOL_PHYS ≤ 70000000 := by decide
  have htfS : LibsignalBinary.Proofs.Protocol.PoolAlloc4a.TRY_FROM_POOL_SLOTS ≤ 8192 := by decide
  unfold bug16MainPhys bug16MainSlots bug16CliRunPhys bug16CliRunSlots
    bug16MdpClosurePhys bug16MdpClosureSlots bug16Phases12Phys bug16Phases12Slots
    bug16Phase1Phys bug16Phase1Slots bug16Phase2Phys bug16Phase2Slots
    bug16Phase3Phys bug16Phase3Slots bug16StoreSessionPhys bug16StoreSessionSlots
    BUG16_DIR_PUT_PHYS BUG16_DIR_PUT_SLOTS
  dsimp only [b16Ops, LibsignalBinary.Proofs.Cli.LinkExtProtocol.cliProtocolOpsWith,
    cliProtocolOps, cliStoresSpqrOps,
    LibsignalBinary.Proofs.Cli.MainDeps.concreteStoresSpqrOps,
    LibsignalBinary.Proofs.Cli.Stores1.storesSessPollPhys,
    LibsignalBinary.Proofs.Cli.Stores1.storesSessPollSlots,
    LibsignalBinary.Proofs.Cli.Stores1.storesKeyPollPhys,
    LibsignalBinary.Proofs.Cli.Stores1.storesKeyPollSlots,
    LibsignalBinary.Proofs.Cli.Stores1.STORES_POLL_FIXED_PHYS,
    LibsignalBinary.Proofs.Cli.Stores1.STORES_POLL_FIXED_SLOTS,
    LibsignalBinary.Proofs.Cli.Stores1.STORES_SPK_POLL_PHYS,
    LibsignalBinary.Proofs.Cli.Stores1.STORES_SPK_POLL_SLOTS,
    LibsignalBinary.Proofs.Cli.Stores1.STORES_KPK_POLL_PHYS,
    LibsignalBinary.Proofs.Cli.Stores1.STORES_KPK_POLL_SLOTS,
    IO_STEP_PHYS, IO_STEP_SLOTS, IO_CALL_PHYS, IO_CALL_SLOTS,
    DIR_GET_PHYS, DIR_GET_SLOTS, ADDR_TEXT_PHYS, ADDR_TEXT_SLOTS,
    LibsignalBinary.Proofs.Cli.StoresDirPath.DIR_PATH_PHYS,
    LibsignalBinary.Proofs.Cli.StoresDefs.PATH_SLOTS]
  generalize sd.pqRatchetState.length = nPq at hpq_le hmp_pq hms_pq ⊢
  generalize sd.localIdentityPublic.length = nLoc at hloc hmp_loc hms_loc ⊢
  generalize sd.remoteIdentityPublic.length = nRem at hrem hmp_rem hms_rem ⊢
  generalize sd.rootKey.length = nRk at hrk hmp_rk hms_rk ⊢
  generalize sd.aliceBaseKey.length = nAbk at habk hmp_abk hms_abk ⊢
  generalize bug16ChainClonePhys sc = nChP at hch_p ⊢
  generalize bug16ChainCloneSlots sc = nChS at hch_s ⊢
  generalize cliSessCodecPhys = nCp at hcPhys ⊢
  generalize cliSessCodecSlots = nCs at hcSlots ⊢
  generalize cliKeyCodecPhys = nKp at hkPhys ⊢
  generalize cliKeyCodecSlots = nKs at hkSlots ⊢
  generalize LibsignalBinary.Proofs.Protocol.PoolAlloc4a.TRY_FROM_POOL_PHYS = nTfP at htfP ⊢
  generalize LibsignalBinary.Proofs.Protocol.PoolAlloc4a.TRY_FROM_POOL_SLOTS = nTfS at htfS ⊢
  have hmaxP : Nat.max 44100000 (15200000 + nKp) ≤ 51000000 := Nat.max_le.mpr ⟨by omega, by omega⟩
  have hmaxS : Nat.max 1404 (576 + nKs) ≤ 3000 := Nat.max_le.mpr ⟨by omega, by omega⟩
  constructor <;> omega

/-! ## 2. Top-Level Computational Disproof -/

/-- **The computational disproof**: unconditionally refutes `CliPqxdhElfCorrect`
(`BinaryRefinementRefuted`) on `Synthetic/Bug16`'s stock-linked mutant ELF. -/
theorem disproof : BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes := by
  obtain ⟨elf, hparse, hwf, hentry, hphdr, hphent, hphnum, hbrk⟩ := bug16_parse_ok
  let cmd : Cmd := .recv bug16PeerAddr
  let fs0 := initFsState (cliProcessInputs bug16Inputs)
  let oBug : Outcome := Outcome.exited 1 [] (fsView { entries := bug16DirtyEntries })
  have hpair := validAddressPair_partyAddress
  have hvA := validCliAddress_of_pair hpair .A
  have hvB := validCliAddress_of_pair hpair .B
  obtain ⟨hascii, hfit, hparse_addr⟩ := pqCmd_argv_valid_for hvA cmd (Or.inr (Or.inr rfl))
  have hargv_eq : bug16Inputs.argv = cmd.argv := rfl
  have hascii_inp : ∀ a ∈ bug16Inputs.argv, CryptoVerification.SignalSession.PrintableAsciiArg a := by
    rw [hargv_eq]; exact hascii
  have hfit_inp : CryptoVerification.SignalSession.ArgvFitsInitialStack bug16Inputs.argv := by
    rw [hargv_eq]; exact hfit
  have hdomFor := pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr bug16_stB0_in_domain
  have hdirs : ∀ d ∈ bug16Inputs.dirs, CryptoVerification.SignalSession.LoadablePath d :=
    pqInputs_dirs_loadable realPEParams bug16StB0 cmd [] (keyToBytes32 bug16Rc)
      (wirePrekey :: bug16Msg.bytes) (by simp [cmd])
  have hfiles : ∀ f ∈ bug16Inputs.files,
      LibsignalBinary.Proofs.SignalSession.Cli.Parity.LoadableFile f := by
    have hEq := pqRecvInputsFor_partyAddress realPEParams bug16StB0 (wirePrekey :: bug16Msg.bytes)
      bug16Rc
    change ∀ f ∈ (CryptoVerification.SignalSession.pqRecvInputs realPEParams bug16StB0
      (wirePrekey :: bug16Msg.bytes) bug16Rc).files, _
    rw [← hEq]
    exact pqInputsFor_files_loadable hpair hdomFor cmd (by intro _ h; cases h)
      (by simp [keyToBytes32]) (wirePrekey :: bug16Msg.bytes)
  have hcoins_ent : fs0.entries
      (Arm64.normalizePath (AtomSep.cStringOfBytes coinsPathBytes)) =
      some (.file (keyToBytes32 bug16Rc)) := by
    have hEq := pqRecvInputsFor_partyAddress realPEParams bug16StB0 (wirePrekey :: bug16Msg.bytes)
      bug16Rc
    dsimp only [fs0, bug16Inputs]
    rw [← hEq]
    exact pqInputsFor_coins_entry realPEParams hpair bug16StB0 cmd (by intro _ h; cases h)
      (keyToBytes32 bug16Rc) (wirePrekey :: bug16Msg.bytes)
  obtain ⟨pm, hpksm_parse, hpm_msg, hpm_ver, hpm_reg, hpm_opk, hpm_spk, hpm_kpk, hpm_bk, hpm_ik, _⟩ :=
    bug16_pksmParse
  obtain ⟨bobSd0, hbob_eval, hbob_sd1⟩ := bug16_bobEval_ok
  obtain ⟨sc, hsc_some, hsc_mks, hrc_nil, hppk_none, hpkp_none,
    hloc_ne, hrem_ne, hrk_ne, habk_ne, hpq_ne⟩ := bug16_bobSd_shape
  have hpi_eq := pqRecvInputsFor_partyAddress realPEParams bug16StB0 (wirePrekey :: bug16Msg.bytes) bug16Rc
  have hdvr := dirValidRead_pqInputsFor (W := realPEParams)
    (aA := partyAddress .A) (aB := partyAddress .B) (st := bug16StB0)
    (cmd := cmd) (extra := []) (coins := keyToBytes32 bug16Rc)
    (stdin := wirePrekey :: bug16Msg.bytes) hpair (by intro _ h; cases h) (by intro _ h; cases h)
  have hdg_all := dirGetOpt_pqInputsFor (W := realPEParams)
    (aA := partyAddress .A) (aB := partyAddress .B) (st := bug16StB0)
    (cmd := cmd) (extra := []) (coins := keyToBytes32 bug16Rc)
    (stdin := wirePrekey :: bug16Msg.bytes) hpair hdomFor (by intro _ h; cases h)
    (by intro _ h; cases h)
  have hspk_bd := spkFileBounded_pqInputsFor (W := realPEParams)
    (aA := partyAddress .A) (aB := partyAddress .B) (st := bug16StB0)
    (cmd := cmd) (extra := []) (coins := keyToBytes32 bug16Rc)
    (stdin := wirePrekey :: bug16Msg.bytes) hpair hdomFor (by intro _ h; cases h)
    (by intro _ h; cases h)
  have hstores_ev := storesEval_pqInputsFor (W := realPEParams)
    (aA := partyAddress .A) (aB := partyAddress .B) (st := bug16StB0)
    (cmd := cmd) (extra := []) (coins := keyToBytes32 bug16Rc)
    (stdin := wirePrekey :: bug16Msg.bytes) hpair hdomFor (by intro _ h; cases h)
    (by intro _ h; cases h)
  have hload_sess := evalLoadSession_pqInputsFor cliProtocolFullLawsFor_holds hpair hdomFor
    (cmd := cmd) (extra := []) (coins := keyToBytes32 bug16Rc)
    (stdin := wirePrekey :: bug16Msg.bytes) (by intro _ h; cases h) (by intro _ h; cases h)
  dsimp only at hdvr hdg_all hspk_bd hstores_ev hload_sess
  have hpi_eq' : LibsignalBinary.Proofs.Cli.AddressParamDefs.pqInputsFor realPEParams
      (partyAddress .A) (partyAddress .B) bug16StB0 cmd [] (keyToBytes32 bug16Rc)
      (wirePrekey :: bug16Msg.bytes) = bug16Inputs := hpi_eq
  rw [hpi_eq'] at hdvr hdg_all hspk_bd hstores_ev hload_sess
  let spkRec : CryptoVerification.RecordCodecs.SignedPreKeyRecordStructure :=
    { id := 1#32, publicKey := djbKey certPk4, privateKey := certSk4.toList,
      signature := (List.Vector.replicate 64 0#8).toList, timestamp := 0#64 }
  let kpkRec : CryptoVerification.RecordCodecs.SignedPreKeyRecordStructure :=
    { id := 1#32, publicKey := kyberKey bug09KpkPub,
      privateKey := 0x08#8 :: bug09KpkSec.toList,
      signature := (List.Vector.replicate 64 0#8).toList, timestamp := 0#64 }
  have hhw : Bug16MdpWitnessHyps b16Ops cliStoresSpqrOps bug16Entries pm
      bug16RName bug16RDev bug16LName bug16LDev [] [] [] [] []
      spkRec kpkRec bug16SpkB ⟨1#32, kyberKey bug09KpkPub⟩
      bug09KpkPub.toList bug09KpkSec.toList ⟨⟨certPk3⟩⟩ ⟨certSk3⟩
      bobSd0 bug16BobSd sc 2#32 bug16SessBs := by
    have hcb := bug16_bobSd_cloneBounded
    have hsc_bnd : LibsignalBinary.Proofs.Cli.HandshakeClone0.ProtoChainCloneBounded sc := by
      have h1 := hcb.2.2.2.1; rw [hsc_some] at h1; exact h1
    refine
      { allow_mlkem := trivial
        rn_len := by decide
        ln_len := by decide
        v_sess := hdvr.2.2.2.2.1 bug16PeerAddr hvA [] nofun
        b_sess := fun bs hget hne => by
          have h := hdg_all.2.2.2.2.1
          change LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.dirGetOpt bug16Entries
            LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.sessionsDirBytes []
            (addressTextBytes bug16RName bug16RDev) = some [] at h
          rw [h] at hget; injection hget with heq; exact False.elim (hne heq.symm)
        hload := hload_sess
        v_id_peers := hdvr.2.2.2.1 bug16PeerAddr hvA [] nofun
        peer_opt := ⟨none, hstores_ev.2.2.2.1, rfl⟩
        pm_bnd := ⟨rfl, trivial⟩
        pm_eval := rfl
        ver_ne3 := by rw [hpm_ver]; decide
        v_spk := by rw [hpm_spk]; exact hdvr.2.2.2.2.2.1 1#32 [] nofun
        b_spk := by
          rw [hpm_spk]
          exact (LibsignalBinary.Proofs.Cli.MainBridge5.ext_spkFileBounded_nil _ _ _).mpr
            (hspk_bd.1 1#32)
        spk_eval := by
          rw [hpm_spk]
          have h := hstores_ev.2.2.2.2.1 1#32
          rw [show List.lookup 1#32 bug16StB0.signed =
              some { priv := certSk4, sig := List.Vector.replicate 64 0#8, timestamp := 0#64 } from rfl] at h
          dsimp only [Option.map] at h
          change LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalGetSignedPreKey
            bug16Entries [] 1#32 = _ at h
          rw [h, keyPairOf_certSk4]; rfl
        spk_kp := by
          unfold LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.curveKeyPairDecode
          dsimp only [spkRec]
          rw [LibsignalBinary.Proofs.Cli.MainBridge5.deserialize_djbKey]
          have hl : certSk4.toList.length = 32 := List.Vector.toList_length _
          simp only [hl, ↓reduceDIte, Except.ok.injEq]
          unfold bug16SpkB
          apply congrArg (KeyPair.mk _); apply congrArg PrivateKey.mk; exact certSk4_clamped
        kp_some := hpm_kpk
        v_ot := hdvr.2.2.2.2.2.2.2.1 1#32 [] nofun
        v_lr := hdvr.2.2.2.2.2.2.2.2.1 1#32 [] nofun
        b_ot := (LibsignalBinary.Proofs.Cli.MainBridge5.ext_spkFileBounded_nil _ _ _).mpr
          (hspk_bd.2.1 1#32 [] nofun)
        b_lr := (LibsignalBinary.Proofs.Cli.MainBridge5.ext_spkFileBounded_nil _ _ _).mpr
          (hspk_bd.2.2 1#32 [] rfl)
        kpk_eval := by
          have h := hstores_ev.2.2.2.2.2.2 1#32
          rw [show bug16StB0.kyberOneTime = [] from rfl,
            show List.lookup 1#32 bug16StB0.kyberLastResort =
              some ({ pub := bug09KpkPub, sec := bug09KpkSec,
                      sig := List.Vector.replicate 64 0#8, timestamp := 0#64 }, []) from rfl] at h
          exact h
        kpk_kem := by
          dsimp only [kpkRec]
          unfold LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.kemKeyPairOpt kyberKey
          simp [List.Vector.toList_length]
        opk_none := hpm_opk
        v_id_kp := hdvr.2.1 [] nofun
        id_kp_eval := by
          have h := hstores_ev.2.1
          change LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalGetIdentityKeyPair
            bug16Entries [] =
            some (⟨(CryptoVerification.E2E.keyPairOf realPEParams.C certSk3).publicKey⟩,
              (CryptoVerification.E2E.keyPairOf realPEParams.C certSk3).privateKey) at h
          rw [h, keyPairOf_certSk3]; rfl
        dec_term := bug09KpkSec_terminates
        bob_pre := trivial
        bob_eval := by
          rw [hpm_ik, hpm_bk]
          rw [show LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.isSameAccountBool
              ⟨⟨certPk3⟩⟩ bug16LName ⟨⟨certPk1⟩⟩ bug16RName = false by decide]
          exact hbob_eval
        v_reg := hdvr.2.2.1 [] nofun
        reg_eval := hstores_ev.2.2.1
        bob_sd1_eq := by rw [hpm_reg]; exact hbob_sd1.symm
        archive_bnd := trivial
        prom_prev := rfl
        sess_ser_bnd := bug16_bobSd_serBounded
        sess_enc := rfl
        write_pre := by
          rcases bug16_commit_sess_valid with ⟨_, _, _, hlt, hnul, hval, hrel, hndir, hanc⟩
          have hlt' : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.sessionsDirBytes.length + 1 +
              (addressTextBytes bug16RName bug16RDev).length < 4096 := by
            dsimp only [LibsignalBinary.Proofs.Cli.StoresDefs.dirEffectivePath,
              LibsignalBinary.Proofs.Cli.ParseDefs.pathBytes] at hlt
            rw [show LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.sessionsDirBytes.isEmpty = false by decide] at hlt
            simp [List.length_append, List.length_cons] at hlt; omega
          exact ⟨by decide, hlt', hnul, hval, hrel, hndir, hanc⟩
        sc_some := hsc_some
        rc_nil := hrc_nil
        ppk_none := hppk_none
        pkp_none := hpkp_none
        sc_bnd := hsc_bnd
        loc_ne := hloc_ne
        loc_max := hcb.1
        rem_ne := hrem_ne
        rem_max := hcb.2.1
        rk_ne := hrk_ne
        rk_max := hcb.2.2.1
        abk_ne := habk_ne
        abk_max := hcb.2.2.2.2.2.2.2.2.1
        pq_ne := hpq_ne
        pq_max := hcb.2.2.2.2.2.2.2.2.2
        ver_nz := by rw [bug16_bobSd_ver]; decide
        ver_ne := by rw [bug16_bobSd_ver, hpm_msg]; decide }
  let hplStart := cliStartupPlacement_of_full bug16FullPlacement
  let hplFmt := cliRuntimeFmtPlacement_of_full bug16FullPlacement
  let hplMut : MutantCliStartupPlacement bug16Pl 0x241ad0#64 :=
    { startup := bug16FullPlacement.startup, mallocng := bug16FullPlacement.mallocng,
      cliAll := hplStart.cliAll, entry_eq := bug16FullPlacement.entry_eq,
      entry_ge_mmap_min := bug16FullPlacement.entry_ge_mmap_min,
      reg_frame_zero := bug16FullPlacement.reg_frame_zero,
      cxa_fin_zero := bug16FullPlacement.cxa_fin_zero,
      dereg_frame_zero := bug16FullPlacement.dereg_frame_zero,
      init_arr0 := bug16FullPlacement.init_arr0, init_arr1 := bug16FullPlacement.init_arr1,
      init_arr2 := bug16FullPlacement.init_arr2, fini_arr0 := bug16FullPlacement.fini_arr0,
      sym_errno := hplStart.sym_errno, sym_getauxval := hplStart.sym_getauxval,
      ven_getauxval_errno := hplStart.ven_getauxval_errno, sym_memset := hplStart.sym_memset }
  have hrt := LibsignalBinary.Proofs.Runtime.Top.runtime_satisfies bug16FullPlacement.runtime
  have hwire := LibsignalBinary.Proofs.Wire.Top.wire_satisfies bug16FullPlacement.wire
  have hfmt_load : bug16LoadedCtx ⊢ LibsignalBinary.Proofs.Cli.LinkExtProtocol1.CliRuntimeFmtCtx bug16Pl :=
    nonProtocol_to_cliRuntimeFmt bug16_nonProtocol_loaded_ok
  have hrun_res := cli_mutant_runsTo_of_main_gib2 (elf := elf) (i := bug16Inputs) (o := oBug)
    (finalOut := []) (finalEntries := bug16DirtyEntries) hplMut bug16TlsLayout hwf hentry hphdr
    hphent hphnum hbrk hascii_inp hfit_inp hdirs hfiles (fun _ hl => bug16_carve_static hparse hl)
    (nonProtocol_to_core bug16_nonProtocol_loaded_ok)
    (Entails.trans (nonProtocol_to_cliAll bug16_nonProtocol_loaded_ok) cliAllLoadedCtx_to_mutantStartupCli)
    bug16_writable_ok
    fun s0 hload γ lseFlag featWord _hnz => ?_
  · have hdirty_at :
        bug16DirtyEntries (Arm64.normalizePath (AtomSep.cStringOfBytes bug16SessRelBytes)) =
          some (.file bug16SessBs) := by
      simp [bug16DirtyEntries, updateFsEntries]
    exact bug16_refute_of_exit1_dirty_session hparse bug16DirtyEntries bug16SessBs
      hdirty_at hrun_res.2
  · let Q0 : Outcome → Prop := (· = oBug)
    let onExit := fun out => ∃ o, Q0 o ∧ OutcomeMatchesProcess o out
    let tp := copyTlsTp8 (bug16Pl.atomAddr builtin_tlsAtom.id)
    let m := cliMkMallocngGib2 hplStart s0.sp bug16Inputs Q0 0x200040#64 9 γ
    let mainCtx := CliMainStartupCtx m (bug16LoadedCtx ∗ emp) s0.sp bug16Inputs
      0x200040#64 0x241ad0#64 tp 9 lseFlag featWord
    let abortEnv := CliAbortEnv bug16Pl tp mutantCliBinPtTlsInitBytes
    let abortTidEnv := CliAbortTidEnv bug16Pl Q0 tp mutantCliBinPtTlsInitBytes
    have hload_proj : mainCtx ⊢ bug16LoadedCtx := by
      dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
    have hnp : mainCtx ⊢ LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv.CliNonProtocolLoaded
        bug16Pl 0x200040#64 mutantCliBinTlsVaddr mutantCliBinPhdrBytes
        mutantCliBinPtTlsInitBytes :=
      Entails.trans hload_proj bug16_nonProtocol_loaded_ok
    have hcli_ctx : mainCtx ⊢ LibsignalBinary.Proofs.LinkBase.CliAllLoadedCtx bug16Pl :=
      nonProtocol_to_cliAll hnp
    have hio_ctx : mainCtx ⊢ LibsignalBinary.Proofs.Cli.IoBase.IoLoadedCtx bug16Pl :=
      Entails.trans (cliAllLoadedCtx_to_mainCore hcli_ctx)
        (by unfold LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliMainCoreLoadedCtx; sep_cancel)
    have hrt_ctx : mainCtx ⊢ RuntimeLoadedCtx bug16Pl := nonProtocol_to_runtime hnp
    have hm_ctx : mainCtx ⊢ m.Ctx := mainCtx_to_mCtx
    have hmut_ctx := Entails.trans hload_proj bug16_mutant_atoms_ok
    have hproto : LibsignalBinary.Proofs.Cli.ExtDepsProtocol.CliExtProtocol
        onExit bug16Pl mainCtx m realCrypto.F realPqxdhPrims.K b16Ops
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
        hplStart hplFmt hrt hwire rfl bug16_nonProtocol_loaded_ok bug16_protocolCoreSubCtxs_ok
        (fun _ => hfmt_load) (fun h => False.elim h)
        (fun sretPtr slicePtr dq bs pa sa _ =>
          cli_signal_msg_try_from_of_ctx (ExtraCtx := emp) hplStart hrt hwire
            bug16_nonProtocol_loaded_ok bug16_protocolCoreSubCtxs_ok
            (protocolFullLoadedCtx_to_codecsCore bug16_protocolFull_loaded_ok)
            sretPtr slicePtr dq bs pa sa)
        (fun _ =>
          cli_pksm_try_from_of_ctx (ExtraCtx := emp) hplStart hrt hwire
            bug16_nonProtocol_loaded_ok bug16_protocolCoreSubCtxs_ok
            (protocolFullLoadedCtx_to_codecsCore bug16_protocolFull_loaded_ok))
        (fun h => False.elim h)
        (fun _ =>
          cli_set_session_state_of_ctx (ExtraCtx := emp) hplStart
            bug16_nonProtocol_loaded_ok bug16_protocolCoreSubCtxs_ok
            (protocolFullLoadedCtx_to_setSessionState bug16_protocolFull_loaded_ok))
        (fun h => False.elim h)
        (cli_handshake_keys_derive_of_ctx (ExtraCtx := emp) hplStart
          bug16_nonProtocol_loaded_ok bug16_protocolCoreSubCtxs_ok
          ((protocolFullLoadedCtx_to_ratchetPqxdh bug16_protocolFull_loaded_ok).trans
            protocolRatchetPqxdhCtx_to_handshakeKeysDerive))
        (cli_initialize_bob_session_of_ctxs (ExtraCtx := emp) (bobPre := cliProtocolOps.bobPre)
          hplStart hrt hwire {} {} bug16_nonProtocol_loaded_ok bug16_protocolCoreSubCtxs_ok
          ((protocolFullLoadedCtx_to_ratchetPqxdh bug16_protocolFull_loaded_ok).trans
            protocolRatchetPqxdhCtx_to_pqxdhAccept)
          ((protocolFullLoadedCtx_to_ratchetPqxdh bug16_protocolFull_loaded_ok).trans
            protocolRatchetPqxdhCtx_to_initBobSession)
          (protocolFullLoadedCtx_to_pqxdhCanon bug16_protocolFull_loaded_ok)
          bug16_edwardsTorsionFree_ok
          (fun pP aP sP dqP dqK u aK pa sa =>
            cli_spqr_initial_state_b2a_bounded_of_nonProtocol bug16FullPlacement hrt
              bug16Inputs Q0 s0.sp γ hnp mainCtx_to_maxLogOff hm_ctx 1572864 384
              (by decide) (by decide) pP aP sP dqP dqK u aK pa sa))
        (fun h => False.elim h)
        (cli_root_key_create_chain_of_ctx (ExtraCtx := emp) hplStart hrt hwire
          bug16_nonProtocol_loaded_ok bug16_protocolCoreSubCtxs_ok
          ((protocolFullLoadedCtx_to_ratchetPqxdh bug16_protocolFull_loaded_ok).trans
            protocolRatchetPqxdhCtx_to_rootKeyCreateChain))
        (fun h => False.elim h)
        (cli_ratchet_find_recv_ck_of_ctx (ExtraCtx := emp) hplStart hwire
          bug16_nonProtocol_loaded_ok bug16_protocolCoreSubCtxs_ok
          (protocolFullLoadedCtx_to_findRecvChain bug16_protocolFull_loaded_ok))
        (fun _ =>
          cli_ratchet_consume_mk_of_ctxs (ExtraCtx := emp)
            (consumeMkDom := cliProtocolOps.consumeMkDom)
            hplStart hrt hwire bug16TlsLayout rfl bug16_nonProtocol_loaded_ok
            bug16_protocolCoreSubCtxs_ok
            (protocolFullLoadedCtx_to_findRecvChain bug16_protocolFull_loaded_ok)
            ((protocolFullLoadedCtx_to_ratchetPqxdh bug16_protocolFull_loaded_ok).trans
              protocolRatchetPqxdhCtx_to_consumeMk)
            bug16_ratchetPanicLoc_ok)
        (fun pP aP sP dqP dqK params ePre pa sa =>
          cli_spqr_initial_state_of_nonProtocol bug16FullPlacement hrt
            bug16Inputs Q0 s0.sp γ hnp mainCtx_to_maxLogOff hm_ctx
            pP aP sP dqP dqK params ePre pa sa)
        (fun _ _ _ _ _ _ _ _ _ =>
          abiCallOk_of_pre_false fun _ =>
            (sepConj_elim_left _ _).trans
              (pure_elim fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hterm, _, _⟩ =>
                pure_intro hterm))
        (fun h => False.elim h)
    have hpExt : LibsignalBinary.Proofs.Cli.ParseDefs.CliParseExtDeps onExit bug16Pl mainCtx m :=
      { runtime := hrt, runtimeCtx := hrt_ctx, mallocCtx := hm_ctx
        wire := cli_protocolExtWire_of_nonProtocol (ExtraCtx := emp) hplStart hrt hwire
          bug16_nonProtocol_loaded_ok bug16_protocolCoreSubCtxs_ok.core
        decode_varint_slow_ok := cli_decode_varint_slow_of_nonProtocol (ExtraCtx := emp)
          hplStart hrt hwire bug16_nonProtocol_loaded_ok bug16_protocolCoreSubCtxs_ok.core
        kem_pub_key_len_ok := cli_kem_pub_key_len_of_nonProtocol (ExtraCtx := emp)
          hplStart hrt hwire bug16_nonProtocol_loaded_ok bug16_protocolCoreSubCtxs_ok.core
        service_id_parse_ok := cli_service_id_parse_of_nonProtocol (ExtraCtx := emp)
          hplStart hrt hwire bug16_nonProtocol_loaded_ok bug16_protocolCoreSubCtxs_ok.core
        read_file_missing_ok := fun sr pp df dp ent pb =>
          LibsignalBinary.Proofs.Cli.Io.read_file_missing_sym_ok sr pp df dp ent pb
            hplStart.cliAll.io hio_ctx
        read_file_existing_ok := fun sr pp df dp ent pb ct pa sa =>
          LibsignalBinary.Proofs.Cli.Io.read_file_existing_sym_ok m sr pp df dp ent pb ct pa sa
            hplStart.cliAll.io hio_ctx hm_ctx }
    have hsExt : CliStoresExtDeps onExit bug16Pl mainCtx m cliStoresSpqrOps.sessDec
        cliStoresSpqrOps.sessEnc cliStoresSpqrOps.sessDeserBounded cliStoresSpqrOps.sessSerBounded
        cliSessCodecPhys cliSessCodecSlots cliKeyCodecPhys cliKeyCodecSlots :=
      { runtime := hrt, runtimeCtx := hrt_ctx, mallocCtx := hm_ctx
        read_file_missing_ok := hpExt.read_file_missing_ok
        read_file_existing_ok := hpExt.read_file_existing_ok
        identity_key_decode_ok := cli_identity_key_decode_of_nonProtocol (ExtraCtx := emp)
          hplStart bug16_protocolCoreSubCtxs_ok.core
        public_key_eq_ok := cli_public_key_eq_of_nonProtocol (ExtraCtx := emp)
          hplStart hwire bug16_nonProtocol_loaded_ok bug16_protocolCoreSubCtxs_ok.core
        public_key_serialize_ok := cli_public_key_serialize_of_nonProtocol (ExtraCtx := emp)
          hplStart hrt bug16_nonProtocol_loaded_ok bug16_protocolCoreSubCtxs_ok.core
        identity_key_pair_try_from_ok := cli_identity_key_pair_try_from_of_nonProtocol
          (ExtraCtx := emp) hplStart hrt hwire bug16_nonProtocol_loaded_ok
          bug16_protocolCoreSubCtxs_ok
        session_record_deserialize_ok := cli_session_record_deserialize_of_nonProtocol
          (ExtraCtx := emp) hplStart hrt hwire bug16_nonProtocol_loaded_ok
          bug16_protocolCoreSubCtxs_ok
        session_record_serialize_ok := cli_session_record_serialize_of_nonProtocol
          (ExtraCtx := emp) hplStart hrt hwire bug16_nonProtocol_loaded_ok
          bug16_protocolCoreSubCtxs_ok
          (protocolFullLoadedCtx_to_sessionSerialize bug16_protocolFull_loaded_ok)
        pre_key_record_deserialize_ok := cli_pre_key_record_deserialize_of_nonProtocol
          (ExtraCtx := emp) hplStart hrt hwire bug16_nonProtocol_loaded_ok
          bug16_protocolCoreSubCtxs_ok }
    have hintra := cliStoresIntraDeps_mk_with_put (allowDirPut := False)
      hplStart.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx) hsExt
      (fun s dP nP dqD dqN d n pa sa =>
        LibsignalBinary.Proofs.Cli.Parse.path_stores_ok m s dP nP dqD dqN d n pa sa
          hplStart.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx) hrt_ctx hm_ctx)
      (fun s sP dq bs pa sa hne =>
        decode_kyber_pre_key_ok m hplStart.cliAll.parse (cliAllLoadedCtx_to_parse hcli_ctx)
          hpExt s sP dq bs pa sa hne)
      (fun h => False.elim h) (fun h => False.elim h)
    have hstores := LibsignalBinary.Proofs.Cli.Stores.cliStoresContracts_of_intra
      (sops := cliStoresSpqrOps) hplStart.cliAll.stores bug16FullPlacement.cliStoresSyms
      (cliAllLoadedCtx_to_stores hcli_ctx) hsExt hintra (storesPollStack_le m)
      (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
      (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
    have hleaf := cliMainRunLeafDeps_mk
      hplStart.cliAll.parse (cliAllLoadedCtx_to_parse hcli_ctx) hpExt
      hplStart.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx) hsExt
      fun s dP nP dqD dqN d n pa sa =>
        LibsignalBinary.Proofs.Cli.Parse.path_stores_ok m s dP nP dqD dqN d n pa sa
          hplStart.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx) hrt_ctx hm_ctx
    have hvt := stores_trait_vtables_of_mainCore_ctx (cliAllLoadedCtx_to_mainCore hcli_ctx)
    have hvt_store : mainCtx ⊢
        LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.DynFutureVtableLoaded bug16Pl
          storeSessionFutVtAtom bug16StoreSessionPollAtom 32 := by
      have hclean := Entails.trans (cliAllLoadedCtx_to_stores hcli_ctx)
        (store_session_vtable_loaded bug16Pl)
      unfold LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.DynFutureVtableLoaded at hclean ⊢
      rw [show bug16Pl.atomAddr bug16StoreSessionPollAtom.id =
        bug16Pl.atomAddr storeSessionPollAtom.id by decide]
      exact hclean
    have hmut_dirPut : mainCtx ⊢ CodeAtomLoaded bug16DirPutStringAtom bug16Pl :=
      Entails.trans hmut_ctx (by sep_cancel)
    have hmut_ssPoll : mainCtx ⊢ CodeAtomLoaded bug16StoreSessionPollAtom bug16Pl :=
      Entails.trans hmut_ctx (by sep_cancel)
    have hmut_mdp : mainCtx ⊢ CodeAtomLoaded BugInjection.Proofs.Computational.Bug16.DecryptPrekey0.bug16MdpClosureAtom bug16Pl :=
      Entails.trans hmut_ctx (by sep_cancel)
    have hmut_dec : mainCtx ⊢ CodeAtomLoaded bug16DecryptPrekeyAtom bug16Pl :=
      Entails.trans hmut_ctx (by sep_cancel)
    have hbug16_poll_ss :
        ∀ sr fp sp pp ap rp dqD dqA dqR e dBs nm dv pr cu ser pa sa,
          AbiCallOk onExit (bug16Pl.atomAddr bug16StoreSessionPollAtom.id) mainCtx
            (bug16StoreSessionPollSpec m cliStoresSpqrOps.sessEnc cliStoresSpqrOps.sessSerBounded
              sr fp sp pp ap rp dqD dqA dqR e dBs nm dv pr cu ser pa sa
              cliStoresSpqrOps.sessPollPhys cliStoresSpqrOps.sessPollSlots) := by
      intro sr fp sp pp ap rp dqD dqA dqR e dBs nm dv pr cu ser pa sa
      have hbase := bug16_store_session_poll_ok m
        (sessEnc := cliStoresSpqrOps.sessEnc) (sessSerBounded := cliStoresSpqrOps.sessSerBounded)
        (codecPhys := cliSessCodecPhys) (codecSlots := cliSessCodecSlots)
        sr fp sp pp ap rp dqD dqA dqR e dBs nm dv pr cu ser pa sa
        hmut_ssPoll (hplStart.cliAll.hrm.no_veneers _ _) (hplStart.cliAll.hrm.no_veneers _ _)
        (hplStart.cliAll.hrm.no_veneers _ _)
        (fun srP pa' sa' =>
          (by decide :
            bug16Pl.atomAddr CryptoVerification.BugInjection.MutantAtoms.rNvNtCs1I412x8Eqqt_13libsignal_cli6stores12address_textAtomId =
            bug16Pl.atomAddr LibsignalBinary.Generated.Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6stores12address_textAtom.id) ▸
          address_text_stores_ok m hplStart.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx)
            hrt_ctx hm_ctx srP ap dqA nm dv pa' sa')
        (fun srP pa' sa' => hsExt.session_record_serialize_ok srP rp dqR pr cu pa' sa')
        (fun kP vP pa' sa' =>
          bug16_dir_put_string_empty_ok m sp pp kP vP dqD e dBs
            (LibsignalBinary.Proofs.Cli.ParseDefs.addressTextBytes nm dv) ser
            pa' sa' hmut_dirPut
            (hplStart.cliAll.hrm.no_veneers _ _) (hplStart.cliAll.hrm.no_veneers _ _)
            (hplStart.cliAll.hrm.no_veneers _ _) (hplStart.cliAll.hrm.no_veneers _ _)
            (fun sP nP p1 s1 =>
              (by decide :
                bug16Pl.atomAddr CryptoVerification.BugInjection.MutantAtoms.rNvNtCs1I412x8Eqqt_13libsignal_cli6stores4pathAtomId =
                bug16Pl.atomAddr LibsignalBinary.Generated.Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6stores4pathAtom.id) ▸
              LibsignalBinary.Proofs.Cli.StoresDirPath.stores_path_4096_ok m sP pp nP dqD .full
                dBs (LibsignalBinary.Proofs.Cli.ParseDefs.addressTextBytes nm dv) p1 s1 hplStart.cliAll.stores
                (cliAllLoadedCtx_to_stores hcli_ctx) hrt_ctx hm_ctx)
            (fun pP bP =>
              LibsignalBinary.Proofs.Cli.Io.write_file_ok_sym_ok pP bP .full .full e
                (LibsignalBinary.Proofs.Cli.ParseDefs.pathBytes dBs
                  (LibsignalBinary.Proofs.Cli.ParseDefs.addressTextBytes nm dv)) ser
                hplStart.cliAll.io hio_ctx)
            (fun ptr req p1 s1 =>
              dealloc_no_refund_in_runtime_ctx m ptr req p1 s1 hplStart.cliAll.storesDrop hrt_ctx hm_ctx)
            (fun selfP oldP p1 s1 =>
              hplStart.cliAll.stores.sym_grow_one_dir_entry.symm ▸
              LibsignalBinary.Proofs.Cli.Parse.grow_one_dir_entry_fresh_ok m selfP oldP p1 s1
                hplStart.cliAll.parse (cliAllLoadedCtx_to_parse hcli_ctx) hrt_ctx hm_ctx))
      have hp_le : bug16StoreSessionPhys cliSessCodecPhys ≤
          bug16StoreSessionPhys cliStoresSpqrOps.sessPollPhys := by
        dsimp only [bug16StoreSessionPhys, cliStoresSpqrOps,
          LibsignalBinary.Proofs.Cli.MainDeps.concreteStoresSpqrOps,
          LibsignalBinary.Proofs.Cli.Stores1.storesSessPollPhys]; omega
      have hs_le : bug16StoreSessionSlots cliSessCodecSlots ≤
          bug16StoreSessionSlots cliStoresSpqrOps.sessPollSlots := by
        dsimp only [bug16StoreSessionSlots, cliStoresSpqrOps,
          LibsignalBinary.Proofs.Cli.MainDeps.concreteStoresSpqrOps,
          LibsignalBinary.Proofs.Cli.Stores1.storesSessPollSlots]; omega
      refine AbiCallOk.conseq
        (spec := bug16StoreSessionPollSpec m cliStoresSpqrOps.sessEnc cliStoresSpqrOps.sessSerBounded
          sr fp sp pp ap rp dqD dqA dqR e dBs nm dv pr cu ser pa sa cliSessCodecPhys cliSessCodecSlots)
        (Nat.le_refl _) (fun _ => ?_) (fun _ _ => ?_) hbase
      · dsimp only [bug16StoreSessionPollSpec]
        exact pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ =>
          pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6, h7, h8, by omega, by omega⟩ Entails.rfl
      · dsimp only [bug16StoreSessionPollSpec]
        refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (sepConj_mono_right _ (sepConj_mono_right _
              (m.Heap_mono (by omega) (by omega)))))))))
    have hmdp : Bug16MdpDeps bug16Pl mainCtx m realCrypto.F realPqxdhPrims.K b16Ops
        cliStoresSpqrOps (CliAbortPre abortTidEnv) :=
      { no_veneers := hplStart.cliAll.hrm.no_veneers
        mdp_code := hmut_mdp
        dec_code := hmut_dec
        max_log_off := mainCtx_to_maxLogOff
        cst16_20_ro := Entails.trans hmut_ctx (by sep_cancel)
        cst16_30_ro := Entails.trans hmut_ctx (by sep_cancel)
        lanon_89_ro := Entails.trans hmut_ctx (by sep_cancel)
        cst16_40_ro := Entails.trans hmut_ctx (by sep_cancel)
        lanon_20_ro := Entails.trans hmut_ctx (by sep_cancel)
        vt_sess_load := Entails.trans hvt (by unfold LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.StoresTraitVtablesLoaded; exact pure_sepConj_elim_left fun _ => by sep_cancel)
        vt_sess_store := Entails.trans hvt (by unfold LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.StoresTraitVtablesLoaded; exact pure_sepConj_elim_left fun _ => by sep_cancel)
        vt_id_kp := Entails.trans hvt (by unfold LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.StoresTraitVtablesLoaded; exact pure_sepConj_elim_left fun _ => by sep_cancel)
        vt_id_reg := Entails.trans hvt (by unfold LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.StoresTraitVtablesLoaded; exact pure_sepConj_elim_left fun _ => by sep_cancel)
        vt_id_trusted := Entails.trans hvt (by unfold LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.StoresTraitVtablesLoaded; exact pure_sepConj_elim_left fun _ => by sep_cancel)
        vt_spk_get := Entails.trans hvt (by unfold LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.StoresTraitVtablesLoaded; exact pure_sepConj_elim_left fun _ => by sep_cancel)
        vt_kpk_get := Entails.trans hvt (by unfold LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.StoresTraitVtablesLoaded; exact pure_sepConj_elim_left fun _ => by sep_cancel)
        vt_load_session := hstores.vt_load_session
        vt_is_trusted_id := hstores.vt_is_trusted_id
        vt_get_spk := hstores.vt_get_spk
        vt_get_kpk := hstores.vt_get_kpk
        vt_get_id_kp := hstores.vt_get_id_kp
        vt_get_local_reg := hstores.vt_get_local_reg
        vt_store_session := hvt_store
        noop_drop_ok := hstores.fut_drop_noop_ok
        load_session_ok := hstores.load_session_ok
        poll_load_session_ok := hstores.poll_load_session_ok
        is_trusted_id_ok := hstores.is_trusted_id_ok
        poll_is_trusted_id_ok := hstores.poll_is_trusted_id_ok
        get_spk_ok := hstores.get_spk_ok
        poll_get_spk_ok := hstores.poll_get_spk_ok
        get_kpk_ok := hstores.get_kpk_ok
        poll_get_kpk_ok := hstores.poll_get_kpk_ok
        get_id_kp_ok := hstores.get_id_kp_ok
        poll_get_id_kp_ok := hstores.poll_get_id_kp_ok
        get_local_reg_ok := hstores.get_local_reg_ok
        poll_get_local_reg_ok := hstores.poll_get_local_reg_ok
        store_session_ok := hstores.store_session_ok
        bug16_poll_store_session_ok := hbug16_poll_ss
        memcpy_uninit_ok := fun dq bs =>
          cli_memcpy_uninit_of_nonProtocol bug16FullPlacement hnp dq bs
        no_alloc_shim_ok :=
          rust_no_alloc_shim_in_runtime_ctx hplStart.cliAll.hrm.runtime hrt_ctx
        alloc_ok := fun pa sa =>
          rust_alloc_in_runtime_ctx m pa sa hplStart.cliAll.hrm.runtime hrt_ctx hm_ctx
        dealloc_ok := fun ptr req pa sa =>
          dealloc_no_refund_in_runtime_ctx m ptr req pa sa hplStart.cliAll.storesDrop hrt_ctx hm_ctx
        drop_ppi_noop_ok := fun selfPtr dq st =>
          b16_drop_ppi_noop_ok selfPtr dq st (Entails.trans hmut_ctx (by sep_cancel))
        try_dec_closure_ok :=
          b16_try_dec_closure_ok (Entails.trans hmut_ctx (by sep_cancel)) mainCtx_to_maxLogOff
        chain_clone_ok := fun sr src dq ch pa sa =>
          b16_chain_clone_ok bug16FullPlacement.mallocng _ _ _ _ _ _ γ
            (LibsignalBinary.Proofs.Cli.MainExecStartup.cliShaHwStorageInv bug16Pl)
            hplStart.cliAll.hrm.runtime hplStart.cliAll.hrm.no_veneers
            (Entails.trans hmut_ctx (by sep_cancel)) hrt_ctx hm_ctx
            (fun dq' bs => cli_memcpy_uninit_of_nonProtocol bug16FullPlacement hnp dq' bs)
            sr src dq ch pa sa
        drop_ss_ok := fun p sd pa sa =>
          b16_drop_ss_ok m hplStart.cliAll.hrm.runtime hplStart.cliAll.hrm.no_veneers
            (Entails.trans hmut_ctx (by sep_cancel)) (Entails.trans hmut_ctx (by sep_cancel))
            hrt_ctx hm_ctx (by decide) p sd pa sa
        drop_spe_ok := fun p pa sa =>
          b16_drop_spe_ok m hplStart.cliAll.hrm.no_veneers
            (Entails.trans hmut_ctx (by sep_cancel)) (Entails.trans hmut_ctx (by sep_cancel))
            (fun ptr req pa' sa' =>
              dealloc_no_refund_in_runtime_ctx m ptr req pa' sa' hplStart.cliAll.storesDrop
                hrt_ctx hm_ctx)
            p pa sa
        hp := hproto }
    have hmain_deps : MainCalleeDeps onExit bug16Pl mainCtx m
        (fun _ _ _ _ _ => False) (fun _ _ _ _ _ => .err) (fun _ => 0) (fun _ => 0)
        (bug16CliRunStack m b16Ops cliStoresSpqrOps) (CliAbortRunEnv abortTidEnv) :=
      { placement := hplStart.cliAll, loadedCtx := hcli_ctx
        mainCode := Entails.trans (nonProtocol_to_core hnp)
          (by unfold LibsignalBinary.Proofs.LinkBase.LibsignalCliCoreLoaded
                LibsignalBinary.Proofs.Cli.Base.CliLoadedCtx; sep_cancel)
        runtime := hrt, runtimeCtx := hrt_ctx, mallocCtx := hm_ctx
        address_ok := hleaf.cli_address_ok
        run_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
          abiCallOk_of_pre_false fun _ => by
            dsimp only [cliRunSpec]
            exact (sepConj_elim_left _ _).trans (pure_elim fun
              ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hdom, _, _⟩ =>
                pure_intro hdom) }
    have hpksm_ok := hproto.pksm_try_from_ok trivial
    have hcst8_ro : mainCtx ⊢ ptsTo (bug16Pl.atomAddr LibsignalBinary.Generated.Cli.cst8Atom.id)
        .discarded sessionsDirBytes :=
      (Entails.trans (cliAllLoadedCtx_to_stores hcli_ctx)
        (by unfold LibsignalBinary.Proofs.Cli.StoresSpecs.CliStoresLoadedCtx
              LibsignalBinary.Proofs.Cli.StoresSpecs.CliStoresDataCtxPart1; sep_cancel)).trans
        ((LibsignalBinary.Proofs.Cli.StoresSessionPreKey2.rodata_dir_ptsTo
          LibsignalBinary.Generated.Cli.cst8Atom bug16Pl sessionsDirBytes).trans (by sep_cancel))
    have haddr_get :
        LibsignalBinary.Proofs.Cli.StoresDefs.dirGetOpt bug16Entries [] []
          LibsignalBinary.Proofs.Cli.MainRunDefs.addressFileBytes =
          some (bytesOfString (partyAddress .B).text) := hdg_all.1
    have haddr_utf :
        LibsignalBinary.Proofs.Runtime.Defs.utf8Validate (bytesOfString (partyAddress .B).text) =
          none := by
      have hres := hstores_ev.1
      unfold LibsignalBinary.Proofs.Cli.MainRunDefs.resolveOwnAddress? at hres
      rw [show (initFsState (cliProcessInputs bug16Inputs)).entries = bug16Entries from rfl,
        haddr_get] at hres
      dsimp only at hres
      cases hu : LibsignalBinary.Proofs.Runtime.Defs.utf8Validate
          (bytesOfString (partyAddress .B).text) with
      | none => rfl
      | some _ => rw [hu] at hres; simp at hres
    have haddr_parse :
        parseCliAddress uuidTryParse (bytesOfString (partyAddress .B).text) =
          some (bug16LName, bug16LDev) :=
      LibsignalBinary.Proofs.Cli.MainBridge2.parseCliAddress_validCliAddress hvB
    let pairs := transparentArgvPairs (cliInputs0 bug16Inputs)
    have hmain_call := bug16_cli_exec_main_recv_err_ok m b16Ops cliStoresSpqrOps
      hmain_deps hmdp hleaf hpksm_ok (by decide) hcst8_ro (by decide)
      (execveArgvPtr s0.sp) bug16PeerAddr.text pairs bug16Entries (keyToBytes32 bug16Rc)
      bug16Msg.bytes [] bug16RName bug16RDev bug16LName bug16LDev
      (bytesOfString (partyAddress .B).text) pm spkRec kpkRec bug16SpkB
      ⟨1#32, kyberKey bug09KpkPub⟩ bug09KpkPub.toList bug09KpkSec.toList ⟨⟨certPk3⟩⟩ ⟨certSk3⟩
      bobSd0 bug16BobSd sc 2#32 bug16SessBs (2 ^ 30) 130800
      (hdvr.1 [] nofun) haddr_get haddr_utf haddr_parse hpksm_parse hhw
    refine ⟨bug16MainRecvSpec m b16Ops cliStoresSpqrOps (execveArgvPtr s0.sp)
        bug16PeerAddr.text pairs bug16Entries (keyToBytes32 bug16Rc) bug16Msg.bytes []
        bug16RName bug16RDev bug16BobSd sc bug16SessBs (2 ^ 30) 130800,
      false, emp,
      bug16MainRecvSpec_frameX30 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _,
      ?_, hmain_call, ?_, ?_⟩
    · dsimp only [bug16MainRecvSpec]
      unfold mainStackNeed bug16CliRunStack bug16MdpClosureStack
        BugInjection.Proofs.Computational.Bug16.StoreSession.bug16StoreSessionStackNeed
      have hms : m.mallocStackNeed = 4880 := rfl
      have hrs : m.reallocStackNeed = 4960 := rfl
      have hfs : m.freeStackNeed = 1680 := rfl
      rw [hms, hrs, hfs]
      dsimp only [b16Ops, LibsignalBinary.Proofs.Cli.LinkExtProtocol.cliProtocolOpsWith,
        cliProtocolOps, cliStoresSpqrOps,
        LibsignalBinary.Proofs.Cli.MainDeps.concreteStoresSpqrOps]
      change _ ≤ 6283264; decide
    · intro rb_in hx0 hx1
      obtain ⟨_, hsp_eq, _, _⟩ := cli_loadState_sp_and_cap hbrk hascii_inp hfit_inp hload
      have htail_bnd : (execveArgvPtr s0.sp + 8#64).toNat + 8 * pairs.length ≤ 2 ^ 64 := by
        rw [hsp_eq]; exact transparent_argvPtr_tail_bound (cliInputs0_valid hascii_inp hfit_inp)
      let v : LibsignalBinary.Proofs.Cli.MainExecParse7.ValidCliArgv := .recv bug16PeerAddr.text
      have hplen : pairs.length = v.rawArgs.length := by
        dsimp only [pairs]
        rw [transparentArgvPairs_cliInputs0_length bug16Inputs, hargv_eq]; rfl
      have hpbs : ∀ k (hk : k < pairs.length) (_ : k < v.rawArgs.length),
          pairs[k].2 = bytesOfString v.rawArgs[k] := fun k hk hk' => by
        dsimp only [pairs] at hk ⊢
        exact (transparentArgvPairs_cliInputs0_snd bug16Inputs k hk).trans
          (congrArg bytesOfString (list_getElem_congr hargv_eq k
            (transparentArgvPairs_cliInputs0_length bug16Inputs ▸ hk) hk'))
      have hsc_rk : sc.senderRatchetKey.length = 33 := by
        have h : bug16BobSd.senderChain = some sc := hsc_some
        cases h; decide
      have hsc_sk : sc.senderRatchetKeyPrivate.length = 32 := by
        have h : bug16BobSd.senderChain = some sc := hsc_some
        cases h; exact List.Vector.toList_length _
      have hsc_ck : ∃ ck, sc.chainKey = some ck ∧ ck.key.length = 32 := by
        have h : bug16BobSd.senderChain = some sc := hsc_some
        cases h
        exact ⟨_, rfl, by simp [LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoChainKeyData.ofChainKey, keyToBytes32]⟩
      obtain ⟨hpa_ok, hsa_ok⟩ := bug16_main_budgets_le bug16BobSd sc bug16_bobSd_bounded hsc_rk hsc_sk hsc_ck hsc_mks
      have hcoins_cap : (keyToBytes32 bug16Rc).length ≤ FILE_CAP := by
        simp [keyToBytes32, FILE_CAP]
      have hstdin_cap : (3#8 :: bug16Msg.bytes).length ≤ LibsignalBinary.Proofs.Cli.IoDefs.STDIN_CAP := by
        have h := bug16_stdin_le
        change (3#8 :: bug16Msg.bytes).length ≤ 1048576 at h
        unfold LibsignalBinary.Proofs.Cli.IoDefs.STDIN_CAP; omega
      rw [sepConj_emp]
      dsimp only [bug16MainRecvSpec, CliMainSpatialPre, VaGranularity.initSupply]
      refine pure_sepConj_intro_left
        ⟨hx0, hx1, hplen, hpbs, hascii, hfit, htail_bnd, hcoins_ent, hparse_addr,
          hcoins_cap, hstdin_cap, hpa_ok, hsa_ok⟩ ?_
      refine Entails.trans (by sep_cancel : _ ⊢
        LibsignalBinary.Proofs.Cli.MainExecParse1.CliArgvCstrsOwn (execveArgvPtr s0.sp + 8#64) pairs ∗
          LibsignalBinary.Proofs.Cli.Coins.CoinsGlobalsOwn bug16Pl 1#64 0 ∗
          AtomSep.stdinStream (3#8 :: bug16Msg.bytes) ∗
          LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures.AesHwStorageInv bug16Pl ∗
          LibsignalBinary.Proofs.Spqr.Spec.SpqrWritableInit bug16Pl ∗ AtomSep.fdCredit 1 ∗
          fsEntries .full bug16Entries ∗ stdoutStream [] ∗ m.Heap (2 ^ 30) 130800) ?_
      sep_rw [LibsignalBinary.Proofs.Spqr.Gf16Accel.spqrOnceStorageInv_of_init bug16Pl]
      dsimp only [CliHwStorageInv]; sep_cancel
    · intro _ rb_out _ _ _
      have herr_stream : abortEnv ⊢ stderrStream [] := by
        dsimp only [abortEnv, CliAbortEnv]; sep_cancel
      dsimp only [bug16MainRecvSpec]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [sepExists_sepConj_left]; refine sepExists_elim fun pa' => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun sa' => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun cPtr => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun stdinRem => ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ herr_stream)) ?_
      have hdirty_eq :
          bug16WriteEntries bug16Entries sessionsDirBytes (addressTextBytes bug16RName bug16RDev)
            bug16SessBs = bug16DirtyEntries := rfl
      rw [hdirty_eq]
      refine Entails.trans (by sep_cancel : _ ⊢
        ⌜2 ^ 30 - bug16MainPhys b16Ops cliStoresSpqrOps bug16BobSd sc ≤ pa' ∧
          130800 - bug16MainSlots b16Ops cliStoresSpqrOps bug16BobSd sc ≤ sa' ∧
          rb_out.x0 = 1#64⌝ ∗
        (stdoutStream [] ∗ stderrStream [] ∗ fsEntries .full bug16DirtyEntries)) ?_
      exact pure_sepConj_elim_left fun ⟨_, _, hr0⟩ => by
        refine Entails.trans ?_ (sepExists_intro _ 1)
        exact pure_sepConj_intro_left ⟨by decide, hr0, rfl⟩ Entails.rfl

-- Name-resolution check: `disproof` has the fully qualified target type.
example : BugInjection.Computational.BinaryRefinementRefuted
    CryptoVerification.BugInjection.mutantCliElfBytes := disproof

#print axioms disproof

end BugInjection.Mutants.Synthetic.Bug16.DisproofComputational
