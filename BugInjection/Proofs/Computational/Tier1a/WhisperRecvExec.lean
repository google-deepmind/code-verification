/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import LibsignalBinary.Proofs.LinkBase
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Wire.Spec
public import LibsignalBinary.Proofs.Protocol.Placement
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx
public import LibsignalBinary.Proofs.Protocol.DefsLayout
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
public import LibsignalBinary.Proofs.Protocol.SessionClone1
public import LibsignalBinary.Proofs.Protocol.SessionEncode1
public import LibsignalBinary.Proofs.Protocol.SessionRecord1
public import LibsignalBinary.Proofs.Protocol.PoolAlloc2
public import LibsignalBinary.Proofs.Protocol.PoolAlloc3a
public import LibsignalBinary.Proofs.Cli.Coins
public import LibsignalBinary.Proofs.Cli.HrmSpecs
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr
public import LibsignalBinary.Proofs.Cli.RatchetDefs
public import LibsignalBinary.Proofs.Cli.Stores1
public import LibsignalBinary.Proofs.Cli.MainRunDefs
public import LibsignalBinary.Proofs.Cli.MainExecDefs
public import LibsignalBinary.Proofs.Cli.MainExecStartup1
public import LibsignalBinary.Proofs.Cli.MainExecStartup2
public import LibsignalBinary.Proofs.Cli.MainExecStartup
public import LibsignalBinary.Proofs.Cli.MainDeps
public import LibsignalBinary.Proofs.Cli.MainBridge8
public import LibsignalBinary.Proofs.Cli.LinkBudgets
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol1
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv
public import BugInjection.Proofs.Computational.Tier1b.MutantStartup
public import BugInjection.Proofs.Computational.Tier1a.SingleCallExec
public import BugInjection.Proofs.Computational.Tier1a.SpqrRecvNoDecaps
public import BugInjection.Proofs.Computational.Tier1a.PrekeyRecvExec
public import BugInjection.Proofs.Computational.Tier1a.PrekeyRecvDom
public import BugInjection.Proofs.Computational.Tier1a.Bug20Clone
public import BugInjection.Proofs.Computational.Tier1a.Bug20ConsumeMk
public import BugInjection.Proofs.Computational.Tier1a.RecvMutPure
public import BugInjection.Proofs.Computational.Tier1a.Witnesses
import LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight
import LibsignalBinary.Proofs.Protocol.PoolAlloc1
import LibsignalBinary.Proofs.Protocol.PoolAlloc2a
import LibsignalBinary.Proofs.Protocol.PoolAlloc3
import LibsignalBinary.Proofs.Protocol.PoolAlloc5a
import LibsignalBinary.Proofs.Protocol.DoubleRatchet1a
import LibsignalBinary.Proofs.Protocol.TripleRatchet4
import LibsignalBinary.Proofs.Protocol.TripleRatchet10a
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.CodecsCoreCtx
import LibsignalBinary.Proofs.Cli.Io
import LibsignalBinary.Proofs.Cli.Parse
import LibsignalBinary.Proofs.Cli.Stores
import LibsignalBinary.Proofs.Cli.RatchetDecrypt1
import LibsignalBinary.Proofs.Cli.RatchetTryDecrypt
import LibsignalBinary.Proofs.Cli.RatchetDecrypt
import LibsignalBinary.Proofs.Cli.MainRun
import LibsignalBinary.Proofs.Cli.MainBridge1
import LibsignalBinary.Proofs.Cli.MainBridge2
import LibsignalBinary.Proofs.Cli.MainBridge3
import LibsignalBinary.Proofs.Cli.MainBridge5
import LibsignalBinary.Proofs.Cli.AddressParamDefs
import LibsignalBinary.Proofs.Cli.LinkExtSpqrPool
import LibsignalBinary.Proofs.Cli.LinkPureLaws
import BugInjection.Proofs.Computational.Tier1a.Bug22ConsumeMk
import BugInjection.Proofs.Computational.Tier1a.FastPEParams
import BugInjection.Proofs.Computational.Tier1a.FsEquiv

/-!
# Zero-Excuse Live-ELF Whisper Receive Driver for `Natural/Bug20` (`WhisperRecvExec`)

Image-free (`0` `GeneratedLean.BugInjectionMutant*`, `0` `Symbolic.*`, `0`
`SampleNttExcuseCtx`) whole-process `.gib2` Whisper (`wireWhisper`) `recv`
execution driver serving `Natural/Bug20` (`skipped-message-key-find-without-remove`):
1. `bug20_chain_clone_amortized_ok`: instantiates `Bug20Clone.bug20_chain_clone_unified_ok`
   on `CodecCloneHeap64` (`chainStack := 352`) for `cli_session_record_serialize_of_chain`.
2. `cli_recv_stores_spqr_of_chain`: `CliExtStoresSpqr` + `CliMainRunLeafDeps`
   using `ProtocolSessionSerializeCoreCtx` + custom `protoChainCloneAtom` (`352` B).
3. `cli_mutant_recv_whisper_runsTo`: whole-process `.gib2` Whisper `recv` driver
   wiring `RatchetDecrypt.ratchet_decrypt_signal_of_try_ok` +
   `RatchetTryDecrypt.ratchet_try_decrypt_with_state_ok` + `RatchetSmallPool`.
4. `cliExtProtocol_recv_bug20`: zero-excuse `CliExtProtocol` wiring
   `Bug20ConsumeMk.bug20_consume_message_key_lt_head_ok` + `Bug20Clone.bug20_mk_clone_ok`
   + `SpqrRecvNoDecaps` (with vacuous `initialize_bob_session`).
5. `bug20_whisper_bridge`: certifies `cliExecPre`, `cliExecEval`, and session
   divergence on `bobStSkipped + cleanMsg20_0.inner` for
   `Witnesses.refute_bobStSkipped_session_ne`.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 400000

namespace BugInjection.Proofs.Computational.Tier1a.WhisperRecvExec

open Arm64
open Arm64.Process (
  ElfImage ProcessOutcome STACK_BASE_MIN bytesOfString initFsState
)
open AtomSep (
  AbiCallOk CodeAtomLoaded Dfrac Entails GName MachineRegs Reaches
  SepPersistent SepProp emp fsEntries memPool pure_elim pure_intro
  pure_sepConj_elim_left pure_sepConj_intro_left sepConj_elim_left
  sepConj_elim_right sepConj_mono_left sepExists_elim sepExists_intro
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (MuslRustTlsPhdrLayout builtin_tlsAtom)
open VerifiedLibraries.MuslRust.Pure (copyTlsTp8)
open VerifiedLibraries.Mallocng (MallocngBlock MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost
)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (
  ChainKey IdentityKey MessageKeyGenerator MessageType PublicKey RatchetState
  ReceiverChain ShaCompress SignalMessage
)
open CryptoVerification.E2E (encodeRecordUnderExtras wireWhisper)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem recv recvKeyToSalt? spqrDeps spqrHkdfWith spqrV1
)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open CryptoVerification.SignalSession (
  Cmd Inputs Outcome OutcomeMatchesProcess PqParty PqxdhPartyInSpecDomain
  cliProcessInputs cliRun encodeDir filesOf fsView partyAddress pqRecvInputs
  realCrypto realPEParams realPqxdhPrims sessionFile stdinCapBytes
)
open LibsignalBinary.Proofs.LinkBase (
  CliAllLoadedCtx CliStoresTraitSymPlacement LibsignalCliFullPlacement
  LibsignalCliStaticWritable cliAllLoadedCtx_to_mainCore
  cliAllLoadedCtx_to_parse cliAllLoadedCtx_to_stores
)
open LibsignalBinary.Proofs.Runtime.Spec (
  RuntimeLoadedCtx RuntimeSatisfiesModule
)
open LibsignalBinary.Proofs.Wire.Spec (WireLoadedCtx WireSatisfiesModule)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolCodecsCtx)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (protocolCodecsCtx_to_core)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolFindRecvChainCtx ProtocolHandshakeKeysDeriveCtx ProtocolMkgGenCtx
  ProtocolRootKeyCreateChainCtx ProtocolSessionSerializeCoreCtx
  ProtocolSetSessionStateCtx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  ProtoChainData ProtoSessionData
)
open LibsignalBinary.Proofs.Protocol.SessionClone1 (
  chainCost mkCost mkSliceCost optCkCost protoChainCloneAtom
  protoChainCloneCostSpec vecMkCost vecU8Cost
)
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (sessEnc)
open LibsignalBinary.Proofs.Protocol.PoolAlloc1 (amortizedAllocPhys)
open LibsignalBinary.Proofs.Protocol.PoolAlloc2a (amortizedAllocSlots64)
open LibsignalBinary.Proofs.Protocol.PoolAlloc2 (
  CodecCloneHeap64 rust_alloc_amortized64_cloneHeap_in_runtime_ctx
  rust_alloc_std64_cloneHeap_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc3a (
  amortizedMkClonePhys amortizedMkCloneSlots64 amortizedMkSliceClonePhys
  amortizedMkSliceCloneSlots64 amortizedProtoChainClonePhys
  amortizedProtoChainCloneSlots64 amortizedVecClonePhys
  amortizedVecCloneSlots64 amortizedVecMkClonePhys amortizedVecMkCloneSlots64
)
open LibsignalBinary.Proofs.Protocol.TripleRatchet10a (
  protoReceiverChainDecode? trExtract
)
open LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight (
  TopStateTight topStateTight_length_le topStateTight_recv
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliHrmLoadedCtx CliMainCoreLoadedCtx CliRatchetDecryptLoadedCtx
  CliTryDecryptCodeCtx cliHrmLoadedCtx_to_ratchetDecrypt
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  StoresState addressTextBytes
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (
  CliExtProtocol CliProtocolModelOps
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (
  applyTrProto evalMkgGenerateKeys ratchetConsumeMessageKeySpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (
  CliExtStoresSpqr CliStoresSpqrOps
)
open LibsignalBinary.Proofs.Cli.HrmSpecs (CliHrmModelOps)
open LibsignalBinary.Proofs.Cli.RatchetDefs (
  ratchetDecSignalDom ratchetDecSignalEval ratchetPhys ratchetSlots
)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt1 (
  RatchetSmallPool ratchetSmallPool_of_ratchetDecrypt
  ratchetSmallPool_withFrame
)
open LibsignalBinary.Proofs.Cli.Stores1 (cliMainRunLeafDeps_mk)
open LibsignalBinary.Proofs.Cli.MainRunDefs (
  addressFileBytes cliRunDom cliRunEval cliRunPhys cliRunSlots
  resolveOwnAddress?
)
open LibsignalBinary.Proofs.Cli.MainExecDefs (mainValidPhys mainValidSlots)
open LibsignalBinary.Proofs.Cli.MainExecStartup2 (
  CliAbortPre CliAbortRunEnv CliAbortTidEnv CliMainStartupCtx
  cliAbortRunEnv_with_fsEntries
)
open LibsignalBinary.Proofs.Cli.MainExecStartup (
  cliMkMallocngGib2 cliMkMallocngGib2Raw cliShaHwStorageInv
)
open LibsignalBinary.Proofs.Cli.MainDeps (
  hrmStackMax hrmStack_bounds storesPollStack_le
)
open LibsignalBinary.Proofs.Cli.MainBridge1 (commitStoresValid_and_fsView)
open LibsignalBinary.Proofs.Cli.MainBridge2 (
  flatTwoTierFiles_pqInputsFor validCliAddress_of_pair
)
open LibsignalBinary.Proofs.Cli.MainBridge3 (
  RcsSeedInv SessionDataParts chainsOk_of_ratEvalDhRatchetStep
  chainsOk_of_rcsSeedInv dirValidRead_pqInputsFor reachPqFor_session_clone_bounds
  sessionDataBounded_of_parts sessionDataParts_reachPqFor
)
open LibsignalBinary.Proofs.Cli.MainBridge5 (
  evalLoadSession_pqInputsFor signalMessage_tryFrom_bounds storesEval_pqInputsFor
)
open LibsignalBinary.Proofs.Cli.MainBridge8 (
  bundleFlat_nil cliExecEval cliExecPre cliExec_valid_of_run defaultHrmModelOps
  mainValidPhys_default_le mainValidSlots_default_le nil_dirs_bundle
  pqCmd_argv_valid_for pqInputsFor_coins_entry pqInputsFor_files_loadable
  pqInputs_dirs_loadable sessDeserBounded_pqInputsFor
)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  PqxdhPartyInSpecDomainFor addrOfParty pqInputsFor pqRecvInputsFor
  pqxdhPartyInSpecDomainFor_partyAddress_iff validAddressPair_partyAddress
)
open LibsignalBinary.Proofs.Cli.LinkBudgets (
  cliKeyCodecPhys cliKeyCodecSlots cliOtrMaxPhys cliOtrMaxSlots cliProtocolOps
  cliSessCodecPhys cliSessCodecSlots cliStoresSpqrOps cli_otr_phys_le
  cli_otr_slots_le cli_phys_gib2_le cli_slots_gib2_le cli_stack_main_le
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (
  CliRuntimeFmtCtx CliRuntimeFmtPlacement
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (
  ProtocolCoreSubCtxs cliExtProtocol_of_ratchetCore cliProtocolOpsWith
  cli_decode_varint_slow_of_nonProtocol cli_handshake_keys_derive_of_ctx
  cli_identity_key_decode_of_nonProtocol
  cli_identity_key_pair_try_from_of_nonProtocol
  cli_kem_pub_key_len_of_nonProtocol cli_mkg_generate_keys_of_ctx
  cli_pksm_try_from_of_ctx cli_pre_key_record_deserialize_of_nonProtocol
  cli_protocol_addr_fmt_of_nonProtocol cli_public_key_eq_of_nonProtocol
  cli_public_key_serialize_of_nonProtocol cli_ratchet_find_recv_ck_of_ctx
  cli_root_key_create_chain_of_ctx cli_service_id_parse_of_nonProtocol
  cli_session_record_deserialize_of_nonProtocol
  cli_session_record_serialize_of_chain cli_set_session_state_of_ctx
  cli_signal_msg_try_from_of_ctx cli_signal_msg_verify_mac_of_ctx
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  CliNonProtocolLoaded cliStartupPlacement_of_full
  cli_memcpy_uninit_of_nonProtocol nonProtocol_to_core
  nonProtocol_to_protocolExtRo nonProtocol_to_runtime nonProtocol_to_wire
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrPool (
  cli_spqr_initial_state_of_nonProtocol
)
open LibsignalBinary.Proofs.Cli.LinkPureLaws (cliProtocolFullLawsFor_holds)
open BugInjection.Proofs.Computational.Tier1b.MutantStartup (
  cliAllLoadedCtx_to_mutantStartupCli
)
open BugInjection.Proofs.Computational.Tier1a.SingleCallExec (
  cli_mutant_single_call_runsTo_gib2 mutantStartupPlacement_of_startup
  vacuous_decrypt_prekey_ok vacuous_encrypt_ok vacuous_initiate_ok
)
open BugInjection.Proofs.Computational.Tier1a.SpqrRecvNoDecaps (
  SpqrRecvNoHdrDom cli_spqr_recv_noHdr_pool_of_nonProtocol
  spqr_recv_noHdr_not_panic
)
open BugInjection.Proofs.Computational.Tier1a.PrekeyRecvExec (
  recvMutStoresSpqrOps spqrRecvNoHdrDomBool spqrRecvNoHdrDom_of_bool_true
  vacuous_otr_encrypt_coins_ok
)
open BugInjection.Proofs.Computational.Tier1a.PrekeyRecvDom (
  cliRecvProtocolExtSupp spqrRecvNoHdrDom_of_bobSd
)
open BugInjection.Proofs.Computational.Tier1a.Bug20MkCloneDecomp (
  bug20MkCloneAtom
)
open BugInjection.Proofs.Computational.Tier1a.Bug20ChainCloneDecomp (
  bug20ChainCloneAtom bug20MkCloneRefId
)
open BugInjection.Proofs.Computational.Tier1a.Bug20Clone (
  bug20_chain_clone_unified_ok bug20_mk_clone_ok bug20_mk_clone_unified_ok
)
open BugInjection.Proofs.Computational.Tier1a.Bug20ConsumeMkDecomp (
  bug20ConsumeMkAtom
)
open BugInjection.Proofs.Computational.Tier1a.Bug20ConsumeMk (
  bug20ConsumeMkEval bug20_consume_message_key_lt_head_ok
)
open BugInjection.Proofs.Computational.Tier1a.FastPEParams (partyAddrsAB)
open BugInjection.Proofs.Computational.Tier1a.RecvMutPure (
  abSendAddrs_eq_partyAddrsAB aliceAddrDev aliceAddrName aliceIk0 bobAddrDev
  bobAddrName bobIk0 bobSkippedSd0 bug20ConsumeMk_seed_len_lt
  bug20SessBytesFast bug20SessBytesFast_isSome bug20SessBytesFast_ne_clean
  cleanBobWhisperSessBytesFast cleanSm20_0 cleanSm20_0_eq
  createChainEvalFast_eq evalIsSelfSend_false_of_iks evalTryDecryptRatchetFast
  evalTryDecryptRatchetFast_eq
)
open BugInjection.Proofs.Computational.Tier1a.Witnesses (
  bobSkippedTriple bobStSkipped bobStSkipped_inSpecDomain cleanBobWhisperPair
  cleanMsg20_0 clean_bobStSkipped_whisper_eq recvCoins1b
)

/-! ## 1. Amortized `Bug20` `Chain::clone` on `CodecCloneHeap64` (`352` B) -/

private theorem b20_vecU8Cost_amPhys (bs : List (BitVec 8)) :
    vecU8Cost amortizedAllocPhys bs = amortizedVecClonePhys bs := by
  by_cases h0 : bs.length = 0 <;>
    simp [vecU8Cost, amortizedVecClonePhys, amortizedAllocPhys, h0]

private theorem b20_vecU8Cost_amSlots64 (bs : List (BitVec 8)) :
    vecU8Cost amortizedAllocSlots64 bs = amortizedVecCloneSlots64 bs := by
  by_cases h0 : bs.length = 0 <;>
    simp [vecU8Cost, amortizedVecCloneSlots64, amortizedAllocSlots64, h0]

private theorem b20_vecU8Cost_std64 (bs : List (BitVec 8)) :
    vecU8Cost (fun n => 64 * mallocSlotsCost n) bs =
      64 * LibsignalBinary.Proofs.Protocol.SessionClone0.vecU8CloneSlotsCost bs := by
  by_cases h0 : bs.length = 0 <;>
    simp [vecU8Cost, LibsignalBinary.Proofs.Protocol.SessionClone0.vecU8CloneSlotsCost, h0]

private theorem b20_mkSliceCost_amPhys :
    ∀ mks, mkSliceCost amortizedAllocPhys mks = amortizedMkSliceClonePhys mks
  | [] => rfl
  | mk :: mks => by
    simp only [mkSliceCost, amortizedMkSliceClonePhys, mkCost,
      amortizedMkClonePhys, b20_vecU8Cost_amPhys, b20_mkSliceCost_amPhys mks]

private theorem b20_mkSliceCost_amSlots64 :
    ∀ mks, mkSliceCost amortizedAllocSlots64 mks =
      amortizedMkSliceCloneSlots64 mks
  | [] => rfl
  | mk :: mks => by
    simp only [mkSliceCost, amortizedMkSliceCloneSlots64, mkCost,
      amortizedMkCloneSlots64, b20_vecU8Cost_amSlots64,
      b20_mkSliceCost_amSlots64 mks]

private theorem b20_chainCost_amPhys (ch : ProtoChainData) :
    chainCost mallocPhysCost amortizedAllocPhys ch =
      amortizedProtoChainClonePhys ch := by
  dsimp only [chainCost, amortizedProtoChainClonePhys, vecMkCost,
    amortizedVecMkClonePhys, optCkCost,
    LibsignalBinary.Proofs.Protocol.SessionClone0.optChainKeyClonePhysCost]
  cases ch.chainKey <;>
    simp [vecU8Cost,
      LibsignalBinary.Proofs.Protocol.SessionClone0.vecU8ClonePhysCost,
      b20_mkSliceCost_amPhys]

private theorem b20_chainCost_amSlots64 (ch : ProtoChainData) :
    chainCost (fun n => 64 * mallocSlotsCost n) amortizedAllocSlots64 ch =
      amortizedProtoChainCloneSlots64 ch := by
  dsimp only [chainCost, amortizedProtoChainCloneSlots64, vecMkCost,
    amortizedVecMkCloneSlots64, optCkCost,
    LibsignalBinary.Proofs.Protocol.SessionClone0.optChainKeyCloneSlotsCost]
  cases ch.chainKey <;>
    simp [b20_vecU8Cost_std64, b20_mkSliceCost_amSlots64]

/-- Instantiates `Bug20Clone.bug20_chain_clone_unified_ok` on `CodecCloneHeap64`
(`chainStack := 352`), matching `LinkExtProtocol.cli_session_record_serialize_of_chain`. -/
theorem bug20_chain_clone_amortized_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (hrt : RuntimeSatisfiesModule pl)
    (i : Inputs) (P : Outcome → Prop) (γ : GName)
    (lseFlag : BitVec 8) (featWord : BitVec 64)
    (hload : LoadedCtx ⊢
      CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hchainCode : LoadedCtx ⊢ CodeAtomLoaded bug20ChainCloneAtom pl)
    (hmkCode : LoadedCtx ⊢ CodeAtomLoaded bug20MkCloneAtom pl)
    (hsymChain : pl.atomAddr protoChainCloneAtom.id =
      pl.atomAddr bug20ChainCloneAtom.id)
    (hsymMk : pl.atomAddr bug20MkCloneRefId = pl.atomAddr bug20MkCloneAtom.id)
    (hnoVenChain : ∀ off, pl.veneerAt bug20ChainCloneAtom.id off = none)
    (hnoVenMk : ∀ off, pl.veneerAt bug20MkCloneAtom.id off = none)
    (dq : Dfrac) (pa5 sa5 : Nat) (sret src : BitVec 64)
    (ch : ProtoChainData) (paC saC : Nat) :
    let hpl := cliStartupPlacement_of_full hfull
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mRaw := cliMkMallocngGib2Raw hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ emp) sp0 i phdrAddr
      entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.atomAddr protoChainCloneAtom.id) mainCtx
      (protoChainCloneCostSpec (CodecCloneHeap64 γ pl pa5 sa5) mRaw.Block
        mRaw.Block amortizedProtoChainClonePhys
        amortizedProtoChainCloneSlots64 sret src dq ch paC saC
        mRaw.mallocStackNeed 352) := by
  intro hpl onExit m mRaw mainCtx
  have hload_proj : mainCtx ⊢ LoadedCtx := by
    dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
  have hnp_ctx := Entails.trans hload_proj hload
  have hrt_ctx : mainCtx ⊢ RuntimeLoadedCtx pl := nonProtocol_to_runtime hnp_ctx
  have hmRaw_ctx : mainCtx ⊢ mRaw.Ctx := by
    dsimp only [mainCtx, CliMainStartupCtx, m, cliMkMallocngGib2, mRaw,
      LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a.mallocngWithFrame]
    sep_cancel
  have halloc_am := fun pa sa =>
    rust_alloc_amortized64_cloneHeap_in_runtime_ctx (onExit := onExit)
      hpl.full.mallocng _ _ _ _ _ _ γ hpl.full.runtime hrt_ctx hmRaw_ctx
      pa5 sa5 pa sa
  have halloc_std := fun pa sa =>
    rust_alloc_std64_cloneHeap_in_runtime_ctx (onExit := onExit)
      hpl.full.mallocng _ _ _ _ _ _ γ hpl.full.runtime hrt_ctx hmRaw_ctx
      pa5 sa5 pa sa
  have hshim := hrt.rust_no_alloc_shim_ok (onExit := onExit) hrt_ctx
  have hmc := cli_memcpy_uninit_of_nonProtocol (onExit := onExit) hfull hnp_ctx
  have hch := bug20_chain_clone_unified_ok (CodecCloneHeap64 γ pl pa5 sa5)
    (MallocngBlock γ) (MallocngBlock γ) 4880 mallocPhysCost
    (fun n => 64 * mallocSlotsCost n) amortizedAllocPhys amortizedAllocSlots64
    sret src dq ch paC saC (Entails.trans hload_proj hchainCode) hnoVenChain
    halloc_std hshim (fun bs => hmc dq bs)
    (fun sretP srcP mk pa sa => by
      rw [hsymMk]
      exact bug20_mk_clone_unified_ok (CodecCloneHeap64 γ pl pa5 sa5)
        (MallocngBlock γ) (MallocngBlock γ) 4880 amortizedAllocPhys
        amortizedAllocSlots64 sretP srcP dq mk pa sa
        (Entails.trans hload_proj hmkCode) hnoVenMk halloc_am hshim hmc)
  rw [hsymChain]
  have heq : protoChainCloneCostSpec (CodecCloneHeap64 γ pl pa5 sa5)
      (MallocngBlock γ) (MallocngBlock γ)
      (chainCost mallocPhysCost amortizedAllocPhys)
      (chainCost (fun n => 64 * mallocSlotsCost n) amortizedAllocSlots64)
      sret src dq ch paC saC 4880 352 =
      protoChainCloneCostSpec (CodecCloneHeap64 γ pl pa5 sa5) mRaw.Block
        mRaw.Block amortizedProtoChainClonePhys
        amortizedProtoChainCloneSlots64 sret src dq ch paC saC
        mRaw.mallocStackNeed 352 := by
    dsimp only [protoChainCloneCostSpec]
    rw [b20_chainCost_amPhys, b20_chainCost_amSlots64]
    rfl
  exact heq ▸ hch

/-! ## 2. Custom-`Chain::clone` Receive Stores/SPQR & Whisper `.gib2` Driver -/

/-- Builds `CliExtStoresSpqr` + `CliMainRunLeafDeps` for Whisper receive using
`ProtocolSessionSerializeCoreCtx` and a custom `protoChainCloneAtom` contract
(`chainStack := 352`). -/
theorem cli_recv_stores_spqr_of_chain {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (hplFmt : CliRuntimeFmtPlacement pl) (hsyms : CliStoresTraitSymPlacement pl)
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (inp : Inputs) (Q : Outcome → Prop) (sp0 tp : BitVec 64) (γ : GName)
    (lseFlag : BitVec 8) (featWord : BitVec 64)
    (hloaded_np : LoadedCtx ⊢
      CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hloaded_dirPut : LoadedCtx ⊢
      LibsignalBinary.Proofs.Cli.StoresSpecs.CliStoresDirPutCtx pl)
    (hloaded_prot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hloaded_serCore : LoadedCtx ⊢ ProtocolSessionSerializeCoreCtx pl)
    (hloaded_fmt : LoadedCtx ⊢ CliRuntimeFmtCtx pl)
    (hchain : ∀ (dq : Dfrac) (pa5 sa5 : Nat) (sret src : BitVec 64)
        (ch : ProtoChainData) (paC saC : Nat),
      let hpl := cliStartupPlacement_of_full hfull
      let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
      let m := cliMkMallocngGib2 hpl sp0 inp Q phdrAddr phnum γ
      let mRaw := cliMkMallocngGib2Raw hpl sp0 inp Q phdrAddr phnum γ
      let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ emp) sp0 inp phdrAddr
        entryAddr tp phnum lseFlag featWord
      AbiCallOk onExit (pl.atomAddr protoChainCloneAtom.id) mainCtx
        (protoChainCloneCostSpec (CodecCloneHeap64 γ pl pa5 sa5) mRaw.Block
          mRaw.Block amortizedProtoChainClonePhys
          amortizedProtoChainCloneSlots64 sret src dq ch paC saC
          mRaw.mallocStackNeed 352))
    (pops : CliProtocolModelOps) (abortPre : SepProp)
    (hexc_f : ¬ pops.allowSampleNttExcuse)
    (hspqr_term : pops.spqrRecvTerminates = SpqrRecvNoHdrDom)
    (hp_phys : pops.callPhys = cliProtocolOps.callPhys := by rfl)
    (hp_slots : pops.callSlots = cliProtocolOps.callSlots := by rfl)
    (hp_stk : pops.callStack = cliProtocolOps.callStack := by rfl) :
    let hplStart := cliStartupPlacement_of_full hfull
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hplStart sp0 inp Q phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ emp) sp0 inp phdrAddr
      entryAddr tp phnum lseFlag featWord
    CliExtStoresSpqr onExit pl mainCtx m realCrypto.F realPqxdhPrims.K pops
      recvMutStoresSpqrOps abortPre ∧
    LibsignalBinary.Proofs.Cli.MainRunDefs.CliMainRunLeafDeps onExit pl
      mainCtx m := by
  intro hplStart onExit m mainCtx
  have hload_proj : mainCtx ⊢ LoadedCtx := by
    dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
  have hnp_ctx := Entails.trans hload_proj hloaded_np
  have hcli_ctx : mainCtx ⊢ CliAllLoadedCtx pl :=
    Entails.trans hnp_ctx (by unfold CliNonProtocolLoaded; sep_cancel)
  have hrt_ctx : mainCtx ⊢ RuntimeLoadedCtx pl := nonProtocol_to_runtime hnp_ctx
  have hw_ctx : mainCtx ⊢ WireLoadedCtx pl := nonProtocol_to_wire hnp_ctx
  have hm_ctx : mainCtx ⊢ m.Ctx := by
    dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
  have hioCtx : mainCtx ⊢ LibsignalBinary.Proofs.Cli.IoBase.IoLoadedCtx pl :=
    Entails.trans (cliAllLoadedCtx_to_mainCore hcli_ctx)
      (by unfold CliMainCoreLoadedCtx; sep_cancel)
  have hpExt : LibsignalBinary.Proofs.Cli.ParseDefs.CliParseExtDeps onExit
      pl mainCtx m :=
    { runtime := hrt, runtimeCtx := hrt_ctx, mallocCtx := hm_ctx
      wire := LibsignalBinary.Proofs.Cli.LinkExtProtocol.cli_protocolExtWire_of_nonProtocol
        hplStart hrt hwire hloaded_np hloaded_prot.core
      decode_varint_slow_ok := cli_decode_varint_slow_of_nonProtocol
        hplStart hrt hwire hloaded_np hloaded_prot.core
      kem_pub_key_len_ok := cli_kem_pub_key_len_of_nonProtocol hplStart hrt
        hwire hloaded_np hloaded_prot.core
      service_id_parse_ok := cli_service_id_parse_of_nonProtocol hplStart
        hrt hwire hloaded_np hloaded_prot.core
      read_file_missing_ok := fun sr pp df dp ent pb =>
        LibsignalBinary.Proofs.Cli.Io.read_file_missing_sym_ok sr pp df dp
          ent pb hplStart.cliAll.io hioCtx
      read_file_existing_ok := fun sr pp df dp ent pb ct pa sa =>
        LibsignalBinary.Proofs.Cli.Io.read_file_existing_sym_ok m sr pp df
          dp ent pb ct pa sa hplStart.cliAll.io hioCtx hm_ctx }
  have hsExt : LibsignalBinary.Proofs.Cli.StoresSpecs.CliStoresExtDeps
      onExit pl mainCtx m recvMutStoresSpqrOps.sessDec
      recvMutStoresSpqrOps.sessEnc recvMutStoresSpqrOps.sessDeserBounded
      recvMutStoresSpqrOps.sessSerBounded cliSessCodecPhys cliSessCodecSlots
      cliKeyCodecPhys cliKeyCodecSlots :=
    { runtime := hrt, runtimeCtx := hrt_ctx, mallocCtx := hm_ctx
      read_file_missing_ok := hpExt.read_file_missing_ok
      read_file_existing_ok := hpExt.read_file_existing_ok
      identity_key_decode_ok := cli_identity_key_decode_of_nonProtocol
        hplStart hloaded_prot.core
      public_key_eq_ok := cli_public_key_eq_of_nonProtocol hplStart hwire
        hloaded_np hloaded_prot.core
      public_key_serialize_ok := cli_public_key_serialize_of_nonProtocol
        hplStart hrt hloaded_np hloaded_prot.core
      identity_key_pair_try_from_ok :=
        cli_identity_key_pair_try_from_of_nonProtocol hplStart hrt hwire
          hloaded_np hloaded_prot
      session_record_deserialize_ok :=
        cli_session_record_deserialize_of_nonProtocol hplStart hrt hwire
          hloaded_np hloaded_prot
      session_record_serialize_ok := fun sr recP dq prev curr pa sa =>
        cli_session_record_serialize_of_chain (chainStack := 352) hplStart
          hrt hwire hloaded_np hloaded_prot hloaded_serCore sr recP dq prev
          curr pa sa (hchain dq)
      pre_key_record_deserialize_ok :=
        cli_pre_key_record_deserialize_of_nonProtocol hplStart hrt hwire
          hloaded_np hloaded_prot }
  have hintra := LibsignalBinary.Proofs.Cli.Stores1.cliStoresIntraDeps_mk
    hplStart.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx)
    (Entails.trans hload_proj hloaded_dirPut) hsExt
    (fun s dP nP dqD dqN d n pa sa =>
      LibsignalBinary.Proofs.Cli.Parse.path_stores_ok m s dP nP dqD dqN d n
        pa sa hplStart.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx)
        hrt_ctx hm_ctx)
    (fun s sP dq bs pa sa hne =>
      LibsignalBinary.Proofs.Cli.Stores1.decode_kyber_pre_key_ok m
        hplStart.cliAll.parse (cliAllLoadedCtx_to_parse hcli_ctx) hpExt
        s sP dq bs pa sa hne)
  have hstores := LibsignalBinary.Proofs.Cli.Stores.cliStoresContracts_of_intra
    hplStart.cliAll.stores hsyms (cliAllLoadedCtx_to_stores hcli_ctx) hsExt
    hintra (storesPollStack_le m)
    (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
    (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
    (Nat.le_refl _) (Nat.le_refl _)
  have hleaf := cliMainRunLeafDeps_mk
    hplStart.cliAll.parse (cliAllLoadedCtx_to_parse hcli_ctx) hpExt
    hplStart.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx) hsExt
    fun s dP nP dqD dqN d n pa sa =>
      LibsignalBinary.Proofs.Cli.Parse.path_stores_ok m s dP nP dqD dqN d n
        pa sa hplStart.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx)
        hrt_ctx hm_ctx
  refine ⟨?_, hleaf⟩
  exact
    { runtime := hrt, runtimeCtx := hrt_ctx, wire := hwire, wireCtx := hw_ctx
      decode_varint_slow_ok := hpExt.decode_varint_slow_ok
      protocol_addr_fmt_ok := by
        rw [hp_phys, hp_slots, hp_stk]
        exact cli_protocol_addr_fmt_of_nonProtocol hplStart
          hplFmt hrt hloaded_np hloaded_fmt hloaded_prot.fmtPrimary
      fut_drop_noop_ok := hstores.fut_drop_noop_ok
      vt_load_session := hstores.vt_load_session
      vt_store_session := hstores.vt_store_session
      vt_get_id_kp := hstores.vt_get_id_kp
      vt_get_local_reg := hstores.vt_get_local_reg
      vt_save_identity := hstores.vt_save_identity
      vt_is_trusted_id := hstores.vt_is_trusted_id
      vt_get_identity := hstores.vt_get_identity
      vt_get_spk := hstores.vt_get_spk
      vt_get_opk := hstores.vt_get_opk
      vt_remove_opk := hstores.vt_remove_opk
      vt_get_kpk := hstores.vt_get_kpk
      vt_mark_kpk := hstores.vt_mark_kpk
      load_session_ok := hstores.load_session_ok
      store_session_ok := hstores.store_session_ok
      get_id_kp_ok := hstores.get_id_kp_ok
      get_local_reg_ok := hstores.get_local_reg_ok
      save_identity_ok := hstores.save_identity_ok
      is_trusted_id_ok := hstores.is_trusted_id_ok
      get_identity_ok := hstores.get_identity_ok
      get_spk_ok := hstores.get_spk_ok
      get_opk_ok := hstores.get_opk_ok
      remove_opk_ok := hstores.remove_opk_ok
      get_kpk_ok := hstores.get_kpk_ok
      mark_kpk_ok := hstores.mark_kpk_ok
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
      otr_encrypt_coins_ok := fun sr sfp ptp lap rap np dqp dqt otr pt ao
          sa_opt tape pa sa _ =>
        vacuous_otr_encrypt_coins_ok m recvMutStoresSpqrOps (fun _ h => h)
          sr sfp ptp lap rap np dqp dqt otr pt ao sa_opt tape pa sa
      otr_encrypt_coins_stuck := fun hf => False.elim (hexc_f hf)
      otr_encrypt_coins_panic := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          _ _ _ _ _ _ _ _ _ _ _ _ hval => False.elim hval
      spqr_recv_panic := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          _ _ _ hpan hterm =>
        False.elim (spqr_recv_noHdr_not_panic (hspqr_term ▸ hterm) hpan) }

/-- `CliHrmModelOps` with only `decSignalDom`/`decSignalEval` active (other 3
arms vacuously `False`), preserving identical numeric `.gib2` budgets to
`defaultHrmModelOps`. -/
noncomputable def recvWhisperOnlyHrmOps (pops : CliProtocolModelOps)
    (sops : CliStoresSpqrOps) (hrmStack : Nat) : CliHrmModelOps where
  initDom := fun _ _ _ _ _ _ _ _ _ _ => False
  initEval := fun _ _ _ _ _ _ _ _ _ _ => .err
  decPrekeyDom := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => False
  decPrekeyEval := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => .err
  encDom := fun _ _ _ _ _ _ _ _ _ _ => False
  encEval := fun _ _ _ _ _ _ _ _ _ _ => .err
  decSignalDom := ratchetDecSignalDom realCrypto.F realPqxdhPrims.K pops sops
  decSignalEval := ratchetDecSignalEval realCrypto.F realPqxdhPrims.K pops sops
  initPhys := LibsignalBinary.Proofs.Cli.HandshakeInitiate0.handshakeInitPhys
    pops sops
  initSlots := LibsignalBinary.Proofs.Cli.HandshakeInitiate0.handshakeInitSlots
    pops sops
  hrmPhys := fun n =>
    Nat.max
      (LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0.handshakeDecPrekeyPhys
        pops sops n)
      (ratchetPhys pops sops n)
  hrmSlots := fun n =>
    Nat.max
      (LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0.handshakeDecPrekeySlots
        pops sops n)
      (ratchetSlots pops sops n)
  hrmStack := hrmStack

/-- Zero-excuse whole-process `.gib2` Whisper (`wireWhisper`) `recv` execution
driver with custom `protoChainCloneAtom` (`352` B) and clean `CliHrmLoadedCtx` /
`CliTryDecryptCodeCtx` (serving `Natural/Bug20`). -/
theorem cli_mutant_recv_whisper_runsTo {elf : ElfImage} {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum tlsIdx : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx WritableInit : SepProp} [SepPersistent LoadedCtx]
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (hplFmt : CliRuntimeFmtPlacement pl) (hsyms : CliStoresTraitSymPlacement pl)
    (hndef_mc : pl.undefWeak "memcpy" = false := by decide)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes
      tdataBytes)
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hwf : elf.WellFormed = true) (hentry : elf.entry = entryAddr)
    (hphdr : elf.phdrVaddr = phdrAddr) (hphent : elf.phent = 56)
    (hphnum : elf.phnum = phnum) (hbrk : elf.brkStart.toNat ≤ STACK_BASE_MIN)
    (st : PqParty) (hparty : st.party = .B)
    (hdom : PqxdhPartyInSpecDomain realPEParams st)
    (body : List (BitVec 8)) (rc : BitVec 256)
    (_hcap : (wireWhisper :: body).length ≤ stdinCapBytes)
    (pops : CliProtocolModelOps)
    (hexc_f : ¬ pops.allowSampleNttExcuse)
    (hspqr_term : pops.spqrRecvTerminates = SpqrRecvNoHdrDom)
    (hevict : pops.dhRatchetEvict = true := by rfl)
    (hcommit : pops.commitSpqrState = true := by rfl)
    (hp_phys : pops.callPhys = cliProtocolOps.callPhys := by rfl)
    (hp_slots : pops.callSlots = cliProtocolOps.callSlots := by rfl)
    (hp_stk : pops.callStack = cliProtocolOps.callStack := by rfl)
    (hp_cmP : pops.consumeMkPhys = cliProtocolOps.consumeMkPhys := by rfl)
    (hp_cmS : pops.consumeMkSlots = cliProtocolOps.consumeMkSlots := by rfl)
    (hp_srP : pops.spqrRecvPhys = cliProtocolOps.spqrRecvPhys := by rfl)
    (hp_srS : pops.spqrRecvSlots = cliProtocolOps.spqrRecvSlots := by rfl)
    (hp_tfP : pops.tryFromPhys = cliProtocolOps.tryFromPhys := by rfl)
    (hp_tfS : pops.tryFromSlots = cliProtocolOps.tryFromSlots := by rfl)
    (hpre :
      let inp := pqRecvInputs realPEParams st (wireWhisper :: body) rc
      let fs0 := initFsState (cliProcessInputs inp)
      let hops := recvWhisperOnlyHrmOps pops recvMutStoresSpqrOps
        (hrmStackMax pops recvMutStoresSpqrOps)
      cliExecPre (cliRunDom hops) (cliRunEval hops) (.recv (partyAddress .A))
        fs0.entries (keyToBytes32 rc) (wireWhisper :: body))
    (hcarve : ∀ s0 : State,
      elf.loadState (cliProcessInputs
        (pqRecvInputs realPEParams st (wireWhisper :: body) rc)) = .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (LoadedCtx ∗ WritableInit))
    (hloaded_np : LoadedCtx ⊢
      CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hloaded_dirPut : LoadedCtx ⊢
      LibsignalBinary.Proofs.Cli.StoresSpecs.CliStoresDirPutCtx pl)
    (hloaded_hrm : LoadedCtx ⊢ CliHrmLoadedCtx pl)
    (hloaded_try : LoadedCtx ⊢ CliTryDecryptCodeCtx pl)
    (hloaded_prot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hloaded_serCore : LoadedCtx ⊢ ProtocolSessionSerializeCoreCtx pl)
    (hloaded_fmt : LoadedCtx ⊢ CliRuntimeFmtCtx pl)
    (hwritable : WritableInit ⊢ LibsignalCliStaticWritable pl)
    (hchain_cb :
      let inp := pqRecvInputs realPEParams st (wireWhisper :: body) rc
      let fs0 := initFsState (cliProcessInputs inp)
      let hops := recvWhisperOnlyHrmOps pops recvMutStoresSpqrOps
        (hrmStackMax pops recvMutStoresSpqrOps)
      let o := cliExecEval (cliRunEval hops) (.recv (partyAddress .A))
        fs0 (keyToBytes32 rc) (wireWhisper :: body)
      ∀ (s0 : State) (_hload : elf.loadState (cliProcessInputs inp) = .ok s0)
        (γ : GName) (lseFlag : BitVec 8) (featWord : BitVec 64)
        (_hnz : featWord ≠ 0#64) (dq : Dfrac) (pa5 sa5 : Nat)
        (sret src : BitVec 64) (ch : ProtoChainData) (paC saC : Nat),
        let hpl := cliStartupPlacement_of_full hfull
        let onExit := fun out => ∃ o', o' = o ∧ OutcomeMatchesProcess o' out
        let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
        let m := cliMkMallocngGib2 hpl s0.sp inp (· = o) phdrAddr phnum γ
        let mRaw := cliMkMallocngGib2Raw hpl s0.sp inp (· = o) phdrAddr phnum γ
        let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ emp) s0.sp inp phdrAddr
          entryAddr tp phnum lseFlag featWord
        AbiCallOk onExit (pl.atomAddr protoChainCloneAtom.id) mainCtx
          (protoChainCloneCostSpec (CodecCloneHeap64 γ pl pa5 sa5) mRaw.Block
            mRaw.Block amortizedProtoChainClonePhys
            amortizedProtoChainCloneSlots64 sret src dq ch paC saC
            mRaw.mallocStackNeed 352))
    (hproto_cb :
      let inp := pqRecvInputs realPEParams st (wireWhisper :: body) rc
      let fs0 := initFsState (cliProcessInputs inp)
      let hops := recvWhisperOnlyHrmOps pops recvMutStoresSpqrOps
        (hrmStackMax pops recvMutStoresSpqrOps)
      let o := cliExecEval (cliRunEval hops) (.recv (partyAddress .A))
        fs0 (keyToBytes32 rc) (wireWhisper :: body)
      ∀ (s0 : State) (_hload : elf.loadState (cliProcessInputs inp) = .ok s0)
        (γ : GName) (lseFlag : BitVec 8) (featWord : BitVec 64)
        (_hnz : featWord ≠ 0#64),
        let onExit := fun out => ∃ o', o' = o ∧ OutcomeMatchesProcess o' out
        let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
        let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull)
          s0.sp inp (· = o) phdrAddr phnum γ
        let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ emp) s0.sp inp phdrAddr
          entryAddr tp phnum lseFlag featWord
        let abortPre := CliAbortPre (CliAbortTidEnv pl (· = o) tp tdataBytes)
        CliExtProtocol onExit pl mainCtx m realCrypto.F realPqxdhPrims.K pops
          abortPre)
    (hp_tfDom : ∀ bs, pops.signalMsgTryFromDom bs := by intro _; trivial)
    (hp_tfEval : pops.signalMsgTryFromEval =
      SignalMessage.tryFrom protoSignalCodec := by rfl)
    (hp_pksm : pops.allowPksmTryFrom := by trivial)
    (hmlkem : pops.allowMlKem := by trivial) :
    let inp := pqRecvInputs realPEParams st (wireWhisper :: body) rc
    let fs0 := initFsState (cliProcessInputs inp)
    let hops := recvWhisperOnlyHrmOps pops recvMutStoresSpqrOps
      (hrmStackMax pops recvMutStoresSpqrOps)
    let o := cliExecEval (cliRunEval hops) (.recv (partyAddress .A))
      fs0 (keyToBytes32 rc) (wireWhisper :: body)
    CryptoVerification.SignalSession.CliRunsTo elf inp o ∧
    cliRun elf inp = some o := by
  intro inp fs0 hops o
  let sops := recvMutStoresSpqrOps
  let cmd := Cmd.recv (partyAddress .A)
  have hpair := validAddressPair_partyAddress
  have hdom' : PqxdhPartyInSpecDomainFor realPEParams (partyAddress .A)
      (partyAddress .B) st :=
    pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr hdom
  have hother : st.party.other = .A := by rw [hparty]; rfl
  have hinp_raw : inp = pqInputsFor realPEParams (partyAddress .A)
      (partyAddress .B) st cmd [] (keyToBytes32 rc) (wireWhisper :: body) := by
    have h1 := LibsignalBinary.Proofs.Cli.AddressParamDefs.pqRecvInputsFor_partyAddress
      realPEParams st (wireWhisper :: body) rc
    have hA : addrOfParty (partyAddress .A) (partyAddress .B) st.party.other =
        partyAddress .A := by rw [hother]; rfl
    change pqRecvInputs realPEParams st (wireWhisper :: body) rc = _
    rw [← h1]; unfold pqRecvInputsFor; rw [hA]
  have hargv_ok := pqCmd_argv_valid_for (validCliAddress_of_pair hpair .A) cmd
    (Or.inr (Or.inr rfl))
  have hdirs_ok := pqInputs_dirs_loadable realPEParams st cmd []
    (keyToBytes32 rc) (wireWhisper :: body) nil_dirs_bundle
  have hfiles_ok := by
    have hrc_len : (keyToBytes32 rc).length = 32 := by simp [keyToBytes32]
    have hf := pqInputsFor_files_loadable hpair hdom' (cmd := cmd) (extra := [])
      (coins := keyToBytes32 rc) (stdin := wireWhisper :: body)
      (by intro _ h; cases h) (by rw [hrc_len]; decide)
    rwa [← hinp_raw] at hf
  have hcoins_ok :
      (initFsState (cliProcessInputs inp)).entries
        (normalizePath (AtomSep.cStringOfBytes
          LibsignalBinary.Proofs.Cli.MainExecDefs.coinsPathBytes)) =
        some (.file (keyToBytes32 rc)) := by
    rw [hinp_raw]
    exact pqInputsFor_coins_entry realPEParams hpair st cmd bundleFlat_nil
      (keyToBytes32 rc) (wireWhisper :: body)
  have hstdin : inp.stdin = wireWhisper :: body := by rw [hinp_raw]; rfl
  have hargv : inp.argv = cmd.argv := by rw [hinp_raw]; rfl
  have hphys_eq : cliRunPhys pops hops =
      cliRunPhys cliProtocolOps
        (defaultHrmModelOps cliProtocolOps cliStoresSpqrOps
          (hrmStackMax cliProtocolOps cliStoresSpqrOps)) := by
    funext n
    unfold cliRunPhys LibsignalBinary.Proofs.Cli.MainRunDefs.cliRunInitPhys
      LibsignalBinary.Proofs.Cli.MainRunDefs.cliRunSendPhys
      LibsignalBinary.Proofs.Cli.MainRunDefs.cliRunRecvPhys
      hops recvWhisperOnlyHrmOps defaultHrmModelOps
      LibsignalBinary.Proofs.Cli.MainBridge8.concreteHrmModelOps
      LibsignalBinary.Proofs.Cli.HandshakeInitiate0.handshakeInitPhys
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0.handshakeDecPrekeyPhys
      ratchetPhys
    dsimp only [sops, recvMutStoresSpqrOps]
    rw [hp_phys, hp_cmP, hp_srP, hp_tfP]
  have hslots_eq : cliRunSlots pops hops =
      cliRunSlots cliProtocolOps
        (defaultHrmModelOps cliProtocolOps cliStoresSpqrOps
          (hrmStackMax cliProtocolOps cliStoresSpqrOps)) := by
    funext n
    unfold cliRunSlots LibsignalBinary.Proofs.Cli.MainRunDefs.cliRunInitSlots
      LibsignalBinary.Proofs.Cli.MainRunDefs.cliRunMsgSlots
      hops recvWhisperOnlyHrmOps defaultHrmModelOps
      LibsignalBinary.Proofs.Cli.MainBridge8.concreteHrmModelOps
      LibsignalBinary.Proofs.Cli.HandshakeInitiate0.handshakeInitSlots
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0.handshakeDecPrekeySlots
      ratchetSlots
    dsimp only [sops, recvMutStoresSpqrOps]
    rw [hp_slots, hp_cmS, hp_srS, hp_tfS]
  have hpa_ok : mainValidPhys (cliRunPhys pops hops) inp.stdin.length ≤ 2 ^ 30 := by
    rw [hphys_eq, hstdin]
    exact mainValidPhys_default_le cliProtocolOps cliStoresSpqrOps
      (hrmStackMax cliProtocolOps cliStoresSpqrOps) cliOtrMaxPhys
      cli_otr_phys_le cli_phys_gib2_le (wireWhisper :: body).length
  have hsa_ok : mainValidSlots (cliRunSlots pops hops) inp.stdin.length ≤ 130800 := by
    rw [hslots_eq, hstdin]
    exact mainValidSlots_default_le cliProtocolOps cliStoresSpqrOps
      (hrmStackMax cliProtocolOps cliStoresSpqrOps) cliOtrMaxSlots
      cli_otr_slots_le cli_slots_gib2_le (wireWhisper :: body).length
  have hstack_main : 143152 + pops.callStack + hops.hrmStack ≤ 6283264 := by
    dsimp only [hops, recvWhisperOnlyHrmOps, hrmStackMax, sops,
      recvMutStoresSpqrOps]
    rw [hp_stk]
    exact cli_stack_main_le
  have hpre_inp : cliExecPre (cliRunDom hops) (cliRunEval hops) cmd fs0.entries
      (keyToBytes32 rc) inp.stdin := by
    rw [hstdin]; exact hpre
  have hplStart := cliStartupPlacement_of_full hfull
  have hplMut := mutantStartupPlacement_of_startup hplStart
  have hloaded_cli : LoadedCtx ⊢ CliAllLoadedCtx pl :=
    Entails.trans hloaded_np (by unfold CliNonProtocolLoaded; sep_cancel)
  have hruns := cli_mutant_single_call_runsTo_gib2 (i := inp) hplMut htls
    hwf hentry hphdr hphent hphnum hbrk cmd
    (fun _ _ h => by dsimp only [cmd] at h; cases h)
    hargv (hargv ▸ hargv_ok.1) (hargv ▸ hargv_ok.2.1) hdirs_ok hfiles_ok hcoins_ok
    pops hops hpa_ok hsa_ok hstack_main hpre_inp hcarve
    (nonProtocol_to_core hloaded_np)
    (Entails.trans hloaded_cli cliAllLoadedCtx_to_mutantStartupCli)
    hwritable fun s0 hload γ lseFlag featWord hnz => by
      dsimp only
      rw [hstdin]
      let onExit := fun out => ∃ o', o' = o ∧ OutcomeMatchesProcess o' out
      let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
      let m := cliMkMallocngGib2 hplStart s0.sp inp (· = o) phdrAddr phnum γ
      let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ emp) s0.sp inp phdrAddr
        entryAddr tp phnum lseFlag featWord
      let abortTidEnv := CliAbortTidEnv pl (· = o) tp tdataBytes
      let abortPre := CliAbortPre abortTidEnv
      have hload_proj : mainCtx ⊢ LoadedCtx := by
        dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
      have hcli_ctx : mainCtx ⊢ CliAllLoadedCtx pl :=
        Entails.trans hload_proj hloaded_cli
      have hnp_ctx := Entails.trans hload_proj hloaded_np
      have hrt_ctx : mainCtx ⊢ RuntimeLoadedCtx pl :=
        nonProtocol_to_runtime hnp_ctx
      have hhrm_ctx : mainCtx ⊢ CliHrmLoadedCtx pl :=
        Entails.trans hload_proj hloaded_hrm
      have htry_ctx : mainCtx ⊢ CliTryDecryptCodeCtx pl :=
        Entails.trans hload_proj hloaded_try
      have hrd_ctx : mainCtx ⊢ CliRatchetDecryptLoadedCtx pl :=
        cliHrmLoadedCtx_to_ratchetDecrypt hhrm_ctx
      have hm_ctx : mainCtx ⊢ m.Ctx := by
        dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
      have hmRaw_ctx : mainCtx ⊢
          (cliMkMallocngGib2Raw hplStart s0.sp inp (· = o) phdrAddr phnum γ).Ctx := by
        dsimp only [mainCtx, CliMainStartupCtx, m, cliMkMallocngGib2,
          cliMkMallocngGib2Raw,
          LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a.mallocngWithFrame]
        sep_cancel
      have hproto := hproto_cb s0 hload γ lseFlag featWord hnz
      obtain ⟨hs, hleaf⟩ := cli_recv_stores_spqr_of_chain hfull hplFmt hsyms
        hrt hwire inp (· = o) s0.sp tp γ lseFlag featWord hloaded_np
        hloaded_dirPut hloaded_prot hloaded_serCore hloaded_fmt
        (hchain_cb s0 hload γ lseFlag featWord hnz)
        pops abortPre hexc_f hspqr_term hp_phys hp_slots hp_stk
      have hpool_rd : RatchetSmallPool onExit pl mainCtx m :=
        ratchetSmallPool_withFrame
          (ratchetSmallPool_of_ratchetDecrypt hplStart.full.mallocng
            _ _ _ _ _ 0#8 γ hplStart.cliAll.hrm hrd_ctx hrt_ctx hmRaw_ctx)
          (cliShaHwStorageInv pl)
      obtain ⟨_, _, hstk_rat⟩ := hrmStack_bounds m pops recvMutStoresSpqrOps
      have hrm : LibsignalBinary.Proofs.Cli.HrmSpecs.CliHrmContracts
          onExit pl mainCtx m hops (CliAbortRunEnv abortTidEnv) :=
        { initiate_ok := vacuous_initiate_ok m hops
            (fun _ _ _ _ _ _ _ _ _ _ h => h)
          decrypt_prekey_ok := vacuous_decrypt_prekey_ok m hops
            (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h)
          encrypt_ok := vacuous_encrypt_ok m hops
            (fun _ _ _ _ _ _ _ _ _ _ h => h)
          decrypt_signal_ok := fun sr smP rP lP sP idP nx dqSm dqR dqL dqF
              dqT ent sm smA rn rd ln ld c1 c2 c3 tp_ pa sa =>
            LibsignalBinary.Proofs.Cli.RatchetDecrypt.ratchet_decrypt_signal_of_try_ok
              m hpool_rd realCrypto.F realPqxdhPrims.K pops recvMutStoresSpqrOps
              hops (CliAbortRunEnv abortTidEnv) sr smP rP lP sP idP nx dqSm
              dqR dqL dqF dqT ent sm smA rn rd ln ld c1 c2 c3 tp_ pa sa
              hplStart.cliAll.hrm hrd_ctx hm_ctx hproto hs
              (fun curEnt => cliAbortRunEnv_with_fsEntries abortTidEnv curEnt)
              (fun sretP stateP senderP receiverP smP_ nextP dS dR dSm dTp
                  sd0 sm0 smA0 mT sT sNm sDv rNm rDv tp0 pA sA =>
                LibsignalBinary.Proofs.Cli.RatchetTryDecrypt.ratchet_try_decrypt_with_state_ok
                  m realCrypto.F realPqxdhPrims.K pops recvMutStoresSpqrOps
                  abortPre hplStart.cliAll.hrm hndef_mc hhrm_ctx htry_ctx
                  hrt_ctx hm_ctx hproto hs sretP stateP senderP receiverP
                  smP_ nextP dS dR dSm dTp sd0 sm0 smA0 mT sT sNm sDv rNm
                  rDv tp0 pA sA hevict hcommit hmlkem)
              rfl rfl (Nat.le_max_right _ _) (Nat.le_max_right _ _) hstk_rat }
      exact
        { placement := hplStart.cliAll
          loadedCtx := hcli_ctx
          mainCode := Entails.trans (nonProtocol_to_core hnp_ctx)
            (by unfold LibsignalBinary.Proofs.LinkBase.LibsignalCliCoreLoaded
                  LibsignalBinary.Proofs.Cli.Base.CliLoadedCtx; sep_cancel)
          runtime := hrt
          runtimeCtx := hrt_ctx
          mallocCtx := hm_ctx
          address_ok := hleaf.cli_address_ok
          run_ok := fun sr cp sp ip np di df dt ent c st_ inp_ tp_ pa sa =>
            LibsignalBinary.Proofs.Cli.MainRun.cli_run_ok m pops hops hproto
              hleaf hrm hplStart.cliAll hcli_ctx hrt_ctx hm_ctx
              sr cp sp ip np di df dt ent c st_ inp_ tp_ pa sa
              hp_tfDom hp_tfEval hp_pksm }
  rw [hstdin] at hruns
  exact hruns

/-! ## 3. `Natural/Bug20` `CliProtocolModelOps` & `CliExtProtocol` Builder -/

/-- Domain predicate for `Natural/Bug20`'s mutated `consume_message_key`:
`counter < ck.index` and the matching receiver chain has head skipped key at
`counter` with a 32-byte seed. -/
def bug20ConsumeMkDom (theirEk : PublicKey) (ck : ChainKey)
    (counter : BitVec 32) (_mt : MessageType) (rs : RatchetState) : Prop :=
  counter < ck.index ∧
  ∃ idx rc k rest,
    rs.receiverChains.findIdx? (fun c => c.senderRatchetKey == theirEk) =
      some idx ∧
    rs.receiverChains[idx]? = some rc ∧
    rc.messageKeys = k :: rest ∧
    k.counter = counter ∧
    k.seed.length = 32

/-- Zero-excuse `Natural/Bug20` `CliProtocolModelOps` (vacuous `bobPre`,
`consumeMkEval := bug20ConsumeMkEval`, `consumeMkDom := bug20ConsumeMkDom`). -/
noncomputable def recvBug20Ops : CliProtocolModelOps :=
  cliProtocolOpsWith False True SpqrRecvNoHdrDom True True True true
    cliProtocolOps.tryDecryptPred (fun _ _ _ _ _ _ _ => False)
    cliProtocolOps.bobEval cliProtocolOps.createChainEval
    ⟨bug20ConsumeMkEval, bug20ConsumeMk_seed_len_lt⟩ bug20ConsumeMkDom
    cliProtocolOps.verifyMacEval cliProtocolOps.deriveKeys
    (allowSetUnack := False)

/-- Zero-excuse `Natural/Bug20` `CliExtProtocol` constructor (requires zero
`ProtocolPqxdhAcceptCtx`/`ProtocolInitBobSessionCtx`/`ProtocolPqxdhCanonCtx`/
`EdwardsTorsionFreeCtx` since Whisper `recv` never invokes PQXDH accept). -/
theorem cliExtProtocol_recv_bug20 {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {γ : GName}
    {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (hplFmt : CliRuntimeFmtPlacement pl)
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢
      CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hprot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hset_ctx : LoadedCtx ⊢ ProtocolSetSessionStateCtx pl)
    (hfind_ctx : LoadedCtx ⊢ ProtocolFindRecvChainCtx pl)
    (hcodecs : LoadedCtx ⊢ ProtocolCodecsCtx pl)
    (hderive_ctx : LoadedCtx ⊢ ProtocolHandshakeKeysDeriveCtx pl)
    (hrc_ctx : LoadedCtx ⊢ ProtocolRootKeyCreateChainCtx pl)
    (hmkg_ctx : LoadedCtx ⊢ ProtocolMkgGenCtx pl)
    (hfmt_load : LoadedCtx ⊢ CliRuntimeFmtCtx pl)
    (hcode20 : LoadedCtx ⊢ CodeAtomLoaded bug20ConsumeMkAtom pl)
    (hmkCode : LoadedCtx ⊢ CodeAtomLoaded bug20MkCloneAtom pl)
    (hsym20 : pl.symAddr
        LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.ratchetConsumeMessageKeySym =
      pl.atomAddr bug20ConsumeMkAtom.id)
    (hsymMk : pl.atomAddr bug20MkCloneRefId = pl.atomAddr bug20MkCloneAtom.id)
    (hnoVen20 : ∀ off, pl.veneerAt bug20ConsumeMkAtom.id off = none)
    (hnoVenMk : ∀ off, pl.veneerAt bug20MkCloneAtom.id off = none) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i P
      phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ emp) sp0 i phdrAddr
      entryAddr tp phnum lseFlag featWord
    let abortPre := CliAbortPre (CliAbortTidEnv pl P tp tdataBytes)
    CliExtProtocol onExit pl mainCtx m realCrypto.F realPqxdhPrims.K
      recvBug20Ops abortPre := by
  intro onExit tp m mainCtx abortPre
  let hpl := cliStartupPlacement_of_full hfull
  have hload_proj : ∀ {Q : SepProp}, LoadedCtx ⊢ Q → mainCtx ⊢ Q := fun h =>
    Entails.trans (by dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel) h
  have hnp : mainCtx ⊢
      CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes :=
    hload_proj hload
  have hrt_ctx : mainCtx ⊢ RuntimeLoadedCtx pl := nonProtocol_to_runtime hnp
  have hm_ctx : mainCtx ⊢ m.Ctx := by
    dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
  have hlog_ctx : mainCtx ⊢
      LibsignalBinary.Proofs.Protocol.DefsSpecsWire.MaxLogOffCtx pl := by
    dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
  have hlse_ctx : mainCtx ⊢
      AtomSep.ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded
        lseFlag := by
    rw [hfull.extra.sym_lse]
    dsimp only [mainCtx, CliMainStartupCtx]; sep_frame
  refine cliExtProtocol_of_ratchetCore (ExtraCtx := emp)
    (allowExcuse := False) (allowVerifyMac := True)
    (spqrRecvTerm := SpqrRecvNoHdrDom)
    (allowSetSessionState := True) (allowAllocFormat := True)
    (allowConsumeMk := True) (dhRatchetEvict := true)
    (tryDecryptPred := cliProtocolOps.tryDecryptPred)
    (bobPre := fun _ _ _ _ _ _ _ => False) (bobEval := cliProtocolOps.bobEval)
    (createChainEval := cliProtocolOps.createChainEval)
    (consumeMk := ⟨bug20ConsumeMkEval, bug20ConsumeMk_seed_len_lt⟩)
    (consumeMkDom := bug20ConsumeMkDom)
    (verifyMacEval := cliProtocolOps.verifyMacEval)
    (deriveKeys := cliProtocolOps.deriveKeys)
    (commitSpqrState := true)
    (allowSetUnack := False)
    hpl hplFmt hrt hwire rfl hload hprot (fun _ => hfmt_load)
    (fun hf => False.elim hf)
    (fun sretPtr slicePtr dq bs pa sa _ =>
      cli_signal_msg_try_from_of_ctx (ExtraCtx := emp) hpl hrt hwire hload hprot
        (Entails.trans hcodecs protocolCodecsCtx_to_core) sretPtr slicePtr dq bs
        pa sa)
    (fun _ =>
      cli_pksm_try_from_of_ctx (ExtraCtx := emp) hpl hrt hwire hload hprot
        (Entails.trans hcodecs protocolCodecsCtx_to_core))
    (fun hf => False.elim hf)
    (fun _ => cli_set_session_state_of_ctx (ExtraCtx := emp) hpl hload hprot
      hset_ctx)
    (fun _ => cli_signal_msg_verify_mac_of_ctx (ExtraCtx := emp) hpl hrt hwire
      hload hprot hcodecs)
    (cli_handshake_keys_derive_of_ctx (ExtraCtx := emp) hpl hload hprot
      hderive_ctx)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      AtomSep.Reaches.assert_pure (φ := False)
        (by dsimp only [LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.initializeBobSessionSpec]
            exact (sepConj_elim_right _ _).trans
              ((sepConj_elim_right _ _).trans
                ((sepConj_elim_right _ _).trans
                  ((sepConj_elim_left _ _).trans
                    (pure_elim fun h =>
                      pure_intro h.2.2.2.2.2.2.1)))))
        False.elim)
    (fun hf => False.elim hf)
    (cli_root_key_create_chain_of_ctx (ExtraCtx := emp) hpl hrt hwire hload
      hprot hrc_ctx)
    (fun _ => cli_mkg_generate_keys_of_ctx (ExtraCtx := emp) hpl hload hprot
      hmkg_ctx)
    (cli_ratchet_find_recv_ck_of_ctx (ExtraCtx := emp) hpl hwire hload hprot
      hfind_ctx)
    (fun _ => ?_)
    (fun p a sr dqP dqK params ePre pa sa =>
      cli_spqr_initial_state_of_nonProtocol hfull hrt i P sp0 γ
        hnp hlog_ctx hm_ctx p a sr dqP dqK params ePre pa sa)
    (fun stP msgP srP dqS dqM stB msgB pa sa =>
      cli_spqr_recv_noHdr_pool_of_nonProtocol hfull hrt hplFmt i P sp0 γ lseFlag
        hnp (hload_proj hfmt_load) hlse_ctx hlog_ctx hm_ctx stP msgP srP dqS
        dqM stB msgB pa sa)
    (fun hf => False.elim hf)
  dsimp only
  intro sretPtr rsPtr ekPtr ckPtr addrPtr dqEk dqCk dqA rs ek ck ctr mt addr
    pa sa rb cap hsp hneed
  refine AtomSep.Reaches.assert_pure
      (φ := dqCk = .full ∧ bug20ConsumeMkDom ek ck ctr mt rs) ?_
      fun ⟨hdq, hdom⟩ => ?_
  · dsimp only [ratchetConsumeMessageKeySpec]
    refine (sepConj_elim_right _ _).trans ((sepConj_elim_right _ _).trans
      ((sepConj_elim_right _ _).trans ((sepConj_elim_left _ _).trans
        (pure_elim fun h =>
          pure_intro ⟨h.2.2.2.2.2.2.2.2.2.2.2.2.1,
            h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩))))
  subst hdq
  rcases hdom with ⟨hctrLt, idx, rc, k, rest, hidx, hrc, hmks, hkCtr, hkSeed32⟩
  rw [hsym20]
  have hms : m.mallocStackNeed = 4880 := rfl
  have hmc := cli_memcpy_uninit_of_nonProtocol (onExit := onExit) hfull hnp
  have hok := bug20_consume_message_key_lt_head_ok realCrypto.F m
    sretPtr rsPtr ekPtr ckPtr addrPtr dqEk dqA rs ek ck ctr mt addr
    pa sa cliProtocolOps.consumeMkPhys cliProtocolOps.consumeMkSlots
    cliProtocolOps.callStack idx rc k rest hctrLt hidx hrc hmks hkCtr
    (by omega) (by rw [hkSeed32]; decide)
    (by rw [hkSeed32]; dsimp only [cliProtocolOps, mallocPhysCost]; decide)
    (by rw [hkSeed32]; dsimp only [cliProtocolOps, mallocSlotsCost]; decide)
    (by rw [hms]; dsimp only [cliProtocolOps]; decide)
    (hload_proj hcode20) hnoVen20
    (fun bufP tP dqR dqE rcs tEk =>
      LibsignalBinary.Proofs.Protocol.DoubleRatchet1a.find_receiver_chain_index_atom_ok
        m.Block bufP tP dqR dqE rcs tEk hfull.protocolFull.core
        (hload_proj hprot.core) (hload_proj hfind_ctx)
        (LibsignalBinary.Proofs.Protocol.BundleLoadedCtx.protocolExtRoCtx_to_mergedRo
          (nonProtocol_to_protocolExtRo hnp))
        hlog_ctx
        (cliRecvProtocolExtSupp (onExit := onExit) hfull hwire hnp).subtle_black_box_dalek_ok
        hfull.protocolFull.log_align hfull.protocolFull.log_bnd)
    (fun dstP srcP dqM mk pa' sa' => by
      rw [show pl.atomAddr
          BugInjection.Proofs.Computational.Tier1a.Bug20ConsumeMkDecomp.bug20MkCloneRefId =
          pl.atomAddr bug20MkCloneAtom.id from hsymMk]
      exact bug20_mk_clone_ok m m.Block dstP srcP dqM mk pa' sa'
        (hload_proj hmkCode) hnoVenMk
        (fun pa1 sa1 => hrt.rust_alloc_ok m pa1 sa1 hrt_ctx hm_ctx)
        (hrt.rust_no_alloc_shim_ok (onExit := onExit) hrt_ctx) hmc)
  have hok_eval : bug20ConsumeMkEval realCrypto.F ek ck ctr mt rs = (.ok k, rs) := by
    unfold bug20ConsumeMkEval
    simp only [hctrLt, ↓reduceIte, hidx, hrc, hmks, List.find?, hkCtr,
      beq_self_eq_true]
  have hok' : AbiCallOk onExit (pl.atomAddr bug20ConsumeMkAtom.id) mainCtx
      (ratchetConsumeMessageKeySpec realCrypto.F m.Heap m.Block abortPre
        sretPtr rsPtr ekPtr ckPtr addrPtr dqEk .full dqA rs ek ck ctr mt addr
        pa sa cliProtocolOps.consumeMkPhys cliProtocolOps.consumeMkSlots
        cliProtocolOps.callStack bug20ConsumeMkEval bug20ConsumeMkDom) :=
    hok.conseq (Nat.le_refl cliProtocolOps.callStack)
      (fun _ => by
        dsimp only [ratchetConsumeMessageKeySpec,
          BugInjection.Proofs.Computational.Tier1a.Bug22ConsumeMk.ratchetConsumeMessageKeySpecOf]
        rw [hok_eval]; simp only [reduceCtorEq, ↓reduceIte, AtomSep.sepConj_emp]
        exact sepConj_mono_left _ (pure_elim fun
          ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, _, _, _, _, h17, h18⟩ =>
          pure_intro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h17, h18⟩))
      (fun _ _ => by
        dsimp only [ratchetConsumeMessageKeySpec,
          BugInjection.Proofs.Computational.Tier1a.Bug22ConsumeMk.ratchetConsumeMessageKeySpecOf]
        rw [hok_eval]; simp only [reduceCtorEq, ↓reduceIte]
        exact Entails.rfl)
  exact hok' rb cap hsp hneed

/-! ## 4. Certified `Natural/Bug20` Whisper Bridge (`bobStSkipped + cleanMsg20_0`) -/

private def bug20ConsumeMkCheckBool (rcs : List ReceiverChain)
    (ek : PublicKey) (ctr : BitVec 32) : Bool :=
  let rs : RatchetState := ⟨0#256, none, rcs, 0#32, 25000⟩
  match rs.findReceiverChainKey ek with
  | .ok (some ck) =>
    decide (ctr < ck.index) &&
    match rcs.findIdx? (fun c => c.senderRatchetKey == ek) with
    | some idx =>
      match rcs[idx]? with
      | some rc =>
        match rc.messageKeys with
        | k :: _ => (k.counter == ctr) && (k.seed.length == 32)
        | [] => false
      | none => false
    | none => false
  | _ => false

theorem bobSkippedSd0_spqrRecvNoHdrDom_bool :
    spqrRecvNoHdrDomBool bobSkippedSd0.pqRatchetState cleanSm20_0.pqRatchet =
      true := by
  decide +kernel

private theorem bobSkippedSd0_cmk_check_bool :
    bug20ConsumeMkCheckBool
      (bobSkippedSd0.receiverChains.filterMap protoReceiverChainDecode?)
      cleanSm20_0.senderRatchetKey cleanSm20_0.counter = true := by
  decide +kernel

private theorem bobSkippedSd0_ids_ok :
    bobSkippedSd0.localIdentityPublic = bobIk0.serialize ∧
    bobSkippedSd0.remoteIdentityPublic = aliceIk0.serialize ∧
    bobSkippedSd0.sessionVersion = 4#32 ∧
    cleanSm20_0.messageVersion = 4#8 := by
  decide +kernel

private theorem trExtract_rcs_eq {sd : ProtoSessionData} {selfS : Bool}
    {tr : CryptoGames.LibsignalSession.TripleRatchet (List (BitVec 8))}
    (htr : trExtract sd selfS = .ok tr) :
    tr.ratchet.receiverChains =
      sd.receiverChains.filterMap protoReceiverChainDecode? := by
  unfold trExtract at htr
  split_ifs at htr with h32
  · cases hsc : LibsignalBinary.Proofs.Protocol.TripleRatchet10a.protoOptSenderChainDecode
        sd.senderChain with
    | error _ => rw [hsc] at htr; cases htr
    | ok _ =>
      rw [hsc] at htr; dsimp only at htr
      cases hl : LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf.decodeIdentityKey
          sd.localIdentityPublic with
      | error _ => rw [hl] at htr; cases htr
      | ok _ =>
        rw [hl] at htr; dsimp only at htr
        cases hr : LibsignalBinary.Proofs.Protocol.TripleRatchet4.protoRemoteIkDecode
            sd.remoteIdentityPublic with
        | error _ => rw [hr] at htr; cases htr
        | ok optR =>
          rw [hr] at htr
          cases optR with
          | none => cases htr
          | some _ => injection htr with h'; subst h'; rfl

private theorem findRecvCk_eq_of_rcs_eq {rs1 rs2 : RatchetState}
    {ek : PublicKey} (h : rs1.receiverChains = rs2.receiverChains) :
    rs1.findReceiverChainKey ek = rs2.findReceiverChainKey ek := by
  unfold RatchetState.findReceiverChainKey RatchetState.findReceiverChainIndex
  rw [h]

private theorem bug20_cmk_dom_of_checkBool {rs : RatchetState}
    {ek : PublicKey} {ctr : BitVec 32}
    (hb : bug20ConsumeMkCheckBool rs.receiverChains ek ctr = true) :
    (∀ ck mt, (rs.findReceiverChainKey ek).toOption = some (some ck) →
      bug20ConsumeMkDom ek ck ctr mt rs) ∧
    (rs.findReceiverChainKey ek).toOption ≠ some none := by
  unfold bug20ConsumeMkCheckBool at hb
  dsimp only at hb
  have hfeq : (RatchetState.mk 0#256 none rs.receiverChains 0#32 25000).findReceiverChainKey ek =
      rs.findReceiverChainKey ek := findRecvCk_eq_of_rcs_eq rfl
  rw [hfeq] at hb
  cases hf : rs.findReceiverChainKey ek with
  | error _ => rw [hf] at hb; cases hb
  | ok optCk =>
    rw [hf] at hb
    cases optCk with
    | none => cases hb
    | some ck0 =>
      dsimp only at hb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      rcases hb with ⟨hctrLt, hrest⟩
      cases hidx : rs.receiverChains.findIdx?
          (fun c => c.senderRatchetKey == ek) with
      | none => rw [hidx] at hrest; cases hrest
      | some idx =>
        rw [hidx] at hrest; dsimp only at hrest
        cases hrc : rs.receiverChains[idx]? with
        | none => rw [hrc] at hrest; cases hrest
        | some rc =>
          rw [hrc] at hrest; dsimp only at hrest
          cases hmks : rc.messageKeys with
          | nil => rw [hmks] at hrest; cases hrest
          | cons k rest =>
            rw [hmks] at hrest
            simp only [Bool.and_eq_true, beq_iff_eq] at hrest
            rcases hrest with ⟨hkCtr, hkSeed32⟩
            refine ⟨fun ck _ hhit => ?_, by simp [Except.toOption]⟩
            simp only [Except.toOption, Option.some.injEq] at hhit
            subst hhit
            exact ⟨hctrLt, idx, rc, k, rest, hidx, hrc, hmks, hkCtr, hkSeed32⟩

private theorem sessionDataParts_ratTryDecrypt_bug20
    {sd sd'' : ProtoSessionData} {sm : SignalMessage} {remIk : IdentityKey}
    {sName rName : List (BitVec 8)} {sDev rDev : BitVec 8}
    {tape pt : List (BitVec 8)}
    (hp : SessionDataParts sd)
    (htr_inv : ∀ selfS tr, trExtract sd selfS = .ok tr →
      RcsSeedInv tr.ratchet.receiverChains ∧
      TopStateTight realCrypto.F realPqxdhPrims.K tr.pqrState)
    (hcmk_hit : ∀ selfS tr, trExtract sd selfS = .ok tr →
      (∀ ck, (tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption =
          some (some ck) →
        bug20ConsumeMkDom sm.senderRatchetKey ck sm.counter .whisper tr.ratchet) ∧
      (tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption ≠
        some none)
    (hev : LibsignalBinary.Proofs.Cli.RatchetDefs.evalTryDecryptWithState
      realCrypto.F realPqxdhPrims.K recvBug20Ops sd sm sName sDev rName rDev
      tape = .ok (pt, sd'', remIk)) :
    SessionDataParts sd'' := by
  unfold LibsignalBinary.Proofs.Cli.RatchetDefs.evalTryDecryptWithState at hev
  have hte : recvBug20Ops.trExtract = trExtract := rfl
  have hcmk : recvBug20Ops.consumeMkEval = bug20ConsumeMkEval := rfl
  rw [hte, hcmk] at hev
  dsimp only at hev
  rcases htr : trExtract sd _ with _ | tr
  · rw [htr] at hev; cases hev
  · rw [htr] at hev; dsimp only at hev
    obtain ⟨hr_inv0, htight0⟩ := htr_inv _ tr htr
    obtain ⟨hdom_hit, hne_none⟩ := hcmk_hit _ tr htr
    rcases hf : (tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption with
      _ | (_ | ck0)
    · rw [hf] at hev; cases hev
    · exact absurd hf hne_none
    · rw [hf] at hev; dsimp only at hev
      obtain ⟨hctrLt, idx, rc, k, rest, hidx, hrc, hmks, hkCtr, _⟩ :=
        hdom_hit ck0 hf
      have hmk_eq : bug20ConsumeMkEval realCrypto.F sm.senderRatchetKey ck0
          sm.counter .whisper tr.ratchet = (.ok k, tr.ratchet) := by
        unfold bug20ConsumeMkEval
        simp only [hctrLt, ↓reduceIte, hidx, hrc, hmks, List.find?, hkCtr,
          beq_self_eq_true]
      rw [hmk_eq] at hev; dsimp only at hev
      rcases hrv : recv (spqrDeps realCrypto.F realPqxdhPrims.K)
          (spqrHkdfWith realCrypto.F) tr.pqrState sm.pqRatchet with e | spqrOut
      · rw [hrv] at hev; cases e <;> cases hev
      · rw [hrv] at hev; dsimp only at hev
        rcases hsalt : recvKeyToSalt? spqrOut.key with _ | salt
        · rw [hsalt] at hev; cases hev
        · rw [hsalt] at hev; dsimp only at hev
          have hcomm : recvBug20Ops.commitSpqrState = true := rfl
          rw [hcomm] at hev
          simp only [↓reduceIte] at hev
          split_ifs at hev
          rcases hdec : CryptoGames.LibsignalSession.aesCbcDecrypt
              CryptoGames.AES256.aes256Dec _ _ sm.ciphertext with _ | pt'
          · rw [hdec] at hev; cases hev
          · rw [hdec] at hev; injection hev with h'
            rcases Prod.mk.inj h' with ⟨_, h''⟩
            rcases Prod.mk.inj h'' with ⟨hsd'', _⟩
            rw [← hsd'']
            have hrv_m : (spqrV1 realCrypto.F realPqxdhPrims.K).recv
                tr.pqrState sm.pqRatchet = .ok (spqrOut.state, salt) := by
              unfold spqrV1 CryptoVerification.LibsignalSpqrV1.spqrV1Assembled
                CryptoVerification.LibsignalSpqrV1.toSpqrModel
              dsimp only; rw [hrv]; dsimp only; rw [hsalt]
            have hpq2 := topStateTight_length_le realCrypto.F realPqxdhPrims.K
              (topStateTight_recv realCrypto.F realPqxdhPrims.K htight0 hrv_m)
            refine ⟨hp.1, hp.2.1, by simp [applyTrProto, keyToBytes32],
              hp.2.2.2.1, hpq2, fun sc hsc => ?_,
              ⟨tr.ratchet.receiverChains, rfl, hr_inv0⟩,
              (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
            dsimp only [applyTrProto] at hsc
            cases hsc0 : tr.ratchet.senderChain with
            | none => simp [hsc0] at hsc
            | some msc =>
              rw [hsc0] at hsc; injection hsc with hsc'; subst hsc'
              dsimp only [LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoChainData.ofSenderChain]
              refine ⟨Or.inr (by simp [PublicKey.serialize]),
                Or.inr msc.ratchetKey.privateKey.bytes.toList_length,
                fun ck' hck => ?_, rfl⟩
              injection hck with hck'; subst hck'
              simp [LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoChainKeyData.ofChainKey,
                keyToBytes32]

private theorem trExtract_ok_direct (x : CryptoVerification.E2E.RecordExtras)
    (g : CryptoGames.LibsignalSession.GhostState (List (BitVec 8))) (selfS : Bool)
    (tr : CryptoGames.LibsignalSession.TripleRatchet (List (BitVec 8)))
    (htr : trExtract (ProtoSessionData.ofSession
      (LibsignalBinary.Proofs.Cli.Spec.pqSessionOf x g)) selfS = .ok tr) :
    g.session.remoteIdentity = some tr.remoteIdentityKey ∧
    tr.pqrState = g.session.pqRatchetState ∧
    tr.ratchet.receiverChains = g.session.receiverChains ∧
    (selfS = false → tr.ratchet.maxForwardJumps ≤ 25000) :=
  cliProtocolFullLawsFor_holds.trExtract_ok x g selfS tr htr

private theorem cleanBobWhisper_sessionFile_eq :
    filesOf ((pqRecvInputs realPEParams bobStSkipped
        (wireWhisper :: cleanMsg20_0.inner) recvCoins1b).files ++
      encodeDir realPEParams cleanBobWhisperPair.1)
      (sessionFile (partyAddress .A)) = cleanBobWhisperSessBytesFast := by
  have hst1_fields :
      cleanBobWhisperPair.1.party = .B ∧
      cleanBobWhisperPair.1.signed = bobStSkipped.signed ∧
      cleanBobWhisperPair.1.oneTime = [] ∧
      cleanBobWhisperPair.1.kyberOneTime = [] ∧
      cleanBobWhisperPair.1.kyberLastResort = bobStSkipped.kyberLastResort ∧
      cleanBobWhisperPair.1.session.isSome = true := by
    have hmod := clean_bobStSkipped_whisper_eq
    unfold CryptoVerification.SignalSession.pqRecvWhisperModel at hmod
    have hst_sess : bobStSkipped.session =
        some (bobSkippedTriple.1, bobSkippedTriple.2.1) := rfl
    rw [hst_sess, cleanSm20_0_eq] at hmod
    dsimp only at hmod
    unfold CryptoVerification.SignalSession.pqxdhSessionDecryptModel at hmod
    cases hdec : CryptoGames.LibsignalSession.SessionState.tryDecryptFromRecord
        realPEParams.C (CryptoVerification.E2E.pqxdhSpqrSession realPEParams)
        ((CryptoVerification.E2E.pqxdhSessionParams realPEParams).expectedAddrs
          bobSkippedTriple.2.1.party)
        cleanSm20_0 .whisper recvCoins1b bobSkippedTriple.2.1.session with
    | mk res s =>
      rw [hdec] at hmod
      cases res with
      | error e => cases e <;> cases hmod
      | ok pt' =>
        dsimp only at hmod
        cases hrem : s.remoteIdentity with
        | none => rw [hrem] at hmod; cases hmod
        | some k =>
          rw [hrem] at hmod; dsimp only at hmod
          split_ifs at hmod
          · cases hmod
          · injection hmod with h1; injection h1 with hpair
            have hst_eq := (congrArg Prod.fst hpair).symm
            rw [hst_eq]
            exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hkeys1 : ∀ f ∈ (pqRecvInputs realPEParams bobStSkipped
      (wireWhisper :: cleanMsg20_0.inner) recvCoins1b).files,
      FsEquiv.isCliFsKeyBool (normalizePath f.1) = true := by
    intro f hf
    unfold pqRecvInputs CryptoVerification.SignalSession.pqInputs at hf
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hf
    rcases hf with hf | rfl
    · exact (FsEquiv.encodeDir_keys_valid realPEParams bobStSkipped f hf).1
    · decide
  have hkeys2 : ∀ f ∈ encodeDir realPEParams cleanBobWhisperPair.1,
      FsEquiv.isCliFsKeyBool (normalizePath f.1) = true :=
    fun f hf =>
      (FsEquiv.encodeDir_keys_valid realPEParams cleanBobWhisperPair.1 f hf).1
  have hkeyS : FsEquiv.isCliFsKeyBool
      (normalizePath (sessionFile (partyAddress .A))) = true := by
    rw [FsEquiv.norm_sessionFile]; rfl
  rw [FsEquiv.filesOf_append_cliKeys hkeys1 hkeys2,
    FsEquiv.filesOf_eq_filesLookup hkeys2 hkeyS]
  unfold cleanBobWhisperSessBytesFast encodeDir
  rcases hst1_fields with ⟨hpB, hsg, hot, hkot, hklr, hsSome⟩
  rw [hpB, hsg, hot, hkot, hklr]
  dsimp only [bobStSkipped, CryptoGames.Party.other]
  simp only [List.map_nil, List.append_nil, FsEquiv.filesLookup_append]
  have h1 : (normalizePath (CryptoVerification.SignalSession.baseKeysFile 9#32) ==
      normalizePath (sessionFile (partyAddress .A))) = false := by
    rw [FsEquiv.norm_baseKeysFile, FsEquiv.norm_sessionFile]; rfl
  have h2 : (normalizePath
      (CryptoVerification.SignalSession.lastResortKyberPreKeyFile 9#32) ==
      normalizePath (sessionFile (partyAddress .A))) = false := by
    rw [FsEquiv.norm_lastResortKyberPreKeyFile, FsEquiv.norm_sessionFile]; rfl
  have h3 : (normalizePath
      (CryptoVerification.SignalSession.signedPreKeyFile 7#32) ==
      normalizePath (sessionFile (partyAddress .A))) = false := by
    rw [FsEquiv.norm_signedPreKeyFile, FsEquiv.norm_sessionFile]; rfl
  cases hs : cleanBobWhisperPair.1.session with
  | none => rw [hs] at hsSome; cases hsSome
  | some xg =>
    rcases xg with ⟨x, g⟩
    cases cleanBobWhisperPair.1.peerId <;>
      simp [FsEquiv.filesLookup, h1, h2, h3]

private theorem cleanMsg20_0_cap :
    (wireWhisper :: cleanMsg20_0.inner).length ≤ stdinCapBytes := by
  decide

private theorem ratchetIsSelfSend_false_of_iks {sd : ProtoSessionData}
    {rName sName : List (BitVec 8)}
    (hl : sd.localIdentityPublic = bobIk0.serialize)
    (hr : sd.remoteIdentityPublic = aliceIk0.serialize) :
    LibsignalBinary.Proofs.Cli.RatchetDefs.ratchetIsSelfSend sd rName sName =
      false := by
  unfold LibsignalBinary.Proofs.Cli.RatchetDefs.ratchetIsSelfSend
  rw [hl, hr]
  have h1 : LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.decodeIdentityKey
      bobIk0.serialize = .ok bobIk0 :=
    LibsignalBinary.Proofs.Protocol.TripleRatchet4.decodeIdentityKey_serialize bobIk0
  have h2 : aliceIk0.serialize.isEmpty = false := by decide
  have h3 : LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.decodeIdentityKey
      aliceIk0.serialize = .ok aliceIk0 :=
    LibsignalBinary.Proofs.Protocol.TripleRatchet4.decodeIdentityKey_serialize aliceIk0
  have hne : (bobIk0 == aliceIk0) = false := by decide
  simp [h1, h2, h3, LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.isSameAccountBool,
    hne]

private theorem evalTryDecryptRatchetFast_remIk_eq
    {sd0 : ProtoSessionData} {x : CryptoVerification.E2E.RecordExtras}
    {g : CryptoGames.LibsignalSession.GhostState (List (BitVec 8))}
    {pt : List (BitVec 8)} {sd'' : ProtoSessionData} {remIk : IdentityKey}
    (hsd0 : sd0 = ProtoSessionData.ofSession
      (LibsignalBinary.Proofs.Cli.Spec.pqSessionOf x g))
    (hrip : sd0.remoteIdentityPublic = aliceIk0.serialize)
    (hres : evalTryDecryptRatchetFast RecvMutPure.createChainEvalFast
        bug20ConsumeMkEval sd0 cleanSm20_0 partyAddrsAB false
        (keyToBytes32 recvCoins1b) = .ok (pt, sd'', remIk)) :
    remIk = aliceIk0 := by
  unfold evalTryDecryptRatchetFast at hres
  rcases htr : trExtract sd0 false with _ | tr
  · rw [htr] at hres; cases hres
  · rw [htr] at hres; dsimp only at hres
    have hrem_eq : tr.remoteIdentityKey = aliceIk0 := by
      obtain ⟨hrem_tr, _, _, _⟩ := trExtract_ok_direct x g false tr (hsd0 ▸ htr)
      have hrip2 : sd0.remoteIdentityPublic = tr.remoteIdentityKey.serialize := by
        rw [hsd0]; dsimp only [ProtoSessionData.ofSession,
          LibsignalBinary.Proofs.Cli.Spec.pqSessionOf]
        rw [hrem_tr]; rfl
      have hser_eq := hrip.symm.trans hrip2
      have hd := congrArg
        LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf.decodeIdentityKey hser_eq
      rw [LibsignalBinary.Proofs.Protocol.TripleRatchet4.decodeIdentityKey_serialize,
        LibsignalBinary.Proofs.Protocol.TripleRatchet4.decodeIdentityKey_serialize] at hd
      exact (Except.ok.inj hd).symm
    split at hres
    · cases hres
    · split at hres
      · cases hres
      · cases hres
      · split at hres
        · cases hres
        · cases hres
        · split at hres
          · cases hres
          · split at hres
            · cases hres
            · split at hres
              · cases hres
              · injection hres with h'
                rcases Prod.mk.inj h' with ⟨_, h''⟩
                rcases Prod.mk.inj h'' with ⟨_, hrik'⟩
                exact hrik'.symm.trans hrem_eq

private theorem bug20_tryDecrypt_ok :
    ∃ pt sd'' serBs,
      LibsignalBinary.Proofs.Cli.RatchetDefs.evalTryDecryptWithState
        realCrypto.F realPqxdhPrims.K recvBug20Ops bobSkippedSd0 cleanSm20_0
        aliceAddrName aliceAddrDev bobAddrName bobAddrDev
        (keyToBytes32 recvCoins1b) = .ok (pt, sd'', aliceIk0) ∧
      sessEnc [] (some sd'') = some serBs ∧
      bug20SessBytesFast = some serBs := by
  have htry_eq_fast := evalTryDecryptRatchetFast_eq (pops := recvBug20Ops) rfl
    createChainEvalFast_eq rfl rfl rfl rfl bobSkippedSd0 cleanSm20_0
    aliceAddrName aliceAddrDev bobAddrName bobAddrDev abSendAddrs_eq_partyAddrsAB
    (evalIsSelfSend_false_of_iks bobSkippedSd0_ids_ok.1 bobSkippedSd0_ids_ok.2.1)
    (keyToBytes32 recvCoins1b)
  have hcmk_eq : recvBug20Ops.consumeMkEval = bug20ConsumeMkEval := rfl
  rw [hcmk_eq] at htry_eq_fast
  have h2 := bug20SessBytesFast_isSome
  unfold bug20SessBytesFast at h2
  cases hres : evalTryDecryptRatchetFast
      RecvMutPure.createChainEvalFast bug20ConsumeMkEval bobSkippedSd0
      cleanSm20_0 partyAddrsAB false (keyToBytes32 recvCoins1b) with
  | err => rw [hres] at h2; cases h2
  | panic => rw [hres] at h2; cases h2
  | ok v =>
    rcases v with ⟨pt, sd'', remIk⟩
    rw [hres] at h2; dsimp only at h2
    cases hs : sessEnc [] (some sd'') with
    | none => rw [hs] at h2; cases h2
    | some serBs =>
      have hrik : remIk = aliceIk0 :=
        evalTryDecryptRatchetFast_remIk_eq (x := bobSkippedTriple.1)
          (g := bobSkippedTriple.2.1) rfl bobSkippedSd0_ids_ok.2.1 hres
      subst hrik
      refine ⟨pt, sd'', serBs, htry_eq_fast.symm.trans hres, hs, ?_⟩
      unfold bug20SessBytesFast
      rw [hres]
      exact hs

private theorem bug20_decSignal_dom
    (st : CryptoVerification.SignalSession.PqParty)
    (x : CryptoVerification.E2E.RecordExtras)
    (g : CryptoGames.LibsignalSession.GhostState (List (BitVec 8)))
    (sd0 : ProtoSessionData)
    (hparty : st.party = .B)
    (hsess_st : st.session = some (x, g))
    (hsd0 : sd0 = ProtoSessionData.ofSession
      (LibsignalBinary.Proofs.Cli.Spec.pqSessionOf x g))
    (hdom : CryptoVerification.SignalSession.PqxdhPartyInSpecDomain
      realPEParams st)
    (hlik : sd0.localIdentityPublic = bobIk0.serialize)
    (hrik : sd0.remoteIdentityPublic = aliceIk0.serialize)
    (hcmk_chk : bug20ConsumeMkCheckBool
      (sd0.receiverChains.filterMap protoReceiverChainDecode?)
      cleanSm20_0.senderRatchetKey cleanSm20_0.counter = true)
    (hspqr_chk : spqrRecvNoHdrDomBool sd0.pqRatchetState cleanSm20_0.pqRatchet =
      true)
    (hload_eq : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalLoadSession
      recvMutStoresSpqrOps.sessDec
      (initFsState (cliProcessInputs (pqRecvInputs realPEParams st
        (wireWhisper :: cleanMsg20_0.inner) recvCoins1b))).entries
      [] aliceAddrName aliceAddrDev = some (some ([], some sd0))) :
    let inp := pqRecvInputs realPEParams st
      (wireWhisper :: cleanMsg20_0.inner) recvCoins1b
    let fs0 := initFsState (cliProcessInputs inp)
    ratchetDecSignalDom realCrypto.F realPqxdhPrims.K
      recvBug20Ops recvMutStoresSpqrOps fs0.entries cleanSm20_0 aliceAddrName
      aliceAddrDev bobAddrName bobAddrDev [] [] [] (keyToBytes32 recvCoins1b) := by
  intro inp fs0
  have hpair := validAddressPair_partyAddress
  have hdom' : PqxdhPartyInSpecDomainFor realPEParams (partyAddress .A)
      (partyAddress .B) st :=
    pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr hdom
  have hother : addrOfParty (partyAddress .A) (partyAddress .B) st.party.other =
      partyAddress .A := by rw [hparty]; rfl
  have hinp_eq : inp = pqInputsFor realPEParams (partyAddress .A)
      (partyAddress .B) st (.recv (partyAddress .A)) []
      (keyToBytes32 recvCoins1b) (wireWhisper :: cleanMsg20_0.inner) := by
    have h1 := LibsignalBinary.Proofs.Cli.AddressParamDefs.pqRecvInputsFor_partyAddress
      realPEParams st (wireWhisper :: cleanMsg20_0.inner) recvCoins1b
    change pqRecvInputs realPEParams st
      (wireWhisper :: cleanMsg20_0.inner) recvCoins1b = _
    rw [← h1]
    unfold LibsignalBinary.Proofs.Cli.AddressParamDefs.pqRecvInputsFor
    rw [hother]
  have hcap := cleanMsg20_0_cap
  have hbody_le : cleanMsg20_0.inner.length ≤ stdinCapBytes := by
    simp only [List.length_cons] at hcap; omega
  have hhlaws := cliProtocolFullLawsFor_holds
  obtain ⟨hser, hser9, hct_le, hpq_le⟩ :=
    signalMessage_tryFrom_bounds cleanSm20_0_eq
  have hcap_val : stdinCapBytes = 1048576 := rfl
  have hdvr := dirValidRead_pqInputsFor (W := realPEParams)
    (aA := partyAddress .A) (aB := partyAddress .B) (st := st)
    (cmd := .recv (partyAddress .A)) (coins := keyToBytes32 recvCoins1b)
    (stdin := wireWhisper :: cleanMsg20_0.inner) hpair nil_dirs_bundle
    bundleFlat_nil
  obtain ⟨⟨g0, hR, _, hsess⟩, _, _⟩ := hdom'.1 x g hsess_st
  have hb := reachPqFor_session_clone_bounds hR hsess
  have inv := LibsignalBinary.Proofs.Cli.MainBridge2.reachPqFor_invCli hR
  have htr_inv : ∀ selfS tr, trExtract sd0 selfS = .ok tr →
      RcsSeedInv tr.ratchet.receiverChains ∧
      TopStateTight realCrypto.F realPqxdhPrims.K tr.pqrState := fun selfS tr htr => by
    obtain ⟨_, hpqr_tr, hrcs_tr, _⟩ :=
      trExtract_ok_direct x g selfS tr (hsd0 ▸ htr)
    exact ⟨⟨hrcs_tr ▸ hsess ▸ inv.receiverChains_len, fun rc_c hrc_c => by
        rw [hrcs_tr, ← hsess] at hrc_c
        exact ⟨(inv.receiverChains_inv rc_c hrc_c).2.2.1,
          (inv.receiverChains_inv rc_c hrc_c).2.2.2⟩⟩,
      hpqr_tr ▸ hsess ▸
        LibsignalBinary.Proofs.Cli.MainBridge2.reachPqFor_topStateTight hR⟩
  have hcmk_hit_all : ∀ selfS tr, trExtract sd0 selfS = .ok tr →
      (∀ ck mt, (tr.ratchet.findReceiverChainKey cleanSm20_0.senderRatchetKey).toOption =
          some (some ck) →
        bug20ConsumeMkDom cleanSm20_0.senderRatchetKey ck cleanSm20_0.counter mt
          tr.ratchet) ∧
      (tr.ratchet.findReceiverChainKey cleanSm20_0.senderRatchetKey).toOption ≠
        some none := fun selfS tr htr => by
    have hrcs := trExtract_rcs_eq htr
    have hchk := hcmk_chk
    rw [← hrcs] at hchk
    exact bug20_cmk_dom_of_checkBool hchk
  have hdeser_eq : recvMutStoresSpqrOps.sessDeserBounded =
      cliStoresSpqrOps.sessDeserBounded := rfl
  have hserb_eq : recvMutStoresSpqrOps.sessSerBounded =
      cliStoresSpqrOps.sessSerBounded := rfl
  have hpqr_eq : recvBug20Ops.trPqrValid = cliProtocolOps.trPqrValid := rfl
  have hte_eq : recvBug20Ops.trExtract = trExtract := rfl
  have hcli_te : trExtract = cliProtocolOps.trExtract := rfl
  have haA_n : bytesOfString (partyAddress .A).name = aliceAddrName := rfl
  have haA_d : BitVec.ofNat 8 (partyAddress .A).device = aliceAddrDev := rfl
  have haB_n : bytesOfString (partyAddress .B).name = bobAddrName := rfl
  refine ⟨by decide, by decide,
    haA_n ▸ LibsignalBinary.Proofs.Cli.MainBridge2.serviceIdParse_validCliName
      (validCliAddress_of_pair hpair .A),
    haB_n ▸ LibsignalBinary.Proofs.Cli.MainBridge2.serviceIdParse_validCliName
      (validCliAddress_of_pair hpair .B),
    by omega, by rw [hser]; omega, by omega,
    by unfold MAX_MALLOC_REQ; omega, by rw [hser]; omega,
    by dsimp only [fs0]; rw [hinp_eq]
       exact LibsignalBinary.Proofs.Cli.MainBridge5.ext_dirValidRead_nil _ _ _ ▸
         hdvr.2.2.2.2.1 (partyAddress .A) (validCliAddress_of_pair hpair .A) [] nofun,
    by dsimp only [fs0]; rw [hinp_eq]
       exact LibsignalBinary.Proofs.Cli.MainBridge5.ext_dirValidRead_nil _ _ _ ▸
         hdvr.2.2.2.1 (partyAddress .A) (validCliAddress_of_pair hpair .A) [] nofun,
    by decide, by decide, fun bs hg hne => by
      rw [hdeser_eq]
      dsimp only [fs0] at hg; rw [hinp_eq] at hg
      have hg' : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.dirGetOpt
          (initFsState (cliProcessInputs (pqInputsFor realPEParams
            (partyAddress .A) (partyAddress .B) st (.recv (partyAddress .A)) []
            (keyToBytes32 recvCoins1b)
            (wireWhisper :: cleanMsg20_0.inner)))).entries
          LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.sessionsDirBytes []
          (addressTextBytes
            (bytesOfString (addrOfParty (partyAddress .A) (partyAddress .B)
              st.party.other).name)
            (BitVec.ofNat 8 (addrOfParty (partyAddress .A) (partyAddress .B)
              st.party.other).device)) = some bs := by
        rw [hother, haA_n, haA_d]; exact hg
      exact sessDeserBounded_pqInputsFor hhlaws hpair hdom'
        (cmd := .recv (partyAddress .A)) (coins := keyToBytes32 recvCoins1b)
        (stdin := wireWhisper :: cleanMsg20_0.inner) nil_dirs_bundle
        bundleFlat_nil hg' hne, ?_⟩
  intro prev curr hls
  rw [hload_eq] at hls
  injection hls with h1; injection h1 with h2
  rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
  refine ⟨rfl, fun sd hsd => ?_⟩
  injection hsd with hsd'; subst hsd'
  refine ⟨hsd0.symm ▸ hb.1, hsd0.symm ▸ hb.2.1, hsd0.symm ▸ hb.2.2.1,
    trivial, trivial,
    fun pt sd'' rik hev => by
      rw [hserb_eq]
      exact hhlaws.sessSerBounded_of_bounded [] sd'' (by simp) nofun
        (sessionDataBounded_of_parts
          (sessionDataParts_ratTryDecrypt_bug20
            (hsd0.symm ▸ sessionDataParts_reachPqFor hR hsess) htr_inv
            (fun s tr htr =>
              ⟨fun ck hh => (hcmk_hit_all s tr htr).1 ck .whisper hh,
               (hcmk_hit_all s tr htr).2⟩)
            hev)),
    fun selfS tr htr => ?_⟩
  rw [hte_eq] at htr
  have htr_p : trExtract (ProtoSessionData.ofSession
      (LibsignalBinary.Proofs.Cli.Spec.pqSessionOf x g)) selfS = .ok tr :=
    hsd0 ▸ htr
  obtain ⟨hrem_tr, hpqr_tr, hrcs_tr, hmfj⟩ :=
    trExtract_ok_direct x g selfS tr htr_p
  have hlen5 : tr.ratchet.receiverChains.length ≤ 5 :=
    hrcs_tr ▸ hsess ▸ inv.receiverChains_len
  have hok_tr := chainsOk_of_rcsSeedInv (htr_inv selfS tr htr).1
  refine ⟨hsd0.symm ▸ hb.2.2.2.2.2.2.1,
    by rw [hsd0]
       dsimp only [ProtoSessionData.ofSession,
         LibsignalBinary.Proofs.Cli.Spec.pqSessionOf]
       rw [hrem_tr]
       exact LibsignalBinary.Proofs.Protocol.TripleRatchet4.decodeIdentityKey_serialize _,
    ⟨g.session.receiverChains, by rw [hsd0]; rfl⟩, hok_tr,
    fun hself => hmfj (hself.trans (ratchetIsSelfSend_false_of_iks hlik hrik)),
    fun rs1 ck hst => (chainsOk_of_ratEvalDhRatchetStep hok_tr hst rfl).2,
    by have h286 : g.session.pqRatchetState.length ≤ 286196 := hb.2.2.2.1
       rw [hpqr_tr]; omega,
    by rw [hpqr_eq]; exact hhlaws.trPqrValid_topStateTight _ (htr_inv selfS tr htr).2,
    by omega,
    fun rc_ch hrc_ch mkg hmkg => by
      rw [hrcs_tr, ← hsess] at hrc_ch
      have := (inv.receiverChains_inv rc_ch hrc_ch).2.2.2 mkg hmkg; omega,
    fun _ => by simp [keyToBytes32],
    Or.inr (spqrRecvNoHdrDom_of_bobSd hspqr_chk selfS tr (hcli_te ▸ htr)),
    trivial, trivial, trivial,
    (hcmk_hit_all selfS tr htr).1,
    fun hnone => absurd hnone (hcmk_hit_all selfS tr htr).2⟩

/-- `Natural/Bug20`: certifies `cliExecPre`, `cliExecEval`, and that the mutant
Whisper `recv` on `bobStSkipped + cleanMsg20_0.inner` writes a session file
strictly different from clean `cleanBobWhisperPair.1`. -/
theorem bug20_whisper_bridge :
    let inp := pqRecvInputs realPEParams bobStSkipped
      (wireWhisper :: cleanMsg20_0.inner) recvCoins1b
    let fs0 := initFsState (cliProcessInputs inp)
    let hops := recvWhisperOnlyHrmOps recvBug20Ops recvMutStoresSpqrOps
      (hrmStackMax recvBug20Ops recvMutStoresSpqrOps)
    cliExecPre (cliRunDom hops) (cliRunEval hops) (.recv (partyAddress .A))
      fs0.entries (keyToBytes32 recvCoins1b)
      (wireWhisper :: cleanMsg20_0.inner) ∧
    ∃ out fs,
      cliExecEval (cliRunEval hops) (.recv (partyAddress .A)) fs0
        (keyToBytes32 recvCoins1b) (wireWhisper :: cleanMsg20_0.inner) =
        .exited 0 out fs ∧
      fs (sessionFile (partyAddress .A)) ≠
        filesOf (inp.files ++ encodeDir realPEParams cleanBobWhisperPair.1)
          (sessionFile (partyAddress .A)) := by
  intro inp fs0 hops
  have hpair := validAddressPair_partyAddress
  have hdom' : PqxdhPartyInSpecDomainFor realPEParams (partyAddress .A)
      (partyAddress .B) bobStSkipped :=
    pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr bobStSkipped_inSpecDomain
  have hinp_eq : inp = pqInputsFor realPEParams (partyAddress .A)
      (partyAddress .B) bobStSkipped (.recv (partyAddress .A)) []
      (keyToBytes32 recvCoins1b) (wireWhisper :: cleanMsg20_0.inner) := by
    have h1 := LibsignalBinary.Proofs.Cli.AddressParamDefs.pqRecvInputsFor_partyAddress
      realPEParams bobStSkipped (wireWhisper :: cleanMsg20_0.inner) recvCoins1b
    change pqRecvInputs realPEParams bobStSkipped
      (wireWhisper :: cleanMsg20_0.inner) recvCoins1b = _
    rw [← h1]; rfl
  have hhlaws := cliProtocolFullLawsFor_holds
  have hdvr := dirValidRead_pqInputsFor (W := realPEParams)
    (aA := partyAddress .A) (aB := partyAddress .B) (st := bobStSkipped)
    (cmd := .recv (partyAddress .A)) (coins := keyToBytes32 recvCoins1b)
    (stdin := wireWhisper :: cleanMsg20_0.inner) hpair nil_dirs_bundle
    bundleFlat_nil
  have hstores_ev := storesEval_pqInputsFor hpair hdom'
    (cmd := .recv (partyAddress .A)) (coins := keyToBytes32 recvCoins1b)
    (stdin := wireWhisper :: cleanMsg20_0.inner) nil_dirs_bundle bundleFlat_nil
  have hres_own := hstores_ev.1
  have hpeer := hstores_ev.2.2.2.1
  have hload := evalLoadSession_pqInputsFor hhlaws hpair hdom'
    (cmd := .recv (partyAddress .A)) (coins := keyToBytes32 recvCoins1b)
    (stdin := wireWhisper :: cleanMsg20_0.inner) nil_dirs_bundle bundleFlat_nil
  have hload_eq : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalLoadSession
      recvMutStoresSpqrOps.sessDec fs0.entries [] aliceAddrName aliceAddrDev =
      some (some ([], some bobSkippedSd0)) := by
    have hsd : recvMutStoresSpqrOps.sessDec = cliStoresSpqrOps.sessDec := rfl
    rw [hsd]
    have h1 : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalLoadSession
        cliStoresSpqrOps.sessDec fs0.entries []
        (bytesOfString (addrOfParty (partyAddress .A) (partyAddress .B)
          bobStSkipped.party.other).name)
        (BitVec.ofNat 8 (addrOfParty (partyAddress .A) (partyAddress .B)
          bobStSkipped.party.other).device) =
        some (Option.map
          (fun p => ([], some (ProtoSessionData.ofSession
            (LibsignalBinary.Proofs.Cli.Spec.pqSessionOf p.1 p.2))))
          bobStSkipped.session) := by
      dsimp only [fs0]; rw [hinp_eq]; exact hload
    have hss : bobStSkipped.session =
        some (bobSkippedTriple.1, bobSkippedTriple.2.1) := rfl
    have hnm : bytesOfString (addrOfParty (partyAddress .A) (partyAddress .B)
        bobStSkipped.party.other).name = aliceAddrName := rfl
    have hdv : BitVec.ofNat 8 (addrOfParty (partyAddress .A) (partyAddress .B)
        bobStSkipped.party.other).device = aliceAddrDev := rfl
    have hbob : ProtoSessionData.ofSession
        (LibsignalBinary.Proofs.Cli.Spec.pqSessionOf bobSkippedTriple.1
          bobSkippedTriple.2.1) = bobSkippedSd0 := rfl
    rw [hss, hnm, hdv] at h1
    dsimp only [Option.map] at h1
    rw [hbob] at h1
    exact h1
  have hdom_dec := bug20_decSignal_dom bobStSkipped bobSkippedTriple.1
    bobSkippedTriple.2.1 bobSkippedSd0 rfl rfl rfl bobStSkipped_inSpecDomain
    bobSkippedSd0_ids_ok.1 bobSkippedSd0_ids_ok.2.1 bobSkippedSd0_cmk_check_bool
    bobSkippedSd0_spqrRecvNoHdrDom_bool hload_eq
  obtain ⟨pt, sd'', serBs, htry_eq, hser_eq, hfast_eq⟩ := bug20_tryDecrypt_ok
  have hser_le : serBs.length ≤ FS_SAFE_MAX_FILESIZE := by
    have hsb :=
      ((hdom_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [] (some bobSkippedSd0) hload_eq).2
        bobSkippedSd0 rfl).2.2.2.2.2.1 pt sd'' aliceIk0 htry_eq
    have hsb' : cliStoresSpqrOps.sessSerBounded [] (some sd'') := hsb
    have hser_val : serBs =
        LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeRecordStructure []
          (some sd'') := (Option.some.inj hser_eq).symm
    rw [hser_val]
    exact Nat.le_trans hsb'.2.2.2.1 (by
      unfold LibsignalBinary.Proofs.Protocol.SessionRecord1.FILE_CAP
        FS_SAFE_MAX_FILESIZE
      decide)
  -- Evaluate `ratchetDecSignalEval`
  have hdec_eval : ratchetDecSignalEval realCrypto.F realPqxdhPrims.K
      recvBug20Ops recvMutStoresSpqrOps fs0.entries cleanSm20_0 aliceAddrName
      aliceAddrDev bobAddrName bobAddrDev [] [] [] (keyToBytes32 recvCoins1b) =
      .ok (pt, [], [(aliceAddrName, aliceIk0.publicKey.serialize)],
        [(addressTextBytes aliceAddrName aliceAddrDev, serBs)]) := by
    unfold ratchetDecSignalEval
    rw [hload_eq]
    dsimp only
    rw [bobSkippedSd0_ids_ok.2.2.1, bobSkippedSd0_ids_ok.2.2.2]
    simp only [show ((4#32 == 0#32) : Bool) = false from rfl,
      Bool.false_eq_true, ↓reduceIte,
      show ((4#32 != (4#8 : BitVec 8).zeroExtend 32) : Bool) = false by decide]
    rw [htry_eq]
    dsimp only
    have hpeer_eq : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalPeerIdentity
        fs0.entries [] aliceAddrName = some (some aliceIk0) := by
      have hp1 : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalPeerIdentity
          fs0.entries []
          (bytesOfString (addrOfParty (partyAddress .A) (partyAddress .B)
            bobStSkipped.party.other).name) =
          some bobStSkipped.peerId := by
        dsimp only [fs0]; rw [hinp_eq]; exact hpeer
      have hnm : bytesOfString (addrOfParty (partyAddress .A) (partyAddress .B)
          bobStSkipped.party.other).name = aliceAddrName := rfl
      have hpid : bobStSkipped.peerId = some aliceIk0 := rfl
      rw [hnm, hpid] at hp1
      exact hp1
    rw [hpeer_eq]
    simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hse_f : recvMutStoresSpqrOps.sessEnc = sessEnc := rfl
    rw [hse_f, hser_eq]
    rfl
  -- Build `CommitStoresValid` & `fsView` via `commitStoresValid_and_fsView`
  let stStores : StoresState :=
    { identityOwn := [], signed := [], kyberOneTime := [],
      kyberLastResort := [], oneTime := [], pubDir := [],
      identityPeers := [(aliceAddrName, aliceIk0.publicKey.serialize)],
      sessions := [(addressTextBytes aliceAddrName aliceAddrDev, serBs)] }
  have hflat : LibsignalBinary.Proofs.Cli.MainBridge1.FlatTwoTierFiles
      (cliProcessInputs inp).files := by
    rw [hinp_eq]
    exact flatTwoTierFiles_pqInputsFor realPEParams hpair bobStSkipped
      (.recv (partyAddress .A)) bundleFlat_nil (keyToBytes32 recvCoins1b)
      (wireWhisper :: cleanMsg20_0.inner)
  have hst_bnd : LibsignalBinary.Proofs.Cli.MainBridge1.StoresCommitBounded
      stStores := by
    refine ⟨rfl, rfl, rfl,
      by simp [stStores, LibsignalBinary.Proofs.Cli.MainExecDefs.totalStoresEntries],
      fun kv hkv => ?_, nofun, nofun, nofun,
      fun kv hkv => ?_⟩
    · simp only [stStores, List.mem_singleton] at hkv; subst hkv
      exact ⟨LibsignalBinary.Proofs.Cli.MainBridge2.validStoreKey_validCliName
          (validCliAddress_of_pair hpair .A),
        by simp [PublicKey.serialize, FS_SAFE_MAX_FILESIZE]⟩
    · simp only [stStores, List.mem_singleton] at hkv; subst hkv
      exact ⟨LibsignalBinary.Proofs.Cli.MainBridge2.validStoreKey_validCliAddr
          (validCliAddress_of_pair hpair .A), hser_le⟩
  obtain ⟨hcv, _, hfsView⟩ := commitStoresValid_and_fsView (extraDirs := [])
    (by rw [hinp_eq]; rfl) nofun hflat hst_bnd
  -- Combine into `cliExecPre` + `cliExecEval`
  have hrun2 :
      cliRunDom hops fs0.entries (.recv aliceAddrName aliceAddrDev) {}
        (2#8 :: cleanMsg20_0.inner) (keyToBytes32 recvCoins1b) =
        (LibsignalBinary.Proofs.Cli.StoresDefs.DirValidRead fs0.entries [] []
            addressFileBytes ∧
          ∀ sm, SignalMessage.tryFrom protoSignalCodec cleanMsg20_0.inner =
              .ok sm →
            hops.decSignalDom fs0.entries sm aliceAddrName aliceAddrDev
              bobAddrName bobAddrDev [] [] [] (keyToBytes32 recvCoins1b)) ∧
      cliRunEval hops fs0.entries (.recv aliceAddrName aliceAddrDev) {}
        (2#8 :: cleanMsg20_0.inner) (keyToBytes32 recvCoins1b) =
        (match SignalMessage.tryFrom protoSignalCodec cleanMsg20_0.inner with
         | .error _ => .err
         | .ok sm =>
           match hops.decSignalEval fs0.entries sm aliceAddrName aliceAddrDev
               bobAddrName bobAddrDev [] [] [] (keyToBytes32 recvCoins1b) with
           | .panic => .panic | .err => .err
           | .ok (pt', c1, c2, c3) =>
             .ok ({ identityOwn := c1, identityPeers := c2, sessions := c3 },
               pt')) := by
    have hown : resolveOwnAddress? fs0.entries [] =
        some (bobAddrName, bobAddrDev) := by
      have ho1 : resolveOwnAddress? fs0.entries [] =
          some (bytesOfString (addrOfParty (partyAddress .A) (partyAddress .B)
            bobStSkipped.party).name,
            BitVec.ofNat 8 (addrOfParty (partyAddress .A) (partyAddress .B)
              bobStSkipped.party).device) := by
        dsimp only [fs0]; rw [hinp_eq]; exact hres_own
      have hbnm : bytesOfString (addrOfParty (partyAddress .A) (partyAddress .B)
          bobStSkipped.party).name = bobAddrName := rfl
      have hbdv : BitVec.ofNat 8 (addrOfParty (partyAddress .A) (partyAddress .B)
          bobStSkipped.party).device = bobAddrDev := rfl
      rw [hbnm, hbdv] at ho1
      exact ho1
    unfold cliRunDom cliRunEval; rw [hown]; exact ⟨rfl, rfl⟩
  have haA_n : bytesOfString (partyAddress .A).name = aliceAddrName := rfl
  have haA_d : BitVec.ofNat 8 (partyAddress .A).device = aliceAddrDev := rfl
  obtain ⟨hpre, hev⟩ := cliExec_valid_of_run (rd := cliRunDom hops)
    (re := cliRunEval hops) (.recv (partyAddress .A)) (partyAddress .A) fs0
    (keyToBytes32 recvCoins1b) (wireWhisper :: cleanMsg20_0.inner)
    (validCliAddress_of_pair hpair .A) rfl (by decide)
    (by dsimp only [LibsignalBinary.Proofs.Cli.MainBridge8.cmdWithinStdinCap]
        exact decide_eq_true cleanMsg20_0_cap)
    (by simp [LibsignalBinary.Proofs.Cli.MainBridge8.cmdIsSend])
    (by dsimp only [LibsignalBinary.Proofs.Cli.MainBridge8.cmdToCallVal,
          LibsignalBinary.Proofs.Cli.MainBridge8.cmdEffInput, wireWhisper]
        rw [haA_n, haA_d, hrun2.1]
        refine ⟨by dsimp only [fs0]; rw [hinp_eq]; exact hdvr.1 [] nofun,
          fun sm htf => ?_⟩
        rw [cleanSm20_0_eq] at htf; injection htf with h'; subst h'
        exact hdom_dec)
    (by intro st' out hok
        dsimp only [LibsignalBinary.Proofs.Cli.MainBridge8.cmdToCallVal,
          LibsignalBinary.Proofs.Cli.MainBridge8.cmdEffInput, wireWhisper] at hok
        rw [haA_n, haA_d, hrun2.2, cleanSm20_0_eq] at hok
        dsimp only [hops, recvWhisperOnlyHrmOps] at hok
        rw [hdec_eval] at hok
        injection hok with h'; rcases Prod.mk.inj h' with ⟨rfl, _⟩
        exact hcv)
  refine ⟨hpre, pt, fsView { fs0 with
      entries := LibsignalBinary.Proofs.Cli.MainExecDefs.commitStoresEntries
        fs0.entries stStores }, ?_, ?_⟩
  · rw [hev]
    dsimp only [LibsignalBinary.Proofs.Cli.MainBridge8.cmdToCallVal,
      LibsignalBinary.Proofs.Cli.MainBridge8.cmdEffInput, wireWhisper]
    rw [haA_n, haA_d, hrun2.2, cleanSm20_0_eq]
    dsimp only [hops, recvWhisperOnlyHrmOps]
    rw [hdec_eval]
  · change fsView ({ fs0 with
        entries := LibsignalBinary.Proofs.Cli.MainExecDefs.commitStoresEntries
          fs0.entries stStores }) (sessionFile (partyAddress .A)) ≠ _
    rw [hfsView, cleanBobWhisper_sessionFile_eq]
    have hfs_at : filesOf ((cliProcessInputs inp).files ++
        LibsignalBinary.Proofs.Cli.MainBridge1.storesChangesToFiles stStores)
        (sessionFile (partyAddress .A)) = some serBs := by
      have hpeerA : LibsignalBinary.Proofs.Cli.AddressParamDefs.ValidCliAddress
          (partyAddress .A) := validCliAddress_of_pair hpair .A
      have hcs_st := LibsignalBinary.Proofs.Cli.MainBridge1.cStringOfBytes_static
      obtain ⟨vd_id, vd_se, _, _, _, _, _⟩ :=
        LibsignalBinary.Proofs.Cli.MainBridge1.validComp_storeDirs
      have hn_id : normalizePath (AtomSep.cStringOfBytes
          (LibsignalBinary.Proofs.Cli.StoresDefs.dirEffectivePath
            LibsignalBinary.Proofs.Cli.StoresDefs.identitiesDirBytes
            aliceAddrName)) = ["identities", (partyAddress .A).name] := by
        rw [← haA_n]
        show normalizePath (AtomSep.cStringOfBytes
          (LibsignalBinary.Proofs.Cli.ParseDefs.pathBytes _ _)) = _
        rw [LibsignalBinary.Proofs.Cli.MainBridge1.cStringOfBytes_pathBytes,
          hcs_st.2.2.2.2.1,
          LibsignalBinary.Proofs.Cli.AddressParamDefs.cStringOfBytes_validCliName
            hpeerA]
        exact LibsignalBinary.Proofs.Cli.MainBridge1.normalizePath_pair vd_id
          (LibsignalBinary.Proofs.Cli.MainBridge2.validComp_validCliName_mb hpeerA)
      have hn_se : normalizePath (AtomSep.cStringOfBytes
          (LibsignalBinary.Proofs.Cli.StoresDefs.dirEffectivePath
            LibsignalBinary.Proofs.Cli.StoresDefs.sessionsDirBytes
            (addressTextBytes aliceAddrName aliceAddrDev))) =
          ["sessions", (partyAddress .A).text] := by
        rw [← haA_n, ← haA_d]
        show normalizePath (AtomSep.cStringOfBytes
          (LibsignalBinary.Proofs.Cli.ParseDefs.pathBytes _ _)) = _
        rw [LibsignalBinary.Proofs.Cli.MainBridge2.addressTextBytes_validCliAddress
            hpeerA,
          LibsignalBinary.Proofs.Cli.MainBridge1.cStringOfBytes_pathBytes,
          hcs_st.2.2.2.2.2.1,
          LibsignalBinary.Proofs.Cli.AddressParamDefs.cStringOfBytes_validCliAddress
            hpeerA]
        exact LibsignalBinary.Proofs.Cli.MainBridge1.normalizePath_pair vd_se
          (LibsignalBinary.Proofs.Cli.MainBridge2.validComp_validCliAddressText_mb
            hpeerA)
      have hkeysA : ∀ f ∈ (cliProcessInputs inp).files,
          FsEquiv.isCliFsKeyBool (normalizePath f.1) = true := by
        intro f hf
        change f ∈ inp.files at hf
        unfold inp pqRecvInputs CryptoVerification.SignalSession.pqInputs at hf
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false] at hf
        rcases hf with hf | rfl
        · exact (FsEquiv.encodeDir_keys_valid realPEParams bobStSkipped f hf).1
        · decide
      have hkeysB : ∀ f ∈
          LibsignalBinary.Proofs.Cli.MainBridge1.storesChangesToFiles stStores,
          FsEquiv.isCliFsKeyBool (normalizePath f.1) = true := by
        intro f hf
        unfold LibsignalBinary.Proofs.Cli.MainBridge1.storesChangesToFiles
          LibsignalBinary.Proofs.Cli.MainBridge1.dirChangesToFiles at hf
        dsimp only [stStores] at hf
        simp only [List.map_nil, List.nil_append, List.append_nil, List.map_cons,
          List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl
        · dsimp only; rw [hn_id]; rfl
        · dsimp only; rw [hn_se]; rfl
      have hkeyS : FsEquiv.isCliFsKeyBool
          (normalizePath (sessionFile (partyAddress .A))) = true := by
        rw [FsEquiv.norm_sessionFile]; rfl
      rw [FsEquiv.filesOf_append_cliKeys hkeysA hkeysB,
        FsEquiv.filesOf_eq_filesLookup hkeysB hkeyS]
      unfold LibsignalBinary.Proofs.Cli.MainBridge1.storesChangesToFiles
        LibsignalBinary.Proofs.Cli.MainBridge1.dirChangesToFiles
      dsimp only [stStores]
      simp only [List.map_nil, List.nil_append, List.append_nil, List.map_cons,
        FsEquiv.filesLookup_append]
      have hse_eq :
          (normalizePath (AtomSep.cStringOfBytes
            (LibsignalBinary.Proofs.Cli.StoresDefs.dirEffectivePath
              LibsignalBinary.Proofs.Cli.StoresDefs.sessionsDirBytes
              (addressTextBytes aliceAddrName aliceAddrDev))) ==
            normalizePath (sessionFile (partyAddress .A))) = true := by
        rw [hn_se, FsEquiv.norm_sessionFile]
        exact beq_self_eq_true _
      simp [FsEquiv.filesLookup, hse_eq]
    rw [hfs_at]
    have hne := bug20SessBytesFast_ne_clean
    rw [hfast_eq] at hne
    intro heq
    rw [heq] at hne
    simp at hne

end BugInjection.Proofs.Computational.Tier1a.WhisperRecvExec
