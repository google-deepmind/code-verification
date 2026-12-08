/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import VerifiedLibraries.MuslRust -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DropGlue -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.SynOpk.MdpCommon
public import BugInjection.Proofs.Computational.SynOpk.OuterDecryptPrekey
public import BugInjection.Proofs.Computational.SynOpk.Bug07Witness
public import BugInjection.Proofs.Computational.SynOpk.Bug07Atoms
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol2
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
import LibsignalBinary.Proofs.Cli.RatchetDefs
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Cli.SmallClonePool1
import LibsignalBinary.Proofs.Cli.SmallClonePool3
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.StoresDropSpe
import LibsignalBinary.Proofs.Cli.HandshakeBase
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a2
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3b1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2a
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyOuter

/-!
# Mutated `decrypt_prekey` Contract for `Synthetic/Bug07` (`SynOpk.Bug07DecryptPrekey`)

Verifies `Synthetic/Bug07`'s mutated `message_decrypt_prekey::{closure#0}` (`bug07MdpAtom`) and
outer `libsignal_cli_handshake::decrypt_prekey` (`bug07OuterAtom`) on the implicit-reject-MAC
domain `bug07DecPrekeyDom` (`bug07Hops`), with zero dependence on monolithic `CliHrmLoadedCtx`
or `CliHrmPlacement`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace BugInjection.Proofs.Computational.SynOpk.Bug07DecryptPrekey

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved AbiSpec AbiCallOk
  CodeAtomLoaded RODataAtomLoaded StackBelow stackBelow_free_uninit Reaches ReachesAt emp regsOwn
  ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToU128 ptsToUninit fdCredit fsEntries
  emp_sepConj sepConj_emp sepConj_comm sepConj_assoc sepConj_mono sepConj_mono_left
  sepConj_mono_right sepConj_elim_left sepConj_elim_right sepExists_intro sepExists_elim
  sepExists_mono pure_sepConj_intro_left pure_sepConj_elim_left sepImp_intro sepImp_mp
  pers_dup ptsTo_append ptsToUninit_add bupd_frame_r
)
open AtomSep.ObjLink (AtomId CodeAtom ObjDataAtom LinkPlacement roDataAtomLoaded_noRelocs)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (
  memcpyAtom memcpyUninitSpec memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
)
open VerifiedLibraries.RustStd (
  rustDeallocSym rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
)
open CryptoGames.LibsignalSession (PublicKey IdentityKey SignalMessage MessageType)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open CryptoVerification.SignalSession (realCrypto realPqxdhPrims)
open LibsignalBinary.Generated.Cli (
  cst8Atom
  lanon_003f00a79e91920624d59726495b7b90_46Atom
  lanon_003f00a79e91920624d59726495b7b90_47Atom
  lanon_003f00a79e91920624d59726495b7b90_48Atom
  lanon_003f00a79e91920624d59726495b7b90_49Atom
  lanon_003f00a79e91920624d59726495b7b90_51Atom
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.Placement (maxLogLevelFilterSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord resultOkNeg2Word speTagBaseWord isSpeStringTag SpeRuntimeVal
  SignalProtocolErrorValOwn SignalProtocolErrorAnyOwn
  RustVecU8Own RustVecU8SliceOwn RustVecVecU8Own
  PublicKeyAt IdentityKeyAt ProtoChainData ProtoChainOwn ProtoChainSliceOwn VecProtoChainOwn
  OptProtoChainOwn ProtoPendingPreKeyData OptPendingPreKeyOwn ProtoPendingKyberData
  OptPendingKyberOwn ProtoSessionData SessionStructureOwn OptSessionStructureOwn
  SessionRecordRawOwn SignalMessageOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.DropGlue (
  dropGlueSessionStructureSpec dropGlueSessionStructureSpec_frameX16
  dropGlueSessionStructureSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.AutoCliTransfer (
  PlRemap ctx_codeAtomLoaded_of_checkTwin ctx_roDataAtomLoaded_of_checkTwin
  abiCallOk_of_twin_entry
)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges handshakeDecryptPrekeySpec)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (handshakeDecryptPrekeySym)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  addressTextBytes CliAddressRef CliAddressOwn PreKeySignalMessageOwn
  PollReadyUnitResultOwn PollReadyVecResultOwn DirOwn CliHwStorageInv
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (
  decodeIdentityKey BoxSliceRegsOwn PromoteMatchingResultOwn RemoteIkResultOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (
  publicKeySerializeSpec_frameX16 publicKeySerializeSpec_frameX30
  publicKeyEqSpec_frameX16 publicKeyEqSpec_frameX30
  cliAddressOwn_to_protocolAddressOwn protocolAddressOwn_to_cliAddressOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol2 (
  sessionRecordPromoteMatchingSpec_frameX16 sessionRecordPromoteMatchingSpec_frameX30
  sessionStateRemoteIkSpec_frameX16 sessionStateRemoteIkSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (
  rawVecGrowOneSpec_frameX16 rawVecGrowOneSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  sessionStoreVtAtom identityStoreVtAtom preKeyStoreVtAtom signedPreKeyStoreVtAtom
  kyberPreKeyStoreVtAtom loadSessionSym storeSessionSym saveIdentitySym isTrustedIdentitySym
  loadSessionFutVtAtom isTrustedIdentityFutVtAtom saveIdentityFutVtAtom storeSessionFutVtAtom
  cliDropGlueGetIdentityClosureAtom StoresTraitVtablesLoaded noopRetSpec
  noopRetSpec_frameX16 noopRetSpec_frameX30 dirUpsert DirValidRead
  identitiesDirBytes sessionsDirBytes evalPeerIdentity evalLoadSession
  LoadSessionPollResultOwn PollReadyBoolResultOwn BoxedFuture24AddrOwn BoxedFuture32Ptr3Own
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (
  loadSessionSpec isTrustedIdentitySpec saveIdentitySpec storeSessionSpec boxed24AddrTraitSpec
  boxed32Ptr3TraitSpec isTrustedIdentityPollSpec saveIdentityPollSpec storeSessionPollSpec
  isTrustedIdentitySpec_frameX16 isTrustedIdentitySpec_frameX30
  boxed24AddrTraitSpec_frameX16 boxed24AddrTraitSpec_frameX30
  boxed32Ptr3TraitSpec_frameX16 boxed32Ptr3TraitSpec_frameX30
  loadSessionPollSpec_frameX16 loadSessionPollSpec_frameX30
  isTrustedIdentityPollSpec_frameX16 isTrustedIdentityPollSpec_frameX30
  saveIdentityPollSpec_frameX16 saveIdentityPollSpec_frameX30
  storeSessionPollSpec_frameX16 storeSessionPollSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliExtStoresSpqr)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliProtocolOps cliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (
  shiftAtomAddr shiftAtomPl checkSubCodeAtom
)
open LibsignalBinary.Proofs.Cli.RatchetDefs (
  vecU8ClonePhysCost vecU8CloneSlotsCost amortizedProtoChainClonePhys
  amortizedProtoChainCloneSlots amortizedOptChainClonePhys amortizedOptChainCloneSlots
  amortizedVecChainClonePhys amortizedVecChainCloneSlots
  amortizedChainSliceClonePhys amortizedChainSliceCloneSlots
  optPendingPreKeyClonePhysCost optPendingPreKeyCloneSlotsCost
  optPendingKyberClonePhysCost optPendingKyberCloneSlotsCost
  amortizedSessionClonePhysCost amortizedSessionCloneSlotsCost
  ProtoChainCloneBounded SessionStructureCloneBounded
  mallocPhysCost_le_linear mallocSlotsCost_le_const
)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (pure_eq_emp ptsToU64_pair_eq RelocAt reloc_pair)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_in_rt_ctx reaches_merge_uninit reaches_forget_vecHdr24
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (
  RelocHead reloc_u64 reloc_ptsTo_len relocHead_of_word_tail relocHead_exists
  relocHead_frame_r relocHead_pair relocAt_of_relocHead IsVecCapWord relocHead_sessionStructure
  relocHead_speAny leBytes128_word128_exact split_ptsTo_word64 split_ptsTo_word128
  reaches_materialize_uninit reaches_blr_call
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (reaches_forget_ptsTo_len reaches_forget_u64)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0
  word128OfBytesLE_leBytes128_pair_16 ptsToU128_pair_eq reaches_apply_sub ss_cap_ne_neg1
  sessionStructure_peek_cap
)
open LibsignalBinary.Proofs.Cli.SmallClonePool1 (SMALL_POOL_ENTRY_PHYS SMALL_POOL_ENTRY_SLOTS)
open LibsignalBinary.Proofs.Cli.SmallClonePool3 (
  amortizedProtoChainCloneSpec_frameX16 amortizedProtoChainCloneSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (reaches_bind_framed)
open LibsignalBinary.Proofs.Cli.StoresDropSpe (
  dropGlueSpeValSpec dropGlueSpeAnySpec dropGlueSpeAnySpec_frameX16 dropGlueSpeAnySpec_frameX30
  handshake_drop_glue_spe_val_raw_ok
)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  handshakeDecryptPrekeyAtom messageDecryptPrekeyClosureAtom dropGlueProcessPrekeyImplAtom
  tryDecryptFromRecordClosureAtom handshakeDropGlueSpeAtom handshakeDropGlueSpeJtAtom
  dropGlueProcessPrekeyImplNoopSpec dropGlueProcessPrekeyImplNoopSpec_frameX16
  dropGlueProcessPrekeyImplNoopSpec_frameX30 tryDecryptFromRecordClosureSpec
  tryDecryptFromRecordClosureSpec_frameX16 tryDecryptFromRecordClosureSpec_frameX30
  reaches_pure_4th
)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (
  reaches_forget_ptsTo reaches_mat_uninit reaches_contradict_false
  ofNat64_toNat ofNat64_eq_zero_iff ofNat64_add_one_ne_zero reaches_strip_alloc_pure
  reloc_vecU8 reloc_protoChain ClonedVecParts clonedVecParts_nonempty pack_rustVecU8Src
  max_malloc_req_lt_pow63 alloc_u8_pure memcpy_u8_pure
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (
  TryDecryptWithStateBounded tryDecryptWithStateSpec tryDecryptWithStateSpec_frameX16
  tryDecryptWithStateSpec_frameX30 tryDecryptPhysCost tryDecryptSlotsCost tryDecryptStackNeed
  evalTryDecryptWithState
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (
  SessionTargetReady MdpSavedRegs SimdV10To15Eq simdV10To15Eq_refl simdV10To15Eq_step
  BoxedFutRawOwn boxedFut24Addr_to_raw boxedFut32Trust_to_raw boxedFut32Ptr3_to_raw
  evalTryDecryptWithState_dev32_eq handshakeDecPrekeyPhys handshakeDecPrekeySlots
  handshakeDecPrekeyStack tryDecryptPhysCost_le_linear tryDecryptSlotsCost_le_const
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (
  MdpArgs MdpArgsValid MdpWakerCtx simdV10To15Eq_upd split_ptsTo_word32
  split_tail40_for_exit HasCtx StripMdpSub forget_ptsTo_len merge_uninit_eq
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (
  MdpArgsBlock regIdWord ptsToU32_regIds_eq Words96At Pairs96At Words104At ptsTo_eq_words96
  ptsTo_eq_pairs96 ptsTo_eq_words104 ptsToU32_pair_eq readSlice8_leBytes32_pair
  word32_leBytes32_pair_0 word32_leBytes32_pair_4 uninit_merge reaches_forget_at reaches_merge_at
  unpack_rustVecU8_nonempty repack_vec_nonempty protoChain_peek_cap pksm_peek_msgVer
  ppkIdBytes ppkIdField_eq_u32_pair ClonedOptPpkParts ClonedOptPkpParts
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a1 (
  reaches_forget_argsBlock repack_tail36_3558 split_ptsTo_48_q3
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a2 (uninit_merge_off)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3b1 (split_vec24_4_16_4)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 (
  regs_eq_of_fields cs_of_fields readSlice16_leBytes64_pair word64_leBytes64_pair_0
  word64_leBytes64_pair_8 zext128_trunc64 neg1_add1_ne_zero neg2_add2_ne_zero neg3_add3_ne_zero
  split_uninit reaches_pers_extract reaches_bupd_sub reaches_with_fut_vt sepImp_mp_swap
  split_tail40_words5 split_u64_1_4_2_1 ptsToU32_pair_u64
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2a (
  split_ptsTo_32_4_2_8_8_8_2 reaches_forget_u32 reaches_forget_u16
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyOuter (
  MdpFutureInitOwn MdpWakerCtxOwn MdpEnvOwn MdpClosureReadyPost messageDecryptPrekeyClosureStack
)
open BugInjection.Proofs.Computational.SynOpk.Ops (synOpkProtocolOps)
open BugInjection.Proofs.Computational.SynOpk.MdpCommon (
  PromotedCloneShape memcpy_uninit_of_code SynOpkPoolFor SynOpkPool
  liftSubSymOk liftSubAtomOk reaches_with_sub exit_sub pack_cloned_ss
)
open BugInjection.Proofs.Computational.SynOpk.OuterDecryptPrekey (
  mdpClosureSpecFor outer_decrypt_prekey_564_ok
)
open BugInjection.Proofs.Computational.SynOpk.Bug07Witness (
  bug07DecPrekeyDom bug07DecPrekeyEval bug07Hops
)
open BugInjection.Proofs.Computational.SynOpk.Bug07Atoms (
  bug07OuterAtom bug07MdpAtom bug07WakerVtId bug07TryDecryptId bug07TryDecRecAtom bug07TryDecRecId
  bug07ChainCloneId bug07DropSsId bug07DropSpeAtom bug07DropSpeId bug07DropSpeJtAtom
  bug07DropPpiAtom bug07DropPpiId bug07Lanon20Atom bug07Lanon20Id
  bug07Cst16Off40Atom bug07Cst16Off40Id cleanHsDropSsId cleanHsWakerVtId
  bug07OuterRemap bug07OuterAtom_twin_ok bug07DropSpeRemap bug07DropSpeAtom_twin_ok
  bug07DropSpeJtAtom_twin_ok
  b07Win0000Atom b07Win0000Atom_ok b07Win01c0Atom b07Win01c0Atom_ok
  b07Win030cAtom b07Win030cAtom_ok b07Win0378Atom b07Win0378Atom_ok
  b07Win0600Atom b07Win0600Atom_ok b07Win0de0Atom b07Win0de0Atom_ok
  b07Win13c0Atom b07Win13c0Atom_ok b07Win1660Atom b07Win1660Atom_ok
  b07Win17e0Atom b07Win17e0Atom_ok b07Win193cAtom b07Win193cAtom_ok
  b07Win2b10Atom b07Win2b10Atom_ok b07Win2c5cAtom b07Win2c5cAtom_ok
  b07Win32a0Atom b07Win32a0Atom_ok b07Win3430Atom b07Win3430Atom_ok
  b07Win35b8Atom b07Win35b8Atom_ok
)

attribute [local irreducible] CliHwStorageInv mallocPhysCost mallocSlotsCost
  amortizedSessionClonePhysCost amortizedSessionCloneSlotsCost RuntimeLoadedCtx

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  noopRetSpec_frameX16 noopRetSpec_frameX30
  isTrustedIdentitySpec_frameX16 isTrustedIdentitySpec_frameX30
  boxed24AddrTraitSpec_frameX16 boxed24AddrTraitSpec_frameX30
  boxed32Ptr3TraitSpec_frameX16 boxed32Ptr3TraitSpec_frameX30
  loadSessionPollSpec_frameX16 loadSessionPollSpec_frameX30
  isTrustedIdentityPollSpec_frameX16 isTrustedIdentityPollSpec_frameX30
  saveIdentityPollSpec_frameX16 saveIdentityPollSpec_frameX30
  storeSessionPollSpec_frameX16 storeSessionPollSpec_frameX30
  publicKeySerializeSpec_frameX16 publicKeySerializeSpec_frameX30
  publicKeyEqSpec_frameX16 publicKeyEqSpec_frameX30
  sessionRecordPromoteMatchingSpec_frameX16 sessionRecordPromoteMatchingSpec_frameX30
  sessionStateRemoteIkSpec_frameX16 sessionStateRemoteIkSpec_frameX30
  rawVecGrowOneSpec_frameX16 rawVecGrowOneSpec_frameX30
  amortizedProtoChainCloneSpec_frameX16 amortizedProtoChainCloneSpec_frameX30
  tryDecryptWithStateSpec_frameX16 tryDecryptWithStateSpec_frameX30
  dropGlueSessionStructureSpec_frameX16 dropGlueSessionStructureSpec_frameX30
  dropGlueSpeAnySpec_frameX16 dropGlueSpeAnySpec_frameX30
  dropGlueProcessPrekeyImplNoopSpec_frameX16 dropGlueProcessPrekeyImplNoopSpec_frameX30
  tryDecryptFromRecordClosureSpec_frameX16 tryDecryptFromRecordClosureSpec_frameX30
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0
  word128OfBytesLE_leBytes128_pair_16 readSlice16_leBytes64_pair
  word64_leBytes64_pair_0 word64_leBytes64_pair_8 zext128_trunc64
  readSlice8_leBytes32_pair word32_leBytes32_pair_0 word32_leBytes32_pair_4

/-! ## 1. Narrow Helpers, Twin Contracts, & Sub-Atom Combinators -/

private theorem vt_load_session_of {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ StoresTraitVtablesLoaded pl) :
    ctx ⊢ ptsToU64 (pl.atomAddr sessionStoreVtAtom.id + 24#64) .discarded
      (pl.symAddr loadSessionSym) :=
  Entails.trans h (by
    unfold StoresTraitVtablesLoaded; dsimp only
    exact pure_sepConj_elim_left fun _ => by sep_cancel)

private theorem vt_store_session_of {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ StoresTraitVtablesLoaded pl) :
    ctx ⊢ ptsToU64 (pl.atomAddr sessionStoreVtAtom.id + 32#64) .discarded
      (pl.symAddr storeSessionSym) :=
  Entails.trans h (by
    unfold StoresTraitVtablesLoaded; dsimp only
    exact pure_sepConj_elim_left fun _ => by sep_cancel)

private theorem vt_save_id_of {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ StoresTraitVtablesLoaded pl) :
    ctx ⊢ ptsToU64 (pl.atomAddr identityStoreVtAtom.id + 40#64) .discarded
      (pl.symAddr saveIdentitySym) :=
  Entails.trans h (by
    unfold StoresTraitVtablesLoaded; dsimp only
    exact pure_sepConj_elim_left fun _ => by sep_cancel)

private theorem vt_is_trusted_id_of {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ StoresTraitVtablesLoaded pl) :
    ctx ⊢ ptsToU64 (pl.atomAddr identityStoreVtAtom.id + 48#64) .discarded
      (pl.symAddr isTrustedIdentitySym) :=
  Entails.trans h (by
    unfold StoresTraitVtablesLoaded; dsimp only
    exact pure_sepConj_elim_left fun _ => by sep_cancel)

private theorem b07_drop_ppi_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (selfPtr : BitVec 64) (dq : Dfrac) (st : BitVec 8)
    (hcode : ctx ⊢ CodeAtomLoaded bug07DropPpiAtom pl) :
    AbiCallOk onExit (pl.atomAddr bug07DropPpiId) ctx
      (dropGlueProcessPrekeyImplNoopSpec selfPtr dq st) := by
  have _ := hcode
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [dropGlueProcessPrekeyImplNoopSpec]
  refine reaches_pure_4th fun ⟨hx0, hst⟩ => ?_
  subst hx0
  have hcases : st = 0#8 ∨ st = 1#8 ∨ st = 2#8 := by
    have : st.toNat = 0 ∨ st.toNat = 1 ∨ st.toNat = 2 := by omega
    rcases this with h | h | h
    · left; exact BitVec.eq_of_toNat_eq h
    · right; left; exact BitVec.eq_of_toNat_eq h
    · right; right; exact BitVec.eq_of_toNat_eq h
  rcases hcases with rfl | rfl | rfl <;>
    (sym_stack_alloc 48; sym_steps; sym_stack_free; sym_ret)

private theorem ptsTo_pair64_split (p a b : BitVec 64) :
    ptsTo p .full (leBytes64 a ++ leBytes64 b) =
      (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) :=
  (ptsToU64_pair_eq p a b).symm

private theorem ptsTo_quad64_split (p a b c d : BitVec 64) :
    ptsTo p .full (leBytes64 a ++ leBytes64 b ++ (leBytes64 c ++ leBytes64 d)) =
      (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b ∗
        ptsToU64 (p + 16#64) .full c ∗ ptsToU64 (p + 24#64) .full d) := by
  have ha := ptsTo_append (addr := p) (dq := .full)
    (bs1 := leBytes64 a ++ leBytes64 b) (bs2 := leBytes64 c ++ leBytes64 d) (by simp)
  simp only [List.length_append, show ∀ x, (leBytes64 x).length = 8 by simp, Nat.reduceAdd] at ha
  rw [ha, ptsTo_pair64_split, ptsTo_pair64_split, BitVec.add_assoc, sepConj_assoc]
  rfl

private theorem word64_cons_trunc8 {b : BitVec 8} (tl : List (BitVec 8)) (h : 7 ≤ tl.length) :
    (word64OfBytesLE (b :: tl) 0).truncate 8 = b := by
  have h1 := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := b :: tl) (off := 0) (by simp; omega)
  have h2 : (leBytes64 (word64OfBytesLE (b :: tl) 0)).head? =
      some ((word64OfBytesLE (b :: tl) 0).truncate 8) := rfl
  rw [h1, List.drop_zero] at h2
  injection h2 with heq; exact heq.symm

private def listNatSum : List Nat → Nat
  | [] => 0
  | n :: ns => n + listNatSum ns

private def UninitSegments (base : BitVec 64) : List Nat → SepProp
  | [] => emp
  | [n] => ptsToUninit base n
  | n :: ns => ptsToUninit base n ∗ UninitSegments (base + BitVec.ofNat 64 n) ns

private theorem ptsToUninit_eq_segments {base : BitVec 64} (ns : List Nat)
    (hb : listNatSum ns ≤ 2 ^ 64 := by decide) (h1 : ns ≠ [] := by decide) :
    ptsToUninit base (listNatSum ns) = UninitSegments base ns := by
  induction ns generalizing base with
  | nil => exact False.elim (h1 rfl)
  | cons n ns ih =>
    cases ns with
    | nil => simp only [listNatSum, Nat.add_zero, UninitSegments]
    | cons m ms =>
      dsimp only [listNatSum] at hb ⊢
      dsimp only [UninitSegments]
      rw [split_uninit base n (m + listNatSum ms) (n + (m + listNatSum ms)) rfl (by omega)]
      have hih := ih (base := base + BitVec.ofNat 64 n) (by dsimp only [listNatSum]; omega) (List.cons_ne_nil m ms)
      dsimp only [listNatSum] at hih
      rw [hih]

private theorem b07_try_dec_rec_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded bug07TryDecRecAtom pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl) :
    AbiCallOk onExit (pl.atomAddr bug07TryDecRecId) ctx
      tryDecryptFromRecordClosureSpec := by
  have hlog_pts : ctx ⊢ ptsToU64 (pl.symAddr maxLogLevelFilterSym) .discarded 0#64 := hlog
  apply AbiCallOk.mono_ctx (Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hcode hlog_pts))
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [tryDecryptFromRecordClosureSpec]
  sym_stack_alloc 432
  sym_steps
  sym_stack_free
  sym_ret

private theorem b07_drop_spe_any_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (selfPtr : BitVec 64) (pa sa : Nat)
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded bug07DropSpeAtom pl)
    (hjt : ctx ⊢ RODataAtomLoaded bug07DropSpeJtAtom pl)
    (hdealloc : ∀ ptr req, AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (LibsignalBinary.Proofs.Cli.RatchetDrop1.freeBlockNoRefundSpec
        m.Heap m.Block ptr req pa sa m.freeStackNeed)) :
    AbiCallOk onExit (pl.atomAddr bug07DropSpeId) ctx
      (dropGlueSpeAnySpec m.Heap m.Block selfPtr pa sa m.freeStackNeed) := by
  have hval : ∀ rv, AbiCallOk onExit (pl.atomAddr bug07DropSpeId) ctx
      (dropGlueSpeValSpec m.Heap m.Block selfPtr rv pa sa m.freeStackNeed) := fun rv =>
    abiCallOk_of_twin_entry (m := bug07DropSpeRemap) (aSrc := bug07DropSpeAtom)
      (aDst := handshakeDropGlueSpeAtom) (by decide)
      (handshake_drop_glue_spe_val_raw_ok (pl := bug07DropSpeRemap.apply pl)
        (bug07DropSpeRemap.liftMallocng m) selfPtr rv pa sa
        (bug07DropSpeRemap.apply_no_veneers hno_ven)
        (ctx_codeAtomLoaded_of_checkTwin hcode bug07DropSpeAtom_twin_ok)
        (ctx_roDataAtomLoaded_of_checkTwin hjt bug07DropSpeJtAtom_twin_ok)
        hdealloc)
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [dropGlueSpeAnySpec]
  sym_open_inv [SignalProtocolErrorAnyOwn]
  have hcall := hval rv rb0 (32 + m.freeStackNeed) hsp0 (Nat.le_refl _)
  dsimp only [dropGlueSpeValSpec] at hcall
  exact Reaches.mono_pre (by rw [pure_eq_emp ‹rb0.x0 = selfPtr›, emp_sepConj]; sep_frame) hcall

private theorem b07_with_maxLog {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P R : SepProp} [SepPersistent ctx] {pc : BitVec 64} {post : BitVec 64 → SepProp}
    (subAtom : CodeAtom) (baseOff : Nat) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hperm : P ⊢ ctx ∗ R)
    (hk : Reaches onExit pc
      (ctx ∗ ptsToU64 ((shiftAtomPl pl bug07MdpAtom.id subAtom.id baseOff).symAddr maxLogLevelFilterSym)
        .discarded 0#64 ∗ R) post) :
    Reaches onExit pc P post := by
  have hdup : ctx ⊢ ctx ∗ ptsToU64
      ((shiftAtomPl pl bug07MdpAtom.id subAtom.id baseOff).symAddr maxLogLevelFilterSym)
      .discarded 0#64 :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right ctx hlog)
  exact Reaches.mono_pre (Entails.trans hperm
    (Entails.trans (sepConj_mono_left R hdup) (by rw [sepConj_assoc]; exact Entails.rfl))) hk

private theorem b07_with_rodata {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P R : SepProp} [SepPersistent ctx] {pc : BitVec 64} {post : BitVec 64 → SepProp}
    (subAtom : CodeAtom) (baseOff : Nat) (d : ObjDataAtom) (hd_ne : d.id ≠ subAtom.id)
    (hro : ctx ⊢ RODataAtomLoaded d pl) (hperm : P ⊢ ctx ∗ R)
    (hnorel : d.relocs = [] := by decide) (hlen : d.bytes.length = d.size := by decide)
    (hk : Reaches onExit pc
      (ctx ∗ ptsTo ((shiftAtomPl pl bug07MdpAtom.id subAtom.id baseOff).atomAddr d.id)
        .discarded d.bytes ∗ R) post) :
    Reaches onExit pc P post := by
  have haddr : (shiftAtomPl pl bug07MdpAtom.id subAtom.id baseOff).atomAddr d.id = pl.atomAddr d.id := by
    simp [shiftAtomPl, shiftAtomAddr, hd_ne]
  have hpts : RODataAtomLoaded d pl ⊢ ptsTo (pl.atomAddr d.id) .discarded d.bytes :=
    roDataAtomLoaded_noRelocs (hnorel := hnorel) (hlen := hlen)
  have hdup : ctx ⊢ ctx ∗ ptsTo (pl.atomAddr d.id) .discarded d.bytes :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right ctx (Entails.trans hro hpts))
  rw [haddr] at hk
  exact Reaches.mono_pre (Entails.trans hperm
    (Entails.trans (sepConj_mono_left R hdup) (by rw [sepConj_assoc]; exact Entails.rfl))) hk

macro "b07_exit_to " c:term:max targetOff:term : tactic =>
  `(tactic| (apply exit_sub bug07MdpAtom.id $c $targetOff
             on_goal 1 => (dsimp only [shiftAtomPl, shiftAtomAddr]
                           simp only [BEq.rfl, ↓reduceIte, BitVec.sub_eq_add_neg,
                             BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
                           first | rfl | bv_omega)))

private theorem b07_relocHead_sessionRecordRawOwn
    (block : BitVec 64 → Nat → SepProp) (prev : List (List (BitVec 8)))
    (curr : Option ProtoSessionData) :
    RelocHead (fun p => SessionRecordRawOwn block p .full prev curr) 360 IsVecCapWord := by
  have hvec : RelocHead (fun p => RustVecVecU8Own block p .full prev) 16 IsVecCapWord := by
    unfold RustVecVecU8Own
    refine relocHead_exists fun cap => relocHead_exists fun bufPtr => ?_
    intro src dst hdst; simp only [↓reduceIte]
    refine pure_sepConj_elim_left fun ⟨_, hle, hc63, hc24, hne, hal, hbnd⟩ => ?_
    have hw0 : IsVecCapWord (BitVec.ofNat 64 cap) := by
      unfold IsVecCapWord vecNoneNicheWord resultOkNeg2Word; refine ⟨?_, ?_, ?_⟩ <;> bv_omega
    let HeapRest := (if cap = 0 then emp else
      RustVecU8SliceOwn block bufPtr .full prev ∗
      (ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * prev.length)) (24 * (cap - prev.length)) ∗
        block bufPtr (24 * cap)))
    have hp := relocHead_frame_r HeapRest
      (relocHead_of_word_tail hw0
        (reloc_pair (reloc_u64 .full bufPtr) (reloc_u64 .full (BitVec.ofNat 64 prev.length))))
      src dst hdst
    dsimp only [HeapRest] at hp; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp
    refine Entails.trans (by sep_perm)
      (Entails.trans hp (sepExists_mono fun w0 => sepExists_mono fun bs16 => ?_))
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
    rw [pure_eq_emp ⟨hdst, hle, hc63, hc24, hne, hal, hbnd⟩, emp_sepConj]
    exact Entails.trans (sepImp_mp _ _) (by sep_perm)
  have hopt : RelocAt (fun q => OptSessionStructureOwn block q .full curr) .full 344 := by
    cases curr with
    | none =>
      intro src dst hdst; dsimp only [OptSessionStructureOwn]
      refine sepExists_elim fun t336 => pure_sepConj_elim_left fun ⟨_, hl⟩ => ?_
      have hp := reloc_pair (reloc_u64 .full vecNoneNicheWord)
        (reloc_ptsTo_len .full t336 336 hl) src dst hdst
      dsimp only at hp
      refine Entails.trans hp
        (sepExists_mono fun bs => sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
      refine Entails.trans (sepImp_mp _ _) (Entails.trans ?_ (sepExists_intro _ t336))
      rw [pure_eq_emp ⟨hdst, hl⟩, emp_sepConj]; exact Entails.rfl
    | some sd => exact relocAt_of_relocHead (relocHead_sessionStructure block sd)
  intro src dst hdst; dsimp only [SessionRecordRawOwn]
  refine pure_sepConj_elim_left fun _ => ?_
  have hp := relocHead_pair hvec hopt (by decide) src dst hdst
  dsimp only at hp; simp only [show BitVec.ofNat 64 (8 + 16) = 0x18#64 from rfl] at hp
  refine Entails.trans hp (sepExists_mono fun w0 => sepExists_mono fun bs360 => ?_)
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
  rw [pure_eq_emp hdst, emp_sepConj]; exact sepImp_mp _ _

@[local simp] private theorem leBytes128_word128_pair64 (x y : BitVec 64) :
    leBytes128 (word128OfBytesLE (leBytes64 x ++ leBytes64 y) 0) = leBytes64 x ++ leBytes64 y := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp), List.drop_zero,
    List.take_of_length_le (by simp)]

@[local simp] private theorem setWidth64_append64 (b a : BitVec 64) :
    BitVec.setWidth 64 (b ++ a) = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hi, decide_true, Bool.true_and,
    ↓reduceIte]

@[local simp] private theorem truncate64_append64 (b a : BitVec 64) :
    (b ++ a).truncate 64 = a := setWidth64_append64 b a

@[local simp] private theorem leBytes128_append64 (b a : BitVec 64) :
    leBytes128 (b ++ a) = leBytes64 a ++ leBytes64 b := by
  have h : word128OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = b ++ a := by simp
  rw [← h, leBytes128_word128_pair64]

@[local simp] private theorem word128_quad64_16_r (a b c d : BitVec 64) :
    word128OfBytesLE (leBytes64 a ++ (leBytes64 b ++ (leBytes64 c ++ leBytes64 d))) 16 =
      word128OfBytesLE (leBytes64 c ++ leBytes64 d) 0 := by
  have h : leBytes128
      (word128OfBytesLE (leBytes64 a ++ (leBytes64 b ++ (leBytes64 c ++ leBytes64 d))) 16) =
      leBytes64 c ++ leBytes64 d := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp), ← List.append_assoc,
      List.drop_append_of_le_length (by simp)]
    change (List.drop 0 (leBytes64 c ++ leBytes64 d)).take 16 = leBytes64 c ++ leBytes64 d
    rw [List.drop_zero, List.take_of_length_le (by simp)]
  simpa only [AtomSep.Pure.word128OfBytesLE_leBytes128, leBytes128_word128_pair64] using
    congrArg (fun bs => word128OfBytesLE bs 0) h

@[local simp] private theorem word128_pair64_trunc64 (a b : BitVec 64) :
    (word128OfBytesLE (leBytes64 a ++ leBytes64 b) 0).truncate 64 = a := by simp

@[local simp] private theorem zext64_trunc32 (x : BitVec 32) :
    (x.zeroExtend 64).truncate 32 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, hi, show i < 64 by omega, decide_true, Bool.true_and]

@[local simp] private theorem zext64_trunc8 (x : BitVec 8) :
    (x.zeroExtend 64).truncate 8 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, hi, show i < 64 by omega, decide_true, Bool.true_and]

private theorem simd_after_call {r0 r1 r2 r3 r4 : MachineRegs}
    (h : SimdV10To15Eq r0 r1) (hcs : CalleeSavedPreserved r2 r3)
    (a10 : r2.simd.v10 = r1.simd.v10 := by rfl) (a11 : r2.simd.v11 = r1.simd.v11 := by rfl)
    (a12 : r2.simd.v12 = r1.simd.v12 := by rfl) (a13 : r2.simd.v13 = r1.simd.v13 := by rfl)
    (a14 : r2.simd.v14 = r1.simd.v14 := by rfl) (a15 : r2.simd.v15 = r1.simd.v15 := by rfl)
    (b10 : r4.simd.v10 = r3.simd.v10 := by rfl) (b11 : r4.simd.v11 = r3.simd.v11 := by rfl)
    (b12 : r4.simd.v12 = r3.simd.v12 := by rfl) (b13 : r4.simd.v13 = r3.simd.v13 := by rfl)
    (b14 : r4.simd.v14 = r3.simd.v14 := by rfl) (b15 : r4.simd.v15 = r3.simd.v15 := by rfl) :
    SimdV10To15Eq r0 r4 :=
  simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd h a10 a11 a12 a13 a14 a15) hcs)
    b10 b11 b12 b13 b14 b15

private theorem decodeIdentityKey_serialize (ik : IdentityKey) :
    decodeIdentityKey ik.serialize = .ok ik := by
  rcases ik with ⟨⟨⟨bs, h32⟩⟩⟩
  have hpk : PublicKey.deserialize (PublicKey.mk ⟨bs, h32⟩).serialize = .ok (PublicKey.mk ⟨bs, h32⟩) := by
    unfold PublicKey.deserialize PublicKey.serialize
    simp only [List.Vector.toList, ne_eq, not_true_eq_false, ↓reduceIte, h32, Nat.le_refl]
    exact congrArg Except.ok (congrArg PublicKey.mk (Subtype.ext (List.take_of_length_le (Nat.le_of_eq h32))))
  simp only [decodeIdentityKey, IdentityKey.serialize, hpk, Except.map]

private theorem identityKey_serialize_isEmpty (ik : IdentityKey) :
    ik.serialize.isEmpty = false := by
  simp [IdentityKey.serialize, PublicKey.serialize]

private theorem leBytes128_quad64_hi (a b c d : BitVec 64) :
    leBytes128 (word128OfBytesLE (leBytes64 a ++ (leBytes64 b ++ (leBytes64 c ++ leBytes64 d))) 16) =
    leBytes64 c ++ leBytes64 d := by
  have h1 : leBytes64 a ++ (leBytes64 b ++ (leBytes64 c ++ leBytes64 d)) =
      (leBytes64 a ++ leBytes64 b) ++ (leBytes64 c ++ leBytes64 d) := by simp [List.append_assoc]
  rw [h1, AtomSep.Pure.leBytes128_word128OfBytesLE (by simp),
    List.drop_append_of_le_length (by simp), List.drop_of_length_le (by simp),
    List.nil_append, List.take_of_length_le (by simp)]

private theorem b07_tail40_words {vecBs24 tail16 : List (BitVec 8)}
    (hv : vecBs24.length = 24) (ht : tail16.length = 16) :
    word32OfBytesLE vecBs24 0 = word32OfBytesLE (vecBs24 ++ tail16) 0 ∧
    word128OfBytesLE (vecBs24.drop 4) 0 = word128OfBytesLE ((vecBs24 ++ tail16).drop 4) 0 ∧
    word32OfBytesLE (vecBs24.drop 20) 0 = word32OfBytesLE ((vecBs24 ++ tail16).drop 20) 0 := by
  have ht40 : (vecBs24 ++ tail16).length = 40 := by simp [hv, ht]
  refine ⟨?_, ?_, ?_⟩
  · have e1 : leBytes32 (word32OfBytesLE vecBs24 0) = vecBs24.take 4 := by
      rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega), List.drop_zero]
    have e2 : leBytes32 (word32OfBytesLE (vecBs24 ++ tail16) 0) = (vecBs24 ++ tail16).take 4 := by
      rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega), List.drop_zero]
    have et : vecBs24.take 4 = (vecBs24 ++ tail16).take 4 := by
      rw [List.take_append_of_le_length (by omega)]
    simpa [AtomSep.Pure.word32OfBytesLE_leBytes32] using
      congrArg (fun l => word32OfBytesLE l 0) (e1.trans (et.trans e2.symm))
  · have e1 : leBytes128 (word128OfBytesLE (vecBs24.drop 4) 0) = (vecBs24.drop 4).take 16 := by
      rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [hv]), List.drop_zero]
    have e2 : leBytes128 (word128OfBytesLE ((vecBs24 ++ tail16).drop 4) 0) =
        ((vecBs24 ++ tail16).drop 4).take 16 := by
      rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [ht40]), List.drop_zero]
    have et : (vecBs24.drop 4).take 16 = ((vecBs24 ++ tail16).drop 4).take 16 := by
      rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp [hv])]
    simpa [AtomSep.Pure.word128OfBytesLE_leBytes128] using
      congrArg (fun l => word128OfBytesLE l 0) (e1.trans (et.trans e2.symm))
  · have e1 : leBytes32 (word32OfBytesLE (vecBs24.drop 20) 0) = (vecBs24.drop 20).take 4 := by
      rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by simp [hv]), List.drop_zero]
    have e2 : leBytes32 (word32OfBytesLE ((vecBs24 ++ tail16).drop 20) 0) =
        ((vecBs24 ++ tail16).drop 20).take 4 := by
      rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by simp [ht40]), List.drop_zero]
    have et : (vecBs24.drop 20).take 4 = ((vecBs24 ++ tail16).drop 20).take 4 := by
      rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp [hv])]
    simpa [AtomSep.Pure.word32OfBytesLE_leBytes32] using
      congrArg (fun l => word32OfBytesLE l 0) (e1.trans (et.trans e2.symm))

private theorem b07_pko_word_low32 (x22 : BitVec 64) :
    let x22' := (BitVec.zeroExtend 64 (BitVec.truncate 32 2#64)) ||| (x22 <<< 32)
    let x8' := x22' >>> 8
    let w := ((2#64 : BitVec 64) &&& ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 56 - 1) <<< 8)) |||
      ((x8' &&& BitVec.ofNat 64 (Nat.shiftLeft 1 56 - 1)) <<< 8)
    w.truncate 32 = 2#32 := by
  dsimp only
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat]
  by_cases h8 : i < 8
  · have hlt64 : i < 64 := by omega
    simp only [h8, hlt64, decide_true, Bool.true_and, Bool.not_true, Bool.and_false,
      Bool.false_and, Bool.not_false, Bool.and_true, Bool.or_false]
  · have heq : 8 + (i - 8) = i := by omega
    have hlt64 : i < 64 := by omega
    have h2 : Nat.testBit 2 i = false := by
      have : i ≥ 8 := by omega
      exact Nat.testBit_lt_two_pow (show 2 < 2 ^ i from
        Nat.lt_of_lt_of_le (by decide : 2 < 2 ^ 8) (Nat.pow_le_pow_right (by omega) this))
    simp only [h8, decide_false, Bool.not_false, heq, hi, hlt64, decide_true, Bool.true_and,
      h2, Bool.and_false, Bool.not_true, Bool.false_and, Bool.or_false]

private theorem b07_split_pko16_u32 (p : BitVec 64) (w0 w1 : BitVec 64)
    (hw0 : w0.truncate 32 = 2#32) :
    ptsTo p .full (leBytes64 w0 ++ leBytes64 w1) =
      (ptsToU32 p .full 2#32 ∗ ptsTo (p + 4#64) .full ((leBytes64 w0).drop 4 ++ leBytes64 w1)) := by
  have hlen : (leBytes64 w0 ++ leBytes64 w1).length = 4 + 12 := by simp
  rw [split_ptsTo_word32 p (n := 12) hlen]
  have hw32 : word32OfBytesLE (leBytes64 w0 ++ leBytes64 w1) 0 = 2#32 := by
    have h4 : leBytes32 (word32OfBytesLE (leBytes64 w0 ++ leBytes64 w1) 0) =
        leBytes32 (w0.truncate 32) := by
      rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by simp), List.drop_zero,
        List.take_append_of_le_length (by simp)]
      have hbyte : ∀ k : Nat, k + 8 ≤ 32 →
          BitVec.extractLsb' k 8 w0 = BitVec.extractLsb' k 8 (w0.truncate 32) := by
        intro k hk; apply BitVec.eq_of_getLsbD_eq; intro j hj
        simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hj, decide_true,
          Bool.true_and, show k + j < 32 by omega]
      simp only [leBytes64, leBytes32, List.take,
        hbyte 0 (by decide), hbyte 8 (by decide), hbyte 16 (by decide), hbyte 24 (by decide)]
    rw [hw0] at h4
    simpa only [AtomSep.Pure.word32OfBytesLE_leBytes32] using congrArg (fun bs => word32OfBytesLE bs 0) h4
  rw [hw32, List.drop_append_of_le_length (by simp)]

private theorem b07_join_bool_tail40 (p : BitVec 64) (b : Bool) (tail39 : List (BitVec 8))
    (hl39 : tail39.length = 39) :
    (ptsToU8 (p + 8#64) .full (if b then 1#8 else 0#8) ∗ ptsTo (p + 9#64) .full tail39) =
      ptsTo (p + 8#64) .full ((if b then 1#8 else 0#8) :: tail39) := by
  dsimp only [ptsToU8]
  have h := ptsTo_append (addr := p + 8#64) (dq := .full)
    (bs1 := [if b then 1#8 else 0#8]) (bs2 := tail39) (by simp [hl39])
  simpa [List.singleton_append, BitVec.add_assoc, BitVec.reduceAdd] using h.symm

private theorem b07_split_360_8_40_312 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 360) :
    ptsTo p .full bs =
      (ptsToU64 p .full (word64OfBytesLE bs 0) ∗
        ptsTo (p + 8#64) .full ((bs.drop 8).take 40) ∗
        ptsTo (p + 48#64) .full (bs.drop 48)) := by
  rw [split_ptsTo_word64 p (n := 352) (by omega)]
  have ht : bs.drop 8 = (bs.drop 8).take 40 ++ (bs.drop 8).drop 40 := (List.take_append_drop 40 _).symm
  have hl1 : ((bs.drop 8).take 40).length = 40 := by simp [h]
  have hl2 : ((bs.drop 8).drop 40).length = 312 := by simp [h]
  conv_lhs => rhs; rw [ht]
  rw [ptsTo_append (addr := p + 8#64) (by rw [hl1, hl2]; decide), hl1,
    show (p + 8#64) + BitVec.ofNat 64 40 = p + 48#64 by bv_omega, List.drop_drop]

private theorem b07_split_tail40_4_16_16_4 (p : BitVec 64) {bs : List (BitVec 8)}
    (hlen : bs.length = 40) :
    ptsTo p .full bs =
      (ptsToU32 p .full (word32OfBytesLE bs 0) ∗
        ptsToU128 (p + 4#64) .full (word128OfBytesLE (bs.drop 4) 0) ∗
        ptsToU128 (p + 20#64) .full (word128OfBytesLE (bs.drop 20) 0) ∗
        ptsToU32 (p + 36#64) .full (word32OfBytesLE (bs.drop 36) 0)) :=
  split_tail40_for_exit p hlen

private theorem b07_unpack_ppk_nonempty (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (ppk : ProtoPendingPreKeyData) (hne : ppk.baseKey.length ≠ 0) :
    OptPendingPreKeyOwn block p .full (some ppk) ⊢
      ∃ₛ (padOpt padEnd : List (BitVec 8)) (bCap : Nat) (bBuf : BitVec 64),
        ⌜p.toNat + 48 ≤ 2 ^ 64 ∧ padEnd.length = 4 ∧
          Option.elim ppk.preKeyId (padOpt.length = 4) (fun _ => True) ∧
          bCap < 2 ^ 63 ∧ ppk.baseKey.length ≤ bCap ∧ bBuf ≠ 0#64 ∧
          bBuf.toNat + bCap ≤ 2 ^ 64⌝ ∗
        ptsToU64 p .full (BitVec.ofNat 64 bCap) ∗
        ptsToU64 (p + 8#64) .full bBuf ∗
        ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 ppk.baseKey.length) ∗
        ptsTo bBuf .full ppk.baseKey ∗
        ptsToUninit (bBuf + BitVec.ofNat 64 ppk.baseKey.length) (bCap - ppk.baseKey.length) ∗
        block bBuf bCap ∗
        ptsToU32 (p + 0x18#64) .full (word32OfBytesLE (ppkIdBytes ppk.preKeyId padOpt) 0) ∗
        ptsToU32 (p + 0x1c#64) .full (word32OfBytesLE ((ppkIdBytes ppk.preKeyId padOpt).drop 4) 0) ∗
        ptsToU64 (p + 0x20#64) .full ppk.timestamp ∗
        ptsToU32 (p + 0x28#64) .full ppk.signedPreKeyId ∗
        ptsTo (p + 0x2c#64) .full padEnd := by
  unfold OptPendingPreKeyOwn
  refine sepExists_elim fun padEnd => pure_sepConj_elim_left fun ⟨hb48, hpE⟩ => ?_
  have hvec : RustVecU8Own block p .full ppk.baseKey ⊢
      ∃ₛ (bCap : Nat) (bBuf : BitVec 64),
        ⌜bCap < 2 ^ 63 ∧ ppk.baseKey.length ≤ bCap ∧ bBuf ≠ 0#64 ∧ bBuf.toNat + bCap ≤ 2 ^ 64⌝ ∗
        ptsToU64 p .full (BitVec.ofNat 64 bCap) ∗ ptsToU64 (p + 8#64) .full bBuf ∗
        ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 ppk.baseKey.length) ∗ ptsTo bBuf .full ppk.baseKey ∗
        ptsToUninit (bBuf + BitVec.ofNat 64 ppk.baseKey.length) (bCap - ppk.baseKey.length) ∗
        block bBuf bCap := by
    dsimp only [RustVecU8Own]
    refine sepExists_elim fun bCap => sepExists_elim fun bBuf => pure_sepConj_elim_left fun ⟨_, hle, hc63, hneB, hbB⟩ => ?_
    have hcn : bCap ≠ 0 := by omega
    simp only [hcn, ↓reduceIte]
    refine Entails.trans ?_ (sepExists_intro _ bCap); refine Entails.trans ?_ (sepExists_intro _ bBuf)
    rw [pure_eq_emp ⟨hc63, hle, hneB, hbB⟩, emp_sepConj]; sep_perm
  rcases hpk : ppk.preKeyId with _ | id
  · simp only [Option.elim]
    sep_rw [hvec]
    simp only [AtomSep.sepExists_sepConj_left]
    refine sepExists_elim fun bCap => sepExists_elim fun bBuf => ?_
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun hbp => ?_
    simp only [AtomSep.sepExists_sepConj_right]
    refine sepExists_elim fun padId => ?_
    refine Entails.trans (by sep_perm : _ ⊢ ⌜padId.length = 4⌝ ∗ _) (pure_sepConj_elim_left fun hpI => ?_)
    have hid := ppkIdField_eq_u32_pair (p + 0x18#64) none padId (by bv_omega) hpI
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hid ⊢
    refine Entails.trans ?_ (sepExists_intro _ padId); refine Entails.trans ?_ (sepExists_intro _ padEnd)
    refine Entails.trans ?_ (sepExists_intro _ bCap); refine Entails.trans ?_ (sepExists_intro _ bBuf)
    refine pure_sepConj_intro_left ⟨hb48, hpE, hpI, hbp⟩ ?_
    sep_rw [Entails.of_eq hid]; sep_perm
  · simp only [Option.elim]
    sep_rw [hvec]
    simp only [AtomSep.sepExists_sepConj_left]
    refine sepExists_elim fun bCap => sepExists_elim fun bBuf => ?_
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun hbp => ?_
    have hid := ppkIdField_eq_u32_pair (p + 0x18#64) (some id) [] (by bv_omega) trivial
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hid ⊢
    refine Entails.trans ?_ (sepExists_intro _ []); refine Entails.trans ?_ (sepExists_intro _ padEnd)
    refine Entails.trans ?_ (sepExists_intro _ bCap); refine Entails.trans ?_ (sepExists_intro _ bBuf)
    refine pure_sepConj_intro_left ⟨hb48, hpE, trivial, hbp⟩ ?_
    sep_rw [Entails.of_eq hid]; sep_perm

private theorem b07_repack_ppk_nonempty (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (ppk : ProtoPendingPreKeyData) (padOpt padEnd : List (BitVec 8)) (bCap : Nat) (bBuf : BitVec 64)
    (hp : p.toNat + 48 ≤ 2 ^ 64 ∧ padEnd.length = 4 ∧
      Option.elim ppk.preKeyId (padOpt.length = 4) (fun _ => True) ∧
      bCap < 2 ^ 63 ∧ ppk.baseKey.length ≤ bCap ∧ bBuf ≠ 0#64 ∧
      bBuf.toNat + bCap ≤ 2 ^ 64) (hne : ppk.baseKey.length ≠ 0) :
    ptsToU64 p .full (BitVec.ofNat 64 bCap) ∗
    ptsToU64 (p + 8#64) .full bBuf ∗
    ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 ppk.baseKey.length) ∗
    ptsTo bBuf .full ppk.baseKey ∗
    ptsToUninit (bBuf + BitVec.ofNat 64 ppk.baseKey.length) (bCap - ppk.baseKey.length) ∗
    block bBuf bCap ∗
    ptsToU32 (p + 0x18#64) .full (word32OfBytesLE (ppkIdBytes ppk.preKeyId padOpt) 0) ∗
    ptsToU32 (p + 0x1c#64) .full (word32OfBytesLE ((ppkIdBytes ppk.preKeyId padOpt).drop 4) 0) ∗
    ptsToU64 (p + 0x20#64) .full ppk.timestamp ∗
    ptsToU32 (p + 0x28#64) .full ppk.signedPreKeyId ∗
    ptsTo (p + 0x2c#64) .full padEnd ⊢
      OptPendingPreKeyOwn block p .full (some ppk) := by
  rcases hp with ⟨hb48, hpE, hpO, hc63, hle, hneB, hbB⟩
  have hcn : bCap ≠ 0 := by omega
  have hvec := pack_rustVecU8Src (block := block) (ptr := p) (bufPtr := bBuf) (dq := .full)
    (cap := bCap) (bs := ppk.baseKey) ⟨by bv_omega, hle, hc63, hneB, hbB⟩
  simp only [hcn, ↓reduceIte] at hvec
  dsimp only [OptPendingPreKeyOwn]
  refine Entails.trans ?_ (sepExists_intro _ padEnd)
  rw [pure_eq_emp ⟨hb48, hpE⟩, emp_sepConj]
  rcases hpk : ppk.preKeyId with _ | id
  · simp only [hpk, Option.elim] at hpO ⊢
    have hid := (ppkIdField_eq_u32_pair (p + 0x18#64) none padOpt (by bv_omega) hpO).symm
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hid
    sep_rw [hvec, Entails.of_eq hid]
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (sepExists_intro _ padOpt)))
    rw [pure_eq_emp hpO, emp_sepConj]; sep_perm
  · dsimp only
    have hid := (ppkIdField_eq_u32_pair (p + 0x18#64) (some id) padOpt (by bv_omega) trivial).symm
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hid
    sep_rw [hvec, Entails.of_eq hid]; sep_perm

private theorem b07_unpack_pkp_nonempty (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (pkp : ProtoPendingKyberData) (hne : pkp.ciphertext.length ≠ 0) :
    OptPendingKyberOwn block p .full (some pkp) ⊢
      ∃ₛ (padEnd : List (BitVec 8)) (cCap : Nat) (cBuf : BitVec 64),
        ⌜p.toNat + 32 ≤ 2 ^ 64 ∧ padEnd.length = 4 ∧
          cCap < 2 ^ 63 ∧ pkp.ciphertext.length ≤ cCap ∧ cBuf ≠ 0#64 ∧
          cBuf.toNat + cCap ≤ 2 ^ 64⌝ ∗
        ptsToU64 p .full (BitVec.ofNat 64 cCap) ∗
        ptsToU64 (p + 8#64) .full cBuf ∗
        ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 pkp.ciphertext.length) ∗
        ptsTo cBuf .full pkp.ciphertext ∗
        ptsToUninit (cBuf + BitVec.ofNat 64 pkp.ciphertext.length) (cCap - pkp.ciphertext.length) ∗
        block cBuf cCap ∗
        ptsToU32 (p + 0x18#64) .full pkp.preKeyId ∗
        ptsTo (p + 0x1c#64) .full padEnd := by
  dsimp only [OptPendingKyberOwn, RustVecU8Own]
  refine sepExists_elim fun padEnd => pure_sepConj_elim_left fun ⟨hb32, hpE⟩ => ?_
  simp only [AtomSep.sepExists_sepConj_left]
  refine sepExists_elim fun cCap => sepExists_elim fun cBuf => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨_, hle, hc63, hneB, hbB⟩ => ?_
  have hcn : cCap ≠ 0 := by omega
  simp only [hcn, ↓reduceIte]
  refine Entails.trans ?_ (sepExists_intro _ padEnd); refine Entails.trans ?_ (sepExists_intro _ cCap)
  refine Entails.trans ?_ (sepExists_intro _ cBuf)
  rw [pure_eq_emp ⟨hb32, hpE, hc63, hle, hneB, hbB⟩, emp_sepConj]; sep_perm

private theorem b07_repack_pkp_nonempty (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (pkp : ProtoPendingKyberData) (padEnd : List (BitVec 8)) (cCap : Nat) (cBuf : BitVec 64)
    (hp : p.toNat + 32 ≤ 2 ^ 64 ∧ padEnd.length = 4 ∧
      cCap < 2 ^ 63 ∧ pkp.ciphertext.length ≤ cCap ∧ cBuf ≠ 0#64 ∧
      cBuf.toNat + cCap ≤ 2 ^ 64) (hne : pkp.ciphertext.length ≠ 0) :
    ptsToU64 p .full (BitVec.ofNat 64 cCap) ∗
    ptsToU64 (p + 8#64) .full cBuf ∗
    ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 pkp.ciphertext.length) ∗
    ptsTo cBuf .full pkp.ciphertext ∗
    ptsToUninit (cBuf + BitVec.ofNat 64 pkp.ciphertext.length) (cCap - pkp.ciphertext.length) ∗
    block cBuf cCap ∗
    ptsToU32 (p + 0x18#64) .full pkp.preKeyId ∗
    ptsTo (p + 0x1c#64) .full padEnd ⊢
      OptPendingKyberOwn block p .full (some pkp) := by
  rcases hp with ⟨hb32, hpE, hc63, hle, hneB, hbB⟩
  have hcn : cCap ≠ 0 := by omega
  have hvec := pack_rustVecU8Src (block := block) (ptr := p) (bufPtr := cBuf) (dq := .full)
    (cap := cCap) (bs := pkp.ciphertext) ⟨by bv_omega, hle, hc63, hneB, hbB⟩
  simp only [hcn, ↓reduceIte] at hvec
  dsimp only [OptPendingKyberOwn]
  refine Entails.trans ?_ (sepExists_intro _ padEnd)
  rw [pure_eq_emp ⟨hb32, hpE⟩, emp_sepConj]
  sep_rw [hvec]; sep_perm

private theorem b07_repack_pksm_addrs {block : BitVec 64 → Nat → SepProp}
    {ctPtr rPtr lPtr : BitVec 64} {dqCt dqR dqL : Dfrac}
    {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))}
    {rName lName pad7Pm : List (BitVec 8)} {rDev lDev : BitVec 8} {rDev32 lDev32 : BitVec 32}
    (hct248 : ctPtr.toNat + 248 ≤ 2 ^ 64) (hpad7 : pad7Pm.length = 7)
    (hr32 : rDev32.truncate 8 = rDev) (hl32 : lDev32.truncate 8 = lDev) :
    (LibsignalBinary.Proofs.Protocol.DefsLayout.ProtocolAddressOwn block rPtr dqR rName rDev32 ∗
      LibsignalBinary.Proofs.Protocol.DefsLayout.ProtocolAddressOwn block lPtr dqL lName lDev32 ∗
      SignalMessageOwn block ctPtr dqCt pm.message innerAddrs ∗
      LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptPreKeyIdAt (ctPtr + 0x78#64) dqCt pm.preKeyId ∗
      LibsignalBinary.Proofs.Protocol.DefsLayout.RustBoxSliceOwn block (ctPtr + 0x80#64) dqCt pm.serialized ∗
      LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptKyberPayloadOwn block (ctPtr + 0x90#64) dqCt pm.kyberPayload ∗
      PublicKeyAt (ctPtr + 0xa8#64) dqCt pm.baseKey ∗
      IdentityKeyAt (ctPtr + 0xc8#64) dqCt pm.identityKey ∗
      ptsToU32 (ctPtr + 0xe8#64) dqCt pm.registrationId ∗
      ptsToU32 (ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗
      ptsToU8 (ctPtr + 0xf0#64) dqCt pm.messageVersion ∗
      ptsTo (ctPtr + 0xf1#64) dqCt pad7Pm) ⊢
      (CliAddressOwn block rPtr dqR rName rDev ∗ CliAddressOwn block lPtr dqL lName lDev ∗
        PreKeySignalMessageOwn block ctPtr dqCt pm innerAddrs) := by
  have hr : LibsignalBinary.Proofs.Protocol.DefsLayout.ProtocolAddressOwn block rPtr dqR rName rDev32 ⊢
      CliAddressOwn block rPtr dqR rName rDev := by
    rw [← hr32]; exact protocolAddressOwn_to_cliAddressOwn block rPtr dqR rName rDev32
  have hl : LibsignalBinary.Proofs.Protocol.DefsLayout.ProtocolAddressOwn block lPtr dqL lName lDev32 ⊢
      CliAddressOwn block lPtr dqL lName lDev := by
    rw [← hl32]; exact protocolAddressOwn_to_cliAddressOwn block lPtr dqL lName lDev32
  have hpm : (SignalMessageOwn block ctPtr dqCt pm.message innerAddrs ∗
      LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptPreKeyIdAt (ctPtr + 0x78#64) dqCt pm.preKeyId ∗
      LibsignalBinary.Proofs.Protocol.DefsLayout.RustBoxSliceOwn block (ctPtr + 0x80#64) dqCt pm.serialized ∗
      LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptKyberPayloadOwn block (ctPtr + 0x90#64) dqCt pm.kyberPayload ∗
      PublicKeyAt (ctPtr + 0xa8#64) dqCt pm.baseKey ∗
      IdentityKeyAt (ctPtr + 0xc8#64) dqCt pm.identityKey ∗
      ptsToU32 (ctPtr + 0xe8#64) dqCt pm.registrationId ∗
      ptsToU32 (ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗
      ptsToU8 (ctPtr + 0xf0#64) dqCt pm.messageVersion ∗
      ptsTo (ctPtr + 0xf1#64) dqCt pad7Pm) ⊢
      PreKeySignalMessageOwn block ctPtr dqCt pm innerAddrs := by
    unfold PreKeySignalMessageOwn
    refine Entails.trans ?_ (sepExists_intro _ pad7Pm)
    rw [pure_eq_emp ⟨hct248, hpad7⟩, emp_sepConj]; exact Entails.rfl
  exact sepConj_mono hr (sepConj_mono hl hpm)

private theorem b07_free_mdpStack {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp}
    (rb0 : MachineRegs) (rem : Nat) {post : BitVec 64 → SepProp} (hf : 3264 ≤ rb0.sp.toNat)
    (hperm : P ⊢ (StackBelow (rb0.sp - 0xcc0#64) rem ∗ ptsToUninit (rb0.sp - 0xcc0#64) 0xc50 ∗
      MdpSavedRegs (rb0.sp - 0x70#64) rb0) ∗ R)
    (hk : Reaches onExit pc (StackBelow rb0.sp (rem + 3264) ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; dsimp only [MdpSavedRegs]
  let sb := rb0.sp - 0x70#64
  have hsb_bnd : sb.toNat + 112 ≤ 2 ^ 64 := by dsimp only [sb]; bv_omega
  have hsp_bnd : (rb0.sp - 0xcc0#64).toNat + 3264 ≤ 2 ^ 64 := by bv_omega
  refine reaches_forget_at sb 16 (hlen := rfl) ?_
  refine reaches_forget_at (sb + 0x10#64) 16 (hlen := rfl) ?_
  refine reaches_forget_at (sb + 0x20#64) 16 (hlen := rfl) ?_
  refine reaches_forget_at (sb + 0x30#64) 16 (hlen := rfl) ?_
  refine reaches_forget_at (sb + 0x40#64) 16 (hlen := rfl) ?_
  refine reaches_forget_at (sb + 0x50#64) 16 (hlen := rfl) ?_
  refine reaches_forget_at (sb + 0x60#64) 16 (hlen := rfl) ?_
  sep_rw [uninit_merge sb 16 16 32, uninit_merge sb 32 16 48, uninit_merge sb 48 16 64,
    uninit_merge sb 64 16 80, uninit_merge sb 80 16 96, uninit_merge sb 96 16 112]
  have hsb : (rb0.sp - 0xcc0#64) + 0xc50#64 = sb := by dsimp only [sb]; bv_omega
  rw [← hsb]
  sep_rw [uninit_merge (rb0.sp - 0xcc0#64) 0xc50 112 3264]
  have hfree := stackBelow_free_uninit (sp := rb0.sp) (rem := rem) (frame := 3264) hf
  refine Reaches.mono_pre (Entails.trans (by sep_perm : _ ⊢
    (StackBelow (rb0.sp - 3264#64) rem ∗ ptsToUninit (rb0.sp - 3264#64) 3264) ∗ R) ?_) hk
  rw [hfree]; exact Entails.rfl

private theorem b07_empty_vec_own (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (hp : p.toNat + 24 ≤ 2 ^ 64) :
    ptsTo p .full (leBytes64 0#64 ++ leBytes64 1#64 ++ leBytes64 0#64) ⊢
      RustVecU8Own block p .full [] := by
  have ha1 := ptsTo_append (addr := p) (dq := .full)
    (bs1 := leBytes64 0#64 ++ leBytes64 1#64) (bs2 := leBytes64 0#64) (by simp)
  have ha2 := ptsTo_append (addr := p) (dq := .full)
    (bs1 := leBytes64 0#64) (bs2 := leBytes64 1#64) (by simp)
  simp only [List.length_append, show ∀ x, (leBytes64 x).length = 8 by simp, Nat.reduceAdd] at ha1 ha2
  rw [ha1, ha2]
  unfold RustVecU8Own
  refine Entails.trans ?_ (sepExists_intro _ 0)
  refine Entails.trans ?_ (sepExists_intro _ 1#64)
  refine pure_sepConj_intro_left ⟨hp, by decide, by decide, by decide, by decide⟩ ?_
  simp only [↓reduceIte, sepConj_emp]
  dsimp only [ptsToU64]; sep_perm

private theorem b07_pack_invalid_msg_spe (block : BitVec 64 → Nat → SepProp)
    (sretPtr strPtr : BitVec 64) (bs16 tail15 : List (BitVec 8))
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hstr_ne : strPtr ≠ 0#64)
    (hstr_bnd : strPtr.toNat + 17 ≤ 2 ^ 64) (hl16 : bs16.length = 16) (hl15 : tail15.length = 15) :
    ptsTo sretPtr .full (leBytes64 0x8000000000000018#64 ++ leBytes64 17#64) ∗
    ptsToU64 (sretPtr + 16#64) .full strPtr ∗
    ptsToU64 (sretPtr + 24#64) .full 17#64 ∗
    ptsToU8 (sretPtr + 32#64) .full 3#8 ∗
    ptsTo (sretPtr + 33#64) .full tail15 ∗
    ptsTo strPtr .full bs16 ∗
    ptsToU8 (strPtr + 16#64) .full 0x64#8 ∗
    block strPtr 17 ⊢
      SignalProtocolErrorAnyOwn block sretPtr .full := by
  have htag_cap : ptsTo sretPtr .full (leBytes64 0x8000000000000018#64 ++ leBytes64 17#64) =
      (ptsToU64 sretPtr .full (speTagBaseWord + BitVec.ofNat 64 24) ∗
        ptsToU64 (sretPtr + 8#64) .full 17#64) := by
    have h := ptsTo_append (addr := sretPtr) (dq := .full)
      (bs1 := leBytes64 0x8000000000000018#64) (bs2 := leBytes64 17#64) (by simp)
    rw [show (leBytes64 0x8000000000000018#64).length = 8 by simp] at h
    rw [h]; rfl
  have hstr17 : (ptsTo strPtr .full bs16 ∗ ptsToU8 (strPtr + 16#64) .full 0x64#8) =
      ptsTo strPtr .full (bs16 ++ [0x64#8]) := by
    dsimp only [ptsToU8]
    have h := ptsTo_append (addr := strPtr) (dq := .full)
      (bs1 := bs16) (bs2 := [0x64#8]) (by simp [hl16])
    rw [hl16] at h; exact h.symm
  have htail16 : (ptsToU8 (sretPtr + 32#64) .full 3#8 ∗ ptsTo (sretPtr + 33#64) .full tail15) =
      ptsTo (sretPtr + 32#64) .full (3#8 :: tail15) := by
    dsimp only [ptsToU8]
    have h := ptsTo_append (addr := sretPtr + 32#64) (dq := .full)
      (bs1 := [3#8]) (bs2 := tail15) (by simp [hl15])
    simpa [List.singleton_append, BitVec.add_assoc, BitVec.reduceAdd] using h.symm
  have hvec : (ptsToU64 (sretPtr + 8#64) .full 17#64 ∗
      ptsToU64 (sretPtr + 16#64) .full strPtr ∗
      ptsToU64 (sretPtr + 24#64) .full 17#64 ∗
      ptsTo strPtr .full (bs16 ++ [0x64#8]) ∗
      block strPtr 17) ⊢
      RustVecU8Own block (sretPtr + 8#64) .full (bs16 ++ [0x64#8]) := by
    have hl17 : (bs16 ++ [0x64#8]).length = 17 := by simp [hl16]
    unfold RustVecU8Own
    refine Entails.trans ?_ (sepExists_intro _ 17)
    refine Entails.trans ?_ (sepExists_intro _ strPtr)
    refine pure_sepConj_intro_left ⟨by bv_omega, by omega, by decide, hstr_ne, hstr_bnd⟩ ?_
    simp only [show (17 : Nat) ≠ 0 by decide, ↓reduceIte, hl17, Nat.sub_self,
      AtomSep.ptsToUninit_zero, emp_sepConj, BitVec.add_assoc, BitVec.reduceAdd]
    sep_perm
  unfold SignalProtocolErrorAnyOwn
  refine Entails.trans ?_ (sepExists_intro _ (.withString 24 (bs16 ++ [0x64#8]) (3#8 :: tail15)))
  dsimp only [SignalProtocolErrorValOwn]
  refine pure_sepConj_intro_left ⟨hsret48, by decide, by simp [hl15]⟩ ?_
  rw [htag_cap]
  refine Entails.trans (by sep_perm)
    (sepConj_mono_right _ (Entails.trans (by rw [← hstr17, ← htail16]; sep_perm)
      (sepConj_mono hvec Entails.rfl)))

private theorem b07_lanon20_bytes_take16 :
    bug07Lanon20Atom.bytes.length = 17 ∧
    (bug07Lanon20Atom.bytes.take 16).length = 16 ∧
    leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bug07Lanon20Atom.bytes 0 16) 0) =
      bug07Lanon20Atom.bytes.take 16 := by
  decide

private theorem b07_cst16_off40_bytes_eq :
    bug07Cst16Off40Atom.bytes.length = 16 ∧
    leBytes128 (word128OfBytesLE bug07Cst16Off40Atom.bytes 0) =
      leBytes64 0x8000000000000018#64 ++ leBytes64 17#64 := by
  decide

/-! ## 2. Stage 1 (`+0x0000 -> +0x1660`): `load_session`, `is_trusted_identity`, `promote_matching`, `remote_identity_key`, `PublicKey::eq`, & `localIdentityPublic` Clone -/

/-- `MdpPpiEnv` layout inside `a.futPtr + 0x3f8..0x488` populated at `0x04d0..0x062c`. -/
private def B07PpiEnv (_pl : LinkPlacement) (a : MdpArgs) : SepProp :=
  ptsToU64 (a.futPtr + 0x330#64) .full a.remoteAddrPtr ∗
  ptsToU64 (a.futPtr + 0x388#64) .full (a.ctPtr + 0xc8#64) ∗
  ptsToU64 (a.futPtr + 0x468#64) .full a.ctPtr ∗
  ptsToU64 (a.futPtr + 0x480#64) .full (a.futPtr + 0xe0#64) ∗
  ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8

private theorem b07_join_tail40_4_16_16_4 (p : BitVec 64) {bs : List (BitVec 8)}
    (hlen : bs.length = 40) :
    (ptsToU32 p .full (word32OfBytesLE bs 0) ∗
      ptsTo (p + 4#64) .full (leBytes128 (word128OfBytesLE (bs.drop 4) 0) ++
        leBytes128 (word128OfBytesLE (bs.drop 20) 0)) ∗
      ptsToU32 (p + 36#64) .full (word32OfBytesLE (bs.drop 36) 0)) =
    ptsTo p .full bs := by
  rw [b07_split_tail40_4_16_16_4 p hlen]
  have hp := ptsToU128_pair_eq (p + 4#64)
    (word128OfBytesLE (bs.drop 4) 0) (word128OfBytesLE (bs.drop 20) 0)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp
  rw [← hp, sepConj_assoc]

set_option maxHeartbeats 600000 in
/-- Stage 1a (`+0x0000 -> +0x0600`): prologue, `load_session` + poll + copy + drop,
`is_trusted_identity` + poll (`Ok(true)`) + drop, and initial `MdpPpiEnv` setup. -/
private theorem b07_stage1a_load_trust_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    (abortPre : SepProp) {rb0 : MachineRegs} {rem pa sa : Nat}
    {dqCt dqR dqFs : Dfrac} {entries : FsPath → Option FsEntry}
    {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))}
    {rName : List (BitVec 8)} {rDev : BitVec 8}
    {chIdPeers chSess : DirChanges} {sd : ProtoSessionData}
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmc_sym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hmdp : ctx ⊢ CodeAtomLoaded bug07MdpAtom pl)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl) (hm : ctx ⊢ m.Ctx)
    (sdeps : CliExtStoresSpqr onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps cliStoresSpqrOps abortPre)
    (ha : MdpArgsValid a) (hid80 : a.identityStorePtr.toNat + 80 ≤ 2 ^ 64)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3264 ≤ rb0.sp.toNat)
    (hrem : 3264 + 256 + cliStoresSpqrOps.pollStack + m.mallocStackNeed + m.freeStackNeed ≤ rem)
    (hrx0 : rb0.x0 = a.pollSretPtr) (hrx1 : rb0.x1 = a.futPtr) (hrx2 : rb0.x2 = a.cxPtr)
    (hrn : rName.length ≤ 8180)
    (hdvr_s : DirValidRead entries sessionsDirBytes chSess (addressTextBytes rName rDev))
    (hdvr_p : DirValidRead entries identitiesDirBytes chIdPeers rName)
    (hdeser_b : ∀ bs, LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.dirGetOpt entries
      sessionsDirBytes chSess (addressTextBytes rName rDev) = some bs →
      bs ≠ [] → cliStoresSpqrOps.sessDeserBounded bs)
    (hload : evalLoadSession cliStoresSpqrOps.sessDec entries chSess rName rDev =
      some (some ([], some sd)))
    (hpeer : evalPeerIdentity entries chIdPeers rName = some (some pm.identityKey))
    (hpa : mallocPhysCost 24 + cliStoresSpqrOps.sessPollPhys + mallocPhysCost 32 +
      cliStoresSpqrOps.pollPhys ≤ pa)
    (hsa : mallocSlotsCost 24 + cliStoresSpqrOps.sessPollSlots + mallocSlotsCost 32 +
      cliStoresSpqrOps.pollSlots ≤ sa)
    (hcont : ∀ (r0600 : MachineRegs) (pa1 sa1 : Nat) (wD0 : BitVec 64),
      r0600.sp = rb0.sp - 0xcc0#64 → r0600.x9 = a.ctPtr → r0600.x19 = a.futPtr →
      r0600.x23 = a.futPtr + 0xe0#64 → r0600.x27 = a.futPtr + 0x4f2#64 →
      r0600.x28 = a.cxPtr → SimdV10To15Eq rb0 r0600 →
      pa - (mallocPhysCost 24 + cliStoresSpqrOps.sessPollPhys +
        mallocPhysCost 32 + cliStoresSpqrOps.pollPhys) ≤ pa1 →
      sa - (mallocSlotsCost 24 + cliStoresSpqrOps.sessPollSlots +
        mallocSlotsCost 32 + cliStoresSpqrOps.pollSlots) ≤ sa1 →
      let spF := rb0.sp - 0xcc0#64
      Reaches onExit (pl.atomAddr bug07MdpAtom.id + 0x0600#64)
        (ctx ∗ regsOwn r0600 ∗ StackBelow spF (rem - 3264) ∗
          MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
          SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd) ∗
          ptsToUninit a.futPtr 0x70 ∗
          ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗
          ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
          ptsToUninit (a.futPtr + 0x2c1#64) 0x6f ∗
          ptsToU64 (a.futPtr + 0x330#64) .full a.remoteAddrPtr ∗
          ptsToUninit (a.futPtr + 0x338#64) 0x50 ∗
          ptsToU64 (a.futPtr + 0x388#64) .full (a.ctPtr + 0xc8#64) ∗
          ptsToUninit (a.futPtr + 0x390#64) 0x162 ∗
          ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗
          ptsToUninit (a.futPtr + 0x4f3#64) 0x2e5 ∗
          ptsToUninit spF 0xa0 ∗
          ptsToU64 (spF + 0xa0#64) .full (a.futPtr + 0x398#64) ∗
          ptsToUninit (spF + 0xa8#64) 0x18 ∗
          ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
          ptsToUninit (spF + 0xc8#64) 8 ∗
          ptsToU64 (spF + 0xd0#64) .full wD0 ∗
          ptsToUninit (spF + 0xd8#64) 8 ∗
          ptsToU64 (spF + 0xe0#64) .full a.pollSretPtr ∗
          ptsToUninit (spF + 0xe8#64) 0xb68 ∗
          MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
          DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
          DirOwn m.Block (a.identityStorePtr + 40#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
          fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa1 sa1 ∗ Frame) post) :
    Reaches onExit (pl.atomAddr bug07MdpAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp rem ∗
        MdpFutureInitOwn pl a.futPtr a.ctPtr a.remoteAddrPtr a.localAddrPtr
          a.sessionStorePtr a.identityStorePtr a.preKeyStorePtr a.signedPreKeyStorePtr
          a.kyberPreKeyStorePtr a.csprngPtr ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
        DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        DirOwn m.Block (a.identityStorePtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa sa ∗ Frame) post := by
  let spF := rb0.sp - 0xcc0#64
  rcases ha with ⟨hsret_ne, hsret_al, hsret_48, hfut_ne, hfut_al, hfut_bnd, hcx_ne, hcx_al, hcx_24,
    hct_ne, hct_al, hct_248, hrm_ne, hrm_al, hlc_ne, hlc_al, hse_ne, hse_al, hid_ne, hid_al,
    hop_ne, hop_al, hsp_ne, hsp_al, hkp_ne, hkp_al, hcs_ne⟩
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hsp_lt : spF.toNat + 0xc50 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hsp70_lt : (rb0.sp - 0x70#64).toNat + 112 ≤ 2 ^ 64 := by bv_omega
  have h3c0_al : (spF + 0x3c0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h3c0_368 : (spF + 0x3c0#64).toNat + 368 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have h3c0_48 : (spF + 0x3c0#64).toNat + 48 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hmem_ok : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs) :=
    fun dq bs => memcpy_uninit_of_code dq bs hmc_sym hmc_code
  have hdealloc_ok : ∀ ptr req pa' sa',
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (LibsignalBinary.Proofs.Cli.RatchetDrop1.freeBlockNoRefundSpec
          m.Heap m.Block ptr req pa' sa' m.freeStackNeed) :=
    fun ptr req pa' sa' => dealloc_no_refund_in_rt_ctx m ptr req pa' sa' hplR sdeps.runtimeCtx hm
  -- 1. Entry + `load_session` + poll (`b07Win0000Atom`, `+0x0000..+0x0120 -> +0x01c0`)
  dsimp only [MdpFutureInitOwn, CliAddressOwn]; sym_open_inv as ⟨pad7R, hrm32, hl7R⟩
  have hrepack_addr : (RustVecU8Own m.Block a.remoteAddrPtr dqR rName ∗
      ptsToU8 (a.remoteAddrPtr + 24#64) dqR rDev ∗ ptsTo (a.remoteAddrPtr + 25#64) dqR pad7R) ⊢
      CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev := by
    unfold CliAddressOwn; refine Entails.trans ?_ (sepExists_intro _ pad7R)
    rw [pure_eq_emp ⟨hrm32, hl7R⟩, emp_sepConj]; exact Entails.rfl
  have hst_alloc : StackBelow rb0.sp rem ⊢
      StackBelow spF (rem - 3264) ∗ ptsToUninit spF 0xc50 ∗ ptsToUninit (rb0.sp - 0x70#64) 112 := by
    conv_lhs =>
      rw [show rem = (rem - 3264) + 3264 by omega,
        ← stackBelow_free_uninit (sp := rb0.sp) (rem := rem - 3264) (frame := 3264) hf_le]
    have hsp := split_uninit spF 0xc50 112 3264 (by decide)
    rw [show spF + BitVec.ofNat 64 0xc50 = rb0.sp - 0x70#64 by dsimp only [spF]; bv_omega] at hsp
    dsimp only [spF]; rw [hsp]; sep_perm
  refine reaches_apply_sub hst_alloc (by sep_frame; exact Entails.rfl) ?_
  have hinit_sp :
      (ptsToU64 a.futPtr .full a.ctPtr ∗ ptsToU64 (a.futPtr + 8#64) .full a.remoteAddrPtr ∗
        ptsToU64 (a.futPtr + 16#64) .full a.localAddrPtr ∗
        ptsToU64 (a.futPtr + 24#64) .full a.sessionStorePtr ∗
        ptsToU64 (a.futPtr + 32#64) .full (pl.atomAddr sessionStoreVtAtom.id) ∗
        ptsToU64 (a.futPtr + 40#64) .full a.identityStorePtr ∗
        ptsToU64 (a.futPtr + 48#64) .full (pl.atomAddr identityStoreVtAtom.id) ∗
        ptsToU64 (a.futPtr + 56#64) .full a.preKeyStorePtr ∗
        ptsToU64 (a.futPtr + 64#64) .full (pl.atomAddr preKeyStoreVtAtom.id) ∗
        ptsToU64 (a.futPtr + 72#64) .full a.signedPreKeyStorePtr ∗
        ptsToU64 (a.futPtr + 80#64) .full (pl.atomAddr signedPreKeyStoreVtAtom.id) ∗
        ptsToU64 (a.futPtr + 88#64) .full a.kyberPreKeyStorePtr ∗
        ptsToU64 (a.futPtr + 96#64) .full (pl.atomAddr kyberPreKeyStoreVtAtom.id) ∗
        ptsToU64 (a.futPtr + 104#64) .full a.csprngPtr) =
      (ptsTo a.futPtr .full (leBytes64 a.ctPtr ++ leBytes64 a.remoteAddrPtr) ∗
        ptsTo (a.futPtr + 16#64) .full (leBytes64 a.localAddrPtr ++ leBytes64 a.sessionStorePtr) ∗
        ptsTo (a.futPtr + 32#64) .full
          (leBytes64 (pl.atomAddr sessionStoreVtAtom.id) ++ leBytes64 a.identityStorePtr) ∗
        ptsTo (a.futPtr + 48#64) .full
          (leBytes64 (pl.atomAddr identityStoreVtAtom.id) ++ leBytes64 a.preKeyStorePtr) ∗
        ptsTo (a.futPtr + 64#64) .full
          (leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++ leBytes64 a.signedPreKeyStorePtr) ∗
        ptsTo (a.futPtr + 80#64) .full
          (leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 a.kyberPreKeyStorePtr) ∗
        ptsTo (a.futPtr + 96#64) .full
          (leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id) ++ leBytes64 a.csprngPtr)) := by
    simp only [← ptsToU64_pair_eq, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  sep_rw [
    Entails.of_eq hinit_sp,
    ← uninit_merge_off a.futPtr 0x70 0x70 0x1e0 0xe0 0x250,
    ← uninit_merge_off a.futPtr 0x70 32 0x50 0x90 0x70,
    ← uninit_merge_off a.futPtr 0x90 32 0x30 0xb0 0x50,
    ← uninit_merge_off a.futPtr 0xb0 32 16 0xd0 0x30,
    ← uninit_merge_off a.futPtr 0x2c1 7 0x510 0x2c8 0x517,
    ← uninit_merge_off a.futPtr 0x2c8 8 0x508 0x2d0 0x510,
    ← uninit_merge_off a.futPtr 0x2d0 8 0x500 0x2d8 0x508,
    ← uninit_merge spF 8 0xc48 0xc50,
    ← uninit_merge_off spF 8 0xd8 0xb70 0xe0 0xc48,
    ← uninit_merge_off spF 0xe0 8 0xb68 0xe8 0xb70,
    ← uninit_merge_off spF 0xe8 0x2d8 0x890 0x3c0 0xb68,
    ← uninit_merge_off spF 0x3c0 368 0x720 0x530 0x890
  ]
  have h112_sp := ptsToUninit_eq_segments (base := rb0.sp - 0x70#64) [16, 16, 16, 16, 16, 16, 16] (by decide)
  dsimp only [UninitSegments, listNatSum] at h112_sp
  simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at h112_sp
  sep_rw [Entails.of_eq h112_sp]
  refine reaches_pers_extract (vt_load_session_of hvt) (hk := ?_)
  refine reaches_with_fut_vt sdeps.vt_load_session (hk := ?_); dsimp only
  rw [← BitVec.add_zero (pl.atomAddr bug07MdpAtom.id)]
  refine reaches_with_sub bug07MdpAtom b07Win0000Atom 0x0000 0 hmdp hno_ven b07Win0000Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub0 _ => ?_
  have _ := hsub0
  rw [regs_eq_of_fields rb0 { rb0 with x0 := a.pollSretPtr, x1 := a.futPtr, x2 := a.cxPtr }
    (h0 := hrx0) (h1 := hrx1) (h2 := hrx2)]
  sym_steps to 0x24
  rw [show rb0.sp - 112#64 - 3152#64 = spF by dsimp only [spF]; bv_omega]
  sym_steps to 0x0c4
  have hinit_split_0_16 := ptsToU64_pair_eq a.futPtr a.ctPtr a.remoteAddrPtr
  have hinit_split_16_32 := ptsToU64_pair_eq (a.futPtr + 16#64) a.localAddrPtr a.sessionStorePtr
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hinit_split_0_16 hinit_split_16_32
  sym_steps to 0x0cc
  sep_rw [Entails.of_eq hinit_split_0_16.symm, Entails.of_eq hinit_split_16_32.symm]
  sym_steps to 0x0f0
  rw [show BitVec.truncate 64 (a.identityStorePtr ++ pl.atomAddr sessionStoreVtAtom.id) =
      pl.atomAddr sessionStoreVtAtom.id by
        apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]]
  sym_steps to 0x0f4; sym_step; sym_bind_regs rCallL
  have hsimd0 : SimdV10To15Eq rb0 rCallL := simdV10To15Eq_upd (simdV10To15Eq_refl rb0)
  have hpa24 : mallocPhysCost 24 ≤ pa := by omega
  have hsa24 : mallocSlotsCost 24 ≤ sa := by omega
  refine reaches_blr_call (rb := rCallL) (cap := rem - 3264)
    (nextPc := (shiftAtomPl pl bug07MdpAtom.id b07Win0000Atom.id 0x0000).atomAddr b07Win0000Atom.id + 0xf8#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (sdeps.load_session_ok a.sessionStorePtr a.remoteAddrPtr pa sa))
    hspF_al rfl (by dsimp [loadSessionSpec, boxed24AddrTraitSpec]; omega)
    (by dsimp only [loadSessionSpec, boxed24AddrTraitSpec]
        rw [pure_eq_emp ⟨rfl, rfl, hpa24, hsa24⟩, emp_sepConj]; sep_frame; try exact Entails.rfl)
    fun rL1 hcsL1 => ?_
  dsimp only [loadSessionSpec, boxed24AddrTraitSpec]; sym_open_inv as ⟨hvt_l1⟩
  have hsimdL1 : SimdV10To15Eq rb0 rL1 := simdV10To15Eq_step hsimd0 hcsL1
  rw [regs_eq_of_fields rL1
    { rL1 with sp := spF, x1 := pl.atomAddr loadSessionFutVtAtom.id, x19 := a.futPtr,
               x26 := spF + 0x350#64, x27 := spF + 0x220#64, x28 := a.cxPtr }
    (hsp := hcsL1.sp_eq) (h1 := hvt_l1) (h19 := hcsL1.x19_eq) (h26 := hcsL1.x26_eq)
    (h27 := hcsL1.x27_eq) (h28 := hcsL1.x28_eq)]
  sym_steps to 0x110; sym_step; sym_bind_regs rPollL
  have hpaPL : cliStoresSpqrOps.sessPollPhys ≤ pa - mallocPhysCost 24 := by omega
  have hsaPL : cliStoresSpqrOps.sessPollSlots ≤ sa - mallocSlotsCost 24 := by omega
  have href_in : (RustVecU8Own m.Block a.remoteAddrPtr dqR rName ∗
      ptsToU8 (a.remoteAddrPtr + 24#64) dqR rDev) ⊢
      CliAddressRef m.Block a.remoteAddrPtr dqR rName rDev := by
    unfold CliAddressRef; rw [pure_eq_emp hrm32, emp_sepConj]; exact Entails.rfl
  refine reaches_apply_sub href_in (by sep_frame; exact Entails.rfl) ?_
  refine reaches_blr_call (rb := rPollL) (cap := rem - 3264)
    (nextPc := (shiftAtomPl pl bug07MdpAtom.id b07Win0000Atom.id 0x0000).atomAddr b07Win0000Atom.id + 0x114#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (sdeps.poll_load_session_ok (spF + 0x3c0#64) rL1.x0 a.sessionStorePtr a.remoteAddrPtr
        .full dqR dqFs entries chSess rName rDev (pa - mallocPhysCost 24) (sa - mallocSlotsCost 24)))
    hspF_al rfl (by dsimp [LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs.loadSessionPollSpec]; omega)
    (by dsimp only [LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs.loadSessionPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h3c0_al, h3c0_368, hrn, hdvr_s, hdeser_b, hpaPL, hsaPL⟩,
          emp_sepConj]
        sep_frame; try exact Entails.rfl)
    fun rL2 hcsL2 => ?_
  dsimp only [LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs.loadSessionPollSpec, CliAddressRef]
  sym_open_inv as ⟨paL, saL, hpaL, hsaL, _⟩
  have hsimdL2 : SimdV10To15Eq rb0 rL2 := simdV10To15Eq_step hsimdL1 hcsL2
  refine reaches_bupd_sub (boxedFut24Addr_to_raw m.Block rL1.x0 a.sessionStorePtr a.remoteAddrPtr 1#8)
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨hls_ne, _, _⟩
  rw [hload]; dsimp only [LoadSessionPollResultOwn]
  refine reaches_apply_sub (b07_relocHead_sessionRecordRawOwn m.Block [] (some sd) (spF + 0x3c0#64)
    (a.futPtr + 0xe0#64) (by bv_omega)) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨wCapL, bs360, hwCapL, hbs360⟩
  have hcap_ne3 : wCapL ≠ (-3#64 : BitVec 64) := hwCapL.2.2
  have hcap_ne2 : wCapL ≠ (-2#64 : BitVec 64) := hwCapL.2.1
  have hcap_ne1 : wCapL ≠ (-1#64 : BitVec 64) := hwCapL.1
  rw [regs_eq_of_fields rL2
    { rL2 with sp := spF, x19 := a.futPtr, x21 := spF + 0x3c0#64, x26 := spF + 0x350#64,
               x27 := spF + 0x220#64, x28 := a.cxPtr }
    (hsp := hcsL2.sp_eq) (h19 := hcsL2.x19_eq) (h21 := hcsL2.x21_eq) (h26 := hcsL2.x26_eq)
    (h27 := hcsL2.x27_eq) (h28 := hcsL2.x28_eq)]
  sym_steps; sym_branch hbr3; swap
  · exact False.elim (neg3_add3_ne_zero hcap_ne3 (by simpa using hbr3))
  sym_bind_regs r1c0
  have hsimd1c0 : SimdV10To15Eq rb0 r1c0 := simdV10To15Eq_upd hsimdL2
  b07_exit_to ctx 0x01c0#64
  -- 2. Copy `SessionRecord` to `spF + 0xe8` & drop `load_session` fut (`b07Win01c0Atom`)
  have h360_sp := b07_split_360_8_40_312 (spF + 0x3c8#64) hbs360
  have h40_sp := b07_split_tail40_4_16_16_4 (spF + 0x3d0#64)
    (bs := (bs360.drop 8).take 40) (by simp [hbs360])
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h360_sp h40_sp
  sep_rw [Entails.of_eq h360_sp, Entails.of_eq h40_sp,
    ← uninit_merge_off spF 0xe8 312 0x1a0 0x220 0x2d8,
    ← uninit_merge_off spF 0x220 32 0x180 0x240 0x1a0,
    ← uninit_merge_off spF 0x240 4 0x17c 0x244 0x180]
  refine reaches_with_fut_vt sdeps.vt_load_session (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_sub bug07MdpAtom b07Win01c0Atom 0x01c0 0 hmdp hno_ven b07Win01c0Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub1c0 hven1c0 => ?_
  have _ := hsub1c0; have _ := hven1c0 b07Win01c0Atom.id 0x28; have _ := hven1c0 b07Win01c0Atom.id 0x54
  sym_steps 10
  have h312_len : (bs360.drop 48).length = (BitVec.zeroExtend 64 (BitVec.truncate 32 312#64)).toNat := by
    simp [hbs360]
  have h312_dst : (spF + 0xe8#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 312#64)).toNat ≤ 2 ^ 64 := by
    dsimp only [spF]; bv_omega
  have h312_src : (spF + 0x3f8#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 312#64)).toNat ≤ 2 ^ 64 := by
    dsimp only [spF]; bv_omega
  sym_call (liftSubSymOk bug07MdpAtom.id b07Win01c0Atom 0x01c0 (hmem_ok .full (bs360.drop 48)))
  have hcsMc1 := ‹CalleeSavedPreserved _ _›
  sym_steps to 0x38; sym_bind_regs rPreD1
  have hsimdPD1 : SimdV10To15Eq rb0 rPreD1 := simd_after_call hsimd1c0 hcsMc1
  have hjoinD1 : ∀ rD1 : MachineRegs, CalleeSavedPreserved rPreD1 rD1 →
      Reaches onExit ((shiftAtomPl pl bug07MdpAtom.id b07Win01c0Atom.id 0x01c0).atomAddr b07Win01c0Atom.id + 0x44#64)
        ((CodeAtomLoaded b07Win01c0Atom (shiftAtomPl pl bug07MdpAtom.id b07Win01c0Atom.id 0x01c0) ∗ ctx) ∗
          regsOwn rD1 ∗ StackBelow spF (rem - 3264) ∗
          ptsToU64 (pl.atomAddr loadSessionFutVtAtom.id) .discarded
            (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id) ∗
          ptsToU64 (pl.atomAddr loadSessionFutVtAtom.id + 8#64) .discarded 24#64 ∗
          ptsToU64 (pl.atomAddr loadSessionFutVtAtom.id + 16#64) .discarded 8#64 ∗
          ptsToU64 (pl.atomAddr loadSessionFutVtAtom.id + 24#64) .discarded
            (pl.atomAddr LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.loadSessionPollAtom.id) ∗
          ptsToUninit rL1.x0 24 ∗ m.Block rL1.x0 24 ∗ m.Heap paL saL ∗
          ptsToU64 (a.futPtr + 0x2c8#64) .full rL1.x0 ∗
          ptsToU64 (a.futPtr + 0x2d0#64) .full (pl.atomAddr loadSessionFutVtAtom.id) ∗
          ptsTo (spF + 0x220#64) .full
            (leBytes128 (word128OfBytesLE (((bs360.drop 8).take 40).drop 4) 0) ++
              leBytes128 (word128OfBytesLE (((bs360.drop 8).take 40).drop 20) 0)) ∗
          ptsToU32 (spF + 0x240#64) .full (word32OfBytesLE (((bs360.drop 8).take 40).drop 36) 0) ∗
          ptsTo (spF + 0xe8#64) .full (bs360.drop 48) ∗
          ptsToU64 (spF + 0x3c0#64) .full wCapL ∗
          ptsToU64 (spF + 0x3c8#64) .full (word64OfBytesLE bs360 0) ∗
          ptsToU32 (spF + 0x3d0#64) .full (word32OfBytesLE ((bs360.drop 8).take 40) 0) ∗
          ptsToU128 (spF + 0x3d4#64) .full (word128OfBytesLE (((bs360.drop 8).take 40).drop 4) 0) ∗
          ptsToU128 (spF + 0x3e4#64) .full (word128OfBytesLE (((bs360.drop 8).take 40).drop 20) 0) ∗
          ptsToU32 (spF + 0x3f4#64) .full (word32OfBytesLE (((bs360.drop 8).take 40).drop 36) 0) ∗
          ptsTo (spF + 0x3f8#64) .full (bs360.drop 48) ∗
          ptsTo (a.futPtr + 0x70#64) .full (leBytes64 a.ctPtr ++ leBytes64 a.remoteAddrPtr ++
            (leBytes64 a.localAddrPtr ++ leBytes64 a.sessionStorePtr)) ∗
          ptsTo (a.futPtr + 0x90#64) .full (leBytes64 (pl.atomAddr sessionStoreVtAtom.id) ++
            leBytes64 a.identityStorePtr ++
            (leBytes64 (pl.atomAddr identityStoreVtAtom.id) ++ leBytes64 a.preKeyStorePtr)) ∗
          ptsTo (a.futPtr + 0xb0#64) .full (leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++
            leBytes64 a.signedPreKeyStorePtr ++
            (leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 a.kyberPreKeyStorePtr)) ∗
          ptsTo (a.futPtr + 0xd0#64) .full
            (leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id) ++ leBytes64 a.csprngPtr) ∗
          ptsToU64 a.futPtr .full a.ctPtr ∗ ptsToU64 (a.futPtr + 8#64) .full a.remoteAddrPtr ∗
          ptsToU64 (a.futPtr + 16#64) .full a.localAddrPtr ∗
          ptsToU64 (a.futPtr + 24#64) .full a.sessionStorePtr ∗
          ptsTo (a.futPtr + 32#64) .full
            (leBytes64 (pl.atomAddr sessionStoreVtAtom.id) ++ leBytes64 a.identityStorePtr) ∗
          ptsTo (a.futPtr + 48#64) .full
            (leBytes64 (pl.atomAddr identityStoreVtAtom.id) ++ leBytes64 a.preKeyStorePtr) ∗
          ptsTo (a.futPtr + 64#64) .full
            (leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++ leBytes64 a.signedPreKeyStorePtr) ∗
          ptsTo (a.futPtr + 80#64) .full
            (leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 a.kyberPreKeyStorePtr) ∗
          ptsTo (a.futPtr + 96#64) .full
            (leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id) ++ leBytes64 a.csprngPtr) ∗
          ptsToUninit (a.futPtr + 0xe0#64) 0x1e0 ∗ ptsToU8 (a.futPtr + 0x2c0#64) .full 0#8 ∗
          ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗ ptsToUninit (a.futPtr + 0x2d8#64) 0x500 ∗
          ptsToU64 spF .full 0#64 ∗ ptsToUninit (spF + 8#64) 0xd8 ∗
          ptsToU64 (spF + 0xe0#64) .full a.pollSretPtr ∗
          ptsToUninit (spF + 0x244#64) 0x17c ∗ ptsToUninit (spF + 0x530#64) 0x720 ∗
          MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
          ((ptsToU64 (a.futPtr + 0xe0#64) .full wCapL ∗
            ptsTo (a.futPtr + 0xe8#64) .full bs360) -∗
              SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd)) ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          RustVecU8Own m.Block a.remoteAddrPtr dqR rName ∗
          ptsToU8 (a.remoteAddrPtr + 24#64) dqR rDev ∗
          ptsTo (a.remoteAddrPtr + 25#64) dqR pad7R ∗
          DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
          DirOwn m.Block (a.identityStorePtr + 40#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
          fdCredit 1 ∗ fsEntries dqFs entries ∗ Frame) post := by
    intro rD1 hcsD1
    have hsimdD1 : SimdV10To15Eq rb0 rD1 := simdV10To15Eq_step hsimdPD1 hcsD1
    rw [regs_eq_of_fields rD1
      { rD1 with sp := spF, x19 := a.futPtr, x21 := rL1.x0, x22 := word64OfBytesLE bs360 0,
                 x23 := (word32OfBytesLE ((bs360.drop 8).take 40) 0).zeroExtend 64,
                 x24 := pl.atomAddr loadSessionFutVtAtom.id, x25 := wCapL, x26 := spF + 0x350#64,
                 x27 := spF + 0x220#64, x28 := a.cxPtr }
      (hsp := hcsD1.sp_eq) (h19 := hcsD1.x19_eq) (h21 := hcsD1.x21_eq) (h22 := hcsD1.x22_eq)
      (h23 := hcsD1.x23_eq) (h24 := hcsD1.x24_eq) (h25 := hcsD1.x25_eq) (h26 := hcsD1.x26_eq)
      (h27 := hcsD1.x27_eq) (h28 := hcsD1.x28_eq)]
    have hfree_rem : m.freeStackNeed ≤ rem - 3264 := by omega
    sym_steps to 0x54
    sym_call (liftSubSymOk bug07MdpAtom.id b07Win01c0Atom 0x01c0 (hdealloc_ok rL1.x0 24 paL saL))
    have hcsDe1 := ‹CalleeSavedPreserved _ _›
    sym_steps; sym_branch hbr2; swap
    · exact False.elim (neg2_add2_ne_zero hcap_ne2 (by simpa using hbr2))
    sym_bind_regs r30c
    have hsimd30c : SimdV10To15Eq rb0 r30c := simd_after_call hsimdD1 hcsDe1
    b07_exit_to ctx 0x030c#64
    -- Drop `vt_load_session` & `loadSessionFutVt`, unpack `MdpArgsBlock` + copy 352 B (`b07Win030cAtom`)
    sep_rw [
      ← uninit_merge_off a.futPtr 0xe0 16 0x1d0 0xf0 0x1e0,
      ← uninit_merge_off a.futPtr 0xf0 4 0x1cc 0xf4 0x1d0,
      ← uninit_merge_off a.futPtr 0xf4 32 0x1ac 0x114 0x1cc,
      ← uninit_merge_off a.futPtr 0x114 4 0x1a8 0x118 0x1ac,
      ← uninit_merge_off a.futPtr 0x118 312 0x70 0x250 0x1a8
    ]
    refine reaches_with_sub bug07MdpAtom b07Win030cAtom 0x030c 0 hmdp hno_ven b07Win030cAtom_ok rfl
      (by sep_frame; exact Entails.rfl) fun hsub30c hven30c => ?_
    have _ := hsub30c; have _ := hven30c b07Win030cAtom.id 0x34
    sym_steps 3; sym_branch hbr1
    · exact False.elim (neg1_add1_ne_zero hcap_ne1 (by simpa using hbr1))
    have hp220 := ptsToU128_pair_eq (spF + 0x220#64)
      (word128OfBytesLE (((bs360.drop 8).take 40).drop 4) 0)
      (word128OfBytesLE (((bs360.drop 8).take 40).drop 20) 0)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp220
    sep_rw [← hp220, ← uninit_merge_off a.futPtr 0xf4 16 16 0x104 32]
    sym_steps to 0x34
    have h312_dst2 : (a.futPtr + 0x118#64).toNat +
        (BitVec.zeroExtend 64 (BitVec.truncate 32 312#64)).toNat ≤ 2 ^ 64 := by bv_omega
    have h312_src2 : (spF + 0xe8#64).toNat +
        (BitVec.zeroExtend 64 (BitVec.truncate 32 312#64)).toNat ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
    sym_call (liftSubSymOk bug07MdpAtom.id b07Win030cAtom 0x030c (hmem_ok .full (bs360.drop 48)))
    have hcsMc2 := ‹CalleeSavedPreserved _ _›
    sym_steps; sym_bind_regs r378
    have hsimd378 : SimdV10To15Eq rb0 r378 := simd_after_call hsimd30c hcsMc2
    b07_exit_to ctx 0x0378#64
    -- 3. Reconstruct `SessionRecordRawOwn`, run `is_trusted_identity` + poll + drop (`b07Win0378Atom`)
    -- Reassemble `MdpArgsBlock` at `a.futPtr + 0x70#64` and `ptsTo (a.futPtr + 0xf0#64) (bs360.drop 8)`
    have hpack_352 :
        (ptsTo (a.futPtr + 0xf0#64) .full
          (leBytes32 (word32OfBytesLE ((bs360.drop 8).take 40) 0)) ∗
          ptsTo (a.futPtr + 0xf4#64) .full
            (leBytes128 (word128OfBytesLE (((bs360.drop 8).take 40).drop 4) 0)) ∗
          ptsTo (a.futPtr + 0x104#64) .full
            (leBytes128 (word128OfBytesLE (((bs360.drop 8).take 40).drop 20) 0)) ∗
          ptsTo (a.futPtr + 0x114#64) .full
            (leBytes32 (word32OfBytesLE (((bs360.drop 8).take 40).drop 36) 0)) ∗
          ptsTo (a.futPtr + 0x118#64) .full (bs360.drop 48)) ⊢
        ptsTo (a.futPtr + 0xf0#64) .full (bs360.drop 8) := by
      have h40 := (b07_split_tail40_4_16_16_4 (a.futPtr + 0xf0#64)
        (bs := (bs360.drop 8).take 40) (by simp [hbs360])).symm
      dsimp only [ptsToU32, ptsToU128] at h40
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h40
      have hap : (ptsTo (a.futPtr + 0xf0#64) .full ((bs360.drop 8).take 40) ∗
          ptsTo (a.futPtr + 0x118#64) .full (bs360.drop 48)) =
          ptsTo (a.futPtr + 0xf0#64) .full (bs360.drop 8) := by
        have h := (ptsTo_append (addr := a.futPtr + 0xf0#64) (dq := .full)
          (bs1 := (bs360.drop 8).take 40) (bs2 := (bs360.drop 8).drop 40) (by simp [hbs360])).symm
        rw [List.take_append_drop, show ((bs360.drop 8).take 40).length = 40 by simp [hbs360],
          List.drop_drop] at h
        simpa only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] using h
      refine Entails.trans (by sep_perm)
        (Entails.trans (sepConj_mono_left _ (Entails.of_eq h40)) (Entails.of_eq hap))
    refine reaches_apply_sub hpack_352 (by sep_frame; exact Entails.rfl) ?_
    -- Forget dead initial args `0..0x70` and dead scratch `spF + 0..0xe0`, `0xe8..0x530`, `fut+0x2c8..0x2d8`
    refine reaches_forget_u64 a.futPtr _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 8#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 16#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 24#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo (a.futPtr + 32#64) 16 (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo (a.futPtr + 48#64) 16 (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo (a.futPtr + 64#64) 16 (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo (a.futPtr + 80#64) 16 (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo (a.futPtr + 96#64) 16 (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_u64 (a.futPtr + 0x2c8#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0x2d0#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo (a.futPtr + 0x2c0#64) 1 (by sep_frame; exact Entails.rfl) rfl ?_
    refine reaches_forget_u64 spF _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo (spF + 0xe8#64) 312 (by sep_frame; exact Entails.rfl) (by simp [hbs360]) ?_
    refine reaches_forget_ptsTo (spF + 0x220#64) 16 (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo (spF + 0x230#64) 16 (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_u32 (spF + 0x240#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x3c0#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x3c8#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u32 (spF + 0x3d0#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo (spF + 0x3d4#64) 16 (by dsimp only [ptsToU128]; sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo (spF + 0x3e4#64) 16 (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_u32 (spF + 0x3f4#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo (spF + 0x3f8#64) 312 (by sep_frame; exact Entails.rfl) (by simp [hbs360]) ?_
    sep_rw [
      uninit_merge a.futPtr 8 8 16, uninit_merge a.futPtr 16 8 24, uninit_merge a.futPtr 24 8 32,
      uninit_merge a.futPtr 32 16 48, uninit_merge a.futPtr 48 16 64, uninit_merge a.futPtr 64 16 80,
      uninit_merge a.futPtr 80 16 96, uninit_merge a.futPtr 96 16 0x70,
      uninit_merge_off a.futPtr 0x2c8 8 8 0x2d0 16,
      uninit_merge_off a.futPtr 0x2c8 16 0x500 0x2d8 0x510,
      uninit_merge spF 8 0xd8 0xe0,
      uninit_merge_off spF 0xe8 312 16 0x220 328,
      uninit_merge_off spF 0xe8 328 16 0x230 344,
      uninit_merge_off spF 0xe8 344 4 0x240 348,
      uninit_merge_off spF 0xe8 348 0x17c 0x244 0x2d8,
      uninit_merge_off spF 0xe8 0x2d8 8 0x3c0 0x2e0,
      uninit_merge_off spF 0xe8 0x2e0 8 0x3c8 0x2e8,
      uninit_merge_off spF 0xe8 0x2e8 4 0x3d0 0x2ec,
      uninit_merge_off spF 0xe8 0x2ec 16 0x3d4 0x2fc,
      uninit_merge_off spF 0xe8 0x2fc 16 0x3e4 0x30c,
      uninit_merge_off spF 0xe8 0x30c 4 0x3f4 0x310,
      uninit_merge_off spF 0xe8 0x310 312 0x3f8 0x448,
      uninit_merge_off spF 0xe8 0x448 0x720 0x530 0xb68
    ]
    -- Split `MdpArgsBlock` at `0x70..0xe0` for `0x378` loads
    have h70_sp :
        (ptsTo (a.futPtr + 0x70#64) .full (leBytes64 a.ctPtr ++ leBytes64 a.remoteAddrPtr ++
            (leBytes64 a.localAddrPtr ++ leBytes64 a.sessionStorePtr)) ∗
          ptsTo (a.futPtr + 0x90#64) .full (leBytes64 (pl.atomAddr sessionStoreVtAtom.id) ++
            leBytes64 a.identityStorePtr ++
            (leBytes64 (pl.atomAddr identityStoreVtAtom.id) ++ leBytes64 a.preKeyStorePtr)) ∗
          ptsTo (a.futPtr + 0xb0#64) .full (leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++
            leBytes64 a.signedPreKeyStorePtr ++
            (leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 a.kyberPreKeyStorePtr)) ∗
          ptsTo (a.futPtr + 0xd0#64) .full
            (leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id) ++ leBytes64 a.csprngPtr)) =
        MdpArgsBlock pl (a.futPtr + 0x70#64) a := by
      dsimp only [MdpArgsBlock]
      simp only [ptsTo_quad64_split, ptsTo_pair64_split, BitVec.add_assoc, BitVec.reduceAdd,
        sepConj_assoc]
    sep_rw [Entails.of_eq h70_sp]
    -- Split `a.futPtr + 0x2c8..0x7d8` and `spF + 0..0xe0`, `0xe8..0xc50` for `b07Win0378Atom`
    have h2c8_sp := ptsToUninit_eq_segments (base := a.futPtr + 0x2c8#64)
      [16, 8, 8, 32, 32, 8, 32, 32, 16, 8, 8, 1, 7, 8, 8, 0x80,
       8, 8, 8, 8, 8, 8, 8, 8, 0x28, 8, 8, 8, 8, 0x42, 1, 0x2e5] (by decide)
    dsimp only [UninitSegments, listNatSum] at h2c8_sp
    simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at h2c8_sp
    sep_rw [
      Entails.of_eq h2c8_sp,
      ← uninit_merge spF 0xa0 0x40 0xe0,
      ← uninit_merge_off spF 0xa0 8 0x38 0xa8 0x40,
      ← uninit_merge_off spF 0xa8 8 0x30 0xb0 0x38,
      ← uninit_merge_off spF 0xb0 16 0x20 0xc0 0x30,
      ← uninit_merge_off spF 0xc0 16 16 0xd0 0x20,
      ← uninit_merge_off spF 0xd0 8 8 0xd8 16,
      ← uninit_merge_off spF 0xe8 0x2d8 0x890 0x3c0 0xb68,
      ← uninit_merge_off spF 0x3c0 48 0x860 0x3f0 0x890
    ]
    dsimp only [MdpArgsBlock, PreKeySignalMessageOwn]; sym_open_inv as ⟨pad7Pm, hct248_p, hpad7Pm⟩
    have hrepack_pm :
        (SignalMessageOwn m.Block a.ctPtr dqCt pm.message innerAddrs ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptPreKeyIdAt (a.ctPtr + 0x78#64) dqCt pm.preKeyId ∗
          LibsignalBinary.Proofs.Protocol.DefsLayout.RustBoxSliceOwn m.Block (a.ctPtr + 0x80#64) dqCt pm.serialized ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptKyberPayloadOwn m.Block (a.ctPtr + 0x90#64) dqCt pm.kyberPayload ∗
          PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗
          IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey ∗
          ptsToU32 (a.ctPtr + 0xe8#64) dqCt pm.registrationId ∗
          ptsToU32 (a.ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗
          ptsToU8 (a.ctPtr + 0xf0#64) dqCt pm.messageVersion ∗
          ptsTo (a.ctPtr + 0xf1#64) dqCt pad7Pm) ⊢
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs := by
      unfold PreKeySignalMessageOwn; refine Entails.trans ?_ (sepExists_intro _ pad7Pm)
      rw [pure_eq_emp ⟨hct248_p, hpad7Pm⟩, emp_sepConj]; exact Entails.rfl
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    -- Group `MdpArgsBlock` pairs for `ldur`/`ldr q` at `0x378..0x3b0`
    have hm70 := (ptsTo_pair64_split (a.futPtr + 0x70#64) a.ctPtr a.remoteAddrPtr).symm
    have hm98 := (ptsTo_pair64_split (a.futPtr + 0x98#64) a.identityStorePtr (pl.atomAddr identityStoreVtAtom.id)).symm
    have hma8 := (ptsTo_pair64_split (a.futPtr + 0xa8#64) a.preKeyStorePtr (pl.atomAddr preKeyStoreVtAtom.id)).symm
    have hmb8 := (ptsTo_pair64_split (a.futPtr + 0xb8#64) a.signedPreKeyStorePtr (pl.atomAddr signedPreKeyStoreVtAtom.id)).symm
    have hmc8 := (ptsTo_pair64_split (a.futPtr + 0xc8#64) a.kyberPreKeyStorePtr (pl.atomAddr kyberPreKeyStoreVtAtom.id)).symm
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm70 hm98 hma8 hmb8 hmc8
    sep_rw [Entails.of_eq hm70, Entails.of_eq hm98, Entails.of_eq hma8, Entails.of_eq hmb8, Entails.of_eq hmc8]
    refine reaches_pers_extract (vt_is_trusted_id_of hvt) (hk := ?_)
    refine reaches_with_fut_vt sdeps.vt_is_trusted_id (hk := ?_); dsimp only
    refine reaches_with_sub bug07MdpAtom b07Win0378Atom 0x0378 0 hmdp hno_ven b07Win0378Atom_ok rfl
      (by sep_frame; exact Entails.rfl) fun hsub378 hven378 => ?_
    have _ := hsub378; have _ := hven378 b07Win0378Atom.id 0x10c
    sym_steps to 0x3c
    simp only [leBytes128_append64]
    sep_rw [Entails.of_eq (ptsTo_pair64_split (a.futPtr + 0x2c8#64) a.ctPtr a.remoteAddrPtr),
      Entails.of_eq (ptsTo_quad64_split (a.futPtr + 0x2e8#64) a.identityStorePtr
        (pl.atomAddr identityStoreVtAtom.id) a.preKeyStorePtr (pl.atomAddr preKeyStoreVtAtom.id)),
      Entails.of_eq (ptsTo_quad64_split (a.futPtr + 0x308#64) a.signedPreKeyStorePtr
        (pl.atomAddr signedPreKeyStoreVtAtom.id) a.kyberPreKeyStorePtr
        (pl.atomAddr kyberPreKeyStoreVtAtom.id))]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    -- Fold `SessionRecordRawOwn` at `a.futPtr + 0xe0#64`
    have hfold_rec :
        (ptsTo (a.futPtr + 0xe0#64) .full (leBytes64 wCapL ++ leBytes64 (word64OfBytesLE bs360 0)) ∗
          ptsTo (a.futPtr + 0xf0#64) .full (bs360.drop 8) ∗
          ((ptsToU64 (a.futPtr + 0xe0#64) .full wCapL ∗
            ptsTo (a.futPtr + 0xe8#64) .full bs360) -∗
              SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd))) ⊢
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd) := by
      rw [ptsTo_pair64_split (a.futPtr + 0xe0#64) wCapL (word64OfBytesLE bs360 0),
        show (a.futPtr + 0xe0#64) + 8#64 = a.futPtr + 0xe8#64 by bv_omega,
        sepConj_assoc, ← sepConj_assoc (ptsToU64 (a.futPtr + 0xe8#64) .full (word64OfBytesLE bs360 0))]
      have hjoin360 : (ptsToU64 (a.futPtr + 0xe8#64) .full (word64OfBytesLE bs360 0) ∗
          ptsTo (a.futPtr + 0xf0#64) .full (bs360.drop 8)) =
          ptsTo (a.futPtr + 0xe8#64) .full bs360 := by
        have h := (split_ptsTo_word64 (a.futPtr + 0xe8#64) (bs := bs360) (n := 352) (by omega)).symm
        simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h
      rw [hjoin360, ← sepConj_assoc]; exact sepImp_mp_swap _ _
    refine reaches_apply_sub hfold_rec (by sep_frame; exact Entails.rfl) ?_
    have hq2d0 := (ptsTo_quad64_split (a.futPtr + 0x2d0#64) a.remoteAddrPtr a.localAddrPtr
      (a.futPtr + 0xe0#64) a.identityStorePtr).symm
    have hq2f0 := (ptsTo_quad64_split (a.futPtr + 0x2f0#64) (pl.atomAddr identityStoreVtAtom.id)
      a.preKeyStorePtr (pl.atomAddr preKeyStoreVtAtom.id) a.signedPreKeyStorePtr).symm
    have hp310 := (ptsTo_pair64_split (a.futPtr + 0x310#64) (pl.atomAddr signedPreKeyStoreVtAtom.id)
      a.kyberPreKeyStorePtr).symm
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hq2d0 hq2f0 hp310
    sep_rw [Entails.of_eq hq2d0]; sym_steps to 0x40; sep_rw [Entails.of_eq hq2d0.symm]
    sym_steps to 0x54; sep_rw [Entails.of_eq hq2f0]; sym_steps to 0x58; sep_rw [Entails.of_eq hq2f0.symm]
    sym_steps to 0x6c; sep_rw [Entails.of_eq hp310]; sym_steps to 0x7c; sep_rw [Entails.of_eq hp310.symm]
    simp only [truncate64_append64, word128_quad64_16_r, leBytes128_word128_pair64, leBytes128_append64]
    sym_steps to 0x80; sym_step; sym_bind_regs rCallT
    have hsimdCT : SimdV10To15Eq rb0 rCallT := simdV10To15Eq_upd hsimd378
    have hpa32 : mallocPhysCost 32 ≤ paL := by omega
    have hsa32 : mallocSlotsCost 32 ≤ saL := by omega
    refine reaches_blr_call (rb := rCallT) (cap := rem - 3264)
      (nextPc := (shiftAtomPl pl bug07MdpAtom.id b07Win0378Atom.id 0x0378).atomAddr b07Win0378Atom.id + 0x84#64)
      (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
        (sdeps.is_trusted_id_ok a.identityStorePtr a.remoteAddrPtr (a.ctPtr + 0xc8#64) 1#8 paL saL))
      hspF_al rfl (by dsimp [isTrustedIdentitySpec]; omega)
      (by dsimp only [isTrustedIdentitySpec]
          rw [pure_eq_emp ⟨rfl, rfl, rfl, rfl, hpa32, hsa32⟩, emp_sepConj]; sep_frame; try exact Entails.rfl)
      fun rT1 hcsT1 => ?_
    dsimp only [isTrustedIdentitySpec]; sym_open_inv as ⟨hvt_t1⟩
    have hsimdT1 : SimdV10To15Eq rb0 rT1 := simdV10To15Eq_step hsimdCT hcsT1
    rw [regs_eq_of_fields rT1
      { rT1 with sp := spF, x1 := pl.atomAddr isTrustedIdentityFutVtAtom.id, x19 := a.futPtr,
                 x21 := a.futPtr + 0x390#64, x26 := spF + 0x350#64, x28 := a.cxPtr }
      (hsp := hcsT1.sp_eq) (h1 := hvt_t1) (h19 := hcsT1.x19_eq) (h21 := hcsT1.x21_eq)
      (h26 := hcsT1.x26_eq) (h28 := hcsT1.x28_eq)]
    sym_steps to 0x98; sym_step; sym_bind_regs rPollT
    have hpaPT : cliStoresSpqrOps.pollPhys ≤ paL - mallocPhysCost 32 := by omega
    have hsaPT : cliStoresSpqrOps.pollSlots ≤ saL - mallocSlotsCost 32 := by omega
    refine reaches_apply_sub href_in (by sep_frame; exact Entails.rfl) ?_
    refine reaches_blr_call (rb := rPollT) (cap := rem - 3264)
      (nextPc := (shiftAtomPl pl bug07MdpAtom.id b07Win0378Atom.id 0x0378).atomAddr b07Win0378Atom.id + 0x9c#64)
      (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
        (sdeps.poll_is_trusted_id_ok (spF + 0x3c0#64) rT1.x0 a.identityStorePtr a.remoteAddrPtr
          (a.ctPtr + 0xc8#64) 1#8 .full dqR dqCt dqFs entries chIdPeers rName rDev pm.identityKey
          (paL - mallocPhysCost 32) (saL - mallocSlotsCost 32)))
      hspF_al rfl (by dsimp [isTrustedIdentityPollSpec]; omega)
      (by dsimp only [isTrustedIdentityPollSpec]
          rw [pure_eq_emp ⟨rfl, rfl, h3c0_al, h3c0_48, hid80, hrn, hdvr_p, hpaPT, hsaPT⟩, emp_sepConj]
          sep_frame; try exact Entails.rfl)
      fun rT2 hcsT2 => ?_
    dsimp only [isTrustedIdentityPollSpec, CliAddressRef]; sym_open_inv as ⟨paT, saT, hpaT, hsaT, _⟩
    have hsimdT2 : SimdV10To15Eq rb0 rT2 := simdV10To15Eq_step hsimdT1 hcsT2
    refine reaches_bupd_sub (boxedFut32Trust_to_raw m.Block rT1.x0 a.identityStorePtr a.remoteAddrPtr
      (a.ctPtr + 0xc8#64) 1#8 1#8) (by sep_frame; exact Entails.rfl) ?_
    dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨htr_ne, _, _⟩
    rw [hpeer]; dsimp only [Option.map, PollReadyBoolResultOwn]
    simp only [beq_self_eq_true, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
    sym_open_inv as ⟨tail39T, _, hl39T⟩
    let bsT : List (BitVec 8) := 1#8 :: tail39T
    have hlT : bsT.length = 40 := by simp [bsT, hl39T]
    have hjoinT := b07_join_bool_tail40 (spF + 0x3c0#64) true tail39T hl39T
    simp only [↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd] at hjoinT
    sep_rw [Entails.of_eq hjoinT]
    have h40T_sp := split_tail40_words5 (spF + 0x3c8#64) hlT
    have hu64T_sp := split_u64_1_4_2_1 (spF + 0x3c8#64) (word64OfBytesLE bsT 0)
    have hu32T_sp := (ptsToU32_pair_u64 (spF + 0x3d8#64) (word64OfBytesLE (bsT.drop 16) 0)).symm
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h40T_sp hu64T_sp hu32T_sp
    sep_rw [Entails.of_eq h40T_sp, Entails.of_eq hu64T_sp, Entails.of_eq hu32T_sp]
    rw [regs_eq_of_fields rT2
      { rT2 with sp := spF, x19 := a.futPtr, x21 := a.futPtr + 0x390#64,
                 x26 := spF + 0x350#64, x28 := a.cxPtr }
      (hsp := hcsT2.sp_eq) (h19 := hcsT2.x19_eq) (h21 := hcsT2.x21_eq) (h26 := hcsT2.x26_eq)
      (h28 := hcsT2.x28_eq)]
    sym_steps to 0xf0; sym_bind_regs rPreD2
    have hsimdPD2 : SimdV10To15Eq rb0 rPreD2 := simdV10To15Eq_upd hsimdT2
    have hjoinD2 : ∀ rD2 : MachineRegs, CalleeSavedPreserved rPreD2 rD2 →
        Reaches onExit ((shiftAtomPl pl bug07MdpAtom.id b07Win0378Atom.id 0x0378).atomAddr b07Win0378Atom.id + 0xfc#64)
          ((CodeAtomLoaded b07Win0378Atom (shiftAtomPl pl bug07MdpAtom.id b07Win0378Atom.id 0x0378) ∗ ctx) ∗
            regsOwn rD2 ∗ StackBelow spF (rem - 3264) ∗
            ptsToU64 (pl.atomAddr isTrustedIdentityFutVtAtom.id) .discarded
              (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id) ∗
            ptsToU64 (pl.atomAddr isTrustedIdentityFutVtAtom.id + 8#64) .discarded 32#64 ∗
            ptsToU64 (pl.atomAddr isTrustedIdentityFutVtAtom.id + 16#64) .discarded 8#64 ∗
            ptsToU64 (pl.atomAddr isTrustedIdentityFutVtAtom.id + 24#64) .discarded
              (pl.atomAddr LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.isTrustedIdentityPollAtom.id) ∗
            ptsToUninit rT1.x0 32 ∗ m.Block rT1.x0 32 ∗ m.Heap paT saT ∗
            ptsToU64 (a.futPtr + 0x398#64) .full rT1.x0 ∗
            ptsToU64 (a.futPtr + 0x3a0#64) .full (pl.atomAddr isTrustedIdentityFutVtAtom.id) ∗
            ptsToU64 (a.futPtr + 0x328#64) .full a.ctPtr ∗
            ptsTo (a.futPtr + 0x330#64) .full (leBytes64 a.remoteAddrPtr ++ leBytes64 a.localAddrPtr ++
              (leBytes64 (a.futPtr + 0xe0#64) ++ leBytes64 a.identityStorePtr)) ∗
            ptsTo (a.futPtr + 0x350#64) .full (leBytes64 (pl.atomAddr identityStoreVtAtom.id) ++
              leBytes64 a.preKeyStorePtr ++
              (leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++ leBytes64 a.signedPreKeyStorePtr)) ∗
            ptsTo (a.futPtr + 0x370#64) .full
              (leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 a.kyberPreKeyStorePtr) ∗
            ptsToU64 (a.futPtr + 0x380#64) .full (pl.atomAddr kyberPreKeyStoreVtAtom.id) ∗
            ptsToU64 (a.futPtr + 0x388#64) .full (a.ctPtr + 0xc8#64) ∗
            ptsToU8 (a.futPtr + 0x390#64) .full 0#8 ∗
            ptsToUninit (a.futPtr + 0x428#64) 8 ∗ ptsToUninit (a.futPtr + 0x430#64) 8 ∗
            ptsToUninit (a.futPtr + 0x438#64) 8 ∗ ptsToUninit (a.futPtr + 0x440#64) 8 ∗
            ptsToUninit (a.futPtr + 0x448#64) 8 ∗ ptsToUninit (a.futPtr + 0x450#64) 8 ∗
            ptsToUninit (a.futPtr + 0x458#64) 8 ∗ ptsToUninit (a.futPtr + 0x460#64) 8 ∗
            ptsToUninit (a.futPtr + 0x490#64) 8 ∗ ptsToUninit (a.futPtr + 0x498#64) 8 ∗
            ptsToUninit (a.futPtr + 0x4a0#64) 8 ∗ ptsToUninit (a.futPtr + 0x4a8#64) 8 ∗
            ptsToUninit (a.futPtr + 0x4f2#64) 1 ∗
            ptsToUninit (spF + 0xa0#64) 8 ∗
            ptsTo (spF + 0xc0#64) .full (leBytes64 a.cxPtr ++ leBytes64 (a.futPtr + 0x390#64)) ∗
            ptsToU64 (spF + 0xd0#64) .full
              (((word64OfBytesLE (bsT.drop 16) 0).truncate 32).zeroExtend 64) ∗
            ptsTo (spF + 0xb0#64) .full
              (leBytes64 (((word64OfBytesLE (bsT.drop 16) 0 >>> 32).truncate 32).zeroExtend 64) ++
                leBytes64 (word64OfBytesLE (bsT.drop 8) 0)) ∗
            ptsTo (a.futPtr + 0x70#64) .full (leBytes64 a.ctPtr ++ leBytes64 a.remoteAddrPtr) ∗
            ptsToU64 (a.futPtr + 0x80#64) .full a.localAddrPtr ∗
            ptsToU64 (a.futPtr + 0x88#64) .full a.sessionStorePtr ∗
            ptsToU64 (a.futPtr + 0x90#64) .full (pl.atomAddr sessionStoreVtAtom.id) ∗
            ptsTo (a.futPtr + 0x98#64) .full
              (leBytes64 a.identityStorePtr ++ leBytes64 (pl.atomAddr identityStoreVtAtom.id)) ∗
            ptsTo (a.futPtr + 0xa8#64) .full
              (leBytes64 a.preKeyStorePtr ++ leBytes64 (pl.atomAddr preKeyStoreVtAtom.id)) ∗
            ptsTo (a.futPtr + 0xb8#64) .full
              (leBytes64 a.signedPreKeyStorePtr ++ leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id)) ∗
            ptsTo (a.futPtr + 0xc8#64) .full
              (leBytes64 a.kyberPreKeyStorePtr ++ leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id)) ∗
            ptsToU64 (a.futPtr + 0xd8#64) .full a.csprngPtr ∗
            SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd) ∗
            ptsToUninit a.futPtr 0x70 ∗ ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗
            ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗
            ptsToU64 (a.futPtr + 0x2c8#64) .full a.ctPtr ∗
            ptsToU64 (a.futPtr + 0x2d0#64) .full a.remoteAddrPtr ∗
            ptsToU64 (a.futPtr + 0x2d8#64) .full a.localAddrPtr ∗
            ptsToU64 (a.futPtr + 0x2e0#64) .full (a.futPtr + 0xe0#64) ∗
            ptsToU64 (a.futPtr + 0x2e8#64) .full a.identityStorePtr ∗
            ptsToU64 (a.futPtr + 0x2f0#64) .full (pl.atomAddr identityStoreVtAtom.id) ∗
            ptsToU64 (a.futPtr + 0x2f8#64) .full a.preKeyStorePtr ∗
            ptsToU64 (a.futPtr + 0x300#64) .full (pl.atomAddr preKeyStoreVtAtom.id) ∗
            ptsToU64 (a.futPtr + 0x308#64) .full a.signedPreKeyStorePtr ∗
            ptsToU64 (a.futPtr + 0x310#64) .full (pl.atomAddr signedPreKeyStoreVtAtom.id) ∗
            ptsToU64 (a.futPtr + 0x318#64) .full a.kyberPreKeyStorePtr ∗
            ptsToU64 (a.futPtr + 0x320#64) .full (pl.atomAddr kyberPreKeyStoreVtAtom.id) ∗
            ptsToUninit (a.futPtr + 0x391#64) 7 ∗ ptsToUninit (a.futPtr + 0x3a8#64) 0x80 ∗
            ptsToUninit (a.futPtr + 0x468#64) 0x28 ∗ ptsToUninit (a.futPtr + 0x4b0#64) 0x42 ∗
            ptsToUninit (a.futPtr + 0x4f3#64) 0x2e5 ∗
            ptsToUninit spF 0xa0 ∗ ptsToUninit (spF + 0xa8#64) 8 ∗
            ptsToUninit (spF + 0xd8#64) 8 ∗ ptsToU64 (spF + 0xe0#64) .full a.pollSretPtr ∗
            ptsToUninit (spF + 0xe8#64) 0x2d8 ∗
            ptsToU64 (spF + 0x3c0#64) .full resultOkNeg2Word ∗
            ptsToU8 (spF + 0x3c8#64) .full ((word64OfBytesLE bsT 0).truncate 8) ∗
            ptsToU32 (spF + 0x3c9#64) .full ((word64OfBytesLE bsT 0 >>> 8).truncate 32) ∗
            ptsToU16 (spF + 0x3cd#64) .full ((word64OfBytesLE bsT 0 >>> 40).truncate 16) ∗
            ptsToU8 (spF + 0x3cf#64) .full ((word64OfBytesLE bsT 0 >>> 56).truncate 8) ∗
            ptsToU64 (spF + 0x3d0#64) .full (word64OfBytesLE (bsT.drop 8) 0) ∗
            ptsToU32 (spF + 0x3d8#64) .full ((word64OfBytesLE (bsT.drop 16) 0).truncate 32) ∗
            ptsToU32 (spF + 0x3dc#64) .full ((word64OfBytesLE (bsT.drop 16) 0 >>> 32).truncate 32) ∗
            ptsToU64 (spF + 0x3e0#64) .full (word64OfBytesLE (bsT.drop 24) 0) ∗
            ptsToU64 (spF + 0x3e8#64) .full (word64OfBytesLE (bsT.drop 32) 0) ∗
            ptsToUninit (spF + 0x3f0#64) 0x860 ∗ MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
            SignalMessageOwn m.Block a.ctPtr dqCt pm.message innerAddrs ∗
            LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptPreKeyIdAt (a.ctPtr + 0x78#64) dqCt pm.preKeyId ∗
            LibsignalBinary.Proofs.Protocol.DefsLayout.RustBoxSliceOwn m.Block (a.ctPtr + 0x80#64) dqCt pm.serialized ∗
            LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptKyberPayloadOwn m.Block (a.ctPtr + 0x90#64) dqCt pm.kyberPayload ∗
            PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗
            IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey ∗
            ptsToU32 (a.ctPtr + 0xe8#64) dqCt pm.registrationId ∗
            ptsToU32 (a.ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗
            ptsToU8 (a.ctPtr + 0xf0#64) dqCt pm.messageVersion ∗
            ptsTo (a.ctPtr + 0xf1#64) dqCt pad7Pm ∗
            RustVecU8Own m.Block a.remoteAddrPtr dqR rName ∗
            ptsToU8 (a.remoteAddrPtr + 24#64) dqR rDev ∗
            ptsTo (a.remoteAddrPtr + 25#64) dqR pad7R ∗
            DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
            DirOwn m.Block (a.identityStorePtr + 40#64)
              (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
            fdCredit 1 ∗ fsEntries dqFs entries ∗ Frame) post := by
      intro rD2 hcsD2
      have hsimdD2 : SimdV10To15Eq rb0 rD2 := simdV10To15Eq_step hsimdPD2 hcsD2
      have hw23_tr : ((word64OfBytesLE bsT 0).truncate 8).zeroExtend 64 = (1#64 : BitVec 64) := by
        rw [word64_cons_trunc8 tail39T (by omega)]; rfl
      rw [regs_eq_of_fields rD2
        { rD2 with sp := spF, x19 := a.futPtr, x21 := rT1.x0, x22 := resultOkNeg2Word,
                   x23 := 1#64, x24 := pl.atomAddr isTrustedIdentityFutVtAtom.id }
        (hsp := hcsD2.sp_eq) (h19 := hcsD2.x19_eq) (h21 := hcsD2.x21_eq)
        (h22 := hcsD2.x22_eq) (h23 := hcsD2.x23_eq.trans hw23_tr) (h24 := hcsD2.x24_eq)]
      sym_steps to 0x10c
      sym_call (liftSubSymOk bug07MdpAtom.id b07Win0378Atom 0x0378 (hdealloc_ok rT1.x0 32 paT saT))
      have hcsDe2 := ‹CalleeSavedPreserved _ _›
      sep_rw [
        Entails.of_eq (ptsTo_quad64_split (a.futPtr + 0x330#64) a.remoteAddrPtr a.localAddrPtr
          (a.futPtr + 0xe0#64) a.identityStorePtr),
        Entails.of_eq (ptsTo_quad64_split (a.futPtr + 0x350#64)
          (pl.atomAddr identityStoreVtAtom.id) a.preKeyStorePtr
          (pl.atomAddr preKeyStoreVtAtom.id) a.signedPreKeyStorePtr),
        Entails.of_eq (ptsTo_pair64_split (a.futPtr + 0x370#64)
          (pl.atomAddr signedPreKeyStoreVtAtom.id) a.kyberPreKeyStorePtr),
        Entails.of_eq (ptsTo_pair64_split (spF + 0xc0#64) a.cxPtr (a.futPtr + 0x390#64))
      ]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      sym_steps; sym_bind_regs r0600
      have hsimd0600 : SimdV10To15Eq rb0 r0600 := simd_after_call hsimdD2 hcsDe2
      b07_exit_to ctx 0x0600#64
      -- Repack `MdpArgsBlock`, `PreKeySignalMessageOwn`, `CliAddressOwn`, forget dead regions
      sep_rw [Entails.of_eq hm70.symm, Entails.of_eq hm98.symm, Entails.of_eq hma8.symm,
        Entails.of_eq hmb8.symm, Entails.of_eq hmc8.symm]
      refine reaches_apply_sub hrepack_pm (by sep_frame; exact Entails.rfl) ?_
      refine reaches_apply_sub hrepack_addr (by sep_frame; exact Entails.rfl) ?_
      sep_rw [Entails.of_eq hu64T_sp.symm, Entails.of_eq hu32T_sp.symm, Entails.of_eq h40T_sp.symm]
      refine reaches_forget_u64 (spF + 0x3c0#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_ptsTo (spF + 0x3c8#64) 40 (by sep_frame; exact Entails.rfl) hlT ?_
      refine reaches_forget_ptsTo (spF + 0xb0#64) 16 (by sep_frame; exact Entails.rfl) (by simp) ?_
      refine reaches_forget_u64 (spF + 0xc8#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (a.futPtr + 0x2c8#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (a.futPtr + 0x2d0#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (a.futPtr + 0x2d8#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (a.futPtr + 0x2e0#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (a.futPtr + 0x2e8#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (a.futPtr + 0x2f0#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (a.futPtr + 0x2f8#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (a.futPtr + 0x300#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (a.futPtr + 0x308#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (a.futPtr + 0x310#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (a.futPtr + 0x318#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (a.futPtr + 0x320#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (a.futPtr + 0x328#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (a.futPtr + 0x338#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (a.futPtr + 0x340#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (a.futPtr + 0x348#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (a.futPtr + 0x350#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (a.futPtr + 0x358#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (a.futPtr + 0x360#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (a.futPtr + 0x368#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (a.futPtr + 0x370#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (a.futPtr + 0x378#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (a.futPtr + 0x380#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_ptsTo (a.futPtr + 0x390#64) 1 (by sep_frame; exact Entails.rfl) rfl ?_
      refine reaches_forget_u64 (a.futPtr + 0x398#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (a.futPtr + 0x3a0#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (a.futPtr + 0x428#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (a.futPtr + 0x430#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (a.futPtr + 0x438#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (a.futPtr + 0x440#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (a.futPtr + 0x448#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (a.futPtr + 0x450#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (a.futPtr + 0x458#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (a.futPtr + 0x460#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (a.futPtr + 0x490#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (a.futPtr + 0x498#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (a.futPtr + 0x4a0#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (a.futPtr + 0x4a8#64) _ (by sep_frame; exact Entails.rfl) ?_
      sep_rw [
        uninit_merge_off a.futPtr 0x2c1 7 8 0x2c8 15,
        uninit_merge_off a.futPtr 0x2c1 15 8 0x2d0 23,
        uninit_merge_off a.futPtr 0x2c1 23 8 0x2d8 31,
        uninit_merge_off a.futPtr 0x2c1 31 8 0x2e0 39,
        uninit_merge_off a.futPtr 0x2c1 39 8 0x2e8 47,
        uninit_merge_off a.futPtr 0x2c1 47 8 0x2f0 55,
        uninit_merge_off a.futPtr 0x2c1 55 8 0x2f8 63,
        uninit_merge_off a.futPtr 0x2c1 63 8 0x300 71,
        uninit_merge_off a.futPtr 0x2c1 71 8 0x308 79,
        uninit_merge_off a.futPtr 0x2c1 79 8 0x310 87,
        uninit_merge_off a.futPtr 0x2c1 87 8 0x318 95,
        uninit_merge_off a.futPtr 0x2c1 95 8 0x320 103,
        uninit_merge_off a.futPtr 0x2c1 103 8 0x328 0x6f,
        uninit_merge_off a.futPtr 0x338 8 8 0x340 16,
        uninit_merge_off a.futPtr 0x338 16 8 0x348 24,
        uninit_merge_off a.futPtr 0x338 24 8 0x350 32,
        uninit_merge_off a.futPtr 0x338 32 8 0x358 40,
        uninit_merge_off a.futPtr 0x338 40 8 0x360 48,
        uninit_merge_off a.futPtr 0x338 48 8 0x368 56,
        uninit_merge_off a.futPtr 0x338 56 8 0x370 64,
        uninit_merge_off a.futPtr 0x338 64 8 0x378 72,
        uninit_merge_off a.futPtr 0x338 72 8 0x380 0x50,
        uninit_merge_off a.futPtr 0x390 1 7 0x391 8,
        uninit_merge_off a.futPtr 0x390 8 8 0x398 16,
        uninit_merge_off a.futPtr 0x390 16 8 0x3a0 24,
        uninit_merge_off a.futPtr 0x390 24 0x80 0x3a8 0x98,
        uninit_merge_off a.futPtr 0x390 0x98 8 0x428 0xa0,
        uninit_merge_off a.futPtr 0x390 0xa0 8 0x430 0xa8,
        uninit_merge_off a.futPtr 0x390 0xa8 8 0x438 0xb0,
        uninit_merge_off a.futPtr 0x390 0xb0 8 0x440 0xb8,
        uninit_merge_off a.futPtr 0x390 0xb8 8 0x448 0xc0,
        uninit_merge_off a.futPtr 0x390 0xc0 8 0x450 0xc8,
        uninit_merge_off a.futPtr 0x390 0xc8 8 0x458 0xd0,
        uninit_merge_off a.futPtr 0x390 0xd0 8 0x460 0xd8,
        uninit_merge_off a.futPtr 0x390 0xd8 0x28 0x468 0x100,
        uninit_merge_off a.futPtr 0x390 0x100 8 0x490 0x108,
        uninit_merge_off a.futPtr 0x390 0x108 8 0x498 0x110,
        uninit_merge_off a.futPtr 0x390 0x110 8 0x4a0 0x118,
        uninit_merge_off a.futPtr 0x390 0x118 8 0x4a8 0x120,
        uninit_merge_off a.futPtr 0x390 0x120 0x42 0x4b0 0x162,
        uninit_merge_off spF 0xa8 8 16 0xb0 0x18,
        uninit_merge_off spF 0xe8 0x2d8 8 0x3c0 0x2e0,
        uninit_merge_off spF 0xe8 0x2e0 40 0x3c8 0x308,
        uninit_merge_off spF 0xe8 0x308 0x860 0x3f0 0xb68
      ]
      exact Reaches.mono_pre
        (by dsimp only [MdpArgsBlock, spF, ptsToU8, ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel)
        (hcont r0600 paT saT (((word64OfBytesLE (bsT.drop 16) 0).truncate 32).zeroExtend 64)
          rfl rfl rfl rfl rfl rfl hsimd0600 (by omega) (by omega))
    sym_branch hdz2
    · exact Reaches.mono_pre (by sep_perm) (hjoinD2 rPreD2 cs_of_fields)
    · sym_steps 1; sym_step; sym_bind_regs rCallD2
      have hcsPre2 : CalleeSavedPreserved rPreD2 rCallD2 := cs_of_fields
      exact reaches_blr_call (rb := rCallD2) (cap := rem - 3264)
        (nextPc := (shiftAtomPl pl bug07MdpAtom.id b07Win0378Atom.id 0x0378).atomAddr b07Win0378Atom.id + 0xfc#64)
        (AbiCallOk.mono_ctx (sepConj_elim_right _ _) sdeps.fut_drop_noop_ok)
        hspF_al rfl (by dsimp [noopRetSpec]; omega)
        (by dsimp only [noopRetSpec]; sep_frame; try exact Entails.rfl)
        fun rD2 hcsD2 => Reaches.mono_pre (by dsimp only [noopRetSpec]; sep_perm)
          (hjoinD2 rD2 (CalleeSavedPreserved.trans hcsPre2 hcsD2))
  sym_branch hdz1
  · exact Reaches.mono_pre
      (by dsimp only [MdpSavedRegs, ptsToU64, ptsToU32, ptsToU128]
          simp only [leBytes128_quad64_hi, leBytes128_append64, BitVec.add_assoc, BitVec.reduceAdd]
          sep_cancel)
      (hjoinD1 rPreD1 cs_of_fields)
  · sym_steps 1; sym_step; sym_bind_regs rCallD1
    have hcsPre1 : CalleeSavedPreserved rPreD1 rCallD1 := cs_of_fields
    exact reaches_blr_call (rb := rCallD1) (cap := rem - 3264)
      (nextPc := (shiftAtomPl pl bug07MdpAtom.id b07Win01c0Atom.id 0x01c0).atomAddr b07Win01c0Atom.id + 0x44#64)
      (AbiCallOk.mono_ctx (sepConj_elim_right _ _) sdeps.fut_drop_noop_ok)
      hspF_al rfl (by dsimp [noopRetSpec]; omega)
      (by dsimp only [noopRetSpec]; sep_frame; try exact Entails.rfl)
      fun rD1 hcsD1 => Reaches.mono_pre
        (by dsimp only [noopRetSpec, rCallD1, MdpSavedRegs, ptsToU64, ptsToU32, ptsToU128]
            simp only [leBytes128_quad64_hi, leBytes128_append64, BitVec.add_assoc, BitVec.reduceAdd]
            sep_cancel)
        (hjoinD1 rD1 (CalleeSavedPreserved.trans hcsPre1 hcsD1))

set_option maxHeartbeats 600000 in
/-- Stage 1b (`+0x0600 -> +0x1660`): `PublicKey::serialize`, `promote_matching_session` (`Ok(true)`),
`remote_identity_key` (`Ok(Some(pm.identityKey))`), `PublicKey::eq` = `true`,
`drop_glue<process_prekey_impl>` noop, `pko = 2`, `errs = []`, `closureEnv`, and `localIdentityPublic` clone. -/
private theorem b07_stage1b_promote_and_init_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    (PoolHeap : Nat → Nat → SepProp) (abortPre : SepProp)
    {rb0 r0600 : MachineRegs} {rem pa1 sa1 : Nat} {wD0 : BitVec 64}
    {dqCt : Dfrac} {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))}
    {sd : ProtoSessionData} {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmc_sym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hmdp : ctx ⊢ CodeAtomLoaded bug07MdpAtom pl)
    (hdppi : ctx ⊢ CodeAtomLoaded bug07DropPpiAtom pl)
    (hm : ctx ⊢ m.Ctx) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (pext : CliExtProtocol onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps abortPre)
    (hpool : SynOpkPoolFor PoolHeap onExit pl ctx m bug07ChainCloneId)
    (ha : MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3264 ≤ rb0.sp.toNat)
    (hrem : 256 + synOpkProtocolOps.callStack + m.mallocStackNeed + m.freeStackNeed ≤ rem)
    (hprom_b : synOpkProtocolOps.promoteMatchingBounded [] (some sd))
    (hprom_m : synOpkProtocolOps.promoteMatch [] (some sd) pm.messageVersion.toNat
      pm.baseKey.serialize = some (true, [], some sd))
    (hrem_ik : sd.remoteIdentityPublic = pm.identityKey.serialize)
    (hshape : PromotedCloneShape sd)
    (hbnd_ss : SessionStructureCloneBounded sd)
    (hpa1 : mallocPhysCost 33 + synOpkProtocolOps.callPhys +
      SMALL_POOL_ENTRY_PHYS + vecU8ClonePhysCost sd.localIdentityPublic ≤ pa1)
    (hsa1 : mallocSlotsCost 33 + synOpkProtocolOps.callSlots +
      SMALL_POOL_ENTRY_SLOTS + vecU8CloneSlotsCost sd.localIdentityPublic ≤ sa1)
    (hr_sp : r0600.sp = rb0.sp - 0xcc0#64) (hr_x9 : r0600.x9 = a.ctPtr)
    (hr_x19 : r0600.x19 = a.futPtr) (hr_x23 : r0600.x23 = a.futPtr + 0xe0#64)
    (hr_x27 : r0600.x27 = a.futPtr + 0x4f2#64) (hr_x28 : r0600.x28 = a.cxPtr)
    (hsimd0 : SimdV10To15Eq rb0 r0600)
    (hcont : ∀ (r1660 : MachineRegs) (o1 : BitVec 64) (paP1 saP1 : Nat),
      r1660.sp = rb0.sp - 0xcc0#64 → r1660.x19 = a.futPtr → r1660.x26 = (rb0.sp - 0xcc0#64) + 0x350#64 →
      SimdV10To15Eq rb0 r1660 →
      pa1 - (mallocPhysCost 33 + synOpkProtocolOps.callPhys +
        SMALL_POOL_ENTRY_PHYS + vecU8ClonePhysCost sd.localIdentityPublic) ≤ paP1 →
      sa1 - (mallocSlotsCost 33 + synOpkProtocolOps.callSlots +
        SMALL_POOL_ENTRY_SLOTS + vecU8CloneSlotsCost sd.localIdentityPublic) ≤ saP1 →
      let spF := rb0.sp - 0xcc0#64
      Reaches onExit (pl.atomAddr bug07MdpAtom.id + 0x1660#64)
        (ctx ∗ regsOwn r1660 ∗ StackBelow spF rem ∗
          MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
          RustVecVecU8Own m.Block (a.futPtr + 0xe0#64) .full [] ∗
          SessionStructureOwn m.Block (a.futPtr + 0xf8#64) .full sd ∗
          ClonedVecParts m.Block o1 sd.localIdentityPublic ∗
          ptsToUninit a.futPtr 0x70 ∗
          ptsToUninit (a.futPtr + 0x250#64) 0x48 ∗
          ptsToU32 (a.futPtr + 0x298#64) .full 2#32 ∗
          ptsToUninit (a.futPtr + 0x29c#64) 0x24 ∗
          ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
          ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
          ptsToUninit spF 0x60 ∗
          ptsToU64 (spF + 0x60#64) .full (a.futPtr + 0xf8#64) ∗
          ptsToU64 (spF + 0x68#64) .full (a.futPtr + 0xe0#64) ∗
          ptsToU64 (spF + 0x70#64) .full a.remoteAddrPtr ∗
          ptsToU64 (spF + 0x78#64) .full (a.ctPtr + 0xc8#64) ∗
          ptsToUninit (spF + 0x80#64) 0x18 ∗
          ptsToU64 (spF + 0x98#64) .full a.localAddrPtr ∗
          ptsToU64 (spF + 0xa0#64) .full o1 ∗
          ptsToUninit (spF + 0xa8#64) 8 ∗
          ptsToU64 (spF + 0xb0#64) .full a.ctPtr ∗
          ptsToU32 (spF + 0xb8#64) .full (pm.message.messageVersion.zeroExtend 32) ∗
          ptsToUninit (spF + 0xbc#64) 4 ∗
          ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
          ptsToU64 (spF + 0xc8#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
          ptsToU32 (spF + 0xd0#64) .full sd.sessionVersion ∗
          ptsToUninit (spF + 0xd4#64) 12 ∗
          ptsToU64 (spF + 0xe0#64) .full a.pollSretPtr ∗
          ptsToUninit (spF + 0xe8#64) 0x298 ∗
          ptsToU64 (spF + 0x380#64) .full a.remoteAddrPtr ∗
          ptsToUninit (spF + 0x388#64) 4 ∗
          ptsToU8 (spF + 0x38c#64) .full 3#8 ∗
          ptsToUninit (spF + 0x38d#64) 3 ∗
          ptsToU64 (spF + 0x390#64) .full (spF + 0x38c#64) ∗
          ptsToU64 (spF + 0x398#64) .full a.ctPtr ∗
          ptsToU64 (spF + 0x3a0#64) .full (spF + 0x380#64) ∗
          ptsToU64 (spF + 0x3a8#64) .full 0#64 ∗
          ptsToU64 (spF + 0x3b0#64) .full 8#64 ∗
          ptsToU64 (spF + 0x3b8#64) .full 0#64 ∗
          ptsToUninit (spF + 0x3c0#64) 0x890 ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          PoolHeap paP1 saP1 ∗ Frame) post) :
    let spF := rb0.sp - 0xcc0#64
    Reaches onExit (pl.atomAddr bug07MdpAtom.id + 0x0600#64)
      (ctx ∗ regsOwn r0600 ∗ StackBelow spF rem ∗
        MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd) ∗
        ptsToUninit a.futPtr 0x70 ∗
        ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗
        ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
        ptsToUninit (a.futPtr + 0x2c1#64) 0x6f ∗
        ptsToU64 (a.futPtr + 0x330#64) .full a.remoteAddrPtr ∗
        ptsToUninit (a.futPtr + 0x338#64) 0x50 ∗
        ptsToU64 (a.futPtr + 0x388#64) .full (a.ctPtr + 0xc8#64) ∗
        ptsToUninit (a.futPtr + 0x390#64) 0x162 ∗
        ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗
        ptsToUninit (a.futPtr + 0x4f3#64) 0x2e5 ∗
        ptsToUninit spF 0xa0 ∗
        ptsToU64 (spF + 0xa0#64) .full (a.futPtr + 0x398#64) ∗
        ptsToUninit (spF + 0xa8#64) 0x18 ∗
        ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
        ptsToUninit (spF + 0xc8#64) 8 ∗
        ptsToU64 (spF + 0xd0#64) .full wD0 ∗
        ptsToUninit (spF + 0xd8#64) 8 ∗
        ptsToU64 (spF + 0xe0#64) .full a.pollSretPtr ∗
        ptsToUninit (spF + 0xe8#64) 0xb68 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        m.Heap pa1 sa1 ∗ Frame) post := by
  intro spF
  rcases ha with ⟨_, _, _, _, _, hfut_bnd, _, _, _, _, _, hct_248, _⟩
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hsp_lt : spF.toNat + 0xc50 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have h3c0_al : (spF + 0x3c0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h3c0_56 : (spF + 0x3c0#64).toNat + 56 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hmem_ok : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs) :=
    fun dq bs => memcpy_uninit_of_code dq bs hmc_sym hmc_code
  have hdealloc_ok : ∀ ptr req pa' sa',
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (LibsignalBinary.Proofs.Cli.RatchetDrop1.freeBlockNoRefundSpec
          m.Heap m.Block ptr req pa' sa' m.freeStackNeed) :=
    fun ptr req pa' sa' => dealloc_no_refund_in_rt_ctx m ptr req pa' sa' hplR hrt hm
  -- 1. `b07Win0600Atom`: `PublicKey::serialize`, `promote_matching_session`, `dealloc`, `remote_identity_key`
  have h390_sp := ptsToUninit_eq_segments (base := a.futPtr + 0x390#64)
    [1, 0x67, 8, 8, 8, 8, 8, 8, 0x40, 8, 8, 8, 8, 0x69, 1] (by decide)
  dsimp only [UninitSegments, listNatSum] at h390_sp
  simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at h390_sp
  sep_rw [
    Entails.of_eq h390_sp,
    ← uninit_merge_off spF 0xa8 8 16 0xb0 0x18,
    ← uninit_merge_off spF 0xb0 8 8 0xb8 16,
    ← uninit_merge_off spF 0xe8 0x2d8 0x890 0x3c0 0xb68,
    ← uninit_merge_off spF 0x3c0 56 0x858 0x3f8 0x890
  ]
  dsimp only [PreKeySignalMessageOwn]; sym_open_inv as ⟨pad7Pm, _, hpad7Pm⟩
  have hrepack_pm :
      (SignalMessageOwn m.Block a.ctPtr dqCt pm.message innerAddrs ∗
        LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptPreKeyIdAt (a.ctPtr + 0x78#64) dqCt pm.preKeyId ∗
        LibsignalBinary.Proofs.Protocol.DefsLayout.RustBoxSliceOwn m.Block (a.ctPtr + 0x80#64) dqCt pm.serialized ∗
        LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptKyberPayloadOwn m.Block (a.ctPtr + 0x90#64) dqCt pm.kyberPayload ∗
        PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗
        IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey ∗
        ptsToU32 (a.ctPtr + 0xe8#64) dqCt pm.registrationId ∗
        ptsToU32 (a.ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗
        ptsToU8 (a.ctPtr + 0xf0#64) dqCt pm.messageVersion ∗
        ptsTo (a.ctPtr + 0xf1#64) dqCt pad7Pm) ⊢
      PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs := by
    unfold PreKeySignalMessageOwn; refine Entails.trans ?_ (sepExists_intro _ pad7Pm)
    rw [pure_eq_emp ⟨hct_248, hpad7Pm⟩, emp_sepConj]; exact Entails.rfl
  refine reaches_with_sub bug07MdpAtom b07Win0600Atom 0x0600 0 hmdp hno_ven b07Win0600Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub0600 hven0600 => ?_
  have _ := hsub0600
  have _ := hven0600 b07Win0600Atom.id 0x34; have _ := hven0600 b07Win0600Atom.id 0x54
  have _ := hven0600 b07Win0600Atom.id 0x94; have _ := hven0600 b07Win0600Atom.id 0xc4
  have _ := hven0600 b07Win0600Atom.id 0xdc
  rw [regs_eq_of_fields r0600
    { r0600 with sp := spF, x9 := a.ctPtr, x19 := a.futPtr, x23 := a.futPtr + 0xe0#64,
                 x27 := a.futPtr + 0x4f2#64, x28 := a.cxPtr }
    (hsp := hr_sp) (h9 := hr_x9) (h19 := hr_x19) (h23 := hr_x23) (h27 := hr_x27) (h28 := hr_x28)]
  sym_steps to 0x34
  have hpa33 : mallocPhysCost 33 ≤ pa1 := by omega
  have hsa33 : mallocSlotsCost 33 ≤ sa1 := by omega
  have hser_st : 256 + m.mallocStackNeed ≤ rem := by omega
  sym_call (liftSubSymOk bug07MdpAtom.id b07Win0600Atom 0x0600
    (pext.public_key_serialize_ok (a.ctPtr + 0xa8#64) dqCt pm.baseKey pa1 sa1))
  have hcsPk := ‹CalleeSavedPreserved _ _›
  sym_bind_regs rPk
  have hsimdPk : SimdV10To15Eq rb0 rPk := simd_after_call hsimd0 hcsPk
  dsimp only [BoxSliceRegsOwn]; sym_open_inv as ⟨hbk63, hbk_nz, hbk_bnd, hbk_len⟩
  have hbk33 : pm.baseKey.serialize.length = 33 := by
    unfold PublicKey.serialize; simp [pm.baseKey.bytes.toList_length]
  have hbk_ne0 : pm.baseKey.serialize.length ≠ 0 := by omega
  simp only [hbk_ne0, ↓reduceIte]
  rw [regs_eq_of_fields rPk { rPk with x1 := 33#64 } (h1 := by rw [hbk_len, hbk33])]
  sep_rw [← uninit_merge_off spF 0x3c0 16 40 0x3d0 56]
  sym_steps to 0x54
  have hpr_phys : synOpkProtocolOps.callPhys ≤ pa1 - mallocPhysCost 33 := by omega
  have hpr_slots : synOpkProtocolOps.callSlots ≤ sa1 - mallocSlotsCost 33 := by omega
  have hpr_stack : synOpkProtocolOps.callStack ≤ rem := by omega
  have hpmv_lt : pm.messageVersion.toNat < 256 := pm.messageVersion.isLt
  have hf_e0_ne : a.futPtr + 0xe0#64 ≠ 0#64 := by bv_omega
  have hbk33_bv : (33#64 : BitVec 64) = BitVec.ofNat 64 pm.baseKey.serialize.length := by rw [hbk33]
  sym_call (liftSubSymOk bug07MdpAtom.id b07Win0600Atom 0x0600
    (pext.session_record_promote_matching_ok (spF + 0x3c0#64) (a.futPtr + 0xe0#64) rPk.x0 .full
      [] (some sd) pm.messageVersion.toNat pm.baseKey.serialize
      (pa1 - mallocPhysCost 33) (sa1 - mallocSlotsCost 33)))
  have hcsPr := ‹CalleeSavedPreserved _ _›
  sym_bind_regs rPr
  have hsimdPr : SimdV10To15Eq rb0 rPr := simd_after_call hsimdPk hcsPr
  sym_open_inv as ⟨paPr, saPr, hpaPr, hsaPr⟩
  dsimp only [synOpkProtocolOps, cliProtocolOps] at hprom_m
  rw [hprom_m]; dsimp only [PromoteMatchingResultOwn, ↓reduceIte]
  sym_open_inv as ⟨prPad7, _, hprPad7⟩
  sym_steps to 0xc4
  sep_rw [forget_ptsTo_len rPk.x0 pm.baseKey.serialize 33 hbk33,
    Entails.of_eq (congrArg (m.Block rPk.x0) hbk33)]
  have hfree_rem : m.freeStackNeed ≤ rem := by omega
  sym_call (liftSubSymOk bug07MdpAtom.id b07Win0600Atom 0x0600
    (hdealloc_ok rPk.x0 33 paPr saPr))
  have hcsDe3 := ‹CalleeSavedPreserved _ _›
  -- Peek `cap0` of `SessionStructureOwn` at `a.futPtr + 0xf8`
  have hunpack_rec : SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd) ⊢
      ⌜(a.futPtr + 0xe0#64).toNat + 368 ≤ 2 ^ 64⌝ ∗
      RustVecVecU8Own m.Block (a.futPtr + 0xe0#64) .full [] ∗
      SessionStructureOwn m.Block (a.futPtr + 0xf8#64) .full sd := by
    dsimp only [SessionRecordRawOwn, OptSessionStructureOwn]
    rw [show (a.futPtr + 0xe0#64) + 0x18#64 = a.futPtr + 0xf8#64 by bv_omega]; exact Entails.rfl
  refine reaches_apply_sub hunpack_rec (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨hrec368⟩
  refine reaches_apply_sub (sessionStructure_peek_cap (a.futPtr + 0xf8#64) sd)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨cap0, RestSS, hcap63⟩
  sym_steps 4; sym_branch hcmn_ss
  · exact False.elim (Bool.eq_false_iff.mp (ofNat64_add_one_ne_zero hcap63) hcmn_ss)
  have hrestore_ss :
      (ptsToU64 (a.futPtr + 0xf8#64) .full (BitVec.ofNat 64 cap0) ∗ RestSS ∗
        ((ptsToU64 (a.futPtr + 0xf8#64) .full (BitVec.ofNat 64 cap0) ∗ RestSS) -∗
          SessionStructureOwn m.Block (a.futPtr + 0xf8#64) .full sd)) ⊢
      SessionStructureOwn m.Block (a.futPtr + 0xf8#64) .full sd := by
    rw [← sepConj_assoc]; exact sepImp_mp_swap _ _
  refine reaches_apply_sub hrestore_ss (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x3c0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (spF + 0x3c8#64) 1 (by dsimp only [ptsToU8]; sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (spF + 0x3c9#64) 7 (by sep_frame; exact Entails.rfl) hprPad7 ?_
  sep_rw [uninit_merge_off spF 0x3c0 8 1 0x3c8 9, uninit_merge_off spF 0x3c0 9 7 0x3c9 16,
    uninit_merge_off spF 0x3c0 16 40 0x3d0 56]
  sym_steps to 0xdc
  have hrem_lt63 : sd.remoteIdentityPublic.length < 2 ^ 63 := by
    rw [hrem_ik]; simp [IdentityKey.serialize, PublicKey.serialize]
  sym_call (liftSubSymOk bug07MdpAtom.id b07Win0600Atom 0x0600
    (pext.session_state_remote_ik_ok (spF + 0x3c0#64) (a.futPtr + 0xf8#64) .full sd))
  have hcsRik := ‹CalleeSavedPreserved _ _›
  rw [hrem_ik, identityKey_serialize_isEmpty, decodeIdentityKey_serialize]
  simp only [Bool.false_eq_true, ↓reduceIte, Except.map]
  dsimp only [RemoteIkResultOwn, IdentityKeyAt]
  sym_open_inv as ⟨pad22Rik, _, hpad22Rik⟩
  sym_steps; sym_bind_regs r0de0
  have hsimd0de0 : SimdV10To15Eq rb0 r0de0 :=
    simd_after_call (simd_after_call hsimdPr hcsDe3) hcsRik
  b07_exit_to ctx 0x0de0#64
  -- 2. `b07Win0de0Atom`: unpack 32-byte key & `PublicKey::eq` = `true` -> `+0x13c0`
  dsimp only [PublicKeyAt]; sym_open_inv as ⟨_⟩
  have hpk32 : pm.identityKey.publicKey.bytes.toList.length = 32 := pm.identityKey.publicKey.bytes.property
  have hrik32 := split_ptsTo_32_4_2_8_8_8_2 (spF + 0x3c2#64) hpk32
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrik32
  sep_rw [Entails.of_eq hrik32]
  have h3f8_sp := ptsToUninit_eq_segments (base := spF + 0x3f8#64)
    [0x508, 4, 2, 0x16a, 8, 2, 0x1d6] (by decide)
  dsimp only [UninitSegments, listNatSum] at h3f8_sp
  simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at h3f8_sp
  sep_rw [Entails.of_eq h3f8_sp]
  refine reaches_with_sub bug07MdpAtom b07Win0de0Atom 0x0de0 0 hmdp hno_ven b07Win0de0Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub0de0 hven0de0 => ?_
  have _ := hsub0de0; have _ := hven0de0 b07Win0de0Atom.id 0x64
  sym_steps to 0x30
  refine reaches_forget_ptsTo (spF + 0x3c0#64) 1 (by dsimp only [ptsToU8]; sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (spF + 0x3c1#64) 1 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_u32 (spF + 0x3c2#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u16 (spF + 0x3c6#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x3c8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x3d0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x3d8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u16 (spF + 0x3e0#64) _ (by sep_frame; exact Entails.rfl) ?_
  sep_rw [
    uninit_merge_off spF 0x3c0 1 1 0x3c1 2, uninit_merge_off spF 0x3c0 2 4 0x3c2 6,
    uninit_merge_off spF 0x3c0 6 2 0x3c6 8, uninit_merge_off spF 0x3c0 8 8 0x3c8 16,
    uninit_merge_off spF 0x3c0 16 8 0x3d0 24, uninit_merge_off spF 0x3c0 24 8 0x3d8 32,
    ← uninit_merge_off spF 0x3c0 4 28 0x3c4 32,
    ← uninit_merge_off spF 0x3c4 2 26 0x3c6 28,
    ← uninit_merge_off spF 0x3c6 8 18 0x3ce 26,
    ← uninit_merge_off spF 0x3ce 8 10 0x3d6 18,
    ← uninit_merge_off spF 0x3d6 8 2 0x3de 10
  ]
  sym_steps to 0x64
  have hjoin_rem :
      (ptsTo (spF + 0x3c0#64) .full (leBytes32 (word32OfBytesLE pm.identityKey.publicKey.bytes.toList 0)) ∗
        ptsTo (spF + 0x3c4#64) .full (leBytes16 (word16OfBytesLE (pm.identityKey.publicKey.bytes.toList.drop 4) 0)) ∗
        ptsTo (spF + 0x3c6#64) .full (leBytes64 (word64OfBytesLE (pm.identityKey.publicKey.bytes.toList.drop 6) 0)) ∗
        ptsTo (spF + 0x3ce#64) .full (leBytes64 (word64OfBytesLE (pm.identityKey.publicKey.bytes.toList.drop 14) 0)) ∗
        ptsTo (spF + 0x3d6#64) .full (leBytes64 (word64OfBytesLE (pm.identityKey.publicKey.bytes.toList.drop 22) 0)) ∗
        ptsTo (spF + 0x3de#64) .full (leBytes16 (word16OfBytesLE (pm.identityKey.publicKey.bytes.toList.drop 30) 0))) ⊢
      PublicKeyAt (spF + 0x3c0#64) .full pm.identityKey.publicKey := by
    have hj := (split_ptsTo_32_4_2_8_8_8_2 (spF + 0x3c0#64) hpk32).symm
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hj ⊢
    dsimp only [PublicKeyAt]
    rw [pure_eq_emp (by dsimp only [spF]; bv_omega : (spF + 0x3c0#64).toNat + 32 ≤ 2 ^ 64),
      emp_sepConj, ← hj]
    dsimp only [ptsToU16, ptsToU32, ptsToU64]; exact Entails.rfl
  refine reaches_apply_sub hjoin_rem (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  have hpk_ct : ptsTo (a.ctPtr + 0xc8#64) dqCt pm.identityKey.publicKey.bytes.toList ⊢
      PublicKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey.publicKey := by
    dsimp only [PublicKeyAt]; rw [pure_eq_emp (by bv_omega), emp_sepConj]; exact Entails.rfl
  refine reaches_apply_sub hpk_ct (by sep_frame; exact Entails.rfl) ?_
  sym_call (liftSubSymOk bug07MdpAtom.id b07Win0de0Atom 0x0de0
    (pext.public_key_eq_ok (a.ctPtr + 0xc8#64) (spF + 0x3c0#64) dqCt .full
      pm.identityKey.publicKey pm.identityKey.publicKey))
  have hcsEq := ‹CalleeSavedPreserved _ _›
  sym_bind_regs rEq
  have hsimdEq : SimdV10To15Eq rb0 rEq := simd_after_call hsimd0de0 hcsEq
  sym_open_inv as ⟨hx0_eq⟩
  have hx0_1 : rEq.x0 = 1#64 := by simpa [beq_self_eq_true] using hx0_eq
  rw [regs_eq_of_fields rEq { rEq with x0 := 1#64 } (h0 := hx0_1)]
  sym_steps; sym_bind_regs r13c0
  have hsimd13c0 : SimdV10To15Eq rb0 r13c0 := simdV10To15Eq_upd hsimdEq
  b07_exit_to ctx 0x13c0#64
  -- 3. `b07Win13c0Atom`: `drop_glue<ppi>`, `pko = 2`, `errs = []`, `closureEnv`, clone `localIdentityPublic`
  have hpk_bk : ptsTo (a.ctPtr + 0xa8#64) dqCt pm.baseKey.bytes.toList ⊢
      PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey := by
    dsimp only [PublicKeyAt]; rw [pure_eq_emp (by bv_omega), emp_sepConj]; exact Entails.rfl
  refine reaches_apply_sub hpk_bk (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub hrepack_pm
    (by dsimp only [IdentityKeyAt]; sep_frame; exact Entails.rfl) ?_
  dsimp only [PublicKeyAt]; sym_open_inv as ⟨_⟩
  refine reaches_forget_ptsTo (spF + 0x3c0#64) 32 (by sep_frame; exact Entails.rfl) hpk32 ?_
  refine reaches_forget_ptsTo (spF + 0x3e2#64) 22 (by sep_frame; exact Entails.rfl) hpad22Rik ?_
  refine reaches_forget_u32 (spF + 0x900#64) _ (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u16 (spF + 0x904#64) _ (by dsimp only [ptsToU16]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xa70#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u16 (spF + 0xa78#64) _ (by dsimp only [ptsToU16]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (a.futPtr + 0x4f1#64) 1 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_u64 (a.futPtr + 0x3f8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x400#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x408#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x410#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x418#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x420#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x468#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x470#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x478#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x480#64) _ (by sep_frame; exact Entails.rfl) ?_
  sep_rw [
    uninit_merge_off spF 0x3c0 32 2 0x3e0 34,
    uninit_merge_off spF 0x3c0 34 22 0x3e2 56,
    uninit_merge_off spF 0x3c0 56 0x508 0x3f8 0x540,
    uninit_merge_off spF 0x3c0 0x540 4 0x900 0x544,
    uninit_merge_off spF 0x3c0 0x544 2 0x904 0x546,
    uninit_merge_off spF 0x3c0 0x546 0x16a 0x906 0x6b0,
    uninit_merge_off spF 0x3c0 0x6b0 8 0xa70 0x6b8,
    uninit_merge_off spF 0x3c0 0x6b8 2 0xa78 0x6ba,
    uninit_merge_off spF 0x3c0 0x6ba 0x1d6 0xa7a 0x890,
    uninit_merge_off a.futPtr 0x391 0x67 8 0x3f8 0x6f,
    uninit_merge_off a.futPtr 0x391 0x6f 8 0x400 0x77,
    uninit_merge_off a.futPtr 0x391 0x77 8 0x408 0x7f,
    uninit_merge_off a.futPtr 0x391 0x7f 8 0x410 0x87,
    uninit_merge_off a.futPtr 0x391 0x87 8 0x418 0x8f,
    uninit_merge_off a.futPtr 0x391 0x8f 8 0x420 0x97,
    uninit_merge_off a.futPtr 0x391 0x97 0x40 0x428 0xd7,
    uninit_merge_off a.futPtr 0x391 0xd7 8 0x468 0xdf,
    uninit_merge_off a.futPtr 0x391 0xdf 8 0x470 0xe7,
    uninit_merge_off a.futPtr 0x391 0xe7 8 0x478 0xef,
    uninit_merge_off a.futPtr 0x391 0xef 8 0x480 0xf7,
    uninit_merge_off a.futPtr 0x391 0xf7 0x69 0x488 0x160,
    uninit_merge_off a.futPtr 0x391 0x160 1 0x4f1 0x161
  ]
  -- Prepare splits for `b07Win13c0Atom`
  have hf250_sp := ptsToUninit_eq_segments (base := a.futPtr + 0x250#64)
    [8, 8, 8, 4, 4, 8, 8, 0x18, 16, 4, 0x14] (by decide)
  dsimp only [UninitSegments, listNatSum] at hf250_sp
  simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at hf250_sp
  sep_rw [
    Entails.of_eq hf250_sp,
    ← uninit_merge spF 0x60 0x40 0xa0,
    ← uninit_merge_off spF 0x60 16 0x30 0x70 0x40,
    ← uninit_merge_off spF 0x70 16 0x20 0x80 0x30,
    ← uninit_merge_off spF 0x80 0x18 8 0x98 0x20,
    ← uninit_merge_off spF 0xb8 4 4 0xbc 8,
    ← uninit_merge_off spF 0xe8 0x298 0x40 0x380 0x2d8,
    ← uninit_merge_off spF 0x380 8 0x38 0x388 0x40,
    ← uninit_merge_off spF 0x388 4 0x34 0x38c 0x38,
    ← uninit_merge_off spF 0x38c 1 0x33 0x38d 0x34,
    ← uninit_merge_off spF 0x38d 3 0x30 0x390 0x33,
    ← uninit_merge_off spF 0x390 8 0x28 0x398 0x30,
    ← uninit_merge_off spF 0x398 8 0x20 0x3a0 0x28,
    ← uninit_merge_off spF 0x3a0 8 0x18 0x3a8 0x20,
    ← uninit_merge_off spF 0x3a8 8 16 0x3b0 0x18,
    ← uninit_merge_off spF 0x3b0 8 8 0x3b8 16
  ]
  -- Enter `SynOpkPool` before cloning `localIdentityPublic`
  let paP0 := paPr - SMALL_POOL_ENTRY_PHYS
  let saP0 := saPr - SMALL_POOL_ENTRY_SLOTS
  have hcp_eq : synOpkProtocolOps.callPhys = 5500000 := rfl
  have hcs_eq : synOpkProtocolOps.callSlots = 896 := rfl
  have henter_p : m.Heap paPr saPr ⊢ PoolHeap paP0 saP0 := by
    rw [show paPr = paP0 + SMALL_POOL_ENTRY_PHYS from (Nat.sub_add_cancel (by omega)).symm,
        show saPr = saP0 + SMALL_POOL_ENTRY_SLOTS from (Nat.sub_add_cancel (by omega)).symm]
    exact hpool.enter paP0 saP0
  refine reaches_apply_sub henter_p (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (sessionStructure_peek_cap (a.futPtr + 0xf8#64) sd)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨cap1, RestSS1, hcap1_63⟩
  refine reaches_apply_sub (pksm_peek_msgVer m.Block a.ctPtr dqCt pm innerAddrs)
    (by sep_frame; exact Entails.rfl) ?_
  have hp70 := ptsToU64_pair_eq (a.futPtr + 0x70#64) a.ctPtr a.remoteAddrPtr
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp70
  dsimp only [MdpArgsBlock]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [hp70]
  refine reaches_with_sub bug07MdpAtom b07Win13c0Atom 0x13c0 0 hmdp hno_ven b07Win13c0Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub13c0 hven13c0 => ?_
  have _ := hsub13c0
  have _ := hven13c0 b07Win13c0Atom.id 0x4c; have _ := hven13c0 b07Win13c0Atom.id 0x150
  have _ := hven13c0 b07Win13c0Atom.id 0x15c; have _ := hven13c0 b07Win13c0Atom.id 0x170
  sym_steps to 0x4c
  have h1_u8 : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)) = 1#8 := rfl
  rw [h1_u8]
  have hdppi_st : (48 : Nat) ≤ rem := by omega
  sym_call (liftSubAtomOk bug07MdpAtom.id b07Win13c0Atom 0x13c0
    (b07_drop_ppi_ok (a.futPtr + 0x398#64) .full 1#8 hdppi))
  have hcsPpi := ‹CalleeSavedPreserved _ _›
  sym_steps to 0xcc
  have hp258 := ptsToU64_pair_eq (a.futPtr + 0x258#64)
    (((2#64 : BitVec 64) &&& ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 56 - 1) <<< 8)) |||
      (((((BitVec.zeroExtend 64 (BitVec.truncate 32 2#64)) ||| (r13c0.x22 <<< 32)) >>> 8) &&&
        BitVec.ofNat 64 (Nat.shiftLeft 1 56 - 1)) <<< 8))
    (((0#64 : BitVec 64) &&& ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) <<< 32)) |||
      ((r13c0.x24 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)) <<< 32))
  dsimp only [ptsToU64] at hp258
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp258
  sep_rw [hp258]
  sym_steps to 0x134; sym_branch hcmn1
  · exact False.elim (Bool.eq_false_iff.mp (ofNat64_add_one_ne_zero hcap1_63) hcmn1)
  have hrestore_ss1 :
      (ptsToU64 (a.futPtr + 0xf8#64) .full (BitVec.ofNat 64 cap1) ∗ RestSS1 ∗
        ((ptsToU64 (a.futPtr + 0xf8#64) .full (BitVec.ofNat 64 cap1) ∗ RestSS1) -∗
          SessionStructureOwn m.Block (a.futPtr + 0xf8#64) .full sd)) ⊢
      SessionStructureOwn m.Block (a.futPtr + 0xf8#64) .full sd := by
    rw [← sepConj_assoc]; exact sepImp_mp_swap _ _
  refine reaches_apply_sub hrestore_ss1 (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (sepImp_mp_swap (ptsToU8 (a.ctPtr + 0x70#64) dqCt pm.message.messageVersion)
      (PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs))
    (by dsimp only [ptsToU8]; sep_frame; exact Entails.rfl) ?_
  -- Unpack `sd.localIdentityPublic` (non-empty) and `sd.sessionVersion`
  have hd0_sp := (ptsToU32_pair_u64 (spF + 0xd0#64) wD0).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hd0_sp
  sep_rw [Entails.of_eq hd0_sp]
  refine reaches_forget_u32 (spF + 0xd0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32 (spF + 0xd4#64) _ (by sep_frame; exact Entails.rfl) ?_
  rcases hshape with ⟨h1_ne, _⟩
  have h10 : sd.localIdentityPublic.length ≠ 0 := by
    intro h; exact h1_ne (List.eq_nil_of_length_eq_zero h)
  have h1m : sd.localIdentityPublic.length ≤ MAX_MALLOC_REQ := hbnd_ss.1
  have h1_63 : sd.localIdentityPublic.length < 2 ^ 63 := lt_of_le_of_lt h1m max_malloc_req_lt_pow63
  dsimp only [SessionStructureOwn]; sym_open_inv as ⟨hss344⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [unpack_rustVecU8_nonempty m.Block (a.futPtr + 0xf8#64) sd.localIdentityPublic h10]
  sym_open_inv as ⟨b1, hbnd1⟩
  sym_steps 5; sym_branch hcbz1
  · exact False.elim (h10 ((ofNat64_eq_zero_iff (by omega)).mp hcbz1))
  sym_steps 1
  sym_call (liftSubSymOk bug07MdpAtom.id b07Win13c0Atom 0x13c0 (rust_no_alloc_shim_in_runtime_ctx hplR hrt))
  have hcs_s1 := ‹CalleeSavedPreserved _ _›
  sym_steps 2
  have h1_p_le : mallocPhysCost sd.localIdentityPublic.length ≤ paP0 := by
    unfold vecU8ClonePhysCost at hpa1; simp only [h10, ↓reduceIte] at hpa1; omega
  have h1_s_le : mallocSlotsCost sd.localIdentityPublic.length ≤ saP0 := by
    unfold vecU8CloneSlotsCost at hsa1; simp only [h10, ↓reduceIte] at hsa1; omega
  obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (n := sd.localIdentityPublic.length) (pa := paP0)
    (sa := saP0) (by omega) h1m h1_p_le h1_s_le
  sym_call (liftSubSymOk bug07MdpAtom.id b07Win13c0Atom 0x13c0 (hpool.alloc_std_ok paP0 saP0))
  have hcs_a1 := ‹CalleeSavedPreserved _ _›
  sym_bind_regs rA1; let o1 := rA1.x0
  rw [ofNat64_toNat (by omega)]
  refine reaches_strip_alloc_pure (o := o1) (n := sd.localIdentityPublic.length)
    (by sep_frame; exact Entails.rfl) fun ho1_ne _ ho1_bnd => ?_
  sym_branch hcbz_o1
  · exact False.elim (ho1_ne (by simpa using hcbz_o1))
  sym_steps 4
  obtain ⟨_, _, _⟩ := memcpy_u8_pure (n := sd.localIdentityPublic.length) (dst := o1) (src := b1) h1m ho1_bnd hbnd1
  sym_call (liftSubSymOk bug07MdpAtom.id b07Win13c0Atom 0x13c0 (hmem_ok .full sd.localIdentityPublic))
  have hcs_m1 := ‹CalleeSavedPreserved _ _›
  sym_steps; sym_bind_regs r1660
  have hsimd1660 : SimdV10To15Eq rb0 r1660 :=
    simd_after_call (simd_after_call (simd_after_call (simd_after_call hsimd13c0 hcsPpi) hcs_s1) hcs_a1) hcs_m1
  b07_exit_to ctx 0x1660#64
  -- Repack `localIdentityPublic` + `SessionStructureOwn`, extract `pko = 2`, forget dead slots
  refine reaches_apply_sub
    (repack_vec_nonempty m.Block (a.futPtr + 0xf8#64) b1 o1 h10 (by omega) ho1_ne ho1_bnd)
    (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  have hpack_ss :
      (RustVecU8Own m.Block (a.futPtr + 0xf8#64) .full sd.localIdentityPublic ∗
        RustVecU8Own m.Block (a.futPtr + 0x110#64) .full sd.remoteIdentityPublic ∗
        RustVecU8Own m.Block (a.futPtr + 0x128#64) .full sd.rootKey ∗
        VecProtoChainOwn m.Block (a.futPtr + 0x140#64) .full sd.receiverChains ∗
        RustVecU8Own m.Block (a.futPtr + 0x158#64) .full sd.aliceBaseKey ∗
        RustVecU8Own m.Block (a.futPtr + 0x170#64) .full sd.pqRatchetState ∗
        OptProtoChainOwn m.Block (a.futPtr + 0x188#64) .full sd.senderChain ∗
        OptPendingPreKeyOwn m.Block (a.futPtr + 0x1f0#64) .full sd.pendingPreKey ∗
        OptPendingKyberOwn m.Block (a.futPtr + 0x220#64) .full sd.pendingKyberPreKey ∗
        ptsToU32 (a.futPtr + 0x240#64) .full sd.sessionVersion ∗
        ptsToU32 (a.futPtr + 0x244#64) .full sd.previousCounter ∗
        ptsToU32 (a.futPtr + 0x248#64) .full sd.remoteRegistrationId ∗
        ptsToU32 (a.futPtr + 0x24c#64) .full sd.localRegistrationId) ⊢
      SessionStructureOwn m.Block (a.futPtr + 0xf8#64) .full sd := by
    unfold SessionStructureOwn; rw [pure_eq_emp hss344, emp_sepConj]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  refine reaches_apply_sub hpack_ss (by sep_frame; exact Entails.rfl) ?_
  sep_rw [← hp70]
  have hp60_unp := (ptsToU64_pair_eq (spF + 0x60#64) (a.futPtr + 0xf8#64) ((a.futPtr + 0xf8#64) - 0x18#64)).symm
  have hp70s_unp := (ptsToU64_pair_eq (spF + 0x70#64) a.remoteAddrPtr (a.ctPtr + 0xc8#64)).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp60_unp hp70s_unp
  sep_rw [hp60_unp, hp70s_unp]
  rw [show (a.futPtr + 0xf8#64) - 0x18#64 = a.futPtr + 0xe0#64 by bv_omega]
  simp only [leBytes128_append64]
  have hpko_298 := b07_split_pko16_u32 (a.futPtr + 0x298#64) _
    (((0#64 : BitVec 64) &&& ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) <<< 32)) |||
      ((r13c0.x24 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)) <<< 32))
    (b07_pko_word_low32 r13c0.x22)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpko_298
  sep_rw [hpko_298]
  refine reaches_forget_at (a.futPtr + 0x250#64) 8 ?_
  refine reaches_forget_at (a.futPtr + 0x258#64) 16 ?_
  refine reaches_forget_at (a.futPtr + 0x268#64) 4 ?_
  refine reaches_forget_at (a.futPtr + 0x26c#64) 4 ?_
  refine reaches_forget_at (a.futPtr + 0x270#64) 8 ?_
  refine reaches_forget_at (a.futPtr + 0x278#64) 8 ?_
  refine reaches_forget_at (a.futPtr + 0x29c#64) 12 ?_ (hlen := by simp)
  refine reaches_forget_at (a.futPtr + 0x2a8#64) 4 ?_
  refine reaches_forget_u64 (a.futPtr + 0x330#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x388#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (a.futPtr + 0x390#64) 1 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (a.futPtr + 0x4f2#64) 1 (by sep_frame; exact Entails.rfl) rfl ?_
  sep_rw [
    uninit_merge_off a.futPtr 0x250 8 16 0x258 24,
    uninit_merge_off a.futPtr 0x250 24 4 0x268 28,
    uninit_merge_off a.futPtr 0x250 28 4 0x26c 32,
    uninit_merge_off a.futPtr 0x250 32 8 0x270 40,
    uninit_merge_off a.futPtr 0x250 40 8 0x278 48,
    uninit_merge_off a.futPtr 0x250 48 0x18 0x280 0x48,
    uninit_merge_off a.futPtr 0x29c 12 4 0x2a8 16,
    uninit_merge_off a.futPtr 0x29c 16 0x14 0x2ac 0x24,
    uninit_merge_off a.futPtr 0x2c1 0x6f 8 0x330 0x77,
    uninit_merge_off a.futPtr 0x2c1 0x77 0x50 0x338 0xc7,
    uninit_merge_off a.futPtr 0x2c1 0xc7 8 0x388 0xcf,
    uninit_merge_off a.futPtr 0x2c1 0xcf 1 0x390 0xd0,
    uninit_merge_off a.futPtr 0x2c1 0xd0 0x161 0x391 0x231,
    uninit_merge_off a.futPtr 0x2c1 0x231 1 0x4f2 0x232,
    uninit_merge_off a.futPtr 0x2c1 0x232 0x2e5 0x4f3 0x517,
    uninit_merge_off spF 0xd4 4 8 0xd8 12
  ]
  exact Reaches.mono_pre
    (by dsimp only [MdpArgsBlock, spF, ptsToU8, ptsToU32, ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel)
    (hcont r1660 o1 (paP0 - mallocPhysCost sd.localIdentityPublic.length)
      (saP0 - mallocSlotsCost sd.localIdentityPublic.length)
      rfl rfl rfl hsimd1660
      (by unfold vecU8ClonePhysCost; simp only [h10, ↓reduceIte]; omega)
      (by unfold vecU8CloneSlotsCost; simp only [h10, ↓reduceIte]; omega))

/-! ## 3. Stage 2 (`+0x1660 -> +0x2b10`): Clone Remaining `SessionStructure` & `try_decrypt_with_state` = `.err` -/

set_option maxHeartbeats 800000 in
/-- Stage 2a (`+0x1660 -> +0x17e0`): clones `remoteIdentityPublic`, `rootKey`, `senderChain`, and
`receiverChains = [rc]` inside `b07Win1660Atom`. -/
private theorem b07_stage2a_clone_head_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    (PoolHeap : Nat → Nat → SepProp) {Frame : SepProp} {post : BitVec 64 → SepProp}
    {rb0 r1660 : MachineRegs} {rem paP1 saP1 : Nat}
    {sd : ProtoSessionData} {sc rc : ProtoChainData}
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmc_sym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hmdp : ctx ⊢ CodeAtomLoaded bug07MdpAtom pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hpool : SynOpkPoolFor PoolHeap onExit pl ctx m bug07ChainCloneId)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3264 ≤ rb0.sp.toNat)
    (_hfut_bnd : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64)
    (hrem : 256 + m.mallocStackNeed ≤ rem)
    (h20 : sd.remoteIdentityPublic.length ≠ 0) (h30 : sd.rootKey.length ≠ 0)
    (h2m : sd.remoteIdentityPublic.length ≤ MAX_MALLOC_REQ)
    (h3m : sd.rootKey.length ≤ MAX_MALLOC_REQ)
    (hsc_b : ProtoChainCloneBounded sc) (hrc_b0 : ProtoChainCloneBounded rc)
    (hpa1 : mallocPhysCost sd.remoteIdentityPublic.length + mallocPhysCost sd.rootKey.length +
      amortizedProtoChainClonePhys sc + mallocPhysCost 104 + amortizedProtoChainClonePhys rc ≤ paP1)
    (hsa1 : mallocSlotsCost sd.remoteIdentityPublic.length + mallocSlotsCost sd.rootKey.length +
      amortizedProtoChainCloneSlots sc + mallocSlotsCost 104 + amortizedProtoChainCloneSlots rc ≤ saP1)
    (hr_sp : r1660.sp = rb0.sp - 0xcc0#64) (hr_x19 : r1660.x19 = a.futPtr)
    (hr_x26 : r1660.x26 = (rb0.sp - 0xcc0#64) + 0x350#64) (hsimd1 : SimdV10To15Eq rb0 r1660)
    (hcont : ∀ (r17e0 : MachineRegs) (o2 o3 rcOut : BitVec 64) (scBs : List (BitVec 8)),
      r17e0.sp = rb0.sp - 0xcc0#64 → r17e0.x19 = a.futPtr →
      r17e0.x23 = BitVec.ofNat 64 sd.remoteIdentityPublic.length →
      r17e0.x24 = BitVec.ofNat 64 sd.rootKey.length → r17e0.x25 = rcOut →
      SimdV10To15Eq rb0 r17e0 →
      rcOut ≠ 0#64 → rcOut.toNat % 8 = 0 → rcOut.toNat + 104 ≤ 2 ^ 64 → scBs.length = 104 →
      let spF := rb0.sp - 0xcc0#64
      let paP6 := paP1 - mallocPhysCost sd.remoteIdentityPublic.length -
        mallocPhysCost sd.rootKey.length - amortizedProtoChainClonePhys sc -
        mallocPhysCost 104 - amortizedProtoChainClonePhys rc
      let saP6 := saP1 - mallocSlotsCost sd.remoteIdentityPublic.length -
        mallocSlotsCost sd.rootKey.length - amortizedProtoChainCloneSlots sc -
        mallocSlotsCost 104 - amortizedProtoChainCloneSlots rc
      Reaches onExit (pl.atomAddr bug07MdpAtom.id + 0x17e0#64)
        (ctx ∗ regsOwn r17e0 ∗ StackBelow spF rem ∗
          RustVecU8Own m.Block (a.futPtr + 0x110#64) .full sd.remoteIdentityPublic ∗
          RustVecU8Own m.Block (a.futPtr + 0x128#64) .full sd.rootKey ∗
          VecProtoChainOwn m.Block (a.futPtr + 0x140#64) .full [rc] ∗
          ProtoChainOwn m.Block (a.futPtr + 0x188#64) .full sc ∗
          ptsToU32 (a.futPtr + 0x244#64) .full sd.previousCounter ∗
          ClonedVecParts m.Block o2 sd.remoteIdentityPublic ∗
          ClonedVecParts m.Block o3 sd.rootKey ∗
          ProtoChainOwn m.Block rcOut .full rc ∗ m.Block rcOut 104 ∗
          ((ptsToU64 (spF + 0xb00#64) .full (word64OfBytesLE scBs 0) ∗
            Words96At (spF + 0xb08#64) (scBs.drop 8)) -∗
            ProtoChainOwn m.Block (spF + 0xb00#64) .full sc) ∗
          ptsToU64 (spF + 0x30#64) .full (BitVec.ofNat 64 sd.remoteIdentityPublic.length) ∗
          ptsToU64 (spF + 0x40#64) .full 1#64 ∗
          ptsToU64 (spF + 0x48#64) .full (word64OfBytesLE scBs 0) ∗
          ptsToU64 (spF + 0x50#64) .full o3 ∗
          ptsToU32 (spF + 0x5c#64) .full sd.previousCounter ∗
          ptsToU64 (spF + 0x80#64) .full o2 ∗
          ptsToUninit (spF + 0x3c0#64) 104 ∗
          ptsTo (spF + 0x910#64) .full
            (leBytes128 (word128OfBytesLE (scBs.drop 8) 0) ++
              leBytes128 (word128OfBytesLE ((scBs.drop 8).drop 16) 0)) ∗
          ptsTo (spF + 0x930#64) .full
            (leBytes128 (word128OfBytesLE ((scBs.drop 8).drop 32) 0) ++
              leBytes128 (word128OfBytesLE ((scBs.drop 8).drop 48) 0)) ∗
          ptsTo (spF + 0x950#64) .full
            (leBytes128 (word128OfBytesLE ((scBs.drop 8).drop 64) 0) ++
              leBytes128 (word128OfBytesLE ((scBs.drop 8).drop 80) 0)) ∗
          PoolHeap paP6 saP6 ∗ Frame) post) :
    let spF := rb0.sp - 0xcc0#64
    Reaches onExit (pl.atomAddr bug07MdpAtom.id + 0x1660#64)
      (ctx ∗ regsOwn r1660 ∗ StackBelow spF rem ∗
        RustVecU8Own m.Block (a.futPtr + 0x110#64) .full sd.remoteIdentityPublic ∗
        RustVecU8Own m.Block (a.futPtr + 0x128#64) .full sd.rootKey ∗
        VecProtoChainOwn m.Block (a.futPtr + 0x140#64) .full [rc] ∗
        ProtoChainOwn m.Block (a.futPtr + 0x188#64) .full sc ∗
        ptsToU32 (a.futPtr + 0x244#64) .full sd.previousCounter ∗
        ptsToUninit (spF + 0x30#64) 8 ∗
        ptsToUninit (spF + 0x40#64) 8 ∗
        ptsToUninit (spF + 0x48#64) 8 ∗
        ptsToUninit (spF + 0x50#64) 8 ∗
        ptsToUninit (spF + 0x5c#64) 4 ∗
        ptsToUninit (spF + 0x80#64) 8 ∗
        ptsToUninit (spF + 0x3c0#64) 104 ∗
        ptsToUninit (spF + 0x910#64) 32 ∗
        ptsToUninit (spF + 0x930#64) 32 ∗
        ptsToUninit (spF + 0x950#64) 32 ∗
        PoolHeap paP1 saP1 ∗ Frame) post := by
  intro spF
  have hlt63 := max_malloc_req_lt_pow63
  have h2_63 : sd.remoteIdentityPublic.length < 2 ^ 63 := lt_of_le_of_lt h2m hlt63
  have h3_63 : sd.rootKey.length < 2 ^ 63 := lt_of_le_of_lt h3m hlt63
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hsp_lt : spF.toNat + 0xc50 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hmem_ok : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs) :=
    fun dq bs => memcpy_uninit_of_code dq bs hmc_sym hmc_code
  sep_rw [unpack_rustVecU8_nonempty m.Block (a.futPtr + 0x110#64) sd.remoteIdentityPublic h20]
  sym_open_inv as ⟨b2, hbnd2⟩
  sep_rw [unpack_rustVecU8_nonempty m.Block (a.futPtr + 0x128#64) sd.rootKey h30]
  sym_open_inv as ⟨b3, hbnd3⟩
  refine reaches_apply_sub (protoChain_peek_cap m.Block (a.futPtr + 0x188#64) sc)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨scCap, hscCap63⟩
  dsimp only [VecProtoChainOwn]
  sym_open_inv as ⟨rcSrcCap, rcSrcBuf, hrc24, hrcLe, hrcCap63, hrc104Cap, hrcSrcNe, hrcSrcAl, hrcSrcBnd⟩
  have hrcSrcCapNe : rcSrcCap ≠ 0 := by simp at hrcLe; omega
  simp only [hrcSrcCapNe, List.length_singleton, ↓reduceIte]
  dsimp only [ProtoChainSliceOwn]; rw [sepConj_emp]
  refine reaches_with_sub bug07MdpAtom b07Win1660Atom 0x1660 0 hmdp hno_ven b07Win1660Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub1660 hven1660 => ?_
  have _ := hsub1660
  have _ := hven1660 b07Win1660Atom.id 0x10; have _ := hven1660 b07Win1660Atom.id 0x1c
  have _ := hven1660 b07Win1660Atom.id 0x30; have _ := hven1660 b07Win1660Atom.id 0x4c
  have _ := hven1660 b07Win1660Atom.id 0x58; have _ := hven1660 b07Win1660Atom.id 0x6c
  have _ := hven1660 b07Win1660Atom.id 0x98; have _ := hven1660 b07Win1660Atom.id 0xf0
  have _ := hven1660 b07Win1660Atom.id 0xfc; have _ := hven1660 b07Win1660Atom.id 0x134
  rw [regs_eq_of_fields r1660 { r1660 with sp := spF, x19 := a.futPtr, x26 := spF + 0x350#64 }
    (hsp := hr_sp) (h19 := hr_x19) (h26 := hr_x26)]
  -- Clone `remoteIdentityPublic`
  sym_steps 3; sym_branch hcbz2
  · exact False.elim (h20 ((ofNat64_eq_zero_iff (by omega)).mp hcbz2))
  sym_steps 1
  sym_call (liftSubSymOk bug07MdpAtom.id b07Win1660Atom 0x1660 (rust_no_alloc_shim_in_runtime_ctx hplR hrt))
  have hcs_s2 := ‹CalleeSavedPreserved _ _›
  sym_steps 2
  obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (n := sd.remoteIdentityPublic.length) (pa := paP1) (sa := saP1)
    (by omega) h2m (by omega) (by omega)
  sym_call (liftSubSymOk bug07MdpAtom.id b07Win1660Atom 0x1660 (hpool.alloc_std_ok paP1 saP1))
  have hcs_a2 := ‹CalleeSavedPreserved _ _›
  sym_bind_regs rA2; let o2 := rA2.x0
  rw [ofNat64_toNat (by omega)]
  refine reaches_strip_alloc_pure (o := o2) (n := sd.remoteIdentityPublic.length)
    (by sep_frame; exact Entails.rfl) fun ho2_ne _ ho2_bnd => ?_
  sym_branch hcbz_o2
  · exact False.elim (ho2_ne (by simpa using hcbz_o2))
  sym_steps 4
  obtain ⟨_, _, _⟩ := memcpy_u8_pure (n := sd.remoteIdentityPublic.length) (dst := o2) (src := b2) h2m ho2_bnd hbnd2
  sym_call (liftSubSymOk bug07MdpAtom.id b07Win1660Atom 0x1660 (hmem_ok .full sd.remoteIdentityPublic))
  have hcs_m2 := ‹CalleeSavedPreserved _ _›
  let paP2 := paP1 - mallocPhysCost sd.remoteIdentityPublic.length
  let saP2 := saP1 - mallocSlotsCost sd.remoteIdentityPublic.length
  -- Clone `rootKey`
  sym_steps 3; sym_branch hcbz3
  · exact False.elim (h30 ((ofNat64_eq_zero_iff (by omega)).mp hcbz3))
  sym_steps 1
  sym_call (liftSubSymOk bug07MdpAtom.id b07Win1660Atom 0x1660 (rust_no_alloc_shim_in_runtime_ctx hplR hrt))
  have hcs_s3 := ‹CalleeSavedPreserved _ _›
  sym_steps 2
  obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (n := sd.rootKey.length) (pa := paP2) (sa := saP2)
    (by omega) h3m (by omega) (by omega)
  sym_call (liftSubSymOk bug07MdpAtom.id b07Win1660Atom 0x1660 (hpool.alloc_std_ok paP2 saP2))
  have hcs_a3 := ‹CalleeSavedPreserved _ _›
  sym_bind_regs rA3; let o3 := rA3.x0
  rw [ofNat64_toNat (by omega)]
  refine reaches_strip_alloc_pure (o := o3) (n := sd.rootKey.length)
    (by sep_frame; exact Entails.rfl) fun ho3_ne _ ho3_bnd => ?_
  sym_branch hcbz_o3
  · exact False.elim (ho3_ne (by simpa using hcbz_o3))
  sym_steps 4
  obtain ⟨_, _, _⟩ := memcpy_u8_pure (n := sd.rootKey.length) (dst := o3) (src := b3) h3m ho3_bnd hbnd3
  sym_call (liftSubSymOk bug07MdpAtom.id b07Win1660Atom 0x1660 (hmem_ok .full sd.rootKey))
  have hcs_m3 := ‹CalleeSavedPreserved _ _›
  let paP3 := paP2 - mallocPhysCost sd.rootKey.length
  let saP3 := saP2 - mallocSlotsCost sd.rootKey.length
  -- Clone `senderChain` (`bug07ChainCloneId`)
  sym_steps 6; sym_branch hcmn_sc
  · exact False.elim (Bool.eq_false_iff.mp (ofNat64_add_one_ne_zero hscCap63) hcmn_sc)
  refine reaches_apply_sub (sepImp_mp_swap (ptsToU64 (a.futPtr + 0x188#64) .full (BitVec.ofNat 64 scCap))
      (ProtoChainOwn m.Block (a.futPtr + 0x188#64) .full sc))
    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  sym_steps 2
  have h3c0_104 : (spF + 0x3c0#64).toNat + 104 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hsc_p : amortizedProtoChainClonePhys sc ≤ paP3 := by omega
  have hsc_s : amortizedProtoChainCloneSlots sc ≤ saP3 := by omega
  sym_call (liftSubAtomOk bug07MdpAtom.id b07Win1660Atom 0x1660
    (hpool.chain_clone_ok m.Block (spF + 0x3c0#64) (a.futPtr + 0x188#64) .full sc paP3 saP3))
  have hcs_sc := ‹CalleeSavedPreserved _ _›
  have hsc_rel := reloc_protoChain m.Block .full sc (spF + 0x3c0#64) (spF + 0xb00#64)
    (by dsimp only [spF]; bv_omega)
  refine reaches_apply_sub hsc_rel (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨scBs, hscBs⟩
  have hsc_sp8 : ptsTo (spF + 0x3c0#64) .full scBs =
      (ptsToU64 (spF + 0x3c0#64) .full (word64OfBytesLE scBs 0) ∗
        ptsTo (spF + 0x3c8#64) .full (scBs.drop 8)) := by
    have h := split_ptsTo_word64 (spF + 0x3c0#64) (bs := scBs) (n := 96) (by omega)
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h
  have hsc_w96 := ptsTo_eq_words96 (spF + 0x3c8#64) (bs := scBs.drop 8) (by simp [hscBs])
  sep_rw [hsc_sp8, hsc_w96]; dsimp only [Words96At]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps 13
  let paP4 := paP3 - amortizedProtoChainClonePhys sc
  let saP4 := saP3 - amortizedProtoChainCloneSlots sc
  refine reaches_forget_u64 (spF + 0x3c0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_at (spF + 0x3c8#64) 16 ?_
  refine reaches_forget_at (spF + 0x3d8#64) 16 ?_
  refine reaches_forget_at (spF + 0x3e8#64) 16 ?_
  refine reaches_forget_at (spF + 0x3f8#64) 16 ?_
  refine reaches_forget_at (spF + 0x408#64) 16 ?_
  refine reaches_forget_at (spF + 0x418#64) 16 ?_
  sep_rw [
    uninit_merge_off spF 0x3c0 8 16 0x3c8 24, uninit_merge_off spF 0x3c0 24 16 0x3d8 40,
    uninit_merge_off spF 0x3c0 40 16 0x3e8 56, uninit_merge_off spF 0x3c0 56 16 0x3f8 72,
    uninit_merge_off spF 0x3c0 72 16 0x408 88, uninit_merge_off spF 0x3c0 88 16 0x418 104
  ]
  -- Clone `receiverChains = [rc]` (1 iteration)
  sym_steps 8
  sym_call (liftSubSymOk bug07MdpAtom.id b07Win1660Atom 0x1660 (rust_no_alloc_shim_in_runtime_ctx hplR hrt))
  have hcs_src := ‹CalleeSavedPreserved _ _›
  sym_steps 2
  have hrc1 : 1 ≤ (1#64 * BitVec.zeroExtend 64 (BitVec.truncate 32 104#64)).toNat := by decide
  have hrc2 : (1#64 * BitVec.zeroExtend 64 (BitVec.truncate 32 104#64)).toNat ≤ MAX_MALLOC_REQ := by decide
  have hrc3 : (BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)).toNat ≤ 16 := by decide
  have hrc4 : (BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)).toNat ≤
      (1#64 * BitVec.zeroExtend 64 (BitVec.truncate 32 104#64)).toNat := by decide
  have hrc5 : mallocPhysCost (1#64 * BitVec.zeroExtend 64 (BitVec.truncate 32 104#64)).toNat ≤ paP4 := by
    change mallocPhysCost 104 ≤ paP4; omega
  have hrc6 : mallocSlotsCost (1#64 * BitVec.zeroExtend 64 (BitVec.truncate 32 104#64)).toNat ≤ saP4 := by
    change mallocSlotsCost 104 ≤ saP4; omega
  sym_call (liftSubSymOk bug07MdpAtom.id b07Win1660Atom 0x1660 (hpool.alloc_std_ok paP4 saP4))
  have hcs_arc := ‹CalleeSavedPreserved _ _›
  sym_bind_regs rArc; let rcOut := rArc.x0
  rw [show (1#64 * BitVec.zeroExtend 64 (BitVec.truncate 32 104#64)).toNat = 104 by decide]
  refine reaches_strip_alloc_pure (o := rcOut) (n := 104)
    (by sep_frame; exact Entails.rfl) fun hrcOut_ne hrcOut_al hrcOut_bnd => ?_
  sym_branch hcbz_rc
  · exact False.elim (hrcOut_ne (by simpa using hcbz_rc))
  sep_rw [
    ← uninit_merge rcOut 32 72 104,
    ← uninit_merge_off rcOut 0x20 16 56 0x30 72,
    ← uninit_merge_off rcOut 0x30 32 24 0x50 56,
    ← uninit_merge_off rcOut 0x50 16 8 0x60 24
  ]
  sym_steps 13
  let paP5 := paP4 - mallocPhysCost 104
  let saP5 := saP4 - mallocSlotsCost 104
  have hrc_p : amortizedProtoChainClonePhys rc ≤ paP5 := by omega
  have hrc_s : amortizedProtoChainCloneSlots rc ≤ saP5 := by omega
  sym_call (liftSubAtomOk bug07MdpAtom.id b07Win1660Atom 0x1660
    (hpool.chain_clone_ok m.Block (spF + 0x3c0#64) rcSrcBuf .full rc paP5 saP5))
  have hcs_rc := ‹CalleeSavedPreserved _ _›
  have hrc_rel := reloc_protoChain m.Block .full rc (spF + 0x3c0#64) rcOut hrcOut_bnd
  refine reaches_apply_sub hrc_rel (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨rcBs, hrcBs⟩
  have hrc_w104 := ptsTo_eq_words104 (spF + 0x3c0#64) hrcBs
  sep_rw [hrc_w104]; dsimp only [Words104At, Words96At]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hrc_pair1 := ptsToU128_pair_eq (spF + 0x3d0#64)
    (word128OfBytesLE ((rcBs.take 96).drop 0x10) 0) (word128OfBytesLE ((rcBs.take 96).drop 0x20) 0)
  have hrc_pair2 := ptsToU128_pair_eq (spF + 0x3f0#64)
    (word128OfBytesLE ((rcBs.take 96).drop 0x30) 0) (word128OfBytesLE ((rcBs.take 96).drop 0x40) 0)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrc_pair1 hrc_pair2
  sep_rw [Entails.of_eq hrc_pair1, Entails.of_eq hrc_pair2]
  sym_steps 17; sym_bind_regs r17e0
  have hsimd_17e0 : SimdV10To15Eq rb0 r17e0 :=
    simd_after_call (simd_after_call (simd_after_call (simd_after_call (simd_after_call
      (simd_after_call (simd_after_call (simd_after_call (simd_after_call (simd_after_call
        hsimd1 hcs_s2) hcs_a2) hcs_m2) hcs_s3) hcs_a3) hcs_m3) hcs_sc) hcs_src) hcs_arc) hcs_rc
  b07_exit_to ctx 0x17e0#64
  -- Reassemble `ProtoChainOwn m.Block rcOut .full rc`, repack source fields, convert `sc` wand
  have hrc_repack :
      (ptsTo rcOut .full
          (leBytes128 (word128OfBytesLE (rcBs.take 96) 0) ++
            leBytes128 (word128OfBytesLE ((rcBs.take 96).drop 0x10) 0)) ∗
        ptsTo (rcOut + 0x20#64) .full (leBytes128 (word128OfBytesLE ((rcBs.take 96).drop 0x20) 0)) ∗
        ptsTo (rcOut + 0x30#64) .full
          (leBytes128 (word128OfBytesLE ((rcBs.take 96).drop 0x30) 0) ++
            leBytes128 (word128OfBytesLE ((rcBs.take 96).drop 0x40) 0)) ∗
        ptsTo (rcOut + 0x50#64) .full (leBytes128 (word128OfBytesLE ((rcBs.take 96).drop 0x50) 0)) ∗
        ptsTo (rcOut + 0x60#64) .full (leBytes64 (word64OfBytesLE (rcBs.drop 0x60) 0)) ∗
        (ptsTo rcOut .full rcBs -∗ ProtoChainOwn m.Block rcOut .full rc)) ⊢
      ProtoChainOwn m.Block rcOut .full rc := by
    have hp := (ptsTo_eq_words104 rcOut hrcBs).symm
    dsimp only [Words104At, Words96At, ptsToU128, ptsToU64] at hp
    have h0 := ptsToU128_pair_eq rcOut
      (word128OfBytesLE (rcBs.take 96) 0) (word128OfBytesLE ((rcBs.take 96).drop 0x10) 0)
    have h48 := ptsToU128_pair_eq (rcOut + 0x30#64)
      (word128OfBytesLE ((rcBs.take 96).drop 0x30) 0) (word128OfBytesLE ((rcBs.take 96).drop 0x40) 0)
    dsimp only [ptsToU128] at h0 h48
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h0 h48
    have hp' : (ptsTo rcOut .full
        (leBytes128 (word128OfBytesLE (rcBs.take 96) 0) ++
          leBytes128 (word128OfBytesLE ((rcBs.take 96).drop 0x10) 0)) ∗
        ptsTo (rcOut + 0x20#64) .full (leBytes128 (word128OfBytesLE ((rcBs.take 96).drop 0x20) 0)) ∗
        ptsTo (rcOut + 0x30#64) .full
          (leBytes128 (word128OfBytesLE ((rcBs.take 96).drop 0x30) 0) ++
            leBytes128 (word128OfBytesLE ((rcBs.take 96).drop 0x40) 0)) ∗
        ptsTo (rcOut + 0x50#64) .full (leBytes128 (word128OfBytesLE ((rcBs.take 96).drop 0x50) 0)) ∗
        ptsTo (rcOut + 0x60#64) .full (leBytes64 (word64OfBytesLE (rcBs.drop 0x60) 0))) ⊢
        ptsTo rcOut .full rcBs := by
      rw [← h0, ← h48, ← hp]; sep_perm
    exact Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hp') (sepImp_mp_swap _ _))
  refine reaches_apply_sub hrc_repack (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_at (spF + 0x3c0#64) 16 ?_
  refine reaches_forget_at (spF + 0x3d0#64) 32 ?_
  refine reaches_forget_at (spF + 0x3f0#64) 32 ?_
  refine reaches_forget_at (spF + 0x410#64) 16 ?_
  refine reaches_forget_u64 (spF + 0x420#64) _ (by sep_frame; exact Entails.rfl) ?_
  sep_rw [
    uninit_merge_off spF 0x3c0 16 32 0x3d0 48,
    uninit_merge_off spF 0x3c0 48 32 0x3f0 80,
    uninit_merge_off spF 0x3c0 80 16 0x410 96,
    uninit_merge_off spF 0x3c0 96 8 0x420 104
  ]
  refine reaches_apply_sub
    (repack_vec_nonempty m.Block (a.futPtr + 0x110#64) b2 o2 h20 h2_63 ho2_ne ho2_bnd)
    (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub
    (repack_vec_nonempty m.Block (a.futPtr + 0x128#64) b3 o3 h30 h3_63 ho3_ne ho3_bnd)
    (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  have hrc_src_repack :
      (ptsToU64 (a.futPtr + 0x140#64) .full (BitVec.ofNat 64 rcSrcCap) ∗
        ptsToU64 (a.futPtr + 0x148#64) .full rcSrcBuf ∗ ptsToU64 (a.futPtr + 0x150#64) .full 1#64 ∗
        ProtoChainOwn m.Block rcSrcBuf .full rc ∗
        ptsToUninit (rcSrcBuf + 104#64) (104 * (rcSrcCap - 1)) ∗
        m.Block rcSrcBuf (104 * rcSrcCap)) ⊢
      VecProtoChainOwn m.Block (a.futPtr + 0x140#64) .full [rc] := by
    unfold VecProtoChainOwn
    refine Entails.trans ?_ (sepExists_intro _ rcSrcCap)
    refine Entails.trans ?_ (sepExists_intro _ rcSrcBuf)
    refine pure_sepConj_intro_left ⟨hrc24, hrcLe, hrcCap63, hrc104Cap, hrcSrcNe, hrcSrcAl, hrcSrcBnd⟩ ?_
    simp only [hrcSrcCapNe, ↓reduceIte, List.length_singleton, ProtoChainSliceOwn, sepConj_emp,
      Nat.mul_one, BitVec.add_assoc, BitVec.reduceAdd]
    sep_perm
  refine reaches_apply_sub hrc_src_repack
    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  have hsc_wand_conv :
      (ptsTo (spF + 0xb00#64) .full scBs -∗ ProtoChainOwn m.Block (spF + 0xb00#64) .full sc) ⊢
      ((ptsToU64 (spF + 0xb00#64) .full (word64OfBytesLE scBs 0) ∗
        Words96At (spF + 0xb08#64) (scBs.drop 8)) -∗
        ProtoChainOwn m.Block (spF + 0xb00#64) .full sc) := by
    refine sepImp_intro ?_
    have hw96 := (ptsTo_eq_words96 (spF + 0xb08#64) (bs := scBs.drop 8) (by simp [hscBs])).symm
    have hsp8 := (split_ptsTo_word64 (spF + 0xb00#64) (bs := scBs) (n := 96) (by omega)).symm
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hw96 hsp8
    refine Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono_left _ (Entails.of_eq hw96))
        (Entails.trans (by sep_perm)
          (Entails.trans (sepConj_mono_left _ (Entails.of_eq hsp8)) (sepImp_mp_swap _ _))))
  refine reaches_apply_sub hsc_wand_conv (by sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre
    (by dsimp only [spF, ptsToU64, ptsToU32]; simp only [List.drop_drop, Nat.reduceAdd]; sep_perm)
    (hcont r17e0 o2 o3 rcOut scBs rfl rfl rfl
      (by dsimp only [r17e0]) (by dsimp only [r17e0]) hsimd_17e0 hrcOut_ne
      (by omega) hrcOut_bnd hscBs)

set_option maxHeartbeats 1600000 in
/-- Stage 2b (`+0x17e0 -> +0x2b10`): clones `pendingPreKey = some ppk`, `pendingKyberPreKey = some pkp`,
`aliceBaseKey`, and `pqRatchetState` (`b07Win17e0Atom`), exits `SynOpkPool`, packs cloned
`SessionStructureOwn` at `spF + 0xa70` (`b07Win193cAtom` + `pack_cloned_ss`), runs
`try_decrypt_with_state` returning `.err`, and branches to `+0x2b10`. -/
private theorem b07_stage2b_clone_tail_and_try_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    (PoolHeap : Nat → Nat → SepProp) {abortPre Frame : SepProp} {post : BitVec 64 → SepProp}
    {rb0 r17e0 : MachineRegs} {rem paP6 saP6 : Nat} {o1 o2 o3 rcOut nextPtr : BitVec 64}
    {scBs : List (BitVec 8)} {dqCt dqR dqL dqTape : Dfrac} {pm : PreKeySignalMessage}
    {innerAddrs : Option (List (BitVec 8))} {rName lName : List (BitVec 8)}
    {rDev lDev : BitVec 8} {tape : List (BitVec 8)} {sd : ProtoSessionData}
    {sc rc : ProtoChainData} {ppk : ProtoPendingPreKeyData} {pkp : ProtoPendingKyberData}
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmc_sym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hmdp : ctx ⊢ CodeAtomLoaded bug07MdpAtom pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hpool : SynOpkPoolFor PoolHeap onExit pl ctx m bug07ChainCloneId)
    (htry_dec : ∀ sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
      sd sm smAddrs msgType sessType sN sD rN rD tape pa sa,
      AbiCallOk onExit (pl.atomAddr bug07TryDecryptId) ctx
        (tryDecryptWithStateSpec m realCrypto.F realPqxdhPrims.K synOpkProtocolOps abortPre
          sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
          sd sm smAddrs msgType sessType sN sD rN rD tape pa sa))
    (ha : MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3264 ≤ rb0.sp.toNat)
    (hrem : 256 + tryDecryptStackNeed m synOpkProtocolOps + m.mallocStackNeed ≤ rem)
    (hsc_eq : sd.senderChain = some sc) (hrc_eq : sd.receiverChains = [rc])
    (hppk_eq : sd.pendingPreKey = some ppk) (hpkp_eq : sd.pendingKyberPreKey = some pkp)
    (h50 : sd.aliceBaseKey.length ≠ 0) (h60 : sd.pqRatchetState.length ≠ 0)
    (hppk0 : ppk.baseKey.length ≠ 0) (hpkp0 : pkp.ciphertext.length ≠ 0)
    (hppk_b : ppk.baseKey.length ≤ MAX_MALLOC_REQ)
    (hpkp_b : pkp.ciphertext.length ≤ MAX_MALLOC_REQ)
    (h5m : sd.aliceBaseKey.length ≤ MAX_MALLOC_REQ)
    (h6m : sd.pqRatchetState.length ≤ MAX_MALLOC_REQ)
    (hrcOut_ne : rcOut ≠ 0#64) (hrcOut_al : rcOut.toNat % 8 = 0)
    (hrcOut_bnd : rcOut.toNat + 104 ≤ 2 ^ 64)
    (hver_eq : (if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion) =
      pm.message.messageVersion.zeroExtend 32)
    (hsm_addrs : innerAddrs = pm.message.addresses)
    (htry_bnd : TryDecryptWithStateBounded realCrypto.F realPqxdhPrims.K
      synOpkProtocolOps sd pm.message rName lName tape)
    (htry_err : evalTryDecryptWithState realCrypto.F realPqxdhPrims.K synOpkProtocolOps
      sd pm.message .preKey rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) tape = .err)
    (hpa6 : mallocPhysCost ppk.baseKey.length + mallocPhysCost pkp.ciphertext.length +
      mallocPhysCost sd.aliceBaseKey.length + mallocPhysCost sd.pqRatchetState.length +
      tryDecryptPhysCost synOpkProtocolOps pm.message.ciphertext.length ≤ paP6)
    (hsa6 : mallocSlotsCost ppk.baseKey.length + mallocSlotsCost pkp.ciphertext.length +
      mallocSlotsCost sd.aliceBaseKey.length + mallocSlotsCost sd.pqRatchetState.length +
      tryDecryptSlotsCost synOpkProtocolOps pm.message.ciphertext.length ≤ saP6)
    (hr_sp : r17e0.sp = rb0.sp - 0xcc0#64) (hr_x19 : r17e0.x19 = a.futPtr)
    (hr_x23 : r17e0.x23 = BitVec.ofNat 64 sd.remoteIdentityPublic.length)
    (hr_x24 : r17e0.x24 = BitVec.ofNat 64 sd.rootKey.length)
    (hr_x25 : r17e0.x25 = rcOut) (hsimd_17e0 : SimdV10To15Eq rb0 r17e0)
    (hcont : ∀ (r2b10 : MachineRegs) (sdErr : ProtoSessionData) (w0 : BitVec 64)
        (tail40 : List (BitVec 8)) (pa2 sa2 : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)),
      r2b10.sp = rb0.sp - 0xcc0#64 → r2b10.x8 = w0 → r2b10.x19 = a.futPtr →
      r2b10.x25 = a.remoteAddrPtr → r2b10.x27 = (rb0.sp - 0xcc0#64) + 0x220#64 →
      r2b10.x28 = a.cxPtr → SimdV10To15Eq rb0 r2b10 →
      w0 ≠ resultOkNeg2Word ∧ w0 ≠ (-3#64 : BitVec 64) → tail40.length = 40 →
      paP6 - (mallocPhysCost ppk.baseKey.length + mallocPhysCost pkp.ciphertext.length +
        mallocPhysCost sd.aliceBaseKey.length + mallocPhysCost sd.pqRatchetState.length) -
        tryDecryptPhysCost synOpkProtocolOps pm.message.ciphertext.length ≤ pa2 →
      saP6 - (mallocSlotsCost ppk.baseKey.length + mallocSlotsCost pkp.ciphertext.length +
        mallocSlotsCost sd.aliceBaseKey.length + mallocSlotsCost sd.pqRatchetState.length) -
        tryDecryptSlotsCost synOpkProtocolOps pm.message.ciphertext.length ≤ sa2 →
      let spF := rb0.sp - 0xcc0#64
      Reaches onExit (pl.atomAddr bug07MdpAtom.id + 0x2b10#64)
        (ctx ∗ regsOwn r2b10 ∗ StackBelow spF rem ∗
          RustVecU8Own m.Block (a.futPtr + 0x158#64) .full sd.aliceBaseKey ∗
          RustVecU8Own m.Block (a.futPtr + 0x170#64) .full sd.pqRatchetState ∗
          OptPendingPreKeyOwn m.Block (a.futPtr + 0x1f0#64) .full (some ppk) ∗
          OptPendingKyberOwn m.Block (a.futPtr + 0x220#64) .full (some pkp) ∗
          ptsToU32 (a.futPtr + 0x248#64) .full sd.remoteRegistrationId ∗
          ptsToU32 (a.futPtr + 0x24c#64) .full sd.localRegistrationId ∗
          ptsToUninit spF 0x78 ∗
          ptsToU64 (spF + 0x78#64) .full (a.ctPtr + 0xc8#64) ∗
          ptsToUninit (spF + 0x80#64) 0x60 ∗
          ptsToU64 (spF + 0xe0#64) .full a.pollSretPtr ∗
          ptsToUninit (spF + 0xe8#64) 0x178 ∗
          ptsToU64 (spF + 0x260#64) .full w0 ∗
          ptsTo (spF + 0x268#64) .full tail40 ∗
          ((ptsToU64 (spF + 0x260#64) .full w0 ∗ ptsTo (spF + 0x268#64) .full tail40) -∗
            SignalProtocolErrorAnyOwn m.Block (spF + 0x260#64) .full) ∗
          ptsToUninit (spF + 0x290#64) 0xf0 ∗
          ptsToU64 (spF + 0x380#64) .full a.remoteAddrPtr ∗
          ptsToUninit (spF + 0x388#64) 4 ∗
          ptsToU8 (spF + 0x38c#64) .full 3#8 ∗
          ptsToUninit (spF + 0x38d#64) 3 ∗
          ptsToU64 (spF + 0x390#64) .full (spF + 0x38c#64) ∗
          ptsToU64 (spF + 0x398#64) .full a.ctPtr ∗
          ptsToU64 (spF + 0x3a0#64) .full (spF + 0x380#64) ∗
          ptsToU64 (spF + 0x3a8#64) .full 0#64 ∗
          ptsToU64 (spF + 0x3b0#64) .full 8#64 ∗
          ptsToU64 (spF + 0x3b8#64) .full 0#64 ∗
          ptsToUninit (spF + 0x3c0#64) 0x6b0 ∗
          SessionStructureOwn m.Block (spF + 0xa70#64) .full sdErr ∗
          ptsToUninit (spF + 0xbc8#64) 0x88 ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
          CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
          CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗
          m.Heap pa2 sa2 ∗ Frame) post) :
    let spF := rb0.sp - 0xcc0#64
    Reaches onExit (pl.atomAddr bug07MdpAtom.id + 0x17e0#64)
      (ctx ∗ regsOwn r17e0 ∗ StackBelow spF rem ∗
        RustVecU8Own m.Block (a.futPtr + 0x158#64) .full sd.aliceBaseKey ∗
        RustVecU8Own m.Block (a.futPtr + 0x170#64) .full sd.pqRatchetState ∗
        OptPendingPreKeyOwn m.Block (a.futPtr + 0x1f0#64) .full (some ppk) ∗
        OptPendingKyberOwn m.Block (a.futPtr + 0x220#64) .full (some pkp) ∗
        ptsToU32 (a.futPtr + 0x248#64) .full sd.remoteRegistrationId ∗
        ptsToU32 (a.futPtr + 0x24c#64) .full sd.localRegistrationId ∗
        ClonedVecParts m.Block o1 sd.localIdentityPublic ∗
        ClonedVecParts m.Block o2 sd.remoteIdentityPublic ∗
        ClonedVecParts m.Block o3 sd.rootKey ∗
        ProtoChainOwn m.Block rcOut .full rc ∗ m.Block rcOut 104 ∗
        ((ptsToU64 (spF + 0xb00#64) .full (word64OfBytesLE scBs 0) ∗
          Words96At (spF + 0xb08#64) (scBs.drop 8)) -∗
          ProtoChainOwn m.Block (spF + 0xb00#64) .full sc) ∗
        ptsToUninit spF 12 ∗ ptsToUninit (spF + 0xc#64) 4 ∗
        ptsToUninit (spF + 0x10#64) 8 ∗ ptsToUninit (spF + 0x18#64) 8 ∗
        ptsToUninit (spF + 0x20#64) 8 ∗ ptsToUninit (spF + 0x28#64) 4 ∗
        ptsToUninit (spF + 0x2c#64) 4 ∗
        ptsToU64 (spF + 0x30#64) .full (BitVec.ofNat 64 sd.remoteIdentityPublic.length) ∗
        ptsToUninit (spF + 0x38#64) 8 ∗
        ptsToU64 (spF + 0x40#64) .full 1#64 ∗
        ptsToU64 (spF + 0x48#64) .full (word64OfBytesLE scBs 0) ∗
        ptsToU64 (spF + 0x50#64) .full o3 ∗
        ptsToUninit (spF + 0x58#64) 4 ∗
        ptsToU32 (spF + 0x5c#64) .full sd.previousCounter ∗
        ptsToU64 (spF + 0x60#64) .full (a.futPtr + 0xf8#64) ∗
        ptsToU64 (spF + 0x68#64) .full (a.futPtr + 0xe0#64) ∗
        ptsToU64 (spF + 0x70#64) .full a.remoteAddrPtr ∗
        ptsToU64 (spF + 0x78#64) .full (a.ctPtr + 0xc8#64) ∗
        ptsToU64 (spF + 0x80#64) .full o2 ∗
        ptsToUninit (spF + 0x88#64) 16 ∗
        ptsToU64 (spF + 0x98#64) .full a.localAddrPtr ∗
        ptsToU64 (spF + 0xa0#64) .full o1 ∗
        ptsToUninit (spF + 0xa8#64) 8 ∗
        ptsToU64 (spF + 0xb0#64) .full a.ctPtr ∗
        ptsToU32 (spF + 0xb8#64) .full (pm.message.messageVersion.zeroExtend 32) ∗
        ptsToUninit (spF + 0xbc#64) 4 ∗
        ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
        ptsToU64 (spF + 0xc8#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
        ptsToU32 (spF + 0xd0#64) .full sd.sessionVersion ∗
        ptsToUninit (spF + 0xd4#64) 12 ∗
        ptsToU64 (spF + 0xe0#64) .full a.pollSretPtr ∗
        ptsToUninit (spF + 0xe8#64) 0x298 ∗
        ptsToU64 (spF + 0x380#64) .full a.remoteAddrPtr ∗
        ptsToUninit (spF + 0x388#64) 4 ∗
        ptsToU8 (spF + 0x38c#64) .full 3#8 ∗
        ptsToUninit (spF + 0x38d#64) 3 ∗
        ptsToU64 (spF + 0x390#64) .full (spF + 0x38c#64) ∗
        ptsToU64 (spF + 0x398#64) .full a.ctPtr ∗
        ptsToU64 (spF + 0x3a0#64) .full (spF + 0x380#64) ∗
        ptsToU64 (spF + 0x3a8#64) .full 0#64 ∗
        ptsToU64 (spF + 0x3b0#64) .full 8#64 ∗
        ptsToU64 (spF + 0x3b8#64) .full 0#64 ∗
        ptsToUninit (spF + 0x3c0#64) 104 ∗
        ptsToUninit (spF + 0x428#64) 0x4e8 ∗
        ptsTo (spF + 0x910#64) .full
          (leBytes128 (word128OfBytesLE (scBs.drop 8) 0) ++
            leBytes128 (word128OfBytesLE ((scBs.drop 8).drop 16) 0)) ∗
        ptsTo (spF + 0x930#64) .full
          (leBytes128 (word128OfBytesLE ((scBs.drop 8).drop 32) 0) ++
            leBytes128 (word128OfBytesLE ((scBs.drop 8).drop 48) 0)) ∗
        ptsTo (spF + 0x950#64) .full
          (leBytes128 (word128OfBytesLE ((scBs.drop 8).drop 64) 0) ++
            leBytes128 (word128OfBytesLE ((scBs.drop 8).drop 80) 0)) ∗
        ptsToUninit (spF + 0x970#64) 0x100 ∗
        ptsToUninit (spF + 0xa70#64) 344 ∗
        ptsToUninit (spF + 0xbc8#64) 0x88 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
        CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
        CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗
        PoolHeap paP6 saP6 ∗ Frame) post := by
  intro spF
  rcases ha with ⟨_, _, _, _, _, _, _, _, _, hct_ne, hct_al, hct_248,
    hrm_ne, hrm_al, hlc_ne, hlc_al, _⟩
  have hlt63 := max_malloc_req_lt_pow63
  have h5_63 : sd.aliceBaseKey.length < 2 ^ 63 := lt_of_le_of_lt h5m hlt63
  have h6_63 : sd.pqRatchetState.length < 2 ^ 63 := lt_of_le_of_lt h6m hlt63
  have hppk_63 : ppk.baseKey.length < 2 ^ 63 := lt_of_le_of_lt hppk_b hlt63
  have hpkp_63 : pkp.ciphertext.length < 2 ^ 63 := lt_of_le_of_lt hpkp_b hlt63
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hsp_lt : spF.toNat + 0xc50 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hmem_ok : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs) :=
    fun dq bs => memcpy_uninit_of_code dq bs hmc_sym hmc_code
  -- Unpack `aliceBaseKey`, `pqRatchetState`, `ppk`, `pkp`, and pair `regIdWord sd`
  sep_rw [unpack_rustVecU8_nonempty m.Block (a.futPtr + 0x158#64) sd.aliceBaseKey h50]
  sym_open_inv as ⟨b5, hbnd5⟩
  sep_rw [unpack_rustVecU8_nonempty m.Block (a.futPtr + 0x170#64) sd.pqRatchetState h60]
  sym_open_inv as ⟨b6, hbnd6⟩
  sep_rw [b07_unpack_ppk_nonempty m.Block (a.futPtr + 0x1f0#64) ppk hppk0]
  sym_open_inv as ⟨ppkPadOpt, ppkPadEnd, ppkCap, ppkBuf, hppk48, hppkPadE, hppkPadO,
    hppkCap63, hppkLe, hppkBufNe, hppkBufBnd⟩
  sep_rw [b07_unpack_pkp_nonempty m.Block (a.futPtr + 0x220#64) pkp hpkp0]
  sym_open_inv as ⟨pkpPadEnd, pkpCap, pkpBuf, hpkp32, hpkpPadE, hpkpCap63, hpkpLe,
    hpkpBufNe, hpkpBufBnd⟩
  have hreg_eq := ptsToU32_regIds_eq (a.futPtr + 0x248#64) sd
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hreg_eq ⊢
  sep_rw [hreg_eq]
  -- 1. `b07Win17e0Atom` (`+0x17e0..+0x193c`): `ppk`, `pkp`, `aliceBaseKey`, `pqRatchetState`
  refine reaches_with_sub bug07MdpAtom b07Win17e0Atom 0x17e0 0 hmdp hno_ven b07Win17e0Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub17e0 hven17e0 => ?_
  have _ := hsub17e0
  have _ := hven17e0 b07Win17e0Atom.id 0x28; have _ := hven17e0 b07Win17e0Atom.id 0x34
  have _ := hven17e0 b07Win17e0Atom.id 0x48; have _ := hven17e0 b07Win17e0Atom.id 0x8c
  have _ := hven17e0 b07Win17e0Atom.id 0x98; have _ := hven17e0 b07Win17e0Atom.id 0xac
  have _ := hven17e0 b07Win17e0Atom.id 0xd8; have _ := hven17e0 b07Win17e0Atom.id 0xe4
  have _ := hven17e0 b07Win17e0Atom.id 0xf8; have _ := hven17e0 b07Win17e0Atom.id 0x120
  have _ := hven17e0 b07Win17e0Atom.id 0x12c; have _ := hven17e0 b07Win17e0Atom.id 0x140
  rw [regs_eq_of_fields r17e0
    { r17e0 with sp := spF, x19 := a.futPtr,
                 x23 := BitVec.ofNat 64 sd.remoteIdentityPublic.length,
                 x24 := BitVec.ofNat 64 sd.rootKey.length, x25 := rcOut }
    (hsp := hr_sp) (h19 := hr_x19) (h23 := hr_x23) (h24 := hr_x24) (h25 := hr_x25)]
  -- Clone `ppk.baseKey`
  sym_steps 3; sym_branch hcmn_ppk
  · exact False.elim (Bool.eq_false_iff.mp (ofNat64_add_one_ne_zero hppkCap63) hcmn_ppk)
  sym_steps 6; sym_branch hcbz_ppk
  · exact False.elim (hppk0 ((ofNat64_eq_zero_iff (by omega)).mp hcbz_ppk))
  sym_steps 1
  sym_call (liftSubSymOk bug07MdpAtom.id b07Win17e0Atom 0x17e0 (rust_no_alloc_shim_in_runtime_ctx hplR hrt))
  have hcs_sppk := ‹CalleeSavedPreserved _ _›
  sym_steps 2
  obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (n := ppk.baseKey.length) (pa := paP6) (sa := saP6)
    (by omega) hppk_b (by omega) (by omega)
  sym_call (liftSubSymOk bug07MdpAtom.id b07Win17e0Atom 0x17e0 (hpool.alloc_std_ok paP6 saP6))
  have hcs_appk := ‹CalleeSavedPreserved _ _›
  sym_bind_regs rAppk; let oPpk := rAppk.x0
  rw [ofNat64_toNat (by omega)]
  refine reaches_strip_alloc_pure (o := oPpk) (n := ppk.baseKey.length)
    (by sep_frame; exact Entails.rfl) fun hoPpk_ne _ hoPpk_bnd => ?_
  sym_branch hcbz_oppk
  · exact False.elim (hoPpk_ne (by simpa using hcbz_oppk))
  sym_steps 4
  have hppkBuf_bnd : ppkBuf.toNat + ppk.baseKey.length ≤ 2 ^ 64 := by omega
  obtain ⟨_, _, _⟩ := memcpy_u8_pure (n := ppk.baseKey.length) (dst := oPpk) (src := ppkBuf)
    hppk_b hoPpk_bnd hppkBuf_bnd
  sym_call (liftSubSymOk bug07MdpAtom.id b07Win17e0Atom 0x17e0 (hmem_ok .full ppk.baseKey))
  have hcs_mppk := ‹CalleeSavedPreserved _ _›
  let paP7 := paP6 - mallocPhysCost ppk.baseKey.length
  let saP7 := saP6 - mallocSlotsCost ppk.baseKey.length
  -- Clone `pkp.ciphertext` (`0x1840..0x1890`)
  sym_steps 7; sym_branch hcmn_pkp
  · exact False.elim (Bool.eq_false_iff.mp (ofNat64_add_one_ne_zero hpkpCap63) hcmn_pkp)
  sym_steps 4; sym_branch hcbz_pkp
  · exact False.elim (hpkp0 ((ofNat64_eq_zero_iff (by omega)).mp hcbz_pkp))
  sym_steps 1
  sym_call (liftSubSymOk bug07MdpAtom.id b07Win17e0Atom 0x17e0 (rust_no_alloc_shim_in_runtime_ctx hplR hrt))
  have hcs_spkp := ‹CalleeSavedPreserved _ _›
  sym_steps 2
  obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (n := pkp.ciphertext.length) (pa := paP7) (sa := saP7)
    (by omega) hpkp_b (by omega) (by omega)
  sym_call (liftSubSymOk bug07MdpAtom.id b07Win17e0Atom 0x17e0 (hpool.alloc_std_ok paP7 saP7))
  have hcs_apkp := ‹CalleeSavedPreserved _ _›
  sym_bind_regs rApkp; let oPkp := rApkp.x0
  rw [ofNat64_toNat (by omega)]
  refine reaches_strip_alloc_pure (o := oPkp) (n := pkp.ciphertext.length)
    (by sep_frame; exact Entails.rfl) fun hoPkp_ne _ hoPkp_bnd => ?_
  sym_branch hcbz_opkp
  · exact False.elim (hoPkp_ne (by simpa using hcbz_opkp))
  sym_steps 4
  have hpkpBuf_bnd : pkpBuf.toNat + pkp.ciphertext.length ≤ 2 ^ 64 := by omega
  obtain ⟨_, _, _⟩ := memcpy_u8_pure (n := pkp.ciphertext.length) (dst := oPkp) (src := pkpBuf)
    hpkp_b hoPkp_bnd hpkpBuf_bnd
  sym_call (liftSubSymOk bug07MdpAtom.id b07Win17e0Atom 0x17e0 (hmem_ok .full pkp.ciphertext))
  have hcs_mpkp := ‹CalleeSavedPreserved _ _›
  let paP8 := paP7 - mallocPhysCost pkp.ciphertext.length
  let saP8 := saP7 - mallocSlotsCost pkp.ciphertext.length
  -- Clone `aliceBaseKey` (`0x18a4..0x18dc`)
  sym_steps 5; sym_branch hcbz5
  · exact False.elim (h50 ((ofNat64_eq_zero_iff (by omega)).mp hcbz5))
  sym_steps 1
  sym_call (liftSubSymOk bug07MdpAtom.id b07Win17e0Atom 0x17e0 (rust_no_alloc_shim_in_runtime_ctx hplR hrt))
  have hcs_s5 := ‹CalleeSavedPreserved _ _›
  sym_steps 2
  obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (n := sd.aliceBaseKey.length) (pa := paP8) (sa := saP8)
    (by omega) h5m (by omega) (by omega)
  sym_call (liftSubSymOk bug07MdpAtom.id b07Win17e0Atom 0x17e0 (hpool.alloc_std_ok paP8 saP8))
  have hcs_a5 := ‹CalleeSavedPreserved _ _›
  sym_bind_regs rA5; let o5 := rA5.x0
  rw [ofNat64_toNat (by omega)]
  refine reaches_strip_alloc_pure (o := o5) (n := sd.aliceBaseKey.length)
    (by sep_frame; exact Entails.rfl) fun ho5_ne _ ho5_bnd => ?_
  sym_branch hcbz_o5
  · exact False.elim (ho5_ne (by simpa using hcbz_o5))
  sym_steps 4
  obtain ⟨_, _, _⟩ := memcpy_u8_pure (n := sd.aliceBaseKey.length) (dst := o5) (src := b5) h5m ho5_bnd hbnd5
  sym_call (liftSubSymOk bug07MdpAtom.id b07Win17e0Atom 0x17e0 (hmem_ok .full sd.aliceBaseKey))
  have hcs_m5 := ‹CalleeSavedPreserved _ _›
  let paP9 := paP8 - mallocPhysCost sd.aliceBaseKey.length
  let saP9 := saP8 - mallocSlotsCost sd.aliceBaseKey.length
  -- Clone `pqRatchetState` (`0x18e4..0x1934`)
  sym_steps 3; sym_branch hcbz6
  · exact False.elim (h60 ((ofNat64_eq_zero_iff (by omega)).mp hcbz6))
  sym_steps 6
  sym_call (liftSubSymOk bug07MdpAtom.id b07Win17e0Atom 0x17e0 (rust_no_alloc_shim_in_runtime_ctx hplR hrt))
  have hcs_s6 := ‹CalleeSavedPreserved _ _›
  sym_steps 2
  obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (n := sd.pqRatchetState.length) (pa := paP9) (sa := saP9)
    (by omega) h6m (by omega) (by omega)
  sym_call (liftSubSymOk bug07MdpAtom.id b07Win17e0Atom 0x17e0 (hpool.alloc_std_ok paP9 saP9))
  have hcs_a6 := ‹CalleeSavedPreserved _ _›
  sym_bind_regs rA6; let o6 := rA6.x0
  rw [ofNat64_toNat (by omega)]
  refine reaches_strip_alloc_pure (o := o6) (n := sd.pqRatchetState.length)
    (by sep_frame; exact Entails.rfl) fun ho6_ne _ ho6_bnd => ?_
  sym_branch hcbz_o6
  · exact False.elim (ho6_ne (by simpa using hcbz_o6))
  sym_steps 4
  obtain ⟨_, _, _⟩ := memcpy_u8_pure (n := sd.pqRatchetState.length) (dst := o6) (src := b6) h6m ho6_bnd hbnd6
  sym_call (liftSubSymOk bug07MdpAtom.id b07Win17e0Atom 0x17e0 (hmem_ok .full sd.pqRatchetState))
  have hcs_m6 := ‹CalleeSavedPreserved _ _›
  sym_steps 5; sym_bind_regs r193c
  have hsimd_193c : SimdV10To15Eq rb0 r193c :=
    simd_after_call (simd_after_call (simd_after_call (simd_after_call (simd_after_call
      (simd_after_call (simd_after_call (simd_after_call (simd_after_call (simd_after_call
        (simd_after_call (simd_after_call hsimd_17e0 hcs_sppk) hcs_appk) hcs_mppk)
        hcs_spkp) hcs_apkp) hcs_mpkp) hcs_s5) hcs_a5) hcs_m5) hcs_s6) hcs_a6) hcs_m6
  b07_exit_to ctx 0x193c#64
  -- Repack source fields touched by `b07Win17e0Atom` & exit `SynOpkPool`
  sep_rw [← hreg_eq]
  refine reaches_apply_sub
    (repack_vec_nonempty m.Block (a.futPtr + 0x158#64) b5 o5 h50 h5_63 ho5_ne ho5_bnd)
    (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub
    (repack_vec_nonempty m.Block (a.futPtr + 0x170#64) b6 o6 h60 h6_63 ho6_ne ho6_bnd)
    (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub
    (b07_repack_ppk_nonempty m.Block (a.futPtr + 0x1f0#64) ppk ppkPadOpt ppkPadEnd ppkCap ppkBuf
      ⟨hppk48, hppkPadE, hppkPadO, hppkCap63, hppkLe, hppkBufNe, hppkBufBnd⟩ hppk0)
    (by dsimp only [ptsToU64, ptsToU32]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub
    (b07_repack_pkp_nonempty m.Block (a.futPtr + 0x220#64) pkp pkpPadEnd pkpCap pkpBuf
      ⟨hpkp32, hpkpPadE, hpkpCap63, hpkpLe, hpkpBufNe, hpkpBufBnd⟩ hpkp0)
    (by dsimp only [ptsToU64, ptsToU32]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  let paP10 := paP9 - mallocPhysCost sd.pqRatchetState.length
  let saP10 := saP9 - mallocSlotsCost sd.pqRatchetState.length
  refine reaches_apply_sub (hpool.exit paP10 saP10) (by sep_frame; exact Entails.rfl) ?_
  -- Pair `[spF + 0x18..0x28]` and `[spF + 0x38..0x48]` for `ldp` at `0x19ac`, `0x19cc`
  have hp18 := ptsToU64_pair_eq (spF + 0x18#64) ppk.timestamp oPpk
  have hp38 := ptsToU64_pair_eq (spF + 0x38#64) (BitVec.ofNat 64 sd.rootKey.length) 1#64
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp18 hp38
  sep_rw [hp18, hp38]
  -- Split `ptsToUninit (spF + 0xa70#64) 344` for the 344-byte `SessionStructure` assembly
  have ha70_sp := ptsToUninit_eq_segments (base := spF + 0xa70#64)
    [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8,
     8, 16, 16, 16, 16, 16, 16,
     8, 8, 8, 4, 4, 8, 4, 4, 8, 8, 8, 4, 4, 4, 4, 8] (by decide)
  dsimp only [UninitSegments, listNatSum] at ha70_sp
  simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at ha70_sp
  sep_rw [Entails.of_eq ha70_sp,
    ← uninit_merge_off spF 0xe8 0x178 0x120 0x260 0x298,
    ← uninit_merge_off spF 0x260 48 0xf0 0x290 0x120]
  sep_rw [cliAddressOwn_to_protocolAddressOwn m.Block a.remoteAddrPtr dqR rName rDev]
  sym_open_inv as ⟨rDev32, hr32⟩
  sep_rw [cliAddressOwn_to_protocolAddressOwn m.Block a.localAddrPtr dqL lName lDev]
  sym_open_inv as ⟨lDev32, hl32⟩
  dsimp only [PreKeySignalMessageOwn]; sym_open_inv as ⟨pad7Pm, _, hpad7Pm⟩
  have heval_eq := evalTryDecryptWithState_dev32_eq realCrypto.F realPqxdhPrims.K synOpkProtocolOps
    sd pm.message .preKey rName rDev32 rDev lName lDev32 lDev tape hr32 hl32
  -- 2. `b07Win193cAtom` (`+0x193c..+0x1a70`): assemble cloned `SessionStructure`, check version, `try_decrypt_with_state`
  refine reaches_with_sub bug07MdpAtom b07Win193cAtom 0x193c 0 hmdp hno_ven b07Win193cAtom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub193c hven193c => ?_
  have _ := hsub193c; have _ := hven193c b07Win193cAtom.id 0x118
  sym_steps 62
  sym_branch hbr_ver
  · exfalso
    have hve : (if (sd.sessionVersion == 0#32) = true then 2#32 else sd.sessionVersion) =
        pm.message.messageVersion.zeroExtend 32 := hver_eq
    simp only [bne_iff_ne, ne_eq] at hbr_ver
    apply hbr_ver
    by_cases hv0 : sd.sessionVersion = 0#32 <;> simp [hv0] at hve ⊢ <;> exact hve
  rw [hcs_m6.d8_eq, hcs_a6.d8_eq, hcs_s6.d8_eq, hcs_m5.d8_eq, hcs_a5.d8_eq, hcs_s5.d8_eq,
      zext128_trunc64]
  -- Materialize 4-byte padding slots for cloned `ppk`/`pkp` and pack `SessionStructureOwn` via `pack_cloned_ss`
  refine reaches_mat_uninit (spF + 0xb94#64) 4 (by sep_frame; exact Entails.rfl) fun padPpkDst hpPpkDst => ?_
  refine reaches_mat_uninit (spF + 0xbb4#64) 4 (by sep_frame; exact Entails.rfl) fun padPkpDst hpPkpDst => ?_
  have hrcOut_wand :
      (ProtoChainOwn m.Block rcOut .full rc ∗ m.Block rcOut 104) ⊢
      ((ptsToU64 ((spF + 0xa70#64) + 0x48#64) .full 1#64 ∗
        ptsToU64 ((spF + 0xa70#64) + 0x50#64) .full rcOut ∗
        ptsToU64 ((spF + 0xa70#64) + 0x58#64) .full 1#64) -∗
        VecProtoChainOwn m.Block ((spF + 0xa70#64) + 0x48#64) .full [rc]) := by
    refine sepImp_intro ?_
    dsimp only [VecProtoChainOwn, List.length_singleton]
    refine Entails.trans ?_ (sepExists_intro _ 1); refine Entails.trans ?_ (sepExists_intro _ rcOut)
    rw [pure_eq_emp ⟨by dsimp only [spF]; bv_omega, Nat.le_refl _, by decide, by decide,
      hrcOut_ne, hrcOut_al, hrcOut_bnd⟩, emp_sepConj]
    simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte, ProtoChainSliceOwn, Nat.sub_self,
      Nat.mul_zero, Nat.mul_one, AtomSep.ptsToUninit_zero, emp_sepConj, sepConj_emp]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  have hppk_parts :
      (ptsTo oPpk .full ppk.baseKey ∗ m.Block oPpk ppk.baseKey.length) ⊢
      ClonedOptPpkParts m.Block (BitVec.ofNat 64 ppk.baseKey.length) oPpk ppk.timestamp
        (word32OfBytesLE (ppkIdBytes ppk.preKeyId ppkPadOpt) 0)
        (word32OfBytesLE ((ppkIdBytes ppk.preKeyId ppkPadOpt).drop 4) 0)
        ppk.signedPreKeyId sd.pendingPreKey := by
    rw [hppk_eq]; dsimp only [ClonedOptPpkParts]
    refine Entails.trans ?_ (sepExists_intro _ ppkPadOpt)
    have hpo : match ppk.preKeyId with | none => ppkPadOpt.length = 4 | some _ => True := by
      cases hpk : ppk.preKeyId
      · simpa [hpk] using hppkPadO
      · trivial
    rw [pure_eq_emp ⟨hpo, rfl, rfl, rfl, rfl, rfl⟩, emp_sepConj]
    exact clonedVecParts_nonempty hppk0 hppk_63 hoPpk_ne hoPpk_bnd
  have hpkp_parts :
      (ptsTo oPkp .full pkp.ciphertext ∗ m.Block oPkp pkp.ciphertext.length) ⊢
      ClonedOptPkpParts m.Block (BitVec.ofNat 64 pkp.ciphertext.length) oPkp pkp.preKeyId
        sd.pendingKyberPreKey := by
    rw [hpkp_eq]; dsimp only [ClonedOptPkpParts]
    rw [pure_eq_emp ⟨rfl, rfl⟩, emp_sepConj]
    exact clonedVecParts_nonempty hpkp0 hpkp_63 hoPkp_ne hoPkp_bnd
  refine reaches_apply_sub hrcOut_wand (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub hppk_parts (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub hpkp_parts (by sep_frame; exact Entails.rfl) ?_
  have hsc_wand_opt :
      ((ptsToU64 (spF + 0xb00#64) .full (word64OfBytesLE scBs 0) ∗
        Words96At (spF + 0xb08#64) (scBs.drop 8)) -∗
        ProtoChainOwn m.Block (spF + 0xb00#64) .full sc) =
      ((ptsToU64 ((spF + 0xa70#64) + 0x90#64) .full (word64OfBytesLE scBs 0) ∗
        Words96At ((spF + 0xa70#64) + 0x98#64) (scBs.drop 8)) -∗
        OptProtoChainOwn m.Block ((spF + 0xa70#64) + 0x90#64) .full sd.senderChain) := by
    rw [hsc_eq]; dsimp only [OptProtoChainOwn]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_apply_sub (Entails.of_eq hsc_wand_opt)
    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  have hpack_ss := pack_cloned_ss (block := m.Block) (base := spF + 0xa70#64)
    (o1 := o1) (o2 := o2) (o3 := o3) (oAlice := o5) (oPq := o6)
    (scW0 := word64OfBytesLE scBs 0) (rcOut := rcOut)
    (ppkWCap := BitVec.ofNat 64 ppk.baseKey.length) (ppkWBuf := oPpk) (ppkWTs := ppk.timestamp)
    (pkpWCap := BitVec.ofNat 64 pkp.ciphertext.length) (pkpWBuf := oPkp)
    (ppkWOpt0 := word32OfBytesLE (ppkIdBytes ppk.preKeyId ppkPadOpt) 0)
    (ppkWOpt1 := word32OfBytesLE ((ppkIdBytes ppk.preKeyId ppkPadOpt).drop 4) 0)
    (ppkWSpk := ppk.signedPreKeyId) (pkpWId := pkp.preKeyId)
    (scTail96 := scBs.drop 8) (padPpkDst := padPpkDst) (padPkpDst := padPkpDst) (sd := sd)
    (by dsimp only [spF]; bv_omega) hpPpkDst hpPkpDst
  rw [hrc_eq] at hpack_ss
  simp only [List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd] at hpack_ss
  refine reaches_apply_sub hpack_ss
    (by dsimp only [Words96At, ptsToU128, ptsToU64, ptsToU32]
        simp only [BitVec.add_assoc, BitVec.reduceAdd, List.drop_drop, Nat.reduceAdd]
        sep_frame; exact Entails.rfl) ?_
  -- Call `try_decrypt_with_state` = `.err`
  sym_steps 7
  have hcall_try := htry_dec (spF + 0x260#64) (spF + 0xa70#64) a.remoteAddrPtr a.localAddrPtr a.ctPtr
    nextPtr dqR dqL dqCt dqTape sd pm.message innerAddrs .preKey 0#64 rName rDev32 lName lDev32 tape paP10 saP10
  dsimp only [tryDecryptWithStateSpec] at hcall_try
  rw [heval_eq, htry_err] at hcall_try
  simp only [LibsignalBinary.Proofs.Cli.HrmSpecs.HrmEval.isPanic, Bool.false_eq_true, ↓reduceIte] at hcall_try
  have htry_stack : tryDecryptStackNeed m synOpkProtocolOps ≤ rem := by omega
  have htry_phys : tryDecryptPhysCost synOpkProtocolOps pm.message.ciphertext.length ≤ paP10 := by omega
  have htry_slots : tryDecryptSlotsCost synOpkProtocolOps pm.message.ciphertext.length ≤ saP10 := by omega
  have h260_ne : spF + 0x260#64 ≠ 0#64 := by dsimp only [spF]; bv_omega
  have h260_al : (spF + 0x260#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h260_48 : (spF + 0x260#64).toNat + 48 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have ha70_ne : spF + 0xa70#64 ≠ 0#64 := by dsimp only [spF]; bv_omega
  have ha70_al : (spF + 0xa70#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  sym_call (liftSubAtomOk bug07MdpAtom.id b07Win193cAtom 0x193c hcall_try)
  have hcsTry := ‹CalleeSavedPreserved _ _›
  sym_open_inv as ⟨pa2, sa2, sdErr, np', tp', hpa2, hsa2⟩
  refine reaches_apply_sub (b07_repack_pksm_addrs hct_248 hpad7Pm hr32 hl32)
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [PollReadyVecResultOwn]
  refine reaches_apply_sub (relocHead_speAny m.Block (spF + 0x260#64) (spF + 0x260#64) h260_48)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨w0, tail40, hw0, htl40⟩
  sym_steps 5; sym_branch hbr_ok; swap
  · exact False.elim (neg2_add2_ne_zero hw0.1 (by simpa using hbr_ok))
  sym_bind_regs r2b10
  have hsimd_2b10 : SimdV10To15Eq rb0 r2b10 := simd_after_call hsimd_193c hcsTry
  b07_exit_to ctx 0x2b10#64
  -- Forget dead Stage 2 stack scratch `0..0x78`, `0x80..0xe0`, `0x910..0x970`
  sep_rw [← hp18, ← hp38]
  refine reaches_forget_u32 (spF + 0xc#64) _ (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x10#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x18#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x20#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32 (spF + 0x28#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32 (spF + 0x2c#64) _ (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x30#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x38#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x40#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x48#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x50#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32 (spF + 0x5c#64) _ (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x60#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x68#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x70#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x80#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x98#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xa0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xb0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32 (spF + 0xb8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xc0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xc8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32 (spF + 0xd0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (spF + 0x910#64) 32 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (spF + 0x930#64) 32 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (spF + 0x950#64) 32 (by sep_frame; exact Entails.rfl) (by simp) ?_
  sep_rw [
    uninit_merge spF 12 4 16, uninit_merge spF 16 8 24, uninit_merge spF 24 8 32,
    uninit_merge spF 32 8 40, uninit_merge spF 40 4 44, uninit_merge spF 44 4 48,
    uninit_merge spF 48 8 56, uninit_merge spF 56 8 64, uninit_merge spF 64 8 72,
    uninit_merge spF 72 8 80, uninit_merge spF 80 8 88, uninit_merge spF 88 4 92,
    uninit_merge spF 92 4 96, uninit_merge spF 96 8 104, uninit_merge spF 104 8 112,
    uninit_merge spF 112 8 0x78,
    uninit_merge_off spF 0x80 8 16 0x88 0x18, uninit_merge_off spF 0x80 0x18 8 0x98 0x20,
    uninit_merge_off spF 0x80 0x20 8 0xa0 0x28, uninit_merge_off spF 0x80 0x28 8 0xa8 0x30,
    uninit_merge_off spF 0x80 0x30 8 0xb0 0x38, uninit_merge_off spF 0x80 0x38 4 0xb8 0x3c,
    uninit_merge_off spF 0x80 0x3c 4 0xbc 0x40, uninit_merge_off spF 0x80 0x40 8 0xc0 0x48,
    uninit_merge_off spF 0x80 0x48 8 0xc8 0x50, uninit_merge_off spF 0x80 0x50 4 0xd0 0x54,
    uninit_merge_off spF 0x80 0x54 12 0xd4 0x60,
    uninit_merge_off spF 0x3c0 104 0x4e8 0x428 0x550,
    uninit_merge_off spF 0x3c0 0x550 32 0x910 0x570,
    uninit_merge_off spF 0x3c0 0x570 32 0x930 0x590,
    uninit_merge_off spF 0x3c0 0x590 32 0x950 0x5b0,
    uninit_merge_off spF 0x3c0 0x5b0 0x100 0x970 0x6b0
  ]
  exact Reaches.mono_pre
    (by dsimp only [spF, ptsToU8, ptsToU32, ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
    (hcont r2b10 sdErr w0 tail40 pa2 sa2 np' tp' rfl rfl rfl rfl rfl rfl hsimd_2b10 hw0 htl40
      (by omega) (by omega))

/-- Stage 2 (`+0x1660 -> +0x2b10`): composes `b07_stage2a_clone_head_ok` and
`b07_stage2b_clone_tail_and_try_ok` on `PromotedCloneShape sd`. -/
private theorem b07_stage2_clone_and_try_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    (PoolHeap : Nat → Nat → SepProp) {abortPre Frame : SepProp} {post : BitVec 64 → SepProp}
    {rb0 r1660 : MachineRegs} {rem paP1 saP1 : Nat} {o1 nextPtr : BitVec 64}
    {dqCt dqR dqL dqTape : Dfrac} {pm : PreKeySignalMessage}
    {innerAddrs : Option (List (BitVec 8))} {rName lName : List (BitVec 8)}
    {rDev lDev : BitVec 8} {tape : List (BitVec 8)} {sd : ProtoSessionData}
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmc_sym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hmdp : ctx ⊢ CodeAtomLoaded bug07MdpAtom pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hpool : SynOpkPoolFor PoolHeap onExit pl ctx m bug07ChainCloneId)
    (htry_dec : ∀ sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
      sd sm smAddrs msgType sessType sN sD rN rD tape pa sa,
      AbiCallOk onExit (pl.atomAddr bug07TryDecryptId) ctx
        (tryDecryptWithStateSpec m realCrypto.F realPqxdhPrims.K synOpkProtocolOps abortPre
          sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
          sd sm smAddrs msgType sessType sN sD rN rD tape pa sa))
    (ha : MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3264 ≤ rb0.sp.toNat)
    (hrem : 256 + tryDecryptStackNeed m synOpkProtocolOps + m.mallocStackNeed ≤ rem)
    (hshape : PromotedCloneShape sd) (hbnd_ss : SessionStructureCloneBounded sd)
    (hver_eq : (if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion) =
      pm.message.messageVersion.zeroExtend 32)
    (hsm_addrs : innerAddrs = pm.message.addresses)
    (htry_bnd : TryDecryptWithStateBounded realCrypto.F realPqxdhPrims.K
      synOpkProtocolOps sd pm.message rName lName tape)
    (htry_err : evalTryDecryptWithState realCrypto.F realPqxdhPrims.K synOpkProtocolOps
      sd pm.message .preKey rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) tape = .err)
    (hpa1 : amortizedSessionClonePhysCost sd - vecU8ClonePhysCost sd.localIdentityPublic +
      tryDecryptPhysCost synOpkProtocolOps pm.message.ciphertext.length ≤ paP1)
    (hsa1 : amortizedSessionCloneSlotsCost sd - vecU8CloneSlotsCost sd.localIdentityPublic +
      tryDecryptSlotsCost synOpkProtocolOps pm.message.ciphertext.length ≤ saP1)
    (hr_sp : r1660.sp = rb0.sp - 0xcc0#64) (hr_x19 : r1660.x19 = a.futPtr)
    (hr_x26 : r1660.x26 = (rb0.sp - 0xcc0#64) + 0x350#64) (hsimd1 : SimdV10To15Eq rb0 r1660)
    (hcont : ∀ (r2b10 : MachineRegs) (sdErr : ProtoSessionData) (w0 : BitVec 64)
        (tail40 : List (BitVec 8)) (pa2 sa2 : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)),
      r2b10.sp = rb0.sp - 0xcc0#64 → r2b10.x8 = w0 → r2b10.x19 = a.futPtr →
      r2b10.x25 = a.remoteAddrPtr → r2b10.x27 = (rb0.sp - 0xcc0#64) + 0x220#64 →
      r2b10.x28 = a.cxPtr → SimdV10To15Eq rb0 r2b10 →
      w0 ≠ resultOkNeg2Word ∧ w0 ≠ (-3#64 : BitVec 64) → tail40.length = 40 →
      paP1 - (amortizedSessionClonePhysCost sd - vecU8ClonePhysCost sd.localIdentityPublic) -
        tryDecryptPhysCost synOpkProtocolOps pm.message.ciphertext.length ≤ pa2 →
      saP1 - (amortizedSessionCloneSlotsCost sd - vecU8CloneSlotsCost sd.localIdentityPublic) -
        tryDecryptSlotsCost synOpkProtocolOps pm.message.ciphertext.length ≤ sa2 →
      let spF := rb0.sp - 0xcc0#64
      Reaches onExit (pl.atomAddr bug07MdpAtom.id + 0x2b10#64)
        (ctx ∗ regsOwn r2b10 ∗ StackBelow spF rem ∗
          MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
          RustVecVecU8Own m.Block (a.futPtr + 0xe0#64) .full [] ∗
          SessionStructureOwn m.Block (a.futPtr + 0xf8#64) .full sd ∗
          ptsToUninit a.futPtr 0x70 ∗
          ptsToUninit (a.futPtr + 0x250#64) 0x48 ∗
          ptsToU32 (a.futPtr + 0x298#64) .full 2#32 ∗
          ptsToUninit (a.futPtr + 0x29c#64) 0x24 ∗
          ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
          ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
          ptsToUninit spF 0x78 ∗
          ptsToU64 (spF + 0x78#64) .full (a.ctPtr + 0xc8#64) ∗
          ptsToUninit (spF + 0x80#64) 0x60 ∗
          ptsToU64 (spF + 0xe0#64) .full a.pollSretPtr ∗
          ptsToUninit (spF + 0xe8#64) 0x178 ∗
          ptsToU64 (spF + 0x260#64) .full w0 ∗
          ptsTo (spF + 0x268#64) .full tail40 ∗
          ((ptsToU64 (spF + 0x260#64) .full w0 ∗ ptsTo (spF + 0x268#64) .full tail40) -∗
            SignalProtocolErrorAnyOwn m.Block (spF + 0x260#64) .full) ∗
          ptsToUninit (spF + 0x290#64) 0xf0 ∗
          ptsToU64 (spF + 0x380#64) .full a.remoteAddrPtr ∗
          ptsToUninit (spF + 0x388#64) 4 ∗
          ptsToU8 (spF + 0x38c#64) .full 3#8 ∗
          ptsToUninit (spF + 0x38d#64) 3 ∗
          ptsToU64 (spF + 0x390#64) .full (spF + 0x38c#64) ∗
          ptsToU64 (spF + 0x398#64) .full a.ctPtr ∗
          ptsToU64 (spF + 0x3a0#64) .full (spF + 0x380#64) ∗
          ptsToU64 (spF + 0x3a8#64) .full 0#64 ∗
          ptsToU64 (spF + 0x3b0#64) .full 8#64 ∗
          ptsToU64 (spF + 0x3b8#64) .full 0#64 ∗
          ptsToUninit (spF + 0x3c0#64) 0x6b0 ∗
          SessionStructureOwn m.Block (spF + 0xa70#64) .full sdErr ∗
          ptsToUninit (spF + 0xbc8#64) 0x88 ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
          CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
          CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗
          m.Heap pa2 sa2 ∗ Frame) post) :
    let spF := rb0.sp - 0xcc0#64
    Reaches onExit (pl.atomAddr bug07MdpAtom.id + 0x1660#64)
      (ctx ∗ regsOwn r1660 ∗ StackBelow spF rem ∗
        MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        RustVecVecU8Own m.Block (a.futPtr + 0xe0#64) .full [] ∗
        SessionStructureOwn m.Block (a.futPtr + 0xf8#64) .full sd ∗
        ClonedVecParts m.Block o1 sd.localIdentityPublic ∗
        ptsToUninit a.futPtr 0x70 ∗
        ptsToUninit (a.futPtr + 0x250#64) 0x48 ∗
        ptsToU32 (a.futPtr + 0x298#64) .full 2#32 ∗
        ptsToUninit (a.futPtr + 0x29c#64) 0x24 ∗
        ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
        ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
        ptsToUninit spF 0x60 ∗
        ptsToU64 (spF + 0x60#64) .full (a.futPtr + 0xf8#64) ∗
        ptsToU64 (spF + 0x68#64) .full (a.futPtr + 0xe0#64) ∗
        ptsToU64 (spF + 0x70#64) .full a.remoteAddrPtr ∗
        ptsToU64 (spF + 0x78#64) .full (a.ctPtr + 0xc8#64) ∗
        ptsToUninit (spF + 0x80#64) 0x18 ∗
        ptsToU64 (spF + 0x98#64) .full a.localAddrPtr ∗
        ptsToU64 (spF + 0xa0#64) .full o1 ∗
        ptsToUninit (spF + 0xa8#64) 8 ∗
        ptsToU64 (spF + 0xb0#64) .full a.ctPtr ∗
        ptsToU32 (spF + 0xb8#64) .full (pm.message.messageVersion.zeroExtend 32) ∗
        ptsToUninit (spF + 0xbc#64) 4 ∗
        ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
        ptsToU64 (spF + 0xc8#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
        ptsToU32 (spF + 0xd0#64) .full sd.sessionVersion ∗
        ptsToUninit (spF + 0xd4#64) 12 ∗
        ptsToU64 (spF + 0xe0#64) .full a.pollSretPtr ∗
        ptsToUninit (spF + 0xe8#64) 0x298 ∗
        ptsToU64 (spF + 0x380#64) .full a.remoteAddrPtr ∗
        ptsToUninit (spF + 0x388#64) 4 ∗
        ptsToU8 (spF + 0x38c#64) .full 3#8 ∗
        ptsToUninit (spF + 0x38d#64) 3 ∗
        ptsToU64 (spF + 0x390#64) .full (spF + 0x38c#64) ∗
        ptsToU64 (spF + 0x398#64) .full a.ctPtr ∗
        ptsToU64 (spF + 0x3a0#64) .full (spF + 0x380#64) ∗
        ptsToU64 (spF + 0x3a8#64) .full 0#64 ∗
        ptsToU64 (spF + 0x3b0#64) .full 8#64 ∗
        ptsToU64 (spF + 0x3b8#64) .full 0#64 ∗
        ptsToUninit (spF + 0x3c0#64) 0x890 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
        CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
        CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗
        PoolHeap paP1 saP1 ∗ Frame) post := by
  intro spF
  rcases hshape with ⟨hne1, hne2, hne3, hne5, hne6, ⟨sc, hsc_eq⟩, ⟨rc, hrc_eq⟩,
    ⟨ppk, hppk_eq, hppk_ne⟩, ⟨pkp, hpkp_eq, hpkp_ne⟩⟩
  have h10 : sd.localIdentityPublic.length ≠ 0 := by simpa [List.length_eq_zero_iff] using hne1
  have h20 : sd.remoteIdentityPublic.length ≠ 0 := by simpa [List.length_eq_zero_iff] using hne2
  have h30 : sd.rootKey.length ≠ 0 := by simpa [List.length_eq_zero_iff] using hne3
  have h50 : sd.aliceBaseKey.length ≠ 0 := by simpa [List.length_eq_zero_iff] using hne5
  have h60 : sd.pqRatchetState.length ≠ 0 := by simpa [List.length_eq_zero_iff] using hne6
  have hppk0 : ppk.baseKey.length ≠ 0 := by simpa [List.length_eq_zero_iff] using hppk_ne
  have hpkp0 : pkp.ciphertext.length ≠ 0 := by simpa [List.length_eq_zero_iff] using hpkp_ne
  rcases hbnd_ss with ⟨_, h2m, h3m, hsc_b, _, hrc_b, hppk_b, hpkp_b, h5m, h6m⟩
  rw [hsc_eq] at hsc_b; rw [hrc_eq] at hrc_b
  rw [hppk_eq] at hppk_b; rw [hpkp_eq] at hpkp_b
  have hrc_b0 : ProtoChainCloneBounded rc := hrc_b rc (.head _)
  have hcost_p :
      mallocPhysCost sd.remoteIdentityPublic.length + mallocPhysCost sd.rootKey.length +
      amortizedProtoChainClonePhys sc + mallocPhysCost 104 + amortizedProtoChainClonePhys rc +
      mallocPhysCost ppk.baseKey.length + mallocPhysCost pkp.ciphertext.length +
      mallocPhysCost sd.aliceBaseKey.length + mallocPhysCost sd.pqRatchetState.length =
      amortizedSessionClonePhysCost sd - vecU8ClonePhysCost sd.localIdentityPublic := by
    unfold amortizedSessionClonePhysCost amortizedOptChainClonePhys amortizedVecChainClonePhys
      amortizedChainSliceClonePhys optPendingPreKeyClonePhysCost optPendingKyberClonePhysCost
      vecU8ClonePhysCost
    rw [hsc_eq, hrc_eq, hppk_eq, hpkp_eq]
    simp only [amortizedChainSliceClonePhys, h10, h20, h30, h50, h60, hppk0, hpkp0,
      Nat.one_ne_zero, ↓reduceIte, List.length_singleton, Nat.mul_one]; omega
  have hcost_s :
      mallocSlotsCost sd.remoteIdentityPublic.length + mallocSlotsCost sd.rootKey.length +
      amortizedProtoChainCloneSlots sc + mallocSlotsCost 104 + amortizedProtoChainCloneSlots rc +
      mallocSlotsCost ppk.baseKey.length + mallocSlotsCost pkp.ciphertext.length +
      mallocSlotsCost sd.aliceBaseKey.length + mallocSlotsCost sd.pqRatchetState.length =
      amortizedSessionCloneSlotsCost sd - vecU8CloneSlotsCost sd.localIdentityPublic := by
    unfold amortizedSessionCloneSlotsCost amortizedOptChainCloneSlots amortizedVecChainCloneSlots
      amortizedChainSliceCloneSlots optPendingPreKeyCloneSlotsCost optPendingKyberCloneSlotsCost
      vecU8CloneSlotsCost
    rw [hsc_eq, hrc_eq, hppk_eq, hpkp_eq]
    simp only [amortizedChainSliceCloneSlots, h10, h20, h30, h50, h60, hppk0, hpkp0,
      Nat.one_ne_zero, ↓reduceIte, List.length_singleton, Nat.mul_one]; omega
  -- Unpack `SessionStructureOwn` and split stack slots
  dsimp only [SessionStructureOwn]; sym_open_inv as ⟨hss344⟩
  rw [hsc_eq, hrc_eq, hppk_eq, hpkp_eq]; dsimp only [OptProtoChainOwn]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hsp0_sp := ptsToUninit_eq_segments (base := spF) [12, 4, 8, 8, 8, 4, 4, 8, 8, 8, 8, 8, 4, 4] (by decide)
  dsimp only [UninitSegments, listNatSum] at hsp0_sp
  simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at hsp0_sp
  have hsp3c0_sp := ptsToUninit_eq_segments (base := spF + 0x3c0#64)
    [104, 0x4e8, 32, 32, 32, 0x100, 344, 0x88] (by decide)
  dsimp only [UninitSegments, listNatSum] at hsp3c0_sp
  simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at hsp3c0_sp
  sep_rw [Entails.of_eq hsp0_sp, Entails.of_eq hsp3c0_sp,
    ← uninit_merge_off spF 0x80 8 16 0x88 0x18]
  refine Reaches.mono_pre (by sep_perm)
    (b07_stage2a_clone_head_ok m a PoolHeap (rb0 := rb0) (r1660 := r1660) (rem := rem)
      (paP1 := paP1) (saP1 := saP1) (sd := sd) (sc := sc) (rc := rc)
      hplR hno_ven hmc_sym hmc_code hmdp hrt hpool hsp0 hf_le ha.2.2.2.2.2.1 (by omega)
      h20 h30 h2m h3m hsc_b hrc_b0 (by omega) (by omega) hr_sp hr_x19 hr_x26 hsimd1
      fun r17e0 o2 o3 rcOut scBs hsp_1 h19_1 h23_1 h24_1 h25_1 hsimd_1 hrcNe hrcAl hrcBnd _ => ?_)
  refine Reaches.mono_pre (by sep_perm)
    (b07_stage2b_clone_tail_and_try_ok m a PoolHeap (rb0 := rb0) (r17e0 := r17e0) (rem := rem)
      (paP6 := paP1 - mallocPhysCost sd.remoteIdentityPublic.length -
        mallocPhysCost sd.rootKey.length - amortizedProtoChainClonePhys sc -
        mallocPhysCost 104 - amortizedProtoChainClonePhys rc)
      (saP6 := saP1 - mallocSlotsCost sd.remoteIdentityPublic.length -
        mallocSlotsCost sd.rootKey.length - amortizedProtoChainCloneSlots sc -
        mallocSlotsCost 104 - amortizedProtoChainCloneSlots rc)
      (o1 := o1) (o2 := o2) (o3 := o3) (rcOut := rcOut) (nextPtr := nextPtr) (scBs := scBs)
      (dqCt := dqCt) (dqR := dqR) (dqL := dqL) (dqTape := dqTape) (pm := pm)
      (innerAddrs := innerAddrs) (rName := rName) (lName := lName) (rDev := rDev) (lDev := lDev)
      (tape := tape) (sd := sd) (sc := sc) (rc := rc) (ppk := ppk) (pkp := pkp)
      hplR hno_ven hmc_sym hmc_code hmdp hrt hpool htry_dec ha hsp0 hf_le hrem
      hsc_eq hrc_eq hppk_eq hpkp_eq h50 h60 hppk0 hpkp0 hppk_b hpkp_b h5m h6m
      hrcNe hrcAl hrcBnd hver_eq hsm_addrs htry_bnd htry_err (by omega) (by omega)
      hsp_1 h19_1 h23_1 h24_1 h25_1 hsimd_1
      fun r2b10 sdErr w0 tail40 pa2 sa2 np' tp' hsp2 h8_2 h19_2 h25_2 h27_2 h28_2 hsimd2 hw0 htl40 hpa2 hsa2 => ?_)
  have hrepack_src_ss :
      (RustVecU8Own m.Block (a.futPtr + 0xf8#64) .full sd.localIdentityPublic ∗
        RustVecU8Own m.Block (a.futPtr + 0x110#64) .full sd.remoteIdentityPublic ∗
        RustVecU8Own m.Block (a.futPtr + 0x128#64) .full sd.rootKey ∗
        VecProtoChainOwn m.Block (a.futPtr + 0x140#64) .full [rc] ∗
        RustVecU8Own m.Block (a.futPtr + 0x158#64) .full sd.aliceBaseKey ∗
        RustVecU8Own m.Block (a.futPtr + 0x170#64) .full sd.pqRatchetState ∗
        ProtoChainOwn m.Block (a.futPtr + 0x188#64) .full sc ∗
        OptPendingPreKeyOwn m.Block (a.futPtr + 0x1f0#64) .full (some ppk) ∗
        OptPendingKyberOwn m.Block (a.futPtr + 0x220#64) .full (some pkp) ∗
        ptsToU32 (a.futPtr + 0x240#64) .full sd.sessionVersion ∗
        ptsToU32 (a.futPtr + 0x244#64) .full sd.previousCounter ∗
        ptsToU32 (a.futPtr + 0x248#64) .full sd.remoteRegistrationId ∗
        ptsToU32 (a.futPtr + 0x24c#64) .full sd.localRegistrationId) ⊢
      SessionStructureOwn m.Block (a.futPtr + 0xf8#64) .full sd := by
    unfold SessionStructureOwn; rw [hsc_eq, hrc_eq, hppk_eq, hpkp_eq, pure_eq_emp hss344, emp_sepConj]
    dsimp only [OptProtoChainOwn]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  refine reaches_apply_sub hrepack_src_ss (by sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by sep_perm)
    (hcont r2b10 sdErr w0 tail40 pa2 sa2 np' tp' hsp2 h8_2 h19_2 h25_2 h27_2 h28_2 hsimd2 hw0 htl40
      (by omega) (by omega))

/-! ## 4. Stage 3 (`+0x2b10 -> ret`): Error Handling, `.unwrap_or_default()`, `save_identity`, `store_session`, & Epilogue -/

/-- Own-state predicate for the `errs : Vec<SignalProtocolError>` slot at `spF + 0x3a8..0x3c0`. -/
private def B07ErrsVecOwn (block : BitVec 64 → Nat → SepProp) (spF : BitVec 64)
    (hasErr : Bool) : SepProp :=
  if hasErr then
    ∃ₛ (cap : Nat) (bufPtr : BitVec 64),
      ⌜1 ≤ cap ∧ cap < 2 ^ 63 ∧ 48 * cap < 2 ^ 63 ∧
        bufPtr ≠ 0#64 ∧ bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + 48 * cap ≤ 2 ^ 64⌝ ∗
      ptsToU64 (spF + 0x3a8#64) .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (spF + 0x3b0#64) .full bufPtr ∗
      ptsToU64 (spF + 0x3b8#64) .full 1#64 ∗
      SignalProtocolErrorAnyOwn block bufPtr .full ∗
      ptsToUninit (bufPtr + 48#64) (48 * cap - 48) ∗
      block bufPtr (48 * cap)
  else
    ptsToU64 (spF + 0x3a8#64) .full 0#64 ∗
    ptsToU64 (spF + 0x3b0#64) .full 8#64 ∗
    ptsToU64 (spF + 0x3b8#64) .full 0#64

set_option maxHeartbeats 1200000 in
/-- Join point `+0x32a0 -> ret` for both `hasErr = false` (`DuplicatedMessage`) and `hasErr = true`
(`InvalidMessage`), dropping cloned `SessionStructure` + `errs` + error at `spF + 0x260`,
writing empty `Vec<u8>` (`.unwrap_or_default()`), running `save_identity` and `store_session`,
dropping the loaded session record, and returning `Poll::Ready(Ok([]))`. -/
private theorem b07_join_32a0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    {abortPre Frame Out : SepProp}
    (sdeps : CliExtStoresSpqr onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps cliStoresSpqrOps abortPre)
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmdp : ctx ⊢ CodeAtomLoaded bug07MdpAtom pl) (hm : ctx ⊢ m.Ctx)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl)
    (hdrop_ss : ∀ ptr sd pa sa,
      AbiCallOk onExit (pl.atomAddr bug07DropSsId) ctx
        (dropGlueSessionStructureSpec m.Heap m.Block ptr sd pa sa m.freeStackNeed))
    (hdrop_spe : ∀ ptr pa sa,
      AbiCallOk onExit (pl.atomAddr bug07DropSpeId) ctx
        (dropGlueSpeAnySpec m.Heap m.Block ptr pa sa m.freeStackNeed))
    {rb0 r32 : MachineRegs} {rem pa sa : Nat} {hasErr : Bool}
    {dqCt dqR dqFs : Dfrac} {entries : FsPath → Option FsEntry}
    {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))}
    {rName : List (BitVec 8)} {rDev : BitVec 8}
    {chIdPeers chSess : DirChanges} {sd sdErr : ProtoSessionData} {serBs : List (BitVec 8)}
    (ha : MdpArgsValid a) (hid80 : a.identityStorePtr.toNat + 80 ≤ 2 ^ 64)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3264 ≤ rb0.sp.toNat)
    (hrem : 256 + cliStoresSpqrOps.pollStack + m.mallocStackNeed + m.freeStackNeed ≤ rem)
    (hrn : rName.length ≤ 8180)
    (hch_peers : chIdPeers.length ≤ 64) (hv_peers : DirValidRead entries identitiesDirBytes chIdPeers rName)
    (hpeer : evalPeerIdentity entries chIdPeers rName = some (some pm.identityKey))
    (hch_sess : chSess.length ≤ 64)
    (hser_bnd : cliStoresSpqrOps.sessSerBounded [] (some sd))
    (hser_ok : cliStoresSpqrOps.sessEnc [] (some sd) = some serBs)
    (hpa : mallocPhysCost 32 + cliStoresSpqrOps.pollPhys +
      mallocPhysCost 32 + cliStoresSpqrOps.sessPollPhys ≤ pa)
    (hsa : mallocSlotsCost 32 + cliStoresSpqrOps.pollSlots +
      mallocSlotsCost 32 + cliStoresSpqrOps.sessPollSlots ≤ sa)
    (hr_sp : r32.sp = rb0.sp - 0xcc0#64) (hr_x19 : r32.x19 = a.futPtr)
    (hr_x23_ne : r32.x23 ≠ resultOkNeg2Word)
    (hr_x25 : r32.x25 = a.remoteAddrPtr)
    (hr_x26 : r32.x26 = (rb0.sp - 0xcc0#64) + 0x350#64)
    (hr_x27 : r32.x27 = (rb0.sp - 0xcc0#64) + 0x220#64)
    (hr_x28 : r32.x28 = a.cxPtr) (hsimd : SimdV10To15Eq rb0 r32)
    (hout : ∀ paFin saFin,
      pa - (mallocPhysCost 32 + cliStoresSpqrOps.pollPhys +
        mallocPhysCost 32 + cliStoresSpqrOps.sessPollPhys) ≤ paFin →
      sa - (mallocSlotsCost 32 + cliStoresSpqrOps.pollSlots +
        mallocSlotsCost 32 + cliStoresSpqrOps.sessPollSlots) ≤ saFin →
      (PollReadyVecResultOwn m.Block a.pollSretPtr (some []) ∗
        ptsToUninit a.futPtr 0x2c0 ∗ ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
        ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
        DirOwn m.Block (a.identityStorePtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full
          (dirUpsert chIdPeers rName pm.identityKey.publicKey.serialize) ∗
        DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full
          (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗
        fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap paFin saFin ∗ Frame) ⊢ Out) :
    let spF := rb0.sp - 0xcc0#64
    Reaches onExit (pl.atomAddr bug07MdpAtom.id + 0x32a0#64)
      (ctx ∗ regsOwn r32 ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
        MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        RustVecVecU8Own m.Block (a.futPtr + 0xe0#64) .full [] ∗
        SessionStructureOwn m.Block (a.futPtr + 0xf8#64) .full sd ∗
        ptsToUninit a.futPtr 0x70 ∗
        ptsToUninit (a.futPtr + 0x250#64) 0x48 ∗
        ptsToU32 (a.futPtr + 0x298#64) .full 2#32 ∗
        ptsToUninit (a.futPtr + 0x29c#64) 0x24 ∗
        ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
        ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
        ptsToUninit spF 0x78 ∗
        ptsToU64 (spF + 0x78#64) .full (a.ctPtr + 0xc8#64) ∗
        ptsToUninit (spF + 0x80#64) 0x60 ∗
        ptsToU64 (spF + 0xe0#64) .full a.pollSretPtr ∗
        ptsToUninit (spF + 0xe8#64) 0x178 ∗
        SignalProtocolErrorAnyOwn m.Block (spF + 0x260#64) .full ∗
        ptsToUninit (spF + 0x290#64) 0x118 ∗
        B07ErrsVecOwn m.Block spF hasErr ∗
        ptsToUninit (spF + 0x3c0#64) 0x6b0 ∗
        SessionStructureOwn m.Block (spF + 0xa70#64) .full sdErr ∗
        ptsToUninit (spF + 0xbc8#64) 0x88 ∗
        MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
        DirOwn m.Block (a.identityStorePtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa sa ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 3264) ∗ Out) := by
  intro spF
  have ha_valid := ha
  rcases ha with ⟨hsret_ne, hsret_al, hsret_48, _, _, hfut_bnd, _, _, _, _, _, hct_248,
    hrm_ne, hrm_al, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hsp_lt : spF.toNat + 0xc50 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have h3c0_al : (spF + 0x3c0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h3c0_48 : (spF + 0x3c0#64).toNat + 48 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hdealloc_ok : ∀ ptr req pa' sa',
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (LibsignalBinary.Proofs.Cli.RatchetDrop1.freeBlockNoRefundSpec
          m.Heap m.Block ptr req pa' sa' m.freeStackNeed) :=
    fun ptr req pa' sa' => dealloc_no_refund_in_rt_ctx m ptr req pa' sa' hplR sdeps.runtimeCtx hm
  -- Unpack `CliAddressOwn` and `PreKeySignalMessageOwn` for `save_identity`
  dsimp only [CliAddressOwn, PreKeySignalMessageOwn]
  sym_open_inv as ⟨pad7Pm, pad7R, _, hpad7Pm, hrm32, hl7R⟩
  have hrepack_addr : (RustVecU8Own m.Block a.remoteAddrPtr dqR rName ∗
      ptsToU8 (a.remoteAddrPtr + 24#64) dqR rDev ∗ ptsTo (a.remoteAddrPtr + 25#64) dqR pad7R) ⊢
      CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev := by
    unfold CliAddressOwn; refine Entails.trans ?_ (sepExists_intro _ pad7R)
    rw [pure_eq_emp ⟨hrm32, hl7R⟩, emp_sepConj]; exact Entails.rfl
  have hrepack_pm :
      (SignalMessageOwn m.Block a.ctPtr dqCt pm.message innerAddrs ∗
        LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptPreKeyIdAt (a.ctPtr + 0x78#64) dqCt pm.preKeyId ∗
        LibsignalBinary.Proofs.Protocol.DefsLayout.RustBoxSliceOwn m.Block (a.ctPtr + 0x80#64) dqCt pm.serialized ∗
        LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptKyberPayloadOwn m.Block (a.ctPtr + 0x90#64) dqCt pm.kyberPayload ∗
        PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗
        IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey ∗
        ptsToU32 (a.ctPtr + 0xe8#64) dqCt pm.registrationId ∗
        ptsToU32 (a.ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗
        ptsToU8 (a.ctPtr + 0xf0#64) dqCt pm.messageVersion ∗
        ptsTo (a.ctPtr + 0xf1#64) dqCt pad7Pm) ⊢
      PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs := by
    unfold PreKeySignalMessageOwn; refine Entails.trans ?_ (sepExists_intro _ pad7Pm)
    rw [pure_eq_emp ⟨hct_248, hpad7Pm⟩, emp_sepConj]; exact Entails.rfl
  have href_in : (RustVecU8Own m.Block a.remoteAddrPtr dqR rName ∗
      ptsToU8 (a.remoteAddrPtr + 24#64) dqR rDev) ⊢
      CliAddressRef m.Block a.remoteAddrPtr dqR rName rDev := by
    unfold CliAddressRef; rw [pure_eq_emp hrm32, emp_sepConj]; exact Entails.rfl
  -- Prepare `a.futPtr + 0x250..0x298`, `0x2c1..0x7d8`, `spF + 0x290..0x3a8`, `0x3c0..0xa70`
  dsimp only [MdpArgsBlock]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hp_98 := ptsToU64_pair_eq (a.futPtr + 0x98#64) a.identityStorePtr (pl.atomAddr identityStoreVtAtom.id)
  have hp_88 := ptsToU64_pair_eq (a.futPtr + 0x88#64) a.sessionStorePtr (pl.atomAddr sessionStoreVtAtom.id)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp_98 hp_88
  sep_rw [hp_98,
    ← uninit_merge_off a.futPtr 0x250 0x30 24 0x280 0x48,
    ← uninit_merge_off a.futPtr 0x280 8 16 0x288 24,
    ← uninit_merge_off a.futPtr 0x288 8 8 0x290 16,
    ← uninit_merge_off a.futPtr 0x2c1 7 0x510 0x2c8 0x517,
    ← uninit_merge_off a.futPtr 0x2c8 8 0x508 0x2d0 0x510,
    ← uninit_merge_off a.futPtr 0x2d0 8 0x500 0x2d8 0x508,
    ← uninit_merge_off spF 0x290 32 0xf8 0x2b0 0x118,
    ← uninit_merge_off spF 0x2b0 4 0xf4 0x2b4 0xf8,
    ← uninit_merge_off spF 0x3c0 48 0x680 0x3f0 0x6b0]
  -- 1. `b07Win32a0Atom` (`+0x32a0..+0x33c4 -> +0x3430`)
  refine reaches_pers_extract (vt_save_id_of hvt) (hk := ?_)
  refine reaches_with_fut_vt sdeps.vt_save_identity (hk := ?_); dsimp only
  refine reaches_with_sub bug07MdpAtom b07Win32a0Atom 0x32a0 0 hmdp hno_ven b07Win32a0Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub32a0 hven32a0 => ?_
  have _ := hsub32a0
  have _ := hven32a0 b07Win32a0Atom.id 0x4; have _ := hven32a0 b07Win32a0Atom.id 0x1c
  have _ := hven32a0 b07Win32a0Atom.id 0x44; have _ := hven32a0 b07Win32a0Atom.id 0x7c
  have _ := hven32a0 b07Win32a0Atom.id 0x10c
  rw [regs_eq_of_fields r32
    { r32 with sp := spF, x19 := a.futPtr, x25 := a.remoteAddrPtr,
               x26 := spF + 0x350#64, x27 := spF + 0x220#64, x28 := a.cxPtr }
    (hsp := hr_sp) (h19 := hr_x19) (h25 := hr_x25) (h26 := hr_x26) (h27 := hr_x27) (h28 := hr_x28)]
  sym_steps 1
  have hdss_st : (256 + m.freeStackNeed : Nat) ≤ rem := by omega
  sym_call (liftSubAtomOk bug07MdpAtom.id b07Win32a0Atom 0x32a0
    (hdrop_ss (spF + 0xa70#64) sdErr pa sa))
  have hcsDss1 := ‹CalleeSavedPreserved _ _›
  have hsimdDss1 : SimdV10To15Eq rb0 r32 := hsimd
  -- Common continuation at `+0x48` (`0x32e8`) after dropping `errs` vec
  have hcont_32e8 : ∀ rE : MachineRegs,
      rE.sp = spF → rE.x19 = a.futPtr → rE.x23 = r32.x23 → rE.x25 = a.remoteAddrPtr →
      rE.x26 = spF + 0x350#64 → rE.x27 = spF + 0x220#64 → rE.x28 = a.cxPtr →
      SimdV10To15Eq rb0 rE →
      Reaches onExit ((shiftAtomPl pl bug07MdpAtom.id b07Win32a0Atom.id 0x32a0).atomAddr b07Win32a0Atom.id + 0x48#64)
        ((CodeAtomLoaded b07Win32a0Atom (shiftAtomPl pl bug07MdpAtom.id b07Win32a0Atom.id 0x32a0) ∗ ctx) ∗
          regsOwn rE ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
          ptsToU64 (pl.atomAddr identityStoreVtAtom.id + 40#64) .discarded (pl.symAddr saveIdentitySym) ∗
          ptsToU64 (pl.atomAddr saveIdentityFutVtAtom.id) .discarded
            (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id) ∗
          ptsToU64 (pl.atomAddr saveIdentityFutVtAtom.id + 8#64) .discarded 32#64 ∗
          ptsToU64 (pl.atomAddr saveIdentityFutVtAtom.id + 16#64) .discarded 8#64 ∗
          ptsToU64 (pl.atomAddr saveIdentityFutVtAtom.id + 24#64) .discarded
            (pl.atomAddr LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.saveIdentityPollAtom.id) ∗
          ptsToU64 (a.futPtr + 0x70#64) .full a.ctPtr ∗
          ptsToU64 (a.futPtr + 0x78#64) .full a.remoteAddrPtr ∗
          ptsToU64 (a.futPtr + 0x80#64) .full a.localAddrPtr ∗
          ptsToU64 (a.futPtr + 0x88#64) .full a.sessionStorePtr ∗
          ptsToU64 (a.futPtr + 0x90#64) .full (pl.atomAddr sessionStoreVtAtom.id) ∗
          ptsTo (a.futPtr + 0x98#64) .full
            (leBytes64 a.identityStorePtr ++ leBytes64 (pl.atomAddr identityStoreVtAtom.id)) ∗
          ptsToU64 (a.futPtr + 0xa8#64) .full a.preKeyStorePtr ∗
          ptsToU64 (a.futPtr + 0xb0#64) .full (pl.atomAddr preKeyStoreVtAtom.id) ∗
          ptsToU64 (a.futPtr + 0xb8#64) .full a.signedPreKeyStorePtr ∗
          ptsToU64 (a.futPtr + 0xc0#64) .full (pl.atomAddr signedPreKeyStoreVtAtom.id) ∗
          ptsToU64 (a.futPtr + 0xc8#64) .full a.kyberPreKeyStorePtr ∗
          ptsToU64 (a.futPtr + 0xd0#64) .full (pl.atomAddr kyberPreKeyStoreVtAtom.id) ∗
          ptsToU64 (a.futPtr + 0xd8#64) .full a.csprngPtr ∗
          RustVecVecU8Own m.Block (a.futPtr + 0xe0#64) .full [] ∗
          SessionStructureOwn m.Block (a.futPtr + 0xf8#64) .full sd ∗
          ptsToUninit a.futPtr 0x70 ∗ ptsToUninit (a.futPtr + 0x250#64) 0x30 ∗
          ptsToUninit (a.futPtr + 0x280#64) 8 ∗ ptsToUninit (a.futPtr + 0x288#64) 8 ∗
          ptsToUninit (a.futPtr + 0x290#64) 8 ∗
          ptsToU32 (a.futPtr + 0x298#64) .full 2#32 ∗ ptsToUninit (a.futPtr + 0x29c#64) 0x24 ∗
          ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗
          ptsToUninit (a.futPtr + 0x2c8#64) 8 ∗ ptsToUninit (a.futPtr + 0x2d0#64) 8 ∗
          ptsToUninit (a.futPtr + 0x2d8#64) 0x500 ∗
          ptsToUninit spF 0x78 ∗ ptsToU64 (spF + 0x78#64) .full (a.ctPtr + 0xc8#64) ∗
          ptsToUninit (spF + 0x80#64) 0x60 ∗ ptsToU64 (spF + 0xe0#64) .full a.pollSretPtr ∗
          ptsToUninit (spF + 0xe8#64) 0x178 ∗
          SignalProtocolErrorAnyOwn m.Block (spF + 0x260#64) .full ∗
          ptsToUninit (spF + 0x290#64) 32 ∗ ptsToUninit (spF + 0x2b0#64) 4 ∗
          ptsToUninit (spF + 0x2b4#64) 0xf4 ∗ ptsToUninit (spF + 0x3a8#64) 24 ∗
          ptsToUninit (spF + 0x3c0#64) 48 ∗ ptsToUninit (spF + 0x3f0#64) 0x680 ∗
          ptsToUninit (spF + 0xa70#64) 344 ∗ ptsToUninit (spF + 0xbc8#64) 0x88 ∗
          MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
          SignalMessageOwn m.Block a.ctPtr dqCt pm.message innerAddrs ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptPreKeyIdAt (a.ctPtr + 0x78#64) dqCt pm.preKeyId ∗
          LibsignalBinary.Proofs.Protocol.DefsLayout.RustBoxSliceOwn m.Block (a.ctPtr + 0x80#64) dqCt pm.serialized ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptKyberPayloadOwn m.Block (a.ctPtr + 0x90#64) dqCt pm.kyberPayload ∗
          PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗
          IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey ∗
          ptsToU32 (a.ctPtr + 0xe8#64) dqCt pm.registrationId ∗
          ptsToU32 (a.ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗
          ptsToU8 (a.ctPtr + 0xf0#64) dqCt pm.messageVersion ∗
          ptsTo (a.ctPtr + 0xf1#64) dqCt pad7Pm ∗
          RustVecU8Own m.Block a.remoteAddrPtr dqR rName ∗
          ptsToU8 (a.remoteAddrPtr + 24#64) dqR rDev ∗
          ptsTo (a.remoteAddrPtr + 25#64) dqR pad7R ∗
          DirOwn m.Block (a.identityStorePtr + 40#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
          DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
          fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa sa ∗ Frame)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 3264) ∗ Out) := by
    intro rE hE_sp hE_19 hE_23 hE_25 hE_26 hE_27 hE_28 hsimdE
    rw [regs_eq_of_fields rE
      { rE with sp := spF, x19 := a.futPtr, x23 := r32.x23, x25 := a.remoteAddrPtr,
                x26 := spF + 0x350#64, x27 := spF + 0x220#64, x28 := a.cxPtr }
      (hsp := hE_sp) (h19 := hE_19) (h23 := hE_23) (h25 := hE_25)
      (h26 := hE_26) (h27 := hE_27) (h28 := hE_28)]
    sym_steps 2; sym_branch hbr_neg2; swap
    · exact False.elim (neg2_add2_ne_zero hr_x23_ne (by simpa using hbr_neg2))
    -- `.unwrap_or_default()`: store `(0, 1, 0)` at `a.futPtr + 0x280..0x298` and drop `SPE` at `spF + 0x260`
    sym_steps 5
    have hdspe_st : (32 + m.freeStackNeed : Nat) ≤ rem := by omega
    sym_call (liftSubAtomOk bug07MdpAtom.id b07Win32a0Atom 0x32a0
      (hdrop_spe (spF + 0x260#64) pa sa))
    have hcsDspe0 := ‹CalleeSavedPreserved _ _›
    -- Call `save_identity` + poll + drop
    sym_steps 4; sym_step; sym_bind_regs rCallS
    have hsimdCS : SimdV10To15Eq rb0 rCallS := simd_after_call hsimdE hcsDspe0
    refine reaches_blr_call (rb := rCallS) (cap := rem)
      (nextPc := (shiftAtomPl pl bug07MdpAtom.id b07Win32a0Atom.id 0x32a0).atomAddr b07Win32a0Atom.id + 0x94#64)
      (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
        (sdeps.save_identity_ok a.identityStorePtr a.remoteAddrPtr (a.ctPtr + 0xc8#64) pa sa))
      hspF_al rfl (by dsimp [saveIdentitySpec, boxed32Ptr3TraitSpec]; omega)
      (by dsimp only [saveIdentitySpec, boxed32Ptr3TraitSpec]
          rw [pure_eq_emp ⟨rfl, rfl, rfl, by omega, by omega⟩, emp_sepConj]; sep_frame; try exact Entails.rfl)
      fun rS1 hcsS1 => ?_
    dsimp only [saveIdentitySpec, boxed32Ptr3TraitSpec]; sym_open_inv as ⟨hvt_s1⟩
    have hsimdS1 : SimdV10To15Eq rb0 rS1 := simdV10To15Eq_step hsimdCS hcsS1
    rw [regs_eq_of_fields rS1
      { rS1 with sp := spF, x1 := pl.atomAddr saveIdentityFutVtAtom.id, x19 := a.futPtr,
                 x25 := a.remoteAddrPtr, x26 := spF + 0x350#64, x27 := spF + 0x220#64, x28 := a.cxPtr }
      (hsp := hcsS1.sp_eq) (h1 := hvt_s1) (h19 := hcsS1.x19_eq) (h25 := hcsS1.x25_eq)
      (h26 := hcsS1.x26_eq) (h27 := hcsS1.x27_eq) (h28 := hcsS1.x28_eq)]
    sym_steps 5; sym_step; sym_bind_regs rPollS
    refine reaches_apply_sub href_in (by sep_frame; exact Entails.rfl) ?_
    refine reaches_blr_call (rb := rPollS) (cap := rem)
      (nextPc := (shiftAtomPl pl bug07MdpAtom.id b07Win32a0Atom.id 0x32a0).atomAddr b07Win32a0Atom.id + 0xac#64)
      (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
        (sdeps.poll_save_identity_ok (spF + 0x3c0#64) rS1.x0 a.identityStorePtr a.remoteAddrPtr
          (a.ctPtr + 0xc8#64) dqR dqCt dqFs entries chIdPeers rName rDev pm.identityKey
          (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32)))
      hspF_al rfl (by dsimp [saveIdentityPollSpec]; omega)
      (by dsimp only [saveIdentityPollSpec]
          rw [pure_eq_emp ⟨rfl, rfl, h3c0_al, h3c0_48, hid80, hrn, hch_peers, hv_peers, by omega, by omega⟩, emp_sepConj]
          sep_frame; try exact Entails.rfl)
      fun rS2 hcsS2 => ?_
    dsimp only [saveIdentityPollSpec, CliAddressRef]; sym_open_inv as ⟨paS, saS, hpaS, hsaS, _⟩
    have hsimdS2 : SimdV10To15Eq rb0 rS2 := simdV10To15Eq_step hsimdS1 hcsS2
    refine reaches_bupd_sub (boxedFut32Ptr3_to_raw m.Block rS1.x0 a.identityStorePtr a.remoteAddrPtr
      (a.ctPtr + 0xc8#64) 1#8) (by sep_frame; exact Entails.rfl) ?_
    dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨hsf_ne, _, _⟩
    rw [hpeer]
    dsimp only [PollReadyBoolResultOwn]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
    sym_open_inv as ⟨t39S, _, ht39S⟩
    have hjoinS := b07_join_bool_tail40 (spF + 0x3c0#64) false t39S ht39S
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd] at hjoinS
    sep_rw [Entails.of_eq hjoinS]
    let bs40S : List (BitVec 8) := 0#8 :: t39S
    have hbs40S : bs40S.length = 40 := by simp [bs40S, ht39S]
    have h40S_sp := b07_split_tail40_4_16_16_4 (spF + 0x3c8#64) hbs40S
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h40S_sp
    sep_rw [Entails.of_eq h40S_sp]
    rw [regs_eq_of_fields rS2
      { rS2 with sp := spF, x19 := a.futPtr, x25 := a.remoteAddrPtr,
                 x26 := spF + 0x350#64, x27 := spF + 0x220#64, x28 := a.cxPtr }
      (hsp := hcsS2.sp_eq) (h19 := hcsS2.x19_eq) (h25 := hcsS2.x25_eq)
      (h26 := hcsS2.x26_eq) (h27 := hcsS2.x27_eq) (h28 := hcsS2.x28_eq)]
    sym_steps 12; sym_bind_regs rPreDS
    have hsimdPDS : SimdV10To15Eq rb0 rPreDS := simdV10To15Eq_upd hsimdS2
    have hjoinDS : ∀ rDS : MachineRegs, CalleeSavedPreserved rPreDS rDS →
        Reaches onExit ((shiftAtomPl pl bug07MdpAtom.id b07Win32a0Atom.id 0x32a0).atomAddr b07Win32a0Atom.id + 0xfc#64)
          ((CodeAtomLoaded b07Win32a0Atom (shiftAtomPl pl bug07MdpAtom.id b07Win32a0Atom.id 0x32a0) ∗ ctx) ∗
            regsOwn rDS ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
            ptsToU64 (pl.atomAddr saveIdentityFutVtAtom.id) .discarded
              (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id) ∗
            ptsToU64 (pl.atomAddr saveIdentityFutVtAtom.id + 8#64) .discarded 32#64 ∗
            ptsToU64 (pl.atomAddr saveIdentityFutVtAtom.id + 16#64) .discarded 8#64 ∗
            ptsToU64 (pl.atomAddr saveIdentityFutVtAtom.id + 24#64) .discarded
              (pl.atomAddr LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.saveIdentityPollAtom.id) ∗
            ptsToUninit rS1.x0 32 ∗ m.Block rS1.x0 32 ∗ m.Heap paS saS ∗
            ptsToU64 (a.futPtr + 0x2c8#64) .full rS1.x0 ∗
            ptsToU64 (a.futPtr + 0x2d0#64) .full (pl.atomAddr saveIdentityFutVtAtom.id) ∗
            ptsToU64 (a.futPtr + 0x70#64) .full a.ctPtr ∗
            ptsToU64 (a.futPtr + 0x78#64) .full a.remoteAddrPtr ∗
            ptsToU64 (a.futPtr + 0x80#64) .full a.localAddrPtr ∗
            ptsToU64 (a.futPtr + 0x88#64) .full a.sessionStorePtr ∗
            ptsToU64 (a.futPtr + 0x90#64) .full (pl.atomAddr sessionStoreVtAtom.id) ∗
            ptsTo (a.futPtr + 0x98#64) .full
              (leBytes64 a.identityStorePtr ++ leBytes64 (pl.atomAddr identityStoreVtAtom.id)) ∗
            ptsToU64 (a.futPtr + 0xa8#64) .full a.preKeyStorePtr ∗
            ptsToU64 (a.futPtr + 0xb0#64) .full (pl.atomAddr preKeyStoreVtAtom.id) ∗
            ptsToU64 (a.futPtr + 0xb8#64) .full a.signedPreKeyStorePtr ∗
            ptsToU64 (a.futPtr + 0xc0#64) .full (pl.atomAddr signedPreKeyStoreVtAtom.id) ∗
            ptsToU64 (a.futPtr + 0xc8#64) .full a.kyberPreKeyStorePtr ∗
            ptsToU64 (a.futPtr + 0xd0#64) .full (pl.atomAddr kyberPreKeyStoreVtAtom.id) ∗
            ptsToU64 (a.futPtr + 0xd8#64) .full a.csprngPtr ∗
            RustVecVecU8Own m.Block (a.futPtr + 0xe0#64) .full [] ∗
            SessionStructureOwn m.Block (a.futPtr + 0xf8#64) .full sd ∗
            ptsToUninit a.futPtr 0x70 ∗ ptsToUninit (a.futPtr + 0x250#64) 0x30 ∗
            ptsToU64 (a.futPtr + 0x280#64) .full 0#64 ∗
            ptsToU64 (a.futPtr + 0x288#64) .full 1#64 ∗
            ptsToU64 (a.futPtr + 0x290#64) .full 0#64 ∗
            ptsToU32 (a.futPtr + 0x298#64) .full 2#32 ∗ ptsToUninit (a.futPtr + 0x29c#64) 0x24 ∗
            ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗
            ptsToUninit (a.futPtr + 0x2d8#64) 0x500 ∗
            ptsToUninit spF 0x78 ∗ ptsToU64 (spF + 0x78#64) .full (a.ctPtr + 0xc8#64) ∗
            ptsToUninit (spF + 0x80#64) 0x60 ∗ ptsToU64 (spF + 0xe0#64) .full a.pollSretPtr ∗
            ptsToUninit (spF + 0xe8#64) 0x178 ∗ ptsToUninit (spF + 0x260#64) 48 ∗
            ptsTo (spF + 0x290#64) .full
              (leBytes128 (word128OfBytesLE (bs40S.drop 4) 0) ++
                leBytes128 (word128OfBytesLE (bs40S.drop 20) 0)) ∗
            ptsToU32 (spF + 0x2b0#64) .full (word32OfBytesLE (bs40S.drop 36) 0) ∗
            ptsToUninit (spF + 0x2b4#64) 0xf4 ∗ ptsToUninit (spF + 0x3a8#64) 24 ∗
            ptsToU64 (spF + 0x3c0#64) .full resultOkNeg2Word ∗
            ptsToU32 (spF + 0x3c8#64) .full (word32OfBytesLE bs40S 0) ∗
            ptsToU128 (spF + 0x3cc#64) .full (word128OfBytesLE (bs40S.drop 4) 0) ∗
            ptsToU128 (spF + 0x3dc#64) .full (word128OfBytesLE (bs40S.drop 20) 0) ∗
            ptsToU32 (spF + 0x3ec#64) .full (word32OfBytesLE (bs40S.drop 36) 0) ∗
            ptsToUninit (spF + 0x3f0#64) 0x680 ∗
            ptsToUninit (spF + 0xa70#64) 344 ∗ ptsToUninit (spF + 0xbc8#64) 0x88 ∗
            MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
            SignalMessageOwn m.Block a.ctPtr dqCt pm.message innerAddrs ∗
            LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptPreKeyIdAt (a.ctPtr + 0x78#64) dqCt pm.preKeyId ∗
            LibsignalBinary.Proofs.Protocol.DefsLayout.RustBoxSliceOwn m.Block (a.ctPtr + 0x80#64) dqCt pm.serialized ∗
            LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptKyberPayloadOwn m.Block (a.ctPtr + 0x90#64) dqCt pm.kyberPayload ∗
            PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗
            IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey ∗
            ptsToU32 (a.ctPtr + 0xe8#64) dqCt pm.registrationId ∗
            ptsToU32 (a.ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗
            ptsToU8 (a.ctPtr + 0xf0#64) dqCt pm.messageVersion ∗
            ptsTo (a.ctPtr + 0xf1#64) dqCt pad7Pm ∗
            RustVecU8Own m.Block a.remoteAddrPtr dqR rName ∗
            ptsToU8 (a.remoteAddrPtr + 24#64) dqR rDev ∗
            ptsTo (a.remoteAddrPtr + 25#64) dqR pad7R ∗
            DirOwn m.Block (a.identityStorePtr + 40#64)
              (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full
              (dirUpsert chIdPeers rName pm.identityKey.publicKey.serialize) ∗
            DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
            fdCredit 1 ∗ fsEntries dqFs entries ∗ Frame)
          (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
            ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 3264) ∗ Out) := by
      intro rDS hcsDS
      have hsimdDS : SimdV10To15Eq rb0 rDS := simdV10To15Eq_step hsimdPDS hcsDS
      rw [regs_eq_of_fields rDS
        { rDS with sp := spF, x19 := a.futPtr, x21 := rS1.x0, x22 := resultOkNeg2Word,
                   x24 := pl.atomAddr saveIdentityFutVtAtom.id, x25 := a.remoteAddrPtr,
                   x26 := spF + 0x350#64, x27 := spF + 0x220#64, x28 := a.cxPtr }
        (hsp := hcsDS.sp_eq) (h19 := hcsDS.x19_eq) (h21 := hcsDS.x21_eq) (h22 := hcsDS.x22_eq)
        (h24 := hcsDS.x24_eq) (h25 := hcsDS.x25_eq) (h26 := hcsDS.x26_eq)
        (h27 := hcsDS.x27_eq) (h28 := hcsDS.x28_eq)]
      have hfree_rem : m.freeStackNeed ≤ rem := by omega
      sym_steps 4
      sym_call (liftSubSymOk bug07MdpAtom.id b07Win32a0Atom 0x32a0 (hdealloc_ok rS1.x0 32 paS saS))
      have hcsDeS := ‹CalleeSavedPreserved _ _›
      sym_steps 5; sym_bind_regs r3430
      have hsimd3430 : SimdV10To15Eq rb0 r3430 := simd_after_call hsimdDS hcsDeS
      b07_exit_to ctx 0x3430#64
      -- 2. `b07Win3430Atom` (`+0x3430..+0x34fc -> +0x35b8`): `store_session` on unchanged `([], some sd)`, drop `SessionStructure`
      sep_rw [← hp_98, hp_88]
      refine reaches_apply_sub hrepack_pm (by sep_frame; exact Entails.rfl) ?_
      sep_rw [Entails.of_eq h40S_sp.symm]
      refine reaches_forget_u64 (a.futPtr + 0x2c8#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (a.futPtr + 0x2d0#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u32 (a.futPtr + 0x298#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (spF + 0x78#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_ptsTo (spF + 0x290#64) 32 (by sep_frame; exact Entails.rfl) (by simp) ?_
      refine reaches_forget_u32 (spF + 0x2b0#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (spF + 0x3c0#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_ptsTo (spF + 0x3c8#64) 40 (by sep_frame; exact Entails.rfl) hbs40S ?_
      sep_rw [
        uninit_merge spF 0x78 8 0x80, uninit_merge spF 0x80 0x60 0xe0,
        uninit_merge_off spF 0xe8 0x178 48 0x260 0x1a8,
        uninit_merge_off spF 0xe8 0x1a8 32 0x290 0x1c8,
        uninit_merge_off spF 0xe8 0x1c8 4 0x2b0 0x1cc,
        uninit_merge_off spF 0xe8 0x1cc 0xf4 0x2b4 0x2c0,
        uninit_merge_off spF 0xe8 0x2c0 24 0x3a8 0x2d8,
        uninit_merge_off spF 0x3c0 8 40 0x3c8 48,
        ← uninit_merge_off spF 0xe8 0x238 0xa0 0x320 0x2d8,
        ← uninit_merge_off spF 0x320 32 0x80 0x340 0xa0,
        ← uninit_merge_off spF 0x340 4 0x7c 0x344 0x80,
        ← uninit_merge_off spF 0x344 12 0x70 0x350 0x7c,
        ← uninit_merge_off spF 0x350 16 0x60 0x360 0x70,
        ← uninit_merge_off spF 0x360 4 0x5c 0x364 0x60,
        ← uninit_merge_off spF 0x364 16 0x4c 0x374 0x5c
      ]
      -- Repack `SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd)` for `store_session`
      have hrepack_sr :
          (RustVecVecU8Own m.Block (a.futPtr + 0xe0#64) .full [] ∗
            SessionStructureOwn m.Block (a.futPtr + 0xf8#64) .full sd) ⊢
          SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd) := by
        unfold SessionRecordRawOwn OptSessionStructureOwn
        rw [show (a.futPtr + 0xe0#64) + 0x18#64 = a.futPtr + 0xf8#64 by bv_omega,
          pure_eq_emp (by bv_omega), emp_sepConj]; exact Entails.rfl
      refine reaches_apply_sub hrepack_sr (by sep_frame; exact Entails.rfl) ?_
      refine reaches_pers_extract (vt_store_session_of hvt) (hk := ?_)
      refine reaches_with_fut_vt sdeps.vt_store_session (hk := ?_); dsimp only
      refine reaches_with_sub bug07MdpAtom b07Win3430Atom 0x3430 0 hmdp hno_ven b07Win3430Atom_ok rfl
        (by sep_frame; exact Entails.rfl) fun hsub3430 hven3430 => ?_
      have _ := hsub3430; have _ := hven3430 b07Win3430Atom.id 0x8c; have _ := hven3430 b07Win3430Atom.id 0xc0
      sym_steps 4; sym_step; sym_bind_regs rCallT
      have hsimdCT : SimdV10To15Eq rb0 rCallT := simdV10To15Eq_upd hsimd3430
      refine reaches_blr_call (rb := rCallT) (cap := rem)
        (nextPc := (shiftAtomPl pl bug07MdpAtom.id b07Win3430Atom.id 0x3430).atomAddr b07Win3430Atom.id + 0x14#64)
        (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
          (sdeps.store_session_ok a.sessionStorePtr a.remoteAddrPtr (a.futPtr + 0xe0#64) paS saS))
        hspF_al rfl (by dsimp [storeSessionSpec, boxed32Ptr3TraitSpec]; omega)
        (by dsimp only [storeSessionSpec, boxed32Ptr3TraitSpec]
            rw [pure_eq_emp ⟨rfl, rfl, rfl, by omega, by omega⟩, emp_sepConj]; sep_frame; try exact Entails.rfl)
        fun rT1 hcsT1 => ?_
      dsimp only [storeSessionSpec, boxed32Ptr3TraitSpec]; sym_open_inv as ⟨hvt_t1⟩
      have hsimdT1 : SimdV10To15Eq rb0 rT1 := simdV10To15Eq_step hsimdCT hcsT1
      rw [regs_eq_of_fields rT1
        { rT1 with sp := spF, x1 := pl.atomAddr storeSessionFutVtAtom.id, x19 := a.futPtr,
                   x26 := spF + 0x350#64, x27 := spF + 0x220#64, x28 := a.cxPtr }
        (hsp := hcsT1.sp_eq) (h1 := hvt_t1) (h19 := hcsT1.x19_eq) (h26 := hcsT1.x26_eq)
        (h27 := hcsT1.x27_eq) (h28 := hcsT1.x28_eq)]
      sym_steps 5; sym_step; sym_bind_regs rPollT
      refine reaches_apply_sub href_in (by sep_frame; exact Entails.rfl) ?_
      refine reaches_blr_call (rb := rPollT) (cap := rem)
        (nextPc := (shiftAtomPl pl bug07MdpAtom.id b07Win3430Atom.id 0x3430).atomAddr b07Win3430Atom.id + 0x2c#64)
        (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
          (sdeps.poll_store_session_ok (spF + 0x3c0#64) rT1.x0 a.sessionStorePtr a.remoteAddrPtr
            (a.futPtr + 0xe0#64) dqR .full chSess rName rDev [] (some sd)
            (paS - mallocPhysCost 32) (saS - mallocSlotsCost 32)))
        hspF_al rfl (by dsimp [storeSessionPollSpec]; omega)
        (by dsimp only [storeSessionPollSpec]
            rw [pure_eq_emp ⟨rfl, rfl, h3c0_al, h3c0_48, hrn, hch_sess, hser_bnd, by omega, by omega⟩, emp_sepConj]
            sep_frame; try exact Entails.rfl)
        fun rT2 hcsT2 => ?_
      dsimp only [storeSessionPollSpec, CliAddressRef]; sym_open_inv as ⟨paT, saT, hpaT, hsaT, _⟩
      have hsimdT2 : SimdV10To15Eq rb0 rT2 := simdV10To15Eq_step hsimdT1 hcsT2
      refine reaches_bupd_sub (boxedFut32Ptr3_to_raw m.Block rT1.x0 a.sessionStorePtr a.remoteAddrPtr
        (a.futPtr + 0xe0#64) 1#8) (by sep_frame; exact Entails.rfl) ?_
      dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨htf_ne, _, _⟩
      rw [hser_ok]; dsimp only [PollReadyUnitResultOwn]; simp only [↓reduceIte]
      sym_open_inv as ⟨tail40U, _, ht40U⟩
      have h40U_sp := b07_split_tail40_4_16_16_4 (spF + 0x3c8#64) ht40U
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h40U_sp
      sep_rw [Entails.of_eq h40U_sp]
      rw [regs_eq_of_fields rT2
        { rT2 with sp := spF, x19 := a.futPtr, x26 := spF + 0x350#64,
                   x27 := spF + 0x220#64, x28 := a.cxPtr }
        (hsp := hcsT2.sp_eq) (h19 := hcsT2.x19_eq) (h26 := hcsT2.x26_eq)
        (h27 := hcsT2.x27_eq) (h28 := hcsT2.x28_eq)]
      sym_steps 12; sym_bind_regs rPreDT
      have hsimdPDT : SimdV10To15Eq rb0 rPreDT := simdV10To15Eq_upd hsimdT2
      have hjoinDT : ∀ rDT : MachineRegs, CalleeSavedPreserved rPreDT rDT →
          Reaches onExit ((shiftAtomPl pl bug07MdpAtom.id b07Win3430Atom.id 0x3430).atomAddr b07Win3430Atom.id + 0x7c#64)
            ((CodeAtomLoaded b07Win3430Atom (shiftAtomPl pl bug07MdpAtom.id b07Win3430Atom.id 0x3430) ∗ ctx) ∗
              regsOwn rDT ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
              ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id) .discarded
                (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id) ∗
              ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id + 8#64) .discarded 32#64 ∗
              ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id + 16#64) .discarded 8#64 ∗
              ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id + 24#64) .discarded
                (pl.atomAddr LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.storeSessionPollAtom.id) ∗
              ptsToUninit rT1.x0 32 ∗ m.Block rT1.x0 32 ∗ m.Heap paT saT ∗
              ptsToU64 (a.futPtr + 0x2c8#64) .full rT1.x0 ∗
              ptsToU64 (a.futPtr + 0x2d0#64) .full (pl.atomAddr storeSessionFutVtAtom.id) ∗
              ptsToU64 (a.futPtr + 0x70#64) .full a.ctPtr ∗
              ptsToU64 (a.futPtr + 0x78#64) .full a.remoteAddrPtr ∗
              ptsToU64 (a.futPtr + 0x80#64) .full a.localAddrPtr ∗
              ptsTo (a.futPtr + 0x88#64) .full
                (leBytes64 a.sessionStorePtr ++ leBytes64 (pl.atomAddr sessionStoreVtAtom.id)) ∗
              ptsToU64 (a.futPtr + 0x98#64) .full a.identityStorePtr ∗
              ptsToU64 (a.futPtr + 0xa0#64) .full (pl.atomAddr identityStoreVtAtom.id) ∗
              ptsToU64 (a.futPtr + 0xa8#64) .full a.preKeyStorePtr ∗
              ptsToU64 (a.futPtr + 0xb0#64) .full (pl.atomAddr preKeyStoreVtAtom.id) ∗
              ptsToU64 (a.futPtr + 0xb8#64) .full a.signedPreKeyStorePtr ∗
              ptsToU64 (a.futPtr + 0xc0#64) .full (pl.atomAddr signedPreKeyStoreVtAtom.id) ∗
              ptsToU64 (a.futPtr + 0xc8#64) .full a.kyberPreKeyStorePtr ∗
              ptsToU64 (a.futPtr + 0xd0#64) .full (pl.atomAddr kyberPreKeyStoreVtAtom.id) ∗
              ptsToU64 (a.futPtr + 0xd8#64) .full a.csprngPtr ∗
              SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd) ∗
              ptsToUninit a.futPtr 0x70 ∗ ptsToUninit (a.futPtr + 0x250#64) 0x30 ∗
              ptsToU64 (a.futPtr + 0x280#64) .full 0#64 ∗
              ptsToU64 (a.futPtr + 0x288#64) .full 1#64 ∗
              ptsToU64 (a.futPtr + 0x290#64) .full 0#64 ∗
              ptsToUninit (a.futPtr + 0x298#64) 4 ∗ ptsToUninit (a.futPtr + 0x29c#64) 0x24 ∗
              ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗
              ptsToUninit (a.futPtr + 0x2d8#64) 0x500 ∗
              ptsToUninit spF 0xe0 ∗ ptsToU64 (spF + 0xe0#64) .full a.pollSretPtr ∗
              ptsToUninit (spF + 0xe8#64) 0x238 ∗
              ptsTo (spF + 0x320#64) .full
                (leBytes128 (word128OfBytesLE (tail40U.drop 4) 0) ++
                  leBytes128 (word128OfBytesLE (tail40U.drop 20) 0)) ∗
              ptsToU32 (spF + 0x340#64) .full (word32OfBytesLE (tail40U.drop 36) 0) ∗
              ptsToUninit (spF + 0x344#64) 12 ∗ ptsToUninit (spF + 0x350#64) 16 ∗
              ptsToUninit (spF + 0x360#64) 4 ∗ ptsToUninit (spF + 0x364#64) 16 ∗
              ptsToUninit (spF + 0x374#64) 0x4c ∗
              ptsToU64 (spF + 0x3c0#64) .full resultOkNeg2Word ∗
              ptsToU32 (spF + 0x3c8#64) .full (word32OfBytesLE tail40U 0) ∗
              ptsToU128 (spF + 0x3cc#64) .full (word128OfBytesLE (tail40U.drop 4) 0) ∗
              ptsToU128 (spF + 0x3dc#64) .full (word128OfBytesLE (tail40U.drop 20) 0) ∗
              ptsToU32 (spF + 0x3ec#64) .full (word32OfBytesLE (tail40U.drop 36) 0) ∗
              ptsToUninit (spF + 0x3f0#64) 0x680 ∗
              ptsToUninit (spF + 0xa70#64) 344 ∗ ptsToUninit (spF + 0xbc8#64) 0x88 ∗
              MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
              PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
              RustVecU8Own m.Block a.remoteAddrPtr dqR rName ∗
              ptsToU8 (a.remoteAddrPtr + 24#64) dqR rDev ∗
              ptsTo (a.remoteAddrPtr + 25#64) dqR pad7R ∗
              DirOwn m.Block (a.identityStorePtr + 40#64)
                (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full
                (dirUpsert chIdPeers rName pm.identityKey.publicKey.serialize) ∗
              DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full
                (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗
              fdCredit 1 ∗ fsEntries dqFs entries ∗ Frame)
            (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
              ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 3264) ∗ Out) := by
        intro rDT hcsDT
        have hsimdDT : SimdV10To15Eq rb0 rDT := simdV10To15Eq_step hsimdPDT hcsDT
        rw [regs_eq_of_fields rDT
          { rDT with sp := spF, x19 := a.futPtr, x21 := rT1.x0, x22 := resultOkNeg2Word,
                     x24 := pl.atomAddr storeSessionFutVtAtom.id, x26 := spF + 0x350#64,
                     x27 := spF + 0x220#64, x28 := a.cxPtr }
          (hsp := hcsDT.sp_eq) (h19 := hcsDT.x19_eq) (h21 := hcsDT.x21_eq) (h22 := hcsDT.x22_eq)
          (h24 := hcsDT.x24_eq) (h26 := hcsDT.x26_eq) (h27 := hcsDT.x27_eq) (h28 := hcsDT.x28_eq)]
        sym_steps 4
        sym_call (liftSubSymOk bug07MdpAtom.id b07Win3430Atom 0x3430 (hdealloc_ok rT1.x0 32 paT saT))
        have hcsDeT := ‹CalleeSavedPreserved _ _›
        -- Split empty `Vec<u8>` bytes `(0, 1, 0)` at `a.futPtr + 0x280` into `4 + 16 + 4`
        let vecBs24 : List (BitVec 8) := leBytes64 0#64 ++ leBytes64 1#64 ++ leBytes64 0#64
        have hvec24 : vecBs24.length = 24 := by simp [vecBs24]
        have hjoin_v24 :
            (ptsToU64 (a.futPtr + 0x280#64) .full 0#64 ∗
              ptsToU64 (a.futPtr + 0x288#64) .full 1#64 ∗
              ptsToU64 (a.futPtr + 0x290#64) .full 0#64) =
            ptsTo (a.futPtr + 0x280#64) .full vecBs24 := by
          dsimp only [ptsToU64, vecBs24]
          have ha1 := (ptsTo_append (addr := a.futPtr + 0x280#64) (dq := .full)
            (bs1 := leBytes64 0#64) (bs2 := leBytes64 1#64) (by simp)).symm
          have ha2 := (ptsTo_append (addr := a.futPtr + 0x280#64) (dq := .full)
            (bs1 := leBytes64 0#64 ++ leBytes64 1#64) (bs2 := leBytes64 0#64) (by simp)).symm
          simp only [List.length_append, show ∀ x, (leBytes64 x).length = 8 by simp, Nat.reduceAdd,
            BitVec.add_assoc, BitVec.reduceAdd] at ha1 ha2
          rw [← ha2, ← ha1, sepConj_assoc]
        have hv24_sp := split_vec24_4_16_4 (a.futPtr + 0x280#64) hvec24
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at hv24_sp
        sep_rw [Entails.of_eq hjoin_v24, Entails.of_eq hv24_sp]
        -- Peek `cap0` of `SessionStructureOwn` at `a.futPtr + 0xf8`
        dsimp only [SessionRecordRawOwn, OptSessionStructureOwn]; sym_open_inv as ⟨_⟩
        rw [show (a.futPtr + 0xe0#64) + 0x18#64 = a.futPtr + 0xf8#64 by bv_omega]
        refine reaches_apply_sub (sessionStructure_peek_cap (a.futPtr + 0xf8#64) sd)
          (by sep_frame; exact Entails.rfl) ?_
        sym_open_inv as ⟨cap0, RestSS0, hcap0_63⟩
        sym_steps 12; sym_branch hcmn0
        · exact False.elim (Bool.eq_false_iff.mp (ofNat64_add_one_ne_zero hcap0_63) hcmn0)
        have hrestore_ss0 :
            (ptsToU64 (a.futPtr + 0xf8#64) .full (BitVec.ofNat 64 cap0) ∗ RestSS0 ∗
              ((ptsToU64 (a.futPtr + 0xf8#64) .full (BitVec.ofNat 64 cap0) ∗ RestSS0) -∗
                SessionStructureOwn m.Block (a.futPtr + 0xf8#64) .full sd)) ⊢
            SessionStructureOwn m.Block (a.futPtr + 0xf8#64) .full sd := by
          rw [← sepConj_assoc]; exact sepImp_mp_swap _ _
        refine reaches_apply_sub hrestore_ss0 (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
        sym_call (liftSubAtomOk bug07MdpAtom.id b07Win3430Atom 0x3430
          (hdrop_ss (a.futPtr + 0xf8#64) sd paT saT))
        have hcsDss2 := ‹CalleeSavedPreserved _ _›
        -- Unpack empty `prev` vec at `a.futPtr + 0xe0` (`prev.len = 0`)
        dsimp only [RustVecVecU8Own]
        sym_open_inv as ⟨prevCap, prevBuf, _, _, hprevCap63, _, hprevBufNe, _, hprevBufBnd⟩
        have hp_e8 := ptsToU64_pair_eq (a.futPtr + 0xe8#64) prevBuf 0#64
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp_e8
        sep_rw [hp_e8]
        sym_steps 2; sym_bind_regs r35b8
        have hsimd35b8 : SimdV10To15Eq rb0 r35b8 :=
          simd_after_call (simd_after_call hsimdDT hcsDeT) hcsDss2
        b07_exit_to ctx 0x35b8#64
        -- 3. `b07Win35b8Atom` (`+0x35b8..+0x3624 -> ret`): dealloc `prev` if `cap != 0`, write `Poll::Ready(Ok([]))`, restore `MdpSavedRegs`, `ret`
        sep_rw [← hp_88, ← hp_e8, Entails.of_eq h40U_sp.symm]
        refine reaches_apply_sub hrepack_addr (by sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_argsBlock (a.futPtr + 0x70#64) a (by bv_omega)
          (by dsimp only [MdpArgsBlock, ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_u32 (a.futPtr + 0x280#64) _ (by sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_ptsTo (a.futPtr + 0x284#64) 16 (by dsimp only [ptsToU128]; sep_frame; exact Entails.rfl) (by simp) ?_
        refine reaches_forget_u32 (a.futPtr + 0x294#64) _ (by sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_u64 (a.futPtr + 0x2c8#64) _ (by sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_u64 (a.futPtr + 0x2d0#64) _ (by sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_ptsTo (spF + 0x320#64) 32 (by sep_frame; exact Entails.rfl) (by simp) ?_
        refine reaches_forget_u32 (spF + 0x340#64) _ (by sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_u64 (spF + 0x3c0#64) _ (by sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_ptsTo (spF + 0x3c8#64) 40 (by sep_frame; exact Entails.rfl) ht40U ?_
        sep_rw [
          uninit_merge a.futPtr 0x70 0x70 0xe0,
          uninit_merge_off a.futPtr 0xf8 344 0x30 0x250 0x188,
          uninit_merge_off a.futPtr 0xf8 0x188 4 0x280 0x18c,
          uninit_merge_off a.futPtr 0xf8 0x18c 16 0x284 0x19c,
          uninit_merge_off a.futPtr 0xf8 0x19c 4 0x294 0x1a0,
          uninit_merge_off a.futPtr 0xf8 0x1a0 4 0x298 0x1a4,
          uninit_merge_off a.futPtr 0xf8 0x1a4 0x24 0x29c 0x1c8,
          uninit_merge_off a.futPtr 0x2c1 7 8 0x2c8 15,
          uninit_merge_off a.futPtr 0x2c1 15 8 0x2d0 23,
          uninit_merge_off a.futPtr 0x2c1 23 0x500 0x2d8 0x517,
          uninit_merge_off spF 0xe8 0x238 32 0x320 0x258,
          uninit_merge_off spF 0xe8 0x258 4 0x340 0x25c,
          uninit_merge_off spF 0xe8 0x25c 12 0x344 0x268,
          uninit_merge_off spF 0x374 0x4c 8 0x3c0 0x54,
          uninit_merge_off spF 0x374 0x54 40 0x3c8 0x7c,
          uninit_merge_off spF 0x374 0x7c 0x680 0x3f0 0x6fc,
          uninit_merge_off spF 0x374 0x6fc 344 0xa70 0x854,
          uninit_merge_off spF 0x374 0x854 0x88 0xbc8 0x8dc
        ]
        refine reaches_mat_uninit (spF + 0x364#64) 16 (by sep_frame; exact Entails.rfl) fun tail16 ht16 => ?_
        let tail40 := vecBs24 ++ tail16
        have ht40 : tail40.length = 40 := by simp [tail40, hvec24, ht16]
        have ⟨hw0_eq, hw4_eq, hw20_eq⟩ := b07_tail40_words hvec24 ht16
        have ht16_u128 : ptsTo (spF + 0x364#64) .full tail16 =
            ptsToU128 (spF + 0x364#64) .full (word128OfBytesLE (tail40.drop 24) 0) := by
          have hd24 : tail40.drop 24 = tail16 := by simp [tail40, hvec24]
          dsimp only [ptsToU128]; rw [hd24, leBytes128_word128_exact ht16]
        have hrepack36 := repack_tail36_3558 (spF + 0x350#64) ht40
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrepack36
        rw [hw4_eq, hw20_eq]
        sep_rw [ht16_u128, hrepack36]
        refine reaches_with_sub bug07MdpAtom b07Win35b8Atom 0x35b8 0 hmdp hno_ven b07Win35b8Atom_ok rfl
          (by sep_frame; exact Entails.rfl) fun hsub35b8 hven35b8 => ?_
        have _ := hsub35b8; have _ := hven35b8 b07Win35b8Atom.id 0x18
        -- Common finish from `+0x1c` (`0x35d4`) after optional `prev` dealloc
        have hfinish_ret : ∀ rR : MachineRegs,
            rR.sp = spF → rR.x19 = a.futPtr → rR.x23.truncate 32 = word32OfBytesLE vecBs24 0 →
            rR.x27 = spF + 0x220#64 → SimdV10To15Eq rb0 rR →
            Reaches onExit ((shiftAtomPl pl bug07MdpAtom.id b07Win35b8Atom.id 0x35b8).atomAddr b07Win35b8Atom.id + 0x1c#64)
              ((CodeAtomLoaded b07Win35b8Atom (shiftAtomPl pl bug07MdpAtom.id b07Win35b8Atom.id 0x35b8) ∗ ctx) ∗
                regsOwn rR ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
                ptsToUninit a.futPtr 0xe0 ∗
                ptsToU64 (a.futPtr + 0xe0#64) .full (BitVec.ofNat 64 prevCap) ∗
                ptsToU64 (a.futPtr + 0xe8#64) .full prevBuf ∗
                ptsToU64 (a.futPtr + 0xf0#64) .full 0#64 ∗
                ptsToUninit (a.futPtr + 0xf8#64) 0x1c8 ∗
                ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
                ptsToUninit spF 0xe0 ∗ ptsToU64 (spF + 0xe0#64) .full a.pollSretPtr ∗
                ptsToUninit (spF + 0xe8#64) 0x268 ∗
                ptsTo (spF + 0x350#64) .full
                  (leBytes128 (word128OfBytesLE (tail40.drop 4) 0) ++
                    leBytes128 (word128OfBytesLE (tail40.drop 20) 0)) ∗
                ptsToU32 (spF + 0x370#64) .full (word32OfBytesLE (tail40.drop 36) 0) ∗
                ptsToUninit (spF + 0x374#64) 0x8dc ∗
                MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
                PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
                CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
                DirOwn m.Block (a.identityStorePtr + 40#64)
                  (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full
                  (dirUpsert chIdPeers rName pm.identityKey.publicKey.serialize) ∗
                DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full
                  (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗
                fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap paT saT ∗ Frame)
              (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
                ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 3264) ∗ Out) := by
          intro rR hR_sp hR_19 hR_23 hR_27 hsimdR
          rw [regs_eq_of_fields rR
            { rR with sp := spF, x19 := a.futPtr, x27 := spF + 0x220#64 }
            (hsp := hR_sp) (h19 := hR_19) (h27 := hR_27)]
          dsimp only [spF, MdpSavedRegs]
          rw [← ptsToU128_pair_eq,
            show ((rb0.sp - 0xcc0#64) + 0x350#64) + 16#64 = (rb0.sp - 0xcc0#64) + 0x360#64 by bv_omega]
          sym_steps 19
          refine reaches_forget_vecHdr24 (a.futPtr + 0xe0#64) _ _ _
            (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          refine reaches_forget_u64 ((rb0.sp - 0xcc0#64) + 0xe0#64) _ (by sep_frame; exact Entails.rfl) ?_
          sep_rw [
            uninit_merge a.futPtr 0xe0 24 0xf8,
            uninit_merge a.futPtr 0xf8 0x1c8 0x2c0,
            forget_ptsTo_len ((rb0.sp - 0xcc0#64) + 0x350#64)
              (leBytes128 (word128OfBytesLE (tail40.drop 4) 0)) 16,
            forget_ptsTo_len ((rb0.sp - 0xcc0#64) + 0x360#64)
              (leBytes128 (word128OfBytesLE (tail40.drop 20) 0)) 16,
            forget_ptsTo_len ((rb0.sp - 0xcc0#64) + 0x370#64)
              (leBytes32 (word32OfBytesLE (tail40.drop 36) 0)) 4,
            uninit_merge (rb0.sp - 0xcc0#64) 0xe0 8 0xe8,
            uninit_merge (rb0.sp - 0xcc0#64) 0xe8 0x268 0x350,
            merge_uninit_eq (rb0.sp - 0xcc0#64) 0x350 16 0x360,
            merge_uninit_eq (rb0.sp - 0xcc0#64) 0x360 16 0x370,
            merge_uninit_eq (rb0.sp - 0xcc0#64) 0x370 4 0x374,
            merge_uninit_eq (rb0.sp - 0xcc0#64) 0x374 0x8dc 0xc50
          ]
          refine b07_free_mdpStack rb0 rem hf_le (by dsimp only [MdpSavedRegs]; sep_frame; exact Entails.rfl) ?_
          sym_steps 1; sym_bind_regs rbFin
          have hcs : CalleeSavedPreserved rb0 rbFin := by
            rcases hsimdR with ⟨e10, e11, e12, e13, e14, e15⟩
            exact { x19_eq := by dsimp only [rbFin]; simp, x20_eq := by dsimp only [rbFin]; simp,
                    x21_eq := by dsimp only [rbFin]; simp, x22_eq := by dsimp only [rbFin]; simp,
                    x23_eq := by dsimp only [rbFin]; simp, x24_eq := by dsimp only [rbFin]; simp,
                    x25_eq := by dsimp only [rbFin]; simp, x26_eq := by dsimp only [rbFin]; simp,
                    x27_eq := by dsimp only [rbFin]; simp, x28_eq := by dsimp only [rbFin]; simp,
                    x29_eq := by dsimp only [rbFin]; simp, sp_eq := by dsimp only [rbFin],
                    d8_eq := by dsimp only [rbFin]; simp, d9_eq := by dsimp only [rbFin]; simp,
                    d10_eq := e10, d11_eq := e11, d12_eq := e12, d13_eq := e13, d14_eq := e14, d15_eq := e15 }
          have hx30_fin : word64OfBytesLE (AtomSep.Pure.readSlice (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) 0 16) 8 = rb0.x30 := by
            rw [readSlice16_leBytes64_pair, word64_leBytes64_pair_8]
          try rw [hx30_fin]
          have hpack_res :
              (ptsToU64 a.pollSretPtr .full resultOkNeg2Word ∗
                ptsToU32 (a.pollSretPtr + 8#64) .full (rR.x23.truncate 32) ∗
                ptsToU128 (a.pollSretPtr + 0xc#64) .full (word128OfBytesLE (tail40.drop 4) 0) ∗
                ptsToU128 (a.pollSretPtr + 0x1c#64) .full (word128OfBytesLE (tail40.drop 20) 0) ∗
                ptsToU32 (a.pollSretPtr + 0x2c#64) .full (word32OfBytesLE (tail40.drop 36) 0)) ⊢
              PollReadyVecResultOwn m.Block a.pollSretPtr (some []) := by
            have ht40_reasm :
                (ptsToU32 (a.pollSretPtr + 8#64) .full (rR.x23.truncate 32) ∗
                  ptsToU128 (a.pollSretPtr + 0xc#64) .full (word128OfBytesLE (tail40.drop 4) 0) ∗
                  ptsToU128 (a.pollSretPtr + 0x1c#64) .full (word128OfBytesLE (tail40.drop 20) 0) ∗
                  ptsToU32 (a.pollSretPtr + 0x2c#64) .full (word32OfBytesLE (tail40.drop 36) 0)) =
                (ptsTo (a.pollSretPtr + 8#64) .full vecBs24 ∗ ptsTo (a.pollSretPtr + 32#64) .full tail16) := by
              have hsp_ex := split_tail40_for_exit (a.pollSretPtr + 8#64) ht40
              simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsp_ex
              rw [hR_23, hw0_eq, ← hsp_ex]
              dsimp only [tail40]
              rw [ptsTo_append (addr := a.pollSretPtr + 8#64) (by simp [hvec24, ht16]), hvec24,
                show (a.pollSretPtr + 8#64) + BitVec.ofNat 64 24 = a.pollSretPtr + 32#64 by bv_omega]
            dsimp only [PollReadyVecResultOwn]
            refine Entails.trans ?_ (sepExists_intro _ tail16)
            refine pure_sepConj_intro_left ⟨hsret_48, ht16⟩ ?_
            refine Entails.trans (by sep_perm)
              (Entails.trans (sepConj_mono_right _ (Entails.of_eq ht40_reasm))
                (sepConj_mono_right _ (sepConj_mono_left _ (b07_empty_vec_own m.Block (a.pollSretPtr + 8#64) (by bv_omega)))))
          dsimp only [ptsToU64, ptsToU32, ptsToU128, ptsToU8] at hpack_res ⊢
          refine Reaches.mono_post (fun _ => sepConj_mono_right _ ?_) (Reaches.refl onExit rb0.x30 _)
          refine Entails.trans (sepConj_elim_right _ _)
            (Entails.trans ?_ (sepExists_intro
              (fun r => ⌜CalleeSavedPreserved rb0 r⌝ ∗ regsOwn r ∗ StackBelow rb0.sp (rem + 3264) ∗ Out) rbFin))
          refine pure_sepConj_intro_left hcs ?_
          refine Entails.trans (by sep_perm)
            (sepConj_mono_right _ (sepConj_mono_right _
              (Entails.trans (sepConj_mono_left _ hpack_res)
                (Entails.trans (by sep_perm) (hout paT saT (by omega) (by omega))))))
        sym_steps 2; sym_branch hcbz_prev
        · have hpc0 : prevCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbz_prev
          subst hpc0; simp only [↓reduceIte, emp_sepConj]
          exact Reaches.mono_pre (by dsimp only [ptsToU64]; sep_cancel)
            (hfinish_ret _ rfl rfl (by bv_omega) rfl (simdV10To15Eq_upd hsimd35b8))
        · have hpc_ne : prevCap ≠ 0 := fun h0 => by subst h0; simp at hcbz_prev
          simp only [hpc_ne, ↓reduceIte, RustVecU8SliceOwn, List.length_nil, Nat.mul_zero,
            Nat.sub_zero, emp_sepConj]
          rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
          sym_steps 5
          have hmul24 : ((BitVec.ofNat 64 prevCap + (BitVec.ofNat 64 prevCap <<< 1)) <<< 3) =
              BitVec.ofNat 64 (24 * prevCap) := by
            have hc1 : (BitVec.ofNat 64 prevCap).toNat = prevCap := ofNat64_toNat (by omega)
            have hc24 : (BitVec.ofNat 64 (24 * prevCap)).toNat = 24 * prevCap := ofNat64_toNat (by omega)
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, hc1, hc24, Nat.shiftLeft_eq, Nat.reducePow]; omega
          rw [hmul24]
          have _ := hprevBufNe; have _ := hprevBufBnd
          sym_call (liftSubSymOk bug07MdpAtom.id b07Win35b8Atom 0x35b8
            (hdealloc_ok prevBuf (24 * prevCap) paT saT))
          have hcsPrev := ‹CalleeSavedPreserved _ _›
          sym_bind_regs rAfterPrev
          exact Reaches.mono_pre (by dsimp only [ptsToU64]; sep_cancel)
            (hfinish_ret rAfterPrev rfl rfl (by dsimp only [rAfterPrev]; bv_omega) rfl
              (simd_after_call hsimd35b8 hcsPrev))
      sym_branch hdzT
      · exact Reaches.mono_pre (by sep_perm) (hjoinDT rPreDT cs_of_fields)
      · sym_steps 1; sym_step; sym_bind_regs rCallDT
        have hcsPreT : CalleeSavedPreserved rPreDT rCallDT := cs_of_fields
        exact reaches_blr_call (rb := rCallDT) (cap := rem)
          (nextPc := (shiftAtomPl pl bug07MdpAtom.id b07Win3430Atom.id 0x3430).atomAddr b07Win3430Atom.id + 0x7c#64)
          (AbiCallOk.mono_ctx (sepConj_elim_right _ _) sdeps.fut_drop_noop_ok)
          hspF_al rfl (by dsimp [noopRetSpec]; omega)
          (by dsimp only [noopRetSpec]; sep_frame; try exact Entails.rfl)
          fun rDT hcsDT => Reaches.mono_pre (by dsimp only [noopRetSpec]; sep_perm)
            (hjoinDT rDT (CalleeSavedPreserved.trans hcsPreT hcsDT))
    sym_branch hdzS
    · exact Reaches.mono_pre (by sep_perm) (hjoinDS rPreDS cs_of_fields)
    · sym_steps 1; sym_step; sym_bind_regs rCallDS
      have hcsPreS : CalleeSavedPreserved rPreDS rCallDS := cs_of_fields
      exact reaches_blr_call (rb := rCallDS) (cap := rem)
        (nextPc := (shiftAtomPl pl bug07MdpAtom.id b07Win32a0Atom.id 0x32a0).atomAddr b07Win32a0Atom.id + 0xfc#64)
        (AbiCallOk.mono_ctx (sepConj_elim_right _ _) sdeps.fut_drop_noop_ok)
        hspF_al rfl (by dsimp [noopRetSpec]; omega)
        (by dsimp only [noopRetSpec]; sep_frame; try exact Entails.rfl)
        fun rDS hcsDS => Reaches.mono_pre (by dsimp only [noopRetSpec]; sep_perm)
          (hjoinDS rDS (CalleeSavedPreserved.trans hcsPreS hcsDS))
  -- Dispatch `hasErr : Bool` for dropping `errs` vec (`0x32a8..0x32e8`)
  cases hasErr with
  | false =>
    dsimp only [B07ErrsVecOwn]; simp only [Bool.false_eq_true, ↓reduceIte]
    sym_steps 5; sym_bind_regs rE0
    refine reaches_forget_vecHdr24 (spF + 0x3a8#64) _ _ _
      (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    exact Reaches.mono_pre (by sep_perm)
      (hcont_32e8 rE0 (by simp [rE0]) (by simp [rE0])
        (by simp [rE0]) (by simp [rE0])
        (by simp [rE0]) (by simp [rE0])
        (by simp [rE0]) (simd_after_call hsimdDss1 hcsDss1))
  | true =>
    dsimp only [B07ErrsVecOwn]; simp only [↓reduceIte]
    sym_open_inv as ⟨errCap, errBuf, h1le, hc63, h48_63, hbufNe, hbufAl, hbufBnd⟩
    sym_steps 5
    have hdspe_st : (32 + m.freeStackNeed : Nat) ≤ rem := by omega
    sym_call (liftSubAtomOk bug07MdpAtom.id b07Win32a0Atom 0x32a0
      (hdrop_spe errBuf pa sa))
    have hcsDspe1 := ‹CalleeSavedPreserved _ _›
    have herr_mrg : (ptsToUninit errBuf 48 ∗ ptsToUninit (errBuf + 48#64) (48 * errCap - 48)) =
        ptsToUninit errBuf (48 * errCap) := by
      have h := (ptsToUninit_add (addr := errBuf) (m := 48) (n := 48 * errCap - 48) (by omega)).symm
      rw [show 48 + (48 * errCap - 48) = 48 * errCap by omega] at h; exact h
    sep_rw [Entails.of_eq herr_mrg]
    sym_steps 5; sym_branch hcbz_cap
    · exact False.elim ((by omega : errCap ≠ 0) ((ofNat64_eq_zero_iff (by omega)).mp hcbz_cap))
    sym_steps 4
    have hmul48 : ((BitVec.ofNat 64 errCap + (BitVec.ofNat 64 errCap <<< 1)) <<< 4) =
        BitVec.ofNat 64 (48 * errCap) := by
      have hc1 : (BitVec.ofNat 64 errCap).toNat = errCap := ofNat64_toNat (by omega)
      have hc48 : (BitVec.ofNat 64 (48 * errCap)).toNat = 48 * errCap := ofNat64_toNat (by omega)
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, hc1, hc48, Nat.shiftLeft_eq, Nat.reducePow]; omega
    rw [hmul48]
    have hfree_rem : m.freeStackNeed ≤ rem := by omega
    sym_call (liftSubSymOk bug07MdpAtom.id b07Win32a0Atom 0x32a0
      (hdealloc_ok errBuf (48 * errCap) pa sa))
    have hcsDeE := ‹CalleeSavedPreserved _ _›
    sym_bind_regs rE1
    refine reaches_forget_vecHdr24 (spF + 0x3a8#64) _ _ _
      (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    exact Reaches.mono_pre (by sep_perm)
      (hcont_32e8 rE1
        (by simp [rE1]) (by simp [rE1]) (by simp [rE1]) (by simp [rE1])
        (by simp [rE1]) (by simp [rE1]) (by simp [rE1])
        (simd_after_call (simd_after_call (simd_after_call hsimdDss1 hcsDss1) hcsDspe1) hcsDeE))

set_option maxHeartbeats 800000 in
/-- Stage 3 (`+0x2b10 -> ret`): dispatches `DuplicatedMessage` (`0x8000000000000017`) vs all other
`try_decrypt_with_state` errors (`try_decrypt_from_record::{closure#0}`, `grow_one_spe`, `"decryption failed"`
`InvalidMessage` construction) and finishes via `b07_join_32a0`. -/
private theorem b07_stage3_err_and_store_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    {abortPre Frame Out : SepProp}
    (pext : CliExtProtocol onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps abortPre)
    (sdeps : CliExtStoresSpqr onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps cliStoresSpqrOps abortPre)
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmdp : ctx ⊢ CodeAtomLoaded bug07MdpAtom pl) (hm : ctx ⊢ m.Ctx)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (htry_rec : ctx ⊢ CodeAtomLoaded bug07TryDecRecAtom pl)
    (hlanon20 : ctx ⊢ RODataAtomLoaded bug07Lanon20Atom pl)
    (hcst40 : ctx ⊢ RODataAtomLoaded bug07Cst16Off40Atom pl)
    (hdrop_ss : ∀ ptr sd pa sa,
      AbiCallOk onExit (pl.atomAddr bug07DropSsId) ctx
        (dropGlueSessionStructureSpec m.Heap m.Block ptr sd pa sa m.freeStackNeed))
    (hdrop_spe : ∀ ptr pa sa,
      AbiCallOk onExit (pl.atomAddr bug07DropSpeId) ctx
        (dropGlueSpeAnySpec m.Heap m.Block ptr pa sa m.freeStackNeed))
    {rb0 r2b10 : MachineRegs} {rem pa2 sa2 : Nat} {w0 : BitVec 64} {tail40 : List (BitVec 8)}
    {dqCt dqR dqFs : Dfrac} {entries : FsPath → Option FsEntry}
    {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))}
    {rName : List (BitVec 8)} {rDev : BitVec 8}
    {chIdPeers chSess : DirChanges} {sd sdErr : ProtoSessionData} {serBs : List (BitVec 8)}
    (ha : MdpArgsValid a) (hid80 : a.identityStorePtr.toNat + 80 ≤ 2 ^ 64)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3264 ≤ rb0.sp.toNat)
    (hrem : 432 + synOpkProtocolOps.callStack + cliStoresSpqrOps.pollStack +
      m.mallocStackNeed + m.freeStackNeed ≤ rem)
    (hrn : rName.length ≤ 8180)
    (hch_peers : chIdPeers.length ≤ 64) (hv_peers : DirValidRead entries identitiesDirBytes chIdPeers rName)
    (hpeer : evalPeerIdentity entries chIdPeers rName = some (some pm.identityKey))
    (hch_sess : chSess.length ≤ 64)
    (hser_bnd : cliStoresSpqrOps.sessSerBounded [] (some sd))
    (hser_ok : cliStoresSpqrOps.sessEnc [] (some sd) = some serBs)
    (hpa2 : synOpkProtocolOps.callPhys + mallocPhysCost 17 + mallocPhysCost 32 +
      cliStoresSpqrOps.pollPhys + mallocPhysCost 32 + cliStoresSpqrOps.sessPollPhys ≤ pa2)
    (hsa2 : synOpkProtocolOps.callSlots + mallocSlotsCost 17 + mallocSlotsCost 32 +
      cliStoresSpqrOps.pollSlots + mallocSlotsCost 32 + cliStoresSpqrOps.sessPollSlots ≤ sa2)
    (hr_sp : r2b10.sp = rb0.sp - 0xcc0#64) (hr_x8 : r2b10.x8 = w0) (hr_x19 : r2b10.x19 = a.futPtr)
    (hr_x25 : r2b10.x25 = a.remoteAddrPtr) (hr_x27 : r2b10.x27 = (rb0.sp - 0xcc0#64) + 0x220#64)
    (hr_x28 : r2b10.x28 = a.cxPtr) (hsimd : SimdV10To15Eq rb0 r2b10)
    (htl40 : tail40.length = 40)
    (hout : ∀ paFin saFin,
      pa2 - (synOpkProtocolOps.callPhys + mallocPhysCost 17 + mallocPhysCost 32 +
        cliStoresSpqrOps.pollPhys + mallocPhysCost 32 + cliStoresSpqrOps.sessPollPhys) ≤ paFin →
      sa2 - (synOpkProtocolOps.callSlots + mallocSlotsCost 17 + mallocSlotsCost 32 +
        cliStoresSpqrOps.pollSlots + mallocSlotsCost 32 + cliStoresSpqrOps.sessPollSlots) ≤ saFin →
      (PollReadyVecResultOwn m.Block a.pollSretPtr (some []) ∗
        ptsToUninit a.futPtr 0x2c0 ∗ ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
        ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
        DirOwn m.Block (a.identityStorePtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full
          (dirUpsert chIdPeers rName pm.identityKey.publicKey.serialize) ∗
        DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full
          (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗
        fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap paFin saFin ∗ Frame) ⊢ Out) :
    let spF := rb0.sp - 0xcc0#64
    Reaches onExit (pl.atomAddr bug07MdpAtom.id + 0x2b10#64)
      (ctx ∗ regsOwn r2b10 ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
        MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        RustVecVecU8Own m.Block (a.futPtr + 0xe0#64) .full [] ∗
        SessionStructureOwn m.Block (a.futPtr + 0xf8#64) .full sd ∗
        ptsToUninit a.futPtr 0x70 ∗
        ptsToUninit (a.futPtr + 0x250#64) 0x48 ∗
        ptsToU32 (a.futPtr + 0x298#64) .full 2#32 ∗
        ptsToUninit (a.futPtr + 0x29c#64) 0x24 ∗
        ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
        ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
        ptsToUninit spF 0x78 ∗
        ptsToU64 (spF + 0x78#64) .full (a.ctPtr + 0xc8#64) ∗
        ptsToUninit (spF + 0x80#64) 0x60 ∗
        ptsToU64 (spF + 0xe0#64) .full a.pollSretPtr ∗
        ptsToUninit (spF + 0xe8#64) 0x178 ∗
        ptsToU64 (spF + 0x260#64) .full w0 ∗
        ptsTo (spF + 0x268#64) .full tail40 ∗
        ((ptsToU64 (spF + 0x260#64) .full w0 ∗ ptsTo (spF + 0x268#64) .full tail40) -∗
          SignalProtocolErrorAnyOwn m.Block (spF + 0x260#64) .full) ∗
        ptsToUninit (spF + 0x290#64) 0xf0 ∗
        ptsToU64 (spF + 0x380#64) .full a.remoteAddrPtr ∗
        ptsToUninit (spF + 0x388#64) 4 ∗
        ptsToU8 (spF + 0x38c#64) .full 3#8 ∗
        ptsToUninit (spF + 0x38d#64) 3 ∗
        ptsToU64 (spF + 0x390#64) .full (spF + 0x38c#64) ∗
        ptsToU64 (spF + 0x398#64) .full a.ctPtr ∗
        ptsToU64 (spF + 0x3a0#64) .full (spF + 0x380#64) ∗
        ptsToU64 (spF + 0x3a8#64) .full 0#64 ∗
        ptsToU64 (spF + 0x3b0#64) .full 8#64 ∗
        ptsToU64 (spF + 0x3b8#64) .full 0#64 ∗
        ptsToUninit (spF + 0x3c0#64) 0x6b0 ∗
        SessionStructureOwn m.Block (spF + 0xa70#64) .full sdErr ∗
        ptsToUninit (spF + 0xbc8#64) 0x88 ∗
        MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
        DirOwn m.Block (a.identityStorePtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa2 sa2 ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 3264) ∗ Out) := by
  intro spF
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hsp_lt : spF.toNat + 0xc50 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  refine b07_with_maxLog b07Win2b10Atom 0x2b10 hlog (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_sub bug07MdpAtom b07Win2b10Atom 0x2b10 0 hmdp hno_ven b07Win2b10Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub2b10 hven2b10 => ?_
  have _ := hsub2b10; have _ := hven2b10 b07Win2b10Atom.id 0x44; have _ := hven2b10 b07Win2b10Atom.id 0x5c
  rw [regs_eq_of_fields r2b10
    { r2b10 with sp := spF, x8 := w0, x19 := a.futPtr, x25 := a.remoteAddrPtr,
                 x27 := spF + 0x220#64, x28 := a.cxPtr }
    (hsp := hr_sp) (h8 := hr_x8) (h19 := hr_x19) (h25 := hr_x25) (h27 := hr_x27) (h28 := hr_x28)]
  sym_steps 5; sym_branch hdup23
  · -- Case A: `w0 == DuplicatedMessage` (`0x8000000000000017`) -> jump straight to `0x32a0` (`hasErr = false`)
    sym_bind_regs r32a0_dup
    b07_exit_to ctx 0x32a0#64
    have hrepack_spe :
        (ptsToU64 (spF + 0x260#64) .full w0 ∗ ptsTo (spF + 0x268#64) .full tail40 ∗
          ((ptsToU64 (spF + 0x260#64) .full w0 ∗ ptsTo (spF + 0x268#64) .full tail40) -∗
            SignalProtocolErrorAnyOwn m.Block (spF + 0x260#64) .full)) ⊢
        SignalProtocolErrorAnyOwn m.Block (spF + 0x260#64) .full := by
      rw [← sepConj_assoc]; exact sepImp_mp_swap _ _
    refine reaches_apply_sub hrepack_spe (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x380#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo (spF + 0x38c#64) 1 (by dsimp only [ptsToU8]; sep_frame; exact Entails.rfl) rfl ?_
    refine reaches_forget_u64 (spF + 0x390#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x398#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x3a0#64) _ (by sep_frame; exact Entails.rfl) ?_
    sep_rw [
      uninit_merge_off spF 0x290 0xf0 8 0x380 0xf8,
      uninit_merge_off spF 0x290 0xf8 4 0x388 0xfc,
      uninit_merge_off spF 0x290 0xfc 1 0x38c 0xfd,
      uninit_merge_off spF 0x290 0xfd 3 0x38d 0x100,
      uninit_merge_off spF 0x290 0x100 8 0x390 0x108,
      uninit_merge_off spF 0x290 0x108 8 0x398 0x110,
      uninit_merge_off spF 0x290 0x110 8 0x3a0 0x118
    ]
    exact Reaches.mono_pre (by dsimp only [B07ErrsVecOwn, spF]; simp only [Bool.false_eq_true, ↓reduceIte]; sep_cancel)
      (b07_join_32a0 m a sdeps hplR hno_ven hmdp hm hvt hdrop_ss hdrop_spe
        (hasErr := false) (pa := pa2) (sa := sa2) (r32 := r32a0_dup) (sdErr := sdErr)
        (Frame := Frame) (Out := Out) ha hid80 hsp0 hf_le (by omega) hrn
        hch_peers hv_peers hpeer hch_sess hser_bnd hser_ok (by omega) (by omega)
        rfl rfl (by dsimp only [r32a0_dup, resultOkNeg2Word]; decide) rfl rfl rfl rfl
        (simdV10To15Eq_upd hsimd) fun paFin saFin hpaF hsaF => hout paFin saFin (by omega) (by omega))
  · -- Case B: `w0 ≠ DuplicatedMessage` -> `try_decrypt_from_record::{closure#0}`, `grow_one_spe`, `"decryption failed"` -> `0x32a0`
    let bs48_0 : List (BitVec 8) := leBytes64 w0 ++ tail40
    have hbs48_0 : bs48_0.length = 48 := by simp [bs48_0, htl40]
    have h260_sp : (ptsToU64 (spF + 0x260#64) .full w0 ∗ ptsTo (spF + 0x268#64) .full tail40) =
        (ptsToU128 (spF + 0x260#64) .full (word128OfBytesLE bs48_0 0) ∗
          ptsToU128 (spF + 0x270#64) .full (word128OfBytesLE (bs48_0.drop 16) 0) ∗
          ptsToU128 (spF + 0x280#64) .full (word128OfBytesLE (bs48_0.drop 32) 0)) := by
      dsimp only [ptsToU64, bs48_0]
      have ha := (ptsTo_append (addr := spF + 0x260#64) (dq := .full) (bs1 := leBytes64 w0) (bs2 := tail40) (by simp [htl40])).symm
      rw [show (leBytes64 w0).length = 8 by simp] at ha; simp only [BitVec.add_assoc, BitVec.reduceAdd] at ha
      rw [ha]; simpa only [bs48_0, BitVec.add_assoc, BitVec.reduceAdd] using split_ptsTo_48_q3 (spF + 0x260#64) hbs48_0
    have h3c0_sp := ptsToUninit_eq_segments (base := spF + 0x3c0#64) [0x550, 32, 16, 0x130] (by decide)
    dsimp only [UninitSegments, listNatSum] at h3c0_sp
    simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at h3c0_sp
    sep_rw [Entails.of_eq h260_sp, Entails.of_eq h3c0_sp]
    sym_steps 11
    have htdr_st : (432 : Nat) ≤ rem := by omega
    sym_call (liftSubAtomOk bug07MdpAtom.id b07Win2b10Atom 0x2b10 (b07_try_dec_rec_ok htry_rec hlog))
    have hcsTdr := ‹CalleeSavedPreserved _ _›
    sym_steps 5
    have h3a8_al : (spF + 0x3a8#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
    have h3a8_16 : (spF + 0x3a8#64).toNat + 16 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
    have hgr_st : synOpkProtocolOps.callStack ≤ rem := by omega
    have hgr_p : synOpkProtocolOps.callPhys ≤ pa2 := by omega
    have hgr_s : synOpkProtocolOps.callSlots ≤ sa2 := by omega
    sym_call (liftSubSymOk bug07MdpAtom.id b07Win2b10Atom 0x2b10
      (pext.grow_one_spe_ok (spF + 0x3a8#64) 8#64 0 [] pa2 sa2 (by decide)))
    have hcsGr := ‹CalleeSavedPreserved _ _›
    sym_open_inv as ⟨errCap, errBuf, pa3, sa3, h0lt, hc63, h48_63, hbufNe, hbufAl, hbufBnd, hpa3, hsa3⟩
    have herr_48 : errBuf.toNat + 48 ≤ 2 ^ 64 := by omega
    simp only [AtomSep.ptsTo_nil, emp_sepConj, Nat.sub_zero]
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl]
    -- Repack `SignalProtocolErrorAnyOwn (spF + 0x260)` and relocate to `errBuf`
    have hrepack260 :
        (ptsToU128 (spF + 0x260#64) .full (word128OfBytesLE bs48_0 0) ∗
          ptsToU128 (spF + 0x270#64) .full (word128OfBytesLE (bs48_0.drop 16) 0) ∗
          ptsToU128 (spF + 0x280#64) .full (word128OfBytesLE (bs48_0.drop 32) 0) ∗
          ((ptsToU64 (spF + 0x260#64) .full w0 ∗ ptsTo (spF + 0x268#64) .full tail40) -∗
            SignalProtocolErrorAnyOwn m.Block (spF + 0x260#64) .full)) ⊢
        SignalProtocolErrorAnyOwn m.Block (spF + 0x260#64) .full := by
      rw [← sepConj_assoc, ← sepConj_assoc, sepConj_assoc (ptsToU128 _ _ _), h260_sp.symm]
      exact sepImp_mp_swap _ _
    refine reaches_apply_sub hrepack260
      (by dsimp only [ptsToU128]; simp only [sepConj_assoc]; sep_frame; exact Entails.rfl) ?_
    sep_rw [relocAt_of_relocHead (relocHead_speAny m.Block) (by decide) (spF + 0x260#64) errBuf herr_48]
    sym_open_inv as ⟨bs48, hbs48⟩
    have h260_u128 : ptsTo (spF + 0x260#64) .full bs48 =
        (ptsToU128 (spF + 0x260#64) .full (word128OfBytesLE bs48 0) ∗
          ptsToU128 (spF + 0x270#64) .full (word128OfBytesLE (bs48.drop 16) 0) ∗
          ptsToU128 (spF + 0x280#64) .full (word128OfBytesLE (bs48.drop 32) 0)) := by
      simpa only [BitVec.add_assoc, BitVec.reduceAdd] using split_ptsTo_48_q3 (spF + 0x260#64) hbs48
    have hbuf_sp : ptsToUninit errBuf (48 * errCap) =
        (ptsToUninit errBuf 32 ∗ ptsToUninit (errBuf + 32#64) 16 ∗ ptsToUninit (errBuf + 48#64) (48 * errCap - 48)) := by
      conv_lhs => rw [show 48 * errCap = 32 + (16 + (48 * errCap - 48)) by omega]
      rw [ptsToUninit_add (m := 32) (n := 16 + (48 * errCap - 48)) (by omega),
          ptsToUninit_add (addr := errBuf + 32#64) (m := 16) (n := 48 * errCap - 48) (by omega)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [h260_u128, hbuf_sp]
    sym_steps 9
    rw [show (0#64 : BitVec 64) * BitVec.zeroExtend 64 (BitVec.truncate 32 48#64) = 0#64 by decide, BitVec.add_zero]
    sym_steps 8; sym_bind_regs r2c5c
    have hsimd2c5c : SimdV10To15Eq rb0 r2c5c :=
      simd_after_call (simd_after_call hsimd hcsTdr) hcsGr
    b07_exit_to ctx 0x2c5c#64
    -- Repack `B07ErrsVecOwn m.Block spF true`, forget `spF + 0x260..0x290` & `spF + 0x910..0x940`
    rw [← ptsToU128_pair_eq errBuf]
    have herr_spe :
        (ptsTo errBuf .full (leBytes128 (word128OfBytesLE bs48 0)) ∗
          ptsTo (errBuf + 16#64) .full (leBytes128 (word128OfBytesLE (bs48.drop 16) 0)) ∗
          ptsTo (errBuf + 32#64) .full (leBytes128 (word128OfBytesLE (bs48.drop 32) 0)) ∗
          (ptsTo errBuf .full bs48 -∗ SignalProtocolErrorAnyOwn m.Block errBuf .full)) ⊢
        SignalProtocolErrorAnyOwn m.Block errBuf .full := by
      have hp := (split_ptsTo_48_q3 errBuf hbs48).symm; dsimp only [ptsToU128] at hp
      rw [← sepConj_assoc, ← sepConj_assoc, sepConj_assoc (ptsTo errBuf _ _), hp]
      exact sepImp_mp_swap _ _
    refine reaches_apply_sub herr_spe
      (by dsimp only [ptsToU128]; simp only [sepConj_assoc]; sep_frame; exact Entails.rfl) ?_
    have herrs_own :
        (ptsToU64 (spF + 0x3a8#64) .full (BitVec.ofNat 64 errCap) ∗
          ptsToU64 (spF + 0x3b0#64) .full errBuf ∗
          ptsToU64 (spF + 0x3b8#64) .full 1#64 ∗
          SignalProtocolErrorAnyOwn m.Block errBuf .full ∗
          ptsToUninit (errBuf + 48#64) (48 * errCap - 48) ∗
          m.Block errBuf (48 * errCap)) ⊢
        B07ErrsVecOwn m.Block spF true := by
      dsimp only [B07ErrsVecOwn]
      refine Entails.trans ?_ (sepExists_intro _ errCap); refine Entails.trans ?_ (sepExists_intro _ errBuf)
      rw [pure_eq_emp ⟨by omega, hc63, h48_63, hbufNe, hbufAl, hbufBnd⟩, emp_sepConj]
      dsimp only [ptsToU64]; sep_perm
    refine reaches_apply_sub herrs_own
      (by dsimp only [ptsToU64]; simp only [sepConj_assoc]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_at (spF + 0x260#64) 16 ?_
    refine reaches_forget_at (spF + 0x270#64) 16 ?_
    refine reaches_forget_at (spF + 0x280#64) 16 ?_
    refine reaches_forget_at (spF + 0x910#64) 32 ?_
    refine reaches_forget_at (spF + 0x930#64) 16 ?_
    sep_rw [
      ← uninit_merge_off spF 0x270 8 8 0x278 16,
      ← uninit_merge_off spF 0x280 1 15 0x281 16,
      uninit_merge_off spF 0x3c0 0x550 32 0x910 0x570,
      uninit_merge_off spF 0x3c0 0x570 16 0x930 0x580,
      uninit_merge_off spF 0x3c0 0x580 0x130 0x940 0x6b0
    ]
    -- `b07Win2c5cAtom` (`+0x2c5c..+0x2cb8 -> +0x32a0`): allocate 17 B, construct `InvalidMessage`
    refine b07_with_rodata b07Win2c5cAtom 0x2c5c bug07Lanon20Atom (by decide) hlanon20
      (by sep_frame; exact Entails.rfl) (by decide) (by decide) ?_
    refine b07_with_rodata b07Win2c5cAtom 0x2c5c bug07Cst16Off40Atom (by decide) hcst40
      (by sep_frame; exact Entails.rfl) (by decide) (by decide) ?_
    refine reaches_with_sub bug07MdpAtom b07Win2c5cAtom 0x2c5c 0 hmdp hno_ven b07Win2c5cAtom_ok rfl
      (by sep_frame; exact Entails.rfl) fun hsub2c5c hven2c5c => ?_
    have _ := hsub2c5c; have _ := hven2c5c b07Win2c5cAtom.id 0x0; have _ := hven2c5c b07Win2c5cAtom.id 0xc
    sym_call (liftSubSymOk bug07MdpAtom.id b07Win2c5cAtom 0x2c5c
      (rust_no_alloc_shim_in_runtime_ctx hplR sdeps.runtimeCtx))
    have hcs_sn := ‹CalleeSavedPreserved _ _›
    sym_steps 2
    have h17_1 : 1 ≤ (BitVec.zeroExtend 64 (BitVec.truncate 32 17#64)).toNat := by decide
    have h17_max : (BitVec.zeroExtend 64 (BitVec.truncate 32 17#64)).toNat ≤ MAX_MALLOC_REQ := by decide
    have h17_al1 : (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 := by decide
    have h17_al2 : (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤
        (BitVec.zeroExtend 64 (BitVec.truncate 32 17#64)).toNat := by decide
    have hcp : synOpkProtocolOps.callPhys = 5500000 := rfl
    have hcs_o : synOpkProtocolOps.callSlots = 896 := rfl
    have h17_p : mallocPhysCost (BitVec.zeroExtend 64 (BitVec.truncate 32 17#64)).toNat ≤ pa3 := by
      change mallocPhysCost 17 ≤ pa3; omega
    have h17_s : mallocSlotsCost (BitVec.zeroExtend 64 (BitVec.truncate 32 17#64)).toNat ≤ sa3 := by
      change mallocSlotsCost 17 ≤ sa3; omega
    have halloc_ok := LibsignalBinary.Proofs.Runtime.AllocShims.rust_alloc_in_runtime_ctx m pa3 sa3 hplR sdeps.runtimeCtx hm
    sym_call (liftSubSymOk bug07MdpAtom.id b07Win2c5cAtom 0x2c5c halloc_ok)
    have hcs_a17 := ‹CalleeSavedPreserved _ _›
    sym_bind_regs rA17; let strPtr := rA17.x0
    rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 17#64)).toNat = 17 by decide]
    refine reaches_strip_alloc_pure (o := strPtr) (n := 17)
      (by sep_frame; exact Entails.rfl) fun hstr_ne _ hstr_bnd => ?_
    sym_branch hcbz_str
    · exact False.elim (hstr_ne (by simpa using hcbz_str))
    sep_rw [← uninit_merge strPtr 16 1 17]
    sym_steps; sym_bind_regs r32a0_inv
    have hsimd32_inv : SimdV10To15Eq rb0 r32a0_inv :=
      simd_after_call (simd_after_call hsimd2c5c hcs_sn) hcs_a17
    b07_exit_to ctx 0x32a0#64
    -- Materialize `spF + 0x281..0x290` (15 B) and pack `SignalProtocolErrorAnyOwn m.Block (spF + 0x260) .full`
    refine reaches_mat_uninit (spF + 0x281#64) 15 (by sep_frame; exact Entails.rfl) fun tail15 ht15 => ?_
    obtain ⟨_, htake16_len, htake16_eq⟩ := b07_lanon20_bytes_take16
    obtain ⟨_, hcst40_eq⟩ := b07_cst16_off40_bytes_eq
    rw [htake16_eq, hcst40_eq]
    refine reaches_apply_sub
      (b07_pack_invalid_msg_spe m.Block (spF + 0x260#64) strPtr
        (bug07Lanon20Atom.bytes.take 16) tail15 (by dsimp only [spF]; bv_omega)
        hstr_ne hstr_bnd htake16_len ht15)
      (by dsimp only [ptsToU64, ptsToU8]
          simp only [BitVec.add_assoc, BitVec.reduceAdd,
            show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 3#64)) = 3#8 from rfl,
            show BitVec.zeroExtend 64 (BitVec.truncate 32 17#64) = 17#64 from rfl,
            show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 100#64)) = 0x64#8 from rfl]
          sep_frame; exact Entails.rfl) ?_
    -- Forget dead `closureEnv` at `spF + 0x380..0x3a8`
    refine reaches_forget_u64 (spF + 0x380#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo (spF + 0x38c#64) 1 (by sep_frame; exact Entails.rfl) rfl ?_
    refine reaches_forget_u64 (spF + 0x390#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x398#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x3a0#64) _ (by sep_frame; exact Entails.rfl) ?_
    sep_rw [
      uninit_merge_off spF 0x290 0xf0 8 0x380 0xf8,
      uninit_merge_off spF 0x290 0xf8 4 0x388 0xfc,
      uninit_merge_off spF 0x290 0xfc 1 0x38c 0xfd,
      uninit_merge_off spF 0x290 0xfd 3 0x38d 0x100,
      uninit_merge_off spF 0x290 0x100 8 0x390 0x108,
      uninit_merge_off spF 0x290 0x108 8 0x398 0x110,
      uninit_merge_off spF 0x290 0x110 8 0x3a0 0x118
    ]
    exact Reaches.mono_pre (by sep_cancel)
      (b07_join_32a0 m a sdeps hplR hno_ven hmdp hm hvt hdrop_ss hdrop_spe
        (hasErr := true) (pa := pa3 - mallocPhysCost 17) (sa := sa3 - mallocSlotsCost 17)
        (r32 := r32a0_inv) (sdErr := sdErr) (Frame := Frame) (Out := Out)
        ha hid80 hsp0 hf_le (by omega) hrn hch_peers hv_peers hpeer hch_sess hser_bnd hser_ok
        (by omega) (by omega) rfl rfl
        (by dsimp only [r32a0_inv, resultOkNeg2Word]; decide)
        rfl rfl rfl rfl hsimd32_inv fun paFin saFin hpaF hsaF => hout paFin saFin (by omega) (by omega))

/-! ## 5. Full Mutated Closure & Outer `decrypt_prekey` Contracts for `Synthetic/Bug07` -/

set_option maxHeartbeats 600000 in
/-- Full closure contract (`bug07MdpAtom`) on `bug07DecPrekeyDom` / `bug07DecPrekeyEval`. -/
theorem bug07_mdp_closure_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) {abortPre : SepProp}
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmc_sym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hmdp : ctx ⊢ CodeAtomLoaded bug07MdpAtom pl)
    (hdppi : ctx ⊢ CodeAtomLoaded bug07DropPpiAtom pl)
    (htry_rec : ctx ⊢ CodeAtomLoaded bug07TryDecRecAtom pl)
    (hdrop_spe_code : ctx ⊢ CodeAtomLoaded bug07DropSpeAtom pl)
    (hdrop_spe_jt : ctx ⊢ RODataAtomLoaded bug07DropSpeJtAtom pl)
    (hlanon20 : ctx ⊢ RODataAtomLoaded bug07Lanon20Atom pl)
    (hcst40 : ctx ⊢ RODataAtomLoaded bug07Cst16Off40Atom pl)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hm : ctx ⊢ m.Ctx)
    (pext : CliExtProtocol onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps abortPre)
    (sdeps : CliExtStoresSpqr onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps cliStoresSpqrOps abortPre)
    (hpool : SynOpkPool onExit pl ctx m bug07ChainCloneId)
    (htry_dec : ∀ sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
      sd sm smAddrs msgType sessType sN sD rN rD tape pa sa,
      AbiCallOk onExit (pl.atomAddr bug07TryDecryptId) ctx
        (tryDecryptWithStateSpec m realCrypto.F realPqxdhPrims.K synOpkProtocolOps abortPre
          sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
          sd sm smAddrs msgType sessType sN sD rN rD tape pa sa))
    (hdrop_ss : ∀ ptr sd pa sa,
      AbiCallOk onExit (pl.atomAddr bug07DropSsId) ctx
        (dropGlueSessionStructureSpec m.Heap m.Block ptr sd pa sa m.freeStackNeed))
    (pollSretPtr futPtr cxPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr csprngPtr
      wakerVt nextPtr : BitVec 64)
    (dqCt dqR dqL dqSpk dqFs dqTape : Dfrac)
    (entries : FsPath → Option FsEntry) (pm : PreKeySignalMessage)
    (innerAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr bug07MdpAtom.id) ctx
      (mdpClosureSpecFor m synOpkProtocolOps cliStoresSpqrOps bug07Hops abortPre
        pollSretPtr futPtr cxPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr
        csprngPtr wakerVt nextPtr dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs
        rName rDev lName lDev chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape
        physAvail slotsAvail) := by
  have hdealloc_ok : ∀ ptr req pa' sa',
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (LibsignalBinary.Proofs.Cli.RatchetDrop1.freeBlockNoRefundSpec
          m.Heap m.Block ptr req pa' sa' m.freeStackNeed) :=
    fun ptr req pa' sa' => dealloc_no_refund_in_rt_ctx m ptr req pa' sa' hplR sdeps.runtimeCtx hm
  have hdrop_spe : ∀ ptr pa sa,
      AbiCallOk onExit (pl.atomAddr bug07DropSpeId) ctx
        (dropGlueSpeAnySpec m.Heap m.Block ptr pa sa m.freeStackNeed) :=
    fun ptr pa sa => b07_drop_spe_any_ok m ptr pa sa hno_ven hdrop_spe_code hdrop_spe_jt
      (fun p req => hdealloc_ok p req pa sa)
  rcases hpool with ⟨PoolHeap, hpool⟩
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [mdpClosureSpecFor, bug07Hops, BugInjection.Proofs.Computational.SynOpk.Ops.mkSynOpkHops]
  refine reaches_pure_4th fun ⟨hrx0, hrx1, hrx2, hs1, hs2, hs3, hf1, hf2, hf3, hcx1, hcx2, hcx3,
    hct1, hct2, hct3, hrm1, hrm2, hlc1, hlc2, hse1, hse2, hid1, hid2, hid80, hop1, hop2,
    hsp1, hsp2, hkp1, hkp2, hkp80, hcs1, hinner_addrs, _, hdom, hphys_av, hslots_av⟩ => ?_
  have _ := hkp80
  rcases hdom with ⟨hrn, _, _, _, _, _, _, _, _, _, hct_le, hv_sess, hv_peers,
    hch_peers, hch_sess, ⟨bs0, hget0, _, hdeser0⟩,
    ⟨sd, serBs, hload, hpeer, hprom_b, hprom_m, hrem_ik, hver_eq, hready, hshape,
      htry_err, hser_bnd, hser_ok⟩⟩
  have hdeser_b : ∀ bs,
      LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.dirGetOpt
        entries LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.sessionsDirBytes chSess
        (addressTextBytes rName rDev) = some bs →
      bs ≠ [] → cliStoresSpqrOps.sessDeserBounded bs := by
    intro bs hget _; rw [hget0] at hget; cases hget; exact hdeser0
  have heval_ok : bug07DecPrekeyEval entries pm rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape =
      .ok ([], chIdOwn, dirUpsert chIdPeers rName pm.identityKey.publicKey.serialize,
        chKpkOt, chKpkLr, chOpk, dirUpsert chSess (addressTextBytes rName rDev) serBs) := by
    unfold bug07DecPrekeyEval
    rw [hload]; dsimp only; rw [hser_ok]
  rw [heval_ok]
  dsimp only [LibsignalBinary.Proofs.Cli.HrmSpecs.HrmEval.isPanic, ↓reduceIte, MdpEnvOwn]
  let a : MdpArgs :=
    { pollSretPtr, futPtr, cxPtr, ctPtr, remoteAddrPtr := remotePtr, localAddrPtr := localPtr,
      sessionStorePtr := sessPtr, identityStorePtr := idPtr, preKeyStorePtr := opkPtr,
      signedPreKeyStorePtr := spkPtr, kyberPreKeyStorePtr := kpkPtr, csprngPtr, wakerVt }
  have ha : MdpArgsValid a :=
    ⟨hs1, hs2, hs3, hf1, hf2, hf3, hcx1, hcx2, hcx3, hct1, hct2, hct3, hrm1, hrm2, hlc1, hlc2,
     hse1, hse2, hid1, hid2, hop1, hop2, hsp1, hsp2, hkp1, hkp2, hcs1⟩
  apply Reaches.assert_pure
    (φ := messageDecryptPrekeyClosureStack m synOpkProtocolOps cliStoresSpqrOps ≤ rb0.sp.toNat)
    (by dsimp only [StackBelow]; sep_frame)
  intro hsp_ge
  have hrem_st : 3264 + (432 + tryDecryptStackNeed m synOpkProtocolOps +
      synOpkProtocolOps.callStack + cliStoresSpqrOps.pollStack +
      m.mallocStackNeed + m.freeStackNeed) ≤
      messageDecryptPrekeyClosureStack m synOpkProtocolOps cliStoresSpqrOps := by
    dsimp only [messageDecryptPrekeyClosureStack]; omega
  -- Budget arithmetic: Stages 1a + 1b + 2 + 3 fit comfortably inside `handshakeDecPrekey{Phys,Slots}`
  have hphys_tot :
      (mallocPhysCost 24 + cliStoresSpqrOps.sessPollPhys + mallocPhysCost 32 + cliStoresSpqrOps.pollPhys) +
      (mallocPhysCost 33 + synOpkProtocolOps.callPhys + SMALL_POOL_ENTRY_PHYS +
        amortizedSessionClonePhysCost sd) +
      tryDecryptPhysCost synOpkProtocolOps pm.message.ciphertext.length +
      (synOpkProtocolOps.callPhys + mallocPhysCost 17 + mallocPhysCost 32 +
        cliStoresSpqrOps.pollPhys + mallocPhysCost 32 + cliStoresSpqrOps.sessPollPhys) ≤
      handshakeDecPrekeyPhys synOpkProtocolOps cliStoresSpqrOps pm.serialized.length := by
    unfold handshakeDecPrekeyPhys
    have hcl_p := hready.2.2.1
    have htd_p := tryDecryptPhysCost_le_linear synOpkProtocolOps pm.message.ciphertext.length
    have hsp_p : SMALL_POOL_ENTRY_PHYS ≤ 4000000 := by decide
    have hm17 := mallocPhysCost_le_linear 17
    have hm24 := mallocPhysCost_le_linear 24
    have hm32 := mallocPhysCost_le_linear 32
    have hm33 := mallocPhysCost_le_linear 33
    omega
  have hslots_tot :
      (mallocSlotsCost 24 + cliStoresSpqrOps.sessPollSlots + mallocSlotsCost 32 + cliStoresSpqrOps.pollSlots) +
      (mallocSlotsCost 33 + synOpkProtocolOps.callSlots + SMALL_POOL_ENTRY_SLOTS +
        amortizedSessionCloneSlotsCost sd) +
      tryDecryptSlotsCost synOpkProtocolOps pm.message.ciphertext.length +
      (synOpkProtocolOps.callSlots + mallocSlotsCost 17 + mallocSlotsCost 32 +
        cliStoresSpqrOps.pollSlots + mallocSlotsCost 32 + cliStoresSpqrOps.sessPollSlots) ≤
      handshakeDecPrekeySlots synOpkProtocolOps cliStoresSpqrOps pm.serialized.length := by
    unfold handshakeDecPrekeySlots
    have hcl_s := hready.2.2.2.1
    have htd_s := tryDecryptSlotsCost_le_const synOpkProtocolOps pm.message.ciphertext.length
    have hsp_s : SMALL_POOL_ENTRY_SLOTS = 112 := rfl
    have hm17 := mallocSlotsCost_le_const 17
    have hm24 := mallocSlotsCost_le_const 24
    have hm32 := mallocSlotsCost_le_const 32
    have hm33 := mallocSlotsCost_le_const 33
    omega
  have hvec1_le_p : vecU8ClonePhysCost sd.localIdentityPublic ≤ amortizedSessionClonePhysCost sd := by
    unfold amortizedSessionClonePhysCost; omega
  have hvec1_le_s : vecU8CloneSlotsCost sd.localIdentityPublic ≤ amortizedSessionCloneSlotsCost sd := by
    unfold amortizedSessionCloneSlotsCost; omega
  let StaticFrame :=
    MdpWakerCtxOwn cxPtr wakerVt ∗
    DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
    DirOwn m.Block spkPtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗
    DirOwn m.Block kpkPtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full chKpkOt ∗
    DirOwn m.Block (kpkPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full chKpkLr ∗
    DirOwn m.Block opkPtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full chOpk
  refine Reaches.mono_pre (by dsimp only [StaticFrame, a]; sep_perm)
    (b07_stage1a_load_trust_ok m a abortPre
      (rem := messageDecryptPrekeyClosureStack m synOpkProtocolOps cliStoresSpqrOps)
      (pa := physAvail) (sa := slotsAvail) (dqCt := dqCt) (dqR := dqR) (dqFs := dqFs)
      (entries := entries) (pm := pm) (innerAddrs := innerAddrs) (rName := rName) (rDev := rDev)
      (chIdPeers := chIdPeers) (chSess := chSess) (sd := sd)
      (Frame := ptsToUninit pollSretPtr 48 ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
        CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ StaticFrame)
      hplR hno_ven hmc_sym hmc_code hmdp hvt hm sdeps ha hid80 hsp0 (by omega) (by omega)
      hrx0 hrx1 hrx2 hrn hv_sess hv_peers hdeser_b hload hpeer (by omega) (by omega)
      fun r0600 pa1 sa1 wD0 hsp1 hx9_1 hx19_1 hx23_1 hx27_1 hx28_1 hsimd1 hpa1 hsa1 => ?_)
  refine Reaches.mono_pre (by dsimp only [a]; sep_perm)
    (b07_stage1b_promote_and_init_ok m a PoolHeap abortPre
      (rb0 := rb0) (r0600 := r0600)
      (rem := messageDecryptPrekeyClosureStack m synOpkProtocolOps cliStoresSpqrOps - 3264)
      (pa1 := pa1) (sa1 := sa1) (wD0 := wD0) (dqCt := dqCt) (pm := pm) (innerAddrs := innerAddrs) (sd := sd)
      (Frame := ptsToUninit pollSretPtr 48 ∗ MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        CliAddressOwn m.Block localPtr dqL lName lDev ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        DirOwn m.Block (idPtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗
        fdCredit 1 ∗ fsEntries dqFs entries ∗ StaticFrame)
      hplR hno_ven hmc_sym hmc_code hmdp hdppi hm sdeps.runtimeCtx pext hpool ha hsp0 (by omega)
      (by omega) hprom_b hprom_m hrem_ik hshape hready.1 (by omega) (by omega)
      hsp1 hx9_1 hx19_1 hx23_1 hx27_1 hx28_1 hsimd1
      fun r1660 o1 paP1 saP1 hsp2 hx19_2 hx26_2 hsimd2 hpaP1 hsaP1 => ?_)
  refine Reaches.mono_pre (by dsimp only [a]; sep_perm)
    (b07_stage2_clone_and_try_ok m a PoolHeap
      (rb0 := rb0) (r1660 := r1660)
      (rem := messageDecryptPrekeyClosureStack m synOpkProtocolOps cliStoresSpqrOps - 3264)
      (paP1 := paP1) (saP1 := saP1) (o1 := o1) (nextPtr := nextPtr)
      (dqCt := dqCt) (dqR := dqR) (dqL := dqL) (dqTape := dqTape) (pm := pm) (innerAddrs := innerAddrs)
      (rName := rName) (lName := lName) (rDev := rDev) (lDev := lDev) (tape := tape) (sd := sd)
      (Frame := ptsToUninit pollSretPtr 48 ∗ MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        DirOwn m.Block (idPtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        fdCredit 1 ∗ fsEntries dqFs entries ∗ StaticFrame)
      hplR hno_ven hmc_sym hmc_code hmdp sdeps.runtimeCtx hpool htry_dec ha hsp0 (by omega)
      (by omega) hshape hready.1 hver_eq hinner_addrs hready.2.2.2.2.1 htry_err
      (by omega) (by omega) hsp2 hx19_2 hx26_2 hsimd2
      fun r2b10 sdErr w0 tail40 pa2 sa2 np' tp' hsp3 hx8_3 hx19_3 hx25_3 hx27_3 hx28_3 hsimd3 _ htl40 hpa2 hsa2 => ?_)
  refine Reaches.mono_post
    (fun pc' => sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    (Reaches.mono_pre (by dsimp only [a]; sep_perm)
      (b07_stage3_err_and_store_ok m a pext sdeps hplR hno_ven hmdp hm hvt hlog htry_rec
        hlanon20 hcst40 hdrop_ss hdrop_spe (rb0 := rb0) (r2b10 := r2b10)
        (rem := messageDecryptPrekeyClosureStack m synOpkProtocolOps cliStoresSpqrOps - 3264)
        (pa2 := pa2) (sa2 := sa2) (w0 := w0) (tail40 := tail40) (dqCt := dqCt) (dqR := dqR) (dqFs := dqFs)
        (entries := entries) (pm := pm) (innerAddrs := innerAddrs) (rName := rName) (rDev := rDev)
        (chIdPeers := chIdPeers) (chSess := chSess) (sd := sd) (sdErr := sdErr) (serBs := serBs)
        (Frame := CliAddressOwn m.Block localPtr dqL lName lDev ∗
          CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗ StaticFrame)
        (Out := ∃ₛ (paFin saFin : Nat) (np'' : BitVec 64) (tp'' : List (BitVec 8)),
          ⌜physAvail - handshakeDecPrekeyPhys synOpkProtocolOps cliStoresSpqrOps pm.serialized.length ≤ paFin ∧
            slotsAvail - handshakeDecPrekeySlots synOpkProtocolOps cliStoresSpqrOps pm.serialized.length ≤ saFin⌝ ∗
          MdpClosureReadyPost m pollSretPtr futPtr cxPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr
            spkPtr kpkPtr wakerVt np'' dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs (some [])
            rName rDev lName lDev chIdOwn
            (dirUpsert chIdPeers rName pm.identityKey.publicKey.serialize) chSpk
            chKpkOt chKpkLr chOpk (dirUpsert chSess (addressTextBytes rName rDev) serBs) tp'' paFin saFin)
        ha hid80 hsp0 (by omega) (by omega) hrn hch_peers hv_peers
        hpeer hch_sess hser_bnd hser_ok (by omega) (by omega)
        hsp3 hx8_3 hx19_3 hx25_3 hx27_3 hx28_3 hsimd3 htl40 fun paFin saFin hpaFin hsaFin => ?_))
  · rw [show messageDecryptPrekeyClosureStack m synOpkProtocolOps cliStoresSpqrOps - 3264 + 3264 =
      messageDecryptPrekeyClosureStack m synOpkProtocolOps cliStoresSpqrOps by omega]
    exact Entails.rfl
  · refine Entails.trans ?_ (sepExists_intro _ paFin)
    refine Entails.trans ?_ (sepExists_intro _ saFin)
    refine Entails.trans ?_ (sepExists_intro _ np')
    refine Entails.trans ?_ (sepExists_intro _ tp')
    refine pure_sepConj_intro_left ⟨by omega, by omega⟩ ?_
    dsimp only [MdpClosureReadyPost, MdpEnvOwn, StaticFrame, a]; sep_perm

/-- Outer `libsignal_cli_handshake::decrypt_prekey` contract (`bug07OuterAtom`) for `Synthetic/Bug07`,
matching `handshakeDecryptPrekeySpec m bug07Hops ...` with zero `CliHrmLoadedCtx` / `CliHrmPlacement`
dependency. -/
theorem bug07_decrypt_prekey_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (abortPre : SepProp)
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hdec_sym : pl.symAddr handshakeDecryptPrekeySym = pl.atomAddr bug07OuterAtom.id)
    (hmc_sym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (houter : ctx ⊢ CodeAtomLoaded bug07OuterAtom pl)
    (hmdp : ctx ⊢ CodeAtomLoaded bug07MdpAtom pl)
    (hdppi : ctx ⊢ CodeAtomLoaded bug07DropPpiAtom pl)
    (htry_rec : ctx ⊢ CodeAtomLoaded bug07TryDecRecAtom pl)
    (hdrop_spe_code : ctx ⊢ CodeAtomLoaded bug07DropSpeAtom pl)
    (hdrop_spe_jt : ctx ⊢ RODataAtomLoaded bug07DropSpeJtAtom pl)
    (hlanon20 : ctx ⊢ RODataAtomLoaded bug07Lanon20Atom pl)
    (hcst40 : ctx ⊢ RODataAtomLoaded bug07Cst16Off40Atom pl)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hm : ctx ⊢ m.Ctx)
    (pext : CliExtProtocol onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps abortPre)
    (sdeps : CliExtStoresSpqr onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps cliStoresSpqrOps abortPre)
    (hpool : SynOpkPool onExit pl ctx m bug07ChainCloneId)
    (htry_dec : ∀ sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
      sd sm smAddrs msgType sessType sN sD rN rD tape pa sa,
      AbiCallOk onExit (pl.atomAddr bug07TryDecryptId) ctx
        (tryDecryptWithStateSpec m realCrypto.F realPqxdhPrims.K synOpkProtocolOps abortPre
          sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
          sd sm smAddrs msgType sessType sN sD rN rD tape pa sa))
    (hdrop_ss : ∀ ptr sd pa sa,
      AbiCallOk onExit (pl.atomAddr bug07DropSsId) ctx
        (dropGlueSessionStructureSpec m.Heap m.Block ptr sd pa sa m.freeStackNeed))
    (hstack : handshakeDecPrekeyStack m synOpkProtocolOps cliStoresSpqrOps ≤ bug07Hops.hrmStack)
    (sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr : BitVec 64)
    (dqCt dqR dqL dqSpk dqFs dqTape dqSp : Dfrac)
    (entries : FsPath → Option FsEntry) (pm : PreKeySignalMessage)
    (innerAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr handshakeDecryptPrekeySym) ctx
      (handshakeDecryptPrekeySpec m bug07Hops abortPre
        sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr
        dqCt dqR dqL dqSpk dqFs dqTape dqSp entries pm innerAddrs rName rDev lName lDev
        chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail) := by
  have hcode' : ctx ⊢ CodeAtomLoaded handshakeDecryptPrekeyAtom (bug07OuterRemap.apply pl) :=
    ctx_codeAtomLoaded_of_checkTwin houter bug07OuterAtom_twin_ok
  have hmap_out : bug07OuterRemap.idMapsTo handshakeDecryptPrekeyAtom.id bug07OuterAtom.id = true := by decide
  have hmap_mdp : bug07OuterRemap.idMapsTo messageDecryptPrekeyClosureAtom.id bug07MdpAtom.id = true := by decide
  have hmap_wk : bug07OuterRemap.idMapsTo cleanHsWakerVtId bug07WakerVtId = true := by decide
  have hsym' : pl.symAddr handshakeDecryptPrekeySym =
      (bug07OuterRemap.apply pl).atomAddr handshakeDecryptPrekeyAtom.id := by
    rw [bug07OuterRemap.apply_idMapsTo_addr hmap_out]; exact hdec_sym
  have hv60' : (bug07OuterRemap.apply pl).veneerAt handshakeDecryptPrekeyAtom.id 0x60 = none := by
    rw [bug07OuterRemap.apply_idMapsTo_veneer hmap_out 0x60]; exact hno_ven _ _
  have hcl' : ∀ (pollSretPtr futPtr cxPtr csprngPtr : BitVec 64),
      AbiCallOk onExit ((bug07OuterRemap.apply pl).atomAddr messageDecryptPrekeyClosureAtom.id) ctx
        (mdpClosureSpecFor m synOpkProtocolOps cliStoresSpqrOps bug07Hops abortPre
          pollSretPtr futPtr cxPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr
          csprngPtr ((bug07OuterRemap.apply pl).atomAddr cleanHsWakerVtId) nextPtr
          dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs rName rDev lName lDev
          chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail) := by
    intro pollSretPtr futPtr cxPtr csprngPtr
    rw [bug07OuterRemap.apply_idMapsTo_addr hmap_mdp, bug07OuterRemap.apply_idMapsTo_addr hmap_wk]
    exact bug07_mdp_closure_ok m hplR hno_ven hmc_sym hmc_code hmdp hdppi htry_rec
      hdrop_spe_code hdrop_spe_jt hlanon20 hcst40 hvt hlog hm pext sdeps hpool htry_dec hdrop_ss
      pollSretPtr futPtr cxPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr
      csprngPtr (pl.atomAddr bug07WakerVtId) nextPtr dqCt dqR dqL dqSpk dqFs dqTape entries pm
      innerAddrs rName rDev lName lDev chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess
      tape physAvail slotsAvail
  exact outer_decrypt_prekey_564_ok (plCode := bug07OuterRemap.apply pl)
    m synOpkProtocolOps cliStoresSpqrOps bug07Hops abortPre
    sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr
    dqCt dqR dqL dqSpk dqFs dqTape dqSp entries pm innerAddrs rName rDev lName lDev
    chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail
    hsym' hcode' hv60' hcl'
    (by dsimp only [bug07Hops, BugInjection.Proofs.Computational.SynOpk.Ops.mkSynOpkHops,
          LibsignalBinary.Proofs.Cli.MainBridge8.defaultHrmModelOps,
          LibsignalBinary.Proofs.Cli.MainBridge8.concreteHrmModelOps]
        exact Nat.le_max_left _ _)
    (by dsimp only [bug07Hops, BugInjection.Proofs.Computational.SynOpk.Ops.mkSynOpkHops,
          LibsignalBinary.Proofs.Cli.MainBridge8.defaultHrmModelOps,
          LibsignalBinary.Proofs.Cli.MainBridge8.concreteHrmModelOps]
        exact Nat.le_max_left _ _)
    hstack

end BugInjection.Proofs.Computational.SynOpk.Bug07DecryptPrekey
