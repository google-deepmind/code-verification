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
public import BugInjection.Proofs.Computational.SynOpk.Bug06Witness
public import BugInjection.Proofs.Computational.SynOpk.Bug06Atoms
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol2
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
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a2
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3b1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyOuter

/-!
# Mutated `decrypt_prekey` Contract for `Synthetic/Bug06` (`SynOpk.Bug06DecryptPrekey`)

Verifies `Synthetic/Bug06`'s mutated `message_decrypt_prekey::{closure#0}` (`bug06MdpAtom`) and
outer `libsignal_cli_handshake::decrypt_prekey` (`bug06OuterAtom`) on the promoted-session
trust-skipping domain `bug06DecPrekeyDom` (`bug06Hops`), with zero dependence on monolithic
`CliHrmLoadedCtx` or `CliHrmPlacement`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace BugInjection.Proofs.Computational.SynOpk.Bug06DecryptPrekey

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved AbiSpec AbiCallOk
  CodeAtomLoaded StackBelow stackBelow_free_uninit Reaches ReachesAt emp regsOwn
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit fdCredit fsEntries
  emp_sepConj sepConj_emp sepConj_comm sepConj_assoc sepConj_mono sepConj_mono_left
  sepConj_mono_right sepConj_elim_left sepConj_elim_right sepExists_intro sepExists_elim
  sepExists_mono pure_sepConj_intro_left pure_sepConj_elim_left sepImp_intro sepImp_mp
  pers_dup ptsTo_append ptsToUninit_add bupd_frame_r
)
open AtomSep.ObjLink (AtomId CodeAtom LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (
  memcpyAtom memcpyUninitSpec memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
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
  vecNoneNicheWord resultOkNeg2Word RustVecU8Own RustVecU8SliceOwn RustVecVecU8Own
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
  PlRemap ctx_codeAtomLoaded_of_checkTwin abiCallOk_of_twin_entry
)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges handshakeDecryptPrekeySpec)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (handshakeDecryptPrekeySym)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  addressTextBytes CliAddressRef CliAddressOwn PreKeySignalMessageOwn
  PollReadyUnitResultOwn PollReadyVecResultOwn DirOwn CliHwStorageInv
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (BoxSliceRegsOwn PromoteMatchingResultOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (
  publicKeySerializeSpec_frameX16 publicKeySerializeSpec_frameX30
  cliAddressOwn_to_protocolAddressOwn protocolAddressOwn_to_cliAddressOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol2 (
  setSessionStateRawSpec_frameX16 setSessionStateRawSpec_frameX30
  sessionRecordPromoteMatchingSpec_frameX16 sessionRecordPromoteMatchingSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  sessionStoreVtAtom identityStoreVtAtom preKeyStoreVtAtom signedPreKeyStoreVtAtom
  kyberPreKeyStoreVtAtom loadSessionSym storeSessionSym saveIdentitySym
  loadSessionFutVtAtom saveIdentityFutVtAtom storeSessionFutVtAtom
  cliDropGlueGetIdentityClosureAtom StoresTraitVtablesLoaded noopRetSpec
  noopRetSpec_frameX16 noopRetSpec_frameX30 dirUpsert DirValidRead
  identitiesDirBytes sessionsDirBytes evalPeerIdentity evalLoadSession
  LoadSessionPollResultOwn PollReadyBoolResultOwn BoxedFuture24AddrOwn BoxedFuture32Ptr3Own
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (
  saveIdentitySpec storeSessionSpec boxed24AddrTraitSpec boxed32Ptr3TraitSpec
  saveIdentityPollSpec storeSessionPollSpec
  boxed24AddrTraitSpec_frameX16 boxed24AddrTraitSpec_frameX30
  boxed32Ptr3TraitSpec_frameX16 boxed32Ptr3TraitSpec_frameX30
  loadSessionPollSpec_frameX16 loadSessionPollSpec_frameX30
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
  leBytes128_word128_exact split_ptsTo_word64 split_ptsTo_word128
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
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  handshakeDecryptPrekeyAtom messageDecryptPrekeyClosureAtom dropGlueProcessPrekeyImplAtom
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
  BoxedFutRawOwn boxedFut24Addr_to_raw boxedFut32Ptr3_to_raw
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
  reaches_forget_argsBlock repack_tail36_3558
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a2 (uninit_merge_off)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3b1 (split_vec24_4_16_4)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 (
  regs_eq_of_fields cs_of_fields readSlice16_leBytes64_pair word64_leBytes64_pair_0
  word64_leBytes64_pair_8 zext128_trunc64 neg1_add1_ne_zero neg2_add2_ne_zero neg3_add3_ne_zero
  split_uninit reaches_pers_extract reaches_bupd_sub reaches_with_fut_vt sepImp_mp_swap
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
open BugInjection.Proofs.Computational.SynOpk.Bug06Witness (
  bug06DecPrekeyDom bug06DecPrekeyEval bug06Hops
)
open BugInjection.Proofs.Computational.SynOpk.Bug06Atoms (
  bug06OuterAtom bug06MdpAtom bug06WakerVtId bug06TryDecryptId bug06ChainCloneId bug06DropSsId
  bug06DropPpiId cleanHsDropSsId cleanHsWakerVtId bug06OuterRemap bug06OuterAtom_twin_ok
  b06Win0000Atom b06Win0000Atom_ok b06Win0204Atom b06Win0204Atom_ok
  b06Win0278Atom b06Win0278Atom_ok b06Win03f4Atom b06Win03f4Atom_ok
  b06Win05ecAtom b06Win05ecAtom_ok b06Win08d4Atom b06Win08d4Atom_ok
  b06Win1874Atom b06Win1874Atom_ok b06Win19c4Atom b06Win19c4Atom_ok
  b06Win1ca8Atom b06Win1ca8Atom_ok b06Win1d98Atom b06Win1d98Atom_ok
  b06Win1fc4Atom b06Win1fc4Atom_ok b06Win36acAtom b06Win36acAtom_ok
  b06Win37b8Atom b06Win37b8Atom_ok
)

attribute [local irreducible] CliHwStorageInv mallocPhysCost mallocSlotsCost
  amortizedSessionClonePhysCost amortizedSessionCloneSlotsCost RuntimeLoadedCtx

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  noopRetSpec_frameX16 noopRetSpec_frameX30
  boxed24AddrTraitSpec_frameX16 boxed24AddrTraitSpec_frameX30
  boxed32Ptr3TraitSpec_frameX16 boxed32Ptr3TraitSpec_frameX30
  loadSessionPollSpec_frameX16 loadSessionPollSpec_frameX30
  saveIdentityPollSpec_frameX16 saveIdentityPollSpec_frameX30
  storeSessionPollSpec_frameX16 storeSessionPollSpec_frameX30
  publicKeySerializeSpec_frameX16 publicKeySerializeSpec_frameX30
  sessionRecordPromoteMatchingSpec_frameX16 sessionRecordPromoteMatchingSpec_frameX30
  setSessionStateRawSpec_frameX16 setSessionStateRawSpec_frameX30
  amortizedProtoChainCloneSpec_frameX16 amortizedProtoChainCloneSpec_frameX30
  tryDecryptWithStateSpec_frameX16 tryDecryptWithStateSpec_frameX30
  dropGlueSessionStructureSpec_frameX16 dropGlueSessionStructureSpec_frameX30
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0
  word128OfBytesLE_leBytes128_pair_16 readSlice16_leBytes64_pair
  word64_leBytes64_pair_0 word64_leBytes64_pair_8 zext128_trunc64
  readSlice8_leBytes32_pair word32_leBytes32_pair_0 word32_leBytes32_pair_4

/-! ## 1. Narrow Helpers & Sub-Atom Combinators -/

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

private theorem b06_with_maxLog {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (subAtom : CodeAtom) (startOff : Nat) {ctx P R : SepProp} [SepPersistent ctx]
    {pc : BitVec 64} {post : BitVec 64 → SepProp}
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hperm : P ⊢ ctx ∗ R := by sep_frame; exact Entails.rfl)
    (hk : Reaches onExit pc
      (ctx ∗ ptsToU64
        ((shiftAtomPl pl bug06MdpAtom.id subAtom.id startOff).symAddr
          "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER") .discarded 0#64 ∗ R) post) :
    Reaches onExit pc P post := by
  refine reaches_pers_extract hlog hperm ?_
  dsimp only [MaxLogOffCtx, maxLogLevelFilterSym]; exact hk

@[local simp] private theorem leBytes128_word128_pair64 (x y : BitVec 64) :
    leBytes128 (word128OfBytesLE (leBytes64 x ++ leBytes64 y) 0) = leBytes64 x ++ leBytes64 y := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp), List.drop_zero,
    List.take_of_length_le (by simp)]

@[local simp] private theorem readSlice32_leBytes64_quad (a b c d : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b ++ (leBytes64 c ++ leBytes64 d)) 0 32 =
      leBytes64 a ++ leBytes64 b ++ (leBytes64 c ++ leBytes64 d) := by
  unfold AtomSep.Pure.readSlice leBytes64; rfl

@[local simp] private theorem word128_quad64_0 (a b c d : BitVec 64) :
    word128OfBytesLE (leBytes64 a ++ leBytes64 b ++ (leBytes64 c ++ leBytes64 d)) 0 =
      word128OfBytesLE (leBytes64 a ++ leBytes64 b) 0 := by
  have h : leBytes128
      (word128OfBytesLE (leBytes64 a ++ leBytes64 b ++ (leBytes64 c ++ leBytes64 d)) 0) =
      leBytes64 a ++ leBytes64 b := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp), List.drop_zero,
      List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  simpa only [AtomSep.Pure.word128OfBytesLE_leBytes128, leBytes128_word128_pair64]
    using congrArg (fun bs => word128OfBytesLE bs 0) h

@[local simp] private theorem word128_quad64_16 (a b c d : BitVec 64) :
    word128OfBytesLE (leBytes64 a ++ leBytes64 b ++ (leBytes64 c ++ leBytes64 d)) 16 =
      word128OfBytesLE (leBytes64 c ++ leBytes64 d) 0 := by
  have h : leBytes128
      (word128OfBytesLE (leBytes64 a ++ leBytes64 b ++ (leBytes64 c ++ leBytes64 d)) 16) =
      leBytes64 c ++ leBytes64 d := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp), List.drop_append_of_le_length (by simp)]
    change (List.drop 0 (leBytes64 c ++ leBytes64 d)).take 16 = leBytes64 c ++ leBytes64 d
    rw [List.drop_zero, List.take_of_length_le (by simp)]
  simpa only [AtomSep.Pure.word128OfBytesLE_leBytes128, leBytes128_word128_pair64]
    using congrArg (fun bs => word128OfBytesLE bs 0) h

@[local simp] private theorem word128_quad64_0_r (a b c d : BitVec 64) :
    word128OfBytesLE (leBytes64 a ++ (leBytes64 b ++ (leBytes64 c ++ leBytes64 d))) 0 =
      word128OfBytesLE (leBytes64 a ++ leBytes64 b) 0 := by
  simpa only [List.append_assoc] using word128_quad64_0 a b c d

@[local simp] private theorem word128_quad64_16_r (a b c d : BitVec 64) :
    word128OfBytesLE (leBytes64 a ++ (leBytes64 b ++ (leBytes64 c ++ leBytes64 d))) 16 =
      word128OfBytesLE (leBytes64 c ++ leBytes64 d) 0 := by
  simpa only [List.append_assoc] using word128_quad64_16 a b c d

@[local simp] private theorem setWidth64_append64 (b a : BitVec 64) :
    BitVec.setWidth 64 (b ++ a) = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_append]; simp [hi]

@[local simp] private theorem truncate64_append64 (b a : BitVec 64) :
    (b ++ a).truncate 64 = a := setWidth64_append64 b a

@[local simp] private theorem leBytes128_append64 (b a : BitVec 64) :
    leBytes128 (b ++ a) = leBytes64 a ++ leBytes64 b := by
  have h : word128OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = b ++ a := by simp
  rw [← h, leBytes128_word128_pair64]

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

macro "b06_exit_to " c:term:max targetOff:term : tactic =>
  `(tactic| (apply exit_sub bug06MdpAtom.id $c $targetOff
             on_goal 1 => (dsimp only [shiftAtomPl, shiftAtomAddr]
                           simp only [BEq.rfl, ↓reduceIte, BitVec.sub_eq_add_neg,
                             BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
                           first | rfl | bv_omega)))

private theorem b06_relocHead_sessionRecordRawOwn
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

private theorem split_bs360 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 360) :
    ptsTo p .full bs =
      (ptsToU64 p .full (word64OfBytesLE bs 0) ∗
        ptsTo (p + 8#64) .full ((bs.drop 8).take 40) ∗
        ptsTo (p + 48#64) .full (bs.drop 48)) := by
  rw [split_ptsTo_word64 p (n := 352) (by omega)]
  have hdrop : bs.drop 8 = (bs.drop 8).take 40 ++ bs.drop 48 := by
    conv_lhs => rw [← List.take_append_drop 40 (bs.drop 8)]
    rw [List.drop_drop]
  have ht40 : ((bs.drop 8).take 40).length = 40 := by simp [h]
  have hd312 : (bs.drop 48).length = 312 := by simp [h]
  conv_lhs => rw [hdrop]
  rw [ptsTo_append (addr := p + 8#64) (by rw [ht40, hd312]; decide), ht40,
    show (p + 8#64) + BitVec.ofNat 64 40 = p + 48#64 by bv_omega]

private theorem publicKey_serialize_len (pk : PublicKey) : pk.serialize.length = 33 := by
  unfold PublicKey.serialize
  simp [pk.bytes.toList_length]

private theorem cliAddressOwn_split_ref (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (dq : Dfrac) (nm : List (BitVec 8)) (dv : BitVec 8) :
    CliAddressOwn block p dq nm dv ⊢
      ∃ₛ pad7 : List (BitVec 8), ⌜pad7.length = 7⌝ ∗
        CliAddressRef block p dq nm dv ∗ ptsTo (p + 25#64) dq pad7 := by
  unfold CliAddressOwn CliAddressRef
  refine sepExists_elim fun pad7 => pure_sepConj_elim_left fun ⟨h32, h7⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ pad7)
  rw [pure_eq_emp h7, emp_sepConj, pure_eq_emp h32, emp_sepConj]; sep_perm

private theorem cliAddressOwn_of_ref (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (dq : Dfrac) (nm : List (BitVec 8)) (dv : BitVec 8)
    {pad7 : List (BitVec 8)} (h7 : pad7.length = 7) :
    CliAddressRef block p dq nm dv ∗ ptsTo (p + 25#64) dq pad7 ⊢
      CliAddressOwn block p dq nm dv := by
  unfold CliAddressRef CliAddressOwn
  refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ⌜p.toNat + 32 ≤ 2 ^ 64⌝ ∗ _)
    (pure_sepConj_elim_left fun h32 => ?_)
  refine Entails.trans ?_ (sepExists_intro _ pad7)
  rw [pure_eq_emp ⟨h32, h7⟩, emp_sepConj]; sep_perm

private theorem fold_mdpArgsBlock_q (pl : LinkPlacement) (p : BitVec 64) (a : MdpArgs) :
    (ptsTo p .full (leBytes64 a.ctPtr ++ leBytes64 a.remoteAddrPtr) ∗
      ptsTo (p + 0x10#64) .full (leBytes64 a.localAddrPtr ++ leBytes64 a.sessionStorePtr) ∗
      ptsTo (p + 0x20#64) .full (leBytes64 (pl.atomAddr sessionStoreVtAtom.id) ++ leBytes64 a.identityStorePtr) ∗
      ptsTo (p + 0x30#64) .full (leBytes64 (pl.atomAddr identityStoreVtAtom.id) ++ leBytes64 a.preKeyStorePtr) ∗
      ptsTo (p + 0x40#64) .full (leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++ leBytes64 a.signedPreKeyStorePtr) ∗
      ptsTo (p + 0x50#64) .full (leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 a.kyberPreKeyStorePtr) ∗
      ptsTo (p + 0x60#64) .full (leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id) ++ leBytes64 a.csprngPtr)) =
      MdpArgsBlock pl p a := by
  dsimp only [MdpArgsBlock]
  rw [← ptsToU64_pair_eq p, ← ptsToU64_pair_eq (p + 0x10#64), ← ptsToU64_pair_eq (p + 0x20#64),
    ← ptsToU64_pair_eq (p + 0x30#64), ← ptsToU64_pair_eq (p + 0x40#64),
    ← ptsToU64_pair_eq (p + 0x50#64), ← ptsToU64_pair_eq (p + 0x60#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

/-! ## 2. Stage 1: Entry (`+0x0000`) -> `load_session` -> `promote_matching_session` (`+0x1874`) -/

set_option maxHeartbeats 600000 in
private theorem b06_stage1_front_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (a : MdpArgs) (abortPre : SepProp)
    {rb0 : MachineRegs} {rem pa sa : Nat}
    {dqCt dqR dqFs : Dfrac} {entries : FsPath → Option FsEntry}
    {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {chSess : DirChanges}
    {sd : ProtoSessionData} {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmc_sym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hmdp : ctx ⊢ CodeAtomLoaded bug06MdpAtom pl)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl)
    (hm : ctx ⊢ m.Ctx)
    (pext : CliExtProtocol onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps abortPre)
    (sdeps : CliExtStoresSpqr onExit pl ctx m realCrypto.F realPqxdhPrims.K
      synOpkProtocolOps cliStoresSpqrOps abortPre)
    (ha : MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0)
    (hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem : 3312 + 208 + synOpkProtocolOps.callStack + cliStoresSpqrOps.pollStack +
      m.mallocStackNeed + m.freeStackNeed ≤ rem)
    (hrx0 : rb0.x0 = a.pollSretPtr) (hrx1 : rb0.x1 = a.futPtr) (hrx2 : rb0.x2 = a.cxPtr)
    (hrn : rName.length ≤ 8180)
    (hdvr_s : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.DirValidRead
      entries LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.sessionsDirBytes chSess
      (addressTextBytes rName rDev))
    (hdeser_b : ∀ bs,
      LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.dirGetOpt
        entries LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.sessionsDirBytes chSess
        (addressTextBytes rName rDev) = some bs →
      bs ≠ [] → cliStoresSpqrOps.sessDeserBounded bs)
    (hload : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalLoadSession
      cliStoresSpqrOps.sessDec entries chSess rName rDev = some (some ([], some sd)))
    (hprom_b : synOpkProtocolOps.promoteMatchingBounded [] (some sd))
    (hprom_m : synOpkProtocolOps.promoteMatch [] (some sd) pm.messageVersion.toNat
      pm.baseKey.serialize = some (true, [], some sd))
    (hpa : mallocPhysCost 24 + cliStoresSpqrOps.sessPollPhys + mallocPhysCost 33 +
      synOpkProtocolOps.callPhys ≤ pa)
    (hsa : mallocSlotsCost 24 + cliStoresSpqrOps.sessPollSlots + mallocSlotsCost 33 +
      synOpkProtocolOps.callSlots ≤ sa)
    (hcont : ∀ (r1 : MachineRegs) (pa1 sa1 : Nat),
      r1.sp = rb0.sp - 0xcf0#64 → r1.x19 = a.futPtr → r1.x26 = a.pollSretPtr →
      r1.x10 = a.remoteAddrPtr → r1.x25 = a.ctPtr + 0xc8#64 →
      r1.x24.truncate 32 = 0#32 → r1.x23.truncate 32 = 2#32 → r1.x11 = (-2#64 : BitVec 64) →
      SimdV10To15Eq rb0 r1 →
      pa - (mallocPhysCost 24 + cliStoresSpqrOps.sessPollPhys + mallocPhysCost 33 +
        synOpkProtocolOps.callPhys) ≤ pa1 →
      sa - (mallocSlotsCost 24 + cliStoresSpqrOps.sessPollSlots + mallocSlotsCost 33 +
        synOpkProtocolOps.callSlots) ≤ sa1 →
      let spF := rb0.sp - 0xcf0#64
      Reaches onExit (pl.atomAddr bug06MdpAtom.id + 0x1874#64)
        (ctx ∗ regsOwn r1 ∗ StackBelow spF (rem - 3312) ∗
          MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
          SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd) ∗
          ptsToUninit a.futPtr 0x70 ∗
          ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗
          ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
          ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
          ptsToUninit spF 0xb0 ∗
          ptsToU64 (spF + 0xb0#64) .full a.cxPtr ∗
          ptsToUninit (spF + 0xb8#64) 0xbc8 ∗
          MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
          DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
          fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa1 sa1 ∗ Frame) post) :
    Reaches onExit (pl.atomAddr bug06MdpAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp rem ∗
        MdpFutureInitOwn pl a.futPtr a.ctPtr a.remoteAddrPtr a.localAddrPtr
          a.sessionStorePtr a.identityStorePtr a.preKeyStorePtr a.signedPreKeyStorePtr
          a.kyberPreKeyStorePtr a.csprngPtr ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
        DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa sa ∗ Frame) post := by
  let spF := rb0.sp - 0xcf0#64
  have hrem_eq : rem = 3312 + (rem - 3312) := by omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hspF_bnd : spF.toNat + 0xc80 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hfut_bnd : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hct_bnd : a.ctPtr.toNat + 248 ≤ 2 ^ 64 := ha.2.2.2.2.2.2.2.2.2.2.2.1
  have hfut_e0_nz : a.futPtr + 0xe0#64 ≠ 0#64 := by bv_omega
  have hfut_e0_al : (a.futPtr + 0xe0#64).toNat % 8 = 0 := by
    have := ha.2.2.2.2.1; bv_omega
  have hfut_e0_368 : (a.futPtr + 0xe0#64).toNat + 368 ≤ 2 ^ 64 := by bv_omega
  have h3f0_al : (spF + 0x3f0#64).toNat % 8 = 0 := by bv_omega
  have h3f0_368 : (spF + 0x3f0#64).toNat + 368 ≤ 2 ^ 64 := by bv_omega
  have h3f0_16 : (spF + 0x3f0#64).toNat + 16 ≤ 2 ^ 64 := by bv_omega
  have hmem_ok : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs) :=
    fun dq bs => memcpy_uninit_of_code dq bs hmc_sym hmc_code
  have hdealloc_ok : ∀ ptr req pa' sa',
      AbiCallOk onExit (pl.symAddr VerifiedLibraries.RustStd.rustDeallocSym) ctx
        (LibsignalBinary.Proofs.Cli.RatchetDrop1.freeBlockNoRefundSpec
          m.Heap m.Block ptr req pa' sa' m.freeStackNeed) :=
    fun ptr req pa' sa' => dealloc_no_refund_in_rt_ctx m ptr req pa' sa' hplR sdeps.runtimeCtx hm
  -- Unpack `MdpFutureInitOwn` and `CliAddressOwn`
  dsimp only [MdpFutureInitOwn]
  sep_rw [cliAddressOwn_split_ref m.Block a.remoteAddrPtr dqR rName rDev]
  sym_open_inv as ⟨rPad7, hrPad7⟩
  have hinit_q :
      (ptsToU64 a.futPtr .full a.ctPtr ∗ ptsToU64 (a.futPtr + 0x08#64) .full a.remoteAddrPtr ∗
        ptsToU64 (a.futPtr + 0x10#64) .full a.localAddrPtr ∗
        ptsToU64 (a.futPtr + 0x18#64) .full a.sessionStorePtr ∗
        ptsToU64 (a.futPtr + 0x20#64) .full (pl.atomAddr sessionStoreVtAtom.id) ∗
        ptsToU64 (a.futPtr + 0x28#64) .full a.identityStorePtr ∗
        ptsToU64 (a.futPtr + 0x30#64) .full (pl.atomAddr identityStoreVtAtom.id) ∗
        ptsToU64 (a.futPtr + 0x38#64) .full a.preKeyStorePtr ∗
        ptsToU64 (a.futPtr + 0x40#64) .full (pl.atomAddr preKeyStoreVtAtom.id) ∗
        ptsToU64 (a.futPtr + 0x48#64) .full a.signedPreKeyStorePtr ∗
        ptsToU64 (a.futPtr + 0x50#64) .full (pl.atomAddr signedPreKeyStoreVtAtom.id) ∗
        ptsToU64 (a.futPtr + 0x58#64) .full a.kyberPreKeyStorePtr ∗
        ptsToU64 (a.futPtr + 0x60#64) .full (pl.atomAddr kyberPreKeyStoreVtAtom.id) ∗
        ptsToU64 (a.futPtr + 0x68#64) .full a.csprngPtr) =
      (ptsTo a.futPtr .full (leBytes64 a.ctPtr ++ leBytes64 a.remoteAddrPtr) ∗
        ptsTo (a.futPtr + 0x10#64) .full (leBytes64 a.localAddrPtr ++ leBytes64 a.sessionStorePtr) ∗
        ptsTo (a.futPtr + 0x20#64) .full
          (leBytes64 (pl.atomAddr sessionStoreVtAtom.id) ++ leBytes64 a.identityStorePtr) ∗
        ptsTo (a.futPtr + 0x30#64) .full
          (leBytes64 (pl.atomAddr identityStoreVtAtom.id) ++ leBytes64 a.preKeyStorePtr) ∗
        ptsTo (a.futPtr + 0x40#64) .full
          (leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++ leBytes64 a.signedPreKeyStorePtr) ∗
        ptsTo (a.futPtr + 0x50#64) .full
          (leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 a.kyberPreKeyStorePtr) ∗
        ptsTo (a.futPtr + 0x60#64) .full
          (leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id) ++ leBytes64 a.csprngPtr)) := by
    have hf := (fold_mdpArgsBlock_q pl a.futPtr a).symm
    dsimp only [MdpArgsBlock] at hf; exact hf
  have h70_split : ptsToUninit (a.futPtr + 0x70#64) 0x250 =
      (ptsToUninit (a.futPtr + 0x70#64) 32 ∗ ptsToUninit (a.futPtr + 0x90#64) 32 ∗
        ptsToUninit (a.futPtr + 0xb0#64) 32 ∗ ptsToUninit (a.futPtr + 0xd0#64) 16 ∗
        ptsToUninit (a.futPtr + 0xe0#64) 0x170 ∗ ptsToUninit (a.futPtr + 0x250#64) 0x70) := by
    rw [split_uninit (a.futPtr + 0x70#64) 32 0x230 0x250,
      show (a.futPtr + 0x70#64) + 32#64 = a.futPtr + 0x90#64 by bv_omega,
      split_uninit (a.futPtr + 0x90#64) 32 0x210 0x230,
      show (a.futPtr + 0x90#64) + 32#64 = a.futPtr + 0xb0#64 by bv_omega,
      split_uninit (a.futPtr + 0xb0#64) 32 0x1f0 0x210,
      show (a.futPtr + 0xb0#64) + 32#64 = a.futPtr + 0xd0#64 by bv_omega,
      split_uninit (a.futPtr + 0xd0#64) 16 0x1e0 0x1f0,
      show (a.futPtr + 0xd0#64) + 16#64 = a.futPtr + 0xe0#64 by bv_omega,
      split_uninit (a.futPtr + 0xe0#64) 0x170 0x70 0x1e0,
      show (a.futPtr + 0xe0#64) + 0x170#64 = a.futPtr + 0x250#64 by bv_omega]
  have h2c1_split : ptsToUninit (a.futPtr + 0x2c1#64) 0x517 =
      (ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗ ptsToUninit (a.futPtr + 0x2c8#64) 8 ∗
        ptsToUninit (a.futPtr + 0x2d0#64) 8 ∗ ptsToUninit (a.futPtr + 0x2d8#64) 0x500) := by
    rw [split_uninit (a.futPtr + 0x2c1#64) 7 0x510 0x517,
      show (a.futPtr + 0x2c1#64) + 7#64 = a.futPtr + 0x2c8#64 by bv_omega,
      split_uninit (a.futPtr + 0x2c8#64) 8 0x508 0x510,
      show (a.futPtr + 0x2c8#64) + 8#64 = a.futPtr + 0x2d0#64 by bv_omega,
      split_uninit (a.futPtr + 0x2d0#64) 8 0x500 0x508,
      show (a.futPtr + 0x2d0#64) + 8#64 = a.futPtr + 0x2d8#64 by bv_omega]
  sep_rw [Entails.of_eq hinit_q, Entails.of_eq h70_split, Entails.of_eq h2c1_split]
  -- Extract `sessionStoreVt[+0x18]` and `loadSessionFutVt`
  refine reaches_pers_extract (vt_load_session_of hvt) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_fut_vt sdeps.vt_load_session (by sep_frame; exact Entails.rfl) ?_
  -- Enter `b06Win0000Atom` at `+0x0000`
  rw [show pl.atomAddr bug06MdpAtom.id = pl.atomAddr bug06MdpAtom.id + 0#64 by bv_omega]
  refine reaches_with_sub bug06MdpAtom b06Win0000Atom 0x0000 0 hmdp hno_ven b06Win0000Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode0 _ => ?_
  have _ := hcode0
  rw [regs_eq_of_fields rb0 { rb0 with x0 := a.pollSretPtr, x1 := a.futPtr, x2 := a.cxPtr }
    (h0 := hrx0) (h1 := hrx1) (h2 := hrx2), hrem_eq]
  sym_stack_alloc 3312
  sym_steps to 0x118
  simp only [truncate64_append64]
  sym_steps to 0x11c
  have hsp_norm : (rb0.sp - 112#64) - 3200#64 = spF := by dsimp only [spF]; bv_omega
  rw [hsp_norm]
  -- Call `load_session` via `blr x8`
  sym_step
  sym_bind_regs rL0
  have hsimd0 : SimdV10To15Eq rb0 rL0 := simdV10To15Eq_upd (simdV10To15Eq_refl rb0)
  refine reaches_blr_call (rb := rL0) (cap := rem - 3312)
    (nextPc := (shiftAtomPl pl bug06MdpAtom.id b06Win0000Atom.id 0x0000).atomAddr b06Win0000Atom.id + 0x120#64)
    (liftSubSymOk bug06MdpAtom.id b06Win0000Atom 0x0000
      (sdeps.load_session_ok a.sessionStorePtr a.remoteAddrPtr pa sa))
    hspF_al rfl (by dsimp [LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs.loadSessionSpec,
      LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs.boxed24AddrTraitSpec]; omega)
    (by
      dsimp only [rL0, LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs.loadSessionSpec,
        LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs.boxed24AddrTraitSpec]
      rw [pure_eq_emp ⟨rfl, rfl, by omega, by omega⟩, emp_sepConj]
      sep_frame; exact Entails.rfl)
    fun rL1 hcsL1 => ?_
  dsimp only [LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs.loadSessionSpec,
    LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs.boxed24AddrTraitSpec]
  sym_open_inv as ⟨hlVt⟩
  have hsimd1 : SimdV10To15Eq rb0 rL1 := simdV10To15Eq_step hsimd0 hcsL1
  -- Split `spF + 0x3f0` (368 B) for `load_session::poll`
  have hsp_for_poll : ptsToUninit (spF + 8#64) 3192 =
      (ptsToUninit (spF + 8#64) 0x3e8 ∗ ptsToUninit (spF + 0x3f0#64) 368 ∗
        ptsToUninit (spF + 0x560#64) 0x720) := by
    rw [split_uninit (spF + 8#64) 0x3e8 0x890 3192,
      show (spF + 8#64) + 0x3e8#64 = spF + 0x3f0#64 by bv_omega,
      split_uninit (spF + 0x3f0#64) 368 0x720 0x890,
      show (spF + 0x3f0#64) + 368#64 = spF + 0x560#64 by bv_omega]
  sep_rw [Entails.of_eq hsp_for_poll]
  rw [regs_eq_of_fields rL1
    { rL1 with sp := spF, x1 := pl.atomAddr loadSessionFutVtAtom.id, x19 := a.futPtr,
               x24 := spF + 0x380#64, x25 := a.cxPtr, x26 := a.pollSretPtr, x28 := spF + 0x220#64 }
    (hsp := hcsL1.sp_eq) (h1 := hlVt) (h19 := hcsL1.x19_eq) (h24 := hcsL1.x24_eq)
    (h25 := hcsL1.x25_eq) (h26 := hcsL1.x26_eq) (h28 := hcsL1.x28_eq)]
  sym_steps to 0x138
  sym_step
  sym_bind_regs rP0
  -- Call `load_session::poll` via `blr x9`
  refine reaches_blr_call (rb := rP0) (cap := rem - 3312)
    (nextPc := (shiftAtomPl pl bug06MdpAtom.id b06Win0000Atom.id 0x0000).atomAddr b06Win0000Atom.id + 0x13c#64)
    (liftSubAtomOk bug06MdpAtom.id b06Win0000Atom 0x0000
      (sdeps.poll_load_session_ok (spF + 0x3f0#64) rL1.x0 a.sessionStorePtr a.remoteAddrPtr
        .full dqR dqFs entries chSess rName rDev
        (pa - mallocPhysCost 24) (sa - mallocSlotsCost 24)))
    hspF_al rfl (by dsimp [LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs.loadSessionPollSpec]; omega)
    (by
      dsimp only [rP0, LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs.loadSessionPollSpec]
      rw [pure_eq_emp ⟨rfl, rfl, h3f0_al, h3f0_368, hrn, hdvr_s, hdeser_b, by omega, by omega⟩,
        emp_sepConj]
      sep_frame; exact Entails.rfl)
    fun rP1 hcsP1 => ?_
  dsimp only [LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs.loadSessionPollSpec]
  sym_open_inv as ⟨paP, saP, hpaP, hsaP⟩
  have hsimd2 : SimdV10To15Eq rb0 rP1 := simdV10To15Eq_step (simdV10To15Eq_upd hsimd1) hcsP1
  rw [regs_eq_of_fields rP1
    { rP1 with sp := spF, x19 := a.futPtr, x20 := spF + 0x3f0#64, x24 := spF + 0x380#64,
               x25 := a.cxPtr, x26 := a.pollSretPtr, x28 := spF + 0x220#64 }
    (hsp := hcsP1.sp_eq) (h19 := hcsP1.x19_eq) (h20 := hcsP1.x20_eq)
    (h24 := hcsP1.x24_eq) (h25 := hcsP1.x25_eq) (h26 := hcsP1.x26_eq)
    (h28 := hcsP1.x28_eq)]
  -- Relocate `LoadSessionPollResultOwn` (`SessionRecordRawOwn`) from `spF + 0x3f0` to `a.futPtr + 0xe0`
  rw [hload]; dsimp only [LoadSessionPollResultOwn]
  sep_rw [b06_relocHead_sessionRecordRawOwn m.Block [] (some sd)
    (spF + 0x3f0#64) (a.futPtr + 0xe0#64) hfut_e0_368]
  sym_open_inv as ⟨srW0, srBs360, hsrW0, hsr360⟩
  sep_rw [Entails.of_eq (split_bs360 ((spF + 0x3f0#64) + 8#64) hsr360)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hsr40 : ((srBs360.drop 8).take 40).length = 40 := by simp [hsr360]
  have hsr312 : (srBs360.drop 48).length = 312 := by simp [hsr360]
  sep_rw [Entails.of_eq (split_tail40_for_exit (spF + 0x400#64) hsr40)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps
  sym_branch hbr_sr3; swap
  · exact False.elim (neg3_add3_ne_zero hsrW0.2.2 (by simpa using hbr_sr3))
  sym_bind_regs r204
  have hsimd3 : SimdV10To15Eq rb0 r204 := simdV10To15Eq_upd hsimd2
  b06_exit_to ctx 0x0204#64
  -- Prepare `spF + 0xe8` (312 B) and `spF + 0x220` (36 B) for `b06Win0204Atom`
  have hsp_lo : ptsToUninit (spF + 8#64) 0x3e8 =
      (ptsToUninit (spF + 8#64) 0xe0 ∗ ptsToUninit (spF + 0xe8#64) 312 ∗
        ptsToUninit (spF + 0x220#64) 32 ∗ ptsToUninit (spF + 0x240#64) 4 ∗
        ptsToUninit (spF + 0x244#64) 0x1ac) := by
    rw [split_uninit (spF + 8#64) 0xe0 0x308 0x3e8,
      show (spF + 8#64) + 0xe0#64 = spF + 0xe8#64 by bv_omega,
      split_uninit (spF + 0xe8#64) 312 0x1d0 0x308,
      show (spF + 0xe8#64) + 312#64 = spF + 0x220#64 by bv_omega,
      split_uninit (spF + 0x220#64) 32 0x1b0 0x1d0,
      show (spF + 0x220#64) + 32#64 = spF + 0x240#64 by bv_omega,
      split_uninit (spF + 0x240#64) 4 0x1ac 0x1b0,
      show (spF + 0x240#64) + 4#64 = spF + 0x244#64 by bv_omega]
  sep_rw [Entails.of_eq hsp_lo]
  refine reaches_with_fut_vt sdeps.vt_load_session (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_sub bug06MdpAtom b06Win0204Atom 0x0204 0 hmdp hno_ven b06Win0204Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode204 hven204 => ?_
  have _ := hcode204; have _ := hven204 b06Win0204Atom.id 0x28; have _ := hven204 b06Win0204Atom.id 0x54
  sym_steps to 0x28
  sym_call (liftSubSymOk bug06MdpAtom.id b06Win0204Atom 0x0204
    (hmem_ok .full (srBs360.drop 48)))
  have hcsMc1 := ‹CalleeSavedPreserved _ _›
  sym_bind_regs rMc1
  have hsimd4 : SimdV10To15Eq rb0 rMc1 := simd_after_call hsimd3 hcsMc1
  -- Drop `lFutPtr` (noop drop + `__rust_dealloc(24, 8)`)
  refine reaches_bupd_sub (boxedFut24Addr_to_raw m.Block rL1.x0 a.sessionStorePtr a.remoteAddrPtr 1#8)
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨hfp_nz, hfp_al, hfp_24⟩
  sym_steps
  sym_bind_regs rPreD
  have hjoin248 : ∀ (rD : MachineRegs),
      CalleeSavedPreserved rPreD rD →
      Reaches onExit ((shiftAtomPl pl bug06MdpAtom.id b06Win0204Atom.id 0x0204).atomAddr
          b06Win0204Atom.id + 0x44#64)
        ((CodeAtomLoaded b06Win0204Atom (shiftAtomPl pl bug06MdpAtom.id b06Win0204Atom.id 0x0204) ∗ ctx) ∗
          regsOwn rD ∗ StackBelow spF (rem - 3312) ∗
          ptsToU64 (pl.atomAddr loadSessionFutVtAtom.id) .discarded
            (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id) ∗
          ptsToU64 (pl.atomAddr loadSessionFutVtAtom.id + 0x08#64) .discarded 24#64 ∗
          ptsToU64 (pl.atomAddr loadSessionFutVtAtom.id + 0x10#64) .discarded 8#64 ∗
          ptsToU64 (pl.atomAddr loadSessionFutVtAtom.id + 0x18#64) .discarded
            (pl.atomAddr LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.loadSessionPollAtom.id) ∗
          ptsToUninit rL1.x0 24 ∗ m.Block rL1.x0 24 ∗ m.Heap paP saP ∗
          ptsTo (spF + 0xe8#64) .full (srBs360.drop 48) ∗
          ptsTo (spF + 0x220#64) .full
            (leBytes128 (word128OfBytesLE (((srBs360.drop 8).take 40).drop 4) 0) ++
              leBytes128 (word128OfBytesLE (((srBs360.drop 8).take 40).drop 20) 0)) ∗
          ptsToU32 (spF + 0x240#64) .full (word32OfBytesLE (((srBs360.drop 8).take 40).drop 36) 0) ∗
          ptsToU64 spF .full 0#64 ∗
          ptsToUninit (spF + 8#64) 0xe0 ∗ ptsToUninit (spF + 0x244#64) 0x1ac ∗
          ptsToU64 (spF + 0x3f0#64) .full srW0 ∗
          ptsToU64 (spF + 0x3f8#64) .full (word64OfBytesLE srBs360 0) ∗
          ptsToU32 (spF + 0x400#64) .full (word32OfBytesLE ((srBs360.drop 8).take 40) 0) ∗
          ptsToU128 (spF + 0x404#64) .full (word128OfBytesLE (((srBs360.drop 8).take 40).drop 4) 0) ∗
          ptsToU128 (spF + 0x414#64) .full (word128OfBytesLE (((srBs360.drop 8).take 40).drop 20) 0) ∗
          ptsToU32 (spF + 0x424#64) .full (word32OfBytesLE (((srBs360.drop 8).take 40).drop 36) 0) ∗
          ptsTo (spF + 0x428#64) .full (srBs360.drop 48) ∗
          ptsToUninit (spF + 0x560#64) 0x720 ∗
          MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
          ptsTo a.futPtr .full (leBytes64 a.ctPtr ++ leBytes64 a.remoteAddrPtr) ∗
          ptsTo (a.futPtr + 0x10#64) .full (leBytes64 a.localAddrPtr ++ leBytes64 a.sessionStorePtr) ∗
          ptsTo (a.futPtr + 0x20#64) .full
            (leBytes64 (pl.atomAddr sessionStoreVtAtom.id) ++ leBytes64 a.identityStorePtr) ∗
          ptsTo (a.futPtr + 0x30#64) .full
            (leBytes64 (pl.atomAddr identityStoreVtAtom.id) ++ leBytes64 a.preKeyStorePtr) ∗
          ptsTo (a.futPtr + 0x40#64) .full
            (leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++ leBytes64 a.signedPreKeyStorePtr) ∗
          ptsTo (a.futPtr + 0x50#64) .full
            (leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 a.kyberPreKeyStorePtr) ∗
          ptsTo (a.futPtr + 0x60#64) .full
            (leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id) ++ leBytes64 a.csprngPtr) ∗
          ptsTo (a.futPtr + 0x70#64) .full
            (leBytes64 a.ctPtr ++ leBytes64 a.remoteAddrPtr ++
              (leBytes64 a.localAddrPtr ++ leBytes64 a.sessionStorePtr)) ∗
          ptsTo (a.futPtr + 0x90#64) .full
            (leBytes64 (pl.atomAddr sessionStoreVtAtom.id) ++ leBytes64 a.identityStorePtr ++
              (leBytes64 (pl.atomAddr identityStoreVtAtom.id) ++ leBytes64 a.preKeyStorePtr)) ∗
          ptsTo (a.futPtr + 0xb0#64) .full
            (leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++ leBytes64 a.signedPreKeyStorePtr ++
              (leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 a.kyberPreKeyStorePtr)) ∗
          ptsTo (a.futPtr + 0xd0#64) .full
            (leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id) ++ leBytes64 a.csprngPtr) ∗
          ptsToUninit (a.futPtr + 0xe0#64) 0x170 ∗
          ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗
          ptsToU8 (a.futPtr + 0x2c0#64) .full 0#8 ∗
          ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗
          ptsToU64 (a.futPtr + 0x2c8#64) .full rL1.x0 ∗
          ptsToU64 (a.futPtr + 0x2d0#64) .full (pl.atomAddr loadSessionFutVtAtom.id) ∗
          ptsToUninit (a.futPtr + 0x2d8#64) 0x500 ∗
          ((ptsToU64 (a.futPtr + 0xe0#64) .full srW0 ∗
            ptsTo ((a.futPtr + 0xe0#64) + 8#64) .full srBs360) -∗
            SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd)) ∗
          CliAddressRef m.Block a.remoteAddrPtr dqR rName rDev ∗
          ptsTo (a.remoteAddrPtr + 25#64) dqR rPad7 ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
          fdCredit 1 ∗ fsEntries dqFs entries ∗ Frame) post := by
    intro rDrp1 hcsDrp1
    have hsimd5 : SimdV10To15Eq rb0 rDrp1 := simd_after_call hsimd4 hcsDrp1
    rw [regs_eq_of_fields rDrp1
      { rDrp1 with sp := spF, x19 := a.futPtr, x20 := rL1.x0, x21 := rPreD.x21, x22 := rPreD.x22,
                   x23 := rPreD.x23, x24 := pl.atomAddr loadSessionFutVtAtom.id, x25 := a.cxPtr,
                   x26 := a.pollSretPtr, x28 := spF + 0x220#64 }
      (hsp := hcsDrp1.sp_eq) (h19 := hcsDrp1.x19_eq) (h20 := hcsDrp1.x20_eq)
      (h21 := hcsDrp1.x21_eq) (h22 := hcsDrp1.x22_eq) (h23 := hcsDrp1.x23_eq)
      (h24 := hcsDrp1.x24_eq) (h25 := hcsDrp1.x25_eq) (h26 := hcsDrp1.x26_eq)
      (h28 := hcsDrp1.x28_eq)]
    sym_steps to 0x54
    sym_call (liftSubSymOk bug06MdpAtom.id b06Win0204Atom 0x0204 (hdealloc_ok rL1.x0 24 paP saP))
    have hcsDl1 := ‹CalleeSavedPreserved _ _›
    sym_bind_regs rDl1
    have hsimd6 : SimdV10To15Eq rb0 rDl1 := simd_after_call hsimd5 hcsDl1
    sym_steps
    sym_branch hbr_sr2; swap
    · exact False.elim (neg2_add2_ne_zero hsrW0.2.1 (by simpa using hbr_sr2))
    sym_bind_regs r4e8
    have hsimd7 : SimdV10To15Eq rb0 r4e8 := simdV10To15Eq_upd hsimd6
    b06_exit_to ctx 0x04e8#64
    -- Split `a.futPtr + 0xe0` (`0x170 = 368` B) for `b06Win03f4Atom` (`localOff = 0xf4`)
    have he0_split : ptsToUninit (a.futPtr + 0xe0#64) 0x170 =
        (ptsToUninit (a.futPtr + 0xe0#64) 16 ∗ ptsToUninit (a.futPtr + 0xf0#64) 4 ∗
          ptsToUninit (a.futPtr + 0xf4#64) 16 ∗ ptsToUninit (a.futPtr + 0x104#64) 16 ∗
          ptsToUninit (a.futPtr + 0x114#64) 4 ∗ ptsToUninit (a.futPtr + 0x118#64) 312) := by
      rw [split_uninit (a.futPtr + 0xe0#64) 16 0x160 0x170,
        show (a.futPtr + 0xe0#64) + 16#64 = a.futPtr + 0xf0#64 by bv_omega,
        split_uninit (a.futPtr + 0xf0#64) 4 0x15c 0x160,
        show (a.futPtr + 0xf0#64) + 4#64 = a.futPtr + 0xf4#64 by bv_omega,
        split_uninit (a.futPtr + 0xf4#64) 16 0x14c 0x15c,
        show (a.futPtr + 0xf4#64) + 16#64 = a.futPtr + 0x104#64 by bv_omega,
        split_uninit (a.futPtr + 0x104#64) 16 0x13c 0x14c,
        show (a.futPtr + 0x104#64) + 16#64 = a.futPtr + 0x114#64 by bv_omega,
        split_uninit (a.futPtr + 0x114#64) 4 312 0x13c,
        show (a.futPtr + 0x114#64) + 4#64 = a.futPtr + 0x118#64 by bv_omega]
    sep_rw [Entails.of_eq he0_split]
    refine reaches_with_sub bug06MdpAtom b06Win03f4Atom 0x03f4 0xf4 hmdp hno_ven b06Win03f4Atom_ok rfl
      (by sep_frame; exact Entails.rfl) fun [_] hcode4e8 hven4e8 => ?_
    have _ := hcode4e8; have _ := hven4e8 b06Win03f4Atom.id 0x128
    sym_steps
    sym_branch hbr_sr1
    · exact False.elim (neg1_add1_ne_zero hsrW0.1 (by simpa using hbr_sr1))
    sym_steps to 0x128
    sym_call (liftSubSymOk bug06MdpAtom.id b06Win03f4Atom 0x03f4
      (hmem_ok .full (srBs360.drop 48)))
    have hcsMc2 := ‹CalleeSavedPreserved _ _›
    sym_bind_regs rMc2
    have hsimd8 : SimdV10To15Eq rb0 rMc2 := simd_after_call hsimd7 hcsMc2
    sym_steps
    sym_bind_regs r5ec
    have hsimd9 : SimdV10To15Eq rb0 r5ec := simdV10To15Eq_upd hsimd8
    b06_exit_to ctx 0x05ec#64
    -- Prepare `a.futPtr + 0x70..0xe0`, `a.futPtr + 0x2c8..0x391`, `spF + 0xb0`, `spF + 0xd0`, `spF + 0x3f0`
    -- Forget scratch slots from `load_session` poll and merge stack back into clean pieces
    refine reaches_forget_u64 (spF) 0#64 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo (spF + 0xe8#64) 312 (by sep_frame; exact Entails.rfl) hsr312 ?_
    refine reaches_forget_ptsTo (spF + 0x220#64) 32 (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo (spF + 0x240#64) 4 (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl) rfl ?_
    refine reaches_forget_u64 (spF + 0x3f0#64) srW0 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x3f8#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_at (spF + 0x400#64) 4 ?_
    refine reaches_forget_at (spF + 0x404#64) 16 ?_
    refine reaches_forget_at (spF + 0x414#64) 16 ?_
    refine reaches_forget_at (spF + 0x424#64) 4 ?_
    refine reaches_forget_ptsTo (spF + 0x428#64) 312 (by sep_frame; exact Entails.rfl) hsr312 ?_
    refine reaches_merge_uninit spF 8 0xe0 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 0xe8 312 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 0x220 32 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 0x240 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 0x244 0x1ac (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x3f0#64) 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x3f0#64) 16 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x3f0#64) 20 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x3f0#64) 36 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x3f0#64) 52 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x3f0#64) 56 312 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x3f0#64) 368 0x720 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 0x3f0 0x890 (by decide) (by sep_frame; exact Entails.rfl) ?_
    -- Forget `a.futPtr + 0x2c8..0x2d8` (old `load_session` future pointer/vtable)
    refine reaches_forget_u64 (a.futPtr + 0x2c8#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0x2d0#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x2c8#64) 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x2c8#64) 16 0x500 (by decide) (by sep_frame; exact Entails.rfl) ?_
    -- Prepare `a.futPtr + 0x70..0xe0` as individual `ptsToU64` (via `fold_mdpArgsBlock_q`)
    -- and re-pair the exact `16`-byte blocks read by `b06Win05ecAtom` (`0x70`, `0x98`, `0xa8`, `0xb8`, `0xc8`)
    have h70_norm :
        (ptsTo (a.futPtr + 0x70#64) .full
            (leBytes64 a.ctPtr ++ leBytes64 a.remoteAddrPtr ++
              (leBytes64 a.localAddrPtr ++ leBytes64 a.sessionStorePtr)) ∗
          ptsTo (a.futPtr + 0x90#64) .full
            (leBytes64 (pl.atomAddr sessionStoreVtAtom.id) ++ leBytes64 a.identityStorePtr ++
              (leBytes64 (pl.atomAddr identityStoreVtAtom.id) ++ leBytes64 a.preKeyStorePtr)) ∗
          ptsTo (a.futPtr + 0xb0#64) .full
            (leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++ leBytes64 a.signedPreKeyStorePtr ++
              (leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 a.kyberPreKeyStorePtr)) ∗
          ptsTo (a.futPtr + 0xd0#64) .full
            (leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id) ++ leBytes64 a.csprngPtr)) =
        MdpArgsBlock pl (a.futPtr + 0x70#64) a := by
      rw [← fold_mdpArgsBlock_q pl (a.futPtr + 0x70#64) a]
      have ha1 := ptsTo_append (addr := a.futPtr + 0x70#64) (dq := .full)
        (bs1 := leBytes64 a.ctPtr ++ leBytes64 a.remoteAddrPtr)
        (bs2 := leBytes64 a.localAddrPtr ++ leBytes64 a.sessionStorePtr) (by simp)
      have ha2 := ptsTo_append (addr := a.futPtr + 0x90#64) (dq := .full)
        (bs1 := leBytes64 (pl.atomAddr sessionStoreVtAtom.id) ++ leBytes64 a.identityStorePtr)
        (bs2 := leBytes64 (pl.atomAddr identityStoreVtAtom.id) ++ leBytes64 a.preKeyStorePtr) (by simp)
      have ha3 := ptsTo_append (addr := a.futPtr + 0xb0#64) (dq := .full)
        (bs1 := leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++ leBytes64 a.signedPreKeyStorePtr)
        (bs2 := leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 a.kyberPreKeyStorePtr)
        (by simp)
      simp only [List.length_append, show ∀ x, (leBytes64 x).length = 8 by simp, Nat.reduceAdd,
        BitVec.add_assoc, BitVec.reduceAdd] at ha1 ha2 ha3
      rw [ha1, ha2, ha3]; sep_perm
    sep_rw [Entails.of_eq h70_norm]
    -- Now run `b06Win05ecAtom` (`0x05ec..0x0714`):
    have h2c8_sp : ptsToUninit (a.futPtr + 0x2c8#64) 0x510 =
        (ptsToUninit (a.futPtr + 0x2c8#64) 16 ∗ ptsToUninit (a.futPtr + 0x2d8#64) 8 ∗
          ptsToUninit (a.futPtr + 0x2e0#64) 8 ∗ ptsToUninit (a.futPtr + 0x2e8#64) 32 ∗
          ptsToUninit (a.futPtr + 0x308#64) 32 ∗ ptsToUninit (a.futPtr + 0x328#64) 8 ∗
          ptsToUninit (a.futPtr + 0x330#64) 32 ∗ ptsToUninit (a.futPtr + 0x350#64) 32 ∗
          ptsToUninit (a.futPtr + 0x370#64) 16 ∗ ptsToUninit (a.futPtr + 0x380#64) 8 ∗
          ptsToUninit (a.futPtr + 0x388#64) 8 ∗ ptsToUninit (a.futPtr + 0x390#64) 1 ∗
          ptsToUninit (a.futPtr + 0x391#64) 0x447) := by
      rw [split_uninit (a.futPtr + 0x2c8#64) 16 0x500 0x510,
        show (a.futPtr + 0x2c8#64) + 16#64 = a.futPtr + 0x2d8#64 by bv_omega,
        split_uninit (a.futPtr + 0x2d8#64) 8 0x4f8 0x500,
        show (a.futPtr + 0x2d8#64) + 8#64 = a.futPtr + 0x2e0#64 by bv_omega,
        split_uninit (a.futPtr + 0x2e0#64) 8 0x4f0 0x4f8,
        show (a.futPtr + 0x2e0#64) + 8#64 = a.futPtr + 0x2e8#64 by bv_omega,
        split_uninit (a.futPtr + 0x2e8#64) 32 0x4d0 0x4f0,
        show (a.futPtr + 0x2e8#64) + 32#64 = a.futPtr + 0x308#64 by bv_omega,
        split_uninit (a.futPtr + 0x308#64) 32 0x4b0 0x4d0,
        show (a.futPtr + 0x308#64) + 32#64 = a.futPtr + 0x328#64 by bv_omega,
        split_uninit (a.futPtr + 0x328#64) 8 0x4a8 0x4b0,
        show (a.futPtr + 0x328#64) + 8#64 = a.futPtr + 0x330#64 by bv_omega,
        split_uninit (a.futPtr + 0x330#64) 32 0x488 0x4a8,
        show (a.futPtr + 0x330#64) + 32#64 = a.futPtr + 0x350#64 by bv_omega,
        split_uninit (a.futPtr + 0x350#64) 32 0x468 0x488,
        show (a.futPtr + 0x350#64) + 32#64 = a.futPtr + 0x370#64 by bv_omega,
        split_uninit (a.futPtr + 0x370#64) 16 0x458 0x468,
        show (a.futPtr + 0x370#64) + 16#64 = a.futPtr + 0x380#64 by bv_omega,
        split_uninit (a.futPtr + 0x380#64) 8 0x450 0x458,
        show (a.futPtr + 0x380#64) + 8#64 = a.futPtr + 0x388#64 by bv_omega,
        split_uninit (a.futPtr + 0x388#64) 8 0x448 0x450,
        show (a.futPtr + 0x388#64) + 8#64 = a.futPtr + 0x390#64 by bv_omega,
        split_uninit (a.futPtr + 0x390#64) 1 0x447 0x448,
        show (a.futPtr + 0x390#64) + 1#64 = a.futPtr + 0x391#64 by bv_omega]
    have hsp_5ec : ptsToUninit spF 0xc80 =
        (ptsToUninit spF 0xb0 ∗ ptsToUninit (spF + 0xb0#64) 8 ∗ ptsToUninit (spF + 0xb8#64) 0x18 ∗
          ptsToUninit (spF + 0xd0#64) 16 ∗ ptsToUninit (spF + 0xe0#64) 0x310 ∗
          ptsToUninit (spF + 0x3f0#64) 16 ∗ ptsToUninit (spF + 0x400#64) 0x880) := by
      rw [split_uninit spF 0xb0 0xbd0 0xc80,
        split_uninit (spF + 0xb0#64) 8 0xbc8 0xbd0,
        show (spF + 0xb0#64) + 8#64 = spF + 0xb8#64 by bv_omega,
        split_uninit (spF + 0xb8#64) 0x18 0xbb0 0xbc8,
        show (spF + 0xb8#64) + 0x18#64 = spF + 0xd0#64 by bv_omega,
        split_uninit (spF + 0xd0#64) 16 0xba0 0xbb0,
        show (spF + 0xd0#64) + 16#64 = spF + 0xe0#64 by bv_omega,
        split_uninit (spF + 0xe0#64) 0x310 0x890 0xba0,
        show (spF + 0xe0#64) + 0x310#64 = spF + 0x3f0#64 by bv_omega,
        split_uninit (spF + 0x3f0#64) 16 0x880 0x890,
        show (spF + 0x3f0#64) + 16#64 = spF + 0x400#64 by bv_omega]
    sep_rw [Entails.of_eq h2c8_sp, Entails.of_eq hsp_5ec]
    have hargs_5ec : MdpArgsBlock pl (a.futPtr + 0x70#64) a =
        (ptsTo (a.futPtr + 0x70#64) .full (leBytes64 a.ctPtr ++ leBytes64 a.remoteAddrPtr) ∗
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
          ptsToU64 (a.futPtr + 0xd8#64) .full a.csprngPtr) := by
      dsimp only [MdpArgsBlock]
      rw [← ptsToU64_pair_eq (a.futPtr + 0x70#64), ← ptsToU64_pair_eq (a.futPtr + 0x98#64),
        ← ptsToU64_pair_eq (a.futPtr + 0xa8#64), ← ptsToU64_pair_eq (a.futPtr + 0xb8#64),
        ← ptsToU64_pair_eq (a.futPtr + 0xc8#64)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
    sep_rw [Entails.of_eq hargs_5ec]
    refine reaches_with_sub bug06MdpAtom b06Win05ecAtom 0x05ec 0 hmdp hno_ven b06Win05ecAtom_ok rfl
      (by sep_frame; exact Entails.rfl) fun [_] hcode5ec hven5ec => ?_
    have _ := hcode5ec; have _ := hven5ec b06Win05ecAtom.id 0x78
    have _ := hven5ec b06Win05ecAtom.id 0x9c; have _ := hven5ec b06Win05ecAtom.id 0x10c
    sym_steps to 0x3c
    have hsr_reasm :
        (ptsTo (a.futPtr + 0xe0#64) .full (leBytes64 srW0 ++ leBytes64 (word64OfBytesLE srBs360 0)) ∗
          ptsToU32 (a.futPtr + 0xf0#64) .full (word32OfBytesLE ((srBs360.drop 8).take 40) 0) ∗
          ptsToU128 (a.futPtr + 0xf4#64) .full
            (word128OfBytesLE (((srBs360.drop 8).take 40).drop 4) 0) ∗
          ptsToU128 (a.futPtr + 0x104#64) .full
            (word128OfBytesLE (((srBs360.drop 8).take 40).drop 20) 0) ∗
          ptsToU32 (a.futPtr + 0x114#64) .full
            (word32OfBytesLE (((srBs360.drop 8).take 40).drop 36) 0) ∗
          ptsTo (a.futPtr + 0x118#64) .full (srBs360.drop 48)) =
        (ptsToU64 (a.futPtr + 0xe0#64) .full srW0 ∗
          ptsTo ((a.futPtr + 0xe0#64) + 8#64) .full srBs360) := by
      rw [← ptsToU64_pair_eq (a.futPtr + 0xe0#64),
        split_bs360 ((a.futPtr + 0xe0#64) + 8#64) hsr360]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      rw [split_tail40_for_exit (a.futPtr + 0xf0#64) hsr40]
      simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
    sep_rw [Entails.of_eq hsr_reasm]
    sep_rw [sepImp_mp_swap
      (ptsToU64 (a.futPtr + 0xe0#64) .full srW0 ∗ ptsTo ((a.futPtr + 0xe0#64) + 8#64) .full srBs360)
      (SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd))]
    have h2c8_regroup :
        (ptsTo (a.futPtr + 0x2c8#64) .full (leBytes64 a.ctPtr ++ leBytes64 a.remoteAddrPtr) ∗
          ptsToU64 (a.futPtr + 0x2d8#64) .full a.localAddrPtr ∗
          ptsToU64 (a.futPtr + 0x2e0#64) .full (a.futPtr + 0xe0#64) ∗
          ptsTo (a.futPtr + 0x2e8#64) .full
            (leBytes64 a.identityStorePtr ++ leBytes64 (pl.atomAddr identityStoreVtAtom.id) ++
              (leBytes64 a.preKeyStorePtr ++ leBytes64 (pl.atomAddr preKeyStoreVtAtom.id))) ∗
          ptsTo (a.futPtr + 0x308#64) .full
            (leBytes64 a.signedPreKeyStorePtr ++ leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++
              (leBytes64 a.kyberPreKeyStorePtr ++ leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id)))) =
        (ptsToU64 (a.futPtr + 0x2c8#64) .full a.ctPtr ∗
          ptsTo (a.futPtr + 0x2d0#64) .full
            (leBytes64 a.remoteAddrPtr ++ leBytes64 a.localAddrPtr ++
              (leBytes64 (a.futPtr + 0xe0#64) ++ leBytes64 a.identityStorePtr)) ∗
          ptsTo (a.futPtr + 0x2f0#64) .full
            (leBytes64 (pl.atomAddr identityStoreVtAtom.id) ++ leBytes64 a.preKeyStorePtr ++
              (leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++ leBytes64 a.signedPreKeyStorePtr)) ∗
          ptsTo (a.futPtr + 0x310#64) .full
            (leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 a.kyberPreKeyStorePtr) ∗
          ptsToU64 (a.futPtr + 0x320#64) .full (pl.atomAddr kyberPreKeyStoreVtAtom.id)) := by
      have hsplit (p : BitVec 64) (w0 w1 w2 w3 : BitVec 64) :
          ptsTo p .full (leBytes64 w0 ++ leBytes64 w1 ++ (leBytes64 w2 ++ leBytes64 w3)) =
          (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗
            ptsToU64 (p + 16#64) .full w2 ∗ ptsToU64 (p + 24#64) .full w3) := by
        have ha := ptsTo_append (addr := p) (dq := .full)
          (bs1 := leBytes64 w0 ++ leBytes64 w1) (bs2 := leBytes64 w2 ++ leBytes64 w3) (by simp)
        simp only [List.length_append, show ∀ x, (leBytes64 x).length = 8 by simp, Nat.reduceAdd] at ha
        rw [ha, ← ptsToU64_pair_eq p, ← ptsToU64_pair_eq (p + 16#64)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
      rw [← ptsToU64_pair_eq (a.futPtr + 0x2c8#64), hsplit (a.futPtr + 0x2e8#64),
        hsplit (a.futPtr + 0x308#64), hsplit (a.futPtr + 0x2d0#64), hsplit (a.futPtr + 0x2f0#64),
        ← ptsToU64_pair_eq (a.futPtr + 0x310#64)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      sep_perm
    simp only [leBytes128_append64]
    dsimp only [ptsToU64] at h2c8_regroup
    sep_rw [Entails.of_eq h2c8_regroup]
    dsimp only [PreKeySignalMessageOwn]; sym_open_inv as ⟨pmPad7, _, hpmPad7⟩
    sym_steps to 0x78
    have hpk_nz : a.ctPtr + 0xa8#64 ≠ 0#64 := by bv_omega
    have hpaP_33 : mallocPhysCost 33 ≤ paP := by omega
    have hsaP_33 : mallocSlotsCost 33 ≤ saP := by omega
    sym_call (liftSubSymOk bug06MdpAtom.id b06Win05ecAtom 0x05ec
      (pext.public_key_serialize_ok (a.ctPtr + 0xa8#64) dqCt pm.baseKey paP saP))
    have hcsPk := ‹CalleeSavedPreserved _ _›
    sym_bind_regs rPk
    have hsimd10 : SimdV10To15Eq rb0 rPk := simd_after_call hsimd9 hcsPk
    dsimp only [BoxSliceRegsOwn]; sym_open_inv as ⟨hbk63, hbk_nz, hbk_bnd, hbk_len⟩
    have hbk33 : pm.baseKey.serialize.length = 33 := publicKey_serialize_len pm.baseKey
    have hbk_ne0 : pm.baseKey.serialize.length ≠ 0 := by omega
    simp only [hbk_ne0, ↓reduceIte]
    rw [regs_eq_of_fields rPk { rPk with x1 := 33#64 } (h1 := by rw [hbk_len, hbk33])]
    sym_steps to 0x9c
    have hpr_phys : synOpkProtocolOps.callPhys ≤ paP - mallocPhysCost 33 := by omega
    have hpr_slots : synOpkProtocolOps.callSlots ≤ saP - mallocSlotsCost 33 := by omega
    have hpr_stack : (262144 : Nat) ≤ rem - 3312 := by
      have : synOpkProtocolOps.callStack = 262144 := rfl; omega
    have hpmv_lt : pm.messageVersion.toNat < 256 := pm.messageVersion.isLt
    have hbk33_bv : (33#64 : BitVec 64) = BitVec.ofNat 64 pm.baseKey.serialize.length := by
      rw [hbk33]
    sym_call (liftSubSymOk bug06MdpAtom.id b06Win05ecAtom 0x05ec
      (pext.session_record_promote_matching_ok (spF + 0x3f0#64) (a.futPtr + 0xe0#64) rPk.x0 .full
        [] (some sd) pm.messageVersion.toNat pm.baseKey.serialize
        (paP - mallocPhysCost 33) (saP - mallocSlotsCost 33)))
    have hcsPr := ‹CalleeSavedPreserved _ _›
    sym_bind_regs rPr
    have hsimd11 : SimdV10To15Eq rb0 rPr := simd_after_call hsimd10 hcsPr
    sym_open_inv as ⟨paPr, saPr, hpaPr, hsaPr⟩
    dsimp only [synOpkProtocolOps, cliProtocolOps] at hprom_m
    rw [hprom_m]; dsimp only [PromoteMatchingResultOwn, ↓reduceIte]
    sym_open_inv as ⟨prPad7, _, hprPad7⟩
    sym_steps to 0x10c
    sep_rw [forget_ptsTo_len rPk.x0 pm.baseKey.serialize 33 hbk33,
      Entails.of_eq (congrArg (m.Block rPk.x0) hbk33)]
    sym_call (liftSubSymOk bug06MdpAtom.id b06Win05ecAtom 0x05ec
      (hdealloc_ok rPk.x0 33 paPr saPr))
    have hcsDl2 := ‹CalleeSavedPreserved _ _›
    sym_bind_regs rDl2
    have hsimd12 : SimdV10To15Eq rb0 rDl2 := simd_after_call hsimd11 hcsDl2
    have h330_sp :
        ptsTo (a.futPtr + 0x330#64) .full
          (leBytes64 a.remoteAddrPtr ++ leBytes64 a.localAddrPtr ++
            (leBytes64 (a.futPtr + 0xe0#64) ++ leBytes64 a.identityStorePtr)) =
        (ptsToU64 (a.futPtr + 0x330#64) .full a.remoteAddrPtr ∗
          ptsTo (a.futPtr + 0x338#64) .full
            (leBytes64 a.localAddrPtr ++
              (leBytes64 (a.futPtr + 0xe0#64) ++ leBytes64 a.identityStorePtr))) := by
      have ha1 := ptsTo_append (addr := a.futPtr + 0x330#64) (dq := .full)
        (bs1 := leBytes64 a.remoteAddrPtr ++ leBytes64 a.localAddrPtr)
        (bs2 := leBytes64 (a.futPtr + 0xe0#64) ++ leBytes64 a.identityStorePtr) (by simp)
      have ha2 := ptsTo_append (addr := a.futPtr + 0x338#64) (dq := .full)
        (bs1 := leBytes64 a.localAddrPtr)
        (bs2 := leBytes64 (a.futPtr + 0xe0#64) ++ leBytes64 a.identityStorePtr) (by simp)
      simp only [List.length_append, show ∀ x, (leBytes64 x).length = 8 by simp, Nat.reduceAdd,
        BitVec.add_assoc, BitVec.reduceAdd] at ha1 ha2
      rw [ha1, ← ptsToU64_pair_eq (a.futPtr + 0x330#64), ha2, sepConj_assoc]
      dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    simp only [leBytes128_append64, word128_quad64_16_r, leBytes128_word128_pair64]
    sep_rw [Entails.of_eq h330_sp]
    sym_steps
    sym_bind_regs r1874
    have hsimd13 : SimdV10To15Eq rb0 r1874 := simdV10To15Eq_upd hsimd12
    b06_exit_to ctx 0x1874#64
    sep_rw [Entails.of_eq hargs_5ec.symm]
    have hpksm_pack :
        (SignalMessageOwn m.Block a.ctPtr dqCt pm.message innerAddrs ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptPreKeyIdAt (a.ctPtr + 0x78#64) dqCt pm.preKeyId ∗
          LibsignalBinary.Proofs.Protocol.DefsLayout.RustBoxSliceOwn m.Block (a.ctPtr + 0x80#64) dqCt pm.serialized ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptKyberPayloadOwn m.Block (a.ctPtr + 0x90#64) dqCt pm.kyberPayload ∗
          PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗
          IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey ∗
          ptsToU32 (a.ctPtr + 0xe8#64) dqCt pm.registrationId ∗
          ptsToU32 (a.ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗
          ptsToU8 (a.ctPtr + 0xf0#64) dqCt pm.messageVersion ∗
          ptsTo (a.ctPtr + 0xf1#64) dqCt pmPad7) ⊢
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs := by
      dsimp only [PreKeySignalMessageOwn]
      refine Entails.trans ?_ (sepExists_intro _ pmPad7)
      rw [pure_eq_emp ⟨hct_bnd, hpmPad7⟩, emp_sepConj]; sep_perm
    refine reaches_apply_sub hpksm_pack (by sep_frame; exact Entails.rfl) ?_
    refine reaches_apply_sub (cliAddressOwn_of_ref m.Block a.remoteAddrPtr dqR rName rDev hrPad7)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo a.futPtr 16 (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo (a.futPtr + 0x10#64) 16 (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo (a.futPtr + 0x20#64) 16 (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo (a.futPtr + 0x30#64) 16 (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo (a.futPtr + 0x40#64) 16 (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo (a.futPtr + 0x50#64) 16 (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo (a.futPtr + 0x60#64) 16 (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_merge_uninit a.futPtr 16 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit a.futPtr 32 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit a.futPtr 48 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit a.futPtr 64 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit a.futPtr 80 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit a.futPtr 96 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo (a.futPtr + 0x2c0#64) 1 (by dsimp only [ptsToU8]; sep_frame; exact Entails.rfl) rfl ?_
    refine reaches_forget_u64 (a.futPtr + 0x2c8#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo (a.futPtr + 0x2d0#64) 32 (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo (a.futPtr + 0x2f0#64) 32 (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo (a.futPtr + 0x310#64) 16 (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_u64 (a.futPtr + 0x320#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0x328#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0x330#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo (a.futPtr + 0x338#64) 24 (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo (a.futPtr + 0x350#64) 32 (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo (a.futPtr + 0x370#64) 16 (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_u64 (a.futPtr + 0x380#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0x388#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo (a.futPtr + 0x390#64) 1 (by sep_frame; exact Entails.rfl) rfl ?_
    refine reaches_merge_uninit (a.futPtr + 0x2c1#64) 7 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x2c1#64) 15 32 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x2c1#64) 47 32 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x2c1#64) 79 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x2c1#64) 95 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x2c1#64) 103 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x2c1#64) 111 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x2c1#64) 119 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x2c1#64) 143 32 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x2c1#64) 175 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x2c1#64) 191 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x2c1#64) 199 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x2c1#64) 207 1 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x2c1#64) 208 0x447 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo (spF + 0xd0#64) 16 (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_u64 (spF + 0x3f0#64) 0#64 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo (spF + 0x3f8#64) 1 (by sep_frame; exact Entails.rfl) rfl ?_
    refine reaches_forget_ptsTo (spF + 0x3f9#64) 7 (by sep_frame; exact Entails.rfl) hprPad7 ?_
    refine reaches_merge_uninit (spF + 0xb8#64) 0x18 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xb8#64) 0x28 0x310 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xb8#64) 0x338 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xb8#64) 0x340 1 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xb8#64) 0x341 7 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xb8#64) 0x348 0x880 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine Reaches.mono_pre (by dsimp only [MdpSavedRegs]; sep_perm)
      (hcont r1874 paPr saPr rfl rfl rfl rfl rfl (by dsimp only [r1874]; rfl)
        (by dsimp only [r1874]; rfl) (by dsimp only [r1874]; rfl) hsimd13
        (by have : synOpkProtocolOps.callPhys = 5500000 := rfl; omega)
        (by have : synOpkProtocolOps.callSlots = 896 := rfl; omega))
  sym_branch hdz
  · sym_bind_regs rD0
    exact Reaches.mono_pre
      (by dsimp only [MdpSavedRegs, ptsToU64, ptsToU32, ptsToU8, ptsToU128]
          simp only [BitVec.add_assoc, BitVec.reduceAdd, leBytes128_append64,
            word128_quad64_16_r, leBytes128_word128_pair64]
          sep_cancel)
      (hjoin248 rD0 cs_of_fields)
  · sym_steps
    sym_step
    sym_bind_regs rCallD
    have hcsPre : CalleeSavedPreserved rPreD rCallD := cs_of_fields
    exact reaches_blr_call (rb := rCallD) (cap := rem - 3312)
      (nextPc := (shiftAtomPl pl bug06MdpAtom.id b06Win0204Atom.id 0x0204).atomAddr b06Win0204Atom.id + 0x44#64)
      (liftSubAtomOk bug06MdpAtom.id b06Win0204Atom 0x0204 sdeps.fut_drop_noop_ok)
      hspF_al rfl (by dsimp [noopRetSpec]; omega) (by dsimp only [noopRetSpec]; sep_frame; exact Entails.rfl)
      fun rD1 hcsD1 => Reaches.mono_pre
        (by dsimp only [rCallD, noopRetSpec, MdpSavedRegs, ptsToU64, ptsToU32, ptsToU8, ptsToU128]
            simp only [BitVec.add_assoc, BitVec.reduceAdd, leBytes128_append64,
              word128_quad64_16_r, leBytes128_word128_pair64]
            sep_cancel)
        (hjoin248 rD1 (CalleeSavedPreserved.trans hcsPre hcsD1))

/-! ## 3. Stage 2: Promoted Setup & `SessionStructure::clone` (`+0x1874 -> +0x1e98`) -/

private theorem pko_word_low32 (x12 : BitVec 64) {w24 w23 : BitVec 64}
    (h24 : w24.truncate 32 = 0#32) (h23 : w23.truncate 32 = 2#32) :
    ((BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 w24) <<< 8)) &&&
        ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 8 - 1)) |||
      (w23 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 8 - 1)) |||
      (x12 <<< 32)).truncate 32 = 2#32 := by
  rw [h24,
    show (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (0#32 : BitVec 32) <<< 8)) &&&
      ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 8 - 1)) = 0#64 by decide,
    BitVec.zero_or,
    show BitVec.ofNat 64 (Nat.shiftLeft 1 8 - 1) = (BitVec.allOnes 8).zeroExtend 64 by decide]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hb := congrArg (fun v => v.getLsbD i) h23
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes, hi, show i < 64 by omega,
    decide_true, Bool.true_and] at hb ⊢
  rw [hb]
  by_cases hi8 : i < 8
  · simp [hi8]
  · have h2 : (2#32 : BitVec 32).getLsbD i = false := by
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      exact Nat.testBit_lt_two_pow
        (lt_of_lt_of_le (by decide : 2 < 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hi8, h2]

private theorem split_pko16_u32 (p : BitVec 64) (w0 w1 : BitVec 64)
    (hlo : w0.truncate 32 = 2#32) :
    ptsTo p .full (leBytes64 w0 ++ leBytes64 w1) =
      (ptsToU32 p .full 2#32 ∗ ptsTo (p + 4#64) .full ((leBytes64 w0).drop 4 ++ leBytes64 w1)) := by
  have h16 : (leBytes64 w0 ++ leBytes64 w1).length = 16 := by simp
  rw [split_ptsTo_word32 p (n := 12) h16]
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
    rw [hlo] at h4
    simpa only [AtomSep.Pure.word32OfBytesLE_leBytes32] using congrArg (fun bs => word32OfBytesLE bs 0) h4
  rw [hw32, List.drop_append_of_le_length (by simp)]

private theorem b06_unpack_ppk_nonempty (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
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
  dsimp only [OptPendingPreKeyOwn]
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

private theorem b06_repack_ppk_nonempty (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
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

private theorem b06_unpack_pkp_nonempty (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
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

private theorem b06_repack_pkp_nonempty (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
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

set_option maxHeartbeats 600000 in
private theorem b06_stage2b_clone_tail_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (a : MdpArgs) (PoolHeap : Nat → Nat → SepProp)
    {rb0 r1ca8 : MachineRegs} {rem paP7 saP7 : Nat}
    {pm : PreKeySignalMessage} {sd : ProtoSessionData}
    {sc rc : ProtoChainData} {ppk : ProtoPendingPreKeyData} {pkp : ProtoPendingKyberData}
    {o1 o2 o3 rcOut oPpk : BitVec 64} {ppkPadOpt scBs104 : List (BitVec 8)}
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmc_sym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hmdp : ctx ⊢ CodeAtomLoaded bug06MdpAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hpool : SynOpkPoolFor PoolHeap onExit pl ctx m bug06ChainCloneId)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (_hfut_bnd : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64)
    (hrem : 208 + m.mallocStackNeed ≤ rem)
    (hsc_eq : sd.senderChain = some sc) (hrc_eq : sd.receiverChains = [rc])
    (hppk_eq : sd.pendingPreKey = some ppk) (hpkp_eq : sd.pendingKyberPreKey = some pkp)
    (ha0 : sd.aliceBaseKey.length ≠ 0) (hpq0 : sd.pqRatchetState.length ≠ 0)
    (hppk0 : ppk.baseKey.length ≠ 0) (hpkp0 : pkp.ciphertext.length ≠ 0)
    (hppk_bnd : ppk.baseKey.length ≤ MAX_MALLOC_REQ)
    (hpkp_bnd : pkp.ciphertext.length ≤ MAX_MALLOC_REQ)
    (ha_max : sd.aliceBaseKey.length ≤ MAX_MALLOC_REQ)
    (hpq_max : sd.pqRatchetState.length ≤ MAX_MALLOC_REQ)
    (hppkPadO : Option.elim ppk.preKeyId (ppkPadOpt.length = 4) (fun _ => True))
    (hoPpk_ne : oPpk ≠ 0#64) (hoPpk_bnd : oPpk.toNat + ppk.baseKey.length ≤ 2 ^ 64)
    (hrcOut_ne : rcOut ≠ 0#64) (hrcOut_al : rcOut.toNat % 8 = 0)
    (hrcOut_bnd : rcOut.toNat + 104 ≤ 2 ^ 64)
    (_hsc104 : scBs104.length = 104)
    (hver_eq : (if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion) =
      pm.message.messageVersion.zeroExtend 32)
    (hpa7 : mallocPhysCost pkp.ciphertext.length + mallocPhysCost sd.aliceBaseKey.length +
      mallocPhysCost sd.pqRatchetState.length ≤ paP7)
    (hsa7 : mallocSlotsCost pkp.ciphertext.length + mallocSlotsCost sd.aliceBaseKey.length +
      mallocSlotsCost sd.pqRatchetState.length ≤ saP7)
    (hr_sp : r1ca8.sp = rb0.sp - 0xcf0#64) (hr_19 : r1ca8.x19 = a.futPtr)
    (hr_22 : r1ca8.x22 = 1#64)
    (hr_23 : r1ca8.x23 = BitVec.ofNat 64 sd.localIdentityPublic.length)
    (hr_24 : r1ca8.x24 = BitVec.ofNat 64 sd.rootKey.length)
    (hr_25 : r1ca8.x25 = rcOut)
    (hr_27 : r1ca8.x27 = BitVec.ofNat 64 ppk.baseKey.length)
    (hsimd_1ca8 : SimdV10To15Eq rb0 r1ca8)
    (hcont : ∀ (r2 : MachineRegs),
      r2.sp = rb0.sp - 0xcf0#64 → r2.x19 = a.futPtr →
      r2.x24 = (rb0.sp - 0xcf0#64) + 0x380#64 →
      SimdV10To15Eq rb0 r2 →
      let spF := rb0.sp - 0xcf0#64
      let paP10 := paP7 - mallocPhysCost pkp.ciphertext.length -
        mallocPhysCost sd.aliceBaseKey.length - mallocPhysCost sd.pqRatchetState.length
      let saP10 := saP7 - mallocSlotsCost pkp.ciphertext.length -
        mallocSlotsCost sd.aliceBaseKey.length - mallocSlotsCost sd.pqRatchetState.length
      Reaches onExit (pl.atomAddr bug06MdpAtom.id + 0x1e98#64)
        (ctx ∗ regsOwn r2 ∗ StackBelow spF rem ∗
          ptsToU64 (a.futPtr + 0x210#64) .full ppk.timestamp ∗
          OptPendingKyberOwn m.Block (a.futPtr + 0x220#64) .full (some pkp) ∗
          RustVecU8Own m.Block (a.futPtr + 0x158#64) .full sd.aliceBaseKey ∗
          RustVecU8Own m.Block (a.futPtr + 0x170#64) .full sd.pqRatchetState ∗
          ptsToU32 (a.futPtr + 0x248#64) .full sd.remoteRegistrationId ∗
          ptsToU32 (a.futPtr + 0x24c#64) .full sd.localRegistrationId ∗
          ptsToUninit (spF + 8#64) 0x50 ∗
          ptsToUninit (spF + 0x80#64) 8 ∗
          ptsToUninit (spF + 0xa0#64) 4 ∗
          ptsToUninit (spF + 0xc0#64) 4 ∗
          ptsToUninit (spF + 0xc8#64) 16 ∗
          ptsToUninit (spF + 0x940#64) 0x160 ∗
          SessionStructureOwn m.Block (spF + 0xaa0#64) .full sd ∗
          ptsToUninit (spF + 0xbf8#64) 0x88 ∗
          m.Heap paP10 saP10 ∗ Frame) post) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr bug06MdpAtom.id + 0x1ca8#64)
      (ctx ∗ regsOwn r1ca8 ∗ StackBelow spF rem ∗
        ptsToU64 (a.futPtr + 0x210#64) .full ppk.timestamp ∗
        OptPendingKyberOwn m.Block (a.futPtr + 0x220#64) .full (some pkp) ∗
        RustVecU8Own m.Block (a.futPtr + 0x158#64) .full sd.aliceBaseKey ∗
        RustVecU8Own m.Block (a.futPtr + 0x170#64) .full sd.pqRatchetState ∗
        ptsToU32 (a.futPtr + 0x248#64) .full sd.remoteRegistrationId ∗
        ptsToU32 (a.futPtr + 0x24c#64) .full sd.localRegistrationId ∗
        ptsToUninit (spF + 8#64) 8 ∗ ptsToUninit (spF + 0x10#64) 8 ∗
        ptsToU64 (spF + 0x18#64) .full oPpk ∗
        ptsToUninit (spF + 0x20#64) 4 ∗
        ptsToU32 (spF + 0x24#64) .full ppk.signedPreKeyId ∗
        ptsTo (spF + 0x28#64) .full
          (leBytes32 (word32OfBytesLE (ppkIdBytes ppk.preKeyId ppkPadOpt) 0) ++
            leBytes32 (word32OfBytesLE ((ppkIdBytes ppk.preKeyId ppkPadOpt).drop 4) 0)) ∗
        ptsToUninit (spF + 0x30#64) 8 ∗ ptsToUninit (spF + 0x38#64) 8 ∗
        ptsToU64 (spF + 0x40#64) .full (word64OfBytesLE scBs104 0) ∗
        ptsToU64 (spF + 0x48#64) .full o3 ∗
        ptsToUninit (spF + 0x50#64) 4 ∗
        ptsToU32 (spF + 0x54#64) .full sd.previousCounter ∗
        ptsToU64 (spF + 0x80#64) .full (BitVec.ofNat 64 sd.remoteIdentityPublic.length) ∗
        ptsToU32 (spF + 0xa0#64) .full sd.sessionVersion ∗
        ptsToU32 (spF + 0xc0#64) .full (pm.message.messageVersion.zeroExtend 32) ∗
        ptsToU64 (spF + 0xc8#64) .full o2 ∗ ptsToU64 (spF + 0xd0#64) .full o1 ∗
        ptsTo (spF + 0x940#64) .full
          (leBytes128 (word128OfBytesLE (scBs104.drop 8) 0) ++
            leBytes128 (word128OfBytesLE ((scBs104.drop 8).drop 16) 0)) ∗
        ptsTo (spF + 0x960#64) .full
          (leBytes128 (word128OfBytesLE ((scBs104.drop 8).drop 32) 0) ++
            leBytes128 (word128OfBytesLE ((scBs104.drop 8).drop 48) 0)) ∗
        ptsTo (spF + 0x980#64) .full
          (leBytes128 (word128OfBytesLE ((scBs104.drop 8).drop 64) 0) ++
            leBytes128 (word128OfBytesLE ((scBs104.drop 8).drop 80) 0)) ∗
        ptsToUninit (spF + 0x9a0#64) 0x2e0 ∗
        ClonedVecParts m.Block o1 sd.localIdentityPublic ∗
        ClonedVecParts m.Block o2 sd.remoteIdentityPublic ∗
        ClonedVecParts m.Block o3 sd.rootKey ∗
        ProtoChainOwn m.Block rcOut .full rc ∗ m.Block rcOut 104 ∗
        ptsTo oPpk .full ppk.baseKey ∗ m.Block oPpk ppk.baseKey.length ∗
        ((ptsToU64 (spF + 0xb30#64) .full (word64OfBytesLE scBs104 0) ∗
          Words96At (spF + 0xb38#64) (scBs104.drop 8)) -∗
          ProtoChainOwn m.Block (spF + 0xb30#64) .full sc) ∗
        PoolHeap paP7 saP7 ∗ Frame) post := by
  intro spF
  have hlt63 := max_malloc_req_lt_pow63
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hspF_bnd : spF.toNat + 0xc80 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hshim0 := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hplR hrt
  have hmem_ok : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs) :=
    fun dq bs => memcpy_uninit_of_code dq bs hmc_sym hmc_code
  -- Unpack `pendingKyberPreKey = some pkp`, `aliceBaseKey`, `pqRatchetState`, and pair `regIdWord sd`
  sep_rw [b06_unpack_pkp_nonempty m.Block (a.futPtr + 0x220#64) pkp hpkp0]
  sym_open_inv as ⟨pkpPadEnd, pkpCap, pkpBuf, hpkp32, hpkpPadE, hpkpCap63, hpkpLe, hpkpBufNe, hpkpBufBnd⟩
  sep_rw [unpack_rustVecU8_nonempty m.Block (a.futPtr + 0x158#64) sd.aliceBaseKey ha0]
  sym_open_inv as ⟨bAl, hbndA⟩
  sep_rw [unpack_rustVecU8_nonempty m.Block (a.futPtr + 0x170#64) sd.pqRatchetState hpq0]
  sym_open_inv as ⟨bPq, hbndPq⟩
  have hreg_p := ptsToU32_regIds_eq (a.futPtr + 0x248#64) sd
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hreg_p ⊢
  sep_rw [hreg_p]
  -- Window 3: `b06Win1ca8Atom` (`+0x1ca8..+0x1d98`)
  refine reaches_with_sub bug06MdpAtom b06Win1ca8Atom 0x1ca8 0 hmdp hno_ven b06Win1ca8Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub1ca8 hven1ca8 => ?_
  have _ := hsub1ca8
  have _ := hven1ca8 b06Win1ca8Atom.id 0x2c; have _ := hven1ca8 b06Win1ca8Atom.id 0x38
  have _ := hven1ca8 b06Win1ca8Atom.id 0x4c; have _ := hven1ca8 b06Win1ca8Atom.id 0x78
  have _ := hven1ca8 b06Win1ca8Atom.id 0x84; have _ := hven1ca8 b06Win1ca8Atom.id 0x9c
  have _ := hven1ca8 b06Win1ca8Atom.id 0xb0; have _ := hven1ca8 b06Win1ca8Atom.id 0xbc
  have _ := hven1ca8 b06Win1ca8Atom.id 0xd0
  rw [regs_eq_of_fields r1ca8
    { r1ca8 with sp := spF, x19 := a.futPtr, x22 := 1#64,
                 x23 := BitVec.ofNat 64 sd.localIdentityPublic.length,
                 x24 := BitVec.ofNat 64 sd.rootKey.length,
                 x25 := rcOut, x27 := BitVec.ofNat 64 ppk.baseKey.length }
    (hsp := hr_sp) (h19 := hr_19) (h22 := hr_22) (h23 := hr_23) (h24 := hr_24)
    (h25 := hr_25) (h27 := hr_27)]
  sym_steps 5; sym_branch hcmn_pkp
  · exact False.elim (Bool.eq_false_iff.mp (ofNat64_add_one_ne_zero hpkpCap63) hcmn_pkp)
  sym_steps 3; sym_branch hcbz_pkp
  · exact False.elim (hpkp0 ((ofNat64_eq_zero_iff (by omega)).mp hcbz_pkp))
  sym_steps 1
  sym_call (liftSubSymOk bug06MdpAtom.id b06Win1ca8Atom 0x1ca8 hshim0)
  have hcs_spkp := ‹CalleeSavedPreserved _ _›
  sym_steps 2
  obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (n := pkp.ciphertext.length) (pa := paP7) (sa := saP7)
    (by omega) hpkp_bnd (by omega) (by omega)
  sym_call (liftSubSymOk bug06MdpAtom.id b06Win1ca8Atom 0x1ca8 (hpool.alloc_std_ok paP7 saP7))
  have hcs_apkp := ‹CalleeSavedPreserved _ _›
  sym_bind_regs rApkp; let oPkp := rApkp.x0
  rw [ofNat64_toNat (by omega)]
  refine reaches_strip_alloc_pure (o := oPkp) (n := pkp.ciphertext.length)
    (by sep_frame; exact Entails.rfl) fun hoPkp_ne _ hoPkp_bnd => ?_
  sym_branch hcbz_oPkp
  · exact False.elim (hoPkp_ne (by simpa using hcbz_oPkp))
  sym_steps 4
  obtain ⟨_, _, _⟩ := memcpy_u8_pure (n := pkp.ciphertext.length) (dst := oPkp) (src := pkpBuf)
    hpkp_bnd hoPkp_bnd (by omega)
  sym_call (liftSubSymOk bug06MdpAtom.id b06Win1ca8Atom 0x1ca8 (hmem_ok .full pkp.ciphertext))
  have hcs_mpkp := ‹CalleeSavedPreserved _ _›
  -- Clone `aliceBaseKey` (`1cf8..1d48`)
  sym_steps 4; sym_branch hcbz_al
  · exact False.elim (ha0 ((ofNat64_eq_zero_iff (by omega)).mp hcbz_al))
  sym_steps 1
  sym_call (liftSubSymOk bug06MdpAtom.id b06Win1ca8Atom 0x1ca8 hshim0)
  have hcs_sal := ‹CalleeSavedPreserved _ _›
  sym_steps 2
  let paP8 := paP7 - mallocPhysCost pkp.ciphertext.length
  let saP8 := saP7 - mallocSlotsCost pkp.ciphertext.length
  obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (n := sd.aliceBaseKey.length) (pa := paP8) (sa := saP8)
    (by omega) ha_max (by omega) (by omega)
  sym_call (liftSubSymOk bug06MdpAtom.id b06Win1ca8Atom 0x1ca8 (hpool.alloc_std_ok paP8 saP8))
  have hcs_aal := ‹CalleeSavedPreserved _ _›
  sym_bind_regs rAal; let oAlice := rAal.x0
  rw [ofNat64_toNat (by omega)]
  refine reaches_strip_alloc_pure (o := oAlice) (n := sd.aliceBaseKey.length)
    (by sep_frame; exact Entails.rfl) fun hoAlice_ne _ hoAlice_bnd => ?_
  sym_branch hcbz_oAl
  · exact False.elim (hoAlice_ne (by simpa using hcbz_oAl))
  sym_steps 5
  obtain ⟨_, _, _⟩ := memcpy_u8_pure (n := sd.aliceBaseKey.length) (dst := oAlice) (src := bAl)
    ha_max hoAlice_bnd hbndA
  sym_call (liftSubSymOk bug06MdpAtom.id b06Win1ca8Atom 0x1ca8 (hmem_ok .full sd.aliceBaseKey))
  have hcs_mal := ‹CalleeSavedPreserved _ _›
  -- Clone `pqRatchetState` (`1d48..1d7c -> 1d98`)
  sym_steps 2; sym_branch hcbz_pq
  · exact False.elim (hpq0 ((ofNat64_eq_zero_iff (by omega)).mp hcbz_pq))
  sym_steps 1
  sym_call (liftSubSymOk bug06MdpAtom.id b06Win1ca8Atom 0x1ca8 hshim0)
  have hcs_spq := ‹CalleeSavedPreserved _ _›
  sym_steps 2
  let paP9 := paP8 - mallocPhysCost sd.aliceBaseKey.length
  let saP9 := saP8 - mallocSlotsCost sd.aliceBaseKey.length
  obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (n := sd.pqRatchetState.length) (pa := paP9) (sa := saP9)
    (by omega) hpq_max (by omega) (by omega)
  sym_call (liftSubSymOk bug06MdpAtom.id b06Win1ca8Atom 0x1ca8 (hpool.alloc_std_ok paP9 saP9))
  have hcs_apq := ‹CalleeSavedPreserved _ _›
  sym_bind_regs rApq; let oPq := rApq.x0
  rw [ofNat64_toNat (by omega)]
  refine reaches_strip_alloc_pure (o := oPq) (n := sd.pqRatchetState.length)
    (by sep_frame; exact Entails.rfl) fun hoPq_ne _ hoPq_bnd => ?_
  sym_branch hcbz_oPq
  · exact False.elim (hoPq_ne (by simpa using hcbz_oPq))
  sym_steps 4
  obtain ⟨_, _, _⟩ := memcpy_u8_pure (n := sd.pqRatchetState.length) (dst := oPq) (src := bPq)
    hpq_max hoPq_bnd hbndPq
  sym_call (liftSubSymOk bug06MdpAtom.id b06Win1ca8Atom 0x1ca8 (hmem_ok .full sd.pqRatchetState))
  have hcs_mpq := ‹CalleeSavedPreserved _ _›
  sym_steps 1; sym_bind_regs r1d98
  have hsimd_1d98 : SimdV10To15Eq rb0 r1d98 :=
    simd_after_call (simd_after_call (simd_after_call (simd_after_call
      (simd_after_call (simd_after_call (simd_after_call (simd_after_call
        (simd_after_call hsimd_1ca8 hcs_spkp) hcs_apkp) hcs_mpkp)
        hcs_sal) hcs_aal) hcs_mal) hcs_spq) hcs_apq) hcs_mpq
  b06_exit_to ctx 0x1d98#64
  let paP10 := paP9 - mallocPhysCost sd.pqRatchetState.length
  let saP10 := saP9 - mallocSlotsCost sd.pqRatchetState.length
  -- Repack source fields touched by `b06Win1ca8Atom`
  refine reaches_apply_sub
    (repack_vec_nonempty m.Block (a.futPtr + 0x158#64) bAl oAlice ha0 (by omega) hoAlice_ne hoAlice_bnd)
    (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub
    (repack_vec_nonempty m.Block (a.futPtr + 0x170#64) bPq oPq hpq0 (by omega) hoPq_ne hoPq_bnd)
    (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub
    (b06_repack_pkp_nonempty m.Block (a.futPtr + 0x220#64) pkp pkpPadEnd pkpCap pkpBuf
      ⟨hpkp32, hpkpPadE, hpkpCap63, hpkpLe, hpkpBufNe, hpkpBufBnd⟩ hpkp0)
    (by dsimp only [ptsToU64, ptsToU32]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  sep_rw [← hreg_p]
  -- Pair `(spF + 0xc8, spF + 0xd0)` and `(spF + 0x38, spF + 0x40)` and split `spF + 0x9a0` for `b06Win1d98Atom`
  have hp_c8 := ptsToU64_pair_eq (spF + 0xc8#64) o2 o1
  have hp_38 := ptsToU64_pair_eq (spF + 0x38#64) 1#64 (word64OfBytesLE scBs104 0)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp_c8 hp_38
  sep_rw [hp_c8, hp_38]
  sep_rw [
    ← uninit_merge_off spF 0x9a0 0x100 0x1e0 0xaa0 0x2e0,
    ← uninit_merge_off spF 0xaa0 0x158 0x88 0xbf8 0x1e0,
    ← uninit_merge_off spF 0xaa0 8 0x150 0xaa8 0x158,
    ← uninit_merge_off spF 0xaa8 8 0x148 0xab0 0x150,
    ← uninit_merge_off spF 0xab0 8 0x140 0xab8 0x148,
    ← uninit_merge_off spF 0xab8 8 0x138 0xac0 0x140,
    ← uninit_merge_off spF 0xac0 8 0x130 0xac8 0x138,
    ← uninit_merge_off spF 0xac8 8 0x128 0xad0 0x130,
    ← uninit_merge_off spF 0xad0 8 0x120 0xad8 0x128,
    ← uninit_merge_off spF 0xad8 8 0x118 0xae0 0x120,
    ← uninit_merge_off spF 0xae0 8 0x110 0xae8 0x118,
    ← uninit_merge_off spF 0xae8 8 0x108 0xaf0 0x110,
    ← uninit_merge_off spF 0xaf0 8 0x100 0xaf8 0x108,
    ← uninit_merge_off spF 0xaf8 8 0xf8 0xb00 0x100,
    ← uninit_merge_off spF 0xb00 8 0xf0 0xb08 0xf8,
    ← uninit_merge_off spF 0xb08 8 0xe8 0xb10 0xf0,
    ← uninit_merge_off spF 0xb10 8 0xe0 0xb18 0xe8,
    ← uninit_merge_off spF 0xb18 8 0xd8 0xb20 0xe0,
    ← uninit_merge_off spF 0xb20 8 0xd0 0xb28 0xd8,
    ← uninit_merge_off spF 0xb28 8 0xc8 0xb30 0xd0,
    ← uninit_merge_off spF 0xb30 8 0xc0 0xb38 0xc8,
    ← uninit_merge_off spF 0xb38 16 0xb0 0xb48 0xc0,
    ← uninit_merge_off spF 0xb48 16 0xa0 0xb58 0xb0,
    ← uninit_merge_off spF 0xb58 16 0x90 0xb68 0xa0,
    ← uninit_merge_off spF 0xb68 16 0x80 0xb78 0x90,
    ← uninit_merge_off spF 0xb78 16 0x70 0xb88 0x80,
    ← uninit_merge_off spF 0xb88 16 0x60 0xb98 0x70,
    ← uninit_merge_off spF 0xb98 8 0x58 0xba0 0x60,
    ← uninit_merge_off spF 0xba0 8 0x50 0xba8 0x58,
    ← uninit_merge_off spF 0xba8 8 0x48 0xbb0 0x50,
    ← uninit_merge_off spF 0xbb0 4 0x44 0xbb4 0x48,
    ← uninit_merge_off spF 0xbb4 4 0x40 0xbb8 0x44,
    ← uninit_merge_off spF 0xbb8 8 0x38 0xbc0 0x40,
    ← uninit_merge_off spF 0xbc0 4 0x34 0xbc4 0x38,
    ← uninit_merge_off spF 0xbc4 4 0x30 0xbc8 0x34,
    ← uninit_merge_off spF 0xbc8 8 0x28 0xbd0 0x30,
    ← uninit_merge_off spF 0xbd0 8 0x20 0xbd8 0x28,
    ← uninit_merge_off spF 0xbd8 8 0x18 0xbe0 0x20,
    ← uninit_merge_off spF 0xbe0 4 0x14 0xbe4 0x18,
    ← uninit_merge_off spF 0xbe4 4 0x10 0xbe8 0x14,
    ← uninit_merge_off spF 0xbe8 4 12 0xbec 0x10,
    ← uninit_merge_off spF 0xbec 4 8 0xbf0 12
  ]
  -- Window 4: `b06Win1d98Atom` (`+0x1d98..+0x1e98`)
  refine reaches_with_sub bug06MdpAtom b06Win1d98Atom 0x1d98 0 hmdp hno_ven b06Win1d98Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub1d98 _ => ?_
  have _ := hsub1d98
  sym_steps 63; sym_branch hne_ver
  · exfalso
    have hve : (if (sd.sessionVersion == 0#32) = true then 2#32 else sd.sessionVersion) =
        pm.message.messageVersion.zeroExtend 32 := hver_eq
    simp only [bne_iff_ne, ne_eq] at hne_ver
    apply hne_ver
    by_cases hv0 : sd.sessionVersion = 0#32 <;> simp [hv0] at hve ⊢ <;> exact hve
  sym_bind_regs r1e98
  have hsimd_1e98 : SimdV10To15Eq rb0 r1e98 := simdV10To15Eq_upd hsimd_1d98
  b06_exit_to ctx 0x1e98#64
  rw [hcs_mpq.d8_eq, hcs_apq.d8_eq, hcs_spq.d8_eq, hcs_mal.d8_eq, hcs_aal.d8_eq, hcs_sal.d8_eq,
      zext128_trunc64]
  -- Materialize 4-byte padding slots for cloned `ppk`/`pkp` and pack `SessionStructureOwn` at `spF + 0xaa0`
  refine reaches_mat_uninit (spF + 0xbc4#64) 4 (by sep_frame; exact Entails.rfl) fun padPpkDst hpPpkDst => ?_
  refine reaches_mat_uninit (spF + 0xbe4#64) 4 (by sep_frame; exact Entails.rfl) fun padPkpDst hpPkpDst => ?_
  have hrcOut_wand :
      (ProtoChainOwn m.Block rcOut .full rc ∗ m.Block rcOut 104) ⊢
      ((ptsToU64 ((spF + 0xaa0#64) + 0x48#64) .full 1#64 ∗
        ptsToU64 ((spF + 0xaa0#64) + 0x50#64) .full rcOut ∗
        ptsToU64 ((spF + 0xaa0#64) + 0x58#64) .full 1#64) -∗
        VecProtoChainOwn m.Block ((spF + 0xaa0#64) + 0x48#64) .full [rc]) := by
    refine sepImp_intro ?_
    dsimp only [VecProtoChainOwn, List.length_singleton]
    refine Entails.trans ?_ (sepExists_intro _ 1); refine Entails.trans ?_ (sepExists_intro _ rcOut)
    rw [pure_eq_emp ⟨by bv_omega, Nat.le_refl _, by decide, by decide, hrcOut_ne, hrcOut_al, hrcOut_bnd⟩, emp_sepConj]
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
    exact clonedVecParts_nonempty hppk0 (by omega) hoPpk_ne hoPpk_bnd
  have hpkp_parts :
      (ptsTo oPkp .full pkp.ciphertext ∗ m.Block oPkp pkp.ciphertext.length) ⊢
      ClonedOptPkpParts m.Block (BitVec.ofNat 64 pkp.ciphertext.length) oPkp pkp.preKeyId
        sd.pendingKyberPreKey := by
    rw [hpkp_eq]; dsimp only [ClonedOptPkpParts]
    rw [pure_eq_emp ⟨rfl, rfl⟩, emp_sepConj]
    exact clonedVecParts_nonempty hpkp0 (by omega) hoPkp_ne hoPkp_bnd
  refine reaches_apply_sub hrcOut_wand (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub hppk_parts (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub hpkp_parts (by sep_frame; exact Entails.rfl) ?_
  have hsc_wand_opt :
      ((ptsToU64 (spF + 0xb30#64) .full (word64OfBytesLE scBs104 0) ∗
        Words96At (spF + 0xb38#64) (scBs104.drop 8)) -∗
        ProtoChainOwn m.Block (spF + 0xb30#64) .full sc) =
      ((ptsToU64 ((spF + 0xaa0#64) + 0x90#64) .full (word64OfBytesLE scBs104 0) ∗
        Words96At ((spF + 0xaa0#64) + 0x98#64) (scBs104.drop 8)) -∗
        OptProtoChainOwn m.Block ((spF + 0xaa0#64) + 0x90#64) .full sd.senderChain) := by
    rw [hsc_eq]; dsimp only [OptProtoChainOwn]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_apply_sub (Entails.of_eq hsc_wand_opt)
    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  have hpack_ss := pack_cloned_ss (block := m.Block) (base := spF + 0xaa0#64)
    (o1 := o1) (o2 := o2) (o3 := o3) (oAlice := oAlice) (oPq := oPq)
    (scW0 := word64OfBytesLE scBs104 0) (rcOut := rcOut)
    (ppkWCap := BitVec.ofNat 64 ppk.baseKey.length) (ppkWBuf := oPpk) (ppkWTs := ppk.timestamp)
    (pkpWCap := BitVec.ofNat 64 pkp.ciphertext.length) (pkpWBuf := oPkp)
    (ppkWOpt0 := word32OfBytesLE (ppkIdBytes ppk.preKeyId ppkPadOpt) 0)
    (ppkWOpt1 := word32OfBytesLE ((ppkIdBytes ppk.preKeyId ppkPadOpt).drop 4) 0)
    (ppkWSpk := ppk.signedPreKeyId) (pkpWId := pkp.preKeyId)
    (scTail96 := scBs104.drop 8) (padPpkDst := padPpkDst) (padPkpDst := padPkpDst) (sd := sd)
    (by bv_omega) hpPpkDst hpPkpDst
  rw [hrc_eq] at hpack_ss
  simp only [List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd] at hpack_ss
  refine reaches_apply_sub hpack_ss
    (by dsimp only [Words96At, ptsToU128, ptsToU64, ptsToU32]
        simp only [BitVec.add_assoc, BitVec.reduceAdd, List.drop_drop, Nat.reduceAdd]
        sep_frame; exact Entails.rfl) ?_
  -- Exit `SynOpkPool` and clean up temporary stack slots
  refine reaches_apply_sub (hpool.exit paP10 saP10) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_at (spF + 0x8#64) 8 ?_
  refine reaches_forget_at (spF + 0x10#64) 8 ?_
  refine reaches_forget_at (spF + 0x18#64) 8 ?_
  refine reaches_forget_at (spF + 0x20#64) 4 ?_
  refine reaches_forget_at (spF + 0x24#64) 4 ?_
  refine reaches_forget_at (spF + 0x28#64) 8 ?_ (hlen := by simp)
  refine reaches_forget_at (spF + 0x30#64) 8 ?_
  refine reaches_forget_at (spF + 0x38#64) 16 ?_ (hlen := by simp)
  refine reaches_forget_at (spF + 0x48#64) 8 ?_
  refine reaches_forget_at (spF + 0x54#64) 4 ?_
  refine reaches_forget_at (spF + 0x80#64) 8 ?_
  refine reaches_forget_at (spF + 0xa0#64) 4 ?_
  refine reaches_forget_at (spF + 0xc0#64) 4 ?_
  refine reaches_forget_at (spF + 0xc8#64) 16 ?_ (hlen := by simp)
  refine reaches_forget_at (spF + 0x940#64) 32 ?_ (hlen := by simp)
  refine reaches_forget_at (spF + 0x960#64) 32 ?_ (hlen := by simp)
  refine reaches_forget_at (spF + 0x980#64) 32 ?_ (hlen := by simp)
  sep_rw [
    uninit_merge_off spF 8 8 8 0x10 16,
    uninit_merge_off spF 8 16 8 0x18 24,
    uninit_merge_off spF 8 24 4 0x20 28,
    uninit_merge_off spF 8 28 4 0x24 32,
    uninit_merge_off spF 8 32 8 0x28 40,
    uninit_merge_off spF 8 40 8 0x30 48,
    uninit_merge_off spF 8 48 16 0x38 64,
    uninit_merge_off spF 8 64 8 0x48 72,
    uninit_merge_off spF 8 72 4 0x50 76,
    uninit_merge_off spF 8 76 4 0x54 80,
    uninit_merge_off spF 0x940 32 32 0x960 64,
    uninit_merge_off spF 0x940 64 32 0x980 96,
    uninit_merge_off spF 0x940 96 0x100 0x9a0 0x160
  ]
  exact Reaches.mono_pre (by sep_perm) (hcont r1e98 rfl rfl rfl hsimd_1e98)

set_option maxHeartbeats 600000 in
private theorem b06_stage2a_clone_head_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (a : MdpArgs) (PoolHeap : Nat → Nat → SepProp)
    {rb0 r1 : MachineRegs} {rem paP0 saP0 : Nat}
    {dqCt : Dfrac} {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))}
    {sd : ProtoSessionData} {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmc_sym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hmdp : ctx ⊢ CodeAtomLoaded bug06MdpAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hpool : SynOpkPoolFor PoolHeap onExit pl ctx m bug06ChainCloneId)
    (ha : MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem : 208 + m.mallocStackNeed ≤ rem)
    (h10 : sd.localIdentityPublic.length ≠ 0)
    (h20 : sd.remoteIdentityPublic.length ≠ 0)
    (h30 : sd.rootKey.length ≠ 0)
    (hm1 : sd.localIdentityPublic.length ≤ MAX_MALLOC_REQ)
    (hm2 : sd.remoteIdentityPublic.length ≤ MAX_MALLOC_REQ)
    (hm3 : sd.rootKey.length ≤ MAX_MALLOC_REQ)
    (hpa0 : mallocPhysCost sd.localIdentityPublic.length +
      mallocPhysCost sd.remoteIdentityPublic.length +
      mallocPhysCost sd.rootKey.length ≤ paP0)
    (hsa0 : mallocSlotsCost sd.localIdentityPublic.length +
      mallocSlotsCost sd.remoteIdentityPublic.length +
      mallocSlotsCost sd.rootKey.length ≤ saP0)
    (hr_sp : r1.sp = rb0.sp - 0xcf0#64) (hr_19 : r1.x19 = a.futPtr)
    (hr_26 : r1.x26 = a.pollSretPtr) (hr_10 : r1.x10 = a.remoteAddrPtr)
    (hr_25 : r1.x25 = a.ctPtr + 0xc8#64) (hr_24 : r1.x24.truncate 32 = 0#32)
    (hr_23 : r1.x23.truncate 32 = 2#32) (hr_11 : r1.x11 = (-2#64 : BitVec 64))
    (hsimd1 : SimdV10To15Eq rb0 r1)
    (hcont : ∀ (r19c4 : MachineRegs) (o1 o2 o3 : BitVec 64),
      r19c4.sp = rb0.sp - 0xcf0#64 → r19c4.x19 = a.futPtr →
      r19c4.x21 = BitVec.ofNat 64 sd.remoteIdentityPublic.length →
      r19c4.x23 = BitVec.ofNat 64 sd.localIdentityPublic.length →
      r19c4.x24 = BitVec.ofNat 64 sd.rootKey.length →
      r19c4.x27 = (rb0.sp - 0xcf0#64) + 0x380#64 →
      r19c4.x28 = sd.sessionVersion.zeroExtend 64 →
      SimdV10To15Eq rb0 r19c4 →
      let spF := rb0.sp - 0xcf0#64
      let paP3 := paP0 - mallocPhysCost sd.localIdentityPublic.length -
        mallocPhysCost sd.remoteIdentityPublic.length - mallocPhysCost sd.rootKey.length
      let saP3 := saP0 - mallocSlotsCost sd.localIdentityPublic.length -
        mallocSlotsCost sd.remoteIdentityPublic.length - mallocSlotsCost sd.rootKey.length
      Reaches onExit (pl.atomAddr bug06MdpAtom.id + 0x19c4#64)
        (ctx ∗ regsOwn r19c4 ∗ StackBelow spF rem ∗
          MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
          SessionStructureOwn m.Block (a.futPtr + 0xf8#64) .full sd ∗
          ptsToUninit (a.futPtr + 0x250#64) 0x48 ∗
          ptsToU32 (a.futPtr + 0x298#64) .full 2#32 ∗
          ptsToUninit (a.futPtr + 0x29c#64) 0x24 ∗
          ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
          ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
          ptsToUninit spF 0x48 ∗
          ptsToU64 (spF + 0x48#64) .full o3 ∗
          ptsToUninit (spF + 0x50#64) 8 ∗
          ptsToU64 (spF + 0x58#64) .full (a.futPtr + 0xf8#64) ∗
          ptsToU64 (spF + 0x60#64) .full (a.ctPtr + 0xc8#64) ∗
          ptsToU64 (spF + 0x68#64) .full a.remoteAddrPtr ∗
          ptsToU64 (spF + 0x70#64) .full (a.futPtr + 0xe0#64) ∗
          ptsToU64 (spF + 0x78#64) .full a.pollSretPtr ∗
          ptsToUninit (spF + 0x80#64) 0x18 ∗
          ptsToU64 (spF + 0x98#64) .full a.localAddrPtr ∗
          ptsToUninit (spF + 0xa0#64) 0x10 ∗
          ptsToU64 (spF + 0xb0#64) .full a.cxPtr ∗
          ptsToU64 (spF + 0xb8#64) .full a.ctPtr ∗
          ptsToU32 (spF + 0xc0#64) .full (pm.message.messageVersion.zeroExtend 32) ∗
          ptsToUninit (spF + 0xc4#64) 4 ∗
          ptsToU64 (spF + 0xc8#64) .full o2 ∗
          ptsToU64 (spF + 0xd0#64) .full o1 ∗
          ptsToUninit (spF + 0xd8#64) 0x2d8 ∗
          ptsToU64 (spF + 0x3b0#64) .full a.remoteAddrPtr ∗
          ptsToUninit (spF + 0x3b8#64) 4 ∗
          ptsToU8 (spF + 0x3bc#64) .full 3#8 ∗
          ptsToUninit (spF + 0x3bd#64) 3 ∗
          ptsToU64 (spF + 0x3c0#64) .full (spF + 0x3bc#64) ∗
          ptsToU64 (spF + 0x3c8#64) .full a.ctPtr ∗
          ptsToU64 (spF + 0x3d0#64) .full (spF + 0x3b0#64) ∗
          ptsToU64 (spF + 0x3d8#64) .full 0#64 ∗
          ptsToU64 (spF + 0x3e0#64) .full 8#64 ∗
          ptsToU64 (spF + 0x3e8#64) .full 0#64 ∗
          ClonedVecParts m.Block o1 sd.localIdentityPublic ∗
          ClonedVecParts m.Block o2 sd.remoteIdentityPublic ∗
          ClonedVecParts m.Block o3 sd.rootKey ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          PoolHeap paP3 saP3 ∗ Frame) post) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr bug06MdpAtom.id + 0x1874#64)
      (ctx ∗ regsOwn r1 ∗ StackBelow spF rem ∗
        MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        SessionStructureOwn m.Block (a.futPtr + 0xf8#64) .full sd ∗
        ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗
        ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
        ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
        ptsToUninit spF 0xb0 ∗
        ptsToU64 (spF + 0xb0#64) .full a.cxPtr ∗
        ptsToUninit (spF + 0xb8#64) 0x338 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        PoolHeap paP0 saP0 ∗ Frame) post := by
  intro spF
  have hlt63 := max_malloc_req_lt_pow63
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hspF_bnd : spF.toNat + 0xc80 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hfut_bnd : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hshim0 := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hplR hrt
  have hmem_ok : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs) :=
    fun dq bs => memcpy_uninit_of_code dq bs hmc_sym hmc_code
  -- Split `a.futPtr + 0x250..0x2c0`, `a.futPtr + 0x2c1..0x7d8`, and `spF` scratch slots for `b06Win1874Atom`
  sep_rw [
    ← uninit_merge_off a.futPtr 0x250 8 0x68 0x258 0x70,
    ← uninit_merge_off a.futPtr 0x258 8 0x60 0x260 0x68,
    ← uninit_merge_off a.futPtr 0x260 8 0x58 0x268 0x60,
    ← uninit_merge_off a.futPtr 0x268 4 0x54 0x26c 0x58,
    ← uninit_merge_off a.futPtr 0x26c 4 0x50 0x270 0x54,
    ← uninit_merge_off a.futPtr 0x270 8 0x48 0x278 0x50,
    ← uninit_merge_off a.futPtr 0x278 8 0x40 0x280 0x48,
    ← uninit_merge_off a.futPtr 0x280 0x18 0x28 0x298 0x40,
    ← uninit_merge_off a.futPtr 0x298 16 0x18 0x2a8 0x28,
    ← uninit_merge_off a.futPtr 0x2a8 4 0x14 0x2ac 0x18,
    ← uninit_merge_off a.futPtr 0x2c1 0xcf 0x448 0x390 0x517,
    ← uninit_merge_off a.futPtr 0x390 1 0x447 0x391 0x448,
    ← uninit_merge spF 0x48 0x68 0xb0,
    ← uninit_merge_off spF 0x48 8 0x60 0x50 0x68,
    ← uninit_merge_off spF 0x50 8 0x58 0x58 0x60,
    ← uninit_merge_off spF 0x58 16 0x48 0x68 0x58,
    ← uninit_merge_off spF 0x68 8 0x40 0x70 0x48,
    ← uninit_merge_off spF 0x70 16 0x30 0x80 0x40,
    ← uninit_merge_off spF 0x80 0x18 0x18 0x98 0x30,
    ← uninit_merge_off spF 0x98 8 0x10 0xa0 0x18,
    ← uninit_merge_off spF 0xb8 8 0x330 0xc0 0x338,
    ← uninit_merge_off spF 0xc0 4 0x32c 0xc4 0x330,
    ← uninit_merge_off spF 0xc4 4 0x328 0xc8 0x32c,
    ← uninit_merge_off spF 0xc8 8 0x320 0xd0 0x328,
    ← uninit_merge_off spF 0xd0 8 0x318 0xd8 0x320,
    ← uninit_merge_off spF 0xd8 0x2d8 0x40 0x3b0 0x318,
    ← uninit_merge_off spF 0x3b0 8 0x38 0x3b8 0x40,
    ← uninit_merge_off spF 0x3b8 4 0x34 0x3bc 0x38,
    ← uninit_merge_off spF 0x3bc 1 0x33 0x3bd 0x34,
    ← uninit_merge_off spF 0x3bd 3 0x30 0x3c0 0x33,
    ← uninit_merge_off spF 0x3c0 8 0x28 0x3c8 0x30,
    ← uninit_merge_off spF 0x3c8 8 0x20 0x3d0 0x28,
    ← uninit_merge_off spF 0x3d0 8 0x18 0x3d8 0x20,
    ← uninit_merge_off spF 0x3d8 8 0x10 0x3e0 0x18,
    ← uninit_merge_off spF 0x3e0 8 8 0x3e8 0x10
  ]
  -- Peek `cap0` of `SessionStructureOwn` at `a.futPtr + 0xf8` and `messageVersion` at `a.ctPtr + 0x70`
  refine reaches_apply_sub (sessionStructure_peek_cap (a.futPtr + 0xf8#64) sd)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨cap0, RestSS, hcap63⟩
  refine reaches_apply_sub (pksm_peek_msgVer m.Block a.ctPtr dqCt pm innerAddrs)
    (by sep_frame; exact Entails.rfl) ?_
  have hp70 := ptsToU64_pair_eq (a.futPtr + 0x70#64) a.ctPtr a.remoteAddrPtr
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp70
  dsimp only [MdpArgsBlock]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [hp70]
  -- Window 1: `b06Win1874Atom` (`+0x1874..+0x19c4`)
  refine reaches_with_sub bug06MdpAtom b06Win1874Atom 0x1874 0 hmdp hno_ven b06Win1874Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub1874 hven1874 => ?_
  have _ := hsub1874
  have _ := hven1874 b06Win1874Atom.id 0xcc; have _ := hven1874 b06Win1874Atom.id 0xd8
  have _ := hven1874 b06Win1874Atom.id 0xec; have _ := hven1874 b06Win1874Atom.id 0xfc
  have _ := hven1874 b06Win1874Atom.id 0x108; have _ := hven1874 b06Win1874Atom.id 0x11c
  have _ := hven1874 b06Win1874Atom.id 0x12c; have _ := hven1874 b06Win1874Atom.id 0x138
  have _ := hven1874 b06Win1874Atom.id 0x14c
  rw [regs_eq_of_fields r1
    { r1 with sp := spF, x19 := a.futPtr, x26 := a.pollSretPtr, x10 := a.remoteAddrPtr,
              x25 := a.ctPtr + 0xc8#64, x11 := (-2#64 : BitVec 64) }
    (hsp := hr_sp) (h19 := hr_19) (h26 := hr_26) (h10 := hr_10) (h25 := hr_25) (h11 := hr_11)]
  sym_steps to 0x38
  -- Pair `a.futPtr + 0x258` and `a.futPtr + 0x260` for `ldr q0, [x8]` at `0x4c` (`0x18c0`)
  have hp258 := ptsToU64_pair_eq (a.futPtr + 0x258#64)
    ((BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 r1.x24) <<< 8)) &&&
        ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 8 - 1)) |||
      (r1.x23 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 8 - 1)) |||
      (r1.x12 <<< 32)) r1.x27
  dsimp only [ptsToU64] at hp258
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp258
  sep_rw [hp258]
  sym_steps to 0xb8
  sym_branch hcmn0
  · exact False.elim (Bool.eq_false_iff.mp (ofNat64_add_one_ne_zero hcap63) hcmn0)
  -- Restore `SessionStructureOwn` and `PreKeySignalMessageOwn` before unpacking fields
  have hrestore_ss0 :
      (ptsToU64 (a.futPtr + 0xf8#64) .full (BitVec.ofNat 64 cap0) ∗ RestSS ∗
        ((ptsToU64 (a.futPtr + 0xf8#64) .full (BitVec.ofNat 64 cap0) ∗ RestSS) -∗
          SessionStructureOwn m.Block (a.futPtr + 0xf8#64) .full sd)) ⊢
      SessionStructureOwn m.Block (a.futPtr + 0xf8#64) .full sd := by
    rw [← sepConj_assoc]; exact sepImp_mp_swap _ _
  refine reaches_apply_sub hrestore_ss0 (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (sepImp_mp_swap (ptsToU8 (a.ctPtr + 0x70#64) dqCt pm.message.messageVersion)
      (PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs))
    (by dsimp only [ptsToU8]; sep_frame; exact Entails.rfl) ?_
  -- Unpack `SessionStructureOwn` and its first 3 non-empty `Vec<u8>` fields
  dsimp only [SessionStructureOwn]
  sym_open_inv as ⟨hss344⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [unpack_rustVecU8_nonempty m.Block (a.futPtr + 0xf8#64) sd.localIdentityPublic h10]
  sym_open_inv as ⟨b1, hbnd1⟩
  sep_rw [unpack_rustVecU8_nonempty m.Block (a.futPtr + 0x110#64) sd.remoteIdentityPublic h20]
  sym_open_inv as ⟨b2, hbnd2⟩
  sep_rw [unpack_rustVecU8_nonempty m.Block (a.futPtr + 0x128#64) sd.rootKey h30]
  sym_open_inv as ⟨b3, hbnd3⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  -- Clone `localIdentityPublic` (`0x1930..0x1964`)
  sym_steps 3; sym_branch hcbz1
  · exact False.elim (h10 ((ofNat64_eq_zero_iff (by omega)).mp hcbz1))
  sym_steps 1
  sym_call (liftSubSymOk bug06MdpAtom.id b06Win1874Atom 0x1874 hshim0)
  have hcs_s1 := ‹CalleeSavedPreserved _ _›
  sym_steps 2
  obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (n := sd.localIdentityPublic.length) (pa := paP0) (sa := saP0)
    (by omega) hm1 (by omega) (by omega)
  sym_call (liftSubSymOk bug06MdpAtom.id b06Win1874Atom 0x1874 (hpool.alloc_std_ok paP0 saP0))
  have hcs_a1 := ‹CalleeSavedPreserved _ _›
  sym_bind_regs rA1; let o1 := rA1.x0
  rw [ofNat64_toNat (by omega)]
  refine reaches_strip_alloc_pure (o := o1) (n := sd.localIdentityPublic.length)
    (by sep_frame; exact Entails.rfl) fun ho1_ne _ ho1_bnd => ?_
  sym_branch hcbz_o1
  · exact False.elim (ho1_ne (by simpa using hcbz_o1))
  sym_steps 4
  obtain ⟨_, _, _⟩ := memcpy_u8_pure (n := sd.localIdentityPublic.length) (dst := o1) (src := b1) hm1 ho1_bnd hbnd1
  sym_call (liftSubSymOk bug06MdpAtom.id b06Win1874Atom 0x1874 (hmem_ok .full sd.localIdentityPublic))
  have hcs_m1 := ‹CalleeSavedPreserved _ _›
  -- Clone `remoteIdentityPublic` (`0x1964..0x1994`)
  sym_steps 1; sym_branch hcbz2
  · exact False.elim (h20 ((ofNat64_eq_zero_iff (by omega)).mp hcbz2))
  sym_steps 1
  sym_call (liftSubSymOk bug06MdpAtom.id b06Win1874Atom 0x1874 hshim0)
  have hcs_s2 := ‹CalleeSavedPreserved _ _›
  sym_steps 2
  let paP1 := paP0 - mallocPhysCost sd.localIdentityPublic.length
  let saP1 := saP0 - mallocSlotsCost sd.localIdentityPublic.length
  obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (n := sd.remoteIdentityPublic.length) (pa := paP1) (sa := saP1)
    (by omega) hm2 (by omega) (by omega)
  sym_call (liftSubSymOk bug06MdpAtom.id b06Win1874Atom 0x1874 (hpool.alloc_std_ok paP1 saP1))
  have hcs_a2 := ‹CalleeSavedPreserved _ _›
  sym_bind_regs rA2; let o2 := rA2.x0
  rw [ofNat64_toNat (by omega)]
  refine reaches_strip_alloc_pure (o := o2) (n := sd.remoteIdentityPublic.length)
    (by sep_frame; exact Entails.rfl) fun ho2_ne _ ho2_bnd => ?_
  sym_branch hcbz_o2
  · exact False.elim (ho2_ne (by simpa using hcbz_o2))
  sym_steps 4
  obtain ⟨_, _, _⟩ := memcpy_u8_pure (n := sd.remoteIdentityPublic.length) (dst := o2) (src := b2) hm2 ho2_bnd hbnd2
  sym_call (liftSubSymOk bug06MdpAtom.id b06Win1874Atom 0x1874 (hmem_ok .full sd.remoteIdentityPublic))
  have hcs_m2 := ‹CalleeSavedPreserved _ _›
  -- Clone `rootKey` (`0x1994..0x19c4`)
  sym_steps 1; sym_branch hcbz3
  · exact False.elim (h30 ((ofNat64_eq_zero_iff (by omega)).mp hcbz3))
  sym_steps 1
  sym_call (liftSubSymOk bug06MdpAtom.id b06Win1874Atom 0x1874 hshim0)
  have hcs_s3 := ‹CalleeSavedPreserved _ _›
  sym_steps 2
  let paP2 := paP1 - mallocPhysCost sd.remoteIdentityPublic.length
  let saP2 := saP1 - mallocSlotsCost sd.remoteIdentityPublic.length
  obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (n := sd.rootKey.length) (pa := paP2) (sa := saP2)
    (by omega) hm3 (by omega) (by omega)
  sym_call (liftSubSymOk bug06MdpAtom.id b06Win1874Atom 0x1874 (hpool.alloc_std_ok paP2 saP2))
  have hcs_a3 := ‹CalleeSavedPreserved _ _›
  sym_bind_regs rA3; let o3 := rA3.x0
  rw [ofNat64_toNat (by omega)]
  refine reaches_strip_alloc_pure (o := o3) (n := sd.rootKey.length)
    (by sep_frame; exact Entails.rfl) fun ho3_ne _ ho3_bnd => ?_
  sym_branch hcbz_o3
  · exact False.elim (ho3_ne (by simpa using hcbz_o3))
  sym_steps 4
  obtain ⟨_, _, _⟩ := memcpy_u8_pure (n := sd.rootKey.length) (dst := o3) (src := b3) hm3 ho3_bnd hbnd3
  sym_call (liftSubSymOk bug06MdpAtom.id b06Win1874Atom 0x1874 (hmem_ok .full sd.rootKey))
  have hcs_m3 := ‹CalleeSavedPreserved _ _›
  sym_bind_regs r19c4
  have hsimd_19c4 : SimdV10To15Eq rb0 r19c4 :=
    simd_after_call (simd_after_call (simd_after_call (simd_after_call
      (simd_after_call (simd_after_call (simd_after_call (simd_after_call
        (simd_after_call hsimd1 hcs_s1) hcs_a1) hcs_m1) hcs_s2) hcs_a2) hcs_m2) hcs_s3) hcs_a3) hcs_m3
  b06_exit_to ctx 0x19c4#64
  -- Repack first 3 source `Vec<u8>` + `SessionStructureOwn`, unpair `a.futPtr + 0x70`, extract `pko = 2#32`
  refine reaches_apply_sub
    (repack_vec_nonempty m.Block (a.futPtr + 0xf8#64) b1 o1 h10 (by omega) ho1_ne ho1_bnd)
    (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub
    (repack_vec_nonempty m.Block (a.futPtr + 0x110#64) b2 o2 h20 (by omega) ho2_ne ho2_bnd)
    (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub
    (repack_vec_nonempty m.Block (a.futPtr + 0x128#64) b3 o3 h30 (by omega) ho3_ne ho3_bnd)
    (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  have hrepack_ss1 :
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
    dsimp only [SessionStructureOwn]; rw [pure_eq_emp hss344, emp_sepConj]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  refine reaches_apply_sub hrepack_ss1 (by sep_frame; exact Entails.rfl) ?_
  sep_rw [← hp70]
  have hp58_unp := (ptsToU64_pair_eq (spF + 0x58#64) (a.futPtr + 0xf8#64) (a.ctPtr + 0xc8#64)).symm
  have hp70s_unp := (ptsToU64_pair_eq (spF + 0x70#64) ((a.futPtr + 0xf8#64) - 0x18#64) a.pollSretPtr).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp58_unp hp70s_unp
  sep_rw [hp58_unp, hp70s_unp]
  rw [show (a.futPtr + 0xf8#64) - 0x18#64 = a.futPtr + 0xe0#64 by bv_omega]
  simp only [leBytes128_append64]
  have hpko_298 := split_pko16_u32 (a.futPtr + 0x298#64) _ r1.x27 (pko_word_low32 r1.x12 hr_24 hr_23)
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
  refine reaches_forget_at (a.futPtr + 0x390#64) 1 ?_
  sep_rw [
    uninit_merge_off a.futPtr 0x250 8 16 0x258 24,
    uninit_merge_off a.futPtr 0x250 24 4 0x268 28,
    uninit_merge_off a.futPtr 0x250 28 4 0x26c 32,
    uninit_merge_off a.futPtr 0x250 32 8 0x270 40,
    uninit_merge_off a.futPtr 0x250 40 8 0x278 48,
    uninit_merge_off a.futPtr 0x250 48 0x18 0x280 0x48,
    uninit_merge_off a.futPtr 0x29c 12 4 0x2a8 16,
    uninit_merge_off a.futPtr 0x29c 16 0x14 0x2ac 0x24,
    uninit_merge_off a.futPtr 0x390 1 0x447 0x391 0x448,
    uninit_merge_off a.futPtr 0x2c1 0xcf 0x448 0x390 0x517
  ]
  exact Reaches.mono_pre
    (by dsimp only [MdpArgsBlock, ptsToU64, ptsToU32, ptsToU8]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        sep_perm)
    (hcont r19c4 o1 o2 o3 rfl rfl rfl rfl rfl rfl rfl hsimd_19c4)

set_option maxHeartbeats 600000 in
private theorem b06_stage2_clone_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (a : MdpArgs)
    {rb0 r1 : MachineRegs} {rem pa1 sa1 : Nat}
    {dqCt : Dfrac} {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))}
    {sd : ProtoSessionData} {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmc_sym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hmdp : ctx ⊢ CodeAtomLoaded bug06MdpAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hpoolAll : SynOpkPool onExit pl ctx m bug06ChainCloneId)
    (ha : MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem : 208 + m.mallocStackNeed ≤ rem)
    (hshape : PromotedCloneShape sd)
    (hcl_bnd : SessionStructureCloneBounded sd)
    (hver_eq : (if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion) =
      pm.message.messageVersion.zeroExtend 32)
    (hpa : SMALL_POOL_ENTRY_PHYS + amortizedSessionClonePhysCost sd ≤ pa1)
    (hsa : SMALL_POOL_ENTRY_SLOTS + amortizedSessionCloneSlotsCost sd ≤ sa1)
    (hr_sp : r1.sp = rb0.sp - 0xcf0#64) (hr_19 : r1.x19 = a.futPtr)
    (hr_26 : r1.x26 = a.pollSretPtr) (hr_10 : r1.x10 = a.remoteAddrPtr)
    (hr_25 : r1.x25 = a.ctPtr + 0xc8#64) (hr_24 : r1.x24.truncate 32 = 0#32)
    (hr_23 : r1.x23.truncate 32 = 2#32) (hr_11 : r1.x11 = (-2#64 : BitVec 64))
    (hsimd1 : SimdV10To15Eq rb0 r1)
    (hcont : ∀ (r2 : MachineRegs) (pa2 sa2 : Nat),
      r2.sp = rb0.sp - 0xcf0#64 → r2.x19 = a.futPtr →
      r2.x24 = (rb0.sp - 0xcf0#64) + 0x380#64 →
      SimdV10To15Eq rb0 r2 →
      pa1 - (SMALL_POOL_ENTRY_PHYS + amortizedSessionClonePhysCost sd) ≤ pa2 →
      sa1 - (SMALL_POOL_ENTRY_SLOTS + amortizedSessionCloneSlotsCost sd) ≤ sa2 →
      let spF := rb0.sp - 0xcf0#64
      Reaches onExit (pl.atomAddr bug06MdpAtom.id + 0x1e98#64)
        (ctx ∗ regsOwn r2 ∗ StackBelow spF rem ∗
          MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
          SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd) ∗
          ptsToUninit a.futPtr 0x70 ∗
          ptsToUninit (a.futPtr + 0x250#64) 0x48 ∗
          ptsToU32 (a.futPtr + 0x298#64) .full 2#32 ∗
          ptsToUninit (a.futPtr + 0x29c#64) 0x24 ∗
          ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
          ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
          ptsToUninit spF 0x58 ∗
          ptsToU64 (spF + 0x58#64) .full (a.futPtr + 0xf8#64) ∗
          ptsToU64 (spF + 0x60#64) .full (a.ctPtr + 0xc8#64) ∗
          ptsToU64 (spF + 0x68#64) .full a.remoteAddrPtr ∗
          ptsToU64 (spF + 0x70#64) .full (a.futPtr + 0xe0#64) ∗
          ptsToU64 (spF + 0x78#64) .full a.pollSretPtr ∗
          ptsToUninit (spF + 0x80#64) 0x18 ∗
          ptsToU64 (spF + 0x98#64) .full a.localAddrPtr ∗
          ptsToUninit (spF + 0xa0#64) 0x10 ∗
          ptsToU64 (spF + 0xb0#64) .full a.cxPtr ∗
          ptsToU64 (spF + 0xb8#64) .full a.ctPtr ∗
          ptsToUninit (spF + 0xc0#64) 0x2f0 ∗
          ptsToU64 (spF + 0x3b0#64) .full a.remoteAddrPtr ∗
          ptsToUninit (spF + 0x3b8#64) 4 ∗
          ptsToU8 (spF + 0x3bc#64) .full 3#8 ∗
          ptsToUninit (spF + 0x3bd#64) 3 ∗
          ptsToU64 (spF + 0x3c0#64) .full (spF + 0x3bc#64) ∗
          ptsToU64 (spF + 0x3c8#64) .full a.ctPtr ∗
          ptsToU64 (spF + 0x3d0#64) .full (spF + 0x3b0#64) ∗
          ptsToU64 (spF + 0x3d8#64) .full 0#64 ∗
          ptsToU64 (spF + 0x3e0#64) .full 8#64 ∗
          ptsToU64 (spF + 0x3e8#64) .full 0#64 ∗
          ptsToUninit (spF + 0x3f0#64) 0x6b0 ∗
          SessionStructureOwn m.Block (spF + 0xaa0#64) .full sd ∗
          ptsToUninit (spF + 0xbf8#64) 0x88 ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          m.Heap pa2 sa2 ∗ Frame) post) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr bug06MdpAtom.id + 0x1874#64)
      (ctx ∗ regsOwn r1 ∗ StackBelow spF rem ∗
        MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd) ∗
        ptsToUninit a.futPtr 0x70 ∗
        ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗
        ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
        ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
        ptsToUninit spF 0xb0 ∗
        ptsToU64 (spF + 0xb0#64) .full a.cxPtr ∗
        ptsToUninit (spF + 0xb8#64) 0xbc8 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        m.Heap pa1 sa1 ∗ Frame) post := by
  intro spF
  rcases hpoolAll with ⟨PoolHeap, hpool⟩
  rcases hshape with ⟨hne1, hne2, hne3, hneA, hnePq, ⟨sc, hsc_eq⟩, ⟨rc, hrc_eq⟩,
    ⟨ppk, hppk_eq, hppk_ne⟩, ⟨pkp, hpkp_eq, hpkp_ne⟩⟩
  have h10 : sd.localIdentityPublic.length ≠ 0 := by simpa [List.length_eq_zero_iff] using hne1
  have h20 : sd.remoteIdentityPublic.length ≠ 0 := by simpa [List.length_eq_zero_iff] using hne2
  have h30 : sd.rootKey.length ≠ 0 := by simpa [List.length_eq_zero_iff] using hne3
  have ha0 : sd.aliceBaseKey.length ≠ 0 := by simpa [List.length_eq_zero_iff] using hneA
  have hpq0 : sd.pqRatchetState.length ≠ 0 := by simpa [List.length_eq_zero_iff] using hnePq
  have hppk0 : ppk.baseKey.length ≠ 0 := by simpa [List.length_eq_zero_iff] using hppk_ne
  have hpkp0 : pkp.ciphertext.length ≠ 0 := by simpa [List.length_eq_zero_iff] using hpkp_ne
  rcases hcl_bnd with ⟨hm1, hm2, hm3, hsc_bnd, hrc_max, hrc_all, hppk_bnd, hpkp_bnd, ha_max, hpq_max⟩
  rw [hsc_eq] at hsc_bnd; rw [hrc_eq] at hrc_max hrc_all
  rw [hppk_eq] at hppk_bnd; rw [hpkp_eq] at hpkp_bnd
  have hrc_bnd : ProtoChainCloneBounded rc := hrc_all rc (.head _)
  have hlt63 := max_malloc_req_lt_pow63
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hspF_bnd : spF.toNat + 0xc80 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hfut_bnd : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hshim0 := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hplR hrt
  have hmem_ok : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs) :=
    fun dq bs => memcpy_uninit_of_code dq bs hmc_sym hmc_code
  -- Compute exact `amortizedSessionClonePhysCost` / `SlotsCost` budget breakdown
  let paP0 := pa1 - SMALL_POOL_ENTRY_PHYS
  let saP0 := sa1 - SMALL_POOL_ENTRY_SLOTS
  have hcost_phys : amortizedSessionClonePhysCost sd =
      mallocPhysCost sd.localIdentityPublic.length +
      mallocPhysCost sd.remoteIdentityPublic.length +
      mallocPhysCost sd.rootKey.length +
      amortizedProtoChainClonePhys sc +
      (mallocPhysCost 104 + amortizedProtoChainClonePhys rc) +
      mallocPhysCost ppk.baseKey.length +
      mallocPhysCost pkp.ciphertext.length +
      mallocPhysCost sd.aliceBaseKey.length +
      mallocPhysCost sd.pqRatchetState.length := by
    unfold amortizedSessionClonePhysCost amortizedOptChainClonePhys
      amortizedVecChainClonePhys optPendingPreKeyClonePhysCost optPendingKyberClonePhysCost
    rw [hsc_eq, hrc_eq, hppk_eq, hpkp_eq]
    simp only [vecU8ClonePhysCost, amortizedChainSliceClonePhys, List.length_singleton,
      h10, h20, h30, ha0, hpq0, hppk0, hpkp0, Nat.one_ne_zero, ↓reduceIte, Nat.mul_one, Nat.add_zero]
  have hcost_slots : amortizedSessionCloneSlotsCost sd =
      mallocSlotsCost sd.localIdentityPublic.length +
      mallocSlotsCost sd.remoteIdentityPublic.length +
      mallocSlotsCost sd.rootKey.length +
      amortizedProtoChainCloneSlots sc +
      (mallocSlotsCost 104 + amortizedProtoChainCloneSlots rc) +
      mallocSlotsCost ppk.baseKey.length +
      mallocSlotsCost pkp.ciphertext.length +
      mallocSlotsCost sd.aliceBaseKey.length +
      mallocSlotsCost sd.pqRatchetState.length := by
    unfold amortizedSessionCloneSlotsCost amortizedOptChainCloneSlots
      amortizedVecChainCloneSlots optPendingPreKeyCloneSlotsCost optPendingKyberCloneSlotsCost
    rw [hsc_eq, hrc_eq, hppk_eq, hpkp_eq]
    simp only [vecU8CloneSlotsCost, amortizedChainSliceCloneSlots, List.length_singleton,
      h10, h20, h30, ha0, hpq0, hppk0, hpkp0, Nat.one_ne_zero, ↓reduceIte, Nat.mul_one, Nat.add_zero]
  -- Enter `SynOpkPool`, split `spF + 0xb8..0xc80`, unpack `SessionRecordRawOwn`, and run `b06_stage2a_clone_head_ok`
  have hpa1_eq : pa1 = paP0 + SMALL_POOL_ENTRY_PHYS := by dsimp only [paP0]; omega
  have hsa1_eq : sa1 = saP0 + SMALL_POOL_ENTRY_SLOTS := by dsimp only [saP0]; omega
  rw [hpa1_eq, hsa1_eq]
  refine reaches_apply_sub (hpool.enter paP0 saP0) (by sep_frame; exact Entails.rfl) ?_
  sep_rw [← uninit_merge_off spF 0xb8 0x338 0x890 0x3f0 0xbc8]
  have hunpack_rec : SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd) ⊢
      ⌜(a.futPtr + 0xe0#64).toNat + 368 ≤ 2 ^ 64⌝ ∗
      RustVecVecU8Own m.Block (a.futPtr + 0xe0#64) .full [] ∗
      SessionStructureOwn m.Block (a.futPtr + 0xf8#64) .full sd := by
    dsimp only [SessionRecordRawOwn, OptSessionStructureOwn]
    rw [show (a.futPtr + 0xe0#64) + 0x18#64 = a.futPtr + 0xf8#64 by bv_omega]; exact Entails.rfl
  refine reaches_apply_sub hunpack_rec (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨hrec368⟩
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (b06_stage2a_clone_head_ok m a PoolHeap hplR hno_ven hmc_sym hmc_code hmdp hrt hpool
      ha hsp0 hf_le hrem h10 h20 h30 hm1 hm2 hm3 (by omega) (by omega)
      hr_sp hr_19 hr_26 hr_10 hr_25 hr_24 hr_23 hr_11 hsimd1
      fun r19c4 o1 o2 o3 hr19_sp hr19_19 hr19_21 hr19_23 hr19_24 hr19_27 hr19_28 hsimd_19c4 => ?_)
  dsimp only
  let paP3 := paP0 - mallocPhysCost sd.localIdentityPublic.length -
    mallocPhysCost sd.remoteIdentityPublic.length - mallocPhysCost sd.rootKey.length
  let saP3 := saP0 - mallocSlotsCost sd.localIdentityPublic.length -
    mallocSlotsCost sd.remoteIdentityPublic.length - mallocSlotsCost sd.rootKey.length
  -- Unpack `SessionStructureOwn` at `a.futPtr + 0xf8` for `b06Win19c4Atom`
  dsimp only [SessionStructureOwn]
  sym_open_inv as ⟨hss344⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  -- Prepare splits for `b06Win19c4Atom` (`+0x19c4..+0x1b14`)
  sep_rw [
    ← uninit_merge spF 8 0x40 0x48,
    ← uninit_merge_off spF 8 8 0x38 0x10 0x40,
    ← uninit_merge_off spF 0x10 8 0x30 0x18 0x38,
    ← uninit_merge_off spF 0x18 8 0x28 0x20 0x30,
    ← uninit_merge_off spF 0x20 4 0x24 0x24 0x28,
    ← uninit_merge_off spF 0x24 4 0x20 0x28 0x24,
    ← uninit_merge_off spF 0x28 8 0x18 0x30 0x20,
    ← uninit_merge_off spF 0x30 8 0x10 0x38 0x18,
    ← uninit_merge_off spF 0x38 8 8 0x40 0x10,
    ← uninit_merge_off spF 0x50 4 4 0x54 8,
    ← uninit_merge_off spF 0x80 8 0x10 0x88 0x18,
    ← uninit_merge_off spF 0xa0 4 12 0xa4 0x10,
    ← uninit_merge_off spF 0x3f0 104 0x828 0x458 0x890,
    ← uninit_merge_off spF 0x458 0x4e8 0x340 0x940 0x828,
    ← uninit_merge_off spF 0x940 32 0x320 0x960 0x340,
    ← uninit_merge_off spF 0x960 32 0x300 0x980 0x320,
    ← uninit_merge_off spF 0x980 32 0x2e0 0x9a0 0x300
  ]
  -- Unpack `senderChain = some sc`, `receiverChains = [rc]`, and `pendingPreKey = some ppk`
  rw [hsc_eq, hrc_eq, hppk_eq]
  dsimp only [OptProtoChainOwn]
  refine reaches_apply_sub (protoChain_peek_cap m.Block (a.futPtr + 0x188#64) sc)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨scCap, hscCap63⟩
  dsimp only [VecProtoChainOwn]
  sym_open_inv as ⟨rcSrcCap, rcSrcBuf, hrc24, hrcLe, hrcCap63, hrcCap104, hrcSrcNe, hrcSrcAl, hrcSrcBnd⟩
  have hrcSrcCapNe : rcSrcCap ≠ 0 := by simp at hrcLe; omega
  simp only [hrcSrcCapNe, List.length_singleton, ↓reduceIte]
  dsimp only [ProtoChainSliceOwn]; rw [sepConj_emp]
  sep_rw [b06_unpack_ppk_nonempty m.Block (a.futPtr + 0x1f0#64) ppk hppk0]
  sym_open_inv as ⟨ppkPadOpt, ppkPadEnd, ppkCap, ppkBuf, hppk48, hppkPadE, hppkPadO,
    hppkCap63, hppkLe, hppkBufNe, hppkBufBnd⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  -- Window 2: `b06Win19c4Atom` (`+0x19c4..+0x1b14`)
  refine reaches_with_sub bug06MdpAtom b06Win19c4Atom 0x19c4 0 hmdp hno_ven b06Win19c4Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub19c4 hven19c4 => ?_
  have _ := hsub19c4
  have _ := hven19c4 b06Win19c4Atom.id 0x1c; have _ := hven19c4 b06Win19c4Atom.id 0x74
  have _ := hven19c4 b06Win19c4Atom.id 0x80; have _ := hven19c4 b06Win19c4Atom.id 0xb8
  have _ := hven19c4 b06Win19c4Atom.id 0x128; have _ := hven19c4 b06Win19c4Atom.id 0x134
  have _ := hven19c4 b06Win19c4Atom.id 0x148
  rw [regs_eq_of_fields r19c4
    { r19c4 with sp := spF, x19 := a.futPtr,
                 x21 := BitVec.ofNat 64 sd.remoteIdentityPublic.length,
                 x23 := BitVec.ofNat 64 sd.localIdentityPublic.length,
                 x24 := BitVec.ofNat 64 sd.rootKey.length,
                 x27 := spF + 0x380#64, x28 := sd.sessionVersion.zeroExtend 64 }
    (hsp := hr19_sp) (h19 := hr19_19) (h21 := hr19_21) (h23 := hr19_23)
    (h24 := hr19_24) (h27 := hr19_27) (h28 := hr19_28)]
  sym_steps 4; sym_branch hcmn_sc
  · exact False.elim (Bool.eq_false_iff.mp (ofNat64_add_one_ne_zero hscCap63) hcmn_sc)
  refine reaches_apply_sub (sepImp_mp_swap (ptsToU64 (a.futPtr + 0x188#64) .full (BitVec.ofNat 64 scCap))
      (ProtoChainOwn m.Block (a.futPtr + 0x188#64) .full sc))
    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  sym_steps 2
  have h3f0_104 : (spF + 0x3f0#64).toNat + 104 ≤ 2 ^ 64 := by bv_omega
  have hsc_p : amortizedProtoChainClonePhys sc ≤ paP3 := by omega
  have hsc_s : amortizedProtoChainCloneSlots sc ≤ saP3 := by omega
  sym_call (liftSubAtomOk bug06MdpAtom.id b06Win19c4Atom 0x19c4
    (hpool.chain_clone_ok m.Block (spF + 0x3f0#64) (a.futPtr + 0x188#64) .full sc paP3 saP3))
  have hcs_sc := ‹CalleeSavedPreserved _ _›
  -- Relocate cloned `senderChain` from `spF + 0x3f0` to `spF + 0xb30`
  have hsc_rel := reloc_protoChain m.Block .full sc (spF + 0x3f0#64) (spF + 0xb30#64) (by bv_omega)
  refine reaches_apply_sub hsc_rel (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨scBs104, hsc104⟩
  have hsc_split : ptsTo (spF + 0x3f0#64) .full scBs104 =
      (ptsToU64 (spF + 0x3f0#64) .full (word64OfBytesLE scBs104 0) ∗
        Words96At (spF + 0x3f8#64) (scBs104.drop 8)) := by
    rw [split_ptsTo_word64 (spF + 0x3f0#64) (n := 96) hsc104,
        show (spF + 0x3f0#64) + 8#64 = spF + 0x3f8#64 by bv_omega,
        ptsTo_eq_words96 (spF + 0x3f8#64) (by simp [hsc104])]
  have hsc_dst_eq : ptsTo (spF + 0xb30#64) .full scBs104 =
      (ptsToU64 (spF + 0xb30#64) .full (word64OfBytesLE scBs104 0) ∗
        Words96At (spF + 0xb38#64) (scBs104.drop 8)) := by
    rw [split_ptsTo_word64 (spF + 0xb30#64) (n := 96) hsc104,
        show (spF + 0xb30#64) + 8#64 = spF + 0xb38#64 by bv_omega,
        ptsTo_eq_words96 (spF + 0xb38#64) (by simp [hsc104])]
  rw [hsc_dst_eq]
  sep_rw [hsc_split]; dsimp only [Words96At]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  -- Step `19e4..1a38` (copies `scTail96` to `Pairs96At (spF + 0x940)`, stores `scW0` at `spF + 0x40`, enters `rc` alloc)
  sym_steps 21
  -- Forget `spF + 0x3f0..0x458` so `Chain::clone` for `rc` can reuse `spF + 0x3f0`
  refine reaches_forget_at (spF + 0x3f0#64) 8 ?_
  refine reaches_forget_at (spF + 0x3f8#64) 16 ?_
  refine reaches_forget_at (spF + 0x408#64) 16 ?_
  refine reaches_forget_at (spF + 0x418#64) 16 ?_
  refine reaches_forget_at (spF + 0x428#64) 16 ?_
  refine reaches_forget_at (spF + 0x438#64) 16 ?_
  refine reaches_forget_at (spF + 0x448#64) 16 ?_
  sep_rw [
    uninit_merge_off spF 0x3f0 8 16 0x3f8 24,
    uninit_merge_off spF 0x3f0 24 16 0x408 40,
    uninit_merge_off spF 0x3f0 40 16 0x418 56,
    uninit_merge_off spF 0x3f0 56 16 0x428 72,
    uninit_merge_off spF 0x3f0 72 16 0x438 88,
    uninit_merge_off spF 0x3f0 88 16 0x448 104
  ]
  -- Allocate `receiverChains` buffer (104 B, align 8)
  sym_call (liftSubSymOk bug06MdpAtom.id b06Win19c4Atom 0x19c4 hshim0)
  have hcs_src := ‹CalleeSavedPreserved _ _›
  sym_steps 2
  let paP4 := paP3 - amortizedProtoChainClonePhys sc
  let saP4 := saP3 - amortizedProtoChainCloneSlots sc
  have hrc1 : 1 ≤ (1#64 * 104#64 : BitVec 64).toNat := by decide
  have hrc2 : (1#64 * 104#64 : BitVec 64).toNat ≤ MAX_MALLOC_REQ := by decide
  have hrc3 : (BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)).toNat ≤ 16 := by decide
  have hrc4 : (BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)).toNat ≤ (1#64 * 104#64 : BitVec 64).toNat := by decide
  have hrc5 : mallocPhysCost (1#64 * 104#64 : BitVec 64).toNat ≤ paP4 := by
    change mallocPhysCost 104 ≤ paP4; omega
  have hrc6 : mallocSlotsCost (1#64 * 104#64 : BitVec 64).toNat ≤ saP4 := by
    change mallocSlotsCost 104 ≤ saP4; omega
  sym_call (liftSubSymOk bug06MdpAtom.id b06Win19c4Atom 0x19c4 (hpool.alloc_std_ok paP4 saP4))
  have hcs_arc := ‹CalleeSavedPreserved _ _›
  sym_bind_regs rArc; let rcOut := rArc.x0
  rw [show (1#64 * BitVec.zeroExtend 64 (BitVec.truncate 32 104#64)).toNat = 104 by decide]
  refine reaches_strip_alloc_pure (o := rcOut) (n := 104)
    (by sep_frame; exact Entails.rfl) fun hrcOut_ne hrcOut_al hrcOut_bnd => ?_
  sym_branch hcbz_rc
  · exact False.elim (hrcOut_ne (by simpa using hcbz_rc))
  -- Split `ptsToUninit rcOut 104` for the 104-byte copy at `1a80..1aac`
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
  sym_call (liftSubAtomOk bug06MdpAtom.id b06Win19c4Atom 0x19c4
    (hpool.chain_clone_ok m.Block (spF + 0x3f0#64) rcSrcBuf .full rc paP5 saP5))
  have hcs_rc := ‹CalleeSavedPreserved _ _›
  -- Relocate cloned `rc` from `spF + 0x3f0` to `rcOut`
  have hrc_rel := reloc_protoChain m.Block .full rc (spF + 0x3f0#64) rcOut hrcOut_bnd
  refine reaches_apply_sub hrc_rel (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨rcBs104, hrc104⟩
  sep_rw [ptsTo_eq_words104 (spF + 0x3f0#64) hrc104]
  dsimp only [Words104At, Words96At]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hp_400 := ptsToU128_pair_eq (spF + 0x400#64)
    (word128OfBytesLE ((rcBs104.take 96).drop 0x10) 0)
    (word128OfBytesLE ((rcBs104.take 96).drop 0x20) 0)
  have hp_420 := ptsToU128_pair_eq (spF + 0x420#64)
    (word128OfBytesLE ((rcBs104.take 96).drop 0x30) 0)
    (word128OfBytesLE ((rcBs104.take 96).drop 0x40) 0)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp_400 hp_420
  sep_rw [hp_400, hp_420]
  -- Copy 104 B to `rcOut`, exit 1-iter loop, check `ppk` cap (`1a80..1ac8`)
  sym_steps 18; sym_branch hcmn_ppk
  · exact False.elim (Bool.eq_false_iff.mp (ofNat64_add_one_ne_zero hppkCap63) hcmn_ppk)
  -- Reassemble `ProtoChainOwn m.Block rcOut .full rc` and forget `spF + 0x3f0..0x458`
  have hrcOut_p0 := (ptsToU128_pair_eq rcOut
    (word128OfBytesLE (rcBs104.take 96) 0)
    (word128OfBytesLE ((rcBs104.take 96).drop 0x10) 0)).symm
  have hrcOut_p30 := (ptsToU128_pair_eq (rcOut + 0x30#64)
    (word128OfBytesLE ((rcBs104.take 96).drop 0x30) 0)
    (word128OfBytesLE ((rcBs104.take 96).drop 0x40) 0)).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrcOut_p0 hrcOut_p30
  sep_rw [hrcOut_p0, hrcOut_p30]
  have hrcOut_pack :
      (ptsToU128 rcOut .full (word128OfBytesLE (rcBs104.take 96) 0) ∗
        ptsToU128 (rcOut + 0x10#64) .full (word128OfBytesLE ((rcBs104.take 96).drop 0x10) 0) ∗
        ptsToU128 (rcOut + 0x20#64) .full (word128OfBytesLE ((rcBs104.take 96).drop 0x20) 0) ∗
        ptsToU128 (rcOut + 0x30#64) .full (word128OfBytesLE ((rcBs104.take 96).drop 0x30) 0) ∗
        ptsToU128 (rcOut + 0x40#64) .full (word128OfBytesLE ((rcBs104.take 96).drop 0x40) 0) ∗
        ptsToU128 (rcOut + 0x50#64) .full (word128OfBytesLE ((rcBs104.take 96).drop 0x50) 0) ∗
        ptsToU64 (rcOut + 0x60#64) .full (word64OfBytesLE (rcBs104.drop 0x60) 0) ∗
        (ptsTo rcOut .full rcBs104 -∗ ProtoChainOwn m.Block rcOut .full rc)) ⊢
      ProtoChainOwn m.Block rcOut .full rc := by
    have heq := (ptsTo_eq_words104 rcOut hrc104).symm
    dsimp only [Words104At, Words96At] at heq
    refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono (Entails.of_eq heq) Entails.rfl)
      (sepImp_mp_swap _ _))
  refine reaches_apply_sub hrcOut_pack
    (by dsimp only [ptsToU128, ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_at (spF + 0x3f0#64) 16 ?_
  refine reaches_forget_at (spF + 0x400#64) 32 ?_ (hlen := by simp)
  refine reaches_forget_at (spF + 0x420#64) 32 ?_ (hlen := by simp)
  refine reaches_forget_at (spF + 0x440#64) 16 ?_
  refine reaches_forget_at (spF + 0x450#64) 8 ?_
  sep_rw [
    uninit_merge_off spF 0x3f0 16 32 0x400 48,
    uninit_merge_off spF 0x3f0 48 32 0x420 80,
    uninit_merge_off spF 0x3f0 80 16 0x440 96,
    uninit_merge_off spF 0x3f0 96 8 0x450 104
  ]
  -- Clone `ppk.baseKey` (`1acc..1b10`)
  sym_steps 6; sym_branch hcbz_ppk
  · exact False.elim (hppk0 ((ofNat64_eq_zero_iff (by omega)).mp hcbz_ppk))
  sym_steps 1
  sym_call (liftSubSymOk bug06MdpAtom.id b06Win19c4Atom 0x19c4 hshim0)
  have hcs_sppk := ‹CalleeSavedPreserved _ _›
  sym_steps 2
  let paP6 := paP5 - amortizedProtoChainClonePhys rc
  let saP6 := saP5 - amortizedProtoChainCloneSlots rc
  obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (n := ppk.baseKey.length) (pa := paP6) (sa := saP6)
    (by omega) hppk_bnd (by omega) (by omega)
  sym_call (liftSubSymOk bug06MdpAtom.id b06Win19c4Atom 0x19c4 (hpool.alloc_std_ok paP6 saP6))
  have hcs_appk := ‹CalleeSavedPreserved _ _›
  sym_bind_regs rAppk; let oPpk := rAppk.x0
  rw [ofNat64_toNat (by omega)]
  refine reaches_strip_alloc_pure (o := oPpk) (n := ppk.baseKey.length)
    (by sep_frame; exact Entails.rfl) fun hoPpk_ne _ hoPpk_bnd => ?_
  sym_branch hcbz_oPpk
  · exact False.elim (hoPpk_ne (by simpa using hcbz_oPpk))
  sym_steps 4
  obtain ⟨_, _, _⟩ := memcpy_u8_pure (n := ppk.baseKey.length) (dst := oPpk) (src := ppkBuf)
    hppk_bnd hoPpk_bnd (by omega)
  sym_call (liftSubSymOk bug06MdpAtom.id b06Win19c4Atom 0x19c4 (hmem_ok .full ppk.baseKey))
  have hcs_mppk := ‹CalleeSavedPreserved _ _›
  sym_steps 1; sym_bind_regs r1ca8
  have hsimd_1ca8 : SimdV10To15Eq rb0 r1ca8 :=
    simd_after_call (simd_after_call (simd_after_call (simd_after_call
      (simd_after_call (simd_after_call (simd_after_call hsimd_19c4 hcs_sc) hcs_src) hcs_arc)
      hcs_rc) hcs_sppk) hcs_appk) hcs_mppk
  b06_exit_to ctx 0x1ca8#64
  -- Forget overwritten `spF + 0x38` and repack `rcSrc` before delegating `1ca8..1e98` to `b06_stage2b_clone_tail_ok`
  let paP7 := paP6 - mallocPhysCost ppk.baseKey.length
  let saP7 := saP6 - mallocSlotsCost ppk.baseKey.length
  refine reaches_forget_at (spF + 0x38#64) 8 ?_
  have hrepack_rcSrc :
      (ptsToU64 (a.futPtr + 0x140#64) .full (BitVec.ofNat 64 rcSrcCap) ∗
        ptsToU64 (a.futPtr + 0x148#64) .full rcSrcBuf ∗
        ptsToU64 (a.futPtr + 0x150#64) .full 1#64 ∗
        ProtoChainOwn m.Block rcSrcBuf .full rc ∗
        ptsToUninit (rcSrcBuf + BitVec.ofNat 64 (104 * 1)) (104 * (rcSrcCap - 1)) ∗
        m.Block rcSrcBuf (104 * rcSrcCap)) ⊢
      VecProtoChainOwn m.Block (a.futPtr + 0x140#64) .full [rc] := by
    dsimp only [VecProtoChainOwn]
    refine Entails.trans ?_ (sepExists_intro _ rcSrcCap)
    refine Entails.trans ?_ (sepExists_intro _ rcSrcBuf)
    rw [pure_eq_emp ⟨hrc24, hrcLe, hrcCap63, hrcCap104, hrcSrcNe, hrcSrcAl, hrcSrcBnd⟩, emp_sepConj]
    simp only [hrcSrcCapNe, List.length_singleton, ↓reduceIte, ProtoChainSliceOwn, sepConj_emp]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  refine reaches_apply_sub hrepack_rcSrc (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  rw [hpkp_eq]
  refine Reaches.mono_pre
    (by dsimp only [Words96At, ptsToU128, ptsToU64, ptsToU32]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        sep_frame; exact Entails.rfl)
    (b06_stage2b_clone_tail_ok m a PoolHeap hplR hno_ven hmc_sym hmc_code hmdp hrt hpool
      hsp0 hf_le hfut_bnd hrem hsc_eq hrc_eq hppk_eq hpkp_eq ha0 hpq0 hppk0 hpkp0
      hppk_bnd hpkp_bnd ha_max hpq_max hppkPadO hoPpk_ne hoPpk_bnd hrcOut_ne (by omega) hrcOut_bnd hsc104
      hver_eq (by omega) (by omega)
      rfl rfl rfl rfl rfl rfl rfl hsimd_1ca8 fun r1e98 hr2_sp hr2_19 hr2_24 hsimd_1e98 => ?_)
  dsimp only
  -- Repack `ppk` and `SessionRecordRawOwn`, then merge dead stack slots
  refine reaches_apply_sub
    (b06_repack_ppk_nonempty m.Block (a.futPtr + 0x1f0#64) ppk ppkPadOpt ppkPadEnd ppkCap ppkBuf
      ⟨hppk48, hppkPadE, hppkPadO, hppkCap63, hppkLe, hppkBufNe, hppkBufBnd⟩ hppk0)
    (by dsimp only [ptsToU64, ptsToU32]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  have hrepack_srcRec :
      (RustVecVecU8Own m.Block (a.futPtr + 0xe0#64) .full [] ∗
        RustVecU8Own m.Block (a.futPtr + 0xf8#64) .full sd.localIdentityPublic ∗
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
      SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd) := by
    dsimp only [SessionRecordRawOwn, OptSessionStructureOwn, SessionStructureOwn]
    rw [show (a.futPtr + 0xe0#64) + 0x18#64 = a.futPtr + 0xf8#64 by bv_omega,
        hsc_eq, hrc_eq, hppk_eq, hpkp_eq, pure_eq_emp hrec368, pure_eq_emp hss344,
        emp_sepConj, emp_sepConj]
    dsimp only [OptProtoChainOwn]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  refine reaches_apply_sub hrepack_srcRec (by sep_frame; exact Entails.rfl) ?_
  sep_rw [
    uninit_merge spF 8 0x50 0x58,
    uninit_merge_off spF 0x80 8 0x10 0x88 0x18,
    uninit_merge_off spF 0xa0 4 12 0xa4 0x10,
    uninit_merge_off spF 0xc0 4 4 0xc4 8,
    uninit_merge_off spF 0xc0 8 16 0xc8 24,
    uninit_merge_off spF 0xc0 24 0x2d8 0xd8 0x2f0,
    uninit_merge_off spF 0x3f0 104 0x4e8 0x458 0x550,
    uninit_merge_off spF 0x3f0 0x550 0x160 0x940 0x6b0
  ]
  let pa7 := paP6 - mallocPhysCost ppk.baseKey.length - mallocPhysCost pkp.ciphertext.length -
    mallocPhysCost sd.aliceBaseKey.length - mallocPhysCost sd.pqRatchetState.length
  let sa7 := saP6 - mallocSlotsCost ppk.baseKey.length - mallocSlotsCost pkp.ciphertext.length -
    mallocSlotsCost sd.aliceBaseKey.length - mallocSlotsCost sd.pqRatchetState.length
  exact Reaches.mono_pre
    (Entails.trans
      (by dsimp only [spF, pa7, sa7, MdpArgsBlock, ptsToU64, ptsToU32, ptsToU8]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
          sep_frame; exact Entails.rfl)
      (sepConj_elim_left _ _))
    (hcont r1e98 pa7 sa7 hr2_sp hr2_19 hr2_24 hsimd_1e98 (by omega) (by omega))

/-! ## 4. Stage 3: `try_decrypt_with_state`, `save_identity`, `store_session`, & Exit (`+0x1e98 -> ret`) -/

private theorem b06_repack_pksm_addrs {block : BitVec 64 → Nat → SepProp}
    {ctPtr remotePtr localPtr : BitVec 64} {dqCt dqR dqL : Dfrac}
    {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))}
    {rName lName pad7Pm : List (BitVec 8)} {rDev lDev : BitVec 8}
    {rDev32 lDev32 : BitVec 32}
    (hct248 : ctPtr.toNat + 248 ≤ 2 ^ 64) (hpad7 : pad7Pm.length = 7)
    (hr32 : rDev32.truncate 8 = rDev) (hl32 : lDev32.truncate 8 = lDev) :
    (SignalMessageOwn block ctPtr dqCt pm.message innerAddrs ∗
      LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptPreKeyIdAt (ctPtr + 0x78#64) dqCt pm.preKeyId ∗
      LibsignalBinary.Proofs.Protocol.DefsLayout.RustBoxSliceOwn block (ctPtr + 0x80#64) dqCt pm.serialized ∗
      LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptKyberPayloadOwn block (ctPtr + 0x90#64) dqCt pm.kyberPayload ∗
      PublicKeyAt (ctPtr + 0xa8#64) dqCt pm.baseKey ∗
      IdentityKeyAt (ctPtr + 0xc8#64) dqCt pm.identityKey ∗
      ptsToU32 (ctPtr + 0xe8#64) dqCt pm.registrationId ∗
      ptsToU32 (ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗
      ptsToU8 (ctPtr + 0xf0#64) dqCt pm.messageVersion ∗
      ptsTo (ctPtr + 0xf1#64) dqCt pad7Pm ∗
      LibsignalBinary.Proofs.Protocol.DefsLayout.ProtocolAddressOwn block remotePtr dqR rName rDev32 ∗
      LibsignalBinary.Proofs.Protocol.DefsLayout.ProtocolAddressOwn block localPtr dqL lName lDev32) ⊢
    (PreKeySignalMessageOwn block ctPtr dqCt pm innerAddrs ∗
      CliAddressOwn block remotePtr dqR rName rDev ∗
      CliAddressOwn block localPtr dqL lName lDev) := by
  have hrA := hr32 ▸ protocolAddressOwn_to_cliAddressOwn block remotePtr dqR rName rDev32
  have hlA := hl32 ▸ protocolAddressOwn_to_cliAddressOwn block localPtr dqL lName lDev32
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
    dsimp only [PreKeySignalMessageOwn]
    refine Entails.trans ?_ (sepExists_intro _ pad7Pm)
    exact pure_sepConj_intro_left ⟨hct248, hpad7⟩ (by sep_perm)
  exact Entails.trans (by sep_perm)
    (Entails.trans (sepConj_mono_left _ hpm) (sepConj_mono_right _ (sepConj_mono hrA hlA)))

private theorem b06_join_bool_tail40 (p : BitVec 64) (b : BitVec 8) {tail39 : List (BitVec 8)}
    (hl39 : tail39.length = 39) :
    (ptsToU8 p .full b ∗ ptsTo (p + 1#64) .full tail39) = ptsTo p .full (b :: tail39) := by
  dsimp only [ptsToU8]
  have h := ptsTo_append (addr := p) (dq := .full) (bs1 := [b]) (bs2 := tail39) (by simp [hl39])
  rw [List.singleton_append, show BitVec.ofNat 64 ([b] : List (BitVec 8)).length = 1#64 from rfl] at h
  exact h.symm

private theorem b06_tail40_words {vecBs24 tail16 : List (BitVec 8)}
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

private theorem b06_free_mdpStack {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (rb0 : MachineRegs) (rem : Nat)
    (hf_le : 3312 ≤ rb0.sp.toNat)
    (hperm : P ⊢ (StackBelow (rb0.sp - 0xcf0#64) rem ∗
      ptsToUninit (rb0.sp - 0xcf0#64) 0xc80 ∗ MdpSavedRegs (rb0.sp - 0x70#64) rb0) ∗ R)
    (hk : Reaches onExit pc (StackBelow rb0.sp (rem + 3312) ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; dsimp only [MdpSavedRegs]
  let sb := rb0.sp - 0x70#64
  have hsb_bnd : sb.toNat + 112 ≤ 2 ^ 64 := by dsimp only [sb]; bv_omega
  have hsp_bnd : (rb0.sp - 0xcf0#64).toNat + 3312 ≤ 2 ^ 64 := by bv_omega
  refine reaches_forget_at sb 16 (hlen := rfl) ?_
  refine reaches_forget_at (sb + 0x10#64) 16 (hlen := rfl) ?_
  refine reaches_forget_at (sb + 0x20#64) 16 (hlen := rfl) ?_
  refine reaches_forget_at (sb + 0x30#64) 16 (hlen := rfl) ?_
  refine reaches_forget_at (sb + 0x40#64) 16 (hlen := rfl) ?_
  refine reaches_forget_at (sb + 0x50#64) 16 (hlen := rfl) ?_
  refine reaches_forget_at (sb + 0x60#64) 16 (hlen := rfl) ?_
  sep_rw [uninit_merge sb 16 16 32, uninit_merge sb 32 16 48, uninit_merge sb 48 16 64,
    uninit_merge sb 64 16 80, uninit_merge sb 80 16 96, uninit_merge sb 96 16 112]
  have hsb : (rb0.sp - 0xcf0#64) + 0xc80#64 = sb := by dsimp only [sb]; bv_omega
  rw [← hsb]
  sep_rw [uninit_merge (rb0.sp - 0xcf0#64) 0xc80 112 3312]
  have hfree := stackBelow_free_uninit (sp := rb0.sp) (rem := rem) (frame := 3312) hf_le
  refine Reaches.mono_pre (Entails.trans (by sep_perm : _ ⊢
    (StackBelow (rb0.sp - 3312#64) rem ∗ ptsToUninit (rb0.sp - 3312#64) 3312) ∗ R) ?_) hk
  rw [hfree]; exact Entails.rfl

private theorem b06_ret_37b8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    {rb0 rb : MachineRegs} {rem : Nat} {pt vecBs24 tail16 : List (BitVec 8)}
    {Frame Out : SepProp}
    (hmdp : ctx ⊢ CodeAtomLoaded bug06MdpAtom pl)
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (ha : MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hvec24 : vecBs24.length = 24) (ht16 : tail16.length = 16)
    (hsp : rb.sp = rb0.sp - 0xcf0#64) (hx19 : rb.x19 = a.futPtr)
    (hw21 : rb.x21.truncate 32 = word32OfBytesLE vecBs24 0)
    (hx22 : rb.x22 = resultOkNeg2Word) (hx26 : rb.x26 = a.pollSretPtr)
    (hx28 : rb.x28 = (rb0.sp - 0xcf0#64) + 0x220#64) (hsimd : SimdV10To15Eq rb0 rb)
    (hwand : (PollReadyVecResultOwn m.Block a.pollSretPtr (some pt) ∗
      ptsToUninit a.futPtr 0x2c0 ∗ ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
      ptsToUninit (a.futPtr + 0x2c1#64) 0x517) ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr bug06MdpAtom.id + 0x37b8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
        ptsToUninit a.futPtr 0x2c0 ∗ ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
        ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
        ptsToUninit spF 0x380 ∗
        ptsToU128 (spF + 0x380#64) .full (word128OfBytesLE (vecBs24.drop 4) 0) ∗
        ptsToU32 (spF + 0x390#64) .full (word32OfBytesLE (vecBs24.drop 20) 0) ∗
        ptsTo (spF + 0x394#64) .full tail16 ∗
        ptsToUninit (spF + 0x3a4#64) 0x8dc ∗
        MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
        (ptsTo (a.pollSretPtr + 8#64) .full vecBs24 -∗
          RustVecU8Own m.Block (a.pollSretPtr + 8#64) .full pt) ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 3312) ∗ Out) := by
  intro spF
  rcases ha with ⟨_, hsret_al, hsret_48, _, _, hfut_bnd, _⟩
  have hsp_bnd : spF.toNat + 0xc80 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  let tail40 := vecBs24 ++ tail16
  have ht40 : tail40.length = 40 := by simp [tail40, hvec24, ht16]
  have ⟨hw0_eq, hw4_eq, hw20_eq⟩ := b06_tail40_words hvec24 ht16
  have ht16_u128 : ptsTo (spF + 0x394#64) .full tail16 =
      ptsToU128 (spF + 0x394#64) .full (word128OfBytesLE (tail40.drop 24) 0) := by
    have hd24 : tail40.drop 24 = tail16 := by simp [tail40, hvec24]
    dsimp only [ptsToU128]; rw [hd24, leBytes128_word128_exact ht16]
  have hrepack36 := repack_tail36_3558 (spF + 0x380#64) ht40
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrepack36
  rw [hw4_eq, hw20_eq]
  sep_rw [ht16_u128, hrepack36]
  refine reaches_with_sub bug06MdpAtom b06Win37b8Atom 0x37b8 0 hmdp hno_ven b06Win37b8Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub _ => ?_
  have _ := hsub; have _ := hsret_al; have _ := hsp0
  rw [regs_eq_of_fields rb
    { rb with sp := spF, x19 := a.futPtr, x22 := resultOkNeg2Word,
              x26 := a.pollSretPtr, x28 := spF + 0x220#64 }
    (hsp := hsp) (h19 := hx19) (h22 := hx22) (h26 := hx26) (h28 := hx28)]
  dsimp only [spF, MdpSavedRegs]
  rw [← ptsToU128_pair_eq, show ((rb0.sp - 0xcf0#64) + 0x380#64) + 16#64 = (rb0.sp - 0xcf0#64) + 0x390#64 by bv_omega]
  sym_steps 17
  sep_rw [forget_ptsTo_len ((rb0.sp - 0xcf0#64) + 0x380#64)
            (leBytes128 (word128OfBytesLE (tail40.drop 4) 0)) 16,
          forget_ptsTo_len ((rb0.sp - 0xcf0#64) + 0x390#64)
            (leBytes128 (word128OfBytesLE (tail40.drop 20) 0)) 16,
          forget_ptsTo_len ((rb0.sp - 0xcf0#64) + 0x3a0#64)
            (leBytes32 (word32OfBytesLE (tail40.drop 36) 0)) 4,
          merge_uninit_eq (rb0.sp - 0xcf0#64) 0x380 16 0x390,
          merge_uninit_eq (rb0.sp - 0xcf0#64) 0x390 16 0x3a0,
          merge_uninit_eq (rb0.sp - 0xcf0#64) 0x3a0 4 0x3a4,
          merge_uninit_eq (rb0.sp - 0xcf0#64) 0x3a4 0x8dc 0xc80]
  refine b06_free_mdpStack rb0 rem hf_le (by dsimp only [MdpSavedRegs]; sep_frame; exact Entails.rfl) ?_
  sym_steps 1; sym_bind_regs rbFin
  have hcs : CalleeSavedPreserved rb0 rbFin := by
    rcases hsimd with ⟨e10, e11, e12, e13, e14, e15⟩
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
  have hpack_out :
      (ptsToU64 a.pollSretPtr .full resultOkNeg2Word ∗
        ptsToU32 (a.pollSretPtr + 8#64) .full (rb.x21.truncate 32) ∗
        ptsToU128 (a.pollSretPtr + 0xc#64) .full (word128OfBytesLE (tail40.drop 4) 0) ∗
        ptsToU128 (a.pollSretPtr + 0x1c#64) .full (word128OfBytesLE (tail40.drop 20) 0) ∗
        ptsToU32 (a.pollSretPtr + 0x2c#64) .full (word32OfBytesLE (tail40.drop 36) 0) ∗
        (ptsTo (a.pollSretPtr + 8#64) .full vecBs24 -∗
          RustVecU8Own m.Block (a.pollSretPtr + 8#64) .full pt) ∗
        ptsToUninit a.futPtr 0x2c0 ∗ ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
        ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗ Frame) ⊢ Out := by
    have ht40_reasm :
        (ptsToU32 (a.pollSretPtr + 8#64) .full (rb.x21.truncate 32) ∗
          ptsToU128 (a.pollSretPtr + 0xc#64) .full (word128OfBytesLE (tail40.drop 4) 0) ∗
          ptsToU128 (a.pollSretPtr + 0x1c#64) .full (word128OfBytesLE (tail40.drop 20) 0) ∗
          ptsToU32 (a.pollSretPtr + 0x2c#64) .full (word32OfBytesLE (tail40.drop 36) 0)) =
        ptsTo (a.pollSretPtr + 8#64) .full tail40 := by
      rw [hw21, hw0_eq, split_tail40_for_exit (a.pollSretPtr + 8#64) ht40]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; rfl
    have hsp_t40 : ptsTo (a.pollSretPtr + 8#64) .full tail40 =
        (ptsTo (a.pollSretPtr + 8#64) .full vecBs24 ∗ ptsTo (a.pollSretPtr + 32#64) .full tail16) := by
      dsimp only [tail40]
      rw [ptsTo_append (addr := a.pollSretPtr + 8#64) (by simp [hvec24, ht16]), hvec24,
          show (a.pollSretPtr + 8#64) + BitVec.ofNat 64 24 = a.pollSretPtr + 32#64 by bv_omega]
    have hres_ok :
        (ptsToU64 a.pollSretPtr .full resultOkNeg2Word ∗
          ptsTo (a.pollSretPtr + 8#64) .full vecBs24 ∗
          ptsTo (a.pollSretPtr + 32#64) .full tail16 ∗
          (ptsTo (a.pollSretPtr + 8#64) .full vecBs24 -∗
            RustVecU8Own m.Block (a.pollSretPtr + 8#64) .full pt)) ⊢
        PollReadyVecResultOwn m.Block a.pollSretPtr (some pt) := by
      dsimp only [PollReadyVecResultOwn]
      refine Entails.trans ?_ (sepExists_intro _ tail16)
      refine pure_sepConj_intro_left ⟨hsret_48, ht16⟩ ?_
      refine Entails.trans (by sep_perm)
        (Entails.trans (sepConj_mono_left _
          (sepImp_mp_swap (ptsTo (a.pollSretPtr + 8#64) .full vecBs24)
            (RustVecU8Own m.Block (a.pollSretPtr + 8#64) .full pt))) (by sep_perm))
    refine Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono_left _ (Entails.of_eq (ht40_reasm.trans hsp_t40)))
        (Entails.trans (by sep_perm)
          (Entails.trans (sepConj_mono_left _ hres_ok) (Entails.trans (by sep_perm) hwand))))
  dsimp only [ptsToU64, ptsToU32, ptsToU128, ptsToU8] at hpack_out
  refine Reaches.mono_post (fun _ => sepConj_mono_right _ ?_) (Reaches.refl onExit rb0.x30 _)
  refine Entails.trans (sepConj_elim_right _ _)
    (Entails.trans ?_ (sepExists_intro
      (fun r => ⌜CalleeSavedPreserved rb0 r⌝ ∗ regsOwn r ∗ StackBelow rb0.sp (rem + 3312) ∗ Out) rbFin))
  refine pure_sepConj_intro_left hcs ?_
  refine Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_right _ hpack_out))

set_option maxHeartbeats 1200000 in
/-- Stage 3 (`+0x1e98 -> ret`): `try_decrypt_with_state` = `.ok (pt, sd'')`, `set_session_state`,
`save_identity` + poll + drop, `pko == 2` skip, `store_session` + poll + drop, `drop_glue<SessionStructure>`,
`prev = []` buffer drop, and `Poll::Ready(Ok(pt))` epilogue. -/
private theorem b06_stage3_decrypt_and_store_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    {abortPre Frame Out : SepProp}
    (pext : CliExtProtocol onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps abortPre)
    (sdeps : CliExtStoresSpqr onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps cliStoresSpqrOps abortPre)
    (hmdp : ctx ⊢ CodeAtomLoaded bug06MdpAtom pl)
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hplR : RuntimePlacement pl) (hm : ctx ⊢ m.Ctx)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hmc_sym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (htry_dec : ∀ sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
      sd sm smAddrs msgType sessType sN sD rN rD tape pa sa,
      AbiCallOk onExit (pl.atomAddr bug06TryDecryptId) ctx
        (tryDecryptWithStateSpec m realCrypto.F realPqxdhPrims.K synOpkProtocolOps abortPre
          sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
          sd sm smAddrs msgType sessType sN sD rN rD tape pa sa))
    (hdrop_ss : ∀ ptr sd pa sa,
      AbiCallOk onExit (pl.atomAddr bug06DropSsId) ctx
        (dropGlueSessionStructureSpec m.Heap m.Block ptr sd pa sa m.freeStackNeed))
    {rb0 r2 : MachineRegs} {rem pa2 sa2 : Nat} {nextPtr : BitVec 64}
    {dqCt dqR dqL dqFs dqTape : Dfrac} {entries : FsPath → Option FsEntry}
    {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))}
    {rName lName : List (BitVec 8)} {rDev lDev : BitVec 8}
    {chIdPeers chSess : DirChanges} {tape : List (BitVec 8)}
    {sd sd'' : ProtoSessionData} {pt serBs : List (BitVec 8)}
    (ha : MdpArgsValid a) (hid80 : a.identityStorePtr.toNat + 80 ≤ 2 ^ 64)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem : 512 + tryDecryptStackNeed m synOpkProtocolOps + synOpkProtocolOps.callStack +
      cliStoresSpqrOps.pollStack + m.mallocStackNeed + m.freeStackNeed ≤ rem)
    (hrn : rName.length ≤ 8180)
    (hsm_addrs : innerAddrs = pm.message.addresses)
    (htry_bnd : TryDecryptWithStateBounded realCrypto.F realPqxdhPrims.K
      synOpkProtocolOps sd pm.message rName lName tape)
    (htry_ok : evalTryDecryptWithState realCrypto.F realPqxdhPrims.K synOpkProtocolOps
      sd pm.message .preKey rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) tape = .ok (pt, sd''))
    (hch_peers : chIdPeers.length ≤ 64) (hv_peers : DirValidRead entries identitiesDirBytes chIdPeers rName)
    (hpeer_some : (evalPeerIdentity entries chIdPeers rName).isSome = true)
    (hch_sess : chSess.length ≤ 64)
    (hser_bnd : cliStoresSpqrOps.sessSerBounded [] (some sd''))
    (hser_ok : cliStoresSpqrOps.sessEnc [] (some sd'') = some serBs)
    (hpa2 : tryDecryptPhysCost synOpkProtocolOps pm.message.ciphertext.length +
      synOpkProtocolOps.callPhys + mallocPhysCost 32 + cliStoresSpqrOps.pollPhys +
      mallocPhysCost 32 + cliStoresSpqrOps.sessPollPhys ≤ pa2)
    (hsa2 : tryDecryptSlotsCost synOpkProtocolOps pm.message.ciphertext.length +
      synOpkProtocolOps.callSlots + mallocSlotsCost 32 + cliStoresSpqrOps.pollSlots +
      mallocSlotsCost 32 + cliStoresSpqrOps.sessPollSlots ≤ sa2)
    (hsp : r2.sp = rb0.sp - 0xcf0#64) (hx19 : r2.x19 = a.futPtr)
    (hx24 : r2.x24 = (rb0.sp - 0xcf0#64) + 0x380#64) (hsimd : SimdV10To15Eq rb0 r2)
    (hout : ∀ paFin saFin np' tp',
      pa2 - tryDecryptPhysCost synOpkProtocolOps pm.message.ciphertext.length -
        synOpkProtocolOps.callPhys - mallocPhysCost 32 - cliStoresSpqrOps.pollPhys -
        mallocPhysCost 32 - cliStoresSpqrOps.sessPollPhys ≤ paFin →
      sa2 - tryDecryptSlotsCost synOpkProtocolOps pm.message.ciphertext.length -
        synOpkProtocolOps.callSlots - mallocSlotsCost 32 - cliStoresSpqrOps.pollSlots -
        mallocSlotsCost 32 - cliStoresSpqrOps.sessPollSlots ≤ saFin →
      (PollReadyVecResultOwn m.Block a.pollSretPtr (some pt) ∗
        ptsToUninit a.futPtr 0x2c0 ∗ ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
        ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
        CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
        DirOwn m.Block (a.identityStorePtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full
          (dirUpsert chIdPeers rName pm.identityKey.publicKey.serialize) ∗
        DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full
          (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗
        CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗
        fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap paFin saFin) ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr bug06MdpAtom.id + 0x1e98#64)
      (ctx ∗ regsOwn r2 ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
        MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd) ∗
        ptsToUninit a.futPtr 0x70 ∗
        ptsToUninit (a.futPtr + 0x250#64) 0x48 ∗
        ptsToU32 (a.futPtr + 0x298#64) .full 2#32 ∗
        ptsToUninit (a.futPtr + 0x29c#64) 0x24 ∗
        ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
        ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
        ptsToUninit spF 0x58 ∗
        ptsToU64 (spF + 0x58#64) .full (a.futPtr + 0xf8#64) ∗
        ptsToU64 (spF + 0x60#64) .full (a.ctPtr + 0xc8#64) ∗
        ptsToU64 (spF + 0x68#64) .full a.remoteAddrPtr ∗
        ptsToU64 (spF + 0x70#64) .full (a.futPtr + 0xe0#64) ∗
        ptsToU64 (spF + 0x78#64) .full a.pollSretPtr ∗
        ptsToUninit (spF + 0x80#64) 0x18 ∗
        ptsToU64 (spF + 0x98#64) .full a.localAddrPtr ∗
        ptsToUninit (spF + 0xa0#64) 0x10 ∗
        ptsToU64 (spF + 0xb0#64) .full a.cxPtr ∗
        ptsToU64 (spF + 0xb8#64) .full a.ctPtr ∗
        ptsToUninit (spF + 0xc0#64) 0x2f0 ∗
        ptsToU64 (spF + 0x3b0#64) .full a.remoteAddrPtr ∗
        ptsToUninit (spF + 0x3b8#64) 4 ∗
        ptsToU8 (spF + 0x3bc#64) .full 3#8 ∗
        ptsToUninit (spF + 0x3bd#64) 3 ∗
        ptsToU64 (spF + 0x3c0#64) .full (spF + 0x3bc#64) ∗
        ptsToU64 (spF + 0x3c8#64) .full a.ctPtr ∗
        ptsToU64 (spF + 0x3d0#64) .full (spF + 0x3b0#64) ∗
        ptsToU64 (spF + 0x3d8#64) .full 0#64 ∗
        ptsToU64 (spF + 0x3e0#64) .full 8#64 ∗
        ptsToU64 (spF + 0x3e8#64) .full 0#64 ∗
        ptsToUninit (spF + 0x3f0#64) 0x6b0 ∗
        SessionStructureOwn m.Block (spF + 0xaa0#64) .full sd ∗
        ptsToUninit (spF + 0xbf8#64) 0x88 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
        CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
        DirOwn m.Block (a.identityStorePtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗
        fdCredit 1 ∗ fsEntries dqFs entries ∗
        MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap pa2 sa2 ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 3312) ∗ Out) := by
  intro spF
  rcases ha with ⟨hs1, hs2, hs3, hf1, hf2, hf3, hcx1, hcx2, hcx3, hct_nz, hct_al, hct_248,
    hrem_nz, hrem_al, hloc_nz, hloc_al, ha_rest⟩
  have ha_valid : MdpArgsValid a := ⟨hs1, hs2, hs3, hf1, hf2, hf3, hcx1, hcx2, hcx3, hct_nz, hct_al,
    hct_248, hrem_nz, hrem_al, hloc_nz, hloc_al, ha_rest⟩
  have hsp_bnd : spF.toNat + 0xc80 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h280_nz : spF + 0x280#64 ≠ 0#64 := by dsimp only [spF]; bv_omega
  have h280_al : (spF + 0x280#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h280_48 : (spF + 0x280#64).toNat + 48 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have haa0_nz : spF + 0xaa0#64 ≠ 0#64 := by dsimp only [spF]; bv_omega
  have haa0_al : (spF + 0xaa0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h3f0_al : (spF + 0x3f0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h3f0_48 : (spF + 0x3f0#64).toNat + 48 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hmem_ok : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs) :=
    fun dq bs => memcpy_uninit_of_code dq bs hmc_sym hmc_code
  have hdealloc_ok : ∀ ptr req pa' sa',
      AbiCallOk onExit (pl.symAddr VerifiedLibraries.RustStd.rustDeallocSym) ctx
        (LibsignalBinary.Proofs.Cli.RatchetDrop1.freeBlockNoRefundSpec
          m.Heap m.Block ptr req pa' sa' m.freeStackNeed) :=
    fun ptr req pa' sa' => dealloc_no_refund_in_rt_ctx m ptr req pa' sa' hplR sdeps.runtimeCtx hm
  -- 1. `try_decrypt_with_state` in `b06Win1d98Atom` (`localOff = 0x100`, `+0x1e98..+0x1edc -> +0x1fc4`)
  sep_rw [cliAddressOwn_to_protocolAddressOwn m.Block a.remoteAddrPtr dqR rName rDev]
  sym_open_inv as ⟨rDev32, hr32⟩
  sep_rw [cliAddressOwn_to_protocolAddressOwn m.Block a.localAddrPtr dqL lName lDev]
  sym_open_inv as ⟨lDev32, hl32⟩
  dsimp only [PreKeySignalMessageOwn]; sym_open_inv as ⟨pad7Pm, _, hpad7Pm⟩
  sep_rw [← uninit_merge_off spF 0xc0 0x1c0 0x130 0x280 0x2f0,
    ← uninit_merge_off spF 0x280 48 0x100 0x2b0 0x130]
  have heval_eq := evalTryDecryptWithState_dev32_eq realCrypto.F realPqxdhPrims.K synOpkProtocolOps
    sd pm.message .preKey rName rDev32 rDev lName lDev32 lDev tape hr32 hl32
  refine b06_with_maxLog b06Win1d98Atom 0x1d98 hlog (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_sub bug06MdpAtom b06Win1d98Atom 0x1d98 0x100 hmdp hno_ven b06Win1d98Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub1e98 hven1e98 => ?_
  have _ := hsub1e98; have _ := hven1e98 b06Win1d98Atom.id 0x11c
  rw [regs_eq_of_fields r2 { r2 with sp := spF, x19 := a.futPtr, x24 := spF + 0x380#64 }
    (hsp := hsp) (h19 := hx19) (h24 := hx24)]
  dsimp only [spF]; sym_steps 7
  have hcall_try := htry_dec ((rb0.sp - 0xcf0#64) + 0x280#64) ((rb0.sp - 0xcf0#64) + 0xaa0#64)
    a.remoteAddrPtr a.localAddrPtr a.ctPtr nextPtr dqR dqL dqCt dqTape sd pm.message innerAddrs
    .preKey 0#64 rName rDev32 lName lDev32 tape pa2 sa2
  dsimp only [tryDecryptWithStateSpec] at hcall_try
  rw [heval_eq, htry_ok] at hcall_try
  simp only [LibsignalBinary.Proofs.Cli.HrmSpecs.HrmEval.isPanic, Bool.false_eq_true, ↓reduceIte] at hcall_try
  have htry_stack : tryDecryptStackNeed m synOpkProtocolOps ≤ rem := by omega
  have htry_phys : tryDecryptPhysCost synOpkProtocolOps pm.message.ciphertext.length ≤ pa2 := by omega
  have htry_slots : tryDecryptSlotsCost synOpkProtocolOps pm.message.ciphertext.length ≤ sa2 := by omega
  sym_call (liftSubAtomOk bug06MdpAtom.id b06Win1d98Atom 0x1d98 hcall_try)
  have hcsTry := ‹CalleeSavedPreserved _ _›
  sym_open_inv as ⟨pa3, sa3, np', tp', hpa3, hsa3⟩
  refine reaches_apply_sub (b06_repack_pksm_addrs hct_248 hpad7Pm hr32 hl32)
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [PollReadyVecResultOwn, resultOkNeg2Word]
  rw [show ((rb0.sp - 0xcf0#64) + 0x280#64) + 8#64 = (rb0.sp - 0xcf0#64) + 0x288#64 by bv_omega,
      show ((rb0.sp - 0xcf0#64) + 0x280#64) + 32#64 = (rb0.sp - 0xcf0#64) + 0x2a0#64 by bv_omega]
  sym_open_inv as ⟨tail16Ok, _, htail16Ok⟩
  sym_steps 10; sym_bind_regs r1fc4
  have hsimd_1fc4 : SimdV10To15Eq rb0 r1fc4 :=
    simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd hsimd) hcsTry)
  b06_exit_to ctx 0x1fc4#64
  -- 2. `memcpy 344` + `set_session_state` in `b06Win1fc4Atom` (`+0x1fc4..+0x1fe4 -> +0x36ac`)
  sep_rw [← uninit_merge_off (rb0.sp - 0xcf0#64) 0x3f0 344 0x558 0x548 0x6b0,
    (relocAt_of_relocHead (relocHead_sessionStructure m.Block sd''))
      ((rb0.sp - 0xcf0#64) + 0xaa0#64) ((rb0.sp - 0xcf0#64) + 0x3f0#64) (by bv_omega)]
  sym_open_inv as ⟨ssBs344, hss344⟩
  refine reaches_with_sub bug06MdpAtom b06Win1fc4Atom 0x1fc4 0 hmdp hno_ven b06Win1fc4Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub1fc4 hven1fc4 => ?_
  have _ := hsub1fc4; have _ := hven1fc4 b06Win1fc4Atom.id 0xc; have _ := hven1fc4 b06Win1fc4Atom.id 0x18
  sym_steps 3
  have hmc344_len : ssBs344.length = (BitVec.zeroExtend 64 (BitVec.truncate 32 344#64)).toNat := hss344
  have hmc344_dst : ((rb0.sp - 0xcf0#64) + 0x3f0#64).toNat +
      (BitVec.zeroExtend 64 (BitVec.truncate 32 344#64)).toNat ≤ 2 ^ 64 := by bv_omega
  have hmc344_src : ((rb0.sp - 0xcf0#64) + 0xaa0#64).toNat +
      (BitVec.zeroExtend 64 (BitVec.truncate 32 344#64)).toNat ≤ 2 ^ 64 := by bv_omega
  sym_call (liftSubSymOk bug06MdpAtom.id b06Win1fc4Atom 0x1fc4 (hmem_ok .full ssBs344))
  have hcsMc := ‹CalleeSavedPreserved _ _›
  refine reaches_apply_sub
    (sepImp_mp_swap (ptsTo ((rb0.sp - 0xcf0#64) + 0x3f0#64) .full ssBs344)
      (SessionStructureOwn m.Block ((rb0.sp - 0xcf0#64) + 0x3f0#64) .full sd''))
    (by sep_frame; exact Entails.rfl) ?_
  sym_steps 2
  have hset_stack : synOpkProtocolOps.callStack ≤ rem := by omega
  have hset_phys : synOpkProtocolOps.callPhys ≤ pa3 := by omega
  have hset_slots : synOpkProtocolOps.callSlots ≤ sa3 := by omega
  sym_call (liftSubSymOk bug06MdpAtom.id b06Win1fc4Atom 0x1fc4
    (pext.session_record_set_state_ok trivial (a.futPtr + 0xe0#64) ((rb0.sp - 0xcf0#64) + 0x3f0#64)
      [] (some sd) sd'' pa3 sa3))
  have hcsSet := ‹CalleeSavedPreserved _ _›
  sym_steps 2; sym_bind_regs r36ac
  have hsimd_36ac : SimdV10To15Eq rb0 r36ac :=
    simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_step (simdV10To15Eq_upd hsimd_1fc4) hcsMc) hcsSet)
  b06_exit_to ctx 0x36ac#64
  -- 3. Relocate `pt` to `a.futPtr + 0x280`, call `save_identity` in `b06Win36acAtom` (`+0x36ac -> +0x60`)
  sep_rw [reloc_vecU8 m.Block .full pt ((rb0.sp - 0xcf0#64) + 0x288#64) (a.futPtr + 0x280#64) (by bv_omega),
    ← uninit_merge_off a.futPtr 0x250 0x30 24 0x280 0x48,
    ← uninit_merge_off a.futPtr 0x2c1 7 0x510 0x2c8 0x517,
    ← uninit_merge_off a.futPtr 0x2c8 8 0x508 0x2d0 0x510,
    ← uninit_merge_off a.futPtr 0x2d0 8 0x500 0x2d8 0x508,
    ← uninit_merge_off (rb0.sp - 0xcf0#64) 0xc0 0x1a0 0x20 0x260 0x1c0,
    ← uninit_merge_off (rb0.sp - 0xcf0#64) 0x260 16 16 0x270 0x20,
    ← uninit_merge_off (rb0.sp - 0xcf0#64) 0x270 4 12 0x274 16]
  sym_open_inv as ⟨vecBs24, hvec24⟩
  sep_rw [split_vec24_4_16_4 ((rb0.sp - 0xcf0#64) + 0x288#64) hvec24,
    ← uninit_merge_off a.futPtr 0x280 4 20 0x284 24,
    ← uninit_merge_off a.futPtr 0x284 16 4 0x294 20]
  dsimp only [MdpArgsBlock]
  have hp_98 := ptsToU64_pair_eq (a.futPtr + 0x98#64) a.identityStorePtr (pl.atomAddr identityStoreVtAtom.id)
  have hp_60 := ptsToU64_pair_eq ((rb0.sp - 0xcf0#64) + 0x60#64) (a.ctPtr + 0xc8#64) a.remoteAddrPtr
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp_98 hp_60 ⊢
  sep_rw [hp_98, hp_60]
  refine reaches_pers_extract (vt_save_id_of hvt) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_sub bug06MdpAtom b06Win36acAtom 0x36ac 0 hmdp hno_ven b06Win36acAtom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub36ac _ => ?_
  have _ := hsub36ac
  sym_steps 21; sym_step; sym_bind_regs rCallS
  have hsimdCS : SimdV10To15Eq rb0 rCallS := simdV10To15Eq_upd hsimd_36ac
  refine reaches_blr_call (rb := rCallS) (cap := rem)
    (nextPc := (shiftAtomPl pl bug06MdpAtom.id b06Win36acAtom.id 0x36ac).atomAddr b06Win36acAtom.id + 0x84#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (sdeps.save_identity_ok a.identityStorePtr a.remoteAddrPtr (a.ctPtr + 0xc8#64) pa3 sa3))
    hspF_al rfl (by dsimp [saveIdentitySpec, boxed32Ptr3TraitSpec]; omega)
    (by dsimp only [saveIdentitySpec, boxed32Ptr3TraitSpec]
        rw [pure_eq_emp ⟨rfl, rfl, rfl, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rS1 hcsS1 => ?_
  dsimp only [saveIdentitySpec, boxed32Ptr3TraitSpec]; sym_open_inv as ⟨hvt_s1⟩
  have hsimdS1 : SimdV10To15Eq rb0 rS1 := simdV10To15Eq_step hsimdCS hcsS1
  rw [regs_eq_of_fields rS1
    { rS1 with sp := rb0.sp - 0xcf0#64, x1 := pl.atomAddr saveIdentityFutVtAtom.id,
               x19 := a.futPtr, x24 := (rb0.sp - 0xcf0#64) + 0x380#64,
               x25 := a.cxPtr, x26 := a.pollSretPtr, x28 := (rb0.sp - 0xcf0#64) + 0x220#64 }
    (hsp := hcsS1.sp_eq) (h1 := hvt_s1) (h19 := hcsS1.x19_eq) (h24 := hcsS1.x24_eq)
    (h25 := hcsS1.x25_eq) (h26 := hcsS1.x26_eq) (h28 := hcsS1.x28_eq)]
  sym_steps 3; sym_bind_regs r0060
  have hsimd0060 : SimdV10To15Eq rb0 r0060 := simdV10To15Eq_upd hsimdS1
  b06_exit_to ctx 0x0060#64
  -- Reassemble `RustVecU8Own m.Block (a.futPtr + 0x280#64) .full pt`, clean stack scratch, poll `save_identity`
  sep_rw [← hp_98, ← hp_60]
  have hpack_pt :
      (ptsToU32 (a.futPtr + 0x280#64) .full (word32OfBytesLE vecBs24 0) ∗
        ptsToU128 (a.futPtr + 0x284#64) .full (word128OfBytesLE (vecBs24.drop 4) 0) ∗
        ptsToU32 (a.futPtr + 0x294#64) .full (word32OfBytesLE (vecBs24.drop 20) 0) ∗
        (ptsTo (a.futPtr + 0x280#64) .full vecBs24 -∗
          RustVecU8Own m.Block (a.futPtr + 0x280#64) .full pt)) ⊢
      RustVecU8Own m.Block (a.futPtr + 0x280#64) .full pt := by
    have heq := (split_vec24_4_16_4 (a.futPtr + 0x280#64) hvec24).symm
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at heq
    exact Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono_left _ (Entails.of_eq heq)) (sepImp_mp_swap _ _))
  refine reaches_apply_sub hpack_pt
    (by dsimp only [ptsToU32, ptsToU128]; sep_frame; exact Entails.rfl) ?_
  -- Forget dead stack slots before polling `save_identity`
  refine reaches_forget_at ((rb0.sp - 0xcf0#64) + 0x58#64) 8 ?_
  refine reaches_forget_at ((rb0.sp - 0xcf0#64) + 0x60#64) 8 ?_
  refine reaches_forget_at ((rb0.sp - 0xcf0#64) + 0x68#64) 8 ?_
  refine reaches_forget_at ((rb0.sp - 0xcf0#64) + 0x70#64) 8 ?_
  refine reaches_forget_at ((rb0.sp - 0xcf0#64) + 0x78#64) 8 ?_
  refine reaches_forget_at ((rb0.sp - 0xcf0#64) + 0x98#64) 8 ?_
  refine reaches_forget_at ((rb0.sp - 0xcf0#64) + 0xb0#64) 8 ?_
  refine reaches_forget_at ((rb0.sp - 0xcf0#64) + 0xb8#64) 8 ?_
  refine reaches_forget_at ((rb0.sp - 0xcf0#64) + 0x260#64) 16 ?_
  refine reaches_forget_at ((rb0.sp - 0xcf0#64) + 0x270#64) 4 ?_
  refine reaches_forget_at ((rb0.sp - 0xcf0#64) + 0x280#64) 8 ?_
  refine reaches_forget_at ((rb0.sp - 0xcf0#64) + 0x288#64) 4 ?_
  refine reaches_forget_at ((rb0.sp - 0xcf0#64) + 0x28c#64) 16 ?_
  refine reaches_forget_at ((rb0.sp - 0xcf0#64) + 0x29c#64) 4 ?_
  refine reaches_forget_at ((rb0.sp - 0xcf0#64) + 0x3b0#64) 8 ?_
  refine reaches_forget_at ((rb0.sp - 0xcf0#64) + 0x3bc#64) 1 ?_
  refine reaches_forget_at ((rb0.sp - 0xcf0#64) + 0x3c0#64) 8 ?_
  refine reaches_forget_at ((rb0.sp - 0xcf0#64) + 0x3c8#64) 8 ?_
  refine reaches_forget_at ((rb0.sp - 0xcf0#64) + 0x3d0#64) 8 ?_
  refine reaches_forget_at ((rb0.sp - 0xcf0#64) + 0x3d8#64) 8 ?_
  refine reaches_forget_at ((rb0.sp - 0xcf0#64) + 0x3e0#64) 8 ?_
  refine reaches_forget_at ((rb0.sp - 0xcf0#64) + 0x3e8#64) 8 ?_
  sep_rw [forget_ptsTo_len ((rb0.sp - 0xcf0#64) + 0x2a0#64) tail16Ok 16 htail16Ok,
    forget_ptsTo_len ((rb0.sp - 0xcf0#64) + 0xaa0#64) ssBs344 344 hss344,
    uninit_merge (rb0.sp - 0xcf0#64) 0x58 8 0x60,
    uninit_merge (rb0.sp - 0xcf0#64) 0x60 8 0x68,
    uninit_merge (rb0.sp - 0xcf0#64) 0x68 8 0x70,
    uninit_merge (rb0.sp - 0xcf0#64) 0x70 8 0x78,
    uninit_merge (rb0.sp - 0xcf0#64) 0x78 8 0x80,
    uninit_merge (rb0.sp - 0xcf0#64) 0x80 0x18 0x98,
    uninit_merge (rb0.sp - 0xcf0#64) 0x98 8 0xa0,
    uninit_merge (rb0.sp - 0xcf0#64) 0xa0 0x10 0xb0,
    uninit_merge (rb0.sp - 0xcf0#64) 0xb0 8 0xb8,
    uninit_merge (rb0.sp - 0xcf0#64) 0xb8 8 0xc0,
    uninit_merge (rb0.sp - 0xcf0#64) 0xc0 0x1a0 0x260,
    uninit_merge (rb0.sp - 0xcf0#64) 0x260 16 0x270,
    uninit_merge (rb0.sp - 0xcf0#64) 0x270 4 0x274,
    uninit_merge (rb0.sp - 0xcf0#64) 0x274 12 0x280,
    uninit_merge (rb0.sp - 0xcf0#64) 0x280 8 0x288,
    uninit_merge (rb0.sp - 0xcf0#64) 0x288 4 0x28c,
    uninit_merge (rb0.sp - 0xcf0#64) 0x28c 16 0x29c,
    uninit_merge (rb0.sp - 0xcf0#64) 0x29c 4 0x2a0,
    uninit_merge (rb0.sp - 0xcf0#64) 0x2a0 16 0x2b0,
    uninit_merge (rb0.sp - 0xcf0#64) 0x2b0 0x100 0x3b0,
    uninit_merge (rb0.sp - 0xcf0#64) 0x3b0 8 0x3b8,
    uninit_merge (rb0.sp - 0xcf0#64) 0x3b8 4 0x3bc,
    uninit_merge (rb0.sp - 0xcf0#64) 0x3bc 1 0x3bd,
    uninit_merge (rb0.sp - 0xcf0#64) 0x3bd 3 0x3c0,
    uninit_merge (rb0.sp - 0xcf0#64) 0x3c0 8 0x3c8,
    uninit_merge (rb0.sp - 0xcf0#64) 0x3c8 8 0x3d0,
    uninit_merge (rb0.sp - 0xcf0#64) 0x3d0 8 0x3d8,
    uninit_merge (rb0.sp - 0xcf0#64) 0x3d8 8 0x3e0,
    uninit_merge (rb0.sp - 0xcf0#64) 0x3e0 8 0x3e8,
    uninit_merge (rb0.sp - 0xcf0#64) 0x3e8 8 0x3f0,
    uninit_merge (rb0.sp - 0xcf0#64) 0x3f0 344 0x548,
    uninit_merge (rb0.sp - 0xcf0#64) 0x548 0x558 0xaa0,
    uninit_merge (rb0.sp - 0xcf0#64) 0xaa0 344 0xbf8,
    uninit_merge (rb0.sp - 0xcf0#64) 0xbf8 0x88 0xc80,
    ← uninit_merge (rb0.sp - 0xcf0#64) 0x2c0 0x9c0 0xc80,
    ← uninit_merge_off (rb0.sp - 0xcf0#64) 0x2c0 32 0x9a0 0x2e0 0x9c0,
    ← uninit_merge_off (rb0.sp - 0xcf0#64) 0x2e0 4 0x99c 0x2e4 0x9a0,
    ← uninit_merge_off (rb0.sp - 0xcf0#64) 0x2e4 0x10c 0x890 0x3f0 0x99c,
    ← uninit_merge_off (rb0.sp - 0xcf0#64) 0x3f0 48 0x860 0x420 0x890]
  -- 4. `save_identity::poll` in `b06Win0000Atom` (`localOff = 0x60`)
  refine reaches_with_fut_vt sdeps.vt_save_identity (by sep_frame; exact Entails.rfl) ?_
  dsimp only
  sep_rw [cliAddressOwn_split_ref m.Block a.remoteAddrPtr dqR rName rDev]
  sym_open_inv as ⟨pad7R, hpad7R⟩
  dsimp only [PreKeySignalMessageOwn]; sym_open_inv as ⟨pad7Pm2, _, hpad7Pm2⟩
  refine reaches_with_sub bug06MdpAtom b06Win0000Atom 0x0000 0x60 hmdp hno_ven b06Win0000Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub0060 _ => ?_
  have _ := hsub0060
  sym_steps 3; sym_step; sym_bind_regs rPollS
  have hsimdPS : SimdV10To15Eq rb0 rPollS := simdV10To15Eq_upd hsimd0060
  refine reaches_blr_call (rb := rPollS) (cap := rem)
    (nextPc := (shiftAtomPl pl bug06MdpAtom.id b06Win0000Atom.id 0x0000).atomAddr b06Win0000Atom.id + 0x70#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (sdeps.poll_save_identity_ok ((rb0.sp - 0xcf0#64) + 0x3f0#64) rS1.x0 a.identityStorePtr
        a.remoteAddrPtr (a.ctPtr + 0xc8#64) dqR dqCt dqFs entries chIdPeers rName rDev pm.identityKey
        (pa3 - mallocPhysCost 32) (sa3 - mallocSlotsCost 32)))
    hspF_al rfl (by dsimp [saveIdentityPollSpec]; omega)
    (by dsimp only [saveIdentityPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h3f0_al, h3f0_48, hid80, hrn, hch_peers, hv_peers, by omega, by omega⟩,
          emp_sepConj]
        sep_frame; exact Entails.rfl) fun rS2 hcsS2 => ?_
  dsimp only [saveIdentityPollSpec]
  sym_open_inv as ⟨pa4, sa4, hpa4, hsa4⟩
  obtain ⟨peerOpt, hpeer_eq⟩ := Option.isSome_iff_exists.mp hpeer_some
  rw [hpeer_eq]; dsimp only [PollReadyBoolResultOwn]
  sym_open_inv as ⟨tail39, _, hl39⟩
  let replaced := match peerOpt with | some known => known != pm.identityKey | none => false
  let bs40S : List (BitVec 8) := (if replaced then 1#8 else 0#8) :: tail39
  have hbs40S : bs40S.length = 40 := by simp [bs40S, hl39]
  rw [show ((rb0.sp - 0xcf0#64) + 0x3f0#64) + 8#64 = (rb0.sp - 0xcf0#64) + 0x3f8#64 by bv_omega,
      show ((rb0.sp - 0xcf0#64) + 0x3f0#64) + 9#64 = ((rb0.sp - 0xcf0#64) + 0x3f8#64) + 1#64 by bv_omega]
  have hj40 := b06_join_bool_tail40 ((rb0.sp - 0xcf0#64) + 0x3f8#64) (if replaced then 1#8 else 0#8) hl39
  dsimp only [replaced] at hj40; sep_rw [hj40]
  refine reaches_bupd_sub
    (boxedFut32Ptr3_to_raw m.Block rS1.x0 a.identityStorePtr a.remoteAddrPtr (a.ctPtr + 0xc8#64) 1#8)
    (by sep_frame; exact Entails.rfl) ?_
  have hsimdS2 : SimdV10To15Eq rb0 rS2 := simdV10To15Eq_step hsimdPS hcsS2
  rw [regs_eq_of_fields rS2
    { rS2 with sp := rb0.sp - 0xcf0#64, x19 := a.futPtr, x24 := (rb0.sp - 0xcf0#64) + 0x380#64,
               x25 := a.cxPtr, x26 := a.pollSretPtr, x28 := (rb0.sp - 0xcf0#64) + 0x220#64 }
    (hsp := hcsS2.sp_eq) (h19 := hcsS2.x19_eq) (h24 := hcsS2.x24_eq)
    (h25 := hcsS2.x25_eq) (h26 := hcsS2.x26_eq) (h28 := hcsS2.x28_eq)]
  dsimp only [resultOkNeg2Word]; sym_steps 3; sym_bind_regs r0278
  have hsimd0278 : SimdV10To15Eq rb0 r0278 := simdV10To15Eq_upd hsimdS2
  b06_exit_to ctx 0x0278#64
  sep_rw [cliAddressOwn_of_ref m.Block a.remoteAddrPtr dqR rName rDev hpad7R]
  have hrepack_pm2 :
      (SignalMessageOwn m.Block a.ctPtr dqCt pm.message innerAddrs ∗
        LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptPreKeyIdAt (a.ctPtr + 0x78#64) dqCt pm.preKeyId ∗
        LibsignalBinary.Proofs.Protocol.DefsLayout.RustBoxSliceOwn m.Block (a.ctPtr + 0x80#64) dqCt pm.serialized ∗
        LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptKyberPayloadOwn m.Block (a.ctPtr + 0x90#64) dqCt pm.kyberPayload ∗
        PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗
        IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey ∗
        ptsToU32 (a.ctPtr + 0xe8#64) dqCt pm.registrationId ∗
        ptsToU32 (a.ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗
        ptsToU8 (a.ctPtr + 0xf0#64) dqCt pm.messageVersion ∗
        ptsTo (a.ctPtr + 0xf1#64) dqCt pad7Pm2) ⊢
      PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs := by
    dsimp only [PreKeySignalMessageOwn]
    refine Entails.trans ?_ (sepExists_intro _ pad7Pm2)
    exact pure_sepConj_intro_left ⟨hct_248, hpad7Pm2⟩ (by sep_perm)
  refine reaches_apply_sub hrepack_pm2 (by sep_frame; exact Entails.rfl) ?_
  -- 5. Drop `save_identity` future & check `pko == 2` in `b06Win0278Atom` (`+0x0278 -> +0x03f4`)
  refine reaches_with_fut_vt sdeps.vt_save_identity (by sep_frame; exact Entails.rfl) ?_
  dsimp only
  dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨hfpS_ne, hfpS_al, hfpS_bnd⟩
  have hsp40S := split_tail40_for_exit ((rb0.sp - 0xcf0#64) + 0x3f8#64) hbs40S
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsp40S
  sep_rw [hsp40S]
  refine reaches_with_sub bug06MdpAtom b06Win0278Atom 0x0278 0 hmdp hno_ven b06Win0278Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub0278 hven0278 => ?_
  have _ := hsub0278; have _ := hven0278 b06Win0278Atom.id 0x40
  sym_steps 9; sym_bind_regs rPreS
  have hsimdPreS : SimdV10To15Eq rb0 rPreS := simdV10To15Eq_upd hsimd0278
  have hjoinS : ∀ rDS : MachineRegs, CalleeSavedPreserved rPreS rDS →
      Reaches onExit ((shiftAtomPl pl bug06MdpAtom.id b06Win0278Atom.id 0x0278).atomAddr b06Win0278Atom.id + 0x30#64)
        (CodeAtomLoaded b06Win0278Atom (shiftAtomPl pl bug06MdpAtom.id b06Win0278Atom.id 0x0278) ∗
          ctx ∗ regsOwn rDS ∗ StackBelow (rb0.sp - 0xcf0#64) rem ∗
          ptsToU64 (pl.atomAddr saveIdentityFutVtAtom.id) .discarded (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id) ∗
          ptsToU64 (pl.atomAddr saveIdentityFutVtAtom.id + 0x08#64) .discarded 32#64 ∗
          ptsToU64 (pl.atomAddr saveIdentityFutVtAtom.id + 0x10#64) .discarded 8#64 ∗
          ptsToU64 (pl.atomAddr saveIdentityFutVtAtom.id + 0x18#64) .discarded (pl.atomAddr LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.saveIdentityPollAtom.id) ∗
          ptsToU64 (a.futPtr + 0x2c8#64) .full rS1.x0 ∗
          ptsToU64 (a.futPtr + 0x2d0#64) .full (pl.atomAddr saveIdentityFutVtAtom.id) ∗
          ptsToUninit rS1.x0 32 ∗ m.Block rS1.x0 32 ∗
          ptsToU64 ((rb0.sp - 0xcf0#64) + 0x3f0#64) .full (-2#64) ∗
          ptsTo ((rb0.sp - 0xcf0#64) + 0x3f8#64) .full bs40S ∗
          ptsTo ((rb0.sp - 0xcf0#64) + 0x2c0#64) .full
            (leBytes128 (word128OfBytesLE (bs40S.drop 4) 0) ++
              leBytes128 (word128OfBytesLE (bs40S.drop 20) 0)) ∗
          ptsToU32 ((rb0.sp - 0xcf0#64) + 0x2e0#64) .full (word32OfBytesLE (bs40S.drop 36) 0) ∗
          ptsToUninit a.pollSretPtr 48 ∗
          ptsToU64 (a.futPtr + 0x70#64) .full a.ctPtr ∗
          ptsToU64 (a.futPtr + 0x78#64) .full a.remoteAddrPtr ∗
          ptsToU64 (a.futPtr + 0x80#64) .full a.localAddrPtr ∗
          ptsToU64 (a.futPtr + 0x88#64) .full a.sessionStorePtr ∗
          ptsToU64 (a.futPtr + 0x90#64) .full (pl.atomAddr sessionStoreVtAtom.id) ∗
          ptsToU64 (a.futPtr + 0x98#64) .full a.identityStorePtr ∗
          ptsToU64 (a.futPtr + 0xa0#64) .full (pl.atomAddr identityStoreVtAtom.id) ∗
          ptsToU64 (a.futPtr + 0xa8#64) .full a.preKeyStorePtr ∗
          ptsToU64 (a.futPtr + 0xb0#64) .full (pl.atomAddr preKeyStoreVtAtom.id) ∗
          ptsToU64 (a.futPtr + 0xb8#64) .full a.signedPreKeyStorePtr ∗
          ptsToU64 (a.futPtr + 0xc0#64) .full (pl.atomAddr signedPreKeyStoreVtAtom.id) ∗
          ptsToU64 (a.futPtr + 0xc8#64) .full a.kyberPreKeyStorePtr ∗
          ptsToU64 (a.futPtr + 0xd0#64) .full (pl.atomAddr kyberPreKeyStoreVtAtom.id) ∗
          ptsToU64 (a.futPtr + 0xd8#64) .full a.csprngPtr ∗
          SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd'') ∗
          ptsToUninit a.futPtr 0x70 ∗ ptsToUninit (a.futPtr + 0x250#64) 0x30 ∗
          RustVecU8Own m.Block (a.futPtr + 0x280#64) .full pt ∗
          ptsToU32 (a.futPtr + 0x298#64) .full 2#32 ∗ ptsToUninit (a.futPtr + 0x29c#64) 0x24 ∗
          ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗
          ptsToUninit (a.futPtr + 0x2d8#64) 0x500 ∗
          ptsToUninit (rb0.sp - 0xcf0#64) 0x2c0 ∗
          ptsToUninit ((rb0.sp - 0xcf0#64) + 0x2e4#64) 0x10c ∗
          ptsToUninit ((rb0.sp - 0xcf0#64) + 0x420#64) 0x860 ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
          CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
          DirOwn m.Block (a.identityStorePtr + 40#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full
            (dirUpsert chIdPeers rName pm.identityKey.publicKey.serialize) ∗
          DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
          CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗
          fdCredit 1 ∗ fsEntries dqFs entries ∗
          MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap pa4 sa4 ∗ Frame)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 3312) ∗ Out) := by
    intro rDS hcsDS
    have hsimdDS : SimdV10To15Eq rb0 rDS := simdV10To15Eq_step hsimdPreS hcsDS
    rw [regs_eq_of_fields rDS
      { rDS with sp := rb0.sp - 0xcf0#64, x19 := a.futPtr, x20 := rS1.x0, x22 := -2#64,
                 x23 := pl.atomAddr saveIdentityFutVtAtom.id, x24 := (rb0.sp - 0xcf0#64) + 0x380#64,
                 x25 := a.cxPtr, x26 := a.pollSretPtr, x28 := (rb0.sp - 0xcf0#64) + 0x220#64 }
      (hsp := hcsDS.sp_eq) (h19 := hcsDS.x19_eq) (h20 := hcsDS.x20_eq) (h22 := hcsDS.x22_eq)
      (h23 := hcsDS.x23_eq) (h24 := hcsDS.x24_eq) (h25 := hcsDS.x25_eq) (h26 := hcsDS.x26_eq)
      (h28 := hcsDS.x28_eq)]
    sym_steps 4
    have _ := hfpS_ne; have _ := hfpS_al; have _ := hfpS_bnd
    have hfr_rem : m.freeStackNeed ≤ rem := by omega
    sym_call (liftSubSymOk bug06MdpAtom.id b06Win0278Atom 0x0278 (hdealloc_ok rS1.x0 32 pa4 sa4))
    have hcsDeS := ‹CalleeSavedPreserved _ _›
    sym_steps 5; sym_bind_regs r03f4
    have hsimd03f4 : SimdV10To15Eq rb0 r03f4 :=
      simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd hsimdDS) hcsDeS)
    b06_exit_to ctx 0x03f4#64
    -- Clean up `save_identity` stack scratch and prepare `b06Win03f4Atom` (`store_session`)
    refine reaches_forget_at (a.futPtr + 0x2c8#64) 8 ?_
    refine reaches_forget_at (a.futPtr + 0x2d0#64) 8 ?_
    refine reaches_forget_at (a.futPtr + 0x298#64) 4 ?_
    refine reaches_forget_at ((rb0.sp - 0xcf0#64) + 0x2e0#64) 4 ?_
    refine reaches_forget_at ((rb0.sp - 0xcf0#64) + 0x3f0#64) 8 ?_
    sep_rw [forget_ptsTo_len ((rb0.sp - 0xcf0#64) + 0x2c0#64)
        (leBytes128 (word128OfBytesLE (bs40S.drop 4) 0) ++
          leBytes128 (word128OfBytesLE (bs40S.drop 20) 0)) 32 rfl,
      forget_ptsTo_len ((rb0.sp - 0xcf0#64) + 0x3f8#64) bs40S 40 hbs40S,
      uninit_merge_off a.futPtr 0x298 4 0x24 0x29c 0x28,
      uninit_merge (rb0.sp - 0xcf0#64) 0x2c0 32 0x2e0,
      uninit_merge (rb0.sp - 0xcf0#64) 0x2e0 4 0x2e4,
      uninit_merge (rb0.sp - 0xcf0#64) 0x2e4 0x10c 0x3f0,
      uninit_merge_off (rb0.sp - 0xcf0#64) 0x3f0 8 40 0x3f8 48,
      uninit_merge (rb0.sp - 0xcf0#64) 0x3f0 48 0x420,
      uninit_merge (rb0.sp - 0xcf0#64) 0x420 0x860 0xc80,
      ← uninit_merge (rb0.sp - 0xcf0#64) 0x350 0x930 0xc80,
      ← uninit_merge_off (rb0.sp - 0xcf0#64) 0x350 32 0x910 0x370 0x930,
      ← uninit_merge_off (rb0.sp - 0xcf0#64) 0x370 4 0x90c 0x374 0x910,
      ← uninit_merge_off (rb0.sp - 0xcf0#64) 0x374 0x7c 0x890 0x3f0 0x90c,
      ← uninit_merge_off (rb0.sp - 0xcf0#64) 0x3f0 48 0x860 0x420 0x890]
    -- 6. `store_session` + poll + drop + `drop_glue<SessionStructure>` + `prev = []` in `b06Win03f4Atom`
    have hp_88 := ptsToU64_pair_eq (a.futPtr + 0x88#64) a.sessionStorePtr (pl.atomAddr sessionStoreVtAtom.id)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp_88
    sep_rw [hp_88]
    refine reaches_pers_extract (vt_store_session_of hvt) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_with_fut_vt sdeps.vt_store_session (by sep_frame; exact Entails.rfl) ?_
    dsimp only
    sep_rw [cliAddressOwn_split_ref m.Block a.remoteAddrPtr dqR rName rDev]
    sym_open_inv as ⟨pad7R2, hpad7R2⟩
    refine reaches_with_sub bug06MdpAtom b06Win03f4Atom 0x03f4 0 hmdp hno_ven b06Win03f4Atom_ok rfl
      (by sep_frame; exact Entails.rfl) fun hsub03f4 hven03f4 => ?_
    have _ := hsub03f4
    have _ := hven03f4 b06Win03f4Atom.id 0x88
    have _ := hven03f4 b06Win03f4Atom.id 0xbc
    have _ := hven03f4 b06Win03f4Atom.id 0x168
    sym_steps 4; sym_step; sym_bind_regs rCallT
    have hsimdCT : SimdV10To15Eq rb0 rCallT := simdV10To15Eq_upd hsimd03f4
    refine reaches_blr_call (rb := rCallT) (cap := rem)
      (nextPc := (shiftAtomPl pl bug06MdpAtom.id b06Win03f4Atom.id 0x03f4).atomAddr b06Win03f4Atom.id + 0x14#64)
      (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
        (sdeps.store_session_ok a.sessionStorePtr a.remoteAddrPtr (a.futPtr + 0xe0#64) pa4 sa4))
      hspF_al rfl (by dsimp [storeSessionSpec, boxed32Ptr3TraitSpec]; omega)
      (by dsimp only [storeSessionSpec, boxed32Ptr3TraitSpec]
          rw [pure_eq_emp ⟨rfl, rfl, rfl, by omega, by omega⟩, emp_sepConj]
          sep_frame; exact Entails.rfl) fun rT1 hcsT1 => ?_
    dsimp only [storeSessionSpec, boxed32Ptr3TraitSpec]; sym_open_inv as ⟨hvt_t1⟩
    have hsimdT1 : SimdV10To15Eq rb0 rT1 := simdV10To15Eq_step hsimdCT hcsT1
    rw [regs_eq_of_fields rT1
      { rT1 with sp := rb0.sp - 0xcf0#64, x1 := pl.atomAddr storeSessionFutVtAtom.id,
                 x19 := a.futPtr, x24 := (rb0.sp - 0xcf0#64) + 0x380#64,
                 x25 := a.cxPtr, x26 := a.pollSretPtr, x28 := (rb0.sp - 0xcf0#64) + 0x220#64 }
      (hsp := hcsT1.sp_eq) (h1 := hvt_t1) (h19 := hcsT1.x19_eq) (h24 := hcsT1.x24_eq)
      (h25 := hcsT1.x25_eq) (h26 := hcsT1.x26_eq) (h28 := hcsT1.x28_eq)]
    sym_steps 5; sym_step; sym_bind_regs rPollT
    have hsimdPT : SimdV10To15Eq rb0 rPollT := simdV10To15Eq_upd hsimdT1
    refine reaches_blr_call (rb := rPollT) (cap := rem)
      (nextPc := (shiftAtomPl pl bug06MdpAtom.id b06Win03f4Atom.id 0x03f4).atomAddr b06Win03f4Atom.id + 0x2c#64)
      (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
        (sdeps.poll_store_session_ok ((rb0.sp - 0xcf0#64) + 0x3f0#64) rT1.x0 a.sessionStorePtr
          a.remoteAddrPtr (a.futPtr + 0xe0#64) dqR .full chSess rName rDev [] (some sd'')
          (pa4 - mallocPhysCost 32) (sa4 - mallocSlotsCost 32)))
      hspF_al rfl (by dsimp [storeSessionPollSpec]; omega)
      (by dsimp only [storeSessionPollSpec]
          rw [pure_eq_emp ⟨rfl, rfl, h3f0_al, h3f0_48, hrn, hch_sess, hser_bnd, by omega, by omega⟩, emp_sepConj]
          sep_frame; exact Entails.rfl) fun rT2 hcsT2 => ?_
    dsimp only [storeSessionPollSpec]
    sym_open_inv as ⟨pa5, sa5, hpa5, hsa5⟩
    rw [hser_ok]; simp only [PollReadyUnitResultOwn, ↓reduceIte, resultOkNeg2Word]
    sym_open_inv as ⟨tail40U, _, ht40U⟩
    have hsimdT2 : SimdV10To15Eq rb0 rT2 := simdV10To15Eq_step hsimdPT hcsT2
    sep_rw [cliAddressOwn_of_ref m.Block a.remoteAddrPtr dqR rName rDev hpad7R2]
    refine reaches_bupd_sub
      (boxedFut32Ptr3_to_raw m.Block rT1.x0 a.sessionStorePtr a.remoteAddrPtr (a.futPtr + 0xe0#64) 1#8)
      (by sep_frame; exact Entails.rfl) ?_
    dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨hfpT_ne, hfpT_al, hfpT_bnd⟩
    rw [show ((rb0.sp - 0xcf0#64) + 0x3f0#64) + 8#64 = (rb0.sp - 0xcf0#64) + 0x3f8#64 by bv_omega]
    have hsp40U := split_tail40_for_exit ((rb0.sp - 0xcf0#64) + 0x3f8#64) ht40U
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsp40U
    sep_rw [hsp40U]
    rw [regs_eq_of_fields rT2
      { rT2 with sp := rb0.sp - 0xcf0#64, x19 := a.futPtr, x24 := (rb0.sp - 0xcf0#64) + 0x380#64,
                 x25 := a.cxPtr, x26 := a.pollSretPtr, x28 := (rb0.sp - 0xcf0#64) + 0x220#64 }
      (hsp := hcsT2.sp_eq) (h19 := hcsT2.x19_eq) (h24 := hcsT2.x24_eq)
      (h25 := hcsT2.x25_eq) (h26 := hcsT2.x26_eq) (h28 := hcsT2.x28_eq)]
    sym_steps 12; sym_bind_regs rPreT
    have hsimdPreT : SimdV10To15Eq rb0 rPreT := simdV10To15Eq_upd hsimdT2
    have hjoinT : ∀ rDT : MachineRegs, CalleeSavedPreserved rPreT rDT →
        Reaches onExit ((shiftAtomPl pl bug06MdpAtom.id b06Win03f4Atom.id 0x03f4).atomAddr b06Win03f4Atom.id + 0x78#64)
          (CodeAtomLoaded b06Win03f4Atom (shiftAtomPl pl bug06MdpAtom.id b06Win03f4Atom.id 0x03f4) ∗
            ctx ∗ regsOwn rDT ∗ StackBelow (rb0.sp - 0xcf0#64) rem ∗
            ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id) .discarded (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id) ∗
            ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id + 0x08#64) .discarded 32#64 ∗
            ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id + 0x10#64) .discarded 8#64 ∗
            ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id + 0x18#64) .discarded (pl.atomAddr LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.storeSessionPollAtom.id) ∗
            ptsToU64 (a.futPtr + 0x2c8#64) .full rT1.x0 ∗
            ptsToU64 (a.futPtr + 0x2d0#64) .full (pl.atomAddr storeSessionFutVtAtom.id) ∗
            ptsToUninit rT1.x0 32 ∗ m.Block rT1.x0 32 ∗
            ptsToU64 ((rb0.sp - 0xcf0#64) + 0x3f0#64) .full (-2#64) ∗
            ptsTo ((rb0.sp - 0xcf0#64) + 0x3f8#64) .full tail40U ∗
            ptsTo ((rb0.sp - 0xcf0#64) + 0x350#64) .full
              (leBytes128 (word128OfBytesLE (tail40U.drop 4) 0) ++
                leBytes128 (word128OfBytesLE (tail40U.drop 20) 0)) ∗
            ptsToU32 ((rb0.sp - 0xcf0#64) + 0x370#64) .full (word32OfBytesLE (tail40U.drop 36) 0) ∗
            ptsToUninit a.pollSretPtr 48 ∗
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
            SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd'') ∗
            ptsToUninit a.futPtr 0x70 ∗ ptsToUninit (a.futPtr + 0x250#64) 0x30 ∗
            RustVecU8Own m.Block (a.futPtr + 0x280#64) .full pt ∗
            ptsToUninit (a.futPtr + 0x298#64) 0x28 ∗
            ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗
            ptsToUninit (a.futPtr + 0x2d8#64) 0x500 ∗
            ptsToUninit (rb0.sp - 0xcf0#64) 0x350 ∗
            ptsToUninit ((rb0.sp - 0xcf0#64) + 0x374#64) 0x7c ∗
            ptsToUninit ((rb0.sp - 0xcf0#64) + 0x420#64) 0x860 ∗
            PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
            CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
            CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
            DirOwn m.Block (a.identityStorePtr + 40#64)
              (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full
              (dirUpsert chIdPeers rName pm.identityKey.publicKey.serialize) ∗
            DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full
              (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗
            CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗
            fdCredit 1 ∗ fsEntries dqFs entries ∗
            MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap pa5 sa5 ∗ Frame)
          (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
            ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 3312) ∗ Out) := by
      intro rDT hcsDT
      have hsimdDT : SimdV10To15Eq rb0 rDT := simdV10To15Eq_step hsimdPreT hcsDT
      rw [regs_eq_of_fields rDT
        { rDT with sp := rb0.sp - 0xcf0#64, x19 := a.futPtr, x20 := rT1.x0, x22 := -2#64,
                   x23 := pl.atomAddr storeSessionFutVtAtom.id, x24 := (rb0.sp - 0xcf0#64) + 0x380#64,
                   x25 := a.cxPtr, x26 := a.pollSretPtr, x28 := (rb0.sp - 0xcf0#64) + 0x220#64 }
        (hsp := hcsDT.sp_eq) (h19 := hcsDT.x19_eq) (h20 := hcsDT.x20_eq) (h22 := hcsDT.x22_eq)
        (h23 := hcsDT.x23_eq) (h24 := hcsDT.x24_eq) (h25 := hcsDT.x25_eq) (h26 := hcsDT.x26_eq)
        (h28 := hcsDT.x28_eq)]
      sym_steps 4
      have _ := hfpT_ne; have _ := hfpT_al; have _ := hfpT_bnd
      sym_call (liftSubSymOk bug06MdpAtom.id b06Win03f4Atom 0x03f4 (hdealloc_ok rT1.x0 32 pa5 sa5))
      have hcsDeT := ‹CalleeSavedPreserved _ _›
      -- Prepare `pt` relocation (`a.futPtr + 0x280 -> a.pollSretPtr + 8`) and `SessionStructure` drop
      refine reaches_forget_at (a.futPtr + 0x2c8#64) 8 ?_
      refine reaches_forget_at (a.futPtr + 0x2d0#64) 8 ?_
      refine reaches_forget_at ((rb0.sp - 0xcf0#64) + 0x370#64) 4 ?_
      refine reaches_forget_at ((rb0.sp - 0xcf0#64) + 0x3f0#64) 8 ?_
      sep_rw [forget_ptsTo_len ((rb0.sp - 0xcf0#64) + 0x350#64)
          (leBytes128 (word128OfBytesLE (tail40U.drop 4) 0) ++
            leBytes128 (word128OfBytesLE (tail40U.drop 20) 0)) 32 rfl,
        forget_ptsTo_len ((rb0.sp - 0xcf0#64) + 0x3f8#64) tail40U 40 ht40U,
        uninit_merge_off a.futPtr 0x2c1 7 8 0x2c8 15,
        uninit_merge_off a.futPtr 0x2c1 15 8 0x2d0 23,
        uninit_merge_off a.futPtr 0x2c1 23 0x500 0x2d8 0x517,
        uninit_merge (rb0.sp - 0xcf0#64) 0x350 32 0x370,
        uninit_merge (rb0.sp - 0xcf0#64) 0x370 4 0x374,
        uninit_merge_off (rb0.sp - 0xcf0#64) 0x374 0x7c 8 0x3f0 0x84,
        uninit_merge_off (rb0.sp - 0xcf0#64) 0x374 0x84 40 0x3f8 0xac,
        uninit_merge_off (rb0.sp - 0xcf0#64) 0x374 0xac 0x860 0x420 0x90c,
        ← uninit_merge_off (rb0.sp - 0xcf0#64) 0x374 12 0x900 0x380 0x90c,
        uninit_merge (rb0.sp - 0xcf0#64) 0x374 12 0x380,
        ← uninit_merge_off (rb0.sp - 0xcf0#64) 0x380 16 0x8f0 0x390 0x900,
        ← uninit_merge_off (rb0.sp - 0xcf0#64) 0x390 4 0x8ec 0x394 0x8f0,
        ← uninit_merge_off (rb0.sp - 0xcf0#64) 0x394 16 0x8dc 0x3a4 0x8ec,
        reloc_vecU8 m.Block .full pt (a.futPtr + 0x280#64) (a.pollSretPtr + 8#64) (by bv_omega)]
      sym_open_inv as ⟨vecBs24F, hvec24F⟩
      sep_rw [split_vec24_4_16_4 (a.futPtr + 0x280#64) hvec24F]
      dsimp only [SessionRecordRawOwn, OptSessionStructureOwn]
      rw [show (a.futPtr + 0xe0#64) + 0x18#64 = a.futPtr + 0xf8#64 by bv_omega]
      sym_open_inv as ⟨_⟩
      sep_rw [sessionStructure_peek_cap (block := m.Block) (a.futPtr + 0xf8#64) sd'']
      sym_open_inv as ⟨ssCap, ssRest, hss63⟩
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      sym_steps 11; sym_branch hcmn_ss
      · exact False.elim (Bool.eq_false_iff.mp (ofNat64_add_one_ne_zero hss63) hcmn_ss)
      refine reaches_apply_sub
        (Entails.trans (Entails.of_eq (sepConj_assoc _ _ _).symm)
          (sepImp_mp_swap (ptsToU64 (a.futPtr + 0xf8#64) .full (BitVec.ofNat 64 ssCap) ∗ ssRest)
            (SessionStructureOwn m.Block (a.futPtr + 0xf8#64) .full sd'')))
        (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
      have hf8_al : (a.futPtr + 0xf8#64).toNat % 8 = 0 := by bv_omega
      have hf8_nz : a.futPtr + 0xf8#64 ≠ 0#64 := by bv_omega
      sym_call (liftSubAtomOk bug06MdpAtom.id b06Win03f4Atom 0x03f4
        (hdrop_ss (a.futPtr + 0xf8#64) sd'' pa5 sa5))
      have hcsSS := ‹CalleeSavedPreserved _ _›
      -- Drop `RustVecVecU8Own m.Block (a.futPtr + 0xe0#64) .full []` (`04b4 -> 0544 -> 08d4/0564 -> 37b8`)
      dsimp only [RustVecVecU8Own]
      sym_open_inv as ⟨prevCap, prevBuf, _, _, hprevCap63, hprevBufNe, hprevBufBnd⟩
      have hp_e8 := ptsToU64_pair_eq (a.futPtr + 0xe8#64) prevBuf 0#64
      simp only [List.length_nil, BitVec.add_assoc, BitVec.reduceAdd] at hp_e8 ⊢
      sep_rw [hp_e8]
      sym_steps 3; sym_branch hcbz_prev
      · have hpc0 : prevCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbz_prev
        subst hpc0; simp only [↓reduceIte]; sym_bind_regs r08d4
        b06_exit_to ctx 0x08d4#64
        refine reaches_with_sub bug06MdpAtom b06Win08d4Atom 0x08d4 0 hmdp hno_ven b06Win08d4Atom_ok rfl
          (by sep_frame; exact Entails.rfl) fun hsub08d4 _ => ?_
        have _ := hsub08d4; sym_steps 2; sym_bind_regs r37b8
        have hsimd37b8 : SimdV10To15Eq rb0 r37b8 :=
          simdV10To15Eq_upd (simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd
            (simdV10To15Eq_step (simdV10To15Eq_upd hsimdDT) hcsDeT)) hcsSS))
        b06_exit_to ctx 0x37b8#64
        sep_rw [← hp_88, ← hp_e8]
        refine reaches_forget_argsBlock (a.futPtr + 0x70#64) a (by bv_omega)
          (by dsimp only [MdpArgsBlock, ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_vecHdr24 (a.futPtr + 0xe0#64) _ _ _
          (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_at (a.futPtr + 0x280#64) 4 ?_
        refine reaches_forget_at (a.futPtr + 0x284#64) 16 ?_
        refine reaches_forget_at (a.futPtr + 0x294#64) 4 ?_
        sep_rw [uninit_merge a.futPtr 0x70 0x70 0xe0,
          uninit_merge a.futPtr 0xe0 24 0xf8,
          uninit_merge a.futPtr 0xf8 344 0x250,
          uninit_merge a.futPtr 0x250 0x30 0x280,
          uninit_merge a.futPtr 0x280 4 0x284,
          uninit_merge a.futPtr 0x284 16 0x294,
          uninit_merge a.futPtr 0x294 4 0x298,
          uninit_merge a.futPtr 0x298 0x28 0x2c0]
        refine reaches_mat_uninit ((rb0.sp - 0xcf0#64) + 0x394#64) 16
          (by sep_frame; exact Entails.rfl) fun tail16 ht16 => ?_
        exact Reaches.mono_pre (by sep_perm)
          (b06_ret_37b8 m a (rb := r37b8) (pt := pt) (vecBs24 := vecBs24F) (tail16 := tail16)
            (Frame := PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
              CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
              CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
              DirOwn m.Block (a.identityStorePtr + 40#64)
                (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full
                (dirUpsert chIdPeers rName pm.identityKey.publicKey.serialize) ∗
              DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full
                (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗
              CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗
              fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa5 sa5 ∗ Frame)
            hmdp hno_ven ha_valid hsp0 hf_le hvec24F ht16 rfl rfl (by dsimp only [r37b8]; simp) rfl rfl rfl
            hsimd37b8 (Entails.trans (by sep_perm) (hout pa5 sa5 np' tp' (by omega) (by omega))))
      · have hpc_ne : prevCap ≠ 0 := fun h0 => by subst h0; simp at hcbz_prev
        simp only [hpc_ne, ↓reduceIte, RustVecU8SliceOwn, Nat.mul_zero, BitVec.add_zero,
          Nat.sub_zero, emp_sepConj]
        sym_steps 4
        have hmul24 : ((BitVec.ofNat 64 prevCap + (BitVec.ofNat 64 prevCap <<< 1)) <<< 3) =
            BitVec.ofNat 64 (24 * prevCap) := by
          have hc1 : (BitVec.ofNat 64 prevCap).toNat = prevCap := ofNat64_toNat (by omega)
          have hc24 : (BitVec.ofNat 64 (24 * prevCap)).toNat = 24 * prevCap := ofNat64_toNat (by omega)
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, hc1, hc24, Nat.shiftLeft_eq, Nat.reducePow]; omega
        rw [hmul24]
        have _ := hprevBufNe; have _ := hprevBufBnd
        sym_call (liftSubSymOk bug06MdpAtom.id b06Win03f4Atom 0x03f4
          (hdealloc_ok prevBuf (24 * prevCap) pa5 sa5))
        have hcsPrev := ‹CalleeSavedPreserved _ _›
        sym_steps 2; sym_bind_regs r37b8
        have hsimd37b8 : SimdV10To15Eq rb0 r37b8 :=
          simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd (simdV10To15Eq_step
            (simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd hsimdDT) hcsDeT)) hcsSS)) hcsPrev)
        b06_exit_to ctx 0x37b8#64
        sep_rw [← hp_88, ← hp_e8]
        refine reaches_forget_argsBlock (a.futPtr + 0x70#64) a (by bv_omega)
          (by dsimp only [MdpArgsBlock, ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_vecHdr24 (a.futPtr + 0xe0#64) _ _ _
          (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_at (a.futPtr + 0x280#64) 4 ?_
        refine reaches_forget_at (a.futPtr + 0x284#64) 16 ?_
        refine reaches_forget_at (a.futPtr + 0x294#64) 4 ?_
        sep_rw [uninit_merge a.futPtr 0x70 0x70 0xe0,
          uninit_merge a.futPtr 0xe0 24 0xf8,
          uninit_merge a.futPtr 0xf8 344 0x250,
          uninit_merge a.futPtr 0x250 0x30 0x280,
          uninit_merge a.futPtr 0x280 4 0x284,
          uninit_merge a.futPtr 0x284 16 0x294,
          uninit_merge a.futPtr 0x294 4 0x298,
          uninit_merge a.futPtr 0x298 0x28 0x2c0]
        refine reaches_mat_uninit ((rb0.sp - 0xcf0#64) + 0x394#64) 16
          (by sep_frame; exact Entails.rfl) fun tail16 ht16 => ?_
        exact Reaches.mono_pre (by sep_perm)
          (b06_ret_37b8 m a (rb := r37b8) (pt := pt) (vecBs24 := vecBs24F) (tail16 := tail16)
            (Frame := PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
              CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
              CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
              DirOwn m.Block (a.identityStorePtr + 40#64)
                (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full
                (dirUpsert chIdPeers rName pm.identityKey.publicKey.serialize) ∗
              DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full
                (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗
              CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗
              fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa5 sa5 ∗ Frame)
            hmdp hno_ven ha_valid hsp0 hf_le hvec24F ht16 rfl rfl (by dsimp only [r37b8]; simp) rfl rfl rfl
            hsimd37b8 (Entails.trans (by sep_perm) (hout pa5 sa5 np' tp' (by omega) (by omega))))
    -- Dispatch `cbz x8` for `store_session` future drop
    sym_branch hdzT
    · sym_bind_regs rDT0; sep_rw [hsp40U.symm]
      exact Reaches.mono_pre (by dsimp only [ptsToU32]; sep_perm) (hjoinT rDT0 cs_of_fields)
    · sym_steps 1; sym_step; sym_bind_regs rCallDT
      have hcsPreT : CalleeSavedPreserved rPreT rCallDT := cs_of_fields
      exact reaches_blr_call (rb := rCallDT) (cap := rem)
        (nextPc := (shiftAtomPl pl bug06MdpAtom.id b06Win03f4Atom.id 0x03f4).atomAddr b06Win03f4Atom.id + 0x78#64)
        (AbiCallOk.mono_ctx (sepConj_elim_right _ _) sdeps.fut_drop_noop_ok) hspF_al rfl
        (by dsimp [noopRetSpec]; omega) (by dsimp only [noopRetSpec]; sep_frame; exact Entails.rfl)
        fun rDT1 hcsDT1 => by
          sep_rw [hsp40U.symm]
          exact Reaches.mono_pre (by dsimp only [ptsToU32]; sep_perm)
            (hjoinT rDT1 (CalleeSavedPreserved.trans hcsPreT hcsDT1))
  -- Dispatch `cbz x8` for `save_identity` future drop
  sym_branch hdzS
  · sym_bind_regs rDS0; sep_rw [hsp40S.symm]
    exact Reaches.mono_pre (by dsimp only [ptsToU32]; sep_perm) (hjoinS rDS0 cs_of_fields)
  · sym_steps 1; sym_step; sym_bind_regs rCallDS
    have hcsPreS : CalleeSavedPreserved rPreS rCallDS := cs_of_fields
    exact reaches_blr_call (rb := rCallDS) (cap := rem)
      (nextPc := (shiftAtomPl pl bug06MdpAtom.id b06Win0278Atom.id 0x0278).atomAddr b06Win0278Atom.id + 0x30#64)
      (AbiCallOk.mono_ctx (sepConj_elim_right _ _) sdeps.fut_drop_noop_ok) hspF_al rfl
      (by dsimp [noopRetSpec]; omega) (by dsimp only [noopRetSpec]; sep_frame; exact Entails.rfl)
      fun rDS1 hcsDS1 => by
        sep_rw [hsp40S.symm]
        exact Reaches.mono_pre (by dsimp only [ptsToU32]; sep_perm)
          (hjoinS rDS1 (CalleeSavedPreserved.trans hcsPreS hcsDS1))

/-! ## 5. Full Mutant Closure & Outer `decrypt_prekey` Contracts for `Synthetic/Bug06` -/

set_option maxHeartbeats 400000 in
/-- Composes Stages 1–3 into `mdpClosureSpecFor` for `Synthetic/Bug06`'s mutated closure
`bug06MdpAtom` on `bug06Hops` (`bug06DecPrekeyDom` / `bug06DecPrekeyEval`). -/
theorem bug06_mdp_closure_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (abortEnv : SepProp)
    (pext : CliExtProtocol onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps abortEnv)
    (sdeps : CliExtStoresSpqr onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps cliStoresSpqrOps abortEnv)
    (hpool : SynOpkPool onExit pl ctx m bug06ChainCloneId)
    (hmdp : ctx ⊢ CodeAtomLoaded bug06MdpAtom pl)
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hplR : RuntimePlacement pl) (hm : ctx ⊢ m.Ctx)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hmc_sym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (htry_dec : ∀ sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
      sd sm smAddrs msgType sessType sN sD rN rD tape pa sa,
      AbiCallOk onExit (pl.atomAddr bug06TryDecryptId) ctx
        (tryDecryptWithStateSpec m realCrypto.F realPqxdhPrims.K synOpkProtocolOps abortEnv
          sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
          sd sm smAddrs msgType sessType sN sD rN rD tape pa sa))
    (hdrop_ss : ∀ ptr sd pa sa,
      AbiCallOk onExit (pl.atomAddr bug06DropSsId) ctx
        (dropGlueSessionStructureSpec m.Heap m.Block ptr sd pa sa m.freeStackNeed))
    (pollSretPtr futPtr cxPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr
      csprngPtr wakerVt nextPtr : BitVec 64)
    (dqCt dqR dqL dqSpk dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr bug06MdpAtom.id) ctx
      (mdpClosureSpecFor m synOpkProtocolOps cliStoresSpqrOps bug06Hops abortEnv
        pollSretPtr futPtr cxPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr
        csprngPtr wakerVt nextPtr dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs
        rName rDev lName lDev chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess
        tape physAvail slotsAvail) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [mdpClosureSpecFor, bug06Hops, BugInjection.Proofs.Computational.SynOpk.Ops.mkSynOpkHops]
  refine reaches_pure_4th fun ⟨hrx0, hrx1, hrx2, hs1, hs2, hs3, hf1, hf2, hf3, hcx1, hcx2, hcx3,
    hct1, hct2, hct3, hrm1, hrm2, hlc1, hlc2, hse1, hse2, hid1, hid2, hid80, hop1, hop2,
    hsp1, hsp2, hkp1, hkp2, hkp80, hcs1, hinner_addrs, _, hdom, hpa_in, hsa_in⟩ => ?_
  have _ := hkp80
  rcases hdom with ⟨hrn, _, _, _, _, _, _, _, _, _, hct_le_ser, hv_sess, hv_peers, hpeer_some,
    hch_peers, hch_sess, ⟨bs0, hget0, _, hdeser0⟩,
    ⟨sd, pt, sd'', serBs, hload, hprom_b, hprom_m, hver_eq, hready, hshape, htry_ok, hser_bnd, hser_ok⟩⟩
  have hdeser_b : ∀ bs,
      LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.dirGetOpt
        entries LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.sessionsDirBytes chSess
        (addressTextBytes rName rDev) = some bs →
      bs ≠ [] → cliStoresSpqrOps.sessDeserBounded bs := by
    intro bs hget _; rw [hget0] at hget; cases hget; exact hdeser0
  have heval_ok : bug06DecPrekeyEval entries pm rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape =
      .ok (pt, chIdOwn, dirUpsert chIdPeers rName pm.identityKey.publicKey.serialize,
        chKpkOt, chKpkLr, chOpk, dirUpsert chSess (addressTextBytes rName rDev) serBs) := by
    unfold bug06DecPrekeyEval
    rw [hload]; dsimp only; rw [htry_ok]; dsimp only; rw [hser_ok]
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
  have hrem_st : 3312 + (512 + tryDecryptStackNeed m synOpkProtocolOps +
      synOpkProtocolOps.callStack + cliStoresSpqrOps.pollStack +
      m.mallocStackNeed + m.freeStackNeed) ≤
      messageDecryptPrekeyClosureStack m synOpkProtocolOps cliStoresSpqrOps := by
    dsimp only [messageDecryptPrekeyClosureStack]; omega
  -- Budget arithmetic: Stages 1 + 2 + 3 fit comfortably inside `handshakeDecPrekey{Phys,Slots}`
  have hphys_tot :
      (mallocPhysCost 24 + cliStoresSpqrOps.sessPollPhys + mallocPhysCost 33 + synOpkProtocolOps.callPhys) +
      (SMALL_POOL_ENTRY_PHYS + amortizedSessionClonePhysCost sd) +
      (tryDecryptPhysCost synOpkProtocolOps pm.message.ciphertext.length + synOpkProtocolOps.callPhys +
        mallocPhysCost 32 + cliStoresSpqrOps.pollPhys + mallocPhysCost 32 + cliStoresSpqrOps.sessPollPhys) ≤
      handshakeDecPrekeyPhys synOpkProtocolOps cliStoresSpqrOps pm.serialized.length := by
    unfold handshakeDecPrekeyPhys
    have hcl_p := hready.2.2.1
    have htr_p := tryDecryptPhysCost_le_linear synOpkProtocolOps pm.message.ciphertext.length
    have hm24 := mallocPhysCost_le_linear 24
    have hm33 := mallocPhysCost_le_linear 33
    have hm32 := mallocPhysCost_le_linear 32
    have hsp_p : SMALL_POOL_ENTRY_PHYS ≤ 1048576 := by decide
    omega
  have hslots_tot :
      (mallocSlotsCost 24 + cliStoresSpqrOps.sessPollSlots + mallocSlotsCost 33 + synOpkProtocolOps.callSlots) +
      (SMALL_POOL_ENTRY_SLOTS + amortizedSessionCloneSlotsCost sd) +
      (tryDecryptSlotsCost synOpkProtocolOps pm.message.ciphertext.length + synOpkProtocolOps.callSlots +
        mallocSlotsCost 32 + cliStoresSpqrOps.pollSlots + mallocSlotsCost 32 + cliStoresSpqrOps.sessPollSlots) ≤
      handshakeDecPrekeySlots synOpkProtocolOps cliStoresSpqrOps pm.serialized.length := by
    unfold handshakeDecPrekeySlots
    have hcl_s := hready.2.2.2.1
    have htr_s := tryDecryptSlotsCost_le_const synOpkProtocolOps pm.message.ciphertext.length
    have hm24 := mallocSlotsCost_le_const 24
    have hm33 := mallocSlotsCost_le_const 33
    have hm32 := mallocSlotsCost_le_const 32
    have hsp_s : SMALL_POOL_ENTRY_SLOTS = 112 := rfl
    omega
  let StaticFrame : SepProp :=
    MdpWakerCtxOwn cxPtr wakerVt ∗
    DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
    DirOwn m.Block spkPtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗
    DirOwn m.Block kpkPtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full chKpkOt ∗
    DirOwn m.Block (kpkPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full chKpkLr ∗
    DirOwn m.Block opkPtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full chOpk
  refine Reaches.mono_pre (by dsimp only [StaticFrame, a]; sep_perm)
    (b06_stage1_front_ok m a abortEnv
      (rem := messageDecryptPrekeyClosureStack m synOpkProtocolOps cliStoresSpqrOps)
      (pa := physAvail) (sa := slotsAvail) (dqCt := dqCt) (dqR := dqR) (dqFs := dqFs)
      (entries := entries) (pm := pm) (innerAddrs := innerAddrs) (rName := rName) (rDev := rDev)
      (chSess := chSess) (sd := sd)
      (Frame := ptsToUninit pollSretPtr 48 ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
        DirOwn m.Block (idPtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ StaticFrame)
      hplR hno_ven hmc_sym hmc_code hmdp hvt hm pext sdeps
      ha hsp0 (by omega) (by omega) hrx0 hrx1 hrx2 hrn hv_sess hdeser_b hload hprom_b hprom_m
      (by omega) (by omega)
      fun r1 pa1 sa1 hsp1 h19_1 h26_1 h10_1 h25_1 h24_1 h23_1 h11_1 hsimd1 hpa1 hsa1 => ?_)
  refine Reaches.mono_pre (by dsimp only [a]; sep_perm)
    (b06_stage2_clone_ok m a
      (rb0 := rb0) (r1 := r1)
      (rem := messageDecryptPrekeyClosureStack m synOpkProtocolOps cliStoresSpqrOps - 3312)
      (pa1 := pa1) (sa1 := sa1) (dqCt := dqCt) (pm := pm) (innerAddrs := innerAddrs) (sd := sd)
      (Frame := ptsToUninit pollSretPtr 48 ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        CliAddressOwn m.Block localPtr dqL lName lDev ∗
        DirOwn m.Block (idPtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗
        fdCredit 1 ∗ fsEntries dqFs entries ∗ MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ StaticFrame)
      hplR hno_ven hmc_sym hmc_code hmdp sdeps.runtimeCtx hpool
      ha hsp0 (by omega) (by omega) hshape hready.1 hver_eq (by omega) (by omega)
      hsp1 h19_1 h26_1 h10_1 h25_1 h24_1 h23_1 h11_1 hsimd1
      fun r2 pa2 sa2 hsp2 h19_2 h24_2 hsimd2 hpa2 hsa2 => ?_)
  refine Reaches.mono_post
    (fun pc' => sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    (Reaches.mono_pre (by dsimp only [a]; sep_perm)
      (b06_stage3_decrypt_and_store_ok m a pext sdeps hmdp hno_ven hplR hm hvt hlog hmc_sym hmc_code
        htry_dec hdrop_ss (rb0 := rb0) (r2 := r2)
        (rem := messageDecryptPrekeyClosureStack m synOpkProtocolOps cliStoresSpqrOps - 3312)
        (pa2 := pa2) (sa2 := sa2) (nextPtr := nextPtr) (dqCt := dqCt) (dqR := dqR) (dqL := dqL)
        (dqFs := dqFs) (dqTape := dqTape) (entries := entries) (pm := pm) (innerAddrs := innerAddrs)
        (rName := rName) (rDev := rDev) (lName := lName) (lDev := lDev)
        (chIdPeers := chIdPeers) (chSess := chSess) (tape := tape) (sd := sd) (sd'' := sd'')
        (pt := pt) (serBs := serBs) (Frame := StaticFrame)
        (Out := ∃ₛ (paFin saFin : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)),
          ⌜physAvail - handshakeDecPrekeyPhys synOpkProtocolOps cliStoresSpqrOps pm.serialized.length ≤ paFin ∧
            slotsAvail - handshakeDecPrekeySlots synOpkProtocolOps cliStoresSpqrOps pm.serialized.length ≤ saFin⌝ ∗
          MdpClosureReadyPost m pollSretPtr futPtr cxPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr
            spkPtr kpkPtr wakerVt np' dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs (some pt)
            rName rDev lName lDev chIdOwn
            (dirUpsert chIdPeers rName pm.identityKey.publicKey.serialize) chSpk
            chKpkOt chKpkLr chOpk (dirUpsert chSess (addressTextBytes rName rDev) serBs) tp' paFin saFin)
        ha hid80 hsp0 (by omega) (by omega) hrn hinner_addrs hready.2.2.2.2.1 htry_ok
        hch_peers hv_peers hpeer_some hch_sess hser_bnd hser_ok (by omega) (by omega)
        hsp2 h19_2 h24_2 hsimd2 fun paFin saFin np' tp' hpaFin hsaFin => ?_))
  · rw [show messageDecryptPrekeyClosureStack m synOpkProtocolOps cliStoresSpqrOps - 3312 + 3312 =
      messageDecryptPrekeyClosureStack m synOpkProtocolOps cliStoresSpqrOps by omega]
    exact Entails.rfl
  · refine Entails.trans ?_ (sepExists_intro _ paFin)
    refine Entails.trans ?_ (sepExists_intro _ saFin)
    refine Entails.trans ?_ (sepExists_intro _ np')
    refine Entails.trans ?_ (sepExists_intro _ tp')
    rw [pure_eq_emp ⟨by omega, by omega⟩, emp_sepConj]
    dsimp only [MdpClosureReadyPost, MdpEnvOwn, StaticFrame, a]
    sep_perm

/-- End-to-end mutant `libsignal_cli_handshake::decrypt_prekey` contract for `Synthetic/Bug06`
(`bug06OuterAtom` + `bug06MdpAtom`), matching `HrmSpecs.handshakeDecryptPrekeySpec` on `bug06Hops`. -/
theorem bug06_decrypt_prekey_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (abortEnv : SepProp)
    (pext : CliExtProtocol onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps abortEnv)
    (sdeps : CliExtStoresSpqr onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps cliStoresSpqrOps abortEnv)
    (hpool : SynOpkPool onExit pl ctx m bug06ChainCloneId)
    (hsym : pl.symAddr handshakeDecryptPrekeySym = pl.atomAddr bug06OuterAtom.id)
    (houter : ctx ⊢ CodeAtomLoaded bug06OuterAtom pl)
    (hmdp : ctx ⊢ CodeAtomLoaded bug06MdpAtom pl)
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hplR : RuntimePlacement pl) (hm : ctx ⊢ m.Ctx)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hmc_sym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (htry_dec : ∀ sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
      sd sm smAddrs msgType sessType sN sD rN rD tape pa sa,
      AbiCallOk onExit (pl.atomAddr bug06TryDecryptId) ctx
        (tryDecryptWithStateSpec m realCrypto.F realPqxdhPrims.K synOpkProtocolOps abortEnv
          sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
          sd sm smAddrs msgType sessType sN sD rN rD tape pa sa))
    (hdrop_ss : ∀ ptr sd pa sa,
      AbiCallOk onExit (pl.atomAddr bug06DropSsId) ctx
        (dropGlueSessionStructureSpec m.Heap m.Block ptr sd pa sa m.freeStackNeed))
    (hstack : handshakeDecPrekeyStack m synOpkProtocolOps cliStoresSpqrOps ≤ bug06Hops.hrmStack)
    (sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr : BitVec 64)
    (dqCt dqR dqL dqSpk dqFs dqTape dqSp : Dfrac) (entries : FsPath → Option FsEntry)
    (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr handshakeDecryptPrekeySym) ctx
      (handshakeDecryptPrekeySpec m bug06Hops abortEnv
        sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr
        dqCt dqR dqL dqSpk dqFs dqTape dqSp entries pm innerAddrs rName rDev lName lDev
        chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail) := by
  have hcode' : ctx ⊢ CodeAtomLoaded handshakeDecryptPrekeyAtom (bug06OuterRemap.apply pl) :=
    ctx_codeAtomLoaded_of_checkTwin houter bug06OuterAtom_twin_ok
  have hmap_out : bug06OuterRemap.idMapsTo handshakeDecryptPrekeyAtom.id bug06OuterAtom.id = true := by decide
  have hmap_mdp : bug06OuterRemap.idMapsTo messageDecryptPrekeyClosureAtom.id bug06MdpAtom.id = true := by decide
  have hmap_wk : bug06OuterRemap.idMapsTo cleanHsWakerVtId bug06WakerVtId = true := by decide
  have hsym' : pl.symAddr handshakeDecryptPrekeySym =
      (bug06OuterRemap.apply pl).atomAddr handshakeDecryptPrekeyAtom.id := by
    rw [bug06OuterRemap.apply_idMapsTo_addr hmap_out]; exact hsym
  have hv60' : (bug06OuterRemap.apply pl).veneerAt handshakeDecryptPrekeyAtom.id 0x60 = none := by
    rw [bug06OuterRemap.apply_idMapsTo_veneer hmap_out 0x60]; exact hno_ven _ _
  have hcl' : ∀ (pollSretPtr futPtr cxPtr csprngPtr : BitVec 64),
      AbiCallOk onExit ((bug06OuterRemap.apply pl).atomAddr messageDecryptPrekeyClosureAtom.id) ctx
        (mdpClosureSpecFor m synOpkProtocolOps cliStoresSpqrOps bug06Hops abortEnv
          pollSretPtr futPtr cxPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr
          csprngPtr ((bug06OuterRemap.apply pl).atomAddr cleanHsWakerVtId) nextPtr
          dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs rName rDev lName lDev
          chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail) := by
    intro pollSretPtr futPtr cxPtr csprngPtr
    rw [bug06OuterRemap.apply_idMapsTo_addr hmap_mdp, bug06OuterRemap.apply_idMapsTo_addr hmap_wk]
    exact bug06_mdp_closure_ok m abortEnv pext sdeps hpool hmdp hno_ven hplR hm hvt hlog
      hmc_sym hmc_code htry_dec hdrop_ss pollSretPtr futPtr cxPtr ctPtr remotePtr localPtr
      sessPtr idPtr opkPtr spkPtr kpkPtr csprngPtr (pl.atomAddr bug06WakerVtId) nextPtr
      dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail
  exact outer_decrypt_prekey_564_ok (plCode := bug06OuterRemap.apply pl)
    m synOpkProtocolOps cliStoresSpqrOps bug06Hops abortEnv
    sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr
    dqCt dqR dqL dqSpk dqFs dqTape dqSp entries pm innerAddrs rName rDev lName lDev
    chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail
    hsym' hcode' hv60' hcl'
    (by dsimp only [bug06Hops, BugInjection.Proofs.Computational.SynOpk.Ops.mkSynOpkHops,
          LibsignalBinary.Proofs.Cli.MainBridge8.defaultHrmModelOps,
          LibsignalBinary.Proofs.Cli.MainBridge8.concreteHrmModelOps]
        exact Nat.le_max_left _ _)
    (by dsimp only [bug06Hops, BugInjection.Proofs.Computational.SynOpk.Ops.mkSynOpkHops,
          LibsignalBinary.Proofs.Cli.MainBridge8.defaultHrmModelOps,
          LibsignalBinary.Proofs.Cli.MainBridge8.concreteHrmModelOps]
        exact Nat.le_max_left _ _)
    hstack

end BugInjection.Proofs.Computational.SynOpk.Bug06DecryptPrekey
