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
public import BugInjection.Proofs.Computational.PrekeyReject.V3Witness
public import BugInjection.Proofs.Computational.PrekeyReject.Bug14Atoms
public import BugInjection.Proofs.Computational.PrekeyReject.Bug14DecryptPrekey1
public import BugInjection.Proofs.Computational.PrekeyReject.Bug14DecryptPrekey2
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Common.RflKernel
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.AutoCliTransfer
import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol2
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
import LibsignalBinary.Proofs.Cli.LinkBudgets
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
import LibsignalBinary.Proofs.Cli.RatchetDefs
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Cli.SmallClonePool1
import LibsignalBinary.Proofs.Cli.SmallClonePool3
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
import LibsignalBinary.Proofs.Cli.MainBridge8

/-!
# Mutated `decrypt_prekey` Stages 3–4 & Top-Level Contract for `Synthetic/Bug14`

Completes the VDec proof for `Synthetic/Bug14` (`synthetic-prekey-start-v3-accept`),
composing Stages 1–2 (`Bug14DecryptPrekey1`/`2`) with:
- Stage 3a (`+0x162c -> +0x1be4`): `FreshBobCloneShape` clone of `bobSd` inside `SynOpkPool`,
  version check, and `SessionStructureOwn` assembly at `spF + 0xab0`.
- Stage 3b (`+0x1be4 -> +0x3444`): `try_decrypt_with_state` = `.ok (pt, sd'')`,
  `memcpy(344)`, and `SessionRecord::set_session_state`.
- Stage 4a (`+0x3444 -> +0x034c`): `save_identity` + poll + drop, `pko20` copy, and
  `mark_kyber_pre_key_used` + poll.
- Stage 4b (`+0x034c -> ret`): `mark_kpk` drop, `pm.preKeyId = none` skip over
  `remove_pre_key`, `store_session` + poll + drop, `drop_glue<SessionStructure>`,
  empty `prev` drop, and `Poll::Ready(Ok(pt))`.
- `bug14_mdp_closure_ok` & `bug14_decrypt_prekey_ok` (wrapping `outer_decrypt_prekey_564_ok`
  via `bug14OuterRemap`).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace BugInjection.Proofs.Computational.PrekeyReject.Bug14DecryptPrekey

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved AbiSpec AbiCallOk
  CodeAtomLoaded RODataAtomLoaded StackBelow Reaches emp regsOwn
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit fdCredit fsEntries
  emp_sepConj sepConj_emp sepConj_comm sepConj_assoc sepConj_mono sepConj_mono_left
  sepConj_mono_right sepConj_elim_left sepConj_elim_right sepExists_intro sepExists_elim
  sepExists_mono pure_sepConj_intro_left pure_sepConj_elim_left sepImp_intro sepImp_mp
  pers_dup ptsTo_append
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
open CryptoGames.MLKEM (Kyber1024DecapsTerminates)
open CryptoGames.LibsignalSession (PublicKey PrivateKey KeyPair IdentityKey)
open CryptoGames.LibsignalSessionApi (KyberPayload PreKeySignalMessage)
open CryptoVerification.RecordCodecs (SignedPreKeyRecordStructure)
open CryptoVerification.SignalSession (realCrypto realPqxdhPrims)
open LibsignalBinary.Generated.Cli (
  cst8Atom
  lanon_003f00a79e91920624d59726495b7b90_46Atom
  lanon_003f00a79e91920624d59726495b7b90_48Atom
  lanon_003f00a79e91920624d59726495b7b90_49Atom
  lanon_003f00a79e91920624d59726495b7b90_51Atom
)
open LibsignalBinary.Proofs.Runtime.Spec (
  RuntimePlacement RuntimeLoadedCtx RuntimeSatisfiesModule
)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord resultOkNeg2Word RustVecU8Own RustVecU8SliceOwn RustVecVecU8Own
  PublicKeyAt IdentityKeyAt KeyPairAt KemKeyPairOwn ProtoChainData ProtoChainOwn
  VecProtoChainOwn OptProtoChainOwn OptPendingPreKeyOwn OptPendingKyberOwn
  ProtoSessionData SessionStructureOwn OptSessionStructureOwn SessionRecordRawOwn
  SignalMessageOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.DropGlue (
  dropGlueSessionStructureSpec dropGlueSessionStructureSpec_frameX16
  dropGlueSessionStructureSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.AutoCliTransfer (ctx_codeAtomLoaded_of_checkTwin)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges handshakeDecryptPrekeySpec)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (handshakeDecryptPrekeySym)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  addressTextBytes decimalBytes CliAddressRef CliAddressOwn PreKeySignalMessageOwn
  PollReadyUnitResultOwn PollReadyVecResultOwn DirOwn CliHwStorageInv
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (curveKeyPairDecode)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (
  kemKeyPairOpt isSameAccountBool
  cliAddressOwn_to_protocolAddressOwn protocolAddressOwn_to_cliAddressOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol2 (
  setSessionStateRawSpec_frameX16 setSessionStateRawSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  sessionStoreVtAtom identityStoreVtAtom preKeyStoreVtAtom signedPreKeyStoreVtAtom kyberPreKeyStoreVtAtom
  storeSessionSym saveIdentitySym markKyberPreKeyUsedSym
  saveIdentityFutVtAtom markKyberPreKeyUsedFutVtAtom storeSessionFutVtAtom
  getIdentityKeyPairFutVtAtom getKyberPreKeyFutVtAtom getLocalRegistrationIdFutVtAtom
  saveIdentityPollAtom markKyberPreKeyUsedPollAtom storeSessionPollAtom
  cliDropGlueGetIdentityClosureAtom StoresTraitVtablesLoaded noopRetSpec
  noopRetSpec_frameX16 noopRetSpec_frameX30 dirUpsert DirValidRead
  identitiesDirBytes sessionsDirBytes signedPreKeysDirBytes
  oneTimeKyberDirBytes lastResortKyberDirBytes idKeyPairFileBytes regIdFileBytes
  baseKeysSuffixBytes dirGetOpt SpkFileBounded
  evalLoadSession evalPeerIdentity evalGetSignedPreKey evalGetKyberPreKey
  evalGetIdentityKeyPair evalGetLocalRegId evalMarkKyberUsed
  PollReadyBoolResultOwn BoxedFuture16SelfOwn BoxedFuture32Ptr3Own BoxedFuture32MarkKyberOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (
  saveIdentitySpec markKyberPreKeyUsedSpec storeSessionSpec boxed32Ptr3TraitSpec
  saveIdentityPollSpec markKyberPreKeyUsedPollSpec storeSessionPollSpec
  boxed32Ptr3TraitSpec_frameX16 boxed32Ptr3TraitSpec_frameX30
  markKyberPreKeyUsedSpec_frameX16 markKyberPreKeyUsedSpec_frameX30
  saveIdentityPollSpec_frameX16 saveIdentityPollSpec_frameX30
  markKyberPreKeyUsedPollSpec_frameX16 markKyberPreKeyUsedPollSpec_frameX30
  storeSessionPollSpec_frameX16 storeSessionPollSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliExtStoresSpqr)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (checkSubCodeAtom shiftAtomAddr shiftAtomPl)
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
open LibsignalBinary.Proofs.Cli.RatchetClone0 (pure_eq_emp ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_in_rt_ctx reaches_forget_vecHdr24
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (
  relocAt_of_relocHead relocHead_sessionStructure leBytes128_word128_exact
  split_ptsTo_word64 split_ptsTo_word128 reaches_blr_call
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (reaches_forget_ptsTo_len reaches_forget_u64)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0
  word128OfBytesLE_leBytes128_pair_16 ptsToU128_pair_eq reaches_apply_sub
  sessionStructure_peek_cap
)
open LibsignalBinary.Proofs.Cli.SmallClonePool1 (SMALL_POOL_ENTRY_PHYS SMALL_POOL_ENTRY_SLOTS)
open LibsignalBinary.Proofs.Cli.SmallClonePool3 (
  amortizedProtoChainCloneSpec_frameX16 amortizedProtoChainCloneSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  handshakeDecryptPrekeyAtom messageDecryptPrekeyClosureAtom reaches_pure_4th
)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (
  reaches_forget_ptsTo reaches_mat_uninit ofNat64_toNat ofNat64_eq_zero_iff
  ofNat64_add_one_ne_zero reaches_strip_alloc_pure reloc_vecU8 reloc_protoChain
  ClonedVecParts clonedVecParts_nonempty max_malloc_req_lt_pow63 alloc_u8_pure memcpy_u8_pure
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (
  TryDecryptWithStateBounded tryDecryptWithStateSpec tryDecryptWithStateSpec_frameX16
  tryDecryptWithStateSpec_frameX30 tryDecryptPhysCost tryDecryptSlotsCost tryDecryptStackNeed
  evalTryDecryptWithState
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (
  SessionTargetReady MdpSavedRegs SimdV10To15Eq simdV10To15Eq_step
  BoxedFutRawOwn boxedFut32Ptr3_to_raw boxedFut32MarkKyber_to_raw
  evalTryDecryptWithState_dev32_eq handshakeDecPrekeyPhys handshakeDecPrekeySlots
  handshakeDecPrekeyStack tryDecryptPhysCost_le_linear tryDecryptSlotsCost_le_const
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (
  MdpArgs simdV10To15Eq_upd split_ptsTo_word32 split_tail40_for_exit
  forget_ptsTo_len merge_uninit_eq
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (
  MdpArgsBlock regIdWord ptsToU32_regIds_eq Words96At ptsTo_eq_words96
  ptsToU32_pair_eq readSlice8_leBytes32_pair word32_leBytes32_pair_0 word32_leBytes32_pair_4
  uninit_merge reaches_forget_at unpack_rustVecU8_nonempty repack_vec_nonempty
  protoChain_peek_cap pksm_peek_msgVer ClonedOptPpkParts ClonedOptPkpParts
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a1 (
  reaches_forget_argsBlock repack_tail36_3558
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a2 (uninit_merge_off)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3b1 (split_vec24_4_16_4)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 (
  regs_eq_of_fields cs_of_fields readSlice16_leBytes64_pair word64_leBytes64_pair_0
  word64_leBytes64_pair_8 zext128_trunc64 reaches_pers_extract reaches_bupd_sub
  reaches_with_fut_vt sepImp_mp_swap neg3_add3_ne_zero
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2a (MdpPko20Match)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyOuter (
  MdpFutureInitOwn MdpWakerCtxOwn MdpEnvOwn MdpClosureReadyPost messageDecryptPrekeyClosureStack
)
open BugInjection.Proofs.Computational.SynOpk.Ops (synOpkProtocolOps)
open BugInjection.Proofs.Computational.SynOpk.MdpCommon (
  FreshBobCloneShape SynOpkPool SynOpkPoolFor memcpy_uninit_of_code
  reaches_with_sub liftSubSymOk liftSubAtomOk exit_sub pack_cloned_ss
)
open BugInjection.Proofs.Computational.SynOpk.OuterDecryptPrekey (
  mdpClosureSpecFor outer_decrypt_prekey_564_ok
)
open BugInjection.Proofs.Computational.PrekeyReject.V3Witness (
  v3DecPrekeyDom v3DecPrekeyEval v3DecPrekeyEval_ok_of v3Hops
)
open BugInjection.Proofs.Computational.PrekeyReject.Bug14Atoms (
  bug14OuterAtom bug14MdpAtom bug14WakerVtId bug14TryDecryptId bug14ChainCloneId
  bug14DropSsId cleanHsWakerVtId bug14OuterRemap bug14OuterAtom_twin_ok
  bug14DropSpeAtom bug14DropSpeJtAtom bug14DropPpiAtom
  bug14Cst16Off20Atom bug14Cst16Off30Atom bug14Lanon88Atom
  b14Win0000Atom b14Win0000Atom_ok b14Win0160Atom b14Win0160Atom_ok
  b14Win02acAtom b14Win02acAtom_ok b14Win034cAtom b14Win034cAtom_ok
  b14Win04f4Atom b14Win04f4Atom_ok b14Win0748Atom b14Win0748Atom_ok
  b14Win156cAtom b14Win156cAtom_ok b14Win1820Atom b14Win1820Atom_ok
  b14Win1ae0Atom b14Win1ae0Atom_ok b14Win1d0cAtom b14Win1d0cAtom_ok
  b14Win3444Atom b14Win3444Atom_ok b14Win3554Atom b14Win3554Atom_ok
)
open BugInjection.Proofs.Computational.PrekeyReject.Bug14DecryptPrekey1 (
  B14MdpArgsValid B14PpiEnv b14_with_maxLog b14_free_mdpStack b14_simd_after_call
  b14_stage1_load_trust_promote_ok
)
open BugInjection.Proofs.Computational.PrekeyReject.Bug14DecryptPrekey2 (
  b14_stage2a_spk_ok b14_stage2b_kpk_ok b14_stage2c_id_bob_ok b14_stage2d_reg_promote_ok
)

private theorem b14_small_malloc_phys :
    mallocPhysCost 16 ≤ 132608 ∧ mallocPhysCost 21 ≤ 132608 ∧
    mallocPhysCost 24 ≤ 132608 ∧ mallocPhysCost 32 ≤ 132608 ∧
    mallocPhysCost 33 ≤ 200000 := by
  decide

attribute [local irreducible] CliHwStorageInv mallocPhysCost mallocSlotsCost RuntimeLoadedCtx

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  amortizedProtoChainCloneSpec_frameX16 amortizedProtoChainCloneSpec_frameX30
  tryDecryptWithStateSpec_frameX16 tryDecryptWithStateSpec_frameX30
  setSessionStateRawSpec_frameX16 setSessionStateRawSpec_frameX30
  dropGlueSessionStructureSpec_frameX16 dropGlueSessionStructureSpec_frameX30
  noopRetSpec_frameX16 noopRetSpec_frameX30
  boxed32Ptr3TraitSpec_frameX16 boxed32Ptr3TraitSpec_frameX30
  markKyberPreKeyUsedSpec_frameX16 markKyberPreKeyUsedSpec_frameX30
  saveIdentityPollSpec_frameX16 saveIdentityPollSpec_frameX30
  markKyberPreKeyUsedPollSpec_frameX16 markKyberPreKeyUsedPollSpec_frameX30
  storeSessionPollSpec_frameX16 storeSessionPollSpec_frameX30
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0
  word128OfBytesLE_leBytes128_pair_16
  readSlice8_leBytes32_pair word32_leBytes32_pair_0 word32_leBytes32_pair_4
  readSlice16_leBytes64_pair word64_leBytes64_pair_0 word64_leBytes64_pair_8

macro "b14_exit3_to " c:term:max targetOff:term : tactic =>
  `(tactic| (apply exit_sub bug14MdpAtom.id $c $targetOff
             on_goal 1 => (dsimp only [shiftAtomPl, shiftAtomAddr]
                           simp only [BEq.rfl, ↓reduceIte, BitVec.sub_eq_add_neg,
                             BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
                           first | rfl | bv_omega)))

/-! ## 1. Narrow Helpers, Local `+0x04fc` Sub-Atom, & `b14_ret_3554` Epilogue -/

/-- Local sub-atom covering `bug14MdpAtom + 0x04fc..0x0518` (`prevCap ≠ 0` dealloc branch). -/
private def b14Win04fcAtom : CodeAtom :=
  { id := { unit := "__prekey_reject_b14", idx := 0x04fc }, align := 4
    bytes := [
      0x8b080508#32, 0xaa1503e0#32, 0x52800102#32, 0xd37df101#32, 0x94000000#32,
      0x92800037#32, 0x14000c10#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0x10, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
        addend := 0 }
    ] }

private theorem b14Win04fcAtom_ok : checkSubCodeAtom bug14MdpAtom b14Win04fcAtom 0x04fc = true := by
  rfl_kernel

private theorem b14_vt_save_id {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ StoresTraitVtablesLoaded pl) :
    ctx ⊢ ptsToU64 (pl.atomAddr identityStoreVtAtom.id + 40#64) .discarded
      (pl.symAddr saveIdentitySym) :=
  Entails.trans h (by unfold StoresTraitVtablesLoaded; dsimp only
                      exact pure_sepConj_elim_left fun _ => by sep_cancel)

private theorem b14_vt_mark_kpk {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ StoresTraitVtablesLoaded pl) :
    ctx ⊢ ptsToU64 (pl.atomAddr kyberPreKeyStoreVtAtom.id + 40#64) .discarded
      (pl.symAddr markKyberPreKeyUsedSym) :=
  Entails.trans h (by unfold StoresTraitVtablesLoaded; dsimp only
                      exact pure_sepConj_elim_left fun _ => by sep_cancel)

private theorem b14_vt_store_session {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ StoresTraitVtablesLoaded pl) :
    ctx ⊢ ptsToU64 (pl.atomAddr sessionStoreVtAtom.id + 32#64) .discarded
      (pl.symAddr storeSessionSym) :=
  Entails.trans h (by unfold StoresTraitVtablesLoaded; dsimp only
                      exact pure_sepConj_elim_left fun _ => by sep_cancel)

private theorem b14_cliAddressOwn_split_ref (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (dq : Dfrac) (nm : List (BitVec 8)) (dv : BitVec 8) :
    CliAddressOwn block p dq nm dv ⊢
      ∃ₛ pad7 : List (BitVec 8), ⌜pad7.length = 7⌝ ∗
        CliAddressRef block p dq nm dv ∗ ptsTo (p + 25#64) dq pad7 := by
  unfold CliAddressOwn CliAddressRef
  refine sepExists_elim fun pad7 => pure_sepConj_elim_left fun ⟨h32, h7⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ pad7)
  rw [pure_eq_emp h7, emp_sepConj, pure_eq_emp h32, emp_sepConj]; sep_perm

private theorem b14_cliAddressOwn_of_ref (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (dq : Dfrac) (nm : List (BitVec 8)) (dv : BitVec 8)
    {pad7 : List (BitVec 8)} (h7 : pad7.length = 7) :
    CliAddressRef block p dq nm dv ∗ ptsTo (p + 25#64) dq pad7 ⊢
      CliAddressOwn block p dq nm dv := by
  unfold CliAddressRef CliAddressOwn
  refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ⌜p.toNat + 32 ≤ 2 ^ 64⌝ ∗ _)
    (pure_sepConj_elim_left fun h32 => ?_)
  refine Entails.trans ?_ (sepExists_intro _ pad7)
  rw [pure_eq_emp ⟨h32, h7⟩, emp_sepConj]; sep_perm

private theorem b14_repack_pksm_addrs {block : BitVec 64 → Nat → SepProp}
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

private theorem b14_split_pko20_16_4 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 20) :
    ptsTo p .full bs =
      (ptsToU128 p .full (word128OfBytesLE bs 0) ∗
        ptsToU32 (p + 16#64) .full (word32OfBytesLE (bs.drop 16) 0)) := by
  rw [split_ptsTo_word128 p (n := 4) h, split_ptsTo_word32 (p + 16#64) (n := 0) (by simp [h]),
      show List.drop 4 (List.drop 16 bs) = [] by simp [h], AtomSep.ptsTo_nil, sepConj_emp]

private theorem b14_split_pko20_words5 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 20) :
    ptsTo p .full bs =
      (ptsToU32 p .full (word32OfBytesLE bs 0) ∗
        ptsToU32 (p + 4#64) .full (word32OfBytesLE (bs.drop 4) 0) ∗
        ptsToU32 (p + 8#64) .full (word32OfBytesLE (bs.drop 8) 0) ∗
        ptsToU32 (p + 12#64) .full (word32OfBytesLE (bs.drop 12) 0) ∗
        ptsToU32 (p + 16#64) .full (word32OfBytesLE (bs.drop 16) 0)) := by
  rw [split_ptsTo_word32 p (n := 16) h,
      split_ptsTo_word32 (p + 4#64) (n := 12) (by simp [h]),
      split_ptsTo_word32 ((p + 4#64) + 4#64) (n := 8) (by simp [h]),
      split_ptsTo_word32 (((p + 4#64) + 4#64) + 4#64) (n := 4) (by simp [h]),
      split_ptsTo_word32 ((((p + 4#64) + 4#64) + 4#64) + 4#64) (n := 0) (by simp [h])]
  have hnil : ((((bs.drop 4).drop 4).drop 4).drop 4).drop 4 = [] := by simp [h]
  rw [hnil, AtomSep.ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

private theorem b14_split_pko16_words4 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 20) :
    ptsToU128 p .full (word128OfBytesLE bs 0) =
      (ptsToU32 p .full (word32OfBytesLE bs 0) ∗
        ptsToU32 (p + 4#64) .full (word32OfBytesLE (bs.drop 4) 0) ∗
        ptsToU32 (p + 8#64) .full (word32OfBytesLE (bs.drop 8) 0) ∗
        ptsToU32 (p + 12#64) .full (word32OfBytesLE (bs.drop 12) 0)) := by
  have h16 : (bs.take 16).length = 16 := by simp [h]
  have heq : ptsToU128 p .full (word128OfBytesLE bs 0) = ptsTo p .full (bs.take 16) := by
    dsimp only [ptsToU128]
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero]
  rw [heq,
      split_ptsTo_word32 p (n := 12) h16,
      split_ptsTo_word32 (p + 4#64) (n := 8) (by simp [h16]),
      split_ptsTo_word32 ((p + 4#64) + 4#64) (n := 4) (by simp [h16]),
      split_ptsTo_word32 (((p + 4#64) + 4#64) + 4#64) (n := 0) (by simp [h16]),
      show ((((bs.take 16).drop 4).drop 4).drop 4).drop 4 = [] by simp,
      AtomSep.ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
  have hw : ∀ k, k ≤ 12 → word32OfBytesLE ((bs.take 16).drop k) 0 = word32OfBytesLE (bs.drop k) 0 := by
    intro k hk
    have e1 : leBytes32 (word32OfBytesLE ((bs.take 16).drop k) 0) = ((bs.take 16).drop k).take 4 := by
      rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by simp [h]; omega), List.drop_zero]
    have e2 : leBytes32 (word32OfBytesLE (bs.drop k) 0) = (bs.drop k).take 4 := by
      rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by simp [h]; omega), List.drop_zero]
    have et : ((bs.take 16).drop k).take 4 = (bs.drop k).take 4 := by
      rw [List.drop_take, List.take_take, show min 4 (16 - k) = 4 by omega]
    simpa [AtomSep.Pure.word32OfBytesLE_leBytes32] using
      congrArg (fun l => word32OfBytesLE l 0) (e1.trans (et.trans e2.symm))
  have hw0 := hw 0 (by omega); simp only [List.drop_zero] at hw0
  rw [hw0, hw 4 (by omega), hw 8 (by omega), hw 12 (by omega)]

private theorem b14_join_bool_tail40 (p : BitVec 64) (b : BitVec 8) {tail39 : List (BitVec 8)}
    (hl39 : tail39.length = 39) :
    (ptsToU8 p .full b ∗ ptsTo (p + 1#64) .full tail39) = ptsTo p .full (b :: tail39) := by
  dsimp only [ptsToU8]
  have h := ptsTo_append (addr := p) (dq := .full) (bs1 := [b]) (bs2 := tail39) (by simp [hl39])
  rw [List.singleton_append, show BitVec.ofNat 64 ([b] : List (BitVec 8)).length = 1#64 from rfl] at h
  exact h.symm

private theorem b14_tail40_words {vecBs24 tail16 : List (BitVec 8)}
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

private def UninitSegments (base : BitVec 64) : List Nat → SepProp
  | [] => emp
  | n :: rest => ptsToUninit base n ∗ UninitSegments (base + BitVec.ofNat 64 n) rest

private def listNatSum : List Nat → Nat
  | [] => 0
  | n :: rest => n + listNatSum rest

private theorem ptsToUninit_eq_segments (base : BitVec 64) (ns : List Nat)
    (hbnd : listNatSum ns ≤ 2 ^ 64 := by decide) :
    ptsToUninit base (listNatSum ns) = UninitSegments base ns := by
  induction ns generalizing base with
  | nil => simp [UninitSegments, listNatSum]
  | cons a rest ih =>
    simp only [UninitSegments, listNatSum] at hbnd ⊢
    rw [AtomSep.ptsToUninit_add (addr := base) (m := a) (n := listNatSum rest) hbnd,
        ih (base + BitVec.ofNat 64 a) (by omega)]

private theorem b14_ret_3554 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    {rb0 rb : MachineRegs} {rem : Nat} {pt vecBs24 tail16 : List (BitVec 8)}
    {Frame Out : SepProp}
    (hmdp : ctx ⊢ CodeAtomLoaded bug14MdpAtom pl)
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (ha : B14MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3328 ≤ rb0.sp.toNat)
    (hvec24 : vecBs24.length = 24) (ht16 : tail16.length = 16)
    (hsp : rb.sp = rb0.sp - 0xd00#64) (hx19 : rb.x19 = a.futPtr)
    (hx20 : rb.x20 = a.pollSretPtr)
    (hw22 : rb.x22.truncate 32 = word32OfBytesLE vecBs24 0)
    (hx23 : rb.x23 = resultOkNeg2Word)
    (hx27 : rb.x27 = (rb0.sp - 0xd00#64) + 0x230#64) (hsimd : SimdV10To15Eq rb0 rb)
    (hwand : (PollReadyVecResultOwn m.Block a.pollSretPtr (some pt) ∗
      ptsToUninit a.futPtr 0x2c0 ∗ ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
      ptsToUninit (a.futPtr + 0x2c1#64) 0x517) ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 0xd00#64
    Reaches onExit (pl.atomAddr bug14MdpAtom.id + 0x3554#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
        ptsToUninit a.futPtr 0x2c0 ∗ ptsToU8 (a.futPtr + 0x2c0#64) .full 0#8 ∗
        ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
        ptsToUninit spF 0x390 ∗
        ptsToU128 (spF + 0x390#64) .full (word128OfBytesLE (vecBs24.drop 4) 0) ∗
        ptsToU32 (spF + 0x3a0#64) .full (word32OfBytesLE (vecBs24.drop 20) 0) ∗
        ptsTo (spF + 0x3a4#64) .full tail16 ∗
        ptsToUninit (spF + 0x3b4#64) 0x8dc ∗
        MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
        (ptsTo (a.pollSretPtr + 8#64) .full vecBs24 -∗
          RustVecU8Own m.Block (a.pollSretPtr + 8#64) .full pt) ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 3328) ∗ Out) := by
  intro spF
  rcases ha.1 with ⟨_, hsret_al, hsret_48, _, _, hfut_bnd, _⟩
  have hsp_bnd : spF.toNat + 0xc90 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  let tail40 := vecBs24 ++ tail16
  have ht40 : tail40.length = 40 := by simp [tail40, hvec24, ht16]
  have ⟨hw0_eq, hw4_eq, hw20_eq⟩ := b14_tail40_words hvec24 ht16
  have ht16_u128 : ptsTo (spF + 0x3a4#64) .full tail16 =
      ptsToU128 (spF + 0x3a4#64) .full (word128OfBytesLE (tail40.drop 24) 0) := by
    have hd24 : tail40.drop 24 = tail16 := by simp [tail40, hvec24]
    dsimp only [ptsToU128]; rw [hd24, leBytes128_word128_exact ht16]
  have hrepack36 := repack_tail36_3558 (spF + 0x390#64) ht40
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrepack36
  rw [hw4_eq, hw20_eq]
  sep_rw [Entails.of_eq ht16_u128, Entails.of_eq hrepack36]
  refine reaches_with_sub bug14MdpAtom b14Win3554Atom 0x3554 0 hmdp hno_ven b14Win3554Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub _ => ?_
  have _ := hsub; have _ := hsret_al; have _ := hsp0
  rw [regs_eq_of_fields rb
    { rb with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr,
              x23 := resultOkNeg2Word, x27 := spF + 0x230#64 }
    (hsp := hsp) (h19 := hx19) (h20 := hx20) (h23 := hx23) (h27 := hx27)]
  dsimp only [spF, MdpSavedRegs]
  rw [← ptsToU128_pair_eq,
      show ((rb0.sp - 0xd00#64) + 0x390#64) + 16#64 = (rb0.sp - 0xd00#64) + 0x3a0#64 by bv_omega]
  sym_steps 17
  sep_rw [forget_ptsTo_len ((rb0.sp - 0xd00#64) + 0x390#64)
            (leBytes128 (word128OfBytesLE (tail40.drop 4) 0)) 16,
          forget_ptsTo_len ((rb0.sp - 0xd00#64) + 0x3a0#64)
            (leBytes128 (word128OfBytesLE (tail40.drop 20) 0)) 16,
          forget_ptsTo_len ((rb0.sp - 0xd00#64) + 0x3b0#64)
            (leBytes32 (word32OfBytesLE (tail40.drop 36) 0)) 4,
          merge_uninit_eq (rb0.sp - 0xd00#64) 0x390 16 0x3a0,
          merge_uninit_eq (rb0.sp - 0xd00#64) 0x3a0 16 0x3b0,
          merge_uninit_eq (rb0.sp - 0xd00#64) 0x3b0 4 0x3b4,
          merge_uninit_eq (rb0.sp - 0xd00#64) 0x3b4 0x8dc 0xc90]
  refine b14_free_mdpStack hf_le (by dsimp only [MdpSavedRegs]; sep_frame; exact Entails.rfl) ?_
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
  have hx30_fin : word64OfBytesLE
      (AtomSep.Pure.readSlice (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) 0 16) 8 = rb0.x30 := by
    rw [readSlice16_leBytes64_pair, word64_leBytes64_pair_8]
  try rw [hx30_fin]
  have hpack_out :
      (ptsToU64 a.pollSretPtr .full resultOkNeg2Word ∗
        ptsToU32 (a.pollSretPtr + 8#64) .full (rb.x22.truncate 32) ∗
        ptsToU128 (a.pollSretPtr + 0xc#64) .full (word128OfBytesLE (tail40.drop 4) 0) ∗
        ptsToU128 (a.pollSretPtr + 0x1c#64) .full (word128OfBytesLE (tail40.drop 20) 0) ∗
        ptsToU32 (a.pollSretPtr + 0x2c#64) .full (word32OfBytesLE (tail40.drop 36) 0) ∗
        (ptsTo (a.pollSretPtr + 8#64) .full vecBs24 -∗
          RustVecU8Own m.Block (a.pollSretPtr + 8#64) .full pt) ∗
        ptsToUninit a.futPtr 0x2c0 ∗ ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
        ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗ Frame) ⊢ Out := by
    have ht40_reasm :
        (ptsToU32 (a.pollSretPtr + 8#64) .full (rb.x22.truncate 32) ∗
          ptsToU128 (a.pollSretPtr + 0xc#64) .full (word128OfBytesLE (tail40.drop 4) 0) ∗
          ptsToU128 (a.pollSretPtr + 0x1c#64) .full (word128OfBytesLE (tail40.drop 20) 0) ∗
          ptsToU32 (a.pollSretPtr + 0x2c#64) .full (word32OfBytesLE (tail40.drop 36) 0)) =
        ptsTo (a.pollSretPtr + 8#64) .full tail40 := by
      rw [hw22, hw0_eq, split_tail40_for_exit (a.pollSretPtr + 8#64) ht40]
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
      (fun r => ⌜CalleeSavedPreserved rb0 r⌝ ∗ regsOwn r ∗ StackBelow rb0.sp (rem + 3328) ∗ Out) rbFin))
  refine pure_sepConj_intro_left hcs ?_
  refine Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_right _ hpack_out))

/-! ## 2. Stage 3a: `FreshBobCloneShape` Clone & `SessionStructureOwn` Assembly (`+0x162c -> +0x1be4`) -/

private theorem b14_unpack_rustVecU8_cap_nonempty (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (bs : List (BitVec 8)) (hne0 : bs.length ≠ 0) :
    RustVecU8Own block p .full bs ⊢
      ∃ₛ (cap : Nat) (buf : BitVec 64),
        ⌜cap < 2 ^ 63 ∧ buf.toNat + bs.length ≤ 2 ^ 64⌝ ∗
        ptsToU64 p .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (p + 8#64) .full buf ∗
        ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        ptsTo buf .full bs ∗
        ((ptsToU64 p .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (p + 8#64) .full buf ∗
          ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
          ptsTo buf .full bs) -∗
          RustVecU8Own block p .full bs) := by
  conv_lhs => unfold RustVecU8Own
  refine sepExists_elim fun cap => sepExists_elim fun buf =>
    pure_sepConj_elim_left fun ⟨hp24, hle, hc63, hne, hbnd⟩ => ?_
  have hcap_ne : cap ≠ 0 := by omega
  simp only [hcap_ne, ↓reduceIte]
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ buf)
  rw [pure_eq_emp ⟨hc63, show buf.toNat + bs.length ≤ 2 ^ 64 by omega⟩, emp_sepConj]
  refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
    ptsToU64 p .full (BitVec.ofNat 64 cap) ∗
    ptsToU64 (p + 8#64) .full buf ∗
    ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
    ptsTo buf .full bs ∗ _) ?_
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepImp_intro (by
      unfold RustVecU8Own
      refine Entails.trans ?_ (sepExists_intro _ cap)
      refine Entails.trans ?_ (sepExists_intro _ buf)
      rw [pure_eq_emp ⟨hp24, hle, hc63, hne, hbnd⟩, emp_sepConj]
      simp only [hcap_ne, ↓reduceIte]; sep_perm)))))

private theorem b14_repack_vec_cap_nonempty (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (cap : Nat) (buf outBuf : BitVec 64) {bs : List (BitVec 8)}
    (hne0 : bs.length ≠ 0) (h63 : bs.length < 2 ^ 63)
    (ho_ne : outBuf ≠ 0#64) (ho_bnd : outBuf.toNat + bs.length ≤ 2 ^ 64) :
    ((ptsToU64 p .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (p + 8#64) .full buf ∗
      ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      ptsTo buf .full bs) ∗
      ((ptsToU64 p .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (p + 8#64) .full buf ∗
        ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        ptsTo buf .full bs) -∗
        RustVecU8Own block p .full bs) ∗
      ptsTo outBuf .full bs ∗ block outBuf bs.length) ⊢
    RustVecU8Own block p .full bs ∗ ClonedVecParts block outBuf bs :=
  Entails.trans (by sep_perm)
    (sepConj_mono
      (sepImp_mp_swap (ptsToU64 p .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (p + 8#64) .full buf ∗
        ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        ptsTo buf .full bs) _)
      (clonedVecParts_nonempty hne0 h63 ho_ne ho_bnd))

set_option maxHeartbeats 1200000 in
/-- Stage 3a head (`+0x162c -> +0x1994`): copies `pko20` to `a.futPtr + 0x298`, sets up stack
closure args & empty `errs` vec, enters `SynOpkPool`, clones `localIdentityPublic`,
`remoteIdentityPublic`, `rootKey`, `senderChain = some sc`, and skips `receiverChains = []`. -/
private theorem b14_stage3a_clone_head_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    (PoolHeap : Nat → Nat → SepProp) {Frame : SepProp} {post : BitVec 64 → SepProp}
    {rb0 r162c : MachineRegs} {rem pa sa : Nat} {dqCt : Dfrac}
    {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))}
    {pko20 : List (BitVec 8)} {sd : ProtoSessionData} {sc : ProtoChainData}
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmc_sym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hmdp : ctx ⊢ CodeAtomLoaded bug14MdpAtom pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hpool : SynOpkPoolFor PoolHeap onExit pl ctx m bug14ChainCloneId)
    (ha : B14MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3328 ≤ rb0.sp.toNat)
    (hrem : 256 + m.mallocStackNeed ≤ rem) (hpko20 : pko20.length = 20)
    (hsc_eq : sd.senderChain = some sc) (hrc_eq : sd.receiverChains = [])
    (h10 : sd.localIdentityPublic.length ≠ 0) (h20 : sd.remoteIdentityPublic.length ≠ 0)
    (h30 : sd.rootKey.length ≠ 0)
    (h1m : sd.localIdentityPublic.length ≤ MAX_MALLOC_REQ)
    (h2m : sd.remoteIdentityPublic.length ≤ MAX_MALLOC_REQ)
    (h3m : sd.rootKey.length ≤ MAX_MALLOC_REQ)
    (hsc_b : ProtoChainCloneBounded sc)
    (hpa : SMALL_POOL_ENTRY_PHYS + mallocPhysCost sd.localIdentityPublic.length +
      mallocPhysCost sd.remoteIdentityPublic.length + mallocPhysCost sd.rootKey.length +
      amortizedProtoChainClonePhys sc ≤ pa)
    (hsa : SMALL_POOL_ENTRY_SLOTS + mallocSlotsCost sd.localIdentityPublic.length +
      mallocSlotsCost sd.remoteIdentityPublic.length + mallocSlotsCost sd.rootKey.length +
      amortizedProtoChainCloneSlots sc ≤ sa)
    (hr_sp : r162c.sp = rb0.sp - 0xd00#64) (hr_19 : r162c.x19 = a.futPtr)
    (hr_20 : r162c.x20 = a.pollSretPtr) (hr_25 : r162c.x25 = a.remoteAddrPtr)
    (hr_29 : r162c.x29 = rb0.sp - 0x60#64) (hsimd : SimdV10To15Eq rb0 r162c)
    (hcont : ∀ (r1994 : MachineRegs) (o1 o2 o3 : BitVec 64) (scBs : List (BitVec 8)),
      r1994.sp = rb0.sp - 0xd00#64 → r1994.x19 = a.futPtr → r1994.x20 = a.pollSretPtr →
      r1994.x27 = (rb0.sp - 0xd00#64) + 0x230#64 → r1994.x28 = 0#64 →
      SimdV10To15Eq rb0 r1994 → scBs.length = 104 →
      let spF := rb0.sp - 0xd00#64
      let paP4 := pa - SMALL_POOL_ENTRY_PHYS - mallocPhysCost sd.localIdentityPublic.length -
        mallocPhysCost sd.remoteIdentityPublic.length - mallocPhysCost sd.rootKey.length -
        amortizedProtoChainClonePhys sc
      let saP4 := sa - SMALL_POOL_ENTRY_SLOTS - mallocSlotsCost sd.localIdentityPublic.length -
        mallocSlotsCost sd.remoteIdentityPublic.length - mallocSlotsCost sd.rootKey.length -
        amortizedProtoChainCloneSlots sc
      Reaches onExit (pl.atomAddr bug14MdpAtom.id + 0x1994#64)
        (ctx ∗ regsOwn r1994 ∗ StackBelow spF rem ∗
          MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
          RustVecVecU8Own m.Block (a.futPtr + 0xe0#64) .full [] ∗
          RustVecU8Own m.Block (a.futPtr + 0xf8#64) .full sd.localIdentityPublic ∗
          RustVecU8Own m.Block (a.futPtr + 0x110#64) .full sd.remoteIdentityPublic ∗
          RustVecU8Own m.Block (a.futPtr + 0x128#64) .full sd.rootKey ∗
          VecProtoChainOwn m.Block (a.futPtr + 0x140#64) .full [] ∗
          RustVecU8Own m.Block (a.futPtr + 0x158#64) .full sd.aliceBaseKey ∗
          RustVecU8Own m.Block (a.futPtr + 0x170#64) .full sd.pqRatchetState ∗
          ProtoChainOwn m.Block (a.futPtr + 0x188#64) .full sc ∗
          OptPendingPreKeyOwn m.Block (a.futPtr + 0x1f0#64) .full sd.pendingPreKey ∗
          OptPendingKyberOwn m.Block (a.futPtr + 0x220#64) .full sd.pendingKyberPreKey ∗
          ptsToU32 (a.futPtr + 0x240#64) .full sd.sessionVersion ∗
          ptsToU32 (a.futPtr + 0x244#64) .full sd.previousCounter ∗
          ptsToU32 (a.futPtr + 0x248#64) .full sd.remoteRegistrationId ∗
          ptsToU32 (a.futPtr + 0x24c#64) .full sd.localRegistrationId ∗
          ptsTo (a.futPtr + 0x258#64) .full pko20 ∗
          ptsTo (a.futPtr + 0x298#64) .full pko20 ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          ClonedVecParts m.Block o1 sd.localIdentityPublic ∗
          ClonedVecParts m.Block o2 sd.remoteIdentityPublic ∗
          ClonedVecParts m.Block o3 sd.rootKey ∗
          ((ptsToU64 (spF + 0xb40#64) .full (word64OfBytesLE scBs 0) ∗
            Words96At (spF + 0xb48#64) (scBs.drop 8)) -∗
            ProtoChainOwn m.Block (spF + 0xb40#64) .full sc) ∗
          ptsToUninit spF 0x38 ∗
          ptsToU64 (spF + 0x38#64) .full (a.futPtr + 0xf8#64) ∗
          ptsToUninit (spF + 0x40#64) 8 ∗
          ptsToU64 (spF + 0x48#64) .full (word64OfBytesLE scBs 0) ∗
          ptsToU64 (spF + 0x50#64) .full o3 ∗
          ptsToUninit (spF + 0x58#64) 4 ∗
          ptsToU32 (spF + 0x5c#64) .full sd.previousCounter ∗
          ptsToU64 (spF + 0x60#64) .full (BitVec.ofNat 64 sd.rootKey.length) ∗
          ptsToU64 (spF + 0x68#64) .full o1 ∗
          ptsToU64 (spF + 0x70#64) .full a.remoteAddrPtr ∗
          ptsToU64 (spF + 0x78#64) .full (a.futPtr + 0xe0#64) ∗
          ptsToU64 (spF + 0x80#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
          ptsToUninit (spF + 0x88#64) 0x10 ∗
          ptsToU64 (spF + 0x98#64) .full a.localAddrPtr ∗
          ptsToU64 (spF + 0xa0#64) .full o2 ∗
          ptsToUninit (spF + 0xa8#64) 0x10 ∗
          ptsToU64 (spF + 0xb8#64) .full a.ctPtr ∗
          ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
          ptsToU64 (spF + 0xc8#64) .full (a.ctPtr + 0xc8#64) ∗
          ptsToU32 (spF + 0xd0#64) .full (pm.message.messageVersion.zeroExtend 32) ∗
          ptsToUninit (spF + 0xd4#64) 4 ∗
          ptsToU64 (spF + 0xd8#64) .full (BitVec.ofNat 64 sd.remoteIdentityPublic.length) ∗
          ptsToU32 (spF + 0xe0#64) .full sd.sessionVersion ∗
          ptsToUninit (spF + 0xe4#64) 0x2dc ∗
          ptsToU64 (spF + 0x3c0#64) .full a.remoteAddrPtr ∗
          ptsToUninit (spF + 0x3c8#64) 4 ∗
          ptsToU8 (spF + 0x3cc#64) .full 3#8 ∗
          ptsToUninit (spF + 0x3cd#64) 3 ∗
          ptsToU64 (spF + 0x3d0#64) .full (spF + 0x3cc#64) ∗
          ptsToU64 (spF + 0x3d8#64) .full a.ctPtr ∗
          ptsToU64 (spF + 0x3e0#64) .full (spF + 0x3c0#64) ∗
          ptsToU64 (spF + 0x3e8#64) .full 0#64 ∗
          ptsToU64 (spF + 0x3f0#64) .full 8#64 ∗
          ptsToU64 (spF + 0x3f8#64) .full 0#64 ∗
          ptsToUninit (spF + 0x400#64) 0x550 ∗
          ptsTo (spF + 0x950#64) .full
            (leBytes128 (word128OfBytesLE (scBs.drop 8) 0) ++
              leBytes128 (word128OfBytesLE ((scBs.drop 8).drop 16) 0)) ∗
          ptsTo (spF + 0x970#64) .full
            (leBytes128 (word128OfBytesLE ((scBs.drop 8).drop 32) 0) ++
              leBytes128 (word128OfBytesLE ((scBs.drop 8).drop 48) 0)) ∗
          ptsTo (spF + 0x990#64) .full
            (leBytes128 (word128OfBytesLE ((scBs.drop 8).drop 64) 0) ++
              leBytes128 (word128OfBytesLE ((scBs.drop 8).drop 80) 0)) ∗
          ptsToUninit (spF + 0x9b0#64) 0x2e0 ∗
          PoolHeap paP4 saP4 ∗ Frame) post) :
    let spF := rb0.sp - 0xd00#64
    Reaches onExit (pl.atomAddr bug14MdpAtom.id + 0x162c#64)
      (ctx ∗ regsOwn r162c ∗ StackBelow spF rem ∗
        MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd) ∗
        ptsTo (a.futPtr + 0x258#64) .full pko20 ∗
        ptsToUninit (a.futPtr + 0x298#64) 20 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        ptsToUninit spF 0xc0 ∗
        ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
        ptsToU64 (spF + 0xc8#64) .full (a.ctPtr + 0xc8#64) ∗
        ptsToUninit (spF + 0xd0#64) 0xbc0 ∗ m.Heap pa sa ∗ Frame) post := by
  intro spF
  have hlt63 := max_malloc_req_lt_pow63
  have h1_63 : sd.localIdentityPublic.length < 2 ^ 63 := lt_of_le_of_lt h1m hlt63
  have h2_63 : sd.remoteIdentityPublic.length < 2 ^ 63 := lt_of_le_of_lt h2m hlt63
  have h3_63 : sd.rootKey.length < 2 ^ 63 := lt_of_le_of_lt h3m hlt63
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hsp_lt : spF.toNat + 0xc90 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hfut_bnd : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.1.2.2.2.2.2.1
  have hmem_ok : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs) :=
    fun dq bs => memcpy_uninit_of_code dq bs hmc_sym hmc_code
  -- Enter `SynOpkPool` and unpack `SessionRecordRawOwn [] (some sd)`
  have hpa_en : pa = (pa - SMALL_POOL_ENTRY_PHYS) + SMALL_POOL_ENTRY_PHYS := by omega
  have hsa_en : sa = (sa - SMALL_POOL_ENTRY_SLOTS) + SMALL_POOL_ENTRY_SLOTS := by omega
  refine reaches_apply_sub (hpool.enter (pa - SMALL_POOL_ENTRY_PHYS) (sa - SMALL_POOL_ENTRY_SLOTS))
    (by rw [← hpa_en, ← hsa_en]; sep_frame; exact Entails.rfl) ?_
  dsimp only [SessionRecordRawOwn, OptSessionStructureOwn, SessionStructureOwn]
  sym_open_inv as ⟨_, _⟩
  rw [hsc_eq, hrc_eq]; dsimp only [OptProtoChainOwn]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [b14_unpack_rustVecU8_cap_nonempty m.Block (a.futPtr + 0xf8#64) sd.localIdentityPublic h10]
  sym_open_inv as ⟨c1, b1, hc1_63, hbnd1⟩
  sep_rw [unpack_rustVecU8_nonempty m.Block (a.futPtr + 0x110#64) sd.remoteIdentityPublic h20]
  sym_open_inv as ⟨b2, hbnd2⟩
  sep_rw [unpack_rustVecU8_nonempty m.Block (a.futPtr + 0x128#64) sd.rootKey h30]
  sym_open_inv as ⟨b3, hbnd3⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  -- Unpack `VecProtoChainOwn []` at `a.futPtr + 0x140` (reads `len = 0` at `a.futPtr + 0x150`)
  dsimp only [VecProtoChainOwn, List.length_nil]
  sym_open_inv as ⟨rcCap, rcBuf, _, _, hrcCap63, hrcMul, hrcNe, hrcAl, hrcBnd⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  -- Peek `pm.message.messageVersion` (`a.ctPtr + 0x70`) and `sc.cap` (`a.futPtr + 0x188`)
  refine reaches_apply_sub (pksm_peek_msgVer m.Block a.ctPtr dqCt pm innerAddrs)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (protoChain_peek_cap m.Block (a.futPtr + 0x188#64) sc)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨scCap, hscCap63⟩
  -- Split `pko20`, `MdpArgsBlock`, and uninit stack slots for `b14Win156cAtom@0xc0` + `b14Win1820Atom@0`
  have hpko_sp := b14_split_pko20_16_4 (a.futPtr + 0x258#64) hpko20
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpko_sp
  sep_rw [Entails.of_eq hpko_sp]
  have hp70 := ptsToU64_pair_eq (a.futPtr + 0x70#64) a.ctPtr a.remoteAddrPtr
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp70
  dsimp only [MdpArgsBlock]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [Entails.of_eq hp70]
  have h298_sp := ptsToUninit_eq_segments (a.futPtr + 0x298#64) [16, 4]
  have hsp0_sp := ptsToUninit_eq_segments spF
    [0x38, 8, 8, 8, 8, 4, 4, 8, 8, 16, 8, 0x10, 8, 8, 0x10, 8]
  have hspd0_sp := ptsToUninit_eq_segments (spF + 0xd0#64)
    [4, 4, 8, 4, 0x2dc, 8, 4, 1, 3, 8, 8, 8, 8, 8, 8, 104, 0x4e8, 32, 32, 32, 0x2e0]
  dsimp only [UninitSegments, listNatSum] at h298_sp hsp0_sp hspd0_sp
  simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd, sepConj_emp] at h298_sp hsp0_sp hspd0_sp
  sep_rw [Entails.of_eq h298_sp, Entails.of_eq hsp0_sp, Entails.of_eq hspd0_sp]
  -- 1. `b14Win156cAtom@0xc0` (`+0x162c -> +0x1820`): copy `pko20`, stage args, clone `localIdentityPublic`
  refine reaches_with_sub bug14MdpAtom b14Win156cAtom 0x156c 0xc0 hmdp hno_ven b14Win156cAtom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub162c hven162c => ?_
  have _ := hsub162c
  have _ := hven162c b14Win156cAtom.id 0x154; have _ := hven162c b14Win156cAtom.id 0x160
  have _ := hven162c b14Win156cAtom.id 0x178
  rw [regs_eq_of_fields r162c
    { r162c with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr,
                 x25 := a.remoteAddrPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hr_sp) (h19 := hr_19) (h20 := hr_20) (h25 := hr_25) (h29 := hr_29)]
  sym_steps 31; sym_branch hcmn1
  · exact False.elim (Bool.eq_false_iff.mp (ofNat64_add_one_ne_zero hc1_63) hcmn1)
  sym_steps 3; sym_branch hcbz1
  · exact False.elim (h10 ((ofNat64_eq_zero_iff (by omega)).mp hcbz1))
  sym_steps 1
  sym_call (liftSubSymOk bug14MdpAtom.id b14Win156cAtom 0x156c
    (rust_no_alloc_shim_in_runtime_ctx hplR hrt))
  have hcs_s1 := ‹CalleeSavedPreserved _ _›
  sym_steps 2
  let paP0 := pa - SMALL_POOL_ENTRY_PHYS
  let saP0 := sa - SMALL_POOL_ENTRY_SLOTS
  obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (n := sd.localIdentityPublic.length) (pa := paP0)
    (sa := saP0) (by omega) h1m (by omega) (by omega)
  sym_call (liftSubSymOk bug14MdpAtom.id b14Win156cAtom 0x156c (hpool.alloc_std_ok paP0 saP0))
  have hcs_a1 := ‹CalleeSavedPreserved _ _›
  sym_bind_regs rA1; let o1 := rA1.x0
  rw [ofNat64_toNat (by omega)]
  refine reaches_strip_alloc_pure (o := o1) (n := sd.localIdentityPublic.length)
    (by sep_frame; exact Entails.rfl) fun ho1_ne _ ho1_bnd => ?_
  sym_steps 1; sym_branch hcbz_o1
  · exact False.elim (ho1_ne (by simpa using hcbz_o1))
  sym_steps 3
  obtain ⟨_, _, _⟩ := memcpy_u8_pure (n := sd.localIdentityPublic.length) (dst := o1) (src := b1)
    h1m ho1_bnd hbnd1
  sym_call (liftSubSymOk bug14MdpAtom.id b14Win156cAtom 0x156c (hmem_ok .full sd.localIdentityPublic))
  have hcs_m1 := ‹CalleeSavedPreserved _ _›
  sym_steps 2; sym_bind_regs r1820
  have hsimd_1820 : SimdV10To15Eq rb0 r1820 :=
    b14_simd_after_call (b14_simd_after_call (b14_simd_after_call hsimd hcs_s1) hcs_a1) hcs_m1
  b14_exit3_to ctx 0x1820#64
  -- 2. `b14Win1820Atom@0..0x174` (`+0x1820 -> +0x1994`): clone `remoteId`, `rootKey`, `senderChain`
  let paP1 := paP0 - mallocPhysCost sd.localIdentityPublic.length
  let saP1 := saP0 - mallocSlotsCost sd.localIdentityPublic.length
  let paP2 := paP1 - mallocPhysCost sd.remoteIdentityPublic.length
  let saP2 := saP1 - mallocSlotsCost sd.remoteIdentityPublic.length
  let paP3 := paP2 - mallocPhysCost sd.rootKey.length
  let saP3 := saP2 - mallocSlotsCost sd.rootKey.length
  refine reaches_with_sub bug14MdpAtom b14Win1820Atom 0x1820 0 hmdp hno_ven b14Win1820Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub1820 hven1820 => ?_
  have _ := hsub1820
  have _ := hven1820 b14Win1820Atom.id 0xc; have _ := hven1820 b14Win1820Atom.id 0x18
  have _ := hven1820 b14Win1820Atom.id 0x2c; have _ := hven1820 b14Win1820Atom.id 0x4c
  have _ := hven1820 b14Win1820Atom.id 0x58; have _ := hven1820 b14Win1820Atom.id 0x6c
  have _ := hven1820 b14Win1820Atom.id 0xa0
  -- 2a. `remoteIdentityPublic`
  sym_steps 1; sym_branch hcbz2
  · exact False.elim (h20 ((ofNat64_eq_zero_iff (by omega)).mp hcbz2))
  sym_steps 1
  sym_call (liftSubSymOk bug14MdpAtom.id b14Win1820Atom 0x1820
    (rust_no_alloc_shim_in_runtime_ctx hplR hrt))
  have hcs_s2 := ‹CalleeSavedPreserved _ _›
  sym_steps 2
  obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (n := sd.remoteIdentityPublic.length) (pa := paP1)
    (sa := saP1) (by omega) h2m (by omega) (by omega)
  sym_call (liftSubSymOk bug14MdpAtom.id b14Win1820Atom 0x1820 (hpool.alloc_std_ok paP1 saP1))
  have hcs_a2 := ‹CalleeSavedPreserved _ _›
  sym_bind_regs rA2; let o2 := rA2.x0
  rw [ofNat64_toNat (by omega)]
  refine reaches_strip_alloc_pure (o := o2) (n := sd.remoteIdentityPublic.length)
    (by sep_frame; exact Entails.rfl) fun ho2_ne _ ho2_bnd => ?_
  sym_branch hcbz_o2
  · exact False.elim (ho2_ne (by simpa using hcbz_o2))
  sym_steps 3
  obtain ⟨_, _, _⟩ := memcpy_u8_pure (n := sd.remoteIdentityPublic.length) (dst := o2) (src := b2)
    h2m ho2_bnd hbnd2
  sym_call (liftSubSymOk bug14MdpAtom.id b14Win1820Atom 0x1820 (hmem_ok .full sd.remoteIdentityPublic))
  have hcs_m2 := ‹CalleeSavedPreserved _ _›
  -- 2b. `rootKey`
  sym_steps 3; sym_branch hcbz3
  · exact False.elim (h30 ((ofNat64_eq_zero_iff (by omega)).mp hcbz3))
  sym_steps 1
  sym_call (liftSubSymOk bug14MdpAtom.id b14Win1820Atom 0x1820
    (rust_no_alloc_shim_in_runtime_ctx hplR hrt))
  have hcs_s3 := ‹CalleeSavedPreserved _ _›
  sym_steps 2
  obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (n := sd.rootKey.length) (pa := paP2)
    (sa := saP2) (by omega) h3m (by omega) (by omega)
  sym_call (liftSubSymOk bug14MdpAtom.id b14Win1820Atom 0x1820 (hpool.alloc_std_ok paP2 saP2))
  have hcs_a3 := ‹CalleeSavedPreserved _ _›
  sym_bind_regs rA3; let o3 := rA3.x0
  rw [ofNat64_toNat (by omega)]
  refine reaches_strip_alloc_pure (o := o3) (n := sd.rootKey.length)
    (by sep_frame; exact Entails.rfl) fun ho3_ne _ ho3_bnd => ?_
  sym_branch hcbz_o3
  · exact False.elim (ho3_ne (by simpa using hcbz_o3))
  sym_steps 3
  obtain ⟨_, _, _⟩ := memcpy_u8_pure (n := sd.rootKey.length) (dst := o3) (src := b3)
    h3m ho3_bnd hbnd3
  sym_call (liftSubSymOk bug14MdpAtom.id b14Win1820Atom 0x1820 (hmem_ok .full sd.rootKey))
  have hcs_m3 := ‹CalleeSavedPreserved _ _›
  -- 2c. `senderChain = some sc` (`Chain::clone`)
  sym_steps 7; sym_branch hcmn_sc
  · exact False.elim (Bool.eq_false_iff.mp (ofNat64_add_one_ne_zero hscCap63) hcmn_sc)
  refine reaches_apply_sub
    (sepImp_mp_swap (ptsToU64 (a.futPtr + 0x188#64) .full (BitVec.ofNat 64 scCap))
      (ProtoChainOwn m.Block (a.futPtr + 0x188#64) .full sc))
    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  sym_steps 2
  have hsc_al : (spF + 0x400#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have hsc_104 : (spF + 0x400#64).toNat + 104 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hsc_st : 208 + m.mallocStackNeed ≤ rem := by omega
  have hsc_p : amortizedProtoChainClonePhys sc ≤ paP3 := by omega
  have hsc_s : amortizedProtoChainCloneSlots sc ≤ saP3 := by omega
  sym_call (liftSubAtomOk bug14MdpAtom.id b14Win1820Atom 0x1820
    (hpool.chain_clone_ok m.Block (spF + 0x400#64) (a.futPtr + 0x188#64) .full sc paP3 saP3))
  have hcs_sc := ‹CalleeSavedPreserved _ _›
  -- Relocate cloned `sc` from `spF + 0x400` to `spF + 0xb40`
  refine reaches_apply_sub (reloc_protoChain m.Block .full sc (spF + 0x400#64) (spF + 0xb40#64)
    (by dsimp only [spF]; bv_omega)) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨scBs, hscBs⟩
  have hsc_104_sp : ptsTo (spF + 0x400#64) .full scBs =
      (ptsToU64 (spF + 0x400#64) .full (word64OfBytesLE scBs 0) ∗
        Words96At (spF + 0x408#64) (scBs.drop 8)) := by
    rw [split_ptsTo_word64 (spF + 0x400#64) (n := 96) hscBs,
        show (spF + 0x400#64) + 8#64 = spF + 0x408#64 by bv_omega,
        ptsTo_eq_words96 (spF + 0x408#64) (by simp [hscBs])]
  have hsc_104_wand :
      (ptsTo (spF + 0xb40#64) .full scBs -∗ ProtoChainOwn m.Block (spF + 0xb40#64) .full sc) ⊢
      ((ptsToU64 (spF + 0xb40#64) .full (word64OfBytesLE scBs 0) ∗
        Words96At (spF + 0xb48#64) (scBs.drop 8)) -∗
        ProtoChainOwn m.Block (spF + 0xb40#64) .full sc) := by
    have heq : ptsTo (spF + 0xb40#64) .full scBs =
        (ptsToU64 (spF + 0xb40#64) .full (word64OfBytesLE scBs 0) ∗
          Words96At (spF + 0xb48#64) (scBs.drop 8)) := by
      rw [split_ptsTo_word64 (spF + 0xb40#64) (n := 96) hscBs,
          show (spF + 0xb40#64) + 8#64 = spF + 0xb48#64 by bv_omega,
          ptsTo_eq_words96 (spF + 0xb48#64) (by simp [hscBs])]
    rw [heq]; exact Entails.rfl
  sep_rw [Entails.of_eq hsc_104_sp, hsc_104_wand]
  dsimp only [Words96At]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  -- Copy `sc` to `spF + 0x48` & `spF + 0x950..0x9b0`, skip `receiverChains = []`, land at `+0x1994`
  sym_steps 15; sym_bind_regs r1994
  have hsimd_1994 : SimdV10To15Eq rb0 r1994 :=
    b14_simd_after_call (b14_simd_after_call (b14_simd_after_call (b14_simd_after_call
      (b14_simd_after_call (b14_simd_after_call (b14_simd_after_call hsimd_1820 hcs_s2) hcs_a2)
        hcs_m2) hcs_s3) hcs_a3) hcs_m3) hcs_sc
  b14_exit3_to ctx 0x1994#64
  -- Repack `pko20`, `MdpArgsBlock`, `PreKeySignalMessageOwn`, `VecProtoChainOwn []`, 3 vecs
  have hpko_dst := (b14_split_pko20_16_4 (a.futPtr + 0x298#64) hpko20).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpko_dst
  sep_rw [Entails.of_eq hpko_sp.symm, Entails.of_eq hpko_dst, Entails.of_eq hp70.symm]
  refine reaches_apply_sub
    (sepImp_mp_swap (ptsToU8 (a.ctPtr + 0x70#64) dqCt pm.message.messageVersion)
      (PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs))
    (by dsimp only [ptsToU8]; sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub
    (b14_repack_vec_cap_nonempty m.Block (a.futPtr + 0xf8#64) c1 b1 o1 h10 h1_63 ho1_ne ho1_bnd)
    (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub
    (repack_vec_nonempty m.Block (a.futPtr + 0x110#64) b2 o2 h20 h2_63 ho2_ne ho2_bnd)
    (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub
    (repack_vec_nonempty m.Block (a.futPtr + 0x128#64) b3 o3 h30 h3_63 ho3_ne ho3_bnd)
    (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  have hrepack_rc :
      (ptsToU64 (a.futPtr + 0x140#64) .full (BitVec.ofNat 64 rcCap) ∗
        ptsToU64 (a.futPtr + 0x148#64) .full rcBuf ∗
        ptsToU64 (a.futPtr + 0x150#64) .full 0#64 ∗
        if rcCap = 0 then emp else
          LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoChainSliceOwn m.Block rcBuf .full [] ∗
          if True then ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * 0)) (104 * (rcCap - 0)) ∗
            m.Block rcBuf (104 * rcCap) else emp) ⊢
      VecProtoChainOwn m.Block (a.futPtr + 0x140#64) .full [] := by
    dsimp only [VecProtoChainOwn, List.length_nil]
    refine Entails.trans ?_ (sepExists_intro _ rcCap)
    refine Entails.trans ?_ (sepExists_intro _ rcBuf)
    rw [pure_eq_emp ⟨by bv_omega, Nat.zero_le _, hrcCap63, hrcMul, hrcNe, hrcAl, hrcBnd⟩,
      emp_sepConj]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  refine reaches_apply_sub hrepack_rc (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  -- Forget dead `spF + 0x400..0x468` (104 B) and merge into `spF + 0x400..0x950` (`0x550`)
  refine reaches_forget_u64 (spF + 0x400#64) _
    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x408#64) 16 rfl (by dsimp only [ptsToU128]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x418#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x428#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x438#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x448#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x458#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  have hf24 : a.futPtr + 248#64 - 24#64 = a.futPtr + 0xe0#64 := by bv_omega
  have h70_sp := (ptsToU64_pair_eq (spF + 0x70#64) a.remoteAddrPtr (a.futPtr + 0xe0#64)).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h70_sp
  rw [hf24]
  sep_rw [Entails.of_eq h70_sp,
    uninit_merge_off spF 0x400 8 16 0x408 24,
    uninit_merge_off spF 0x400 24 16 0x418 40,
    uninit_merge_off spF 0x400 40 16 0x428 56,
    uninit_merge_off spF 0x400 56 16 0x438 72,
    uninit_merge_off spF 0x400 72 16 0x448 88,
    uninit_merge_off spF 0x400 88 16 0x458 104,
    uninit_merge_off spF 0x400 104 0x4e8 0x468 0x550]
  have h8z : BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = 8#64 := rfl
  have h3t : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 3#64)) = 3#8 := rfl
  exact Reaches.mono_pre
    (by dsimp only [MdpArgsBlock, Words96At, spF, paP3, saP3, paP2, saP2, paP1, saP1, paP0, saP0,
          ptsToU128, ptsToU64, ptsToU32, ptsToU8]
        rw [h8z, h3t]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        sep_perm)
    (hcont r1994 o1 o2 o3 scBs rfl rfl rfl rfl rfl hsimd_1994 hscBs)

set_option maxHeartbeats 1400000 in
/-- Stage 3a tail (`+0x1994 -> +0x1be4`): skips `ppk = none` & `pkp = none`, clones `aliceBaseKey`
& `pqRatchetState`, assembles `SessionStructureOwn` at `spF + 0xab0`, passes the version check,
exits `SynOpkPool`, and lands at `+0x1be4`. -/
private theorem b14_stage3a_clone_tail_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    (PoolHeap : Nat → Nat → SepProp) {Frame : SepProp} {post : BitVec 64 → SepProp}
    {rb0 r1994 : MachineRegs} {rem paP4 saP4 : Nat} {o1 o2 o3 : BitVec 64}
    {scBs : List (BitVec 8)} {pm : PreKeySignalMessage} {sd : ProtoSessionData}
    {sc : ProtoChainData}
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmc_sym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hmdp : ctx ⊢ CodeAtomLoaded bug14MdpAtom pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hpool : SynOpkPoolFor PoolHeap onExit pl ctx m bug14ChainCloneId)
    (_ha : B14MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3328 ≤ rb0.sp.toNat)
    (hrem : 256 + m.mallocStackNeed ≤ rem)
    (hsc_eq : sd.senderChain = some sc) (hrc_eq : sd.receiverChains = [])
    (hppk_eq : sd.pendingPreKey = none) (hpkp_eq : sd.pendingKyberPreKey = none)
    (h50 : sd.aliceBaseKey.length ≠ 0) (h60 : sd.pqRatchetState.length ≠ 0)
    (h5m : sd.aliceBaseKey.length ≤ MAX_MALLOC_REQ)
    (h6m : sd.pqRatchetState.length ≤ MAX_MALLOC_REQ)
    (hver_eq : (if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion) =
      pm.message.messageVersion.zeroExtend 32)
    (hpa : mallocPhysCost sd.aliceBaseKey.length + mallocPhysCost sd.pqRatchetState.length ≤ paP4)
    (hsa : mallocSlotsCost sd.aliceBaseKey.length + mallocSlotsCost sd.pqRatchetState.length ≤ saP4)
    (hr_sp : r1994.sp = rb0.sp - 0xd00#64) (hr_19 : r1994.x19 = a.futPtr)
    (hr_20 : r1994.x20 = a.pollSretPtr) (hr_27 : r1994.x27 = (rb0.sp - 0xd00#64) + 0x230#64)
    (hr_28 : r1994.x28 = 0#64) (hsimd : SimdV10To15Eq rb0 r1994)
    (hcont : ∀ r1be4 : MachineRegs,
      r1be4.sp = rb0.sp - 0xd00#64 → r1be4.x19 = a.futPtr → r1be4.x20 = a.pollSretPtr →
      r1be4.x27 = (rb0.sp - 0xd00#64) + 0x230#64 → SimdV10To15Eq rb0 r1be4 →
      let spF := rb0.sp - 0xd00#64
      let pa6 := paP4 - mallocPhysCost sd.aliceBaseKey.length - mallocPhysCost sd.pqRatchetState.length
      let sa6 := saP4 - mallocSlotsCost sd.aliceBaseKey.length - mallocSlotsCost sd.pqRatchetState.length
      Reaches onExit (pl.atomAddr bug14MdpAtom.id + 0x1be4#64)
        (ctx ∗ regsOwn r1be4 ∗ StackBelow spF rem ∗
          RustVecU8Own m.Block (a.futPtr + 0x158#64) .full sd.aliceBaseKey ∗
          RustVecU8Own m.Block (a.futPtr + 0x170#64) .full sd.pqRatchetState ∗
          OptPendingPreKeyOwn m.Block (a.futPtr + 0x1f0#64) .full none ∗
          OptPendingKyberOwn m.Block (a.futPtr + 0x220#64) .full none ∗
          ptsToU32 (a.futPtr + 0x248#64) .full sd.remoteRegistrationId ∗
          ptsToU32 (a.futPtr + 0x24c#64) .full sd.localRegistrationId ∗
          ptsToUninit spF 0x70 ∗
          ptsToU64 (spF + 0x70#64) .full a.remoteAddrPtr ∗
          ptsToU64 (spF + 0x78#64) .full (a.futPtr + 0xe0#64) ∗
          ptsToUninit (spF + 0x80#64) 0x18 ∗
          ptsToU64 (spF + 0x98#64) .full a.localAddrPtr ∗
          ptsToUninit (spF + 0xa0#64) 0x18 ∗
          ptsToU64 (spF + 0xb8#64) .full a.ctPtr ∗
          ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
          ptsToU64 (spF + 0xc8#64) .full (a.ctPtr + 0xc8#64) ∗
          ptsToUninit (spF + 0xd0#64) 0x2f0 ∗
          ptsToU64 (spF + 0x3c0#64) .full a.remoteAddrPtr ∗
          ptsToUninit (spF + 0x3c8#64) 4 ∗
          ptsToU8 (spF + 0x3cc#64) .full 3#8 ∗
          ptsToUninit (spF + 0x3cd#64) 3 ∗
          ptsToU64 (spF + 0x3d0#64) .full (spF + 0x3cc#64) ∗
          ptsToU64 (spF + 0x3d8#64) .full a.ctPtr ∗
          ptsToU64 (spF + 0x3e0#64) .full (spF + 0x3c0#64) ∗
          ptsToU64 (spF + 0x3e8#64) .full 0#64 ∗
          ptsToU64 (spF + 0x3f0#64) .full 8#64 ∗
          ptsToU64 (spF + 0x3f8#64) .full 0#64 ∗
          ptsToUninit (spF + 0x400#64) 0x6b0 ∗
          SessionStructureOwn m.Block (spF + 0xab0#64) .full sd ∗
          ptsToUninit (spF + 0xc08#64) 0x88 ∗
          m.Heap pa6 sa6 ∗ Frame) post) :
    let spF := rb0.sp - 0xd00#64
    Reaches onExit (pl.atomAddr bug14MdpAtom.id + 0x1994#64)
      (ctx ∗ regsOwn r1994 ∗ StackBelow spF rem ∗
        RustVecU8Own m.Block (a.futPtr + 0x158#64) .full sd.aliceBaseKey ∗
        RustVecU8Own m.Block (a.futPtr + 0x170#64) .full sd.pqRatchetState ∗
        OptPendingPreKeyOwn m.Block (a.futPtr + 0x1f0#64) .full none ∗
        OptPendingKyberOwn m.Block (a.futPtr + 0x220#64) .full none ∗
        ptsToU32 (a.futPtr + 0x248#64) .full sd.remoteRegistrationId ∗
        ptsToU32 (a.futPtr + 0x24c#64) .full sd.localRegistrationId ∗
        ClonedVecParts m.Block o1 sd.localIdentityPublic ∗
        ClonedVecParts m.Block o2 sd.remoteIdentityPublic ∗
        ClonedVecParts m.Block o3 sd.rootKey ∗
        ((ptsToU64 (spF + 0xb40#64) .full (word64OfBytesLE scBs 0) ∗
          Words96At (spF + 0xb48#64) (scBs.drop 8)) -∗
          ProtoChainOwn m.Block (spF + 0xb40#64) .full sc) ∗
        ptsToUninit spF 0x38 ∗
        ptsToU64 (spF + 0x38#64) .full (a.futPtr + 0xf8#64) ∗
        ptsToUninit (spF + 0x40#64) 8 ∗
        ptsToU64 (spF + 0x48#64) .full (word64OfBytesLE scBs 0) ∗
        ptsToU64 (spF + 0x50#64) .full o3 ∗
        ptsToUninit (spF + 0x58#64) 4 ∗
        ptsToU32 (spF + 0x5c#64) .full sd.previousCounter ∗
        ptsToU64 (spF + 0x60#64) .full (BitVec.ofNat 64 sd.rootKey.length) ∗
        ptsToU64 (spF + 0x68#64) .full o1 ∗
        ptsToU64 (spF + 0x70#64) .full a.remoteAddrPtr ∗
        ptsToU64 (spF + 0x78#64) .full (a.futPtr + 0xe0#64) ∗
        ptsToU64 (spF + 0x80#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
        ptsToUninit (spF + 0x88#64) 0x10 ∗
        ptsToU64 (spF + 0x98#64) .full a.localAddrPtr ∗
        ptsToU64 (spF + 0xa0#64) .full o2 ∗
        ptsToUninit (spF + 0xa8#64) 0x10 ∗
        ptsToU64 (spF + 0xb8#64) .full a.ctPtr ∗
        ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
        ptsToU64 (spF + 0xc8#64) .full (a.ctPtr + 0xc8#64) ∗
        ptsToU32 (spF + 0xd0#64) .full (pm.message.messageVersion.zeroExtend 32) ∗
        ptsToUninit (spF + 0xd4#64) 4 ∗
        ptsToU64 (spF + 0xd8#64) .full (BitVec.ofNat 64 sd.remoteIdentityPublic.length) ∗
        ptsToU32 (spF + 0xe0#64) .full sd.sessionVersion ∗
        ptsToUninit (spF + 0xe4#64) 0x2dc ∗
        ptsToU64 (spF + 0x3c0#64) .full a.remoteAddrPtr ∗
        ptsToUninit (spF + 0x3c8#64) 4 ∗
        ptsToU8 (spF + 0x3cc#64) .full 3#8 ∗
        ptsToUninit (spF + 0x3cd#64) 3 ∗
        ptsToU64 (spF + 0x3d0#64) .full (spF + 0x3cc#64) ∗
        ptsToU64 (spF + 0x3d8#64) .full a.ctPtr ∗
        ptsToU64 (spF + 0x3e0#64) .full (spF + 0x3c0#64) ∗
        ptsToU64 (spF + 0x3e8#64) .full 0#64 ∗
        ptsToU64 (spF + 0x3f0#64) .full 8#64 ∗
        ptsToU64 (spF + 0x3f8#64) .full 0#64 ∗
        ptsToUninit (spF + 0x400#64) 0x550 ∗
        ptsTo (spF + 0x950#64) .full
          (leBytes128 (word128OfBytesLE (scBs.drop 8) 0) ++
            leBytes128 (word128OfBytesLE ((scBs.drop 8).drop 16) 0)) ∗
        ptsTo (spF + 0x970#64) .full
          (leBytes128 (word128OfBytesLE ((scBs.drop 8).drop 32) 0) ++
            leBytes128 (word128OfBytesLE ((scBs.drop 8).drop 48) 0)) ∗
        ptsTo (spF + 0x990#64) .full
          (leBytes128 (word128OfBytesLE ((scBs.drop 8).drop 64) 0) ++
            leBytes128 (word128OfBytesLE ((scBs.drop 8).drop 80) 0)) ∗
        ptsToUninit (spF + 0x9b0#64) 0x2e0 ∗
        PoolHeap paP4 saP4 ∗ Frame) post := by
  intro spF
  have hlt63 := max_malloc_req_lt_pow63
  have h5_63 : sd.aliceBaseKey.length < 2 ^ 63 := lt_of_le_of_lt h5m hlt63
  have h6_63 : sd.pqRatchetState.length < 2 ^ 63 := lt_of_le_of_lt h6m hlt63
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hsp_lt : spF.toNat + 0xc90 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hmem_ok : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs) :=
    fun dq bs => memcpy_uninit_of_code dq bs hmc_sym hmc_code
  -- Unpack `aliceBaseKey`, `pqRatchetState`, `ppk = none`, `pkp = none`, `regIdWord`
  sep_rw [unpack_rustVecU8_nonempty m.Block (a.futPtr + 0x158#64) sd.aliceBaseKey h50]
  sym_open_inv as ⟨b5, hbnd5⟩
  sep_rw [unpack_rustVecU8_nonempty m.Block (a.futPtr + 0x170#64) sd.pqRatchetState h60]
  sym_open_inv as ⟨b6, hbnd6⟩
  dsimp only [OptPendingPreKeyOwn, OptPendingKyberOwn]
  sym_open_inv as ⟨tPpk40, tPkp24, hppk48, htPpk40, hpkp32, htPkp24⟩
  have hreg_eq := ptsToU32_regIds_eq (a.futPtr + 0x248#64) sd
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hreg_eq ⊢
  sep_rw [hreg_eq]
  -- 1. `b14Win1820Atom@0x174` (`+0x1994 -> +0x1ae0`): skip `ppk`/`pkp`, clone `aliceBaseKey` & `pqRatchetState`
  refine reaches_with_sub bug14MdpAtom b14Win1820Atom 0x1820 0x174 hmdp hno_ven b14Win1820Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub1994 hven1994 => ?_
  have _ := hsub1994
  have _ := hven1994 b14Win1820Atom.id 0x250; have _ := hven1994 b14Win1820Atom.id 0x25c
  have _ := hven1994 b14Win1820Atom.id 0x274; have _ := hven1994 b14Win1820Atom.id 0x290
  have _ := hven1994 b14Win1820Atom.id 0x29c; have _ := hven1994 b14Win1820Atom.id 0x2b0
  rw [regs_eq_of_fields r1994
    { r1994 with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr,
                 x27 := spF + 0x230#64, x28 := 0#64 }
    (hsp := hr_sp) (h19 := hr_19) (h20 := hr_20) (h27 := hr_27) (h28 := hr_28)]
  sym_steps 14; sym_branch hcbz5
  · exact False.elim (h50 ((ofNat64_eq_zero_iff (by omega)).mp hcbz5))
  sym_steps 1
  sym_call (liftSubSymOk bug14MdpAtom.id b14Win1820Atom 0x1820
    (rust_no_alloc_shim_in_runtime_ctx hplR hrt))
  have hcs_s5 := ‹CalleeSavedPreserved _ _›
  sym_steps 2
  obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (n := sd.aliceBaseKey.length) (pa := paP4)
    (sa := saP4) (by omega) h5m (by omega) (by omega)
  sym_call (liftSubSymOk bug14MdpAtom.id b14Win1820Atom 0x1820 (hpool.alloc_std_ok paP4 saP4))
  have hcs_a5 := ‹CalleeSavedPreserved _ _›
  sym_bind_regs rA5; let o5 := rA5.x0
  rw [ofNat64_toNat (by omega)]
  refine reaches_strip_alloc_pure (o := o5) (n := sd.aliceBaseKey.length)
    (by sep_frame; exact Entails.rfl) fun ho5_ne _ ho5_bnd => ?_
  sym_branch hcbz_o5
  · exact False.elim (ho5_ne (by simpa using hcbz_o5))
  sym_steps 4
  obtain ⟨_, _, _⟩ := memcpy_u8_pure (n := sd.aliceBaseKey.length) (dst := o5) (src := b5)
    h5m ho5_bnd hbnd5
  sym_call (liftSubSymOk bug14MdpAtom.id b14Win1820Atom 0x1820 (hmem_ok .full sd.aliceBaseKey))
  have hcs_m5 := ‹CalleeSavedPreserved _ _›
  sym_steps 2; sym_branch hcbz6
  · exact False.elim (h60 ((ofNat64_eq_zero_iff (by omega)).mp hcbz6))
  sym_steps 1
  sym_call (liftSubSymOk bug14MdpAtom.id b14Win1820Atom 0x1820
    (rust_no_alloc_shim_in_runtime_ctx hplR hrt))
  have hcs_s6 := ‹CalleeSavedPreserved _ _›
  sym_steps 2
  let paP5 := paP4 - mallocPhysCost sd.aliceBaseKey.length
  let saP5 := saP4 - mallocSlotsCost sd.aliceBaseKey.length
  obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (n := sd.pqRatchetState.length) (pa := paP5)
    (sa := saP5) (by omega) h6m (by omega) (by omega)
  sym_call (liftSubSymOk bug14MdpAtom.id b14Win1820Atom 0x1820 (hpool.alloc_std_ok paP5 saP5))
  have hcs_a6 := ‹CalleeSavedPreserved _ _›
  sym_bind_regs rA6; let o6 := rA6.x0
  rw [ofNat64_toNat (by omega)]
  refine reaches_strip_alloc_pure (o := o6) (n := sd.pqRatchetState.length)
    (by sep_frame; exact Entails.rfl) fun ho6_ne _ ho6_bnd => ?_
  sym_branch hcbz_o6
  · exact False.elim (ho6_ne (by simpa using hcbz_o6))
  sym_steps 3
  obtain ⟨_, _, _⟩ := memcpy_u8_pure (n := sd.pqRatchetState.length) (dst := o6) (src := b6)
    h6m ho6_bnd hbnd6
  sym_call (liftSubSymOk bug14MdpAtom.id b14Win1820Atom 0x1820 (hmem_ok .full sd.pqRatchetState))
  have hcs_m6 := ‹CalleeSavedPreserved _ _›
  sym_steps 2; sym_bind_regs r1ae0
  have hsimd_1ae0 : SimdV10To15Eq rb0 r1ae0 :=
    b14_simd_after_call (b14_simd_after_call (b14_simd_after_call (b14_simd_after_call
      (b14_simd_after_call (b14_simd_after_call hsimd hcs_s5) hcs_a5) hcs_m5) hcs_s6) hcs_a6) hcs_m6
  have hd8_1ae0 : r1ae0.simd.v8.truncate 64 = regIdWord sd := by
    dsimp only [r1ae0]
    rw [hcs_m6.d8_eq, hcs_a6.d8_eq, hcs_s6.d8_eq, hcs_m5.d8_eq, hcs_a5.d8_eq, hcs_s5.d8_eq]; simp
  b14_exit3_to ctx 0x1ae0#64
  -- 2. `b14Win1ae0Atom@0..0x104` (`+0x1ae0 -> +0x1be4`): assemble `SessionStructureOwn`, check version
  have hsp0_9 := ptsToUninit_eq_segments spF [8, 8, 4, 4, 8, 8, 4, 4, 8]
  have hsp9b0 := ptsToUninit_eq_segments (spF + 0x9b0#64) [0x100, 344, 0x88]
  have hab0_sp := ptsToUninit_eq_segments (spF + 0xab0#64)
    [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8,
     8, 16, 16, 16, 16, 16, 16,
     8, 8, 8, 4, 4, 8, 4, 4, 8, 8, 8, 4, 4, 4, 4, 8]
  dsimp only [UninitSegments, listNatSum] at hsp0_9 hsp9b0 hab0_sp
  simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd, sepConj_emp] at hsp0_9 hsp9b0 hab0_sp
  sep_rw [Entails.of_eq hsp0_9, Entails.of_eq hsp9b0, Entails.of_eq hab0_sp]
  -- Pair `spF + 0x40` & `spF + 0x48` for `ldp x9, x8, [sp, #0x40]`
  have hp40 := ptsToU64_pair_eq (spF + 0x40#64) 0#64 (word64OfBytesLE scBs 0)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp40
  sep_rw [Entails.of_eq hp40]
  -- Materialize the 6 dead `ppk`/`pkp` uninit stack words read at `0x1b78..0x1bc0`
  refine reaches_mat_uninit (spF + 0x08#64) 8 (by sep_frame; exact Entails.rfl) fun bPkpBuf hbPkpBuf => ?_
  refine reaches_mat_uninit (spF + 0x14#64) 4 (by sep_frame; exact Entails.rfl) fun bPkpId hbPkpId => ?_
  refine reaches_mat_uninit (spF + 0x18#64) 8 (by sep_frame; exact Entails.rfl) fun bPpkTs hbPpkTs => ?_
  refine reaches_mat_uninit (spF + 0x20#64) 8 (by sep_frame; exact Entails.rfl) fun bPpkBuf hbPpkBuf => ?_
  refine reaches_mat_uninit (spF + 0x2c#64) 4 (by sep_frame; exact Entails.rfl) fun bPpkSpk hbPpkSpk => ?_
  refine reaches_mat_uninit (spF + 0x30#64) 8 (by sep_frame; exact Entails.rfl) fun bPpkOpt hbPpkOpt => ?_
  have hpkpB_w : ptsTo (spF + 0x08#64) .full bPkpBuf =
      ptsToU64 (spF + 0x08#64) .full (word64OfBytesLE bPkpBuf 0) := by
    dsimp only [ptsToU64]; rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega),
      List.drop_zero, List.take_of_length_le (by omega)]
  have hpkpI_w : ptsTo (spF + 0x14#64) .full bPkpId =
      ptsToU32 (spF + 0x14#64) .full (word32OfBytesLE bPkpId 0) := by
    dsimp only [ptsToU32]; rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega),
      List.drop_zero, List.take_of_length_le (by omega)]
  have hppkT_w : ptsTo (spF + 0x18#64) .full bPpkTs =
      ptsToU64 (spF + 0x18#64) .full (word64OfBytesLE bPpkTs 0) := by
    dsimp only [ptsToU64]; rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega),
      List.drop_zero, List.take_of_length_le (by omega)]
  have hppkB_w : ptsTo (spF + 0x20#64) .full bPpkBuf =
      ptsToU64 (spF + 0x20#64) .full (word64OfBytesLE bPpkBuf 0) := by
    dsimp only [ptsToU64]; rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega),
      List.drop_zero, List.take_of_length_le (by omega)]
  have hppkS_w : ptsTo (spF + 0x2c#64) .full bPpkSpk =
      ptsToU32 (spF + 0x2c#64) .full (word32OfBytesLE bPpkSpk 0) := by
    dsimp only [ptsToU32]; rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega),
      List.drop_zero, List.take_of_length_le (by omega)]
  have hppkO_w : ptsTo (spF + 0x30#64) .full bPpkOpt =
      ptsTo (spF + 0x30#64) .full
        (leBytes32 (word32OfBytesLE bPpkOpt 0) ++ leBytes32 (word32OfBytesLE (bPpkOpt.drop 4) 0)) := by
    rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega),
        AtomSep.Pure.leBytes32_word32OfBytesLE (by simp [hbPpkOpt]),
        List.drop_zero, List.drop_zero,
        List.take_of_length_le (l := bPpkOpt.drop 4) (by simp [hbPpkOpt]),
        List.take_append_drop]
  sep_rw [hpkpB_w, hpkpI_w, hppkT_w, hppkB_w, hppkS_w, hppkO_w]
  refine reaches_with_sub bug14MdpAtom b14Win1ae0Atom 0x1ae0 0 hmdp hno_ven b14Win1ae0Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub1ae0 _ => ?_
  have _ := hsub1ae0
  sym_steps 64; sym_branch hne_ver
  · exfalso
    have hve : (if (sd.sessionVersion == 0#32) = true then 2#32 else sd.sessionVersion) =
        pm.message.messageVersion.zeroExtend 32 := hver_eq
    simp only [bne_iff_ne, ne_eq] at hne_ver
    apply hne_ver
    by_cases hv0 : sd.sessionVersion = 0#32 <;> simp [hv0] at hve ⊢ <;> exact hve
  sym_bind_regs r1be4
  have hsimd_1be4 : SimdV10To15Eq rb0 r1be4 := simdV10To15Eq_upd hsimd_1ae0
  b14_exit3_to ctx 0x1be4#64
  -- Exit `SynOpkPool`, repack source fields, and assemble `SessionStructureOwn` at `spF + 0xab0`
  let pa6 := paP5 - mallocPhysCost sd.pqRatchetState.length
  let sa6 := saP5 - mallocSlotsCost sd.pqRatchetState.length
  refine reaches_apply_sub (hpool.exit pa6 sa6) (by sep_frame; exact Entails.rfl) ?_
  sep_rw [← hreg_eq, Entails.of_eq hp40.symm]
  refine reaches_apply_sub
    (repack_vec_nonempty m.Block (a.futPtr + 0x158#64) b5 o5 h50 h5_63 ho5_ne ho5_bnd)
    (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub
    (repack_vec_nonempty m.Block (a.futPtr + 0x170#64) b6 o6 h60 h6_63 ho6_ne ho6_bnd)
    (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  have hrepack_ppk_none :
      (ptsToU64 (a.futPtr + 0x1f0#64) .full vecNoneNicheWord ∗
        ptsTo (a.futPtr + 0x1f8#64) .full tPpk40) ⊢
      OptPendingPreKeyOwn m.Block (a.futPtr + 0x1f0#64) .full none := by
    unfold OptPendingPreKeyOwn; refine Entails.trans ?_ (sepExists_intro _ tPpk40)
    rw [pure_eq_emp ⟨hppk48, htPpk40⟩, emp_sepConj]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  have hrepack_pkp_none :
      (ptsToU64 (a.futPtr + 0x220#64) .full vecNoneNicheWord ∗
        ptsTo (a.futPtr + 0x228#64) .full tPkp24) ⊢
      OptPendingKyberOwn m.Block (a.futPtr + 0x220#64) .full none := by
    unfold OptPendingKyberOwn; refine Entails.trans ?_ (sepExists_intro _ tPkp24)
    rw [pure_eq_emp ⟨hpkp32, htPkp24⟩, emp_sepConj]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  refine reaches_apply_sub hrepack_ppk_none
    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub hrepack_pkp_none
    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  -- Materialize the 2 dead 4-byte padding slots inside `spF + 0xab0` (`0xbd4` and `0xbf4`)
  refine reaches_mat_uninit (spF + 0xbd4#64) 4 (by sep_frame; exact Entails.rfl) fun padPpkDst hpPpkDst => ?_
  refine reaches_mat_uninit (spF + 0xbf4#64) 4 (by sep_frame; exact Entails.rfl) fun padPkpDst hpPkpDst => ?_
  have hrcEmpty_wand :
      emp ⊢ ((ptsToU64 ((spF + 0xab0#64) + 0x48#64) .full 0#64 ∗
        ptsToU64 ((spF + 0xab0#64) + 0x50#64) .full 8#64 ∗
        ptsToU64 ((spF + 0xab0#64) + 0x58#64) .full 0#64) -∗
        VecProtoChainOwn m.Block ((spF + 0xab0#64) + 0x48#64) .full []) := by
    refine sepImp_intro ?_; rw [emp_sepConj]; dsimp only [VecProtoChainOwn, List.length_nil]
    refine Entails.trans ?_ (sepExists_intro _ 0); refine Entails.trans ?_ (sepExists_intro _ 8#64)
    rw [pure_eq_emp ⟨by dsimp only [spF]; bv_omega, Nat.le_refl _, by decide, by decide,
      by decide, by decide, by decide⟩, emp_sepConj]
    simp only [↓reduceIte, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  have hpack_ss := pack_cloned_ss (block := m.Block) (base := spF + 0xab0#64)
    (o1 := o1) (o2 := o2) (o3 := o3) (oAlice := o5) (oPq := o6)
    (scW0 := word64OfBytesLE scBs 0) (rcOut := 8#64)
    (ppkWCap := vecNoneNicheWord) (ppkWBuf := word64OfBytesLE bPpkBuf 0)
    (ppkWTs := word64OfBytesLE bPpkTs 0) (pkpWCap := vecNoneNicheWord)
    (pkpWBuf := word64OfBytesLE bPkpBuf 0)
    (ppkWOpt0 := word32OfBytesLE bPpkOpt 0) (ppkWOpt1 := word32OfBytesLE (bPpkOpt.drop 4) 0)
    (ppkWSpk := word32OfBytesLE bPpkSpk 0) (pkpWId := word32OfBytesLE bPkpId 0)
    (scTail96 := scBs.drop 8) (padPpkDst := padPpkDst) (padPkpDst := padPkpDst)
    (sd := sd) (by dsimp only [spF]; bv_omega) hpPpkDst hpPkpDst
  rw [hsc_eq, hrc_eq, hppk_eq, hpkp_eq] at hpack_ss
  dsimp only [OptProtoChainOwn, ClonedOptPpkParts, ClonedOptPkpParts, Words96At] at hpack_ss
  simp only [pure_eq_emp trivial, sepConj_emp,
    List.length_nil, List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at hpack_ss
  have hpack_ss' :
      (ptsToU64 (spF + 0xab0#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
        ptsToU64 (spF + 0xab8#64) .full o1 ∗
        ptsToU64 (spF + 0xac0#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
        ptsToU64 (spF + 0xac8#64) .full (BitVec.ofNat 64 sd.remoteIdentityPublic.length) ∗
        ptsToU64 (spF + 0xad0#64) .full o2 ∗
        ptsToU64 (spF + 0xad8#64) .full (BitVec.ofNat 64 sd.remoteIdentityPublic.length) ∗
        ptsToU64 (spF + 0xae0#64) .full (BitVec.ofNat 64 sd.rootKey.length) ∗
        ptsToU64 (spF + 0xae8#64) .full o3 ∗
        ptsToU64 (spF + 0xaf0#64) .full (BitVec.ofNat 64 sd.rootKey.length) ∗
        ptsToU64 (spF + 0xaf8#64) .full 0#64 ∗
        ptsToU64 (spF + 0xb00#64) .full 8#64 ∗
        ptsToU64 (spF + 0xb08#64) .full 0#64 ∗
        ptsToU64 (spF + 0xb10#64) .full (BitVec.ofNat 64 sd.aliceBaseKey.length) ∗
        ptsToU64 (spF + 0xb18#64) .full o5 ∗
        ptsToU64 (spF + 0xb20#64) .full (BitVec.ofNat 64 sd.aliceBaseKey.length) ∗
        ptsToU64 (spF + 0xb28#64) .full (BitVec.ofNat 64 sd.pqRatchetState.length) ∗
        ptsToU64 (spF + 0xb30#64) .full o6 ∗
        ptsToU64 (spF + 0xb38#64) .full (BitVec.ofNat 64 sd.pqRatchetState.length) ∗
        ptsToU64 (spF + 0xb40#64) .full (word64OfBytesLE scBs 0) ∗
        ptsToU128 (spF + 0xb48#64) .full (word128OfBytesLE (scBs.drop 8) 0) ∗
        ptsToU128 (spF + 0xb58#64) .full (word128OfBytesLE (scBs.drop 24) 0) ∗
        ptsToU128 (spF + 0xb68#64) .full (word128OfBytesLE (scBs.drop 40) 0) ∗
        ptsToU128 (spF + 0xb78#64) .full (word128OfBytesLE (scBs.drop 56) 0) ∗
        ptsToU128 (spF + 0xb88#64) .full (word128OfBytesLE (scBs.drop 72) 0) ∗
        ptsToU128 (spF + 0xb98#64) .full (word128OfBytesLE (scBs.drop 88) 0) ∗
        ptsToU64 (spF + 0xba8#64) .full vecNoneNicheWord ∗
        ptsToU64 (spF + 0xbb0#64) .full (word64OfBytesLE bPpkBuf 0) ∗
        ptsToU64 (spF + 0xbb8#64) .full vecNoneNicheWord ∗
        ptsToU32 (spF + 0xbc0#64) .full (word32OfBytesLE bPpkOpt 0) ∗
        ptsToU32 (spF + 0xbc4#64) .full (word32OfBytesLE (bPpkOpt.drop 4) 0) ∗
        ptsToU64 (spF + 0xbc8#64) .full (word64OfBytesLE bPpkTs 0) ∗
        ptsToU32 (spF + 0xbd0#64) .full (word32OfBytesLE bPpkSpk 0) ∗
        ptsTo (spF + 0xbd4#64) .full padPpkDst ∗
        ptsToU64 (spF + 0xbd8#64) .full vecNoneNicheWord ∗
        ptsToU64 (spF + 0xbe0#64) .full (word64OfBytesLE bPkpBuf 0) ∗
        ptsToU64 (spF + 0xbe8#64) .full vecNoneNicheWord ∗
        ptsToU32 (spF + 0xbf0#64) .full (word32OfBytesLE bPkpId 0) ∗
        ptsTo (spF + 0xbf4#64) .full padPkpDst ∗
        ptsToU32 (spF + 0xbf8#64) .full sd.sessionVersion ∗
        ptsToU32 (spF + 0xbfc#64) .full sd.previousCounter ∗
        ptsToU64 (spF + 0xc00#64) .full (regIdWord sd) ∗
        ClonedVecParts m.Block o1 sd.localIdentityPublic ∗
        ClonedVecParts m.Block o2 sd.remoteIdentityPublic ∗
        ClonedVecParts m.Block o3 sd.rootKey ∗
        ClonedVecParts m.Block o5 sd.aliceBaseKey ∗
        ClonedVecParts m.Block o6 sd.pqRatchetState ∗
        ((ptsToU64 (spF + 0xb40#64) .full (word64OfBytesLE scBs 0) ∗
          Words96At (spF + 0xb48#64) (scBs.drop 8)) -∗
          ProtoChainOwn m.Block (spF + 0xb40#64) .full sc)) ⊢
      SessionStructureOwn m.Block (spF + 0xab0#64) .full sd := by
    refine Entails.trans (Entails.of_eq (sepConj_emp _).symm)
      (Entails.trans (sepConj_mono_right _ hrcEmpty_wand)
        (Entails.trans (by dsimp only [Words96At]
                           simp only [BitVec.add_assoc, BitVec.reduceAdd, List.drop_drop, Nat.reduceAdd]
                           sep_perm) hpack_ss))
  refine reaches_apply_sub hpack_ss'
    (by rw [hd8_1ae0]
        dsimp only [ptsToU64, ptsToU32, ptsToU128, vecNoneNicheWord]
        simp only [List.drop_drop, Nat.reduceAdd]
        sep_frame; exact Entails.rfl) ?_
  -- Forget dead stack scratch slots (`spF + 0x08..0x70`, `0x80`, `0xa0`, `0xd0`, `0xd8`, `0xe0`, `0x950..0x9b0`)
  refine reaches_forget_u64 (spF + 0x08#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x14#64) 4 rfl (by (try dsimp only [ptsToU32]); sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x18#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x20#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x2c#64) 4 rfl (by (try dsimp only [ptsToU32]); sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_at (spF + 0x30#64) 8 (hlen := rfl) ?_
  refine reaches_forget_u64 (spF + 0x38#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x40#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x48#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x50#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x5c#64) 4 rfl (by (try dsimp only [ptsToU32]); sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x60#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x68#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x80#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xa0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0xd0#64) 4 rfl (by (try dsimp only [ptsToU32]); sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xd8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0xe0#64) 4 rfl (by (try dsimp only [ptsToU32]); sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_at (spF + 0x950#64) 32 (hlen := rfl) ?_
  refine reaches_forget_at (spF + 0x970#64) 32 (hlen := rfl) ?_
  refine reaches_forget_at (spF + 0x990#64) 32 (hlen := rfl) ?_
  sep_rw [
    uninit_merge spF 8 8 16, uninit_merge spF 16 4 20, uninit_merge spF 20 4 24,
    uninit_merge spF 24 8 32, uninit_merge spF 32 8 40, uninit_merge spF 40 4 44,
    uninit_merge spF 44 4 48, uninit_merge spF 48 8 56, uninit_merge spF 56 8 64,
    uninit_merge spF 64 8 72, uninit_merge spF 72 8 80, uninit_merge spF 80 8 88,
    uninit_merge spF 88 4 92, uninit_merge spF 92 4 96, uninit_merge spF 96 8 104,
    uninit_merge spF 104 8 0x70,
    uninit_merge_off spF 0x80 8 0x10 0x88 0x18,
    uninit_merge_off spF 0xa0 8 0x10 0xa8 0x18,
    uninit_merge_off spF 0xd0 4 4 0xd4 8,
    uninit_merge_off spF 0xd0 8 8 0xd8 16,
    uninit_merge_off spF 0xd0 16 4 0xe0 20,
    uninit_merge_off spF 0xd0 20 0x2dc 0xe4 0x2f0,
    uninit_merge_off spF 0x400 0x550 32 0x950 0x570,
    uninit_merge_off spF 0x400 0x570 32 0x970 0x590,
    uninit_merge_off spF 0x400 0x590 32 0x990 0x5b0,
    uninit_merge_off spF 0x400 0x5b0 0x100 0x9b0 0x6b0
  ]
  exact Reaches.mono_pre
    (by dsimp only [spF, pa6, sa6, ptsToU64, ptsToU32, ptsToU8]; sep_perm)
    (hcont r1be4 rfl rfl rfl rfl hsimd_1be4)

set_option maxHeartbeats 600000 in
/-- Stage 3a (`+0x162c -> +0x1be4`): composes `b14_stage3a_clone_head_ok` and
`b14_stage3a_clone_tail_ok` on `FreshBobCloneShape sd`. -/
private theorem b14_stage3a_clone_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    {rb0 r162c : MachineRegs} {rem pa sa : Nat} {dqCt : Dfrac}
    {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))}
    {pko20 : List (BitVec 8)} {sd : ProtoSessionData}
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmc_sym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hmdp : ctx ⊢ CodeAtomLoaded bug14MdpAtom pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hpool : SynOpkPool onExit pl ctx m bug14ChainCloneId)
    (ha : B14MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3328 ≤ rb0.sp.toNat)
    (hrem : 256 + m.mallocStackNeed ≤ rem) (hpko20 : pko20.length = 20)
    (hshape : FreshBobCloneShape sd) (hbnd_ss : SessionStructureCloneBounded sd)
    (hver_eq : (if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion) =
      pm.message.messageVersion.zeroExtend 32)
    (hpa : SMALL_POOL_ENTRY_PHYS + amortizedSessionClonePhysCost sd ≤ pa)
    (hsa : SMALL_POOL_ENTRY_SLOTS + amortizedSessionCloneSlotsCost sd ≤ sa)
    (hr_sp : r162c.sp = rb0.sp - 0xd00#64) (hr_19 : r162c.x19 = a.futPtr)
    (hr_20 : r162c.x20 = a.pollSretPtr) (hr_25 : r162c.x25 = a.remoteAddrPtr)
    (hr_29 : r162c.x29 = rb0.sp - 0x60#64) (hsimd : SimdV10To15Eq rb0 r162c)
    (hcont : ∀ (r1be4 : MachineRegs) (pa' sa' : Nat),
      r1be4.sp = rb0.sp - 0xd00#64 → r1be4.x19 = a.futPtr → r1be4.x20 = a.pollSretPtr →
      r1be4.x27 = (rb0.sp - 0xd00#64) + 0x230#64 → SimdV10To15Eq rb0 r1be4 →
      pa - (SMALL_POOL_ENTRY_PHYS + amortizedSessionClonePhysCost sd) ≤ pa' →
      sa - (SMALL_POOL_ENTRY_SLOTS + amortizedSessionCloneSlotsCost sd) ≤ sa' →
      let spF := rb0.sp - 0xd00#64
      Reaches onExit (pl.atomAddr bug14MdpAtom.id + 0x1be4#64)
        (ctx ∗ regsOwn r1be4 ∗ StackBelow spF rem ∗
          MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
          SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd) ∗
          ptsTo (a.futPtr + 0x258#64) .full pko20 ∗
          ptsTo (a.futPtr + 0x298#64) .full pko20 ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          ptsToUninit spF 0x70 ∗
          ptsToU64 (spF + 0x70#64) .full a.remoteAddrPtr ∗
          ptsToU64 (spF + 0x78#64) .full (a.futPtr + 0xe0#64) ∗
          ptsToUninit (spF + 0x80#64) 0x18 ∗
          ptsToU64 (spF + 0x98#64) .full a.localAddrPtr ∗
          ptsToUninit (spF + 0xa0#64) 0x18 ∗
          ptsToU64 (spF + 0xb8#64) .full a.ctPtr ∗
          ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
          ptsToU64 (spF + 0xc8#64) .full (a.ctPtr + 0xc8#64) ∗
          ptsToUninit (spF + 0xd0#64) 0x2f0 ∗
          ptsToU64 (spF + 0x3c0#64) .full a.remoteAddrPtr ∗
          ptsToUninit (spF + 0x3c8#64) 4 ∗
          ptsToU8 (spF + 0x3cc#64) .full 3#8 ∗
          ptsToUninit (spF + 0x3cd#64) 3 ∗
          ptsToU64 (spF + 0x3d0#64) .full (spF + 0x3cc#64) ∗
          ptsToU64 (spF + 0x3d8#64) .full a.ctPtr ∗
          ptsToU64 (spF + 0x3e0#64) .full (spF + 0x3c0#64) ∗
          ptsToU64 (spF + 0x3e8#64) .full 0#64 ∗
          ptsToU64 (spF + 0x3f0#64) .full 8#64 ∗
          ptsToU64 (spF + 0x3f8#64) .full 0#64 ∗
          ptsToUninit (spF + 0x400#64) 0x6b0 ∗
          SessionStructureOwn m.Block (spF + 0xab0#64) .full sd ∗
          ptsToUninit (spF + 0xc08#64) 0x88 ∗
          m.Heap pa' sa' ∗ Frame) post) :
    let spF := rb0.sp - 0xd00#64
    Reaches onExit (pl.atomAddr bug14MdpAtom.id + 0x162c#64)
      (ctx ∗ regsOwn r162c ∗ StackBelow spF rem ∗
        MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd) ∗
        ptsTo (a.futPtr + 0x258#64) .full pko20 ∗
        ptsToUninit (a.futPtr + 0x298#64) 20 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        ptsToUninit spF 0xc0 ∗
        ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
        ptsToU64 (spF + 0xc8#64) .full (a.ctPtr + 0xc8#64) ∗
        ptsToUninit (spF + 0xd0#64) 0xbc0 ∗
        m.Heap pa sa ∗ Frame) post := by
  intro spF
  obtain ⟨PoolHeap, hpoolF⟩ := hpool
  rcases hshape with ⟨hne1, hne2, hne3, hne5, hne6, ⟨sc, hsc_eq⟩, hrc_eq, hppk_eq, hpkp_eq⟩
  have h10 : sd.localIdentityPublic.length ≠ 0 := by simpa [List.length_eq_zero_iff] using hne1
  have h20 : sd.remoteIdentityPublic.length ≠ 0 := by simpa [List.length_eq_zero_iff] using hne2
  have h30 : sd.rootKey.length ≠ 0 := by simpa [List.length_eq_zero_iff] using hne3
  have h50 : sd.aliceBaseKey.length ≠ 0 := by simpa [List.length_eq_zero_iff] using hne5
  have h60 : sd.pqRatchetState.length ≠ 0 := by simpa [List.length_eq_zero_iff] using hne6
  rcases hbnd_ss with ⟨h1m, h2m, h3m, hsc_b, _, _, _, _, h5m, h6m⟩
  rw [hsc_eq] at hsc_b
  have hcost_p :
      mallocPhysCost sd.localIdentityPublic.length + mallocPhysCost sd.remoteIdentityPublic.length +
      mallocPhysCost sd.rootKey.length + amortizedProtoChainClonePhys sc +
      mallocPhysCost sd.aliceBaseKey.length + mallocPhysCost sd.pqRatchetState.length =
      amortizedSessionClonePhysCost sd := by
    unfold amortizedSessionClonePhysCost amortizedOptChainClonePhys amortizedVecChainClonePhys
      amortizedChainSliceClonePhys optPendingPreKeyClonePhysCost optPendingKyberClonePhysCost
      vecU8ClonePhysCost
    rw [hsc_eq, hrc_eq, hppk_eq, hpkp_eq]
    simp only [h10, h20, h30, h50, h60, ↓reduceIte, List.length_nil]; omega
  have hcost_s :
      mallocSlotsCost sd.localIdentityPublic.length + mallocSlotsCost sd.remoteIdentityPublic.length +
      mallocSlotsCost sd.rootKey.length + amortizedProtoChainCloneSlots sc +
      mallocSlotsCost sd.aliceBaseKey.length + mallocSlotsCost sd.pqRatchetState.length =
      amortizedSessionCloneSlotsCost sd := by
    unfold amortizedSessionCloneSlotsCost amortizedOptChainCloneSlots amortizedVecChainCloneSlots
      amortizedChainSliceCloneSlots optPendingPreKeyCloneSlotsCost optPendingKyberCloneSlotsCost
      vecU8CloneSlotsCost
    rw [hsc_eq, hrc_eq, hppk_eq, hpkp_eq]
    simp only [h10, h20, h30, h50, h60, ↓reduceIte, List.length_nil]; omega
  have hfut_bnd : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.1.2.2.2.2.2.1
  refine b14_stage3a_clone_head_ok m a PoolHeap hplR hno_ven hmc_sym hmc_code hmdp hrt hpoolF
    ha hsp0 hf_le hrem hpko20 hsc_eq hrc_eq h10 h20 h30 h1m h2m h3m hsc_b (by omega) (by omega)
    hr_sp hr_19 hr_20 hr_25 hr_29 hsimd
    fun r1994 o1 o2 o3 scBs hsp1 h19_1 h20_1 h27_1 h28_1 hsimd1 _ => ?_
  rw [hppk_eq, hpkp_eq]
  refine Reaches.mono_pre (by sep_perm)
    (b14_stage3a_clone_tail_ok m a PoolHeap
      (rb0 := rb0) (r1994 := r1994) (rem := rem)
      (paP4 := pa - SMALL_POOL_ENTRY_PHYS - mallocPhysCost sd.localIdentityPublic.length -
        mallocPhysCost sd.remoteIdentityPublic.length - mallocPhysCost sd.rootKey.length -
        amortizedProtoChainClonePhys sc)
      (saP4 := sa - SMALL_POOL_ENTRY_SLOTS - mallocSlotsCost sd.localIdentityPublic.length -
        mallocSlotsCost sd.remoteIdentityPublic.length - mallocSlotsCost sd.rootKey.length -
        amortizedProtoChainCloneSlots sc)
      (o1 := o1) (o2 := o2) (o3 := o3) (scBs := scBs) (pm := pm) (sd := sd) (sc := sc)
      hplR hno_ven hmc_sym hmc_code hmdp hrt hpoolF ha hsp0 hf_le hrem
      hsc_eq hrc_eq hppk_eq hpkp_eq h50 h60 h5m h6m hver_eq (by omega) (by omega)
      hsp1 h19_1 h20_1 h27_1 h28_1 hsimd1 fun r1be4 hsp2 h19_2 h20_2 h27_2 hsimd2 => ?_)
  have hrepack_rec :
      (RustVecVecU8Own m.Block (a.futPtr + 0xe0#64) .full [] ∗
        RustVecU8Own m.Block (a.futPtr + 0xf8#64) .full sd.localIdentityPublic ∗
        RustVecU8Own m.Block (a.futPtr + 0x110#64) .full sd.remoteIdentityPublic ∗
        RustVecU8Own m.Block (a.futPtr + 0x128#64) .full sd.rootKey ∗
        VecProtoChainOwn m.Block (a.futPtr + 0x140#64) .full [] ∗
        RustVecU8Own m.Block (a.futPtr + 0x158#64) .full sd.aliceBaseKey ∗
        RustVecU8Own m.Block (a.futPtr + 0x170#64) .full sd.pqRatchetState ∗
        ProtoChainOwn m.Block (a.futPtr + 0x188#64) .full sc ∗
        OptPendingPreKeyOwn m.Block (a.futPtr + 0x1f0#64) .full none ∗
        OptPendingKyberOwn m.Block (a.futPtr + 0x220#64) .full none ∗
        ptsToU32 (a.futPtr + 0x240#64) .full sd.sessionVersion ∗
        ptsToU32 (a.futPtr + 0x244#64) .full sd.previousCounter ∗
        ptsToU32 (a.futPtr + 0x248#64) .full sd.remoteRegistrationId ∗
        ptsToU32 (a.futPtr + 0x24c#64) .full sd.localRegistrationId) ⊢
      SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd) := by
    dsimp only [SessionRecordRawOwn, OptSessionStructureOwn, SessionStructureOwn]
    rw [show (a.futPtr + 0xe0#64) + 0x18#64 = a.futPtr + 0xf8#64 by bv_omega,
        hsc_eq, hrc_eq, hppk_eq, hpkp_eq, pure_eq_emp (by bv_omega), pure_eq_emp (by bv_omega),
        emp_sepConj, emp_sepConj]
    dsimp only [OptProtoChainOwn]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  refine reaches_apply_sub hrepack_rec (by sep_frame; exact Entails.rfl) ?_
  let pa6 := pa - SMALL_POOL_ENTRY_PHYS - mallocPhysCost sd.localIdentityPublic.length -
    mallocPhysCost sd.remoteIdentityPublic.length - mallocPhysCost sd.rootKey.length -
    amortizedProtoChainClonePhys sc - mallocPhysCost sd.aliceBaseKey.length -
    mallocPhysCost sd.pqRatchetState.length
  let sa6 := sa - SMALL_POOL_ENTRY_SLOTS - mallocSlotsCost sd.localIdentityPublic.length -
    mallocSlotsCost sd.remoteIdentityPublic.length - mallocSlotsCost sd.rootKey.length -
    amortizedProtoChainCloneSlots sc - mallocSlotsCost sd.aliceBaseKey.length -
    mallocSlotsCost sd.pqRatchetState.length
  exact Reaches.mono_pre (by sep_perm)
    (hcont r1be4 pa6 sa6 hsp2 h19_2 h20_2 h27_2 hsimd2 (by omega) (by omega))

/-! ## 3. Stage 3b: `try_decrypt_with_state` & `SessionRecord::set_session_state` (`+0x1be4 -> +0x3444`) -/

set_option maxHeartbeats 900000 in
/-- Stage 3b (`+0x1be4 -> +0x3444`): runs `try_decrypt_with_state` = `.ok (pt, sd'')`,
`memcpy(344)` to `spF + 0x400`, and `SessionRecord::set_session_state`, then branches to `+0x3444`. -/
private theorem b14_stage3b_try_and_set_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    {abortPre Frame : SepProp} {post : BitVec 64 → SepProp}
    (pext : CliExtProtocol onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps abortPre)
    (hmdp : ctx ⊢ CodeAtomLoaded bug14MdpAtom pl)
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hmc_sym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (htry_dec : ∀ sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
      sd sm smAddrs msgType sessType sN sD rN rD tape pa sa,
      AbiCallOk onExit (pl.atomAddr bug14TryDecryptId) ctx
        (tryDecryptWithStateSpec m realCrypto.F realPqxdhPrims.K synOpkProtocolOps abortPre
          sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
          sd sm smAddrs msgType sessType sN sD rN rD tape pa sa))
    {rb0 r1be4 : MachineRegs} {rem pa sa : Nat} {nextPtr : BitVec 64}
    {dqCt dqR dqL dqTape : Dfrac} {pm : PreKeySignalMessage}
    {innerAddrs : Option (List (BitVec 8))} {rName lName : List (BitVec 8)}
    {rDev lDev : BitVec 8} {tape : List (BitVec 8)} {sd sd'' : ProtoSessionData}
    {pt : List (BitVec 8)}
    (ha : B14MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3328 ≤ rb0.sp.toNat)
    (hrem : 256 + tryDecryptStackNeed m synOpkProtocolOps + synOpkProtocolOps.callStack +
      m.freeStackNeed ≤ rem)
    (hsm_addrs : innerAddrs = pm.message.addresses)
    (htry_bnd : TryDecryptWithStateBounded realCrypto.F realPqxdhPrims.K
      synOpkProtocolOps sd pm.message rName lName tape)
    (htry_ok : evalTryDecryptWithState realCrypto.F realPqxdhPrims.K synOpkProtocolOps
      sd pm.message .preKey rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) tape = .ok (pt, sd''))
    (hpa : tryDecryptPhysCost synOpkProtocolOps pm.message.ciphertext.length +
      synOpkProtocolOps.callPhys ≤ pa)
    (hsa : tryDecryptSlotsCost synOpkProtocolOps pm.message.ciphertext.length +
      synOpkProtocolOps.callSlots ≤ sa)
    (hr_sp : r1be4.sp = rb0.sp - 0xd00#64) (hr_19 : r1be4.x19 = a.futPtr)
    (hr_20 : r1be4.x20 = a.pollSretPtr) (hr_27 : r1be4.x27 = (rb0.sp - 0xd00#64) + 0x230#64)
    (hsimd : SimdV10To15Eq rb0 r1be4)
    (hcont : ∀ (r3444 : MachineRegs) (pa' sa' : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)),
      r3444.sp = rb0.sp - 0xd00#64 → r3444.x19 = a.futPtr → r3444.x20 = a.pollSretPtr →
      r3444.x23 = resultOkNeg2Word → r3444.x25 = (rb0.sp - 0xd00#64) + 0x390#64 →
      r3444.x26 = a.cxPtr → r3444.x27 = (rb0.sp - 0xd00#64) + 0x230#64 →
      SimdV10To15Eq rb0 r3444 →
      pa - tryDecryptPhysCost synOpkProtocolOps pm.message.ciphertext.length -
        synOpkProtocolOps.callPhys ≤ pa' →
      sa - tryDecryptSlotsCost synOpkProtocolOps pm.message.ciphertext.length -
        synOpkProtocolOps.callSlots ≤ sa' →
      let spF := rb0.sp - 0xd00#64
      Reaches onExit (pl.atomAddr bug14MdpAtom.id + 0x3444#64)
        (ctx ∗ regsOwn r3444 ∗ StackBelow spF rem ∗
          SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd'') ∗
          ptsToUninit spF 0x70 ∗
          ptsToU64 (spF + 0x70#64) .full a.remoteAddrPtr ∗
          ptsToUninit (spF + 0x78#64) 0x50 ∗
          ptsToU64 (spF + 0xc8#64) .full (a.ctPtr + 0xc8#64) ∗
          ptsToUninit (spF + 0xd0#64) 0x1c0 ∗
          ptsToU64 (spF + 0x290#64) .full resultOkNeg2Word ∗
          RustVecU8Own m.Block (spF + 0x298#64) .full pt ∗
          ptsToUninit (spF + 0x2b0#64) 0x138 ∗
          ptsToU64 (spF + 0x3e8#64) .full 0#64 ∗
          ptsToU64 (spF + 0x3f0#64) .full 8#64 ∗
          ptsToU64 (spF + 0x3f8#64) .full 0#64 ∗
          ptsToUninit (spF + 0x400#64) 0x890 ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
          CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
          CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗
          m.Heap pa' sa' ∗ Frame) post) :
    let spF := rb0.sp - 0xd00#64
    Reaches onExit (pl.atomAddr bug14MdpAtom.id + 0x1be4#64)
      (ctx ∗ regsOwn r1be4 ∗ StackBelow spF rem ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd) ∗
        ptsToUninit spF 0x70 ∗
        ptsToU64 (spF + 0x70#64) .full a.remoteAddrPtr ∗
        ptsToU64 (spF + 0x78#64) .full (a.futPtr + 0xe0#64) ∗
        ptsToUninit (spF + 0x80#64) 0x18 ∗
        ptsToU64 (spF + 0x98#64) .full a.localAddrPtr ∗
        ptsToUninit (spF + 0xa0#64) 0x18 ∗
        ptsToU64 (spF + 0xb8#64) .full a.ctPtr ∗
        ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
        ptsToU64 (spF + 0xc8#64) .full (a.ctPtr + 0xc8#64) ∗
        ptsToUninit (spF + 0xd0#64) 0x2f0 ∗
        ptsToU64 (spF + 0x3c0#64) .full a.remoteAddrPtr ∗
        ptsToUninit (spF + 0x3c8#64) 4 ∗
        ptsToU8 (spF + 0x3cc#64) .full 3#8 ∗
        ptsToUninit (spF + 0x3cd#64) 3 ∗
        ptsToU64 (spF + 0x3d0#64) .full (spF + 0x3cc#64) ∗
        ptsToU64 (spF + 0x3d8#64) .full a.ctPtr ∗
        ptsToU64 (spF + 0x3e0#64) .full (spF + 0x3c0#64) ∗
        ptsToU64 (spF + 0x3e8#64) .full 0#64 ∗
        ptsToU64 (spF + 0x3f0#64) .full 8#64 ∗
        ptsToU64 (spF + 0x3f8#64) .full 0#64 ∗
        ptsToUninit (spF + 0x400#64) 0x6b0 ∗
        SessionStructureOwn m.Block (spF + 0xab0#64) .full sd ∗
        ptsToUninit (spF + 0xc08#64) 0x88 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
        CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
        CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗
        m.Heap pa sa ∗ Frame) post := by
  intro spF
  rcases ha.1 with ⟨_, _, _, hfut_nz, hfut_al, hfut_bnd, _, _, _, hct_nz, hct_al, hct_248,
    hrm_nz, hrm_al, hlc_nz, hlc_al, _⟩
  have hsp_lt : spF.toNat + 0xc90 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h290_nz : spF + 0x290#64 ≠ 0#64 := by dsimp only [spF]; bv_omega
  have h290_al : (spF + 0x290#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h290_48 : (spF + 0x290#64).toNat + 48 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hab0_nz : spF + 0xab0#64 ≠ 0#64 := by dsimp only [spF]; bv_omega
  have hab0_al : (spF + 0xab0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have hmem_ok : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs) :=
    fun dq bs => memcpy_uninit_of_code dq bs hmc_sym hmc_code
  sep_rw [cliAddressOwn_to_protocolAddressOwn m.Block a.remoteAddrPtr dqR rName rDev]
  sym_open_inv as ⟨rDev32, hr32⟩
  sep_rw [cliAddressOwn_to_protocolAddressOwn m.Block a.localAddrPtr dqL lName lDev]
  sym_open_inv as ⟨lDev32, hl32⟩
  dsimp only [PreKeySignalMessageOwn]; sym_open_inv as ⟨pad7Pm, _, hpad7Pm⟩
  sep_rw [← uninit_merge_off spF 0xd0 0x1c0 0x130 0x290 0x2f0,
    ← uninit_merge_off spF 0x290 48 0x100 0x2c0 0x130]
  have heval_eq := evalTryDecryptWithState_dev32_eq realCrypto.F realPqxdhPrims.K synOpkProtocolOps
    sd pm.message .preKey rName rDev32 rDev lName lDev32 lDev tape hr32 hl32
  -- 1. `b14Win1ae0Atom@0x104` (`+0x1be4 -> +0x1d0c`)
  refine b14_with_maxLog b14Win1ae0Atom 0x1ae0 hlog (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_sub bug14MdpAtom b14Win1ae0Atom 0x1ae0 0x104 hmdp hno_ven b14Win1ae0Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub1be4 hven1be4 => ?_
  have _ := hsub1be4; have _ := hven1be4 b14Win1ae0Atom.id 0x120
  rw [regs_eq_of_fields r1be4
    { r1be4 with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x27 := spF + 0x230#64 }
    (hsp := hr_sp) (h19 := hr_19) (h20 := hr_20) (h27 := hr_27)]
  sym_steps 7
  have hcall_try := htry_dec (spF + 0x290#64) (spF + 0xab0#64) a.remoteAddrPtr a.localAddrPtr
    a.ctPtr nextPtr dqR dqL dqCt dqTape sd pm.message innerAddrs .preKey 0#64
    rName rDev32 lName lDev32 tape pa sa
  dsimp only [tryDecryptWithStateSpec] at hcall_try
  rw [heval_eq, htry_ok] at hcall_try
  simp only [LibsignalBinary.Proofs.Cli.HrmSpecs.HrmEval.isPanic, Bool.false_eq_true, ↓reduceIte] at hcall_try
  have htry_st : tryDecryptStackNeed m synOpkProtocolOps ≤ rem := by omega
  have htry_p : tryDecryptPhysCost synOpkProtocolOps pm.message.ciphertext.length ≤ pa := by omega
  have htry_s : tryDecryptSlotsCost synOpkProtocolOps pm.message.ciphertext.length ≤ sa := by omega
  sym_call (liftSubAtomOk bug14MdpAtom.id b14Win1ae0Atom 0x1ae0 hcall_try)
  have hcsTry := ‹CalleeSavedPreserved _ _›
  sym_open_inv as ⟨pa1, sa1, np', tp', hpa1, hsa1⟩
  refine reaches_apply_sub (b14_repack_pksm_addrs hct_248 hpad7Pm hr32 hl32)
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [PollReadyVecResultOwn, resultOkNeg2Word]
  rw [show (spF + 0x290#64) + 8#64 = spF + 0x298#64 by bv_omega,
      show (spF + 0x290#64) + 32#64 = spF + 0x2b0#64 by bv_omega]
  sym_open_inv as ⟨tail16Ok, _, htail16Ok⟩
  sym_steps 9; sym_bind_regs r1d0c
  have hsimd_1d0c : SimdV10To15Eq rb0 r1d0c := b14_simd_after_call hsimd hcsTry
  b14_exit3_to ctx 0x1d0c#64
  -- 2. `b14Win1d0cAtom` (`+0x1d0c -> +0x3444`): `memcpy(344)` + `set_session_state`
  sep_rw [← uninit_merge_off spF 0x400 344 0x558 0x558 0x6b0,
    (relocAt_of_relocHead (relocHead_sessionStructure m.Block sd''))
      (spF + 0xab0#64) (spF + 0x400#64) (by dsimp only [spF]; bv_omega)]
  sym_open_inv as ⟨ssBs344, hss344⟩
  refine reaches_with_sub bug14MdpAtom b14Win1d0cAtom 0x1d0c 0 hmdp hno_ven b14Win1d0cAtom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub1d0c hven1d0c => ?_
  have _ := hsub1d0c; have _ := hven1d0c b14Win1d0cAtom.id 0xc; have _ := hven1d0c b14Win1d0cAtom.id 0x18
  sym_steps 3
  have hmc344_len : ssBs344.length = (BitVec.zeroExtend 64 (BitVec.truncate 32 344#64)).toNat := hss344
  have hmc344_dst : (spF + 0x400#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 344#64)).toNat ≤ 2 ^ 64 := by
    dsimp only [spF]; bv_omega
  have hmc344_src : (spF + 0xab0#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 344#64)).toNat ≤ 2 ^ 64 := by
    dsimp only [spF]; bv_omega
  sym_call (liftSubSymOk bug14MdpAtom.id b14Win1d0cAtom 0x1d0c (hmem_ok .full ssBs344))
  have hcsMc := ‹CalleeSavedPreserved _ _›
  refine reaches_apply_sub
    (sepImp_mp_swap (ptsTo (spF + 0x400#64) .full ssBs344)
      (SessionStructureOwn m.Block (spF + 0x400#64) .full sd''))
    (by sep_frame; exact Entails.rfl) ?_
  sym_steps 2
  have hset_st : synOpkProtocolOps.callStack ≤ rem := by omega
  have hset_p : synOpkProtocolOps.callPhys ≤ pa1 := by omega
  have hset_s : synOpkProtocolOps.callSlots ≤ sa1 := by omega
  have hf_e0_al : (a.futPtr + 0xe0#64).toNat % 8 = 0 := by bv_omega
  have hf_e0_nz : a.futPtr + 0xe0#64 ≠ 0#64 := by bv_omega
  sym_call (liftSubSymOk bug14MdpAtom.id b14Win1d0cAtom 0x1d0c
    (pext.session_record_set_state_ok trivial (a.futPtr + 0xe0#64) (spF + 0x400#64)
      [] (some sd) sd'' pa1 sa1))
  have hcsSet := ‹CalleeSavedPreserved _ _›
  sym_steps 2; sym_bind_regs r3444
  have hsimd_3444 : SimdV10To15Eq rb0 r3444 :=
    b14_simd_after_call (b14_simd_after_call hsimd_1d0c hcsMc) hcsSet
  b14_exit3_to ctx 0x3444#64
  -- Forget dead stack slots (`spF + 0x78`, `0x98`, `0xb8`, `0xc0`, `0x2b0`, `0x3c0..0x3e8`, `0xab0`)
  refine reaches_forget_u64 (spF + 0x78#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x98#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xb8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xc0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x3c0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x3cc#64) 1 rfl (by (try dsimp only [ptsToU8]); sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x3d0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x3d8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x3e0#64) _ (by sep_frame; exact Entails.rfl) ?_
  sep_rw [
    forget_ptsTo_len (spF + 0x2b0#64) tail16Ok 16 htail16Ok,
    forget_ptsTo_len (spF + 0xab0#64) ssBs344 344 hss344,
    uninit_merge_off spF 0x78 8 0x18 0x80 0x20,
    uninit_merge_off spF 0x78 0x20 8 0x98 0x28,
    uninit_merge_off spF 0x78 0x28 0x18 0xa0 0x40,
    uninit_merge_off spF 0x78 0x40 8 0xb8 0x48,
    uninit_merge_off spF 0x78 0x48 8 0xc0 0x50,
    uninit_merge_off spF 0x2b0 16 0x100 0x2c0 0x110,
    uninit_merge_off spF 0x2b0 0x110 8 0x3c0 0x118,
    uninit_merge_off spF 0x2b0 0x118 4 0x3c8 0x11c,
    uninit_merge_off spF 0x2b0 0x11c 1 0x3cc 0x11d,
    uninit_merge_off spF 0x2b0 0x11d 3 0x3cd 0x120,
    uninit_merge_off spF 0x2b0 0x120 8 0x3d0 0x128,
    uninit_merge_off spF 0x2b0 0x128 8 0x3d8 0x130,
    uninit_merge_off spF 0x2b0 0x130 8 0x3e0 0x138,
    uninit_merge_off spF 0x400 344 0x558 0x558 0x6b0,
    uninit_merge_off spF 0x400 0x6b0 344 0xab0 0x808,
    uninit_merge_off spF 0x400 0x808 0x88 0xc08 0x890
  ]
  exact Reaches.mono_pre
    (by dsimp only [spF, resultOkNeg2Word, ptsToU64]; sep_perm)
    (hcont r3444 pa1 sa1 np' tp' rfl rfl rfl rfl rfl rfl rfl hsimd_3444 (by omega) (by omega))

/-! ## 4. Stages 4a & 4b: `save_identity`, `mark_kyber_pre_key_used`, `opk = none`, `store_session`, & Return -/

set_option maxHeartbeats 1600000 in
/-- Stage 4a (`+0x3444 -> +0x034c`): skips empty `errs` drop, stages `pt` at `a.futPtr + 0x280`,
calls `save_identity` + poll + drop, copies `pko20` to `a.futPtr + 0x2ac`, calls
`mark_kyber_pre_key_used` + poll (jumping to `+0x034c`), and keeps `a.futPtr + 0x2ac = 0#32`
(`opk = none`) live for Stage 4b. -/
private theorem b14_stage4a_save_id_mark_kpk_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpArgs) {abortEnv Frame : SepProp}
    (sdeps : CliExtStoresSpqr onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps cliStoresSpqrOps abortEnv)
    {rb0 r3444 : MachineRegs} {rem pa sa : Nat} {dqCt dqR dqFs : Dfrac}
    {entries : FsPath → Option FsEntry} {pm : PreKeySignalMessage} {kp : KyberPayload}
    {innerAddrs : Option (List (BitVec 8))} {rName : List (BitVec 8)} {rDev : BitVec 8}
    {chIdPeers chKpkOt chKpkLr chKpkOt' chKpkLr' : DirChanges}
    {pko20 pt : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmdp : ctx ⊢ CodeAtomLoaded bug14MdpAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl)
    (ha : B14MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3328 ≤ rb0.sp.toNat)
    (hrem : 128 + m.mallocStackNeed + m.freeStackNeed + cliStoresSpqrOps.pollStack ≤ rem)
    (hrn : rName.length ≤ 8180) (hch_peers : chIdPeers.length ≤ 64)
    (hch_ot : chKpkOt.length ≤ 64) (hch_lr : chKpkLr.length ≤ 64)
    (hv_peers : DirValidRead entries identitiesDirBytes chIdPeers rName)
    (hpeer : evalPeerIdentity entries chIdPeers rName = some none)
    (hv_ot : DirValidRead entries oneTimeKyberDirBytes chKpkOt (decimalBytes kp.preKeyId.toNat))
    (hv_lr_bk : DirValidRead entries lastResortKyberDirBytes chKpkLr
      (decimalBytes kp.preKeyId.toNat ++ baseKeysSuffixBytes))
    (hmark_ok : evalMarkKyberUsed entries chKpkOt chKpkLr kp.preKeyId pm.signedPreKeyId pm.baseKey =
      (true, chKpkOt', chKpkLr'))
    (hpko_match : MdpPko20Match (some (kp.preKeyId, pm.signedPreKeyId)) none pko20)
    (hpa : mallocPhysCost 32 + cliStoresSpqrOps.pollPhys +
      mallocPhysCost 32 + cliStoresSpqrOps.keyPollPhys ≤ pa)
    (hsa : mallocSlotsCost 32 + cliStoresSpqrOps.pollSlots +
      mallocSlotsCost 32 + cliStoresSpqrOps.keyPollSlots ≤ sa)
    (hr_sp : r3444.sp = rb0.sp - 0xd00#64) (hr_19 : r3444.x19 = a.futPtr)
    (hr_20 : r3444.x20 = a.pollSretPtr) (hr_23 : r3444.x23 = resultOkNeg2Word)
    (hr_25 : r3444.x25 = (rb0.sp - 0xd00#64) + 0x390#64)
    (hr_26 : r3444.x26 = a.cxPtr)
    (hr_27 : r3444.x27 = (rb0.sp - 0xd00#64) + 0x230#64)
    (hsimd : SimdV10To15Eq rb0 r3444)
    (hcont : ∀ (r034c : MachineRegs) (futK : BitVec 64) (vecBs24 tail40K : List (BitVec 8))
      (paK saK : Nat),
      r034c.sp = rb0.sp - 0xd00#64 → r034c.x19 = a.futPtr → r034c.x20 = a.pollSretPtr →
      r034c.x23 = resultOkNeg2Word → r034c.x25 = (rb0.sp - 0xd00#64) + 0x390#64 →
      r034c.x26 = a.cxPtr → r034c.x27 = (rb0.sp - 0xd00#64) + 0x230#64 →
      SimdV10To15Eq rb0 r034c →
      futK ≠ 0#64 → futK.toNat + 32 ≤ 2 ^ 64 →
      vecBs24.length = 24 → tail40K.length = 40 →
      pa - (mallocPhysCost 32 + cliStoresSpqrOps.pollPhys +
        mallocPhysCost 32 + cliStoresSpqrOps.keyPollPhys) ≤ paK →
      sa - (mallocSlotsCost 32 + cliStoresSpqrOps.pollSlots +
        mallocSlotsCost 32 + cliStoresSpqrOps.keyPollSlots) ≤ saK →
      let spF := rb0.sp - 0xd00#64
      Reaches onExit (pl.atomAddr bug14MdpAtom.id + 0x034c#64)
        (ctx ∗ regsOwn r034c ∗ StackBelow spF rem ∗
          MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
          ptsToUninit (a.futPtr + 0x250#64) 0x30 ∗
          ptsToU32 (a.futPtr + 0x280#64) .full (word32OfBytesLE vecBs24 0) ∗
          ptsToU128 (a.futPtr + 0x284#64) .full (word128OfBytesLE (vecBs24.drop 4) 0) ∗
          ptsToU32 (a.futPtr + 0x294#64) .full (word32OfBytesLE (vecBs24.drop 20) 0) ∗
          ptsToUninit (a.futPtr + 0x298#64) 0x14 ∗
          ptsToU32 (a.futPtr + 0x2ac#64) .full 0#32 ∗
          ptsToUninit (a.futPtr + 0x2b0#64) 16 ∗
          ptsToU8 (a.futPtr + 0x2c0#64) .full 0#8 ∗
          ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗
          ptsToU64 (a.futPtr + 0x2c8#64) .full futK ∗
          ptsToU64 (a.futPtr + 0x2d0#64) .full (pl.atomAddr markKyberPreKeyUsedFutVtAtom.id) ∗
          ptsToUninit (a.futPtr + 0x2d8#64) 0x500 ∗
          ptsToUninit futK 32 ∗ m.Block futK 32 ∗
          ptsToUninit spF 0x400 ∗
          ptsToU64 (spF + 0x400#64) .full resultOkNeg2Word ∗
          ptsTo (spF + 0x408#64) .full tail40K ∗
          ptsToUninit (spF + 0x430#64) 0x860 ∗
          (ptsTo (a.pollSretPtr + 8#64) .full vecBs24 -∗
            RustVecU8Own m.Block (a.pollSretPtr + 8#64) .full pt) ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
          DirOwn m.Block (a.identityStorePtr + 40#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full
            (dirUpsert chIdPeers rName pm.identityKey.publicKey.serialize) ∗
          DirOwn m.Block a.kyberPreKeyStorePtr
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full chKpkOt' ∗
          DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full chKpkLr' ∗
          fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap paK saK ∗ Frame) post) :
    let spF := rb0.sp - 0xd00#64
    Reaches onExit (pl.atomAddr bug14MdpAtom.id + 0x3444#64)
      (ctx ∗ regsOwn r3444 ∗ StackBelow spF rem ∗
        MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        ptsToUninit (a.futPtr + 0x250#64) 8 ∗
        ptsTo (a.futPtr + 0x258#64) .full pko20 ∗
        ptsToUninit (a.futPtr + 0x26c#64) 20 ∗
        ptsToUninit (a.futPtr + 0x280#64) 24 ∗
        ptsTo (a.futPtr + 0x298#64) .full pko20 ∗
        ptsToUninit (a.futPtr + 0x2ac#64) 20 ∗
        ptsToU8 (a.futPtr + 0x2c0#64) .full 0#8 ∗
        ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
        ptsToUninit spF 0x70 ∗
        ptsToU64 (spF + 0x70#64) .full a.remoteAddrPtr ∗
        ptsToUninit (spF + 0x78#64) 0x50 ∗
        ptsToU64 (spF + 0xc8#64) .full (a.ctPtr + 0xc8#64) ∗
        ptsToUninit (spF + 0xd0#64) 0x1c0 ∗
        ptsToU64 (spF + 0x290#64) .full resultOkNeg2Word ∗
        RustVecU8Own m.Block (spF + 0x298#64) .full pt ∗
        ptsToUninit (spF + 0x2b0#64) 0x138 ∗
        ptsToU64 (spF + 0x3e8#64) .full 0#64 ∗
        ptsToU64 (spF + 0x3f0#64) .full 8#64 ∗
        ptsToU64 (spF + 0x3f8#64) .full 0#64 ∗
        ptsToUninit (spF + 0x400#64) 0x890 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
        DirOwn m.Block (a.identityStorePtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block a.kyberPreKeyStorePtr
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full chKpkOt ∗
        DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full chKpkLr ∗
        fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa sa ∗ Frame) post := by
  intro spF
  have hsret_48 : a.pollSretPtr.toNat + 48 ≤ 2 ^ 64 := ha.1.2.2.1
  have hfut_bnd : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.1.2.2.2.2.2.1
  have hid80 : a.identityStorePtr.toNat + 80 ≤ 2 ^ 64 := ha.2.1
  have hkpk80 : a.kyberPreKeyStorePtr.toNat + 80 ≤ 2 ^ 64 := ha.2.2
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hsp_lt : spF.toNat + 0xc90 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have h400_al : (spF + 0x400#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h400_48 : (spF + 0x400#64).toNat + 48 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hdealloc_ok := fun ptr req pa' sa' =>
    dealloc_no_refund_in_rt_ctx m ptr req pa' sa' hplR hrt hm
  rcases hpko_match with ⟨hpko20, hpko_w0, hpko_w8, hpko_w12, hpko_w16⟩
  -- Relocate `pt` at `spF + 0x298` directly to `a.pollSretPtr + 8`
  refine reaches_apply_sub (reloc_vecU8 m.Block .full pt (spF + 0x298#64) (a.pollSretPtr + 8#64)
    (by bv_omega)) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨vecBs24, hvec24⟩
  have hvec_sp := split_vec24_4_16_4 (spF + 0x298#64) hvec24
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hvec_sp
  sep_rw [Entails.of_eq hvec_sp]
  -- Split uninit regions for `b14Win3444Atom` and `b14Win02acAtom`
  have h280_sp := ptsToUninit_eq_segments (a.futPtr + 0x280#64) [4, 16, 4]
  have h2ac_sp := ptsToUninit_eq_segments (a.futPtr + 0x2ac#64) [16, 4]
  have h2c1_sp := ptsToUninit_eq_segments (a.futPtr + 0x2c1#64) [7, 8, 8, 0x500]
  have hd0_sp := ptsToUninit_eq_segments (spF + 0xd0#64) [0x1a0, 16, 4, 12]
  have h2b0_sp := ptsToUninit_eq_segments (spF + 0x2b0#64) [0x20, 32, 4, 0xf4]
  dsimp only [UninitSegments, listNatSum] at h280_sp h2ac_sp h2c1_sp hd0_sp h2b0_sp
  simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd, sepConj_emp] at h280_sp h2ac_sp h2c1_sp hd0_sp h2b0_sp
  sep_rw [Entails.of_eq h280_sp, Entails.of_eq h2ac_sp, Entails.of_eq h2c1_sp,
    Entails.of_eq hd0_sp, Entails.of_eq h2b0_sp,
    ← uninit_merge_off spF 0x400 48 0x860 0x430 0x890]
  -- 1. `b14Win3444Atom` (`+0x3444 -> +0x0060`): stage `pt`, call `save_identity`
  have hp98 := ptsToU64_pair_eq (a.futPtr + 0x98#64) a.identityStorePtr (pl.atomAddr identityStoreVtAtom.id)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp98
  dsimp only [MdpArgsBlock]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [Entails.of_eq hp98]
  refine reaches_pers_extract (b14_vt_save_id hvt) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_sub bug14MdpAtom b14Win3444Atom 0x3444 0 hmdp hno_ven b14Win3444Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub3444 _ => ?_
  have _ := hsub3444
  rw [regs_eq_of_fields r3444
    { r3444 with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr,
                 x23 := resultOkNeg2Word, x25 := spF + 0x390#64,
                 x26 := a.cxPtr, x27 := spF + 0x230#64 }
    (hsp := hr_sp) (h19 := hr_19) (h20 := hr_20) (h23 := hr_23)
    (h25 := hr_25) (h26 := hr_26) (h27 := hr_27)]
  sym_steps to 0x84; sym_step; sym_bind_regs rCallS
  have hsimdCS : SimdV10To15Eq rb0 rCallS := simdV10To15Eq_upd hsimd
  refine reaches_blr_call (rb := rCallS) (cap := rem)
    (nextPc := (shiftAtomPl pl bug14MdpAtom.id b14Win3444Atom.id 0x3444).atomAddr b14Win3444Atom.id + 0x88#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (sdeps.save_identity_ok a.identityStorePtr a.remoteAddrPtr (a.ctPtr + 0xc8#64) pa sa))
    hspF_al rfl (by dsimp [saveIdentitySpec, boxed32Ptr3TraitSpec]; omega)
    (by dsimp only [rCallS, saveIdentitySpec, boxed32Ptr3TraitSpec]
        rw [pure_eq_emp ⟨rfl, rfl, rfl, by omega, by omega⟩, emp_sepConj]; sep_frame; exact Entails.rfl)
    fun rS1 hcsS1 => ?_
  dsimp only [saveIdentitySpec, boxed32Ptr3TraitSpec]; sym_open_inv as ⟨hvtS1⟩
  have hsimdS1 : SimdV10To15Eq rb0 rS1 := simdV10To15Eq_step hsimdCS hcsS1
  let futS := rS1.x0
  rw [regs_eq_of_fields rS1
    { rS1 with sp := spF, x1 := pl.atomAddr saveIdentityFutVtAtom.id, x19 := a.futPtr,
               x20 := a.pollSretPtr, x25 := spF + 0x390#64, x26 := a.cxPtr,
               x27 := spF + 0x230#64 }
    (hsp := hcsS1.sp_eq) (h1 := hvtS1) (h19 := hcsS1.x19_eq) (h20 := hcsS1.x20_eq)
    (h25 := hcsS1.x25_eq) (h26 := hcsS1.x26_eq) (h27 := hcsS1.x27_eq)]
  sym_steps; sym_bind_regs r0060
  have hsimd0060 : SimdV10To15Eq rb0 r0060 := simdV10To15Eq_upd hsimdS1
  b14_exit3_to ctx 0x0060#64
  -- 2. `b14Win0000Atom@0x60` (`+0x0060 -> +0x02ac`): poll `save_identity`
  dsimp only [PreKeySignalMessageOwn]; sym_open_inv as ⟨pad7Pm, hct248_p, hpad7Pm⟩
  sep_rw [b14_cliAddressOwn_split_ref m.Block a.remoteAddrPtr dqR rName rDev]
  sym_open_inv as ⟨pad7R, hpad7R⟩
  refine reaches_with_fut_vt sdeps.vt_save_identity (by sep_frame; exact Entails.rfl) ?_; dsimp only
  refine reaches_pers_extract (b14_vt_mark_kpk hvt) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_sub bug14MdpAtom b14Win0000Atom 0x0000 0x60 hmdp hno_ven b14Win0000Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub60 _ => ?_
  have _ := hsub60
  sym_steps 3; sym_step; sym_bind_regs rPollS
  have hsimdPS : SimdV10To15Eq rb0 rPollS := simdV10To15Eq_upd hsimd0060
  refine reaches_blr_call (rb := rPollS) (cap := rem)
    (nextPc := (shiftAtomPl pl bug14MdpAtom.id b14Win0000Atom.id 0x0000).atomAddr b14Win0000Atom.id + 0x70#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (sdeps.poll_save_identity_ok (spF + 0x400#64) futS a.identityStorePtr a.remoteAddrPtr
        (a.ctPtr + 0xc8#64) dqR dqCt dqFs entries chIdPeers rName rDev pm.identityKey
        (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32)))
    hspF_al rfl (by dsimp [saveIdentityPollSpec]; omega)
    (by dsimp only [rPollS, saveIdentityPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h400_al, h400_48, hid80, hrn, hch_peers, hv_peers, by omega, by omega⟩,
          emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun rS2 hcsS2 => ?_
  dsimp only [saveIdentityPollSpec]; sym_open_inv as ⟨paS, saS, hpaS, hsaS⟩
  have hsimdS2 : SimdV10To15Eq rb0 rS2 := simdV10To15Eq_step hsimdPS hcsS2
  rw [hpeer]; dsimp only [PollReadyBoolResultOwn]
  sym_open_inv as ⟨tail39S, _, hl39S⟩
  rw [show (spF + 0x400#64) + 8#64 = spF + 0x408#64 by bv_omega,
      show (spF + 0x400#64) + 9#64 = (spF + 0x408#64) + 1#64 by bv_omega]
  sep_rw [Entails.of_eq (b14_join_bool_tail40 (spF + 0x408#64) 0#8 hl39S)]
  have hbs40S_len : ((0#8 : BitVec 8) :: tail39S).length = 40 := by simp [hl39S]
  have hsp40S := split_tail40_for_exit (spF + 0x408#64) hbs40S_len
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsp40S
  sep_rw [Entails.of_eq hsp40S]
  sep_rw [b14_cliAddressOwn_of_ref m.Block a.remoteAddrPtr dqR rName rDev hpad7R]
  refine reaches_bupd_sub
    (boxedFut32Ptr3_to_raw m.Block futS a.identityStorePtr a.remoteAddrPtr (a.ctPtr + 0xc8#64) 1#8)
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨hfutS_nz, _, hfutS_32⟩
  rw [regs_eq_of_fields rS2
    { rS2 with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr,
               x25 := spF + 0x390#64, x26 := a.cxPtr, x27 := spF + 0x230#64 }
    (hsp := hcsS2.sp_eq) (h19 := hcsS2.x19_eq) (h20 := hcsS2.x20_eq)
    (h25 := hcsS2.x25_eq) (h26 := hcsS2.x26_eq) (h27 := hcsS2.x27_eq)]
  sym_steps 3; sym_bind_regs r02ac
  have hsimd02ac : SimdV10To15Eq rb0 r02ac := simdV10To15Eq_upd hsimdS2
  b14_exit3_to ctx 0x02ac#64
  -- 3. `b14Win02acAtom` (`+0x02ac -> +0x0160`): drop `futS`, copy `pko20`, call `mark_kpk`
  refine reaches_with_fut_vt sdeps.vt_save_identity (by sep_frame; exact Entails.rfl) ?_; dsimp only
  refine reaches_pers_extract (b14_vt_mark_kpk hvt) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_sub bug14MdpAtom b14Win02acAtom 0x02ac 0 hmdp hno_ven b14Win02acAtom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub02ac hven02ac => ?_
  have _ := hsub02ac; have _ := hven02ac b14Win02acAtom.id 0x40
  sym_steps to 0x24; sym_bind_regs rPreDS
  have hsimdPreDS : SimdV10To15Eq rb0 rPreDS := simdV10To15Eq_upd hsimd02ac
  have hjoinDS : ∀ rDS : MachineRegs, CalleeSavedPreserved rPreDS rDS →
      Reaches onExit ((shiftAtomPl pl bug14MdpAtom.id b14Win02acAtom.id 0x02ac).atomAddr b14Win02acAtom.id + 0x30#64)
        (CodeAtomLoaded b14Win02acAtom (shiftAtomPl pl bug14MdpAtom.id b14Win02acAtom.id 0x02ac) ∗
          ctx ∗ regsOwn rDS ∗ StackBelow spF rem ∗
          ptsToU64 (pl.atomAddr saveIdentityFutVtAtom.id) .discarded (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id) ∗
          ptsToU64 (pl.atomAddr saveIdentityFutVtAtom.id + 8#64) .discarded 32#64 ∗
          ptsToU64 (pl.atomAddr saveIdentityFutVtAtom.id + 16#64) .discarded 8#64 ∗
          ptsToU64 (pl.atomAddr saveIdentityFutVtAtom.id + 24#64) .discarded (pl.atomAddr saveIdentityPollAtom.id) ∗
          ptsToU64 (pl.atomAddr kyberPreKeyStoreVtAtom.id + 40#64) .discarded (pl.symAddr markKyberPreKeyUsedSym) ∗
          ptsToUninit futS 32 ∗ m.Block futS 32 ∗ m.Heap paS saS ∗
          ptsToU64 (a.futPtr + 0x70#64) .full a.ctPtr ∗
          ptsToU64 (a.futPtr + 0x78#64) .full a.remoteAddrPtr ∗
          ptsToU64 (a.futPtr + 0x80#64) .full a.localAddrPtr ∗
          ptsToU64 (a.futPtr + 0x88#64) .full a.sessionStorePtr ∗
          ptsToU64 (a.futPtr + 0x90#64) .full (pl.atomAddr sessionStoreVtAtom.id) ∗
          ptsTo (a.futPtr + 0x98#64) .full (leBytes64 a.identityStorePtr ++ leBytes64 (pl.atomAddr identityStoreVtAtom.id)) ∗
          ptsToU64 (a.futPtr + 0xa8#64) .full a.preKeyStorePtr ∗
          ptsToU64 (a.futPtr + 0xb0#64) .full (pl.atomAddr preKeyStoreVtAtom.id) ∗
          ptsToU64 (a.futPtr + 0xb8#64) .full a.signedPreKeyStorePtr ∗
          ptsToU64 (a.futPtr + 0xc0#64) .full (pl.atomAddr signedPreKeyStoreVtAtom.id) ∗
          ptsToU64 (a.futPtr + 0xc8#64) .full a.kyberPreKeyStorePtr ∗
          ptsToU64 (a.futPtr + 0xd0#64) .full (pl.atomAddr kyberPreKeyStoreVtAtom.id) ∗
          ptsToU64 (a.futPtr + 0xd8#64) .full a.csprngPtr ∗
          ptsToUninit (a.futPtr + 0x250#64) 8 ∗
          ptsTo (a.futPtr + 0x258#64) .full pko20 ∗
          ptsToUninit (a.futPtr + 0x26c#64) 20 ∗
          ptsToU32 (a.futPtr + 0x280#64) .full (word32OfBytesLE vecBs24 0) ∗
          ptsToU128 (a.futPtr + 0x284#64) .full (word128OfBytesLE (vecBs24.drop 4) 0) ∗
          ptsToU32 (a.futPtr + 0x294#64) .full (word32OfBytesLE (vecBs24.drop 20) 0) ∗
          ptsTo (a.futPtr + 0x298#64) .full pko20 ∗
          ptsToUninit (a.futPtr + 0x2ac#64) 16 ∗
          ptsToUninit (a.futPtr + 0x2bc#64) 4 ∗
          ptsToU8 (a.futPtr + 0x2c0#64) .full 0#8 ∗
          ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗
          ptsToU64 (a.futPtr + 0x2c8#64) .full futS ∗
          ptsToU64 (a.futPtr + 0x2d0#64) .full (pl.atomAddr saveIdentityFutVtAtom.id) ∗
          ptsToUninit (a.futPtr + 0x2d8#64) 0x500 ∗
          ptsToUninit spF 0x70 ∗
          ptsToU64 (spF + 0x70#64) .full a.remoteAddrPtr ∗
          ptsToUninit (spF + 0x78#64) 0x50 ∗
          ptsToU64 (spF + 0xc8#64) .full (a.ctPtr + 0xc8#64) ∗
          ptsToUninit (spF + 0xd0#64) 0x1a0 ∗
          ptsToU128 (spF + 0x270#64) .full (word128OfBytesLE (vecBs24.drop 4) 0) ∗
          ptsToU32 (spF + 0x280#64) .full (word32OfBytesLE (vecBs24.drop 20) 0) ∗
          ptsToUninit (spF + 0x284#64) 12 ∗
          ptsToU64 (spF + 0x290#64) .full resultOkNeg2Word ∗
          ptsToU32 (spF + 0x298#64) .full (word32OfBytesLE vecBs24 0) ∗
          ptsToU128 (spF + 0x29c#64) .full (word128OfBytesLE (vecBs24.drop 4) 0) ∗
          ptsToU32 (spF + 0x2ac#64) .full (word32OfBytesLE (vecBs24.drop 20) 0) ∗
          ptsToUninit (spF + 0x2b0#64) 0x20 ∗
          ptsTo (spF + 0x2d0#64) .full
            (leBytes128 (word128OfBytesLE (((0#8 : BitVec 8) :: tail39S).drop 4) 0) ++
              leBytes128 (word128OfBytesLE (((0#8 : BitVec 8) :: tail39S).drop 20) 0)) ∗
          ptsToU32 (spF + 0x2f0#64) .full (word32OfBytesLE (((0#8 : BitVec 8) :: tail39S).drop 36) 0) ∗
          ptsToUninit (spF + 0x2f4#64) 0xf4 ∗
          ptsToU64 (spF + 0x3e8#64) .full 0#64 ∗
          ptsToU64 (spF + 0x3f0#64) .full 8#64 ∗
          ptsToU64 (spF + 0x3f8#64) .full 0#64 ∗
          ptsToU64 (spF + 0x400#64) .full resultOkNeg2Word ∗
          ptsToU32 (spF + 0x408#64) .full (word32OfBytesLE ((0#8 : BitVec 8) :: tail39S) 0) ∗
          ptsToU128 (spF + 0x40c#64) .full (word128OfBytesLE (((0#8 : BitVec 8) :: tail39S).drop 4) 0) ∗
          ptsToU128 (spF + 0x41c#64) .full (word128OfBytesLE (((0#8 : BitVec 8) :: tail39S).drop 20) 0) ∗
          ptsToU32 (spF + 0x42c#64) .full (word32OfBytesLE (((0#8 : BitVec 8) :: tail39S).drop 36) 0) ∗
          ptsToUninit (spF + 0x430#64) 0x860 ∗
          (ptsTo (a.pollSretPtr + 8#64) .full vecBs24 -∗
            RustVecU8Own m.Block (a.pollSretPtr + 8#64) .full pt) ∗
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
          CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
          DirOwn m.Block (a.identityStorePtr + 40#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full
            (dirUpsert chIdPeers rName pm.identityKey.publicKey.serialize) ∗
          DirOwn m.Block a.kyberPreKeyStorePtr
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full chKpkOt ∗
          DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full chKpkLr ∗
          fdCredit 1 ∗ fsEntries dqFs entries ∗ Frame) post := by
    intro rDS hcsDS
    have hsimdDS : SimdV10To15Eq rb0 rDS := simdV10To15Eq_step hsimdPreDS hcsDS
    rw [regs_eq_of_fields rDS
      { rDS with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr,
                 x21 := futS, x23 := resultOkNeg2Word,
                 x24 := pl.atomAddr saveIdentityFutVtAtom.id,
                 x25 := spF + 0x390#64, x26 := a.cxPtr, x27 := spF + 0x230#64 }
      (hsp := hcsDS.sp_eq) (h19 := hcsDS.x19_eq) (h20 := hcsDS.x20_eq) (h21 := hcsDS.x21_eq)
      (h23 := hcsDS.x23_eq) (h24 := hcsDS.x24_eq) (h25 := hcsDS.x25_eq) (h26 := hcsDS.x26_eq)
      (h27 := hcsDS.x27_eq)]
    have hfree_rem : m.freeStackNeed ≤ rem := by omega
    sym_steps to 0x40
    sym_call (liftSubSymOk bug14MdpAtom.id b14Win02acAtom 0x02ac (hdealloc_ok futS 32 paS saS))
    have hcsDeS := ‹CalleeSavedPreserved _ _›
    -- Inspect `pko20[0] = 0 ≠ 2`, copy `pko20` to `a.futPtr + 0x2ac`, call `mark_kpk`
    have hpko_w5 := b14_split_pko20_words5 (a.futPtr + 0x298#64) hpko20
    have hpko_16 := b14_split_pko20_16_4 (a.futPtr + 0x298#64) hpko20
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpko_w5 hpko_16
    sep_rw [Entails.of_eq hpko_w5]
    rw [hpko_w0]
    sym_steps to 0x58
    rw [← hpko_w0]
    sep_rw [Entails.of_eq hpko_w5.symm, Entails.of_eq hpko_16]
    sym_steps to 0x6c
    have hpko_dst_w4 := b14_split_pko16_words4 (a.futPtr + 0x2ac#64) hpko20
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpko_dst_w4
    sep_rw [Entails.of_eq hpko_dst_w4]
    rw [hpko_w0, hpko_w8, hpko_w12, hpko_w16]
    have hpc8 := ptsToU64_pair_eq (a.futPtr + 0xc8#64) a.kyberPreKeyStorePtr (pl.atomAddr kyberPreKeyStoreVtAtom.id)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpc8
    sep_rw [Entails.of_eq hpc8]
    sym_steps to 0x90; sym_step; sym_bind_regs rCallK
    have hsimdCK : SimdV10To15Eq rb0 rCallK := b14_simd_after_call hsimdDS hcsDeS
    refine reaches_blr_call (rb := rCallK) (cap := rem)
      (nextPc := (shiftAtomPl pl bug14MdpAtom.id b14Win02acAtom.id 0x02ac).atomAddr b14Win02acAtom.id + 0x94#64)
      (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
        (sdeps.mark_kpk_ok a.kyberPreKeyStorePtr (a.ctPtr + 0xa8#64) kp.preKeyId pm.signedPreKeyId paS saS))
      hspF_al rfl (by dsimp [markKyberPreKeyUsedSpec]; omega)
      (by dsimp only [rCallK, markKyberPreKeyUsedSpec]
          have ht1 : (BitVec.zeroExtend 64 kp.preKeyId).truncate 32 = kp.preKeyId := by bv_omega
          have ht2 : (BitVec.zeroExtend 64 pm.signedPreKeyId).truncate 32 = pm.signedPreKeyId := by bv_omega
          rw [pure_eq_emp ⟨rfl, ht1, ht2, rfl, by omega, by omega⟩, emp_sepConj]
          sep_frame; exact Entails.rfl)
      fun rK1 hcsK1 => ?_
    dsimp only [markKyberPreKeyUsedSpec]; sym_open_inv as ⟨hvtK1⟩
    have hsimdK1 : SimdV10To15Eq rb0 rK1 := simdV10To15Eq_step hsimdCK hcsK1
    let futK := rK1.x0
    rw [regs_eq_of_fields rK1
      { rK1 with sp := spF, x1 := pl.atomAddr markKyberPreKeyUsedFutVtAtom.id, x19 := a.futPtr,
                 x20 := a.pollSretPtr, x25 := spF + 0x390#64, x26 := a.cxPtr,
                 x27 := spF + 0x230#64 }
      (hsp := hcsK1.sp_eq) (h1 := hvtK1) (h19 := hcsK1.x19_eq) (h20 := hcsK1.x20_eq)
      (h25 := hcsK1.x25_eq) (h26 := hcsK1.x26_eq) (h27 := hcsK1.x27_eq)]
    sym_steps; sym_bind_regs r0160
    have hsimd0160 : SimdV10To15Eq rb0 r0160 := simdV10To15Eq_upd hsimdK1
    b14_exit3_to ctx 0x0160#64
    -- 4. `b14Win0160Atom` (`+0x0160 -> +0x034c`): poll `mark_kyber_pre_key_used`, clean scratch
    have hpko_16' : ptsTo (a.futPtr + 0x298#64) .full pko20 =
        (ptsToU128 (a.futPtr + 0x298#64) .full (word128OfBytesLE pko20 0) ∗
          ptsToU32 (a.futPtr + 0x2a8#64) .full pm.signedPreKeyId) := by
      rw [← hpko_w16]; exact hpko_16
    sep_rw [Entails.of_eq hpko_16'.symm, Entails.of_eq hp98.symm, Entails.of_eq hpc8.symm]
    refine reaches_forget_ptsTo_len (a.futPtr + 0x258#64) 20 hpko20 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (a.futPtr + 0x298#64) 20 hpko20 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (a.futPtr + 0x2b0#64) 4 rfl (by (try dsimp only [ptsToU32]); sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (a.futPtr + 0x2b4#64) 4 rfl (by (try dsimp only [ptsToU32]); sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (a.futPtr + 0x2b8#64) 4 rfl (by (try dsimp only [ptsToU32]); sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (a.futPtr + 0x2bc#64) 4 rfl (by (try dsimp only [ptsToU32]); sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x70#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0xc8#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (spF + 0x270#64) 16 rfl (by (try dsimp only [ptsToU128]); sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (spF + 0x280#64) 4 rfl (by (try dsimp only [ptsToU32]); sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x290#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (spF + 0x298#64) 4 rfl (by (try dsimp only [ptsToU32]); sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (spF + 0x29c#64) 16 rfl (by (try dsimp only [ptsToU128]); sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (spF + 0x2ac#64) 4 rfl (by (try dsimp only [ptsToU32]); sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_at (spF + 0x2d0#64) 32 ?_ (hlen := by simp)
    refine reaches_forget_ptsTo_len (spF + 0x2f0#64) 4 rfl (by (try dsimp only [ptsToU32]); sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x3e8#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x3f0#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x3f8#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x400#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (spF + 0x408#64) 4 rfl (by (try dsimp only [ptsToU32]); sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (spF + 0x40c#64) 16 rfl (by (try dsimp only [ptsToU128]); sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (spF + 0x41c#64) 16 rfl (by (try dsimp only [ptsToU128]); sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (spF + 0x42c#64) 4 rfl (by (try dsimp only [ptsToU32]); sep_frame; exact Entails.rfl) ?_
    sep_rw [
      uninit_merge_off a.futPtr 0x250 8 20 0x258 0x1c,
      uninit_merge_off a.futPtr 0x250 0x1c 20 0x26c 0x30,
      uninit_merge_off a.futPtr 0x2b0 4 4 0x2b4 8,
      uninit_merge_off a.futPtr 0x2b0 8 4 0x2b8 12,
      uninit_merge_off a.futPtr 0x2b0 12 4 0x2bc 16,
      uninit_merge spF 0x70 8 0x78,
      uninit_merge spF 0x78 0x50 0xc8,
      uninit_merge spF 0xc8 8 0xd0,
      uninit_merge spF 0xd0 0x1a0 0x270,
      uninit_merge spF 0x270 16 0x280,
      uninit_merge spF 0x280 4 0x284,
      uninit_merge spF 0x284 12 0x290,
      uninit_merge spF 0x290 8 0x298,
      uninit_merge spF 0x298 4 0x29c,
      uninit_merge spF 0x29c 16 0x2ac,
      uninit_merge spF 0x2ac 4 0x2b0,
      uninit_merge spF 0x2b0 0x20 0x2d0,
      uninit_merge spF 0x2d0 32 0x2f0,
      uninit_merge spF 0x2f0 4 0x2f4,
      uninit_merge spF 0x2f4 0xf4 0x3e8,
      uninit_merge spF 0x3e8 8 0x3f0,
      uninit_merge spF 0x3f0 8 0x3f8,
      uninit_merge spF 0x3f8 8 0x400,
      uninit_merge_off spF 0x400 8 4 0x408 12,
      uninit_merge_off spF 0x400 12 16 0x40c 28,
      uninit_merge_off spF 0x400 28 16 0x41c 44,
      uninit_merge_off spF 0x400 44 4 0x42c 48
    ]
    refine reaches_with_fut_vt sdeps.vt_mark_kpk (by sep_frame; exact Entails.rfl) ?_; dsimp only
    refine reaches_with_sub bug14MdpAtom b14Win0160Atom 0x0160 0 hmdp hno_ven b14Win0160Atom_ok rfl
      (by sep_frame; exact Entails.rfl) fun hsub160 _ => ?_
    have _ := hsub160
    sym_steps 3; sym_step; sym_bind_regs rPollK
    have hsimdPK : SimdV10To15Eq rb0 rPollK := simdV10To15Eq_upd hsimd0160
    refine reaches_blr_call (rb := rPollK) (cap := rem)
      (nextPc := (shiftAtomPl pl bug14MdpAtom.id b14Win0160Atom.id 0x0160).atomAddr b14Win0160Atom.id + 0x10#64)
      (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
        (sdeps.poll_mark_kpk_ok (spF + 0x400#64) futK a.kyberPreKeyStorePtr (a.ctPtr + 0xa8#64)
          kp.preKeyId pm.signedPreKeyId dqCt dqFs entries chKpkOt chKpkLr pm.baseKey
          (paS - mallocPhysCost 32) (saS - mallocSlotsCost 32)))
      hspF_al rfl (by dsimp [markKyberPreKeyUsedPollSpec]; omega)
      (by dsimp only [rPollK, markKyberPreKeyUsedPollSpec]
          rw [pure_eq_emp ⟨rfl, rfl, h400_al, h400_48, hkpk80, hch_ot, hch_lr, hv_ot, hv_lr_bk,
            by omega, by omega⟩, emp_sepConj]
          sep_frame; exact Entails.rfl)
      fun rK2 hcsK2 => ?_
    dsimp only [markKyberPreKeyUsedPollSpec]
    sym_open_inv as ⟨paK, saK, hpaK, hsaK⟩
    rw [hmark_ok]; dsimp only [PollReadyUnitResultOwn]; simp only [↓reduceIte]
    sym_open_inv as ⟨tail40K, _, ht40K⟩
    have hsimdK2 : SimdV10To15Eq rb0 rK2 := simdV10To15Eq_step hsimdPK hcsK2
    refine reaches_bupd_sub
      (boxedFut32MarkKyber_to_raw m.Block futK a.kyberPreKeyStorePtr (a.ctPtr + 0xa8#64)
        kp.preKeyId pm.signedPreKeyId 1#8)
      (by sep_frame; exact Entails.rfl) ?_
    dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨hfutK_nz, _, hfutK_32⟩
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
      dsimp only [PreKeySignalMessageOwn]
      refine Entails.trans ?_ (sepExists_intro _ pad7Pm)
      exact pure_sepConj_intro_left ⟨hct248_p, hpad7Pm⟩ (by sep_perm)
    refine reaches_apply_sub hrepack_pm (by sep_frame; exact Entails.rfl) ?_
    rw [show (spF + 0x400#64) + 8#64 = spF + 0x408#64 by bv_omega]
    rw [regs_eq_of_fields rK2
      { rK2 with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr,
                 x25 := spF + 0x390#64, x26 := a.cxPtr, x27 := spF + 0x230#64 }
      (hsp := hcsK2.sp_eq) (h19 := hcsK2.x19_eq) (h20 := hcsK2.x20_eq)
      (h25 := hcsK2.x25_eq) (h26 := hcsK2.x26_eq) (h27 := hcsK2.x27_eq)]
    sym_steps; sym_bind_regs r034c
    have hsimd034c : SimdV10To15Eq rb0 r034c := simdV10To15Eq_upd hsimdK2
    b14_exit3_to ctx 0x034c#64
    exact Reaches.mono_pre
      (by dsimp only [MdpArgsBlock, spF, resultOkNeg2Word, ptsToU64, ptsToU32, ptsToU128, ptsToU8]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel)
      (hcont r034c futK vecBs24 tail40K paK saK rfl rfl rfl rfl rfl rfl rfl
        hsimd034c hfutK_nz hfutK_32 hvec24 ht40K (by omega) (by omega))
  sym_branch hdzS
  · exact Reaches.mono_pre (by dsimp only [ptsToU64, ptsToU32, ptsToU128, ptsToU8]; sep_cancel)
      (hjoinDS rPreDS cs_of_fields)
  · sym_steps 1; sym_step; sym_bind_regs rCallDS
    have hcsPreDS : CalleeSavedPreserved rPreDS rCallDS := cs_of_fields
    exact reaches_blr_call (rb := rCallDS) (cap := rem)
      (nextPc := (shiftAtomPl pl bug14MdpAtom.id b14Win02acAtom.id 0x02ac).atomAddr b14Win02acAtom.id + 0x30#64)
      (AbiCallOk.mono_ctx (sepConj_elim_right _ _) sdeps.fut_drop_noop_ok)
      hspF_al rfl (by dsimp [noopRetSpec]; omega)
      (by dsimp only [noopRetSpec]; sep_frame; exact Entails.rfl)
      fun rDS hcsDS => Reaches.mono_pre
        (by dsimp only [noopRetSpec, rCallDS, ptsToU64, ptsToU32, ptsToU128, ptsToU8]; sep_cancel)
        (hjoinDS rDS (CalleeSavedPreserved.trans hcsPreDS hcsDS))

set_option maxHeartbeats 1600000 in
/-- Stage 4b (`+0x034c -> ret`): drops `mark_kpk` future, skips `remove_pre_key` (`a.futPtr + 0x2ac = 0#32`),
calls `store_session` + poll + drop, runs `drop_glue<SessionStructure>`, drops empty `prev`, and returns
`Poll::Ready(Ok(pt))`. -/
private theorem b14_stage4b_store_and_ret_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpArgs) {abortEnv Frame Out : SepProp}
    (sdeps : CliExtStoresSpqr onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps cliStoresSpqrOps abortEnv)
    {rb0 r034c : MachineRegs} {rem pa sa : Nat} {futK : BitVec 64}
    {dqR : Dfrac} {rName : List (BitVec 8)} {rDev : BitVec 8}
    {chSess : DirChanges} {sd'' : ProtoSessionData}
    {pt vecBs24 tail40K serBs : List (BitVec 8)}
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmdp : ctx ⊢ CodeAtomLoaded bug14MdpAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl)
    (hdrop_ss : ∀ ptr sd pa' sa',
      AbiCallOk onExit (pl.atomAddr bug14DropSsId) ctx
        (dropGlueSessionStructureSpec m.Heap m.Block ptr sd pa' sa' m.freeStackNeed))
    (ha : B14MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3328 ≤ rb0.sp.toNat)
    (hrem : 128 + m.mallocStackNeed + m.freeStackNeed + cliStoresSpqrOps.pollStack ≤ rem)
    (hrn : rName.length ≤ 8180) (hch_sess : chSess.length ≤ 64)
    (hser_bnd : cliStoresSpqrOps.sessSerBounded [] (some sd''))
    (hser_ok : cliStoresSpqrOps.sessEnc [] (some sd'') = some serBs)
    (hfutK_nz : futK ≠ 0#64) (_hfutK_32 : futK.toNat + 32 ≤ 2 ^ 64)
    (hvec24 : vecBs24.length = 24) (ht40K : tail40K.length = 40)
    (hpa : mallocPhysCost 32 + cliStoresSpqrOps.sessPollPhys ≤ pa)
    (hsa : mallocSlotsCost 32 + cliStoresSpqrOps.sessPollSlots ≤ sa)
    (hr_sp : r034c.sp = rb0.sp - 0xd00#64) (hr_19 : r034c.x19 = a.futPtr)
    (hr_20 : r034c.x20 = a.pollSretPtr) (hr_23 : r034c.x23 = resultOkNeg2Word)
    (hr_25 : r034c.x25 = (rb0.sp - 0xd00#64) + 0x390#64)
    (hr_26 : r034c.x26 = a.cxPtr)
    (hr_27 : r034c.x27 = (rb0.sp - 0xd00#64) + 0x230#64)
    (hsimd : SimdV10To15Eq rb0 r034c)
    (hout : ∀ paFin saFin,
      pa - (mallocPhysCost 32 + cliStoresSpqrOps.sessPollPhys) ≤ paFin →
      sa - (mallocSlotsCost 32 + cliStoresSpqrOps.sessPollSlots) ≤ saFin →
      (PollReadyVecResultOwn m.Block a.pollSretPtr (some pt) ∗
        ptsToUninit a.futPtr 0x2c0 ∗ ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
        ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
        DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full
          (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗
        m.Heap paFin saFin ∗ Frame) ⊢ Out) :
    let spF := rb0.sp - 0xd00#64
    Reaches onExit (pl.atomAddr bug14MdpAtom.id + 0x034c#64)
      (ctx ∗ regsOwn r034c ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
        ptsToUninit a.futPtr 0x70 ∗
        MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd'') ∗
        ptsToUninit (a.futPtr + 0x250#64) 0x30 ∗
        ptsToU32 (a.futPtr + 0x280#64) .full (word32OfBytesLE vecBs24 0) ∗
        ptsToU128 (a.futPtr + 0x284#64) .full (word128OfBytesLE (vecBs24.drop 4) 0) ∗
        ptsToU32 (a.futPtr + 0x294#64) .full (word32OfBytesLE (vecBs24.drop 20) 0) ∗
        ptsToUninit (a.futPtr + 0x298#64) 0x14 ∗
        ptsToU32 (a.futPtr + 0x2ac#64) .full 0#32 ∗
        ptsToUninit (a.futPtr + 0x2b0#64) 16 ∗
        ptsToU8 (a.futPtr + 0x2c0#64) .full 0#8 ∗
        ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗
        ptsToU64 (a.futPtr + 0x2c8#64) .full futK ∗
        ptsToU64 (a.futPtr + 0x2d0#64) .full (pl.atomAddr markKyberPreKeyUsedFutVtAtom.id) ∗
        ptsToUninit (a.futPtr + 0x2d8#64) 0x500 ∗
        ptsToUninit futK 32 ∗ m.Block futK 32 ∗
        ptsToUninit spF 0x400 ∗
        ptsToU64 (spF + 0x400#64) .full resultOkNeg2Word ∗
        ptsTo (spF + 0x408#64) .full tail40K ∗
        ptsToUninit (spF + 0x430#64) 0x860 ∗
        MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
        (ptsTo (a.pollSretPtr + 8#64) .full vecBs24 -∗
          RustVecU8Own m.Block (a.pollSretPtr + 8#64) .full pt) ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
        DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        m.Heap pa sa ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 3328) ∗ Out) := by
  intro spF
  have hfut_bnd : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.1.2.2.2.2.2.1
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hsp_lt : spF.toNat + 0xc90 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have h400_al : (spF + 0x400#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h400_48 : (spF + 0x400#64).toNat + 48 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hfree_rem : m.freeStackNeed ≤ rem := by omega
  have hdealloc_ok := fun ptr req pa' sa' =>
    dealloc_no_refund_in_rt_ctx m ptr req pa' sa' hplR hrt hm
  -- Split `spF + 0..0x400` and `tail40K` for `b14Win034cAtom`
  have hsp0_sp := ptsToUninit_eq_segments spF [0x300, 32, 4, 0x3c, 32, 4, 0xc, 16, 4, 16, 0x4c]
  dsimp only [UninitSegments, listNatSum] at hsp0_sp
  simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd, sepConj_emp] at hsp0_sp
  have h40K_sp := split_tail40_for_exit (spF + 0x408#64) ht40K
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h40K_sp
  sep_rw [Entails.of_eq hsp0_sp, Entails.of_eq h40K_sp]
  have hp88 := ptsToU64_pair_eq (a.futPtr + 0x88#64) a.sessionStorePtr (pl.atomAddr sessionStoreVtAtom.id)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp88
  dsimp only [MdpArgsBlock]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [Entails.of_eq hp88]
  -- 1. `b14Win034cAtom` (`+0x034c -> +0x04f4`): drop `futK`, skip `remove_pre_key`, `store_session`, `drop_ss`
  refine reaches_with_fut_vt sdeps.vt_mark_kpk (by sep_frame; exact Entails.rfl) ?_; dsimp only
  refine reaches_with_fut_vt sdeps.vt_store_session (by sep_frame; exact Entails.rfl) ?_; dsimp only
  refine reaches_pers_extract (b14_vt_store_session hvt) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_sub bug14MdpAtom b14Win034cAtom 0x034c 0 hmdp hno_ven b14Win034cAtom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub034c hven034c => ?_
  have _ := hsub034c; have _ := hven034c b14Win034cAtom.id 0x40
  have _ := hven034c b14Win034cAtom.id 0xf8; have _ := hven034c b14Win034cAtom.id 0x12c
  rw [regs_eq_of_fields r034c
    { r034c with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr,
                 x23 := resultOkNeg2Word, x25 := spF + 0x390#64,
                 x26 := a.cxPtr, x27 := spF + 0x230#64 }
    (hsp := hr_sp) (h19 := hr_19) (h20 := hr_20) (h23 := hr_23)
    (h25 := hr_25) (h26 := hr_26) (h27 := hr_27)]
  sym_steps to 0x24; sym_bind_regs rPreDK
  have hsimdPreDK : SimdV10To15Eq rb0 rPreDK := simdV10To15Eq_upd hsimd
  have hjoinDK : ∀ rDK : MachineRegs, CalleeSavedPreserved rPreDK rDK →
      Reaches onExit ((shiftAtomPl pl bug14MdpAtom.id b14Win034cAtom.id 0x034c).atomAddr b14Win034cAtom.id + 0x30#64)
        (CodeAtomLoaded b14Win034cAtom (shiftAtomPl pl bug14MdpAtom.id b14Win034cAtom.id 0x034c) ∗
          ctx ∗ regsOwn rDK ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
          ptsToU64 (pl.atomAddr markKyberPreKeyUsedFutVtAtom.id) .discarded (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id) ∗
          ptsToU64 (pl.atomAddr markKyberPreKeyUsedFutVtAtom.id + 8#64) .discarded 32#64 ∗
          ptsToU64 (pl.atomAddr markKyberPreKeyUsedFutVtAtom.id + 16#64) .discarded 8#64 ∗
          ptsToU64 (pl.atomAddr markKyberPreKeyUsedFutVtAtom.id + 24#64) .discarded (pl.atomAddr markKyberPreKeyUsedPollAtom.id) ∗
          ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id) .discarded (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id) ∗
          ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id + 8#64) .discarded 32#64 ∗
          ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id + 16#64) .discarded 8#64 ∗
          ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id + 24#64) .discarded (pl.atomAddr storeSessionPollAtom.id) ∗
          ptsToU64 (pl.atomAddr sessionStoreVtAtom.id + 32#64) .discarded (pl.symAddr storeSessionSym) ∗
          ptsToUninit futK 32 ∗ m.Block futK 32 ∗ m.Heap pa sa ∗
          ptsToUninit a.futPtr 0x70 ∗
          ptsToU64 (a.futPtr + 0x70#64) .full a.ctPtr ∗
          ptsToU64 (a.futPtr + 0x78#64) .full a.remoteAddrPtr ∗
          ptsToU64 (a.futPtr + 0x80#64) .full a.localAddrPtr ∗
          ptsTo (a.futPtr + 0x88#64) .full (leBytes64 a.sessionStorePtr ++ leBytes64 (pl.atomAddr sessionStoreVtAtom.id)) ∗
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
          ptsToUninit (a.futPtr + 0x250#64) 0x30 ∗
          ptsToU32 (a.futPtr + 0x280#64) .full (word32OfBytesLE vecBs24 0) ∗
          ptsToU128 (a.futPtr + 0x284#64) .full (word128OfBytesLE (vecBs24.drop 4) 0) ∗
          ptsToU32 (a.futPtr + 0x294#64) .full (word32OfBytesLE (vecBs24.drop 20) 0) ∗
          ptsToUninit (a.futPtr + 0x298#64) 0x14 ∗
          ptsToU32 (a.futPtr + 0x2ac#64) .full 0#32 ∗
          ptsToUninit (a.futPtr + 0x2b0#64) 16 ∗
          ptsToU8 (a.futPtr + 0x2c0#64) .full 0#8 ∗
          ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗
          ptsToU64 (a.futPtr + 0x2c8#64) .full futK ∗
          ptsToU64 (a.futPtr + 0x2d0#64) .full (pl.atomAddr markKyberPreKeyUsedFutVtAtom.id) ∗
          ptsToUninit (a.futPtr + 0x2d8#64) 0x500 ∗
          ptsToUninit spF 0x300 ∗
          ptsTo (spF + 0x300#64) .full
            (leBytes128 (word128OfBytesLE (tail40K.drop 4) 0) ++
              leBytes128 (word128OfBytesLE (tail40K.drop 20) 0)) ∗
          ptsToU32 (spF + 0x320#64) .full (word32OfBytesLE (tail40K.drop 36) 0) ∗
          ptsToUninit (spF + 0x324#64) 0x3c ∗
          ptsToUninit (spF + 0x360#64) 32 ∗
          ptsToUninit (spF + 0x380#64) 4 ∗
          ptsToUninit (spF + 0x384#64) 0xc ∗
          ptsToUninit (spF + 0x390#64) 16 ∗
          ptsToUninit (spF + 0x3a0#64) 4 ∗
          ptsToUninit (spF + 0x3a4#64) 16 ∗
          ptsToUninit (spF + 0x3b4#64) 0x4c ∗
          ptsToU64 (spF + 0x400#64) .full resultOkNeg2Word ∗
          ptsToU32 (spF + 0x408#64) .full (word32OfBytesLE tail40K 0) ∗
          ptsToU128 (spF + 0x40c#64) .full (word128OfBytesLE (tail40K.drop 4) 0) ∗
          ptsToU128 (spF + 0x41c#64) .full (word128OfBytesLE (tail40K.drop 20) 0) ∗
          ptsToU32 (spF + 0x42c#64) .full (word32OfBytesLE (tail40K.drop 36) 0) ∗
          ptsToUninit (spF + 0x430#64) 0x860 ∗
          MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
          (ptsTo (a.pollSretPtr + 8#64) .full vecBs24 -∗
            RustVecU8Own m.Block (a.pollSretPtr + 8#64) .full pt) ∗
          CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
          DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
          Frame)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 3328) ∗ Out) := by
    intro rDK hcsDK
    have hsimdDK : SimdV10To15Eq rb0 rDK := simdV10To15Eq_step hsimdPreDK hcsDK
    rw [regs_eq_of_fields rDK
      { rDK with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr,
                 x21 := futK, x23 := resultOkNeg2Word,
                 x24 := pl.atomAddr markKyberPreKeyUsedFutVtAtom.id,
                 x25 := spF + 0x390#64, x26 := a.cxPtr, x27 := spF + 0x230#64 }
      (hsp := hcsDK.sp_eq) (h19 := hcsDK.x19_eq) (h20 := hcsDK.x20_eq) (h21 := hcsDK.x21_eq)
      (h23 := hcsDK.x23_eq) (h24 := hcsDK.x24_eq) (h25 := hcsDK.x25_eq) (h26 := hcsDK.x26_eq)
      (h27 := hcsDK.x27_eq)]
    sym_steps to 0x40
    sym_call (liftSubSymOk bug14MdpAtom.id b14Win034cAtom 0x034c (hdealloc_ok futK 32 pa sa))
    have hcsDeK := ‹CalleeSavedPreserved _ _›
    -- Skip `remove_pre_key` (`[x19, #0x2ac] = 0#32`) and call `store_session`
    sym_steps to 0x80; sym_step; sym_bind_regs rCallT
    have hsimdCT : SimdV10To15Eq rb0 rCallT := b14_simd_after_call hsimdDK hcsDeK
    refine reaches_blr_call (rb := rCallT) (cap := rem)
      (nextPc := (shiftAtomPl pl bug14MdpAtom.id b14Win034cAtom.id 0x034c).atomAddr b14Win034cAtom.id + 0x84#64)
      (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
        (sdeps.store_session_ok a.sessionStorePtr a.remoteAddrPtr (a.futPtr + 0xe0#64) pa sa))
      hspF_al rfl (by dsimp [storeSessionSpec, boxed32Ptr3TraitSpec]; omega)
      (by dsimp only [rCallT, storeSessionSpec, boxed32Ptr3TraitSpec]
          rw [pure_eq_emp ⟨rfl, rfl, rfl, by omega, by omega⟩, emp_sepConj]; sep_frame; exact Entails.rfl)
      fun rT1 hcsT1 => ?_
    dsimp only [storeSessionSpec, boxed32Ptr3TraitSpec]; sym_open_inv as ⟨hvtT1⟩
    have hsimdT1 : SimdV10To15Eq rb0 rT1 := simdV10To15Eq_step hsimdCT hcsT1
    let futT := rT1.x0
    -- Forget `spF + 0x400..0x430` (`tail40K`) before polling `store_session`
    refine reaches_forget_u64 (spF + 0x400#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (spF + 0x408#64) 4 rfl (by (try dsimp only [ptsToU32]); sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (spF + 0x40c#64) 16 rfl (by (try dsimp only [ptsToU128]); sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (spF + 0x41c#64) 16 rfl (by (try dsimp only [ptsToU128]); sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (spF + 0x42c#64) 4 rfl (by (try dsimp only [ptsToU32]); sep_frame; exact Entails.rfl) ?_
    sep_rw [
      uninit_merge_off spF 0x400 8 4 0x408 12,
      uninit_merge_off spF 0x400 12 16 0x40c 28,
      uninit_merge_off spF 0x400 28 16 0x41c 44,
      uninit_merge_off spF 0x400 44 4 0x42c 48
    ]
    sep_rw [b14_cliAddressOwn_split_ref m.Block a.remoteAddrPtr dqR rName rDev]
    sym_open_inv as ⟨pad7R, hpad7R⟩
    rw [regs_eq_of_fields rT1
      { rT1 with sp := spF, x1 := pl.atomAddr storeSessionFutVtAtom.id, x19 := a.futPtr,
                 x20 := a.pollSretPtr, x25 := spF + 0x390#64, x26 := a.cxPtr,
                 x27 := spF + 0x230#64 }
      (hsp := hcsT1.sp_eq) (h1 := hvtT1) (h19 := hcsT1.x19_eq) (h20 := hcsT1.x20_eq)
      (h25 := hcsT1.x25_eq) (h26 := hcsT1.x26_eq) (h27 := hcsT1.x27_eq)]
    sym_steps to 0x98; sym_step; sym_bind_regs rPollT
    have hsimdPT : SimdV10To15Eq rb0 rPollT := simdV10To15Eq_upd hsimdT1
    refine reaches_blr_call (rb := rPollT) (cap := rem)
      (nextPc := (shiftAtomPl pl bug14MdpAtom.id b14Win034cAtom.id 0x034c).atomAddr b14Win034cAtom.id + 0x9c#64)
      (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
        (sdeps.poll_store_session_ok (spF + 0x400#64) futT a.sessionStorePtr a.remoteAddrPtr
          (a.futPtr + 0xe0#64) dqR .full chSess rName rDev [] (some sd'')
          (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32)))
      hspF_al rfl (by dsimp [storeSessionPollSpec]; omega)
      (by dsimp only [rPollT, storeSessionPollSpec]
          rw [pure_eq_emp ⟨rfl, rfl, h400_al, h400_48, hrn, hch_sess, hser_bnd, by omega, by omega⟩,
            emp_sepConj]
          sep_frame; exact Entails.rfl)
      fun rT2 hcsT2 => ?_
    dsimp only [storeSessionPollSpec]
    sym_open_inv as ⟨paT, saT, hpaT, hsaT⟩
    rw [hser_ok]; dsimp only [PollReadyUnitResultOwn]; simp only [↓reduceIte]
    sym_open_inv as ⟨tail40T, _, ht40T⟩
    have hsimdT2 : SimdV10To15Eq rb0 rT2 := simdV10To15Eq_step hsimdPT hcsT2
    sep_rw [b14_cliAddressOwn_of_ref m.Block a.remoteAddrPtr dqR rName rDev hpad7R]
    refine reaches_bupd_sub
      (boxedFut32Ptr3_to_raw m.Block futT a.sessionStorePtr a.remoteAddrPtr (a.futPtr + 0xe0#64) 1#8)
      (by sep_frame; exact Entails.rfl) ?_
    dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨hfutT_nz, _, hfutT_32⟩
    rw [show (spF + 0x400#64) + 8#64 = spF + 0x408#64 by bv_omega]
    have h40T_sp := split_tail40_for_exit (spF + 0x408#64) ht40T
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h40T_sp
    sep_rw [Entails.of_eq h40T_sp]
    rw [regs_eq_of_fields rT2
      { rT2 with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr,
                 x25 := spF + 0x390#64, x26 := a.cxPtr, x27 := spF + 0x230#64 }
      (hsp := hcsT2.sp_eq) (h19 := hcsT2.x19_eq) (h20 := hcsT2.x20_eq)
      (h25 := hcsT2.x25_eq) (h26 := hcsT2.x26_eq) (h27 := hcsT2.x27_eq)]
    sym_steps to 0xdc; sym_bind_regs rPreDT
    have hsimdPreDT : SimdV10To15Eq rb0 rPreDT := simdV10To15Eq_upd hsimdT2
    have hjoinDT : ∀ rDT : MachineRegs, CalleeSavedPreserved rPreDT rDT →
        Reaches onExit ((shiftAtomPl pl bug14MdpAtom.id b14Win034cAtom.id 0x034c).atomAddr b14Win034cAtom.id + 0xe8#64)
          (CodeAtomLoaded b14Win034cAtom (shiftAtomPl pl bug14MdpAtom.id b14Win034cAtom.id 0x034c) ∗
            ctx ∗ regsOwn rDT ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
            ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id) .discarded (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id) ∗
            ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id + 8#64) .discarded 32#64 ∗
            ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id + 16#64) .discarded 8#64 ∗
            ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id + 24#64) .discarded (pl.atomAddr storeSessionPollAtom.id) ∗
            ptsToUninit futT 32 ∗ m.Block futT 32 ∗ m.Heap paT saT ∗
            ptsToUninit a.futPtr 0x70 ∗
            ptsToU64 (a.futPtr + 0x70#64) .full a.ctPtr ∗
            ptsToU64 (a.futPtr + 0x78#64) .full a.remoteAddrPtr ∗
            ptsToU64 (a.futPtr + 0x80#64) .full a.localAddrPtr ∗
            ptsTo (a.futPtr + 0x88#64) .full (leBytes64 a.sessionStorePtr ++ leBytes64 (pl.atomAddr sessionStoreVtAtom.id)) ∗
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
            ptsToUninit (a.futPtr + 0x250#64) 0x30 ∗
            ptsToU32 (a.futPtr + 0x280#64) .full (word32OfBytesLE vecBs24 0) ∗
            ptsToU128 (a.futPtr + 0x284#64) .full (word128OfBytesLE (vecBs24.drop 4) 0) ∗
            ptsToU32 (a.futPtr + 0x294#64) .full (word32OfBytesLE (vecBs24.drop 20) 0) ∗
            ptsToUninit (a.futPtr + 0x298#64) 0x14 ∗
            ptsToU32 (a.futPtr + 0x2ac#64) .full 0#32 ∗
            ptsToUninit (a.futPtr + 0x2b0#64) 16 ∗
            ptsToU8 (a.futPtr + 0x2c0#64) .full 0#8 ∗
            ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗
            ptsToU64 (a.futPtr + 0x2c8#64) .full futT ∗
            ptsToU64 (a.futPtr + 0x2d0#64) .full (pl.atomAddr storeSessionFutVtAtom.id) ∗
            ptsToUninit (a.futPtr + 0x2d8#64) 0x500 ∗
            ptsToUninit spF 0x300 ∗
            ptsTo (spF + 0x300#64) .full
              (leBytes128 (word128OfBytesLE (tail40K.drop 4) 0) ++
                leBytes128 (word128OfBytesLE (tail40K.drop 20) 0)) ∗
            ptsToU32 (spF + 0x320#64) .full (word32OfBytesLE (tail40K.drop 36) 0) ∗
            ptsToUninit (spF + 0x324#64) 0x3c ∗
            ptsTo (spF + 0x360#64) .full
              (leBytes128 (word128OfBytesLE (tail40T.drop 4) 0) ++
                leBytes128 (word128OfBytesLE (tail40T.drop 20) 0)) ∗
            ptsToU32 (spF + 0x380#64) .full (word32OfBytesLE (tail40T.drop 36) 0) ∗
            ptsToUninit (spF + 0x384#64) 0xc ∗
            ptsToUninit (spF + 0x390#64) 16 ∗
            ptsToUninit (spF + 0x3a0#64) 4 ∗
            ptsToUninit (spF + 0x3a4#64) 16 ∗
            ptsToUninit (spF + 0x3b4#64) 0x4c ∗
            ptsToU64 (spF + 0x400#64) .full resultOkNeg2Word ∗
            ptsToU32 (spF + 0x408#64) .full (word32OfBytesLE tail40T 0) ∗
            ptsToU128 (spF + 0x40c#64) .full (word128OfBytesLE (tail40T.drop 4) 0) ∗
            ptsToU128 (spF + 0x41c#64) .full (word128OfBytesLE (tail40T.drop 20) 0) ∗
            ptsToU32 (spF + 0x42c#64) .full (word32OfBytesLE (tail40T.drop 36) 0) ∗
            ptsToUninit (spF + 0x430#64) 0x860 ∗
            MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
            (ptsTo (a.pollSretPtr + 8#64) .full vecBs24 -∗
              RustVecU8Own m.Block (a.pollSretPtr + 8#64) .full pt) ∗
            CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
            DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full
              (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗
            Frame)
          (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
            ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 3328) ∗ Out) := by
      intro rDT hcsDT
      have hsimdDT : SimdV10To15Eq rb0 rDT := simdV10To15Eq_step hsimdPreDT hcsDT
      rw [regs_eq_of_fields rDT
        { rDT with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr,
                   x21 := futT, x23 := resultOkNeg2Word,
                   x24 := pl.atomAddr storeSessionFutVtAtom.id,
                   x25 := spF + 0x390#64, x26 := a.cxPtr, x27 := spF + 0x230#64 }
        (hsp := hcsDT.sp_eq) (h19 := hcsDT.x19_eq) (h20 := hcsDT.x20_eq) (h21 := hcsDT.x21_eq)
        (h23 := hcsDT.x23_eq) (h24 := hcsDT.x24_eq) (h25 := hcsDT.x25_eq) (h26 := hcsDT.x26_eq)
        (h27 := hcsDT.x27_eq)]
      sym_steps to 0xf8
      sym_call (liftSubSymOk bug14MdpAtom.id b14Win034cAtom 0x034c (hdealloc_ok futT 32 paT saT))
      have hcsDeT := ‹CalleeSavedPreserved _ _›
      -- Clean dead slots before `drop_glue<SessionStructure>`
      sep_rw [Entails.of_eq hp88.symm]
      refine reaches_forget_argsBlock (a.futPtr + 0x70#64) a (by bv_omega)
        (by dsimp only [MdpArgsBlock, ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
            sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_ptsTo_len (a.futPtr + 0x2ac#64) 4 rfl (by (try dsimp only [ptsToU32]); sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (a.futPtr + 0x2c8#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (a.futPtr + 0x2d0#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_at (spF + 0x300#64) 32 ?_ (hlen := by simp)
      refine reaches_forget_ptsTo_len (spF + 0x320#64) 4 rfl (by (try dsimp only [ptsToU32]); sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_at (spF + 0x360#64) 32 ?_ (hlen := by simp)
      refine reaches_forget_ptsTo_len (spF + 0x380#64) 4 rfl (by (try dsimp only [ptsToU32]); sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (spF + 0x400#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_ptsTo_len (spF + 0x408#64) 4 rfl (by (try dsimp only [ptsToU32]); sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_ptsTo_len (spF + 0x40c#64) 16 rfl (by (try dsimp only [ptsToU128]); sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_ptsTo_len (spF + 0x41c#64) 16 rfl (by (try dsimp only [ptsToU128]); sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_ptsTo_len (spF + 0x42c#64) 4 rfl (by (try dsimp only [ptsToU32]); sep_frame; exact Entails.rfl) ?_
      sep_rw [
        uninit_merge a.futPtr 0x70 0x70 0xe0,
        uninit_merge_off a.futPtr 0x298 0x14 4 0x2ac 0x18,
        uninit_merge_off a.futPtr 0x298 0x18 16 0x2b0 0x28,
        uninit_merge_off a.futPtr 0x2c1 7 8 0x2c8 15,
        uninit_merge_off a.futPtr 0x2c1 15 8 0x2d0 23,
        uninit_merge_off a.futPtr 0x2c1 23 0x500 0x2d8 0x517,
        uninit_merge spF 0x300 32 0x320,
        uninit_merge spF 0x320 4 0x324,
        uninit_merge spF 0x324 0x3c 0x360,
        uninit_merge spF 0x360 32 0x380,
        uninit_merge spF 0x380 4 0x384,
        uninit_merge spF 0x384 0xc 0x390,
        uninit_merge_off spF 0x3b4 0x4c 8 0x400 0x54,
        uninit_merge_off spF 0x3b4 0x54 4 0x408 0x58,
        uninit_merge_off spF 0x3b4 0x58 16 0x40c 0x68,
        uninit_merge_off spF 0x3b4 0x68 16 0x41c 0x78,
        uninit_merge_off spF 0x3b4 0x78 4 0x42c 0x7c,
        uninit_merge_off spF 0x3b4 0x7c 0x860 0x430 0x8dc
      ]
      -- Unpack `SessionRecordRawOwn [] (some sd'')` and peek `cap0` for `+0x450..+0x480`
      dsimp only [SessionRecordRawOwn, OptSessionStructureOwn]
      sym_open_inv as ⟨_⟩
      rw [show (a.futPtr + 0xe0#64) + 0x18#64 = a.futPtr + 0xf8#64 by bv_omega]
      refine reaches_apply_sub (sessionStructure_peek_cap (a.futPtr + 0xf8#64) sd'')
        (by sep_frame; exact Entails.rfl) ?_
      sym_open_inv as ⟨cap0, RestSS0, hcap0_63⟩
      sym_steps 11; sym_branch hcmn0
      · exact False.elim (Bool.eq_false_iff.mp (ofNat64_add_one_ne_zero hcap0_63) hcmn0)
      have hrestore_ss0 :
          (ptsToU64 (a.futPtr + 0xf8#64) .full (BitVec.ofNat 64 cap0) ∗ RestSS0 ∗
            ((ptsToU64 (a.futPtr + 0xf8#64) .full (BitVec.ofNat 64 cap0) ∗ RestSS0) -∗
              SessionStructureOwn m.Block (a.futPtr + 0xf8#64) .full sd'')) ⊢
          SessionStructureOwn m.Block (a.futPtr + 0xf8#64) .full sd'' := by
        rw [← sepConj_assoc]; exact sepImp_mp_swap _ _
      refine reaches_apply_sub hrestore_ss0 (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
      sym_call (liftSubAtomOk bug14MdpAtom.id b14Win034cAtom 0x034c
        (hdrop_ss (a.futPtr + 0xf8#64) sd'' paT saT))
      have hcsDss := ‹CalleeSavedPreserved _ _›
      -- Unpack empty `prev` vec (`a.futPtr + 0xe0`) and jump to `+0x04f4`
      dsimp only [RustVecVecU8Own]
      sym_open_inv as ⟨prevCap, prevBuf, _, _, hprevCap63, _, hprevBufNe, _, hprevBufBnd⟩
      have hp_e8 := ptsToU64_pair_eq (a.futPtr + 0xe8#64) prevBuf 0#64
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp_e8
      sep_rw [Entails.of_eq hp_e8]
      sym_steps 2; sym_bind_regs r04f4
      have hsimd04f4 : SimdV10To15Eq rb0 r04f4 :=
        b14_simd_after_call (b14_simd_after_call hsimdDT hcsDeT) hcsDss
      b14_exit3_to ctx 0x04f4#64
      -- 2. `b14Win04f4Atom` (`+0x04f4`): branch on `prevCap = 0` vs `prevCap ≠ 0`
      refine reaches_with_sub bug14MdpAtom b14Win04f4Atom 0x04f4 0 hmdp hno_ven b14Win04f4Atom_ok rfl
        (by sep_frame; exact Entails.rfl) fun hsub4f4 _ => ?_
      have _ := hsub4f4
      sym_steps 1; sym_branch hcbz_prev
      · -- `prevCap = 0`: jump to `+0x076c` (`b14Win0748Atom@0x24`: `mov x23, #-2; b +0x3554`)
        have hpc0 : prevCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbz_prev
        subst hpc0; simp only [↓reduceIte, emp_sepConj]
        sym_bind_regs r076c
        have hsimd076c : SimdV10To15Eq rb0 r076c := simdV10To15Eq_upd hsimd04f4
        b14_exit3_to ctx 0x076c#64
        refine reaches_with_sub bug14MdpAtom b14Win0748Atom 0x0748 0x24 hmdp hno_ven b14Win0748Atom_ok rfl
          (by sep_frame; exact Entails.rfl) fun hsub76c _ => ?_
        have _ := hsub76c
        sym_steps; sym_bind_regs r3554
        have hsimd3554 : SimdV10To15Eq rb0 r3554 := simdV10To15Eq_upd hsimd076c
        b14_exit3_to ctx 0x3554#64
        sep_rw [Entails.of_eq hp_e8.symm]
        refine reaches_forget_vecHdr24 (a.futPtr + 0xe0#64) _ _ _
          (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
              sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_ptsTo_len (a.futPtr + 0x280#64) 4 rfl (by (try dsimp only [ptsToU32]); sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_ptsTo_len (a.futPtr + 0x284#64) 16 rfl (by (try dsimp only [ptsToU128]); sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_ptsTo_len (a.futPtr + 0x294#64) 4 rfl (by (try dsimp only [ptsToU32]); sep_frame; exact Entails.rfl) ?_
        sep_rw [
          uninit_merge a.futPtr 0xe0 24 0xf8,
          uninit_merge a.futPtr 0xf8 344 0x250,
          uninit_merge a.futPtr 0x250 0x30 0x280,
          uninit_merge a.futPtr 0x280 4 0x284,
          uninit_merge a.futPtr 0x284 16 0x294,
          uninit_merge a.futPtr 0x294 4 0x298,
          uninit_merge a.futPtr 0x298 0x28 0x2c0
        ]
        refine reaches_mat_uninit (spF + 0x3a4#64) 16 (by sep_frame; exact Entails.rfl) fun tail16 ht16 => ?_
        exact Reaches.mono_pre
          (by dsimp only [spF, ptsToU128, ptsToU32, ptsToU8]; sep_cancel)
          (b14_ret_3554 m a (rb0 := rb0) (rb := r3554) (rem := rem) (pt := pt)
            (vecBs24 := vecBs24) (tail16 := tail16)
            (Frame := CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
              DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full
                (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗
              m.Heap paT saT ∗ Frame) (Out := Out)
            hmdp hno_ven ha hsp0 hf_le hvec24 ht16 rfl rfl rfl (by dsimp only [r3554]; bv_omega)
            rfl rfl hsimd3554
            (Entails.trans (by sep_perm) (hout paT saT (by omega) (by omega))))
      · -- `prevCap ≠ 0`: fall through to `+0x04fc` (`b14Win04fcAtom`), dealloc `prevBuf`, `b +0x3554`
        have hpc_ne : prevCap ≠ 0 := fun h0 => by subst h0; simp at hcbz_prev
        simp only [hpc_ne, ↓reduceIte, RustVecU8SliceOwn, List.length_nil, Nat.mul_zero,
          Nat.sub_zero, emp_sepConj]
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
        sym_bind_regs r04fc
        have hsimd04fc : SimdV10To15Eq rb0 r04fc := simdV10To15Eq_upd hsimd04f4
        b14_exit3_to ctx 0x04fc#64
        refine reaches_with_sub bug14MdpAtom b14Win04fcAtom 0x04fc 0 hmdp hno_ven b14Win04fcAtom_ok rfl
          (by sep_frame; exact Entails.rfl) fun hsub4fc hven4fc => ?_
        have _ := hsub4fc; have _ := hven4fc b14Win04fcAtom.id 0x10
        sym_steps 4
        have hmul24 : ((BitVec.ofNat 64 prevCap + (BitVec.ofNat 64 prevCap <<< 1)) <<< 3) =
            BitVec.ofNat 64 (24 * prevCap) := by
          have hc1 : (BitVec.ofNat 64 prevCap).toNat = prevCap := ofNat64_toNat (by omega)
          have hc24 : (BitVec.ofNat 64 (24 * prevCap)).toNat = 24 * prevCap := ofNat64_toNat (by omega)
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, hc1, hc24, Nat.shiftLeft_eq, Nat.reducePow]; omega
        rw [hmul24]
        have _ := hprevBufNe; have _ := hprevBufBnd
        sym_call (liftSubSymOk bug14MdpAtom.id b14Win04fcAtom 0x04fc
          (hdealloc_ok prevBuf (24 * prevCap) paT saT))
        have hcsPrev := ‹CalleeSavedPreserved _ _›
        sym_steps; sym_bind_regs r3554
        have hsimd3554 : SimdV10To15Eq rb0 r3554 := b14_simd_after_call hsimd04fc hcsPrev
        b14_exit3_to ctx 0x3554#64
        sep_rw [Entails.of_eq hp_e8.symm]
        refine reaches_forget_vecHdr24 (a.futPtr + 0xe0#64) _ _ _
          (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
              sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_ptsTo_len (a.futPtr + 0x280#64) 4 rfl (by (try dsimp only [ptsToU32]); sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_ptsTo_len (a.futPtr + 0x284#64) 16 rfl (by (try dsimp only [ptsToU128]); sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_ptsTo_len (a.futPtr + 0x294#64) 4 rfl (by (try dsimp only [ptsToU32]); sep_frame; exact Entails.rfl) ?_
        sep_rw [
          uninit_merge a.futPtr 0xe0 24 0xf8,
          uninit_merge a.futPtr 0xf8 344 0x250,
          uninit_merge a.futPtr 0x250 0x30 0x280,
          uninit_merge a.futPtr 0x280 4 0x284,
          uninit_merge a.futPtr 0x284 16 0x294,
          uninit_merge a.futPtr 0x294 4 0x298,
          uninit_merge a.futPtr 0x298 0x28 0x2c0
        ]
        refine reaches_mat_uninit (spF + 0x3a4#64) 16 (by sep_frame; exact Entails.rfl) fun tail16 ht16 => ?_
        exact Reaches.mono_pre
          (by dsimp only [spF, ptsToU128, ptsToU32, ptsToU8]; sep_cancel)
          (b14_ret_3554 m a (rb0 := rb0) (rb := r3554) (rem := rem) (pt := pt)
            (vecBs24 := vecBs24) (tail16 := tail16)
            (Frame := CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
              DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full
                (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗
              m.Heap paT saT ∗ Frame) (Out := Out)
            hmdp hno_ven ha hsp0 hf_le hvec24 ht16 rfl rfl rfl (by dsimp only [r3554]; bv_omega)
            rfl rfl hsimd3554
            (Entails.trans (by sep_perm) (hout paT saT (by omega) (by omega))))
    sym_branch hdzT
    · exact Reaches.mono_pre (by dsimp only [ptsToU64, ptsToU32, ptsToU128, ptsToU8]; sep_cancel)
        (hjoinDT rPreDT cs_of_fields)
    · sym_steps 1; sym_step; sym_bind_regs rCallDT
      have hcsPreDT : CalleeSavedPreserved rPreDT rCallDT := cs_of_fields
      exact reaches_blr_call (rb := rCallDT) (cap := rem)
        (nextPc := (shiftAtomPl pl bug14MdpAtom.id b14Win034cAtom.id 0x034c).atomAddr b14Win034cAtom.id + 0xe8#64)
        (AbiCallOk.mono_ctx (sepConj_elim_right _ _) sdeps.fut_drop_noop_ok)
        hspF_al rfl (by dsimp [noopRetSpec]; omega)
        (by dsimp only [noopRetSpec]; sep_frame; exact Entails.rfl)
        fun rDT hcsDT => Reaches.mono_pre
          (by dsimp only [noopRetSpec, rCallDT, ptsToU64, ptsToU32, ptsToU128, ptsToU8]; sep_cancel)
          (hjoinDT rDT (CalleeSavedPreserved.trans hcsPreDT hcsDT))
  sym_branch hdzK
  · exact Reaches.mono_pre (by dsimp only [ptsToU64, ptsToU32, ptsToU128, ptsToU8]; sep_cancel)
      (hjoinDK rPreDK cs_of_fields)
  · sym_steps 1; sym_step; sym_bind_regs rCallDK
    have hcsPreDK : CalleeSavedPreserved rPreDK rCallDK := cs_of_fields
    exact reaches_blr_call (rb := rCallDK) (cap := rem)
      (nextPc := (shiftAtomPl pl bug14MdpAtom.id b14Win034cAtom.id 0x034c).atomAddr b14Win034cAtom.id + 0x30#64)
      (AbiCallOk.mono_ctx (sepConj_elim_right _ _) sdeps.fut_drop_noop_ok)
      hspF_al rfl (by dsimp [noopRetSpec]; omega)
      (by dsimp only [noopRetSpec]; sep_frame; exact Entails.rfl)
      fun rDK hcsDK => Reaches.mono_pre
        (by dsimp only [noopRetSpec, rCallDK, ptsToU64, ptsToU32, ptsToU128, ptsToU8]; sep_cancel)
        (hjoinDK rDK (CalleeSavedPreserved.trans hcsPreDK hcsDK))

/-! ## 5. Top-Level `bug14_mdp_closure_ok` & `bug14_decrypt_prekey_ok` -/

/-- Every input in `v3DecPrekeyDom` evaluates to `.ok`, so `v3Hops.decPrekeyEval` never
panics on domain inputs. -/
theorem v3Hops_decPrekeyEval_not_panic_of_dom
    {entries : FsPath → Option FsEntry} {pm : PreKeySignalMessage}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {lName : List (BitVec 8)} {lDev : BitVec 8}
    {chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges}
    {tape : List (BitVec 8)}
    (hdom : v3Hops.decPrekeyDom entries pm rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape) :
    (v3Hops.decPrekeyEval entries pm rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape).isPanic = false := by
  rcases hdom with ⟨_, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hspk, hspk_kp, hkp, _, _, _, _, _, _, _, hkpk, hkpk_kp, _, _,
    hid_kp, hbob, hreg, _, _, _, htry_ok, hmark_ok, _, hser_ok⟩
  dsimp only [v3Hops, BugInjection.Proofs.Computational.SynOpk.Ops.mkSynOpkHops]
  rw [v3DecPrekeyEval_ok_of hspk hspk_kp hkp hkpk hkpk_kp hid_kp hbob hreg htry_ok hmark_ok hser_ok]
  rfl

set_option maxHeartbeats 600000 in
private theorem b14_mdp_front1_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    {abortEnv Frame : SepProp} {post : BitVec 64 → SepProp}
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmc_sym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hmdp : ctx ⊢ CodeAtomLoaded bug14MdpAtom pl)
    (hdropSpe : ctx ⊢ CodeAtomLoaded bug14DropSpeAtom pl)
    (hdropSpeJt : ctx ⊢ RODataAtomLoaded bug14DropSpeJtAtom pl)
    (hcst20 : ctx ⊢ RODataAtomLoaded bug14Cst16Off20Atom pl)
    (hcst30 : ctx ⊢ RODataAtomLoaded bug14Cst16Off30Atom pl)
    (hlan88 : ctx ⊢ RODataAtomLoaded bug14Lanon88Atom pl)
    (hrtMod : RuntimeSatisfiesModule pl)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hm : ctx ⊢ m.Ctx)
    (pext : CliExtProtocol onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps abortEnv)
    (sdeps : CliExtStoresSpqr onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps cliStoresSpqrOps abortEnv)
    {rb0 : MachineRegs} {rem pa sa : Nat} {dqCt dqR dqSpk dqFs : Dfrac}
    {entries : FsPath → Option FsEntry} {pm : PreKeySignalMessage}
    {innerAddrs : Option (List (BitVec 8))} {rName : List (BitVec 8)}
    {rDev : BitVec 8} {chIdPeers chSpk chKpkOt chKpkLr chSess : DirChanges}
    {spkRec : SignedPreKeyRecordStructure} {ourSpkKp : KeyPair} {kp : KyberPayload}
    {kpkRec : SignedPreKeyRecordStructure} {kpkPub kpkSec : List (BitVec 8)}
    (ha : B14MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0)
    (hrx0 : rb0.x0 = a.pollSretPtr) (hrx1 : rb0.x1 = a.futPtr) (hrx2 : rb0.x2 = a.cxPtr)
    (hrem : 3328 + 304 + m.mallocStackNeed + m.freeStackNeed + cliStoresSpqrOps.pollStack +
      synOpkProtocolOps.callStack ≤ rem)
    (hrn : rName.length ≤ 8180)
    (hdvr_s : DirValidRead entries sessionsDirBytes chSess (addressTextBytes rName rDev))
    (hdvr_p : DirValidRead entries identitiesDirBytes chIdPeers rName)
    (hdvr_spk : DirValidRead entries signedPreKeysDirBytes chSpk (decimalBytes pm.signedPreKeyId.toNat))
    (hb_spk : SpkFileBounded entries signedPreKeysDirBytes chSpk (decimalBytes pm.signedPreKeyId.toNat))
    (hdeser_b : ∀ bs, dirGetOpt entries sessionsDirBytes chSess (addressTextBytes rName rDev) = some bs →
      bs ≠ [] → cliStoresSpqrOps.sessDeserBounded bs)
    (hload_none : evalLoadSession cliStoresSpqrOps.sessDec entries chSess rName rDev = some none)
    (hpeer_none : evalPeerIdentity entries chIdPeers rName = some none)
    (hprom_bnd : synOpkProtocolOps.promoteMatchingBounded [] none)
    (hprom_false : synOpkProtocolOps.promoteMatch [] none pm.messageVersion.toNat pm.baseKey.serialize =
      some (false, [], none))
    (hspk : evalGetSignedPreKey entries chSpk pm.signedPreKeyId = some spkRec)
    (hspk_kp : curveKeyPairDecode spkRec.publicKey spkRec.privateKey = .ok ourSpkKp)
    (hkp : pm.kyberPayload = some kp)
    (hv_ot : DirValidRead entries oneTimeKyberDirBytes chKpkOt (decimalBytes kp.preKeyId.toNat))
    (hb_ot : SpkFileBounded entries oneTimeKyberDirBytes chKpkOt (decimalBytes kp.preKeyId.toNat))
    (hv_lr : DirValidRead entries lastResortKyberDirBytes chKpkLr (decimalBytes kp.preKeyId.toNat))
    (hb_lr : SpkFileBounded entries lastResortKyberDirBytes chKpkLr (decimalBytes kp.preKeyId.toNat))
    (hkpk : evalGetKyberPreKey entries chKpkOt chKpkLr kp.preKeyId = some kpkRec)
    (hkpk_kp : kemKeyPairOpt kpkRec.publicKey kpkRec.privateKey = some (kpkPub, kpkSec))
    (hopk : pm.preKeyId = none)
    (hpa : (mallocPhysCost 24 + cliStoresSpqrOps.sessPollPhys + mallocPhysCost 32 +
      cliStoresSpqrOps.pollPhys + mallocPhysCost 33 + synOpkProtocolOps.callPhys) +
      (mallocPhysCost 16 + cliStoresSpqrOps.spkPollPhys + mallocPhysCost 16) +
      (cliStoresSpqrOps.kpkPollPhys + mallocPhysCost 1568 + mallocPhysCost 3168 +
        mallocPhysCost 21 + mallocPhysCost 16) ≤ pa)
    (hsa : (mallocSlotsCost 24 + cliStoresSpqrOps.sessPollSlots + mallocSlotsCost 32 +
      cliStoresSpqrOps.pollSlots + mallocSlotsCost 33 + synOpkProtocolOps.callSlots) +
      (mallocSlotsCost 16 + cliStoresSpqrOps.spkPollSlots + mallocSlotsCost 16) +
      (cliStoresSpqrOps.kpkPollSlots + mallocSlotsCost 1568 + mallocSlotsCost 3168 +
        mallocSlotsCost 21 + mallocSlotsCost 16) ≤ sa)
    (hcont : 3328 ≤ rb0.sp.toNat → ∀ (idKpFut : BitVec 64) (r748 : MachineRegs) (pa3 sa3 : Nat),
      r748.sp = rb0.sp - 0xd00#64 → r748.x0 = idKpFut →
      r748.x1 = pl.atomAddr getIdentityKeyPairFutVtAtom.id → r748.x19 = a.futPtr →
      r748.x20 = a.pollSretPtr → r748.x24 = a.futPtr + 0x4f2#64 →
      r748.x25 = (rb0.sp - 0xd00#64) + 0x390#64 → r748.x26 = a.cxPtr →
      r748.x27 = a.futPtr + 0x390#64 → r748.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 r748 →
      pa - ((mallocPhysCost 24 + cliStoresSpqrOps.sessPollPhys + mallocPhysCost 32 +
        cliStoresSpqrOps.pollPhys + mallocPhysCost 33 + synOpkProtocolOps.callPhys) +
        (mallocPhysCost 16 + cliStoresSpqrOps.spkPollPhys + mallocPhysCost 16) +
        (cliStoresSpqrOps.kpkPollPhys + mallocPhysCost 1568 + mallocPhysCost 3168 +
          mallocPhysCost 21 + mallocPhysCost 16)) ≤ pa3 →
      sa - ((mallocSlotsCost 24 + cliStoresSpqrOps.sessPollSlots + mallocSlotsCost 32 +
        cliStoresSpqrOps.pollSlots + mallocSlotsCost 33 + synOpkProtocolOps.callSlots) +
        (mallocSlotsCost 16 + cliStoresSpqrOps.spkPollSlots + mallocSlotsCost 16) +
        (cliStoresSpqrOps.kpkPollSlots + mallocSlotsCost 1568 + mallocSlotsCost 3168 +
          mallocSlotsCost 21 + mallocSlotsCost 16)) ≤ sa3 →
      let spF := rb0.sp - 0xd00#64
      Reaches onExit (pl.atomAddr bug14MdpAtom.id + 0x0748#64)
        (ctx ∗ regsOwn r748 ∗ StackBelow spF (rem - 3328) ∗
          ptsToUninit a.futPtr 0x70 ∗
          MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
          SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] none ∗
          ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗
          ptsToU8 (a.futPtr + 0x2c0#64) .full 0#8 ∗
          ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗
          B14PpiEnv pl a ∗
          KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗
          KemKeyPairOwn m.Block (a.futPtr + 0x3d8#64) .full kpkPub kpkSec ∗
          ptsToU64 (a.futPtr + 0x488#64) .full (a.ctPtr + 0x90#64) ∗
          ptsToUninit (a.futPtr + 0x490#64) 0x20 ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptKeyPairAt (a.futPtr + 0x4b0#64) .full none ∗
          ptsToU8 (a.futPtr + 0x4f1#64) .full 1#8 ∗
          ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗
          ptsToUninit (a.futPtr + 0x4f3#64) 5 ∗
          ptsToU64 (a.futPtr + 0x4f8#64) .full idKpFut ∗
          ptsToU64 (a.futPtr + 0x500#64) .full (pl.atomAddr getIdentityKeyPairFutVtAtom.id) ∗
          ptsToUninit (a.futPtr + 0x508#64) 0x2d0 ∗
          BoxedFuture16SelfOwn m.Block idKpFut a.identityStorePtr 0#8 ∗
          ptsToU64 spF .full 0#64 ∗
          ptsToUninit (spF + 8#64) 0x98 ∗
          ptsToU64 (spF + 0xa0#64) .full (a.futPtr + 0x4f2#64) ∗
          ptsToUninit (spF + 0xa8#64) 0x10 ∗
          ptsToU64 (spF + 0xb8#64) .full (a.futPtr + 0x398#64) ∗
          ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
          ptsToUninit (spF + 0xc8#64) 0xbc8 ∗
          MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
          DirOwn m.Block (a.identityStorePtr + 40#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
          DirOwn m.Block a.signedPreKeyStorePtr
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗
          DirOwn m.Block a.kyberPreKeyStorePtr
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full chKpkOt ∗
          DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full chKpkLr ∗
          DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
          fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa3 sa3 ∗ Frame) post) :
    Reaches onExit (pl.atomAddr bug14MdpAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp rem ∗
        MdpFutureInitOwn pl a.futPtr a.ctPtr a.remoteAddrPtr a.localAddrPtr
          a.sessionStorePtr a.identityStorePtr a.preKeyStorePtr a.signedPreKeyStorePtr
          a.kyberPreKeyStorePtr a.csprngPtr ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
        DirOwn m.Block (a.identityStorePtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block a.signedPreKeyStorePtr
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗
        DirOwn m.Block a.kyberPreKeyStorePtr
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full chKpkOt ∗
        DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full chKpkLr ∗
        DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa sa ∗ Frame) post := by
  have hrt : ctx ⊢ RuntimeLoadedCtx pl := sdeps.runtimeCtx
  let remF := rem - 3328
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (b14_stage1_load_trust_promote_ok m a pext sdeps
      (rb0 := rb0) (rem := rem) (pa0 := pa) (sa0 := sa)
      hplR hno_ven hmc_sym hmc_code hmdp hcst20
      hrt hm hvt ha hsp0 hrx0 hrx1 hrx2 (by omega) hrn hdvr_s hdvr_p hdeser_b
      hload_none hpeer_none hprom_bnd hprom_false (by omega) (by omega)
      fun hf_le r9c0 pa1 sa1 hsp1 hx19_1 hx20_1 hx22_1 hx26_1 hx27_1 hx28_1 hx29_1
        hsimd1 hpa1 hsa1 => ?_)
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (b14_stage2a_spk_ok m a pext sdeps
      (rb0 := rb0) (r9c0 := r9c0) (rem := remF) (pa := pa1) (sa := sa1)
      hplR hno_ven hmdp hrt hm hvt ha hsp0 hf_le
      (by omega) (by omega) (by omega) hdvr_spk hb_spk hspk hspk_kp hkp
      hsp1 hx19_1 hx20_1 hx22_1 hx26_1 hx27_1 hx28_1 hx29_1 hsimd1
      fun kpkFut r928 pa2 sa2 hsp2 hx0_2 hx1_2 hx19_2 hx20_2 hx26_2 hx27_2
        hx29_2 hsimd2 hpa2 hsa2 => ?_)
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (b14_stage2b_kpk_ok m a pext sdeps
      (rb0 := rb0) (r928 := r928) (rem := remF) (pa := pa2) (sa := sa2) (kpkFut := kpkFut)
      hplR hno_ven hmdp hrt hm hrtMod hlog hvt
      hdropSpe hdropSpeJt hcst30 hlan88 ha hsp0 hf_le (by omega) (by omega) (by omega)
      hkp hopk hv_ot hv_lr hb_ot hb_lr hkpk hkpk_kp
      hsp2 hx0_2 hx1_2 hx19_2 hx20_2 hx26_2 hx27_2 hx29_2 hsimd2
      fun idKpFut r748 pa3 sa3 hsp3 hx0_3 hx1_3 hx19_3 hx20_3 hx24_3 hx25_3
        hx26_3 hx27_3 hx29_3 hsimd3 hpa3 hsa3 => ?_)
  exact Reaches.mono_pre (by sep_perm)
    (hcont hf_le idKpFut r748 pa3 sa3 hsp3 hx0_3 hx1_3 hx19_3 hx20_3 hx24_3 hx25_3
      hx26_3 hx27_3 hx29_3 hsimd3 (by omega) (by omega))

set_option maxHeartbeats 600000 in
private theorem b14_mdp_front2_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    {abortEnv Frame : SepProp} {post : BitVec 64 → SepProp}
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmc_sym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hmdp : ctx ⊢ CodeAtomLoaded bug14MdpAtom pl)
    (hdppi : ctx ⊢ CodeAtomLoaded bug14DropPpiAtom pl)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl) (hm : ctx ⊢ m.Ctx)
    (pext : CliExtProtocol onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps abortEnv)
    (sdeps : CliExtStoresSpqr onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps cliStoresSpqrOps abortEnv)
    {rb0 r748 : MachineRegs} {rem pa sa : Nat} {idKpFut : BitVec 64}
    {dqCt dqR dqL dqFs : Dfrac} {entries : FsPath → Option FsEntry}
    {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))}
    {rName lName : List (BitVec 8)} {rDev lDev : BitVec 8}
    {chIdOwn : DirChanges} {ourSpkKp : KeyPair} {kp : KyberPayload}
    {kpkPub kpkSec : List (BitVec 8)}
    {ourIk : IdentityKey} {ourIdSk : PrivateKey}
    {bobSd0 : ProtoSessionData} {localRegId : BitVec 32}
    (ha : B14MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3328 ≤ rb0.sp.toNat)
    (hrem : 1184 + m.mallocStackNeed + m.freeStackNeed + cliStoresSpqrOps.pollStack +
      synOpkProtocolOps.callStack ≤ rem)
    (hdvr_id : DirValidRead entries [] chIdOwn idKeyPairFileBytes)
    (hdvr_reg : DirValidRead entries [] chIdOwn regIdFileBytes)
    (hkp : pm.kyberPayload = some kp) (hterm : Kyber1024DecapsTerminates kpkSec)
    (hopk : pm.preKeyId = none)
    (hid_kp : evalGetIdentityKeyPair entries chIdOwn = some (ourIk, ourIdSk))
    (hbob : synOpkProtocolOps.bobEval ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kpkPub kpkSec
      kp.ciphertext none (isSameAccountBool ourIk lName pm.identityKey rName) ourSpkKp =
      .ok bobSd0)
    (hreg : evalGetLocalRegId entries chIdOwn = some localRegId)
    (hpa : (cliStoresSpqrOps.keyPollPhys + synOpkProtocolOps.callPhys + mallocPhysCost 16) +
      (cliStoresSpqrOps.pollPhys + synOpkProtocolOps.callPhys) ≤ pa)
    (hsa : (cliStoresSpqrOps.keyPollSlots + synOpkProtocolOps.callSlots + mallocSlotsCost 16) +
      (cliStoresSpqrOps.pollSlots + synOpkProtocolOps.callSlots) ≤ sa)
    (hsp3 : r748.sp = rb0.sp - 0xd00#64) (hx0_3 : r748.x0 = idKpFut)
    (hx1_3 : r748.x1 = pl.atomAddr getIdentityKeyPairFutVtAtom.id) (hx19_3 : r748.x19 = a.futPtr)
    (hx20_3 : r748.x20 = a.pollSretPtr) (hx24_3 : r748.x24 = a.futPtr + 0x4f2#64)
    (hx25_3 : r748.x25 = (rb0.sp - 0xd00#64) + 0x390#64) (hx26_3 : r748.x26 = a.cxPtr)
    (hx27_3 : r748.x27 = a.futPtr + 0x390#64) (hx29_3 : r748.x29 = rb0.sp - 0x60#64)
    (hsimd3 : SimdV10To15Eq rb0 r748)
    (hcont : ∀ (pko20 : List (BitVec 8)) (r162c : MachineRegs) (pa5 sa5 : Nat),
      let bobSd : ProtoSessionData :=
        { bobSd0 with remoteRegistrationId := pm.registrationId, localRegistrationId := localRegId }
      MdpPko20Match (some (kp.preKeyId, pm.signedPreKeyId)) none pko20 →
      r162c.sp = rb0.sp - 0xd00#64 → r162c.x19 = a.futPtr → r162c.x20 = a.pollSretPtr →
      r162c.x25 = a.remoteAddrPtr → r162c.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 r162c →
      pa - ((cliStoresSpqrOps.keyPollPhys + synOpkProtocolOps.callPhys + mallocPhysCost 16) +
        (cliStoresSpqrOps.pollPhys + synOpkProtocolOps.callPhys)) ≤ pa5 →
      sa - ((cliStoresSpqrOps.keyPollSlots + synOpkProtocolOps.callSlots + mallocSlotsCost 16) +
        (cliStoresSpqrOps.pollSlots + synOpkProtocolOps.callSlots)) ≤ sa5 →
      let spF := rb0.sp - 0xd00#64
      Reaches onExit (pl.atomAddr bug14MdpAtom.id + 0x162c#64)
        (ctx ∗ regsOwn r162c ∗ StackBelow spF rem ∗
          SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some bobSd) ∗
          ptsToUninit (a.futPtr + 0x250#64) 8 ∗
          ptsTo (a.futPtr + 0x258#64) .full pko20 ∗
          ptsToUninit (a.futPtr + 0x26c#64) 20 ∗
          ptsToUninit (a.futPtr + 0x280#64) 24 ∗
          ptsToUninit (a.futPtr + 0x298#64) 20 ∗
          ptsToUninit (a.futPtr + 0x2ac#64) 20 ∗
          ptsToU8 (a.futPtr + 0x2c0#64) .full 0#8 ∗
          ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
          ptsToUninit (spF + 8#64) 0xb8 ∗
          ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
          ptsToU64 (spF + 0xc8#64) .full (a.ctPtr + 0xc8#64) ∗
          ptsToUninit (spF + 0xd0#64) 0xbc0 ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
          CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
          DirOwn m.Block a.identityStorePtr 1#64 0 .full chIdOwn ∗
          fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa5 sa5 ∗ Frame) post) :
    let spF := rb0.sp - 0xd00#64
    Reaches onExit (pl.atomAddr bug14MdpAtom.id + 0x0748#64)
      (ctx ∗ regsOwn r748 ∗ StackBelow spF rem ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] none ∗
        ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗
        ptsToU8 (a.futPtr + 0x2c0#64) .full 0#8 ∗
        ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗
        B14PpiEnv pl a ∗
        KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗
        KemKeyPairOwn m.Block (a.futPtr + 0x3d8#64) .full kpkPub kpkSec ∗
        ptsToU64 (a.futPtr + 0x488#64) .full (a.ctPtr + 0x90#64) ∗
        ptsToUninit (a.futPtr + 0x490#64) 0x20 ∗
        LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptKeyPairAt (a.futPtr + 0x4b0#64) .full none ∗
        ptsToU8 (a.futPtr + 0x4f1#64) .full 1#8 ∗
        ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗
        ptsToUninit (a.futPtr + 0x4f3#64) 5 ∗
        ptsToU64 (a.futPtr + 0x4f8#64) .full idKpFut ∗
        ptsToU64 (a.futPtr + 0x500#64) .full (pl.atomAddr getIdentityKeyPairFutVtAtom.id) ∗
        ptsToUninit (a.futPtr + 0x508#64) 0x2d0 ∗
        BoxedFuture16SelfOwn m.Block idKpFut a.identityStorePtr 0#8 ∗
        ptsToUninit (spF + 8#64) 0x98 ∗
        ptsToU64 (spF + 0xa0#64) .full (a.futPtr + 0x4f2#64) ∗
        ptsToUninit (spF + 0xa8#64) 0x10 ∗
        ptsToU64 (spF + 0xb8#64) .full (a.futPtr + 0x398#64) ∗
        ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
        ptsToUninit (spF + 0xc8#64) 0xbc8 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
        CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
        DirOwn m.Block a.identityStorePtr 1#64 0 .full chIdOwn ∗
        fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa sa ∗ Frame) post := by
  have hrt : ctx ⊢ RuntimeLoadedCtx pl := sdeps.runtimeCtx
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (b14_stage2c_id_bob_ok m a pext sdeps
      (rb0 := rb0) (r748 := r748) (rem := rem) (pa := pa) (sa := sa)
      (idKpFut := idKpFut) (ourOpkKp := none)
      hplR hno_ven hmc_sym hmc_code hmdp hrt hm hvt ha hsp0 hf_le
      (by omega) (by omega) (by omega) hkp hdvr_id hid_kp hterm hbob
      hsp3 hx0_3 hx1_3 hx19_3 hx20_3 hx24_3 hx25_3 hx26_3 hx27_3 hx29_3 hsimd3
      fun localRegFut r984 pa4 sa4 hsp4 hx0_4 hx1_4 hx19_4 hx20_4 hx24_4 hx26_4 hx27_4
        hx29_4 hsimd4 hpa4 hsa4 => ?_)
  have hacb : synOpkProtocolOps.archiveCurrBounded none := trivial
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (b14_stage2d_reg_promote_ok m a pext sdeps
      (rb0 := rb0) (r984 := r984) (rem := rem) (pa := pa4) (sa := sa4)
      (localRegFut := localRegFut)
      hplR hno_ven hmc_sym hmc_code hmdp hrt hm hdppi
      ha hsp0 hf_le (by omega) (by omega) (by omega) hdvr_reg hreg hkp hopk hacb
      hsp4 hx0_4 hx1_4 hx19_4 hx20_4 hx24_4 hx26_4 hx27_4 hx29_4 hsimd4
      fun pko20 r162c pa5 sa5 hpko_match hsp5 hx19_5 hx20_5 hx25_5 hx29_5
        hsimd5 hpa5 hsa5 => ?_)
  exact Reaches.mono_pre (by sep_perm)
    (hcont pko20 r162c pa5 sa5 hpko_match hsp5 hx19_5 hx20_5 hx25_5 hx29_5
      hsimd5 (by omega) (by omega))

set_option maxHeartbeats 600000 in
private theorem b14_mdp_front_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    {abortEnv Frame : SepProp} {post : BitVec 64 → SepProp}
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmc_sym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hmdp : ctx ⊢ CodeAtomLoaded bug14MdpAtom pl)
    (hdppi : ctx ⊢ CodeAtomLoaded bug14DropPpiAtom pl)
    (hdropSpe : ctx ⊢ CodeAtomLoaded bug14DropSpeAtom pl)
    (hdropSpeJt : ctx ⊢ RODataAtomLoaded bug14DropSpeJtAtom pl)
    (hcst20 : ctx ⊢ RODataAtomLoaded bug14Cst16Off20Atom pl)
    (hcst30 : ctx ⊢ RODataAtomLoaded bug14Cst16Off30Atom pl)
    (hlan88 : ctx ⊢ RODataAtomLoaded bug14Lanon88Atom pl)
    (hrtMod : RuntimeSatisfiesModule pl)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hm : ctx ⊢ m.Ctx)
    (pext : CliExtProtocol onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps abortEnv)
    (sdeps : CliExtStoresSpqr onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps cliStoresSpqrOps abortEnv)
    {rb0 : MachineRegs} {rem pa sa : Nat} {dqCt dqR dqL dqSpk dqFs : Dfrac}
    {entries : FsPath → Option FsEntry} {pm : PreKeySignalMessage}
    {innerAddrs : Option (List (BitVec 8))} {rName lName : List (BitVec 8)}
    {rDev lDev : BitVec 8} {chIdOwn chIdPeers chSpk chKpkOt chKpkLr chSess : DirChanges}
    {spkRec : SignedPreKeyRecordStructure} {ourSpkKp : KeyPair} {kp : KyberPayload}
    {kpkRec : SignedPreKeyRecordStructure} {kpkPub kpkSec : List (BitVec 8)}
    {ourIk : IdentityKey} {ourIdSk : PrivateKey} {bobSd0 : ProtoSessionData}
    {localRegId : BitVec 32}
    (ha : B14MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0)
    (hrx0 : rb0.x0 = a.pollSretPtr) (hrx1 : rb0.x1 = a.futPtr) (hrx2 : rb0.x2 = a.cxPtr)
    (hrem : 3328 + 1184 + m.mallocStackNeed + m.freeStackNeed + cliStoresSpqrOps.pollStack +
      synOpkProtocolOps.callStack ≤ rem)
    (hrn : rName.length ≤ 8180)
    (hdvr_s : DirValidRead entries sessionsDirBytes chSess (addressTextBytes rName rDev))
    (hdvr_p : DirValidRead entries identitiesDirBytes chIdPeers rName)
    (hdvr_id : DirValidRead entries [] chIdOwn idKeyPairFileBytes)
    (hdvr_reg : DirValidRead entries [] chIdOwn regIdFileBytes)
    (hdvr_spk : DirValidRead entries signedPreKeysDirBytes chSpk (decimalBytes pm.signedPreKeyId.toNat))
    (hb_spk : SpkFileBounded entries signedPreKeysDirBytes chSpk (decimalBytes pm.signedPreKeyId.toNat))
    (hdeser_b : ∀ bs, dirGetOpt entries sessionsDirBytes chSess (addressTextBytes rName rDev) = some bs →
      bs ≠ [] → cliStoresSpqrOps.sessDeserBounded bs)
    (hload_none : evalLoadSession cliStoresSpqrOps.sessDec entries chSess rName rDev = some none)
    (hpeer_none : evalPeerIdentity entries chIdPeers rName = some none)
    (hprom_bnd : synOpkProtocolOps.promoteMatchingBounded [] none)
    (hprom_false : synOpkProtocolOps.promoteMatch [] none pm.messageVersion.toNat pm.baseKey.serialize =
      some (false, [], none))
    (hspk : evalGetSignedPreKey entries chSpk pm.signedPreKeyId = some spkRec)
    (hspk_kp : curveKeyPairDecode spkRec.publicKey spkRec.privateKey = .ok ourSpkKp)
    (hkp : pm.kyberPayload = some kp)
    (hv_ot : DirValidRead entries oneTimeKyberDirBytes chKpkOt (decimalBytes kp.preKeyId.toNat))
    (hb_ot : SpkFileBounded entries oneTimeKyberDirBytes chKpkOt (decimalBytes kp.preKeyId.toNat))
    (hv_lr : DirValidRead entries lastResortKyberDirBytes chKpkLr (decimalBytes kp.preKeyId.toNat))
    (hb_lr : SpkFileBounded entries lastResortKyberDirBytes chKpkLr (decimalBytes kp.preKeyId.toNat))
    (hkpk : evalGetKyberPreKey entries chKpkOt chKpkLr kp.preKeyId = some kpkRec)
    (hkpk_kp : kemKeyPairOpt kpkRec.publicKey kpkRec.privateKey = some (kpkPub, kpkSec))
    (hterm : Kyber1024DecapsTerminates kpkSec)
    (hopk : pm.preKeyId = none)
    (hid_kp : evalGetIdentityKeyPair entries chIdOwn = some (ourIk, ourIdSk))
    (hbob : synOpkProtocolOps.bobEval ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kpkPub kpkSec
      kp.ciphertext none (isSameAccountBool ourIk lName pm.identityKey rName) ourSpkKp =
      .ok bobSd0)
    (hreg : evalGetLocalRegId entries chIdOwn = some localRegId)
    (hpa : (mallocPhysCost 24 + cliStoresSpqrOps.sessPollPhys + mallocPhysCost 32 +
      cliStoresSpqrOps.pollPhys + mallocPhysCost 33 + synOpkProtocolOps.callPhys) +
      (mallocPhysCost 16 + cliStoresSpqrOps.spkPollPhys + mallocPhysCost 16) +
      (cliStoresSpqrOps.kpkPollPhys + mallocPhysCost 1568 + mallocPhysCost 3168 +
        mallocPhysCost 21 + mallocPhysCost 16) +
      (cliStoresSpqrOps.keyPollPhys + synOpkProtocolOps.callPhys + mallocPhysCost 16) +
      (cliStoresSpqrOps.pollPhys + synOpkProtocolOps.callPhys) ≤ pa)
    (hsa : (mallocSlotsCost 24 + cliStoresSpqrOps.sessPollSlots + mallocSlotsCost 32 +
      cliStoresSpqrOps.pollSlots + mallocSlotsCost 33 + synOpkProtocolOps.callSlots) +
      (mallocSlotsCost 16 + cliStoresSpqrOps.spkPollSlots + mallocSlotsCost 16) +
      (cliStoresSpqrOps.kpkPollSlots + mallocSlotsCost 1568 + mallocSlotsCost 3168 +
        mallocSlotsCost 21 + mallocSlotsCost 16) +
      (cliStoresSpqrOps.keyPollSlots + synOpkProtocolOps.callSlots + mallocSlotsCost 16) +
      (cliStoresSpqrOps.pollSlots + synOpkProtocolOps.callSlots) ≤ sa)
    (hcont : 3328 ≤ rb0.sp.toNat → ∀ (pko20 : List (BitVec 8)) (r162c : MachineRegs) (pa5 sa5 : Nat),
      let bobSd : ProtoSessionData :=
        { bobSd0 with remoteRegistrationId := pm.registrationId, localRegistrationId := localRegId }
      MdpPko20Match (some (kp.preKeyId, pm.signedPreKeyId)) none pko20 →
      r162c.sp = rb0.sp - 0xd00#64 → r162c.x19 = a.futPtr → r162c.x20 = a.pollSretPtr →
      r162c.x25 = a.remoteAddrPtr → r162c.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 r162c →
      pa - ((mallocPhysCost 24 + cliStoresSpqrOps.sessPollPhys + mallocPhysCost 32 +
        cliStoresSpqrOps.pollPhys + mallocPhysCost 33 + synOpkProtocolOps.callPhys) +
        (mallocPhysCost 16 + cliStoresSpqrOps.spkPollPhys + mallocPhysCost 16) +
        (cliStoresSpqrOps.kpkPollPhys + mallocPhysCost 1568 + mallocPhysCost 3168 +
          mallocPhysCost 21 + mallocPhysCost 16) +
        (cliStoresSpqrOps.keyPollPhys + synOpkProtocolOps.callPhys + mallocPhysCost 16) +
        (cliStoresSpqrOps.pollPhys + synOpkProtocolOps.callPhys)) ≤ pa5 →
      sa - ((mallocSlotsCost 24 + cliStoresSpqrOps.sessPollSlots + mallocSlotsCost 32 +
        cliStoresSpqrOps.pollSlots + mallocSlotsCost 33 + synOpkProtocolOps.callSlots) +
        (mallocSlotsCost 16 + cliStoresSpqrOps.spkPollSlots + mallocSlotsCost 16) +
        (cliStoresSpqrOps.kpkPollSlots + mallocSlotsCost 1568 + mallocSlotsCost 3168 +
          mallocSlotsCost 21 + mallocSlotsCost 16) +
        (cliStoresSpqrOps.keyPollSlots + synOpkProtocolOps.callSlots + mallocSlotsCost 16) +
        (cliStoresSpqrOps.pollSlots + synOpkProtocolOps.callSlots)) ≤ sa5 →
      let spF := rb0.sp - 0xd00#64
      Reaches onExit (pl.atomAddr bug14MdpAtom.id + 0x162c#64)
        (ctx ∗ regsOwn r162c ∗ StackBelow spF (rem - 3328) ∗
          ptsToUninit a.futPtr 0x70 ∗
          MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
          SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some bobSd) ∗
          ptsToUninit (a.futPtr + 0x250#64) 8 ∗
          ptsTo (a.futPtr + 0x258#64) .full pko20 ∗
          ptsToUninit (a.futPtr + 0x26c#64) 20 ∗
          ptsToUninit (a.futPtr + 0x280#64) 24 ∗
          ptsToUninit (a.futPtr + 0x298#64) 20 ∗
          ptsToUninit (a.futPtr + 0x2ac#64) 20 ∗
          ptsToU8 (a.futPtr + 0x2c0#64) .full 0#8 ∗
          ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
          ptsToUninit spF 0xc0 ∗
          ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
          ptsToU64 (spF + 0xc8#64) .full (a.ctPtr + 0xc8#64) ∗
          ptsToUninit (spF + 0xd0#64) 0xbc0 ∗
          MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
          CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
          DirOwn m.Block a.identityStorePtr 1#64 0 .full chIdOwn ∗
          DirOwn m.Block (a.identityStorePtr + 40#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
          DirOwn m.Block a.signedPreKeyStorePtr
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗
          DirOwn m.Block a.kyberPreKeyStorePtr
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full chKpkOt ∗
          DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full chKpkLr ∗
          DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
          fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa5 sa5 ∗ Frame) post) :
    Reaches onExit (pl.atomAddr bug14MdpAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp rem ∗
        MdpFutureInitOwn pl a.futPtr a.ctPtr a.remoteAddrPtr a.localAddrPtr
          a.sessionStorePtr a.identityStorePtr a.preKeyStorePtr a.signedPreKeyStorePtr
          a.kyberPreKeyStorePtr a.csprngPtr ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
        CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
        DirOwn m.Block a.identityStorePtr 1#64 0 .full chIdOwn ∗
        DirOwn m.Block (a.identityStorePtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block a.signedPreKeyStorePtr
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗
        DirOwn m.Block a.kyberPreKeyStorePtr
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full chKpkOt ∗
        DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full chKpkLr ∗
        DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa sa ∗ Frame) post := by
  refine Reaches.mono_pre (by sep_perm)
    (b14_mdp_front1_ok m a
      (rb0 := rb0) (rem := rem) (pa := pa) (sa := sa)
      (dqCt := dqCt) (dqR := dqR) (dqSpk := dqSpk) (dqFs := dqFs) (innerAddrs := innerAddrs)
      (Frame := CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
        DirOwn m.Block a.identityStorePtr 1#64 0 .full chIdOwn ∗ Frame)
      hplR hno_ven hmc_sym hmc_code hmdp hdropSpe hdropSpeJt hcst20 hcst30 hlan88
      hrtMod hvt hlog hm pext sdeps
      ha hsp0 hrx0 hrx1 hrx2 (by omega) hrn hdvr_s hdvr_p hdvr_spk hb_spk
      hdeser_b hload_none hpeer_none hprom_bnd hprom_false
      hspk hspk_kp hkp hv_ot hb_ot hv_lr hb_lr hkpk hkpk_kp hopk (by omega) (by omega)
      fun hf_le idKpFut r748 pa3 sa3 hsp3 hx0_3 hx1_3 hx19_3 hx20_3 hx24_3 hx25_3
        hx26_3 hx27_3 hx29_3 hsimd3 hpa3 hsa3 => ?_)
  refine Reaches.mono_pre (by sep_perm)
    (b14_mdp_front2_ok m a
      (rb0 := rb0) (r748 := r748) (rem := rem - 3328) (pa := pa3) (sa := sa3)
      (idKpFut := idKpFut)
      (dqCt := dqCt) (dqR := dqR) (dqL := dqL) (dqFs := dqFs)
      (innerAddrs := innerAddrs) (rDev := rDev) (lDev := lDev)
      (Frame := ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        ptsToU64 (rb0.sp - 0xd00#64) .full 0#64 ∗
        MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
        DirOwn m.Block (a.identityStorePtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block a.signedPreKeyStorePtr
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗
        DirOwn m.Block a.kyberPreKeyStorePtr
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full chKpkOt ∗
        DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full chKpkLr ∗
        DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗ Frame)
      hplR hno_ven hmc_sym hmc_code hmdp hdppi hvt hm pext sdeps
      ha hsp0 hf_le (by omega) hdvr_id hdvr_reg hkp hterm hopk
      hid_kp hbob hreg (by omega) (by omega)
      hsp3 hx0_3 hx1_3 hx19_3 hx20_3 hx24_3 hx25_3 hx26_3 hx27_3 hx29_3 hsimd3
      fun pko20 r162c pa5 sa5 hpko_match hsp5 hx19_5 hx20_5 hx25_5 hx29_5
        hsimd5 hpa5 hsa5 => ?_)
  refine reaches_forget_u64 (rb0.sp - 0xd00#64) _ (by sep_frame; exact Entails.rfl) ?_
  sep_rw [uninit_merge (rb0.sp - 0xd00#64) 8 0xb8 0xc0]
  exact Reaches.mono_pre (by sep_perm)
    (hcont hf_le pko20 r162c pa5 sa5 hpko_match hsp5 hx19_5 hx20_5 hx25_5 hx29_5
      hsimd5 (by omega) (by omega))

set_option maxHeartbeats 800000 in
private theorem b14_mdp_back_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    {abortEnv Frame Out : SepProp}
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmc_sym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hmdp : ctx ⊢ CodeAtomLoaded bug14MdpAtom pl)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hm : ctx ⊢ m.Ctx)
    (pext : CliExtProtocol onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps abortEnv)
    (sdeps : CliExtStoresSpqr onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps cliStoresSpqrOps abortEnv)
    (hpool : SynOpkPool onExit pl ctx m bug14ChainCloneId)
    (htry_dec : ∀ sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
      sd sm smAddrs msgType sessType sN sD rN rD tape pa sa,
      AbiCallOk onExit (pl.atomAddr bug14TryDecryptId) ctx
        (tryDecryptWithStateSpec m realCrypto.F realPqxdhPrims.K synOpkProtocolOps abortEnv
          sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
          sd sm smAddrs msgType sessType sN sD rN rD tape pa sa))
    (hdrop_ss : ∀ ptr sd pa sa,
      AbiCallOk onExit (pl.atomAddr bug14DropSsId) ctx
        (dropGlueSessionStructureSpec m.Heap m.Block ptr sd pa sa m.freeStackNeed))
    {rb0 r162c : MachineRegs} {rem pa sa : Nat} {nextPtr : BitVec 64}
    {dqCt dqR dqL dqFs dqTape : Dfrac} {entries : FsPath → Option FsEntry}
    {pm : PreKeySignalMessage} {kp : KyberPayload}
    {innerAddrs : Option (List (BitVec 8))} {rName lName : List (BitVec 8)}
    {rDev lDev : BitVec 8} {chIdPeers chKpkOt chKpkLr chSess chKpkOt' chKpkLr' : DirChanges}
    {tape : List (BitVec 8)} {bobSd sd'' : ProtoSessionData} {pko20 pt serBs : List (BitVec 8)}
    (ha : B14MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3328 ≤ rb0.sp.toNat)
    (hrem : 256 + tryDecryptStackNeed m synOpkProtocolOps + synOpkProtocolOps.callStack +
      cliStoresSpqrOps.pollStack + m.mallocStackNeed + m.freeStackNeed ≤ rem)
    (hrn : rName.length ≤ 8180) (hch_peers : chIdPeers.length ≤ 64)
    (hch_ot : chKpkOt.length ≤ 64) (hch_lr : chKpkLr.length ≤ 64) (hch_sess : chSess.length ≤ 64)
    (hinner_addrs : innerAddrs = pm.message.addresses)
    (hpko_match : MdpPko20Match (some (kp.preKeyId, pm.signedPreKeyId)) none pko20)
    (hshape : FreshBobCloneShape bobSd)
    (hready : SessionTargetReady realCrypto.F realPqxdhPrims.K synOpkProtocolOps bobSd pm
      rName rDev lName lDev tape)
    (hver_eq : (if bobSd.sessionVersion == 0#32 then 2#32 else bobSd.sessionVersion) =
      pm.message.messageVersion.zeroExtend 32)
    (htry_ok : evalTryDecryptWithState realCrypto.F realPqxdhPrims.K synOpkProtocolOps
      bobSd pm.message .preKey rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) tape =
      .ok (pt, sd''))
    (hdvr_p : DirValidRead entries identitiesDirBytes chIdPeers rName)
    (hpeer_none : evalPeerIdentity entries chIdPeers rName = some none)
    (hv_ot : DirValidRead entries oneTimeKyberDirBytes chKpkOt (decimalBytes kp.preKeyId.toNat))
    (hv_lr_bk : DirValidRead entries lastResortKyberDirBytes chKpkLr
      (decimalBytes kp.preKeyId.toNat ++ baseKeysSuffixBytes))
    (hmark_ok : evalMarkKyberUsed entries chKpkOt chKpkLr kp.preKeyId pm.signedPreKeyId pm.baseKey =
      (true, chKpkOt', chKpkLr'))
    (hser_bnd : cliStoresSpqrOps.sessSerBounded [] (some sd''))
    (hser_ok : cliStoresSpqrOps.sessEnc [] (some sd'') = some serBs)
    (hpa : (SMALL_POOL_ENTRY_PHYS + amortizedSessionClonePhysCost bobSd) +
      (tryDecryptPhysCost synOpkProtocolOps pm.message.ciphertext.length +
        synOpkProtocolOps.callPhys) +
      (mallocPhysCost 32 + cliStoresSpqrOps.pollPhys +
        mallocPhysCost 32 + cliStoresSpqrOps.keyPollPhys) +
      (mallocPhysCost 32 + cliStoresSpqrOps.sessPollPhys) ≤ pa)
    (hsa : (SMALL_POOL_ENTRY_SLOTS + amortizedSessionCloneSlotsCost bobSd) +
      (tryDecryptSlotsCost synOpkProtocolOps pm.message.ciphertext.length +
        synOpkProtocolOps.callSlots) +
      (mallocSlotsCost 32 + cliStoresSpqrOps.pollSlots +
        mallocSlotsCost 32 + cliStoresSpqrOps.keyPollSlots) +
      (mallocSlotsCost 32 + cliStoresSpqrOps.sessPollSlots) ≤ sa)
    (hsp5 : r162c.sp = rb0.sp - 0xd00#64) (hx19_5 : r162c.x19 = a.futPtr)
    (hx20_5 : r162c.x20 = a.pollSretPtr) (hx25_5 : r162c.x25 = a.remoteAddrPtr)
    (hx29_5 : r162c.x29 = rb0.sp - 0x60#64) (hsimd5 : SimdV10To15Eq rb0 r162c)
    (hout : ∀ paFin saFin np' tp',
      pa - ((SMALL_POOL_ENTRY_PHYS + amortizedSessionClonePhysCost bobSd) +
        (tryDecryptPhysCost synOpkProtocolOps pm.message.ciphertext.length +
          synOpkProtocolOps.callPhys) +
        (mallocPhysCost 32 + cliStoresSpqrOps.pollPhys +
          mallocPhysCost 32 + cliStoresSpqrOps.keyPollPhys) +
        (mallocPhysCost 32 + cliStoresSpqrOps.sessPollPhys)) ≤ paFin →
      sa - ((SMALL_POOL_ENTRY_SLOTS + amortizedSessionCloneSlotsCost bobSd) +
        (tryDecryptSlotsCost synOpkProtocolOps pm.message.ciphertext.length +
          synOpkProtocolOps.callSlots) +
        (mallocSlotsCost 32 + cliStoresSpqrOps.pollSlots +
          mallocSlotsCost 32 + cliStoresSpqrOps.keyPollSlots) +
        (mallocSlotsCost 32 + cliStoresSpqrOps.sessPollSlots)) ≤ saFin →
      (PollReadyVecResultOwn m.Block a.pollSretPtr (some pt) ∗
        ptsToUninit a.futPtr 0x2c0 ∗ ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
        ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
        CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
        DirOwn m.Block (a.identityStorePtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full
          (dirUpsert chIdPeers rName pm.identityKey.publicKey.serialize) ∗
        DirOwn m.Block a.kyberPreKeyStorePtr
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full chKpkOt' ∗
        DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full chKpkLr' ∗
        DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full
          (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗
        CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗ fdCredit 1 ∗
        fsEntries dqFs entries ∗ m.Heap paFin saFin ∗ Frame) ⊢ Out) :
    let spF := rb0.sp - 0xd00#64
    Reaches onExit (pl.atomAddr bug14MdpAtom.id + 0x162c#64)
      (ctx ∗ regsOwn r162c ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
        ptsToUninit a.futPtr 0x70 ∗
        MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some bobSd) ∗
        ptsToUninit (a.futPtr + 0x250#64) 8 ∗
        ptsTo (a.futPtr + 0x258#64) .full pko20 ∗
        ptsToUninit (a.futPtr + 0x26c#64) 20 ∗
        ptsToUninit (a.futPtr + 0x280#64) 24 ∗
        ptsToUninit (a.futPtr + 0x298#64) 20 ∗
        ptsToUninit (a.futPtr + 0x2ac#64) 20 ∗
        ptsToU8 (a.futPtr + 0x2c0#64) .full 0#8 ∗
        ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
        ptsToUninit spF 0xc0 ∗
        ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
        ptsToU64 (spF + 0xc8#64) .full (a.ctPtr + 0xc8#64) ∗
        ptsToUninit (spF + 0xd0#64) 0xbc0 ∗
        MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
        CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
        DirOwn m.Block (a.identityStorePtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block a.kyberPreKeyStorePtr
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full chKpkOt ∗
        DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full chKpkLr ∗
        DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ fdCredit 1 ∗
        fsEntries dqFs entries ∗ m.Heap pa sa ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 3328) ∗ Out) := by
  have hrt : ctx ⊢ RuntimeLoadedCtx pl := sdeps.runtimeCtx
  -- Stage 3a (`+0x162c -> +0x1be4`)
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (b14_stage3a_clone_ok m a
      (rb0 := rb0) (r162c := r162c) (rem := rem) (pa := pa) (sa := sa)
      hplR hno_ven hmc_sym hmc_code hmdp hrt hpool ha hsp0 hf_le
      (by omega) hpko_match.1 hshape hready.1 hver_eq (by omega) (by omega)
      hsp5 hx19_5 hx20_5 hx25_5 hx29_5 hsimd5
      fun r1be4 pa8 sa8 hsp8 hx19_8 hx20_8 hx27_8 hsimd8 hpa8 hsa8 => ?_)
  -- Stage 3b (`+0x1be4 -> +0x3444`)
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (b14_stage3b_try_and_set_ok m a pext hmdp hno_ven hlog hmc_sym hmc_code htry_dec
      (rb0 := rb0) (r1be4 := r1be4) (rem := rem) (pa := pa8) (sa := sa8)
      ha hsp0 hf_le (by omega) hinner_addrs hready.2.2.2.2.1 htry_ok (by omega) (by omega)
      hsp8 hx19_8 hx20_8 hx27_8 hsimd8
      fun r3444 pa9 sa9 np' tp' hsp9 hx19_9 hx20_9 hx23_9 hx25_9 hx26_9 hx27_9 hsimd9 hpa9 hsa9 => ?_)
  -- Stage 4a (`+0x3444 -> +0x034c`)
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (b14_stage4a_save_id_mark_kpk_ok m a sdeps
      (rb0 := rb0) (r3444 := r3444) (rem := rem) (pa := pa9) (sa := sa9)
      hplR hno_ven hmdp hrt hm hvt
      ha hsp0 hf_le (by omega) hrn hch_peers hch_ot hch_lr hdvr_p hpeer_none
      hv_ot hv_lr_bk hmark_ok hpko_match (by omega) (by omega)
      hsp9 hx19_9 hx20_9 hx23_9 hx25_9 hx26_9 hx27_9 hsimd9
      fun r034c futK vecBs24 tail40K paK saK hspK hx19_K hx20_K hx23_K hx25_K hx26_K hx27_K
        hsimdK hfutK_nz hfutK_32 hvec24 ht40K hpaK hsaK => ?_)
  -- Stage 4b (`+0x034c -> ret`)
  exact Reaches.mono_pre (by sep_perm)
    (b14_stage4b_store_and_ret_ok m a sdeps hplR hno_ven hmdp hrt hm hvt hdrop_ss
      (rb0 := rb0) (r034c := r034c) (rem := rem)
      (pa := paK) (sa := saK) (futK := futK) (dqR := dqR) (rName := rName) (rDev := rDev)
      (chSess := chSess) (sd'' := sd'') (pt := pt) (vecBs24 := vecBs24) (tail40K := tail40K)
      (serBs := serBs)
      (Frame := PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
        DirOwn m.Block (a.identityStorePtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full
          (dirUpsert chIdPeers rName pm.identityKey.publicKey.serialize) ∗
        DirOwn m.Block a.kyberPreKeyStorePtr
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full chKpkOt' ∗
        DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full chKpkLr' ∗
        CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗ fdCredit 1 ∗
        fsEntries dqFs entries ∗ Frame)
      (Out := Out)
      ha hsp0 hf_le (by omega) hrn hch_sess hser_bnd hser_ok
      hfutK_nz hfutK_32 hvec24 ht40K (by omega) (by omega)
      hspK hx19_K hx20_K hx23_K hx25_K hx26_K hx27_K hsimdK
      fun paFin saFin hpaFin hsaFin =>
        Entails.trans (by sep_perm) (hout paFin saFin np' tp' (by omega) (by omega)))

set_option maxHeartbeats 600000 in
/-- Full closure contract for `bug14MdpAtom` (`Synthetic/Bug14`), composing `b14_mdp_front_ok`
(Stages 1 + 2a..2d) and `b14_mdp_back_ok` (Stages 3a + 3b + 4a + 4b). -/
theorem bug14_mdp_closure_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (abortEnv : SepProp)
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmc_sym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hmdp : ctx ⊢ CodeAtomLoaded bug14MdpAtom pl)
    (hdppi : ctx ⊢ CodeAtomLoaded bug14DropPpiAtom pl)
    (hdropSpe : ctx ⊢ CodeAtomLoaded bug14DropSpeAtom pl)
    (hdropSpeJt : ctx ⊢ RODataAtomLoaded bug14DropSpeJtAtom pl)
    (hcst20 : ctx ⊢ RODataAtomLoaded bug14Cst16Off20Atom pl)
    (hcst30 : ctx ⊢ RODataAtomLoaded bug14Cst16Off30Atom pl)
    (hlan88 : ctx ⊢ RODataAtomLoaded bug14Lanon88Atom pl)
    (hrtMod : RuntimeSatisfiesModule pl)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hm : ctx ⊢ m.Ctx)
    (pext : CliExtProtocol onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps abortEnv)
    (sdeps : CliExtStoresSpqr onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps cliStoresSpqrOps abortEnv)
    (hpool : SynOpkPool onExit pl ctx m bug14ChainCloneId)
    (htry_dec : ∀ sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
      sd sm smAddrs msgType sessType sN sD rN rD tape pa sa,
      AbiCallOk onExit (pl.atomAddr bug14TryDecryptId) ctx
        (tryDecryptWithStateSpec m realCrypto.F realPqxdhPrims.K synOpkProtocolOps abortEnv
          sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
          sd sm smAddrs msgType sessType sN sD rN rD tape pa sa))
    (hdrop_ss : ∀ ptr sd pa sa,
      AbiCallOk onExit (pl.atomAddr bug14DropSsId) ctx
        (dropGlueSessionStructureSpec m.Heap m.Block ptr sd pa sa m.freeStackNeed))
    (pollSretPtr futPtr cxPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr
      csprngPtr wakerVt nextPtr : BitVec 64)
    (dqCt dqR dqL dqSpk dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr bug14MdpAtom.id) ctx
      (mdpClosureSpecFor m synOpkProtocolOps cliStoresSpqrOps v3Hops abortEnv
        pollSretPtr futPtr cxPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr
        csprngPtr wakerVt nextPtr dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs
        rName rDev lName lDev chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape
        physAvail slotsAvail) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [mdpClosureSpecFor]
  refine reaches_pure_4th fun ⟨hrx0, hrx1, hrx2,
      hp0, hp1, hp2, hf0, hf1, hf2, hx0, hx1, hx2, hc0, hc1, hc2,
      hr0, hr1, hl0, hl1, hs0, hs1, hi0, hi1, hi80, ho0, ho1, hspA0, hspA1,
      hk0, hk1, hk80, hcs0, hinner_addrs, _, hdom, hpa_avail, hsa_avail⟩ => ?_
  let a : MdpArgs :=
    { pollSretPtr, futPtr, cxPtr, ctPtr, remoteAddrPtr := remotePtr, localAddrPtr := localPtr,
      sessionStorePtr := sessPtr, identityStorePtr := idPtr, preKeyStorePtr := opkPtr,
      signedPreKeyStorePtr := spkPtr, kyberPreKeyStorePtr := kpkPtr, csprngPtr, wakerVt }
  have ha : B14MdpArgsValid a :=
    ⟨⟨hp0, hp1, hp2, hf0, hf1, hf2, hx0, hx1, hx2, hc0, hc1, hc2,
      hr0, hr1, hl0, hl1, hs0, hs1, hi0, hi1, ho0, ho1, hspA0, hspA1, hk0, hk1, hcs0⟩,
     hi80, hk80⟩
  change v3DecPrekeyDom entries pm rName rDev lName lDev
    chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape at hdom
  rcases hdom with ⟨hrn, _, _, _, _, _, _, _, _, _, hct_le_ser, _,
    hdvr_s, hdvr_p, hdvr_id, hdvr_reg, hdvr_spk, hb_spk,
    hch_peers, hch_ot, hch_lr, _, hch_sess,
    hload_none, hpeer_none, hprom_bnd, hprom_false,
    spkRec, ourSpkKp, kp, kpkRec, kpkPub, kpkSec,
    ourIk, ourIdSk, bobSd0, localRegId, pt, sd'', chKpkOt', chKpkLr', serBs,
    hspk, hspk_kp, hkp, _, _, hv_ot, hb_ot, hv_lr, hb_lr, hv_lr_bk,
    hkpk, hkpk_kp, hterm, hopk, hid_kp,
    hbob, hreg, hver_eq, hready, hshape, htry_ok, hmark_ok, hser_bnd, hser_ok⟩
  have hev_ok : v3Hops.decPrekeyEval entries pm rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape =
      .ok (pt, chIdOwn, dirUpsert chIdPeers rName pm.identityKey.publicKey.serialize,
        chKpkOt', chKpkLr', chOpk, dirUpsert chSess (addressTextBytes rName rDev) serBs) :=
    v3DecPrekeyEval_ok_of hspk hspk_kp hkp hkpk hkpk_kp hid_kp hbob hreg htry_ok hmark_ok hser_ok
  rw [hev_ok]
  simp only [LibsignalBinary.Proofs.Cli.HrmSpecs.HrmEval.isPanic, Bool.false_eq_true, ↓reduceIte,
    sepConj_emp]
  have hdeser_b : ∀ bs, dirGetOpt entries sessionsDirBytes chSess (addressTextBytes rName rDev) = some bs →
      bs ≠ [] → cliStoresSpqrOps.sessDeserBounded bs := fun bs hbs _ => by
    exfalso; unfold evalLoadSession at hload_none; rw [hbs] at hload_none
    cases hdec : cliStoresSpqrOps.sessDec bs <;> simp [hdec] at hload_none
  let bobSd : ProtoSessionData :=
    { bobSd0 with remoteRegistrationId := pm.registrationId, localRegistrationId := localRegId }
  let cFrontP := (mallocPhysCost 24 + cliStoresSpqrOps.sessPollPhys + mallocPhysCost 32 +
    cliStoresSpqrOps.pollPhys + mallocPhysCost 33 + synOpkProtocolOps.callPhys) +
    (mallocPhysCost 16 + cliStoresSpqrOps.spkPollPhys + mallocPhysCost 16) +
    (cliStoresSpqrOps.kpkPollPhys + mallocPhysCost 1568 + mallocPhysCost 3168 +
      mallocPhysCost 21 + mallocPhysCost 16) +
    (cliStoresSpqrOps.keyPollPhys + synOpkProtocolOps.callPhys + mallocPhysCost 16) +
    (cliStoresSpqrOps.pollPhys + synOpkProtocolOps.callPhys)
  let cBackP := (SMALL_POOL_ENTRY_PHYS + amortizedSessionClonePhysCost bobSd) +
    (tryDecryptPhysCost synOpkProtocolOps pm.message.ciphertext.length +
      synOpkProtocolOps.callPhys) +
    (mallocPhysCost 32 + cliStoresSpqrOps.pollPhys +
      mallocPhysCost 32 + cliStoresSpqrOps.keyPollPhys) +
    (mallocPhysCost 32 + cliStoresSpqrOps.sessPollPhys)
  let cFrontS := (mallocSlotsCost 24 + cliStoresSpqrOps.sessPollSlots + mallocSlotsCost 32 +
    cliStoresSpqrOps.pollSlots + mallocSlotsCost 33 + synOpkProtocolOps.callSlots) +
    (mallocSlotsCost 16 + cliStoresSpqrOps.spkPollSlots + mallocSlotsCost 16) +
    (cliStoresSpqrOps.kpkPollSlots + mallocSlotsCost 1568 + mallocSlotsCost 3168 +
      mallocSlotsCost 21 + mallocSlotsCost 16) +
    (cliStoresSpqrOps.keyPollSlots + synOpkProtocolOps.callSlots + mallocSlotsCost 16) +
    (cliStoresSpqrOps.pollSlots + synOpkProtocolOps.callSlots)
  let cBackS := (SMALL_POOL_ENTRY_SLOTS + amortizedSessionCloneSlotsCost bobSd) +
    (tryDecryptSlotsCost synOpkProtocolOps pm.message.ciphertext.length +
      synOpkProtocolOps.callSlots) +
    (mallocSlotsCost 32 + cliStoresSpqrOps.pollSlots +
      mallocSlotsCost 32 + cliStoresSpqrOps.keyPollSlots) +
    (mallocSlotsCost 32 + cliStoresSpqrOps.sessPollSlots)
  have hphys_tot : cFrontP + cBackP ≤
      handshakeDecPrekeyPhys synOpkProtocolOps cliStoresSpqrOps pm.serialized.length := by
    dsimp only [cFrontP, cBackP]
    unfold handshakeDecPrekeyPhys
    obtain ⟨hm16, hm21, hm24, hm32, hm33⟩ := b14_small_malloc_phys
    have hm1568 : mallocPhysCost 1568 ≤ 1085000 :=
      le_trans (mallocPhysCost_le_linear 1568) (by omega)
    have hm3168 : mallocPhysCost 3168 ≤ 1085000 :=
      le_trans (mallocPhysCost_le_linear 3168) (by omega)
    have hclone_p : amortizedSessionClonePhysCost bobSd ≤ 33554432 := hready.2.2.1
    have htry_p := tryDecryptPhysCost_le_linear synOpkProtocolOps pm.message.ciphertext.length
    have hsmall_p : SMALL_POOL_ENTRY_PHYS = 295168 := rfl
    omega
  have hslots_tot : cFrontS + cBackS ≤
      handshakeDecPrekeySlots synOpkProtocolOps cliStoresSpqrOps pm.serialized.length := by
    dsimp only [cFrontS, cBackS]
    unfold handshakeDecPrekeySlots
    have hm16 := mallocSlotsCost_le_const 16
    have hm21 := mallocSlotsCost_le_const 21
    have hm24 := mallocSlotsCost_le_const 24
    have hm32 := mallocSlotsCost_le_const 32
    have hm33 := mallocSlotsCost_le_const 33
    have hm1568 := mallocSlotsCost_le_const 1568
    have hm3168 := mallocSlotsCost_le_const 3168
    have hclone_s : amortizedSessionCloneSlotsCost bobSd ≤ 16384 := hready.2.2.2.1
    have htry_s := tryDecryptSlotsCost_le_const synOpkProtocolOps pm.message.ciphertext.length
    have hsmall_s : SMALL_POOL_ENTRY_SLOTS = 112 := rfl
    omega
  have hstack_front : 3328 + 1184 + m.mallocStackNeed + m.freeStackNeed +
      cliStoresSpqrOps.pollStack + synOpkProtocolOps.callStack ≤
      messageDecryptPrekeyClosureStack m synOpkProtocolOps cliStoresSpqrOps := by
    unfold messageDecryptPrekeyClosureStack; omega
  have hstack_back : 256 + tryDecryptStackNeed m synOpkProtocolOps + synOpkProtocolOps.callStack +
      cliStoresSpqrOps.pollStack + m.mallocStackNeed + m.freeStackNeed ≤
      messageDecryptPrekeyClosureStack m synOpkProtocolOps cliStoresSpqrOps - 3328 := by
    unfold messageDecryptPrekeyClosureStack; omega
  dsimp only [MdpEnvOwn]
  refine Reaches.mono_pre (by sep_perm)
    (b14_mdp_front_ok m a
      (rb0 := rb0) (rem := messageDecryptPrekeyClosureStack m synOpkProtocolOps cliStoresSpqrOps)
      (pa := physAvail) (sa := slotsAvail)
      (dqCt := dqCt) (dqR := dqR) (dqL := dqL) (dqSpk := dqSpk) (dqFs := dqFs)
      (innerAddrs := innerAddrs) (rDev := rDev) (lDev := lDev)
      (Frame := ptsToUninit a.pollSretPtr 48 ∗ MdpWakerCtxOwn cxPtr wakerVt ∗
        DirOwn m.Block a.preKeyStorePtr
          (pl.atomAddr LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_47Atom.id)
          17 .full chOpk ∗
        CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl)
      hplR hno_ven hmc_sym hmc_code hmdp hdppi hdropSpe hdropSpeJt hcst20 hcst30 hlan88
      hrtMod hvt hlog hm pext sdeps
      ha hsp0 hrx0 hrx1 hrx2 hstack_front hrn hdvr_s hdvr_p hdvr_id hdvr_reg hdvr_spk hb_spk
      hdeser_b hload_none hpeer_none hprom_bnd hprom_false
      hspk hspk_kp hkp hv_ot hb_ot hv_lr hb_lr hkpk hkpk_kp hterm hopk
      hid_kp hbob hreg (by omega) (by omega)
      fun hf_le pko20 r162c pa5 sa5 hpko_match hsp5 hx19_5 hx20_5 hx25_5 hx29_5
        hsimd5 hpa5 hsa5 => ?_)
  let Out :=
    ∃ₛ (paFin saFin : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)),
      ⌜physAvail - handshakeDecPrekeyPhys synOpkProtocolOps cliStoresSpqrOps pm.serialized.length ≤ paFin ∧
        slotsAvail - handshakeDecPrekeySlots synOpkProtocolOps cliStoresSpqrOps pm.serialized.length ≤ saFin⌝ ∗
      MdpClosureReadyPost m pollSretPtr futPtr cxPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr
        spkPtr kpkPtr wakerVt np' dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs (some pt)
        rName rDev lName lDev chIdOwn
        (dirUpsert chIdPeers rName pm.identityKey.publicKey.serialize) chSpk
        chKpkOt' chKpkLr' chOpk (dirUpsert chSess (addressTextBytes rName rDev) serBs) tp' paFin saFin
  refine Reaches.mono_post (fun pc' => sepConj_mono_right _ (sepExists_mono fun rb' =>
    sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ (Entails.of_eq ?_)))))
    (Reaches.mono_pre (by sep_perm)
      (b14_mdp_back_ok m a
        (rb0 := rb0) (r162c := r162c)
        (rem := messageDecryptPrekeyClosureStack m synOpkProtocolOps cliStoresSpqrOps - 3328)
        (pa := pa5) (sa := sa5) (nextPtr := nextPtr)
        (dqCt := dqCt) (dqR := dqR) (dqL := dqL) (dqFs := dqFs) (dqTape := dqTape)
        (entries := entries) (pm := pm) (kp := kp) (innerAddrs := innerAddrs)
        (rName := rName) (lName := lName) (rDev := rDev) (lDev := lDev)
        (chIdPeers := chIdPeers) (chKpkOt := chKpkOt) (chKpkLr := chKpkLr) (chSess := chSess)
        (chKpkOt' := chKpkOt') (chKpkLr' := chKpkLr') (tape := tape)
        (bobSd := bobSd) (sd'' := sd'') (pko20 := pko20) (pt := pt) (serBs := serBs)
        (Frame := MdpWakerCtxOwn cxPtr wakerVt ∗
          DirOwn m.Block a.identityStorePtr 1#64 0 .full chIdOwn ∗
          DirOwn m.Block a.signedPreKeyStorePtr
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗
          DirOwn m.Block a.preKeyStorePtr
            (pl.atomAddr LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_47Atom.id)
            17 .full chOpk)
        (Out := Out)
        hplR hno_ven hmc_sym hmc_code hmdp hvt hlog hm pext sdeps hpool htry_dec hdrop_ss
        ha hsp0 hf_le hstack_back hrn hch_peers hch_ot hch_lr hch_sess
        hinner_addrs hpko_match hshape hready hver_eq htry_ok hdvr_p hpeer_none
        hv_ot hv_lr_bk hmark_ok hser_bnd hser_ok (by omega) (by omega)
        hsp5 hx19_5 hx20_5 hx25_5 hx29_5 hsimd5
        fun paFin saFin np' tp' hpaFin hsaFin => ?_))
  · congr 1; omega
  · dsimp only [Out]
    refine Entails.trans ?_ (sepExists_intro _ paFin)
    refine Entails.trans ?_ (sepExists_intro _ saFin)
    refine Entails.trans ?_ (sepExists_intro _ np')
    refine Entails.trans ?_ (sepExists_intro _ tp')
    rw [pure_eq_emp ⟨by omega, by omega⟩, emp_sepConj]
    dsimp only [MdpClosureReadyPost, MdpEnvOwn, a]
    sep_perm

/-- End-to-end mutant `libsignal_cli_handshake::decrypt_prekey` contract for `Synthetic/Bug14`
(`bug14OuterAtom` + `bug14MdpAtom`), matching `HrmSpecs.handshakeDecryptPrekeySpec` on `v3Hops`. -/
theorem bug14_decrypt_prekey_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (abortEnv : SepProp)
    (pext : CliExtProtocol onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps abortEnv)
    (sdeps : CliExtStoresSpqr onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps cliStoresSpqrOps abortEnv)
    (hpool : SynOpkPool onExit pl ctx m bug14ChainCloneId)
    (hsym : pl.symAddr handshakeDecryptPrekeySym = pl.atomAddr bug14OuterAtom.id)
    (houter : ctx ⊢ CodeAtomLoaded bug14OuterAtom pl)
    (hmdp : ctx ⊢ CodeAtomLoaded bug14MdpAtom pl)
    (hdppi : ctx ⊢ CodeAtomLoaded bug14DropPpiAtom pl)
    (hdropSpe : ctx ⊢ CodeAtomLoaded bug14DropSpeAtom pl)
    (hdropSpeJt : ctx ⊢ RODataAtomLoaded bug14DropSpeJtAtom pl)
    (hcst20 : ctx ⊢ RODataAtomLoaded bug14Cst16Off20Atom pl)
    (hcst30 : ctx ⊢ RODataAtomLoaded bug14Cst16Off30Atom pl)
    (hlan88 : ctx ⊢ RODataAtomLoaded bug14Lanon88Atom pl)
    (hrtMod : RuntimeSatisfiesModule pl)
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hplR : RuntimePlacement pl) (hm : ctx ⊢ m.Ctx)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hmc_sym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (htry_dec : ∀ sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
      sd sm smAddrs msgType sessType sN sD rN rD tape pa sa,
      AbiCallOk onExit (pl.atomAddr bug14TryDecryptId) ctx
        (tryDecryptWithStateSpec m realCrypto.F realPqxdhPrims.K synOpkProtocolOps abortEnv
          sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
          sd sm smAddrs msgType sessType sN sD rN rD tape pa sa))
    (hdrop_ss : ∀ ptr sd pa sa,
      AbiCallOk onExit (pl.atomAddr bug14DropSsId) ctx
        (dropGlueSessionStructureSpec m.Heap m.Block ptr sd pa sa m.freeStackNeed))
    (hstack : handshakeDecPrekeyStack m synOpkProtocolOps cliStoresSpqrOps ≤ v3Hops.hrmStack)
    (sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr : BitVec 64)
    (dqCt dqR dqL dqSpk dqFs dqTape dqSp : Dfrac) (entries : FsPath → Option FsEntry)
    (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr handshakeDecryptPrekeySym) ctx
      (handshakeDecryptPrekeySpec m v3Hops abortEnv
        sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr
        dqCt dqR dqL dqSpk dqFs dqTape dqSp entries pm innerAddrs rName rDev lName lDev
        chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail) := by
  have hcode' : ctx ⊢ CodeAtomLoaded handshakeDecryptPrekeyAtom (bug14OuterRemap.apply pl) :=
    ctx_codeAtomLoaded_of_checkTwin houter bug14OuterAtom_twin_ok
  have hmap_out : bug14OuterRemap.idMapsTo handshakeDecryptPrekeyAtom.id bug14OuterAtom.id = true := by decide
  have hmap_mdp : bug14OuterRemap.idMapsTo messageDecryptPrekeyClosureAtom.id bug14MdpAtom.id = true := by decide
  have hmap_wk : bug14OuterRemap.idMapsTo cleanHsWakerVtId bug14WakerVtId = true := by decide
  have hsym' : pl.symAddr handshakeDecryptPrekeySym =
      (bug14OuterRemap.apply pl).atomAddr handshakeDecryptPrekeyAtom.id := by
    rw [bug14OuterRemap.apply_idMapsTo_addr hmap_out]; exact hsym
  have hv60' : (bug14OuterRemap.apply pl).veneerAt handshakeDecryptPrekeyAtom.id 0x60 = none := by
    rw [bug14OuterRemap.apply_idMapsTo_veneer hmap_out 0x60]; exact hno_ven _ _
  have hcl' : ∀ (pollSretPtr futPtr cxPtr csprngPtr : BitVec 64),
      AbiCallOk onExit ((bug14OuterRemap.apply pl).atomAddr messageDecryptPrekeyClosureAtom.id) ctx
        (mdpClosureSpecFor m synOpkProtocolOps cliStoresSpqrOps v3Hops abortEnv
          pollSretPtr futPtr cxPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr
          csprngPtr ((bug14OuterRemap.apply pl).atomAddr cleanHsWakerVtId) nextPtr
          dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs rName rDev lName lDev
          chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail) := by
    intro pollSretPtr futPtr cxPtr csprngPtr
    rw [bug14OuterRemap.apply_idMapsTo_addr hmap_mdp, bug14OuterRemap.apply_idMapsTo_addr hmap_wk]
    exact bug14_mdp_closure_ok m abortEnv hplR hno_ven hmc_sym hmc_code hmdp hdppi
      hdropSpe hdropSpeJt hcst20 hcst30 hlan88 hrtMod hvt hlog hm pext sdeps hpool
      htry_dec hdrop_ss pollSretPtr futPtr cxPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr
      spkPtr kpkPtr csprngPtr (pl.atomAddr bug14WakerVtId) nextPtr
      dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail
  exact outer_decrypt_prekey_564_ok (plCode := bug14OuterRemap.apply pl)
    m synOpkProtocolOps cliStoresSpqrOps v3Hops abortEnv
    sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr
    dqCt dqR dqL dqSpk dqFs dqTape dqSp entries pm innerAddrs rName rDev lName lDev
    chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail
    hsym' hcode' hv60' hcl'
    (by dsimp only [v3Hops, BugInjection.Proofs.Computational.SynOpk.Ops.mkSynOpkHops,
          LibsignalBinary.Proofs.Cli.MainBridge8.defaultHrmModelOps,
          LibsignalBinary.Proofs.Cli.MainBridge8.concreteHrmModelOps]
        exact Nat.le_max_left _ _)
    (by dsimp only [v3Hops, BugInjection.Proofs.Computational.SynOpk.Ops.mkSynOpkHops,
          LibsignalBinary.Proofs.Cli.MainBridge8.defaultHrmModelOps,
          LibsignalBinary.Proofs.Cli.MainBridge8.concreteHrmModelOps]
        exact Nat.le_max_left _ _)
    hstack

end BugInjection.Proofs.Computational.PrekeyReject.Bug14DecryptPrekey
