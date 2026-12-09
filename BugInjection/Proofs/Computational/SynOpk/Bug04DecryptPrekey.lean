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
public import BugInjection.Proofs.Computational.SynOpk.Bug04Witness
public import BugInjection.Proofs.Computational.SynOpk.Bug04Atoms
public import BugInjection.Proofs.Computational.SynOpk.Bug04DecryptPrekey1
public import BugInjection.Proofs.Computational.SynOpk.Bug04DecryptPrekey2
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
# Mutated `decrypt_prekey` Stages 3–4 & Top-Level Contract for `Synthetic/Bug04`

Completes the VDec proof for `Synthetic/Bug04` (`synthetic-keep-opk`), composing Stages 1–2
(`Bug04DecryptPrekey1`/`2`) with:
- Stage 3a (`+0x152c -> +0x1adc`): `FreshBobCloneShape` clone of `bobSd` inside `SynOpkPool`,
  version check, and `SessionStructureOwn` assembly at `spF + 0xa80`.
- Stage 3b (`+0x1adc -> +0x3354`): `try_decrypt_with_state` = `.ok (pt, sd'')`,
  `memcpy(344)`, and `SessionRecord::set_session_state`.
- Stage 4a (`+0x3354 -> +0x02b8`): `save_identity` + poll + drop, `pko20` copy, and
  `mark_kyber_pre_key_used` + poll.
- Stage 4b (`+0x02b8 -> ret`): `mark_kpk` drop, **skipped `remove_pre_key`**, `store_session` +
  poll + drop, `drop_glue<SessionStructure>`, empty `prev` drop, and `Poll::Ready(Ok(pt))`.
- `bug04_mdp_closure_ok` & `bug04_decrypt_prekey_ok` (wrapping `b04_outer_decrypt_prekey_536_ok`).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace BugInjection.Proofs.Computational.SynOpk.Bug04DecryptPrekey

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
open CryptoVerification.RecordCodecs (SignedPreKeyRecordStructure PreKeyRecord)
open CryptoVerification.SignalSession (realCrypto realPqxdhPrims)
open LibsignalBinary.Generated.Cli (
  cst8Atom
  lanon_003f00a79e91920624d59726495b7b90_46Atom
  lanon_003f00a79e91920624d59726495b7b90_47Atom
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
  sessionStoreVtAtom identityStoreVtAtom preKeyStoreVtAtom signedPreKeyStoreVtAtom
  kyberPreKeyStoreVtAtom storeSessionSym saveIdentitySym markKyberPreKeyUsedSym
  saveIdentityFutVtAtom markKyberPreKeyUsedFutVtAtom storeSessionFutVtAtom
  getPreKeyFutVtAtom saveIdentityPollAtom markKyberPreKeyUsedPollAtom storeSessionPollAtom
  cliDropGlueGetIdentityClosureAtom StoresTraitVtablesLoaded noopRetSpec
  noopRetSpec_frameX16 noopRetSpec_frameX30 dirUpsert DirValidRead
  identitiesDirBytes sessionsDirBytes signedPreKeysDirBytes oneTimePreKeysDirBytes
  oneTimeKyberDirBytes lastResortKyberDirBytes idKeyPairFileBytes regIdFileBytes
  baseKeysSuffixBytes dirGetOpt SpkFileBounded
  evalLoadSession evalPeerIdentity evalGetSignedPreKey evalGetKyberPreKey evalGetPreKey
  evalGetIdentityKeyPair evalGetLocalRegId evalMarkKyberUsed
  PollReadyBoolResultOwn BoxedFuture16IdOwn BoxedFuture32Ptr3Own BoxedFuture32MarkKyberOwn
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
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (shiftAtomAddr shiftAtomPl)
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
open LibsignalBinary.Proofs.Cli.HandshakeBase (reaches_pure_4th)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (
  reaches_forget_ptsTo reaches_mat_uninit ofNat64_toNat ofNat64_eq_zero_iff
  ofNat64_add_one_ne_zero reaches_strip_alloc_pure reloc_vecU8 reloc_protoChain
  ClonedVecParts max_malloc_req_lt_pow63 alloc_u8_pure memcpy_u8_pure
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
  handshakeProcessPrekeyEval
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
  MdpWakerCtxOwn MdpEnvOwn messageDecryptPrekeyClosureStack
)
open BugInjection.Proofs.Computational.SynOpk.Ops (synOpkProtocolOps)
open BugInjection.Proofs.Computational.SynOpk.MdpCommon (
  FreshBobCloneShape SynOpkPool SynOpkPoolFor memcpy_uninit_of_code
  reaches_with_sub liftSubSymOk liftSubAtomOk exit_sub pack_cloned_ss
)
open BugInjection.Proofs.Computational.SynOpk.Bug04Witness (
  bug04DecPrekeyDom bug04DecPrekeyEval bug04Hops
)
open BugInjection.Proofs.Computational.SynOpk.Bug04Atoms (
  bug04OuterAtom bug04MdpAtom bug04WakerVtId bug04TryDecryptId bug04ChainCloneId bug04DropSsId
  bug04DropSpeAtom bug04DropSpeJtAtom bug04DropPpiAtom
  bug04Cst16Off20Atom bug04Cst16Off30Atom bug04Lanon89Atom
  b04Win0000Atom b04Win0000Atom_ok b04Win01e0Atom b04Win01e0Atom_ok
  b04Win0398Atom b04Win0398Atom_ok b04Win0680Atom b04Win0680Atom_ok
  b04Win1488Atom b04Win1488Atom_ok b04Win1720Atom b04Win1720Atom_ok
  b04Win1898Atom b04Win1898Atom_ok b04Win19a0Atom b04Win19a0Atom_ok
  b04Win1c0cAtom b04Win1c0cAtom_ok b04Win3354Atom b04Win3354Atom_ok
  b04Win3460Atom b04Win3460Atom_ok
)
open BugInjection.Proofs.Computational.SynOpk.Bug04DecryptPrekey1 (
  B04MdpArgsValid B04MdpFutureInitOwn B04PpiEnv b04MdpClosureSpecFor
  b04_with_maxLog b04_free_mdpStack b04_simd_after_call
  b04_outer_decrypt_prekey_536_ok b04_stage1_load_trust_promote_ok
)
open BugInjection.Proofs.Computational.SynOpk.Bug04DecryptPrekey2 (
  b04_stage2a_spk_ok b04_stage2b_kpk_ok b04_stage2c_opk_ok
  b04_stage2d_id_ok b04_stage2e_bob_ok b04_stage2f_reg_promote_ok
)

private theorem b04_small_malloc_phys :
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

macro "b04_exit3_to " c:term:max targetOff:term : tactic =>
  `(tactic| (apply exit_sub bug04MdpAtom.id $c $targetOff
             on_goal 1 => (dsimp only [shiftAtomPl, shiftAtomAddr]
                           simp only [BEq.rfl, ↓reduceIte, BitVec.sub_eq_add_neg,
                             BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
                           first | rfl | bv_omega)))

/-! ## 1. Narrow Helpers & `b04_ret_3460` Epilogue -/

private theorem b04_vt_save_id {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ StoresTraitVtablesLoaded pl) :
    ctx ⊢ ptsToU64 (pl.atomAddr identityStoreVtAtom.id + 40#64) .discarded
      (pl.symAddr saveIdentitySym) :=
  Entails.trans h (by unfold StoresTraitVtablesLoaded; dsimp only
                      exact pure_sepConj_elim_left fun _ => by sep_cancel)

private theorem b04_vt_mark_kpk {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ StoresTraitVtablesLoaded pl) :
    ctx ⊢ ptsToU64 (pl.atomAddr kyberPreKeyStoreVtAtom.id + 40#64) .discarded
      (pl.symAddr markKyberPreKeyUsedSym) :=
  Entails.trans h (by unfold StoresTraitVtablesLoaded; dsimp only
                      exact pure_sepConj_elim_left fun _ => by sep_cancel)

private theorem b04_vt_store_session {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ StoresTraitVtablesLoaded pl) :
    ctx ⊢ ptsToU64 (pl.atomAddr sessionStoreVtAtom.id + 32#64) .discarded
      (pl.symAddr storeSessionSym) :=
  Entails.trans h (by unfold StoresTraitVtablesLoaded; dsimp only
                      exact pure_sepConj_elim_left fun _ => by sep_cancel)

private theorem b04_cliAddressOwn_split_ref (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (dq : Dfrac) (nm : List (BitVec 8)) (dv : BitVec 8) :
    CliAddressOwn block p dq nm dv ⊢
      ∃ₛ pad7 : List (BitVec 8), ⌜pad7.length = 7⌝ ∗
        CliAddressRef block p dq nm dv ∗ ptsTo (p + 25#64) dq pad7 := by
  unfold CliAddressOwn CliAddressRef
  refine sepExists_elim fun pad7 => pure_sepConj_elim_left fun ⟨h32, h7⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ pad7)
  rw [pure_eq_emp h7, emp_sepConj, pure_eq_emp h32, emp_sepConj]; sep_perm

private theorem b04_cliAddressOwn_of_ref (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (dq : Dfrac) (nm : List (BitVec 8)) (dv : BitVec 8)
    {pad7 : List (BitVec 8)} (h7 : pad7.length = 7) :
    CliAddressRef block p dq nm dv ∗ ptsTo (p + 25#64) dq pad7 ⊢
      CliAddressOwn block p dq nm dv := by
  unfold CliAddressRef CliAddressOwn
  refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ⌜p.toNat + 32 ≤ 2 ^ 64⌝ ∗ _)
    (pure_sepConj_elim_left fun h32 => ?_)
  refine Entails.trans ?_ (sepExists_intro _ pad7)
  rw [pure_eq_emp ⟨h32, h7⟩, emp_sepConj]; sep_perm

private theorem b04_repack_pksm_addrs {block : BitVec 64 → Nat → SepProp}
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

private theorem b04_split_pko20_16_4 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 20) :
    ptsTo p .full bs =
      (ptsToU128 p .full (word128OfBytesLE bs 0) ∗
        ptsToU32 (p + 16#64) .full (word32OfBytesLE (bs.drop 16) 0)) := by
  rw [split_ptsTo_word128 p (n := 4) h, split_ptsTo_word32 (p + 16#64) (n := 0) (by simp [h]),
      show List.drop 4 (List.drop 16 bs) = [] by simp [h], AtomSep.ptsTo_nil, sepConj_emp]

private theorem b04_split_pko20_words5 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 20) :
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

private theorem b04_join_bool_tail40 (p : BitVec 64) (b : BitVec 8) {tail39 : List (BitVec 8)}
    (hl39 : tail39.length = 39) :
    (ptsToU8 p .full b ∗ ptsTo (p + 1#64) .full tail39) = ptsTo p .full (b :: tail39) := by
  dsimp only [ptsToU8]
  have h := ptsTo_append (addr := p) (dq := .full) (bs1 := [b]) (bs2 := tail39) (by simp [hl39])
  rw [List.singleton_append, show BitVec.ofNat 64 ([b] : List (BitVec 8)).length = 1#64 from rfl] at h
  exact h.symm

private theorem b04_tail40_words {vecBs24 tail16 : List (BitVec 8)}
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

private theorem b04_ret_3460 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    {rb0 rb : MachineRegs} {rem : Nat} {pt vecBs24 tail16 : List (BitVec 8)}
    {Frame Out : SepProp}
    (hmdp : ctx ⊢ CodeAtomLoaded bug04MdpAtom pl)
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (ha : B04MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3280 ≤ rb0.sp.toNat)
    (hvec24 : vecBs24.length = 24) (ht16 : tail16.length = 16)
    (hsp : rb.sp = rb0.sp - 0xcd0#64) (hx19 : rb.x19 = a.futPtr)
    (hw22 : rb.x22.truncate 32 = word32OfBytesLE vecBs24 0)
    (hx23 : rb.x23 = resultOkNeg2Word) (hx25 : rb.x25 = a.pollSretPtr)
    (hx26 : rb.x26 = (rb0.sp - 0xcd0#64) + 0x230#64) (hsimd : SimdV10To15Eq rb0 rb)
    (hwand : (PollReadyVecResultOwn m.Block a.pollSretPtr (some pt) ∗
      ptsToUninit a.futPtr 0x2ac ∗ ptsToU8 (a.futPtr + 0x2ac#64) .full 1#8 ∗
      ptsToUninit (a.futPtr + 0x2ad#64) 0x513) ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 0xcd0#64
    Reaches onExit (pl.atomAddr bug04MdpAtom.id + 0x3460#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
        ptsToUninit a.futPtr 0x2ac ∗ ptsToU8 (a.futPtr + 0x2ac#64) .full 0#8 ∗
        ptsToUninit (a.futPtr + 0x2ad#64) 0x513 ∗
        ptsToUninit spF 0x360 ∗
        ptsToU128 (spF + 0x360#64) .full (word128OfBytesLE (vecBs24.drop 4) 0) ∗
        ptsToU32 (spF + 0x370#64) .full (word32OfBytesLE (vecBs24.drop 20) 0) ∗
        ptsTo (spF + 0x374#64) .full tail16 ∗
        ptsToUninit (spF + 0x384#64) 0x8dc ∗
        MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
        (ptsTo (a.pollSretPtr + 8#64) .full vecBs24 -∗
          RustVecU8Own m.Block (a.pollSretPtr + 8#64) .full pt) ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 3280) ∗ Out) := by
  intro spF
  rcases ha with ⟨_, hsret_al, hsret_48, _, _, hfut_bnd, _⟩
  have hsp_bnd : spF.toNat + 0xc60 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  let tail40 := vecBs24 ++ tail16
  have ht40 : tail40.length = 40 := by simp [tail40, hvec24, ht16]
  have ⟨hw0_eq, hw4_eq, hw20_eq⟩ := b04_tail40_words hvec24 ht16
  have ht16_u128 : ptsTo (spF + 0x374#64) .full tail16 =
      ptsToU128 (spF + 0x374#64) .full (word128OfBytesLE (tail40.drop 24) 0) := by
    have hd24 : tail40.drop 24 = tail16 := by simp [tail40, hvec24]
    dsimp only [ptsToU128]; rw [hd24, leBytes128_word128_exact ht16]
  have hrepack36 := repack_tail36_3558 (spF + 0x360#64) ht40
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrepack36
  rw [hw4_eq, hw20_eq]
  sep_rw [ht16_u128, hrepack36]
  refine reaches_with_sub bug04MdpAtom b04Win3460Atom 0x3460 0 hmdp hno_ven b04Win3460Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub _ => ?_
  have _ := hsub; have _ := hsret_al; have _ := hsp0
  rw [regs_eq_of_fields rb
    { rb with sp := spF, x19 := a.futPtr, x23 := resultOkNeg2Word,
              x25 := a.pollSretPtr, x26 := spF + 0x230#64 }
    (hsp := hsp) (h19 := hx19) (h23 := hx23) (h25 := hx25) (h26 := hx26)]
  dsimp only [spF, MdpSavedRegs]
  rw [← ptsToU128_pair_eq,
      show ((rb0.sp - 0xcd0#64) + 0x360#64) + 16#64 = (rb0.sp - 0xcd0#64) + 0x370#64 by bv_omega]
  sym_steps 17
  sep_rw [forget_ptsTo_len ((rb0.sp - 0xcd0#64) + 0x360#64)
            (leBytes128 (word128OfBytesLE (tail40.drop 4) 0)) 16,
          forget_ptsTo_len ((rb0.sp - 0xcd0#64) + 0x370#64)
            (leBytes128 (word128OfBytesLE (tail40.drop 20) 0)) 16,
          forget_ptsTo_len ((rb0.sp - 0xcd0#64) + 0x380#64)
            (leBytes32 (word32OfBytesLE (tail40.drop 36) 0)) 4,
          merge_uninit_eq (rb0.sp - 0xcd0#64) 0x360 16 0x370,
          merge_uninit_eq (rb0.sp - 0xcd0#64) 0x370 16 0x380,
          merge_uninit_eq (rb0.sp - 0xcd0#64) 0x380 4 0x384,
          merge_uninit_eq (rb0.sp - 0xcd0#64) 0x384 0x8dc 0xc60]
  refine b04_free_mdpStack hf_le (by dsimp only [MdpSavedRegs]; sep_frame; exact Entails.rfl) ?_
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
        ptsToUninit a.futPtr 0x2ac ∗ ptsToU8 (a.futPtr + 0x2ac#64) .full 1#8 ∗
        ptsToUninit (a.futPtr + 0x2ad#64) 0x513 ∗ Frame) ⊢ Out := by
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
      (fun r => ⌜CalleeSavedPreserved rb0 r⌝ ∗ regsOwn r ∗ StackBelow rb0.sp (rem + 3280) ∗ Out) rbFin))
  refine pure_sepConj_intro_left hcs ?_
  refine Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_right _ hpack_out))

/-! ## 2. Stage 3a: `FreshBobCloneShape` Clone & `SessionStructureOwn` Assembly (`+0x152c -> +0x1adc`) -/

set_option maxHeartbeats 1200000 in
/-- Stage 3a head (`+0x152c -> +0x1898`): copies `pko20` to `a.futPtr + 0x298`, sets up stack
closure args & empty `errs` vec, enters `SynOpkPool`, clones `localIdentityPublic`,
`remoteIdentityPublic`, `rootKey`, `senderChain = some sc`, and skips `receiverChains = []`. -/
private theorem b04_stage3a_clone_head_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    (PoolHeap : Nat → Nat → SepProp) {Frame : SepProp} {post : BitVec 64 → SepProp}
    {rb0 r152c : MachineRegs} {rem pa sa : Nat} {dqCt : Dfrac}
    {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))}
    {pko20 : List (BitVec 8)} {sd : ProtoSessionData} {sc : ProtoChainData}
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmc_sym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hmdp : ctx ⊢ CodeAtomLoaded bug04MdpAtom pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hpool : SynOpkPoolFor PoolHeap onExit pl ctx m bug04ChainCloneId)
    (ha : B04MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3280 ≤ rb0.sp.toNat)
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
    (hr_sp : r152c.sp = rb0.sp - 0xcd0#64) (hr_19 : r152c.x19 = a.futPtr)
    (hr_24 : r152c.x24 = a.remoteAddrPtr) (hr_25 : r152c.x25 = a.ctPtr + 0xc8#64)
    (hr_29 : r152c.x29 = rb0.sp - 0x60#64) (hsimd : SimdV10To15Eq rb0 r152c)
    (hcont : ∀ (r1898 : MachineRegs) (o1 o2 o3 : BitVec 64) (scBs : List (BitVec 8)),
      r1898.sp = rb0.sp - 0xcd0#64 → r1898.x19 = a.futPtr → r1898.x20 = 0#64 →
      r1898.x23 = BitVec.ofNat 64 sd.remoteIdentityPublic.length →
      SimdV10To15Eq rb0 r1898 → scBs.length = 104 →
      let spF := rb0.sp - 0xcd0#64
      let paP4 := pa - SMALL_POOL_ENTRY_PHYS - mallocPhysCost sd.localIdentityPublic.length -
        mallocPhysCost sd.remoteIdentityPublic.length - mallocPhysCost sd.rootKey.length -
        amortizedProtoChainClonePhys sc
      let saP4 := sa - SMALL_POOL_ENTRY_SLOTS - mallocSlotsCost sd.localIdentityPublic.length -
        mallocSlotsCost sd.remoteIdentityPublic.length - mallocSlotsCost sd.rootKey.length -
        amortizedProtoChainCloneSlots sc
      Reaches onExit (pl.atomAddr bug04MdpAtom.id + 0x1898#64)
        (ctx ∗ regsOwn r1898 ∗ StackBelow spF rem ∗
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
          ptsToUninit (a.futPtr + 0x26c#64) 0x2c ∗
          ptsTo (a.futPtr + 0x298#64) .full pko20 ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          ClonedVecParts m.Block o1 sd.localIdentityPublic ∗
          ClonedVecParts m.Block o2 sd.remoteIdentityPublic ∗
          ClonedVecParts m.Block o3 sd.rootKey ∗
          ((ptsToU64 (spF + 0xb10#64) .full (word64OfBytesLE scBs 0) ∗
            Words96At (spF + 0xb18#64) (scBs.drop 8)) -∗
            ProtoChainOwn m.Block (spF + 0xb10#64) .full sc) ∗
          ptsToUninit spF 0x40 ∗
          ptsToU64 (spF + 0x40#64) .full (word64OfBytesLE scBs 0) ∗
          ptsToU64 (spF + 0x48#64) .full o3 ∗
          ptsToUninit (spF + 0x50#64) 4 ∗
          ptsToU32 (spF + 0x54#64) .full sd.previousCounter ∗
          ptsToU64 (spF + 0x58#64) .full (BitVec.ofNat 64 sd.rootKey.length) ∗
          ptsToU64 (spF + 0x60#64) .full (a.futPtr + 0xf8#64) ∗
          ptsToU64 (spF + 0x68#64) .full (a.ctPtr + 0xc8#64) ∗
          ptsToU64 (spF + 0x70#64) .full a.remoteAddrPtr ∗
          ptsToU64 (spF + 0x78#64) .full (a.futPtr + 0xe0#64) ∗
          ptsToU64 (spF + 0x80#64) .full o2 ∗
          ptsToUninit (spF + 0x88#64) 0x10 ∗
          ptsToU64 (spF + 0x98#64) .full a.localAddrPtr ∗
          ptsToU64 (spF + 0xa0#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
          ptsToUninit (spF + 0xa8#64) 0x10 ∗
          ptsToU64 (spF + 0xb8#64) .full a.ctPtr ∗
          ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
          ptsToU32 (spF + 0xc8#64) .full (pm.message.messageVersion.zeroExtend 32) ∗
          ptsToUninit (spF + 0xcc#64) 4 ∗
          ptsToU64 (spF + 0xd0#64) .full a.pollSretPtr ∗
          ptsToU32 (spF + 0xd8#64) .full sd.sessionVersion ∗
          ptsToUninit (spF + 0xdc#64) 4 ∗
          ptsToU64 (spF + 0xe0#64) .full o1 ∗
          ptsToUninit (spF + 0xe8#64) 0x2a8 ∗
          ptsToU64 (spF + 0x390#64) .full a.remoteAddrPtr ∗
          ptsToUninit (spF + 0x398#64) 4 ∗
          ptsToU8 (spF + 0x39c#64) .full 3#8 ∗
          ptsToUninit (spF + 0x39d#64) 3 ∗
          ptsToU64 (spF + 0x3a0#64) .full (spF + 0x39c#64) ∗
          ptsToU64 (spF + 0x3a8#64) .full a.ctPtr ∗
          ptsToU64 (spF + 0x3b0#64) .full (spF + 0x390#64) ∗
          ptsToU64 (spF + 0x3b8#64) .full 0#64 ∗
          ptsToU64 (spF + 0x3c0#64) .full 8#64 ∗
          ptsToU64 (spF + 0x3c8#64) .full 0#64 ∗
          ptsToUninit (spF + 0x3d0#64) 0x550 ∗
          ptsTo (spF + 0x920#64) .full
            (leBytes128 (word128OfBytesLE (scBs.drop 8) 0) ++
              leBytes128 (word128OfBytesLE ((scBs.drop 8).drop 16) 0)) ∗
          ptsTo (spF + 0x940#64) .full
            (leBytes128 (word128OfBytesLE ((scBs.drop 8).drop 32) 0) ++
              leBytes128 (word128OfBytesLE ((scBs.drop 8).drop 48) 0)) ∗
          ptsTo (spF + 0x960#64) .full
            (leBytes128 (word128OfBytesLE ((scBs.drop 8).drop 64) 0) ++
              leBytes128 (word128OfBytesLE ((scBs.drop 8).drop 80) 0)) ∗
          ptsToUninit (spF + 0x980#64) 0x2e0 ∗
          PoolHeap paP4 saP4 ∗ Frame) post) :
    let spF := rb0.sp - 0xcd0#64
    Reaches onExit (pl.atomAddr bug04MdpAtom.id + 0x152c#64)
      (ctx ∗ regsOwn r152c ∗ StackBelow spF rem ∗
        MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd) ∗
        ptsTo (a.futPtr + 0x258#64) .full pko20 ∗
        ptsToUninit (a.futPtr + 0x26c#64) 0x40 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        ptsToUninit spF 0xc0 ∗
        ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
        ptsToUninit (spF + 0xc8#64) 8 ∗
        ptsToU64 (spF + 0xd0#64) .full a.pollSretPtr ∗
        ptsToUninit (spF + 0xd8#64) 0xb88 ∗
        m.Heap pa sa ∗ Frame) post := by
  intro spF
  have hlt63 := max_malloc_req_lt_pow63
  have h1_63 : sd.localIdentityPublic.length < 2 ^ 63 := lt_of_le_of_lt h1m hlt63
  have h2_63 : sd.remoteIdentityPublic.length < 2 ^ 63 := lt_of_le_of_lt h2m hlt63
  have h3_63 : sd.rootKey.length < 2 ^ 63 := lt_of_le_of_lt h3m hlt63
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hsp_lt : spF.toNat + 0xc60 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hfut_bnd : a.futPtr.toNat + 0x7c0 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hmem_ok : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs) :=
    fun dq bs => memcpy_uninit_of_code dq bs hmc_sym hmc_code
  -- Enter `SynOpkPool`
  let paP0 := pa - SMALL_POOL_ENTRY_PHYS
  let saP0 := sa - SMALL_POOL_ENTRY_SLOTS
  have henter_p : m.Heap pa sa ⊢ PoolHeap paP0 saP0 := by
    rw [show pa = paP0 + SMALL_POOL_ENTRY_PHYS from (Nat.sub_add_cancel (by omega)).symm,
        show sa = saP0 + SMALL_POOL_ENTRY_SLOTS from (Nat.sub_add_cancel (by omega)).symm]
    exact hpool.enter paP0 saP0
  refine reaches_apply_sub henter_p (by sep_frame; exact Entails.rfl) ?_
  -- Split `SessionRecordRawOwn`, `pko20`, and stack uninit slots
  dsimp only [SessionRecordRawOwn, OptSessionStructureOwn]
  rw [show (a.futPtr + 0xe0#64) + 0x18#64 = a.futPtr + 0xf8#64 by bv_omega]
  sym_open_inv as ⟨_⟩
  refine reaches_apply_sub (sessionStructure_peek_cap (a.futPtr + 0xf8#64) sd)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨cap0, RestSS, hcap63⟩
  refine reaches_apply_sub (pksm_peek_msgVer m.Block a.ctPtr dqCt pm innerAddrs)
    (by sep_frame; exact Entails.rfl) ?_
  have hp70 := ptsToU64_pair_eq (a.futPtr + 0x70#64) a.ctPtr a.remoteAddrPtr
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp70
  dsimp only [MdpArgsBlock]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hpko_sp := b04_split_pko20_16_4 (a.futPtr + 0x258#64) hpko20
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpko_sp
  have hsp0_sp := ptsToUninit_eq_segments spF
    [0x40, 8, 8, 4, 4, 8, 8, 8, 16, 8, 0x10, 8, 8, 0x10, 8]
  have hspD8_sp := ptsToUninit_eq_segments (spF + 0xd8#64)
    [4, 4, 8, 0x2a8, 8, 4, 1, 3, 8, 8, 8, 8, 8, 8, 104, 0x4e8, 32, 32, 32, 0x2e0]
  dsimp only [UninitSegments, listNatSum] at hsp0_sp hspD8_sp
  simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd, sepConj_emp] at hsp0_sp hspD8_sp
  sep_rw [hp70, Entails.of_eq hpko_sp, Entails.of_eq hsp0_sp, Entails.of_eq hspD8_sp,
    ← uninit_merge_off a.futPtr 0x26c 0x2c 20 0x298 0x40,
    ← uninit_merge_off a.futPtr 0x298 16 4 0x2a8 20,
    ← uninit_merge_off spF 0xc8 4 4 0xcc 8]
  -- 1. `b04Win1488Atom@0xa4` (`+0x152c -> +0x1720`)
  refine reaches_with_sub bug04MdpAtom b04Win1488Atom 0x1488 0xa4 hmdp hno_ven b04Win1488Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub1488 hven1488 => ?_
  have _ := hsub1488
  have _ := hven1488 b04Win1488Atom.id 0x140; have _ := hven1488 b04Win1488Atom.id 0x14c
  have _ := hven1488 b04Win1488Atom.id 0x160
  rw [regs_eq_of_fields r152c
    { r152c with sp := spF, x19 := a.futPtr, x24 := a.remoteAddrPtr,
                 x25 := a.ctPtr + 0xc8#64, x29 := rb0.sp - 0x60#64 }
    (hsp := hr_sp) (h19 := hr_19) (h24 := hr_24) (h25 := hr_25) (h29 := hr_29)]
  sym_steps 34; sym_branch hcmn0
  · exact False.elim (Bool.eq_false_iff.mp (ofNat64_add_one_ne_zero hcap63) hcmn0)
  have hrestore_ss0 :
      (ptsToU64 (a.futPtr + 0xf8#64) .full (BitVec.ofNat 64 cap0) ∗ RestSS ∗
        ((ptsToU64 (a.futPtr + 0xf8#64) .full (BitVec.ofNat 64 cap0) ∗ RestSS) -∗
          SessionStructureOwn m.Block (a.futPtr + 0xf8#64) .full sd)) ⊢
      SessionStructureOwn m.Block (a.futPtr + 0xf8#64) .full sd := by
    rw [← sepConj_assoc]; exact sepImp_mp_swap _ _
  refine reaches_apply_sub hrestore_ss0 (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (sepImp_mp_swap (ptsToU8 (a.ctPtr + 0x70#64) dqCt pm.message.messageVersion)
      (PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs))
    (by (try dsimp only [ptsToU8]); sep_frame; exact Entails.rfl) ?_
  dsimp only [SessionStructureOwn]; sym_open_inv as ⟨_⟩
  rw [hsc_eq, hrc_eq]; dsimp only [OptProtoChainOwn]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [unpack_rustVecU8_nonempty m.Block (a.futPtr + 0xf8#64) sd.localIdentityPublic h10]
  sym_open_inv as ⟨b1, hbnd1⟩
  sym_steps 2; sym_branch hcbz1
  · exact False.elim (h10 ((ofNat64_eq_zero_iff (by omega)).mp hcbz1))
  sym_steps 1
  sym_call (liftSubSymOk bug04MdpAtom.id b04Win1488Atom 0x1488
    (rust_no_alloc_shim_in_runtime_ctx hplR hrt))
  have hcs_s1 := ‹CalleeSavedPreserved _ _›
  sym_steps 2
  obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (n := sd.localIdentityPublic.length) (pa := paP0)
    (sa := saP0) (by omega) h1m (by omega) (by omega)
  sym_call (liftSubSymOk bug04MdpAtom.id b04Win1488Atom 0x1488 (hpool.alloc_std_ok paP0 saP0))
  have hcs_a1 := ‹CalleeSavedPreserved _ _›
  sym_bind_regs rA1; let o1 := rA1.x0
  rw [ofNat64_toNat (by omega)]
  refine reaches_strip_alloc_pure (o := o1) (n := sd.localIdentityPublic.length)
    (by sep_frame; exact Entails.rfl) fun ho1_ne _ ho1_bnd => ?_
  sym_branch hcbz_o1
  · exact False.elim (ho1_ne (by simpa using hcbz_o1))
  sym_steps 4
  obtain ⟨_, _, _⟩ := memcpy_u8_pure (n := sd.localIdentityPublic.length) (dst := o1) (src := b1)
    h1m ho1_bnd hbnd1
  sym_call (liftSubSymOk bug04MdpAtom.id b04Win1488Atom 0x1488 (hmem_ok .full sd.localIdentityPublic))
  have hcs_m1 := ‹CalleeSavedPreserved _ _›
  sym_steps 1; sym_bind_regs r1720
  have hsimd_1720 : SimdV10To15Eq rb0 r1720 :=
    b04_simd_after_call (b04_simd_after_call (b04_simd_after_call hsimd hcs_s1) hcs_a1) hcs_m1
  b04_exit3_to ctx 0x1720#64
  -- Repack `localIdentityPublic`, `pko20`, and `MdpArgsBlock`, then run `b04Win1720Atom`
  let paP1 := paP0 - mallocPhysCost sd.localIdentityPublic.length
  let saP1 := saP0 - mallocSlotsCost sd.localIdentityPublic.length
  refine reaches_apply_sub
    (repack_vec_nonempty m.Block (a.futPtr + 0xf8#64) b1 o1 h10 h1_63 ho1_ne ho1_bnd)
    (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  have hpko_dst := (b04_split_pko20_16_4 (a.futPtr + 0x298#64) hpko20).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpko_dst
  sep_rw [← hp70, Entails.of_eq hpko_sp.symm, Entails.of_eq hpko_dst]
  sep_rw [unpack_rustVecU8_nonempty m.Block (a.futPtr + 0x110#64) sd.remoteIdentityPublic h20]
  sym_open_inv as ⟨b2, hbnd2⟩
  sep_rw [unpack_rustVecU8_nonempty m.Block (a.futPtr + 0x128#64) sd.rootKey h30]
  sym_open_inv as ⟨b3, hbnd3⟩
  refine reaches_apply_sub (protoChain_peek_cap m.Block (a.futPtr + 0x188#64) sc)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨scCap, hscCap63⟩
  dsimp only [VecProtoChainOwn]
  sym_open_inv as ⟨rcCap0, rcBuf0, hrc24, hrcLe, hrcCap63, hrc104, hrcBufNe, hrcBufAl, hrcBufBnd⟩
  simp only [List.length_nil, BitVec.add_assoc, BitVec.reduceAdd]
  -- 2. `b04Win1720Atom` (`+0x1720 -> +0x1898`)
  refine reaches_with_sub bug04MdpAtom b04Win1720Atom 0x1720 0 hmdp hno_ven b04Win1720Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub1720 hven1720 => ?_
  have _ := hsub1720
  have _ := hven1720 b04Win1720Atom.id 0xc; have _ := hven1720 b04Win1720Atom.id 0x18
  have _ := hven1720 b04Win1720Atom.id 0x2c; have _ := hven1720 b04Win1720Atom.id 0x44
  have _ := hven1720 b04Win1720Atom.id 0x50; have _ := hven1720 b04Win1720Atom.id 0x64
  have _ := hven1720 b04Win1720Atom.id 0x94
  sym_steps 1; sym_branch hcbz2
  · exact False.elim (h20 ((ofNat64_eq_zero_iff (by omega)).mp hcbz2))
  sym_steps 1
  sym_call (liftSubSymOk bug04MdpAtom.id b04Win1720Atom 0x1720
    (rust_no_alloc_shim_in_runtime_ctx hplR hrt))
  have hcs_s2 := ‹CalleeSavedPreserved _ _›
  sym_steps 2
  obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (n := sd.remoteIdentityPublic.length) (pa := paP1)
    (sa := saP1) (by omega) h2m (by omega) (by omega)
  sym_call (liftSubSymOk bug04MdpAtom.id b04Win1720Atom 0x1720 (hpool.alloc_std_ok paP1 saP1))
  have hcs_a2 := ‹CalleeSavedPreserved _ _›
  sym_bind_regs rA2; let o2 := rA2.x0
  rw [ofNat64_toNat (by omega)]
  refine reaches_strip_alloc_pure (o := o2) (n := sd.remoteIdentityPublic.length)
    (by sep_frame; exact Entails.rfl) fun ho2_ne _ ho2_bnd => ?_
  sym_branch hcbz_o2
  · exact False.elim (ho2_ne (by simpa using hcbz_o2))
  sym_steps 4
  obtain ⟨_, _, _⟩ := memcpy_u8_pure (n := sd.remoteIdentityPublic.length) (dst := o2) (src := b2)
    h2m ho2_bnd hbnd2
  sym_call (liftSubSymOk bug04MdpAtom.id b04Win1720Atom 0x1720 (hmem_ok .full sd.remoteIdentityPublic))
  have hcs_m2 := ‹CalleeSavedPreserved _ _›
  let paP2 := paP1 - mallocPhysCost sd.remoteIdentityPublic.length
  let saP2 := saP1 - mallocSlotsCost sd.remoteIdentityPublic.length
  sym_steps 2; sym_branch hcbz3
  · exact False.elim (h30 ((ofNat64_eq_zero_iff (by omega)).mp hcbz3))
  sym_steps 1
  sym_call (liftSubSymOk bug04MdpAtom.id b04Win1720Atom 0x1720
    (rust_no_alloc_shim_in_runtime_ctx hplR hrt))
  have hcs_s3 := ‹CalleeSavedPreserved _ _›
  sym_steps 2
  obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (n := sd.rootKey.length) (pa := paP2) (sa := saP2)
    (by omega) h3m (by omega) (by omega)
  sym_call (liftSubSymOk bug04MdpAtom.id b04Win1720Atom 0x1720 (hpool.alloc_std_ok paP2 saP2))
  have hcs_a3 := ‹CalleeSavedPreserved _ _›
  sym_bind_regs rA3; let o3 := rA3.x0
  rw [ofNat64_toNat (by omega)]
  refine reaches_strip_alloc_pure (o := o3) (n := sd.rootKey.length)
    (by sep_frame; exact Entails.rfl) fun ho3_ne _ ho3_bnd => ?_
  sym_branch hcbz_o3
  · exact False.elim (ho3_ne (by simpa using hcbz_o3))
  sym_steps 4
  obtain ⟨_, _, _⟩ := memcpy_u8_pure (n := sd.rootKey.length) (dst := o3) (src := b3)
    h3m ho3_bnd hbnd3
  sym_call (liftSubSymOk bug04MdpAtom.id b04Win1720Atom 0x1720 (hmem_ok .full sd.rootKey))
  have hcs_m3 := ‹CalleeSavedPreserved _ _›
  let paP3 := paP2 - mallocPhysCost sd.rootKey.length
  let saP3 := saP2 - mallocSlotsCost sd.rootKey.length
  sym_steps 6; sym_branch hcmn_sc
  · exact False.elim (Bool.eq_false_iff.mp (ofNat64_add_one_ne_zero hscCap63) hcmn_sc)
  refine reaches_apply_sub (sepImp_mp_swap (ptsToU64 (a.futPtr + 0x188#64) .full (BitVec.ofNat 64 scCap))
      (ProtoChainOwn m.Block (a.futPtr + 0x188#64) .full sc))
    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  sym_steps 2
  have h3d0_104 : (spF + 0x3d0#64).toNat + 104 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hsc_p : amortizedProtoChainClonePhys sc ≤ paP3 := by omega
  have hsc_s : amortizedProtoChainCloneSlots sc ≤ saP3 := by omega
  sym_call (liftSubAtomOk bug04MdpAtom.id b04Win1720Atom 0x1720
    (hpool.chain_clone_ok m.Block (spF + 0x3d0#64) (a.futPtr + 0x188#64) .full sc paP3 saP3))
  have hcs_sc := ‹CalleeSavedPreserved _ _›
  have hsc_rel := reloc_protoChain m.Block .full sc (spF + 0x3d0#64) (spF + 0xb10#64)
    (by dsimp only [spF]; bv_omega)
  refine reaches_apply_sub hsc_rel (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨scBs, hscBs⟩
  have hsc_sp8 : ptsTo (spF + 0x3d0#64) .full scBs =
      (ptsToU64 (spF + 0x3d0#64) .full (word64OfBytesLE scBs 0) ∗
        ptsTo (spF + 0x3d8#64) .full (scBs.drop 8)) := by
    have h := split_ptsTo_word64 (spF + 0x3d0#64) (bs := scBs) (n := 96) (by omega)
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h
  have hsc_w96 := ptsTo_eq_words96 (spF + 0x3d8#64) (bs := scBs.drop 8) (by simp [hscBs])
  sep_rw [hsc_sp8, hsc_w96]; dsimp only [Words96At]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps 18; sym_bind_regs r1898
  have hsimd_1898 : SimdV10To15Eq rb0 r1898 :=
    b04_simd_after_call (b04_simd_after_call (b04_simd_after_call (b04_simd_after_call
      (b04_simd_after_call (b04_simd_after_call (b04_simd_after_call hsimd_1720 hcs_s2) hcs_a2)
        hcs_m2) hcs_s3) hcs_a3) hcs_m3) hcs_sc
  b04_exit3_to ctx 0x1898#64
  -- Forget `spF + 0x3d0..0x438`, repack `remoteIdentityPublic`, `rootKey`, `VecProtoChainOwn []`, `sc` wand
  refine reaches_forget_u64 (spF + 0x3d0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_at (spF + 0x3d8#64) 16 ?_
  refine reaches_forget_at (spF + 0x3e8#64) 16 ?_
  refine reaches_forget_at (spF + 0x3f8#64) 16 ?_
  refine reaches_forget_at (spF + 0x408#64) 16 ?_
  refine reaches_forget_at (spF + 0x418#64) 16 ?_
  refine reaches_forget_at (spF + 0x428#64) 16 ?_
  sep_rw [
    uninit_merge_off spF 0x3d0 8 16 0x3d8 24, uninit_merge_off spF 0x3d0 24 16 0x3e8 40,
    uninit_merge_off spF 0x3d0 40 16 0x3f8 56, uninit_merge_off spF 0x3d0 56 16 0x408 72,
    uninit_merge_off spF 0x3d0 72 16 0x418 88, uninit_merge_off spF 0x3d0 88 16 0x428 104,
    uninit_merge_off spF 0x3d0 104 0x4e8 0x438 0x550
  ]
  refine reaches_apply_sub
    (repack_vec_nonempty m.Block (a.futPtr + 0x110#64) b2 o2 h20 h2_63 ho2_ne ho2_bnd)
    (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub
    (repack_vec_nonempty m.Block (a.futPtr + 0x128#64) b3 o3 h30 h3_63 ho3_ne ho3_bnd)
    (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  have hrc_src_repack :
      (ptsToU64 (a.futPtr + 0x140#64) .full (BitVec.ofNat 64 rcCap0) ∗
        ptsToU64 (a.futPtr + 0x148#64) .full rcBuf0 ∗
        ptsToU64 (a.futPtr + 0x150#64) .full 0#64 ∗
        (if rcCap0 = 0 then emp else
          LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoChainSliceOwn m.Block rcBuf0 .full [] ∗
          ptsToUninit (rcBuf0 + BitVec.ofNat 64 (104 * 0)) (104 * (rcCap0 - 0)) ∗
          m.Block rcBuf0 (104 * rcCap0))) ⊢
      VecProtoChainOwn m.Block (a.futPtr + 0x140#64) .full [] := by
    unfold VecProtoChainOwn
    refine Entails.trans ?_ (sepExists_intro _ rcCap0)
    refine Entails.trans ?_ (sepExists_intro _ rcBuf0)
    refine pure_sepConj_intro_left ⟨hrc24, hrcLe, hrcCap63, hrc104, hrcBufNe, hrcBufAl, hrcBufBnd⟩ ?_
    simp only [List.length_nil, BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  refine reaches_apply_sub hrc_src_repack
    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  have hsc_wand_conv :
      (ptsTo (spF + 0xb10#64) .full scBs -∗ ProtoChainOwn m.Block (spF + 0xb10#64) .full sc) ⊢
      ((ptsToU64 (spF + 0xb10#64) .full (word64OfBytesLE scBs 0) ∗
        Words96At (spF + 0xb18#64) (scBs.drop 8)) -∗
        ProtoChainOwn m.Block (spF + 0xb10#64) .full sc) := by
    refine sepImp_intro ?_
    have hw96 := (ptsTo_eq_words96 (spF + 0xb18#64) (bs := scBs.drop 8) (by simp [hscBs])).symm
    have hsp8 := (split_ptsTo_word64 (spF + 0xb10#64) (bs := scBs) (n := 96) (by omega)).symm
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hw96 hsp8
    refine Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono_left _ (Entails.of_eq hw96))
        (Entails.trans (by sep_perm)
          (Entails.trans (sepConj_mono_left _ (Entails.of_eq hsp8)) (sepImp_mp_swap _ _))))
  refine reaches_apply_sub hsc_wand_conv (by sep_frame; exact Entails.rfl) ?_
  have hp_70 := (ptsToU64_pair_eq (spF + 0x70#64) a.remoteAddrPtr (a.futPtr + 0xe0#64)).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp_70
  rw [show a.futPtr + 248#64 - 24#64 = a.futPtr + 0xe0#64 by bv_omega]
  sep_rw [hp_70]
  exact Reaches.mono_pre
    (Entails.trans
      (by dsimp only [spF, MdpArgsBlock, ptsToU64, ptsToU32, ptsToU8]
          simp only [BitVec.add_assoc, BitVec.reduceAdd, List.drop_drop, Nat.reduceAdd]
          sep_frame; exact Entails.rfl)
      (sepConj_elim_left _ _))
    (hcont r1898 o1 o2 o3 scBs rfl rfl rfl rfl hsimd_1898 hscBs)

set_option maxHeartbeats 1400000 in
/-- Stage 3a tail (`+0x1898 -> +0x1adc`): handles `ppk = none` & `pkp = none`, clones
`aliceBaseKey` & `pqRatchetState`, exits `SynOpkPool`, packs cloned `SessionStructureOwn` at
`spF + 0xa80`, and verifies `sessionVersion == pm.message.messageVersion`. -/
private theorem b04_stage3a_clone_tail_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    (PoolHeap : Nat → Nat → SepProp) {Frame : SepProp} {post : BitVec 64 → SepProp}
    {rb0 r1898 : MachineRegs} {rem paP4 saP4 : Nat} {o1 o2 o3 : BitVec 64}
    {scBs : List (BitVec 8)} {pm : PreKeySignalMessage} {sd : ProtoSessionData}
    {sc : ProtoChainData}
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmc_sym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hmdp : ctx ⊢ CodeAtomLoaded bug04MdpAtom pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hpool : SynOpkPoolFor PoolHeap onExit pl ctx m bug04ChainCloneId)
    (_ha : B04MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3280 ≤ rb0.sp.toNat)
    (hrem : 256 + m.mallocStackNeed ≤ rem)
    (hsc_eq : sd.senderChain = some sc) (hrc_eq : sd.receiverChains = [])
    (hppk_eq : sd.pendingPreKey = none) (hpkp_eq : sd.pendingKyberPreKey = none)
    (h50 : sd.aliceBaseKey.length ≠ 0) (h60 : sd.pqRatchetState.length ≠ 0)
    (h5m : sd.aliceBaseKey.length ≤ MAX_MALLOC_REQ)
    (h6m : sd.pqRatchetState.length ≤ MAX_MALLOC_REQ)
    (hver_eq : (if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion) =
      pm.message.messageVersion.zeroExtend 32)
    (hpa4 : mallocPhysCost sd.aliceBaseKey.length + mallocPhysCost sd.pqRatchetState.length ≤ paP4)
    (hsa4 : mallocSlotsCost sd.aliceBaseKey.length + mallocSlotsCost sd.pqRatchetState.length ≤ saP4)
    (hr_sp : r1898.sp = rb0.sp - 0xcd0#64) (hr_19 : r1898.x19 = a.futPtr)
    (hr_20 : r1898.x20 = 0#64) (hr_23 : r1898.x23 = BitVec.ofNat 64 sd.remoteIdentityPublic.length)
    (hsimd : SimdV10To15Eq rb0 r1898)
    (hcont : ∀ (r1adc : MachineRegs),
      r1adc.sp = rb0.sp - 0xcd0#64 → r1adc.x19 = a.futPtr → SimdV10To15Eq rb0 r1adc →
      let spF := rb0.sp - 0xcd0#64
      let pa6 := paP4 - mallocPhysCost sd.aliceBaseKey.length - mallocPhysCost sd.pqRatchetState.length
      let sa6 := saP4 - mallocSlotsCost sd.aliceBaseKey.length - mallocSlotsCost sd.pqRatchetState.length
      Reaches onExit (pl.atomAddr bug04MdpAtom.id + 0x1adc#64)
        (ctx ∗ regsOwn r1adc ∗ StackBelow spF rem ∗
          RustVecU8Own m.Block (a.futPtr + 0x158#64) .full sd.aliceBaseKey ∗
          RustVecU8Own m.Block (a.futPtr + 0x170#64) .full sd.pqRatchetState ∗
          OptPendingPreKeyOwn m.Block (a.futPtr + 0x1f0#64) .full none ∗
          OptPendingKyberOwn m.Block (a.futPtr + 0x220#64) .full none ∗
          ptsToU32 (a.futPtr + 0x248#64) .full sd.remoteRegistrationId ∗
          ptsToU32 (a.futPtr + 0x24c#64) .full sd.localRegistrationId ∗
          ptsToUninit spF 0x68 ∗
          ptsToU64 (spF + 0x68#64) .full (a.ctPtr + 0xc8#64) ∗
          ptsToU64 (spF + 0x70#64) .full a.remoteAddrPtr ∗
          ptsToU64 (spF + 0x78#64) .full (a.futPtr + 0xe0#64) ∗
          ptsToUninit (spF + 0x80#64) 0x18 ∗
          ptsToU64 (spF + 0x98#64) .full a.localAddrPtr ∗
          ptsToUninit (spF + 0xa0#64) 0x18 ∗
          ptsToU64 (spF + 0xb8#64) .full a.ctPtr ∗
          ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
          ptsToUninit (spF + 0xc8#64) 8 ∗
          ptsToU64 (spF + 0xd0#64) .full a.pollSretPtr ∗
          ptsToUninit (spF + 0xd8#64) 0x2b8 ∗
          ptsToU64 (spF + 0x390#64) .full a.remoteAddrPtr ∗
          ptsToUninit (spF + 0x398#64) 4 ∗
          ptsToU8 (spF + 0x39c#64) .full 3#8 ∗
          ptsToUninit (spF + 0x39d#64) 3 ∗
          ptsToU64 (spF + 0x3a0#64) .full (spF + 0x39c#64) ∗
          ptsToU64 (spF + 0x3a8#64) .full a.ctPtr ∗
          ptsToU64 (spF + 0x3b0#64) .full (spF + 0x390#64) ∗
          ptsToU64 (spF + 0x3b8#64) .full 0#64 ∗
          ptsToU64 (spF + 0x3c0#64) .full 8#64 ∗
          ptsToU64 (spF + 0x3c8#64) .full 0#64 ∗
          ptsToUninit (spF + 0x3d0#64) 0x6b0 ∗
          SessionStructureOwn m.Block (spF + 0xa80#64) .full sd ∗
          ptsToUninit (spF + 0xbd8#64) 0x88 ∗
          m.Heap pa6 sa6 ∗ Frame) post) :
    let spF := rb0.sp - 0xcd0#64
    Reaches onExit (pl.atomAddr bug04MdpAtom.id + 0x1898#64)
      (ctx ∗ regsOwn r1898 ∗ StackBelow spF rem ∗
        RustVecU8Own m.Block (a.futPtr + 0x158#64) .full sd.aliceBaseKey ∗
        RustVecU8Own m.Block (a.futPtr + 0x170#64) .full sd.pqRatchetState ∗
        OptPendingPreKeyOwn m.Block (a.futPtr + 0x1f0#64) .full none ∗
        OptPendingKyberOwn m.Block (a.futPtr + 0x220#64) .full none ∗
        ptsToU32 (a.futPtr + 0x248#64) .full sd.remoteRegistrationId ∗
        ptsToU32 (a.futPtr + 0x24c#64) .full sd.localRegistrationId ∗
        ClonedVecParts m.Block o1 sd.localIdentityPublic ∗
        ClonedVecParts m.Block o2 sd.remoteIdentityPublic ∗
        ClonedVecParts m.Block o3 sd.rootKey ∗
        ((ptsToU64 (spF + 0xb10#64) .full (word64OfBytesLE scBs 0) ∗
          Words96At (spF + 0xb18#64) (scBs.drop 8)) -∗
          ProtoChainOwn m.Block (spF + 0xb10#64) .full sc) ∗
        ptsToUninit spF 0x40 ∗
        ptsToU64 (spF + 0x40#64) .full (word64OfBytesLE scBs 0) ∗
        ptsToU64 (spF + 0x48#64) .full o3 ∗
        ptsToUninit (spF + 0x50#64) 4 ∗
        ptsToU32 (spF + 0x54#64) .full sd.previousCounter ∗
        ptsToU64 (spF + 0x58#64) .full (BitVec.ofNat 64 sd.rootKey.length) ∗
        ptsToU64 (spF + 0x60#64) .full (a.futPtr + 0xf8#64) ∗
        ptsToU64 (spF + 0x68#64) .full (a.ctPtr + 0xc8#64) ∗
        ptsToU64 (spF + 0x70#64) .full a.remoteAddrPtr ∗
        ptsToU64 (spF + 0x78#64) .full (a.futPtr + 0xe0#64) ∗
        ptsToU64 (spF + 0x80#64) .full o2 ∗
        ptsToUninit (spF + 0x88#64) 0x10 ∗
        ptsToU64 (spF + 0x98#64) .full a.localAddrPtr ∗
        ptsToU64 (spF + 0xa0#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
        ptsToUninit (spF + 0xa8#64) 0x10 ∗
        ptsToU64 (spF + 0xb8#64) .full a.ctPtr ∗
        ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
        ptsToU32 (spF + 0xc8#64) .full (pm.message.messageVersion.zeroExtend 32) ∗
        ptsToUninit (spF + 0xcc#64) 4 ∗
        ptsToU64 (spF + 0xd0#64) .full a.pollSretPtr ∗
        ptsToU32 (spF + 0xd8#64) .full sd.sessionVersion ∗
        ptsToUninit (spF + 0xdc#64) 4 ∗
        ptsToU64 (spF + 0xe0#64) .full o1 ∗
        ptsToUninit (spF + 0xe8#64) 0x2a8 ∗
        ptsToU64 (spF + 0x390#64) .full a.remoteAddrPtr ∗
        ptsToUninit (spF + 0x398#64) 4 ∗
        ptsToU8 (spF + 0x39c#64) .full 3#8 ∗
        ptsToUninit (spF + 0x39d#64) 3 ∗
        ptsToU64 (spF + 0x3a0#64) .full (spF + 0x39c#64) ∗
        ptsToU64 (spF + 0x3a8#64) .full a.ctPtr ∗
        ptsToU64 (spF + 0x3b0#64) .full (spF + 0x390#64) ∗
        ptsToU64 (spF + 0x3b8#64) .full 0#64 ∗
        ptsToU64 (spF + 0x3c0#64) .full 8#64 ∗
        ptsToU64 (spF + 0x3c8#64) .full 0#64 ∗
        ptsToUninit (spF + 0x3d0#64) 0x550 ∗
        ptsTo (spF + 0x920#64) .full
          (leBytes128 (word128OfBytesLE (scBs.drop 8) 0) ++
            leBytes128 (word128OfBytesLE ((scBs.drop 8).drop 16) 0)) ∗
        ptsTo (spF + 0x940#64) .full
          (leBytes128 (word128OfBytesLE ((scBs.drop 8).drop 32) 0) ++
            leBytes128 (word128OfBytesLE ((scBs.drop 8).drop 48) 0)) ∗
        ptsTo (spF + 0x960#64) .full
          (leBytes128 (word128OfBytesLE ((scBs.drop 8).drop 64) 0) ++
            leBytes128 (word128OfBytesLE ((scBs.drop 8).drop 80) 0)) ∗
        ptsToUninit (spF + 0x980#64) 0x2e0 ∗
        PoolHeap paP4 saP4 ∗ Frame) post := by
  intro spF
  have hlt63 := max_malloc_req_lt_pow63
  have h5_63 : sd.aliceBaseKey.length < 2 ^ 63 := lt_of_le_of_lt h5m hlt63
  have h6_63 : sd.pqRatchetState.length < 2 ^ 63 := lt_of_le_of_lt h6m hlt63
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hsp_lt : spF.toNat + 0xc60 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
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
  sep_rw [hreg_eq, ← uninit_merge spF 0x38 8 0x40]
  -- 1. `b04Win1898Atom` (`+0x1898 -> +0x19a0`)
  refine reaches_with_sub bug04MdpAtom b04Win1898Atom 0x1898 0 hmdp hno_ven b04Win1898Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub1898 hven1898 => ?_
  have _ := hsub1898
  have _ := hven1898 b04Win1898Atom.id 0xdc; have _ := hven1898 b04Win1898Atom.id 0xe8
  have _ := hven1898 b04Win1898Atom.id 0xfc
  rw [regs_eq_of_fields r1898
    { r1898 with sp := spF, x19 := a.futPtr, x20 := 0#64,
                 x23 := BitVec.ofNat 64 sd.remoteIdentityPublic.length }
    (hsp := hr_sp) (h19 := hr_19) (h20 := hr_20) (h23 := hr_23)]
  sym_steps 14; sym_branch hcbz5
  · exact False.elim (h50 ((ofNat64_eq_zero_iff (by omega)).mp hcbz5))
  sym_steps 1
  sym_call (liftSubSymOk bug04MdpAtom.id b04Win1898Atom 0x1898
    (rust_no_alloc_shim_in_runtime_ctx hplR hrt))
  have hcs_s5 := ‹CalleeSavedPreserved _ _›
  sym_steps 2
  obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (n := sd.aliceBaseKey.length) (pa := paP4)
    (sa := saP4) (by omega) h5m (by omega) (by omega)
  sym_call (liftSubSymOk bug04MdpAtom.id b04Win1898Atom 0x1898 (hpool.alloc_std_ok paP4 saP4))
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
  sym_call (liftSubSymOk bug04MdpAtom.id b04Win1898Atom 0x1898 (hmem_ok .full sd.aliceBaseKey))
  have hcs_m5 := ‹CalleeSavedPreserved _ _›
  sym_steps 1; sym_bind_regs r19a0
  have hsimd_19a0 : SimdV10To15Eq rb0 r19a0 :=
    b04_simd_after_call (b04_simd_after_call (b04_simd_after_call hsimd hcs_s5) hcs_a5) hcs_m5
  have hd8_19a0 : r19a0.simd.v8.truncate 64 = regIdWord sd := by
    dsimp only [r19a0]; rw [hcs_m5.d8_eq, hcs_a5.d8_eq, hcs_s5.d8_eq]; simp
  b04_exit3_to ctx 0x19a0#64
  -- 2. `b04Win19a0Atom@0..0x13c` (`+0x19a0 -> +0x1adc`): clone `pqRatchetState`, exit pool, pack SS
  let paP5 := paP4 - mallocPhysCost sd.aliceBaseKey.length
  let saP5 := saP4 - mallocSlotsCost sd.aliceBaseKey.length
  have hsp0_6 := ptsToUninit_eq_segments spF [8, 8, 8, 4, 4, 8, 4, 4, 8]
  have hsp980 := ptsToUninit_eq_segments (spF + 0x980#64) [0x100, 344, 0x88]
  have ha80_sp := ptsToUninit_eq_segments (spF + 0xa80#64)
    [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8,
     8, 16, 16, 16, 16, 16, 16,
     8, 8, 8, 4, 4, 8, 4, 4, 8, 8, 8, 4, 4, 4, 4, 8]
  dsimp only [UninitSegments, listNatSum] at hsp0_6 hsp980 ha80_sp
  simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd, sepConj_emp] at hsp0_6 hsp980 ha80_sp
  sep_rw [Entails.of_eq hsp0_6, Entails.of_eq hsp980, Entails.of_eq ha80_sp]
  -- Materialize the 6 dead `ppk`/`pkp` uninit stack words read at `0x1a68..0x1ab0`
  refine reaches_mat_uninit (spF + 0x08#64) 8 (by sep_frame; exact Entails.rfl) fun bPkpBuf hbPkpBuf => ?_
  refine reaches_mat_uninit (spF + 0x10#64) 8 (by sep_frame; exact Entails.rfl) fun bPpkBuf hbPpkBuf => ?_
  refine reaches_mat_uninit (spF + 0x1c#64) 4 (by sep_frame; exact Entails.rfl) fun bPkpId hbPkpId => ?_
  refine reaches_mat_uninit (spF + 0x20#64) 8 (by sep_frame; exact Entails.rfl) fun bPpkTs hbPpkTs => ?_
  refine reaches_mat_uninit (spF + 0x2c#64) 4 (by sep_frame; exact Entails.rfl) fun bPpkSpk hbPpkSpk => ?_
  refine reaches_mat_uninit (spF + 0x30#64) 8 (by sep_frame; exact Entails.rfl) fun bPpkOpt hbPpkOpt => ?_
  have hpkpB_w : ptsTo (spF + 0x08#64) .full bPkpBuf =
      ptsToU64 (spF + 0x08#64) .full (word64OfBytesLE bPkpBuf 0) := by
    dsimp only [ptsToU64]; rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega),
      List.drop_zero, List.take_of_length_le (by omega)]
  have hppkB_w : ptsTo (spF + 0x10#64) .full bPpkBuf =
      ptsToU64 (spF + 0x10#64) .full (word64OfBytesLE bPpkBuf 0) := by
    dsimp only [ptsToU64]; rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega),
      List.drop_zero, List.take_of_length_le (by omega)]
  have hpkpI_w : ptsTo (spF + 0x1c#64) .full bPkpId =
      ptsToU32 (spF + 0x1c#64) .full (word32OfBytesLE bPkpId 0) := by
    dsimp only [ptsToU32]; rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega),
      List.drop_zero, List.take_of_length_le (by omega)]
  have hppkT_w : ptsTo (spF + 0x20#64) .full bPpkTs =
      ptsToU64 (spF + 0x20#64) .full (word64OfBytesLE bPpkTs 0) := by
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
  sep_rw [hpkpB_w, hppkB_w, hpkpI_w, hppkT_w, hppkS_w, hppkO_w]
  refine reaches_with_sub bug04MdpAtom b04Win19a0Atom 0x19a0 0 hmdp hno_ven b04Win19a0Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub19a0 hven19a0 => ?_
  have _ := hsub19a0
  have _ := hven19a0 b04Win19a0Atom.id 0xc; have _ := hven19a0 b04Win19a0Atom.id 0x18
  have _ := hven19a0 b04Win19a0Atom.id 0x2c
  sym_steps 1; sym_branch hcbz6
  · exact False.elim (h60 ((ofNat64_eq_zero_iff (by omega)).mp hcbz6))
  sym_steps 1
  sym_call (liftSubSymOk bug04MdpAtom.id b04Win19a0Atom 0x19a0
    (rust_no_alloc_shim_in_runtime_ctx hplR hrt))
  have hcs_s6 := ‹CalleeSavedPreserved _ _›
  sym_steps 2
  obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (n := sd.pqRatchetState.length) (pa := paP5)
    (sa := saP5) (by omega) h6m (by omega) (by omega)
  sym_call (liftSubSymOk bug04MdpAtom.id b04Win19a0Atom 0x19a0 (hpool.alloc_std_ok paP5 saP5))
  have hcs_a6 := ‹CalleeSavedPreserved _ _›
  sym_bind_regs rA6; let o6 := rA6.x0
  rw [ofNat64_toNat (by omega)]
  refine reaches_strip_alloc_pure (o := o6) (n := sd.pqRatchetState.length)
    (by sep_frame; exact Entails.rfl) fun ho6_ne _ ho6_bnd => ?_
  sym_branch hcbz_o6
  · exact False.elim (ho6_ne (by simpa using hcbz_o6))
  sym_steps 4
  obtain ⟨_, _, _⟩ := memcpy_u8_pure (n := sd.pqRatchetState.length) (dst := o6) (src := b6)
    h6m ho6_bnd hbnd6
  sym_call (liftSubSymOk bug04MdpAtom.id b04Win19a0Atom 0x19a0 (hmem_ok .full sd.pqRatchetState))
  have hcs_m6 := ‹CalleeSavedPreserved _ _›
  sym_steps 65; sym_branch hne_ver
  · exfalso
    have hve : (if (sd.sessionVersion == 0#32) = true then 2#32 else sd.sessionVersion) =
        pm.message.messageVersion.zeroExtend 32 := hver_eq
    simp only [bne_iff_ne, ne_eq] at hne_ver
    apply hne_ver
    by_cases hv0 : sd.sessionVersion = 0#32 <;> simp [hv0] at hve ⊢ <;> exact hve
  sym_bind_regs r1adc
  have hsimd_1adc : SimdV10To15Eq rb0 r1adc :=
    b04_simd_after_call (b04_simd_after_call (b04_simd_after_call hsimd_19a0 hcs_s6) hcs_a6) hcs_m6
  b04_exit3_to ctx 0x1adc#64
  -- Exit `SynOpkPool`, repack source fields, and assemble `SessionStructureOwn` at `spF + 0xa80`
  let pa6 := paP5 - mallocPhysCost sd.pqRatchetState.length
  let sa6 := saP5 - mallocSlotsCost sd.pqRatchetState.length
  refine reaches_apply_sub (hpool.exit pa6 sa6) (by sep_frame; exact Entails.rfl) ?_
  sep_rw [← hreg_eq]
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
  -- Materialize the 2 dead 4-byte padding slots inside `spF + 0xa80` (`0xba4` and `0xbc4`)
  refine reaches_mat_uninit (spF + 0xba4#64) 4 (by sep_frame; exact Entails.rfl) fun padPpkDst hpPpkDst => ?_
  refine reaches_mat_uninit (spF + 0xbc4#64) 4 (by sep_frame; exact Entails.rfl) fun padPkpDst hpPkpDst => ?_
  have hrcEmpty_wand :
      emp ⊢ ((ptsToU64 ((spF + 0xa80#64) + 0x48#64) .full 0#64 ∗
        ptsToU64 ((spF + 0xa80#64) + 0x50#64) .full 8#64 ∗
        ptsToU64 ((spF + 0xa80#64) + 0x58#64) .full 0#64) -∗
        VecProtoChainOwn m.Block ((spF + 0xa80#64) + 0x48#64) .full []) := by
    refine sepImp_intro ?_; rw [emp_sepConj]; dsimp only [VecProtoChainOwn, List.length_nil]
    refine Entails.trans ?_ (sepExists_intro _ 0); refine Entails.trans ?_ (sepExists_intro _ 8#64)
    rw [pure_eq_emp ⟨by dsimp only [spF]; bv_omega, Nat.le_refl _, by decide, by decide,
      by decide, by decide, by decide⟩, emp_sepConj]
    simp only [↓reduceIte, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  have hd8_post :
      (r19a0.simd.v8).truncate 64 = regIdWord sd := hd8_19a0
  have hpack_ss := pack_cloned_ss (block := m.Block) (base := spF + 0xa80#64)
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
      (ptsToU64 (spF + 0xa80#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
        ptsToU64 (spF + 0xa88#64) .full o1 ∗
        ptsToU64 (spF + 0xa90#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
        ptsToU64 (spF + 0xa98#64) .full (BitVec.ofNat 64 sd.remoteIdentityPublic.length) ∗
        ptsToU64 (spF + 0xaa0#64) .full o2 ∗
        ptsToU64 (spF + 0xaa8#64) .full (BitVec.ofNat 64 sd.remoteIdentityPublic.length) ∗
        ptsToU64 (spF + 0xab0#64) .full (BitVec.ofNat 64 sd.rootKey.length) ∗
        ptsToU64 (spF + 0xab8#64) .full o3 ∗
        ptsToU64 (spF + 0xac0#64) .full (BitVec.ofNat 64 sd.rootKey.length) ∗
        ptsToU64 (spF + 0xac8#64) .full 0#64 ∗
        ptsToU64 (spF + 0xad0#64) .full 8#64 ∗
        ptsToU64 (spF + 0xad8#64) .full 0#64 ∗
        ptsToU64 (spF + 0xae0#64) .full (BitVec.ofNat 64 sd.aliceBaseKey.length) ∗
        ptsToU64 (spF + 0xae8#64) .full o5 ∗
        ptsToU64 (spF + 0xaf0#64) .full (BitVec.ofNat 64 sd.aliceBaseKey.length) ∗
        ptsToU64 (spF + 0xaf8#64) .full (BitVec.ofNat 64 sd.pqRatchetState.length) ∗
        ptsToU64 (spF + 0xb00#64) .full o6 ∗
        ptsToU64 (spF + 0xb08#64) .full (BitVec.ofNat 64 sd.pqRatchetState.length) ∗
        ptsToU64 (spF + 0xb10#64) .full (word64OfBytesLE scBs 0) ∗
        ptsToU128 (spF + 0xb18#64) .full (word128OfBytesLE (scBs.drop 8) 0) ∗
        ptsToU128 (spF + 0xb28#64) .full (word128OfBytesLE (scBs.drop 24) 0) ∗
        ptsToU128 (spF + 0xb38#64) .full (word128OfBytesLE (scBs.drop 40) 0) ∗
        ptsToU128 (spF + 0xb48#64) .full (word128OfBytesLE (scBs.drop 56) 0) ∗
        ptsToU128 (spF + 0xb58#64) .full (word128OfBytesLE (scBs.drop 72) 0) ∗
        ptsToU128 (spF + 0xb68#64) .full (word128OfBytesLE (scBs.drop 88) 0) ∗
        ptsToU64 (spF + 0xb78#64) .full vecNoneNicheWord ∗
        ptsToU64 (spF + 0xb80#64) .full (word64OfBytesLE bPpkBuf 0) ∗
        ptsToU64 (spF + 0xb88#64) .full vecNoneNicheWord ∗
        ptsToU32 (spF + 0xb90#64) .full (word32OfBytesLE bPpkOpt 0) ∗
        ptsToU32 (spF + 0xb94#64) .full (word32OfBytesLE (bPpkOpt.drop 4) 0) ∗
        ptsToU64 (spF + 0xb98#64) .full (word64OfBytesLE bPpkTs 0) ∗
        ptsToU32 (spF + 0xba0#64) .full (word32OfBytesLE bPpkSpk 0) ∗
        ptsTo (spF + 0xba4#64) .full padPpkDst ∗
        ptsToU64 (spF + 0xba8#64) .full vecNoneNicheWord ∗
        ptsToU64 (spF + 0xbb0#64) .full (word64OfBytesLE bPkpBuf 0) ∗
        ptsToU64 (spF + 0xbb8#64) .full vecNoneNicheWord ∗
        ptsToU32 (spF + 0xbc0#64) .full (word32OfBytesLE bPkpId 0) ∗
        ptsTo (spF + 0xbc4#64) .full padPkpDst ∗
        ptsToU32 (spF + 0xbc8#64) .full sd.sessionVersion ∗
        ptsToU32 (spF + 0xbcc#64) .full sd.previousCounter ∗
        ptsToU64 (spF + 0xbd0#64) .full (regIdWord sd) ∗
        ClonedVecParts m.Block o1 sd.localIdentityPublic ∗
        ClonedVecParts m.Block o2 sd.remoteIdentityPublic ∗
        ClonedVecParts m.Block o3 sd.rootKey ∗
        ClonedVecParts m.Block o5 sd.aliceBaseKey ∗
        ClonedVecParts m.Block o6 sd.pqRatchetState ∗
        ((ptsToU64 (spF + 0xb10#64) .full (word64OfBytesLE scBs 0) ∗
          Words96At (spF + 0xb18#64) (scBs.drop 8)) -∗
          ProtoChainOwn m.Block (spF + 0xb10#64) .full sc)) ⊢
      SessionStructureOwn m.Block (spF + 0xa80#64) .full sd := by
    refine Entails.trans (Entails.of_eq (sepConj_emp _).symm)
      (Entails.trans (sepConj_mono_right _ hrcEmpty_wand)
        (Entails.trans (by dsimp only [Words96At]
                           simp only [BitVec.add_assoc, BitVec.reduceAdd, List.drop_drop, Nat.reduceAdd]
                           sep_perm) hpack_ss))
  refine reaches_apply_sub hpack_ss'
    (by rw [hcs_m6.d8_eq, hcs_a6.d8_eq, hcs_s6.d8_eq, hd8_post]
        dsimp only [ptsToU64, ptsToU32, ptsToU128, vecNoneNicheWord]
        simp only [List.drop_drop, Nat.reduceAdd]
        sep_frame; exact Entails.rfl) ?_
  -- Forget dead stack scratch slots (`spF + 0x08..0x68`, `0x80..0x88`, `0xa0..0xa8`, `0xc8..0xcc`, `0xd8..0xe8`, `0x920..0x980`)
  refine reaches_forget_u64 (spF + 0x08#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x10#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x1c#64) 4 rfl (by (try dsimp only [ptsToU32]); sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x20#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x2c#64) 4 rfl (by (try dsimp only [ptsToU32]); sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_at (spF + 0x30#64) 8 (hlen := rfl) ?_
  refine reaches_forget_u64 (spF + 0x38#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x40#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x48#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x54#64) 4 rfl (by (try dsimp only [ptsToU32]); sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x58#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x60#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x80#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xa0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0xc8#64) 4 rfl (by (try dsimp only [ptsToU32]); sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0xd8#64) 4 rfl (by (try dsimp only [ptsToU32]); sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xe0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_at (spF + 0x920#64) 32 (hlen := rfl) ?_
  refine reaches_forget_at (spF + 0x940#64) 32 (hlen := rfl) ?_
  refine reaches_forget_at (spF + 0x960#64) 32 (hlen := rfl) ?_
  sep_rw [
    uninit_merge spF 8 8 16, uninit_merge spF 16 8 24, uninit_merge spF 24 4 28,
    uninit_merge spF 28 4 32, uninit_merge spF 32 8 40, uninit_merge spF 40 4 44,
    uninit_merge spF 44 4 48, uninit_merge spF 48 8 56, uninit_merge spF 56 8 64,
    uninit_merge spF 64 8 72, uninit_merge spF 72 8 80, uninit_merge spF 80 4 84,
    uninit_merge spF 84 4 88, uninit_merge spF 88 8 96, uninit_merge spF 96 8 0x68,
    uninit_merge_off spF 0x80 8 0x10 0x88 0x18,
    uninit_merge_off spF 0xa0 8 0x10 0xa8 0x18,
    uninit_merge_off spF 0xc8 4 4 0xcc 8,
    uninit_merge_off spF 0xd8 4 4 0xdc 8,
    uninit_merge_off spF 0xd8 8 8 0xe0 16,
    uninit_merge_off spF 0xd8 16 0x2a8 0xe8 0x2b8,
    uninit_merge_off spF 0x3d0 0x550 32 0x920 0x570,
    uninit_merge_off spF 0x3d0 0x570 32 0x940 0x590,
    uninit_merge_off spF 0x3d0 0x590 32 0x960 0x5b0,
    uninit_merge_off spF 0x3d0 0x5b0 0x100 0x980 0x6b0
  ]
  exact Reaches.mono_pre
    (by dsimp only [spF, pa6, sa6, ptsToU64, ptsToU32, ptsToU8]; sep_perm)
    (hcont r1adc rfl rfl hsimd_1adc)

set_option maxHeartbeats 600000 in
/-- Stage 3a (`+0x152c -> +0x1adc`): composes `b04_stage3a_clone_head_ok` and
`b04_stage3a_clone_tail_ok` on `FreshBobCloneShape sd`. -/
private theorem b04_stage3a_clone_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    {rb0 r152c : MachineRegs} {rem pa sa : Nat} {dqCt : Dfrac}
    {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))}
    {pko20 : List (BitVec 8)} {sd : ProtoSessionData}
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmc_sym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hmdp : ctx ⊢ CodeAtomLoaded bug04MdpAtom pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hpool : SynOpkPool onExit pl ctx m bug04ChainCloneId)
    (ha : B04MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3280 ≤ rb0.sp.toNat)
    (hrem : 256 + m.mallocStackNeed ≤ rem) (hpko20 : pko20.length = 20)
    (hshape : FreshBobCloneShape sd) (hbnd_ss : SessionStructureCloneBounded sd)
    (hver_eq : (if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion) =
      pm.message.messageVersion.zeroExtend 32)
    (hpa : SMALL_POOL_ENTRY_PHYS + amortizedSessionClonePhysCost sd ≤ pa)
    (hsa : SMALL_POOL_ENTRY_SLOTS + amortizedSessionCloneSlotsCost sd ≤ sa)
    (hr_sp : r152c.sp = rb0.sp - 0xcd0#64) (hr_19 : r152c.x19 = a.futPtr)
    (hr_24 : r152c.x24 = a.remoteAddrPtr) (hr_25 : r152c.x25 = a.ctPtr + 0xc8#64)
    (hr_29 : r152c.x29 = rb0.sp - 0x60#64) (hsimd : SimdV10To15Eq rb0 r152c)
    (hcont : ∀ (r1adc : MachineRegs) (pa' sa' : Nat),
      r1adc.sp = rb0.sp - 0xcd0#64 → r1adc.x19 = a.futPtr → SimdV10To15Eq rb0 r1adc →
      pa - (SMALL_POOL_ENTRY_PHYS + amortizedSessionClonePhysCost sd) ≤ pa' →
      sa - (SMALL_POOL_ENTRY_SLOTS + amortizedSessionCloneSlotsCost sd) ≤ sa' →
      let spF := rb0.sp - 0xcd0#64
      Reaches onExit (pl.atomAddr bug04MdpAtom.id + 0x1adc#64)
        (ctx ∗ regsOwn r1adc ∗ StackBelow spF rem ∗
          MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
          SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd) ∗
          ptsTo (a.futPtr + 0x258#64) .full pko20 ∗
          ptsToUninit (a.futPtr + 0x26c#64) 0x2c ∗
          ptsTo (a.futPtr + 0x298#64) .full pko20 ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          ptsToUninit spF 0x68 ∗
          ptsToU64 (spF + 0x68#64) .full (a.ctPtr + 0xc8#64) ∗
          ptsToU64 (spF + 0x70#64) .full a.remoteAddrPtr ∗
          ptsToU64 (spF + 0x78#64) .full (a.futPtr + 0xe0#64) ∗
          ptsToUninit (spF + 0x80#64) 0x18 ∗
          ptsToU64 (spF + 0x98#64) .full a.localAddrPtr ∗
          ptsToUninit (spF + 0xa0#64) 0x18 ∗
          ptsToU64 (spF + 0xb8#64) .full a.ctPtr ∗
          ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
          ptsToUninit (spF + 0xc8#64) 8 ∗
          ptsToU64 (spF + 0xd0#64) .full a.pollSretPtr ∗
          ptsToUninit (spF + 0xd8#64) 0x2b8 ∗
          ptsToU64 (spF + 0x390#64) .full a.remoteAddrPtr ∗
          ptsToUninit (spF + 0x398#64) 4 ∗
          ptsToU8 (spF + 0x39c#64) .full 3#8 ∗
          ptsToUninit (spF + 0x39d#64) 3 ∗
          ptsToU64 (spF + 0x3a0#64) .full (spF + 0x39c#64) ∗
          ptsToU64 (spF + 0x3a8#64) .full a.ctPtr ∗
          ptsToU64 (spF + 0x3b0#64) .full (spF + 0x390#64) ∗
          ptsToU64 (spF + 0x3b8#64) .full 0#64 ∗
          ptsToU64 (spF + 0x3c0#64) .full 8#64 ∗
          ptsToU64 (spF + 0x3c8#64) .full 0#64 ∗
          ptsToUninit (spF + 0x3d0#64) 0x6b0 ∗
          SessionStructureOwn m.Block (spF + 0xa80#64) .full sd ∗
          ptsToUninit (spF + 0xbd8#64) 0x88 ∗
          m.Heap pa' sa' ∗ Frame) post) :
    let spF := rb0.sp - 0xcd0#64
    Reaches onExit (pl.atomAddr bug04MdpAtom.id + 0x152c#64)
      (ctx ∗ regsOwn r152c ∗ StackBelow spF rem ∗
        MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd) ∗
        ptsTo (a.futPtr + 0x258#64) .full pko20 ∗
        ptsToUninit (a.futPtr + 0x26c#64) 0x40 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        ptsToUninit spF 0xc0 ∗
        ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
        ptsToUninit (spF + 0xc8#64) 8 ∗
        ptsToU64 (spF + 0xd0#64) .full a.pollSretPtr ∗
        ptsToUninit (spF + 0xd8#64) 0xb88 ∗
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
  have hfut_bnd : a.futPtr.toNat + 0x7c0 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  refine b04_stage3a_clone_head_ok m a PoolHeap hplR hno_ven hmc_sym hmc_code hmdp hrt hpoolF
    ha hsp0 hf_le hrem hpko20 hsc_eq hrc_eq h10 h20 h30 h1m h2m h3m hsc_b (by omega) (by omega)
    hr_sp hr_19 hr_24 hr_25 hr_29 hsimd
    fun r1898 o1 o2 o3 scBs hsp1 h19_1 h20_1 h23_1 hsimd1 _ => ?_
  rw [hppk_eq, hpkp_eq]
  refine Reaches.mono_pre (by sep_perm)
    (b04_stage3a_clone_tail_ok m a PoolHeap
      (rb0 := rb0) (r1898 := r1898) (rem := rem)
      (paP4 := pa - SMALL_POOL_ENTRY_PHYS - mallocPhysCost sd.localIdentityPublic.length -
        mallocPhysCost sd.remoteIdentityPublic.length - mallocPhysCost sd.rootKey.length -
        amortizedProtoChainClonePhys sc)
      (saP4 := sa - SMALL_POOL_ENTRY_SLOTS - mallocSlotsCost sd.localIdentityPublic.length -
        mallocSlotsCost sd.remoteIdentityPublic.length - mallocSlotsCost sd.rootKey.length -
        amortizedProtoChainCloneSlots sc)
      (o1 := o1) (o2 := o2) (o3 := o3) (scBs := scBs) (pm := pm) (sd := sd) (sc := sc)
      hplR hno_ven hmc_sym hmc_code hmdp hrt hpoolF ha hsp0 hf_le hrem
      hsc_eq hrc_eq hppk_eq hpkp_eq h50 h60 h5m h6m hver_eq (by omega) (by omega)
      hsp1 h19_1 h20_1 h23_1 hsimd1 fun r1adc hsp2 h19_2 hsimd2 => ?_)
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
    (hcont r1adc pa6 sa6 hsp2 h19_2 hsimd2 (by omega) (by omega))

/-! ## 3. Stage 3b: `try_decrypt_with_state` & `SessionRecord::set_session_state` (`+0x1adc -> +0x3354`) -/

set_option maxHeartbeats 900000 in
/-- Stage 3b (`+0x1adc -> +0x3354`): runs `try_decrypt_with_state` = `.ok (pt, sd'')`,
`memcpy(344)` to `spF + 0x3d0`, and `SessionRecord::set_session_state`, then branches to `+0x3354`. -/
private theorem b04_stage3b_try_and_set_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    {abortPre Frame : SepProp} {post : BitVec 64 → SepProp}
    (pext : CliExtProtocol onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps abortPre)
    (hmdp : ctx ⊢ CodeAtomLoaded bug04MdpAtom pl)
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hmc_sym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (htry_dec : ∀ sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
      sd sm smAddrs msgType sessType sN sD rN rD tape pa sa,
      AbiCallOk onExit (pl.atomAddr bug04TryDecryptId) ctx
        (tryDecryptWithStateSpec m realCrypto.F realPqxdhPrims.K synOpkProtocolOps abortPre
          sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
          sd sm smAddrs msgType sessType sN sD rN rD tape pa sa))
    {rb0 r1adc : MachineRegs} {rem pa sa : Nat} {nextPtr : BitVec 64}
    {dqCt dqR dqL dqTape : Dfrac} {pm : PreKeySignalMessage}
    {innerAddrs : Option (List (BitVec 8))} {rName lName : List (BitVec 8)}
    {rDev lDev : BitVec 8} {tape : List (BitVec 8)} {sd sd'' : ProtoSessionData}
    {pt : List (BitVec 8)}
    (ha : B04MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3280 ≤ rb0.sp.toNat)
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
    (hr_sp : r1adc.sp = rb0.sp - 0xcd0#64) (hr_19 : r1adc.x19 = a.futPtr)
    (hsimd : SimdV10To15Eq rb0 r1adc)
    (hcont : ∀ (r3354 : MachineRegs) (pa' sa' : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)),
      r3354.sp = rb0.sp - 0xcd0#64 → r3354.x19 = a.futPtr → r3354.x23 = resultOkNeg2Word →
      r3354.x24 = (rb0.sp - 0xcd0#64) + 0x360#64 → r3354.x25 = a.pollSretPtr →
      r3354.x26 = (rb0.sp - 0xcd0#64) + 0x230#64 → r3354.x28 = a.cxPtr →
      SimdV10To15Eq rb0 r3354 →
      pa - tryDecryptPhysCost synOpkProtocolOps pm.message.ciphertext.length -
        synOpkProtocolOps.callPhys ≤ pa' →
      sa - tryDecryptSlotsCost synOpkProtocolOps pm.message.ciphertext.length -
        synOpkProtocolOps.callSlots ≤ sa' →
      let spF := rb0.sp - 0xcd0#64
      Reaches onExit (pl.atomAddr bug04MdpAtom.id + 0x3354#64)
        (ctx ∗ regsOwn r3354 ∗ StackBelow spF rem ∗
          SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd'') ∗
          ptsToUninit spF 0x68 ∗
          ptsToU64 (spF + 0x68#64) .full (a.ctPtr + 0xc8#64) ∗
          ptsToU64 (spF + 0x70#64) .full a.remoteAddrPtr ∗
          ptsToUninit (spF + 0x78#64) 0x218 ∗
          ptsToU64 (spF + 0x290#64) .full resultOkNeg2Word ∗
          RustVecU8Own m.Block (spF + 0x298#64) .full pt ∗
          ptsToUninit (spF + 0x2b0#64) 0x108 ∗
          ptsToU64 (spF + 0x3b8#64) .full 0#64 ∗
          ptsToU64 (spF + 0x3c0#64) .full 8#64 ∗
          ptsToU64 (spF + 0x3c8#64) .full 0#64 ∗
          ptsToUninit (spF + 0x3d0#64) 0x890 ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
          CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
          CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗
          m.Heap pa' sa' ∗ Frame) post) :
    let spF := rb0.sp - 0xcd0#64
    Reaches onExit (pl.atomAddr bug04MdpAtom.id + 0x1adc#64)
      (ctx ∗ regsOwn r1adc ∗ StackBelow spF rem ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd) ∗
        ptsToUninit spF 0x68 ∗
        ptsToU64 (spF + 0x68#64) .full (a.ctPtr + 0xc8#64) ∗
        ptsToU64 (spF + 0x70#64) .full a.remoteAddrPtr ∗
        ptsToU64 (spF + 0x78#64) .full (a.futPtr + 0xe0#64) ∗
        ptsToUninit (spF + 0x80#64) 0x18 ∗
        ptsToU64 (spF + 0x98#64) .full a.localAddrPtr ∗
        ptsToUninit (spF + 0xa0#64) 0x18 ∗
        ptsToU64 (spF + 0xb8#64) .full a.ctPtr ∗
        ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
        ptsToUninit (spF + 0xc8#64) 8 ∗
        ptsToU64 (spF + 0xd0#64) .full a.pollSretPtr ∗
        ptsToUninit (spF + 0xd8#64) 0x2b8 ∗
        ptsToU64 (spF + 0x390#64) .full a.remoteAddrPtr ∗
        ptsToUninit (spF + 0x398#64) 4 ∗
        ptsToU8 (spF + 0x39c#64) .full 3#8 ∗
        ptsToUninit (spF + 0x39d#64) 3 ∗
        ptsToU64 (spF + 0x3a0#64) .full (spF + 0x39c#64) ∗
        ptsToU64 (spF + 0x3a8#64) .full a.ctPtr ∗
        ptsToU64 (spF + 0x3b0#64) .full (spF + 0x390#64) ∗
        ptsToU64 (spF + 0x3b8#64) .full 0#64 ∗
        ptsToU64 (spF + 0x3c0#64) .full 8#64 ∗
        ptsToU64 (spF + 0x3c8#64) .full 0#64 ∗
        ptsToUninit (spF + 0x3d0#64) 0x6b0 ∗
        SessionStructureOwn m.Block (spF + 0xa80#64) .full sd ∗
        ptsToUninit (spF + 0xbd8#64) 0x88 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
        CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
        CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗
        m.Heap pa sa ∗ Frame) post := by
  intro spF
  rcases ha with ⟨_, _, _, hfut_nz, hfut_al, hfut_bnd, _, _, _, hct_nz, hct_al, hct_248,
    hrm_nz, hrm_al, hlc_nz, hlc_al, _⟩
  have hsp_lt : spF.toNat + 0xc60 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h290_nz : spF + 0x290#64 ≠ 0#64 := by dsimp only [spF]; bv_omega
  have h290_al : (spF + 0x290#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h290_48 : (spF + 0x290#64).toNat + 48 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have ha80_nz : spF + 0xa80#64 ≠ 0#64 := by dsimp only [spF]; bv_omega
  have ha80_al : (spF + 0xa80#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have hmem_ok : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs) :=
    fun dq bs => memcpy_uninit_of_code dq bs hmc_sym hmc_code
  sep_rw [cliAddressOwn_to_protocolAddressOwn m.Block a.remoteAddrPtr dqR rName rDev]
  sym_open_inv as ⟨rDev32, hr32⟩
  sep_rw [cliAddressOwn_to_protocolAddressOwn m.Block a.localAddrPtr dqL lName lDev]
  sym_open_inv as ⟨lDev32, hl32⟩
  dsimp only [PreKeySignalMessageOwn]; sym_open_inv as ⟨pad7Pm, _, hpad7Pm⟩
  sep_rw [← uninit_merge_off spF 0xd8 0x1b8 0x100 0x290 0x2b8,
    ← uninit_merge_off spF 0x290 48 0xd0 0x2c0 0x100]
  have heval_eq := evalTryDecryptWithState_dev32_eq realCrypto.F realPqxdhPrims.K synOpkProtocolOps
    sd pm.message .preKey rName rDev32 rDev lName lDev32 lDev tape hr32 hl32
  -- 1. `b04Win19a0Atom@0x13c` (`+0x1adc -> +0x1c0c`)
  refine b04_with_maxLog b04Win19a0Atom 0x19a0 hlog (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_sub bug04MdpAtom b04Win19a0Atom 0x19a0 0x13c hmdp hno_ven b04Win19a0Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub1adc hven1adc => ?_
  have _ := hsub1adc; have _ := hven1adc b04Win19a0Atom.id 0x158
  rw [regs_eq_of_fields r1adc { r1adc with sp := spF, x19 := a.futPtr }
    (hsp := hr_sp) (h19 := hr_19)]
  sym_steps 7
  have hcall_try := htry_dec (spF + 0x290#64) (spF + 0xa80#64) a.remoteAddrPtr a.localAddrPtr
    a.ctPtr nextPtr dqR dqL dqCt dqTape sd pm.message innerAddrs .preKey 0#64
    rName rDev32 lName lDev32 tape pa sa
  dsimp only [tryDecryptWithStateSpec] at hcall_try
  rw [heval_eq, htry_ok] at hcall_try
  simp only [LibsignalBinary.Proofs.Cli.HrmSpecs.HrmEval.isPanic, Bool.false_eq_true, ↓reduceIte] at hcall_try
  have htry_st : tryDecryptStackNeed m synOpkProtocolOps ≤ rem := by omega
  have htry_p : tryDecryptPhysCost synOpkProtocolOps pm.message.ciphertext.length ≤ pa := by omega
  have htry_s : tryDecryptSlotsCost synOpkProtocolOps pm.message.ciphertext.length ≤ sa := by omega
  sym_call (liftSubAtomOk bug04MdpAtom.id b04Win19a0Atom 0x19a0 hcall_try)
  have hcsTry := ‹CalleeSavedPreserved _ _›
  sym_open_inv as ⟨pa1, sa1, np', tp', hpa1, hsa1⟩
  refine reaches_apply_sub (b04_repack_pksm_addrs hct_248 hpad7Pm hr32 hl32)
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [PollReadyVecResultOwn, resultOkNeg2Word]
  rw [show (spF + 0x290#64) + 8#64 = spF + 0x298#64 by bv_omega,
      show (spF + 0x290#64) + 32#64 = spF + 0x2b0#64 by bv_omega]
  sym_open_inv as ⟨tail16Ok, _, htail16Ok⟩
  sym_steps 11; sym_bind_regs r1c0c
  have hsimd_1c0c : SimdV10To15Eq rb0 r1c0c := b04_simd_after_call hsimd hcsTry
  b04_exit3_to ctx 0x1c0c#64
  -- 2. `b04Win1c0cAtom` (`+0x1c0c -> +0x3354`): `memcpy(344)` + `set_session_state`
  sep_rw [← uninit_merge_off spF 0x3d0 344 0x558 0x528 0x6b0,
    (relocAt_of_relocHead (relocHead_sessionStructure m.Block sd''))
      (spF + 0xa80#64) (spF + 0x3d0#64) (by dsimp only [spF]; bv_omega)]
  sym_open_inv as ⟨ssBs344, hss344⟩
  refine reaches_with_sub bug04MdpAtom b04Win1c0cAtom 0x1c0c 0 hmdp hno_ven b04Win1c0cAtom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub1c0c hven1c0c => ?_
  have _ := hsub1c0c; have _ := hven1c0c b04Win1c0cAtom.id 0xc; have _ := hven1c0c b04Win1c0cAtom.id 0x18
  sym_steps 3
  have hmc344_len : ssBs344.length = (BitVec.zeroExtend 64 (BitVec.truncate 32 344#64)).toNat := hss344
  have hmc344_dst : (spF + 0x3d0#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 344#64)).toNat ≤ 2 ^ 64 := by
    dsimp only [spF]; bv_omega
  have hmc344_src : (spF + 0xa80#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 344#64)).toNat ≤ 2 ^ 64 := by
    dsimp only [spF]; bv_omega
  sym_call (liftSubSymOk bug04MdpAtom.id b04Win1c0cAtom 0x1c0c (hmem_ok .full ssBs344))
  have hcsMc := ‹CalleeSavedPreserved _ _›
  refine reaches_apply_sub
    (sepImp_mp_swap (ptsTo (spF + 0x3d0#64) .full ssBs344)
      (SessionStructureOwn m.Block (spF + 0x3d0#64) .full sd''))
    (by sep_frame; exact Entails.rfl) ?_
  sym_steps 2
  have hset_st : synOpkProtocolOps.callStack ≤ rem := by omega
  have hset_p : synOpkProtocolOps.callPhys ≤ pa1 := by omega
  have hset_s : synOpkProtocolOps.callSlots ≤ sa1 := by omega
  have hf_e0_al : (a.futPtr + 0xe0#64).toNat % 8 = 0 := by bv_omega
  have hf_e0_nz : a.futPtr + 0xe0#64 ≠ 0#64 := by bv_omega
  sym_call (liftSubSymOk bug04MdpAtom.id b04Win1c0cAtom 0x1c0c
    (pext.session_record_set_state_ok trivial (a.futPtr + 0xe0#64) (spF + 0x3d0#64)
      [] (some sd) sd'' pa1 sa1))
  have hcsSet := ‹CalleeSavedPreserved _ _›
  sym_steps 2; sym_bind_regs r3354
  have hsimd_3354 : SimdV10To15Eq rb0 r3354 :=
    b04_simd_after_call (b04_simd_after_call hsimd_1c0c hcsMc) hcsSet
  b04_exit3_to ctx 0x3354#64
  -- Forget dead stack slots (`spF + 0x78`, `0x98`, `0xb8`, `0xc0`, `0xd0`, `0x2b0`, `0x390..0x3b8`, `0xa80`)
  refine reaches_forget_u64 (spF + 0x78#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x98#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xb8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xc0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xd0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x390#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x39c#64) 1 rfl (by (try dsimp only [ptsToU8]); sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x3a0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x3a8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x3b0#64) _ (by sep_frame; exact Entails.rfl) ?_
  sep_rw [
    forget_ptsTo_len (spF + 0x2b0#64) tail16Ok 16 htail16Ok,
    forget_ptsTo_len (spF + 0xa80#64) ssBs344 344 hss344,
    uninit_merge_off spF 0x78 8 0x18 0x80 0x20,
    uninit_merge_off spF 0x78 0x20 8 0x98 0x28,
    uninit_merge_off spF 0x78 0x28 0x18 0xa0 0x40,
    uninit_merge_off spF 0x78 0x40 8 0xb8 0x48,
    uninit_merge_off spF 0x78 0x48 8 0xc0 0x50,
    uninit_merge_off spF 0x78 0x50 8 0xc8 0x58,
    uninit_merge_off spF 0x78 0x58 8 0xd0 0x60,
    uninit_merge_off spF 0x78 0x60 0x1b8 0xd8 0x218,
    uninit_merge_off spF 0x2b0 16 0xd0 0x2c0 0xe0,
    uninit_merge_off spF 0x2b0 0xe0 8 0x390 0xe8,
    uninit_merge_off spF 0x2b0 0xe8 4 0x398 0xec,
    uninit_merge_off spF 0x2b0 0xec 1 0x39c 0xed,
    uninit_merge_off spF 0x2b0 0xed 3 0x39d 0xf0,
    uninit_merge_off spF 0x2b0 0xf0 8 0x3a0 0xf8,
    uninit_merge_off spF 0x2b0 0xf8 8 0x3a8 0x100,
    uninit_merge_off spF 0x2b0 0x100 8 0x3b0 0x108,
    uninit_merge_off spF 0x3d0 344 0x558 0x528 0x6b0,
    uninit_merge_off spF 0x3d0 0x6b0 344 0xa80 0x808,
    uninit_merge_off spF 0x3d0 0x808 0x88 0xbd8 0x890
  ]
  exact Reaches.mono_pre
    (by dsimp only [spF, resultOkNeg2Word, ptsToU64]; sep_perm)
    (hcont r3354 pa1 sa1 np' tp' rfl rfl rfl rfl rfl rfl rfl hsimd_3354 (by omega) (by omega))


/-! ## 4. Stages 4a & 4b: `save_identity`, `mark_kyber_pre_key_used`, Skipped `remove_pre_key`, `store_session`, & Return -/

set_option maxHeartbeats 1600000 in
/-- Stage 4a (`+0x3354 -> +0x02b8`): skips empty `errs` drop, stages `pt` at `a.futPtr + 0x280`,
calls `save_identity` + poll + drop, copies `pko20` to `a.futPtr + 0x2b0`, and calls
`mark_kyber_pre_key_used` + poll (jumping to `+0x02b8`). -/
private theorem b04_stage4a_save_id_mark_kpk_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpArgs) {abortEnv Frame : SepProp}
    (sdeps : CliExtStoresSpqr onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps cliStoresSpqrOps abortEnv)
    {rb0 r3354 : MachineRegs} {rem pa sa : Nat} {dqCt dqR dqFs : Dfrac}
    {entries : FsPath → Option FsEntry} {pm : PreKeySignalMessage} {kp : KyberPayload}
    {opkId : BitVec 32} {innerAddrs : Option (List (BitVec 8))}
    {rName : List (BitVec 8)} {rDev : BitVec 8}
    {chIdPeers chKpkOt chKpkLr chKpkOt' chKpkLr' : DirChanges}
    {pko20 pt : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmdp : ctx ⊢ CodeAtomLoaded bug04MdpAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl)
    (ha : B04MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3280 ≤ rb0.sp.toNat)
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
    (hpko_match : MdpPko20Match (some (kp.preKeyId, pm.signedPreKeyId)) (some opkId) pko20)
    (hpa : mallocPhysCost 32 + cliStoresSpqrOps.pollPhys +
      mallocPhysCost 32 + cliStoresSpqrOps.keyPollPhys ≤ pa)
    (hsa : mallocSlotsCost 32 + cliStoresSpqrOps.pollSlots +
      mallocSlotsCost 32 + cliStoresSpqrOps.keyPollSlots ≤ sa)
    (hr_sp : r3354.sp = rb0.sp - 0xcd0#64) (hr_19 : r3354.x19 = a.futPtr)
    (hr_23 : r3354.x23 = resultOkNeg2Word)
    (hr_24 : r3354.x24 = (rb0.sp - 0xcd0#64) + 0x360#64)
    (hr_25 : r3354.x25 = a.pollSretPtr)
    (hr_26 : r3354.x26 = (rb0.sp - 0xcd0#64) + 0x230#64)
    (hr_28 : r3354.x28 = a.cxPtr) (hsimd : SimdV10To15Eq rb0 r3354)
    (hcont : ∀ (r02b8 : MachineRegs) (futK : BitVec 64) (vecBs24 tail40K : List (BitVec 8))
      (paK saK : Nat),
      r02b8.sp = rb0.sp - 0xcd0#64 → r02b8.x19 = a.futPtr → r02b8.x23 = resultOkNeg2Word →
      r02b8.x24 = (rb0.sp - 0xcd0#64) + 0x360#64 → r02b8.x25 = a.pollSretPtr →
      r02b8.x26 = (rb0.sp - 0xcd0#64) + 0x230#64 → r02b8.x28 = a.cxPtr →
      SimdV10To15Eq rb0 r02b8 →
      futK ≠ 0#64 → futK.toNat + 32 ≤ 2 ^ 64 →
      vecBs24.length = 24 → tail40K.length = 40 →
      pa - (mallocPhysCost 32 + cliStoresSpqrOps.pollPhys +
        mallocPhysCost 32 + cliStoresSpqrOps.keyPollPhys) ≤ paK →
      sa - (mallocSlotsCost 32 + cliStoresSpqrOps.pollSlots +
        mallocSlotsCost 32 + cliStoresSpqrOps.keyPollSlots) ≤ saK →
      let spF := rb0.sp - 0xcd0#64
      Reaches onExit (pl.atomAddr bug04MdpAtom.id + 0x02b8#64)
        (ctx ∗ regsOwn r02b8 ∗ StackBelow spF rem ∗
          MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
          ptsToUninit (a.futPtr + 0x250#64) 0x30 ∗
          ptsToU32 (a.futPtr + 0x280#64) .full (word32OfBytesLE vecBs24 0) ∗
          ptsToU128 (a.futPtr + 0x284#64) .full (word128OfBytesLE (vecBs24.drop 4) 0) ∗
          ptsToU32 (a.futPtr + 0x294#64) .full (word32OfBytesLE (vecBs24.drop 20) 0) ∗
          ptsToUninit (a.futPtr + 0x298#64) 0x14 ∗
          ptsToU8 (a.futPtr + 0x2ac#64) .full 0#8 ∗
          ptsToUninit (a.futPtr + 0x2ad#64) 0x1b ∗
          ptsToU64 (a.futPtr + 0x2c8#64) .full futK ∗
          ptsToU64 (a.futPtr + 0x2d0#64) .full (pl.atomAddr markKyberPreKeyUsedFutVtAtom.id) ∗
          ptsToUninit (a.futPtr + 0x2d8#64) 0x4e8 ∗
          ptsToUninit futK 32 ∗ m.Block futK 32 ∗
          ptsToUninit spF 0x3d0 ∗
          ptsToU64 (spF + 0x3d0#64) .full resultOkNeg2Word ∗
          ptsTo (spF + 0x3d8#64) .full tail40K ∗
          ptsToUninit (spF + 0x400#64) 0x860 ∗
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
    let spF := rb0.sp - 0xcd0#64
    Reaches onExit (pl.atomAddr bug04MdpAtom.id + 0x3354#64)
      (ctx ∗ regsOwn r3354 ∗ StackBelow spF rem ∗
        MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        ptsToUninit (a.futPtr + 0x250#64) 8 ∗
        ptsTo (a.futPtr + 0x258#64) .full pko20 ∗
        ptsToUninit (a.futPtr + 0x26c#64) 0x2c ∗
        ptsTo (a.futPtr + 0x298#64) .full pko20 ∗
        ptsToU8 (a.futPtr + 0x2ac#64) .full 0#8 ∗
        ptsToUninit (a.futPtr + 0x2ad#64) 0x513 ∗
        ptsToUninit spF 0x68 ∗
        ptsToU64 (spF + 0x68#64) .full (a.ctPtr + 0xc8#64) ∗
        ptsToU64 (spF + 0x70#64) .full a.remoteAddrPtr ∗
        ptsToUninit (spF + 0x78#64) 0x218 ∗
        ptsToU64 (spF + 0x290#64) .full resultOkNeg2Word ∗
        RustVecU8Own m.Block (spF + 0x298#64) .full pt ∗
        ptsToUninit (spF + 0x2b0#64) 0x108 ∗
        ptsToU64 (spF + 0x3b8#64) .full 0#64 ∗
        ptsToU64 (spF + 0x3c0#64) .full 8#64 ∗
        ptsToU64 (spF + 0x3c8#64) .full 0#64 ∗
        ptsToUninit (spF + 0x3d0#64) 0x890 ∗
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
  have hsret_48 : a.pollSretPtr.toNat + 48 ≤ 2 ^ 64 := ha.2.2.1
  have hfut_bnd : a.futPtr.toNat + 0x7c0 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hid80 : a.identityStorePtr.toNat + 80 ≤ 2 ^ 64 :=
    ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hkpk80 : a.kyberPreKeyStorePtr.toNat + 80 ≤ 2 ^ 64 :=
    ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hsp_lt : spF.toNat + 0xc60 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have h3d0_al : (spF + 0x3d0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h3d0_48 : (spF + 0x3d0#64).toNat + 48 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hdealloc_ok := fun ptr req pa' sa' =>
    dealloc_no_refund_in_rt_ctx m ptr req pa' sa' hplR hrt hm
  rcases hpko_match with ⟨hpko20, ⟨hpko_w0, _⟩, hpko_w8, hpko_w12, hpko_w16⟩
  -- Relocate `pt` at `spF + 0x298` directly to `a.pollSretPtr + 8`
  refine reaches_apply_sub (reloc_vecU8 m.Block .full pt (spF + 0x298#64) (a.pollSretPtr + 8#64)
    (by bv_omega)) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨vecBs24, hvec24⟩
  have hvec_sp := split_vec24_4_16_4 (spF + 0x298#64) hvec24
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hvec_sp
  sep_rw [Entails.of_eq hvec_sp]
  -- Split uninit regions for `b04Win3354Atom` and `b04Win01e0Atom@0`
  have h26c_sp := ptsToUninit_eq_segments (a.futPtr + 0x26c#64) [0x14, 4, 16, 4]
  have h2ad_sp := ptsToUninit_eq_segments (a.futPtr + 0x2ad#64) [3, 8, 8, 4, 4, 8, 8, 0x4e8]
  have h78_sp := ptsToUninit_eq_segments (spF + 0x78#64) [0x1f8, 16, 4, 12]
  have h2b0_sp := ptsToUninit_eq_segments (spF + 0x2b0#64) [0x20, 32, 4, 0xc4]
  dsimp only [UninitSegments, listNatSum] at h26c_sp h2ad_sp h78_sp h2b0_sp
  simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd, sepConj_emp] at h26c_sp h2ad_sp h78_sp h2b0_sp
  sep_rw [Entails.of_eq h26c_sp, Entails.of_eq h2ad_sp, Entails.of_eq h78_sp, Entails.of_eq h2b0_sp,
    ← uninit_merge_off spF 0x3d0 48 0x860 0x400 0x890]
  -- 1. `b04Win3354Atom` (`+0x3354 -> +0x01e0`): stage `pt`, call `save_identity`
  have hp98 := ptsToU64_pair_eq (a.futPtr + 0x98#64) a.identityStorePtr (pl.atomAddr identityStoreVtAtom.id)
  have hp68 := ptsToU64_pair_eq (spF + 0x68#64) (a.ctPtr + 0xc8#64) a.remoteAddrPtr
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp98 hp68
  dsimp only [MdpArgsBlock]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [Entails.of_eq hp98, Entails.of_eq hp68]
  refine reaches_pers_extract (b04_vt_save_id hvt) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_sub bug04MdpAtom b04Win3354Atom 0x3354 0 hmdp hno_ven b04Win3354Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub3354 _ => ?_
  have _ := hsub3354
  rw [regs_eq_of_fields r3354
    { r3354 with sp := spF, x19 := a.futPtr, x23 := resultOkNeg2Word,
                 x24 := spF + 0x360#64, x25 := a.pollSretPtr,
                 x26 := spF + 0x230#64, x28 := a.cxPtr }
    (hsp := hr_sp) (h19 := hr_19) (h23 := hr_23) (h24 := hr_24)
    (h25 := hr_25) (h26 := hr_26) (h28 := hr_28)]
  sym_steps to 0x80; sym_step; sym_bind_regs rCallS
  have hsimdCS : SimdV10To15Eq rb0 rCallS := simdV10To15Eq_upd hsimd
  refine reaches_blr_call (rb := rCallS) (cap := rem)
    (nextPc := (shiftAtomPl pl bug04MdpAtom.id b04Win3354Atom.id 0x3354).atomAddr b04Win3354Atom.id + 0x84#64)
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
               x24 := spF + 0x360#64, x25 := a.pollSretPtr, x26 := spF + 0x230#64,
               x28 := a.cxPtr }
    (hsp := hcsS1.sp_eq) (h1 := hvtS1) (h19 := hcsS1.x19_eq) (h24 := hcsS1.x24_eq)
    (h25 := hcsS1.x25_eq) (h26 := hcsS1.x26_eq) (h28 := hcsS1.x28_eq)]
  sym_steps; sym_bind_regs r01e0
  have hsimd01e0 : SimdV10To15Eq rb0 r01e0 := simdV10To15Eq_upd hsimdS1
  b04_exit3_to ctx 0x01e0#64
  -- 2. `b04Win01e0Atom@0` (`+0x01e0 -> +0x0080`): poll & drop `save_identity`, copy `pko20`, call `mark_kpk`
  dsimp only [PreKeySignalMessageOwn]; sym_open_inv as ⟨pad7Pm, hct248_p, hpad7Pm⟩
  sep_rw [b04_cliAddressOwn_split_ref m.Block a.remoteAddrPtr dqR rName rDev]
  sym_open_inv as ⟨pad7R, hpad7R⟩
  refine reaches_with_fut_vt sdeps.vt_save_identity (by sep_frame; exact Entails.rfl) ?_; dsimp only
  refine reaches_pers_extract (b04_vt_mark_kpk hvt) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_sub bug04MdpAtom b04Win01e0Atom 0x01e0 0 hmdp hno_ven b04Win01e0Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub01e0 hven01e0 => ?_
  have _ := hsub01e0; have _ := hven01e0 b04Win01e0Atom.id 0x78
  sym_steps 3; sym_step; sym_bind_regs rPollS
  have hsimdPS : SimdV10To15Eq rb0 rPollS := simdV10To15Eq_upd hsimd01e0
  refine reaches_blr_call (rb := rPollS) (cap := rem)
    (nextPc := (shiftAtomPl pl bug04MdpAtom.id b04Win01e0Atom.id 0x01e0).atomAddr b04Win01e0Atom.id + 0x10#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (sdeps.poll_save_identity_ok (spF + 0x3d0#64) futS a.identityStorePtr a.remoteAddrPtr
        (a.ctPtr + 0xc8#64) dqR dqCt dqFs entries chIdPeers rName rDev pm.identityKey
        (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32)))
    hspF_al rfl (by dsimp [saveIdentityPollSpec]; omega)
    (by dsimp only [rPollS, saveIdentityPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h3d0_al, h3d0_48, hid80, hrn, hch_peers, hv_peers, by omega, by omega⟩,
          emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun rS2 hcsS2 => ?_
  dsimp only [saveIdentityPollSpec]; sym_open_inv as ⟨paS, saS, hpaS, hsaS⟩
  have hsimdS2 : SimdV10To15Eq rb0 rS2 := simdV10To15Eq_step hsimdPS hcsS2
  rw [hpeer]; dsimp only [PollReadyBoolResultOwn]
  sym_open_inv as ⟨tail39S, _, hl39S⟩
  rw [show (spF + 0x3d0#64) + 8#64 = spF + 0x3d8#64 by bv_omega,
      show (spF + 0x3d0#64) + 9#64 = (spF + 0x3d8#64) + 1#64 by bv_omega]
  sep_rw [Entails.of_eq (b04_join_bool_tail40 (spF + 0x3d8#64) 0#8 hl39S)]
  have hbs40S_len : ((0#8 : BitVec 8) :: tail39S).length = 40 := by simp [hl39S]
  have hsp40S := split_tail40_for_exit (spF + 0x3d8#64) hbs40S_len
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsp40S
  sep_rw [Entails.of_eq hsp40S]
  sep_rw [b04_cliAddressOwn_of_ref m.Block a.remoteAddrPtr dqR rName rDev hpad7R]
  refine reaches_bupd_sub
    (boxedFut32Ptr3_to_raw m.Block futS a.identityStorePtr a.remoteAddrPtr (a.ctPtr + 0xc8#64) 1#8)
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨hfutS_nz, _, hfutS_32⟩
  rw [regs_eq_of_fields rS2
    { rS2 with sp := spF, x19 := a.futPtr, x24 := spF + 0x360#64, x25 := a.pollSretPtr,
               x26 := spF + 0x230#64, x28 := a.cxPtr }
    (hsp := hcsS2.sp_eq) (h19 := hcsS2.x19_eq) (h24 := hcsS2.x24_eq)
    (h25 := hcsS2.x25_eq) (h26 := hcsS2.x26_eq) (h28 := hcsS2.x28_eq)]
  sym_steps to 0x5c; sym_bind_regs rPreDS
  have hsimdPreDS : SimdV10To15Eq rb0 rPreDS := simdV10To15Eq_upd hsimdS2
  have hjoinDS : ∀ rDS : MachineRegs, CalleeSavedPreserved rPreDS rDS →
      Reaches onExit ((shiftAtomPl pl bug04MdpAtom.id b04Win01e0Atom.id 0x01e0).atomAddr b04Win01e0Atom.id + 0x68#64)
        (CodeAtomLoaded b04Win01e0Atom (shiftAtomPl pl bug04MdpAtom.id b04Win01e0Atom.id 0x01e0) ∗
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
          ptsToUninit (a.futPtr + 0x26c#64) 0x14 ∗
          ptsToU32 (a.futPtr + 0x280#64) .full (word32OfBytesLE vecBs24 0) ∗
          ptsToU128 (a.futPtr + 0x284#64) .full (word128OfBytesLE (vecBs24.drop 4) 0) ∗
          ptsToU32 (a.futPtr + 0x294#64) .full (word32OfBytesLE (vecBs24.drop 20) 0) ∗
          ptsTo (a.futPtr + 0x298#64) .full pko20 ∗
          ptsToU8 (a.futPtr + 0x2ac#64) .full 0#8 ∗
          ptsToUninit (a.futPtr + 0x2ad#64) 3 ∗
          ptsToU64 (a.futPtr + 0x2b0#64) .full futS ∗
          ptsToU64 (a.futPtr + 0x2b8#64) .full (pl.atomAddr saveIdentityFutVtAtom.id) ∗
          ptsToUninit (a.futPtr + 0x2c0#64) 4 ∗
          ptsToUninit (a.futPtr + 0x2c4#64) 4 ∗
          ptsToUninit (a.futPtr + 0x2c8#64) 8 ∗
          ptsToUninit (a.futPtr + 0x2d0#64) 8 ∗
          ptsToUninit (a.futPtr + 0x2d8#64) 0x4e8 ∗
          ptsToUninit spF 0x68 ∗
          ptsTo (spF + 0x68#64) .full (leBytes64 (a.ctPtr + 0xc8#64) ++ leBytes64 a.remoteAddrPtr) ∗
          ptsToUninit (spF + 0x78#64) 0x1f8 ∗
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
          ptsToUninit (spF + 0x2f4#64) 0xc4 ∗
          ptsToU64 (spF + 0x3b8#64) .full 0#64 ∗
          ptsToU64 (spF + 0x3c0#64) .full 8#64 ∗
          ptsToU64 (spF + 0x3c8#64) .full 0#64 ∗
          ptsToU64 (spF + 0x3d0#64) .full resultOkNeg2Word ∗
          ptsToU32 (spF + 0x3d8#64) .full (word32OfBytesLE ((0#8 : BitVec 8) :: tail39S) 0) ∗
          ptsToU128 (spF + 0x3dc#64) .full (word128OfBytesLE (((0#8 : BitVec 8) :: tail39S).drop 4) 0) ∗
          ptsToU128 (spF + 0x3ec#64) .full (word128OfBytesLE (((0#8 : BitVec 8) :: tail39S).drop 20) 0) ∗
          ptsToU32 (spF + 0x3fc#64) .full (word32OfBytesLE (((0#8 : BitVec 8) :: tail39S).drop 36) 0) ∗
          ptsToUninit (spF + 0x400#64) 0x860 ∗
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
      { rDS with sp := spF, x19 := a.futPtr, x20 := pl.atomAddr saveIdentityFutVtAtom.id,
                 x21 := futS, x23 := resultOkNeg2Word, x24 := spF + 0x360#64,
                 x25 := a.pollSretPtr, x26 := spF + 0x230#64, x28 := a.cxPtr }
      (hsp := hcsDS.sp_eq) (h19 := hcsDS.x19_eq) (h20 := hcsDS.x20_eq) (h21 := hcsDS.x21_eq)
      (h23 := hcsDS.x23_eq) (h24 := hcsDS.x24_eq) (h25 := hcsDS.x25_eq) (h26 := hcsDS.x26_eq)
      (h28 := hcsDS.x28_eq)]
    have hfree_rem : m.freeStackNeed ≤ rem := by omega
    sym_steps to 0x78
    sym_call (liftSubSymOk bug04MdpAtom.id b04Win01e0Atom 0x01e0 (hdealloc_ok futS 32 paS saS))
    have hcsDeS := ‹CalleeSavedPreserved _ _›
    -- Forget dead `futS` slot (`a.futPtr + 0x2b0..0x2c0`), inspect `pko20[0] = 1 ≠ 2`, copy `pko20`
    refine reaches_forget_u64 (a.futPtr + 0x2b0#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0x2b8#64) _ (by sep_frame; exact Entails.rfl) ?_
    sep_rw [uninit_merge_off a.futPtr 0x2b0 8 8 0x2b8 16]
    have hpko_w5 := b04_split_pko20_words5 (a.futPtr + 0x298#64) hpko20
    have hpko_16 := b04_split_pko20_16_4 (a.futPtr + 0x298#64) hpko20
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpko_w5 hpko_16
    sep_rw [Entails.of_eq hpko_w5]
    rw [hpko_w0]
    sym_steps to 0x98
    rw [← hpko_w0]
    sep_rw [Entails.of_eq hpko_w5.symm, Entails.of_eq hpko_16]
    sym_steps 4
    have hpko_dst_16 := b04_split_pko20_16_4 (a.futPtr + 0x2b0#64) hpko20
    have hpko_dst_w5 := b04_split_pko20_words5 (a.futPtr + 0x2b0#64) hpko20
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpko_dst_16 hpko_dst_w5
    sep_rw [Entails.of_eq hpko_dst_16.symm, Entails.of_eq hpko_dst_w5]
    rw [hpko_w8, hpko_w12, hpko_w16]
    have hpc8 := ptsToU64_pair_eq (a.futPtr + 0xc8#64) a.kyberPreKeyStorePtr (pl.atomAddr kyberPreKeyStoreVtAtom.id)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpc8
    sep_rw [Entails.of_eq hpc8]
    sym_steps to 0xc8; sym_step; sym_bind_regs rCallK
    have hsimdCK : SimdV10To15Eq rb0 rCallK := b04_simd_after_call hsimdDS hcsDeS
    refine reaches_blr_call (rb := rCallK) (cap := rem)
      (nextPc := (shiftAtomPl pl bug04MdpAtom.id b04Win01e0Atom.id 0x01e0).atomAddr b04Win01e0Atom.id + 0xcc#64)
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
                 x24 := spF + 0x360#64, x25 := a.pollSretPtr, x26 := spF + 0x230#64,
                 x28 := a.cxPtr }
      (hsp := hcsK1.sp_eq) (h1 := hvtK1) (h19 := hcsK1.x19_eq) (h24 := hcsK1.x24_eq)
      (h25 := hcsK1.x25_eq) (h26 := hcsK1.x26_eq) (h28 := hcsK1.x28_eq)]
    sym_steps; sym_bind_regs r0080
    have hsimd0080 : SimdV10To15Eq rb0 r0080 := simdV10To15Eq_upd hsimdK1
    b04_exit3_to ctx 0x0080#64
    -- 3. `b04Win0000Atom@0x80` (`+0x0080 -> +0x02b8`): poll `mark_kyber_pre_key_used`, clean scratch
    rw [← hpko_w8, ← hpko_w12, ← hpko_w16]
    sep_rw [Entails.of_eq hpko_dst_w5.symm, Entails.of_eq hpko_16.symm,
      Entails.of_eq hp98.symm, Entails.of_eq hpc8.symm]
    refine reaches_forget_ptsTo_len (a.futPtr + 0x258#64) 20 hpko20 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (a.futPtr + 0x298#64) 20 hpko20 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (a.futPtr + 0x2b0#64) 20 hpko20 (by sep_frame; exact Entails.rfl) ?_
    rw [hpko_w12, hpko_w16]
    refine reaches_forget_at (spF + 0x68#64) 16 ?_ (hlen := by simp)
    refine reaches_forget_ptsTo_len (spF + 0x270#64) 16 rfl (by (try dsimp only [ptsToU128]); sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (spF + 0x280#64) 4 rfl (by (try dsimp only [ptsToU32]); sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x290#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (spF + 0x298#64) 4 rfl (by (try dsimp only [ptsToU32]); sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (spF + 0x29c#64) 16 rfl (by (try dsimp only [ptsToU128]); sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (spF + 0x2ac#64) 4 rfl (by (try dsimp only [ptsToU32]); sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_at (spF + 0x2d0#64) 32 ?_ (hlen := by simp)
    refine reaches_forget_ptsTo_len (spF + 0x2f0#64) 4 rfl (by (try dsimp only [ptsToU32]); sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x3b8#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x3c0#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x3c8#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x3d0#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (spF + 0x3d8#64) 4 rfl (by (try dsimp only [ptsToU32]); sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (spF + 0x3dc#64) 16 rfl (by (try dsimp only [ptsToU128]); sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (spF + 0x3ec#64) 16 rfl (by (try dsimp only [ptsToU128]); sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (spF + 0x3fc#64) 4 rfl (by (try dsimp only [ptsToU32]); sep_frame; exact Entails.rfl) ?_
    sep_rw [
      uninit_merge_off a.futPtr 0x250 8 20 0x258 0x1c,
      uninit_merge_off a.futPtr 0x250 0x1c 0x14 0x26c 0x30,
      uninit_merge_off a.futPtr 0x2ad 3 20 0x2b0 0x17,
      uninit_merge_off a.futPtr 0x2ad 0x17 4 0x2c4 0x1b,
      uninit_merge spF 0x68 16 0x78,
      uninit_merge spF 0x78 0x1f8 0x270,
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
      uninit_merge spF 0x2f4 0xc4 0x3b8,
      uninit_merge spF 0x3b8 8 0x3c0,
      uninit_merge spF 0x3c0 8 0x3c8,
      uninit_merge spF 0x3c8 8 0x3d0,
      uninit_merge_off spF 0x3d0 8 4 0x3d8 12,
      uninit_merge_off spF 0x3d0 12 16 0x3dc 28,
      uninit_merge_off spF 0x3d0 28 16 0x3ec 44,
      uninit_merge_off spF 0x3d0 44 4 0x3fc 48
    ]
    refine reaches_with_fut_vt sdeps.vt_mark_kpk (by sep_frame; exact Entails.rfl) ?_; dsimp only
    refine reaches_with_sub bug04MdpAtom b04Win0000Atom 0x0000 0x80 hmdp hno_ven b04Win0000Atom_ok rfl
      (by sep_frame; exact Entails.rfl) fun hsub80 _ => ?_
    have _ := hsub80
    sym_steps 3; sym_step; sym_bind_regs rPollK
    have hsimdPK : SimdV10To15Eq rb0 rPollK := simdV10To15Eq_upd hsimd0080
    refine reaches_blr_call (rb := rPollK) (cap := rem)
      (nextPc := (shiftAtomPl pl bug04MdpAtom.id b04Win0000Atom.id 0x0000).atomAddr b04Win0000Atom.id + 0x90#64)
      (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
        (sdeps.poll_mark_kpk_ok (spF + 0x3d0#64) futK a.kyberPreKeyStorePtr (a.ctPtr + 0xa8#64)
          kp.preKeyId pm.signedPreKeyId dqCt dqFs entries chKpkOt chKpkLr pm.baseKey
          (paS - mallocPhysCost 32) (saS - mallocSlotsCost 32)))
      hspF_al rfl (by dsimp [markKyberPreKeyUsedPollSpec]; omega)
      (by dsimp only [rPollK, markKyberPreKeyUsedPollSpec]
          rw [pure_eq_emp ⟨rfl, rfl, h3d0_al, h3d0_48, hkpk80, hch_ot, hch_lr, hv_ot, hv_lr_bk,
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
    rw [show (spF + 0x3d0#64) + 8#64 = spF + 0x3d8#64 by bv_omega]
    rw [regs_eq_of_fields rK2
      { rK2 with sp := spF, x19 := a.futPtr, x24 := spF + 0x360#64, x25 := a.pollSretPtr,
                 x26 := spF + 0x230#64, x28 := a.cxPtr }
      (hsp := hcsK2.sp_eq) (h19 := hcsK2.x19_eq) (h24 := hcsK2.x24_eq)
      (h25 := hcsK2.x25_eq) (h26 := hcsK2.x26_eq) (h28 := hcsK2.x28_eq)]
    sym_steps; sym_bind_regs r02b8
    have hsimd02b8 : SimdV10To15Eq rb0 r02b8 := simdV10To15Eq_upd hsimdK2
    b04_exit3_to ctx 0x02b8#64
    exact Reaches.mono_pre
      (by dsimp only [MdpArgsBlock, spF, resultOkNeg2Word, ptsToU64, ptsToU32, ptsToU128, ptsToU8]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel)
      (hcont r02b8 futK vecBs24 tail40K paK saK rfl rfl rfl rfl rfl rfl rfl
        hsimd02b8 hfutK_nz hfutK_32 hvec24 ht40K (by omega) (by omega))
  sym_branch hdzS
  · exact Reaches.mono_pre (by dsimp only [ptsToU64, ptsToU32, ptsToU128, ptsToU8]; sep_cancel)
      (hjoinDS rPreDS cs_of_fields)
  · sym_steps 1; sym_step; sym_bind_regs rCallDS
    have hcsPreDS : CalleeSavedPreserved rPreDS rCallDS := cs_of_fields
    exact reaches_blr_call (rb := rCallDS) (cap := rem)
      (nextPc := (shiftAtomPl pl bug04MdpAtom.id b04Win01e0Atom.id 0x01e0).atomAddr b04Win01e0Atom.id + 0x68#64)
      (AbiCallOk.mono_ctx (sepConj_elim_right _ _) sdeps.fut_drop_noop_ok)
      hspF_al rfl (by dsimp [noopRetSpec]; omega)
      (by dsimp only [noopRetSpec]; sep_frame; exact Entails.rfl)
      fun rDS hcsDS => Reaches.mono_pre
        (by dsimp only [noopRetSpec, rCallDS, ptsToU64, ptsToU32, ptsToU128, ptsToU8]; sep_cancel)
        (hjoinDS rDS (CalleeSavedPreserved.trans hcsPreDS hcsDS))

set_option maxHeartbeats 1600000 in
/-- Stage 4b (`+0x02b8 -> ret`): drops `mark_kpk` future, **skips `remove_pre_key`** (the
`Synthetic/Bug04` mutation!), calls `store_session` + poll + drop, runs
`drop_glue<SessionStructure>`, drops empty `prev`, and returns `Poll::Ready(Ok(pt))`. -/
private theorem b04_stage4b_store_and_ret_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpArgs) {abortEnv Frame Out : SepProp}
    (sdeps : CliExtStoresSpqr onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps cliStoresSpqrOps abortEnv)
    {rb0 r02b8 : MachineRegs} {rem pa sa : Nat} {futK : BitVec 64}
    {dqR : Dfrac} {rName : List (BitVec 8)} {rDev : BitVec 8}
    {chSess : DirChanges} {sd'' : ProtoSessionData}
    {pt vecBs24 tail40K serBs : List (BitVec 8)}
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmdp : ctx ⊢ CodeAtomLoaded bug04MdpAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl)
    (hdrop_ss : ∀ ptr sd pa' sa',
      AbiCallOk onExit (pl.atomAddr bug04DropSsId) ctx
        (dropGlueSessionStructureSpec m.Heap m.Block ptr sd pa' sa' m.freeStackNeed))
    (ha : B04MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3280 ≤ rb0.sp.toNat)
    (hrem : 128 + m.mallocStackNeed + m.freeStackNeed + cliStoresSpqrOps.pollStack ≤ rem)
    (hrn : rName.length ≤ 8180) (hch_sess : chSess.length ≤ 64)
    (hser_bnd : cliStoresSpqrOps.sessSerBounded [] (some sd''))
    (hser_ok : cliStoresSpqrOps.sessEnc [] (some sd'') = some serBs)
    (hfutK_nz : futK ≠ 0#64) (_hfutK_32 : futK.toNat + 32 ≤ 2 ^ 64)
    (hvec24 : vecBs24.length = 24) (ht40K : tail40K.length = 40)
    (hpa : mallocPhysCost 32 + cliStoresSpqrOps.sessPollPhys ≤ pa)
    (hsa : mallocSlotsCost 32 + cliStoresSpqrOps.sessPollSlots ≤ sa)
    (hr_sp : r02b8.sp = rb0.sp - 0xcd0#64) (hr_19 : r02b8.x19 = a.futPtr)
    (hr_23 : r02b8.x23 = resultOkNeg2Word)
    (hr_24 : r02b8.x24 = (rb0.sp - 0xcd0#64) + 0x360#64)
    (hr_25 : r02b8.x25 = a.pollSretPtr)
    (hr_26 : r02b8.x26 = (rb0.sp - 0xcd0#64) + 0x230#64)
    (hr_28 : r02b8.x28 = a.cxPtr) (hsimd : SimdV10To15Eq rb0 r02b8)
    (hout : ∀ paT saT,
      pa - (mallocPhysCost 32 + cliStoresSpqrOps.sessPollPhys) ≤ paT →
      sa - (mallocSlotsCost 32 + cliStoresSpqrOps.sessPollSlots) ≤ saT →
      (PollReadyVecResultOwn m.Block a.pollSretPtr (some pt) ∗
        ptsToUninit a.futPtr 0x2ac ∗ ptsToU8 (a.futPtr + 0x2ac#64) .full 1#8 ∗
        ptsToUninit (a.futPtr + 0x2ad#64) 0x513 ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
        DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full
          (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗
        m.Heap paT saT ∗ Frame) ⊢ Out) :
    let spF := rb0.sp - 0xcd0#64
    Reaches onExit (pl.atomAddr bug04MdpAtom.id + 0x02b8#64)
      (ctx ∗ regsOwn r02b8 ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
        ptsToUninit a.futPtr 0x70 ∗
        MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd'') ∗
        ptsToUninit (a.futPtr + 0x250#64) 0x30 ∗
        ptsToU32 (a.futPtr + 0x280#64) .full (word32OfBytesLE vecBs24 0) ∗
        ptsToU128 (a.futPtr + 0x284#64) .full (word128OfBytesLE (vecBs24.drop 4) 0) ∗
        ptsToU32 (a.futPtr + 0x294#64) .full (word32OfBytesLE (vecBs24.drop 20) 0) ∗
        ptsToUninit (a.futPtr + 0x298#64) 0x14 ∗
        ptsToU8 (a.futPtr + 0x2ac#64) .full 0#8 ∗
        ptsToUninit (a.futPtr + 0x2ad#64) 0x1b ∗
        ptsToU64 (a.futPtr + 0x2c8#64) .full futK ∗
        ptsToU64 (a.futPtr + 0x2d0#64) .full (pl.atomAddr markKyberPreKeyUsedFutVtAtom.id) ∗
        ptsToUninit (a.futPtr + 0x2d8#64) 0x4e8 ∗
        ptsToUninit futK 32 ∗ m.Block futK 32 ∗
        ptsToUninit spF 0x3d0 ∗
        ptsToU64 (spF + 0x3d0#64) .full resultOkNeg2Word ∗
        ptsTo (spF + 0x3d8#64) .full tail40K ∗
        ptsToUninit (spF + 0x400#64) 0x860 ∗
        MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
        (ptsTo (a.pollSretPtr + 8#64) .full vecBs24 -∗
          RustVecU8Own m.Block (a.pollSretPtr + 8#64) .full pt) ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
        DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        m.Heap pa sa ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 3280) ∗ Out) := by
  intro spF
  have hfut_bnd : a.futPtr.toNat + 0x7c0 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hsp_lt : spF.toNat + 0xc60 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have h3d0_al : (spF + 0x3d0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h3d0_48 : (spF + 0x3d0#64).toNat + 48 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hdealloc_ok := fun ptr req pa' sa' =>
    dealloc_no_refund_in_rt_ctx m ptr req pa' sa' hplR hrt hm
  -- Split `spF + 0..0x3d0` and `a.futPtr + 0x2ad..0x2c8`, plus `tail40K`
  have hsp0_seg := ptsToUninit_eq_segments spF
    [0x300, 32, 4, 12, 32, 4, 0xc, 16, 4, 16, 0x4c]
  have h2ad_seg := ptsToUninit_eq_segments (a.futPtr + 0x2ad#64) [3, 8, 8, 8]
  dsimp only [UninitSegments, listNatSum] at hsp0_seg h2ad_seg
  simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd, sepConj_emp] at hsp0_seg h2ad_seg
  have h40K_sp := split_tail40_for_exit (spF + 0x3d8#64) ht40K
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h40K_sp
  sep_rw [Entails.of_eq hsp0_seg, Entails.of_eq h2ad_seg, Entails.of_eq h40K_sp]
  -- 1. `b04Win01e0Atom@0xd8` (`+0x02b8 -> +0x0398`): drop `futK`, `store_session`, poll, drop `futT`
  refine reaches_with_fut_vt sdeps.vt_mark_kpk (by sep_frame; exact Entails.rfl) ?_; dsimp only
  refine reaches_pers_extract (b04_vt_store_session hvt) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_fut_vt sdeps.vt_store_session (by sep_frame; exact Entails.rfl) ?_; dsimp only
  refine reaches_with_sub bug04MdpAtom b04Win01e0Atom 0x01e0 0xd8 hmdp hno_ven b04Win01e0Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub2b8 hven2b8 => ?_
  have _ := hsub2b8
  have _ := hven2b8 b04Win01e0Atom.id 0x118; have _ := hven2b8 b04Win01e0Atom.id 0x1ac
  rw [regs_eq_of_fields r02b8
    { r02b8 with sp := spF, x19 := a.futPtr, x23 := resultOkNeg2Word,
                 x24 := spF + 0x360#64, x25 := a.pollSretPtr,
                 x26 := spF + 0x230#64, x28 := a.cxPtr }
    (hsp := hr_sp) (h19 := hr_19) (h23 := hr_23) (h24 := hr_24)
    (h25 := hr_25) (h26 := hr_26) (h28 := hr_28)]
  sym_steps to 0xfc; sym_bind_regs rPreDK
  have hsimdPreDK : SimdV10To15Eq rb0 rPreDK := simdV10To15Eq_upd hsimd
  have hjoinDK : ∀ rDK : MachineRegs, CalleeSavedPreserved rPreDK rDK →
      Reaches onExit ((shiftAtomPl pl bug04MdpAtom.id b04Win01e0Atom.id 0x01e0).atomAddr b04Win01e0Atom.id + 0x108#64)
        (CodeAtomLoaded b04Win01e0Atom (shiftAtomPl pl bug04MdpAtom.id b04Win01e0Atom.id 0x01e0) ∗
          ctx ∗ regsOwn rDK ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
          ptsToU64 (pl.atomAddr markKyberPreKeyUsedFutVtAtom.id) .discarded (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id) ∗
          ptsToU64 (pl.atomAddr markKyberPreKeyUsedFutVtAtom.id + 8#64) .discarded 32#64 ∗
          ptsToU64 (pl.atomAddr markKyberPreKeyUsedFutVtAtom.id + 16#64) .discarded 8#64 ∗
          ptsToU64 (pl.atomAddr markKyberPreKeyUsedFutVtAtom.id + 24#64) .discarded (pl.atomAddr markKyberPreKeyUsedPollAtom.id) ∗
          ptsToU64 (pl.atomAddr sessionStoreVtAtom.id + 32#64) .discarded (pl.symAddr storeSessionSym) ∗
          ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id) .discarded (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id) ∗
          ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id + 8#64) .discarded 32#64 ∗
          ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id + 16#64) .discarded 8#64 ∗
          ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id + 24#64) .discarded (pl.atomAddr storeSessionPollAtom.id) ∗
          ptsToUninit futK 32 ∗ m.Block futK 32 ∗ m.Heap pa sa ∗
          ptsToUninit a.futPtr 0x70 ∗
          MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
          SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd'') ∗
          ptsToUninit (a.futPtr + 0x250#64) 0x30 ∗
          ptsToU32 (a.futPtr + 0x280#64) .full (word32OfBytesLE vecBs24 0) ∗
          ptsToU128 (a.futPtr + 0x284#64) .full (word128OfBytesLE (vecBs24.drop 4) 0) ∗
          ptsToU32 (a.futPtr + 0x294#64) .full (word32OfBytesLE (vecBs24.drop 20) 0) ∗
          ptsToUninit (a.futPtr + 0x298#64) 0x14 ∗
          ptsToU8 (a.futPtr + 0x2ac#64) .full 0#8 ∗
          ptsToUninit (a.futPtr + 0x2ad#64) 3 ∗
          ptsToUninit (a.futPtr + 0x2b0#64) 8 ∗
          ptsToUninit (a.futPtr + 0x2b8#64) 8 ∗
          ptsToUninit (a.futPtr + 0x2c0#64) 8 ∗
          ptsToU64 (a.futPtr + 0x2c8#64) .full futK ∗
          ptsToU64 (a.futPtr + 0x2d0#64) .full (pl.atomAddr markKyberPreKeyUsedFutVtAtom.id) ∗
          ptsToUninit (a.futPtr + 0x2d8#64) 0x4e8 ∗
          ptsToUninit spF 0x300 ∗
          ptsTo (spF + 0x300#64) .full
            (leBytes128 (word128OfBytesLE (tail40K.drop 4) 0) ++
              leBytes128 (word128OfBytesLE (tail40K.drop 20) 0)) ∗
          ptsToU32 (spF + 0x320#64) .full (word32OfBytesLE (tail40K.drop 36) 0) ∗
          ptsToUninit (spF + 0x324#64) 12 ∗
          ptsToUninit (spF + 0x330#64) 32 ∗
          ptsToUninit (spF + 0x350#64) 4 ∗
          ptsToUninit (spF + 0x354#64) 0xc ∗
          ptsToUninit (spF + 0x360#64) 16 ∗
          ptsToUninit (spF + 0x370#64) 4 ∗
          ptsToUninit (spF + 0x374#64) 16 ∗
          ptsToUninit (spF + 0x384#64) 0x4c ∗
          ptsToU64 (spF + 0x3d0#64) .full resultOkNeg2Word ∗
          ptsToU32 (spF + 0x3d8#64) .full (word32OfBytesLE tail40K 0) ∗
          ptsToU128 (spF + 0x3dc#64) .full (word128OfBytesLE (tail40K.drop 4) 0) ∗
          ptsToU128 (spF + 0x3ec#64) .full (word128OfBytesLE (tail40K.drop 20) 0) ∗
          ptsToU32 (spF + 0x3fc#64) .full (word32OfBytesLE (tail40K.drop 36) 0) ∗
          ptsToUninit (spF + 0x400#64) 0x860 ∗
          MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
          (ptsTo (a.pollSretPtr + 8#64) .full vecBs24 -∗
            RustVecU8Own m.Block (a.pollSretPtr + 8#64) .full pt) ∗
          CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
          DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
          Frame)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 3280) ∗ Out) := by
    intro rDK hcsDK
    have hsimdDK : SimdV10To15Eq rb0 rDK := simdV10To15Eq_step hsimdPreDK hcsDK
    rw [regs_eq_of_fields rDK
      { rDK with sp := spF, x19 := a.futPtr, x20 := pl.atomAddr markKyberPreKeyUsedFutVtAtom.id,
                 x21 := futK, x23 := resultOkNeg2Word, x24 := spF + 0x360#64,
                 x25 := a.pollSretPtr, x26 := spF + 0x230#64, x28 := a.cxPtr }
      (hsp := hcsDK.sp_eq) (h19 := hcsDK.x19_eq) (h20 := hcsDK.x20_eq) (h21 := hcsDK.x21_eq)
      (h23 := hcsDK.x23_eq) (h24 := hcsDK.x24_eq) (h25 := hcsDK.x25_eq) (h26 := hcsDK.x26_eq)
      (h28 := hcsDK.x28_eq)]
    have hfree_rem : m.freeStackNeed ≤ rem := by omega
    sym_steps to 0x118
    sym_call (liftSubSymOk bug04MdpAtom.id b04Win01e0Atom 0x01e0 (hdealloc_ok futK 32 pa sa))
    have hcsDeK := ‹CalleeSavedPreserved _ _›
    -- Skip `remove_pre_key` and enter `store_session` at `+0x124` (`0x304`)
    have hp88 := ptsToU64_pair_eq (a.futPtr + 0x88#64) a.sessionStorePtr (pl.atomAddr sessionStoreVtAtom.id)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp88
    dsimp only [MdpArgsBlock]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sep_rw [Entails.of_eq hp88]
    sym_steps to 0x134; sym_step; sym_bind_regs rCallT
    have hsimdCT : SimdV10To15Eq rb0 rCallT := b04_simd_after_call hsimdDK hcsDeK
    refine reaches_blr_call (rb := rCallT) (cap := rem)
      (nextPc := (shiftAtomPl pl bug04MdpAtom.id b04Win01e0Atom.id 0x01e0).atomAddr b04Win01e0Atom.id + 0x138#64)
      (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
        (sdeps.store_session_ok a.sessionStorePtr a.remoteAddrPtr (a.futPtr + 0xe0#64) pa sa))
      hspF_al rfl (by dsimp [storeSessionSpec, boxed32Ptr3TraitSpec]; omega)
      (by dsimp only [rCallT, storeSessionSpec, boxed32Ptr3TraitSpec]
          rw [pure_eq_emp ⟨rfl, rfl, rfl, by omega, by omega⟩, emp_sepConj]; sep_frame; exact Entails.rfl)
      fun rT1 hcsT1 => ?_
    dsimp only [storeSessionSpec, boxed32Ptr3TraitSpec]; sym_open_inv as ⟨hvtT1⟩
    have hsimdT1 : SimdV10To15Eq rb0 rT1 := simdV10To15Eq_step hsimdCT hcsT1
    let futT := rT1.x0
    -- Forget `spF + 0x3d0..0x400` (`tail40K`) before polling `store_session`
    refine reaches_forget_u64 (spF + 0x3d0#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (spF + 0x3d8#64) 4 rfl (by (try dsimp only [ptsToU32]); sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (spF + 0x3dc#64) 16 rfl (by (try dsimp only [ptsToU128]); sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (spF + 0x3ec#64) 16 rfl (by (try dsimp only [ptsToU128]); sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (spF + 0x3fc#64) 4 rfl (by (try dsimp only [ptsToU32]); sep_frame; exact Entails.rfl) ?_
    sep_rw [
      uninit_merge_off spF 0x3d0 8 4 0x3d8 12,
      uninit_merge_off spF 0x3d0 12 16 0x3dc 28,
      uninit_merge_off spF 0x3d0 28 16 0x3ec 44,
      uninit_merge_off spF 0x3d0 44 4 0x3fc 48
    ]
    sep_rw [b04_cliAddressOwn_split_ref m.Block a.remoteAddrPtr dqR rName rDev]
    sym_open_inv as ⟨pad7R, hpad7R⟩
    rw [regs_eq_of_fields rT1
      { rT1 with sp := spF, x1 := pl.atomAddr storeSessionFutVtAtom.id, x19 := a.futPtr,
                 x24 := spF + 0x360#64, x25 := a.pollSretPtr, x26 := spF + 0x230#64,
                 x28 := a.cxPtr }
      (hsp := hcsT1.sp_eq) (h1 := hvtT1) (h19 := hcsT1.x19_eq) (h24 := hcsT1.x24_eq)
      (h25 := hcsT1.x25_eq) (h26 := hcsT1.x26_eq) (h28 := hcsT1.x28_eq)]
    sym_steps to 0x14c; sym_step; sym_bind_regs rPollT
    have hsimdPT : SimdV10To15Eq rb0 rPollT := simdV10To15Eq_upd hsimdT1
    refine reaches_blr_call (rb := rPollT) (cap := rem)
      (nextPc := (shiftAtomPl pl bug04MdpAtom.id b04Win01e0Atom.id 0x01e0).atomAddr b04Win01e0Atom.id + 0x150#64)
      (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
        (sdeps.poll_store_session_ok (spF + 0x3d0#64) futT a.sessionStorePtr a.remoteAddrPtr
          (a.futPtr + 0xe0#64) dqR .full chSess rName rDev [] (some sd'')
          (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32)))
      hspF_al rfl (by dsimp [storeSessionPollSpec]; omega)
      (by dsimp only [rPollT, storeSessionPollSpec]
          rw [pure_eq_emp ⟨rfl, rfl, h3d0_al, h3d0_48, hrn, hch_sess, hser_bnd, by omega, by omega⟩,
            emp_sepConj]
          sep_frame; exact Entails.rfl)
      fun rT2 hcsT2 => ?_
    dsimp only [storeSessionPollSpec]
    sym_open_inv as ⟨paT, saT, hpaT, hsaT⟩
    rw [hser_ok]; dsimp only [PollReadyUnitResultOwn]; simp only [↓reduceIte]
    sym_open_inv as ⟨tail40T, _, ht40T⟩
    have hsimdT2 : SimdV10To15Eq rb0 rT2 := simdV10To15Eq_step hsimdPT hcsT2
    sep_rw [b04_cliAddressOwn_of_ref m.Block a.remoteAddrPtr dqR rName rDev hpad7R]
    refine reaches_bupd_sub
      (boxedFut32Ptr3_to_raw m.Block futT a.sessionStorePtr a.remoteAddrPtr (a.futPtr + 0xe0#64) 1#8)
      (by sep_frame; exact Entails.rfl) ?_
    dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨hfutT_nz, _, hfutT_32⟩
    rw [show (spF + 0x3d0#64) + 8#64 = spF + 0x3d8#64 by bv_omega]
    have h40T_sp := split_tail40_for_exit (spF + 0x3d8#64) ht40T
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h40T_sp
    sep_rw [Entails.of_eq h40T_sp]
    rw [regs_eq_of_fields rT2
      { rT2 with sp := spF, x19 := a.futPtr, x24 := spF + 0x360#64, x25 := a.pollSretPtr,
                 x26 := spF + 0x230#64, x28 := a.cxPtr }
      (hsp := hcsT2.sp_eq) (h19 := hcsT2.x19_eq) (h24 := hcsT2.x24_eq)
      (h25 := hcsT2.x25_eq) (h26 := hcsT2.x26_eq) (h28 := hcsT2.x28_eq)]
    sym_steps to 0x190; sym_bind_regs rPreDT
    have hsimdPreDT : SimdV10To15Eq rb0 rPreDT := simdV10To15Eq_upd hsimdT2
    have hjoinDT : ∀ rDT : MachineRegs, CalleeSavedPreserved rPreDT rDT →
        Reaches onExit ((shiftAtomPl pl bug04MdpAtom.id b04Win01e0Atom.id 0x01e0).atomAddr b04Win01e0Atom.id + 0x19c#64)
          (CodeAtomLoaded b04Win01e0Atom (shiftAtomPl pl bug04MdpAtom.id b04Win01e0Atom.id 0x01e0) ∗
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
            ptsToU8 (a.futPtr + 0x2ac#64) .full 0#8 ∗
            ptsToUninit (a.futPtr + 0x2ad#64) 3 ∗
            ptsToU64 (a.futPtr + 0x2b0#64) .full futT ∗
            ptsToU64 (a.futPtr + 0x2b8#64) .full (pl.atomAddr storeSessionFutVtAtom.id) ∗
            ptsToUninit (a.futPtr + 0x2c0#64) 8 ∗
            ptsToU64 (a.futPtr + 0x2c8#64) .full futK ∗
            ptsToU64 (a.futPtr + 0x2d0#64) .full (pl.atomAddr markKyberPreKeyUsedFutVtAtom.id) ∗
            ptsToUninit (a.futPtr + 0x2d8#64) 0x4e8 ∗
            ptsToUninit spF 0x300 ∗
            ptsTo (spF + 0x300#64) .full
              (leBytes128 (word128OfBytesLE (tail40K.drop 4) 0) ++
                leBytes128 (word128OfBytesLE (tail40K.drop 20) 0)) ∗
            ptsToU32 (spF + 0x320#64) .full (word32OfBytesLE (tail40K.drop 36) 0) ∗
            ptsToUninit (spF + 0x324#64) 12 ∗
            ptsTo (spF + 0x330#64) .full
              (leBytes128 (word128OfBytesLE (tail40T.drop 4) 0) ++
                leBytes128 (word128OfBytesLE (tail40T.drop 20) 0)) ∗
            ptsToU32 (spF + 0x350#64) .full (word32OfBytesLE (tail40T.drop 36) 0) ∗
            ptsToUninit (spF + 0x354#64) 0xc ∗
            ptsToUninit (spF + 0x360#64) 16 ∗
            ptsToUninit (spF + 0x370#64) 4 ∗
            ptsToUninit (spF + 0x374#64) 16 ∗
            ptsToUninit (spF + 0x384#64) 0x4c ∗
            ptsToU64 (spF + 0x3d0#64) .full resultOkNeg2Word ∗
            ptsToU32 (spF + 0x3d8#64) .full (word32OfBytesLE tail40T 0) ∗
            ptsToU128 (spF + 0x3dc#64) .full (word128OfBytesLE (tail40T.drop 4) 0) ∗
            ptsToU128 (spF + 0x3ec#64) .full (word128OfBytesLE (tail40T.drop 20) 0) ∗
            ptsToU32 (spF + 0x3fc#64) .full (word32OfBytesLE (tail40T.drop 36) 0) ∗
            ptsToUninit (spF + 0x400#64) 0x860 ∗
            MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
            (ptsTo (a.pollSretPtr + 8#64) .full vecBs24 -∗
              RustVecU8Own m.Block (a.pollSretPtr + 8#64) .full pt) ∗
            CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
            DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full
              (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗
            Frame)
          (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
            ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 3280) ∗ Out) := by
      intro rDT hcsDT
      have hsimdDT : SimdV10To15Eq rb0 rDT := simdV10To15Eq_step hsimdPreDT hcsDT
      rw [regs_eq_of_fields rDT
        { rDT with sp := spF, x19 := a.futPtr, x20 := pl.atomAddr storeSessionFutVtAtom.id,
                   x21 := futT, x23 := resultOkNeg2Word, x24 := spF + 0x360#64,
                   x25 := a.pollSretPtr, x26 := spF + 0x230#64, x28 := a.cxPtr }
        (hsp := hcsDT.sp_eq) (h19 := hcsDT.x19_eq) (h20 := hcsDT.x20_eq) (h21 := hcsDT.x21_eq)
        (h23 := hcsDT.x23_eq) (h24 := hcsDT.x24_eq) (h25 := hcsDT.x25_eq) (h26 := hcsDT.x26_eq)
        (h28 := hcsDT.x28_eq)]
      sym_steps to 0x1ac
      sym_call (liftSubSymOk bug04MdpAtom.id b04Win01e0Atom 0x01e0 (hdealloc_ok futT 32 paT saT))
      have hcsDeT := ‹CalleeSavedPreserved _ _›
      sym_steps; sym_bind_regs r0398
      have hsimd0398 : SimdV10To15Eq rb0 r0398 := b04_simd_after_call hsimdDT hcsDeT
      b04_exit3_to ctx 0x0398#64
      -- 2. `b04Win0398Atom` (`+0x0398 -> +0x06e8 / +0x3460`): drop `sd''`, drop empty `prev`, jump to `0x3460`
      sep_rw [Entails.of_eq hp88.symm]
      refine reaches_forget_argsBlock (a.futPtr + 0x70#64) a (by bv_omega)
        (by dsimp only [MdpArgsBlock, ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
            sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (a.futPtr + 0x2b0#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (a.futPtr + 0x2b8#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (a.futPtr + 0x2c8#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (a.futPtr + 0x2d0#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_at (spF + 0x300#64) 32 ?_ (hlen := by simp)
      refine reaches_forget_ptsTo_len (spF + 0x320#64) 4 rfl (by (try dsimp only [ptsToU32]); sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_at (spF + 0x330#64) 32 ?_ (hlen := by simp)
      refine reaches_forget_ptsTo_len (spF + 0x350#64) 4 rfl (by (try dsimp only [ptsToU32]); sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (spF + 0x3d0#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_ptsTo_len (spF + 0x3d8#64) 4 rfl (by (try dsimp only [ptsToU32]); sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_ptsTo_len (spF + 0x3dc#64) 16 rfl (by (try dsimp only [ptsToU128]); sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_ptsTo_len (spF + 0x3ec#64) 16 rfl (by (try dsimp only [ptsToU128]); sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_ptsTo_len (spF + 0x3fc#64) 4 rfl (by (try dsimp only [ptsToU32]); sep_frame; exact Entails.rfl) ?_
      sep_rw [
        uninit_merge a.futPtr 0x70 0x70 0xe0,
        uninit_merge_off a.futPtr 0x2ad 3 8 0x2b0 11,
        uninit_merge_off a.futPtr 0x2ad 11 8 0x2b8 19,
        uninit_merge_off a.futPtr 0x2ad 19 8 0x2c0 27,
        uninit_merge_off a.futPtr 0x2ad 27 8 0x2c8 35,
        uninit_merge_off a.futPtr 0x2ad 35 8 0x2d0 43,
        uninit_merge_off a.futPtr 0x2ad 43 0x4e8 0x2d8 0x513,
        uninit_merge spF 0x300 32 0x320,
        uninit_merge spF 0x320 4 0x324,
        uninit_merge spF 0x324 12 0x330,
        uninit_merge spF 0x330 32 0x350,
        uninit_merge spF 0x350 4 0x354,
        uninit_merge spF 0x354 0xc 0x360,
        uninit_merge_off spF 0x384 0x4c 8 0x3d0 0x54,
        uninit_merge_off spF 0x384 0x54 4 0x3d8 0x58,
        uninit_merge_off spF 0x384 0x58 16 0x3dc 0x68,
        uninit_merge_off spF 0x384 0x68 16 0x3ec 0x78,
        uninit_merge_off spF 0x384 0x78 4 0x3fc 0x7c,
        uninit_merge_off spF 0x384 0x7c 0x860 0x400 0x8dc
      ]
      -- Unpack `SessionRecordRawOwn [] (some sd'')` and peek `cap0` for `0x398`
      dsimp only [SessionRecordRawOwn, OptSessionStructureOwn]
      sym_open_inv as ⟨_⟩
      rw [show (a.futPtr + 0xe0#64) + 0x18#64 = a.futPtr + 0xf8#64 by bv_omega]
      refine reaches_apply_sub (sessionStructure_peek_cap (a.futPtr + 0xf8#64) sd'')
        (by sep_frame; exact Entails.rfl) ?_
      sym_open_inv as ⟨cap0, RestSS0, hcap0_63⟩
      refine reaches_with_sub bug04MdpAtom b04Win0398Atom 0x0398 0 hmdp hno_ven b04Win0398Atom_ok rfl
        (by sep_frame; exact Entails.rfl) fun hsub398 hven398 => ?_
      have _ := hsub398
      have _ := hven398 b04Win0398Atom.id 0x28; have _ := hven398 b04Win0398Atom.id 0xbc
      sym_steps 10; sym_branch hcmn0
      · exact False.elim (Bool.eq_false_iff.mp (ofNat64_add_one_ne_zero hcap0_63) hcmn0)
      have hrestore_ss0 :
          (ptsToU64 (a.futPtr + 0xf8#64) .full (BitVec.ofNat 64 cap0) ∗ RestSS0 ∗
            ((ptsToU64 (a.futPtr + 0xf8#64) .full (BitVec.ofNat 64 cap0) ∗ RestSS0) -∗
              SessionStructureOwn m.Block (a.futPtr + 0xf8#64) .full sd'')) ⊢
          SessionStructureOwn m.Block (a.futPtr + 0xf8#64) .full sd'' := by
        rw [← sepConj_assoc]; exact sepImp_mp_swap _ _
      refine reaches_apply_sub hrestore_ss0 (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
      sym_call (liftSubAtomOk bug04MdpAtom.id b04Win0398Atom 0x0398
        (hdrop_ss (a.futPtr + 0xf8#64) sd'' paT saT))
      have hcsDss := ‹CalleeSavedPreserved _ _›
      -- Unpack empty `prev` vec (`a.futPtr + 0xe0`)
      dsimp only [RustVecVecU8Own]
      sym_open_inv as ⟨prevCap, prevBuf, _, _, hprevCap63, _, hprevBufNe, _, hprevBufBnd⟩
      have hp_e8 := ptsToU64_pair_eq (a.futPtr + 0xe8#64) prevBuf 0#64
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp_e8
      sep_rw [Entails.of_eq hp_e8]
      sym_steps 4; sym_branch hcbz_prev
      · -- `prevCap = 0`: jump to `0x6e8` (`b04Win0680Atom@0x68`: `mov x23, #-2; b 0x3460`)
        have hpc0 : prevCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbz_prev
        subst hpc0; simp only [↓reduceIte, emp_sepConj]
        sym_bind_regs r06e8
        have hsimd06e8 : SimdV10To15Eq rb0 r06e8 := b04_simd_after_call hsimd0398 hcsDss
        b04_exit3_to ctx 0x06e8#64
        refine reaches_with_sub bug04MdpAtom b04Win0680Atom 0x0680 0x68 hmdp hno_ven b04Win0680Atom_ok rfl
          (by sep_frame; exact Entails.rfl) fun hsub6e8 _ => ?_
        have _ := hsub6e8
        sym_steps; sym_bind_regs r3460
        have hsimd3460 : SimdV10To15Eq rb0 r3460 := simdV10To15Eq_upd hsimd06e8
        b04_exit3_to ctx 0x3460#64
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
          uninit_merge a.futPtr 0x298 0x14 0x2ac
        ]
        refine reaches_mat_uninit (spF + 0x374#64) 16 (by sep_frame; exact Entails.rfl) fun tail16 ht16 => ?_
        exact Reaches.mono_pre
          (by dsimp only [spF, ptsToU128, ptsToU32, ptsToU8]; sep_cancel)
          (b04_ret_3460 m a (rb0 := rb0) (rb := r3460) (rem := rem) (pt := pt)
            (vecBs24 := vecBs24) (tail16 := tail16)
            (Frame := CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
              DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full
                (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗
              m.Heap paT saT ∗ Frame) (Out := Out)
            hmdp hno_ven ha hsp0 hf_le hvec24 ht16 rfl rfl (by dsimp only [r3460]; bv_omega)
            rfl rfl rfl hsimd3460
            (Entails.trans (by sep_perm) (hout paT saT (by omega) (by omega))))
      · -- `prevCap ≠ 0`: dealloc `prevBuf`, `mov x23, #-2; b 0x3460`
        have hpc_ne : prevCap ≠ 0 := fun h0 => by subst h0; simp at hcbz_prev
        simp only [hpc_ne, ↓reduceIte, RustVecU8SliceOwn, List.length_nil, Nat.mul_zero,
          Nat.sub_zero, emp_sepConj]
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
        sym_steps 4
        have hmul24 : ((BitVec.ofNat 64 prevCap + (BitVec.ofNat 64 prevCap <<< 1)) <<< 3) =
            BitVec.ofNat 64 (24 * prevCap) := by
          have hc1 : (BitVec.ofNat 64 prevCap).toNat = prevCap := ofNat64_toNat (by omega)
          have hc24 : (BitVec.ofNat 64 (24 * prevCap)).toNat = 24 * prevCap := ofNat64_toNat (by omega)
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, hc1, hc24, Nat.shiftLeft_eq, Nat.reducePow]; omega
        rw [hmul24]
        have _ := hprevBufNe; have _ := hprevBufBnd
        sym_call (liftSubSymOk bug04MdpAtom.id b04Win0398Atom 0x0398
          (hdealloc_ok prevBuf (24 * prevCap) paT saT))
        have hcsPrev := ‹CalleeSavedPreserved _ _›
        sym_steps; sym_bind_regs r3460
        have hsimd3460 : SimdV10To15Eq rb0 r3460 :=
          b04_simd_after_call (b04_simd_after_call hsimd0398 hcsDss) hcsPrev
        b04_exit3_to ctx 0x3460#64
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
          uninit_merge a.futPtr 0x298 0x14 0x2ac
        ]
        refine reaches_mat_uninit (spF + 0x374#64) 16 (by sep_frame; exact Entails.rfl) fun tail16 ht16 => ?_
        exact Reaches.mono_pre
          (by dsimp only [spF, ptsToU128, ptsToU32, ptsToU8]; sep_cancel)
          (b04_ret_3460 m a (rb0 := rb0) (rb := r3460) (rem := rem) (pt := pt)
            (vecBs24 := vecBs24) (tail16 := tail16)
            (Frame := CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
              DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full
                (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗
              m.Heap paT saT ∗ Frame) (Out := Out)
            hmdp hno_ven ha hsp0 hf_le hvec24 ht16 rfl rfl (by dsimp only [r3460]; bv_omega)
            rfl rfl rfl hsimd3460
            (Entails.trans (by sep_perm) (hout paT saT (by omega) (by omega))))
    sym_branch hdzT
    · exact Reaches.mono_pre (by dsimp only [ptsToU64, ptsToU32, ptsToU128, ptsToU8]; sep_cancel)
        (hjoinDT rPreDT cs_of_fields)
    · sym_steps 1; sym_step; sym_bind_regs rCallDT
      have hcsPreDT : CalleeSavedPreserved rPreDT rCallDT := cs_of_fields
      exact reaches_blr_call (rb := rCallDT) (cap := rem)
        (nextPc := (shiftAtomPl pl bug04MdpAtom.id b04Win01e0Atom.id 0x01e0).atomAddr b04Win01e0Atom.id + 0x19c#64)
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
      (nextPc := (shiftAtomPl pl bug04MdpAtom.id b04Win01e0Atom.id 0x01e0).atomAddr b04Win01e0Atom.id + 0x108#64)
      (AbiCallOk.mono_ctx (sepConj_elim_right _ _) sdeps.fut_drop_noop_ok)
      hspF_al rfl (by dsimp [noopRetSpec]; omega)
      (by dsimp only [noopRetSpec]; sep_frame; exact Entails.rfl)
      fun rDK hcsDK => Reaches.mono_pre
        (by dsimp only [noopRetSpec, rCallDK, ptsToU64, ptsToU32, ptsToU128, ptsToU8]; sep_cancel)
        (hjoinDK rDK (CalleeSavedPreserved.trans hcsPreDK hcsDK))

/-! ## 5. Top-Level `bug04_mdp_closure_ok` & `bug04_decrypt_prekey_ok` -/

private theorem b04_eval_eq {entries : FsPath → Option FsEntry} {pm : PreKeySignalMessage}
    {rName lName : List (BitVec 8)} {rDev lDev : BitVec 8}
    {chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess chKpkOt' chKpkLr' : DirChanges}
    {tape : List (BitVec 8)} {spkRec : SignedPreKeyRecordStructure} {ourSpkKp : KeyPair}
    {kp : KyberPayload} {kpkRec : SignedPreKeyRecordStructure} {kpkPub kpkSec : List (BitVec 8)}
    {opkId : BitVec 32} {opkRec : PreKeyRecord} {ourOpkKp : KeyPair}
    {ourIk : IdentityKey} {ourIdSk : PrivateKey} {bobSd0 sd'' : ProtoSessionData}
    {localRegId : BitVec 32} {pt serBs : List (BitVec 8)}
    (hver4 : pm.messageVersion = 4#8)
    (hpeer : evalPeerIdentity entries chIdPeers rName = some none)
    (hprom : synOpkProtocolOps.promoteMatch [] none pm.messageVersion.toNat pm.baseKey.serialize =
      some (false, [], none))
    (hspk : evalGetSignedPreKey entries chSpk pm.signedPreKeyId = some spkRec)
    (hspk_kp : curveKeyPairDecode spkRec.publicKey spkRec.privateKey = .ok ourSpkKp)
    (hkp : pm.kyberPayload = some kp)
    (hkpk : evalGetKyberPreKey entries chKpkOt chKpkLr kp.preKeyId = some kpkRec)
    (hkpk_kp : kemKeyPairOpt kpkRec.publicKey kpkRec.privateKey = some (kpkPub, kpkSec))
    (hopk_id : pm.preKeyId = some opkId)
    (hopk : evalGetPreKey entries chOpk opkId = some opkRec)
    (hopk_kp : (curveKeyPairDecode opkRec.preKey.publicKey opkRec.preKey.privateKey).toOption =
      some ourOpkKp)
    (hid_kp : evalGetIdentityKeyPair entries chIdOwn = some (ourIk, ourIdSk))
    (hbob : synOpkProtocolOps.bobEval ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kpkPub kpkSec
      kp.ciphertext (some ourOpkKp) (isSameAccountBool ourIk lName pm.identityKey rName) ourSpkKp =
      .ok bobSd0)
    (hreg : evalGetLocalRegId entries chIdOwn = some localRegId)
    (htry : evalTryDecryptWithState realCrypto.F realPqxdhPrims.K synOpkProtocolOps
      { bobSd0 with remoteRegistrationId := pm.registrationId, localRegistrationId := localRegId }
      pm.message .preKey rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) tape = .ok (pt, sd''))
    (hmark : evalMarkKyberUsed entries chKpkOt chKpkLr kp.preKeyId pm.signedPreKeyId pm.baseKey =
      (true, chKpkOt', chKpkLr'))
    (hser : cliStoresSpqrOps.sessEnc [] (some sd'') = some serBs) :
    bug04DecPrekeyEval entries pm rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape =
    .ok (pt, chIdOwn, dirUpsert chIdPeers rName pm.identityKey.publicKey.serialize,
      chKpkOt', chKpkLr', chOpk, dirUpsert chSess (addressTextBytes rName rDev) serBs) := by
  have hpp : handshakeProcessPrekeyEval synOpkProtocolOps entries pm rName lName
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk none =
      some ([], { bobSd0 with remoteRegistrationId := pm.registrationId, localRegistrationId := localRegId },
        some (kp.preKeyId, pm.signedPreKeyId), some opkId) := by
    unfold handshakeProcessPrekeyEval
    rw [hpeer]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hprom]; dsimp only
    rw [hver4]; simp only [show ((4#8 : BitVec 8) == 3#8) = false by decide, Bool.false_eq_true, ↓reduceIte]
    rw [hspk]; dsimp only
    rw [hspk_kp]; dsimp only
    rw [hkp]; dsimp only
    rw [hkpk]; dsimp only
    rw [hkpk_kp]; dsimp only
    rw [hopk_id]; dsimp only
    rw [hopk]; dsimp only
    rw [hopk_kp]; dsimp only [Option.map]
    rw [hid_kp]; dsimp only
    rw [hbob]; dsimp only
    rw [hreg]; rfl
  unfold bug04DecPrekeyEval
  rw [hpp]; dsimp only
  rw [htry]; dsimp only
  rw [hmark]; simp only [↓reduceIte]
  rw [hser]

/-- Every input in `bug04DecPrekeyDom` evaluates to `.ok`, so `bug04Hops.decPrekeyEval` never
panics on domain inputs. -/
theorem bug04Hops_decPrekeyEval_not_panic_of_dom
    {entries : FsPath → Option FsEntry} {pm : PreKeySignalMessage}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {lName : List (BitVec 8)} {lDev : BitVec 8}
    {chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges}
    {tape : List (BitVec 8)}
    (hdom : bug04Hops.decPrekeyDom entries pm rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape) :
    (bug04Hops.decPrekeyEval entries pm rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape).isPanic = false := by
  rcases hdom with ⟨_, _, _, _, _, _, _, _, _, _, _, hver4,
    _, _, _, _, _, _, _, _, _, _, _, _, hpeer_none, _, hprom_false,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hspk, hspk_kp, hkp, _, _, _, _, _, _, _, hkpk, hkpk_kp, _, hopk_id, _, hopk, hopk_kp_opt,
    hid_kp, hbob, hreg, _, _, _, htry_ok, hmark_ok, _, hser_ok⟩
  dsimp only [bug04Hops, BugInjection.Proofs.Computational.SynOpk.Ops.mkSynOpkHops]
  rw [b04_eval_eq hver4 hpeer_none hprom_false hspk hspk_kp hkp hkpk hkpk_kp
    hopk_id hopk hopk_kp_opt hid_kp hbob hreg htry_ok hmark_ok hser_ok]
  rfl

set_option maxHeartbeats 600000 in
private theorem b04_mdp_front1_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    {abortEnv Frame : SepProp} {post : BitVec 64 → SepProp}
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmc_sym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hmdp : ctx ⊢ CodeAtomLoaded bug04MdpAtom pl)
    (hdropSpe : ctx ⊢ CodeAtomLoaded bug04DropSpeAtom pl)
    (hdropSpeJt : ctx ⊢ RODataAtomLoaded bug04DropSpeJtAtom pl)
    (hcst20 : ctx ⊢ RODataAtomLoaded bug04Cst16Off20Atom pl)
    (hcst30 : ctx ⊢ RODataAtomLoaded bug04Cst16Off30Atom pl)
    (hlan89 : ctx ⊢ RODataAtomLoaded bug04Lanon89Atom pl)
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
    {kpkRec : SignedPreKeyRecordStructure} {kpkPub kpkSec : List (BitVec 8)} {opkId : BitVec 32}
    (ha : B04MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0)
    (hrx0 : rb0.x0 = a.pollSretPtr) (hrx1 : rb0.x1 = a.futPtr) (hrx2 : rb0.x2 = a.cxPtr)
    (hrem : 3280 + 304 + m.mallocStackNeed + m.freeStackNeed + cliStoresSpqrOps.pollStack +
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
    (hver_ne3 : pm.messageVersion ≠ 3#8)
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
    (hopk_id : pm.preKeyId = some opkId)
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
    (hcont : 3280 ≤ rb0.sp.toNat → ∀ (opkFut : BitVec 64) (r870 : MachineRegs) (pa3 sa3 : Nat),
      r870.sp = rb0.sp - 0xcd0#64 → r870.x0 = opkFut →
      r870.x1 = pl.atomAddr getPreKeyFutVtAtom.id → r870.x19 = a.futPtr →
      r870.x20 = a.futPtr + 0x380#64 → r870.x23 = a.futPtr + 0x4da#64 →
      r870.x24 = (rb0.sp - 0xcd0#64) + 0x360#64 → r870.x25 = a.pollSretPtr →
      r870.x26 = a.futPtr + 0x378#64 → r870.x28 = a.cxPtr →
      r870.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 r870 →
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
      let spF := rb0.sp - 0xcd0#64
      Reaches onExit (pl.atomAddr bug04MdpAtom.id + 0x0870#64)
        (ctx ∗ regsOwn r870 ∗ StackBelow spF (rem - 3280) ∗
          ptsToUninit a.futPtr 0x70 ∗
          MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
          SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] none ∗
          ptsToUninit (a.futPtr + 0x250#64) 0x5c ∗
          ptsToU8 (a.futPtr + 0x2ac#64) .full 0#8 ∗
          ptsToUninit (a.futPtr + 0x2ad#64) 3 ∗
          B04PpiEnv pl a ∗
          KeyPairAt (a.futPtr + 0x380#64) .full ourSpkKp ∗
          KemKeyPairOwn m.Block (a.futPtr + 0x3c0#64) .full kpkPub kpkSec ∗
          ptsToU64 (a.futPtr + 0x470#64) .full (a.ctPtr + 0x90#64) ∗
          ptsToUninit (a.futPtr + 0x478#64) 0x61 ∗
          ptsToU8 (a.futPtr + 0x4d9#64) .full 1#8 ∗
          ptsToU8 (a.futPtr + 0x4da#64) .full 0#8 ∗
          ptsToUninit (a.futPtr + 0x4db#64) 5 ∗
          ptsToU64 (a.futPtr + 0x4e0#64) .full opkFut ∗
          ptsToU64 (a.futPtr + 0x4e8#64) .full (pl.atomAddr getPreKeyFutVtAtom.id) ∗
          ptsToUninit (a.futPtr + 0x4f0#64) 0x2d0 ∗
          BoxedFuture16IdOwn m.Block opkFut a.preKeyStorePtr opkId 0#8 ∗
          ptsToU64 spF .full 0#64 ∗
          ptsToUninit (spF + 8#64) 0x98 ∗
          ptsToU64 (spF + 0xa0#64) .full (a.futPtr + 0x4da#64) ∗
          ptsToUninit (spF + 0xa8#64) 0x10 ∗
          ptsToU64 (spF + 0xb8#64) .full (a.futPtr + 0x378#64) ∗
          ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
          ptsToU64 (spF + 0xc8#64) .full (a.futPtr + 0x380#64) ∗
          ptsToU64 (spF + 0xd0#64) .full a.pollSretPtr ∗
          ptsToUninit (spF + 0xd8#64) 0xb88 ∗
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
    Reaches onExit (pl.atomAddr bug04MdpAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp rem ∗
        B04MdpFutureInitOwn pl a.futPtr a.ctPtr a.remoteAddrPtr a.localAddrPtr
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
  let remF := rem - 3280
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (b04_stage1_load_trust_promote_ok m a pext sdeps
      (rb0 := rb0) (rem := rem) (pa0 := pa) (sa0 := sa)
      hplR hno_ven hmc_sym hmc_code hmdp hcst20
      hrt hm hvt ha hsp0 hrx0 hrx1 hrx2 (by omega) hrn hdvr_s hdvr_p hdeser_b
      hload_none hpeer_none hver_ne3 hprom_bnd hprom_false (by omega) (by omega)
      fun hf_le rD9c pa1 sa1 hsp1 hx8_1 hx19_1 hx20_1 hx22_1 hx27_1 hx29_1 hsimd1 hpa1 hsa1 => ?_)
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (b04_stage2a_spk_ok m a pext sdeps
      (rb0 := rb0) (rD9c := rD9c) (rem := remF) (pa := pa1) (sa := sa1)
      hplR hno_ven hmdp hrt hm hvt ha hsp0 hf_le
      (by omega) (by omega) (by omega) hdvr_spk hb_spk hspk hspk_kp hkp
      hsp1 hx8_1 hx19_1 hx20_1 hx22_1 hx27_1 hx29_1 hsimd1
      fun kpkFut r840 pa2 sa2 hsp2 hx0_2 hx1_2 hx19_2 hx20_2 hx23_2 hx25_2 hx26_2 hx28_2 hx29_2 hsimd2 hpa2 hsa2 => ?_)
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (b04_stage2b_kpk_ok m a pext sdeps
      (rb0 := rb0) (r840 := r840) (rem := remF) (pa := pa2) (sa := sa2)
      hplR hno_ven hmdp hrt hm hrtMod hlog hvt
      hdropSpe hdropSpeJt hcst30 hlan89 ha hsp0 hf_le (by omega) (by omega) (by omega)
      hv_ot hv_lr hb_ot hb_lr hkpk hkpk_kp hkp hopk_id
      hsp2 hx0_2 hx1_2 hx19_2 hx20_2 hx23_2 hx25_2 hx26_2 hx28_2 hx29_2 hsimd2
      fun opkFut r870 pa3 sa3 hsp3 hx0_3 hx1_3 hx19_3 hx20_3 hx23_3 hx24_3 hx25_3 hx26_3 hx28_3 hx29_3 hsimd3 hpa3 hsa3 => ?_)
  exact Reaches.mono_pre (by sep_perm)
    (hcont hf_le opkFut r870 pa3 sa3 hsp3 hx0_3 hx1_3 hx19_3 hx20_3 hx23_3 hx24_3 hx25_3 hx26_3 hx28_3 hx29_3
      hsimd3 (by omega) (by omega))

set_option maxHeartbeats 600000 in
private theorem b04_mdp_front2_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    {abortEnv Frame : SepProp} {post : BitVec 64 → SepProp}
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmc_sym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hmdp : ctx ⊢ CodeAtomLoaded bug04MdpAtom pl)
    (hdppi : ctx ⊢ CodeAtomLoaded bug04DropPpiAtom pl)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl) (hm : ctx ⊢ m.Ctx)
    (pext : CliExtProtocol onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps abortEnv)
    (sdeps : CliExtStoresSpqr onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps cliStoresSpqrOps abortEnv)
    {rb0 r870 : MachineRegs} {rem pa sa : Nat} {opkFut : BitVec 64}
    {dqCt dqR dqL dqFs : Dfrac} {entries : FsPath → Option FsEntry}
    {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))}
    {rName lName : List (BitVec 8)} {rDev lDev : BitVec 8}
    {chIdOwn chOpk : DirChanges} {ourSpkKp : KeyPair} {kp : KyberPayload}
    {kpkPub kpkSec : List (BitVec 8)} {opkId : BitVec 32}
    {opkRec : PreKeyRecord} {ourOpkKp : KeyPair}
    {ourIk : IdentityKey} {ourIdSk : PrivateKey}
    {bobSd0 : ProtoSessionData} {localRegId : BitVec 32}
    (ha : B04MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3280 ≤ rb0.sp.toNat)
    (hrem : 1184 + m.mallocStackNeed + m.freeStackNeed + cliStoresSpqrOps.pollStack +
      synOpkProtocolOps.callStack ≤ rem)
    (hdvr_id : DirValidRead entries [] chIdOwn idKeyPairFileBytes)
    (hdvr_reg : DirValidRead entries [] chIdOwn regIdFileBytes)
    (hkp : pm.kyberPayload = some kp) (hterm : Kyber1024DecapsTerminates kpkSec)
    (hopk_id : pm.preKeyId = some opkId)
    (hv_opk : DirValidRead entries oneTimePreKeysDirBytes chOpk (decimalBytes opkId.toNat))
    (hopk : evalGetPreKey entries chOpk opkId = some opkRec)
    (hopk_kp : curveKeyPairDecode opkRec.preKey.publicKey opkRec.preKey.privateKey = .ok ourOpkKp)
    (hid_kp : evalGetIdentityKeyPair entries chIdOwn = some (ourIk, ourIdSk))
    (hbob : synOpkProtocolOps.bobEval ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kpkPub kpkSec
      kp.ciphertext (some ourOpkKp) (isSameAccountBool ourIk lName pm.identityKey rName) ourSpkKp =
      .ok bobSd0)
    (hreg : evalGetLocalRegId entries chIdOwn = some localRegId)
    (hpa : (cliStoresSpqrOps.keyPollPhys + mallocPhysCost 16) + cliStoresSpqrOps.keyPollPhys +
      (synOpkProtocolOps.callPhys + mallocPhysCost 16) +
      (cliStoresSpqrOps.pollPhys + synOpkProtocolOps.callPhys) ≤ pa)
    (hsa : (cliStoresSpqrOps.keyPollSlots + mallocSlotsCost 16) + cliStoresSpqrOps.keyPollSlots +
      (synOpkProtocolOps.callSlots + mallocSlotsCost 16) +
      (cliStoresSpqrOps.pollSlots + synOpkProtocolOps.callSlots) ≤ sa)
    (hsp3 : r870.sp = rb0.sp - 0xcd0#64) (hx0_3 : r870.x0 = opkFut)
    (hx1_3 : r870.x1 = pl.atomAddr getPreKeyFutVtAtom.id) (hx19_3 : r870.x19 = a.futPtr)
    (hx20_3 : r870.x20 = a.futPtr + 0x380#64) (hx23_3 : r870.x23 = a.futPtr + 0x4da#64)
    (hx24_3 : r870.x24 = (rb0.sp - 0xcd0#64) + 0x360#64) (hx25_3 : r870.x25 = a.pollSretPtr)
    (hx26_3 : r870.x26 = a.futPtr + 0x378#64) (hx28_3 : r870.x28 = a.cxPtr)
    (hx29_3 : r870.x29 = rb0.sp - 0x60#64) (hsimd3 : SimdV10To15Eq rb0 r870)
    (hcont : ∀ (pko20 : List (BitVec 8)) (r152c : MachineRegs) (pa7 sa7 : Nat),
      let bobSd : ProtoSessionData :=
        { bobSd0 with remoteRegistrationId := pm.registrationId, localRegistrationId := localRegId }
      MdpPko20Match (some (kp.preKeyId, pm.signedPreKeyId)) (some opkId) pko20 →
      r152c.sp = rb0.sp - 0xcd0#64 → r152c.x19 = a.futPtr → r152c.x24 = a.remoteAddrPtr →
      r152c.x25 = a.ctPtr + 0xc8#64 → r152c.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 r152c →
      pa - ((cliStoresSpqrOps.keyPollPhys + mallocPhysCost 16) + cliStoresSpqrOps.keyPollPhys +
        (synOpkProtocolOps.callPhys + mallocPhysCost 16) +
        (cliStoresSpqrOps.pollPhys + synOpkProtocolOps.callPhys)) ≤ pa7 →
      sa - ((cliStoresSpqrOps.keyPollSlots + mallocSlotsCost 16) + cliStoresSpqrOps.keyPollSlots +
        (synOpkProtocolOps.callSlots + mallocSlotsCost 16) +
        (cliStoresSpqrOps.pollSlots + synOpkProtocolOps.callSlots)) ≤ sa7 →
      let spF := rb0.sp - 0xcd0#64
      Reaches onExit (pl.atomAddr bug04MdpAtom.id + 0x152c#64)
        (ctx ∗ regsOwn r152c ∗ StackBelow spF rem ∗
          SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some bobSd) ∗
          ptsToUninit (a.futPtr + 0x250#64) 8 ∗
          ptsTo (a.futPtr + 0x258#64) .full pko20 ∗
          ptsToUninit (a.futPtr + 0x26c#64) 0x40 ∗
          ptsToU8 (a.futPtr + 0x2ac#64) .full 0#8 ∗
          ptsToUninit (a.futPtr + 0x2ad#64) 0x513 ∗
          ptsToUninit spF 0xc0 ∗
          ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
          ptsToUninit (spF + 0xc8#64) 8 ∗
          ptsToU64 (spF + 0xd0#64) .full a.pollSretPtr ∗
          ptsToUninit (spF + 0xd8#64) 0xb88 ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
          CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
          DirOwn m.Block a.identityStorePtr 1#64 0 .full chIdOwn ∗
          DirOwn m.Block a.preKeyStorePtr
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full chOpk ∗
          fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa7 sa7 ∗ Frame) post) :
    let spF := rb0.sp - 0xcd0#64
    Reaches onExit (pl.atomAddr bug04MdpAtom.id + 0x0870#64)
      (ctx ∗ regsOwn r870 ∗ StackBelow spF rem ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] none ∗
        ptsToUninit (a.futPtr + 0x250#64) 0x5c ∗
        ptsToU8 (a.futPtr + 0x2ac#64) .full 0#8 ∗
        ptsToUninit (a.futPtr + 0x2ad#64) 3 ∗
        B04PpiEnv pl a ∗
        KeyPairAt (a.futPtr + 0x380#64) .full ourSpkKp ∗
        KemKeyPairOwn m.Block (a.futPtr + 0x3c0#64) .full kpkPub kpkSec ∗
        ptsToU64 (a.futPtr + 0x470#64) .full (a.ctPtr + 0x90#64) ∗
        ptsToUninit (a.futPtr + 0x478#64) 0x61 ∗
        ptsToU8 (a.futPtr + 0x4d9#64) .full 1#8 ∗
        ptsToU8 (a.futPtr + 0x4da#64) .full 0#8 ∗
        ptsToUninit (a.futPtr + 0x4db#64) 5 ∗
        ptsToU64 (a.futPtr + 0x4e0#64) .full opkFut ∗
        ptsToU64 (a.futPtr + 0x4e8#64) .full (pl.atomAddr getPreKeyFutVtAtom.id) ∗
        ptsToUninit (a.futPtr + 0x4f0#64) 0x2d0 ∗
        BoxedFuture16IdOwn m.Block opkFut a.preKeyStorePtr opkId 0#8 ∗
        ptsToU64 spF .full 0#64 ∗
        ptsToUninit (spF + 8#64) 0x98 ∗
        ptsToU64 (spF + 0xa0#64) .full (a.futPtr + 0x4da#64) ∗
        ptsToUninit (spF + 0xa8#64) 0x10 ∗
        ptsToU64 (spF + 0xb8#64) .full (a.futPtr + 0x378#64) ∗
        ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
        ptsToU64 (spF + 0xc8#64) .full (a.futPtr + 0x380#64) ∗
        ptsToU64 (spF + 0xd0#64) .full a.pollSretPtr ∗
        ptsToUninit (spF + 0xd8#64) 0xb88 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
        CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
        DirOwn m.Block a.identityStorePtr 1#64 0 .full chIdOwn ∗
        DirOwn m.Block a.preKeyStorePtr
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full chOpk ∗
        fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa sa ∗ Frame) post := by
  have hrt : ctx ⊢ RuntimeLoadedCtx pl := sdeps.runtimeCtx
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (b04_stage2c_opk_ok m a pext sdeps
      (rb0 := rb0) (r870 := r870) (rem := rem) (pa := pa) (sa := sa)
      hplR hno_ven hmdp hrt hm hvt ha hsp0 hf_le
      (by omega) (by omega) (by omega) hv_opk hopk hopk_kp
      hsp3 hx0_3 hx1_3 hx19_3 hx20_3 hx23_3 hx24_3 hx25_3 hx26_3 hx28_3 hx29_3 hsimd3
      fun idKpFut r680 pa4 sa4 hsp4 hx0_4 hx1_4 hx19_4 hx23_4 hx24_4 hx25_4 hx26_4 hx28_4 hx29_4 hsimd4 hpa4 hsa4 => ?_)
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (b04_stage2d_id_ok m a sdeps
      (rb0 := rb0) (r680 := r680) (rem := rem) (pa := pa4) (sa := sa4)
      hplR hno_ven hmdp hrt hm ha hsp0 hf_le
      (by omega) (by omega) (by omega) hdvr_id hid_kp
      hsp4 hx0_4 hx1_4 hx19_4 hx23_4 hx24_4 hx25_4 hx26_4 hx28_4 hx29_4 hsimd4
      fun a0 a1 a2 a3 a4 a5 a6 a63 skHead7 wMid0 wMid1 wMid2 wMid3 wMid4 wMid5 w55
        rF6c pa5 sa5 hfold_ik hfold_sk hsp5 hx19_5 hx23_5 hx24_5 hx25_5 hx26_5 hx27_5 hx28_5 hx29_5 hsimd5 hpa5 hsa5 => ?_)
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (b04_stage2e_bob_ok m a pext sdeps
      (rb0 := rb0) (rF6c := rF6c) (rem := rem) (pa := pa5) (sa := sa5)
      hno_ven hmc_sym hmc_code hmdp hvt ha hsp0 hf_le
      (by omega) (by omega) (by omega) hkp hterm hbob hfold_ik hfold_sk
      hsp5 hx19_5 hx23_5 hx24_5 hx25_5 hx26_5 hx27_5 hx28_5 hx29_5 hsimd5
      fun localRegFut r89c pa6 sa6 hsp6 hx0_6 hx1_6 hx19_6 hx20_6 hx23_6 hx25_6 hx26_6 hx28_6 hx29_6 hsimd6 hpa6 hsa6 => ?_)
  have hacb : synOpkProtocolOps.archiveCurrBounded none := trivial
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (b04_stage2f_reg_promote_ok m a pext sdeps
      (rb0 := rb0) (r89c := r89c) (rem := rem) (pa := pa6) (sa := sa6)
      hplR hno_ven hmc_sym hmc_code hmdp hrt hm hdppi
      ha hsp0 hf_le (by omega) (by omega) (by omega) hdvr_reg hreg hkp hopk_id hacb
      hsp6 hx0_6 hx1_6 hx19_6 hx20_6 hx23_6 hx25_6 hx26_6 hx28_6 hx29_6 hsimd6
      fun pko20 r152c pa7 sa7 hpko_match hsp7 hx19_7 hx24_7 hx25_7 _ hx29_7 hsimd7 hpa7 hsa7 => ?_)
  refine reaches_forget_u64 (rb0.sp - 0xcd0#64) _ (by sep_frame; exact Entails.rfl) ?_
  sep_rw [uninit_merge (rb0.sp - 0xcd0#64) 8 0x98 0xa0,
    uninit_merge (rb0.sp - 0xcd0#64) 0xa0 0x20 0xc0]
  exact Reaches.mono_pre (by sep_perm)
    (hcont pko20 r152c pa7 sa7 hpko_match hsp7 hx19_7 hx24_7 hx25_7 hx29_7 hsimd7
      (by omega) (by omega))

set_option maxHeartbeats 600000 in
private theorem b04_mdp_front_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    {abortEnv Frame : SepProp} {post : BitVec 64 → SepProp}
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmc_sym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hmdp : ctx ⊢ CodeAtomLoaded bug04MdpAtom pl)
    (hdppi : ctx ⊢ CodeAtomLoaded bug04DropPpiAtom pl)
    (hdropSpe : ctx ⊢ CodeAtomLoaded bug04DropSpeAtom pl)
    (hdropSpeJt : ctx ⊢ RODataAtomLoaded bug04DropSpeJtAtom pl)
    (hcst20 : ctx ⊢ RODataAtomLoaded bug04Cst16Off20Atom pl)
    (hcst30 : ctx ⊢ RODataAtomLoaded bug04Cst16Off30Atom pl)
    (hlan89 : ctx ⊢ RODataAtomLoaded bug04Lanon89Atom pl)
    (hrtMod : RuntimeSatisfiesModule pl)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hm : ctx ⊢ m.Ctx)
    (pext : CliExtProtocol onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps abortEnv)
    (sdeps : CliExtStoresSpqr onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps cliStoresSpqrOps abortEnv)
    {rb0 : MachineRegs} {rem pa sa : Nat} {dqCt dqR dqL dqSpk dqFs : Dfrac}
    {entries : FsPath → Option FsEntry} {pm : PreKeySignalMessage}
    {innerAddrs : Option (List (BitVec 8))} {rName lName : List (BitVec 8)}
    {rDev lDev : BitVec 8} {chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges}
    {spkRec : SignedPreKeyRecordStructure} {ourSpkKp : KeyPair} {kp : KyberPayload}
    {kpkRec : SignedPreKeyRecordStructure} {kpkPub kpkSec : List (BitVec 8)}
    {opkId : BitVec 32} {opkRec : PreKeyRecord} {ourOpkKp : KeyPair}
    {ourIk : IdentityKey} {ourIdSk : PrivateKey} {bobSd0 : ProtoSessionData}
    {localRegId : BitVec 32}
    (ha : B04MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0)
    (hrx0 : rb0.x0 = a.pollSretPtr) (hrx1 : rb0.x1 = a.futPtr) (hrx2 : rb0.x2 = a.cxPtr)
    (hrem : 3280 + 1184 + m.mallocStackNeed + m.freeStackNeed + cliStoresSpqrOps.pollStack +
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
    (hver_ne3 : pm.messageVersion ≠ 3#8)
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
    (hopk_id : pm.preKeyId = some opkId)
    (hv_opk : DirValidRead entries oneTimePreKeysDirBytes chOpk (decimalBytes opkId.toNat))
    (hopk : evalGetPreKey entries chOpk opkId = some opkRec)
    (hopk_kp : curveKeyPairDecode opkRec.preKey.publicKey opkRec.preKey.privateKey = .ok ourOpkKp)
    (hid_kp : evalGetIdentityKeyPair entries chIdOwn = some (ourIk, ourIdSk))
    (hbob : synOpkProtocolOps.bobEval ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kpkPub kpkSec
      kp.ciphertext (some ourOpkKp) (isSameAccountBool ourIk lName pm.identityKey rName) ourSpkKp =
      .ok bobSd0)
    (hreg : evalGetLocalRegId entries chIdOwn = some localRegId)
    (hpa : (mallocPhysCost 24 + cliStoresSpqrOps.sessPollPhys + mallocPhysCost 32 +
      cliStoresSpqrOps.pollPhys + mallocPhysCost 33 + synOpkProtocolOps.callPhys) +
      (mallocPhysCost 16 + cliStoresSpqrOps.spkPollPhys + mallocPhysCost 16) +
      (cliStoresSpqrOps.kpkPollPhys + mallocPhysCost 1568 + mallocPhysCost 3168 +
        mallocPhysCost 21 + mallocPhysCost 16) +
      (cliStoresSpqrOps.keyPollPhys + mallocPhysCost 16) + cliStoresSpqrOps.keyPollPhys +
      (synOpkProtocolOps.callPhys + mallocPhysCost 16) +
      (cliStoresSpqrOps.pollPhys + synOpkProtocolOps.callPhys) ≤ pa)
    (hsa : (mallocSlotsCost 24 + cliStoresSpqrOps.sessPollSlots + mallocSlotsCost 32 +
      cliStoresSpqrOps.pollSlots + mallocSlotsCost 33 + synOpkProtocolOps.callSlots) +
      (mallocSlotsCost 16 + cliStoresSpqrOps.spkPollSlots + mallocSlotsCost 16) +
      (cliStoresSpqrOps.kpkPollSlots + mallocSlotsCost 1568 + mallocSlotsCost 3168 +
        mallocSlotsCost 21 + mallocSlotsCost 16) +
      (cliStoresSpqrOps.keyPollSlots + mallocSlotsCost 16) + cliStoresSpqrOps.keyPollSlots +
      (synOpkProtocolOps.callSlots + mallocSlotsCost 16) +
      (cliStoresSpqrOps.pollSlots + synOpkProtocolOps.callSlots) ≤ sa)
    (hcont : 3280 ≤ rb0.sp.toNat → ∀ (pko20 : List (BitVec 8)) (r152c : MachineRegs) (pa7 sa7 : Nat),
      let bobSd : ProtoSessionData :=
        { bobSd0 with remoteRegistrationId := pm.registrationId, localRegistrationId := localRegId }
      MdpPko20Match (some (kp.preKeyId, pm.signedPreKeyId)) (some opkId) pko20 →
      r152c.sp = rb0.sp - 0xcd0#64 → r152c.x19 = a.futPtr → r152c.x24 = a.remoteAddrPtr →
      r152c.x25 = a.ctPtr + 0xc8#64 → r152c.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 r152c →
      pa - ((mallocPhysCost 24 + cliStoresSpqrOps.sessPollPhys + mallocPhysCost 32 +
        cliStoresSpqrOps.pollPhys + mallocPhysCost 33 + synOpkProtocolOps.callPhys) +
        (mallocPhysCost 16 + cliStoresSpqrOps.spkPollPhys + mallocPhysCost 16) +
        (cliStoresSpqrOps.kpkPollPhys + mallocPhysCost 1568 + mallocPhysCost 3168 +
          mallocPhysCost 21 + mallocPhysCost 16) +
        (cliStoresSpqrOps.keyPollPhys + mallocPhysCost 16) + cliStoresSpqrOps.keyPollPhys +
        (synOpkProtocolOps.callPhys + mallocPhysCost 16) +
        (cliStoresSpqrOps.pollPhys + synOpkProtocolOps.callPhys)) ≤ pa7 →
      sa - ((mallocSlotsCost 24 + cliStoresSpqrOps.sessPollSlots + mallocSlotsCost 32 +
        cliStoresSpqrOps.pollSlots + mallocSlotsCost 33 + synOpkProtocolOps.callSlots) +
        (mallocSlotsCost 16 + cliStoresSpqrOps.spkPollSlots + mallocSlotsCost 16) +
        (cliStoresSpqrOps.kpkPollSlots + mallocSlotsCost 1568 + mallocSlotsCost 3168 +
          mallocSlotsCost 21 + mallocSlotsCost 16) +
        (cliStoresSpqrOps.keyPollSlots + mallocSlotsCost 16) + cliStoresSpqrOps.keyPollSlots +
        (synOpkProtocolOps.callSlots + mallocSlotsCost 16) +
        (cliStoresSpqrOps.pollSlots + synOpkProtocolOps.callSlots)) ≤ sa7 →
      let spF := rb0.sp - 0xcd0#64
      Reaches onExit (pl.atomAddr bug04MdpAtom.id + 0x152c#64)
        (ctx ∗ regsOwn r152c ∗ StackBelow spF (rem - 3280) ∗
          ptsToUninit a.futPtr 0x70 ∗
          MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
          SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some bobSd) ∗
          ptsToUninit (a.futPtr + 0x250#64) 8 ∗
          ptsTo (a.futPtr + 0x258#64) .full pko20 ∗
          ptsToUninit (a.futPtr + 0x26c#64) 0x40 ∗
          ptsToU8 (a.futPtr + 0x2ac#64) .full 0#8 ∗
          ptsToUninit (a.futPtr + 0x2ad#64) 0x513 ∗
          ptsToUninit spF 0xc0 ∗
          ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
          ptsToUninit (spF + 0xc8#64) 8 ∗
          ptsToU64 (spF + 0xd0#64) .full a.pollSretPtr ∗
          ptsToUninit (spF + 0xd8#64) 0xb88 ∗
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
          DirOwn m.Block a.preKeyStorePtr
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full chOpk ∗
          DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
          fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa7 sa7 ∗ Frame) post) :
    Reaches onExit (pl.atomAddr bug04MdpAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp rem ∗
        B04MdpFutureInitOwn pl a.futPtr a.ctPtr a.remoteAddrPtr a.localAddrPtr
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
        DirOwn m.Block a.preKeyStorePtr
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full chOpk ∗
        DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa sa ∗ Frame) post := by
  refine Reaches.mono_pre (by sep_perm)
    (b04_mdp_front1_ok m a
      (rb0 := rb0) (rem := rem) (pa := pa) (sa := sa)
      (dqCt := dqCt) (dqR := dqR) (dqSpk := dqSpk) (dqFs := dqFs) (innerAddrs := innerAddrs)
      (Frame := CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
        DirOwn m.Block a.identityStorePtr 1#64 0 .full chIdOwn ∗
        DirOwn m.Block a.preKeyStorePtr
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full chOpk ∗ Frame)
      hplR hno_ven hmc_sym hmc_code hmdp hdropSpe hdropSpeJt hcst20 hcst30 hlan89
      hrtMod hvt hlog hm pext sdeps
      ha hsp0 hrx0 hrx1 hrx2 (by omega) hrn hdvr_s hdvr_p hdvr_spk hb_spk
      hdeser_b hload_none hpeer_none hver_ne3 hprom_bnd hprom_false
      hspk hspk_kp hkp hv_ot hb_ot hv_lr hb_lr hkpk hkpk_kp hopk_id (by omega) (by omega)
      fun hf_le opkFut r870 pa3 sa3 hsp3 hx0_3 hx1_3 hx19_3 hx20_3 hx23_3 hx24_3 hx25_3 hx26_3 hx28_3 hx29_3
        hsimd3 hpa3 hsa3 => ?_)
  exact Reaches.mono_pre (by sep_perm)
    (b04_mdp_front2_ok m a
      (rb0 := rb0) (r870 := r870) (rem := rem - 3280) (pa := pa3) (sa := sa3)
      (opkFut := opkFut) (dqCt := dqCt) (dqR := dqR) (dqL := dqL) (dqFs := dqFs)
      (innerAddrs := innerAddrs) (rDev := rDev) (lDev := lDev)
      (Frame := ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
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
      ha hsp0 hf_le (by omega) hdvr_id hdvr_reg hkp hterm hopk_id hv_opk hopk hopk_kp
      hid_kp hbob hreg (by omega) (by omega)
      hsp3 hx0_3 hx1_3 hx19_3 hx20_3 hx23_3 hx24_3 hx25_3 hx26_3 hx28_3 hx29_3 hsimd3
      fun pko20 r152c pa7 sa7 hpko_match hsp7 hx19_7 hx24_7 hx25_7 hx29_7 hsimd7 hpa7 hsa7 =>
        Reaches.mono_pre (by sep_perm)
          (hcont hf_le pko20 r152c pa7 sa7 hpko_match hsp7 hx19_7 hx24_7 hx25_7 hx29_7 hsimd7
            (by omega) (by omega)))

set_option maxHeartbeats 800000 in
private theorem b04_mdp_back_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    {abortEnv Frame Out : SepProp}
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmc_sym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hmdp : ctx ⊢ CodeAtomLoaded bug04MdpAtom pl)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hm : ctx ⊢ m.Ctx)
    (pext : CliExtProtocol onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps abortEnv)
    (sdeps : CliExtStoresSpqr onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps cliStoresSpqrOps abortEnv)
    (hpool : SynOpkPool onExit pl ctx m bug04ChainCloneId)
    (htry_dec : ∀ sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
      sd sm smAddrs msgType sessType sN sD rN rD tape pa sa,
      AbiCallOk onExit (pl.atomAddr bug04TryDecryptId) ctx
        (tryDecryptWithStateSpec m realCrypto.F realPqxdhPrims.K synOpkProtocolOps abortEnv
          sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
          sd sm smAddrs msgType sessType sN sD rN rD tape pa sa))
    (hdrop_ss : ∀ ptr sd pa sa,
      AbiCallOk onExit (pl.atomAddr bug04DropSsId) ctx
        (dropGlueSessionStructureSpec m.Heap m.Block ptr sd pa sa m.freeStackNeed))
    {rb0 r152c : MachineRegs} {rem pa sa : Nat} {nextPtr : BitVec 64}
    {dqCt dqR dqL dqFs dqTape : Dfrac} {entries : FsPath → Option FsEntry}
    {pm : PreKeySignalMessage} {kp : KyberPayload} {opkId : BitVec 32}
    {innerAddrs : Option (List (BitVec 8))} {rName lName : List (BitVec 8)}
    {rDev lDev : BitVec 8} {chIdPeers chKpkOt chKpkLr chSess chKpkOt' chKpkLr' : DirChanges}
    {tape : List (BitVec 8)} {bobSd sd'' : ProtoSessionData} {pko20 pt serBs : List (BitVec 8)}
    (ha : B04MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3280 ≤ rb0.sp.toNat)
    (hrem : 256 + tryDecryptStackNeed m synOpkProtocolOps + synOpkProtocolOps.callStack +
      cliStoresSpqrOps.pollStack + m.mallocStackNeed + m.freeStackNeed ≤ rem)
    (hrn : rName.length ≤ 8180) (hch_peers : chIdPeers.length ≤ 64)
    (hch_ot : chKpkOt.length ≤ 64) (hch_lr : chKpkLr.length ≤ 64) (hch_sess : chSess.length ≤ 64)
    (hinner_addrs : innerAddrs = pm.message.addresses)
    (hpko_match : MdpPko20Match (some (kp.preKeyId, pm.signedPreKeyId)) (some opkId) pko20)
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
    (hsp7 : r152c.sp = rb0.sp - 0xcd0#64) (hx19_7 : r152c.x19 = a.futPtr)
    (hx24_7 : r152c.x24 = a.remoteAddrPtr) (hx25_7 : r152c.x25 = a.ctPtr + 0xc8#64)
    (hx29_7 : r152c.x29 = rb0.sp - 0x60#64) (hsimd7 : SimdV10To15Eq rb0 r152c)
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
        ptsToUninit a.futPtr 0x2ac ∗ ptsToU8 (a.futPtr + 0x2ac#64) .full 1#8 ∗
        ptsToUninit (a.futPtr + 0x2ad#64) 0x513 ∗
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
    let spF := rb0.sp - 0xcd0#64
    Reaches onExit (pl.atomAddr bug04MdpAtom.id + 0x152c#64)
      (ctx ∗ regsOwn r152c ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
        ptsToUninit a.futPtr 0x70 ∗
        MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some bobSd) ∗
        ptsToUninit (a.futPtr + 0x250#64) 8 ∗
        ptsTo (a.futPtr + 0x258#64) .full pko20 ∗
        ptsToUninit (a.futPtr + 0x26c#64) 0x40 ∗
        ptsToU8 (a.futPtr + 0x2ac#64) .full 0#8 ∗
        ptsToUninit (a.futPtr + 0x2ad#64) 0x513 ∗
        ptsToUninit spF 0xc0 ∗
        ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
        ptsToUninit (spF + 0xc8#64) 8 ∗
        ptsToU64 (spF + 0xd0#64) .full a.pollSretPtr ∗
        ptsToUninit (spF + 0xd8#64) 0xb88 ∗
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
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 3280) ∗ Out) := by
  have hrt : ctx ⊢ RuntimeLoadedCtx pl := sdeps.runtimeCtx
  -- Stage 3a (`+0x152c -> +0x1adc`)
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (b04_stage3a_clone_ok m a
      (rb0 := rb0) (r152c := r152c) (rem := rem) (pa := pa) (sa := sa)
      hplR hno_ven hmc_sym hmc_code hmdp hrt hpool ha hsp0 hf_le
      (by omega) hpko_match.1 hshape hready.1 hver_eq (by omega) (by omega)
      hsp7 hx19_7 hx24_7 hx25_7 hx29_7 hsimd7
      fun r1adc pa8 sa8 hsp8 hx19_8 hsimd8 hpa8 hsa8 => ?_)
  -- Stage 3b (`+0x1adc -> +0x3354`)
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (b04_stage3b_try_and_set_ok m a pext hmdp hno_ven hlog hmc_sym hmc_code htry_dec
      (rb0 := rb0) (r1adc := r1adc) (rem := rem) (pa := pa8) (sa := sa8)
      ha hsp0 hf_le (by omega) hinner_addrs hready.2.2.2.2.1 htry_ok (by omega) (by omega)
      hsp8 hx19_8 hsimd8
      fun r3354 pa9 sa9 np' tp' hsp9 hx19_9 hx23_9 hx24_9 hx25_9 hx26_9 hx28_9 hsimd9 hpa9 hsa9 => ?_)
  -- Stage 4a (`+0x3354 -> +0x02b8`)
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (b04_stage4a_save_id_mark_kpk_ok m a sdeps
      (rb0 := rb0) (r3354 := r3354) (rem := rem) (pa := pa9) (sa := sa9)
      hplR hno_ven hmdp hrt hm hvt
      ha hsp0 hf_le (by omega) hrn hch_peers hch_ot hch_lr hdvr_p hpeer_none
      hv_ot hv_lr_bk hmark_ok hpko_match (by omega) (by omega)
      hsp9 hx19_9 hx23_9 hx24_9 hx25_9 hx26_9 hx28_9 hsimd9
      fun r02b8 futK vecBs24 tail40K paK saK hspK hx19_K hx23_K hx24_K hx25_K hx26_K hx28_K
        hsimdK hfutK_nz hfutK_32 hvec24 ht40K hpaK hsaK => ?_)
  -- Stage 4b (`+0x02b8 -> ret`)
  exact Reaches.mono_pre (by sep_perm)
    (b04_stage4b_store_and_ret_ok m a sdeps hplR hno_ven hmdp hrt hm hvt hdrop_ss
      (rb0 := rb0) (r02b8 := r02b8) (rem := rem)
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
      hspK hx19_K hx23_K hx24_K hx25_K hx26_K hx28_K hsimdK
      fun paFin saFin hpaFin hsaFin =>
        Entails.trans (by sep_perm) (hout paFin saFin np' tp' (by omega) (by omega)))

set_option maxHeartbeats 600000 in
/-- Full closure contract for `bug04MdpAtom` (`Synthetic/Bug04`), composing `b04_mdp_front_ok`
(Stages 1 + 2a..2f) and `b04_mdp_back_ok` (Stages 3a + 3b + 4a + 4b). -/
theorem bug04_mdp_closure_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (abortEnv : SepProp)
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmc_sym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hmdp : ctx ⊢ CodeAtomLoaded bug04MdpAtom pl)
    (hdppi : ctx ⊢ CodeAtomLoaded bug04DropPpiAtom pl)
    (hdropSpe : ctx ⊢ CodeAtomLoaded bug04DropSpeAtom pl)
    (hdropSpeJt : ctx ⊢ RODataAtomLoaded bug04DropSpeJtAtom pl)
    (hcst20 : ctx ⊢ RODataAtomLoaded bug04Cst16Off20Atom pl)
    (hcst30 : ctx ⊢ RODataAtomLoaded bug04Cst16Off30Atom pl)
    (hlan89 : ctx ⊢ RODataAtomLoaded bug04Lanon89Atom pl)
    (hrtMod : RuntimeSatisfiesModule pl)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hm : ctx ⊢ m.Ctx)
    (pext : CliExtProtocol onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps abortEnv)
    (sdeps : CliExtStoresSpqr onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps cliStoresSpqrOps abortEnv)
    (hpool : SynOpkPool onExit pl ctx m bug04ChainCloneId)
    (htry_dec : ∀ sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
      sd sm smAddrs msgType sessType sN sD rN rD tape pa sa,
      AbiCallOk onExit (pl.atomAddr bug04TryDecryptId) ctx
        (tryDecryptWithStateSpec m realCrypto.F realPqxdhPrims.K synOpkProtocolOps abortEnv
          sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
          sd sm smAddrs msgType sessType sN sD rN rD tape pa sa))
    (hdrop_ss : ∀ ptr sd pa sa,
      AbiCallOk onExit (pl.atomAddr bug04DropSsId) ctx
        (dropGlueSessionStructureSpec m.Heap m.Block ptr sd pa sa m.freeStackNeed))
    (pollSretPtr futPtr cxPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr
      csprngPtr wakerVt nextPtr : BitVec 64)
    (dqCt dqR dqL dqSpk dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr bug04MdpAtom.id) ctx
      (b04MdpClosureSpecFor m synOpkProtocolOps cliStoresSpqrOps bug04Hops abortEnv
        pollSretPtr futPtr cxPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr
        csprngPtr wakerVt nextPtr dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs
        rName rDev lName lDev chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape
        physAvail slotsAvail) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [b04MdpClosureSpecFor]
  refine reaches_pure_4th fun ⟨hrx0, hrx1, hrx2, ha, hinner_addrs, _, hdom, hpa_avail, hsa_avail⟩ => ?_
  let a : MdpArgs :=
    { pollSretPtr, futPtr, cxPtr, ctPtr, remoteAddrPtr := remotePtr, localAddrPtr := localPtr,
      sessionStorePtr := sessPtr, identityStorePtr := idPtr, preKeyStorePtr := opkPtr,
      signedPreKeyStorePtr := spkPtr, kyberPreKeyStorePtr := kpkPtr, csprngPtr, wakerVt }
  change B04MdpArgsValid a at ha
  change bug04DecPrekeyDom entries pm rName rDev lName lDev
    chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape at hdom
  rcases hdom with ⟨hrn, _, _, _, _, _, _, _, _, _, hct_le_ser, hver4,
    hdvr_s, hdvr_p, hdvr_id, hdvr_reg, hdvr_spk, hb_spk,
    hch_peers, hch_ot, hch_lr, _, hch_sess,
    hload_none, hpeer_none, hprom_bnd, hprom_false,
    spkRec, ourSpkKp, kp, kpkRec, kpkPub, kpkSec, opkId, opkRec, ourOpkKp,
    ourIk, ourIdSk, bobSd0, localRegId, pt, sd'', chKpkOt', chKpkLr', serBs,
    hspk, hspk_kp, hkp, _, _, hv_ot, hb_ot, hv_lr, hb_lr, hv_lr_bk,
    hkpk, hkpk_kp, hterm, hopk_id, hv_opk, hopk, hopk_kp_opt, hid_kp,
    hbob, hreg, hver_eq, hready, hshape, htry_ok, hmark_ok, hser_bnd, hser_ok⟩
  have hopk_kp : curveKeyPairDecode opkRec.preKey.publicKey opkRec.preKey.privateKey = .ok ourOpkKp := by
    cases h : curveKeyPairDecode opkRec.preKey.publicKey opkRec.preKey.privateKey with
    | error e => rw [h] at hopk_kp_opt; simp [Except.toOption] at hopk_kp_opt
    | ok v => rw [h] at hopk_kp_opt; simp [Except.toOption] at hopk_kp_opt; rw [hopk_kp_opt]
  have hver_ne3 : pm.messageVersion ≠ 3#8 := by rw [hver4]; decide
  have hev_ok : bug04Hops.decPrekeyEval entries pm rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape =
      .ok (pt, chIdOwn, dirUpsert chIdPeers rName pm.identityKey.publicKey.serialize,
        chKpkOt', chKpkLr', chOpk, dirUpsert chSess (addressTextBytes rName rDev) serBs) :=
    b04_eval_eq hver4 hpeer_none hprom_false hspk hspk_kp hkp hkpk hkpk_kp
      hopk_id hopk hopk_kp_opt hid_kp hbob hreg htry_ok hmark_ok hser_ok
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
    (cliStoresSpqrOps.keyPollPhys + mallocPhysCost 16) + cliStoresSpqrOps.keyPollPhys +
    (synOpkProtocolOps.callPhys + mallocPhysCost 16) +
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
    (cliStoresSpqrOps.keyPollSlots + mallocSlotsCost 16) + cliStoresSpqrOps.keyPollSlots +
    (synOpkProtocolOps.callSlots + mallocSlotsCost 16) +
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
    obtain ⟨hm16, hm21, hm24, hm32, hm33⟩ := b04_small_malloc_phys
    have hm1568 := mallocPhysCost_le_linear 1568
    have hm3168 := mallocPhysCost_le_linear 3168
    have htd := tryDecryptPhysCost_le_linear synOpkProtocolOps pm.message.ciphertext.length
    have hpool_p : SMALL_POOL_ENTRY_PHYS = 295168 := rfl
    have hcl_p : amortizedSessionClonePhysCost bobSd ≤ 33554432 := hready.2.2.1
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
    have htd := tryDecryptSlotsCost_le_const synOpkProtocolOps pm.message.ciphertext.length
    have hpool_s : SMALL_POOL_ENTRY_SLOTS = 112 := rfl
    have hcl_s : amortizedSessionCloneSlotsCost bobSd ≤ 16384 := hready.2.2.2.1
    omega
  dsimp only [bobSd, cFrontP, cBackP] at hphys_tot
  dsimp only [bobSd, cFrontS, cBackS] at hslots_tot
  let rem0 := messageDecryptPrekeyClosureStack m synOpkProtocolOps cliStoresSpqrOps
  have hrem_st : 3280 + (1184 + tryDecryptStackNeed m synOpkProtocolOps +
      synOpkProtocolOps.callStack + cliStoresSpqrOps.pollStack +
      m.mallocStackNeed + m.freeStackNeed) ≤ rem0 := by
    dsimp only [rem0, messageDecryptPrekeyClosureStack]; omega
  dsimp only [MdpEnvOwn]
  refine Reaches.mono_pre (by dsimp only [a]; sep_perm)
    (b04_mdp_front_ok m a
      (rb0 := rb0) (rem := rem0) (pa := physAvail) (sa := slotsAvail)
      (dqCt := dqCt) (dqR := dqR) (dqL := dqL) (dqSpk := dqSpk) (dqFs := dqFs)
      (innerAddrs := innerAddrs) (lDev := lDev)
      (Frame := ptsToUninit pollSretPtr 48 ∗ MdpWakerCtxOwn cxPtr wakerVt ∗
        CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl)
      hplR hno_ven hmc_sym hmc_code hmdp hdppi hdropSpe hdropSpeJt hcst20 hcst30 hlan89
      hrtMod hvt hlog hm pext sdeps
      ha hsp0 hrx0 hrx1 hrx2 (by omega) hrn hdvr_s hdvr_p hdvr_id hdvr_reg hdvr_spk hb_spk
      hdeser_b hload_none hpeer_none hver_ne3 hprom_bnd hprom_false
      hspk hspk_kp hkp hv_ot hb_ot hv_lr hb_lr hkpk hkpk_kp hterm
      hopk_id hv_opk hopk hopk_kp hid_kp hbob hreg (by omega) (by omega)
      fun hf_le pko20 r152c pa7 sa7 hpko_match hsp7 hx19_7 hx24_7 hx25_7 hx29_7 hsimd7 hpa7 hsa7 => ?_)
  refine Reaches.mono_post
    (fun pc' => sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    (Reaches.mono_pre (by dsimp only [a]; sep_perm)
      (b04_mdp_back_ok m a
        (rb0 := rb0) (r152c := r152c) (rem := rem0 - 3280) (pa := pa7) (sa := sa7)
        (nextPtr := nextPtr) (dqCt := dqCt) (dqR := dqR) (dqL := dqL)
        (dqFs := dqFs) (dqTape := dqTape) (innerAddrs := innerAddrs)
        (rDev := rDev) (lDev := lDev)
        (Frame := MdpWakerCtxOwn cxPtr wakerVt ∗
          DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
          DirOwn m.Block spkPtr
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗
          DirOwn m.Block opkPtr
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full chOpk)
        (Out := ∃ₛ (paFin saFin : Nat) (np'' : BitVec 64) (tp'' : List (BitVec 8)),
          ⌜physAvail - handshakeDecPrekeyPhys synOpkProtocolOps cliStoresSpqrOps pm.serialized.length ≤ paFin ∧
            slotsAvail - handshakeDecPrekeySlots synOpkProtocolOps cliStoresSpqrOps pm.serialized.length ≤ saFin⌝ ∗
          PollReadyVecResultOwn m.Block pollSretPtr (some pt) ∗
          ptsToUninit futPtr 0x2ac ∗ ptsToU8 (futPtr + 0x2ac#64) .full 1#8 ∗
          ptsToUninit (futPtr + 0x2ad#64) 0x513 ∗
          MdpWakerCtxOwn cxPtr wakerVt ∗
          MdpEnvOwn m ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr np''
            dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs rName rDev lName lDev
            chIdOwn (dirUpsert chIdPeers rName pm.identityKey.publicKey.serialize) chSpk
            chKpkOt' chKpkLr' chOpk (dirUpsert chSess (addressTextBytes rName rDev) serBs)
            tp'' paFin saFin)
        hplR hno_ven hmc_sym hmc_code hmdp hvt hlog hm pext sdeps hpool htry_dec hdrop_ss
        ha hsp0 hf_le (by omega) hrn hch_peers hch_ot hch_lr hch_sess hinner_addrs
        hpko_match hshape hready hver_eq htry_ok hdvr_p hpeer_none hv_ot hv_lr_bk
        hmark_ok hser_bnd hser_ok (by omega) (by omega)
        hsp7 hx19_7 hx24_7 hx25_7 hx29_7 hsimd7
        fun paFin saFin np' tp' hpaFin hsaFin => ?_))
  · rw [show rem0 - 3280 + 3280 = rem0 by omega]; exact Entails.rfl
  · refine Entails.trans ?_ (sepExists_intro _ paFin)
    refine Entails.trans ?_ (sepExists_intro _ saFin)
    refine Entails.trans ?_ (sepExists_intro _ np')
    refine Entails.trans ?_ (sepExists_intro _ tp')
    refine pure_sepConj_intro_left ⟨by omega, by omega⟩ ?_
    dsimp only [MdpEnvOwn, a]; sep_perm

/-- Outer `libsignal_cli_handshake::decrypt_prekey` contract (`bug04OuterAtom`, 536 B) for
`Synthetic/Bug04`, matching `handshakeDecryptPrekeySpec m bug04Hops ...` with zero
`CliHrmLoadedCtx` / `CliHrmPlacement` dependency. -/
theorem bug04_decrypt_prekey_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (abortEnv : SepProp)
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hdec_sym : pl.symAddr handshakeDecryptPrekeySym = pl.atomAddr bug04OuterAtom.id)
    (hmc_sym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (houter : ctx ⊢ CodeAtomLoaded bug04OuterAtom pl)
    (hmdp : ctx ⊢ CodeAtomLoaded bug04MdpAtom pl)
    (hdppi : ctx ⊢ CodeAtomLoaded bug04DropPpiAtom pl)
    (hdropSpe : ctx ⊢ CodeAtomLoaded bug04DropSpeAtom pl)
    (hdropSpeJt : ctx ⊢ RODataAtomLoaded bug04DropSpeJtAtom pl)
    (hcst20 : ctx ⊢ RODataAtomLoaded bug04Cst16Off20Atom pl)
    (hcst30 : ctx ⊢ RODataAtomLoaded bug04Cst16Off30Atom pl)
    (hlan89 : ctx ⊢ RODataAtomLoaded bug04Lanon89Atom pl)
    (hrtMod : RuntimeSatisfiesModule pl)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hm : ctx ⊢ m.Ctx)
    (pext : CliExtProtocol onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps abortEnv)
    (sdeps : CliExtStoresSpqr onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps cliStoresSpqrOps abortEnv)
    (hpool : SynOpkPool onExit pl ctx m bug04ChainCloneId)
    (htry_dec : ∀ sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
      sd sm smAddrs msgType sessType sN sD rN rD tape pa sa,
      AbiCallOk onExit (pl.atomAddr bug04TryDecryptId) ctx
        (tryDecryptWithStateSpec m realCrypto.F realPqxdhPrims.K synOpkProtocolOps abortEnv
          sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
          sd sm smAddrs msgType sessType sN sD rN rD tape pa sa))
    (hdrop_ss : ∀ ptr sd pa sa,
      AbiCallOk onExit (pl.atomAddr bug04DropSsId) ctx
        (dropGlueSessionStructureSpec m.Heap m.Block ptr sd pa sa m.freeStackNeed))
    (hstack : handshakeDecPrekeyStack m synOpkProtocolOps cliStoresSpqrOps ≤ bug04Hops.hrmStack)
    (sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr : BitVec 64)
    (dqCt dqR dqL dqSpk dqFs dqTape dqSp : Dfrac)
    (entries : FsPath → Option FsEntry) (pm : PreKeySignalMessage)
    (innerAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr handshakeDecryptPrekeySym) ctx
      (handshakeDecryptPrekeySpec m bug04Hops abortEnv
        sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr
        dqCt dqR dqL dqSpk dqFs dqTape dqSp entries pm innerAddrs rName rDev lName lDev
        chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail) :=
  b04_outer_decrypt_prekey_536_ok m synOpkProtocolOps cliStoresSpqrOps bug04Hops abortEnv
    sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr
    dqCt dqR dqL dqSpk dqFs dqTape dqSp entries pm innerAddrs rName rDev lName lDev
    chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail
    hdec_sym houter hno_ven
    (fun pollSretPtr futPtr cxPtr csprngPtr =>
      bug04_mdp_closure_ok m abortEnv hplR hno_ven hmc_sym hmc_code hmdp hdppi
        hdropSpe hdropSpeJt hcst20 hcst30 hlan89 hrtMod hvt hlog hm pext sdeps hpool
        htry_dec hdrop_ss pollSretPtr futPtr cxPtr ctPtr remotePtr localPtr sessPtr idPtr
        opkPtr spkPtr kpkPtr csprngPtr (pl.atomAddr bug04WakerVtId) nextPtr
        dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs rName rDev lName lDev
        chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail)
    (by dsimp only [bug04Hops, BugInjection.Proofs.Computational.SynOpk.Ops.mkSynOpkHops,
          LibsignalBinary.Proofs.Cli.MainBridge8.defaultHrmModelOps,
          LibsignalBinary.Proofs.Cli.MainBridge8.concreteHrmModelOps]
        exact Nat.le_max_left _ _)
    (by dsimp only [bug04Hops, BugInjection.Proofs.Computational.SynOpk.Ops.mkSynOpkHops,
          LibsignalBinary.Proofs.Cli.MainBridge8.defaultHrmModelOps,
          LibsignalBinary.Proofs.Cli.MainBridge8.concreteHrmModelOps]
        exact Nat.le_max_left _ _)
    hstack

end BugInjection.Proofs.Computational.SynOpk.Bug04DecryptPrekey
