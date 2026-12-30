/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.HandshakeInitiate2b3 -- proof-setup: allow-public-import
import ProofLib.Arm64.IPM
import ProofLib.Arm64.V5.Arm64Bridge
import LibsignalBinary.Proofs.Protocol.Placement
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol2
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Common.IpmBalance

/-!
# `libsignal_cli_handshake::initiate` Stage 2b4 (`b154..b223`) (`Cli.HandshakeInitiate2b4`)

Proves the final stage (`b154..b223` → `retPost []`) of `libsignal_cli_handshake::initiate`:
- `SessionState::new` → `with_receiver_chain` → `with_sender_chain` → `set_kyber_ciphertext`,
  `344`-byte `SessionStructureOwn` relocation to `ab 0 + 1120`, `log!` skip (`b154..b156 → b160`);
- `set_unacknowledged_pre_key_message`, `set_unacknowledged_kyber_pre_key_id`,
  and `get_local_registration_id` poll (`b160`, `b180..b184 → b185` or `b215`);
- registration-ID stores and `save_identity` poll (`b185`, `b196..b200 → b201` or `b215`);
- `SessionRecord::promote_state`, `store_session` poll, and error (`b215..b216 → b152`) /
  success (`b209..b223 → b36 → b37`) epilogues,
in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeInitiate2b4

open Arm64
open scoped LibsignalBinary.Proofs.Common.IpmBalance
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (
  Qp Dfrac SepProp SepPersistent Entails emp sepConj sepImp sepExists sepForall pure
  AbiSpec AbiCallOk
  ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  sepConj_assoc sepConj_comm sepConj_emp emp_sepConj
  sepConj_mono sepConj_mono_left sepConj_mono_right
  pure_sepConj_elim_left pure_sepConj_intro_left
  sepExists_elim sepExists_intro sepExists_mono sepExists_sepConj_left
  sepImp_intro sepImp_mp
  ptsTo_append ptsTo_nil ptsTo_halve ptsTo_agree ptsToUninit_add extract_pers
  fsTreeOwn
)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.IPM (ptsTo_reclaim_len)
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Arm64.V5
open GeneratedLean.VDec.CliV5HsInitiateDecomp (cliHsInitiate_hints cliHsInitiate_l1)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost MAX_MALLOC_REQ)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoGames.LibsignalSession (ShaCompress PublicKey PrivateKey KeyPair IdentityKey ChainKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Generated.Cli (cst8Atom lanon_003f00a79e91920624d59726495b7b90_51Atom)
open LibsignalBinary.Proofs.Protocol.Placement (maxLogLevelFilterSym)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord resultOkNeg2Word RustVecU8Own RustVecVecU8Own RustVecU8SliceOwn
  PublicKeyAt PrivateKeyAt KeyPairAt IdentityKeyAt IdentityKeyPairAt ChainKeyAt
  ProtoSessionData ProtoChainData ProtoPendingPreKeyData ProtoPendingKyberData
  SessionStructureOwn OptSessionStructureOwn SessionRecordRawOwn SignalProtocolErrorAnyOwn
)
open LibsignalBinary.Proofs.Protocol.DropGlue (dropGlueSessionStructureSpec)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  addressTextBytes CliAddressRef CliAddressOwn OptPreKeyIdAt OptPublicKeyAt PreKeyBundleData
  PreKeyBundleOwn PollReadyUnitResultOwn DirOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (BoxSliceRegsOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol2 (
  protoSessionNew sessionStateNewSpec sessionStateWithReceiverChainSpec
  sessionStateWithSenderChainSpec sessionStateSetUnackPreKeyMsgSpec
  setUnackKyberPreKeyIdSpec setKyberCiphertextSpec sessionRecordPromoteStateSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  BoxedFuture16SelfOwn BoxedFuture32Ptr3Own
  sessionStoreVtAtom identityStoreVtAtom
  getLocalRegistrationIdFutVtAtom getLocalRegistrationIdPollAtom
  saveIdentityFutVtAtom saveIdentityPollAtom
  storeSessionFutVtAtom storeSessionPollAtom
  cliDropGlueGetIdentityClosureAtom
  DynFutureVtableLoaded noopRetSpec dirUpsert DirValidRead regIdFileBytes identitiesDirBytes
  evalGetLocalRegId evalPeerIdentity PollReadyU32ResultOwn PollReadyBoolResultOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (
  boxed16SelfTraitSpec boxed24AddrTraitSpec boxed32Ptr3TraitSpec
  getLocalRegistrationIdSpec getLocalRegistrationIdPollSpec
  saveIdentitySpec saveIdentityPollSpec storeSessionSpec storeSessionPollSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps CliExtStoresSpqr)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (
  pure_eq_emp ptsToU64_pair_eq ofNat64_eq_zero_iff reloc_vecU8 reloc_sessionStructure
)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (
  split_ptsTo_word64 split_ptsTo_word128 relocHead_sessionStructure relocHead_speAny
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate0 (
  CliHandshakeInitLoadedCtx initBuildSessionState
  mallocPhysCost_le_of_le_1600 mallocSlotsCost_le_32
  InitiateLocals InitiateWakerSlots mul24_bv_eq ss_cap_ne_neg1
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate1 (
  HsHab HsEnv hsEnvCtx hsMcs hsSymAddr hsWpBlock hsWpOps hsRegsOfGprs hsRegsOfSret hs_envs_rhs
  hs_wp_abi_0 hs_wp_abi_1 hs_wp_abi_2 hs_wp_abi_sret
  hs_wp_ind_0 hs_wp_ind_1 hs_wp_ind_2 hs_wp_ind_sret ctx_to_spatial
  ab_add ab0_bound ab0_ne_zero ab0_mod8 u_split u_split_ab u_merge u_merge_ab
  u_reclaim1 u_reclaim4 u_reclaim8 u_reclaim16 u_reclaim_enc
  hs_wpBlock_elimBupd_of_pures_load cliAddressOwn_as_ref reclaim_alloca_from_stage1
  neg1_add1_ne_zero_iff neg2_add2_ne_zero_iff neg3_add3_ne_zero_iff
  split_ptsTo_40_5x64 split_ptsTo_48_6x64 pack_leBytes64_5
  sepForall1_elim sepForall2_elim
  hs_blk36_epilogue hs_blk152_drop_kpk
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate2b (
  OptPublicKeyUninitAt InitiateParams75c vt_slot_get_local_reg vt_slot_save_identity vt_slot_store_session
  reclaim_boxed16Self reclaim_boxed32Ptr3 reclaim_optPreKeyId reclaim_optPublicKeyUninit
  reclaim_pubKey reclaim_keyPair reclaim_identityKeyPair
)

/-! ## 1. Public Budgets, State Predicates, & Pure Helpers -/

/-- Physical-page budget consumed by Stage 2b4 (`b154..b223`). -/
@[expose] def stage2b4Phys (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) : Nat :=
  420000 + 5 * pops.callPhys + sops.sessPollPhys + 2 * sops.pollPhys

/-- Allocator-slot budget consumed by Stage 2b4 (`b154..b223`). -/
@[expose] def stage2b4Slots (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) : Nat :=
  96 + 5 * pops.callSlots + sops.sessPollSlots + 2 * sops.pollSlots

/-- Prefix of `InitiateParams75c` covering `spF + 664 .. spF + 1120` (`456` B) plus `kpkClonePtr`,
leaving `spF + 1120 .. spF + 1496` (`376` B) carved for `SessionStructureOwn` and poll slots. -/
@[expose] def InitiateParams45a {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (spF kpkClonePtr : BitVec 64) (ourIk : IdentityKey)
    (ourIdSk : PrivateKey) (baseKp : KeyPair) (bundle : PreKeyBundleData) (selfSession : Bool) : SepProp :=
  ⌜kpkClonePtr ≠ 0#64 ∧ kpkClonePtr.toNat + 1568 ≤ 2 ^ 64⌝ ∗
  KeyPairAt (spF + 0x298#64) .full baseKp ∗ ptsToUninit (spF + 0x2d8#64) 0x28 ∗
  OptPreKeyIdAt (spF + 0x300#64) .full bundle.preKeyId ∗ ptsToUninit (spF + 0x308#64) 0x40 ∗
  IdentityKeyPairAt (spF + 0x348#64) .full ourIk ourIdSk ∗ KeyPairAt (spF + 0x388#64) .full baseKp ∗
  IdentityKeyAt (spF + 0x3c8#64) .full bundle.identityKey ∗ PublicKeyAt (spF + 0x3e8#64) .full bundle.signedPreKeyPublic ∗
  PublicKeyAt (spF + 0x408#64) .full bundle.signedPreKeyPublic ∗ ptsToU64 (spF + 0x428#64) .full kpkClonePtr ∗
  ptsToU64 (spF + 0x430#64) .full 1568#64 ∗ OptPublicKeyUninitAt (spF + 0x438#64) bundle.preKeyPublic ∗
  ptsToU8 (spF + 0x459#64) .full (if selfSession then 1#8 else 0#8) ∗ ptsToUninit (spF + 0x45a#64) 6 ∗
  ptsTo kpkClonePtr .full bundle.kyberPreKeyPublicRaw ∗ m.Block kpkClonePtr 1568

/-- `ProtoSessionData` held at `ab 0 + 1120` right before storing registration IDs. -/
@[expose] def initPreRegSessionState (ourIk : IdentityKey) (bundle : PreKeyBundleData)
    (basePub : PublicKey) (sendKp : KeyPair) (sendRk : List (BitVec 8))
    (recvCk sendCk : ChainKey) (pqState kyberCtRaw : List (BitVec 8)) : ProtoSessionData :=
  { initBuildSessionState ourIk bundle basePub sendKp sendRk recvCk sendCk pqState kyberCtRaw 0#32 with
    remoteRegistrationId := 0#32 }

private abbrev initSd3 (ourIk : IdentityKey) (bundle : PreKeyBundleData) (basePub : PublicKey)
    (sendKp : KeyPair) (sendRk : List (BitVec 8)) (ck sendCk : ChainKey) (pqState ctBs : List (BitVec 8)) : ProtoSessionData :=
  { localIdentityPublic := ourIk.serialize, remoteIdentityPublic := bundle.identityKey.serialize
    rootKey := sendRk, aliceBaseKey := basePub.serialize, pqRatchetState := pqState
    receiverChains := [{ senderRatchetKey := bundle.signedPreKeyPublic.serialize, senderRatchetKeyPrivate := [],
                         messageKeys := [], chainKey := some (.ofChainKey ck) }]
    senderChain := some { senderRatchetKey := sendKp.publicKey.serialize,
                          senderRatchetKeyPrivate := sendKp.privateKey.bytes.toList,
                          messageKeys := [], chainKey := some (.ofChainKey sendCk) }
    pendingPreKey := none, pendingKyberPreKey := some { ciphertext := 8#8 :: ctBs, preKeyId := 0xffffffff#32 }
    sessionVersion := 4#32, previousCounter := 0#32, remoteRegistrationId := 0#32, localRegistrationId := 0#32 }

private theorem enc8_to_u8 (p : BitVec 64) (v : BitVec 8) :
    ptsTo p .full (Val.encodeLE .w8 (.int .w8 v)) = ptsToU8 p .full v := rfl

private theorem enc32_to_u32 (p : BitVec 64) (v : BitVec 32) :
    ptsTo p .full (Val.encodeLE .w32 (.int .w32 v)) = ptsToU32 p .full v := rfl

private theorem enc64_to_u64 (p : BitVec 64) (v : BitVec 64) :
    ptsTo p .full (Val.encodeLE .w64 (.int .w64 v)) = ptsToU64 p .full v := rfl

private theorem enc128_to_u128 (p : BitVec 64) (v : BitVec 128) :
    ptsTo p .full (Val.encodeLE .w128 (.v128 v)) = ptsToU128 p .full v := rfl

private theorem reclaim_chainKey (p : BitVec 64) (ck : ChainKey) :
    ChainKeyAt p .full ck ⊢ |==> ptsToUninit p 36 := by
  ipm enter as [h]; dsimp only [ChainKeyAt] at *
  ipm have [pure _, hk, hi] from hyp h
  ipm update uk consuming [hk] by ptsTo_reclaim_len (bs := CryptoGames.HMAC.keyToBytes32 ck.key) 32 (by simp [CryptoGames.HMAC.keyToBytes32])
  ipm update ui consuming [hi] by u_reclaim4 (p + 32#64) ck.index
  ipm have u36 consuming [uk, ui] by u_merge (p := p) (q := p + 32#64) (m := 32) (n := 4) (k := 36) rfl rfl
  ipm update intro; ipm frame

private theorem hs_blk150_reclaim_rest (pl : LinkPlacement)
    (ab0 remotePtr localPtr sessPtr idPtr bundlePtr : BitVec 64) :
    (ptsToUninit ab0 96 ∗
      ptsToUninit (ab0 + 96#64) 16 ∗
      ptsToUninit (ab0 + 112#64) 16 ∗
      InitiateLocals pl ab0 remotePtr localPtr sessPtr idPtr bundlePtr ∗
      ptsToUninit (ab0 + 296#64) 368 ∗
      ptsToUninit (ab0 + 664#64) 400 ∗
      ptsToUninit (ab0 + 1064#64) 16 ∗
      ptsToUninit (ab0 + 1080#64) 385 ∗
      ptsToUninit (ab0 + 1465#64) 1 ∗
      ptsToUninit (ab0 + 1466#64) 30 ∗
      InitiateWakerSlots pl ab0 ∗
      ptsToUninit (ab0 + 1520#64) 5792) ⊢
      |==> ptsToUninit ab0 7312 := by
  ipm enter as [hu0, hu96, hu112, hloc, hu296, hu664, hu1064, hu1080, hu1465, hu1466, hwk, hu1520]
  ipm have hu0_112 consuming [hu0, hu96] by u_merge (m := 96) (n := 16) (k := 112) rfl rfl
  ipm have hu0_128 consuming [hu0_112, hu112] by u_merge (m := 112) (n := 16) (k := 128) rfl rfl
  ipm have hu664_1080 consuming [hu664, hu1064] by u_merge_ab ab0 664 400 16 1064
  ipm have hu664_1465 consuming [hu664_1080, hu1080] by u_merge_ab ab0 664 416 385 1080
  ipm have hu664_1466 consuming [hu664_1465, hu1465] by u_merge_ab ab0 664 801 1 1465
  ipm have hu664_1496 consuming [hu664_1466, hu1466] by u_merge_ab ab0 664 802 30 1466
  ipm update huAll consuming [hu0_128, hloc, hu296, hu664_1496, hwk, hu1520] by
    reclaim_alloca_from_stage1 pl ab0 remotePtr localPtr sessPtr idPtr bundlePtr
  ipm update intro; ipm frame

private theorem hsSymAddr_29 (pl : LinkPlacement) :
    hsSymAddr pl 29 = pl.symAddr maxLogLevelFilterSym := by
  unfold hsSymAddr
  have h1 : cliHsInitiate_hints.callees.find? (fun d => d.sym == 29) = none := by decide +kernel
  have h2 : cliHsInitiate_hints.syms.find? (fun d => d.sym == 29) = none := by decide +kernel
  have h3 : cliHsInitiate_hints.dataRefs.find? (fun d => d.sym == 29) =
      some { sym := 29, target := .sym maxLogLevelFilterSym false, addend := 0, symAddend := 0 } := by decide +kernel
  rw [h1, h2, h3]; dsimp only [LinkPlacement.resolveTarget]; simp

private theorem initiateParams75c_to_45a {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (spF kpkClonePtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair) (bundle : PreKeyBundleData) (selfS : Bool) :
    InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS =
      (InitiateParams45a m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗ ptsToUninit (spF + 1120#64) 376) := by
  dsimp only [InitiateParams75c, InitiateParams45a]
  rw [ptsToUninit_add (addr := spF + 0x45a#64) (m := 6) (n := 376) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

private theorem params75c_build_keys_lens {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (spF kpkClonePtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair) (bundle : PreKeyBundleData) (selfS : Bool) :
    InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ⊢
      (IdentityKeyAt (spF + 840#64) .full ourIk ∗ PublicKeyAt (spF + 904#64) .full baseKp.publicKey ∗
        IdentityKeyAt (spF + 968#64) .full bundle.identityKey ∗ PublicKeyAt (spF + 1032#64) .full bundle.signedPreKeyPublic) ∗
      ((IdentityKeyAt (spF + 840#64) .full ourIk ∗ PublicKeyAt (spF + 904#64) .full baseKp.publicKey ∗
          IdentityKeyAt (spF + 968#64) .full bundle.identityKey ∗ PublicKeyAt (spF + 1032#64) .full bundle.signedPreKeyPublic) -∗
        InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS) := by
  dsimp only [InitiateParams75c, IdentityKeyPairAt]
  refine Entails.trans ?_ (sepConj_mono_right _ (sepImp_intro (P :=
    ⌜kpkClonePtr ≠ 0#64 ∧ kpkClonePtr.toNat + 1568 ≤ 2 ^ 64⌝ ∗ KeyPairAt (spF + 0x298#64) .full baseKp ∗
    ptsToUninit (spF + 0x2d8#64) 0x28 ∗ OptPreKeyIdAt (spF + 0x300#64) .full bundle.preKeyId ∗ ptsToUninit (spF + 0x308#64) 0x40 ∗
    ⌜(spF + 0x348#64).toNat + 64 ≤ 2 ^ 64⌝ ∗ PrivateKeyAt ((spF + 0x348#64) + 32#64) .full ourIdSk ∗
    ⌜(spF + 0x388#64).toNat + 64 ≤ 2 ^ 64⌝ ∗ PrivateKeyAt ((spF + 0x388#64) + 32#64) .full baseKp.privateKey ∗
    PublicKeyAt (spF + 0x3e8#64) .full bundle.signedPreKeyPublic ∗ ptsToU64 (spF + 0x428#64) .full kpkClonePtr ∗
    ptsToU64 (spF + 0x430#64) .full 1568#64 ∗ OptPublicKeyUninitAt (spF + 0x438#64) bundle.preKeyPublic ∗
    ptsToU8 (spF + 0x459#64) .full (if selfS then 1#8 else 0#8) ∗ ptsToUninit (spF + 0x45a#64) 0x17e ∗
    ptsTo kpkClonePtr .full bundle.kyberPreKeyPublicRaw ∗ m.Block kpkClonePtr 1568) ?_)) <;>
  · dsimp only [KeyPairAt]; sep_perm

private theorem params45a_unack_lens {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (spF kpkClonePtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair) (bundle : PreKeyBundleData) (selfS : Bool) :
    InitiateParams45a m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ⊢
      (OptPreKeyIdAt (spF + 768#64) .full bundle.preKeyId ∗ PublicKeyAt (spF + 664#64) .full baseKp.publicKey) ∗
      ((OptPreKeyIdAt (spF + 768#64) .full bundle.preKeyId ∗ PublicKeyAt (spF + 664#64) .full baseKp.publicKey) -∗
        InitiateParams45a m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS) := by
  dsimp only [InitiateParams45a]
  refine Entails.trans ?_ (sepConj_mono_right _ (sepImp_intro (P :=
    ⌜kpkClonePtr ≠ 0#64 ∧ kpkClonePtr.toNat + 1568 ≤ 2 ^ 64⌝ ∗
    ⌜(spF + 0x298#64).toNat + 64 ≤ 2 ^ 64⌝ ∗ PrivateKeyAt ((spF + 0x298#64) + 32#64) .full baseKp.privateKey ∗
    ptsToUninit (spF + 0x2d8#64) 0x28 ∗ ptsToUninit (spF + 0x308#64) 0x40 ∗
    IdentityKeyPairAt (spF + 0x348#64) .full ourIk ourIdSk ∗ KeyPairAt (spF + 0x388#64) .full baseKp ∗
    IdentityKeyAt (spF + 0x3c8#64) .full bundle.identityKey ∗ PublicKeyAt (spF + 0x3e8#64) .full bundle.signedPreKeyPublic ∗
    PublicKeyAt (spF + 0x408#64) .full bundle.signedPreKeyPublic ∗ ptsToU64 (spF + 0x428#64) .full kpkClonePtr ∗
    ptsToU64 (spF + 0x430#64) .full 1568#64 ∗ OptPublicKeyUninitAt (spF + 0x438#64) bundle.preKeyPublic ∗
    ptsToU8 (spF + 0x459#64) .full (if selfS then 1#8 else 0#8) ∗ ptsToUninit (spF + 0x45a#64) 6 ∗
    ptsTo kpkClonePtr .full bundle.kyberPreKeyPublicRaw ∗ m.Block kpkClonePtr 1568) ?_)) <;>
  · dsimp only [KeyPairAt]; sep_perm

private theorem params45a_err_open {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (spF kpkClonePtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair)
    (bundle : PreKeyBundleData) (selfS : Bool) (hkpkLen : bundle.kyberPreKeyPublicRaw.length = 1568) :
    InitiateParams45a m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ⊢ |==>
      (⌜kpkClonePtr ≠ 0#64⌝ ∗
       ptsToUninit (spF + 664#64) 400 ∗
       ptsToU64 (spF + 1064#64) .full kpkClonePtr ∗
       ptsToU64 (spF + 1072#64) .full 1568#64 ∗
       ptsToUninit (spF + 1080#64) 40 ∗
       ptsToUninit kpkClonePtr 1568 ∗ m.Block kpkClonePtr 1568) := by
  ipm enter as [hp]
  ipm have [pure hkP, hkp0, hu2d8, hopk, hu308, hikp, hkp1, hbik, hspk0, hspk1, hkptr, hklen, hopkPub, hself, hu45a, hkbs, hkblk] from hyp hp
  ipm update u0 consuming [hkp0] by reclaim_keyPair _ _
  ipm update u2 consuming [hopk] by reclaim_optPreKeyId _ _
  ipm update u4 consuming [hikp] by reclaim_identityKeyPair _ _ _
  ipm update u5 consuming [hkp1] by reclaim_keyPair _ _
  ipm update u6 consuming [hbik] by reclaim_pubKey _ _
  ipm update u7 consuming [hspk0] by reclaim_pubKey _ _
  ipm update u8 consuming [hspk1] by reclaim_pubKey _ _
  ipm update u9 consuming [hopkPub] by reclaim_optPublicKeyUninit _ _
  ipm update u10 consuming [hself] by u_reclaim1 _ _
  ipm update hkU consuming [hkbs] by ptsTo_reclaim_len 1568 hkpkLen
  ipm have m1 consuming [u0, hu2d8] by u_merge_ab spF 664 64 40 728
  ipm have m2 consuming [m1, u2] by u_merge_ab spF 664 104 8 768
  ipm have m3 consuming [m2, hu308] by u_merge_ab spF 664 112 64 776
  ipm have m4 consuming [m3, u4] by u_merge_ab spF 664 176 64 840
  ipm have m5 consuming [m4, u5] by u_merge_ab spF 664 240 64 904
  ipm have m6 consuming [m5, u6] by u_merge_ab spF 664 304 32 968
  ipm have m7 consuming [m6, u7] by u_merge_ab spF 664 336 32 1000
  ipm have hu664 consuming [m7, u8] by u_merge_ab spF 664 368 32 1032
  ipm have n1 consuming [u9, u10] by u_merge_ab spF 1080 33 1 1113
  ipm have hu1080 consuming [n1, hu45a] by u_merge_ab spF 1080 34 6 1114
  ipm update intro
  ipm goal split left []; · ipm goal pure; exact hkP.1
  ipm frame

private theorem optPreKeyIdAt_as_u32_pair (ptr : BitVec 64) (dq : Dfrac) (opt : Option (BitVec 32)) :
    OptPreKeyIdAt ptr dq opt ⊢ ∃ₛ wNone : BitVec 32,
      ptsToU32 ptr dq (match opt with | none => 0#32 | some _ => 1#32) ∗
      ptsToU32 (ptr + 4#64) dq (match opt with | none => wNone | some id => id) ∗
      ((ptsToU32 ptr dq (match opt with | none => 0#32 | some _ => 1#32) ∗
          ptsToU32 (ptr + 4#64) dq (match opt with | none => wNone | some id => id)) -∗
        OptPreKeyIdAt ptr dq opt) := by
  cases opt with
  | none =>
    dsimp only [OptPreKeyIdAt]; refine sepExists_elim fun tail4 => pure_sepConj_elim_left fun ⟨hbnd, hl4⟩ => ?_
    have hw4 : leBytes32 (word32OfBytesLE tail4 0) = tail4 := by
      simpa only [List.drop_zero, List.take_of_length_le (Nat.le_of_eq hl4)] using
        AtomSep.Pure.leBytes32_word32OfBytesLE (xs := tail4) (off := 0) (by omega)
    refine Entails.trans ?_ (sepExists_intro _ (word32OfBytesLE tail4 0))
    dsimp only [ptsToU32]; rw [hw4, ← sepConj_assoc]
    refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) (sepConj_mono_right _ (sepImp_intro ?_))
    rw [emp_sepConj]; refine Entails.trans ?_ (sepExists_intro _ tail4)
    rw [pure_eq_emp ⟨hbnd, hl4⟩, emp_sepConj]; exact Entails.rfl
  | some id =>
    dsimp only [OptPreKeyIdAt]; refine pure_sepConj_elim_left fun hbnd => ?_
    refine Entails.trans ?_ (sepExists_intro _ 0#32); rw [← sepConj_assoc]
    refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) (sepConj_mono_right _ (sepImp_intro ?_))
    rw [emp_sepConj, pure_eq_emp hbnd, emp_sepConj]; exact Entails.rfl

private theorem preKeyBundleOwn_ids_reg_ik_lens (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (b : PreKeyBundleData) :
    PreKeyBundleOwn block ptr dq b ⊢
      ⌜ptr.toNat + 192 ≤ 2 ^ 64⌝ ∗
      (ptsToU32 (ptr + 56#64) dq b.signedPreKeyId ∗ ptsToU32 (ptr + 104#64) dq b.kyberPreKeyId ∗
        IdentityKeyAt (ptr + 120#64) dq b.identityKey ∗ ptsToU32 (ptr + 152#64) dq b.registrationId) ∗
      ((ptsToU32 (ptr + 56#64) dq b.signedPreKeyId ∗ ptsToU32 (ptr + 104#64) dq b.kyberPreKeyId ∗
          IdentityKeyAt (ptr + 120#64) dq b.identityKey ∗ ptsToU32 (ptr + 152#64) dq b.registrationId) -∗
        PreKeyBundleOwn block ptr dq b) := by
  unfold PreKeyBundleOwn
  refine sepExists_elim fun p1 => sepExists_elim fun p2 => sepExists_elim fun p3 => pure_sepConj_elim_left fun ⟨hbnd, hl1, hl2, hl3⟩ => ?_
  rw [pure_eq_emp hbnd, emp_sepConj]
  let Borrow := ptsToU32 (ptr + 56#64) dq b.signedPreKeyId ∗ ptsToU32 (ptr + 104#64) dq b.kyberPreKeyId ∗
    IdentityKeyAt (ptr + 120#64) dq b.identityKey ∗ ptsToU32 (ptr + 152#64) dq b.registrationId
  refine Entails.trans (by dsimp only [Borrow]; sep_frame; exact Entails.rfl : _ ⊢ Borrow ∗ _)
    (sepConj_mono_right Borrow (sepImp_intro ?_))
  refine Entails.trans ?_ (sepExists_intro _ p1); refine Entails.trans ?_ (sepExists_intro _ p2)
  refine Entails.trans ?_ (sepExists_intro _ p3); rw [pure_eq_emp ⟨hbnd, hl1, hl2, hl3⟩, emp_sepConj]; sep_perm

private theorem sessionStructure_set_regs_1120_lens (block : BitVec 64 → Nat → SepProp)
    (spF : BitVec 64) (sd : ProtoSessionData) (remReg locReg : BitVec 32) :
    SessionStructureOwn block (spF + 1120#64) .full sd ⊢
      ⌜(spF + 1120#64).toNat + 344 ≤ 2 ^ 64⌝ ∗
      (ptsToU32 (spF + 1456#64) .full sd.remoteRegistrationId ∗ ptsToU32 (spF + 1460#64) .full sd.localRegistrationId) ∗
      ((ptsToU32 (spF + 1456#64) .full remReg ∗ ptsToU32 (spF + 1460#64) .full locReg) -∗
        SessionStructureOwn block (spF + 1120#64) .full { sd with remoteRegistrationId := remReg, localRegistrationId := locReg }) := by
  dsimp only [SessionStructureOwn]; refine pure_sepConj_elim_left fun hbnd => ?_
  rw [pure_eq_emp hbnd, emp_sepConj,
    show (spF + 1120#64) + 0x150#64 = spF + 1456#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd],
    show (spF + 1120#64) + 0x154#64 = spF + 1460#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd]]
  let Borrow := ptsToU32 (spF + 1456#64) .full sd.remoteRegistrationId ∗ ptsToU32 (spF + 1460#64) .full sd.localRegistrationId
  refine Entails.trans (by dsimp only [Borrow]; sep_frame; exact Entails.rfl : _ ⊢ Borrow ∗ _)
    (sepConj_mono_right Borrow (sepImp_intro ?_)); rw [emp_sepConj]; sep_perm

private theorem locals_lens (pl : LinkPlacement) (spF remotePtr localPtr sessPtr idPtr bundlePtr : BitVec 64) :
    InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ⊢
      (ptsToU64 (spF + 208#64) .full remotePtr ∗ ptsToU64 (spF + 224#64) .full sessPtr ∗
       ptsToU64 (spF + 232#64) .full (pl.atomAddr sessionStoreVtAtom.id) ∗
       ptsToU64 (spF + 240#64) .full idPtr ∗ ptsToU64 (spF + 248#64) .full (pl.atomAddr identityStoreVtAtom.id) ∗
       ptsToU64 (spF + 256#64) .full bundlePtr ∗ ptsToU64 (spF + 264#64) .full 0#64 ∗
       ptsToU32 (spF + 272#64) .full 0#32 ∗ ptsToU64 (spF + 288#64) .full (bundlePtr + 120#64)) ∗
      ((ptsToU64 (spF + 208#64) .full remotePtr ∗ ptsToU64 (spF + 224#64) .full sessPtr ∗
        ptsToU64 (spF + 232#64) .full (pl.atomAddr sessionStoreVtAtom.id) ∗
        ptsToU64 (spF + 240#64) .full idPtr ∗ ptsToU64 (spF + 248#64) .full (pl.atomAddr identityStoreVtAtom.id) ∗
        ptsToU64 (spF + 256#64) .full bundlePtr ∗ ptsToU64 (spF + 264#64) .full 0#64 ∗
        ptsToU32 (spF + 272#64) .full 0#32 ∗ ptsToU64 (spF + 288#64) .full (bundlePtr + 120#64)) -∗
       InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr) := by
  dsimp only [InitiateLocals]
  let Borrow := ptsToU64 (spF + 208#64) .full remotePtr ∗ ptsToU64 (spF + 224#64) .full sessPtr ∗
    ptsToU64 (spF + 232#64) .full (pl.atomAddr sessionStoreVtAtom.id) ∗
    ptsToU64 (spF + 240#64) .full idPtr ∗ ptsToU64 (spF + 248#64) .full (pl.atomAddr identityStoreVtAtom.id) ∗
    ptsToU64 (spF + 256#64) .full bundlePtr ∗ ptsToU64 (spF + 264#64) .full 0#64 ∗
    ptsToU32 (spF + 272#64) .full 0#32 ∗ ptsToU64 (spF + 288#64) .full (bundlePtr + 120#64)
  refine Entails.trans (by dsimp only [Borrow]; sep_frame; exact Entails.rfl : _ ⊢ Borrow ∗ _)
    (sepConj_mono_right Borrow (sepImp_intro ?_))
  sep_perm

private theorem word64_truncate32_leBytes32_append (id : BitVec 32) {rest : List (BitVec 8)} (hr : 4 ≤ rest.length) :
    (word64OfBytesLE (leBytes32 id ++ rest) 0).truncate 32 = id := by
  have hl32 : (leBytes32 id).length = 4 := rfl
  have h1 : (leBytes32 id ++ rest).take 4 = leBytes32 id := by
    rw [List.take_append_of_le_length (by omega), ← hl32, List.take_length]
  have h2 : (leBytes32 id ++ rest).length ≥ 8 := by simp [hl32]; omega
  have h3 : leBytes32 ((word64OfBytesLE (leBytes32 id ++ rest) 0).truncate 32) = leBytes32 id := by
    have ht : (leBytes64 (word64OfBytesLE (leBytes32 id ++ rest) 0)).take 4 =
        leBytes32 ((word64OfBytesLE (leBytes32 id ++ rest) 0).truncate 32) := by
      simp [leBytes64, leBytes32]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext i hi; simp; omega)
    rw [← ht, AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero, List.take_take]
    simpa [Nat.min_eq_left (by omega : 4 ≤ 8)] using h1
  have h4 := congrArg (fun bs => word32OfBytesLE bs 0) h3
  simpa using h4

private theorem split_reloc_5632_336 (spF : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 336) :
    ptsTo (spF + 5640#64) .full bs =
      (ptsToU64 (spF + 5640#64) .full (word64OfBytesLE bs 0) ∗
       ptsToU64 (spF + 5648#64) .full (word64OfBytesLE (bs.drop 8) 0) ∗
       ptsToU64 (spF + 5656#64) .full (word64OfBytesLE (bs.drop 16) 0) ∗
       ptsToU64 (spF + 5664#64) .full (word64OfBytesLE (bs.drop 24) 0) ∗
       ptsToU64 (spF + 5672#64) .full (word64OfBytesLE (bs.drop 32) 0) ∗
       ptsToU64 (spF + 5680#64) .full (word64OfBytesLE (bs.drop 40) 0) ∗
       ptsTo (spF + 5688#64) .full (bs.drop 48)) := by
  have hsplit : bs = bs.take 48 ++ bs.drop 48 := (List.take_append_drop 48 bs).symm
  have ht48 : (bs.take 48).length = 48 := by simp [hl]
  conv_lhs => rw [hsplit]
  rw [ptsTo_append (addr := spF + 5640#64) (bs1 := bs.take 48) (bs2 := bs.drop 48) (by simp [hl]),
      show BitVec.ofNat 64 (bs.take 48).length = 48#64 by rw [ht48],
      ab_add spF (a := 5640) (b := 48) (c := 5688) rfl,
      split_ptsTo_48_6x64 (spF + 5640#64) ht48,
      ab_add spF (a := 5640) (b := 8) (c := 5648) rfl,
      ab_add spF (a := 5640) (b := 16) (c := 5656) rfl,
      ab_add spF (a := 5640) (b := 24) (c := 5664) rfl,
      ab_add spF (a := 5640) (b := 32) (c := 5672) rfl,
      ab_add spF (a := 5640) (b := 40) (c := 5680) rfl]
  have hw : ∀ k, k ≤ 40 → word64OfBytesLE ((bs.take 48).drop k) 0 = word64OfBytesLE (bs.drop k) 0 := fun k hk => by
    have hl1 : 8 ≤ ((bs.take 48).drop k).length := by simp [hl]; omega
    have hl2 : 8 ≤ (bs.drop k).length := by simp [hl]; omega
    have heq : leBytes64 (word64OfBytesLE ((bs.take 48).drop k) 0) = leBytes64 (word64OfBytesLE (bs.drop k) 0) := by
      rw [AtomSep.Pure.leBytes64_word64OfBytesLE hl1, AtomSep.Pure.leBytes64_word64OfBytesLE hl2,
          List.drop_zero, List.drop_zero, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
    simpa using congrArg (fun xs => word64OfBytesLE xs 0) heq
  rw [show word64OfBytesLE (bs.take 48) 0 = word64OfBytesLE bs 0 from by simpa using hw 0 (by omega),
      hw 8 (by omega), hw 16 (by omega), hw 24 (by omega), hw 32 (by omega), hw 40 (by omega)]
  simp only [sepConj_assoc]

private theorem pack_reloc_1120_336 (spF : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 336) :
    (ptsToU64 (spF + 1128#64) .full (word64OfBytesLE bs 0) ∗
     ptsToU64 (spF + 1136#64) .full (word64OfBytesLE (bs.drop 8) 0) ∗
     ptsToU64 (spF + 1144#64) .full (word64OfBytesLE (bs.drop 16) 0) ∗
     ptsToU64 (spF + 1152#64) .full (word64OfBytesLE (bs.drop 24) 0) ∗
     ptsToU64 (spF + 1160#64) .full (word64OfBytesLE (bs.drop 32) 0) ∗
     ptsToU64 (spF + 1168#64) .full (word64OfBytesLE (bs.drop 40) 0) ∗
     ptsTo (spF + 1176#64) .full (bs.drop 48)) =
    ptsTo (spF + 1128#64) .full bs := by
  have hsplit : bs = bs.take 48 ++ bs.drop 48 := (List.take_append_drop 48 bs).symm
  have ht48 : (bs.take 48).length = 48 := by simp [hl]
  have hw : ∀ k, k ≤ 40 → word64OfBytesLE ((bs.take 48).drop k) 0 = word64OfBytesLE (bs.drop k) 0 := fun k hk => by
    have hl1 : 8 ≤ ((bs.take 48).drop k).length := by simp [hl]; omega
    have hl2 : 8 ≤ (bs.drop k).length := by simp [hl]; omega
    have heq : leBytes64 (word64OfBytesLE ((bs.take 48).drop k) 0) = leBytes64 (word64OfBytesLE (bs.drop k) 0) := by
      rw [AtomSep.Pure.leBytes64_word64OfBytesLE hl1, AtomSep.Pure.leBytes64_word64OfBytesLE hl2,
          List.drop_zero, List.drop_zero, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
    simpa using congrArg (fun xs => word64OfBytesLE xs 0) heq
  conv_rhs => rw [hsplit]
  rw [ptsTo_append (addr := spF + 1128#64) (bs1 := bs.take 48) (bs2 := bs.drop 48) (by simp [hl]),
      show BitVec.ofNat 64 (bs.take 48).length = 48#64 by rw [ht48],
      ab_add spF (a := 1128) (b := 48) (c := 1176) rfl,
      split_ptsTo_48_6x64 (spF + 1128#64) ht48,
      ab_add spF (a := 1128) (b := 8) (c := 1136) rfl,
      ab_add spF (a := 1128) (b := 16) (c := 1144) rfl,
      ab_add spF (a := 1128) (b := 24) (c := 1152) rfl,
      ab_add spF (a := 1128) (b := 32) (c := 1160) rfl,
      ab_add spF (a := 1128) (b := 40) (c := 1168) rfl,
      show word64OfBytesLE (bs.take 48) 0 = word64OfBytesLE bs 0 from by simpa using hw 0 (by omega),
      hw 8 (by omega), hw 16 (by omega), hw 24 (by omega), hw 32 (by omega), hw 40 (by omega)]
  simp only [sepConj_assoc]

/-! ## 2. Shared Error (`b215..b216 → b152`) & Success (`b209..b223 → b36 → b37`) Cleanups -/

private theorem hs_blk215_err_cleanup {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortP : SepProp}
    (E : HsEnv ctx m F K pops sops abortP) {ab : AllocaId → BitVec 64}
    (retPost tailPost : List Val → SepProp)
    (sretPtr w0 w1 w2 w3 w4 w5 : BitVec 64) (hw0 : w0 ≠ (-3#64 : BitVec 64))
    (kpkClonePtr : BitVec 64) (hkpkNz : kpkClonePtr ≠ 0#64)
    (ssOpt : Option ProtoSessionData)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) (pa sa : Nat)
    [∀ rv, AtomSep.IPM.ElimBupd (retPost rv)] :
    ((match ssOpt with
      | some sd => SessionStructureOwn m.Block (ab 0 + 1120#64) .full sd ∗ ptsToU8 (ab 0 + 1465#64) .full 1#8
      | none => ptsToUninit (ab 0 + 1120#64) 344 ∗ ptsToU8 (ab 0 + 1465#64) .full 0#8) ∗
      ptsToU64 (ab 0 + 1064#64) .full kpkClonePtr ∗
      ptsToU64 (ab 0 + 1072#64) .full 1568#64 ∗
      ptsToUninit kpkClonePtr 1568 ∗ m.Block kpkClonePtr 1568 ∗
      SessionRecordRawOwn m.Block (ab 0 + 296#64) .full prev curr ∗
      ptsToUninit sretPtr 48 ∗ m.Heap pa sa ∗
      ((ptsToUninit (ab 0 + 1064#64) 16 ∗
        ptsToUninit (ab 0 + 1120#64) 344 ∗
        ptsToUninit (ab 0 + 1465#64) 1 ∗
        ptsToUninit (ab 0 + 296#64) 368 ∗
        ptsToU64 sretPtr .full w0 ∗
        ptsTo (sretPtr + 8#64) .full (leBytes64 w1 ++ leBytes64 w2 ++ leBytes64 w3 ++ leBytes64 w4 ++ leBytes64 w5) ∗
        m.Heap pa sa) -∗ retPost [])) ⊢
    hsWpBlock pl ctx m pops sops ab retPost tailPost 215
      [.int .w64 sretPtr, .int .w64 w0, .int .w64 (ab 0 + 1120#64),
       .int .w64 w5, .int .w64 w4, .int .w64 w2, .int .w64 w1, .int .w64 w3] := by
  cases ssOpt with
  | none =>
    ipm enter as [[hu1120, hflag], hkptr, hklen, hku, hkblk, hsr, hsret, hheap, hret]
    v5_ipm_do prog_enter
    hs_step_ops
    have : AtomSep.IPM.ElimBupd (hsWpBlock pl ctx m pops sops ab retPost tailPost 152
        [.int .w64 sretPtr, .int .w64 w0, .int .w64 w5, .int .w64 w4,
         .int .w64 w2, .int .w64 w1, .int .w64 w3]) :=
      hs_wpBlock_elimBupd_of_pures_load [(.allocaAddr 0 128, []), (.allocaAddr 0 1072, [])] .w64 0 _ (by rfl) (by rfl)
    ipm update hu1465 consuming [hflag] by u_reclaim1 _ _
    ipm goal apply by
      hs_blk152_drop_kpk E retPost tailPost sretPtr w0 w1 w2 w3 w4 w5 hw0
        kpkClonePtr 1568 (by decide) hkpkNz prev curr pa sa
    ipm goal split left [hkptr]; · ipm frame
    ipm goal split left [hklen]; · ipm frame
    ipm goal split left [hku, hkblk]; · simp only [show (1568 = 0) = False by decide, ↓reduceIte]; ipm frame
    ipm goal split left [hu1465]; · ipm frame
    ipm goal split left [hsr]; · ipm frame
    ipm goal split left [hsret]; · ipm frame
    ipm goal split left [hheap]; · ipm frame
    ipm intro [hku16, hu1465', hsrU, hsw0, hst40, hheap2]
    ipm goal apply hyp hret; ipm frame
  | some sd =>
    ipm enter as [[hss, hflag], hkptr, hklen, hku, hkblk, hsr, hsret, hheap, hret]
    v5_ipm_do prog_enter
    hs_step_ops
    v5_ipm_do prog_enter
    hs_step_ops
    ipm update hu1465 consuming [hflag] by u_reclaim1 _ _
    hs_exec 10, 12, 1, 0, (E.dropGlueSSOk (ab 0 + 1120#64) sd pa sa), dropGlueSessionStructureSpec, [hss, hheap] by
      ipm goal split left []; · ipm goal pure; rfl
      ipm frame
    ipm intro [hu1120, hheap1]
    hs_step_ops
    ipm goal apply by
      hs_blk152_drop_kpk E retPost tailPost sretPtr w0 w1 w2 w3 w4 w5 hw0
        kpkClonePtr 1568 (by decide) hkpkNz prev curr pa sa
    ipm goal split left [hkptr]; · ipm frame
    ipm goal split left [hklen]; · ipm frame
    ipm goal split left [hku, hkblk]; · simp only [show (1568 = 0) = False by decide, ↓reduceIte]; ipm frame
    ipm goal split left [hu1465]; · ipm frame
    ipm goal split left [hsr]; · ipm frame
    ipm goal split left [hsret]; · ipm frame
    ipm goal split left [hheap1]; · ipm frame
    ipm intro [hku16, hu1465', hsrU, hsw0, hst40, hheap2]
    ipm goal apply hyp hret; ipm frame

private theorem hs_blk218_drop_prev_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortP : SepProp}
    (E : HsEnv ctx m F K pops sops abortP) {ab : AllocaId → BitVec 64}
    (retPost tailPost : List Val → SepProp)
    (sretPtr pBuf w4 w2 w1 w3 : BitVec 64) (pa sa : Nat)
    [∀ rv, AtomSep.IPM.ElimBupd (retPost rv)] :
    ∀ (rest : List (List (BitVec 8))) (v : List (BitVec 8)) (elemPtr : BitVec 64),
      elemPtr.toNat + 24 * (rest.length + 1) ≤ 2 ^ 64 →
      rest.length + 1 < 2 ^ 63 →
      (RustVecU8SliceOwn m.Block elemPtr .full (v :: rest) ∗ m.Heap pa sa ∗
        ((ptsToUninit elemPtr (24 * (rest.length + 1)) ∗ m.Heap pa sa) -∗
          hsWpBlock pl ctx m pops sops ab retPost tailPost 221
            [.int .w64 sretPtr, .int .w64 pBuf, .int .w64 0#64,
             .int .w64 w4, .int .w64 w2, .int .w64 w1, .int .w64 w3])) ⊢
      hsWpBlock pl ctx m pops sops ab retPost tailPost 218
        [.int .w64 sretPtr, .int .w64 pBuf, .int .w64 (BitVec.ofNat 64 (rest.length + 1)),
         .int .w64 (elemPtr + 8#64), .int .w64 w4, .int .w64 w2, .int .w64 w1, .int .w64 w3] := by
  intro rest
  induction rest with
  | nil =>
    intro v elemPtr hbnd hlt
    ipm enter as [hsl, hheap, hcont]
    ipm have [hvec, _] from hyp hsl
    ipm have ⟨pure eCap, pure eBuf, pure eP, hcap, hbuf, hlen, hdata⟩ from hyp hvec
    rcases eP with ⟨_, hlenCap, hcap63, hnz, _⟩
    v5_ipm_do prog_enter
    hs_step_ops
    by_cases hc0 : eCap = 0
    · subst hc0
      rw [show (BitVec.ofNat 64 0 == 0#64) = true from rfl]; simp only [↓reduceIte]
      v5_ipm_do prog_enter
      hs_step_ops
      have : AtomSep.IPM.ElimBupd (hsWpBlock pl ctx m pops sops ab retPost tailPost 221
          [.int .w64 sretPtr, .int .w64 pBuf, .int .w64 0#64,
           .int .w64 w4, .int .w64 w2, .int .w64 w1, .int .w64 w3]) :=
        hs_wpBlock_elimBupd_of_pures_load [(.allocaAddr 0 296, [])] .w64 0 _ (by rfl) (by rfl)
      ipm update u0 consuming [hcap] by u_reclaim8 _ _
      ipm update u1 consuming [hbuf] by u_reclaim8 _ _
      ipm update u2 consuming [hlen] by u_reclaim8 _ _
      ipm have u01 consuming [u0, u1] by u_merge (k := 16) (m := 8) (n := 8) rfl rfl
      ipm have u012 consuming [u01, u2] by u_merge (k := 24) (m := 16) (n := 8) rfl rfl
      ipm goal apply hyp hcont; ipm frame
    · have hne0 : (BitVec.ofNat 64 eCap == 0#64) = false :=
        Bool.eq_false_iff.mpr fun h => hc0 ((ofNat64_eq_zero_iff (by omega)).mp h)
      rw [hne0]; simp only [Bool.false_eq_true, ↓reduceIte, hc0]
      ipm have [hbs, hrem, hblk] from hyp hdata
      v5_ipm_do prog_enter
      hs_step_ops
      ipm update hbu0 consuming [hbs] by ptsTo_reclaim_len v.length rfl
      ipm have hbu consuming [hbu0, hrem] by
        u_merge (p := eBuf) (q := eBuf + BitVec.ofNat 64 v.length) (m := v.length) (n := eCap - v.length) (k := eCap) (by omega) rfl
      hs_exec 1, 4, 3, 0, (E.deallocOk eBuf eCap pa sa), freeBlockNoRefundSpec, [hbu, hblk, hheap] by
        ipm goal split left []; · ipm goal pure; exact ⟨rfl, hnz⟩
        ipm frame
      ipm intro hheap1
      hs_step_ops
      v5_ipm_do prog_enter
      hs_step_ops
      have : AtomSep.IPM.ElimBupd (hsWpBlock pl ctx m pops sops ab retPost tailPost 221
          [.int .w64 sretPtr, .int .w64 pBuf, .int .w64 0#64,
           .int .w64 w4, .int .w64 w2, .int .w64 w1, .int .w64 w3]) :=
        hs_wpBlock_elimBupd_of_pures_load [(.allocaAddr 0 296, [])] .w64 0 _ (by rfl) (by rfl)
      ipm update u0 consuming [hcap] by u_reclaim8 _ _
      ipm update u1 consuming [hbuf] by u_reclaim8 _ _
      ipm update u2 consuming [hlen] by u_reclaim8 _ _
      ipm have u01 consuming [u0, u1] by u_merge (k := 16) (m := 8) (n := 8) rfl rfl
      ipm have u012 consuming [u01, u2] by u_merge (k := 24) (m := 16) (n := 8) rfl rfl
      ipm goal apply hyp hcont; ipm frame
  | cons v' tl ih =>
    intro v elemPtr hbnd hlt
    ipm enter as [hsl, hheap, hcont]
    ipm have [hvec, hrest] from hyp hsl
    ipm have ⟨pure eCap, pure eBuf, pure eP, hcap, hbuf, hlen, hdata⟩ from hyp hvec
    rcases eP with ⟨_, hlenCap, hcap63, hnz, _⟩
    simp only [List.length_cons] at hlt
    have hsub1 : BitVec.ofNat 64 (tl.length + 1 + 1) - 1#64 = BitVec.ofNat 64 (tl.length + 1) := by
      have : tl.length + 1 + 1 < 2 ^ 64 := by omega
      bv_omega
    have hne1 : (BitVec.ofNat 64 (tl.length + 1) == 0#64) = false :=
      Bool.eq_false_iff.mpr fun h => by have := (ofNat64_eq_zero_iff (by omega)).mp h; omega
    have hnextPtr : elemPtr + 32#64 = (elemPtr + 24#64) + 8#64 := by bv_omega
    have hbnd' : (elemPtr + 24#64).toNat + 24 * (tl.length + 1) ≤ 2 ^ 64 := by
      have : (elemPtr + 24#64).toNat = elemPtr.toNat + 24 := by simp only [List.length_cons] at hbnd; bv_omega
      simp only [List.length_cons] at hbnd; omega
    v5_ipm_do prog_enter
    hs_step_ops
    have finish217 :
        (ptsToU64 elemPtr .full (BitVec.ofNat 64 eCap) ∗
          ptsToU64 (elemPtr + 8#64) .full eBuf ∗
          ptsToU64 (elemPtr + 16#64) .full (BitVec.ofNat 64 v.length) ∗
          RustVecU8SliceOwn m.Block (elemPtr + 24#64) .full (v' :: tl) ∗
          m.Heap pa sa ∗
          ((ptsToUninit elemPtr (24 * (tl.length + 1 + 1)) ∗ m.Heap pa sa) -∗
            hsWpBlock pl ctx m pops sops ab retPost tailPost 221
              [.int .w64 sretPtr, .int .w64 pBuf, .int .w64 0#64,
               .int .w64 w4, .int .w64 w2, .int .w64 w1, .int .w64 w3])) ⊢
        hsWpBlock pl ctx m pops sops ab retPost tailPost 217
          [.int .w64 sretPtr, .int .w64 pBuf, .int .w64 (BitVec.ofNat 64 (tl.length + 1 + 1)),
           .int .w64 (elemPtr + 8#64), .int .w64 w4, .int .w64 w2, .int .w64 w1, .int .w64 w3] := by
      ipm enter as [hcap, hbuf, hlen, hrest, hheap1, hcont]
      v5_ipm_do prog_enter
      hs_step_ops
      rw [hsub1, hne1]; simp only [Bool.false_eq_true, ↓reduceIte, hnextPtr]
      have : AtomSep.IPM.ElimBupd (hsWpBlock pl ctx m pops sops ab retPost tailPost 218
          [.int .w64 sretPtr, .int .w64 pBuf, .int .w64 (BitVec.ofNat 64 (tl.length + 1)),
           .int .w64 ((elemPtr + 24#64) + 8#64), .int .w64 w4, .int .w64 w2, .int .w64 w1, .int .w64 w3]) :=
        hs_wpBlock_elimBupd_of_pures_load
          [(.const .w64 18446744073709551608#64, []), (.bin .add .w64, [5, 0])] .w64 0 _ (by rfl) (by rfl)
      ipm update u0 consuming [hcap] by u_reclaim8 _ _
      ipm update u1 consuming [hbuf] by u_reclaim8 _ _
      ipm update u2 consuming [hlen] by u_reclaim8 _ _
      ipm have u01 consuming [u0, u1] by u_merge (k := 16) (m := 8) (n := 8) rfl rfl
      ipm have u012 consuming [u01, u2] by u_merge (k := 24) (m := 16) (n := 8) rfl rfl
      ipm goal apply by ih v' (elemPtr + 24#64) hbnd' (by omega)
      ipm goal split left [hrest]; · ipm frame
      ipm goal split left [hheap1]; · ipm frame
      ipm intro [uRest, hheap2]
      ipm have uAll consuming [u012, uRest] by
        u_merge (p := elemPtr) (q := elemPtr + 24#64) (m := 24) (n := 24 * (tl.length + 1))
          (k := 24 * (tl.length + 1 + 1)) (by omega) rfl
      ipm goal apply hyp hcont; ipm frame
    by_cases hc0 : eCap = 0
    · subst hc0
      rw [show (BitVec.ofNat 64 0 == 0#64) = true from rfl]; simp only [↓reduceIte]
      ipm goal apply by finish217; ipm frame
    · have hne0 : (BitVec.ofNat 64 eCap == 0#64) = false :=
        Bool.eq_false_iff.mpr fun h => hc0 ((ofNat64_eq_zero_iff (by omega)).mp h)
      rw [hne0]; simp only [Bool.false_eq_true, ↓reduceIte, hc0]
      ipm have [hbs, hrem, hblk] from hyp hdata
      v5_ipm_do prog_enter
      hs_step_ops
      ipm update hbu0 consuming [hbs] by ptsTo_reclaim_len v.length rfl
      ipm have hbu consuming [hbu0, hrem] by
        u_merge (p := eBuf) (q := eBuf + BitVec.ofNat 64 v.length) (m := v.length) (n := eCap - v.length) (k := eCap) (by omega) rfl
      hs_exec 1, 4, 3, 0, (E.deallocOk eBuf eCap pa sa), freeBlockNoRefundSpec, [hbu, hblk, hheap] by
        ipm goal split left []; · ipm goal pure; exact ⟨rfl, hnz⟩
        ipm frame
      ipm intro hheap1
      hs_step_ops
      ipm goal apply by finish217; ipm frame

private theorem hs_blk209_ok_cleanup {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortP : SepProp}
    (E : HsEnv ctx m F K pops sops abortP) {ab : AllocaId → BitVec 64}
    (retPost tailPost : List Val → SepProp)
    (sretPtr w4 w2 w1 w3 kpkClonePtr : BitVec 64)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hkpkNz : kpkClonePtr ≠ 0#64)
    (prev : List (List (BitVec 8))) (currSd : ProtoSessionData) (pa sa : Nat)
    [∀ rv, AtomSep.IPM.ElimBupd (retPost rv)] :
    (ptsToU64 (ab 0 + 1064#64) .full kpkClonePtr ∗
      ptsToU64 (ab 0 + 1072#64) .full 1568#64 ∗
      ptsToUninit kpkClonePtr 1568 ∗ m.Block kpkClonePtr 1568 ∗
      ptsToUninit (ab 0 + 1465#64) 1 ∗
      SessionRecordRawOwn m.Block (ab 0 + 296#64) .full prev (some currSd) ∗
      ptsToUninit sretPtr 48 ∗ m.Heap pa sa ∗
      ((ptsToUninit (ab 0 + 1064#64) 16 ∗
        ptsToUninit (ab 0 + 1465#64) 1 ∗
        ptsToUninit (ab 0 + 296#64) 368 ∗
        PollReadyUnitResultOwn m.Block sretPtr true ∗
        m.Heap pa sa) -∗ retPost [])) ⊢
    hsWpBlock pl ctx m pops sops ab retPost tailPost 209
      [.int .w64 sretPtr, .int .w64 w4, .int .w64 w2, .int .w64 w1, .int .w64 w3] := by
  ipm enter as [hkptr, hklen, hku, hkblk, hu1465, hsr, hsret, hheap, hret]
  -- b209: kpkLen = 1568 ≠ 0, store 0#8 @ 1465 → b210: dealloc kpkClonePtr → b211
  v5_ipm_do prog_enter
  hs_step_ops
  v5_ipm_do prog_enter
  hs_step_ops
  ipm update hu1465' consuming [H] by u_reclaim_enc _ _
  hs_exec 1, 4, 3, 0, (E.deallocOk kpkClonePtr 1568 pa sa), freeBlockNoRefundSpec, [hku, hkblk, hheap] by
    ipm goal split left []; · ipm goal pure; exact ⟨rfl, hkpkNz⟩
    ipm frame
  ipm intro hheap1
  hs_step_ops
  -- b211: unpack SessionRecordRawOwn (prev, some currSd) → peek curr word0 (≠ -1) → b212: drop_glue_session_structure → b213
  ipm have [pure _, hprev, hcurr] from hyp hsr
  ipm have hcurr' consuming [hcurr] by
    Entails.of_eq (congrArg (fun p => SessionStructureOwn m.Block p .full currSd) (ab_add (ab 0) (a := 296) (b := 24) (c := 320) rfl))
  ipm have hpeek consuming [hcurr'] by
    RatchetEncrypt3.sessionStructure_peek_cap (ab 0 + 320#64) currSd
  ipm have ⟨pure cap0, pure Rest0, pure hcap0, hcw0Pts, hRest0, hcw0W⟩ from hyp hpeek
  v5_ipm_do prog_enter
  hs_step_ops
  have hcwNe : BitVec.ofNat 64 cap0 + 1#64 ≠ 0#64 := ss_cap_ne_neg1 hcap0
  rw [beq_eq_false_iff_ne.mpr hcwNe]; simp only [Bool.false_eq_true, ↓reduceIte]
  ipm have hcurr'' consuming [hcw0W, hcw0Pts, hRest0] by sepImp_mp _ _
  v5_ipm_do prog_enter
  hs_step_ops
  hs_exec 10, 12, 1, 0, (E.dropGlueSSOk (ab 0 + 320#64) currSd pa sa), dropGlueSessionStructureSpec, [hcurr'', hheap1] by
    ipm goal split left []; · ipm goal pure; rfl
    ipm frame
  ipm intro [hu320, hheap2]
  hs_step_ops
  -- b213..b223: drop prev : RustVecVecU8Own @ 296 → b36
  ipm have ⟨pure pCap, pure pBuf, pure hP, hpcap, hpbuf, hplen, hpdata⟩ from hyp hprev
  rcases hP with ⟨_, hplenLe, hpcap63, _, hpBufNz, _, hpBufBnd⟩
  ipm have hpbuf' consuming [hpbuf] by
    Entails.of_eq (congrArg (fun p => ptsToU64 p .full pBuf) (ab_add (ab 0) (a := 296) (b := 8) (c := 304) rfl))
  ipm have hplen' consuming [hplen] by
    Entails.of_eq (congrArg (fun p => ptsToU64 p .full (BitVec.ofNat 64 prev.length)) (ab_add (ab 0) (a := 296) (b := 16) (c := 312) rfl))
  have finish221 :
      (ptsToU64 (ab 0 + 296#64) .full (BitVec.ofNat 64 pCap) ∗
        ptsToU64 (ab 0 + 304#64) .full pBuf ∗
        ptsToU64 (ab 0 + 312#64) .full (BitVec.ofNat 64 prev.length) ∗
        (if pCap = 0 then emp else ptsToUninit pBuf (24 * pCap) ∗ m.Block pBuf (24 * pCap)) ∗
        ptsToUninit (ab 0 + 320#64) 344 ∗
        ptsToU64 (ab 0 + 1064#64) .full kpkClonePtr ∗
        ptsToU64 (ab 0 + 1072#64) .full 1568#64 ∗
        ptsToUninit (ab 0 + 1465#64) 1 ∗
        ptsToUninit sretPtr 48 ∗ m.Heap pa sa ∗
        ((ptsToUninit (ab 0 + 1064#64) 16 ∗ ptsToUninit (ab 0 + 1465#64) 1 ∗
          ptsToUninit (ab 0 + 296#64) 368 ∗ PollReadyUnitResultOwn m.Block sretPtr true ∗ m.Heap pa sa) -∗ retPost [])) ⊢
      hsWpBlock pl ctx m pops sops ab retPost tailPost 221
        [.int .w64 sretPtr, .int .w64 pBuf, .int .w64 0#64,
         .int .w64 w4, .int .w64 w2, .int .w64 w1, .int .w64 w3] := by
    ipm enter as [hpcap, hpbuf', hplen', hpbufU, hu320, hkptr, hklen, hu1465', hsret, hheap3, hret]
    v5_ipm_do prog_enter
    hs_step_ops
    have finish223 :
        (ptsToU64 (ab 0 + 296#64) .full (BitVec.ofNat 64 pCap) ∗
          ptsToU64 (ab 0 + 304#64) .full pBuf ∗
          ptsToU64 (ab 0 + 312#64) .full (BitVec.ofNat 64 prev.length) ∗
          ptsToUninit (ab 0 + 320#64) 344 ∗
          ptsToU64 (ab 0 + 1064#64) .full kpkClonePtr ∗
          ptsToU64 (ab 0 + 1072#64) .full 1568#64 ∗
          ptsToUninit (ab 0 + 1465#64) 1 ∗
          ptsToUninit sretPtr 48 ∗ m.Heap pa sa ∗
          ((ptsToUninit (ab 0 + 1064#64) 16 ∗ ptsToUninit (ab 0 + 1465#64) 1 ∗
            ptsToUninit (ab 0 + 296#64) 368 ∗ PollReadyUnitResultOwn m.Block sretPtr true ∗ m.Heap pa sa) -∗ retPost [])) ⊢
        hsWpBlock pl ctx m pops sops ab retPost tailPost 223
          [.int .w64 sretPtr, .int .w64 0#64, .int .w64 w4, .int .w64 w2, .int .w64 w1, .int .w64 w3] := by
      ipm enter as [hpcap, hpbuf', hplen', hu320, hkptr, hklen, hu1465', hsret, hheap4, hret]
      v5_ipm_do prog_enter
      hs_step_ops
      ipm goal apply by hs_blk36_epilogue ab retPost tailPost sretPtr 18446744073709551614#64 w1 w2 w3 w4 0#64
      ipm goal split left [hsret]; · ipm frame
      ipm intro [hsw0, hst40]
      ipm update u296 consuming [hpcap] by u_reclaim8 _ _
      ipm update u304 consuming [hpbuf'] by u_reclaim8 _ _
      ipm update u312 consuming [hplen'] by u_reclaim8 _ _
      ipm update u1064 consuming [hkptr] by u_reclaim8 _ _
      ipm update u1072 consuming [hklen] by u_reclaim8 _ _
      ipm have m1 consuming [u296, u304] by u_merge_ab (ab 0) 296 8 8 304
      ipm have m2 consuming [m1, u312] by u_merge_ab (ab 0) 296 16 8 312
      ipm have hu296 consuming [m2, hu320] by u_merge_ab (ab 0) 296 24 344 320
      ipm have hu1064 consuming [u1064, u1072] by u_merge_ab (ab 0) 1064 8 8 1072
      ipm have hokRes consuming [hsw0, hst40] by
        (show (ptsToU64 sretPtr .full 18446744073709551614#64 ∗
               ptsTo (sretPtr + 8#64) .full (leBytes64 w1 ++ leBytes64 w2 ++ leBytes64 w3 ++ leBytes64 w4 ++ leBytes64 0#64)) ⊢
            PollReadyUnitResultOwn m.Block sretPtr true by
          dsimp only [PollReadyUnitResultOwn]; simp only [↓reduceIte]
          refine Entails.trans ?_ (sepExists_intro _ (leBytes64 w1 ++ leBytes64 w2 ++ leBytes64 w3 ++ leBytes64 w4 ++ leBytes64 0#64))
          rw [pure_eq_emp ⟨hsret48, by simp⟩, emp_sepConj]; exact Entails.rfl)
      ipm goal apply hyp hret; ipm frame
    by_cases hpc0 : pCap = 0
    · subst hpc0
      rw [show (BitVec.ofNat 64 0 == 0#64) = true from rfl]; simp only [↓reduceIte]
      ipm goal apply by finish223; ipm frame
    · have hpne : (BitVec.ofNat 64 pCap == 0#64) = false :=
        Bool.eq_false_iff.mpr fun h => hpc0 ((ofNat64_eq_zero_iff (by omega)).mp h)
      rw [hpne]; simp only [Bool.false_eq_true, ↓reduceIte, hpc0]
      ipm have [hpu, hpblk] from hyp hpbufU
      v5_ipm_do prog_enter
      hs_step_ops
      hs_exec 1, 4, 3, 0, (E.deallocOk pBuf (24 * pCap) pa sa), freeBlockNoRefundSpec, [hpu, hpblk, hheap3] by
        ipm goal split left []
        · ipm goal pure; exact ⟨by have := mul24_bv_eq pCap; bv_omega, hpBufNz⟩
        ipm frame
      ipm intro hheap4
      hs_step_ops
      ipm goal apply by finish223; ipm frame
  v5_ipm_do prog_enter
  hs_step_ops
  cases prev with
  | nil =>
    simp only [List.length_nil, BEq.refl, ↓reduceIte]
    have hpdEq : (if pCap = 0 then emp else
        RustVecU8SliceOwn m.Block pBuf .full [] ∗
          ptsToUninit (pBuf + BitVec.ofNat 64 (24 * 0)) (24 * (pCap - 0)) ∗
          m.Block pBuf (24 * pCap)) =
      (if pCap = 0 then emp else ptsToUninit pBuf (24 * pCap) ∗ m.Block pBuf (24 * pCap)) := by
      by_cases hpc0 : pCap = 0 <;> simp [hpc0, RustVecU8SliceOwn, emp_sepConj]
    ipm have hpdata' consuming [hpdata] by Entails.of_eq hpdEq
    ipm goal apply by finish221; ipm frame
  | cons v rest =>
    have hpcNe : pCap ≠ 0 := by simp at hplenLe; omega
    have hplNe : (BitVec.ofNat 64 (rest.length + 1) == 0#64) = false :=
      Bool.eq_false_iff.mpr fun h => by have := (ofNat64_eq_zero_iff (by simp at hplenLe; omega)).mp h; omega
    rw [show ((v :: rest).length) = rest.length + 1 from rfl, hplNe]
    simp only [Bool.false_eq_true, ↓reduceIte]
    ipm have hpdata' consuming [hpdata] by
      Entails.of_eq (show (if pCap = 0 then emp else
          RustVecU8SliceOwn m.Block pBuf .full (v :: rest) ∗
            ptsToUninit (pBuf + BitVec.ofNat 64 (24 * (rest.length + 1))) (24 * (pCap - (rest.length + 1))) ∗
            m.Block pBuf (24 * pCap)) =
          (RustVecU8SliceOwn m.Block pBuf .full (v :: rest) ∗
           ptsToUninit (pBuf + BitVec.ofNat 64 (24 * (rest.length + 1))) (24 * (pCap - (rest.length + 1))) ∗
           m.Block pBuf (24 * pCap)) by simp [hpcNe])
    ipm have [hsl, hrem, hpblk] from hyp hpdata'
    v5_ipm_do prog_enter
    hs_step_ops
    ipm goal apply by
      hs_blk218_drop_prev_loop E retPost tailPost sretPtr pBuf w4 w2 w1 w3 pa sa rest v pBuf (by simp at hplenLe; omega) (by simp at hplenLe; omega)
    ipm goal split left [hsl]; · ipm frame
    ipm goal split left [hheap2]; · ipm frame
    ipm intro [huUsed, hheap3]
    ipm have huAll consuming [huUsed, hrem] by
      u_merge (p := pBuf) (q := pBuf + BitVec.ofNat 64 (24 * (rest.length + 1)))
        (m := 24 * (rest.length + 1)) (n := 24 * (pCap - (rest.length + 1))) (k := 24 * pCap)
        (by simp at hplenLe; omega) rfl
    ipm goal apply by finish221
    ipm goal split left [hpcap]; · ipm frame
    ipm goal split left [hpbuf']; · ipm frame
    ipm goal split left [hplen']; · ipm frame
    ipm goal split left [huAll, hpblk]; · simp only [hpcNe, ↓reduceIte]; ipm frame
    ipm frame

/-! ## 3. Build `SessionState`, Relocate to `ab 0 + 1120`, & Log Skip (`b154..b156 → b160`) -/

private theorem hs_blk154_to_160_build_reloc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortP : SepProp}
    (E : HsEnv ctx m F K pops sops abortP) {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : HsHab sp0 ab)
    (retPost tailPost : List Val → SepProp)
    (sretPtr kpkClonePtr ctPtr ctLen : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp sendKp : KeyPair)
    (bundle : PreKeyBundleData) (selfS : Bool)
    (ctBs sendRk pqState : List (BitVec 8)) (ck sendCk : ChainKey)
    {pa6 sa6 : Nat}
    (hsrk32 : sendRk.length = 32)
    (hpa6 : 3 * pops.callPhys ≤ pa6) (hsa6 : 3 * pops.callSlots ≤ sa6) :
    (ctx ∗
      ptsToUninit (ab 0) 96 ∗
      ptsToU64 (ab 0 + 96#64) .full ctPtr ∗
      ptsToU64 (ab 0 + 104#64) .full ctLen ∗
      ptsToU64 (ab 0 + 112#64) .full (ab 0 + 1032#64) ∗
      ptsToU64 (ab 0 + 120#64) .full (ab 0 + 968#64) ∗
      BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗
      InitiateParams75c m (ab 0) kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
      ptsToUninit (ab 0 + 1520#64) 736 ∗
      ChainKeyAt (ab 0 + 2256#64) .full ck ∗
      ptsToUninit (ab 0 + 2292#64) 44 ∗
      ChainKeyAt (ab 0 + 2336#64) .full sendCk ∗
      ptsToUninit (ab 0 + 2372#64) 124 ∗
      KeyPairAt (ab 0 + 2496#64) .full sendKp ∗
      ptsToUninit (ab 0 + 2560#64) 1504 ∗
      ptsToU64 (ab 0 + 4064#64) .full 0#64 ∗
      RustVecU8Own m.Block (ab 0 + 4072#64) .full pqState ∗
      ptsToUninit (ab 0 + 4096#64) 3136 ∗
      ptsTo (ab 0 + 7232#64) .full sendRk ∗
      ptsToUninit (ab 0 + 7264#64) 48 ∗
      m.Heap pa6 sa6 ∗
      (∀ₛ (pa7 sa7 : Nat),
        (⌜pa6 - 3 * pops.callPhys ≤ pa7 ∧ sa6 - 3 * pops.callSlots ≤ sa7⌝ ∗
          ptsToUninit (ab 0) 128 ∗
          InitiateParams45a m (ab 0) kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
          SessionStructureOwn m.Block (ab 0 + 1120#64) .full
            (initSd3 ourIk bundle baseKp.publicKey sendKp sendRk ck sendCk pqState ctBs) ∗
          ptsToUninit (ab 0 + 1464#64) 1 ∗
          ptsToU8 (ab 0 + 1465#64) .full 1#8 ∗
          ptsToUninit (ab 0 + 1466#64) 30 ∗
          ptsToUninit (ab 0 + 1520#64) 5792 ∗
          m.Heap pa7 sa7) -∗
        hsWpBlock pl ctx m pops sops ab retPost tailPost 160
          [.int .w64 sretPtr, .int .w64 (ab 0 + 1120#64)])) ⊢
    hsWpBlock pl ctx m pops sops ab retPost tailPost 154
      [.int .w64 sretPtr, .int .w64 (ab 0 + 7312#64), .int .w64 (ab 0 + 840#64),
       .int .w64 (ab 0 + 904#64), .int .w64 (ab 0 + 7232#64)] := by
  ipm enter as [hctx, hu0_96, hctPtr, hctLenS, h112, h120, hboxCt, hparams,
    hu1520, hck, hu2292, hsendCk, hu2372, hsendKp, hu2560, htag0, hpqVec, hu4096, hsendRk, hu7264, hheap6, hcont]
  -- Relocate pqState vec (24B @ 4072 → 7264)
  ipm have hrelPq consuming [hpqVec] by
    reloc_vecU8 m.Block .full pqState (ab 0 + 4072#64) (ab 0 + 7264#64) (ab0_bound hab (by omega))
  ipm have ⟨pure pqBs, pure hpq24, hpqPts, hpqW⟩ from hyp hrelPq
  ipm have [hpq0, hpq8] consuming [hpqPts] by
    Entails.of_eq (show ptsTo (ab 0 + 4072#64) .full pqBs =
        (ptsToU64 (ab 0 + 4072#64) .full (word64OfBytesLE pqBs 0) ∗
         ptsToU128 (ab 0 + 4080#64) .full (word128OfBytesLE (pqBs.drop 8) 0)) by
      have hsp := split_ptsTo_word64 (ab 0 + 4072#64) (n := 16) hpq24
      rw [hsp, ab_add (ab 0) (a := 4072) (b := 8) (c := 4080) rfl,
          split_ptsTo_word128 (ab 0 + 4080#64) (n := 0) (by simp [hpq24]),
          show (pqBs.drop 8).drop 16 = [] by simp [List.drop_drop, hpq24], ptsTo_nil, sepConj_emp])
  -- Split 7264..7312 into 8 + 16 + 24, and 4096..7232 into 4096..5632 (1536) + 5632..5976 (344) + 5976..7232 (1256)
  ipm have [hu7264_8, hu7272] consuming [hu7264] by u_split_ab (ab 0) 7264 8 40 7272
  ipm have [hu7272_16, hu7288_24] consuming [hu7272] by u_split_ab (ab 0) 7272 16 24 7288
  ipm have [hu4096_1536, hu5632] consuming [hu4096] by u_split_ab (ab 0) 4096 1536 1600 5632
  ipm have [hu5632_344, hu5976_1256] consuming [hu5632] by u_split_ab (ab 0) 5632 344 1256 5976
  -- Borrow keys from InitiateParams75c
  ipm have [[hourIk, hbasePub, htheirIk, hspkPub], hparamsW] consuming [hparams] by
    params75c_build_keys_lens m (ab 0) kpkClonePtr ourIk ourIdSk baseKp bundle selfS
  -- Enter b154 and step up to Op.call 25 18 (SessionState::new)
  v5_ipm_do prog_enter
  hs_step_ops
  -- Fold RustVecU8Own @ 7264 from stores H1 (7264) and H (7272)
  ipm have hpq7264_0 consuming [H1] by Entails.of_eq (enc64_to_u64 _ _)
  ipm have hpq7264_8 consuming [H] by Entails.of_eq (enc128_to_u128 _ _)
  ipm have hpq7264_pts consuming [hpq7264_0, hpq7264_8] by
    Entails.of_eq (show (ptsToU64 (ab 0 + 7264#64) .full (word64OfBytesLE pqBs 0) ∗
          ptsToU128 (ab 0 + 7272#64) .full (word128OfBytesLE (pqBs.drop 8) 0)) =
        ptsTo (ab 0 + 7264#64) .full pqBs by
      have hsp := split_ptsTo_word64 (ab 0 + 7264#64) (n := 16) hpq24
      rw [hsp, ab_add (ab 0) (a := 7264) (b := 8) (c := 7272) rfl,
          split_ptsTo_word128 (ab 0 + 7272#64) (n := 0) (by simp [hpq24]),
          show (pqBs.drop 8).drop 16 = [] by simp [List.drop_drop, hpq24], ptsTo_nil, sepConj_emp])
  ipm have hpq7264 consuming [hpqW, hpq7264_pts] by sepImp_mp _ _
  -- Reclaim 4064..4096 right before Op.call 25 18 (absorbs |==>!)
  ipm update u4064 consuming [htag0] by u_reclaim8 _ _
  ipm update u4072 consuming [hpq0] by u_reclaim8 _ _
  ipm update u4080 consuming [hpq8] by u_reclaim16 _ _
  ipm have m4064_a consuming [u4064, u4072] by u_merge_ab (ab 0) 4064 8 8 4072
  ipm have hu4064_32 consuming [m4064_a, u4080] by u_merge_ab (ab 0) 4064 16 16 4080
  ipm have hu4064_1568 consuming [hu4064_32, hu4096_1536] by u_merge_ab (ab 0) 4064 32 1536 4096
  ipm have [hu4064_344, hu4408_1224] consuming [hu4064_1568] by u_split_ab (ab 0) 4064 344 1224 4408
  -- Call 1: SessionState::new (sym 25 cc 18, sret 5632, 6 args)
  have h5632_al8 : (ab 0 + 5632#64).toNat % 8 = 0 := ab0_mod8 hab (by decide) (by omega)
  have h5632_344 : (ab 0 + 5632#64).toNat + 344 ≤ 2 ^ 64 := ab0_bound hab (by omega)
  have h4064_al8 : (ab 0 + 4064#64).toNat % 8 = 0 := ab0_mod8 hab (by decide) (by omega)
  have h4064_344 : (ab 0 + 4064#64).toNat + 344 ≤ 2 ^ 64 := ab0_bound hab (by omega)
  hs_sret 25, 18, 6,
    (E.hproto.session_state_new_ok (ab 0 + 5632#64) (ab 0 + 840#64) (ab 0 + 968#64) (ab 0 + 7232#64)
      (ab 0 + 904#64) (ab 0 + 7264#64) .full .full .full .full 4#8 ourIk bundle.identityKey sendRk baseKp.publicKey pqState pa6 sa6),
    sessionStateNewSpec, [hu5632_344, hourIk, htheirIk, hsendRk, hbasePub, hpq7264, hheap6] by
    ipm goal split left []
    · ipm goal pure
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsrk32, ab0_bound hab (by omega), h5632_al8, h5632_344, by omega, by omega⟩
    ipm frame
  ipm intro hnew_post
  ipm have ⟨pure pa6a, pure sa6a, pure hP6a, hss1, hourIk', htheirIk', hsendRk', hbasePub', hu7264_24, hheap6a⟩ from hyp hnew_post
  rcases hP6a with ⟨hpa6a, hsa6a⟩
  hs_step_ops
  -- Call 2: SessionState::with_receiver_chain (sym 26 cc 17, sret 4064, 3 args)
  let sd1 := protoSessionNew 4#8 ourIk bundle.identityKey sendRk baseKp.publicKey pqState
  let chRecv : ProtoChainData :=
    { senderRatchetKey := bundle.signedPreKeyPublic.serialize
      senderRatchetKeyPrivate := [], messageKeys := [], chainKey := some (.ofChainKey ck) }
  let chSend : ProtoChainData :=
    { senderRatchetKey := sendKp.publicKey.serialize
      senderRatchetKeyPrivate := sendKp.privateKey.bytes.toList
      messageKeys := [], chainKey := some (.ofChainKey sendCk) }
  let sd2 : ProtoSessionData := { sd1 with receiverChains := [chRecv] }
  let sd2s : ProtoSessionData := { sd2 with senderChain := some chSend }
  hs_sret 26, 17, 3,
    (E.hproto.session_state_with_recv_ok (ab 0 + 4064#64) (ab 0 + 5632#64) (ab 0 + 1032#64) (ab 0 + 2256#64)
      .full .full sd1 bundle.signedPreKeyPublic ck pa6a sa6a),
    sessionStateWithReceiverChainSpec, [hu4064_344, hss1, hspkPub, hck, hheap6a] by
    ipm goal split left []
    · ipm goal pure; exact ⟨rfl, rfl, rfl, rfl, by simp [sd1, protoSessionNew], h4064_al8, h4064_344, by omega, by omega⟩
    ipm frame
  ipm intro hrecv_post
  ipm have ⟨pure pa6b, pure sa6b, pure hP6b, hss2_raw, hu5632_344', hspkPub', hck', hheap6b⟩ from hyp hrecv_post
  rcases hP6b with ⟨hpa6b, hsa6b⟩
  ipm have hss2 consuming [hss2_raw] by
    Entails.of_eq (show SessionStructureOwn m.Block (ab 0 + 4064#64) .full _ =
        SessionStructureOwn m.Block (ab 0 + 4064#64) .full sd2 by rfl)
  hs_step_ops
  -- Call 3: SessionState::with_sender_chain (sym 27 cc 17, sret 5632, 3 args)
  hs_sret 27, 17, 3,
    (E.hproto.session_state_with_send_ok (ab 0 + 5632#64) (ab 0 + 4064#64) (ab 0 + 2496#64) (ab 0 + 2336#64)
      .full .full sd2 sendKp sendCk pa6b sa6b),
    sessionStateWithSenderChainSpec, [hu5632_344', hss2, hsendKp, hsendCk, hheap6b] by
    ipm goal split left []
    · ipm goal pure; exact ⟨rfl, rfl, rfl, rfl, h5632_al8, h5632_344, by omega, by omega⟩
    ipm frame
  ipm intro hsend_post
  ipm have ⟨pure pa7, pure sa7, pure hP7, hss3, hu4064_344', hsendKp', hsendCk', hheap7⟩ from hyp hsend_post
  rcases hP7 with ⟨hpa7, hsa7⟩
  hs_step_ops
  -- Call 4: SessionState::set_kyber_ciphertext (sym 28 cc 4, 3 args, 0 rets)
  hs_exec 28, 4, 3, 0,
    (E.hproto.session_state_set_kyber_ct_ok (ab 0 + 5632#64) sd2s (8#8 :: ctBs) pa7 sa7),
    setKyberCiphertextSpec, [hss3, hboxCt, hheap7] by
    ipm goal split left []; · ipm goal pure; rfl
    ipm frame
  ipm intro [hss4_raw, hheap7']
  -- Normalize ProtoSessionData to initSd3
  ipm have hss4 consuming [hss4_raw] by
    Entails.of_eq (show SessionStructureOwn m.Block (ab 0 + 5632#64) .full _ =
        SessionStructureOwn m.Block (ab 0 + 5632#64) .full (initSd3 ourIk bundle baseKp.publicKey sendKp sendRk ck sendCk pqState ctBs) by
      congr 1)
  -- Restore InitiateParams75c and split into InitiateParams45a + 1120..1496 (376 B)
  ipm have hparams' consuming [hparamsW, hourIk', hbasePub', htheirIk', hspkPub'] by sepImp_mp _ _
  ipm have [hparams45a, hu1120_376] consuming [hparams'] by
    Entails.of_eq (initiateParams75c_to_45a m (ab 0) kpkClonePtr ourIk ourIdSk baseKp bundle selfS)
  ipm have [hu1120_56, hu1176_320] consuming [hu1120_376] by u_split_ab (ab 0) 1120 56 320 1176
  ipm have [hu1120_8, hu1128] consuming [hu1120_56] by u_split_ab (ab 0) 1120 8 48 1128
  ipm have [hu1128_8, hu1136] consuming [hu1128] by u_split_ab (ab 0) 1128 8 40 1136
  ipm have [hu1136_8, hu1144] consuming [hu1136] by u_split_ab (ab 0) 1136 8 32 1144
  ipm have [hu1144_8, hu1152] consuming [hu1144] by u_split_ab (ab 0) 1144 8 24 1152
  ipm have [hu1152_8, hu1160] consuming [hu1152] by u_split_ab (ab 0) 1152 8 16 1160
  ipm have [hu1160_8, hu1168_8] consuming [hu1160] by u_split_ab (ab 0) 1160 8 8 1168
  ipm have [hu1176_288, hu1464_32] consuming [hu1176_320] by u_split_ab (ab 0) 1176 288 32 1464
  ipm have [hu1464_1, hu1465] consuming [hu1464_32] by u_split_ab (ab 0) 1464 1 31 1465
  ipm have [hu1465_1, hu1466_30] consuming [hu1465] by u_split_ab (ab 0) 1465 1 30 1466
  -- Relocate SessionStructureOwn @ 5632 → 1120
  ipm have hrelSS consuming [hss4] by
    relocHead_sessionStructure m.Block (initSd3 ourIk bundle baseKp.publicKey sendKp sendRk ck sendCk pqState ctBs)
      (ab 0 + 5632#64) (ab 0 + 1120#64) (ab0_bound hab (by omega))
  ipm have ⟨pure w0, pure bs336, pure hw0P, hw0p, hbs336, hssW⟩ from hyp hrelSS
  ipm have [hw1, hw2, hw3, hw4, hw5, hw6, hbs288] consuming [hbs336] by
    Entails.of_eq ((congrArg (fun p => ptsTo p .full bs336) (ab_add (ab 0) (a := 5632) (b := 8) (c := 5640) rfl)).trans
      (split_reloc_5632_336 (ab 0) hw0P.2))
  -- Step b154 tail (load w0) → enter b155 → memcpy(1904, 5688, 288) → b156
  hs_step_ops
  v5_ipm_do prog_enter
  hs_step_ops
  ipm have [hu1520_384, hu1904] consuming [hu1520] by u_split_ab (ab 0) 1520 384 352 1904
  ipm have [hu1904_288, hu2192_64] consuming [hu1904] by u_split_ab (ab 0) 1904 288 64 2192
  have hbs288Len : (bs336.drop 48).length = 288 := by simp [hw0P.2]
  hs_exec 6, 10, 3, 1, (E.memcpyOk .full (bs336.drop 48)), memcpyUninitSpec, [hu1904_288, hbs288] by
    rw [show (288#64).toNat = 288 from rfl]
    ipm goal split left []; · ipm goal pure; exact ⟨hbs288Len, ab0_bound hab (by omega), ab0_bound hab (by omega)⟩
    ipm frame
  ipm intro _; ipm intro [h1904_288, hbs288', pure _]
  hs_step_ops
  have hw0Ne : w0 + 1#64 ≠ 0#64 := neg1_add1_ne_zero_iff hw0P.1.1
  rw [beq_eq_false_iff_ne.mpr hw0Ne]; simp only [Bool.false_eq_true, ↓reduceIte]
  -- Enter b156: memcpy(1176, 1904, 288), store w0..w6 @ 1120..1168, store 1#8 @ 1465, load maxLog = 0#64 → b160
  v5_ipm_do prog_enter
  hs_step_ops
  hs_exec 6, 10, 3, 1, (E.memcpyOk .full (bs336.drop 48)), memcpyUninitSpec, [hu1176_288, h1904_288] by
    rw [show (288#64).toNat = 288 from rfl]
    ipm goal split left []; · ipm goal pure; exact ⟨hbs288Len, ab0_bound hab (by omega), ab0_bound hab (by omega)⟩
    ipm frame
  ipm intro _; ipm intro [h1176_288, h1904_288', pure _]
  -- Extract MaxLogOffCtx (ptsToU64 (pl.symAddr maxLogLevelFilterSym) .discarded 0#64)
  ipm have [hctx, hlog0, hu0_96] consuming [hctx, hu0_96] by
    ctx_to_spatial (Entails.trans E.hproto.maxLogOff
      (by dsimp only [LibsignalBinary.Proofs.Protocol.DefsSpecsWire.MaxLogOffCtx]; exact Entails.rfl))
  hs_step_ops
  rw [show ((progArch arm64V4Arch LeakModel.erased MidProg.empty (hsEnvCtx pl ctx m pops sops) {} fun o _ => onExit o).symAddr
      (hsEnvCtx pl ctx m pops sops) 29) = pl.symAddr maxLogLevelFilterSym from hsSymAddr_29 pl]
  hs_step_ops
  -- Fold SessionStructureOwn @ 1120 from stores H1111111 (1120), H11111 (1128), H1111 (1136), H111 (1144), H11 (1152), H1 (1160), H (1168), and flag H111111 (1465)
  ipm have h1120_w0 consuming [H1111111] by Entails.of_eq (enc64_to_u64 _ _)
  ipm have h1465_1 consuming [H111111] by Entails.of_eq (enc8_to_u8 _ _)
  ipm have h1128_w1 consuming [H11111] by Entails.of_eq (enc64_to_u64 _ _)
  ipm have h1136_w2 consuming [H1111] by Entails.of_eq (enc64_to_u64 _ _)
  ipm have h1144_w3 consuming [H111] by Entails.of_eq (enc64_to_u64 _ _)
  ipm have h1152_w4 consuming [H11] by Entails.of_eq (enc64_to_u64 _ _)
  ipm have h1160_w5 consuming [H1] by Entails.of_eq (enc64_to_u64 _ _)
  ipm have h1168_w6 consuming [H] by Entails.of_eq (enc64_to_u64 _ _)
  ipm have h1128_336 consuming [h1128_w1, h1136_w2, h1144_w3, h1152_w4, h1160_w5, h1168_w6, h1176_288] by
    Entails.of_eq (pack_reloc_1120_336 (ab 0) hw0P.2)
  ipm have h1128_336' consuming [h1128_336] by
    Entails.of_eq (congrArg (fun p => ptsTo p .full bs336) (ab_add (ab 0) (a := 1120) (b := 8) (c := 1128) rfl).symm)
  ipm have hss1120 consuming [hssW, h1120_w0, h1128_336'] by sepImp_mp _ _
  -- Reclaim 96..128 & 1520..7312 at load-headed b160!
  have : AtomSep.IPM.ElimBupd (hsWpBlock pl ctx m pops sops ab retPost tailPost 160
      [.int .w64 sretPtr, .int .w64 (ab 0 + 1120#64)]) :=
    hs_wpBlock_elimBupd_of_pures_load [(.allocaAddr 0 256, [])] .w64 0 _ (by rfl) (by rfl)
  ipm update u96 consuming [hctPtr] by u_reclaim8 _ _
  ipm update u104 consuming [hctLenS] by u_reclaim8 _ _
  ipm update u112 consuming [h112] by u_reclaim8 _ _
  ipm update u120 consuming [h120] by u_reclaim8 _ _
  ipm have r0 consuming [hu0_96, u96] by u_merge (k := 104) (m := 96) (n := 8) rfl rfl
  ipm have r1 consuming [r0, u104] by u_merge (k := 112) (m := 104) (n := 8) rfl rfl
  ipm have r2 consuming [r1, u112] by u_merge (k := 120) (m := 112) (n := 8) rfl rfl
  ipm have hu0_128 consuming [r2, u120] by u_merge (k := 128) (m := 120) (n := 8) rfl rfl
  ipm update u1904 consuming [h1904_288'] by ptsTo_reclaim_len 288 hbs288Len
  ipm update uck consuming [hck'] by reclaim_chainKey _ _
  ipm update usck consuming [hsendCk'] by reclaim_chainKey _ _
  ipm update uskp consuming [hsendKp'] by reclaim_keyPair _ _
  ipm update uw0 consuming [hw0p] by u_reclaim8 _ _
  ipm update uw1 consuming [hw1] by u_reclaim8 _ _
  ipm update uw2 consuming [hw2] by u_reclaim8 _ _
  ipm update uw3 consuming [hw3] by u_reclaim8 _ _
  ipm update uw4 consuming [hw4] by u_reclaim8 _ _
  ipm update uw5 consuming [hw5] by u_reclaim8 _ _
  ipm update uw6 consuming [hw6] by u_reclaim8 _ _
  ipm update u5688 consuming [hbs288'] by ptsTo_reclaim_len 288 hbs288Len
  ipm update usrk consuming [hsendRk'] by ptsTo_reclaim_len 32 hsrk32
  ipm have m1 consuming [hu1520_384, u1904] by u_merge_ab (ab 0) 1520 384 288 1904
  ipm have m2 consuming [m1, hu2192_64] by u_merge_ab (ab 0) 1520 672 64 2192
  ipm have m3 consuming [m2, uck] by u_merge_ab (ab 0) 1520 736 36 2256
  ipm have m4 consuming [m3, hu2292] by u_merge_ab (ab 0) 1520 772 44 2292
  ipm have m5 consuming [m4, usck] by u_merge_ab (ab 0) 1520 816 36 2336
  ipm have m6 consuming [m5, hu2372] by u_merge_ab (ab 0) 1520 852 124 2372
  ipm have m7 consuming [m6, uskp] by u_merge_ab (ab 0) 1520 976 64 2496
  ipm have m8 consuming [m7, hu2560] by u_merge_ab (ab 0) 1520 1040 1504 2560
  ipm have m9 consuming [m8, hu4064_344'] by u_merge_ab (ab 0) 1520 2544 344 4064
  ipm have m10 consuming [m9, hu4408_1224] by u_merge_ab (ab 0) 1520 2888 1224 4408
  ipm have m11 consuming [m10, uw0] by u_merge_ab (ab 0) 1520 4112 8 5632
  ipm have m12 consuming [m11, uw1] by u_merge_ab (ab 0) 1520 4120 8 5640
  ipm have m13 consuming [m12, uw2] by u_merge_ab (ab 0) 1520 4128 8 5648
  ipm have m14 consuming [m13, uw3] by u_merge_ab (ab 0) 1520 4136 8 5656
  ipm have m15 consuming [m14, uw4] by u_merge_ab (ab 0) 1520 4144 8 5664
  ipm have m16 consuming [m15, uw5] by u_merge_ab (ab 0) 1520 4152 8 5672
  ipm have m17 consuming [m16, uw6] by u_merge_ab (ab 0) 1520 4160 8 5680
  ipm have m18 consuming [m17, u5688] by u_merge_ab (ab 0) 1520 4168 288 5688
  ipm have m19 consuming [m18, hu5976_1256] by u_merge_ab (ab 0) 1520 4456 1256 5976
  ipm have m20 consuming [m19, usrk] by u_merge_ab (ab 0) 1520 5712 32 7232
  ipm have m21 consuming [m20, hu7264_24] by u_merge_ab (ab 0) 1520 5744 24 7264
  ipm have hu1520_5792 consuming [m21, hu7288_24] by u_merge_ab (ab 0) 1520 5768 24 7288
  ipm have hcont' consuming [hcont] by sepForall2_elim pa7 sa7
  ipm goal apply hyp hcont'
  ipm goal split left []; · ipm goal pure; exact ⟨by omega, by omega⟩
  ipm frame

/-! ## 4. Unack PreKey + `get_local_registration_id` Poll (`b160`, `b180..b184 → b185` or `b215`) -/

private theorem hs_blk160_unack_get_reg {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortP : SepProp}
    (E : HsEnv ctx m F K pops sops abortP) {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : HsHab sp0 ab)
    (retPost tailPost : List Val → SepProp)
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr : BitVec 64)
    {dqB dqFs : Dfrac} (tree : FsTree) (chIdOwn : DirChanges)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp sendKp : KeyPair)
    (bundle : PreKeyBundleData) (selfS : Bool)
    (ctBs sendRk pqState : List (BitVec 8)) (ck sendCk : ChainKey)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    {pa7 sa7 : Nat}
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hkpkLen : bundle.kyberPreKeyPublicRaw.length = 1568)
    (hunack : pops.allowSetUnack)
    (hvalidReg : DirValidRead tree [] chIdOwn regIdFileBytes)
    (hpa7 : pops.callPhys + 140000 + sops.pollPhys ≤ pa7)
    (hsa7 : pops.callSlots + 32 + sops.pollSlots ≤ sa7)
    [∀ rv, AtomSep.IPM.ElimBupd (retPost rv)] :
    let sdPre := initPreRegSessionState ourIk bundle baseKp.publicKey sendKp sendRk ck sendCk pqState ctBs
    (ctx ∗
      ptsToUninit (ab 0) 128 ∗
      InitiateLocals pl (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr ∗
      SessionRecordRawOwn m.Block (ab 0 + 296#64) .full prev curr ∗
      InitiateParams45a m (ab 0) kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
      SessionStructureOwn m.Block (ab 0 + 1120#64) .full
        (initSd3 ourIk bundle baseKp.publicKey sendKp sendRk ck sendCk pqState ctBs) ∗
      ptsToUninit (ab 0 + 1464#64) 1 ∗
      ptsToU8 (ab 0 + 1465#64) .full 1#8 ∗
      ptsToUninit (ab 0 + 1466#64) 30 ∗
      InitiateWakerSlots pl (ab 0) ∗
      ptsToUninit (ab 0 + 1520#64) 5792 ∗
      PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
      DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
      openatCap ∗ fsTreeOwn dqFs tree ∗
      ptsToUninit sretPtr 48 ∗ m.Heap pa7 sa7 ∗
      (match evalGetLocalRegId tree.entries chIdOwn with
       | none =>
         ∀ₛ (pa9 sa9 : Nat),
           (⌜pa7 - (pops.callPhys + 140000 + sops.pollPhys) ≤ pa9 ∧
             sa7 - (pops.callSlots + 32 + sops.pollSlots) ≤ sa9⌝ ∗
             ctx ∗ ptsToUninit (ab 0) 7312 ∗ PollReadyUnitResultOwn m.Block sretPtr false ∗
             PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
             DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
             openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa9 sa9) -∗
           retPost []
       | some localRegId =>
         ∀ₛ (wReg : BitVec 64) (pa9 sa9 : Nat),
           (⌜wReg.truncate 32 = localRegId ∧
             pa7 - (pops.callPhys + 140000 + sops.pollPhys) ≤ pa9 ∧
             sa7 - (pops.callSlots + 32 + sops.pollSlots) ≤ sa9⌝ ∗
             ctx ∗
             ptsToUninit (ab 0) 128 ∗
             InitiateLocals pl (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr ∗
             SessionRecordRawOwn m.Block (ab 0 + 296#64) .full prev curr ∗
             InitiateParams45a m (ab 0) kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
             SessionStructureOwn m.Block (ab 0 + 1120#64) .full sdPre ∗
             ptsToUninit (ab 0 + 1464#64) 1 ∗
             ptsToU8 (ab 0 + 1465#64) .full 1#8 ∗
             ptsToUninit (ab 0 + 1466#64) 6 ∗
             ptsToU64 (ab 0 + 1472#64) .full (ab 0 + 1120#64) ∗
             ptsToUninit (ab 0 + 1480#64) 16 ∗
             InitiateWakerSlots pl (ab 0) ∗
             ptsToUninit (ab 0 + 1520#64) 5792 ∗
             PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
             DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
             openatCap ∗ fsTreeOwn dqFs tree ∗
             ptsToUninit sretPtr 48 ∗ m.Heap pa9 sa9) -∗
           hsWpBlock pl ctx m pops sops ab retPost tailPost 185
             [.int .w64 sretPtr, .int .w64 (ab 0 + 1120#64), .int .w64 wReg])) ⊢
    hsWpBlock pl ctx m pops sops ab retPost tailPost 160
      [.int .w64 sretPtr, .int .w64 (ab 0 + 1120#64)] := by
  dsimp only
  ipm enter as [hctx, hu0_128, hloc, hsr, hparams, hss3, hu1464_1, hflag1, hu1466_30, hwk, hu1520_5792,
    hbundle, hidOwn, hopen, hfs, hsret, hheap7, hcont]
  -- Unroll locals, borrow preKeyId/basePub from params45a, borrow spkId/kpkId from bundle
  ipm have [[hremL, hsessL, hsessVtL, hidL, hidVtL, hbunL, h264L, h272L, h288L], hlocW] consuming [hloc] by
    locals_lens pl (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr
  ipm have [[hopk, hbasePub], hparamsW] consuming [hparams] by
    params45a_unack_lens m (ab 0) kpkClonePtr ourIk ourIdSk baseKp bundle selfS
  ipm have ⟨pure wNone, hopk0, hopk4, hopkW⟩ consuming [hopk] by
    optPreKeyIdAt_as_u32_pair (ab 0 + 768#64) .full bundle.preKeyId
  ipm have hopk4' consuming [hopk4] by
    Entails.of_eq (congrArg (fun p => ptsToU32 p .full _) (ab_add (ab 0) (a := 768) (b := 4) (c := 772) rfl))
  ipm have [pure hbunBnd, [hspkId, hkpkId, hbik, hremReg], hbunW] consuming [hbundle] by
    preKeyBundleOwn_ids_reg_ik_lens m.Block bundlePtr dqB bundle
  -- Step b160 up to Op.call 37 19 (set_unacknowledged_pre_key_message)
  v5_ipm_do prog_enter
  hs_step_ops
  hs_exec 37, 19, 7, 0,
    (E.hproto.session_state_set_unack_prekey_ok hunack (ab 0 + 1120#64) (ab 0 + 664#64) .full
      (initSd3 ourIk bundle baseKp.publicKey sendKp sendRk ck sendCk pqState ctBs)
      bundle.preKeyId bundle.signedPreKeyId baseKp.publicKey 0#64 0#32 pa7 sa7 (by decide)),
    sessionStateSetUnackPreKeyMsgSpec, [hss3, hbasePub, hheap7] by
    ipm goal split left []
    · ipm goal pure
      refine ⟨rfl, ?_, by bv_omega, rfl, rfl, by decide, by decide, by decide, by omega, by omega⟩
      cases bundle.preKeyId with
      | none => rfl
      | some id => exact ⟨rfl, by bv_omega⟩
    ipm frame
  ipm intro ⟨pure pa8, pure sa8, pure hP8, hss4, hbasePub', hheap8⟩
  rcases hP8 with ⟨hpa8, hsa8⟩
  -- Restore optPreKeyId & params45a
  ipm have hopk4'' consuming [hopk4'] by
    Entails.of_eq (congrArg (fun p => ptsToU32 p .full _) (ab_add (ab 0) (a := 768) (b := 4) (c := 772) rfl).symm)
  ipm have hopk' consuming [hopkW, hopk0, hopk4''] by sepImp_mp _ _
  ipm have hparams' consuming [hparamsW, hopk', hbasePub'] by sepImp_mp _ _
  -- Step to Op.call 38 20 (set_unacknowledged_kyber_pre_key_id)
  let ppk : ProtoPendingPreKeyData :=
    { baseKey := baseKp.publicKey.serialize, preKeyId := bundle.preKeyId,
      timestamp := 0#64, signedPreKeyId := bundle.signedPreKeyId }
  let sd4 : ProtoSessionData :=
    { initSd3 ourIk bundle baseKp.publicKey sendKp sendRk ck sendCk pqState ctBs with pendingPreKey := some ppk }
  hs_step_ops
  hs_exec 38, 20, 2, 0,
    (E.hproto.session_state_set_unack_kyber_ok hunack (ab 0 + 1120#64) sd4
      { ciphertext := 8#8 :: ctBs, preKeyId := 0xffffffff#32 } bundle.kyberPreKeyId),
    setUnackKyberPreKeyIdSpec, [hss4] by
    ipm goal split left []; · ipm goal pure; exact ⟨rfl, by bv_omega, rfl⟩
    ipm frame
  ipm intro hssPre_raw
  ipm have hssPre consuming [hssPre_raw] by
    Entails.of_eq (show SessionStructureOwn m.Block (ab 0 + 1120#64) .full _ =
        SessionStructureOwn m.Block (ab 0 + 1120#64) .full (initPreRegSessionState ourIk bundle baseKp.publicKey sendKp sendRk ck sendCk pqState ctBs) by
      congr 1)
  -- Restore bundle
  ipm have hbundle' consuming [hbunW, hspkId, hkpkId, hbik, hremReg] by sepImp_mp _ _
  -- Split 1466..1496 into 6 + 8 (1472) + 8 (1480) + 8 (1488), and 1520..7312 into 1520..5632 (4112) + 5632..5680 (48) + 5680..7312 (1632)
  ipm have [hu1466_6, hu1472] consuming [hu1466_30] by u_split_ab (ab 0) 1466 6 24 1472
  ipm have [hu1472_8, hu1480] consuming [hu1472] by u_split_ab (ab 0) 1472 8 16 1480
  ipm have [hu1480_8, hu1488_8] consuming [hu1480] by u_split_ab (ab 0) 1480 8 8 1488
  ipm have [hu1520_4112, hu5632] consuming [hu1520_5792] by u_split_ab (ab 0) 1520 4112 1680 5632
  ipm have [hu5632_48, hu5680_1632] consuming [hu5632] by u_split_ab (ab 0) 5632 48 1632 5680
  -- Extract idVt[32] (get_local_registration_id) and fut vtable
  ipm have [hctx, [pure _, hidVt32], hu0_128] consuming [hctx, hu0_128] by ctx_to_spatial (vt_slot_get_local_reg E.hctx)
  ipm have [hctx, [pure hvtP, hvt0, hvt8, hvt16, hvt24], hu0_128] consuming [hctx, hu0_128] by
    ctx_to_spatial (Entails.trans E.hs.vt_get_local_reg (by dsimp only [DynFutureVtableLoaded]; exact Entails.rfl))
  -- Step through idVt[32] load to callInd 0 13 (get_local_registration_id)
  hs_step_ops
  have h16p : mallocPhysCost 16 ≤ 140000 := by decide
  have h16s : mallocSlotsCost 16 ≤ 32 := mallocSlotsCost_le_32 16
  have hmp16 : mallocPhysCost 16 ≤ pa8 := by omega
  have hms16 : mallocSlotsCost 16 ≤ sa8 := by omega
  hs_ind 13, 1, 2, (E.hs.get_local_reg_ok idPtr pa8 sa8), getLocalRegistrationIdSpec, [hheap8] by
    ipm goal split left []; · ipm goal pure; exact ⟨rfl, hmp16, hms16⟩
    ipm frame
  ipm intro futPtr; ipm intro futVt; ipm intro [pure hfutVtEq, hfutBox, hheap8a]
  subst hfutVtEq
  -- Step to callInd 1 2 (poll_get_local_reg_ok, sret 5632)
  hs_step_ops
  have hpa8a : sops.pollPhys ≤ pa8 - mallocPhysCost 16 := by omega
  have hsa8a : sops.pollSlots ≤ sa8 - mallocSlotsCost 16 := by omega
  hs_ind_sret 2, 2,
    (E.hs.poll_get_local_reg_ok (ab 0 + 5632#64) futPtr idPtr .full dqFs tree chIdOwn
      (pa8 - mallocPhysCost 16) (sa8 - mallocSlotsCost 16)),
    getLocalRegistrationIdPollSpec, [hu5632_48, hfutBox, hidOwn, hopen, hfs, hheap8a] by
    ipm goal split left []
    · ipm goal pure; exact ⟨rfl, rfl, ab0_mod8 hab (by decide) (by omega), ab0_bound hab (by omega), hvalidReg, hpa8a, hsa8a⟩
    ipm frame
  ipm intro ⟨pure pa9, pure sa9, pure hP9, hpollRes, hfutBox1, hidOwn', hopen', hfs', hheap9⟩
  rcases hP9 with ⟨hpa9, hsa9⟩
  -- Restore InitiateLocals
  ipm have hloc' consuming [hlocW, hremL, hsessL, hsessVtL, hidL, hidVtL, hbunL, h264L, h272L, h288L] by sepImp_mp _ _
  -- Helper for b180..b184 future drop (shared by both none and some; keeps 1472 live for b185!)
  have hdrop180 : ∀ (w0 w1 w2 w3 w4 w5 : BitVec 64),
      (ptsToU64 (pl.atomAddr getLocalRegistrationIdFutVtAtom.id) .discarded (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id) ∗
       ptsToU64 (pl.atomAddr getLocalRegistrationIdFutVtAtom.id + 8#64) .discarded 16#64 ∗
       ptsToU64 (pl.atomAddr getLocalRegistrationIdFutVtAtom.id + 16#64) .discarded 8#64 ∗
       ptsToU64 (ab 0 + 5640#64) .full w1 ∗
       ptsToU64 (ab 0 + 5648#64) .full w2 ∗
       ptsToU64 (ab 0 + 5656#64) .full w3 ∗
       ptsToU64 (ab 0 + 5664#64) .full w4 ∗
       ptsToU64 (ab 0 + 5672#64) .full w5 ∗
       ptsToU64 (ab 0 + 5632#64) .full w0 ∗
       ptsTo (ab 0 + 1480#64) .full (Val.encodeLE .w64 (.int .w64 futPtr)) ∗
       ptsTo (ab 0 + 1488#64) .full (Val.encodeLE .w64 (.int .w64 (pl.atomAddr getLocalRegistrationIdFutVtAtom.id))) ∗
       BoxedFuture16SelfOwn m.Block futPtr idPtr 1#8 ∗
       m.Heap pa9 sa9 ∗
       ((ptsToUninit (ab 0 + 1480#64) 16 ∗ ptsToUninit (ab 0 + 5632#64) 48 ∗ m.Heap pa9 sa9) -∗
         hsWpBlock pl ctx m pops sops ab retPost tailPost 184
           [.int .w64 sretPtr, .int .w64 w0, .int .w64 (ab 0 + 1120#64),
            .int .w64 w5, .int .w64 w4, .int .w64 w2, .int .w64 w1, .int .w64 w3])) ⊢
      hsWpBlock pl ctx m pops sops ab retPost tailPost 180
        [.int .w64 sretPtr, .int .w64 w0, .int .w64 (ab 0 + 1120#64)] := by
    intro w0 w1 w2 w3 w4 w5
    ipm enter as [hvt0', hvt8', hvt16', hw1, hw2, hw3, hw4, hw5, hw0, h1480, h1488, hfut1, hheap9', hk184]
    v5_ipm_do prog_enter
    hs_step_ops
    have h182 :
        (ptsToU64 (pl.atomAddr getLocalRegistrationIdFutVtAtom.id + 8#64) .discarded 16#64 ∗
         ptsToU64 (pl.atomAddr getLocalRegistrationIdFutVtAtom.id + 16#64) .discarded 8#64 ∗
         ptsToU64 (ab 0 + 5640#64) .full w1 ∗ ptsToU64 (ab 0 + 5648#64) .full w2 ∗
         ptsToU64 (ab 0 + 5656#64) .full w3 ∗ ptsToU64 (ab 0 + 5664#64) .full w4 ∗
         ptsToU64 (ab 0 + 5672#64) .full w5 ∗ ptsToU64 (ab 0 + 5632#64) .full w0 ∗
         ptsTo (ab 0 + 1480#64) .full (Val.encodeLE .w64 (.int .w64 futPtr)) ∗
         ptsTo (ab 0 + 1488#64) .full (Val.encodeLE .w64 (.int .w64 (pl.atomAddr getLocalRegistrationIdFutVtAtom.id))) ∗
         BoxedFuture16SelfOwn m.Block futPtr idPtr 1#8 ∗ m.Heap pa9 sa9 ∗
         ((ptsToUninit (ab 0 + 1480#64) 16 ∗ ptsToUninit (ab 0 + 5632#64) 48 ∗ m.Heap pa9 sa9) -∗
           hsWpBlock pl ctx m pops sops ab retPost tailPost 184
             [.int .w64 sretPtr, .int .w64 w0, .int .w64 (ab 0 + 1120#64),
              .int .w64 w5, .int .w64 w4, .int .w64 w2, .int .w64 w1, .int .w64 w3])) ⊢
        hsWpBlock pl ctx m pops sops ab retPost tailPost 182
          [.int .w64 sretPtr, .int .w64 w0, .int .w64 (ab 0 + 1120#64), .int .w64 w5,
           .int .w64 (pl.atomAddr getLocalRegistrationIdFutVtAtom.id), .int .w64 w4,
           .int .w64 w2, .int .w64 w1, .int .w64 w3, .int .w64 futPtr] := by
      ipm enter as [hvt8'', hvt16'', hw1, hw2, hw3, hw4, hw5, hw0, h1480, h1488, hfut1, hheap9', hk184]
      v5_ipm_do prog_enter
      hs_step_ops
      v5_ipm_do prog_enter
      hs_step_ops
      ipm update [pure hfutNz, hfutU, hfutBlk] consuming [hfut1] by reclaim_boxed16Self m.Block futPtr idPtr 1#8
      ipm update u1480 consuming [h1480] by u_reclaim_enc _ _
      ipm update u1488 consuming [h1488] by u_reclaim_enc _ _
      ipm update u5632 consuming [hw0] by u_reclaim8 _ _
      ipm update u5640 consuming [hw1] by u_reclaim8 _ _
      ipm update u5648 consuming [hw2] by u_reclaim8 _ _
      ipm update u5656 consuming [hw3] by u_reclaim8 _ _
      ipm update u5664 consuming [hw4] by u_reclaim8 _ _
      ipm update u5672 consuming [hw5] by u_reclaim8 _ _
      ipm have hu1480_16 consuming [u1480, u1488] by u_merge_ab (ab 0) 1480 8 8 1488
      ipm have m5a consuming [u5632, u5640] by u_merge_ab (ab 0) 5632 8 8 5640
      ipm have m5b consuming [m5a, u5648] by u_merge_ab (ab 0) 5632 16 8 5648
      ipm have m5c consuming [m5b, u5656] by u_merge_ab (ab 0) 5632 24 8 5656
      ipm have m5d consuming [m5c, u5664] by u_merge_ab (ab 0) 5632 32 8 5664
      ipm have hu5632_48' consuming [m5d, u5672] by u_merge_ab (ab 0) 5632 40 8 5672
      hs_exec 1, 4, 3, 0, (E.deallocOk futPtr 16 pa9 sa9), freeBlockNoRefundSpec, [hfutU, hfutBlk, hheap9'] by
        ipm goal split left []; · ipm goal pure; exact ⟨rfl, hfutNz.1⟩
        ipm frame
      ipm intro hheap9''
      hs_step_ops
      ipm goal apply hyp hk184; ipm frame
    by_cases hdrop0 : pl.atomAddr cliDropGlueGetIdentityClosureAtom.id = 0#64
    · rw [hdrop0, show (0#64 == 0#64) = true from rfl]; simp only [↓reduceIte]
      ipm goal apply by h182; ipm frame
    · rw [beq_eq_false_iff_ne.mpr hdrop0]; simp only [Bool.false_eq_true, ↓reduceIte]
      v5_ipm_do prog_enter
      hs_step_ops
      hs_ind 3, 1, 1, E.hs.fut_drop_noop_ok, noopRetSpec, [] by ipm frame
      ipm intro _; ipm intro _
      hs_step_ops
      ipm goal apply by h182; ipm frame
  -- Case split on evalGetLocalRegId
  cases hreg : evalGetLocalRegId tree.entries chIdOwn with
  | none =>
    ipm have hspeRel consuming [hpollRes] by
      relocHead_speAny m.Block (ab 0 + 5632#64) sretPtr hsret48
    ipm have ⟨pure wSpe, pure bs40, pure hWsp, hwSpe, hbs40, hspeW⟩ from hyp hspeRel
    ipm have [hw1, hw2, hw3, hw4, hw5] consuming [hbs40] by
      Entails.of_eq (show ptsTo ((ab 0 + 5632#64) + 8#64) .full bs40 =
          (ptsToU64 (ab 0 + 5640#64) .full (word64OfBytesLE bs40 0) ∗
           ptsToU64 (ab 0 + 5648#64) .full (word64OfBytesLE (bs40.drop 8) 0) ∗
           ptsToU64 (ab 0 + 5656#64) .full (word64OfBytesLE (bs40.drop 16) 0) ∗
           ptsToU64 (ab 0 + 5664#64) .full (word64OfBytesLE (bs40.drop 24) 0) ∗
           ptsToU64 (ab 0 + 5672#64) .full (word64OfBytesLE (bs40.drop 32) 0)) by
        rw [ab_add (ab 0) (a := 5632) (b := 8) (c := 5640) rfl,
            split_ptsTo_40_5x64 (ab 0 + 5640#64) hWsp.2,
            ab_add (ab 0) (a := 5640) (b := 8) (c := 5648) rfl,
            ab_add (ab 0) (a := 5640) (b := 16) (c := 5656) rfl,
            ab_add (ab 0) (a := 5640) (b := 24) (c := 5664) rfl,
            ab_add (ab 0) (a := 5640) (b := 32) (c := 5672) rfl])
    hs_step_ops
    have hw3 : (wSpe + 3#64 == 0#64) = false := beq_eq_false_iff_ne.mpr (neg3_add3_ne_zero_iff hWsp.1.2)
    rw [hw3]; simp only [Bool.not_false, ↓reduceIte]
    ipm goal apply by hdrop180 wSpe (word64OfBytesLE bs40 0) (word64OfBytesLE (bs40.drop 8) 0)
      (word64OfBytesLE (bs40.drop 16) 0) (word64OfBytesLE (bs40.drop 24) 0) (word64OfBytesLE (bs40.drop 32) 0)
    ipm goal split left [hvt0]; · ipm frame
    ipm goal split left [hvt8]; · ipm frame
    ipm goal split left [hvt16]; · ipm frame
    ipm goal split left [hw1]; · ipm frame
    ipm goal split left [hw2]; · ipm frame
    ipm goal split left [hw3]; · ipm frame
    ipm goal split left [hw4]; · ipm frame
    ipm goal split left [hw5]; · ipm frame
    ipm goal split left [hwSpe]; · ipm frame
    ipm frame
    ipm intro [hu1480_16, hu5632_48', hheap9']
    -- b184: wSpe + 2 ≠ 0 → b215 (hs_blk215_err_cleanup with some sdPre)
    v5_ipm_do prog_enter
    hs_step_ops
    have hw2ne : (wSpe + 2#64 == 0#64) = false := beq_eq_false_iff_ne.mpr (neg2_add2_ne_zero_iff hWsp.1.1)
    rw [hw2ne]; simp only [Bool.not_false, ↓reduceIte]
    have : AtomSep.IPM.ElimBupd (hsWpBlock pl ctx m pops sops ab retPost tailPost 215
        [.int .w64 sretPtr, .int .w64 wSpe, .int .w64 (ab 0 + 1120#64),
         .int .w64 (word64OfBytesLE (bs40.drop 32) 0), .int .w64 (word64OfBytesLE (bs40.drop 24) 0),
         .int .w64 (word64OfBytesLE (bs40.drop 8) 0), .int .w64 (word64OfBytesLE bs40 0),
         .int .w64 (word64OfBytesLE (bs40.drop 16) 0)]) :=
      hs_wpBlock_elimBupd_of_pures_load [(.allocaAddr 0 1465, [])] .w8 0 _ (by rfl) (by rfl)
    ipm update u1472 consuming [H33] by u_reclaim_enc _ _
    ipm have hu1472_24 consuming [u1472, hu1480_16] by u_merge_ab (ab 0) 1472 8 16 1480
    ipm update [pure hkpkNz, hu664, hkptr, hklen, hu1080, hku, hkblk] consuming [hparams'] by
      params45a_err_open m (ab 0) kpkClonePtr ourIk ourIdSk baseKp bundle selfS hkpkLen
    ipm goal apply by
      hs_blk215_err_cleanup E retPost tailPost sretPtr wSpe
        (word64OfBytesLE bs40 0) (word64OfBytesLE (bs40.drop 8) 0) (word64OfBytesLE (bs40.drop 16) 0)
        (word64OfBytesLE (bs40.drop 24) 0) (word64OfBytesLE (bs40.drop 32) 0)
        hWsp.1.2 kpkClonePtr hkpkNz
        (some (initPreRegSessionState ourIk bundle baseKp.publicKey sendKp sendRk ck sendCk pqState ctBs))
        prev curr pa9 sa9
    ipm goal split left [hssPre, hflag1]; · ipm frame
    ipm goal split left [hkptr]; · ipm frame
    ipm goal split left [hklen]; · ipm frame
    ipm goal split left [hku]; · ipm frame
    ipm goal split left [hkblk]; · ipm frame
    ipm goal split left [hsr]; · ipm frame
    ipm goal split left [hsret]; · ipm frame
    ipm goal split left [hheap9']; · ipm frame
    ipm intro [hu1064, hu1120, hu1465', hu296, hsw0, hst40, hheapEnd]
    ipm have hu1080_385a consuming [hu1080, hu1120] by u_merge_ab (ab 0) 1080 40 344 1120
    ipm have hu1080_385 consuming [hu1080_385a, hu1464_1] by u_merge_ab (ab 0) 1080 384 1 1464
    ipm have hu1466_30' consuming [hu1466_6, hu1472_24] by u_merge_ab (ab 0) 1466 6 24 1472
    ipm have hu1520_a consuming [hu1520_4112, hu5632_48'] by u_merge_ab (ab 0) 1520 4112 48 5632
    ipm have hu1520_all consuming [hu1520_a, hu5680_1632] by u_merge_ab (ab 0) 1520 4160 1632 5680
    ipm have [hu0_96, hu96_32] consuming [hu0_128] by u_split (k := 128) (m := 96) (n := 32) rfl rfl
    ipm have [hu96_16, hu112_16] consuming [hu96_32] by u_split_ab (ab 0) 96 16 16 112
    ipm update hu7312 consuming [hu0_96, hu96_16, hu112_16, hloc', hu296, hu664, hu1064, hu1080_385, hu1465', hu1466_30', hwk, hu1520_all] by
      hs_blk150_reclaim_rest pl (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr
    ipm have hst40' consuming [hst40] by
      Entails.of_eq (congrArg (ptsTo (sretPtr + 8#64) .full) (pack_leBytes64_5 hWsp.2))
    ipm have hspeAny consuming [hspeW, hsw0, hst40'] by sepImp_mp _ _
    ipm have hres consuming [hspeAny] by
      (show SignalProtocolErrorAnyOwn m.Block sretPtr .full ⊢ PollReadyUnitResultOwn m.Block sretPtr false by
        dsimp only [PollReadyUnitResultOwn]; simp only [Bool.false_eq_true, ↓reduceIte]; exact Entails.rfl)
    ipm have hcont' consuming [hcont] by sepForall2_elim pa9 sa9
    ipm goal apply hyp hcont'
    ipm goal split left []; · ipm goal pure; exact ⟨by omega, by omega⟩
    ipm frame
  | some localRegId =>
    ipm have ⟨pure tail36, pure hT, hneg2, hreg32, htail36⟩ from hyp hpollRes
    have h40Len : (leBytes32 localRegId ++ tail36).length = 40 := by simp [hT.2]
    ipm have [hw1, hw2, hw3, hw4, hw5] consuming [hreg32, htail36] by
      Entails.of_eq (show (ptsToU32 ((ab 0 + 5632#64) + 8#64) .full localRegId ∗ ptsTo ((ab 0 + 5632#64) + 12#64) .full tail36) =
          (ptsToU64 (ab 0 + 5640#64) .full (word64OfBytesLE (leBytes32 localRegId ++ tail36) 0) ∗
           ptsToU64 (ab 0 + 5648#64) .full (word64OfBytesLE ((leBytes32 localRegId ++ tail36).drop 8) 0) ∗
           ptsToU64 (ab 0 + 5656#64) .full (word64OfBytesLE ((leBytes32 localRegId ++ tail36).drop 16) 0) ∗
           ptsToU64 (ab 0 + 5664#64) .full (word64OfBytesLE ((leBytes32 localRegId ++ tail36).drop 24) 0) ∗
           ptsToU64 (ab 0 + 5672#64) .full (word64OfBytesLE ((leBytes32 localRegId ++ tail36).drop 32) 0)) by
        dsimp only [ptsToU32]
        rw [ab_add (ab 0) (a := 5632) (b := 8) (c := 5640) rfl,
            ab_add (ab 0) (a := 5632) (b := 12) (c := 5644) rfl,
            ← ab_add (ab 0) (a := 5640) (b := 4) (c := 5644) rfl,
            show (4#64 : BitVec 64) = BitVec.ofNat 64 (leBytes32 localRegId).length from rfl,
            ← ptsTo_append (addr := ab 0 + 5640#64) (bs1 := leBytes32 localRegId) (bs2 := tail36) (by simp [hT.2]),
            split_ptsTo_40_5x64 (ab 0 + 5640#64) h40Len,
            ab_add (ab 0) (a := 5640) (b := 8) (c := 5648) rfl,
            ab_add (ab 0) (a := 5640) (b := 16) (c := 5656) rfl,
            ab_add (ab 0) (a := 5640) (b := 24) (c := 5664) rfl,
            ab_add (ab 0) (a := 5640) (b := 32) (c := 5672) rfl])
    hs_step_ops
    ipm goal apply by hdrop180 resultOkNeg2Word
      (word64OfBytesLE (leBytes32 localRegId ++ tail36) 0)
      (word64OfBytesLE ((leBytes32 localRegId ++ tail36).drop 8) 0)
      (word64OfBytesLE ((leBytes32 localRegId ++ tail36).drop 16) 0)
      (word64OfBytesLE ((leBytes32 localRegId ++ tail36).drop 24) 0)
      (word64OfBytesLE ((leBytes32 localRegId ++ tail36).drop 32) 0)
    ipm goal split left [hvt0]; · ipm frame
    ipm goal split left [hvt8]; · ipm frame
    ipm goal split left [hvt16]; · ipm frame
    ipm goal split left [hw1]; · ipm frame
    ipm goal split left [hw2]; · ipm frame
    ipm goal split left [hw3]; · ipm frame
    ipm goal split left [hw4]; · ipm frame
    ipm goal split left [hw5]; · ipm frame
    ipm goal split left [hneg2]; · ipm frame
    ipm frame
    ipm intro [hu1480_16, hu5632_48', hheap9']
    -- b184: resultOkNeg2Word + 2 == 0 → b185!
    v5_ipm_do prog_enter
    hs_step_ops
    ipm have h1472_u consuming [H32] by Entails.of_eq (enc64_to_u64 _ _)
    ipm have hu1520_a consuming [hu1520_4112, hu5632_48'] by u_merge_ab (ab 0) 1520 4112 48 5632
    ipm have hu1520_all consuming [hu1520_a, hu5680_1632] by u_merge_ab (ab 0) 1520 4160 1632 5680
    ipm have hcont1 consuming [hcont] by sepForall1_elim (word64OfBytesLE (leBytes32 localRegId ++ tail36) 0)
    ipm have hcont' consuming [hcont1] by sepForall2_elim pa9 sa9
    ipm goal apply hyp hcont'
    ipm goal split left []
    · ipm goal pure
      exact ⟨word64_truncate32_leBytes32_append localRegId (by omega), by omega, by omega⟩
    ipm frame

/-! ## 5. Store Reg IDs + `save_identity` Poll (`b185`, `b196..b200 → b201` or `b215`) -/

private theorem hs_blk185_save_identity {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortP : SepProp}
    (E : HsEnv ctx m F K pops sops abortP) {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : HsHab sp0 ab)
    (retPost tailPost : List Val → SepProp)
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr wReg : BitVec 64)
    {dqR dqB dqFs : Dfrac} (tree : FsTree) (chIdPeers : DirChanges)
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp sendKp : KeyPair)
    (bundle : PreKeyBundleData) (selfS : Bool)
    (ctBs sendRk pqState : List (BitVec 8)) (ck sendCk : ChainKey) (localRegId : BitVec 32)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    {pa9 sa9 : Nat}
    (hwReg : wReg.truncate 32 = localRegId)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hidBnd : idPtr.toNat + 80 ≤ 2 ^ 64)
    (hrnLen : rName.length ≤ 8180)
    (hchPeersLen : chIdPeers.length ≤ 64)
    (hkpkLen : bundle.kyberPreKeyPublicRaw.length = 1568)
    (hvalidPeers : DirValidRead tree identitiesDirBytes chIdPeers rName)
    (hpa9 : 140000 + sops.pollPhys ≤ pa9) (hsa9 : 32 + sops.pollSlots ≤ sa9)
    [∀ rv, AtomSep.IPM.ElimBupd (retPost rv)] :
    let sdPre := initPreRegSessionState ourIk bundle baseKp.publicKey sendKp sendRk ck sendCk pqState ctBs
    let sdFull := initBuildSessionState ourIk bundle baseKp.publicKey sendKp sendRk ck sendCk pqState ctBs localRegId
    (ctx ∗
      ptsToUninit (ab 0) 128 ∗
      InitiateLocals pl (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr ∗
      SessionRecordRawOwn m.Block (ab 0 + 296#64) .full prev curr ∗
      InitiateParams45a m (ab 0) kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
      SessionStructureOwn m.Block (ab 0 + 1120#64) .full sdPre ∗
      ptsToUninit (ab 0 + 1464#64) 1 ∗
      ptsToU8 (ab 0 + 1465#64) .full 1#8 ∗
      ptsToUninit (ab 0 + 1466#64) 6 ∗
      ptsToU64 (ab 0 + 1472#64) .full (ab 0 + 1120#64) ∗
      ptsToUninit (ab 0 + 1480#64) 16 ∗
      InitiateWakerSlots pl (ab 0) ∗
      ptsToUninit (ab 0 + 1520#64) 5792 ∗
      CliAddressOwn m.Block remotePtr dqR rName rDev ∗
      PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
      DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
      openatCap ∗ fsTreeOwn dqFs tree ∗
      ptsToUninit sretPtr 48 ∗ m.Heap pa9 sa9 ∗
      (match evalPeerIdentity tree.entries chIdPeers rName with
       | none =>
         ∀ₛ (pa10 sa10 : Nat),
           (⌜pa9 - (140000 + sops.pollPhys) ≤ pa10 ∧ sa9 - (32 + sops.pollSlots) ≤ sa10⌝ ∗
             ctx ∗ ptsToUninit (ab 0) 7312 ∗ PollReadyUnitResultOwn m.Block sretPtr false ∗
             CliAddressOwn m.Block remotePtr dqR rName rDev ∗
             PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
             DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
             openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa10 sa10) -∗
           retPost []
       | some _ =>
         ∀ₛ (pa10 sa10 : Nat),
           (⌜pa9 - (140000 + sops.pollPhys) ≤ pa10 ∧ sa9 - (32 + sops.pollSlots) ≤ sa10⌝ ∗
             ctx ∗
             ptsToUninit (ab 0) 128 ∗
             InitiateLocals pl (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr ∗
             SessionRecordRawOwn m.Block (ab 0 + 296#64) .full prev curr ∗
             InitiateParams45a m (ab 0) kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
             SessionStructureOwn m.Block (ab 0 + 1120#64) .full sdFull ∗
             ptsToUninit (ab 0 + 1464#64) 1 ∗
             ptsToU8 (ab 0 + 1465#64) .full 1#8 ∗
             ptsToUninit (ab 0 + 1466#64) 30 ∗
             InitiateWakerSlots pl (ab 0) ∗
             ptsToUninit (ab 0 + 1520#64) 5792 ∗
             CliAddressOwn m.Block remotePtr dqR rName rDev ∗
             PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
             DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full
               (dirUpsert chIdPeers rName bundle.identityKey.publicKey.serialize) ∗
             openatCap ∗ fsTreeOwn dqFs tree ∗
             ptsToUninit sretPtr 48 ∗ m.Heap pa10 sa10) -∗
           hsWpBlock pl ctx m pops sops ab retPost tailPost 201
             [.int .w64 sretPtr, .int .w64 (ab 0 + 1120#64)])) ⊢
    hsWpBlock pl ctx m pops sops ab retPost tailPost 185
      [.int .w64 sretPtr, .int .w64 (ab 0 + 1120#64), .int .w64 wReg] := by
  dsimp only
  ipm enter as [hctx, hu0_128, hloc, hsr, hparams, hssPre, hu1464_1, hflag1, hu1466_6, h1472, hu1480_16, hwk, hu1520_5792,
    hremOwn, hbundle, hidPeers, hopen, hfs, hsret, hheap9, hcont]
  -- Unroll locals, borrow reg slots from SessionStructureOwn, borrow regId/ik from bundle, borrow CliAddressRef
  ipm have [[hremL, hsessL, hsessVtL, hidL, hidVtL, hbunL, h264L, h272L, h288L], hlocW] consuming [hloc] by
    locals_lens pl (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr
  ipm have [pure _, [hremRegS, hlocRegS], hssW] consuming [hssPre] by
    sessionStructure_set_regs_1120_lens m.Block (ab 0)
      (initPreRegSessionState ourIk bundle baseKp.publicKey sendKp sendRk ck sendCk pqState ctBs)
      bundle.registrationId localRegId
  ipm have [pure hbunBnd, [hspkId, hkpkId, hbik, hremRegB], hbunW] consuming [hbundle] by
    preKeyBundleOwn_ids_reg_ik_lens m.Block bundlePtr dqB bundle
  ipm have [hremRef, hremW] consuming [hremOwn] by cliAddressOwn_as_ref m.Block remotePtr dqR rName rDev
  ipm have [hu1480_8, hu1488_8] consuming [hu1480_16] by u_split_ab (ab 0) 1480 8 8 1488
  ipm have [hu1520_4112, hu5632] consuming [hu1520_5792] by u_split_ab (ab 0) 1520 4112 1680 5632
  ipm have [hu5632_48, hu5680_1632] consuming [hu5632] by u_split_ab (ab 0) 5632 48 1632 5680
  -- Extract idVt[40] (save_identity) and fut vtable
  ipm have [hctx, [pure _, hidVt40], hu0_128] consuming [hctx, hu0_128] by ctx_to_spatial (vt_slot_save_identity E.hctx)
  ipm have [hctx, [pure _, hvt0, hvt8, hvt16, hvt24], hu0_128] consuming [hctx, hu0_128] by
    ctx_to_spatial (Entails.trans E.hs.vt_save_identity (by dsimp only [DynFutureVtableLoaded]; exact Entails.rfl))
  -- Reclaim old reg slots at load-headed b185 so b185 stores into ptsToUninit!
  have : AtomSep.IPM.ElimBupd (hsWpBlock pl ctx m pops sops ab retPost tailPost 185
      [.int .w64 sretPtr, .int .w64 (ab 0 + 1120#64), .int .w64 wReg]) :=
    hs_wpBlock_elimBupd_of_pures_load [(.allocaAddr 0 1472, [])] .w64 0 _ (by rfl) (by rfl)
  ipm update u1456 consuming [hremRegS] by u_reclaim4 _ _
  ipm update u1460 consuming [hlocRegS] by u_reclaim4 _ _
  v5_ipm_do prog_enter
  hs_step_ops
  -- Now right at callInd 0 21 (save_identity)! Reclaim 1472 right before callInd (absorbs |==>!)
  ipm update hu1472_8 consuming [h1472] by u_reclaim8 _ _
  -- Fold updated SessionStructureOwn @ 1120 (with remoteRegId and localRegId)
  ipm have h1460_u consuming [H1] by Entails.of_eq (enc32_to_u32 _ _)
  ipm have h1460_reg consuming [h1460_u] by Entails.of_eq (congrArg (ptsToU32 (ab 0 + 1460#64) .full) hwReg)
  ipm have h1456_u consuming [H] by Entails.of_eq (enc32_to_u32 _ _)
  ipm have hssFull_raw consuming [hssW, h1456_u, h1460_reg] by sepImp_mp _ _
  ipm have hssFull consuming [hssFull_raw] by
    Entails.of_eq (show SessionStructureOwn m.Block (ab 0 + 1120#64) .full _ =
        SessionStructureOwn m.Block (ab 0 + 1120#64) .full (initBuildSessionState ourIk bundle baseKp.publicKey sendKp sendRk ck sendCk pqState ctBs localRegId) by
      congr 1)
  have h32p : mallocPhysCost 32 ≤ 140000 := by decide
  have h32s : mallocSlotsCost 32 ≤ 32 := mallocSlotsCost_le_32 32
  have hmp32 : mallocPhysCost 32 ≤ pa9 := by omega
  have hms32 : mallocSlotsCost 32 ≤ sa9 := by omega
  hs_ind 21, 3, 2, (E.hs.save_identity_ok idPtr remotePtr (bundlePtr + 120#64) pa9 sa9), saveIdentitySpec, [hheap9] by
    ipm goal split left []; · ipm goal pure; exact ⟨rfl, rfl, rfl, hmp32, hms32⟩
    ipm frame
  ipm intro futPtr; ipm intro futVt; ipm intro [pure hfutVtEq, hfutBox, hheap9a]
  subst hfutVtEq
  hs_step_ops
  have hpa9a : sops.pollPhys ≤ pa9 - mallocPhysCost 32 := by omega
  have hsa9a : sops.pollSlots ≤ sa9 - mallocSlotsCost 32 := by omega
  hs_ind_sret 2, 2,
    (E.hs.poll_save_identity_ok (ab 0 + 5632#64) futPtr idPtr remotePtr (bundlePtr + 120#64)
      dqR dqB dqFs tree chIdPeers rName rDev bundle.identityKey
      (pa9 - mallocPhysCost 32) (sa9 - mallocSlotsCost 32)),
    saveIdentityPollSpec, [hu5632_48, hfutBox, hidPeers, hremRef, hbik, hopen, hfs, hheap9a] by
    ipm goal split left []
    · ipm goal pure
      exact ⟨rfl, rfl, ab0_mod8 hab (by decide) (by omega), ab0_bound hab (by omega), hidBnd, hrnLen, hchPeersLen, hvalidPeers, hpa9a, hsa9a⟩
    ipm frame
  ipm intro ⟨pure pa10, pure sa10, pure hP10, hpollRes, hfutBox1, hremRef', hbik', hopen', hfs', hheap10⟩
  rcases hP10 with ⟨hpa10, hsa10⟩
  -- Restore InitiateLocals, CliAddressOwn, PreKeyBundleOwn
  ipm have hloc' consuming [hlocW, hremL, hsessL, hsessVtL, hidL, hidVtL, hbunL, h264L, h272L, h288L] by sepImp_mp _ _
  ipm have hremOwn' consuming [hremW, hremRef'] by sepImp_mp _ _
  ipm have hbundle' consuming [hbunW, hspkId, hkpkId, hbik', hremRegB] by sepImp_mp _ _
  -- Helper for b196..b200 future drop
  have hdrop196 : ∀ (w0 w1 w2 w3 w4 w5 : BitVec 64),
      (ptsToU64 (pl.atomAddr saveIdentityFutVtAtom.id) .discarded (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id) ∗
       ptsToU64 (pl.atomAddr saveIdentityFutVtAtom.id + 8#64) .discarded 32#64 ∗
       ptsToU64 (pl.atomAddr saveIdentityFutVtAtom.id + 16#64) .discarded 8#64 ∗
       ptsToU64 (ab 0 + 5640#64) .full w1 ∗ ptsToU64 (ab 0 + 5648#64) .full w2 ∗
       ptsToU64 (ab 0 + 5656#64) .full w3 ∗ ptsToU64 (ab 0 + 5664#64) .full w4 ∗
       ptsToU64 (ab 0 + 5672#64) .full w5 ∗ ptsToU64 (ab 0 + 5632#64) .full w0 ∗
       ptsTo (ab 0 + 1472#64) .full (Val.encodeLE .w64 (.int .w64 futPtr)) ∗
       ptsTo (ab 0 + 1480#64) .full (Val.encodeLE .w64 (.int .w64 (pl.atomAddr saveIdentityFutVtAtom.id))) ∗
       BoxedFuture32Ptr3Own m.Block futPtr idPtr remotePtr (bundlePtr + 120#64) 1#8 ∗
       m.Heap pa10 sa10 ∗
       ((ptsToUninit (ab 0 + 1472#64) 16 ∗ ptsToUninit (ab 0 + 5632#64) 48 ∗ m.Heap pa10 sa10) -∗
         hsWpBlock pl ctx m pops sops ab retPost tailPost 200
           [.int .w64 sretPtr, .int .w64 w0, .int .w64 (ab 0 + 1120#64),
            .int .w64 w5, .int .w64 w4, .int .w64 w2, .int .w64 w1, .int .w64 w3])) ⊢
      hsWpBlock pl ctx m pops sops ab retPost tailPost 196
        [.int .w64 sretPtr, .int .w64 w0, .int .w64 (ab 0 + 1120#64)] := by
    intro w0 w1 w2 w3 w4 w5
    ipm enter as [hvt0', hvt8', hvt16', hw1, hw2, hw3, hw4, hw5, hw0, h1472', h1480', hfut1, hheap10', hk200]
    v5_ipm_do prog_enter
    hs_step_ops
    have h198 :
        (ptsToU64 (pl.atomAddr saveIdentityFutVtAtom.id + 8#64) .discarded 32#64 ∗
         ptsToU64 (pl.atomAddr saveIdentityFutVtAtom.id + 16#64) .discarded 8#64 ∗
         ptsToU64 (ab 0 + 5640#64) .full w1 ∗ ptsToU64 (ab 0 + 5648#64) .full w2 ∗
         ptsToU64 (ab 0 + 5656#64) .full w3 ∗ ptsToU64 (ab 0 + 5664#64) .full w4 ∗
         ptsToU64 (ab 0 + 5672#64) .full w5 ∗ ptsToU64 (ab 0 + 5632#64) .full w0 ∗
         ptsTo (ab 0 + 1472#64) .full (Val.encodeLE .w64 (.int .w64 futPtr)) ∗
         ptsTo (ab 0 + 1480#64) .full (Val.encodeLE .w64 (.int .w64 (pl.atomAddr saveIdentityFutVtAtom.id))) ∗
         BoxedFuture32Ptr3Own m.Block futPtr idPtr remotePtr (bundlePtr + 120#64) 1#8 ∗ m.Heap pa10 sa10 ∗
         ((ptsToUninit (ab 0 + 1472#64) 16 ∗ ptsToUninit (ab 0 + 5632#64) 48 ∗ m.Heap pa10 sa10) -∗
           hsWpBlock pl ctx m pops sops ab retPost tailPost 200
             [.int .w64 sretPtr, .int .w64 w0, .int .w64 (ab 0 + 1120#64),
              .int .w64 w5, .int .w64 w4, .int .w64 w2, .int .w64 w1, .int .w64 w3])) ⊢
        hsWpBlock pl ctx m pops sops ab retPost tailPost 198
          [.int .w64 sretPtr, .int .w64 w0, .int .w64 (ab 0 + 1120#64), .int .w64 w5,
           .int .w64 (pl.atomAddr saveIdentityFutVtAtom.id), .int .w64 w4,
           .int .w64 w2, .int .w64 w1, .int .w64 w3, .int .w64 futPtr] := by
      ipm enter as [hvt8'', hvt16'', hw1, hw2, hw3, hw4, hw5, hw0, h1472', h1480', hfut1, hheap10', hk200]
      v5_ipm_do prog_enter
      hs_step_ops
      v5_ipm_do prog_enter
      hs_step_ops
      ipm update [pure hfutNz, hfutU, hfutBlk] consuming [hfut1] by
        reclaim_boxed32Ptr3 m.Block futPtr idPtr remotePtr (bundlePtr + 120#64) 1#8
      ipm update u1472 consuming [h1472'] by u_reclaim_enc _ _
      ipm update u1480 consuming [h1480'] by u_reclaim_enc _ _
      ipm update u5632 consuming [hw0] by u_reclaim8 _ _
      ipm update u5640 consuming [hw1] by u_reclaim8 _ _
      ipm update u5648 consuming [hw2] by u_reclaim8 _ _
      ipm update u5656 consuming [hw3] by u_reclaim8 _ _
      ipm update u5664 consuming [hw4] by u_reclaim8 _ _
      ipm update u5672 consuming [hw5] by u_reclaim8 _ _
      ipm have hu1472_16 consuming [u1472, u1480] by u_merge_ab (ab 0) 1472 8 8 1480
      ipm have m5a consuming [u5632, u5640] by u_merge_ab (ab 0) 5632 8 8 5640
      ipm have m5b consuming [m5a, u5648] by u_merge_ab (ab 0) 5632 16 8 5648
      ipm have m5c consuming [m5b, u5656] by u_merge_ab (ab 0) 5632 24 8 5656
      ipm have m5d consuming [m5c, u5664] by u_merge_ab (ab 0) 5632 32 8 5664
      ipm have hu5632_48' consuming [m5d, u5672] by u_merge_ab (ab 0) 5632 40 8 5672
      hs_exec 1, 4, 3, 0, (E.deallocOk futPtr 32 pa10 sa10), freeBlockNoRefundSpec, [hfutU, hfutBlk, hheap10'] by
        ipm goal split left []; · ipm goal pure; exact ⟨rfl, hfutNz.1⟩
        ipm frame
      ipm intro hheap10''
      hs_step_ops
      ipm goal apply hyp hk200; ipm frame
    by_cases hdrop0 : pl.atomAddr cliDropGlueGetIdentityClosureAtom.id = 0#64
    · rw [hdrop0, show (0#64 == 0#64) = true from rfl]; simp only [↓reduceIte]
      ipm goal apply by h198; ipm frame
    · rw [beq_eq_false_iff_ne.mpr hdrop0]; simp only [Bool.false_eq_true, ↓reduceIte]
      v5_ipm_do prog_enter
      hs_step_ops
      hs_ind 3, 1, 1, E.hs.fut_drop_noop_ok, noopRetSpec, [] by ipm frame
      ipm intro _; ipm intro _
      hs_step_ops
      ipm goal apply by h198; ipm frame
  cases hpeer : evalPeerIdentity tree.entries chIdPeers rName with
  | none =>
    ipm have [hresPoll, hidPeers'] from hyp hpollRes
    ipm have hspeRel consuming [hresPoll] by relocHead_speAny m.Block (ab 0 + 5632#64) sretPtr hsret48
    ipm have ⟨pure wSpe, pure bs40, pure hWsp, hwSpe, hbs40, hspeW⟩ from hyp hspeRel
    ipm have [hw1, hw2, hw3, hw4, hw5] consuming [hbs40] by
      Entails.of_eq (show ptsTo ((ab 0 + 5632#64) + 8#64) .full bs40 =
          (ptsToU64 (ab 0 + 5640#64) .full (word64OfBytesLE bs40 0) ∗
           ptsToU64 (ab 0 + 5648#64) .full (word64OfBytesLE (bs40.drop 8) 0) ∗
           ptsToU64 (ab 0 + 5656#64) .full (word64OfBytesLE (bs40.drop 16) 0) ∗
           ptsToU64 (ab 0 + 5664#64) .full (word64OfBytesLE (bs40.drop 24) 0) ∗
           ptsToU64 (ab 0 + 5672#64) .full (word64OfBytesLE (bs40.drop 32) 0)) by
        rw [ab_add (ab 0) (a := 5632) (b := 8) (c := 5640) rfl,
            split_ptsTo_40_5x64 (ab 0 + 5640#64) hWsp.2,
            ab_add (ab 0) (a := 5640) (b := 8) (c := 5648) rfl,
            ab_add (ab 0) (a := 5640) (b := 16) (c := 5656) rfl,
            ab_add (ab 0) (a := 5640) (b := 24) (c := 5664) rfl,
            ab_add (ab 0) (a := 5640) (b := 32) (c := 5672) rfl])
    hs_step_ops
    have hw3 : (wSpe + 3#64 == 0#64) = false := beq_eq_false_iff_ne.mpr (neg3_add3_ne_zero_iff hWsp.1.2)
    rw [hw3]; simp only [Bool.not_false, ↓reduceIte]
    ipm goal apply by hdrop196 wSpe (word64OfBytesLE bs40 0) (word64OfBytesLE (bs40.drop 8) 0)
      (word64OfBytesLE (bs40.drop 16) 0) (word64OfBytesLE (bs40.drop 24) 0) (word64OfBytesLE (bs40.drop 32) 0)
    ipm goal split left [hvt0]; · ipm frame
    ipm goal split left [hvt8]; · ipm frame
    ipm goal split left [hvt16]; · ipm frame
    ipm goal split left [hw1]; · ipm frame
    ipm goal split left [hw2]; · ipm frame
    ipm goal split left [hw3]; · ipm frame
    ipm goal split left [hw4]; · ipm frame
    ipm goal split left [hw5]; · ipm frame
    ipm goal split left [hwSpe]; · ipm frame
    ipm goal split left [H1]; · ipm frame
    ipm goal split left [H]; · ipm frame
    ipm goal split left [hfutBox1]; · ipm frame
    ipm goal split left [hheap10]; · ipm frame
    ipm intro [hu1472_16, hu5632_48', hheap10']
    v5_ipm_do prog_enter
    hs_step_ops
    have hw2ne : (wSpe + 2#64 == 0#64) = false := beq_eq_false_iff_ne.mpr (neg2_add2_ne_zero_iff hWsp.1.1)
    rw [hw2ne]; simp only [Bool.not_false, ↓reduceIte]
    have : AtomSep.IPM.ElimBupd (hsWpBlock pl ctx m pops sops ab retPost tailPost 215
        [.int .w64 sretPtr, .int .w64 wSpe, .int .w64 (ab 0 + 1120#64),
         .int .w64 (word64OfBytesLE (bs40.drop 32) 0), .int .w64 (word64OfBytesLE (bs40.drop 24) 0),
         .int .w64 (word64OfBytesLE (bs40.drop 8) 0), .int .w64 (word64OfBytesLE bs40 0),
         .int .w64 (word64OfBytesLE (bs40.drop 16) 0)]) :=
      hs_wpBlock_elimBupd_of_pures_load [(.allocaAddr 0 1465, [])] .w8 0 _ (by rfl) (by rfl)
    ipm update [pure hkpkNz, hu664, hkptr, hklen, hu1080, hku, hkblk] consuming [hparams] by
      params45a_err_open m (ab 0) kpkClonePtr ourIk ourIdSk baseKp bundle selfS hkpkLen
    ipm goal apply by
      hs_blk215_err_cleanup E retPost tailPost sretPtr wSpe
        (word64OfBytesLE bs40 0) (word64OfBytesLE (bs40.drop 8) 0) (word64OfBytesLE (bs40.drop 16) 0)
        (word64OfBytesLE (bs40.drop 24) 0) (word64OfBytesLE (bs40.drop 32) 0)
        hWsp.1.2 kpkClonePtr hkpkNz
        (some (initBuildSessionState ourIk bundle baseKp.publicKey sendKp sendRk ck sendCk pqState ctBs localRegId))
        prev curr pa10 sa10
    ipm goal split left [hssFull, hflag1]; · ipm frame
    ipm goal split left [hkptr]; · ipm frame
    ipm goal split left [hklen]; · ipm frame
    ipm goal split left [hku]; · ipm frame
    ipm goal split left [hkblk]; · ipm frame
    ipm goal split left [hsr]; · ipm frame
    ipm goal split left [hsret]; · ipm frame
    ipm goal split left [hheap10']; · ipm frame
    ipm intro [hu1064, hu1120, hu1465', hu296, hsw0, hst40, hheapEnd]
    ipm have hu1080_a consuming [hu1080, hu1120] by u_merge_ab (ab 0) 1080 40 344 1120
    ipm have hu1080_385 consuming [hu1080_a, hu1464_1] by u_merge_ab (ab 0) 1080 384 1 1464
    ipm have hu1466_22 consuming [hu1466_6, hu1472_16] by u_merge_ab (ab 0) 1466 6 16 1472
    ipm have hu1466_30' consuming [hu1466_22, hu1488_8] by u_merge_ab (ab 0) 1466 22 8 1488
    ipm have hu1520_a consuming [hu1520_4112, hu5632_48'] by u_merge_ab (ab 0) 1520 4112 48 5632
    ipm have hu1520_all consuming [hu1520_a, hu5680_1632] by u_merge_ab (ab 0) 1520 4160 1632 5680
    ipm have [hu0_96, hu96_32] consuming [hu0_128] by u_split (k := 128) (m := 96) (n := 32) rfl rfl
    ipm have [hu96_16, hu112_16] consuming [hu96_32] by u_split_ab (ab 0) 96 16 16 112
    ipm update hu7312 consuming [hu0_96, hu96_16, hu112_16, hloc', hu296, hu664, hu1064, hu1080_385, hu1465', hu1466_30', hwk, hu1520_all] by
      hs_blk150_reclaim_rest pl (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr
    ipm have hst40' consuming [hst40] by
      Entails.of_eq (congrArg (ptsTo (sretPtr + 8#64) .full) (pack_leBytes64_5 hWsp.2))
    ipm have hspeAny consuming [hspeW, hsw0, hst40'] by sepImp_mp _ _
    ipm have hres consuming [hspeAny] by
      (show SignalProtocolErrorAnyOwn m.Block sretPtr .full ⊢ PollReadyUnitResultOwn m.Block sretPtr false by
        dsimp only [PollReadyUnitResultOwn]; simp only [Bool.false_eq_true, ↓reduceIte]; exact Entails.rfl)
    ipm have hcont' consuming [hcont] by sepForall2_elim pa10 sa10
    ipm goal apply hyp hcont'
    ipm goal split left []; · ipm goal pure; exact ⟨by omega, by omega⟩
    ipm frame
  | some peerOpt =>
    ipm have [hresPoll, hidPeers'] from hyp hpollRes
    ipm have ⟨pure tail39, pure hT, hneg2, hrb, htail39⟩ from hyp hresPoll
    let bByte : BitVec 8 := if (match peerOpt with | some known => known != bundle.identityKey | none => false) then 1#8 else 0#8
    have h40Len : (bByte :: tail39).length = 40 := by simp [hT.2]
    ipm have [hw1, hw2, hw3, hw4, hw5] consuming [hrb, htail39] by
      Entails.of_eq (show (ptsToU8 ((ab 0 + 5632#64) + 8#64) .full bByte ∗ ptsTo ((ab 0 + 5632#64) + 9#64) .full tail39) =
          (ptsToU64 (ab 0 + 5640#64) .full (word64OfBytesLE (bByte :: tail39) 0) ∗
           ptsToU64 (ab 0 + 5648#64) .full (word64OfBytesLE ((bByte :: tail39).drop 8) 0) ∗
           ptsToU64 (ab 0 + 5656#64) .full (word64OfBytesLE ((bByte :: tail39).drop 16) 0) ∗
           ptsToU64 (ab 0 + 5664#64) .full (word64OfBytesLE ((bByte :: tail39).drop 24) 0) ∗
           ptsToU64 (ab 0 + 5672#64) .full (word64OfBytesLE ((bByte :: tail39).drop 32) 0)) by
        dsimp only [ptsToU8]
        rw [ab_add (ab 0) (a := 5632) (b := 8) (c := 5640) rfl,
            ab_add (ab 0) (a := 5632) (b := 9) (c := 5641) rfl,
            ← ab_add (ab 0) (a := 5640) (b := 1) (c := 5641) rfl,
            show (1#64 : BitVec 64) = BitVec.ofNat 64 [bByte].length from rfl,
            ← ptsTo_append (addr := ab 0 + 5640#64) (bs1 := [bByte]) (bs2 := tail39) (by simp [hT.2]),
            show [bByte] ++ tail39 = bByte :: tail39 from rfl,
            split_ptsTo_40_5x64 (ab 0 + 5640#64) h40Len,
            ab_add (ab 0) (a := 5640) (b := 8) (c := 5648) rfl,
            ab_add (ab 0) (a := 5640) (b := 16) (c := 5656) rfl,
            ab_add (ab 0) (a := 5640) (b := 24) (c := 5664) rfl,
            ab_add (ab 0) (a := 5640) (b := 32) (c := 5672) rfl])
    hs_step_ops
    ipm goal apply by hdrop196 resultOkNeg2Word
      (word64OfBytesLE (bByte :: tail39) 0) (word64OfBytesLE ((bByte :: tail39).drop 8) 0)
      (word64OfBytesLE ((bByte :: tail39).drop 16) 0) (word64OfBytesLE ((bByte :: tail39).drop 24) 0)
      (word64OfBytesLE ((bByte :: tail39).drop 32) 0)
    ipm goal split left [hvt0]; · ipm frame
    ipm goal split left [hvt8]; · ipm frame
    ipm goal split left [hvt16]; · ipm frame
    ipm goal split left [hw1]; · ipm frame
    ipm goal split left [hw2]; · ipm frame
    ipm goal split left [hw3]; · ipm frame
    ipm goal split left [hw4]; · ipm frame
    ipm goal split left [hw5]; · ipm frame
    ipm goal split left [hneg2]; · ipm frame
    ipm goal split left [H1]; · ipm frame
    ipm goal split left [H]; · ipm frame
    ipm goal split left [hfutBox1]; · ipm frame
    ipm goal split left [hheap10]; · ipm frame
    ipm intro [hu1472_16, hu5632_48', hheap10']
    v5_ipm_do prog_enter
    hs_step_ops
    ipm have hu1466_22 consuming [hu1466_6, hu1472_16] by u_merge_ab (ab 0) 1466 6 16 1472
    ipm have hu1466_30' consuming [hu1466_22, hu1488_8] by u_merge_ab (ab 0) 1466 22 8 1488
    ipm have hu1520_a consuming [hu1520_4112, hu5632_48'] by u_merge_ab (ab 0) 1520 4112 48 5632
    ipm have hu1520_all consuming [hu1520_a, hu5680_1632] by u_merge_ab (ab 0) 1520 4160 1632 5680
    ipm have hcont' consuming [hcont] by sepForall2_elim pa10 sa10
    ipm goal apply hyp hcont'
    ipm goal split left []; · ipm goal pure; exact ⟨by omega, by omega⟩
    ipm frame

/-! ## 6. `promote_state` + `store_session` Poll (`b201`, `b204..b208 → b209` or `b215`) & Combined Stage 2b4 -/

private theorem hs_blk201_promote_store {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortP : SepProp}
    (E : HsEnv ctx m F K pops sops abortP) {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : HsHab sp0 ab)
    (retPost tailPost : List Val → SepProp)
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr : BitVec 64)
    {dqR : Dfrac} (chSess : DirChanges)
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair)
    (bundle : PreKeyBundleData) (selfS : Bool)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) (newSd : ProtoSessionData)
    {pa10 sa10 : Nat}
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hrnLen : rName.length ≤ 8180)
    (hchSessLen : chSess.length ≤ 64)
    (hkpkLen : bundle.kyberPreKeyPublicRaw.length = 1568)
    (harchBnd : pops.archiveCurrBounded curr)
    (hserBnd : sops.sessSerBounded (pops.promotePrev prev curr) (some newSd))
    (hpa10 : pops.callPhys + 140000 + sops.sessPollPhys ≤ pa10)
    (hsa10 : pops.callSlots + 32 + sops.sessPollSlots ≤ sa10)
    [∀ rv, AtomSep.IPM.ElimBupd (retPost rv)] :
    let prev' := pops.promotePrev prev curr
    (ctx ∗
      ptsToUninit (ab 0) 128 ∗
      InitiateLocals pl (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr ∗
      SessionRecordRawOwn m.Block (ab 0 + 296#64) .full prev curr ∗
      InitiateParams45a m (ab 0) kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
      SessionStructureOwn m.Block (ab 0 + 1120#64) .full newSd ∗
      ptsToUninit (ab 0 + 1464#64) 1 ∗
      ptsToU8 (ab 0 + 1465#64) .full 1#8 ∗
      ptsToUninit (ab 0 + 1466#64) 30 ∗
      InitiateWakerSlots pl (ab 0) ∗
      ptsToUninit (ab 0 + 1520#64) 5792 ∗
      CliAddressOwn m.Block remotePtr dqR rName rDev ∗
      DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
      ptsToUninit sretPtr 48 ∗ m.Heap pa10 sa10 ∗
      (match sops.sessEnc prev' (some newSd) with
       | none =>
         ∀ₛ (pa12 sa12 : Nat),
           (⌜pa10 - (pops.callPhys + 140000 + sops.sessPollPhys) ≤ pa12 ∧
             sa10 - (pops.callSlots + 32 + sops.sessPollSlots) ≤ sa12⌝ ∗
             ctx ∗ ptsToUninit (ab 0) 7312 ∗ PollReadyUnitResultOwn m.Block sretPtr false ∗
             CliAddressOwn m.Block remotePtr dqR rName rDev ∗
             DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
             m.Heap pa12 sa12) -∗
           retPost []
       | some serBs =>
         ∀ₛ (pa12 sa12 : Nat),
           (⌜pa10 - (pops.callPhys + 140000 + sops.sessPollPhys) ≤ pa12 ∧
             sa10 - (pops.callSlots + 32 + sops.sessPollSlots) ≤ sa12⌝ ∗
             ctx ∗ ptsToUninit (ab 0) 7312 ∗ PollReadyUnitResultOwn m.Block sretPtr true ∗
             CliAddressOwn m.Block remotePtr dqR rName rDev ∗
             DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full
               (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗
             m.Heap pa12 sa12) -∗
           retPost [])) ⊢
    hsWpBlock pl ctx m pops sops ab retPost tailPost 201
      [.int .w64 sretPtr, .int .w64 (ab 0 + 1120#64)] := by
  dsimp only
  ipm enter as [hctx, hu0_128, hloc, hsr, hparams, hss, hu1464_1, hflag1, hu1466_30, hwk, hu1520_5792,
    hremOwn, hsessDir, hsret, hheap10, hcont]
  -- Unroll locals, borrow CliAddressRef, carve 1472/1480/1488 & 5632..5976
  ipm have [[hremL, hsessL, hsessVtL, hidL, hidVtL, hbunL, h264L, h272L, h288L], hlocW] consuming [hloc] by
    locals_lens pl (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr
  ipm have [hremRef, hremW] consuming [hremOwn] by cliAddressOwn_as_ref m.Block remotePtr dqR rName rDev
  ipm have [hu1466_6, hu1472] consuming [hu1466_30] by u_split_ab (ab 0) 1466 6 24 1472
  ipm have [hu1472_8, hu1480] consuming [hu1472] by u_split_ab (ab 0) 1472 8 16 1480
  ipm have [hu1480_8, hu1488_8] consuming [hu1480] by u_split_ab (ab 0) 1480 8 8 1488
  ipm have [hu1520_4112, hu5632] consuming [hu1520_5792] by u_split_ab (ab 0) 1520 4112 1680 5632
  ipm have [hu5632_344, hu5976_1336] consuming [hu5632] by u_split_ab (ab 0) 5632 344 1336 5976
  -- Relocate SessionStructureOwn @ 1120 → 5632
  ipm have hrelSS consuming [hss] by
    reloc_sessionStructure m.Block .full newSd (ab 0 + 1120#64) (ab 0 + 5632#64) (ab0_bound hab (by omega))
  ipm have ⟨pure ssBs, pure hss344, hssPts, hssW⟩ from hyp hrelSS
  -- Extract sessVt[32] (store_session) and fut vtable
  ipm have [hctx, [pure _, hsessVt32], hu0_128] consuming [hctx, hu0_128] by ctx_to_spatial (vt_slot_store_session E.hctx)
  ipm have [hctx, [pure _, hvt0, hvt8, hvt16, hvt24], hu0_128] consuming [hctx, hu0_128] by
    ctx_to_spatial (Entails.trans E.hs.vt_store_session (by dsimp only [DynFutureVtableLoaded]; exact Entails.rfl))
  -- Step b201: store 0#8 @ 1465, memcpy(5632, 1120, 344), promote_state(296, 5632), store_session, poll_store_session
  -- Wait: b201 starts with Op.pure..Op.store 1465 (needs hu1465_1 uninit, so reclaim hflag1! Does b201 absorb |==>? Check: op 11 is Op.call 6 10, op 10 is Op.store 1465!)
  -- Wait: Op.store 1465 overwrites an existing ptsToU8 (ab 0 + 1465) 1#8 — does prog_store handle existing ptsTo? YES! `prog_store` overwrites `ptsTo` directly!
  v5_ipm_do prog_enter
  hs_step_ops
  -- Call memcpy(5632, 1120, 344) (absorbs |==>!)
  hs_exec 6, 10, 3, 1, (E.memcpyOk .full ssBs), memcpyUninitSpec, [hu5632_344, hssPts] by
    rw [show (344#64).toNat = 344 from rfl]
    ipm goal split left []; · ipm goal pure; exact ⟨hss344, ab0_bound hab (by omega), ab0_bound hab (by omega)⟩
    ipm frame
  ipm intro _; ipm intro [hss5632Pts, hss1120Pts, pure _]
  ipm have hss5632 consuming [hssW, hss5632Pts] by sepImp_mp _ _
  hs_step_ops
  -- Reclaim 1120..1464 right before Op.call 39 20 (promote_state)!
  ipm update hu1120_344 consuming [hss1120Pts] by ptsTo_reclaim_len 344 hss344
  hs_exec 39, 20, 2, 0,
    (E.hproto.session_record_promote_state_ok (ab 0 + 296#64) (ab 0 + 5632#64) prev curr newSd pa10 sa10),
    sessionRecordPromoteStateSpec, [hsr, hss5632, hheap10] by
    ipm goal split left []
    · ipm goal pure
      exact ⟨rfl, rfl, ab0_ne_zero hab (by omega) (by omega), ab0_mod8 hab (by decide) (by omega), harchBnd, by omega, by omega⟩
    ipm frame
  ipm intro ⟨pure pa11, pure sa11, pure hP11, hsr', hu5632_344', hheap11⟩
  rcases hP11 with ⟨hpa11, hsa11⟩
  ipm have [hu5632_48, hu5680_296] consuming [hu5632_344'] by u_split_ab (ab 0) 5632 48 296 5680
  ipm have hu5680_1632 consuming [hu5680_296, hu5976_1336] by u_merge_ab (ab 0) 5680 296 1336 5976
  -- Step to callInd 0 21 (store_session)
  hs_step_ops
  have h32p : mallocPhysCost 32 ≤ 140000 := by decide
  have h32s : mallocSlotsCost 32 ≤ 32 := mallocSlotsCost_le_32 32
  have hmp32 : mallocPhysCost 32 ≤ pa11 := by omega
  have hms32 : mallocSlotsCost 32 ≤ sa11 := by omega
  hs_ind 21, 3, 2, (E.hs.store_session_ok sessPtr remotePtr (ab 0 + 296#64) pa11 sa11), storeSessionSpec, [hheap11] by
    ipm goal split left []; · ipm goal pure; exact ⟨rfl, rfl, rfl, hmp32, hms32⟩
    ipm frame
  ipm intro futPtr; ipm intro futVt; ipm intro [pure hfutVtEq, hfutBox, hheap11a]
  subst hfutVtEq
  hs_step_ops
  have hpa11a : sops.sessPollPhys ≤ pa11 - mallocPhysCost 32 := by omega
  have hsa11a : sops.sessPollSlots ≤ sa11 - mallocSlotsCost 32 := by omega
  hs_ind_sret 2, 2,
    (E.hs.poll_store_session_ok (ab 0 + 5632#64) futPtr sessPtr remotePtr (ab 0 + 296#64)
      dqR .full chSess rName rDev (pops.promotePrev prev curr) (some newSd)
      (pa11 - mallocPhysCost 32) (sa11 - mallocSlotsCost 32)),
    storeSessionPollSpec, [hu5632_48, hfutBox, hsessDir, hremRef, hsr', hheap11a] by
    ipm goal split left []
    · ipm goal pure
      exact ⟨rfl, rfl, ab0_mod8 hab (by decide) (by omega), ab0_bound hab (by omega), hrnLen, hchSessLen, hserBnd, hpa11a, hsa11a⟩
    ipm frame
  ipm intro ⟨pure pa12, pure sa12, pure hP12, hpollRes, hfutBox1, hremRef', hsr'', hheap12⟩
  rcases hP12 with ⟨hpa12, hsa12⟩
  -- Restore InitiateLocals & CliAddressOwn
  ipm have hloc' consuming [hlocW, hremL, hsessL, hsessVtL, hidL, hidVtL, hbunL, h264L, h272L, h288L] by sepImp_mp _ _
  ipm have hremOwn' consuming [hremW, hremRef'] by sepImp_mp _ _
  -- Helper for b204..b208 future drop
  have hdrop204 : ∀ (w0 w1 w2 w3 w4 w5 : BitVec 64),
      (ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id) .discarded (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id) ∗
       ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id + 8#64) .discarded 32#64 ∗
       ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id + 16#64) .discarded 8#64 ∗
       ptsToU64 (ab 0 + 5640#64) .full w1 ∗ ptsToU64 (ab 0 + 5648#64) .full w2 ∗
       ptsToU64 (ab 0 + 5656#64) .full w3 ∗ ptsToU64 (ab 0 + 5664#64) .full w4 ∗
       ptsToU64 (ab 0 + 5672#64) .full w5 ∗ ptsToU64 (ab 0 + 5632#64) .full w0 ∗
       ptsTo (ab 0 + 1472#64) .full (Val.encodeLE .w64 (.int .w64 futPtr)) ∗
       ptsTo (ab 0 + 1480#64) .full (Val.encodeLE .w64 (.int .w64 (pl.atomAddr storeSessionFutVtAtom.id))) ∗
       BoxedFuture32Ptr3Own m.Block futPtr sessPtr remotePtr (ab 0 + 296#64) 1#8 ∗
       m.Heap pa12 sa12 ∗
       ((ptsToUninit (ab 0 + 1472#64) 16 ∗ ptsToUninit (ab 0 + 5632#64) 48 ∗ m.Heap pa12 sa12) -∗
         hsWpBlock pl ctx m pops sops ab retPost tailPost 208
           [.int .w64 sretPtr, .int .w64 w0, .int .w64 (ab 0 + 1120#64),
            .int .w64 w5, .int .w64 w4, .int .w64 w2, .int .w64 w1, .int .w64 w3])) ⊢
      hsWpBlock pl ctx m pops sops ab retPost tailPost 204
        [.int .w64 sretPtr, .int .w64 w0, .int .w64 (ab 0 + 1120#64)] := by
    intro w0 w1 w2 w3 w4 w5
    ipm enter as [hvt0', hvt8', hvt16', hw1, hw2, hw3, hw4, hw5, hw0, h1472', h1480', hfut1, hheap12', hk208]
    v5_ipm_do prog_enter
    hs_step_ops
    have h206 :
        (ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id + 8#64) .discarded 32#64 ∗
         ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id + 16#64) .discarded 8#64 ∗
         ptsToU64 (ab 0 + 5640#64) .full w1 ∗ ptsToU64 (ab 0 + 5648#64) .full w2 ∗
         ptsToU64 (ab 0 + 5656#64) .full w3 ∗ ptsToU64 (ab 0 + 5664#64) .full w4 ∗
         ptsToU64 (ab 0 + 5672#64) .full w5 ∗ ptsToU64 (ab 0 + 5632#64) .full w0 ∗
         ptsTo (ab 0 + 1472#64) .full (Val.encodeLE .w64 (.int .w64 futPtr)) ∗
         ptsTo (ab 0 + 1480#64) .full (Val.encodeLE .w64 (.int .w64 (pl.atomAddr storeSessionFutVtAtom.id))) ∗
         BoxedFuture32Ptr3Own m.Block futPtr sessPtr remotePtr (ab 0 + 296#64) 1#8 ∗ m.Heap pa12 sa12 ∗
         ((ptsToUninit (ab 0 + 1472#64) 16 ∗ ptsToUninit (ab 0 + 5632#64) 48 ∗ m.Heap pa12 sa12) -∗
           hsWpBlock pl ctx m pops sops ab retPost tailPost 208
             [.int .w64 sretPtr, .int .w64 w0, .int .w64 (ab 0 + 1120#64),
              .int .w64 w5, .int .w64 w4, .int .w64 w2, .int .w64 w1, .int .w64 w3])) ⊢
        hsWpBlock pl ctx m pops sops ab retPost tailPost 206
          [.int .w64 sretPtr, .int .w64 w0, .int .w64 (ab 0 + 1120#64), .int .w64 w5,
           .int .w64 (pl.atomAddr storeSessionFutVtAtom.id), .int .w64 w4,
           .int .w64 w2, .int .w64 w1, .int .w64 w3, .int .w64 futPtr] := by
      ipm enter as [hvt8'', hvt16'', hw1, hw2, hw3, hw4, hw5, hw0, h1472', h1480', hfut1, hheap12', hk208]
      v5_ipm_do prog_enter
      hs_step_ops
      v5_ipm_do prog_enter
      hs_step_ops
      ipm update [pure hfutNz, hfutU, hfutBlk] consuming [hfut1] by
        reclaim_boxed32Ptr3 m.Block futPtr sessPtr remotePtr (ab 0 + 296#64) 1#8
      ipm update u1472 consuming [h1472'] by u_reclaim_enc _ _
      ipm update u1480 consuming [h1480'] by u_reclaim_enc _ _
      ipm update u5632 consuming [hw0] by u_reclaim8 _ _
      ipm update u5640 consuming [hw1] by u_reclaim8 _ _
      ipm update u5648 consuming [hw2] by u_reclaim8 _ _
      ipm update u5656 consuming [hw3] by u_reclaim8 _ _
      ipm update u5664 consuming [hw4] by u_reclaim8 _ _
      ipm update u5672 consuming [hw5] by u_reclaim8 _ _
      ipm have hu1472_16 consuming [u1472, u1480] by u_merge_ab (ab 0) 1472 8 8 1480
      ipm have m5a consuming [u5632, u5640] by u_merge_ab (ab 0) 5632 8 8 5640
      ipm have m5b consuming [m5a, u5648] by u_merge_ab (ab 0) 5632 16 8 5648
      ipm have m5c consuming [m5b, u5656] by u_merge_ab (ab 0) 5632 24 8 5656
      ipm have m5d consuming [m5c, u5664] by u_merge_ab (ab 0) 5632 32 8 5664
      ipm have hu5632_48' consuming [m5d, u5672] by u_merge_ab (ab 0) 5632 40 8 5672
      hs_exec 1, 4, 3, 0, (E.deallocOk futPtr 32 pa12 sa12), freeBlockNoRefundSpec, [hfutU, hfutBlk, hheap12'] by
        ipm goal split left []; · ipm goal pure; exact ⟨rfl, hfutNz.1⟩
        ipm frame
      ipm intro hheap12''
      hs_step_ops
      ipm goal apply hyp hk208; ipm frame
    by_cases hdrop0 : pl.atomAddr cliDropGlueGetIdentityClosureAtom.id = 0#64
    · rw [hdrop0, show (0#64 == 0#64) = true from rfl]; simp only [↓reduceIte]
      ipm goal apply by h206; ipm frame
    · rw [beq_eq_false_iff_ne.mpr hdrop0]; simp only [Bool.false_eq_true, ↓reduceIte]
      v5_ipm_do prog_enter
      hs_step_ops
      hs_ind 3, 1, 1, E.hs.fut_drop_noop_ok, noopRetSpec, [] by ipm frame
      ipm intro _; ipm intro _
      hs_step_ops
      ipm goal apply by h206; ipm frame
  cases henc : sops.sessEnc (pops.promotePrev prev curr) (some newSd) with
  | none =>
    ipm have [hresPoll, hsessDir'] from hyp hpollRes
    ipm have hspeRel consuming [hresPoll] by relocHead_speAny m.Block (ab 0 + 5632#64) sretPtr hsret48
    ipm have ⟨pure wSpe, pure bs40, pure hWsp, hwSpe, hbs40, hspeW⟩ from hyp hspeRel
    ipm have [hw1, hw2, hw3, hw4, hw5] consuming [hbs40] by
      Entails.of_eq (show ptsTo ((ab 0 + 5632#64) + 8#64) .full bs40 =
          (ptsToU64 (ab 0 + 5640#64) .full (word64OfBytesLE bs40 0) ∗
           ptsToU64 (ab 0 + 5648#64) .full (word64OfBytesLE (bs40.drop 8) 0) ∗
           ptsToU64 (ab 0 + 5656#64) .full (word64OfBytesLE (bs40.drop 16) 0) ∗
           ptsToU64 (ab 0 + 5664#64) .full (word64OfBytesLE (bs40.drop 24) 0) ∗
           ptsToU64 (ab 0 + 5672#64) .full (word64OfBytesLE (bs40.drop 32) 0)) by
        rw [ab_add (ab 0) (a := 5632) (b := 8) (c := 5640) rfl,
            split_ptsTo_40_5x64 (ab 0 + 5640#64) hWsp.2,
            ab_add (ab 0) (a := 5640) (b := 8) (c := 5648) rfl,
            ab_add (ab 0) (a := 5640) (b := 16) (c := 5656) rfl,
            ab_add (ab 0) (a := 5640) (b := 24) (c := 5664) rfl,
            ab_add (ab 0) (a := 5640) (b := 32) (c := 5672) rfl])
    hs_step_ops
    have hw3 : (wSpe + 3#64 == 0#64) = false := beq_eq_false_iff_ne.mpr (neg3_add3_ne_zero_iff hWsp.1.2)
    rw [hw3]; simp only [Bool.not_false, ↓reduceIte]
    ipm goal apply by hdrop204 wSpe (word64OfBytesLE bs40 0) (word64OfBytesLE (bs40.drop 8) 0)
      (word64OfBytesLE (bs40.drop 16) 0) (word64OfBytesLE (bs40.drop 24) 0) (word64OfBytesLE (bs40.drop 32) 0)
    ipm goal split left [hvt0]; · ipm frame
    ipm goal split left [hvt8]; · ipm frame
    ipm goal split left [hvt16]; · ipm frame
    ipm goal split left [hw1]; · ipm frame
    ipm goal split left [hw2]; · ipm frame
    ipm goal split left [hw3]; · ipm frame
    ipm goal split left [hw4]; · ipm frame
    ipm goal split left [hw5]; · ipm frame
    ipm goal split left [hwSpe]; · ipm frame
    ipm frame
    ipm intro [hu1472_16, hu5632_48', hheap12']
    v5_ipm_do prog_enter
    hs_step_ops
    have hw2ne : (wSpe + 2#64 == 0#64) = false := beq_eq_false_iff_ne.mpr (neg2_add2_ne_zero_iff hWsp.1.1)
    rw [hw2ne]; simp only [Bool.not_false, ↓reduceIte]
    have : AtomSep.IPM.ElimBupd (hsWpBlock pl ctx m pops sops ab retPost tailPost 215
        [.int .w64 sretPtr, .int .w64 wSpe, .int .w64 (ab 0 + 1120#64),
         .int .w64 (word64OfBytesLE (bs40.drop 32) 0), .int .w64 (word64OfBytesLE (bs40.drop 24) 0),
         .int .w64 (word64OfBytesLE (bs40.drop 8) 0), .int .w64 (word64OfBytesLE bs40 0),
         .int .w64 (word64OfBytesLE (bs40.drop 16) 0)]) :=
      hs_wpBlock_elimBupd_of_pures_load [(.allocaAddr 0 1465, [])] .w8 0 _ (by rfl) (by rfl)
    ipm have hflag0 consuming [H31] by Entails.of_eq (enc8_to_u8 _ _)
    ipm update [pure hkpkNz, hu664, hkptr, hklen, hu1080, hku, hkblk] consuming [hparams] by
      params45a_err_open m (ab 0) kpkClonePtr ourIk ourIdSk baseKp bundle selfS hkpkLen
    ipm goal apply by
      hs_blk215_err_cleanup E retPost tailPost sretPtr wSpe
        (word64OfBytesLE bs40 0) (word64OfBytesLE (bs40.drop 8) 0) (word64OfBytesLE (bs40.drop 16) 0)
        (word64OfBytesLE (bs40.drop 24) 0) (word64OfBytesLE (bs40.drop 32) 0)
        hWsp.1.2 kpkClonePtr hkpkNz none (pops.promotePrev prev curr) (some newSd) pa12 sa12
    ipm goal split left [hu1120_344, hflag0]; · ipm frame
    ipm goal split left [hkptr]; · ipm frame
    ipm goal split left [hklen]; · ipm frame
    ipm goal split left [hku]; · ipm frame
    ipm goal split left [hkblk]; · ipm frame
    ipm goal split left [hsr'']; · ipm frame
    ipm goal split left [hsret]; · ipm frame
    ipm goal split left [hheap12']; · ipm frame
    ipm intro [hu1064, hu1120', hu1465', hu296, hsw0, hst40, hheapEnd]
    ipm have hu1080_a consuming [hu1080, hu1120'] by u_merge_ab (ab 0) 1080 40 344 1120
    ipm have hu1080_385 consuming [hu1080_a, hu1464_1] by u_merge_ab (ab 0) 1080 384 1 1464
    ipm have hu1466_22 consuming [hu1466_6, hu1472_16] by u_merge_ab (ab 0) 1466 6 16 1472
    ipm have hu1466_30' consuming [hu1466_22, hu1488_8] by u_merge_ab (ab 0) 1466 22 8 1488
    ipm have hu1520_a consuming [hu1520_4112, hu5632_48'] by u_merge_ab (ab 0) 1520 4112 48 5632
    ipm have hu1520_all consuming [hu1520_a, hu5680_1632] by u_merge_ab (ab 0) 1520 4160 1632 5680
    ipm have [hu0_96, hu96_32] consuming [hu0_128] by u_split (k := 128) (m := 96) (n := 32) rfl rfl
    ipm have [hu96_16, hu112_16] consuming [hu96_32] by u_split_ab (ab 0) 96 16 16 112
    ipm update hu7312 consuming [hu0_96, hu96_16, hu112_16, hloc', hu296, hu664, hu1064, hu1080_385, hu1465', hu1466_30', hwk, hu1520_all] by
      hs_blk150_reclaim_rest pl (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr
    ipm have hst40' consuming [hst40] by
      Entails.of_eq (congrArg (ptsTo (sretPtr + 8#64) .full) (pack_leBytes64_5 hWsp.2))
    ipm have hspeAny consuming [hspeW, hsw0, hst40'] by sepImp_mp _ _
    ipm have hres consuming [hspeAny] by
      (show SignalProtocolErrorAnyOwn m.Block sretPtr .full ⊢ PollReadyUnitResultOwn m.Block sretPtr false by
        dsimp only [PollReadyUnitResultOwn]; simp only [Bool.false_eq_true, ↓reduceIte]; exact Entails.rfl)
    ipm have hcont' consuming [hcont] by sepForall2_elim pa12 sa12
    ipm goal apply hyp hcont'
    ipm goal split left []; · ipm goal pure; exact ⟨by omega, by omega⟩
    ipm frame
  | some serBs =>
    ipm have [hresPoll, hsessDir'] from hyp hpollRes
    ipm have hresPoll' consuming [hresPoll] by
      (show PollReadyUnitResultOwn m.Block (ab 0 + 5632#64) true ⊢
          ∃ₛ tail40 : List (BitVec 8),
            ⌜(ab 0 + 5632#64).toNat + 48 ≤ 2 ^ 64 ∧ tail40.length = 40⌝ ∗
            ptsToU64 (ab 0 + 5632#64) .full resultOkNeg2Word ∗
            ptsTo ((ab 0 + 5632#64) + 8#64) .full tail40 by
        dsimp only [PollReadyUnitResultOwn]; simp only [↓reduceIte]; exact Entails.rfl)
    ipm have ⟨pure tail40, pure hT, hneg2, htail40⟩ from hyp hresPoll'
    ipm have [hw1, hw2, hw3, hw4, hw5] consuming [htail40] by
      Entails.of_eq (show ptsTo ((ab 0 + 5632#64) + 8#64) .full tail40 =
          (ptsToU64 (ab 0 + 5640#64) .full (word64OfBytesLE tail40 0) ∗
           ptsToU64 (ab 0 + 5648#64) .full (word64OfBytesLE (tail40.drop 8) 0) ∗
           ptsToU64 (ab 0 + 5656#64) .full (word64OfBytesLE (tail40.drop 16) 0) ∗
           ptsToU64 (ab 0 + 5664#64) .full (word64OfBytesLE (tail40.drop 24) 0) ∗
           ptsToU64 (ab 0 + 5672#64) .full (word64OfBytesLE (tail40.drop 32) 0)) by
        rw [ab_add (ab 0) (a := 5632) (b := 8) (c := 5640) rfl,
            split_ptsTo_40_5x64 (ab 0 + 5640#64) hT.2,
            ab_add (ab 0) (a := 5640) (b := 8) (c := 5648) rfl,
            ab_add (ab 0) (a := 5640) (b := 16) (c := 5656) rfl,
            ab_add (ab 0) (a := 5640) (b := 24) (c := 5664) rfl,
            ab_add (ab 0) (a := 5640) (b := 32) (c := 5672) rfl])
    hs_step_ops
    ipm goal apply by hdrop204 resultOkNeg2Word
      (word64OfBytesLE tail40 0) (word64OfBytesLE (tail40.drop 8) 0)
      (word64OfBytesLE (tail40.drop 16) 0) (word64OfBytesLE (tail40.drop 24) 0)
      (word64OfBytesLE (tail40.drop 32) 0)
    ipm goal split left [hvt0]; · ipm frame
    ipm goal split left [hvt8]; · ipm frame
    ipm goal split left [hvt16]; · ipm frame
    ipm goal split left [hw1]; · ipm frame
    ipm goal split left [hw2]; · ipm frame
    ipm goal split left [hw3]; · ipm frame
    ipm goal split left [hw4]; · ipm frame
    ipm goal split left [hw5]; · ipm frame
    ipm goal split left [hneg2]; · ipm frame
    ipm frame
    ipm intro [hu1472_16, hu5632_48', hheap12']
    v5_ipm_do prog_enter
    hs_step_ops
    rw [show (!resultOkNeg2Word + 2#64 == 0#64) = false from by decide]; simp only [Bool.false_eq_true, ↓reduceIte]
    -- Now at b209 (load-headed)! Reclaim params45a & flag0, call hs_blk209_ok_cleanup
    have : AtomSep.IPM.ElimBupd (hsWpBlock pl ctx m pops sops ab retPost tailPost 209
        [.int .w64 sretPtr, .int .w64 (word64OfBytesLE (tail40.drop 24) 0),
         .int .w64 (word64OfBytesLE (tail40.drop 8) 0), .int .w64 (word64OfBytesLE tail40 0),
         .int .w64 (word64OfBytesLE (tail40.drop 16) 0)]) :=
      hs_wpBlock_elimBupd_of_pures_load [(.allocaAddr 0 1072, [])] .w64 0 _ (by rfl) (by rfl)
    ipm update hu1465 consuming [H30] by u_reclaim_enc _ _
    ipm update [pure hkpkNz, hu664, hkptr, hklen, hu1080, hku, hkblk] consuming [hparams] by
      params45a_err_open m (ab 0) kpkClonePtr ourIk ourIdSk baseKp bundle selfS hkpkLen
    ipm goal apply by
      hs_blk209_ok_cleanup E retPost tailPost sretPtr
        (word64OfBytesLE (tail40.drop 24) 0) (word64OfBytesLE (tail40.drop 8) 0)
        (word64OfBytesLE tail40 0) (word64OfBytesLE (tail40.drop 16) 0)
        kpkClonePtr hsret48 hkpkNz (pops.promotePrev prev curr) newSd pa12 sa12
    ipm goal split left [hkptr]; · ipm frame
    ipm goal split left [hklen]; · ipm frame
    ipm goal split left [hku]; · ipm frame
    ipm goal split left [hkblk]; · ipm frame
    ipm goal split left [hu1465]; · ipm frame
    ipm goal split left [hsr'']; · ipm frame
    ipm goal split left [hsret]; · ipm frame
    ipm goal split left [hheap12']; · ipm frame
    ipm intro [hu1064, hu1465', hu296, hokRes, hheapEnd]
    ipm have hu1080_a consuming [hu1080, hu1120_344] by u_merge_ab (ab 0) 1080 40 344 1120
    ipm have hu1080_385 consuming [hu1080_a, hu1464_1] by u_merge_ab (ab 0) 1080 384 1 1464
    ipm have hu1466_22 consuming [hu1466_6, hu1472_16] by u_merge_ab (ab 0) 1466 6 16 1472
    ipm have hu1466_30' consuming [hu1466_22, hu1488_8] by u_merge_ab (ab 0) 1466 22 8 1488
    ipm have hu1520_a consuming [hu1520_4112, hu5632_48'] by u_merge_ab (ab 0) 1520 4112 48 5632
    ipm have hu1520_all consuming [hu1520_a, hu5680_1632] by u_merge_ab (ab 0) 1520 4160 1632 5680
    ipm have [hu0_96, hu96_32] consuming [hu0_128] by u_split (k := 128) (m := 96) (n := 32) rfl rfl
    ipm have [hu96_16, hu112_16] consuming [hu96_32] by u_split_ab (ab 0) 96 16 16 112
    ipm update hu7312 consuming [hu0_96, hu96_16, hu112_16, hloc', hu296, hu664, hu1064, hu1080_385, hu1465', hu1466_30', hwk, hu1520_all] by
      hs_blk150_reclaim_rest pl (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr
    ipm have hcont' consuming [hcont] by sepForall2_elim pa12 sa12
    ipm goal apply hyp hcont'
    ipm goal split left []; · ipm goal pure; exact ⟨by omega, by omega⟩
    ipm frame

set_option maxHeartbeats 400000 in
/-- Combined Stage 2b4 (`b154..b223 → retPost []`): builds the `SessionState`, updates
unacknowledged pre-key fields, polls `get_local_registration_id`, `save_identity`,
`SessionRecord::promote_state`, and `store_session`, and cleans up all frame/heap resources. -/
theorem hs_stage2b4_session_store {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortP : SepProp}
    (E : HsEnv ctx m F K pops sops abortP) {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : HsHab sp0 ab)
    (retPost tailPost : List Val → SepProp)
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr ctPtr ctLen : BitVec 64)
    {dqR dqB dqFs : Dfrac} (tree : FsTree) (chIdOwn chIdPeers chSess : DirChanges)
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp sendKp : KeyPair)
    (bundle : PreKeyBundleData) (selfS : Bool)
    (ctBs sendRk pqState : List (BitVec 8)) (ck sendCk : ChainKey)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    {pa6 sa6 : Nat}
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hidBnd : idPtr.toNat + 80 ≤ 2 ^ 64)
    (hrnLen : rName.length ≤ 8180)
    (hchPeersLen : chIdPeers.length ≤ 64)
    (hchSessLen : chSess.length ≤ 64)
    (hkpkLen : bundle.kyberPreKeyPublicRaw.length = 1568)
    (hsrk32 : sendRk.length = 32)
    (hunack : pops.allowSetUnack)
    (hvalidReg : DirValidRead tree [] chIdOwn regIdFileBytes)
    (hvalidPeers : DirValidRead tree identitiesDirBytes chIdPeers rName)
    (harchBnd : pops.archiveCurrBounded curr)
    (hserBnd : ∀ localRegId,
      evalGetLocalRegId tree.entries chIdOwn = some localRegId →
      (evalPeerIdentity tree.entries chIdPeers rName).isSome →
      sops.sessSerBounded (pops.promotePrev prev curr)
        (some (initBuildSessionState ourIk bundle baseKp.publicKey sendKp sendRk ck sendCk pqState ctBs localRegId)))
    (hpa6 : stage2b4Phys pops sops ≤ pa6) (hsa6 : stage2b4Slots pops sops ≤ sa6)
    [∀ rv, AtomSep.IPM.ElimBupd (retPost rv)] :
    (ctx ∗
      ptsToUninit (ab 0) 96 ∗
      ptsToU64 (ab 0 + 96#64) .full ctPtr ∗
      ptsToU64 (ab 0 + 104#64) .full ctLen ∗
      ptsToU64 (ab 0 + 112#64) .full (ab 0 + 1032#64) ∗
      ptsToU64 (ab 0 + 120#64) .full (ab 0 + 968#64) ∗
      BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗
      InitiateLocals pl (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr ∗
      SessionRecordRawOwn m.Block (ab 0 + 296#64) .full prev curr ∗
      InitiateParams75c m (ab 0) kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
      InitiateWakerSlots pl (ab 0) ∗
      ptsToUninit (ab 0 + 1520#64) 736 ∗
      ChainKeyAt (ab 0 + 2256#64) .full ck ∗
      ptsToUninit (ab 0 + 2292#64) 44 ∗
      ChainKeyAt (ab 0 + 2336#64) .full sendCk ∗
      ptsToUninit (ab 0 + 2372#64) 124 ∗
      KeyPairAt (ab 0 + 2496#64) .full sendKp ∗
      ptsToUninit (ab 0 + 2560#64) 1504 ∗
      ptsToU64 (ab 0 + 4064#64) .full 0#64 ∗
      RustVecU8Own m.Block (ab 0 + 4072#64) .full pqState ∗
      ptsToUninit (ab 0 + 4096#64) 3136 ∗
      ptsTo (ab 0 + 7232#64) .full sendRk ∗
      ptsToUninit (ab 0 + 7264#64) 48 ∗
      CliAddressOwn m.Block remotePtr dqR rName rDev ∗
      PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
      DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
      DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
      DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
      openatCap ∗ fsTreeOwn dqFs tree ∗
      ptsToUninit sretPtr 48 ∗ m.Heap pa6 sa6 ∗
      (match evalGetLocalRegId tree.entries chIdOwn with
       | none =>
         ∀ₛ (pa' sa' : Nat),
           (⌜pa6 - stage2b4Phys pops sops ≤ pa' ∧ sa6 - stage2b4Slots pops sops ≤ sa'⌝ ∗
             ctx ∗ ptsToUninit (ab 0) 7312 ∗ PollReadyUnitResultOwn m.Block sretPtr false ∗
             CliAddressOwn m.Block remotePtr dqR rName rDev ∗
             PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
             DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
             DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
             DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
             openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa' sa') -∗
           retPost []
       | some localRegId =>
         match evalPeerIdentity tree.entries chIdPeers rName with
         | none =>
           ∀ₛ (pa' sa' : Nat),
             (⌜pa6 - stage2b4Phys pops sops ≤ pa' ∧ sa6 - stage2b4Slots pops sops ≤ sa'⌝ ∗
               ctx ∗ ptsToUninit (ab 0) 7312 ∗ PollReadyUnitResultOwn m.Block sretPtr false ∗
               CliAddressOwn m.Block remotePtr dqR rName rDev ∗
               PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
               DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
               DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
               DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
               openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa' sa') -∗
             retPost []
         | some _ =>
           let chIdPeers' := dirUpsert chIdPeers rName bundle.identityKey.publicKey.serialize
           let newSd := initBuildSessionState ourIk bundle baseKp.publicKey sendKp sendRk ck sendCk pqState ctBs localRegId
           match sops.sessEnc (pops.promotePrev prev curr) (some newSd) with
           | none =>
             ∀ₛ (pa' sa' : Nat),
               (⌜pa6 - stage2b4Phys pops sops ≤ pa' ∧ sa6 - stage2b4Slots pops sops ≤ sa'⌝ ∗
                 ctx ∗ ptsToUninit (ab 0) 7312 ∗ PollReadyUnitResultOwn m.Block sretPtr false ∗
                 CliAddressOwn m.Block remotePtr dqR rName rDev ∗
                 PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
                 DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
                 DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
                 DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers' ∗
                 openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa' sa') -∗
               retPost []
           | some serBs =>
             ∀ₛ (pa' sa' : Nat),
               (⌜pa6 - stage2b4Phys pops sops ≤ pa' ∧ sa6 - stage2b4Slots pops sops ≤ sa'⌝ ∗
                 ctx ∗ ptsToUninit (ab 0) 7312 ∗ PollReadyUnitResultOwn m.Block sretPtr true ∗
                 CliAddressOwn m.Block remotePtr dqR rName rDev ∗
                 PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
                 DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full
                   (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗
                 DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
                 DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers' ∗
                 openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa' sa') -∗
               retPost [])) ⊢
    hsWpBlock pl ctx m pops sops ab retPost tailPost 154
      [.int .w64 sretPtr, .int .w64 (ab 0 + 7312#64), .int .w64 (ab 0 + 840#64),
       .int .w64 (ab 0 + 904#64), .int .w64 (ab 0 + 7232#64)] := by
  dsimp only
  ipm enter as [hctx, hu0_96, hctPtr, hctLenS, h112, h120, hboxCt, hloc, hsr, hparams, hwk,
    hu1520, hck, hu2292, hsendCk, hu2372, hsendKp, hu2560, htag0, hpqVec, hu4096, hsendRk, hu7264,
    hremOwn, hbundle, hsessDir, hidOwn, hidPeers, hopen, hfs, hsret, hheap6, hcont]
  ipm have [hctx1, hctx] consuming [hctx] by Entails.of_eq (AtomSep.pers_dup ctx)
  -- 1. b154..b156: SessionState build + reloc + log skip → b160
  ipm goal apply by
    hs_blk154_to_160_build_reloc E hab retPost tailPost sretPtr kpkClonePtr ctPtr ctLen
      ourIk ourIdSk baseKp sendKp bundle selfS ctBs sendRk pqState ck sendCk
      (pa6 := pa6) (sa6 := sa6) hsrk32
      (by unfold stage2b4Phys at hpa6; omega) (by unfold stage2b4Slots at hsa6; omega)
  ipm goal split left [hctx1]; · ipm frame
  ipm goal split left [hu0_96]; · ipm frame
  ipm goal split left [hctPtr]; · ipm frame
  ipm goal split left [hctLenS]; · ipm frame
  ipm goal split left [h112]; · ipm frame
  ipm goal split left [h120]; · ipm frame
  ipm goal split left [hboxCt]; · ipm frame
  ipm goal split left [hparams]; · ipm frame
  ipm goal split left [hu1520]; · ipm frame
  ipm goal split left [hck]; · ipm frame
  ipm goal split left [hu2292]; · ipm frame
  ipm goal split left [hsendCk]; · ipm frame
  ipm goal split left [hu2372]; · ipm frame
  ipm goal split left [hsendKp]; · ipm frame
  ipm goal split left [hu2560]; · ipm frame
  ipm goal split left [htag0]; · ipm frame
  ipm goal split left [hpqVec]; · ipm frame
  ipm goal split left [hu4096]; · ipm frame
  ipm goal split left [hsendRk]; · ipm frame
  ipm goal split left [hu7264]; · ipm frame
  ipm goal split left [hheap6]; · ipm frame
  ipm intro pa7; ipm intro sa7
  ipm intro [pure hP7, hu0_128, hparams45a, hss3, hu1464_1, hflag1, hu1466_30, hu1520_5792, hheap7]
  rcases hP7 with ⟨hpa7, hsa7⟩
  -- 2. b160, b180..b184: unack pre-key + get_local_registration_id poll → b185 (or b215)
  ipm goal apply by
    hs_blk160_unack_get_reg E hab retPost tailPost sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr
      (dqB := dqB) (dqFs := dqFs) tree chIdOwn ourIk ourIdSk baseKp sendKp bundle selfS
      ctBs sendRk pqState ck sendCk prev curr (pa7 := pa7) (sa7 := sa7)
      hsret48 hkpkLen hunack hvalidReg
      (by unfold stage2b4Phys at hpa6; omega) (by unfold stage2b4Slots at hsa6; omega)
  ipm goal split left [hctx]; · ipm frame
  ipm goal split left [hu0_128]; · ipm frame
  ipm goal split left [hloc]; · ipm frame
  ipm goal split left [hsr]; · ipm frame
  ipm goal split left [hparams45a]; · ipm frame
  ipm goal split left [hss3]; · ipm frame
  ipm goal split left [hu1464_1]; · ipm frame
  ipm goal split left [hflag1]; · ipm frame
  ipm goal split left [hu1466_30]; · ipm frame
  ipm goal split left [hwk]; · ipm frame
  ipm goal split left [hu1520_5792]; · ipm frame
  ipm goal split left [hbundle]; · ipm frame
  ipm goal split left [hidOwn]; · ipm frame
  ipm goal split left [hopen]; · ipm frame
  ipm goal split left [hfs]; · ipm frame
  ipm goal split left [hsret]; · ipm frame
  ipm goal split left [hheap7]; · ipm frame
  cases hreg : evalGetLocalRegId tree.entries chIdOwn with
  | none =>
    ipm intro pa9; ipm intro sa9
    ipm intro [pure hP9, hctxE, hu7312, hres, hbundle', hidOwn', hopen', hfs', hheap9]
    rcases hP9 with ⟨hpa9, hsa9⟩
    ipm have hcont' consuming [hcont] by sepForall2_elim pa9 sa9
    ipm goal apply hyp hcont'
    ipm goal split left []
    · ipm goal pure; unfold stage2b4Phys stage2b4Slots; omega
    ipm frame
  | some localRegId =>
    ipm intro wReg; ipm intro pa9; ipm intro sa9
    ipm intro [pure hP9, hctx9, hu0_128', hloc', hsr', hparams45a', hssPre, hu1464_1', hflag1', hu1466_6, h1472, hu1480_16,
      hwk', hu1520_5792', hbundle', hidOwn', hopen', hfs', hsret', hheap9]
    rcases hP9 with ⟨hwReg, hpa9, hsa9⟩
    -- 3. b185, b196..b200: store reg IDs + save_identity poll → b201 (or b215)
    ipm goal apply by
      hs_blk185_save_identity E hab retPost tailPost sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr wReg
        (dqR := dqR) (dqB := dqB) (dqFs := dqFs) tree chIdPeers rName rDev
        ourIk ourIdSk baseKp sendKp bundle selfS ctBs sendRk pqState ck sendCk localRegId prev curr
        (pa9 := pa9) (sa9 := sa9) hwReg hsret48 hidBnd hrnLen hchPeersLen hkpkLen hvalidPeers
        (by unfold stage2b4Phys at hpa6; omega) (by unfold stage2b4Slots at hsa6; omega)
    ipm goal split left [hctx9]; · ipm frame
    ipm goal split left [hu0_128']; · ipm frame
    ipm goal split left [hloc']; · ipm frame
    ipm goal split left [hsr']; · ipm frame
    ipm goal split left [hparams45a']; · ipm frame
    ipm goal split left [hssPre]; · ipm frame
    ipm goal split left [hu1464_1']; · ipm frame
    ipm goal split left [hflag1']; · ipm frame
    ipm goal split left [hu1466_6]; · ipm frame
    ipm goal split left [h1472]; · ipm frame
    ipm goal split left [hu1480_16]; · ipm frame
    ipm goal split left [hwk']; · ipm frame
    ipm goal split left [hu1520_5792']; · ipm frame
    ipm goal split left [hremOwn]; · ipm frame
    ipm goal split left [hbundle']; · ipm frame
    ipm goal split left [hidPeers]; · ipm frame
    ipm goal split left [hopen']; · ipm frame
    ipm goal split left [hfs']; · ipm frame
    ipm goal split left [hsret']; · ipm frame
    ipm goal split left [hheap9]; · ipm frame
    cases hpeer : evalPeerIdentity tree.entries chIdPeers rName with
    | none =>
      ipm intro pa10; ipm intro sa10
      ipm intro [pure hP10, hctxE, hu7312, hres, hremOwn', hbundle'', hidPeers', hopen'', hfs'', hheap10]
      rcases hP10 with ⟨hpa10, hsa10⟩
      ipm have hcont' consuming [hcont] by sepForall2_elim pa10 sa10
      ipm goal apply hyp hcont'
      ipm goal split left []
      · ipm goal pure; unfold stage2b4Phys stage2b4Slots; omega
      ipm frame
    | some peerOpt =>
      ipm intro pa10; ipm intro sa10
      ipm intro [pure hP10, hctx10, hu0_128'', hloc'', hsr'', hparams45a'', hssFull, hu1464_1'', hflag1'', hu1466_30'',
        hwk'', hu1520_5792'', hremOwn', hbundle'', hidPeers', hopen'', hfs'', hsret'', hheap10]
      rcases hP10 with ⟨hpa10, hsa10⟩
      -- 4. b201, b204..b208: promote_state + store_session poll → b209 (or b215)
      ipm goal apply by
        hs_blk201_promote_store E hab retPost tailPost sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr
          (dqR := dqR) chSess rName rDev ourIk ourIdSk baseKp bundle selfS prev curr
          (initBuildSessionState ourIk bundle baseKp.publicKey sendKp sendRk ck sendCk pqState ctBs localRegId)
          (pa10 := pa10) (sa10 := sa10) hsret48 hrnLen hchSessLen hkpkLen harchBnd
          (hserBnd localRegId hreg (by simp [hpeer]))
          (by unfold stage2b4Phys at hpa6; omega) (by unfold stage2b4Slots at hsa6; omega)
      ipm goal split left [hctx10]; · ipm frame
      ipm goal split left [hu0_128'']; · ipm frame
      ipm goal split left [hloc'']; · ipm frame
      ipm goal split left [hsr'']; · ipm frame
      ipm goal split left [hparams45a'']; · ipm frame
      ipm goal split left [hssFull]; · ipm frame
      ipm goal split left [hu1464_1'']; · ipm frame
      ipm goal split left [hflag1'']; · ipm frame
      ipm goal split left [hu1466_30'']; · ipm frame
      ipm goal split left [hwk'']; · ipm frame
      ipm goal split left [hu1520_5792'']; · ipm frame
      ipm goal split left [hremOwn']; · ipm frame
      ipm goal split left [hsessDir]; · ipm frame
      ipm goal split left [hsret'']; · ipm frame
      ipm goal split left [hheap10]; · ipm frame
      dsimp only
      cases henc : sops.sessEnc (pops.promotePrev prev curr)
          (some (initBuildSessionState ourIk bundle baseKp.publicKey sendKp sendRk ck sendCk pqState ctBs localRegId)) with
      | none =>
        ipm intro pa12; ipm intro sa12
        ipm intro [pure hP12, hctxE, hu7312, hres, hremOwn'', hsessDir', hheap12]
        rcases hP12 with ⟨hpa12, hsa12⟩
        ipm have hcont' consuming [hcont] by sepForall2_elim pa12 sa12
        ipm goal apply hyp hcont'
        ipm goal split left []
        · ipm goal pure; unfold stage2b4Phys stage2b4Slots; omega
        ipm frame
      | some serBs =>
        ipm intro pa12; ipm intro sa12
        ipm intro [pure hP12, hctxE, hu7312, hres, hremOwn'', hsessDir', hheap12]
        rcases hP12 with ⟨hpa12, hsa12⟩
        ipm have hcont' consuming [hcont] by sepForall2_elim pa12 sa12
        ipm goal apply hyp hcont'
        ipm goal split left []
        · ipm goal pure; unfold stage2b4Phys stage2b4Slots; omega
        ipm frame

end LibsignalBinary.Proofs.Cli.HandshakeInitiate2b4
