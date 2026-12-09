/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Computational.Bug02.Initiate3
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Common.AtomSepHoareBase
import LibsignalBinary.Proofs.Protocol.Placement
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol2
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
import LibsignalBinary.Proofs.Cli.HandshakeInitiate2b
import LibsignalBinary.Proofs.Cli.HandshakeInitiate2b2
import LibsignalBinary.Proofs.Cli.HandshakeInitiate2b4
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3

/-!
# Mutated `libsignal_cli_handshake::initiate` Stage 4 & Top-Level Contract (`Bug02.Initiate4`)

Proves the final stage (`+0x12e4..+0x1884` + `+0x034c` epilogue) and assembles the end-to-end
AAPCS64 contract `bug02_handshake_initiate_ok` (`HrmSpecs.handshakeInitiateSpec`) for `Bug02`'s
mutated `libsignal_cli_handshake::initiate` on `bug02InitDom`:
- `SessionState::new` -> `with_receiver_chain` -> `with_sender_chain` -> `set_kyber_ciphertext`,
- `344`-byte relocation to `spF + 0x450` and `MaxLogOffCtx` skip (with **zero**
  `set_unacknowledged_{pre_key_message,kyber_pre_key_id}` calls),
- `get_local_registration_id`, registration-ID stores (yielding `bug02BuildSessionState`),
  `save_identity`, `SessionRecord::promote_state`, `store_session`, and happy-path cleanup.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 200000

public section

namespace BugInjection.Proofs.Computational.Bug02.Initiate4

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved AbiCallOk
  StackBelow Reaches emp regsOwn ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  fdCredit fsEntries emp_sepConj sepConj_emp sepConj_assoc sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim pure_sepConj_elim_left sepImp_intro ptsTo_append ptsToUninit_add
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.RFC7748 (x25519Ref)
open CryptoGames.LibsignalSession (ShaCompress PublicKey PrivateKey KeyPair IdentityKey ChainKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Generated.Cli (cst8Atom lanon_003f00a79e91920624d59726495b7b90_51Atom)
open LibsignalBinary.Proofs.Common.AtomSepHoareBase (UninitSegments listNatSum ptsToUninit_eq_segments)
open LibsignalBinary.Proofs.Protocol.Placement (maxLogLevelFilterSym)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  resultOkNeg2Word RustVecU8Own RustVecVecU8Own PublicKeyAt KeyPairAt IdentityKeyAt
  IdentityKeyPairAt ChainKeyAt ProtoSessionData SessionStructureOwn OptSessionStructureOwn
  SessionRecordRawOwn
)
open LibsignalBinary.Proofs.Protocol.DropGlue (
  dropGlueSessionStructureSpec_frameX16 dropGlueSessionStructureSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState coinsDraw coinsDraw_fst_length)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  DirChanges CliHrmModelOps handshakeInitiateSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  addressTextBytes CliAddressRef CliAddressOwn OptPreKeyIdAt OptPublicKeyAt
  PreKeyBundleData PreKeyBundleOwn PollReadyUnitResultOwn DirOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (BoxSliceRegsOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (isSameAccountBool)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol2 (
  protoSessionNew sessionStateNewSpec_frameX16 sessionStateNewSpec_frameX30
  sessionStateWithReceiverChainSpec_frameX16 sessionStateWithReceiverChainSpec_frameX30
  sessionStateWithSenderChainSpec_frameX16 sessionStateWithSenderChainSpec_frameX30
  setKyberCiphertextSpec_frameX16 setKyberCiphertextSpec_frameX30
  sessionRecordPromoteStateSpec_frameX16 sessionRecordPromoteStateSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (spqrInitialStateRes)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  identityStoreVtAtom getLocalRegistrationIdFutVtAtom saveIdentityFutVtAtom storeSessionFutVtAtom
  DynFutureVtableLoaded noopRetSpec dirUpsert DirValidRead regIdFileBytes identitiesDirBytes
  evalGetLocalRegId evalPeerIdentity PollReadyU32ResultOwn PollReadyBoolResultOwn
  BoxedFuture16SelfOwn BoxedFuture32Ptr3Own
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (
  boxed16SelfTraitSpec boxed32Ptr3TraitSpec getLocalRegistrationIdSpec
  getLocalRegistrationIdPollSpec saveIdentitySpec saveIdentityPollSpec
  storeSessionSpec storeSessionPollSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (
  SimdCsEq simdCsEq_upd pure_eq_emp ptsToU64_pair_eq ofNat64_eq_zero_iff
  reloc_vecU8 reloc_sessionStructure
)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  reaches_forget_vecHdr24 reaches_merge_uninit
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (
  SavedRegs96 split_ptsTo_word64 split_ptsTo_word128 reaches_ptsTo_lt_pow64
  reaches_blr_call relocHead_sessionStructure
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (
  reaches_forget_ptsTo_len reaches_forget_u64 reaches_forget_u8 reaches_forget_boxed32Ptr3
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0
  word128OfBytesLE_leBytes128_pair_16 reaches_apply_sub sessionStructure_peek_cap
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate0 (
  initKeyPairFromRaw32 initKemCoins initBuildSecrets initSpqrParams initBuildSessionState
  handshakeInitPhys handshakeInitSlots handshakeInitStack
  reaches_forget_boxed16Self mul24_bv_eq ss_cap_ne_neg1
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate1 (
  regs_eq_of_fields simdCsEq_of_cs reaches_pers_extract reaches_clean_ctx
  cliAddressOwn_as_ref neg1_add1_ne_zero_iff sepImp_mp_swap split_ptsTo_40_5x64
  split_ptsTo_48_6x64 reaches_forget_poll48_5x64
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate2b (
  reaches_forget_keyPair reaches_forget_paramsStack_298
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate2b2 (
  reaches_mono_pre' sub_step le_sub_of_le sub_mono_l
)
open BugInjection.Proofs.Computational.Tier1b.Bug02Witness (
  bug02BuildSessionState bug02InitDom bug02InitEval
)
open BugInjection.Proofs.Computational.Bug02.Carve (bug02InitiateAtom)
open BugInjection.Proofs.Computational.Bug02.Initiate1 (
  Bug02InitiateEnv Bug02InitiateLocals Bug02WakerSlots
  bug02_vt_get_reg_id bug02_vt_save_id bug02_vt_store_session
  bug02_memcpy_uninit_ok bug02_dealloc_ok bug02_initiate_epilogue_34c
  bug02_initiate_prechecks_to_3a8
)
open BugInjection.Proofs.Computational.Bug02.Initiate2 (
  Bug02Params758 bug02_initiate_3a8_to_b64
)
open BugInjection.Proofs.Computational.Bug02.Initiate3 (
  bug02_initiate_b64_to_12e4
)

attribute [local simp]
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dropGlueSessionStructureSpec_frameX16 dropGlueSessionStructureSpec_frameX30
  sessionStateNewSpec_frameX16 sessionStateNewSpec_frameX30
  sessionStateWithReceiverChainSpec_frameX16 sessionStateWithReceiverChainSpec_frameX30
  sessionStateWithSenderChainSpec_frameX16 sessionStateWithSenderChainSpec_frameX30
  setKyberCiphertextSpec_frameX16 setKyberCiphertextSpec_frameX30
  sessionRecordPromoteStateSpec_frameX16 sessionRecordPromoteStateSpec_frameX30
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0
  word128OfBytesLE_leBytes128_pair_16

@[local simp] private theorem readSlice_zero_leBytes64_pair (a b : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := rfl
@[local simp] private theorem word64OfBytesLE_leBytes64_pair_0 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = a := by simp
@[local simp] private theorem word64OfBytesLE_leBytes64_pair_8 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 8 = b := by simp
@[local simp] private theorem truncate8_zeroExtend64 (b : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 b) = b := by bv_omega
@[local simp] private theorem truncate32_zeroExtend64 (w : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 w) = w := by bv_omega
@[local simp] private theorem add_1c80_sub_50 (a : BitVec 64) :
    (a + 0x1c80#64) - 0x50#64 = a + 0x1c30#64 := by bv_omega
@[local simp] private theorem add_1c80_sub_30 (a : BitVec 64) :
    (a + 0x1c80#64) - 0x30#64 = a + 0x1c50#64 := by bv_omega

/-! ## 1. State Predicates, Frame Helpers, & Lenses -/

/-- Prefix of `Bug02Params758` covering `spF + 0x288 .. spF + 0x450` (`456` B) plus `kpkClonePtr`,
leaving `spF + 0x450 .. spF + 0x5c8` (`376` B) carved for `SessionStructureOwn` and poll slots. -/
@[expose] def Bug02Params44a {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (spF kpkClonePtr : BitVec 64) (ourIk : IdentityKey)
    (ourIdSk : PrivateKey) (baseKp : KeyPair) (bundle : PreKeyBundleData) (selfS : Bool) : SepProp :=
  ⌜kpkClonePtr ≠ 0#64 ∧ kpkClonePtr.toNat + 1568 ≤ 2 ^ 64⌝ ∗
  KeyPairAt (spF + 0x288#64) .full baseKp ∗ ptsToUninit (spF + 0x2c8#64) 0x28 ∗
  OptPreKeyIdAt (spF + 0x2f0#64) .full bundle.preKeyId ∗ ptsToUninit (spF + 0x2f8#64) 0x40 ∗
  IdentityKeyPairAt (spF + 0x338#64) .full ourIk ourIdSk ∗ KeyPairAt (spF + 0x378#64) .full baseKp ∗
  IdentityKeyAt (spF + 0x3b8#64) .full bundle.identityKey ∗
  PublicKeyAt (spF + 0x3d8#64) .full bundle.signedPreKeyPublic ∗
  PublicKeyAt (spF + 0x3f8#64) .full bundle.signedPreKeyPublic ∗
  ptsToU64 (spF + 0x418#64) .full kpkClonePtr ∗ ptsToU64 (spF + 0x420#64) .full 1568#64 ∗
  OptPublicKeyAt (spF + 0x428#64) .full bundle.preKeyPublic ∗
  ptsToU8 (spF + 0x449#64) .full (if selfS then 1#8 else 0#8) ∗ ptsToUninit (spF + 0x44a#64) 6 ∗
  ptsTo kpkClonePtr .full bundle.kyberPreKeyPublicRaw ∗ m.Block kpkClonePtr 1568

private abbrev bug02Sd3 (ourIk : IdentityKey) (bundle : PreKeyBundleData) (basePub : PublicKey)
    (sendKp : KeyPair) (sendRk : List (BitVec 8)) (ck sendCk : ChainKey)
    (pqState ctBs : List (BitVec 8)) : ProtoSessionData :=
  { localIdentityPublic := ourIk.serialize
    remoteIdentityPublic := bundle.identityKey.serialize
    rootKey := sendRk
    aliceBaseKey := basePub.serialize
    pqRatchetState := pqState
    receiverChains := [{ senderRatchetKey := bundle.signedPreKeyPublic.serialize
                         senderRatchetKeyPrivate := []
                         messageKeys := []
                         chainKey := some (.ofChainKey ck) }]
    senderChain := some { senderRatchetKey := sendKp.publicKey.serialize
                          senderRatchetKeyPrivate := sendKp.privateKey.bytes.toList
                          messageKeys := []
                          chainKey := some (.ofChainKey sendCk) }
    pendingPreKey := none
    pendingKyberPreKey := some { ciphertext := 8#8 :: ctBs, preKeyId := 0xffffffff#32 }
    sessionVersion := 4#32
    previousCounter := 0#32
    remoteRegistrationId := 0#32
    localRegistrationId := 0#32 }

private theorem uninit_seg (a : BitVec 64) (ns : List Nat) {N : Nat}
    (hsum : listNatSum ns = N := by decide) (hb : listNatSum ns ≤ 2 ^ 64 := by decide) :
    ptsToUninit a N = UninitSegments a ns :=
  hsum ▸ ptsToUninit_eq_segments ns a hb

private theorem bug02_frame_bounds {sp0 : BitVec 64} (hsp0 : sp0.toNat % 16 = 0)
    (hf_le : 7392 ≤ sp0.toNat) :
    let spF := sp0 - 7392#64
    spF.toNat % 16 = 0 ∧ (spF + 0x118#64) ≠ 0#64 ∧ (spF + 0x118#64).toNat % 8 = 0 ∧
    (spF + 0xfd0#64).toNat % 8 = 0 ∧ (spF + 0xfd0#64).toNat + 344 ≤ 2 ^ 64 ∧
    (spF + 0x15f0#64).toNat % 8 = 0 ∧ (spF + 0x15f0#64).toNat + 344 ≤ 2 ^ 64 ∧
    (spF + 0x15f0#64).toNat + 48 ≤ 2 ^ 64 ∧ (spF + 0x1c30#64).toNat + 32 ≤ 2 ^ 64 ∧
    (spF + 0x1c50#64).toNat + 24 ≤ 2 ^ 64 := by
  dsimp only
  exact ⟨by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega,
    by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega⟩

private theorem leBytes64_take4_eq_leBytes32 (w : BitVec 64) :
    (leBytes64 w).take 4 = leBytes32 (w.truncate 32) := by
  unfold leBytes64 leBytes32
  simp only [List.take_succ_cons, List.take_zero, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext i hi; simp [BitVec.truncate_eq_setWidth]; omega)

private theorem word64_truncate32_leBytes32_append (id : BitVec 32) {rest : List (BitVec 8)}
    (hr : 4 ≤ rest.length) :
    (word64OfBytesLE (leBytes32 id ++ rest) 0).truncate 32 = id := by
  have hle := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := leBytes32 id ++ rest) (off := 0)
    (by simp [show (leBytes32 id).length = 4 from rfl]; omega)
  rw [List.drop_zero] at hle
  have ht4 := congrArg (List.take 4) hle
  have h4 : (leBytes32 id).length = 4 := rfl
  rw [leBytes64_take4_eq_leBytes32, List.take_take, show min 4 8 = 4 from rfl,
    List.take_append_of_le_length (Nat.le_of_eq h4.symm),
    List.take_of_length_le (Nat.le_of_eq h4)] at ht4
  simpa using congrArg (fun xs => word32OfBytesLE xs 0) ht4

private theorem split_ptsTo_15f8 (spF : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 40) :
    ptsTo (spF + 0x15f8#64) .full bs =
      (ptsToU64 (spF + 0x15f8#64) .full (word64OfBytesLE bs 0) ∗
        ptsToU64 (spF + 0x1600#64) .full (word64OfBytesLE (bs.drop 8) 0) ∗
        ptsToU64 (spF + 0x1608#64) .full (word64OfBytesLE (bs.drop 16) 0) ∗
        ptsToU64 (spF + 0x1610#64) .full (word64OfBytesLE (bs.drop 24) 0) ∗
        ptsToU64 (spF + 0x1618#64) .full (word64OfBytesLE (bs.drop 32) 0)) := by
  simpa only [BitVec.add_assoc, BitVec.reduceAdd] using split_ptsTo_40_5x64 (spF + 0x15f8#64) hl

private theorem split_ptsTo_15f0_plus_8 (spF : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 40) :
    ptsTo ((spF + 0x15f0#64) + 8#64) .full bs =
      (ptsToU64 (spF + 0x15f8#64) .full (word64OfBytesLE bs 0) ∗
        ptsToU64 (spF + 0x1600#64) .full (word64OfBytesLE (bs.drop 8) 0) ∗
        ptsToU64 (spF + 0x1608#64) .full (word64OfBytesLE (bs.drop 16) 0) ∗
        ptsToU64 (spF + 0x1610#64) .full (word64OfBytesLE (bs.drop 24) 0) ∗
        ptsToU64 (spF + 0x1618#64) .full (word64OfBytesLE (bs.drop 32) 0)) := by
  rw [show (spF + 0x15f0#64) + 8#64 = spF + 0x15f8#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd]]
  exact split_ptsTo_15f8 spF hl

section Private

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
  {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortPre : SepProp}

private theorem bug02Params758_to_44a (m : MallocngIface onExit pl) (spF kpkClonePtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair)
    (bundle : PreKeyBundleData) (selfS : Bool) :
    Bug02Params758 m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS =
      (Bug02Params44a m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        ptsToUninit (spF + 0x450#64) 0x178) := by
  dsimp only [Bug02Params758, Bug02Params44a]
  rw [ptsToUninit_add (addr := spF + 0x44a#64) (m := 6) (n := 0x178) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

private theorem merge_450_slots (spF : BitVec 64) :
    ptsToUninit (spF + 0x450#64) 0x178 =
      (ptsToUninit (spF + 0x450#64) 344 ∗ ptsToUninit (spF + 0x5a8#64) 1 ∗
        ptsToUninit (spF + 0x5a9#64) 1 ∗ ptsToUninit (spF + 0x5aa#64) 6 ∗
        ptsToUninit (spF + 0x5b0#64) 24) := by
  simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
    uninit_seg (spF + 0x450#64) [344, 1, 1, 6, 24]

private theorem reaches_forget_chainKey {pc : BitVec 64} {P R : SepProp} (p : BitVec 64) (ck : ChainKey)
    {post : BitVec 64 → SepProp} (hperm : P ⊢ ChainKeyAt p .full ck ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 36 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  dsimp only [ChainKeyAt]; simp only [sepConj_assoc]
  refine Reaches.pure_left fun _ => ?_
  have hk32 : (keyToBytes32 ck.key).length = 32 := by rw [CryptoGames.HMAC.keyToBytes32.eq_1]; simp
  refine reaches_forget_ptsTo_len p 32 hk32 (by sep_frame; exact Entails.rfl)
    (reaches_forget_ptsTo_len (p + 0x20#64) 4 rfl (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl)
      (reaches_merge_uninit p 32 4 (by decide) (by sep_frame) hk))

private theorem params758_build_keys_lens (m : MallocngIface onExit pl) (spF kpkClonePtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair)
    (bundle : PreKeyBundleData) (selfS : Bool) :
    Bug02Params758 m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ⊢
      (IdentityKeyAt (spF + 0x338#64) .full ourIk ∗
        PublicKeyAt (spF + 0x378#64) .full baseKp.publicKey ∗
        IdentityKeyAt (spF + 0x3b8#64) .full bundle.identityKey ∗
        PublicKeyAt (spF + 0x3f8#64) .full bundle.signedPreKeyPublic) ∗
      ((IdentityKeyAt (spF + 0x338#64) .full ourIk ∗
          PublicKeyAt (spF + 0x378#64) .full baseKp.publicKey ∗
          IdentityKeyAt (spF + 0x3b8#64) .full bundle.identityKey ∗
          PublicKeyAt (spF + 0x3f8#64) .full bundle.signedPreKeyPublic) -∗
        Bug02Params758 m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS) := by
  dsimp only [Bug02Params758, IdentityKeyPairAt]
  refine Entails.trans ?_ (sepConj_mono_right _ (sepImp_intro (P :=
    ⌜kpkClonePtr ≠ 0#64 ∧ kpkClonePtr.toNat + 1568 ≤ 2 ^ 64⌝ ∗
    KeyPairAt (spF + 0x288#64) .full baseKp ∗ ptsToUninit (spF + 0x2c8#64) 0x28 ∗
    OptPreKeyIdAt (spF + 0x2f0#64) .full bundle.preKeyId ∗ ptsToUninit (spF + 0x2f8#64) 0x40 ∗
    ⌜(spF + 0x338#64).toNat + 64 ≤ 2 ^ 64⌝ ∗
    LibsignalBinary.Proofs.Protocol.DefsLayout.PrivateKeyAt ((spF + 0x338#64) + 32#64) .full ourIdSk ∗
    ⌜(spF + 0x378#64).toNat + 64 ≤ 2 ^ 64⌝ ∗
    LibsignalBinary.Proofs.Protocol.DefsLayout.PrivateKeyAt ((spF + 0x378#64) + 32#64) .full baseKp.privateKey ∗
    PublicKeyAt (spF + 0x3d8#64) .full bundle.signedPreKeyPublic ∗
    ptsToU64 (spF + 0x418#64) .full kpkClonePtr ∗ ptsToU64 (spF + 0x420#64) .full 1568#64 ∗
    OptPublicKeyAt (spF + 0x428#64) .full bundle.preKeyPublic ∗
    ptsToU8 (spF + 0x449#64) .full (if selfS then 1#8 else 0#8) ∗ ptsToUninit (spF + 0x44a#64) 0x17e ∗
    ptsTo kpkClonePtr .full bundle.kyberPreKeyPublicRaw ∗ m.Block kpkClonePtr 1568) ?_)) <;>
  · dsimp only [KeyPairAt]; sep_perm

private theorem preKeyBundleOwn_reg_ik_lens (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (b : PreKeyBundleData) :
    PreKeyBundleOwn block ptr dq b ⊢
      ⌜ptr.toNat + 192 ≤ 2 ^ 64⌝ ∗
      (IdentityKeyAt (ptr + 0x78#64) dq b.identityKey ∗ ptsToU32 (ptr + 0x98#64) dq b.registrationId) ∗
      ((IdentityKeyAt (ptr + 0x78#64) dq b.identityKey ∗ ptsToU32 (ptr + 0x98#64) dq b.registrationId) -∗
        PreKeyBundleOwn block ptr dq b) := by
  unfold PreKeyBundleOwn
  refine sepExists_elim fun p1 => sepExists_elim fun p2 => sepExists_elim fun p3 =>
    pure_sepConj_elim_left fun ⟨hbnd, hl1, hl2, hl3⟩ => ?_
  rw [pure_eq_emp hbnd, emp_sepConj]
  let Borrow := IdentityKeyAt (ptr + 0x78#64) dq b.identityKey ∗ ptsToU32 (ptr + 0x98#64) dq b.registrationId
  refine Entails.trans (by dsimp only [Borrow]; sep_frame; exact Entails.rfl : _ ⊢ Borrow ∗ _)
    (sepConj_mono_right Borrow (sepImp_intro ?_))
  refine Entails.trans ?_ (sepExists_intro _ p1); refine Entails.trans ?_ (sepExists_intro _ p2)
  refine Entails.trans ?_ (sepExists_intro _ p3)
  rw [pure_eq_emp ⟨hbnd, hl1, hl2, hl3⟩, emp_sepConj]; sep_perm

private theorem sessionStructure_set_regs_450_lens (block : BitVec 64 → Nat → SepProp)
    (spF : BitVec 64) (sd : ProtoSessionData) (remReg locReg : BitVec 32) :
    SessionStructureOwn block (spF + 0x450#64) .full sd ⊢
      ⌜(spF + 0x450#64).toNat + 344 ≤ 2 ^ 64⌝ ∗
      (ptsToU32 (spF + 0x5a0#64) .full sd.remoteRegistrationId ∗
        ptsToU32 (spF + 0x5a4#64) .full sd.localRegistrationId) ∗
      ((ptsToU32 (spF + 0x5a0#64) .full remReg ∗ ptsToU32 (spF + 0x5a4#64) .full locReg) -∗
        SessionStructureOwn block (spF + 0x450#64) .full
          { sd with remoteRegistrationId := remReg, localRegistrationId := locReg }) := by
  dsimp only [SessionStructureOwn]; refine pure_sepConj_elim_left fun hbnd => ?_
  rw [pure_eq_emp hbnd, emp_sepConj,
    show (spF + 0x450#64) + 0x150#64 = spF + 0x5a0#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd],
    show (spF + 0x450#64) + 0x154#64 = spF + 0x5a4#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd]]
  let Borrow := ptsToU32 (spF + 0x5a0#64) .full sd.remoteRegistrationId ∗
    ptsToU32 (spF + 0x5a4#64) .full sd.localRegistrationId
  refine Entails.trans (by dsimp only [Borrow]; sep_frame; exact Entails.rfl : _ ⊢ Borrow ∗ _)
    (sepConj_mono_right Borrow (sepImp_intro ?_))
  rw [emp_sepConj]; sep_perm

private theorem bug02_save_id_slots_eq (pl : LinkPlacement)
    (spF remotePtr localPtr idPtr bundlePtr : BitVec 64) :
    (ptsTo (spF + 0xd0#64) .full (leBytes64 remotePtr ++ leBytes64 localPtr) ∗
      ptsTo (spF + 0xf0#64) .full (leBytes64 idPtr ++ leBytes64 (pl.atomAddr identityStoreVtAtom.id)) ∗
      ptsTo (spF + 0x100#64) .full (leBytes64 bundlePtr ++ leBytes64 (spF + 0x1c6f#64))) =
    (ptsToU64 (spF + 0xd0#64) .full remotePtr ∗ ptsToU64 (spF + 0xd8#64) .full localPtr ∗
      ptsToU64 (spF + 0xf0#64) .full idPtr ∗
      ptsTo (spF + 0xf8#64) .full (leBytes64 (pl.atomAddr identityStoreVtAtom.id) ++ leBytes64 bundlePtr) ∗
      ptsToU64 (spF + 0x108#64) .full (spF + 0x1c6f#64)) := by
  rw [← ptsToU64_pair_eq (spF + 0xd0#64), ← ptsToU64_pair_eq (spF + 0xf0#64),
    ← ptsToU64_pair_eq (spF + 0x100#64), ← ptsToU64_pair_eq (spF + 0xf8#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

local macro "bug02_opt_drop" rb:ident "," dropFn:ident "," rem:ident "," Frame:ident ","
    hcode:ident "," hdrop:ident "," hsp:ident "," hx8:ident "," hpre:ident "," hcont:ident "," nextOff:term : tactic =>
  `(tactic| (
    have _ := $hcode; refine Reaches.mono_pre $hpre ?_
    rw [regs_eq_of_fields $rb { $rb with x8 := $dropFn } (h8 := $hx8)]; sym_branch hdz
    { sym_bind_regs r0
      have hcs0 : CalleeSavedPreserved $rb r0 :=
        { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl,
          x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
          d8_eq := rfl, d9_eq := rfl, d10_eq := rfl, d11_eq := rfl, d12_eq := rfl, d13_eq := rfl,
          d14_eq := rfl, d15_eq := rfl }
      exact $hcont r0 hcs0 }
    { sym_steps; sym_step; sym_bind_regs rC
      have hcsC : CalleeSavedPreserved $rb rC :=
        { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl,
          x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
          d8_eq := rfl, d9_eq := rfl, d10_eq := rfl, d11_eq := rfl, d12_eq := rfl, d13_eq := rfl,
          d14_eq := rfl, d15_eq := rfl }
      exact reaches_blr_call (Frame := $Frame) (rb := rC) (cap := $rem)
        (nextPc := pl.atomAddr bug02InitiateAtom.id + $nextOff) $hdrop $hsp rfl (Nat.zero_le $rem)
        (by dsimp only [noopRetSpec]; rw [show rC.sp = MachineRegs.sp $rb from rfl, emp_sepConj]; sep_perm)
        fun rb' hcs => Reaches.mono_pre
          (by dsimp only [noopRetSpec]; rw [show rC.sp = MachineRegs.sp $rb from rfl, emp_sepConj]; sep_perm)
          ($hcont rb' (CalleeSavedPreserved.trans hcsC hcs)) }))

private theorem bug02_opt_drop_15d0 {P Frame : SepProp} {rb : MachineRegs} {dropFn : BitVec 64}
    {rem : Nat} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ AtomSep.CodeAtomLoaded bug02InitiateAtom pl)
    (hdrop : AbiCallOk onExit dropFn ctx noopRetSpec)
    (hsp : rb.sp.toNat % 16 = 0) (hx8 : rb.x8 = dropFn)
    (hpre : P ⊢ ctx ∗ regsOwn rb ∗ StackBelow rb.sp rem ∗ Frame)
    (hcont : ∀ rb', CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x15dc#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp rem ∗ Frame) post) :
    Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x15d0#64) P post := by
  bug02_opt_drop rb, dropFn, rem, Frame, hcode, hdrop, hsp, hx8, hpre, hcont, 0x15dc#64

private theorem bug02_opt_drop_16d0 {P Frame : SepProp} {rb : MachineRegs} {dropFn : BitVec 64}
    {rem : Nat} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ AtomSep.CodeAtomLoaded bug02InitiateAtom pl)
    (hdrop : AbiCallOk onExit dropFn ctx noopRetSpec)
    (hsp : rb.sp.toNat % 16 = 0) (hx8 : rb.x8 = dropFn)
    (hpre : P ⊢ ctx ∗ regsOwn rb ∗ StackBelow rb.sp rem ∗ Frame)
    (hcont : ∀ rb', CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x16dc#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp rem ∗ Frame) post) :
    Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x16d0#64) P post := by
  bug02_opt_drop rb, dropFn, rem, Frame, hcode, hdrop, hsp, hx8, hpre, hcont, 0x16dc#64

private theorem bug02_opt_drop_17ac {P Frame : SepProp} {rb : MachineRegs} {dropFn : BitVec 64}
    {rem : Nat} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ AtomSep.CodeAtomLoaded bug02InitiateAtom pl)
    (hdrop : AbiCallOk onExit dropFn ctx noopRetSpec)
    (hsp : rb.sp.toNat % 16 = 0) (hx8 : rb.x8 = dropFn)
    (hpre : P ⊢ ctx ∗ regsOwn rb ∗ StackBelow rb.sp rem ∗ Frame)
    (hcont : ∀ rb', CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x17b8#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp rem ∗ Frame) post) :
    Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x17ac#64) P post := by
  bug02_opt_drop rb, dropFn, rem, Frame, hcode, hdrop, hsp, hx8, hpre, hcont, 0x17b8#64

private theorem reaches_reset_5b0_2x8 {pc : BitVec 64} {P R : SepProp} (spF : BitVec 64)
    {v0 v1 : BitVec 64} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsToU64 (spF + 0x5b0#64) .full v0 ∗ ptsToU64 (spF + 0x5b8#64) .full v1 ∗
      ptsToUninit (spF + 0x5c0#64) 8) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit (spF + 0x5b0#64) 24 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm (reaches_forget_u64 (spF + 0x5b0#64) v0 (by sep_frame; exact Entails.rfl)
    (reaches_forget_u64 (spF + 0x5b8#64) v1 (by sep_frame; exact Entails.rfl) ?_))
  have hm := uninit_seg (spF + 0x5b0#64) [8, 8, 8] (N := 24)
  exact Reaches.mono_pre
    (by rw [hm]; dsimp only [UninitSegments]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm) hk

private theorem reaches_reset_5e0_poll48 {pc : BitVec 64} {P R : SepProp} (spF : BitVec 64)
    {w0 : BitVec 64} {bs : List (BitVec 8)} (hl40 : bs.length = 40) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsToUninit (spF + 0x5e0#64) 0x1010 ∗
      (ptsToU64 (spF + 0x15f0#64) .full w0 ∗
        ptsToU64 (spF + 0x15f8#64) .full (word64OfBytesLE bs 0) ∗
        ptsToU64 (spF + 0x1600#64) .full (word64OfBytesLE (bs.drop 8) 0) ∗
        ptsToU64 (spF + 0x1608#64) .full (word64OfBytesLE (bs.drop 16) 0) ∗
        ptsToU64 (spF + 0x1610#64) .full (word64OfBytesLE (bs.drop 24) 0) ∗
        ptsToU64 (spF + 0x1618#64) .full (word64OfBytesLE (bs.drop 32) 0)) ∗
      ptsToUninit (spF + 0x1620#64) 0x660) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit (spF + 0x5e0#64) 0x16a0 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm (reaches_forget_poll48_5x64 (spF + 0x15f0#64) hl40
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_)
  have hm := uninit_seg (spF + 0x5e0#64) [0x1010, 48, 0x660] (N := 0x16a0)
  exact Reaches.mono_pre
    (by rw [hm]; dsimp only [UninitSegments]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm) hk

/-! ## 2. Sub-Step 4a (`+0x12e4..+0x1474`): Build `bug02Sd3`, Relocate to `spF + 0x450`, Skip `log!` -/

set_option maxHeartbeats 400000 in
private theorem bug02_build_1338_to_1360 {Keep : SepProp} {rb0 rM : MachineRegs} {rem pa6b sa6b : Nat}
    {post : BitVec 64 → SepProp} (sretPtr ctPtr ctLen : BitVec 64)
    (ctBs sendRk pqState : List (BitVec 8)) (ourIk : IdentityKey) (basePub : PublicKey)
    (sendKp : KeyPair) (bundle : PreKeyBundleData) (ck sendCk : ChainKey)
    (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7392 ≤ rb0.sp.toNat)
    (hrem : 48 + m.freeStackNeed + pops.callStack ≤ rem) (hsrk32 : sendRk.length = 32)
    (hpa6b : pops.callPhys ≤ pa6b) (hsa6b : pops.callSlots ≤ sa6b)
    (hsp : rM.sp = rb0.sp - 7392#64) (hx19 : rM.x19 = sretPtr)
    (hx22 : rM.x22 = (rb0.sp - 7392#64) + 0x15f0#64)
    (hx29 : rM.x29 = (rb0.sp - 7392#64) + 0x1c80#64) (hsimd : SimdCsEq rb0 rM)
    (hok : ∀ pa7 sa7 (r10 : MachineRegs), let spF := rb0.sp - 7392#64
      pa6b - pops.callPhys ≤ pa7 → sa6b - pops.callSlots ≤ sa7 → r10.sp = spF → r10.x19 = sretPtr →
      r10.x22 = spF + 0x15f0#64 → r10.x29 = spF + 0x1c80#64 → SimdCsEq rb0 r10 →
      Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x1360#64)
        (ctx ∗ regsOwn r10 ∗ StackBelow spF rem ∗ ptsToUninit spF 0x80 ∗
          ptsToUninit (spF + 0x5e0#64) 0x1010 ∗
          SessionStructureOwn m.Block (spF + 0x15f0#64) .full
            (bug02Sd3 ourIk bundle basePub sendKp sendRk ck sendCk pqState ctBs) ∗
          ptsToUninit (spF + 0x1748#64) 0x538 ∗ m.Heap pa7 sa7 ∗ Keep) post) :
    let spF := rb0.sp - 7392#64
    Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x1338#64)
      (ctx ∗ regsOwn rM ∗ StackBelow spF rem ∗ ptsToUninit spF 0x60 ∗
        ptsToU64 (spF + 0x60#64) .full ctPtr ∗ ptsToU64 (spF + 0x68#64) .full ctLen ∗
        ptsToU64 (spF + 0x70#64) .full (spF + 0x3f8#64) ∗
        ptsToU64 (spF + 0x78#64) .full (spF + 0x3b8#64) ∗
        BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗
        ptsToUninit (spF + 0x5e0#64) 0x2e0 ∗ ChainKeyAt (spF + 0x8c0#64) .full ck ∗
        ptsToUninit (spF + 0x8e4#64) 0x2c ∗ ChainKeyAt (spF + 0x910#64) .full sendCk ∗
        ptsToUninit (spF + 0x934#64) 0x7c ∗ KeyPairAt (spF + 0x9b0#64) .full sendKp ∗
        ptsToUninit (spF + 0x9f0#64) 0x5e0 ∗
        SessionStructureOwn m.Block (spF + 0xfd0#64) .full
          { protoSessionNew 4#8 ourIk bundle.identityKey sendRk basePub pqState with
            receiverChains := [{ senderRatchetKey := bundle.signedPreKeyPublic.serialize
                                 senderRatchetKeyPrivate := []
                                 messageKeys := []
                                 chainKey := some (.ofChainKey ck) }] } ∗
        ptsToUninit (spF + 0x1128#64) 0x4c8 ∗ ptsToUninit (spF + 0x15f0#64) 344 ∗
        ptsToUninit (spF + 0x1748#64) 0x4e8 ∗ ptsTo (spF + 0x1c30#64) .full sendRk ∗
        ptsToUninit (spF + 0x1c50#64) 24 ∗ ptsToUninit (spF + 0x1c68#64) 24 ∗
        m.Heap pa6b sa6b ∗ Keep) post := by
  have hcode := env.hcode; have hv3 := env.hpl.no_veneers bug02InitiateAtom.id 0x134c
  have hv4 := env.hpl.no_veneers bug02InitiateAtom.id 0x135c
  have ⟨_, _, _, _, _, h15f0_al, h15f0_344, _, _, _⟩ := bug02_frame_bounds hsp0 hf_le
  have _ := hcode; have _ := hsp0; have _ := hf_le; have _ := hrem
  have _ := hpa6b; have _ := hsa6b; have _ := hv3; have _ := hv4
  have _ := h15f0_al; have _ := h15f0_344; dsimp only
  rw [regs_eq_of_fields rM { rM with
      sp := rb0.sp - 7392#64, x19 := sretPtr, x22 := (rb0.sp - 7392#64) + 0x15f0#64,
      x29 := (rb0.sp - 7392#64) + 0x1c80#64 } (h19 := hx19) (h22 := hx22) (h29 := hx29) (hsp := hsp)]
  sym_steps to 0x134c
  sym_call (env.session_state_with_send_ok ((rb0.sp - 7392#64) + 0x15f0#64)
    ((rb0.sp - 7392#64) + 0xfd0#64) ((rb0.sp - 7392#64) + 0x9b0#64)
    ((rb0.sp - 7392#64) + 0x910#64) .full .full
    { protoSessionNew 4#8 ourIk bundle.identityKey sendRk basePub pqState with
      receiverChains := [{ senderRatchetKey := bundle.signedPreKeyPublic.serialize
                           senderRatchetKeyPrivate := []
                           messageKeys := []
                           chainKey := some (.ofChainKey ck) }] } sendKp sendCk pa6b sa6b)
  have hcs3 := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨pa7, sa7, hpa7, hsa7⟩
  have h60_pair : (ptsToU64 ((rb0.sp - 7392#64) + 0x60#64) .full ctPtr ∗
      ptsToU64 ((rb0.sp - 7392#64) + 0x68#64) .full ctLen) =
      ptsTo ((rb0.sp - 7392#64) + 0x60#64) .full (leBytes64 ctPtr ++ leBytes64 ctLen) := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
      ptsToU64_pair_eq ((rb0.sp - 7392#64) + 0x60#64) ctPtr ctLen
  sep_rw [Entails.of_eq h60_pair]; sym_steps to 0x135c
  sym_call (env.session_state_set_kyber_ct_ok ((rb0.sp - 7392#64) + 0x15f0#64)
    { (protoSessionNew 4#8 ourIk bundle.identityKey sendRk basePub pqState) with
      receiverChains := [{ senderRatchetKey := bundle.signedPreKeyPublic.serialize
                           senderRatchetKeyPrivate := []
                           messageKeys := []
                           chainKey := some (.ofChainKey ck) }]
      senderChain := some { senderRatchetKey := sendKp.publicKey.serialize
                            senderRatchetKeyPrivate := sendKp.privateKey.bytes.toList
                            messageKeys := []
                            chainKey := some (.ofChainKey sendCk) } } (8#8 :: ctBs) pa7 sa7)
  have hcs4 := ‹CalleeSavedPreserved _ _›; sym_bind_regs r10
  refine reaches_forget_ptsTo_len ((rb0.sp - 7392#64) + 0x60#64) 16 rfl (by sep_frame; exact Entails.rfl)
    (reaches_forget_u64 ((rb0.sp - 7392#64) + 0x70#64) _ (by sep_frame; exact Entails.rfl)
      (reaches_forget_u64 ((rb0.sp - 7392#64) + 0x78#64) _ (by sep_frame; exact Entails.rfl)
        (reaches_forget_chainKey ((rb0.sp - 7392#64) + 0x8c0#64) ck (by sep_frame; exact Entails.rfl)
          (reaches_forget_chainKey ((rb0.sp - 7392#64) + 0x910#64) sendCk (by sep_frame; exact Entails.rfl)
            (reaches_forget_keyPair ((rb0.sp - 7392#64) + 0x9b0#64) sendKp (by sep_frame; exact Entails.rfl)
              (reaches_forget_ptsTo_len ((rb0.sp - 7392#64) + 0x1c30#64) 32 hsrk32
                (by sep_frame; exact Entails.rfl) ?_))))))
  have hm_top := uninit_seg (rb0.sp - 7392#64) [0x60, 16, 8, 8] (N := 0x80)
  have hm_mid := uninit_seg ((rb0.sp - 7392#64) + 0x5e0#64)
    [0x2e0, 36, 0x2c, 36, 0x7c, 64, 0x5e0, 344, 0x4c8] (N := 0x1010)
  have hm_bot := uninit_seg ((rb0.sp - 7392#64) + 0x1748#64) [0x4e8, 32, 24, 24] (N := 0x538)
  exact Reaches.mono_pre
    (by rw [hm_top, hm_mid, hm_bot]
        dsimp only [UninitSegments, protoSessionNew, bug02Sd3]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
    (hok pa7 sa7 r10 hpa7 hsa7 rfl rfl rfl rfl (simdCsEq_of_cs (simdCsEq_of_cs hsimd hcs3) hcs4))

set_option maxHeartbeats 400000 in
private theorem bug02_build_state_12e4_to_1360 {Keep : SepProp} {rb0 r9 : MachineRegs} {rem pa6 sa6 : Nat}
    {post : BitVec 64 → SepProp} (sretPtr ctPtr ctLen : BitVec 64)
    (ctBs sendRk pqState : List (BitVec 8)) (ourIk : IdentityKey) (basePub : PublicKey)
    (sendKp : KeyPair) (bundle : PreKeyBundleData) (ck sendCk : ChainKey)
    (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7392 ≤ rb0.sp.toNat)
    (hrem : 48 + m.freeStackNeed + pops.callStack ≤ rem) (hsrk32 : sendRk.length = 32)
    (hpa6 : 3 * pops.callPhys ≤ pa6) (hsa6 : 3 * pops.callSlots ≤ sa6)
    (hsp : r9.sp = rb0.sp - 7392#64) (hx19 : r9.x19 = sretPtr)
    (hx20 : r9.x20 = (rb0.sp - 7392#64) + 0x338#64)
    (hx21 : r9.x21 = (rb0.sp - 7392#64) + 0x378#64)
    (hx24 : r9.x24 = (rb0.sp - 7392#64) + 0x1c30#64)
    (hx29 : r9.x29 = (rb0.sp - 7392#64) + 0x1c80#64) (hsimd : SimdCsEq rb0 r9)
    (hok : ∀ pa7 sa7 (r10 : MachineRegs), let spF := rb0.sp - 7392#64
      pa6 - 3 * pops.callPhys ≤ pa7 → sa6 - 3 * pops.callSlots ≤ sa7 → r10.sp = spF → r10.x19 = sretPtr →
      r10.x22 = spF + 0x15f0#64 → r10.x29 = spF + 0x1c80#64 → SimdCsEq rb0 r10 →
      Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x1360#64)
        (ctx ∗ regsOwn r10 ∗ StackBelow spF rem ∗ ptsToUninit spF 0x80 ∗
          IdentityKeyAt (spF + 0x338#64) .full ourIk ∗ PublicKeyAt (spF + 0x378#64) .full basePub ∗
          IdentityKeyAt (spF + 0x3b8#64) .full bundle.identityKey ∗
          PublicKeyAt (spF + 0x3f8#64) .full bundle.signedPreKeyPublic ∗
          ptsToUninit (spF + 0x5e0#64) 0x1010 ∗
          SessionStructureOwn m.Block (spF + 0x15f0#64) .full
            (bug02Sd3 ourIk bundle basePub sendKp sendRk ck sendCk pqState ctBs) ∗
          ptsToUninit (spF + 0x1748#64) 0x538 ∗ m.Heap pa7 sa7 ∗ Keep) post) :
    let spF := rb0.sp - 7392#64
    Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x12e4#64)
      (ctx ∗ regsOwn r9 ∗ StackBelow spF rem ∗ ptsToUninit spF 0x60 ∗
        ptsToU64 (spF + 0x60#64) .full ctPtr ∗ ptsToU64 (spF + 0x68#64) .full ctLen ∗
        ptsToU64 (spF + 0x70#64) .full (spF + 0x3f8#64) ∗
        ptsToU64 (spF + 0x78#64) .full (spF + 0x3b8#64) ∗
        BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗
        IdentityKeyAt (spF + 0x338#64) .full ourIk ∗ PublicKeyAt (spF + 0x378#64) .full basePub ∗
        IdentityKeyAt (spF + 0x3b8#64) .full bundle.identityKey ∗
        PublicKeyAt (spF + 0x3f8#64) .full bundle.signedPreKeyPublic ∗
        ptsToUninit (spF + 0x5e0#64) 0x2e0 ∗ ChainKeyAt (spF + 0x8c0#64) .full ck ∗
        ptsToUninit (spF + 0x8e4#64) 0x2c ∗ ChainKeyAt (spF + 0x910#64) .full sendCk ∗
        ptsToUninit (spF + 0x934#64) 0x7c ∗ KeyPairAt (spF + 0x9b0#64) .full sendKp ∗
        ptsToUninit (spF + 0x9f0#64) 0x5e0 ∗ ptsToU64 (spF + 0xfd0#64) .full 0#64 ∗
        RustVecU8Own m.Block (spF + 0xfd8#64) .full pqState ∗
        ptsToUninit (spF + 0xff0#64) 0xc40 ∗ ptsTo (spF + 0x1c30#64) .full sendRk ∗
        ptsToUninit (spF + 0x1c50#64) 0x30 ∗ m.Heap pa6 sa6 ∗ Keep) post := by
  have hcode := env.hcode; have hv1 := env.hpl.no_veneers bug02InitiateAtom.id 0x131c
  have hv2 := env.hpl.no_veneers bug02InitiateAtom.id 0x1334
  have ⟨_, _, _, hfd0_al, hfd0_344, h15f0_al, h15f0_344, _, h1c30_32, h1c50_24⟩ :=
    bug02_frame_bounds hsp0 hf_le
  have hc40 : ptsToUninit ((rb0.sp - 7392#64) + 0xff0#64) 0xc40 =
      (ptsToUninit ((rb0.sp - 7392#64) + 0xff0#64) 312 ∗
        ptsToUninit ((rb0.sp - 7392#64) + 0x1128#64) 0x4c8 ∗
        ptsToUninit ((rb0.sp - 7392#64) + 0x15f0#64) 344 ∗
        ptsToUninit ((rb0.sp - 7392#64) + 0x1748#64) 0x4e8) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
      uninit_seg ((rb0.sp - 7392#64) + 0xff0#64) [312, 0x4c8, 344, 0x4e8]
  have h1c50 : ptsToUninit ((rb0.sp - 7392#64) + 0x1c50#64) 0x30 =
      (ptsToUninit ((rb0.sp - 7392#64) + 0x1c50#64) 8 ∗
        ptsToUninit ((rb0.sp - 7392#64) + 0x1c58#64) 16 ∗
        ptsToUninit ((rb0.sp - 7392#64) + 0x1c68#64) 24) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
      uninit_seg ((rb0.sp - 7392#64) + 0x1c50#64) [8, 16, 24]
  have _ := hcode; have _ := hsp0; have _ := hf_le; have _ := hrem; have _ := hv1; have _ := hv2
  have _ := h1c30_32; have _ := h15f0_al; have _ := h15f0_344; have _ := hfd0_al; have _ := hfd0_344
  dsimp only; sep_rw [Entails.of_eq hc40]; sep_rw [Entails.of_eq h1c50]
  refine reaches_apply_sub (reloc_vecU8 m.Block .full pqState ((rb0.sp - 7392#64) + 0xfd8#64)
    ((rb0.sp - 7392#64) + 0x1c50#64) h1c50_24) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨bsPq, hlPq⟩
  have hsplit24 : ∀ (a : BitVec 64), ptsTo a .full bsPq =
      (ptsToU64 a .full (word64OfBytesLE bsPq 0) ∗
        ptsToU128 (a + 8#64) .full (word128OfBytesLE (bsPq.drop 8) 0)) := fun a => by
    rw [split_ptsTo_word64 a (n := 16) hlPq, split_ptsTo_word128 (a + 8#64) (n := 0) (by simp [hlPq]),
      show (bsPq.drop 8).drop 16 = [] by apply List.eq_nil_of_length_eq_zero; simp [hlPq],
      AtomSep.ptsTo_nil, sepConj_emp]
  sep_rw [Entails.of_eq
    (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using hsplit24 ((rb0.sp - 7392#64) + 0xfd8#64))]
  rw [regs_eq_of_fields r9 { r9 with
      sp := rb0.sp - 7392#64, x19 := sretPtr, x20 := (rb0.sp - 7392#64) + 0x338#64,
      x21 := (rb0.sp - 7392#64) + 0x378#64, x24 := (rb0.sp - 7392#64) + 0x1c30#64,
      x29 := (rb0.sp - 7392#64) + 0x1c80#64 }
    (h19 := hx19) (h20 := hx20) (h21 := hx21) (h24 := hx24) (h29 := hx29) (hsp := hsp)]
  sym_steps to 0x131c
  have hpq_dst : (ptsTo ((rb0.sp - 7392#64) + 0x1c50#64) .full (leBytes64 (word64OfBytesLE bsPq 0)) ∗
      ptsTo ((rb0.sp - 7392#64) + 0x1c58#64) .full (leBytes128 (word128OfBytesLE (bsPq.drop 8) 0)) ∗
      (ptsTo ((rb0.sp - 7392#64) + 0x1c50#64) .full bsPq -∗
        RustVecU8Own m.Block ((rb0.sp - 7392#64) + 0x1c50#64) .full pqState)) ⊢
      RustVecU8Own m.Block ((rb0.sp - 7392#64) + 0x1c50#64) .full pqState := by
    have hjoin := hsplit24 ((rb0.sp - 7392#64) + 0x1c50#64)
    dsimp only [ptsToU64, ptsToU128] at hjoin; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hjoin
    rw [← sepConj_assoc, ← hjoin]; exact sepImp_mp_swap _ _
  refine reaches_apply_sub hpq_dst (by sep_frame; exact Entails.rfl) ?_
  have hpa_c1 : pops.callPhys ≤ pa6 := by omega
  have hsa_c1 : pops.callSlots ≤ sa6 := by omega
  have _ := hpa_c1; have _ := hsa_c1
  sym_call (env.session_state_new_ok ((rb0.sp - 7392#64) + 0x15f0#64) ((rb0.sp - 7392#64) + 0x338#64)
    ((rb0.sp - 7392#64) + 0x3b8#64) ((rb0.sp - 7392#64) + 0x1c30#64) ((rb0.sp - 7392#64) + 0x378#64)
    ((rb0.sp - 7392#64) + 0x1c50#64) .full .full .full .full 4#8 ourIk bundle.identityKey sendRk basePub
    pqState pa6 sa6)
  have hcs1 := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨pa6a, sa6a, hpa6a, hsa6a⟩
  refine reaches_forget_u64 ((rb0.sp - 7392#64) + 0xfd0#64) 0#64 (by sep_frame; exact Entails.rfl)
    (reaches_forget_u64 ((rb0.sp - 7392#64) + 0xfd8#64) _ (by sep_frame; exact Entails.rfl)
      (reaches_forget_ptsTo_len ((rb0.sp - 7392#64) + 0xfe0#64) 16 rfl
        (by dsimp only [ptsToU128]; sep_frame; exact Entails.rfl) ?_))
  have hfd0_m : ptsToUninit ((rb0.sp - 7392#64) + 0xfd0#64) 8 ∗
      ptsToUninit ((rb0.sp - 7392#64) + 0xfd8#64) 8 ∗
      ptsToUninit ((rb0.sp - 7392#64) + 0xfe0#64) 16 ∗
      ptsToUninit ((rb0.sp - 7392#64) + 0xff0#64) 312 ⊢
      ptsToUninit ((rb0.sp - 7392#64) + 0xfd0#64) 344 := by
    rw [uninit_seg ((rb0.sp - 7392#64) + 0xfd0#64) [8, 8, 16, 312] (N := 344)]
    dsimp only [UninitSegments]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  refine reaches_apply_sub hfd0_m (by sep_frame; exact Entails.rfl) ?_
  have hpa_c2 : pops.callPhys ≤ pa6a := by omega
  have hsa_c2 : pops.callSlots ≤ sa6a := by omega
  have hrc_len : (protoSessionNew 4#8 ourIk bundle.identityKey sendRk basePub pqState).receiverChains.length ≤ 5 :=
    Nat.zero_le 5
  have _ := hpa_c2; have _ := hsa_c2; have _ := hrc_len; sym_steps to 0x1334
  sym_call (env.session_state_with_recv_ok ((rb0.sp - 7392#64) + 0xfd0#64)
    ((rb0.sp - 7392#64) + 0x15f0#64) ((rb0.sp - 7392#64) + 0x3f8#64)
    ((rb0.sp - 7392#64) + 0x8c0#64) .full .full
    (protoSessionNew 4#8 ourIk bundle.identityKey sendRk basePub pqState) bundle.signedPreKeyPublic ck pa6a sa6a)
  have hcs2 := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨pa6b, sa6b, hpa6b, hsa6b⟩; sym_bind_regs rM
  refine Reaches.mono_pre
    (by dsimp only [protoSessionNew, List.length_nil, Nat.zero_sub, List.nil_append, List.drop]
        sep_frame; exact Entails.rfl)
    (bug02_build_1338_to_1360 (rb0 := rb0) (rM := rM) (rem := rem) (pa6b := pa6b) (sa6b := sa6b)
      sretPtr ctPtr ctLen ctBs sendRk pqState ourIk basePub sendKp bundle ck sendCk
      env hsp0 hf_le hrem hsrk32 (by omega) (by omega) rfl rfl rfl rfl
      (simdCsEq_of_cs (simdCsEq_of_cs hsimd hcs1) hcs2)
      fun pa7 sa7 r10 hpa7 hsa7 hsp10 h19_10 h22_10 h29_10 hsimd10 =>
        Reaches.mono_pre (by sep_perm)
          (hok pa7 sa7 r10 (by omega) (by omega) hsp10 h19_10 h22_10 h29_10 hsimd10))

private theorem pack_reloc_sd3 {block : BitVec 64 → Nat → SepProp} (spF : BitVec 64) (w0 : BitVec 64)
    (bs336 : List (BitVec 8)) (hl336 : bs336.length = 336) (sd : ProtoSessionData) :
    (ptsTo (spF + 0x450#64) .full (leBytes64 w0) ∗
      ptsTo (spF + 0x458#64) .full (leBytes64 (word64OfBytesLE (bs336.take 48) 0)) ∗
      ptsTo (spF + 0x460#64) .full (leBytes64 (word64OfBytesLE ((bs336.take 48).drop 8) 0)) ∗
      ptsTo (spF + 0x468#64) .full (leBytes64 (word64OfBytesLE ((bs336.take 48).drop 16) 0)) ∗
      ptsTo (spF + 0x470#64) .full (leBytes64 (word64OfBytesLE ((bs336.take 48).drop 24) 0)) ∗
      ptsTo (spF + 0x478#64) .full (leBytes64 (word64OfBytesLE ((bs336.take 48).drop 32) 0)) ∗
      ptsTo (spF + 0x480#64) .full (leBytes64 (word64OfBytesLE ((bs336.take 48).drop 40) 0)) ∗
      ptsTo (spF + 0x488#64) .full (bs336.drop 48) ∗
      ((ptsToU64 (spF + 0x450#64) .full w0 ∗ ptsTo ((spF + 0x450#64) + 8#64) .full bs336) -∗
        SessionStructureOwn block (spF + 0x450#64) .full sd)) ⊢
    SessionStructureOwn block (spF + 0x450#64) .full sd := by
  have hl48 : (bs336.take 48).length = 48 := by simp [hl336]
  have hb48 := (split_ptsTo_48_6x64 (spF + 0x458#64) hl48).symm
  have hb_all := (ptsTo_append (addr := spF + 0x458#64) (dq := .full)
    (bs1 := bs336.take 48) (bs2 := bs336.drop 48) (by simp [hl336])).symm
  rw [List.take_append_drop 48 bs336,
    show BitVec.ofNat 64 (bs336.take 48).length = 48#64 by simp [hl48]] at hb_all
  dsimp only [ptsToU64] at hb48 ⊢; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hb48 hb_all ⊢
  have hhead : (ptsTo (spF + 0x450#64) .full (leBytes64 w0) ∗
      ptsTo (spF + 0x458#64) .full (leBytes64 (word64OfBytesLE (bs336.take 48) 0)) ∗
      ptsTo (spF + 0x460#64) .full (leBytes64 (word64OfBytesLE ((bs336.take 48).drop 8) 0)) ∗
      ptsTo (spF + 0x468#64) .full (leBytes64 (word64OfBytesLE ((bs336.take 48).drop 16) 0)) ∗
      ptsTo (spF + 0x470#64) .full (leBytes64 (word64OfBytesLE ((bs336.take 48).drop 24) 0)) ∗
      ptsTo (spF + 0x478#64) .full (leBytes64 (word64OfBytesLE ((bs336.take 48).drop 32) 0)) ∗
      ptsTo (spF + 0x480#64) .full (leBytes64 (word64OfBytesLE ((bs336.take 48).drop 40) 0)) ∗
      ptsTo (spF + 0x488#64) .full (bs336.drop 48)) ⊢
      (ptsTo (spF + 0x450#64) .full (leBytes64 w0) ∗ ptsTo (spF + 0x458#64) .full bs336) := by
    rw [← hb_all, ← hb48]; simp only [sepConj_assoc]; exact Entails.rfl
  exact Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hhead) (sepImp_mp_swap _ _))

private theorem reaches_forget_reloc_scratch {pc : BitVec 64} {P R : SepProp} (spF : BitVec 64)
    {w0 v1 v2 v3 v4 v5 v6 : BitVec 64} {bs288 : List (BitVec 8)} (hl288 : bs288.length = 288)
    {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsToUninit (spF + 0x5e0#64) 0x180 ∗ ptsTo (spF + 0x760#64) .full bs288 ∗
      ptsToUninit (spF + 0x880#64) 0xd70 ∗ ptsToU64 (spF + 0x15f0#64) .full w0 ∗
      ptsToU64 (spF + 0x15f8#64) .full v1 ∗ ptsToU64 (spF + 0x1600#64) .full v2 ∗
      ptsToU64 (spF + 0x1608#64) .full v3 ∗ ptsToU64 (spF + 0x1610#64) .full v4 ∗
      ptsToU64 (spF + 0x1618#64) .full v5 ∗ ptsToU64 (spF + 0x1620#64) .full v6 ∗
      ptsTo (spF + 0x1628#64) .full bs288 ∗ ptsToUninit (spF + 0x1748#64) 0x538) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit (spF + 0x5e0#64) 0x16a0 ∗ R) post) :
    Reaches onExit pc P post := by
  have hm_5e0 := uninit_seg (spF + 0x5e0#64)
    [0x180, 288, 0xd70, 8, 8, 8, 8, 8, 8, 8, 288, 0x538] (N := 0x16a0)
  refine Reaches.mono_pre hperm (reaches_forget_ptsTo_len (spF + 0x760#64) 288 hl288
    (by sep_frame; exact Entails.rfl)
    (reaches_forget_u64 (spF + 0x15f0#64) w0 (by sep_frame; exact Entails.rfl)
      (reaches_forget_u64 (spF + 0x15f8#64) v1 (by sep_frame; exact Entails.rfl)
        (reaches_forget_u64 (spF + 0x1600#64) v2 (by sep_frame; exact Entails.rfl)
          (reaches_forget_u64 (spF + 0x1608#64) v3 (by sep_frame; exact Entails.rfl)
            (reaches_forget_u64 (spF + 0x1610#64) v4 (by sep_frame; exact Entails.rfl)
              (reaches_forget_u64 (spF + 0x1618#64) v5 (by sep_frame; exact Entails.rfl)
                (reaches_forget_u64 (spF + 0x1620#64) v6 (by sep_frame; exact Entails.rfl)
                  (reaches_forget_ptsTo_len (spF + 0x1628#64) 288 hl288
                    (by sep_frame; exact Entails.rfl) ?_)))))))))
  exact Reaches.mono_pre
    (by rw [hm_5e0]; dsimp only [UninitSegments]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm) hk

set_option maxHeartbeats 400000 in
private theorem bug02_logskip_13a8_to_1474 {Keep : SepProp} {rb0 rK : MachineRegs} {rem : Nat}
    {post : BitVec 64 → SepProp} (sretPtr w0 : BitVec 64) (bs336 : List (BitVec 8))
    (hl336 : bs336.length = 336) (sd : ProtoSessionData)
    (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7392 ≤ rb0.sp.toNat)
    (hsp : rK.sp = rb0.sp - 7392#64) (hx19 : rK.x19 = sretPtr) (hx20 : rK.x20 = w0)
    (hx21 : rK.x21 = word64OfBytesLE ((bs336.take 48).drop 40) 0)
    (hx22 : rK.x22 = (rb0.sp - 7392#64) + 0x80#64)
    (hx24 : rK.x24 = word64OfBytesLE ((bs336.take 48).drop 32) 0)
    (hx25 : rK.x25 = word64OfBytesLE ((bs336.take 48).drop 16) 0)
    (hx26 : rK.x26 = word64OfBytesLE (bs336.take 48) 0)
    (hx27 : rK.x27 = word64OfBytesLE ((bs336.take 48).drop 8) 0)
    (hx28 : rK.x28 = word64OfBytesLE ((bs336.take 48).drop 24) 0)
    (hx29 : rK.x29 = (rb0.sp - 7392#64) + 0x1c80#64) (hsimd : SimdCsEq rb0 rK)
    (hok : ∀ (rM : MachineRegs), let spF := rb0.sp - 7392#64
      rM.sp = spF → rM.x19 = sretPtr → rM.x20 = spF + 0x450#64 → rM.x29 = spF + 0x1c80#64 →
      SimdCsEq rb0 rM →
      Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x1474#64)
        (ctx ∗ regsOwn rM ∗ StackBelow spF rem ∗ SessionStructureOwn m.Block (spF + 0x450#64) .full sd ∗
          ptsToUninit (spF + 0x5a8#64) 1 ∗ ptsToU8 (spF + 0x5a9#64) .full 1#8 ∗
          ptsToUninit (spF + 0x5aa#64) 6 ∗ ptsToUninit (spF + 0x5b0#64) 24 ∗
          ptsToUninit (spF + 0x5e0#64) 0x16a0 ∗ Keep) post) :
    let spF := rb0.sp - 7392#64
    Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x13a8#64)
      (ctx ∗ regsOwn rK ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x450#64) 8 ∗
        ptsToUninit (spF + 0x458#64) 8 ∗ ptsToUninit (spF + 0x460#64) 8 ∗
        ptsToUninit (spF + 0x468#64) 8 ∗ ptsToUninit (spF + 0x470#64) 8 ∗
        ptsToUninit (spF + 0x478#64) 8 ∗ ptsToUninit (spF + 0x480#64) 8 ∗
        ptsTo (spF + 0x488#64) .full (bs336.drop 48) ∗ ptsToUninit (spF + 0x5a8#64) 1 ∗
        ptsToUninit (spF + 0x5a9#64) 1 ∗ ptsToUninit (spF + 0x5aa#64) 6 ∗
        ptsToUninit (spF + 0x5b0#64) 24 ∗ ptsToUninit (spF + 0x5e0#64) 0x180 ∗
        ptsTo (spF + 0x760#64) .full (bs336.drop 48) ∗ ptsToUninit (spF + 0x880#64) 0xd70 ∗
        ptsToU64 (spF + 0x15f0#64) .full w0 ∗
        ptsToU64 (spF + 0x15f8#64) .full (word64OfBytesLE (bs336.take 48) 0) ∗
        ptsToU64 (spF + 0x1600#64) .full (word64OfBytesLE ((bs336.take 48).drop 8) 0) ∗
        ptsToU64 (spF + 0x1608#64) .full (word64OfBytesLE ((bs336.take 48).drop 16) 0) ∗
        ptsToU64 (spF + 0x1610#64) .full (word64OfBytesLE ((bs336.take 48).drop 24) 0) ∗
        ptsToU64 (spF + 0x1618#64) .full (word64OfBytesLE ((bs336.take 48).drop 32) 0) ∗
        ptsToU64 (spF + 0x1620#64) .full (word64OfBytesLE ((bs336.take 48).drop 40) 0) ∗
        ptsTo (spF + 0x1628#64) .full (bs336.drop 48) ∗ ptsToUninit (spF + 0x1748#64) 0x538 ∗
        ((ptsToU64 (spF + 0x450#64) .full w0 ∗ ptsTo ((spF + 0x450#64) + 8#64) .full bs336) -∗
          SessionStructureOwn m.Block (spF + 0x450#64) .full sd) ∗ Keep) post := by
  have hcode := env.hcode; have hl288 : (bs336.drop 48).length = 288 := by simp [hl336]
  have _ := hcode; have _ := hsp0; have _ := hf_le; dsimp only
  rw [regs_eq_of_fields rK { rK with
      sp := rb0.sp - 7392#64, x19 := sretPtr, x20 := w0,
      x21 := word64OfBytesLE ((bs336.take 48).drop 40) 0,
      x22 := (rb0.sp - 7392#64) + 0x80#64,
      x24 := word64OfBytesLE ((bs336.take 48).drop 32) 0,
      x25 := word64OfBytesLE ((bs336.take 48).drop 16) 0,
      x26 := word64OfBytesLE (bs336.take 48) 0,
      x27 := word64OfBytesLE ((bs336.take 48).drop 8) 0,
      x28 := word64OfBytesLE ((bs336.take 48).drop 24) 0,
      x29 := (rb0.sp - 7392#64) + 0x1c80#64 }
    (h19 := hx19) (h20 := hx20) (h21 := hx21) (h22 := hx22) (h24 := hx24)
    (h25 := hx25) (h26 := hx26) (h27 := hx27) (h28 := hx28) (h29 := hx29) (hsp := hsp)]
  refine reaches_pers_extract env.hmaxLogOff ?_; dsimp only [MaxLogOffCtx]
  refine reaches_ptsTo_lt_pow64 (ptr := pl.symAddr maxLogLevelFilterSym) (bs := leBytes64 0#64)
    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) fun hlog_va => ?_
  dsimp only [maxLogLevelFilterSym] at hlog_va ⊢; sym_steps to 0x1474
  (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_bind_regs rM
  refine reaches_apply_sub (pack_reloc_sd3 (rb0.sp - 7392#64) w0 bs336 hl336 sd)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_reloc_scratch (rb0.sp - 7392#64) hl288 (by sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by dsimp only [ptsToU8]; sep_perm) (hok rM rfl rfl rfl rfl hsimd)

set_option maxHeartbeats 400000 in
set_option maxRecDepth 2000 in
private theorem bug02_reloc_1360_to_1474 {Keep : SepProp} {rb0 r10 : MachineRegs} {rem : Nat}
    {post : BitVec 64 → SepProp} (sretPtr : BitVec 64) (sd : ProtoSessionData)
    (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7392 ≤ rb0.sp.toNat) (hrem : 0 ≤ rem)
    (hsp : r10.sp = rb0.sp - 7392#64) (hx19 : r10.x19 = sretPtr)
    (hx22 : r10.x22 = (rb0.sp - 7392#64) + 0x15f0#64)
    (hx29 : r10.x29 = (rb0.sp - 7392#64) + 0x1c80#64) (hsimd : SimdCsEq rb0 r10)
    (hok : ∀ (rM : MachineRegs), let spF := rb0.sp - 7392#64
      rM.sp = spF → rM.x19 = sretPtr → rM.x20 = spF + 0x450#64 → rM.x29 = spF + 0x1c80#64 →
      SimdCsEq rb0 rM →
      Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x1474#64)
        (ctx ∗ regsOwn rM ∗ StackBelow spF rem ∗ SessionStructureOwn m.Block (spF + 0x450#64) .full sd ∗
          ptsToUninit (spF + 0x5a8#64) 1 ∗ ptsToU8 (spF + 0x5a9#64) .full 1#8 ∗
          ptsToUninit (spF + 0x5aa#64) 6 ∗ ptsToUninit (spF + 0x5b0#64) 24 ∗
          ptsToUninit (spF + 0x5e0#64) 0x16a0 ∗ Keep) post) :
    let spF := rb0.sp - 7392#64
    Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x1360#64)
      (ctx ∗ regsOwn r10 ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x450#64) 0x178 ∗
        ptsToUninit (spF + 0x5e0#64) 0x1010 ∗ SessionStructureOwn m.Block (spF + 0x15f0#64) .full sd ∗
        ptsToUninit (spF + 0x1748#64) 0x538 ∗ Keep) post := by
  have hcode := env.hcode; have hv_m1 := env.hpl.no_veneers bug02InitiateAtom.id 0x1388
  have hv_m2 := env.hpl.no_veneers bug02InitiateAtom.id 0x13a4
  have h5e0_sp : ptsToUninit ((rb0.sp - 7392#64) + 0x5e0#64) 0x1010 =
      (ptsToUninit ((rb0.sp - 7392#64) + 0x5e0#64) 0x180 ∗
        ptsToUninit ((rb0.sp - 7392#64) + 0x760#64) 288 ∗
        ptsToUninit ((rb0.sp - 7392#64) + 0x880#64) 0xd70) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
      uninit_seg ((rb0.sp - 7392#64) + 0x5e0#64) [0x180, 288, 0xd70]
  have h450_sp : ptsToUninit ((rb0.sp - 7392#64) + 0x450#64) 0x178 =
      (ptsToUninit ((rb0.sp - 7392#64) + 0x450#64) 8 ∗ ptsToUninit ((rb0.sp - 7392#64) + 0x458#64) 8 ∗
        ptsToUninit ((rb0.sp - 7392#64) + 0x460#64) 8 ∗ ptsToUninit ((rb0.sp - 7392#64) + 0x468#64) 8 ∗
        ptsToUninit ((rb0.sp - 7392#64) + 0x470#64) 8 ∗ ptsToUninit ((rb0.sp - 7392#64) + 0x478#64) 8 ∗
        ptsToUninit ((rb0.sp - 7392#64) + 0x480#64) 8 ∗ ptsToUninit ((rb0.sp - 7392#64) + 0x488#64) 288 ∗
        ptsToUninit ((rb0.sp - 7392#64) + 0x5a8#64) 1 ∗ ptsToUninit ((rb0.sp - 7392#64) + 0x5a9#64) 1 ∗
        ptsToUninit ((rb0.sp - 7392#64) + 0x5aa#64) 6 ∗ ptsToUninit ((rb0.sp - 7392#64) + 0x5b0#64) 24) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
      uninit_seg ((rb0.sp - 7392#64) + 0x450#64) [8, 8, 8, 8, 8, 8, 8, 288, 1, 1, 6, 24]
  have h450_344 : ((rb0.sp - 7392#64) + 0x450#64).toNat + (8 + 336) ≤ 2 ^ 64 := by bv_omega
  have _ := hcode; have _ := hsp0; have _ := hf_le; have _ := hrem; have _ := hv_m1; have _ := hv_m2; dsimp only
  refine reaches_apply_sub (relocHead_sessionStructure m.Block sd ((rb0.sp - 7392#64) + 0x15f0#64)
    ((rb0.sp - 7392#64) + 0x450#64) h450_344) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨w0, bs336, hw0, hl336⟩
  have hl48 : (bs336.take 48).length = 48 := by simp [hl336]
  have hbs336_sp : ptsTo ((rb0.sp - 7392#64) + 0x15f8#64) .full bs336 =
      (ptsTo ((rb0.sp - 7392#64) + 0x15f8#64) .full (bs336.take 48) ∗
        ptsTo ((rb0.sp - 7392#64) + 0x1628#64) .full (bs336.drop 48)) := by
    have ha := ptsTo_append (addr := (rb0.sp - 7392#64) + 0x15f8#64) (dq := .full)
      (bs1 := bs336.take 48) (bs2 := bs336.drop 48) (by simp [hl336])
    rw [List.take_append_drop 48 bs336,
      show BitVec.ofNat 64 (bs336.take 48).length = 48#64 by simp [hl48]] at ha
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using ha
  sep_rw [Entails.of_eq hbs336_sp]
  sep_rw [Entails.of_eq (split_ptsTo_48_6x64 ((rb0.sp - 7392#64) + 0x15f8#64) hl48)]
  sep_rw [Entails.of_eq h5e0_sp]; sep_rw [Entails.of_eq h450_sp]
  rw [regs_eq_of_fields r10 { r10 with
      sp := rb0.sp - 7392#64, x19 := sretPtr, x22 := (rb0.sp - 7392#64) + 0x15f0#64,
      x29 := (rb0.sp - 7392#64) + 0x1c80#64 } (h19 := hx19) (h22 := hx22) (h29 := hx29) (hsp := hsp)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x1388
  sym_call (bug02_memcpy_uninit_ok env .full (bs336.drop 48))
  have hcsM1 := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨_⟩
  sym_steps to 0x1390; sym_branch hcmn1
  · exact False.elim (neg1_add1_ne_zero_iff hw0.1 (beq_iff_eq.mp hcmn1))
  sym_steps to 0x13a4
  sym_call (bug02_memcpy_uninit_ok env .full (bs336.drop 48))
  have hcsM2 := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨_⟩; sym_bind_regs rK
  exact Reaches.mono_pre (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
    (bug02_logskip_13a8_to_1474 (rb0 := rb0) (rK := rK) (rem := rem) sretPtr w0 bs336 hl336 sd
      env hsp0 hf_le rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (simdCsEq_of_cs (simdCsEq_of_cs hsimd hcsM1) hcsM2) hok)

/-! ## 3. Sub-Step 4b (`+0x1474..+0x15f8`): `get_local_registration_id` Happy Path -/

set_option maxHeartbeats 400000 in
private theorem bug02_get_local_reg_1474_to_15f8 {Keep : SepProp} {rb0 rM : MachineRegs} {rem pa7 sa7 : Nat}
    {dqIdOwn dqFs : Dfrac} {entries : FsPath → Option FsEntry} {chIdOwn : DirChanges}
    {post : BitVec 64 → SepProp}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr : BitVec 64) (localRegId : BitVec 32)
    (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7392 ≤ rb0.sp.toNat)
    (hrem : 128 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem)
    (hv_reg : DirValidRead entries [] chIdOwn regIdFileBytes)
    (hreg : evalGetLocalRegId entries chIdOwn = some localRegId)
    (hpa7 : 132224 + sops.pollPhys ≤ pa7) (hsa7 : 32 + sops.pollSlots ≤ sa7)
    (hsp : rM.sp = rb0.sp - 7392#64) (hx19 : rM.x19 = sretPtr)
    (hx20 : rM.x20 = (rb0.sp - 7392#64) + 0x450#64)
    (hx29 : rM.x29 = (rb0.sp - 7392#64) + 0x1c80#64) (hsimd : SimdCsEq rb0 rM)
    (hok : ∀ pa8 sa8 (r12 : MachineRegs), let spF := rb0.sp - 7392#64
      pa7 - (132224 + sops.pollPhys) ≤ pa8 → sa7 - (32 + sops.pollSlots) ≤ sa8 →
      r12.sp = spF → r12.x19 = sretPtr → r12.x20 = spF + 0x450#64 →
      r12.x27.truncate 32 = localRegId → r12.x29 = spF + 0x1c80#64 → SimdCsEq rb0 r12 →
      Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x15f8#64)
        (ctx ∗ regsOwn r12 ∗ StackBelow spF rem ∗
          Bug02InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
          ptsToU64 (spF + 0x5b0#64) .full (spF + 0x450#64) ∗ ptsToUninit (spF + 0x5b8#64) 16 ∗
          Bug02WakerSlots pl spF ∗ ptsToUninit (spF + 0x5e0#64) 0x16a0 ∗
          DirOwn m.Block idPtr 1#64 0 dqIdOwn chIdOwn ∗ fdCredit 1 ∗ fsEntries dqFs entries ∗
          m.Heap pa8 sa8 ∗ Keep) post) :
    let spF := rb0.sp - 7392#64
    Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x1474#64)
      (ctx ∗ regsOwn rM ∗ StackBelow spF rem ∗
        Bug02InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        ptsToUninit (spF + 0x5b0#64) 24 ∗ Bug02WakerSlots pl spF ∗
        ptsToUninit (spF + 0x5e0#64) 0x16a0 ∗
        DirOwn m.Block idPtr 1#64 0 dqIdOwn chIdOwn ∗ fdCredit 1 ∗ fsEntries dqFs entries ∗
        m.Heap pa7 sa7 ∗ Keep) post := by
  have hcode := env.hcode; have hv_d := env.hpl.no_veneers bug02InitiateAtom.id 0x15ec
  have ⟨hspF_al, _, _, _, _, h15f0_al, _, h15f0_48, _, _⟩ := bug02_frame_bounds hsp0 hf_le
  have h5b0 : ptsToUninit ((rb0.sp - 7392#64) + 0x5b0#64) 24 =
      (ptsToUninit ((rb0.sp - 7392#64) + 0x5b0#64) 8 ∗
        ptsToUninit ((rb0.sp - 7392#64) + 0x5b8#64) 8 ∗
        ptsToUninit ((rb0.sp - 7392#64) + 0x5c0#64) 8) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
      uninit_seg ((rb0.sp - 7392#64) + 0x5b0#64) [8, 8, 8]
  have h5e0 : ptsToUninit ((rb0.sp - 7392#64) + 0x5e0#64) 0x16a0 =
      (ptsToUninit ((rb0.sp - 7392#64) + 0x5e0#64) 0x1010 ∗
        ptsToUninit ((rb0.sp - 7392#64) + 0x15f0#64) 48 ∗
        ptsToUninit ((rb0.sp - 7392#64) + 0x1620#64) 0x660) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
      uninit_seg ((rb0.sp - 7392#64) + 0x5e0#64) [0x1010, 48, 0x660]
  have _ := hcode; have _ := hv_d; dsimp only
  have hm16p : mallocPhysCost 16 = 131840 := by decide
  have hm16s : mallocSlotsCost 16 = 32 := by decide
  have hpa16 : mallocPhysCost 16 ≤ pa7 := by omega
  have hsa16 : mallocSlotsCost 16 ≤ sa7 := by omega
  refine reaches_pers_extract (bug02_vt_get_reg_id env) ?_; sym_open_inv
  sep_rw [Entails.of_eq h5b0]; sep_rw [Entails.of_eq h5e0]
  rw [regs_eq_of_fields rM { rM with
      sp := rb0.sp - 7392#64, x19 := sretPtr, x20 := (rb0.sp - 7392#64) + 0x450#64,
      x29 := (rb0.sp - 7392#64) + 0x1c80#64 } (h19 := hx19) (h20 := hx20) (h29 := hx29) (hsp := hsp)]
  dsimp only [Bug02InitiateLocals]; sym_steps to 0x1480; sym_step; sym_bind_regs rCall1
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  refine reaches_blr_call (rb := rCall1) (cap := rem) (nextPc := pl.atomAddr bug02InitiateAtom.id + 0x1484#64)
    (env.hs.get_local_reg_ok idPtr pa7 sa7) hspF_al rfl
    (by dsimp [getLocalRegistrationIdSpec, boxed16SelfTraitSpec]; omega)
    (by dsimp only [getLocalRegistrationIdSpec, boxed16SelfTraitSpec]
        rw [show rCall1.sp = rb0.sp - 7392#64 from rfl, pure_eq_emp ⟨rfl, hpa16, hsa16⟩, emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun r1 hcs1 => ?_
  rw [show rCall1.sp = rb0.sp - 7392#64 from rfl]
  dsimp only [getLocalRegistrationIdSpec, boxed16SelfTraitSpec]; sym_open_inv as ⟨hvt1⟩
  refine reaches_pers_extract env.hs.vt_get_local_reg ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  rw [regs_eq_of_fields r1 { r1 with
      sp := rb0.sp - 7392#64, x1 := pl.atomAddr getLocalRegistrationIdFutVtAtom.id,
      x19 := sretPtr, x20 := (rb0.sp - 7392#64) + 0x450#64, x29 := (rb0.sp - 7392#64) + 0x1c80#64 }
    (h1 := hvt1) (h19 := hcs1.x19_eq) (h20 := hcs1.x20_eq) (h29 := hcs1.x29_eq) (hsp := hcs1.sp_eq)]
  sym_steps to 0x149c; sym_step; sym_bind_regs rCall2
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  refine reaches_blr_call (rb := rCall2) (cap := rem) (nextPc := pl.atomAddr bug02InitiateAtom.id + 0x14a0#64)
    (env.hs.poll_get_local_reg_ok ((rb0.sp - 7392#64) + 0x15f0#64) r1.x0 idPtr dqIdOwn dqFs entries chIdOwn
      (pa7 - mallocPhysCost 16) (sa7 - mallocSlotsCost 16))
    hspF_al rfl (by dsimp [getLocalRegistrationIdPollSpec]; omega)
    (by dsimp only [getLocalRegistrationIdPollSpec]
        rw [show rCall2.sp = rb0.sp - 7392#64 from rfl,
          pure_eq_emp ⟨rfl, rfl, h15f0_al, h15f0_48, hv_reg, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun r2 hcs2 => ?_
  rw [show rCall2.sp = rb0.sp - 7392#64 from rfl]
  dsimp only [getLocalRegistrationIdPollSpec]; rw [hreg]; sym_open_inv as ⟨pa8, sa8, hpa8, hsa8⟩
  dsimp only [PollReadyU32ResultOwn]; sym_open_inv as ⟨tail36, _, hl36⟩
  let bs40 := leBytes32 localRegId ++ tail36
  have hl40 : bs40.length = 40 := by simp [bs40, hl36, show (leBytes32 localRegId).length = 4 from rfl]
  have h15f8_40 : (ptsToU32 (((rb0.sp - 7392#64) + 0x15f0#64) + 8#64) .full localRegId ∗
      ptsTo (((rb0.sp - 7392#64) + 0x15f0#64) + 12#64) .full tail36) =
      ptsTo ((rb0.sp - 7392#64) + 0x15f8#64) .full bs40 := by
    have ha := (ptsTo_append (addr := (rb0.sp - 7392#64) + 0x15f8#64) (dq := .full)
      (bs1 := leBytes32 localRegId) (bs2 := tail36)
      (by simp only [hl36, show (leBytes32 localRegId).length = 4 from rfl]; bv_omega)).symm
    dsimp only [ptsToU32, bs40]
    simpa only [show (leBytes32 localRegId).length = 4 from rfl, BitVec.add_assoc, BitVec.reduceAdd] using ha
  sep_rw [Entails.of_eq h15f8_40]; sep_rw [Entails.of_eq (split_ptsTo_15f8 (rb0.sp - 7392#64) hl40)]
  refine Reaches.mono_pre (P' := ctx ∗ _) (by sep_perm) ?_
  refine reaches_pers_extract env.hs.vt_get_local_reg ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  rw [regs_eq_of_fields r2 { r2 with
      sp := rb0.sp - 7392#64, x19 := sretPtr, x20 := (rb0.sp - 7392#64) + 0x450#64,
      x29 := (rb0.sp - 7392#64) + 0x1c80#64 }
    (h19 := hcs2.x19_eq) (h20 := hcs2.x20_eq) (h29 := hcs2.x29_eq) (hsp := hcs2.sp_eq)]
  dsimp only [resultOkNeg2Word, ptsToU64]; sym_steps to 0x15d0; sym_bind_regs rD0
  refine bug02_opt_drop_15d0 (rb := rD0) (rem := rem) env.hcode env.hs.fut_drop_noop_ok hspF_al rfl
    (by rw [show rD0.sp = rb0.sp - 7392#64 from rfl]; sep_frame; exact Entails.rfl) fun rD1 hcsD1 => ?_
  rw [show rD0.sp = rb0.sp - 7392#64 from rfl]
  rw [regs_eq_of_fields rD1 { rD1 with
      sp := rb0.sp - 7392#64, x19 := sretPtr, x20 := (rb0.sp - 7392#64) + 0x450#64,
      x22 := pl.atomAddr getLocalRegistrationIdFutVtAtom.id, x23 := r1.x0,
      x26 := 0xfffffffffffffffe#64, x27 := word64OfBytesLE bs40 0,
      x29 := (rb0.sp - 7392#64) + 0x1c80#64 }
    (h19 := hcsD1.x19_eq) (h20 := hcsD1.x20_eq) (h22 := hcsD1.x22_eq) (h23 := hcsD1.x23_eq)
    (h26 := hcsD1.x26_eq) (h27 := hcsD1.x27_eq) (h29 := hcsD1.x29_eq) (hsp := hcsD1.sp_eq)]
  refine reaches_forget_boxed16Self r1.x0 idPtr 1#8 (by sep_frame; exact Entails.rfl) fun hne_fut => ?_
  have _ := hne_fut; sym_steps to 0x15ec
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (bug02_dealloc_ok env r1.x0 16 pa8 sa8)
  have hcsF := ‹CalleeSavedPreserved _ _›
  (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x15f8; sym_bind_regs r12
  refine reaches_forget_u64 ((rb0.sp - 7392#64) + 0x5b8#64) r1.x0 (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl)
    (reaches_forget_u64 ((rb0.sp - 7392#64) + 0x5c0#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl)
      (reaches_merge_uninit ((rb0.sp - 7392#64) + 0x5b8#64) 8 8 (by decide)
        (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
        (reaches_reset_5e0_poll48 (rb0.sp - 7392#64) hl40
          (by dsimp only [resultOkNeg2Word, ptsToU64]; sep_frame; exact Entails.rfl) ?_)))
  have hsimd2 : SimdCsEq rb0 r2 := simdCsEq_of_cs (simdCsEq_of_cs hsimd hcs1) hcs2
  exact Reaches.mono_pre (by dsimp only [Bug02InitiateLocals, ptsToU64]; sep_perm)
    (hok pa8 sa8 r12 (by omega) (by omega) rfl rfl rfl
      (word64_truncate32_leBytes32_append localRegId (by omega)) rfl
      (simdCsEq_of_cs (simdCsEq_of_cs hsimd2 hcsD1) hcsF))

/-! ## 4. Sub-Step 4c (`+0x15f8..+0x16f8`): Registration-ID Stores & `save_identity` Happy Path -/

set_option maxHeartbeats 400000 in
private theorem bug02_save_id_15f8_to_16f8 {Keep : SepProp} {rb0 r12 : MachineRegs} {rem pa8 sa8 : Nat}
    {dqR dqB dqFs : Dfrac} {entries : FsPath → Option FsEntry} {rName : List (BitVec 8)} {rDev : BitVec 8}
    {chIdPeers : DirChanges} {post : BitVec 64 → SepProp}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr : BitVec 64)
    (ctBs sendRk pqState : List (BitVec 8)) (ourIk : IdentityKey) (basePub : PublicKey)
    (sendKp : KeyPair) (bundle : PreKeyBundleData) (ck sendCk : ChainKey) (localRegId : BitVec 32)
    (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7392 ≤ rb0.sp.toNat)
    (hrem : 48 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem)
    (hid_80 : idPtr.toNat + 80 ≤ 2 ^ 64) (hrn_len : rName.length ≤ 8180) (hpeers_cap : chIdPeers.length ≤ 64)
    (hv_peers : DirValidRead entries identitiesDirBytes chIdPeers rName)
    (hpeer : evalPeerIdentity entries chIdPeers rName = some none)
    (hpa8 : 132608 + sops.pollPhys ≤ pa8) (hsa8 : 32 + sops.pollSlots ≤ sa8)
    (hsp : r12.sp = rb0.sp - 7392#64) (hx19 : r12.x19 = sretPtr)
    (hx20 : r12.x20 = (rb0.sp - 7392#64) + 0x450#64) (hx27 : r12.x27.truncate 32 = localRegId)
    (hx29 : r12.x29 = (rb0.sp - 7392#64) + 0x1c80#64) (hsimd : SimdCsEq rb0 r12)
    (hok : ∀ pa9 sa9 (r13 : MachineRegs), let spF := rb0.sp - 7392#64
      pa8 - (132608 + sops.pollPhys) ≤ pa9 → sa8 - (32 + sops.pollSlots) ≤ sa9 →
      r13.sp = spF → r13.x19 = sretPtr → r13.x20 = spF + 0x450#64 → r13.x29 = spF + 0x1c80#64 →
      SimdCsEq rb0 r13 →
      Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x16f8#64)
        (ctx ∗ regsOwn r13 ∗ StackBelow spF rem ∗
          Bug02InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
          SessionStructureOwn m.Block (spF + 0x450#64) .full
            (bug02BuildSessionState ourIk bundle basePub sendKp sendRk ck sendCk pqState ctBs localRegId) ∗
          ptsToU8 (spF + 0x5a9#64) .full 1#8 ∗ ptsToUninit (spF + 0x5b0#64) 24 ∗
          Bug02WakerSlots pl spF ∗ ptsToUninit (spF + 0x5e0#64) 0x16a0 ∗
          CliAddressOwn m.Block remotePtr dqR rName rDev ∗
          DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full
            (dirUpsert chIdPeers rName bundle.identityKey.publicKey.serialize) ∗
          PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ fdCredit 1 ∗ fsEntries dqFs entries ∗
          m.Heap pa9 sa9 ∗ Keep) post) :
    let spF := rb0.sp - 7392#64
    Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x15f8#64)
      (ctx ∗ regsOwn r12 ∗ StackBelow spF rem ∗
        Bug02InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        SessionStructureOwn m.Block (spF + 0x450#64) .full
          (bug02Sd3 ourIk bundle basePub sendKp sendRk ck sendCk pqState ctBs) ∗
        ptsToU8 (spF + 0x5a9#64) .full 1#8 ∗ ptsToU64 (spF + 0x5b0#64) .full (spF + 0x450#64) ∗
        ptsToUninit (spF + 0x5b8#64) 16 ∗ Bug02WakerSlots pl spF ∗
        ptsToUninit (spF + 0x5e0#64) 0x16a0 ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ fdCredit 1 ∗ fsEntries dqFs entries ∗
        m.Heap pa8 sa8 ∗ Keep) post := by
  have hcode := env.hcode; have hv_d := env.hpl.no_veneers bug02InitiateAtom.id 0x16ec
  have ⟨hspF_al, _, _, _, _, h15f0_al, _, h15f0_48, _, _⟩ := bug02_frame_bounds hsp0 hf_le
  have h5b8 : ptsToUninit ((rb0.sp - 7392#64) + 0x5b8#64) 16 =
      (ptsToUninit ((rb0.sp - 7392#64) + 0x5b8#64) 8 ∗ ptsToUninit ((rb0.sp - 7392#64) + 0x5c0#64) 8) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
      uninit_seg ((rb0.sp - 7392#64) + 0x5b8#64) [8, 8]
  have h5e0 : ptsToUninit ((rb0.sp - 7392#64) + 0x5e0#64) 0x16a0 =
      (ptsToUninit ((rb0.sp - 7392#64) + 0x5e0#64) 0x1010 ∗
        ptsToUninit ((rb0.sp - 7392#64) + 0x15f0#64) 48 ∗
        ptsToUninit ((rb0.sp - 7392#64) + 0x1620#64) 0x660) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
      uninit_seg ((rb0.sp - 7392#64) + 0x5e0#64) [0x1010, 48, 0x660]
  have _ := hcode; have _ := hv_d; dsimp only
  have hm32p : mallocPhysCost 32 = 132608 := by decide
  have hm32s : mallocSlotsCost 32 = 32 := by decide
  have hpa32 : mallocPhysCost 32 ≤ pa8 := by omega
  have hsa32 : mallocSlotsCost 32 ≤ sa8 := by omega
  refine reaches_pers_extract (bug02_vt_save_id env) ?_; sym_open_inv
  refine reaches_apply_sub (sessionStructure_set_regs_450_lens m.Block (rb0.sp - 7392#64)
    (bug02Sd3 ourIk bundle basePub sendKp sendRk ck sendCk pqState ctBs) bundle.registrationId localRegId)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨h450_bnd⟩; have _ := h450_bnd
  refine reaches_apply_sub (preKeyBundleOwn_reg_ik_lens m.Block bundlePtr dqB bundle)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨hbnd_bundle⟩; have _ := hbnd_bundle
  refine reaches_apply_sub (cliAddressOwn_as_ref m.Block remotePtr dqR rName rDev)
    (by sep_frame; exact Entails.rfl) ?_
  sep_rw [Entails.of_eq h5b8]; sep_rw [Entails.of_eq h5e0]; dsimp only [Bug02InitiateLocals]
  have hslots := bug02_save_id_slots_eq pl (rb0.sp - 7392#64) remotePtr localPtr idPtr bundlePtr
  refine reaches_apply_sub (Entails.of_eq hslots) (by sep_frame; exact Entails.rfl) ?_
  rw [regs_eq_of_fields r12 { r12 with
      sp := rb0.sp - 7392#64, x19 := sretPtr, x20 := (rb0.sp - 7392#64) + 0x450#64,
      x29 := (rb0.sp - 7392#64) + 0x1c80#64 } (h19 := hx19) (h20 := hx20) (h29 := hx29) (hsp := hsp)]
  sym_steps to 0x161c; sym_step; sym_bind_regs rCall1
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  refine reaches_blr_call (rb := rCall1) (cap := rem) (nextPc := pl.atomAddr bug02InitiateAtom.id + 0x1620#64)
    (env.hs.save_identity_ok idPtr remotePtr (bundlePtr + 0x78#64) pa8 sa8) hspF_al rfl
    (by dsimp [saveIdentitySpec, boxed32Ptr3TraitSpec]; omega)
    (by dsimp only [saveIdentitySpec, boxed32Ptr3TraitSpec]
        rw [show rCall1.sp = rb0.sp - 7392#64 from rfl, pure_eq_emp ⟨rfl, rfl, rfl, hpa32, hsa32⟩, emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun r1 hcs1 => ?_
  rw [show rCall1.sp = rb0.sp - 7392#64 from rfl]
  dsimp only [saveIdentitySpec, boxed32Ptr3TraitSpec]; sym_open_inv as ⟨hvt1⟩
  refine reaches_pers_extract env.hs.vt_save_identity ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  have hsd_eq : { bug02Sd3 ourIk bundle basePub sendKp sendRk ck sendCk pqState ctBs with
      remoteRegistrationId := bundle.registrationId, localRegistrationId := localRegId } =
      bug02BuildSessionState ourIk bundle basePub sendKp sendRk ck sendCk pqState ctBs localRegId := rfl
  have hpack_sd : (ptsTo ((rb0.sp - 7392#64) + 0x5a0#64) .full (leBytes32 bundle.registrationId) ∗
      ptsTo ((rb0.sp - 7392#64) + 0x5a4#64) .full (leBytes32 (r12.x27.truncate 32)) ∗
      ((ptsToU32 ((rb0.sp - 7392#64) + 0x5a0#64) .full bundle.registrationId ∗
          ptsToU32 ((rb0.sp - 7392#64) + 0x5a4#64) .full localRegId) -∗
        SessionStructureOwn m.Block ((rb0.sp - 7392#64) + 0x450#64) .full
          (bug02BuildSessionState ourIk bundle basePub sendKp sendRk ck sendCk pqState ctBs localRegId))) ⊢
      SessionStructureOwn m.Block ((rb0.sp - 7392#64) + 0x450#64) .full
        (bug02BuildSessionState ourIk bundle basePub sendKp sendRk ck sendCk pqState ctBs localRegId) := by
    rw [hx27]; dsimp only [ptsToU32]; exact Entails.trans (by rw [← sepConj_assoc]; exact Entails.rfl) (sepImp_mp_swap _ _)
  rw [hsd_eq]
  refine reaches_apply_sub hpack_sd (by sep_frame; exact Entails.rfl) ?_
  rw [regs_eq_of_fields r1 { r1 with
      sp := rb0.sp - 7392#64, x1 := pl.atomAddr saveIdentityFutVtAtom.id,
      x19 := sretPtr, x20 := (rb0.sp - 7392#64) + 0x450#64, x29 := (rb0.sp - 7392#64) + 0x1c80#64 }
    (h1 := hvt1) (h19 := hcs1.x19_eq) (h20 := hcs1.x20_eq) (h29 := hcs1.x29_eq) (hsp := hcs1.sp_eq)]
  refine reaches_forget_u64 ((rb0.sp - 7392#64) + 0x5b0#64) _ (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x1638; sym_step; sym_bind_regs rCall2
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  refine reaches_blr_call (rb := rCall2) (cap := rem) (nextPc := pl.atomAddr bug02InitiateAtom.id + 0x163c#64)
    (env.hs.poll_save_identity_ok ((rb0.sp - 7392#64) + 0x15f0#64) r1.x0 idPtr remotePtr (bundlePtr + 0x78#64)
      dqR dqB dqFs entries chIdPeers rName rDev bundle.identityKey (pa8 - mallocPhysCost 32) (sa8 - mallocSlotsCost 32))
    hspF_al rfl (by dsimp [saveIdentityPollSpec]; omega)
    (by dsimp only [saveIdentityPollSpec]
        rw [show rCall2.sp = rb0.sp - 7392#64 from rfl,
          pure_eq_emp ⟨rfl, rfl, h15f0_al, h15f0_48, hid_80, hrn_len, hpeers_cap, hv_peers, by omega, by omega⟩,
          emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun r2 hcs2 => ?_
  rw [show rCall2.sp = rb0.sp - 7392#64 from rfl]
  dsimp only [saveIdentityPollSpec]; rw [hpeer]; dsimp only; sym_open_inv as ⟨pa9, sa9, hpa9, hsa9⟩
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  refine reaches_apply_sub (Entails.of_eq hslots.symm) (by sep_frame; exact Entails.rfl)
    (reaches_apply_sub (sepImp_mp_swap (CliAddressRef m.Block remotePtr dqR rName rDev)
        (CliAddressOwn m.Block remotePtr dqR rName rDev)) (by sep_frame; exact Entails.rfl)
      (reaches_apply_sub (sepImp_mp_swap
          (IdentityKeyAt (bundlePtr + 0x78#64) dqB bundle.identityKey ∗
            ptsToU32 (bundlePtr + 0x98#64) dqB bundle.registrationId)
          (PreKeyBundleOwn m.Block bundlePtr dqB bundle)) (by sep_frame; exact Entails.rfl) ?_))
  refine Reaches.mono_pre (P' := ctx ∗ _) (by sep_perm) ?_
  refine reaches_pers_extract env.hs.vt_save_identity ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  dsimp only [PollReadyBoolResultOwn]; sym_open_inv as ⟨tail39, _, hl39⟩
  let bs40 := [0#8] ++ tail39
  have hl40 : bs40.length = 40 := by simp [bs40, hl39]
  have h15f8_40 : (ptsToU8 (((rb0.sp - 7392#64) + 0x15f0#64) + 8#64) .full 0#8 ∗
      ptsTo (((rb0.sp - 7392#64) + 0x15f0#64) + 9#64) .full tail39) =
      ptsTo ((rb0.sp - 7392#64) + 0x15f8#64) .full bs40 := by
    have ha := (ptsTo_append (addr := (rb0.sp - 7392#64) + 0x15f8#64) (dq := .full)
      (bs1 := [0#8]) (bs2 := tail39) (by simp only [List.length_singleton, hl39]; bv_omega)).symm
    dsimp only [ptsToU8, bs40]
    simpa only [List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd] using ha
  sep_rw [Entails.of_eq h15f8_40]; sep_rw [Entails.of_eq (split_ptsTo_15f8 (rb0.sp - 7392#64) hl40)]
  refine Reaches.mono_pre (P' := ctx ∗ _) (by sep_perm) ?_
  refine reaches_pers_extract env.hs.vt_get_local_reg ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  rw [regs_eq_of_fields r2 { r2 with
      sp := rb0.sp - 7392#64, x19 := sretPtr, x20 := (rb0.sp - 7392#64) + 0x450#64,
      x29 := (rb0.sp - 7392#64) + 0x1c80#64 }
    (h19 := hcs2.x19_eq) (h20 := hcs2.x20_eq) (h29 := hcs2.x29_eq) (hsp := hcs2.sp_eq)]
  dsimp only [resultOkNeg2Word, ptsToU64]; sym_steps to 0x16d0; sym_bind_regs rD0
  refine bug02_opt_drop_16d0 (rb := rD0) (rem := rem) env.hcode env.hs.fut_drop_noop_ok hspF_al rfl
    (by rw [show rD0.sp = rb0.sp - 7392#64 from rfl]; sep_frame; exact Entails.rfl) fun rD1 hcsD1 => ?_
  rw [show rD0.sp = rb0.sp - 7392#64 from rfl]
  rw [regs_eq_of_fields rD1 { rD1 with
      sp := rb0.sp - 7392#64, x19 := sretPtr, x20 := (rb0.sp - 7392#64) + 0x450#64,
      x22 := pl.atomAddr saveIdentityFutVtAtom.id, x23 := r1.x0,
      x26 := 0xfffffffffffffffe#64, x29 := (rb0.sp - 7392#64) + 0x1c80#64 }
    (h19 := hcsD1.x19_eq) (h20 := hcsD1.x20_eq) (h22 := hcsD1.x22_eq) (h23 := hcsD1.x23_eq)
    (h26 := hcsD1.x26_eq) (h29 := hcsD1.x29_eq) (hsp := hcsD1.sp_eq)]
  refine reaches_forget_boxed32Ptr3 r1.x0 idPtr remotePtr (bundlePtr + 0x78#64) 1#8
    (by sep_frame; exact Entails.rfl) fun hne_fut => ?_
  have _ := hne_fut; sym_steps to 0x16ec
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (bug02_dealloc_ok env r1.x0 32 pa9 sa9)
  have hcsF := ‹CalleeSavedPreserved _ _›
  (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x16f8; sym_bind_regs r13
  refine reaches_reset_5b0_2x8 (rb0.sp - 7392#64) (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl)
    (reaches_reset_5e0_poll48 (rb0.sp - 7392#64) hl40
      (by dsimp only [resultOkNeg2Word, ptsToU64]; sep_frame; exact Entails.rfl) ?_)
  have hsimd2 : SimdCsEq rb0 r2 := simdCsEq_of_cs (simdCsEq_of_cs hsimd hcs1) hcs2
  exact Reaches.mono_pre (by dsimp only [Bug02InitiateLocals]; sep_perm)
    (hok pa9 sa9 r13 (by omega) (by omega) rfl rfl rfl rfl
      (simdCsEq_of_cs (simdCsEq_of_cs hsimd2 hcsD1) hcsF))

/-! ## 5. Sub-Step 4d (`+0x16f8..+0x1884` -> `+0x034c`): `promote_state`, `store_session`, & Epilogue -/

set_option maxHeartbeats 400000 in
private theorem bug02_ok_17d4_to_ret {Frame Out : SepProp} {rb0 rb : MachineRegs} {rem pa sa : Nat}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair)
    (bundle : PreKeyBundleData) (selfS : Bool) (newSd : ProtoSessionData)
    (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7392 ≤ rb0.sp.toNat) (hrem : 128 + m.freeStackNeed ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hkpk_len : bundle.kyberPreKeyPublicRaw.length = 1568)
    (hsp : rb.sp = rb0.sp - 7392#64) (hx19 : rb.x19 = sretPtr) (hsimd : SimdCsEq rb0 rb)
    (hwand : PollReadyUnitResultOwn m.Block sretPtr true ∗ m.Heap pa sa ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 7392#64
    Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x17d4#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x80 ∗
        Bug02InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        SessionRecordRawOwn m.Block (spF + 0x118#64) .full [] (some newSd) ∗
        Bug02Params44a m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        ptsToUninit (spF + 0x450#64) 344 ∗ ptsToUninit (spF + 0x5a8#64) 1 ∗
        ptsToU8 (spF + 0x5a9#64) .full 0#8 ∗ ptsToUninit (spF + 0x5aa#64) 6 ∗
        ptsToUninit (spF + 0x5b0#64) 24 ∗ Bug02WakerSlots pl spF ∗
        ptsToUninit (spF + 0x5e0#64) 0x16a0 ∗ SavedRegs96 (spF + 0x1c80#64) rb0 ∗
        m.Heap pa sa ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp (rem + 7392) ∗ Out) := by
  have hcode := env.hcode; have hv_kpk := env.hpl.no_veneers bug02InitiateAtom.id 0x17e8
  have hv_ss := env.hpl.no_veneers bug02InitiateAtom.id 0x1800
  have hv_df := env.hpl.no_veneers bug02InitiateAtom.id 0x187c
  have _ := hcode; have _ := hv_kpk; have _ := hv_ss; have _ := hv_df; dsimp only
  dsimp only [Bug02Params44a]; sym_open_inv as ⟨hkpk_ne, hkpk_bnd⟩
  have _ := hkpk_ne; have _ := hkpk_bnd
  refine reaches_forget_ptsTo_len kpkClonePtr 1568 hkpk_len (by sep_frame; exact Entails.rfl) ?_
  rw [regs_eq_of_fields rb { rb with sp := rb0.sp - 7392#64, x19 := sretPtr } (h19 := hx19) (hsp := hsp)]
  sym_steps to 0x17e8; sym_call (bug02_dealloc_ok env kpkClonePtr 1568 pa sa)
  have hcsKpk := ‹CalleeSavedPreserved _ _›
  refine reaches_forget_u8 ((rb0.sp - 7392#64) + 0x5a9#64) 0#8
    (by dsimp only [ptsToU8]; sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (Entails.of_eq (merge_450_slots (rb0.sp - 7392#64)).symm)
    (by sep_frame; exact Entails.rfl) ?_
  have hm_44a : ptsToUninit ((rb0.sp - 7392#64) + 0x44a#64) 0x17e =
      (ptsToUninit ((rb0.sp - 7392#64) + 0x44a#64) 6 ∗ ptsToUninit ((rb0.sp - 7392#64) + 0x450#64) 0x178) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
      uninit_seg ((rb0.sp - 7392#64) + 0x44a#64) [6, 0x178]
  refine reaches_apply_sub (Entails.of_eq hm_44a.symm) (by sep_frame; exact Entails.rfl) ?_
  have hsh : ((rb0.sp - 7392#64) - 0x10#64) + 0x298#64 = (rb0.sp - 7392#64) + 0x288#64 := by bv_omega
  refine reaches_forget_paramsStack_298 ((rb0.sp - 7392#64) - 0x10#64) kpkClonePtr ourIk ourIdSk baseKp
    bundle selfS (by
      rw [show ((rb0.sp - 7392#64) - 0x10#64) + 0x298#64 = (rb0.sp - 7392#64) + 0x288#64 by bv_omega,
          show ((rb0.sp - 7392#64) - 0x10#64) + 0x2d8#64 = (rb0.sp - 7392#64) + 0x2c8#64 by bv_omega,
          show ((rb0.sp - 7392#64) - 0x10#64) + 0x300#64 = (rb0.sp - 7392#64) + 0x2f0#64 by bv_omega,
          show ((rb0.sp - 7392#64) - 0x10#64) + 0x308#64 = (rb0.sp - 7392#64) + 0x2f8#64 by bv_omega,
          show ((rb0.sp - 7392#64) - 0x10#64) + 0x348#64 = (rb0.sp - 7392#64) + 0x338#64 by bv_omega,
          show ((rb0.sp - 7392#64) - 0x10#64) + 0x388#64 = (rb0.sp - 7392#64) + 0x378#64 by bv_omega,
          show ((rb0.sp - 7392#64) - 0x10#64) + 0x3c8#64 = (rb0.sp - 7392#64) + 0x3b8#64 by bv_omega,
          show ((rb0.sp - 7392#64) - 0x10#64) + 0x3e8#64 = (rb0.sp - 7392#64) + 0x3d8#64 by bv_omega,
          show ((rb0.sp - 7392#64) - 0x10#64) + 0x408#64 = (rb0.sp - 7392#64) + 0x3f8#64 by bv_omega,
          show ((rb0.sp - 7392#64) - 0x10#64) + 0x428#64 = (rb0.sp - 7392#64) + 0x418#64 by bv_omega,
          show ((rb0.sp - 7392#64) - 0x10#64) + 0x430#64 = (rb0.sp - 7392#64) + 0x420#64 by bv_omega,
          show ((rb0.sp - 7392#64) - 0x10#64) + 0x438#64 = (rb0.sp - 7392#64) + 0x428#64 by bv_omega,
          show ((rb0.sp - 7392#64) - 0x10#64) + 0x459#64 = (rb0.sp - 7392#64) + 0x449#64 by bv_omega,
          show ((rb0.sp - 7392#64) - 0x10#64) + 0x45a#64 = (rb0.sp - 7392#64) + 0x44a#64 by bv_omega]
      sep_frame; exact Entails.rfl) ?_
  rw [hsh]; dsimp only [SessionRecordRawOwn, OptSessionStructureOwn]; sym_open_inv as ⟨_⟩
  rw [show ((rb0.sp - 7392#64) + 0x118#64) + 0x18#64 = (rb0.sp - 7392#64) + 0x130#64 by bv_omega]
  refine reaches_apply_sub (sessionStructure_peek_cap (block := m.Block) ((rb0.sp - 7392#64) + 0x130#64) newSd)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨ssCap, ssRest, hss63⟩; sym_steps to 0x17f4; sym_branch heq1
  · exact False.elim (ss_cap_ne_neg1 hss63 (beq_iff_eq.mp heq1))
  · have hss_back : ptsToU64 ((rb0.sp - 7392#64) + 0x130#64) .full (BitVec.ofNat 64 ssCap) ∗ ssRest ∗
        (ptsToU64 ((rb0.sp - 7392#64) + 0x130#64) .full (BitVec.ofNat 64 ssCap) ∗ ssRest -∗
          SessionStructureOwn m.Block ((rb0.sp - 7392#64) + 0x130#64) .full newSd) ⊢
        SessionStructureOwn m.Block ((rb0.sp - 7392#64) + 0x130#64) .full newSd := by
      rw [← sepConj_assoc]; exact sepImp_mp_swap _ _
    refine reaches_apply_sub hss_back (by sep_frame; exact Entails.rfl) ?_
    sym_steps to 0x1800
    sym_call (env.hdropSs ((rb0.sp - 7392#64) + 0x130#64) newSd pa sa)
    have hcsS := ‹CalleeSavedPreserved _ _›
    dsimp only [RustVecVecU8Own]; simp only [↓reduceIte, List.length_nil, Nat.mul_zero, Nat.sub_zero,
      LibsignalBinary.Proofs.Protocol.DefsLayout.RustVecU8SliceOwn, emp_sepConj, BitVec.add_zero]
    sym_open_inv as ⟨pCap, pBuf, _, _, hp63, _, hpNe, _, _⟩
    have hp16 : (ptsToU64 (((rb0.sp - 7392#64) + 0x118#64) + 8#64) .full pBuf ∗
        ptsToU64 (((rb0.sp - 7392#64) + 0x118#64) + 16#64) .full 0#64) =
        ptsTo ((rb0.sp - 7392#64) + 0x120#64) .full (leBytes64 pBuf ++ leBytes64 0#64) := by
      simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
        ptsToU64_pair_eq ((rb0.sp - 7392#64) + 0x120#64) pBuf 0#64
    sep_rw [Entails.of_eq hp16]
    have hfin34c : ∀ (rE : MachineRegs) (c0 p0 l0 : BitVec 64),
        rE.sp = rb0.sp - 7392#64 → rE.x19 = sretPtr → rE.x26 = resultOkNeg2Word → SimdCsEq rb0 rE →
        Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x34c#64)
          (ctx ∗ regsOwn rE ∗ StackBelow (rb0.sp - 7392#64) rem ∗ ptsToUninit sretPtr 48 ∗
            ptsToUninit (rb0.sp - 7392#64) 0x80 ∗
            Bug02InitiateLocals pl (rb0.sp - 7392#64) remotePtr localPtr sessPtr idPtr bundlePtr ∗
            ptsToU64 ((rb0.sp - 7392#64) + 0x118#64) .full c0 ∗
            ptsToU64 (((rb0.sp - 7392#64) + 0x118#64) + 8#64) .full p0 ∗
            ptsToU64 (((rb0.sp - 7392#64) + 0x118#64) + 16#64) .full l0 ∗
            ptsToUninit ((rb0.sp - 7392#64) + 0x130#64) 344 ∗
            ptsToUninit ((rb0.sp - 7392#64) + 0x288#64) 0x340 ∗
            Bug02WakerSlots pl (rb0.sp - 7392#64) ∗ ptsToUninit ((rb0.sp - 7392#64) + 0x5e0#64) 0x16a0 ∗
            SavedRegs96 ((rb0.sp - 7392#64) + 0x1c80#64) rb0 ∗ m.Heap pa sa ∗ Frame)
          (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb0.sp (rem + 7392) ∗ Out) :=
      fun rE c0 p0 l0 hspE h19E h26E hsimdE => by
        refine reaches_forget_vecHdr24 ((rb0.sp - 7392#64) + 0x118#64) c0 p0 l0
          (by sep_frame; exact Entails.rfl) ?_
        have hm118 := uninit_seg ((rb0.sp - 7392#64) + 0x118#64) [24, 344, 0x340] (N := 0x4b0)
        refine Reaches.mono_pre
          (by rw [hm118]; dsimp only [UninitSegments]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
          (bug02_initiate_epilogue_34c (rb := rE) (remotePtr := remotePtr) (localPtr := localPtr)
            (sessPtr := sessPtr) (idPtr := idPtr) (bundlePtr := bundlePtr) (Frame := m.Heap pa sa ∗ Frame)
            env.hcode hsp0 hf_le hsret_al hsret_48 hspE h19E hsimdE ?_)
        rw [h26E]
        have hunit : ptsToU64 sretPtr .full resultOkNeg2Word ∗
            ptsTo (sretPtr + 8#64) .full (leBytes64 rE.x27 ++ leBytes64 rE.x25 ++ leBytes64 rE.x28 ++
              leBytes64 rE.x24 ++ leBytes64 rE.x21) ⊢
            PollReadyUnitResultOwn m.Block sretPtr true := by
          dsimp only [PollReadyUnitResultOwn]; simp only [↓reduceIte]
          refine Entails.trans ?_ (sepExists_intro _ (leBytes64 rE.x27 ++ leBytes64 rE.x25 ++
            leBytes64 rE.x28 ++ leBytes64 rE.x24 ++ leBytes64 rE.x21))
          rw [pure_eq_emp ⟨hsret_48, by simp⟩, emp_sepConj]; exact Entails.rfl
        exact Entails.trans (sepConj_mono_left _ hunit) hwand
    have hsimdS : SimdCsEq rb0 _ := simdCsEq_of_cs (simdCsEq_of_cs hsimd hcsKpk) hcsS
    sym_steps to 0x1868; sym_branch hc0
    · have hp0 : pCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mp hc0)
      subst hp0; simp only [↓reduceIte, emp_sepConj]; sym_steps to 0x34c; sym_bind_regs rE
      sep_rw [Entails.of_eq hp16.symm]
      exact Reaches.mono_pre (by sep_perm) (hfin34c rE 0#64 pBuf 0#64 rfl rfl rfl (simdCsEq_upd hsimdS rfl))
    · have hp_ne : pCap ≠ 0 := fun h0 => by subst h0; simp at hc0
      simp only [hp_ne, ↓reduceIte]; have _ := hpNe
      sym_steps to 0x187c; sym_bind_regs rPreF
      rw [regs_eq_of_fields rPreF { rPreF with x1 := BitVec.ofNat 64 (24 * pCap) } (h1 := mul24_bv_eq pCap)]
      (apply reaches_clean_ctx ctx; (case h => infer_instance))
      sym_call (bug02_dealloc_ok env pBuf (24 * pCap) pa sa)
      have hcsF := ‹CalleeSavedPreserved _ _›
      (apply reaches_clean_ctx ctx; (case h => infer_instance))
      sym_steps to 0x34c; sym_bind_regs rE; sep_rw [Entails.of_eq hp16.symm]
      exact Reaches.mono_pre (by sep_perm)
        (hfin34c rE (BitVec.ofNat 64 pCap) pBuf 0#64 rfl rfl rfl
          (simdCsEq_upd (simdCsEq_of_cs (simdCsEq_upd hsimdS rfl) hcsF) rfl))

set_option maxHeartbeats 500000 in
private theorem bug02_promote_store_16f8_to_ret {Frame Out : SepProp} {rb0 r13 : MachineRegs}
    {rem pa9 sa9 : Nat} {dqR : Dfrac} {rName : List (BitVec 8)} {rDev : BitVec 8}
    {chSess : DirChanges}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair)
    (bundle : PreKeyBundleData) (selfS : Bool) (newSd : ProtoSessionData) (serBs : List (BitVec 8))
    (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7392 ≤ rb0.sp.toNat)
    (hrem : 128 + m.mallocStackNeed + m.freeStackNeed + pops.callStack + sops.pollStack ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hkpk_len : bundle.kyberPreKeyPublicRaw.length = 1568) (hrn_len : rName.length ≤ 8180)
    (hsess_cap : chSess.length ≤ 64)
    (hprom_nil : pops.promotePrev [] none = [])
    (hsess_ser : sops.sessSerBounded [] (some newSd))
    (hsess_enc : sops.sessEnc [] (some newSd) = some serBs)
    (hpa9 : 132608 + pops.callPhys + sops.sessPollPhys ≤ pa9)
    (hsa9 : 32 + pops.callSlots + sops.sessPollSlots ≤ sa9)
    (hsp : r13.sp = rb0.sp - 7392#64) (hx19 : r13.x19 = sretPtr)
    (hx20 : r13.x20 = (rb0.sp - 7392#64) + 0x450#64)
    (hx29 : r13.x29 = (rb0.sp - 7392#64) + 0x1c80#64) (hsimd : SimdCsEq rb0 r13)
    (hok_out : ∀ pa' sa',
      pa9 - (132608 + pops.callPhys + sops.sessPollPhys) ≤ pa' →
      sa9 - (32 + pops.callSlots + sops.sessPollSlots) ≤ sa' →
      PollReadyUnitResultOwn m.Block sretPtr true ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full
          (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗
        m.Heap pa' sa' ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 7392#64
    Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x16f8#64)
      (ctx ∗ regsOwn r13 ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x80 ∗
        Bug02InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        SessionRecordRawOwn m.Block (spF + 0x118#64) .full [] none ∗
        Bug02Params44a m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        SessionStructureOwn m.Block (spF + 0x450#64) .full newSd ∗
        ptsToUninit (spF + 0x5a8#64) 1 ∗ ptsToU8 (spF + 0x5a9#64) .full 1#8 ∗
        ptsToUninit (spF + 0x5aa#64) 6 ∗ ptsToUninit (spF + 0x5b0#64) 24 ∗
        Bug02WakerSlots pl spF ∗ ptsToUninit (spF + 0x5e0#64) 0x16a0 ∗
        SavedRegs96 (spF + 0x1c80#64) rb0 ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗ m.Heap pa9 sa9 ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp (rem + 7392) ∗ Out) := by
  have hcode := env.hcode; have hv_m := env.hpl.no_veneers bug02InitiateAtom.id 0x170c
  have hv_p := env.hpl.no_veneers bug02InitiateAtom.id 0x1720
  have hv_d := env.hpl.no_veneers bug02InitiateAtom.id 0x17c8
  have ⟨hspF_al, h118_ne, h118_al, _, _, h15f0_al, h15f0_344, h15f0_48, _, _⟩ :=
    bug02_frame_bounds hsp0 hf_le
  have h5e0 : ptsToUninit ((rb0.sp - 7392#64) + 0x5e0#64) 0x16a0 =
      (ptsToUninit ((rb0.sp - 7392#64) + 0x5e0#64) 0x1010 ∗
        ptsToUninit ((rb0.sp - 7392#64) + 0x15f0#64) 344 ∗
        ptsToUninit ((rb0.sp - 7392#64) + 0x1748#64) 0x538) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
      uninit_seg ((rb0.sp - 7392#64) + 0x5e0#64) [0x1010, 344, 0x538]
  have h15f0_sp : ptsToUninit ((rb0.sp - 7392#64) + 0x15f0#64) 344 =
      (ptsToUninit ((rb0.sp - 7392#64) + 0x15f0#64) 48 ∗
        ptsToUninit ((rb0.sp - 7392#64) + 0x1620#64) 296) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
      uninit_seg ((rb0.sp - 7392#64) + 0x15f0#64) [48, 296]
  have h5b0 : ptsToUninit ((rb0.sp - 7392#64) + 0x5b0#64) 24 =
      (ptsToUninit ((rb0.sp - 7392#64) + 0x5b0#64) 8 ∗
        ptsToUninit ((rb0.sp - 7392#64) + 0x5b8#64) 8 ∗
        ptsToUninit ((rb0.sp - 7392#64) + 0x5c0#64) 8) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
      uninit_seg ((rb0.sp - 7392#64) + 0x5b0#64) [8, 8, 8]
  have _ := hcode; have _ := hv_m; have _ := hv_p; have _ := hv_d
  have _ := h118_ne; have _ := h118_al; have _ := env.archiveCurrBounded_none
  dsimp only
  refine reaches_apply_sub (reloc_sessionStructure m.Block .full newSd ((rb0.sp - 7392#64) + 0x450#64)
    ((rb0.sp - 7392#64) + 0x15f0#64) h15f0_344) (by sep_rw [Entails.of_eq h5e0]; sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨bs344, hl344⟩
  rw [regs_eq_of_fields r13 { r13 with
      sp := rb0.sp - 7392#64, x19 := sretPtr, x20 := (rb0.sp - 7392#64) + 0x450#64,
      x29 := (rb0.sp - 7392#64) + 0x1c80#64 } (h19 := hx19) (h20 := hx20) (h29 := hx29) (hsp := hsp)]
  sym_steps to 0x170c; sym_call (bug02_memcpy_uninit_ok env .full bs344)
  have hcsM := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨_⟩
  refine reaches_apply_sub (sepImp_mp_swap (ptsTo ((rb0.sp - 7392#64) + 0x15f0#64) .full bs344)
      (SessionStructureOwn m.Block ((rb0.sp - 7392#64) + 0x15f0#64) .full newSd))
    (by sep_frame; exact Entails.rfl)
    (reaches_forget_ptsTo_len ((rb0.sp - 7392#64) + 0x450#64) 344 hl344 (by sep_frame; exact Entails.rfl) ?_)
  sym_steps to 0x1720; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  have hpa_p : pops.callPhys ≤ pa9 := by omega
  have hsa_p : pops.callSlots ≤ sa9 := by omega
  have _ := hpa_p; have _ := hsa_p
  sym_call (env.session_record_promote_state_ok ((rb0.sp - 7392#64) + 0x118#64)
    ((rb0.sp - 7392#64) + 0x15f0#64) [] none newSd pa9 sa9)
  have hcsP := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨pa10, sa10, hpa10, hsa10⟩
  rw [hprom_nil]
  sep_rw [Entails.of_eq h15f0_sp]
  refine reaches_merge_uninit ((rb0.sp - 7392#64) + 0x1620#64) 296 0x538 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  have hm32p : mallocPhysCost 32 = 132608 := by decide
  have hm32s : mallocSlotsCost 32 = 32 := by decide
  have hpa32 : mallocPhysCost 32 ≤ pa10 := by omega
  have hsa32 : mallocSlotsCost 32 ≤ sa10 := by omega
  refine Reaches.mono_pre (P' := ctx ∗ _) (by sep_perm) ?_
  refine reaches_pers_extract (bug02_vt_store_session env) ?_; sym_open_inv
  refine reaches_apply_sub (cliAddressOwn_as_ref m.Block remotePtr dqR rName rDev)
    (by sep_frame; exact Entails.rfl) ?_
  sep_rw [Entails.of_eq h5b0]; dsimp only [Bug02InitiateLocals]
  have hd0 : ptsTo ((rb0.sp - 7392#64) + 0xd0#64) .full (leBytes64 remotePtr ++ leBytes64 localPtr) =
      (ptsToU64 ((rb0.sp - 7392#64) + 0xd0#64) .full remotePtr ∗
        ptsToU64 ((rb0.sp - 7392#64) + 0xd8#64) .full localPtr) := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
      (ptsToU64_pair_eq ((rb0.sp - 7392#64) + 0xd0#64) remotePtr localPtr).symm
  sep_rw [Entails.of_eq hd0]
  sym_steps to 0x1734; sym_step; sym_bind_regs rCall1
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  refine reaches_blr_call (rb := rCall1) (cap := rem) (nextPc := pl.atomAddr bug02InitiateAtom.id + 0x1738#64)
    (env.hs.store_session_ok sessPtr remotePtr ((rb0.sp - 7392#64) + 0x118#64) pa10 sa10) hspF_al rfl
    (by dsimp [storeSessionSpec, boxed32Ptr3TraitSpec]; omega)
    (by dsimp only [storeSessionSpec, boxed32Ptr3TraitSpec]
        rw [show rCall1.sp = rb0.sp - 7392#64 from rfl, pure_eq_emp ⟨rfl, rfl, rfl, hpa32, hsa32⟩, emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun r1 hcs1 => ?_
  rw [show rCall1.sp = rb0.sp - 7392#64 from rfl]
  dsimp only [storeSessionSpec, boxed32Ptr3TraitSpec]; sym_open_inv as ⟨hvt1⟩
  refine reaches_pers_extract env.hs.vt_store_session ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  rw [regs_eq_of_fields r1 { r1 with
      sp := rb0.sp - 7392#64, x1 := pl.atomAddr storeSessionFutVtAtom.id,
      x19 := sretPtr, x29 := (rb0.sp - 7392#64) + 0x1c80#64 }
    (h1 := hvt1) (h19 := hcs1.x19_eq) (h29 := hcs1.x29_eq) (hsp := hcs1.sp_eq)]
  sym_steps to 0x1750; sym_step; sym_bind_regs rCall2
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  refine reaches_blr_call (rb := rCall2) (cap := rem) (nextPc := pl.atomAddr bug02InitiateAtom.id + 0x1754#64)
    (env.hs.poll_store_session_ok ((rb0.sp - 7392#64) + 0x15f0#64) r1.x0 sessPtr remotePtr
      ((rb0.sp - 7392#64) + 0x118#64) dqR .full chSess rName rDev [] (some newSd)
      (pa10 - mallocPhysCost 32) (sa10 - mallocSlotsCost 32))
    hspF_al rfl (by dsimp [storeSessionPollSpec]; omega)
    (by dsimp only [storeSessionPollSpec]
        rw [show rCall2.sp = rb0.sp - 7392#64 from rfl,
          pure_eq_emp ⟨rfl, rfl, h15f0_al, h15f0_48, hrn_len, hsess_cap, hsess_ser, by omega, by omega⟩,
          emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun r2 hcs2 => ?_
  rw [show rCall2.sp = rb0.sp - 7392#64 from rfl]
  dsimp only [storeSessionPollSpec]; rw [hsess_enc]; dsimp only; sym_open_inv as ⟨pa11, sa11, hpa11, hsa11⟩
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sep_rw [Entails.of_eq hd0.symm]
  refine reaches_apply_sub (sepImp_mp_swap (CliAddressRef m.Block remotePtr dqR rName rDev)
      (CliAddressOwn m.Block remotePtr dqR rName rDev)) (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre (P' := ctx ∗ _) (by sep_perm) ?_
  refine reaches_pers_extract env.hs.vt_store_session ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  dsimp only [PollReadyUnitResultOwn]; simp only [↓reduceIte]; sym_open_inv as ⟨tail40, _, hl40⟩
  sep_rw [Entails.of_eq (split_ptsTo_15f0_plus_8 (rb0.sp - 7392#64) hl40)]
  rw [regs_eq_of_fields r2 { r2 with
      sp := rb0.sp - 7392#64, x19 := sretPtr, x29 := (rb0.sp - 7392#64) + 0x1c80#64 }
    (h19 := hcs2.x19_eq) (h29 := hcs2.x29_eq) (hsp := hcs2.sp_eq)]
  dsimp only [resultOkNeg2Word, ptsToU64]; sym_steps to 0x17ac; sym_bind_regs rD0
  refine bug02_opt_drop_17ac (rb := rD0) (rem := rem) env.hcode env.hs.fut_drop_noop_ok hspF_al rfl
    (by rw [show rD0.sp = rb0.sp - 7392#64 from rfl]; sep_frame; exact Entails.rfl) fun rD1 hcsD1 => ?_
  rw [show rD0.sp = rb0.sp - 7392#64 from rfl]
  rw [regs_eq_of_fields rD1 { rD1 with
      sp := rb0.sp - 7392#64, x19 := sretPtr, x22 := pl.atomAddr storeSessionFutVtAtom.id,
      x23 := r1.x0, x26 := 0xfffffffffffffffe#64, x29 := (rb0.sp - 7392#64) + 0x1c80#64 }
    (h19 := hcsD1.x19_eq) (h22 := hcsD1.x22_eq) (h23 := hcsD1.x23_eq)
    (h26 := hcsD1.x26_eq) (h29 := hcsD1.x29_eq) (hsp := hcsD1.sp_eq)]
  refine reaches_forget_boxed32Ptr3 r1.x0 sessPtr remotePtr ((rb0.sp - 7392#64) + 0x118#64) 1#8
    (by sep_frame; exact Entails.rfl) fun hne_fut => ?_
  have _ := hne_fut; sym_steps to 0x17c8
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (bug02_dealloc_ok env r1.x0 32 pa11 sa11)
  have hcsF := ‹CalleeSavedPreserved _ _›
  (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x17d4; sym_bind_regs rOk
  refine reaches_reset_5b0_2x8 (rb0.sp - 7392#64) (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl)
    (reaches_reset_5e0_poll48 (rb0.sp - 7392#64) hl40
      (by dsimp only [resultOkNeg2Word, ptsToU64]; sep_frame; exact Entails.rfl) ?_)
  have hsimd2 : SimdCsEq rb0 r2 :=
    simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs hsimd hcsM) hcsP) hcs1) hcs2
  exact Reaches.mono_pre (by dsimp only [Bug02InitiateLocals, ptsToU8]; sep_perm)
    (bug02_ok_17d4_to_ret (rb0 := rb0) (rb := rOk) (rem := rem) (pa := pa11) (sa := sa11)
      (Frame := CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full
          (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗ Frame)
      sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr
      ourIk ourIdSk baseKp bundle selfS newSd env hsp0 hf_le (by omega) hsret_al hsret_48 hkpk_len
      rfl rfl (simdCsEq_of_cs (simdCsEq_of_cs hsimd2 hcsD1) hcsF)
      (Entails.trans (by sep_perm) (hok_out pa11 sa11 (by omega) (by omega))))

/-! ## 6. Public Stage 4 (`+0x12e4` -> Return) & Top-Level `bug02_handshake_initiate_ok` -/

set_option maxHeartbeats 500000 in
/-- Steps `Bug02`'s mutated `initiate` from `+0x12e4` through `SessionState` construction (omitting
both `set_unacknowledged_*` calls), `get_local_registration_id`, `save_identity`, `promote_state`,
`store_session`, and success epilogue return. -/
theorem bug02_initiate_12e4_to_ret {Frame Out : SepProp} {rb0 r9 : MachineRegs} {rem pa6 sa6 : Nat}
    {dqR dqB dqIdOwn dqFs : Dfrac} {entries : FsPath → Option FsEntry}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {chIdOwn chIdPeers chSess : DirChanges}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr ctPtr ctLen : BitVec 64)
    (ctBs sendRk pqState : List (BitVec 8)) (ourIk : IdentityKey) (ourIdSk : PrivateKey)
    (baseKp sendKp : KeyPair) (bundle : PreKeyBundleData) (selfS : Bool) (ck sendCk : ChainKey)
    (localRegId : BitVec 32) (serBs : List (BitVec 8))
    (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7392 ≤ rb0.sp.toNat)
    (hrem : 128 + m.mallocStackNeed + m.freeStackNeed + pops.callStack + sops.pollStack ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hid_80 : idPtr.toNat + 80 ≤ 2 ^ 64) (hrn_len : rName.length ≤ 8180)
    (hkpk_len : bundle.kyberPreKeyPublicRaw.length = 1568) (hsrk32 : sendRk.length = 32)
    (hv_reg : DirValidRead entries [] chIdOwn regIdFileBytes)
    (hv_peers : DirValidRead entries identitiesDirBytes chIdPeers rName)
    (hpeers_cap : chIdPeers.length ≤ 64) (hsess_cap : chSess.length ≤ 64)
    (hpeer : evalPeerIdentity entries chIdPeers rName = some none)
    (hreg : evalGetLocalRegId entries chIdOwn = some localRegId)
    (hprom_nil : pops.promotePrev [] none = [])
    (hsess_ser : sops.sessSerBounded []
      (some (bug02BuildSessionState ourIk bundle baseKp.publicKey sendKp sendRk ck sendCk pqState ctBs localRegId)))
    (hsess_enc : sops.sessEnc []
      (some (bug02BuildSessionState ourIk bundle baseKp.publicKey sendKp sendRk ck sendCk pqState ctBs localRegId)) =
      some serBs)
    (hpa6 : 397440 + 4 * pops.callPhys + 2 * sops.pollPhys + sops.sessPollPhys ≤ pa6)
    (hsa6 : 96 + 4 * pops.callSlots + 2 * sops.pollSlots + sops.sessPollSlots ≤ sa6)
    (hsp : r9.sp = rb0.sp - 7392#64) (hx19 : r9.x19 = sretPtr)
    (hx20 : r9.x20 = (rb0.sp - 7392#64) + 0x338#64)
    (hx21 : r9.x21 = (rb0.sp - 7392#64) + 0x378#64)
    (hx24 : r9.x24 = (rb0.sp - 7392#64) + 0x1c30#64)
    (hx29 : r9.x29 = (rb0.sp - 7392#64) + 0x1c80#64) (hsimd : SimdCsEq rb0 r9)
    (hok_out : ∀ pa' sa',
      pa6 - (397440 + 4 * pops.callPhys + 2 * sops.pollPhys + sops.sessPollPhys) ≤ pa' →
      sa6 - (96 + 4 * pops.callSlots + 2 * sops.pollSlots + sops.sessPollSlots) ≤ sa' →
      PollReadyUnitResultOwn m.Block sretPtr true ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        DirOwn m.Block idPtr 1#64 0 dqIdOwn chIdOwn ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full
          (dirUpsert chIdPeers rName bundle.identityKey.publicKey.serialize) ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full
          (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗
        PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ fdCredit 1 ∗ fsEntries dqFs entries ∗
        m.Heap pa' sa' ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 7392#64
    Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x12e4#64)
      (ctx ∗ regsOwn r9 ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x60 ∗
        ptsToU64 (spF + 0x60#64) .full ctPtr ∗ ptsToU64 (spF + 0x68#64) .full ctLen ∗
        ptsToU64 (spF + 0x70#64) .full (spF + 0x3f8#64) ∗
        ptsToU64 (spF + 0x78#64) .full (spF + 0x3b8#64) ∗
        BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗
        Bug02InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        SessionRecordRawOwn m.Block (spF + 0x118#64) .full [] none ∗
        Bug02Params758 m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        Bug02WakerSlots pl spF ∗ ptsToUninit (spF + 0x5e0#64) 0x2e0 ∗
        ChainKeyAt (spF + 0x8c0#64) .full ck ∗ ptsToUninit (spF + 0x8e4#64) 0x2c ∗
        ChainKeyAt (spF + 0x910#64) .full sendCk ∗ ptsToUninit (spF + 0x934#64) 0x7c ∗
        KeyPairAt (spF + 0x9b0#64) .full sendKp ∗ ptsToUninit (spF + 0x9f0#64) 0x5e0 ∗
        ptsToU64 (spF + 0xfd0#64) .full 0#64 ∗ RustVecU8Own m.Block (spF + 0xfd8#64) .full pqState ∗
        ptsToUninit (spF + 0xff0#64) 0xc40 ∗ ptsTo (spF + 0x1c30#64) .full sendRk ∗
        ptsToUninit (spF + 0x1c50#64) 0x30 ∗ SavedRegs96 (spF + 0x1c80#64) rb0 ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        DirOwn m.Block idPtr 1#64 0 dqIdOwn chIdOwn ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ fdCredit 1 ∗ fsEntries dqFs entries ∗
        m.Heap pa6 sa6 ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp (rem + 7392) ∗ Out) := by
  intro spF
  dsimp only [spF]
  refine reaches_apply_sub (params758_build_keys_lens m (rb0.sp - 7392#64) kpkClonePtr ourIk ourIdSk baseKp bundle selfS)
    (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre (by sep_perm)
    (bug02_build_state_12e4_to_1360 (rb0 := rb0) (r9 := r9) (rem := rem) (pa6 := pa6) (sa6 := sa6)
      sretPtr ctPtr ctLen ctBs sendRk pqState ourIk baseKp.publicKey sendKp bundle ck sendCk
      env hsp0 hf_le (by omega) hsrk32 (by omega) (by omega) hsp hx19 hx20 hx21 hx24 hx29 hsimd
      fun pa7 sa7 r10 hpa7 hsa7 hsp10 h19_10 h22_10 h29_10 hsimd10 => ?_)
  refine reaches_apply_sub (sepImp_mp_swap
      (IdentityKeyAt ((rb0.sp - 7392#64) + 0x338#64) .full ourIk ∗
        PublicKeyAt ((rb0.sp - 7392#64) + 0x378#64) .full baseKp.publicKey ∗
        IdentityKeyAt ((rb0.sp - 7392#64) + 0x3b8#64) .full bundle.identityKey ∗
        PublicKeyAt ((rb0.sp - 7392#64) + 0x3f8#64) .full bundle.signedPreKeyPublic)
      (Bug02Params758 m (rb0.sp - 7392#64) kpkClonePtr ourIk ourIdSk baseKp bundle selfS))
    (by sep_frame; exact Entails.rfl) ?_
  sep_rw [Entails.of_eq (bug02Params758_to_44a m (rb0.sp - 7392#64) kpkClonePtr ourIk ourIdSk baseKp bundle selfS)]
  refine Reaches.mono_pre (by sep_perm)
    (bug02_reloc_1360_to_1474 (rb0 := rb0) (r10 := r10) (rem := rem) sretPtr
      (bug02Sd3 ourIk bundle baseKp.publicKey sendKp sendRk ck sendCk pqState ctBs)
      env hsp0 hf_le (Nat.zero_le rem) hsp10 h19_10 h22_10 h29_10 hsimd10
      fun rM hspM h19M h20M h29M hsimdM => ?_)
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  refine reaches_mono_pre'
    (bug02_get_local_reg_1474_to_15f8 (dqIdOwn := dqIdOwn) (dqFs := dqFs)
      (Keep := SessionStructureOwn m.Block ((rb0.sp - 7392#64) + 0x450#64) .full
          (bug02Sd3 ourIk bundle baseKp.publicKey sendKp sendRk ck sendCk pqState ctBs) ∗
        ptsToUninit ((rb0.sp - 7392#64) + 0x5a8#64) 1 ∗
        ptsToU8 ((rb0.sp - 7392#64) + 0x5a9#64) .full 1#8 ∗
        ptsToUninit ((rb0.sp - 7392#64) + 0x5aa#64) 6 ∗
        Bug02Params44a m (rb0.sp - 7392#64) kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        ptsToUninit (rb0.sp - 7392#64) 0x80 ∗ ptsToUninit sretPtr 48 ∗
        SessionRecordRawOwn m.Block ((rb0.sp - 7392#64) + 0x118#64) .full [] none ∗
        SavedRegs96 ((rb0.sp - 7392#64) + 0x1c80#64) rb0 ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ Frame)
      (rb0 := rb0) (rM := rM) (rem := rem) (pa7 := pa7) (sa7 := sa7)
      sretPtr remotePtr localPtr sessPtr idPtr bundlePtr localRegId
      env hsp0 hf_le (by omega) hv_reg hreg (by omega) (by omega) hspM h19M h20M h29M hsimdM
      fun pa8 sa8 r12 hpa8 hsa8 hsp12 h19_12 h20_12 h27_12 h29_12 hsimd12 => ?_)
    (by sep_perm)
  refine reaches_mono_pre'
    (bug02_save_id_15f8_to_16f8 (dqR := dqR) (dqB := dqB) (dqFs := dqFs) (rDev := rDev)
      (Keep := ptsToUninit ((rb0.sp - 7392#64) + 0x5a8#64) 1 ∗
        ptsToUninit ((rb0.sp - 7392#64) + 0x5aa#64) 6 ∗
        Bug02Params44a m (rb0.sp - 7392#64) kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        ptsToUninit (rb0.sp - 7392#64) 0x80 ∗ ptsToUninit sretPtr 48 ∗
        SessionRecordRawOwn m.Block ((rb0.sp - 7392#64) + 0x118#64) .full [] none ∗
        SavedRegs96 ((rb0.sp - 7392#64) + 0x1c80#64) rb0 ∗
        DirOwn m.Block idPtr 1#64 0 dqIdOwn chIdOwn ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗ Frame)
      (rb0 := rb0) (r12 := r12) (rem := rem) (pa8 := pa8) (sa8 := sa8)
      sretPtr remotePtr localPtr sessPtr idPtr bundlePtr ctBs sendRk pqState ourIk baseKp.publicKey
      sendKp bundle ck sendCk localRegId env hsp0 hf_le (by omega) hid_80 hrn_len hpeers_cap
      hv_peers hpeer (by omega) (by omega) hsp12 h19_12 h20_12 h27_12 h29_12 hsimd12
      fun pa9 sa9 r13 hpa9 hsa9 hsp13 h19_13 h20_13 h29_13 hsimd13 => ?_)
    (by sep_perm)
  exact Reaches.mono_pre (by sep_perm)
    (bug02_promote_store_16f8_to_ret (dqR := dqR) (rDev := rDev)
      (rb0 := rb0) (r13 := r13) (rem := rem) (pa9 := pa9) (sa9 := sa9)
      (Frame := DirOwn m.Block idPtr 1#64 0 dqIdOwn chIdOwn ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full
          (dirUpsert chIdPeers rName bundle.identityKey.publicKey.serialize) ∗
        PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ fdCredit 1 ∗ fsEntries dqFs entries ∗ Frame)
      sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr ourIk ourIdSk baseKp bundle selfS
      (bug02BuildSessionState ourIk bundle baseKp.publicKey sendKp sendRk ck sendCk pqState ctBs localRegId)
      serBs env hsp0 hf_le hrem hsret_al hsret_48 hkpk_len hrn_len hsess_cap hprom_nil hsess_ser hsess_enc
      (by omega) (by omega) hsp13 h19_13 h20_13 h29_13 hsimd13
      fun pa' sa' hpa' hsa' => Entails.trans (by sep_perm) (hok_out pa' sa' (by omega) (by omega)))

end Private

private theorem bug02InitEval_isPanic_false (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (entries : FsPath → Option FsEntry) (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8) (chIdOwn chIdPeers chSess : DirChanges)
    (bundle : PreKeyBundleData) (tape : List (BitVec 8)) :
    (bug02InitEval pops sops entries rName rDev lName lDev chIdOwn chIdPeers chSess bundle tape).isPanic =
      false := by
  dsimp only [bug02InitEval]
  repeat' split
  all_goals rfl

private theorem mk_ok_out {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (hops : CliHrmModelOps) (abortEnv : SepProp) (rb0 : MachineRegs)
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr : BitVec 64)
    (dqR dqL dqB dqFs dqTape dqSp : Dfrac) (entries : FsPath → Option FsEntry)
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges) (bundle : PreKeyBundleData) (tape : List (BitVec 8))
    (physAvail slotsAvail pa' sa' : Nat)
    (chIdOwn' chIdPeers' chSess' : DirChanges) (np' : BitVec 64) (tp' : List (BitVec 8))
    (heval_ok : hops.initEval entries rName rDev lName lDev chIdOwn chIdPeers chSess bundle tape =
      .ok (chIdOwn', chIdPeers', chSess'))
    (hpa : physAvail - hops.initPhys ≤ pa') (hsa : slotsAvail - hops.initSlots ≤ sa') :
    PollReadyUnitResultOwn m.Block sretPtr true ∗ ptsToU32 rb0.sp dqSp 0#32 ∗
      CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
      DirOwn m.Block idPtr 1#64 0 .full chIdOwn' ∗
      DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers' ∗
      DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess' ∗
      PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ CoinsState pl dqTape np' tp' ∗
      fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa' sa' ⊢
    (handshakeInitiateSpec m hops abortEnv sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr
      dqR dqL dqB dqFs dqTape dqSp entries rName rDev lName lDev chIdOwn chIdPeers chSess
      bundle tape physAvail slotsAvail).post rb0 rb0 := by
  dsimp only [handshakeInitiateSpec]; rw [heval_ok]; dsimp only
  refine Entails.trans ?_ (sepExists_intro _ pa'); refine Entails.trans ?_ (sepExists_intro _ sa')
  refine Entails.trans ?_ (sepExists_intro _ np'); refine Entails.trans ?_ (sepExists_intro _ tp')
  rw [pure_eq_emp ⟨hpa, hsa⟩, emp_sepConj]; exact Entails.rfl

private theorem reaches_pull_pre_pure {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C : SepProp} {P : Prop} {Rest : SepProp} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ Rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ (⌜P⌝ ∗ Rest)) post := by
  refine Reaches.mono_pre (by sep_perm : A ∗ B ∗ C ∗ (⌜P⌝ ∗ Rest) ⊢ ⌜P⌝ ∗ (A ∗ B ∗ C ∗ Rest)) ?_
  exact Reaches.pure_left hk

set_option maxHeartbeats 500000 in
/-- End-to-end AAPCS64 contract for `Bug02`'s mutated `libsignal_cli_handshake::initiate`
(`bug02InitiateAtom`) satisfying `handshakeInitiateSpec` at `bug02InitDom` / `bug02InitEval`,
with zero `set_unacknowledged_*` callees and zero `CliHrmLoadedCtx` dependency. -/
theorem bug02_handshake_initiate_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {abortPre : SepProp}
    (m : MallocngIface onExit pl)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (hops : CliHrmModelOps) (abortEnv : SepProp)
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr : BitVec 64)
    (dqR dqL dqB dqFs dqTape dqSp : Dfrac) (entries : FsPath → Option FsEntry)
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges) (bundle : PreKeyBundleData) (tape : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (env : Bug02InitiateEnv onExit pl ctx m CryptoVerification.SignalSession.realCrypto.F
      CryptoVerification.SignalSession.realPqxdhPrims.K pops sops abortPre)
    (hprom_nil : pops.promotePrev [] none = [])
    (hdom : hops.initDom = bug02InitDom pops sops := by rfl)
    (heval : hops.initEval = bug02InitEval pops sops := by rfl)
    (hphys : handshakeInitPhys pops sops ≤ hops.initPhys := by omega)
    (hslots : handshakeInitSlots pops sops ≤ hops.initSlots := by omega)
    (hstack : handshakeInitStack m.mallocStackNeed m.freeStackNeed pops sops ≤ hops.hrmStack := by omega) :
    AbiCallOk onExit (pl.atomAddr bug02InitiateAtom.id) ctx
      (handshakeInitiateSpec m hops abortEnv sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr
        dqR dqL dqB dqFs dqTape dqSp entries rName rDev lName lDev chIdOwn chIdPeers chSess
        bundle tape physAvail slotsAvail) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  have hstack_cap : 12000 + m.mallocStackNeed + m.freeStackNeed + pops.callStack + sops.pollStack ≤ hops.hrmStack := by
    simpa only [handshakeInitStack] using hstack
  let rem : Nat := hops.hrmStack - 7392
  have hcap_eq : hops.hrmStack = rem + 7392 := by dsimp only [rem]; omega
  let Out : SepProp :=
    (handshakeInitiateSpec m hops abortEnv sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr
      dqR dqL dqB dqFs dqTape dqSp entries rName rDev lName lDev chIdOwn chIdPeers chSess
      bundle tape physAvail slotsAvail).post rb0 rb0
  change Reaches onExit (pl.atomAddr bug02InitiateAtom.id)
    (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp hops.hrmStack ∗
      (handshakeInitiateSpec m hops abortEnv sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr
        dqR dqL dqB dqFs dqTape dqSp entries rName rDev lName lDev chIdOwn chIdPeers chSess
        bundle tape physAvail slotsAvail).pre rb0)
    (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
      regsOwn rb' ∗ StackBelow rb0.sp hops.hrmStack ∗ Out)
  rw [hcap_eq]; dsimp only [handshakeInitiateSpec]
  have hno_panic : (hops.initEval entries rName rDev lName lDev chIdOwn chIdPeers chSess bundle tape).isPanic = false := by
    rw [heval]; exact bug02InitEval_isPanic_false pops sops entries rName rDev lName lDev chIdOwn chIdPeers chSess bundle tape
  rw [hno_panic]; simp only [Bool.false_eq_true, ↓reduceIte, sepConj_emp]
  refine reaches_pull_pre_pure fun hpure => ?_
  rcases hpure with ⟨hx8, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7,
    _, hsret_al, hsret_48, _, _, _, _, _, _, _, _, hid_80, _, _,
    hdom_in, hpa_in, hsa_in⟩
  rw [hdom] at hdom_in
  rcases hdom_in with ⟨hrn_len, _, hspk_sig, hkpk_sig, hkpk_len, _, hopk_none,
    hv_idkp, hv_reg, hv_peers, hv_sess, hpeers_cap, hsess_cap, hpeer, hsess_empty, hls_none,
    hspk, hkpk, hterm, ourIk, ourIdSk, localRegId, sendRk, sendCk, pqState, serBs,
    hidkp, hreg, hsame_false, hdh1, hdh2, hdh3, hcc_ok, hspqr_ok, hsess_ser, hsess_enc⟩
  have hpa_tot : handshakeInitPhys pops sops ≤ physAvail := Nat.le_trans hphys hpa_in
  have hsa_tot : handshakeInitSlots pops sops ≤ slotsAvail := Nat.le_trans hslots hsa_in
  have hsdb : ∀ bs,
      LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.dirGetOpt entries
        LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.sessionsDirBytes chSess (addressTextBytes rName rDev) = some bs →
      bs ≠ [] → sops.sessDeserBounded bs :=
    fun bs hbs hne => absurd (hsess_empty bs hbs) hne
  -- Stage 1 (`+0x0000..+0x03a8`): pre-checks (`is_trusted_identity`, sigs, `load_session = Ok(None)`).
  refine reaches_mono_pre'
    (bug02_initiate_prechecks_to_3a8 (dqR := dqR) (dqB := dqB) (dqFs := dqFs) (dqSp := dqSp)
      (Keep := CliAddressOwn m.Block localPtr dqL lName lDev ∗
        DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗ CoinsState pl dqTape nextPtr tape)
      (Out := Out) (rb0 := rb0) (rem := rem) (pa0 := physAvail) (sa0 := slotsAvail)
      sretPtr remotePtr localPtr sessPtr idPtr bundlePtr env hsp0 (by dsimp only [rem]; omega)
      hx8 hx0 hx1 hx2 hx3 hx4 hx5 hx6 hx7 hid_80 hrn_len hspk_sig hkpk_sig hkpk_len
      hv_peers hv_sess hsdb hpeer hspk hkpk hls_none
      (Nat.le_trans (by unfold handshakeInitPhys; omega) hpa_tot)
      (Nat.le_trans (by unfold handshakeInitSlots; omega) hsa_tot)
      fun pa1 sa1 r1 hf_le hcpa1 hcsa1 hsp1 hx0_1 hx1_1 hx19_1 hx21_1 hx23_1 hx29_1 hv0_1 hsimd1 => ?_)
    (by sep_perm)
  -- Stage 2 (`+0x03a8..+0x0b64`): `baseKp`, `get_identity_key_pair`, `kpkClone`, `is_same_account`, DH1–DH3.
  refine reaches_mono_pre'
    (bug02_initiate_3a8_to_b64 (dqR := dqR) (dqL := dqL) (dqB := dqB) (dqOwn := .full)
      (dqFs := dqFs) (dqTape := dqTape) (rName := rName) (lName := lName) (rDev := rDev) (lDev := lDev)
      (Keep := ptsToUninit sretPtr 48 ∗
        SessionRecordRawOwn m.Block ((rb0.sp - 7392#64) + 0x118#64) .full [] none ∗
        SavedRegs96 ((rb0.sp - 7392#64) + 0x1c80#64) rb0 ∗ ptsToU32 rb0.sp dqSp 0#32 ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess)
      (rb0 := rb0) (r1 := r1) (rem := rem) (pa1 := pa1) (sa1 := sa1)
      sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr bundle tape ourIk ourIdSk
      env hsp0 hf_le (by dsimp only [rem]; omega) hkpk_len hopk_none hv_idkp hidkp hdh1 hdh2 hdh3
      (le_sub_of_le rfl (Nat.le_trans (by unfold handshakeInitPhys; omega) hpa_tot) hcpa1)
      (le_sub_of_le rfl (Nat.le_trans (by unfold handshakeInitSlots; omega) hsa_tot) hcsa1)
      hsp1 hx0_1 hx1_1 hx19_1 hx21_1 hx23_1 hx29_1 hv0_1 hsimd1
      fun kpkClonePtr secBuf pa3 sa3 r7 hsec_ne hsec_bnd hpa3 hsa3
          hsp7 hx19_7 hx20_7 hx21_7 hx22_7 hx23_7 hx29_7 hsimd7 => ?_)
    (by sep_perm)
  have hcpa3 := sub_step rfl hcpa1 hpa3
  have hcsa3 := sub_step rfl hcsa1 hsa3
  let baseKp := initKeyPairFromRaw32 (coinsDraw tape 32).1 (coinsDraw_fst_length tape 32)
  let selfS := isSameAccountBool ourIk lName bundle.identityKey rName
  let dh1 := (x25519Ref ourIdSk.bytes bundle.signedPreKeyPublic.bytes).toList
  let dh2 := (x25519Ref baseKp.privateKey.bytes bundle.identityKey.publicKey.bytes).toList
  let dh3 := (x25519Ref baseKp.privateKey.bytes bundle.signedPreKeyPublic.bytes).toList
  let np1 := nextPtr + BitVec.ofNat 64 (min tape.length 32)
  let tape1 := tape.drop 32
  have hsec_len : (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3).length = 128 := by
    simp [dh1, dh2, dh3]
  -- Stage 3 (`+0x0b64..+0x12e4`): coins, ML-KEM `encapsulate`, `derive`, `sendKp`, `create_chain`, `spqr::initial_state`.
  refine reaches_mono_pre'
    (bug02_initiate_b64_to_12e4 (dqTape := dqTape)
      (Keep := ptsToUninit sretPtr 48 ∗
        SessionRecordRawOwn m.Block ((rb0.sp - 7392#64) + 0x118#64) .full [] none ∗
        SavedRegs96 ((rb0.sp - 7392#64) + 0x1c80#64) rb0 ∗ ptsToU32 rb0.sp dqSp 0#32 ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        CliAddressOwn m.Block localPtr dqL lName lDev ∗
        DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ fdCredit 1 ∗ fsEntries dqFs entries)
      (rb0 := rb0) (r7 := r7) (rem := rem) (pa3 := pa3) (sa3 := sa3)
      sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr secBuf np1
      ourIk ourIdSk baseKp bundle selfS tape1 dh1 dh2 dh3 sendRk pqState sendCk
      env hsp0 hf_le (by dsimp only [rem]; omega) hkpk_len hterm hsec_len hsec_ne hsec_bnd
      (by dsimp only [dh1, dh2, dh3, tape1, baseKp]; exact hcc_ok)
      (by dsimp only [selfS, dh1, dh2, dh3, tape1, baseKp]; rw [hsame_false]; exact hspqr_ok)
      (le_sub_of_le rfl (Nat.le_trans (by unfold handshakeInitPhys; omega) hpa_tot) hcpa3)
      (le_sub_of_le rfl (Nat.le_trans (by unfold handshakeInitSlots; omega) hsa_tot) hcsa3)
      hsp7 hx19_7 hx20_7 hx21_7 hx22_7 hx23_7 hx29_7 hsimd7
      fun ctPtr ctLen pa6 sa6 r9 _ hsrk32 hpa6 hsa6 hsp9 hx19_9 hx20_9 hx21_9 hx24_9 hx29_9 hsimd9 => ?_)
    (by sep_perm)
  have hcpa6 := sub_step rfl hcpa3 hpa6
  have hcsa6 := sub_step rfl hcsa3 hsa6
  let kemRes := pops.kyberEncaps bundle.kyberPreKeyPublicRaw (initKemCoins tape1)
  let dkRes := pops.deriveKeys (initBuildSecrets dh1 dh2 dh3 none kemRes.2)
  let sendKp := initKeyPairFromRaw32 (coinsDraw (tape1.drop 128) 32).1 (coinsDraw_fst_length (tape1.drop 128) 32)
  let np2 := np1 + BitVec.ofNat 64 (min tape1.length 128)
  let tape2 := tape1.drop 128
  let np3 := np2 + BitVec.ofNat 64 (min tape2.length 32)
  let tape3 := tape2.drop 32
  -- Stage 4 (`+0x12e4..+0x1884` -> `+0x034c`): build `bug02Sd3`, `get_local_reg`, `save_identity`, `promote_state`, `store_session`.
  refine reaches_mono_pre'
    (bug02_initiate_12e4_to_ret (dqR := dqR) (dqB := dqB) (dqIdOwn := .full) (dqFs := dqFs) (rDev := rDev)
      (Frame := ptsToU32 rb0.sp dqSp 0#32 ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
        CoinsState pl dqTape np3 tape3)
      (Out := Out) (rb0 := rb0) (r9 := r9) (rem := rem) (pa6 := pa6) (sa6 := sa6)
      sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr ctPtr ctLen
      kemRes.1 sendRk pqState ourIk ourIdSk baseKp sendKp bundle selfS dkRes.2.1 sendCk localRegId serBs
      env hsp0 hf_le (by dsimp only [rem]; omega) hsret_al hsret_48 hid_80 hrn_len hkpk_len hsrk32
      hv_reg hv_peers hpeers_cap hsess_cap hpeer hreg hprom_nil hsess_ser hsess_enc
      (le_sub_of_le rfl (Nat.le_trans (by unfold handshakeInitPhys; omega) hpa_tot) hcpa6)
      (le_sub_of_le rfl (Nat.le_trans (by unfold handshakeInitSlots; omega) hsa_tot) hcsa6)
      hsp9 hx19_9 hx20_9 hx21_9 hx24_9 hx29_9 hsimd9
      fun pa' sa' hpa' hsa' => ?_)
    (by dsimp only [kemRes, dkRes, sendKp, np2, tape2, np3, tape3]; sep_perm)
  have hev_ok : hops.initEval entries rName rDev lName lDev chIdOwn chIdPeers chSess bundle tape =
      .ok (chIdOwn, dirUpsert chIdPeers rName bundle.identityKey.publicKey.serialize,
        dirUpsert chSess (addressTextBytes rName rDev) serBs) := by
    rw [heval]; unfold bug02InitEval
    rw [hidkp]; dsimp only
    rw [hcc_ok]; dsimp only
    rw [hsame_false, hspqr_ok]; dsimp only
    rw [hreg]; dsimp only
    rw [hsess_enc]
  exact Entails.trans (by sep_perm)
    (mk_ok_out m hops abortEnv rb0 sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr
      dqR dqL dqB dqFs dqTape dqSp entries rName rDev lName lDev chIdOwn chIdPeers chSess
      bundle tape physAvail slotsAvail pa' sa' chIdOwn
      (dirUpsert chIdPeers rName bundle.identityKey.publicKey.serialize)
      (dirUpsert chSess (addressTextBytes rName rDev) serBs) np3 tape3 hev_ok
      (sub_mono_l (Nat.le_trans (by unfold handshakeInitPhys; omega) hphys) (sub_step rfl hcpa6 hpa'))
      (sub_mono_l (Nat.le_trans (by unfold handshakeInitSlots; omega) hslots) (sub_step rfl hcsa6 hsa')))

end BugInjection.Proofs.Computational.Bug02.Initiate4
