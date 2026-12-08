/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Computational.Bug16.DecryptPrekey1 -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.StoresDefs
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol2
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
import LibsignalBinary.Proofs.Cli.HandshakeBase
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2a
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2b
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2e

/-!
# `Synthetic/Bug16` `message_decrypt_prekey::{closure#0}` Phase 2 (`+0x36e8 → +0x1784`)

Proves `get_identity_key_pair = Ok`, `IdentityKey::is_same_account`, `RecipientParamsOwn`
assembly, `initialize_bob_session = Ok(bobSd0)`, `get_local_registration_id = Ok`,
`SessionRecord::promote_state`, `drop_glue<process_prekey_impl>`, and **`Bug16`'s inserted
premature `store_session` call** (which commits `dirtyEntries` to `fsEntries .full` via
`bug16_poll_store_session_ok` before message decryption) on `bug16MdpClosureAtom`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace BugInjection.Proofs.Computational.Bug16.DecryptPrekey2

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved AbiCallOk
  CodeAtomLoaded StackBelow Reaches emp regsOwn
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit fdCredit fsEntries
  emp_sepConj sepConj_emp sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepConj_elim_left sepConj_elim_right sepExists_intro sepExists_elim
  pure_sepConj_elim_left pure_sepConj_intro_left sepImp_intro sepImp_mp ptsTo_append
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open CryptoGames.MLKEM (Kyber1024DecapsTerminates)
open CryptoGames.LibsignalSession (ShaCompress PublicKey PrivateKey IdentityKey KeyPair)
open CryptoGames.LibsignalSessionApi (KyberPayload PreKeySignalMessage)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Generated.Cli (
  cst8Atom
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord resultOkNeg2Word RustBoxSliceOwn
  PublicKeyAt IdentityKeyAt PrivateKeyAt KeyPairAt IdentityKeyPairAt KemKeyPairOwn
  ProtoSessionData SessionStructureOwn SessionRecordRawOwn SignalMessageOwn
)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  addressTextBytes CliAddressRef CliAddressOwn OptPreKeyIdAt OptKeyPairAt
  OptKyberPayloadOwn PreKeySignalMessageOwn RecipientParamsOwn DirOwn
)
open LibsignalBinary.Proofs.Cli.StoresDefs (PollReadyUnitResultOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  sessionStoreVtAtom identityStoreVtAtom
  getIdentityKeyPairFutVtAtom getLocalRegistrationIdFutVtAtom storeSessionFutVtAtom
  noopRetSpec noopRetSpec_frameX16 noopRetSpec_frameX30
  cliAddressOwn_to_protocolAddressOwn protocolAddressOwn_to_cliAddressOwn
  DirValidRead sessionsDirBytes idKeyPairFileBytes regIdFileBytes
  evalGetIdentityKeyPair evalGetLocalRegId
  PollReadyIdentityKeyPairResultOwn PollReadyU32ResultOwn
  BoxedFuture16SelfOwn BoxedFuture32Ptr3Own
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (
  boxed16SelfTraitSpec boxed32Ptr3TraitSpec getIdentityKeyPairSpec getIdentityKeyPairPollSpec
  getLocalRegistrationIdSpec getLocalRegistrationIdPollSpec storeSessionSpec
  boxed16SelfTraitSpec_frameX16 boxed16SelfTraitSpec_frameX30
  boxed32Ptr3TraitSpec_frameX16 boxed32Ptr3TraitSpec_frameX30
  getIdentityKeyPairPollSpec_frameX16 getIdentityKeyPairPollSpec_frameX30
  getLocalRegistrationIdPollSpec_frameX16 getLocalRegistrationIdPollSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (SessionStructureResultOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (
  isSameAccountBool identityKeyIsSameAccountSpec_frameX16 identityKeyIsSameAccountSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol2 (
  sessionRecordPromoteStateSpec_frameX16 sessionRecordPromoteStateSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (
  initializeBobSessionSpec_frameX16 initializeBobSessionSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (
  shiftAtomPl shiftAtomAddr
)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  dropGlueProcessPrekeyImplNoopSpec_frameX16 dropGlueProcessPrekeyImplNoopSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (
  pure_eq_emp ptsToU64_pair_eq reloc_sessionStructure reaches_forget_reloc reaches_forget_ptsTo
)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 reaches_merge_uninit
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (
  reloc_keyPair relocHead_sessionStructure split_ptsTo_word64
  reaches_materialize_uninit reaches_blr_call
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (
  reaches_forget_ptsTo_len reaches_forget_u64 reaches_forget_u8
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (
  reaches_apply_sub
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (
  MdpSavedRegs SimdV10To15Eq simdV10To15Eq_step
  BoxedFutRawOwn boxedFut16Self_to_raw boxedFut32Ptr3_to_raw
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 (
  MdpFrontArgs MdpArgsBlock
  regs_eq_of_fields simdV10To15Eq_upd cs_of_fields sepImp_mp_swap
  reaches_pers_extract reaches_bupd_sub reaches_with_fut_vt
  leBytes32_word32_exact split_tail40_for_exit split_uninit
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2a (
  reaches_bind_framed
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2b (
  readSlice_7_0_4 readSlice_7_3_4 readSlice_8_1_4 readSlice_8_4_4
  writeSlice_7_0 writeSlice_7_3 leBytes32_word32_4 zext64_trunc32 trunc8_zext64
  orr_wzr_trunc32 obtain_bytes7 rustBoxSlice_ptr_lens
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2e (
  leBytes128_pair32_eq leBytes128_drop16_eq readSlice_0_32
  reloc_kemKeyPair reloc_optKeyPair split_id_kp_sret_1 split_ptsTo65_qwords4_u8
  pksm_lens_bob reaches_forget_recipientParams_keep_kem pack_recipientParams
  word128_leBytes128_pair_0 word128_leBytes128_pair_16
)
open BugInjection.Proofs.Computational.Bug16.StoreSession (
  Bug16WritePre bug16WriteEntries
  bug16StoreSessionPhys bug16StoreSessionSlots bug16StoreSessionStackNeed
  bug16StoreSessionPollSpec bug16StoreSessionPollSpec_frameX16 bug16StoreSessionPollSpec_frameX30
)
open BugInjection.Proofs.Computational.Bug16.DecryptPrekey0
open BugInjection.Proofs.Computational.Bug16.DecryptPrekey1 (
  b16_drop_fut_noop cliAddressOwn_split
)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  noopRetSpec_frameX16 noopRetSpec_frameX30
  boxed16SelfTraitSpec_frameX16 boxed16SelfTraitSpec_frameX30
  boxed32Ptr3TraitSpec_frameX16 boxed32Ptr3TraitSpec_frameX30
  getIdentityKeyPairPollSpec_frameX16 getIdentityKeyPairPollSpec_frameX30
  getLocalRegistrationIdPollSpec_frameX16 getLocalRegistrationIdPollSpec_frameX30
  bug16StoreSessionPollSpec_frameX16 bug16StoreSessionPollSpec_frameX30
  identityKeyIsSameAccountSpec_frameX16 identityKeyIsSameAccountSpec_frameX30
  initializeBobSessionSpec_frameX16 initializeBobSessionSpec_frameX30
  sessionRecordPromoteStateSpec_frameX16 sessionRecordPromoteStateSpec_frameX30
  dropGlueProcessPrekeyImplNoopSpec_frameX16 dropGlueProcessPrekeyImplNoopSpec_frameX30
  readSlice_7_0_4 readSlice_7_3_4 readSlice_8_1_4 readSlice_8_4_4
  writeSlice_7_0 writeSlice_7_3 leBytes32_word32_4 zext64_trunc32 trunc8_zext64
  orr_wzr_trunc32 word128_leBytes128_pair_0 word128_leBytes128_pair_16

/-! ## 1. Small Lenses & Helpers for Phase 2 -/

private theorem b16_readSlice8_pair32 (d0 d1 : BitVec 32) :
    AtomSep.Pure.readSlice (leBytes32 d0 ++ leBytes32 d1) 0 8 = leBytes32 d0 ++ leBytes32 d1 := rfl

private theorem b16_word32_pair32_0 (d0 d1 : BitVec 32) :
    word32OfBytesLE (leBytes32 d0 ++ leBytes32 d1) 0 = d0 := by
  have h : leBytes32 (word32OfBytesLE (leBytes32 d0 ++ leBytes32 d1) 0) = leBytes32 d0 := by
    rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by simp), List.drop_zero,
      List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  simpa only [AtomSep.Pure.word32OfBytesLE_leBytes32] using
    congrArg (fun bs => word32OfBytesLE bs 0) h

private theorem b16_word32_pair32_4 (d0 d1 : BitVec 32) :
    word32OfBytesLE (leBytes32 d0 ++ leBytes32 d1) 4 = d1 := by
  have h : leBytes32 (word32OfBytesLE (leBytes32 d0 ++ leBytes32 d1) 4) = leBytes32 d1 := by
    rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by simp), List.drop_append_of_le_length (by simp)]
    change (List.drop 0 (leBytes32 d1)).take 4 = leBytes32 d1
    rw [List.drop_zero, List.take_of_length_le (by simp)]
  simpa only [AtomSep.Pure.word32OfBytesLE_leBytes32] using
    congrArg (fun bs => word32OfBytesLE bs 0) h

attribute [local simp] b16_readSlice8_pair32 b16_word32_pair32_0 b16_word32_pair32_4

private theorem b16_sessionStructure_regIds_lens (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (sd : ProtoSessionData) (remReg locReg : BitVec 32) :
    SessionStructureOwn block ptr .full sd ⊢
      ptsToU32 (ptr + 0x150#64) .full sd.remoteRegistrationId ∗
      ptsToU32 (ptr + 0x154#64) .full sd.localRegistrationId ∗
      ((ptsToU32 (ptr + 0x150#64) .full remReg ∗ ptsToU32 (ptr + 0x154#64) .full locReg) -∗
        SessionStructureOwn block ptr .full
          { sd with remoteRegistrationId := remReg, localRegistrationId := locReg }) := by
  unfold SessionStructureOwn
  refine pure_sepConj_elim_left fun hbnd => ?_
  let Rest :=
    LibsignalBinary.Proofs.Protocol.DefsLayout.RustVecU8Own block ptr .full sd.localIdentityPublic ∗
    LibsignalBinary.Proofs.Protocol.DefsLayout.RustVecU8Own block (ptr + 0x18#64) .full sd.remoteIdentityPublic ∗
    LibsignalBinary.Proofs.Protocol.DefsLayout.RustVecU8Own block (ptr + 0x30#64) .full sd.rootKey ∗
    LibsignalBinary.Proofs.Protocol.DefsLayout.VecProtoChainOwn block (ptr + 0x48#64) .full sd.receiverChains ∗
    LibsignalBinary.Proofs.Protocol.DefsLayout.RustVecU8Own block (ptr + 0x60#64) .full sd.aliceBaseKey ∗
    LibsignalBinary.Proofs.Protocol.DefsLayout.RustVecU8Own block (ptr + 0x78#64) .full sd.pqRatchetState ∗
    LibsignalBinary.Proofs.Protocol.DefsLayout.OptProtoChainOwn block (ptr + 0x90#64) .full sd.senderChain ∗
    LibsignalBinary.Proofs.Protocol.DefsLayout.OptPendingPreKeyOwn block (ptr + 0xf8#64) .full sd.pendingPreKey ∗
    LibsignalBinary.Proofs.Protocol.DefsLayout.OptPendingKyberOwn block (ptr + 0x128#64) .full sd.pendingKyberPreKey ∗
    ptsToU32 (ptr + 0x148#64) .full sd.sessionVersion ∗
    ptsToU32 (ptr + 0x14c#64) .full sd.previousCounter
  refine Entails.trans (by dsimp only [Rest]; sep_perm :
      _ ⊢ ptsToU32 (ptr + 0x150#64) .full sd.remoteRegistrationId ∗
        ptsToU32 (ptr + 0x154#64) .full sd.localRegistrationId ∗ Rest)
    (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
  dsimp only [Rest]; rw [pure_eq_emp hbnd, emp_sepConj]; sep_perm

private theorem b16_sepExists_mul {α : Type _} {P : α → SepProp} {R Q : SepProp}
    (h : ∀ x, P x ∗ R ⊢ Q) : (∃ₛ x, P x) ∗ R ⊢ Q :=
  Entails.trans (sepConj_mono_left R (sepExists_elim fun x => sepImp_intro (h x))) (sepImp_mp R Q)

private theorem b16_pure_mul {φ : Prop} {P R Q : SepProp} (h : φ → P ∗ R ⊢ Q) :
    (⌜φ⌝ ∗ P) ∗ R ⊢ Q :=
  Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left h)

private theorem b16_pksm_pko_lens (block : BitVec 64 → Nat → SepProp) (ctPtr : BitVec 64)
    (dqCt : Dfrac) (pm : PreKeySignalMessage) (kp : KyberPayload)
    (innerAddrs : Option (List (BitVec 8)))
    (hkp : pm.kyberPayload = some kp) (hopk : pm.preKeyId = none) :
    PreKeySignalMessageOwn block ctPtr dqCt pm innerAddrs ⊢
      ∃ₛ (d1 : BitVec 32) (kpCtPtr : BitVec 64),
        ⌜kpCtPtr ≠ 0#64⌝ ∗
        ptsTo (ctPtr + 0x78#64) dqCt (leBytes32 0#32 ++ leBytes32 d1) ∗
        ptsToU64 (ctPtr + 0x90#64) dqCt kpCtPtr ∗
        ptsToU32 (ctPtr + 0xa0#64) dqCt kp.preKeyId ∗
        ptsToU32 (ctPtr + 0xe8#64) dqCt pm.registrationId ∗
        ptsToU32 (ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗
        ((ptsTo (ctPtr + 0x78#64) dqCt (leBytes32 0#32 ++ leBytes32 d1) ∗
          ptsToU64 (ctPtr + 0x90#64) dqCt kpCtPtr ∗
          ptsToU32 (ctPtr + 0xa0#64) dqCt kp.preKeyId ∗
          ptsToU32 (ctPtr + 0xe8#64) dqCt pm.registrationId ∗
          ptsToU32 (ctPtr + 0xec#64) dqCt pm.signedPreKeyId) -∗
          PreKeySignalMessageOwn block ctPtr dqCt pm innerAddrs) := by
  unfold PreKeySignalMessageOwn
  refine sepExists_elim fun pad7 => pure_sepConj_elim_left fun ⟨h248, hl7⟩ => ?_
  rw [hkp, hopk]
  refine Entails.trans (by sep_frame; try exact Entails.rfl :
      _ ⊢ OptKyberPayloadOwn block (ctPtr + 0x90#64) dqCt (some kp) ∗
        OptPreKeyIdAt (ctPtr + 0x78#64) dqCt none ∗ _) ?_
  dsimp only [OptKyberPayloadOwn, OptPreKeyIdAt]
  refine b16_sepExists_mul fun pad4 => b16_pure_mul fun ⟨h24, hl4⟩ => ?_
  refine Entails.trans (by sep_perm :
      _ ⊢ (∃ₛ tail4 : List (BitVec 8), ⌜(ctPtr + 0x78#64).toNat + 8 ≤ 2 ^ 64 ∧ tail4.length = 4⌝ ∗
        ptsToU32 (ctPtr + 0x78#64) dqCt 0#32 ∗ ptsTo ((ctPtr + 0x78#64) + 4#64) dqCt tail4) ∗ _) ?_
  refine b16_sepExists_mul fun tail4 => b16_pure_mul fun ⟨h8, htl4⟩ => ?_
  let d1 := word32OfBytesLE tail4 0
  have hd1 : leBytes32 d1 = tail4 := leBytes32_word32_exact htl4
  have hpair8 : (ptsToU32 (ctPtr + 0x78#64) dqCt 0#32 ∗ ptsTo ((ctPtr + 0x78#64) + 4#64) dqCt tail4) =
      ptsTo (ctPtr + 0x78#64) dqCt (leBytes32 0#32 ++ leBytes32 d1) := by
    have hm := (ptsTo_append (addr := ctPtr + 0x78#64) (dq := dqCt)
      (bs1 := leBytes32 0#32) (bs2 := leBytes32 d1) (by simp)).symm
    dsimp only [ptsToU32]; rw [← hd1]; simpa only [show (leBytes32 0#32).length = 4 from rfl] using hm
  sep_rw [rustBoxSlice_ptr_lens block (ctPtr + 0x90#64) dqCt kp.ciphertext]
  refine b16_sepExists_mul fun kpCtPtr => b16_pure_mul fun hne => ?_
  refine Entails.trans ?_ (sepExists_intro _ d1)
  refine Entails.trans ?_ (sepExists_intro _ kpCtPtr)
  rw [pure_eq_emp hne, emp_sepConj,
    show (ctPtr + 0x90#64) + 16#64 = ctPtr + 0xa0#64 by bv_omega]
  let Rest :=
    SignalMessageOwn block ctPtr dqCt pm.message innerAddrs ∗
    RustBoxSliceOwn block (ctPtr + 0x80#64) dqCt pm.serialized ∗
    (ptsToU64 (ctPtr + 0x90#64) dqCt kpCtPtr -∗ RustBoxSliceOwn block (ctPtr + 0x90#64) dqCt kp.ciphertext) ∗
    ptsTo ((ctPtr + 0x90#64) + 20#64) dqCt pad4 ∗
    PublicKeyAt (ctPtr + 0xa8#64) dqCt pm.baseKey ∗
    IdentityKeyAt (ctPtr + 0xc8#64) dqCt pm.identityKey ∗
    ptsToU8 (ctPtr + 0xf0#64) dqCt pm.messageVersion ∗
    ptsTo (ctPtr + 0xf1#64) dqCt pad7
  refine Entails.trans (by rw [← hpair8]; dsimp only [Rest]; sep_perm :
      _ ⊢ ptsTo (ctPtr + 0x78#64) dqCt (leBytes32 0#32 ++ leBytes32 d1) ∗
        ptsToU64 (ctPtr + 0x90#64) dqCt kpCtPtr ∗
        ptsToU32 (ctPtr + 0xa0#64) dqCt kp.preKeyId ∗
        ptsToU32 (ctPtr + 0xe8#64) dqCt pm.registrationId ∗
        ptsToU32 (ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗ Rest) ?_
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))))
  rw [← hpair8]; dsimp only [Rest]
  refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU64 (ctPtr + 0x90#64) dqCt kpCtPtr ∗
        (ptsToU64 (ctPtr + 0x90#64) dqCt kpCtPtr -∗ RustBoxSliceOwn block (ctPtr + 0x90#64) dqCt kp.ciphertext)) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (sepImp_mp_swap _ _)) ?_
  refine Entails.trans ?_ (sepExists_intro _ pad7)
  rw [pure_eq_emp ⟨h248, hl7⟩, emp_sepConj]
  have h1 : (ptsToU32 (ctPtr + 0x78#64) dqCt 0#32 ∗ ptsTo ((ctPtr + 0x78#64) + 4#64) dqCt tail4) ⊢
      OptPreKeyIdAt (ctPtr + 0x78#64) dqCt none := by
    unfold OptPreKeyIdAt; refine Entails.trans ?_ (sepExists_intro _ tail4)
    rw [pure_eq_emp ⟨h8, htl4⟩, emp_sepConj]; exact Entails.rfl
  have h2 : (RustBoxSliceOwn block (ctPtr + 0x90#64) dqCt kp.ciphertext ∗
      ptsToU32 (ctPtr + 0xa0#64) dqCt kp.preKeyId ∗
      ptsTo ((ctPtr + 0x90#64) + 20#64) dqCt pad4) ⊢
      ∃ₛ pad4' : List (BitVec 8),
        ⌜(ctPtr + 0x90#64).toNat + 24 ≤ 2 ^ 64 ∧ pad4'.length = 4⌝ ∗
        RustBoxSliceOwn block (ctPtr + 0x90#64) dqCt kp.ciphertext ∗
        ptsToU32 (ctPtr + 0xa0#64) dqCt kp.preKeyId ∗
        ptsTo ((ctPtr + 0x90#64) + 20#64) dqCt pad4' := by
    refine Entails.trans ?_ (sepExists_intro _ pad4)
    rw [pure_eq_emp ⟨h24, hl4⟩, emp_sepConj]; exact Entails.rfl
  refine Entails.trans (by sep_perm) (sepConj_mono Entails.rfl (sepConj_mono h1
    (sepConj_mono Entails.rfl (sepConj_mono h2 Entails.rfl))))

private theorem leBytes128_readSlice16_pair {bs : List (BitVec 8)} (h : bs.length = 32) :
    leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 0 16) 0) ++
      leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 16 16) 0) = bs := by
  have h1 : (AtomSep.Pure.readSlice bs 0 16).length = 16 := by simp [AtomSep.Pure.readSlice, h]
  have h2 : (AtomSep.Pure.readSlice bs 16 16).length = 16 := by simp [AtomSep.Pure.readSlice, h]
  rw [LibsignalBinary.Proofs.Cli.RatchetEncrypt1.leBytes128_word128_exact h1,
    LibsignalBinary.Proofs.Cli.RatchetEncrypt1.leBytes128_word128_exact h2]
  simp [AtomSep.Pure.readSlice, List.take_of_length_le, h]

private theorem b16_writeSlice7_reconstruct (u0 u1 u2 u3 u4 u5 u6 a0 a1 a2 a3 a4 a5 a6 : BitVec 8) :
    AtomSep.Pure.writeSlice
      (AtomSep.Pure.writeSlice [u0, u1, u2, u3, u4, u5, u6] 0
        (leBytes32 (word32OfBytesLE (AtomSep.Pure.readSlice [a0, a1, a2, a3, a4, a5, a6] 0 4) 0)))
      3 (leBytes32 (word32OfBytesLE [a3, a4, a5, a6] 0)) =
    [a0, a1, a2, a3, a4, a5, a6] := by
  have h1 : AtomSep.Pure.readSlice [a0, a1, a2, a3, a4, a5, a6] 0 4 = [a0, a1, a2, a3] := rfl
  have h2 : leBytes32 (word32OfBytesLE [a0, a1, a2, a3] 0) = [a0, a1, a2, a3] :=
    leBytes32_word32_exact rfl
  have h3 : leBytes32 (word32OfBytesLE [a3, a4, a5, a6] 0) = [a3, a4, a5, a6] :=
    leBytes32_word32_exact rfl
  rw [h1, h2, h3]; rfl

private theorem b16_ext_decimalBytes_eq (n : Nat) :
    LibsignalBinary.Proofs.Cli.ExtDepsTypes.decimalBytes n =
      LibsignalBinary.Proofs.Cli.ParseDefs.decimalBytes n := by
  induction n using Nat.strongRecOn with
  | ind k ih =>
    rw [LibsignalBinary.Proofs.Cli.ExtDepsTypes.decimalBytes,
      LibsignalBinary.Proofs.Cli.ParseDefs.decimalBytes]
    by_cases hk : k ≤ 9
    · simp [hk]
    · simp [hk, ih (k / 10) (Nat.div_lt_self (by omega) (by decide))]

private theorem b16_ext_addressTextBytes_eq (nm : List (BitVec 8)) (dev : BitVec 8) :
    LibsignalBinary.Proofs.Cli.ExtDepsTypes.addressTextBytes nm dev =
      LibsignalBinary.Proofs.Cli.ParseDefs.addressTextBytes nm dev := by
  unfold LibsignalBinary.Proofs.Cli.ExtDepsTypes.addressTextBytes
    LibsignalBinary.Proofs.Cli.ParseDefs.addressTextBytes
  rw [b16_ext_decimalBytes_eq]

private theorem b16_ext_dirOwn_eq :
    LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn = LibsignalBinary.Proofs.Cli.StoresDrop1.DirOwn := by
  have hs : LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirEntrySliceOwn =
      LibsignalBinary.Proofs.Cli.StoresDrop1.DirEntrySliceOwn := by
    funext blk bp dq ch; induction ch generalizing bp with
    | nil => rfl
    | cons kv rest ih =>
      rcases kv with ⟨k, v⟩
      dsimp only [LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirEntrySliceOwn,
        LibsignalBinary.Proofs.Cli.StoresDrop1.DirEntrySliceOwn]
      rw [ih]
  funext blk p pp pl dq ch
  unfold LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn LibsignalBinary.Proofs.Cli.StoresDrop1.DirOwn
  rw [hs]

private theorem b16_ext_cliAddressRef_eq :
    LibsignalBinary.Proofs.Cli.ExtDepsTypes.CliAddressRef =
      LibsignalBinary.Proofs.Cli.ParseDefs.CliAddressRef := rfl

private theorem b16_ext_fut32Ptr3_eq :
    LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.BoxedFuture32Ptr3Own =
      LibsignalBinary.Proofs.Cli.StoresDefs.BoxedFuture32Ptr3Own := rfl

/-! ## 2. Bob Staging Helper (`+0x10bc → +0x1240`) -/

set_option maxHeartbeats 800000 in
/-- Steps `b16Win10bcAtom` + `b16Win11b8Atom` (`+0x10bc → +0x1240`): reassembles `ourIk`/`ourIdSk`
at `a.futPtr + 0x7a8`, stages all fields, calls `IdentityKey::is_same_account`, and packs
`RecipientParamsOwn` at `a.futPtr + 0x668` right before `bl initialize_bob_session`. -/
private theorem b16_stage_bob_10bc_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Frame : SepProp}
    (d : Bug16MdpDeps pl ctx m F K pops sops abortPre) (a : MdpFrontArgs)
    {rb0 rS : MachineRegs} {rem : Nat} {dqCt dqL dqR : Dfrac}
    {lName rName : List (BitVec 8)} {lDev rDev : BitVec 8}
    {pm : PreKeySignalMessage} {kp : KyberPayload} {innerAddrs : Option (List (BitVec 8))}
    {ourIk : IdentityKey} {ourIdSk : PrivateKey} {ourSpkKp : KeyPair}
    {kpkPub kpkSec : List (BitVec 8)}
    {a0 a1 a2 a3 a4 a5 a6 a63 : BitVec 8} {skHead7 : List (BitVec 8)}
    {wMid0 wMid1 wMid2 wMid3 wMid4 wMid5 w55 : BitVec 64}
    {post : BitVec 64 → SepProp}
    (ha : Bug16MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3344 ≤ rb0.sp.toNat)
    (hrem : 1184 ≤ rem) (hkp : pm.kyberPayload = some kp)
    (hfold1 : (ptsTo (a.futPtr + 0x7a8#64) .full [a0, a1, a2, a3, a4, a5, a6] ∗
        ptsToU64 ((a.futPtr + 0x7a8#64) + 7#64) .full wMid0 ∗
        ptsToU64 ((a.futPtr + 0x7a8#64) + 15#64) .full wMid1 ∗
        ptsToU64 ((a.futPtr + 0x7a8#64) + 23#64) .full wMid2 ∗
        ptsToU64 ((a.futPtr + 0x7a8#64) + 31#64) .full wMid3) ⊢
      ptsTo (a.futPtr + 0x7a8#64) .full ourIk.publicKey.bytes.toList ∗
      ptsTo ((a.futPtr + 0x7a8#64) + 32#64) .full skHead7)
    (hfold2 : (ptsTo ((a.futPtr + 0x7a8#64) + 32#64) .full skHead7 ∗
        ptsToU64 ((a.futPtr + 0x7a8#64) + 39#64) .full wMid4 ∗
        ptsToU64 ((a.futPtr + 0x7a8#64) + 47#64) .full wMid5 ∗
        ptsToU64 ((a.futPtr + 0x7a8#64) + 55#64) .full w55 ∗
        ptsToU8 ((a.futPtr + 0x7a8#64) + 63#64) .full a63) ⊢
      ptsTo ((a.futPtr + 0x7a8#64) + 32#64) .full ourIdSk.bytes.toList)
    (hsp : rS.sp = rb0.sp - 0xd10#64) (hx19 : rS.x19 = a.futPtr)
    (hx20 : rS.x20 = a.pollSretPtr) (hx22 : rS.x22 = wMid1) (hx24 : rS.x24 = wMid4)
    (hx25 : rS.x25 = (rb0.sp - 0xd10#64) + 0x3a0#64) (hx26 : rS.x26 = a.futPtr + 0x3a0#64)
    (hx27 : rS.x27 = a.cxPtr) (hx29 : rS.x29 = rb0.sp - 0x60#64)
    (hsimdS : SimdV10To15Eq rb0 rS)
    (hk : ∀ rBob : MachineRegs,
      rBob.sp = rb0.sp - 0xd10#64 → rBob.x0 = a.futPtr + 0x668#64 →
      rBob.x1 = a.futPtr + 0x3a8#64 → rBob.x8 = (rb0.sp - 0xd10#64) + 0x410#64 →
      rBob.x19 = a.futPtr → rBob.x20 = a.pollSretPtr →
      rBob.x25 = (rb0.sp - 0xd10#64) + 0x3a0#64 → rBob.x26 = a.futPtr + 0x3a0#64 →
      rBob.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 rBob →
      let spF := rb0.sp - 0xd10#64
      Reaches onExit (pl.atomAddr bug16MdpClosureAtom.id + 0x1240#64)
        (ctx ∗ regsOwn rBob ∗ StackBelow spF rem ∗
          Bug16PpiEnv pl a ∗
          KeyPairAt (a.futPtr + 0x3a8#64) .full ourSpkKp ∗
          ptsToUninit (a.futPtr + 0x3e8#64) 0x20 ∗
          ptsToU64 (a.futPtr + 0x498#64) .full (a.ctPtr + 0x90#64) ∗
          ptsToUninit (a.futPtr + 0x4a0#64) 0x61 ∗
          ptsToU8 (a.futPtr + 0x501#64) .full 0#8 ∗
          ptsToUninit (a.futPtr + 0x508#64) 0x160 ∗
          RecipientParamsOwn m.Block (a.futPtr + 0x668#64) (a.ctPtr + 0x90#64) .full
            ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kpkPub kpkSec none
            (isSameAccountBool ourIk lName pm.identityKey rName) ∗
          ptsToUninit (a.futPtr + 0x798#64) 0x50 ∗
          ptsToUninit spF 0x80 ∗
          ptsToU64 (spF + 0x80#64) .full (a.futPtr + 0x3a8#64) ∗
          ptsToUninit (spF + 0x88#64) 0x18 ∗
          ptsToU64 (spF + 0xa0#64) .full a.pollSretPtr ∗
          ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x502#64) ∗
          ptsToU64 (spF + 0xb0#64) .full a.cxPtr ∗
          ptsToUninit (spF + 0xb8#64) 0xbe8 ∗
          CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
          CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
          RustBoxSliceOwn m.Block (a.ctPtr + 0x90#64) dqCt kp.ciphertext ∗
          PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗
          IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey ∗
          ((RustBoxSliceOwn m.Block (a.ctPtr + 0x90#64) dqCt kp.ciphertext ∗
            PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗
            IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey) -∗
            PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs) ∗
          Frame) post) :
    let spF := rb0.sp - 0xd10#64
    Reaches onExit (pl.atomAddr bug16MdpClosureAtom.id + 0x10bc#64)
      (ctx ∗ regsOwn rS ∗ StackBelow spF rem ∗
        Bug16PpiEnv pl a ∗
        KeyPairAt (a.futPtr + 0x3a8#64) .full ourSpkKp ∗
        KemKeyPairOwn m.Block (a.futPtr + 0x3e8#64) .full kpkPub kpkSec ∗
        ptsToU64 (a.futPtr + 0x498#64) .full (a.ctPtr + 0x90#64) ∗
        ptsToUninit (a.futPtr + 0x4a0#64) 0x20 ∗
        ptsToU8 (a.futPtr + 0x4c0#64) .full 0#8 ∗
        ptsToUninit (a.futPtr + 0x4c1#64) 0x40 ∗
        ptsToU8 (a.futPtr + 0x501#64) .full 1#8 ∗
        ptsToUninit (a.futPtr + 0x508#64) 0x2e0 ∗
        ptsToUninit spF 0x78 ∗
        ptsTo (spF + 0x78#64) .full (leBytes64 wMid0 ++ leBytes64 (a.futPtr + 0x3a8#64)) ∗
        ptsToUninit (spF + 0x88#64) 0x10 ∗
        ptsToU64 (spF + 0x98#64) .full wMid2 ∗
        ptsToU64 (spF + 0xa0#64) .full a.pollSretPtr ∗
        ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x502#64) ∗
        ptsToU64 (spF + 0xb0#64) .full a.cxPtr ∗
        ptsToU64 (spF + 0xb8#64) .full wMid5 ∗
        ptsToU64 (spF + 0xc0#64) .full wMid3 ∗
        ptsToUninit (spF + 0xc8#64) 0x330 ∗
        ptsTo (spF + 0x3f8#64) .full [a0, a1, a2, a3, a4, a5, a6] ∗
        ptsToUninit (spF + 0x3ff#64) 0x821 ∗
        ptsToU64 (spF + 0xc20#64) .full w55 ∗
        ptsToU8 (spF + 0xc28#64) .full a63 ∗
        ptsToUninit (spF + 0xc29#64) 0x77 ∗
        CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        Frame) post := by
  dsimp only; let spF := rb0.sp - 0xd10#64
  have hfut_lt : a.futPtr.toNat + 0x7e8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_lt : spF.toNat + 0xca0 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hct_lt : a.ctPtr.toNat + 248 ≤ 2 ^ 64 := ha.2.2.2.2.2.2.2.2.2.2.2.1
  -- Expose pksm fields & materialize OptKeyPairAt = none at a.futPtr + 0x4c0
  refine reaches_apply_sub (pksm_lens_bob m.Block a.ctPtr dqCt pm kp innerAddrs hkp)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_materialize_uninit (a.futPtr + 0x4c1#64) 64 (by sep_frame; exact Entails.rfl)
    fun opkTail64 hopkTail64 => ?_
  have hopk_pack : (ptsToU8 (a.futPtr + 0x4c0#64) .full 0#8 ∗ ptsTo (a.futPtr + 0x4c1#64) .full opkTail64) ⊢
      OptKeyPairAt (a.futPtr + 0x4c0#64) .full none := by
    unfold OptKeyPairAt; refine Entails.trans ?_ (sepExists_intro _ opkTail64)
    rw [pure_eq_emp ⟨by bv_omega, hopkTail64⟩, emp_sepConj]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  refine reaches_apply_sub hopk_pack (by sep_frame; exact Entails.rfl) ?_
  -- Relocate KemKeyPairOwn (0x3e8 -> 0x728) and OptKeyPairAt (0x4c0 -> 0x750)
  refine reaches_apply_sub (reloc_kemKeyPair m.Block kpkPub kpkSec (a.futPtr + 0x3e8#64)
      (a.futPtr + 0x728#64) (by bv_omega)) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨kemBs, hlKem⟩
  refine reaches_apply_sub (reloc_optKeyPair none (a.futPtr + 0x4c0#64)
      (a.futPtr + 0x750#64) (by bv_omega)) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨opkBs, hlOpk⟩
  have hopk_sp := split_ptsTo65_qwords4_u8 (a.futPtr + 0x4c0#64) hlOpk
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hopk_sp
  sep_rw [Entails.of_eq hopk_sp]
  -- Split futPtr[0x508..0x7e8] into 0x508..0x668, 0x668..0x798, 0x798..0x7a8, 0x7a8..0x7e8
  have hf508_sp : ptsToUninit (a.futPtr + 0x508#64) 0x2e0 =
      (ptsToUninit (a.futPtr + 0x508#64) 0x160 ∗ ptsToUninit (a.futPtr + 0x668#64) 0x130 ∗
        ptsToUninit (a.futPtr + 0x798#64) 0x10 ∗ ptsToUninit (a.futPtr + 0x7a8#64) 7 ∗
        ptsToUninit (a.futPtr + 0x7af#64) 8 ∗ ptsToUninit (a.futPtr + 0x7b7#64) 8 ∗
        ptsToUninit (a.futPtr + 0x7bf#64) 8 ∗ ptsToUninit (a.futPtr + 0x7c7#64) 8 ∗
        ptsToUninit (a.futPtr + 0x7cf#64) 8 ∗ ptsToUninit (a.futPtr + 0x7d7#64) 8 ∗
        ptsToUninit (a.futPtr + 0x7df#64) 8 ∗ ptsToUninit (a.futPtr + 0x7e7#64) 1) := by
    rw [split_uninit (a.futPtr + 0x508#64) 0x160 0x180 0x2e0,
      show (a.futPtr + 0x508#64) + 0x160#64 = a.futPtr + 0x668#64 by bv_omega,
      split_uninit (a.futPtr + 0x668#64) 0x130 0x50 0x180,
      show (a.futPtr + 0x668#64) + 0x130#64 = a.futPtr + 0x798#64 by bv_omega,
      split_uninit (a.futPtr + 0x798#64) 0x10 64 0x50,
      show (a.futPtr + 0x798#64) + 0x10#64 = a.futPtr + 0x7a8#64 by bv_omega,
      split_uninit (a.futPtr + 0x7a8#64) 7 57 64,
      show (a.futPtr + 0x7a8#64) + 7#64 = a.futPtr + 0x7af#64 by bv_omega,
      split_uninit (a.futPtr + 0x7af#64) 8 49 57,
      show (a.futPtr + 0x7af#64) + 8#64 = a.futPtr + 0x7b7#64 by bv_omega,
      split_uninit (a.futPtr + 0x7b7#64) 8 41 49,
      show (a.futPtr + 0x7b7#64) + 8#64 = a.futPtr + 0x7bf#64 by bv_omega,
      split_uninit (a.futPtr + 0x7bf#64) 8 33 41,
      show (a.futPtr + 0x7bf#64) + 8#64 = a.futPtr + 0x7c7#64 by bv_omega,
      split_uninit (a.futPtr + 0x7c7#64) 8 25 33,
      show (a.futPtr + 0x7c7#64) + 8#64 = a.futPtr + 0x7cf#64 by bv_omega,
      split_uninit (a.futPtr + 0x7cf#64) 8 17 25,
      show (a.futPtr + 0x7cf#64) + 8#64 = a.futPtr + 0x7d7#64 by bv_omega,
      split_uninit (a.futPtr + 0x7d7#64) 8 9 17,
      show (a.futPtr + 0x7d7#64) + 8#64 = a.futPtr + 0x7df#64 by bv_omega,
      split_uninit (a.futPtr + 0x7df#64) 8 1 9,
      show (a.futPtr + 0x7df#64) + 8#64 = a.futPtr + 0x7e7#64 by bv_omega]
  -- Split stack staging slots inside spF + 0x3ff..0xc20
  have hsp3ff_sp : ptsToUninit (spF + 0x3ff#64) 0x821 =
      (ptsToUninit (spF + 0x3ff#64) 0x11 ∗
        ptsToUninit (spF + 0x410#64) 16 ∗ ptsToUninit (spF + 0x420#64) 32 ∗
        ptsToUninit (spF + 0x440#64) 16 ∗ ptsToUninit (spF + 0x450#64) 1 ∗
        ptsToUninit (spF + 0x451#64) 0x13f ∗
        ptsToUninit (spF + 0x590#64) 32 ∗ ptsToUninit (spF + 0x5b0#64) 0x120 ∗
        ptsToUninit (spF + 0x6d0#64) 32 ∗ ptsToUninit (spF + 0x6f0#64) 0x120 ∗
        ptsToUninit (spF + 0x810#64) 16 ∗ ptsToUninit (spF + 0x820#64) 16 ∗
        ptsToUninit (spF + 0x830#64) 0x130 ∗
        ptsToUninit (spF + 0x960#64) 32 ∗ ptsToUninit (spF + 0x980#64) 32 ∗
        ptsToUninit (spF + 0x9a0#64) 0x120 ∗
        ptsToUninit (spF + 0xac0#64) 32 ∗ ptsToUninit (spF + 0xae0#64) 32 ∗
        ptsToUninit (spF + 0xb00#64) 0x120) := by
    rw [split_uninit (spF + 0x3ff#64) 0x11 0x810 0x821,
      show (spF + 0x3ff#64) + 0x11#64 = spF + 0x410#64 by bv_omega,
      split_uninit (spF + 0x410#64) 16 0x800 0x810,
      show (spF + 0x410#64) + 16#64 = spF + 0x420#64 by bv_omega,
      split_uninit (spF + 0x420#64) 32 0x7e0 0x800,
      show (spF + 0x420#64) + 32#64 = spF + 0x440#64 by bv_omega,
      split_uninit (spF + 0x440#64) 16 0x7d0 0x7e0,
      show (spF + 0x440#64) + 16#64 = spF + 0x450#64 by bv_omega,
      split_uninit (spF + 0x450#64) 1 0x7cf 0x7d0,
      show (spF + 0x450#64) + 1#64 = spF + 0x451#64 by bv_omega,
      split_uninit (spF + 0x451#64) 0x13f 0x690 0x7cf,
      show (spF + 0x451#64) + 0x13f#64 = spF + 0x590#64 by bv_omega,
      split_uninit (spF + 0x590#64) 32 0x670 0x690,
      show (spF + 0x590#64) + 32#64 = spF + 0x5b0#64 by bv_omega,
      split_uninit (spF + 0x5b0#64) 0x120 0x550 0x670,
      show (spF + 0x5b0#64) + 0x120#64 = spF + 0x6d0#64 by bv_omega,
      split_uninit (spF + 0x6d0#64) 32 0x530 0x550,
      show (spF + 0x6d0#64) + 32#64 = spF + 0x6f0#64 by bv_omega,
      split_uninit (spF + 0x6f0#64) 0x120 0x410 0x530,
      show (spF + 0x6f0#64) + 0x120#64 = spF + 0x810#64 by bv_omega,
      split_uninit (spF + 0x810#64) 16 0x400 0x410,
      show (spF + 0x810#64) + 16#64 = spF + 0x820#64 by bv_omega,
      split_uninit (spF + 0x820#64) 16 0x3f0 0x400,
      show (spF + 0x820#64) + 16#64 = spF + 0x830#64 by bv_omega,
      split_uninit (spF + 0x830#64) 0x130 0x2c0 0x3f0,
      show (spF + 0x830#64) + 0x130#64 = spF + 0x960#64 by bv_omega,
      split_uninit (spF + 0x960#64) 32 0x2a0 0x2c0,
      show (spF + 0x960#64) + 32#64 = spF + 0x980#64 by bv_omega,
      split_uninit (spF + 0x980#64) 32 0x280 0x2a0,
      show (spF + 0x980#64) + 32#64 = spF + 0x9a0#64 by bv_omega,
      split_uninit (spF + 0x9a0#64) 0x120 0x160 0x280,
      show (spF + 0x9a0#64) + 0x120#64 = spF + 0xac0#64 by bv_omega,
      split_uninit (spF + 0xac0#64) 32 0x140 0x160,
      show (spF + 0xac0#64) + 32#64 = spF + 0xae0#64 by bv_omega,
      split_uninit (spF + 0xae0#64) 32 0x120 0x140,
      show (spF + 0xae0#64) + 32#64 = spF + 0xb00#64 by bv_omega]
  have hpb8 : (ptsToU64 (spF + 0xb8#64) .full wMid5 ∗ ptsToU64 (spF + 0xc0#64) .full wMid3) =
      ptsTo (spF + 0xb8#64) .full (leBytes64 wMid5 ++ leBytes64 wMid3) := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
      ptsToU64_pair_eq (spF + 0xb8#64) wMid5 wMid3
  sep_rw [Entails.of_eq hf508_sp]; sep_rw [Entails.of_eq hsp3ff_sp]; sep_rw [Entails.of_eq hpb8]
  refine reaches_materialize_uninit (a.futPtr + 0x7a8#64) 7 (by sep_frame; exact Entails.rfl)
    fun dst7 hdst7 => ?_
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, rfl⟩ := obtain_bytes7 hdst7
  dsimp only [Bug16PpiEnv]
  -- Window: b16Win10bcAtom (+0x10bc..+0x11b8)
  refine reaches_with_b16Sub b16Win10bcAtom 0x10bc 0 d.mdp_code d.no_veneers b16Win10bcAtom_ok rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode10 hven10 => ?_
  have _ := hcode10; have hvf8 := hven10 b16Win10bcAtom.id 0xf8; have _ := hvf8
  rw [regs_eq_of_fields rS
    { rS with
      sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr,
      x22 := wMid1, x24 := wMid4, x25 := spF + 0x3a0#64, x26 := a.futPtr + 0x3a0#64,
      x27 := a.cxPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hsp) (h19 := hx19) (h20 := hx20) (h22 := hx22) (h24 := hx24)
    (h25 := hx25) (h26 := hx26) (h27 := hx27) (h29 := hx29)]
  sym_steps to 0x64
  -- Fold first 32 bytes (ourIk) + skHead7 at a.futPtr + 0x7a8
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hfold1 hfold2 ⊢
  refine reaches_apply_sub hfold1
    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x7c
  -- Fold second 32 bytes (ourIdSk) at a.futPtr + 0x7c8
  rw [show BitVec.truncate 8 (BitVec.zeroExtend 64 a63) = a63 by bv_omega]
  refine reaches_apply_sub hfold2
    (by dsimp only [ptsToU64, ptsToU8]; sep_frame; exact Entails.rfl) ?_
  -- Expose raw bytes of ourSpkKp, pm.identityKey, pm.baseKey for SIMD loads
  dsimp only [KeyPairAt, IdentityKeyAt, PublicKeyAt, PrivateKeyAt]
  sym_open_inv as ⟨_, _, _, _, _, _⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hspk_p32 : ourSpkKp.publicKey.bytes.toList.length = 32 := ourSpkKp.publicKey.bytes.2
  have hspk_s32 : ourSpkKp.privateKey.bytes.toList.length = 32 := ourSpkKp.privateKey.bytes.2
  have hik_32 : ourIk.publicKey.bytes.toList.length = 32 := ourIk.publicKey.bytes.2
  have hsk_32 : ourIdSk.bytes.toList.length = 32 := ourIdSk.bytes.2
  have hpmik_32 : pm.identityKey.publicKey.bytes.toList.length = 32 := pm.identityKey.publicKey.bytes.2
  have hpmbk_32 : pm.baseKey.bytes.toList.length = 32 := pm.baseKey.bytes.2
  have _ := hspk_p32; have _ := hspk_s32; have _ := hik_32; have _ := hsk_32
  have _ := hpmik_32; have _ := hpmbk_32; have _ := hlKem
  sym_steps to 0xf8
  -- Re-wrap IdentityKeyAt (a.futPtr + 0x7a8), IdentityKeyAt (a.ctPtr + 0xc8), ProtocolAddressOwn
  have hik_wrap : ptsTo (a.futPtr + 0x7a8#64) .full ourIk.publicKey.bytes.toList ⊢
      IdentityKeyAt (a.futPtr + 0x7a8#64) .full ourIk := by
    unfold IdentityKeyAt PublicKeyAt; rw [pure_eq_emp (by bv_omega), emp_sepConj]; exact Entails.rfl
  have hpmik_wrap : ptsTo (a.ctPtr + 0xc8#64) dqCt pm.identityKey.publicKey.bytes.toList ⊢
      IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey := by
    unfold IdentityKeyAt PublicKeyAt; rw [pure_eq_emp (by bv_omega), emp_sepConj]; exact Entails.rfl
  refine reaches_apply_sub hik_wrap (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub hpmik_wrap (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (cliAddressOwn_to_protocolAddressOwn m.Block a.localAddrPtr dqL lName lDev)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨lDev32, hlDev32⟩
  refine reaches_apply_sub (cliAddressOwn_to_protocolAddressOwn m.Block a.remoteAddrPtr dqR rName rDev)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨rDev32, hrDev32⟩
  sym_call (liftB16SymOk b16Win10bcAtom 0x10bc
    (d.hp.identity_key_same_account_ok (a.futPtr + 0x7a8#64) a.localAddrPtr (a.ctPtr + 0xc8#64)
      a.remoteAddrPtr .full dqL dqCt dqR ourIk lName lDev32 pm.identityKey rName rDev32))
  sym_bind_regs rSa; have hcsSa := ‹CalleeSavedPreserved _ _›
  sym_open_inv as ⟨hsame_x0⟩
  have hsimdSa : SimdV10To15Eq rb0 rSa := simdV10To15Eq_upd (simdV10To15Eq_step hsimdS hcsSa)
  exit_b16_to ctx 0x11b8#64
  -- Restore CliAddressOwn, KeyPairAt (ourSpkKp), PublicKeyAt (pm.baseKey)
  refine reaches_apply_sub (hlDev32 ▸ protocolAddressOwn_to_cliAddressOwn m.Block a.localAddrPtr dqL lName lDev32)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (hrDev32 ▸ protocolAddressOwn_to_cliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev32)
    (by sep_frame; exact Entails.rfl) ?_
  have hspk_wrap : (ptsTo (a.futPtr + 0x3a8#64) .full ourSpkKp.publicKey.bytes.toList ∗
      ptsTo (a.futPtr + 0x3c8#64) .full ourSpkKp.privateKey.bytes.toList) ⊢
      KeyPairAt (a.futPtr + 0x3a8#64) .full ourSpkKp := by
    unfold KeyPairAt PublicKeyAt PrivateKeyAt
    simp only [BitVec.add_assoc, BitVec.reduceAdd, pure_eq_emp (by bv_omega : (a.futPtr + 936#64).toNat + 64 ≤ 2 ^ 64),
      pure_eq_emp (by bv_omega : (a.futPtr + 936#64).toNat + 32 ≤ 2 ^ 64),
      pure_eq_emp (by bv_omega : (a.futPtr + 968#64).toNat + 32 ≤ 2 ^ 64), emp_sepConj]
    exact Entails.rfl
  have hbk_wrap : ptsTo (a.ctPtr + 0xa8#64) dqCt pm.baseKey.bytes.toList ⊢
      PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey := by
    unfold PublicKeyAt; rw [pure_eq_emp (by bv_omega), emp_sepConj]; exact Entails.rfl
  refine reaches_apply_sub hspk_wrap (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub hbk_wrap (by sep_frame; exact Entails.rfl) ?_
  -- Forget a.futPtr[0x3e8..0x408], 0x4c0..0x501, 0x7a8..0x7e8
  refine reaches_forget_ptsTo_len (a.futPtr + 0x3e8#64) 32 hlKem (by sep_frame; exact Entails.rfl) ?_
  dsimp only [ptsToU128]
  refine reaches_forget_ptsTo_len (a.futPtr + 0x4c0#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (a.futPtr + 0x4d0#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (a.futPtr + 0x4e0#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (a.futPtr + 0x4f0#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u8 (a.futPtr + 0x500#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x4a0#64) 0x20 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x4a0#64) 0x30 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x4a0#64) 0x40 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x4a0#64) 0x50 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x4a0#64) 0x60 1 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  have hik_unwrap : IdentityKeyAt (a.futPtr + 0x7a8#64) .full ourIk ⊢
      ptsTo (a.futPtr + 0x7a8#64) .full ourIk.publicKey.bytes.toList := by
    unfold IdentityKeyAt PublicKeyAt; exact pure_sepConj_elim_left fun _ => Entails.rfl
  refine reaches_apply_sub hik_unwrap (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (a.futPtr + 0x7a8#64) 32 hik_32 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (a.futPtr + 0x7c8#64) 32 hsk_32 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x798#64) 0x10 32 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x798#64) 0x30 32 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  -- Split a.futPtr + 0x668..0x798 (0x130 B) for RecipientParamsOwn writes
  have h668_sp : ptsToUninit (a.futPtr + 0x668#64) 0x130 =
      (ptsToUninit (a.futPtr + 0x668#64) 32 ∗ ptsToUninit (a.futPtr + 0x688#64) 32 ∗
        ptsToUninit (a.futPtr + 0x6a8#64) 32 ∗ ptsToUninit (a.futPtr + 0x6c8#64) 32 ∗
        ptsToUninit (a.futPtr + 0x6e8#64) 32 ∗ ptsToUninit (a.futPtr + 0x708#64) 32 ∗
        ptsToUninit (a.futPtr + 0x728#64) 32 ∗ ptsToUninit (a.futPtr + 0x748#64) 8 ∗
        ptsToUninit (a.futPtr + 0x750#64) 16 ∗ ptsToUninit (a.futPtr + 0x760#64) 16 ∗
        ptsToUninit (a.futPtr + 0x770#64) 16 ∗ ptsToUninit (a.futPtr + 0x780#64) 16 ∗
        ptsToUninit (a.futPtr + 0x790#64) 1 ∗ ptsToUninit (a.futPtr + 0x791#64) 1 ∗
        ptsToUninit (a.futPtr + 0x792#64) 6) := by
    rw [split_uninit (a.futPtr + 0x668#64) 32 272 0x130, show (a.futPtr + 0x668#64) + 32#64 = a.futPtr + 0x688#64 by bv_omega,
      split_uninit (a.futPtr + 0x688#64) 32 240 272, show (a.futPtr + 0x688#64) + 32#64 = a.futPtr + 0x6a8#64 by bv_omega,
      split_uninit (a.futPtr + 0x6a8#64) 32 208 240, show (a.futPtr + 0x6a8#64) + 32#64 = a.futPtr + 0x6c8#64 by bv_omega,
      split_uninit (a.futPtr + 0x6c8#64) 32 176 208, show (a.futPtr + 0x6c8#64) + 32#64 = a.futPtr + 0x6e8#64 by bv_omega,
      split_uninit (a.futPtr + 0x6e8#64) 32 144 176, show (a.futPtr + 0x6e8#64) + 32#64 = a.futPtr + 0x708#64 by bv_omega,
      split_uninit (a.futPtr + 0x708#64) 32 112 144, show (a.futPtr + 0x708#64) + 32#64 = a.futPtr + 0x728#64 by bv_omega,
      split_uninit (a.futPtr + 0x728#64) 32 80 112, show (a.futPtr + 0x728#64) + 32#64 = a.futPtr + 0x748#64 by bv_omega,
      split_uninit (a.futPtr + 0x748#64) 8 72 80, show (a.futPtr + 0x748#64) + 8#64 = a.futPtr + 0x750#64 by bv_omega,
      split_uninit (a.futPtr + 0x750#64) 16 56 72, show (a.futPtr + 0x750#64) + 16#64 = a.futPtr + 0x760#64 by bv_omega,
      split_uninit (a.futPtr + 0x760#64) 16 40 56, show (a.futPtr + 0x760#64) + 16#64 = a.futPtr + 0x770#64 by bv_omega,
      split_uninit (a.futPtr + 0x770#64) 16 24 40, show (a.futPtr + 0x770#64) + 16#64 = a.futPtr + 0x780#64 by bv_omega,
      split_uninit (a.futPtr + 0x780#64) 16 8 24, show (a.futPtr + 0x780#64) + 16#64 = a.futPtr + 0x790#64 by bv_omega,
      split_uninit (a.futPtr + 0x790#64) 1 7 8, show (a.futPtr + 0x790#64) + 1#64 = a.futPtr + 0x791#64 by bv_omega,
      split_uninit (a.futPtr + 0x791#64) 1 6 7, show (a.futPtr + 0x791#64) + 1#64 = a.futPtr + 0x792#64 by bv_omega]
  sep_rw [Entails.of_eq h668_sp]
  refine reaches_materialize_uninit (a.futPtr + 0x792#64) 6 (by sep_frame; exact Entails.rfl)
    fun pad6 hl6 => ?_
  -- Window: b16Win11b8Atom (+0x11b8..+0x1240)
  refine reaches_with_b16Sub b16Win11b8Atom 0x11b8 0 d.mdp_code d.no_veneers b16Win11b8Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode11 _ => ?_
  have _ := hcode11
  rw [regs_eq_of_fields rSa
    { rSa with
      sp := spF,
      x0 := if isSameAccountBool ourIk lName pm.identityKey rName then 1#64 else 0#64,
      x19 := a.futPtr, x20 := a.pollSretPtr, x21 := a.ctPtr + 0x90#64,
      x22 := spF + 0x960#64, x23 := a.futPtr + 0x3a8#64, x24 := spF + 0xac0#64,
      x25 := spF + 0x3a0#64, x26 := a.futPtr + 0x3a0#64, x29 := rb0.sp - 0x60#64 }
    (hsp := by simp only [rSa]) (h0 := by simp only [rSa, hsame_x0])
    (h19 := by simp only [rSa]) (h20 := by simp only [rSa])
    (h21 := by simp only [rSa]) (h22 := by simp only [rSa])
    (h23 := by simp only [rSa]) (h24 := by simp only [rSa])
    (h25 := by simp only [rSa]) (h26 := by simp only [rSa])
    (h29 := by simp only [rSa])]
  -- Normalize staged bytes on stack to clean 32-byte lists before SIMD reads
  simp only [readSlice_0_32 hik_32, leBytes128_pair32_eq hik_32, leBytes128_pair32_eq hsk_32,
    leBytes128_pair32_eq hspk_p32, leBytes128_pair32_eq hspk_s32,
    leBytes128_pair32_eq hlKem, leBytes128_readSlice16_pair hpmik_32,
    trunc8_zext64, show BitVec.truncate 8 0#64 = 0#8 by decide]
  sym_steps to 0x88; sym_bind_regs rBob
  exit_b16_to ctx 0x1240#64
  simp only [leBytes128_pair32_eq hik_32, leBytes128_pair32_eq hsk_32,
    leBytes128_pair32_eq hspk_p32, leBytes128_pair32_eq hspk_s32,
    leBytes128_pair32_eq hlKem, leBytes128_pair32_eq hpmik_32,
    leBytes128_readSlice16_pair hpmbk_32, trunc8_zext64]
  have hopk_dst := (split_ptsTo65_qwords4_u8 (a.futPtr + 0x750#64) hlOpk).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hopk_dst
  dsimp only [ptsToU128, ptsToU8] at hopk_dst
  sep_rw [Entails.of_eq hopk_dst]
  refine reaches_apply_sub (sepImp_mp_swap (ptsTo (a.futPtr + 0x728#64) .full kemBs)
      (KemKeyPairOwn m.Block (a.futPtr + 0x728#64) .full kpkPub kpkSec))
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (sepImp_mp_swap (ptsTo (a.futPtr + 0x750#64) .full opkBs)
      (OptKeyPairAt (a.futPtr + 0x750#64) .full none))
    (by sep_frame; exact Entails.rfl) ?_
  have hpack_rp := pack_recipientParams m.Block (a.futPtr + 0x10#64) a.ctPtr
    ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kpkPub kpkSec none
    (isSameAccountBool ourIk lName pm.identityKey rName) pad6 (by bv_omega) hl6
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_rp
  refine reaches_apply_sub hpack_rp
    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  -- Forget all stack temporaries back to clean spF layout
  have hp78 : ptsTo (spF + 0x78#64) .full (leBytes64 wMid0 ++ leBytes64 (a.futPtr + 0x3a8#64)) =
      (ptsToU64 (spF + 0x78#64) .full wMid0 ∗ ptsToU64 (spF + 0x80#64) .full (a.futPtr + 0x3a8#64)) := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
      (ptsToU64_pair_eq (spF + 0x78#64) wMid0 (a.futPtr + 0x3a8#64)).symm
  sep_rw [Entails.of_eq hp78]; sep_rw [Entails.of_eq hpb8.symm]
  refine reaches_forget_u64 (spF + 0x78#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x98#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xb8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xc0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x3f8#64) 7 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x410#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (spF + 0x420#64) 32 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo_len (spF + 0x440#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u8 (spF + 0x450#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x590#64) 32 hlKem (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x6d0#64) 32 hpmik_32 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x810#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x820#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x960#64) 32 hik_32 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x980#64) 32 hsk_32 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0xac0#64) 32 hspk_p32 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0xae0#64) 32 hspk_s32 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xc20#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u8 (spF + 0xc28#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x78 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x88#64) 0x10 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  sep_rw [Entails.of_eq hsp3ff_sp.symm]
  refine reaches_merge_uninit (spF + 0xb8#64) 8 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0xb8#64) 16 0x330 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0xb8#64) 0x340 7 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0xb8#64) 0x347 0x821 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0xb8#64) 0xb68 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0xb8#64) 0xb70 1 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0xb8#64) 0xb71 0x77 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  simp only [Nat.reduceAdd]
  exact Reaches.mono_pre (by dsimp only [Bug16PpiEnv, spF, ptsToU64, ptsToU8, IdentityKeyAt, PublicKeyAt]; sep_perm)
    (hk rBob rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimdSa))

/-! ## 3. Phase 2a: `get_identity_key_pair = Ok` + `initialize_bob_session = Ok` (`+0x36e8 → +0x1244`) -/

set_option maxHeartbeats 800000 in
/-- Steps `+0x36e8 → +0x1244`: `get_identity_key_pair = Ok`, stages `RecipientParamsOwn`, and
runs `initialize_bob_session = Ok(bobSd0)` (with `Kyber1024DecapsTerminates kpkSec`). -/
theorem b16_phase2a_id_kp_and_bob_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Frame : SepProp}
    (d : Bug16MdpDeps pl ctx m F K pops sops abortPre) (a : MdpFrontArgs)
    {rb0 r4 : MachineRegs} {rem pa4 sa4 : Nat} {dqCt dqL dqR dqIdOwn dqFs : Dfrac}
    {entries : FsPath → Option FsEntry} {chIdOwn : DirChanges}
    {lName rName : List (BitVec 8)} {lDev rDev : BitVec 8}
    {pm : PreKeySignalMessage} {kp : KyberPayload} {innerAddrs : Option (List (BitVec 8))}
    {ourIk : IdentityKey} {ourIdSk : PrivateKey} {ourSpkKp : KeyPair}
    {kpkPub kpkSec : List (BitVec 8)} {bobSd0 : ProtoSessionData}
    {post : BitVec 64 → SepProp}
    (ha : Bug16MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3344 ≤ rb0.sp.toNat)
    (hrem : 1184 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack + pops.callStack ≤ rem)
    (hpa4 : mallocPhysCost 16 + sops.keyPollPhys + pops.callPhys ≤ pa4)
    (hsa4 : mallocSlotsCost 16 + sops.keyPollSlots + pops.callSlots ≤ sa4)
    (hv_id : DirValidRead entries [] chIdOwn idKeyPairFileBytes)
    (hid_eval : evalGetIdentityKeyPair entries chIdOwn = some (ourIk, ourIdSk))
    (hkp : pm.kyberPayload = some kp)
    (hallowMlKem : pops.allowMlKem)
    (hdecTerm : Kyber1024DecapsTerminates kpkSec)
    (hbobPre : pops.bobPre ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kp.ciphertext none)
    (hbobOk : pops.bobEval ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kpkPub kpkSec
      kp.ciphertext none (isSameAccountBool ourIk lName pm.identityKey rName) ourSpkKp = .ok bobSd0)
    (hsp : r4.sp = rb0.sp - 0xd10#64) (hx8 : r4.x8 = 0#64) (hx19 : r4.x19 = a.futPtr)
    (hx20 : r4.x20 = a.pollSretPtr) (hx23 : r4.x23 = a.futPtr + 0x502#64)
    (hx25 : r4.x25 = (rb0.sp - 0xd10#64) + 0x3a0#64) (hx26 : r4.x26 = a.futPtr + 0x3a0#64)
    (hx27 : r4.x27 = a.cxPtr) (hx29 : r4.x29 = rb0.sp - 0x60#64)
    (hsimd4 : SimdV10To15Eq rb0 r4)
    (hk : ∀ pa5 sa5 (r5 : MachineRegs),
      pa4 - (mallocPhysCost 16 + sops.keyPollPhys + pops.callPhys) ≤ pa5 →
      sa4 - (mallocSlotsCost 16 + sops.keyPollSlots + pops.callSlots) ≤ sa5 →
      r5.sp = rb0.sp - 0xd10#64 → r5.x19 = a.futPtr → r5.x20 = a.pollSretPtr →
      r5.x25 = (rb0.sp - 0xd10#64) + 0x3a0#64 → r5.x26 = a.futPtr + 0x3a0#64 →
      r5.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 r5 →
      let spF := rb0.sp - 0xd10#64
      Reaches onExit (pl.atomAddr bug16MdpClosureAtom.id + 0x1244#64)
        (ctx ∗ regsOwn r5 ∗ StackBelow spF rem ∗
          Bug16PpiEnv pl a ∗
          KeyPairAt (a.futPtr + 0x3a8#64) .full ourSpkKp ∗
          ptsToUninit (a.futPtr + 0x3e8#64) 0x20 ∗
          ptsToU64 (a.futPtr + 0x498#64) .full (a.ctPtr + 0x90#64) ∗
          ptsToUninit (a.futPtr + 0x4a0#64) 0x61 ∗
          ptsToU8 (a.futPtr + 0x501#64) .full 0#8 ∗
          ptsToU8 (a.futPtr + 0x502#64) .full 0#8 ∗
          ptsToUninit (a.futPtr + 0x503#64) 5 ∗
          ptsToUninit (a.futPtr + 0x508#64) 0x160 ∗
          ptsToUninit (a.futPtr + 0x668#64) 0xc0 ∗
          KemKeyPairOwn m.Block (a.futPtr + 0x728#64) .full kpkPub kpkSec ∗
          ptsToUninit (a.futPtr + 0x748#64) 0xa0 ∗
          ptsToUninit spF 0x80 ∗
          ptsToU64 (spF + 0x80#64) .full (a.futPtr + 0x3a8#64) ∗
          ptsToUninit (spF + 0x88#64) 0x18 ∗
          ptsToU64 (spF + 0xa0#64) .full a.pollSretPtr ∗
          ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x502#64) ∗
          ptsToU64 (spF + 0xb0#64) .full a.cxPtr ∗
          ptsToUninit (spF + 0xb8#64) 0x358 ∗
          SessionStructureOwn m.Block (spF + 0x410#64) .full bobSd0 ∗
          ptsToUninit (spF + 0x568#64) 0x738 ∗
          CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
          CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗
          fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa5 sa5 ∗ Frame) post) :
    let spF := rb0.sp - 0xd10#64
    Reaches onExit (pl.atomAddr bug16MdpClosureAtom.id + 0x36e8#64)
      (ctx ∗ regsOwn r4 ∗ StackBelow spF rem ∗
        Bug16PpiEnv pl a ∗
        KeyPairAt (a.futPtr + 0x3a8#64) .full ourSpkKp ∗
        KemKeyPairOwn m.Block (a.futPtr + 0x3e8#64) .full kpkPub kpkSec ∗
        ptsToU64 (a.futPtr + 0x498#64) .full (a.ctPtr + 0x90#64) ∗
        ptsToUninit (a.futPtr + 0x4a0#64) 0x61 ∗
        ptsToU8 (a.futPtr + 0x501#64) .full 1#8 ∗
        ptsToU8 (a.futPtr + 0x502#64) .full 0#8 ∗
        ptsToUninit (a.futPtr + 0x503#64) 0x2e5 ∗
        ptsToUninit spF 0x80 ∗
        ptsToU64 (spF + 0x80#64) .full (a.futPtr + 0x3a8#64) ∗
        ptsToUninit (spF + 0x88#64) 0x18 ∗
        ptsToU64 (spF + 0xa0#64) .full a.pollSretPtr ∗
        ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x502#64) ∗
        ptsToU64 (spF + 0xb0#64) .full a.cxPtr ∗
        ptsToUninit (spF + 0xb8#64) 0xbe8 ∗
        CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗
        fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa4 sa4 ∗ Frame) post := by
  dsimp only; let spF := rb0.sp - 0xd10#64
  have hfut_lt : a.futPtr.toNat + 0x7e8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_lt : spF.toNat + 0xca0 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h410_al : (spF + 0x410#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h410_344 : (spF + 0x410#64).toNat + 344 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have h410_72 : (spF + 0x410#64).toNat + 72 ≤ 2 ^ 64 := by omega
  have hid_80 : a.identityStorePtr.toNat + 80 ≤ 2 ^ 64 := by
    dsimp only [Bug16MdpArgsValid] at ha; omega
  -- Split future & stack regions for id_kp poll & staging
  have hf4a0_sp : ptsToUninit (a.futPtr + 0x4a0#64) 0x61 =
      (ptsToUninit (a.futPtr + 0x4a0#64) 0x20 ∗ ptsToUninit (a.futPtr + 0x4c0#64) 1 ∗
        ptsToUninit (a.futPtr + 0x4c1#64) 0x40) := by
    rw [split_uninit (a.futPtr + 0x4a0#64) 0x20 0x41 0x61,
      show (a.futPtr + 0x4a0#64) + 0x20#64 = a.futPtr + 0x4c0#64 by bv_omega,
      split_uninit (a.futPtr + 0x4c0#64) 1 0x40 0x41,
      show (a.futPtr + 0x4c0#64) + 1#64 = a.futPtr + 0x4c1#64 by bv_omega]
  have hf503_sp : ptsToUninit (a.futPtr + 0x503#64) 0x2e5 =
      (ptsToUninit (a.futPtr + 0x503#64) 5 ∗ ptsToUninit (a.futPtr + 0x508#64) 8 ∗
        ptsToUninit (a.futPtr + 0x510#64) 8 ∗ ptsToUninit (a.futPtr + 0x518#64) 0x2d0) := by
    rw [split_uninit (a.futPtr + 0x503#64) 5 0x2e0 0x2e5,
      show (a.futPtr + 0x503#64) + 5#64 = a.futPtr + 0x508#64 by bv_omega,
      split_uninit (a.futPtr + 0x508#64) 8 0x2d8 0x2e0,
      show (a.futPtr + 0x508#64) + 8#64 = a.futPtr + 0x510#64 by bv_omega,
      split_uninit (a.futPtr + 0x510#64) 8 0x2d0 0x2d8,
      show (a.futPtr + 0x510#64) + 8#64 = a.futPtr + 0x518#64 by bv_omega]
  have hsp0_sp : ptsToUninit spF 0x80 = (ptsToUninit spF 0x78 ∗ ptsToUninit (spF + 0x78#64) 8) := by
    rw [split_uninit spF 0x78 8 0x80]
  have hsp88_sp : ptsToUninit (spF + 0x88#64) 0x18 =
      (ptsToUninit (spF + 0x88#64) 0x10 ∗ ptsToUninit (spF + 0x98#64) 8) := by
    rw [split_uninit (spF + 0x88#64) 0x10 8 0x18,
      show (spF + 0x88#64) + 0x10#64 = spF + 0x98#64 by bv_omega]
  have hspb8_sp : ptsToUninit (spF + 0xb8#64) 0xbe8 =
      (ptsToUninit (spF + 0xb8#64) 8 ∗ ptsToUninit (spF + 0xc0#64) 8 ∗
        ptsToUninit (spF + 0xc8#64) 0x330 ∗ ptsToUninit (spF + 0x3f8#64) 7 ∗
        ptsToUninit (spF + 0x3ff#64) 0x11 ∗ ptsToUninit (spF + 0x410#64) 72 ∗
        ptsToUninit (spF + 0x458#64) 0x7c8 ∗ ptsToUninit (spF + 0xc20#64) 8 ∗
        ptsToUninit (spF + 0xc28#64) 1 ∗ ptsToUninit (spF + 0xc29#64) 0x77) := by
    rw [split_uninit (spF + 0xb8#64) 8 0xbe0 0xbe8,
      show (spF + 0xb8#64) + 8#64 = spF + 0xc0#64 by bv_omega,
      split_uninit (spF + 0xc0#64) 8 0xbd8 0xbe0,
      show (spF + 0xc0#64) + 8#64 = spF + 0xc8#64 by bv_omega,
      split_uninit (spF + 0xc8#64) 0x330 0x8a8 0xbd8,
      show (spF + 0xc8#64) + 0x330#64 = spF + 0x3f8#64 by bv_omega,
      split_uninit (spF + 0x3f8#64) 7 0x8a1 0x8a8,
      show (spF + 0x3f8#64) + 7#64 = spF + 0x3ff#64 by bv_omega,
      split_uninit (spF + 0x3ff#64) 0x11 0x890 0x8a1,
      show (spF + 0x3ff#64) + 0x11#64 = spF + 0x410#64 by bv_omega,
      split_uninit (spF + 0x410#64) 72 0x848 0x890,
      show (spF + 0x410#64) + 72#64 = spF + 0x458#64 by bv_omega,
      split_uninit (spF + 0x458#64) 0x7c8 0x80 0x848,
      show (spF + 0x458#64) + 0x7c8#64 = spF + 0xc20#64 by bv_omega,
      split_uninit (spF + 0xc20#64) 8 0x78 0x80,
      show (spF + 0xc20#64) + 8#64 = spF + 0xc28#64 by bv_omega,
      split_uninit (spF + 0xc28#64) 1 0x77 0x78,
      show (spF + 0xc28#64) + 1#64 = spF + 0xc29#64 by bv_omega]
  sep_rw [Entails.of_eq hf4a0_sp]; sep_rw [Entails.of_eq hf503_sp]
  sep_rw [Entails.of_eq hsp0_sp]; sep_rw [Entails.of_eq hsp88_sp]; sep_rw [Entails.of_eq hspb8_sp]
  -- Window 1: b16Win36e8Atom (+0x36e8..+0x36f0 -> +0x3744)
  refine reaches_with_b16Sub b16Win36e8Atom 0x36e8 0 d.mdp_code d.no_veneers b16Win36e8Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode36 _ => ?_
  have _ := hcode36
  rw [regs_eq_of_fields r4
    { r4 with
      sp := spF, x8 := 0#64, x19 := a.futPtr, x20 := a.pollSretPtr,
      x23 := a.futPtr + 0x502#64, x25 := spF + 0x3a0#64, x26 := a.futPtr + 0x3a0#64,
      x27 := a.cxPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hsp) (h8 := hx8) (h19 := hx19) (h20 := hx20) (h23 := hx23)
    (h25 := hx25) (h26 := hx26) (h27 := hx27) (h29 := hx29)]
  sym_steps; sym_bind_regs r37
  exit_b16_to ctx 0x3744#64
  -- Window 2: b16Win3744Atom (+0x3744..+0x376c -> +0x0778)
  refine reaches_pers_extract d.vt_id_kp (hk := ?_)
  dsimp only [Bug16PpiEnv]
  refine reaches_with_b16Sub b16Win3744Atom 0x3744 0 d.mdp_code d.no_veneers b16Win3744Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode37 _ => ?_
  have _ := hcode37
  sym_steps to 0x18; sym_step; sym_bind_regs rCallId
  have hsimdCI : SimdV10To15Eq rb0 rCallId := simdV10To15Eq_upd (simdV10To15Eq_upd hsimd4)
  refine reaches_blr_call (rb := rCallId) (cap := rem)
    (nextPc := (shiftAtomPl pl bug16MdpClosureAtom.id b16Win3744Atom.id 0x3744).atomAddr
      b16Win3744Atom.id + 0x1c#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _) (d.get_id_kp_ok a.identityStorePtr pa4 sa4))
    hspF_al rfl (by dsimp [getIdentityKeyPairSpec, boxed16SelfTraitSpec]; omega)
    (by dsimp only [getIdentityKeyPairSpec, boxed16SelfTraitSpec]
        rw [pure_eq_emp ⟨rfl, by omega, by omega⟩, emp_sepConj]; sep_frame; exact Entails.rfl)
    fun rId hcsId => ?_
  dsimp only [getIdentityKeyPairSpec, boxed16SelfTraitSpec]; sym_open_inv as ⟨hvt_id⟩
  have hsimdId : SimdV10To15Eq rb0 rId := simdV10To15Eq_step hsimdCI hcsId
  rw [regs_eq_of_fields rId
    { rId with
      sp := spF, x1 := pl.atomAddr getIdentityKeyPairFutVtAtom.id,
      x19 := a.futPtr, x20 := a.pollSretPtr, x21 := a.futPtr + 0x3a8#64,
      x23 := a.futPtr + 0x502#64, x25 := spF + 0x3a0#64, x26 := a.futPtr + 0x3a0#64,
      x27 := a.cxPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsId.sp_eq) (h1 := hvt_id) (h19 := hcsId.x19_eq) (h20 := hcsId.x20_eq)
    (h21 := hcsId.x21_eq) (h23 := hcsId.x23_eq) (h25 := hcsId.x25_eq) (h26 := hcsId.x26_eq)
    (h27 := hcsId.x27_eq) (h29 := hcsId.x29_eq)]
  sym_steps; sym_bind_regs r778
  exit_b16_to ctx 0x0778#64
  -- Window 3: b16Win0778Atom (+0x0778..+0x0794 -> +0x0a58)
  refine reaches_with_fut_vt d.vt_get_id_kp (hk := ?_)
  refine reaches_with_b16Sub b16Win0778Atom 0x778 0 d.mdp_code d.no_veneers b16Win0778Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode77 _ => ?_
  have _ := hcode77
  sym_steps to 0x0c; sym_step; sym_bind_regs rCallIP
  have hsimdCIP : SimdV10To15Eq rb0 rCallIP := simdV10To15Eq_upd (simdV10To15Eq_upd hsimdId)
  refine reaches_blr_call (rb := rCallIP) (cap := rem)
    (nextPc := (shiftAtomPl pl bug16MdpClosureAtom.id b16Win0778Atom.id 0x778).atomAddr
      b16Win0778Atom.id + 0x10#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (d.poll_get_id_kp_ok (spF + 0x410#64) rId.x0 a.identityStorePtr dqIdOwn dqFs entries chIdOwn
        (pa4 - mallocPhysCost 16) (sa4 - mallocSlotsCost 16)))
    hspF_al rfl (by dsimp [getIdentityKeyPairPollSpec]; omega)
    (by dsimp only [getIdentityKeyPairPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h410_al, h410_72, hv_id, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun rIP hcsIP => ?_
  dsimp only [getIdentityKeyPairPollSpec]; sym_open_inv as ⟨paI, saI, hpaI, hsaI⟩
  rw [hid_eval]; dsimp only [PollReadyIdentityKeyPairResultOwn]; sym_open_inv as ⟨pad7Id, _, hl7Id⟩
  have hsimdIP : SimdV10To15Eq rb0 rIP := simdV10To15Eq_step hsimdCIP hcsIP
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, skHead7, wMid0, wMid1, wMid2, wMid3, wMid4, wMid5, w55, a63,
      hsp_id, hfold1, hfold2⟩ := split_id_kp_sret_1 (spF + 0x410#64) (a.futPtr + 0x7a8#64) ourIk ourIdSk
  refine reaches_apply_sub hsp_id (by sep_frame; exact Entails.rfl) ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [regs_eq_of_fields rIP
    { rIP with
      sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := a.futPtr + 0x3a8#64,
      x23 := a.futPtr + 0x502#64, x25 := spF + 0x3a0#64, x26 := a.futPtr + 0x3a0#64,
      x27 := a.cxPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsIP.sp_eq) (h19 := hcsIP.x19_eq) (h20 := hcsIP.x20_eq) (h21 := hcsIP.x21_eq)
    (h23 := hcsIP.x23_eq) (h25 := hcsIP.x25_eq) (h26 := hcsIP.x26_eq) (h27 := hcsIP.x27_eq)
    (h29 := hcsIP.x29_eq)]
  sym_steps; sym_bind_regs rA58
  exit_b16_to ctx 0x0a58#64
  -- Window 4: b16Win0a58Atom (+0x0a58..+0x0ad0 -> +0x10bc)
  refine reaches_with_fut_vt d.vt_get_id_kp (hk := ?_)
  refine reaches_bupd_sub (boxedFut16Self_to_raw m.Block rId.x0 a.identityStorePtr 1#8)
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨hif_ne, hif_al, hif_lt⟩
  refine reaches_materialize_uninit (spF + 0x3f8#64) 7 (by sep_frame; exact Entails.rfl)
    fun u7 hu7 => ?_
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, rfl⟩ := obtain_bytes7 hu7
  refine reaches_forget_u64 (spF + 0x80#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x78#64) 8 8 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xb0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0xb0#64) 8 8 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_with_b16Sub b16Win0a58Atom 0xa58 0 d.mdp_code d.no_veneers b16Win0a58Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcodeA hvenA => ?_
  have _ := hcodeA; have hv70 := hvenA b16Win0a58Atom.id 0x70; have _ := hv70
  have hsp_c28 : spF + 0xc28#64 = rb0.sp - 0x60#64 - 0x88#64 := by dsimp only [spF]; bv_omega
  have hsp_c20 : spF + 0xc20#64 = rb0.sp - 0x60#64 - 0x90#64 := by dsimp only [spF]; bv_omega
  rw [hsp_c28, hsp_c20]
  sym_steps to 0x54; sym_bind_regs rPreID
  refine b16_drop_fut_noop ctx b16Win0a58Atom 0xa58 rPreID spF rem
    (pcEnd := (shiftAtomPl pl bug16MdpClosureAtom.id b16Win0a58Atom.id 0xa58).atomAddr
      b16Win0a58Atom.id + 0x60#64)
    (by sep_frame; exact Entails.rfl)
    (fun [_] => by
      sym_branch hdz
      · sym_bind_regs rD0; refine Reaches.mono_pre ?_ (Reaches.refl _ _ _)
        refine Entails.trans ?_ (sepExists_intro _ rD0)
        exact pure_sepConj_intro_left cs_of_fields
          (Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_elim_left _ _))
      · sym_steps; sym_step; sym_bind_regs rCD
        exact reaches_blr_call (rb := rCD) (cap := rem)
          (nextPc := (shiftAtomPl pl bug16MdpClosureAtom.id b16Win0a58Atom.id 0xa58).atomAddr
            b16Win0a58Atom.id + 0x60#64)
          (AbiCallOk.mono_ctx (sepConj_elim_right _ _) d.noop_drop_ok)
          hspF_al rfl (by dsimp [noopRetSpec]; omega)
          (by dsimp only [noopRetSpec]; sep_frame; exact Entails.rfl)
          fun rD1 hcsD1 => by
            refine Reaches.mono_pre ?_ (Reaches.refl _ _ _)
            refine Entails.trans ?_ (sepExists_intro _ rD1)
            exact pure_sepConj_intro_left (CalleeSavedPreserved.trans cs_of_fields hcsD1)
              (Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_elim_left _ _)))
    fun rID hcsID => ?_
  have hsimdID : SimdV10To15Eq rb0 rID :=
    simdV10To15Eq_step (simdV10To15Eq_upd (simdV10To15Eq_upd hsimdIP)) hcsID
  rw [regs_eq_of_fields rID
    { rID with
      sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr,
      x21 := rId.x0, x22 := wMid1, x23 := pl.atomAddr getIdentityKeyPairFutVtAtom.id,
      x24 := wMid4, x25 := spF + 0x3a0#64, x26 := a.futPtr + 0x3a0#64,
      x27 := a.cxPtr, x28 := 0#64, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsID.sp_eq) (h19 := hcsID.x19_eq) (h20 := hcsID.x20_eq) (h21 := hcsID.x21_eq)
    (h22 := hcsID.x22_eq) (h23 := hcsID.x23_eq) (h24 := hcsID.x24_eq) (h25 := hcsID.x25_eq)
    (h26 := hcsID.x26_eq) (h27 := hcsID.x27_eq) (h28 := hcsID.x28_eq) (h29 := hcsID.x29_eq)]
  sym_steps
  sym_call (liftB16SymOk b16Win0a58Atom 0xa58 (d.dealloc_ok rId.x0 16 paI saI))
  sym_bind_regs rIF; have hcsIF := ‹CalleeSavedPreserved _ _›
  have hsimdIF : SimdV10To15Eq rb0 rIF := simdV10To15Eq_upd (simdV10To15Eq_step hsimdID hcsIF)
  sym_steps; sym_bind_regs r10bc
  exit_b16_to ctx 0x10bc#64
  -- Forget idKp sret (spF + 0x410..0x458) & futPtr[0x508..0x518]
  refine reaches_forget_u64 (a.futPtr + 0x508#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x510#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x508#64) 8 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x508#64) 16 0x2d0 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x410#64) 8 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x418#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x420#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x428#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x430#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x438#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x440#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x448#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u8 (spF + 0x450#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x451#64) 7 hl7Id (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x410#64) 8 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x410#64) 16 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x410#64) 24 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x410#64) 32 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x410#64) 40 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x410#64) 48 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x410#64) 56 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x410#64) 64 1 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x410#64) 65 7 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x3ff#64) 0x11 72 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x3ff#64) 0x59 0x7c8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  have hpb0_sp : ptsTo (spF + 0xb0#64) .full (leBytes64 a.cxPtr ++ leBytes64 wMid5) =
      (ptsToU64 (spF + 0xb0#64) .full a.cxPtr ∗ ptsToU64 (spF + 0xb8#64) .full wMid5) := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (ptsToU64_pair_eq (spF + 0xb0#64) a.cxPtr wMid5).symm
  sep_rw [Entails.of_eq hpb0_sp]
  rw [← hsp_c28, ← hsp_c20,
    show BitVec.truncate 8 (BitVec.zeroExtend 64 a63) = a63 by bv_omega,
    show BitVec.truncate 8 0#64 = 0#8 by decide,
    b16_writeSlice7_reconstruct]
  simp only [Nat.reduceAdd]
  -- Delegate +0x10bc..+0x1240 to b16_stage_bob_10bc_ok
  refine Reaches.mono_pre (by dsimp only [Bug16PpiEnv, spF, ptsToU64, ptsToU8]; sep_frame; exact Entails.rfl)
    (b16_stage_bob_10bc_ok m d a ha hsp0 hf_le (by omega) hkp hfold1 hfold2
      rfl rfl rfl rfl rfl rfl rfl rfl rfl hsimdIF fun rBob
      hspB hx0B hx1B hx8B hx19B hx20B hx25B hx26B hx29B hsimdBob => ?_)
  dsimp only
  -- Split spF + 0xb8..0xca0 for initialize_bob_session sret (344 B at spF + 0x410)
  have hspb8_bob : ptsToUninit (spF + 0xb8#64) 0xbe8 =
      (ptsToUninit (spF + 0xb8#64) 0x358 ∗ ptsToUninit (spF + 0x410#64) 344 ∗
        ptsToUninit (spF + 0x568#64) 0x738) := by
    rw [split_uninit (spF + 0xb8#64) 0x358 0x890 0xbe8,
      show (spF + 0xb8#64) + 0x358#64 = spF + 0x410#64 by bv_omega,
      split_uninit (spF + 0x410#64) 344 0x738 0x890,
      show (spF + 0x410#64) + 344#64 = spF + 0x568#64 by bv_omega]
  sep_rw [Entails.of_eq hspb8_bob]
  -- Call initialize_bob_session at b16Win11b8Atom + 0x88 (= +0x1240)
  refine reaches_with_b16Sub b16Win11b8Atom 0x11b8 0x88 d.mdp_code d.no_veneers b16Win11b8Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcodeB hvenB => ?_
  have _ := hcodeB; have hv88 := hvenB b16Win11b8Atom.id 0x88; have _ := hv88
  rw [regs_eq_of_fields rBob
    { rBob with
      sp := spF, x0 := a.futPtr + 0x668#64, x1 := a.futPtr + 0x3a8#64,
      x8 := spF + 0x410#64, x19 := a.futPtr, x20 := a.pollSretPtr,
      x25 := spF + 0x3a0#64, x26 := a.futPtr + 0x3a0#64, x29 := rb0.sp - 0x60#64 }
    (hsp := hspB) (h0 := hx0B) (h1 := hx1B) (h8 := hx8B) (h19 := hx19B) (h20 := hx20B)
    (h25 := hx25B) (h26 := hx26B) (h29 := hx29B)]
  have hdec_or : pops.bobPreDecapsOk ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kp.ciphertext none = false ∨
      Kyber1024DecapsTerminates kpkSec := Or.inr hdecTerm
  have hdec_imp : pops.bobPreDecapsOk ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kp.ciphertext none = true →
      Kyber1024DecapsTerminates kpkSec := fun _ => hdecTerm
  have _ := hdec_imp
  sym_call (liftB16SymOk b16Win11b8Atom 0x11b8
    (d.hp.initialize_bob_session_ok hallowMlKem (spF + 0x410#64) (a.futPtr + 0x668#64)
      (a.ctPtr + 0x90#64) (a.futPtr + 0x3a8#64) .full dqCt .full
      ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kpkPub kpkSec kp.ciphertext none
      (isSameAccountBool ourIk lName pm.identityKey rName) ourSpkKp paI saI))
  sym_bind_regs r5; have hcs5 := ‹CalleeSavedPreserved _ _›
  have hsimd5 : SimdV10To15Eq rb0 r5 := simdV10To15Eq_upd (simdV10To15Eq_step hsimdBob hcs5)
  sym_open_inv as ⟨pa5, sa5, hpa5, hsa5⟩
  rw [hbobOk]; dsimp only [SessionStructureResultOwn]
  exit_b16_to ctx 0x1244#64
  -- Repack PreKeySignalMessageOwn and forget RecipientParamsOwn keeping KemKeyPairOwn at 0x728
  refine reaches_apply_sub (sepImp_mp_swap
      (RustBoxSliceOwn m.Block (a.ctPtr + 0x90#64) dqCt kp.ciphertext ∗
        PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗
        IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey)
      (PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs))
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_recipientParams_keep_kem m.Block (a.futPtr + 0x668#64) (a.ctPtr + 0x90#64)
    ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kpkPub kpkSec none
    (isSameAccountBool ourIk lName pm.identityKey rName)
    (by sep_frame; exact Entails.rfl) ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_merge_uninit (a.futPtr + 0x748#64) 0x50 0x50 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by dsimp only [spF]; sep_perm)
    (hk pa5 sa5 r5 (by omega) (by omega)
      (by simp only [r5, spF])
      (by simp only [r5])
      (by simp only [r5])
      (by simp only [r5, spF])
      (by simp only [r5])
      (by simp only [r5])
      hsimd5)

/-! ## 4. Phase 2b: `get_local_registration_id = Ok` + `promote_state` + Free KEM (`+0x1244 → +0x161c`) -/

set_option maxHeartbeats 800000 in
/-- Steps `+0x1244 → +0x161c`: relocates `bobSd0` to `a.futPtr + 0x508`, runs
`get_local_registration_id = Ok(localRegId)`, writes `pm.registrationId`/`localRegId`,
promotes `bobSd1` into `SessionRecordRawOwn` (`[]`, `some bobSd1`), and frees `KemKeyPairOwn`. -/
theorem b16_phase2b_bob_and_promote_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Frame : SepProp}
    (d : Bug16MdpDeps pl ctx m F K pops sops abortPre) (a : MdpFrontArgs)
    {rb0 r5 : MachineRegs} {rem pa5 sa5 : Nat} {dqCt dqIdOwn dqFs : Dfrac}
    {entries : FsPath → Option FsEntry} {chIdOwn : DirChanges}
    {pm : PreKeySignalMessage} {kp : KyberPayload} {innerAddrs : Option (List (BitVec 8))}
    {kpkPub kpkSec : List (BitVec 8)} {bobSd0 : ProtoSessionData} {localRegId : BitVec 32}
    {post : BitVec 64 → SepProp}
    (ha : Bug16MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3344 ≤ rb0.sp.toNat)
    (hrem : 1184 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack + pops.callStack ≤ rem)
    (hpa5 : mallocPhysCost 16 + sops.pollPhys + pops.callPhys ≤ pa5)
    (hsa5 : mallocSlotsCost 16 + sops.pollSlots + pops.callSlots ≤ sa5)
    (hv_reg : DirValidRead entries [] chIdOwn regIdFileBytes)
    (hreg_eval : evalGetLocalRegId entries chIdOwn = some localRegId)
    (hkp : pm.kyberPayload = some kp) (hopk_none : pm.preKeyId = none)
    (hacb : pops.archiveCurrBounded none) (hprom_prev : pops.promotePrev [] none = [])
    (hsp : r5.sp = rb0.sp - 0xd10#64) (hx19 : r5.x19 = a.futPtr)
    (hx20 : r5.x20 = a.pollSretPtr) (hx25 : r5.x25 = (rb0.sp - 0xd10#64) + 0x3a0#64)
    (hx26 : r5.x26 = a.futPtr + 0x3a0#64) (hx29 : r5.x29 = rb0.sp - 0x60#64)
    (hsimd5 : SimdV10To15Eq rb0 r5)
    (hk : ∀ pa6 sa6 (r6 : MachineRegs),
      pa5 - (mallocPhysCost 16 + sops.pollPhys + pops.callPhys) ≤ pa6 →
      sa5 - (mallocSlotsCost 16 + sops.pollSlots + pops.callSlots) ≤ sa6 →
      r6.sp = rb0.sp - 0xd10#64 → r6.x10 = 1#64 → r6.x11 = resultOkNeg2Word →
      r6.x19 = a.futPtr → r6.x20 = a.pollSretPtr → r6.x21 = 0#64 →
      r6.x22 = 0#64 → r6.x23 = a.futPtr + 0x502#64 → r6.x24 = 0#64 →
      r6.x25 = (rb0.sp - 0xd10#64) + 0x3a0#64 → r6.x26 = a.futPtr + 0x3a0#64 →
      r6.x28 = BitVec.zeroExtend 64 kp.preKeyId → r6.x29 = rb0.sp - 0x60#64 →
      SimdV10To15Eq rb0 r6 →
      let spF := rb0.sp - 0xd10#64
      let bobSd1 := { bobSd0 with remoteRegistrationId := pm.registrationId,
                                  localRegistrationId := localRegId }
      Reaches onExit (pl.atomAddr bug16MdpClosureAtom.id + 0x161c#64)
        (ctx ∗ regsOwn r6 ∗ StackBelow spF rem ∗
          SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some bobSd1) ∗
          Bug16PpiEnv pl a ∗
          ptsToU64 (a.futPtr + 0x498#64) .full (a.ctPtr + 0x90#64) ∗
          ptsToUninit (a.futPtr + 0x4a0#64) 0x61 ∗
          ptsToU8 (a.futPtr + 0x501#64) .full 0#8 ∗
          ptsToUninit (a.futPtr + 0x508#64) 0x2e0 ∗
          ptsToUninit spF 0x80 ∗
          ptsToU64 (spF + 0x80#64) .full (a.futPtr + 0x3a8#64) ∗
          ptsToUninit (spF + 0x88#64) 0x18 ∗
          ptsToU64 (spF + 0xa0#64) .full a.pollSretPtr ∗
          ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x502#64) ∗
          ptsToU64 (spF + 0xb0#64) .full a.cxPtr ∗
          ptsToUninit (spF + 0xb8#64) 8 ∗
          ptsToU64 (spF + 0xc0#64) .full (BitVec.zeroExtend 64 pm.signedPreKeyId) ∗
          ptsToUninit (spF + 0xc8#64) 0xbd8 ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗
          fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa6 sa6 ∗ Frame) post) :
    let spF := rb0.sp - 0xd10#64
    Reaches onExit (pl.atomAddr bug16MdpClosureAtom.id + 0x1244#64)
      (ctx ∗ regsOwn r5 ∗ StackBelow spF rem ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] none ∗
        Bug16PpiEnv pl a ∗
        ptsToU64 (a.futPtr + 0x498#64) .full (a.ctPtr + 0x90#64) ∗
        ptsToUninit (a.futPtr + 0x4a0#64) 0x61 ∗
        ptsToU8 (a.futPtr + 0x501#64) .full 0#8 ∗
        ptsToUninit (a.futPtr + 0x508#64) 0x160 ∗
        ptsToUninit (a.futPtr + 0x668#64) 0xc0 ∗
        KemKeyPairOwn m.Block (a.futPtr + 0x728#64) .full kpkPub kpkSec ∗
        ptsToUninit (a.futPtr + 0x748#64) 0xa0 ∗
        ptsToUninit spF 0x80 ∗
        ptsToU64 (spF + 0x80#64) .full (a.futPtr + 0x3a8#64) ∗
        ptsToUninit (spF + 0x88#64) 0x18 ∗
        ptsToU64 (spF + 0xa0#64) .full a.pollSretPtr ∗
        ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x502#64) ∗
        ptsToU64 (spF + 0xb0#64) .full a.cxPtr ∗
        ptsToUninit (spF + 0xb8#64) 0x358 ∗
        SessionStructureOwn m.Block (spF + 0x410#64) .full bobSd0 ∗
        ptsToUninit (spF + 0x568#64) 0x738 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗
        fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa5 sa5 ∗ Frame) post := by
  dsimp only; let spF := rb0.sp - 0xd10#64
  have hfut_lt : a.futPtr.toNat + 0x7e8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_lt : spF.toNat + 0xca0 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h410_al : (spF + 0x410#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h410_48 : (spF + 0x410#64).toNat + 48 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  -- Relocate bobSd0 from spF + 0x410 to a.futPtr + 0x508
  refine reaches_apply_sub (relocHead_sessionStructure m.Block bobSd0 (spF + 0x410#64)
      (a.futPtr + 0x508#64) (by bv_omega)) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨w0, bs336, hw0_ne, hl336⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hw0_n1 : w0 + 1#64 ≠ 0#64 := by
    intro heq
    have h1 := hw0_ne.1
    have h2 : LibsignalBinary.Proofs.Protocol.DefsLayout.vecNoneNicheWord = (-1#64 : BitVec 64) := by decide
    apply h1; rw [h2]; bv_omega
  have h336_sp : ∀ p : BitVec 64, ptsTo p .full bs336 =
      (ptsToU64 p .full (word64OfBytesLE bs336 0) ∗
        ptsToU64 (p + 8#64) .full (word64OfBytesLE (bs336.drop 8) 0) ∗
        ptsToU64 (p + 16#64) .full (word64OfBytesLE (bs336.drop 16) 0) ∗
        ptsToU64 (p + 24#64) .full (word64OfBytesLE (bs336.drop 24) 0) ∗
        ptsToU64 (p + 32#64) .full (word64OfBytesLE (bs336.drop 32) 0) ∗
        ptsToU64 (p + 40#64) .full (word64OfBytesLE (bs336.drop 40) 0) ∗
        ptsTo (p + 48#64) .full (bs336.drop 48)) := fun p => by
    rw [split_ptsTo_word64 p (n := 328) hl336, split_ptsTo_word64 (p + 8#64) (n := 320) (by simp [hl336]),
      split_ptsTo_word64 ((p + 8#64) + 8#64) (n := 312) (by simp [hl336]),
      split_ptsTo_word64 (((p + 8#64) + 8#64) + 8#64) (n := 304) (by simp [hl336]),
      split_ptsTo_word64 ((((p + 8#64) + 8#64) + 8#64) + 8#64) (n := 296) (by simp [hl336]),
      split_ptsTo_word64 (((((p + 8#64) + 8#64) + 8#64) + 8#64) + 8#64) (n := 288) (by simp [hl336])]
    simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
  have hs_sp := h336_sp (spF + 0x418#64); simp only [BitVec.add_assoc, BitVec.reduceAdd] at hs_sp
  have hf508_sp : ptsToUninit (a.futPtr + 0x508#64) 0x160 =
      (ptsToUninit (a.futPtr + 0x508#64) 8 ∗ ptsToUninit (a.futPtr + 0x510#64) 8 ∗
        ptsToUninit (a.futPtr + 0x518#64) 8 ∗ ptsToUninit (a.futPtr + 0x520#64) 8 ∗
        ptsToUninit (a.futPtr + 0x528#64) 8 ∗ ptsToUninit (a.futPtr + 0x530#64) 8 ∗
        ptsToUninit (a.futPtr + 0x538#64) 8 ∗ ptsToUninit (a.futPtr + 0x540#64) 288 ∗
        ptsToUninit (a.futPtr + 0x660#64) 8) := by
    rw [split_uninit (a.futPtr + 0x508#64) 8 344 0x160, show (a.futPtr + 0x508#64) + 8#64 = a.futPtr + 0x510#64 by bv_omega,
      split_uninit (a.futPtr + 0x510#64) 8 336 344, show (a.futPtr + 0x510#64) + 8#64 = a.futPtr + 0x518#64 by bv_omega,
      split_uninit (a.futPtr + 0x518#64) 8 328 336, show (a.futPtr + 0x518#64) + 8#64 = a.futPtr + 0x520#64 by bv_omega,
      split_uninit (a.futPtr + 0x520#64) 8 320 328, show (a.futPtr + 0x520#64) + 8#64 = a.futPtr + 0x528#64 by bv_omega,
      split_uninit (a.futPtr + 0x528#64) 8 312 320, show (a.futPtr + 0x528#64) + 8#64 = a.futPtr + 0x530#64 by bv_omega,
      split_uninit (a.futPtr + 0x530#64) 8 304 312, show (a.futPtr + 0x530#64) + 8#64 = a.futPtr + 0x538#64 by bv_omega,
      split_uninit (a.futPtr + 0x538#64) 8 296 304, show (a.futPtr + 0x538#64) + 8#64 = a.futPtr + 0x540#64 by bv_omega,
      split_uninit (a.futPtr + 0x540#64) 288 8 296, show (a.futPtr + 0x540#64) + 288#64 = a.futPtr + 0x660#64 by bv_omega]
  have hf748_sp : ptsToUninit (a.futPtr + 0x748#64) 0xa0 =
      (ptsToUninit (a.futPtr + 0x748#64) 0x50 ∗ ptsToUninit (a.futPtr + 0x798#64) 8 ∗
        ptsToUninit (a.futPtr + 0x7a0#64) 8 ∗ ptsToUninit (a.futPtr + 0x7a8#64) 0x40) := by
    rw [split_uninit (a.futPtr + 0x748#64) 0x50 0x50 0xa0, show (a.futPtr + 0x748#64) + 0x50#64 = a.futPtr + 0x798#64 by bv_omega,
      split_uninit (a.futPtr + 0x798#64) 8 0x48 0x50, show (a.futPtr + 0x798#64) + 8#64 = a.futPtr + 0x7a0#64 by bv_omega,
      split_uninit (a.futPtr + 0x7a0#64) 8 0x40 0x48, show (a.futPtr + 0x7a0#64) + 8#64 = a.futPtr + 0x7a8#64 by bv_omega]
  have hspb8_sp : ptsToUninit (spF + 0xb8#64) 0x358 =
      (ptsToUninit (spF + 0xb8#64) 8 ∗ ptsToUninit (spF + 0xc0#64) 8 ∗
        ptsToUninit (spF + 0xc8#64) 0x348) := by
    rw [split_uninit (spF + 0xb8#64) 8 0x350 0x358, show (spF + 0xb8#64) + 8#64 = spF + 0xc0#64 by bv_omega,
      split_uninit (spF + 0xc0#64) 8 0x348 0x350, show (spF + 0xc0#64) + 8#64 = spF + 0xc8#64 by bv_omega]
  have hsp568_sp : ptsToUninit (spF + 0x568#64) 0x738 =
      (ptsToUninit (spF + 0x568#64) 0x558 ∗ ptsToUninit (spF + 0xac0#64) 288 ∗
        ptsToUninit (spF + 0xbe0#64) 0xc0) := by
    rw [split_uninit (spF + 0x568#64) 0x558 0x1e0 0x738, show (spF + 0x568#64) + 0x558#64 = spF + 0xac0#64 by bv_omega,
      split_uninit (spF + 0xac0#64) 288 0xc0 0x1e0, show (spF + 0xac0#64) + 288#64 = spF + 0xbe0#64 by bv_omega]
  have hpa8 : (ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x502#64) ∗
      ptsToU64 (spF + 0xb0#64) .full a.cxPtr) =
      ptsTo (spF + 0xa8#64) .full (leBytes64 (a.futPtr + 0x502#64) ++ leBytes64 a.cxPtr) := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
      ptsToU64_pair_eq (spF + 0xa8#64) (a.futPtr + 0x502#64) a.cxPtr
  sep_rw [Entails.of_eq hs_sp]; sep_rw [Entails.of_eq hf508_sp]; sep_rw [Entails.of_eq hf748_sp]
  sep_rw [Entails.of_eq hspb8_sp]; sep_rw [Entails.of_eq hsp568_sp]; sep_rw [Entails.of_eq hpa8]
  -- Window 1: b16Win11b8Atom + 0x8c..+0x124 (-> +0x09c8)
  refine reaches_pers_extract d.vt_id_reg (hk := ?_)
  dsimp only [Bug16PpiEnv]
  refine reaches_with_b16Sub b16Win11b8Atom 0x11b8 0x8c d.mdp_code d.no_veneers b16Win11b8Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode11 hven11 => ?_
  have _ := hcode11
  have hvc4 := hven11 b16Win11b8Atom.id 0xc4; have hvf4 := hven11 b16Win11b8Atom.id 0xf4
  have _ := hvc4; have _ := hvf4
  rw [regs_eq_of_fields r5
    { r5 with
      sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr,
      x25 := spF + 0x3a0#64, x26 := a.futPtr + 0x3a0#64, x29 := rb0.sp - 0x60#64 }
    (hsp := hsp) (h19 := hx19) (h20 := hx20) (h25 := hx25) (h26 := hx26) (h29 := hx29)]
  sym_steps; sym_branch hbrW0
  · exact False.elim (hw0_n1 (by simpa using hbrW0))
  have hmc_len : (bs336.drop 48).length = (BitVec.zeroExtend 64 (BitVec.truncate 32 288#64)).toNat := by simp [hl336]
  have _ := hmc_len
  sym_steps
  sym_call (liftB16SymOk b16Win11b8Atom 0x11b8 (d.memcpy_uninit_ok .full (bs336.drop 48)))
  sym_bind_regs rM1; have hsimdM1 : SimdV10To15Eq rb0 rM1 := simdV10To15Eq_upd (simdV10To15Eq_step hsimd5 ‹CalleeSavedPreserved _ _›)
  sym_steps
  sym_call (liftB16SymOk b16Win11b8Atom 0x11b8 (d.memcpy_uninit_ok .full (bs336.drop 48)))
  sym_bind_regs rM2; have hsimdM2 : SimdV10To15Eq rb0 rM2 := simdV10To15Eq_upd (simdV10To15Eq_step hsimdM1 ‹CalleeSavedPreserved _ _›)
  have hd_jn := (h336_sp (a.futPtr + 0x510#64)).symm; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hd_jn
  sep_rw [Entails.of_eq hd_jn]
  refine reaches_apply_sub (sepImp_mp_swap
      (ptsToU64 (a.futPtr + 0x508#64) .full w0 ∗ ptsTo (a.futPtr + 0x510#64) .full bs336)
      (SessionStructureOwn m.Block (a.futPtr + 0x508#64) .full bobSd0))
    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x10c; sym_step; sym_bind_regs rCallLr
  have hsimdCL : SimdV10To15Eq rb0 rCallLr := simdV10To15Eq_upd hsimdM2
  refine reaches_blr_call (rb := rCallLr) (cap := rem)
    (nextPc := (shiftAtomPl pl bug16MdpClosureAtom.id b16Win11b8Atom.id 0x11b8).atomAddr
      b16Win11b8Atom.id + 0x110#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _) (d.get_local_reg_ok a.identityStorePtr pa5 sa5))
    hspF_al rfl (by dsimp [getLocalRegistrationIdSpec, boxed16SelfTraitSpec]; omega)
    (by dsimp only [getLocalRegistrationIdSpec, boxed16SelfTraitSpec]
        rw [pure_eq_emp ⟨rfl, by omega, by omega⟩, emp_sepConj]; sep_frame; exact Entails.rfl)
    fun rLr hcsLr => ?_
  dsimp only [getLocalRegistrationIdSpec, boxed16SelfTraitSpec]; sym_open_inv as ⟨hvt_lr⟩
  have hsimdLr : SimdV10To15Eq rb0 rLr := simdV10To15Eq_step hsimdCL hcsLr
  rw [regs_eq_of_fields rLr
    { rLr with
      sp := spF, x1 := pl.atomAddr getLocalRegistrationIdFutVtAtom.id,
      x19 := a.futPtr, x20 := a.pollSretPtr, x25 := spF + 0x3a0#64,
      x26 := a.futPtr + 0x3a0#64, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsLr.sp_eq) (h1 := hvt_lr) (h19 := hcsLr.x19_eq) (h20 := hcsLr.x20_eq)
    (h25 := hcsLr.x25_eq) (h26 := hcsLr.x26_eq) (h29 := hcsLr.x29_eq)]
  sym_steps; sym_bind_regs r9c8
  exit_b16_to ctx 0x09c8#64
  -- Forget spF + 0x410..0x568 and spF + 0xac0..0xbe0, restore spF + 0xa8 / 0xb0
  sep_rw [Entails.of_eq hs_sp.symm]; sep_rw [Entails.of_eq hpa8.symm]
  refine reaches_forget_u64 (spF + 0x410#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x418#64) 336 hl336 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x410#64) 8 336 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (spF + 0xac0#64) 288 (by sep_frame; exact Entails.rfl) (by simp [hl336]) ?_
  sep_rw [Entails.of_eq hsp568_sp.symm]
  have h410_48_sp : ptsToUninit (spF + 0x410#64) 344 =
      (ptsToUninit (spF + 0x410#64) 48 ∗ ptsToUninit (spF + 0x440#64) 296) := by
    rw [split_uninit (spF + 0x410#64) 48 296 344, show (spF + 0x410#64) + 48#64 = spF + 0x440#64 by bv_omega]
  sep_rw [Entails.of_eq h410_48_sp]
  refine reaches_forget_u64 (spF + 0xb8#64) _ (by sep_frame; exact Entails.rfl) ?_
  -- Window 2: b16Win09c8Atom (+0x09c8..+0x09e8 -> +0x0af0)
  refine reaches_with_fut_vt d.vt_get_local_reg (hk := ?_)
  refine reaches_with_b16Sub b16Win09c8Atom 0x9c8 0 d.mdp_code d.no_veneers b16Win09c8Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode9c _ => ?_
  have _ := hcode9c
  sym_steps to 0x10; sym_step; sym_bind_regs rCallLP
  have hsimdCLP : SimdV10To15Eq rb0 rCallLP := simdV10To15Eq_upd (simdV10To15Eq_upd hsimdLr)
  refine reaches_blr_call (rb := rCallLP) (cap := rem)
    (nextPc := (shiftAtomPl pl bug16MdpClosureAtom.id b16Win09c8Atom.id 0x9c8).atomAddr
      b16Win09c8Atom.id + 0x14#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (d.poll_get_local_reg_ok (spF + 0x410#64) rLr.x0 a.identityStorePtr dqIdOwn dqFs entries chIdOwn
        (pa5 - mallocPhysCost 16) (sa5 - mallocSlotsCost 16)))
    hspF_al rfl (by dsimp [getLocalRegistrationIdPollSpec]; omega)
    (by dsimp only [getLocalRegistrationIdPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h410_al, h410_48, hv_reg, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun rLP hcsLP => ?_
  dsimp only [getLocalRegistrationIdPollSpec]; sym_open_inv as ⟨paL, saL, hpaL, hsaL⟩
  rw [hreg_eval]; dsimp only [PollReadyU32ResultOwn]; sym_open_inv as ⟨tail36, _, htl36⟩
  have hsimdLP : SimdV10To15Eq rb0 rLP := simdV10To15Eq_step hsimdCLP hcsLP
  have ht36_sp : ptsTo ((spF + 0x410#64) + 12#64) .full tail36 =
      (ptsToU32 (spF + 0x41c#64) .full (word32OfBytesLE tail36 0) ∗
        ptsToU64 (spF + 0x420#64) .full (word64OfBytesLE (tail36.drop 4) 0) ∗
        ptsToU64 (spF + 0x428#64) .full (word64OfBytesLE (tail36.drop 12) 0) ∗
        ptsToU64 (spF + 0x430#64) .full (word64OfBytesLE (tail36.drop 20) 0) ∗
        ptsToU64 (spF + 0x438#64) .full (word64OfBytesLE (tail36.drop 28) 0)) := by
    have h4 := LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1.split_ptsTo_word32
      (spF + 0x41c#64) (n := 32) htl36
    have h32 := split_ptsTo_word64 (spF + 0x420#64) (n := 24) (by simp [htl36] : (tail36.drop 4).length = 32)
    have h24 := split_ptsTo_word64 (spF + 0x428#64) (n := 16) (by simp [htl36] : (tail36.drop 12).length = 24)
    have h16 := split_ptsTo_word64 (spF + 0x430#64) (n := 8) (by simp [htl36] : (tail36.drop 20).length = 16)
    have h8 := split_ptsTo_word64 (spF + 0x438#64) (n := 0) (by simp [htl36] : (tail36.drop 28).length = 8)
    rw [show (spF + 0x410#64) + 12#64 = spF + 0x41c#64 by bv_omega, h4,
      show (spF + 0x41c#64) + 4#64 = spF + 0x420#64 by bv_omega, h32,
      show (spF + 0x420#64) + 8#64 = spF + 0x428#64 by bv_omega, List.drop_drop, h24,
      show (spF + 0x428#64) + 8#64 = spF + 0x430#64 by bv_omega, List.drop_drop, h16,
      show (spF + 0x430#64) + 8#64 = spF + 0x438#64 by bv_omega, List.drop_drop, h8,
      show List.drop 8 (List.drop 28 tail36) = [] by simp [htl36], AtomSep.ptsTo_nil, sepConj_emp]
  sep_rw [Entails.of_eq ht36_sp]
  rw [regs_eq_of_fields rLP
    { rLP with
      sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := a.futPtr + 0x3a8#64,
      x23 := a.futPtr + 0x502#64, x25 := spF + 0x3a0#64, x26 := a.futPtr + 0x3a0#64,
      x27 := a.cxPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsLP.sp_eq) (h19 := hcsLP.x19_eq) (h20 := hcsLP.x20_eq) (h21 := hcsLP.x21_eq)
    (h23 := hcsLP.x23_eq) (h25 := hcsLP.x25_eq) (h26 := hcsLP.x26_eq) (h27 := hcsLP.x27_eq)
    (h29 := hcsLP.x29_eq)]
  sym_steps; sym_bind_regs rAf0
  exit_b16_to ctx 0x0af0#64
  -- Window 3: b16Win0af0Atom (+0x0af0..+0x0be4 -> +0x161c)
  refine reaches_with_fut_vt d.vt_get_local_reg (hk := ?_)
  refine reaches_bupd_sub (boxedFut16Self_to_raw m.Block rLr.x0 a.identityStorePtr 1#8)
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨hlf_ne, hlf_al, hlf_lt⟩
  have hsp0_78 : ptsToUninit spF 0x80 = (ptsToUninit spF 0x78 ∗ ptsToUninit (spF + 0x78#64) 8) := by
    rw [split_uninit spF 0x78 8 0x80]
  sep_rw [Entails.of_eq hsp0_78]
  refine reaches_forget_u64 (spF + 0x80#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x78#64) 8 8 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0xb8#64) 8 8 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_with_b16Sub b16Win0af0Atom 0xaf0 0 d.mdp_code d.no_veneers b16Win0af0Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcodeAf hvenAf => ?_
  have _ := hcodeAf
  have hv4c := hvenAf b16Win0af0Atom.id 0x4c; have hv80 := hvenAf b16Win0af0Atom.id 0x80
  have hv8c := hvenAf b16Win0af0Atom.id 0x8c; have hvc0 := hvenAf b16Win0af0Atom.id 0xc0
  have hvd4 := hvenAf b16Win0af0Atom.id 0xd4
  have _ := hv4c; have _ := hv80; have _ := hv8c; have _ := hvc0; have _ := hvd4
  sym_steps to 0x30; sym_bind_regs rPreLD
  refine b16_drop_fut_noop ctx b16Win0af0Atom 0xaf0 rPreLD spF rem
    (pcEnd := (shiftAtomPl pl bug16MdpClosureAtom.id b16Win0af0Atom.id 0xaf0).atomAddr
      b16Win0af0Atom.id + 0x3c#64)
    (by sep_frame; exact Entails.rfl)
    (fun [_] => by
      sym_branch hdz
      · sym_bind_regs rD0; refine Reaches.mono_pre ?_ (Reaches.refl _ _ _)
        refine Entails.trans ?_ (sepExists_intro _ rD0)
        exact pure_sepConj_intro_left cs_of_fields
          (Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_elim_left _ _))
      · sym_steps; sym_step; sym_bind_regs rCD
        exact reaches_blr_call (rb := rCD) (cap := rem)
          (nextPc := (shiftAtomPl pl bug16MdpClosureAtom.id b16Win0af0Atom.id 0xaf0).atomAddr
            b16Win0af0Atom.id + 0x3c#64)
          (AbiCallOk.mono_ctx (sepConj_elim_right _ _) d.noop_drop_ok)
          hspF_al rfl (by dsimp [noopRetSpec]; omega)
          (by dsimp only [noopRetSpec]; sep_frame; exact Entails.rfl)
          fun rD1 hcsD1 => by
            refine Reaches.mono_pre ?_ (Reaches.refl _ _ _)
            refine Entails.trans ?_ (sepExists_intro _ rD1)
            exact pure_sepConj_intro_left (CalleeSavedPreserved.trans cs_of_fields hcsD1)
              (Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_elim_left _ _)))
    fun rLD hcsLD => ?_
  have hsimdLD : SimdV10To15Eq rb0 rLD :=
    simdV10To15Eq_step (simdV10To15Eq_upd (simdV10To15Eq_upd hsimdLP)) hcsLD
  rw [regs_eq_of_fields rLD
    { rLD with
      sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr,
      x21 := rLr.x0, x22 := BitVec.zeroExtend 64 localRegId,
      x23 := pl.atomAddr getLocalRegistrationIdFutVtAtom.id,
      x25 := spF + 0x3a0#64, x26 := a.futPtr + 0x3a0#64, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsLD.sp_eq) (h19 := hcsLD.x19_eq) (h20 := hcsLD.x20_eq) (h21 := hcsLD.x21_eq)
    (h22 := hcsLD.x22_eq) (h23 := hcsLD.x23_eq) (h25 := hcsLD.x25_eq) (h26 := hcsLD.x26_eq)
    (h29 := hcsLD.x29_eq)]
  sym_steps
  sym_call (liftB16SymOk b16Win0af0Atom 0xaf0 (d.dealloc_ok rLr.x0 16 paL saL))
  sym_bind_regs rLF; have hcsLF := ‹CalleeSavedPreserved _ _›
  have hsimdLF : SimdV10To15Eq rb0 rLF := simdV10To15Eq_upd (simdV10To15Eq_step hsimdLD hcsLF)
  -- Split spF + 0x78 pair, forget spF + 0x410..0x440 back to 344 B uninit, expose regIds + pksm
  have hp78 : ptsTo (spF + 0x78#64) .full (leBytes64 resultOkNeg2Word ++ leBytes64 (a.futPtr + 0x3a8#64)) =
      (ptsToU64 (spF + 0x78#64) .full resultOkNeg2Word ∗ ptsToU64 (spF + 0x80#64) .full (a.futPtr + 0x3a8#64)) := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
      (ptsToU64_pair_eq (spF + 0x78#64) resultOkNeg2Word (a.futPtr + 0x3a8#64)).symm
  have hpb8 : ptsTo (spF + 0xb8#64) .full (leBytes64 (word64OfBytesLE (tail36.drop 28) 0) ++
        leBytes64 (word64OfBytesLE (tail36.drop 12) 0)) =
      (ptsToU64 (spF + 0xb8#64) .full (word64OfBytesLE (tail36.drop 28) 0) ∗
        ptsToU64 (spF + 0xc0#64) .full (word64OfBytesLE (tail36.drop 12) 0)) := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
      (ptsToU64_pair_eq (spF + 0xb8#64) (word64OfBytesLE (tail36.drop 28) 0)
        (word64OfBytesLE (tail36.drop 12) 0)).symm
  sep_rw [Entails.of_eq hp78]; sep_rw [Entails.of_eq hpb8]
  refine reaches_forget_u64 (spF + 0x410#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x418#64) 4 rfl (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x41c#64) 4 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x420#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x428#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x430#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x438#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x410#64) 8 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x410#64) 12 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x410#64) 16 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x410#64) 24 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x410#64) 32 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x410#64) 40 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x410#64) 48 296 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (b16_sessionStructure_regIds_lens m.Block (a.futPtr + 0x508#64)
      bobSd0 pm.registrationId localRegId) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (b16_pksm_pko_lens m.Block a.ctPtr dqCt pm kp innerAddrs hkp hopk_none)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨d1, kpCtPtr, hkpCt_ne⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps to 0x80
  -- Pack updated bobSd1 at a.futPtr + 0x508 & relocate via memcpy 344 to spF + 0x410
  let bobSd1 : ProtoSessionData :=
    { bobSd0 with remoteRegistrationId := pm.registrationId, localRegistrationId := localRegId }
  refine reaches_apply_sub (sepImp_mp_swap
      (ptsToU32 (a.futPtr + 0x658#64) .full pm.registrationId ∗
        ptsToU32 (a.futPtr + 0x65c#64) .full localRegId)
      (SessionStructureOwn m.Block (a.futPtr + 0x508#64) .full bobSd1))
    (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (reloc_sessionStructure m.Block .full bobSd1 (a.futPtr + 0x508#64)
      (spF + 0x410#64) (by bv_omega)) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨sd1Bs, hsd1_len⟩
  have hmc344 : sd1Bs.length = (BitVec.zeroExtend 64 (BitVec.truncate 32 344#64)).toNat := hsd1_len
  have _ := hmc344
  sym_call (liftB16SymOk b16Win0af0Atom 0xaf0 (d.memcpy_uninit_ok .full sd1Bs))
  sym_bind_regs rM3; have hsimdM3 : SimdV10To15Eq rb0 rM3 := simdV10To15Eq_upd (simdV10To15Eq_step hsimdLF ‹CalleeSavedPreserved _ _›)
  refine reaches_apply_sub (sepImp_mp_swap (ptsTo (spF + 0x410#64) .full sd1Bs)
      (SessionStructureOwn m.Block (spF + 0x410#64) .full bobSd1))
    (by sep_frame; exact Entails.rfl) ?_
  sym_steps
  have hf_e0_ne : a.futPtr + 0xe0#64 ≠ 0#64 := by bv_omega
  have hf_e0_al : (a.futPtr + 0xe0#64).toNat % 8 = 0 := by have := ha.2.2.2.2.1; bv_omega
  have _ := hf_e0_ne; have _ := hf_e0_al
  sym_call (liftB16SymOk b16Win0af0Atom 0xaf0
    (d.hp.session_record_promote_state_ok (a.futPtr + 0xe0#64) (spF + 0x410#64) [] none bobSd1 paL saL))
  sym_bind_regs rPr; have hcsPr := ‹CalleeSavedPreserved _ _›
  have hsimdPr : SimdV10To15Eq rb0 rPr := simdV10To15Eq_upd (simdV10To15Eq_step hsimdM3 hcsPr)
  sym_open_inv as ⟨pa6, sa6, hpa6, hsa6⟩
  rw [hprom_prev]
  -- Unpack KemKeyPairOwn at a.futPtr + 0x728 to dealloc ekPtr (1568) & dkPtr (3168)
  dsimp only [KemKeyPairOwn, RustBoxSliceOwn]
  sym_open_inv as ⟨ekPtr, dkPtr, _, hek_len, hdk_len, _, _, hek_ne, _, _, _, hdk_ne, _⟩
  simp only [hek_len, hdk_len, show ¬(1568 = 0) by decide, show ¬(3168 = 0) by decide,
    ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_forget_ptsTo_len ekPtr 1568 hek_len (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len dkPtr 3168 hdk_len (by sep_frame; exact Entails.rfl) ?_
  sym_steps
  sym_call (liftB16SymOk b16Win0af0Atom 0xaf0 (d.dealloc_ok ekPtr 1568 pa6 sa6))
  sym_bind_regs rFE; have hcsFE := ‹CalleeSavedPreserved _ _›
  have hsimdFE : SimdV10To15Eq rb0 rFE := simdV10To15Eq_upd (simdV10To15Eq_step hsimdPr hcsFE)
  sym_steps
  sym_call (liftB16SymOk b16Win0af0Atom 0xaf0 (d.dealloc_ok dkPtr 3168 pa6 sa6))
  sym_bind_regs rFD; have hcsFD := ‹CalleeSavedPreserved _ _›
  have hsimdFD : SimdV10To15Eq rb0 rFD := simdV10To15Eq_upd (simdV10To15Eq_step hsimdFE hcsFD)
  sym_steps; sym_bind_regs r6
  exit_b16_to ctx 0x161c#64
  -- Repack PreKeySignalMessageOwn & forget all future/stack temporaries
  refine reaches_apply_sub (sepImp_mp_swap
      (ptsTo (a.ctPtr + 0x78#64) dqCt (leBytes32 0#32 ++ leBytes32 d1) ∗
        ptsToU64 (a.ctPtr + 0x90#64) dqCt kpCtPtr ∗
        ptsToU32 (a.ctPtr + 0xa0#64) dqCt kp.preKeyId ∗
        ptsToU32 (a.ctPtr + 0xe8#64) dqCt pm.registrationId ∗
        ptsToU32 (a.ctPtr + 0xec#64) dqCt pm.signedPreKeyId)
      (PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs))
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (a.futPtr + 0x508#64) 344 hsd1_len (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x660#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x728#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x730#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x738#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x740#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x798#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x7a0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x508#64) 344 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x508#64) 0x160 0xc0 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x508#64) 0x220 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x508#64) 0x228 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x508#64) 0x230 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x508#64) 0x238 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x508#64) 0x240 0x50 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x508#64) 0x290 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x508#64) 0x298 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x508#64) 0x2a0 0x40 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x78#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xb8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x78 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0xc8#64) 0x348 344 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0xc8#64) 0x4a0 0x738 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  have hx10_eq : r6.x10 = 1#64 := by
    dsimp only [r6]; simp [hkpCt_ne]
  exact Reaches.mono_pre (by dsimp only [Bug16PpiEnv, spF, bobSd1]; sep_perm)
    (hk pa6 sa6 r6 (by omega) (by omega) rfl hx10_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (simdV10To15Eq_upd hsimdFD))

/-! ## 5. Phase 2c: Drop `process_prekey_impl` + Eager `Bug16` `store_session` (`+0x161c → +0x1784`) -/

private theorem reaches_join_u64_pair {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (p : BitVec 64) {v0 v1 : BitVec 64}
    (hperm : P ⊢ (ptsToU64 p .full v0 ∗ ptsToU64 (p + 8#64) .full v1) ∗ R)
    (hk : Reaches onExit pc (ptsTo p .full (leBytes64 v0 ++ leBytes64 v1) ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hperm (by rw [ptsToU64_pair_eq]; exact Entails.rfl)) hk

set_option maxHeartbeats 800000 in
/-- Steps `+0x161c → +0x1784`: drops `process_prekey_impl`, packs `pko20`, and executes
**`Bug16`'s inserted premature `store_session`** (`d.bug16_poll_store_session_ok`), which
mutates `DirOwn ... [] ↦ DirOwn ... [(addrTxt, serBytes)]` AND **commits `dirtyEntries`
to `fsEntries .full` before message decryption**! -/
theorem b16_phase2c_drop_ppi_and_store_session_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Frame : SepProp}
    (d : Bug16MdpDeps pl ctx m F K pops sops abortPre) (a : MdpFrontArgs)
    {rb0 r6 : MachineRegs} {rem pa6 sa6 : Nat} {dqR : Dfrac}
    {entries : FsPath → Option FsEntry}
    {rName : List (BitVec 8)} {rDev : BitVec 8}
    {bobSd1 : ProtoSessionData} {serBytes : List (BitVec 8)}
    {kpkId spkId : BitVec 32}
    {post : BitVec 64 → SepProp}
    (ha : Bug16MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3344 ≤ rb0.sp.toNat)
    (hrem : 48 + m.mallocStackNeed + m.freeStackNeed + bug16StoreSessionStackNeed m ≤ rem)
    (hpa6 : mallocPhysCost 32 + bug16StoreSessionPhys sops.sessPollPhys ≤ pa6)
    (hsa6 : mallocSlotsCost 32 + bug16StoreSessionSlots sops.sessPollSlots ≤ sa6)
    (hrn_len : rName.length ≤ 8180)
    (hsess_bnd : sops.sessSerBounded [] (some bobSd1))
    (hsess_enc : sops.sessEnc [] (some bobSd1) = some serBytes)
    (hwrite_pre : Bug16WritePre entries sessionsDirBytes (addressTextBytes rName rDev) serBytes)
    (hcst8_ro : ctx ⊢ ptsTo (pl.atomAddr cst8Atom.id) .discarded sessionsDirBytes)
    (hcst8_bnd : (pl.atomAddr cst8Atom.id).toNat + sessionsDirBytes.length ≤ 2 ^ 64)
    (hsp : r6.sp = rb0.sp - 0xd10#64) (hx10 : r6.x10 = 1#64) (hx11 : r6.x11 = resultOkNeg2Word)
    (hx19 : r6.x19 = a.futPtr) (hx20 : r6.x20 = a.pollSretPtr) (hx21 : r6.x21 = 0#64)
    (hx22 : r6.x22 = 0#64) (hx23 : r6.x23 = a.futPtr + 0x502#64) (hx24 : r6.x24 = 0#64)
    (hx25 : r6.x25 = (rb0.sp - 0xd10#64) + 0x3a0#64) (hx26 : r6.x26 = a.futPtr + 0x3a0#64)
    (hx28 : r6.x28 = BitVec.zeroExtend 64 kpkId) (hx29 : r6.x29 = rb0.sp - 0x60#64)
    (hsimd6 : SimdV10To15Eq rb0 r6)
    (hk : ∀ pa7 sa7 (r7 : MachineRegs),
      pa6 - (mallocPhysCost 32 + bug16StoreSessionPhys sops.sessPollPhys) ≤ pa7 →
      sa6 - (mallocSlotsCost 32 + bug16StoreSessionSlots sops.sessPollSlots) ≤ sa7 →
      r7.sp = rb0.sp - 0xd10#64 → r7.x19 = a.futPtr → r7.x20 = a.pollSretPtr →
      r7.x25 = (rb0.sp - 0xd10#64) + 0x3a0#64 → r7.x27 = a.cxPtr →
      r7.x28 = (rb0.sp - 0xd10#64) + 0x210#64 → r7.x29 = rb0.sp - 0x60#64 →
      SimdV10To15Eq rb0 r7 →
      let spF := rb0.sp - 0xd10#64
      let addrTxt := addressTextBytes rName rDev
      let dirtyEntries := bug16WriteEntries entries sessionsDirBytes addrTxt serBytes
      Reaches onExit (pl.atomAddr bug16MdpClosureAtom.id + 0x1784#64)
        (ctx ∗ regsOwn r7 ∗ StackBelow spF rem ∗
          MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
          SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some bobSd1) ∗
          ptsToUninit (a.futPtr + 0x250#64) 0x598 ∗
          ptsToUninit spF 0xca0 ∗
          CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
          DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full [(addrTxt, serBytes)] ∗
          fdCredit 1 ∗ fsEntries .full dirtyEntries ∗ m.Heap pa7 sa7 ∗ Frame) post) :
    let spF := rb0.sp - 0xd10#64
    Reaches onExit (pl.atomAddr bug16MdpClosureAtom.id + 0x161c#64)
      (ctx ∗ regsOwn r6 ∗ StackBelow spF rem ∗
        MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some bobSd1) ∗
        ptsToUninit (a.futPtr + 0x250#64) 0x88 ∗
        Bug16PpiEnv pl a ∗
        ptsToUninit (a.futPtr + 0x3a8#64) 0x60 ∗
        ptsToU64 (a.futPtr + 0x498#64) .full (a.ctPtr + 0x90#64) ∗
        ptsToUninit (a.futPtr + 0x4a0#64) 0x61 ∗
        ptsToU8 (a.futPtr + 0x501#64) .full 0#8 ∗
        ptsToU8 (a.futPtr + 0x502#64) .full 0#8 ∗
        ptsToUninit (a.futPtr + 0x503#64) 5 ∗
        ptsToUninit (a.futPtr + 0x508#64) 0x2e0 ∗
        ptsToUninit spF 0x80 ∗
        ptsToU64 (spF + 0x80#64) .full (a.futPtr + 0x3a8#64) ∗
        ptsToUninit (spF + 0x88#64) 0x18 ∗
        ptsToU64 (spF + 0xa0#64) .full a.pollSretPtr ∗
        ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x502#64) ∗
        ptsToU64 (spF + 0xb0#64) .full a.cxPtr ∗
        ptsToUninit (spF + 0xb8#64) 8 ∗
        ptsToU64 (spF + 0xc0#64) .full (BitVec.zeroExtend 64 spkId) ∗
        ptsToUninit (spF + 0xc8#64) 0xbd8 ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
        DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full [] ∗
        fdCredit 1 ∗ fsEntries .full entries ∗ m.Heap pa6 sa6 ∗ Frame) post := by
  dsimp only; let spF := rb0.sp - 0xd10#64
  have hfut_lt : a.futPtr.toNat + 0x7e8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_lt : spF.toNat + 0xca0 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h410_48 : (spF + 0x410#64).toNat + 48 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  -- Split future 0x250..0x2d8, 0x2d8..0x340, and stack 0xc8..0xca0
  have hf250_sp : ptsToUninit (a.futPtr + 0x250#64) 0x88 =
      (ptsToUninit (a.futPtr + 0x250#64) 8 ∗ ptsToUninit (a.futPtr + 0x258#64) 8 ∗
        ptsToUninit (a.futPtr + 0x260#64) 8 ∗ ptsToUninit (a.futPtr + 0x268#64) 4 ∗
        ptsToUninit (a.futPtr + 0x26c#64) 4 ∗ ptsToUninit (a.futPtr + 0x270#64) 8 ∗
        ptsToUninit (a.futPtr + 0x278#64) 8 ∗ ptsToUninit (a.futPtr + 0x280#64) 8 ∗
        ptsToUninit (a.futPtr + 0x288#64) 8 ∗ ptsToUninit (a.futPtr + 0x290#64) 0x18 ∗
        ptsToUninit (a.futPtr + 0x2a8#64) 16 ∗ ptsToUninit (a.futPtr + 0x2b8#64) 4 ∗
        ptsToUninit (a.futPtr + 0x2bc#64) 0x1c) := by
    rw [split_uninit (a.futPtr + 0x250#64) 8 0x80 0x88, show (a.futPtr + 0x250#64) + 8#64 = a.futPtr + 0x258#64 by bv_omega,
      split_uninit (a.futPtr + 0x258#64) 8 0x78 0x80, show (a.futPtr + 0x258#64) + 8#64 = a.futPtr + 0x260#64 by bv_omega,
      split_uninit (a.futPtr + 0x260#64) 8 0x70 0x78, show (a.futPtr + 0x260#64) + 8#64 = a.futPtr + 0x268#64 by bv_omega,
      split_uninit (a.futPtr + 0x268#64) 4 0x6c 0x70, show (a.futPtr + 0x268#64) + 4#64 = a.futPtr + 0x26c#64 by bv_omega,
      split_uninit (a.futPtr + 0x26c#64) 4 0x68 0x6c, show (a.futPtr + 0x26c#64) + 4#64 = a.futPtr + 0x270#64 by bv_omega,
      split_uninit (a.futPtr + 0x270#64) 8 0x60 0x68, show (a.futPtr + 0x270#64) + 8#64 = a.futPtr + 0x278#64 by bv_omega,
      split_uninit (a.futPtr + 0x278#64) 8 0x58 0x60, show (a.futPtr + 0x278#64) + 8#64 = a.futPtr + 0x280#64 by bv_omega,
      split_uninit (a.futPtr + 0x280#64) 8 0x50 0x58, show (a.futPtr + 0x280#64) + 8#64 = a.futPtr + 0x288#64 by bv_omega,
      split_uninit (a.futPtr + 0x288#64) 8 0x48 0x50, show (a.futPtr + 0x288#64) + 8#64 = a.futPtr + 0x290#64 by bv_omega,
      split_uninit (a.futPtr + 0x290#64) 0x18 0x30 0x48, show (a.futPtr + 0x290#64) + 0x18#64 = a.futPtr + 0x2a8#64 by bv_omega,
      split_uninit (a.futPtr + 0x2a8#64) 16 0x20 0x30, show (a.futPtr + 0x2a8#64) + 16#64 = a.futPtr + 0x2b8#64 by bv_omega,
      split_uninit (a.futPtr + 0x2b8#64) 4 0x1c 0x20, show (a.futPtr + 0x2b8#64) + 4#64 = a.futPtr + 0x2bc#64 by bv_omega]
  dsimp only [Bug16PpiEnv, MdpArgsBlock]
  have hf2d8_sp : ptsToUninit (a.futPtr + 0x2d8#64) 0x68 =
      (ptsToUninit (a.futPtr + 0x2d8#64) 8 ∗ ptsToUninit (a.futPtr + 0x2e0#64) 8 ∗
        ptsToUninit (a.futPtr + 0x2e8#64) 0x58) := by
    rw [split_uninit (a.futPtr + 0x2d8#64) 8 0x60 0x68, show (a.futPtr + 0x2d8#64) + 8#64 = a.futPtr + 0x2e0#64 by bv_omega,
      split_uninit (a.futPtr + 0x2e0#64) 8 0x58 0x60, show (a.futPtr + 0x2e0#64) + 8#64 = a.futPtr + 0x2e8#64 by bv_omega]
  have hspc8_sp : ptsToUninit (spF + 0xc8#64) 0xbd8 =
      (ptsToUninit (spF + 0xc8#64) 0x188 ∗ ptsToUninit (spF + 0x250#64) 32 ∗
        ptsToUninit (spF + 0x270#64) 4 ∗ ptsToUninit (spF + 0x274#64) 0x19c ∗
        ptsToUninit (spF + 0x410#64) 48 ∗ ptsToUninit (spF + 0x440#64) 0x860) := by
    rw [split_uninit (spF + 0xc8#64) 0x188 0xa50 0xbd8, show (spF + 0xc8#64) + 0x188#64 = spF + 0x250#64 by bv_omega,
      split_uninit (spF + 0x250#64) 32 0xa30 0xa50, show (spF + 0x250#64) + 32#64 = spF + 0x270#64 by bv_omega,
      split_uninit (spF + 0x270#64) 4 0xa2c 0xa30, show (spF + 0x270#64) + 4#64 = spF + 0x274#64 by bv_omega,
      split_uninit (spF + 0x274#64) 0x19c 0x890 0xa2c, show (spF + 0x274#64) + 0x19c#64 = spF + 0x410#64 by bv_omega,
      split_uninit (spF + 0x410#64) 48 0x860 0x890, show (spF + 0x410#64) + 48#64 = spF + 0x440#64 by bv_omega]
  have harg88 : (ptsToU64 (a.futPtr + 0x88#64) .full a.sessionStorePtr ∗
      ptsToU64 (a.futPtr + 0x90#64) .full (pl.atomAddr sessionStoreVtAtom.id)) =
      ptsTo (a.futPtr + 0x88#64) .full (leBytes64 a.sessionStorePtr ++ leBytes64 (pl.atomAddr sessionStoreVtAtom.id)) := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
      ptsToU64_pair_eq (a.futPtr + 0x88#64) a.sessionStorePtr (pl.atomAddr sessionStoreVtAtom.id)
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [Entails.of_eq hf250_sp]; sep_rw [Entails.of_eq hf2d8_sp]; sep_rw [Entails.of_eq hspc8_sp]
  sep_rw [Entails.of_eq harg88]
  refine reaches_pers_extract d.vt_sess_store (hk := ?_)
  refine reaches_pers_extract hcst8_ro (hk := ?_)
  refine reaches_with_fut_vt d.vt_store_session (hk := ?_)
  refine reaches_apply_sub (cliAddressOwn_split m.Block a.remoteAddrPtr dqR rName rDev)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨pad7R, hpad7R⟩
  -- Window: b16Win161cAtom (+0x161c..+0x1784)
  refine reaches_with_b16Sub b16Win161cAtom 0x161c 0 d.mdp_code d.no_veneers b16Win161cAtom_ok rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode16 hven16 => ?_
  have _ := hcode16
  have hv44 := hven16 b16Win161cAtom.id 0x44; have hv15c := hven16 b16Win161cAtom.id 0x15c
  have _ := hv44; have _ := hv15c
  rw [regs_eq_of_fields r6
    { r6 with
      sp := spF, x10 := 1#64, x11 := resultOkNeg2Word, x19 := a.futPtr, x20 := a.pollSretPtr,
      x21 := 0#64, x22 := 0#64, x23 := a.futPtr + 0x502#64, x24 := 0#64,
      x25 := spF + 0x3a0#64, x26 := a.futPtr + 0x3a0#64, x28 := BitVec.zeroExtend 64 kpkId,
      x29 := rb0.sp - 0x60#64 }
    (hsp := hsp) (h10 := hx10) (h11 := hx11) (h19 := hx19) (h20 := hx20) (h21 := hx21)
    (h22 := hx22) (h23 := hx23) (h24 := hx24) (h25 := hx25) (h26 := hx26) (h28 := hx28) (h29 := hx29)]
  sym_steps
  rw [show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)) = 1#8 by decide]
  sym_call (liftB16AtomOk b16Win161cAtom 0x161c (d.drop_ppi_noop_ok (a.futPtr + 0x3a8#64) .full 1#8))
  sym_bind_regs rDp; have hcsDp := ‹CalleeSavedPreserved _ _›
  have hsimdDp : SimdV10To15Eq rb0 rDp := simdV10To15Eq_upd (simdV10To15Eq_step hsimd6 hcsDp)
  -- Step +0x1664..+0x16b8, join a.futPtr+0x258..0x268 for ldr q0, [x8] at +0x16d4
  sym_steps to 0xb8
  refine reaches_join_u64_pair (a.futPtr + 0x258#64)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  sym_steps to 0xdc; sym_step; sym_bind_regs rCallSt
  have hsimdCSt : SimdV10To15Eq rb0 rCallSt := simdV10To15Eq_upd hsimdDp
  -- Call store_session(a.sessionStorePtr, a.remoteAddrPtr, a.futPtr + 0xe0)
  refine reaches_blr_call (rb := rCallSt) (cap := rem)
    (nextPc := (shiftAtomPl pl bug16MdpClosureAtom.id b16Win161cAtom.id 0x161c).atomAddr
      b16Win161cAtom.id + 0xe0#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (d.store_session_ok a.sessionStorePtr a.remoteAddrPtr (a.futPtr + 0xe0#64) pa6 sa6))
    hspF_al rfl (by dsimp [storeSessionSpec, LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs.boxed32Ptr3TraitSpec]; omega)
    (by dsimp only [storeSessionSpec, LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs.boxed32Ptr3TraitSpec]
        rw [pure_eq_emp ⟨rfl, rfl, rfl, by omega, by omega⟩, emp_sepConj]; sep_frame; exact Entails.rfl)
    fun rSt hcsSt => ?_
  dsimp only [storeSessionSpec, LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs.boxed32Ptr3TraitSpec]; sym_open_inv as ⟨hvt_st⟩
  have hsimdSt : SimdV10To15Eq rb0 rSt := simdV10To15Eq_step hsimdCSt hcsSt
  rw [regs_eq_of_fields rSt
    { rSt with
      sp := spF, x1 := pl.atomAddr storeSessionFutVtAtom.id,
      x19 := a.futPtr, x25 := spF + 0x3a0#64, x28 := spF + 0x210#64, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsSt.sp_eq) (h1 := hvt_st) (h19 := hcsSt.x19_eq) (h25 := hcsSt.x25_eq)
    (h28 := hcsSt.x28_eq) (h29 := hcsSt.x29_eq)]
  sym_steps to 0xfc; sym_step; sym_bind_regs rCallSP
  have hsimdCSP : SimdV10To15Eq rb0 rCallSP := simdV10To15Eq_upd hsimdSt
  -- Call Bug16's mutated store_session::{closure#0} poll! (Eagerly writes sessions/<alice>!)
  refine reaches_blr_call (rb := rCallSP) (cap := rem)
    (nextPc := (shiftAtomPl pl bug16MdpClosureAtom.id b16Win161cAtom.id 0x161c).atomAddr
      b16Win161cAtom.id + 0x100#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (d.bug16_poll_store_session_ok (spF + 0x410#64) rSt.x0 a.sessionStorePtr
        (pl.atomAddr cst8Atom.id) a.remoteAddrPtr (a.futPtr + 0xe0#64)
        .discarded dqR .full entries sessionsDirBytes rName rDev [] (some bobSd1) serBytes
        (pa6 - mallocPhysCost 32) (sa6 - mallocSlotsCost 32)))
    hspF_al rfl (by dsimp [bug16StoreSessionPollSpec]; omega)
    (by dsimp only [bug16StoreSessionPollSpec]
        rw [← b16_ext_addressTextBytes_eq, ← b16_ext_dirOwn_eq, ← b16_ext_cliAddressRef_eq,
          ← b16_ext_fut32Ptr3_eq, show sessionsDirBytes.length = 8 from rfl]
        rw [pure_eq_emp ⟨rfl, rfl, h410_48, hcst8_bnd, hrn_len, hsess_bnd, hsess_enc,
          hwrite_pre, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun rSP hcsSP => ?_
  dsimp only [bug16StoreSessionPollSpec]
  rw [← b16_ext_addressTextBytes_eq, ← b16_ext_dirOwn_eq, ← b16_ext_cliAddressRef_eq,
    ← b16_ext_fut32Ptr3_eq, show sessionsDirBytes.length = 8 from rfl]
  have hsimdSP : SimdV10To15Eq rb0 rSP := simdV10To15Eq_step hsimdCSP hcsSP
  simp only [PollReadyUnitResultOwn, ↓reduceIte]; sym_open_inv as ⟨tail40, _, htl40⟩
  have ht40_sp := split_tail40_for_exit ((spF + 0x410#64) + 8#64) htl40
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at ht40_sp
  sep_rw [Entails.of_eq ht40_sp]
  refine reaches_bupd_sub
    (boxedFut32Ptr3_to_raw m.Block rSt.x0 a.sessionStorePtr a.remoteAddrPtr (a.futPtr + 0xe0#64) 1#8)
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨hsf_ne, hsf_al, hsf_lt⟩
  rw [regs_eq_of_fields rSP
    { rSP with
      sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x25 := spF + 0x3a0#64,
      x27 := a.cxPtr, x28 := spF + 0x210#64, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsSP.sp_eq) (h19 := hcsSP.x19_eq) (h20 := hcsSP.x20_eq) (h25 := hcsSP.x25_eq)
    (h27 := hcsSP.x27_eq) (h28 := hcsSP.x28_eq) (h29 := hcsSP.x29_eq)]
  sym_steps to 0x140; sym_bind_regs rPreSD
  refine b16_drop_fut_noop ctx b16Win161cAtom 0x161c rPreSD spF rem
    (pcEnd := (shiftAtomPl pl bug16MdpClosureAtom.id b16Win161cAtom.id 0x161c).atomAddr
      b16Win161cAtom.id + 0x14c#64)
    (by sep_frame; exact Entails.rfl)
    (fun [_] => by
      sym_branch hdz
      · sym_bind_regs rD0; refine Reaches.mono_pre ?_ (Reaches.refl _ _ _)
        refine Entails.trans ?_ (sepExists_intro _ rD0)
        exact pure_sepConj_intro_left cs_of_fields
          (Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_elim_left _ _))
      · sym_steps; sym_step; sym_bind_regs rCD
        exact reaches_blr_call (rb := rCD) (cap := rem)
          (nextPc := (shiftAtomPl pl bug16MdpClosureAtom.id b16Win161cAtom.id 0x161c).atomAddr
            b16Win161cAtom.id + 0x14c#64)
          (AbiCallOk.mono_ctx (sepConj_elim_right _ _) d.noop_drop_ok)
          hspF_al rfl (by dsimp [noopRetSpec]; omega)
          (by dsimp only [noopRetSpec]; sep_frame; exact Entails.rfl)
          fun rD1 hcsD1 => by
            refine Reaches.mono_pre ?_ (Reaches.refl _ _ _)
            refine Entails.trans ?_ (sepExists_intro _ rD1)
            exact pure_sepConj_intro_left (CalleeSavedPreserved.trans cs_of_fields hcsD1)
              (Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_elim_left _ _)))
    fun rSD hcsSD => ?_
  have hsimdSD : SimdV10To15Eq rb0 rSD := simdV10To15Eq_step (simdV10To15Eq_upd hsimdSP) hcsSD
  rw [regs_eq_of_fields rSD
    { rSD with
      sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := rSt.x0,
      x23 := resultOkNeg2Word, x24 := pl.atomAddr storeSessionFutVtAtom.id,
      x25 := spF + 0x3a0#64, x27 := a.cxPtr, x28 := spF + 0x210#64, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsSD.sp_eq) (h19 := hcsSD.x19_eq) (h20 := hcsSD.x20_eq) (h21 := hcsSD.x21_eq)
    (h23 := hcsSD.x23_eq) (h24 := hcsSD.x24_eq) (h25 := hcsSD.x25_eq) (h27 := hcsSD.x27_eq)
    (h28 := hcsSD.x28_eq) (h29 := hcsSD.x29_eq)]
  sym_steps
  sym_call (liftB16SymOk b16Win161cAtom 0x161c
    (d.dealloc_ok rSt.x0 32
      (pa6 - mallocPhysCost 32 - bug16StoreSessionPhys sops.sessPollPhys)
      (sa6 - mallocSlotsCost 32 - bug16StoreSessionSlots sops.sessPollSlots)))
  sym_bind_regs rSF; have hcsSF := ‹CalleeSavedPreserved _ _›
  have hsimdSF : SimdV10To15Eq rb0 rSF := simdV10To15Eq_upd (simdV10To15Eq_step hsimdSD hcsSF)
  sym_steps; sym_bind_regs r7
  exit_b16_to ctx 0x1784#64
  -- Restore CliAddressOwn, MdpArgsBlock, and forget entire future[0x250..0x7e8] & stack[0..0xca0]
  refine reaches_apply_sub (sepImp_mp_swap
      (CliAddressRef m.Block a.remoteAddrPtr dqR rName rDev ∗ ptsTo (a.remoteAddrPtr + 25#64) dqR pad7R)
      (CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev))
    (by sep_frame; exact Entails.rfl) ?_
  sep_rw [Entails.of_eq harg88.symm]
  -- Forget future[0x250..0x7e8] into ptsToUninit (a.futPtr + 0x250#64) 0x598
  refine reaches_forget_u64 (a.futPtr + 0x250#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (a.futPtr + 0x258#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (a.futPtr + 0x268#64) 4 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (a.futPtr + 0x26c#64) 4 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x270#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x278#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x280#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x288#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (a.futPtr + 0x2a8#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (a.futPtr + 0x2b8#64) 4 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x2d8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x2e0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x340#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x398#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u8 (a.futPtr + 0x3a0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x408#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x410#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x418#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x420#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x428#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x430#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x478#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x480#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x488#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x490#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x498#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u8 (a.futPtr + 0x501#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u8 (a.futPtr + 0x502#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x250#64) 8 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x250#64) 24 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x250#64) 28 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x250#64) 32 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x250#64) 40 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x250#64) 48 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x250#64) 56 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x250#64) 64 0x18 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x250#64) 0x58 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x250#64) 0x68 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x250#64) 0x6c 0x1c (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x250#64) 0x88 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x250#64) 0x90 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x250#64) 0x98 0x58 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x250#64) 0xf0 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x250#64) 0xf8 0x50 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x250#64) 0x148 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x250#64) 0x150 1 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x250#64) 0x151 7 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x250#64) 0x158 0x60 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x250#64) 0x1b8 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x250#64) 0x1c0 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x250#64) 0x1c8 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x250#64) 0x1d0 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x250#64) 0x1d8 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x250#64) 0x1e0 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x250#64) 0x1e8 0x40 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x250#64) 0x228 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x250#64) 0x230 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x250#64) 0x238 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x250#64) 0x240 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x250#64) 0x248 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x250#64) 0x250 0x61 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x250#64) 0x2b1 1 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x250#64) 0x2b2 1 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x250#64) 0x2b3 5 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x250#64) 0x2b8 0x2e0 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  -- Forget stack[0..0xca0] into ptsToUninit spF 0xca0
  sep_rw [Entails.of_eq ht40_sp.symm]
  refine reaches_forget_u64 (spF + 0x80#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xa0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xa8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xb0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xc0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (spF + 0x250#64) 32 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo_len (spF + 0x270#64) 4 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x410#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x418#64) 40 htl40 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x410#64) 8 40 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  sep_rw [Entails.of_eq hspc8_sp.symm]
  refine reaches_merge_uninit spF 0x80 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x88 0x18 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0xa0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0xa8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0xb0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0xb8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0xc0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0xc8 0xbd8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by dsimp only [MdpArgsBlock, spF]; sep_perm)
    (hk (pa6 - mallocPhysCost 32 - bug16StoreSessionPhys sops.sessPollPhys)
      (sa6 - mallocSlotsCost 32 - bug16StoreSessionSlots sops.sessPollSlots) r7
      (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimdSF))

end BugInjection.Proofs.Computational.Bug16.DecryptPrekey2
