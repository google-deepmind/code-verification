/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekey2
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.Spec
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.HrmSpecs
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol2
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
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
import BugInjection.Proofs.Computational.Tier1a.SubAtomTransfer

/-!
# `Natural/Bug33` `message_decrypt_prekey` Stage A Part 3 (`Bug33DecryptPrekey3`)

Proves Steps 6a (`0x35d0 -> 0x0668 -> 0x095c -> 0x0fc0 -> 0x08bc`:
`get_identity_key_pair`, `is_same_account`, `initialize_bob_session`,
`get_local_registration_id`) and 6b (`0x08bc -> 0x09f4 -> 0x150c -> 0x15b0`:
poll `local_reg_id`, `SessionRecord::promote_state`, drop `KemKeyPairOwn` and
`process_prekey_impl`, pack `12`-byte `Bug33` `PreKeyOffsets`) directly against
`Bug33DecryptPrekeyCtx pl` with zero `SampleNttExcuseCtx` and zero `CliHrmLoadedCtx`.
-/

@[expose] public section

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

namespace BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekey3

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved AbiCallOk
  StackBelow Reaches emp regsOwn ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128
  ptsToUninit fdCredit fsEntries emp_sepConj sepConj_emp sepConj_assoc
  sepConj_mono_left sepConj_mono_right sepConj_elim_left sepConj_elim_right
  sepExists_elim sepExists_intro sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_elim_left pure_sepConj_intro_left sepImp_intro pers_dup
  ptsTo_append
)
open AtomSep.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoGames.MLKEM (Kyber1024DecapsTerminates)
open CryptoGames.LibsignalSession (
  ShaCompress PublicKey PrivateKey IdentityKey KeyPair
)
open CryptoGames.LibsignalSessionApi (KyberPayload PreKeySignalMessage)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimePlacement)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  resultOkNeg2Word RustBoxSliceOwn PublicKeyAt PrivateKeyAt IdentityKeyAt
  IdentityKeyPairAt KeyPairAt KemKeyPairOwn ProtoSessionData SessionStructureOwn
  SessionRecordRawOwn SignalMessageOwn
)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  CliAddressOwn OptPreKeyIdAt OptKeyPairAt OptKyberPayloadOwn PreKeySignalMessageOwn
  RecipientParamsOwn DirOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  getIdentityKeyPairFutVtAtom getLocalRegistrationIdFutVtAtom
  noopRetSpec noopRetSpec_frameX16 noopRetSpec_frameX30
  cliAddressOwn_to_protocolAddressOwn protocolAddressOwn_to_cliAddressOwn
  DirValidRead StoresTraitVtablesLoaded idKeyPairFileBytes regIdFileBytes
  evalGetIdentityKeyPair evalGetLocalRegId
  PollReadyIdentityKeyPairResultOwn PollReadyU32ResultOwn BoxedFuture16SelfOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (
  boxed16SelfTraitSpec boxed16SelfTraitSpec_frameX16 boxed16SelfTraitSpec_frameX30
  getIdentityKeyPairSpec getIdentityKeyPairPollSpec
  getIdentityKeyPairPollSpec_frameX16 getIdentityKeyPairPollSpec_frameX30
  getLocalRegistrationIdSpec getLocalRegistrationIdPollSpec
  getLocalRegistrationIdPollSpec_frameX16 getLocalRegistrationIdPollSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps CliExtStoresSpqr)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (SessionStructureResultOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (
  isSameAccountBool identityKeyIsSameAccountSpec_frameX16
  identityKeyIsSameAccountSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol2 (
  sessionRecordPromoteStateSpec sessionRecordPromoteStateSpec_frameX16
  sessionRecordPromoteStateSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (
  initializeBobSessionSpec initializeBobSessionSpec_frameX16
  initializeBobSessionSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (
  shiftAtomPl shiftAtomAddr shiftAtomPl_no_veneers
)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  messageDecryptPrekeyClosureAtom dropGlueProcessPrekeyImplNoopSpec
  dropGlueProcessPrekeyImplNoopSpec_frameX16
  dropGlueProcessPrekeyImplNoopSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (
  pure_eq_emp ptsToU64_pair_eq reloc_sessionStructure reaches_forget_reloc
)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 reaches_merge_uninit
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (
  reloc_keyPair reloc_pubKey reloc_idKey relocHead_sessionStructure
  split_ptsTo_word64 reaches_materialize_uninit reaches_blr_call
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (
  reaches_forget_ptsTo_len reaches_forget_u64 reaches_forget_u8
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (reaches_apply_sub)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (
  MdpSavedRegs SimdV10To15Eq simdV10To15Eq_step BoxedFutRawOwn boxedFut16Self_to_raw
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 (
  MdpFrontArgs MdpFrontArgsValid MdpArgsBlock regs_eq_of_fields simdV10To15Eq_upd
  sepImp_mp_swap reaches_pers_extract reaches_bupd_sub reaches_with_fut_vt
  exit_mdpSub split_ptsTo_word32 split_uninit
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2a (
  reaches_bind_framed reaches_forget_u32
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2b (
  readSlice_7_0_4 readSlice_7_3_4 readSlice_8_1_4 readSlice_8_4_4
  writeSlice_7_0 writeSlice_7_3 leBytes32_word32_4 zext64_trunc32 trunc8_zext64
  orr_wzr_trunc32 obtain_bytes7 rustBoxSlice_ptr_lens reaches_step_sub
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2e (
  leBytes128_pair32_eq leBytes128_drop16_eq readSlice_0_32
  reloc_kemKeyPair reloc_optKeyPair reloc_idKeyPair split_ptsTo32_dq
  split_id_kp_sret_1 split_ptsTo65_qwords4_u8 pksm_lens_bob
  reaches_forget_recipientParams_keep_kem
  word128_leBytes128_pair_0 word128_leBytes128_pair_16
)
open BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekeyAtoms (
  Bug33DecryptPrekeyCtx bug33MdpWin_0668 bug33MdpWin_08bc bug33MdpWin_095c
  bug33MdpWin_09f4 bug33MdpWin_0fc0 bug33MdpWin_150c bug33MdpWin_35d0
)
open BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekeyBase (
  bug33_drop_glue_ppi_noop_ok bug33_memcpy_uninit_ok reaches_with_bug33Mdp
  vt_slot_get_id_kp_of_vt vt_slot_get_local_reg_of_vt
)
open BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekey1 (
  Bug33PpiEnv liftBug33MdpAtomOk liftBug33MdpSymOk ptsTo_drop_future_dealloc
  reaches_forget_u128
)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  noopRetSpec_frameX16 noopRetSpec_frameX30
  boxed16SelfTraitSpec_frameX16 boxed16SelfTraitSpec_frameX30
  getIdentityKeyPairPollSpec_frameX16 getIdentityKeyPairPollSpec_frameX30
  getLocalRegistrationIdPollSpec_frameX16 getLocalRegistrationIdPollSpec_frameX30
  identityKeyIsSameAccountSpec_frameX16 identityKeyIsSameAccountSpec_frameX30
  initializeBobSessionSpec_frameX16 initializeBobSessionSpec_frameX30
  sessionRecordPromoteStateSpec_frameX16 sessionRecordPromoteStateSpec_frameX30
  dropGlueProcessPrekeyImplNoopSpec_frameX16 dropGlueProcessPrekeyImplNoopSpec_frameX30
  readSlice_7_0_4 readSlice_7_3_4 readSlice_8_1_4 readSlice_8_4_4
  writeSlice_7_0 writeSlice_7_3 leBytes32_word32_4 zext64_trunc32 trunc8_zext64
  orr_wzr_trunc32 word128_leBytes128_pair_0 word128_leBytes128_pair_16

local macro "exit_mdp3_to " c:term:max targetOff:term : tactic =>
  `(tactic| (
    apply exit_mdpSub $c $targetOff
    on_goal 1 => (
      dsimp only [shiftAtomPl, shiftAtomAddr]
      simp only [BEq.rfl, ↓reduceIte, BitVec.sub_eq_add_neg,
        BitVec.add_assoc, BitVec.reduceAdd]
      try rfl)))

/-! ## 1. Local Pure Lenses & `RecipientParamsOwn` Packer at `+0x638` -/

private theorem bug33_pack_recipientParams (block : BitVec 64 → Nat → SepProp)
    (futPtr ctPtr : BitVec 64) (ourIk : IdentityKey) (ourIdSk : PrivateKey)
    (ourSpkKp : KeyPair) (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec : List (BitVec 8)) (ourOpkKp : Option KeyPair)
    (selfSess : Bool) (pad6 : List (BitVec 8))
    (hfut_lt : futPtr.toNat + 0x7d8 ≤ 2 ^ 64) (hl6 : pad6.length = 6) :
    (ptsTo (futPtr + 0x638#64) .full ourIk.publicKey.bytes.toList ∗
     ptsTo (futPtr + 0x658#64) .full ourIdSk.bytes.toList ∗
     ptsTo (futPtr + 0x678#64) .full ourSpkKp.publicKey.bytes.toList ∗
     ptsTo (futPtr + 0x698#64) .full ourSpkKp.privateKey.bytes.toList ∗
     ptsTo (futPtr + 0x6b8#64) .full theirIk.publicKey.bytes.toList ∗
     ptsTo (futPtr + 0x6d8#64) .full theirEk.bytes.toList ∗
     KemKeyPairOwn block (futPtr + 0x6f8#64) .full kpkPub kpkSec ∗
     ptsToU64 (futPtr + 0x718#64) .full (ctPtr + 0x90#64) ∗
     OptKeyPairAt (futPtr + 0x720#64) .full ourOpkKp ∗
     ptsTo (futPtr + 0x761#64) .full
       [BitVec.truncate 8 (if selfSess then 1#64 else 0#64)] ∗
     ptsTo (futPtr + 0x762#64) .full pad6) ⊢
    RecipientParamsOwn block (futPtr + 0x638#64) (ctPtr + 0x90#64) .full
      ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess := by
  have hsb : BitVec.truncate 8 (if selfSess then 1#64 else 0#64) =
      if selfSess then 1#8 else 0#8 := by cases selfSess <;> rfl
  rw [hsb]; unfold RecipientParamsOwn
  refine Entails.trans ?_ (sepExists_intro _ pad6)
  dsimp only [IdentityKeyPairAt, KeyPairAt, IdentityKeyAt, PublicKeyAt,
    PrivateKeyAt, ptsToU8]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  repeat rw [pure_eq_emp (by first | exact ⟨by bv_omega, hl6⟩ | bv_omega)]
  simp only [emp_sepConj]; sep_perm

private theorem sessionStructure_regIds_lens (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (sd : ProtoSessionData) (remReg locReg : BitVec 32) :
    SessionStructureOwn block ptr .full sd ⊢
      ptsToU32 (ptr + 0x150#64) .full sd.remoteRegistrationId ∗
      ptsToU32 (ptr + 0x154#64) .full sd.localRegistrationId ∗
      ((ptsToU32 (ptr + 0x150#64) .full remReg ∗
        ptsToU32 (ptr + 0x154#64) .full locReg) -∗
        SessionStructureOwn block ptr .full
          { sd with remoteRegistrationId := remReg, localRegistrationId := locReg }) := by
  unfold SessionStructureOwn
  refine pure_sepConj_elim_left fun hbnd => ?_
  let Rest :=
    LibsignalBinary.Proofs.Protocol.DefsLayout.RustVecU8Own block ptr .full
      sd.localIdentityPublic ∗
    LibsignalBinary.Proofs.Protocol.DefsLayout.RustVecU8Own block (ptr + 0x18#64) .full
      sd.remoteIdentityPublic ∗
    LibsignalBinary.Proofs.Protocol.DefsLayout.RustVecU8Own block (ptr + 0x30#64) .full
      sd.rootKey ∗
    LibsignalBinary.Proofs.Protocol.DefsLayout.VecProtoChainOwn block (ptr + 0x48#64) .full
      sd.receiverChains ∗
    LibsignalBinary.Proofs.Protocol.DefsLayout.RustVecU8Own block (ptr + 0x60#64) .full
      sd.aliceBaseKey ∗
    LibsignalBinary.Proofs.Protocol.DefsLayout.RustVecU8Own block (ptr + 0x78#64) .full
      sd.pqRatchetState ∗
    LibsignalBinary.Proofs.Protocol.DefsLayout.OptProtoChainOwn block (ptr + 0x90#64) .full
      sd.senderChain ∗
    LibsignalBinary.Proofs.Protocol.DefsLayout.OptPendingPreKeyOwn block (ptr + 0xf8#64)
      .full sd.pendingPreKey ∗
    LibsignalBinary.Proofs.Protocol.DefsLayout.OptPendingKyberOwn block (ptr + 0x128#64)
      .full sd.pendingKyberPreKey ∗
    ptsToU32 (ptr + 0x148#64) .full sd.sessionVersion ∗
    ptsToU32 (ptr + 0x14c#64) .full sd.previousCounter
  refine Entails.trans (by dsimp only [Rest]; sep_perm :
      _ ⊢ ptsToU32 (ptr + 0x150#64) .full sd.remoteRegistrationId ∗
        ptsToU32 (ptr + 0x154#64) .full sd.localRegistrationId ∗ Rest)
    (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
  dsimp only [Rest]; rw [pure_eq_emp hbnd, emp_sepConj]; sep_perm

private theorem sepExists_mul_elim {α : Type _} {P : α → SepProp} {R Q : SepProp}
    (h : ∀ x, P x ∗ R ⊢ Q) : (∃ₛ x, P x) ∗ R ⊢ Q :=
  Entails.trans
    (AtomSep.sepConj_mono_left R (sepExists_elim fun x => sepImp_intro (h x)))
    (AtomSep.sepImp_mp R Q)

private theorem pure_mul_elim {φ : Prop} {P R Q : SepProp}
    (h : φ → P ∗ R ⊢ Q) : (⌜φ⌝ ∗ P) ∗ R ⊢ Q :=
  Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left h)

private theorem bug33_pksm_pko_lens (block : BitVec 64 → Nat → SepProp)
    (ctPtr : BitVec 64) (dqCt : Dfrac) (pm : PreKeySignalMessage)
    (kp : KyberPayload) (innerAddrs : Option (List (BitVec 8)))
    (hkp : pm.kyberPayload = some kp) :
    PreKeySignalMessageOwn block ctPtr dqCt pm innerAddrs ⊢
      ∃ₛ (kpCtPtr : BitVec 64), ⌜kpCtPtr ≠ 0#64⌝ ∗
        ptsToU64 (ctPtr + 0x90#64) dqCt kpCtPtr ∗
        ptsToU32 (ctPtr + 0xa0#64) dqCt kp.preKeyId ∗
        ptsToU32 (ctPtr + 0xe8#64) dqCt pm.registrationId ∗
        ptsToU32 (ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗
        ((ptsToU64 (ctPtr + 0x90#64) dqCt kpCtPtr ∗
          ptsToU32 (ctPtr + 0xa0#64) dqCt kp.preKeyId ∗
          ptsToU32 (ctPtr + 0xe8#64) dqCt pm.registrationId ∗
          ptsToU32 (ctPtr + 0xec#64) dqCt pm.signedPreKeyId) -∗
          PreKeySignalMessageOwn block ctPtr dqCt pm innerAddrs) := by
  unfold PreKeySignalMessageOwn
  refine sepExists_elim fun pad7 => pure_sepConj_elim_left fun ⟨h248, hl7⟩ => ?_
  rw [hkp]
  refine Entails.trans (by sep_frame; try exact Entails.rfl :
    _ ⊢ OptKyberPayloadOwn block (ctPtr + 0x90#64) dqCt (some kp) ∗ _) ?_
  dsimp only [OptKyberPayloadOwn]
  refine sepExists_mul_elim fun pad4 => pure_mul_elim fun ⟨h24, hl4⟩ => ?_
  sep_rw [rustBoxSlice_ptr_lens block (ctPtr + 0x90#64) dqCt kp.ciphertext]
  refine sepExists_mul_elim fun kpCtPtr => pure_mul_elim fun hne => ?_
  refine Entails.trans ?_ (sepExists_intro _ kpCtPtr)
  rw [pure_eq_emp hne, emp_sepConj,
    show (ctPtr + 0x90#64) + 16#64 = ctPtr + 0xa0#64 by bv_omega]
  let Rest :=
    SignalMessageOwn block ctPtr dqCt pm.message innerAddrs ∗
    OptPreKeyIdAt (ctPtr + 0x78#64) dqCt pm.preKeyId ∗
    RustBoxSliceOwn block (ctPtr + 0x80#64) dqCt pm.serialized ∗
    (ptsToU64 (ctPtr + 0x90#64) dqCt kpCtPtr -∗
      RustBoxSliceOwn block (ctPtr + 0x90#64) dqCt kp.ciphertext) ∗
    ptsTo ((ctPtr + 0x90#64) + 20#64) dqCt pad4 ∗
    PublicKeyAt (ctPtr + 0xa8#64) dqCt pm.baseKey ∗
    IdentityKeyAt (ctPtr + 0xc8#64) dqCt pm.identityKey ∗
    ptsToU8 (ctPtr + 0xf0#64) dqCt pm.messageVersion ∗
    ptsTo (ctPtr + 0xf1#64) dqCt pad7
  refine Entails.trans (by dsimp only [Rest]; sep_perm :
      _ ⊢ ptsToU64 (ctPtr + 0x90#64) dqCt kpCtPtr ∗
        ptsToU32 (ctPtr + 0xa0#64) dqCt kp.preKeyId ∗
        ptsToU32 (ctPtr + 0xe8#64) dqCt pm.registrationId ∗
        ptsToU32 (ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗ Rest)
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepImp_intro ?_)))))
  dsimp only [Rest]
  sep_rw [sepImp_mp_swap (ptsToU64 (ctPtr + 0x90#64) dqCt kpCtPtr)
    (RustBoxSliceOwn block (ctPtr + 0x90#64) dqCt kp.ciphertext)]
  refine Entails.trans ?_ (sepExists_intro _ pad7)
  rw [pure_eq_emp ⟨h248, hl7⟩, emp_sepConj]
  have hpk_kp :
      (ptsToU32 (ctPtr + 0xa0#64) dqCt kp.preKeyId ∗
       ptsTo ((ctPtr + 0x90#64) + 20#64) dqCt pad4 ∗
       RustBoxSliceOwn block (ctPtr + 0x90#64) dqCt kp.ciphertext) ⊢
      ∃ₛ pad4' : List (BitVec 8),
        ⌜(ctPtr + 0x90#64).toNat + 24 ≤ 2 ^ 64 ∧ pad4'.length = 4⌝ ∗
        RustBoxSliceOwn block (ctPtr + 0x90#64) dqCt kp.ciphertext ∗
        ptsToU32 (ctPtr + 0xa0#64) dqCt kp.preKeyId ∗
        ptsTo ((ctPtr + 0x90#64) + 20#64) dqCt pad4' := by
    refine Entails.trans ?_ (sepExists_intro _ pad4)
    rw [pure_eq_emp ⟨h24, hl4⟩, emp_sepConj]; sep_perm
  sep_rw [hpk_kp]; sep_perm

private theorem split_tail36_u32_qwords4 (p : BitVec 64)
    {tail36 : List (BitVec 8)} (hlen : tail36.length = 36) :
    ptsTo p .full tail36 =
      (ptsToU32 p .full (word32OfBytesLE tail36 0) ∗
       ptsToU64 (p + 4#64) .full (word64OfBytesLE (tail36.drop 4) 0) ∗
       ptsToU64 (p + 12#64) .full (word64OfBytesLE (tail36.drop 12) 0) ∗
       ptsToU64 (p + 20#64) .full (word64OfBytesLE (tail36.drop 20) 0) ∗
       ptsToU64 (p + 28#64) .full (word64OfBytesLE (tail36.drop 28) 0)) := by
  rw [split_ptsTo_word32 p (n := 32) (by omega),
    split_ptsTo_word64 (p + 4#64) (n := 24) (by simp [hlen]),
    split_ptsTo_word64 ((p + 4#64) + 8#64) (n := 16) (by simp [hlen]),
    split_ptsTo_word64 (((p + 4#64) + 8#64) + 8#64) (n := 8) (by simp [hlen]),
    split_ptsTo_word64 ((((p + 4#64) + 8#64) + 8#64) + 8#64) (n := 0) (by simp [hlen])]
  have hnil : List.drop 8 (List.drop 8 (List.drop 8 (List.drop 8 (List.drop 4 tail36)))) = [] := by
    simp [hlen]
  rw [hnil, AtomSep.ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

private theorem bug33_pko_bfi (kpkId : BitVec 32) :
    let x20 : BitVec 64 := 1#64 ||| (kpkId.zeroExtend 64 <<< 32)
    (1#64 &&& 0xff#64) ||| (((x20 >>> 8) &&& 0x00ffffffffffffff#64) <<< 8) = x20 := by
  dsimp only; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, hi, decide_true,
    Bool.true_and]
  by_cases h8 : i < 8
  · have h32 : i < 32 := by omega
    have hff : (0xff#64 : BitVec 64).getLsbD i = true := by
      have : (0xff#64 : BitVec 64) = BitVec.setWidth 64 (BitVec.allOnes 8) := by decide
      rw [this, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
      simp [h8, hi]
    simp [h8, h32, hff]
  · have hadd : 8 + (i - 8) = i := by omega
    have hne0 : i ≠ 0 := by omega
    have hmask : (0x00ffffffffffffff#64 : BitVec 64).getLsbD (i - 8) = true := by
      have : (0x00ffffffffffffff#64 : BitVec 64) = BitVec.allOnes 64 >>> 8 := by decide
      rw [this, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_allOnes]
      simp [hadd, hi]
    simp [h8, hi, hadd, hne0, hmask]

/-! ## 2. Bob Staging Pre (`0x0fc0 -> 0x10c0`) & Post (`0x10c0 -> 0x114c`) -/

set_option maxHeartbeats 500000 in
private theorem bug33_stage_bob_pre_0fc0 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ctx : SepProp) [SepPersistent ctx]
    [SepPersistent (CodeAtomLoaded bug33MdpWin_0fc0
      (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id bug33MdpWin_0fc0.id 0xfc0) ∗ ctx)]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {abortPre : SepProp}
    (hp : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (rb0 r : MachineRegs) (spF : BitVec 64) (rem : Nat)
    (dqCt dqLoc dqRem : Dfrac) (lName rName : List (BitVec 8)) (lDev rDev : BitVec 8)
    (pm : PreKeySignalMessage) (ourIk : IdentityKey) (ourIdSk : PrivateKey)
    (ourSpkKp : KeyPair) (kemBs opkBs : List (BitVec 8))
    (hlKem : kemBs.length = 32) (hlOpk : opkBs.length = 65)
    (a0 a1 a2 a3 a4 a5 a6 a63 : BitVec 8) (skHead7 : List (BitVec 8))
    (wMid0 wMid1 wMid2 wMid3 wMid4 wMid5 w55 : BitVec 64)
    (hfold_ik : (ptsTo (a.futPtr + 0x778#64) .full [a0, a1, a2, a3, a4, a5, a6] ∗
      ptsToU64 ((a.futPtr + 0x778#64) + 7#64) .full wMid0 ∗
      ptsToU64 ((a.futPtr + 0x778#64) + 15#64) .full wMid1 ∗
      ptsToU64 ((a.futPtr + 0x778#64) + 23#64) .full wMid2 ∗
      ptsToU64 ((a.futPtr + 0x778#64) + 31#64) .full wMid3) ⊢
      ptsTo (a.futPtr + 0x778#64) .full ourIk.publicKey.bytes.toList ∗
      ptsTo ((a.futPtr + 0x778#64) + 32#64) .full skHead7)
    (hfold_sk : (ptsTo ((a.futPtr + 0x778#64) + 32#64) .full skHead7 ∗
      ptsToU64 ((a.futPtr + 0x778#64) + 39#64) .full wMid4 ∗
      ptsToU64 ((a.futPtr + 0x778#64) + 47#64) .full wMid5 ∗
      ptsToU64 ((a.futPtr + 0x778#64) + 55#64) .full w55 ∗
      ptsToU8 ((a.futPtr + 0x778#64) + 63#64) .full a63) ⊢
      ptsTo ((a.futPtr + 0x778#64) + 32#64) .full ourIdSk.bytes.toList)
    (hven : ∀ id off, pl.veneerAt id off = none)
    (ha : MdpFrontArgsValid a)
    (_hsp_lt : spF.toNat + 0xc70 ≤ 2 ^ 64) (hspF_al : spF.toNat % 16 = 0)
    (hrem : 1184 ≤ rem)
    (hr_sp : r.sp = spF) (hr_19 : r.x19 = a.futPtr)
    (hr_23 : r.x23 = wMid1) (hr_25 : r.x25 = wMid4) (hr_26 : r.x26 = wMid0)
    (hr_27 : r.x27 = a.pollSretPtr) (hr_28 : r.x28 = spF + 0x360#64)
    (hr_29 : r.x29 = spF + 0xc70#64) (hsimd : SimdV10To15Eq rb0 r) :
    let plS := shiftAtomPl pl messageDecryptPrekeyClosureAtom.id bug33MdpWin_0fc0.id 0xfc0
    Reaches onExit (plS.atomAddr bug33MdpWin_0fc0.id + 0#64)
      ((CodeAtomLoaded bug33MdpWin_0fc0 plS ∗ ctx) ∗ regsOwn r ∗ StackBelow spF rem ∗
       Bug33PpiEnv pl a ∗
       KeyPairAt (a.futPtr + 0x378#64) .full ourSpkKp ∗
       ptsTo (a.futPtr + 0x3b8#64) .full kemBs ∗
       ptsToU64 (a.futPtr + 0x468#64) .full (a.ctPtr + 0x90#64) ∗
       ptsTo (a.futPtr + 0x490#64) .full opkBs ∗
       ptsToU8 (a.futPtr + 0x4d1#64) .full 1#8 ∗
       ptsToUninit (a.futPtr + 0x778#64) 0x40 ∗
       CliAddressOwn m.Block a.localAddrPtr dqLoc lName lDev ∗
       CliAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev ∗
       PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗
       IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey ∗
       ptsToU64 (spF + 0xa0#64) .full wMid5 ∗
       ptsToU64 (spF + 0xb0#64) .full (a.futPtr + 0x378#64) ∗
       ptsToU64 (spF + 0xd0#64) .full wMid3 ∗
       ptsToU64 (spF + 0xe0#64) .full wMid2 ∗
       ptsTo (spF + 0x3b8#64) .full [a0, a1, a2, a3, a4, a5, a6] ∗
       ptsToUninit (spF + 0x3d0#64) 65 ∗ ptsToUninit (spF + 0x550#64) 32 ∗
       ptsToUninit (spF + 0x690#64) 32 ∗ ptsToUninit (spF + 0x7d0#64) 32 ∗
       ptsToUninit (spF + 0x920#64) 64 ∗ ptsToUninit (spF + 0xa80#64) 64 ∗
       ptsToU64 (spF + 0xbe0#64) .full w55 ∗ ptsToU8 (spF + 0xbe8#64) .full a63)
      (fun pc' => ⌜pc' = plS.atomAddr bug33MdpWin_0fc0.id + 0x100#64⌝ ∗
        ∃ₛ rSa, ⌜rSa.sp = spF ∧
          rSa.x0 = (if isSameAccountBool ourIk lName pm.identityKey rName
            then 1#64 else 0#64) ∧
          rSa.x19 = a.futPtr ∧ rSa.x20 = a.ctPtr + 0x90#64 ∧
          rSa.x21 = spF + 0xa80#64 ∧ rSa.x22 = spF + 0x920#64 ∧
          rSa.x23 = a.futPtr + 0x378#64 ∧ rSa.x27 = a.pollSretPtr ∧
          rSa.x28 = spF + 0x360#64 ∧ rSa.x29 = spF + 0xc70#64 ∧
          SimdV10To15Eq rb0 rSa⌝ ∗
        regsOwn rSa ∗ StackBelow spF rem ∗ Bug33PpiEnv pl a ∗
        KeyPairAt (a.futPtr + 0x378#64) .full ourSpkKp ∗
        ptsToUninit (a.futPtr + 0x3b8#64) 0x20 ∗
        ptsToU64 (a.futPtr + 0x468#64) .full (a.ctPtr + 0x90#64) ∗
        ptsToUninit (a.futPtr + 0x490#64) 65 ∗
        ptsToU8 (a.futPtr + 0x4d1#64) .full 0#8 ∗
        ptsToUninit (a.futPtr + 0x778#64) 0x40 ∗
        CliAddressOwn m.Block a.localAddrPtr dqLoc lName lDev ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev ∗
        PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗
        IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey ∗
        ptsToUninit (spF + 0xa0#64) 8 ∗
        ptsToU64 (spF + 0xb0#64) .full (a.futPtr + 0x378#64) ∗
        ptsToUninit (spF + 0xd0#64) 8 ∗ ptsToUninit (spF + 0xe0#64) 8 ∗
        ptsToUninit (spF + 0x3b8#64) 7 ∗
        ptsToU128 (spF + 0x3d0#64) .full (word128OfBytesLE opkBs 0) ∗
        ptsTo (spF + 0x3e0#64) .full
          (leBytes128 (word128OfBytesLE (opkBs.drop 16) 0) ++
           leBytes128 (word128OfBytesLE (opkBs.drop 32) 0)) ∗
        ptsToU128 (spF + 0x400#64) .full (word128OfBytesLE (opkBs.drop 48) 0) ∗
        ptsToU8 (spF + 0x410#64) .full (opkBs.getD 64 0#8) ∗
        ptsTo (spF + 0x550#64) .full kemBs ∗
        ptsTo (spF + 0x690#64) .full pm.identityKey.publicKey.bytes.toList ∗
        ptsToU128 (spF + 0x7d0#64) .full (word128OfBytesLE pm.baseKey.bytes.toList 0) ∗
        ptsToU128 (spF + 0x7e0#64) .full
          (word128OfBytesLE (pm.baseKey.bytes.toList.drop 16) 0) ∗
        ptsTo (spF + 0x920#64) .full ourIk.publicKey.bytes.toList ∗
        ptsTo (spF + 0x940#64) .full ourIdSk.bytes.toList ∗
        ptsTo (spF + 0xa80#64) .full ourSpkKp.publicKey.bytes.toList ∗
        ptsTo (spF + 0xaa0#64) .full ourSpkKp.privateKey.bytes.toList ∗
        ptsToUninit (spF + 0xbe0#64) 9) := by
  dsimp only
  let plS := shiftAtomPl pl messageDecryptPrekeyClosureAtom.id bug33MdpWin_0fc0.id 0xfc0
  have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have _ := hspF_al; have _ := hrem
  have hcode : CodeAtomLoaded bug33MdpWin_0fc0 plS ∗ ctx ⊢
      CodeAtomLoaded bug33MdpWin_0fc0 plS := sepConj_elim_left _ _
  have hvfc := shiftAtomPl_no_veneers (parentId := messageDecryptPrekeyClosureAtom.id)
    (subId := bug33MdpWin_0fc0.id) (startOff := 0xfc0) hven bug33MdpWin_0fc0.id 0xfc
  have _ := hcode; have _ := hvfc
  (conv => arg 3; dsimp only [Bug33PpiEnv, KeyPairAt, IdentityKeyAt, PublicKeyAt,
    PrivateKeyAt])
  sym_open_inv as ⟨_, _, _, hb_bk, hb_ik⟩
  refine reaches_apply_sub
    (cliAddressOwn_to_protocolAddressOwn m.Block a.localAddrPtr dqLoc lName lDev)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨lDev32, hlDev⟩
  refine reaches_apply_sub
    (cliAddressOwn_to_protocolAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨rDev32, hrDev⟩
  have h778_sp : ptsToUninit (a.futPtr + 0x778#64) 0x40 =
      (ptsToUninit (a.futPtr + 0x778#64) 7 ∗
       ptsToUninit (a.futPtr + 0x77f#64) 8 ∗ ptsToUninit (a.futPtr + 0x787#64) 8 ∗
       ptsToUninit (a.futPtr + 0x78f#64) 8 ∗ ptsToUninit (a.futPtr + 0x797#64) 8 ∗
       ptsToUninit (a.futPtr + 0x79f#64) 8 ∗ ptsToUninit (a.futPtr + 0x7a7#64) 8 ∗
       ptsToUninit (a.futPtr + 0x7af#64) 8 ∗ ptsToUninit (a.futPtr + 0x7b7#64) 1) := by
    rw [split_uninit (a.futPtr + 0x778#64) 7 57 0x40,
      show (a.futPtr + 0x778#64) + 7#64 = a.futPtr + 0x77f#64 by bv_omega,
      split_uninit (a.futPtr + 0x77f#64) 8 49 57,
      show (a.futPtr + 0x77f#64) + 8#64 = a.futPtr + 0x787#64 by bv_omega,
      split_uninit (a.futPtr + 0x787#64) 8 41 49,
      show (a.futPtr + 0x787#64) + 8#64 = a.futPtr + 0x78f#64 by bv_omega,
      split_uninit (a.futPtr + 0x78f#64) 8 33 41,
      show (a.futPtr + 0x78f#64) + 8#64 = a.futPtr + 0x797#64 by bv_omega,
      split_uninit (a.futPtr + 0x797#64) 8 25 33,
      show (a.futPtr + 0x797#64) + 8#64 = a.futPtr + 0x79f#64 by bv_omega,
      split_uninit (a.futPtr + 0x79f#64) 8 17 25,
      show (a.futPtr + 0x79f#64) + 8#64 = a.futPtr + 0x7a7#64 by bv_omega,
      split_uninit (a.futPtr + 0x7a7#64) 8 9 17,
      show (a.futPtr + 0x7a7#64) + 8#64 = a.futPtr + 0x7af#64 by bv_omega,
      split_uninit (a.futPtr + 0x7af#64) 8 1 9,
      show (a.futPtr + 0x7af#64) + 8#64 = a.futPtr + 0x7b7#64 by bv_omega]
  have h3d0_sp : ptsToUninit (spF + 0x3d0#64) 65 =
      (ptsToUninit (spF + 0x3d0#64) 16 ∗ ptsToUninit (spF + 0x3e0#64) 32 ∗
       ptsToUninit (spF + 0x400#64) 16 ∗ ptsToUninit (spF + 0x410#64) 1) := by
    rw [split_uninit (spF + 0x3d0#64) 16 49 65,
      show (spF + 0x3d0#64) + 16#64 = spF + 0x3e0#64 by bv_omega,
      split_uninit (spF + 0x3e0#64) 32 17 49,
      show (spF + 0x3e0#64) + 32#64 = spF + 0x400#64 by bv_omega,
      split_uninit (spF + 0x400#64) 16 1 17,
      show (spF + 0x400#64) + 16#64 = spF + 0x410#64 by bv_omega]
  have h7d0_sp : ptsToUninit (spF + 0x7d0#64) 32 =
      (ptsToUninit (spF + 0x7d0#64) 16 ∗ ptsToUninit (spF + 0x7e0#64) 16) := by
    rw [split_uninit (spF + 0x7d0#64) 16 16 32,
      show (spF + 0x7d0#64) + 16#64 = spF + 0x7e0#64 by bv_omega]
  have h920_sp : ptsToUninit (spF + 0x920#64) 64 =
      (ptsToUninit (spF + 0x920#64) 32 ∗ ptsToUninit (spF + 0x940#64) 32) := by
    rw [split_uninit (spF + 0x920#64) 32 32 64,
      show (spF + 0x920#64) + 32#64 = spF + 0x940#64 by bv_omega]
  have ha80_sp : ptsToUninit (spF + 0xa80#64) 64 =
      (ptsToUninit (spF + 0xa80#64) 32 ∗ ptsToUninit (spF + 0xaa0#64) 32) := by
    rw [split_uninit (spF + 0xa80#64) 32 32 64,
      show (spF + 0xa80#64) + 32#64 = spF + 0xaa0#64 by bv_omega]
  have hopk_s := split_ptsTo65_qwords4_u8 (a.futPtr + 0x490#64) hlOpk
  have hbk_s := split_ptsTo32_dq (a.ctPtr + 0xa8#64) dqCt
    (bs := pm.baseKey.bytes.toList) pm.baseKey.bytes.2
  have hik_s := split_ptsTo32_dq (a.ctPtr + 0xc8#64) dqCt
    (bs := pm.identityKey.publicKey.bytes.toList) pm.identityKey.publicKey.bytes.2
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hfold_ik hfold_sk hopk_s hbk_s hik_s
  sep_rw [Entails.of_eq h778_sp]; sep_rw [Entails.of_eq h3d0_sp]
  sep_rw [Entails.of_eq h7d0_sp]; sep_rw [Entails.of_eq h920_sp]
  sep_rw [Entails.of_eq ha80_sp]; sep_rw [Entails.of_eq hopk_s]
  sep_rw [Entails.of_eq hbk_s]; sep_rw [Entails.of_eq hik_s]
  refine reaches_materialize_uninit (a.futPtr + 0x778#64) 7
    (by sep_frame; exact Entails.rfl) fun d7 hd7 => ?_
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, rfl⟩ := obtain_bytes7 hd7
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [regs_eq_of_fields r
    { r with
      sp := spF, x19 := a.futPtr, x23 := wMid1, x25 := wMid4, x26 := wMid0,
      x27 := a.pollSretPtr, x28 := spF + 0x360#64, x29 := spF + 0xc70#64 }
    (hsp := hr_sp) (h19 := hr_19) (h23 := hr_23) (h25 := hr_25) (h26 := hr_26)
    (h27 := hr_27) (h28 := hr_28) (h29 := hr_29)]
  sym_steps to 0x6c
  simp only [AtomSep.Pure.readSlice, AtomSep.Pure.writeSlice, leBytes32_word32_4,
    List.take, List.drop]
  refine reaches_apply_sub hfold_ik
    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x84
  refine reaches_apply_sub hfold_sk
    (by dsimp only [ptsToU64, ptsToU8]; sep_frame; exact Entails.rfl) ?_
  sym_steps to 0xfc
  sep_rw [Entails.of_eq hik_s.symm]; sep_rw [Entails.of_eq hbk_s.symm]
  have hik_o : ptsTo (a.futPtr + 0x778#64) .full ourIk.publicKey.bytes.toList ⊢
      IdentityKeyAt (a.futPtr + 0x778#64) .full ourIk := by
    dsimp only [IdentityKeyAt, PublicKeyAt]
    rw [pure_eq_emp (by bv_omega), emp_sepConj]; exact Entails.rfl
  have hik_t : ptsTo (a.ctPtr + 0xc8#64) dqCt pm.identityKey.publicKey.bytes.toList ⊢
      IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey := by
    dsimp only [IdentityKeyAt, PublicKeyAt]
    rw [pure_eq_emp hb_ik, emp_sepConj]; exact Entails.rfl
  have hpack_spk :
      (ptsTo (a.futPtr + 0x378#64) .full ourSpkKp.publicKey.bytes.toList ∗
       ptsTo (a.futPtr + 0x398#64) .full ourSpkKp.privateKey.bytes.toList) ⊢
      KeyPairAt (a.futPtr + 0x378#64) .full ourSpkKp := by
    dsimp only [KeyPairAt, PublicKeyAt, PrivateKeyAt]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    repeat rw [pure_eq_emp (by bv_omega)]
    simp only [emp_sepConj]; exact Entails.rfl
  have hpack_bk : ptsTo (a.ctPtr + 0xa8#64) dqCt pm.baseKey.bytes.toList ⊢
      PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey := by
    dsimp only [PublicKeyAt]; rw [pure_eq_emp hb_bk, emp_sepConj]; exact Entails.rfl
  refine reaches_apply_sub hik_o (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub hik_t (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub hpack_spk (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub hpack_bk (by sep_frame; exact Entails.rfl) ?_
  sym_call (liftBug33MdpSymOk bug33MdpWin_0fc0 0xfc0
    (hp.identity_key_same_account_ok (a.futPtr + 0x778#64) a.localAddrPtr
      (a.ctPtr + 0xc8#64) a.remoteAddrPtr .full dqLoc dqCt dqRem
      ourIk lName lDev32 pm.identityKey rName rDev32))
  sym_bind_regs rSa; have hcsSa := ‹CalleeSavedPreserved _ _›
  sym_open_inv as ⟨hx0_sa⟩
  have hsimdSa : SimdV10To15Eq rb0 rSa :=
    simdV10To15Eq_upd (simdV10To15Eq_step hsimd hcsSa)
  refine reaches_apply_sub
    (Entails.trans (protocolAddressOwn_to_cliAddressOwn m.Block a.localAddrPtr dqLoc
      lName lDev32) (by rw [hlDev]; exact Entails.rfl))
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub
    (Entails.trans (protocolAddressOwn_to_cliAddressOwn m.Block a.remoteAddrPtr dqRem
      rName rDev32) (by rw [hrDev]; exact Entails.rfl))
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (a.futPtr + 0x3b8#64) (bs := kemBs) 32 hlKem
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u128 (a.futPtr + 0x490#64) _
    (by (try dsimp only [ptsToU128]); sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u128 (a.futPtr + 0x4a0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u128 (a.futPtr + 0x4b0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u128 (a.futPtr + 0x4c0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u8 (a.futPtr + 0x4d0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x490#64) 16 16 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x490#64) 32 16 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x490#64) 48 16 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x490#64) 64 1 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_reloc (reloc_idKey .full ourIk) (a.futPtr + 0x778#64)
    (by bv_omega) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (a.futPtr + 0x798#64) (bs := ourIdSk.bytes.toList)
    32 ourIdSk.bytes.2 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x778#64) 32 32 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xa0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xd0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xe0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x3b8#64) (bs := [a0, a1, a2, a3, a4, a5, a6])
    7 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xbe0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u8 (spF + 0xbe8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0xbe0#64) 8 1 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre ?_ (Reaches.refl onExit _ _)
  refine Entails.trans ?_ (sepExists_intro _ rSa)
  exact pure_sepConj_intro_left
    ⟨rfl, by dsimp only [rSa]; exact hx0_sa,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimdSa⟩
    (Entails.trans (by
      dsimp only [Bug33PpiEnv, ptsToU64, ptsToU8, ptsToU128]
      try rw [readSlice_0_32 (bs := ourIk.publicKey.bytes.toList) ourIk.publicKey.bytes.2]
      try rw [readSlice_0_32 (bs := ourIdSk.bytes.toList) ourIdSk.bytes.2]
      try rw [readSlice_0_32 (bs := ourSpkKp.publicKey.bytes.toList)
        ourSpkKp.publicKey.bytes.2]
      try rw [readSlice_0_32 (bs := ourSpkKp.privateKey.bytes.toList)
        ourSpkKp.privateKey.bytes.2]
      try rw [leBytes128_pair32_eq (bs := ourIk.publicKey.bytes.toList)
        ourIk.publicKey.bytes.2]
      try rw [leBytes128_pair32_eq (bs := ourIdSk.bytes.toList) ourIdSk.bytes.2]
      try rw [leBytes128_pair32_eq (bs := ourSpkKp.publicKey.bytes.toList)
        ourSpkKp.publicKey.bytes.2]
      try rw [leBytes128_pair32_eq (bs := ourSpkKp.privateKey.bytes.toList)
        ourSpkKp.privateKey.bytes.2]
      try rw [leBytes128_pair32_eq (bs := kemBs) hlKem]
      try rw [leBytes128_drop16_eq (bs := pm.identityKey.publicKey.bytes.toList)
        pm.identityKey.publicKey.bytes.2]
      simp only [Nat.reduceAdd, trunc8_zext64, show BitVec.truncate 8 0#64 = 0#8 from rfl]
      sep_frame; exact Entails.rfl) (sepConj_elim_left _ _))

set_option maxHeartbeats 500000 in
private theorem bug33_stage_bob_post_10c0 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ctx : SepProp)
    [SepPersistent (CodeAtomLoaded bug33MdpWin_0fc0
      (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id bug33MdpWin_0fc0.id 0xfc0) ∗ ctx)]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    (rb0 rSa : MachineRegs) (spF : BitVec 64)
    (lName rName : List (BitVec 8))
    (pm : PreKeySignalMessage) (ourIk : IdentityKey) (ourIdSk : PrivateKey)
    (ourSpkKp : KeyPair) (ourOpkKp : Option KeyPair) (kpkPub kpkSec : List (BitVec 8))
    (kemBs opkBs : List (BitVec 8)) (hlKem : kemBs.length = 32) (hlOpk : opkBs.length = 65)
    (ha : MdpFrontArgsValid a) (_hsp_lt : spF.toNat + 0xc70 ≤ 2 ^ 64)
    (hspF_al : spF.toNat % 16 = 0)
    (hr_sp : rSa.sp = spF)
    (hr_0 : rSa.x0 = (if isSameAccountBool ourIk lName pm.identityKey rName
      then 1#64 else 0#64))
    (hr_19 : rSa.x19 = a.futPtr) (hr_20 : rSa.x20 = a.ctPtr + 0x90#64)
    (hr_21 : rSa.x21 = spF + 0xa80#64) (hr_22 : rSa.x22 = spF + 0x920#64)
    (hr_23 : rSa.x23 = a.futPtr + 0x378#64) (hr_27 : rSa.x27 = a.pollSretPtr)
    (hr_28 : rSa.x28 = spF + 0x360#64) (hr_29 : rSa.x29 = spF + 0xc70#64)
    (hsimd : SimdV10To15Eq rb0 rSa) :
    let plS := shiftAtomPl pl messageDecryptPrekeyClosureAtom.id bug33MdpWin_0fc0.id 0xfc0
    Reaches onExit (plS.atomAddr bug33MdpWin_0fc0.id + 0x100#64)
      ((CodeAtomLoaded bug33MdpWin_0fc0 plS ∗ ctx) ∗ regsOwn rSa ∗
       ptsToUninit (a.futPtr + 0x638#64) 0x130 ∗
       (ptsTo (a.futPtr + 0x6f8#64) .full kemBs -∗
         KemKeyPairOwn m.Block (a.futPtr + 0x6f8#64) .full kpkPub kpkSec) ∗
       (ptsTo (a.futPtr + 0x720#64) .full opkBs -∗
         OptKeyPairAt (a.futPtr + 0x720#64) .full ourOpkKp) ∗
       ptsToU128 (spF + 0x3d0#64) .full (word128OfBytesLE opkBs 0) ∗
       ptsTo (spF + 0x3e0#64) .full
         (leBytes128 (word128OfBytesLE (opkBs.drop 16) 0) ++
          leBytes128 (word128OfBytesLE (opkBs.drop 32) 0)) ∗
       ptsToU128 (spF + 0x400#64) .full (word128OfBytesLE (opkBs.drop 48) 0) ∗
       ptsToU8 (spF + 0x410#64) .full (opkBs.getD 64 0#8) ∗
       ptsTo (spF + 0x550#64) .full kemBs ∗
       ptsTo (spF + 0x690#64) .full pm.identityKey.publicKey.bytes.toList ∗
       ptsToU128 (spF + 0x7d0#64) .full (word128OfBytesLE pm.baseKey.bytes.toList 0) ∗
       ptsToU128 (spF + 0x7e0#64) .full
         (word128OfBytesLE (pm.baseKey.bytes.toList.drop 16) 0) ∗
       ptsTo (spF + 0x920#64) .full ourIk.publicKey.bytes.toList ∗
       ptsTo (spF + 0x940#64) .full ourIdSk.bytes.toList ∗
       ptsTo (spF + 0xa80#64) .full ourSpkKp.publicKey.bytes.toList ∗
       ptsTo (spF + 0xaa0#64) .full ourSpkKp.privateKey.bytes.toList)
      (fun pc' => ⌜pc' = plS.atomAddr bug33MdpWin_0fc0.id + 0x18c#64⌝ ∗
        ∃ₛ r', ⌜r'.sp = spF ∧ r'.x0 = a.futPtr + 0x638#64 ∧
          r'.x1 = a.futPtr + 0x378#64 ∧ r'.x8 = spF + 0x3d0#64 ∧
          r'.x19 = a.futPtr ∧ r'.x21 = spF + 0x3d0#64 ∧
          r'.x27 = a.pollSretPtr ∧ r'.x28 = spF + 0x360#64 ∧
          r'.x29 = spF + 0xc70#64 ∧ SimdV10To15Eq rb0 r'⌝ ∗
        regsOwn r' ∗
        RecipientParamsOwn m.Block (a.futPtr + 0x638#64) (a.ctPtr + 0x90#64) .full
          ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kpkPub kpkSec ourOpkKp
          (isSameAccountBool ourIk lName pm.identityKey rName) ∗
        ptsToUninit (spF + 0x3d0#64) 65 ∗ ptsToUninit (spF + 0x550#64) 32 ∗
        ptsToUninit (spF + 0x690#64) 32 ∗ ptsToUninit (spF + 0x7d0#64) 32 ∗
        ptsToUninit (spF + 0x920#64) 64 ∗ ptsToUninit (spF + 0xa80#64) 64) := by
  dsimp only
  let plS := shiftAtomPl pl messageDecryptPrekeyClosureAtom.id bug33MdpWin_0fc0.id 0xfc0
  have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1; have _ := hspF_al
  have hcode : CodeAtomLoaded bug33MdpWin_0fc0 plS ∗ ctx ⊢
      CodeAtomLoaded bug33MdpWin_0fc0 plS := sepConj_elim_left _ _
  have _ := hcode
  have h638_sp : ptsToUninit (a.futPtr + 0x638#64) 0x130 =
      (ptsToUninit (a.futPtr + 0x638#64) 32 ∗ ptsToUninit (a.futPtr + 0x658#64) 32 ∗
       ptsToUninit (a.futPtr + 0x678#64) 32 ∗ ptsToUninit (a.futPtr + 0x698#64) 32 ∗
       ptsToUninit (a.futPtr + 0x6b8#64) 32 ∗ ptsToUninit (a.futPtr + 0x6d8#64) 32 ∗
       ptsToUninit (a.futPtr + 0x6f8#64) 32 ∗ ptsToUninit (a.futPtr + 0x718#64) 8 ∗
       ptsToUninit (a.futPtr + 0x720#64) 16 ∗ ptsToUninit (a.futPtr + 0x730#64) 16 ∗
       ptsToUninit (a.futPtr + 0x740#64) 16 ∗ ptsToUninit (a.futPtr + 0x750#64) 16 ∗
       ptsToUninit (a.futPtr + 0x760#64) 1 ∗ ptsToUninit (a.futPtr + 0x761#64) 1 ∗
       ptsToUninit (a.futPtr + 0x762#64) 6) := by
    rw [split_uninit (a.futPtr + 0x638#64) 32 272 0x130,
      show (a.futPtr + 0x638#64) + 32#64 = a.futPtr + 0x658#64 by bv_omega,
      split_uninit (a.futPtr + 0x658#64) 32 240 272,
      show (a.futPtr + 0x658#64) + 32#64 = a.futPtr + 0x678#64 by bv_omega,
      split_uninit (a.futPtr + 0x678#64) 32 208 240,
      show (a.futPtr + 0x678#64) + 32#64 = a.futPtr + 0x698#64 by bv_omega,
      split_uninit (a.futPtr + 0x698#64) 32 176 208,
      show (a.futPtr + 0x698#64) + 32#64 = a.futPtr + 0x6b8#64 by bv_omega,
      split_uninit (a.futPtr + 0x6b8#64) 32 144 176,
      show (a.futPtr + 0x6b8#64) + 32#64 = a.futPtr + 0x6d8#64 by bv_omega,
      split_uninit (a.futPtr + 0x6d8#64) 32 112 144,
      show (a.futPtr + 0x6d8#64) + 32#64 = a.futPtr + 0x6f8#64 by bv_omega,
      split_uninit (a.futPtr + 0x6f8#64) 32 80 112,
      show (a.futPtr + 0x6f8#64) + 32#64 = a.futPtr + 0x718#64 by bv_omega,
      split_uninit (a.futPtr + 0x718#64) 8 72 80,
      show (a.futPtr + 0x718#64) + 8#64 = a.futPtr + 0x720#64 by bv_omega,
      split_uninit (a.futPtr + 0x720#64) 16 56 72,
      show (a.futPtr + 0x720#64) + 16#64 = a.futPtr + 0x730#64 by bv_omega,
      split_uninit (a.futPtr + 0x730#64) 16 40 56,
      show (a.futPtr + 0x730#64) + 16#64 = a.futPtr + 0x740#64 by bv_omega,
      split_uninit (a.futPtr + 0x740#64) 16 24 40,
      show (a.futPtr + 0x740#64) + 16#64 = a.futPtr + 0x750#64 by bv_omega,
      split_uninit (a.futPtr + 0x750#64) 16 8 24,
      show (a.futPtr + 0x750#64) + 16#64 = a.futPtr + 0x760#64 by bv_omega,
      split_uninit (a.futPtr + 0x760#64) 1 7 8,
      show (a.futPtr + 0x760#64) + 1#64 = a.futPtr + 0x761#64 by bv_omega,
      split_uninit (a.futPtr + 0x761#64) 1 6 7,
      show (a.futPtr + 0x761#64) + 1#64 = a.futPtr + 0x762#64 by bv_omega]
  sep_rw [Entails.of_eq h638_sp]
  refine reaches_materialize_uninit (a.futPtr + 0x762#64) 6
    (by sep_frame; exact Entails.rfl) fun pad6 hl6 => ?_
  rw [regs_eq_of_fields rSa
    { rSa with
      sp := spF,
      x0 := if isSameAccountBool ourIk lName pm.identityKey rName then 1#64 else 0#64,
      x19 := a.futPtr, x20 := a.ctPtr + 0x90#64, x21 := spF + 0xa80#64,
      x22 := spF + 0x920#64, x23 := a.futPtr + 0x378#64, x27 := a.pollSretPtr,
      x28 := spF + 0x360#64, x29 := spF + 0xc70#64 }
    (hsp := hr_sp) (h0 := hr_0) (h19 := hr_19) (h20 := hr_20) (h21 := hr_21)
    (h22 := hr_22) (h23 := hr_23) (h27 := hr_27) (h28 := hr_28) (h29 := hr_29)]
  sym_steps to 0x18c; sym_bind_regs rOut
  rw [readSlice_0_32 (bs := ourIk.publicKey.bytes.toList) ourIk.publicKey.bytes.2]
  rw [readSlice_0_32 (bs := ourIdSk.bytes.toList) ourIdSk.bytes.2]
  rw [readSlice_0_32 (bs := ourSpkKp.publicKey.bytes.toList) ourSpkKp.publicKey.bytes.2]
  rw [readSlice_0_32 (bs := ourSpkKp.privateKey.bytes.toList) ourSpkKp.privateKey.bytes.2]
  rw [readSlice_0_32 (bs := pm.identityKey.publicKey.bytes.toList)
    pm.identityKey.publicKey.bytes.2]
  rw [leBytes128_pair32_eq (bs := ourIk.publicKey.bytes.toList) ourIk.publicKey.bytes.2]
  rw [leBytes128_pair32_eq (bs := ourIdSk.bytes.toList) ourIdSk.bytes.2]
  rw [leBytes128_pair32_eq (bs := ourSpkKp.publicKey.bytes.toList)
    ourSpkKp.publicKey.bytes.2]
  rw [leBytes128_pair32_eq (bs := ourSpkKp.privateKey.bytes.toList)
    ourSpkKp.privateKey.bytes.2]
  rw [leBytes128_pair32_eq (bs := kemBs) hlKem]
  rw [leBytes128_pair32_eq (bs := pm.identityKey.publicKey.bytes.toList)
    pm.identityKey.publicKey.bytes.2]
  rw [leBytes128_drop16_eq (bs := pm.baseKey.bytes.toList) pm.baseKey.bytes.2]
  simp only [trunc8_zext64]
  have hopk_d := (split_ptsTo65_qwords4_u8 (a.futPtr + 0x720#64) hlOpk).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hopk_d
  dsimp only [ptsToU128, ptsToU8] at hopk_d
  sep_rw [Entails.of_eq hopk_d]
  refine reaches_apply_sub
    (sepImp_mp_swap (ptsTo (a.futPtr + 0x6f8#64) .full kemBs)
      (KemKeyPairOwn m.Block (a.futPtr + 0x6f8#64) .full kpkPub kpkSec))
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub
    (sepImp_mp_swap (ptsTo (a.futPtr + 0x720#64) .full opkBs)
      (OptKeyPairAt (a.futPtr + 0x720#64) .full ourOpkKp))
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub
    (bug33_pack_recipientParams m.Block a.futPtr a.ctPtr ourIk ourIdSk ourSpkKp
      pm.identityKey pm.baseKey kpkPub kpkSec ourOpkKp
      (isSameAccountBool ourIk lName pm.identityKey rName) pad6 hfut_lt hl6)
    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u128 (spF + 0x3d0#64) _
    (by (try dsimp only [ptsToU128]); sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x3e0#64)
    (bs := leBytes128 (word128OfBytesLE (opkBs.drop 16) 0) ++
      leBytes128 (word128OfBytesLE (opkBs.drop 32) 0)) 32 rfl
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u128 (spF + 0x400#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u8 (spF + 0x410#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x3d0#64) 16 32 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x3d0#64) 48 16 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x3d0#64) 64 1 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x550#64) (bs := kemBs) 32 hlKem
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x690#64)
    (bs := pm.identityKey.publicKey.bytes.toList) 32 pm.identityKey.publicKey.bytes.2
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u128 (spF + 0x7d0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u128 (spF + 0x7e0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x7d0#64) 16 16 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x920#64) (bs := ourIk.publicKey.bytes.toList)
    32 ourIk.publicKey.bytes.2 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x940#64) (bs := ourIdSk.bytes.toList)
    32 ourIdSk.bytes.2 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x920#64) 32 32 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0xa80#64) (bs := ourSpkKp.publicKey.bytes.toList)
    32 ourSpkKp.publicKey.bytes.2 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0xaa0#64) (bs := ourSpkKp.privateKey.bytes.toList)
    32 ourSpkKp.privateKey.bytes.2 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0xa80#64) 32 32 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre ?_ (Reaches.refl onExit _ _)
  refine Entails.trans ?_ (sepExists_intro _ rOut)
  exact pure_sepConj_intro_left
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, simdV10To15Eq_upd hsimd⟩
    (Entails.trans (by simp only [Nat.reduceAdd]; sep_frame; exact Entails.rfl)
      (sepConj_elim_left _ _))

/-! ## 3. Step 6a: `get_id_kp` + `is_same_account` + `initialize_bob_session` + `get_local_reg_id` (`0x35d0 -> 0x08bc`) -/

set_option maxHeartbeats 600000 in
theorem bug33_step6a_idkp_and_bob {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps}
    {sops : CliStoresSpqrOps} {abortPre Keep : SepProp}
    {rb0 r6 : MachineRegs} {rem pa6 sa6 : Nat}
    {dqCt dqLoc dqRem dqIdOwn dqFs : Dfrac} {entries : FsPath → Option FsEntry}
    {chIdOwn : DirChanges} {lName rName : List (BitVec 8)} {lDev rDev : BitVec 8}
    {pm : PreKeySignalMessage} {kp : KyberPayload} {innerAddrs : Option (List (BitVec 8))}
    {ourIk : IdentityKey} {ourIdSk : PrivateKey}
    {ourSpkKp : KeyPair} {ourOpkKp : Option KeyPair} {kpkPub kpkSec : List (BitVec 8)}
    {bobSd0 : ProtoSessionData} {post : BitVec 64 → SepProp}
    (hpl : RuntimePlacement pl) (hven : ∀ id off, pl.veneerAt id off = none)
    (hctx : ctx ⊢ Bug33DecryptPrekeyCtx pl)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hp : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (ha : MdpFrontArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0)
    (hf_le : 3280 ≤ rb0.sp.toNat)
    (hrem : 1184 + m.mallocStackNeed + m.freeStackNeed + pops.callStack +
      sops.pollStack ≤ rem)
    (hpa6 : 400000 + pops.callPhys + sops.keyPollPhys ≤ pa6)
    (hsa6 : 128 + pops.callSlots + sops.keyPollSlots ≤ sa6)
    (hkp : pm.kyberPayload = some kp)
    (hv_id : DirValidRead entries [] chIdOwn idKeyPairFileBytes)
    (hid : evalGetIdentityKeyPair entries chIdOwn = some (ourIk, ourIdSk))
    (hdec_ok : Kyber1024DecapsTerminates kpkSec)
    (hbob_pre : pops.bobPre ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey
      kp.ciphertext ourOpkKp)
    (hbob : pops.bobEval ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey
      kpkPub kpkSec kp.ciphertext ourOpkKp
      (isSameAccountBool ourIk lName pm.identityKey rName) ourSpkKp = .ok bobSd0)
    (hsp6 : r6.sp = rb0.sp - 0xcd0#64) (hx19 : r6.x19 = a.futPtr)
    (hx21 : r6.x21 = a.futPtr + 0x370#64) (hx24 : r6.x24 = a.cxPtr)
    (hx26 : r6.x26 = a.futPtr + 0x378#64) (hx27 : r6.x27 = a.pollSretPtr)
    (hx28 : r6.x28 = (rb0.sp - 0xcd0#64) + 0x360#64) (hx29 : r6.x29 = rb0.sp - 0x60#64)
    (hsimd6 : SimdV10To15Eq rb0 r6)
    (hmlkem : pops.allowMlKem)
    (hk : ∀ localRegFut paL saL (rLr : MachineRegs),
      pa6 - (400000 + pops.callPhys + sops.keyPollPhys) ≤ paL →
      sa6 - (128 + pops.callSlots + sops.keyPollSlots) ≤ saL →
      rLr.sp = rb0.sp - 0xcd0#64 → rLr.x0 = localRegFut →
      rLr.x1 = pl.atomAddr getLocalRegistrationIdFutVtAtom.id →
      rLr.x19 = a.futPtr → rLr.x21 = a.futPtr + 0x370#64 →
      rLr.x24 = a.cxPtr → rLr.x26 = a.futPtr + 0x4d2#64 →
      rLr.x27 = a.pollSretPtr → rLr.x29 = rb0.sp - 0x60#64 →
      SimdV10To15Eq rb0 rLr →
      let spF := rb0.sp - 0xcd0#64
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x08bc#64)
        (ctx ∗ regsOwn rLr ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
         ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
         SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] none ∗
         ptsToUninit (a.futPtr + 0x250#64) 0x54 ∗
         ptsToUninit (a.futPtr + 0x2a4#64) 1 ∗ ptsToUninit (a.futPtr + 0x2a5#64) 3 ∗
         Bug33PpiEnv pl a ∗
         KeyPairAt (a.futPtr + 0x378#64) .full ourSpkKp ∗
         ptsToUninit (a.futPtr + 0x3b8#64) 0x20 ∗
         ptsToUninit (a.futPtr + 0x468#64) 0x69 ∗
         ptsToU8 (a.futPtr + 0x4d1#64) .full 0#8 ∗
         ptsToU8 (a.futPtr + 0x4d2#64) .full 0#8 ∗
         ptsToUninit (a.futPtr + 0x4d3#64) 5 ∗
         SessionStructureOwn m.Block (a.futPtr + 0x4d8#64) .full bobSd0 ∗
         ptsToU64 (a.futPtr + 0x630#64) .full (a.futPtr + 0x4d8#64) ∗
         ptsToUninit (a.futPtr + 0x638#64) 0xc0 ∗
         KemKeyPairOwn m.Block (a.futPtr + 0x6f8#64) .full kpkPub kpkSec ∗
         ptsToUninit (a.futPtr + 0x718#64) 0x50 ∗
         ptsToU64 (a.futPtr + 0x768#64) .full localRegFut ∗
         ptsToU64 (a.futPtr + 0x770#64) .full
           (pl.atomAddr getLocalRegistrationIdFutVtAtom.id) ∗
         ptsToUninit (a.futPtr + 0x778#64) 0x40 ∗
         BoxedFuture16SelfOwn m.Block localRegFut a.identityStorePtr 0#8 ∗
         PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
         CliAddressOwn m.Block a.localAddrPtr dqLoc lName lDev ∗
         CliAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev ∗
         DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗
         fdCredit 1 ∗ fsEntries dqFs entries ∗
         ptsToUninit spF 0xb0 ∗
         ptsToU64 (spF + 0xb0#64) .full (a.futPtr + 0x378#64) ∗
         ptsToU64 (spF + 0xb8#64) .full a.cxPtr ∗
         ptsToU64 (spF + 0xc0#64) .full (a.futPtr + 0x4d2#64) ∗
         ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗
         ptsToUninit (spF + 0xd0#64) 8 ∗
         ptsToU64 (spF + 0xd8#64) .full (a.futPtr + 0x370#64) ∗
         ptsToUninit (spF + 0xe0#64) 0xb80 ∗
         MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap paL saL ∗ Keep) post) :
    let spF := rb0.sp - 0xcd0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x35d0#64)
      (ctx ∗ regsOwn r6 ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
       ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
       SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] none ∗
       ptsToUninit (a.futPtr + 0x250#64) 0x54 ∗
       ptsToUninit (a.futPtr + 0x2a4#64) 1 ∗ ptsToUninit (a.futPtr + 0x2a5#64) 3 ∗
       Bug33PpiEnv pl a ∗
       KeyPairAt (a.futPtr + 0x378#64) .full ourSpkKp ∗
       KemKeyPairOwn m.Block (a.futPtr + 0x3b8#64) .full kpkPub kpkSec ∗
       ptsToU64 (a.futPtr + 0x468#64) .full (a.ctPtr + 0x90#64) ∗
       ptsToUninit (a.futPtr + 0x470#64) 0x20 ∗
       OptKeyPairAt (a.futPtr + 0x490#64) .full ourOpkKp ∗
       ptsToU8 (a.futPtr + 0x4d1#64) .full 1#8 ∗
       ptsToU8 (a.futPtr + 0x4d2#64) .full 0#8 ∗
       ptsToUninit (a.futPtr + 0x4d3#64) 0x2e5 ∗
       PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
       CliAddressOwn m.Block a.localAddrPtr dqLoc lName lDev ∗
       CliAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev ∗
       DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗
       fdCredit 1 ∗ fsEntries dqFs entries ∗
       ptsToUninit spF 0xb0 ∗
       ptsToU64 (spF + 0xb0#64) .full (a.futPtr + 0x378#64) ∗
       ptsToU64 (spF + 0xb8#64) .full a.cxPtr ∗
       ptsToU64 (spF + 0xc0#64) .full (a.futPtr + 0x4d2#64) ∗
       ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗
       ptsToUninit (spF + 0xd0#64) 8 ∗
       ptsToU64 (spF + 0xd8#64) .full (a.futPtr + 0x370#64) ∗
       ptsToUninit (spF + 0xe0#64) 0xb80 ∗
       MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap pa6 sa6 ∗ Keep) post := by
  dsimp only; set spF := rb0.sp - 0xcd0#64
  let selfSess := isSameAccountBool ourIk lName pm.identityKey rName
  have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_lt : spF.toNat + 0xc70 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h3d0_al : (spF + 0x3d0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h3d0_72 : (spF + 0x3d0#64).toNat + 72 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have h3d0_344 : (spF + 0x3d0#64).toNat + 344 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hx29_spF : rb0.sp - 0x60#64 = spF + 0xc70#64 := by dsimp only [spF]; bv_omega
  have hmc16 : mallocPhysCost 16 ≤ 132608 ∧ mallocSlotsCost 16 ≤ 32 := by
    unfold mallocPhysCost mallocSlotsCost VerifiedLibraries.Mallocng.Pure.MMAP_THRESHOLD
    simp only [show 16 < 131052 by omega, ↓reduceIte]
    exact ⟨Nat.le_trans (Nat.min_le_right _ _) (by omega), by omega⟩
  have h4d3_sp : ptsToUninit (a.futPtr + 0x4d3#64) 0x2e5 =
      (ptsToUninit (a.futPtr + 0x4d3#64) 5 ∗
       ptsToUninit (a.futPtr + 0x4d8#64) 8 ∗ ptsToUninit (a.futPtr + 0x4e0#64) 8 ∗
       ptsToUninit (a.futPtr + 0x4e8#64) 0x148 ∗ ptsToUninit (a.futPtr + 0x630#64) 8 ∗
       ptsToUninit (a.futPtr + 0x638#64) 0x130 ∗
       ptsToUninit (a.futPtr + 0x768#64) 8 ∗ ptsToUninit (a.futPtr + 0x770#64) 8 ∗
       ptsToUninit (a.futPtr + 0x778#64) 0x40) := by
    rw [split_uninit (a.futPtr + 0x4d3#64) 5 0x2e0 0x2e5,
      show (a.futPtr + 0x4d3#64) + 5#64 = a.futPtr + 0x4d8#64 by bv_omega,
      split_uninit (a.futPtr + 0x4d8#64) 8 0x2d8 0x2e0,
      show (a.futPtr + 0x4d8#64) + 8#64 = a.futPtr + 0x4e0#64 by bv_omega,
      split_uninit (a.futPtr + 0x4e0#64) 8 0x2d0 0x2d8,
      show (a.futPtr + 0x4e0#64) + 8#64 = a.futPtr + 0x4e8#64 by bv_omega,
      split_uninit (a.futPtr + 0x4e8#64) 0x148 0x188 0x2d0,
      show (a.futPtr + 0x4e8#64) + 0x148#64 = a.futPtr + 0x630#64 by bv_omega,
      split_uninit (a.futPtr + 0x630#64) 8 0x180 0x188,
      show (a.futPtr + 0x630#64) + 8#64 = a.futPtr + 0x638#64 by bv_omega,
      split_uninit (a.futPtr + 0x638#64) 0x130 0x50 0x180,
      show (a.futPtr + 0x638#64) + 0x130#64 = a.futPtr + 0x768#64 by bv_omega,
      split_uninit (a.futPtr + 0x768#64) 8 0x48 0x50,
      show (a.futPtr + 0x768#64) + 8#64 = a.futPtr + 0x770#64 by bv_omega,
      split_uninit (a.futPtr + 0x770#64) 8 0x40 0x48,
      show (a.futPtr + 0x770#64) + 8#64 = a.futPtr + 0x778#64 by bv_omega]
  have hsp_lo : ptsToUninit spF 0xb0 =
      (ptsToUninit spF 0xa0 ∗ ptsToUninit (spF + 0xa0#64) 8 ∗
       ptsToUninit (spF + 0xa8#64) 8) := by
    rw [split_uninit spF 0xa0 0x10 0xb0,
      split_uninit (spF + 0xa0#64) 8 8 0x10,
      show (spF + 0xa0#64) + 8#64 = spF + 0xa8#64 by bv_omega]
  have he0_sp : ptsToUninit (spF + 0xe0#64) 0xb80 =
      (ptsToUninit (spF + 0xe0#64) 8 ∗ ptsToUninit (spF + 0xe8#64) 0x2d0 ∗
       ptsToUninit (spF + 0x3b8#64) 7 ∗ ptsToUninit (spF + 0x3bf#64) 17 ∗
       ptsToUninit (spF + 0x3d0#64) 72 ∗ ptsToUninit (spF + 0x418#64) 0x110 ∗
       ptsToUninit (spF + 0x528#64) 0x28 ∗ ptsToUninit (spF + 0x550#64) 32 ∗
       ptsToUninit (spF + 0x570#64) 0x120 ∗ ptsToUninit (spF + 0x690#64) 32 ∗
       ptsToUninit (spF + 0x6b0#64) 0x120 ∗ ptsToUninit (spF + 0x7d0#64) 32 ∗
       ptsToUninit (spF + 0x7f0#64) 0x130 ∗ ptsToUninit (spF + 0x920#64) 64 ∗
       ptsToUninit (spF + 0x960#64) 0x120 ∗ ptsToUninit (spF + 0xa80#64) 64 ∗
       ptsToUninit (spF + 0xac0#64) 224 ∗ ptsToUninit (spF + 0xba0#64) 0x40 ∗
       ptsToUninit (spF + 0xbe0#64) 8 ∗ ptsToUninit (spF + 0xbe8#64) 1 ∗
       ptsToUninit (spF + 0xbe9#64) 0x77) := by
    rw [split_uninit (spF + 0xe0#64) 8 0xb78 0xb80,
      show (spF + 0xe0#64) + 8#64 = spF + 0xe8#64 by bv_omega,
      split_uninit (spF + 0xe8#64) 0x2d0 0x8a8 0xb78,
      show (spF + 0xe8#64) + 0x2d0#64 = spF + 0x3b8#64 by bv_omega,
      split_uninit (spF + 0x3b8#64) 7 0x8a1 0x8a8,
      show (spF + 0x3b8#64) + 7#64 = spF + 0x3bf#64 by bv_omega,
      split_uninit (spF + 0x3bf#64) 17 0x890 0x8a1,
      show (spF + 0x3bf#64) + 17#64 = spF + 0x3d0#64 by bv_omega,
      split_uninit (spF + 0x3d0#64) 72 0x848 0x890,
      show (spF + 0x3d0#64) + 72#64 = spF + 0x418#64 by bv_omega,
      split_uninit (spF + 0x418#64) 0x110 0x738 0x848,
      show (spF + 0x418#64) + 0x110#64 = spF + 0x528#64 by bv_omega,
      split_uninit (spF + 0x528#64) 0x28 0x710 0x738,
      show (spF + 0x528#64) + 0x28#64 = spF + 0x550#64 by bv_omega,
      split_uninit (spF + 0x550#64) 32 0x6f0 0x710,
      show (spF + 0x550#64) + 32#64 = spF + 0x570#64 by bv_omega,
      split_uninit (spF + 0x570#64) 0x120 0x5d0 0x6f0,
      show (spF + 0x570#64) + 0x120#64 = spF + 0x690#64 by bv_omega,
      split_uninit (spF + 0x690#64) 32 0x5b0 0x5d0,
      show (spF + 0x690#64) + 32#64 = spF + 0x6b0#64 by bv_omega,
      split_uninit (spF + 0x6b0#64) 0x120 0x490 0x5b0,
      show (spF + 0x6b0#64) + 0x120#64 = spF + 0x7d0#64 by bv_omega,
      split_uninit (spF + 0x7d0#64) 32 0x470 0x490,
      show (spF + 0x7d0#64) + 32#64 = spF + 0x7f0#64 by bv_omega,
      split_uninit (spF + 0x7f0#64) 0x130 0x340 0x470,
      show (spF + 0x7f0#64) + 0x130#64 = spF + 0x920#64 by bv_omega,
      split_uninit (spF + 0x920#64) 64 0x300 0x340,
      show (spF + 0x920#64) + 64#64 = spF + 0x960#64 by bv_omega,
      split_uninit (spF + 0x960#64) 0x120 0x1e0 0x300,
      show (spF + 0x960#64) + 0x120#64 = spF + 0xa80#64 by bv_omega,
      split_uninit (spF + 0xa80#64) 64 0x1a0 0x1e0,
      show (spF + 0xa80#64) + 64#64 = spF + 0xac0#64 by bv_omega,
      split_uninit (spF + 0xac0#64) 224 0xc0 0x1a0,
      show (spF + 0xac0#64) + 224#64 = spF + 0xba0#64 by bv_omega,
      split_uninit (spF + 0xba0#64) 0x40 0x80 0xc0,
      show (spF + 0xba0#64) + 0x40#64 = spF + 0xbe0#64 by bv_omega,
      split_uninit (spF + 0xbe0#64) 8 0x78 0x80,
      show (spF + 0xbe0#64) + 8#64 = spF + 0xbe8#64 by bv_omega,
      split_uninit (spF + 0xbe8#64) 1 0x77 0x78,
      show (spF + 0xbe8#64) + 1#64 = spF + 0xbe9#64 by bv_omega]
  sep_rw [Entails.of_eq h4d3_sp]; sep_rw [Entails.of_eq hsp_lo]
  sep_rw [Entails.of_eq he0_sp]
  refine reaches_pers_extract (vt_slot_get_id_kp_of_vt hvt) (hk := ?_)
  refine reaches_with_bug33Mdp bug33MdpWin_35d0 0x35d0 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode0 _ => ?_
  have _ := hcode0
  rw [regs_eq_of_fields r6
    { r6 with
      sp := spF, x19 := a.futPtr, x21 := a.futPtr + 0x370#64, x24 := a.cxPtr,
      x26 := a.futPtr + 0x378#64, x27 := a.pollSretPtr, x28 := spF + 0x360#64,
      x29 := spF + 0xc70#64 }
    (hsp := hsp6) (h19 := hx19) (h21 := hx21) (h24 := hx24) (h26 := hx26)
    (h27 := hx27) (h28 := hx28) (h29 := hx29.trans hx29_spF)]
  (conv => arg 3; dsimp only [Bug33PpiEnv])
  sym_steps to 0x0c; sym_step; sym_bind_regs rCallId
  have hsimdCI : SimdV10To15Eq rb0 rCallId := simdV10To15Eq_upd hsimd6
  refine reaches_blr_call (rb := rCallId) (cap := rem)
    (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
      bug33MdpWin_35d0.id 0x35d0).atomAddr bug33MdpWin_35d0.id + 0x10#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (hs.get_id_kp_ok a.identityStorePtr pa6 sa6))
    hspF_al rfl (by dsimp [getIdentityKeyPairSpec, boxed16SelfTraitSpec]; omega)
    (by rw [show rCallId.sp = spF from rfl]
        dsimp only [getIdentityKeyPairSpec, boxed16SelfTraitSpec]
        rw [pure_eq_emp ⟨rfl, by omega, by omega⟩, emp_sepConj]
        sep_frame; try exact Entails.rfl) fun rI1 hcsI1 => ?_
  rw [show rCallId.sp = spF from rfl]
  dsimp only [getIdentityKeyPairSpec, boxed16SelfTraitSpec]; sym_open_inv as ⟨hvt_i1⟩
  have hsimdI1 : SimdV10To15Eq rb0 rI1 := simdV10To15Eq_step hsimdCI hcsI1
  rw [regs_eq_of_fields rI1
    { rI1 with
      sp := spF, x1 := pl.atomAddr getIdentityKeyPairFutVtAtom.id,
      x19 := a.futPtr, x21 := a.futPtr + 0x370#64, x24 := a.cxPtr,
      x26 := a.futPtr + 0x378#64, x27 := a.pollSretPtr, x28 := spF + 0x360#64,
      x29 := spF + 0xc70#64 }
    (hsp := hcsI1.sp_eq) (h1 := hvt_i1) (h19 := hcsI1.x19_eq) (h21 := hcsI1.x21_eq)
    (h24 := hcsI1.x24_eq) (h26 := hcsI1.x26_eq) (h27 := hcsI1.x27_eq)
    (h28 := hcsI1.x28_eq) (h29 := hcsI1.x29_eq)]
  sym_steps; sym_bind_regs rTo668
  exit_mdp3_to ctx 0x0668#64
  refine reaches_with_fut_vt hs.vt_get_id_kp (hk := ?_); dsimp only
  refine reaches_with_bug33Mdp bug33MdpWin_0668 0x668 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode1 _ => ?_
  have _ := hcode1
  sym_steps to 0x0c; sym_step; sym_bind_regs rPollI
  have hsimdPI : SimdV10To15Eq rb0 rPollI :=
    simdV10To15Eq_upd (simdV10To15Eq_upd hsimdI1)
  refine reaches_blr_call (rb := rPollI) (cap := rem)
    (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
      bug33MdpWin_0668.id 0x668).atomAddr bug33MdpWin_0668.id + 0x10#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (hs.poll_get_id_kp_ok (spF + 0x3d0#64) rI1.x0 a.identityStorePtr
        dqIdOwn dqFs entries chIdOwn
        (pa6 - mallocPhysCost 16) (sa6 - mallocSlotsCost 16)))
    hspF_al rfl (by dsimp [getIdentityKeyPairPollSpec]; omega)
    (by rw [show rPollI.sp = spF from rfl]
        dsimp only [getIdentityKeyPairPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h3d0_al, h3d0_72, hv_id, by omega, by omega⟩,
          emp_sepConj]
        sep_frame; try exact Entails.rfl) fun rI2 hcsI2 => ?_
  rw [show rPollI.sp = spF from rfl]
  dsimp only [getIdentityKeyPairPollSpec]; sym_open_inv as ⟨paI, saI, hpaI, hsaI⟩
  have hsimdI2 : SimdV10To15Eq rb0 rI2 := simdV10To15Eq_step hsimdPI hcsI2
  refine reaches_bupd_sub (boxedFut16Self_to_raw m.Block rI1.x0 a.identityStorePtr 1#8)
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨hfut_ne, _, _⟩
  rw [regs_eq_of_fields rI2
    { rI2 with
      sp := spF, x19 := a.futPtr, x21 := a.futPtr + 0x370#64, x24 := a.cxPtr,
      x26 := a.futPtr + 0x378#64, x27 := a.pollSretPtr, x28 := spF + 0x360#64,
      x29 := spF + 0xc70#64 }
    (hsp := hcsI2.sp_eq) (h19 := hcsI2.x19_eq) (h21 := hcsI2.x21_eq)
    (h24 := hcsI2.x24_eq) (h26 := hcsI2.x26_eq) (h27 := hcsI2.x27_eq)
    (h28 := hcsI2.x28_eq) (h29 := hcsI2.x29_eq)]
  rw [hid]
  dsimp only [PollReadyIdentityKeyPairResultOwn]; sym_open_inv as ⟨pad7K, _, hl7K⟩
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, skHead7, wMid0, wMid1, wMid2, wMid3,
    wMid4, wMid5, w55, a63, hsp_id, hfold_ik, hfold_sk⟩ :=
    split_id_kp_sret_1 (spF + 0x3d0#64) (a.futPtr + 0x778#64) ourIk ourIdSk
  refine reaches_apply_sub hsp_id (by sep_frame; exact Entails.rfl) ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps; sym_bind_regs rTo95c
  exit_mdp3_to ctx 0x095c#64
  refine reaches_forget_u64 (spF + 0xb0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xb8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0xb0#64) 8 8 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xd8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0xd8#64) 8 8 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_materialize_uninit (spF + 0x3b8#64) 7
    (by sep_frame; exact Entails.rfl) fun u7 hu7 => ?_
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, rfl⟩ := obtain_bytes7 hu7
  refine reaches_with_fut_vt hs.vt_get_id_kp (hk := ?_); dsimp only
  refine reaches_with_bug33Mdp bug33MdpWin_095c 0x95c 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode2 hven2 => ?_
  have _ := hcode2
  have hv70 := hven2 bug33MdpWin_095c.id 0x70; have _ := hv70
  sym_steps to 0x54; sym_bind_regs rPreD
  have hsimdPD : SimdV10To15Eq rb0 rPreD :=
    simdV10To15Eq_upd (simdV10To15Eq_upd hsimdI2)
  refine reaches_step_sub ctx bug33MdpWin_095c 0x95c rPreD spF rem
    (pcEnd := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
      bug33MdpWin_095c.id 0x95c).atomAddr bug33MdpWin_095c.id + 0x60#64)
    (by sep_frame; exact Entails.rfl)
    (fun [_] => by
      sym_branch hdz
      · sym_pack_post
      · sym_steps to 0x5c; sym_step; sym_bind_regs rCD
        refine reaches_blr_call (rb := rCD) (cap := rem)
          (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
            bug33MdpWin_095c.id 0x95c).atomAddr bug33MdpWin_095c.id + 0x60#64)
          (AbiCallOk.mono_ctx (sepConj_elim_right _ _) hs.fut_drop_noop_ok)
          hspF_al rfl (by dsimp [noopRetSpec]; omega)
          (by rw [show rCD.sp = spF from rfl]; dsimp only [noopRetSpec]
              sep_frame; exact Entails.rfl) fun rD1 _ => ?_
        rw [show rCD.sp = spF from rfl]; dsimp only [noopRetSpec]; sym_pack_post)
    fun rD hcsD => ?_
  have hsimdD : SimdV10To15Eq rb0 rD := simdV10To15Eq_step hsimdPD hcsD
  rw [regs_eq_of_fields rD
    { rD with
      sp := spF, x19 := a.futPtr, x20 := 0#64, x21 := rI1.x0,
      x22 := pl.atomAddr getIdentityKeyPairFutVtAtom.id,
      x23 := wMid1, x25 := wMid4, x26 := wMid0, x27 := a.pollSretPtr,
      x28 := spF + 0x360#64, x29 := spF + 0xc70#64 }
    (hsp := hcsD.sp_eq) (h19 := hcsD.x19_eq) (h20 := hcsD.x20_eq)
    (h21 := hcsD.x21_eq) (h22 := hcsD.x22_eq) (h23 := hcsD.x23_eq)
    (h25 := hcsD.x25_eq) (h26 := hcsD.x26_eq) (h27 := hcsD.x27_eq)
    (h28 := hcsD.x28_eq) (h29 := hcsD.x29_eq)]
  have hfree_rem : m.freeStackNeed ≤ rem := by omega
  sym_steps
  sym_call (liftBug33MdpSymOk bug33MdpWin_095c 0x95c
    (ptsTo_drop_future_dealloc m rI1.x0 16 paI saI hpl hrt hm))
  sym_bind_regs rF; have hcsF := ‹CalleeSavedPreserved _ _›
  have hsimdF : SimdV10To15Eq rb0 rF :=
    simdV10To15Eq_upd (simdV10To15Eq_step hsimdD hcsF)
  sym_steps; sym_bind_regs rToFc0
  exit_mdp3_to ctx 0x0fc0#64
  sep_rw [Entails.of_eq (ptsToU64_pair_eq (spF + 0xb0#64)
    (a.futPtr + 0x378#64) a.cxPtr).symm]
  sep_rw [Entails.of_eq (ptsToU64_pair_eq (spF + 0xd8#64)
    (a.futPtr + 0x370#64) wMid2).symm]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, readSlice_7_0_4, writeSlice_7_0,
    writeSlice_7_3, leBytes32_word32_4, trunc8_zext64]
  refine reaches_forget_ptsTo_len (spF + 0x3d0#64)
    (bs := [0#8, a0, a1, a2, a3, a4, a5, a6]) 8 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x3d8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x3e0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x3e8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x3f0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x3f8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x400#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x408#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u8 (spF + 0x410#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x411#64) (bs := pad7K) 7 hl7K
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x3d0#64) 8 8 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x3d0#64) 16 8 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x3d0#64) 24 8 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x3d0#64) 32 8 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x3d0#64) 40 8 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x3d0#64) 48 8 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x3d0#64) 56 8 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x3d0#64) 64 1 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x4d8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x4e0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (pksm_lens_bob m.Block a.ctPtr dqCt pm kp innerAddrs hkp)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (reloc_kemKeyPair m.Block kpkPub kpkSec
      (a.futPtr + 0x3b8#64) (a.futPtr + 0x6f8#64) (by bv_omega))
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨kemBs, hlKem⟩
  refine reaches_apply_sub (reloc_optKeyPair ourOpkKp
      (a.futPtr + 0x490#64) (a.futPtr + 0x720#64) (by bv_omega))
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨opkBs, hlOpk⟩
  refine reaches_with_bug33Mdp bug33MdpWin_0fc0 0xfc0 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode3 hven3 => ?_
  have _ := hcode3
  have hv18c := hven3 bug33MdpWin_0fc0.id 0x18c
  have hv1c0 := hven3 bug33MdpWin_0fc0.id 0x1c0
  have hv1ec := hven3 bug33MdpWin_0fc0.id 0x1ec
  have _ := hv18c; have _ := hv1c0; have _ := hv1ec
  let plS3 := shiftAtomPl pl messageDecryptPrekeyClosureAtom.id bug33MdpWin_0fc0.id 0xfc0
  have hdup3 : CodeAtomLoaded bug33MdpWin_0fc0 plS3 ∗ ctx ⊢
      (CodeAtomLoaded bug33MdpWin_0fc0 plS3 ∗ ctx) ∗
      (CodeAtomLoaded bug33MdpWin_0fc0 plS3 ∗ ctx) := Entails.of_eq (pers_dup _)
  refine reaches_apply_sub hdup3 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bind_framed
    (by dsimp only [Bug33PpiEnv, ptsToU64, ptsToU8, spF]; sep_frame; exact Entails.rfl)
    (bug33_stage_bob_pre_0fc0 ctx m a hp rb0 rToFc0 spF rem dqCt dqLoc dqRem
      lName rName lDev rDev pm ourIk ourIdSk ourSpkKp kemBs opkBs hlKem hlOpk
      a0 a1 a2 a3 a4 a5 a6 a63 skHead7 wMid0 wMid1 wMid2 wMid3 wMid4 wMid5 w55
      hfold_ik hfold_sk hven ha hsp_lt hspF_al (by omega)
      rfl rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimdF))
    fun pc1 => ?_
  sym_open_inv as ⟨rSa, hpc1, hSa_sp, hSa_0, hSa_19, hSa_20, hSa_21, hSa_22,
    hSa_23, hSa_27, hSa_28, hSa_29, hsimdSa⟩
  rw [hpc1]
  refine reaches_apply_sub hdup3 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (bug33_stage_bob_post_10c0 ctx m a rb0 rSa spF lName rName pm ourIk ourIdSk
      ourSpkKp ourOpkKp kpkPub kpkSec kemBs opkBs hlKem hlOpk ha hsp_lt hspF_al
      hSa_sp hSa_0 hSa_19 hSa_20 hSa_21 hSa_22 hSa_23 hSa_27 hSa_28 hSa_29 hsimdSa)
    fun pc2 => ?_
  sym_open_inv as ⟨rBobIn, hpc2, hB_sp, hB_0, hB_1, hB_8, hB_19, hB_21,
    hB_27, hB_28, hB_29, hsimdBIn⟩
  rw [hpc2]
  refine reaches_merge_uninit (spF + 0x3d0#64) 65 7 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x3d0#64) 72 0x110 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0xa80#64) 64 224 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  rw [regs_eq_of_fields rBobIn
    { rBobIn with
      sp := spF, x0 := a.futPtr + 0x638#64, x1 := a.futPtr + 0x378#64,
      x8 := spF + 0x3d0#64, x19 := a.futPtr, x21 := spF + 0x3d0#64,
      x27 := a.pollSretPtr, x28 := spF + 0x360#64, x29 := spF + 0xc70#64 }
    (hsp := hB_sp) (h0 := hB_0) (h1 := hB_1) (h8 := hB_8) (h19 := hB_19)
    (h21 := hB_21) (h27 := hB_27) (h28 := hB_28) (h29 := hB_29)]
  have hst_bob : pops.callStack ≤ rem := by omega
  have hpa_bob : pops.callPhys ≤ paI := by omega
  have hsa_bob : pops.callSlots ≤ saI := by omega
  have hterm : (pops.bobPreDecapsOk ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey
      kp.ciphertext ourOpkKp = true → Kyber1024DecapsTerminates kpkSec) := fun _ => hdec_ok
  sym_call (liftBug33MdpSymOk bug33MdpWin_0fc0 0xfc0
    (hp.initialize_bob_session_ok hmlkem (spF + 0x3d0#64) (a.futPtr + 0x638#64)
      (a.ctPtr + 0x90#64) (a.futPtr + 0x378#64) .full dqCt .full
      ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kpkPub kpkSec
      kp.ciphertext ourOpkKp selfSess ourSpkKp paI saI))
  sym_bind_regs rBob; have hcsBob := ‹CalleeSavedPreserved _ _›
  have hsimdBob : SimdV10To15Eq rb0 rBob :=
    simdV10To15Eq_upd (simdV10To15Eq_step hsimdBIn hcsBob)
  sym_open_inv as ⟨paB, saB, hpaB, hsaB⟩
  refine reaches_apply_sub
    (sepImp_mp_swap
      (RustBoxSliceOwn m.Block (a.ctPtr + 0x90#64) dqCt kp.ciphertext ∗
       PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗
       IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey)
      (PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs))
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_recipientParams_keep_kem m.Block (a.futPtr + 0x638#64)
    (a.ctPtr + 0x90#64) ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey
    kpkPub kpkSec ourOpkKp selfSess (by sep_frame; exact Entails.rfl) ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hbob]; dsimp only [SessionStructureResultOwn]
  refine reaches_apply_sub
    (relocHead_sessionStructure m.Block bobSd0 (spF + 0x3d0#64)
      (a.futPtr + 0x4d8#64) (by bv_omega))
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨w0, bs336, hw0_ne, hl336⟩
  have h336_sp : ∀ p : BitVec 64, ptsTo p .full bs336 =
      (ptsToU64 p .full (word64OfBytesLE bs336 0) ∗
       ptsToU64 (p + 8#64) .full (word64OfBytesLE (bs336.drop 8) 0) ∗
       ptsToU64 (p + 16#64) .full (word64OfBytesLE (bs336.drop 16) 0) ∗
       ptsToU64 (p + 24#64) .full (word64OfBytesLE (bs336.drop 24) 0) ∗
       ptsToU64 (p + 32#64) .full (word64OfBytesLE (bs336.drop 32) 0) ∗
       ptsToU64 (p + 40#64) .full (word64OfBytesLE (bs336.drop 40) 0) ∗
       ptsTo (p + 48#64) .full (bs336.drop 48)) := fun p => by
    rw [split_ptsTo_word64 p (n := 328) hl336,
      split_ptsTo_word64 (p + 8#64) (n := 320) (by simp [hl336]),
      split_ptsTo_word64 ((p + 8#64) + 8#64) (n := 312) (by simp [hl336]),
      split_ptsTo_word64 (((p + 8#64) + 8#64) + 8#64) (n := 304) (by simp [hl336]),
      split_ptsTo_word64 ((((p + 8#64) + 8#64) + 8#64) + 8#64) (n := 296) (by simp [hl336]),
      split_ptsTo_word64 (((((p + 8#64) + 8#64) + 8#64) + 8#64) + 8#64) (n := 288)
        (by simp [hl336])]
    simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
  have hs_sp := h336_sp (spF + 0x3d8#64)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hs_sp
  sep_rw [Entails.of_eq hs_sp]
  have h4e8_sp : ptsToUninit (a.futPtr + 0x4e8#64) 0x148 =
      (ptsToUninit (a.futPtr + 0x4e8#64) 8 ∗ ptsToUninit (a.futPtr + 0x4f0#64) 8 ∗
       ptsToUninit (a.futPtr + 0x4f8#64) 8 ∗ ptsToUninit (a.futPtr + 0x500#64) 8 ∗
       ptsToUninit (a.futPtr + 0x508#64) 8 ∗ ptsToUninit (a.futPtr + 0x510#64) 288) := by
    rw [split_uninit (a.futPtr + 0x4e8#64) 8 320 0x148,
      show (a.futPtr + 0x4e8#64) + 8#64 = a.futPtr + 0x4f0#64 by bv_omega,
      split_uninit (a.futPtr + 0x4f0#64) 8 312 320,
      show (a.futPtr + 0x4f0#64) + 8#64 = a.futPtr + 0x4f8#64 by bv_omega,
      split_uninit (a.futPtr + 0x4f8#64) 8 304 312,
      show (a.futPtr + 0x4f8#64) + 8#64 = a.futPtr + 0x500#64 by bv_omega,
      split_uninit (a.futPtr + 0x500#64) 8 296 304,
      show (a.futPtr + 0x500#64) + 8#64 = a.futPtr + 0x508#64 by bv_omega,
      split_uninit (a.futPtr + 0x508#64) 8 288 296,
      show (a.futPtr + 0x508#64) + 8#64 = a.futPtr + 0x510#64 by bv_omega]
  sep_rw [Entails.of_eq h4e8_sp]
  have hmc_len : (bs336.drop 48).length =
      (BitVec.zeroExtend 64 (BitVec.truncate 32 288#64)).toNat := by simp [hl336]
  have hmc_a80 : (spF + 0xa80#64).toNat +
      (BitVec.zeroExtend 64 (BitVec.truncate 32 288#64)).toNat ≤ 2 ^ 64 := by
    dsimp only [spF]; bv_omega
  have hmc_408 : (spF + 0x408#64).toNat +
      (BitVec.zeroExtend 64 (BitVec.truncate 32 288#64)).toNat ≤ 2 ^ 64 := by
    dsimp only [spF]; bv_omega
  have hmc_510 : (a.futPtr + 0x510#64).toNat +
      (BitVec.zeroExtend 64 (BitVec.truncate 32 288#64)).toNat ≤ 2 ^ 64 := by bv_omega
  sym_steps; sym_branch hbr1
  · exact False.elim (hw0_ne.1 (by
      have h : w0 + 1#64 = 0#64 := by simpa using hbr1
      dsimp only [LibsignalBinary.Proofs.Protocol.DefsLayout.vecNoneNicheWord]
      bv_omega))
  · sym_steps
    sym_call (liftBug33MdpSymOk bug33MdpWin_0fc0 0xfc0
      (bug33_memcpy_uninit_ok .full (bs336.drop 48) hpl hrt))
    sym_bind_regs rM1
    have hsimdM1 : SimdV10To15Eq rb0 rM1 :=
      simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd hsimdBob)
        ‹CalleeSavedPreserved _ _›)
    sym_steps
    sym_call (liftBug33MdpSymOk bug33MdpWin_0fc0 0xfc0
      (bug33_memcpy_uninit_ok .full (bs336.drop 48) hpl hrt))
    sym_bind_regs rM2
    have hsimdM2 : SimdV10To15Eq rb0 rM2 :=
      simdV10To15Eq_upd (simdV10To15Eq_step hsimdM1 ‹CalleeSavedPreserved _ _›)
    have hd_jn := (h336_sp (a.futPtr + 0x4e0#64)).symm
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hd_jn
    sep_rw [Entails.of_eq hd_jn]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_apply_sub
      (sepImp_mp_swap (ptsToU64 (a.futPtr + 0x4d8#64) .full w0 ∗
        ptsTo (a.futPtr + 0x4e0#64) .full bs336)
        (SessionStructureOwn m.Block (a.futPtr + 0x4d8#64) .full bobSd0))
      (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    refine reaches_pers_extract (ctx := ctx) (vt_slot_get_local_reg_of_vt hvt)
      (hk := ?_)
    (conv => arg 3; dsimp only [Bug33PpiEnv])
    sym_steps to 0x204; sym_step; sym_bind_regs rCallLr
    have hsimdCL : SimdV10To15Eq rb0 rCallLr := simdV10To15Eq_upd hsimdM2
    refine reaches_blr_call (rb := rCallLr) (cap := rem)
      (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
        bug33MdpWin_0fc0.id 0xfc0).atomAddr bug33MdpWin_0fc0.id + 0x208#64)
      (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
        (hs.get_local_reg_ok a.identityStorePtr paB saB))
      hspF_al rfl (by dsimp [getLocalRegistrationIdSpec, boxed16SelfTraitSpec]; omega)
      (by rw [show rCallLr.sp = spF from rfl]
          dsimp only [getLocalRegistrationIdSpec, boxed16SelfTraitSpec]
          rw [pure_eq_emp ⟨rfl, by omega, by omega⟩, emp_sepConj]
          sep_frame; try exact Entails.rfl) fun rLr1 hcsLr1 => ?_
    rw [show rCallLr.sp = spF from rfl]
    dsimp only [getLocalRegistrationIdSpec, boxed16SelfTraitSpec]
    sym_open_inv as ⟨hvt_lr⟩
    have hsimdLr1 : SimdV10To15Eq rb0 rLr1 := simdV10To15Eq_step hsimdCL hcsLr1
    rw [regs_eq_of_fields rLr1
      { rLr1 with
        sp := spF, x1 := pl.atomAddr getLocalRegistrationIdFutVtAtom.id,
        x19 := a.futPtr, x27 := a.pollSretPtr, x29 := spF + 0xc70#64 }
      (hsp := hcsLr1.sp_eq) (h1 := hvt_lr) (h19 := hcsLr1.x19_eq)
      (h27 := hcsLr1.x27_eq) (h29 := hcsLr1.x29_eq)]
    have hb8_pair := ptsToU64_pair_eq (spF + 0xb8#64) a.cxPtr (a.futPtr + 0x4d2#64)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hb8_pair
    sep_rw [Entails.of_eq hb8_pair]
    sym_steps; sym_bind_regs rOut
    sep_rw [Entails.of_eq hb8_pair.symm]
    exit_mdp3_to ctx 0x08bc#64
    sep_rw [Entails.of_eq hs_sp.symm]
    refine reaches_forget_u64 (spF + 0x3d0#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (spF + 0x3d8#64) (bs := bs336) 336 hl336
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x3d0#64) 8 336 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (spF + 0xa80#64) (bs := bs336.drop 48) 288
      (by simp [hl336]) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0x468#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x468#64) 8 0x20 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x468#64) 0x28 65 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 0xa0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 0xa8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xe0#64) 8 0x2d0 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xe0#64) 0x2d8 7 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xe0#64) 0x2df 17 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xe0#64) 0x2f0 344 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xe0#64) 0x448 0x28 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xe0#64) 0x470 32 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xe0#64) 0x490 0x120 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xe0#64) 0x5b0 32 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xe0#64) 0x5d0 0x120 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xe0#64) 0x6f0 32 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xe0#64) 0x710 0x130 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xe0#64) 0x840 64 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xe0#64) 0x880 0x120 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xe0#64) 0x9a0 288 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xe0#64) 0xac0 0x40 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xe0#64) 0xb00 9 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xe0#64) 0xb09 0x77 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    exact Reaches.mono_pre
      (by dsimp only [Bug33PpiEnv, ptsToU64, spF]; simp only [Nat.reduceAdd]; sep_cancel)
      (hk rLr1.x0 (paB - mallocPhysCost 16) (saB - mallocSlotsCost 16) rOut
        (by omega) (by omega) rfl rfl rfl rfl (by simp [rOut]) (by simp [rOut])
        (by simp [rOut]) rfl
        (by dsimp only [rOut]; exact hx29_spF.symm)
        (simdV10To15Eq_upd hsimdLr1))

/-! ## 4. Step 6b: Poll `local_reg_id` + `promote_state` + Pack 12B `PreKeyOffsets` (`0x08bc -> 0x15b0`) -/

set_option maxHeartbeats 600000 in
theorem bug33_step6b_local_reg_promote {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps}
    {sops : CliStoresSpqrOps} {abortPre Keep : SepProp}
    {rb0 rLr : MachineRegs} {rem paL saL : Nat} {localRegFut : BitVec 64}
    {dqCt dqIdOwn dqFs : Dfrac} {entries : FsPath → Option FsEntry}
    {chIdOwn : DirChanges} {localRegId : BitVec 32}
    {pm : PreKeySignalMessage} {kp : KyberPayload} {innerAddrs : Option (List (BitVec 8))}
    {ourSpkKp : KeyPair} {kpkPub kpkSec : List (BitVec 8)}
    {bobSd0 : ProtoSessionData} {post : BitVec 64 → SepProp}
    (hpl : RuntimePlacement pl) (hven : ∀ id off, pl.veneerAt id off = none)
    (hctx : ctx ⊢ Bug33DecryptPrekeyCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hp : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (ha : MdpFrontArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0)
    (hf_le : 3280 ≤ rb0.sp.toNat)
    (hrem : 64 + m.freeStackNeed + pops.callStack + sops.pollStack ≤ rem)
    (hpaL : pops.callPhys + sops.pollPhys ≤ paL)
    (hsaL : pops.callSlots + sops.pollSlots ≤ saL)
    (hacb : pops.archiveCurrBounded none)
    (hkp : pm.kyberPayload = some kp)
    (hv_reg : DirValidRead entries [] chIdOwn regIdFileBytes)
    (hlr : evalGetLocalRegId entries chIdOwn = some localRegId)
    (hspL : rLr.sp = rb0.sp - 0xcd0#64) (hx0 : rLr.x0 = localRegFut)
    (hx1 : rLr.x1 = pl.atomAddr getLocalRegistrationIdFutVtAtom.id)
    (hx19 : rLr.x19 = a.futPtr) (hx21 : rLr.x21 = a.futPtr + 0x370#64)
    (hx24 : rLr.x24 = a.cxPtr) (hx26 : rLr.x26 = a.futPtr + 0x4d2#64)
    (hx27 : rLr.x27 = a.pollSretPtr) (hx29 : rLr.x29 = rb0.sp - 0x60#64)
    (hsimdL : SimdV10To15Eq rb0 rLr)
    (hk : ∀ paP saP (rB : MachineRegs),
      let bobSd : ProtoSessionData :=
        { bobSd0 with
          remoteRegistrationId := pm.registrationId,
          localRegistrationId := localRegId }
      paL - (pops.callPhys + sops.pollPhys) ≤ paP →
      saL - (pops.callSlots + sops.pollSlots) ≤ saP →
      rB.sp = rb0.sp - 0xcd0#64 → rB.x19 = a.futPtr →
      rB.x21 = a.remoteAddrPtr → rB.x25 = a.ctPtr + 0xc8#64 →
      rB.x27 = a.pollSretPtr → rB.x29 = rb0.sp - 0x60#64 →
      SimdV10To15Eq rb0 rB →
      let spF := rb0.sp - 0xcd0#64
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x15b0#64)
        (ctx ∗ regsOwn rB ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
         ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
         SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full
           (pops.promotePrev [] none) (some bobSd) ∗
         ptsToUninit (a.futPtr + 0x250#64) 8 ∗
         ptsToU64 (a.futPtr + 0x258#64) .full
           (1#64 ||| (kp.preKeyId.zeroExtend 64 <<< 32)) ∗
         ptsToU32 (a.futPtr + 0x260#64) .full pm.signedPreKeyId ∗
         ptsToUninit (a.futPtr + 0x264#64) 0x40 ∗
         ptsToUninit (a.futPtr + 0x2a4#64) 1 ∗
         ptsToUninit (a.futPtr + 0x2a5#64) 0x513 ∗
         PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
         DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗
         fdCredit 1 ∗ fsEntries dqFs entries ∗
         ptsToUninit spF 0xb8 ∗
         ptsToU64 (spF + 0xb8#64) .full a.cxPtr ∗
         ptsToUninit (spF + 0xc0#64) 0xba0 ∗
         MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap paP saP ∗ Keep) post) :
    let spF := rb0.sp - 0xcd0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x08bc#64)
      (ctx ∗ regsOwn rLr ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
       ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
       SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] none ∗
       ptsToUninit (a.futPtr + 0x250#64) 0x54 ∗
       ptsToUninit (a.futPtr + 0x2a4#64) 1 ∗ ptsToUninit (a.futPtr + 0x2a5#64) 3 ∗
       Bug33PpiEnv pl a ∗
       KeyPairAt (a.futPtr + 0x378#64) .full ourSpkKp ∗
       ptsToUninit (a.futPtr + 0x3b8#64) 0x20 ∗
       ptsToUninit (a.futPtr + 0x468#64) 0x69 ∗
       ptsToU8 (a.futPtr + 0x4d1#64) .full 0#8 ∗
       ptsToU8 (a.futPtr + 0x4d2#64) .full 0#8 ∗
       ptsToUninit (a.futPtr + 0x4d3#64) 5 ∗
       SessionStructureOwn m.Block (a.futPtr + 0x4d8#64) .full bobSd0 ∗
       ptsToU64 (a.futPtr + 0x630#64) .full (a.futPtr + 0x4d8#64) ∗
       ptsToUninit (a.futPtr + 0x638#64) 0xc0 ∗
       KemKeyPairOwn m.Block (a.futPtr + 0x6f8#64) .full kpkPub kpkSec ∗
       ptsToUninit (a.futPtr + 0x718#64) 0x50 ∗
       ptsToU64 (a.futPtr + 0x768#64) .full localRegFut ∗
       ptsToU64 (a.futPtr + 0x770#64) .full
         (pl.atomAddr getLocalRegistrationIdFutVtAtom.id) ∗
       ptsToUninit (a.futPtr + 0x778#64) 0x40 ∗
       BoxedFuture16SelfOwn m.Block localRegFut a.identityStorePtr 0#8 ∗
       PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
       DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗
       fdCredit 1 ∗ fsEntries dqFs entries ∗
       ptsToUninit spF 0xb0 ∗
       ptsToU64 (spF + 0xb0#64) .full (a.futPtr + 0x378#64) ∗
       ptsToU64 (spF + 0xb8#64) .full a.cxPtr ∗
       ptsToU64 (spF + 0xc0#64) .full (a.futPtr + 0x4d2#64) ∗
       ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗
       ptsToUninit (spF + 0xd0#64) 8 ∗
       ptsToU64 (spF + 0xd8#64) .full (a.futPtr + 0x370#64) ∗
       ptsToUninit (spF + 0xe0#64) 0xb80 ∗
       MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap paL saL ∗ Keep) post := by
  dsimp only; set spF := rb0.sp - 0xcd0#64
  let bobSd : ProtoSessionData :=
    { bobSd0 with
      remoteRegistrationId := pm.registrationId,
      localRegistrationId := localRegId }
  have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_lt : spF.toNat + 0xc60 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h3d0_al : (spF + 0x3d0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h3d0_48 : (spF + 0x3d0#64).toNat + 48 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have h3d0_344 : (spF + 0x3d0#64).toNat + 344 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hsp_lo : ptsToUninit spF 0xb0 =
      (ptsToUninit spF 0x98 ∗ ptsToUninit (spF + 0x98#64) 8 ∗
       ptsToUninit (spF + 0xa0#64) 8 ∗ ptsToUninit (spF + 0xa8#64) 8) := by
    rw [split_uninit spF 0x98 0x18 0xb0,
      split_uninit (spF + 0x98#64) 8 0x10 0x18,
      show (spF + 0x98#64) + 8#64 = spF + 0xa0#64 by bv_omega,
      split_uninit (spF + 0xa0#64) 8 8 0x10,
      show (spF + 0xa0#64) + 8#64 = spF + 0xa8#64 by bv_omega]
  have he0_sp : ptsToUninit (spF + 0xe0#64) 0xb80 =
      (ptsToUninit (spF + 0xe0#64) 8 ∗ ptsToUninit (spF + 0xe8#64) 0x2e8 ∗
       ptsToUninit (spF + 0x3d0#64) 48 ∗ ptsToUninit (spF + 0x400#64) 296 ∗
       ptsToUninit (spF + 0x528#64) 0x738) := by
    rw [split_uninit (spF + 0xe0#64) 8 0xb78 0xb80,
      show (spF + 0xe0#64) + 8#64 = spF + 0xe8#64 by bv_omega,
      split_uninit (spF + 0xe8#64) 0x2e8 0x890 0xb78,
      show (spF + 0xe8#64) + 0x2e8#64 = spF + 0x3d0#64 by bv_omega,
      split_uninit (spF + 0x3d0#64) 48 0x860 0x890,
      show (spF + 0x3d0#64) + 48#64 = spF + 0x400#64 by bv_omega,
      split_uninit (spF + 0x400#64) 296 0x738 0x860,
      show (spF + 0x400#64) + 296#64 = spF + 0x528#64 by bv_omega]
  sep_rw [Entails.of_eq hsp_lo]; sep_rw [Entails.of_eq he0_sp]
  refine reaches_with_fut_vt hs.vt_get_local_reg (hk := ?_); dsimp only
  refine reaches_with_bug33Mdp bug33MdpWin_08bc 0x8bc 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode0 _ => ?_
  have _ := hcode0
  rw [regs_eq_of_fields rLr
    { rLr with
      sp := spF, x0 := localRegFut,
      x1 := pl.atomAddr getLocalRegistrationIdFutVtAtom.id,
      x19 := a.futPtr, x21 := a.futPtr + 0x370#64, x24 := a.cxPtr,
      x26 := a.futPtr + 0x4d2#64, x27 := a.pollSretPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hspL) (h0 := hx0) (h1 := hx1) (h19 := hx19) (h21 := hx21)
    (h24 := hx24) (h26 := hx26) (h27 := hx27) (h29 := hx29)]
  sym_steps to 0x0c; sym_step; sym_bind_regs rPollL
  have hsimdPL : SimdV10To15Eq rb0 rPollL := simdV10To15Eq_upd hsimdL
  refine reaches_blr_call (rb := rPollL) (cap := rem)
    (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
      bug33MdpWin_08bc.id 0x8bc).atomAddr bug33MdpWin_08bc.id + 0x10#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (hs.poll_get_local_reg_ok (spF + 0x3d0#64) localRegFut a.identityStorePtr
        dqIdOwn dqFs entries chIdOwn paL saL))
    hspF_al rfl (by dsimp [getLocalRegistrationIdPollSpec]; omega)
    (by rw [show rPollL.sp = spF from rfl]
        dsimp only [getLocalRegistrationIdPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h3d0_al, h3d0_48, hv_reg, by omega, by omega⟩,
          emp_sepConj]
        sep_frame; try exact Entails.rfl) fun rL2 hcsL2 => ?_
  rw [show rPollL.sp = spF from rfl]
  dsimp only [getLocalRegistrationIdPollSpec]; sym_open_inv as ⟨paM, saM, hpaM, hsaM⟩
  have hsimdL2 : SimdV10To15Eq rb0 rL2 := simdV10To15Eq_step hsimdPL hcsL2
  refine reaches_bupd_sub (boxedFut16Self_to_raw m.Block localRegFut a.identityStorePtr 1#8)
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨hfut_ne, _, _⟩
  rw [regs_eq_of_fields rL2
    { rL2 with
      sp := spF, x19 := a.futPtr, x21 := a.futPtr + 0x370#64, x24 := a.cxPtr,
      x26 := a.futPtr + 0x4d2#64, x27 := a.pollSretPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsL2.sp_eq) (h19 := hcsL2.x19_eq) (h21 := hcsL2.x21_eq)
    (h24 := hcsL2.x24_eq) (h26 := hcsL2.x26_eq) (h27 := hcsL2.x27_eq)
    (h29 := hcsL2.x29_eq)]
  rw [hlr]
  dsimp only [PollReadyU32ResultOwn]; sym_open_inv as ⟨tail36, _, hl36⟩
  have h36_sp := split_tail36_u32_qwords4 ((spF + 0x3d0#64) + 12#64) hl36
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h36_sp
  sep_rw [Entails.of_eq h36_sp]
  sym_steps; sym_bind_regs rTo9f4
  exit_mdp3_to ctx 0x09f4#64
  refine reaches_forget_u64 (spF + 0xb8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xd8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0xd8#64) 8 8 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_fut_vt hs.vt_get_local_reg (hk := ?_); dsimp only
  refine reaches_with_bug33Mdp bug33MdpWin_09f4 0x9f4 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode1 hven1 => ?_
  have _ := hcode1
  have hv54 := hven1 bug33MdpWin_09f4.id 0x54
  have hv8c := hven1 bug33MdpWin_09f4.id 0x8c
  have hv98 := hven1 bug33MdpWin_09f4.id 0x98
  have hvc4 := hven1 bug33MdpWin_09f4.id 0xc4
  have hvd8 := hven1 bug33MdpWin_09f4.id 0xd8
  have _ := hv54; have _ := hv8c; have _ := hv98; have _ := hvc4; have _ := hvd8
  sym_steps to 0x38; sym_bind_regs rPreD
  have hsimdPD : SimdV10To15Eq rb0 rPreD :=
    simdV10To15Eq_upd (simdV10To15Eq_upd hsimdL2)
  refine reaches_step_sub ctx bug33MdpWin_09f4 0x9f4 rPreD spF rem
    (pcEnd := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
      bug33MdpWin_09f4.id 0x9f4).atomAddr bug33MdpWin_09f4.id + 0x44#64)
    (by sep_frame; exact Entails.rfl)
    (fun [_] => by
      sym_branch hdz
      · sym_pack_post
      · sym_steps to 0x40; sym_step; sym_bind_regs rCD
        refine reaches_blr_call (rb := rCD) (cap := rem)
          (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
            bug33MdpWin_09f4.id 0x9f4).atomAddr bug33MdpWin_09f4.id + 0x44#64)
          (AbiCallOk.mono_ctx (sepConj_elim_right _ _) hs.fut_drop_noop_ok)
          hspF_al rfl (by dsimp [noopRetSpec]; omega)
          (by rw [show rCD.sp = spF from rfl]; dsimp only [noopRetSpec]
              sep_frame; exact Entails.rfl) fun rD1 _ => ?_
        rw [show rCD.sp = spF from rfl]; dsimp only [noopRetSpec]; sym_pack_post)
    fun rD hcsD => ?_
  have hsimdD : SimdV10To15Eq rb0 rD := simdV10To15Eq_step hsimdPD hcsD
  rw [regs_eq_of_fields rD
    { rD with
      sp := spF, x19 := a.futPtr,
      x20 := pl.atomAddr getLocalRegistrationIdFutVtAtom.id,
      x21 := localRegFut, x22 := (word32OfBytesLE tail36 0).zeroExtend 64,
      x23 := localRegId.zeroExtend 64, x25 := word64OfBytesLE (tail36.drop 20) 0,
      x26 := a.futPtr + 0x4d2#64, x27 := a.pollSretPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsD.sp_eq) (h19 := hcsD.x19_eq) (h20 := hcsD.x20_eq)
    (h21 := hcsD.x21_eq) (h22 := hcsD.x22_eq) (h23 := hcsD.x23_eq)
    (h25 := hcsD.x25_eq) (h26 := hcsD.x26_eq) (h27 := hcsD.x27_eq)
    (h29 := hcsD.x29_eq)]
  have hfree_rem : m.freeStackNeed ≤ rem := by omega
  sym_steps
  sym_call (liftBug33MdpSymOk bug33MdpWin_09f4 0x9f4
    (ptsTo_drop_future_dealloc m localRegFut 16 paM saM hpl hrt hm))
  sym_bind_regs rF; have hcsF := ‹CalleeSavedPreserved _ _›
  have hsimdF : SimdV10To15Eq rb0 rF :=
    simdV10To15Eq_upd (simdV10To15Eq_step hsimdD hcsF)
  refine reaches_forget_u64 (spF + 0x3d0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32 (spF + 0x3d8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32 (spF + 0x3dc#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x3e0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x3e8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x3f0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x3f8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x3d0#64) 8 4 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x3d0#64) 12 4 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x3d0#64) 16 8 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x3d0#64) 24 8 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x3d0#64) 32 8 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x3d0#64) 40 8 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x3d0#64) 48 296 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  (conv => arg 3; dsimp only [Bug33PpiEnv, KemKeyPairOwn, RustBoxSliceOwn])
  sym_open_inv as ⟨ekPtr, dkPtr, _, hek_len, hdk_len, _, _, hek_ne, _, _, _, hdk_ne, _⟩
  simp only [hek_len, hdk_len, show ¬(1568 = 0) by decide,
    show ¬(3168 = 0) by decide, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_forget_ptsTo_len ekPtr (bs := kpkPub) 1568 hek_len
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len dkPtr (bs := kpkSec) 3168 hdk_len
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub
    (sessionStructure_regIds_lens m.Block (a.futPtr + 0x4d8#64) bobSd0
      pm.registrationId localRegId)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub
    (bug33_pksm_pko_lens m.Block a.ctPtr dqCt pm kp innerAddrs hkp)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨kpCtPtr, hne⟩
  sym_steps
  refine reaches_apply_sub
    (sepImp_mp_swap
      (ptsToU32 ((a.futPtr + 0x4d8#64) + 0x150#64) .full pm.registrationId ∗
       ptsToU32 ((a.futPtr + 0x4d8#64) + 0x154#64) .full localRegId)
      (SessionStructureOwn m.Block (a.futPtr + 0x4d8#64) .full bobSd))
    (by dsimp only [ptsToU32]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
        sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub
    (reloc_sessionStructure m.Block .full bobSd (a.futPtr + 0x4d8#64)
      (spF + 0x3d0#64) h3d0_344)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨bs344, hl344⟩
  have hmc_len : bs344.length =
      (BitVec.zeroExtend 64 (BitVec.truncate 32 344#64)).toNat := by simp [hl344]
  have hmc_dst : (spF + 0x3d0#64).toNat +
      (BitVec.zeroExtend 64 (BitVec.truncate 32 344#64)).toNat ≤ 2 ^ 64 := by
    dsimp only [spF]; bv_omega
  have hmc_src : (a.futPtr + 0x4d8#64).toNat +
      (BitVec.zeroExtend 64 (BitVec.truncate 32 344#64)).toNat ≤ 2 ^ 64 := by bv_omega
  sym_call (liftBug33MdpSymOk bug33MdpWin_09f4 0x9f4
    (bug33_memcpy_uninit_ok .full bs344 hpl hrt))
  sym_bind_regs rMc
  have hsimdMc : SimdV10To15Eq rb0 rMc :=
    simdV10To15Eq_upd (simdV10To15Eq_step hsimdF ‹CalleeSavedPreserved _ _›)
  refine reaches_apply_sub
    (sepImp_mp_swap (ptsTo (spF + 0x3d0#64) .full bs344)
      (SessionStructureOwn m.Block (spF + 0x3d0#64) .full bobSd))
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (a.futPtr + 0x4d8#64) (bs := bs344) 344 hl344
    (by sep_frame; exact Entails.rfl) ?_
  have hrec_ne : a.futPtr + 0xe0#64 ≠ 0#64 := by bv_omega
  have hrec_al : (a.futPtr + 0xe0#64).toNat % 8 = 0 := by
    have := ha.2.2.2.2.1; bv_omega
  have hcall_rem : pops.callStack ≤ rem := by omega
  have hpa_pr : pops.callPhys ≤ paM := by omega
  have hsa_pr : pops.callSlots ≤ saM := by omega
  sym_steps
  sym_call (liftBug33MdpSymOk bug33MdpWin_09f4 0x9f4
    (hp.session_record_promote_state_ok (a.futPtr + 0xe0#64) (spF + 0x3d0#64)
      [] none bobSd paM saM))
  sym_bind_regs rPr
  have hsimdPr : SimdV10To15Eq rb0 rPr :=
    simdV10To15Eq_upd (simdV10To15Eq_step hsimdMc ‹CalleeSavedPreserved _ _›)
  sym_open_inv as ⟨paP, saP, hpaP, hsaP⟩
  sym_steps
  sym_call (liftBug33MdpSymOk bug33MdpWin_09f4 0x9f4
    (ptsTo_drop_future_dealloc m ekPtr 1568 paP saP hpl hrt hm))
  sym_bind_regs rF1
  have hsimdF1 : SimdV10To15Eq rb0 rF1 :=
    simdV10To15Eq_upd (simdV10To15Eq_step hsimdPr ‹CalleeSavedPreserved _ _›)
  sym_steps
  sym_call (liftBug33MdpSymOk bug33MdpWin_09f4 0x9f4
    (ptsTo_drop_future_dealloc m dkPtr 3168 paP saP hpl hrt hm))
  sym_bind_regs rF2
  have hsimdF2 : SimdV10To15Eq rb0 rF2 :=
    simdV10To15Eq_upd (simdV10To15Eq_step hsimdF1 ‹CalleeSavedPreserved _ _›)
  sym_steps; sym_bind_regs rTo150c
  exit_mdp3_to ctx 0x150c#64
  refine reaches_apply_sub
    (sepImp_mp_swap
      (ptsToU64 (a.ctPtr + 0x90#64) dqCt kpCtPtr ∗
       ptsToU32 (a.ctPtr + 0xa0#64) dqCt kp.preKeyId ∗
       ptsToU32 (a.ctPtr + 0xe8#64) dqCt pm.registrationId ∗
       ptsToU32 (a.ctPtr + 0xec#64) dqCt pm.signedPreKeyId)
      (PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs))
    (by dsimp only [ptsToU64, ptsToU32]; sep_frame; exact Entails.rfl) ?_
  have h250_sp : ptsToUninit (a.futPtr + 0x250#64) 0x54 =
      (ptsToUninit (a.futPtr + 0x250#64) 8 ∗ ptsToUninit (a.futPtr + 0x258#64) 8 ∗
       ptsToUninit (a.futPtr + 0x260#64) 4 ∗ ptsToUninit (a.futPtr + 0x264#64) 4 ∗
       ptsToUninit (a.futPtr + 0x268#64) 8 ∗ ptsToUninit (a.futPtr + 0x270#64) 8 ∗
       ptsToUninit (a.futPtr + 0x278#64) 8 ∗ ptsToUninit (a.futPtr + 0x280#64) 0x24) := by
    rw [split_uninit (a.futPtr + 0x250#64) 8 0x4c 0x54,
      show (a.futPtr + 0x250#64) + 8#64 = a.futPtr + 0x258#64 by bv_omega,
      split_uninit (a.futPtr + 0x258#64) 8 0x44 0x4c,
      show (a.futPtr + 0x258#64) + 8#64 = a.futPtr + 0x260#64 by bv_omega,
      split_uninit (a.futPtr + 0x260#64) 4 0x40 0x44,
      show (a.futPtr + 0x260#64) + 4#64 = a.futPtr + 0x264#64 by bv_omega,
      split_uninit (a.futPtr + 0x264#64) 4 0x3c 0x40,
      show (a.futPtr + 0x264#64) + 4#64 = a.futPtr + 0x268#64 by bv_omega,
      split_uninit (a.futPtr + 0x268#64) 8 0x34 0x3c,
      show (a.futPtr + 0x268#64) + 8#64 = a.futPtr + 0x270#64 by bv_omega,
      split_uninit (a.futPtr + 0x270#64) 8 0x2c 0x34,
      show (a.futPtr + 0x270#64) + 8#64 = a.futPtr + 0x278#64 by bv_omega,
      split_uninit (a.futPtr + 0x278#64) 8 0x24 0x2c,
      show (a.futPtr + 0x278#64) + 8#64 = a.futPtr + 0x280#64 by bv_omega]
  sep_rw [Entails.of_eq h250_sp]
  refine reaches_with_bug33Mdp bug33MdpWin_150c 0x150c 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode2 hven2 => ?_
  have _ := hcode2
  have hv40 := hven2 bug33MdpWin_150c.id 0x40; have _ := hv40
  have hx23_1 : rTo150c.x23 = 1#64 := by dsimp only [rTo150c, rF2, rF1, rPr]; simp [hne]
  rw [regs_eq_of_fields rTo150c
    { rTo150c with
      sp := spF, x9 := resultOkNeg2Word, x19 := a.futPtr,
      x20 := pm.signedPreKeyId.zeroExtend 64, x21 := 0#64,
      x22 := kp.preKeyId.zeroExtend 64, x23 := 1#64,
      x24 := a.futPtr + 0x4d2#64, x25 := 0#64, x27 := a.pollSretPtr,
      x28 := 0#64, x29 := rb0.sp - 0x60#64 }
    (hsp := rfl) (h9 := rfl) (h19 := rfl) (h20 := rfl) (h21 := rfl)
    (h22 := rfl) (h23 := hx23_1) (h24 := rfl) (h25 := rfl) (h27 := rfl)
    (h28 := rfl) (h29 := rfl)]
  have hppi_rem : 48 ≤ rem := by omega
  sym_steps
  sym_call (liftBug33MdpAtomOk bug33MdpWin_150c 0x150c (by decide)
    (bug33_drop_glue_ppi_noop_ok (a.futPtr + 0x378#64) .full 1#8 hctx))
  sym_bind_regs rPpi
  have hsimdPpi : SimdV10To15Eq rb0 rPpi :=
    simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd hsimdF2)
      ‹CalleeSavedPreserved _ _›)
  sym_steps to 0xa4; sym_bind_regs rB
  exit_mdp3_to ctx 0x15b0#64
  have hpko_bfi :
      (if (BitfieldOp.BFM == BitfieldOp.UBFM) = true then
        (BitVec.zeroExtend 64 (BitVec.truncate 32
            (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
             BitVec.zeroExtend 64 (BitVec.truncate 32 1#64))) |||
          BitVec.zeroExtend 64 kp.preKeyId <<< 32) >>> 8 <<< 8
      else
        1#64 &&& ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 56 - 1) <<< 8) |||
          ((BitVec.zeroExtend 64 (BitVec.truncate 32
              (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
               BitVec.zeroExtend 64 (BitVec.truncate 32 1#64))) |||
            BitVec.zeroExtend 64 kp.preKeyId <<< 32) >>> 8 &&&
            BitVec.ofNat 64 (Nat.shiftLeft 1 56 - 1)) <<< 8) =
      (1#64 ||| (kp.preKeyId.zeroExtend 64 <<< 32)) := by
    simp only [show (BitfieldOp.BFM == BitfieldOp.UBFM) = false from rfl,
      Bool.false_eq_true, ↓reduceIte,
      show BitVec.zeroExtend 64 (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
         BitVec.zeroExtend 64 (BitVec.truncate 32 1#64))) = 1#64 from rfl,
      show BitVec.ofNat 64 (Nat.shiftLeft 1 56 - 1) = 72057594037927935#64 from rfl]
    exact bug33_pko_bfi kp.preKeyId
  rw [hpko_bfi]
  refine reaches_forget_u64 (a.futPtr + 0x250#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32 (a.futPtr + 0x264#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x268#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x270#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x278#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x264#64) 4 8 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x264#64) 12 8 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x264#64) 20 8 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x264#64) 28 0x24 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x310#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x368#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u8 (a.futPtr + 0x370#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_reloc (reloc_keyPair .full ourSpkKp) (a.futPtr + 0x378#64)
    (by bv_omega) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x3d8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x3e0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x3e8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x3f0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x3f8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x400#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x448#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x450#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x458#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x460#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u8 (a.futPtr + 0x4d1#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u8 (a.futPtr + 0x4d2#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x630#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x6f8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x700#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x708#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x710#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x768#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x770#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x2a5#64) 3 0x68 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x2a5#64) 0x6b 8 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x2a5#64) 0x73 0x50 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x2a5#64) 0xc3 8 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x2a5#64) 0xcb 1 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x2a5#64) 0xcc 7 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x2a5#64) 0xd3 64 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x2a5#64) 0x113 0x20 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x2a5#64) 0x133 8 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x2a5#64) 0x13b 8 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x2a5#64) 0x143 8 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x2a5#64) 0x14b 8 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x2a5#64) 0x153 8 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x2a5#64) 0x15b 8 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x2a5#64) 0x163 0x40 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x2a5#64) 0x1a3 8 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x2a5#64) 0x1ab 8 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x2a5#64) 0x1b3 8 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x2a5#64) 0x1bb 8 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x2a5#64) 0x1c3 0x69 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x2a5#64) 0x22c 1 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x2a5#64) 0x22d 1 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x2a5#64) 0x22e 5 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x2a5#64) 0x233 344 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x2a5#64) 0x38b 8 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x2a5#64) 0x393 0xc0 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x2a5#64) 0x453 8 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x2a5#64) 0x45b 8 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x2a5#64) 0x463 8 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x2a5#64) 0x46b 8 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x2a5#64) 0x473 0x50 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x2a5#64) 0x4c3 8 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x2a5#64) 0x4cb 8 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x2a5#64) 0x4d3 0x40 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x98#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xa0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xb0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xc0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xc8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xd0#64) _ (by sep_frame; exact Entails.rfl) ?_
  sep_rw [Entails.of_eq (ptsToU64_pair_eq (spF + 0xd8#64)
    (a.futPtr + 0x370#64) (word64OfBytesLE (tail36.drop 4) 0)).symm]
  refine reaches_forget_u64 (spF + 0xd8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xe0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x98 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0xa0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0xa8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0xb0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0xc0#64) 8 8 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0xc0#64) 16 8 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0xc0#64) 24 8 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0xc0#64) 32 8 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0xc0#64) 40 0x2e8 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0xc0#64) 0x310 344 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0xc0#64) 0x468 0x738 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre
    (by dsimp only [ptsToU64, ptsToU32, spF]; simp only [Nat.reduceAdd]; sep_cancel)
    (hk paP saP rB (by omega) (by omega) rfl rfl rfl rfl rfl rfl
      (simdV10To15Eq_upd hsimdPpi))

end BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekey3
