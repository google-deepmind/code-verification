/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey2a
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
import BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekeyBase
import BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekey1

/-!
# `Historical/WeakState` `message_decrypt_prekey` Stage A Part 2b (`WeakStateDecryptPrekey2b`)

Verifies Steps 6a (`0x075c -> 0x0a28 -> 0x1064 -> 0x0994`: poll `idkp`,
`is_same_account`, `RecipientParamsOwn` at `a.futPtr + 0x658`,
`initialize_bob_session`, stage `bobSd0` to `a.futPtr + 0x4f8`,
`get_local_registration_id`) and 6b (`0x0994 -> 0x0ac0 -> 0x15a8`: poll
`localRegId`, `SessionRecord::promote_state`, drop `KemKeyPairOwn`, branch to
Stage B `+0x15a8`).
-/

@[expose] public section

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

namespace BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey2b

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved AbiCallOk
  CodeAtomLoaded StackBelow Reaches emp regsOwn ptsTo ptsToU8 ptsToU32 ptsToU64
  ptsToU128 ptsToUninit fdCredit fsEntries emp_sepConj sepConj_emp sepConj_assoc
  sepConj_mono_left sepConj_mono_right sepConj_elim_left sepConj_elim_right
  sepExists_elim sepExists_intro sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_elim_left pure_sepConj_intro_left sepImp_intro pers_dup
  ptsTo_append
)
open AtomSep.ObjLink (CodeAtom LinkPlacement)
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
open LibsignalBinary.Proofs.Cli.HandshakeBase (messageDecryptPrekeyClosureAtom)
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
  MdpFrontArgs MdpFrontArgsValid MdpArgsBlock MdpPpiEnv regs_eq_of_fields
  simdV10To15Eq_upd sepImp_mp_swap reaches_pers_extract reaches_bupd_sub
  reaches_with_fut_vt exit_mdpSub split_ptsTo_word32 split_uninit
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
open BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekeyBase (
  bug33_memcpy_uninit_ok vt_slot_get_local_reg_of_vt
)
open BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekey1 (
  ptsTo_drop_future_dealloc reaches_forget_u128
)
open BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyAtoms (
  WeakStateDecryptPrekeyCtx wsMdpWin_075c wsMdpWin_0994 wsMdpWin_0a28
  wsMdpWin_0ac0 wsMdpWin_1064
)
open BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyBase (
  WeakStatePlacement reaches_with_wsMdp
)
open BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey1 (
  liftWsMdpSymOk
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
  readSlice_7_0_4 readSlice_7_3_4 readSlice_8_1_4 readSlice_8_4_4
  writeSlice_7_0 writeSlice_7_3 leBytes32_word32_4 zext64_trunc32 trunc8_zext64
  orr_wzr_trunc32 word128_leBytes128_pair_0 word128_leBytes128_pair_16

local macro "exit_ws2b_to " c:term:max targetOff:term : tactic =>
  `(tactic| (
    apply exit_mdpSub $c $targetOff
    on_goal 1 => (
      dsimp only [shiftAtomPl, shiftAtomAddr]
      simp only [BEq.rfl, ↓reduceIte, BitVec.sub_eq_add_neg,
        BitVec.add_assoc, BitVec.reduceAdd]
      try rfl)))

/-! ## 1. Local Pure Lenses & `RecipientParamsOwn` Packer at `+0x658` -/

private theorem ws_pack_recipientParams (block : BitVec 64 → Nat → SepProp)
    (futPtr ctPtr : BitVec 64) (ourIk : IdentityKey) (ourIdSk : PrivateKey)
    (ourSpkKp : KeyPair) (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec : List (BitVec 8)) (ourOpkKp : Option KeyPair)
    (selfSess : Bool) (pad6 : List (BitVec 8))
    (hfut_lt : futPtr.toNat + 0x7d8 ≤ 2 ^ 64) (hl6 : pad6.length = 6) :
    (ptsTo (futPtr + 0x658#64) .full ourIk.publicKey.bytes.toList ∗
     ptsTo (futPtr + 0x678#64) .full ourIdSk.bytes.toList ∗
     ptsTo (futPtr + 0x698#64) .full ourSpkKp.publicKey.bytes.toList ∗
     ptsTo (futPtr + 0x6b8#64) .full ourSpkKp.privateKey.bytes.toList ∗
     ptsTo (futPtr + 0x6d8#64) .full theirIk.publicKey.bytes.toList ∗
     ptsTo (futPtr + 0x6f8#64) .full theirEk.bytes.toList ∗
     KemKeyPairOwn block (futPtr + 0x718#64) .full kpkPub kpkSec ∗
     ptsToU64 (futPtr + 0x738#64) .full (ctPtr + 0x90#64) ∗
     OptKeyPairAt (futPtr + 0x740#64) .full ourOpkKp ∗
     ptsTo (futPtr + 0x781#64) .full
       [BitVec.truncate 8 (if selfSess then 1#64 else 0#64)] ∗
     ptsTo (futPtr + 0x782#64) .full pad6) ⊢
    RecipientParamsOwn block (futPtr + 0x658#64) (ctPtr + 0x90#64) .full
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

private theorem ws_pksm_pko_no_opk_lens (block : BitVec 64 → Nat → SepProp)
    (ctPtr : BitVec 64) (dqCt : Dfrac) (pm : PreKeySignalMessage)
    (kp : KyberPayload) (innerAddrs : Option (List (BitVec 8)))
    (hkp : pm.kyberPayload = some kp) (hopk : pm.preKeyId = none) :
    PreKeySignalMessageOwn block ctPtr dqCt pm innerAddrs ⊢
      ∃ₛ (kpCtPtr : BitVec 64) (pad4Opk : List (BitVec 8)),
        ⌜kpCtPtr ≠ 0#64 ∧ pad4Opk.length = 4⌝ ∗
        ptsTo (ctPtr + 0x78#64) dqCt (leBytes32 0#32 ++ pad4Opk) ∗
        ptsToU64 (ctPtr + 0x90#64) dqCt kpCtPtr ∗
        ptsToU32 (ctPtr + 0xa0#64) dqCt kp.preKeyId ∗
        ptsToU32 (ctPtr + 0xe8#64) dqCt pm.registrationId ∗
        ptsToU32 (ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗
        ((ptsTo (ctPtr + 0x78#64) dqCt (leBytes32 0#32 ++ pad4Opk) ∗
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
  dsimp only [OptKyberPayloadOwn]
  refine sepExists_mul_elim fun pad4 => pure_mul_elim fun ⟨h24, hl4⟩ => ?_
  refine Entails.trans (by sep_frame; exact Entails.rfl :
    _ ⊢ OptPreKeyIdAt (ctPtr + 0x78#64) dqCt none ∗ _) ?_
  dsimp only [OptPreKeyIdAt]
  refine sepExists_mul_elim fun pad4Opk => pure_mul_elim fun ⟨h8opk, hl4Opk⟩ => ?_
  sep_rw [rustBoxSlice_ptr_lens block (ctPtr + 0x90#64) dqCt kp.ciphertext]
  refine sepExists_mul_elim fun kpCtPtr => pure_mul_elim fun hne => ?_
  have hopk_jn :
      (ptsToU32 (ctPtr + 0x78#64) dqCt 0#32 ∗ ptsTo ((ctPtr + 0x78#64) + 4#64) dqCt pad4Opk) =
      ptsTo (ctPtr + 0x78#64) dqCt (leBytes32 0#32 ++ pad4Opk) := by
    have hp := (ptsTo_append (addr := ctPtr + 0x78#64) (dq := dqCt)
      (bs1 := leBytes32 0#32) (bs2 := pad4Opk) (by simp [hl4Opk])).symm
    dsimp only [ptsToU32]
    simpa only [show (leBytes32 0#32).length = 4 from rfl] using hp
  sep_rw [Entails.of_eq hopk_jn]
  refine Entails.trans ?_ (sepExists_intro _ kpCtPtr)
  refine Entails.trans ?_ (sepExists_intro _ pad4Opk)
  rw [pure_eq_emp ⟨hne, hl4Opk⟩, emp_sepConj,
    show (ctPtr + 0x90#64) + 16#64 = ctPtr + 0xa0#64 by bv_omega]
  let Rest :=
    SignalMessageOwn block ctPtr dqCt pm.message innerAddrs ∗
    RustBoxSliceOwn block (ctPtr + 0x80#64) dqCt pm.serialized ∗
    (ptsToU64 (ctPtr + 0x90#64) dqCt kpCtPtr -∗
      RustBoxSliceOwn block (ctPtr + 0x90#64) dqCt kp.ciphertext) ∗
    ptsTo ((ctPtr + 0x90#64) + 20#64) dqCt pad4 ∗
    PublicKeyAt (ctPtr + 0xa8#64) dqCt pm.baseKey ∗
    IdentityKeyAt (ctPtr + 0xc8#64) dqCt pm.identityKey ∗
    ptsToU8 (ctPtr + 0xf0#64) dqCt pm.messageVersion ∗
    ptsTo (ctPtr + 0xf1#64) dqCt pad7
  refine Entails.trans (by dsimp only [Rest]; sep_perm :
      _ ⊢ ptsTo (ctPtr + 0x78#64) dqCt (leBytes32 0#32 ++ pad4Opk) ∗
        ptsToU64 (ctPtr + 0x90#64) dqCt kpCtPtr ∗
        ptsToU32 (ctPtr + 0xa0#64) dqCt kp.preKeyId ∗
        ptsToU32 (ctPtr + 0xe8#64) dqCt pm.registrationId ∗
        ptsToU32 (ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗ Rest)
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))))))
  dsimp only [Rest]
  sep_rw [Entails.of_eq hopk_jn.symm]
  sep_rw [sepImp_mp_swap (ptsToU64 (ctPtr + 0x90#64) dqCt kpCtPtr)
    (RustBoxSliceOwn block (ctPtr + 0x90#64) dqCt kp.ciphertext)]
  refine Entails.trans ?_ (sepExists_intro _ pad7)
  rw [pure_eq_emp ⟨h248, hl7⟩, emp_sepConj]
  have hpk_opk :
      (ptsToU32 (ctPtr + 0x78#64) dqCt 0#32 ∗ ptsTo ((ctPtr + 0x78#64) + 4#64) dqCt pad4Opk) ⊢
      ∃ₛ pad4' : List (BitVec 8),
        ⌜(ctPtr + 0x78#64).toNat + 8 ≤ 2 ^ 64 ∧ pad4'.length = 4⌝ ∗
        ptsToU32 (ctPtr + 0x78#64) dqCt 0#32 ∗ ptsTo ((ctPtr + 0x78#64) + 4#64) dqCt pad4' := by
    refine Entails.trans ?_ (sepExists_intro _ pad4Opk)
    rw [pure_eq_emp ⟨h8opk, hl4Opk⟩, emp_sepConj]; exact Entails.rfl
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
  sep_rw [hpk_opk]; sep_rw [hpk_kp]; sep_perm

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

/-! ## 2. Bob Staging Pre (`0x1064 -> 0x1164`) & Post (`0x1164 -> 0x11ec`) -/

set_option maxHeartbeats 500000 in
private theorem ws_stage_bob_pre_1064 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ctx : SepProp) [SepPersistent ctx]
    [SepPersistent (CodeAtomLoaded wsMdpWin_1064
      (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id wsMdpWin_1064.id 0x1064) ∗ ctx)]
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
    (hfold_ik : (ptsTo (a.futPtr + 0x798#64) .full [a0, a1, a2, a3, a4, a5, a6] ∗
      ptsToU64 ((a.futPtr + 0x798#64) + 7#64) .full wMid0 ∗
      ptsToU64 ((a.futPtr + 0x798#64) + 15#64) .full wMid1 ∗
      ptsToU64 ((a.futPtr + 0x798#64) + 23#64) .full wMid2 ∗
      ptsToU64 ((a.futPtr + 0x798#64) + 31#64) .full wMid3) ⊢
      ptsTo (a.futPtr + 0x798#64) .full ourIk.publicKey.bytes.toList ∗
      ptsTo ((a.futPtr + 0x798#64) + 32#64) .full skHead7)
    (hfold_sk : (ptsTo ((a.futPtr + 0x798#64) + 32#64) .full skHead7 ∗
      ptsToU64 ((a.futPtr + 0x798#64) + 39#64) .full wMid4 ∗
      ptsToU64 ((a.futPtr + 0x798#64) + 47#64) .full wMid5 ∗
      ptsToU64 ((a.futPtr + 0x798#64) + 55#64) .full w55 ∗
      ptsToU8 ((a.futPtr + 0x798#64) + 63#64) .full a63) ⊢
      ptsTo ((a.futPtr + 0x798#64) + 32#64) .full ourIdSk.bytes.toList)
    (hven : ∀ id off, pl.veneerAt id off = none)
    (ha : MdpFrontArgsValid a)
    (_hsp_lt : spF.toNat + 0xc80 ≤ 2 ^ 64) (hspF_al : spF.toNat % 16 = 0)
    (hrem : 1184 ≤ rem)
    (hr_sp : r.sp = spF) (hr_19 : r.x19 = a.futPtr)
    (hr_23 : r.x23 = wMid1) (hr_24 : r.x24 = wMid2)
    (hr_26 : r.x26 = spF + 0x370#64) (hr_27 : r.x27 = wMid5)
    (hr_28 : r.x28 = a.cxPtr) (hr_29 : r.x29 = spF + 0xc80#64)
    (hsimd : SimdV10To15Eq rb0 r) :
    let plS := shiftAtomPl pl messageDecryptPrekeyClosureAtom.id wsMdpWin_1064.id 0x1064
    Reaches onExit (plS.atomAddr wsMdpWin_1064.id + 0#64)
      ((CodeAtomLoaded wsMdpWin_1064 plS ∗ ctx) ∗ regsOwn r ∗ StackBelow spF rem ∗
       MdpPpiEnv pl a ∗
       KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗
       ptsTo (a.futPtr + 0x3d8#64) .full kemBs ∗
       ptsToU64 (a.futPtr + 0x488#64) .full (a.ctPtr + 0x90#64) ∗
       ptsTo (a.futPtr + 0x4b0#64) .full opkBs ∗
       ptsToU8 (a.futPtr + 0x4f1#64) .full 1#8 ∗
       ptsToUninit (a.futPtr + 0x798#64) 0x40 ∗
       CliAddressOwn m.Block a.localAddrPtr dqLoc lName lDev ∗
       CliAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev ∗
       PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗
       IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey ∗
       ptsToU64 (spF + 0x70#64) .full wMid4 ∗
       ptsToU64 (spF + 0x80#64) .full wMid0 ∗
       ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗
       ptsToU64 (spF + 0xb8#64) .full wMid3 ∗
       ptsTo (spF + 0x3c8#64) .full [a0, a1, a2, a3, a4, a5, a6] ∗
       ptsToUninit (spF + 0x3e0#64) 65 ∗ ptsToUninit (spF + 0x560#64) 32 ∗
       ptsToUninit (spF + 0x6a0#64) 32 ∗ ptsToUninit (spF + 0x7e0#64) 32 ∗
       ptsToUninit (spF + 0x930#64) 64 ∗ ptsToUninit (spF + 0xa90#64) 64 ∗
       ptsToU64 (spF + 0xbf0#64) .full w55 ∗ ptsToU8 (spF + 0xbf8#64) .full a63)
      (fun pc' => ⌜pc' = plS.atomAddr wsMdpWin_1064.id + 0x100#64⌝ ∗
        ∃ₛ rSa, ⌜rSa.sp = spF ∧
          rSa.x0 = (if isSameAccountBool ourIk lName pm.identityKey rName
            then 1#64 else 0#64) ∧
          rSa.x19 = a.futPtr ∧ rSa.x21 = a.ctPtr + 0x90#64 ∧
          rSa.x22 = spF + 0x930#64 ∧ rSa.x23 = spF + 0xa90#64 ∧
          rSa.x24 = a.futPtr + 0x398#64 ∧ rSa.x26 = spF + 0x370#64 ∧
          rSa.x28 = a.cxPtr ∧ rSa.x29 = spF + 0xc80#64 ∧
          SimdV10To15Eq rb0 rSa⌝ ∗
        regsOwn rSa ∗ StackBelow spF rem ∗ MdpPpiEnv pl a ∗
        KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗
        ptsToUninit (a.futPtr + 0x3d8#64) 0x20 ∗
        ptsToU64 (a.futPtr + 0x488#64) .full (a.ctPtr + 0x90#64) ∗
        ptsToUninit (a.futPtr + 0x4b0#64) 65 ∗
        ptsToU8 (a.futPtr + 0x4f1#64) .full 0#8 ∗
        ptsToUninit (a.futPtr + 0x798#64) 0x40 ∗
        CliAddressOwn m.Block a.localAddrPtr dqLoc lName lDev ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev ∗
        PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗
        IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey ∗
        ptsToUninit (spF + 0x70#64) 8 ∗ ptsToUninit (spF + 0x80#64) 8 ∗
        ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗
        ptsToUninit (spF + 0xb8#64) 8 ∗ ptsToUninit (spF + 0x3c8#64) 7 ∗
        ptsToU128 (spF + 0x3e0#64) .full (word128OfBytesLE opkBs 0) ∗
        ptsTo (spF + 0x3f0#64) .full
          (leBytes128 (word128OfBytesLE (opkBs.drop 16) 0) ++
           leBytes128 (word128OfBytesLE (opkBs.drop 32) 0)) ∗
        ptsToU128 (spF + 0x410#64) .full (word128OfBytesLE (opkBs.drop 48) 0) ∗
        ptsToU8 (spF + 0x420#64) .full (opkBs.getD 64 0#8) ∗
        ptsTo (spF + 0x560#64) .full kemBs ∗
        ptsTo (spF + 0x6a0#64) .full pm.identityKey.publicKey.bytes.toList ∗
        ptsToU128 (spF + 0x7e0#64) .full (word128OfBytesLE pm.baseKey.bytes.toList 0) ∗
        ptsToU128 (spF + 0x7f0#64) .full
          (word128OfBytesLE (pm.baseKey.bytes.toList.drop 16) 0) ∗
        ptsTo (spF + 0x930#64) .full ourIk.publicKey.bytes.toList ∗
        ptsTo (spF + 0x950#64) .full ourIdSk.bytes.toList ∗
        ptsTo (spF + 0xa90#64) .full ourSpkKp.publicKey.bytes.toList ∗
        ptsTo (spF + 0xab0#64) .full ourSpkKp.privateKey.bytes.toList ∗
        ptsToUninit (spF + 0xbf0#64) 9) := by
  dsimp only
  let plS := shiftAtomPl pl messageDecryptPrekeyClosureAtom.id wsMdpWin_1064.id 0x1064
  have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have _ := hspF_al; have _ := hrem
  have hcode : CodeAtomLoaded wsMdpWin_1064 plS ∗ ctx ⊢
      CodeAtomLoaded wsMdpWin_1064 plS := sepConj_elim_left _ _
  have hvfc := shiftAtomPl_no_veneers (parentId := messageDecryptPrekeyClosureAtom.id)
    (subId := wsMdpWin_1064.id) (startOff := 0x1064) hven wsMdpWin_1064.id 0xfc
  have _ := hcode; have _ := hvfc
  (conv => arg 3; dsimp only [MdpPpiEnv, KeyPairAt, IdentityKeyAt, PublicKeyAt, PrivateKeyAt])
  sym_open_inv as ⟨_, _, _, hb_bk, hb_ik⟩
  refine reaches_apply_sub
    (cliAddressOwn_to_protocolAddressOwn m.Block a.localAddrPtr dqLoc lName lDev)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨lDev32, hlDev⟩
  refine reaches_apply_sub
    (cliAddressOwn_to_protocolAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨rDev32, hrDev⟩
  have h798_sp : ptsToUninit (a.futPtr + 0x798#64) 0x40 =
      (ptsToUninit (a.futPtr + 0x798#64) 7 ∗
       ptsToUninit (a.futPtr + 0x79f#64) 8 ∗ ptsToUninit (a.futPtr + 0x7a7#64) 8 ∗
       ptsToUninit (a.futPtr + 0x7af#64) 8 ∗ ptsToUninit (a.futPtr + 0x7b7#64) 8 ∗
       ptsToUninit (a.futPtr + 0x7bf#64) 8 ∗ ptsToUninit (a.futPtr + 0x7c7#64) 8 ∗
       ptsToUninit (a.futPtr + 0x7cf#64) 8 ∗ ptsToUninit (a.futPtr + 0x7d7#64) 1) := by
    rw [split_uninit (a.futPtr + 0x798#64) 7 57 0x40,
      show (a.futPtr + 0x798#64) + 7#64 = a.futPtr + 0x79f#64 by bv_omega,
      split_uninit (a.futPtr + 0x79f#64) 8 49 57,
      show (a.futPtr + 0x79f#64) + 8#64 = a.futPtr + 0x7a7#64 by bv_omega,
      split_uninit (a.futPtr + 0x7a7#64) 8 41 49,
      show (a.futPtr + 0x7a7#64) + 8#64 = a.futPtr + 0x7af#64 by bv_omega,
      split_uninit (a.futPtr + 0x7af#64) 8 33 41,
      show (a.futPtr + 0x7af#64) + 8#64 = a.futPtr + 0x7b7#64 by bv_omega,
      split_uninit (a.futPtr + 0x7b7#64) 8 25 33,
      show (a.futPtr + 0x7b7#64) + 8#64 = a.futPtr + 0x7bf#64 by bv_omega,
      split_uninit (a.futPtr + 0x7bf#64) 8 17 25,
      show (a.futPtr + 0x7bf#64) + 8#64 = a.futPtr + 0x7c7#64 by bv_omega,
      split_uninit (a.futPtr + 0x7c7#64) 8 9 17,
      show (a.futPtr + 0x7c7#64) + 8#64 = a.futPtr + 0x7cf#64 by bv_omega,
      split_uninit (a.futPtr + 0x7cf#64) 8 1 9,
      show (a.futPtr + 0x7cf#64) + 8#64 = a.futPtr + 0x7d7#64 by bv_omega]
  have h3e0_sp : ptsToUninit (spF + 0x3e0#64) 65 =
      (ptsToUninit (spF + 0x3e0#64) 16 ∗ ptsToUninit (spF + 0x3f0#64) 32 ∗
       ptsToUninit (spF + 0x410#64) 16 ∗ ptsToUninit (spF + 0x420#64) 1) := by
    rw [split_uninit (spF + 0x3e0#64) 16 49 65,
      show (spF + 0x3e0#64) + 16#64 = spF + 0x3f0#64 by bv_omega,
      split_uninit (spF + 0x3f0#64) 32 17 49,
      show (spF + 0x3f0#64) + 32#64 = spF + 0x410#64 by bv_omega,
      split_uninit (spF + 0x410#64) 16 1 17,
      show (spF + 0x410#64) + 16#64 = spF + 0x420#64 by bv_omega]
  have h7e0_sp : ptsToUninit (spF + 0x7e0#64) 32 =
      (ptsToUninit (spF + 0x7e0#64) 16 ∗ ptsToUninit (spF + 0x7f0#64) 16) := by
    rw [split_uninit (spF + 0x7e0#64) 16 16 32,
      show (spF + 0x7e0#64) + 16#64 = spF + 0x7f0#64 by bv_omega]
  have h930_sp : ptsToUninit (spF + 0x930#64) 64 =
      (ptsToUninit (spF + 0x930#64) 32 ∗ ptsToUninit (spF + 0x950#64) 32) := by
    rw [split_uninit (spF + 0x930#64) 32 32 64,
      show (spF + 0x930#64) + 32#64 = spF + 0x950#64 by bv_omega]
  have ha90_sp : ptsToUninit (spF + 0xa90#64) 64 =
      (ptsToUninit (spF + 0xa90#64) 32 ∗ ptsToUninit (spF + 0xab0#64) 32) := by
    rw [split_uninit (spF + 0xa90#64) 32 32 64,
      show (spF + 0xa90#64) + 32#64 = spF + 0xab0#64 by bv_omega]
  have hopk_s := split_ptsTo65_qwords4_u8 (a.futPtr + 0x4b0#64) hlOpk
  have hbk_s := split_ptsTo32_dq (a.ctPtr + 0xa8#64) dqCt
    (bs := pm.baseKey.bytes.toList) pm.baseKey.bytes.2
  have hik_s := split_ptsTo32_dq (a.ctPtr + 0xc8#64) dqCt
    (bs := pm.identityKey.publicKey.bytes.toList) pm.identityKey.publicKey.bytes.2
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hfold_ik hfold_sk hopk_s hbk_s hik_s
  sep_rw [Entails.of_eq h798_sp]; sep_rw [Entails.of_eq h3e0_sp]
  sep_rw [Entails.of_eq h7e0_sp]; sep_rw [Entails.of_eq h930_sp]
  sep_rw [Entails.of_eq ha90_sp]; sep_rw [Entails.of_eq hopk_s]
  sep_rw [Entails.of_eq hbk_s]; sep_rw [Entails.of_eq hik_s]
  refine reaches_materialize_uninit (a.futPtr + 0x798#64) 7
    (by sep_frame; exact Entails.rfl) fun d7 hd7 => ?_
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, rfl⟩ := obtain_bytes7 hd7
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [regs_eq_of_fields r
    { r with
      sp := spF, x19 := a.futPtr, x23 := wMid1, x24 := wMid2,
      x26 := spF + 0x370#64, x27 := wMid5, x28 := a.cxPtr,
      x29 := spF + 0xc80#64 }
    (hsp := hr_sp) (h19 := hr_19) (h23 := hr_23) (h24 := hr_24)
    (h26 := hr_26) (h27 := hr_27) (h28 := hr_28) (h29 := hr_29)]
  sym_steps to 0x58
  simp only [AtomSep.Pure.readSlice, AtomSep.Pure.writeSlice, leBytes32_word32_4,
    List.take, List.drop]
  refine reaches_apply_sub hfold_ik
    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x84
  refine reaches_apply_sub hfold_sk
    (by dsimp only [ptsToU64, ptsToU8]; sep_frame; exact Entails.rfl) ?_
  sym_steps to 0xfc
  sep_rw [Entails.of_eq hik_s.symm]; sep_rw [Entails.of_eq hbk_s.symm]
  have hik_o : ptsTo (a.futPtr + 0x798#64) .full ourIk.publicKey.bytes.toList ⊢
      IdentityKeyAt (a.futPtr + 0x798#64) .full ourIk := by
    dsimp only [IdentityKeyAt, PublicKeyAt]
    rw [pure_eq_emp (by bv_omega), emp_sepConj]; exact Entails.rfl
  have hik_t : ptsTo (a.ctPtr + 0xc8#64) dqCt pm.identityKey.publicKey.bytes.toList ⊢
      IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey := by
    dsimp only [IdentityKeyAt, PublicKeyAt]
    rw [pure_eq_emp hb_ik, emp_sepConj]; exact Entails.rfl
  have hpack_spk :
      (ptsTo (a.futPtr + 0x398#64) .full ourSpkKp.publicKey.bytes.toList ∗
       ptsTo (a.futPtr + 0x3b8#64) .full ourSpkKp.privateKey.bytes.toList) ⊢
      KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp := by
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
  sym_call (liftWsMdpSymOk wsMdpWin_1064 0x1064
    (hp.identity_key_same_account_ok (a.futPtr + 0x798#64) a.localAddrPtr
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
  refine reaches_forget_ptsTo_len (a.futPtr + 0x3d8#64) (bs := kemBs) 32 hlKem
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u128 (a.futPtr + 0x4b0#64) _
    (by (try dsimp only [ptsToU128]); sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u128 (a.futPtr + 0x4c0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u128 (a.futPtr + 0x4d0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u128 (a.futPtr + 0x4e0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u8 (a.futPtr + 0x4f0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x4b0#64) 16 16 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x4b0#64) 32 16 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x4b0#64) 48 16 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x4b0#64) 64 1 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_reloc (reloc_idKey .full ourIk) (a.futPtr + 0x798#64)
    (by bv_omega) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (a.futPtr + 0x7b8#64) (bs := ourIdSk.bytes.toList)
    32 ourIdSk.bytes.2 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x798#64) 32 32 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x70#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x80#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xb8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x3c8#64) (bs := [a0, a1, a2, a3, a4, a5, a6])
    7 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xbf0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u8 (spF + 0xbf8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0xbf0#64) 8 1 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre ?_ (Reaches.refl onExit _ _)
  refine Entails.trans ?_ (sepExists_intro _ rSa)
  exact pure_sepConj_intro_left
    ⟨rfl, by dsimp only [rSa]; exact hx0_sa,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimdSa⟩
    (Entails.trans (by
      dsimp only [MdpPpiEnv, ptsToU64, ptsToU8, ptsToU128]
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
private theorem ws_stage_bob_post_1164 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ctx : SepProp)
    [SepPersistent (CodeAtomLoaded wsMdpWin_1064
      (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id wsMdpWin_1064.id 0x1064) ∗ ctx)]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    (rb0 rSa : MachineRegs) (spF : BitVec 64)
    (lName rName : List (BitVec 8))
    (pm : PreKeySignalMessage) (ourIk : IdentityKey) (ourIdSk : PrivateKey)
    (ourSpkKp : KeyPair) (ourOpkKp : Option KeyPair) (kpkPub kpkSec : List (BitVec 8))
    (kemBs opkBs : List (BitVec 8)) (hlKem : kemBs.length = 32) (hlOpk : opkBs.length = 65)
    (ha : MdpFrontArgsValid a) (_hsp_lt : spF.toNat + 0xc80 ≤ 2 ^ 64)
    (hspF_al : spF.toNat % 16 = 0)
    (hr_sp : rSa.sp = spF)
    (hr_0 : rSa.x0 = (if isSameAccountBool ourIk lName pm.identityKey rName
      then 1#64 else 0#64))
    (hr_19 : rSa.x19 = a.futPtr) (hr_21 : rSa.x21 = a.ctPtr + 0x90#64)
    (hr_22 : rSa.x22 = spF + 0x930#64) (hr_23 : rSa.x23 = spF + 0xa90#64)
    (hr_24 : rSa.x24 = a.futPtr + 0x398#64) (hr_26 : rSa.x26 = spF + 0x370#64)
    (hr_28 : rSa.x28 = a.cxPtr) (hr_29 : rSa.x29 = spF + 0xc80#64)
    (hsimd : SimdV10To15Eq rb0 rSa) :
    let plS := shiftAtomPl pl messageDecryptPrekeyClosureAtom.id wsMdpWin_1064.id 0x1064
    Reaches onExit (plS.atomAddr wsMdpWin_1064.id + 0x100#64)
      ((CodeAtomLoaded wsMdpWin_1064 plS ∗ ctx) ∗ regsOwn rSa ∗
       ptsToUninit (a.futPtr + 0x658#64) 0x130 ∗
       (ptsTo (a.futPtr + 0x718#64) .full kemBs -∗
         KemKeyPairOwn m.Block (a.futPtr + 0x718#64) .full kpkPub kpkSec) ∗
       (ptsTo (a.futPtr + 0x740#64) .full opkBs -∗
         OptKeyPairAt (a.futPtr + 0x740#64) .full ourOpkKp) ∗
       ptsToU128 (spF + 0x3e0#64) .full (word128OfBytesLE opkBs 0) ∗
       ptsTo (spF + 0x3f0#64) .full
         (leBytes128 (word128OfBytesLE (opkBs.drop 16) 0) ++
          leBytes128 (word128OfBytesLE (opkBs.drop 32) 0)) ∗
       ptsToU128 (spF + 0x410#64) .full (word128OfBytesLE (opkBs.drop 48) 0) ∗
       ptsToU8 (spF + 0x420#64) .full (opkBs.getD 64 0#8) ∗
       ptsTo (spF + 0x560#64) .full kemBs ∗
       ptsTo (spF + 0x6a0#64) .full pm.identityKey.publicKey.bytes.toList ∗
       ptsToU128 (spF + 0x7e0#64) .full (word128OfBytesLE pm.baseKey.bytes.toList 0) ∗
       ptsToU128 (spF + 0x7f0#64) .full
         (word128OfBytesLE (pm.baseKey.bytes.toList.drop 16) 0) ∗
       ptsTo (spF + 0x930#64) .full ourIk.publicKey.bytes.toList ∗
       ptsTo (spF + 0x950#64) .full ourIdSk.bytes.toList ∗
       ptsTo (spF + 0xa90#64) .full ourSpkKp.publicKey.bytes.toList ∗
       ptsTo (spF + 0xab0#64) .full ourSpkKp.privateKey.bytes.toList)
      (fun pc' => ⌜pc' = plS.atomAddr wsMdpWin_1064.id + 0x188#64⌝ ∗
        ∃ₛ r', ⌜r'.sp = spF ∧ r'.x0 = a.futPtr + 0x658#64 ∧
          r'.x1 = a.futPtr + 0x398#64 ∧ r'.x8 = spF + 0x3e0#64 ∧
          r'.x19 = a.futPtr ∧ r'.x26 = spF + 0x370#64 ∧
          r'.x28 = a.cxPtr ∧ r'.x29 = spF + 0xc80#64 ∧ SimdV10To15Eq rb0 r'⌝ ∗
        regsOwn r' ∗
        RecipientParamsOwn m.Block (a.futPtr + 0x658#64) (a.ctPtr + 0x90#64) .full
          ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kpkPub kpkSec ourOpkKp
          (isSameAccountBool ourIk lName pm.identityKey rName) ∗
        ptsToUninit (spF + 0x3e0#64) 65 ∗ ptsToUninit (spF + 0x560#64) 32 ∗
        ptsToUninit (spF + 0x6a0#64) 32 ∗ ptsToUninit (spF + 0x7e0#64) 32 ∗
        ptsToUninit (spF + 0x930#64) 64 ∗ ptsToUninit (spF + 0xa90#64) 64) := by
  dsimp only
  let plS := shiftAtomPl pl messageDecryptPrekeyClosureAtom.id wsMdpWin_1064.id 0x1064
  have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1; have _ := hspF_al
  have hcode : CodeAtomLoaded wsMdpWin_1064 plS ∗ ctx ⊢
      CodeAtomLoaded wsMdpWin_1064 plS := sepConj_elim_left _ _
  have _ := hcode
  have h658_sp : ptsToUninit (a.futPtr + 0x658#64) 0x130 =
      (ptsToUninit (a.futPtr + 0x658#64) 32 ∗ ptsToUninit (a.futPtr + 0x678#64) 32 ∗
       ptsToUninit (a.futPtr + 0x698#64) 32 ∗ ptsToUninit (a.futPtr + 0x6b8#64) 32 ∗
       ptsToUninit (a.futPtr + 0x6d8#64) 32 ∗ ptsToUninit (a.futPtr + 0x6f8#64) 32 ∗
       ptsToUninit (a.futPtr + 0x718#64) 32 ∗ ptsToUninit (a.futPtr + 0x738#64) 8 ∗
       ptsToUninit (a.futPtr + 0x740#64) 16 ∗ ptsToUninit (a.futPtr + 0x750#64) 16 ∗
       ptsToUninit (a.futPtr + 0x760#64) 16 ∗ ptsToUninit (a.futPtr + 0x770#64) 16 ∗
       ptsToUninit (a.futPtr + 0x780#64) 1 ∗ ptsToUninit (a.futPtr + 0x781#64) 1 ∗
       ptsToUninit (a.futPtr + 0x782#64) 6) := by
    rw [split_uninit (a.futPtr + 0x658#64) 32 272 0x130,
      show (a.futPtr + 0x658#64) + 32#64 = a.futPtr + 0x678#64 by bv_omega,
      split_uninit (a.futPtr + 0x678#64) 32 240 272,
      show (a.futPtr + 0x678#64) + 32#64 = a.futPtr + 0x698#64 by bv_omega,
      split_uninit (a.futPtr + 0x698#64) 32 208 240,
      show (a.futPtr + 0x698#64) + 32#64 = a.futPtr + 0x6b8#64 by bv_omega,
      split_uninit (a.futPtr + 0x6b8#64) 32 176 208,
      show (a.futPtr + 0x6b8#64) + 32#64 = a.futPtr + 0x6d8#64 by bv_omega,
      split_uninit (a.futPtr + 0x6d8#64) 32 144 176,
      show (a.futPtr + 0x6d8#64) + 32#64 = a.futPtr + 0x6f8#64 by bv_omega,
      split_uninit (a.futPtr + 0x6f8#64) 32 112 144,
      show (a.futPtr + 0x6f8#64) + 32#64 = a.futPtr + 0x718#64 by bv_omega,
      split_uninit (a.futPtr + 0x718#64) 32 80 112,
      show (a.futPtr + 0x718#64) + 32#64 = a.futPtr + 0x738#64 by bv_omega,
      split_uninit (a.futPtr + 0x738#64) 8 72 80,
      show (a.futPtr + 0x738#64) + 8#64 = a.futPtr + 0x740#64 by bv_omega,
      split_uninit (a.futPtr + 0x740#64) 16 56 72,
      show (a.futPtr + 0x740#64) + 16#64 = a.futPtr + 0x750#64 by bv_omega,
      split_uninit (a.futPtr + 0x750#64) 16 40 56,
      show (a.futPtr + 0x750#64) + 16#64 = a.futPtr + 0x760#64 by bv_omega,
      split_uninit (a.futPtr + 0x760#64) 16 24 40,
      show (a.futPtr + 0x760#64) + 16#64 = a.futPtr + 0x770#64 by bv_omega,
      split_uninit (a.futPtr + 0x770#64) 16 8 24,
      show (a.futPtr + 0x770#64) + 16#64 = a.futPtr + 0x780#64 by bv_omega,
      split_uninit (a.futPtr + 0x780#64) 1 7 8,
      show (a.futPtr + 0x780#64) + 1#64 = a.futPtr + 0x781#64 by bv_omega,
      split_uninit (a.futPtr + 0x781#64) 1 6 7,
      show (a.futPtr + 0x781#64) + 1#64 = a.futPtr + 0x782#64 by bv_omega]
  sep_rw [Entails.of_eq h658_sp]
  refine reaches_materialize_uninit (a.futPtr + 0x782#64) 6
    (by sep_frame; exact Entails.rfl) fun pad6 hl6 => ?_
  rw [regs_eq_of_fields rSa
    { rSa with
      sp := spF,
      x0 := if isSameAccountBool ourIk lName pm.identityKey rName then 1#64 else 0#64,
      x19 := a.futPtr, x21 := a.ctPtr + 0x90#64, x22 := spF + 0x930#64,
      x23 := spF + 0xa90#64, x24 := a.futPtr + 0x398#64,
      x26 := spF + 0x370#64, x28 := a.cxPtr, x29 := spF + 0xc80#64 }
    (hsp := hr_sp) (h0 := hr_0) (h19 := hr_19) (h21 := hr_21) (h22 := hr_22)
    (h23 := hr_23) (h24 := hr_24) (h26 := hr_26) (h28 := hr_28) (h29 := hr_29)]
  sym_steps to 0x188; sym_bind_regs rOut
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
  have hopk_jn :
      (ptsTo (a.futPtr + 0x740#64) .full (leBytes128 (word128OfBytesLE opkBs 0)) ∗
       ptsTo (a.futPtr + 0x750#64) .full (leBytes128 (word128OfBytesLE (opkBs.drop 16) 0)) ∗
       ptsTo (a.futPtr + 0x760#64) .full (leBytes128 (word128OfBytesLE (opkBs.drop 32) 0)) ∗
       ptsTo (a.futPtr + 0x770#64) .full (leBytes128 (word128OfBytesLE (opkBs.drop 48) 0)) ∗
       ptsTo (a.futPtr + 0x780#64) .full [opkBs.getD 64 0#8]) =
      ptsTo (a.futPtr + 0x740#64) .full opkBs := by
    have hs := (split_ptsTo65_qwords4_u8 (a.futPtr + 0x740#64) hlOpk).symm
    dsimp only [ptsToU128, ptsToU8] at hs
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hs
    exact hs
  simp only [trunc8_zext64]
  sep_rw [Entails.of_eq hopk_jn]
  refine reaches_apply_sub
    (sepImp_mp_swap (ptsTo (a.futPtr + 0x718#64) .full kemBs)
      (KemKeyPairOwn m.Block (a.futPtr + 0x718#64) .full kpkPub kpkSec))
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub
    (sepImp_mp_swap (ptsTo (a.futPtr + 0x740#64) .full opkBs)
      (OptKeyPairAt (a.futPtr + 0x740#64) .full ourOpkKp))
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub
    (ws_pack_recipientParams m.Block a.futPtr a.ctPtr ourIk ourIdSk ourSpkKp
      pm.identityKey pm.baseKey kpkPub kpkSec ourOpkKp
      (isSameAccountBool ourIk lName pm.identityKey rName) pad6 hfut_lt hl6)
    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u128 (spF + 0x3e0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x3f0#64)
    (bs := leBytes128 (word128OfBytesLE (opkBs.drop 16) 0) ++
           leBytes128 (word128OfBytesLE (opkBs.drop 32) 0))
    32 (by simp [AtomSep.Pure.leBytes128_length]) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u128 (spF + 0x410#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u8 (spF + 0x420#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x3e0#64) 16 32 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x3e0#64) 48 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x3e0#64) 64 1 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x560#64) (bs := kemBs) 32 hlKem
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x6a0#64)
    (bs := pm.identityKey.publicKey.bytes.toList) 32 pm.identityKey.publicKey.bytes.2
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u128 (spF + 0x7e0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u128 (spF + 0x7f0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x7e0#64) 16 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x930#64) (bs := ourIk.publicKey.bytes.toList)
    32 ourIk.publicKey.bytes.2 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x950#64) (bs := ourIdSk.bytes.toList)
    32 ourIdSk.bytes.2 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x930#64) 32 32 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0xa90#64) (bs := ourSpkKp.publicKey.bytes.toList)
    32 ourSpkKp.publicKey.bytes.2 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0xab0#64) (bs := ourSpkKp.privateKey.bytes.toList)
    32 ourSpkKp.privateKey.bytes.2 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0xa90#64) 32 32 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre ?_ (Reaches.refl onExit _ _)
  refine Entails.trans ?_ (sepExists_intro _ rOut)
  exact pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, simdV10To15Eq_upd hsimd⟩
    (Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_elim_left _ _))

/-! ## 3. Step 6a: `get_identity_key_pair` + `initialize_bob_session` -> `+0x0994` -/

set_option maxHeartbeats 1600000 in
theorem ws_step6a_idkp_and_bob {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps}
    {sops : CliStoresSpqrOps} {abortPre Keep : SepProp}
    {rb0 r5 : MachineRegs} {rem pa5 sa5 : Nat} {idFut : BitVec 64}
    {dqCt dqLoc dqRem dqIdOwn dqFs : Dfrac} {entries : FsPath → Option FsEntry}
    {chIdOwn : DirChanges} {lName rName : List (BitVec 8)} {lDev rDev : BitVec 8}
    {pm : PreKeySignalMessage} {kp : KyberPayload} {innerAddrs : Option (List (BitVec 8))}
    {curr : Option ProtoSessionData}
    {ourIk : IdentityKey} {ourIdSk : PrivateKey} {ourSpkKp : KeyPair}
    {kpkPub kpkSec : List (BitVec 8)} {bobSd0 : ProtoSessionData}
    {post : BitVec 64 → SepProp}
    (hpl : WeakStatePlacement pl)
    (hctx : ctx ⊢ WeakStateDecryptPrekeyCtx pl)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hp : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (ha : MdpFrontArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0)
    (hf_le : 3296 ≤ rb0.sp.toNat)
    (hrem : 1184 + m.mallocStackNeed + m.freeStackNeed + pops.callStack + sops.pollStack ≤ rem)
    (hpa5 : 300000 + pops.callPhys + sops.keyPollPhys ≤ pa5)
    (hsa5 : 64 + pops.callSlots + sops.keyPollSlots ≤ sa5)
    (hkp : pm.kyberPayload = some kp)
    (hv_id : DirValidRead entries [] chIdOwn idKeyPairFileBytes)
    (hid : evalGetIdentityKeyPair entries chIdOwn = some (ourIk, ourIdSk))
    (hdec_ok : Kyber1024DecapsTerminates kpkSec)
    (hbob_pre : pops.bobPre ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey
      kp.ciphertext none)
    (hbob : pops.bobEval ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey
      kpkPub kpkSec kp.ciphertext none
      (isSameAccountBool ourIk lName pm.identityKey rName) ourSpkKp = .ok bobSd0)
    (hsp5 : r5.sp = rb0.sp - 0xce0#64) (hx0 : r5.x0 = idFut)
    (hx1 : r5.x1 = pl.atomAddr getIdentityKeyPairFutVtAtom.id)
    (hx19 : r5.x19 = a.futPtr) (hx21 : r5.x21 = a.futPtr + 0x390#64)
    (hx23 : r5.x23 = a.futPtr + 0x398#64)
    (hx26 : r5.x26 = (rb0.sp - 0xce0#64) + 0x370#64)
    (hx27 : r5.x27 = a.futPtr + 0x4f2#64) (hx28 : r5.x28 = a.cxPtr)
    (hx29 : r5.x29 = rb0.sp - 0x60#64) (hsimd5 : SimdV10To15Eq rb0 r5)
    (hmlkem : pops.allowMlKem)
    (hk : ∀ (localRegFut : BitVec 64) paL saL (rLr : MachineRegs),
      pa5 - (300000 + pops.callPhys + sops.keyPollPhys) ≤ paL →
      sa5 - (64 + pops.callSlots + sops.keyPollSlots) ≤ saL →
      rLr.sp = rb0.sp - 0xce0#64 → rLr.x0 = localRegFut →
      rLr.x1 = pl.atomAddr getLocalRegistrationIdFutVtAtom.id →
      rLr.x19 = a.futPtr → rLr.x21 = a.futPtr + 0x390#64 →
      rLr.x23 = a.futPtr + 0x398#64 →
      rLr.x26 = (rb0.sp - 0xce0#64) + 0x370#64 →
      rLr.x27 = a.futPtr + 0x4f2#64 → rLr.x28 = a.cxPtr →
      rLr.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 rLr →
      let spF := rb0.sp - 0xce0#64
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0994#64)
        (ctx ∗ regsOwn rLr ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
         ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
         SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] curr ∗
         ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗
         ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗
         MdpPpiEnv pl a ∗
         KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗
         ptsToUninit (a.futPtr + 0x3d8#64) 0x20 ∗
         ptsToUninit (a.futPtr + 0x488#64) 0x69 ∗
         ptsToU8 (a.futPtr + 0x4f1#64) .full 0#8 ∗
         ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗
         ptsToUninit (a.futPtr + 0x4f3#64) 5 ∗
         SessionStructureOwn m.Block (a.futPtr + 0x4f8#64) .full bobSd0 ∗
         ptsToU64 (a.futPtr + 0x650#64) .full (a.futPtr + 0x4f8#64) ∗
         ptsToUninit (a.futPtr + 0x658#64) 0xc0 ∗
         KemKeyPairOwn m.Block (a.futPtr + 0x718#64) .full kpkPub kpkSec ∗
         ptsToUninit (a.futPtr + 0x738#64) 0x50 ∗
         ptsToU64 (a.futPtr + 0x788#64) .full localRegFut ∗
         ptsToU64 (a.futPtr + 0x790#64) .full
           (pl.atomAddr getLocalRegistrationIdFutVtAtom.id) ∗
         ptsToUninit (a.futPtr + 0x798#64) 0x40 ∗
         BoxedFuture16SelfOwn m.Block localRegFut a.identityStorePtr 0#8 ∗
         PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
         CliAddressOwn m.Block a.localAddrPtr dqLoc lName lDev ∗
         CliAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev ∗
         DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗
         fdCredit 1 ∗ fsEntries dqFs entries ∗
         ptsToUninit spF 0x90 ∗
         ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗
         ptsToUninit (spF + 0x98#64) 8 ∗
         ptsToU64 (spF + 0xa0#64) .full (a.futPtr + 0x4f2#64) ∗
         ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x390#64) ∗
         ptsToU64 (spF + 0xb0#64) .full a.cxPtr ∗
         ptsToUninit (spF + 0xb8#64) 0x18 ∗
         ptsToU64 (spF + 0xd0#64) .full a.pollSretPtr ∗
         ptsToUninit (spF + 0xd8#64) 0xb98 ∗
         MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap paL saL ∗ Keep) post) :
    let spF := rb0.sp - 0xce0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x075c#64)
      (ctx ∗ regsOwn r5 ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
       ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
       SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] curr ∗
       ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗
       ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗
       MdpPpiEnv pl a ∗
       KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗
       KemKeyPairOwn m.Block (a.futPtr + 0x3d8#64) .full kpkPub kpkSec ∗
       ptsToU64 (a.futPtr + 0x488#64) .full (a.ctPtr + 0x90#64) ∗
       ptsToUninit (a.futPtr + 0x490#64) 0x20 ∗
       OptKeyPairAt (a.futPtr + 0x4b0#64) .full none ∗
       ptsToU8 (a.futPtr + 0x4f1#64) .full 1#8 ∗
       ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗
       ptsToUninit (a.futPtr + 0x4f3#64) 5 ∗
       ptsToU64 (a.futPtr + 0x4f8#64) .full idFut ∗
       ptsToU64 (a.futPtr + 0x500#64) .full (pl.atomAddr getIdentityKeyPairFutVtAtom.id) ∗
       ptsToUninit (a.futPtr + 0x508#64) 0x2d0 ∗
       BoxedFuture16SelfOwn m.Block idFut a.identityStorePtr 0#8 ∗
       PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
       CliAddressOwn m.Block a.localAddrPtr dqLoc lName lDev ∗
       CliAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev ∗
       DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗
       fdCredit 1 ∗ fsEntries dqFs entries ∗
       ptsToUninit spF 0x90 ∗
       ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗
       ptsToUninit (spF + 0x98#64) 8 ∗
       ptsToU64 (spF + 0xa0#64) .full (a.futPtr + 0x4f2#64) ∗
       ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x390#64) ∗
       ptsToU64 (spF + 0xb0#64) .full a.cxPtr ∗
       ptsToUninit (spF + 0xb8#64) 0x18 ∗
       ptsToU64 (spF + 0xd0#64) .full a.pollSretPtr ∗
       ptsToUninit (spF + 0xd8#64) 0xb98 ∗
       MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap pa5 sa5 ∗ Keep) post := by
  dsimp only; set spF := rb0.sp - 0xce0#64
  let selfSess : Bool := isSameAccountBool ourIk lName pm.identityKey rName
  have hrtPl : RuntimePlacement pl := hpl.runtime
  have hven : ∀ id off, pl.veneerAt id off = none := hpl.no_veneers
  have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_lt : spF.toNat + 0xc80 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hx29_spF : rb0.sp - 0x60#64 = spF + 0xc80#64 := by dsimp only [spF]; bv_omega
  have h3e0_al : (spF + 0x3e0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h3e0_72 : (spF + 0x3e0#64).toNat + 72 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have h3e0_344 : (spF + 0x3e0#64).toNat + 344 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hmc16 : mallocPhysCost 16 ≤ 132608 ∧ mallocSlotsCost 16 ≤ 32 := by decide
  have h508_sp : ptsToUninit (a.futPtr + 0x508#64) 0x2d0 =
      (ptsToUninit (a.futPtr + 0x508#64) 0x148 ∗ ptsToUninit (a.futPtr + 0x650#64) 8 ∗
       ptsToUninit (a.futPtr + 0x658#64) 0x130 ∗ ptsToUninit (a.futPtr + 0x788#64) 8 ∗
       ptsToUninit (a.futPtr + 0x790#64) 8 ∗ ptsToUninit (a.futPtr + 0x798#64) 0x40) := by
    rw [split_uninit (a.futPtr + 0x508#64) 0x148 0x188 0x2d0,
      show (a.futPtr + 0x508#64) + 0x148#64 = a.futPtr + 0x650#64 by bv_omega,
      split_uninit (a.futPtr + 0x650#64) 8 0x180 0x188,
      show (a.futPtr + 0x650#64) + 8#64 = a.futPtr + 0x658#64 by bv_omega,
      split_uninit (a.futPtr + 0x658#64) 0x130 0x50 0x180,
      show (a.futPtr + 0x658#64) + 0x130#64 = a.futPtr + 0x788#64 by bv_omega,
      split_uninit (a.futPtr + 0x788#64) 8 0x48 0x50,
      show (a.futPtr + 0x788#64) + 8#64 = a.futPtr + 0x790#64 by bv_omega,
      split_uninit (a.futPtr + 0x790#64) 8 0x40 0x48,
      show (a.futPtr + 0x790#64) + 8#64 = a.futPtr + 0x798#64 by bv_omega]
  have hsp_lo : ptsToUninit spF 0x90 =
      (ptsToUninit spF 0x70 ∗ ptsToUninit (spF + 0x70#64) 8 ∗
       ptsToUninit (spF + 0x78#64) 8 ∗ ptsToUninit (spF + 0x80#64) 8 ∗
       ptsToUninit (spF + 0x88#64) 8) := by
    rw [split_uninit spF 0x70 0x20 0x90,
      split_uninit (spF + 0x70#64) 8 0x18 0x20,
      show (spF + 0x70#64) + 8#64 = spF + 0x78#64 by bv_omega,
      split_uninit (spF + 0x78#64) 8 0x10 0x18,
      show (spF + 0x78#64) + 8#64 = spF + 0x80#64 by bv_omega,
      split_uninit (spF + 0x80#64) 8 8 0x10,
      show (spF + 0x80#64) + 8#64 = spF + 0x88#64 by bv_omega]
  have hb8_sp : ptsToUninit (spF + 0xb8#64) 0x18 =
      (ptsToUninit (spF + 0xb8#64) 8 ∗ ptsToUninit (spF + 0xc0#64) 16) := by
    rw [split_uninit (spF + 0xb8#64) 8 16 0x18,
      show (spF + 0xb8#64) + 8#64 = spF + 0xc0#64 by bv_omega]
  have hd8_sp : ptsToUninit (spF + 0xd8#64) 0xb98 =
      (ptsToUninit (spF + 0xd8#64) 0x2f0 ∗ ptsToUninit (spF + 0x3c8#64) 7 ∗
       ptsToUninit (spF + 0x3cf#64) 0x11 ∗ ptsToUninit (spF + 0x3e0#64) 72 ∗
       ptsToUninit (spF + 0x428#64) 0x110 ∗ ptsToUninit (spF + 0x538#64) 0x28 ∗
       ptsToUninit (spF + 0x560#64) 32 ∗ ptsToUninit (spF + 0x580#64) 0x120 ∗
       ptsToUninit (spF + 0x6a0#64) 32 ∗ ptsToUninit (spF + 0x6c0#64) 0x120 ∗
       ptsToUninit (spF + 0x7e0#64) 32 ∗ ptsToUninit (spF + 0x800#64) 0x130 ∗
       ptsToUninit (spF + 0x930#64) 64 ∗ ptsToUninit (spF + 0x970#64) 0x120 ∗
       ptsToUninit (spF + 0xa90#64) 64 ∗ ptsToUninit (spF + 0xad0#64) 224 ∗
       ptsToUninit (spF + 0xbb0#64) 0x40 ∗ ptsToUninit (spF + 0xbf0#64) 8 ∗
       ptsToUninit (spF + 0xbf8#64) 1 ∗ ptsToUninit (spF + 0xbf9#64) 0x77) := by
    rw [split_uninit (spF + 0xd8#64) 0x2f0 0x8a8 0xb98,
      show (spF + 0xd8#64) + 0x2f0#64 = spF + 0x3c8#64 by bv_omega,
      split_uninit (spF + 0x3c8#64) 7 0x8a1 0x8a8,
      show (spF + 0x3c8#64) + 7#64 = spF + 0x3cf#64 by bv_omega,
      split_uninit (spF + 0x3cf#64) 0x11 0x890 0x8a1,
      show (spF + 0x3cf#64) + 0x11#64 = spF + 0x3e0#64 by bv_omega,
      split_uninit (spF + 0x3e0#64) 72 0x848 0x890,
      show (spF + 0x3e0#64) + 72#64 = spF + 0x428#64 by bv_omega,
      split_uninit (spF + 0x428#64) 0x110 0x738 0x848,
      show (spF + 0x428#64) + 0x110#64 = spF + 0x538#64 by bv_omega,
      split_uninit (spF + 0x538#64) 0x28 0x710 0x738,
      show (spF + 0x538#64) + 0x28#64 = spF + 0x560#64 by bv_omega,
      split_uninit (spF + 0x560#64) 32 0x6f0 0x710,
      show (spF + 0x560#64) + 32#64 = spF + 0x580#64 by bv_omega,
      split_uninit (spF + 0x580#64) 0x120 0x5d0 0x6f0,
      show (spF + 0x580#64) + 0x120#64 = spF + 0x6a0#64 by bv_omega,
      split_uninit (spF + 0x6a0#64) 32 0x5b0 0x5d0,
      show (spF + 0x6a0#64) + 32#64 = spF + 0x6c0#64 by bv_omega,
      split_uninit (spF + 0x6c0#64) 0x120 0x490 0x5b0,
      show (spF + 0x6c0#64) + 0x120#64 = spF + 0x7e0#64 by bv_omega,
      split_uninit (spF + 0x7e0#64) 32 0x470 0x490,
      show (spF + 0x7e0#64) + 32#64 = spF + 0x800#64 by bv_omega,
      split_uninit (spF + 0x800#64) 0x130 0x340 0x470,
      show (spF + 0x800#64) + 0x130#64 = spF + 0x930#64 by bv_omega,
      split_uninit (spF + 0x930#64) 64 0x300 0x340,
      show (spF + 0x930#64) + 64#64 = spF + 0x970#64 by bv_omega,
      split_uninit (spF + 0x970#64) 0x120 0x1e0 0x300,
      show (spF + 0x970#64) + 0x120#64 = spF + 0xa90#64 by bv_omega,
      split_uninit (spF + 0xa90#64) 64 0x1a0 0x1e0,
      show (spF + 0xa90#64) + 64#64 = spF + 0xad0#64 by bv_omega,
      split_uninit (spF + 0xad0#64) 224 0xc0 0x1a0,
      show (spF + 0xad0#64) + 224#64 = spF + 0xbb0#64 by bv_omega,
      split_uninit (spF + 0xbb0#64) 0x40 0x80 0xc0,
      show (spF + 0xbb0#64) + 0x40#64 = spF + 0xbf0#64 by bv_omega,
      split_uninit (spF + 0xbf0#64) 8 0x78 0x80,
      show (spF + 0xbf0#64) + 8#64 = spF + 0xbf8#64 by bv_omega,
      split_uninit (spF + 0xbf8#64) 1 0x77 0x78,
      show (spF + 0xbf8#64) + 1#64 = spF + 0xbf9#64 by bv_omega]
  sep_rw [Entails.of_eq h508_sp]; sep_rw [Entails.of_eq hsp_lo]
  sep_rw [Entails.of_eq hb8_sp]; sep_rw [Entails.of_eq hd8_sp]
  refine reaches_with_fut_vt hs.vt_get_id_kp (hk := ?_); dsimp only
  refine reaches_with_wsMdp wsMdpWin_075c 0x75c 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode0 _ => ?_
  have _ := hcode0
  rw [regs_eq_of_fields r5
    { r5 with
      sp := spF, x0 := idFut, x1 := pl.atomAddr getIdentityKeyPairFutVtAtom.id,
      x19 := a.futPtr, x21 := a.futPtr + 0x390#64, x23 := a.futPtr + 0x398#64,
      x26 := spF + 0x370#64, x27 := a.futPtr + 0x4f2#64, x28 := a.cxPtr,
      x29 := spF + 0xc80#64 }
    (hsp := hsp5) (h0 := hx0) (h1 := hx1) (h19 := hx19) (h21 := hx21)
    (h23 := hx23) (h26 := hx26) (h27 := hx27) (h28 := hx28)
    (h29 := hx29.trans hx29_spF)]
  sym_steps to 0x0c; sym_step; sym_bind_regs rPollI
  have hsimdPI : SimdV10To15Eq rb0 rPollI := simdV10To15Eq_upd hsimd5
  refine reaches_blr_call (rb := rPollI) (cap := rem)
    (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
      wsMdpWin_075c.id 0x75c).atomAddr wsMdpWin_075c.id + 0x10#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (hs.poll_get_id_kp_ok (spF + 0x3e0#64) idFut a.identityStorePtr
        dqIdOwn dqFs entries chIdOwn pa5 sa5))
    hspF_al rfl (by dsimp [getIdentityKeyPairPollSpec]; omega)
    (by rw [show rPollI.sp = spF from rfl]
        dsimp only [getIdentityKeyPairPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h3e0_al, h3e0_72, hv_id, by omega, by omega⟩,
          emp_sepConj]
        sep_frame; try exact Entails.rfl) fun rI2 hcsI2 => ?_
  rw [show rPollI.sp = spF from rfl]
  dsimp only [getIdentityKeyPairPollSpec]; sym_open_inv as ⟨paI, saI, hpaI, hsaI⟩
  have hsimdI2 : SimdV10To15Eq rb0 rI2 := simdV10To15Eq_step hsimdPI hcsI2
  refine reaches_bupd_sub (boxedFut16Self_to_raw m.Block idFut a.identityStorePtr 1#8)
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨hfut_ne, _, _⟩
  rw [regs_eq_of_fields rI2
    { rI2 with
      sp := spF, x19 := a.futPtr, x21 := a.futPtr + 0x390#64,
      x23 := a.futPtr + 0x398#64, x26 := spF + 0x370#64,
      x27 := a.futPtr + 0x4f2#64, x28 := a.cxPtr, x29 := spF + 0xc80#64 }
    (hsp := hcsI2.sp_eq) (h19 := hcsI2.x19_eq) (h21 := hcsI2.x21_eq)
    (h23 := hcsI2.x23_eq) (h26 := hcsI2.x26_eq) (h27 := hcsI2.x27_eq)
    (h28 := hcsI2.x28_eq) (h29 := hcsI2.x29_eq)]
  rw [hid]
  dsimp only [PollReadyIdentityKeyPairResultOwn]
  sym_open_inv as ⟨pad7K, _, hl7K⟩
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, skHead7, wMid0, wMid1, wMid2, wMid3, wMid4,
    wMid5, w55, a63, hsp_id, hfold_ik, hfold_sk⟩ :=
    split_id_kp_sret_1 (spF + 0x3e0#64) (a.futPtr + 0x798#64) ourIk ourIdSk
  refine reaches_apply_sub hsp_id (by sep_frame; exact Entails.rfl) ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps; sym_bind_regs rToA28
  exit_ws2b_to ctx 0x0a28#64
  refine reaches_forget_u64 (spF + 0x90#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xa0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xa8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0xa0#64) 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_materialize_uninit (spF + 0x3c8#64) 7 (by sep_frame; exact Entails.rfl)
    fun u7 hu7 => ?_
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, rfl⟩ := obtain_bytes7 hu7
  refine reaches_with_fut_vt hs.vt_get_id_kp (hk := ?_); dsimp only
  refine reaches_with_wsMdp wsMdpWin_0a28 0xa28 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode2 hven2 => ?_
  have _ := hcode2
  have hv74 := hven2 wsMdpWin_0a28.id 0x74; have _ := hv74
  sym_steps to 0x58; sym_bind_regs rPreD
  have hsimdPD : SimdV10To15Eq rb0 rPreD :=
    simdV10To15Eq_upd (simdV10To15Eq_upd hsimdI2)
  refine reaches_step_sub ctx wsMdpWin_0a28 0xa28 rPreD spF rem
    (pcEnd := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
      wsMdpWin_0a28.id 0xa28).atomAddr wsMdpWin_0a28.id + 0x64#64)
    (by sep_frame; exact Entails.rfl)
    (fun [_] => by
      sym_branch hdz
      · sym_pack_post
      · sym_steps to 0x60; sym_step; sym_bind_regs rCD
        refine reaches_blr_call (rb := rCD) (cap := rem)
          (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
            wsMdpWin_0a28.id 0xa28).atomAddr wsMdpWin_0a28.id + 0x64#64)
          (AbiCallOk.mono_ctx (sepConj_elim_right _ _) hs.fut_drop_noop_ok)
          hspF_al rfl (by dsimp [noopRetSpec]; omega)
          (by rw [show rCD.sp = spF from rfl]; dsimp only [noopRetSpec]
              sep_frame; exact Entails.rfl) fun rD1 _ => ?_
        rw [show rCD.sp = spF from rfl]; dsimp only [noopRetSpec]; sym_pack_post)
    fun rD hcsD => ?_
  have hsimdD : SimdV10To15Eq rb0 rD := simdV10To15Eq_step hsimdPD hcsD
  rw [regs_eq_of_fields rD
    { rD with
      sp := spF, x19 := a.futPtr, x21 := idFut, x22 := 0#64, x23 := wMid1,
      x24 := wMid2, x25 := pl.atomAddr getIdentityKeyPairFutVtAtom.id,
      x26 := spF + 0x370#64, x27 := wMid5, x28 := a.cxPtr, x29 := spF + 0xc80#64 }
    (hsp := hcsD.sp_eq) (h19 := hcsD.x19_eq) (h21 := hcsD.x21_eq)
    (h22 := hcsD.x22_eq) (h23 := hcsD.x23_eq) (h24 := hcsD.x24_eq)
    (h25 := hcsD.x25_eq) (h26 := hcsD.x26_eq) (h27 := hcsD.x27_eq)
    (h28 := hcsD.x28_eq) (h29 := hcsD.x29_eq)]
  have hfree_rem : m.freeStackNeed ≤ rem := by omega
  sym_steps
  sym_call (liftWsMdpSymOk wsMdpWin_0a28 0xa28
    (ptsTo_drop_future_dealloc m idFut 16 paI saI hrtPl hrt hm))
  sym_bind_regs rF; have hcsF := ‹CalleeSavedPreserved _ _›
  have hsimdF : SimdV10To15Eq rb0 rF :=
    simdV10To15Eq_upd (simdV10To15Eq_step hsimdD hcsF)
  sym_steps; sym_bind_regs rTo1064
  exit_ws2b_to ctx 0x1064#64
  simp only [readSlice_7_0_4, writeSlice_7_0,
    writeSlice_7_3, leBytes32_word32_4, trunc8_zext64]
  refine reaches_forget_ptsTo_len (spF + 0x3e0#64)
    (bs := [0#8, a0, a1, a2, a3, a4, a5, a6]) 8 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x3e8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x3f0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x3f8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x400#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x408#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x410#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x418#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u8 (spF + 0x420#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x421#64) (bs := pad7K) 7 hl7K
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x3e0#64) 8 8 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x3e0#64) 16 8 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x3e0#64) 24 8 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x3e0#64) 32 8 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x3e0#64) 40 8 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x3e0#64) 48 8 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x3e0#64) 56 8 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x3e0#64) 64 1 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x4f8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x500#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (pksm_lens_bob m.Block a.ctPtr dqCt pm kp innerAddrs hkp)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (reloc_kemKeyPair m.Block kpkPub kpkSec
      (a.futPtr + 0x3d8#64) (a.futPtr + 0x718#64) (by bv_omega))
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨kemBs, hlKem⟩
  refine reaches_apply_sub (reloc_optKeyPair none
      (a.futPtr + 0x4b0#64) (a.futPtr + 0x740#64) (by bv_omega))
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨opkBs, hlOpk⟩
  refine reaches_with_wsMdp wsMdpWin_1064 0x1064 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode3 hven3 => ?_
  have _ := hcode3
  have hv188 := hven3 wsMdpWin_1064.id 0x188
  have hv1c0 := hven3 wsMdpWin_1064.id 0x1c0
  have hv1ec := hven3 wsMdpWin_1064.id 0x1ec
  have _ := hv188; have _ := hv1c0; have _ := hv1ec
  let plS3 := shiftAtomPl pl messageDecryptPrekeyClosureAtom.id wsMdpWin_1064.id 0x1064
  have hdup3 : CodeAtomLoaded wsMdpWin_1064 plS3 ∗ ctx ⊢
      (CodeAtomLoaded wsMdpWin_1064 plS3 ∗ ctx) ∗
      (CodeAtomLoaded wsMdpWin_1064 plS3 ∗ ctx) := Entails.of_eq (pers_dup _)
  refine reaches_apply_sub hdup3 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bind_framed
    (by dsimp only [MdpPpiEnv, ptsToU64, ptsToU8, spF]; sep_frame; exact Entails.rfl)
    (ws_stage_bob_pre_1064 ctx m a hp rb0 rTo1064 spF rem dqCt dqLoc dqRem
      lName rName lDev rDev pm ourIk ourIdSk ourSpkKp kemBs opkBs hlKem hlOpk
      a0 a1 a2 a3 a4 a5 a6 a63 skHead7 wMid0 wMid1 wMid2 wMid3 wMid4 wMid5 w55
      hfold_ik hfold_sk hven ha hsp_lt hspF_al (by omega)
      rfl rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimdF))
    fun pc1 => ?_
  sym_open_inv as ⟨rSa, hpc1, hSa_sp, hSa_0, hSa_19, hSa_21, hSa_22, hSa_23,
    hSa_24, hSa_26, hSa_28, hSa_29, hsimdSa⟩
  rw [hpc1]
  refine reaches_apply_sub hdup3 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (ws_stage_bob_post_1164 ctx m a rb0 rSa spF lName rName pm ourIk ourIdSk
      ourSpkKp none kpkPub kpkSec kemBs opkBs hlKem hlOpk ha hsp_lt hspF_al
      hSa_sp hSa_0 hSa_19 hSa_21 hSa_22 hSa_23 hSa_24 hSa_26 hSa_28 hSa_29 hsimdSa)
    fun pc2 => ?_
  sym_open_inv as ⟨rBobIn, hpc2, hB_sp, hB_0, hB_1, hB_8, hB_19, hB_26,
    hB_28, hB_29, hsimdBIn⟩
  rw [hpc2]
  refine reaches_merge_uninit (spF + 0x3e0#64) 65 7 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x3e0#64) 72 0x110 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0xa90#64) 64 224 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  rw [regs_eq_of_fields rBobIn
    { rBobIn with
      sp := spF, x0 := a.futPtr + 0x658#64, x1 := a.futPtr + 0x398#64,
      x8 := spF + 0x3e0#64, x19 := a.futPtr, x26 := spF + 0x370#64,
      x28 := a.cxPtr, x29 := spF + 0xc80#64 }
    (hsp := hB_sp) (h0 := hB_0) (h1 := hB_1) (h8 := hB_8) (h19 := hB_19)
    (h26 := hB_26) (h28 := hB_28) (h29 := hB_29)]
  have hst_bob : pops.callStack ≤ rem := by omega
  have hpa_bob : pops.callPhys ≤ paI := by omega
  have hsa_bob : pops.callSlots ≤ saI := by omega
  have hterm : (pops.bobPreDecapsOk ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey
      kp.ciphertext none = true → Kyber1024DecapsTerminates kpkSec) := fun _ => hdec_ok
  sym_call (liftWsMdpSymOk wsMdpWin_1064 0x1064
    (hp.initialize_bob_session_ok hmlkem (spF + 0x3e0#64) (a.futPtr + 0x658#64)
      (a.ctPtr + 0x90#64) (a.futPtr + 0x398#64) .full dqCt .full
      ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kpkPub kpkSec
      kp.ciphertext none selfSess ourSpkKp paI saI))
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
  refine reaches_forget_recipientParams_keep_kem m.Block (a.futPtr + 0x658#64)
    (a.ctPtr + 0x90#64) ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey
    kpkPub kpkSec none selfSess (by sep_frame; exact Entails.rfl) ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hbob]; dsimp only [SessionStructureResultOwn]
  refine reaches_apply_sub
    (relocHead_sessionStructure m.Block bobSd0 (spF + 0x3e0#64)
      (a.futPtr + 0x4f8#64) (by bv_omega))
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
  have hs_sp := h336_sp (spF + 0x3e8#64)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hs_sp
  sep_rw [Entails.of_eq hs_sp]
  have h508_sp2 : ptsToUninit (a.futPtr + 0x508#64) 0x148 =
      (ptsToUninit (a.futPtr + 0x508#64) 8 ∗ ptsToUninit (a.futPtr + 0x510#64) 8 ∗
       ptsToUninit (a.futPtr + 0x518#64) 8 ∗ ptsToUninit (a.futPtr + 0x520#64) 8 ∗
       ptsToUninit (a.futPtr + 0x528#64) 8 ∗ ptsToUninit (a.futPtr + 0x530#64) 288) := by
    rw [split_uninit (a.futPtr + 0x508#64) 8 320 0x148,
      show (a.futPtr + 0x508#64) + 8#64 = a.futPtr + 0x510#64 by bv_omega,
      split_uninit (a.futPtr + 0x510#64) 8 312 320,
      show (a.futPtr + 0x510#64) + 8#64 = a.futPtr + 0x518#64 by bv_omega,
      split_uninit (a.futPtr + 0x518#64) 8 304 312,
      show (a.futPtr + 0x518#64) + 8#64 = a.futPtr + 0x520#64 by bv_omega,
      split_uninit (a.futPtr + 0x520#64) 8 296 304,
      show (a.futPtr + 0x520#64) + 8#64 = a.futPtr + 0x528#64 by bv_omega,
      split_uninit (a.futPtr + 0x528#64) 8 288 296,
      show (a.futPtr + 0x528#64) + 8#64 = a.futPtr + 0x530#64 by bv_omega]
  sep_rw [Entails.of_eq h508_sp2]
  have h288_val : (BitVec.zeroExtend 64 (BitVec.truncate 32 288#64)).toNat = 288 := rfl
  have hmc_len : (bs336.drop 48).length =
      (BitVec.zeroExtend 64 (BitVec.truncate 32 288#64)).toNat := by simp [hl336]
  have hmc_a90 : (spF + 0xa90#64).toNat +
      (BitVec.zeroExtend 64 (BitVec.truncate 32 288#64)).toNat ≤ 2 ^ 64 := by
    rw [h288_val]; dsimp only [spF]; bv_omega
  have hmc_418 : (spF + 0x418#64).toNat +
      (BitVec.zeroExtend 64 (BitVec.truncate 32 288#64)).toNat ≤ 2 ^ 64 := by
    rw [h288_val]; dsimp only [spF]; bv_omega
  have hmc_530 : (a.futPtr + 0x530#64).toNat +
      (BitVec.zeroExtend 64 (BitVec.truncate 32 288#64)).toNat ≤ 2 ^ 64 := by
    rw [h288_val]; bv_omega
  sym_steps; sym_branch hbr1
  · exact False.elim (hw0_ne.1 (by
      have h : w0 + 1#64 = 0#64 := by simpa using hbr1
      dsimp only [LibsignalBinary.Proofs.Protocol.DefsLayout.vecNoneNicheWord]
      bv_omega))
  · sym_steps
    sym_call (liftWsMdpSymOk wsMdpWin_1064 0x1064
      (bug33_memcpy_uninit_ok .full (bs336.drop 48) hrtPl hrt))
    sym_bind_regs rM1
    have hsimdM1 : SimdV10To15Eq rb0 rM1 :=
      simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd hsimdBob)
        ‹CalleeSavedPreserved _ _›)
    sym_steps
    sym_call (liftWsMdpSymOk wsMdpWin_1064 0x1064
      (bug33_memcpy_uninit_ok .full (bs336.drop 48) hrtPl hrt))
    sym_bind_regs rM2
    have hsimdM2 : SimdV10To15Eq rb0 rM2 :=
      simdV10To15Eq_upd (simdV10To15Eq_step hsimdM1 ‹CalleeSavedPreserved _ _›)
    have hd_jn := (h336_sp (a.futPtr + 0x500#64)).symm
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hd_jn
    sep_rw [Entails.of_eq hd_jn]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_apply_sub
      (sepImp_mp_swap (ptsToU64 (a.futPtr + 0x4f8#64) .full w0 ∗
        ptsTo (a.futPtr + 0x500#64) .full bs336)
        (SessionStructureOwn m.Block (a.futPtr + 0x4f8#64) .full bobSd0))
      (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    refine reaches_pers_extract (ctx := ctx) (vt_slot_get_local_reg_of_vt hvt)
      (hk := ?_)
    (conv => arg 3; dsimp only [MdpPpiEnv])
    sym_steps to 0x204; sym_step; sym_bind_regs rCallLr
    have hsimdCL : SimdV10To15Eq rb0 rCallLr := simdV10To15Eq_upd hsimdM2
    refine reaches_blr_call (rb := rCallLr) (cap := rem)
      (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
        wsMdpWin_1064.id 0x1064).atomAddr wsMdpWin_1064.id + 0x208#64)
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
        x19 := a.futPtr, x26 := spF + 0x370#64, x28 := a.cxPtr,
        x29 := spF + 0xc80#64 }
      (hsp := hcsLr1.sp_eq) (h1 := hvt_lr) (h19 := hcsLr1.x19_eq)
      (h26 := hcsLr1.x26_eq) (h28 := hcsLr1.x28_eq) (h29 := hcsLr1.x29_eq)]
    sym_steps; sym_bind_regs rOut
    exit_ws2b_to ctx 0x0994#64
    sep_rw [Entails.of_eq (ptsToU64_pair_eq (spF + 0xa0#64)
      (a.futPtr + 0x4f2#64) (a.futPtr + 0x390#64)).symm]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sep_rw [Entails.of_eq hs_sp.symm]
    refine reaches_forget_u64 (spF + 0x3e0#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (spF + 0x3e8#64) (bs := bs336) 336 hl336
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x3e0#64) 8 336 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (spF + 0xa90#64) (bs := bs336.drop 48) 288
      (by simp [hl336]) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0x488#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x488#64) 8 0x20 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x488#64) 0x28 65 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 0x70 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 0x78 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 0x80 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 0x88 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xb8#64) 8 16 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xd8#64) 0x2f0 7 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xd8#64) 0x2f7 0x11 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xd8#64) 0x308 344 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xd8#64) 0x460 0x28 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xd8#64) 0x488 32 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xd8#64) 0x4a8 0x120 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xd8#64) 0x5c8 32 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xd8#64) 0x5e8 0x120 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xd8#64) 0x708 32 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xd8#64) 0x728 0x130 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xd8#64) 0x858 64 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xd8#64) 0x898 0x120 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xd8#64) 0x9b8 288 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xd8#64) 0xad8 0x40 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xd8#64) 0xb18 9 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xd8#64) 0xb21 0x77 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    exact Reaches.mono_pre
      (by dsimp only [MdpPpiEnv, ptsToU64, spF]; simp only [Nat.reduceAdd]; sep_cancel)
      (hk rLr1.x0 (paB - mallocPhysCost 16) (saB - mallocSlotsCost 16) rOut
        (by omega) (by omega) rfl rfl rfl rfl (by simp [rOut]) rfl rfl
        (by simp [rOut]) rfl (by dsimp only [rOut]; exact hx29_spF.symm)
        (simdV10To15Eq_upd hsimdLr1))

/-! ## 4. Step 6b: Poll `local_reg_id` + `promote_state` -> `+0x15a8` -/

set_option maxHeartbeats 600000 in
theorem ws_step6b_local_reg_promote {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps}
    {sops : CliStoresSpqrOps} {abortPre Keep : SepProp}
    {rb0 rLr : MachineRegs} {rem paL saL : Nat} {localRegFut : BitVec 64}
    {dqCt dqIdOwn dqFs : Dfrac} {entries : FsPath → Option FsEntry}
    {chIdOwn : DirChanges} {localRegId : BitVec 32}
    {pm : PreKeySignalMessage} {kp : KyberPayload} {innerAddrs : Option (List (BitVec 8))}
    {curr : Option ProtoSessionData}
    {ourSpkKp : KeyPair} {kpkPub kpkSec : List (BitVec 8)}
    {bobSd0 : ProtoSessionData} {post : BitVec 64 → SepProp}
    (hpl : WeakStatePlacement pl)
    (hctx : ctx ⊢ WeakStateDecryptPrekeyCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hp : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (ha : MdpFrontArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0)
    (hf_le : 3296 ≤ rb0.sp.toNat)
    (hrem : 64 + m.freeStackNeed + pops.callStack + sops.pollStack ≤ rem)
    (hpaL : pops.callPhys + sops.pollPhys ≤ paL)
    (hsaL : pops.callSlots + sops.pollSlots ≤ saL)
    (hacb : pops.archiveCurrBounded curr)
    (hkp : pm.kyberPayload = some kp) (hopk_none : pm.preKeyId = none)
    (hv_reg : DirValidRead entries [] chIdOwn regIdFileBytes)
    (hlr : evalGetLocalRegId entries chIdOwn = some localRegId)
    (hspL : rLr.sp = rb0.sp - 0xce0#64) (hx0 : rLr.x0 = localRegFut)
    (hx1 : rLr.x1 = pl.atomAddr getLocalRegistrationIdFutVtAtom.id)
    (hx19 : rLr.x19 = a.futPtr) (hx21 : rLr.x21 = a.futPtr + 0x390#64)
    (hx23 : rLr.x23 = a.futPtr + 0x398#64)
    (hx26 : rLr.x26 = (rb0.sp - 0xce0#64) + 0x370#64)
    (hx27 : rLr.x27 = a.futPtr + 0x4f2#64) (hx28 : rLr.x28 = a.cxPtr)
    (hx29 : rLr.x29 = rb0.sp - 0x60#64) (hsimdL : SimdV10To15Eq rb0 rLr)
    (hk : ∀ paP saP (rB : MachineRegs),
      let bobSd : ProtoSessionData :=
        { bobSd0 with
          remoteRegistrationId := pm.registrationId,
          localRegistrationId := localRegId }
      paL - (pops.callPhys + sops.pollPhys) ≤ paP →
      saL - (pops.callSlots + sops.pollSlots) ≤ saP →
      rB.sp = rb0.sp - 0xce0#64 → rB.x10 = resultOkNeg2Word →
      rB.x19 = a.futPtr → rB.x21 = 0#64 → rB.x23 = 0#64 →
      rB.x24 = kp.preKeyId.zeroExtend 64 → rB.x25 = 0#64 →
      rB.x26 = (rb0.sp - 0xce0#64) + 0x370#64 →
      rB.x28 = a.cxPtr → rB.x29 = rb0.sp - 0x60#64 →
      SimdV10To15Eq rb0 rB →
      let spF := rb0.sp - 0xce0#64
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x15a8#64)
        (ctx ∗ regsOwn rB ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
         ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
         SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full
           (pops.promotePrev [] curr) (some bobSd) ∗
         ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗
         ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗
         MdpPpiEnv pl a ∗
         KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗
         ptsToUninit (a.futPtr + 0x3d8#64) 0x20 ∗
         ptsToUninit (a.futPtr + 0x488#64) 0x69 ∗
         ptsToU8 (a.futPtr + 0x4f1#64) .full 0#8 ∗
         ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗
         ptsToUninit (a.futPtr + 0x4f3#64) 0x2e5 ∗
         PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
         DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗
         fdCredit 1 ∗ fsEntries dqFs entries ∗
         ptsToUninit spF 0x90 ∗
         ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗
         ptsToUninit (spF + 0x98#64) 8 ∗
         ptsToU64 (spF + 0xa0#64) .full (a.futPtr + 0x4f2#64) ∗
         ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x390#64) ∗
         ptsToU64 (spF + 0xb0#64) .full a.cxPtr ∗
         ptsToU64 (spF + 0xb8#64) .full (pm.signedPreKeyId.zeroExtend 64) ∗
         ptsToU64 (spF + 0xc0#64) .full 1#64 ∗
         ptsToUninit (spF + 0xc8#64) 8 ∗
         ptsToU64 (spF + 0xd0#64) .full a.pollSretPtr ∗
         ptsToUninit (spF + 0xd8#64) 0xb98 ∗
         MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap paP saP ∗ Keep) post) :
    let spF := rb0.sp - 0xce0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0994#64)
      (ctx ∗ regsOwn rLr ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
       ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
       SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] curr ∗
       ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗
       ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗
       MdpPpiEnv pl a ∗
       KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗
       ptsToUninit (a.futPtr + 0x3d8#64) 0x20 ∗
       ptsToUninit (a.futPtr + 0x488#64) 0x69 ∗
       ptsToU8 (a.futPtr + 0x4f1#64) .full 0#8 ∗
       ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗
       ptsToUninit (a.futPtr + 0x4f3#64) 5 ∗
       SessionStructureOwn m.Block (a.futPtr + 0x4f8#64) .full bobSd0 ∗
       ptsToU64 (a.futPtr + 0x650#64) .full (a.futPtr + 0x4f8#64) ∗
       ptsToUninit (a.futPtr + 0x658#64) 0xc0 ∗
       KemKeyPairOwn m.Block (a.futPtr + 0x718#64) .full kpkPub kpkSec ∗
       ptsToUninit (a.futPtr + 0x738#64) 0x50 ∗
       ptsToU64 (a.futPtr + 0x788#64) .full localRegFut ∗
       ptsToU64 (a.futPtr + 0x790#64) .full
         (pl.atomAddr getLocalRegistrationIdFutVtAtom.id) ∗
       ptsToUninit (a.futPtr + 0x798#64) 0x40 ∗
       BoxedFuture16SelfOwn m.Block localRegFut a.identityStorePtr 0#8 ∗
       PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
       DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗
       fdCredit 1 ∗ fsEntries dqFs entries ∗
       ptsToUninit spF 0x90 ∗
       ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗
       ptsToUninit (spF + 0x98#64) 8 ∗
       ptsToU64 (spF + 0xa0#64) .full (a.futPtr + 0x4f2#64) ∗
       ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x390#64) ∗
       ptsToU64 (spF + 0xb0#64) .full a.cxPtr ∗
       ptsToUninit (spF + 0xb8#64) 0x18 ∗
       ptsToU64 (spF + 0xd0#64) .full a.pollSretPtr ∗
       ptsToUninit (spF + 0xd8#64) 0xb98 ∗
       MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap paL saL ∗ Keep) post := by
  dsimp only; set spF := rb0.sp - 0xce0#64
  let bobSd : ProtoSessionData :=
    { bobSd0 with
      remoteRegistrationId := pm.registrationId,
      localRegistrationId := localRegId }
  have hrtPl : RuntimePlacement pl := hpl.runtime
  have hven : ∀ id off, pl.veneerAt id off = none := hpl.no_veneers
  have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_lt : spF.toNat + 0xc70 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h3e0_al : (spF + 0x3e0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h3e0_48 : (spF + 0x3e0#64).toNat + 48 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have h3e0_344 : (spF + 0x3e0#64).toNat + 344 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hsp_lo : ptsToUninit spF 0x90 =
      (ptsToUninit spF 0x80 ∗ ptsToUninit (spF + 0x80#64) 8 ∗
       ptsToUninit (spF + 0x88#64) 8) := by
    rw [split_uninit spF 0x80 0x10 0x90,
      split_uninit (spF + 0x80#64) 8 8 0x10,
      show (spF + 0x80#64) + 8#64 = spF + 0x88#64 by bv_omega]
  have hb8_sp : ptsToUninit (spF + 0xb8#64) 0x18 =
      (ptsToUninit (spF + 0xb8#64) 16 ∗ ptsToUninit (spF + 0xc8#64) 8) := by
    rw [split_uninit (spF + 0xb8#64) 16 8 0x18,
      show (spF + 0xb8#64) + 16#64 = spF + 0xc8#64 by bv_omega]
  have hd8_sp : ptsToUninit (spF + 0xd8#64) 0xb98 =
      (ptsToUninit (spF + 0xd8#64) 0x308 ∗ ptsToUninit (spF + 0x3e0#64) 48 ∗
       ptsToUninit (spF + 0x410#64) 296 ∗ ptsToUninit (spF + 0x538#64) 0x738) := by
    rw [split_uninit (spF + 0xd8#64) 0x308 0x890 0xb98,
      show (spF + 0xd8#64) + 0x308#64 = spF + 0x3e0#64 by bv_omega,
      split_uninit (spF + 0x3e0#64) 48 0x860 0x890,
      show (spF + 0x3e0#64) + 48#64 = spF + 0x410#64 by bv_omega,
      split_uninit (spF + 0x410#64) 296 0x738 0x860,
      show (spF + 0x410#64) + 296#64 = spF + 0x538#64 by bv_omega]
  sep_rw [Entails.of_eq hsp_lo]; sep_rw [Entails.of_eq hb8_sp]; sep_rw [Entails.of_eq hd8_sp]
  refine reaches_with_fut_vt hs.vt_get_local_reg (hk := ?_); dsimp only
  refine reaches_with_wsMdp wsMdpWin_0994 0x994 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode0 _ => ?_
  have _ := hcode0
  rw [regs_eq_of_fields rLr
    { rLr with
      sp := spF, x0 := localRegFut,
      x1 := pl.atomAddr getLocalRegistrationIdFutVtAtom.id,
      x19 := a.futPtr, x21 := a.futPtr + 0x390#64, x23 := a.futPtr + 0x398#64,
      x26 := spF + 0x370#64, x27 := a.futPtr + 0x4f2#64, x28 := a.cxPtr,
      x29 := rb0.sp - 0x60#64 }
    (hsp := hspL) (h0 := hx0) (h1 := hx1) (h19 := hx19) (h21 := hx21)
    (h23 := hx23) (h26 := hx26) (h27 := hx27) (h28 := hx28) (h29 := hx29)]
  sym_steps to 0x0c; sym_step; sym_bind_regs rPollL
  have hsimdPL : SimdV10To15Eq rb0 rPollL := simdV10To15Eq_upd hsimdL
  refine reaches_blr_call (rb := rPollL) (cap := rem)
    (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
      wsMdpWin_0994.id 0x994).atomAddr wsMdpWin_0994.id + 0x10#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (hs.poll_get_local_reg_ok (spF + 0x3e0#64) localRegFut a.identityStorePtr
        dqIdOwn dqFs entries chIdOwn paL saL))
    hspF_al rfl (by dsimp [getLocalRegistrationIdPollSpec]; omega)
    (by rw [show rPollL.sp = spF from rfl]
        dsimp only [getLocalRegistrationIdPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h3e0_al, h3e0_48, hv_reg, by omega, by omega⟩,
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
      sp := spF, x19 := a.futPtr, x21 := a.futPtr + 0x390#64,
      x23 := a.futPtr + 0x398#64, x26 := spF + 0x370#64,
      x27 := a.futPtr + 0x4f2#64, x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsL2.sp_eq) (h19 := hcsL2.x19_eq) (h21 := hcsL2.x21_eq)
    (h23 := hcsL2.x23_eq) (h26 := hcsL2.x26_eq) (h27 := hcsL2.x27_eq)
    (h28 := hcsL2.x28_eq) (h29 := hcsL2.x29_eq)]
  rw [hlr]
  dsimp only [PollReadyU32ResultOwn]; sym_open_inv as ⟨tail36, _, hl36⟩
  have h36_sp := split_tail36_u32_qwords4 ((spF + 0x3e0#64) + 12#64) hl36
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h36_sp
  sep_rw [Entails.of_eq h36_sp]
  sym_steps; sym_bind_regs rToAc0
  exit_ws2b_to ctx 0x0ac0#64
  refine reaches_forget_u64 (spF + 0x90#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xa0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xa8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0xa0#64) 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_fut_vt hs.vt_get_local_reg (hk := ?_); dsimp only
  refine reaches_with_wsMdp wsMdpWin_0ac0 0xac0 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode1 hven1 => ?_
  have _ := hcode1
  have hv50 := hven1 wsMdpWin_0ac0.id 0x50
  have hv84 := hven1 wsMdpWin_0ac0.id 0x84
  have hv90 := hven1 wsMdpWin_0ac0.id 0x90
  have hvc4 := hven1 wsMdpWin_0ac0.id 0xc4
  have hvdc := hven1 wsMdpWin_0ac0.id 0xdc
  have _ := hv50; have _ := hv84; have _ := hv90; have _ := hvc4; have _ := hvdc
  sym_steps to 0x34; sym_bind_regs rPreD
  have hsimdPD : SimdV10To15Eq rb0 rPreD :=
    simdV10To15Eq_upd (simdV10To15Eq_upd hsimdL2)
  refine reaches_step_sub ctx wsMdpWin_0ac0 0xac0 rPreD spF rem
    (pcEnd := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
      wsMdpWin_0ac0.id 0xac0).atomAddr wsMdpWin_0ac0.id + 0x40#64)
    (by sep_frame; exact Entails.rfl)
    (fun [_] => by
      sym_branch hdz
      · sym_pack_post
      · sym_steps to 0x3c; sym_step; sym_bind_regs rCD
        refine reaches_blr_call (rb := rCD) (cap := rem)
          (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
            wsMdpWin_0ac0.id 0xac0).atomAddr wsMdpWin_0ac0.id + 0x40#64)
          (AbiCallOk.mono_ctx (sepConj_elim_right _ _) hs.fut_drop_noop_ok)
          hspF_al rfl (by dsimp [noopRetSpec]; omega)
          (by rw [show rCD.sp = spF from rfl]; dsimp only [noopRetSpec]
              sep_frame; exact Entails.rfl) fun rD1 _ => ?_
        rw [show rCD.sp = spF from rfl]; dsimp only [noopRetSpec]; sym_pack_post)
    fun rD hcsD => ?_
  have hsimdD : SimdV10To15Eq rb0 rD := simdV10To15Eq_step hsimdPD hcsD
  rw [regs_eq_of_fields rD
    { rD with
      sp := spF, x19 := a.futPtr, x21 := localRegFut,
      x22 := (word32OfBytesLE tail36 0).zeroExtend 64,
      x23 := localRegId.zeroExtend 64,
      x24 := pl.atomAddr getLocalRegistrationIdFutVtAtom.id,
      x25 := word64OfBytesLE (tail36.drop 20) 0,
      x26 := spF + 0x370#64, x27 := word64OfBytesLE (tail36.drop 28) 0,
      x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsD.sp_eq) (h19 := hcsD.x19_eq) (h21 := hcsD.x21_eq)
    (h22 := hcsD.x22_eq) (h23 := hcsD.x23_eq) (h24 := hcsD.x24_eq)
    (h25 := hcsD.x25_eq) (h26 := hcsD.x26_eq) (h27 := hcsD.x27_eq)
    (h28 := hcsD.x28_eq) (h29 := hcsD.x29_eq)]
  have hfree_rem : m.freeStackNeed ≤ rem := by omega
  sym_steps
  sym_call (liftWsMdpSymOk wsMdpWin_0ac0 0xac0
    (ptsTo_drop_future_dealloc m localRegFut 16 paM saM hrtPl hrt hm))
  sym_bind_regs rF; have hcsF := ‹CalleeSavedPreserved _ _›
  have hsimdF : SimdV10To15Eq rb0 rF :=
    simdV10To15Eq_upd (simdV10To15Eq_step hsimdD hcsF)
  sep_rw [Entails.of_eq (ptsToU64_pair_eq (spF + 0xa0#64)
    (a.futPtr + 0x4f2#64) (a.futPtr + 0x390#64)).symm]
  sep_rw [Entails.of_eq (ptsToU64_pair_eq (spF + 0xb8#64)
    (word64OfBytesLE (tail36.drop 12) 0) (word64OfBytesLE (tail36.drop 4) 0)).symm]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_forget_u64 (spF + 0xb8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xc0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x3e0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32 (spF + 0x3e8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32 (spF + 0x3ec#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x3f0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x3f8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x400#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x408#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x3e0#64) 8 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x3e0#64) 12 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x3e0#64) 16 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x3e0#64) 24 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x3e0#64) 32 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x3e0#64) 40 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x3e0#64) 48 296 (by decide) (by sep_frame; exact Entails.rfl) ?_
  (conv => arg 3; dsimp only [MdpPpiEnv, KemKeyPairOwn, RustBoxSliceOwn])
  sym_open_inv as ⟨ekPtr, dkPtr, _, hek_len, hdk_len, _, _, hek_ne, _, _, _, hdk_ne, _⟩
  simp only [hek_len, hdk_len, show ¬(1568 = 0) by decide,
    show ¬(3168 = 0) by decide, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_forget_ptsTo_len ekPtr (bs := kpkPub) 1568 hek_len
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len dkPtr (bs := kpkSec) 3168 hdk_len
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub
    (sessionStructure_regIds_lens m.Block (a.futPtr + 0x4f8#64) bobSd0
      pm.registrationId localRegId)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub
    (ws_pksm_pko_no_opk_lens m.Block a.ctPtr dqCt pm kp innerAddrs hkp hopk_none)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨kpCtPtr, pad4Opk, hne, hl4Opk⟩
  sym_steps
  refine reaches_apply_sub
    (sepImp_mp_swap
      (ptsToU32 ((a.futPtr + 0x4f8#64) + 0x150#64) .full pm.registrationId ∗
       ptsToU32 ((a.futPtr + 0x4f8#64) + 0x154#64) .full localRegId)
      (SessionStructureOwn m.Block (a.futPtr + 0x4f8#64) .full bobSd))
    (by dsimp only [ptsToU32]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
        sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub
    (reloc_sessionStructure m.Block .full bobSd (a.futPtr + 0x4f8#64)
      (spF + 0x3e0#64) h3e0_344)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨bs344, hl344⟩
  have hmc_len : bs344.length =
      (BitVec.zeroExtend 64 (BitVec.truncate 32 344#64)).toNat := by simp [hl344]
  have hmc_dst : (spF + 0x3e0#64).toNat +
      (BitVec.zeroExtend 64 (BitVec.truncate 32 344#64)).toNat ≤ 2 ^ 64 := by
    dsimp only [spF]; bv_omega
  have hmc_src : (a.futPtr + 0x4f8#64).toNat +
      (BitVec.zeroExtend 64 (BitVec.truncate 32 344#64)).toNat ≤ 2 ^ 64 := by bv_omega
  sym_call (liftWsMdpSymOk wsMdpWin_0ac0 0xac0
    (bug33_memcpy_uninit_ok .full bs344 hrtPl hrt))
  sym_bind_regs rMc
  have hsimdMc : SimdV10To15Eq rb0 rMc :=
    simdV10To15Eq_upd (simdV10To15Eq_step hsimdF ‹CalleeSavedPreserved _ _›)
  refine reaches_apply_sub
    (sepImp_mp_swap (ptsTo (spF + 0x3e0#64) .full bs344)
      (SessionStructureOwn m.Block (spF + 0x3e0#64) .full bobSd))
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (a.futPtr + 0x4f8#64) (bs := bs344) 344 hl344
    (by sep_frame; exact Entails.rfl) ?_
  have hrec_ne : a.futPtr + 0xe0#64 ≠ 0#64 := by bv_omega
  have hrec_al : (a.futPtr + 0xe0#64).toNat % 8 = 0 := by
    have := ha.2.2.2.2.1; bv_omega
  have hcall_rem : pops.callStack ≤ rem := by omega
  have hpa_pr : pops.callPhys ≤ paM := by omega
  have hsa_pr : pops.callSlots ≤ saM := by omega
  sym_steps
  sym_call (liftWsMdpSymOk wsMdpWin_0ac0 0xac0
    (hp.session_record_promote_state_ok (a.futPtr + 0xe0#64) (spF + 0x3e0#64)
      [] curr bobSd paM saM))
  sym_bind_regs rPr
  have hsimdPr : SimdV10To15Eq rb0 rPr :=
    simdV10To15Eq_upd (simdV10To15Eq_step hsimdMc ‹CalleeSavedPreserved _ _›)
  sym_open_inv as ⟨paP, saP, hpaP, hsaP⟩
  sym_steps
  sym_call (liftWsMdpSymOk wsMdpWin_0ac0 0xac0
    (ptsTo_drop_future_dealloc m ekPtr 1568 paP saP hrtPl hrt hm))
  sym_bind_regs rF1
  have hsimdF1 : SimdV10To15Eq rb0 rF1 :=
    simdV10To15Eq_upd (simdV10To15Eq_step hsimdPr ‹CalleeSavedPreserved _ _›)
  sym_steps
  sym_call (liftWsMdpSymOk wsMdpWin_0ac0 0xac0
    (ptsTo_drop_future_dealloc m dkPtr 3168 paP saP hrtPl hrt hm))
  sym_bind_regs rF2
  have hsimdF2 : SimdV10To15Eq rb0 rF2 :=
    simdV10To15Eq_upd (simdV10To15Eq_step hsimdF1 ‹CalleeSavedPreserved _ _›)
  sym_steps; sym_bind_regs r15a8
  exit_ws2b_to ctx 0x15a8#64
  have hcset1 :
      BitVec.zeroExtend 64
        (BitVec.truncate 32
          (if (kpCtPtr == 0#64) = true then BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)
           else BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) + 1#64)) = 1#64 := by
    simp [beq_false_of_ne hne]
  have hw23_0 :
      (word32OfBytesLE (AtomSep.Pure.readSlice (leBytes32 0#32 ++ pad4Opk) 0 8) 0).zeroExtend 64 =
        0#64 := by
    have hread8 : AtomSep.Pure.readSlice (leBytes32 0#32 ++ pad4Opk) 0 8 =
        leBytes32 0#32 ++ pad4Opk := by
      unfold AtomSep.Pure.readSlice
      rw [List.drop_zero, List.take_of_length_le (by simp [hl4Opk])]
    rw [hread8]
    have h0 : word32OfBytesLE (leBytes32 0#32 ++ pad4Opk) 0 = 0#32 := by
      simp
    rw [h0]; rfl
  refine reaches_apply_sub
    (sepImp_mp_swap
      (ptsTo (a.ctPtr + 0x78#64) dqCt (leBytes32 0#32 ++ pad4Opk) ∗
       ptsToU64 (a.ctPtr + 0x90#64) dqCt kpCtPtr ∗
       ptsToU32 (a.ctPtr + 0xa0#64) dqCt kp.preKeyId ∗
       ptsToU32 (a.ctPtr + 0xe8#64) dqCt pm.registrationId ∗
       ptsToU32 (a.ctPtr + 0xec#64) dqCt pm.signedPreKeyId)
      (PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs))
    (by dsimp only [ptsToU64, ptsToU32]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x650#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x718#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x720#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x728#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x730#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x788#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x790#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x4f3#64) 5 344 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x4f3#64) 349 8 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x4f3#64) 357 0xc0 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x4f3#64) 549 8 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x4f3#64) 557 8 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x4f3#64) 565 8 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x4f3#64) 573 8 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x4f3#64) 581 0x50 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x4f3#64) 661 8 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x4f3#64) 669 8 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x4f3#64) 677 0x40 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x80#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x80 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x88 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0xd8#64) 0x308 344 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0xd8#64) 0x460 0x738 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre
    (by dsimp only [MdpPpiEnv, ptsToU8, ptsToU64, spF]
        simp only [Nat.reduceAdd, hcset1]
        sep_cancel)
    (hk paP saP r15a8 (by omega) (by omega) rfl rfl rfl rfl
      (by dsimp only [r15a8]; exact hw23_0) rfl rfl rfl rfl rfl
      (simdV10To15Eq_upd hsimdF2))

end BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey2b
