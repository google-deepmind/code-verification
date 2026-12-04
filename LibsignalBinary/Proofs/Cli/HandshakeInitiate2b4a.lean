/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.HandshakeInitiate2b1 -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
import LibsignalBinary.Proofs.Protocol.Placement
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol2
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3

/-!
# `libsignal_cli_handshake::initiate` Step 4a (`+0x12e8..+0x14ac`) (`Cli.HandshakeInitiate2b4a`)

Proves `SessionState::new` -> `with_receiver_chain` -> `with_sender_chain` ->
`set_kyber_ciphertext` (`+0x12e8..+0x1364`), `344`-byte `SessionStructureOwn` relocation to
`spF + 0x460`, `log!` skip via `hproto.maxLogOff`, and `set_unacknowledged_pre_key_message` +
`set_unacknowledged_kyber_pre_key_id` (`+0x1364..+0x14ac`) for
`libsignal_cli_handshake::initiate` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeInitiate2b4a

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved StackBelow Reaches
  regsOwn ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit emp_sepConj sepConj_emp sepConj_assoc
  sepConj_mono_left sepConj_mono_right sepExists_intro sepExists_elim pure_sepConj_elim_left
  sepImp_intro sepImp_mp ptsTo_append ptsToUninit_add)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (ShaCompress PublicKey PrivateKey KeyPair IdentityKey ChainKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Protocol.Placement (maxLogLevelFilterSym)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own PublicKeyAt KeyPairAt IdentityKeyAt
  IdentityKeyPairAt ChainKeyAt ProtoSessionData SessionStructureOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (OptPreKeyIdAt OptPublicKeyAt PreKeyBundleData PreKeyBundleOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (BoxSliceRegsOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol2 (protoSessionNew sessionStateNewSpec_frameX16
  sessionStateNewSpec_frameX30 sessionStateWithReceiverChainSpec_frameX16
  sessionStateWithReceiverChainSpec_frameX30 sessionStateWithSenderChainSpec_frameX16
  sessionStateWithSenderChainSpec_frameX30 sessionStateSetUnackPreKeyMsgSpec_frameX16
  sessionStateSetUnackPreKeyMsgSpec_frameX30 setUnackKyberPreKeyIdSpec_frameX16
  setUnackKyberPreKeyIdSpec_frameX30 setKyberCiphertextSpec_frameX16 setKyberCiphertextSpec_frameX30)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.HandshakeBase (handshakeInitiateAtom hrm_ctx_initiate hrm_memcpy_uninit_ok)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (SimdCsEq pure_eq_emp ptsToU64_pair_eq reloc_vecU8)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (reaches_merge_uninit)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (split_ptsTo_word64 split_ptsTo_word128
  reaches_ptsTo_lt_pow64 relocHead_sessionStructure)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (reaches_forget_ptsTo_len reaches_forget_u64)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (readSlice_zero_leBytes128_pair
  word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16 reaches_apply_sub)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate0 (initBuildSessionState InitiateLocals)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate1 (regs_eq_of_fields simdCsEq_of_cs reaches_pers_extract
  reaches_clean_ctx neg1_add1_ne_zero_iff sepImp_mp_swap split_ptsTo_48_6x64)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate2a (InitiateParams75c reaches_forget_keyPair)
attribute [local simp] memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  sessionStateNewSpec_frameX16 sessionStateNewSpec_frameX30
  sessionStateWithReceiverChainSpec_frameX16 sessionStateWithReceiverChainSpec_frameX30
  sessionStateWithSenderChainSpec_frameX16 sessionStateWithSenderChainSpec_frameX30
  sessionStateSetUnackPreKeyMsgSpec_frameX16 sessionStateSetUnackPreKeyMsgSpec_frameX30
  setUnackKyberPreKeyIdSpec_frameX16 setUnackKyberPreKeyIdSpec_frameX30
  setKyberCiphertextSpec_frameX16 setKyberCiphertextSpec_frameX30
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16
@[local simp] private theorem readSlice_zero_leBytes64_pair (a b : BitVec 64) :
    Carbon.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := rfl
@[local simp] private theorem word64OfBytesLE_leBytes64_pair_0 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = a := by simp
@[local simp] private theorem word64OfBytesLE_leBytes64_pair_8 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 8 = b := by simp
@[local simp] private theorem truncate8_zeroExtend64 (b : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 b) = b := by bv_omega
@[local simp] private theorem truncate32_zeroExtend64 (w : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 w) = w := by bv_omega
@[local simp] private theorem trunc32_0 : BitVec.truncate 32 0#64 = 0#32 := rfl
@[local simp] private theorem trunc32_1 : BitVec.truncate 32 1#64 = 1#32 := rfl
@[local simp] private theorem add_1c90_sub_50 (a : BitVec 64) : (a + 0x1c90#64) - 0x50#64 = a + 0x1c40#64 := by bv_omega
@[local simp] private theorem add_1c90_sub_30 (a : BitVec 64) : (a + 0x1c90#64) - 0x30#64 = a + 0x1c60#64 := by bv_omega
/-- Prefix of `InitiateParams75c` covering `spF + 0x298 .. spF + 0x460` (`456` B) plus `kpkClonePtr`,
leaving `spF + 0x460 .. spF + 0x5d8` (`376` B) carved for `SessionStructureOwn` and poll slots. -/
@[expose] def InitiateParams45a {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (spF kpkClonePtr : BitVec 64) (ourIk : IdentityKey)
    (ourIdSk : PrivateKey) (baseKp : KeyPair) (bundle : PreKeyBundleData) (selfSession : Bool) : SepProp :=
  ⌜kpkClonePtr ≠ 0#64 ∧ kpkClonePtr.toNat + 1568 ≤ 2 ^ 64⌝ ∗
  KeyPairAt (spF + 0x298#64) .full baseKp ∗ ptsToUninit (spF + 0x2d8#64) 0x28 ∗
  OptPreKeyIdAt (spF + 0x300#64) .full bundle.preKeyId ∗ ptsToUninit (spF + 0x308#64) 0x40 ∗
  IdentityKeyPairAt (spF + 0x348#64) .full ourIk ourIdSk ∗ KeyPairAt (spF + 0x388#64) .full baseKp ∗
  IdentityKeyAt (spF + 0x3c8#64) .full bundle.identityKey ∗ PublicKeyAt (spF + 0x3e8#64) .full bundle.signedPreKeyPublic ∗
  PublicKeyAt (spF + 0x408#64) .full bundle.signedPreKeyPublic ∗ ptsToU64 (spF + 0x428#64) .full kpkClonePtr ∗
  ptsToU64 (spF + 0x430#64) .full 1568#64 ∗ OptPublicKeyAt (spF + 0x438#64) .full bundle.preKeyPublic ∗
  ptsToU8 (spF + 0x459#64) .full (if selfSession then 1#8 else 0#8) ∗ ptsToUninit (spF + 0x45a#64) 6 ∗
  ptsTo kpkClonePtr .full bundle.kyberPreKeyPublicRaw ∗ m.Block kpkClonePtr 1568
theorem initiateParams75c_to_45a {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (spF kpkClonePtr : BitVec 64) (ourIk : IdentityKey)
    (ourIdSk : PrivateKey) (baseKp : KeyPair) (bundle : PreKeyBundleData) (selfSession : Bool) :
    InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfSession =
      (InitiateParams45a m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfSession ∗ ptsToUninit (spF + 0x460#64) 0x178) := by
  dsimp only [InitiateParams75c, InitiateParams45a]
  rw [ptsToUninit_add (addr := spF + 0x45a#64) (m := 6) (n := 0x178) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
theorem initiateParams45a_to_75c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (spF kpkClonePtr : BitVec 64) (ourIk : IdentityKey)
    (ourIdSk : PrivateKey) (baseKp : KeyPair) (bundle : PreKeyBundleData) (selfSession : Bool) :
    (InitiateParams45a m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfSession ∗ ptsToUninit (spF + 0x460#64) 0x178) ⊢
      InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfSession :=
  Entails.of_eq (initiateParams75c_to_45a m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfSession).symm
/-- `ProtoSessionData` held at `spF + 0x460` right at `+0x14ac` (prior to storing registration IDs). -/
@[expose] def initPreRegSessionState (ourIk : IdentityKey) (bundle : PreKeyBundleData)
    (basePub : PublicKey) (sendKp : KeyPair) (sendRk : List (BitVec 8))
    (recvCk sendCk : ChainKey) (pqState kyberCtRaw : List (BitVec 8)) : ProtoSessionData :=
  { initBuildSessionState ourIk bundle basePub sendKp sendRk recvCk sendCk pqState kyberCtRaw 0#32 with
    remoteRegistrationId := 0#32 }
private theorem keyToBytes32_len (k : BitVec 256) : (keyToBytes32 k).length = 32 := by
  rw [CryptoGames.HMAC.keyToBytes32.eq_1]; simp
private theorem reaches_forget_chainKey {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (p : BitVec 64) (ck : ChainKey) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ChainKeyAt p .full ck ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 36 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; dsimp only [ChainKeyAt]; simp only [sepConj_assoc]; refine Reaches.pure_left fun _ => ?_
  refine reaches_forget_ptsTo_len p 32 (keyToBytes32_len ck.key) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (p + 0x20#64) 4 rfl (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl) ?_
  exact reaches_merge_uninit p 32 4 (by decide) (by sep_frame) hk

private theorem params75c_build_keys_lens {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (spF kpkClonePtr : BitVec 64) (ourIk : IdentityKey)
    (ourIdSk : PrivateKey) (baseKp : KeyPair) (bundle : PreKeyBundleData) (selfS : Bool) :
    InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ⊢
      (IdentityKeyAt (spF + 0x348#64) .full ourIk ∗ PublicKeyAt (spF + 0x388#64) .full baseKp.publicKey ∗
        IdentityKeyAt (spF + 0x3c8#64) .full bundle.identityKey ∗ PublicKeyAt (spF + 0x408#64) .full bundle.signedPreKeyPublic) ∗
      ((IdentityKeyAt (spF + 0x348#64) .full ourIk ∗ PublicKeyAt (spF + 0x388#64) .full baseKp.publicKey ∗
          IdentityKeyAt (spF + 0x3c8#64) .full bundle.identityKey ∗ PublicKeyAt (spF + 0x408#64) .full bundle.signedPreKeyPublic) -∗
        InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS) := by
  dsimp only [InitiateParams75c, IdentityKeyPairAt]
  refine Entails.trans ?_ (sepConj_mono_right
    (IdentityKeyAt (spF + 0x348#64) .full ourIk ∗ PublicKeyAt (spF + 0x388#64) .full baseKp.publicKey ∗
      IdentityKeyAt (spF + 0x3c8#64) .full bundle.identityKey ∗ PublicKeyAt (spF + 0x408#64) .full bundle.signedPreKeyPublic)
    (sepImp_intro (P := ⌜kpkClonePtr ≠ 0#64 ∧ kpkClonePtr.toNat + 1568 ≤ 2 ^ 64⌝ ∗
      KeyPairAt (spF + 0x298#64) .full baseKp ∗ ptsToUninit (spF + 0x2d8#64) 0x28 ∗
      OptPreKeyIdAt (spF + 0x300#64) .full bundle.preKeyId ∗ ptsToUninit (spF + 0x308#64) 0x40 ∗
      ⌜(spF + 0x348#64).toNat + 64 ≤ 2 ^ 64⌝ ∗ LibsignalBinary.Proofs.Protocol.DefsLayout.PrivateKeyAt ((spF + 0x348#64) + 32#64) .full ourIdSk ∗
      ⌜(spF + 0x388#64).toNat + 64 ≤ 2 ^ 64⌝ ∗ LibsignalBinary.Proofs.Protocol.DefsLayout.PrivateKeyAt ((spF + 0x388#64) + 32#64) .full baseKp.privateKey ∗
      PublicKeyAt (spF + 0x3e8#64) .full bundle.signedPreKeyPublic ∗ ptsToU64 (spF + 0x428#64) .full kpkClonePtr ∗
      ptsToU64 (spF + 0x430#64) .full 1568#64 ∗ OptPublicKeyAt (spF + 0x438#64) .full bundle.preKeyPublic ∗
      ptsToU8 (spF + 0x459#64) .full (if selfS then 1#8 else 0#8) ∗ ptsToUninit (spF + 0x45a#64) 0x17e ∗
      ptsTo kpkClonePtr .full bundle.kyberPreKeyPublicRaw ∗ m.Block kpkClonePtr 1568) ?_)) <;>
  · dsimp only [KeyPairAt]; sep_perm

private theorem params45a_unack_lens {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (spF kpkClonePtr : BitVec 64) (ourIk : IdentityKey)
    (ourIdSk : PrivateKey) (baseKp : KeyPair) (bundle : PreKeyBundleData) (selfS : Bool) :
    InitiateParams45a m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ⊢
      (OptPreKeyIdAt (spF + 0x300#64) .full bundle.preKeyId ∗ PublicKeyAt (spF + 0x298#64) .full baseKp.publicKey) ∗
      ((OptPreKeyIdAt (spF + 0x300#64) .full bundle.preKeyId ∗ PublicKeyAt (spF + 0x298#64) .full baseKp.publicKey) -∗
        InitiateParams45a m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS) := by
  dsimp only [InitiateParams45a]
  refine Entails.trans ?_ (sepConj_mono_right
    (OptPreKeyIdAt (spF + 0x300#64) .full bundle.preKeyId ∗ PublicKeyAt (spF + 0x298#64) .full baseKp.publicKey)
    (sepImp_intro (P := ⌜kpkClonePtr ≠ 0#64 ∧ kpkClonePtr.toNat + 1568 ≤ 2 ^ 64⌝ ∗
      ⌜(spF + 0x298#64).toNat + 64 ≤ 2 ^ 64⌝ ∗ LibsignalBinary.Proofs.Protocol.DefsLayout.PrivateKeyAt ((spF + 0x298#64) + 32#64) .full baseKp.privateKey ∗
      ptsToUninit (spF + 0x2d8#64) 0x28 ∗ ptsToUninit (spF + 0x308#64) 0x40 ∗
      IdentityKeyPairAt (spF + 0x348#64) .full ourIk ourIdSk ∗ KeyPairAt (spF + 0x388#64) .full baseKp ∗
      IdentityKeyAt (spF + 0x3c8#64) .full bundle.identityKey ∗ PublicKeyAt (spF + 0x3e8#64) .full bundle.signedPreKeyPublic ∗
      PublicKeyAt (spF + 0x408#64) .full bundle.signedPreKeyPublic ∗ ptsToU64 (spF + 0x428#64) .full kpkClonePtr ∗
      ptsToU64 (spF + 0x430#64) .full 1568#64 ∗ OptPublicKeyAt (spF + 0x438#64) .full bundle.preKeyPublic ∗
      ptsToU8 (spF + 0x459#64) .full (if selfS then 1#8 else 0#8) ∗ ptsToUninit (spF + 0x45a#64) 6 ∗
      ptsTo kpkClonePtr .full bundle.kyberPreKeyPublicRaw ∗ m.Block kpkClonePtr 1568) ?_)) <;>
  · dsimp only [KeyPairAt]; sep_perm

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
        Carbon.Pure.leBytes32_word32OfBytesLE (xs := tail4) (off := 0) (by omega)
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

theorem preKeyBundleOwn_ids_reg_ik_lens (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (b : PreKeyBundleData) :
    PreKeyBundleOwn block ptr dq b ⊢
      ⌜ptr.toNat + 192 ≤ 2 ^ 64⌝ ∗
      (ptsToU32 (ptr + 0x38#64) dq b.signedPreKeyId ∗ ptsToU32 (ptr + 0x68#64) dq b.kyberPreKeyId ∗
        IdentityKeyAt (ptr + 0x78#64) dq b.identityKey ∗ ptsToU32 (ptr + 0x98#64) dq b.registrationId) ∗
      ((ptsToU32 (ptr + 0x38#64) dq b.signedPreKeyId ∗ ptsToU32 (ptr + 0x68#64) dq b.kyberPreKeyId ∗
          IdentityKeyAt (ptr + 0x78#64) dq b.identityKey ∗ ptsToU32 (ptr + 0x98#64) dq b.registrationId) -∗
        PreKeyBundleOwn block ptr dq b) := by
  unfold PreKeyBundleOwn
  refine sepExists_elim fun p1 => sepExists_elim fun p2 => sepExists_elim fun p3 => ?_
  refine pure_sepConj_elim_left fun ⟨hbnd, hl1, hl2, hl3⟩ => ?_
  rw [pure_eq_emp hbnd, emp_sepConj]
  let Borrow := ptsToU32 (ptr + 0x38#64) dq b.signedPreKeyId ∗ ptsToU32 (ptr + 0x68#64) dq b.kyberPreKeyId ∗
    IdentityKeyAt (ptr + 0x78#64) dq b.identityKey ∗ ptsToU32 (ptr + 0x98#64) dq b.registrationId
  refine Entails.trans (by dsimp only [Borrow]; sep_frame; exact Entails.rfl : _ ⊢ Borrow ∗ _)
    (sepConj_mono_right Borrow (sepImp_intro ?_))
  refine Entails.trans ?_ (sepExists_intro _ p1); refine Entails.trans ?_ (sepExists_intro _ p2)
  refine Entails.trans ?_ (sepExists_intro _ p3)
  rw [pure_eq_emp ⟨hbnd, hl1, hl2, hl3⟩, emp_sepConj]; sep_perm

/-! ## 2. Sub-Step 4a-1 (`+0x12e8..+0x1364`): Build Initial `SessionState` -/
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
private theorem build_uninit_splits (spF : BitVec 64) :
    ptsToUninit (spF + 0x1000#64) 0xc40 = (ptsToUninit (spF + 0x1000#64) 312 ∗
      ptsToUninit (spF + 0x1138#64) 0x4c8 ∗ ptsToUninit (spF + 0x1600#64) 344 ∗ ptsToUninit (spF + 0x1758#64) 0x4e8) ∧
    ptsToUninit (spF + 0x1c60#64) 0x30 = (ptsToUninit (spF + 0x1c60#64) 8 ∗
      ptsToUninit (spF + 0x1c68#64) 16 ∗ ptsToUninit (spF + 0x1c78#64) 24) ∧
    ptsToUninit spF 0x80 = (ptsToUninit spF 0x60 ∗ ptsToUninit (spF + 0x60#64) 16 ∗
      ptsToUninit (spF + 0x70#64) 8 ∗ ptsToUninit (spF + 0x78#64) 8) ∧
    ptsToUninit (spF + 0x5f0#64) 0x1010 = (ptsToUninit (spF + 0x5f0#64) 0x2e0 ∗
      ptsToUninit (spF + 0x8d0#64) 36 ∗ ptsToUninit (spF + 0x8f4#64) 0x2c ∗ ptsToUninit (spF + 0x920#64) 36 ∗
      ptsToUninit (spF + 0x944#64) 0x7c ∗ ptsToUninit (spF + 0x9c0#64) 64 ∗ ptsToUninit (spF + 0xa00#64) 0x5e0 ∗
      ptsToUninit (spF + 0xfe0#64) 344 ∗ ptsToUninit (spF + 0x1138#64) 0x4c8) ∧
    ptsToUninit (spF + 0x1758#64) 0x538 = (ptsToUninit (spF + 0x1758#64) 0x4e8 ∗
      ptsToUninit (spF + 0x1c40#64) 32 ∗ ptsToUninit (spF + 0x1c60#64) 24 ∗ ptsToUninit (spF + 0x1c78#64) 24) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [ptsToUninit_add (m := 312) (n := 0xb08) (by decide), ptsToUninit_add (m := 0x4c8) (n := 0x640) (by decide),
      ptsToUninit_add (m := 344) (n := 0x4e8) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  · rw [ptsToUninit_add (m := 8) (n := 40) (by decide), ptsToUninit_add (m := 16) (n := 24) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  · rw [ptsToUninit_add (m := 0x60) (n := 32) (by decide), ptsToUninit_add (m := 16) (n := 16) (by decide),
      ptsToUninit_add (addr := ((spF + 0x60#64) + 16#64)) (m := 8) (n := 8) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  · rw [ptsToUninit_add (m := 0x2e0) (n := 0xd30) (by decide), ptsToUninit_add (m := 36) (n := 0xd0c) (by decide),
      ptsToUninit_add (m := 0x2c) (n := 0xce0) (by decide), ptsToUninit_add (m := 36) (n := 0xcbc) (by decide),
      ptsToUninit_add (m := 0x7c) (n := 0xc40) (by decide), ptsToUninit_add (m := 64) (n := 0xc00) (by decide),
      ptsToUninit_add (m := 0x5e0) (n := 0x620) (by decide), ptsToUninit_add (m := 344) (n := 0x4c8) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  · rw [ptsToUninit_add (m := 0x4e8) (n := 80) (by decide), ptsToUninit_add (m := 32) (n := 48) (by decide),
      ptsToUninit_add (m := 24) (n := 24) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem frame_7408_bounds {sp0 : BitVec 64} (hsp0 : sp0.toNat % 16 = 0) (hf_le : 7408 ≤ sp0.toNat) :
    let spF := sp0 - 7408#64
    (spF + 0x1c40#64).toNat + 32 ≤ 2 ^ 64 ∧ (spF + 0x1c60#64).toNat + 24 ≤ 2 ^ 64 ∧
    (spF + 0x1600#64).toNat % 8 = 0 ∧ (spF + 0x1600#64).toNat + 344 ≤ 2 ^ 64 ∧
    (spF + 0xfe0#64).toNat % 8 = 0 ∧ (spF + 0xfe0#64).toNat + 344 ≤ 2 ^ 64 := by
  dsimp only; refine ⟨by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega⟩

set_option maxHeartbeats 400000 in
private theorem initiate_build_133c_to_1364 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortP Keep : SepProp} {rb0 rM : MachineRegs} {rem pa6b sa6b : Nat}
    {post : BitVec 64 → SepProp} (sretPtr ctPtr ctLen : BitVec 64) (ctBs sendRk pqState : List (BitVec 8))
    (ourIk : IdentityKey) (basePub : PublicKey) (sendKp : KeyPair) (bundle : PreKeyBundleData)
    (ck sendCk : ChainKey) (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 48 + m.freeStackNeed + pops.callStack ≤ rem) (hsrk32 : sendRk.length = 32)
    (hpa6b : pops.callPhys ≤ pa6b) (hsa6b : pops.callSlots ≤ sa6b)
    (hsp : rM.sp = rb0.sp - 7408#64) (hx19 : rM.x19 = sretPtr) (hx22 : rM.x22 = (rb0.sp - 7408#64) + 0x1600#64)
    (hx29 : rM.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 rM)
    (hok : ∀ pa7 sa7 (r10 : MachineRegs), let spF := rb0.sp - 7408#64
      pa6b - pops.callPhys ≤ pa7 → sa6b - pops.callSlots ≤ sa7 → r10.sp = spF → r10.x19 = sretPtr →
      r10.x22 = spF + 0x1600#64 → r10.x29 = spF + 0x1c90#64 → SimdCsEq rb0 r10 →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x1364#64)
        (ctx ∗ regsOwn r10 ∗ StackBelow spF rem ∗ ptsToUninit spF 0x80 ∗ ptsToUninit (spF + 0x5f0#64) 0x1010 ∗
          SessionStructureOwn m.Block (spF + 0x1600#64) .full (initSd3 ourIk bundle basePub sendKp sendRk ck sendCk pqState ctBs) ∗
          ptsToUninit (spF + 0x1758#64) 0x538 ∗ m.Heap pa7 sa7 ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x133c#64)
      (ctx ∗ regsOwn rM ∗ StackBelow spF rem ∗ ptsToUninit spF 0x60 ∗
        ptsToU64 (spF + 0x60#64) .full ctPtr ∗ ptsToU64 (spF + 0x68#64) .full ctLen ∗
        ptsToU64 (spF + 0x70#64) .full (spF + 0x408#64) ∗ ptsToU64 (spF + 0x78#64) .full (spF + 0x3c8#64) ∗
        BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗ ptsToUninit (spF + 0x5f0#64) 0x2e0 ∗
        ChainKeyAt (spF + 0x8d0#64) .full ck ∗ ptsToUninit (spF + 0x8f4#64) 0x2c ∗
        ChainKeyAt (spF + 0x920#64) .full sendCk ∗ ptsToUninit (spF + 0x944#64) 0x7c ∗
        KeyPairAt (spF + 0x9c0#64) .full sendKp ∗ ptsToUninit (spF + 0xa00#64) 0x5e0 ∗
        SessionStructureOwn m.Block (spF + 0xfe0#64) .full
          { protoSessionNew 4#8 ourIk bundle.identityKey sendRk basePub pqState with
            receiverChains := [{ senderRatchetKey := bundle.signedPreKeyPublic.serialize, senderRatchetKeyPrivate := [],
                                 messageKeys := [], chainKey := some (.ofChainKey ck) }] } ∗
        ptsToUninit (spF + 0x1138#64) 0x4c8 ∗ ptsToUninit (spF + 0x1600#64) 344 ∗ ptsToUninit (spF + 0x1758#64) 0x4e8 ∗
        ptsTo (spF + 0x1c40#64) .full sendRk ∗ ptsToUninit (spF + 0x1c60#64) 24 ∗ ptsToUninit (spF + 0x1c78#64) 24 ∗
        m.Heap pa6b sa6b ∗ Keep) post := by
  have hcode := hrm_ctx_initiate hctx; have hv3 := hpl.no_veneers handshakeInitiateAtom.id 0x1350
  have hv4 := hpl.no_veneers handshakeInitiateAtom.id 0x1360
  have ⟨_, _, h1600_al, h1600_344, _, _⟩ := frame_7408_bounds hsp0 hf_le
  have ⟨_, _, hm_top, hm_mid, hm_bot⟩ := build_uninit_splits (rb0.sp - 7408#64)
  have _ := hcode; have _ := hsp0; have _ := hf_le; have _ := hrem
  have _ := hpa6b; have _ := hsa6b; have _ := hv3; have _ := hv4; have _ := h1600_al; have _ := h1600_344; dsimp only
  rw [regs_eq_of_fields rM { rM with sp := rb0.sp - 7408#64, x19 := sretPtr, x22 := (rb0.sp - 7408#64) + 0x1600#64,
                                     x29 := (rb0.sp - 7408#64) + 0x1c90#64 } (h19 := hx19) (h22 := hx22) (h29 := hx29) (hsp := hsp)]
  sym_steps to 0x1350
  sym_call (hproto.session_state_with_send_ok ((rb0.sp - 7408#64) + 0x1600#64) ((rb0.sp - 7408#64) + 0xfe0#64)
    ((rb0.sp - 7408#64) + 0x9c0#64) ((rb0.sp - 7408#64) + 0x920#64) .full .full
    { protoSessionNew 4#8 ourIk bundle.identityKey sendRk basePub pqState with
      receiverChains := [{ senderRatchetKey := bundle.signedPreKeyPublic.serialize, senderRatchetKeyPrivate := [],
                           messageKeys := [], chainKey := some (.ofChainKey ck) }] } sendKp sendCk pa6b sa6b)
  have hcs3 := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨pa7, sa7, hpa7, hsa7⟩
  have h60_pair : (ptsToU64 ((rb0.sp - 7408#64) + 0x60#64) .full ctPtr ∗ ptsToU64 ((rb0.sp - 7408#64) + 0x68#64) .full ctLen) =
      ptsTo ((rb0.sp - 7408#64) + 0x60#64) .full (leBytes64 ctPtr ++ leBytes64 ctLen) := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using ptsToU64_pair_eq ((rb0.sp - 7408#64) + 0x60#64) ctPtr ctLen
  sep_rw [Entails.of_eq h60_pair]; sym_steps to 0x1360
  sym_call (hproto.session_state_set_kyber_ct_ok ((rb0.sp - 7408#64) + 0x1600#64)
    { (protoSessionNew 4#8 ourIk bundle.identityKey sendRk basePub pqState) with
      receiverChains := [{ senderRatchetKey := bundle.signedPreKeyPublic.serialize, senderRatchetKeyPrivate := [],
                           messageKeys := [], chainKey := some (.ofChainKey ck) }]
      senderChain := some { senderRatchetKey := sendKp.publicKey.serialize,
                            senderRatchetKeyPrivate := sendKp.privateKey.bytes.toList,
                            messageKeys := [], chainKey := some (.ofChainKey sendCk) } } (8#8 :: ctBs) pa7 sa7)
  have hcs4 := ‹CalleeSavedPreserved _ _›; sym_bind_regs r10
  refine reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x60#64) 16 rfl (by sep_frame; exact Entails.rfl)
    (reaches_forget_u64 ((rb0.sp - 7408#64) + 0x70#64) _ (by sep_frame; exact Entails.rfl)
      (reaches_forget_u64 ((rb0.sp - 7408#64) + 0x78#64) _ (by sep_frame; exact Entails.rfl)
        (reaches_forget_chainKey ((rb0.sp - 7408#64) + 0x8d0#64) ck (by sep_frame; exact Entails.rfl)
          (reaches_forget_chainKey ((rb0.sp - 7408#64) + 0x920#64) sendCk (by sep_frame; exact Entails.rfl)
            (reaches_forget_keyPair ((rb0.sp - 7408#64) + 0x9c0#64) sendKp (by sep_frame; exact Entails.rfl)
              (reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x1c40#64) 32 hsrk32 (by sep_frame; exact Entails.rfl) ?_))))))
  exact Reaches.mono_pre (by rw [hm_top, hm_mid, hm_bot]; dsimp only [protoSessionNew, initSd3]; sep_perm)
    (hok pa7 sa7 r10 hpa7 hsa7 rfl rfl rfl rfl (simdCsEq_of_cs (simdCsEq_of_cs hsimd hcs3) hcs4))

set_option maxHeartbeats 400000 in
private theorem initiate_build_state_12e8_to_1364 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortP Keep : SepProp} {rb0 r9 : MachineRegs} {rem pa6 sa6 : Nat}
    {post : BitVec 64 → SepProp} (sretPtr ctPtr ctLen : BitVec 64) (ctBs sendRk pqState : List (BitVec 8))
    (ourIk : IdentityKey) (basePub : PublicKey) (sendKp : KeyPair) (bundle : PreKeyBundleData)
    (ck sendCk : ChainKey) (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 48 + m.freeStackNeed + pops.callStack ≤ rem) (hsrk32 : sendRk.length = 32)
    (hpa6 : 3 * pops.callPhys ≤ pa6) (hsa6 : 3 * pops.callSlots ≤ sa6)
    (hsp : r9.sp = rb0.sp - 7408#64) (hx19 : r9.x19 = sretPtr)
    (hx20 : r9.x20 = (rb0.sp - 7408#64) + 0x348#64) (hx21 : r9.x21 = (rb0.sp - 7408#64) + 0x388#64)
    (hx24 : r9.x24 = (rb0.sp - 7408#64) + 0x1c40#64) (hx29 : r9.x29 = (rb0.sp - 7408#64) + 0x1c90#64)
    (hsimd : SimdCsEq rb0 r9)
    (hok : ∀ pa7 sa7 (r10 : MachineRegs), let spF := rb0.sp - 7408#64
      pa6 - 3 * pops.callPhys ≤ pa7 → sa6 - 3 * pops.callSlots ≤ sa7 → r10.sp = spF → r10.x19 = sretPtr →
      r10.x22 = spF + 0x1600#64 → r10.x29 = spF + 0x1c90#64 → SimdCsEq rb0 r10 →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x1364#64)
        (ctx ∗ regsOwn r10 ∗ StackBelow spF rem ∗ ptsToUninit spF 0x80 ∗
          IdentityKeyAt (spF + 0x348#64) .full ourIk ∗ PublicKeyAt (spF + 0x388#64) .full basePub ∗
          IdentityKeyAt (spF + 0x3c8#64) .full bundle.identityKey ∗
          PublicKeyAt (spF + 0x408#64) .full bundle.signedPreKeyPublic ∗ ptsToUninit (spF + 0x5f0#64) 0x1010 ∗
          SessionStructureOwn m.Block (spF + 0x1600#64) .full (initSd3 ourIk bundle basePub sendKp sendRk ck sendCk pqState ctBs) ∗
          ptsToUninit (spF + 0x1758#64) 0x538 ∗ m.Heap pa7 sa7 ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x12e8#64)
      (ctx ∗ regsOwn r9 ∗ StackBelow spF rem ∗ ptsToUninit spF 0x60 ∗
        ptsToU64 (spF + 0x60#64) .full ctPtr ∗ ptsToU64 (spF + 0x68#64) .full ctLen ∗
        ptsToU64 (spF + 0x70#64) .full (spF + 0x408#64) ∗ ptsToU64 (spF + 0x78#64) .full (spF + 0x3c8#64) ∗
        BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗ IdentityKeyAt (spF + 0x348#64) .full ourIk ∗
        PublicKeyAt (spF + 0x388#64) .full basePub ∗ IdentityKeyAt (spF + 0x3c8#64) .full bundle.identityKey ∗
        PublicKeyAt (spF + 0x408#64) .full bundle.signedPreKeyPublic ∗ ptsToUninit (spF + 0x5f0#64) 0x2e0 ∗
        ChainKeyAt (spF + 0x8d0#64) .full ck ∗ ptsToUninit (spF + 0x8f4#64) 0x2c ∗
        ChainKeyAt (spF + 0x920#64) .full sendCk ∗ ptsToUninit (spF + 0x944#64) 0x7c ∗
        KeyPairAt (spF + 0x9c0#64) .full sendKp ∗ ptsToUninit (spF + 0xa00#64) 0x5e0 ∗
        ptsToU64 (spF + 0xfe0#64) .full 0#64 ∗ RustVecU8Own m.Block (spF + 0xfe8#64) .full pqState ∗
        ptsToUninit (spF + 0x1000#64) 0xc40 ∗ ptsTo (spF + 0x1c40#64) .full sendRk ∗
        ptsToUninit (spF + 0x1c60#64) 0x30 ∗ m.Heap pa6 sa6 ∗ Keep) post := by
  have hcode := hrm_ctx_initiate hctx; have hv1 := hpl.no_veneers handshakeInitiateAtom.id 0x1320
  have hv2 := hpl.no_veneers handshakeInitiateAtom.id 0x1338
  have ⟨h1c40_32, h1c60_24, h1600_al, h1600_344, hfe0_al, hfe0_344⟩ := frame_7408_bounds hsp0 hf_le
  have ⟨hc40, h1c60, _, _, _⟩ := build_uninit_splits (rb0.sp - 7408#64)
  have _ := hcode; have _ := hsp0; have _ := hf_le; have _ := hrem; have _ := hv1; have _ := hv2
  have _ := h1c40_32; have _ := h1600_al; have _ := h1600_344; have _ := hfe0_al; have _ := hfe0_344
  dsimp only; sep_rw [Entails.of_eq hc40]; sep_rw [Entails.of_eq h1c60]
  refine reaches_apply_sub (reloc_vecU8 m.Block .full pqState ((rb0.sp - 7408#64) + 0xfe8#64)
    ((rb0.sp - 7408#64) + 0x1c60#64) h1c60_24) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨bsPq, hlPq⟩
  have hpq_sp : ptsTo ((rb0.sp - 7408#64) + 0xfe8#64) .full bsPq =
      (ptsToU64 ((rb0.sp - 7408#64) + 0xfe8#64) .full (word64OfBytesLE bsPq 0) ∗
        ptsToU128 ((rb0.sp - 7408#64) + 0xff0#64) .full (word128OfBytesLE (bsPq.drop 8) 0)) := by
    rw [split_ptsTo_word64 ((rb0.sp - 7408#64) + 0xfe8#64) (n := 16) hlPq,
      split_ptsTo_word128 (((rb0.sp - 7408#64) + 0xfe8#64) + 8#64) (n := 0) (by simp [hlPq]),
      show (bsPq.drop 8).drop 16 = [] by apply List.eq_nil_of_length_eq_zero; simp [hlPq],
      Carbon.ptsTo_nil, sepConj_emp]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [Entails.of_eq hpq_sp]
  rw [regs_eq_of_fields r9
    { r9 with sp := rb0.sp - 7408#64, x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x348#64,
              x21 := (rb0.sp - 7408#64) + 0x388#64, x24 := (rb0.sp - 7408#64) + 0x1c40#64,
              x29 := (rb0.sp - 7408#64) + 0x1c90#64 } (h19 := hx19) (h20 := hx20) (h21 := hx21) (h24 := hx24) (h29 := hx29) (hsp := hsp)]
  sym_steps to 0x1320
  have hpq_dst : (ptsTo ((rb0.sp - 7408#64) + 0x1c60#64) .full (leBytes64 (word64OfBytesLE bsPq 0)) ∗
      ptsTo ((rb0.sp - 7408#64) + 0x1c68#64) .full (leBytes128 (word128OfBytesLE (bsPq.drop 8) 0)) ∗
      (ptsTo ((rb0.sp - 7408#64) + 0x1c60#64) .full bsPq -∗ RustVecU8Own m.Block ((rb0.sp - 7408#64) + 0x1c60#64) .full pqState)) ⊢
      RustVecU8Own m.Block ((rb0.sp - 7408#64) + 0x1c60#64) .full pqState := by
    have hjoin := split_ptsTo_word64 ((rb0.sp - 7408#64) + 0x1c60#64) (n := 16) hlPq
    rw [split_ptsTo_word128 (((rb0.sp - 7408#64) + 0x1c60#64) + 8#64) (n := 0) (by simp [hlPq]),
      show (bsPq.drop 8).drop 16 = [] by apply List.eq_nil_of_length_eq_zero; simp [hlPq],
      Carbon.ptsTo_nil, sepConj_emp] at hjoin
    dsimp only [ptsToU64, ptsToU128] at hjoin; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hjoin
    rw [← sepConj_assoc, ← hjoin]; exact sepImp_mp_swap _ _
  refine reaches_apply_sub hpq_dst (by sep_frame; exact Entails.rfl) ?_
  have hpa_c1 : pops.callPhys ≤ pa6 := by omega
  have hsa_c1 : pops.callSlots ≤ sa6 := by omega
  have _ := hpa_c1; have _ := hsa_c1
  sym_call (hproto.session_state_new_ok ((rb0.sp - 7408#64) + 0x1600#64) ((rb0.sp - 7408#64) + 0x348#64)
    ((rb0.sp - 7408#64) + 0x3c8#64) ((rb0.sp - 7408#64) + 0x1c40#64) ((rb0.sp - 7408#64) + 0x388#64)
    ((rb0.sp - 7408#64) + 0x1c60#64) .full .full .full .full 4#8 ourIk bundle.identityKey sendRk basePub pqState pa6 sa6)
  have hcs1 := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨pa6a, sa6a, hpa6a, hsa6a⟩
  refine reaches_forget_u64 ((rb0.sp - 7408#64) + 0xfe0#64) 0#64 (by sep_frame; exact Entails.rfl)
    (reaches_forget_u64 ((rb0.sp - 7408#64) + 0xfe8#64) _ (by sep_frame; exact Entails.rfl)
      (reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0xff0#64) 16 rfl (by dsimp only [ptsToU128]; sep_frame; exact Entails.rfl) ?_))
  refine reaches_merge_uninit ((rb0.sp - 7408#64) + 0xfe0#64) 8 8 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
    (reaches_merge_uninit ((rb0.sp - 7408#64) + 0xfe0#64) 16 16 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
      (reaches_merge_uninit ((rb0.sp - 7408#64) + 0xfe0#64) 32 312 (by decide)
        (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_))
  have hpa_c2 : pops.callPhys ≤ pa6a := by omega
  have hsa_c2 : pops.callSlots ≤ sa6a := by omega
  have hrc_len : (protoSessionNew 4#8 ourIk bundle.identityKey sendRk basePub pqState).receiverChains.length ≤ 5 := Nat.zero_le 5
  have _ := hpa_c2; have _ := hsa_c2; have _ := hrc_len; sym_steps to 0x1338
  sym_call (hproto.session_state_with_recv_ok ((rb0.sp - 7408#64) + 0xfe0#64) ((rb0.sp - 7408#64) + 0x1600#64)
    ((rb0.sp - 7408#64) + 0x408#64) ((rb0.sp - 7408#64) + 0x8d0#64) .full .full
    (protoSessionNew 4#8 ourIk bundle.identityKey sendRk basePub pqState) bundle.signedPreKeyPublic ck pa6a sa6a)
  have hcs2 := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨pa6b, sa6b, hpa6b, hsa6b⟩; sym_bind_regs rM
  refine Reaches.mono_pre (by
      dsimp only [protoSessionNew, List.length_nil, Nat.zero_sub, List.nil_append, List.drop]
      sep_frame; exact Entails.rfl)
    (initiate_build_133c_to_1364 (rb0 := rb0) (rM := rM) (rem := rem) (pa6b := pa6b) (sa6b := sa6b)
      sretPtr ctPtr ctLen ctBs sendRk pqState ourIk basePub sendKp bundle ck sendCk
      hpl hctx hproto hsp0 hf_le hrem hsrk32 (by omega) (by omega) rfl rfl rfl rfl
      (simdCsEq_of_cs (simdCsEq_of_cs hsimd hcs1) hcs2)
      fun pa7 sa7 r10 hpa7 hsa7 hsp10 h19_10 h22_10 h29_10 hsimd10 =>
        Reaches.mono_pre ?_ (hok pa7 sa7 r10 (by omega) (by omega) hsp10 h19_10 h22_10 h29_10 hsimd10))
  sep_perm

/-! ## 3. Sub-Step 4a-2 (`+0x1364..+0x14ac`): Relocate `SessionStructure`, Skip `log!`, & Set Unack -/

private theorem reloc_uninit_splits (spF : BitVec 64) :
    ptsToUninit (spF + 0x5f0#64) 0x1010 =
      (ptsToUninit (spF + 0x5f0#64) 0x180 ∗ ptsToUninit (spF + 0x770#64) 288 ∗ ptsToUninit (spF + 0x890#64) 0xd70) ∧
    ptsToUninit (spF + 0x460#64) 0x178 = (ptsToUninit (spF + 0x460#64) 8 ∗ ptsToUninit (spF + 0x468#64) 8 ∗
      ptsToUninit (spF + 0x470#64) 8 ∗ ptsToUninit (spF + 0x478#64) 8 ∗ ptsToUninit (spF + 0x480#64) 8 ∗
      ptsToUninit (spF + 0x488#64) 8 ∗ ptsToUninit (spF + 0x490#64) 8 ∗ ptsToUninit (spF + 0x498#64) 288 ∗
      ptsToUninit (spF + 0x5b8#64) 1 ∗ ptsToUninit (spF + 0x5b9#64) 1 ∗ ptsToUninit (spF + 0x5ba#64) 6 ∗ ptsToUninit (spF + 0x5c0#64) 24) ∧
    ptsToUninit (spF + 0x5f0#64) 0x16a0 = (ptsToUninit (spF + 0x5f0#64) 0x180 ∗ ptsToUninit (spF + 0x770#64) 288 ∗
      ptsToUninit (spF + 0x890#64) 0xd70 ∗ ptsToUninit (spF + 0x1600#64) 8 ∗ ptsToUninit (spF + 0x1608#64) 8 ∗
      ptsToUninit (spF + 0x1610#64) 8 ∗ ptsToUninit (spF + 0x1618#64) 8 ∗ ptsToUninit (spF + 0x1620#64) 8 ∗
      ptsToUninit (spF + 0x1628#64) 8 ∗ ptsToUninit (spF + 0x1630#64) 8 ∗ ptsToUninit (spF + 0x1638#64) 288 ∗ ptsToUninit (spF + 0x1758#64) 0x538) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [ptsToUninit_add (m := 0x180) (n := 0xe90) (by decide), ptsToUninit_add (m := 288) (n := 0xd70) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  · rw [ptsToUninit_add (m := 8) (n := 0x170) (by decide), ptsToUninit_add (m := 8) (n := 0x168) (by decide),
      ptsToUninit_add (m := 8) (n := 0x160) (by decide), ptsToUninit_add (m := 8) (n := 0x158) (by decide),
      ptsToUninit_add (m := 8) (n := 0x150) (by decide), ptsToUninit_add (m := 8) (n := 0x148) (by decide),
      ptsToUninit_add (m := 8) (n := 0x140) (by decide), ptsToUninit_add (m := 288) (n := 32) (by decide),
      ptsToUninit_add (m := 1) (n := 31) (by decide), ptsToUninit_add (m := 1) (n := 30) (by decide),
      ptsToUninit_add (m := 6) (n := 24) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  · rw [ptsToUninit_add (m := 0x180) (n := 0x1520) (by decide), ptsToUninit_add (m := 288) (n := 0x1400) (by decide),
      ptsToUninit_add (m := 0xd70) (n := 0x690) (by decide), ptsToUninit_add (m := 8) (n := 0x688) (by decide),
      ptsToUninit_add (m := 8) (n := 0x680) (by decide), ptsToUninit_add (m := 8) (n := 0x678) (by decide),
      ptsToUninit_add (m := 8) (n := 0x670) (by decide), ptsToUninit_add (m := 8) (n := 0x668) (by decide),
      ptsToUninit_add (m := 8) (n := 0x660) (by decide), ptsToUninit_add (m := 8) (n := 0x658) (by decide),
      ptsToUninit_add (m := 288) (n := 0x538) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem pack_reloc_sd3 {block : BitVec 64 → Nat → SepProp} (spF : BitVec 64) (w0 : BitVec 64)
    (bs336 : List (BitVec 8)) (hl336 : bs336.length = 336) (sd : ProtoSessionData) :
    (ptsTo (spF + 0x460#64) .full (leBytes64 w0) ∗ ptsTo (spF + 0x468#64) .full (leBytes64 (word64OfBytesLE (bs336.take 48) 0)) ∗
      ptsTo (spF + 0x470#64) .full (leBytes64 (word64OfBytesLE ((bs336.take 48).drop 8) 0)) ∗
      ptsTo (spF + 0x478#64) .full (leBytes64 (word64OfBytesLE ((bs336.take 48).drop 16) 0)) ∗
      ptsTo (spF + 0x480#64) .full (leBytes64 (word64OfBytesLE ((bs336.take 48).drop 24) 0)) ∗
      ptsTo (spF + 0x488#64) .full (leBytes64 (word64OfBytesLE ((bs336.take 48).drop 32) 0)) ∗
      ptsTo (spF + 0x490#64) .full (leBytes64 (word64OfBytesLE ((bs336.take 48).drop 40) 0)) ∗
      ptsTo (spF + 0x498#64) .full (bs336.drop 48) ∗
      ((ptsToU64 (spF + 0x460#64) .full w0 ∗ ptsTo ((spF + 0x460#64) + 8#64) .full bs336) -∗
        SessionStructureOwn block (spF + 0x460#64) .full sd)) ⊢
    SessionStructureOwn block (spF + 0x460#64) .full sd := by
  let bs48 := bs336.take 48; let bs288 := bs336.drop 48
  have hl48 : bs48.length = 48 := by simp [bs48, hl336]
  have hl288 : bs288.length = 288 := by simp [bs288, hl336]
  have hb48 := (split_ptsTo_48_6x64 (spF + 0x468#64) hl48).symm
  have hb_all := (ptsTo_append (addr := spF + 0x468#64) (dq := .full) (bs1 := bs48) (bs2 := bs288)
    (by simp [hl48, hl288])).symm
  rw [show bs48 ++ bs288 = bs336 from List.take_append_drop 48 bs336,
    show BitVec.ofNat 64 bs48.length = 48#64 by simp [hl48]] at hb_all
  dsimp only [ptsToU64] at hb48 ⊢; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hb48 hb_all ⊢
  let SdHead := ptsTo (spF + 0x460#64) .full (leBytes64 w0) ∗ ptsTo (spF + 0x468#64) .full bs336
  have hhead : (ptsTo (spF + 0x460#64) .full (leBytes64 w0) ∗ ptsTo (spF + 0x468#64) .full (leBytes64 (word64OfBytesLE bs48 0)) ∗
      ptsTo (spF + 0x470#64) .full (leBytes64 (word64OfBytesLE (bs48.drop 8) 0)) ∗
      ptsTo (spF + 0x478#64) .full (leBytes64 (word64OfBytesLE (bs48.drop 16) 0)) ∗
      ptsTo (spF + 0x480#64) .full (leBytes64 (word64OfBytesLE (bs48.drop 24) 0)) ∗
      ptsTo (spF + 0x488#64) .full (leBytes64 (word64OfBytesLE (bs48.drop 32) 0)) ∗
      ptsTo (spF + 0x490#64) .full (leBytes64 (word64OfBytesLE (bs48.drop 40) 0)) ∗
      ptsTo (spF + 0x498#64) .full bs288) ⊢ SdHead := by
    dsimp only [SdHead]; rw [← hb_all, ← hb48]; simp only [sepConj_assoc]; exact Entails.rfl
  refine Entails.trans ?_ (Entails.trans (sepConj_mono_left _ hhead) (sepImp_mp_swap SdHead _))
  dsimp only [bs48, bs288]; sep_perm

private theorem reaches_forget_reloc_scratch {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (spF : BitVec 64) {w0 v1 v2 v3 v4 v5 v6 : BitVec 64}
    {bs288 : List (BitVec 8)} (hl288 : bs288.length = 288) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsToUninit (spF + 0x5f0#64) 0x180 ∗ ptsTo (spF + 0x770#64) .full bs288 ∗
      ptsToUninit (spF + 0x890#64) 0xd70 ∗ ptsToU64 (spF + 0x1600#64) .full w0 ∗
      ptsToU64 (spF + 0x1608#64) .full v1 ∗ ptsToU64 (spF + 0x1610#64) .full v2 ∗
      ptsToU64 (spF + 0x1618#64) .full v3 ∗ ptsToU64 (spF + 0x1620#64) .full v4 ∗
      ptsToU64 (spF + 0x1628#64) .full v5 ∗ ptsToU64 (spF + 0x1630#64) .full v6 ∗
      ptsTo (spF + 0x1638#64) .full bs288 ∗ ptsToUninit (spF + 0x1758#64) 0x538) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗ R) post) : Reaches onExit pc P post := by
  have ⟨_, _, hm_5f0⟩ := reloc_uninit_splits spF; refine Reaches.mono_pre hperm ?_
  refine reaches_forget_ptsTo_len (spF + 0x770#64) 288 hl288 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x1600#64) w0 (by sep_frame; exact Entails.rfl)
    (reaches_forget_u64 (spF + 0x1608#64) v1 (by sep_frame; exact Entails.rfl)
      (reaches_forget_u64 (spF + 0x1610#64) v2 (by sep_frame; exact Entails.rfl)
        (reaches_forget_u64 (spF + 0x1618#64) v3 (by sep_frame; exact Entails.rfl)
          (reaches_forget_u64 (spF + 0x1620#64) v4 (by sep_frame; exact Entails.rfl)
            (reaches_forget_u64 (spF + 0x1628#64) v5 (by sep_frame; exact Entails.rfl)
              (reaches_forget_u64 (spF + 0x1630#64) v6 (by sep_frame; exact Entails.rfl) ?_))))))
  refine reaches_forget_ptsTo_len (spF + 0x1638#64) 288 hl288 (by sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by rw [hm_5f0]; sep_perm) hk

set_option maxHeartbeats 400000 in
private theorem initiate_logskip_13ac_to_1478 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortP Keep : SepProp} {rb0 rK : MachineRegs} {rem : Nat} {post : BitVec 64 → SepProp}
    (sretPtr w0 : BitVec 64) (bs336 : List (BitVec 8)) (hl336 : bs336.length = 336) (sd : ProtoSessionData)
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hsp : rK.sp = rb0.sp - 7408#64) (hx19 : rK.x19 = sretPtr) (hx20 : rK.x20 = w0)
    (hx21 : rK.x21 = word64OfBytesLE ((bs336.take 48).drop 40) 0) (hx22 : rK.x22 = (rb0.sp - 7408#64) + 0x80#64)
    (hx24 : rK.x24 = word64OfBytesLE ((bs336.take 48).drop 32) 0) (hx25 : rK.x25 = word64OfBytesLE ((bs336.take 48).drop 16) 0)
    (hx26 : rK.x26 = word64OfBytesLE (bs336.take 48) 0) (hx27 : rK.x27 = word64OfBytesLE ((bs336.take 48).drop 8) 0)
    (hx28 : rK.x28 = word64OfBytesLE ((bs336.take 48).drop 24) 0) (hx29 : rK.x29 = (rb0.sp - 7408#64) + 0x1c90#64)
    (hsimd : SimdCsEq rb0 rK)
    (hok : ∀ (rM : MachineRegs), let spF := rb0.sp - 7408#64
      rM.sp = spF → rM.x19 = sretPtr → rM.x20 = spF + 0x460#64 → rM.x22 = spF + 0x80#64 → rM.x29 = spF + 0x1c90#64 → SimdCsEq rb0 rM →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x1478#64)
        (ctx ∗ regsOwn rM ∗ StackBelow spF rem ∗ SessionStructureOwn m.Block (spF + 0x460#64) .full sd ∗
          ptsToUninit (spF + 0x5b8#64) 1 ∗ ptsToU8 (spF + 0x5b9#64) .full 1#8 ∗ ptsToUninit (spF + 0x5ba#64) 6 ∗
          ptsToUninit (spF + 0x5c0#64) 24 ∗ ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x13ac#64)
      (ctx ∗ regsOwn rK ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x460#64) 8 ∗
        ptsToUninit (spF + 0x468#64) 8 ∗ ptsToUninit (spF + 0x470#64) 8 ∗ ptsToUninit (spF + 0x478#64) 8 ∗
        ptsToUninit (spF + 0x480#64) 8 ∗ ptsToUninit (spF + 0x488#64) 8 ∗ ptsToUninit (spF + 0x490#64) 8 ∗
        ptsTo (spF + 0x498#64) .full (bs336.drop 48) ∗ ptsToUninit (spF + 0x5b8#64) 1 ∗
        ptsToUninit (spF + 0x5b9#64) 1 ∗ ptsToUninit (spF + 0x5ba#64) 6 ∗ ptsToUninit (spF + 0x5c0#64) 24 ∗
        ptsToUninit (spF + 0x5f0#64) 0x180 ∗ ptsTo (spF + 0x770#64) .full (bs336.drop 48) ∗
        ptsToUninit (spF + 0x890#64) 0xd70 ∗ ptsToU64 (spF + 0x1600#64) .full w0 ∗
        ptsToU64 (spF + 0x1608#64) .full (word64OfBytesLE (bs336.take 48) 0) ∗
        ptsToU64 (spF + 0x1610#64) .full (word64OfBytesLE ((bs336.take 48).drop 8) 0) ∗
        ptsToU64 (spF + 0x1618#64) .full (word64OfBytesLE ((bs336.take 48).drop 16) 0) ∗
        ptsToU64 (spF + 0x1620#64) .full (word64OfBytesLE ((bs336.take 48).drop 24) 0) ∗
        ptsToU64 (spF + 0x1628#64) .full (word64OfBytesLE ((bs336.take 48).drop 32) 0) ∗
        ptsToU64 (spF + 0x1630#64) .full (word64OfBytesLE ((bs336.take 48).drop 40) 0) ∗
        ptsTo (spF + 0x1638#64) .full (bs336.drop 48) ∗ ptsToUninit (spF + 0x1758#64) 0x538 ∗
        ((ptsToU64 (spF + 0x460#64) .full w0 ∗ ptsTo ((spF + 0x460#64) + 8#64) .full bs336) -∗
          SessionStructureOwn m.Block (spF + 0x460#64) .full sd) ∗ Keep) post := by
  have hcode := hrm_ctx_initiate hctx; have hl288 : (bs336.drop 48).length = 288 := by simp [hl336]
  have _ := hcode; have _ := hsp0; have _ := hf_le; dsimp only
  rw [regs_eq_of_fields rK
    { rK with sp := rb0.sp - 7408#64, x19 := sretPtr, x20 := w0, x21 := word64OfBytesLE ((bs336.take 48).drop 40) 0,
              x22 := (rb0.sp - 7408#64) + 0x80#64, x24 := word64OfBytesLE ((bs336.take 48).drop 32) 0,
              x25 := word64OfBytesLE ((bs336.take 48).drop 16) 0, x26 := word64OfBytesLE (bs336.take 48) 0,
              x27 := word64OfBytesLE ((bs336.take 48).drop 8) 0, x28 := word64OfBytesLE ((bs336.take 48).drop 24) 0,
              x29 := (rb0.sp - 7408#64) + 0x1c90#64 }
    (h19 := hx19) (h20 := hx20) (h21 := hx21) (h22 := hx22) (h24 := hx24)
    (h25 := hx25) (h26 := hx26) (h27 := hx27) (h28 := hx28) (h29 := hx29) (hsp := hsp)]
  refine reaches_pers_extract hproto.maxLogOff ?_; dsimp only [MaxLogOffCtx]
  refine reaches_ptsTo_lt_pow64 (ptr := pl.symAddr maxLogLevelFilterSym) (bs := leBytes64 0#64)
    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) fun hlog_va => ?_
  dsimp only [maxLogLevelFilterSym] at hlog_va ⊢; sym_steps to 0x1478
  (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_bind_regs rM
  refine reaches_apply_sub (pack_reloc_sd3 (rb0.sp - 7408#64) w0 bs336 hl336 sd) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_reloc_scratch (rb0.sp - 7408#64) hl288 (by sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by dsimp only [ptsToU8]; sep_perm) (hok rM rfl rfl rfl rfl rfl hsimd)

set_option maxHeartbeats 400000 in
set_option maxRecDepth 2000 in
private theorem initiate_reloc_1364_to_1478 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortP Keep : SepProp} {rb0 r10 : MachineRegs} {rem : Nat}
    {post : BitVec 64 → SepProp} (sretPtr : BitVec 64) (sd : ProtoSessionData)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : 0 ≤ rem)
    (hsp : r10.sp = rb0.sp - 7408#64) (hx19 : r10.x19 = sretPtr) (hx22 : r10.x22 = (rb0.sp - 7408#64) + 0x1600#64)
    (hx29 : r10.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 r10)
    (hok : ∀ (rM : MachineRegs), let spF := rb0.sp - 7408#64
      rM.sp = spF → rM.x19 = sretPtr → rM.x20 = spF + 0x460#64 → rM.x22 = spF + 0x80#64 → rM.x29 = spF + 0x1c90#64 → SimdCsEq rb0 rM →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x1478#64)
        (ctx ∗ regsOwn rM ∗ StackBelow spF rem ∗ SessionStructureOwn m.Block (spF + 0x460#64) .full sd ∗
          ptsToUninit (spF + 0x5b8#64) 1 ∗ ptsToU8 (spF + 0x5b9#64) .full 1#8 ∗ ptsToUninit (spF + 0x5ba#64) 6 ∗
          ptsToUninit (spF + 0x5c0#64) 24 ∗ ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x1364#64)
      (ctx ∗ regsOwn r10 ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x460#64) 0x178 ∗
        ptsToUninit (spF + 0x5f0#64) 0x1010 ∗ SessionStructureOwn m.Block (spF + 0x1600#64) .full sd ∗
        ptsToUninit (spF + 0x1758#64) 0x538 ∗ Keep) post := by
  have hcode := hrm_ctx_initiate hctx; have hv_m1 := hpl.no_veneers handshakeInitiateAtom.id 0x138c
  have hv_m2 := hpl.no_veneers handshakeInitiateAtom.id 0x13a8
  have ⟨h5f0_sp, h460_sp, _⟩ := reloc_uninit_splits (rb0.sp - 7408#64)
  have h460_344 : ((rb0.sp - 7408#64) + 0x460#64).toNat + (8 + 336) ≤ 2 ^ 64 := by bv_omega
  have _ := hcode; have _ := hsp0; have _ := hf_le; have _ := hrem; have _ := hv_m1; have _ := hv_m2; dsimp only
  refine reaches_apply_sub (relocHead_sessionStructure m.Block sd ((rb0.sp - 7408#64) + 0x1600#64)
    ((rb0.sp - 7408#64) + 0x460#64) h460_344) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨w0, bs336, hw0, hl336⟩
  have hl48 : (bs336.take 48).length = 48 := by simp [hl336]
  have hl288 : (bs336.drop 48).length = 288 := by simp [hl336]
  have hbs336_sp : ptsTo ((rb0.sp - 7408#64) + 0x1608#64) .full bs336 =
      (ptsTo ((rb0.sp - 7408#64) + 0x1608#64) .full (bs336.take 48) ∗ ptsTo ((rb0.sp - 7408#64) + 0x1638#64) .full (bs336.drop 48)) := by
    have ha := ptsTo_append (addr := (rb0.sp - 7408#64) + 0x1608#64) (dq := .full)
      (bs1 := bs336.take 48) (bs2 := bs336.drop 48) (by simp [hl48, hl288])
    rw [List.take_append_drop 48 bs336, show BitVec.ofNat 64 (bs336.take 48).length = 48#64 by simp [hl48]] at ha
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using ha
  sep_rw [Entails.of_eq hbs336_sp]; sep_rw [Entails.of_eq (split_ptsTo_48_6x64 ((rb0.sp - 7408#64) + 0x1608#64) hl48)]
  sep_rw [Entails.of_eq h5f0_sp]; sep_rw [Entails.of_eq h460_sp]
  rw [regs_eq_of_fields r10 { r10 with sp := rb0.sp - 7408#64, x19 := sretPtr, x22 := (rb0.sp - 7408#64) + 0x1600#64,
                                       x29 := (rb0.sp - 7408#64) + 0x1c90#64 } (h19 := hx19) (h22 := hx22) (h29 := hx29) (hsp := hsp)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x138c
  sym_call (hrm_memcpy_uninit_ok .full (bs336.drop 48) hpl hctx); have hcsM1 := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨_⟩
  sym_steps to 0x1394; sym_branch hcmn1
  · exact False.elim (neg1_add1_ne_zero_iff hw0.1 (beq_iff_eq.mp hcmn1))
  sym_steps to 0x13a8
  sym_call (hrm_memcpy_uninit_ok .full (bs336.drop 48) hpl hctx); have hcsM2 := ‹CalleeSavedPreserved _ _›
  sym_open_inv as ⟨_⟩; sym_bind_regs rK
  exact Reaches.mono_pre (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
    (initiate_logskip_13ac_to_1478 (rb0 := rb0) (rK := rK) (rem := rem) sretPtr w0 bs336 hl336 sd hctx hproto hsp0 hf_le
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_of_cs (simdCsEq_of_cs hsimd hcsM1) hcsM2) hok)

set_option maxHeartbeats 400000 in
private theorem initiate_unack_1478_to_14ac {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortP Keep : SepProp} {rb0 rM : MachineRegs} {rem pa7 sa7 : Nat}
    {dqB : Dfrac} {post : BitVec 64 → SepProp} (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr : BitVec 64)
    (ctBs sendRk pqState : List (BitVec 8)) (ourIk : IdentityKey) (basePub : PublicKey)
    (sendKp : KeyPair) (bundle : PreKeyBundleData) (ck sendCk : ChainKey)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : pops.callStack ≤ rem)
    (hpa7 : pops.callPhys ≤ pa7) (hsa7 : pops.callSlots ≤ sa7)
    (hsp : rM.sp = rb0.sp - 7408#64) (hx19 : rM.x19 = sretPtr)
    (hx20 : rM.x20 = (rb0.sp - 7408#64) + 0x460#64) (hx22 : rM.x22 = (rb0.sp - 7408#64) + 0x80#64)
    (hx29 : rM.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 rM)
    (hok : ∀ pa8 sa8 (r11 : MachineRegs), let spF := rb0.sp - 7408#64
      pa7 - pops.callPhys ≤ pa8 → sa7 - pops.callSlots ≤ sa8 → r11.sp = spF → r11.x19 = sretPtr →
      r11.x20 = spF + 0x460#64 → r11.x22 = spF + 0x80#64 → r11.x29 = spF + 0x1c90#64 → SimdCsEq rb0 r11 →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x14ac#64)
        (ctx ∗ regsOwn r11 ∗ StackBelow spF rem ∗ InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
          OptPreKeyIdAt (spF + 0x300#64) .full bundle.preKeyId ∗ PublicKeyAt (spF + 0x298#64) .full basePub ∗
          SessionStructureOwn m.Block (spF + 0x460#64) .full (initPreRegSessionState ourIk bundle basePub sendKp sendRk ck sendCk pqState ctBs) ∗
          PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ m.Heap pa8 sa8 ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x1478#64)
      (ctx ∗ regsOwn rM ∗ StackBelow spF rem ∗ InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        OptPreKeyIdAt (spF + 0x300#64) .full bundle.preKeyId ∗ PublicKeyAt (spF + 0x298#64) .full basePub ∗
        SessionStructureOwn m.Block (spF + 0x460#64) .full (initSd3 ourIk bundle basePub sendKp sendRk ck sendCk pqState ctBs) ∗
        PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ m.Heap pa7 sa7 ∗ Keep) post := by
  have hcode := hrm_ctx_initiate hctx; have hv_up := hpl.no_veneers handshakeInitiateAtom.id 0x1498
  have hv_uk := hpl.no_veneers handshakeInitiateAtom.id 0x14a8
  have _ := hcode; have _ := hsp0; have _ := hf_le; have _ := hrem; have _ := hpa7; have _ := hsa7; have _ := hv_up; have _ := hv_uk; dsimp only
  rw [regs_eq_of_fields rM { rM with sp := rb0.sp - 7408#64, x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x460#64,
                                     x22 := (rb0.sp - 7408#64) + 0x80#64, x29 := (rb0.sp - 7408#64) + 0x1c90#64 }
    (h19 := hx19) (h20 := hx20) (h22 := hx22) (h29 := hx29) (hsp := hsp)]
  refine reaches_apply_sub (optPreKeyIdAt_as_u32_pair ((rb0.sp - 7408#64) + 0x300#64) .full bundle.preKeyId) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨wNone⟩
  refine reaches_apply_sub (preKeyBundleOwn_ids_reg_ik_lens m.Block bundlePtr dqB bundle) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨hbnd_bundle⟩; have _ := hbnd_bundle; dsimp only [InitiateLocals]; sym_steps to 0x1498
  have htv_sec : (0#64 : BitVec 64).toNat < 2 ^ 63 := by decide
  have htv_nsec : (0#32 : BitVec 32).toNat < 1000000000 := by decide
  have _ := htv_sec; have _ := htv_nsec
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  cases hpk : bundle.preKeyId
  on_goal 1 =>
    let curOpk : Option (BitVec 32) := none
    sym_call (hproto.session_state_set_unack_prekey_ok ((rb0.sp - 7408#64) + 0x460#64) ((rb0.sp - 7408#64) + 0x298#64) .full
      (initSd3 ourIk bundle basePub sendKp sendRk ck sendCk pqState ctBs) none bundle.signedPreKeyId basePub 0#64 0#32 pa7 sa7 rfl)
  on_goal 2 =>
    rename_i opkId; let curOpk : Option (BitVec 32) := some opkId
    sym_call (hproto.session_state_set_unack_prekey_ok ((rb0.sp - 7408#64) + 0x460#64) ((rb0.sp - 7408#64) + 0x298#64) .full
      (initSd3 ourIk bundle basePub sendKp sendRk ck sendCk pqState ctBs) (some opkId) bundle.signedPreKeyId basePub 0#64 0#32 pa7 sa7 rfl)
  all_goals
    have hcsUp := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨pa8, sa8, hpa8, hsa8⟩
    have h100_sp := ptsToU64_pair_eq ((rb0.sp - 7408#64) + 0x100#64) bundlePtr 0#64
    sep_rw [Entails.of_eq h100_sp.symm]; sym_steps to 0x14a8
    sym_call (hproto.session_state_set_unack_kyber_ok ((rb0.sp - 7408#64) + 0x460#64)
      { (initSd3 ourIk bundle basePub sendKp sendRk ck sendCk pqState ctBs) with
        pendingPreKey := some { baseKey := basePub.serialize, preKeyId := curOpk,
                                timestamp := 0#64, signedPreKeyId := bundle.signedPreKeyId } }
      { ciphertext := 8#8 :: ctBs, preKeyId := 0xffffffff#32 } bundle.kyberPreKeyId)
    have hcsUk := ‹CalleeSavedPreserved _ _›; sym_bind_regs r11; sep_rw [Entails.of_eq h100_sp]
    refine reaches_apply_sub (sepImp_mp_swap
        (ptsToU32 ((rb0.sp - 7408#64) + 0x300#64) .full (match curOpk with | none => 0#32 | some _ => 1#32) ∗
          ptsToU32 (((rb0.sp - 7408#64) + 0x300#64) + 4#64) .full (match curOpk with | none => wNone | some id => id))
        (OptPreKeyIdAt ((rb0.sp - 7408#64) + 0x300#64) .full curOpk))
      (by dsimp only [curOpk]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_apply_sub (sepImp_mp_swap
        (ptsToU32 (bundlePtr + 0x38#64) dqB bundle.signedPreKeyId ∗ ptsToU32 (bundlePtr + 0x68#64) dqB bundle.kyberPreKeyId ∗
          IdentityKeyAt (bundlePtr + 0x78#64) dqB bundle.identityKey ∗ ptsToU32 (bundlePtr + 0x98#64) dqB bundle.registrationId)
        (PreKeyBundleOwn m.Block bundlePtr dqB bundle)) (by sep_frame; exact Entails.rfl) ?_
    exact Reaches.mono_pre
      (by dsimp only [InitiateLocals, initSd3, initPreRegSessionState, initBuildSessionState, curOpk]; rw [hpk]; sep_perm)
      (hok pa8 sa8 r11 hpa8 hsa8 rfl rfl rfl rfl rfl (simdCsEq_of_cs (simdCsEq_of_cs hsimd hcsUp) hcsUk))

/-! ## 4. Combined Step 4a (`+0x12e8..+0x14ac`): `initiate_step_12e8_to_14ac` -/
set_option maxHeartbeats 400000 in
theorem initiate_step_12e8_to_14ac {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortP Keep : SepProp} {rb0 r9 : MachineRegs} {rem pa6 sa6 : Nat}
    {dqB : Dfrac} {post : BitVec 64 → SepProp}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr ctPtr ctLen : BitVec 64)
    (ctBs sendRk pqState : List (BitVec 8)) (ourIk : IdentityKey) (ourIdSk : PrivateKey)
    (baseKp sendKp : KeyPair) (bundle : PreKeyBundleData) (selfS : Bool) (ck sendCk : ChainKey)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 48 + m.freeStackNeed + pops.callStack ≤ rem) (hsrk32 : sendRk.length = 32)
    (hpa6 : 4 * pops.callPhys ≤ pa6) (hsa6 : 4 * pops.callSlots ≤ sa6)
    (hsp : r9.sp = rb0.sp - 7408#64) (hx19 : r9.x19 = sretPtr)
    (hx20 : r9.x20 = (rb0.sp - 7408#64) + 0x348#64) (hx21 : r9.x21 = (rb0.sp - 7408#64) + 0x388#64)
    (hx24 : r9.x24 = (rb0.sp - 7408#64) + 0x1c40#64) (hx29 : r9.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 r9)
    (hok : ∀ pa8 sa8 (r11 : MachineRegs), let spF := rb0.sp - 7408#64
      pa6 - 4 * pops.callPhys ≤ pa8 → sa6 - 4 * pops.callSlots ≤ sa8 → r11.sp = spF → r11.x19 = sretPtr →
      r11.x20 = spF + 0x460#64 → r11.x22 = spF + 0x80#64 → r11.x29 = spF + 0x1c90#64 → SimdCsEq rb0 r11 →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x14ac#64)
        (ctx ∗ regsOwn r11 ∗ StackBelow spF rem ∗ ptsToUninit spF 0x80 ∗
          InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
          InitiateParams45a m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
          SessionStructureOwn m.Block (spF + 0x460#64) .full
            (initPreRegSessionState ourIk bundle baseKp.publicKey sendKp sendRk ck sendCk pqState ctBs) ∗
          ptsToUninit (spF + 0x5b8#64) 1 ∗ ptsToU8 (spF + 0x5b9#64) .full 1#8 ∗ ptsToUninit (spF + 0x5ba#64) 6 ∗
          ptsToUninit (spF + 0x5c0#64) 24 ∗ ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗
          PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ m.Heap pa8 sa8 ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x12e8#64)
      (ctx ∗ regsOwn r9 ∗ StackBelow spF rem ∗ ptsToUninit spF 0x60 ∗
        ptsToU64 (spF + 0x60#64) .full ctPtr ∗ ptsToU64 (spF + 0x68#64) .full ctLen ∗
        ptsToU64 (spF + 0x70#64) .full (spF + 0x408#64) ∗ ptsToU64 (spF + 0x78#64) .full (spF + 0x3c8#64) ∗
        BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗ InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗ ptsToUninit (spF + 0x5f0#64) 0x2e0 ∗
        ChainKeyAt (spF + 0x8d0#64) .full ck ∗ ptsToUninit (spF + 0x8f4#64) 0x2c ∗
        ChainKeyAt (spF + 0x920#64) .full sendCk ∗ ptsToUninit (spF + 0x944#64) 0x7c ∗
        KeyPairAt (spF + 0x9c0#64) .full sendKp ∗ ptsToUninit (spF + 0xa00#64) 0x5e0 ∗
        ptsToU64 (spF + 0xfe0#64) .full 0#64 ∗ RustVecU8Own m.Block (spF + 0xfe8#64) .full pqState ∗
        ptsToUninit (spF + 0x1000#64) 0xc40 ∗ ptsTo (spF + 0x1c40#64) .full sendRk ∗
        ptsToUninit (spF + 0x1c60#64) 0x30 ∗ PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ m.Heap pa6 sa6 ∗ Keep) post := by
  dsimp only
  refine reaches_apply_sub (params75c_build_keys_lens m (rb0.sp - 7408#64) kpkClonePtr ourIk ourIdSk baseKp bundle selfS) (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (initiate_build_state_12e8_to_1364 (rb0 := rb0) (r9 := r9) (rem := rem) (pa6 := pa6) (sa6 := sa6)
      sretPtr ctPtr ctLen ctBs sendRk pqState ourIk baseKp.publicKey sendKp bundle ck sendCk
      hpl hctx hproto hsp0 hf_le hrem hsrk32 (by omega) (by omega) hsp hx19 hx20 hx21 hx24 hx29 hsimd
      fun pa7 sa7 r10 hpa7 hsa7 hsp10 h19_10 h22_10 h29_10 hsimd10 => ?_)
  refine reaches_apply_sub (sepImp_mp_swap
      (IdentityKeyAt ((rb0.sp - 7408#64) + 0x348#64) .full ourIk ∗ PublicKeyAt ((rb0.sp - 7408#64) + 0x388#64) .full baseKp.publicKey ∗
        IdentityKeyAt ((rb0.sp - 7408#64) + 0x3c8#64) .full bundle.identityKey ∗ PublicKeyAt ((rb0.sp - 7408#64) + 0x408#64) .full bundle.signedPreKeyPublic)
      (InitiateParams75c m (rb0.sp - 7408#64) kpkClonePtr ourIk ourIdSk baseKp bundle selfS)) (by sep_frame; exact Entails.rfl) ?_
  sep_rw [Entails.of_eq (initiateParams75c_to_45a m (rb0.sp - 7408#64) kpkClonePtr ourIk ourIdSk baseKp bundle selfS)]
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (initiate_reloc_1364_to_1478 (rb0 := rb0) (r10 := r10) (rem := rem) sretPtr
      (initSd3 ourIk bundle baseKp.publicKey sendKp sendRk ck sendCk pqState ctBs)
      hpl hctx hproto hsp0 hf_le (by omega) hsp10 h19_10 h22_10 h29_10 hsimd10 fun rM hspM h19M h20M h22M h29M hsimdM => ?_)
  refine reaches_apply_sub (params45a_unack_lens m (rb0.sp - 7408#64) kpkClonePtr ourIk ourIdSk baseKp bundle selfS) (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (initiate_unack_1478_to_14ac (rb0 := rb0) (rM := rM) (rem := rem) (pa7 := pa7) (sa7 := sa7) (dqB := dqB)
      sretPtr remotePtr localPtr sessPtr idPtr bundlePtr ctBs sendRk pqState ourIk baseKp.publicKey sendKp bundle ck sendCk
      hpl hctx hproto hsp0 hf_le (by omega) (by omega) (by omega) hspM h19M h20M h22M h29M hsimdM
      fun pa8 sa8 r11 hpa8 hsa8 hsp11 h19_11 h20_11 h22_11 h29_11 hsimd11 => ?_)
  refine reaches_apply_sub (sepImp_mp_swap
      (OptPreKeyIdAt ((rb0.sp - 7408#64) + 0x300#64) .full bundle.preKeyId ∗ PublicKeyAt ((rb0.sp - 7408#64) + 0x298#64) .full baseKp.publicKey)
      (InitiateParams45a m (rb0.sp - 7408#64) kpkClonePtr ourIk ourIdSk baseKp bundle selfS)) (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre ?_ (hok pa8 sa8 r11 (by omega) (by omega) hsp11 h19_11 h20_11 h22_11 h29_11 hsimd11); sep_perm

end LibsignalBinary.Proofs.Cli.HandshakeInitiate2b4a
