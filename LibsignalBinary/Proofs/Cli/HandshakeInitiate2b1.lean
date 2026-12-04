/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.HandshakeInitiate2a -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3

/-!
# `libsignal_cli_handshake::initiate` Step 1 (`+0x03b4..+0x075c`) (`Cli.HandshakeInitiate2b1`)

Proves ephemeral `baseKp` generation (`+0x03b4..+0x043c`), `get_identity_key_pair` store poll and
unaligned `64`-byte copy (`+0x043c..+0x05e8`), `1568`-byte Kyber pre-key clone, `is_same_account`,
and `InitiateParams75c` staging (`+0x05e8..+0x075c`) for `libsignal_cli_handshake::initiate` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeInitiate2b1

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved AbiSpec AbiCallOk CodeAtomLoaded StackBelow Reaches emp regsOwn ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToU128 ptsToUninit fdCredit fsEntries emp_sepConj sepConj_emp sepConj_comm sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right sepExists sepExists_intro sepExists_elim sepExists_mono sepExists_sepConj_left pure_sepConj_intro_left pure_sepConj_elim_left sepImp sepImp_intro sepImp_mp pers_dup ptsTo_append ptsToUninit_add ptsToUninit_zero)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Common (clampScalarBytes)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30 rdlAllocSpec_frameX16 rdlAllocSpec_frameX30)
open CryptoGames.LibsignalSession (ShaCompress PublicKey PrivateKey KeyPair IdentityKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustBoxSliceOwn PublicKeyAt PrivateKeyAt KeyPairAt IdentityKeyAt IdentityKeyPairAt ProtocolAddressOwn SignalProtocolErrorAnyOwn ProtoSessionData SessionRecordRawOwn)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState coinsDraw coinsDraw_fst_length)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliAddressOwn OptPreKeyIdAt OptPublicKeyAt PreKeyBundleData PreKeyBundleOwn PollReadyUnitResultOwn DirOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (isSameAccountBool privateKeyDerivePubBytesSpec_frameX16 privateKeyDerivePubBytesSpec_frameX30 identityKeyIsSameAccountSpec_frameX16 identityKeyIsSameAccountSpec_frameX30)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (x25519Drop32CallSpec_frameX16 x25519Drop32CallSpec_frameX30)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (identityStoreVtAtom getIdentityKeyPairFutVtAtom cliAddressOwn_to_protocolAddressOwn protocolAddressOwn_to_cliAddressOwn DynFutureVtableLoaded noopRetSpec noopRetSpec_frameX16 noopRetSpec_frameX30 DirValidRead idKeyPairFileBytes evalGetIdentityKeyPair PollReadyIdentityKeyPairResultOwn BoxedFuture16SelfOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (getIdentityKeyPairSpec getIdentityKeyPairPollSpec boxed16SelfTraitSpec_frameX16 boxed16SelfTraitSpec_frameX30)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps CliExtStoresSpqr)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges)
open LibsignalBinary.Proofs.Cli.HandshakeBase (handshakeInitiateAtom hrm_ctx_initiate hrm_memcpy_uninit_ok reaches_contradict_false)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (reaches_strip_alloc_pure)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (SimdCsEq simdCsEq_upd pure_eq_emp ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 dealloc_no_refund_in_hrm_ctx reaches_merge_uninit)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (SavedRegs96 split_ptsTo_word64 split_ptsTo_word128 reaches_materialize_uninit reaches_blr_call relocHead_speAny)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (reaches_forget_ptsTo_len reaches_forget_u64 reaches_forget_u8)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16 ptsToU128_pair_eq reaches_apply_sub)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate0 (initKeyPairFromRaw32 coinsFillUninitDropSpec_frameX16 coinsFillUninitDropSpec_frameX30 hrm_coins_fill_uninit_drop_ok clampScalar_toList_eq reaches_forget_boxed16Self InitiateLocals InitiateWakerSlots)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate1 (regs_eq_of_fields simdCsEq_of_cs reaches_pers_extract reaches_clean_ctx sepImp_mp_swap split_ptsTo_word128_dq publicKeyAt_as_wwq split_ptsTo_40_5x64 pack_leBytes64_5 split_ptsTo_48_6x64)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate2a (vt_slot_get_id_kp drop_min_length_eq clampScalarBytes_split32 clamp_bfxil_u8 clamp_and_f8_u8 optPreKeyIdAt_reloc_u64 InitiateParams75c reaches_forget_optPreKeyId reaches_forget_keyPair reaches_forget_idKeyPair reaches_forget_pubKey initiate_err_1570)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  coinsFillUninitDropSpec_frameX16 coinsFillUninitDropSpec_frameX30
  privateKeyDerivePubBytesSpec_frameX16 privateKeyDerivePubBytesSpec_frameX30
  identityKeyIsSameAccountSpec_frameX16 identityKeyIsSameAccountSpec_frameX30
  x25519Drop32CallSpec_frameX16 x25519Drop32CallSpec_frameX30
  boxed16SelfTraitSpec_frameX16 boxed16SelfTraitSpec_frameX30
  noopRetSpec_frameX16 noopRetSpec_frameX30
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16

/-! ## 1. `PreKeyBundleOwn` Lenses & Unaligned Byte-Slice Splitters -/

@[local simp] private theorem readSlice_leBytes64_pair (a b : BitVec 64) :
    Carbon.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := rfl

@[local simp] private theorem word64_leBytes64_pair_0 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = a := by simp

@[local simp] private theorem word64_leBytes64_pair_8 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 8 = b := by simp

@[local simp] private theorem readSlice_leBytes64_pair_8 (a b : BitVec 64) :
    Carbon.Pure.readSlice (leBytes64 a ++ leBytes64 b) 8 8 = leBytes64 b := rfl

@[local simp] private theorem readSlice_4_0_4 (b0 b1 b2 b3 : BitVec 8) :
    Carbon.Pure.readSlice [b0, b1, b2, b3] 0 4 = [b0, b1, b2, b3] := rfl
@[local simp] private theorem readSlice_7_0_4 (b0 b1 b2 b3 b4 b5 b6 : BitVec 8) :
    Carbon.Pure.readSlice [b0, b1, b2, b3, b4, b5, b6] 0 4 = [b0, b1, b2, b3] := rfl
@[local simp] private theorem writeSlice_7_0 (u0 u1 u2 u3 u4 u5 u6 b0 b1 b2 b3 : BitVec 8) :
    Carbon.Pure.writeSlice [u0, u1, u2, u3, u4, u5, u6] 0 [b0, b1, b2, b3] = [b0, b1, b2, b3, u4, u5, u6] := rfl
@[local simp] private theorem writeSlice_7_3 (u0 u1 u2 u3 u4 u5 u6 b0 b1 b2 b3 : BitVec 8) :
    Carbon.Pure.writeSlice [u0, u1, u2, u3, u4, u5, u6] 3 [b0, b1, b2, b3] = [u0, u1, u2, b0, b1, b2, b3] := rfl

@[local simp] private theorem leBytes32_word32_4 (x0 x1 x2 x3 : BitVec 8) :
    leBytes32 (word32OfBytesLE [x0, x1, x2, x3] 0) = [x0, x1, x2, x3] :=
  Carbon.Pure.leBytes32_word32OfBytesLE (xs := [x0, x1, x2, x3]) (off := 0) (by simp)

private theorem getD_of_drop_cons {bs rest : List (BitVec 8)} {k : Nat} {b d : BitVec 8} (h : bs.drop k = b :: rest) :
    bs.getD k d = b := by
  rw [List.getD_eq_getElem?_getD, show bs[k]? = (bs.drop k)[0]? by simp [List.getElem?_drop], h]; rfl

private theorem fold_initKeyPairFromRaw32 (p : BitVec 64) {raw : List (BitVec 8)} (h32 : raw.length = 32)
    (hp : p.toNat + 64 ≤ 2 ^ 64) :
    (ptsTo p .full (CryptoGames.RFC7748.x25519Pubkey (clampScalarBytes raw)) ∗ ptsTo (p + 32#64) .full (clampScalarBytes raw)) ⊢
    KeyPairAt p .full (initKeyPairFromRaw32 raw h32) := by
  have hp1 : (initKeyPairFromRaw32 raw h32).publicKey.bytes.toList = CryptoGames.RFC7748.x25519Pubkey (clampScalarBytes raw) :=
    congrArg CryptoGames.RFC7748.x25519Pubkey (clampScalar_toList_eq h32)
  have hp2 : (initKeyPairFromRaw32 raw h32).privateKey.bytes.toList = clampScalarBytes raw := clampScalar_toList_eq h32
  dsimp only [KeyPairAt, PublicKeyAt, PrivateKeyAt]
  rw [hp1, hp2, pure_eq_emp hp, pure_eq_emp (by omega), pure_eq_emp (by bv_omega)]
  simp only [emp_sepConj]; exact Entails.rfl

theorem preKeyBundle_spk_preKeyId (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac) (b : PreKeyBundleData) :
    PreKeyBundleOwn block ptr dq b ⊢
      (PublicKeyAt (ptr + 0x18#64) dq b.signedPreKeyPublic ∗ OptPreKeyIdAt (ptr + 0x70#64) dq b.preKeyId) ∗
      ((PublicKeyAt (ptr + 0x18#64) dq b.signedPreKeyPublic ∗ OptPreKeyIdAt (ptr + 0x70#64) dq b.preKeyId) -∗
        PreKeyBundleOwn block ptr dq b) := by
  unfold PreKeyBundleOwn
  refine sepExists_elim fun p1 => sepExists_elim fun p2 => sepExists_elim fun p3 => pure_sepConj_elim_left fun hp => ?_
  refine Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_mono_right _ (sepImp_intro ?_))
  refine Entails.trans ?_ (sepExists_intro _ p1); refine Entails.trans ?_ (sepExists_intro _ p2); refine Entails.trans ?_ (sepExists_intro _ p3)
  rw [pure_eq_emp hp, emp_sepConj]; sep_perm

theorem preKeyBundle_ik_kpk (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac) (b : PreKeyBundleData) :
    PreKeyBundleOwn block ptr dq b ⊢
      (RustBoxSliceOwn block (ptr + 0x58#64) dq b.kyberPreKeyPublicRaw ∗ IdentityKeyAt (ptr + 0x78#64) dq b.identityKey) ∗
      ((RustBoxSliceOwn block (ptr + 0x58#64) dq b.kyberPreKeyPublicRaw ∗ IdentityKeyAt (ptr + 0x78#64) dq b.identityKey) -∗
        PreKeyBundleOwn block ptr dq b) := by
  unfold PreKeyBundleOwn
  refine sepExists_elim fun p1 => sepExists_elim fun p2 => sepExists_elim fun p3 => pure_sepConj_elim_left fun hp => ?_
  refine Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_mono_right _ (sepImp_intro ?_))
  refine Entails.trans ?_ (sepExists_intro _ p1); refine Entails.trans ?_ (sepExists_intro _ p2); refine Entails.trans ?_ (sepExists_intro _ p3)
  rw [pure_eq_emp hp, emp_sepConj]; sep_perm

theorem preKeyBundle_opk (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac) (b : PreKeyBundleData) :
    PreKeyBundleOwn block ptr dq b ⊢
      OptPublicKeyAt (ptr + 0x9c#64) dq b.preKeyPublic ∗
      (OptPublicKeyAt (ptr + 0x9c#64) dq b.preKeyPublic -∗ PreKeyBundleOwn block ptr dq b) := by
  unfold PreKeyBundleOwn
  refine sepExists_elim fun p1 => sepExists_elim fun p2 => sepExists_elim fun p3 => pure_sepConj_elim_left fun hp => ?_
  refine Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_mono_right _ (sepImp_intro ?_))
  refine Entails.trans ?_ (sepExists_intro _ p1); refine Entails.trans ?_ (sepExists_intro _ p2); refine Entails.trans ?_ (sepExists_intro _ p3)
  rw [pure_eq_emp hp, emp_sepConj]; sep_perm

theorem rustBoxSlice_1568_lens (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac)
    {bs : List (BitVec 8)} (hlen : bs.length = 1568) :
    RustBoxSliceOwn block ptr dq bs ⊢ ∃ₛ bufPtr : BitVec 64,
      ⌜bufPtr ≠ 0#64 ∧ bufPtr.toNat + 1568 ≤ 2 ^ 64⌝ ∗
      ptsToU64 ptr dq bufPtr ∗ ptsToU64 (ptr + 8#64) dq 1568#64 ∗ ptsTo bufPtr dq bs ∗
      ((ptsToU64 ptr dq bufPtr ∗ ptsToU64 (ptr + 8#64) dq 1568#64 ∗ ptsTo bufPtr dq bs) -∗
        RustBoxSliceOwn block ptr dq bs) := by
  unfold RustBoxSliceOwn; refine sepExists_elim fun bufPtr => pure_sepConj_elim_left fun ⟨hp16, _, hne, hbnd⟩ => ?_
  simp only [hlen, show (1568 = 0) = False by decide, ↓reduceIte] at hbnd ⊢
  refine Entails.trans ?_ (sepExists_intro _ bufPtr); rw [pure_eq_emp ⟨hne, hbnd⟩, emp_sepConj]
  let Extra := if dq = .full then block bufPtr 1568 else emp
  refine Entails.trans (by dsimp only [Extra]; sep_perm : _ ⊢ ptsToU64 ptr dq bufPtr ∗ ptsToU64 (ptr + 8#64) dq 1568#64 ∗ ptsTo bufPtr dq bs ∗ Extra)
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))))
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  rw [pure_eq_emp ⟨hp16, by decide, hne, hbnd⟩, emp_sepConj]; dsimp only [Extra]; sep_perm

theorem split_ptsTo_32_opk (p : BitVec 64) (dq : Dfrac) {bs : List (BitVec 8)} (hl : bs.length = 32) :
    ptsTo p dq bs = (ptsToU32 p dq (word32OfBytesLE bs 0) ∗
        ptsToU16 (p + 4#64) dq (word16OfBytesLE (bs.drop 4) 0) ∗ ptsToU8 (p + 6#64) dq (bs.getD 6 0#8) ∗
        ptsToU64 (p + 7#64) dq (word64OfBytesLE (bs.drop 7) 0) ∗ ptsToU128 (p + 15#64) dq (word128OfBytesLE (bs.drop 15) 0) ∗
        ptsToU8 (p + 31#64) dq (bs.getD 31 0#8)) := by
  have e4 : leBytes32 (word32OfBytesLE bs 0) = bs.take 4 := by
    simpa only [List.drop_zero] using Carbon.Pure.leBytes32_word32OfBytesLE (xs := bs) (off := 0) (by omega)
  have e2 : leBytes16 (word16OfBytesLE (bs.drop 4) 0) = (bs.drop 4).take 2 := by
    simpa only [List.drop_zero] using Carbon.Pure.leBytes16_word16OfBytesLE (xs := bs.drop 4) (off := 0) (by simp [hl])
  have e8 : leBytes64 (word64OfBytesLE (bs.drop 7) 0) = (bs.drop 7).take 8 := by
    simpa only [List.drop_zero] using Carbon.Pure.leBytes64_word64OfBytesLE (xs := bs.drop 7) (off := 0) (by simp [hl])
  have e16 : leBytes128 (word128OfBytesLE (bs.drop 15) 0) = (bs.drop 15).take 16 := by
    simpa only [List.drop_zero] using Carbon.Pure.leBytes128_word128OfBytesLE (xs := bs.drop 15) (off := 0) (by simp [hl])
  have e1a : [bs.getD 6 0#8] = (bs.drop 6).take 1 := by
    rcases h6 : bs.drop 6 with _ | ⟨b6, _⟩; · exfalso; simpa [hl] using congrArg List.length h6
    rw [getD_of_drop_cons h6]; rfl
  have e1b : [bs.getD 31 0#8] = bs.drop 31 := by
    rcases h31 : bs.drop 31 with _ | ⟨b31, rest⟩; · exfalso; simpa [hl] using congrArg List.length h31
    have hr0 : rest = [] := by simpa [hl] using congrArg List.length h31
    rw [getD_of_drop_cons h31, hr0]
  dsimp only [ptsToU32, ptsToU16, ptsToU8, ptsToU64, ptsToU128]; rw [e4, e2, e1a, e8, e16, e1b]
  have a5 := (ptsTo_append (addr := p + 15#64) (dq := dq) (bs1 := (bs.drop 15).take 16) (bs2 := bs.drop 31) (by simp [hl])).symm
  rw [show BitVec.ofNat 64 ((bs.drop 15).take 16).length = 16#64 by simp [hl], show (p + 15#64) + 16#64 = p + 31#64 by bv_omega,
    show (bs.drop 15).take 16 ++ bs.drop 31 = bs.drop 15 by simpa [List.drop_drop] using List.take_append_drop 16 (bs.drop 15)] at a5
  have a4 := (ptsTo_append (addr := p + 7#64) (dq := dq) (bs1 := (bs.drop 7).take 8) (bs2 := bs.drop 15) (by simp [hl])).symm
  rw [show BitVec.ofNat 64 ((bs.drop 7).take 8).length = 8#64 by simp [hl], show (p + 7#64) + 8#64 = p + 15#64 by bv_omega,
    show (bs.drop 7).take 8 ++ bs.drop 15 = bs.drop 7 by simpa [List.drop_drop] using List.take_append_drop 8 (bs.drop 7)] at a4
  have a3 := (ptsTo_append (addr := p + 6#64) (dq := dq) (bs1 := (bs.drop 6).take 1) (bs2 := bs.drop 7) (by simp [hl])).symm
  rw [show BitVec.ofNat 64 ((bs.drop 6).take 1).length = 1#64 by simp [hl], show (p + 6#64) + 1#64 = p + 7#64 by bv_omega,
    show (bs.drop 6).take 1 ++ bs.drop 7 = bs.drop 6 by simpa [List.drop_drop] using List.take_append_drop 1 (bs.drop 6)] at a3
  have a2 := (ptsTo_append (addr := p + 4#64) (dq := dq) (bs1 := (bs.drop 4).take 2) (bs2 := bs.drop 6) (by simp [hl])).symm
  rw [show BitVec.ofNat 64 ((bs.drop 4).take 2).length = 2#64 by simp [hl], show (p + 4#64) + 2#64 = p + 6#64 by bv_omega,
    show (bs.drop 4).take 2 ++ bs.drop 6 = bs.drop 4 by simpa [List.drop_drop] using List.take_append_drop 2 (bs.drop 4)] at a2
  have a1 := (ptsTo_append (addr := p) (dq := dq) (bs1 := bs.take 4) (bs2 := bs.drop 4) (by simp [hl])).symm
  rw [show BitVec.ofNat 64 (bs.take 4).length = 4#64 by simp [hl], List.take_append_drop] at a1
  rw [a5, a4, a3, a2, a1]

theorem join_ptsTo_32_opk (p : BitVec 64) (pk : PublicKey) (hp0 : (p - 1#64).toNat + 33 ≤ 2 ^ 64) :
    (ptsToU8 (p - 1#64) .full 1#8 ∗
      ptsToU32 p .full (word32OfBytesLE pk.bytes.toList 0) ∗ ptsToU16 (p + 4#64) .full (word16OfBytesLE (pk.bytes.toList.drop 4) 0) ∗
      ptsToU8 (p + 6#64) .full (pk.bytes.toList.getD 6 0#8) ∗ ptsToU64 (p + 7#64) .full (word64OfBytesLE (pk.bytes.toList.drop 7) 0) ∗
      ptsToU128 (p + 15#64) .full (word128OfBytesLE (pk.bytes.toList.drop 15) 0) ∗ ptsToU8 (p + 31#64) .full (pk.bytes.toList.getD 31 0#8)) ⊢
      OptPublicKeyAt (p - 1#64) .full (some pk) := by
  dsimp only [OptPublicKeyAt, PublicKeyAt]; have hp : p.toNat + 32 ≤ 2 ^ 64 := by bv_omega
  rw [show (p - 1#64) + 1#64 = p by bv_omega, pure_eq_emp hp0, emp_sepConj, pure_eq_emp hp, emp_sepConj,
    split_ptsTo_32_opk p .full (bs := pk.bytes.toList) pk.bytes.2]; sep_perm

theorem repack_48_32_16 {bs32 bs16 : List (BitVec 8)} (h32 : bs32.length = 32) (h16 : bs16.length = 16) :
    let bs48 := bs32 ++ bs16
    (leBytes64 (word64OfBytesLE bs48 0) ++ leBytes64 (word64OfBytesLE (bs48.drop 8) 0)) ++
      (leBytes64 (word64OfBytesLE (bs48.drop 16) 0) ++ leBytes64 (word64OfBytesLE (bs48.drop 24) 0)) = bs32 ∧
    leBytes64 (word64OfBytesLE (bs48.drop 32) 0) ++ leBytes64 (word64OfBytesLE (bs48.drop 40) 0) = bs16 := by
  intro bs48
  have w0 : leBytes64 (word64OfBytesLE bs48 0) = bs32.take 8 := by
    rw [Carbon.Pure.leBytes64_word64OfBytesLE (by simp [bs48, h32, h16]), List.drop_zero,
      List.take_append_of_le_length (by omega)]
  have w1 : leBytes64 (word64OfBytesLE (bs48.drop 8) 0) = (bs32.drop 8).take 8 := by
    rw [Carbon.Pure.leBytes64_word64OfBytesLE (by simp [bs48, h32, h16]), List.drop_zero,
      List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp [h32])]
  have w2 : leBytes64 (word64OfBytesLE (bs48.drop 16) 0) = (bs32.drop 16).take 8 := by
    rw [Carbon.Pure.leBytes64_word64OfBytesLE (by simp [bs48, h32, h16]), List.drop_zero,
      List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp [h32])]
  have w3 : leBytes64 (word64OfBytesLE (bs48.drop 24) 0) = bs32.drop 24 := by
    rw [Carbon.Pure.leBytes64_word64OfBytesLE (by simp [bs48, h32, h16]), List.drop_zero,
      List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp [h32]),
      List.take_of_length_le (by simp [h32])]
  have hdrop32 : bs48.drop 32 = bs16 := by simp [bs48, h32]
  have w4 : leBytes64 (word64OfBytesLE (bs48.drop 32) 0) = bs16.take 8 := by
    rw [hdrop32, Carbon.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero]
  have w5 : leBytes64 (word64OfBytesLE (bs48.drop 40) 0) = bs16.drop 8 := by
    have hd40 : bs48.drop 40 = bs16.drop 8 := by rw [show (40 : Nat) = 32 + 8 from rfl, ← List.drop_drop, hdrop32]
    rw [hd40, Carbon.Pure.leBytes64_word64OfBytesLE (by simp [h16]), List.drop_zero, List.take_of_length_le (by simp [h16])]
  refine ⟨?_, by rw [w4, w5, List.take_append_drop]⟩
  rw [w0, w1, w2, w3]
  have t2 : (bs32.drop 16).take 8 ++ bs32.drop 24 = bs32.drop 16 := by simpa [List.drop_drop] using List.take_append_drop 8 (bs32.drop 16)
  have t1 : (bs32.drop 8).take 8 ++ bs32.drop 16 = bs32.drop 8 := by simpa [List.drop_drop] using List.take_append_drop 8 (bs32.drop 8)
  rw [t2, List.append_assoc, t1, List.take_append_drop]

theorem split_idKp_poll_some (sret dst : BitVec 64) (ourIk : IdentityKey) (ourIdSk : PrivateKey)
    (hdst : dst.toNat + 64 ≤ 2 ^ 64) :
    ∃ a0 a1 a2 a3 a4 a5 a6 : BitVec 8, ∃ ikTail25 skHead7 mid16 : List (BitVec 8), ∃ w55 : BitVec 64, ∃ a63 : BitVec 8,
      ikTail25.length = 25 ∧ skHead7.length = 7 ∧ mid16.length = 16 ∧
      ((ptsToU8 sret .full 0#8 ∗ IdentityKeyPairAt (sret + 1#64) .full ourIk ourIdSk) ⊢
        ptsTo sret .full [0#8, a0, a1, a2, a3, a4, a5, a6] ∗ ptsTo (sret + 8#64) .full ((ikTail25 ++ skHead7) ++ mid16) ∗
        ptsToU64 (sret + 0x38#64) .full w55 ∗ ptsToU8 (sret + 0x40#64) .full a63) ∧
      ((ptsTo dst .full [a0, a1, a2, a3, a4, a5, a6] ∗ ptsTo (dst + 7#64) .full (ikTail25 ++ skHead7)) ⊢
        PublicKeyAt dst .full ourIk.publicKey ∗ ptsTo (dst + 32#64) .full skHead7) ∧ ((ptsTo (dst + 32#64) .full skHead7 ∗ ptsTo (dst + 39#64) .full mid16 ∗
          ptsToU64 (dst + 55#64) .full w55 ∗ ptsToU8 (dst + 63#64) .full a63) ⊢ PrivateKeyAt (dst + 32#64) .full ourIdSk) := by
  have hik32 : ourIk.publicKey.bytes.toList.length = 32 := ourIk.publicKey.bytes.2
  have hsk32 : ourIdSk.bytes.toList.length = 32 := ourIdSk.bytes.2
  rcases h_ik : ourIk.publicKey.bytes.toList with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, ikTail25⟩⟩⟩⟩⟩⟩⟩
    <;> try (exfalso; rw [h_ik] at hik32; simp at hik32; done)
  have hl25 : ikTail25.length = 25 := by rw [h_ik] at hik32; simp at hik32; omega
  let skBs := ourIdSk.bytes.toList; let skHead7 := skBs.take 7; let mid16 := (skBs.drop 7).take 16
  let w55 := word64OfBytesLE (skBs.drop 23) 0; let a63 := skBs.getD 31 0#8
  have hl7 : skHead7.length = 7 := by simp [skHead7, skBs, hsk32]
  have hl16 : mid16.length = 16 := by simp [mid16, skBs, hsk32]
  have hw55 : leBytes64 w55 = (skBs.drop 23).take 8 := by
    simpa only [List.drop_zero] using Carbon.Pure.leBytes64_word64OfBytesLE (xs := skBs.drop 23) (off := 0) (by simp [skBs, hsk32])
  have ha63 : [a63] = skBs.drop 31 := by
    rcases h31 : skBs.drop 31 with _ | ⟨b31, rest⟩; · exfalso; simpa [skBs, hsk32] using congrArg List.length h31
    have hr0 : rest = [] := by simpa [skBs, hsk32] using congrArg List.length h31
    dsimp only [a63]; rw [getD_of_drop_cons h31, hr0]
  have hsk_eq : skHead7 ++ mid16 ++ leBytes64 w55 ++ [a63] = skBs := by
    rw [hw55, ha63]
    have t3 : (skBs.drop 23).take 8 ++ skBs.drop 31 = skBs.drop 23 := by simpa [List.drop_drop] using List.take_append_drop 8 (skBs.drop 23)
    have t2 : mid16 ++ skBs.drop 23 = skBs.drop 7 := by simpa [mid16, List.drop_drop] using List.take_append_drop 16 (skBs.drop 7)
    simp only [List.append_assoc, t3, t2, skHead7, List.take_append_drop]
  refine ⟨a0, a1, a2, a3, a4, a5, a6, ikTail25, skHead7, mid16, w55, a63, hl25, hl7, hl16, ?_, ?_, ?_⟩
  · dsimp only [IdentityKeyPairAt, IdentityKeyAt, KeyPairAt, PublicKeyAt, PrivateKeyAt]
    refine Entails.trans (by sep_perm : _ ⊢ ⌜(sret + 1#64).toNat + 64 ≤ 2 ^ 64⌝ ∗ (⌜(sret + 1#64).toNat + 32 ≤ 2 ^ 64⌝ ∗ (⌜((sret + 1#64) + 32#64).toNat + 32 ≤ 2 ^ 64⌝ ∗ (ptsToU8 sret .full 0#8 ∗ ptsTo (sret + 1#64) .full ourIk.publicKey.bytes.toList ∗ ptsTo ((sret + 1#64) + 32#64) .full ourIdSk.bytes.toList))))
      (pure_sepConj_elim_left fun _ => pure_sepConj_elim_left fun _ => pure_sepConj_elim_left fun _ => ?_)
    change (ptsTo sret .full [0#8] ∗ ptsTo (sret + 1#64) .full ourIk.publicKey.bytes.toList ∗ ptsTo ((sret + 1#64) + 32#64) .full skBs) ⊢ _
    rw [h_ik, show (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: ikTail25) = [a0, a1, a2, a3, a4, a5, a6] ++ ikTail25 from rfl, ← hsk_eq]
    have j1 := (ptsTo_append (addr := sret + 1#64) (dq := .full) (bs1 := [a0, a1, a2, a3, a4, a5, a6] ++ ikTail25)
      (bs2 := skHead7 ++ mid16 ++ leBytes64 w55 ++ [a63]) (by simp [hl25, hl7, hl16])).symm
    rw [show BitVec.ofNat 64 ([a0, a1, a2, a3, a4, a5, a6] ++ ikTail25).length = 32#64 by simp [hl25]] at j1
    have j0 := (ptsTo_append (addr := sret) (dq := .full) (bs1 := [0#8])
      (bs2 := ([a0, a1, a2, a3, a4, a5, a6] ++ ikTail25) ++ (skHead7 ++ mid16 ++ leBytes64 w55 ++ [a63])) (by simp [hl25, hl7, hl16])).symm
    rw [show BitVec.ofNat 64 ([0#8] : List (BitVec 8)).length = 1#64 from rfl] at j0
    have s1 := ptsTo_append (addr := sret) (dq := .full) (bs1 := [0#8, a0, a1, a2, a3, a4, a5, a6])
      (bs2 := ((ikTail25 ++ skHead7) ++ mid16) ++ (leBytes64 w55 ++ [a63])) (by simp [hl25, hl7, hl16])
    rw [show BitVec.ofNat 64 ([0#8, a0, a1, a2, a3, a4, a5, a6] : List (BitVec 8)).length = 8#64 from rfl] at s1
    have s2 := ptsTo_append (addr := sret + 8#64) (dq := .full) (bs1 := (ikTail25 ++ skHead7) ++ mid16) (bs2 := leBytes64 w55 ++ [a63]) (by simp [hl25, hl7, hl16])
    rw [show BitVec.ofNat 64 ((ikTail25 ++ skHead7) ++ mid16).length = 48#64 by simp [hl25, hl7, hl16],
      show (sret + 8#64) + 48#64 = sret + 0x38#64 by bv_omega] at s2
    have s3 := ptsTo_append (addr := sret + 0x38#64) (dq := .full) (bs1 := leBytes64 w55) (bs2 := [a63]) (by simp)
    rw [show BitVec.ofNat 64 (leBytes64 w55).length = 8#64 from rfl, show (sret + 0x38#64) + 8#64 = sret + 0x40#64 by bv_omega] at s3
    dsimp only [ptsToU64, ptsToU8]
    have hlist_eq : [0#8] ++ (([a0, a1, a2, a3, a4, a5, a6] ++ ikTail25) ++ (skHead7 ++ mid16 ++ leBytes64 w55 ++ [a63])) =
        [0#8, a0, a1, a2, a3, a4, a5, a6] ++ (((ikTail25 ++ skHead7) ++ mid16) ++ (leBytes64 w55 ++ [a63])) := by simp [List.append_assoc]
    rw [j1, j0, hlist_eq, s1, s2, s3]; sep_perm
  · dsimp only [PublicKeyAt]; have hdst32 : dst.toNat + 32 ≤ 2 ^ 64 := by omega
    rw [pure_eq_emp hdst32, emp_sepConj, h_ik]
    have j := (ptsTo_append (addr := dst) (dq := .full) (bs1 := [a0, a1, a2, a3, a4, a5, a6]) (bs2 := ikTail25 ++ skHead7) (by simp [hl25, hl7])).symm
    have s := ptsTo_append (addr := dst) (dq := .full) (bs1 := [a0, a1, a2, a3, a4, a5, a6] ++ ikTail25) (bs2 := skHead7) (by simp [hl25, hl7])
    rw [show BitVec.ofNat 64 ([a0, a1, a2, a3, a4, a5, a6] : List (BitVec 8)).length = 7#64 from rfl] at j
    rw [show BitVec.ofNat 64 ([a0, a1, a2, a3, a4, a5, a6] ++ ikTail25).length = 32#64 by simp [hl25]] at s
    rw [j, ← List.append_assoc, s]; exact Entails.rfl
  · dsimp only [PrivateKeyAt, ptsToU64, ptsToU8]; have hdst32 : (dst + 32#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
    rw [pure_eq_emp hdst32, emp_sepConj]; change _ ⊢ ptsTo (dst + 32#64) .full skBs; rw [← hsk_eq]
    have j3 := (ptsTo_append (addr := dst + 55#64) (dq := .full) (bs1 := leBytes64 w55) (bs2 := [a63]) (by simp)).symm
    rw [show BitVec.ofNat 64 (leBytes64 w55).length = 8#64 from rfl, show (dst + 55#64) + 8#64 = dst + 63#64 by bv_omega] at j3
    have j2 := (ptsTo_append (addr := dst + 39#64) (dq := .full) (bs1 := mid16) (bs2 := leBytes64 w55 ++ [a63]) (by simp [hl16])).symm
    rw [show BitVec.ofNat 64 mid16.length = 16#64 by simp [hl16], show (dst + 39#64) + 16#64 = dst + 55#64 by bv_omega] at j2
    have j1 := (ptsTo_append (addr := dst + 32#64) (dq := .full) (bs1 := skHead7) (bs2 := mid16 ++ (leBytes64 w55 ++ [a63])) (by simp [hl7, hl16])).symm
    rw [show BitVec.ofNat 64 skHead7.length = 7#64 by simp [hl7], show (dst + 32#64) + 7#64 = dst + 39#64 by bv_omega] at j1
    rw [j3, j2, j1]; simp only [List.append_assoc]; exact Entails.rfl

private theorem reaches_opt_drop_560 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P Frame : SepProp} [SepPersistent ctx] {rb : MachineRegs} {dropFn : BitVec 64} {rem : Nat}
    {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hdrop : AbiCallOk onExit dropFn ctx noopRetSpec)
    (hsp : rb.sp.toNat % 16 = 0) (hx8 : rb.x8 = dropFn)
    (hpre : P ⊢ ctx ∗ regsOwn rb ∗ StackBelow rb.sp rem ∗ Frame)
    (hcont : ∀ rb', CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x56c#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp rem ∗ Frame) post) :
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x560#64) P post := by
  have hcode := hrm_ctx_initiate hctx; have _ := hcode; refine Reaches.mono_pre hpre ?_
  rw [regs_eq_of_fields rb { rb with x8 := dropFn } (h8 := hx8)]; sym_branch hdz
  · sym_bind_regs r0
    exact hcont r0 { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl, d8_eq := rfl, d9_eq := rfl, d10_eq := rfl, d11_eq := rfl, d12_eq := rfl, d13_eq := rfl, d14_eq := rfl, d15_eq := rfl }
  · sym_steps; sym_step; sym_bind_regs rC
    have hcs0 : CalleeSavedPreserved rb rC := { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl, d8_eq := rfl, d9_eq := rfl, d10_eq := rfl, d11_eq := rfl, d12_eq := rfl, d13_eq := rfl, d14_eq := rfl, d15_eq := rfl }
    exact reaches_blr_call (Frame := Frame) (rb := rC) (cap := rem)
      (nextPc := pl.atomAddr handshakeInitiateAtom.id + 0x56c#64) hdrop hsp rfl (Nat.zero_le rem)
      (by dsimp only [noopRetSpec]; rw [show rC.sp = rb.sp from rfl, emp_sepConj]; sep_perm)
      fun rb' hcs => Reaches.mono_pre (by dsimp only [noopRetSpec]; rw [show rC.sp = rb.sp from rfl, emp_sepConj]; sep_perm)
        (hcont rb' (CalleeSavedPreserved.trans hcs0 hcs))

/-! ## 2. Step 1a: Ephemeral `baseKp` Generation (`+0x03b4..+0x043c`) -/

set_option maxHeartbeats 400000 in
theorem initiate_base_kp_3b4_to_43c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {abortP : SepProp}
    {rb0 r1 : MachineRegs} {rem : Nat} {post : BitVec 64 → SepProp}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr : BitVec 64)
    {dqB dqTape : Dfrac} (bundle : PreKeyBundleData) (tape0 : List (BitVec 8)) {Keep : SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (_hsp0 : rb0.sp.toNat % 16 = 0) (_hf_le : 7408 ≤ rb0.sp.toNat) (hrem : 128 + pops.callStack ≤ rem)
    (hsp : r1.sp = rb0.sp - 7408#64) (hx0 : r1.x0 = (rb0.sp - 7408#64) + 0x1600#64)
    (hx1 : r1.x1 = 32#64) (hx19 : r1.x19 = sretPtr)
    (hx21 : r1.x21 = (rb0.sp - 7408#64) + 0x298#64) (hx23 : r1.x23 = (rb0.sp - 7408#64) + 0x80#64)
    (hx29 : r1.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 r1)
    (hk : ∀ (r2 : MachineRegs),
      let spF := rb0.sp - 7408#64
      let baseKp := initKeyPairFromRaw32 (coinsDraw tape0 32).1 (coinsDraw_fst_length tape0 32)
      let np1 := nextPtr + BitVec.ofNat 64 (min tape0.length 32)
      let tape1 := tape0.drop 32
      r2.sp = spF → r2.x0 = idPtr → r2.x8 = pl.atomAddr identityStoreVtAtom.id →
      r2.x19 = sretPtr → r2.x20 = spF + 0x8b0#64 → r2.x21 = spF + 0x298#64 →
      r2.x23 = spF + 0x80#64 → r2.x29 = spF + 0x1c90#64 → SimdCsEq rb0 r2 →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x43c#64)
        (ctx ∗ regsOwn r2 ∗ StackBelow spF rem ∗
          InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗ KeyPairAt (spF + 0x298#64) .full baseKp ∗
          PublicKeyAt (spF + 0x2d8#64) .full bundle.signedPreKeyPublic ∗
          ptsToU64 (spF + 0x2f8#64) .full (bundlePtr + 0x58#64) ∗ OptPreKeyIdAt (spF + 0x300#64) .full bundle.preKeyId ∗
          ptsToUninit (spF + 0x308#64) 0x2d0 ∗ ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗
          PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
          CoinsState pl dqTape np1 tape1 ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x3b4#64)
      (ctx ∗ regsOwn r1 ∗ StackBelow spF rem ∗
        InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        ptsToUninit (spF + 0x298#64) 0x340 ∗ ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗ PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
        CoinsState pl dqTape nextPtr tape0 ∗ Keep) post := by
  have hcode := hrm_ctx_initiate hctx; have hv1 := hpl.no_veneers handshakeInitiateAtom.id 0x3b4
  have hv2 := hpl.no_veneers handshakeInitiateAtom.id 0x3f0; have hv3 := hpl.no_veneers handshakeInitiateAtom.id 0x408
  have _ := hcode; have _ := hrem; have _ := hv1; have _ := hv2; have _ := hv3; intro spF; have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h298_64 : (spF + 0x298#64).toNat + 64 ≤ 2 ^ 64 := (by dsimp only [spF]; bv_omega); have h2d8_32 : (spF + 0x2d8#64).toNat + 32 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have h300_8 : (spF + 0x300#64).toNat + 8 ≤ 2 ^ 64 := (by dsimp only [spF]; bv_omega); have hfe0_32 : (spF + 0xfe0#64).toNat + 32 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have h1600_32 : (spF + 0x1600#64).toNat + 32 ≤ 2 ^ 64 := (by dsimp only [spF]; bv_omega); have _ := hspF_al; have _ := hfe0_32; have _ := h1600_32
  have h298_sp : ptsToUninit (spF + 0x298#64) 0x340 = (ptsToUninit (spF + 0x298#64) 32 ∗ ptsToUninit (spF + 0x2b8#64) 32 ∗
        ptsToUninit (spF + 0x2d8#64) 8 ∗ ptsToUninit (spF + 0x2e0#64) 8 ∗ ptsToUninit (spF + 0x2e8#64) 16 ∗ ptsToUninit (spF + 0x2f8#64) 8 ∗ ptsToUninit (spF + 0x300#64) 8 ∗ ptsToUninit (spF + 0x308#64) 0x2d0) := by
    rw [ptsToUninit_add (m := 32) (n := 0x320) (by decide), ptsToUninit_add (addr := (spF + 0x298#64) + 32#64) (m := 32) (n := 0x300) (by decide), ptsToUninit_add (addr := ((spF + 0x298#64) + 32#64) + 32#64) (m := 8) (n := 0x2f8) (by decide), ptsToUninit_add (addr := (((spF + 0x298#64) + 32#64) + 32#64) + 8#64) (m := 8) (n := 0x2f0) (by decide), ptsToUninit_add (addr := ((((spF + 0x298#64) + 32#64) + 32#64) + 8#64) + 8#64) (m := 16) (n := 0x2e0) (by decide), ptsToUninit_add (addr := (((((spF + 0x298#64) + 32#64) + 32#64) + 8#64) + 8#64) + 16#64) (m := 8) (n := 0x2d8) (by decide), ptsToUninit_add (addr := ((((((spF + 0x298#64) + 32#64) + 32#64) + 8#64) + 8#64) + 16#64) + 8#64) (m := 8) (n := 0x2d0) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have h5f0_sp : ptsToUninit (spF + 0x5f0#64) 0x16a0 = (ptsToUninit (spF + 0x5f0#64) 0x9f0 ∗ ptsToUninit (spF + 0xfe0#64) 16 ∗ ptsToUninit (spF + 0xff0#64) 16 ∗ ptsToUninit (spF + 0x1000#64) 0x600 ∗ ptsToUninit (spF + 0x1600#64) 32 ∗ ptsToUninit (spF + 0x1620#64) 0x670) := by
    rw [ptsToUninit_add (m := 0x9f0) (n := 0xcb0) (by decide), ptsToUninit_add (addr := (spF + 0x5f0#64) + 0x9f0#64) (m := 16) (n := 0xca0) (by decide), ptsToUninit_add (addr := ((spF + 0x5f0#64) + 0x9f0#64) + 16#64) (m := 16) (n := 0xc90) (by decide), ptsToUninit_add (addr := (((spF + 0x5f0#64) + 0x9f0#64) + 16#64) + 16#64) (m := 0x600) (n := 0x690) (by decide), ptsToUninit_add (addr := ((((spF + 0x5f0#64) + 0x9f0#64) + 16#64) + 16#64) + 0x600#64) (m := 32) (n := 0x670) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [Entails.of_eq h298_sp]; sep_rw [Entails.of_eq h5f0_sp]
  let r1' : MachineRegs := { r1 with sp := spF, x0 := spF + 0x1600#64, x1 := 32#64, x19 := sretPtr, x21 := spF + 0x298#64, x23 := spF + 0x80#64, x29 := spF + 0x1c90#64 }
  rw [regs_eq_of_fields r1 r1' (h0 := hx0) (h1 := hx1) (h19 := hx19) (h21 := hx21) (h23 := hx23) (h29 := hx29) (hsp := hsp)]; dsimp only [r1', spF]
  sym_call (hrm_coins_fill_uninit_drop_ok dqTape ((rb0.sp - 7408#64) + 0x1600#64) nextPtr 32 tape0 hpl hctx)
  have hcsC := ‹CalleeSavedPreserved _ _›; rw [drop_min_length_eq tape0 32]
  have h32 : (coinsDraw tape0 32).1.length = 32 := coinsDraw_fst_length tape0 32; obtain ⟨b0, mid30, b31, hl30, hraw_eq, hcl_eq⟩ := clampScalarBytes_split32 h32
  have hsp_raw : ptsTo ((rb0.sp - 7408#64) + 0x1600#64) .full (coinsDraw tape0 32).1 = (ptsToU8 ((rb0.sp - 7408#64) + 0x1600#64) .full b0 ∗ ptsTo ((rb0.sp - 7408#64) + 0x1601#64) .full mid30 ∗ ptsToU8 ((rb0.sp - 7408#64) + 0x161f#64) .full b31) := by
    rw [hraw_eq]; dsimp only [ptsToU8]
    have a1 := ptsTo_append (addr := (rb0.sp - 7408#64) + 0x1600#64) (dq := .full) (bs1 := [b0]) (bs2 := mid30 ++ [b31]) (by simp [hl30])
    have a2 := ptsTo_append (addr := (rb0.sp - 7408#64) + 0x1601#64) (dq := .full) (bs1 := mid30) (bs2 := [b31]) (by simp [hl30])
    rw [show BitVec.ofNat 64 ([b0] : List (BitVec 8)).length = 1#64 from rfl, show ((rb0.sp - 7408#64) + 0x1600#64) + 1#64 = (rb0.sp - 7408#64) + 0x1601#64 by bv_omega] at a1
    rw [show BitVec.ofNat 64 mid30.length = 30#64 by simp [hl30], show ((rb0.sp - 7408#64) + 0x1601#64) + 30#64 = (rb0.sp - 7408#64) + 0x161f#64 by bv_omega] at a2
    rw [List.append_assoc, a1, a2]
  sep_rw [Entails.of_eq hsp_raw]; (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x3e0
  have hjoin_cl : ∀ (v0 v31 : BitVec 8), v0 = b0 &&& 0xf8#8 → v31 = (b31 &&& 0x7f#8) ||| 0x40#8 →
      (ptsToU8 ((rb0.sp - 7408#64) + 0x1600#64) .full v0 ∗ ptsTo ((rb0.sp - 7408#64) + 0x1601#64) .full mid30 ∗ ptsToU8 ((rb0.sp - 7408#64) + 0x161f#64) .full v31) ⊢
      ptsTo ((rb0.sp - 7408#64) + 0x1600#64) .full (clampScalarBytes (coinsDraw tape0 32).1) := by
    rintro _ _ rfl rfl; rw [hcl_eq]; dsimp only [ptsToU8]
    have a1 := (ptsTo_append (addr := (rb0.sp - 7408#64) + 0x1600#64) (dq := .full) (bs1 := [b0 &&& 0xf8#8]) (bs2 := mid30 ++ [(b31 &&& 0x7f#8) ||| 0x40#8]) (by simp [hl30])).symm
    have a2 := (ptsTo_append (addr := (rb0.sp - 7408#64) + 0x1601#64) (dq := .full) (bs1 := mid30) (bs2 := [(b31 &&& 0x7f#8) ||| 0x40#8]) (by simp [hl30])).symm
    rw [show BitVec.ofNat 64 ([b0 &&& 0xf8#8] : List (BitVec 8)).length = 1#64 from rfl, show ((rb0.sp - 7408#64) + 0x1600#64) + 1#64 = (rb0.sp - 7408#64) + 0x1601#64 by bv_omega] at a1
    rw [show BitVec.ofNat 64 mid30.length = 30#64 by simp [hl30], show ((rb0.sp - 7408#64) + 0x1601#64) + 30#64 = (rb0.sp - 7408#64) + 0x161f#64 by bv_omega] at a2
    rw [a2, a1, ← List.append_assoc]; exact Entails.rfl
  refine Reaches.mono_pre (Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_mono_left _ (hjoin_cl _ _
    (by ext i hi; simp only [BitVec.truncate_eq_setWidth, BitVec.getElem_setWidth, BitVec.getElem_and]; match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp)
    (by ext i hi; simp only [BitVec.truncate_eq_setWidth, BitVec.getElem_setWidth, BitVec.getElem_or, BitVec.getElem_and]; match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp)))) ?_
  have hcl32 : (clampScalarBytes (coinsDraw tape0 32).1).length = 32 := by rw [hcl_eq]; simp [hl30]
  have hsp32_q : ∀ p : BitVec 64, ptsTo p .full (clampScalarBytes (coinsDraw tape0 32).1) = (ptsToU128 p .full (word128OfBytesLE (clampScalarBytes (coinsDraw tape0 32).1) 0) ∗ ptsToU128 (p + 16#64) .full (word128OfBytesLE ((clampScalarBytes (coinsDraw tape0 32).1).drop 16) 0)) := fun p => by
    rw [split_ptsTo_word128 p (n := 16) hcl32, split_ptsTo_word128 (p + 16#64) (n := 0) (by simp [hcl32]), List.eq_nil_of_length_eq_zero (by simp [hcl32] : (((clampScalarBytes (coinsDraw tape0 32).1).drop 16).drop 16).length = 0), Carbon.ptsTo_nil, sepConj_emp]
  sep_rw [Entails.of_eq (hsp32_q ((rb0.sp - 7408#64) + 0x1600#64))]; sym_steps to 0x3f0
  have hfe0_join : (ptsToU128 ((rb0.sp - 7408#64) + 0xfe0#64) .full (word128OfBytesLE (clampScalarBytes (coinsDraw tape0 32).1) 0) ∗ ptsToU128 ((rb0.sp - 7408#64) + 0xff0#64) .full (word128OfBytesLE ((clampScalarBytes (coinsDraw tape0 32).1).drop 16) 0)) =
      ptsTo ((rb0.sp - 7408#64) + 0xfe0#64) .full (clampScalarBytes (coinsDraw tape0 32).1) := by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (hsp32_q ((rb0.sp - 7408#64) + 0xfe0#64)).symm
  sep_rw [Entails.of_eq hfe0_join]; sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (hsp32_q ((rb0.sp - 7408#64) + 0x1600#64)).symm)]
  refine reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x1600#64) 32 hcl32 (by sep_frame; exact Entails.rfl) ?_; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hproto.private_key_derive_pub_ok ((rb0.sp - 7408#64) + 0x298#64) ((rb0.sp - 7408#64) + 0xfe0#64) .full (clampScalarBytes (coinsDraw tape0 32).1))
  have hcsD := ‹CalleeSavedPreserved _ _›; sep_rw [Entails.of_eq (hsp32_q ((rb0.sp - 7408#64) + 0xfe0#64))]
  (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x408; sep_rw [Entails.of_eq hfe0_join]
  have h2b8_join : ptsTo ((rb0.sp - 7408#64) + 0x2b8#64) .full (leBytes128 (word128OfBytesLE (clampScalarBytes (coinsDraw tape0 32).1) 0) ++ leBytes128 (word128OfBytesLE ((clampScalarBytes (coinsDraw tape0 32).1).drop 16) 0)) =
      ptsTo ((rb0.sp - 7408#64) + 0x2b8#64) .full (clampScalarBytes (coinsDraw tape0 32).1) := by rw [← ptsToU128_pair_eq, ← hsp32_q]
  sep_rw [Entails.of_eq h2b8_join]; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hproto.x25519_static_drop_ok ((rb0.sp - 7408#64) + 0xfe0#64) (clampScalarBytes (coinsDraw tape0 32).1))
  have hcsX := ‹CalleeSavedPreserved _ _›
  have h5f0_back : (ptsToUninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x9f0 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0xfe0#64) 32 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1000#64) 0x600 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1600#64) 32 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1620#64) 0x670) ⊢ ptsToUninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x16a0 := by
    rw [h5f0_sp, ptsToUninit_add (addr := (rb0.sp - 7408#64) + 0xfe0#64) (m := 16) (n := 16) (by decide), show ((rb0.sp - 7408#64) + 0xfe0#64) + 16#64 = (rb0.sp - 7408#64) + 0xff0#64 by bv_omega]; sep_perm
  refine reaches_apply_sub h5f0_back (by sep_frame; exact Entails.rfl) ?_
  have hfold_kp : (ptsTo ((rb0.sp - 7408#64) + 0x298#64) .full (CryptoGames.RFC7748.x25519Pubkey (clampScalarBytes (coinsDraw tape0 32).1)) ∗ ptsTo ((rb0.sp - 7408#64) + 0x2b8#64) .full (clampScalarBytes (coinsDraw tape0 32).1)) ⊢
      KeyPairAt ((rb0.sp - 7408#64) + 0x298#64) .full (initKeyPairFromRaw32 (coinsDraw tape0 32).1 h32) := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using fold_initKeyPairFromRaw32 ((rb0.sp - 7408#64) + 0x298#64) h32 h298_64
  refine reaches_apply_sub hfold_kp (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (preKeyBundle_spk_preKeyId m.Block bundlePtr dqB bundle) (by sep_frame; exact Entails.rfl) ?_
  sep_rw [Entails.of_eq (publicKeyAt_as_wwq (bundlePtr + 0x18#64) dqB bundle.signedPreKeyPublic)]; sym_open_inv as ⟨hspk_bnd⟩
  refine reaches_apply_sub (optPreKeyIdAt_reloc_u64 (bundlePtr + 0x70#64) ((rb0.sp - 7408#64) + 0x300#64) dqB bundle.preKeyId h300_8) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨wOptId⟩; dsimp only [InitiateLocals]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x43c; sym_bind_regs rOut
  have hfold_spk_src : (ptsToU64 (bundlePtr + 0x18#64) dqB (word64OfBytesLE bundle.signedPreKeyPublic.bytes.toList 0) ∗ ptsToU64 (bundlePtr + 0x20#64) dqB (word64OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 8) 0) ∗ ptsToU128 (bundlePtr + 0x28#64) dqB (word128OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 16) 0)) ⊢ PublicKeyAt (bundlePtr + 0x18#64) dqB bundle.signedPreKeyPublic := by
    rw [publicKeyAt_as_wwq, pure_eq_emp hspk_bnd, emp_sepConj]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  have hfold_spk_dst : (ptsToU64 ((rb0.sp - 7408#64) + 0x2d8#64) .full (word64OfBytesLE bundle.signedPreKeyPublic.bytes.toList 0) ∗ ptsToU64 ((rb0.sp - 7408#64) + 0x2e0#64) .full (word64OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 8) 0) ∗ ptsToU128 ((rb0.sp - 7408#64) + 0x2e8#64) .full (word128OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 16) 0)) ⊢ PublicKeyAt ((rb0.sp - 7408#64) + 0x2d8#64) .full bundle.signedPreKeyPublic := by
    rw [publicKeyAt_as_wwq, pure_eq_emp h2d8_32, emp_sepConj]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  refine reaches_apply_sub hfold_spk_src (by sep_frame; exact Entails.rfl) ?_; refine reaches_apply_sub hfold_spk_dst (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (sepImp_mp_swap (ptsToU64 (bundlePtr + 0x70#64) dqB wOptId) (OptPreKeyIdAt (bundlePtr + 0x70#64) dqB bundle.preKeyId)) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (sepImp_mp_swap (ptsToU64 ((rb0.sp - 7408#64) + 0x300#64) .full wOptId) (OptPreKeyIdAt ((rb0.sp - 7408#64) + 0x300#64) .full bundle.preKeyId)) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (sepImp_mp_swap (PublicKeyAt (bundlePtr + 0x18#64) dqB bundle.signedPreKeyPublic ∗ OptPreKeyIdAt (bundlePtr + 0x70#64) dqB bundle.preKeyId) (PreKeyBundleOwn m.Block bundlePtr dqB bundle)) (by sep_frame; exact Entails.rfl) ?_
  have hsimd_out : SimdCsEq rb0 rOut := by dsimp only [rOut]; exact simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs hsimd hcsC) hcsD) hcsX
  refine Reaches.mono_pre ?_ (hk rOut rfl rfl rfl rfl rfl rfl rfl rfl hsimd_out); dsimp only [InitiateLocals]; sep_perm

/-! ## 3. Step 1b: `get_identity_key_pair` Poll (`+0x043c..+0x05e8`) -/

private theorem ok_5f0_split (spF : BitVec 64) :
    ptsToUninit (spF + 0x5f0#64) 0x1010 = (ptsToUninit (spF + 0x5f0#64) 0x158 ∗ ptsToUninit (spF + 0x748#64) 8 ∗
      ptsToUninit (spF + 0x750#64) 1 ∗ ptsToUninit (spF + 0x751#64) 7 ∗ ptsToUninit (spF + 0x758#64) 7 ∗ ptsToUninit (spF + 0x75f#64) 0xea1) := by
  rw [ptsToUninit_add (m := 0x158) (n := 0xeb8) (by decide), ptsToUninit_add (addr := (spF + 0x5f0#64) + 0x158#64) (m := 8) (n := 0xeb0) (by decide),
    ptsToUninit_add (addr := ((spF + 0x5f0#64) + 0x158#64) + 8#64) (m := 1) (n := 0xeaf) (by decide), ptsToUninit_add (addr := (((spF + 0x5f0#64) + 0x158#64) + 8#64) + 1#64) (m := 7) (n := 0xea8) (by decide),
    ptsToUninit_add (addr := ((((spF + 0x5f0#64) + 0x158#64) + 8#64) + 1#64) + 7#64) (m := 7) (n := 0xea1) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem obtain_bytes7 {bs : List (BitVec 8)} (h : bs.length = 7) :
    ∃ b0 b1 b2 b3 b4 b5 b6, bs = [b0, b1, b2, b3, b4, b5, b6] := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | _⟩⟩⟩⟩⟩⟩⟩ <;> try (exfalso; simp at h; done)
  exact ⟨b0, b1, b2, b3, b4, b5, b6, rfl⟩

set_option maxHeartbeats 400000 in
theorem initiate_poll_id_kp_err_460 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Frame Out : SepProp} {rb0 rP : MachineRegs} {rem paP saP : Nat}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr futPtr : BitVec 64)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : 128 + m.freeStackNeed ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hspP : rP.sp = rb0.sp - 7408#64) (hx19 : rP.x19 = sretPtr)
    (hx20 : rP.x20 = (rb0.sp - 7408#64) + 0x8b0#64) (hx29 : rP.x29 = (rb0.sp - 7408#64) + 0x1c90#64)
    (hsimdP : SimdCsEq rb0 rP)
    (herr : PollReadyUnitResultOwn m.Block sretPtr false ∗ m.Heap paP saP ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x460#64)
      (ctx ∗ regsOwn rP ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x80 ∗
        InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗ SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗
        ptsToUninit (spF + 0x298#64) 0x328 ∗ ptsToU64 (spF + 0x5c0#64) .full futPtr ∗
        ptsToU64 (spF + 0x5c8#64) .full (pl.atomAddr getIdentityKeyPairFutVtAtom.id) ∗ ptsToUninit (spF + 0x5d0#64) 8 ∗ InitiateWakerSlots pl spF ∗
        ptsToUninit (spF + 0x5f0#64) 0x1010 ∗ PollReadyIdentityKeyPairResultOwn m.Block (spF + 0x1600#64) none ∗
        ptsToUninit (spF + 0x1648#64) 0x648 ∗ SavedRegs96 (spF + 0x1c90#64) rb0 ∗ BoxedFuture16SelfOwn m.Block futPtr idPtr 1#8 ∗ m.Heap paP saP ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out) := by
  have hcode := hrm_ctx_initiate hctx; have hv := hpl.no_veneers handshakeInitiateAtom.id 0x57c; have _ := hcode; have _ := hv; intro spF
  have hspF_al : spF.toNat % 16 = 0 := (by dsimp only [spF]; bv_omega); refine reaches_pers_extract hs.vt_get_id_kp ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  dsimp only [PollReadyIdentityKeyPairResultOwn]; sym_open_inv as ⟨pad7, tail16, _, hl7, hl16⟩
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, rfl⟩ := obtain_bytes7 hl7
  have hpad_join : (ptsToU8 (spF + 0x1600#64) .full 1#8 ∗ ptsTo ((spF + 0x1600#64) + 1#64) .full [p0, p1, p2, p3, p4, p5, p6]) =
      ptsTo (spF + 0x1600#64) .full [1#8, p0, p1, p2, p3, p4, p5, p6] := by
    simpa only [ptsToU8, List.length_singleton, List.singleton_append] using
      (ptsTo_append (addr := spF + 0x1600#64) (dq := .full) (bs1 := [1#8]) (bs2 := [p0, p1, p2, p3, p4, p5, p6]) (by simp)).symm
  sep_rw [Entails.of_eq hpad_join]
  refine reaches_apply_sub (relocHead_speAny m.Block ((spF + 0x1600#64) + 8#64) sretPtr hsret_48) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨wSpe, bs40, hwSpe, hl40⟩
  sep_rw [Entails.of_eq (split_ptsTo_40_5x64 (((spF + 0x1600#64) + 8#64) + 8#64) hl40)]
  have ht16 : ptsTo ((spF + 0x1600#64) + 56#64) .full tail16 = (ptsToU64 (spF + 0x1638#64) .full (word64OfBytesLE tail16 0) ∗
        ptsToU8 (spF + 0x1640#64) .full (tail16.getD 8 0#8) ∗ ptsTo (spF + 0x1641#64) .full (tail16.drop 9)) := by
    rw [show (spF + 0x1600#64) + 56#64 = spF + 0x1638#64 by bv_omega, split_ptsTo_word64 (spF + 0x1638#64) (n := 8) hl16]
    rcases h8 : tail16.drop 8 with _ | ⟨b8, rest7⟩; · exfalso; simpa [hl16] using congrArg List.length h8
    have hget : tail16.getD 8 0#8 = b8 := getD_of_drop_cons h8
    have hd9 : tail16.drop 9 = rest7 := by rw [show (9 : Nat) = 8 + 1 from rfl, ← List.drop_drop, h8, List.drop_succ_cons, List.drop_zero]
    rw [hget, hd9]; dsimp only [ptsToU8]
    have a := ptsTo_append (addr := spF + 0x1640#64) (dq := .full) (bs1 := [b8]) (bs2 := rest7) (by have h := congrArg List.length h8; simp [hl16] at h; simp; omega)
    rw [List.singleton_append, show BitVec.ofNat 64 ([b8] : List (BitVec 8)).length = 1#64 from rfl, show (spF + 0x1640#64) + 1#64 = spF + 0x1641#64 by bv_omega] at a
    rw [show (spF + 0x1638#64) + 8#64 = spF + 0x1640#64 by bv_omega, a]
  sep_rw [Entails.of_eq ht16]
  have hsp0_split : ptsToUninit spF 0x80 = (ptsToUninit spF 0x78 ∗ ptsToUninit (spF + 0x78#64) 8) := ptsToUninit_add (addr := spF) (m := 0x78) (n := 8) (by decide)
  sep_rw [Entails.of_eq hsp0_split]; sep_rw [Entails.of_eq (ok_5f0_split spF)]
  refine reaches_materialize_uninit (spF + 0x758#64) 7 (by sep_frame; exact Entails.rfl) fun u7 hu7 => ?_
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, rfl⟩ := obtain_bytes7 hu7
  let rP' : MachineRegs := { rP with sp := spF, x19 := sretPtr, x20 := spF + 0x8b0#64, x29 := spF + 0x1c90#64 }
  rw [regs_eq_of_fields rP rP' (h19 := hx19) (h20 := hx20) (h29 := hx29) (hsp := hspP)]
  dsimp only [rP', spF]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps to 0x540; dsimp only [Carbon.Pure.writeSlice, leBytes32, List.take, List.drop, List.append]
  sym_steps to 0x560; sym_bind_regs rPreD
  refine reaches_opt_drop_560 (rb := rPreD) (rem := rem) hctx hs.fut_drop_noop_ok hspF_al rfl
    (by dsimp only [rPreD]; sep_frame; exact Entails.rfl) fun rAD hcsD => ?_
  rw [show rPreD.sp = rb0.sp - 7408#64 from rfl]; dsimp only [rPreD] at hcsD
  refine reaches_forget_boxed16Self futPtr idPtr 1#8 (by sep_frame; exact Entails.rfl) fun hfut_ne => ?_; have _ := hfut_ne
  let rAD' : MachineRegs := { rAD with sp := rb0.sp - 7408#64, x19 := sretPtr, x20 := futPtr, x21 := word64OfBytesLE (bs40.drop 32) 0, x22 := 1#64, x23 := pl.atomAddr getIdentityKeyPairFutVtAtom.id, x24 := word64OfBytesLE (bs40.drop 24) 0, x25 := word64OfBytesLE (bs40.drop 8) 0, x26 := wSpe, x27 := word64OfBytesLE bs40 0, x28 := word64OfBytesLE (bs40.drop 16) 0, x29 := (rb0.sp - 7408#64) + 0x1c90#64 }
  rw [regs_eq_of_fields rAD rAD' (h19 := hcsD.x19_eq) (h20 := hcsD.x20_eq) (h21 := hcsD.x21_eq) (h22 := hcsD.x22_eq) (h23 := hcsD.x23_eq) (h24 := hcsD.x24_eq) (h25 := hcsD.x25_eq) (h26 := hcsD.x26_eq) (h27 := hcsD.x27_eq) (h28 := hcsD.x28_eq) (h29 := hcsD.x29_eq) (hsp := hcsD.sp_eq)]
  dsimp only [rAD']; sym_steps to 0x57c; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (dealloc_no_refund_in_hrm_ctx m futPtr 16 paP saP hpl hs.runtimeCtx hm)
  have hcsF := ‹CalleeSavedPreserved _ _›; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_steps to 0x1570; dsimp only [Carbon.Pure.writeSlice, leBytes32, List.take, List.drop, List.append]
  refine reaches_forget_u64 ((rb0.sp - 7408#64) + 0x78#64) _ (by sep_frame; exact Entails.rfl) ?_; sep_rw [Entails.of_eq hsp0_split.symm]
  refine reaches_forget_u64 ((rb0.sp - 7408#64) + 0x5c0#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 ((rb0.sp - 7408#64) + 0x5c8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit ((rb0.sp - 7408#64) + 0x298#64) 0x328 8 (by decide) (by rw [show ((rb0.sp - 7408#64) + 0x298#64) + 0x328#64 = (rb0.sp - 7408#64) + 0x5c0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit ((rb0.sp - 7408#64) + 0x298#64) 0x330 8 (by decide) (by rw [show ((rb0.sp - 7408#64) + 0x298#64) + 0x330#64 = (rb0.sp - 7408#64) + 0x5c8#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit ((rb0.sp - 7408#64) + 0x298#64) 0x338 8 (by decide) (by rw [show ((rb0.sp - 7408#64) + 0x298#64) + 0x338#64 = (rb0.sp - 7408#64) + 0x5d0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 ((rb0.sp - 7408#64) + 0x748#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u8 ((rb0.sp - 7408#64) + 0x750#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x758#64) 7 rfl (by sep_frame; exact Entails.rfl) ?_; sep_rw [Entails.of_eq (ok_5f0_split (rb0.sp - 7408#64)).symm]
  sep_rw [Entails.of_eq (split_ptsTo_40_5x64 (((rb0.sp - 7408#64) + 0x1600#64) + 16#64) hl40).symm]; sep_rw [Entails.of_eq ht16.symm]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x1600#64) 8 rfl (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 ((rb0.sp - 7408#64) + 0x1608#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x1610#64) 40 hl40 (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x1638#64) 16 hl16 (by sep_frame; exact Entails.rfl) ?_
  have h5f0_merge : (ptsToUninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x1010 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1600#64) 8 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1608#64) 8 ∗
      ptsToUninit ((rb0.sp - 7408#64) + 0x1610#64) 40 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1638#64) 16 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1648#64) 0x648) ⊢ ptsToUninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x16a0 := by
    rw [ptsToUninit_add (addr := (rb0.sp - 7408#64) + 0x5f0#64) (m := 0x1010) (n := 0x690) (by decide), show ((rb0.sp - 7408#64) + 0x5f0#64) + 0x1010#64 = (rb0.sp - 7408#64) + 0x1600#64 by bv_omega,
      ptsToUninit_add (addr := (rb0.sp - 7408#64) + 0x1600#64) (m := 8) (n := 0x688) (by decide), show ((rb0.sp - 7408#64) + 0x1600#64) + 8#64 = (rb0.sp - 7408#64) + 0x1608#64 by bv_omega,
      ptsToUninit_add (addr := (rb0.sp - 7408#64) + 0x1608#64) (m := 8) (n := 0x680) (by decide), show ((rb0.sp - 7408#64) + 0x1608#64) + 8#64 = (rb0.sp - 7408#64) + 0x1610#64 by bv_omega,
      ptsToUninit_add (addr := (rb0.sp - 7408#64) + 0x1610#64) (m := 40) (n := 0x658) (by decide), show ((rb0.sp - 7408#64) + 0x1610#64) + 40#64 = (rb0.sp - 7408#64) + 0x1638#64 by bv_omega,
      ptsToUninit_add (addr := (rb0.sp - 7408#64) + 0x1638#64) (m := 16) (n := 0x648) (by decide), show ((rb0.sp - 7408#64) + 0x1638#64) + 16#64 = (rb0.sp - 7408#64) + 0x1648#64 by bv_omega]; sep_perm
  refine reaches_apply_sub h5f0_merge (by sep_frame; exact Entails.rfl) ?_; sym_bind_regs rE; simp only [Nat.reduceAdd]
  refine Reaches.mono_pre ?_
    (initiate_err_1570 (rb := rE) (pa := paP) (sa := saP)
      (Frame := ((ptsToU64 sretPtr .full wSpe ∗ ptsTo (sretPtr + 8#64) .full bs40) -∗ SignalProtocolErrorAnyOwn m.Block sretPtr .full) ∗ Frame)
      sretPtr remotePtr localPtr sessPtr idPtr bundlePtr prev curr hpl hctx hm hs hsp0 hf_le hrem hsret_al hsret_48 rfl rfl rfl hwSpe.2
      (by dsimp only [rE]; exact simdCsEq_of_cs (simdCsEq_of_cs hsimdP hcsD) hcsF)
      (by
        rw [show rE.x26 = wSpe from rfl, show leBytes64 rE.x27 ++ leBytes64 rE.x25 ++ leBytes64 rE.x28 ++ leBytes64 rE.x24 ++ leBytes64 rE.x21 = bs40 from pack_leBytes64_5 hl40]
        exact Entails.trans (by sep_perm : _ ⊢ ((ptsToU64 sretPtr .full wSpe ∗ ptsTo (sretPtr + 8#64) .full bs40) ∗
            ((ptsToU64 sretPtr .full wSpe ∗ ptsTo (sretPtr + 8#64) .full bs40) -∗ SignalProtocolErrorAnyOwn m.Block sretPtr .full)) ∗ m.Heap paP saP ∗ Frame)
          (Entails.trans (sepConj_mono_left _ (sepImp_mp_swap _ _)) herr)))
  sep_perm

private theorem publicKeyAt_as_qq (p : BitVec 64) (pk : PublicKey) (hp : p.toNat + 32 ≤ 2 ^ 64) :
    PublicKeyAt p .full pk =
      (ptsToU128 p .full (word128OfBytesLE pk.bytes.toList 0) ∗
        ptsToU128 (p + 16#64) .full (word128OfBytesLE (pk.bytes.toList.drop 16) 0)) := by
  dsimp only [PublicKeyAt]
  rw [pure_eq_emp hp, emp_sepConj,
    split_ptsTo_word128 p (bs := pk.bytes.toList) (n := 16) (by simp),
    split_ptsTo_word128 (p + 16#64) (bs := pk.bytes.toList.drop 16) (n := 0) (by simp),
    List.eq_nil_of_length_eq_zero (by simp : ((pk.bytes.toList.drop 16).drop 16).length = 0),
    Carbon.ptsTo_nil, sepConj_emp]

private theorem ok_308_split (spF : BitVec 64) :
    ptsToUninit (spF + 0x308#64) 0x2b8 =
      (ptsToUninit (spF + 0x308#64) 7 ∗ ptsToUninit (spF + 0x30f#64) 16 ∗ ptsToUninit (spF + 0x31f#64) 16 ∗
        ptsToUninit (spF + 0x32f#64) 16 ∗ ptsToUninit (spF + 0x33f#64) 8 ∗ ptsToUninit (spF + 0x347#64) 1 ∗ ptsToUninit (spF + 0x348#64) 0x278) := by
  rw [ptsToUninit_add (m := 7) (n := 0x2b1) (by decide), ptsToUninit_add (addr := (spF + 0x308#64) + 7#64) (m := 16) (n := 0x2a1) (by decide),
    ptsToUninit_add (addr := ((spF + 0x308#64) + 7#64) + 16#64) (m := 16) (n := 0x291) (by decide), ptsToUninit_add (addr := (((spF + 0x308#64) + 7#64) + 16#64) + 16#64) (m := 16) (n := 0x281) (by decide),
    ptsToUninit_add (addr := ((((spF + 0x308#64) + 7#64) + 16#64) + 16#64) + 16#64) (m := 8) (n := 0x279) (by decide), ptsToUninit_add (addr := (((((spF + 0x308#64) + 7#64) + 16#64) + 16#64) + 16#64) + 8#64) (m := 1) (n := 0x278) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem ok_5f0_merge (spF : BitVec 64) :
    (ptsToUninit (spF + 0x5f0#64) 0x1010 ∗ ptsToUninit (spF + 0x1600#64) 8 ∗ ptsToUninit (spF + 0x1608#64) 48 ∗
      ptsToUninit (spF + 0x1638#64) 8 ∗ ptsToUninit (spF + 0x1640#64) 1 ∗ ptsToUninit (spF + 0x1641#64) 7 ∗
      ptsToUninit (spF + 0x1648#64) 0x648) ⊢ ptsToUninit (spF + 0x5f0#64) 0x16a0 := by
  rw [ptsToUninit_add (addr := spF + 0x5f0#64) (m := 0x1010) (n := 0x690) (by decide), ptsToUninit_add (addr := (spF + 0x5f0#64) + 0x1010#64) (m := 8) (n := 0x688) (by decide),
    ptsToUninit_add (addr := ((spF + 0x5f0#64) + 0x1010#64) + 8#64) (m := 48) (n := 0x658) (by decide), ptsToUninit_add (addr := (((spF + 0x5f0#64) + 0x1010#64) + 8#64) + 48#64) (m := 8) (n := 0x650) (by decide),
    ptsToUninit_add (addr := ((((spF + 0x5f0#64) + 0x1010#64) + 8#64) + 48#64) + 8#64) (m := 1) (n := 0x64f) (by decide), ptsToUninit_add (addr := (((((spF + 0x5f0#64) + 0x1010#64) + 8#64) + 48#64) + 8#64) + 1#64) (m := 7) (n := 0x648) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

@[local simp] private theorem truncate8_zeroExtend64 (b : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 b) = b := by bv_omega

private theorem ok_30f_join (spF : BitVec 64) {bs32 bs48 : List (BitVec 8)}
    (hrep32 : (leBytes64 (word64OfBytesLE bs48 0) ++ leBytes64 (word64OfBytesLE (bs48.drop 8) 0)) ++
      (leBytes64 (word64OfBytesLE (bs48.drop 16) 0) ++ leBytes64 (word64OfBytesLE (bs48.drop 24) 0)) = bs32) :
    (ptsTo (spF + 0x30f#64) .full (leBytes64 (word64OfBytesLE bs48 0) ++ leBytes64 (word64OfBytesLE (bs48.drop 8) 0)) ∗
      ptsTo (spF + 0x31f#64) .full (leBytes64 (word64OfBytesLE (bs48.drop 16) 0) ++ leBytes64 (word64OfBytesLE (bs48.drop 24) 0))) =
      ptsTo (spF + 0x30f#64) .full bs32 := by
  have a := (ptsTo_append (addr := spF + 0x30f#64) (dq := .full)
    (bs1 := leBytes64 (word64OfBytesLE bs48 0) ++ leBytes64 (word64OfBytesLE (bs48.drop 8) 0))
    (bs2 := leBytes64 (word64OfBytesLE (bs48.drop 16) 0) ++ leBytes64 (word64OfBytesLE (bs48.drop 24) 0)) (by simp)).symm
  rw [show BitVec.ofNat 64 (leBytes64 (word64OfBytesLE bs48 0) ++ leBytes64 (word64OfBytesLE (bs48.drop 8) 0)).length = 16#64 from rfl,
    show (spF + 0x30f#64) + 16#64 = spF + 0x31f#64 by bv_omega, hrep32] at a; exact a

set_option maxHeartbeats 400000 in
private theorem initiate_poll_id_kp_post_580 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {Rest : SepProp} {rb0 rF : MachineRegs} {rem : Nat} {post : BitVec 64 → SepProp}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr : BitVec 64) (ourIk : IdentityKey) (ourIdSk : PrivateKey)
    {a0 a1 a2 a3 a4 a5 a6 v0 v1 v2 v3 v4 v5 v6 a63 : BitVec 8} {ikTail25 skHead7 mid16 bs48 pad7 : List (BitVec 8)}
    {w55 w5c0 w5c8 : BitVec 64} {b1600 : List (BitVec 8)}
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hl25 : ikTail25.length = 25) (hl7 : skHead7.length = 7) (hl16 : mid16.length = 16)
    (hbs48 : bs48 = (ikTail25 ++ skHead7) ++ mid16) (hl1600 : b1600.length = 8) (hlpad7 : pad7.length = 7)
    (hdst_pk : (ptsTo ((rb0.sp - 7408#64) + 0x308#64) .full [a0, a1, a2, a3, a4, a5, a6] ∗
        ptsTo ((rb0.sp - 7408#64) + 0x30f#64) .full (ikTail25 ++ skHead7)) ⊢
      PublicKeyAt ((rb0.sp - 7408#64) + 0x308#64) .full ourIk.publicKey ∗ ptsTo ((rb0.sp - 7408#64) + 0x328#64) .full skHead7)
    (hdst_sk : (ptsTo ((rb0.sp - 7408#64) + 0x328#64) .full skHead7 ∗ ptsTo ((rb0.sp - 7408#64) + 0x32f#64) .full mid16 ∗
        ptsToU64 ((rb0.sp - 7408#64) + 0x33f#64) .full w55 ∗ ptsToU8 ((rb0.sp - 7408#64) + 0x347#64) .full a63) ⊢
      PrivateKeyAt ((rb0.sp - 7408#64) + 0x328#64) .full ourIdSk)
    (hspF : rF.sp = rb0.sp - 7408#64) (hx19 : rF.x19 = sretPtr) (hx21 : rF.x21 = word64OfBytesLE (bs48.drop 40) 0)
    (hx22 : rF.x22 = 0#64) (hx24 : rF.x24 = word64OfBytesLE (bs48.drop 32) 0) (hx25 : rF.x25 = word64OfBytesLE (bs48.drop 16) 0)
    (hx26 : rF.x26 = word64OfBytesLE bs48 0) (hx27 : rF.x27 = word64OfBytesLE (bs48.drop 8) 0)
    (hx28 : rF.x28 = word64OfBytesLE (bs48.drop 24) 0) (hx29 : rF.x29 = (rb0.sp - 7408#64) + 0x1c90#64)
    (hsimdF : SimdCsEq rb0 rF)
    (hok : ∀ (r3 : MachineRegs),
      let spF := rb0.sp - 7408#64
      r3.sp = spF → r3.x2 = bundlePtr + 0x78#64 → r3.x8 = spF + 0x298#64 → r3.x9 = spF + 0x2d8#64 →
      r3.x10 = spF + 0x308#64 → r3.x19 = sretPtr → r3.x22 = spF + 0x80#64 → r3.x23 = spF + 0x80#64 →
      r3.x27 = spF + 0x30f#64 → r3.x29 = spF + 0x1c90#64 →
      r3.simd.v0 = word128OfBytesLE ourIk.publicKey.bytes.toList 0 →
      r3.simd.v1 = word128OfBytesLE (ourIk.publicKey.bytes.toList.drop 16) 0 → SimdCsEq rb0 r3 →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x5e8#64)
        (ctx ∗ regsOwn r3 ∗ StackBelow spF rem ∗ ptsToUninit spF 0x80 ∗
          InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗ IdentityKeyPairAt (spF + 0x308#64) .full ourIk ourIdSk ∗
          ptsToUninit (spF + 0x348#64) 0x290 ∗ ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗ Rest) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x580#64)
      (ctx ∗ regsOwn rF ∗ StackBelow spF rem ∗ ptsToUninit spF 0x78 ∗ ptsTo (spF + 0x78#64) .full (leBytes64 (spF + 0x298#64)) ∗
        InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        ptsTo (spF + 0x308#64) .full [v0, v1, v2, v3, v4, v5, v6] ∗ ptsToUninit (spF + 0x30f#64) 16 ∗ ptsToUninit (spF + 0x31f#64) 16 ∗
        ptsToUninit (spF + 0x32f#64) 16 ∗ ptsToUninit (spF + 0x33f#64) 8 ∗ ptsToUninit (spF + 0x347#64) 1 ∗
        ptsToUninit (spF + 0x348#64) 0x278 ∗ ptsToU64 (spF + 0x5c0#64) .full w5c0 ∗ ptsToU64 (spF + 0x5c8#64) .full w5c8 ∗
        ptsToUninit (spF + 0x5d0#64) 8 ∗ ptsToUninit (spF + 0x5f0#64) 0x158 ∗ ptsTo (spF + 0x748#64) .full (leBytes64 w55) ∗
        ptsTo (spF + 0x750#64) .full [a63] ∗ ptsToUninit (spF + 0x751#64) 7 ∗
        ptsTo (spF + 0x758#64) .full [a0, a1, a2, a3, a4, a5, a6] ∗ ptsToUninit (spF + 0x75f#64) 0xea1 ∗
        ptsTo (spF + 0x1600#64) .full b1600 ∗ ptsTo (spF + 0x1608#64) .full bs48 ∗
        ptsToU64 (spF + 0x1638#64) .full w55 ∗ ptsToU8 (spF + 0x1640#64) .full a63 ∗
        ptsTo (spF + 0x1641#64) .full pad7 ∗ ptsToUninit (spF + 0x1648#64) 0x648 ∗ Rest) post := by
  have hcode := hrm_ctx_initiate hctx; have _ := hcode; have _ := hsp0; intro spF
  have h308_64 : (spF + 0x308#64).toNat + 64 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hl48 : bs48.length = 48 := by rw [hbs48]; simp [hl25, hl7, hl16]
  have hsp0_split : ptsToUninit spF 0x80 = (ptsToUninit spF 0x78 ∗ ptsToUninit (spF + 0x78#64) 8) := ptsToUninit_add (addr := spF) (m := 0x78) (n := 8) (by decide)
  let rF' : MachineRegs := { rF with sp := spF, x19 := sretPtr, x21 := word64OfBytesLE (bs48.drop 40) 0, x22 := 0#64, x24 := word64OfBytesLE (bs48.drop 32) 0, x25 := word64OfBytesLE (bs48.drop 16) 0, x26 := word64OfBytesLE bs48 0, x27 := word64OfBytesLE (bs48.drop 8) 0, x28 := word64OfBytesLE (bs48.drop 24) 0, x29 := spF + 0x1c90#64 }
  rw [regs_eq_of_fields rF rF' (h19 := hx19) (h21 := hx21) (h22 := hx22) (h24 := hx24) (h25 := hx25) (h26 := hx26) (h27 := hx27) (h28 := hx28) (h29 := hx29) (hsp := hspF)]
  dsimp only [rF', spF, InitiateLocals]
  sym_steps to 0x5b0; simp only [readSlice_7_0_4, leBytes32_word32_4, writeSlice_7_3]
  sym_steps to 0x5d0; simp only [leBytes32_word32_4, writeSlice_7_0]
  obtain ⟨hrep32, hrep16⟩ := repack_48_32_16 (bs32 := ikTail25 ++ skHead7) (bs16 := mid16) (by simp [hl25, hl7]) hl16
  rw [← hbs48] at hrep32 hrep16; sep_rw [Entails.of_eq (ok_30f_join (rb0.sp - 7408#64) hrep32)]
  refine reaches_apply_sub hdst_pk (by sep_frame; exact Entails.rfl) ?_
  have hpk_q : PublicKeyAt ((rb0.sp - 7408#64) + 0x308#64) .full ourIk.publicKey =
      (ptsToU128 ((rb0.sp - 7408#64) + 0x308#64) .full (word128OfBytesLE ourIk.publicKey.bytes.toList 0) ∗
        ptsToU128 ((rb0.sp - 7408#64) + 0x318#64) .full (word128OfBytesLE (ourIk.publicKey.bytes.toList.drop 16) 0)) := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using publicKeyAt_as_qq ((rb0.sp - 7408#64) + 0x308#64) ourIk.publicKey (by dsimp only [spF] at h308_64; omega)
  sep_rw [Entails.of_eq hpk_q]; sym_steps to 0x5e8; sym_bind_regs rOut
  sep_rw [Entails.of_eq hpk_q.symm]; rw [hrep16]; refine reaches_apply_sub hdst_sk (by sep_frame; exact Entails.rfl) ?_
  have hfold_idkp : (PublicKeyAt ((rb0.sp - 7408#64) + 0x308#64) .full ourIk.publicKey ∗ PrivateKeyAt ((rb0.sp - 7408#64) + 0x328#64) .full ourIdSk) ⊢
      IdentityKeyPairAt ((rb0.sp - 7408#64) + 0x308#64) .full ourIk ourIdSk := by
    dsimp only [IdentityKeyPairAt, KeyPairAt]; rw [pure_eq_emp h308_64, emp_sepConj]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  refine reaches_apply_sub hfold_idkp (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 ((rb0.sp - 7408#64) + 0x78#64) _ (by sep_frame; exact Entails.rfl) ?_; sep_rw [Entails.of_eq hsp0_split.symm]
  refine reaches_forget_u64 ((rb0.sp - 7408#64) + 0x5c0#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 ((rb0.sp - 7408#64) + 0x5c8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit ((rb0.sp - 7408#64) + 0x348#64) 0x278 8 (by decide) (by rw [show ((rb0.sp - 7408#64) + 0x348#64) + 0x278#64 = (rb0.sp - 7408#64) + 0x5c0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit ((rb0.sp - 7408#64) + 0x348#64) 0x280 8 (by decide) (by rw [show ((rb0.sp - 7408#64) + 0x348#64) + 0x280#64 = (rb0.sp - 7408#64) + 0x5c8#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit ((rb0.sp - 7408#64) + 0x348#64) 0x288 8 (by decide) (by rw [show ((rb0.sp - 7408#64) + 0x348#64) + 0x288#64 = (rb0.sp - 7408#64) + 0x5d0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 ((rb0.sp - 7408#64) + 0x748#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u8 ((rb0.sp - 7408#64) + 0x750#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x758#64) 7 rfl (by sep_frame; exact Entails.rfl) ?_; sep_rw [Entails.of_eq (ok_5f0_split (rb0.sp - 7408#64)).symm]
  refine reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x1600#64) 8 hl1600 (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x1608#64) 48 hl48 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 ((rb0.sp - 7408#64) + 0x1638#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u8 ((rb0.sp - 7408#64) + 0x1640#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x1641#64) 7 hlpad7 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (ok_5f0_merge (rb0.sp - 7408#64)) (by sep_frame; exact Entails.rfl) ?_; simp only [Nat.reduceAdd]
  refine Reaches.mono_pre ?_ (hok rOut rfl (by dsimp only [rOut]) (by dsimp only [rOut]) (by dsimp only [rOut])
    (by dsimp only [rOut]) rfl rfl rfl (by dsimp only [rOut]) rfl (by dsimp only [rOut]) (by dsimp only [rOut]) (by dsimp only [rOut]; exact hsimdF))
  dsimp only [InitiateLocals]; sep_perm

set_option maxHeartbeats 400000 in
theorem initiate_poll_id_kp_ok_460 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Keep : SepProp} {rb0 rP : MachineRegs} {rem paP saP : Nat} {post : BitVec 64 → SepProp}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr futPtr : BitVec 64)
    (baseKp : KeyPair) (bundle : PreKeyBundleData) (ourIk : IdentityKey) (ourIdSk : PrivateKey)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : 128 + m.freeStackNeed ≤ rem)
    (hspP : rP.sp = rb0.sp - 7408#64) (hx19 : rP.x19 = sretPtr)
    (hx20 : rP.x20 = (rb0.sp - 7408#64) + 0x8b0#64) (hx21 : rP.x21 = (rb0.sp - 7408#64) + 0x298#64)
    (hx29 : rP.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimdP : SimdCsEq rb0 rP)
    (hok : ∀ (r3 : MachineRegs),
      let spF := rb0.sp - 7408#64
      r3.sp = spF → r3.x2 = bundlePtr + 0x78#64 → r3.x8 = spF + 0x298#64 → r3.x9 = spF + 0x2d8#64 →
      r3.x10 = spF + 0x308#64 → r3.x19 = sretPtr → r3.x22 = spF + 0x80#64 → r3.x23 = spF + 0x80#64 →
      r3.x27 = spF + 0x30f#64 → r3.x29 = spF + 0x1c90#64 →
      r3.simd.v0 = word128OfBytesLE ourIk.publicKey.bytes.toList 0 →
      r3.simd.v1 = word128OfBytesLE (ourIk.publicKey.bytes.toList.drop 16) 0 → SimdCsEq rb0 r3 →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x5e8#64)
        (ctx ∗ regsOwn r3 ∗ StackBelow spF rem ∗ ptsToUninit spF 0x80 ∗
          InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗ KeyPairAt (spF + 0x298#64) .full baseKp ∗
          PublicKeyAt (spF + 0x2d8#64) .full bundle.signedPreKeyPublic ∗
          ptsToU64 (spF + 0x2f8#64) .full (bundlePtr + 0x58#64) ∗ OptPreKeyIdAt (spF + 0x300#64) .full bundle.preKeyId ∗
          IdentityKeyPairAt (spF + 0x308#64) .full ourIk ourIdSk ∗
          ptsToUninit (spF + 0x348#64) 0x290 ∗ ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗ m.Heap paP saP ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x460#64)
      (ctx ∗ regsOwn rP ∗ StackBelow spF rem ∗ ptsToUninit spF 0x80 ∗
        InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗ KeyPairAt (spF + 0x298#64) .full baseKp ∗
        PublicKeyAt (spF + 0x2d8#64) .full bundle.signedPreKeyPublic ∗
        ptsToU64 (spF + 0x2f8#64) .full (bundlePtr + 0x58#64) ∗ OptPreKeyIdAt (spF + 0x300#64) .full bundle.preKeyId ∗
        ptsToUninit (spF + 0x308#64) 0x2b8 ∗ ptsToU64 (spF + 0x5c0#64) .full futPtr ∗
        ptsToU64 (spF + 0x5c8#64) .full (pl.atomAddr getIdentityKeyPairFutVtAtom.id) ∗ ptsToUninit (spF + 0x5d0#64) 8 ∗
        ptsToUninit (spF + 0x5f0#64) 0x1010 ∗ PollReadyIdentityKeyPairResultOwn m.Block (spF + 0x1600#64) (some (ourIk, ourIdSk)) ∗
        ptsToUninit (spF + 0x1648#64) 0x648 ∗ BoxedFuture16SelfOwn m.Block futPtr idPtr 1#8 ∗ m.Heap paP saP ∗ Keep) post := by
  have hcode := hrm_ctx_initiate hctx; have hv := hpl.no_veneers handshakeInitiateAtom.id 0x57c
  have _ := hcode; have _ := hv; have _ := hrem; intro spF; have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h308_64 : (spF + 0x308#64).toNat + 64 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  refine reaches_pers_extract hs.vt_get_id_kp ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  dsimp only [PollReadyIdentityKeyPairResultOwn]; sym_open_inv as ⟨pad7, _, hlpad7⟩
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, ikTail25, skHead7, mid16, w55, a63, hl25, hl7, hl16, hsrc, hdst_pk, hdst_sk⟩ :=
    split_idKp_poll_some (spF + 0x1600#64) (spF + 0x308#64) ourIk ourIdSk h308_64
  rw [List.append_assoc] at hsrc; refine reaches_apply_sub hsrc (by sep_frame; exact Entails.rfl) ?_
  have hl48 : (ikTail25 ++ (skHead7 ++ mid16)).length = 48 := (by simp [hl25, hl7, hl16]); sep_rw [Entails.of_eq (split_ptsTo_48_6x64 ((spF + 0x1600#64) + 8#64) hl48)]
  have hsp0_split : ptsToUninit spF 0x80 = (ptsToUninit spF 0x78 ∗ ptsToUninit (spF + 0x78#64) 8) := ptsToUninit_add (addr := spF) (m := 0x78) (n := 8) (by decide)
  sep_rw [Entails.of_eq hsp0_split]; sep_rw [Entails.of_eq (ok_308_split spF)]; sep_rw [Entails.of_eq (ok_5f0_split spF)]
  refine reaches_materialize_uninit (spF + 0x758#64) 7 (by sep_frame; exact Entails.rfl) fun u7 hu7 => ?_
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, rfl⟩ := obtain_bytes7 hu7
  refine reaches_materialize_uninit (spF + 0x308#64) 7 (by sep_frame; exact Entails.rfl) fun v7 hv7 => ?_
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, rfl⟩ := obtain_bytes7 hv7
  let rP' : MachineRegs := { rP with sp := spF, x19 := sretPtr, x20 := spF + 0x8b0#64, x21 := spF + 0x298#64, x29 := spF + 0x1c90#64 }
  rw [regs_eq_of_fields rP rP' (h19 := hx19) (h20 := hx20) (h21 := hx21) (h29 := hx29) (hsp := hspP)]
  dsimp only [rP', spF]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps to 0x540; simp only [readSlice_7_0_4, leBytes32_word32_4, writeSlice_7_0]
  sym_steps to 0x560; simp only [leBytes32_word32_4, writeSlice_7_3]; sym_bind_regs rPreD
  refine reaches_opt_drop_560 (rb := rPreD) (rem := rem) hctx hs.fut_drop_noop_ok hspF_al rfl
    (by dsimp only [rPreD]; sep_frame; exact Entails.rfl) fun rAD hcsD => ?_
  rw [show rPreD.sp = rb0.sp - 7408#64 from rfl]
  refine reaches_forget_boxed16Self futPtr idPtr 1#8 (by sep_frame; exact Entails.rfl) fun hfut_ne => ?_; have _ := hfut_ne
  let rAD' : MachineRegs := { rAD with sp := rb0.sp - 7408#64, x19 := sretPtr, x20 := futPtr, x21 := rPreD.x21, x22 := 0#64, x23 := pl.atomAddr getIdentityKeyPairFutVtAtom.id, x24 := rPreD.x24, x25 := rPreD.x25, x26 := rPreD.x26, x27 := rPreD.x27, x28 := rPreD.x28, x29 := (rb0.sp - 7408#64) + 0x1c90#64 }
  rw [regs_eq_of_fields rAD rAD' (h19 := hcsD.x19_eq) (h20 := hcsD.x20_eq) (h21 := hcsD.x21_eq) (h22 := hcsD.x22_eq) (h23 := hcsD.x23_eq) (h24 := hcsD.x24_eq) (h25 := hcsD.x25_eq) (h26 := hcsD.x26_eq) (h27 := hcsD.x27_eq) (h28 := hcsD.x28_eq) (h29 := hcsD.x29_eq) (hsp := hcsD.sp_eq)]
  dsimp only [rAD', rPreD]; sym_steps to 0x57c; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (dealloc_no_refund_in_hrm_ctx m futPtr 16 paP saP hpl hs.runtimeCtx hm)
  have hcsF := ‹CalleeSavedPreserved _ _›; (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_bind_regs rF
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split_ptsTo_48_6x64 ((rb0.sp - 7408#64) + 0x1608#64) hl48).symm)]
  simp only [truncate8_zeroExtend64]; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hdst_pk hdst_sk
  refine Reaches.mono_pre (by sep_perm)
    (initiate_poll_id_kp_post_580 (rb0 := rb0) (rF := rF) (rem := rem)
      (v0 := v0) (v1 := v1) (v2 := v2) (v3 := v3) (v4 := v4) (v5 := v5) (v6 := v6)
      (bs48 := ikTail25 ++ (skHead7 ++ mid16)) (b1600 := [0#8, a0, a1, a2, a3, a4, a5, a6]) (pad7 := pad7)
      (w5c0 := futPtr) (w5c8 := pl.atomAddr getIdentityKeyPairFutVtAtom.id)
      (Rest := KeyPairAt ((rb0.sp - 7408#64) + 0x298#64) .full baseKp ∗ PublicKeyAt ((rb0.sp - 7408#64) + 0x2d8#64) .full bundle.signedPreKeyPublic ∗
        ptsToU64 ((rb0.sp - 7408#64) + 0x2f8#64) .full (bundlePtr + 0x58#64) ∗ OptPreKeyIdAt ((rb0.sp - 7408#64) + 0x300#64) .full bundle.preKeyId ∗ m.Heap paP saP ∗ Keep)
      sretPtr remotePtr localPtr sessPtr idPtr bundlePtr ourIk ourIdSk hctx hsp0 hf_le hl25 hl7 hl16 (List.append_assoc _ _ _).symm rfl hlpad7 hdst_pk hdst_sk
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (by dsimp only [rF]; exact simdCsEq_of_cs (simdCsEq_of_cs hsimdP hcsD) hcsF)
      fun r3 hsp3 h2 h8 h9 h10 h19 h22 h23 h27 h29 hv0 hv1 hsimd3 =>
        Reaches.mono_pre (by sep_perm) (hok r3 hsp3 h2 h8 h9 h10 h19 h22 h23 h27 h29 hv0 hv1 hsimd3))

end LibsignalBinary.Proofs.Cli.HandshakeInitiate2b1
