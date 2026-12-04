/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.HandshakeInitiate2b -- proof-setup: allow-public-import
import LibsignalBinary.Specifications.Curve25519
import VerifiedLibraries.RustStd
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3

/-!
# `libsignal_cli_handshake::initiate` Step 2a (`+0x075c..+0x0964`) (`Cli.HandshakeInitiate2b2a`)

Proves `192`-byte PQXDH `secrets` allocation, `32`-byte `0xff` domain-separator prefix, shared
`+0x153c` DH error cleanup, and the first two X25519 `PrivateKey::calculate_agreement` calls
(`dh1`, `dh2`) for `libsignal_cli_handshake::initiate` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 200000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeInitiate2b2a

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved AbiSpec AbiCallOk CodeAtomLoaded StackBelow Reaches evalPureInstr? emp regsOwn ptsTo ptsToU8 ptsToU64 ptsToU128 ptsToUninit emp_sepConj sepConj_emp sepConj_comm sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right sepExists sepExists_intro sepExists_elim sepExists_sepConj_left sepImp sepImp_intro pure_sepConj_elim_left ptsTo_append ptsToUninit_add)
open Carbon.ObjLink (LinkPlacement relocSiteAt step_atom_pure_noReloc)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30 rdlAllocSpec_frameX16 rdlAllocSpec_frameX30)
open CryptoGames.RFC7748 (x25519Ref)
open CryptoGames.LibsignalSession (ShaCompress PublicKey PrivateKey KeyPair IdentityKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (speTagBaseWord RustBoxSliceOwn PublicKeyAt PrivateKeyAt KeyPairAt IdentityKeyAt IdentityKeyPairAt ProtoSessionData SessionRecordRawOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (OptPublicKeyAt PreKeyBundleData PollReadyUnitResultOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (CurveAgreementResultOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (privateKeyCalculateAgreementSpec_frameX16 privateKeyCalculateAgreementSpec_frameX30)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps CliExtStoresSpqr)
open LibsignalBinary.Proofs.Cli.HandshakeBase (handshakeInitiateAtom hrm_ctx_initiate hrm_memcpy_uninit_ok)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (reaches_strip_alloc_pure)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (SimdCsEq simdCsEq_v8_15 pure_eq_emp)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 dealloc_no_refund_in_hrm_ctx reaches_merge_uninit)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (SavedRegs96 split_ptsTo_word64 split_ptsTo_word128)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (reaches_forget_ptsTo_len reaches_forget_u64)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16 reaches_apply_sub)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate0 (InitiateLocals InitiateWakerSlots)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate1 (regs_eq_of_fields simdCsEq_of_cs reaches_clean_ctx sepImp_mp_swap)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate2a (InitiateParams75c initiate_err_153c)

attribute [local simp] freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30 rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  privateKeyCalculateAgreementSpec_frameX16 privateKeyCalculateAgreementSpec_frameX30
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16

@[local simp] private theorem readSlice_leBytes64_pair (a b : BitVec 64) : Carbon.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := rfl
@[local simp] private theorem word64_leBytes64_pair_0 (a b : BitVec 64) : word64OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = a := by simp
@[local simp] private theorem word64_leBytes64_pair_8 (a b : BitVec 64) : word64OfBytesLE (leBytes64 a ++ leBytes64 b) 8 = b := by simp

/-! ## 1. `InitiateParams75c` Key-Borrow Lens & `CurveAgreementResultOwn` Unpackers -/

private theorem pull_pure_mid {A : SepProp} {P : Prop} {B Q : SepProp} (h : P → A ∗ B ⊢ Q) : A ∗ ⌜P⌝ ∗ B ⊢ Q := by
  rw [← sepConj_assoc, sepConj_comm A, sepConj_assoc]; exact pure_sepConj_elim_left h
theorem mk_lens {P B R Q : SepProp} (h1 : P ⊢ B ∗ R) (h2 : R ∗ B ⊢ Q) : P ⊢ B ∗ (B -∗ Q) :=
  Entails.trans h1 (sepConj_mono_right B (sepImp_intro h2))

theorem params75c_dh_lens {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (spF kpkClonePtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair) (bundle : PreKeyBundleData) (selfS : Bool) :
    InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ⊢
      (PrivateKeyAt (spF + 0x368#64) .full ourIdSk ∗ PrivateKeyAt (spF + 0x3a8#64) .full baseKp.privateKey ∗
        PublicKeyAt (spF + 0x3c8#64) .full bundle.identityKey.publicKey ∗
        PublicKeyAt (spF + 0x3e8#64) .full bundle.signedPreKeyPublic ∗ OptPublicKeyAt (spF + 0x438#64) .full bundle.preKeyPublic) ∗
      ((PrivateKeyAt (spF + 0x368#64) .full ourIdSk ∗ PrivateKeyAt (spF + 0x3a8#64) .full baseKp.privateKey ∗
          PublicKeyAt (spF + 0x3c8#64) .full bundle.identityKey.publicKey ∗
          PublicKeyAt (spF + 0x3e8#64) .full bundle.signedPreKeyPublic ∗ OptPublicKeyAt (spF + 0x438#64) .full bundle.preKeyPublic) -∗
        InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS) := by
  unfold InitiateParams75c IdentityKeyPairAt KeyPairAt IdentityKeyAt; conv_lhs => simp only [sepConj_assoc]
  refine pure_sepConj_elim_left fun h0 => ?_; rw [pure_eq_emp h0]; simp only [emp_sepConj]
  refine pure_sepConj_elim_left fun h1 => ?_; rw [pure_eq_emp h1]; simp only [emp_sepConj]
  rw [← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc]
  refine pull_pure_mid fun h2 => ?_; rw [pure_eq_emp h2]; simp only [emp_sepConj]; conv_lhs => simp only [sepConj_assoc]
  rw [← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc]
  refine pull_pure_mid fun h3 => ?_; rw [pure_eq_emp h3]; simp only [emp_sepConj, BitVec.add_assoc, BitVec.reduceAdd]
  refine mk_lens (by sep_frame; exact Entails.rfl) ?_; sep_perm

theorem w1_and_ff_32 {w1 : BitVec 64} (hw1 : w1.truncate 8 = 3#8) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 w1) &&& 1095216660735#64) = 3#32 := by
  ext i hi
  dsimp only [BitVec.truncate, BitVec.zeroExtend] at hw1 ⊢
  simp only [BitVec.getElem_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  by_cases h8 : i < 8
  · have hm : (1095216660735#64).getLsbD i = true ∧ i < 64 := by clear hw1 w1; revert i hi h8; decide
    have hc : (3#32)[i]'hi = (3#8)[i]'h8 := by clear hw1 w1 hm; revert i hi h8; decide
    have hbit := congrArg (fun (x : BitVec 8) => x[i]'h8) hw1
    simp only [BitVec.getElem_setWidth] at hbit
    simp only [hm.1, hm.2, decide_true, Bool.true_and, Bool.and_true, hc, hbit]
  · have hm : (1095216660735#64).getLsbD i = false ∧ (3#32)[i]'hi = false := by clear hw1 w1; revert i hi h8; decide
    simp only [hm.1, hm.2, Bool.and_false]

theorem curveAgr_err_open (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (pa sa : Nat) (sret : BitVec 64) (sk : PrivateKey) (pk : PublicKey)
    (herr : ((x25519Ref sk.bytes pk.bytes).toList == List.replicate 32 0#8) = true) :
    CurveAgreementResultOwn heap block pa sa sret sk pk ⊢ ∃ₛ w1 w2 : BitVec 64, ⌜w1.truncate 8 = 3#8⌝ ∗
      ptsToU64 sret .full 1#64 ∗ ptsToU64 (sret + 8#64) .full w1 ∗ ptsToU64 (sret + 16#64) .full w2 ∗ heap pa sa := by
  dsimp only [CurveAgreementResultOwn]; rw [herr]; simp only [↓reduceIte]
  refine sepExists_elim fun pad15 => pure_sepConj_elim_left fun ⟨_, hl15⟩ => ?_
  have hl16 : (3#8 :: pad15).length = 16 := by simp [hl15]
  have hsp : ptsTo (sret + 8#64) .full (3#8 :: pad15) =
      (ptsToU64 (sret + 8#64) .full (word64OfBytesLE (3#8 :: pad15) 0) ∗ ptsToU64 (sret + 16#64) .full (word64OfBytesLE ((3#8 :: pad15).drop 8) 0)) := by
    rw [split_ptsTo_word64 (sret + 8#64) (n := 8) hl16, split_ptsTo_word64 ((sret + 8#64) + 8#64) (n := 0) (by simp [hl15]),
      List.eq_nil_of_length_eq_zero (by simp [hl15] : (((3#8 :: pad15).drop 8).drop 8).length = 0), Carbon.ptsTo_nil, sepConj_emp]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hw1 : (word64OfBytesLE (3#8 :: pad15) 0).truncate 8 = 3#8 := by
    have hle := Carbon.Pure.leBytes64_word64OfBytesLE (xs := 3#8 :: pad15) (off := 0) (by omega)
    rw [List.drop_zero] at hle; have hhead := congrArg List.head? hle; unfold leBytes64 at hhead
    simp only [List.take_succ_cons, List.head?_cons, Option.some.injEq] at hhead
    simpa using BitVec.eq_of_toNat_eq (by simpa using congrArg BitVec.toNat hhead)
  rw [hsp]; refine Entails.trans ?_ (sepExists_intro _ (word64OfBytesLE (3#8 :: pad15) 0))
  refine Entails.trans ?_ (sepExists_intro _ (word64OfBytesLE ((3#8 :: pad15).drop 8) 0)); rw [pure_eq_emp hw1, emp_sepConj]; sep_perm

theorem curveAgr_ok_open (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (pa sa : Nat) (sret : BitVec 64) (sk : PrivateKey) (pk : PublicKey)
    (hok : ((x25519Ref sk.bytes pk.bytes).toList == List.replicate 32 0#8) = false) :
    CurveAgreementResultOwn heap block pa sa sret sk pk ⊢ ∃ₛ dhPtr : BitVec 64, ⌜dhPtr ≠ 0#64 ∧ dhPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
      ptsToU64 sret .full 0#64 ∗ ptsToU64 (sret + 8#64) .full dhPtr ∗ ptsToU64 (sret + 16#64) .full 32#64 ∗
      ptsTo dhPtr .full (x25519Ref sk.bytes pk.bytes).toList ∗ block dhPtr 32 ∗ heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) := by
  dsimp only [CurveAgreementResultOwn]; rw [hok]; simp only [Bool.false_eq_true, ↓reduceIte]
  refine pure_sepConj_elim_left fun _ => ?_; unfold RustBoxSliceOwn
  rw [← sepConj_assoc, sepConj_comm (ptsToU64 sret .full 0#64), sepConj_assoc, sepExists_sepConj_left]
  refine sepExists_elim fun dhPtr => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨_, _, hne, hbnd⟩ => ?_
  have hl32 : (x25519Ref sk.bytes pk.bytes).toList.length = 32 := (x25519Ref sk.bytes pk.bytes).2
  simp only [hl32, show (32 = 0) = False by decide, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd] at hbnd ⊢
  refine Entails.trans ?_ (sepExists_intro _ dhPtr); rw [pure_eq_emp ⟨hne, hbnd⟩, emp_sepConj]; sep_perm

/-! ## 2. Pure Stage-2 Evaluator & Shared `+0x153c` Cleanup -/

/-- Pure predicate matching `handshakeInitEval`'s `dh1..dh4` branches. -/
@[expose] def dhStageEval (ourIdSk : PrivateKey) (baseKp : KeyPair) (bundle : PreKeyBundleData) :
    Option (List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × Option (List (BitVec 8))) :=
  let dh1 := (x25519Ref ourIdSk.bytes bundle.signedPreKeyPublic.bytes).toList
  if dh1 == List.replicate 32 0#8 then none else
  let dh2 := (x25519Ref baseKp.privateKey.bytes bundle.identityKey.publicKey.bytes).toList
  if dh2 == List.replicate 32 0#8 then none else
  let dh3 := (x25519Ref baseKp.privateKey.bytes bundle.signedPreKeyPublic.bytes).toList
  if dh3 == List.replicate 32 0#8 then none else
  match bundle.preKeyPublic with
  | none => some (dh1, dh2, dh3, none)
  | some opkPk =>
    let dh4 := (x25519Ref baseKp.privateKey.bytes opkPk.bytes).toList
    if dh4 == List.replicate 32 0#8 then none else some (dh1, dh2, dh3, some dh4)

set_option maxHeartbeats 400000 in
theorem dh_finish_err_153c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Frame Out : SepProp} {rb0 rb : MachineRegs} {rem pa sa : Nat}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr secBuf : BitVec 64)
    (w1608 w1610 w1c70 : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair)
    (bundle : PreKeyBundleData) (selfS : Bool)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : 128 + m.freeStackNeed ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hkpk_len : bundle.kyberPreKeyPublicRaw.length = 1568) (hsec_ne : secBuf ≠ 0#64)
    (hsp : rb.sp = rb0.sp - 7408#64) (hx1 : rb.x1 = 192#64) (hx19 : rb.x19 = sretPtr)
    (hx23 : rb.x23 = (rb0.sp - 7408#64) + 0x80#64) (hx25 : rb.x25 = secBuf)
    (hx26 : rb.x26 = speTagBaseWord + 10#64) (hsimd : SimdCsEq rb0 rb)
    (hwand : PollReadyUnitResultOwn m.Block sretPtr false ∗ m.Heap pa sa ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x153c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗
        ptsToUninit spF 0x78 ∗ ptsToU64 (spF + 0x78#64) .full (spF + 0x3c8#64) ∗
        InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗
        (PrivateKeyAt (spF + 0x368#64) .full ourIdSk ∗ PrivateKeyAt (spF + 0x3a8#64) .full baseKp.privateKey ∗
          PublicKeyAt (spF + 0x3c8#64) .full bundle.identityKey.publicKey ∗
          PublicKeyAt (spF + 0x3e8#64) .full bundle.signedPreKeyPublic ∗ OptPublicKeyAt (spF + 0x438#64) .full bundle.preKeyPublic) ∗
        ((PrivateKeyAt (spF + 0x368#64) .full ourIdSk ∗ PrivateKeyAt (spF + 0x3a8#64) .full baseKp.privateKey ∗
            PublicKeyAt (spF + 0x3c8#64) .full bundle.identityKey.publicKey ∗
            PublicKeyAt (spF + 0x3e8#64) .full bundle.signedPreKeyPublic ∗ OptPublicKeyAt (spF + 0x438#64) .full bundle.preKeyPublic) -∗
          InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS) ∗
        InitiateWakerSlots pl spF ∗ ptsToUninit (spF + 0x5f0#64) 0x3b0 ∗
        ptsToUninit (spF + 0x9a0#64) 32 ∗ ptsToUninit (spF + 0x9c0#64) 0xc40 ∗
        ptsToU64 (spF + 0x1600#64) .full 1#64 ∗ ptsToU64 (spF + 0x1608#64) .full w1608 ∗
        ptsToU64 (spF + 0x1610#64) .full w1610 ∗ ptsToUninit (spF + 0x1618#64) 0x648 ∗
        ptsTo (spF + 0x1c60#64) .full (leBytes64 192#64 ++ leBytes64 secBuf) ∗
        ptsToU64 (spF + 0x1c70#64) .full w1c70 ∗ ptsToUninit (spF + 0x1c78#64) 0x18 ∗
        SavedRegs96 (spF + 0x1c90#64) rb0 ∗ ptsToUninit secBuf 192 ∗ m.Block secBuf 192 ∗ m.Heap pa sa ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out) := by
  intro spF
  refine reaches_apply_sub (sepImp_mp_swap
    (PrivateKeyAt (spF + 0x368#64) .full ourIdSk ∗ PrivateKeyAt (spF + 0x3a8#64) .full baseKp.privateKey ∗
      PublicKeyAt (spF + 0x3c8#64) .full bundle.identityKey.publicKey ∗
      PublicKeyAt (spF + 0x3e8#64) .full bundle.signedPreKeyPublic ∗ OptPublicKeyAt (spF + 0x438#64) .full bundle.preKeyPublic)
    (InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS)) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x78#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x78 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x1600#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x1608#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x1610#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x1c60#64) 16 (bs := leBytes64 192#64 ++ leBytes64 secBuf) rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x1c70#64) _ (by sep_frame; exact Entails.rfl) ?_
  have h5f0_merge : (ptsToUninit (spF + 0x5f0#64) 0x3b0 ∗ ptsToUninit (spF + 0x9a0#64) 32 ∗ ptsToUninit (spF + 0x9c0#64) 0xc40 ∗
      ptsToUninit (spF + 0x1600#64) 8 ∗ ptsToUninit (spF + 0x1608#64) 8 ∗ ptsToUninit (spF + 0x1610#64) 8 ∗ ptsToUninit (spF + 0x1618#64) 0x648 ∗
      ptsToUninit (spF + 0x1c60#64) 16 ∗ ptsToUninit (spF + 0x1c70#64) 8 ∗ ptsToUninit (spF + 0x1c78#64) 0x18) ⊢ ptsToUninit (spF + 0x5f0#64) 0x16a0 := by
    rw [ptsToUninit_add (addr := spF + 0x5f0#64) (m := 0x3b0) (n := 0x12f0) (by decide), ptsToUninit_add (addr := (spF + 0x5f0#64) + 0x3b0#64) (m := 32) (n := 0x12d0) (by decide),
      ptsToUninit_add (addr := ((spF + 0x5f0#64) + 0x3b0#64) + 32#64) (m := 0xc40) (n := 0x690) (by decide), ptsToUninit_add (addr := (((spF + 0x5f0#64) + 0x3b0#64) + 32#64) + 0xc40#64) (m := 8) (n := 0x688) (by decide),
      ptsToUninit_add (addr := ((((spF + 0x5f0#64) + 0x3b0#64) + 32#64) + 0xc40#64) + 8#64) (m := 8) (n := 0x680) (by decide), ptsToUninit_add (addr := (((((spF + 0x5f0#64) + 0x3b0#64) + 32#64) + 0xc40#64) + 8#64) + 8#64) (m := 8) (n := 0x678) (by decide),
      ptsToUninit_add (addr := ((((((spF + 0x5f0#64) + 0x3b0#64) + 32#64) + 0xc40#64) + 8#64) + 8#64) + 8#64) (m := 0x648) (n := 0x30) (by decide), ptsToUninit_add (addr := (((((((spF + 0x5f0#64) + 0x3b0#64) + 32#64) + 0xc40#64) + 8#64) + 8#64) + 8#64) + 0x648#64) (m := 16) (n := 0x20) (by decide),
      ptsToUninit_add (addr := ((((((((spF + 0x5f0#64) + 0x3b0#64) + 32#64) + 0xc40#64) + 8#64) + 8#64) + 8#64) + 0x648#64) + 16#64) (m := 8) (n := 0x18) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  refine reaches_apply_sub h5f0_merge (by sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by simp only [Nat.reduceAdd]; sep_perm)
    (initiate_err_153c (rb := rb) (pa := pa) (sa := sa) (Frame := Frame) sretPtr remotePtr localPtr sessPtr idPtr
      bundlePtr kpkClonePtr secBuf ourIk ourIdSk baseKp bundle selfS prev curr hpl hctx hm hs
      hsp0 hf_le hrem hsret_al hsret_48 hkpk_len hsec_ne hsp hx1 hx19 hx23 hx25 hx26 hsimd hwand)

/-! ## 3. Step 2a (`+0x075c..+0x0964`): `secBuf` Alloc + `dh1` + `dh2` -/

theorem reaches_mono_pre' {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {pre1 pre2 : SepProp}
    {post : BitVec 64 → SepProp} (hr : Reaches onExit pc pre2 post) (h : pre1 ⊢ pre2) : Reaches onExit pc pre1 post :=
  Reaches.mono_pre h hr
theorem sub_step {a b c k m n : Nat} (hmn : k + m = n) (h1 : a - k ≤ b) (h2 : b - m ≤ c) : a - n ≤ c := by
  rw [← hmn, ← Nat.sub_sub]; exact Nat.le_trans (Nat.sub_le_sub_right h1 m) h2
theorem le_sub_of_le {a b k m n : Nat} (hmn : m + k = n) (hna : n ≤ a) (h : a - k ≤ b) : m ≤ b :=
  Nat.le_trans (Nat.le_sub_of_add_le (hmn ▸ hna)) h
theorem sub_mono_l {a b k n : Nat} (hkn : k ≤ n) (h : a - k ≤ b) : a - n ≤ b :=
  Nat.le_trans (Nat.sub_le_sub_left hkn a) h

theorem step_and_x9_xzr_a28 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded handshakeInitiateAtom pl)
    (hcont : Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0xa2c#64) (ctx ∗ regsOwn { rb with x9 := 0#64 } ∗ R) post) :
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0xa28#64) (ctx ∗ regsOwn rb ∗ R) post := by
  refine step_atom_pure_noReloc (off := 0xa28) hcode (by decide) (by decide) (by decide) (by decide)
    (show Arm64.decode (word32OfBytesLE handshakeInitiateAtom.bytes 0xa28) = some (.logicalImm .W64 .AND .x9 .xzr 255#64) by decide) rfl ?_
  change Reaches onExit ((pl.atomAddr handshakeInitiateAtom.id + 0xa28#64) + 4#64) (ctx ∗ regsOwn { rb with x9 := (0#64 : BitVec 64) &&& 255#64 } ∗ R) post
  rw [show (0#64 : BitVec 64) &&& 255#64 = 0#64 by decide, show (pl.atomAddr handshakeInitiateAtom.id + 0xa28#64) + 4#64 = pl.atomAddr handshakeInitiateAtom.id + 0xa2c#64 by bv_omega]
  exact hcont

theorem step_and_x9_xzr_aec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded handshakeInitiateAtom pl)
    (hcont : Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0xaf0#64) (ctx ∗ regsOwn { rb with x9 := 0#64 } ∗ R) post) :
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0xaec#64) (ctx ∗ regsOwn rb ∗ R) post := by
  refine step_atom_pure_noReloc (off := 0xaec) hcode (by decide) (by decide) (by decide) (by decide)
    (show Arm64.decode (word32OfBytesLE handshakeInitiateAtom.bytes 0xaec) = some (.logicalImm .W64 .AND .x9 .xzr 255#64) by decide) rfl ?_
  change Reaches onExit ((pl.atomAddr handshakeInitiateAtom.id + 0xaec#64) + 4#64) (ctx ∗ regsOwn { rb with x9 := (0#64 : BitVec 64) &&& 255#64 } ∗ R) post
  rw [show (0#64 : BitVec 64) &&& 255#64 = 0#64 by decide, show (pl.atomAddr handshakeInitiateAtom.id + 0xaec#64) + 4#64 = pl.atomAddr handshakeInitiateAtom.id + 0xaf0#64 by bv_omega]
  exact hcont

set_option maxHeartbeats 400000 in
private theorem dh1_err_7a4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {R : SepProp} {rb0 r : MachineRegs} {rem : Nat}
    {post : BitVec 64 → SepProp} (sretPtr secBuf : BitVec 64) {w1 w2 : BitVec 64}
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hw1 : w1.truncate 8 = 3#8)
    (hsp : r.sp = rb0.sp - 7408#64) (hx19 : r.x19 = sretPtr)
    (hx23 : r.x23 = (rb0.sp - 7408#64) + 0x80#64) (hx25 : r.x25 = secBuf) (hsimd : SimdCsEq rb0 r)
    (hk : ∀ rE : MachineRegs,
      let spF := rb0.sp - 7408#64
      rE.sp = spF → rE.x1 = 192#64 → rE.x19 = sretPtr → rE.x23 = spF + 0x80#64 →
      rE.x25 = secBuf → rE.x26 = speTagBaseWord + 10#64 → SimdCsEq rb0 rE →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x153c#64)
        (ctx ∗ regsOwn rE ∗ StackBelow spF rem ∗ ptsToU64 (spF + 0x1600#64) .full 1#64 ∗
          ptsToU64 (spF + 0x1608#64) .full w1 ∗ ptsToU64 (spF + 0x1610#64) .full w2 ∗ R) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x7a4#64)
      (ctx ∗ regsOwn r ∗ StackBelow spF rem ∗ ptsToU64 (spF + 0x1600#64) .full 1#64 ∗
        ptsToU64 (spF + 0x1608#64) .full w1 ∗ ptsToU64 (spF + 0x1610#64) .full w2 ∗ R) post := by
  have hcode := hrm_ctx_initiate hctx; have _ := hcode; have _ := hsp0; have _ := hf_le; intro spF
  let r' : MachineRegs := { r with sp := spF, x19 := sretPtr, x23 := spF + 0x80#64, x25 := secBuf }
  rw [regs_eq_of_fields r r' (h19 := hx19) (h23 := hx23) (h25 := hx25) (hsp := hsp)]; dsimp only [r', spF]
  sym_steps to 0x7bc; rw [w1_and_ff_32 hw1]; sym_steps to 0x153c; sym_bind_regs rE
  exact Reaches.mono_pre (by sep_perm) (hk rE rfl rfl rfl rfl rfl rfl (simdCsEq_v8_15 hsimd))

set_option maxHeartbeats 400000 in
private theorem dh2_err_87c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {R : SepProp} {rb0 r : MachineRegs} {rem : Nat}
    {post : BitVec 64 → SepProp} (sretPtr secBuf : BitVec 64) {w1 w2 : BitVec 64}
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hsec_ne : secBuf ≠ 0#64) (hw1 : w1.truncate 8 = 3#8)
    (hsp : r.sp = rb0.sp - 7408#64) (hx19 : r.x19 = sretPtr)
    (hx23 : r.x23 = (rb0.sp - 7408#64) + 0x80#64) (hx29 : r.x29 = (rb0.sp - 7408#64) + 0x1c90#64)
    (hsimd : SimdCsEq rb0 r)
    (hk : ∀ rE : MachineRegs,
      let spF := rb0.sp - 7408#64
      rE.sp = spF → rE.x1 = 192#64 → rE.x19 = sretPtr → rE.x23 = spF + 0x80#64 →
      rE.x25 = secBuf → rE.x26 = speTagBaseWord + 10#64 → SimdCsEq rb0 rE →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x153c#64)
        (ctx ∗ regsOwn rE ∗ StackBelow spF rem ∗
          ptsToU64 (spF + 0x1600#64) .full 1#64 ∗ ptsToU64 (spF + 0x1608#64) .full w1 ∗
          ptsToU64 (spF + 0x1610#64) .full w2 ∗
          ptsTo (spF + 0x1c60#64) .full (leBytes64 192#64 ++ leBytes64 secBuf) ∗ R) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x87c#64)
      (ctx ∗ regsOwn r ∗ StackBelow spF rem ∗
        ptsToU64 (spF + 0x1600#64) .full 1#64 ∗ ptsToU64 (spF + 0x1608#64) .full w1 ∗
        ptsToU64 (spF + 0x1610#64) .full w2 ∗
        ptsTo (spF + 0x1c60#64) .full (leBytes64 192#64 ++ leBytes64 secBuf) ∗ R) post := by
  have hcode := hrm_ctx_initiate hctx; have _ := hcode; have _ := hsp0; have _ := hf_le; have _ := hsec_ne; intro spF
  let r' : MachineRegs := { r with sp := spF, x19 := sretPtr, x23 := spF + 0x80#64, x29 := spF + 0x1c90#64 }
  rw [regs_eq_of_fields r r' (h19 := hx19) (h23 := hx23) (h29 := hx29) (hsp := hsp)]; dsimp only [r', spF]
  sym_steps to 0x894; rw [w1_and_ff_32 hw1]
  sym_steps to 0xa28
  refine step_and_x9_xzr_a28 hcode ?_
  sym_steps to 0x153c; sym_bind_regs rE
  exact Reaches.mono_pre (by sep_perm)
    (hk rE rfl rfl rfl rfl rfl rfl (simdCsEq_v8_15 hsimd))

set_option maxHeartbeats 400000 in
private theorem initiate_dh2_854_to_964 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP abortPre Keep : SepProp} {rb0 rMid : MachineRegs} {rem paB saB : Nat} {post : BitVec 64 → SepProp}
    (sretPtr secBuf : BitVec 64)
    (ourIdSk : PrivateKey) (baseKp : KeyPair) (bundle : PreKeyBundleData)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 4352 + m.mallocStackNeed + m.freeStackNeed ≤ rem)
    (hdh1 : ((x25519Ref ourIdSk.bytes bundle.signedPreKeyPublic.bytes).toList == List.replicate 32 0#8) = false)
    (hsec_ne : secBuf ≠ 0#64) (hsec_bnd : secBuf.toNat + 192 ≤ 2 ^ 64)
    (hpaB : 207872 ≤ paB) (hsaB : 32 ≤ saB)
    (hsp : rMid.sp = rb0.sp - 7408#64) (hx19 : rMid.x19 = sretPtr)
    (hx20 : rMid.x20 = (rb0.sp - 7408#64) + 0x348#64) (hx21 : rMid.x21 = (rb0.sp - 7408#64) + 0x388#64)
    (hx22 : rMid.x22 = (rb0.sp - 7408#64) + 0x408#64) (hx23 : rMid.x23 = (rb0.sp - 7408#64) + 0x80#64)
    (hx24 : rMid.x24 = (rb0.sp - 7408#64) + 0x3e8#64) (hx25 : rMid.x25 = secBuf)
    (hx26 : rMid.x26 = 64#64) (hx29 : rMid.x29 = (rb0.sp - 7408#64) + 0x1c90#64)
    (hsimd : SimdCsEq rb0 rMid)
    (herr_k : ∀ (w1 w2 : BitVec 64) (rE : MachineRegs), let spF := rb0.sp - 7408#64
      dhStageEval ourIdSk baseKp bundle = none →
      rE.sp = spF → rE.x1 = 192#64 → rE.x19 = sretPtr → rE.x23 = spF + 0x80#64 →
      rE.x25 = secBuf → rE.x26 = speTagBaseWord + 10#64 → SimdCsEq rb0 rE →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x153c#64)
        (ctx ∗ regsOwn rE ∗ StackBelow spF rem ∗ ptsToU64 (spF + 0x78#64) .full (spF + 0x3c8#64) ∗
          PrivateKeyAt (spF + 0x3a8#64) .full baseKp.privateKey ∗ PublicKeyAt (spF + 0x3c8#64) .full bundle.identityKey.publicKey ∗
          ptsToUninit (spF + 0x9a0#64) 32 ∗ ptsToU64 (spF + 0x1600#64) .full 1#64 ∗
          ptsToU64 (spF + 0x1608#64) .full w1 ∗ ptsToU64 (spF + 0x1610#64) .full w2 ∗
          ptsTo (spF + 0x1c60#64) .full (leBytes64 192#64 ++ leBytes64 secBuf) ∗
          ptsToU64 (spF + 0x1c70#64) .full 64#64 ∗ ptsToUninit secBuf 192 ∗ m.Heap paB saB ∗ Keep) post)
    (hok : ∀ paC saC (r6 : MachineRegs), let spF := rb0.sp - 7408#64
      let dh1 := (x25519Ref ourIdSk.bytes bundle.signedPreKeyPublic.bytes).toList
      let dh2 := (x25519Ref baseKp.privateKey.bytes bundle.identityKey.publicKey.bytes).toList
      (dh2 == List.replicate 32 0#8) = false → paB - 207872 ≤ paC → saB - 32 ≤ saC →
      r6.sp = spF → r6.x19 = sretPtr → r6.x20 = spF + 0x348#64 → r6.x21 = spF + 0x388#64 →
      r6.x22 = spF + 0x408#64 → r6.x23 = spF + 0x80#64 → r6.x24 = spF + 0x3e8#64 →
      r6.x25 = secBuf → r6.x26 = 96#64 → r6.x29 = spF + 0x1c90#64 → SimdCsEq rb0 r6 →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x964#64)
        (ctx ∗ regsOwn r6 ∗ StackBelow spF rem ∗ ptsToU64 (spF + 0x78#64) .full (spF + 0x3c8#64) ∗
          PrivateKeyAt (spF + 0x3a8#64) .full baseKp.privateKey ∗ PublicKeyAt (spF + 0x3c8#64) .full bundle.identityKey.publicKey ∗
          PrivateKeyAt (spF + 0x9a0#64) .full baseKp.privateKey ∗ ptsToUninit (spF + 0x1600#64) 24 ∗
          ptsTo (spF + 0x1c60#64) .full (leBytes64 192#64 ++ leBytes64 secBuf) ∗ ptsToU64 (spF + 0x1c70#64) .full 96#64 ∗
          ptsTo secBuf .full (List.replicate 32 0xff#8 ++ dh1 ++ dh2) ∗ ptsToUninit (secBuf + 96#64) 96 ∗
          m.Heap paC saC ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    let dh1 := (x25519Ref ourIdSk.bytes bundle.signedPreKeyPublic.bytes).toList
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x854#64)
      (ctx ∗ regsOwn rMid ∗ StackBelow spF rem ∗ ptsToU64 (spF + 0x78#64) .full (spF + 0x3c8#64) ∗
        PrivateKeyAt (spF + 0x3a8#64) .full baseKp.privateKey ∗ PublicKeyAt (spF + 0x3c8#64) .full bundle.identityKey.publicKey ∗
        ptsToUninit (spF + 0x9a0#64) 16 ∗ ptsToUninit (spF + 0x9b0#64) 16 ∗ ptsToUninit (spF + 0x1600#64) 24 ∗
        ptsTo (spF + 0x1c60#64) .full (leBytes64 192#64 ++ leBytes64 secBuf) ∗ ptsToU64 (spF + 0x1c70#64) .full 64#64 ∗
        ptsTo secBuf .full (List.replicate 32 0xff#8) ∗ ptsTo (secBuf + 32#64) .full dh1 ∗
        ptsToUninit (secBuf + 64#64) 32 ∗ ptsToUninit (secBuf + 96#64) 96 ∗ m.Heap paB saB ∗ Keep) post := by
  have hcode := hrm_ctx_initiate hctx
  have hv6 := hpl.no_veneers handshakeInitiateAtom.id 0x878
  have hv7 := hpl.no_veneers handshakeInitiateAtom.id 0x8dc
  have hv8 := hpl.no_veneers handshakeInitiateAtom.id 0x8f4
  have _ := hcode; have _ := hsp0; have _ := hrem; have _ := hv6; have _ := hv7; have _ := hv8; have _ := hsec_ne; have _ := hsec_bnd
  have hc32 : mallocPhysCost 32 ≤ 207872 ∧ mallocSlotsCost 32 ≤ 32 := ⟨by decide, by decide⟩
  intro spF dh1
  let rM' : MachineRegs := { rMid with sp := spF, x19 := sretPtr, x20 := spF + 0x348#64, x21 := spF + 0x388#64, x22 := spF + 0x408#64, x23 := spF + 0x80#64, x24 := spF + 0x3e8#64, x25 := secBuf, x26 := 64#64, x29 := spF + 0x1c90#64 }
  rw [regs_eq_of_fields rMid rM' (h19 := hx19) (h20 := hx20) (h21 := hx21) (h22 := hx22)
    (h23 := hx23) (h24 := hx24) (h25 := hx25) (h26 := hx26) (h29 := hx29) (hsp := hsp)]
  dsimp only [rM', spF]
  have hsp32 : ∀ p : BitVec 64, ptsTo p .full baseKp.privateKey.bytes.toList =
      (ptsToU128 p .full (word128OfBytesLE baseKp.privateKey.bytes.toList 0) ∗
        ptsToU128 (p + 16#64) .full (word128OfBytesLE (baseKp.privateKey.bytes.toList.drop 16) 0)) := by
    intro p
    have hlen32 : baseKp.privateKey.bytes.toList.length = 32 := by simp
    rw [split_ptsTo_word128 p (n := 16) hlen32,
      split_ptsTo_word128 (p + 16#64) (n := 0) (by simp [hlen32]),
      List.eq_nil_of_length_eq_zero (by simp [hlen32] : ((baseKp.privateKey.bytes.toList.drop 16).drop 16).length = 0),
      Carbon.ptsTo_nil, sepConj_emp]
  refine reaches_apply_sub (show PrivateKeyAt ((rb0.sp - 7408#64) + 0x3a8#64) .full baseKp.privateKey ⊢
      ⌜((rb0.sp - 7408#64) + 0x3a8#64).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo ((rb0.sp - 7408#64) + 0x3a8#64) .full baseKp.privateKey.bytes.toList from Entails.rfl)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨h3a8_bnd⟩
  sep_rw [Entails.of_eq (hsp32 ((rb0.sp - 7408#64) + 0x3a8#64))]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_steps to 0x878
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (hsp32 ((rb0.sp - 7408#64) + 0x3a8#64)).symm)]
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (hsp32 ((rb0.sp - 7408#64) + 0x9a0#64)).symm)]
  have hfold_3a8 : ptsTo ((rb0.sp - 7408#64) + 0x3a8#64) .full baseKp.privateKey.bytes.toList ⊢
      PrivateKeyAt ((rb0.sp - 7408#64) + 0x3a8#64) .full baseKp.privateKey := by
    dsimp only [PrivateKeyAt]; rw [pure_eq_emp h3a8_bnd, emp_sepConj]; exact Entails.rfl
  have hfold_9a0 : ptsTo ((rb0.sp - 7408#64) + 0x9a0#64) .full baseKp.privateKey.bytes.toList ⊢
      PrivateKeyAt ((rb0.sp - 7408#64) + 0x9a0#64) .full baseKp.privateKey := by
    dsimp only [PrivateKeyAt]; rw [pure_eq_emp (by bv_omega), emp_sepConj]; exact Entails.rfl
  refine reaches_apply_sub hfold_3a8 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub hfold_9a0 (by sep_frame; exact Entails.rfl) ?_
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hproto.private_key_calc_agr_ok ((rb0.sp - 7408#64) + 0x1600#64)
    ((rb0.sp - 7408#64) + 0x9a0#64) ((rb0.sp - 7408#64) + 0x3c8#64) .full .full
    baseKp.privateKey bundle.identityKey.publicKey paB saB)
  have hcs2 := ‹CalleeSavedPreserved _ _›
  let dh2 := (x25519Ref baseKp.privateKey.bytes bundle.identityKey.publicKey.bytes).toList
  cases hdh2 : dh2 == List.replicate 32 0#8
  · refine reaches_apply_sub (curveAgr_ok_open m.Heap m.Block paB saB ((rb0.sp - 7408#64) + 0x1600#64) baseKp.privateKey bundle.identityKey.publicKey hdh2)
      (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨dh2Ptr, hdh2_ne, hdh2_bnd⟩; have _ := hdh2_ne; have _ := hdh2_bnd
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_steps to 0x8dc; sym_bind_regs rM2
    have hl2len : dh2.length = 32 := List.Vector.toList_length _
    have hl2 : (32#64 : BitVec 64) = BitVec.ofNat 64 dh2.length := by rw [hl2len]
    have hdst_mc2 : rM2.x0.toNat + (BitVec.ofNat 64 dh2.length).toNat ≤ 2 ^ 64 := by rw [hl2len]; change rM2.x0.toNat + 32 ≤ 2 ^ 64; dsimp only [rM2]; bv_omega
    have hsrc_mc2 : rM2.x1.toNat + (BitVec.ofNat 64 dh2.length).toNat ≤ 2 ^ 64 := by rw [hl2len]; change rM2.x1.toNat + 32 ≤ 2 ^ 64; dsimp only [rM2]; omega
    have hlen_mc2 : dh2.length = (BitVec.ofNat 64 dh2.length).toNat := by rw [hl2len]; rfl
    rw [regs_eq_of_fields rM2 { rM2 with x2 := BitVec.ofNat 64 dh2.length } (h2 := hl2)]
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (hrm_memcpy_uninit_ok .full dh2 hpl hctx)
    have hcsM2 := ‹CalleeSavedPreserved _ _›
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_steps to 0x8f4
    refine reaches_forget_ptsTo_len dh2Ptr 32 (bs := dh2) hl2len (by sep_frame; exact Entails.rfl) ?_
    let paC := paB - mallocPhysCost 32
    let saC := saB - mallocSlotsCost 32
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (dealloc_no_refund_in_hrm_ctx m dh2Ptr 32 paC saC hpl hs.runtimeCtx hm)
    have hcsD2 := ‹CalleeSavedPreserved _ _›
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_steps to 0x964; sym_bind_regs rOut
    refine reaches_forget_u64 ((rb0.sp - 7408#64) + 0x1600#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 ((rb0.sp - 7408#64) + 0x1608#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 ((rb0.sp - 7408#64) + 0x1610#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit ((rb0.sp - 7408#64) + 0x1600#64) 8 8 (by decide)
      (by rw [show ((rb0.sp - 7408#64) + 0x1600#64) + 8#64 = (rb0.sp - 7408#64) + 0x1608#64 by rw [BitVec.add_assoc]; rfl]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit ((rb0.sp - 7408#64) + 0x1600#64) 16 8 (by decide)
      (by rw [show ((rb0.sp - 7408#64) + 0x1600#64) + 16#64 = (rb0.sp - 7408#64) + 0x1610#64 by rw [BitVec.add_assoc]; rfl]; sep_frame; exact Entails.rfl) ?_
    have hjoin_sec : (ptsTo secBuf .full (List.replicate 32 0xff#8) ∗
        ptsTo (secBuf + 32#64) .full dh1 ∗ ptsTo (secBuf + 64#64) .full dh2) =
        ptsTo secBuf .full (List.replicate 32 0xff#8 ++ dh1 ++ dh2) := by
      have j1 := (ptsTo_append (addr := secBuf) (dq := .full) (bs1 := List.replicate 32 0xff#8) (bs2 := dh1)
        (by simp only [List.length_replicate, dh1, List.Vector.toList_length]; decide)).symm
      rw [show BitVec.ofNat 64 (List.replicate 32 0xff#8).length = 32#64 from rfl] at j1
      have j2 := (ptsTo_append (addr := secBuf) (dq := .full) (bs1 := List.replicate 32 0xff#8 ++ dh1) (bs2 := dh2)
        (by simp only [List.length_append, List.length_replicate, dh1, dh2, List.Vector.toList_length]; decide)).symm
      rw [show BitVec.ofNat 64 (List.replicate 32 0xff#8 ++ dh1).length = 64#64 by
        simp only [List.length_append, List.length_replicate, dh1, List.Vector.toList_length]] at j2
      rw [← sepConj_assoc, j1, j2]
    sep_rw [Entails.of_eq hjoin_sec]
    have hsimd_out : SimdCsEq rb0 rOut := by
      dsimp only [rOut]
      exact simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs hsimd hcs2) hcsM2) hcsD2
    refine Reaches.mono_pre ?_
      (hok paC saC rOut hdh2 (by omega) (by omega)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hsimd_out)
    simp only [Nat.reduceAdd]; sep_perm
  · refine reaches_apply_sub (curveAgr_err_open m.Heap m.Block paB saB ((rb0.sp - 7408#64) + 0x1600#64) baseKp.privateKey bundle.identityKey.publicKey hdh2)
      (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨w1, w2, hw1⟩
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_apply_sub (show PrivateKeyAt ((rb0.sp - 7408#64) + 0x9a0#64) .full baseKp.privateKey ⊢
        ⌜((rb0.sp - 7408#64) + 0x9a0#64).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo ((rb0.sp - 7408#64) + 0x9a0#64) .full baseKp.privateKey.bytes.toList from Entails.rfl)
      (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨_⟩
    refine reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x9a0#64) 32 (bs := baseKp.privateKey.bytes.toList) (List.Vector.toList_length _) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len secBuf 32 (bs := List.replicate 32 0xff#8) (by simp only [List.length_replicate]) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (secBuf + 32#64) 32 (bs := dh1) (List.Vector.toList_length _) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit secBuf 32 32 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit secBuf 64 32 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit secBuf 96 96 (by decide) (by sep_frame; exact Entails.rfl) ?_
    have hdn : dhStageEval ourIdSk baseKp bundle = none := by
      dsimp only [dhStageEval]; rw [hdh1]; simp only [Bool.false_eq_true, ↓reduceIte]
      change (if (dh2 == List.replicate 32 0#8) = true then none else _) = none; rw [hdh2]; rfl
    sym_bind_regs rPreE
    refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
      (dh2_err_87c (rb0 := rb0) (r := rPreE) (rem := rem) (R := _) sretPtr secBuf
        hctx hsp0 hf_le hsec_ne hw1 rfl rfl rfl rfl (simdCsEq_of_cs hsimd hcs2)
        fun rE he_sp he_1 he_19 he_23 he_25 he_26 he_simd =>
          Reaches.mono_pre (by simp only [Nat.reduceAdd]; sep_perm)
            (herr_k w1 w2 rE hdn he_sp he_1 he_19 he_23 he_25 he_26 he_simd))

set_option maxHeartbeats 400000 in
private theorem initiate_dh1_7a0_to_854 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP abortPre Keep : SepProp} {rb0 rA : MachineRegs} {rem paA saA : Nat} {post : BitVec 64 → SepProp}
    (sretPtr secBuf : BitVec 64) (ourIdSk : PrivateKey) (baseKp : KeyPair) (bundle : PreKeyBundleData)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 4352 + m.mallocStackNeed + m.freeStackNeed ≤ rem)
    (hsec_ne : secBuf ≠ 0#64) (hsec_bnd : secBuf.toNat + 192 ≤ 2 ^ 64)
    (hpaA : 207872 ≤ paA) (hsaA : 32 ≤ saA)
    (hsp : rA.sp = rb0.sp - 7408#64) (hx0 : rA.x0 = (rb0.sp - 7408#64) + 0x368#64)
    (hx1 : rA.x1 = (rb0.sp - 7408#64) + 0x3e8#64) (hx8 : rA.x8 = (rb0.sp - 7408#64) + 0x1600#64)
    (hx19 : rA.x19 = sretPtr) (hx20 : rA.x20 = (rb0.sp - 7408#64) + 0x348#64)
    (hx21 : rA.x21 = (rb0.sp - 7408#64) + 0x388#64) (hx22 : rA.x22 = (rb0.sp - 7408#64) + 0x408#64)
    (hx23 : rA.x23 = (rb0.sp - 7408#64) + 0x80#64) (hx24 : rA.x24 = (rb0.sp - 7408#64) + 0x3e8#64)
    (hx25 : rA.x25 = secBuf) (hx29 : rA.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 rA)
    (herr_k : ∀ (w1 w2 : BitVec 64) (rE : MachineRegs), let spF := rb0.sp - 7408#64
      dhStageEval ourIdSk baseKp bundle = none →
      rE.sp = spF → rE.x1 = 192#64 → rE.x19 = sretPtr → rE.x23 = spF + 0x80#64 →
      rE.x25 = secBuf → rE.x26 = speTagBaseWord + 10#64 → SimdCsEq rb0 rE →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x153c#64)
        (ctx ∗ regsOwn rE ∗ StackBelow spF rem ∗ PrivateKeyAt (spF + 0x368#64) .full ourIdSk ∗
          PublicKeyAt (spF + 0x3e8#64) .full bundle.signedPreKeyPublic ∗
          ptsToU64 (spF + 0x1600#64) .full 1#64 ∗ ptsToU64 (spF + 0x1608#64) .full w1 ∗
          ptsToU64 (spF + 0x1610#64) .full w2 ∗ ptsToU64 (spF + 0x1c70#64) .full 32#64 ∗
          ptsToUninit secBuf 192 ∗ m.Heap paA saA ∗ Keep) post)
    (hok : ∀ paB saB (rMid : MachineRegs), let spF := rb0.sp - 7408#64
      let dh1 := (x25519Ref ourIdSk.bytes bundle.signedPreKeyPublic.bytes).toList
      (dh1 == List.replicate 32 0#8) = false → paA - 207872 ≤ paB → saA - 32 ≤ saB →
      rMid.sp = spF → rMid.x19 = sretPtr → rMid.x20 = spF + 0x348#64 → rMid.x21 = spF + 0x388#64 →
      rMid.x22 = spF + 0x408#64 → rMid.x23 = spF + 0x80#64 → rMid.x24 = spF + 0x3e8#64 →
      rMid.x25 = secBuf → rMid.x26 = 64#64 → rMid.x29 = spF + 0x1c90#64 → SimdCsEq rb0 rMid →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x854#64)
        (ctx ∗ regsOwn rMid ∗ StackBelow spF rem ∗ PrivateKeyAt (spF + 0x368#64) .full ourIdSk ∗
          PublicKeyAt (spF + 0x3e8#64) .full bundle.signedPreKeyPublic ∗ ptsToUninit (spF + 0x1600#64) 24 ∗
          ptsToU64 (spF + 0x1c70#64) .full 64#64 ∗ ptsTo secBuf .full (List.replicate 32 0xff#8) ∗
          ptsTo (secBuf + 32#64) .full dh1 ∗ ptsToUninit (secBuf + 64#64) 32 ∗
          ptsToUninit (secBuf + 96#64) 96 ∗ m.Heap paB saB ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x7a0#64)
      (ctx ∗ regsOwn rA ∗ StackBelow spF rem ∗ PrivateKeyAt (spF + 0x368#64) .full ourIdSk ∗
        PublicKeyAt (spF + 0x3e8#64) .full bundle.signedPreKeyPublic ∗ ptsToUninit (spF + 0x1600#64) 24 ∗
        ptsToU64 (spF + 0x1c70#64) .full 32#64 ∗ ptsTo secBuf .full (List.replicate 32 0xff#8) ∗
        ptsToUninit (secBuf + 32#64) 32 ∗ ptsToUninit (secBuf + 64#64) 32 ∗
        ptsToUninit (secBuf + 96#64) 96 ∗ m.Heap paA saA ∗ Keep) post := by
  have hcode := hrm_ctx_initiate hctx
  have hv3 := hpl.no_veneers handshakeInitiateAtom.id 0x7a0
  have hv4 := hpl.no_veneers handshakeInitiateAtom.id 0x800
  have hv5 := hpl.no_veneers handshakeInitiateAtom.id 0x818
  have _ := hcode; have _ := hrem; have _ := hsec_ne; have _ := hv3; have _ := hv4; have _ := hv5
  have hc32 : mallocPhysCost 32 ≤ 207872 ∧ mallocSlotsCost 32 ≤ 32 := ⟨by decide, by decide⟩
  intro spF
  let rA' : MachineRegs := { rA with sp := spF, x0 := spF + 0x368#64, x1 := spF + 0x3e8#64, x8 := spF + 0x1600#64, x19 := sretPtr, x20 := spF + 0x348#64, x21 := spF + 0x388#64, x22 := spF + 0x408#64, x23 := spF + 0x80#64, x24 := spF + 0x3e8#64, x25 := secBuf, x29 := spF + 0x1c90#64 }
  rw [regs_eq_of_fields rA rA' (h0 := hx0) (h1 := hx1) (h8 := hx8) (h19 := hx19) (h20 := hx20)
    (h21 := hx21) (h22 := hx22) (h23 := hx23) (h24 := hx24) (h25 := hx25) (h29 := hx29) (hsp := hsp)]
  dsimp only [rA', spF]; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hproto.private_key_calc_agr_ok ((rb0.sp - 7408#64) + 0x1600#64)
    ((rb0.sp - 7408#64) + 0x368#64) ((rb0.sp - 7408#64) + 0x3e8#64) .full .full ourIdSk bundle.signedPreKeyPublic paA saA)
  have hcs1 := ‹CalleeSavedPreserved _ _›
  let dh1 := (x25519Ref ourIdSk.bytes bundle.signedPreKeyPublic.bytes).toList
  cases hdh1 : dh1 == List.replicate 32 0#8
  · refine reaches_apply_sub (curveAgr_ok_open m.Heap m.Block paA saA ((rb0.sp - 7408#64) + 0x1600#64) ourIdSk bundle.signedPreKeyPublic hdh1)
      (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨dh1Ptr, hdh1_ne, hdh1_bnd⟩; have _ := hdh1_ne; have _ := hdh1_bnd
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_steps to 0x800; sym_bind_regs rM1
    have hl1len : dh1.length = 32 := List.Vector.toList_length _
    have hl1 : (32#64 : BitVec 64) = BitVec.ofNat 64 dh1.length := by rw [hl1len]
    have hdst_mc1 : rM1.x0.toNat + (BitVec.ofNat 64 dh1.length).toNat ≤ 2 ^ 64 := by rw [hl1len]; change rM1.x0.toNat + 32 ≤ 2 ^ 64; dsimp only [rM1]; bv_omega
    have hsrc_mc1 : rM1.x1.toNat + (BitVec.ofNat 64 dh1.length).toNat ≤ 2 ^ 64 := by rw [hl1len]; change rM1.x1.toNat + 32 ≤ 2 ^ 64; dsimp only [rM1]; omega
    have hlen_mc1 : dh1.length = (BitVec.ofNat 64 dh1.length).toNat := by rw [hl1len]; rfl
    rw [regs_eq_of_fields rM1 { rM1 with x2 := BitVec.ofNat 64 dh1.length } (h2 := hl1)]
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (hrm_memcpy_uninit_ok .full dh1 hpl hctx); have hcsM1 := ‹CalleeSavedPreserved _ _›
    (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x818
    refine reaches_forget_ptsTo_len dh1Ptr 32 (bs := dh1) hl1len (by sep_frame; exact Entails.rfl) ?_
    let paB := paA - mallocPhysCost 32; let saB := saA - mallocSlotsCost 32
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (dealloc_no_refund_in_hrm_ctx m dh1Ptr 32 paB saB hpl hs.runtimeCtx hm)
    have hcsD1 := ‹CalleeSavedPreserved _ _›
    refine reaches_forget_u64 ((rb0.sp - 7408#64) + 0x1600#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 ((rb0.sp - 7408#64) + 0x1608#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 ((rb0.sp - 7408#64) + 0x1610#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit ((rb0.sp - 7408#64) + 0x1600#64) 8 8 (by decide)
      (by rw [show ((rb0.sp - 7408#64) + 0x1600#64) + 8#64 = (rb0.sp - 7408#64) + 0x1608#64 by rw [BitVec.add_assoc]; rfl]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit ((rb0.sp - 7408#64) + 0x1600#64) 16 8 (by decide)
      (by rw [show ((rb0.sp - 7408#64) + 0x1600#64) + 16#64 = (rb0.sp - 7408#64) + 0x1610#64 by rw [BitVec.add_assoc]; rfl]; sep_frame; exact Entails.rfl) ?_
    (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x854; sym_bind_regs rMid
    exact Reaches.mono_pre (by simp only [Nat.reduceAdd]; sep_perm)
      (hok paB saB rMid hdh1 (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs hsimd hcs1) hcsM1) hcsD1))
  · refine reaches_apply_sub (curveAgr_err_open m.Heap m.Block paA saA ((rb0.sp - 7408#64) + 0x1600#64) ourIdSk bundle.signedPreKeyPublic hdh1)
      (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨w1, w2, hw1⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_forget_ptsTo_len secBuf 32 (bs := List.replicate 32 0xff#8) (by simp only [List.length_replicate]) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit secBuf 32 32 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit secBuf 64 32 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit secBuf 96 96 (by decide) (by sep_frame; exact Entails.rfl) ?_
    have hdn : dhStageEval ourIdSk baseKp bundle = none := by
      dsimp only [dhStageEval]; change (if (dh1 == List.replicate 32 0#8) = true then none else _) = none; rw [hdh1]; rfl
    sym_bind_regs rPreE1
    exact Reaches.mono_pre (by sep_frame; exact Entails.rfl)
      (dh1_err_7a4 (rb0 := rb0) (r := rPreE1) (rem := rem) (R := _) sretPtr secBuf hctx hsp0 hf_le hw1
        rfl rfl rfl rfl (simdCsEq_of_cs hsimd hcs1)
        fun rE1 he_sp he_1 he_19 he_23 he_25 he_26 he_simd =>
          Reaches.mono_pre (by simp only [Nat.reduceAdd]; sep_perm)
            (herr_k w1 w2 rE1 hdn he_sp he_1 he_19 he_23 he_25 he_26 he_simd))

set_option maxHeartbeats 400000 in
theorem initiate_dh12_75c_to_964 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP abortPre Frame Out : SepProp} {rb0 r5 : MachineRegs} {rem pa2 sa2 : Nat}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair)
    (bundle : PreKeyBundleData) (selfS : Bool) (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 4352 + m.mallocStackNeed + m.freeStackNeed ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hkpk_len : bundle.kyberPreKeyPublicRaw.length = 1568) (hpa2 : 623616 ≤ pa2) (hsa2 : 96 ≤ sa2)
    (hsp : r5.sp = rb0.sp - 7408#64) (hx19 : r5.x19 = sretPtr)
    (hx20 : r5.x20 = (rb0.sp - 7408#64) + 0x348#64) (hx21 : r5.x21 = (rb0.sp - 7408#64) + 0x388#64)
    (hx22 : r5.x22 = (rb0.sp - 7408#64) + 0x408#64) (hx23 : r5.x23 = (rb0.sp - 7408#64) + 0x80#64)
    (hx24 : r5.x24 = (rb0.sp - 7408#64) + 0x3e8#64) (hx29 : r5.x29 = (rb0.sp - 7408#64) + 0x1c90#64)
    (hsimd : SimdCsEq rb0 r5)
    (herr : dhStageEval ourIdSk baseKp bundle = none → ∀ pa' sa', pa2 - 623616 ≤ pa' → sa2 - 96 ≤ sa' →
      PollReadyUnitResultOwn m.Block sretPtr false ∗ m.Heap pa' sa' ∗ Frame ⊢ Out)
    (hok : ∀ (secBuf : BitVec 64) pa3 sa3 (r6 : MachineRegs),
      let spF := rb0.sp - 7408#64
      let dh1 := (x25519Ref ourIdSk.bytes bundle.signedPreKeyPublic.bytes).toList
      let dh2 := (x25519Ref baseKp.privateKey.bytes bundle.identityKey.publicKey.bytes).toList
      (dh1 == List.replicate 32 0#8) = false → (dh2 == List.replicate 32 0#8) = false →
      secBuf ≠ 0#64 → secBuf.toNat + 192 ≤ 2 ^ 64 → pa2 - 623616 ≤ pa3 → sa2 - 96 ≤ sa3 →
      r6.sp = spF → r6.x19 = sretPtr → r6.x20 = spF + 0x348#64 → r6.x21 = spF + 0x388#64 →
      r6.x22 = spF + 0x408#64 → r6.x23 = spF + 0x80#64 → r6.x24 = spF + 0x3e8#64 →
      r6.x25 = secBuf → r6.x26 = 96#64 → r6.x29 = spF + 0x1c90#64 → SimdCsEq rb0 r6 →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x964#64)
        (ctx ∗ regsOwn r6 ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗
          ptsToUninit spF 0x78 ∗ ptsToU64 (spF + 0x78#64) .full (spF + 0x3c8#64) ∗
          InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
          SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗
          (PrivateKeyAt (spF + 0x368#64) .full ourIdSk ∗ PrivateKeyAt (spF + 0x3a8#64) .full baseKp.privateKey ∗
            PublicKeyAt (spF + 0x3c8#64) .full bundle.identityKey.publicKey ∗
            PublicKeyAt (spF + 0x3e8#64) .full bundle.signedPreKeyPublic ∗ OptPublicKeyAt (spF + 0x438#64) .full bundle.preKeyPublic) ∗
          ((PrivateKeyAt (spF + 0x368#64) .full ourIdSk ∗ PrivateKeyAt (spF + 0x3a8#64) .full baseKp.privateKey ∗
              PublicKeyAt (spF + 0x3c8#64) .full bundle.identityKey.publicKey ∗
              PublicKeyAt (spF + 0x3e8#64) .full bundle.signedPreKeyPublic ∗ OptPublicKeyAt (spF + 0x438#64) .full bundle.preKeyPublic) -∗
            InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS) ∗
          InitiateWakerSlots pl spF ∗ ptsToUninit (spF + 0x5f0#64) 0x3b0 ∗
          PrivateKeyAt (spF + 0x9a0#64) .full baseKp.privateKey ∗ ptsToUninit (spF + 0x9c0#64) 0xc40 ∗
          ptsToUninit (spF + 0x1600#64) 24 ∗ ptsToUninit (spF + 0x1618#64) 0x648 ∗
          ptsTo (spF + 0x1c60#64) .full (leBytes64 192#64 ++ leBytes64 secBuf) ∗
          ptsToU64 (spF + 0x1c70#64) .full 96#64 ∗ ptsToUninit (spF + 0x1c78#64) 0x18 ∗
          SavedRegs96 (spF + 0x1c90#64) rb0 ∗ ptsTo secBuf .full (List.replicate 32 0xff#8 ++ dh1 ++ dh2) ∗
          ptsToUninit (secBuf + 96#64) 96 ∗ m.Block secBuf 192 ∗ m.Heap pa3 sa3 ∗ Frame)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out)) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x75c#64)
      (ctx ∗ regsOwn r5 ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗
        ptsToUninit spF 0x78 ∗ ptsToU64 (spF + 0x78#64) .full (spF + 0x3c8#64) ∗
        InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗
        InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        InitiateWakerSlots pl spF ∗ ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗
        SavedRegs96 (spF + 0x1c90#64) rb0 ∗ m.Heap pa2 sa2 ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out) := by
  have hcode := hrm_ctx_initiate hctx
  have hv1 := hpl.no_veneers handshakeInitiateAtom.id 0x75c
  have hv2 := hpl.no_veneers handshakeInitiateAtom.id 0x768
  have _ := hcode; have _ := hrem; have _ := hv1; have _ := hv2; intro spF
  have hc192 : mallocPhysCost 192 ≤ 207872 ∧ mallocSlotsCost 192 ≤ 32 := ⟨by decide, by decide⟩
  have h5f0_sp : ptsToUninit (spF + 0x5f0#64) 0x16a0 =
      (ptsToUninit (spF + 0x5f0#64) 0x3b0 ∗ ptsToUninit (spF + 0x9a0#64) 16 ∗ ptsToUninit (spF + 0x9b0#64) 16 ∗
        ptsToUninit (spF + 0x9c0#64) 0xc40 ∗ ptsToUninit (spF + 0x1600#64) 24 ∗
        ptsToUninit (spF + 0x1618#64) 0x648 ∗ ptsToUninit (spF + 0x1c60#64) 16 ∗
        ptsToUninit (spF + 0x1c70#64) 8 ∗ ptsToUninit (spF + 0x1c78#64) 0x18) := by
    rw [ptsToUninit_add (m := 0x3b0) (n := 0x12f0) (by decide), show (spF + 0x5f0#64) + 0x3b0#64 = spF + 0x9a0#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 0x9a0#64) (m := 16) (n := 0x12e0) (by decide), show (spF + 0x9a0#64) + 16#64 = spF + 0x9b0#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 0x9b0#64) (m := 16) (n := 0x12d0) (by decide), show (spF + 0x9b0#64) + 16#64 = spF + 0x9c0#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 0x9c0#64) (m := 0xc40) (n := 0x690) (by decide), show (spF + 0x9c0#64) + 0xc40#64 = spF + 0x1600#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 0x1600#64) (m := 24) (n := 0x678) (by decide), show (spF + 0x1600#64) + 24#64 = spF + 0x1618#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 0x1618#64) (m := 0x648) (n := 0x30) (by decide), show (spF + 0x1618#64) + 0x648#64 = spF + 0x1c60#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 0x1c60#64) (m := 16) (n := 0x20) (by decide), show (spF + 0x1c60#64) + 16#64 = spF + 0x1c70#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 0x1c70#64) (m := 8) (n := 0x18) (by decide), show (spF + 0x1c70#64) + 8#64 = spF + 0x1c78#64 by rw [BitVec.add_assoc]; rfl]
  sep_rw [Entails.of_eq h5f0_sp]
  refine reaches_apply_sub (params75c_dh_lens m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS) (by sep_frame; exact Entails.rfl) ?_
  let r5' : MachineRegs := { r5 with sp := spF, x19 := sretPtr, x20 := spF + 0x348#64, x21 := spF + 0x388#64, x22 := spF + 0x408#64, x23 := spF + 0x80#64, x24 := spF + 0x3e8#64, x29 := spF + 0x1c90#64 }
  rw [regs_eq_of_fields r5 r5' (h19 := hx19) (h20 := hx20) (h21 := hx21) (h22 := hx22) (h23 := hx23) (h24 := hx24) (h29 := hx29) (hsp := hsp)]
  dsimp only [r5', spF]; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (rust_no_alloc_shim_in_runtime_ctx hpl.runtime hs.runtimeCtx); have hcsS := ‹CalleeSavedPreserved _ _›
  (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x768; sym_bind_regs rReq
  let rReq' : MachineRegs := { rReq with x0 := 192#64, x1 := 1#64 }
  rw [regs_eq_of_fields rReq rReq' (h0 := rfl) (h1 := rfl)]; dsimp only [rReq']
  have hpure_al : 1 ≤ (192#64 : BitVec 64).toNat ∧ (192#64 : BitVec 64).toNat ≤ MAX_MALLOC_REQ ∧
      (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ (192#64 : BitVec 64).toNat ∧
      mallocPhysCost (192#64 : BitVec 64).toNat ≤ pa2 ∧ mallocSlotsCost (192#64 : BitVec 64).toNat ≤ sa2 :=
    ⟨by decide, by decide, by decide, by decide,
      Nat.le_trans hc192.1 (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hpa2),
      Nat.le_trans hc192.2 (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hsa2)⟩
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (rust_alloc_in_runtime_ctx m pa2 sa2 hpl.runtime hs.runtimeCtx hm); have hcsA := ‹CalleeSavedPreserved _ _›
  sym_open_inv as ⟨hsec_ne, _, _, hsec_bnd0⟩
  have hsec_bnd : _ + 192 ≤ 2 ^ 64 := Nat.add_le_add_right hsec_bnd0 192
  (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_branch hsz
  · exact False.elim (hsec_ne (beq_iff_eq.mp hsz))
  · sym_bind_regs rAl; let secBuf := rAl.x0
    have hsec_sp : ptsToUninit secBuf 192 = (ptsToUninit secBuf 32 ∗ ptsToUninit (secBuf + 32#64) 32 ∗
        ptsToUninit (secBuf + 64#64) 32 ∗ ptsToUninit (secBuf + 96#64) 96) := by
      rw [ptsToUninit_add (addr := secBuf) (m := 32) (n := 160) (by decide),
        ptsToUninit_add (addr := secBuf + 32#64) (m := 32) (n := 128) (by decide), show (secBuf + 32#64) + 32#64 = secBuf + 64#64 by rw [BitVec.add_assoc]; rfl,
        ptsToUninit_add (addr := secBuf + 64#64) (m := 32) (n := 96) (by decide), show (secBuf + 64#64) + 32#64 = secBuf + 96#64 by rw [BitVec.add_assoc]; rfl]
    sep_rw [Entails.of_eq hsec_sp]; sym_steps to 0x7a0; sym_bind_regs rA0
    have hff : ∀ v : BitVec 128, v = BitVec.allOnes 128 → leBytes128 v ++ leBytes128 v = List.replicate 32 0xff#8 := by rintro _ rfl; decide
    rw [hff _ (by decide)]
    have hpaA_ge : pa2 - 207872 ≤ pa2 - mallocPhysCost 192 := Nat.sub_le_sub_left hc192.1 pa2
    have hsaA_ge : sa2 - 32 ≤ sa2 - mallocSlotsCost 192 := Nat.sub_le_sub_left hc192.2 sa2
    generalize hpaA_eq : pa2 - mallocPhysCost 192 = paA at hpaA_ge ⊢
    generalize hsaA_eq : sa2 - mallocSlotsCost 192 = saA at hsaA_ge ⊢
    clear hc192 hpure_al hpaA_eq hsaA_eq
    have hrem128 : 128 + m.freeStackNeed ≤ rem :=
      Nat.le_trans (Nat.add_le_add_right (Nat.le_trans (Nat.le_of_ble_eq_true rfl) (Nat.le_add_right 4352 m.mallocStackNeed)) _) hrem
    let KeepShared := ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x78 ∗
      InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
      SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗
      OptPublicKeyAt (spF + 0x438#64) .full bundle.preKeyPublic ∗
      ((PrivateKeyAt (spF + 0x368#64) .full ourIdSk ∗ PrivateKeyAt (spF + 0x3a8#64) .full baseKp.privateKey ∗
          PublicKeyAt (spF + 0x3c8#64) .full bundle.identityKey.publicKey ∗
          PublicKeyAt (spF + 0x3e8#64) .full bundle.signedPreKeyPublic ∗ OptPublicKeyAt (spF + 0x438#64) .full bundle.preKeyPublic) -∗
        InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS) ∗
      InitiateWakerSlots pl spF ∗ ptsToUninit (spF + 0x5f0#64) 0x3b0 ∗
      ptsToUninit (spF + 0x9c0#64) 0xc40 ∗ ptsToUninit (spF + 0x1618#64) 0x648 ∗
      ptsToUninit (spF + 0x1c78#64) 0x18 ∗ SavedRegs96 (spF + 0x1c90#64) rb0 ∗ m.Block secBuf 192 ∗ Frame
    refine reaches_mono_pre'
      (initiate_dh1_7a0_to_854 (rb0 := rb0) (rA := rA0) (rem := rem) (paA := paA) (saA := saA)
        (Keep := ptsToU64 (spF + 0x78#64) .full (spF + 0x3c8#64) ∗ PrivateKeyAt (spF + 0x3a8#64) .full baseKp.privateKey ∗
          PublicKeyAt (spF + 0x3c8#64) .full bundle.identityKey.publicKey ∗
          ptsToUninit (spF + 0x9a0#64) 16 ∗ ptsToUninit (spF + 0x9b0#64) 16 ∗
          ptsTo (spF + 0x1c60#64) .full (leBytes64 192#64 ++ leBytes64 secBuf) ∗ KeepShared)
        sretPtr secBuf ourIdSk baseKp bundle hpl hctx hm hproto hs hsp0 hf_le hrem
        hsec_ne hsec_bnd
        (le_sub_of_le rfl (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hpa2) hpaA_ge)
        (le_sub_of_le rfl (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hsa2) hsaA_ge)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (simdCsEq_v8_15 (simdCsEq_of_cs (simdCsEq_of_cs hsimd hcsS) hcsA))
        (fun w1 w2 rE1 hdn he_sp he_1 he_19 he_23 he_25 he_26 he_simd =>
          reaches_merge_uninit (spF + 0x9a0#64) 16 16 (by decide)
            (by rw [show (spF + 0x9a0#64) + 16#64 = spF + 0x9b0#64 by rw [BitVec.add_assoc]; rfl]; dsimp only [KeepShared]; sep_frame; exact Entails.rfl)
            (reaches_mono_pre'
              (dh_finish_err_153c (rb := rE1) (pa := paA) (sa := saA) (Frame := Frame)
                sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr secBuf w1 w2 32#64
                ourIk ourIdSk baseKp bundle selfS prev curr hpl hctx hm hs hsp0 hf_le hrem128 hsret_al hsret_48 hkpk_len hsec_ne
                he_sp he_1 he_19 he_23 he_25 he_26 he_simd
                (herr hdn paA saA (sub_mono_l (Nat.le_of_ble_eq_true rfl) hpaA_ge) (sub_mono_l (Nat.le_of_ble_eq_true rfl) hsaA_ge)))
              (by dsimp only [spF, KeepShared]; simp only [Nat.reduceAdd]; sep_perm)))
        (fun paB saB rMid hdh1 hpaB hsaB hm_sp hm_19 hm_20 hm_21 hm_22 hm_23 hm_24 hm_25 hm_26 hm_29 hm_simd =>
          let hpaB_ge := sub_step rfl hpaA_ge hpaB; let hsaB_ge := sub_step rfl hsaA_ge hsaB
          reaches_mono_pre'
            (initiate_dh2_854_to_964 (rb0 := rb0) (rMid := rMid) (rem := rem) (paB := paB) (saB := saB)
              (Keep := PrivateKeyAt (spF + 0x368#64) .full ourIdSk ∗ PublicKeyAt (spF + 0x3e8#64) .full bundle.signedPreKeyPublic ∗ KeepShared)
              sretPtr secBuf ourIdSk baseKp bundle hpl hctx hm hproto hs hsp0 hf_le hrem
              hdh1 hsec_ne hsec_bnd (le_sub_of_le rfl hpa2 hpaB_ge) (le_sub_of_le rfl hsa2 hsaB_ge)
              hm_sp hm_19 hm_20 hm_21 hm_22 hm_23 hm_24 hm_25 hm_26 hm_29 hm_simd
              (fun w1 w2 rE hdn he_sp he_1 he_19 he_23 he_25 he_26 he_simd =>
                reaches_mono_pre'
                  (dh_finish_err_153c (rb := rE) (pa := paB) (sa := saB) (Frame := Frame)
                    sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr secBuf w1 w2 64#64
                    ourIk ourIdSk baseKp bundle selfS prev curr hpl hctx hm hs hsp0 hf_le hrem128 hsret_al hsret_48 hkpk_len hsec_ne
                    he_sp he_1 he_19 he_23 he_25 he_26 he_simd
                    (herr hdn paB saB (sub_mono_l (Nat.le_of_ble_eq_true rfl) hpaB_ge) (sub_mono_l (Nat.le_of_ble_eq_true rfl) hsaB_ge)))
                  (by dsimp only [spF, KeepShared]; sep_perm))
              (fun paC saC r6 hdh2 hpaC hsaC h6_sp h6_19 h6_20 h6_21 h6_22 h6_23 h6_24 h6_25 h6_26 h6_29 h6_simd =>
                reaches_mono_pre'
                  (hok secBuf paC saC r6 hdh1 hdh2 hsec_ne hsec_bnd (sub_step rfl hpaB_ge hpaC) (sub_step rfl hsaB_ge hsaC)
                    h6_sp h6_19 h6_20 h6_21 h6_22 h6_23 h6_24 h6_25 h6_26 h6_29 h6_simd)
                  (by dsimp only [spF, KeepShared]; sep_perm)))
            (by dsimp only [spF, KeepShared]; sep_perm))) ?_
    dsimp only [spF, KeepShared]; sep_perm

end LibsignalBinary.Proofs.Cli.HandshakeInitiate2b2a
