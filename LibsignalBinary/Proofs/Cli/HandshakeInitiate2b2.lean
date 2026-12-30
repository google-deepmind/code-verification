/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.HandshakeInitiate2b -- proof-setup: allow-public-import
import ProofLib.Arm64.IPM
import ProofLib.Arm64.V5.Arm64Bridge
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Common.IpmBalance

/-!
# `libsignal_cli_handshake::initiate` Stage 2b2 (`b69..b128`) (`Cli.HandshakeInitiate2b2`)

Proves the X25519 DH stage (`b69..b128` → `b128` or error cleanup): allocates the `192`-byte
shared-secrets buffer, fills `32` `0xff` prefix bytes, executes `dh1..dh3` and optional `dh4` via
`PrivateKey::calculate_agreement`, appends each `32`-byte secret via `memcpy` and frees its boxed
slice, and routes any zero-DH error through `b164..b169` cleanup in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeInitiate2b2

open Arm64
open scoped LibsignalBinary.Proofs.Common.IpmBalance
open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac SepProp SepPersistent Entails emp sepConj sepImp sepExists sepForall pure
  ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  sepConj_assoc sepConj_comm sepConj_emp emp_sepConj
  sepConj_mono_left sepConj_mono_right pure_sepConj_elim_left
  sepExists_elim sepExists_intro sepExists_sepConj_left
  sepImp_intro sepImp_mp ptsTo_append ptsTo_nil ptsToUninit_add
)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.IPM (ptsTo_reclaim_len)
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Arm64.V5
open GeneratedLean.VDec.CliV5HsInitiateDecomp (cliHsInitiate_hints cliHsInitiate_l1)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost MAX_MALLOC_REQ)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec)
open CryptoGames.LibsignalSession (ShaCompress PublicKey PrivateKey KeyPair IdentityKey)
open CryptoGames.RFC7748 (x25519Ref)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (OptPreKeyIdAt PreKeyBundleData PollReadyUnitResultOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (CurveAgreementResultOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (privateKeyCalculateAgreementSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (pure_eq_emp)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate0 (InitiateLocals InitiateWakerSlots)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate1 (
  HsHab HsEnv hsMcs hsSymAddr hsWpBlock hsWpOps hsRegsOfGprs hsRegsOfSret hs_envs_rhs
  hs_wp_abi_0 hs_wp_abi_1 hs_wp_abi_2 hs_wp_abi_sret hsAllocSpec
  ab_add ab0_bound u_split u_split_ab u_merge u_merge_ab
  u_reclaim1 u_reclaim4 u_reclaim8 u_reclaim16
  reclaim_alloca_from_stage1 sepForall1_elim sepForall2_elim
  split_ptsTo_word64_dq split_ptsTo_word128_dq
  hs_blk169_drop_sr
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate2b (
  OptPublicKeyUninitAt InitiateParams75c reclaim_params75c
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  speTagBaseWord isSpeCopyTag RustBoxSliceOwn
  PublicKeyAt PrivateKeyAt KeyPairAt IdentityKeyAt IdentityKeyPairAt
  SpeRuntimeVal SignalProtocolErrorValOwn SignalProtocolErrorAnyOwn
  ProtoSessionData SessionRecordRawOwn
)

/-! ## 1. Pure Spec & Budget Constants -/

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

/-- Concatenated shared-secret bytes accumulated in `secBuf` at `b128`. -/
@[expose] def secBytesOfDh (dh1 dh2 dh3 : List (BitVec 8)) (dh4Opt : Option (List (BitVec 8))) :
    List (BitVec 8) :=
  List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3 ++ (match dh4Opt with | none => [] | some d => d)

@[expose] def stage2b2Phys : Nat := 1050000
@[expose] def stage2b2Slots : Nat := 160

/-! ## 2. Pure & Separation-Logic Helpers -/

private theorem enc128_to_u128 (p : BitVec 64) (w : BitVec 128) :
    ptsTo p .full (Val.encodeLE .w128 (.v128 w)) = ptsToU128 p .full w := rfl

private theorem enc64_to_u64 (p : BitVec 64) (w : BitVec 64) :
    ptsTo p .full (Val.encodeLE .w64 (.int .w64 w)) = ptsToU64 p .full w := rfl

private theorem enc8_to_u8 (p : BitVec 64) (w : BitVec 8) :
    ptsTo p .full (Val.encodeLE .w8 (.int .w8 w)) = ptsToU8 p .full w := rfl

private theorem split32_qpair (p : BitVec 64) (d : Dfrac) (bs : List (BitVec 8)) (h : bs.length = 32) :
    ptsTo p d bs =
      (ptsToU128 p d (word128OfBytesLE bs 0) ∗ ptsToU128 (p + 16#64) d (word128OfBytesLE (bs.drop 16) 0)) := by
  rw [split_ptsTo_word128_dq p d (n := 16) h, split_ptsTo_word128_dq (p + 16#64) d (n := 0) (by simp [h]),
    List.eq_nil_of_length_eq_zero (by simp [h] : ((bs.drop 16).drop 16).length = 0), ptsTo_nil, sepConj_emp]

private theorem leBytes128_all_ff :
    leBytes128 (340282366920938463463374607431768211455#128) = List.replicate 16 0xff#8 := by
  decide

private theorem fold_ff32 (p : BitVec 64) :
    (ptsToU128 p .full 340282366920938463463374607431768211455#128 ∗
      ptsToU128 (p + 16#64) .full 340282366920938463463374607431768211455#128) ⊢
      ptsTo p .full (List.replicate 32 0xff#8) := by
  dsimp only [ptsToU128]
  rw [leBytes128_all_ff]
  have h := (ptsTo_append (addr := p) (dq := .full)
    (bs1 := List.replicate 16 0xff#8) (bs2 := List.replicate 16 0xff#8) (by simp)).symm
  rw [show BitVec.ofNat 64 (List.replicate 16 (0xff#8 : BitVec 8)).length = 16#64 from rfl,
      show List.replicate 16 (0xff#8 : BitVec 8) ++ List.replicate 16 0xff#8 = List.replicate 32 0xff#8 by decide] at h
  exact Entails.of_eq h

private theorem ptsTo_append_32 (p : BitVec 64) (bs1 bs2 : List (BitVec 8)) (n : Nat)
    (h1 : bs1.length = n) (h2 : bs2.length = 32) (hn : n + 32 ≤ 2 ^ 64) :
    (ptsTo p .full bs1 ∗ ptsTo (p + BitVec.ofNat 64 n) .full bs2) ⊢
      ptsTo p .full (bs1 ++ bs2) := by
  have h := (ptsTo_append (addr := p) (dq := .full) (bs1 := bs1) (bs2 := bs2) (by omega)).symm
  rw [h1] at h; exact Entails.of_eq h

private theorem w1_low8_eq_3 {w1 : BitVec 64} (hw1 : w1.truncate 8 = 3#8) :
    BitVec.truncate 32 w1 &&& 255#32 = 3#32 := by
  ext i hi
  dsimp only [BitVec.truncate] at hw1 ⊢
  simp only [BitVec.getElem_and, BitVec.getElem_setWidth]
  by_cases h8 : i < 8
  · have hbit := congrArg (fun (x : BitVec 8) => x[i]'h8) hw1
    simp only [BitVec.getElem_setWidth] at hbit
    have hm : (255#32 : BitVec 32)[i]'hi = true ∧ (3#32 : BitVec 32)[i]'hi = (3#8 : BitVec 8)[i]'h8 := by
      clear hw1 w1 hbit; revert i hi h8; decide
    simp only [hm.1, Bool.and_true, hm.2, hbit]
  · have hm : (255#32 : BitVec 32)[i]'hi = false ∧ (3#32 : BitVec 32)[i]'hi = false := by
      clear hw1 w1; revert i hi h8; decide
    simp only [hm.1, hm.2, Bool.and_false]

private theorem u64_to_u32_pair (p : BitVec 64) (v : BitVec 32) :
    ptsToU64 p .full (BitVec.zeroExtend 64 v) =
      (ptsToU32 p .full v ∗ ptsToU32 (p + 4#64) .full 0#32) := by
  dsimp only [ptsToU64, ptsToU32]
  have hle : leBytes64 (BitVec.zeroExtend 64 v) = leBytes32 v ++ leBytes32 0#32 := by
    have hlo (k : Nat) (hk : k < 32) : (BitVec.zeroExtend 64 v).getLsbD k = v.getLsbD k := by
      simp [show k < 64 by omega]
    have hhi (k : Nat) (hk : 32 ≤ k) : (BitVec.zeroExtend 64 v).getLsbD k = false := by
      simp only [BitVec.getLsbD, BitVec.toNat_setWidth, Nat.testBit_mod_two_pow]
      have hlt : v.toNat < 2 ^ k := Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by omega) hk)
      simp [Nat.testBit_lt_two_pow hlt]
    simp only [leBytes64, leBytes32, List.cons_append, List.nil_append]
    refine List.cons.injEq .. |>.mpr ⟨?_, List.cons.injEq .. |>.mpr ⟨?_, List.cons.injEq .. |>.mpr ⟨?_, List.cons.injEq .. |>.mpr ⟨?_,
      List.cons.injEq .. |>.mpr ⟨?_, List.cons.injEq .. |>.mpr ⟨?_, List.cons.injEq .. |>.mpr ⟨?_, List.cons.injEq .. |>.mpr ⟨?_, rfl⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    · apply BitVec.eq_of_getElem_eq; intro i hi
      simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_zero]
      first | exact hlo _ (by omega) | exact hhi _ (by omega)
  rw [hle]
  have h := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes32 v) (bs2 := leBytes32 0#32) (by simp)
  rw [show BitVec.ofNat 64 (leBytes32 v).length = 4#64 from rfl] at h
  exact h

private theorem curveAgr_err_open (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (pa sa : Nat) (sret : BitVec 64) (sk : PrivateKey) (pk : PublicKey)
    (herr : ((x25519Ref sk.bytes pk.bytes).toList == List.replicate 32 0#8) = true) :
    CurveAgreementResultOwn heap block pa sa sret sk pk ⊢ ∃ₛ w1 w2 : BitVec 64, ⌜w1.truncate 8 = 3#8⌝ ∗
      ptsToU64 sret .full 1#64 ∗ ptsToU64 (sret + 8#64) .full w1 ∗ ptsToU64 (sret + 16#64) .full w2 ∗ heap pa sa := by
  dsimp only [CurveAgreementResultOwn]; rw [herr]; simp only [↓reduceIte]
  refine sepExists_elim fun pad15 => pure_sepConj_elim_left fun ⟨_, hl15⟩ => ?_
  have hl16 : (3#8 :: pad15).length = 16 := by simp [hl15]
  have hsp : ptsTo (sret + 8#64) .full (3#8 :: pad15) =
      (ptsToU64 (sret + 8#64) .full (word64OfBytesLE (3#8 :: pad15) 0) ∗
       ptsToU64 (sret + 16#64) .full (word64OfBytesLE ((3#8 :: pad15).drop 8) 0)) := by
    rw [split_ptsTo_word64_dq (sret + 8#64) .full (n := 8) hl16,
        split_ptsTo_word64_dq ((sret + 8#64) + 8#64) .full (n := 0) (by simp [hl15]),
        List.eq_nil_of_length_eq_zero (by simp [hl15] : (((3#8 :: pad15).drop 8).drop 8).length = 0),
        ptsTo_nil, sepConj_emp]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hw1 : (word64OfBytesLE (3#8 :: pad15) 0).truncate 8 = 3#8 := by
    have hle := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := 3#8 :: pad15) (off := 0) (by omega)
    rw [List.drop_zero] at hle; have hhead := congrArg List.head? hle; unfold leBytes64 at hhead
    simp only [List.take_succ_cons, List.head?_cons, Option.some.injEq] at hhead
    simpa using BitVec.eq_of_toNat_eq (by simpa using congrArg BitVec.toNat hhead)
  rw [hsp]; refine Entails.trans ?_ (sepExists_intro _ (word64OfBytesLE (3#8 :: pad15) 0))
  refine Entails.trans ?_ (sepExists_intro _ (word64OfBytesLE ((3#8 :: pad15).drop 8) 0))
  rw [pure_eq_emp hw1, emp_sepConj]; sep_perm

private theorem curveAgr_ok_open (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (pa sa : Nat) (sret : BitVec 64) (sk : PrivateKey) (pk : PublicKey)
    (hok : ((x25519Ref sk.bytes pk.bytes).toList == List.replicate 32 0#8) = false) :
    CurveAgreementResultOwn heap block pa sa sret sk pk ⊢ ∃ₛ dhPtr : BitVec 64, ⌜dhPtr ≠ 0#64 ∧ dhPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
      ptsToU64 sret .full 0#64 ∗ ptsToU64 (sret + 8#64) .full dhPtr ∗ ptsToU64 (sret + 16#64) .full 32#64 ∗
      ptsTo dhPtr .full (x25519Ref sk.bytes pk.bytes).toList ∗ block dhPtr 32 ∗
      heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) := by
  dsimp only [CurveAgreementResultOwn]; rw [hok]; simp only [Bool.false_eq_true, ↓reduceIte]
  refine pure_sepConj_elim_left fun _ => ?_; unfold RustBoxSliceOwn
  rw [← sepConj_assoc, sepConj_comm (ptsToU64 sret .full 0#64), sepConj_assoc, sepExists_sepConj_left]
  refine sepExists_elim fun dhPtr => ?_; rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨_, _, hne, hbnd⟩ => ?_
  have hl32 : (x25519Ref sk.bytes pk.bytes).toList.length = 32 := (x25519Ref sk.bytes pk.bytes).2
  simp only [hl32, show (32 = 0) = False by decide, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd] at hbnd ⊢
  refine Entails.trans ?_ (sepExists_intro _ dhPtr); rw [pure_eq_emp ⟨hne, hbnd⟩, emp_sepConj]; sep_perm

private theorem params75c_dh_lens {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (spF kpkClonePtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair) (bundle : PreKeyBundleData) (selfS : Bool) :
    InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ⊢
      (PrivateKeyAt (spF + 872#64) .full ourIdSk ∗ PrivateKeyAt (spF + 936#64) .full baseKp.privateKey ∗
        PublicKeyAt (spF + 968#64) .full bundle.identityKey.publicKey ∗
        PublicKeyAt (spF + 1000#64) .full bundle.signedPreKeyPublic ∗
        OptPublicKeyUninitAt (spF + 1080#64) bundle.preKeyPublic) ∗
      ((PrivateKeyAt (spF + 872#64) .full ourIdSk ∗ PrivateKeyAt (spF + 936#64) .full baseKp.privateKey ∗
          PublicKeyAt (spF + 968#64) .full bundle.identityKey.publicKey ∗
          PublicKeyAt (spF + 1000#64) .full bundle.signedPreKeyPublic ∗
          OptPublicKeyUninitAt (spF + 1080#64) bundle.preKeyPublic) -∗
        InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS) := by
  dsimp only [InitiateParams75c, IdentityKeyPairAt, KeyPairAt, IdentityKeyAt]
  ipm enter as [pure hk, hkp1, hu1, hpkid, hu2, [pure hik0, hikPub, hikPriv], [pure hkp20, hkp2Pub, hkp2Priv],
    hbik, hspk1, hspk2, hkptr, hklen, hopk, hself, hu3, hkbs, hkblk]
  ipm have hikPriv' consuming [hikPriv] by
    Entails.of_eq (congrArg (fun p => PrivateKeyAt p .full ourIdSk) (ab_add spF (a := 0x348) (b := 32) (c := 872) rfl))
  ipm have hkp2Priv' consuming [hkp2Priv] by
    Entails.of_eq (congrArg (fun p => PrivateKeyAt p .full baseKp.privateKey) (ab_add spF (a := 0x388) (b := 32) (c := 936) rfl))
  ipm goal split left [hikPriv', hkp2Priv', hbik, hspk1, hopk]
  · ipm frame
  · ipm intro [a1, a2, a3, a4, a5]
    ipm have a1' consuming [a1] by
      Entails.of_eq (congrArg (fun p => PrivateKeyAt p .full ourIdSk) (ab_add spF (a := 0x348) (b := 32) (c := 872) rfl).symm)
    ipm have a2' consuming [a2] by
      Entails.of_eq (congrArg (fun p => PrivateKeyAt p .full baseKp.privateKey) (ab_add spF (a := 0x388) (b := 32) (c := 936) rfl).symm)
    ipm goal split left []; · ipm goal pure; exact hk
    ipm goal split left [hkp1]; · ipm frame
    ipm goal split left [hu1]; · ipm frame
    ipm goal split left [hpkid]; · ipm frame
    ipm goal split left [hu2]; · ipm frame
    ipm goal split left [hikPub, a1']
    · ipm goal split left []; · ipm goal pure; exact hik0
      ipm frame
    ipm goal split left [hkp2Pub, a2']
    · ipm goal split left []; · ipm goal pure; exact hkp20
      ipm frame
    ipm frame

private theorem params75c_err_open {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (spF kpkClonePtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair) (bundle : PreKeyBundleData) (selfS : Bool)
    (hkpkLen : bundle.kyberPreKeyPublicRaw.length = 1568) :
    InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ⊢
      |==> (⌜kpkClonePtr ≠ 0#64⌝ ∗
        ptsToUninit (spF + 664#64) 400 ∗
        ptsToU64 (spF + 1064#64) .full kpkClonePtr ∗
        ptsToU64 (spF + 1072#64) .full 1568#64 ∗
        ptsToUninit (spF + 1080#64) 385 ∗
        ptsToUninit (spF + 1465#64) 1 ∗
        ptsToUninit (spF + 1466#64) 30 ∗
        ptsToUninit kpkClonePtr 1568 ∗ m.Block kpkClonePtr 1568) := by
  ipm enter as [hp]
  ipm have [pure hk, h0, h1, h2, h3, h4, h5, h6, h7, h8, hkptr, hklen, h11, h12, h13, hkbs, hkblk] from hyp hp
  ipm have hp' consuming [h0, h1, h2, h3, h4, h5, h6, h7, h8, h11, h12] by
    (show (KeyPairAt (spF + 0x298#64) .full baseKp ∗ ptsToUninit (spF + 0x2d8#64) 0x28 ∗
           OptPreKeyIdAt (spF + 0x300#64) .full bundle.preKeyId ∗ ptsToUninit (spF + 0x308#64) 0x40 ∗
           IdentityKeyPairAt (spF + 0x348#64) .full ourIk ourIdSk ∗ KeyPairAt (spF + 0x388#64) .full baseKp ∗
           IdentityKeyAt (spF + 0x3c8#64) .full bundle.identityKey ∗
           PublicKeyAt (spF + 0x3e8#64) .full bundle.signedPreKeyPublic ∗
           PublicKeyAt (spF + 0x408#64) .full bundle.signedPreKeyPublic ∗
           OptPublicKeyUninitAt (spF + 0x438#64) bundle.preKeyPublic ∗
           ptsToU8 (spF + 0x459#64) .full (if selfS then 1#8 else 0#8)) ⊢
          |==> (ptsToUninit (spF + 664#64) 400 ∗ ptsToUninit (spF + 1080#64) 34) by
      ipm enter as [a0, a1, a2, a3, a4, a5, a6, a7, a8, a11, a12]
      ipm update u0 consuming [a0] by LibsignalBinary.Proofs.Cli.HandshakeInitiate2b.reclaim_keyPair _ _
      ipm update u2 consuming [a2] by LibsignalBinary.Proofs.Cli.HandshakeInitiate2b.reclaim_optPreKeyId _ _
      ipm update u4 consuming [a4] by LibsignalBinary.Proofs.Cli.HandshakeInitiate2b.reclaim_identityKeyPair _ _ _
      ipm update u5 consuming [a5] by LibsignalBinary.Proofs.Cli.HandshakeInitiate2b.reclaim_keyPair _ _
      ipm update u6 consuming [a6] by LibsignalBinary.Proofs.Cli.HandshakeInitiate2b.reclaim_pubKey _ _
      ipm update u7 consuming [a7] by LibsignalBinary.Proofs.Cli.HandshakeInitiate2b.reclaim_pubKey _ _
      ipm update u8 consuming [a8] by LibsignalBinary.Proofs.Cli.HandshakeInitiate2b.reclaim_pubKey _ _
      ipm update u11 consuming [a11] by LibsignalBinary.Proofs.Cli.HandshakeInitiate2b.reclaim_optPublicKeyUninit _ _
      ipm update u12 consuming [a12] by u_reclaim1 (spF + 1113#64) (if selfS then 1#8 else 0#8)
      ipm have m1 consuming [u0, a1] by u_merge_ab spF 664 64 40 728
      ipm have m2 consuming [m1, u2] by u_merge_ab spF 664 104 8 768
      ipm have m3 consuming [m2, a3] by u_merge_ab spF 664 112 64 776
      ipm have m4 consuming [m3, u4] by u_merge_ab spF 664 176 64 840
      ipm have m5 consuming [m4, u5] by u_merge_ab spF 664 240 64 904
      ipm have m6 consuming [m5, u6] by u_merge_ab spF 664 304 32 968
      ipm have m7 consuming [m6, u7] by u_merge_ab spF 664 336 32 1000
      ipm have m8 consuming [m7, u8] by u_merge_ab spF 664 368 32 1032
      ipm have n1 consuming [u11, u12] by u_merge_ab spF 1080 33 1 1113
      ipm update intro; ipm frame)
  ipm update [u664, u1080] from hyp hp'
  ipm have [h13a, h1465] consuming [h13] by u_split_ab spF 1114 351 31 1465
  ipm have [h1465_1, h1466_30] consuming [h1465] by u_split_ab spF 1465 1 30 1466
  ipm have u1080_385 consuming [u1080, h13a] by u_merge_ab spF 1080 34 351 1114
  ipm update hkU consuming [hkbs] by ptsTo_reclaim_len (bs := bundle.kyberPreKeyPublicRaw) 1568 hkpkLen
  ipm update intro
  ipm goal split left []; · ipm goal pure; exact hk.1
  ipm frame

private theorem reclaim_sret24 (ab0 : BitVec 64) (w0 w1 w2 : BitVec 64) :
    (ptsToU64 (ab0 + 5632#64) .full w0 ∗ ptsToU64 (ab0 + 5640#64) .full w1 ∗ ptsToU64 (ab0 + 5648#64) .full w2) ⊢
      |==> ptsToUninit (ab0 + 5632#64) 24 := by
  ipm enter as [h0, h1, h2]
  ipm update u0 consuming [h0] by u_reclaim8 _ _
  ipm update u1 consuming [h1] by u_reclaim8 _ _
  ipm update u2 consuming [h2] by u_reclaim8 _ _
  ipm have u01 consuming [u0, u1] by u_merge_ab ab0 5632 8 8 5640
  ipm have u02 consuming [u01, u2] by u_merge_ab ab0 5632 16 8 5648
  ipm update intro; ipm frame

private theorem fold_spe_tag10 {block : BitVec 64 → Nat → SepProp} (sretPtr : BitVec 64)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (w1 w2 w3 w4 w5 : BitVec 64) :
    (ptsToU64 sretPtr .full (speTagBaseWord + 10#64) ∗
      ptsTo (sretPtr + 8#64) .full (leBytes64 w1 ++ leBytes64 w2 ++ leBytes64 w3 ++ leBytes64 w4 ++ leBytes64 w5)) ⊢
      PollReadyUnitResultOwn block sretPtr false := by
  dsimp only [PollReadyUnitResultOwn, SignalProtocolErrorAnyOwn]
  refine Entails.trans ?_ (sepExists_intro _ (.copy 10 (leBytes64 w1 ++ leBytes64 w2 ++ leBytes64 w3 ++ leBytes64 w4 ++ leBytes64 w5)))
  dsimp only [SignalProtocolErrorValOwn]
  have hP : sretPtr.toNat + 48 ≤ 2 ^ 64 ∧ isSpeCopyTag 10 = true ∧
      (leBytes64 w1 ++ leBytes64 w2 ++ leBytes64 w3 ++ leBytes64 w4 ++ leBytes64 w5).length = 40 :=
    ⟨hsret48, by decide, by simp⟩
  rw [pure_eq_emp hP, emp_sepConj]; exact Entails.rfl

private theorem cond_dh_err_eq :
    ((!2#32 == 0#32 && !false != evalOvfPred OvfPred.subS W.w32 3#32 1#32) = true) := by
  decide

private theorem cond_dh_ok_eq :
    ((!0#64 - 1#64 == 0#64) = true) := by
  decide

private theorem privKey_to_qpair (p : BitVec 64) (sk : PrivateKey) :
    PrivateKeyAt p .full sk ⊢
      ⌜p.toNat + 32 ≤ 2 ^ 64⌝ ∗
      ptsToU128 p .full (word128OfBytesLE sk.bytes.toList 0) ∗
      ptsToU128 (p + 16#64) .full (word128OfBytesLE (sk.bytes.toList.drop 16) 0) := by
  dsimp only [PrivateKeyAt]
  rw [split32_qpair p .full sk.bytes.toList sk.bytes.2]
  exact Entails.rfl

private theorem optPubKey_open_none (p : BitVec 64) :
    OptPublicKeyUninitAt p none ⊢ ⌜p.toNat + 33 ≤ 2 ^ 64⌝ ∗ ptsToU8 p .full 0#8 ∗ ptsToUninit (p + 1#64) 32 :=
  Entails.rfl

private theorem optPubKey_open_some (p : BitVec 64) (pk : PublicKey) :
    OptPublicKeyUninitAt p (some pk) ⊢ ⌜p.toNat + 33 ≤ 2 ^ 64⌝ ∗ ptsToU8 p .full 1#8 ∗ PublicKeyAt (p + 1#64) .full pk :=
  Entails.rfl

private theorem reclaim_privKey (p : BitVec 64) (sk : PrivateKey) :
    PrivateKeyAt p .full sk ⊢ |==> ptsToUninit p 32 := by
  dsimp only [PrivateKeyAt]
  exact pure_sepConj_elim_left fun _ => ptsTo_reclaim_len (bs := sk.bytes.toList) 32 sk.bytes.2

/-! ## 3. Shared DH Error Cleanup (`b166 → b167..b169 → retPost []`) -/

local instance instHsBlockAbsorbs166 : BlockAbsorbsBupd cliHsInitiate_l1 166 true := ⟨by decide +kernel⟩

/-- Isolated `b167 → b168 → b169` helper with minimal spatial context so the 4 `prog_load_uninit`
steps on `ab 0 + 2360..2392` elaborate in milliseconds. -/
private theorem hs_blk167_b168_err {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortP : SepProp}
    (E : HsEnv ctx m F K pops sops abortP)
    {ab : AllocaId → BitVec 64}
    (retPost tailPost : List Val → SepProp)
    (sretPtr kpkClonePtr w0 w1 : BitVec 64) (pa sa : Nat)
    (hkpkNz : kpkClonePtr ≠ 0#64) :
    (ctx ∗
      ptsToUninit (ab 0 + 2360#64) 8 ∗ ptsToUninit (ab 0 + 2368#64) 8 ∗
      ptsToUninit (ab 0 + 2376#64) 8 ∗ ptsToUninit (ab 0 + 2384#64) 8 ∗
      ptsToU64 (ab 0 + 1064#64) .full kpkClonePtr ∗ ptsToU64 (ab 0 + 1072#64) .full 1568#64 ∗
      ptsToUninit (ab 0 + 1465#64) 1 ∗ ptsToUninit kpkClonePtr 1568 ∗ m.Block kpkClonePtr 1568 ∗
      m.Heap pa sa ∗
      (∀ₛ bs0 bs1 bs2 bs3 : List (BitVec 8),
        ⌜bs0.length = 8 ∧ bs1.length = 8 ∧ bs2.length = 8 ∧ bs3.length = 8⌝ ∗
        ptsTo (ab 0 + 2360#64) .full bs0 ∗ ptsTo (ab 0 + 2368#64) .full bs1 ∗
        ptsTo (ab 0 + 2376#64) .full bs2 ∗ ptsTo (ab 0 + 2384#64) .full bs3 ∗
        ptsToU64 (ab 0 + 1064#64) .full kpkClonePtr ∗ ptsToU64 (ab 0 + 1072#64) .full 1568#64 ∗
        ptsToU8 (ab 0 + 1465#64) .full 0#8 ∗ m.Heap pa sa -∗
        hsWpBlock pl ctx m pops sops ab retPost tailPost 169
          [.int .w64 sretPtr, .int .w64 w0,
           .int .w64 (word64OfBytesLE bs3 0), .int .w64 (word64OfBytesLE bs2 0),
           .int .w64 (word64OfBytesLE bs0 0), .int .w64 w1,
           .int .w64 (word64OfBytesLE bs1 0), .int .w64 (ab 0 + 128#64)])) ⊢
    hsWpBlock pl ctx m pops sops ab retPost tailPost 167
      [.int .w64 sretPtr, .int .w64 w0, .int .w64 w1, .int .w64 (ab 0 + 128#64)] := by
  ipm enter as [hctx, hu0, hu1, hu2, hu3, hkptr, hklen, hu1465, hkU, hkBlk, hheap, hcont]
  v5_ipm_do prog_enter
  hs_step_ops
  ipm have h1465_u consuming [H] by Entails.of_eq (enc8_to_u8 _ _)
  v5_ipm_do prog_enter
  hs_step_ops
  hs_exec 1, 4, 3, 0, (E.deallocOk kpkClonePtr 1568 pa sa), freeBlockNoRefundSpec, [hkU, hkBlk, hheap] by
    ipm goal split left []; · ipm goal pure; exact ⟨rfl, hkpkNz⟩
    ipm frame
  ipm intro hheap2
  v5_ipm_do (dsimp only [wpOps]; prog_term)
  rename_i bs0 hlen0 bs1 hlen1 bs2 hlen2 bs3 hlen3
  ipm have hc1 consuming [hcont] by sepForall2_elim bs0 bs1
  ipm have hc2 consuming [hc1] by sepForall2_elim bs2 bs3
  ipm goal apply hyp hc2
  ipm goal split left []; · ipm goal pure; exact ⟨hlen0, hlen1, hlen2, hlen3⟩
  ipm frame

/-- `b166 → b167 → b168 → b169 → b36 → b37`: frees `secBuf` (`192` B) and `kpkClonePtr` (`1568` B),
drops `SessionRecordRawOwn`, writes `SignalProtocolError` tag 10 to `sretPtr`, reclaims the full
`7312`-byte stack frame, and returns `retPost []`. -/
private theorem hs_blk166_dh_err {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortP : SepProp}
    (E : HsEnv ctx m F K pops sops abortP)
    {ab : AllocaId → BitVec 64}
    (retPost tailPost : List Val → SepProp)
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr secBuf w1 : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair)
    (bundle : PreKeyBundleData) (selfS : Bool)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (pa sa : Nat)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hkpkLen : bundle.kyberPreKeyPublicRaw.length = 1568)
    (hsecNz : secBuf ≠ 0#64)
    [∀ rv, AtomSep.IPM.ElimBupd (retPost rv)] :
    (ctx ∗
      ptsToUninit (ab 0) 120 ∗
      ptsToU64 (ab 0 + 120#64) .full (ab 0 + 968#64) ∗
      InitiateLocals pl (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr ∗
      SessionRecordRawOwn m.Block (ab 0 + 296#64) .full prev curr ∗
      InitiateParams75c m (ab 0) kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
      InitiateWakerSlots pl (ab 0) ∗
      ptsToUninit (ab 0 + 1520#64) 5744 ∗
      ptsToU64 (ab 0 + 7264#64) .full 192#64 ∗
      ptsToU64 (ab 0 + 7272#64) .full secBuf ∗
      ptsToUninit (ab 0 + 7280#64) 32 ∗
      ptsToUninit secBuf 192 ∗ m.Block secBuf 192 ∗
      ptsToUninit sretPtr 48 ∗ m.Heap pa sa ∗
      ((ctx ∗ ptsToUninit (ab 0) 7312 ∗ PollReadyUnitResultOwn m.Block sretPtr false ∗ m.Heap pa sa) -∗
        retPost [])) ⊢
    hsWpBlock pl ctx m pops sops ab retPost tailPost 166
      [.int .w64 192#64, .int .w64 sretPtr, .int .w64 (speTagBaseWord + 10#64),
       .int .w64 secBuf, .int .w64 w1, .int .w64 (ab 0 + 128#64)] := by
  ipm enter as [hctx, hu0, h120, hloc, hsr, hparams, hwaker, hu1520, hcap, hptr, hu7280,
    hsecU, hsecBlk, hsret, hheap, herr]
  -- Enter b166, open InitiateParams75c under |==> before Op.call 1 4, and call dealloc(secBuf, 192, 1)
  v5_ipm_do prog_enter
  hs_step_ops
  ipm update [pure hkpkNz, hu664_400, hkptr, hklen, hu1080_385, hu1465_1, hu1466_30, hkU, hkBlk]
    consuming [hparams] by params75c_err_open m (ab 0) kpkClonePtr ourIk ourIdSk baseKp bundle selfS hkpkLen
  hs_exec 1, 4, 3, 0, (E.deallocOk secBuf 192 pa sa), freeBlockNoRefundSpec, [hsecU, hsecBlk, hheap] by
    ipm goal split left []; · ipm goal pure; exact ⟨rfl, hsecNz⟩
    ipm frame
  ipm intro hheap1
  v5_ipm_do (dsimp only [wpOps]; prog_term)
  -- Split 2360..2392 and delegate b167..b168 to fast isolated helper
  ipm have [hu1520_a, hu2360] consuming [hu1520] by u_split_ab (ab 0) 1520 840 4904 2360
  ipm have [hu2360_8, hu2368] consuming [hu2360] by u_split_ab (ab 0) 2360 8 4896 2368
  ipm have [hu2368_8, hu2376] consuming [hu2368] by u_split_ab (ab 0) 2368 8 4888 2376
  ipm have [hu2376_8, hu2384] consuming [hu2376] by u_split_ab (ab 0) 2376 8 4880 2384
  ipm have [hu2384_8, hu2392] consuming [hu2384] by u_split_ab (ab 0) 2384 8 4872 2392
  ipm have [pers hctx] consuming [hctx] by Entails.rfl
  ipm goal apply by hs_blk167_b168_err E retPost tailPost sretPtr kpkClonePtr (speTagBaseWord + 10#64) w1 pa sa hkpkNz
  ipm goal split left []; · ipm frame
  ipm frame
  ipm intro bs0; ipm intro bs1; ipm intro bs2; ipm intro bs3
  ipm intro [pure hbsLen, h2360, h2368, h2376, h2384, hkptr', hklen', h1465_u, hheap2]
  -- b169: drop SessionRecord and write 48B error to sretPtr
  ipm goal apply by hs_blk169_drop_sr E retPost tailPost sretPtr (speTagBaseWord + 10#64) w1
    (word64OfBytesLE bs0 0) (word64OfBytesLE bs1 0) (word64OfBytesLE bs2 0) (word64OfBytesLE bs3 0)
    (by decide) prev curr pa sa
  ipm frame
  ipm intro [hsrU, hsret0, hsret8, hheap3]
  ipm have hpoll_err consuming [hsret0, hsret8] by
    fold_spe_tag10 (block := m.Block) sretPtr hsret48 w1 (word64OfBytesLE bs0 0) (word64OfBytesLE bs1 0) (word64OfBytesLE bs2 0) (word64OfBytesLE bs3 0)
  -- Reclaim remaining stack slots into ptsToUninit (ab 0) 7312 (retPost [] has ElimBupd!)
  ipm update u120 consuming [h120] by u_reclaim8 _ _
  ipm have u0_128 consuming [hu0, u120] by u_merge (p := ab 0) (m := 120) (n := 8) (k := 128) rfl rfl
  ipm update ukptr consuming [hkptr'] by u_reclaim8 _ _
  ipm update uklen consuming [hklen'] by u_reclaim8 _ _
  ipm update u1465 consuming [h1465_u] by u_reclaim1 _ _
  ipm have u664_1 consuming [hu664_400, ukptr] by u_merge_ab (ab 0) 664 400 8 1064
  ipm have u664_2 consuming [u664_1, uklen] by u_merge_ab (ab 0) 664 408 8 1072
  ipm have u664_3 consuming [u664_2, hu1080_385] by u_merge_ab (ab 0) 664 416 385 1080
  ipm have u664_4 consuming [u664_3, u1465] by u_merge_ab (ab 0) 664 801 1 1465
  ipm have u664_all consuming [u664_4, hu1466_30] by u_merge_ab (ab 0) 664 802 30 1466
  ipm update ucap consuming [hcap] by u_reclaim8 _ _
  ipm update uptr consuming [hptr] by u_reclaim8 _ _
  ipm update u2360 consuming [h2360] by ptsTo_reclaim_len (bs := bs0) 8 hbsLen.1
  ipm update u2368 consuming [h2368] by ptsTo_reclaim_len (bs := bs1) 8 hbsLen.2.1
  ipm update u2376 consuming [h2376] by ptsTo_reclaim_len (bs := bs2) 8 hbsLen.2.2.1
  ipm update u2384 consuming [h2384] by ptsTo_reclaim_len (bs := bs3) 8 hbsLen.2.2.2
  ipm have v1 consuming [hu1520_a, u2360] by u_merge_ab (ab 0) 1520 840 8 2360
  ipm have v2 consuming [v1, u2368] by u_merge_ab (ab 0) 1520 848 8 2368
  ipm have v3 consuming [v2, u2376] by u_merge_ab (ab 0) 1520 856 8 2376
  ipm have v4 consuming [v3, u2384] by u_merge_ab (ab 0) 1520 864 8 2384
  ipm have v5 consuming [v4, hu2392] by u_merge_ab (ab 0) 1520 872 4872 2392
  ipm have v6 consuming [v5, ucap] by u_merge_ab (ab 0) 1520 5744 8 7264
  ipm have v7 consuming [v6, uptr] by u_merge_ab (ab 0) 1520 5752 8 7272
  ipm have u1520_all consuming [v7, hu7280] by u_merge_ab (ab 0) 1520 5760 32 7280
  ipm update u7312 consuming [u0_128, hloc, hsrU, u664_all, hwaker, u1520_all] by
    reclaim_alloca_from_stage1 pl (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr
  ipm goal apply hyp herr
  ipm goal split left []; · ipm frame
  ipm frame

/-! ## 4. Per-Leg V5 DH Proofs (`b69 → b81 → b96 → b112 → b128`) -/

/-- `b69..b77`: allocates `192`-byte `secBuf`, writes `32` `0xff` bytes, runs DH1
(`ourIdSk × bundle.signedPreKeyPublic`), and either returns error or lands at `b81`. -/
private theorem hs_blk69_dh1 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortP : SepProp}
    (E : HsEnv ctx m F K pops sops abortP)
    {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : HsHab sp0 ab)
    (retPost tailPost : List Val → SepProp)
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair)
    (bundle : PreKeyBundleData) (selfS : Bool)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    {pa2 sa2 : Nat}
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hkpkLen : bundle.kyberPreKeyPublicRaw.length = 1568)
    (hpa2 : 420000 ≤ pa2) (hsa2 : 64 ≤ sa2)
    [∀ rv, AtomSep.IPM.ElimBupd (retPost rv)] :
    let dh1 := (x25519Ref ourIdSk.bytes bundle.signedPreKeyPublic.bytes).toList
    (ctx ∗
      ptsToUninit (ab 0) 120 ∗
      ptsToU64 (ab 0 + 120#64) .full (ab 0 + 968#64) ∗
      InitiateLocals pl (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr ∗
      SessionRecordRawOwn m.Block (ab 0 + 296#64) .full prev curr ∗
      InitiateParams75c m (ab 0) kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
      InitiateWakerSlots pl (ab 0) ∗
      ptsToUninit (ab 0 + 1520#64) 5792 ∗
      ptsToUninit sretPtr 48 ∗ m.Heap pa2 sa2 ∗
      (∀ₛ (pa' sa' : Nat),
        (⌜(dh1 == List.replicate 32 0#8) = true ∧ pa2 - 420000 ≤ pa' ∧ sa2 - 64 ≤ sa'⌝ ∗
          ctx ∗ ptsToUninit (ab 0) 7312 ∗ PollReadyUnitResultOwn m.Block sretPtr false ∗ m.Heap pa' sa') -∗
        retPost []) ∗
      (∀ₛ (secBuf : BitVec 64) (pa' sa' : Nat),
        (⌜(dh1 == List.replicate 32 0#8) = false ∧ secBuf ≠ 0#64 ∧ secBuf.toNat + 192 ≤ 2 ^ 64 ∧
          pa2 - 420000 ≤ pa' ∧ sa2 - 64 ≤ sa'⌝ ∗
          ctx ∗ ptsToUninit (ab 0) 120 ∗ ptsToU64 (ab 0 + 120#64) .full (ab 0 + 968#64) ∗
          InitiateLocals pl (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr ∗
          SessionRecordRawOwn m.Block (ab 0 + 296#64) .full prev curr ∗
          InitiateParams75c m (ab 0) kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
          InitiateWakerSlots pl (ab 0) ∗
          ptsToUninit (ab 0 + 1520#64) 5744 ∗
          ptsToU64 (ab 0 + 7264#64) .full 192#64 ∗ ptsToU64 (ab 0 + 7272#64) .full secBuf ∗
          ptsToU64 (ab 0 + 7280#64) .full 64#64 ∗ ptsToUninit (ab 0 + 7288#64) 24 ∗
          ptsTo secBuf .full (List.replicate 32 0xff#8 ++ dh1) ∗
          ptsToUninit (secBuf + 64#64) 128 ∗ m.Block secBuf 192 ∗
          ptsToUninit sretPtr 48 ∗ m.Heap pa' sa') -∗
        hsWpBlock pl ctx m pops sops ab retPost tailPost 81
          [.int .w64 sretPtr, .int .w64 (ab 0 + 7312#64), .int .w64 64#64,
           .int .w64 (ab 0 + 840#64), .int .w64 (ab 0 + 904#64), .int .w64 (ab 0 + 1032#64),
           .int .w64 (ab 0 + 1000#64), .int .w64 secBuf, .int .w64 (ab 0 + 128#64)])) ⊢
    hsWpBlock pl ctx m pops sops ab retPost tailPost 69
      [.int .w64 sretPtr, .int .w64 (ab 0 + 7312#64), .int .w64 (ab 0 + 840#64),
       .int .w64 (ab 0 + 904#64), .int .w64 (ab 0 + 1032#64), .int .w64 (ab 0 + 1000#64),
       .int .w64 1568#64, .int .w64 (ab 0 + 128#64)] := by
  intro dh1
  ipm enter as [hctx, hu0, h120, hloc, hsr, hparams, hwaker, hu1520, hsret, hheap, herr, hok]
  -- b69: no_alloc_shim + __rust_alloc(192, 1)
  v5_ipm_do prog_enter
  hs_step_ops
  hs_exec 11, 14, 0, 0, E.noAllocShimOk, rustNoAllocShimSpec, [] by ipm frame
  ipm intro _hshim
  hs_step_ops
  have hm192p : mallocPhysCost 192 ≤ pa2 := by
    have : mallocPhysCost 192 ≤ 210000 := by decide
    omega
  have hm192s : mallocSlotsCost 192 ≤ sa2 := by
    have : mallocSlotsCost 192 ≤ 32 := by decide
    omega
  hs_exec 12, 11, 2, 1, (E.allocOk 192 1 pa2 sa2), hsAllocSpec, [hheap] by
    ipm goal split left []; · ipm goal pure; exact ⟨rfl, rfl, by decide, by decide, by decide, by decide, hm192p, hm192s⟩
    ipm frame
  ipm intro secBuf; ipm intro [pure hsecP, hsecU, hsecBlk, hheap1]
  hs_step_ops
  rw [show (secBuf == 0#64) = false by rw [beq_eq_false_iff_ne]; exact hsecP.1]
  simp only [Bool.false_eq_true, ↓reduceIte]
  -- Split stack uninit (1520..7312) around 5632..5656 (sret24) and 7264..7288 (secVec)
  ipm have [hu1520_a, hu5632] consuming [hu1520] by u_split_ab (ab 0) 1520 4112 1680 5632
  ipm have [hu5632_24, hu5656] consuming [hu5632] by u_split_ab (ab 0) 5632 24 1656 5656
  ipm have [hu5656_a, hu7264] consuming [hu5656] by u_split_ab (ab 0) 5656 1608 48 7264
  ipm have [hu7264_8, hu7272] consuming [hu7264] by u_split_ab (ab 0) 7264 8 40 7272
  ipm have [hu7272_8, hu7280] consuming [hu7272] by u_split_ab (ab 0) 7272 8 32 7280
  ipm have [hu7280_8, hu7288_24] consuming [hu7280] by u_split_ab (ab 0) 7280 8 24 7288
  -- Split secBuf (192B) into 16 + 16 + 32 + 128
  ipm have [hs0_16, hs16] consuming [hsecU] by u_split (p := secBuf) (m := 16) (n := 176) (k := 192) rfl rfl
  ipm have [hs16_16, hs32] consuming [hs16] by u_split_ab secBuf 16 16 160 32
  ipm have [hs32_32, hs64_128] consuming [hs32] by u_split_ab secBuf 32 32 128 64
  -- Borrow DH keys from InitiateParams75c
  ipm have [[hskOur, hskBase, hpkBik, hpkSpk, hopk], hparamsW] consuming [hparams] by
    params75c_dh_lens m (ab 0) kpkClonePtr ourIk ourIdSk baseKp bundle selfS
  -- b70: write secVec (192, secBuf, 32), write 32 0xff bytes, call calc_agr (sym 14 cc 16)
  v5_ipm_do prog_enter
  hs_step_ops
  -- H=secBuf+16, H1=secBuf, H11=7280, H111=7272, H1111=7264
  ipm have hff16_hi consuming [H] by Entails.of_eq (enc128_to_u128 _ _)
  ipm have hff16_lo consuming [H1] by Entails.of_eq (enc128_to_u128 _ _)
  ipm have hlen32 consuming [H11] by Entails.of_eq (enc64_to_u64 _ _)
  ipm have hptrS consuming [H111] by Entails.of_eq (enc64_to_u64 _ _)
  ipm have hcapS consuming [H1111] by Entails.of_eq (enc64_to_u64 _ _)
  ipm have hff32 consuming [hff16_lo, hff16_hi] by fold_ff32 secBuf
  have hm32p : mallocPhysCost 32 ≤ pa2 - mallocPhysCost 192 := by
    have h1 : mallocPhysCost 192 ≤ 210000 := by decide
    have h2 : mallocPhysCost 32 ≤ 210000 := by decide
    omega
  have hm32s : mallocSlotsCost 32 ≤ sa2 - mallocSlotsCost 192 := by
    have h1 : mallocSlotsCost 192 ≤ 32 := by decide
    have h2 : mallocSlotsCost 32 ≤ 32 := by decide
    omega
  hs_sret 14, 16, 2, (E.hproto.private_key_calc_agr_ok (ab 0 + 5632#64) (ab 0 + 872#64) (ab 0 + 1000#64)
      .full .full ourIdSk bundle.signedPreKeyPublic (pa2 - mallocPhysCost 192) (sa2 - mallocSlotsCost 192)),
    privateKeyCalculateAgreementSpec, [hu5632_24, hskOur, hpkSpk, hheap1] by
    ipm goal split left []; · ipm goal pure; exact ⟨rfl, rfl, rfl, ab0_bound hab (by omega), hm32p, hm32s⟩
    ipm frame
  ipm intro [hskOur', hpkSpk', hagr]
  -- Restore InitiateParams75c
  ipm have hparams' consuming [hparamsW, hskOur', hskBase, hpkBik, hpkSpk', hopk] by sepImp_mp _ _
  cases hdh1 : (dh1 == List.replicate 32 0#8) with
  | true =>
    ipm ctx clear [hok]
    ipm have ⟨pure w1, pure w2, pure hw1, hs0, hs1, hs2, hheap2⟩ consuming [hagr] by
      curveAgr_err_open (m.Heap) (m.Block) (pa2 - mallocPhysCost 192) (sa2 - mallocSlotsCost 192)
        (ab 0 + 5632#64) ourIdSk bundle.signedPreKeyPublic hdh1
    ipm have hs1' consuming [hs1] by Entails.of_eq (congrArg (fun p => ptsToU64 p .full w1) (ab_add (ab 0) (a := 5632) (b := 8) (c := 5640) rfl))
    ipm have hs2' consuming [hs2] by Entails.of_eq (congrArg (fun p => ptsToU64 p .full w2) (ab_add (ab 0) (a := 5632) (b := 16) (c := 5648) rfl))
    -- Step b70 tail → b71 → b78 → b90 → b91 → b166!
    hs_step_ops
    v5_ipm_do prog_enter; hs_step_ops
    rw [w1_low8_eq_3 hw1]; dsimp only [BitVec.reduceSub, BitVec.reduceSLT, BitVec.reduceEq, BitVec.reduceULE,
      BitVec.saddOverflow, BitVec.ssubOverflow, BitVec.toInt_ofNat, Nat.reducePow, Nat.reduceMod,
      Bool.not_false, Bool.not_true, Bool.xor_false, Bool.and_true, ↓reduceIte]
    simp only [cond_dh_err_eq, ↓reduceIte]
    v5_ipm_do prog_enter; hs_step_ops
    v5_ipm_do prog_enter; hs_step_ops
    v5_ipm_do prog_enter; hs_step_ops
    -- Reclaim sret24, len32, ff32 inside b166 (b166 calls dealloc, so reclaim right after entering b166? No, b166's Op.call absorbs |==>!)
    -- Wait: hs_blk166_dh_err needs ptsToUninit directly, and b166 doesn't have ElimBupd yet, so reclaim via hs_blk166_dh_err?
    -- Actually BlockAbsorbsBupd cliHsInitiate_l1 166 true! Let's check or do reclaim inside b166!
    have hpa'_ge : pa2 - 420000 ≤ pa2 - mallocPhysCost 192 := by
      have : mallocPhysCost 192 ≤ 210000 := by decide
      omega
    have hsa'_ge : sa2 - 64 ≤ sa2 - mallocSlotsCost 192 := by
      have : mallocSlotsCost 192 ≤ 32 := by decide
      omega
    ipm update hu5632' consuming [hs0, hs1', hs2'] by reclaim_sret24 (ab 0) 1#64 w1 w2
    ipm have hm1 consuming [hu1520_a, hu5632'] by u_merge_ab (ab 0) 1520 4112 24 5632
    ipm have hu1520_all consuming [hm1, hu5656_a] by u_merge_ab (ab 0) 1520 4136 1608 5656
    ipm update ulen32 consuming [hlen32] by u_reclaim8 _ _
    ipm have hu7280_32 consuming [ulen32, hu7288_24] by u_merge_ab (ab 0) 7280 8 24 7288
    ipm update hffU consuming [hff32] by ptsTo_reclaim_len (bs := List.replicate 32 0xff#8) 32 (by simp)
    ipm have hsecU1 consuming [hffU, hs32_32] by u_merge (p := secBuf) (m := 32) (n := 32) (k := 64) rfl rfl
    ipm have hsecU_all consuming [hsecU1, hs64_128] by u_merge (p := secBuf) (m := 64) (n := 128) (k := 192) rfl rfl
    ipm goal apply by hs_blk166_dh_err E retPost tailPost sretPtr remotePtr localPtr sessPtr idPtr bundlePtr
      kpkClonePtr secBuf 0#64 ourIk ourIdSk baseKp bundle selfS prev curr
      (pa2 - mallocPhysCost 192) (sa2 - mallocSlotsCost 192) hsret48 hkpkLen hsecP.1
    ipm frame
    ipm intro [hctx', hu7312, hres, hheap3]
    ipm have herr' consuming [herr] by sepForall2_elim (pa2 - mallocPhysCost 192) (sa2 - mallocSlotsCost 192)
    ipm goal apply hyp herr'
    ipm goal split left []; · ipm goal pure; exact ⟨trivial, hpa'_ge, hsa'_ge⟩
    ipm frame
  | false =>
    ipm ctx clear [herr]
    ipm have ⟨pure dhPtr, pure hdhP, hs0, hs1, hs2, hdhBs, hdhBlk, hheap2⟩ consuming [hagr] by
      curveAgr_ok_open (m.Heap) (m.Block) (pa2 - mallocPhysCost 192) (sa2 - mallocSlotsCost 192)
        (ab 0 + 5632#64) ourIdSk bundle.signedPreKeyPublic hdh1
    ipm have hs1' consuming [hs1] by Entails.of_eq (congrArg (fun p => ptsToU64 p .full dhPtr) (ab_add (ab 0) (a := 5632) (b := 8) (c := 5640) rfl))
    ipm have hs2' consuming [hs2] by Entails.of_eq (congrArg (fun p => ptsToU64 p .full 32#64) (ab_add (ab 0) (a := 5632) (b := 16) (c := 5648) rfl))
    -- Step b70 tail → b74 → b75 → b76 → b77 up to memcpy
    hs_step_ops
    simp only [cond_dh_ok_eq, ↓reduceIte]
    v5_ipm_do prog_enter; hs_step_ops
    v5_ipm_do prog_enter; hs_step_ops
    v5_ipm_do prog_enter; hs_step_ops
    v5_ipm_do prog_enter; hs_step_ops
    -- Call memcpy(secBuf + 32, dhPtr, 32)
    have hsec32 : (secBuf + 32#64).toNat + 32 ≤ 2 ^ 64 := by
      have := hsecP.2.2; bv_omega
    hs_exec 6, 10, 3, 1, (E.memcpyOk .full dh1), memcpyUninitSpec, [hs32_32, hdhBs] by
      ipm goal split left []
      · ipm goal pure; exact ⟨by simp [dh1], hsec32, hdhP.2⟩
      rw [show (32#64).toNat = 32 from rfl]; ipm frame
    ipm intro _hmc; ipm intro [hs32_dh1, hdhBs', pure _hmcEq]
    -- Step b77 store len=64 at 7280, reclaim sret24 & dhPtr before dealloc(dhPtr, 32, 1)
    hs_step_ops
    ipm have hlen64 consuming [H] by Entails.of_eq (enc64_to_u64 _ _)
    ipm update hu5632' consuming [hs0, hs1', hs2'] by reclaim_sret24 (ab 0) 0#64 dhPtr 32#64
    ipm have hm1 consuming [hu1520_a, hu5632'] by u_merge_ab (ab 0) 1520 4112 24 5632
    ipm have hu1520_all consuming [hm1, hu5656_a] by u_merge_ab (ab 0) 1520 4136 1608 5656
    ipm update hdhU consuming [hdhBs'] by ptsTo_reclaim_len (bs := dh1) 32 (by simp [dh1])
    hs_exec 1, 4, 3, 0, (E.deallocOk dhPtr 32 (pa2 - mallocPhysCost 192 - mallocPhysCost 32)
        (sa2 - mallocSlotsCost 192 - mallocSlotsCost 32)), freeBlockNoRefundSpec, [hdhU, hdhBlk, hheap2] by
      ipm goal split left []; · ipm goal pure; exact ⟨rfl, hdhP.1⟩
      ipm frame
    ipm intro hheap3
    hs_step_ops
    ipm have hsec64 consuming [hff32, hs32_dh1] by
      ptsTo_append_32 secBuf (List.replicate 32 0xff#8) dh1 32 (by simp) (by simp [dh1]) (by omega)
    have hpa'_ge : pa2 - 420000 ≤ pa2 - mallocPhysCost 192 - mallocPhysCost 32 := by
      have h1 : mallocPhysCost 192 ≤ 210000 := by decide
      have h2 : mallocPhysCost 32 ≤ 210000 := by decide
      omega
    have hsa'_ge : sa2 - 64 ≤ sa2 - mallocSlotsCost 192 - mallocSlotsCost 32 := by
      have h1 : mallocSlotsCost 192 ≤ 32 := by decide
      have h2 : mallocSlotsCost 32 ≤ 32 := by decide
      omega
    ipm have hok1 consuming [hok] by sepForall1_elim secBuf
    ipm have hok' consuming [hok1] by
      sepForall2_elim (pa2 - mallocPhysCost 192 - mallocPhysCost 32) (sa2 - mallocSlotsCost 192 - mallocSlotsCost 32)
    ipm goal apply hyp hok'
    ipm goal split left []; · ipm goal pure; exact ⟨trivial, hsecP.1, hsecP.2.2, hpa'_ge, hsa'_ge⟩
    ipm goal split left [hctx]; · ipm frame
    ipm frame

/-- `b81..b88`: copies `baseKp.privateKey` to `ab 0 + 2464..2496`, runs DH2
(`baseKp.privateKey × bundle.identityKey.publicKey`), and either returns error or lands at `b96`. -/
private theorem hs_blk81_dh2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortP : SepProp}
    (E : HsEnv ctx m F K pops sops abortP)
    {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : HsHab sp0 ab)
    (retPost tailPost : List Val → SepProp)
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr secBuf : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair)
    (bundle : PreKeyBundleData) (selfS : Bool)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (secPrev : List (BitVec 8))
    {pa sa : Nat}
    (hsecPrevLen : secPrev.length = 64)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hkpkLen : bundle.kyberPreKeyPublicRaw.length = 1568)
    (hsecNz : secBuf ≠ 0#64) (hsecBnd : secBuf.toNat + 192 ≤ 2 ^ 64)
    (hpa : 210000 ≤ pa) (hsa : 32 ≤ sa)
    [∀ rv, AtomSep.IPM.ElimBupd (retPost rv)] :
    let dh2 := (x25519Ref baseKp.privateKey.bytes bundle.identityKey.publicKey.bytes).toList
    (ctx ∗
      ptsToUninit (ab 0) 120 ∗
      ptsToU64 (ab 0 + 120#64) .full (ab 0 + 968#64) ∗
      InitiateLocals pl (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr ∗
      SessionRecordRawOwn m.Block (ab 0 + 296#64) .full prev curr ∗
      InitiateParams75c m (ab 0) kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
      InitiateWakerSlots pl (ab 0) ∗
      ptsToUninit (ab 0 + 1520#64) 5744 ∗
      ptsToU64 (ab 0 + 7264#64) .full 192#64 ∗ ptsToU64 (ab 0 + 7272#64) .full secBuf ∗
      ptsToU64 (ab 0 + 7280#64) .full 64#64 ∗ ptsToUninit (ab 0 + 7288#64) 24 ∗
      ptsTo secBuf .full secPrev ∗ ptsToUninit (secBuf + 64#64) 128 ∗ m.Block secBuf 192 ∗
      ptsToUninit sretPtr 48 ∗ m.Heap pa sa ∗
      (∀ₛ (pa' sa' : Nat),
        (⌜(dh2 == List.replicate 32 0#8) = true ∧ pa - 210000 ≤ pa' ∧ sa - 32 ≤ sa'⌝ ∗
          ctx ∗ ptsToUninit (ab 0) 7312 ∗ PollReadyUnitResultOwn m.Block sretPtr false ∗ m.Heap pa' sa') -∗
        retPost []) ∗
      (∀ₛ (pa' sa' : Nat),
        (⌜(dh2 == List.replicate 32 0#8) = false ∧ pa - 210000 ≤ pa' ∧ sa - 32 ≤ sa'⌝ ∗
          ctx ∗ ptsToUninit (ab 0) 120 ∗ ptsToU64 (ab 0 + 120#64) .full (ab 0 + 968#64) ∗
          InitiateLocals pl (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr ∗
          SessionRecordRawOwn m.Block (ab 0 + 296#64) .full prev curr ∗
          InitiateParams75c m (ab 0) kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
          InitiateWakerSlots pl (ab 0) ∗
          ptsToUninit (ab 0 + 1520#64) 944 ∗
          PrivateKeyAt (ab 0 + 2464#64) .full baseKp.privateKey ∗
          ptsToUninit (ab 0 + 2496#64) 4768 ∗
          ptsToU64 (ab 0 + 7264#64) .full 192#64 ∗ ptsToU64 (ab 0 + 7272#64) .full secBuf ∗
          ptsToU64 (ab 0 + 7280#64) .full 96#64 ∗ ptsToUninit (ab 0 + 7288#64) 24 ∗
          ptsTo secBuf .full (secPrev ++ dh2) ∗
          ptsToUninit (secBuf + 96#64) 96 ∗ m.Block secBuf 192 ∗
          ptsToUninit sretPtr 48 ∗ m.Heap pa' sa') -∗
        hsWpBlock pl ctx m pops sops ab retPost tailPost 96
          [.int .w64 sretPtr, .int .w64 (ab 0 + 7312#64), .int .w64 96#64,
           .int .w64 (ab 0 + 840#64), .int .w64 (ab 0 + 904#64), .int .w64 (ab 0 + 1032#64),
           .int .w64 (ab 0 + 1000#64), .int .w64 (ab 0 + 128#64)])) ⊢
    hsWpBlock pl ctx m pops sops ab retPost tailPost 81
      [.int .w64 sretPtr, .int .w64 (ab 0 + 7312#64), .int .w64 64#64,
       .int .w64 (ab 0 + 840#64), .int .w64 (ab 0 + 904#64), .int .w64 (ab 0 + 1032#64),
       .int .w64 (ab 0 + 1000#64), .int .w64 secBuf, .int .w64 (ab 0 + 128#64)] := by
  intro dh2
  ipm enter as [hctx, hu0, h120, hloc, hsr, hparams, hwaker, hu1520, hcap, hptr, hlen64, hu7288,
    hsecPrev, hsecRem, hsecBlk, hsret, hheap, herr, hok]
  -- Split 1520..7264 around 2464..2496 (baseKp.privateKey copy) and 5632..5656 (sret24)
  ipm have [hu1520_a, hu2464] consuming [hu1520] by u_split_ab (ab 0) 1520 944 4800 2464
  ipm have [hu2464_16, hu2480] consuming [hu2464] by u_split_ab (ab 0) 2464 16 4784 2480
  ipm have [hu2480_16, hu2496] consuming [hu2480] by u_split_ab (ab 0) 2480 16 4768 2496
  ipm have [hu2496_a, hu5632] consuming [hu2496] by u_split_ab (ab 0) 2496 3136 1632 5632
  ipm have [hu5632_24, hu5656] consuming [hu5632] by u_split_ab (ab 0) 5632 24 1608 5656
  -- Borrow DH keys and split baseKp.privateKey at 936 into two w128s for copy to 2464..2496
  ipm have [[hskOur, hskBase, hpkBik, hpkSpk, hopk], hparamsW] consuming [hparams] by
    params75c_dh_lens m (ab 0) kpkClonePtr ourIk ourIdSk baseKp bundle selfS
  ipm have [pure hskBaseB, hb_lo, hb_hi0] consuming [hskBase] by
    privKey_to_qpair (ab 0 + 936#64) baseKp.privateKey
  ipm have hb_hi consuming [hb_hi0] by
    Entails.of_eq (congrArg (fun p => ptsToU128 p .full _) (ab_add (ab 0) (a := 936) (b := 16) (c := 952) rfl))
  -- Step b81 up to Op.call 14 16 (calc_agr)
  v5_ipm_do prog_enter
  hs_step_ops
  ipm have h2480_u consuming [H] by Entails.of_eq (enc128_to_u128 _ _)
  ipm have h2464_u consuming [H1] by Entails.of_eq (enc128_to_u128 _ _)
  -- Fold PrivateKeyAt at 2464 and restore PrivateKeyAt at 936
  ipm have hsk2464 consuming [h2464_u, h2480_u] by
    (show (ptsToU128 (ab 0 + 2464#64) .full (word128OfBytesLE baseKp.privateKey.bytes.toList 0) ∗
           ptsToU128 (ab 0 + 2480#64) .full (word128OfBytesLE (baseKp.privateKey.bytes.toList.drop 16) 0)) ⊢
          PrivateKeyAt (ab 0 + 2464#64) .full baseKp.privateKey by
      dsimp only [PrivateKeyAt]
      rw [pure_eq_emp (ab0_bound hab (by omega)), emp_sepConj,
          split32_qpair (ab 0 + 2464#64) .full baseKp.privateKey.bytes.toList baseKp.privateKey.bytes.2,
          ab_add (ab 0) (a := 2464) (b := 16) (c := 2480) rfl]; exact Entails.rfl)
  ipm have hskBase' consuming [hb_lo, hb_hi] by
    (show (ptsToU128 (ab 0 + 936#64) .full (word128OfBytesLE baseKp.privateKey.bytes.toList 0) ∗
           ptsToU128 (ab 0 + 952#64) .full (word128OfBytesLE (baseKp.privateKey.bytes.toList.drop 16) 0)) ⊢
          PrivateKeyAt (ab 0 + 936#64) .full baseKp.privateKey by
      dsimp only [PrivateKeyAt]
      rw [pure_eq_emp hskBaseB, emp_sepConj,
          split32_qpair (ab 0 + 936#64) .full baseKp.privateKey.bytes.toList baseKp.privateKey.bytes.2,
          ab_add (ab 0) (a := 936) (b := 16) (c := 952) rfl]; exact Entails.rfl)
  have hm32p : mallocPhysCost 32 ≤ pa := by
    have : mallocPhysCost 32 ≤ 210000 := by decide
    omega
  have hm32s : mallocSlotsCost 32 ≤ sa := by
    have : mallocSlotsCost 32 ≤ 32 := by decide
    omega
  hs_sret 14, 16, 2, (E.hproto.private_key_calc_agr_ok (ab 0 + 5632#64) (ab 0 + 2464#64) (ab 0 + 968#64)
      .full .full baseKp.privateKey bundle.identityKey.publicKey pa sa),
    privateKeyCalculateAgreementSpec, [hu5632_24, hsk2464, hpkBik, hheap] by
    ipm goal split left []; · ipm goal pure; exact ⟨rfl, rfl, rfl, ab0_bound hab (by omega), hm32p, hm32s⟩
    ipm frame
  ipm intro [hsk2464', hpkBik', hagr]
  ipm have hparams' consuming [hparamsW, hskOur, hskBase', hpkBik', hpkSpk, hopk] by sepImp_mp _ _
  cases hdh2 : (dh2 == List.replicate 32 0#8) with
  | true =>
    ipm ctx clear [hok]
    ipm have ⟨pure w1, pure w2, pure hw1, hs0, hs1, hs2, hheap2⟩ consuming [hagr] by
      curveAgr_err_open (m.Heap) (m.Block) pa sa (ab 0 + 5632#64) baseKp.privateKey bundle.identityKey.publicKey hdh2
    ipm have hs1' consuming [hs1] by Entails.of_eq (congrArg (fun p => ptsToU64 p .full w1) (ab_add (ab 0) (a := 5632) (b := 8) (c := 5640) rfl))
    ipm have hs2' consuming [hs2] by Entails.of_eq (congrArg (fun p => ptsToU64 p .full w2) (ab_add (ab 0) (a := 5632) (b := 16) (c := 5648) rfl))
    -- Step b81 tail → b82 → b92 → b106 → b165!
    hs_step_ops
    v5_ipm_do prog_enter; hs_step_ops
    rw [w1_low8_eq_3 hw1]; dsimp only [BitVec.reduceSub, BitVec.reduceSLT, BitVec.reduceEq, BitVec.reduceULE,
      BitVec.saddOverflow, BitVec.ssubOverflow, BitVec.toInt_ofNat, Nat.reducePow, Nat.reduceMod,
      Bool.not_false, Bool.not_true, Bool.xor_false, Bool.and_true, ↓reduceIte]
    simp only [cond_dh_err_eq, ↓reduceIte]
    v5_ipm_do prog_enter; hs_step_ops
    v5_ipm_do prog_enter; hs_step_ops
    v5_ipm_do prog_enter; hs_step_ops
    ipm update hu5632' consuming [hs0, hs1', hs2'] by reclaim_sret24 (ab 0) 1#64 w1 w2
    ipm update hu2464' consuming [hsk2464'] by reclaim_privKey _ _
    ipm have m1 consuming [hu1520_a, hu2464'] by u_merge_ab (ab 0) 1520 944 32 2464
    ipm have m2 consuming [m1, hu2496_a] by u_merge_ab (ab 0) 1520 976 3136 2496
    ipm have m3 consuming [m2, hu5632'] by u_merge_ab (ab 0) 1520 4112 24 5632
    ipm have hu1520_all consuming [m3, hu5656] by u_merge_ab (ab 0) 1520 4136 1608 5656
    ipm update ulen64 consuming [hlen64] by u_reclaim8 _ _
    ipm have hu7280_32 consuming [ulen64, hu7288] by u_merge_ab (ab 0) 7280 8 24 7288
    ipm update hsecPrevU consuming [hsecPrev] by ptsTo_reclaim_len (bs := secPrev) 64 hsecPrevLen
    ipm have hsecU_all consuming [hsecPrevU, hsecRem] by u_merge (p := secBuf) (m := 64) (n := 128) (k := 192) rfl rfl
    ipm goal apply by hs_blk166_dh_err E retPost tailPost sretPtr remotePtr localPtr sessPtr idPtr bundlePtr
      kpkClonePtr secBuf 0#64 ourIk ourIdSk baseKp bundle selfS prev curr pa sa hsret48 hkpkLen hsecNz
    ipm frame
    ipm intro [hctx', hu7312, hres, hheap3]
    ipm have herr' consuming [herr] by sepForall2_elim pa sa
    ipm goal apply hyp herr'
    ipm goal split left []; · ipm goal pure; exact ⟨trivial, by omega, by omega⟩
    ipm frame
  | false =>
    ipm ctx clear [herr]
    ipm have ⟨pure dhPtr, pure hdhP, hs0, hs1, hs2, hdhBs, hdhBlk, hheap2⟩ consuming [hagr] by
      curveAgr_ok_open (m.Heap) (m.Block) pa sa (ab 0 + 5632#64) baseKp.privateKey bundle.identityKey.publicKey hdh2
    ipm have hs1' consuming [hs1] by Entails.of_eq (congrArg (fun p => ptsToU64 p .full dhPtr) (ab_add (ab 0) (a := 5632) (b := 8) (c := 5640) rfl))
    ipm have hs2' consuming [hs2] by Entails.of_eq (congrArg (fun p => ptsToU64 p .full 32#64) (ab_add (ab 0) (a := 5632) (b := 16) (c := 5648) rfl))
    ipm have [hs64_32, hs96_96] consuming [hsecRem] by u_split_ab secBuf 64 32 96 96
    -- Step b81 tail → b86 → b87 → b88 up to memcpy
    hs_step_ops
    simp only [cond_dh_ok_eq, ↓reduceIte]
    v5_ipm_do prog_enter; hs_step_ops
    v5_ipm_do prog_enter; hs_step_ops
    v5_ipm_do prog_enter; hs_step_ops
    have hsec64 : (secBuf + 64#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
    hs_exec 6, 10, 3, 1, (E.memcpyOk .full dh2), memcpyUninitSpec, [hs64_32, hdhBs] by
      ipm goal split left []
      · ipm goal pure; exact ⟨by simp [dh2], hsec64, hdhP.2⟩
      rw [show (32#64).toNat = 32 from rfl]; ipm frame
    ipm intro _hmc; ipm intro [hs64_dh2, hdhBs', pure _hmcEq]
    hs_step_ops
    ipm have hlen96 consuming [H] by Entails.of_eq (enc64_to_u64 _ _)
    ipm update hu5632' consuming [hs0, hs1', hs2'] by reclaim_sret24 (ab 0) 0#64 dhPtr 32#64
    ipm have m1 consuming [hu2496_a, hu5632'] by u_merge_ab (ab 0) 2496 3136 24 5632
    ipm have hu2496_all consuming [m1, hu5656] by u_merge_ab (ab 0) 2496 3160 1608 5656
    ipm update hdhU consuming [hdhBs'] by ptsTo_reclaim_len (bs := dh2) 32 (by simp [dh2])
    hs_exec 1, 4, 3, 0, (E.deallocOk dhPtr 32 (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32)),
      freeBlockNoRefundSpec, [hdhU, hdhBlk, hheap2] by
      ipm goal split left []; · ipm goal pure; exact ⟨rfl, hdhP.1⟩
      ipm frame
    ipm intro hheap3
    v5_ipm_do (dsimp only [wpOps]; prog_term)
    ipm have hsec96 consuming [hsecPrev, hs64_dh2] by
      ptsTo_append_32 secBuf secPrev dh2 64 hsecPrevLen (by simp [dh2]) (by omega)
    have hpa'_ge : pa - 210000 ≤ pa - mallocPhysCost 32 := by
      have : mallocPhysCost 32 ≤ 210000 := by decide
      omega
    have hsa'_ge : sa - 32 ≤ sa - mallocSlotsCost 32 := by
      have : mallocSlotsCost 32 ≤ 32 := by decide
      omega
    ipm have hok' consuming [hok] by sepForall2_elim (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32)
    ipm goal apply hyp hok'
    ipm goal split left []; · ipm goal pure; exact ⟨trivial, hpa'_ge, hsa'_ge⟩
    ipm goal split left [hctx]; · ipm frame
    ipm frame

/-- `b96..b103`: runs DH3 (`baseKp.privateKey × bundle.signedPreKeyPublic`), and either returns
error or lands at `b112`. -/
private theorem hs_blk96_dh3 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortP : SepProp}
    (E : HsEnv ctx m F K pops sops abortP)
    {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : HsHab sp0 ab)
    (retPost tailPost : List Val → SepProp)
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr secBuf : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair)
    (bundle : PreKeyBundleData) (selfS : Bool)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (secPrev : List (BitVec 8))
    {pa sa : Nat}
    (hsecPrevLen : secPrev.length = 96)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hkpkLen : bundle.kyberPreKeyPublicRaw.length = 1568)
    (hsecNz : secBuf ≠ 0#64) (hsecBnd : secBuf.toNat + 192 ≤ 2 ^ 64)
    (hpa : 210000 ≤ pa) (hsa : 32 ≤ sa)
    [∀ rv, AtomSep.IPM.ElimBupd (retPost rv)] :
    let dh3 := (x25519Ref baseKp.privateKey.bytes bundle.signedPreKeyPublic.bytes).toList
    (ctx ∗
      ptsToUninit (ab 0) 120 ∗
      ptsToU64 (ab 0 + 120#64) .full (ab 0 + 968#64) ∗
      InitiateLocals pl (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr ∗
      SessionRecordRawOwn m.Block (ab 0 + 296#64) .full prev curr ∗
      InitiateParams75c m (ab 0) kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
      InitiateWakerSlots pl (ab 0) ∗
      ptsToUninit (ab 0 + 1520#64) 944 ∗
      PrivateKeyAt (ab 0 + 2464#64) .full baseKp.privateKey ∗
      ptsToUninit (ab 0 + 2496#64) 4768 ∗
      ptsToU64 (ab 0 + 7264#64) .full 192#64 ∗ ptsToU64 (ab 0 + 7272#64) .full secBuf ∗
      ptsToU64 (ab 0 + 7280#64) .full 96#64 ∗ ptsToUninit (ab 0 + 7288#64) 24 ∗
      ptsTo secBuf .full secPrev ∗ ptsToUninit (secBuf + 96#64) 96 ∗ m.Block secBuf 192 ∗
      ptsToUninit sretPtr 48 ∗ m.Heap pa sa ∗
      (∀ₛ (pa' sa' : Nat),
        (⌜(dh3 == List.replicate 32 0#8) = true ∧ pa - 210000 ≤ pa' ∧ sa - 32 ≤ sa'⌝ ∗
          ctx ∗ ptsToUninit (ab 0) 7312 ∗ PollReadyUnitResultOwn m.Block sretPtr false ∗ m.Heap pa' sa') -∗
        retPost []) ∗
      (∀ₛ (pa' sa' : Nat),
        (⌜(dh3 == List.replicate 32 0#8) = false ∧ pa - 210000 ≤ pa' ∧ sa - 32 ≤ sa'⌝ ∗
          ctx ∗ ptsToUninit (ab 0) 120 ∗ ptsToU64 (ab 0 + 120#64) .full (ab 0 + 968#64) ∗
          InitiateLocals pl (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr ∗
          SessionRecordRawOwn m.Block (ab 0 + 296#64) .full prev curr ∗
          InitiateParams75c m (ab 0) kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
          InitiateWakerSlots pl (ab 0) ∗
          (match bundle.preKeyPublic with
           | none => ptsToUninit (ab 0 + 1520#64) 5744
           | some _ => ptsToUninit (ab 0 + 1520#64) 944 ∗
               PrivateKeyAt (ab 0 + 2464#64) .full baseKp.privateKey ∗
               ptsToUninit (ab 0 + 2496#64) 4768) ∗
          ptsToU64 (ab 0 + 7264#64) .full 192#64 ∗ ptsToU64 (ab 0 + 7272#64) .full secBuf ∗
          ptsToU64 (ab 0 + 7280#64) .full 128#64 ∗ ptsToUninit (ab 0 + 7288#64) 24 ∗
          ptsTo secBuf .full (secPrev ++ dh3) ∗
          ptsToUninit (secBuf + 128#64) 64 ∗ m.Block secBuf 192 ∗
          ptsToUninit sretPtr 48 ∗ m.Heap pa' sa') -∗
        hsWpBlock pl ctx m pops sops ab retPost tailPost 112
          [.int .w64 sretPtr, .int .w64 (ab 0 + 7312#64), .int .w64 128#64,
           .int .w64 (ab 0 + 840#64), .int .w64 (ab 0 + 904#64), .int .w64 (ab 0 + 1032#64),
           .int .w64 (ab 0 + 128#64)])) ⊢
    hsWpBlock pl ctx m pops sops ab retPost tailPost 96
      [.int .w64 sretPtr, .int .w64 (ab 0 + 7312#64), .int .w64 96#64,
       .int .w64 (ab 0 + 840#64), .int .w64 (ab 0 + 904#64), .int .w64 (ab 0 + 1032#64),
       .int .w64 (ab 0 + 1000#64), .int .w64 (ab 0 + 128#64)] := by
  intro dh3
  ipm enter as [hctx, hu0, h120, hloc, hsr, hparams, hwaker, hu1520_a, hsk2464, hu2496,
    hcap, hptr, hlen96, hu7288, hsecPrev, hsecRem, hsecBlk, hsret, hheap, herr, hok]
  ipm have [hu2496_a, hu5632] consuming [hu2496] by u_split_ab (ab 0) 2496 3136 1632 5632
  ipm have [hu5632_24, hu5656] consuming [hu5632] by u_split_ab (ab 0) 5632 24 1608 5656
  ipm have [[hskOur, hskBase, hpkBik, hpkSpk, hopk], hparamsW] consuming [hparams] by
    params75c_dh_lens m (ab 0) kpkClonePtr ourIk ourIdSk baseKp bundle selfS
  -- b96: call calc_agr(ab0+2464, ab0+1000)
  v5_ipm_do prog_enter
  hs_step_ops
  have hm32p : mallocPhysCost 32 ≤ pa := by
    have : mallocPhysCost 32 ≤ 210000 := by decide
    omega
  have hm32s : mallocSlotsCost 32 ≤ sa := by
    have : mallocSlotsCost 32 ≤ 32 := by decide
    omega
  hs_sret 14, 16, 2, (E.hproto.private_key_calc_agr_ok (ab 0 + 5632#64) (ab 0 + 2464#64) (ab 0 + 1000#64)
      .full .full baseKp.privateKey bundle.signedPreKeyPublic pa sa),
    privateKeyCalculateAgreementSpec, [hu5632_24, hsk2464, hpkSpk, hheap] by
    ipm goal split left []; · ipm goal pure; exact ⟨rfl, rfl, rfl, ab0_bound hab (by omega), hm32p, hm32s⟩
    ipm frame
  ipm intro [hsk2464', hpkSpk', hagr]
  ipm have hparams' consuming [hparamsW, hskOur, hskBase, hpkBik, hpkSpk', hopk] by sepImp_mp _ _
  cases hdh3 : (dh3 == List.replicate 32 0#8) with
  | true =>
    ipm ctx clear [hok]
    ipm have ⟨pure w1, pure w2, pure hw1, hs0, hs1, hs2, hheap2⟩ consuming [hagr] by
      curveAgr_err_open (m.Heap) (m.Block) pa sa (ab 0 + 5632#64) baseKp.privateKey bundle.signedPreKeyPublic hdh3
    ipm have hs1' consuming [hs1] by Entails.of_eq (congrArg (fun p => ptsToU64 p .full w1) (ab_add (ab 0) (a := 5632) (b := 8) (c := 5640) rfl))
    ipm have hs2' consuming [hs2] by Entails.of_eq (congrArg (fun p => ptsToU64 p .full w2) (ab_add (ab 0) (a := 5632) (b := 16) (c := 5648) rfl))
    -- Step b96 tail → b97 → b108 → b119 → b165!
    hs_step_ops
    v5_ipm_do prog_enter; hs_step_ops
    rw [w1_low8_eq_3 hw1]; dsimp only [BitVec.reduceSub, BitVec.reduceSLT, BitVec.reduceEq, BitVec.reduceULE,
      BitVec.saddOverflow, BitVec.ssubOverflow, BitVec.toInt_ofNat, Nat.reducePow, Nat.reduceMod,
      Bool.not_false, Bool.not_true, Bool.xor_false, Bool.and_true, ↓reduceIte]
    simp only [cond_dh_err_eq, ↓reduceIte]
    v5_ipm_do prog_enter; hs_step_ops
    v5_ipm_do prog_enter; hs_step_ops
    v5_ipm_do prog_enter; hs_step_ops
    ipm update hu5632' consuming [hs0, hs1', hs2'] by reclaim_sret24 (ab 0) 1#64 w1 w2
    ipm update hu2464' consuming [hsk2464'] by reclaim_privKey _ _
    ipm have m1 consuming [hu1520_a, hu2464'] by u_merge_ab (ab 0) 1520 944 32 2464
    ipm have m2 consuming [m1, hu2496_a] by u_merge_ab (ab 0) 1520 976 3136 2496
    ipm have m3 consuming [m2, hu5632'] by u_merge_ab (ab 0) 1520 4112 24 5632
    ipm have hu1520_all consuming [m3, hu5656] by u_merge_ab (ab 0) 1520 4136 1608 5656
    ipm update ulen96 consuming [hlen96] by u_reclaim8 _ _
    ipm have hu7280_32 consuming [ulen96, hu7288] by u_merge_ab (ab 0) 7280 8 24 7288
    ipm update hsecPrevU consuming [hsecPrev] by ptsTo_reclaim_len (bs := secPrev) 96 hsecPrevLen
    ipm have hsecU_all consuming [hsecPrevU, hsecRem] by u_merge (p := secBuf) (m := 96) (n := 96) (k := 192) rfl rfl
    ipm goal apply by hs_blk166_dh_err E retPost tailPost sretPtr remotePtr localPtr sessPtr idPtr bundlePtr
      kpkClonePtr secBuf 0#64 ourIk ourIdSk baseKp bundle selfS prev curr pa sa hsret48 hkpkLen hsecNz
    ipm frame
    ipm intro [hctx', hu7312, hres, hheap3]
    ipm have herr' consuming [herr] by sepForall2_elim pa sa
    ipm goal apply hyp herr'
    ipm goal split left []; · ipm goal pure; exact ⟨trivial, by omega, by omega⟩
    ipm frame
  | false =>
    ipm ctx clear [herr]
    ipm have ⟨pure dhPtr, pure hdhP, hs0, hs1, hs2, hdhBs, hdhBlk, hheap2⟩ consuming [hagr] by
      curveAgr_ok_open (m.Heap) (m.Block) pa sa (ab 0 + 5632#64) baseKp.privateKey bundle.signedPreKeyPublic hdh3
    ipm have hs1' consuming [hs1] by Entails.of_eq (congrArg (fun p => ptsToU64 p .full dhPtr) (ab_add (ab 0) (a := 5632) (b := 8) (c := 5640) rfl))
    ipm have hs2' consuming [hs2] by Entails.of_eq (congrArg (fun p => ptsToU64 p .full 32#64) (ab_add (ab 0) (a := 5632) (b := 16) (c := 5648) rfl))
    ipm have [hs96_32, hs128_64] consuming [hsecRem] by u_split_ab secBuf 96 32 64 128
    -- Step b96 tail → b101 → b102 → b103 up to memcpy
    hs_step_ops
    simp only [cond_dh_ok_eq, ↓reduceIte]
    v5_ipm_do prog_enter; hs_step_ops
    v5_ipm_do prog_enter; hs_step_ops
    v5_ipm_do prog_enter; hs_step_ops
    have hsec96 : (secBuf + 96#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
    hs_exec 6, 10, 3, 1, (E.memcpyOk .full dh3), memcpyUninitSpec, [hs96_32, hdhBs] by
      ipm goal split left []
      · ipm goal pure; exact ⟨by simp [dh3], hsec96, hdhP.2⟩
      rw [show (32#64).toNat = 32 from rfl]; ipm frame
    ipm intro _hmc; ipm intro [hs96_dh3, hdhBs', pure _hmcEq]
    hs_step_ops
    ipm have hlen128 consuming [H] by Entails.of_eq (enc64_to_u64 _ _)
    ipm update hu5632' consuming [hs0, hs1', hs2'] by reclaim_sret24 (ab 0) 0#64 dhPtr 32#64
    ipm have m1 consuming [hu2496_a, hu5632'] by u_merge_ab (ab 0) 2496 3136 24 5632
    ipm have hu2496_all consuming [m1, hu5656] by u_merge_ab (ab 0) 2496 3160 1608 5656
    ipm update hdhU consuming [hdhBs'] by ptsTo_reclaim_len (bs := dh3) 32 (by simp [dh3])
    -- If bundle.preKeyPublic = none, reclaim hsk2464' right before dealloc (where Op.call absorbs |==>!)
    ipm update hskSlot consuming [hu1520_a, hsk2464', hu2496_all] by
      (show (ptsToUninit (ab 0 + 1520#64) 944 ∗ PrivateKeyAt (ab 0 + 2464#64) .full baseKp.privateKey ∗
             ptsToUninit (ab 0 + 2496#64) 4768) ⊢
            |==> (match bundle.preKeyPublic with
              | none => ptsToUninit (ab 0 + 1520#64) 5744
              | some _ => ptsToUninit (ab 0 + 1520#64) 944 ∗
                  PrivateKeyAt (ab 0 + 2464#64) .full baseKp.privateKey ∗
                  ptsToUninit (ab 0 + 2496#64) 4768) by
        cases bundle.preKeyPublic with
        | none =>
          ipm enter as [a0, a1, a2]
          ipm update u1 consuming [a1] by reclaim_privKey _ _
          ipm have u01 consuming [a0, u1] by u_merge_ab (ab 0) 1520 944 32 2464
          ipm have u02 consuming [u01, a2] by u_merge_ab (ab 0) 1520 976 4768 2496
          ipm update intro; ipm frame
        | some _ =>
          ipm enter as [a0, a1, a2]; ipm update intro; ipm frame)
    hs_exec 1, 4, 3, 0, (E.deallocOk dhPtr 32 (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32)),
      freeBlockNoRefundSpec, [hdhU, hdhBlk, hheap2] by
      ipm goal split left []; · ipm goal pure; exact ⟨rfl, hdhP.1⟩
      ipm frame
    ipm intro hheap3
    v5_ipm_do (dsimp only [wpOps]; prog_term)
    ipm have hsec128 consuming [hsecPrev, hs96_dh3] by
      ptsTo_append_32 secBuf secPrev dh3 96 hsecPrevLen (by simp [dh3]) (by omega)
    have hpa'_ge : pa - 210000 ≤ pa - mallocPhysCost 32 := by
      have : mallocPhysCost 32 ≤ 210000 := by decide
      omega
    have hsa'_ge : sa - 32 ≤ sa - mallocSlotsCost 32 := by
      have : mallocSlotsCost 32 ≤ 32 := by decide
      omega
    ipm have hok' consuming [hok] by sepForall2_elim (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32)
    ipm goal apply hyp hok'
    ipm goal split left []; · ipm goal pure; exact ⟨trivial, hpa'_ge, hsa'_ge⟩
    ipm goal split left [hctx]; · ipm frame
    ipm frame

/-- `b112..b127 → b128`: branches on `bundle.preKeyPublic`; if `some opk`, runs DH4
(`baseKp.privateKey × opk`) and either returns error or lands at `b128`. -/
private theorem hs_blk112_dh4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortP : SepProp}
    (E : HsEnv ctx m F K pops sops abortP)
    {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : HsHab sp0 ab)
    (retPost tailPost : List Val → SepProp)
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr secBuf : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair)
    (bundle : PreKeyBundleData) (selfS : Bool)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (secPrev : List (BitVec 8))
    {pa sa : Nat}
    (hsecPrevLen : secPrev.length = 128)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hkpkLen : bundle.kyberPreKeyPublicRaw.length = 1568)
    (hsecNz : secBuf ≠ 0#64) (hsecBnd : secBuf.toNat + 192 ≤ 2 ^ 64)
    (hpa : 210000 ≤ pa) (hsa : 32 ≤ sa)
    [∀ rv, AtomSep.IPM.ElimBupd (retPost rv)] :
    let dh4Res : Option (Option (List (BitVec 8))) :=
      match bundle.preKeyPublic with
      | none => some none
      | some opk =>
        let dh4 := (x25519Ref baseKp.privateKey.bytes opk.bytes).toList
        if dh4 == List.replicate 32 0#8 then none else some (some dh4)
    (ctx ∗
      ptsToUninit (ab 0) 120 ∗
      ptsToU64 (ab 0 + 120#64) .full (ab 0 + 968#64) ∗
      InitiateLocals pl (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr ∗
      SessionRecordRawOwn m.Block (ab 0 + 296#64) .full prev curr ∗
      InitiateParams75c m (ab 0) kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
      InitiateWakerSlots pl (ab 0) ∗
      (match bundle.preKeyPublic with
       | none => ptsToUninit (ab 0 + 1520#64) 5744
       | some _ => ptsToUninit (ab 0 + 1520#64) 944 ∗
           PrivateKeyAt (ab 0 + 2464#64) .full baseKp.privateKey ∗
           ptsToUninit (ab 0 + 2496#64) 4768) ∗
      ptsToU64 (ab 0 + 7264#64) .full 192#64 ∗ ptsToU64 (ab 0 + 7272#64) .full secBuf ∗
      ptsToU64 (ab 0 + 7280#64) .full 128#64 ∗ ptsToUninit (ab 0 + 7288#64) 24 ∗
      ptsTo secBuf .full secPrev ∗ ptsToUninit (secBuf + 128#64) 64 ∗ m.Block secBuf 192 ∗
      ptsToUninit sretPtr 48 ∗ m.Heap pa sa ∗
      (∀ₛ (pa' sa' : Nat),
        (⌜dh4Res = none ∧ pa - 210000 ≤ pa' ∧ sa - 32 ≤ sa'⌝ ∗
          ctx ∗ ptsToUninit (ab 0) 7312 ∗ PollReadyUnitResultOwn m.Block sretPtr false ∗ m.Heap pa' sa') -∗
        retPost []) ∗
      (∀ₛ (dh4Opt : Option (List (BitVec 8))) (pa' sa' : Nat),
        let secAll := secPrev ++ (match dh4Opt with | none => [] | some d => d)
        (⌜dh4Res = some dh4Opt ∧ pa - 210000 ≤ pa' ∧ sa - 32 ≤ sa'⌝ ∗
          ctx ∗ ptsToUninit (ab 0) 120 ∗ ptsToU64 (ab 0 + 120#64) .full (ab 0 + 968#64) ∗
          InitiateLocals pl (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr ∗
          SessionRecordRawOwn m.Block (ab 0 + 296#64) .full prev curr ∗
          InitiateParams75c m (ab 0) kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
          InitiateWakerSlots pl (ab 0) ∗
          ptsToUninit (ab 0 + 1520#64) 5744 ∗
          ptsToU64 (ab 0 + 7264#64) .full 192#64 ∗ ptsToU64 (ab 0 + 7272#64) .full secBuf ∗
          ptsToU64 (ab 0 + 7280#64) .full (BitVec.ofNat 64 secAll.length) ∗
          ptsToUninit (ab 0 + 7288#64) 24 ∗
          ptsTo secBuf .full secAll ∗
          ptsToUninit (secBuf + BitVec.ofNat 64 secAll.length) (192 - secAll.length) ∗
          m.Block secBuf 192 ∗
          ptsToUninit sretPtr 48 ∗ m.Heap pa' sa') -∗
        hsWpBlock pl ctx m pops sops ab retPost tailPost 128
          [.int .w64 sretPtr, .int .w64 (ab 0 + 7312#64), .int .w64 (ab 0 + 840#64),
           .int .w64 (ab 0 + 904#64), .int .w64 (ab 0 + 1032#64), .int .w64 (ab 0 + 128#64)])) ⊢
    hsWpBlock pl ctx m pops sops ab retPost tailPost 112
      [.int .w64 sretPtr, .int .w64 (ab 0 + 7312#64), .int .w64 128#64,
       .int .w64 (ab 0 + 840#64), .int .w64 (ab 0 + 904#64), .int .w64 (ab 0 + 1032#64),
       .int .w64 (ab 0 + 128#64)] := by
  intro dh4Res
  ipm enter as [hctx, hu0, h120, hloc, hsr, hparams, hwaker, hskSlot,
    hcap, hptr, hlen128, hu7288, hsecPrev, hsecRem, hsecBlk, hsret, hheap, herr, hok]
  ipm have [[hskOur, hskBase, hpkBik, hpkSpk, hopk], hparamsW] consuming [hparams] by
    params75c_dh_lens m (ab 0) kpkClonePtr ourIk ourIdSk baseKp bundle selfS
  cases hopkV : bundle.preKeyPublic with
  | none =>
    ipm ctx clear [herr]
    ipm have [pure hopkB, hopkTag, hopkTail] consuming [hopk] by optPubKey_open_none (ab 0 + 1080#64)
    -- b112: loads 0#8 at 1080 → jumps directly to b128!
    v5_ipm_do prog_enter
    hs_step_ops
    -- Restore OptPublicKeyUninitAt and InitiateParams75c
    ipm have hopk_rest consuming [hopkTag, hopkTail] by
      (show (ptsToU8 (ab 0 + 1080#64) .full 0#8 ∗ ptsToUninit ((ab 0 + 1080#64) + 1#64) 32) ⊢
            OptPublicKeyUninitAt (ab 0 + 1080#64) none by
        dsimp only [OptPublicKeyUninitAt]; rw [pure_eq_emp hopkB, emp_sepConj]; exact Entails.rfl)
    ipm have hparams' consuming [hparamsW, hskOur, hskBase, hpkBik, hpkSpk, hopk_rest] by sepImp_mp _ _
    ipm have hok1 consuming [hok] by sepForall1_elim (none : Option (List (BitVec 8)))
    ipm have hok' consuming [hok1] by sepForall2_elim pa sa
    dsimp only at *
    have hlen_eq : (secPrev ++ []).length = 128 := by simp [hsecPrevLen]
    ipm goal apply hyp hok'
    ipm goal split left []; · ipm goal pure; exact ⟨by simp [dh4Res, hopkV], by omega, by omega⟩
    ipm goal split left [hctx]; · ipm frame
    rw [List.append_nil, hsecPrevLen]
    ipm frame
  | some opk =>
    let dh4 := (x25519Ref baseKp.privateKey.bytes opk.bytes).toList
    ipm have [pure hopkB, hopkTag, hopkPub] consuming [hopk] by optPubKey_open_some (ab 0 + 1080#64) opk
    ipm have [hu1520_a, hsk2464, hu2496] from hyp hskSlot
    ipm have [hu2496_a, hu5632] consuming [hu2496] by u_split_ab (ab 0) 2496 3136 1632 5632
    ipm have [hu5632_24, hu5656] consuming [hu5632] by u_split_ab (ab 0) 5632 24 1608 5656
    -- b112 loads 1#8 at 1080 → b113 → call calc_agr(ab0+2464, ab0+1081)
    v5_ipm_do prog_enter
    hs_step_ops
    v5_ipm_do prog_enter
    hs_step_ops
    ipm have hopkPub' consuming [hopkPub] by
      Entails.of_eq (congrArg (fun p => PublicKeyAt p .full opk) (ab_add (ab 0) (a := 1080) (b := 1) (c := 1081) rfl))
    have hm32p : mallocPhysCost 32 ≤ pa := by
      have : mallocPhysCost 32 ≤ 210000 := by decide
      omega
    have hm32s : mallocSlotsCost 32 ≤ sa := by
      have : mallocSlotsCost 32 ≤ 32 := by decide
      omega
    hs_sret 14, 16, 2, (E.hproto.private_key_calc_agr_ok (ab 0 + 5632#64) (ab 0 + 2464#64) (ab 0 + 1081#64)
        .full .full baseKp.privateKey opk pa sa),
      privateKeyCalculateAgreementSpec, [hu5632_24, hsk2464, hopkPub', hheap] by
      ipm goal split left []; · ipm goal pure; exact ⟨rfl, rfl, rfl, ab0_bound hab (by omega), hm32p, hm32s⟩
      ipm frame
    ipm intro [hsk2464', hopkPub'', hagr]
    -- Restore OptPublicKeyUninitAt and InitiateParams75c
    ipm have hopk_rest consuming [hopkTag, hopkPub''] by
      (show (ptsToU8 (ab 0 + 1080#64) .full 1#8 ∗ PublicKeyAt (ab 0 + 1081#64) .full opk) ⊢
            OptPublicKeyUninitAt (ab 0 + 1080#64) (some opk) by
        dsimp only [OptPublicKeyUninitAt]
        rw [pure_eq_emp hopkB, emp_sepConj, ab_add (ab 0) (a := 1080) (b := 1) (c := 1081) rfl]; exact Entails.rfl)
    ipm have hparams' consuming [hparamsW, hskOur, hskBase, hpkBik, hpkSpk, hopk_rest] by sepImp_mp _ _
    cases hdh4 : (dh4 == List.replicate 32 0#8) with
    | true =>
      ipm ctx clear [hok]
      ipm have ⟨pure w1, pure w2, pure hw1, hs0, hs1, hs2, hheap2⟩ consuming [hagr] by
        curveAgr_err_open (m.Heap) (m.Block) pa sa (ab 0 + 5632#64) baseKp.privateKey opk hdh4
      ipm have [hs0_lo, hs0_hi] consuming [hs0] by
        Entails.of_eq (show ptsToU64 (ab 0 + 5632#64) .full 1#64 =
            (ptsToU32 (ab 0 + 5632#64) .full 1#32 ∗ ptsToU32 (ab 0 + 5636#64) .full 0#32) by
          rw [show (1#64 : BitVec 64) = BitVec.zeroExtend 64 (1#32) from rfl, u64_to_u32_pair,
              ab_add (ab 0) (a := 5632) (b := 4) (c := 5636) rfl])
      ipm have hs1' consuming [hs1] by Entails.of_eq (congrArg (fun p => ptsToU64 p .full w1) (ab_add (ab 0) (a := 5632) (b := 8) (c := 5640) rfl))
      ipm have hs2' consuming [hs2] by Entails.of_eq (congrArg (fun p => ptsToU64 p .full w2) (ab_add (ab 0) (a := 5632) (b := 16) (c := 5648) rfl))
      -- Step b113 tail → b114 → b124 → b163 → b164!
      hs_step_ops
      v5_ipm_do prog_enter; hs_step_ops
      rw [w1_low8_eq_3 hw1]; dsimp only [BitVec.reduceSub, BitVec.reduceSLT, BitVec.reduceEq, BitVec.reduceULE,
        BitVec.saddOverflow, BitVec.ssubOverflow, BitVec.toInt_ofNat, Nat.reducePow, Nat.reduceMod,
        Bool.not_false, Bool.not_true, Bool.xor_false, Bool.and_true, ↓reduceIte]
      simp only [cond_dh_err_eq, ↓reduceIte]
      v5_ipm_do prog_enter; hs_step_ops
      v5_ipm_do prog_enter; hs_step_ops
      v5_ipm_do prog_enter; hs_step_ops
      v5_ipm_do prog_enter; hs_step_ops
      ipm update u5632_lo consuming [hs0_lo] by u_reclaim4 _ _
      ipm update u5632_hi consuming [hs0_hi] by u_reclaim4 _ _
      ipm update u5640 consuming [hs1'] by u_reclaim8 _ _
      ipm update u5648 consuming [hs2'] by u_reclaim8 _ _
      ipm have u5632_8 consuming [u5632_lo, u5632_hi] by u_merge_ab (ab 0) 5632 4 4 5636
      ipm have u5632_16 consuming [u5632_8, u5640] by u_merge_ab (ab 0) 5632 8 8 5640
      ipm have hu5632' consuming [u5632_16, u5648] by u_merge_ab (ab 0) 5632 16 8 5648
      ipm update hu2464' consuming [hsk2464'] by reclaim_privKey _ _
      ipm have m1 consuming [hu1520_a, hu2464'] by u_merge_ab (ab 0) 1520 944 32 2464
      ipm have m2 consuming [m1, hu2496_a] by u_merge_ab (ab 0) 1520 976 3136 2496
      ipm have m3 consuming [m2, hu5632'] by u_merge_ab (ab 0) 1520 4112 24 5632
      ipm have hu1520_all consuming [m3, hu5656] by u_merge_ab (ab 0) 1520 4136 1608 5656
      ipm update ulen128 consuming [hlen128] by u_reclaim8 _ _
      ipm have hu7280_32 consuming [ulen128, hu7288] by u_merge_ab (ab 0) 7280 8 24 7288
      ipm update hsecPrevU consuming [hsecPrev] by ptsTo_reclaim_len (bs := secPrev) 128 hsecPrevLen
      ipm have hsecU_all consuming [hsecPrevU, hsecRem] by u_merge (p := secBuf) (m := 128) (n := 64) (k := 192) rfl rfl
      ipm goal apply by hs_blk166_dh_err E retPost tailPost sretPtr remotePtr localPtr sessPtr idPtr bundlePtr
        kpkClonePtr secBuf 0#64 ourIk ourIdSk baseKp bundle selfS prev curr pa sa hsret48 hkpkLen hsecNz
      ipm frame
      ipm intro [hctx', hu7312, hres, hheap3]
      ipm have herr' consuming [herr] by sepForall2_elim pa sa
      ipm goal apply hyp herr'
      ipm goal split left []; · ipm goal pure; exact ⟨by dsimp only [dh4Res]; rw [hopkV]; simp only [dh4, hdh4, ↓reduceIte], by omega, by omega⟩
      ipm frame
    | false =>
      ipm ctx clear [herr]
      ipm have ⟨pure dhPtr, pure hdhP, hs0, hs1, hs2, hdhBs, hdhBlk, hheap2⟩ consuming [hagr] by
        curveAgr_ok_open (m.Heap) (m.Block) pa sa (ab 0 + 5632#64) baseKp.privateKey opk hdh4
      ipm have [hs0_lo, hs0_hi] consuming [hs0] by
        Entails.of_eq (show ptsToU64 (ab 0 + 5632#64) .full 0#64 =
            (ptsToU32 (ab 0 + 5632#64) .full 0#32 ∗ ptsToU32 (ab 0 + 5636#64) .full 0#32) by
          rw [show (0#64 : BitVec 64) = BitVec.zeroExtend 64 (0#32) from rfl, u64_to_u32_pair,
              ab_add (ab 0) (a := 5632) (b := 4) (c := 5636) rfl])
      ipm have hs1' consuming [hs1] by Entails.of_eq (congrArg (fun p => ptsToU64 p .full dhPtr) (ab_add (ab 0) (a := 5632) (b := 8) (c := 5640) rfl))
      ipm have hs2' consuming [hs2] by Entails.of_eq (congrArg (fun p => ptsToU64 p .full 32#64) (ab_add (ab 0) (a := 5632) (b := 16) (c := 5648) rfl))
      ipm have [hs128_32, hs160_32] consuming [hsecRem] by u_split_ab secBuf 128 32 32 160
      -- Step b113 tail → b121 → b122 → b123 up to memcpy
      hs_step_ops
      v5_ipm_do prog_enter; hs_step_ops
      v5_ipm_do prog_enter; hs_step_ops
      v5_ipm_do prog_enter; hs_step_ops
      have hsec128 : (secBuf + 128#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
      hs_exec 6, 10, 3, 1, (E.memcpyOk .full dh4), memcpyUninitSpec, [hs128_32, hdhBs] by
        ipm goal split left []
        · ipm goal pure; exact ⟨by simp [dh4], hsec128, hdhP.2⟩
        rw [show (32#64).toNat = 32 from rfl]; ipm frame
      ipm intro _hmc; ipm intro [hs128_dh4, hdhBs', pure _hmcEq]
      hs_step_ops
      ipm have hlen160 consuming [H] by Entails.of_eq (enc64_to_u64 _ _)
      -- Reclaim sret24, hsk2464', dhPtr before dealloc(dhPtr, 32, 1)!
      ipm update u5632_lo consuming [hs0_lo] by u_reclaim4 _ _
      ipm update u5632_hi consuming [hs0_hi] by u_reclaim4 _ _
      ipm update u5640 consuming [hs1'] by u_reclaim8 _ _
      ipm update u5648 consuming [hs2'] by u_reclaim8 _ _
      ipm have u5632_8 consuming [u5632_lo, u5632_hi] by u_merge_ab (ab 0) 5632 4 4 5636
      ipm have u5632_16 consuming [u5632_8, u5640] by u_merge_ab (ab 0) 5632 8 8 5640
      ipm have hu5632' consuming [u5632_16, u5648] by u_merge_ab (ab 0) 5632 16 8 5648
      ipm update hu2464' consuming [hsk2464'] by reclaim_privKey _ _
      ipm have m1 consuming [hu1520_a, hu2464'] by u_merge_ab (ab 0) 1520 944 32 2464
      ipm have m2 consuming [m1, hu2496_a] by u_merge_ab (ab 0) 1520 976 3136 2496
      ipm have m3 consuming [m2, hu5632'] by u_merge_ab (ab 0) 1520 4112 24 5632
      ipm have hu1520_all consuming [m3, hu5656] by u_merge_ab (ab 0) 1520 4136 1608 5656
      ipm update hdhU consuming [hdhBs'] by ptsTo_reclaim_len (bs := dh4) 32 (by simp [dh4])
      hs_exec 1, 4, 3, 0, (E.deallocOk dhPtr 32 (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32)),
        freeBlockNoRefundSpec, [hdhU, hdhBlk, hheap2] by
        ipm goal split left []; · ipm goal pure; exact ⟨rfl, hdhP.1⟩
        ipm frame
      ipm intro hheap3
      v5_ipm_do (dsimp only [wpOps]; prog_term)
      v5_ipm_do prog_enter
      hs_step_ops
      ipm have hsec160 consuming [hsecPrev, hs128_dh4] by
        ptsTo_append_32 secBuf secPrev dh4 128 hsecPrevLen (by simp [dh4]) (by omega)
      have hpa'_ge : pa - 210000 ≤ pa - mallocPhysCost 32 := by
        have : mallocPhysCost 32 ≤ 210000 := by decide
        omega
      have hsa'_ge : sa - 32 ≤ sa - mallocSlotsCost 32 := by
        have : mallocSlotsCost 32 ≤ 32 := by decide
        omega
      ipm have hok1 consuming [hok] by sepForall1_elim (some dh4)
      ipm have hok' consuming [hok1] by sepForall2_elim (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32)
      dsimp only at *
      have hlen160_eq : (secPrev ++ dh4).length = 160 := by simp [hsecPrevLen, dh4]
      ipm goal apply hyp hok'
      ipm goal split left []; · ipm goal pure; exact ⟨by dsimp only [dh4Res]; rw [hopkV]; simp only [dh4, hdh4, Bool.false_eq_true, ↓reduceIte], hpa'_ge, hsa'_ge⟩
      ipm goal split left [hctx]; · ipm frame
      rw [hlen160_eq]
      ipm frame

/-! ## 5. Combined Stage 2b2 (`b69..b127 → b128` or error) -/

/-- Combined Stage 2b2 (`b69..b127`): allocates `192`-byte `secBuf`, executes `dh1..dh3` and
optional `dh4`, and arrives at `b128` (or returns `retPost []` on zero-DH error). -/
theorem hs_stage2b2_dh {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortP : SepProp}
    (E : HsEnv ctx m F K pops sops abortP)
    {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : HsHab sp0 ab)
    (retPost tailPost : List Val → SepProp)
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair)
    (bundle : PreKeyBundleData) (selfS : Bool)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    {pa2 sa2 : Nat}
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hkpkLen : bundle.kyberPreKeyPublicRaw.length = 1568)
    (hpa2 : stage2b2Phys ≤ pa2) (hsa2 : stage2b2Slots ≤ sa2)
    [∀ rv, AtomSep.IPM.ElimBupd (retPost rv)] :
    (ctx ∗
      ptsToUninit (ab 0) 120 ∗
      ptsToU64 (ab 0 + 120#64) .full (ab 0 + 968#64) ∗
      InitiateLocals pl (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr ∗
      SessionRecordRawOwn m.Block (ab 0 + 296#64) .full prev curr ∗
      InitiateParams75c m (ab 0) kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
      InitiateWakerSlots pl (ab 0) ∗
      ptsToUninit (ab 0 + 1520#64) 5792 ∗
      ptsToUninit sretPtr 48 ∗ m.Heap pa2 sa2 ∗
      (∀ₛ (pa' sa' : Nat),
        (⌜dhStageEval ourIdSk baseKp bundle = none ∧
          pa2 - stage2b2Phys ≤ pa' ∧ sa2 - stage2b2Slots ≤ sa'⌝ ∗
          ctx ∗ ptsToUninit (ab 0) 7312 ∗ PollReadyUnitResultOwn m.Block sretPtr false ∗ m.Heap pa' sa') -∗
        retPost []) ∗
      (∀ₛ (secBuf : BitVec 64) (dh1 dh2 dh3 : List (BitVec 8)) (dh4Opt : Option (List (BitVec 8))) (pa3 sa3 : Nat),
        let secAll := secBytesOfDh dh1 dh2 dh3 dh4Opt
        (⌜dhStageEval ourIdSk baseKp bundle = some (dh1, dh2, dh3, dh4Opt) ∧
          secBuf ≠ 0#64 ∧ secBuf.toNat + 192 ≤ 2 ^ 64 ∧
          pa2 - stage2b2Phys ≤ pa3 ∧ sa2 - stage2b2Slots ≤ sa3⌝ ∗
          ctx ∗ ptsToUninit (ab 0) 120 ∗ ptsToU64 (ab 0 + 120#64) .full (ab 0 + 968#64) ∗
          InitiateLocals pl (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr ∗
          SessionRecordRawOwn m.Block (ab 0 + 296#64) .full prev curr ∗
          InitiateParams75c m (ab 0) kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
          InitiateWakerSlots pl (ab 0) ∗
          ptsToUninit (ab 0 + 1520#64) 5744 ∗
          ptsToU64 (ab 0 + 7264#64) .full 192#64 ∗ ptsToU64 (ab 0 + 7272#64) .full secBuf ∗
          ptsToU64 (ab 0 + 7280#64) .full (BitVec.ofNat 64 secAll.length) ∗
          ptsToUninit (ab 0 + 7288#64) 24 ∗
          ptsTo secBuf .full secAll ∗
          ptsToUninit (secBuf + BitVec.ofNat 64 secAll.length) (192 - secAll.length) ∗
          m.Block secBuf 192 ∗
          ptsToUninit sretPtr 48 ∗ m.Heap pa3 sa3) -∗
        hsWpBlock pl ctx m pops sops ab retPost tailPost 128
          [.int .w64 sretPtr, .int .w64 (ab 0 + 7312#64), .int .w64 (ab 0 + 840#64),
           .int .w64 (ab 0 + 904#64), .int .w64 (ab 0 + 1032#64), .int .w64 (ab 0 + 128#64)])) ⊢
    hsWpBlock pl ctx m pops sops ab retPost tailPost 69
      [.int .w64 sretPtr, .int .w64 (ab 0 + 7312#64), .int .w64 (ab 0 + 840#64),
       .int .w64 (ab 0 + 904#64), .int .w64 (ab 0 + 1032#64), .int .w64 (ab 0 + 1000#64),
       .int .w64 1568#64, .int .w64 (ab 0 + 128#64)] := by
  ipm enter as [hctx, hu0, h120, hloc, hsr, hparams, hwaker, hu1520, hsret, hheap, herr, hok]
  let dh1 := (x25519Ref ourIdSk.bytes bundle.signedPreKeyPublic.bytes).toList
  let dh2 := (x25519Ref baseKp.privateKey.bytes bundle.identityKey.publicKey.bytes).toList
  let dh3 := (x25519Ref baseKp.privateKey.bytes bundle.signedPreKeyPublic.bytes).toList
  have hpa2_1 : 420000 ≤ pa2 := by dsimp only [stage2b2Phys] at hpa2; omega
  have hsa2_1 : 64 ≤ sa2 := by dsimp only [stage2b2Slots] at hsa2; omega
  cases h1 : (dh1 == List.replicate 32 0#8) with
  | true =>
    ipm ctx clear [hok]
    ipm goal apply by hs_blk69_dh1 E hab retPost tailPost sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr
      ourIk ourIdSk baseKp bundle selfS prev curr hsret48 hkpkLen hpa2_1 hsa2_1
    ipm goal split left [hctx]; · ipm frame
    ipm frame
    ipm goal split left [herr]
    · ipm intro pa'; ipm intro sa'
      ipm intro [pure hP, hctx', hu7312, hres, hheap']
      ipm have herr' consuming [herr] by sepForall2_elim pa' sa'
      ipm goal apply hyp herr'
      ipm goal split left []
      · ipm goal pure
        exact ⟨by dsimp only [dhStageEval]; rw [show ((x25519Ref ourIdSk.bytes bundle.signedPreKeyPublic.bytes).toList == List.replicate 32 0#8) = true from h1]; rfl,
          by dsimp only [stage2b2Phys] at *; omega, by dsimp only [stage2b2Slots] at *; omega⟩
      ipm frame
    · ipm intro _secBuf; ipm intro _pa'; ipm intro _sa'
      ipm intro [pure hP, _]
      exfalso; rw [h1] at hP; cases hP.1
  | false =>
    ipm goal apply by hs_blk69_dh1 E hab retPost tailPost sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr
      ourIk ourIdSk baseKp bundle selfS prev curr hsret48 hkpkLen hpa2_1 hsa2_1
    ipm goal split left [hctx]; · ipm frame
    ipm frame
    ipm goal split left []
    · ipm intro _pa'; ipm intro _sa'; ipm intro [pure hP, _]
      exfalso; rw [h1] at hP; cases hP.1
    ipm intro secBuf; ipm intro paA; ipm intro saA
    ipm intro [pure hPA, hctxA, hu0A, h120A, hlocA, hsrA, hparamsA, hwakerA, hu1520A,
      hcapA, hptrA, hlen64A, hu7288A, hsec64A, hsecRemA, hsecBlkA, hsretA, hheapA]
    have hpaA_2 : 210000 ≤ paA := by dsimp only [stage2b2Phys] at hpa2; omega
    have hsaA_2 : 32 ≤ saA := by dsimp only [stage2b2Slots] at hsa2; omega
    cases h2 : (dh2 == List.replicate 32 0#8) with
    | true =>
      ipm ctx clear [hok]
      ipm goal apply by hs_blk81_dh2 E hab retPost tailPost sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr secBuf
        ourIk ourIdSk baseKp bundle selfS prev curr (List.replicate 32 0xff#8 ++ dh1) (by simp [dh1])
        hsret48 hkpkLen hPA.2.1 hPA.2.2.1 hpaA_2 hsaA_2
      ipm goal split left [hctxA]; · ipm frame
      ipm frame
      ipm goal split left [herr]
      · ipm intro pa'; ipm intro sa'
        ipm intro [pure hP, hctx', hu7312, hres, hheap']
        ipm have herr' consuming [herr] by sepForall2_elim pa' sa'
        ipm goal apply hyp herr'
        ipm goal split left []
        · ipm goal pure
          exact ⟨by dsimp only [dhStageEval]
                    rw [show ((x25519Ref ourIdSk.bytes bundle.signedPreKeyPublic.bytes).toList == List.replicate 32 0#8) = false from h1,
                        show ((x25519Ref baseKp.privateKey.bytes bundle.identityKey.publicKey.bytes).toList == List.replicate 32 0#8) = true from h2]
                    rfl,
            by dsimp only [stage2b2Phys] at *; omega, by dsimp only [stage2b2Slots] at *; omega⟩
        ipm frame
      · ipm intro _pa'; ipm intro _sa'; ipm intro [pure hP, _]
        exfalso; rw [h2] at hP; cases hP.1
    | false =>
      ipm goal apply by hs_blk81_dh2 E hab retPost tailPost sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr secBuf
        ourIk ourIdSk baseKp bundle selfS prev curr (List.replicate 32 0xff#8 ++ dh1) (by simp [dh1])
        hsret48 hkpkLen hPA.2.1 hPA.2.2.1 hpaA_2 hsaA_2
      ipm goal split left [hctxA]; · ipm frame
      ipm frame
      ipm goal split left []
      · ipm intro _pa'; ipm intro _sa'; ipm intro [pure hP, _]
        exfalso; rw [h2] at hP; cases hP.1
      ipm intro paB; ipm intro saB
      ipm intro [pure hPB, hctxB, hu0B, h120B, hlocB, hsrB, hparamsB, hwakerB, hu1520B, hsk2464B, hu2496B,
        hcapB, hptrB, hlen96B, hu7288B, hsec96B, hsecRemB, hsecBlkB, hsretB, hheapB]
      have hpaB_3 : 210000 ≤ paB := by dsimp only [stage2b2Phys] at hpa2; omega
      have hsaB_3 : 32 ≤ saB := by dsimp only [stage2b2Slots] at hsa2; omega
      cases h3 : (dh3 == List.replicate 32 0#8) with
      | true =>
        ipm ctx clear [hok]
        ipm goal apply by hs_blk96_dh3 E hab retPost tailPost sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr secBuf
          ourIk ourIdSk baseKp bundle selfS prev curr (List.replicate 32 0xff#8 ++ dh1 ++ dh2) (by simp [dh1, dh2])
          hsret48 hkpkLen hPA.2.1 hPA.2.2.1 hpaB_3 hsaB_3
        ipm goal split left [hctxB]; · ipm frame
        ipm frame
        ipm goal split left [herr]
        · ipm intro pa'; ipm intro sa'
          ipm intro [pure hP, hctx', hu7312, hres, hheap']
          ipm have herr' consuming [herr] by sepForall2_elim pa' sa'
          ipm goal apply hyp herr'
          ipm goal split left []
          · ipm goal pure
            exact ⟨by dsimp only [dhStageEval]
                      rw [show ((x25519Ref ourIdSk.bytes bundle.signedPreKeyPublic.bytes).toList == List.replicate 32 0#8) = false from h1,
                          show ((x25519Ref baseKp.privateKey.bytes bundle.identityKey.publicKey.bytes).toList == List.replicate 32 0#8) = false from h2,
                          show ((x25519Ref baseKp.privateKey.bytes bundle.signedPreKeyPublic.bytes).toList == List.replicate 32 0#8) = true from h3]
                      rfl,
              by dsimp only [stage2b2Phys] at *; omega, by dsimp only [stage2b2Slots] at *; omega⟩
          ipm frame
        · ipm intro _pa'; ipm intro _sa'; ipm intro [pure hP, _]
          exfalso; rw [h3] at hP; cases hP.1
      | false =>
        ipm goal apply by hs_blk96_dh3 E hab retPost tailPost sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr secBuf
          ourIk ourIdSk baseKp bundle selfS prev curr (List.replicate 32 0xff#8 ++ dh1 ++ dh2) (by simp [dh1, dh2])
          hsret48 hkpkLen hPA.2.1 hPA.2.2.1 hpaB_3 hsaB_3
        ipm goal split left [hctxB]; · ipm frame
        ipm frame
        ipm goal split left []
        · ipm intro _pa'; ipm intro _sa'; ipm intro [pure hP, _]
          exfalso; rw [h3] at hP; cases hP.1
        ipm intro paC; ipm intro saC
        ipm intro [pure hPC, hctxC, hu0C, h120C, hlocC, hsrC, hparamsC, hwakerC, hskSlotC,
          hcapC, hptrC, hlen128C, hu7288C, hsec128C, hsecRemC, hsecBlkC, hsretC, hheapC]
        have hpaC_4 : 210000 ≤ paC := by dsimp only [stage2b2Phys] at hpa2; omega
        have hsaC_4 : 32 ≤ saC := by dsimp only [stage2b2Slots] at hsa2; omega
        cases h4 : (match bundle.preKeyPublic with
          | none => some (none : Option (List (BitVec 8)))
          | some opk =>
            let dh4 := (x25519Ref baseKp.privateKey.bytes opk.bytes).toList
            if dh4 == List.replicate 32 0#8 then none else some (some dh4)) with
        | none =>
          ipm ctx clear [hok]
          ipm goal apply by hs_blk112_dh4 E hab retPost tailPost sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr secBuf
            ourIk ourIdSk baseKp bundle selfS prev curr (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3) (by simp [dh1, dh2, dh3])
            hsret48 hkpkLen hPA.2.1 hPA.2.2.1 hpaC_4 hsaC_4
          ipm goal split left [hctxC]; · ipm frame
          ipm frame
          ipm goal split left [herr]
          · ipm intro pa'; ipm intro sa'
            ipm intro [pure hP, hctx', hu7312, hres, hheap']
            ipm have herr' consuming [herr] by sepForall2_elim pa' sa'
            ipm goal apply hyp herr'
            ipm goal split left []
            · ipm goal pure
              refine ⟨?_, by dsimp only [stage2b2Phys] at *; omega, by dsimp only [stage2b2Slots] at *; omega⟩
              dsimp only [dhStageEval]
              rw [show ((x25519Ref ourIdSk.bytes bundle.signedPreKeyPublic.bytes).toList == List.replicate 32 0#8) = false from h1,
                  show ((x25519Ref baseKp.privateKey.bytes bundle.identityKey.publicKey.bytes).toList == List.replicate 32 0#8) = false from h2,
                  show ((x25519Ref baseKp.privateKey.bytes bundle.signedPreKeyPublic.bytes).toList == List.replicate 32 0#8) = false from h3]
              simp only [Bool.false_eq_true, ↓reduceIte]
              cases hopk : bundle.preKeyPublic with
              | none => simp [hopk] at h4
              | some opk =>
                simp only [hopk] at h4 ⊢
                split at h4
                · rename_i ht; simp only [ht, ↓reduceIte]
                · cases h4
            ipm frame
          · ipm intro _dh4Opt; ipm intro _pa'; ipm intro _sa'; ipm intro [pure hP, _]
            exfalso; rw [h4] at hP; cases hP.1
        | some dh4Opt0 =>
          ipm ctx clear [herr]
          ipm goal apply by hs_blk112_dh4 E hab retPost tailPost sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr secBuf
            ourIk ourIdSk baseKp bundle selfS prev curr (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3) (by simp [dh1, dh2, dh3])
            hsret48 hkpkLen hPA.2.1 hPA.2.2.1 hpaC_4 hsaC_4
          ipm goal split left [hctxC]; · ipm frame
          ipm frame
          ipm goal split left []
          · ipm intro _pa'; ipm intro _sa'; ipm intro [pure hP, _]
            exfalso; rw [h4] at hP; cases hP.1
          ipm intro dh4Opt; ipm intro pa3; ipm intro sa3
          ipm intro [pure hP3, hctx3, hu03, h1203, hloc3, hsr3, hparams3, hwaker3, hu15203,
            hcap3, hptr3, hlen3, hu72883, hsec3, hsecRem3, hsecBlk3, hsret3, hheap3]
          ipm have hok1 consuming [hok] by sepForall1_elim secBuf
          ipm have hok2 consuming [hok1] by sepForall1_elim dh1
          ipm have hok3 consuming [hok2] by sepForall1_elim dh2
          ipm have hok4 consuming [hok3] by sepForall1_elim dh3
          ipm have hok5 consuming [hok4] by sepForall1_elim dh4Opt
          ipm have hok' consuming [hok5] by sepForall2_elim pa3 sa3
          dsimp only [secBytesOfDh] at *
          ipm goal apply hyp hok'
          ipm goal split left []
          · ipm goal pure
            refine ⟨?_, hPA.2.1, hPA.2.2.1, by dsimp only [stage2b2Phys] at *; omega, by dsimp only [stage2b2Slots] at *; omega⟩
            dsimp only [dhStageEval]
            rw [show ((x25519Ref ourIdSk.bytes bundle.signedPreKeyPublic.bytes).toList == List.replicate 32 0#8) = false from h1,
                show ((x25519Ref baseKp.privateKey.bytes bundle.identityKey.publicKey.bytes).toList == List.replicate 32 0#8) = false from h2,
                show ((x25519Ref baseKp.privateKey.bytes bundle.signedPreKeyPublic.bytes).toList == List.replicate 32 0#8) = false from h3]
            simp only [Bool.false_eq_true, ↓reduceIte]
            have h4' := hP3.1
            cases hopk : bundle.preKeyPublic with
            | none => simp [hopk] at h4' ⊢; exact ⟨rfl, rfl, rfl, h4'⟩
            | some opk =>
              simp only [hopk] at h4' ⊢
              split at h4'
              · cases h4'
              · rename_i hf; simp only [hf, Bool.false_eq_true, ↓reduceIte]
                have := Option.some.inj h4'; subst this; rfl
          ipm frame

end LibsignalBinary.Proofs.Cli.HandshakeInitiate2b2
