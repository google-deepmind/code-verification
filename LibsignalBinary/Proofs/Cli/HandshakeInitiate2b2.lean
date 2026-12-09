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
import LibsignalBinary.Proofs.Common.AtomSepHoareBase
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3

/-!
# `libsignal_cli_handshake::initiate` Step 2 (`+0x075c..+0x0b68`) (`Cli.HandshakeInitiate2b2`)

Proves `192`-byte PQXDH `secrets` allocation, `32`-byte `0xff` domain-separator prefix, shared
`+0x153c` DH error cleanup, all four X25519 `PrivateKey::calculate_agreement` calls (`dh1..dh4`),
and assembles `initiate_step_75c_to_b68` for `libsignal_cli_handshake::initiate` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 200000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeInitiate2b2

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved AbiSpec AbiCallOk
  CodeAtomLoaded StackBelow Reaches evalPureInstr? emp regsOwn ptsTo ptsToU8 ptsToU64 ptsToU128
  ptsToUninit emp_sepConj sepConj_emp sepConj_comm sepConj_assoc sepConj_mono sepConj_mono_left
  sepConj_mono_right sepExists sepExists_intro sepExists_elim sepExists_sepConj_left sepImp
  sepImp_intro pure_sepConj_elim_left ptsTo_append ptsToUninit_add)
open AtomSep.ObjLink (LinkPlacement relocSiteAt step_atom_pure_noReloc)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30)
open CryptoGames.RFC7748 (x25519Ref)
open CryptoGames.LibsignalSession (ShaCompress PublicKey PrivateKey KeyPair IdentityKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Common.AtomSepHoareBase (UninitSegments listNatSum ptsToUninit_eq_segments)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (speTagBaseWord RustBoxSliceOwn PublicKeyAt
  PrivateKeyAt KeyPairAt IdentityKeyAt IdentityKeyPairAt ProtoSessionData SessionRecordRawOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (OptPublicKeyAt PreKeyBundleData PollReadyUnitResultOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (CurveAgreementResultOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (privateKeyCalculateAgreementSpec_frameX16
  privateKeyCalculateAgreementSpec_frameX30)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps CliExtStoresSpqr)
open LibsignalBinary.Proofs.Cli.HandshakeBase (handshakeInitiateAtom hrm_memcpy_uninit_ok)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (reaches_strip_alloc_pure)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (SimdCsEq simdCsEq_v8_15 pure_eq_emp)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (freeBlockNoRefundSpec_frameX16
  freeBlockNoRefundSpec_frameX30 dealloc_no_refund_in_hrm_ctx reaches_merge_uninit)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (SavedRegs96 split_ptsTo_word64 split_ptsTo_word128)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (reaches_forget_ptsTo_len reaches_forget_u64)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (readSlice_zero_leBytes128_pair
  word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16 reaches_apply_sub)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate0 (CliHandshakeInitLoadedCtx hsInit_ctx_hrm hsInit_ctx_code InitiateLocals InitiateWakerSlots
  mallocPhysCost_le_of_le_1600 mallocSlotsCost_le_32)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate1 (regs_eq_of_fields simdCsEq_of_cs
  reaches_clean_ctx sepImp_mp_swap)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate2b (InitiateParams75c initiate_err_153c)

attribute [local simp] freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30 rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  privateKeyCalculateAgreementSpec_frameX16 privateKeyCalculateAgreementSpec_frameX30
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16

@[local simp] private theorem readSlice_leBytes64_pair (a b : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := rfl
@[local simp] private theorem word64_leBytes64_pair_0 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = a := by simp
@[local simp] private theorem word64_leBytes64_pair_8 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 8 = b := by simp
@[local simp] private theorem word32_leBytes32_0 (w : BitVec 32) :
    word32OfBytesLE (leBytes32 w) 0 = w := AtomSep.Pure.word32OfBytesLE_leBytes32 w

/-! ## 1. Public Combinators, `dhStageEval`, & Internal Helpers -/

theorem mk_lens {P B R Q : SepProp} (h1 : P ⊢ B ∗ R) (h2 : R ∗ B ⊢ Q) : P ⊢ B ∗ (B -∗ Q) :=
  Entails.trans h1 (sepConj_mono_right B (sepImp_intro h2))

theorem reaches_mono_pre' {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {pre1 pre2 : SepProp}
    {post : BitVec 64 → SepProp} (hr : Reaches onExit pc pre2 post) (h : pre1 ⊢ pre2) :
    Reaches onExit pc pre1 post :=
  Reaches.mono_pre h hr

theorem sub_step {a b c k m n : Nat} (hmn : k + m = n) (h1 : a - k ≤ b) (h2 : b - m ≤ c) : a - n ≤ c := by
  rw [← hmn, ← Nat.sub_sub]; exact Nat.le_trans (Nat.sub_le_sub_right h1 m) h2

theorem le_sub_of_le {a b k m n : Nat} (hmn : m + k = n) (hna : n ≤ a) (h : a - k ≤ b) : m ≤ b :=
  Nat.le_trans (Nat.le_sub_of_add_le (hmn ▸ hna)) h

theorem sub_mono_l {a b k n : Nat} (hkn : k ≤ n) (h : a - k ≤ b) : a - n ≤ b :=
  Nat.le_trans (Nat.sub_le_sub_left hkn a) h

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

private theorem pull_pure_mid {A : SepProp} {P : Prop} {B Q : SepProp} (h : P → A ∗ B ⊢ Q) : A ∗ ⌜P⌝ ∗ B ⊢ Q := by
  rw [← sepConj_assoc, sepConj_comm A, sepConj_assoc]; exact pure_sepConj_elim_left h

private theorem params75c_dh_lens {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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

private theorem w1_and_ff_32 {w1 : BitVec 64} (hw1 : w1.truncate 8 = 3#8) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 w1) &&& 1095216660735#64) = 3#32 := by
  ext i hi; dsimp only [BitVec.truncate, BitVec.zeroExtend] at hw1 ⊢
  simp only [BitVec.getElem_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  by_cases h8 : i < 8
  · have hm : (1095216660735#64).getLsbD i = true ∧ i < 64 := by clear hw1 w1; revert i hi h8; decide
    have hc : (3#32)[i]'hi = (3#8)[i]'h8 := by clear hw1 w1 hm; revert i hi h8; decide
    have hbit := congrArg (fun (x : BitVec 8) => x[i]'h8) hw1
    simp only [BitVec.getElem_setWidth] at hbit
    simp only [hm.1, hm.2, decide_true, Bool.true_and, Bool.and_true, hc, hbit]
  · have hm : (1095216660735#64).getLsbD i = false ∧ (3#32)[i]'hi = false := by clear hw1 w1; revert i hi h8; decide
    simp only [hm.1, hm.2, Bool.and_false]

private theorem curveAgr_err_open (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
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
      List.eq_nil_of_length_eq_zero (by simp [hl15] : (((3#8 :: pad15).drop 8).drop 8).length = 0), AtomSep.ptsTo_nil, sepConj_emp]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hw1 : (word64OfBytesLE (3#8 :: pad15) 0).truncate 8 = 3#8 := by
    have hle := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := 3#8 :: pad15) (off := 0) (by omega)
    rw [List.drop_zero] at hle; have hhead := congrArg List.head? hle; unfold leBytes64 at hhead
    simp only [List.take_succ_cons, List.head?_cons, Option.some.injEq] at hhead
    simpa using BitVec.eq_of_toNat_eq (by simpa using congrArg BitVec.toNat hhead)
  rw [hsp]; refine Entails.trans ?_ (sepExists_intro _ (word64OfBytesLE (3#8 :: pad15) 0))
  refine Entails.trans ?_ (sepExists_intro _ (word64OfBytesLE ((3#8 :: pad15).drop 8) 0)); rw [pure_eq_emp hw1, emp_sepConj]; sep_perm

private theorem curveAgr_ok_open (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (pa sa : Nat) (sret : BitVec 64) (sk : PrivateKey) (pk : PublicKey)
    (hok : ((x25519Ref sk.bytes pk.bytes).toList == List.replicate 32 0#8) = false) :
    CurveAgreementResultOwn heap block pa sa sret sk pk ⊢ ∃ₛ dhPtr : BitVec 64, ⌜dhPtr ≠ 0#64 ∧ dhPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
      ptsToU64 sret .full 0#64 ∗ ptsToU64 (sret + 8#64) .full dhPtr ∗ ptsToU64 (sret + 16#64) .full 32#64 ∗
      ptsTo dhPtr .full (x25519Ref sk.bytes pk.bytes).toList ∗ block dhPtr 32 ∗ heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) := by
  dsimp only [CurveAgreementResultOwn]; rw [hok]; simp only [Bool.false_eq_true, ↓reduceIte]
  refine pure_sepConj_elim_left fun _ => ?_; unfold RustBoxSliceOwn
  rw [← sepConj_assoc, sepConj_comm (ptsToU64 sret .full 0#64), sepConj_assoc, sepExists_sepConj_left]
  refine sepExists_elim fun dhPtr => ?_; rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨_, _, hne, hbnd⟩ => ?_
  have hl32 : (x25519Ref sk.bytes pk.bytes).toList.length = 32 := (x25519Ref sk.bytes pk.bytes).2
  simp only [hl32, show (32 = 0) = False by decide, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd] at hbnd ⊢
  refine Entails.trans ?_ (sepExists_intro _ dhPtr); rw [pure_eq_emp ⟨hne, hbnd⟩, emp_sepConj]; sep_perm

private theorem step_and_x9_xzr {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (off : Nat) (hcode : ctx ⊢ CodeAtomLoaded handshakeInitiateAtom pl)
    (ha : off % 4 = 0) (hb : off + 4 ≤ handshakeInitiateAtom.bytes.length)
    (hc : AtomSep.ObjLink.relocSiteAt handshakeInitiateAtom.relocs off = none)
    (hdec : Arm64.decode (word32OfBytesLE handshakeInitiateAtom.bytes off) = some (.logicalImm .W64 .AND .x9 .xzr 255#64))
    (hcont : Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + BitVec.ofNat 64 (off + 4))
      (ctx ∗ regsOwn { rb with x9 := 0#64 } ∗ R) post) :
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + BitVec.ofNat 64 off) (ctx ∗ regsOwn rb ∗ R) post := by
  refine step_atom_pure_noReloc (off := off) hcode ha hb hc (by decide) hdec rfl ?_
  change Reaches onExit ((pl.atomAddr handshakeInitiateAtom.id + BitVec.ofNat 64 off) + 4#64)
    (ctx ∗ regsOwn { rb with x9 := (0#64 : BitVec 64) &&& 255#64 } ∗ R) post
  rw [show (0#64 : BitVec 64) &&& 255#64 = 0#64 by decide,
    show (pl.atomAddr handshakeInitiateAtom.id + BitVec.ofNat 64 off) + 4#64 =
      pl.atomAddr handshakeInitiateAtom.id + BitVec.ofNat 64 (off + 4) by bv_omega]
  exact hcont

private theorem reaches_forget_1600 {onExit : ProcessOutcome → Prop} {pc p : BitVec 64} {w0 w1 w2 : BitVec 64}
    {P F : SepProp} {post : BitVec 64 → SepProp}
    (h : P ⊢ ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2 ∗ F)
    (hcont : Reaches onExit pc (ptsToUninit p 24 ∗ F) post) :
    Reaches onExit pc P post := by
  refine reaches_forget_u64 p w0 (Entails.trans h (by sep_perm)) ?_
  refine reaches_forget_u64 (p + 8#64) w1 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (p + 16#64) w2 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit p 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit p 16 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by simp only [Nat.reduceAdd]; sep_perm) hcont

private theorem reaches_forget_privKey {onExit : ProcessOutcome → Prop} {pc p : BitVec 64} {sk : PrivateKey}
    {P F : SepProp} {post : BitVec 64 → SepProp}
    (h : P ⊢ PrivateKeyAt p .full sk ∗ F) (hcont : Reaches onExit pc (ptsToUninit p 32 ∗ F) post) :
    Reaches onExit pc P post := by
  refine reaches_apply_sub (show PrivateKeyAt p .full sk ⊢ ⌜p.toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo p .full sk.bytes.toList from Entails.rfl) h ?_
  sym_open_inv as ⟨_⟩
  exact reaches_forget_ptsTo_len p 32 (bs := sk.bytes.toList) (List.Vector.toList_length _) (by sep_frame) hcont

private theorem ptsTo_u64_split44 (p w : BitVec 64) (v : BitVec 32)
    (hle : leBytes64 w = leBytes32 v ++ leBytes32 0#32) :
    ptsToU64 p .full w = (ptsTo p .full (leBytes32 v) ∗ ptsTo (p + 4#64) .full (leBytes32 0#32)) := by
  dsimp only [ptsToU64]
  have hs := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes32 v) (bs2 := leBytes32 0#32) (by simp)
  rw [hle, hs, show BitVec.ofNat 64 (leBytes32 v).length = 4#64 from rfl]

private theorem ptsTo_append_len (p : BitVec 64) (bs1 bs2 : List (BitVec 8)) (n : Nat)
    (h1 : bs1.length = n) (hsum : n + bs2.length ≤ 2 ^ 64) :
    (ptsTo p .full bs1 ∗ ptsTo (p + BitVec.ofNat 64 n) .full bs2) = ptsTo p .full (bs1 ++ bs2) := by
  have j := (ptsTo_append (addr := p) (dq := .full) (bs1 := bs1) (bs2 := bs2) (by omega)).symm
  rw [h1] at j; exact j

private theorem ptsTo_32_u128_pair (p : BitVec 64) (bs : List (BitVec 8)) (hl : bs.length = 32) :
    ptsTo p .full bs = (ptsToU128 p .full (word128OfBytesLE bs 0) ∗ ptsToU128 (p + 16#64) .full (word128OfBytesLE (bs.drop 16) 0)) := by
  rw [split_ptsTo_word128 p (n := 16) hl, split_ptsTo_word128 (p + 16#64) (n := 0) (by simp [hl]),
    List.eq_nil_of_length_eq_zero (by simp [hl] : ((bs.drop 16).drop 16).length = 0), AtomSep.ptsTo_nil, sepConj_emp]

/-! ## 2. Shared `+0x153c` Cleanup & DH1–DH4 Step Lemmas -/

section DhInternals

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
  {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
  {abortP abortPre : SepProp}

set_option maxHeartbeats 400000 in
private theorem dh_finish_err_153c {Frame Out : SepProp} {rb0 rb : MachineRegs} {rem pa sa : Nat}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr secBuf : BitVec 64)
    (w1608 w1610 w1c70 : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair)
    (bundle : PreKeyBundleData) (selfS : Bool)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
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
  refine reaches_forget_1600 (p := spF + 0x1600#64) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x1c60#64) 16 (bs := leBytes64 192#64 ++ leBytes64 secBuf) rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x1c70#64) _ (by sep_frame; exact Entails.rfl) ?_
  have h5f0 := ptsToUninit_eq_segments (base := spF + 0x5f0#64) [0x3b0, 32, 0xc40, 24, 0x648, 16, 8, 0x18] (by decide)
  dsimp only [UninitSegments, listNatSum] at h5f0; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h5f0
  refine reaches_apply_sub (Entails.of_eq h5f0.symm) (by sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by simp only [Nat.reduceAdd]; sep_perm)
    (initiate_err_153c (rb := rb) (pa := pa) (sa := sa) (Frame := Frame) sretPtr remotePtr localPtr sessPtr idPtr
      bundlePtr kpkClonePtr secBuf ourIk ourIdSk baseKp bundle selfS prev curr hpl hctx hm hs
      hsp0 hf_le hrem hsret_al hsret_48 hkpk_len hsec_ne hsp hx1 hx19 hx23 hx25 hx26 hsimd hwand)

set_option maxHeartbeats 400000 in
private theorem dh1_err_7a4 {R : SepProp} {rb0 r : MachineRegs} {rem : Nat}
    {post : BitVec 64 → SepProp} (sretPtr secBuf : BitVec 64) {w1 w2 : BitVec 64}
    (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hw1 : w1.truncate 8 = 3#8) (hsp : r.sp = rb0.sp - 7408#64) (hx19 : r.x19 = sretPtr)
    (hx23 : r.x23 = (rb0.sp - 7408#64) + 0x80#64) (hx25 : r.x25 = secBuf) (hsimd : SimdCsEq rb0 r)
    (hk : ∀ rE : MachineRegs, let spF := rb0.sp - 7408#64
      rE.sp = spF → rE.x1 = 192#64 → rE.x19 = sretPtr → rE.x23 = spF + 0x80#64 →
      rE.x25 = secBuf → rE.x26 = speTagBaseWord + 10#64 → SimdCsEq rb0 rE →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x153c#64)
        (ctx ∗ regsOwn rE ∗ StackBelow spF rem ∗ ptsToU64 (spF + 0x1600#64) .full 1#64 ∗
          ptsToU64 (spF + 0x1608#64) .full w1 ∗ ptsToU64 (spF + 0x1610#64) .full w2 ∗ R) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x7a4#64)
      (ctx ∗ regsOwn r ∗ StackBelow spF rem ∗ ptsToU64 (spF + 0x1600#64) .full 1#64 ∗
        ptsToU64 (spF + 0x1608#64) .full w1 ∗ ptsToU64 (spF + 0x1610#64) .full w2 ∗ R) post := by
  have _ := hsInit_ctx_code hctx; have _ := hsp0; have _ := hf_le; intro spF
  rw [regs_eq_of_fields r { r with sp := spF, x19 := sretPtr, x23 := spF + 0x80#64, x25 := secBuf } (h19 := hx19) (h23 := hx23) (h25 := hx25) (hsp := hsp)]
  dsimp only [spF]; sym_steps to 0x7bc; rw [w1_and_ff_32 hw1]; sym_steps to 0x153c; sym_bind_regs rE
  exact Reaches.mono_pre (by sep_perm) (hk rE rfl rfl rfl rfl rfl rfl (simdCsEq_v8_15 hsimd))

set_option maxHeartbeats 400000 in
private theorem dh2_err_87c {R : SepProp} {rb0 r : MachineRegs} {rem : Nat}
    {post : BitVec 64 → SepProp} (sretPtr secBuf : BitVec 64) {w1 w2 : BitVec 64}
    (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hsec_ne : secBuf ≠ 0#64) (hw1 : w1.truncate 8 = 3#8) (hsp : r.sp = rb0.sp - 7408#64) (hx19 : r.x19 = sretPtr)
    (hx23 : r.x23 = (rb0.sp - 7408#64) + 0x80#64) (hx29 : r.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 r)
    (hk : ∀ rE : MachineRegs, let spF := rb0.sp - 7408#64
      rE.sp = spF → rE.x1 = 192#64 → rE.x19 = sretPtr → rE.x23 = spF + 0x80#64 →
      rE.x25 = secBuf → rE.x26 = speTagBaseWord + 10#64 → SimdCsEq rb0 rE →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x153c#64)
        (ctx ∗ regsOwn rE ∗ StackBelow spF rem ∗ ptsToU64 (spF + 0x1600#64) .full 1#64 ∗
          ptsToU64 (spF + 0x1608#64) .full w1 ∗ ptsToU64 (spF + 0x1610#64) .full w2 ∗
          ptsTo (spF + 0x1c60#64) .full (leBytes64 192#64 ++ leBytes64 secBuf) ∗ R) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x87c#64)
      (ctx ∗ regsOwn r ∗ StackBelow spF rem ∗ ptsToU64 (spF + 0x1600#64) .full 1#64 ∗
        ptsToU64 (spF + 0x1608#64) .full w1 ∗ ptsToU64 (spF + 0x1610#64) .full w2 ∗
        ptsTo (spF + 0x1c60#64) .full (leBytes64 192#64 ++ leBytes64 secBuf) ∗ R) post := by
  have hcode := hsInit_ctx_code hctx; have _ := hsp0; have _ := hf_le; have _ := hsec_ne; intro spF
  rw [regs_eq_of_fields r { r with sp := spF, x19 := sretPtr, x23 := spF + 0x80#64, x29 := spF + 0x1c90#64 } (h19 := hx19) (h23 := hx23) (h29 := hx29) (hsp := hsp)]
  dsimp only [spF]; sym_steps to 0x894; rw [w1_and_ff_32 hw1]; sym_steps to 0xa28
  refine step_and_x9_xzr 0xa28 hcode (by decide) (by decide) (by decide) (by decide) ?_
  sym_steps to 0x153c; sym_bind_regs rE
  exact Reaches.mono_pre (by sep_perm) (hk rE rfl rfl rfl rfl rfl rfl (simdCsEq_v8_15 hsimd))

set_option maxHeartbeats 400000 in
private theorem dh3_err_978 {R : SepProp} {rb0 r : MachineRegs} {rem : Nat}
    {post : BitVec 64 → SepProp} (sretPtr secBuf : BitVec 64) {w1 w2 : BitVec 64}
    (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hw1 : w1.truncate 8 = 3#8) (hsp : r.sp = rb0.sp - 7408#64) (hx19 : r.x19 = sretPtr)
    (hx23 : r.x23 = (rb0.sp - 7408#64) + 0x80#64) (hx29 : r.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 r)
    (hk : ∀ rE : MachineRegs, let spF := rb0.sp - 7408#64
      rE.sp = spF → rE.x1 = 192#64 → rE.x19 = sretPtr → rE.x23 = spF + 0x80#64 →
      rE.x25 = secBuf → rE.x26 = speTagBaseWord + 10#64 → SimdCsEq rb0 rE →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x153c#64)
        (ctx ∗ regsOwn rE ∗ StackBelow spF rem ∗ ptsToU64 (spF + 0x1600#64) .full 1#64 ∗
          ptsToU64 (spF + 0x1608#64) .full w1 ∗ ptsToU64 (spF + 0x1610#64) .full w2 ∗
          ptsTo (spF + 0x1c60#64) .full (leBytes64 192#64 ++ leBytes64 secBuf) ∗ R) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x978#64)
      (ctx ∗ regsOwn r ∗ StackBelow spF rem ∗ ptsToU64 (spF + 0x1600#64) .full 1#64 ∗
        ptsToU64 (spF + 0x1608#64) .full w1 ∗ ptsToU64 (spF + 0x1610#64) .full w2 ∗
        ptsTo (spF + 0x1c60#64) .full (leBytes64 192#64 ++ leBytes64 secBuf) ∗ R) post := by
  have hcode := hsInit_ctx_code hctx; have _ := hsp0; have _ := hf_le; intro spF
  rw [regs_eq_of_fields r { r with sp := spF, x19 := sretPtr, x23 := spF + 0x80#64, x29 := spF + 0x1c90#64 } (h19 := hx19) (h23 := hx23) (h29 := hx29) (hsp := hsp)]
  dsimp only [spF]; sym_steps to 0x990; rw [w1_and_ff_32 hw1]; sym_steps to 0xaec
  refine step_and_x9_xzr 0xaec hcode (by decide) (by decide) (by decide) (by decide) ?_
  sym_steps to 0x153c; sym_bind_regs rE
  exact Reaches.mono_pre (by sep_perm) (hk rE rfl rfl rfl rfl rfl rfl (simdCsEq_v8_15 hsimd))

set_option maxHeartbeats 400000 in
private theorem dh4_err_a90 {R : SepProp} {rb0 r : MachineRegs} {rem : Nat}
    {post : BitVec 64 → SepProp} (sretPtr secBuf : BitVec 64) {w1 w2 : BitVec 64}
    (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hw1 : w1.truncate 8 = 3#8) (hsp : r.sp = rb0.sp - 7408#64) (hx19 : r.x19 = sretPtr)
    (hx29 : r.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 r)
    (hk : ∀ rE : MachineRegs, let spF := rb0.sp - 7408#64
      rE.sp = spF → rE.x1 = 192#64 → rE.x19 = sretPtr → rE.x23 = spF + 0x80#64 →
      rE.x25 = secBuf → rE.x26 = speTagBaseWord + 10#64 → SimdCsEq rb0 rE →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x153c#64)
        (ctx ∗ regsOwn rE ∗ StackBelow spF rem ∗ ptsToU64 (spF + 0x1600#64) .full 1#64 ∗
          ptsToU64 (spF + 0x1608#64) .full w1 ∗ ptsToU64 (spF + 0x1610#64) .full w2 ∗
          ptsTo (spF + 0x1c60#64) .full (leBytes64 192#64 ++ leBytes64 secBuf) ∗ R) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0xa90#64)
      (ctx ∗ regsOwn r ∗ StackBelow spF rem ∗ ptsToU64 (spF + 0x1600#64) .full 1#64 ∗
        ptsToU64 (spF + 0x1608#64) .full w1 ∗ ptsToU64 (spF + 0x1610#64) .full w2 ∗
        ptsTo (spF + 0x1c60#64) .full (leBytes64 192#64 ++ leBytes64 secBuf) ∗ R) post := by
  have _ := hsInit_ctx_code hctx; have _ := hsp0; have _ := hf_le; intro spF
  have h1600_44 : ptsToU64 (spF + 0x1600#64) .full 1#64 = (ptsTo (spF + 0x1600#64) .full (leBytes32 1#32) ∗ ptsTo (spF + 0x1604#64) .full (leBytes32 0#32)) := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using ptsTo_u64_split44 (spF + 0x1600#64) 1#64 1#32 (by decide)
  sep_rw [Entails.of_eq h1600_44]
  rw [regs_eq_of_fields r { r with sp := spF, x19 := sretPtr, x29 := spF + 0x1c90#64 } (h19 := hx19) (h29 := hx29) (hsp := hsp)]
  dsimp only [spF]; sym_steps to 0xaa4; rw [w1_and_ff_32 hw1]; sym_steps to 0x153c; sym_bind_regs rE
  sep_rw [Entails.of_eq h1600_44.symm]
  exact Reaches.mono_pre (by sep_perm) (hk rE rfl rfl rfl rfl rfl rfl (simdCsEq_v8_15 hsimd))

set_option maxHeartbeats 400000 in
private theorem initiate_dh1_7a0_to_854 {Keep : SepProp} {rb0 rA : MachineRegs} {rem paA saA : Nat}
    {post : BitVec 64 → SepProp} (sretPtr secBuf : BitVec 64)
    (ourIdSk : PrivateKey) (baseKp : KeyPair) (bundle : PreKeyBundleData)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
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
          ptsToU64 (spF + 0x1c70#64) .full 64#64 ∗ ptsTo secBuf .full (List.replicate 32 0xff#8 ++ dh1) ∗
          ptsToUninit (secBuf + 64#64) 32 ∗ ptsToUninit (secBuf + 96#64) 96 ∗ m.Heap paB saB ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x7a0#64)
      (ctx ∗ regsOwn rA ∗ StackBelow spF rem ∗ PrivateKeyAt (spF + 0x368#64) .full ourIdSk ∗
        PublicKeyAt (spF + 0x3e8#64) .full bundle.signedPreKeyPublic ∗ ptsToUninit (spF + 0x1600#64) 24 ∗
        ptsToU64 (spF + 0x1c70#64) .full 32#64 ∗ ptsTo secBuf .full (List.replicate 32 0xff#8) ∗
        ptsToUninit (secBuf + 32#64) 32 ∗ ptsToUninit (secBuf + 64#64) 32 ∗
        ptsToUninit (secBuf + 96#64) 96 ∗ m.Heap paA saA ∗ Keep) post := by
  have _ := hsInit_ctx_code hctx; have _ := hpl.no_veneers handshakeInitiateAtom.id 0x7a0
  have _ := hpl.no_veneers handshakeInitiateAtom.id 0x800; have _ := hpl.no_veneers handshakeInitiateAtom.id 0x818
  have _ := hrem; have _ := hsec_ne
  have hc32 : mallocPhysCost 32 ≤ 207872 ∧ mallocSlotsCost 32 ≤ 32 := ⟨by decide, by decide⟩; intro spF
  rw [regs_eq_of_fields rA { rA with sp := spF, x0 := spF + 0x368#64, x1 := spF + 0x3e8#64, x8 := spF + 0x1600#64, x19 := sretPtr, x20 := spF + 0x348#64, x21 := spF + 0x388#64, x22 := spF + 0x408#64, x23 := spF + 0x80#64, x24 := spF + 0x3e8#64, x25 := secBuf, x29 := spF + 0x1c90#64 }
    (h0 := hx0) (h1 := hx1) (h8 := hx8) (h19 := hx19) (h20 := hx20) (h21 := hx21) (h22 := hx22) (h23 := hx23) (h24 := hx24) (h25 := hx25) (h29 := hx29) (hsp := hsp)]
  dsimp only [spF]; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hproto.private_key_calc_agr_ok ((rb0.sp - 7408#64) + 0x1600#64) ((rb0.sp - 7408#64) + 0x368#64) ((rb0.sp - 7408#64) + 0x3e8#64) .full .full ourIdSk bundle.signedPreKeyPublic paA saA)
  have hcs1 := ‹CalleeSavedPreserved _ _›
  let dh1 := (x25519Ref ourIdSk.bytes bundle.signedPreKeyPublic.bytes).toList
  cases hdh1 : dh1 == List.replicate 32 0#8
  · refine reaches_apply_sub (curveAgr_ok_open m.Heap m.Block paA saA ((rb0.sp - 7408#64) + 0x1600#64) ourIdSk bundle.signedPreKeyPublic hdh1) (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨dh1Ptr, hdh1_ne, hdh1_bnd⟩; have _ := hdh1_ne; have _ := hdh1_bnd
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_steps to 0x800; sym_bind_regs rM1
    have hl1len : dh1.length = 32 := List.Vector.toList_length _
    have _ : rM1.x0.toNat + (BitVec.ofNat 64 dh1.length).toNat ≤ 2 ^ 64 := by rw [hl1len]; change rM1.x0.toNat + 32 ≤ 2 ^ 64; dsimp only [rM1]; bv_omega
    have _ : rM1.x1.toNat + (BitVec.ofNat 64 dh1.length).toNat ≤ 2 ^ 64 := by rw [hl1len]; change rM1.x1.toNat + 32 ≤ 2 ^ 64; dsimp only [rM1]; omega
    have _ : dh1.length = (BitVec.ofNat 64 dh1.length).toNat := by rw [hl1len]; rfl
    rw [regs_eq_of_fields rM1 { rM1 with x2 := BitVec.ofNat 64 dh1.length } (h2 := by rw [hl1len])]
    (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_call (hrm_memcpy_uninit_ok .full dh1 hpl (hsInit_ctx_hrm hctx)); have hcsM1 := ‹CalleeSavedPreserved _ _›
    (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x818
    refine reaches_forget_ptsTo_len dh1Ptr 32 (bs := dh1) hl1len (by sep_frame; exact Entails.rfl) ?_
    let paB := paA - mallocPhysCost 32; let saB := saA - mallocSlotsCost 32
    (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_call (dealloc_no_refund_in_hrm_ctx m dh1Ptr 32 paB saB hpl hs.runtimeCtx hm); have hcsD1 := ‹CalleeSavedPreserved _ _›
    refine reaches_forget_1600 (p := (rb0.sp - 7408#64) + 0x1600#64) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    sep_rw [Entails.of_eq (ptsTo_append_len secBuf (List.replicate 32 0xff#8) dh1 32 rfl (by simp [hl1len]))]
    (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x854; sym_bind_regs rMid
    exact Reaches.mono_pre (by sep_perm)
      (hok paB saB rMid hdh1 (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs hsimd hcs1) hcsM1) hcsD1))
  · refine reaches_apply_sub (curveAgr_err_open m.Heap m.Block paA saA ((rb0.sp - 7408#64) + 0x1600#64) ourIdSk bundle.signedPreKeyPublic hdh1) (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨w1, w2, hw1⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_forget_ptsTo_len secBuf 32 (bs := List.replicate 32 0xff#8) rfl (by sep_frame; exact Entails.rfl) ?_
    have h192 := ptsToUninit_eq_segments (base := secBuf) [32, 32, 32, 96] (by decide)
    dsimp only [UninitSegments, listNatSum] at h192; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h192
    refine reaches_apply_sub (Entails.of_eq h192.symm) (by sep_frame; exact Entails.rfl) ?_
    have hdn : dhStageEval ourIdSk baseKp bundle = none := by dsimp only [dhStageEval]; change (if (dh1 == List.replicate 32 0#8) = true then none else _) = none; rw [hdh1]; rfl
    sym_bind_regs rPreE1
    exact Reaches.mono_pre (by sep_frame; exact Entails.rfl)
      (dh1_err_7a4 (rb0 := rb0) (r := rPreE1) (rem := rem) (R := _) sretPtr secBuf hctx hsp0 hf_le hw1 rfl rfl rfl rfl (simdCsEq_of_cs hsimd hcs1)
        fun rE1 h1 h2 h3 h4 h5 h6 h7 => Reaches.mono_pre (by simp only [Nat.reduceAdd]; sep_perm) (herr_k w1 w2 rE1 hdn h1 h2 h3 h4 h5 h6 h7))

set_option maxHeartbeats 400000 in
private theorem initiate_dh2_854_to_964 {Keep : SepProp} {rb0 rMid : MachineRegs} {rem paB saB : Nat}
    {post : BitVec 64 → SepProp} (sretPtr secBuf : BitVec 64)
    (ourIdSk : PrivateKey) (baseKp : KeyPair) (bundle : PreKeyBundleData)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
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
    (hx26 : rMid.x26 = 64#64) (hx29 : rMid.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 rMid)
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
        ptsTo secBuf .full (List.replicate 32 0xff#8 ++ dh1) ∗
        ptsToUninit (secBuf + 64#64) 32 ∗ ptsToUninit (secBuf + 96#64) 96 ∗ m.Heap paB saB ∗ Keep) post := by
  have _ := hsInit_ctx_code hctx; have _ := hpl.no_veneers handshakeInitiateAtom.id 0x878
  have _ := hpl.no_veneers handshakeInitiateAtom.id 0x8dc; have _ := hpl.no_veneers handshakeInitiateAtom.id 0x8f4
  have _ := hsp0; have _ := hrem; have _ := hsec_ne; have _ := hsec_bnd
  have hc32 : mallocPhysCost 32 ≤ 207872 ∧ mallocSlotsCost 32 ≤ 32 := ⟨by decide, by decide⟩; intro spF dh1
  rw [regs_eq_of_fields rMid { rMid with sp := spF, x19 := sretPtr, x20 := spF + 0x348#64, x21 := spF + 0x388#64, x22 := spF + 0x408#64, x23 := spF + 0x80#64, x24 := spF + 0x3e8#64, x25 := secBuf, x26 := 64#64, x29 := spF + 0x1c90#64 }
    (h19 := hx19) (h20 := hx20) (h21 := hx21) (h22 := hx22) (h23 := hx23) (h24 := hx24) (h25 := hx25) (h26 := hx26) (h29 := hx29) (hsp := hsp)]
  dsimp only [spF]
  refine reaches_apply_sub (show PrivateKeyAt ((rb0.sp - 7408#64) + 0x3a8#64) .full baseKp.privateKey ⊢
      ⌜((rb0.sp - 7408#64) + 0x3a8#64).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo ((rb0.sp - 7408#64) + 0x3a8#64) .full baseKp.privateKey.bytes.toList from Entails.rfl)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨h3a8_bnd⟩
  sep_rw [Entails.of_eq (ptsTo_32_u128_pair ((rb0.sp - 7408#64) + 0x3a8#64) baseKp.privateKey.bytes.toList (by simp))]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_steps to 0x878
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (ptsTo_32_u128_pair ((rb0.sp - 7408#64) + 0x3a8#64) baseKp.privateKey.bytes.toList (by simp)).symm)]
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (ptsTo_32_u128_pair ((rb0.sp - 7408#64) + 0x9a0#64) baseKp.privateKey.bytes.toList (by simp)).symm)]
  refine reaches_apply_sub (show ptsTo ((rb0.sp - 7408#64) + 0x3a8#64) .full baseKp.privateKey.bytes.toList ⊢ PrivateKeyAt ((rb0.sp - 7408#64) + 0x3a8#64) .full baseKp.privateKey by dsimp only [PrivateKeyAt]; rw [pure_eq_emp h3a8_bnd, emp_sepConj]; exact Entails.rfl) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (show ptsTo ((rb0.sp - 7408#64) + 0x9a0#64) .full baseKp.privateKey.bytes.toList ⊢ PrivateKeyAt ((rb0.sp - 7408#64) + 0x9a0#64) .full baseKp.privateKey by dsimp only [PrivateKeyAt]; rw [pure_eq_emp (by bv_omega), emp_sepConj]; exact Entails.rfl) (by sep_frame; exact Entails.rfl) ?_
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hproto.private_key_calc_agr_ok ((rb0.sp - 7408#64) + 0x1600#64) ((rb0.sp - 7408#64) + 0x9a0#64) ((rb0.sp - 7408#64) + 0x3c8#64) .full .full baseKp.privateKey bundle.identityKey.publicKey paB saB)
  have hcs2 := ‹CalleeSavedPreserved _ _›
  let dh2 := (x25519Ref baseKp.privateKey.bytes bundle.identityKey.publicKey.bytes).toList
  cases hdh2 : dh2 == List.replicate 32 0#8
  · refine reaches_apply_sub (curveAgr_ok_open m.Heap m.Block paB saB ((rb0.sp - 7408#64) + 0x1600#64) baseKp.privateKey bundle.identityKey.publicKey hdh2) (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨dh2Ptr, hdh2_ne, hdh2_bnd⟩; have _ := hdh2_ne; have _ := hdh2_bnd
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_steps to 0x8dc; sym_bind_regs rM2
    have hl2len : dh2.length = 32 := List.Vector.toList_length _
    have _ : rM2.x0.toNat + (BitVec.ofNat 64 dh2.length).toNat ≤ 2 ^ 64 := by rw [hl2len]; change rM2.x0.toNat + 32 ≤ 2 ^ 64; dsimp only [rM2]; bv_omega
    have _ : rM2.x1.toNat + (BitVec.ofNat 64 dh2.length).toNat ≤ 2 ^ 64 := by rw [hl2len]; change rM2.x1.toNat + 32 ≤ 2 ^ 64; dsimp only [rM2]; omega
    have _ : dh2.length = (BitVec.ofNat 64 dh2.length).toNat := by rw [hl2len]; rfl
    rw [regs_eq_of_fields rM2 { rM2 with x2 := BitVec.ofNat 64 dh2.length } (h2 := by rw [hl2len])]
    (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_call (hrm_memcpy_uninit_ok .full dh2 hpl (hsInit_ctx_hrm hctx)); have hcsM2 := ‹CalleeSavedPreserved _ _›
    (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x8f4
    refine reaches_forget_ptsTo_len dh2Ptr 32 (bs := dh2) hl2len (by sep_frame; exact Entails.rfl) ?_
    let paC := paB - mallocPhysCost 32; let saC := saB - mallocSlotsCost 32
    (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_call (dealloc_no_refund_in_hrm_ctx m dh2Ptr 32 paC saC hpl hs.runtimeCtx hm); have hcsD2 := ‹CalleeSavedPreserved _ _›
    (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x964; sym_bind_regs rOut
    refine reaches_forget_1600 (p := (rb0.sp - 7408#64) + 0x1600#64) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    sep_rw [Entails.of_eq (ptsTo_append_len secBuf (List.replicate 32 0xff#8 ++ dh1) dh2 64 (by simp [dh1]) (by simp [hl2len]))]
    exact Reaches.mono_pre (by sep_perm)
      (hok paC saC rOut hdh2 (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs hsimd hcs2) hcsM2) hcsD2))
  · refine reaches_apply_sub (curveAgr_err_open m.Heap m.Block paB saB ((rb0.sp - 7408#64) + 0x1600#64) baseKp.privateKey bundle.identityKey.publicKey hdh2) (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨w1, w2, hw1⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_forget_privKey (p := (rb0.sp - 7408#64) + 0x9a0#64) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len secBuf 64 (bs := List.replicate 32 0xff#8 ++ dh1) (by simp [dh1]) (by sep_frame; exact Entails.rfl) ?_
    have h192 := ptsToUninit_eq_segments (base := secBuf) [64, 32, 96] (by decide)
    dsimp only [UninitSegments, listNatSum] at h192; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h192
    refine reaches_apply_sub (Entails.of_eq h192.symm) (by sep_frame; exact Entails.rfl) ?_
    have hdn : dhStageEval ourIdSk baseKp bundle = none := by
      dsimp only [dhStageEval]; rw [hdh1]; simp only [Bool.false_eq_true, ↓reduceIte]
      change (if (dh2 == List.replicate 32 0#8) = true then none else _) = none; rw [hdh2]; rfl
    sym_bind_regs rPreE
    exact Reaches.mono_pre (by sep_frame; exact Entails.rfl)
      (dh2_err_87c (rb0 := rb0) (r := rPreE) (rem := rem) (R := _) sretPtr secBuf hctx hsp0 hf_le hsec_ne hw1 rfl rfl rfl rfl (simdCsEq_of_cs hsimd hcs2)
        fun rE h1 h2 h3 h4 h5 h6 h7 => Reaches.mono_pre (by simp only [Nat.reduceAdd]; sep_perm) (herr_k w1 w2 rE hdn h1 h2 h3 h4 h5 h6 h7))

set_option maxHeartbeats 400000 in
private theorem initiate_dh3_964_to_a6c {Keep : SepProp} {rb0 r6 : MachineRegs} {rem pa3 sa3 : Nat}
    {post : BitVec 64 → SepProp} (sretPtr secBuf : BitVec 64)
    (ourIdSk : PrivateKey) (baseKp : KeyPair) (bundle : PreKeyBundleData)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 4352 + m.mallocStackNeed + m.freeStackNeed ≤ rem)
    (hdh1 : ((x25519Ref ourIdSk.bytes bundle.signedPreKeyPublic.bytes).toList == List.replicate 32 0#8) = false)
    (hdh2 : ((x25519Ref baseKp.privateKey.bytes bundle.identityKey.publicKey.bytes).toList == List.replicate 32 0#8) = false)
    (hsec_ne : secBuf ≠ 0#64) (hsec_bnd : secBuf.toNat + 192 ≤ 2 ^ 64)
    (hpa3 : 207872 ≤ pa3) (hsa3 : 32 ≤ sa3)
    (hsp : r6.sp = rb0.sp - 7408#64) (hx19 : r6.x19 = sretPtr)
    (hx20 : r6.x20 = (rb0.sp - 7408#64) + 0x348#64) (hx21 : r6.x21 = (rb0.sp - 7408#64) + 0x388#64)
    (hx22 : r6.x22 = (rb0.sp - 7408#64) + 0x408#64) (hx23 : r6.x23 = (rb0.sp - 7408#64) + 0x80#64)
    (hx24 : r6.x24 = (rb0.sp - 7408#64) + 0x3e8#64) (hx25 : r6.x25 = secBuf)
    (hx26 : r6.x26 = 96#64) (hx29 : r6.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 r6)
    (herr_k : ∀ (w1 w2 : BitVec 64) (rE : MachineRegs), let spF := rb0.sp - 7408#64
      dhStageEval ourIdSk baseKp bundle = none →
      rE.sp = spF → rE.x1 = 192#64 → rE.x19 = sretPtr → rE.x23 = spF + 0x80#64 →
      rE.x25 = secBuf → rE.x26 = speTagBaseWord + 10#64 → SimdCsEq rb0 rE →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x153c#64)
        (ctx ∗ regsOwn rE ∗ StackBelow spF rem ∗ PublicKeyAt (spF + 0x3e8#64) .full bundle.signedPreKeyPublic ∗
          ptsToUninit (spF + 0x9a0#64) 32 ∗ ptsToU64 (spF + 0x1600#64) .full 1#64 ∗
          ptsToU64 (spF + 0x1608#64) .full w1 ∗ ptsToU64 (spF + 0x1610#64) .full w2 ∗
          ptsTo (spF + 0x1c60#64) .full (leBytes64 192#64 ++ leBytes64 secBuf) ∗
          ptsToU64 (spF + 0x1c70#64) .full 96#64 ∗ ptsToUninit secBuf 192 ∗ m.Heap pa3 sa3 ∗ Keep) post)
    (hok : ∀ pa4 sa4 (rMid : MachineRegs), let spF := rb0.sp - 7408#64
      let dh1 := (x25519Ref ourIdSk.bytes bundle.signedPreKeyPublic.bytes).toList
      let dh2 := (x25519Ref baseKp.privateKey.bytes bundle.identityKey.publicKey.bytes).toList
      let dh3 := (x25519Ref baseKp.privateKey.bytes bundle.signedPreKeyPublic.bytes).toList
      (dh3 == List.replicate 32 0#8) = false → pa3 - 207872 ≤ pa4 → sa3 - 32 ≤ sa4 →
      rMid.sp = spF → rMid.x19 = sretPtr → rMid.x20 = spF + 0x348#64 → rMid.x21 = spF + 0x388#64 →
      rMid.x22 = spF + 0x408#64 → rMid.x23 = spF + 0x80#64 → rMid.x26 = 128#64 →
      rMid.x29 = spF + 0x1c90#64 → SimdCsEq rb0 rMid →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0xa6c#64)
        (ctx ∗ regsOwn rMid ∗ StackBelow spF rem ∗ PublicKeyAt (spF + 0x3e8#64) .full bundle.signedPreKeyPublic ∗
          PrivateKeyAt (spF + 0x9a0#64) .full baseKp.privateKey ∗ ptsToUninit (spF + 0x1600#64) 24 ∗
          ptsTo (spF + 0x1c60#64) .full (leBytes64 192#64 ++ leBytes64 secBuf) ∗ ptsToU64 (spF + 0x1c70#64) .full 128#64 ∗
          ptsTo secBuf .full (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3) ∗
          ptsToUninit (secBuf + 128#64) 32 ∗ ptsToUninit (secBuf + 160#64) 32 ∗ m.Heap pa4 sa4 ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    let dh1 := (x25519Ref ourIdSk.bytes bundle.signedPreKeyPublic.bytes).toList
    let dh2 := (x25519Ref baseKp.privateKey.bytes bundle.identityKey.publicKey.bytes).toList
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x964#64)
      (ctx ∗ regsOwn r6 ∗ StackBelow spF rem ∗ PublicKeyAt (spF + 0x3e8#64) .full bundle.signedPreKeyPublic ∗
        PrivateKeyAt (spF + 0x9a0#64) .full baseKp.privateKey ∗ ptsToUninit (spF + 0x1600#64) 24 ∗
        ptsTo (spF + 0x1c60#64) .full (leBytes64 192#64 ++ leBytes64 secBuf) ∗ ptsToU64 (spF + 0x1c70#64) .full 96#64 ∗
        ptsTo secBuf .full (List.replicate 32 0xff#8 ++ dh1 ++ dh2) ∗ ptsToUninit (secBuf + 96#64) 96 ∗ m.Heap pa3 sa3 ∗ Keep) post := by
  have _ := hsInit_ctx_code hctx; have _ := hpl.no_veneers handshakeInitiateAtom.id 0x974
  have _ := hpl.no_veneers handshakeInitiateAtom.id 0x9dc; have _ := hpl.no_veneers handshakeInitiateAtom.id 0x9f4
  have _ := hrem; have _ := hsec_ne; intro spF dh1 dh2
  let dh3 := (x25519Ref baseKp.privateKey.bytes bundle.signedPreKeyPublic.bytes).toList
  have hsec96 := ptsToUninit_eq_segments (base := secBuf + 96#64) [32, 32, 32] (by decide)
  dsimp only [UninitSegments, listNatSum] at hsec96; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsec96
  sep_rw [Entails.of_eq hsec96]
  rw [regs_eq_of_fields r6 { r6 with sp := spF, x19 := sretPtr, x20 := spF + 0x348#64, x21 := spF + 0x388#64, x22 := spF + 0x408#64, x23 := spF + 0x80#64, x24 := spF + 0x3e8#64, x25 := secBuf, x26 := 96#64, x29 := spF + 0x1c90#64 }
    (h19 := hx19) (h20 := hx20) (h21 := hx21) (h22 := hx22) (h23 := hx23) (h24 := hx24) (h25 := hx25) (h26 := hx26) (h29 := hx29) (hsp := hsp)]
  dsimp only [spF]; (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x974
  have hmc3_pa : mallocPhysCost 32 ≤ pa3 := Nat.le_trans (mallocPhysCost_le_of_le_1600 (by decide)) hpa3
  have hmc3_sa : mallocSlotsCost 32 ≤ sa3 := Nat.le_trans (mallocSlotsCost_le_32 32) hsa3
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hproto.private_key_calc_agr_ok ((rb0.sp - 7408#64) + 0x1600#64) ((rb0.sp - 7408#64) + 0x9a0#64) ((rb0.sp - 7408#64) + 0x3e8#64) .full .full baseKp.privateKey bundle.signedPreKeyPublic pa3 sa3)
  clear hmc3_pa hmc3_sa; have hcs3 := ‹CalleeSavedPreserved _ _›
  cases hdh3 : dh3 == List.replicate 32 0#8
  · refine reaches_apply_sub (curveAgr_ok_open m.Heap m.Block pa3 sa3 ((rb0.sp - 7408#64) + 0x1600#64) baseKp.privateKey bundle.signedPreKeyPublic hdh3) (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨dh3Ptr, hdh3_ne, hdh3_bnd⟩; have _ := hdh3_ne; have _ := hdh3_bnd
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_steps to 0x9dc; sym_bind_regs rM3
    have hl3len : dh3.length = 32 := List.Vector.toList_length _
    have _ : rM3.x0.toNat + (BitVec.ofNat 64 dh3.length).toNat ≤ 2 ^ 64 := by rw [hl3len]; change rM3.x0.toNat + 32 ≤ 2 ^ 64; dsimp only [rM3]; bv_omega
    have _ : rM3.x1.toNat + (BitVec.ofNat 64 dh3.length).toNat ≤ 2 ^ 64 := by rw [hl3len]; change rM3.x1.toNat + 32 ≤ 2 ^ 64; dsimp only [rM3]; omega
    have _ : dh3.length = (BitVec.ofNat 64 dh3.length).toNat := by rw [hl3len]; rfl
    rw [regs_eq_of_fields rM3 { rM3 with x2 := BitVec.ofNat 64 dh3.length } (h2 := by rw [hl3len])]
    (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_call (hrm_memcpy_uninit_ok .full dh3 hpl (hsInit_ctx_hrm hctx)); have hcsM3 := ‹CalleeSavedPreserved _ _›
    (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x9f4
    refine reaches_forget_ptsTo_len dh3Ptr 32 (bs := dh3) hl3len (by sep_frame; exact Entails.rfl) ?_
    have hpa4_ge : pa3 - 207872 ≤ pa3 - mallocPhysCost 32 := Nat.sub_le_sub_left (mallocPhysCost_le_of_le_1600 (by decide)) pa3
    have hsa4_ge : sa3 - 32 ≤ sa3 - mallocSlotsCost 32 := Nat.sub_le_sub_left (mallocSlotsCost_le_32 32) sa3
    generalize hpa4_eq : pa3 - mallocPhysCost 32 = pa4 at hpa4_ge ⊢; generalize hsa4_eq : sa3 - mallocSlotsCost 32 = sa4 at hsa4_ge ⊢
    clear hpa4_eq hsa4_eq; (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (dealloc_no_refund_in_hrm_ctx m dh3Ptr 32 pa4 sa4 hpl hs.runtimeCtx hm); have hcsD3 := ‹CalleeSavedPreserved _ _›
    refine reaches_forget_1600 (p := (rb0.sp - 7408#64) + 0x1600#64) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    sep_rw [Entails.of_eq (ptsTo_append_len secBuf (List.replicate 32 0xff#8 ++ dh1 ++ dh2) dh3 96 (by simp [dh1, dh2]) (by simp [hl3len]))]
    (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0xa6c; sym_bind_regs rMid
    exact reaches_mono_pre'
      (hok pa4 sa4 rMid hdh3 hpa4_ge hsa4_ge rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs hsimd hcs3) hcsM3) hcsD3))
      (by sep_perm)
  · refine reaches_apply_sub (curveAgr_err_open m.Heap m.Block pa3 sa3 ((rb0.sp - 7408#64) + 0x1600#64) baseKp.privateKey bundle.signedPreKeyPublic hdh3) (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨w1, w2, hw1⟩; sym_bind_regs rErr3
    refine reaches_forget_privKey (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len secBuf 96 (bs := List.replicate 32 0xff#8 ++ dh1 ++ dh2) (by simp [dh1, dh2]) (by sep_frame; exact Entails.rfl) ?_
    have h192 := ptsToUninit_eq_segments (base := secBuf) [96, 32, 32, 32] (by decide)
    dsimp only [UninitSegments, listNatSum] at h192; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h192
    refine reaches_apply_sub (Entails.of_eq h192.symm) (by sep_frame; exact Entails.rfl) ?_
    have hdn : dhStageEval ourIdSk baseKp bundle = none := by
      dsimp only [dhStageEval]; rw [hdh1, hdh2]; simp only [Bool.false_eq_true, ↓reduceIte]
      change (if (dh3 == List.replicate 32 0#8) = true then none else _) = none; rw [hdh3]; rfl
    exact Reaches.mono_pre (by simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
      (dh3_err_978 (rb0 := rb0) (r := rErr3) (rem := rem) (w2 := w2) sretPtr secBuf hctx hsp0 hf_le hw1 rfl rfl rfl rfl (simdCsEq_of_cs hsimd hcs3)
        fun rE3 h1 h2 h3 h4 h5 h6 h7 => reaches_mono_pre' (herr_k w1 w2 rE3 hdn h1 h2 h3 h4 h5 h6 h7) (by sep_perm))

set_option maxHeartbeats 400000 in
private theorem initiate_dh4_a6c_to_b68 {Keep : SepProp} {rb0 rMid : MachineRegs} {rem pa4 sa4 : Nat}
    {post : BitVec 64 → SepProp} (sretPtr secBuf : BitVec 64)
    (ourIdSk : PrivateKey) (baseKp : KeyPair) (bundle : PreKeyBundleData)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 4352 + m.mallocStackNeed + m.freeStackNeed ≤ rem)
    (hdh1 : ((x25519Ref ourIdSk.bytes bundle.signedPreKeyPublic.bytes).toList == List.replicate 32 0#8) = false)
    (hdh2 : ((x25519Ref baseKp.privateKey.bytes bundle.identityKey.publicKey.bytes).toList == List.replicate 32 0#8) = false)
    (hdh3 : ((x25519Ref baseKp.privateKey.bytes bundle.signedPreKeyPublic.bytes).toList == List.replicate 32 0#8) = false)
    (hsec_ne : secBuf ≠ 0#64) (hsec_bnd : secBuf.toNat + 192 ≤ 2 ^ 64)
    (hpa4 : 207872 ≤ pa4) (hsa4 : 32 ≤ sa4)
    (hsp : rMid.sp = rb0.sp - 7408#64) (hx19 : rMid.x19 = sretPtr)
    (hx20 : rMid.x20 = (rb0.sp - 7408#64) + 0x348#64) (hx21 : rMid.x21 = (rb0.sp - 7408#64) + 0x388#64)
    (hx22 : rMid.x22 = (rb0.sp - 7408#64) + 0x408#64) (hx23 : rMid.x23 = (rb0.sp - 7408#64) + 0x80#64)
    (hx26 : rMid.x26 = 128#64) (hx29 : rMid.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 rMid)
    (herr_k : ∀ (w1 w2 : BitVec 64) (rE : MachineRegs), let spF := rb0.sp - 7408#64
      dhStageEval ourIdSk baseKp bundle = none →
      rE.sp = spF → rE.x1 = 192#64 → rE.x19 = sretPtr → rE.x23 = spF + 0x80#64 →
      rE.x25 = secBuf → rE.x26 = speTagBaseWord + 10#64 → SimdCsEq rb0 rE →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x153c#64)
        (ctx ∗ regsOwn rE ∗ StackBelow spF rem ∗ OptPublicKeyAt (spF + 0x438#64) .full bundle.preKeyPublic ∗
          ptsToUninit (spF + 0x9a0#64) 32 ∗ ptsToU64 (spF + 0x1600#64) .full 1#64 ∗
          ptsToU64 (spF + 0x1608#64) .full w1 ∗ ptsToU64 (spF + 0x1610#64) .full w2 ∗
          ptsTo (spF + 0x1c60#64) .full (leBytes64 192#64 ++ leBytes64 secBuf) ∗
          ptsToU64 (spF + 0x1c70#64) .full 128#64 ∗ ptsToUninit secBuf 192 ∗ m.Heap pa4 sa4 ∗ Keep) post)
    (hok : ∀ dh4Opt pa5 sa5 (r7 : MachineRegs), let spF := rb0.sp - 7408#64
      let dh1 := (x25519Ref ourIdSk.bytes bundle.signedPreKeyPublic.bytes).toList
      let dh2 := (x25519Ref baseKp.privateKey.bytes bundle.identityKey.publicKey.bytes).toList
      let dh3 := (x25519Ref baseKp.privateKey.bytes bundle.signedPreKeyPublic.bytes).toList
      let secPrefix := List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3 ++ dh4Opt.getD []
      dhStageEval ourIdSk baseKp bundle = some (dh1, dh2, dh3, dh4Opt) →
      (secPrefix.length = 128 ∨ secPrefix.length = 160) → pa4 - 207872 ≤ pa5 → sa4 - 32 ≤ sa5 →
      r7.sp = spF → r7.x19 = sretPtr → r7.x20 = spF + 0x348#64 → r7.x21 = spF + 0x388#64 →
      r7.x22 = spF + 0x408#64 → r7.x23 = spF + 0x80#64 → r7.x29 = spF + 0x1c90#64 → SimdCsEq rb0 r7 →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0xb68#64)
        (ctx ∗ regsOwn r7 ∗ StackBelow spF rem ∗ OptPublicKeyAt (spF + 0x438#64) .full bundle.preKeyPublic ∗
          ptsToUninit (spF + 0x9a0#64) 32 ∗ ptsToUninit (spF + 0x1600#64) 24 ∗
          ptsTo (spF + 0x1c60#64) .full (leBytes64 192#64 ++ leBytes64 secBuf) ∗
          ptsToU64 (spF + 0x1c70#64) .full (BitVec.ofNat 64 secPrefix.length) ∗
          ptsTo secBuf .full secPrefix ∗ ptsToUninit (secBuf + BitVec.ofNat 64 secPrefix.length) (192 - secPrefix.length) ∗
          m.Heap pa5 sa5 ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    let dh1 := (x25519Ref ourIdSk.bytes bundle.signedPreKeyPublic.bytes).toList
    let dh2 := (x25519Ref baseKp.privateKey.bytes bundle.identityKey.publicKey.bytes).toList
    let dh3 := (x25519Ref baseKp.privateKey.bytes bundle.signedPreKeyPublic.bytes).toList
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0xa6c#64)
      (ctx ∗ regsOwn rMid ∗ StackBelow spF rem ∗ OptPublicKeyAt (spF + 0x438#64) .full bundle.preKeyPublic ∗
        PrivateKeyAt (spF + 0x9a0#64) .full baseKp.privateKey ∗ ptsToUninit (spF + 0x1600#64) 24 ∗
        ptsTo (spF + 0x1c60#64) .full (leBytes64 192#64 ++ leBytes64 secBuf) ∗ ptsToU64 (spF + 0x1c70#64) .full 128#64 ∗
        ptsTo secBuf .full (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3) ∗
        ptsToUninit (secBuf + 128#64) 32 ∗ ptsToUninit (secBuf + 160#64) 32 ∗ m.Heap pa4 sa4 ∗ Keep) post := by
  have _ := hsInit_ctx_code hctx; have _ := hpl.no_veneers handshakeInitiateAtom.id 0xa8c
  have _ := hpl.no_veneers handshakeInitiateAtom.id 0xb24; have _ := hpl.no_veneers handshakeInitiateAtom.id 0xb3c
  have _ := hsp0; have _ := hf_le; have _ := hrem; have _ := hsec_ne; intro spF dh1 dh2 dh3
  rw [regs_eq_of_fields rMid { rMid with sp := spF, x19 := sretPtr, x20 := spF + 0x348#64, x21 := spF + 0x388#64, x22 := spF + 0x408#64, x23 := spF + 0x80#64, x26 := 128#64, x29 := spF + 0x1c90#64 }
    (h19 := hx19) (h20 := hx20) (h21 := hx21) (h22 := hx22) (h23 := hx23) (h26 := hx26) (h29 := hx29) (hsp := hsp)]
  dsimp only [spF]
  obtain hopk | ⟨opkPk, hopk⟩ : bundle.preKeyPublic = none ∨ ∃ opkPk, bundle.preKeyPublic = some opkPk := by cases bundle.preKeyPublic <;> simp
  · refine reaches_apply_sub (show OptPublicKeyAt ((rb0.sp - 7408#64) + 0x438#64) .full bundle.preKeyPublic ⊢
        ∃ₛ tail32, ⌜((rb0.sp - 7408#64) + 0x438#64).toNat + 33 ≤ 2 ^ 64 ∧ tail32.length = 32⌝ ∗
          ptsToU8 ((rb0.sp - 7408#64) + 0x438#64) .full 0#8 ∗ ptsTo (((rb0.sp - 7408#64) + 0x438#64) + 1#64) .full tail32 by rw [hopk]; exact Entails.rfl)
      (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨tail32, hopk_bnd, htail32⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0xb68; sym_bind_regs rOut
    refine reaches_apply_sub (show (ptsToU8 ((rb0.sp - 7408#64) + 0x438#64) .full 0#8 ∗ ptsTo ((rb0.sp - 7408#64) + 0x439#64) .full tail32) ⊢ OptPublicKeyAt ((rb0.sp - 7408#64) + 0x438#64) .full bundle.preKeyPublic by
        rw [hopk]; dsimp only [OptPublicKeyAt]; refine Entails.trans ?_ (sepExists_intro _ tail32); rw [pure_eq_emp ⟨hopk_bnd, htail32⟩, emp_sepConj]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_privKey (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (secBuf + 128#64) 32 32 (by decide) (by rw [show (secBuf + 128#64) + 32#64 = secBuf + 160#64 by rw [BitVec.add_assoc]; rfl]; sep_frame; exact Entails.rfl) ?_
    have hd_ev : dhStageEval ourIdSk baseKp bundle = some (dh1, dh2, dh3, none) := by dsimp only [dhStageEval]; rw [hdh1, hdh2, hdh3, hopk]; rfl
    have hl128 : (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3 ++ (none : Option (List (BitVec 8))).getD []).length = 128 := by simp [dh1, dh2, dh3]
    refine Reaches.mono_pre ?_ (hok none pa4 sa4 rOut hd_ev (Or.inl hl128) (Nat.sub_le pa4 207872) (Nat.sub_le sa4 32) rfl rfl rfl rfl rfl rfl rfl (simdCsEq_v8_15 hsimd))
    rw [hl128]; simp only [Option.getD, List.append_nil, Nat.reduceSub, Nat.reduceAdd]; sep_perm
  · refine reaches_apply_sub (show OptPublicKeyAt ((rb0.sp - 7408#64) + 0x438#64) .full bundle.preKeyPublic ⊢
        ⌜((rb0.sp - 7408#64) + 0x438#64).toNat + 33 ≤ 2 ^ 64⌝ ∗ ptsToU8 ((rb0.sp - 7408#64) + 0x438#64) .full 1#8 ∗ PublicKeyAt (((rb0.sp - 7408#64) + 0x438#64) + 1#64) .full opkPk by rw [hopk]; exact Entails.rfl)
      (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨hopk_bnd⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0xa8c
    have hmc4_pa : mallocPhysCost 32 ≤ pa4 := Nat.le_trans (mallocPhysCost_le_of_le_1600 (by decide)) hpa4
    have hmc4_sa : mallocSlotsCost 32 ≤ sa4 := Nat.le_trans (mallocSlotsCost_le_32 32) hsa4
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (hproto.private_key_calc_agr_ok ((rb0.sp - 7408#64) + 0x1600#64) ((rb0.sp - 7408#64) + 0x9a0#64) ((rb0.sp - 7408#64) + 0x439#64) .full .full baseKp.privateKey opkPk pa4 sa4)
    clear hmc4_pa hmc4_sa; have hcs4 := ‹CalleeSavedPreserved _ _›
    have hopk_back : (ptsToU8 ((rb0.sp - 7408#64) + 0x438#64) .full 1#8 ∗ PublicKeyAt ((rb0.sp - 7408#64) + 0x439#64) .full opkPk) ⊢ OptPublicKeyAt ((rb0.sp - 7408#64) + 0x438#64) .full bundle.preKeyPublic := by
      rw [hopk]; dsimp only [OptPublicKeyAt]; rw [pure_eq_emp hopk_bnd, emp_sepConj]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
    let dh4 := (x25519Ref baseKp.privateKey.bytes opkPk.bytes).toList
    cases hdh4 : dh4 == List.replicate 32 0#8
    · refine reaches_apply_sub (curveAgr_ok_open m.Heap m.Block pa4 sa4 ((rb0.sp - 7408#64) + 0x1600#64) baseKp.privateKey opkPk hdh4) (by sep_frame; exact Entails.rfl) ?_
      sym_open_inv as ⟨dh4Ptr, hdh4_ne, hdh4_bnd⟩; have _ := hdh4_ne; have _ := hdh4_bnd
      have h1600_44 : ptsToU64 ((rb0.sp - 7408#64) + 0x1600#64) .full 0#64 = (ptsTo ((rb0.sp - 7408#64) + 0x1600#64) .full (leBytes32 0#32) ∗ ptsTo ((rb0.sp - 7408#64) + 0x1604#64) .full (leBytes32 0#32)) := by
        simpa only [BitVec.add_assoc, BitVec.reduceAdd] using ptsTo_u64_split44 ((rb0.sp - 7408#64) + 0x1600#64) 0#64 0#32 (by decide)
      sep_rw [Entails.of_eq h1600_44]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0xb24; sym_bind_regs rM4
      have hl4len : dh4.length = 32 := List.Vector.toList_length _
      have _ : rM4.x0.toNat + (BitVec.ofNat 64 dh4.length).toNat ≤ 2 ^ 64 := by rw [hl4len]; change rM4.x0.toNat + 32 ≤ 2 ^ 64; dsimp only [rM4]; bv_omega
      have _ : rM4.x1.toNat + (BitVec.ofNat 64 dh4.length).toNat ≤ 2 ^ 64 := by rw [hl4len]; change rM4.x1.toNat + 32 ≤ 2 ^ 64; dsimp only [rM4]; omega
      have _ : dh4.length = (BitVec.ofNat 64 dh4.length).toNat := by rw [hl4len]; rfl
      rw [regs_eq_of_fields rM4 { rM4 with x2 := BitVec.ofNat 64 dh4.length } (h2 := by rw [hl4len])]
      (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_call (hrm_memcpy_uninit_ok .full dh4 hpl (hsInit_ctx_hrm hctx)); have hcsM4 := ‹CalleeSavedPreserved _ _›
      (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0xb3c
      refine reaches_forget_ptsTo_len dh4Ptr 32 (bs := dh4) hl4len (by sep_frame; exact Entails.rfl) ?_
      have hpa5_ge : pa4 - 207872 ≤ pa4 - mallocPhysCost 32 := Nat.sub_le_sub_left (mallocPhysCost_le_of_le_1600 (by decide)) pa4
      have hsa5_ge : sa4 - 32 ≤ sa4 - mallocSlotsCost 32 := Nat.sub_le_sub_left (mallocSlotsCost_le_32 32) sa4
      generalize hpa5_eq : pa4 - mallocPhysCost 32 = pa5 at hpa5_ge ⊢; generalize hsa5_eq : sa4 - mallocSlotsCost 32 = sa5 at hsa5_ge ⊢
      clear hpa5_eq hsa5_eq; (apply reaches_clean_ctx ctx; (case h => infer_instance))
      sym_call (dealloc_no_refund_in_hrm_ctx m dh4Ptr 32 pa5 sa5 hpl hs.runtimeCtx hm); have hcsD4 := ‹CalleeSavedPreserved _ _›
      (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0xb68; sym_bind_regs rOut
      sep_rw [Entails.of_eq h1600_44.symm]
      refine reaches_forget_1600 (p := (rb0.sp - 7408#64) + 0x1600#64) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_apply_sub hopk_back (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_privKey (by sep_frame; exact Entails.rfl) ?_
      sep_rw [Entails.of_eq (ptsTo_append_len secBuf (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3) dh4 128 (by simp [dh1, dh2, dh3]) (by simp [hl4len]))]
      have hd_ev : dhStageEval ourIdSk baseKp bundle = some (dh1, dh2, dh3, some dh4) := by
        dsimp only [dhStageEval]; rw [hdh1, hdh2, hdh3, hopk]; simp only [Bool.false_eq_true, ↓reduceIte]
        change (if (dh4 == List.replicate 32 0#8) = true then none else some (dh1, dh2, dh3, some dh4)) = _; rw [hdh4]; rfl
      have hl160 : (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3 ++ (some dh4).getD []).length = 160 := by simp [dh1, dh2, dh3, dh4]
      refine Reaches.mono_pre ?_ (hok (some dh4) pa5 sa5 rOut hd_ev (Or.inr hl160) hpa5_ge hsa5_ge rfl rfl rfl rfl rfl rfl rfl (simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs hsimd hcs4) hcsM4) hcsD4))
      rw [hl160]; simp only [Option.getD, Nat.reduceSub]; sep_perm
    · refine reaches_apply_sub (curveAgr_err_open m.Heap m.Block pa4 sa4 ((rb0.sp - 7408#64) + 0x1600#64) baseKp.privateKey opkPk hdh4) (by sep_frame; exact Entails.rfl) ?_
      sym_open_inv as ⟨w1, w2, hw1⟩; sym_bind_regs rErr4
      refine reaches_apply_sub hopk_back (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_privKey (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_ptsTo_len secBuf 128 (bs := List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3) (by simp [dh1, dh2, dh3]) (by sep_frame; exact Entails.rfl) ?_
      have h192 := ptsToUninit_eq_segments (base := secBuf) [128, 32, 32] (by decide)
      dsimp only [UninitSegments, listNatSum] at h192; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h192
      refine reaches_apply_sub (Entails.of_eq h192.symm) (by sep_frame; exact Entails.rfl) ?_
      have hdn : dhStageEval ourIdSk baseKp bundle = none := by
        dsimp only [dhStageEval]; rw [hdh1, hdh2, hdh3, hopk]; simp only [Bool.false_eq_true, ↓reduceIte]
        change (if (dh4 == List.replicate 32 0#8) = true then none else some (dh1, dh2, dh3, some dh4)) = none; rw [hdh4]; rfl
      exact Reaches.mono_pre (by simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
        (dh4_err_a90 (rb0 := rb0) (r := rErr4) (rem := rem) (w2 := w2) sretPtr secBuf hctx hsp0 hf_le hw1 rfl rfl rfl (simdCsEq_of_cs hsimd hcs4)
          fun rE h1 h2 h3 h4 h5 h6 h7 => reaches_mono_pre' (herr_k w1 w2 rE hdn h1 h2 h3 h4 h5 h6 h7) (by sep_perm))

end DhInternals

/-! ## 3. Combined Step 2 (`+0x075c..+0x0b68`): `secBuf` + `dh1..dh4` -/

set_option maxHeartbeats 400000 in
theorem initiate_step_75c_to_b68 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP abortPre Frame Out : SepProp} {rb0 r5 : MachineRegs} {rem pa2 sa2 : Nat}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair)
    (bundle : PreKeyBundleData) (selfS : Bool)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 4352 + m.mallocStackNeed + m.freeStackNeed ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hkpk_len : bundle.kyberPreKeyPublicRaw.length = 1568)
    (hpa2 : 1039360 ≤ pa2) (hsa2 : 160 ≤ sa2)
    (hsp : r5.sp = rb0.sp - 7408#64) (hx19 : r5.x19 = sretPtr)
    (hx20 : r5.x20 = (rb0.sp - 7408#64) + 0x348#64) (hx21 : r5.x21 = (rb0.sp - 7408#64) + 0x388#64)
    (hx22 : r5.x22 = (rb0.sp - 7408#64) + 0x408#64) (hx23 : r5.x23 = (rb0.sp - 7408#64) + 0x80#64)
    (hx24 : r5.x24 = (rb0.sp - 7408#64) + 0x3e8#64) (hx29 : r5.x29 = (rb0.sp - 7408#64) + 0x1c90#64)
    (hsimd : SimdCsEq rb0 r5)
    (herr : dhStageEval ourIdSk baseKp bundle = none → ∀ pa' sa',
      pa2 - 1039360 ≤ pa' → sa2 - 160 ≤ sa' →
      PollReadyUnitResultOwn m.Block sretPtr false ∗ m.Heap pa' sa' ∗ Frame ⊢ Out)
    (hok : ∀ dh1 dh2 dh3 dh4Opt (secBuf : BitVec 64) pa3 sa3 (r7 : MachineRegs),
      let spF := rb0.sp - 7408#64
      let secPrefix := List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3 ++ dh4Opt.getD []
      dhStageEval ourIdSk baseKp bundle = some (dh1, dh2, dh3, dh4Opt) →
      (secPrefix.length = 128 ∨ secPrefix.length = 160) →
      secBuf ≠ 0#64 → secBuf.toNat + 192 ≤ 2 ^ 64 →
      pa2 - 1039360 ≤ pa3 → sa2 - 160 ≤ sa3 →
      r7.sp = spF → r7.x19 = sretPtr → r7.x20 = spF + 0x348#64 → r7.x21 = spF + 0x388#64 →
      r7.x22 = spF + 0x408#64 → r7.x23 = spF + 0x80#64 → r7.x29 = spF + 0x1c90#64 → SimdCsEq rb0 r7 →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0xb68#64)
        (ctx ∗ regsOwn r7 ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗
          ptsToUninit spF 0x78 ∗ ptsToU64 (spF + 0x78#64) .full (spF + 0x3c8#64) ∗
          InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
          SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗
          InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
          InitiateWakerSlots pl spF ∗ ptsToUninit (spF + 0x5f0#64) 0x1670 ∗
          ptsTo (spF + 0x1c60#64) .full (leBytes64 192#64 ++ leBytes64 secBuf) ∗
          ptsToU64 (spF + 0x1c70#64) .full (BitVec.ofNat 64 secPrefix.length) ∗
          ptsToUninit (spF + 0x1c78#64) 0x18 ∗ SavedRegs96 (spF + 0x1c90#64) rb0 ∗
          ptsTo secBuf .full secPrefix ∗
          ptsToUninit (secBuf + BitVec.ofNat 64 secPrefix.length) (192 - secPrefix.length) ∗
          m.Block secBuf 192 ∗ m.Heap pa3 sa3 ∗ Frame)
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
  have _ := hsInit_ctx_code hctx; have _ := hpl.no_veneers handshakeInitiateAtom.id 0x75c
  have _ := hpl.no_veneers handshakeInitiateAtom.id 0x768; have _ := hrem
  have hrem128 : 128 + m.freeStackNeed ≤ rem := by omega
  have hc192 : mallocPhysCost 192 ≤ 207872 ∧ mallocSlotsCost 192 ≤ 32 := ⟨by decide, by decide⟩; intro spF
  have h5f0_sp := ptsToUninit_eq_segments (base := spF + 0x5f0#64) [0x3b0, 16, 16, 0xc40, 24, 0x648, 16, 8, 0x18] (by decide)
  dsimp only [UninitSegments, listNatSum] at h5f0_sp; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h5f0_sp
  sep_rw [Entails.of_eq h5f0_sp]
  refine reaches_apply_sub (params75c_dh_lens m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS) (by sep_frame; exact Entails.rfl) ?_
  rw [regs_eq_of_fields r5 { r5 with sp := spF, x19 := sretPtr, x20 := spF + 0x348#64, x21 := spF + 0x388#64, x22 := spF + 0x408#64, x23 := spF + 0x80#64, x24 := spF + 0x3e8#64, x29 := spF + 0x1c90#64 }
    (h19 := hx19) (h20 := hx20) (h21 := hx21) (h22 := hx22) (h23 := hx23) (h24 := hx24) (h29 := hx29) (hsp := hsp)]
  dsimp only [spF]; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (rust_no_alloc_shim_in_runtime_ctx hpl.runtime hs.runtimeCtx); have hcsS := ‹CalleeSavedPreserved _ _›
  (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x768; sym_bind_regs rReq
  rw [regs_eq_of_fields rReq { rReq with x0 := 192#64, x1 := 1#64 } (h0 := rfl) (h1 := rfl)]
  have hpa192 : mallocPhysCost (192#64 : BitVec 64).toNat ≤ pa2 := by change mallocPhysCost 192 ≤ pa2; omega
  have hsa192 : mallocSlotsCost (192#64 : BitVec 64).toNat ≤ sa2 := by change mallocSlotsCost 192 ≤ sa2; omega
  have hpure_al : 1 ≤ (192#64 : BitVec 64).toNat ∧ (192#64 : BitVec 64).toNat ≤ MAX_MALLOC_REQ ∧
      (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ (192#64 : BitVec 64).toNat ∧
      mallocPhysCost (192#64 : BitVec 64).toNat ≤ pa2 ∧ mallocSlotsCost (192#64 : BitVec 64).toNat ≤ sa2 :=
    ⟨by decide, by decide, by decide, by decide, hpa192, hsa192⟩
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (rust_alloc_in_runtime_ctx m pa2 sa2 hpl.runtime hs.runtimeCtx hm); have hcsA := ‹CalleeSavedPreserved _ _›
  sym_open_inv as ⟨hsec_ne, _, _, hsec_bnd0⟩
  have hsec_bnd : _ + 192 ≤ 2 ^ 64 := Nat.add_le_add_right hsec_bnd0 192
  (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_branch hsz
  · exact False.elim (hsec_ne (beq_iff_eq.mp hsz))
  · sym_bind_regs rAl; let secBuf := rAl.x0
    have hsec_sp := ptsToUninit_eq_segments (base := secBuf) [32, 32, 32, 96] (by decide)
    dsimp only [UninitSegments, listNatSum] at hsec_sp; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsec_sp
    sep_rw [Entails.of_eq hsec_sp]; sym_steps to 0x7a0; sym_bind_regs rA0
    have hff : ∀ v : BitVec 128, v = BitVec.allOnes 128 → leBytes128 v ++ leBytes128 v = List.replicate 32 0xff#8 := by rintro _ rfl; decide
    rw [hff _ (by decide)]
    have hpaA_ge : pa2 - 207872 ≤ pa2 - mallocPhysCost 192 := Nat.sub_le_sub_left hc192.1 pa2
    have hsaA_ge : sa2 - 32 ≤ sa2 - mallocSlotsCost 192 := Nat.sub_le_sub_left hc192.2 sa2
    generalize hpaA_eq : pa2 - mallocPhysCost 192 = paA at hpaA_ge ⊢
    generalize hsaA_eq : sa2 - mallocSlotsCost 192 = saA at hsaA_ge ⊢
    clear hc192 hpure_al hpaA_eq hsaA_eq
    let KeepShared := ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x78 ∗
      InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
      SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗
      ((PrivateKeyAt (spF + 0x368#64) .full ourIdSk ∗ PrivateKeyAt (spF + 0x3a8#64) .full baseKp.privateKey ∗
          PublicKeyAt (spF + 0x3c8#64) .full bundle.identityKey.publicKey ∗
          PublicKeyAt (spF + 0x3e8#64) .full bundle.signedPreKeyPublic ∗ OptPublicKeyAt (spF + 0x438#64) .full bundle.preKeyPublic) -∗
        InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS) ∗
      InitiateWakerSlots pl spF ∗ ptsToUninit (spF + 0x5f0#64) 0x3b0 ∗
      ptsToUninit (spF + 0x9c0#64) 0xc40 ∗ ptsToUninit (spF + 0x1618#64) 0x648 ∗
      ptsToUninit (spF + 0x1c78#64) 0x18 ∗ SavedRegs96 (spF + 0x1c90#64) rb0 ∗ m.Block secBuf 192 ∗ Frame
    let dh1 := (x25519Ref ourIdSk.bytes bundle.signedPreKeyPublic.bytes).toList
    let dh2 := (x25519Ref baseKp.privateKey.bytes bundle.identityKey.publicKey.bytes).toList
    let dh3 := (x25519Ref baseKp.privateKey.bytes bundle.signedPreKeyPublic.bytes).toList
    refine reaches_mono_pre'
      (initiate_dh1_7a0_to_854 (rb0 := rb0) (rA := rA0) (rem := rem) (paA := paA) (saA := saA)
        (Keep := ptsToU64 (spF + 0x78#64) .full (spF + 0x3c8#64) ∗ PrivateKeyAt (spF + 0x3a8#64) .full baseKp.privateKey ∗
          PublicKeyAt (spF + 0x3c8#64) .full bundle.identityKey.publicKey ∗ OptPublicKeyAt (spF + 0x438#64) .full bundle.preKeyPublic ∗
          ptsToUninit (spF + 0x9a0#64) 16 ∗ ptsToUninit (spF + 0x9b0#64) 16 ∗
          ptsTo (spF + 0x1c60#64) .full (leBytes64 192#64 ++ leBytes64 secBuf) ∗ KeepShared)
        sretPtr secBuf ourIdSk baseKp bundle hpl hctx hm hproto hs hsp0 hf_le hrem hsec_ne hsec_bnd
        (le_sub_of_le (n := 415744) rfl (by omega) hpaA_ge) (le_sub_of_le (n := 64) rfl (by omega) hsaA_ge)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_v8_15 (simdCsEq_of_cs (simdCsEq_of_cs hsimd hcsS) hcsA))
        (fun w1 w2 rE1 hdn h1 h2 h3 h4 h5 h6 h7 =>
          reaches_merge_uninit (spF + 0x9a0#64) 16 16 (by decide)
            (by rw [show (spF + 0x9a0#64) + 16#64 = spF + 0x9b0#64 by rw [BitVec.add_assoc]; rfl]; dsimp only [KeepShared]; sep_frame; exact Entails.rfl)
            (reaches_mono_pre'
              (dh_finish_err_153c (rb := rE1) (pa := paA) (sa := saA) (Frame := Frame)
                sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr secBuf w1 w2 32#64
                ourIk ourIdSk baseKp bundle selfS prev curr hpl hctx hm hs hsp0 hf_le hrem128 hsret_al hsret_48 hkpk_len hsec_ne
                h1 h2 h3 h4 h5 h6 h7 (herr hdn paA saA (sub_mono_l (by decide) hpaA_ge) (sub_mono_l (by decide) hsaA_ge)))
              (by dsimp only [spF, KeepShared]; simp only [Nat.reduceAdd]; sep_perm)))
        (fun paB saB rMid hdh1 hpaB hsaB hm_sp hm_19 hm_20 hm_21 hm_22 hm_23 hm_24 hm_25 hm_26 hm_29 hm_simd =>
          let hpaB_ge := sub_step (n := 415744) rfl hpaA_ge hpaB; let hsaB_ge := sub_step (n := 64) rfl hsaA_ge hsaB
          reaches_mono_pre'
            (initiate_dh2_854_to_964 (rb0 := rb0) (rMid := rMid) (rem := rem) (paB := paB) (saB := saB)
              (Keep := PrivateKeyAt (spF + 0x368#64) .full ourIdSk ∗ PublicKeyAt (spF + 0x3e8#64) .full bundle.signedPreKeyPublic ∗
                OptPublicKeyAt (spF + 0x438#64) .full bundle.preKeyPublic ∗ KeepShared)
              sretPtr secBuf ourIdSk baseKp bundle hpl hctx hm hproto hs hsp0 hf_le hrem
              hdh1 hsec_ne hsec_bnd (le_sub_of_le (n := 623616) rfl (by omega) hpaB_ge) (le_sub_of_le (n := 96) rfl (by omega) hsaB_ge)
              hm_sp hm_19 hm_20 hm_21 hm_22 hm_23 hm_24 hm_25 hm_26 hm_29 hm_simd
              (fun w1 w2 rE hdn h1 h2 h3 h4 h5 h6 h7 =>
                reaches_mono_pre'
                  (dh_finish_err_153c (rb := rE) (pa := paB) (sa := saB) (Frame := Frame)
                    sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr secBuf w1 w2 64#64
                    ourIk ourIdSk baseKp bundle selfS prev curr hpl hctx hm hs hsp0 hf_le hrem128 hsret_al hsret_48 hkpk_len hsec_ne
                    h1 h2 h3 h4 h5 h6 h7 (herr hdn paB saB (sub_mono_l (by decide) hpaB_ge) (sub_mono_l (by decide) hsaB_ge)))
                  (by dsimp only [spF, KeepShared]; sep_perm))
              (fun paC saC r6 hdh2 hpaC hsaC h6_sp h6_19 h6_20 h6_21 h6_22 h6_23 h6_24 h6_25 h6_26 h6_29 h6_simd =>
                let hpaC_ge := sub_step (n := 623616) rfl hpaB_ge hpaC; let hsaC_ge := sub_step (n := 96) rfl hsaB_ge hsaC
                reaches_mono_pre'
                  (initiate_dh3_964_to_a6c (rb0 := rb0) (r6 := r6) (rem := rem) (pa3 := paC) (sa3 := saC)
                    (Keep := ptsToU64 (spF + 0x78#64) .full (spF + 0x3c8#64) ∗ PrivateKeyAt (spF + 0x368#64) .full ourIdSk ∗
                      PrivateKeyAt (spF + 0x3a8#64) .full baseKp.privateKey ∗ PublicKeyAt (spF + 0x3c8#64) .full bundle.identityKey.publicKey ∗
                      OptPublicKeyAt (spF + 0x438#64) .full bundle.preKeyPublic ∗ KeepShared)
                    sretPtr secBuf ourIdSk baseKp bundle hpl hctx hm hproto hs hsp0 hf_le hrem
                    hdh1 hdh2 hsec_ne hsec_bnd (le_sub_of_le (n := 831488) rfl (by omega) hpaC_ge) (le_sub_of_le (n := 128) rfl (by omega) hsaC_ge)
                    h6_sp h6_19 h6_20 h6_21 h6_22 h6_23 h6_24 h6_25 h6_26 h6_29 h6_simd
                    (fun w1 w2 rE3 hdn h1 h2 h3 h4 h5 h6 h7 =>
                      reaches_mono_pre'
                        (dh_finish_err_153c (rb := rE3) (pa := paC) (sa := saC) (Frame := Frame)
                          sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr secBuf w1 w2 96#64
                          ourIk ourIdSk baseKp bundle selfS prev curr hpl hctx hm hs hsp0 hf_le hrem128 hsret_al hsret_48 hkpk_len hsec_ne
                          h1 h2 h3 h4 h5 h6 h7 (herr hdn paC saC (sub_mono_l (by decide) hpaC_ge) (sub_mono_l (by decide) hsaC_ge)))
                        (by dsimp only [spF, KeepShared]; sep_perm))
                    (fun pa4 sa4 rMid4 hdh3 hpa4 hsa4 hm4_sp hm4_19 hm4_20 hm4_21 hm4_22 hm4_23 hm4_26 hm4_29 hm4_simd =>
                      let hpa4_ge := sub_step (n := 831488) rfl hpaC_ge hpa4; let hsa4_ge := sub_step (n := 128) rfl hsaC_ge hsa4
                      reaches_mono_pre'
                        (initiate_dh4_a6c_to_b68 (rb0 := rb0) (rMid := rMid4) (rem := rem) (pa4 := pa4) (sa4 := sa4)
                          (Keep := ptsToU64 (spF + 0x78#64) .full (spF + 0x3c8#64) ∗ PrivateKeyAt (spF + 0x368#64) .full ourIdSk ∗
                            PrivateKeyAt (spF + 0x3a8#64) .full baseKp.privateKey ∗ PublicKeyAt (spF + 0x3c8#64) .full bundle.identityKey.publicKey ∗
                            PublicKeyAt (spF + 0x3e8#64) .full bundle.signedPreKeyPublic ∗ KeepShared)
                          sretPtr secBuf ourIdSk baseKp bundle hpl hctx hm hproto hs hsp0 hf_le hrem
                          hdh1 hdh2 hdh3 hsec_ne hsec_bnd (le_sub_of_le (n := 1039360) rfl hpa2 hpa4_ge) (le_sub_of_le (n := 160) rfl hsa2 hsa4_ge)
                          hm4_sp hm4_19 hm4_20 hm4_21 hm4_22 hm4_23 hm4_26 hm4_29 hm4_simd
                          (fun w1 w2 rE hdn h1 h2 h3 h4 h5 h6 h7 =>
                            reaches_mono_pre'
                              (dh_finish_err_153c (rb := rE) (pa := pa4) (sa := sa4) (Frame := Frame)
                                sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr secBuf w1 w2 128#64
                                ourIk ourIdSk baseKp bundle selfS prev curr hpl hctx hm hs hsp0 hf_le hrem128 hsret_al hsret_48 hkpk_len hsec_ne
                                h1 h2 h3 h4 h5 h6 h7 (herr hdn pa4 sa4 (sub_mono_l (by decide) hpa4_ge) (sub_mono_l (by decide) hsa4_ge)))
                              (by dsimp only [spF, KeepShared]; sep_perm))
                          (fun dh4Opt pa5 sa5 r7 hd_ev hlen hpa5 hsa5 h7_sp h7_19 h7_20 h7_21 h7_22 h7_23 h7_29 h7_simd => by
                            refine reaches_apply_sub (sepImp_mp_swap
                              (PrivateKeyAt (spF + 0x368#64) .full ourIdSk ∗ PrivateKeyAt (spF + 0x3a8#64) .full baseKp.privateKey ∗
                                PublicKeyAt (spF + 0x3c8#64) .full bundle.identityKey.publicKey ∗
                                PublicKeyAt (spF + 0x3e8#64) .full bundle.signedPreKeyPublic ∗ OptPublicKeyAt (spF + 0x438#64) .full bundle.preKeyPublic)
                              (InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS))
                              (by dsimp only [spF, KeepShared]; sep_frame; exact Entails.rfl) ?_
                            have h5f0_1670 := ptsToUninit_eq_segments (base := spF + 0x5f0#64) [0x3b0, 32, 0xc40, 24, 0x648] (by decide)
                            dsimp only [UninitSegments, listNatSum] at h5f0_1670
                            simp only [BitVec.add_assoc, BitVec.reduceAdd] at h5f0_1670
                            refine reaches_apply_sub (Entails.of_eq h5f0_1670.symm) (by sep_frame; exact Entails.rfl) ?_
                            exact reaches_mono_pre'
                              (hok dh1 dh2 dh3 dh4Opt secBuf pa5 sa5 r7 hd_ev hlen hsec_ne hsec_bnd
                                (sub_step (n := 1039360) rfl hpa4_ge hpa5) (sub_step (n := 160) rfl hsa4_ge hsa5)
                                h7_sp h7_19 h7_20 h7_21 h7_22 h7_23 h7_29 h7_simd)
                              (by sep_perm)))
                        (by dsimp only [spF, KeepShared]; sep_perm)))
                  (by dsimp only [spF, KeepShared]; sep_perm)))
            (by dsimp only [spF, KeepShared]; sep_perm))) ?_
    dsimp only [spF, KeepShared]; sep_perm

end LibsignalBinary.Proofs.Cli.HandshakeInitiate2b2
