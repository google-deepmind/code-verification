/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbCommon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbEntry -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.Defs
import LibsignalBinary.Proofs.Spqr.StatesFromPbUtil
import LibsignalBinary.Proofs.Spqr.StatesFromPbOk
import LibsignalBinary.Proofs.Spqr.StatesFromPbSlice
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm1a
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm1d
import GeneratedLean.SpqrAtoms

/-!
# SPQR v1.6.0 `States::from_pb` Arm 1: `KeysSampled` (`StatesFromPbArm1`)

Proves jump-table Arm `1` (`0x0434`, `Some(InnerState::KeysSampled(v))`, 262 arm-local insns) in
`LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbArm1

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Entails MachineRegs emp ptsTo ptsToU64 ptsToUninit regsOwn
  StackBelow Reaches emp_sepConj sepConj_assoc sepConj_mono_right sepExists_sepConj_left
  sepExists_sepConj_right ptsTo_append ptsTo_uninit_of_full ptsToUninit_add)
open Carbon.Pure (readSlice readSlice_length)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (V1State States spqrPolyApi spqrAuthApi
  DECAPSULATION_KEY_SIZE ENCAPSULATION_KEY_SIZE)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (ChunkedKeysSampledPBOwn OptUnchunkedHeaderSentPBOwn
  UnchunkedHeaderSentPBOwn)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (statesFromPbAtom SpqrStatesFromPbPlacement
  SpqrStatesFromPbDeps optAllocPhysCost optAllocSlotsCost inlineAuthPhysCost inlineAuthSlotsCost
  leBytes64_length add_ofNat_bound ofNat64_ne_nicheMinus1)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUtil (reaches_bupd_in reaches_rw_in
  reaches_merge_uninit_in open_byteVec_in forget_u64 split_ptsTo128
  cbz_zero_of_lt cbz_ne_zero cmp_bne_ne cmp_bne_eq_of_lt cmn_minus1_beq_iff jump_join)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (optInlineAuthPhys optInlineAuthSlots
  optEncPhys optEncSlots statesFromPbPhysNeed statesFromPbSlotsNeed statesSubStackNeed
  StatesCalleeSavedSlots StatesPostGoal csStatesFrame_step)
open LibsignalBinary.Proofs.Spqr.StatesFromPbOk (leBytes64_word64_readSlice8
  leBytes128_word128_readSlice16 readSlice_adj_append)
open LibsignalBinary.Proofs.Spqr.StatesFromPbEntry (ArmEntryRegs ArmEntryBounds clonedVecBuf_empty)
open LibsignalBinary.Proofs.Spqr.StatesFromPbSlice (shiftStatesAt shiftStatesAt_addr)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm1a (sub0434Atom codeAtomLoaded_sub0434
  merge_pts_off unpack_optPolyEncPB VecProps IteBuf OptAuthHeap open_optProtoAuth_6u64_in
  Arm1Env Arm1AuthEnv arm1_err_10b8 arm1_err_0f30 arm1_err_0ef8)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm1d (MidAuthBase arm1_clone_mk_2108 arm1_alloc_rk_04f4)

/-! ## 1. Entry Copy & Forget Helpers (`0x0434..0x04f0`) -/

private theorem forget_bytes_len (addr : BitVec 64) (bs : List (BitVec 8)) (n : Nat)
    (h : bs.length = n) :
    ptsTo addr .full bs ⊢ |==> ptsToUninit addr n := by
  rw [← h]; exact ptsTo_uninit_of_full addr bs

private theorem split_580_10q (p : BitVec 64) :
    ptsToUninit p 0xa0 =
      (ptsToUninit p 16 ∗ ptsToUninit (p + 0x10#64) 16 ∗ ptsToUninit (p + 0x20#64) 16 ∗
        ptsToUninit (p + 0x30#64) 16 ∗ ptsToUninit (p + 0x40#64) 16 ∗ ptsToUninit (p + 0x50#64) 16 ∗
        ptsToUninit (p + 0x60#64) 16 ∗ ptsToUninit (p + 0x70#64) 16 ∗ ptsToUninit (p + 0x80#64) 16 ∗
        ptsToUninit (p + 0x90#64) 16) := by
  rw [ptsToUninit_add (addr := p) (m := 16) (n := 0x90) (by decide),
    ptsToUninit_add (addr := p + 16#64) (m := 16) (n := 0x80) (by decide),
    ptsToUninit_add (addr := (p + 16#64) + 16#64) (m := 16) (n := 0x70) (by decide),
    ptsToUninit_add (addr := ((p + 16#64) + 16#64) + 16#64) (m := 16) (n := 0x60) (by decide),
    ptsToUninit_add (addr := (((p + 16#64) + 16#64) + 16#64) + 16#64) (m := 16) (n := 0x50) (by decide),
    ptsToUninit_add (addr := ((((p + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) (m := 16) (n := 0x40) (by decide),
    ptsToUninit_add (addr := (((((p + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) (m := 16) (n := 0x30) (by decide),
    ptsToUninit_add (addr := ((((((p + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) (m := 16) (n := 0x20) (by decide),
    ptsToUninit_add (addr := (((((((p + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) (m := 16) (n := 0x10) (by decide)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]

private theorem split_sp0_some (sp0 : BitVec 64) :
    ptsToUninit sp0 0x580 =
      (ptsToUninit sp0 0x78 ∗ ptsToUninit (sp0 + 0x78#64) 8 ∗
        ptsToUninit (sp0 + 0x80#64) 0x50 ∗ ptsToUninit (sp0 + 0xd0#64) 8 ∗
        ptsToUninit (sp0 + 0xd8#64) 8 ∗ ptsToUninit (sp0 + 0xe0#64) 8 ∗
        ptsToUninit (sp0 + 0xe8#64) 8 ∗ ptsToUninit (sp0 + 0xf0#64) 8 ∗
        ptsToUninit (sp0 + 0xf8#64) 8 ∗ ptsToUninit (sp0 + 0x100#64) 0x480) := by
  rw [ptsToUninit_add (addr := sp0) (m := 0x78) (n := 0x508) (by decide),
    ptsToUninit_add (addr := sp0 + 0x78#64) (m := 8) (n := 0x500) (by decide),
    ptsToUninit_add (addr := (sp0 + 0x78#64) + 8#64) (m := 0x50) (n := 0x4b0) (by decide),
    ptsToUninit_add (addr := ((sp0 + 0x78#64) + 8#64) + 0x50#64) (m := 8) (n := 0x4a8) (by decide),
    ptsToUninit_add (addr := (((sp0 + 0x78#64) + 8#64) + 0x50#64) + 8#64) (m := 8) (n := 0x4a0) (by decide),
    ptsToUninit_add (addr := ((((sp0 + 0x78#64) + 8#64) + 0x50#64) + 8#64) + 8#64) (m := 8) (n := 0x498) (by decide),
    ptsToUninit_add (addr := (((((sp0 + 0x78#64) + 8#64) + 0x50#64) + 8#64) + 8#64) + 8#64) (m := 8) (n := 0x490) (by decide),
    ptsToUninit_add (addr := ((((((sp0 + 0x78#64) + 8#64) + 0x50#64) + 8#64) + 8#64) + 8#64) + 8#64) (m := 8) (n := 0x488) (by decide),
    ptsToUninit_add (addr := (((((((sp0 + 0x78#64) + 8#64) + 0x50#64) + 8#64) + 8#64) + 8#64) + 8#64) + 8#64) (m := 8) (n := 0x480) (by decide)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]

private theorem merge_3q_48 (sp0 : BitVec 64) (src48 : List (BitVec 8)) (h48 : src48.length = 48) :
    (ptsTo (sp0 + 0x5f0#64) .full (leBytes128 (word128OfBytesLE (readSlice src48 0 16) 0)) ∗
      ptsTo (sp0 + 0x600#64) .full (leBytes128 (word128OfBytesLE (readSlice src48 16 16) 0)) ∗
      ptsTo (sp0 + 0x610#64) .full (leBytes128 (word128OfBytesLE (readSlice src48 32 16) 0))) =
    ptsTo (sp0 + 0x5f0#64) .full src48 := by
  have h0 : (readSlice src48 0 16).length = 16 := readSlice_length (by omega)
  have h16 : (readSlice src48 16 16).length = 16 := readSlice_length (by omega)
  have h32 : (readSlice src48 32 16).length = 16 := readSlice_length (by omega)
  rw [leBytes128_word128_readSlice16 src48 0 (by omega),
    leBytes128_word128_readSlice16 src48 16 (by omega),
    leBytes128_word128_readSlice16 src48 32 (by omega), ← sepConj_assoc,
    merge_pts_off (base := sp0) (o1 := 0x5f0) (o2 := 0x600) (n1 := 16) (n2 := 16) _ _ h0 h16,
    merge_pts_off (base := sp0) (o1 := 0x5f0) (o2 := 0x610) (n1 := 32) (n2 := 16) _ _ (by simp [h0, h16]) h32,
    readSlice_adj_append src48 0 16 16 (by omega), readSlice_adj_append src48 0 32 16 (by omega)]
  unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq h48)]

private theorem pack_pb7q (pbPtr : BitVec 64)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 : BitVec 64) :
    (ptsToU64 (pbPtr + 0x08#64) .full w0 ∗ ptsToU64 (pbPtr + 0x10#64) .full w1 ∗
      ptsToU64 (pbPtr + 0x18#64) .full w2 ∗ ptsToU64 (pbPtr + 0x20#64) .full w3 ∗
      ptsToU64 (pbPtr + 0x28#64) .full w4 ∗ ptsToU64 (pbPtr + 0x30#64) .full w5 ∗
      ptsToU64 (pbPtr + 0x38#64) .full w6 ∗ ptsToU64 (pbPtr + 0x40#64) .full w7 ∗
      ptsToU64 (pbPtr + 0x48#64) .full w8 ∗ ptsToU64 (pbPtr + 0x50#64) .full w9 ∗
      ptsToU64 (pbPtr + 0x58#64) .full w10 ∗ ptsToU64 (pbPtr + 0x60#64) .full w11 ∗
      ptsToU64 (pbPtr + 0x68#64) .full w12 ∗ ptsToU64 (pbPtr + 0x70#64) .full w13) =
    (ptsTo (pbPtr + 0x08#64) .full (leBytes128 (w1 ++ w0)) ∗
      ptsTo (pbPtr + 0x18#64) .full (leBytes128 (w3 ++ w2)) ∗
      ptsTo (pbPtr + 0x28#64) .full (leBytes128 (w5 ++ w4)) ∗
      ptsTo (pbPtr + 0x38#64) .full (leBytes128 (w7 ++ w6)) ∗
      ptsTo (pbPtr + 0x48#64) .full (leBytes128 (w9 ++ w8)) ∗
      ptsTo (pbPtr + 0x58#64) .full (leBytes128 (w11 ++ w10)) ∗
      ptsTo (pbPtr + 0x68#64) .full (leBytes128 (w13 ++ w12))) := by
  simp only [split_ptsTo128, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, sepConj_assoc]

private theorem forget_pb7q (pbPtr : BitVec 64) (q0 q1 q2 q3 q4 q5 q6 : BitVec 128) :
    (ptsToUninit pbPtr 8 ∗ ptsTo (pbPtr + 0x08#64) .full (leBytes128 q0) ∗
      ptsTo (pbPtr + 0x18#64) .full (leBytes128 q1) ∗ ptsTo (pbPtr + 0x28#64) .full (leBytes128 q2) ∗
      ptsTo (pbPtr + 0x38#64) .full (leBytes128 q3) ∗ ptsTo (pbPtr + 0x48#64) .full (leBytes128 q4) ∗
      ptsTo (pbPtr + 0x58#64) .full (leBytes128 q5) ∗ ptsTo (pbPtr + 0x68#64) .full (leBytes128 q6)) ⊢
      |==> ptsToUninit pbPtr 0x78 := by
  have hm : (ptsTo (pbPtr + 0x08#64) .full (leBytes128 q0) ∗
      ptsTo (pbPtr + 0x18#64) .full (leBytes128 q1) ∗ ptsTo (pbPtr + 0x28#64) .full (leBytes128 q2) ∗
      ptsTo (pbPtr + 0x38#64) .full (leBytes128 q3) ∗ ptsTo (pbPtr + 0x48#64) .full (leBytes128 q4) ∗
      ptsTo (pbPtr + 0x58#64) .full (leBytes128 q5) ∗ ptsTo (pbPtr + 0x68#64) .full (leBytes128 q6)) ⊢
      |==> ptsToUninit (pbPtr + 0x08#64) 0x70 := by
    simp only [← sepConj_assoc]
    rw [merge_pts_off (base := pbPtr) (o1 := 0x08) (o2 := 0x18) (n1 := 16) (n2 := 16) _ _ (by simp) (by simp),
      merge_pts_off (base := pbPtr) (o1 := 0x08) (o2 := 0x28) (n1 := 32) (n2 := 16) _ _ (by simp) (by simp),
      merge_pts_off (base := pbPtr) (o1 := 0x08) (o2 := 0x38) (n1 := 48) (n2 := 16) _ _ (by simp) (by simp),
      merge_pts_off (base := pbPtr) (o1 := 0x08) (o2 := 0x48) (n1 := 64) (n2 := 16) _ _ (by simp) (by simp),
      merge_pts_off (base := pbPtr) (o1 := 0x08) (o2 := 0x58) (n1 := 80) (n2 := 16) _ _ (by simp) (by simp),
      merge_pts_off (base := pbPtr) (o1 := 0x08) (o2 := 0x68) (n1 := 96) (n2 := 16) _ _ (by simp) (by simp)]
    exact forget_bytes_len (pbPtr + 0x08#64) _ 0x70 (by simp)
  refine Entails.trans (sepConj_mono_right _ hm) ?_
  rw [ptsToUninit_add (addr := pbPtr) (m := 8) (n := 0x70) (by decide)]
  exact Carbon.bupd_frame_l _ _

private theorem forget_13u64_580 (sp0 : BitVec 64)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 : BitVec 64) :
    (ptsToU64 (sp0 + 0x580#64) .full w0 ∗ ptsToU64 (sp0 + 0x588#64) .full w1 ∗
      ptsToU64 (sp0 + 0x590#64) .full w2 ∗ ptsToU64 (sp0 + 0x598#64) .full w3 ∗
      ptsToU64 (sp0 + 0x5a0#64) .full w4 ∗ ptsToU64 (sp0 + 0x5a8#64) .full w5 ∗
      ptsToU64 (sp0 + 0x5b0#64) .full w6 ∗ ptsToU64 (sp0 + 0x5b8#64) .full w7 ∗
      ptsToU64 (sp0 + 0x5c0#64) .full w8 ∗ ptsToU64 (sp0 + 0x5c8#64) .full w9 ∗
      ptsToU64 (sp0 + 0x5d0#64) .full w10 ∗ ptsToU64 (sp0 + 0x5d8#64) .full w11 ∗
      ptsToU64 (sp0 + 0x5e0#64) .full w12) ⊢
      |==> ptsToUninit (sp0 + 0x580#64) 0x68 := by
  dsimp only [ptsToU64]; simp only [← sepConj_assoc]
  rw [merge_pts_off (base := sp0) (o1 := 0x580) (o2 := 0x588) (n1 := 8) (n2 := 8) _ _ (leBytes64_length _) (leBytes64_length _),
    merge_pts_off (base := sp0) (o1 := 0x580) (o2 := 0x590) (n1 := 16) (n2 := 8) _ _ (by simp) (leBytes64_length _),
    merge_pts_off (base := sp0) (o1 := 0x580) (o2 := 0x598) (n1 := 24) (n2 := 8) _ _ (by simp) (leBytes64_length _),
    merge_pts_off (base := sp0) (o1 := 0x580) (o2 := 0x5a0) (n1 := 32) (n2 := 8) _ _ (by simp) (leBytes64_length _),
    merge_pts_off (base := sp0) (o1 := 0x580) (o2 := 0x5a8) (n1 := 40) (n2 := 8) _ _ (by simp) (leBytes64_length _),
    merge_pts_off (base := sp0) (o1 := 0x580) (o2 := 0x5b0) (n1 := 48) (n2 := 8) _ _ (by simp) (leBytes64_length _),
    merge_pts_off (base := sp0) (o1 := 0x580) (o2 := 0x5b8) (n1 := 56) (n2 := 8) _ _ (by simp) (leBytes64_length _),
    merge_pts_off (base := sp0) (o1 := 0x580) (o2 := 0x5c0) (n1 := 64) (n2 := 8) _ _ (by simp) (leBytes64_length _),
    merge_pts_off (base := sp0) (o1 := 0x580) (o2 := 0x5c8) (n1 := 72) (n2 := 8) _ _ (by simp) (leBytes64_length _),
    merge_pts_off (base := sp0) (o1 := 0x580) (o2 := 0x5d0) (n1 := 80) (n2 := 8) _ _ (by simp) (leBytes64_length _),
    merge_pts_off (base := sp0) (o1 := 0x580) (o2 := 0x5d8) (n1 := 88) (n2 := 8) _ _ (by simp) (leBytes64_length _),
    merge_pts_off (base := sp0) (o1 := 0x580) (o2 := 0x5e0) (n1 := 96) (n2 := 8) _ _ (by simp) (leBytes64_length _)]
  exact forget_bytes_len (sp0 + 0x580#64) _ 0x68 (by simp)

private theorem forget_pre_auth_err_in {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb : MachineRegs} {P R : SepProp} {post : BitVec 64 → SepProp}
    (sp0 pbPtr wd8 wf8 : BitVec 64) (src48 : List (BitVec 8)) (h48 : src48.length = 48)
    (hperm : P ⊢ (ptsToUninit sp0 0x78 ∗ ptsToUninit (sp0 + 0x78#64) 8 ∗ ptsToUninit (sp0 + 0x80#64) 0x50 ∗
      ptsToUninit (sp0 + 0xd0#64) 8 ∗ ptsToU64 (sp0 + 0xd8#64) .full wd8 ∗
      ptsToUninit (sp0 + 0xe0#64) 8 ∗ ptsToUninit (sp0 + 0xf0#64) 8 ∗
      ptsToU64 (sp0 + 0xf8#64) .full wf8 ∗ ptsToUninit (sp0 + 0x100#64) 0x480 ∗
      ptsToUninit (sp0 + 0x580#64) 0x68 ∗ ptsToUninit pbPtr 0x78 ∗
      ptsTo (pbPtr + 0x78#64) .full src48 ∗ ptsToUninit (pbPtr + 0xa8#64) 56) ∗ R)
    (hk : Reaches onExit pc
      (ctx ∗ regsOwn rb ∗ (ptsToUninit sp0 0xe8 ∗ ptsToUninit (sp0 + 0xf0#64) 0x4f8 ∗
        ptsToUninit pbPtr 0xe0) ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ P) post := by
  have h3 := forget_bytes_len (pbPtr + 0x78#64) src48 0x30 h48
  refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ hperm)) ?_
  refine reaches_bupd_in (forget_u64 (sp0 + 0xd8#64) wd8) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_in (forget_u64 (sp0 + 0xf8#64) wf8) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_in h3 (by sep_frame; exact Entails.rfl) ?_
  have hm : (ptsToUninit sp0 0x78 ∗ ptsToUninit (sp0 + 0x78#64) 8 ∗ ptsToUninit (sp0 + 0x80#64) 0x50 ∗
      ptsToUninit (sp0 + 0xd0#64) 8 ∗ ptsToUninit (sp0 + 0xd8#64) 8 ∗ ptsToUninit (sp0 + 0xe0#64) 8 ∗
      ptsToUninit (sp0 + 0xf0#64) 8 ∗ ptsToUninit (sp0 + 0xf8#64) 8 ∗ ptsToUninit (sp0 + 0x100#64) 0x480 ∗
      ptsToUninit (sp0 + 0x580#64) 0x68 ∗ ptsToUninit pbPtr 0x78 ∗
      ptsToUninit (pbPtr + 0x78#64) 0x30 ∗ ptsToUninit (pbPtr + 0xa8#64) 56) =
      (ptsToUninit sp0 0xe8 ∗ ptsToUninit (sp0 + 0xf0#64) 0x4f8 ∗ ptsToUninit pbPtr 0xe0) := by
    rw [ptsToUninit_add (addr := sp0) (m := 0x78) (n := 0x70) (by decide),
      ptsToUninit_add (addr := sp0 + 0x78#64) (m := 8) (n := 0x68) (by decide),
      ptsToUninit_add (addr := (sp0 + 0x78#64) + 8#64) (m := 0x50) (n := 0x18) (by decide),
      ptsToUninit_add (addr := ((sp0 + 0x78#64) + 8#64) + 0x50#64) (m := 8) (n := 0x10) (by decide),
      ptsToUninit_add (addr := (((sp0 + 0x78#64) + 8#64) + 0x50#64) + 8#64) (m := 8) (n := 8) (by decide),
      ptsToUninit_add (addr := sp0 + 0xf0#64) (m := 8) (n := 0x4f0) (by decide),
      ptsToUninit_add (addr := (sp0 + 0xf0#64) + 8#64) (m := 8) (n := 0x4e8) (by decide),
      ptsToUninit_add (addr := ((sp0 + 0xf0#64) + 8#64) + 8#64) (m := 0x480) (n := 0x68) (by decide),
      ptsToUninit_add (addr := pbPtr) (m := 0x78) (n := 0x68) (by decide),
      ptsToUninit_add (addr := pbPtr + 0x78#64) (m := 0x30) (n := 56) (by decide)]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, sepConj_assoc]
  exact reaches_rw_in (Entails.of_eq hm) (by sep_frame) hk

/-! ## 2. Top-Level Jump-Table Arm `1` (`exec_arm1_keysSampled`) -/

/-- Jump-table Arm `1` (`0x0434`, `Some(InnerState::KeysSampled(v))`, 262 arm-local insns). -/
theorem exec_arm1_keysSampled {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr : BitVec 64)
    (pb : V1State) (v : V1State.Chunked.KeysSampled)
    (physAvail slotsAvail : Nat)
    (hpl : SpqrStatesFromPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (hr : ArmEntryRegs rb0 rb pbPtr sretPtr)
    (hpb : pb.innerState = some (.keysSampled v)) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x0434#64)
      (ctx ∗ regsOwn rb ∗
        StackBelow (rb0.sp - 0x980#64) (statesSubStackNeed deps) ∗
        ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
        ptsToUninit pbPtr 8 ∗
        ChunkedKeysSampledPBOwn m.Block (pbPtr + 8#64) .full v ∗
        ptsToUninit (pbPtr + 0xa8#64) 56 ∗
        m.Heap physAvail slotsAvail)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  let sp0 := rb0.sp - 0x980#64
  have env : Arm1Env deps rb0 pbPtr sretPtr pb v physAvail slotsAvail := ⟨hpl, hcode, hb, hpb⟩
  have hsp0_16 := hb.sp0_align16; have hsp0_bnd := hb.sp0_bound; have hpb_bnd := hb.hpb_bnd
  have hrb_base : rb = { rb with sp := sp0, x19 := sretPtr, x28 := pbPtr, x29 := sp0 + 0x920#64 } := by
    have hsp := hr.hsp; have hx19 := hr.hx19; have hx28 := hr.hx28; have hx29 := hr.hx29
    cases rb; dsimp only [sp0] at hsp hx19 hx28 hx29 ⊢; rw [hsp, hx19, hx28, hx29]
  conv in regsOwn _ => rw [hrb_base]
  dsimp only [ChunkedKeysSampledPBOwn, sp0] at *
  refine Reaches.mono_pre (show _ ⊢ ⌜(pbPtr + 8#64).toNat + 0xa0 ≤ 2 ^ 64⌝ ∗ _
      by sep_frame; exact Entails.rfl) (Reaches.pure_left fun _ => ?_)
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine reaches_rw_in (unpack_optPolyEncPB m.Block (pbPtr + 0x70#64) v.sendingHdr)
    (by sep_frame; exact Entails.rfl) ?_
  simp only [sepExists_sepConj_left, sepExists_sepConj_right, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine Reaches.exists_left fun wEnc0 => Reaches.exists_left fun src48 => Reaches.mono_pre
    (show _ ⊢ ⌜(pbPtr + 0x70#64).toNat + 0x38 ≤ 2 ^ 64 ∧ src48.length = 48⌝ ∗ _
      by sep_frame; exact Entails.rfl) (Reaches.pure_left fun ⟨_, h48⟩ => ?_)
  have hp08_bnd : (pbPtr + 0x08#64).toNat + 16 ≤ 2 ^ 64 := add_ofNat_bound hpb_bnd (by decide)
  have hp18_bnd : (pbPtr + 0x18#64).toNat + 80 ≤ 2 ^ 64 := add_ofNat_bound hpb_bnd (by decide)
  have hp28_bnd : (pbPtr + 0x28#64).toNat + 16 ≤ 2 ^ 64 := add_ofNat_bound hpb_bnd (by decide)
  have hp38_bnd : (pbPtr + 0x38#64).toNat + 16 ≤ 2 ^ 64 := add_ofNat_bound hpb_bnd (by decide)
  have hp48_bnd : (pbPtr + 0x48#64).toNat + 16 ≤ 2 ^ 64 := add_ofNat_bound hpb_bnd (by decide)
  have hp58_bnd : (pbPtr + 0x58#64).toNat + 16 ≤ 2 ^ 64 := add_ofNat_bound hpb_bnd (by decide)
  have hp68_bnd : (pbPtr + 0x68#64).toNat + 16 ≤ 2 ^ 64 := add_ofNat_bound hpb_bnd (by decide)
  have hp78_bnd : (pbPtr + 0x78#64).toNat + 48 ≤ 2 ^ 64 := add_ofNat_bound hpb_bnd (by decide)
  rw [ptsToUninit_add (addr := rb0.sp - 0x980#64) (m := 0x580) (n := 0x390) (by decide),
    ptsToUninit_add (addr := (rb0.sp - 0x980#64) + 0x580#64) (m := 0xa0) (n := 0x2f0) (by decide),
    split_580_10q ((rb0.sp - 0x980#64) + 0x580#64)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  dsimp only [OptUnchunkedHeaderSentPBOwn]
  rcases huc : v.uc with _ | u
  · simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine Reaches.exists_left fun tail96 => Reaches.mono_pre
      (show _ ⊢ ⌜(pbPtr + 8#64).toNat + 0x68 ≤ 2 ^ 64 ∧ tail96.length = 96⌝ ∗ _
        by sep_frame; exact Entails.rfl) (Reaches.pure_left fun ⟨_, ht96⟩ => ?_)
    set w10 := word64OfBytesLE (readSlice tail96 0 8) 0
    set tMid := readSlice tail96 8 80
    set w68 := word64OfBytesLE (readSlice tail96 88 8) 0
    have htMid : tMid.length = 80 := readSlice_length (by omega)
    have hsplit96 : (ptsToU64 (pbPtr + 8#64) .full vecNoneNicheWord ∗
        ptsTo ((pbPtr + 8#64) + 8#64) .full tail96 ∗
        ptsToU64 (pbPtr + 0x70#64) .full wEnc0) =
      (ptsTo (pbPtr + 8#64) .full (leBytes128 (w10 ++ vecNoneNicheWord)) ∗
        ptsTo (pbPtr + 0x18#64) .full tMid ∗
        ptsTo (pbPtr + 0x68#64) .full (leBytes128 (wEnc0 ++ w68))) := by
      have h96_eq : tail96 = readSlice tail96 0 8 ++ (tMid ++ readSlice tail96 88 8) := by
        dsimp only [tMid]
        rw [readSlice_adj_append tail96 8 80 8 (by omega), readSlice_adj_append tail96 0 8 88 (by omega)]
        unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq ht96)]
      have hl0 : (readSlice tail96 0 8).length = 8 := readSlice_length (by omega)
      have hl88 : (readSlice tail96 88 8).length = 8 := readSlice_length (by omega)
      rw [show (pbPtr + 8#64) + 8#64 = pbPtr + 0x10#64 by rw [BitVec.add_assoc]; rfl]
      conv_lhs => rw [h96_eq]
      rw [ptsTo_append (by simp [hl0, htMid, hl88]), hl0, ptsTo_append (by simp [htMid, hl88]), htMid]
      simp only [split_ptsTo128, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, sepConj_assoc]
      dsimp only [ptsToU64, w10, w68]
      rw [leBytes64_word64_readSlice8 tail96 0 (by omega), leBytes64_word64_readSlice8 tail96 88 (by omega)]
    refine reaches_rw_in (Entails.of_eq hsplit96) (by sep_frame; exact Entails.rfl) ?_
    have hsub : ctx ⊢ CodeAtomLoaded sub0434Atom (shiftStatesAt pl 0x0434#64) :=
      hcode.trans codeAtomLoaded_sub0434
    clear hcode; rw [← shiftStatesAt_addr pl (id := sub0434Atom.id) 0x0434#64 0x0000#64 0x0434#64]
    sym_steps to 0x002c
    rw [split_ptsTo128 ((rb0.sp - 0x980#64) + 0x580#64), split_ptsTo128 ((rb0.sp - 0x980#64) + 0x5e0#64)]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    sym_steps to 0x0c08
    rw [shiftStatesAt_addr pl (id := sub0434Atom.id) 0x0434#64 0x0c08#64 0x103c#64]; clear hsub
    have hcode := env.hcode
    refine reaches_rw_in (Entails.of_eq (merge_3q_48 (rb0.sp - 0x980#64) src48 h48))
      (by sep_frame; exact Entails.rfl) ?_
    have hm_sp :
        (ptsTo ((rb0.sp - 0x980#64) + 0x580#64) .full (leBytes64 vecNoneNicheWord) ∗
          ptsTo ((rb0.sp - 0x980#64) + 0x588#64) .full (leBytes64 w10) ∗
          ptsTo ((rb0.sp - 0x980#64) + 0x590#64) .full (leBytes128 (word128OfBytesLE (readSlice tMid 0 16) 0)) ∗
          ptsTo ((rb0.sp - 0x980#64) + 0x5a0#64) .full (leBytes128 (word128OfBytesLE (readSlice tMid 16 16) 0)) ∗
          ptsTo ((rb0.sp - 0x980#64) + 0x5b0#64) .full (leBytes128 (word128OfBytesLE (readSlice tMid 32 16) 0)) ∗
          ptsTo ((rb0.sp - 0x980#64) + 0x5c0#64) .full (leBytes128 (word128OfBytesLE (readSlice tMid 48 16) 0)) ∗
          ptsTo ((rb0.sp - 0x980#64) + 0x5d0#64) .full (leBytes128 (word128OfBytesLE (readSlice tMid 64 16) 0)) ∗
          ptsTo ((rb0.sp - 0x980#64) + 0x5e0#64) .full (leBytes64 w68)) ⊢
        |==> ptsToUninit ((rb0.sp - 0x980#64) + 0x580#64) 0x68 := by
      simp only [← sepConj_assoc]
      rw [merge_pts_off (o1 := 0x580) (o2 := 0x588) (n1 := 8) (n2 := 8) _ _ (by simp) (by simp),
        merge_pts_off (o1 := 0x580) (o2 := 0x590) (n1 := 16) (n2 := 16) _ _ (by simp) (by simp),
        merge_pts_off (o1 := 0x580) (o2 := 0x5a0) (n1 := 32) (n2 := 16) _ _ (by simp) (by simp),
        merge_pts_off (o1 := 0x580) (o2 := 0x5b0) (n1 := 48) (n2 := 16) _ _ (by simp) (by simp),
        merge_pts_off (o1 := 0x580) (o2 := 0x5c0) (n1 := 64) (n2 := 16) _ _ (by simp) (by simp),
        merge_pts_off (o1 := 0x580) (o2 := 0x5d0) (n1 := 80) (n2 := 16) _ _ (by simp) (by simp),
        merge_pts_off (o1 := 0x580) (o2 := 0x5e0) (n1 := 96) (n2 := 8) _ _ (by simp) (by simp)]
      exact forget_bytes_len ((rb0.sp - 0x980#64) + 0x580#64) _ 0x68 (by simp)
    refine reaches_bupd_in hm_sp (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0x580 0x68 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    have hm_pb : (ptsTo (pbPtr + 8#64) .full (leBytes128 (w10 ++ vecNoneNicheWord)) ∗
        ptsTo (pbPtr + 0x18#64) .full tMid ∗
        ptsTo (pbPtr + 0x68#64) .full (leBytes128 (wEnc0 ++ w68)) ∗
        ptsTo (pbPtr + 0x78#64) .full src48) ⊢ |==> ptsToUninit (pbPtr + 8#64) 0xa0 := by
      simp only [← sepConj_assoc]
      rw [merge_pts_off (o1 := 0x08) (o2 := 0x18) (n1 := 16) (n2 := 80) _ _ (by simp) htMid,
        merge_pts_off (o1 := 0x08) (o2 := 0x68) (n1 := 96) (n2 := 16) _ _ (by simp [htMid]) (by simp),
        merge_pts_off (o1 := 0x08) (o2 := 0x78) (n1 := 112) (n2 := 48) _ _ (by simp [htMid]) h48]
      exact forget_bytes_len (pbPtr + 8#64) _ 0xa0 (by simp [htMid, h48])
    refine reaches_bupd_in hm_pb (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in pbPtr 8 0xa0 (by decide) (by sep_frame; exact Entails.rfl) ?_
    simp only [Nat.reduceAdd]
    refine reaches_merge_uninit_in pbPtr 0xa8 56 (by decide) (by sep_frame; exact Entails.rfl) ?_
    simp only [Nat.reduceAdd]
    sym_steps to 0x10b8
    have herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode) := by
      simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled.from_pb,
        huc, Bind.bind, Except.bind, Functor.map, Except.map]
    exact jump_join (arm1_err_10b8 env _ wEnc0 src48 physAvail slotsAvail herr h48 rfl
        (csStatesFrame_step hr.csF _) rfl rfl rfl (by omega) (by omega)) (by sep_perm)
  · dsimp only [UnchunkedHeaderSentPBOwn]
    refine Reaches.mono_pre (show _ ⊢ ⌜(pbPtr + 8#64).toNat + 0x68 ≤ 2 ^ 64⌝ ∗ _
        by sep_frame; exact Entails.rfl) (Reaches.pure_left fun _ => ?_)
    refine open_byteVec_in m (pbPtr + 8#64) u.ek (by sep_frame; exact Entails.rfl)
      fun capEk ptrEk _ hek_le hcek63 hpek_ne hpek_bnd => ?_
    refine open_byteVec_in m ((pbPtr + 8#64) + 0x18#64) u.dk (by sep_frame; exact Entails.rfl)
      fun capDk ptrDk _ hdk_le hcdk63 hpdk_ne hpdk_bnd => ?_
    have vek : VecProps ptrEk u.ek capEk := ⟨hek_le, hcek63, hpek_ne, hpek_bnd⟩
    have vdk : VecProps ptrDk u.dk capDk := ⟨hdk_le, hcdk63, hpdk_ne, hpdk_bnd⟩
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    refine open_optProtoAuth_6u64_in m (pbPtr + 0x38#64) u.auth (by sep_frame; exact Entails.rfl)
      fun w0 w1 w2 w3 w4 w5 => ?_
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    refine Reaches.mono_pre (show _ ⊢ ctx ∗ regsOwn { rb with
        sp := rb0.sp - 0x980#64, x19 := sretPtr, x28 := pbPtr,
        x29 := (rb0.sp - 0x980#64) + 0x920#64 } ∗ _ by sep_frame; exact Entails.rfl) ?_
    refine reaches_rw_in (Entails.of_eq (pack_pb7q pbPtr (BitVec.ofNat 64 capEk) ptrEk
        (BitVec.ofNat 64 u.ek.length) (BitVec.ofNat 64 capDk) ptrDk (BitVec.ofNat 64 u.dk.length)
        w0 w1 w2 w3 w4 w5 u.epoch wEnc0)) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_rw_in (Entails.of_eq (split_sp0_some (rb0.sp - 0x980#64)))
      (by sep_frame; exact Entails.rfl) ?_
    have hsub : ctx ⊢ CodeAtomLoaded sub0434Atom (shiftStatesAt pl 0x0434#64) :=
      hcode.trans codeAtomLoaded_sub0434
    clear hcode; rw [← shiftStatesAt_addr pl (id := sub0434Atom.id) 0x0434#64 0x0000#64 0x0434#64]
    sym_steps to 0x002c
    rw [split_ptsTo128 ((rb0.sp - 0x980#64) + 0x580#64)]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    sym_steps to 0x0058; sym_branch hcondUc
    · exfalso; exact ofNat64_ne_nicheMinus1 hcek63 ((cmn_minus1_beq_iff _).mp hcondUc)
    · refine reaches_bupd_in (forget_pb7q pbPtr (ptrEk ++ BitVec.ofNat 64 capEk)
          (BitVec.ofNat 64 capDk ++ BitVec.ofNat 64 u.ek.length)
          (BitVec.ofNat 64 u.dk.length ++ ptrDk) (w1 ++ w0) (w3 ++ w2) (w5 ++ w4)
          (wEnc0 ++ u.epoch)) (by sep_frame; exact Entails.rfl) ?_
      rw [split_ptsTo128 ((rb0.sp - 0x980#64) + 0x590#64),
        split_ptsTo128 ((rb0.sp - 0x980#64) + 0x5a0#64),
        split_ptsTo128 ((rb0.sp - 0x980#64) + 0x5b0#64),
        split_ptsTo128 ((rb0.sp - 0x980#64) + 0x5c0#64),
        split_ptsTo128 ((rb0.sp - 0x980#64) + 0x5d0#64),
        split_ptsTo128 ((rb0.sp - 0x980#64) + 0x5e0#64)]
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
      refine reaches_rw_in (Entails.of_eq (merge_3q_48 (rb0.sp - 0x980#64) src48 h48))
        (by sep_frame; exact Entails.rfl) ?_
      sym_steps to 0x008c; sym_branch hcondDk
      · rw [shiftStatesAt_addr pl (id := sub0434Atom.id) 0x0434#64 0x0ac4#64 0x0ef8#64]; clear hsub
        have hdk_ne : u.dk.length ≠ 2400 := cmp_bne_ne hcondDk
        have herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode) := by
          simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled.from_pb,
            huc, CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.HeaderSent.from_pb,
            DECAPSULATION_KEY_SIZE, hdk_ne, Bind.bind, Except.bind, Functor.map, Except.map]
        refine reaches_bupd_in (forget_13u64_580 (rb0.sp - 0x980#64) (BitVec.ofNat 64 capEk) ptrEk
            (BitVec.ofNat 64 u.ek.length) (BitVec.ofNat 64 capDk) ptrDk (BitVec.ofNat 64 u.dk.length)
            w0 w1 w2 w3 w4 w5 u.epoch) (by sep_frame; exact Entails.rfl) ?_
        refine forget_pre_auth_err_in (rb0.sp - 0x980#64) pbPtr (BitVec.ofNat 64 u.dk.length)
            (BitVec.ofNat 64 capEk) src48 h48 (by sep_frame; exact Entails.rfl) ?_
        exact jump_join (arm1_err_0ef8 env _ ptrEk ptrDk w0 w1 w2 w3 w4 w5 wEnc0 capEk capDk
            src48 physAvail slotsAvail vek vdk herr h48 (csStatesFrame_step hr.csF _)
            rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by omega) (by omega))
          (by dsimp only [IteBuf]; sep_perm)
      · have hdk_len : u.dk.length = 2400 := cmp_bne_eq_of_lt (by omega) (by decide) hcondDk
        sym_steps to 0x0098; sym_branch hcondEk
        · rw [shiftStatesAt_addr pl (id := sub0434Atom.id) 0x0434#64 0x0ac4#64 0x0ef8#64]; clear hsub
          have hek_ne : u.ek.length ≠ 1152 := cmp_bne_ne hcondEk
          have herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode) := by
            simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled.from_pb,
              huc, CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.HeaderSent.from_pb,
              DECAPSULATION_KEY_SIZE, ENCAPSULATION_KEY_SIZE, hdk_len, hek_ne,
              Bind.bind, Except.bind, Functor.map, Except.map]
          refine reaches_bupd_in (forget_13u64_580 (rb0.sp - 0x980#64) (BitVec.ofNat 64 capEk) ptrEk
              (BitVec.ofNat 64 u.ek.length) (BitVec.ofNat 64 capDk) ptrDk (BitVec.ofNat 64 u.dk.length)
              w0 w1 w2 w3 w4 w5 u.epoch) (by sep_frame; exact Entails.rfl) ?_
          refine forget_pre_auth_err_in (rb0.sp - 0x980#64) pbPtr (BitVec.ofNat 64 u.dk.length)
              (BitVec.ofNat 64 capEk) src48 h48 (by sep_frame; exact Entails.rfl) ?_
          exact jump_join (arm1_err_0ef8 env _ ptrEk ptrDk w0 w1 w2 w3 w4 w5 wEnc0 capEk capDk
              src48 physAvail slotsAvail vek vdk herr h48 (csStatesFrame_step hr.csF _)
              rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by omega) (by omega))
            (by dsimp only [IteBuf]; sep_perm)
        · have hek_len : u.ek.length = 1152 := cmp_bne_eq_of_lt (by omega) (by decide) hcondEk
          rcases hauth : u.auth with _ | a
          · dsimp only [OptAuthHeap]
            refine Reaches.mono_pre (show _ ⊢ ⌜w0 = vecNoneNicheWord⌝ ∗ _ by sep_frame; exact Entails.rfl)
              (Reaches.pure_left fun hw0 => ?_)
            subst hw0; sym_steps to 0x0afc
            rw [shiftStatesAt_addr pl (id := sub0434Atom.id) 0x0434#64 0x0afc#64 0x0f30#64]; clear hsub
            have herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode) := by
              simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled.from_pb,
                huc, CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.HeaderSent.from_pb,
                DECAPSULATION_KEY_SIZE, ENCAPSULATION_KEY_SIZE, hdk_len, hek_len, hauth,
                Bind.bind, Except.bind, Functor.map, Except.map]
            refine reaches_bupd_in (forget_13u64_580 (rb0.sp - 0x980#64) (BitVec.ofNat 64 capEk) ptrEk
                (BitVec.ofNat 64 u.ek.length) (BitVec.ofNat 64 capDk) ptrDk (BitVec.ofNat 64 u.dk.length)
                vecNoneNicheWord w1 w2 w3 w4 w5 u.epoch) (by sep_frame; exact Entails.rfl) ?_
            refine forget_pre_auth_err_in (rb0.sp - 0x980#64) pbPtr (BitVec.ofNat 64 u.dk.length)
                (BitVec.ofNat 64 capEk) src48 h48 (by sep_frame; exact Entails.rfl) ?_
            exact jump_join (arm1_err_0f30 env _ ptrEk ptrDk wEnc0 capEk capDk
                src48 physAvail slotsAvail vek vdk herr h48 (csStatesFrame_step hr.csF _)
                rfl rfl rfl rfl rfl rfl rfl (by omega) (by omega))
              (by dsimp only [IteBuf]; sep_perm)
          · have hmax := hb.hmax
            simp only [StatesFromPbBase.V1StateAuthMaxOk, hpb, huc, StatesFromPbBase.OptAuthMaxOk, hauth] at hmax
            rcases hmax with ⟨hrk_max, hmk_max⟩
            have ae : Arm1AuthEnv deps rb0 pbPtr sretPtr pb v u a ptrEk ptrDk capEk capDk src48 physAvail slotsAvail :=
              ⟨env, huc, hdk_len, hek_len, hauth, vek, vdk, hrk_max, hmk_max, h48⟩
            have hphys := hb.hphys; have hslots := hb.hslots
            simp only [statesFromPbPhysNeed, statesFromPbSlotsNeed, hpb,
              optInlineAuthPhys, optInlineAuthSlots, huc, hauth, inlineAuthPhysCost, inlineAuthSlotsCost] at hphys hslots
            dsimp only [OptAuthHeap]; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
            refine Reaches.exists_left fun capRk => Reaches.exists_left fun capMk => Reaches.mono_pre
              (show _ ⊢ ⌜VecProps w1 a.rootKey capRk ∧ VecProps w4 a.macKey capMk ∧
                  w0 = BitVec.ofNat 64 capRk ∧ w2 = BitVec.ofNat 64 a.rootKey.length ∧
                  w3 = BitVec.ofNat 64 capMk ∧ w5 = BitVec.ofNat 64 a.macKey.length⌝ ∗ _
                by sep_frame; exact Entails.rfl)
              (Reaches.pure_left fun ⟨vrk, vmk, hw0, hw2, hw3, hw5⟩ => ?_)
            subst hw0 hw2 hw3 hw5
            have h918_bnd : ((rb0.sp - 0x980#64) + 0x918#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
            have h920_sub : ((rb0.sp - 0x980#64) + 0x920#64) - 8#64 = (rb0.sp - 0x980#64) + 0x918#64 := by
              rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
            have hrk63 : a.rootKey.length < 2 ^ 63 := by unfold MAX_MALLOC_REQ at hrk_max; omega
            sym_steps to 0x00a0; sym_branch hcondAu
            · exfalso; exact ofNat64_ne_nicheMinus1 vrk.hc63 ((cmn_minus1_beq_iff _).mp hcondAu)
            · sym_steps to 0x00bc
              refine reaches_bupd_in (forget_13u64_580 (rb0.sp - 0x980#64) (BitVec.ofNat 64 capEk) ptrEk
                  (BitVec.ofNat 64 u.ek.length) (BitVec.ofNat 64 capDk) ptrDk (BitVec.ofNat 64 u.dk.length)
                  (BitVec.ofNat 64 capRk) w1 (BitVec.ofNat 64 a.rootKey.length)
                  (BitVec.ofNat 64 capMk) w4 (BitVec.ofNat 64 a.macKey.length) u.epoch)
                (by sep_frame; exact Entails.rfl) ?_
              refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0x100#64) 0x480 0x68 (by decide)
                (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
              sym_branch hcondRk
              · rw [shiftStatesAt_addr pl (id := sub0434Atom.id) 0x0434#64 0x1ccc#64 0x2100#64]; clear hsub
                have hcode := env.hcode
                have hrk0 : a.rootKey.length = 0 := cbz_zero_of_lt hrk63 hcondRk
                sym_steps to 0x2108
                have hcl := clonedVecBuf_empty m a.rootKey hrk0
                have hpa_fin : physAvail - statesFromPbPhysNeed deps pb ≤
                    physAvail - optAllocPhysCost a.macKey.length - optEncPhys deps v.sendingHdr := by
                  simp only [statesFromPbPhysNeed, hpb, optInlineAuthPhys,
                    huc, hauth, inlineAuthPhysCost, optAllocPhysCost, hrk0, ↓reduceIte, Nat.zero_add]; omega
                have hsa_fin : slotsAvail - statesFromPbSlotsNeed deps pb ≤
                    slotsAvail - optAllocSlotsCost a.macKey.length - optEncSlots deps v.sendingHdr := by
                  simp only [statesFromPbSlotsNeed, hpb, optInlineAuthSlots,
                    huc, hauth, inlineAuthSlotsCost, optAllocSlotsCost, hrk0, ↓reduceIte, Nat.zero_add]; omega
                simp only [optAllocPhysCost, optAllocSlotsCost, hrk0, ↓reduceIte, Nat.zero_add] at hphys hslots
                exact jump_join (arm1_clone_mk_2108 ae _ 1#64 w1 w4 wEnc0 capRk capMk
                    physAvail slotsAvail vrk vmk (csStatesFrame_step hr.csF _)
                    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
                    hphys hslots hpa_fin hsa_fin)
                  (by dsimp only [MidAuthBase, IteBuf, ptsToU64]; simp only [Nat.reduceAdd]
                      sep_rw [← emp_sepConj (ptsToUninit pbPtr 0x78)]; sep_rw [hcl]; sep_perm)
              · rw [shiftStatesAt_addr pl (id := sub0434Atom.id) 0x0434#64 0x00c0#64 0x04f4#64]; clear hsub
                have hcode := env.hcode
                have hrk_ne : a.rootKey.length ≠ 0 := cbz_ne_zero hcondRk
                have hcrk_ne : capRk ≠ 0 := by have := vrk.hle; omega
                dsimp only [IteBuf]; simp only [hcrk_ne, ↓reduceIte]
                exact jump_join (arm1_alloc_rk_04f4 ae _ w1 w4 wEnc0 capRk capMk vrk vmk hrk_ne
                    (csStatesFrame_step hr.csF _) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
                    hphys hslots)
                  (by dsimp only [MidAuthBase, IteBuf, ptsToU64]; simp only [Nat.reduceAdd]; sep_perm)

end LibsignalBinary.Proofs.Spqr.StatesFromPbArm1
