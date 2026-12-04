/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Top
public import LibsignalBinary.Proofs.Wire.Prost -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RawVec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeFrame -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `ChainEpochPB` Grow, NEON Copy, & Drop Unpack Helpers (`ProtoDecodeStateChainEpochBase`)

Provides shared register-normalization/preservation, stack-frame offset, linear heap-budget,
`RawVec<ChainEpoch>::grow_one`, 112-byte NEON `q0` chunk, and `EpochDirectionPB` init/drop unpack
lemmas for Tag 2 (`ChainPB`) of `spqr::decode_state` in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpochBase

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  StackBelow Reaches ReachesAt emp ptsTo ptsToU32 ptsToU64 ptsToUninit regsOwn
  emp_sepConj sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_intro_left pure_sepConj_elim_left
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_zero ptsToUninit_merge_step
  bupd_mono bupd_frame_l bupd_frame_r length_leBytes64 length_leBytes32 length_leBytes128)
open Carbon.ObjLink (LinkPlacement)
open Carbon.Pure (leBytes128_word128OfBytesLE)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ MMAP_THRESHOLD mallocPhysCost mallocSlotsCost
  reallocPhysCost reallocSlotsCost freePhysRefund)
open CryptoVerification.LibsignalSpqrV1 (ChainParamsPB EpochDirectionPB ChainEpochPB ChainPB PqRatchetState)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType DecodeErr decodeVarint decodeKey
  mergeBytes mergeMessage mergeOptMessage mergeRepeatedMessage)
open CryptoVerification.SpqrV1.Prost.MessageMerge (ProtoPrefixStep decodeKey_length_lt
  protoPrefixStep_mergeInt32 protoPrefixStep_mergeUint64 protoPrefixStep_mergeBytes
  protoPrefixStep_mergeOptMessage protoPrefixStep_mergeRepeatedMessage protoPrefixStep_skipField)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrByteVecOwn EpochDirectionPBOwn
  OptEpochDirectionPBOwn ChainEpochPBOwn ChainEpochPBSliceOwn OptChainParamsPBOwn ChainPBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (nicheMinus2Word)
open LibsignalBinary.Proofs.Spqr.RawVec (rawVecGrowOneCap rawVecGrowOneFreshSpec
  rawVecGrowOneFreshSpec_frameX16 rawVecGrowOneFreshSpec_frameX30
  rawVecGrowOneGrowSpec rawVecGrowOneGrowSpec_frameX16 rawVecGrowOneGrowSpec_frameX30
  growOneChainEpochSym)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (mergePhysNeed mergeSlotsNeed mergePhysNeed_le_linear)
open LibsignalBinary.Proofs.Spqr.ProtoMergeFrame (subs_hs_iff_le spqrByteVecOwn_empty_of_hdr)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (poolAllocPhys)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5b (poolAllocSlots6400)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (BudgetMode mergeLoopCanon mergeLoopCanon_fuel
  mergeMsgCanon msgCanon_entry_props msgPhysNeedU msgSlotsNeedU bytesCostP bytesCostS
  MaybeZeroCapByteVecOwn maybeZeroCapByteVec_of_words maybeZeroCapByteVec_to_spqrByteVecOwn
  EpochDirFlexOwn)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs (chainParamsStepCanon epochDirStepCanon
  chainEpochStepCanon chainStepCanon pqRatchetStepCanon)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase (relocatable_chainEpochPBSliceOwn
  SpqrDecodeStateDeps SpqrDecodeStateDepsU chainEpochGrowOneSpecU growEpochCostP growEpochCostS
  TopLoopBudgetU topLoopBudgetU_step_peel CsAboveD9 DecodeStateCoreRegs)

/-! ## 1. Core Register Normalization, Step/Call Preservation, & Linear Budget Helpers -/

theorem regs_ds_norm {rb0 rb : MachineRegs} {sretPtr : BitVec 64}
    (h : DecodeStateCoreRegs rb0 rb sretPtr) :
    rb = { rb with
      sp := rb0.sp - 0x580#64,
      x29 := rb0.sp - 0x60#64,
      x19 := sretPtr,
      x21 := 0x8000000000000006#64,
      x22 := (rb0.sp - 0x580#64) + 0x160#64,
      x23 := vecNoneNicheWord,
      x24 := (rb0.sp - 0x580#64) + 0x1e0#64,
      x26 := nicheMinus2Word,
      x28 := 1#64 } := by
  rcases h with ⟨hsp, hx29, hx19, hx21, hx22, hx23, hx24, hx26, hx28, _, _⟩
  cases rb; dsimp only at *; rw [hsp, hx29, hx19, hx21, hx22, hx23, hx24, hx26, hx28]

theorem regs_set_x1_x20 {r : MachineRegs} {v : BitVec 64} (hx1 : r.x1 = v) (hx20 : r.x20 = v) :
    r = { r with x1 := v, x20 := v } := by
  cases r; dsimp only at hx1 hx20; rw [hx1, hx20]

theorem regs_set_x8_x1_x20 {r : MachineRegs} {w v : BitVec 64}
    (hx8 : r.x8 = w) (hx1 : r.x1 = v) (hx20 : r.x20 = v) :
    r = { r with x8 := w, x1 := v, x20 := v } := by
  cases r; dsimp only at hx8 hx1 hx20; rw [hx8, hx1, hx20]

theorem csAboveD9_step {rb0 rb : MachineRegs} (h : CsAboveD9 rb0 rb) (rb' : MachineRegs)
    (hd9 : BitVec.truncate 64 rb'.simd.v9 = BitVec.truncate 64 rb.simd.v9 := by rfl)
    (hd10 : BitVec.truncate 64 rb'.simd.v10 = BitVec.truncate 64 rb.simd.v10 := by rfl)
    (hd11 : BitVec.truncate 64 rb'.simd.v11 = BitVec.truncate 64 rb.simd.v11 := by rfl)
    (hd12 : BitVec.truncate 64 rb'.simd.v12 = BitVec.truncate 64 rb.simd.v12 := by rfl)
    (hd13 : BitVec.truncate 64 rb'.simd.v13 = BitVec.truncate 64 rb.simd.v13 := by rfl)
    (hd14 : BitVec.truncate 64 rb'.simd.v14 = BitVec.truncate 64 rb.simd.v14 := by rfl)
    (hd15 : BitVec.truncate 64 rb'.simd.v15 = BitVec.truncate 64 rb.simd.v15 := by rfl) :
    CsAboveD9 rb0 rb' :=
  ⟨hd9.trans h.1, hd10.trans h.2.1, hd11.trans h.2.2.1, hd12.trans h.2.2.2.1,
   hd13.trans h.2.2.2.2.1, hd14.trans h.2.2.2.2.2.1, hd15.trans h.2.2.2.2.2.2⟩

theorem decodeCore_step {rb0 rb1 : MachineRegs} {sretPtr : BitVec 64}
    (h : DecodeStateCoreRegs rb0 rb1 sretPtr) (rb2 : MachineRegs)
    (hsp : rb2.sp = rb0.sp - 0x580#64 := by rfl)
    (hx29 : rb2.x29 = rb0.sp - 0x60#64 := by rfl)
    (hx19 : rb2.x19 = sretPtr := by rfl)
    (hx21 : rb2.x21 = 0x8000000000000006#64 := by rfl)
    (hx22 : rb2.x22 = (rb0.sp - 0x580#64) + 0x160#64 := by rfl)
    (hx23 : rb2.x23 = vecNoneNicheWord := by rfl)
    (hx24 : rb2.x24 = (rb0.sp - 0x580#64) + 0x1e0#64 := by rfl)
    (hx26 : rb2.x26 = nicheMinus2Word := by rfl)
    (hx28 : rb2.x28 = 1#64 := by rfl)
    (hv8 : BitVec.truncate 64 rb2.simd.v8 = BitVec.truncate 64 rb1.simd.v8 := by rfl)
    (hd9 : BitVec.truncate 64 rb2.simd.v9 = BitVec.truncate 64 rb1.simd.v9 := by rfl)
    (hd10 : BitVec.truncate 64 rb2.simd.v10 = BitVec.truncate 64 rb1.simd.v10 := by rfl)
    (hd11 : BitVec.truncate 64 rb2.simd.v11 = BitVec.truncate 64 rb1.simd.v11 := by rfl)
    (hd12 : BitVec.truncate 64 rb2.simd.v12 = BitVec.truncate 64 rb1.simd.v12 := by rfl)
    (hd13 : BitVec.truncate 64 rb2.simd.v13 = BitVec.truncate 64 rb1.simd.v13 := by rfl)
    (hd14 : BitVec.truncate 64 rb2.simd.v14 = BitVec.truncate 64 rb1.simd.v14 := by rfl)
    (hd15 : BitVec.truncate 64 rb2.simd.v15 = BitVec.truncate 64 rb1.simd.v15 := by rfl) :
    DecodeStateCoreRegs rb0 rb2 sretPtr :=
  ⟨hsp, hx29, hx19, hx21, hx22, hx23, hx24, hx26, hx28, hv8.trans h.2.2.2.2.2.2.2.2.2.1,
   csAboveD9_step h.2.2.2.2.2.2.2.2.2.2 rb2 hd9 hd10 hd11 hd12 hd13 hd14 hd15⟩

theorem decodeCore_call {rb0 rb rb_call rb_ret : MachineRegs} {sretPtr : BitVec 64}
    (h : DecodeStateCoreRegs rb0 rb sretPtr) (rbCur : MachineRegs)
    (hcs : CalleeSavedPreserved rb_call rb_ret)
    (hsp : rbCur.sp = rb0.sp - 0x580#64 := by rfl)
    (hx29 : rbCur.x29 = rb0.sp - 0x60#64 := by rfl)
    (hx19 : rbCur.x19 = sretPtr := by rfl)
    (hx21 : rbCur.x21 = 0x8000000000000006#64 := by rfl)
    (hx22 : rbCur.x22 = (rb0.sp - 0x580#64) + 0x160#64 := by rfl)
    (hx23 : rbCur.x23 = vecNoneNicheWord := by rfl)
    (hx24 : rbCur.x24 = (rb0.sp - 0x580#64) + 0x1e0#64 := by rfl)
    (hx26 : rbCur.x26 = nicheMinus2Word := by rfl)
    (hx28 : rbCur.x28 = 1#64 := by rfl)
    (hv8_pre : BitVec.truncate 64 rb_call.simd.v8 = BitVec.truncate 64 rb.simd.v8 := by rfl)
    (hv8 : BitVec.truncate 64 rbCur.simd.v8 = BitVec.truncate 64 rb_ret.simd.v8 := by rfl)
    (hd9_pre : CsAboveD9 rb rb_call := by refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    (hd9 : BitVec.truncate 64 rbCur.simd.v9 = BitVec.truncate 64 rb_ret.simd.v9 := by rfl)
    (hd10 : BitVec.truncate 64 rbCur.simd.v10 = BitVec.truncate 64 rb_ret.simd.v10 := by rfl)
    (hd11 : BitVec.truncate 64 rbCur.simd.v11 = BitVec.truncate 64 rb_ret.simd.v11 := by rfl)
    (hd12 : BitVec.truncate 64 rbCur.simd.v12 = BitVec.truncate 64 rb_ret.simd.v12 := by rfl)
    (hd13 : BitVec.truncate 64 rbCur.simd.v13 = BitVec.truncate 64 rb_ret.simd.v13 := by rfl)
    (hd14 : BitVec.truncate 64 rbCur.simd.v14 = BitVec.truncate 64 rb_ret.simd.v14 := by rfl)
    (hd15 : BitVec.truncate 64 rbCur.simd.v15 = BitVec.truncate 64 rb_ret.simd.v15 := by rfl) :
    DecodeStateCoreRegs rb0 rbCur sretPtr := by
  have hv8_0 : BitVec.truncate 64 rbCur.simd.v8 = 1#64 :=
    Eq.trans hv8 (Eq.trans hcs.d8_eq (Eq.trans hv8_pre h.2.2.2.2.2.2.2.2.2.1))
  have hc_call : CsAboveD9 rb0 rb_call := csAboveD9_step h.2.2.2.2.2.2.2.2.2.2 rb_call
    (hd9 := hd9_pre.1) (hd10 := hd9_pre.2.1) (hd11 := hd9_pre.2.2.1) (hd12 := hd9_pre.2.2.2.1)
    (hd13 := hd9_pre.2.2.2.2.1) (hd14 := hd9_pre.2.2.2.2.2.1) (hd15 := hd9_pre.2.2.2.2.2.2)
  have hc_ret : CsAboveD9 rb0 rb_ret := csAboveD9_step hc_call rb_ret
    (hd9 := hcs.d9_eq) (hd10 := hcs.d10_eq) (hd11 := hcs.d11_eq) (hd12 := hcs.d12_eq)
    (hd13 := hcs.d13_eq) (hd14 := hcs.d14_eq) (hd15 := hcs.d15_eq)
  exact ⟨hsp, hx29, hx19, hx21, hx22, hx23, hx24, hx26, hx28, hv8_0,
    csAboveD9_step hc_ret rbCur (hd9 := hd9) (hd10 := hd10) (hd11 := hd11)
      (hd12 := hd12) (hd13 := hd13) (hd14 := hd14) (hd15 := hd15)⟩

theorem fp_sub_offsets (sp0 : BitVec 64) :
    (sp0 - 0x60#64) - 0x8#64 = (sp0 - 0x580#64) + 0x518#64 ∧
    (sp0 - 0x60#64) - 0xf8#64 = (sp0 - 0x580#64) + 0x428#64 ∧
    (sp0 - 0x60#64) + (-0xf8#64 : BitVec 64) = (sp0 - 0x580#64) + 0x428#64 ∧
    (sp0 - 0x60#64) + (-0xf0#64 : BitVec 64) = ((sp0 - 0x580#64) + 0x428#64) + 8#64 ∧
    (sp0 - 0x60#64) + (-0xef#64 : BitVec 64) = ((sp0 - 0x580#64) + 0x428#64) + 9#64 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl

theorem ds_sp_bounds {sp0 : BitVec 64} (hsp0 : sp0.toNat % 16 = 0) (hsp_bound : 0x580 ≤ sp0.toNat) :
    (sp0 - 0x580#64).toNat % 16 = 0 ∧ (sp0 - 0x580#64).toNat + 0x580 ≤ 2 ^ 64 ∧
    ((sp0 - 0x580#64) + 0x150#64).toNat + 16 ≤ 2 ^ 64 ∧
    ((sp0 - 0x580#64) + 0x160#64).toNat + 0x160 ≤ 2 ^ 64 ∧
    ((sp0 - 0x580#64) + 0x190#64).toNat + 0x50 ≤ 2 ^ 64 ∧
    ((sp0 - 0x580#64) + 0x1a8#64).toNat + 24 ≤ 2 ^ 64 ∧
    ((sp0 - 0x580#64) + 0x1d0#64).toNat + 12 ≤ 2 ^ 64 ∧
    ((sp0 - 0x580#64) + 0x1d4#64).toNat + 8 ≤ 2 ^ 64 ∧
    ((sp0 - 0x580#64) + 0x2c0#64).toNat + 0x160 ≤ 2 ^ 64 ∧
    ((sp0 - 0x580#64) + 0x2f8#64).toNat + 0x38 ≤ 2 ^ 64 ∧
    ((sp0 - 0x580#64) + 0x428#64).toNat + 48 ≤ 2 ^ 64 ∧
    ((sp0 - 0x580#64) + 0x518#64).toNat + 8 ≤ 2 ^ 64 := by
  have hlt := sp0.isLt
  have hsub : (sp0 - 0x580#64).toNat = sp0.toNat - 0x580 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 0x580 ≤ sp0.toNat; exact hsp_bound)]; rfl
  have hadd (off sz : Nat) (hoff : off + sz ≤ 0x580) :
      ((sp0 - 0x580#64) + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  exact ⟨by omega, by omega, hadd 0x150 16 (by decide), hadd 0x160 0x160 (by decide),
    hadd 0x190 0x50 (by decide), hadd 0x1a8 24 (by decide), hadd 0x1d0 12 (by decide),
    hadd 0x1d4 8 (by decide), hadd 0x2c0 0x160 (by decide), hadd 0x2f8 0x38 (by decide),
    hadd 0x428 48 (by decide), hadd 0x518 8 (by decide)⟩

theorem top_linear_slack {topC E bsLen sLen avail pa : Nat}
    (hs_le : sLen ≤ bsLen) (havail : topC * bsLen + 6 * E ≤ avail)
    (hpa : avail - topC * (bsLen - sLen) ≤ pa) :
    avail - (topC * bsLen + 6 * E) + topC * sLen + 6 * E ≤ pa := by
  have hsplit : topC * bsLen = topC * (bsLen - sLen) + topC * sLen := by
    conv_lhs => rw [show bsLen = (bsLen - sLen) + sLen by omega, Nat.mul_add]
  omega

theorem top_linear_advance {topC bsLen sLen sLen' avail pa pa' cost : Nat}
    (hs_le : sLen ≤ bsLen) (hs'_le : sLen' ≤ sLen) (hcost : cost ≤ topC * (sLen - sLen'))
    (hpa : avail - topC * (bsLen - sLen) ≤ pa) (hpa' : pa - cost ≤ pa') :
    avail - topC * (bsLen - sLen') ≤ pa' := by
  have hsplit : topC * (bsLen - sLen') = topC * (bsLen - sLen) + topC * (sLen - sLen') := by
    conv_lhs => rw [show bsLen - sLen' = (bsLen - sLen) + (sLen - sLen') by omega, Nat.mul_add]
  omega

theorem protoPrefixStep_chainEpochPB_mergeField (m : ChainEpochPB) (tag : BitVec 32)
    (wt : WireType) (depth : Nat) :
    ProtoPrefixStep (fun bs => ChainEpochPB.mergeField m tag wt bs depth) := by
  unfold ChainEpochPB.mergeField
  refine ProtoPrefixStep.ite _ ?_ (ProtoPrefixStep.ite _ ?_ ?_)
  · exact ProtoPrefixStep.bind_ok (protoPrefixStep_mergeOptMessage _ _ _ _)
      (by rintro _ _ _ _ _ ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩) (by rintro _ _ _ _ ⟨⟩)
  · exact ProtoPrefixStep.bind_ok (protoPrefixStep_mergeOptMessage _ _ _ _)
      (by rintro _ _ _ _ _ ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩) (by rintro _ _ _ _ ⟨⟩)
  · exact protoPrefixStep_skipField _ _ _ _

theorem sub_len_bv {n : Nat} {len : BitVec 64} (hn : n < 2 ^ 64) (hle : len.toNat ≤ n) :
    BitVec.ofNat 64 n - len = BitVec.ofNat 64 (n - len.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le ((subs_hs_iff_le hn).mpr hle),
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)]

theorem reaches_bupd_head {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A A' P R : SepProp} {post : BitVec 64 → SepProp}
    (hsplit : P ⊢ A ∗ R) (hb : A ⊢ |==> A') (hk : Reaches onExit pc (A' ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.bupd_left (Entails.trans hsplit (Entails.trans (sepConj_mono_left _ hb) (bupd_frame_r _ _))) hk

theorem reaches_forget_u64_slot {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (slotPtr val : BitVec 64) (rem : Nat) (hrem : 8 + rem ≤ 2 ^ 64)
    (hsplit : P ⊢ (ptsToU64 slotPtr .full val ∗ ptsToUninit (slotPtr + 8#64) rem) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit slotPtr (8 + rem) ∗ R) post) :
    Reaches onExit pc P post := by
  have huninit8 : ptsToU64 slotPtr .full val ⊢ |==> ptsToUninit slotPtr 8 := by
    simpa [ptsToU64, length_leBytes64] using ptsTo_uninit_of_full slotPtr (leBytes64 val)
  refine reaches_bupd_head hsplit
    (Entails.trans (sepConj_mono_left _ huninit8)
      (Entails.trans (bupd_frame_r _ _) (bupd_mono (Entails.of_eq (ptsToUninit_merge_step hrem))))) hk

/-! ## 2. `RawVec<ChainEpoch>::grow_one` Wrapper (`chain_epoch_grow_one_ok`) -/

private theorem max_malloc_req_lt_pow63 : MAX_MALLOC_REQ < 2 ^ 63 := by unfold MAX_MALLOC_REQ; decide

theorem reallocPhysCost_le_growEpochPhys {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl} (deps : SpqrDecodeStateDeps onExit pl ctx m)
    {req : Nat} (hreq : req ≤ 112 * rawVecGrowOneCap deps.maxEpochCap) :
    reallocPhysCost req ≤ deps.growEpochPhys := by
  unfold SpqrDecodeStateDeps.growEpochPhys reallocPhysCost mallocPhysCost
  by_cases hlt : req < MMAP_THRESHOLD
  · simp only [hlt, ↓reduceIte]; exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_max_left 1081344 _)
  · simp only [hlt, ↓reduceIte]
    have hmax_ge : ¬ (112 * rawVecGrowOneCap deps.maxEpochCap < MMAP_THRESHOLD) := by omega
    have hmono : Arm64.Process.pageAlignUp (req + 20) + 16384 ≤
        reallocPhysCost (112 * rawVecGrowOneCap deps.maxEpochCap) := by
      unfold reallocPhysCost mallocPhysCost; simp only [hmax_ge, ↓reduceIte]
      unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize; omega
    exact Nat.le_trans hmono (Nat.le_max_right _ _)

theorem reallocSlotsCost_le_growEpochSlots {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl} (deps : SpqrDecodeStateDeps onExit pl ctx m)
    (req : Nat) : reallocSlotsCost req ≤ deps.growEpochSlots := by
  have h32 : mallocSlotsCost req ≤ 32 := by unfold mallocSlotsCost; split <;> omega
  unfold SpqrDecodeStateDeps.growEpochSlots reallocSlotsCost; omega

@[expose] def chainEpochGrowOneSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (hdrPtr bufPtr : BitVec 64) (links : List ChainEpochPB)
    (pa sa growPhys growSlots stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = hdrPtr ∧ hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat + links.length * 112 ≤ 2 ^ 64 ∧ growPhys ≤ pa ∧ growSlots ≤ sa⌝ ∗
    ptsToU64 hdrPtr .full (BitVec.ofNat 64 links.length) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
    (if links.length = 0 then emp
     else ChainEpochPBSliceOwn block bufPtr .full links ∗ block bufPtr (links.length * 112)) ∗ heap pa sa
  post := fun _ _ =>
    ∃ₛ newCap : Nat, ∃ₛ newPtr : BitVec 64, ∃ₛ pa' sa' : Nat,
      ⌜links.length < newCap ∧ newCap * 112 < 2 ^ 63 ∧ newPtr ≠ 0#64 ∧ newPtr.toNat % 8 = 0 ∧
        newPtr.toNat + newCap * 112 ≤ 2 ^ 64 ∧ pa - growPhys ≤ pa' ∧ sa - growSlots ≤ sa'⌝ ∗
      ptsToU64 hdrPtr .full (BitVec.ofNat 64 newCap) ∗ ptsToU64 (hdrPtr + 8#64) .full newPtr ∗
      ChainEpochPBSliceOwn block newPtr .full links ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 (links.length * 112)) ((newCap - links.length) * 112) ∗
      block newPtr (newCap * 112) ∗ heap pa' sa'

@[simp] theorem chainEpochGrowOneSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (hdrPtr bufPtr : BitVec 64) (links : List ChainEpochPB)
    (pa sa growPhys growSlots stackNeed : Nat) :
    (chainEpochGrowOneSpec heap block hdrPtr bufPtr links pa sa growPhys growSlots stackNeed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem chainEpochGrowOneSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (hdrPtr bufPtr : BitVec 64) (links : List ChainEpochPB)
    (pa sa growPhys growSlots stackNeed : Nat) :
    (chainEpochGrowOneSpec heap block hdrPtr bufPtr links pa sa growPhys growSlots stackNeed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

attribute [local simp]
  rawVecGrowOneFreshSpec_frameX16 rawVecGrowOneFreshSpec_frameX30
  rawVecGrowOneGrowSpec_frameX16 rawVecGrowOneGrowSpec_frameX30

theorem chain_epoch_grow_one_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrDecodeStateDeps onExit pl ctx m)
    (hdrPtr bufPtr : BitVec 64) (links : List ChainEpochPB) (pa sa : Nat)
    (hmax : links.length ≤ deps.maxEpochCap) :
    AbiCallOk onExit (pl.symAddr growOneChainEpochSym) ctx
      (chainEpochGrowOneSpec m.Heap m.Block hdrPtr bufPtr links pa sa
        deps.growEpochPhys deps.growEpochSlots
        (112 + Nat.max deps.codec.allocStack deps.codec.reallocStack)) := by
  cases links with
  | nil =>
    have hmp : mallocPhysCost (112 * 4) ≤ deps.growEpochPhys :=
      Nat.le_trans (by unfold mallocPhysCost MMAP_THRESHOLD; decide) (Nat.le_max_left 1081344 _)
    have hms : mallocSlotsCost (112 * 4) ≤ deps.growEpochSlots := by
      unfold SpqrDecodeStateDeps.growEpochSlots mallocSlotsCost; split <;> omega
    have h448_req : 112 * 4 ≤ MAX_MALLOC_REQ := by unfold MAX_MALLOC_REQ; decide
    refine AbiCallOk.conseq
      (spec := rawVecGrowOneFreshSpec m.Heap m.Block hdrPtr bufPtr 112 pa sa deps.codec.allocStack)
      (by dsimp only [rawVecGrowOneFreshSpec, chainEpochGrowOneSpec]
          exact Nat.add_le_add_left (Nat.le_max_left _ _) 112)
      (fun rb => ?_) (fun _ _ => ?_) (deps.grow_epoch_fresh_ok hdrPtr bufPtr pa sa)
    · dsimp only [chainEpochGrowOneSpec, rawVecGrowOneFreshSpec, List.length_nil]
      simp only [↓reduceIte, emp_sepConj]; apply pure_sepConj_elim_left
      rintro ⟨hx0, hhdr, _, _, hpa, hsa⟩
      exact pure_sepConj_intro_left ⟨hx0, by omega, h448_req, by omega, by omega⟩ Entails.rfl
    · dsimp only [chainEpochGrowOneSpec, rawVecGrowOneFreshSpec, List.length_nil]
      apply sepExists_elim; intro newPtr; apply pure_sepConj_elim_left; rintro ⟨hnz, hal16, _, hbnd448⟩
      refine Entails.trans ?_ (sepExists_intro _ 4)
      refine Entails.trans ?_ (sepExists_intro _ newPtr)
      refine Entails.trans ?_ (sepExists_intro _ (pa - mallocPhysCost (112 * 4)))
      refine Entails.trans ?_ (sepExists_intro _ (sa - mallocSlotsCost (112 * 4)))
      refine pure_sepConj_intro_left ⟨by decide, by decide, hnz, by omega, hbnd448, by omega, by omega⟩ ?_
      simp only [ChainEpochPBSliceOwn, emp_sepConj, Nat.zero_mul, Nat.sub_zero,
        show newPtr + BitVec.ofNat 64 0 = newPtr from BitVec.add_zero newPtr]
      exact Entails.rfl
  | cons ep es =>
    let oldCap := (ep :: es).length; let newCap := rawVecGrowOneCap oldCap
    have hold_pos : 1 ≤ oldCap := by simp [oldCap]
    have hcap_lt : oldCap < newCap := by
      dsimp only [newCap, rawVecGrowOneCap]; simp only [Nat.max_def]; split_ifs <;> omega
    have hcap_mono : newCap ≤ rawVecGrowOneCap deps.maxEpochCap := by
      dsimp only [newCap, rawVecGrowOneCap]; simp only [Nat.max_def]; split_ifs <;> omega
    have hreq_max : 112 * newCap ≤ 112 * rawVecGrowOneCap deps.maxEpochCap := Nat.mul_le_mul_left 112 hcap_mono
    have hnew_req : 112 * newCap ≤ MAX_MALLOC_REQ := Nat.le_trans hreq_max deps.h_maxEpochCap_req
    have hnew63 : newCap * 112 < 2 ^ 63 :=
      Nat.lt_of_le_of_lt (by rw [Nat.mul_comm]; exact hnew_req) max_malloc_req_lt_pow63
    have hrp := reallocPhysCost_le_growEpochPhys deps hreq_max
    have hrs := reallocSlotsCost_le_growEpochSlots deps (112 * newCap)
    apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [chainEpochGrowOneSpec]
    simp only [show (ep :: es).length ≠ 0 by simp, ↓reduceIte]
    refine Reaches.mono_pre (by sep_perm : _ ⊢
      ⌜rb.x0 = hdrPtr ∧ hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bufPtr ≠ 0#64 ∧
        bufPtr.toNat + oldCap * 112 ≤ 2 ^ 64 ∧ deps.growEpochPhys ≤ pa ∧ deps.growEpochSlots ≤ sa⌝ ∗
      (ChainEpochPBSliceOwn m.Block bufPtr .full (ep :: es) ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (112 + Nat.max deps.codec.allocStack deps.codec.reallocStack) ∗
          ptsToU64 hdrPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
          m.Block bufPtr (oldCap * 112) ∗ m.Heap pa sa)))
      (Reaches.pure_left fun ⟨hx0, hhdr, hbnz, hbbnd, hpa, hsa⟩ => ?_)
    refine Reaches.mono_pre
      (sepConj_mono_left _ (relocatable_chainEpochPBSliceOwn m.Block (ep :: es) bufPtr hbbnd)) ?_
    rw [sepExists_sepConj_left]; refine Reaches.exists_left fun elemBytes => ?_
    rw [sepExists_sepConj_left]; refine Reaches.exists_left fun H => ?_
    refine Reaches.mono_pre (by sep_perm : _ ⊢
      ⌜elemBytes.length = oldCap * 112 ∧ ∀ dst : BitVec 64, dst.toNat + oldCap * 112 ≤ 2 ^ 64 →
          (ptsTo dst .full elemBytes ∗ H) ⊢ ChainEpochPBSliceOwn m.Block dst .full (ep :: es)⌝ ∗
      (H ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (112 + Nat.max deps.codec.allocStack deps.codec.reallocStack) ∗
        ptsToU64 hdrPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
        ptsTo bufPtr .full elemBytes ∗ m.Block bufPtr (oldCap * 112) ∗ m.Heap pa sa)))
      (Reaches.pure_left fun ⟨helem_len, hmk⟩ => ?_)
    have hmul_comm : 112 * oldCap = oldCap * 112 := Nat.mul_comm 112 oldCap
    have hcall := (AbiCallOk.frame H (deps.grow_epoch_grow_ok hdrPtr bufPtr oldCap elemBytes pa sa)) rb
      (112 + Nat.max deps.codec.allocStack deps.codec.reallocStack) hsp
      (by dsimp only [AbiSpec.frame, rawVecGrowOneGrowSpec]; exact Nat.add_le_add_left (Nat.le_max_right _ _) 112)
    dsimp only [AbiSpec.frame, rawVecGrowOneGrowSpec] at hcall
    refine Reaches.mono_pre ?_ (ReachesAt.to_reaches hcall (Reaches.exists_left fun rb' => ?_))
    · have huninit0 : ptsToUninit (bufPtr + BitVec.ofNat 64 elemBytes.length) (112 * oldCap - elemBytes.length) = emp := by
        rw [helem_len, hmul_comm, Nat.sub_self, ptsToUninit_zero]
      rw [huninit0, hmul_comm]
      have hpure_in : rb.x0 = hdrPtr ∧ hdrPtr.toNat + 16 ≤ 2 ^ 64 ∧ 1 ≤ oldCap ∧ bufPtr ≠ 0#64 ∧
          elemBytes.length ≤ oldCap * 112 ∧ 112 * newCap ≤ MAX_MALLOC_REQ ∧
          reallocPhysCost (112 * newCap) ≤ pa ∧ reallocSlotsCost (112 * newCap) ≤ sa :=
        ⟨hx0, by omega, hold_pos, hbnz, by omega, hnew_req, by omega, by omega⟩
      refine Entails.trans (by sep_perm : _ ⊢
        ctx ∗ regsOwn rb ∗ StackBelow rb.sp (112 + Nat.max deps.codec.allocStack deps.codec.reallocStack) ∗
        (ptsToU64 hdrPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
          ptsTo bufPtr .full elemBytes ∗ emp ∗ m.Block bufPtr (oldCap * 112) ∗ m.Heap pa sa) ∗ H) ?_
      exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_left _ (pure_sepConj_intro_left hpure_in Entails.rfl))))
    · refine Reaches.mono_pre ?_ (Reaches.refl_post onExit rb.x30 _)
      apply pure_sepConj_elim_left; intro hcs
      refine pure_sepConj_intro_left rfl (Entails.trans ?_ (sepExists_intro _ rb'))
      refine pure_sepConj_intro_left hcs ?_
      rw [sepExists_sepConj_left, sepExists_sepConj_right, sepExists_sepConj_right]
      apply sepExists_elim; intro newPtr
      let pa' := pa - reallocPhysCost (112 * newCap) + freePhysRefund (112 * oldCap)
      let sa' := sa - reallocSlotsCost (112 * newCap)
      refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
      simp only [sepConj_assoc]
      apply pure_sepConj_elim_left; rintro ⟨hnz, hal16, _, hbnd⟩
      have hmul_new : 112 * newCap = newCap * 112 := Nat.mul_comm 112 newCap
      have hrem_eq : 112 * newCap - oldCap * 112 = (newCap - oldCap) * 112 := by rw [hmul_new, Nat.sub_mul]
      have huninit_eq : ptsToUninit (newPtr + BitVec.ofNat 64 elemBytes.length) (112 * newCap - elemBytes.length) =
          ptsToUninit (newPtr + BitVec.ofNat 64 (oldCap * 112)) ((rawVecGrowOneCap oldCap - oldCap) * 112) := by
        dsimp only [newCap] at hrem_eq ⊢; rw [helem_len, hrem_eq]
      have hblk_eq : m.Block newPtr (112 * newCap) = m.Block newPtr (rawVecGrowOneCap oldCap * 112) := by
        dsimp only [newCap] at hmul_new ⊢; rw [hmul_new]
      dsimp only [newCap] at hcap_lt hnew63 hmul_new pa' sa'
      rw [hmul_new] at hbnd
      refine Entails.trans ?_ (sepExists_intro _ (rawVecGrowOneCap oldCap))
      refine Entails.trans ?_ (sepExists_intro _ newPtr)
      refine Entails.trans ?_ (sepExists_intro _ pa')
      refine Entails.trans ?_ (sepExists_intro _ sa')
      refine pure_sepConj_intro_left ⟨hcap_lt, hnew63, hnz, by omega, hbnd, by omega, by omega⟩ ?_
      rw [huninit_eq, hblk_eq]
      refine Entails.trans (by sep_perm : _ ⊢
        ptsToU64 hdrPtr .full (BitVec.ofNat 64 (rawVecGrowOneCap oldCap)) ∗
        ptsToU64 (hdrPtr + 8#64) .full newPtr ∗
        (ptsTo newPtr .full elemBytes ∗ H) ∗
        ptsToUninit (newPtr + BitVec.ofNat 64 (oldCap * 112)) ((rawVecGrowOneCap oldCap - oldCap) * 112) ∗
        m.Block newPtr (rawVecGrowOneCap oldCap * 112) ∗ m.Heap pa' sa') ?_
      exact sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_left _ (hmk newPtr (by omega))))

/-! ## 3. 112-Byte NEON Q-Chunk Split/Join, `EpochDirection` Init, & Drop Unpack Helpers -/

private theorem split_pts_16 (p : BitVec 64) (xs : List (BitVec 8))
    (h16 : 16 ≤ xs.length) (hlt : xs.length < 2 ^ 64) :
    ptsTo p .full xs =
      (ptsTo p .full (leBytes128 (word128OfBytesLE xs 0)) ∗ ptsTo (p + 0x10#64) .full (xs.drop 16)) := by
  have htake : leBytes128 (word128OfBytesLE xs 0) = xs.take 16 := by
    simpa using leBytes128_word128OfBytesLE (xs := xs) (off := 0) h16
  conv_lhs => rw [← List.take_append_drop 16 xs, ← htake]
  have h := ptsTo_append (addr := p) (dq := .full)
    (bs1 := leBytes128 (word128OfBytesLE xs 0)) (bs2 := xs.drop 16)
    (by rw [length_leBytes128, List.length_drop]; omega)
  rw [length_leBytes128] at h; exact h

theorem ptsTo_112_q128 (p : BitVec 64) (bs : List (BitVec 8)) (hbs : bs.length = 112) :
    ptsTo p .full bs =
      (ptsTo p .full (leBytes128 (word128OfBytesLE bs 0)) ∗
       ptsTo (p + 0x10#64) .full (leBytes128 (word128OfBytesLE (bs.drop 16) 0)) ∗
       ptsTo (p + 0x20#64) .full (leBytes128 (word128OfBytesLE (bs.drop 32) 0)) ∗
       ptsTo (p + 0x30#64) .full (leBytes128 (word128OfBytesLE (bs.drop 48) 0)) ∗
       ptsTo (p + 0x40#64) .full (leBytes128 (word128OfBytesLE (bs.drop 64) 0)) ∗
       ptsTo (p + 0x50#64) .full (leBytes128 (word128OfBytesLE (bs.drop 80) 0)) ∗
       ptsTo (p + 0x60#64) .full (leBytes128 (word128OfBytesLE (bs.drop 96) 0))) := by
  have s0 := split_pts_16 p bs (by omega) (by omega)
  have s1 := split_pts_16 (p + 0x10#64) (bs.drop 16) (by rw [List.length_drop, hbs]; decide) (by rw [List.length_drop, hbs]; decide)
  have s2 := split_pts_16 (p + 0x20#64) (bs.drop 32) (by rw [List.length_drop, hbs]; decide) (by rw [List.length_drop, hbs]; decide)
  have s3 := split_pts_16 (p + 0x30#64) (bs.drop 48) (by rw [List.length_drop, hbs]; decide) (by rw [List.length_drop, hbs]; decide)
  have s4 := split_pts_16 (p + 0x40#64) (bs.drop 64) (by rw [List.length_drop, hbs]; decide) (by rw [List.length_drop, hbs]; decide)
  have s5 := split_pts_16 (p + 0x50#64) (bs.drop 80) (by rw [List.length_drop, hbs]; decide) (by rw [List.length_drop, hbs]; decide)
  have hlast : bs.drop 96 = leBytes128 (word128OfBytesLE (bs.drop 96) 0) := by
    rw [leBytes128_word128OfBytesLE (xs := bs.drop 96) (off := 0) (by rw [List.length_drop, hbs]),
        List.drop_zero, List.take_of_length_le (by rw [List.length_drop, hbs])]
  rw [List.drop_drop, show 16 + 16 = 32 from rfl, BitVec.add_assoc, show (0x10#64 + 0x10#64 : BitVec 64) = 0x20#64 from rfl] at s1
  rw [List.drop_drop, show 32 + 16 = 48 from rfl, BitVec.add_assoc, show (0x20#64 + 0x10#64 : BitVec 64) = 0x30#64 from rfl] at s2
  rw [List.drop_drop, show 48 + 16 = 64 from rfl, BitVec.add_assoc, show (0x30#64 + 0x10#64 : BitVec 64) = 0x40#64 from rfl] at s3
  rw [List.drop_drop, show 64 + 16 = 80 from rfl, BitVec.add_assoc, show (0x40#64 + 0x10#64 : BitVec 64) = 0x50#64 from rfl] at s4
  rw [List.drop_drop, show 80 + 16 = 96 from rfl, BitVec.add_assoc, show (0x50#64 + 0x10#64 : BitVec 64) = 0x60#64 from rfl] at s5
  conv_lhs => rw [s0, s1, s2, s3, s4, s5, hlast]

theorem uninit_112_q128 (p : BitVec 64) :
    ptsToUninit p 112 =
      (ptsToUninit p 16 ∗ ptsToUninit (p + 0x10#64) 16 ∗ ptsToUninit (p + 0x20#64) 16 ∗
       ptsToUninit (p + 0x30#64) 16 ∗ ptsToUninit (p + 0x40#64) 16 ∗
       ptsToUninit (p + 0x50#64) 16 ∗ ptsToUninit (p + 0x60#64) 16) := by
  have m0 : ptsToUninit p 112 = ptsToUninit p 16 ∗ ptsToUninit (p + 0x10#64) 96 :=
    (ptsToUninit_merge_step (base := p) (m := 16) (n := 96) (by decide)).symm
  have m1 : ptsToUninit (p + 0x10#64) 96 = ptsToUninit (p + 0x10#64) 16 ∗ ptsToUninit (p + 0x20#64) 80 := by
    have h := (ptsToUninit_merge_step (base := p + 0x10#64) (m := 16) (n := 80) (by decide)).symm
    rwa [BitVec.add_assoc, show (0x10#64 + BitVec.ofNat 64 16) = 0x20#64 from rfl] at h
  have m2 : ptsToUninit (p + 0x20#64) 80 = ptsToUninit (p + 0x20#64) 16 ∗ ptsToUninit (p + 0x30#64) 64 := by
    have h := (ptsToUninit_merge_step (base := p + 0x20#64) (m := 16) (n := 64) (by decide)).symm
    rwa [BitVec.add_assoc, show (0x20#64 + BitVec.ofNat 64 16) = 0x30#64 from rfl] at h
  have m3 : ptsToUninit (p + 0x30#64) 64 = ptsToUninit (p + 0x30#64) 16 ∗ ptsToUninit (p + 0x40#64) 48 := by
    have h := (ptsToUninit_merge_step (base := p + 0x30#64) (m := 16) (n := 48) (by decide)).symm
    rwa [BitVec.add_assoc, show (0x30#64 + BitVec.ofNat 64 16) = 0x40#64 from rfl] at h
  have m4 : ptsToUninit (p + 0x40#64) 48 = ptsToUninit (p + 0x40#64) 16 ∗ ptsToUninit (p + 0x50#64) 32 := by
    have h := (ptsToUninit_merge_step (base := p + 0x40#64) (m := 16) (n := 32) (by decide)).symm
    rwa [BitVec.add_assoc, show (0x40#64 + BitVec.ofNat 64 16) = 0x50#64 from rfl] at h
  have m5 : ptsToUninit (p + 0x50#64) 32 = ptsToUninit (p + 0x50#64) 16 ∗ ptsToUninit (p + 0x60#64) 16 := by
    have h := (ptsToUninit_merge_step (base := p + 0x50#64) (m := 16) (n := 16) (by decide)).symm
    rwa [BitVec.add_assoc, show (0x50#64 + BitVec.ofNat 64 16) = 0x60#64 from rfl] at h
  rw [m0, m1, m2, m3, m4, m5]

theorem reaches_chainEpoch_init_default {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (epPtr : BitVec 64) (hb : epPtr.toNat + 0x70 ≤ 2 ^ 64)
    (hsplit : P ⊢
      (ptsToU64 epPtr .full vecNoneNicheWord ∗ ptsToUninit (epPtr + 8#64) 48 ∗
       ptsToU64 (epPtr + 0x38#64) .full vecNoneNicheWord ∗ ptsToUninit (epPtr + 0x40#64) 48) ∗ R)
    (hk : Reaches onExit pc (ChainEpochPBOwn block epPtr .full default ∗ R) post) :
    Reaches onExit pc P post := by
  have hb38 : (epPtr + 0x38#64).toNat + 0x38 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  refine Reaches.mono_pre (Entails.trans hsplit (by sep_perm : _ ⊢
    ptsToUninit (epPtr + 8#64) 48 ∗ (ptsToUninit (epPtr + 0x40#64) 48 ∗
      (ptsToU64 epPtr .full vecNoneNicheWord ∗ ptsToU64 (epPtr + 0x38#64) .full vecNoneNicheWord ∗ R)))) ?_
  refine Reaches.materialize_uninit _ _ fun t1 ht1 => ?_
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    ptsToUninit (epPtr + 0x40#64) 48 ∗
      (ptsTo (epPtr + 8#64) .full t1 ∗ ptsToU64 epPtr .full vecNoneNicheWord ∗
       ptsToU64 (epPtr + 0x38#64) .full vecNoneNicheWord ∗ R)) ?_
  refine Reaches.materialize_uninit _ _ fun t2 ht2 => Reaches.mono_pre ?_ hk
  have hs : (ptsToU64 epPtr .full vecNoneNicheWord ∗ ptsTo (epPtr + 8#64) .full t1) ⊢
      OptEpochDirectionPBOwn block epPtr .full none := by
    unfold OptEpochDirectionPBOwn; refine Entails.trans ?_ (sepExists_intro _ t1)
    exact pure_sepConj_intro_left ⟨by omega, ht1⟩ Entails.rfl
  have hr : (ptsToU64 (epPtr + 0x38#64) .full vecNoneNicheWord ∗ ptsTo (epPtr + 0x40#64) .full t2) ⊢
      OptEpochDirectionPBOwn block (epPtr + 0x38#64) .full none := by
    unfold OptEpochDirectionPBOwn
    rw [show (epPtr + 0x38#64) + 8#64 = epPtr + 0x40#64 by rw [BitVec.add_assoc]; rfl]
    refine Entails.trans ?_ (sepExists_intro _ t2)
    exact pure_sepConj_intro_left ⟨hb38, ht2⟩ Entails.rfl
  refine Entails.trans (by sep_perm : _ ⊢
    ((ptsToU64 epPtr .full vecNoneNicheWord ∗ ptsTo (epPtr + 8#64) .full t1) ∗
     (ptsToU64 (epPtr + 0x38#64) .full vecNoneNicheWord ∗ ptsTo (epPtr + 0x40#64) .full t2)) ∗ R) ?_
  exact sepConj_mono_left _ (pure_sepConj_intro_left hb (sepConj_mono hs hr))

theorem reaches_optEpochDirection_none_prep {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (ptr : BitVec 64) {tail : List (BitVec 8)} (hb : ptr.toNat + 0x38 ≤ 2 ^ 64) (htail : tail.length = 48)
    (hsplit : P ⊢ (ptsToU64 ptr .full vecNoneNicheWord ∗ ptsTo (ptr + 8#64) .full tail) ∗ R)
    (hk : ∀ pad : List (BitVec 8), pad.length = 4 →
      Reaches onExit pc
        ((ptsToUninit ptr 8 ∗ ptsToUninit (ptr + 8#64) 8 ∗ ptsToUninit (ptr + 0x10#64) 16 ∗
          ptsToUninit (ptr + 0x20#64) 8 ∗ ptsToUninit (ptr + 0x28#64) 8 ∗
          ptsToUninit (ptr + 0x30#64) 4 ∗ ptsTo (ptr + 0x34#64) .full pad) ∗ R) post) :
    Reaches onExit pc P post := by
  have _ := hb
  have hsp_t : ptsTo (ptr + 8#64) .full tail =
      (ptsTo (ptr + 8#64) .full (tail.take 44) ∗ ptsTo (ptr + 0x34#64) .full (tail.drop 44)) := by
    conv_lhs => rw [← List.take_append_drop 44 tail]
    have h := ptsTo_append (addr := ptr + 8#64) (dq := .full)
      (bs1 := tail.take 44) (bs2 := tail.drop 44)
      (by rw [List.length_take_of_le (by omega), List.length_drop]; omega)
    rw [List.length_take_of_le (by omega),
        show (ptr + 8#64) + BitVec.ofNat 64 44 = ptr + 0x34#64 by rw [BitVec.add_assoc]; rfl] at h
    exact h
  have hjoin52 : (ptsToU64 ptr .full vecNoneNicheWord ∗ ptsTo (ptr + 8#64) .full (tail.take 44)) =
      ptsTo ptr .full (leBytes64 vecNoneNicheWord ++ tail.take 44) := by
    dsimp only [ptsToU64]
    have h := (ptsTo_append (addr := ptr) (dq := .full)
      (bs1 := leBytes64 vecNoneNicheWord) (bs2 := tail.take 44)
      (by rw [length_leBytes64, List.length_take_of_le (by omega)]; decide)).symm
    rw [length_leBytes64] at h; exact h
  have hu52 : ptsTo ptr .full (leBytes64 vecNoneNicheWord ++ tail.take 44) ⊢ |==> ptsToUninit ptr 52 := by
    have hl : (leBytes64 vecNoneNicheWord ++ tail.take 44).length = 52 := by
      rw [List.length_append, length_leBytes64, List.length_take_of_le (by omega)]
    simpa [hl] using ptsTo_uninit_of_full ptr (leBytes64 vecNoneNicheWord ++ tail.take 44)
  have h52_split : ptsToUninit ptr 52 =
      (ptsToUninit ptr 8 ∗ ptsToUninit (ptr + 8#64) 8 ∗ ptsToUninit (ptr + 0x10#64) 16 ∗
       ptsToUninit (ptr + 0x20#64) 8 ∗ ptsToUninit (ptr + 0x28#64) 8 ∗ ptsToUninit (ptr + 0x30#64) 4) := by
    have m0 : ptsToUninit ptr 52 = ptsToUninit ptr 8 ∗ ptsToUninit (ptr + 8#64) 44 :=
      (ptsToUninit_merge_step (base := ptr) (m := 8) (n := 44) (by decide)).symm
    have m1 : ptsToUninit (ptr + 8#64) 44 = ptsToUninit (ptr + 8#64) 8 ∗ ptsToUninit (ptr + 0x10#64) 36 := by
      have h := (ptsToUninit_merge_step (base := ptr + 8#64) (m := 8) (n := 36) (by decide)).symm
      rwa [BitVec.add_assoc, show (8#64 + BitVec.ofNat 64 8) = 0x10#64 from rfl] at h
    have m2 : ptsToUninit (ptr + 0x10#64) 36 = ptsToUninit (ptr + 0x10#64) 16 ∗ ptsToUninit (ptr + 0x20#64) 20 := by
      have h := (ptsToUninit_merge_step (base := ptr + 0x10#64) (m := 16) (n := 20) (by decide)).symm
      rwa [BitVec.add_assoc, show (0x10#64 + BitVec.ofNat 64 16) = 0x20#64 from rfl] at h
    have m3 : ptsToUninit (ptr + 0x20#64) 20 = ptsToUninit (ptr + 0x20#64) 8 ∗ ptsToUninit (ptr + 0x28#64) 12 := by
      have h := (ptsToUninit_merge_step (base := ptr + 0x20#64) (m := 8) (n := 12) (by decide)).symm
      rwa [BitVec.add_assoc, show (0x20#64 + BitVec.ofNat 64 8) = 0x28#64 from rfl] at h
    have m4 : ptsToUninit (ptr + 0x28#64) 12 = ptsToUninit (ptr + 0x28#64) 8 ∗ ptsToUninit (ptr + 0x30#64) 4 := by
      have h := (ptsToUninit_merge_step (base := ptr + 0x28#64) (m := 8) (n := 4) (by decide)).symm
      rwa [BitVec.add_assoc, show (0x28#64 + BitVec.ofNat 64 8) = 0x30#64 from rfl] at h
    rw [m0, m1, m2, m3, m4]
  have hbupd : (ptsToU64 ptr .full vecNoneNicheWord ∗ ptsTo (ptr + 8#64) .full tail) ⊢
      |==> (ptsToUninit ptr 52 ∗ ptsTo (ptr + 0x34#64) .full (tail.drop 44)) := by
    rw [hsp_t, ← sepConj_assoc, hjoin52]
    exact Entails.trans (sepConj_mono_left _ hu52) (bupd_frame_r _ _)
  refine reaches_bupd_head hsplit hbupd ?_
  rw [h52_split]; simp only [sepConj_assoc]
  exact Reaches.mono_pre (by sep_perm) (hk (tail.drop 44) (by rw [List.length_drop]; omega))

theorem epochDirection_default_of_writes (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) {pad : List (BitVec 8)} (hb : ptr.toNat + 0x38 ≤ 2 ^ 64) (hpad : pad.length = 4) :
    (ptsTo ptr .full (leBytes64 0#64) ∗ ptsTo (ptr + 8#64) .full (leBytes64 1#64) ∗
     ptsTo (ptr + 0x10#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
     ptsTo (ptr + 0x20#64) .full (leBytes64 1#64) ∗ ptsTo (ptr + 0x28#64) .full (leBytes64 0#64) ∗
     ptsTo (ptr + 0x30#64) .full (leBytes32 0#32) ∗ ptsTo (ptr + 0x34#64) .full pad) ⊢
      EpochDirectionPBOwn block ptr .full default := by
  have hb24 : (ptr + 0x18#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have h10 : ptsTo (ptr + 0x10#64) .full (leBytes64 0#64 ++ leBytes64 0#64) =
      (ptsToU64 (ptr + 0x10#64) .full 0#64 ∗ ptsToU64 (ptr + 0x18#64) .full 0#64) := by
    dsimp only [ptsToU64]
    have h := ptsTo_append (addr := ptr + 0x10#64) (dq := .full)
      (bs1 := leBytes64 0#64) (bs2 := leBytes64 0#64) (by simp only [length_leBytes64]; decide)
    rw [length_leBytes64, show (ptr + 0x10#64) + BitVec.ofNat 64 8 = ptr + 0x18#64 by
      rw [BitVec.add_assoc]; rfl] at h
    exact h
  rw [h10]
  have hv1 := spqrByteVecOwn_empty_of_hdr block ptr (by omega)
  have hv2 := spqrByteVecOwn_empty_of_hdr block (ptr + 0x18#64) hb24
  rw [show (ptr + 0x18#64) + 8#64 = ptr + 0x20#64 by rw [BitVec.add_assoc]; rfl,
      show (ptr + 0x18#64) + 16#64 = ptr + 0x28#64 by rw [BitVec.add_assoc]; rfl] at hv2
  unfold EpochDirectionPBOwn
  refine Entails.trans ?_ (sepExists_intro _ pad)
  refine pure_sepConj_intro_left ⟨hb, hpad⟩ ?_
  dsimp only [ptsToU64, ptsToU32] at hv1 hv2 ⊢
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo ptr .full (leBytes64 0#64) ∗ ptsTo (ptr + 8#64) .full (leBytes64 1#64) ∗
      ptsTo (ptr + 0x10#64) .full (leBytes64 0#64)) ∗
    (ptsTo (ptr + 0x18#64) .full (leBytes64 0#64) ∗ ptsTo (ptr + 0x20#64) .full (leBytes64 1#64) ∗
      ptsTo (ptr + 0x28#64) .full (leBytes64 0#64)) ∗
    ptsTo (ptr + 0x30#64) .full (leBytes32 0#32) ∗ ptsTo (ptr + 0x34#64) .full pad) ?_
  exact sepConj_mono hv1 (sepConj_mono_left _ hv2)

theorem spqrByteVecOwn_drop_bupd (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (vbs : List (BitVec 8)) :
    SpqrByteVecOwn block hdrPtr .full vbs ⊢ |==>
      ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
        ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64⌝ ∗
        ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
        ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 vbs.length) ∗
        (if cap = 0 then emp else ptsToUninit bufPtr cap ∗ block bufPtr cap) := by
  unfold SpqrByteVecOwn
  apply sepExists_elim; intro cap; apply sepExists_elim; intro bufPtr
  apply pure_sepConj_elim_left; rintro ⟨hb, hle, hcap63, hnz, _⟩
  have hbody :
      (if cap = 0 then emp
       else ptsTo bufPtr .full vbs ∗
         (if Dfrac.full = .full then
            ptsToUninit (bufPtr + BitVec.ofNat 64 vbs.length) (cap - vbs.length) ∗ block bufPtr cap
          else emp)) ⊢
      |==> (if cap = 0 then emp else ptsToUninit bufPtr cap ∗ block bufPtr cap) := by
    by_cases hc : cap = 0
    · simp only [hc, ↓reduceIte]; exact Carbon.bupd_intro _
    · simp only [hc, ↓reduceIte]
      have hm := ptsToUninit_merge_step (base := bufPtr) (m := vbs.length) (n := cap - vbs.length) (by omega)
      rw [Nat.add_sub_cancel' hle] at hm
      refine Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full bufPtr vbs)) ?_
      refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
      rw [← sepConj_assoc, hm]; exact Entails.rfl
  rw [← sepConj_assoc, ← sepConj_assoc]
  refine Entails.trans (sepConj_mono_right _ hbody) (Entails.trans (bupd_frame_l _ _) (bupd_mono ?_))
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  exact pure_sepConj_intro_left ⟨hb, hcap63, hnz⟩ (by sep_perm)

theorem hdr24_u64_to_uninit (hdrPtr w0 w1 w2 : BitVec 64) :
    (ptsToU64 hdrPtr .full w0 ∗ ptsToU64 (hdrPtr + 8#64) .full w1 ∗ ptsToU64 (hdrPtr + 16#64) .full w2) ⊢
      |==> ptsToUninit hdrPtr 24 := by
  dsimp only [ptsToU64]
  have h16 := (ptsTo_append (addr := hdrPtr) (dq := .full)
    (bs1 := leBytes64 w0) (bs2 := leBytes64 w1) (by simp only [length_leBytes64]; decide)).symm
  rw [length_leBytes64] at h16
  have h24 := (ptsTo_append (addr := hdrPtr) (dq := .full)
    (bs1 := leBytes64 w0 ++ leBytes64 w1) (bs2 := leBytes64 w2)
    (by simp only [List.length_append, length_leBytes64]; decide)).symm
  rw [List.length_append, length_leBytes64, length_leBytes64, show (8 + 8 : Nat) = 16 from rfl] at h24
  change (ptsTo hdrPtr .full (leBytes64 w0) ∗ ptsTo (hdrPtr + 8#64) .full (leBytes64 w1) ∗
    ptsTo (hdrPtr + 16#64) .full (leBytes64 w2)) ⊢ |==> ptsToUninit hdrPtr 24
  rw [← sepConj_assoc, h16, h24]
  have hl : (leBytes64 w0 ++ leBytes64 w1 ++ leBytes64 w2).length = 24 := by
    simp only [List.length_append, length_leBytes64]
  simpa [hl] using ptsTo_uninit_of_full hdrPtr (leBytes64 w0 ++ leBytes64 w1 ++ leBytes64 w2)

theorem epochDirection_drop_bupd (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (pb : EpochDirectionPB) :
    EpochDirectionPBOwn block ptr .full pb ⊢ |==>
      ∃ₛ cap1 : Nat, ∃ₛ buf1 : BitVec 64, ∃ₛ cap2 : Nat, ∃ₛ buf2 : BitVec 64,
        ⌜cap1 < 2 ^ 63 ∧ buf1 ≠ 0#64 ∧ cap2 < 2 ^ 63 ∧ buf2 ≠ 0#64⌝ ∗
        ptsToU64 ptr .full (BitVec.ofNat 64 cap1) ∗ ptsToU64 (ptr + 8#64) .full buf1 ∗
        ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 pb.next.length) ∗
        (if cap1 = 0 then emp else ptsToUninit buf1 cap1 ∗ block buf1 cap1) ∗
        ptsToU64 (ptr + 0x18#64) .full (BitVec.ofNat 64 cap2) ∗
        ptsToU64 (ptr + 0x20#64) .full buf2 ∗
        ptsToU64 (ptr + 0x28#64) .full (BitVec.ofNat 64 pb.prev.length) ∗
        (if cap2 = 0 then emp else ptsToUninit buf2 cap2 ∗ block buf2 cap2) ∗
        ptsToUninit (ptr + 0x30#64) 8 := by
  unfold EpochDirectionPBOwn; apply sepExists_elim; intro pad
  apply pure_sepConj_elim_left; rintro ⟨_, hpad⟩
  have hu1 := spqrByteVecOwn_drop_bupd block ptr pb.next
  have hu2 := spqrByteVecOwn_drop_bupd block (ptr + 0x18#64) pb.prev
  rw [show (ptr + 0x18#64) + 8#64 = ptr + 0x20#64 by rw [BitVec.add_assoc]; rfl,
      show (ptr + 0x18#64) + 16#64 = ptr + 0x28#64 by rw [BitVec.add_assoc]; rfl] at hu2
  have hu3 : (ptsToU32 (ptr + 0x30#64) .full pb.ctr ∗ ptsTo (ptr + 0x34#64) .full pad) ⊢
      |==> ptsToUninit (ptr + 0x30#64) 8 := by
    dsimp only [ptsToU32]
    have hj := (ptsTo_append (addr := ptr + 0x30#64) (dq := .full)
      (bs1 := leBytes32 pb.ctr) (bs2 := pad) (by rw [length_leBytes32, hpad]; decide)).symm
    rw [length_leBytes32, show (ptr + 0x30#64) + BitVec.ofNat 64 4 = ptr + 0x34#64 by
      rw [BitVec.add_assoc]; rfl] at hj
    rw [hj]; have hl : (leBytes32 pb.ctr ++ pad).length = 8 := by rw [List.length_append, length_leBytes32, hpad]
    simpa [hl] using ptsTo_uninit_of_full (ptr + 0x30#64) (leBytes32 pb.ctr ++ pad)
  refine Entails.trans (sepConj_mono hu1 (sepConj_mono hu2 hu3)) ?_
  refine Entails.trans (bupd_frame_r _ _)
    (Entails.trans (bupd_mono (Entails.trans (sepConj_mono_right _
      (Entails.trans (bupd_frame_r _ _) (Entails.trans (bupd_mono (bupd_frame_l _ _))
        (Entails.of_eq (Carbon.bupd_trans _))))) (bupd_frame_l _ _)))
      (Entails.trans (Entails.of_eq (Carbon.bupd_trans _)) (bupd_mono ?_)))
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro cap1
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro buf1
  rw [sepExists_sepConj_left, sepExists_sepConj_right]
  apply sepExists_elim; intro cap2
  rw [sepExists_sepConj_left, sepExists_sepConj_right]
  apply sepExists_elim; intro buf2
  rw [sepConj_assoc]
  apply pure_sepConj_elim_left; rintro ⟨_, hc1, hn1⟩
  refine Entails.trans (Entails.of_eq (Carbon.sepConj_comm _ _)) ?_
  rw [sepConj_assoc, sepConj_assoc]
  apply pure_sepConj_elim_left; rintro ⟨_, hc2, hn2⟩
  refine Entails.trans ?_ (sepExists_intro _ cap1)
  refine Entails.trans ?_ (sepExists_intro _ buf1)
  refine Entails.trans ?_ (sepExists_intro _ cap2)
  refine Entails.trans ?_ (sepExists_intro _ buf2)
  exact pure_sepConj_intro_left ⟨hc1, hn1, hc2, hn2⟩ (by sep_perm)

theorem epochDirection_hdrs_to_uninit (ptr w0 w1 w2 w3 w4 w5 : BitVec 64) :
    (ptsToU64 ptr .full w0 ∗ ptsToU64 (ptr + 8#64) .full w1 ∗ ptsToU64 (ptr + 16#64) .full w2 ∗
     ptsToU64 (ptr + 0x18#64) .full w3 ∗ ptsToU64 (ptr + 0x20#64) .full w4 ∗
     ptsToU64 (ptr + 0x28#64) .full w5 ∗ ptsToUninit (ptr + 0x30#64) 8) ⊢
      |==> ptsToUninit ptr 0x38 := by
  have hh1 := hdr24_u64_to_uninit ptr w0 w1 w2
  have hh2 := hdr24_u64_to_uninit (ptr + 0x18#64) w3 w4 w5
  rw [show (ptr + 0x18#64) + 8#64 = ptr + 0x20#64 by rw [BitVec.add_assoc]; rfl,
      show (ptr + 0x18#64) + 16#64 = ptr + 0x28#64 by rw [BitVec.add_assoc]; rfl] at hh2
  have hm1 := ptsToUninit_merge_step (base := ptr) (m := 24) (n := 24) (by decide)
  have hm2 := ptsToUninit_merge_step (base := ptr) (m := 48) (n := 8) (by decide)
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToU64 ptr .full w0 ∗ ptsToU64 (ptr + 8#64) .full w1 ∗ ptsToU64 (ptr + 16#64) .full w2) ∗
    (ptsToU64 (ptr + 0x18#64) .full w3 ∗ ptsToU64 (ptr + 0x20#64) .full w4 ∗ ptsToU64 (ptr + 0x28#64) .full w5) ∗
    ptsToUninit (ptr + 0x30#64) 8) ?_
  refine Entails.trans (sepConj_mono hh1 (sepConj_mono_left _ hh2)) ?_
  refine Entails.trans (bupd_frame_r _ _)
    (Entails.trans (bupd_mono (Entails.trans (sepConj_mono_right _ (bupd_frame_r _ _)) (bupd_frame_l _ _)))
      (Entails.trans (Entails.of_eq (Carbon.bupd_trans _)) (bupd_mono ?_)))
  rw [← sepConj_assoc, hm1, hm2]; exact Entails.rfl

theorem optEpochDirection_none_to_uninit (ptr : BitVec 64) {tail : List (BitVec 8)}
    (htail : tail.length = 48) :
    (ptsToU64 ptr .full vecNoneNicheWord ∗ ptsTo (ptr + 8#64) .full tail) ⊢
      |==> ptsToUninit ptr 0x38 := by
  dsimp only [ptsToU64]
  have hj := (ptsTo_append (addr := ptr) (dq := .full)
    (bs1 := leBytes64 vecNoneNicheWord) (bs2 := tail) (by rw [length_leBytes64, htail]; decide)).symm
  rw [length_leBytes64] at hj; rw [hj]
  have hl : (leBytes64 vecNoneNicheWord ++ tail).length = 0x38 := by
    rw [List.length_append, length_leBytes64, htail]
  simpa [hl] using ptsTo_uninit_of_full ptr (leBytes64 vecNoneNicheWord ++ tail)

theorem cap_eq_zero_of_cbz {cap : Nat} (hcap : cap < 2 ^ 63)
    (hbr : (BitVec.ofNat 64 cap == 0#64) = true) : cap = 0 := by
  have hto := congrArg BitVec.toNat (show BitVec.ofNat 64 cap = 0#64 by simpa using hbr)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hto; exact hto

theorem cap_ne_zero_of_not_cbz {cap : Nat}
    (hbr : (BitVec.ofNat 64 cap == 0#64) = false) : cap ≠ 0 := by
  intro h0; subst h0; simp at hbr

/-! ## 4. Unified Two-Mode Tag 2 Ownership (`ChainFlexOwn`) & Loop Budgets -/

/-- Flex ownership for `ChainPB`:
- `exactCap = true` (`.canon`): tracks exact `links` capacity (`0` when empty, `4` when non-empty);
- `fr = true` (`.canon` before tag 4): tracks zero-cap freshness of `nextRoot`. -/
@[expose] def ChainFlexOwn (exactCap fr : Bool) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (pb : ChainPB) : SepProp :=
  ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
    ⌜ptr.toNat + 0x50 ≤ 2 ^ 64 ∧
      pb.links.length ≤ cap ∧ cap * 112 < 2 ^ 63 ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat % 8 = 0 ∧
      bufPtr.toNat + cap * 112 ≤ 2 ^ 64 ∧
      (exactCap = true → cap = if pb.links.length = 0 then 0 else 4)⌝ ∗
    ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗
    ptsToU64 (ptr + 8#64) .full bufPtr ∗
    ptsToU64 (ptr + 0x10#64) .full (BitVec.ofNat 64 pb.links.length) ∗
    (if cap = 0 then emp
     else ChainEpochPBSliceOwn block bufPtr .full pb.links ∗
       (if Dfrac.full = .full then
          ptsToUninit (bufPtr + BitVec.ofNat 64 (pb.links.length * 112))
            ((cap - pb.links.length) * 112) ∗
          block bufPtr (cap * 112)
        else emp)) ∗
    MaybeZeroCapByteVecOwn fr block (ptr + 0x18#64) pb.nextRoot ∗
    ptsToU64 (ptr + 0x30#64) .full pb.currentEpoch ∗
    ptsToU64 (ptr + 0x38#64) .full pb.sendEpoch ∗
    OptChainParamsPBOwn (ptr + 0x40#64) .full pb.params ∗
    ptsToU32 (ptr + 0x4c#64) .full pb.direction

theorem chainFlexOwn_to_own (exactCap fr : Bool) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (pb : ChainPB) :
    ChainFlexOwn exactCap fr block ptr pb ⊢ ChainPBOwn block ptr .full pb := by
  unfold ChainFlexOwn ChainPBOwn
  apply sepExists_elim; intro cap; apply sepExists_elim; intro bufPtr
  apply pure_sepConj_elim_left; rintro ⟨h1, h2, h3, h4, h5, h6, _⟩
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6⟩ ?_
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_left _ (maybeZeroCapByteVec_to_spqrByteVecOwn fr block (ptr + 0x18#64) pb.nextRoot)))))

theorem chainPBOwn_to_flex_false (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (pb : ChainPB) :
    ChainPBOwn block ptr .full pb ⊢ ChainFlexOwn false false block ptr pb := by
  unfold ChainPBOwn ChainFlexOwn
  apply sepExists_elim; intro cap; apply sepExists_elim; intro bufPtr
  apply pure_sepConj_elim_left; rintro ⟨h1, h2, h3, h4, h5, h6⟩
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  exact pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6, fun h => nomatch h⟩ Entails.rfl

theorem epochDirectionFlex_default_of_writes (fr : Bool) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) {pad : List (BitVec 8)} (hb : ptr.toNat + 0x38 ≤ 2 ^ 64) (hpad : pad.length = 4) :
    (ptsTo ptr .full (leBytes64 0#64) ∗ ptsTo (ptr + 8#64) .full (leBytes64 1#64) ∗
     ptsTo (ptr + 0x10#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
     ptsTo (ptr + 0x20#64) .full (leBytes64 1#64) ∗ ptsTo (ptr + 0x28#64) .full (leBytes64 0#64) ∗
     ptsTo (ptr + 0x30#64) .full (leBytes32 0#32) ∗ ptsTo (ptr + 0x34#64) .full pad) ⊢
      EpochDirFlexOwn (fr, fr) block ptr default := by
  have hb24 : (ptr + 0x18#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have h10 : ptsTo (ptr + 0x10#64) .full (leBytes64 0#64 ++ leBytes64 0#64) =
      (ptsToU64 (ptr + 0x10#64) .full 0#64 ∗ ptsToU64 (ptr + 0x18#64) .full 0#64) := by
    dsimp only [ptsToU64]
    have h := ptsTo_append (addr := ptr + 0x10#64) (dq := .full)
      (bs1 := leBytes64 0#64) (bs2 := leBytes64 0#64) (by simp only [length_leBytes64]; decide)
    rw [length_leBytes64, show (ptr + 0x10#64) + BitVec.ofNat 64 8 = ptr + 0x18#64 by
      rw [BitVec.add_assoc]; rfl] at h
    exact h
  rw [h10]
  have hv1 := maybeZeroCapByteVec_of_words fr block ptr 1#64 (by omega) (by decide)
  have hv2 := maybeZeroCapByteVec_of_words fr block (ptr + 0x18#64) 1#64 hb24 (by decide)
  rw [show (ptr + 0x18#64) + 8#64 = ptr + 0x20#64 by rw [BitVec.add_assoc]; rfl,
      show (ptr + 0x18#64) + 16#64 = ptr + 0x28#64 by rw [BitVec.add_assoc]; rfl] at hv2
  unfold EpochDirFlexOwn
  refine Entails.trans ?_ (sepExists_intro _ pad)
  refine pure_sepConj_intro_left ⟨hb, hpad⟩ ?_
  dsimp only [ptsToU64, ptsToU32] at hv1 hv2 ⊢
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo ptr .full (leBytes64 0#64) ∗ ptsTo (ptr + 8#64) .full (leBytes64 1#64) ∗
      ptsTo (ptr + 0x10#64) .full (leBytes64 0#64)) ∗
    (ptsTo (ptr + 0x18#64) .full (leBytes64 0#64) ∗ ptsTo (ptr + 0x20#64) .full (leBytes64 1#64) ∗
      ptsTo (ptr + 0x28#64) .full (leBytes64 0#64)) ∗
    ptsTo (ptr + 0x30#64) .full (leBytes32 0#32) ∗ ptsTo (ptr + 0x34#64) .full pad) ?_
  exact sepConj_mono hv1 (sepConj_mono_left _ hv2)

theorem chain_epoch_grow_one_u_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrDecodeStateDeps onExit pl ctx m)
    (hdrPtr bufPtr : BitVec 64) (links : List ChainEpochPB) (pa sa : Nat)
    (hmax : links.length ≤ deps.maxEpochCap) :
    AbiCallOk onExit (pl.symAddr growOneChainEpochSym) ctx
      (chainEpochGrowOneSpecU m.Heap m.Block hdrPtr bufPtr links pa sa
        deps.growEpochPhys deps.growEpochSlots
        (112 + Nat.max deps.codec.allocStack deps.codec.reallocStack)) := by
  cases links with
  | nil =>
    have hmp : mallocPhysCost (112 * 4) ≤ deps.growEpochPhys :=
      Nat.le_trans (by unfold mallocPhysCost MMAP_THRESHOLD; decide) (Nat.le_max_left 1081344 _)
    have hms : mallocSlotsCost (112 * 4) ≤ deps.growEpochSlots := by
      unfold SpqrDecodeStateDeps.growEpochSlots mallocSlotsCost; split <;> omega
    have h448_req : 112 * 4 ≤ MAX_MALLOC_REQ := by unfold MAX_MALLOC_REQ; decide
    refine AbiCallOk.conseq
      (spec := rawVecGrowOneFreshSpec m.Heap m.Block hdrPtr bufPtr 112 pa sa deps.codec.allocStack)
      (by dsimp only [rawVecGrowOneFreshSpec, chainEpochGrowOneSpecU]
          exact Nat.add_le_add_left (Nat.le_max_left _ _) 112)
      (fun rb => ?_) (fun _ _ => ?_) (deps.grow_epoch_fresh_ok hdrPtr bufPtr pa sa)
    · dsimp only [chainEpochGrowOneSpecU, rawVecGrowOneFreshSpec, List.length_nil]
      simp only [↓reduceIte, emp_sepConj]; apply pure_sepConj_elim_left
      rintro ⟨hx0, hhdr, _, _, hpa, hsa⟩
      exact pure_sepConj_intro_left ⟨hx0, by omega, h448_req, by omega, by omega⟩ Entails.rfl
    · dsimp only [chainEpochGrowOneSpecU, rawVecGrowOneFreshSpec, List.length_nil]
      apply sepExists_elim; intro newPtr; apply pure_sepConj_elim_left; rintro ⟨hnz, hal16, _, hbnd448⟩
      refine Entails.trans ?_ (sepExists_intro _ 4)
      refine Entails.trans ?_ (sepExists_intro _ newPtr)
      refine Entails.trans ?_ (sepExists_intro _ (pa - mallocPhysCost (112 * 4)))
      refine Entails.trans ?_ (sepExists_intro _ (sa - mallocSlotsCost (112 * 4)))
      refine pure_sepConj_intro_left ⟨by decide, fun _ => rfl, by decide, hnz, by omega, hbnd448, by omega, by omega⟩ ?_
      simp only [ChainEpochPBSliceOwn, emp_sepConj, Nat.zero_mul, Nat.sub_zero,
        show newPtr + BitVec.ofNat 64 0 = newPtr from BitVec.add_zero newPtr]
      exact Entails.rfl
  | cons ep es =>
    refine AbiCallOk.conseq
      (spec := chainEpochGrowOneSpec m.Heap m.Block hdrPtr bufPtr (ep :: es) pa sa
        deps.growEpochPhys deps.growEpochSlots
        (112 + Nat.max deps.codec.allocStack deps.codec.reallocStack))
      (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => ?_)
      (chain_epoch_grow_one_ok deps hdrPtr bufPtr (ep :: es) pa sa hmax)
    dsimp only [chainEpochGrowOneSpec, chainEpochGrowOneSpecU]
    apply sepExists_elim; intro newCap; apply sepExists_elim; intro newPtr
    apply sepExists_elim; intro pa'; apply sepExists_elim; intro sa'
    apply pure_sepConj_elim_left; rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    refine Entails.trans ?_ (sepExists_intro _ newCap)
    refine Entails.trans ?_ (sepExists_intro _ newPtr)
    refine Entails.trans ?_ (sepExists_intro _ pa')
    refine Entails.trans ?_ (sepExists_intro _ sa')
    exact pure_sepConj_intro_left ⟨h1, fun h0 => by simp at h0, h2, h3, h4, h5, h6, h7⟩ Entails.rfl

private theorem pps_chainPB_mergeField (m : ChainPB) (tag : BitVec 32)
    (wt : WireType) (depth : Nat) :
    ProtoPrefixStep (fun bs => ChainPB.mergeField m tag wt bs depth) := by
  unfold ChainPB.mergeField
  refine ProtoPrefixStep.ite _ ?_ (ProtoPrefixStep.ite _ ?_ (ProtoPrefixStep.ite _ ?_
    (ProtoPrefixStep.ite _ ?_ (ProtoPrefixStep.ite _ ?_ (ProtoPrefixStep.ite _ ?_ ?_)))))
  · exact ProtoPrefixStep.bind_ok (protoPrefixStep_mergeInt32 _)
      (by rintro _ _ _ _ _ ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩) (by rintro _ _ _ _ ⟨⟩)
  · exact ProtoPrefixStep.bind_ok (protoPrefixStep_mergeUint64 _)
      (by rintro _ _ _ _ _ ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩) (by rintro _ _ _ _ ⟨⟩)
  · exact ProtoPrefixStep.bind_ok (protoPrefixStep_mergeRepeatedMessage _ _ _ _)
      (by rintro _ _ _ _ _ ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩) (by rintro _ _ _ _ ⟨⟩)
  · exact ProtoPrefixStep.bind_ok (protoPrefixStep_mergeBytes _)
      (by rintro _ _ _ _ _ ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩) (by rintro _ _ _ _ ⟨⟩)
  · exact ProtoPrefixStep.bind_ok (protoPrefixStep_mergeUint64 _)
      (by rintro _ _ _ _ _ ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩) (by rintro _ _ _ _ ⟨⟩)
  · exact ProtoPrefixStep.bind_ok (protoPrefixStep_mergeOptMessage _ _ _ _)
      (by rintro _ _ _ _ _ ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩) (by rintro _ _ _ _ ⟨⟩)
  · exact protoPrefixStep_skipField _ _ _ _

theorem top_chain_canon_peel {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx .canon heap block}
    {bs cur rest : List (BitVec 8)} {physAvail slotsAvail curPhys curSlots : Nat}
    {curM : PqRatchetState} {wt : WireType}
    (hne : cur ≠ []) (hdk : decodeKey cur = .ok ((2#32, wt), rest))
    (hb : TopLoopBudgetU d bs physAvail slotsAvail curM cur curPhys curSlots) :
    curM.chain = none ∧
    ∃ totP totS subP subS rp rs finF ch' rest',
      mergeLoopCanon PqRatchetState.mergeField pqRatchetStepCanon bs.length () default bs 0 100 =
        some ((), totP, totS) ∧
      mergeMsgCanon ChainPB.mergeField chainStepCanon wt true default rest 100 =
        some (finF, subP, subS) ∧
      mergeMessage ChainPB.mergeField wt default rest 100 = .ok (ch', rest') ∧
      mergeLoopCanon PqRatchetState.mergeField pqRatchetStepCanon rest'.length ()
          { curM with chain := some ch' } rest' 0 100 = some ((), rp, rs) ∧
      totP ≤ physAvail ∧ totS ≤ slotsAvail ∧
      physAvail - totP + (subP + rp) ≤ curPhys ∧ slotsAvail - totS + (subS + rs) ≤ curSlots := by
  obtain ⟨totP, totS, cp, cs, rp, rs, nextM, rest', htot, hsc, hmf, hnext, htP, htS, hcp, hcs⟩ :=
    topLoopBudgetU_step_peel hne hdk hb
  unfold pqRatchetStepCanon at hsc
  simp only [show (2#32 == 1#32) = false from rfl, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    beq_self_eq_true, Bool.true_and] at hsc
  rcases hch : curM.chain with _ | ch
  · simp only [hch, Option.isNone_none, ↓reduceIte] at hsc
    rcases hmc : mergeMsgCanon ChainPB.mergeField chainStepCanon wt true default rest 100 with
      _ | ⟨finF, sp, ss⟩
    · simp [hmc] at hsc
    · simp only [hmc, Option.some.injEq, Prod.mk.injEq] at hsc
      rcases hsc with ⟨_, rfl, rfl⟩
      simp only [PqRatchetState.mergeField, show (2#32 == 1#32) = false from rfl,
        Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hch, mergeOptMessage, Option.getD_none,
        Bind.bind, Except.bind] at hmf
      rcases hmm : mergeMessage ChainPB.mergeField wt default rest 100 with _ | ⟨ch', r'⟩
      · simp [hmm] at hmf
      · simp only [hmm, Except.ok.injEq, Prod.mk.injEq] at hmf
        rcases hmf with ⟨rfl, rfl⟩
        exact ⟨rfl, totP, totS, sp, ss, rp, rs, finF, ch', r', htot, rfl, rfl, hnext, htP, htS, hcp, hcs⟩
  · simp [hch] at hsc

/-- Unified loop budget invariant for inlined `ChainPB::merge` (`depth = 99`). -/
@[expose] def ChLoopBudgetU {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (d : SpqrDecodeStateDepsU onExit pl ctx mode heap block)
    (bs : List (BitVec 8)) (physAvail slotsAvail paBase saBase : Nat)
    (rest_ch0 : List (BitVec 8)) (len_ch : BitVec 64)
    (fr : Bool) (curCh : ChainPB) (cur_ch : List (BitVec 8)) (pa_ch sa_ch : Nat) : Prop :=
  match mode with
  | .linear =>
    d.physNeedU bs ≤ physAvail ∧ d.slotsNeedU bs ≤ slotsAvail ∧
    physAvail - d.topStepPhys * (bs.length - cur_ch.length) ≤ pa_ch ∧
    slotsAvail - d.topStepSlots * (bs.length - cur_ch.length) ≤ sa_ch
  | .canon =>
    ∃ finF remP remS,
      mergeLoopCanon ChainPB.mergeField chainStepCanon
        (cur_ch.length - (rest_ch0.length - len_ch.toNat)) fr curCh cur_ch
        (rest_ch0.length - len_ch.toNat) 99 = some (finF, remP, remS) ∧
      paBase + remP ≤ pa_ch ∧ saBase + remS ≤ sa_ch

theorem chLoopBudgetU_enter {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx mode heap block}
    {bs cur rest rest_ch0 : List (BitVec 8)} {len_ch : BitVec 64}
    {physAvail slotsAvail curPhys curSlots : Nat} {curM : PqRatchetState} {ch0 : ChainPB}
    (hch0 : ch0 = curM.chain.getD default)
    (hne : cur ≠ []) (hdk : decodeKey cur = .ok ((2#32, .lengthDelimited), rest))
    (hr_lt_cur : rest.length < cur.length)
    (hdv0 : decodeVarint rest = .ok (len_ch, rest_ch0)) (hr0_lt : rest_ch0.length < rest.length)
    (_hlen_le : len_ch.toNat ≤ rest_ch0.length)
    (hb : TopLoopBudgetU d bs physAvail slotsAvail curM cur curPhys curSlots) :
    ∃ paBase saBase,
      ChLoopBudgetU d bs physAvail slotsAvail paBase saBase rest_ch0 len_ch
        (mode == .canon) ch0 rest_ch0 curPhys curSlots ∧
      (∀ ch' pa_ch sa_ch,
        mergeMessage ChainPB.mergeField .lengthDelimited ch0 rest 100 = .ok (ch', rest_ch0.drop len_ch.toNat) →
        (mode = .linear →
          physAvail - d.topStepPhys * (bs.length - (rest_ch0.drop len_ch.toNat).length) ≤ pa_ch ∧
          slotsAvail - d.topStepSlots * (bs.length - (rest_ch0.drop len_ch.toNat).length) ≤ sa_ch) →
        (mode = .canon → paBase ≤ pa_ch ∧ saBase ≤ sa_ch) →
        TopLoopBudgetU d bs physAvail slotsAvail { curM with chain := some ch' }
          (rest_ch0.drop len_ch.toNat) pa_ch sa_ch) := by
  cases mode with
  | linear =>
    rcases hb with ⟨hp_in, hs_in, hpa_cur, hsa_cur⟩
    refine ⟨0, 0, ?_, fun ch' pa_ch sa_ch _ hlin _ => ⟨hp_in, hs_in, (hlin rfl).1, (hlin rfl).2⟩⟩
    have hm1 := Nat.mul_le_mul_left d.topStepPhys (show bs.length - cur.length ≤ bs.length - rest_ch0.length by omega)
    have hm2 := Nat.mul_le_mul_left d.topStepSlots (show bs.length - cur.length ≤ bs.length - rest_ch0.length by omega)
    exact ⟨hp_in, hs_in, by omega, by omega⟩
  | canon =>
    obtain ⟨hch_none, totP, totS, subP, subS, rp, rs, finF, ch1, r1, htot, hmc, hmm1, hnext, htP, htS, hcp, hcs⟩ :=
      top_chain_canon_peel hne hdk hb
    have hch0_def : ch0 = default := by rw [hch0, hch_none]; rfl
    subst hch0_def
    obtain ⟨_, len', r0', finF', p', s', hdv', _, hmc', hml'⟩ :=
      msgCanon_entry_props (by rw [hmc]; rfl)
    rw [hdv0] at hdv'; simp only [Except.ok.injEq, Prod.mk.injEq] at hdv'; rcases hdv' with ⟨rfl, rfl⟩
    rw [hmc] at hmc'; simp only [Option.some.injEq, Prod.mk.injEq] at hmc'; rcases hmc' with ⟨rfl, rfl, rfl⟩
    refine ⟨physAvail - totP + rp, slotsAvail - totS + rs, ?_, ?_⟩
    · dsimp only [ChLoopBudgetU]
      rw [show (BudgetMode.canon == BudgetMode.canon) = true from rfl]
      exact ⟨finF, subP, subS, hml', by omega, by omega⟩
    · intro ch' pa_ch sa_ch hmm _ hcan
      rw [hmm] at hmm1; simp only [Except.ok.injEq, Prod.mk.injEq] at hmm1
      rcases hmm1 with ⟨rfl, rfl⟩
      have ⟨hpa, hsa⟩ := hcan rfl
      exact ⟨totP, totS, rp, rs, htot, hnext, htP, htS, hpa, hsa⟩

theorem chLoopBudgetU_exit {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx mode heap block}
    {bs rest_ch0 cur_ch : List (BitVec 8)} {len_ch : BitVec 64}
    {physAvail slotsAvail paBase saBase pa_ch sa_ch : Nat} {fr : Bool} {curCh : ChainPB}
    (_hlen_le : len_ch.toNat ≤ rest_ch0.length) (heq_lim : cur_ch.length = rest_ch0.length - len_ch.toNat)
    (hb : ChLoopBudgetU d bs physAvail slotsAvail paBase saBase rest_ch0 len_ch fr curCh cur_ch pa_ch sa_ch) :
    (mode = .linear →
      physAvail - d.topStepPhys * (bs.length - (rest_ch0.drop len_ch.toNat).length) ≤ pa_ch ∧
      slotsAvail - d.topStepSlots * (bs.length - (rest_ch0.drop len_ch.toNat).length) ≤ sa_ch) ∧
    (mode = .canon → paBase ≤ pa_ch ∧ saBase ≤ sa_ch) := by
  cases mode with
  | linear =>
    have hdrop : (rest_ch0.drop len_ch.toNat).length = cur_ch.length := by rw [List.length_drop]; omega
    exact ⟨fun _ => by rw [hdrop]; exact ⟨hb.2.2.1, hb.2.2.2⟩, fun h => nomatch h⟩
  | canon =>
    rcases hb with ⟨finF, remP, remS, hml, hpa, hsa⟩
    rw [mergeLoopCanon.eq_def] at hml
    simp only [heq_lim, Nat.le_refl, ↓reduceIte, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hml
    rcases hml with ⟨_, rfl, rfl⟩
    exact ⟨(fun h => nomatch h), fun _ => ⟨by omega, by omega⟩⟩

theorem chLoopBudgetU_lin_of_eof {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx mode heap block}
    {bs rest_ch0 cur_ch : List (BitVec 8)} {len_ch : BitVec 64}
    {physAvail slotsAvail paBase saBase pa_ch sa_ch : Nat} {fr : Bool} {curCh : ChainPB}
    (hle_lim : cur_ch.length ≤ rest_ch0.length - len_ch.toNat)
    (hne_lim : cur_ch.length ≠ rest_ch0.length - len_ch.toNat)
    (hb : ChLoopBudgetU d bs physAvail slotsAvail paBase saBase rest_ch0 len_ch fr curCh cur_ch pa_ch sa_ch) :
    mode = .linear := by
  cases mode with
  | linear => rfl
  | canon =>
    rcases hb with ⟨_, _, _, hml, _, _⟩
    rw [mergeLoopCanon.eq_def] at hml; simp [hle_lim, hne_lim] at hml

theorem chLoopBudgetU_has_varint {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx mode heap block}
    {bs rest_ch0 cur_ch : List (BitVec 8)} {len_ch : BitVec 64}
    {physAvail slotsAvail paBase saBase pa_ch sa_ch : Nat} {fr : Bool} {curCh : ChainPB}
    (hcur_le_bs : cur_ch.length ≤ bs.length) (hgt : rest_ch0.length - len_ch.toNat < cur_ch.length)
    (hb : ChLoopBudgetU d bs physAvail slotsAvail paBase saBase rest_ch0 len_ch fr curCh cur_ch pa_ch sa_ch) :
    d.codec.varintPhys ≤ pa_ch ∧ d.codec.varintSlots ≤ sa_ch ∧
    (mode = .linear ∨ ∃ kv r, decodeVarint cur_ch = .ok (kv, r)) := by
  cases mode with
  | linear =>
    rcases hb with ⟨hp_in, hs_in, hpa, hsa⟩
    have hsl_p := top_linear_slack (sLen := cur_ch.length) hcur_le_bs hp_in hpa
    have hsl_s := top_linear_slack (sLen := cur_ch.length) hcur_le_bs hs_in hsa
    have hep := d.codec.errPhys_bounds; have hes := d.codec.errSlots_bounds
    exact ⟨by omega, by omega, Or.inl rfl⟩
  | canon =>
    have ⟨hvp, hvs⟩ := d.codec.h_canon_varint rfl
    rcases hb with ⟨_, _, _, hml, _, _⟩
    obtain ⟨f', hf'⟩ : ∃ f', cur_ch.length - (rest_ch0.length - len_ch.toNat) = f' + 1 :=
      ⟨cur_ch.length - (rest_ch0.length - len_ch.toNat) - 1, by omega⟩
    rw [hf', mergeLoopCanon.eq_def] at hml
    simp only [show ¬ (cur_ch.length ≤ rest_ch0.length - len_ch.toNat) by omega, ↓reduceIte] at hml
    rcases hdv : decodeVarint cur_ch with _ | ⟨kv, r⟩
    · simp [decodeKey, hdv, Bind.bind, Except.bind, Except.toOption] at hml
    · exact ⟨by omega, by omega, Or.inr ⟨kv, r, rfl⟩⟩

theorem chLoopBudgetU_lin_of_dk_err {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx mode heap block}
    {bs rest_ch0 cur_ch : List (BitVec 8)} {len_ch : BitVec 64}
    {physAvail slotsAvail paBase saBase pa_ch sa_ch : Nat} {fr : Bool} {curCh : ChainPB}
    (hgt : rest_ch0.length - len_ch.toNat < cur_ch.length)
    (hdk_err : (decodeKey cur_ch).toOption = none)
    (hb : ChLoopBudgetU d bs physAvail slotsAvail paBase saBase rest_ch0 len_ch fr curCh cur_ch pa_ch sa_ch) :
    mode = .linear := by
  cases mode with
  | linear => rfl
  | canon =>
    rcases hb with ⟨_, _, _, hml, _, _⟩
    obtain ⟨f', hf'⟩ : ∃ f', cur_ch.length - (rest_ch0.length - len_ch.toNat) = f' + 1 :=
      ⟨cur_ch.length - (rest_ch0.length - len_ch.toNat) - 1, by omega⟩
    rw [hf', mergeLoopCanon.eq_def] at hml
    simp [show ¬ (cur_ch.length ≤ rest_ch0.length - len_ch.toNat) by omega, hdk_err] at hml

theorem chLoopBudgetU_step_peel {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx .canon heap block}
    {bs rest_ch0 cur_ch rest_f : List (BitVec 8)} {len_ch : BitVec 64}
    {physAvail slotsAvail paBase saBase pa_ch sa_ch : Nat} {fr : Bool} {curCh : ChainPB}
    {tag : BitVec 32} {wt_f : WireType}
    (hgt : rest_ch0.length - len_ch.toNat < cur_ch.length)
    (hdk : decodeKey cur_ch = .ok ((tag, wt_f), rest_f))
    (hb : ChLoopBudgetU d bs physAvail slotsAvail paBase saBase rest_ch0 len_ch fr curCh cur_ch pa_ch sa_ch) :
    ∃ nextF cp cs nextCh rest_f' finF rp rs,
      chainStepCanon fr curCh tag wt_f rest_f = some (nextF, cp, cs) ∧
      ChainPB.mergeField curCh tag wt_f rest_f 99 = .ok (nextCh, rest_f') ∧
      mergeLoopCanon ChainPB.mergeField chainStepCanon
        (rest_f'.length - (rest_ch0.length - len_ch.toNat)) nextF nextCh rest_f'
        (rest_ch0.length - len_ch.toNat) 99 = some (finF, rp, rs) ∧
      paBase + (cp + rp) ≤ pa_ch ∧ saBase + (cs + rs) ≤ sa_ch := by
  rcases hb with ⟨finF, remP, remS, hml, hpa, hsa⟩
  obtain ⟨f', hf'⟩ : ∃ f', cur_ch.length - (rest_ch0.length - len_ch.toNat) = f' + 1 :=
    ⟨cur_ch.length - (rest_ch0.length - len_ch.toNat) - 1, by omega⟩
  rw [hf', mergeLoopCanon.eq_def] at hml
  simp only [show ¬ (cur_ch.length ≤ rest_ch0.length - len_ch.toNat) by omega, ↓reduceIte, hdk, Except.toOption] at hml
  rcases hsc : chainStepCanon fr curCh tag wt_f rest_f with _ | ⟨nextF, cp, cs⟩
  · simp [hsc] at hml
  · simp only [hsc] at hml
    rcases hmf : ChainPB.mergeField curCh tag wt_f rest_f 99 with _ | ⟨nextCh, rest_f'⟩
    · simp [hmf] at hml
    · simp only [hmf] at hml
      have hlt1 := decodeKey_length_lt hdk
      have hle2 := (pps_chainPB_mergeField curCh tag wt_f 99).length_le hmf
      rw [mergeLoopCanon_fuel pps_chainPB_mergeField
        (rest_f'.length - (rest_ch0.length - len_ch.toNat)) rest_f'
        (rest_ch0.length - len_ch.toNat) f' (rest_f'.length - (rest_ch0.length - len_ch.toNat))
        nextF nextCh 99 (Nat.le_refl _) (by omega) (Nat.le_refl _)] at hml
      rcases hnext : mergeLoopCanon ChainPB.mergeField chainStepCanon
          (rest_f'.length - (rest_ch0.length - len_ch.toNat)) nextF nextCh rest_f'
          (rest_ch0.length - len_ch.toNat) 99 with _ | ⟨finF', rp, rs⟩
      · simp [hnext] at hml
      · simp only [hnext, Option.some.injEq, Prod.mk.injEq] at hml
        rcases hml with ⟨rfl, rfl, rfl⟩
        exact ⟨nextF, cp, cs, nextCh, rest_f', finF', rp, rs, rfl, rfl, hnext, hpa, hsa⟩

theorem chLoopBudgetU_lin_of_field_err {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx mode heap block}
    {bs rest_ch0 cur_ch rest_f : List (BitVec 8)} {len_ch : BitVec 64}
    {physAvail slotsAvail paBase saBase pa_ch sa_ch : Nat} {fr : Bool} {curCh : ChainPB}
    {tag : BitVec 32} {wt_f : WireType} {e : DecodeErr}
    (hgt : rest_ch0.length - len_ch.toNat < cur_ch.length)
    (hdk : decodeKey cur_ch = .ok ((tag, wt_f), rest_f))
    (herr : ChainPB.mergeField curCh tag wt_f rest_f 99 = .error e)
    (hb : ChLoopBudgetU d bs physAvail slotsAvail paBase saBase rest_ch0 len_ch fr curCh cur_ch pa_ch sa_ch) :
    mode = .linear := by
  cases mode with
  | linear => rfl
  | canon =>
    obtain ⟨_, _, _, _, _, _, _, _, _, hmf, _, _, _⟩ := chLoopBudgetU_step_peel hgt hdk hb
    rw [herr] at hmf; cases hmf

theorem chLoopBudgetU_lin_of_skip {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx mode heap block}
    {bs rest_ch0 cur_ch rest_f : List (BitVec 8)} {len_ch : BitVec 64}
    {physAvail slotsAvail paBase saBase pa_ch sa_ch : Nat} {fr : Bool} {curCh : ChainPB}
    {tag : BitVec 32} {wt_f : WireType}
    (hgt : rest_ch0.length - len_ch.toNat < cur_ch.length)
    (hdk : decodeKey cur_ch = .ok ((tag, wt_f), rest_f))
    (hne : tag ≠ 1#32 ∧ tag ≠ 2#32 ∧ tag ≠ 3#32 ∧ tag ≠ 4#32 ∧ tag ≠ 5#32 ∧ tag ≠ 6#32)
    (hb : ChLoopBudgetU d bs physAvail slotsAvail paBase saBase rest_ch0 len_ch fr curCh cur_ch pa_ch sa_ch) :
    mode = .linear := by
  cases mode with
  | linear => rfl
  | canon =>
    obtain ⟨_, _, _, _, _, _, _, _, hsc, _, _, _, _⟩ := chLoopBudgetU_step_peel hgt hdk hb
    rcases hne with ⟨h1, h2, h3, h4, h5, h6⟩
    unfold chainStepCanon at hsc
    simp [beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3,
      beq_false_of_ne h4, beq_false_of_ne h5, beq_false_of_ne h6] at hsc

theorem chLoopBudgetU_varint_field_has_dv {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx mode heap block}
    {bs rest_ch0 cur_ch rest_f : List (BitVec 8)} {len_ch : BitVec 64}
    {physAvail slotsAvail paBase saBase pa_ch sa_ch : Nat} {fr : Bool} {curCh : ChainPB}
    {tag : BitVec 32}
    (hcur_le_bs : cur_ch.length ≤ bs.length) (hgt : rest_ch0.length - len_ch.toNat < cur_ch.length)
    (htag : tag = 1#32 ∨ tag = 2#32 ∨ tag = 5#32)
    (hdk : decodeKey cur_ch = .ok ((tag, .varint), rest_f))
    (hb : ChLoopBudgetU d bs physAvail slotsAvail paBase saBase rest_ch0 len_ch fr curCh cur_ch pa_ch sa_ch) :
    d.codec.varintPhys ≤ pa_ch ∧ d.codec.varintSlots ≤ sa_ch ∧
    (mode = .linear ∨ ∃ v r, decodeVarint rest_f = .ok (v, r)) := by
  cases mode with
  | linear =>
    rcases hb with ⟨hp_in, hs_in, hpa, hsa⟩
    have hsl_p := top_linear_slack (sLen := cur_ch.length) hcur_le_bs hp_in hpa
    have hsl_s := top_linear_slack (sLen := cur_ch.length) hcur_le_bs hs_in hsa
    have hep := d.codec.errPhys_bounds; have hes := d.codec.errSlots_bounds
    exact ⟨by omega, by omega, Or.inl rfl⟩
  | canon =>
    have ⟨hvp, hvs⟩ := d.codec.h_canon_varint rfl
    obtain ⟨_, _, _, _, _, _, _, _, _, hmf, _, _, _⟩ := chLoopBudgetU_step_peel hgt hdk hb
    refine ⟨by omega, by omega, Or.inr ?_⟩
    rcases hdv : decodeVarint rest_f with _ | ⟨v, r⟩
    · rcases htag with rfl | rfl | rfl <;>
        simp [ChainPB.mergeField, CryptoVerification.LibsignalSpqrV1.Proto.mergeInt32,
          CryptoVerification.LibsignalSpqrV1.Proto.mergeUint64,
          CryptoVerification.LibsignalSpqrV1.Proto.checkWireType, hdv, Bind.bind, Except.bind] at hmf
    · exact ⟨v, r, rfl⟩

theorem chLoopBudgetU_varint_advance {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx mode heap block}
    {bs rest_ch0 cur_ch rest_f rest_f' : List (BitVec 8)} {len_ch : BitVec 64}
    {physAvail slotsAvail paBase saBase pa_ch sa_ch : Nat} {fr : Bool} {curCh nextCh : ChainPB}
    {tag : BitVec 32}
    (hcur_le_bs : cur_ch.length ≤ bs.length) (hgt : rest_ch0.length - len_ch.toNat < cur_ch.length)
    (hlt' : rest_f'.length ≤ cur_ch.length)
    (htag : tag = 1#32 ∨ tag = 2#32 ∨ tag = 5#32)
    (hdk : decodeKey cur_ch = .ok ((tag, .varint), rest_f))
    (hmf : ChainPB.mergeField curCh tag .varint rest_f 99 = .ok (nextCh, rest_f'))
    (hb : ChLoopBudgetU d bs physAvail slotsAvail paBase saBase rest_ch0 len_ch fr curCh cur_ch pa_ch sa_ch) :
    ChLoopBudgetU d bs physAvail slotsAvail paBase saBase rest_ch0 len_ch fr nextCh rest_f' pa_ch sa_ch := by
  cases mode with
  | linear =>
    rcases hb with ⟨hp_in, hs_in, hpa, hsa⟩
    exact ⟨hp_in, hs_in,
      top_linear_advance hcur_le_bs hlt' (cost := 0) (by omega) hpa (by omega),
      top_linear_advance hcur_le_bs hlt' (cost := 0) (by omega) hsa (by omega)⟩
  | canon =>
    obtain ⟨nextF, cp, cs, nc, r', finF, rp, rs, hsc, hmf1, hnext, hpa, hsa⟩ :=
      chLoopBudgetU_step_peel hgt hdk hb
    rw [hmf] at hmf1; simp only [Except.ok.injEq, Prod.mk.injEq] at hmf1; rcases hmf1 with ⟨rfl, rfl⟩
    unfold chainStepCanon at hsc
    rcases htag with rfl | rfl | rfl <;>
      (simp only [beq_self_eq_true, Bool.true_or, Bool.or_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsc;
       rcases hsc with ⟨rfl, rfl, rfl⟩; exact ⟨finF, rp, rs, hnext, by omega, by omega⟩)

theorem chLoopBudgetU_bytes_step {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx mode heap block}
    {bs rest_ch0 cur_ch rest_f : List (BitVec 8)} {len_ch : BitVec 64}
    {physAvail slotsAvail paBase saBase pa_ch sa_ch : Nat} {fr : Bool} {curCh : ChainPB}
    {wt_f : WireType}
    (hcur_le_bs : cur_ch.length ≤ bs.length) (hgt : rest_ch0.length - len_ch.toNat < cur_ch.length)
    (hdk : decodeKey cur_ch = .ok ((4#32, wt_f), rest_f))
    (hb : ChLoopBudgetU d bs physAvail slotsAvail paBase saBase rest_ch0 len_ch fr curCh cur_ch pa_ch sa_ch) :
    bytesCostP mode d.codec.bytesPhys wt_f rest_f ≤ pa_ch ∧
    bytesCostS mode d.codec.bytesSlots wt_f rest_f ≤ sa_ch ∧
    (mode = .canon → fr = true ∧ ∃ newBs r', mergeBytes wt_f rest_f = .ok (newBs, r')) := by
  cases mode with
  | linear =>
    rcases hb with ⟨hp_in, hs_in, hpa, hsa⟩
    have hsl_p := top_linear_slack (sLen := cur_ch.length) hcur_le_bs hp_in hpa
    have hsl_s := top_linear_slack (sLen := cur_ch.length) hcur_le_bs hs_in hsa
    have h1_p : d.codec.stepPhys ≤ d.topStepPhys * cur_ch.length :=
      Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm)
        (Nat.mul_le_mul_left d.topStepPhys (by omega)))
    have h1_s : d.codec.stepSlots ≤ d.topStepSlots * cur_ch.length :=
      Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm)
        (Nat.mul_le_mul_left d.topStepSlots (by omega)))
    have hsp := d.codec.stepPhys_bounds; have hss := d.codec.stepSlots_bounds
    dsimp only [bytesCostP, bytesCostS]
    exact ⟨by omega, by omega, fun h => nomatch h⟩
  | canon =>
    obtain ⟨_, cp, cs, _, _, _, rp, rs, hsc, _, _, hpa, hsa⟩ := chLoopBudgetU_step_peel hgt hdk hb
    unfold chainStepCanon at hsc
    simp only [show (4#32 == 1#32) = false from rfl, show (4#32 == 2#32) = false from rfl,
      show (4#32 == 5#32) = false from rfl, show (4#32 == 3#32) = false from rfl,
      beq_self_eq_true, Bool.or_self, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hsc
    rcases hfr : fr with _ | _
    · simp [hfr] at hsc
    · simp only [hfr, Bool.true_and] at hsc
      rcases hmb : mergeBytes wt_f rest_f with _ | ⟨nb, r'⟩
      · simp [hmb, Except.toOption] at hsc
      · simp only [hmb, Except.toOption, Option.isSome_some, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsc
        rcases hsc with ⟨_, rfl, rfl⟩
        dsimp only [bytesCostP, bytesCostS]
        exact ⟨by omega, by omega, fun _ => ⟨rfl, nb, r', rfl⟩⟩

theorem chLoopBudgetU_bytes_advance {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx mode heap block}
    {bs rest_ch0 cur_ch rest_f rest_f' : List (BitVec 8)} {len_ch : BitVec 64}
    {physAvail slotsAvail paBase saBase pa_ch sa_ch pa' sa' : Nat} {fr : Bool} {curCh : ChainPB}
    {wt_f : WireType} {newBs : List (BitVec 8)}
    (hcur_le_bs : cur_ch.length ≤ bs.length) (hgt : rest_ch0.length - len_ch.toNat < cur_ch.length)
    (hlt' : rest_f'.length < cur_ch.length)
    (hdk : decodeKey cur_ch = .ok ((4#32, wt_f), rest_f))
    (hmb : mergeBytes wt_f rest_f = .ok (newBs, rest_f'))
    (hpa_sub : pa_ch - bytesCostP mode d.codec.bytesPhys wt_f rest_f ≤ pa')
    (hsa_sub : sa_ch - bytesCostS mode d.codec.bytesSlots wt_f rest_f ≤ sa')
    (hb : ChLoopBudgetU d bs physAvail slotsAvail paBase saBase rest_ch0 len_ch fr curCh cur_ch pa_ch sa_ch) :
    ChLoopBudgetU d bs physAvail slotsAvail paBase saBase rest_ch0 len_ch false
      { curCh with nextRoot := newBs } rest_f' pa' sa' := by
  cases mode with
  | linear =>
    rcases hb with ⟨hp_in, hs_in, hpa, hsa⟩
    dsimp only [bytesCostP, bytesCostS] at hpa_sub hsa_sub
    have hsp := d.codec.stepPhys_bounds; have hss := d.codec.stepSlots_bounds
    have hcost_p : d.codec.bytesPhys ≤ d.topStepPhys * (cur_ch.length - rest_f'.length) :=
      Nat.le_trans (by dsimp only [SpqrDecodeStateDepsU.topStepPhys]; omega)
        (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ (by omega)))
    have hcost_s : d.codec.bytesSlots ≤ d.topStepSlots * (cur_ch.length - rest_f'.length) :=
      Nat.le_trans (by dsimp only [SpqrDecodeStateDepsU.topStepSlots]; omega)
        (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ (by omega)))
    exact ⟨hp_in, hs_in,
      top_linear_advance hcur_le_bs (Nat.le_of_lt hlt') hcost_p hpa hpa_sub,
      top_linear_advance hcur_le_bs (Nat.le_of_lt hlt') hcost_s hsa hsa_sub⟩
  | canon =>
    obtain ⟨nextF, cp, cs, nc, r', finF, rp, rs, hsc, hmf1, hnext, hpa, hsa⟩ :=
      chLoopBudgetU_step_peel hgt hdk hb
    have hmf : ChainPB.mergeField curCh 4#32 wt_f rest_f 99 = .ok ({ curCh with nextRoot := newBs }, rest_f') := by
      simp [ChainPB.mergeField, hmb, Bind.bind, Except.bind]
    rw [hmf] at hmf1; simp only [Except.ok.injEq, Prod.mk.injEq] at hmf1; rcases hmf1 with ⟨rfl, rfl⟩
    unfold chainStepCanon at hsc
    simp only [show (4#32 == 1#32) = false from rfl, show (4#32 == 2#32) = false from rfl,
      show (4#32 == 5#32) = false from rfl, show (4#32 == 3#32) = false from rfl,
      beq_self_eq_true, Bool.or_self, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      hmb, Except.toOption, Option.isSome_some, Bool.and_true] at hsc
    rcases hfr : fr with _ | _
    · simp [hfr] at hsc
    · simp only [hfr, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsc
      rcases hsc with ⟨rfl, rfl, rfl⟩
      dsimp only [bytesCostP, bytesCostS] at hpa_sub hsa_sub
      exact ⟨finF, rp, rs, hnext, by omega, by omega⟩

theorem chLoopBudgetU_params_step {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx mode heap block}
    {bs rest_ch0 cur_ch rest_f : List (BitVec 8)} {len_ch : BitVec 64}
    {physAvail slotsAvail paBase saBase pa_ch sa_ch : Nat} {fr : Bool} {curCh : ChainPB}
    {cp0 : ChainParamsPB} {wt_f : WireType}
    (hcp0 : cp0 = curCh.params.getD default)
    (hcur_le_bs : cur_ch.length ≤ bs.length) (hgt : rest_ch0.length - len_ch.toNat < cur_ch.length)
    (hlt_dv : rest_f.length < cur_ch.length)
    (hdk : decodeKey cur_ch = .ok ((6#32, wt_f), rest_f))
    (hb : ChLoopBudgetU d bs physAvail slotsAvail paBase saBase rest_ch0 len_ch fr curCh cur_ch pa_ch sa_ch) :
    msgPhysNeedU mode ChainParamsPB.mergeField chainParamsStepCanon d.codec.stepPhys d.codec.errPhys
      1 wt_f () cp0 rest_f 99 ≤ pa_ch ∧
    msgSlotsNeedU mode ChainParamsPB.mergeField chainParamsStepCanon d.codec.stepSlots d.codec.errSlots
      1 wt_f () cp0 rest_f 99 ≤ sa_ch ∧
    (mode = .canon → curCh.params = none ∧
      (mergeMsgCanon ChainParamsPB.mergeField chainParamsStepCanon wt_f () cp0 rest_f 99).isSome = true) := by
  cases mode with
  | linear =>
    rcases hb with ⟨hp_in, hs_in, hpa, hsa⟩
    have hsl_p := top_linear_slack (sLen := cur_ch.length) hcur_le_bs hp_in hpa
    have hsl_s := top_linear_slack (sLen := cur_ch.length) hcur_le_bs hs_in hsa
    have hp_lin := mergePhysNeed_le_linear ChainParamsPB.mergeField d.codec.stepPhys d.codec.errPhys 1 wt_f cp0 rest_f 99
    have hs_lin := mergePhysNeed_le_linear ChainParamsPB.mergeField d.codec.stepSlots d.codec.errSlots 1 wt_f cp0 rest_f 99
    have hp_mul : d.codec.stepPhys * rest_f.length + d.codec.stepPhys ≤ d.topStepPhys * cur_ch.length := by
      have := Nat.mul_le_mul_left d.codec.stepPhys (show rest_f.length + 1 ≤ cur_ch.length by omega)
      rw [Nat.mul_add, Nat.mul_one] at this
      exact Nat.le_trans this (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    have hs_mul : d.codec.stepSlots * rest_f.length + d.codec.stepSlots ≤ d.topStepSlots * cur_ch.length := by
      have := Nat.mul_le_mul_left d.codec.stepSlots (show rest_f.length + 1 ≤ cur_ch.length by omega)
      rw [Nat.mul_add, Nat.mul_one] at this
      exact Nat.le_trans this (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    dsimp only [msgPhysNeedU, msgSlotsNeedU, mergeSlotsNeed]
    exact ⟨by omega, by omega, fun h => nomatch h⟩
  | canon =>
    obtain ⟨_, cp, cs, _, _, _, rp, rs, hsc, _, _, hpa, hsa⟩ := chLoopBudgetU_step_peel hgt hdk hb
    unfold chainStepCanon at hsc
    simp only [show (6#32 == 1#32) = false from rfl, show (6#32 == 2#32) = false from rfl,
      show (6#32 == 5#32) = false from rfl, show (6#32 == 3#32) = false from rfl,
      show (6#32 == 4#32) = false from rfl, beq_self_eq_true, Bool.or_self,
      Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at hsc
    rcases hp_opt : curCh.params with _ | _
    · simp only [hp_opt, Option.isNone_none, ↓reduceIte] at hsc
      have hcp0_def : cp0 = default := by rw [hcp0, hp_opt]; rfl
      subst hcp0_def
      rcases hmc : mergeMsgCanon ChainParamsPB.mergeField chainParamsStepCanon wt_f () default rest_f 99 with
        _ | ⟨u, sp, ss⟩
      · simp [hmc] at hsc
      · simp only [hmc, Option.some.injEq, Prod.mk.injEq] at hsc
        rcases hsc with ⟨_, rfl, rfl⟩
        dsimp only [msgPhysNeedU, msgSlotsNeedU]
        rw [hmc]; dsimp only
        exact ⟨by omega, by omega, fun _ => ⟨rfl, rfl⟩⟩
    · simp [hp_opt] at hsc

theorem chLoopBudgetU_params_advance {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx mode heap block}
    {bs rest_ch0 cur_ch rest_f rest_f' : List (BitVec 8)} {len_ch : BitVec 64}
    {physAvail slotsAvail paBase saBase pa_ch sa_ch pa' sa' : Nat} {fr : Bool} {curCh : ChainPB}
    {cp0 cp' : ChainParamsPB} {wt_f : WireType}
    (hcp0 : cp0 = curCh.params.getD default)
    (hcur_le_bs : cur_ch.length ≤ bs.length) (hgt : rest_ch0.length - len_ch.toNat < cur_ch.length)
    (hlt_dv : rest_f.length < cur_ch.length) (hle' : rest_f'.length ≤ rest_f.length)
    (hdk : decodeKey cur_ch = .ok ((6#32, wt_f), rest_f))
    (hm_cp : mergeMessage ChainParamsPB.mergeField wt_f cp0 rest_f 99 = .ok (cp', rest_f'))
    (hpa_sub : pa_ch - msgPhysNeedU mode ChainParamsPB.mergeField chainParamsStepCanon
      d.codec.stepPhys d.codec.errPhys 1 wt_f () cp0 rest_f 99 ≤ pa')
    (hsa_sub : sa_ch - msgSlotsNeedU mode ChainParamsPB.mergeField chainParamsStepCanon
      d.codec.stepSlots d.codec.errSlots 1 wt_f () cp0 rest_f 99 ≤ sa')
    (hb : ChLoopBudgetU d bs physAvail slotsAvail paBase saBase rest_ch0 len_ch fr curCh cur_ch pa_ch sa_ch) :
    ChLoopBudgetU d bs physAvail slotsAvail paBase saBase rest_ch0 len_ch fr
      { curCh with params := some cp' } rest_f' pa' sa' := by
  cases mode with
  | linear =>
    rcases hb with ⟨hp_in, hs_in, hpa, hsa⟩
    dsimp only [msgPhysNeedU, msgSlotsNeedU, mergePhysNeed, mergeSlotsNeed] at hpa_sub hsa_sub
    rw [hm_cp] at hpa_sub hsa_sub; dsimp only at hpa_sub hsa_sub
    have hcost_p : d.codec.stepPhys * (rest_f.length - rest_f'.length) ≤ d.topStepPhys * (cur_ch.length - rest_f'.length) :=
      Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    have hcost_s : d.codec.stepSlots * (rest_f.length - rest_f'.length) ≤ d.topStepSlots * (cur_ch.length - rest_f'.length) :=
      Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    exact ⟨hp_in, hs_in,
      top_linear_advance hcur_le_bs (by omega) hcost_p hpa hpa_sub,
      top_linear_advance hcur_le_bs (by omega) hcost_s hsa hsa_sub⟩
  | canon =>
    obtain ⟨nextF, cp, cs, nc, r', finF, rp, rs, hsc, hmf1, hnext, hpa, hsa⟩ :=
      chLoopBudgetU_step_peel hgt hdk hb
    have hmf : ChainPB.mergeField curCh 6#32 wt_f rest_f 99 = .ok ({ curCh with params := some cp' }, rest_f') := by
      have hm' := hm_cp; rw [hcp0] at hm'
      simp only [ChainPB.mergeField, show (6#32 == 1#32) = false from rfl,
        show (6#32 == 2#32) = false from rfl, show (6#32 == 3#32) = false from rfl,
        show (6#32 == 4#32) = false from rfl, show (6#32 == 5#32) = false from rfl,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, mergeOptMessage, hm', Bind.bind, Except.bind]
    rw [hmf] at hmf1; simp only [Except.ok.injEq, Prod.mk.injEq] at hmf1; rcases hmf1 with ⟨rfl, rfl⟩
    unfold chainStepCanon at hsc
    simp only [show (6#32 == 1#32) = false from rfl, show (6#32 == 2#32) = false from rfl,
      show (6#32 == 5#32) = false from rfl, show (6#32 == 3#32) = false from rfl,
      show (6#32 == 4#32) = false from rfl, beq_self_eq_true, Bool.or_self,
      Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at hsc
    rcases hp_opt : curCh.params with _ | _
    · simp only [hp_opt, Option.isNone_none, ↓reduceIte] at hsc
      have hcp0_def : cp0 = default := by rw [hcp0, hp_opt]; rfl
      subst hcp0_def
      rcases hmc : mergeMsgCanon ChainParamsPB.mergeField chainParamsStepCanon wt_f () default rest_f 99 with
        _ | ⟨u, sp, ss⟩
      · simp [hmc] at hsc
      · simp only [hmc, Option.some.injEq, Prod.mk.injEq] at hsc
        rcases hsc with ⟨rfl, rfl, rfl⟩
        dsimp only [msgPhysNeedU, msgSlotsNeedU] at hpa_sub hsa_sub
        rw [hmc] at hpa_sub hsa_sub; dsimp only at hpa_sub hsa_sub
        exact ⟨finF, rp, rs, hnext, by omega, by omega⟩
    · simp [hp_opt] at hsc

/-- Unified entry budget for Tag 3 (`links: Vec<ChainEpochPB>`) inside `ChainPB::merge`. -/
@[expose] def LinksEntryBudgetU {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (d : SpqrDecodeStateDepsU onExit pl ctx mode heap block)
    (bs : List (BitVec 8)) (physAvail slotsAvail epBaseP epBaseS : Nat)
    (curCh : ChainPB) (wt_f : WireType) (rest_f : List (BitVec 8)) (pa_ch sa_ch : Nat) : Prop :=
  match mode with
  | .linear =>
    d.physNeedU bs ≤ physAvail ∧ d.slotsNeedU bs ≤ slotsAvail ∧
    physAvail - d.topStepPhys * (bs.length - (rest_f.length + 1)) ≤ pa_ch ∧
    slotsAvail - d.topStepSlots * (bs.length - (rest_f.length + 1)) ≤ sa_ch
  | .canon =>
    curCh.links.length < 4 ∧
    ∃ subP subS,
      mergeMsgCanon ChainEpochPB.mergeField chainEpochStepCanon wt_f () default rest_f 99 =
        some ((), subP, subS) ∧
      epBaseP + (if curCh.links.length = 0 then poolAllocPhys 448 else 0) + subP ≤ pa_ch ∧
      epBaseS + (if curCh.links.length = 0 then poolAllocSlots6400 448 else 0) + subS ≤ sa_ch

theorem chLoopBudgetU_links_enter {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx mode heap block}
    {bs rest_ch0 cur_ch rest_f : List (BitVec 8)} {len_ch : BitVec 64}
    {physAvail slotsAvail paBase saBase pa_ch sa_ch : Nat} {fr : Bool} {curCh : ChainPB}
    {wt_f : WireType}
    (hcur_le_bs : cur_ch.length ≤ bs.length) (hgt : rest_ch0.length - len_ch.toNat < cur_ch.length)
    (hlt_dv : rest_f.length < cur_ch.length)
    (hdk : decodeKey cur_ch = .ok ((3#32, wt_f), rest_f))
    (hb : ChLoopBudgetU d bs physAvail slotsAvail paBase saBase rest_ch0 len_ch fr curCh cur_ch pa_ch sa_ch) :
    ∃ epBaseP epBaseS,
      LinksEntryBudgetU d bs physAvail slotsAvail epBaseP epBaseS curCh wt_f rest_f pa_ch sa_ch ∧
      (∀ ep rest_f' pa' sa',
        ChainPB.mergeField curCh 3#32 wt_f rest_f 99 =
          .ok ({ curCh with links := curCh.links ++ [ep] }, rest_f') →
        (mode = .linear →
          physAvail - d.topStepPhys * (bs.length - rest_f'.length) ≤ pa' ∧
          slotsAvail - d.topStepSlots * (bs.length - rest_f'.length) ≤ sa') →
        (mode = .canon → epBaseP ≤ pa' ∧ epBaseS ≤ sa') →
        ChLoopBudgetU d bs physAvail slotsAvail paBase saBase rest_ch0 len_ch fr
          { curCh with links := curCh.links ++ [ep] } rest_f' pa' sa') := by
  cases mode with
  | linear =>
    rcases hb with ⟨hp_in, hs_in, hpa, hsa⟩
    refine ⟨0, 0, ?_, fun ep rest_f' pa' sa' _ hlin _ => ⟨hp_in, hs_in, (hlin rfl).1, (hlin rfl).2⟩⟩
    have hm1 := Nat.mul_le_mul_left d.topStepPhys (show bs.length - cur_ch.length ≤ bs.length - (rest_f.length + 1) by omega)
    have hm2 := Nat.mul_le_mul_left d.topStepSlots (show bs.length - cur_ch.length ≤ bs.length - (rest_f.length + 1) by omega)
    exact ⟨hp_in, hs_in, by omega, by omega⟩
  | canon =>
    obtain ⟨nextF, cp, cs, nc, r', finF, rp, rs, hsc, hmf1, hnext, hpa, hsa⟩ :=
      chLoopBudgetU_step_peel hgt hdk hb
    unfold chainStepCanon at hsc
    simp only [show (3#32 == 1#32) = false from rfl, show (3#32 == 2#32) = false from rfl,
      show (3#32 == 5#32) = false from rfl, beq_self_eq_true, Bool.or_self,
      Bool.true_and, Bool.false_eq_true, ↓reduceIte] at hsc
    by_cases hlt4 : curCh.links.length < 4
    · simp only [decide_eq_true hlt4, ↓reduceIte] at hsc
      rcases hmc : mergeMsgCanon ChainEpochPB.mergeField chainEpochStepCanon wt_f () default rest_f 99 with
        _ | ⟨u, sp, ss⟩
      · simp [hmc] at hsc
      · cases u; simp only [hmc, Option.some.injEq, Prod.mk.injEq] at hsc
        rcases hsc with ⟨rfl, rfl, rfl⟩
        refine ⟨paBase + rp, saBase + rs, ⟨hlt4, sp, ss, hmc, by omega, by omega⟩, ?_⟩
        intro ep rest_f' pa' sa' hmf _ hcan
        rw [hmf] at hmf1; simp only [Except.ok.injEq, Prod.mk.injEq] at hmf1
        rcases hmf1 with ⟨rfl, rfl⟩
        have ⟨hpa', hsa'⟩ := hcan rfl
        exact ⟨finF, rp, rs, hnext, hpa', hsa'⟩
    · simp [hlt4] at hsc

/-- Unified loop budget invariant for inlined `ChainEpochPB::merge` (`depth = 98`). -/
@[expose] def EpLoopBudgetU {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (d : SpqrDecodeStateDepsU onExit pl ctx mode heap block)
    (bs rest_f rest_ep0 : List (BitVec 8)) (len_ep : BitVec 64)
    (physAvail slotsAvail epBaseP epBaseS : Nat)
    (curCh : ChainPB) (curEp : ChainEpochPB) (cur_ep : List (BitVec 8)) (pa_ep sa_ep : Nat) : Prop :=
  match mode with
  | .linear =>
    d.physNeedU bs ≤ physAvail ∧ d.slotsNeedU bs ≤ slotsAvail ∧
    physAvail - d.topStepPhys * (bs.length - (rest_f.length + 1)) -
      d.codec.stepPhys * (rest_ep0.length - cur_ep.length) ≤ pa_ep ∧
    slotsAvail - d.topStepSlots * (bs.length - (rest_f.length + 1)) -
      d.codec.stepSlots * (rest_ep0.length - cur_ep.length) ≤ sa_ep
  | .canon =>
    curCh.links.length < 4 ∧
    ∃ remP remS,
      mergeLoopCanon ChainEpochPB.mergeField chainEpochStepCanon
        (cur_ep.length - (rest_ep0.length - len_ep.toNat)) () curEp cur_ep
        (rest_ep0.length - len_ep.toNat) 98 = some ((), remP, remS) ∧
      epBaseP + (if curCh.links.length = 0 then poolAllocPhys 448 else 0) + remP ≤ pa_ep ∧
      epBaseS + (if curCh.links.length = 0 then poolAllocSlots6400 448 else 0) + remS ≤ sa_ep

theorem linksEntryBudgetU_lin_of_wt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx mode heap block}
    {bs rest_f : List (BitVec 8)} {physAvail slotsAvail epBaseP epBaseS pa_ch sa_ch : Nat}
    {curCh : ChainPB} {wt_f : WireType}
    (hwt_ne : wt_f ≠ .lengthDelimited)
    (hb : LinksEntryBudgetU d bs physAvail slotsAvail epBaseP epBaseS curCh wt_f rest_f pa_ch sa_ch) :
    mode = .linear := by
  cases mode with
  | linear => rfl
  | canon =>
    rcases hb with ⟨_, _, _, hmc, _, _⟩
    exact absurd (msgCanon_entry_props (by rw [hmc]; rfl)).1 hwt_ne

theorem linksEntryBudgetU_has_dv {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx mode heap block}
    {bs rest_f : List (BitVec 8)} {physAvail slotsAvail epBaseP epBaseS pa_ch sa_ch : Nat}
    {curCh : ChainPB}
    (hrf_lt_bs : rest_f.length < bs.length)
    (hb : LinksEntryBudgetU d bs physAvail slotsAvail epBaseP epBaseS curCh .lengthDelimited rest_f pa_ch sa_ch) :
    d.codec.varintPhys ≤ pa_ch ∧ d.codec.varintSlots ≤ sa_ch ∧
    (mode = .linear ∨ ∃ len r0, decodeVarint rest_f = .ok (len, r0)) := by
  cases mode with
  | linear =>
    rcases hb with ⟨hp_in, hs_in, hpa, hsa⟩
    have hsl_p := top_linear_slack (sLen := rest_f.length + 1) (by omega) hp_in hpa
    have hsl_s := top_linear_slack (sLen := rest_f.length + 1) (by omega) hs_in hsa
    have hep := d.codec.errPhys_bounds; have hes := d.codec.errSlots_bounds
    exact ⟨by omega, by omega, Or.inl rfl⟩
  | canon =>
    have ⟨hvp, hvs⟩ := d.codec.h_canon_varint rfl
    rcases hb with ⟨_, _, _, hmc, _, _⟩
    obtain ⟨_, len, r0, _, _, _, hdv, _, _, _⟩ := msgCanon_entry_props (by rw [hmc]; rfl)
    exact ⟨by omega, by omega, Or.inr ⟨len, r0, hdv⟩⟩

theorem linksEntryBudgetU_lin_of_dv_err {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx mode heap block}
    {bs rest_f : List (BitVec 8)} {physAvail slotsAvail epBaseP epBaseS pa_ch sa_ch : Nat}
    {curCh : ChainPB} {e : DecodeErr}
    (hdv : decodeVarint rest_f = .error e)
    (hb : LinksEntryBudgetU d bs physAvail slotsAvail epBaseP epBaseS curCh .lengthDelimited rest_f pa_ch sa_ch) :
    mode = .linear := by
  cases mode with
  | linear => rfl
  | canon =>
    rcases hb with ⟨_, _, _, hmc, _, _⟩
    obtain ⟨_, _, _, _, _, _, hdv', _, _, _⟩ := msgCanon_entry_props (by rw [hmc]; rfl)
    rw [hdv] at hdv'; cases hdv'

theorem linksEntryBudgetU_lin_of_underflow {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx mode heap block}
    {bs rest_f rest_ep0 : List (BitVec 8)} {len_ep : BitVec 64}
    {physAvail slotsAvail epBaseP epBaseS pa_ch sa_ch : Nat} {curCh : ChainPB}
    (hdv : decodeVarint rest_f = .ok (len_ep, rest_ep0)) (hgt : rest_ep0.length < len_ep.toNat)
    (hb : LinksEntryBudgetU d bs physAvail slotsAvail epBaseP epBaseS curCh .lengthDelimited rest_f pa_ch sa_ch) :
    mode = .linear := by
  cases mode with
  | linear => rfl
  | canon =>
    rcases hb with ⟨_, _, _, hmc, _, _⟩
    obtain ⟨_, _, _, _, _, _, hdv', hle', _, _⟩ := msgCanon_entry_props (by rw [hmc]; rfl)
    rw [hdv] at hdv'; simp only [Except.ok.injEq, Prod.mk.injEq] at hdv'; rcases hdv' with ⟨rfl, rfl⟩
    omega

theorem linksEntryBudgetU_to_epLoop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx mode heap block}
    {bs rest_f rest_ep0 : List (BitVec 8)} {len_ep : BitVec 64}
    {physAvail slotsAvail epBaseP epBaseS pa_ch sa_ch : Nat} {curCh : ChainPB}
    (hdv : decodeVarint rest_f = .ok (len_ep, rest_ep0))
    (hb : LinksEntryBudgetU d bs physAvail slotsAvail epBaseP epBaseS curCh .lengthDelimited rest_f pa_ch sa_ch) :
    EpLoopBudgetU d bs rest_f rest_ep0 len_ep physAvail slotsAvail epBaseP epBaseS
      curCh default rest_ep0 pa_ch sa_ch := by
  cases mode with
  | linear =>
    rcases hb with ⟨hp_in, hs_in, hpa, hsa⟩
    exact ⟨hp_in, hs_in, by simp [hpa], by simp [hsa]⟩
  | canon =>
    rcases hb with ⟨hlt4, sp, ss, hmc, hpa, hsa⟩
    obtain ⟨_, len', r0', u', sp', ss', hdv', _, hmc', hml'⟩ := msgCanon_entry_props (by rw [hmc]; rfl)
    rw [hdv] at hdv'; simp only [Except.ok.injEq, Prod.mk.injEq] at hdv'; rcases hdv' with ⟨rfl, rfl⟩
    rw [hmc] at hmc'; simp only [Option.some.injEq, Prod.mk.injEq] at hmc'; rcases hmc' with ⟨_, rfl, rfl⟩
    exact ⟨hlt4, sp, ss, hml', hpa, hsa⟩

theorem epLoopBudgetU_exit {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx mode heap block}
    {bs rest_f rest_ep0 cur_ep : List (BitVec 8)} {len_ep : BitVec 64}
    {physAvail slotsAvail epBaseP epBaseS pa_ep sa_ep : Nat}
    {curCh : ChainPB} {curEp : ChainEpochPB}
    (hrf_lt_bs : rest_f.length < bs.length) (hr0_lt : rest_ep0.length < rest_f.length)
    (hlen_le : len_ep.toNat ≤ rest_ep0.length) (heq_lim : cur_ep.length = rest_ep0.length - len_ep.toNat)
    (hb : EpLoopBudgetU d bs rest_f rest_ep0 len_ep physAvail slotsAvail epBaseP epBaseS
      curCh curEp cur_ep pa_ep sa_ep) :
    (mode = .linear →
      d.growEpochPhys ≤ pa_ep ∧ d.growEpochSlots ≤ sa_ep ∧
      physAvail - d.topStepPhys * (bs.length - (rest_ep0.drop len_ep.toNat).length) ≤ pa_ep - d.growEpochPhys ∧
      slotsAvail - d.topStepSlots * (bs.length - (rest_ep0.drop len_ep.toNat).length) ≤ sa_ep - d.growEpochSlots) ∧
    (mode = .canon →
      curCh.links.length < 4 ∧
      epBaseP + (if curCh.links.length = 0 then poolAllocPhys 448 else 0) ≤ pa_ep ∧
      epBaseS + (if curCh.links.length = 0 then poolAllocSlots6400 448 else 0) ≤ sa_ep) := by
  cases mode with
  | linear =>
    rcases hb with ⟨hp_in, hs_in, hpa_ep, hsa_ep⟩
    refine ⟨fun _ => ?_, fun h => nomatch h⟩
    have hdrop_len : (rest_ep0.drop len_ep.toNat).length = cur_ep.length := by rw [List.length_drop]; omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h0 := top_linear_slack (sLen := rest_f.length + 1) (by omega) hp_in (Nat.le_refl _)
      dsimp only [SpqrDecodeStateDepsU.topStepPhys] at h0 hpa_ep
      have hmul : d.growEpochPhys + d.codec.stepPhys * (rest_ep0.length - cur_ep.length) ≤
          (d.codec.stepPhys + d.growEpochPhys) * (rest_f.length + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
        have := Nat.le_trans (Nat.mul_le_mul_left d.codec.stepPhys (show rest_ep0.length - cur_ep.length ≤ rest_f.length by omega))
          (Nat.mul_le_mul_right _ (Nat.le_add_right d.codec.stepPhys d.growEpochPhys))
        omega
      omega
    · have h0 := top_linear_slack (sLen := rest_f.length + 1) (by omega) hs_in (Nat.le_refl _)
      dsimp only [SpqrDecodeStateDepsU.topStepSlots] at h0 hsa_ep
      have hmul : d.growEpochSlots + d.codec.stepSlots * (rest_ep0.length - cur_ep.length) ≤
          (d.codec.stepSlots + d.growEpochSlots) * (rest_f.length + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
        have := Nat.le_trans (Nat.mul_le_mul_left d.codec.stepSlots (show rest_ep0.length - cur_ep.length ≤ rest_f.length by omega))
          (Nat.mul_le_mul_right _ (Nat.le_add_right d.codec.stepSlots d.growEpochSlots))
        omega
      omega
    · rw [hdrop_len]; dsimp only [SpqrDecodeStateDepsU.topStepPhys] at hpa_ep ⊢
      have hd : bs.length - cur_ep.length = (bs.length - (rest_f.length + 1)) + 1 + (rest_f.length - cur_ep.length) := by omega
      rw [hd, Nat.mul_add, Nat.mul_add, Nat.mul_one]
      have hm : d.codec.stepPhys * (rest_ep0.length - cur_ep.length) ≤
          (d.codec.stepPhys + d.growEpochPhys) * (rest_f.length - cur_ep.length) :=
        Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
      omega
    · rw [hdrop_len]; dsimp only [SpqrDecodeStateDepsU.topStepSlots] at hsa_ep ⊢
      have hd : bs.length - cur_ep.length = (bs.length - (rest_f.length + 1)) + 1 + (rest_f.length - cur_ep.length) := by omega
      rw [hd, Nat.mul_add, Nat.mul_add, Nat.mul_one]
      have hm : d.codec.stepSlots * (rest_ep0.length - cur_ep.length) ≤
          (d.codec.stepSlots + d.growEpochSlots) * (rest_f.length - cur_ep.length) :=
        Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
      omega
  | canon =>
    rcases hb with ⟨hlt4, remP, remS, hml, hpa, hsa⟩
    rw [mergeLoopCanon.eq_def] at hml
    simp only [heq_lim, Nat.le_refl, ↓reduceIte, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hml
    rcases hml with ⟨_, rfl, rfl⟩
    exact ⟨(fun h => nomatch h), fun _ => ⟨hlt4, by omega, by omega⟩⟩

theorem epLoopBudgetU_lin_of_eof {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx mode heap block}
    {bs rest_f rest_ep0 cur_ep : List (BitVec 8)} {len_ep : BitVec 64}
    {physAvail slotsAvail epBaseP epBaseS pa_ep sa_ep : Nat}
    {curCh : ChainPB} {curEp : ChainEpochPB}
    (hle_lim : cur_ep.length ≤ rest_ep0.length - len_ep.toNat)
    (hne_lim : cur_ep.length ≠ rest_ep0.length - len_ep.toNat)
    (hb : EpLoopBudgetU d bs rest_f rest_ep0 len_ep physAvail slotsAvail epBaseP epBaseS
      curCh curEp cur_ep pa_ep sa_ep) :
    mode = .linear := by
  cases mode with
  | linear => rfl
  | canon =>
    rcases hb with ⟨_, _, _, hml, _, _⟩
    rw [mergeLoopCanon.eq_def] at hml; simp [hle_lim, hne_lim] at hml

theorem epLoopBudgetU_has_varint {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx mode heap block}
    {bs rest_f rest_ep0 cur_ep : List (BitVec 8)} {len_ep : BitVec 64}
    {physAvail slotsAvail epBaseP epBaseS pa_ep sa_ep : Nat}
    {curCh : ChainPB} {curEp : ChainEpochPB}
    (hrf_lt_bs : rest_f.length < bs.length) (hr0_lt : rest_ep0.length < rest_f.length)
    (hcur_le : cur_ep.length ≤ rest_ep0.length) (hgt : rest_ep0.length - len_ep.toNat < cur_ep.length)
    (hb : EpLoopBudgetU d bs rest_f rest_ep0 len_ep physAvail slotsAvail epBaseP epBaseS
      curCh curEp cur_ep pa_ep sa_ep) :
    d.codec.varintPhys ≤ pa_ep ∧ d.codec.varintSlots ≤ sa_ep ∧
    (mode = .linear ∨ ∃ kv r, decodeVarint cur_ep = .ok (kv, r)) := by
  cases mode with
  | linear =>
    rcases hb with ⟨hp_in, hs_in, hpa_ep, hsa_ep⟩
    have hsl_p : physAvail - d.physNeedU bs + d.codec.stepPhys * cur_ep.length +
        2 * d.codec.stepPhys + 6 * d.codec.errPhys ≤ pa_ep := by
      have h0 := top_linear_slack (sLen := rest_f.length + 1) (by omega) hp_in (Nat.le_refl _)
      dsimp only [SpqrDecodeStateDepsU.physNeedU, SpqrDecodeStateDepsU.topStepPhys] at h0 hpa_ep ⊢
      have h1 : (rest_ep0.length - cur_ep.length) + cur_ep.length + 2 ≤ rest_f.length + 1 := by omega
      have h2 := Nat.mul_le_mul_left d.codec.stepPhys h1
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm _ 2] at h2
      have := Nat.le_trans h2 (Nat.mul_le_mul_right _ (Nat.le_add_right _ d.growEpochPhys)); omega
    have hsl_s : slotsAvail - d.slotsNeedU bs + d.codec.stepSlots * cur_ep.length +
        2 * d.codec.stepSlots + 6 * d.codec.errSlots ≤ sa_ep := by
      have h0 := top_linear_slack (sLen := rest_f.length + 1) (by omega) hs_in (Nat.le_refl _)
      dsimp only [SpqrDecodeStateDepsU.slotsNeedU, SpqrDecodeStateDepsU.topStepSlots] at h0 hsa_ep ⊢
      have h1 : (rest_ep0.length - cur_ep.length) + cur_ep.length + 2 ≤ rest_f.length + 1 := by omega
      have h2 := Nat.mul_le_mul_left d.codec.stepSlots h1
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm _ 2] at h2
      have := Nat.le_trans h2 (Nat.mul_le_mul_right _ (Nat.le_add_right _ d.growEpochSlots)); omega
    have hep := d.codec.errPhys_bounds; have hes := d.codec.errSlots_bounds
    exact ⟨by omega, by omega, Or.inl rfl⟩
  | canon =>
    have ⟨hvp, hvs⟩ := d.codec.h_canon_varint rfl
    rcases hb with ⟨_, _, _, hml, _, _⟩
    obtain ⟨f', hf'⟩ : ∃ f', cur_ep.length - (rest_ep0.length - len_ep.toNat) = f' + 1 :=
      ⟨cur_ep.length - (rest_ep0.length - len_ep.toNat) - 1, by omega⟩
    rw [hf', mergeLoopCanon.eq_def] at hml
    simp only [show ¬ (cur_ep.length ≤ rest_ep0.length - len_ep.toNat) by omega, ↓reduceIte] at hml
    rcases hdv : decodeVarint cur_ep with _ | ⟨kv, r⟩
    · simp [decodeKey, hdv, Bind.bind, Except.bind, Except.toOption] at hml
    · exact ⟨by omega, by omega, Or.inr ⟨kv, r, rfl⟩⟩

theorem epLoopBudgetU_lin_of_dk_err {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx mode heap block}
    {bs rest_f rest_ep0 cur_ep : List (BitVec 8)} {len_ep : BitVec 64}
    {physAvail slotsAvail epBaseP epBaseS pa_ep sa_ep : Nat}
    {curCh : ChainPB} {curEp : ChainEpochPB}
    (hgt : rest_ep0.length - len_ep.toNat < cur_ep.length)
    (hdk_err : (decodeKey cur_ep).toOption = none)
    (hb : EpLoopBudgetU d bs rest_f rest_ep0 len_ep physAvail slotsAvail epBaseP epBaseS
      curCh curEp cur_ep pa_ep sa_ep) :
    mode = .linear := by
  cases mode with
  | linear => rfl
  | canon =>
    rcases hb with ⟨_, _, _, hml, _, _⟩
    obtain ⟨f', hf'⟩ : ∃ f', cur_ep.length - (rest_ep0.length - len_ep.toNat) = f' + 1 :=
      ⟨cur_ep.length - (rest_ep0.length - len_ep.toNat) - 1, by omega⟩
    rw [hf', mergeLoopCanon.eq_def] at hml
    simp [show ¬ (cur_ep.length ≤ rest_ep0.length - len_ep.toNat) by omega, hdk_err] at hml

theorem epLoopBudgetU_step_peel {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx .canon heap block}
    {bs rest_f rest_ep0 cur_ep rest_e : List (BitVec 8)} {len_ep : BitVec 64}
    {physAvail slotsAvail epBaseP epBaseS pa_ep sa_ep : Nat}
    {curCh : ChainPB} {curEp : ChainEpochPB} {tag : BitVec 32} {wt_e : WireType}
    (hgt : rest_ep0.length - len_ep.toNat < cur_ep.length)
    (hdk : decodeKey cur_ep = .ok ((tag, wt_e), rest_e))
    (hb : EpLoopBudgetU d bs rest_f rest_ep0 len_ep physAvail slotsAvail epBaseP epBaseS
      curCh curEp cur_ep pa_ep sa_ep) :
    curCh.links.length < 4 ∧
    ∃ cp cs nextEp rest_e' rp rs,
      chainEpochStepCanon () curEp tag wt_e rest_e = some ((), cp, cs) ∧
      ChainEpochPB.mergeField curEp tag wt_e rest_e 98 = .ok (nextEp, rest_e') ∧
      mergeLoopCanon ChainEpochPB.mergeField chainEpochStepCanon
        (rest_e'.length - (rest_ep0.length - len_ep.toNat)) () nextEp rest_e'
        (rest_ep0.length - len_ep.toNat) 98 = some ((), rp, rs) ∧
      epBaseP + (if curCh.links.length = 0 then poolAllocPhys 448 else 0) + (cp + rp) ≤ pa_ep ∧
      epBaseS + (if curCh.links.length = 0 then poolAllocSlots6400 448 else 0) + (cs + rs) ≤ sa_ep := by
  rcases hb with ⟨hlt4, remP, remS, hml, hpa, hsa⟩
  obtain ⟨f', hf'⟩ : ∃ f', cur_ep.length - (rest_ep0.length - len_ep.toNat) = f' + 1 :=
    ⟨cur_ep.length - (rest_ep0.length - len_ep.toNat) - 1, by omega⟩
  rw [hf', mergeLoopCanon.eq_def] at hml
  simp only [show ¬ (cur_ep.length ≤ rest_ep0.length - len_ep.toNat) by omega, ↓reduceIte, hdk, Except.toOption] at hml
  rcases hsc : chainEpochStepCanon () curEp tag wt_e rest_e with _ | ⟨u, cp, cs⟩
  · simp [hsc] at hml
  · cases u; simp only [hsc] at hml
    rcases hmf : ChainEpochPB.mergeField curEp tag wt_e rest_e 98 with _ | ⟨nextEp, rest_e'⟩
    · simp [hmf] at hml
    · simp only [hmf] at hml
      have hlt1 := decodeKey_length_lt hdk
      have hle2 := (protoPrefixStep_chainEpochPB_mergeField curEp tag wt_e 98).length_le hmf
      rw [mergeLoopCanon_fuel protoPrefixStep_chainEpochPB_mergeField
        (rest_e'.length - (rest_ep0.length - len_ep.toNat)) rest_e'
        (rest_ep0.length - len_ep.toNat) f' (rest_e'.length - (rest_ep0.length - len_ep.toNat))
        () nextEp 98 (Nat.le_refl _) (by omega) (Nat.le_refl _)] at hml
      rcases hnext : mergeLoopCanon ChainEpochPB.mergeField chainEpochStepCanon
          (rest_e'.length - (rest_ep0.length - len_ep.toNat)) () nextEp rest_e'
          (rest_ep0.length - len_ep.toNat) 98 with _ | ⟨u', rp, rs⟩
      · simp [hnext] at hml
      · cases u'; simp only [hnext, Option.some.injEq, Prod.mk.injEq] at hml
        rcases hml with ⟨_, rfl, rfl⟩
        exact ⟨hlt4, cp, cs, nextEp, rest_e', rp, rs, rfl, rfl, hnext, hpa, hsa⟩

theorem epLoopBudgetU_lin_of_skip {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx mode heap block}
    {bs rest_f rest_ep0 cur_ep rest_e : List (BitVec 8)} {len_ep : BitVec 64}
    {physAvail slotsAvail epBaseP epBaseS pa_ep sa_ep : Nat}
    {curCh : ChainPB} {curEp : ChainEpochPB} {tag : BitVec 32} {wt_e : WireType}
    (hgt : rest_ep0.length - len_ep.toNat < cur_ep.length)
    (hdk : decodeKey cur_ep = .ok ((tag, wt_e), rest_e))
    (ht1 : tag ≠ 1#32) (ht2 : tag ≠ 2#32)
    (hb : EpLoopBudgetU d bs rest_f rest_ep0 len_ep physAvail slotsAvail epBaseP epBaseS
      curCh curEp cur_ep pa_ep sa_ep) :
    mode = .linear := by
  cases mode with
  | linear => rfl
  | canon =>
    obtain ⟨_, _, _, _, _, _, _, hsc, _, _, _, _⟩ := epLoopBudgetU_step_peel hgt hdk hb
    unfold chainEpochStepCanon at hsc
    simp [beq_false_of_ne ht1, beq_false_of_ne ht2] at hsc

theorem epLoopBudgetU_lin_of_field_err {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx mode heap block}
    {bs rest_f rest_ep0 cur_ep rest_e : List (BitVec 8)} {len_ep : BitVec 64}
    {physAvail slotsAvail epBaseP epBaseS pa_ep sa_ep : Nat}
    {curCh : ChainPB} {curEp : ChainEpochPB} {tag : BitVec 32} {wt_e : WireType} {e : DecodeErr}
    (hgt : rest_ep0.length - len_ep.toNat < cur_ep.length)
    (hdk : decodeKey cur_ep = .ok ((tag, wt_e), rest_e))
    (herr : ChainEpochPB.mergeField curEp tag wt_e rest_e 98 = .error e)
    (hb : EpLoopBudgetU d bs rest_f rest_ep0 len_ep physAvail slotsAvail epBaseP epBaseS
      curCh curEp cur_ep pa_ep sa_ep) :
    mode = .linear := by
  cases mode with
  | linear => rfl
  | canon =>
    obtain ⟨_, _, _, _, _, _, _, _, hmf, _, _, _⟩ := epLoopBudgetU_step_peel hgt hdk hb
    rw [herr] at hmf; cases hmf

theorem epLoopBudgetU_ed_step {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx mode heap block}
    {bs rest_f rest_ep0 cur_ep rest_e : List (BitVec 8)} {len_ep : BitVec 64}
    {physAvail slotsAvail epBaseP epBaseS pa_ep sa_ep : Nat}
    {curCh : ChainPB} {sendOpt recvOpt : Option EpochDirectionPB} {ed0 : EpochDirectionPB}
    {wt_e : WireType} (isSend : Bool)
    (hed0 : ed0 = (if isSend then sendOpt else recvOpt).getD default)
    (hrf_lt_bs : rest_f.length < bs.length) (hr0_lt : rest_ep0.length < rest_f.length)
    (hcur_le : cur_ep.length ≤ rest_ep0.length) (hgt : rest_ep0.length - len_ep.toNat < cur_ep.length)
    (hlt_dv : rest_e.length < cur_ep.length)
    (hdk : decodeKey cur_ep = .ok (((if isSend then 1#32 else 2#32), wt_e), rest_e))
    (hb : EpLoopBudgetU d bs rest_f rest_ep0 len_ep physAvail slotsAvail epBaseP epBaseS
      curCh ⟨sendOpt, recvOpt⟩ cur_ep pa_ep sa_ep) :
    msgPhysNeedU mode EpochDirectionPB.mergeField epochDirStepCanon d.codec.stepPhys d.codec.errPhys
      1 wt_e (mode == .canon, mode == .canon) ed0 rest_e 98 ≤ pa_ep ∧
    msgSlotsNeedU mode EpochDirectionPB.mergeField epochDirStepCanon d.codec.stepSlots d.codec.errSlots
      1 wt_e (mode == .canon, mode == .canon) ed0 rest_e 98 ≤ sa_ep ∧
    (mode = .canon → (if isSend then sendOpt else recvOpt) = none ∧
      (mergeMsgCanon EpochDirectionPB.mergeField epochDirStepCanon wt_e (true, true) ed0 rest_e 98).isSome = true) := by
  cases mode with
  | linear =>
    rcases hb with ⟨hp_in, hs_in, hpa_ep, hsa_ep⟩
    have hsl_p : physAvail - d.physNeedU bs + d.codec.stepPhys * rest_e.length +
        3 * d.codec.stepPhys + 6 * d.codec.errPhys ≤ pa_ep := by
      have h0 := top_linear_slack (sLen := rest_f.length + 1) (by omega) hp_in (Nat.le_refl _)
      dsimp only [SpqrDecodeStateDepsU.physNeedU, SpqrDecodeStateDepsU.topStepPhys] at h0 hpa_ep ⊢
      have h1 : (rest_ep0.length - cur_ep.length) + rest_e.length + 3 ≤ rest_f.length + 1 := by omega
      have h2 := Nat.mul_le_mul_left d.codec.stepPhys h1
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm _ 3] at h2
      have := Nat.le_trans h2 (Nat.mul_le_mul_right _ (Nat.le_add_right _ d.growEpochPhys)); omega
    have hsl_s : slotsAvail - d.slotsNeedU bs + d.codec.stepSlots * rest_e.length +
        3 * d.codec.stepSlots + 6 * d.codec.errSlots ≤ sa_ep := by
      have h0 := top_linear_slack (sLen := rest_f.length + 1) (by omega) hs_in (Nat.le_refl _)
      dsimp only [SpqrDecodeStateDepsU.slotsNeedU, SpqrDecodeStateDepsU.topStepSlots] at h0 hsa_ep ⊢
      have h1 : (rest_ep0.length - cur_ep.length) + rest_e.length + 3 ≤ rest_f.length + 1 := by omega
      have h2 := Nat.mul_le_mul_left d.codec.stepSlots h1
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm _ 3] at h2
      have := Nat.le_trans h2 (Nat.mul_le_mul_right _ (Nat.le_add_right _ d.growEpochSlots)); omega
    have hp_lin := mergePhysNeed_le_linear EpochDirectionPB.mergeField d.codec.stepPhys d.codec.errPhys 1 wt_e ed0 rest_e 98
    have hs_lin := mergePhysNeed_le_linear EpochDirectionPB.mergeField d.codec.stepSlots d.codec.errSlots 1 wt_e ed0 rest_e 98
    dsimp only [msgPhysNeedU, msgSlotsNeedU, mergeSlotsNeed]
    exact ⟨by omega, by omega, fun h => nomatch h⟩
  | canon =>
    obtain ⟨_, cp, cs, _, _, rp, rs, hsc, _, _, hpa, hsa⟩ := epLoopBudgetU_step_peel hgt hdk hb
    unfold chainEpochStepCanon at hsc
    cases isSend with
    | true =>
      simp only [↓reduceIte, beq_self_eq_true, Bool.true_and] at hsc hed0 ⊢
      rcases hs_opt : sendOpt with _ | _
      · simp only [hs_opt, Option.isNone_none, ↓reduceIte] at hsc
        have hed0_def : ed0 = default := by rw [hed0, hs_opt]; rfl
        subst hed0_def
        rcases hmc : mergeMsgCanon EpochDirectionPB.mergeField epochDirStepCanon wt_e (true, true) default rest_e 98 with
          _ | ⟨f', sp, ss⟩
        · simp [hmc] at hsc
        · simp only [hmc, Option.some.injEq, Prod.mk.injEq] at hsc
          rcases hsc with ⟨_, rfl, rfl⟩
          dsimp only [msgPhysNeedU, msgSlotsNeedU]
          rw [hmc]; dsimp only
          exact ⟨by omega, by omega, fun _ => ⟨rfl, rfl⟩⟩
      · simp [hs_opt] at hsc
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, show (2#32 == 1#32) = false from rfl,
        Bool.false_and, beq_self_eq_true, Bool.true_and] at hsc hed0 ⊢
      rcases hr_opt : recvOpt with _ | _
      · simp only [hr_opt, Option.isNone_none, ↓reduceIte] at hsc
        have hed0_def : ed0 = default := by rw [hed0, hr_opt]; rfl
        subst hed0_def
        rcases hmc : mergeMsgCanon EpochDirectionPB.mergeField epochDirStepCanon wt_e (true, true) default rest_e 98 with
          _ | ⟨f', sp, ss⟩
        · simp [hmc] at hsc
        · simp only [hmc, Option.some.injEq, Prod.mk.injEq] at hsc
          rcases hsc with ⟨_, rfl, rfl⟩
          dsimp only [msgPhysNeedU, msgSlotsNeedU]
          rw [hmc]; dsimp only
          exact ⟨by omega, by omega, fun _ => ⟨rfl, rfl⟩⟩
      · simp [hr_opt] at hsc

theorem epLoopBudgetU_ed_advance {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx mode heap block}
    {bs rest_f rest_ep0 cur_ep rest_e rest_e' : List (BitVec 8)} {len_ep : BitVec 64}
    {physAvail slotsAvail epBaseP epBaseS pa_ep sa_ep pa' sa' : Nat}
    {curCh : ChainPB} {sendOpt recvOpt : Option EpochDirectionPB} {ed0 ed' : EpochDirectionPB}
    {wt_e : WireType} (isSend : Bool)
    (hed0 : ed0 = (if isSend then sendOpt else recvOpt).getD default)
    (hcur_le : cur_ep.length ≤ rest_ep0.length) (hgt : rest_ep0.length - len_ep.toNat < cur_ep.length)
    (hlt_dv : rest_e.length < cur_ep.length) (hle' : rest_e'.length ≤ rest_e.length)
    (hdk : decodeKey cur_ep = .ok (((if isSend then 1#32 else 2#32), wt_e), rest_e))
    (hm_ed : mergeMessage EpochDirectionPB.mergeField wt_e ed0 rest_e 98 = .ok (ed', rest_e'))
    (hpa_sub : pa_ep - msgPhysNeedU mode EpochDirectionPB.mergeField epochDirStepCanon
      d.codec.stepPhys d.codec.errPhys 1 wt_e (mode == .canon, mode == .canon) ed0 rest_e 98 ≤ pa')
    (hsa_sub : sa_ep - msgSlotsNeedU mode EpochDirectionPB.mergeField epochDirStepCanon
      d.codec.stepSlots d.codec.errSlots 1 wt_e (mode == .canon, mode == .canon) ed0 rest_e 98 ≤ sa')
    (hb : EpLoopBudgetU d bs rest_f rest_ep0 len_ep physAvail slotsAvail epBaseP epBaseS
      curCh ⟨sendOpt, recvOpt⟩ cur_ep pa_ep sa_ep) :
    EpLoopBudgetU d bs rest_f rest_ep0 len_ep physAvail slotsAvail epBaseP epBaseS
      curCh (if isSend then ⟨some ed', recvOpt⟩ else ⟨sendOpt, some ed'⟩) rest_e' pa' sa' := by
  cases mode with
  | linear =>
    rcases hb with ⟨hp_in, hs_in, hpa_ep, hsa_ep⟩
    dsimp only [msgPhysNeedU, msgSlotsNeedU, mergePhysNeed, mergeSlotsNeed] at hpa_sub hsa_sub
    rw [hm_ed] at hpa_sub hsa_sub; dsimp only at hpa_sub hsa_sub
    have hm1 := Nat.mul_le_mul_left d.codec.stepPhys
      (show (rest_ep0.length - cur_ep.length) + (rest_e.length - rest_e'.length) ≤ rest_ep0.length - rest_e'.length by omega)
    rw [Nat.mul_add] at hm1
    have hm2 := Nat.mul_le_mul_left d.codec.stepSlots
      (show (rest_ep0.length - cur_ep.length) + (rest_e.length - rest_e'.length) ≤ rest_ep0.length - rest_e'.length by omega)
    rw [Nat.mul_add] at hm2
    exact ⟨hp_in, hs_in, by omega, by omega⟩
  | canon =>
    obtain ⟨hlt4, cp, cs, nep, r', rp, rs, hsc, hmf1, hnext, hpa, hsa⟩ := epLoopBudgetU_step_peel hgt hdk hb
    unfold chainEpochStepCanon at hsc
    cases isSend with
    | true =>
      simp only [↓reduceIte, beq_self_eq_true, Bool.true_and] at hsc hed0 hmf1 ⊢
      have hmf : ChainEpochPB.mergeField ⟨sendOpt, recvOpt⟩ 1#32 wt_e rest_e 98 = .ok (⟨some ed', recvOpt⟩, rest_e') := by
        have hm' := hm_ed; rw [hed0] at hm'
        simp only [ChainEpochPB.mergeField, beq_self_eq_true, ↓reduceIte, mergeOptMessage, hm', Bind.bind, Except.bind]
      rw [hmf] at hmf1; simp only [Except.ok.injEq, Prod.mk.injEq] at hmf1; rcases hmf1 with ⟨rfl, rfl⟩
      rcases hs_opt : sendOpt with _ | _
      · simp only [hs_opt, Option.isNone_none, ↓reduceIte] at hsc
        have hed0_def : ed0 = default := by rw [hed0, hs_opt]; rfl
        subst hed0_def
        rcases hmc : mergeMsgCanon EpochDirectionPB.mergeField epochDirStepCanon wt_e (true, true) default rest_e 98 with
          _ | ⟨f', sp, ss⟩
        · simp [hmc] at hsc
        · simp only [hmc, Option.some.injEq, Prod.mk.injEq] at hsc
          rcases hsc with ⟨_, rfl, rfl⟩
          dsimp only [msgPhysNeedU, msgSlotsNeedU] at hpa_sub hsa_sub
          rw [show (BudgetMode.canon == BudgetMode.canon) = true from rfl, hmc] at hpa_sub hsa_sub
          dsimp only at hpa_sub hsa_sub
          exact ⟨hlt4, rp, rs, hnext, by omega, by omega⟩
      · simp [hs_opt] at hsc
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, show (2#32 == 1#32) = false from rfl,
        Bool.false_and, beq_self_eq_true, Bool.true_and] at hsc hed0 hmf1 ⊢
      have hmf : ChainEpochPB.mergeField ⟨sendOpt, recvOpt⟩ 2#32 wt_e rest_e 98 = .ok (⟨sendOpt, some ed'⟩, rest_e') := by
        have hm' := hm_ed; rw [hed0] at hm'
        simp only [ChainEpochPB.mergeField, show (2#32 == 1#32) = false from rfl,
          Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, mergeOptMessage, hm', Bind.bind, Except.bind]
      rw [hmf] at hmf1; simp only [Except.ok.injEq, Prod.mk.injEq] at hmf1; rcases hmf1 with ⟨rfl, rfl⟩
      rcases hr_opt : recvOpt with _ | _
      · simp only [hr_opt, Option.isNone_none, ↓reduceIte] at hsc
        have hed0_def : ed0 = default := by rw [hed0, hr_opt]; rfl
        subst hed0_def
        rcases hmc : mergeMsgCanon EpochDirectionPB.mergeField epochDirStepCanon wt_e (true, true) default rest_e 98 with
          _ | ⟨f', sp, ss⟩
        · simp [hmc] at hsc
        · simp only [hmc, Option.some.injEq, Prod.mk.injEq] at hsc
          rcases hsc with ⟨_, rfl, rfl⟩
          dsimp only [msgPhysNeedU, msgSlotsNeedU] at hpa_sub hsa_sub
          rw [show (BudgetMode.canon == BudgetMode.canon) = true from rfl, hmc] at hpa_sub hsa_sub
          dsimp only at hpa_sub hsa_sub
          exact ⟨hlt4, rp, rs, hnext, by omega, by omega⟩
      · simp [hr_opt] at hsc

end LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpochBase
