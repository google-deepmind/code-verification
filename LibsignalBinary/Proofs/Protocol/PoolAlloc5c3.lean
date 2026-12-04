/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProst9 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProst10 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.CodecsProst2
import LibsignalBinary.Proofs.Protocol.PoolAlloc1
import LibsignalBinary.Proofs.Protocol.PoolAlloc5d
import LibsignalBinary.Proofs.Protocol.PoolAlloc5c2

/-!
# Pooled `prost::encoding::bytes::merge` Spec, `DeserErr`, & Copy-Out (`Protocol.PoolAlloc5c3`)

Part of [LibsignalBinary](../../../README.md).

Defines the `DeserErr` error-unwinding heap envelope, proves pure `bytesValPoolPhys` /
`bytesValPoolSlots64` allocation + reserve bounds, and proves the `.gib2` pooled stages
`+0x2b4` (`bytes_merge_pool_copy_out_at_2b4`) and `+0x278` (`bytes_merge_pool_vec_append_at_278`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Protocol.PoolAlloc5c3

open Arm64 (leBytes64)
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk MachineRegs CalleeSavedPreserved SepProp SepPersistent Dfrac Entails GName
  ptsTo ptsTo_nil ptsToU64 ptsToUninit StackBelow regsOwn Reaches
  sepExists sepExists_intro sepExists_elim sepExists_mono
  sepConj_mono_right emp_sepConj
  pure_sepConj_intro_left pure_sepConj_elim_left
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.MuslRust (
  MuslAllocVmaDepsIfaceAt memcpyAtom memcpyUninitSpec
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30 memcpy_uninit_sym_ok
)
open VerifiedLibraries.Mallocng (
  MallocngPlacement MallocngHeapPAt Gib2IfacePred MallocngBlock mkMallocngIfaceGib2
)
open VerifiedLibraries.Mallocng.Pure (MMAP_THRESHOLD mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (
  rawVecMinNonZeroCap rawVecGrowCapGen rawVecGrowCapGen_ge_req
)
open CryptoVerification.LibsignalProtoCodec (WireType mergeBytes)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolAllocDropCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  promotableEvenDropInlineCallSpec promotableEvenDropInlineCallSpec_frameX16
  promotableEvenDropInlineCallSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  prostBytesMergeVecAtom prostBytesMergeSubStack ProstBufCursorOwn ProstDecodeErr0Own
)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (
  PROTO_LEN_CAP varintErrPhys varintErrSlots
)
open LibsignalBinary.Proofs.Protocol.CodecsProst2 (reaches_perm_from_2nd)
open LibsignalBinary.Proofs.Protocol.CodecsProst9 (
  even_ptr_or1_props sp_off_eq sp_sub224_bound uninit_split_at
  BytesMergeSavedRegs bmSavedRegs_step bmSavedRegs_after_call BytesMergeSavedArea csp_of_epilogue
  reaches_with_vtable_slot reaches_drop_vtable_slot
  bm_reaches_forget_scratch reaches_pair_u64 reaches_clear_old_vec
)
open LibsignalBinary.Proofs.Protocol.CodecsProst10 (
  reaches_forget_ptsTo_keep_front pack_copied_vec BytesMergeOkPost
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc1 (mallocngHeapP_rebudget)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (
  poolAllocPhys bytesValPoolPhys bytesValPoolSlots64 bytesMergePoolPhys bytesMergePoolSlots64
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5b (
  poolAllocSlots6400 poolAllocSlots6400_bytes64_pair deserPoolPredCore_pe_se_floor
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5d (DeserPoolBPred deserPoolPredCore_mono)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 (
  DeserPoolHeap DeserHeap0 deserHeap0_mono deserPoolHeap_absorb
  exit_deserPoolHeap mkDeserPoolIface
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c2 (
  doReservePoolFreshU8Spec_frameX16 doReservePoolFreshU8Spec_frameX30
  doReservePoolGrowU8Spec_frameX16 doReservePoolGrowU8Spec_frameX30
  proto_do_reserve_pool_fresh_u8_atom_ok proto_do_reserve_pool_grow_u8_atom_ok
)

attribute [local simp]
  doReservePoolFreshU8Spec_frameX16 doReservePoolFreshU8Spec_frameX30
  doReservePoolGrowU8Spec_frameX16 doReservePoolGrowU8Spec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  promotableEvenDropInlineCallSpec_frameX16 promotableEvenDropInlineCallSpec_frameX30

/-! ## 1. `DeserErr` Envelope & Error Cushion Lending -/

/-- Post-error heap envelope tracking cumulative cushion `(bPhys ≤ maxBP, bSlots ≤ maxBS)`
borrowed from `DeserPoolPred`'s `9.5 MiB / 200-slot` floor. -/
@[expose] def DeserErr (γ : GName) (pl : LinkPlacement)
    (gid0 ma0 m0 paFloor saFloor maxBP maxBS : Nat) : SepProp :=
  ∃ₛ bPhys bSlots : Nat,
    ⌜bPhys ≤ maxBP ∧ bSlots ≤ maxBS⌝ ∗
    DeserPoolHeap γ pl gid0 ma0 m0 paFloor saFloor bPhys bSlots 0 0 0 0

theorem deserPoolHeap_to_err (γ : GName) (pl : LinkPlacement)
    {gid0 ma0 m0 paFloor saFloor bPhys bSlots maxBP maxBS remPhys remSlots6400 pa sa : Nat}
    (hbp : bPhys ≤ maxBP) (hbs : bSlots ≤ maxBS) :
    DeserPoolHeap γ pl gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400 pa sa ⊢
      DeserErr γ pl gid0 ma0 m0 paFloor saFloor maxBP maxBS := by
  have hreb :
      DeserPoolHeap γ pl gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400 pa sa ⊢
      DeserPoolHeap γ pl gid0 ma0 m0 paFloor saFloor bPhys bSlots 0 0 0 0 := by
    refine mallocngHeapP_rebudget fun _ pe1 se1 _ hP => ?_
    refine ⟨pa + pe1, sa + se1, by omega, by omega, ?_⟩
    unfold DeserPoolBPred at hP ⊢
    exact ⟨deserPoolPredCore_mono (by omega) (by omega) (by omega) (by omega) hP.1,
      by have := hP.2; unfold Gib2IfacePred at *; omega⟩
  refine Entails.trans hreb ?_
  refine Entails.trans ?_ (sepExists_intro _ bPhys)
  refine Entails.trans ?_ (sepExists_intro _ bSlots)
  exact pure_sepConj_intro_left ⟨hbp, hbs⟩ Entails.rfl

theorem deserHeap0_to_err (γ : GName) (pl : LinkPlacement)
    {gid0 ma0 m0 paFloor saFloor maxBP maxBS remPhys remSlots6400 : Nat} :
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 ⊢
      DeserErr γ pl gid0 ma0 m0 paFloor saFloor maxBP maxBS :=
  deserPoolHeap_to_err γ pl (Nat.zero_le _) (Nat.zero_le _)

theorem deserErr_mono (γ : GName) (pl : LinkPlacement)
    {gid0 ma0 m0 paFloor saFloor bp1 bp2 bs1 bs2 : Nat}
    (hp : bp1 ≤ bp2) (hs : bs1 ≤ bs2) :
    DeserErr γ pl gid0 ma0 m0 paFloor saFloor bp1 bs1 ⊢
      DeserErr γ pl gid0 ma0 m0 paFloor saFloor bp2 bs2 :=
  sepExists_mono fun _ => sepExists_mono fun _ =>
    pure_sepConj_elim_left fun ⟨h1, h2⟩ =>
      pure_sepConj_intro_left ⟨Nat.le_trans h1 hp, Nat.le_trans h2 hs⟩ Entails.rfl

theorem deserErr_lend (γ : GName) (pl : LinkPlacement)
    {gid0 ma0 m0 paFloor saFloor maxBP maxBS addP addS : Nat}
    (hp : maxBP + addP ≤ 9400000) (hs : maxBS + addS ≤ 196) :
    DeserErr γ pl gid0 ma0 m0 paFloor saFloor maxBP maxBS ⊢
      ∃ₛ bP bS : Nat,
        ⌜bP ≤ maxBP + addP ∧ bS ≤ maxBS + addS⌝ ∗
        DeserPoolHeap γ pl gid0 ma0 m0 paFloor saFloor bP bS 0 0 addP addS := by
  refine sepExists_elim fun bP0 => sepExists_elim fun bS0 =>
    pure_sepConj_elim_left fun ⟨hbP0, hbS0⟩ => ?_
  have hreb :
      DeserPoolHeap γ pl gid0 ma0 m0 paFloor saFloor bP0 bS0 0 0 0 0 ⊢
      DeserPoolHeap γ pl gid0 ma0 m0 paFloor saFloor (bP0 + addP) (bS0 + addS) 0 0 addP addS := by
    refine mallocngHeapP_rebudget fun _ pe1 se1 _ hP => ?_
    unfold DeserPoolBPred at hP
    obtain ⟨hpe, hse⟩ := deserPoolPredCore_pe_se_floor hP.1
    refine ⟨pe1 - addP, se1 - addS, by omega, by omega, ?_⟩
    unfold DeserPoolBPred
    rw [show pe1 - addP + (bP0 + addP) = pe1 + bP0 by omega,
        show se1 - addS + (bS0 + addS) = se1 + bS0 by omega]
    exact ⟨hP.1, by have := hP.2; unfold Gib2IfacePred at *; omega⟩
  refine Entails.trans hreb ?_
  refine Entails.trans ?_ (sepExists_intro _ (bP0 + addP))
  refine Entails.trans ?_ (sepExists_intro _ (bS0 + addS))
  exact pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl

theorem exit_deserErr (γ : GName) (pl : LinkPlacement)
    {gid0 ma0 m0 paFloor saFloor maxBP maxBS : Nat}
    (hp : maxBP ≤ 9000000) (hs : maxBS ≤ 180) :
    DeserErr γ pl gid0 ma0 m0 paFloor saFloor maxBP maxBS ⊢
      MallocngHeapPAt .gib2 Gib2IfacePred γ pl paFloor saFloor := by
  refine sepExists_elim fun bP => sepExists_elim fun bS =>
    pure_sepConj_elim_left fun ⟨hbP, hbS⟩ => ?_
  have h := exit_deserPoolHeap γ pl (gid0 := gid0) (ma0 := ma0) (m0 := m0)
    (paFloor := paFloor) (saFloor := saFloor) (bPhys := bP) (bSlots := bS)
    (remPhys := 0) (remSlots6400 := 0) (pa := 0) (sa := 0)
    (Nat.le_trans hbP hp) (Nat.le_trans hbS hs)
  rwa [Nat.add_zero, Nat.add_zero] at h

theorem mallocPhysCost_72_le : mallocPhysCost 72 ≤ 1200000 ∧ mallocSlotsCost 72 ≤ 36 := by
  have hlt : 72 < MMAP_THRESHOLD := by decide
  refine ⟨?_, ?_⟩
  · unfold mallocPhysCost; simp only [hlt, ↓reduceIte, Nat.min_def]; split <;> omega
  · unfold mallocSlotsCost; simp [hlt]

theorem mallocPhysCost_128_le : mallocPhysCost 128 ≤ 1200000 ∧ mallocSlotsCost 128 ≤ 36 := by
  have hlt : 128 < MMAP_THRESHOLD := by decide
  refine ⟨?_, ?_⟩
  · unfold mallocPhysCost; simp only [hlt, ↓reduceIte, Nat.min_def]; split <;> omega
  · unfold mallocSlotsCost; simp [hlt]

theorem varintErr_le : varintErrPhys ≤ 2200000 ∧ varintErrSlots ≤ 68 := by
  have hlt72 : 72 < MMAP_THRESHOLD := by decide
  have hlt128 : 128 < MMAP_THRESHOLD := by decide
  have hp72 : mallocPhysCost 72 ≤ 1081344 := by
    unfold mallocPhysCost; simp only [hlt72, ↓reduceIte, Nat.min_def]; split <;> omega
  have hp128 : mallocPhysCost 128 ≤ 1081344 := by
    unfold mallocPhysCost; simp only [hlt128, ↓reduceIte, Nat.min_def]; split <;> omega
  have hs72 : mallocSlotsCost 72 = 32 := by unfold mallocSlotsCost; simp [hlt72]
  have hs128 : mallocSlotsCost 128 = 32 := by unfold mallocSlotsCost; simp [hlt128]
  unfold varintErrPhys varintErrSlots; omega

/-! ## 2. Pure `bytesValPoolPhys` / `bytesValPoolSlots64` Bounds & `prostBytesMergePoolSpec` -/

private theorem poolAllocPhys_le_linear {k : Nat} (hk : 1 ≤ k) :
    poolAllocPhys k ≤ 2 * k + 24576 := by
  unfold poolAllocPhys
  by_cases h0 : k = 0
  · omega
  · by_cases h126 : k ≤ 126
    · simp [h0, h126]
    · simp [h0, h126]

private theorem poolAllocSlots6400_le_25600 (k : Nat) : poolAllocSlots6400 k ≤ 25600 := by
  unfold poolAllocSlots6400
  by_cases h0 : k = 0
  · simp [h0]
  · by_cases h64 : k ≤ 64
    · simp [h0, h64]
    · by_cases h108 : k ≤ 108
      · simp [h0, h64, h108]
      · by_cases h126 : k ≤ 126 <;> simp [h0, h64, h108, h126]

theorem bytesValPool_alloc_only {n : Nat} (hn : 1 ≤ n) :
    poolAllocPhys n ≤ bytesValPoolPhys n ∧
    poolAllocSlots6400 n ≤ 100 * bytesValPoolSlots64 n := by
  have hne0 : n ≠ 0 := by omega
  by_cases h64 : n ≤ 64
  · have h126 : n ≤ 126 := by omega
    unfold poolAllocPhys bytesValPoolPhys poolAllocSlots6400 bytesValPoolSlots64
    simp [hne0, h64, h126]
  · have hl := poolAllocPhys_le_linear hn
    have hs := poolAllocSlots6400_le_25600 n
    unfold bytesValPoolPhys bytesValPoolSlots64
    simp only [hne0, h64, ↓reduceIte]; omega

theorem bytesValPool_alloc_and_reserve {n oldCap : Nat} (hn : 1 ≤ n) (holt : oldCap < n) :
    let newCap := rawVecGrowCapGen 1 oldCap n
    poolAllocPhys n + poolAllocPhys newCap ≤ bytesValPoolPhys n ∧
    poolAllocSlots6400 n + poolAllocSlots6400 newCap ≤ 100 * bytesValPoolSlots64 n := by
  dsimp only
  have hne0 : n ≠ 0 := by omega
  have hm8 : rawVecMinNonZeroCap 1 = 8 := rfl
  let newCap := rawVecGrowCapGen 1 oldCap n
  have hge8 : 8 ≤ newCap := Nat.le_max_right _ _
  have hnew_ne0 : newCap ≠ 0 := by omega
  by_cases h64 : n ≤ 64
  · have hnew126 : newCap ≤ 126 := by
      dsimp only [newCap, rawVecGrowCapGen]
      rw [hm8, Nat.max_le, Nat.max_le]
      exact ⟨⟨by omega, by omega⟩, by decide⟩
    have hn126 : n ≤ 126 := by omega
    have hp : poolAllocPhys n + poolAllocPhys newCap ≤ bytesValPoolPhys n := by
      unfold poolAllocPhys bytesValPoolPhys
      simp [hne0, hnew_ne0, h64, hn126, hnew126]
    exact ⟨hp, poolAllocSlots6400_bytes64_pair hn h64 hnew126⟩
  · have hnew2n : newCap ≤ 2 * n := by
      dsimp only [newCap, rawVecGrowCapGen]
      rw [hm8, Nat.max_le, Nat.max_le]
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    have hp1 := poolAllocPhys_le_linear hn
    have hp2 := poolAllocPhys_le_linear (by omega : 1 ≤ newCap)
    have hs1 := poolAllocSlots6400_le_25600 n
    have hs2 := poolAllocSlots6400_le_25600 newCap
    dsimp only [newCap] at hnew2n hp2 hs2
    unfold bytesValPoolPhys bytesValPoolSlots64
    simp only [hne0, h64, ↓reduceIte]; omega

@[simp] theorem prostBytesMergeSubStack_deser_eq {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400 : Nat) :
    prostBytesMergeSubStack (mkDeserPoolIface hpl muslDeps auxvPtr pairs randPtr rand16
      secureByte γ gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400) = 5136 := by
  unfold prostBytesMergeSubStack
  rw [PoolAlloc5c1.mkDeserPoolIface_mallocStackNeed,
    PoolAlloc5c1.mkDeserPoolIface_reallocStackNeed,
    PoolAlloc5c1.mkDeserPoolIface_freeStackNeed]
  decide

/-- Pooled `.gib2` `AbiSpec` for `prostBytesMergeVecAtom` (`P038`) over `DeserHeap0`. -/
@[expose] def prostBytesMergePoolSpec (γ : GName) (pl : LinkPlacement) (wt : WireType)
    (vecPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (oldBs bs : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) : AbiSpec where
  stackNeed := 224 + 5136
  pre := fun rb =>
    ⌜rb.x0.truncate 8 = BitVec.ofNat 8 wt.toNat ∧
      rb.x1 = vecPtr ∧
      rb.x2 = bufPtrPtr ∧
      bs.length ≤ PROTO_LEN_CAP ∧
      bytesMergePoolPhys wt bs ≤ remPhys ∧
      100 * bytesMergePoolSlots64 wt bs ≤ remSlots6400⌝ ∗
    RustVecU8Own (MallocngBlock γ) vecPtr .full oldBs ∗
    ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗
    ptsTo dataPtr dq bs ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  post := fun _ rb' =>
    match mergeBytes wt bs with
    | some (valBs, bs') =>
      ⌜rb'.x0 = 0#64⌝ ∗
      RustVecU8Own (MallocngBlock γ) vecPtr .full valBs ∗
      ProstBufCursorOwn bufPtrPtr slicePtr
        (dataPtr + BitVec.ofNat 64 (bs.length - bs'.length)) bs' ∗
      ptsTo dataPtr dq bs ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
        (remPhys - bytesMergePoolPhys wt bs)
        (remSlots6400 - 100 * bytesMergePoolSlots64 wt bs)
    | none =>
      RustVecU8Own (MallocngBlock γ) vecPtr .full oldBs ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗
      ptsToUninit slicePtr 16 ∗
      ptsTo dataPtr dq bs ∗
      ProstDecodeErr0Own (MallocngBlock γ) rb'.x0 ∗
      DeserErr γ pl gid0 ma0 m0 paFloor saFloor 1200000 36

@[simp] theorem prostBytesMergePoolSpec_frameX16 (γ : GName) (pl : LinkPlacement) (wt : WireType)
    (vecPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (oldBs bs : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    (prostBytesMergePoolSpec γ pl wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs
      gid0 ma0 m0 paFloor saFloor remPhys remSlots6400).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => by cases mergeBytes wt bs <;> rfl⟩

@[simp] theorem prostBytesMergePoolSpec_frameX30 (γ : GName) (pl : LinkPlacement) (wt : WireType)
    (vecPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (oldBs bs : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    (prostBytesMergePoolSpec γ pl wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs
      gid0 ma0 m0 paFloor saFloor remPhys remSlots6400).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => by cases mergeBytes wt bs <;> rfl⟩

/-! ## 3. Pooled Positive-Length Stages (`+0x2b4` & `+0x278`) -/

@[expose] def BytesMergePoolOkPost (γ : GName) (pl : LinkPlacement)
    (vecPtr bufPtrPtr slicePtr dataPtr len : BitVec 64)
    (dq : Dfrac) (bs rest : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPOut remSOut : Nat) (rb : MachineRegs) :
    BitVec 64 → SepProp := fun pc' =>
  ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb',
    ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
    StackBelow rb.sp (224 + 5136) ∗
    (⌜rb'.x0 = 0#64⌝ ∗
      RustVecU8Own (MallocngBlock γ) vecPtr .full (rest.take len.toNat) ∗
      ProstBufCursorOwn bufPtrPtr slicePtr
        (dataPtr + BitVec.ofNat 64 (bs.length - (rest.drop len.toNat).length))
        (rest.drop len.toNat) ∗
      ptsTo dataPtr dq bs ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPOut remSOut)

theorem reaches_of_bytesMergeOkPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {pc : BitVec 64} {P : SepProp}
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (vecPtr bufPtrPtr slicePtr dataPtr len : BitVec 64)
    (dq : Dfrac) (bs rest : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPOut remSOut : Nat) (rb : MachineRegs)
    (h : Reaches onExit pc P
      (BytesMergeOkPost
        (mkDeserPoolIface hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
          gid0 ma0 m0 paFloor saFloor 0 0 remPOut remSOut)
        vecPtr bufPtrPtr slicePtr dataPtr len dq bs rest 0 0 rb)) :
    Reaches onExit pc P
      (BytesMergePoolOkPost γ pl vecPtr bufPtrPtr slicePtr dataPtr len dq bs rest
        gid0 ma0 m0 paFloor saFloor remPOut remSOut rb) := by
  refine Reaches.conseq Entails.rfl (fun _ => ?_) h
  unfold BytesMergeOkPost BytesMergePoolOkPost
  simp only [prostBytesMergeSubStack_deser_eq, PoolAlloc5c1.mkDeserPoolIface_block,
    PoolAlloc5c1.mkDeserPoolIface_heap]
  refine sepConj_mono_right _ (sepExists_mono fun rb' => ?_)
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
  refine sepExists_elim fun pa => sepExists_elim fun sa =>
    pure_sepConj_elim_left fun ⟨hx0, _, _⟩ =>
      pure_sepConj_intro_left hx0 ?_
  have habs := deserPoolHeap_absorb γ pl (gid0 := gid0) (ma0 := ma0) (m0 := m0)
    (paFloor := paFloor) (saFloor := saFloor) (bPhys := 0) (bSlots := 0)
    (remPhys := remPOut) (remSlots6400 := remSOut) (pa := pa) (sa := sa)
    (Nat.zero_le _) (Nat.zero_le _)
  sep_rw [habs]; sep_perm

private theorem prep_poolReserveGrow_empty (γ : GName) (oldPtr : BitVec 64) (oldCap : Nat) :
    (ptsToUninit oldPtr oldCap ∗ MallocngBlock γ oldPtr oldCap) ⊢
      (ptsTo oldPtr .full ([] : List (BitVec 8)) ∗
        ptsToUninit oldPtr (oldCap - 0) ∗
        MallocngBlock γ oldPtr oldCap) := by
  rw [ptsTo_nil, emp_sepConj, Nat.sub_zero]; exact Entails.rfl

private theorem post_poolReserveGrow_empty (γ : GName) (newPtr : BitVec 64) (newCap : Nat) :
    (ptsTo newPtr .full ([] : List (BitVec 8)) ∗
      ptsToUninit newPtr (newCap - 0) ∗
      MallocngBlock γ newPtr newCap) ⊢
      (ptsToUninit newPtr newCap ∗ MallocngBlock γ newPtr newCap) := by
  rw [ptsTo_nil, emp_sepConj, Nat.sub_zero]; exact Entails.rfl

private theorem bytes_merge_pool_copy_out_at_2b4 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {r3 : MachineRegs}
    (γ : GName)
    (dstCap gid0 ma0 m0 paFloor saFloor remPOut remSOut : Nat)
    (vtEven fnDropEven : BitVec 64)
    (hvt_even : ctx ⊢ ptsToU64 (vtEven + 32#64) .discarded fnDropEven)
    (hdrop_even : ∀ dataVal slicePtr off dropLen physAvail slotsAvail,
      AbiCallOk onExit fnDropEven ctx
        (promotableEvenDropInlineCallSpec
          (DeserPoolHeap γ pl gid0 ma0 m0 paFloor saFloor 0 0 remPOut remSOut)
          (MallocngBlock γ) (48 + 1680) dataVal slicePtr off dropLen physAvail slotsAvail))
    (vecPtr bufPtrPtr slicePtr dataPtr allocPtr dstPtr len : BitVec 64)
    (dq : Dfrac) (bs rest : List (BitVec 8))
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0)
    (hsp224 : 224 + 5136 ≤ rb.sp.toNat)
    (hlen_ne : len ≠ 0#64) (hlen_le : len.toNat ≤ rest.length) (hr62 : rest.length < 2 ^ 62)
    (hvec24 : vecPtr.toNat + 24 ≤ 2 ^ 64) (hdst_ge : len.toNat ≤ dstCap) (hdst63 : dstCap < 2 ^ 63)
    (hdstNe : dstPtr ≠ 0#64) (hdstBd : dstPtr.toNat + dstCap ≤ 2 ^ 64)
    (hallocNe : allocPtr ≠ 0#64) (hallocEven : allocPtr.getLsbD 0 = false)
    (hallocBd : allocPtr.toNat + len.toNat ≤ 2 ^ 64)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded prostBytesMergeVecAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hs : BytesMergeSavedRegs rb r3) (hx19 : r3.x19 = vecPtr) (hx20 : r3.x20 = len)
    (hx21 : r3.x21 = allocPtr) (hx22 : r3.x22 = allocPtr ||| 1#64)
    (hx23 : r3.x23 = 0#64) (hx24 : r3.x24 = vtEven) :
    Reaches onExit (pl.atomAddr prostBytesMergeVecAtom.id + 0x2b4#64)
      (ctx ∗ regsOwn r3 ∗ BytesMergeSavedArea rb 5136 ∗
        ptsToUninit (rb.sp - 224#64) 56 ∗
        ptsToUninit (rb.sp - 224#64 + 56#64) 16 ∗ ptsToUninit (rb.sp - 224#64 + 72#64) 16 ∗
        ptsToU64 (rb.sp - 224#64 + 88#64) .full len ∗
        ptsToU64 (rb.sp - 224#64 + 96#64) .full allocPtr ∗
        ptsToU64 (rb.sp - 224#64 + 104#64) .full len ∗
        ptsTo (rb.sp - 224#64 + 112#64) .full (leBytes64 vtEven ++ leBytes64 allocPtr) ∗
        ptsToU64 (rb.sp - 224#64 + 128#64) .full len ∗
        ptsToU64 (rb.sp - 224#64 + 136#64) .full (allocPtr ||| 1#64) ∗
        ptsTo (rb.sp - 224#64 + 144#64) .full (leBytes64 0#64) ∗
        ptsToUninit (rb.sp - 224#64 + 152#64) 8 ∗
        ptsToU64 vecPtr .full (BitVec.ofNat 64 dstCap) ∗
        ptsToU64 (vecPtr + 8#64) .full dstPtr ∗ ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
        ptsToUninit dstPtr dstCap ∗ MallocngBlock γ dstPtr dstCap ∗
        ptsTo allocPtr .full (rest.take len.toNat) ∗ MallocngBlock γ allocPtr len.toNat ∗
        ProstBufCursorOwn bufPtrPtr slicePtr
          (dataPtr + BitVec.ofNat 64 (bs.length - (rest.drop len.toNat).length))
          (rest.drop len.toNat) ∗
        ptsTo dataPtr dq bs ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPOut remSOut)
      (BytesMergePoolOkPost γ pl vecPtr bufPtrPtr slicePtr dataPtr len dq bs rest
        gid0 ma0 m0 paFloor saFloor remPOut remSOut rb) := by
  have hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl :=
    Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel)
  have hv2c8 := hpl.no_veneers prostBytesMergeVecAtom.id 0x2c8
  have hsp0_224 : (rb.sp - 224#64).toNat + 224 ≤ 2 ^ 64 := sp_sub224_bound hsp224
  have hlen_pos : 1 ≤ len.toNat := by
    by_contra h0; apply hlen_ne; apply BitVec.eq_of_toNat_eq; change len.toNat = 0; omega
  have hlen63 : len.toNat < 2 ^ 63 := by omega
  have htk_len : (rest.take len.toNat).length = len.toNat := List.length_take_of_le hlen_le
  have hlen_bv : BitVec.ofNat 64 len.toNat = len := by simp
  rcases sp_off_eq (rb.sp - 224#64) with ⟨_, _, _, _, _, _, h88_8, _, _, _, _⟩
  dsimp only [BytesMergeSavedArea, DeserHeap0]
  have hsp_r := hs.1; have hx29_r := hs.2.1
  conv => arg 3; arg 2; arg 1; rw [show r3 = { r3 with
      x19 := vecPtr, x20 := len, x21 := allocPtr, x22 := allocPtr ||| 1#64,
      x23 := 0#64, x24 := vtEven,
      x29 := (rb.sp - 224#64) + 160#64, sp := rb.sp - 224#64 } by
    cases r3; dsimp at hx19 hx20 hx21 hx22 hx23 hx24 hsp_r hx29_r
    subst hx19 hx20 hx21 hx22 hx23 hx24 hsp_r hx29_r; rfl]
  sym_branch hcbz_len
  · exfalso; exact hlen_ne (eq_of_beq hcbz_len)
  · have hd0 : ptsToUninit dstPtr dstCap = ptsToUninit (dstPtr + 0#64) (dstCap - 0) := by
      rw [BitVec.add_zero, Nat.sub_zero]
    rw [hd0, uninit_split_at dstPtr 0 len.toNat dstCap (by omega) hdstBd, BitVec.add_zero]
    sym_steps
    have hm_out : AbiCallOk onExit (pl.symAddr "memcpy") ctx
        (memcpyUninitSpec .full (rest.take len.toNat)) :=
      AbiCallOk.mono_ctx hmc_ctx (memcpy_uninit_sym_ok .full (rest.take len.toNat) hpl.runtime.sym_memcpy)
    have hpure_mout :
        (rest.take len.toNat).length = len.toNat ∧
        dstPtr.toNat + len.toNat ≤ 2 ^ 64 ∧
        allocPtr.toNat + len.toNat ≤ 2 ^ 64 := ⟨htk_len, by omega, hallocBd⟩
    sym_call hm_out
    have hcs_m : CalleeSavedPreserved _ _ := ‹_›
    have hs_m := bmSavedRegs_after_call hs hcs_m
    sym_open_inv as ⟨_⟩
    sym_steps to 0x2d8
    refine reaches_forget_ptsTo_keep_front allocPtr (rest.take len.toNat) len.toNat htk_len
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_with_vtable_slot hvt_even ?_
    sym_steps
    apply reaches_drop_vtable_slot
    have hor1 := even_ptr_or1_props hallocEven
    have h_u : ptsToUninit allocPtr len.toNat ⊢
        ptsToUninit ((allocPtr ||| 1#64) &&& 0xfffffffffffffffe#64) (len.toNat + 0) := by
      rw [hor1.2, Nat.add_zero]; exact Entails.rfl
    have h_b : MallocngBlock γ allocPtr len.toNat ⊢
        MallocngBlock γ ((allocPtr ||| 1#64) &&& 0xfffffffffffffffe#64) (len.toNat + 0) := by
      rw [hor1.2, Nat.add_zero]; exact Entails.rfl
    refine Reaches.mono_pre (by sep_rw [h_u]; sep_rw [h_b]; exact Entails.rfl) ?_
    have hdrop_call := hdrop_even (allocPtr ||| 1#64) (allocPtr + len) len.toNat 0 0 0
    have hd_slice : allocPtr + len =
        ((allocPtr ||| 1#64) &&& 0xfffffffffffffffe#64) + BitVec.ofNat 64 len.toNat := by
      rw [hor1.2, hlen_bv]
    have hd_lsb : (allocPtr ||| 1#64).getLsbD 0 = true := hor1.1
    have hd_ne : ((allocPtr ||| 1#64) &&& 0xfffffffffffffffe#64) ≠ 0#64 := by rwa [hor1.2]
    have hd_pos : 1 ≤ len.toNat + 0 := hlen_pos
    have hd_63 : len.toNat + 0 < 2 ^ 63 := hlen63
    have hd_bd : ((allocPtr ||| 1#64) &&& 0xfffffffffffffffe#64).toNat + (len.toNat + 0) ≤ 2 ^ 64 := by
      rw [hor1.2, Nat.add_zero]; exact hallocBd
    sym_call hdrop_call
    have hcs_drop : CalleeSavedPreserved _ _ := ‹_›
    have hs_drop := bmSavedRegs_after_call hs_m hcs_drop
    sym_steps
    refine reaches_pair_u64 (rb.sp - 224#64 + 88#64) len allocPtr h88_8
      (by sep_frame; exact Entails.rfl) ?_
    have h128_8 : (rb.sp - 224#64 + 128#64) + 8#64 = rb.sp - 224#64 + 136#64 := by
      rw [BitVec.add_assoc]; rfl
    refine reaches_pair_u64 (rb.sp - 224#64 + 128#64) len (allocPtr ||| 1#64) h128_8
      (by sep_frame; exact Entails.rfl) ?_
    refine bm_reaches_forget_scratch (rb.sp - 224#64)
      (leBytes64 len ++ leBytes64 allocPtr) (leBytes64 len)
      (leBytes64 vtEven ++ leBytes64 allocPtr) (leBytes64 len ++ leBytes64 (allocPtr ||| 1#64))
      (leBytes64 0#64) (by omega) (by simp [leBytes64]) (by simp [leBytes64])
      (by simp [leBytes64]) (by simp [leBytes64]) (by simp [leBytes64])
      (by dsimp [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    unfold BytesMergePoolOkPost; sym_stack_free
    sym_bind_regs rEnd
    refine Carbon.Reaches.ret (Q := fun rb' =>
      StackBelow rb.sp (224 + 5136) ∗
      (⌜rb'.x0 = 0#64⌝ ∗
        RustVecU8Own (MallocngBlock γ) vecPtr .full (rest.take len.toNat) ∗
        ProstBufCursorOwn bufPtrPtr slicePtr
          (dataPtr + BitVec.ofNat 64 (bs.length - (rest.drop len.toNat).length))
          (rest.drop len.toNat) ∗
        ptsTo dataPtr dq bs ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPOut remSOut))
      rfl (csp_of_epilogue (rEnd := rEnd) hs_drop) ?_
    refine Entails.trans ?_ (Carbon.bupd_intro _)
    have hpack := pack_copied_vec (MallocngBlock γ) vecPtr dstPtr len dstCap rest
      (by omega) hvec24 hlen_le hdst_ge hdst63 hdstNe hdstBd
    have habs := deserPoolHeap_absorb γ pl (gid0 := gid0) (ma0 := ma0) (m0 := m0)
      (paFloor := paFloor) (saFloor := saFloor) (bPhys := 0) (bSlots := 0)
      (remPhys := remPOut) (remSlots6400 := remSOut)
      (pa := 0 + VerifiedLibraries.Mallocng.Pure.freePhysRefund (len.toNat + 0)) (sa := 0)
      (Nat.zero_le _) (Nat.zero_le _)
    sep_rw [hpack]; sep_rw [habs]
    sep_frame

theorem bytes_merge_pool_vec_append_at_278 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {r2 : MachineRegs}
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (gid0 ma0 m0 paFloor saFloor remPAfter remSAfter remPOut remSOut : Nat)
    (vtEven fnDropEven : BitVec 64)
    (hvt_even : ctx ⊢ ptsToU64 (vtEven + 32#64) .discarded fnDropEven)
    (hdrop_even : ∀ dataVal slicePtr off dropLen physAvail slotsAvail,
      AbiCallOk onExit fnDropEven ctx
        (promotableEvenDropInlineCallSpec
          (DeserPoolHeap γ pl gid0 ma0 m0 paFloor saFloor 0 0 remPOut remSOut)
          (MallocngBlock γ) (48 + 1680) dataVal slicePtr off dropLen physAvail slotsAvail))
    (vecPtr bufPtrPtr slicePtr dataPtr allocPtr len : BitVec 64)
    (dq : Dfrac) (oldBs bs rest : List (BitVec 8))
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0)
    (hsp224 : 224 + 5136 ≤ rb.sp.toNat)
    (hlen_ne : len ≠ 0#64) (hlen_le : len.toNat ≤ rest.length)
    (hr_le : rest.length ≤ bs.length) (hbs_cap : bs.length ≤ PROTO_LEN_CAP)
    (hallocNe : allocPtr ≠ 0#64) (hallocEven : allocPtr.getLsbD 0 = false)
    (hallocBd : allocPtr.toNat + len.toNat ≤ 2 ^ 64)
    (hrem_skip : remPOut ≤ remPAfter ∧ remSOut ≤ remSAfter)
    (hrem_res : ∀ oldCap, oldCap < len.toNat →
      let newCap := rawVecGrowCapGen 1 oldCap len.toNat
      poolAllocPhys newCap ≤ remPAfter ∧ poolAllocSlots6400 newCap ≤ remSAfter ∧
      remPOut ≤ remPAfter - poolAllocPhys newCap ∧
      remSOut ≤ remSAfter - poolAllocSlots6400 newCap)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded prostBytesMergeVecAtom pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (hs : BytesMergeSavedRegs rb r2)
    (hx19 : r2.x19 = vecPtr) (hx23 : r2.x23 = 0#64) :
    Reaches onExit (pl.atomAddr prostBytesMergeVecAtom.id + 0x278#64)
      (ctx ∗ regsOwn r2 ∗ BytesMergeSavedArea rb 5136 ∗
        ptsToUninit (rb.sp - 224#64) 56 ∗
        ptsToUninit (rb.sp - 224#64 + 56#64) 16 ∗ ptsToUninit (rb.sp - 224#64 + 72#64) 16 ∗
        ptsToU64 (rb.sp - 224#64 + 88#64) .full len ∗
        ptsToU64 (rb.sp - 224#64 + 96#64) .full allocPtr ∗
        ptsToU64 (rb.sp - 224#64 + 104#64) .full len ∗
        ptsTo (rb.sp - 224#64 + 112#64) .full (leBytes64 vtEven ++ leBytes64 allocPtr) ∗
        ptsToU64 (rb.sp - 224#64 + 128#64) .full len ∗
        ptsToU64 (rb.sp - 224#64 + 136#64) .full (allocPtr ||| 1#64) ∗
        ptsToUninit (rb.sp - 224#64 + 144#64) 8 ∗ ptsToUninit (rb.sp - 224#64 + 152#64) 8 ∗
        RustVecU8Own (MallocngBlock γ) vecPtr .full oldBs ∗
        ptsTo allocPtr .full (rest.take len.toNat) ∗ MallocngBlock γ allocPtr len.toNat ∗
        ProstBufCursorOwn bufPtrPtr slicePtr
          (dataPtr + BitVec.ofNat 64 (bs.length - (rest.drop len.toNat).length))
          (rest.drop len.toNat) ∗
        ptsTo dataPtr dq bs ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPAfter remSAfter)
      (BytesMergePoolOkPost γ pl vecPtr bufPtrPtr slicePtr dataPtr len dq bs rest
        gid0 ma0 m0 paFloor saFloor remPOut remSOut rb) := by
  have hv334 := hpl.no_veneers prostBytesMergeVecAtom.id 0x334
  have hsp0_224 : (rb.sp - 224#64).toNat + 224 ≤ 2 ^ 64 := sp_sub224_bound hsp224
  have hcap_val : PROTO_LEN_CAP = 67108864 := rfl
  have hm8 : rawVecMinNonZeroCap 1 = 8 := rfl
  have hlen_pos : 1 ≤ len.toNat := by
    by_contra h0; apply hlen_ne; apply BitVec.eq_of_toNat_eq; change len.toNat = 0; omega
  dsimp only [BytesMergeSavedArea]
  have hsp_r := hs.1; have hx29_r := hs.2.1
  conv => arg 3; arg 2; arg 1; rw [show r2 = { r2 with
      x19 := vecPtr, x23 := 0#64,
      x29 := (rb.sp - 224#64) + 160#64, sp := rb.sp - 224#64 } by
    cases r2; dsimp at hx19 hx23 hsp_r hx29_r; subst hx19 hx23 hsp_r hx29_r; rfl]
  sym_open_inv [RustVecU8Own] as ⟨oldCap, oldPtr, hvec24, hold_le, hold63, holdNe, holdBd⟩
  sym_steps; sym_branch hblo_dead
  · exfalso; simp [BitVec.not_lt_zero] at hblo_dead
  · sym_steps
    refine reaches_clear_old_vec (MallocngBlock γ) oldPtr oldCap oldBs hold_le holdBd
      (by sep_frame; exact Entails.rfl) ?_
    sym_branch hbhi_cap
    · have hold_lt : oldCap < len.toNat := by
        have h1 : BitVec.ofNat 64 oldCap < len := by simpa using hbhi_cap
        rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : oldCap < 2 ^ 64)] at h1
        exact h1
      obtain ⟨hpa_nc, hsa_nc, hremP_nc, hremS_nc⟩ := hrem_res oldCap hold_lt
      by_cases hc0 : oldCap = 0
      · subst hc0
        simp only [↓reduceIte]
        sym_steps
        let newCap := rawVecGrowCapGen 1 0 len.toNat
        have hreq_eq : (0#64 : BitVec 64).toNat + len.toNat = len.toNat := Nat.zero_add _
        have hnew_le : newCap ≤ 2 ^ 30 := by
          dsimp only [newCap, rawVecGrowCapGen]
          rw [hm8, Nat.max_le, Nat.max_le]; exact ⟨⟨by omega, by decide⟩, by decide⟩
        have hnew_ge : len.toNat ≤ newCap := by
          have := rawVecGrowCapGen_ge_req 1 0 len.toNat; dsimp only [newCap]; omega
        have hnew63 : newCap < 2 ^ 63 := by omega
        have hm_vec16 : vecPtr.toNat + 16 ≤ 2 ^ 64 := by omega
        have hsum1g : (0#64 : BitVec 64).toNat + len.toNat ≤ 2 ^ 30 := by rw [hreq_eq]; omega
        have hcap_eq : rawVecGrowCapGen 1 0 ((0#64 : BitVec 64).toNat + len.toNat) = newCap := by
          rw [hreq_eq]
        have hres := proto_do_reserve_pool_fresh_u8_atom_ok hplM muslDeps auxvPtr pairs randPtr
          rand16 secureByte γ vecPtr oldPtr gid0 ma0 m0 paFloor saFloor newCap
          remPAfter remSAfter hpl halloc hrt hm
        sym_call hres
        have hcs_res : CalleeSavedPreserved _ _ := ‹_›
        have hs_res := bmSavedRegs_after_call hs hcs_res
        sym_open_inv as ⟨newPtr, hnewNe, _, _, hnewBd⟩
        have hmono := deserHeap0_mono γ pl (gid0 := gid0) (ma0 := ma0) (m0 := m0)
          (paFloor := paFloor) (saFloor := saFloor) hremP_nc hremS_nc
        refine Reaches.mono_pre (by sep_rw [hmono]; exact Entails.rfl) ?_
        sym_steps; sym_branch hbls_new
        · apply reaches_perm_from_2nd
          · exact bytes_merge_pool_copy_out_at_2b4 γ newCap gid0 ma0 m0 paFloor saFloor remPOut remSOut
              vtEven fnDropEven hvt_even hdrop_even
              vecPtr bufPtrPtr slicePtr dataPtr allocPtr newPtr len
              dq bs rest rb hsp hsp224 hlen_ne hlen_le (by omega) hvec24
              hnew_ge hnew63 hnewNe hnewBd hallocNe hallocEven hallocBd
              hpl hcode hrt (bmSavedRegs_step hs_res) rfl rfl rfl rfl rfl rfl
          · dsimp only [BytesMergeSavedArea]; sep_perm
        · exfalso
          have hnot : ¬ (len ≤ BitVec.ofNat 64 newCap) := by simpa using hbls_new
          apply hnot
          rw [BitVec.le_def, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : newCap < 2 ^ 64)]; exact hnew_ge
      · simp only [hc0, ↓reduceIte]
        sep_rw [prep_poolReserveGrow_empty γ oldPtr oldCap]
        sym_steps
        let newCap := rawVecGrowCapGen 1 oldCap len.toNat
        have hreq_eq : (0#64 : BitVec 64).toNat + len.toNat = len.toNat := Nat.zero_add _
        have hnew_le : newCap ≤ 2 ^ 30 := by
          dsimp only [newCap, rawVecGrowCapGen]
          rw [hm8, Nat.max_le, Nat.max_le]; exact ⟨⟨by omega, by omega⟩, by decide⟩
        have hnew_ge : len.toNat ≤ newCap := by
          have := rawVecGrowCapGen_ge_req 1 oldCap len.toNat; dsimp only [newCap]; omega
        have hnew63 : newCap < 2 ^ 63 := by omega
        have hr_vec16 : vecPtr.toNat + 16 ≤ 2 ^ 64 := by omega
        have hr_old1 : 1 ≤ oldCap := by omega
        have hr_2old : 2 * oldCap ≤ 2 ^ 30 := by omega
        have hr_len_le : ([] : List (BitVec 8)).length ≤ oldCap := Nat.zero_le _
        have hsum1g : (0#64 : BitVec 64).toNat + len.toNat ≤ 2 ^ 30 := by rw [hreq_eq]; omega
        have hcap_eq : rawVecGrowCapGen 1 oldCap ((0#64 : BitVec 64).toNat + len.toNat) = newCap := by
          rw [hreq_eq]
        have hres := proto_do_reserve_pool_grow_u8_atom_ok hplM muslDeps auxvPtr pairs randPtr
          rand16 secureByte γ vecPtr oldPtr [] gid0 ma0 m0 paFloor saFloor oldCap newCap
          remPAfter remSAfter hpl halloc hrt hm
        sym_call hres
        have hcs_res : CalleeSavedPreserved _ _ := ‹_›
        have hs_res := bmSavedRegs_after_call hs hcs_res
        sym_open_inv as ⟨newPtr, hnewNe, _, _, hnewBd⟩
        sep_rw [post_poolReserveGrow_empty γ newPtr newCap]
        have hmono := deserHeap0_mono γ pl (gid0 := gid0) (ma0 := ma0) (m0 := m0)
          (paFloor := paFloor) (saFloor := saFloor) hremP_nc hremS_nc
        refine Reaches.mono_pre (by sep_rw [hmono]; exact Entails.rfl) ?_
        sym_steps; sym_branch hbls_new
        · apply reaches_perm_from_2nd
          · exact bytes_merge_pool_copy_out_at_2b4 γ newCap gid0 ma0 m0 paFloor saFloor remPOut remSOut
              vtEven fnDropEven hvt_even hdrop_even
              vecPtr bufPtrPtr slicePtr dataPtr allocPtr newPtr len
              dq bs rest rb hsp hsp224 hlen_ne hlen_le (by omega) hvec24
              hnew_ge hnew63 hnewNe hnewBd hallocNe hallocEven hallocBd
              hpl hcode hrt (bmSavedRegs_step hs_res) rfl rfl rfl rfl rfl rfl
          · dsimp only [BytesMergeSavedArea]; sep_perm
        · exfalso
          have hnot : ¬ (len ≤ BitVec.ofNat 64 newCap) := by simpa using hbls_new
          apply hnot
          rw [BitVec.le_def, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : newCap < 2 ^ 64)]; exact hnew_ge
    · have hold_ge : len.toNat ≤ oldCap := by
        have h1 : ¬ (BitVec.ofNat 64 oldCap < len) := by simpa using hbhi_cap
        rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : oldCap < 2 ^ 64)] at h1
        omega
      have hc0 : oldCap ≠ 0 := by omega
      simp only [hc0, ↓reduceIte]
      have hmono := deserHeap0_mono γ pl (gid0 := gid0) (ma0 := ma0) (m0 := m0)
        (paFloor := paFloor) (saFloor := saFloor) hrem_skip.1 hrem_skip.2
      refine Reaches.mono_pre (by sep_rw [hmono]; exact Entails.rfl) ?_
      sym_steps to 0x2b4
      apply reaches_perm_from_2nd
      · exact bytes_merge_pool_copy_out_at_2b4 γ oldCap gid0 ma0 m0 paFloor saFloor remPOut remSOut
          vtEven fnDropEven hvt_even hdrop_even
          vecPtr bufPtrPtr slicePtr dataPtr allocPtr oldPtr len
          dq bs rest rb hsp hsp224 hlen_ne hlen_le (by omega) hvec24
          hold_ge hold63 holdNe holdBd hallocNe hallocEven hallocBd
          hpl hcode hrt (bmSavedRegs_step hs) rfl rfl rfl rfl rfl rfl
      · dsimp only [BytesMergeSavedArea]; sep_perm

end LibsignalBinary.Proofs.Protocol.PoolAlloc5c3
