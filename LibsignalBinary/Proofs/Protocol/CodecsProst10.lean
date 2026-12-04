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
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.AllocGrow -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProst2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProst9 -- proof-setup: allow-public-import

/-!
# `prost::encoding::bytes::merge` Zero & Append Stages (`Protocol.CodecsProst10`)

Proves the unified zero-length (`len = 0`) merge path (`+0x164..+0x304`) and positive-length
`Vec<u8>` clear/reserve/copy-out stages (`+0x278..+0x304`, `+0x2b4..+0x304`) of
`prostBytesMergeVecAtom` (`P038`, `248i`), parametric over capacity-tracked vector ownership and
abstract reserve/drop step specs so both `MallocngIface` and pooled `DeserPoolHeap` share one
symbolic execution proof.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsProst10

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk AbiSpec MachineRegs CalleeSavedPreserved SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU64 ptsToUninit StackBelow regsOwn Reaches
  sepExists sepExists_intro pure_sepConj_elim_left pure_sepConj_intro_left
  sepConj_mono_left sepConj_mono_right sepConj_elim_right
  ptsTo_uninit_of_full bupd_frame_l bupd_frame_r
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost
  reallocPhysCost reallocSlotsCost freePhysRefund
)
open VerifiedLibraries.MuslRust (
  memcpyAtom memcpyUninitSpec memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  memcpy_uninit_sym_ok
)
open VerifiedLibraries.RustStd (
  rawVecMinNonZeroCap rawVecGrowCapGen rawVecGrowCapGen_ge_req
  rawVecGrowCapGen_le_of_bounds
  doReserveFreshSpec doReserveGrowSpec
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolAllocDropCtx bytesFromVecSym
)
open LibsignalBinary.Proofs.Protocol.AllocGrow (
  protoDoReserveAtom proto_do_reserve_fresh_atom_ok proto_do_reserve_grow_atom_ok
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  VecU8HeaderOwn BytesValOwn
  bytesFromVecEmptyCallSpec bytesFromVecEmptyCallSpec_frameX16
  bytesFromVecEmptyCallSpec_frameX30
  emptyBytesDropCallSpec emptyBytesDropCallSpec_frameX16
  emptyBytesDropCallSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  prostBytesMergeVecAtom bytesMergeStepPhys prostBytesMergeSubStack ProstBufCursorOwn
)
open LibsignalBinary.Proofs.Protocol.CodecsProst2 (reaches_perm_from_2nd)
open LibsignalBinary.Proofs.Protocol.CodecsProst9 (
  prostBytesMergeSubStack_bounds
  mallocPhysCost_le_stepPhys reallocPhysCost_le_stepPhys
  mallocSlotsCost_le_32 reallocSlotsCost_le_36
  csel_zero_min_eq_zero even_ptr_or1_props sp_off_eq sp_sub224_bound uninit_split_at
  BytesMergeSavedRegs bmSavedRegs_step bmSavedRegs_after_call BytesMergeSavedArea csp_of_epilogue
  reaches_with_vtable_slot reaches_drop_vtable_slot
  bm_scratch_split bm_reaches_forget_scratch reaches_forget_pair_u64
  reaches_prep_vec88 reaches_pair_u64 reaches_clear_old_vec
)

attribute [local irreducible] prostBytesMergeSubStack

attribute [local simp]
  bytesFromVecEmptyCallSpec_frameX16 bytesFromVecEmptyCallSpec_frameX30
  emptyBytesDropCallSpec_frameX16 emptyBytesDropCallSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30

/-! ## 1. Shared Framing, Capacity-Tracked Vector Own, & Step Specs -/

private theorem max_malloc_req_lt_pow63 : MAX_MALLOC_REQ < 2 ^ 63 := by decide

theorem reaches_forget_ptsTo_keep_front {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {r : MachineRegs} {rest F : SepProp}
    (addr : BitVec 64) (bs : List (BitVec 8)) (n : Nat) {post : BitVec 64 → SepProp}
    (hlen : bs.length = n) (hextract : rest ⊢ ptsTo addr .full bs ∗ F)
    (hk : Reaches onExit pc (ctx ∗ regsOwn r ∗ (ptsToUninit addr n ∗ F)) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post := by
  rw [← hlen] at hk
  refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ hextract)) ?_
  have hb := Entails.trans (sepConj_mono_left F (ptsTo_uninit_of_full addr bs)) (bupd_frame_r _ F)
  exact Reaches.bupd_left (Entails.trans (sepConj_mono_right ctx
    (Entails.trans (sepConj_mono_right (regsOwn r) hb) (bupd_frame_l (regsOwn r) _)))
    (bupd_frame_l ctx _)) hk

theorem prep_doReserveGrow_empty (block : BitVec 64 → Nat → SepProp) (oldPtr : BitVec 64) (oldCap : Nat) :
    (ptsToUninit oldPtr oldCap ∗ block oldPtr oldCap) ⊢
    (ptsTo oldPtr .full ([] : List (BitVec 8)) ∗ ptsToUninit oldPtr (1 * oldCap - 0) ∗ block oldPtr (1 * oldCap)) := by
  simp only [Nat.one_mul, Nat.sub_zero]; rw [Carbon.ptsTo_nil oldPtr .full]; sep_perm

theorem post_doReserveGrow_empty (block : BitVec 64 → Nat → SepProp) (newPtr : BitVec 64) (newCap : Nat) :
    (ptsTo newPtr .full ([] : List (BitVec 8)) ∗ ptsToUninit newPtr (1 * newCap - 0) ∗ block newPtr (1 * newCap)) ⊢
    (ptsToUninit newPtr newCap ∗ block newPtr newCap) := by
  simp only [Nat.one_mul, Nat.sub_zero]; rw [Carbon.ptsTo_nil newPtr .full]; sep_perm

/-- Capacity-tracked `Vec<u8>` ownership (`rfl`-identical to `PoolAlloc4e.RustVecU8CapOwn`, with
`RustVecU8Own block hdrPtr dq bs = ∃ₛ cap, BmVecCapOwn block hdrPtr dq cap bs` by `rfl`). -/
@[expose] def BmVecCapOwn (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (dq : Dfrac) (cap : Nat) (bs : List (BitVec 8)) : SepProp :=
  ∃ₛ bufPtr : BitVec 64,
    ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧
      bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
    ptsToU64 hdrPtr dq (BitVec.ofNat 64 cap) ∗
    ptsToU64 (hdrPtr + 8#64) dq bufPtr ∗
    ptsToU64 (hdrPtr + 16#64) dq (BitVec.ofNat 64 bs.length) ∗
    (if cap = 0 then emp
     else ptsTo bufPtr dq bs ∗
       (if dq = .full then
          ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
          block bufPtr cap
        else emp))

theorem bmVecCapOwn_to_own {block : BitVec 64 → Nat → SepProp}
    {hdrPtr : BitVec 64} {dq : Dfrac} {cap : Nat} {bs : List (BitVec 8)} :
    BmVecCapOwn block hdrPtr dq cap bs ⊢ RustVecU8Own block hdrPtr dq bs :=
  sepExists_intro (fun c => BmVecCapOwn block hdrPtr dq c bs) cap

theorem pack_bmVecCapOwn (block : BitVec 64 → Nat → SepProp)
    (vecPtr bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    (hvec24 : vecPtr.toNat + 24 ≤ 2 ^ 64) (hle : bs.length ≤ cap)
    (hcap63 : cap < 2 ^ 63) (hne : bufPtr ≠ 0#64) (hbd : bufPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      (if cap = 0 then emp
       else ptsTo bufPtr .full bs ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap)) ⊢
      BmVecCapOwn block vecPtr .full cap bs := by
  dsimp only [BmVecCapOwn]
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine pure_sepConj_intro_left ⟨hvec24, hle, hcap63, hne, hbd⟩ ?_
  by_cases hc0 : cap = 0
  · subst hc0; simp only [↓reduceIte]; exact Entails.rfl
  · simp only [hc0, ↓reduceIte]; exact Entails.rfl

theorem empty_vec_cap_pack_from_cleared (block : BitVec 64 → Nat → SepProp)
    (vecPtr oldPtr : BitVec 64) (oldCap : Nat)
    (hvec24 : vecPtr.toNat + 24 ≤ 2 ^ 64) (hold63 : oldCap < 2 ^ 63)
    (holdNe : oldPtr ≠ 0#64) (holdBd : oldPtr.toNat + oldCap ≤ 2 ^ 64) :
    (ptsToU64 vecPtr .full (BitVec.ofNat 64 oldCap) ∗
      ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
      ptsTo (vecPtr + 16#64) .full (leBytes64 0#64) ∗
      (if oldCap = 0 then emp else ptsToUninit oldPtr oldCap ∗ block oldPtr oldCap)) ⊢
      BmVecCapOwn block vecPtr .full oldCap [] := by
  refine Entails.trans ?_
    (pack_bmVecCapOwn block vecPtr oldPtr oldCap [] hvec24 (Nat.zero_le _) hold63 holdNe holdBd)
  dsimp only [ptsToU64, List.length]
  by_cases hc0 : oldCap = 0
  · subst hc0; simp only [↓reduceIte]; sep_perm
  · simp only [hc0, ↓reduceIte, Carbon.ptsTo_nil, Carbon.emp_sepConj, Nat.sub_zero,
      show oldPtr + BitVec.ofNat 64 0 = oldPtr by simp]; sep_perm

theorem pack_copied_vec_cap (block : BitVec 64 → Nat → SepProp)
    (vecPtr dstPtr len : BitVec 64) (dstCap : Nat) (rest : List (BitVec 8))
    (hpos : 1 ≤ dstCap) (hvec24 : vecPtr.toNat + 24 ≤ 2 ^ 64)
    (hlen_le : len.toNat ≤ rest.length) (hdst_ge : len.toNat ≤ dstCap)
    (hdst63 : dstCap < 2 ^ 63) (hdstNe : dstPtr ≠ 0#64) (hdstBd : dstPtr.toNat + dstCap ≤ 2 ^ 64) :
    (ptsTo vecPtr .full (leBytes64 (BitVec.ofNat 64 dstCap)) ∗
      ptsTo (vecPtr + 8#64) .full (leBytes64 dstPtr) ∗
      ptsTo (vecPtr + 16#64) .full (leBytes64 len) ∗
      ptsTo dstPtr .full (rest.take len.toNat) ∗
      ptsToUninit (dstPtr + BitVec.ofNat 64 (0 + len.toNat)) (dstCap - (0 + len.toNat)) ∗
      block dstPtr dstCap) ⊢
      BmVecCapOwn block vecPtr .full dstCap (rest.take len.toNat) := by
  have hc0 : dstCap ≠ 0 := by omega
  have htk : (rest.take len.toNat).length = len.toNat := List.length_take_of_le hlen_le
  rw [show 0 + len.toNat = (rest.take len.toNat).length by omega,
      show leBytes64 len = leBytes64 (BitVec.ofNat 64 (rest.take len.toNat).length) by rw [htk]; simp]
  refine Entails.trans ?_
    (pack_bmVecCapOwn block vecPtr dstPtr dstCap (rest.take len.toNat)
      hvec24 (by omega) hdst63 hdstNe hdstBd)
  dsimp only [ptsToU64]; simp only [hc0, ↓reduceIte]; sep_perm

theorem pack_copied_vec (block : BitVec 64 → Nat → SepProp)
    (vecPtr dstPtr len : BitVec 64) (dstCap : Nat) (rest : List (BitVec 8))
    (hpos : 1 ≤ dstCap) (hvec24 : vecPtr.toNat + 24 ≤ 2 ^ 64)
    (hlen_le : len.toNat ≤ rest.length) (hdst_ge : len.toNat ≤ dstCap)
    (hdst63 : dstCap < 2 ^ 63) (hdstNe : dstPtr ≠ 0#64) (hdstBd : dstPtr.toNat + dstCap ≤ 2 ^ 64) :
    (ptsTo vecPtr .full (leBytes64 (BitVec.ofNat 64 dstCap)) ∗
      ptsTo (vecPtr + 8#64) .full (leBytes64 dstPtr) ∗
      ptsTo (vecPtr + 16#64) .full (leBytes64 len) ∗
      ptsTo dstPtr .full (rest.take len.toNat) ∗
      ptsToUninit (dstPtr + BitVec.ofNat 64 (0 + len.toNat)) (dstCap - (0 + len.toNat)) ∗
      block dstPtr dstCap) ⊢
    RustVecU8Own block vecPtr .full (rest.take len.toNat) :=
  Entails.trans (pack_copied_vec_cap block vecPtr dstPtr len dstCap rest
    hpos hvec24 hlen_le hdst_ge hdst63 hdstNe hdstBd) bmVecCapOwn_to_own

@[expose] def BytesMergeOkPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (vecPtr bufPtrPtr slicePtr dataPtr len : BitVec 64)
    (dq : Dfrac) (bs rest : List (BitVec 8))
    (physMin slotsMin : Nat) (rb : MachineRegs) : BitVec 64 → SepProp := fun pc' =>
  ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb',
    ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
    StackBelow rb.sp (224 + prostBytesMergeSubStack m) ∗
    (∃ₛ pa sa : Nat,
      ⌜rb'.x0 = 0#64 ∧ physMin ≤ pa ∧ slotsMin ≤ sa⌝ ∗
      RustVecU8Own m.Block vecPtr .full (rest.take len.toNat) ∗
      ProstBufCursorOwn bufPtrPtr slicePtr
        (dataPtr + BitVec.ofNat 64 (bs.length - (rest.drop len.toNat).length))
        (rest.drop len.toNat) ∗
      ptsTo dataPtr dq bs ∗
      m.Heap pa sa)

theorem bytesMergeOkPost_eq {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (vecPtr bufPtrPtr slicePtr dataPtr len : BitVec 64)
    (dq : Dfrac) (bs rest : List (BitVec 8))
    (physMin slotsMin : Nat) (rb : MachineRegs) :
    BytesMergeOkPost m vecPtr bufPtrPtr slicePtr dataPtr len dq bs rest physMin slotsMin rb =
      fun pc' =>
        ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb',
          ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
          StackBelow rb.sp (224 + prostBytesMergeSubStack m) ∗
          (∃ₛ pa sa : Nat,
            ⌜rb'.x0 = 0#64 ∧ physMin ≤ pa ∧ slotsMin ≤ sa⌝ ∗
            RustVecU8Own m.Block vecPtr .full (rest.take len.toNat) ∗
            ProstBufCursorOwn bufPtrPtr slicePtr
              (dataPtr + BitVec.ofNat 64 (bs.length - (rest.drop len.toNat).length))
              (rest.drop len.toNat) ∗
            ptsTo dataPtr dq bs ∗
            m.Heap pa sa) := rfl

/-- Unified capacity-tracked success postcondition for `prost::encoding::bytes::merge`. -/
@[expose] def BmGenOkPost (block : BitVec 64 → Nat → SepProp) (subStack : Nat)
    (vecPtr bufPtrPtr slicePtr dataPtr len : BitVec 64)
    (dq : Dfrac) (bs rest : List (BitVec 8))
    (outCap : Nat) (heapOut : SepProp) (rb : MachineRegs) : BitVec 64 → SepProp := fun pc' =>
  ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb',
    ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
    StackBelow rb.sp (224 + subStack) ∗
    (⌜rb'.x0 = 0#64⌝ ∗
      BmVecCapOwn block vecPtr .full outCap (rest.take len.toNat) ∗
      ProstBufCursorOwn bufPtrPtr slicePtr
        (dataPtr + BitVec.ofNat 64 (bs.length - (rest.drop len.toNat).length))
        (rest.drop len.toNat) ∗
      ptsTo dataPtr dq bs ∗
      heapOut)

/-- Generic `PROMOTABLE_EVEN_VTABLE.drop` step spec (`rfl`-aligned with both
`DefsSpecsWire.promotableEvenDropInlineCallSpec` and `PoolAlloc4d.evenDropStepSpec`). -/
@[expose] def bmEvenDropStepSpec (heapIn heapOut : SepProp) (block : BitVec 64 → Nat → SepProp)
    (stackNeed : Nat) (dataVal slicePtr : BitVec 64) (off len : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let rawPtr := dataVal &&& 0xfffffffffffffffe#64
    ⌜rb.x0 = dataVal ∧ rb.x1 = slicePtr ∧ rb.x2 = BitVec.ofNat 64 len ∧
      dataVal.getLsbD 0 = true ∧ slicePtr = rawPtr + BitVec.ofNat 64 off ∧
      rawPtr ≠ 0#64 ∧ 1 ≤ off + len ∧ off + len < 2 ^ 63 ∧
      rawPtr.toNat + (off + len) ≤ 2 ^ 64⌝ ∗
    ptsToUninit rawPtr (off + len) ∗ block rawPtr (off + len) ∗ heapIn
  post := fun _ _ => heapOut

@[simp] theorem bmEvenDropStepSpec_frameX16 (hi ho b sn d s o l) :
    (bmEvenDropStepSpec hi ho b sn d s o l).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem bmEvenDropStepSpec_frameX30 (hi ho b sn d s o l) :
    (bmEvenDropStepSpec hi ho b sn d s o l).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Generic `RawVecInner::do_reserve_and_handle` step spec (`elemSize = 1, align = 1, curLen = 0`). -/
@[expose] def bmReserveStepSpec (block : BitVec 64 → Nat → SepProp) (stackNeed : Nat)
    (selfPtr oldPtr : BitVec 64) (oldCap reqCap : Nat) (heapIn heapOut : SepProp) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ rb.x1 = 0#64 ∧ rb.x2 = BitVec.ofNat 64 reqCap ∧
      rb.x3 = 1#64 ∧ rb.x4 = 1#64⌝ ∗
    ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗
    ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    (if oldCap = 0 then emp else ptsToUninit oldPtr oldCap ∗ block oldPtr oldCap) ∗
    heapIn
  post := fun _ _ =>
    let newCap := rawVecGrowCapGen 1 oldCap reqCap
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsToUninit newPtr newCap ∗ block newPtr newCap ∗
      heapOut

@[simp] theorem bmReserveStepSpec_frameX16 (b sn sp op oc rc hi ho) :
    (bmReserveStepSpec b sn sp op oc rc hi ho).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem bmReserveStepSpec_frameX30 (b sn sp op oc rc hi ho) :
    (bmReserveStepSpec b sn sp op oc rc hi ho).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Per-call append backend for positive-length `bytes::merge` (`+0x278..+0x304`), covering both
the in-place `fits` branch (`len ≤ oldCap`) and the `grow` branch (`oldCap < len`). -/
inductive BytesMergeAppendOps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) (block : BitVec 64 → Nat → SepProp) (subStack : Nat)
    (fnDropEven vecPtr allocPtr len : BitVec 64)
    (oldCap : Nat) (heapMid1 heapOut : SepProp) : Type where
  | fits
      (hle : len.toNat ≤ oldCap)
      (hdrop : AbiCallOk onExit fnDropEven ctx
        (bmEvenDropStepSpec heapMid1 heapOut block subStack
          (allocPtr ||| 1#64) (allocPtr + len) len.toNat 0))
  | grow
      (hlt : oldCap < len.toNat)
      (hnew63 : rawVecGrowCapGen 1 oldCap len.toNat < 2 ^ 63)
      (heapMid2 : SepProp)
      (hres : ∀ oldPtr, vecPtr.toNat + 16 ≤ 2 ^ 64 → oldCap < 2 ^ 63 →
        oldPtr ≠ 0#64 → oldPtr.toNat + oldCap ≤ 2 ^ 64 →
        AbiCallOk onExit (pl.atomAddr protoDoReserveAtom.id) ctx
          (bmReserveStepSpec block subStack vecPtr oldPtr oldCap len.toNat heapMid1 heapMid2))
      (hdrop : AbiCallOk onExit fnDropEven ctx
        (bmEvenDropStepSpec heapMid2 heapOut block subStack
          (allocPtr ||| 1#64) (allocPtr + len) len.toNat 0))

/-- Shared call environment for unified `prost::encoding::bytes::merge` (`P038`) stages. -/
structure BmCallEnv {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) [SepPersistent ctx] where
  block : BitVec 64 → Nat → SepProp
  subStack : Nat
  vecPtr : BitVec 64
  bufPtrPtr : BitVec 64
  slicePtr : BitVec 64
  dataPtr : BitVec 64
  dq : Dfrac
  oldBs : List (BitVec 8)
  bs : List (BitVec 8)
  oldCap : Nat
  rb : MachineRegs
  hsp : rb.sp.toNat % 16 = 0
  hsp224 : 224 + subStack ≤ rb.sp.toNat
  hpl : ProtocolPlacementCore pl
  hcode : ctx ⊢ CodeAtomLoaded prostBytesMergeVecAtom pl

theorem BmCallEnv.hsp0_224 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : BmCallEnv (onExit := onExit) (pl := pl) ctx) :
    (E.rb.sp - 224#64).toNat + 224 ≤ 2 ^ 64 := sp_sub224_bound E.hsp224

theorem BmCallEnv.hsp88_bd {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : BmCallEnv (onExit := onExit) (pl := pl) ctx) :
    (E.rb.sp - 224#64 + 88#64).toNat + 24 ≤ 2 ^ 64 := by
  have := E.hsp0_224
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 88 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : (E.rb.sp - 224#64).toNat + 88 < 2 ^ 64)]; omega

theorem BmCallEnv.hsp112_bd {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : BmCallEnv (onExit := onExit) (pl := pl) ctx) :
    (E.rb.sp - 224#64 + 112#64).toNat + 32 ≤ 2 ^ 64 := by
  have := E.hsp0_224
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 112 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : (E.rb.sp - 224#64).toNat + 112 < 2 ^ 64)]; omega

abbrev BmCallEnv.okPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : BmCallEnv (onExit := onExit) (pl := pl) ctx)
    (len : BitVec 64) (rest : List (BitVec 8)) (outCap : Nat) (heapOut : SepProp) :
    BitVec 64 → SepProp :=
  BmGenOkPost E.block E.subStack E.vecPtr E.bufPtrPtr E.slicePtr E.dataPtr len E.dq E.bs rest
    outCap heapOut E.rb

private theorem bm_reaches_forget_u64_scratch {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx rest F : SepProp} {r : MachineRegs} {post : BitVec 64 → SepProp}
    (sp0 a0 a1 a2 vt a3 a4 : BitVec 64) (hbd : sp0.toNat + 160 ≤ 2 ^ 64)
    (hextract : rest ⊢
      ptsToUninit sp0 56 ∗ ptsToUninit (sp0 + 56#64) 16 ∗ ptsToUninit (sp0 + 72#64) 16 ∗
      ptsToU64 (sp0 + 88#64) .full a0 ∗ ptsToU64 (sp0 + 96#64) .full a1 ∗
      ptsToU64 (sp0 + 104#64) .full a2 ∗
      ptsTo (sp0 + 112#64) .full (leBytes64 vt ++ leBytes64 a1) ∗
      ptsToU64 (sp0 + 128#64) .full a3 ∗ ptsToU64 (sp0 + 136#64) .full a4 ∗
      ptsTo (sp0 + 144#64) .full (leBytes64 0#64) ∗ ptsToUninit (sp0 + 152#64) 8 ∗ F)
    (hk : Reaches onExit pc (ctx ∗ regsOwn r ∗ (ptsToUninit sp0 160 ∗ F)) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post := by
  refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ hextract)) ?_
  have h88_8 := (sp_off_eq sp0).2.2.2.2.2.2.1
  have h128_8 : (sp0 + 128#64) + 8#64 = sp0 + 136#64 := by rw [BitVec.add_assoc]; rfl
  refine reaches_pair_u64 (sp0 + 88#64) a0 a1 h88_8 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_pair_u64 (sp0 + 128#64) a3 a4 h128_8 (by sep_frame; exact Entails.rfl) ?_
  refine bm_reaches_forget_scratch sp0
    (leBytes64 a0 ++ leBytes64 a1) (leBytes64 a2)
    (leBytes64 vt ++ leBytes64 a1) (leBytes64 a3 ++ leBytes64 a4) (leBytes64 0#64)
    hbd (by simp [leBytes64]) (by simp [leBytes64])
    (by simp [leBytes64]) (by simp [leBytes64]) (by simp [leBytes64])
    (by dsimp [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by sep_perm) hk

/-! ## 2. Unified Zero-Length Merge Path (`+0x164..+0x304`) -/

section GenStages

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  (E : BmCallEnv (onExit := onExit) (pl := pl) ctx)

private theorem bytes_merge_gen_epilogue_zero_at_278 {r1 : MachineRegs}
    (hsub48 : 48 ≤ E.subStack) (vtEmpty fnDropEmpty : BitVec 64)
    (hvt_empty : ctx ⊢ ptsToU64 (vtEmpty + 32#64) .discarded fnDropEmpty)
    (hdrop_empty : ∀ dataVal slicePtr len,
      AbiCallOk onExit fnDropEmpty ctx (emptyBytesDropCallSpec 48 dataVal slicePtr len))
    (restPtr : BitVec 64) (rest : List (BitVec 8)) (heapOut : SepProp)
    (hrest_eq : restPtr = E.dataPtr + BitVec.ofNat 64 (E.bs.length - rest.length))
    (hs : BytesMergeSavedRegs E.rb r1) (hx19 : r1.x19 = E.vecPtr) (hx23 : r1.x23 = 0#64) :
    Reaches onExit (pl.atomAddr prostBytesMergeVecAtom.id + 0x278#64)
      (ctx ∗ regsOwn r1 ∗ BytesMergeSavedArea E.rb E.subStack ∗
        ptsToUninit (E.rb.sp - 224#64) 56 ∗ ptsToUninit (E.rb.sp - 224#64 + 56#64) 16 ∗
        ptsToUninit (E.rb.sp - 224#64 + 72#64) 16 ∗
        VecU8HeaderOwn (E.rb.sp - 224#64 + 88#64) .full 0#64 1#64 0#64 ∗
        ptsTo (E.rb.sp - 224#64 + 112#64) .full (leBytes64 vtEmpty ++ leBytes64 1#64) ∗
        ptsToU64 (E.rb.sp - 224#64 + 128#64) .full 0#64 ∗
        ptsToU64 (E.rb.sp - 224#64 + 136#64) .full 0#64 ∗
        ptsToUninit (E.rb.sp - 224#64 + 144#64) 8 ∗ ptsToUninit (E.rb.sp - 224#64 + 152#64) 8 ∗
        BmVecCapOwn E.block E.vecPtr .full E.oldCap E.oldBs ∗
        ProstBufCursorOwn E.bufPtrPtr E.slicePtr restPtr rest ∗
        ptsTo E.dataPtr E.dq E.bs ∗ heapOut)
      (E.okPost 0#64 rest E.oldCap heapOut) := by
  have hcode := E.hcode; have hsp := E.hsp; have hsp0_224 := E.hsp0_224
  rcases sp_off_eq (E.rb.sp - 224#64) with ⟨_, _, _, _, _, _, h88_8, h88_16, _, _, _⟩
  dsimp only [BytesMergeSavedArea, VecU8HeaderOwn]; rw [h88_8, h88_16]
  have hsp_r := hs.1; have hx29_r := hs.2.1
  conv => arg 3; arg 2; arg 1; rw [show r1 = { r1 with
      x19 := E.vecPtr, x23 := 0#64, x29 := (E.rb.sp - 224#64) + 160#64, sp := E.rb.sp - 224#64 } by
    cases r1; dsimp at hx19 hx23 hsp_r hx29_r; subst hx19 hx23 hsp_r hx29_r; rfl]
  sym_open_inv [BmVecCapOwn] as ⟨oldPtr, hvec24, hold_le, hold63, holdNe, holdBd⟩
  sym_steps; sym_branch hbhi1
  · exfalso; simp [BitVec.not_lt_zero] at hbhi1
  · sym_steps
    refine reaches_with_vtable_slot hvt_empty ?_
    sym_steps
    apply reaches_drop_vtable_slot
    sym_call (hdrop_empty 0#64 (1#64 + 0#64) 0#64)
    have hcs_drop : CalleeSavedPreserved _ _ := ‹_›
    have hs_drop := bmSavedRegs_after_call hs hcs_drop
    sym_steps
    refine bm_reaches_forget_u64_scratch (E.rb.sp - 224#64) 0#64 1#64 0#64 vtEmpty 0#64 0#64 (by omega)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_clear_old_vec E.block oldPtr E.oldCap E.oldBs hold_le holdBd
      (by sep_frame; exact Entails.rfl) ?_
    change Reaches onExit _ _ (fun pc' => ⌜pc' = E.rb.x30⌝ ∗ ∃ₛ rb',
      ⌜CalleeSavedPreserved E.rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow E.rb.sp (224 + E.subStack) ∗ _)
    sym_stack_free; sym_bind_regs rEnd
    refine Carbon.Reaches.ret (Q := fun rb' =>
      StackBelow E.rb.sp (224 + E.subStack) ∗
      (⌜rb'.x0 = 0#64⌝ ∗ BmVecCapOwn E.block E.vecPtr .full E.oldCap (rest.take (0#64 : BitVec 64).toNat) ∗
        ProstBufCursorOwn E.bufPtrPtr E.slicePtr
          (E.dataPtr + BitVec.ofNat 64 (E.bs.length - (rest.drop (0#64 : BitVec 64).toNat).length))
          (rest.drop (0#64 : BitVec 64).toNat) ∗
        ptsTo E.dataPtr E.dq E.bs ∗ heapOut)) rfl (csp_of_epilogue (rEnd := rEnd) hs_drop) ?_
    refine Entails.trans ?_ (Carbon.bupd_intro _)
    have hz_tk : rest.take (0#64 : BitVec 64).toNat = [] := rfl
    have hz_dr : rest.drop (0#64 : BitVec 64).toNat = rest := rfl
    rw [hz_tk, hz_dr, ← hrest_eq]
    sep_rw [empty_vec_cap_pack_from_cleared E.block E.vecPtr oldPtr E.oldCap hvec24 hold63 holdNe holdBd]
    refine Entails.trans ?_
      (sepConj_mono_right _ (sepConj_mono_right _ (pure_sepConj_intro_left (rfl : rEnd.x0 = 0#64) Entails.rfl)))
    rw [Nat.add_comm E.subStack 224]; sep_frame

theorem bytes_merge_gen_ok_zero_at_164 {rCur : MachineRegs}
    (hsub48 : 48 ≤ E.subStack) (vtEmpty fnDropEmpty : BitVec 64)
    (hvt_empty : ctx ⊢ ptsToU64 (vtEmpty + 32#64) .discarded fnDropEmpty)
    (hfrom_empty : ∀ vecPtr bufPtr sretPtr dq,
      AbiCallOk onExit (pl.symAddr bytesFromVecSym) ctx
        (bytesFromVecEmptyCallSpec vtEmpty 48 vecPtr bufPtr sretPtr dq))
    (hdrop_empty : ∀ dataVal slicePtr len,
      AbiCallOk onExit fnDropEmpty ctx (emptyBytesDropCallSpec 48 dataVal slicePtr len))
    (restPtr : BitVec 64) (rest : List (BitVec 8))
    (heapIn heapOut : SepProp) (hheap : heapIn ⊢ heapOut)
    (hrest_eq : restPtr = E.dataPtr + BitVec.ofNat 64 (E.bs.length - rest.length))
    (hs : BytesMergeSavedRegs E.rb rCur)
    (hx0 : rCur.x0 = 0#64) (hx8 : rCur.x8 = BitVec.ofNat 64 rest.length)
    (hx19 : rCur.x19 = E.vecPtr) (hx24 : rCur.x24 = E.slicePtr) :
    Reaches onExit (pl.atomAddr prostBytesMergeVecAtom.id + 0x164#64)
      (ctx ∗ regsOwn rCur ∗ BytesMergeSavedArea E.rb E.subStack ∗
        ptsToUninit (E.rb.sp - 224#64) 160 ∗
        BmVecCapOwn E.block E.vecPtr .full E.oldCap E.oldBs ∗
        ProstBufCursorOwn E.bufPtrPtr E.slicePtr restPtr rest ∗
        ptsTo E.dataPtr E.dq E.bs ∗ heapIn)
      (E.okPost 0#64 rest E.oldCap heapOut) := by
  have hcode := E.hcode; have hsp := E.hsp; have hsp0_224 := E.hsp0_224
  have hv274 := E.hpl.no_veneers prostBytesMergeVecAtom.id 0x274
  have hsp88_bd := E.hsp88_bd; have hsp112_bd := E.hsp112_bd
  rcases sp_off_eq (E.rb.sp - 224#64) with ⟨hoff72, _, hoff48, _, _, _, _, _, h112_8, h112_16, h112_24⟩
  dsimp only [BytesMergeSavedArea]
  have hsp_r := hs.1; have hx29_r := hs.2.1
  conv => arg 3; arg 2; arg 1; rw [show rCur = { rCur with
      x0 := 0#64, x8 := BitVec.ofNat 64 rest.length, x19 := E.vecPtr, x24 := E.slicePtr,
      x29 := (E.rb.sp - 224#64) + 160#64, sp := E.rb.sp - 224#64 } by
    cases rCur; dsimp at hx0 hx8 hx19 hx24 hsp_r hx29_r
    subst hx0 hx8 hx19 hx24 hsp_r hx29_r; rfl]
  rw [bm_scratch_split (E.rb.sp - 224#64) (by omega)]
  sym_steps; sym_branch hcbz
  · sym_steps
    refine reaches_prep_vec88 (E.rb.sp - 224#64) (a' := 0#64) (b' := 1#64) (c' := 0#64)
      (by sep_frame; exact Entails.rfl) (by decide) (by decide) (by decide) ?_
    have hx0_from := hoff72; have hx8_from := hoff48
    sym_call (hfrom_empty (E.rb.sp - 224#64 + 88#64) 1#64 (E.rb.sp - 224#64 + 112#64) .full)
    have hcs_from : CalleeSavedPreserved _ _ := ‹_›
    have hs_from := bmSavedRegs_after_call hs hcs_from
    dsimp only [BytesValOwn]; rw [h112_16, h112_24]
    refine reaches_pair_u64 (E.rb.sp - 224#64 + 112#64) vtEmpty 1#64 h112_8 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_pair_u64 (E.rb.sp - 224#64 + 56#64) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_pair_u64 (E.rb.sp - 224#64 + 72#64) (by sep_frame; exact Entails.rfl) ?_
    apply reaches_perm_from_2nd
    · exact bytes_merge_gen_epilogue_zero_at_278 E hsub48 vtEmpty fnDropEmpty hvt_empty hdrop_empty
        restPtr rest heapOut hrest_eq hs_from rfl (by dsimp only []; decide)
    · dsimp only [BytesMergeSavedArea]; sep_rw [hheap]; sep_perm
  · exfalso; simp only [decide_eq_true_eq] at hcbz; rw [csel_zero_min_eq_zero] at hcbz; cases hcbz

end GenStages

theorem bytes_merge_ok_zero_at_164 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {rCur : MachineRegs}
    (m : MallocngIface onExit pl) (vtEmpty fnDropEmpty : BitVec 64)
    (hvt_empty : ctx ⊢ ptsToU64 (vtEmpty + 32#64) .discarded fnDropEmpty)
    (hfrom_empty : ∀ vecPtr bufPtr sretPtr dq,
      AbiCallOk onExit (pl.symAddr bytesFromVecSym) ctx
        (bytesFromVecEmptyCallSpec vtEmpty 48 vecPtr bufPtr sretPtr dq))
    (hdrop_empty : ∀ dataVal slicePtr len,
      AbiCallOk onExit fnDropEmpty ctx (emptyBytesDropCallSpec 48 dataVal slicePtr len))
    (vecPtr bufPtrPtr slicePtr dataPtr restPtr : BitVec 64)
    (dq : Dfrac) (oldBs bs rest : List (BitVec 8))
    (physAvail slotsAvail physMin slotsMin : Nat)
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0)
    (hsp224 : 224 + prostBytesMergeSubStack m ≤ rb.sp.toNat)
    (hrest_eq : restPtr = dataPtr + BitVec.ofNat 64 (bs.length - rest.length))
    (hpa_rem : physMin ≤ physAvail) (hsa_rem : slotsMin ≤ slotsAvail)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded prostBytesMergeVecAtom pl)
    (hs : BytesMergeSavedRegs rb rCur)
    (hx0 : rCur.x0 = 0#64) (hx8 : rCur.x8 = BitVec.ofNat 64 rest.length)
    (hx19 : rCur.x19 = vecPtr) (hx24 : rCur.x24 = slicePtr) :
    Reaches onExit (pl.atomAddr prostBytesMergeVecAtom.id + 0x164#64)
      (ctx ∗ regsOwn rCur ∗ BytesMergeSavedArea rb (prostBytesMergeSubStack m) ∗
        ptsToUninit (rb.sp - 224#64) 160 ∗
        RustVecU8Own m.Block vecPtr .full oldBs ∗
        ProstBufCursorOwn bufPtrPtr slicePtr restPtr rest ∗
        ptsTo dataPtr dq bs ∗ m.Heap physAvail slotsAvail)
      (fun pc' =>
        ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb',
          ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
          StackBelow rb.sp (224 + prostBytesMergeSubStack m) ∗
          (∃ₛ pa sa : Nat,
            ⌜rb'.x0 = 0#64 ∧ physMin ≤ pa ∧ slotsMin ≤ sa⌝ ∗
            RustVecU8Own m.Block vecPtr .full [] ∗
            ProstBufCursorOwn bufPtrPtr slicePtr
              (dataPtr + BitVec.ofNat 64 (bs.length - rest.length)) rest ∗
            ptsTo dataPtr dq bs ∗ m.Heap pa sa)) := by
  have hpull :
      (ctx ∗ regsOwn rCur ∗ BytesMergeSavedArea rb (prostBytesMergeSubStack m) ∗
        ptsToUninit (rb.sp - 224#64) 160 ∗ RustVecU8Own m.Block vecPtr .full oldBs ∗
        ProstBufCursorOwn bufPtrPtr slicePtr restPtr rest ∗
        ptsTo dataPtr dq bs ∗ m.Heap physAvail slotsAvail) ⊢
      ∃ₛ oldCap, ctx ∗ regsOwn rCur ∗ BytesMergeSavedArea rb (prostBytesMergeSubStack m) ∗
        ptsToUninit (rb.sp - 224#64) 160 ∗ BmVecCapOwn m.Block vecPtr .full oldCap oldBs ∗
        ProstBufCursorOwn bufPtrPtr slicePtr restPtr rest ∗
        ptsTo dataPtr dq bs ∗ m.Heap physAvail slotsAvail := by
    change _ ⊢ _
    rw [show RustVecU8Own m.Block vecPtr .full oldBs =
      ∃ₛ oldCap, BmVecCapOwn m.Block vecPtr .full oldCap oldBs from rfl]
    refine Entails.trans (show _ ⊢ (∃ₛ oldCap, BmVecCapOwn m.Block vecPtr .full oldCap oldBs) ∗
        (ctx ∗ regsOwn rCur ∗ BytesMergeSavedArea rb (prostBytesMergeSubStack m) ∗
          ptsToUninit (rb.sp - 224#64) 160 ∗ ProstBufCursorOwn bufPtrPtr slicePtr restPtr rest ∗
          ptsTo dataPtr dq bs ∗ m.Heap physAvail slotsAvail) by sep_perm) ?_
    rw [Carbon.sepExists_sepConj_left]
    exact Carbon.sepExists_mono fun _ => by sep_perm
  refine Reaches.mono_pre hpull (Reaches.exists_left fun oldCap => ?_)
  let E : BmCallEnv (onExit := onExit) (pl := pl) ctx :=
    ⟨m.Block, prostBytesMergeSubStack m, vecPtr, bufPtrPtr, slicePtr, dataPtr, dq, oldBs, bs,
      oldCap, rb, hsp, hsp224, hpl, hcode⟩
  refine Reaches.mono_post ?_ (bytes_merge_gen_ok_zero_at_164 E
    (prostBytesMergeSubStack_bounds m).1 vtEmpty fnDropEmpty hvt_empty hfrom_empty hdrop_empty
    restPtr rest (m.Heap physAvail slotsAvail) (m.Heap physAvail slotsAvail) Entails.rfl
    hrest_eq hs hx0 hx8 hx19 hx24)
  intro pc'; dsimp only [BmCallEnv.okPost, BmGenOkPost, E]
  refine sepConj_mono_right _ (Carbon.sepExists_mono fun rb' =>
    sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
  apply pure_sepConj_elim_left; intro hx0'
  change (BmVecCapOwn m.Block vecPtr .full oldCap [] ∗
    ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - rest.length)) rest ∗
    ptsTo dataPtr dq bs ∗ m.Heap physAvail slotsAvail) ⊢ _
  refine Entails.trans ?_ (sepExists_intro _ physAvail)
  refine Entails.trans ?_ (sepExists_intro _ slotsAvail)
  exact pure_sepConj_intro_left ⟨hx0', hpa_rem, hsa_rem⟩ (sepConj_mono_left _ bmVecCapOwn_to_own)

/-! ## 3. Unified Positive-Length Copy-Out (`+0x2b4`) & Append (`+0x278`) -/

section PosStages

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  (E : BmCallEnv (onExit := onExit) (pl := pl) ctx)

private theorem bytes_merge_gen_copy_out_at_2b4 {r3 : MachineRegs}
    (vtEven fnDropEven : BitVec 64)
    (hvt_even : ctx ⊢ ptsToU64 (vtEven + 32#64) .discarded fnDropEven)
    (allocPtr dstPtr len : BitVec 64) (rest : List (BitVec 8))
    (dstCap : Nat) (heapMid heapOut : SepProp)
    (hdrop : AbiCallOk onExit fnDropEven ctx
      (bmEvenDropStepSpec heapMid heapOut E.block E.subStack
        (allocPtr ||| 1#64) (allocPtr + len) len.toNat 0))
    (hlen_ne : len ≠ 0#64) (hlen_le : len.toNat ≤ rest.length) (hr62 : rest.length < 2 ^ 62)
    (hvec24 : E.vecPtr.toNat + 24 ≤ 2 ^ 64) (hdst_ge : len.toNat ≤ dstCap) (hdst63 : dstCap < 2 ^ 63)
    (hdstNe : dstPtr ≠ 0#64) (hdstBd : dstPtr.toNat + dstCap ≤ 2 ^ 64)
    (hallocNe : allocPtr ≠ 0#64) (hallocEven : allocPtr.getLsbD 0 = false)
    (hallocBd : allocPtr.toNat + len.toNat ≤ 2 ^ 64) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hs : BytesMergeSavedRegs E.rb r3) (hx19 : r3.x19 = E.vecPtr) (hx20 : r3.x20 = len)
    (hx21 : r3.x21 = allocPtr) (hx22 : r3.x22 = allocPtr ||| 1#64)
    (hx23 : r3.x23 = 0#64) (hx24 : r3.x24 = vtEven) :
    Reaches onExit (pl.atomAddr prostBytesMergeVecAtom.id + 0x2b4#64)
      (ctx ∗ regsOwn r3 ∗ BytesMergeSavedArea E.rb E.subStack ∗
        ptsToUninit (E.rb.sp - 224#64) 56 ∗
        ptsToUninit (E.rb.sp - 224#64 + 56#64) 16 ∗ ptsToUninit (E.rb.sp - 224#64 + 72#64) 16 ∗
        ptsToU64 (E.rb.sp - 224#64 + 88#64) .full len ∗
        ptsToU64 (E.rb.sp - 224#64 + 96#64) .full allocPtr ∗
        ptsToU64 (E.rb.sp - 224#64 + 104#64) .full len ∗
        ptsTo (E.rb.sp - 224#64 + 112#64) .full (leBytes64 vtEven ++ leBytes64 allocPtr) ∗
        ptsToU64 (E.rb.sp - 224#64 + 128#64) .full len ∗
        ptsToU64 (E.rb.sp - 224#64 + 136#64) .full (allocPtr ||| 1#64) ∗
        ptsTo (E.rb.sp - 224#64 + 144#64) .full (leBytes64 0#64) ∗
        ptsToUninit (E.rb.sp - 224#64 + 152#64) 8 ∗
        ptsToU64 E.vecPtr .full (BitVec.ofNat 64 dstCap) ∗
        ptsToU64 (E.vecPtr + 8#64) .full dstPtr ∗ ptsToU64 (E.vecPtr + 16#64) .full 0#64 ∗
        ptsToUninit dstPtr dstCap ∗ E.block dstPtr dstCap ∗
        ptsTo allocPtr .full (rest.take len.toNat) ∗ E.block allocPtr len.toNat ∗
        ProstBufCursorOwn E.bufPtrPtr E.slicePtr
          (E.dataPtr + BitVec.ofNat 64 (E.bs.length - (rest.drop len.toNat).length))
          (rest.drop len.toNat) ∗
        ptsTo E.dataPtr E.dq E.bs ∗ heapMid)
      (E.okPost len rest dstCap heapOut) := by
  have hcode := E.hcode; have hsp := E.hsp; have hsp0_224 := E.hsp0_224
  have hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl :=
    Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel)
  have hv2c8 := E.hpl.no_veneers prostBytesMergeVecAtom.id 0x2c8
  have hlen_pos : 1 ≤ len.toNat := by
    by_contra h0; apply hlen_ne; apply BitVec.eq_of_toNat_eq; change len.toNat = 0; omega
  have hlen63 : len.toNat < 2 ^ 63 := by omega
  have htk_len : (rest.take len.toNat).length = len.toNat := List.length_take_of_le hlen_le
  have hlen_bv : BitVec.ofNat 64 len.toNat = len := by simp
  dsimp only [BytesMergeSavedArea]
  have hsp_r := hs.1; have hx29_r := hs.2.1
  conv => arg 3; arg 2; arg 1; rw [show r3 = { r3 with
      x19 := E.vecPtr, x20 := len, x21 := allocPtr, x22 := allocPtr ||| 1#64,
      x23 := 0#64, x24 := vtEven, x29 := (E.rb.sp - 224#64) + 160#64, sp := E.rb.sp - 224#64 } by
    cases r3; dsimp at hx19 hx20 hx21 hx22 hx23 hx24 hsp_r hx29_r
    subst hx19 hx20 hx21 hx22 hx23 hx24 hsp_r hx29_r; rfl]
  sym_branch hcbz_len
  · exfalso; exact hlen_ne (eq_of_beq hcbz_len)
  · have hd0 : ptsToUninit dstPtr dstCap = ptsToUninit (dstPtr + 0#64) (dstCap - 0) := by
      rw [BitVec.add_zero, Nat.sub_zero]
    rw [hd0, uninit_split_at dstPtr 0 len.toNat dstCap (by omega) hdstBd, BitVec.add_zero]
    sym_steps
    have hpure_mout : (rest.take len.toNat).length = len.toNat ∧
        dstPtr.toNat + len.toNat ≤ 2 ^ 64 ∧ allocPtr.toNat + len.toNat ≤ 2 ^ 64 :=
      ⟨htk_len, by omega, hallocBd⟩
    sym_call (AbiCallOk.mono_ctx hmc_ctx (memcpy_uninit_sym_ok .full (rest.take len.toNat) E.hpl.runtime.sym_memcpy))
    have hcs_m : CalleeSavedPreserved _ _ := ‹_›
    have hs_m := bmSavedRegs_after_call hs hcs_m
    sym_open_inv as ⟨_⟩; sym_steps to 0x2d8
    refine reaches_forget_ptsTo_keep_front allocPtr (rest.take len.toNat) len.toNat htk_len
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_with_vtable_slot hvt_even ?_
    sym_steps; apply reaches_drop_vtable_slot
    have hor1 := even_ptr_or1_props hallocEven
    have h_u : ptsToUninit allocPtr len.toNat ⊢
        ptsToUninit ((allocPtr ||| 1#64) &&& 0xfffffffffffffffe#64) (len.toNat + 0) := by
      rw [hor1.2, Nat.add_zero]; exact Entails.rfl
    have h_b : E.block allocPtr len.toNat ⊢
        E.block ((allocPtr ||| 1#64) &&& 0xfffffffffffffffe#64) (len.toNat + 0) := by
      rw [hor1.2, Nat.add_zero]; exact Entails.rfl
    refine Reaches.mono_pre (by sep_rw [h_u]; sep_rw [h_b]; exact Entails.rfl) ?_
    have hd_slice : allocPtr + len =
        ((allocPtr ||| 1#64) &&& 0xfffffffffffffffe#64) + BitVec.ofNat 64 len.toNat := by
      rw [hor1.2, hlen_bv]
    have hd_lsb : (allocPtr ||| 1#64).getLsbD 0 = true := hor1.1
    have hd_ne : ((allocPtr ||| 1#64) &&& 0xfffffffffffffffe#64) ≠ 0#64 := by rwa [hor1.2]
    have hd_pos : 1 ≤ len.toNat + 0 := hlen_pos
    have hd_63 : len.toNat + 0 < 2 ^ 63 := hlen63
    have hd_bd : ((allocPtr ||| 1#64) &&& 0xfffffffffffffffe#64).toNat + (len.toNat + 0) ≤ 2 ^ 64 := by
      rw [hor1.2, Nat.add_zero]; exact hallocBd
    sym_call hdrop
    have hcs_drop : CalleeSavedPreserved _ _ := ‹_›
    have hs_drop := bmSavedRegs_after_call hs_m hcs_drop
    sym_steps
    refine bm_reaches_forget_u64_scratch (E.rb.sp - 224#64) len allocPtr len vtEven len (allocPtr ||| 1#64)
      (by omega) (by sep_frame; exact Entails.rfl) ?_
    change Reaches onExit _ _ (fun pc' => ⌜pc' = E.rb.x30⌝ ∗ ∃ₛ rb',
      ⌜CalleeSavedPreserved E.rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow E.rb.sp (224 + E.subStack) ∗ _)
    sym_stack_free; sym_bind_regs rEnd
    refine Carbon.Reaches.ret (Q := fun rb' =>
      StackBelow E.rb.sp (224 + E.subStack) ∗
      (⌜rb'.x0 = 0#64⌝ ∗ BmVecCapOwn E.block E.vecPtr .full dstCap (rest.take len.toNat) ∗
        ProstBufCursorOwn E.bufPtrPtr E.slicePtr
          (E.dataPtr + BitVec.ofNat 64 (E.bs.length - (rest.drop len.toNat).length))
          (rest.drop len.toNat) ∗
        ptsTo E.dataPtr E.dq E.bs ∗ heapOut)) rfl (csp_of_epilogue (rEnd := rEnd) hs_drop) ?_
    refine Entails.trans ?_ (Carbon.bupd_intro _)
    sep_rw [pack_copied_vec_cap E.block E.vecPtr dstPtr len dstCap rest
      (by omega) hvec24 hlen_le hdst_ge hdst63 hdstNe hdstBd]
    refine Entails.trans ?_
      (sepConj_mono_right _ (sepConj_mono_right _ (pure_sepConj_intro_left (rfl : rEnd.x0 = 0#64) Entails.rfl)))
    rw [Nat.add_comm E.subStack 224]; sep_frame

theorem bytes_merge_gen_append_at_278 {r2 : MachineRegs}
    (vtEven fnDropEven : BitVec 64)
    (hvt_even : ctx ⊢ ptsToU64 (vtEven + 32#64) .discarded fnDropEven)
    (allocPtr len : BitVec 64) (rest : List (BitVec 8))
    (heapMid1 heapOut : SepProp)
    (hops : BytesMergeAppendOps onExit pl ctx E.block E.subStack fnDropEven
      E.vecPtr allocPtr len E.oldCap heapMid1 heapOut)
    (hlen_ne : len ≠ 0#64) (hlen_le : len.toNat ≤ rest.length)
    (hr_le : rest.length ≤ E.bs.length) (hbs62 : E.bs.length < 2 ^ 62)
    (hallocNe : allocPtr ≠ 0#64) (hallocEven : allocPtr.getLsbD 0 = false)
    (hallocBd : allocPtr.toNat + len.toNat ≤ 2 ^ 64) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hs : BytesMergeSavedRegs E.rb r2) (hx19 : r2.x19 = E.vecPtr) (hx23 : r2.x23 = 0#64) :
    Reaches onExit (pl.atomAddr prostBytesMergeVecAtom.id + 0x278#64)
      (ctx ∗ regsOwn r2 ∗ BytesMergeSavedArea E.rb E.subStack ∗
        ptsToUninit (E.rb.sp - 224#64) 56 ∗
        ptsToUninit (E.rb.sp - 224#64 + 56#64) 16 ∗ ptsToUninit (E.rb.sp - 224#64 + 72#64) 16 ∗
        ptsToU64 (E.rb.sp - 224#64 + 88#64) .full len ∗
        ptsToU64 (E.rb.sp - 224#64 + 96#64) .full allocPtr ∗
        ptsToU64 (E.rb.sp - 224#64 + 104#64) .full len ∗
        ptsTo (E.rb.sp - 224#64 + 112#64) .full (leBytes64 vtEven ++ leBytes64 allocPtr) ∗
        ptsToU64 (E.rb.sp - 224#64 + 128#64) .full len ∗
        ptsToU64 (E.rb.sp - 224#64 + 136#64) .full (allocPtr ||| 1#64) ∗
        ptsToUninit (E.rb.sp - 224#64 + 144#64) 8 ∗ ptsToUninit (E.rb.sp - 224#64 + 152#64) 8 ∗
        BmVecCapOwn E.block E.vecPtr .full E.oldCap E.oldBs ∗
        ptsTo allocPtr .full (rest.take len.toNat) ∗ E.block allocPtr len.toNat ∗
        ProstBufCursorOwn E.bufPtrPtr E.slicePtr
          (E.dataPtr + BitVec.ofNat 64 (E.bs.length - (rest.drop len.toNat).length))
          (rest.drop len.toNat) ∗
        ptsTo E.dataPtr E.dq E.bs ∗ heapMid1)
      (E.okPost len rest
        (if E.oldCap < len.toNat then rawVecGrowCapGen 1 E.oldCap len.toNat else E.oldCap) heapOut) := by
  have hcode := E.hcode; have hsp := E.hsp; have hsp0_224 := E.hsp0_224
  have hv334 := E.hpl.no_veneers prostBytesMergeVecAtom.id 0x334
  have hlen_pos : 1 ≤ len.toNat := by
    by_contra h0; apply hlen_ne; apply BitVec.eq_of_toNat_eq; change len.toNat = 0; omega
  have hlen_bv : BitVec.ofNat 64 len.toNat = len := by simp
  dsimp only [BytesMergeSavedArea]
  have hsp_r := hs.1; have hx29_r := hs.2.1
  conv => arg 3; arg 2; arg 1; rw [show r2 = { r2 with
      x19 := E.vecPtr, x23 := 0#64, x29 := (E.rb.sp - 224#64) + 160#64, sp := E.rb.sp - 224#64 } by
    cases r2; dsimp at hx19 hx23 hsp_r hx29_r; subst hx19 hx23 hsp_r hx29_r; rfl]
  sym_open_inv [BmVecCapOwn] as ⟨oldPtr, hvec24, hold_le, hold63, holdNe, holdBd⟩
  sym_steps; sym_branch hblo_dead
  · exfalso; simp [BitVec.not_lt_zero] at hblo_dead
  · sym_steps
    refine reaches_clear_old_vec E.block oldPtr E.oldCap E.oldBs hold_le holdBd
      (by sep_frame; exact Entails.rfl) ?_
    sym_branch hbhi_cap
    · have hold_lt : E.oldCap < len.toNat := by
        have h1 : BitVec.ofNat 64 E.oldCap < len := by simpa using hbhi_cap
        rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : E.oldCap < 2 ^ 64)] at h1; exact h1
      cases hops with
      | fits hle _ => exact absurd hold_lt (by omega)
      | grow _ hnew63 heapMid2 hres hdrop =>
        simp only [hold_lt, ↓reduceIte]
        set newCap := rawVecGrowCapGen 1 E.oldCap len.toNat
        have hnew_ge : len.toNat ≤ newCap := rawVecGrowCapGen_ge_req 1 E.oldCap len.toNat
        sym_steps
        have hr_x2 : len = BitVec.ofNat 64 len.toNat := hlen_bv.symm
        have hr_x3 : BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 := rfl
        sym_call (hres oldPtr (by omega) hold63 holdNe holdBd)
        have hcs_res : CalleeSavedPreserved _ _ := ‹_›
        have hs_res := bmSavedRegs_after_call hs hcs_res
        sym_open_inv as ⟨newPtr, hnewNe, _, hnewBd⟩
        sym_steps; sym_branch hbls_new
        · apply reaches_perm_from_2nd
          · exact bytes_merge_gen_copy_out_at_2b4 E vtEven fnDropEven hvt_even
              allocPtr newPtr len rest newCap heapMid2 heapOut hdrop hlen_ne hlen_le (by omega)
              hvec24 hnew_ge hnew63 hnewNe hnewBd hallocNe hallocEven hallocBd hrt
              (bmSavedRegs_step hs_res) rfl rfl rfl rfl rfl rfl
          · dsimp only [BytesMergeSavedArea]; sep_perm
        · exfalso
          have hnot : ¬ (len ≤ BitVec.ofNat 64 newCap) := by simpa using hbls_new
          apply hnot; rw [BitVec.le_def, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : newCap < 2 ^ 64)]; exact hnew_ge
    · have hold_ge : len.toNat ≤ E.oldCap := by
        have h1 : ¬ (BitVec.ofNat 64 E.oldCap < len) := by simpa using hbhi_cap
        rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : E.oldCap < 2 ^ 64)] at h1; omega
      cases hops with
      | grow hlt _ _ _ _ => exact absurd hlt (by omega)
      | fits _ hdrop =>
        have hnot_lt : ¬ E.oldCap < len.toNat := by omega
        have hc0 : E.oldCap ≠ 0 := by omega
        simp only [hnot_lt, hc0, ↓reduceIte]
        sym_steps to 0x2b4
        apply reaches_perm_from_2nd
        · exact bytes_merge_gen_copy_out_at_2b4 E vtEven fnDropEven hvt_even
            allocPtr oldPtr len rest E.oldCap heapMid1 heapOut hdrop hlen_ne hlen_le (by omega)
            hvec24 hold_ge hold63 holdNe holdBd hallocNe hallocEven hallocBd hrt
            (bmSavedRegs_step hs) rfl rfl rfl rfl rfl rfl
        · dsimp only [BytesMergeSavedArea]; sep_perm

end PosStages

/-! ## 4. `MallocngIface` Adapter for `bmReserveStepSpec` -/

theorem abiCallOk_conseq_with_pre {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {spec spec' : AbiSpec} {φ : MachineRegs → Prop}
    (hok : AbiCallOk onExit entry ctx spec)
    (hstack : spec.stackNeed ≤ spec'.stackNeed)
    (hφ : ∀ rb, spec'.pre rb ⊢ ⌜φ rb⌝)
    (hpre : ∀ rb, φ rb → (spec'.pre rb ⊢ spec.pre rb))
    (hpost : ∀ rb rb', φ rb → (spec.post rb rb' ⊢ spec'.post rb rb')) :
    AbiCallOk onExit entry ctx spec' := by
  intro rb cap hsp hcap
  refine Reaches.assert_pure (φ := φ rb)
    (Entails.trans (sepConj_elim_right _ _) (Entails.trans (sepConj_elim_right _ _)
      (Entails.trans (sepConj_elim_right _ _) (hφ rb)))) fun hrb => ?_
  refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (hpre rb hrb)))) ?_
  refine Reaches.mono_post (fun _ => sepConj_mono_right _ (Carbon.sepExists_mono fun rb' =>
    sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hpost rb rb' hrb))))) ?_
  exact hok rb cap hsp (Nat.le_trans hstack hcap)

theorem bmReserveStep_of_mallocng {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (oldCap reqCap maxCap paCur saCur : Nat)
    (hlt : oldCap < reqCap) (h2req : 2 * reqCap ≤ maxCap) (hmax : maxCap ≤ MAX_MALLOC_REQ)
    (hmax72 : 72 ≤ maxCap) (hself16 : selfPtr.toNat + 16 ≤ 2 ^ 64) (holdNe : oldPtr ≠ 0#64)
    (hpa : bytesMergeStepPhys maxCap ≤ paCur) (hsa : 36 ≤ saCur)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    let newCap := rawVecGrowCapGen 1 oldCap reqCap
    let paOut := if oldCap = 0 then paCur - mallocPhysCost newCap
      else paCur - reallocPhysCost (1 * newCap) + freePhysRefund (1 * oldCap)
    let saOut := if oldCap = 0 then saCur - mallocSlotsCost newCap
      else saCur - reallocSlotsCost (1 * newCap)
    AbiCallOk onExit (pl.atomAddr protoDoReserveAtom.id) ctx
      (bmReserveStepSpec m.Block (prostBytesMergeSubStack m) selfPtr oldPtr oldCap reqCap
        (m.Heap paCur saCur) (m.Heap paOut saOut)) := by
  intro newCap paOut saOut
  have hnew_le : newCap ≤ maxCap :=
    rawVecGrowCapGen_le_of_bounds (by omega) (by omega)
      (Nat.le_trans (by decide : rawVecMinNonZeroCap 1 ≤ 72) hmax72)
  have hnew_max : 1 * newCap ≤ MAX_MALLOC_REQ := by rw [Nat.one_mul]; exact Nat.le_trans hnew_le hmax
  have hreq64 : reqCap < 2 ^ 64 := by have := max_malloc_req_lt_pow63; omega
  have hadd_eq : (0#64 : BitVec 64).toNat + (BitVec.ofNat 64 reqCap).toNat = reqCap := by simp; omega
  let φ : MachineRegs → Prop := fun rb =>
    rb.x0 = selfPtr ∧ rb.x1 = 0#64 ∧ rb.x2 = BitVec.ofNat 64 reqCap ∧ rb.x3 = 1#64 ∧ rb.x4 = 1#64
  by_cases hc0 : oldCap = 0
  · subst hc0
    refine abiCallOk_conseq_with_pre
      (proto_do_reserve_fresh_atom_ok m selfPtr oldPtr 1 1 paCur saCur hpl halloc hrt hm)
      (prostBytesMergeSubStack_bounds m).2.2.2.1 (φ := φ)
      (fun _ => Carbon.sepConj_elim_left _ _)
      (fun rb hrb => by
        dsimp only [doReserveFreshSpec, bmReserveStepSpec]
        apply pure_sepConj_elim_left; intro _
        simp only [↓reduceIte, Carbon.emp_sepConj, hrb.2.1, hrb.2.2.1, hadd_eq]
        exact pure_sepConj_intro_left ⟨hrb.1, hself16, hrb.2.2.2.1, hrb.2.2.2.2, by omega, by omega, by omega,
          hnew_max, by rw [Nat.one_mul]; exact Nat.le_trans (mallocPhysCost_le_stepPhys hnew_le) hpa,
          by rw [Nat.one_mul]; exact Nat.le_trans (mallocSlotsCost_le_32 _) (by omega)⟩ Entails.rfl)
      (fun rb _ hrb => by
        dsimp only [doReserveFreshSpec, bmReserveStepSpec, paOut, saOut]
        simp only [hrb.2.1, hrb.2.2.1, hadd_eq, Nat.one_mul, ↓reduceIte]
        exact Carbon.sepExists_mono fun _ => pure_sepConj_elim_left fun ⟨h1, h2, _, h4⟩ =>
          pure_sepConj_intro_left ⟨h1, h2, h4⟩ Entails.rfl)
  · refine abiCallOk_conseq_with_pre
      (proto_do_reserve_grow_atom_ok m selfPtr oldPtr 1 1 oldCap [] paCur saCur hpl halloc hrt hm)
      (prostBytesMergeSubStack_bounds m).2.2.2.2.1 (φ := φ)
      (fun _ => Carbon.sepConj_elim_left _ _)
      (fun rb hrb => by
        dsimp only [doReserveGrowSpec, bmReserveStepSpec]
        apply pure_sepConj_elim_left; intro _
        simp only [hc0, ↓reduceIte, List.length_nil, Nat.sub_zero, BitVec.add_zero, hrb.2.1, hrb.2.2.1, hadd_eq]
        refine pure_sepConj_intro_left ⟨hrb.1, hself16, hrb.2.2.2.1, hrb.2.2.2.2, by omega, by omega, by omega,
          by omega, holdNe, Nat.zero_le _, hnew_max,
          by rw [Nat.one_mul]; exact Nat.le_trans (reallocPhysCost_le_stepPhys hnew_le) hpa,
          by rw [Nat.one_mul]; exact Nat.le_trans (reallocSlotsCost_le_36 _) hsa⟩ ?_
        sep_rw [prep_doReserveGrow_empty m.Block oldPtr oldCap]; sep_perm)
      (fun rb _ hrb => by
        dsimp only [doReserveGrowSpec, bmReserveStepSpec, paOut, saOut]
        simp only [hc0, ↓reduceIte, List.length_nil, Nat.sub_zero, BitVec.add_zero, hrb.2.1, hrb.2.2.1, hadd_eq]
        refine Carbon.sepExists_mono fun newPtr => pure_sepConj_elim_left fun ⟨h1, h2, _, h4⟩ => ?_
        rw [Nat.one_mul] at h4
        refine pure_sepConj_intro_left ⟨h1, h2, h4⟩ ?_
        sep_rw [post_doReserveGrow_empty m.Block newPtr newCap]; sep_perm)

end LibsignalBinary.Proofs.Protocol.CodecsProst10
