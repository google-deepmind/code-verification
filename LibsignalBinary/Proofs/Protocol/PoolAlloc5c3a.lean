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
public import LibsignalBinary.Proofs.Wire.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProst9 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5c3 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.CodecsProst2
import LibsignalBinary.Proofs.Protocol.CodecsProst10
import LibsignalBinary.Proofs.Protocol.CodecsProst11
import LibsignalBinary.Proofs.Protocol.PoolAlloc5b
import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a

/-!
# Pooled `prost::encoding::bytes::merge` Copy-In, Alloc, & `+0x0e0` Join (`Protocol.PoolAlloc5c3a`)

Part of [LibsignalBinary](../../../README.md).

Proves the `.gib2` pooled copy-in (`+0x1d8`), allocation (`+0x130`), and post-varint join (`+0x0e0`)
stages of `prostBytesMergeVecAtom`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Protocol.PoolAlloc5c3a

open Arm64 (BitfieldOp countLeadingZeros leBytes64)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk MachineRegs CalleeSavedPreserved SepProp SepPersistent Dfrac Entails GName
  ptsTo ptsTo_append ptsToU64 ptsToUninit StackBelow regsOwn Reaches
  sepExists_elim sepExists_mono
  sepConj_mono_left sepConj_mono_right
  pure_sepConj_intro_left pure_sepConj_elim_left
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.MuslRust (
  MuslAllocVmaDepsIfaceAt memcpyAtom memcpyUninitSpec
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30 memcpy_uninit_sym_ok
)
open VerifiedLibraries.Mallocng (
  MallocngPlacement MallocngIface MallocngBlock mkMallocngIfaceGib2
)
open VerifiedLibraries.RustStd (
  rawVecGrowCapGen rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
)
open CryptoVerification.LibsignalProtoCodec (decodeVarint)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx)
open LibsignalBinary.Proofs.Wire.Spec (WireSatisfiesModule WireLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolAllocDropCtx bytesFromVecSym
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  ProtocolExtWire VecU8HeaderOwn BytesValOwn
  bytesFromVecEvenCallSpec bytesFromVecEvenCallSpec_frameX16 bytesFromVecEvenCallSpec_frameX30
  promotableEvenDropInlineCallSpec
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  prostBytesMergeVecAtom ProstBufCursorOwn
)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (PROTO_LEN_CAP)
open LibsignalBinary.Proofs.Protocol.CodecsProst2 (
  prostKindNonOwning_of_word ptsToU64_pair_eq reaches_perm_from_2nd reaches_replace_from_2nd
)
open LibsignalBinary.Proofs.Protocol.CodecsProst9 (
  mergeBytes_of_underflow mergeBytes_of_ok
  bytesMut_data_props csel_min_eq_left csel_zero_min_eq_zero
  even_ptr_lsb_false sp_off_eq sp_sub224_bound bv_add_ofNat_assoc uninit_split_at
  BytesMergeSavedRegs bmSavedRegs_step bmSavedRegs_after_call BytesMergeSavedArea
  bytes_merge_err_from_at_f8
  bm_scratch_split reaches_forget_pair_u64 reaches_prep_vec88 reaches_pair_u64 reaches_set_x23
)
open LibsignalBinary.Proofs.Protocol.CodecsProst10 (bytes_merge_ok_zero_at_164)
open LibsignalBinary.Proofs.Protocol.CodecsProst11 (
  len_bit63_false drop_offset_of_decodeVarint_some ptsTo_append_at
  reaches_materialize_from_2nd
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (
  poolAllocPhys bytesValPoolPhys bytesValPoolSlots64 bytesMergePoolPhys bytesMergePoolSlots64
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5b (poolAllocSlots6400)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 (
  DeserPoolHeap DeserHeap0 deserPoolHeap_absorb mkDeserPoolIface protocolExtWire_deser
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a (
  rdlAllocDeserReqSpec_frameX16 rdlAllocDeserReqSpec_frameX30 rust_alloc_deserHeap0_sym_ok
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c3 (
  deserPoolHeap_to_err mallocPhysCost_72_le bytesValPool_alloc_only bytesValPool_alloc_and_reserve
  prostBytesMergeSubStack_deser_eq prostBytesMergePoolSpec BytesMergePoolOkPost
  reaches_of_bytesMergeOkPost bytes_merge_pool_vec_append_at_278
)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocDeserReqSpec_frameX16 rdlAllocDeserReqSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  bytesFromVecEvenCallSpec_frameX16 bytesFromVecEvenCallSpec_frameX30

private def callRetRegs {r0 r1 : MachineRegs} (_ : CalleeSavedPreserved r0 r1) : MachineRegs := r1

private theorem reaches_split_pair_u64 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {r : MachineRegs} {rest F : SepProp}
    (p a b : BitVec 64) {p8 : BitVec 64} {post : BitVec 64 → SepProp} (hp8 : p + 8#64 = p8)
    (hextract : rest ⊢ ptsTo p .full (leBytes64 a ++ leBytes64 b) ∗ F)
    (hk : Reaches onExit pc (ctx ∗ regsOwn r ∗ ((ptsToU64 p .full a ∗ ptsToU64 p8 .full b) ∗ F)) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post := by
  refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ hextract)) ?_
  rw [ptsToU64_pair_eq p a b, hp8]; exact hk

private theorem ptsTo_split_rest_take (dataPtr : BitVec 64) (dq : Dfrac)
    (bs rest : List (BitVec 8)) (k n : Nat)
    (hk : k ≤ bs.length) (hrest : rest = bs.drop k)
    (hn : n ≤ rest.length) (hbd : dataPtr.toNat + bs.length ≤ 2 ^ 64) :
    ptsTo dataPtr dq bs =
      (ptsTo dataPtr dq (bs.take k) ∗
       ptsTo (dataPtr + BitVec.ofNat 64 k) dq (rest.take n) ∗
       ptsTo (dataPtr + BitVec.ofNat 64 (k + n)) dq (rest.drop n)) := by
  have hbs : bs = bs.take k ++ rest := by rw [hrest, List.take_append_drop]
  have hrt : rest = rest.take n ++ rest.drop n := (List.take_append_drop n rest).symm
  have htk_len : (bs.take k).length = k := List.length_take_of_le hk
  have hrn_len : (rest.take n).length = n := List.length_take_of_le hn
  have hk_sum : bs.length = k + rest.length := by
    conv => lhs; rw [hbs]
    rw [List.length_append, htk_len]
  have hn_sum : rest.length = n + (rest.drop n).length := by
    conv => lhs; rw [hrt]
    rw [List.length_append, hrn_len]
  conv => lhs; rw [hbs]
  rw [ptsTo_append (by rw [htk_len]; omega), htk_len]
  conv => lhs; arg 2; rw [hrt, ptsTo_append (by rw [hrn_len]; omega), hrn_len]
  rw [bv_add_ofNat_assoc dataPtr k n (by omega)]

private theorem pack_prostBufCursor_drop (bufPtrPtr slicePtr dataPtr restPtr len : BitVec 64)
    (bs rest : List (BitVec 8)) (k : Nat)
    (hbpp_bd : bufPtrPtr.toNat + 8 ≤ 2 ^ 64) (hsl_bd : slicePtr.toNat + 16 ≤ 2 ^ 64)
    (hbs62 : bs.length < 2 ^ 62) (hdata_bd : dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hk_le : k ≤ bs.length) (hrest_drop : rest = bs.drop k)
    (hrest_ptr : restPtr = dataPtr + BitVec.ofNat 64 k) (hlen_le : len.toNat ≤ rest.length) :
    (ptsToU64 bufPtrPtr .full slicePtr ∗
      ptsTo slicePtr .full (leBytes64 (restPtr + len) ++ leBytes64 (BitVec.ofNat 64 rest.length - len))) ⊢
    ProstBufCursorOwn bufPtrPtr slicePtr
      (dataPtr + BitVec.ofNat 64 (bs.length - (rest.drop len.toNat).length)) (rest.drop len.toNat) := by
  have hk_sum : bs.length = k + rest.length := by
    conv => rhs; arg 1; rw [← List.length_take_of_le hk_le]
    rw [hrest_drop, ← List.length_append, List.take_append_drop]
  have hn_sum : rest.length = len.toNat + (rest.drop len.toNat).length := by
    conv => rhs; arg 1; rw [← List.length_take_of_le hlen_le]
    rw [← List.length_append, List.take_append_drop]
  have hoff_eq : bs.length - (rest.drop len.toNat).length = k + len.toNat := by omega
  have hlen_bv : BitVec.ofNat 64 len.toNat = len := by simp
  have hptr_eq : restPtr + len =
      dataPtr + BitVec.ofNat 64 (bs.length - (rest.drop len.toNat).length) := by
    rw [hrest_ptr, hoff_eq, ← bv_add_ofNat_assoc dataPtr k len.toNat (by omega), hlen_bv]
  have hsub_eq : BitVec.ofNat 64 rest.length - len =
      BitVec.ofNat 64 (rest.drop len.toNat).length := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : rest.length < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (rest.drop len.toNat).length < 2 ^ 64)]
    · omega
    · rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rest.length < 2 ^ 64)]
      exact hlen_le
  have hnew_bd :
      (dataPtr + BitVec.ofNat 64 (bs.length - (rest.drop len.toNat).length)).toNat +
        (rest.drop len.toNat).length ≤ 2 ^ 64 := by
    by_cases hdrop0 : (rest.drop len.toNat).length = 0
    · rw [hdrop0, Nat.add_zero]; exact Nat.le_of_lt (BitVec.isLt _)
    · rw [hoff_eq, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : k + len.toNat < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : dataPtr.toNat + (k + len.toNat) < 2 ^ 64)]; omega
  rw [hptr_eq, hsub_eq, ptsToU64_pair_eq]
  unfold ProstBufCursorOwn
  exact pure_sepConj_intro_left ⟨hbpp_bd, hsl_bd, hnew_bd⟩ (by sep_perm)

private theorem bytes_merge_pool_copy_in_at_1d8 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {r1 : MachineRegs}
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (k gid0 ma0 m0 paFloor saFloor remPAfter remSAfter remPOut remSOut : Nat)
    (vtEven fnDropEven : BitVec 64)
    (hvt_even : ctx ⊢ ptsToU64 (vtEven + 32#64) .discarded fnDropEven)
    (hfrom_even : ∀ vecPtr bufPtr sretPtr fLen dq,
      AbiCallOk onExit (pl.symAddr bytesFromVecSym) ctx
        (bytesFromVecEvenCallSpec vtEven 48 vecPtr bufPtr sretPtr fLen dq))
    (hdrop_even : ∀ dataVal slicePtr off dropLen physAvail slotsAvail,
      AbiCallOk onExit fnDropEven ctx
        (promotableEvenDropInlineCallSpec
          (DeserPoolHeap γ pl gid0 ma0 m0 paFloor saFloor 0 0 remPOut remSOut)
          (MallocngBlock γ) (48 + 1680) dataVal slicePtr off dropLen physAvail slotsAvail))
    (vecPtr bufPtrPtr slicePtr dataPtr restPtr allocPtr len dWord : BitVec 64)
    (dq : Dfrac) (oldBs bs rest : List (BitVec 8))
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0)
    (hsp224 : 224 + 5136 ≤ rb.sp.toNat)
    (hlen_ne : len ≠ 0#64) (hlen_le : len.toNat ≤ rest.length)
    (hk_le : k ≤ bs.length) (hrest_drop : rest = bs.drop k)
    (hrest_ptr : restPtr = dataPtr + BitVec.ofNat 64 k)
    (hbpp_bd : bufPtrPtr.toNat + 8 ≤ 2 ^ 64) (hsl_bd : slicePtr.toNat + 16 ≤ 2 ^ 64)
    (hbs_cap : bs.length ≤ PROTO_LEN_CAP) (hdata_bd : dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hallocNe : allocPtr ≠ 0#64) (hallocEven : allocPtr.getLsbD 0 = false)
    (hallocBd : allocPtr.toNat + len.toNat ≤ 2 ^ 64)
    (hd_lsb : (dWord.truncate 32).getLsbD 0 = true) (hd_shr : dWord >>> 5 = 0#64)
    (hrem_skip : remPOut ≤ remPAfter ∧ remSOut ≤ remSAfter)
    (hrem_res : ∀ oldCap, oldCap < len.toNat →
      let newCap := rawVecGrowCapGen 1 oldCap len.toNat
      poolAllocPhys newCap ≤ remPAfter ∧ poolAllocSlots6400 newCap ≤ remSAfter ∧
      remPOut ≤ remPAfter - poolAllocPhys newCap ∧
      remSOut ≤ remSAfter - poolAllocSlots6400 newCap)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded prostBytesMergeVecAtom pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (hs : BytesMergeSavedRegs rb r1)
    (hx0 : r1.x0 = len) (hx19 : r1.x19 = vecPtr) (hx20 : r1.x20 = 0#64)
    (hx21 : r1.x21 = restPtr) (hx22 : r1.x22 = len) (hx23 : r1.x23 = len)
    (hx24 : r1.x24 = slicePtr) :
    Reaches onExit (pl.atomAddr prostBytesMergeVecAtom.id + 0x1d8#64)
      (ctx ∗ regsOwn r1 ∗ BytesMergeSavedArea rb 5136 ∗
        ptsToUninit (rb.sp - 224#64) 56 ∗
        ptsTo (rb.sp - 224#64 + 56#64) .full (leBytes64 allocPtr ++ leBytes64 0#64) ∗
        ptsTo (rb.sp - 224#64 + 72#64) .full (leBytes64 len ++ leBytes64 dWord) ∗
        ptsToUninit (rb.sp - 224#64 + 88#64) 16 ∗ ptsToUninit (rb.sp - 224#64 + 104#64) 8 ∗
        ptsToUninit (rb.sp - 224#64 + 112#64) 32 ∗
        ptsToUninit (rb.sp - 224#64 + 144#64) 8 ∗ ptsToUninit (rb.sp - 224#64 + 152#64) 8 ∗
        RustVecU8Own (MallocngBlock γ) vecPtr .full oldBs ∗
        ptsToUninit allocPtr len.toNat ∗ MallocngBlock γ allocPtr len.toNat ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToU64 slicePtr .full restPtr ∗
        ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 rest.length) ∗
        ptsTo dataPtr dq bs ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPAfter remSAfter)
      (BytesMergePoolOkPost γ pl vecPtr bufPtrPtr slicePtr dataPtr len dq bs rest
        gid0 ma0 m0 paFloor saFloor remPOut remSOut rb) := by
  have hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl :=
    Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel)
  have hv1e8 := hpl.no_veneers prostBytesMergeVecAtom.id 0x1e8
  have hv274 := hpl.no_veneers prostBytesMergeVecAtom.id 0x274
  have hsp0_224 : (rb.sp - 224#64).toNat + 224 ≤ 2 ^ 64 := sp_sub224_bound hsp224
  have hcap_val : PROTO_LEN_CAP = 67108864 := rfl
  have hbs62 : bs.length < 2 ^ 62 := by omega
  have hk_sum : bs.length = k + rest.length := by
    conv => rhs; arg 1; rw [← List.length_take_of_le hk_le]
    rw [hrest_drop, ← List.length_append, List.take_append_drop]
  have hr_le : rest.length ≤ bs.length := by omega
  have htk_len : (rest.take len.toNat).length = len.toNat := List.length_take_of_le hlen_le
  rcases sp_off_eq (rb.sp - 224#64) with
    ⟨hoff72, _, hoff48, _, _, _, h88_8, h88_16, h112_8, h112_16, h112_24⟩
  have h56_8 : (rb.sp - 224#64 + 56#64) + 8#64 = rb.sp - 224#64 + 64#64 := by rw [BitVec.add_assoc]; rfl
  have h64_8 : (rb.sp - 224#64 + 64#64) + 8#64 = rb.sp - 224#64 + 72#64 := by rw [BitVec.add_assoc]; rfl
  have h72_8 : (rb.sp - 224#64 + 72#64) + 8#64 = rb.sp - 224#64 + 80#64 := by rw [BitVec.add_assoc]; rfl
  dsimp only [BytesMergeSavedArea]
  have hsp_r := hs.1; have hx29_r := hs.2.1
  conv => arg 3; arg 2; arg 1; rw [show r1 = { r1 with
      x0 := len, x19 := vecPtr, x20 := 0#64, x21 := restPtr, x22 := len,
      x23 := len, x24 := slicePtr,
      x29 := (rb.sp - 224#64) + 160#64, sp := rb.sp - 224#64 } by
    cases r1; dsimp at hx0 hx19 hx20 hx21 hx22 hx23 hx24 hsp_r hx29_r
    subst hx0 hx19 hx20 hx21 hx22 hx23 hx24 hsp_r hx29_r; rfl]
  refine reaches_split_pair_u64 (rb.sp - 224#64 + 56#64) allocPtr 0#64 h56_8
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_split_pair_u64 (rb.sp - 224#64 + 72#64) len dWord h72_8
    (by sep_frame; exact Entails.rfl) ?_
  rw [ptsTo_split_rest_take dataPtr dq bs rest k len.toNat hk_le hrest_drop hlen_le hdata_bd,
    ← hrest_ptr]
  sym_steps
  have hm_in : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec dq (rest.take len.toNat)) :=
    AbiCallOk.mono_ctx hmc_ctx (memcpy_uninit_sym_ok dq (rest.take len.toNat) hpl.runtime.sym_memcpy)
  have hlen_pos : 1 ≤ len.toNat := by
    by_contra h0; apply hlen_ne; apply BitVec.eq_of_toNat_eq; change len.toNat = 0; omega
  have hrp : restPtr.toNat = dataPtr.toNat + k := by
    rw [hrest_ptr, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : dataPtr.toNat + k < 2 ^ 64)]
  have hm_src_bd : restPtr.toNat + len.toNat ≤ 2 ^ 64 := by omega
  sym_call hm_in
  have hcs_m : CalleeSavedPreserved _ _ := ‹_›
  have hs_m := bmSavedRegs_after_call hs hcs_m
  sym_open_inv as ⟨_⟩
  rw [hrest_ptr]
  have hdata_recomb := (ptsTo_split_rest_take dataPtr dq bs rest k len.toNat
    hk_le hrest_drop hlen_le hdata_bd).symm
  refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _
    (show _ ⊢ (ptsTo dataPtr dq (bs.take k) ∗
        ptsTo (dataPtr + BitVec.ofNat 64 k) dq (rest.take len.toNat) ∗
        ptsTo (dataPtr + BitVec.ofNat 64 (k + len.toNat)) dq (rest.drop len.toNat)) ∗ _ by
      sep_frame; exact Entails.rfl))) ?_
  rw [hdata_recomb, ← hrest_ptr]
  refine reaches_pair_u64 (rb.sp - 224#64 + 64#64) 0#64 len h64_8
    (by sep_frame; exact Entails.rfl) ?_
  sym_steps; sym_branch hblo_6c
  · exfalso; simp [BitVec.not_lt_zero] at hblo_6c
  · sym_steps; sym_branch hbhi_78
    · exfalso; simp [BitVec.lt_irrefl] at hbhi_78
    · sym_steps; sym_branch hbhs_80
      · exfalso
        have hhs : 2 ^ 64 ≤ (0#64 : BitVec 64).toNat + len.toNat := by simpa using hbhs_80
        have := len.isLt; change 2 ^ 64 ≤ 0 + len.toNat at hhs; omega
      · refine reaches_split_pair_u64 (rb.sp - 224#64 + 64#64) 0#64 len h64_8
          (by sep_frame; exact Entails.rfl) ?_
        sym_steps; sym_branch hblo_90
        · exfalso
          have hlt : BitVec.ofNat 64 rest.length < len := by simpa using hblo_90
          rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rest.length < 2 ^ 64)] at hlt
          omega
        · sym_steps to 0x22c
          refine reaches_pair_u64 slicePtr restPtr (BitVec.ofNat 64 rest.length) rfl
            (by sep_frame; exact Entails.rfl) ?_
          sym_steps; sym_branch hcbnz_ac
          · exfalso
            simp only [bne_iff_ne, ne_eq, decide_eq_true_eq, csel_zero_min_eq_zero] at hcbnz_ac
            exact hcbnz_ac trivial
          · sym_steps; sym_branch htbnz_b8
            · sym_steps to 0x250
              apply reaches_set_x23 0#64 hd_shr
              sym_steps to 0x274
              refine reaches_prep_vec88 (rb.sp - 224#64) (a' := len) (b' := allocPtr) (c' := len)
                (by sep_frame; exact Entails.rfl) (by simp) (by simp) (by simp) ?_
              have hsp88_bd : (rb.sp - 224#64 + 88#64).toNat + 24 ≤ 2 ^ 64 := by
                rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 88 < 2 ^ 64),
                  Nat.mod_eq_of_lt (by omega : (rb.sp - 224#64).toNat + 88 < 2 ^ 64)]; omega
              have hsp112_bd : (rb.sp - 224#64 + 112#64).toNat + 32 ≤ 2 ^ 64 := by
                rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 112 < 2 ^ 64),
                  Nat.mod_eq_of_lt (by omega : (rb.sp - 224#64).toNat + 112 < 2 ^ 64)]; omega
              have hcall_from := hfrom_even (rb.sp - 224#64 + 88#64) allocPtr
                (rb.sp - 224#64 + 112#64) len .full
              have hpure_from :
                  ((rb.sp - 224#64) + 160#64) - 72#64 = rb.sp - 224#64 + 88#64 ∧
                  ((rb.sp - 224#64) + 160#64) - 48#64 = rb.sp - 224#64 + 112#64 ∧
                  len ≠ 0#64 ∧ allocPtr.getLsbD 0 = false ∧
                  (rb.sp - 224#64 + 88#64).toNat + 24 ≤ 2 ^ 64 ∧
                  (rb.sp - 224#64 + 112#64).toNat + 32 ≤ 2 ^ 64 :=
                ⟨hoff72, hoff48, hlen_ne, hallocEven, hsp88_bd, hsp112_bd⟩
              sym_call hcall_from
              have hcs_from : CalleeSavedPreserved _ _ := ‹_›
              have hs_from := bmSavedRegs_after_call hs_m hcs_from
              dsimp only [VecU8HeaderOwn, BytesValOwn]
              rw [h88_8, h88_16, h112_16, h112_24]
              refine reaches_pair_u64 (rb.sp - 224#64 + 112#64) vtEven allocPtr h112_8
                (by sep_frame; exact Entails.rfl) ?_
              refine reaches_pair_u64 (rb.sp - 224#64 + 56#64) allocPtr _ h56_8
                (by sep_frame; exact Entails.rfl) ?_
              refine reaches_forget_pair_u64 (rb.sp - 224#64 + 56#64)
                (by sep_frame; exact Entails.rfl) ?_
              refine reaches_pair_u64 (rb.sp - 224#64 + 72#64) len dWord h72_8
                (by sep_frame; exact Entails.rfl) ?_
              refine reaches_forget_pair_u64 (rb.sp - 224#64 + 72#64)
                (by sep_frame; exact Entails.rfl) ?_
              have hpack_cur := pack_prostBufCursor_drop bufPtrPtr slicePtr dataPtr restPtr len
                bs rest k hbpp_bd hsl_bd hbs62 hdata_bd hk_le hrest_drop hrest_ptr hlen_le
              apply reaches_perm_from_2nd
              · exact bytes_merge_pool_vec_append_at_278 hplM muslDeps auxvPtr pairs randPtr
                  rand16 secureByte γ gid0 ma0 m0 paFloor saFloor remPAfter remSAfter remPOut remSOut
                  vtEven fnDropEven hvt_even hdrop_even
                  vecPtr bufPtrPtr slicePtr dataPtr allocPtr len dq oldBs bs rest
                  rb hsp hsp224 hlen_ne hlen_le hr_le hbs_cap
                  hallocNe hallocEven hallocBd hrem_skip hrem_res
                  hpl hcode halloc hrt hm hs_from rfl rfl
              · dsimp only [BytesMergeSavedArea]
                exact Entails.trans (by sep_frame; exact Entails.rfl)
                  (Entails.trans (sepConj_mono_left _ hpack_cur) (by sep_perm))
            · exfalso
              have hd0 : dWord.getLsbD 0 = true := by simpa [BitVec.truncate] using hd_lsb
              have hd0' := (BitVec.getLsbD_eq_getElem (x := dWord) (by decide : 0 < 64)).symm.trans hd0
              simp [hd0'] at htbnz_b8

private theorem bytes_merge_pool_ok_pos_at_130 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {r0 : MachineRegs}
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (vecPtr bufPtrPtr slicePtr dataPtr restPtr len : BitVec 64)
    (dq : Dfrac) (oldBs bs rest : List (BitVec 8))
    (k gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (vtEven fnDropEven : BitVec 64)
    (hvt_even : ctx ⊢ ptsToU64 (vtEven + 32#64) .discarded fnDropEven)
    (hfrom_even : ∀ vPtr bufPtr sretPtr fLen dq',
      AbiCallOk onExit (pl.symAddr bytesFromVecSym) ctx
        (bytesFromVecEvenCallSpec vtEven 48 vPtr bufPtr sretPtr fLen dq'))
    (hdrop_even : ∀ dataVal slPtr off dropLen physAvail slotsAvail,
      AbiCallOk onExit fnDropEven ctx
        (promotableEvenDropInlineCallSpec
          (DeserPoolHeap γ pl gid0 ma0 m0 paFloor saFloor 0 0
            (remPhys - bytesValPoolPhys len.toNat)
            (remSlots6400 - 100 * bytesValPoolSlots64 len.toNat))
          (MallocngBlock γ) (48 + 1680) dataVal slPtr off dropLen physAvail slotsAvail))
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0)
    (hsp224 : 224 + 5136 ≤ rb.sp.toNat)
    (hlen_ne : len ≠ 0#64) (hlen_le : len.toNat ≤ rest.length)
    (hk_le : k ≤ bs.length) (hrest_drop : rest = bs.drop k)
    (hrest_ptr : restPtr = dataPtr + BitVec.ofNat 64 k)
    (hbs_cap : bs.length ≤ PROTO_LEN_CAP) (hdata_bd : dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hpa_val : bytesValPoolPhys len.toNat ≤ remPhys)
    (hsa_val : 100 * bytesValPoolSlots64 len.toNat ≤ remSlots6400)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded prostBytesMergeVecAtom pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (hs : BytesMergeSavedRegs rb r0)
    (hx0 : r0.x0 = len) (hx19 : r0.x19 = vecPtr) (hx24 : r0.x24 = slicePtr) :
    Reaches onExit (pl.atomAddr prostBytesMergeVecAtom.id + 0x130#64)
      (ctx ∗ regsOwn r0 ∗ BytesMergeSavedArea rb 5136 ∗
        ptsToUninit (rb.sp - 224#64) 160 ∗
        RustVecU8Own (MallocngBlock γ) vecPtr .full oldBs ∗
        ProstBufCursorOwn bufPtrPtr slicePtr restPtr rest ∗
        ptsTo dataPtr dq bs ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
      (BytesMergePoolOkPost γ pl vecPtr bufPtrPtr slicePtr dataPtr len dq bs rest
        gid0 ma0 m0 paFloor saFloor
        (remPhys - bytesValPoolPhys len.toNat)
        (remSlots6400 - 100 * bytesValPoolSlots64 len.toNat) rb) := by
  have hv138 := hpl.no_veneers prostBytesMergeVecAtom.id 0x138
  have hv14c := hpl.no_veneers prostBytesMergeVecAtom.id 0x14c
  have hsp0_224 : (rb.sp - 224#64).toNat + 224 ≤ 2 ^ 64 := sp_sub224_bound hsp224
  have hcap_val : PROTO_LEN_CAP = 67108864 := rfl
  have hk_sum : bs.length = k + rest.length := by
    conv => rhs; arg 1; rw [← List.length_take_of_le hk_le]
    rw [hrest_drop, ← List.length_append, List.take_append_drop]
  have hlen_pos : 1 ≤ len.toNat := by
    by_contra h0; apply hlen_ne; apply BitVec.eq_of_toNat_eq; change len.toNat = 0; omega
  obtain ⟨hp_only, hs_only⟩ := bytesValPool_alloc_only hlen_pos
  dsimp only [BytesMergeSavedArea]
  have hsp_r := hs.1; have hx29_r := hs.2.1
  conv => arg 3; arg 2; arg 1; rw [show r0 = { r0 with
      x0 := len, x19 := vecPtr, x24 := slicePtr,
      x29 := (rb.sp - 224#64) + 160#64, sp := rb.sp - 224#64 } by
    cases r0; dsimp at hx0 hx19 hx24 hsp_r hx29_r; subst hx0 hx19 hx24 hsp_r hx29_r; rfl]
  sym_branch hcbz_ac
  · exfalso; exact hlen_ne (eq_of_beq hcbz_ac)
  · sym_open_inv [ProstBufCursorOwn] as ⟨hbpp_bd, hsl_bd, _⟩
    sym_steps
    have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) (pl := pl)
      hpl.runtime hrt
    sym_call hshim
    have hcs_s : CalleeSavedPreserved _ _ := ‹_›
    have hs_s := bmSavedRegs_after_call hs hcs_s
    sym_steps
    have ha_call := rust_alloc_deserHeap0_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16
      secureByte γ hpl.runtime hrt hm gid0 ma0 m0 paFloor saFloor len.toNat remPhys remSlots6400
    have ha_1g : len.toNat ≤ 2 ^ 30 := by omega
    have ha_al16 : (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 := by decide
    have ha_al_len : (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ len.toNat := hlen_pos
    have ha_phys : poolAllocPhys len.toNat ≤ remPhys := Nat.le_trans hp_only hpa_val
    have ha_slots : poolAllocSlots6400 len.toNat ≤ remSlots6400 := Nat.le_trans hs_only hsa_val
    sym_call ha_call
    have hcs_a : CalleeSavedPreserved _ _ := ‹_›
    have hs_a := bmSavedRegs_after_call hs_s hcs_a
    sym_open_inv as ⟨hallocNe, halloc16, _, hallocBd⟩
    sym_branch hcbz_ptr
    · exfalso; exact hallocNe (eq_of_beq hcbz_ptr)
    · rw [bm_scratch_split (rb.sp - 224#64) (by omega)]
      sym_steps; sym_branch hcbz_23
      · exfalso
        have hz := eq_of_beq hcbz_23
        simp only [decide_eq_true_eq] at hz
        rw [csel_min_eq_left hlen_le (by omega)] at hz; exact hlen_ne hz
      · sym_steps; sym_branch hblo_2c
        · exfalso; simp [BitVec.not_lt_zero] at hblo_2c
        · sym_steps; sym_branch hbls_34
          · let raw9 := if (BitfieldOp.UBFM == BitfieldOp.UBFM) = true then len >>> 10
              else if (BitfieldOp.UBFM == BitfieldOp.SBFM) = true then len.sshiftRight 10
              else len >>> 10 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 54 - 1)
            let sub9 := BitVec.zeroExtend 64 (BitVec.truncate 32 64#64) -
              BitVec.ofNat 64 (countLeadingZeros raw9)
            let dExpr := BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) |||
              ((if decide (sub9 < 7#64) = true then sub9
                else BitVec.zeroExtend 64 (BitVec.truncate 32 7#64)) <<< 2)
            have hd_eq : dExpr = 1#64 ||| ((if sub9 < 7#64 then sub9 else 7#64) <<< 2) := by
              dsimp only [dExpr]; simp only [decide_eq_true_eq]; rfl
            have hd_props := bytesMut_data_props sub9
            apply reaches_perm_from_2nd
            · refine bytes_merge_pool_copy_in_at_1d8 hplM muslDeps auxvPtr pairs randPtr
                rand16 secureByte γ k gid0 ma0 m0 paFloor saFloor
                (remPhys - poolAllocPhys len.toNat) (remSlots6400 - poolAllocSlots6400 len.toNat)
                (remPhys - bytesValPoolPhys len.toNat)
                (remSlots6400 - 100 * bytesValPoolSlots64 len.toNat)
                vtEven fnDropEven hvt_even hfrom_even hdrop_even
                vecPtr bufPtrPtr slicePtr dataPtr restPtr (callRetRegs hcs_a).x0 len dExpr
                dq oldBs bs rest rb hsp hsp224 hlen_ne hlen_le hk_le hrest_drop hrest_ptr
                hbpp_bd hsl_bd hbs_cap hdata_bd
                hallocNe (even_ptr_lsb_false halloc16) hallocBd
                (by rw [hd_eq]; exact hd_props.1) (by rw [hd_eq]; exact hd_props.2)
                ⟨by omega, by omega⟩
                (fun oldCap hold_lt => by
                  obtain ⟨hbp, hbs'⟩ := bytesValPool_alloc_and_reserve hlen_pos hold_lt
                  exact ⟨by omega, by omega, by omega, by omega⟩)
                hpl hcode halloc hrt hm (bmSavedRegs_step hs_a)
                rfl rfl rfl rfl rfl
                (by simp only [decide_eq_true_eq]; exact csel_min_eq_left hlen_le (by omega))
                rfl
            · dsimp only [BytesMergeSavedArea, callRetRegs]; sep_perm
          · exfalso
            simp only [decide_eq_true_eq] at hbls_34
            rw [csel_min_eq_left hlen_le (by omega)] at hbls_34
            simp at hbls_34

theorem bytes_merge_pool_after_varint_at_0e0 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {rCur : MachineRegs}
    {mBase : MallocngIface onExit pl}
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (vecPtr bufPtrPtr slicePtr dataPtr len : BitVec 64)
    (dq : Dfrac) (oldBs bs rest : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0)
    (hsp224 : 224 + 5136 ≤ rb.sp.toNat)
    (hbpp_bd : bufPtrPtr.toNat + 8 ≤ 2 ^ 64) (hsl_bd : slicePtr.toNat + 16 ≤ 2 ^ 64)
    (hbs_cap : bs.length ≤ PROTO_LEN_CAP) (hdata_bd : dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hpa_in : bytesMergePoolPhys .lengthDelimited bs ≤ remPhys)
    (hsa_in : 100 * bytesMergePoolSlots64 .lengthDelimited bs ≤ remSlots6400)
    (hdec_res : decodeVarint bs = some (len, rest))
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded prostBytesMergeVecAtom pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (hwireBase : ProtocolExtWire onExit pl ctx mBase)
    (hwireMod : WireSatisfiesModule pl) (hwireCtx : ctx ⊢ WireLoadedCtx pl)
    (hs : BytesMergeSavedRegs rb rCur)
    (hx0 : rCur.x0 = len) (hx2 : rCur.x2 = bufPtrPtr) (hx19 : rCur.x19 = vecPtr) :
    Reaches onExit (pl.atomAddr prostBytesMergeVecAtom.id + 0x0e0#64)
      (ctx ∗ regsOwn rCur ∗ BytesMergeSavedArea rb 5136 ∗
        ptsToUninit (rb.sp - 224#64) 160 ∗
        RustVecU8Own (MallocngBlock γ) vecPtr .full oldBs ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToU64 slicePtr .full (dataPtr + BitVec.ofNat 64 (bs.length - rest.length)) ∗
        ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 rest.length) ∗
        ptsTo dataPtr dq bs ∗
        DeserPoolHeap γ pl gid0 ma0 m0 paFloor saFloor 1200000 36 remPhys remSlots6400 1200000 36)
      (fun pc' =>
        ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb',
          ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
          StackBelow rb.sp (224 + 5136) ∗
          (prostBytesMergePoolSpec γ pl .lengthDelimited vecPtr bufPtrPtr slicePtr dataPtr dq
            oldBs bs gid0 ma0 m0 paFloor saFloor remPhys remSlots6400).post rb rb') := by
  have hvfc := hpl.no_veneers prostBytesMergeVecAtom.id 0x0fc
  have hcap_val : PROTO_LEN_CAP = 67108864 := rfl
  have hbs62 : bs.length < 2 ^ 62 := by omega
  have hsp0_bd : (rb.sp - 224#64).toNat + 224 ≤ 2 ^ 64 := sp_sub224_bound hsp224
  obtain ⟨hk_le, hrest_drop⟩ := drop_offset_of_decodeVarint_some hdec_res
  have hr_le : rest.length ≤ bs.length := by rw [hrest_drop, List.length_drop]; omega
  have hrest_bd : (dataPtr + BitVec.ofNat 64 (bs.length - rest.length)).toNat + rest.length ≤ 2 ^ 64 := by
    by_cases hr0 : rest.length = 0
    · rw [hr0, Nat.add_zero]; exact Nat.le_of_lt (BitVec.isLt _)
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : bs.length - rest.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : dataPtr.toNat + (bs.length - rest.length) < 2 ^ 64)]
      omega
  dsimp only [BytesMergeSavedArea, prostBytesMergePoolSpec]
  have hsp_r := hs.1; have hx29_r := hs.2.1
  conv => arg 3; arg 2; arg 1; rw [show rCur = { rCur with
      x0 := len, x2 := bufPtrPtr, x19 := vecPtr,
      x29 := (rb.sp - 224#64) + 160#64, sp := rb.sp - 224#64 } by
    cases rCur; dsimp at hx0 hx2 hx19 hsp_r hx29_r
    subst hx0 hx2 hx19 hsp_r hx29_r; rfl]
  sym_steps; sym_branch hbhs_len
  · have hlen_le : len.toNat ≤ rest.length := by
      have hge : len ≤ BitVec.ofNat 64 rest.length := by simpa using hbhs_len
      rw [BitVec.le_def, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : rest.length < 2 ^ 64)] at hge
      exact hge
    rw [mergeBytes_of_ok hdec_res hlen_le]
    have hbm_p : bytesMergePoolPhys .lengthDelimited bs = bytesValPoolPhys len.toNat := by
      unfold bytesMergePoolPhys; simp [hdec_res, show ¬ rest.length < len.toNat by omega]
    have hbm_s : bytesMergePoolSlots64 .lengthDelimited bs = bytesValPoolSlots64 len.toNat := by
      unfold bytesMergePoolSlots64; simp [hdec_res, show ¬ rest.length < len.toNat by omega]
    rw [hbm_p] at hpa_in ⊢; rw [hbm_s] at hsa_in ⊢
    have habs := deserPoolHeap_absorb γ pl (gid0 := gid0) (ma0 := ma0) (m0 := m0)
      (paFloor := paFloor) (saFloor := saFloor) (bPhys := 1200000) (bSlots := 36)
      (remPhys := remPhys) (remSlots6400 := remSlots6400) (pa := 1200000) (sa := 36)
      (Nat.le_refl _) (Nat.le_refl _)
    refine reaches_replace_from_2nd habs (by sep_frame; exact Entails.rfl) ?_
    have hpack_cur :
        (ptsToU64 bufPtrPtr .full slicePtr ∗
          ptsToU64 slicePtr .full (dataPtr + BitVec.ofNat 64 (bs.length - rest.length)) ∗
          ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 rest.length)) ⊢
        ProstBufCursorOwn bufPtrPtr slicePtr
          (dataPtr + BitVec.ofNat 64 (bs.length - rest.length)) rest := by
      unfold ProstBufCursorOwn
      exact pure_sepConj_intro_left ⟨hbpp_bd, hsl_bd, hrest_bd⟩ Entails.rfl
    sym_branch htbz_63
    · by_cases hlen0 : len = 0#64
      · have htk0 : rest.take len.toNat = [] := by simp [hlen0]
        have hdr0 : rest.drop len.toNat = rest := by simp [hlen0]
        have hvp0 : bytesValPoolPhys len.toNat = 0 := by simp [bytesValPoolPhys, hlen0]
        have hvs0 : bytesValPoolSlots64 len.toNat = 0 := by simp [bytesValPoolSlots64, hlen0]
        rw [hvp0, hvs0, Nat.mul_zero, Nat.sub_zero, Nat.sub_zero]
        sym_branch hcbz0
        · let mZero := mkDeserPoolIface hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
            gid0 ma0 m0 paFloor saFloor 0 0 remPhys remSlots6400
          have hw0 := protocolExtWire_deser hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
            gid0 ma0 m0 paFloor saFloor 0 0 remPhys remSlots6400
            hwireBase hwireMod hwireCtx hpl.runtime hrt hm
          obtain ⟨vtEmpty, fnDropEmpty, _, _, hvt_empty, _, hfrom_empty, _, hdrop_empty, _⟩ :=
            hw0.bytes_empty_and_even
          have hgoal_eq :
              (fun pc' =>
                ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb',
                  ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
                  StackBelow rb.sp (224 + 5136) ∗
                  (⌜rb'.x0 = 0#64⌝ ∗
                    RustVecU8Own (MallocngBlock γ) vecPtr .full (rest.take len.toNat) ∗
                    ProstBufCursorOwn bufPtrPtr slicePtr
                      (dataPtr + BitVec.ofNat 64 (bs.length - (rest.drop len.toNat).length))
                      (rest.drop len.toNat) ∗
                    ptsTo dataPtr dq bs ∗
                    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)) =
              BytesMergePoolOkPost γ pl vecPtr bufPtrPtr slicePtr dataPtr len dq bs rest
                gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 rb := rfl
          rw [hgoal_eq]
          apply reaches_of_bytesMergeOkPost hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
          rw [CodecsProst10.bytesMergeOkPost_eq, htk0, hdr0]
          apply reaches_perm_from_2nd
          · refine bytes_merge_ok_zero_at_164 mZero vtEmpty fnDropEmpty hvt_empty
              hfrom_empty hdrop_empty vecPtr bufPtrPtr slicePtr dataPtr
              (dataPtr + BitVec.ofNat 64 (bs.length - rest.length)) dq oldBs bs rest
              0 0 0 0 rb hsp (by simpa [mZero] using hsp224) rfl (Nat.zero_le _) (Nat.zero_le _)
              hpl hcode (bmSavedRegs_step hs) hlen0 rfl rfl rfl
          · dsimp only [BytesMergeSavedArea, mZero, DeserHeap0]
            simp only [prostBytesMergeSubStack_deser_eq,
              PoolAlloc5c1.mkDeserPoolIface_block, PoolAlloc5c1.mkDeserPoolIface_heap]
            exact Entails.trans (by sep_frame; exact Entails.rfl)
              (Entails.trans (sepConj_mono_left _ hpack_cur) (by sep_perm))
        · exfalso
          simp only [beq_eq_false_iff_ne, ne_eq] at hcbz0
          exact hcbz0 hlen0
      · have hwOut := protocolExtWire_deser hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
          gid0 ma0 m0 paFloor saFloor 0 0
          (remPhys - bytesValPoolPhys len.toNat)
          (remSlots6400 - 100 * bytesValPoolSlots64 len.toNat)
          hwireBase hwireMod hwireCtx hpl.runtime hrt hm
        obtain ⟨_, _, vtEven, fnDropEven, _, hvt_even, _, hfrom_even, _, hdrop_even⟩ :=
          hwOut.bytes_empty_and_even
        apply reaches_perm_from_2nd
        · exact bytes_merge_pool_ok_pos_at_130 hplM muslDeps auxvPtr pairs randPtr rand16
            secureByte γ vecPtr bufPtrPtr slicePtr dataPtr
            (dataPtr + BitVec.ofNat 64 (bs.length - rest.length)) len dq oldBs bs rest
            (bs.length - rest.length) gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
            vtEven fnDropEven hvt_even hfrom_even hdrop_even
            rb hsp hsp224 hlen0 hlen_le hk_le hrest_drop rfl hbs_cap hdata_bd
            hpa_in hsa_in hpl hcode halloc hrt hm (bmSavedRegs_step hs) rfl rfl rfl
        · dsimp only [BytesMergeSavedArea]
          exact Entails.trans (by sep_frame; exact Entails.rfl)
            (Entails.trans (sepConj_mono_left _ hpack_cur) (by sep_perm))
    · exfalso
      have hb63 : len.getLsbD 63 = false := len_bit63_false (by omega)
      rw [hb63] at htbz_63
      cases htbz_63
  · have hlen_gt : rest.length < len.toNat := by
      have hnot : ¬ (len ≤ BitVec.ofNat 64 rest.length) := by simpa using hbhs_len
      rw [BitVec.le_def, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : rest.length < 2 ^ 64)] at hnot
      omega
    rw [mergeBytes_of_underflow hdec_res hlen_gt]
    let mErr := mkDeserPoolIface hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
      gid0 ma0 m0 paFloor saFloor 1200000 36 remPhys remSlots6400
    have hwErr := protocolExtWire_deser hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
      gid0 ma0 m0 paFloor saFloor 1200000 36 remPhys remSlots6400
      hwireBase hwireMod hwireCtx hpl.runtime hrt hm
    obtain ⟨hm72_p, hm72_s⟩ := mallocPhysCost_72_le
    have hu160 : ptsToUninit (rb.sp - 224#64) 160 =
        ptsToUninit ((rb.sp - 224#64) + 0#64) (160 - 0) := by rw [BitVec.add_zero]
    rw [hu160,
      uninit_split_at (rb.sp - 224#64) 0 8 160 (by omega) (by omega),
      uninit_split_at (rb.sp - 224#64) 8 8 160 (by omega) (by omega),
      uninit_split_at (rb.sp - 224#64) 16 40 160 (by omega) (by omega),
      BitVec.add_zero, show BitVec.ofNat 64 (16 + 40) = 56#64 from rfl]
    sym_steps to 0x0f8
    sym_bind_regs rErr
    refine reaches_materialize_from_2nd (rb.sp - 224#64 + 16#64) 40
      (by sep_frame; exact Entails.rfl) fun pad40 hpad40 => ?_
    have hcomb := ptsTo_append_at (rb.sp - 224#64 + 8#64)
      (leBytes64 0x8000000000000007#64) pad40 (by simp [leBytes64, hpad40])
    have h8_8 : (rb.sp - 224#64 + 8#64) + BitVec.ofNat 64 (leBytes64 0x8000000000000007#64).length =
        rb.sp - 224#64 + 16#64 := by
      have hl : (leBytes64 0x8000000000000007#64).length = 8 := by simp [leBytes64]
      rw [hl]; change (rb.sp - 224#64 + 8#64) + 8#64 = _; rw [BitVec.add_assoc]; rfl
    rw [h8_8] at hcomb
    have herr_base := bytes_merge_err_from_at_f8 mErr vecPtr bufPtrPtr slicePtr dataPtr
      (dataPtr + BitVec.ofNat 64 (bs.length - rest.length))
      (BitVec.ofNat 64 rest.length) dq oldBs bs
      (leBytes64 0x8000000000000007#64 ++ pad40)
      1200000 36 0 0 rb hsp (by simpa [mErr] using hsp224) hcode hvfc hwErr
      (by simp [leBytes64, hpad40])
      (prostKindNonOwning_of_word pad40 hpad40 (k := 7) (by decide) rfl)
      hm72_p hm72_s (Nat.zero_le _) (Nat.zero_le _) (bmSavedRegs_step (rNext := rErr) hs)
    apply reaches_perm_from_2nd
    · refine Reaches.conseq Entails.rfl (fun _ => ?_) herr_base
      dsimp only [mErr]; simp only [prostBytesMergeSubStack_deser_eq]
      refine sepConj_mono_right _ (sepExists_mono fun rb' => ?_)
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
      refine sepExists_elim fun paOut => sepExists_elim fun saOut =>
        pure_sepConj_elim_left fun _ => ?_
      have herr := deserPoolHeap_to_err γ pl (gid0 := gid0) (ma0 := ma0) (m0 := m0)
        (paFloor := paFloor) (saFloor := saFloor) (bPhys := 1200000) (bSlots := 36)
        (maxBP := 1200000) (maxBS := 36) (remPhys := remPhys) (remSlots6400 := remSlots6400)
        (pa := paOut) (sa := saOut) (Nat.le_refl _) (Nat.le_refl _)
      simp only [PoolAlloc5c1.mkDeserPoolIface_block, PoolAlloc5c1.mkDeserPoolIface_heap]
      sep_rw [herr]; sep_perm
    · dsimp only [BytesMergeSavedArea, mErr]
      simp only [prostBytesMergeSubStack_deser_eq, PoolAlloc5c1.mkDeserPoolIface_block,
        PoolAlloc5c1.mkDeserPoolIface_heap]
      refine Entails.trans (show _ ⊢
        (ptsTo (rb.sp - 224#64 + 8#64) .full (leBytes64 0x8000000000000007#64) ∗
          ptsTo (rb.sp - 224#64 + 16#64) .full pad40) ∗ _ by sep_frame; exact Entails.rfl) ?_
      rw [hcomb]; sep_perm

end LibsignalBinary.Proofs.Protocol.PoolAlloc5c3a
