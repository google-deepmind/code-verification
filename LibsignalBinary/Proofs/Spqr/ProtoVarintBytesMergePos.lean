/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.Common.AllocIfaceDefs
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoVarintBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoVarintBytesMergeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base
import LibsignalBinary.Proofs.Spqr.RawVecBase
import LibsignalBinary.Proofs.Spqr.ProtoVarint
import LibsignalBinary.Proofs.Spqr.ProtoVarintBytes
import LibsignalBinary.Proofs.Spqr.ProtoVarintDecBase

/-!
# SPQR v1.6.0 `prost::encoding::bytes::merge` Positive-Length Path (`ProtoVarintBytesMergePos`)

Proves the positive-length (`1 ≤ len.toNat ≤ rest.length`) execution path `+0xac..+0x280` of
`prost::encoding::bytes::merge<Vec<u8>, &[u8]>`, factored into four compact basic-block stage
theorems (`+0x230`, `+0x1f4`, `+0x154`, `+0xac`) for `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoVarintBytesMergePos

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk MachineRegs CalleeSavedPreserved SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU64 ptsToUninit StackBelow regsOwn Reaches
  sepConj_mono_left sepConj_mono_right sepExists_intro
  pure_sepConj_intro_left ptsTo_append ptsTo_uninit_of_full bupd_frame_l bupd_frame_r
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost freePhysRefund)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (
  rustAllocSym rustNoAllocShimSym rustNoAllocShimSpec
)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (unifiedRdlAllocSpec)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrByteVecOwn)
open LibsignalBinary.Proofs.Spqr.RawVecBase (spqrDoReserveAtom)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstBufCursorOwn)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (
  bytesMergeAtom bytesMergeOffs veneersNone ProtoEncodePlacement ProtoVarintCodeCtx
  veneer_none_of_all bv_add_ofNat_assoc uninit_split_at
)
open LibsignalBinary.Proofs.Spqr.ProtoVarint (reaches_perm_from_2nd)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBytes (pack_byteVecOwn)
open LibsignalBinary.Proofs.Spqr.ProtoVarintDecBase (ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBytesMergeBase (
  ctx_code_bytes_merge bytesMut_data_props csel_min_eq_left csel_zero_min_eq_zero
  even_ptr_lsb_false sp_off_eq sp_sub224_bound
  BytesMergeSavedRegs bmSavedRegs_step bmSavedRegs_after_call BytesMergeSavedArea
  reaches_with_vtable_slot_raw reaches_drop_vtable_slot BytesFromVecCodeDepsU
  bm_scratch_split bm_reaches_forget_scratch reaches_forget_pair_u64
  reaches_prep_vec88 reaches_pair_u64 reaches_set_x23 reaches_clear_old_vec
)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (
  MaybeZeroCapByteVecOwn maybeZeroCapByteVec_open SpqrBytesFromVecDepsU
  spqrVecU8ReserveUnifiedSpec
)

/-! ## 1. Pure Slice-Splitting, Cursor Packing, & `UBFM` Helpers -/

private def callRetRegs {r0 r1 : MachineRegs} (_ : CalleeSavedPreserved r0 r1) : MachineRegs := r1

theorem ubfm_lsr5_eq (d : BitVec 64) :
    (if (BitfieldOp.UBFM == BitfieldOp.UBFM) = true then d >>> 5
     else if (BitfieldOp.UBFM == BitfieldOp.SBFM) = true then d.sshiftRight 5
     else d &&& BitVec.ofNat 64 (Nat.shiftLeft 1 59 - 1)) = d >>> 5 := by
  have h : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := by decide
  simp only [h, ↓reduceIte]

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

theorem reaches_split_pair_u64 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {r : MachineRegs} {rest F : SepProp}
    (p a b : BitVec 64) {p8 : BitVec 64} {post : BitVec 64 → SepProp} (hp8 : p + 8#64 = p8)
    (hextract : rest ⊢ ptsTo p .full (leBytes64 a ++ leBytes64 b) ∗ F)
    (hk : Reaches onExit pc (ctx ∗ regsOwn r ∗ ((ptsToU64 p .full a ∗ ptsToU64 p8 .full b) ∗ F)) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post := by
  refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ hextract)) ?_
  rw [ptsToU64_pair_eq p a b, hp8]; exact hk

theorem ptsTo_split_rest_take (dataPtr : BitVec 64) (dq : Dfrac)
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

theorem pack_prostBufCursor_drop (bufPtrPtr slicePtr dataPtr restPtr len : BitVec 64)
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

theorem reserve_empty_tail_eq (block : BitVec 64 → Nat → SepProp)
    (oldPtr : BitVec 64) (oldCap : Nat) :
    (if oldCap = 0 then emp else ptsToUninit oldPtr oldCap ∗ block oldPtr oldCap) =
    (if oldCap = 0 then emp
     else ptsTo oldPtr .full ([] : List (BitVec 8)) ∗
       ptsToUninit oldPtr (oldCap - 0) ∗ block oldPtr oldCap) := by
  by_cases hc0 : oldCap = 0
  · simp [hc0]
  · simp only [hc0, ↓reduceIte, Nat.sub_zero]
    rw [AtomSep.ptsTo_nil oldPtr .full]; apply Entails.antisymm <;> sep_perm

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
    SpqrByteVecOwn block vecPtr .full (rest.take len.toNat) := by
  have htk : (rest.take len.toNat).length = len.toNat := List.length_take_of_le hlen_le
  have h0 : 0 + len.toNat = (rest.take len.toNat).length := by omega
  have hl : leBytes64 len = leBytes64 (BitVec.ofNat 64 (rest.take len.toNat).length) := by
    rw [htk]; simp
  rw [h0, hl]
  have hpack := pack_byteVecOwn block vecPtr dstPtr dstCap (rest.take len.toNat)
    hpos hvec24 (by omega) hdst63 hdstNe hdstBd
  dsimp only [ptsToU64] at hpack
  exact hpack

@[expose] def BytesMergeOkPost
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (vecPtr bufPtrPtr slicePtr dataPtr len : BitVec 64)
    (dq : Dfrac) (bs rest : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed subStack : Nat) (rb : MachineRegs) :
    BitVec 64 → SepProp := fun pc' =>
  ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb',
    ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp (224 + subStack) ∗
    (∃ₛ physAfter slotsAfter : Nat,
      ⌜rb'.x0 = 0#64 ∧
        physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      SpqrByteVecOwn block vecPtr .full (rest.take len.toNat) ∗
      ProstBufCursorOwn bufPtrPtr slicePtr
        (dataPtr + BitVec.ofNat 64 (bs.length - (rest.drop len.toNat).length))
        (rest.drop len.toNat) ∗
      ptsTo dataPtr dq bs ∗ heap physAfter slotsAfter)

/-! ## 2. Stage 1 (`+0x230..+0x280`): Final `memcpy` to `Vec<u8>` & `PROMOTABLE_EVEN_VTABLE.drop` -/

private theorem bytes_merge_copy_out_at_230 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {r3 : MachineRegs}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (freeRefund : Nat → Nat)
    (vtEmpty fnDropEmpty vtEven fnDropEven : BitVec 64)
    (fromStackNeed dropStackNeed : Nat)
    (deps : BytesFromVecCodeDepsU onExit pl ctx heap block freeRefund
      vtEmpty fnDropEmpty vtEven fnDropEven fromStackNeed dropStackNeed)
    (vecPtr bufPtrPtr slicePtr dataPtr allocPtr dstPtr len : BitVec 64)
    (dq : Dfrac) (bs rest : List (BitVec 8))
    (dstCap paCur saCur physAvail slotsAvail physNeed slotsNeed subStack : Nat)
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0)
    (hsp224 : 224 + subStack ≤ rb.sp.toNat) (hdrop_stack : dropStackNeed ≤ subStack)
    (hlen_ne : len ≠ 0#64) (hlen_le : len.toNat ≤ rest.length) (hr62 : rest.length < 2 ^ 62)
    (hvec24 : vecPtr.toNat + 24 ≤ 2 ^ 64) (hdst_ge : len.toNat ≤ dstCap) (hdst63 : dstCap < 2 ^ 63)
    (hdstNe : dstPtr ≠ 0#64) (hdstBd : dstPtr.toNat + dstCap ≤ 2 ^ 64)
    (hallocNe : allocPtr ≠ 0#64) (hallocEven : allocPtr.getLsbD 0 = false)
    (hallocBd : allocPtr.toNat + len.toNat ≤ 2 ^ 64)
    (hpa_ok : physAvail - physNeed ≤ paCur + freeRefund len.toNat) (hsa_ok : slotsAvail - slotsNeed ≤ saCur)
    (hcode : ctx ⊢ CodeAtomLoaded bytesMergeAtom pl)
    (hven : veneersNone pl bytesMergeAtom.id bytesMergeOffs = true)
    (hmemcpy : ∀ (dqSrc : Dfrac) (srcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dqSrc srcBs))
    (hs : BytesMergeSavedRegs rb r3) (hx19 : r3.x19 = vecPtr) (hx20 : r3.x20 = len)
    (hx21 : r3.x21 = allocPtr) (hx22 : r3.x22 = allocPtr ||| 1#64) (hx23 : r3.x23 = 0#64) (hx24 : r3.x24 = vtEven) :
    Reaches onExit (pl.atomAddr bytesMergeAtom.id + 0x230#64)
      (ctx ∗ regsOwn r3 ∗ BytesMergeSavedArea rb subStack ∗ ptsToUninit (rb.sp - 224#64) 56 ∗
        ptsToUninit (rb.sp - 224#64 + 56#64) 16 ∗ ptsToUninit (rb.sp - 224#64 + 72#64) 16 ∗
        ptsToU64 (rb.sp - 224#64 + 88#64) .full len ∗ ptsToU64 (rb.sp - 224#64 + 96#64) .full allocPtr ∗
        ptsToU64 (rb.sp - 224#64 + 104#64) .full len ∗
        ptsTo (rb.sp - 224#64 + 112#64) .full (leBytes64 vtEven ++ leBytes64 allocPtr) ∗
        ptsToU64 (rb.sp - 224#64 + 128#64) .full len ∗ ptsToU64 (rb.sp - 224#64 + 136#64) .full (allocPtr ||| 1#64) ∗
        ptsTo (rb.sp - 224#64 + 144#64) .full (leBytes64 0#64) ∗ ptsToUninit (rb.sp - 224#64 + 152#64) 8 ∗
        ptsToU64 vecPtr .full (BitVec.ofNat 64 dstCap) ∗
        ptsToU64 (vecPtr + 8#64) .full dstPtr ∗ ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
        ptsToUninit dstPtr dstCap ∗ block dstPtr dstCap ∗
        ptsTo allocPtr .full (rest.take len.toNat) ∗ block allocPtr len.toNat ∗
        ProstBufCursorOwn bufPtrPtr slicePtr
          (dataPtr + BitVec.ofNat 64 (bs.length - (rest.drop len.toNat).length))
          (rest.drop len.toNat) ∗
        ptsTo dataPtr dq bs ∗ heap paCur saCur)
      (BytesMergeOkPost heap block vecPtr bufPtrPtr slicePtr dataPtr len dq bs rest
        physAvail slotsAvail physNeed slotsNeed subStack rb) := by
  have hv244 := veneer_none_of_all hven (off := 0x244)
  have hsp0_224 : (rb.sp - 224#64).toNat + 224 ≤ 2 ^ 64 := sp_sub224_bound hsp224
  have hlen_pos : 1 ≤ len.toNat := by
    by_contra h0; apply hlen_ne; apply BitVec.eq_of_toNat_eq; change len.toNat = 0; omega
  have hlen63 : len.toNat < 2 ^ 63 := by omega
  have htk_len : (rest.take len.toNat).length = len.toNat := List.length_take_of_le hlen_le
  have hlen_bv : BitVec.ofNat 64 len.toNat = len := by simp
  rcases sp_off_eq (rb.sp - 224#64) with ⟨_, _, _, _, _, _, _h88_8, _, _, _, _⟩
  dsimp only [BytesMergeSavedArea]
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
    rw [hd0, uninit_split_at dstPtr 0 len.toNat dstCap (by omega) hdstBd]
    have hd0z : dstPtr + 0#64 = dstPtr := BitVec.add_zero dstPtr
    rw [hd0z]
    sym_steps
    have hm_out := hmemcpy .full (rest.take len.toNat)
    have hpure_mout :
        (rest.take len.toNat).length = len.toNat ∧
        dstPtr.toNat + len.toNat ≤ 2 ^ 64 ∧
        allocPtr.toNat + len.toNat ≤ 2 ^ 64 := ⟨htk_len, by omega, hallocBd⟩
    sym_call hm_out
    have hcs_m : CalleeSavedPreserved _ _ := ‹_›
    have hs_m := bmSavedRegs_after_call hs hcs_m
    sym_open_inv as ⟨_⟩
    sym_steps to 0x254
    refine reaches_forget_ptsTo_keep_front allocPtr (rest.take len.toNat) len.toNat htk_len
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_with_vtable_slot_raw deps.vt_even_slot ?_
    sym_steps
    apply reaches_drop_vtable_slot
    have hdrop_call := deps.drop_even_ok allocPtr len.toNat paCur saCur
    have hpure_drop :
        allocPtr ||| 1#64 = allocPtr ||| 1#64 ∧
        allocPtr + len = allocPtr + BitVec.ofNat 64 len.toNat ∧
        (0#64 : BitVec 64) = 0#64 ∧
        allocPtr.getLsbD 0 = false ∧ allocPtr ≠ 0#64 ∧
        1 ≤ len.toNat ∧ len.toNat < 2 ^ 63 ∧ allocPtr.toNat + len.toNat ≤ 2 ^ 64 := by
      rw [hlen_bv]; exact ⟨rfl, rfl, rfl, hallocEven, hallocNe, hlen_pos, hlen63, hallocBd⟩
    sym_call hdrop_call
    have hcs_drop : CalleeSavedPreserved _ _ := ‹_›
    have hs_drop := bmSavedRegs_after_call hs_m hcs_drop
    sym_steps
    refine reaches_pair_u64 (rb.sp - 224#64 + 88#64) len allocPtr _h88_8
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
    have hcs_fields := hs_drop.2.2; cases hcs_fields
    unfold BytesMergeOkPost; sym_stack_free; sym_ret
    refine Entails.trans ?_ (AtomSep.bupd_intro _)
    refine Entails.trans ?_ (sepExists_intro _ (paCur + freeRefund len.toNat))
    refine Entails.trans ?_ (sepExists_intro _ saCur)
    refine pure_sepConj_intro_left ⟨trivial, hpa_ok, hsa_ok⟩ ?_
    refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
    refine Entails.trans (show _ ⊢
        (ptsTo vecPtr .full (leBytes64 (BitVec.ofNat 64 dstCap)) ∗
          ptsTo (vecPtr + 8#64) .full (leBytes64 dstPtr) ∗
          ptsTo (vecPtr + 16#64) .full (leBytes64 len) ∗
          ptsTo dstPtr .full (rest.take len.toNat) ∗
          ptsToUninit (dstPtr + BitVec.ofNat 64 (0 + len.toNat)) (dstCap - (0 + len.toNat)) ∗
          block dstPtr dstCap) ∗
        (ProstBufCursorOwn bufPtrPtr slicePtr
          (dataPtr + BitVec.ofNat 64 (bs.length - (rest.drop len.toNat).length))
          (rest.drop len.toNat) ∗
          ptsTo dataPtr dq bs ∗
          heap (paCur + freeRefund len.toNat) saCur) by sep_perm) ?_
    exact sepConj_mono_left _ (pack_copied_vec block vecPtr dstPtr len dstCap rest
      (by omega) hvec24 hlen_le hdst_ge hdst63 hdstNe hdstBd)

/-! ## 3. Stage 2 (`+0x1f4..+0x280`): `Vec<u8>::clear` + Conditional `do_reserve_and_handle` -/

private theorem bytes_merge_vec_append_at_1f4 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {r2 : MachineRegs}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (freeRefund : Nat → Nat)
    (fresh : Bool) (vtEmpty fnDropEmpty vtEven fnDropEven : BitVec 64)
    (fromStackNeed dropStackNeed resPhys resSlots resStack : Nat)
    (deps : BytesFromVecCodeDepsU onExit pl ctx heap block freeRefund
      vtEmpty fnDropEmpty vtEven fnDropEven fromStackNeed dropStackNeed)
    (vecPtr bufPtrPtr slicePtr dataPtr allocPtr len : BitVec 64)
    (dq : Dfrac) (oldBs bs rest : List (BitVec 8))
    (paCur saCur physAvail slotsAvail physNeed slotsNeed subStack : Nat)
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0)
    (hsp224 : 224 + subStack ≤ rb.sp.toNat)
    (hdrop_stack : dropStackNeed ≤ subStack) (hres_stack : resStack ≤ subStack)
    (hlen_ne : len ≠ 0#64) (hlen_le : len.toNat ≤ rest.length)
    (hr_le : rest.length ≤ bs.length) (hbs62 : bs.length < 2 ^ 62)
    (hallocNe : allocPtr ≠ 0#64) (hallocEven : allocPtr.getLsbD 0 = false)
    (hallocBd : allocPtr.toNat + len.toNat ≤ 2 ^ 64)
    (hpa_res : resPhys ≤ paCur) (hsa_res : resSlots ≤ saCur)
    (hpa_rem : physAvail - physNeed ≤ paCur - resPhys)
    (hsa_rem : slotsAvail - slotsNeed ≤ saCur - resSlots)
    (hcode : ctx ⊢ CodeAtomLoaded bytesMergeAtom pl)
    (hven : veneersNone pl bytesMergeAtom.id bytesMergeOffs = true)
    (hreserve : ∀ (oldPtr : BitVec 64) (oldCap : Nat),
      (fresh = true → oldCap = 0) → oldCap < len.toNat →
      AbiCallOk onExit (pl.atomAddr spqrDoReserveAtom.id) ctx
        (spqrVecU8ReserveUnifiedSpec heap block vecPtr oldPtr oldCap len.toNat
          paCur saCur resPhys resSlots resStack))
    (hmemcpy : ∀ (dqSrc : Dfrac) (srcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dqSrc srcBs))
    (hs : BytesMergeSavedRegs rb r2)
    (hx19 : r2.x19 = vecPtr) (hx23 : r2.x23 = 0#64) :
    Reaches onExit (pl.atomAddr bytesMergeAtom.id + 0x1f4#64)
      (ctx ∗ regsOwn r2 ∗ BytesMergeSavedArea rb subStack ∗ ptsToUninit (rb.sp - 224#64) 56 ∗
        ptsToUninit (rb.sp - 224#64 + 56#64) 16 ∗ ptsToUninit (rb.sp - 224#64 + 72#64) 16 ∗
        ptsToU64 (rb.sp - 224#64 + 88#64) .full len ∗ ptsToU64 (rb.sp - 224#64 + 96#64) .full allocPtr ∗
        ptsToU64 (rb.sp - 224#64 + 104#64) .full len ∗
        ptsTo (rb.sp - 224#64 + 112#64) .full (leBytes64 vtEven ++ leBytes64 allocPtr) ∗
        ptsToU64 (rb.sp - 224#64 + 128#64) .full len ∗ ptsToU64 (rb.sp - 224#64 + 136#64) .full (allocPtr ||| 1#64) ∗
        ptsToUninit (rb.sp - 224#64 + 144#64) 8 ∗ ptsToUninit (rb.sp - 224#64 + 152#64) 8 ∗
        MaybeZeroCapByteVecOwn fresh block vecPtr oldBs ∗
        ptsTo allocPtr .full (rest.take len.toNat) ∗ block allocPtr len.toNat ∗
        ProstBufCursorOwn bufPtrPtr slicePtr
          (dataPtr + BitVec.ofNat 64 (bs.length - (rest.drop len.toNat).length)) (rest.drop len.toNat) ∗
        ptsTo dataPtr dq bs ∗ heap paCur saCur)
      (BytesMergeOkPost heap block vecPtr bufPtrPtr slicePtr dataPtr len dq bs rest
        physAvail slotsAvail physNeed slotsNeed subStack rb) := by
  have hv2b0 := veneer_none_of_all hven (off := 0x2b0)
  have hsp0_224 : (rb.sp - 224#64).toNat + 224 ≤ 2 ^ 64 := sp_sub224_bound hsp224
  have hlen_pos : 1 ≤ len.toNat := by
    by_contra h0; apply hlen_ne; apply BitVec.eq_of_toNat_eq; change len.toNat = 0; omega
  have hlen_bv : BitVec.ofNat 64 len.toNat = len := by simp
  dsimp only [BytesMergeSavedArea]
  have hsp_r := hs.1; have hx29_r := hs.2.1
  conv => arg 3; arg 2; arg 1; rw [show r2 = { r2 with
      x19 := vecPtr, x23 := 0#64,
      x29 := (rb.sp - 224#64) + 160#64, sp := rb.sp - 224#64 } by
    cases r2; dsimp at hx19 hx23 hsp_r hx29_r; subst hx19 hx23 hsp_r hx29_r; rfl]
  sep_rw [maybeZeroCapByteVec_open fresh block vecPtr oldBs]
  sym_open_inv as ⟨oldCap, oldPtr, hfr_cap, hvec24, hold_le, hold63, holdNe, holdBd⟩
  sym_steps; sym_branch hblo_dead
  · exfalso; simp [BitVec.not_lt_zero] at hblo_dead
  · sym_steps
    refine reaches_clear_old_vec block oldPtr oldCap oldBs hold_le holdBd
      (by sep_frame; exact Entails.rfl) ?_
    sym_branch hbhi_cap
    · have hold_lt : oldCap < len.toNat := by
        have h1 : BitVec.ofNat 64 oldCap < len := by simpa using hbhi_cap
        rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : oldCap < 2 ^ 64)] at h1
        exact h1
      sym_steps
      have hres := hreserve oldPtr oldCap hfr_cap hold_lt
      have hpure_res :
          vecPtr = vecPtr ∧ vecPtr.toNat + 16 ≤ 2 ^ 64 ∧
          (0#64 : BitVec 64) = 0#64 ∧ len = BitVec.ofNat 64 len.toNat ∧
          BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 ∧
          BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 ∧
          oldCap < 2 ^ 63 ∧ oldPtr ≠ 0#64 ∧ oldCap < len.toNat ∧
          resPhys ≤ paCur ∧ resSlots ≤ saCur := by
        rw [hlen_bv]
        exact ⟨rfl, by omega, rfl, rfl, rfl, rfl, hold63, holdNe, hold_lt, hpa_res, hsa_res⟩
      sym_call hres
      have hcs_res : CalleeSavedPreserved _ _ := ‹_›
      have hs_res := bmSavedRegs_after_call hs hcs_res
      sym_open_inv as ⟨newCap, newPtr, pa', sa', hnew_ge, hnew63, hnewNe, hnewBd, hpa', hsa'⟩
      sym_steps; sym_branch hbls_new
      · apply reaches_perm_from_2nd
        · exact bytes_merge_copy_out_at_230 heap block freeRefund vtEmpty fnDropEmpty vtEven fnDropEven
            fromStackNeed dropStackNeed deps vecPtr bufPtrPtr slicePtr dataPtr allocPtr newPtr len
            dq bs rest newCap pa' sa' physAvail slotsAvail physNeed slotsNeed subStack
            rb hsp hsp224 hdrop_stack hlen_ne hlen_le (by omega) hvec24
            (by omega) hnew63 hnewNe hnewBd hallocNe hallocEven hallocBd
            (by omega) (by omega) hcode hven hmemcpy (bmSavedRegs_step hs_res)
            rfl (by simp) (by simp) rfl rfl rfl
        · dsimp only [BytesMergeSavedArea]; sep_perm
      · exfalso
        have hnot : ¬ (len ≤ BitVec.ofNat 64 newCap - 0#64) := by simpa using hbls_new
        apply hnot
        rw [BitVec.sub_zero, BitVec.le_def, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : newCap < 2 ^ 64)]; omega
    · have hold_ge : len.toNat ≤ oldCap := by
        have h1 : ¬ (BitVec.ofNat 64 oldCap < len) := by simpa using hbhi_cap
        rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : oldCap < 2 ^ 64)] at h1
        omega
      have hc0 : oldCap ≠ 0 := by omega
      simp only [hc0, ↓reduceIte]
      sym_steps to 0x230
      apply reaches_perm_from_2nd
      · exact bytes_merge_copy_out_at_230 heap block freeRefund vtEmpty fnDropEmpty vtEven fnDropEven
          fromStackNeed dropStackNeed deps vecPtr bufPtrPtr slicePtr dataPtr allocPtr oldPtr len
          dq bs rest oldCap paCur saCur physAvail slotsAvail physNeed slotsNeed subStack
          rb hsp hsp224 hdrop_stack hlen_ne hlen_le (by omega) hvec24
          hold_ge hold63 holdNe holdBd hallocNe hallocEven hallocBd
          (by omega) (by omega) hcode hven hmemcpy (bmSavedRegs_step hs)
          rfl (by simp) (by simp) rfl rfl rfl
      · dsimp only [BytesMergeSavedArea]; sep_perm

/-! ## 4. Stage 3 (`+0x154..+0x1f4`) & Stage 4 (`+0xac..+0x154`): `BytesMut` Copy-In & Alloc -/

private theorem bytes_merge_copy_in_at_154 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {r1 : MachineRegs}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (freeRefund : Nat → Nat)
    (fresh : Bool) (vtEmpty fnDropEmpty vtEven fnDropEven : BitVec 64)
    (fromStackNeed dropStackNeed resPhys resSlots resStack : Nat)
    (deps : BytesFromVecCodeDepsU onExit pl ctx heap block freeRefund
      vtEmpty fnDropEmpty vtEven fnDropEven fromStackNeed dropStackNeed)
    (vecPtr bufPtrPtr slicePtr dataPtr restPtr allocPtr len dWord : BitVec 64)
    (dq : Dfrac) (oldBs bs rest : List (BitVec 8))
    (k paCur saCur physAvail slotsAvail physNeed slotsNeed subStack : Nat)
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0)
    (hsp224 : 224 + subStack ≤ rb.sp.toNat)
    (hfrom_stack : fromStackNeed ≤ subStack) (hdrop_stack : dropStackNeed ≤ subStack)
    (hres_stack : resStack ≤ subStack)
    (hlen_ne : len ≠ 0#64) (hlen_le : len.toNat ≤ rest.length)
    (hk_le : k ≤ bs.length) (hrest_drop : rest = bs.drop k)
    (hrest_ptr : restPtr = dataPtr + BitVec.ofNat 64 k)
    (hbpp_bd : bufPtrPtr.toNat + 8 ≤ 2 ^ 64) (hsl_bd : slicePtr.toNat + 16 ≤ 2 ^ 64)
    (hbs62 : bs.length < 2 ^ 62) (hdata_bd : dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hallocNe : allocPtr ≠ 0#64) (hallocEven : allocPtr.getLsbD 0 = false)
    (hallocBd : allocPtr.toNat + len.toNat ≤ 2 ^ 64)
    (hd_lsb : (dWord.truncate 32).getLsbD 0 = true) (hd_shr : dWord >>> 5 = 0#64)
    (hpa_res : resPhys ≤ paCur) (hsa_res : resSlots ≤ saCur)
    (hpa_rem : physAvail - physNeed ≤ paCur - resPhys)
    (hsa_rem : slotsAvail - slotsNeed ≤ saCur - resSlots)
    (hcode : ctx ⊢ CodeAtomLoaded bytesMergeAtom pl)
    (hven : veneersNone pl bytesMergeAtom.id bytesMergeOffs = true)
    (hreserve : ∀ (oldPtr : BitVec 64) (oldCap : Nat),
      (fresh = true → oldCap = 0) → oldCap < len.toNat →
      AbiCallOk onExit (pl.atomAddr spqrDoReserveAtom.id) ctx
        (spqrVecU8ReserveUnifiedSpec heap block vecPtr oldPtr oldCap len.toNat
          paCur saCur resPhys resSlots resStack))
    (hmemcpy : ∀ (dqSrc : Dfrac) (srcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dqSrc srcBs))
    (hs : BytesMergeSavedRegs rb r1)
    (hx0 : r1.x0 = len) (hx19 : r1.x19 = vecPtr) (hx20 : r1.x20 = 0#64)
    (hx21 : r1.x21 = restPtr) (hx22 : r1.x22 = len) (hx23 : r1.x23 = len)
    (hx24 : r1.x24 = slicePtr) :
    Reaches onExit (pl.atomAddr bytesMergeAtom.id + 0x154#64)
      (ctx ∗ regsOwn r1 ∗ BytesMergeSavedArea rb subStack ∗
        ptsToUninit (rb.sp - 224#64) 56 ∗
        ptsTo (rb.sp - 224#64 + 56#64) .full (leBytes64 allocPtr ++ leBytes64 0#64) ∗
        ptsTo (rb.sp - 224#64 + 72#64) .full (leBytes64 len ++ leBytes64 dWord) ∗
        ptsToUninit (rb.sp - 224#64 + 88#64) 16 ∗ ptsToUninit (rb.sp - 224#64 + 104#64) 8 ∗
        ptsToUninit (rb.sp - 224#64 + 112#64) 32 ∗
        ptsToUninit (rb.sp - 224#64 + 144#64) 8 ∗ ptsToUninit (rb.sp - 224#64 + 152#64) 8 ∗
        MaybeZeroCapByteVecOwn fresh block vecPtr oldBs ∗
        ptsToUninit allocPtr len.toNat ∗ block allocPtr len.toNat ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToU64 slicePtr .full restPtr ∗
        ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 rest.length) ∗
        ptsTo dataPtr dq bs ∗ heap paCur saCur)
      (BytesMergeOkPost heap block vecPtr bufPtrPtr slicePtr dataPtr len dq bs rest
        physAvail slotsAvail physNeed slotsNeed subStack rb) := by
  have hv164 := veneer_none_of_all hven (off := 0x164)
  have hv1f0 := veneer_none_of_all hven (off := 0x1f0)
  have hsp0_224 : (rb.sp - 224#64).toNat + 224 ≤ 2 ^ 64 := sp_sub224_bound hsp224
  have hk_sum : bs.length = k + rest.length := by
    conv => rhs; arg 1; rw [← List.length_take_of_le hk_le]
    rw [hrest_drop, ← List.length_append, List.take_append_drop]
  have hlen_pos : 1 ≤ len.toNat := by
    by_contra h0; apply hlen_ne; apply BitVec.eq_of_toNat_eq; change len.toNat = 0; omega
  have hr_le : rest.length ≤ bs.length := by omega
  have htk_len : (rest.take len.toNat).length = len.toNat := List.length_take_of_le hlen_le
  rcases sp_off_eq (rb.sp - 224#64) with
    ⟨_hoff72, _, _hoff48, _, _, _, _h88_8, h88_16, _h112_8, _, _⟩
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
  have hm_in := hmemcpy dq (rest.take len.toNat)
  have hpure_min :
      (rest.take len.toNat).length = len.toNat ∧
      (allocPtr + 0#64).toNat + len.toNat ≤ 2 ^ 64 ∧
      restPtr.toNat + len.toNat ≤ 2 ^ 64 := by
    have hrp : restPtr.toNat = dataPtr.toNat + k := by
      rw [hrest_ptr, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : dataPtr.toNat + k < 2 ^ 64)]
    rw [BitVec.add_zero]; exact ⟨htk_len, hallocBd, by omega⟩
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
        · sym_steps to 0x1a8
          refine reaches_pair_u64 slicePtr restPtr (BitVec.ofNat 64 rest.length) rfl
            (by sep_frame; exact Entails.rfl) ?_
          sym_steps; sym_branch hcbnz_ac
          · exfalso
            simp only [bne_iff_ne, ne_eq, decide_eq_true_eq, csel_zero_min_eq_zero] at hcbnz_ac
            exact hcbnz_ac trivial
          · sym_steps; sym_branch htbnz_b8
            · sym_steps to 0x1cc
              apply reaches_set_x23 0#64 hd_shr
              sym_steps to 0x1f0
              refine reaches_prep_vec88 (rb.sp - 224#64) (a' := len) (b' := allocPtr) (c' := len)
                (by sep_frame; exact Entails.rfl) (by simp) (by simp) (by simp) ?_
              rw [_h88_8, h88_16]
              have hsp88_bd : (rb.sp - 224#64 + 88#64).toNat + 24 ≤ 2 ^ 64 := by
                rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 88 < 2 ^ 64),
                  Nat.mod_eq_of_lt (by omega : (rb.sp - 224#64).toNat + 88 < 2 ^ 64)]; omega
              have hsp112_bd : (rb.sp - 224#64 + 112#64).toNat + 32 ≤ 2 ^ 64 := by
                rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 112 < 2 ^ 64),
                  Nat.mod_eq_of_lt (by omega : (rb.sp - 224#64).toNat + 112 < 2 ^ 64)]; omega
              have hcall_from := deps.from_even_ok (rb.sp - 224#64 + 88#64) allocPtr
                (rb.sp - 224#64 + 112#64) len
              have hpure_from :
                  ((rb.sp - 224#64) + 160#64) - 72#64 = rb.sp - 224#64 + 88#64 ∧
                  ((rb.sp - 224#64) + 160#64) - 48#64 = rb.sp - 224#64 + 112#64 ∧
                  len ≠ 0#64 ∧ allocPtr.getLsbD 0 = false ∧
                  (rb.sp - 224#64 + 88#64).toNat + 24 ≤ 2 ^ 64 ∧
                  (rb.sp - 224#64 + 112#64).toNat + 32 ≤ 2 ^ 64 :=
                ⟨_hoff72, _hoff48, hlen_ne, hallocEven, hsp88_bd, hsp112_bd⟩
              sym_call hcall_from
              have hcs_from : CalleeSavedPreserved _ _ := ‹_›
              have hs_from := bmSavedRegs_after_call hs_m hcs_from
              refine reaches_pair_u64 (rb.sp - 224#64 + 112#64) vtEven allocPtr _h112_8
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
              · exact bytes_merge_vec_append_at_1f4 heap block freeRefund fresh
                  vtEmpty fnDropEmpty vtEven fnDropEven
                  fromStackNeed dropStackNeed resPhys resSlots resStack deps
                  vecPtr bufPtrPtr slicePtr dataPtr allocPtr len dq oldBs bs rest
                  paCur saCur physAvail slotsAvail physNeed slotsNeed subStack rb
                  hsp hsp224 hdrop_stack hres_stack hlen_ne hlen_le hr_le hbs62
                  hallocNe hallocEven hallocBd hpa_res hsa_res hpa_rem hsa_rem
                  hcode hven hreserve hmemcpy hs_from rfl rfl
              · dsimp only [BytesMergeSavedArea]
                exact Entails.trans (by sep_frame; exact Entails.rfl)
                  (Entails.trans (sepConj_mono_left _ hpack_cur) (by sep_perm))
            · exfalso
              have hd0 : dWord.getLsbD 0 = true := by simpa using hd_lsb
              rw [hd0] at htbnz_b8; cases htbnz_b8

theorem bytes_merge_ok_pos_at_ac_of_code {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {r0 : MachineRegs}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots freeRefund : Nat → Nat) (fresh : Bool)
    (vtEmpty fnDropEmpty vtEven fnDropEven : BitVec 64)
    (fromStackNeed dropStackNeed allocStackNeed resPhys resSlots resStack : Nat)
    (deps : BytesFromVecCodeDepsU onExit pl ctx heap block freeRefund
      vtEmpty fnDropEmpty vtEven fnDropEven fromStackNeed dropStackNeed)
    (vecPtr bufPtrPtr slicePtr dataPtr restPtr len : BitVec 64)
    (dq : Dfrac) (oldBs bs rest : List (BitVec 8))
    (k pa sa physAvail slotsAvail physNeed slotsNeed subStack : Nat)
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0)
    (hsp224 : 224 + subStack ≤ rb.sp.toNat)
    (hfrom_stack : fromStackNeed ≤ subStack) (hdrop_stack : dropStackNeed ≤ subStack)
    (halloc_stack : allocStackNeed ≤ subStack) (hres_stack : resStack ≤ subStack)
    (hlen_ne : len ≠ 0#64) (hlen_le : len.toNat ≤ rest.length)
    (hk_le : k ≤ bs.length) (hrest_drop : rest = bs.drop k)
    (hrest_ptr : restPtr = dataPtr + BitVec.ofNat 64 k)
    (hbs62 : bs.length < 2 ^ 62) (hdata_bd : dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hlen_max : len.toNat ≤ maxReq)
    (hpa_2 : allocPhys len.toNat + resPhys ≤ pa) (hsa_2 : allocSlots len.toNat + resSlots ≤ sa)
    (hpa_rem : physAvail - physNeed ≤ pa - allocPhys len.toNat - resPhys)
    (hsa_rem : slotsAvail - slotsNeed ≤ sa - allocSlots len.toNat - resSlots)
    (hcode : ctx ⊢ CodeAtomLoaded bytesMergeAtom pl)
    (hven : veneersNone pl bytesMergeAtom.id bytesMergeOffs = true)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (unifiedRdlAllocSpec heap block maxReq allocPhys allocSlots pa sa allocStackNeed))
    (hreserve : ∀ (oldPtr : BitVec 64) (oldCap : Nat),
      (fresh = true → oldCap = 0) → oldCap < len.toNat →
      AbiCallOk onExit (pl.atomAddr spqrDoReserveAtom.id) ctx
        (spqrVecU8ReserveUnifiedSpec heap block vecPtr oldPtr oldCap len.toNat
          (pa - allocPhys len.toNat) (sa - allocSlots len.toNat) resPhys resSlots resStack))
    (hmemcpy : ∀ (dqSrc : Dfrac) (srcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dqSrc srcBs))
    (hs : BytesMergeSavedRegs rb r0)
    (hx0 : r0.x0 = len) (hx19 : r0.x19 = vecPtr) (hx24 : r0.x24 = slicePtr) :
    Reaches onExit (pl.atomAddr bytesMergeAtom.id + 0xac#64)
      (ctx ∗ regsOwn r0 ∗ BytesMergeSavedArea rb subStack ∗
        ptsToUninit (rb.sp - 224#64) 160 ∗ MaybeZeroCapByteVecOwn fresh block vecPtr oldBs ∗
        ProstBufCursorOwn bufPtrPtr slicePtr restPtr rest ∗ ptsTo dataPtr dq bs ∗ heap pa sa)
      (BytesMergeOkPost heap block vecPtr bufPtrPtr slicePtr dataPtr len dq bs rest
        physAvail slotsAvail physNeed slotsNeed subStack rb) := by
  have hvb4 := veneer_none_of_all hven (off := 0xb4)
  have hvc8 := veneer_none_of_all hven (off := 0xc8)
  have hsp0_224 : (rb.sp - 224#64).toNat + 224 ≤ 2 ^ 64 := sp_sub224_bound hsp224
  have hk_sum : bs.length = k + rest.length := by
    conv => rhs; arg 1; rw [← List.length_take_of_le hk_le]
    rw [hrest_drop, ← List.length_append, List.take_append_drop]
  have hlen_pos : 1 ≤ len.toNat := by
    by_contra h0; apply hlen_ne; apply BitVec.eq_of_toNat_eq; change len.toNat = 0; omega
  dsimp only [BytesMergeSavedArea]
  have hsp_r := hs.1; have hx29_r := hs.2.1
  conv => arg 3; arg 2; arg 1; rw [show r0 = { r0 with
      x0 := len, x19 := vecPtr, x24 := slicePtr,
      x29 := (rb.sp - 224#64) + 160#64, sp := rb.sp - 224#64 } by
    cases r0; dsimp at hx0 hx19 hx24 hsp_r hx29_r; subst hx0 hx19 hx24 hsp_r hx29_r; rfl]
  sym_branch hcbz_ac
  · exfalso; exact hlen_ne (eq_of_beq hcbz_ac)
  · sym_open_inv [ProstBufCursorOwn] as ⟨hbpp_bd, hsl_bd, _⟩
    sym_steps; sym_call hshim
    have hcs_s : CalleeSavedPreserved _ _ := ‹_›
    have hs_s := bmSavedRegs_after_call hs hcs_s
    sym_steps
    have hpure_alloc :
        1 ≤ len.toNat ∧ len.toNat ≤ maxReq ∧
        (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 ∧
        (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ len.toNat ∧
        allocPhys len.toNat ≤ pa ∧ allocSlots len.toNat ≤ sa := by
      have h1 : (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat = 1 := rfl
      rw [h1]; exact ⟨hlen_pos, hlen_max, by decide, hlen_pos, by omega, by omega⟩
    sym_call halloc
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
            · exact bytes_merge_copy_in_at_154 heap block freeRefund fresh
                vtEmpty fnDropEmpty vtEven fnDropEven
                fromStackNeed dropStackNeed resPhys resSlots resStack deps
                vecPtr bufPtrPtr slicePtr dataPtr restPtr (callRetRegs hcs_a).x0 len dExpr
                dq oldBs bs rest k (pa - allocPhys len.toNat) (sa - allocSlots len.toNat)
                physAvail slotsAvail physNeed slotsNeed subStack rb
                hsp hsp224 hfrom_stack hdrop_stack hres_stack hlen_ne hlen_le
                hk_le hrest_drop hrest_ptr hbpp_bd hsl_bd hbs62 hdata_bd
                hallocNe (even_ptr_lsb_false halloc16) hallocBd
                (by rw [hd_eq]; exact hd_props.1) (by rw [hd_eq]; exact hd_props.2)
                (by omega) (by omega) hpa_rem hsa_rem
                hcode hven hreserve hmemcpy (bmSavedRegs_step hs_a)
                rfl rfl rfl rfl rfl
                (by dsimp only []; simp only [decide_eq_true_eq]; exact csel_min_eq_left hlen_le (by omega))
                rfl
            · dsimp only [BytesMergeSavedArea, callRetRegs, dExpr, sub9, raw9]; sep_perm
          · exfalso
            have hnot : ¬ ((if decide (len < BitVec.ofNat 64 rest.length) = true
                then len else BitVec.ofNat 64 rest.length) ≤ len - 0#64) := by
              simpa using hbls_34
            apply hnot
            simp only [decide_eq_true_eq, BitVec.sub_zero]
            rw [csel_min_eq_left hlen_le (by omega)]; exact BitVec.le_refl len

theorem bytes_merge_ok_pos_at_ac {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {r0 : MachineRegs}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots freeRefund : Nat → Nat) (fresh : Bool)
    (vtEmpty fnDropEmpty vtEven fnDropEven : BitVec 64)
    (fromStackNeed dropStackNeed allocStackNeed resPhys resSlots resStack : Nat)
    (deps : SpqrBytesFromVecDepsU onExit pl ctx heap block freeRefund
      vtEmpty fnDropEmpty vtEven fnDropEven fromStackNeed dropStackNeed)
    (vecPtr bufPtrPtr slicePtr dataPtr restPtr len : BitVec 64)
    (dq : Dfrac) (oldBs bs rest : List (BitVec 8))
    (k pa sa physAvail slotsAvail physNeed slotsNeed subStack : Nat)
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0)
    (hsp224 : 224 + subStack ≤ rb.sp.toNat)
    (hfrom_stack : fromStackNeed ≤ subStack) (hdrop_stack : dropStackNeed ≤ subStack)
    (halloc_stack : allocStackNeed ≤ subStack) (hres_stack : resStack ≤ subStack)
    (hlen_ne : len ≠ 0#64) (hlen_le : len.toNat ≤ rest.length)
    (hk_le : k ≤ bs.length) (hrest_drop : rest = bs.drop k)
    (hrest_ptr : restPtr = dataPtr + BitVec.ofNat 64 k)
    (hbs62 : bs.length < 2 ^ 62) (hdata_bd : dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hlen_max : len.toNat ≤ maxReq)
    (hpa_2 : allocPhys len.toNat + resPhys ≤ pa) (hsa_2 : allocSlots len.toNat + resSlots ≤ sa)
    (hpa_rem : physAvail - physNeed ≤ pa - allocPhys len.toNat - resPhys)
    (hsa_rem : slotsAvail - slotsNeed ≤ sa - allocSlots len.toNat - resSlots)
    (hpl : ProtoEncodePlacement pl) (hctx : ctx ⊢ ProtoVarintCodeCtx pl)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (unifiedRdlAllocSpec heap block maxReq allocPhys allocSlots pa sa allocStackNeed))
    (hreserve : ∀ (oldPtr : BitVec 64) (oldCap : Nat),
      (fresh = true → oldCap = 0) → oldCap < len.toNat →
      AbiCallOk onExit (pl.atomAddr spqrDoReserveAtom.id) ctx
        (spqrVecU8ReserveUnifiedSpec heap block vecPtr oldPtr oldCap len.toNat
          (pa - allocPhys len.toNat) (sa - allocSlots len.toNat) resPhys resSlots resStack))
    (hmemcpy : ∀ (dqSrc : Dfrac) (srcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dqSrc srcBs))
    (hs : BytesMergeSavedRegs rb r0)
    (hx0 : r0.x0 = len) (hx19 : r0.x19 = vecPtr) (hx24 : r0.x24 = slicePtr) :
    Reaches onExit (pl.atomAddr bytesMergeAtom.id + 0xac#64)
      (ctx ∗ regsOwn r0 ∗ BytesMergeSavedArea rb subStack ∗
        ptsToUninit (rb.sp - 224#64) 160 ∗ MaybeZeroCapByteVecOwn fresh block vecPtr oldBs ∗
        ProstBufCursorOwn bufPtrPtr slicePtr restPtr rest ∗ ptsTo dataPtr dq bs ∗ heap pa sa)
      (BytesMergeOkPost heap block vecPtr bufPtrPtr slicePtr dataPtr len dq bs rest
        physAvail slotsAvail physNeed slotsNeed subStack rb) :=
  bytes_merge_ok_pos_at_ac_of_code heap block maxReq allocPhys allocSlots freeRefund fresh
    vtEmpty fnDropEmpty vtEven fnDropEven
    fromStackNeed dropStackNeed allocStackNeed resPhys resSlots resStack
    (BytesFromVecCodeDepsU.ofSpqrU deps)
    vecPtr bufPtrPtr slicePtr dataPtr restPtr len dq oldBs bs rest
    k pa sa physAvail slotsAvail physNeed slotsNeed subStack rb
    hsp hsp224 hfrom_stack hdrop_stack halloc_stack hres_stack hlen_ne hlen_le
    hk_le hrest_drop hrest_ptr hbs62 hdata_bd hlen_max hpa_2 hsa_2 hpa_rem hsa_rem
    (ctx_code_bytes_merge hctx) hpl.ven_bytes_merge
    hshim halloc hreserve hmemcpy hs hx0 hx19 hx24

end LibsignalBinary.Proofs.Spqr.ProtoVarintBytesMergePos
