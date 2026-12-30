/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProst2 -- proof-setup: allow-public-import

/-!
# `prost::encoding::bytes::merge` Helpers, Frame Invariants, & Error Path (`Protocol.CodecsProst9`)

Proves budget/stack bounds for `prostBytesMergeVecSpec`, pure `mergeBytes` and `BytesMut` inline-tag
lemmas, 224-byte stack-frame invariants, and the `+0x0f8` error epilogue (`bytes_merge_err_from_at_f8`)
for `prostBytesMergeVecAtom` (`P038`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsProst9

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  MachineRegs CalleeSavedPreserved SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU64 ptsToUninit StackBelow regsOwn Reaches
  extract_pers sepConj_mono_left sepConj_mono_right sepConj_elim_right
  sepExists sepExists_intro
  pure_sepConj_intro_left
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add bupd_frame_l bupd_frame_r
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MMAP_THRESHOLD mallocPhysCost mallocSlotsCost
  reallocPhysCost reallocSlotsCost
)
open CryptoVerification.LibsignalProtoCodec (WireType decodeVarint mergeBytes)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustVecU8Own ProstKindNonOwning
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  ProtocolExtWire VecU8HeaderOwn
  prostDecodeErrorFromCallSpec_frameX16 prostDecodeErrorFromCallSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  prostBytesMergeVecAtom bytesMergeStepPhys prostBytesMergeSubStack
  ProstDecodeErr0Own
)
open LibsignalBinary.Proofs.Protocol.CodecsProst2 (
  prostDecodeErr0Own_of_inner ptsToU64_pair_eq
  reaches_forget_ptsTo_any reaches_forget_ptsTo_from_2nd
)

attribute [local simp]
  prostDecodeErrorFromCallSpec_frameX16 prostDecodeErrorFromCallSpec_frameX30

/-! ## 1. Budget & Sub-Stack Bounds -/

theorem prostBytesMergeSubStack_bounds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) :
    48 ≤ prostBytesMergeSubStack m ∧
    32 + m.mallocStackNeed ≤ prostBytesMergeSubStack m ∧
    160 + m.mallocStackNeed ≤ prostBytesMergeSubStack m ∧
    112 + m.mallocStackNeed ≤ prostBytesMergeSubStack m ∧
    112 + Nat.max 64 m.reallocStackNeed ≤ prostBytesMergeSubStack m ∧
    48 + m.freeStackNeed ≤ prostBytesMergeSubStack m ∧
    m.mallocStackNeed ≤ prostBytesMergeSubStack m := by
  have h64 : 64 ≤
      Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) :=
    Nat.le_max_left _ _
  have hm : m.mallocStackNeed ≤
      Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hr : m.reallocStackNeed ≤
      Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) :=
    Nat.le_trans (Nat.le_max_left _ _)
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  have hf : m.freeStackNeed ≤
      Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) :=
    Nat.le_trans (Nat.le_max_right _ _)
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  have hmr : Nat.max 64 m.reallocStackNeed ≤
      Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) :=
    Nat.max_le.mpr ⟨h64, hr⟩
  unfold prostBytesMergeSubStack
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

attribute [local irreducible] prostBytesMergeSubStack

theorem mallocPhysCost_le_stepPhys {req maxReq : Nat} (hle : req ≤ maxReq) :
    mallocPhysCost req ≤ bytesMergeStepPhys maxReq := by
  unfold mallocPhysCost bytesMergeStepPhys
  by_cases hlt : req < MMAP_THRESHOLD
  · simp only [hlt, ↓reduceIte]
    exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_max_left _ _)
  · simp only [hlt, ↓reduceIte]
    refine Nat.le_trans ?_ (Nat.le_max_right _ _)
    unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize
    omega

theorem reallocPhysCost_le_stepPhys {req maxReq : Nat} (hle : req ≤ maxReq) :
    reallocPhysCost req ≤ bytesMergeStepPhys maxReq :=
  mallocPhysCost_le_stepPhys hle

theorem mallocSlotsCost_le_32 (req : Nat) : mallocSlotsCost req ≤ 32 := by
  unfold mallocSlotsCost; split <;> omega

theorem reallocSlotsCost_le_36 (req : Nat) : reallocSlotsCost req ≤ 36 := by
  unfold reallocSlotsCost mallocSlotsCost; split <;> omega

/-! ## 2. Pure `mergeBytes` & BitVector Helpers -/

theorem mergeBytes_of_wt_ne {wt : WireType} (bs : List (BitVec 8))
    (hne : wt ≠ .lengthDelimited) : mergeBytes wt bs = none := by
  simp [mergeBytes, hne]

theorem mergeBytes_of_decode_none {bs : List (BitVec 8)}
    (herr : decodeVarint bs = none) : mergeBytes .lengthDelimited bs = none := by
  simp [mergeBytes, herr]

theorem mergeBytes_of_underflow {bs rest : List (BitVec 8)} {len : BitVec 64}
    (hdec : decodeVarint bs = some (len, rest)) (hlt : rest.length < len.toNat) :
    mergeBytes .lengthDelimited bs = none := by
  simp [mergeBytes, hdec, hlt]

theorem mergeBytes_of_ok {bs rest : List (BitVec 8)} {len : BitVec 64}
    (hdec : decodeVarint bs = some (len, rest)) (hle : len.toNat ≤ rest.length) :
    mergeBytes .lengthDelimited bs = some (rest.take len.toNat, rest.drop len.toNat) := by
  simp [mergeBytes, hdec, show ¬ (rest.length < len.toNat) by omega]

theorem wmask_ff_eq_two_iff {x0 : BitVec 64} {wt : WireType}
    (hx0 : x0.truncate 8 = BitVec.ofNat 8 wt.toNat) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 (x0.truncate 32) &&& 1095216660735#64) = 2#32 ↔
      wt = .lengthDelimited := by
  have hm : ∀ k : Fin 32, (1095216660735#64).getLsbD k.1 = decide (k.1 < 8) := by decide
  have hmask : BitVec.truncate 32 (BitVec.zeroExtend 64 (x0.truncate 32) &&& 1095216660735#64) =
      (x0.truncate 8).zeroExtend 32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hmi := hm ⟨i, hi⟩; have h64 : i < 64 := by omega
    simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
      hi, h64, decide_true, Bool.true_and]
    by_cases h8 : i < 8 <;> simp [h8, hmi]
  rw [hmask, hx0]
  cases wt <;> decide

theorem bytesMut_data_props (raw : BitVec 64) :
    let q := if raw < 7#64 then raw else 7#64
    let d := 1#64 ||| (q <<< 2)
    (d.truncate 32).getLsbD 0 = true ∧ d >>> 5 = 0#64 := by
  intro q d
  have hq : q.toNat ≤ 7 := by
    dsimp [q]; split
    · rename_i hlt; rw [BitVec.lt_def] at hlt; change raw.toNat < 7 at hlt; omega
    · decide
  have hsh : (q <<< 2).toNat = 4 * q.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega : q.toNat * 2 ^ 2 < 2 ^ 64)]; omega
  have hd_lt : d.toNat < 32 := by
    have ho : (1#64 ||| (q <<< 2)).toNat = 1 ||| (q <<< 2).toNat := BitVec.toNat_or 1#64 (q <<< 2)
    dsimp only [d]; rw [ho]
    exact Nat.or_lt_two_pow (by decide : 1 < 2 ^ 5) (by rw [hsh]; omega)
  refine ⟨by dsimp [d, BitVec.truncate]; simp, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  change d.toNat / 32 = 0; omega

theorem csel_min_eq_left {len : BitVec 64} {rlen : Nat}
    (hle : len.toNat ≤ rlen) (hr64 : rlen < 2 ^ 64) :
    (if len < BitVec.ofNat 64 rlen then len else BitVec.ofNat 64 rlen) = len := by
  split
  · rfl
  · rename_i hnot
    rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr64] at hnot
    have heq : rlen = len.toNat := by omega
    rw [heq, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem csel_zero_min_eq_zero (rem : BitVec 64) :
    (if (0#64 : BitVec 64) < rem then 0#64 else rem) = 0#64 := by
  split
  · rfl
  · rename_i hnot
    rw [BitVec.lt_def] at hnot; change ¬ 0 < rem.toNat at hnot
    apply BitVec.eq_of_toNat_eq; change rem.toNat = 0; omega

theorem even_ptr_lsb_false {p : BitVec 64} (h16 : p.toNat % 16 = 0) :
    p.getLsbD 0 = false := by
  rw [BitVec.getLsbD_eq_getElem (by decide : 0 < 64), BitVec.getElem_eq_testBit_toNat]
  simp [Nat.testBit_zero]; omega

theorem even_ptr_or1_props {p : BitVec 64} (heven : p.getLsbD 0 = false) :
    (p ||| 1#64).getLsbD 0 = true ∧ ((p ||| 1#64) &&& 0xfffffffffffffffe#64) = p := by
  have he0 : p[0] = false := by
    rw [← BitVec.getLsbD_eq_getElem (by decide : 0 < 64)]; exact heven
  have h1m : ∀ k : Fin 64, k.1 ≠ 0 →
      (1#64 : BitVec 64).getLsbD k.1 = false ∧
      (0xfffffffffffffffe#64 : BitVec 64).getLsbD k.1 = true := by decide
  refine ⟨by simp, ?_⟩
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_or]
  by_cases hi0 : i = 0
  · subst hi0; simp [he0]
  · obtain ⟨h1a, h1b⟩ := h1m ⟨i, hi⟩ hi0
    rw [h1a, h1b, Bool.or_false, Bool.and_true]

theorem sp_off_eq (sp0 : BitVec 64) :
    ((sp0 + 160#64) - 72#64 = sp0 + 88#64) ∧
    ((sp0 + 160#64) - 56#64 = sp0 + 104#64) ∧
    ((sp0 + 160#64) - 48#64 = sp0 + 112#64) ∧
    ((sp0 + 160#64) - 32#64 = sp0 + 128#64) ∧
    ((sp0 + 160#64) - 24#64 = sp0 + 136#64) ∧
    ((sp0 + 160#64) - 16#64 = sp0 + 144#64) ∧
    ((sp0 + 88#64) + 8#64 = sp0 + 96#64) ∧
    ((sp0 + 88#64) + 16#64 = sp0 + 104#64) ∧
    ((sp0 + 112#64) + 8#64 = sp0 + 120#64) ∧
    ((sp0 + 112#64) + 16#64 = sp0 + 128#64) ∧
    ((sp0 + 112#64) + 24#64 = sp0 + 136#64) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    ((try simp only [BitVec.sub_eq_add_neg]); rw [BitVec.add_assoc]; rfl)

theorem sp_sub224_bound {sp : BitVec 64} {sub : Nat} (h : 224 + sub ≤ sp.toNat) :
    (sp - 224#64).toNat + 224 ≤ 2 ^ 64 := by
  have hle : (224#64 : BitVec 64) ≤ sp := by rw [BitVec.le_def]; change 224 ≤ sp.toNat; omega
  rw [BitVec.toNat_sub_of_le hle]; have := sp.isLt; change sp.toNat - 224 + 224 ≤ 2 ^ 64; omega

theorem bv_add_ofNat_assoc (p : BitVec 64) (a b : Nat) (_hab : a + b ≤ 2 ^ 64) :
    p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat]

theorem uninit_split_at (bufPtr : BitVec 64) (used k cap : Nat)
    (hle : used + k ≤ cap) (hbd : bufPtr.toNat + cap ≤ 2 ^ 64) :
    ptsToUninit (bufPtr + BitVec.ofNat 64 used) (cap - used) =
      (ptsToUninit (bufPtr + BitVec.ofNat 64 used) k ∗
       ptsToUninit (bufPtr + BitVec.ofNat 64 (used + k)) (cap - (used + k))) := by
  have hsub : cap - used = k + (cap - (used + k)) := by omega
  have hsum : k + (cap - (used + k)) ≤ 2 ^ 64 := by omega
  rw [hsub, ptsToUninit_add hsum, bv_add_ofNat_assoc bufPtr used k (by omega)]

/-! ## 3. 224-Byte Stack Frame, Vtable Extraction, & `RustVecU8Own` Helpers -/

@[expose] def BytesMergeSavedRegs (rb rCur : MachineRegs) : Prop :=
  rCur.sp = rb.sp - 224#64 ∧
  rCur.x29 = (rb.sp - 224#64) + 160#64 ∧
  CalleeSavedPreserved { rb with
    sp := rb.sp - 224#64,
    x19 := rCur.x19, x20 := rCur.x20, x21 := rCur.x21,
    x22 := rCur.x22, x23 := rCur.x23, x24 := rCur.x24, x29 := rCur.x29 } rCur

theorem bmSavedRegs_step {rb rCur rNext : MachineRegs}
    (hs : BytesMergeSavedRegs rb rCur)
    (hsp : rNext.sp = rb.sp - 224#64 := by rfl)
    (hx29 : rNext.x29 = (rb.sp - 224#64) + 160#64 := by rfl)
    (hnext : CalleeSavedPreserved
      { rCur with x19 := rNext.x19, x20 := rNext.x20, x21 := rNext.x21,
                  x22 := rNext.x22, x23 := rNext.x23, x24 := rNext.x24,
                  x29 := rNext.x29, sp := rNext.sp } rNext := by constructor <;> rfl) :
    BytesMergeSavedRegs rb rNext := by
  rcases hs with ⟨_, _, hcs⟩
  refine ⟨hsp, hx29, {
    x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
    x23_eq := rfl, x24_eq := rfl,
    x25_eq := hnext.x25_eq.trans hcs.x25_eq, x26_eq := hnext.x26_eq.trans hcs.x26_eq,
    x27_eq := hnext.x27_eq.trans hcs.x27_eq, x28_eq := hnext.x28_eq.trans hcs.x28_eq,
    x29_eq := rfl, sp_eq := hsp,
    d8_eq := hnext.d8_eq.trans hcs.d8_eq, d9_eq := hnext.d9_eq.trans hcs.d9_eq,
    d10_eq := hnext.d10_eq.trans hcs.d10_eq, d11_eq := hnext.d11_eq.trans hcs.d11_eq,
    d12_eq := hnext.d12_eq.trans hcs.d12_eq, d13_eq := hnext.d13_eq.trans hcs.d13_eq,
    d14_eq := hnext.d14_eq.trans hcs.d14_eq, d15_eq := hnext.d15_eq.trans hcs.d15_eq }⟩

theorem bmSavedRegs_after_call {rb rCur rMid rbRet : MachineRegs}
    (hs : BytesMergeSavedRegs rb rCur) (hcall : CalleeSavedPreserved rMid rbRet)
    (hsp : rMid.sp = rb.sp - 224#64 := by rfl)
    (hx29 : rMid.x29 = (rb.sp - 224#64) + 160#64 := by rfl)
    (hmid : CalleeSavedPreserved
      { rCur with x19 := rMid.x19, x20 := rMid.x20, x21 := rMid.x21,
                  x22 := rMid.x22, x23 := rMid.x23, x24 := rMid.x24,
                  x29 := rMid.x29, sp := rMid.sp } rMid := by constructor <;> rfl) :
    BytesMergeSavedRegs rb
      { rbRet with
        x19 := rMid.x19, x20 := rMid.x20, x21 := rMid.x21, x22 := rMid.x22,
        x23 := rMid.x23, x24 := rMid.x24,
        x25 := rMid.x25, x26 := rMid.x26, x27 := rMid.x27, x28 := rMid.x28,
        x29 := rMid.x29, sp := rMid.sp } := by
  rcases hs with ⟨_, _, hcs⟩
  have _ := hcall
  refine ⟨hsp, hx29, {
    x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
    x23_eq := rfl, x24_eq := rfl,
    x25_eq := hmid.x25_eq.trans hcs.x25_eq,
    x26_eq := hmid.x26_eq.trans hcs.x26_eq,
    x27_eq := hmid.x27_eq.trans hcs.x27_eq,
    x28_eq := hmid.x28_eq.trans hcs.x28_eq,
    x29_eq := rfl, sp_eq := hsp,
    d8_eq := hcall.d8_eq.trans (hmid.d8_eq.trans hcs.d8_eq),
    d9_eq := hcall.d9_eq.trans (hmid.d9_eq.trans hcs.d9_eq),
    d10_eq := hcall.d10_eq.trans (hmid.d10_eq.trans hcs.d10_eq),
    d11_eq := hcall.d11_eq.trans (hmid.d11_eq.trans hcs.d11_eq),
    d12_eq := hcall.d12_eq.trans (hmid.d12_eq.trans hcs.d12_eq),
    d13_eq := hcall.d13_eq.trans (hmid.d13_eq.trans hcs.d13_eq),
    d14_eq := hcall.d14_eq.trans (hmid.d14_eq.trans hcs.d14_eq),
    d15_eq := hcall.d15_eq.trans (hmid.d15_eq.trans hcs.d15_eq) }⟩

@[expose] def BytesMergeSavedArea (rb : MachineRegs) (subStack : Nat) : SepProp :=
  StackBelow (rb.sp - 224#64) subStack ∗
  ptsTo (rb.sp - 224#64 + 160#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
  ptsTo (rb.sp - 224#64 + 176#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
  ptsTo (rb.sp - 224#64 + 192#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
  ptsTo (rb.sp - 224#64 + 208#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)

theorem csp_of_epilogue {rb rMid rEnd : MachineRegs}
    (hs : BytesMergeSavedRegs rb rMid)
    (hx19 : rEnd.x19 = rb.x19 := by rfl) (hx20 : rEnd.x20 = rb.x20 := by rfl)
    (hx21 : rEnd.x21 = rb.x21 := by rfl) (hx22 : rEnd.x22 = rb.x22 := by rfl)
    (hx23 : rEnd.x23 = rb.x23 := by rfl) (hx24 : rEnd.x24 = rb.x24 := by rfl)
    (hx25 : rEnd.x25 = rMid.x25 := by rfl) (hx26 : rEnd.x26 = rMid.x26 := by rfl)
    (hx27 : rEnd.x27 = rMid.x27 := by rfl) (hx28 : rEnd.x28 = rMid.x28 := by rfl)
    (hx29 : rEnd.x29 = rb.x29 := by rfl) (hsp : rEnd.sp = rb.sp := by rfl)
    (hsimd : rEnd.simd.v8.truncate 64 = rMid.simd.v8.truncate 64 ∧
      rEnd.simd.v9.truncate 64 = rMid.simd.v9.truncate 64 ∧
      rEnd.simd.v10.truncate 64 = rMid.simd.v10.truncate 64 ∧
      rEnd.simd.v11.truncate 64 = rMid.simd.v11.truncate 64 ∧
      rEnd.simd.v12.truncate 64 = rMid.simd.v12.truncate 64 ∧
      rEnd.simd.v13.truncate 64 = rMid.simd.v13.truncate 64 ∧
      rEnd.simd.v14.truncate 64 = rMid.simd.v14.truncate 64 ∧
      rEnd.simd.v15.truncate 64 = rMid.simd.v15.truncate 64 := by
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) :
    CalleeSavedPreserved rb rEnd := by
  rcases hs with ⟨_, _, hcs⟩
  rcases hsimd with ⟨s8, s9, s10, s11, s12, s13, s14, s15⟩
  exact {
    x19_eq := hx19, x20_eq := hx20, x21_eq := hx21, x22_eq := hx22,
    x23_eq := hx23, x24_eq := hx24,
    x25_eq := hx25.trans hcs.x25_eq, x26_eq := hx26.trans hcs.x26_eq,
    x27_eq := hx27.trans hcs.x27_eq, x28_eq := hx28.trans hcs.x28_eq,
    x29_eq := hx29, sp_eq := hsp,
    d8_eq := s8.trans hcs.d8_eq, d9_eq := s9.trans hcs.d9_eq,
    d10_eq := s10.trans hcs.d10_eq, d11_eq := s11.trans hcs.d11_eq,
    d12_eq := s12.trans hcs.d12_eq, d13_eq := s13.trans hcs.d13_eq,
    d14_eq := s14.trans hcs.d14_eq, d15_eq := s15.trans hcs.d15_eq }

theorem reaches_materialize_any {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P F : SepProp} (addr : BitVec 64) (n : Nat) {post : BitVec 64 → SepProp}
    (hextract : P ⊢ ptsToUninit addr n ∗ F)
    (hk : ∀ bs : List (BitVec 8), bs.length = n → Reaches onExit pc (ptsTo addr .full bs ∗ F) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hextract (Reaches.materialize_uninit addr n hk)

theorem reaches_with_vtable_slot {onExit : ProcessOutcome → Prop} {pc vt fnPtr : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs} {rest : SepProp}
    {post : BitVec 64 → SepProp}
    (hvt : ctx ⊢ ptsToU64 (vt + 32#64) .discarded fnPtr)
    (hk : Reaches onExit pc (ctx ∗ regsOwn r ∗ (ptsToU64 (vt + 32#64) .discarded fnPtr ∗ rest)) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post := by
  have hdup : ctx ∗ regsOwn r ∗ rest ⊢
      ctx ∗ regsOwn r ∗ (ptsToU64 (vt + 32#64) .discarded fnPtr ∗ rest) :=
    Entails.trans (sepConj_mono_left _ (extract_pers hvt)) (by sep_perm)
  exact Reaches.mono_pre hdup hk

theorem reaches_drop_vtable_slot {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {r : MachineRegs} {V rest : SepProp} {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ (V ∗ rest)) post :=
  Reaches.mono_pre
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_elim_right _ _))) hk

theorem vec_tail_clear_bupd (block : BitVec 64 → Nat → SepProp)
    (oldPtr : BitVec 64) (oldCap : Nat) (oldBs : List (BitVec 8))
    (hle : oldBs.length ≤ oldCap) (hbd : oldPtr.toNat + oldCap ≤ 2 ^ 64) :
    (if oldCap = 0 then emp
     else ptsTo oldPtr .full oldBs ∗
       (if (Dfrac.full : Dfrac) = .full then
          ptsToUninit (oldPtr + BitVec.ofNat 64 oldBs.length) (oldCap - oldBs.length) ∗
          block oldPtr oldCap
        else emp)) ⊢
    |==> (if oldCap = 0 then emp
          else ptsToUninit oldPtr oldCap ∗ block oldPtr oldCap) := by
  by_cases hc0 : oldCap = 0
  · simp only [hc0, ↓reduceIte]; exact AtomSep.bupd_intro _
  · simp only [hc0, ↓reduceIte]
    have hmerge : (ptsToUninit oldPtr oldBs.length ∗
        ptsToUninit (oldPtr + BitVec.ofNat 64 oldBs.length) (oldCap - oldBs.length)) ⊢
        ptsToUninit oldPtr oldCap := by
      have hu := ptsToUninit_add (addr := oldPtr) (m := oldBs.length) (n := oldCap - oldBs.length)
        (by omega)
      rw [show oldBs.length + (oldCap - oldBs.length) = oldCap by omega] at hu
      exact Entails.of_eq hu.symm
    refine Entails.trans
      (sepConj_mono_left _ (ptsTo_uninit_of_full oldPtr oldBs))
      (Entails.trans (bupd_frame_r _ _) (AtomSep.bupd_mono ?_))
    refine Entails.trans (by sep_perm :
      ptsToUninit oldPtr oldBs.length ∗
        (ptsToUninit (oldPtr + BitVec.ofNat 64 oldBs.length) (oldCap - oldBs.length) ∗
          block oldPtr oldCap) ⊢
      (ptsToUninit oldPtr oldBs.length ∗
        ptsToUninit (oldPtr + BitVec.ofNat 64 oldBs.length) (oldCap - oldBs.length)) ∗
      block oldPtr oldCap) ?_
    exact sepConj_mono_left (block oldPtr oldCap) hmerge

theorem empty_vec_pack_from_cleared (block : BitVec 64 → Nat → SepProp)
    (vecPtr oldPtr : BitVec 64) (oldCap : Nat)
    (hvec24 : vecPtr.toNat + 24 ≤ 2 ^ 64) (h63 : oldCap < 2 ^ 63)
    (hne : oldPtr ≠ 0#64) (hbd : oldPtr.toNat + oldCap ≤ 2 ^ 64) :
    (ptsToU64 vecPtr .full (BitVec.ofNat 64 oldCap) ∗
      ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
      ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
      (if oldCap = 0 then emp
       else ptsToUninit oldPtr oldCap ∗ block oldPtr oldCap)) ⊢
    RustVecU8Own block vecPtr .full [] := by
  unfold RustVecU8Own
  refine Entails.trans ?_ (sepExists_intro _ oldCap)
  refine Entails.trans ?_ (sepExists_intro _ oldPtr)
  refine pure_sepConj_intro_left ⟨hvec24, Nat.zero_le _, h63, hne, hbd⟩ ?_
  by_cases hc0 : oldCap = 0
  · simp only [hc0, ↓reduceIte, List.length_nil]; sep_perm
  · simp only [hc0, ↓reduceIte, List.length_nil, Nat.sub_zero]
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, AtomSep.ptsTo_nil oldPtr .full]
    sep_perm

theorem pack_rustVecU8Own (block : BitVec 64 → Nat → SepProp)
    (vecPtr dstPtr : BitVec 64) (dstCap : Nat) (outBs : List (BitVec 8))
    (hc_pos : 0 < dstCap) (hvec24 : vecPtr.toNat + 24 ≤ 2 ^ 64)
    (hle : outBs.length ≤ dstCap) (h63 : dstCap < 2 ^ 63)
    (hne : dstPtr ≠ 0#64) (hbd : dstPtr.toNat + dstCap ≤ 2 ^ 64) :
    (ptsToU64 vecPtr .full (BitVec.ofNat 64 dstCap) ∗
      ptsToU64 (vecPtr + 8#64) .full dstPtr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 outBs.length) ∗
      ptsTo dstPtr .full outBs ∗
      ptsToUninit (dstPtr + BitVec.ofNat 64 outBs.length) (dstCap - outBs.length) ∗
      block dstPtr dstCap) ⊢
    RustVecU8Own block vecPtr .full outBs := by
  have hc_ne : dstCap ≠ 0 := by omega
  unfold RustVecU8Own
  refine Entails.trans ?_ (sepExists_intro _ dstCap)
  refine Entails.trans ?_ (sepExists_intro _ dstPtr)
  simp only [hc_ne, ↓reduceIte]
  exact pure_sepConj_intro_left ⟨hvec24, hle, h63, hne, hbd⟩ (by sep_perm)

/-! ## 4. Error Epilogue (`+0x0f8`) & Scratch Framing Helpers -/

attribute [local irreducible] RustVecU8Own ProstDecodeErr0Own

set_option maxRecDepth 4096 in
theorem bytes_merge_err_from_at_f8 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {rCur : MachineRegs}
    (m : MallocngIface onExit pl)
    (vecPtr bufPtrPtr slicePtr dataPtr curDataPtr curLenWord : BitVec 64)
    (dq : Dfrac) (oldBs bs kindBytes : List (BitVec 8))
    (pa sa physMin slotsMin : Nat)
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0)
    (hsp224 : 224 + prostBytesMergeSubStack m ≤ rb.sp.toNat)
    (hcode : ctx ⊢ CodeAtomLoaded prostBytesMergeVecAtom pl)
    (hvfc : pl.veneerAt prostBytesMergeVecAtom.id 0x0fc = none)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hkind_len : kindBytes.length = 48)
    (hkind_ok : ProstKindNonOwning kindBytes)
    (hpa_pre : mallocPhysCost 72 ≤ pa) (hsa_pre : mallocSlotsCost 72 ≤ sa)
    (hpa_min : physMin ≤ pa - mallocPhysCost 72)
    (hsa_min : slotsMin ≤ sa - mallocSlotsCost 72)
    (hs : BytesMergeSavedRegs rb rCur) :
    Reaches onExit (pl.atomAddr prostBytesMergeVecAtom.id + 0x0f8#64)
      (ctx ∗ regsOwn rCur ∗ BytesMergeSavedArea rb (prostBytesMergeSubStack m) ∗
        ptsToUninit (rb.sp - 224#64) 8 ∗
        ptsTo (rb.sp - 224#64 + 8#64) .full kindBytes ∗
        ptsToUninit (rb.sp - 224#64 + 56#64) 104 ∗
        RustVecU8Own m.Block vecPtr .full oldBs ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToU64 slicePtr .full curDataPtr ∗
        ptsToU64 (slicePtr + 8#64) .full curLenWord ∗
        ptsTo dataPtr dq bs ∗
        m.Heap pa sa)
      (fun pc' =>
        ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb',
          ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
          StackBelow rb.sp (224 + prostBytesMergeSubStack m) ∗
          (∃ₛ paOut saOut : Nat,
            ⌜physMin ≤ paOut ∧ slotsMin ≤ saOut⌝ ∗
            RustVecU8Own m.Block vecPtr .full oldBs ∗
            ptsToU64 bufPtrPtr .full slicePtr ∗
            ptsToUninit slicePtr 16 ∗
            ptsTo dataPtr dq bs ∗
            ProstDecodeErr0Own m.Block rb'.x0 ∗
            m.Heap paOut saOut)) := by
  dsimp only [BytesMergeSavedArea]
  have hsp_bd := sp_sub224_bound hsp224
  have hsub_stack : 32 + m.mallocStackNeed ≤ prostBytesMergeSubStack m :=
    (prostBytesMergeSubStack_bounds m).2.1
  have hsp_r := hs.1; have hx29_r := hs.2.1
  conv => arg 3; arg 2; arg 1; rw [show rCur = { rCur with
      x29 := (rb.sp - 224#64) + 160#64, sp := rb.sp - 224#64 } by
    cases rCur; dsimp at hsp_r hx29_r; subst hsp_r hx29_r; rfl]
  sym_steps
  have hcall := hwire.prost_err_from_ok (rb.sp - 224#64 + 8#64) .full kindBytes pa sa
  have hpure :
      rb.sp - 224#64 + 8#64 = rb.sp - 224#64 + 8#64 ∧
      (rb.sp - 224#64 + 8#64).toNat + 48 ≤ 2 ^ 64 ∧
      kindBytes.length = 48 ∧ mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa := by
    have hadd8 : (rb.sp - 224#64 + 8#64).toNat = (rb.sp - 224#64).toNat + 8 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 8 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : (rb.sp - 224#64).toNat + 8 < 2 ^ 64)]
    exact ⟨rfl, by omega, hkind_len, hpa_pre, hsa_pre⟩
  sym_call hcall
  have hcs_call : CalleeSavedPreserved _ _ := ‹_›
  have hs_call := bmSavedRegs_after_call hs hcs_call
  have hsl_eq := ptsToU64_pair_eq slicePtr curDataPtr curLenWord
  sep_rw [Entails.of_eq hsl_eq.symm]
  refine reaches_forget_ptsTo_any slicePtr (leBytes64 curDataPtr ++ leBytes64 curLenWord) 16
    (by simp [leBytes64]) (by sep_frame; exact Entails.rfl) ?_
  sym_steps
  sym_stack_free
  sym_bind_regs rEnd
  refine AtomSep.Reaches.ret (Q := fun rb' =>
    StackBelow rb.sp (224 + prostBytesMergeSubStack m) ∗
    (∃ₛ paOut saOut : Nat,
      ⌜physMin ≤ paOut ∧ slotsMin ≤ saOut⌝ ∗
      RustVecU8Own m.Block vecPtr .full oldBs ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗
      ptsToUninit slicePtr 16 ∗
      ptsTo dataPtr dq bs ∗
      ProstDecodeErr0Own m.Block rb'.x0 ∗
      m.Heap paOut saOut)) rfl (csp_of_epilogue (rEnd := rEnd) hs_call) ?_
  refine Entails.trans ?_ (AtomSep.bupd_intro _)
  have hwrap := prostDecodeErr0Own_of_inner m.Block rEnd.x0 kindBytes hkind_ok
  sep_rw [hwrap]
  refine Entails.trans ?_
    (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
      (Entails.trans (sepExists_intro _ (sa - mallocSlotsCost 72))
        (sepExists_intro (fun paOut => ∃ₛ saOut,
          ⌜physMin ≤ paOut ∧ slotsMin ≤ saOut⌝ ∗
          RustVecU8Own m.Block vecPtr .full oldBs ∗
          ptsToU64 bufPtrPtr .full slicePtr ∗
          ptsToUninit slicePtr 16 ∗
          ptsTo dataPtr dq bs ∗
          ProstDecodeErr0Own m.Block rEnd.x0 ∗
          m.Heap paOut saOut) (pa - mallocPhysCost 72)))))
  have _ := And.intro hpa_min hsa_min
  sep_frame

theorem bm_scratch_split (sp0 : BitVec 64) (hbd : sp0.toNat + 160 ≤ 2 ^ 64) :
    ptsToUninit sp0 160 =
      (ptsToUninit sp0 56 ∗
       ptsToUninit (sp0 + 56#64) 16 ∗
       ptsToUninit (sp0 + 72#64) 16 ∗
       ptsToUninit (sp0 + 88#64) 16 ∗
       ptsToUninit (sp0 + 104#64) 8 ∗
       ptsToUninit (sp0 + 112#64) 32 ∗
       ptsToUninit (sp0 + 144#64) 8 ∗
       ptsToUninit (sp0 + 152#64) 8) := by
  have h0 : ptsToUninit sp0 160 = ptsToUninit (sp0 + 0#64) (160 - 0) := by rw [BitVec.add_zero]
  rw [h0,
    uninit_split_at sp0 0 56 160 (by omega) hbd,
    uninit_split_at sp0 56 16 160 (by omega) hbd,
    uninit_split_at sp0 72 16 160 (by omega) hbd,
    uninit_split_at sp0 88 16 160 (by omega) hbd,
    uninit_split_at sp0 104 8 160 (by omega) hbd,
    uninit_split_at sp0 112 32 160 (by omega) hbd,
    uninit_split_at sp0 144 8 160 (by omega) hbd]
  rw [BitVec.add_zero]

theorem reaches_forget_pair_u64 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {r : MachineRegs} {rest F : SepProp}
    (addr : BitVec 64) {a b : BitVec 64} {post : BitVec 64 → SepProp}
    (hextract : rest ⊢ ptsTo addr .full (leBytes64 a ++ leBytes64 b) ∗ F)
    (hk : Reaches onExit pc (ctx ∗ regsOwn r ∗ (ptsToUninit addr 16 ∗ F)) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post := by
  have h16 : (leBytes64 a ++ leBytes64 b).length = 16 := by simp [leBytes64]
  rw [← h16] at hk
  refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ hextract)) ?_
  have hb := Entails.trans (sepConj_mono_left F
    (ptsTo_uninit_of_full addr (leBytes64 a ++ leBytes64 b))) (bupd_frame_r _ F)
  exact Reaches.bupd_left (Entails.trans (sepConj_mono_right ctx
    (Entails.trans (sepConj_mono_right (regsOwn r) hb) (bupd_frame_l (regsOwn r) _)))
    (bupd_frame_l ctx _)) hk

theorem bm_reaches_forget_scratch {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {r : MachineRegs} {rest F : SepProp} (sp0 : BitVec 64)
    (b88 b104 b112 b128 b144 : List (BitVec 8))
    {post : BitVec 64 → SepProp}
    (hbd : sp0.toNat + 160 ≤ 2 ^ 64)
    (h88 : b88.length = 16) (h104 : b104.length = 8)
    (h112 : b112.length = 16) (h128 : b128.length = 16) (h144 : b144.length = 8)
    (hextract : rest ⊢
      (ptsToUninit sp0 56 ∗
        ptsToUninit (sp0 + 56#64) 16 ∗
        ptsToUninit (sp0 + 72#64) 16 ∗
        ptsTo (sp0 + 88#64) .full b88 ∗
        ptsTo (sp0 + 104#64) .full b104 ∗
        ptsTo (sp0 + 112#64) .full b112 ∗
        ptsTo (sp0 + 128#64) .full b128 ∗
        ptsTo (sp0 + 144#64) .full b144 ∗
        ptsToUninit (sp0 + 152#64) 8) ∗ F)
    (hk : Reaches onExit pc (ctx ∗ regsOwn r ∗ (ptsToUninit sp0 160 ∗ F)) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post := by
  refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ hextract)) ?_
  refine reaches_forget_ptsTo_any (sp0 + 88#64) b88 16 h88 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_any (sp0 + 104#64) b104 8 h104 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_any (sp0 + 112#64) b112 16 h112 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_any (sp0 + 128#64) b128 16 h128 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_any (sp0 + 144#64) b144 8 h144 (by sep_frame; exact Entails.rfl) ?_
  have h112_32 : (ptsToUninit (sp0 + 112#64) 16 ∗ ptsToUninit (sp0 + 128#64) 16) =
      ptsToUninit (sp0 + 112#64) 32 := by
    have hu := ptsToUninit_add (addr := sp0 + 112#64) (m := 16) (n := 16) (by decide)
    rw [show (sp0 + 112#64) + 16#64 = sp0 + 128#64 by rw [BitVec.add_assoc]; rfl] at hu
    exact hu.symm
  refine Reaches.mono_pre ?_ hk
  rw [bm_scratch_split sp0 hbd, ← h112_32]
  sep_perm

theorem reaches_prep_vec88 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {r : MachineRegs} {rest F : SepProp}
    (sp0 : BitVec 64) {a b c a' b' c' : BitVec 64}
    {post : BitVec 64 → SepProp}
    (hextract : rest ⊢
      (ptsTo (sp0 + 88#64) .full (leBytes64 a ++ leBytes64 b) ∗
        ptsTo (sp0 + 104#64) .full (leBytes64 c)) ∗ F)
    (ha : a = a') (hb : b = b') (hc : c = c')
    (hk : Reaches onExit pc
      (ctx ∗ regsOwn r ∗ (VecU8HeaderOwn (sp0 + 88#64) .full a' b' c' ∗ F)) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post := by
  subst ha hb hc
  have h16 : (sp0 + 88#64) + 16#64 = sp0 + 104#64 := by rw [BitVec.add_assoc]; rfl
  refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ hextract))
    (Reaches.mono_pre ?_ hk)
  dsimp only [VecU8HeaderOwn]
  rw [ptsToU64_pair_eq, h16]
  change ctx ∗ regsOwn r ∗ ((_ ∗ ptsToU64 (sp0 + 104#64) .full c) ∗ F) ⊢ _
  sep_perm

theorem reaches_pair_u64 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {r : MachineRegs} {rest F : SepProp}
    (p a b : BitVec 64) {p8 : BitVec 64} {post : BitVec 64 → SepProp}
    (hp8 : p + 8#64 = p8)
    (hextract : rest ⊢ (ptsToU64 p .full a ∗ ptsToU64 p8 .full b) ∗ F)
    (hk : Reaches onExit pc (ctx ∗ regsOwn r ∗ (ptsTo p .full (leBytes64 a ++ leBytes64 b) ∗ F)) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post := by
  subst hp8
  refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ hextract)) ?_
  rw [← ptsToU64_pair_eq p a b]
  exact hk

theorem reaches_set_x23 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {r : MachineRegs} {rest : SepProp} {post : BitVec 64 → SepProp}
    (v : BitVec 64) (hv : r.x23 = v)
    (hk : Reaches onExit pc (ctx ∗ regsOwn { r with x23 := v } ∗ rest) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post := by
  have heq : { r with x23 := v } = r := by cases r; dsimp at hv; subst hv; rfl
  rwa [heq] at hk

theorem reaches_clear_old_vec {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {r : MachineRegs} {rest F : SepProp}
    (block : BitVec 64 → Nat → SepProp) (oldPtr : BitVec 64) (oldCap : Nat)
    (oldBs : List (BitVec 8)) {post : BitVec 64 → SepProp}
    (hle : oldBs.length ≤ oldCap) (hbd : oldPtr.toNat + oldCap ≤ 2 ^ 64)
    (hextract : rest ⊢
      (if oldCap = 0 then emp
       else ptsTo oldPtr .full oldBs ∗
         (if (Dfrac.full : Dfrac) = .full then
            ptsToUninit (oldPtr + BitVec.ofNat 64 oldBs.length) (oldCap - oldBs.length) ∗
            block oldPtr oldCap
          else emp)) ∗ F)
    (hk : Reaches onExit pc
      (ctx ∗ regsOwn r ∗
        ((if oldCap = 0 then emp
          else ptsToUninit oldPtr oldCap ∗ block oldPtr oldCap) ∗ F)) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post := by
  refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ hextract)) ?_
  have hb := Entails.trans
    (sepConj_mono_left F (vec_tail_clear_bupd block oldPtr oldCap oldBs hle hbd))
    (bupd_frame_r _ F)
  have hb2 := Entails.trans (sepConj_mono_right ctx (Entails.trans (sepConj_mono_right (regsOwn r) hb)
    (bupd_frame_l (regsOwn r) _))) (bupd_frame_l ctx _)
  exact Reaches.bupd_left hb2 hk

end LibsignalBinary.Proofs.Protocol.CodecsProst9
