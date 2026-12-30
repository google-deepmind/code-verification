/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public import ProofLib.Arm64
public import ProofLib.Arm64.V5
public import VerifiedLibraries.RustStd.Proofs.Alloc.AlignedPoolOps
public import VerifiedLibraries.RustStd.Proofs.Alloc.VecAuto.Core

/-!
# Uniform ProofLib V5 `RawVec` Tactics (`VerifiedLibraries.RustStd.Proofs.Alloc.VecAuto.Tactics`)

Signature-adaptive ProofLib V5 tactics (zero byte templates, zero TCB) discharging monomorphized
`RawVecInner` and `RawVec<T>` atoms directly from `V4Fn` L2 IR.
-/
set_option autoImplicit false
public section
namespace VerifiedLibraries.RustStd.VecAuto
open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.RustStd

/-! ## 1. Reusable Spatial & Pure Helpers for `RawVec` V5 Proofs -/
theorem ptsToUninit_split24 (p : BitVec 64) :
    ptsToUninit p 24 ⊢ (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8) := by
  have h1 : ptsToUninit p 24 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 16) := by
    simpa using ptsToUninit_add (addr := p) (m := 8) (n := 16) (by decide)
  have h2 : ptsToUninit (p + 8#64) 16 = (ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8) := by
    simpa [show (p + 8#64) + 8#64 = p + 16#64 by bv_omega] using
      ptsToUninit_add (addr := p + 8#64) (m := 8) (n := 8) (by decide)
  rw [h1, h2]; exact Entails.rfl
theorem rawVecLayout_derive_linear_bounds {L : RawVecLayout} {oldCap newCap : Nat}
    (hV : L.ValidPow2) (h1 : 1 ≤ newCap) (hole : oldCap ≤ newCap) (h62 : L.elemSize * newCap ≤ 2 ^ 62) :
    1 ≤ L.elemSize ∧ L.elemSize ≤ 2 ^ 62 ∧ newCap ≤ 2 ^ 62 ∧ 1 ≤ L.elemAlign ∧ L.elemAlign ≤ 65536 ∧
    L.elemAlign ≤ L.elemSize ∧ L.elemAlign ≤ L.elemSize * newCap ∧ 1 ≤ L.elemSize * newCap ∧
    L.elemSize * oldCap ≤ L.elemSize * newCap := by
  have h1s := hV.1; have hal := hV.2.1.pos; have hal64 := hV.2.1.2.1; have hals := hV.2.2.1
  have := Nat.le_mul_of_pos_right L.elemSize h1; have := Nat.le_mul_of_pos_left newCap h1s
  exact ⟨h1s, by omega, by omega, hal, hal64, hals, by omega, by omega, Nat.mul_le_mul_left L.elemSize hole⟩

section RawVecSpatial
variable {block : BitVec 64 → Nat → SepProp} {elemAlign elemSize : Nat} {maxReq : Nat}
theorem rustVecBufOwnAligned_pack_pos {newCap : Nat} {newPtr : BitVec 64} {bs : List (BitVec 8)}
    (hpos : 0 < newCap) (hbs : bs.length ≤ elemSize * newCap) (hreq : elemSize * newCap ≤ maxReq)
    (hne : newPtr ≠ 0#64) (hal16 : newPtr.toNat % 16 = 0) (hal : newPtr.toNat % elemAlign = 0)
    (hva : newPtr.toNat + elemSize * newCap ≤ USER_VA_LIMIT) :
    (ptsTo newPtr .full bs ∗ ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (elemSize * newCap - bs.length) ∗
     block newPtr (elemSize * newCap)) ⊢ RustVecBufOwnAligned block elemAlign elemSize newCap newPtr bs maxReq := by
  rw [RustVecBufOwnAligned.pos_eq hpos]
  exact pure_sepConj_intro_left ⟨hbs, hreq, hne, AtomSep.ABI.Rust.user_va_lt_two_pow_63 hva,
    fun _ => ⟨hal16, hal, hva, Nat.le_trans hva (by decide)⟩⟩ Entails.rfl
theorem rustVecBufOwnAligned_pack_empty {newCap : Nat} {newPtr : BitVec 64}
    (hpos : 0 < newCap) (hreq : elemSize * newCap ≤ maxReq) (hne : newPtr ≠ 0#64)
    (hal16 : newPtr.toNat % 16 = 0) (hal : newPtr.toNat % elemAlign = 0)
    (hva : newPtr.toNat + elemSize * newCap ≤ USER_VA_LIMIT) :
    (ptsToUninit newPtr (elemSize * newCap) ∗ block newPtr (elemSize * newCap)) ⊢
      RustVecBufOwnAligned block elemAlign elemSize newCap newPtr [] maxReq :=
  Entails.trans (by
    simp only [List.length_nil, Nat.sub_zero, ptsTo_nil, emp_sepConj, show newPtr + BitVec.ofNat 64 0 = newPtr by bv_omega]
    exact Entails.rfl) (rustVecBufOwnAligned_pack_pos hpos (Nat.zero_le _) hreq hne hal16 hal hva)
theorem rustRawVecAtAligned_unpack_zero {selfPtr oldPtr : BitVec 64} {bs : List (BitVec 8)} :
    RustRawVecAtAligned block elemAlign elemSize selfPtr 0 oldPtr bs maxReq ⊢
      (⌜selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧ bs = []⌝ ∗
       ptsToU64 selfPtr .full 0#64 ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr) := by
  unfold RustRawVecAtAligned; rw [RustVecBufOwnAligned.zero_eq]
  refine pure_sepConj_elim_left fun ⟨h1, h2, h3⟩ => ?_; rw [← sepConj_assoc, sepConj_comm, sepConj_assoc]
  exact pure_sepConj_elim_left fun _ => pure_sepConj_elim_left fun hbs =>
    pure_sepConj_intro_left ⟨h1, h2, h3, hbs⟩ (by sep_perm)
theorem rustRawVecAtAligned_unpack_pos {oldCap : Nat} {selfPtr oldPtr : BitVec 64} {bs : List (BitVec 8)} (hpos : 0 < oldCap) :
    RustRawVecAtAligned block elemAlign elemSize selfPtr oldCap oldPtr bs maxReq ⊢
      (⌜selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
        bs.length ≤ elemSize * oldCap ∧ elemSize * oldCap ≤ maxReq ∧
        oldPtr ≠ 0#64 ∧ oldPtr.toNat < 2 ^ 63 ∧ oldPtr.toNat % 16 = 0 ∧
        oldPtr.toNat % elemAlign = 0 ∧ oldPtr.toNat + elemSize * oldCap ≤ USER_VA_LIMIT⌝ ∗
       ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
       ptsTo oldPtr .full bs ∗ ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (elemSize * oldCap - bs.length) ∗
       block oldPtr (elemSize * oldCap)) := by
  unfold RustRawVecAtAligned; rw [RustVecBufOwnAligned.pos_eq hpos]
  refine pure_sepConj_elim_left fun ⟨h1, h2, h3⟩ => ?_; rw [← sepConj_assoc, sepConj_comm, sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hbs, hmr, hnz, hlt63, hrest⟩ => ?_
  obtain ⟨h16, hal, hva, _⟩ := hrest hpos
  exact pure_sepConj_intro_left ⟨h1, h2, h3, hbs, hmr, hnz, hlt63, h16, hal, hva⟩ (by sep_perm)
theorem rustRawVecAtAligned_unpack_hdr {cap : Nat} {selfPtr ptr : BitVec 64} {bs : List (BitVec 8)} :
    RustRawVecAtAligned block elemAlign elemSize selfPtr cap ptr bs maxReq ⊢
      (⌜selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗
       ptsToU64 selfPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (selfPtr + 8#64) .full ptr ∗
       RustVecBufOwnAligned block elemAlign elemSize cap ptr bs maxReq) := Entails.rfl
theorem rustRawVecAtAligned_pack {selfPtr ptr : BitVec 64} {cap : Nat} {bs : List (BitVec 8)}
    (hne : selfPtr ≠ 0#64) (hal : selfPtr.toNat % 8 = 0) (hbnd : selfPtr.toNat + 16 ≤ 2 ^ 64) :
    (ptsToU64 selfPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (selfPtr + 8#64) .full ptr ∗
     RustVecBufOwnAligned block elemAlign elemSize cap ptr bs maxReq) ⊢
      RustRawVecAtAligned block elemAlign elemSize selfPtr cap ptr bs maxReq :=
  pure_sepConj_intro_left ⟨hne, hal, hbnd⟩ Entails.rfl
end RawVecSpatial

theorem frameChunksAb_alloca0_sret8_bounds {frameSize : Nat} {chunks : List FrameChunk}
    {ab : AllocaId → BitVec 64} (hLay : FrameChunksAbLayout frameSize chunks ab)
    (hFs : frameSize % 16 = 0) (hFsLt : frameSize < 2 ^ 64)
    (hOff : frameChunkAllocaOff frameSize chunks 0 = -(frameSize : Int))
    (hBnd : (ab 0).toNat + 32 ≤ 2 ^ 64) :
    (ab 0 + 8#64) ≠ 0#64 ∧ (ab 0 + 8#64).toNat % 8 = 0 ∧ (ab 0 + 8#64).toNat + 24 ≤ 2 ^ 64 := by
  have hAl16 : (ab 0).toNat % 16 = 0 := by
    have hEq := hLay.ab_eq_callerSp_of_off hOff
    rcases hLay with ⟨sp0, hSp0, rfl⟩
    rw [hEq, frameChunksCallerSp_frameChunksAb, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hFsLt]; omega
  have hAdd : (ab 0 + 8#64).toNat = (ab 0).toNat + 8 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine ⟨fun h0 => ?_, by omega, by omega⟩
  have hTN := congrArg BitVec.toNat h0; rw [hAdd] at hTN; simp at hTN

theorem bv64_and_signbit_eq_zero_of_lt {n : Nat} (h : n < 2 ^ 63) :
    (BitVec.ofNat 64 n &&& 0x8000_0000_0000_0000#64) = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
  by_cases hi63 : i = 63
  · subst hi63; rw [bv64_getLsbD63_false_of_lt h]; rfl
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (show 0 < 63 - i by omega)
    have hdiv : 0x8000_0000_0000_0000 / 2 ^ i = 2 ^ (63 - i) := by
      rw [show (0x8000_0000_0000_0000 : Nat) = 2 ^ 63 by decide, Nat.pow_div (by omega) (by decide)]
    simp [BitVec.getLsbD_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv, hk, Nat.pow_succ,
      show 2 ^ k * 2 % 2 = 0 by omega]

theorem bv64_shl_bv_eq_mul (n s : Nat) (hs : s < 64) :
    (BitVec.ofNat 64 n) <<< (BitVec.ofNat 64 s) = BitVec.ofNat 64 (2 ^ s * n) := by
  change (BitVec.ofNat 64 n) <<< (BitVec.ofNat 64 s).toNat = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact bv64_shl_ofNat_eq_mul n s
theorem bv64_add8_add8 (p : BitVec 64) : (p + 8#64) + 8#64 = p + 16#64 := by bv_omega
theorem bv64_add8_add16 (p : BitVec 64) : (p + 8#64) + 16#64 = p + 24#64 := by bv_omega

theorem bv64_minCap_3way_bv_eq {L : RawVecLayout} (hlt : L.elemSize < 2 ^ 64) :
    (if (BitVec.ofNat 64 L.elemSize == 1#64) = true then 8#64
     else if (BitVec.ofNat 64 L.elemSize).ult 0x401#64 = true then 4#64 else 1#64) = BitVec.ofNat 64 L.minCap := by
  unfold RawVecLayout.minCap Pure.rawVecStdMinNonZeroCap
  by_cases h1 : L.elemSize = 1
  · simp [h1]
  · have hne : ((BitVec.ofNat 64 L.elemSize == 1#64) : Bool) = false := by
      rw [beq_eq_false_iff_ne]; intro h0
      have hTN := congrArg BitVec.toNat h0; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at hTN; omega
    by_cases hle : L.elemSize ≤ 1024
    · simp [hne, h1, hle, show (BitVec.ofNat 64 L.elemSize).ult 0x401#64 = true by
        simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, decide_eq_true_eq]; omega]
    · simp [hne, h1, hle, show (BitVec.ofNat 64 L.elemSize).ult 0x401#64 = false by
        simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, decide_eq_false_iff_not]; omega]
theorem bv64_zext_trunc32_and1_eq_zero {x : BitVec 64} (h : x.getLsbD 0 = false) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 x) &&& 1#64) = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_zero]
  by_cases hi0 : i = 0
  · subst hi0; simp; exact h
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (show 0 < i by omega)
    have hlt : 1 < 2 ^ i := by rw [hk, Nat.pow_succ]; have := Nat.pow_pos (a := 2) (n := k) (by decide); omega
    simp [BitVec.getLsbD_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
theorem bv64_ofNat_add_ofNat (a b : Nat) : BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  (BitVec.ofNat_add a b).symm
theorem bv64_zero_ne_one : (0#64 == 1#64) = false := rfl
theorem bv64_allOnes_add_one : (0xffff_ffff_ffff_ffff#64 : BitVec 64) + 1#64 = 0#64 := rfl
theorem bv64_ushr_eq_zero_of_lt {n k : Nat} (hk : k ≤ 64) (hn : n < 2 ^ k) : (BitVec.ofNat 64 n) >>> k = 0#64 := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) hk)), Nat.div_eq_of_lt hn]
theorem evalBinOp_mulhU_w64_eq_zero {a b : BitVec 64} (h : a.toNat * b.toNat < 2 ^ 64) :
    evalBinOp .mulhU .w64 a b = 0#64 := by simp only [evalBinOp, W.bits, Nat.div_eq_of_lt h]
theorem ptsTo_encodeLE_w64_eq_ptsToU64 (a : BitVec 64) (dq : Dfrac) (v : BitVec 64) :
    ptsTo a dq (Val.encodeLE MemW.w64 (Val.int W.w64 v)) = ptsToU64 a dq v := rfl
theorem nat_add_mul2 (n : Nat) : n + 2 * n = 3 * n := by omega
theorem nat_mul2_add (n : Nat) : 2 * n + n = 3 * n := by omega
theorem nat_mul8_mul3 (n : Nat) : 8 * (3 * n) = 24 * n := by omega
theorem nat_mul8_mul7 (n : Nat) : 8 * (7 * n) = 56 * n := by omega
theorem rawVecLayout_minCap_eq_8 {L : RawVecLayout} (h : L.elemSize = 1) : L.minCap = 8 := by
  unfold RawVecLayout.minCap Pure.rawVecStdMinNonZeroCap; simp [h]
theorem rawVecLayout_minCap_eq_4 {L : RawVecLayout} (h1 : 2 ≤ L.elemSize) (h2 : L.elemSize ≤ 1024) : L.minCap = 4 := by
  unfold RawVecLayout.minCap Pure.rawVecStdMinNonZeroCap; simp [show L.elemSize ≠ 1 by omega, h2]
theorem rawVecLayout_minCap_eq_1 {L : RawVecLayout} (h : 1025 ≤ L.elemSize) : L.minCap = 1 := by
  unfold RawVecLayout.minCap Pure.rawVecStdMinNonZeroCap; simp [show L.elemSize ≠ 1 by omega, show ¬ L.elemSize ≤ 1024 by omega]
theorem bv64_toNat_ofNat_lit (a : Nat) : (OfNat.ofNat a : BitVec 64).toNat = a % 2 ^ 64 := BitVec.toNat_ofNat a 64
theorem bv64_csinc_ne0_growOne1 {oldCap : Nat} (h2 : 2 * oldCap < 2 ^ 64) :
    (if (BitVec.ofNat 64 oldCap != 0#64) = true then BitVec.ofNat 64 (2 * oldCap) else 1#64) =
      BitVec.ofNat 64 (Pure.rawVecGrowOneCap 1 oldCap) := by
  have h := bv64_grow1_csinc h2; rw [bv64_shl_ofNat_eq_mul] at h; simpa [bne, Bool.not_eq_true'] using h
theorem bool_and_eq_false_of_left {a b : Bool} (h : a = false) : (a && b) = false := by rw [h]; rfl
theorem bv64_ite_ne0_of_pos {n : Nat} {a b : BitVec 64} (h1 : 0 < n) (h2 : n < 2 ^ 64) :
    (if (BitVec.ofNat 64 n != 0#64) = true then a else b) = a := by
  simp [bne_iff_ne.mpr (bv64_ofNat_ne_zero_of_pos h1 h2)]
theorem rawVecLayout_minCap_lt64 (L : RawVecLayout) : L.minCap < 2 ^ 64 := by
  unfold RawVecLayout.minCap Pure.rawVecStdMinNonZeroCap; split <;> (try split) <;> decide
theorem nat_max_lt_of_lt {a b k : Nat} (ha : a < k) (hb : b < k) : Nat.max a b < k := by
  simp only [Nat.max_def]; split <;> omega
theorem nat_max_comm_raw (a b : Nat) : Nat.max a b = Nat.max b a := by
  simp only [Nat.max_def]; split <;> split <;> omega

/-! ## 2. Arithmetic Normalization & Pure Closer (`vec_auto_arith`) -/
theorem nat_pow2_1 : (2^1:Nat)=2 := rfl
theorem nat_pow2_2 : (2^2:Nat)=4 := rfl
theorem nat_pow2_3 : (2^3:Nat)=8 := rfl
theorem nat_pow2_4 : (2^4:Nat)=16 := rfl
theorem nat_pow2_5 : (2^5:Nat)=32 := rfl
theorem nat_pow2_6 : (2^6:Nat)=64 := rfl
theorem nat_pow2_7 : (2^7:Nat)=128 := rfl
theorem nat_pow2_8 : (2^8:Nat)=256 := rfl
theorem nat_pow2_9 : (2^9:Nat)=512 := rfl
theorem nat_pow2_10 : (2^10:Nat)=1024 := rfl
theorem nat_pow2_11 : (2^11:Nat)=2048 := rfl
theorem nat_pow2_12 : (2^12:Nat)=4096 := rfl
theorem nat_pow2_13 : (2^13:Nat)=8192 := rfl
theorem nat_pow2_14 : (2^14:Nat)=16384 := rfl
theorem nat_pow2_15 : (2^15:Nat)=32768 := rfl
theorem nat_pow2_16 : (2^16:Nat)=65536 := rfl

syntax "vec_auto_fold_bv" (" at " ident)? : tactic
syntax "vec_auto_norm_mincap" : tactic
syntax "vec_auto_norm_bv" : tactic
syntax "vec_auto_close_nat" : tactic
macro_rules
  | `(tactic| vec_auto_fold_bv) =>
    `(tactic| try simp only [bv64_shl_ofNat_eq_mul, bv64_shl_bv_eq_mul, bv64_add_shl1_eq_mul3,
        bv64_mul24_shift_add, bv64_mul56_shift_sub, bv64_mul_ofNat_eq, bv64_ofNat_add_ofNat,
        bv64_add8_add8, bv64_add8_add16, bv64_max_csel, bv64_max1_csinc,
        nat_add_mul2, nat_mul2_add, nat_mul8_mul3, nat_mul8_mul7,
        nat_pow2_1, nat_pow2_2, nat_pow2_3, nat_pow2_4, nat_pow2_5, nat_pow2_6, nat_pow2_7, nat_pow2_8,
        nat_pow2_9, nat_pow2_10, nat_pow2_11, nat_pow2_12, nat_pow2_13, nat_pow2_14, nat_pow2_15, nat_pow2_16])
  | `(tactic| vec_auto_fold_bv at $id:ident) =>
    `(tactic| try simp only [bv64_shl_ofNat_eq_mul, bv64_shl_bv_eq_mul, bv64_add_shl1_eq_mul3,
        bv64_mul24_shift_add, bv64_mul56_shift_sub, bv64_mul_ofNat_eq, bv64_ofNat_add_ofNat,
        nat_add_mul2, nat_mul2_add, nat_mul8_mul3, nat_mul8_mul7, BitVec.toNat_ofNat,
        nat_pow2_1, nat_pow2_2, nat_pow2_3, nat_pow2_4, nat_pow2_5, nat_pow2_6, nat_pow2_7, nat_pow2_8,
        nat_pow2_9, nat_pow2_10, nat_pow2_11, nat_pow2_12, nat_pow2_13, nat_pow2_14, nat_pow2_15, nat_pow2_16] at $id:ident)
  | `(tactic| vec_auto_norm_mincap) =>
    `(tactic| (
      try (repeat' (rw [rawVecLayout_minCap_eq_8 (by dsimp only []; omega)]))
      try (repeat' (rw [rawVecLayout_minCap_eq_4 (by dsimp only []; omega) (by dsimp only []; omega)]))
      try (repeat' (rw [rawVecLayout_minCap_eq_1 (by dsimp only []; omega)]))))
  | `(tactic| vec_auto_norm_bv) =>
    `(tactic| (
      vec_auto_norm_mincap
      try simp only [BitVec.toNat_ofNat, bv64_toNat_ofNat_lit, BitVec.toNat_add, BitVec.toNat_sub,
        BitVec.toNat_mul, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
        Nat.shiftRight_eq_div_pow, Pure.rawVecGrowOneCap, rawVecGrowCapLayout,
        nat_pow2_1, nat_pow2_2, nat_pow2_3, nat_pow2_4, nat_pow2_5, nat_pow2_6, nat_pow2_7, nat_pow2_8,
        nat_pow2_9, nat_pow2_10, nat_pow2_11, nat_pow2_12, nat_pow2_13, nat_pow2_14, nat_pow2_15, nat_pow2_16]
      try (repeat' (rw [Nat.mod_eq_of_lt (b := 2 ^ 64)
        (by first | omega | exact rawVecLayout_minCap_lt64 _ | (rw [Nat.mul_comm]; omega) |
            exact nat_max_lt_of_lt (by omega) (by omega) |
            exact nat_max_lt_of_lt (nat_max_lt_of_lt (by omega) (by omega))
              (by first | omega | exact rawVecLayout_minCap_lt64 _))]))))
  | `(tactic| vec_auto_close_nat) =>
    `(tactic| (
      vec_auto_norm_bv
      first
      | done | rfl | omega | (rw [Nat.mul_comm]; first | done | rfl | omega)
      | (rw [nat_max_comm_raw]; first | done | rfl | omega)
      | (apply congrArg (Nat.max · _); first | done | rfl | omega | (apply congrArg (Nat.max · _); omega))))

/-- Kernel-checked pure arithmetic closer for `RawVec` overflow, layout, `umulh`, shift-add, and `minCap` goals. -/
syntax "vec_auto_arith" : tactic
macro_rules
  | `(tactic| vec_auto_arith) =>
    `(tactic| (
      vec_auto_fold_bv
      try (rw [bv64_csinc_ne0_growOne1 (by omega)])
      try (rw [bv64_ite_ne0_of_pos (by omega) (by omega)])
      try (rw [bv64_minCap_3way_bv_eq (by omega)])
      vec_auto_norm_mincap
      try simp only [ProofLib.V4.W.bits, ProofLib.V4.evalCmpPred, ProofLib.V4.evalOvfPred, ProofLib.V4.evalAdcCarry,
        ProofLib.Core.V5.cmp_hi_iff, ProofLib.Core.V5.cmp_ls_iff, ProofLib.Core.V5.cmp_sub_eq_zero_iff,
        ProofLib.Core.V5.cmp_lt_signed_iff, ProofLib.Core.V5.cmp_ge_signed_iff,
        ProofLib.Core.V5.cmp_gt_signed_iff, ProofLib.Core.V5.cmp_le_signed_iff,
        Bool.not_eq_true', Bool.not_eq_false', Bool.and_eq_true, Bool.or_eq_true,
        Bool.not_true, Bool.not_false, Bool.and_true, Bool.true_and, Bool.and_false, Bool.false_and,
        beq_iff_eq, bne_iff_ne, beq_eq_false_iff_ne, bne_eq_false_iff_eq, decide_eq_true_eq,
        decide_eq_false_iff_not, bv64_zero_ne_one, bv64_allOnes_add_one, rawVec_minCap_three_way,
        Pure.rawVecGrowOneCap, rawVecGrowCapLayout]
      first
      | done | omega | (rw [Nat.mul_comm]; first | done | omega)
      | exact bv64_ushr_eq_zero_of_lt (by omega) (by omega)
      | exact bv64_ofNat_ne_zero_of_pos (by omega) (by omega)
      | exact (bv64_ofNat_ne_zero_of_pos (by omega) (by omega)).symm
      | (rw [evalBinOp_mulhU_w64_eq_zero (by vec_auto_close_nat)]; first | done | rfl | omega)
      | (rw [bv64_umulh_eq_zero (by vec_auto_close_nat)]; first | done | rfl | omega)
      | (rw [bv64_and_signbit_eq_zero_of_lt (by omega)]; first | done | rfl | omega)
      | (rw [bv64_ult_isize_sub_align_false (by omega) (by omega)]; first | done | rfl | omega)
      | (rw [bv64_zext_trunc32_and1_eq_zero (by assumption)]; first | done | rfl)
      | exact bool_and_eq_false_of_left (by
          simp only [ProofLib.V4.W.bits, ProofLib.V4.evalOvfPred, decide_eq_false_iff_not]; vec_auto_norm_bv; omega)
      | (rw [bv64_csinc_ne0_growOne1 (by omega)]; first | done | rfl | omega)
      | (congr 1; vec_auto_close_nat)
      | (try simp only [BitVec.ult, BitVec.ule, BitVec.slt, BitVec.sle, decide_eq_true_eq, decide_eq_false_iff_not]
         vec_auto_close_nat)
      | (apply BitVec.eq_of_toNat_eq; vec_auto_close_nat)
      | (intro hNeq; have hTN := congrArg BitVec.toNat hNeq; revert hTN; vec_auto_norm_bv; first | done | (intro _; omega))
      | rfl | assumption))

syntax "vec_auto_branch_det" : tactic
syntax "vec_auto_branch" : tactic
syntax "vec_auto_drive" : tactic

/-! ## 3. Meta-Driven Signature-Adaptive Stepping Engine -/
meta section
open Lean Meta Elab Tactic
def tryNoRecover (stx : TSyntax `tactic) : TacticM Bool := do
  let s ← saveState
  try
    let errsBefore := (← Core.getMessageLog).toArray.filter (·.severity == .error) |>.size
    Term.withoutErrToSorry <| withoutRecover do evalTactic stx
    if ((← Core.getMessageLog).toArray.filter (·.severity == .error) |>.size) > errsBefore then
      restoreState s; return false
    return true
  catch _ => restoreState s; return false
def solvePureConjunct : TacticM Bool := do
  let tryClose (stx : TSyntax `tactic) : TacticM Bool := do
    let s ← saveState; if (← tryNoRecover stx) && (← getGoals).isEmpty then return true
    restoreState s; return false
  let g ← getMainGoal
  let goalHead? ← g.withContext do return (← instantiateMVars (← g.getType)).getAppFn.constName?
  let isPoolPred := goalHead? == some ``AlignedRawVecPoolOps.CanAlloc || goalHead? == some ``AlignedRawVecPoolOps.CanRealloc ||
    goalHead? == some ``AlignedRawVecPoolOps.CanGrow || goalHead? == some ``IsPow2Align
  if goalHead? == some ``IsPow2Align then
    if ← tryClose (← `(tactic| (simp only [IsPow2Align, BitVec.toNat_ofNat]; decide))) then return true
  if !isPoolPred then if ← tryClose (← `(tactic| vec_auto_arith)) then return true
  for ldecl in (← g.withContext getLCtx) do
    if ldecl.isImplementationDetail then continue
    let hTy ← g.withContext <| instantiateMVars ldecl.type; let hIdent := mkIdent ldecl.userName
    if hTy.isAppOf ``RawVecLayout.ValidPow2 && goalHead? == some ``IsPow2Align then
      if ← tryClose (← `(tactic| (refine Eq.mp ?_ ($hIdent).2.1; congr 1; all_goals vec_auto_arith))) then return true
    if goalHead?.isSome && hTy.getAppFn.constName? == goalHead? then
      if ← tryClose (← `(tactic| (refine Eq.mp ?_ $hIdent; congr 3 <;> vec_auto_arith))) then return true
      if ← tryClose (← `(tactic| (refine Eq.mp ?_ $hIdent; congr 2 <;> vec_auto_arith))) then return true
      if ← tryClose (← `(tactic| (refine Eq.mp ?_ $hIdent; congr 1 <;> vec_auto_arith))) then return true
  return false
partial def splitAndOnly (g : MVarId) : TacticM (List MVarId) := do
  if (← g.withContext <| instantiateMVars (← g.getType)).isAppOf ``And then
    setGoals [g]; evalTactic (← `(tactic| apply And.intro))
    let [g1, g2] ← getGoals | return (← getGoals)
    return (← splitAndOnly g1) ++ (← splitAndOnly g2)
  return [g]
def solvePureGuard : TacticM Bool := do
  let _ ← tryNoRecover (← `(tactic| try simp only [RawVecFinishGrowArity.argsPre, RawVecDoReserveArity.argsPre,
    RawVecTryAllocArity.argsPre, List.reverse, List.reverseAux, List.getD, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.getD_some, BitVec.ofNat_toNat, eq_self, true_and, and_true]))
  if (← getGoals).isEmpty then return true
  let mut rem : List MVarId := []
  for g in (← splitAndOnly (← getMainGoal)) do
    setGoals [g]; if !(← solvePureConjunct) then rem := rem ++ (← getGoals)
  setGoals rem; return rem.isEmpty
def unpackLhsExistsPure : TacticM Unit := do
  for _ in List.range 16 do
    let ok ← if ← tryNoRecover (← `(tactic| rw [emp_sepConj])) then pure true
      else if ← tryNoRecover (← `(tactic| refine sepExists_elim fun _ => ?_)) then pure true
      else if ← tryNoRecover (← `(tactic| (rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun _ => ?_))) then pure true
      else if ← tryNoRecover (← `(tactic| (refine pure_sepConj_elim_left fun hP => ?_; repeat' (rcases hP with ⟨_, hP⟩)))) then pure true
      else if ← tryNoRecover (← `(tactic| (rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hP => ?_; repeat' (rcases hP with ⟨_, hP⟩)))) then pure true
      else pure false
    if !ok then break
def stepOneExtCall : TacticM Bool := do
  let _ ← tryNoRecover (← `(tactic| rw [bv64_minCap_3way_bv_eq (by omega)]))
  let _ ← tryNoRecover (← `(tactic| vec_auto_fold_bv))
  let tryUnpackedCall (stx : TSyntax `tactic) : TacticM Bool := do
    let s ← saveState
    try evalTactic stx
        let hasForall ← match (← getGoals).getLast? with
          | none => pure false | some g => g.withContext do return (← whnfR (← g.getType)).isForall
        if hasForall then restoreState s; return false else return true
    catch _ => restoreState s; return false
  let ok ← if ← tryUnpackedCall (← `(tactic| prog_ext_call! => _)) then pure true
    else if ← tryUnpackedCall (← `(tactic| prog_ext_call! => r)) then pure true
    else if ← tryUnpackedCall (← `(tactic| prog_ext_call! => (r0, r1))) then pure true
    else tryNoRecover (← `(tactic| prog_ext_call!))
  if !ok then return false
  let mut rem : List MVarId := []
  for g in (← getGoals) do
    if ← isProp (← g.withContext <| whnf (← g.getType)) then
      setGoals [g]; if !(← solvePureGuard) then rem := rem ++ (← getGoals)
    else rem := rem ++ [g]
  setGoals rem
  if !(← getGoals).isEmpty then
    try unpackLhsExistsPure catch _ => pure ()
    let _ ← tryNoRecover (← `(tactic| try simp only [bv64_add8_add8, bv64_add8_add16,
      List.reverse, List.reverseAux, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]))
  return true
def runVecAutoBranchDet : TacticM Bool := do
  if ← tryNoRecover (← `(tactic| prog_branch_false by vec_auto_arith)) then return true
  tryNoRecover (← `(tactic| prog_branch_true by vec_auto_arith))
def isCondBrGoal : TacticM Bool := do
  (← getMainGoal).withContext do
    let args := (← whnfR (← (← getMainGoal).getType)).getAppArgs
    if _ : 0 < args.size then
      let rhs := args[args.size - 1]!.consumeMData
      if rhs.isAppOf ``ite || rhs.isAppOf ``dite then return true
      if rhs.isAppOf ``wpTerm then
        for a in rhs.getAppArgs do if a.consumeMData.isAppOf ``Term.condBr then return true
    return false
def runVecAutoDrive (fuel : Nat := 24) : TacticM Unit := do
  for _ in List.range fuel do
    if (← getGoals).isEmpty then return
    let gBefore ← getMainGoal; let tyBefore ← gBefore.withContext gBefore.getType
    let didStep ← try
        evalTactic (← `(tactic| prog_steps))
        if (← getGoals).isEmpty then pure true
        else let gAfter ← getMainGoal; pure (gAfter != gBefore || (← gAfter.withContext gAfter.getType) != tyBefore)
      catch _ => pure false
    let ok ← if didStep then pure true else if ← isCondBrGoal then runVecAutoBranchDet
      else if ← tryNoRecover (← `(tactic| prog_isa_raw)) then pure true
      else if ← stepOneExtCall then pure true else tryNoRecover (← `(tactic| prog_reclaim))
    if !ok then break
end

elab_rules : tactic
  | `(tactic| vec_auto_branch_det) => do if !(← runVecAutoBranchDet) then throwError "vec_auto_branch_det: undecided"
  | `(tactic| vec_auto_branch) => do if !(← runVecAutoBranchDet) then Lean.Elab.Tactic.evalTactic (← `(tactic| split))
  | `(tactic| vec_auto_drive) => runVecAutoDrive 24

/-! ## 4. Boilerplate-Free `lowerSoundWith` & `RawVec` Tactics -/
syntax "vec_auto_stack_le" ident : tactic
syntax "vec_auto_lower_calls" term "," ident : tactic
macro_rules
  | `(tactic| vec_auto_stack_le $hints:ident) =>
    `(tactic| (
      intro d hd; simp only [$hints:ident, List.mem_cons, List.not_mem_nil, or_false] at hd
      repeat' (rcases hd with hEq | hd)
      all_goals
        try (subst hEq)
        try (subst hd)
        simp +zetaDelta only [Arm64ExtCallee.stackOf, rustReallocCallee, rustNoAllocShimCallee,
          rustAllocCallee, deadExtCallee, finishGrowExtCalleeSret, finishGrowExtCalleeSretDyn,
          rawVecGrowAmortizedExtCallee, Arm64ExtCallee.ofAbiCallOk, Arm64ExtCallee.ofAbiCallOkSret,
          rustReallocAlignedPoolSpec, rustNoAllocShimSpec, rustAllocAlignedPoolSpec,
          rawVecFinishGrowBytesSpec, rawVecFinishGrowBytesDynSpec, rawVecGrowAmortizedBytesSpec,
          List.foldr_cons, List.foldr_nil, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
        try (simp only [Nat.max_def]; split <;> omega)
        try omega))
  | `(tactic| vec_auto_lower_calls $hEnvCalls, $hints:ident) =>
    `(tactic| exact Arm64ExtCallee.lowerCallsBridge $hEnvCalls (by
      intro d hd; simp only [$hints:ident, List.mem_cons, List.not_mem_nil, or_false] at hd
      repeat' (rcases hd with hEq | hd)
      all_goals
        try (subst hEq)
        try (subst hd)
        simp +zetaDelta [Arm64ExtCallee.symAddrOf, rustReallocCallee, rustNoAllocShimCallee,
          rustAllocCallee, deadExtCallee, finishGrowExtCalleeSret, finishGrowExtCalleeSretDyn,
          rawVecGrowAmortizedExtCallee, Arm64ExtCallee.ofAbiCallOk, Arm64ExtCallee.ofAbiCallOkSret,
          LinkPlacement.isUndefWeakTarget, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
        try rfl))

section PostPack
variable {B : Type} {block : BitVec 64 → Nat → SepProp} {Heap : B → SepProp}
  {afterGrow : B → Nat → Nat → Nat → B} {elemAlign elemSize oldCap newCap cap1 cap2 : Nat}
  {sretPtr selfPtr oldPtr newPtr ptr capBv : BitVec 64} {bs : List (BitVec 8)} {b : B} {maxReq : Nat} {H ctx : SepProp}
private theorem pack_mono_drop {Buf Dst R drop : SepProp} (hBuf : Buf ⊢ Dst) :
    (Buf ∗ (R ∗ drop)) ⊢ (Dst ∗ R) := sepConj_mono hBuf (sepConj_elim_left _ _)
theorem finish_grow_pack_empty (hpos : 0 < newCap) (hreq : elemSize * newCap ≤ maxReq) (hne : newPtr ≠ 0#64)
    (hal16 : newPtr.toNat % 16 = 0) (hal : newPtr.toNat % elemAlign = 0) (hva : newPtr.toNat + elemSize * newCap ≤ USER_VA_LIMIT) :
    (ptsToU64 sretPtr .full 0#64 ∗ ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 (elemSize * newCap)) ∗
     ptsToU64 (sretPtr + 8#64) .full newPtr ∗ (ptsToUninit newPtr (elemSize * newCap) ∗ block newPtr (elemSize * newCap) ∗ H) ∗
     (ptsToU64 selfPtr .full 0#64 ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr) ∗ ctx) ⊢
      ∃ₛ p : BitVec 64, ptsToU64 sretPtr .full 0#64 ∗ ptsToU64 (sretPtr + 8#64) .full p ∗
        ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 (elemSize * newCap)) ∗
        ptsToU64 selfPtr .full 0#64 ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
        RustVecBufOwnAligned block elemAlign elemSize newCap p [] maxReq ∗ H := by
  refine Entails.trans ?_ (sepExists_intro _ newPtr)
  refine Entails.trans (Q := (ptsToUninit newPtr (elemSize * newCap) ∗ block newPtr (elemSize * newCap)) ∗
    ((ptsToU64 sretPtr .full 0#64 ∗ ptsToU64 (sretPtr + 8#64) .full newPtr ∗ ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 (elemSize * newCap)) ∗
      ptsToU64 selfPtr .full 0#64 ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗ H) ∗ ctx)) (by sep_perm) ?_
  exact Entails.trans (pack_mono_drop (rustVecBufOwnAligned_pack_empty hpos hreq hne hal16 hal hva)) (by sep_perm)
theorem finish_grow_pack_pos (hpos : 0 < newCap) (hbs : bs.length ≤ elemSize * newCap)
    (hreq : elemSize * newCap ≤ maxReq) (hne : newPtr ≠ 0#64) (hal16 : newPtr.toNat % 16 = 0)
    (hal : newPtr.toNat % elemAlign = 0) (hva : newPtr.toNat + elemSize * newCap ≤ USER_VA_LIMIT) :
    (ptsToU64 sretPtr .full 0#64 ∗ ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 (elemSize * newCap)) ∗
     ptsToU64 (sretPtr + 8#64) .full newPtr ∗ (ptsTo newPtr .full bs ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (elemSize * newCap - bs.length) ∗ block newPtr (elemSize * newCap) ∗ H) ∗
     (ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr) ∗ ctx) ⊢
      ∃ₛ p : BitVec 64, ptsToU64 sretPtr .full 0#64 ∗ ptsToU64 (sretPtr + 8#64) .full p ∗
        ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 (elemSize * newCap)) ∗
        ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
        RustVecBufOwnAligned block elemAlign elemSize newCap p bs maxReq ∗ H := by
  refine Entails.trans ?_ (sepExists_intro _ newPtr)
  refine Entails.trans (Q := (ptsTo newPtr .full bs ∗ ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (elemSize * newCap - bs.length) ∗
    block newPtr (elemSize * newCap)) ∗ ((ptsToU64 sretPtr .full 0#64 ∗ ptsToU64 (sretPtr + 8#64) .full newPtr ∗
      ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 (elemSize * newCap)) ∗ ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗
      ptsToU64 (selfPtr + 8#64) .full oldPtr ∗ H) ∗ ctx)) (by sep_perm) ?_
  exact Entails.trans (pack_mono_drop (rustVecBufOwnAligned_pack_pos hpos hbs hreq hne hal16 hal hva)) (by sep_perm)
theorem rawVec_post_pack (hCapBv : capBv = BitVec.ofNat 64 cap2) (hCap1 : cap1 = cap2)
    (hne : selfPtr ≠ 0#64) (hal : selfPtr.toNat % 8 = 0) (hbnd : selfPtr.toNat + 16 ≤ 2 ^ 64) :
    (ptsToU64 (selfPtr + 8#64) .full newPtr ∗ ptsToU64 selfPtr .full capBv ∗
     (RustVecBufOwnAligned block elemAlign elemSize cap1 newPtr bs maxReq ∗ Heap (afterGrow b elemSize oldCap cap1)) ∗ emp ∗ ctx) ⊢
      ∃ₛ p : BitVec 64, RustRawVecAtAligned block elemAlign elemSize selfPtr cap2 p bs maxReq ∗ Heap (afterGrow b elemSize oldCap cap2) := by
  subst hCapBv; subst hCap1; refine Entails.trans ?_ (sepExists_intro _ newPtr)
  refine Entails.trans ?_ (pack_mono_drop (drop := emp ∗ ctx) (rustRawVecAtAligned_pack hne hal hbnd)); sep_perm
theorem rawVec_post_pack_already (hCap : cap1 = cap2) :
    ((RustRawVecAtAligned block elemAlign elemSize selfPtr cap1 newPtr bs maxReq ∗ Heap (afterGrow b elemSize oldCap cap1)) ∗ ctx) ⊢
      ∃ₛ p : BitVec 64, RustRawVecAtAligned block elemAlign elemSize selfPtr cap2 p bs maxReq ∗ Heap (afterGrow b elemSize oldCap cap2) := by
  subst hCap; refine Entails.trans ?_ (sepExists_intro _ newPtr); exact sepConj_elim_left _ _
theorem rawVec_post_pack_noop (hne : selfPtr ≠ 0#64) (hal : selfPtr.toNat % 8 = 0) (hbnd : selfPtr.toNat + 16 ≤ 2 ^ 64) :
    (emp ∗ ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
     RustVecBufOwnAligned block elemAlign elemSize oldCap oldPtr bs maxReq ∗ H ∗ ctx) ⊢
      ∃ₛ p : BitVec 64, RustRawVecAtAligned block elemAlign elemSize selfPtr oldCap p bs maxReq ∗ H := by
  refine Entails.trans ?_ (sepExists_intro _ oldPtr)
  refine Entails.trans ?_ (pack_mono_drop (drop := emp ∗ ctx) (rustRawVecAtAligned_pack hne hal hbnd)); sep_perm
theorem try_alloc_pack_zero {T : Type} [r : SplitElemRep T] (hal1 : 1 ≤ r.layout.elemAlign) (hal64 : r.layout.elemAlign ≤ 65536) :
    (ptsToU64 sretPtr .full 0#64 ∗ ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 r.layout.elemAlign) ∗
     ptsToU64 (sretPtr + 8#64) .full 0#64 ∗ H ∗ ctx) ⊢
      ∃ₛ p : BitVec 64, ⌜p ≠ 0#64 ∧ (False → p.toNat % 16 = 0 ∧ p.toNat % r.layout.elemAlign = 0)⌝ ∗
        ptsToU64 sretPtr .full 0#64 ∗ ptsToU64 (sretPtr + 8#64) .full 0#64 ∗
        ptsToU64 (sretPtr + 16#64) .full p ∗ RustSplitVecBufOwn (T := T) block 0 p [] maxReq ∗ H := by
  refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 r.layout.elemAlign))
  refine pure_sepConj_intro_left ⟨bv64_ofNat_ne_zero_of_pos hal1 (by omega), fun h => False.elim h⟩ ?_
  have hD : (emp : SepProp) ⊢ RustSplitVecBufOwn (T := T) block 0 (BitVec.ofNat 64 r.layout.elemAlign) [] maxReq := by
    rw [RustSplitVecBufOwn.zero_eq]
    refine pure_sepConj_intro_left ⟨Nat.zero_le _, Nat.zero_le _, bv64_ofNat_ne_zero_of_pos hal1 (by omega),
      by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega, fun h => absurd h (Nat.lt_irrefl 0)⟩ ?_
    rw [← emp_sepConj (⌜([] : List T) = []⌝)]; exact pure_sepConj_intro_right rfl Entails.rfl
  refine Entails.trans (Q := emp ∗ ((ptsToU64 sretPtr .full 0#64 ∗ ptsToU64 (sretPtr + 8#64) .full 0#64 ∗
    ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 r.layout.elemAlign) ∗ H) ∗ ctx)) (by sep_perm) ?_
  exact Entails.trans (pack_mono_drop hD) (by sep_perm)
theorem try_alloc_pack_pos {T : Type} [r : SplitElemRep T] {cap : Nat}
    (hcap : 0 < cap) (hreq : r.layout.elemSize * cap ≤ maxReq) (hne : ptr ≠ 0#64)
    (hal16 : ptr.toNat % 16 = 0) (hal : ptr.toNat % r.layout.elemAlign = 0) (hva : ptr.toNat + r.layout.elemSize * cap ≤ USER_VA_LIMIT) :
    (ptsToU64 sretPtr .full 0#64 ∗ ptsToU64 (sretPtr + 16#64) .full ptr ∗
     ptsToU64 (sretPtr + 8#64) .full (BitVec.ofNat 64 cap) ∗
     (ptsToUninit ptr (r.layout.elemSize * cap) ∗ block ptr (r.layout.elemSize * cap) ∗ H) ∗ ctx) ⊢
      ∃ₛ p : BitVec 64, ⌜p ≠ 0#64 ∧ (True → p.toNat % 16 = 0 ∧ p.toNat % r.layout.elemAlign = 0)⌝ ∗
        ptsToU64 sretPtr .full 0#64 ∗ ptsToU64 (sretPtr + 8#64) .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (sretPtr + 16#64) .full p ∗ RustSplitVecBufOwn (T := T) block cap p [] maxReq ∗ H := by
  refine Entails.trans ?_ (sepExists_intro _ ptr); refine pure_sepConj_intro_left ⟨hne, fun _ => ⟨hal16, hal⟩⟩ ?_
  refine Entails.trans (Q := (ptsToUninit ptr (r.layout.elemSize * cap) ∗ block ptr (r.layout.elemSize * cap)) ∗
    ((ptsToU64 sretPtr .full 0#64 ∗ ptsToU64 (sretPtr + 8#64) .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (sretPtr + 16#64) .full ptr ∗ H) ∗ ctx)) (by sep_perm) ?_
  exact Entails.trans (pack_mono_drop (RustSplitVecBufOwn.of_alloc block hcap hne hal16 hal hreq hva)) (by sep_perm)
end PostPack

syntax "vec_auto_norm_recent" : tactic
elab_rules : tactic
  | `(tactic| vec_auto_norm_recent) => do
      for d in ((← (← Lean.Elab.Tactic.getMainGoal).withContext Lean.getLCtx).decls.toList.filterMap id |>.reverse |>.take 5) do
        if d.isImplementationDetail then continue
        let id := Lean.mkIdent d.userName
        let _ ← tryNoRecover (← `(tactic| (
          vec_auto_fold_bv at $id:ident
          try (repeat' (rw [Nat.mod_eq_of_lt (b := 2 ^ 64) (by omega)] at $id:ident)))))

syntax "vec_auto_close_finish_grow_post" : tactic
syntax "vec_auto_close_rawvec_post" : tactic
syntax "vec_auto_close_try_alloc_post" : tactic
syntax "vec_auto_enter_sret_caller" : tactic
syntax "rust_finish_grow_auto" : tactic
syntax "rust_do_reserve_auto" : tactic
syntax "rust_grow_one_auto" : tactic
syntax "rust_grow_exact_auto" : tactic
syntax "rust_try_alloc_auto" : tactic

macro_rules
  | `(tactic| vec_auto_close_finish_grow_post) => `(tactic| (
      dsimp only [matchGprList]; vec_auto_fold_bv
      try simp only [ProofLib.V4.W.bits, ptsTo_encodeLE_w64_eq_ptsToU64, BitVec.toNat_ofNat]
      try (repeat' (rw [Nat.mod_eq_of_lt (b := 2 ^ 64) (by omega)])); vec_auto_norm_recent
      first
      | exact finish_grow_pack_empty (by omega) (by omega) (by assumption) (by assumption) (by first | assumption | omega) (by first | assumption | omega)
      | exact finish_grow_pack_pos (by omega) (by omega) (by omega) (by assumption) (by assumption) (by first | assumption | omega) (by first | assumption | omega)))
  | `(tactic| vec_auto_close_rawvec_post) => `(tactic| (
      dsimp only [matchGprList]; try simp only [ProofLib.V4.W.bits, ptsTo_encodeLE_w64_eq_ptsToU64, BitVec.ofNat_toNat]
      first
      | exact rawVec_post_pack (by vec_auto_arith) (by vec_auto_arith) (by assumption) (by assumption) (by assumption)
      | exact rawVec_post_pack_already (by vec_auto_arith)
      | exact rawVec_post_pack_noop (by assumption) (by assumption) (by assumption)
      | (refine Entails.trans ?_ (sepExists_intro _ _); refine Entails.trans ?_ (sepConj_elim_left _ _); sep_perm)))
  | `(tactic| vec_auto_close_try_alloc_post) => `(tactic| (
      dsimp only [matchGprList]; vec_auto_fold_bv
      try simp only [ProofLib.V4.W.bits, ptsTo_encodeLE_w64_eq_ptsToU64, BitVec.toNat_ofNat]
      try (repeat' (rw [Nat.mod_eq_of_lt (b := 2 ^ 64) (by omega)])); vec_auto_norm_recent
      first
      | exact try_alloc_pack_zero (by omega) (by omega)
      | exact try_alloc_pack_pos (by omega) (by omega) (by assumption) (by assumption) (by first | assumption | omega) (by first | assumption | omega)))
  | `(tactic| vec_auto_enter_sret_caller) => `(tactic| (
      try (
        refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ rustRawVecAtAligned_unpack_hdr)) ?_
        repeat' rw [sepConj_assoc]
        refine pure_sepConj_elim_left fun ⟨hSelfNz, hSelfAl, hSelfBnd⟩ => ?_)
      prog_inline; intro ab hLay
      try (
        prog_alloca_split (ab 0) into [8, 24]
        rw [sepConj_comm, sepConj_assoc]
        refine pure_sepConj_elim_left fun hAbBnd => ?_
        have ⟨hSretNz, hSretAl, hSretBnd⟩ := frameChunksAb_alloca0_sret8_bounds hLay (by decide) (by decide) (by decide) hAbBnd)))
  | `(tactic| rust_finish_grow_auto) => `(tactic| (prog_inline; intro _ _; vec_auto_drive; try vec_auto_close_finish_grow_post))
  | `(tactic| rust_do_reserve_auto) => `(tactic| (vec_auto_enter_sret_caller; vec_auto_drive; try vec_auto_close_rawvec_post))
  | `(tactic| rust_grow_one_auto) => `(tactic| (vec_auto_enter_sret_caller; vec_auto_drive; try vec_auto_close_rawvec_post))
  | `(tactic| rust_grow_exact_auto) => `(tactic| (vec_auto_enter_sret_caller; vec_auto_drive; try vec_auto_close_rawvec_post))
  | `(tactic| rust_try_alloc_auto) => `(tactic| (prog_inline; intro _ _; vec_auto_drive; try vec_auto_close_try_alloc_post))

end VerifiedLibraries.RustStd.VecAuto

end
