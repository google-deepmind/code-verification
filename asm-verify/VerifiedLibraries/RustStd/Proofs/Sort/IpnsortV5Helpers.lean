/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortDefs
public import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortAtoms

/-!
# Shared ProofLib V5 Helpers for `VerifiedLibraries.RustStd.Proofs.Sort`

Provides:
1. Tier-1 `BufCell.read` and `BufCell.write` lemmas specialized to `u64ListBytes`, `u32ListBytes`,
   and `u16ListBytes` (`bufCell_read_u{64,32,16}List[_addr]`, `bufCell_write_u{64,32,16}List[_addr]`).
2. `ptsTo_u{64,32,16}List_va_bound` extracting `stride * xs.length ≤ 2 ^ 48`.
3. Stride-offset and bitfield arithmetic helpers (including heapsort's `bfi x11, x9, #1, #62`
   `2 * i + 1` identity).

Imported **privately** by `Sort/{Heapsort,Median3,Quicksort,Ipnsort}*.lean` so `ProofLib.Arm64.V5`
stays out of downstream callers' public `.olean` cones.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Sort

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4
open ProofLib.Core.V5
open ProofLib.Arm64.V5

/-! ## 1. Little-Endian Decode / Encode Round-Trips -/

theorem val_decodeLE_w64_leBytes64 (v : BitVec 64) :
    Val.decodeLE .w64 (Arm64.leBytes64 v) = .int .w64 v := by
  unfold Val.decodeLE
  dsimp only
  congr 1
  exact AtomSep.Pure.word64OfBytesLE_leBytes64 v

theorem val_decodeLE_w32_leBytes32 (v : BitVec 32) :
    Val.decodeLE .w32 (Arm64.leBytes32 v) = .int .w32 v := by
  unfold Val.decodeLE
  dsimp only
  congr 1
  exact AtomSep.Pure.word32OfBytesLE_leBytes32 v

theorem val_decodeLE_w16_leBytes16 (v : BitVec 16) :
    Val.decodeLE .w16 (Arm64.leBytes16 v) = .int .w16 v := by
  unfold Val.decodeLE Arm64.leBytes16 AsmCore.word16OfBytesLE
  dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h8 : i < 8
  · simp [h8]
  · simp [h8, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]

theorem val_encodeLE_w64 (v : BitVec 64) : Val.encodeLE .w64 (.int .w64 v) = Arm64.leBytes64 v := rfl
theorem val_encodeLE_w32 (v : BitVec 32) : Val.encodeLE .w32 (.int .w32 v) = Arm64.leBytes32 v := rfl
theorem val_encodeLE_w16 (v : BitVec 16) : Val.encodeLE .w16 (.int .w16 v) = Arm64.leBytes16 v := rfl

/-! ## 2. Slice Read / Update Lemmas for `u64ListBytes`, `u32ListBytes`, `u16ListBytes` -/

theorem bv64_sub_base_stride_mul (base : BitVec 64) {stride i : Nat} (hi : stride * i < 2 ^ 64) :
    ((base + BitVec.ofNat 64 (stride * i)) - base).toNat = stride * i := by
  have heq : (base + BitVec.ofNat 64 (stride * i)) - base = BitVec.ofNat 64 (stride * i) := by bv_omega
  rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi]

theorem u64ListBytes_drop_take_eight (xs : List (BitVec 64)) {i : Nat} (hi : i < xs.length) :
    ((u64ListBytes xs).drop (8 * i)).take 8 = Arm64.leBytes64 xs[i] := by
  have hdecomp := list_decompose xs i hi
  have hlenTake : (u64ListBytes (xs.take i)).length = 8 * i := by
    rw [u64ListBytes_length, List.length_take]; omega
  conv => lhs; rw [hdecomp]
  rw [u64ListBytes_append, u64ListBytes_append, u64ListBytes_cons, u64ListBytes_nil,
    List.append_nil, List.append_assoc, ← hlenTake, List.drop_left]
  have hlen8 : (Arm64.leBytes64 xs[i]).length = 8 := rfl
  exact List.take_left' hlen8

theorem updateBytes_u64ListBytes (xs : List (BitVec 64)) {i : Nat} (hi : i < xs.length)
    (v : BitVec 64) :
    updateBytes (u64ListBytes xs) (8 * i) (Arm64.leBytes64 v) = u64ListBytes (xs.set i v) := by
  unfold updateBytes
  have hdecomp := list_decompose xs i hi
  have hset := list_set_decompose xs i v hi
  have hlenTake : (u64ListBytes (xs.take i)).length = 8 * i := by
    rw [u64ListBytes_length, List.length_take]; omega
  have hlen8 : (Arm64.leBytes64 xs[i]).length = 8 := rfl
  have hlen8v : (Arm64.leBytes64 v).length = 8 := rfl
  have hlenPre : (u64ListBytes (xs.take i) ++ Arm64.leBytes64 xs[i]).length = 8 * i + 8 := by
    rw [List.length_append, hlenTake, hlen8]
  rw [hset, u64ListBytes_append, u64ListBytes_append, u64ListBytes_cons, u64ListBytes_nil,
    List.append_nil]
  have hbytes : u64ListBytes xs =
      (u64ListBytes (xs.take i) ++ Arm64.leBytes64 xs[i]) ++ u64ListBytes (xs.drop (i + 1)) := by
    conv => lhs; rw [hdecomp]
    rw [u64ListBytes_append, u64ListBytes_append, u64ListBytes_cons, u64ListBytes_nil,
      List.append_nil]
  have htake : (u64ListBytes xs).take (8 * i) = u64ListBytes (xs.take i) := by
    rw [hbytes, List.append_assoc, ← hlenTake, List.take_left]
  have hdrop : (u64ListBytes xs).drop (8 * i + (Arm64.leBytes64 v).length) =
      u64ListBytes (xs.drop (i + 1)) := by
    rw [hlen8v, hbytes, ← hlenPre, List.drop_left]
  rw [htake, hdrop, List.append_assoc]

theorem u32ListBytes_drop_take_four (xs : List (BitVec 32)) {i : Nat} (hi : i < xs.length) :
    ((u32ListBytes xs).drop (4 * i)).take 4 = Arm64.leBytes32 xs[i] := by
  have hdecomp := list_decompose xs i hi
  have hlenTake : (u32ListBytes (xs.take i)).length = 4 * i := by
    rw [u32ListBytes_length, List.length_take]; omega
  conv => lhs; rw [hdecomp]
  rw [u32ListBytes_append, u32ListBytes_append, u32ListBytes_cons, u32ListBytes_nil,
    List.append_nil, List.append_assoc, ← hlenTake, List.drop_left]
  have hlen4 : (Arm64.leBytes32 xs[i]).length = 4 := rfl
  rw [← hlen4, List.take_left]

theorem updateBytes_u32ListBytes (xs : List (BitVec 32)) {i : Nat} (hi : i < xs.length)
    (v : BitVec 32) :
    updateBytes (u32ListBytes xs) (4 * i) (Arm64.leBytes32 v) = u32ListBytes (xs.set i v) := by
  unfold updateBytes
  have hdecomp := list_decompose xs i hi
  have hset := list_set_decompose xs i v hi
  have hlenTake : (u32ListBytes (xs.take i)).length = 4 * i := by
    rw [u32ListBytes_length, List.length_take]; omega
  have hlen4 : (Arm64.leBytes32 xs[i]).length = 4 := rfl
  have hlen4v : (Arm64.leBytes32 v).length = 4 := rfl
  have hlenPre : (u32ListBytes (xs.take i) ++ Arm64.leBytes32 xs[i]).length = 4 * i + 4 := by
    rw [List.length_append, hlenTake, hlen4]
  rw [hset, u32ListBytes_append, u32ListBytes_append, u32ListBytes_cons, u32ListBytes_nil,
    List.append_nil]
  have hbytes : u32ListBytes xs =
      (u32ListBytes (xs.take i) ++ Arm64.leBytes32 xs[i]) ++ u32ListBytes (xs.drop (i + 1)) := by
    conv => lhs; rw [hdecomp]
    rw [u32ListBytes_append, u32ListBytes_append, u32ListBytes_cons, u32ListBytes_nil,
      List.append_nil]
  have htake : (u32ListBytes xs).take (4 * i) = u32ListBytes (xs.take i) := by
    rw [hbytes, List.append_assoc, ← hlenTake, List.take_left]
  have hdrop : (u32ListBytes xs).drop (4 * i + (Arm64.leBytes32 v).length) =
      u32ListBytes (xs.drop (i + 1)) := by
    rw [hlen4v, hbytes, ← hlenPre, List.drop_left]
  rw [htake, hdrop, List.append_assoc]

theorem u16ListBytes_drop_take_two (xs : List (BitVec 16)) {i : Nat} (hi : i < xs.length) :
    ((u16ListBytes xs).drop (2 * i)).take 2 = Arm64.leBytes16 xs[i] := by
  have hdecomp := list_decompose xs i hi
  have hlenTake : (u16ListBytes (xs.take i)).length = 2 * i := by
    rw [u16ListBytes_length, List.length_take]; omega
  conv => lhs; rw [hdecomp]
  rw [u16ListBytes_append, u16ListBytes_append, u16ListBytes_cons, u16ListBytes_nil,
    List.append_nil, List.append_assoc, ← hlenTake, List.drop_left]
  have hlen2 : (Arm64.leBytes16 xs[i]).length = 2 := rfl
  rw [← hlen2, List.take_left]

theorem updateBytes_u16ListBytes (xs : List (BitVec 16)) {i : Nat} (hi : i < xs.length)
    (v : BitVec 16) :
    updateBytes (u16ListBytes xs) (2 * i) (Arm64.leBytes16 v) = u16ListBytes (xs.set i v) := by
  unfold updateBytes
  have hdecomp := list_decompose xs i hi
  have hset := list_set_decompose xs i v hi
  have hlenTake : (u16ListBytes (xs.take i)).length = 2 * i := by
    rw [u16ListBytes_length, List.length_take]; omega
  have hlen2 : (Arm64.leBytes16 xs[i]).length = 2 := rfl
  have hlen2v : (Arm64.leBytes16 v).length = 2 := rfl
  have hlenPre : (u16ListBytes (xs.take i) ++ Arm64.leBytes16 xs[i]).length = 2 * i + 2 := by
    rw [List.length_append, hlenTake, hlen2]
  rw [hset, u16ListBytes_append, u16ListBytes_append, u16ListBytes_cons, u16ListBytes_nil,
    List.append_nil]
  have hbytes : u16ListBytes xs =
      (u16ListBytes (xs.take i) ++ Arm64.leBytes16 xs[i]) ++ u16ListBytes (xs.drop (i + 1)) := by
    conv => lhs; rw [hdecomp]
    rw [u16ListBytes_append, u16ListBytes_append, u16ListBytes_cons, u16ListBytes_nil,
      List.append_nil]
  have htake : (u16ListBytes xs).take (2 * i) = u16ListBytes (xs.take i) := by
    rw [hbytes, List.append_assoc, ← hlenTake, List.take_left]
  have hdrop : (u16ListBytes xs).drop (2 * i + (Arm64.leBytes16 v).length) =
      u16ListBytes (xs.drop (i + 1)) := by
    rw [hlen2v, hbytes, ← hlenPre, List.drop_left]
  rw [htake, hdrop, List.append_assoc]

/-! ## 3. Tier-1 `BufCell` Read & Write Lemmas -/

theorem bufCell_read_u64List_addr (base addr : BitVec 64) (dq : Dfrac) (xs : List (BitVec 64))
    {i : Nat} (hAddr : addr = base + BitVec.ofNat 64 (8 * i))
    (hi : i < xs.length) (hBound : 8 * xs.length ≤ 2 ^ 64) :
    (BufCell.init base dq (u64ListBytes xs)).read addr .w64 = some (.int .w64 xs[i]) := by
  subst hAddr
  unfold BufCell.read
  have hlen : (u64ListBytes xs).length = 8 * xs.length := u64ListBytes_length xs
  have hoff : ((base + BitVec.ofNat 64 (8 * i)) - base).toNat = 8 * i :=
    bv64_sub_base_stride_mul base (by omega)
  simp only [hoff, MemW.bytes, hlen]
  have hcond : 8 * xs.length ≤ 2 ^ 64 ∧ 8 * i + 8 ≤ 8 * xs.length := ⟨hBound, by omega⟩
  simp only [hcond, and_self, ↓reduceIte]
  rw [u64ListBytes_drop_take_eight xs hi, val_decodeLE_w64_leBytes64]

theorem bufCell_write_u64List_addr (base addr : BitVec 64) (xs : List (BitVec 64))
    {i : Nat} (v : BitVec 64) (hAddr : addr = base + BitVec.ofNat 64 (8 * i))
    (hi : i < xs.length) (hBound : 8 * xs.length ≤ 2 ^ 64) :
    (BufCell.init base .full (u64ListBytes xs)).write addr .w64 (.int .w64 v) =
      some [BufCell.init base .full (u64ListBytes (xs.set i v))] := by
  subst hAddr
  unfold BufCell.write
  have hlen : (u64ListBytes xs).length = 8 * xs.length := u64ListBytes_length xs
  have hoff : ((base + BitVec.ofNat 64 (8 * i)) - base).toNat = 8 * i :=
    bv64_sub_base_stride_mul base (by omega)
  simp only [hoff, MemW.bytes, hlen]
  have hcond : 8 * xs.length ≤ 2 ^ 64 ∧ 8 * i + 8 ≤ 8 * xs.length := ⟨hBound, by omega⟩
  simp only [hcond, and_self, ↓reduceIte, val_encodeLE_w64]
  rw [updateBytes_u64ListBytes xs hi v]

theorem bufCell_read_u32List_addr (base addr : BitVec 64) (dq : Dfrac) (xs : List (BitVec 32))
    {i : Nat} (hAddr : addr = base + BitVec.ofNat 64 (4 * i))
    (hi : i < xs.length) (hBound : 4 * xs.length ≤ 2 ^ 64) :
    (BufCell.init base dq (u32ListBytes xs)).read addr .w32 = some (.int .w32 xs[i]) := by
  subst hAddr
  unfold BufCell.read
  have hlen : (u32ListBytes xs).length = 4 * xs.length := u32ListBytes_length xs
  have hoff : ((base + BitVec.ofNat 64 (4 * i)) - base).toNat = 4 * i :=
    bv64_sub_base_stride_mul base (by omega)
  simp only [hoff, MemW.bytes, hlen]
  have hcond : 4 * xs.length ≤ 2 ^ 64 ∧ 4 * i + 4 ≤ 4 * xs.length := ⟨hBound, by omega⟩
  simp only [hcond, and_self, ↓reduceIte]
  rw [u32ListBytes_drop_take_four xs hi, val_decodeLE_w32_leBytes32]

theorem bufCell_write_u32List_addr (base addr : BitVec 64) (xs : List (BitVec 32))
    {i : Nat} (v : BitVec 32) (hAddr : addr = base + BitVec.ofNat 64 (4 * i))
    (hi : i < xs.length) (hBound : 4 * xs.length ≤ 2 ^ 64) :
    (BufCell.init base .full (u32ListBytes xs)).write addr .w32 (.int .w32 v) =
      some [BufCell.init base .full (u32ListBytes (xs.set i v))] := by
  subst hAddr
  unfold BufCell.write
  have hlen : (u32ListBytes xs).length = 4 * xs.length := u32ListBytes_length xs
  have hoff : ((base + BitVec.ofNat 64 (4 * i)) - base).toNat = 4 * i :=
    bv64_sub_base_stride_mul base (by omega)
  simp only [hoff, MemW.bytes, hlen]
  have hcond : 4 * xs.length ≤ 2 ^ 64 ∧ 4 * i + 4 ≤ 4 * xs.length := ⟨hBound, by omega⟩
  simp only [hcond, and_self, ↓reduceIte, val_encodeLE_w32]
  rw [updateBytes_u32ListBytes xs hi v]

theorem bufCell_read_u16List_addr (base addr : BitVec 64) (dq : Dfrac) (xs : List (BitVec 16))
    {i : Nat} (hAddr : addr = base + BitVec.ofNat 64 (2 * i))
    (hi : i < xs.length) (hBound : 2 * xs.length ≤ 2 ^ 64) :
    (BufCell.init base dq (u16ListBytes xs)).read addr .w16 = some (.int .w16 xs[i]) := by
  subst hAddr
  unfold BufCell.read
  have hlen : (u16ListBytes xs).length = 2 * xs.length := u16ListBytes_length xs
  have hoff : ((base + BitVec.ofNat 64 (2 * i)) - base).toNat = 2 * i :=
    bv64_sub_base_stride_mul base (by omega)
  simp only [hoff, MemW.bytes, hlen]
  have hcond : 2 * xs.length ≤ 2 ^ 64 ∧ 2 * i + 2 ≤ 2 * xs.length := ⟨hBound, by omega⟩
  simp only [hcond, and_self, ↓reduceIte]
  rw [u16ListBytes_drop_take_two xs hi, val_decodeLE_w16_leBytes16]

theorem bufCell_write_u16List_addr (base addr : BitVec 64) (xs : List (BitVec 16))
    {i : Nat} (v : BitVec 16) (hAddr : addr = base + BitVec.ofNat 64 (2 * i))
    (hi : i < xs.length) (hBound : 2 * xs.length ≤ 2 ^ 64) :
    (BufCell.init base .full (u16ListBytes xs)).write addr .w16 (.int .w16 v) =
      some [BufCell.init base .full (u16ListBytes (xs.set i v))] := by
  subst hAddr
  unfold BufCell.write
  have hlen : (u16ListBytes xs).length = 2 * xs.length := u16ListBytes_length xs
  have hoff : ((base + BitVec.ofNat 64 (2 * i)) - base).toNat = 2 * i :=
    bv64_sub_base_stride_mul base (by omega)
  simp only [hoff, MemW.bytes, hlen]
  have hcond : 2 * xs.length ≤ 2 ^ 64 ∧ 2 * i + 2 ≤ 2 * xs.length := ⟨hBound, by omega⟩
  simp only [hcond, and_self, ↓reduceIte, val_encodeLE_w16]
  rw [updateBytes_u16ListBytes xs hi v]

/-! ## 4. Bitfield, CLZ, VA Bounds, & Shift Helpers for Heapsort, Ipnsort, & Indexing -/

theorem ptsTo_u64List_va_bound (base : BitVec 64) (dq : Dfrac) (xs : List (BitVec 64)) :
    ptsTo base dq (u64ListBytes xs) ⊢ ⌜8 * xs.length ≤ 2 ^ 48⌝ := by
  cases xs with
  | nil => exact pure_intro (by simp)
  | cons a rest =>
    have hne : u64ListBytes (a :: rest) ≠ [] := by
      intro h
      have hlen := congrArg List.length h
      rw [u64ListBytes_length] at hlen
      simp at hlen
    refine Entails.trans (ptsTo_va_bound hne) (pure_elim fun h => ?_)
    rw [u64ListBytes_length] at h
    unfold USER_VA_LIMIT at h
    exact pure_intro (by omega)

theorem ptsTo_u32List_va_bound (base : BitVec 64) (dq : Dfrac) (xs : List (BitVec 32)) :
    ptsTo base dq (u32ListBytes xs) ⊢ ⌜4 * xs.length ≤ 2 ^ 48⌝ := by
  cases xs with
  | nil => exact pure_intro (by simp)
  | cons a rest =>
    have hne : u32ListBytes (a :: rest) ≠ [] := by
      intro h
      have hlen := congrArg List.length h
      rw [u32ListBytes_length] at hlen
      simp at hlen
    refine Entails.trans (ptsTo_va_bound hne) (pure_elim fun h => ?_)
    rw [u32ListBytes_length] at h
    unfold USER_VA_LIMIT at h
    exact pure_intro (by omega)

theorem ptsTo_u16List_va_bound (base : BitVec 64) (dq : Dfrac) (xs : List (BitVec 16)) :
    ptsTo base dq (u16ListBytes xs) ⊢ ⌜2 * xs.length ≤ 2 ^ 48⌝ := by
  cases xs with
  | nil => exact pure_intro (by simp)
  | cons a rest =>
    have hne : u16ListBytes (a :: rest) ≠ [] := by
      intro h
      have hlen := congrArg List.length h
      rw [u16ListBytes_length] at hlen
      simp at hlen
    refine Entails.trans (ptsTo_va_bound hne) (pure_elim fun h => ?_)
    rw [u16ListBytes_length] at h
    unfold USER_VA_LIMIT at h
    exact pure_intro (by omega)

theorem bvClz64_eq_clz_toNat (v : BitVec 64) : ProofLib.V4.bvClz v = v.clz.toNat := by
  have h : ∀ k, ProofLib.V4.bvClz.go v (k + 1) = (BitVec.clzAuxRec v k).toNat := by
    intro k
    induction k with
    | zero => simp only [ProofLib.V4.bvClz.go, BitVec.clzAuxRec]; split <;> rfl
    | succ k ih =>
      simp only [ProofLib.V4.bvClz.go, BitVec.clzAuxRec]
      split
      · simp only [BitVec.toNat_ofNat]; omega
      · exact ih
  rw [BitVec.clz_eq_clzAuxRec]
  exact h 63

theorem ipnsortLimit_bv64_eq (x : BitVec 64) :
    ((BitVec.truncate 32 (BitVec.ofNat 64 (ProofLib.V4.bvClz (x ||| 1#64))) <<< 1) ^^^ 0x7e#32).toNat =
      Pure.ipnsortLimit x.toNat := by
  rw [bvClz64_eq_clz_toNat]
  exact Pure.ipnsortLimit_clz_eq x

/-- Heapsort's `bfi x11, x9, #1, #62` with `x11 = 1#64` computes `2 * i + 1` for `i < 2 ^ 62`. -/
theorem bv64_bfi_two_mul_add_one {i : Nat} (hi : i < 2 ^ 62) :
    ((1#64 &&& ~~~((BitVec.allOnes 64 >>> (64 - 62)) <<< 1)) |||
      ((BitVec.ofNat 64 i &&& (BitVec.allOnes 64 >>> (64 - 62))) <<< 1)) =
      BitVec.ofNat 64 (2 * i + 1) := by
  have h1 : ((BitVec.allOnes 64 >>> (64 - 62)) <<< 1) = 0x7ffffffffffffffe#64 := by decide
  have h2 : (BitVec.allOnes 64 >>> (64 - 62)) = 0x3fffffffffffffff#64 := by decide
  rw [h1, h2]
  have hmask : BitVec.ofNat 64 i &&& 0x3fffffffffffffff#64 = BitVec.ofNat 64 i := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
    have hpow : (0x3fffffffffffffff : Nat) % 2 ^ 64 = 2 ^ 62 - 1 := by decide
    rw [hpow, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hi]
  rw [hmask]
  have hbase : (1#64 &&& ~~~0x7ffffffffffffffe#64) = 1#64 := by decide
  rw [hbase]
  apply BitVec.eq_of_toNat_eq
  have heven : (BitVec.ofNat 64 i <<< 1).toNat = 2 * i := by
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [BitVec.toNat_or, heven, show (1#64).toNat = 1 from rfl,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hor : 1 ||| (2 * i) = 2 * i + 1 := by
    apply Nat.eq_of_testBit_eq
    intro k
    cases k with
    | zero => simp [Nat.testBit_zero]
    | succ k' =>
      rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
      have h1div : (1 : Nat) / 2 = 0 := by omega
      rw [h1div, Nat.zero_testBit, Bool.false_or]
      have hd : (2 * i + 1) / 2 = i := by omega
      have hd2 : (2 * i) / 2 = i := by omega
      rw [hd, hd2]
  exact hor

theorem bv64_ofNat_shl3 {i : Nat} (hi : 8 * i < 2 ^ 64) :
    BitVec.ofNat 64 i <<< 3 = BitVec.ofNat 64 (8 * i) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt (by omega)]
  omega

theorem bv64_ofNat_shl2 {i : Nat} (hi : 4 * i < 2 ^ 64) :
    BitVec.ofNat 64 i <<< 2 = BitVec.ofNat 64 (4 * i) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt (by omega)]
  omega

theorem bv64_ofNat_shl1 {i : Nat} (hi : 2 * i < 2 ^ 64) :
    BitVec.ofNat 64 i <<< 1 = BitVec.ofNat 64 (2 * i) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt (by omega)]
  omega

end VerifiedLibraries.RustStd.Sort

end
