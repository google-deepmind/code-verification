/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortPairDefs
public import VerifiedLibraries.RustStd.Generated.Sort.QuicksortU32U32Decomp
public import VerifiedLibraries.RustStd.Proofs.Sort.QuicksortU32U32Net

/-! # Bidirectional Merge, Pivot Selection, & Ancestor Check for `quicksort<(u32, u32)>` (ProofLib V5)

Proves the `BufReaches` → `wpBlockTerm` bridge, `bidirectional_merge` (`blk 113..122` → `blk 123`),
pivot selection (`blk 72..80` → `blk 81`/`blk 82`), and ancestor-pivot check
(`blk 82..84, 92` → `blk 85`/`blk 93`) for `quicksortU32U32_l2`. -/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.Sort.QuicksortU32U32

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.RustStd.Pure VerifiedLibraries.RustStd.Sort
open VerifiedLibraries.RustStd.Generated.Sort.QuicksortU32U32Decomp

/-! ## Section 1: Shared BitVec/Slice Helpers & `BufReaches` → `wpBlockTerm` Bridge -/

public theorem or_zero_left_32 (x : BitVec 32) : (0x0#32 : BitVec 32) ||| x = x := by bv_solve
public theorem bv_ofNat_shr3 {k : Nat} (hk : k < 2 ^ 64) : BitVec.ofNat 64 k >>> 3 = BitVec.ofNat 64 (k / 8) := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (by omega : k / 8 < 2 ^ 64), Nat.shiftRight_eq_div_pow]
public theorem bv_ofNat_shl5 {k : Nat} (hk : 32 * k < 2 ^ 64) : BitVec.ofNat 64 k <<< 5 = BitVec.ofNat 64 (8 * (4 * k)) := by
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt (by omega : 8 * (4 * k) < 2 ^ 64), Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.shiftLeft_eq]; omega
public theorem bv_ofNat_mul56 {k : Nat} (hk : 56 * k < 2 ^ 64) :
    BitVec.ofNat 64 k * (56#64 : BitVec 64) = BitVec.ofNat 64 (8 * (7 * k)) := by
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt (by omega : 8 * (7 * k) < 2 ^ 64), Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]; omega
public theorem bv_toNat_add_of_noWrap {p : BitVec 64} {a : Nat} (h : p.toNat + a < 2 ^ 64) :
    (p + BitVec.ofNat 64 a).toNat = p.toNat + a := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
public theorem bv_add_ule_of_noWrap {p : BitVec 64} {a b : Nat}
    (ha : p.toNat + a < 2 ^ 64) (hb : p.toNat + b < 2 ^ 64) :
    (p + BitVec.ofNat 64 a).ule (p + BitVec.ofNat 64 b) = decide (a ≤ b) := by
  rw [BitVec.ule_eq_decide, bv_toNat_add_of_noWrap ha, bv_toNat_add_of_noWrap hb]
  by_cases h : a ≤ b <;> simp [h] <;> omega
public theorem bv_add_ofNat (p : BitVec 64) (a b : Nat) :
    (p + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc]; congr 1; exact (BitVec.ofNat_add a b).symm
public theorem bv_sub_ofNat (p : BitVec 64) {a b : Nat} (h : b ≤ a) :
    (p + BitVec.ofNat 64 a) - BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a - b) := by
  have h1 : BitVec.ofNat 64 a = BitVec.ofNat 64 (a - b) + BitVec.ofNat 64 b := by
    rw [← BitVec.ofNat_add]; congr 1; omega
  rw [h1, ← BitVec.add_assoc]; bv_solve
public theorem bv_add_neg8 (p : BitVec 64) {a : Nat} (h : 8 ≤ a) :
    (p + BitVec.ofNat 64 a) + 0xfffffffffffffff8#64 = p + BitVec.ofNat 64 (a - 8) := by
  have h1 : BitVec.ofNat 64 a = BitVec.ofNat 64 (a - 8) + 8#64 := by
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]; congr 1; omega
  rw [h1, ← BitVec.add_assoc]; bv_solve
public theorem bv_add_sub_cancel (p : BitVec 64) (a : Nat) : (p + BitVec.ofNat 64 a) - p = BitVec.ofNat 64 a := by bv_solve
public theorem bv_trunc32_sub1_zext64 {n : Nat} (h1 : 1 ≤ n) (h2 : n < 2 ^ 32) :
    ((BitVec.ofNat 64 n).truncate 32 - (1#32 : BitVec 32)).zeroExtend 64 = BitVec.ofNat 64 (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  have hlt64 : n < 2 ^ 64 := by omega
  have hsub : ((BitVec.ofNat 64 n).truncate 32 - (1#32 : BitVec 32)).toNat = n - 1 := by
    simp only [BitVec.toNat_sub, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hlt64, Nat.mod_eq_of_lt h2, show (1#32 : BitVec 32).toNat = 1 from rfl]
    omega
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, hsub, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : n - 1 < 2 ^ 64)]
public theorem bv_trunc32_zext64_ofNat {n : Nat} (h : n < 2 ^ 32) :
    ((BitVec.ofNat 64 n).truncate 32).zeroExtend 64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt h]
public theorem bv_and1_eq0 (n : Nat) (hn : n < 2 ^ 64) :
    ((BitVec.ofNat 64 n &&& 1#64) == 0#64) = decide (n % 2 = 0) := by
  have hto : (BitVec.ofNat 64 n &&& 1#64).toNat = n % 2 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
    change n &&& 1 = n % 2
    rw [Nat.and_one_is_mod]
  by_cases h : n % 2 = 0
  · have heq : (BitVec.ofNat 64 n &&& 1#64) = 0#64 := BitVec.eq_of_toNat_eq (by rw [hto, h]; rfl)
    simp [heq, h]
  · have hne : (BitVec.ofNat 64 n &&& 1#64) ≠ 0#64 := fun heq => h (by have := congrArg BitVec.toNat heq; rw [hto] at this; exact this)
    simp [beq_eq_false_iff_ne.mpr hne, h]
public theorem bv_add_not_sub1 {len k : Nat} (hk : k < len) :
    BitVec.ofNat 64 len + (0#64 ||| ~~~(BitVec.ofNat 64 k)) = BitVec.ofNat 64 (len - (k + 1)) := by
  rw [or_zero_left_64]
  have h1 : BitVec.ofNat 64 len = BitVec.ofNat 64 (len - (k + 1)) + (BitVec.ofNat 64 k + 1#64) := by
    rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add, ← BitVec.ofNat_add]; congr 1; omega
  rw [h1]; bv_solve
public theorem bv_sub_ofNat_eq {a b : Nat} (hba : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64), Nat.mod_eq_of_lt (by omega : a - b < 2 ^ 64)]
  omega
public theorem bv_xor1_bool (b : Bool) :
    ((if b then (1#32 : BitVec 32) else 0#32) ^^^ 1#32) = if !b then 1#32 else 0#32 := by
  cases b <;> decide
public theorem bv_zext_bool_add (n : Nat) (b : Bool) :
    BitVec.ofNat 64 n + (if b then (1#32 : BitVec 32) else 0#32).zeroExtend 64 =
      BitVec.ofNat 64 (n + if b then 1 else 0) := by
  cases b
  · simp
  · simp only [↓reduceIte, show (1#32 : BitVec 32).zeroExtend 64 = BitVec.ofNat 64 1 from rfl, BitVec.ofNat_add]
public theorem bv_trunc32_zext64_32 (x : BitVec 32) : (x.zeroExtend 64).truncate 32 = x := by bv_solve
public theorem bv_zext32_shl3_bool (b : Bool) :
    ((if b then (1#32 : BitVec 32) else 0#32).zeroExtend 64 <<< 3) =
      BitVec.ofNat 64 (8 * if b then 1 else 0) := by
  cases b <;> decide
public theorem bv_ashr63_shl63_bool (b : Bool) :
    (((if b then (1#32 : BitVec 32) else 0#32).zeroExtend 64 <<< 63).sshiftRight 63) =
      if b then 0xffffffffffffffff#64 else 0#64 := by
  cases b <;> decide
public theorem bv_ashr63_shl63_not_bool (b : Bool) :
    (((if !b then (1#32 : BitVec 32) else 0#32).zeroExtend 64 <<< 63).sshiftRight 63) =
      if !b then 0xffffffffffffffff#64 else 0#64 := by
  cases b <;> decide
public theorem bv_shl3_neg1_or_0 (c : Bool) :
    ((if c then (0xffffffffffffffff#64 : BitVec 64) else 0#64) <<< 3) =
      if c then 0xfffffffffffffff8#64 else 0#64 := by
  cases c <;> decide

public theorem word64OfBytesLE_leBytes64_0 (v : BitVec 64) : Arm64.word64OfBytesLE (Arm64.leBytes64 v) 0 = v :=
  AtomSep.Pure.word64OfBytesLE_leBytes64 v

public theorem flatMap_leBytes64_length (xs : List (BitVec 64)) : (xs.flatMap Arm64.leBytes64).length = 8 * xs.length := by
  induction xs with
  | nil => simp
  | cons a tl ih => simp [List.flatMap_cons, ih]; omega

public theorem decodeU32PairSlice_flatMap_leBytes64 (xs : List (BitVec 64)) :
    decodeU32PairSlice (xs.flatMap Arm64.leBytes64) = xs.map unpack64 := by
  induction xs with
  | nil => rfl
  | cons a tl ih =>
    have hlen : (Arm64.leBytes64 a).length = 8 := by simp [Arm64.leBytes64]
    rw [List.flatMap_cons, decodeU32PairSlice_append _ _ (by omega), ih, List.map_cons]
    have h1 : (decodeU32PairSlice (Arm64.leBytes64 a)).length = 1 := by simp [decodeU32PairSlice_length_div, hlen]
    rcases h : decodeU32PairSlice (Arm64.leBytes64 a) with _ | ⟨p, _ | ⟨_, _⟩⟩
    · simp [h] at h1
    · have hg := decodeU32PairSlice_getElem_at (Arm64.leBytes64 a) 0 (by omega)
      simp only [h, List.getElem_cons_zero] at hg
      rw [List.singleton_append, hg, ← unpack64_word64OfBytesLE, word64OfBytesLE_leBytes64_0]
    · simp [h] at h1

public theorem leBytes64_len' (v : BitVec 64) : (Arm64.leBytes64 v).length = 8 := by simp [Arm64.leBytes64]
public theorem encodeLE_w64_len (v : BitVec 64) : (Val.encodeLE .w64 (.int .w64 v)).length = 8 := by
  simp [Val.encodeLE, Arm64.leBytes64]

public theorem ule_sub_select_of_lo_ne (a b : BitVec 64) (hne : a.truncate 32 ≠ b.truncate 32) :
    (if (b.truncate 32).ule (a.truncate 32) = true then (0#32 : BitVec 32) else 1#32) =
      if pairLt64 a b then 1#32 else 0#32 := by
  rw [BitVec.ule_eq_decide]; unfold pairLt64
  have hneq : (a.truncate 32 == b.truncate 32) = false := beq_eq_false_iff_ne.mpr hne
  simp only [hneq, Bool.false_eq_true, ↓reduceIte]
  by_cases hlt : (a.truncate 32).toNat < (b.truncate 32).toNat
  · have hge : ¬ ((b.truncate 32).toNat ≤ (a.truncate 32).toNat) := by omega
    simp only [hlt, hge, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
  · have hge : (b.truncate 32).toNat ≤ (a.truncate 32).toNat := by omega
    simp only [hlt, hge, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]

public theorem ule_sub_select_of_lo_eq (a b : BitVec 64) (heq : a.truncate 32 = b.truncate 32) :
    (if ((b >>> 32).truncate 32).ule ((a >>> 32).truncate 32) = true then (0#32 : BitVec 32) else 1#32) =
      if pairLt64 a b then 1#32 else 0#32 := by
  rw [BitVec.ule_eq_decide]; unfold pairLt64
  simp only [heq, beq_self_eq_true, ↓reduceIte]
  by_cases hlt : ((a >>> 32).truncate 32).toNat < ((b >>> 32).truncate 32).toNat
  · have hge : ¬ (((b >>> 32).truncate 32).toNat ≤ ((a >>> 32).truncate 32).toNat) := by omega
    simp only [hlt, hge, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
  · have hge : ((b >>> 32).truncate 32).toNat ≤ ((a >>> 32).truncate 32).toNat := by omega
    simp only [hlt, hge, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]

public theorem getD_drop_take {bs : List (BitVec 8)} {off len k : Nat} (hk : k < len) :
    ((bs.drop off).take len).getD k 0#8 = bs.getD (off + k) 0#8 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk, List.getElem?_drop, List.getD_eq_getElem?_getD]

public theorem word32OfBytesLE_ext {b1 b2 : List (BitVec 8)} {o1 o2 : Nat}
    (h0 : b1.getD o1 0#8 = b2.getD o2 0#8) (h1 : b1.getD (o1 + 1) 0#8 = b2.getD (o2 + 1) 0#8)
    (h2 : b1.getD (o1 + 2) 0#8 = b2.getD (o2 + 2) 0#8) (h3 : b1.getD (o1 + 3) 0#8 = b2.getD (o2 + 3) 0#8) :
    Arm64.word32OfBytesLE b1 o1 = Arm64.word32OfBytesLE b2 o2 := by
  unfold Arm64.word32OfBytesLE; rw [h0, h1, h2, h3]

public theorem word64OfBytesLE_ext {b1 b2 : List (BitVec 8)} {o1 o2 : Nat}
    (h0 : b1.getD o1 0#8 = b2.getD o2 0#8) (h1 : b1.getD (o1 + 1) 0#8 = b2.getD (o2 + 1) 0#8)
    (h2 : b1.getD (o1 + 2) 0#8 = b2.getD (o2 + 2) 0#8) (h3 : b1.getD (o1 + 3) 0#8 = b2.getD (o2 + 3) 0#8)
    (h4 : b1.getD (o1 + 4) 0#8 = b2.getD (o2 + 4) 0#8) (h5 : b1.getD (o1 + 5) 0#8 = b2.getD (o2 + 5) 0#8)
    (h6 : b1.getD (o1 + 6) 0#8 = b2.getD (o2 + 6) 0#8) (h7 : b1.getD (o1 + 7) 0#8 = b2.getD (o2 + 7) 0#8) :
    Arm64.word64OfBytesLE b1 o1 = Arm64.word64OfBytesLE b2 o2 := by
  unfold Arm64.word64OfBytesLE
  rw [word32OfBytesLE_ext h4 h5 h6 h7, word32OfBytesLE_ext h0 h1 h2 h3]

public theorem getD_take_lt {bs : List (BitVec 8)} {n k : Nat} (hk : k < n) :
    (bs.take n).getD k 0#8 = bs.getD k 0#8 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk, List.getD_eq_getElem?_getD]

public theorem getD_drop_eq {bs : List (BitVec 8)} {n k : Nat} :
    (bs.drop n).getD k 0#8 = bs.getD (n + k) 0#8 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_drop, List.getD_eq_getElem?_getD]

public theorem pairwise_getElem {α : Type} {R : α → α → Prop} {l : List α}
    (hp : List.Pairwise R l) {i j : Nat} (hij : i < j) (hj : j < l.length) :
    R l[i] l[j] := (List.pairwise_iff_getElem.mp hp) i j (by omega) hj hij

public theorem pairwise_getElem_le {l : List U32Pair}
    (hp : List.Pairwise u32PairLe l) {i j : Nat} (hij : i ≤ j) (hj : j < l.length) :
    u32PairLe l[i] l[j] := by
  by_cases heq : i = j
  · subst heq; exact u32PairLe_refl _
  · exact pairwise_getElem hp (by omega) hj

public theorem list_drop_eq_cons_getElem {α : Type} {l : List α} {i : Nat} (hi : i < l.length) :
    l.drop i = l[i] :: l.drop (i + 1) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a tl ih =>
    cases i with
    | zero => simp
    | succ i' => exact ih (by simp at hi; omega)

public theorem u32PairLt_of_lt_of_le {a b c : U32Pair} (h1 : u32PairLt a b) (h2 : u32PairLe b c) : u32PairLt a c := by
  rw [u32PairLt_iff_not_le] at h1 ⊢; intro hca; exact h1 (u32PairLe_trans h2 hca)

public theorem u32PairLt_of_le_of_lt {a b c : U32Pair} (h1 : u32PairLe a b) (h2 : u32PairLt b c) : u32PairLt a c := by
  rw [u32PairLt_iff_not_le] at h2 ⊢; intro hca; exact h2 (u32PairLe_trans hca h1)

public theorem decodeU32PairSlice_take_getElem {bs : List (BitVec 8)} {len mid i : Nat}
    (hlen : bs.length = 8 * len) (hmid : mid ≤ len) (hi : i < mid) :
    (decodeU32PairSlice (bs.take (8 * mid)))[i]'(by simp [decodeU32PairSlice_length_div, hlen]; omega) =
      unpack64 (Arm64.word64OfBytesLE bs (8 * i)) := by
  rw [decodeU32PairSlice_getElem_at, ← unpack64_word64OfBytesLE]
  exact congrArg unpack64 (word64OfBytesLE_ext (getD_take_lt (by omega)) (getD_take_lt (by omega))
    (getD_take_lt (by omega)) (getD_take_lt (by omega)) (getD_take_lt (by omega)) (getD_take_lt (by omega))
    (getD_take_lt (by omega)) (getD_take_lt (by omega)))

public theorem decodeU32PairSlice_drop_getElem {bs : List (BitVec 8)} {len mid j : Nat}
    (hlen : bs.length = 8 * len) (hmid : mid ≤ len) (hj : j < len - mid) :
    (decodeU32PairSlice (bs.drop (8 * mid)))[j]'(by simp [decodeU32PairSlice_length_div, hlen]; omega) =
      unpack64 (Arm64.word64OfBytesLE bs (8 * (mid + j))) := by
  rw [decodeU32PairSlice_getElem_at, ← unpack64_word64OfBytesLE]
  exact congrArg unpack64 (word64OfBytesLE_ext
    (by rw [getD_drop_eq]; congr 1; omega) (by rw [getD_drop_eq]; congr 1; omega)
    (by rw [getD_drop_eq]; congr 1; omega) (by rw [getD_drop_eq]; congr 1; omega)
    (by rw [getD_drop_eq]; congr 1; omega) (by rw [getD_drop_eq]; congr 1; omega)
    (by rw [getD_drop_eq]; congr 1; omega) (by rw [getD_drop_eq]; congr 1; omega))

public theorem decodeU32PairAt_take {bs : List (BitVec 8)} {k i : Nat} (hi : i < k) :
    decodeU32PairAt (bs.take (8 * k)) i = decodeU32PairAt bs i := by
  rw [← unpack64_word64OfBytesLE, ← unpack64_word64OfBytesLE]
  exact congrArg unpack64 (word64OfBytesLE_ext (getD_take_lt (by omega)) (getD_take_lt (by omega))
    (getD_take_lt (by omega)) (getD_take_lt (by omega)) (getD_take_lt (by omega)) (getD_take_lt (by omega))
    (getD_take_lt (by omega)) (getD_take_lt (by omega)))

public theorem decodeU32PairAt_drop {bs : List (BitVec 8)} {k j : Nat} :
    decodeU32PairAt (bs.drop (8 * k)) j = decodeU32PairAt bs (k + j) := by
  rw [← unpack64_word64OfBytesLE, ← unpack64_word64OfBytesLE]
  exact congrArg unpack64 (word64OfBytesLE_ext
    (by rw [getD_drop_eq]; congr 1; omega) (by rw [getD_drop_eq]; congr 1; omega)
    (by rw [getD_drop_eq]; congr 1; omega) (by rw [getD_drop_eq]; congr 1; omega)
    (by rw [getD_drop_eq]; congr 1; omega) (by rw [getD_drop_eq]; congr 1; omega)
    (by rw [getD_drop_eq]; congr 1; omega) (by rw [getD_drop_eq]; congr 1; omega))

public theorem drop_take_writeBytesAt_same {bs patch : List (BitVec 8)} {off : Nat}
    (hbnd : off + patch.length ≤ bs.length) :
    ((writeBytesAt bs off patch).drop off).take patch.length = patch := by
  unfold writeBytesAt
  have h1 : (bs.take off).length = off := by rw [List.length_take]; omega
  rw [List.append_assoc, List.drop_append, h1, Nat.sub_self, List.drop_zero,
    List.drop_of_length_le (by omega), List.nil_append,
    List.take_append_of_le_length (Nat.le_refl _), List.take_of_length_le (Nat.le_refl _)]

public theorem drop_take_writeBytesAt_append {bs prev : List (BitVec 8)} {base off : Nat} {w : BitVec 64}
    (hbnd : base + off + 8 ≤ bs.length) (_hprev : prev.length = off)
    (heq : (bs.drop base).take off = prev) :
    ((writeBytesAt bs (base + off) (Arm64.leBytes64 w)).drop base).take (off + 8) =
      prev ++ Arm64.leBytes64 w := by
  rw [List.take_add, List.drop_drop]
  have hA : ((writeBytesAt bs (base + off) (Arm64.leBytes64 w)).drop base).take off = prev := by
    rw [List.take_drop, take_writeBytesAt_le (by omega) (by rw [leBytes64_len']; omega), ← List.take_drop, heq]
  have hB : ((writeBytesAt bs (base + off) (Arm64.leBytes64 w)).drop (base + off)).take 8 = Arm64.leBytes64 w := by
    simpa [leBytes64_len'] using drop_take_writeBytesAt_same (bs := bs) (off := base + off) (patch := Arm64.leBytes64 w) (by rw [leBytes64_len']; omega)
  rw [hA, hB]

public theorem drop_take_writeBytesAt_prepend {bs prev : List (BitVec 8)} {base off : Nat} {w : BitVec 64}
    (hbnd : base + 8 + off ≤ bs.length) (hprev : prev.length = off)
    (heq : (bs.drop (base + 8)).take off = prev) :
    ((writeBytesAt bs base (Arm64.leBytes64 w)).drop base).take (8 + off) =
      Arm64.leBytes64 w ++ prev := by
  rw [List.take_add, List.drop_drop]
  have hA : ((writeBytesAt bs base (Arm64.leBytes64 w)).drop base).take 8 = Arm64.leBytes64 w := by
    simpa [leBytes64_len'] using drop_take_writeBytesAt_same (bs := bs) (off := base) (patch := Arm64.leBytes64 w) (by rw [leBytes64_len']; omega)
  have hB : ((writeBytesAt bs base (Arm64.leBytes64 w)).drop (base + 8)).take off = prev := by
    rw [drop_writeBytesAt_ge (by rw [leBytes64_len']; omega) (by rw [leBytes64_len']; omega), heq]
  rw [hA, hB]

public theorem drop_take_writeBytesAt_disj_right {bs patch : List (BitVec 8)} {wOff base len : Nat}
    (hd : wOff + patch.length ≤ base) (hbnd : wOff + patch.length ≤ bs.length) :
    ((writeBytesAt bs wOff patch).drop base).take len = (bs.drop base).take len := by
  rw [drop_writeBytesAt_ge hd hbnd]

public theorem drop_take_writeBytesAt_disj_left {bs patch : List (BitVec 8)} {wOff base len : Nat}
    (hd : base + len ≤ wOff) (hbnd : wOff + patch.length ≤ bs.length) :
    ((writeBytesAt bs wOff patch).drop base).take len = (bs.drop base).take len := by
  rw [List.take_drop, take_writeBytesAt_le hd hbnd, ← List.take_drop]

public theorem word32OfBytesLE_gap_lo {scr : List (BitVec 8)} {gap : BitVec 64}
    (hgap : (scr.drop 232).take 8 = Arm64.leBytes64 gap) :
    Arm64.word32OfBytesLE scr 232 = gap.truncate 32 := by
  have h64 : Arm64.word64OfBytesLE scr 232 = gap := by
    have h1 : Arm64.word64OfBytesLE ((scr.drop 232).take 8) 0 = Arm64.word64OfBytesLE scr 232 :=
      word64OfBytesLE_ext (by simp)
        (getD_drop_take (by omega : 1 < 8)) (getD_drop_take (by omega : 2 < 8)) (getD_drop_take (by omega : 3 < 8))
        (getD_drop_take (by omega : 4 < 8)) (getD_drop_take (by omega : 5 < 8)) (getD_drop_take (by omega : 6 < 8))
        (getD_drop_take (by omega : 7 < 8))
    rw [← h1, hgap, word64OfBytesLE_leBytes64_0]
  rw [word32OfBytesLE_eq_truncate_word64, h64]

public theorem word32OfBytesLE_gap_hi {scr : List (BitVec 8)} {gap : BitVec 64}
    (hgap : (scr.drop 232).take 8 = Arm64.leBytes64 gap) :
    Arm64.word32OfBytesLE scr 236 = (gap >>> 32).truncate 32 := by
  have h64 : Arm64.word64OfBytesLE scr 232 = gap := by
    have h1 : Arm64.word64OfBytesLE ((scr.drop 232).take 8) 0 = Arm64.word64OfBytesLE scr 232 :=
      word64OfBytesLE_ext (by simp)
        (getD_drop_take (by omega : 1 < 8)) (getD_drop_take (by omega : 2 < 8)) (getD_drop_take (by omega : 3 < 8))
        (getD_drop_take (by omega : 4 < 8)) (getD_drop_take (by omega : 5 < 8)) (getD_drop_take (by omega : 6 < 8))
        (getD_drop_take (by omega : 7 < 8))
    rw [← h1, hgap, word64OfBytesLE_leBytes64_0]
  rw [show (236 : Nat) = 232 + 4 from rfl, word32OfBytesLE_hi_eq_shr_word64, h64]

public theorem word64OfBytesLE_gap {scr : List (BitVec 8)} {gap : BitVec 64}
    (hgap : (scr.drop 232).take 8 = Arm64.leBytes64 gap) :
    Arm64.word64OfBytesLE scr 232 = gap := by
  rw [word64OfBytesLE_eq_pack64, word32OfBytesLE_gap_lo hgap, word32OfBytesLE_gap_hi hgap, pack64_unpack64]

public theorem bvInsertBits_32_eq_word64 (bs : List (BitVec 8)) (off : Nat) :
    ProofLib.V4.bvInsertBits 32 32 ((Arm64.word32OfBytesLE bs off).zeroExtend 64)
      ((Arm64.word32OfBytesLE bs (off + 4)).zeroExtend 64) = Arm64.word64OfBytesLE bs off := by
  rw [word64OfBytesLE_eq_pack64]
  generalize Arm64.word32OfBytesLE bs off = lo
  generalize Arm64.word32OfBytesLE bs (off + 4) = hi
  unfold ProofLib.V4.bvInsertBits pack64
  bv_solve

public theorem bv_add_ult_of_noWrap {base : BitVec 64} {a b : Nat}
    (ha : base.toNat + a < 2 ^ 64) (hb : base.toNat + b < 2 ^ 64) :
    (base + BitVec.ofNat 64 a).ult (base + BitVec.ofNat 64 b) = decide (a < b) := by
  rw [BitVec.ult_eq_decide]
  have h1 : (base + BitVec.ofNat 64 a).toNat = base.toNat + a := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt ha]
  have h2 : (base + BitVec.ofNat 64 b).toNat = base.toNat + b := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : b < 2 ^ 64), Nat.mod_eq_of_lt hb]
  rw [h1, h2]; simp [Nat.add_lt_add_iff_left]

public theorem entails_pure_left {φ : Prop} {P Q : SepProp} (h : φ → (P ⊢ Q)) :
    (⌜φ⌝ ∗ P) ⊢ Q :=
  sepImp_elim (pure_elim fun hφ => sepImp_intro (Entails.trans (by rw [emp_sepConj]; exact .refl _) (h hφ)))

public theorem planFieldsRes_empty_l2 (ab : AllocaId → BitVec 64) (rs : RegEnv) :
    planFieldsRes arm64V4Arch.logic quicksortU32U32_l2.allocas Mem2RegPlan.empty ab rs = emp := by
  change emp ∗ emp = emp
  exact emp_sepConj _

/-- Lift any Tier-1 `BufReaches` derivation (over `Mem2RegPlan.empty`, `BufRawSem.empty`)
for `quicksortU32U32_l2` directly into Tier-0 `wpBlockTerm (progArch arm64V4Arch ...)`. -/
public theorem wpBlockTerm_of_bufReaches_empty
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect AsmCore.RegWidth) → Prop}
    {Stop : StepOutcome → BufMem → Prop} {F : SepProp}
    {b : BlockId} {vs : List Val} {m : BufMem}
    (hReach : BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) ext.symAddr ab cfg.tlsBase Stop b vs [] m)
    (hJump : ∀ nb nvs nrs m', Stop (.jump nb nvs nrs) m' →
      (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg quicksortU32U32_l2 ab post tailPost onExit nb nvs)
    (hRet : ∀ vals nrs m', Stop (.ret vals nrs) m' →
      (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢ post vals) :
    (interpBufMem arm64V4Arch.logic m ∗ F) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg quicksortU32U32_l2 ab post tailPost onExit b vs := by
  have hGen : ∀ {b0 : BlockId} {vs0 : List Val} {rs0 : RegEnv} {m0 : BufMem},
      BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) ext.symAddr ab cfg.tlsBase Stop b0 vs0 rs0 m0 →
      RegEnvWf Mem2RegPlan.empty.fields rs0 →
      (interpBufMem arm64V4Arch.logic m0 ∗ F) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg quicksortU32U32_l2 ab post tailPost onExit b0 vs0 := by
    intro b0 vs0 rs0 m0 hr hWf
    induction hr with
    | done sb svs srs sm hS =>
      exact hJump sb svs srs sm hS
    | stepMid sb svs srs sm Q hStep hRetStop _hJump hJumpIh =>
      refine Entails.trans ?_ (wpBlockTerm_unfold (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg quicksortU32U32_l2 ab post tailPost onExit sb svs)
      have hSound := mem2reg_blockStep_sound (A := progArch arm64V4Arch .erased P ext cfg onExit)
        (envCtx := ext) (cfg := cfg) (ab := ab) (onExit := onExit)
        (fun R nr args k => (instV4ArchSysFrameProgArch arm64V4Arch P ext cfg onExit).sysFrame cfg onExit R nr args k)
        quicksortU32U32_l2 Mem2RegPlan.empty (checkMem2Reg_empty quicksortU32U32_l2)
        (wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg quicksortU32U32_l2 ab post tailPost onExit)
        post tailPost sb svs srs hWf
        (by simpa [entryAbsAt, Mem2RegPlan.empty] using absEnvMatches_nil ab svs.reverse)
      have hWpM : (interpBufMem arm64V4Arch.logic sm ∗ F) ⊢
          wpFuncM (progArch arm64V4Arch .erased P ext cfg onExit) ext cfg onExit
            (fun out => match out with
              | .jump nb nvs nrs =>
                (progArch arm64V4Arch .erased P ext cfg onExit).logic.sepImp
                  ((progArch arm64V4Arch .erased P ext cfg onExit).logic.pure
                    (RegEnvWf Mem2RegPlan.empty.fields nrs ∧ AbsEnvMatches ab (entryAbsAt Mem2RegPlan.empty nb).reverse nvs.reverse))
                  ((progArch arm64V4Arch .erased P ext cfg onExit).logic.sepImp
                    (planFieldsRes (progArch arm64V4Arch .erased P ext cfg onExit).logic quicksortU32U32_l2.allocas Mem2RegPlan.empty ab nrs)
                    (wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg quicksortU32U32_l2 ab post tailPost onExit nb nvs))
              | .ret vals nrs =>
                (progArch arm64V4Arch .erased P ext cfg onExit).logic.sepImp
                  (planFieldsRes (progArch arm64V4Arch .erased P ext cfg onExit).logic quicksortU32U32_l2.allocas Mem2RegPlan.empty ab nrs)
                  (post vals))
            (fun vals => (progArch arm64V4Arch .erased P ext cfg onExit).logic.sepForallT fun nrs : RegEnv =>
              (progArch arm64V4Arch .erased P ext cfg onExit).logic.sepImp
                (planFieldsRes (progArch arm64V4Arch .erased P ext cfg onExit).logic quicksortU32U32_l2.allocas Mem2RegPlan.empty ab nrs)
                (tailPost vals))
            (evalPromotedBlockStep (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) ext.symAddr ab cfg.tlsBase sb svs srs) := by
        refine wpFuncM_of_bufFuncMReaches (progArch arm64V4Arch .erased P ext cfg onExit) ext cfg onExit
          (hRaw := instBufRawSoundEmpty _ _) hStep ?_
        intro out m' hOut
        cases out with
        | ret vals nrs =>
          change (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢
            (planFieldsRes arm64V4Arch.logic quicksortU32U32_l2.allocas Mem2RegPlan.empty ab nrs -∗ post vals)
          rw [planFieldsRes_empty_l2]
          exact sepImp_intro (Entails.trans (by rw [sepConj_emp]; exact .refl _) (hRet vals nrs m' (hRetStop vals nrs m' hOut)))
        | jump nb nvs nrs =>
          change (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢
            (⌜RegEnvWf Mem2RegPlan.empty.fields nrs ∧ AbsEnvMatches ab (entryAbsAt Mem2RegPlan.empty nb).reverse nvs.reverse⌝ -∗
              (planFieldsRes arm64V4Arch.logic quicksortU32U32_l2.allocas Mem2RegPlan.empty ab nrs -∗
                wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg quicksortU32U32_l2 ab post tailPost onExit nb nvs))
          rw [planFieldsRes_empty_l2]
          refine sepImp_intro ?_
          rw [sepConj_comm]
          exact entails_pure_left fun hP =>
            sepImp_intro (Entails.trans (by rw [sepConj_emp]; exact .refl _) (hJumpIh nb nvs nrs m' hOut hP.1))
      refine Entails.trans ?_ hSound
      change (interpBufMem arm64V4Arch.logic sm ∗ F) ⊢
        (planFieldsRes arm64V4Arch.logic quicksortU32U32_l2.allocas Mem2RegPlan.empty ab srs ∗ _)
      rw [planFieldsRes_empty_l2, emp_sepConj]
      exact hWpM
  exact hGen hReach (by simp [RegEnvWf, Mem2RegPlan.empty])


/-! ## Section 2: Bidirectional Merge (`blk 113..122` → `blk 123`) in Tier-1 `BufReaches` -/

/-- Loop invariant for `bidirectional_merge` (`blk 115`) after `k` dual front/back steps. -/
private structure MergeInv (bs0 : List (BitVec 8)) (len k l r lr rr : Nat)
    (front back : List (BitVec 64)) (scr : List (BitVec 8)) : Prop where
  hscrLen : scr.length = 496
  hfrontLen : front.length = k
  hbackLen : back.length = k
  hfrontBytes : (scr.drop 232).take (8 * k) = front.flatMap Arm64.leBytes64
  hbackBytes : (scr.drop (232 + 8 * (len - k))).take (8 * k) = back.flatMap Arm64.leBytes64
  hlrSum : l + r = k
  hrevSum : (len / 2 - lr) + (len - len / 2 - rr) = k
  hlLe : l ≤ lr
  hlrLe : lr ≤ len / 2
  hrLe : r ≤ rr
  hrrLe : rr ≤ len - len / 2
  hfrontPerm : List.Perm (front.map unpack64)
    ((decodeU32PairSlice (bs0.take (8 * (len / 2)))).take l ++ (decodeU32PairSlice (bs0.drop (8 * (len / 2)))).take r)
  hbackPerm : List.Perm (back.map unpack64)
    ((decodeU32PairSlice (bs0.take (8 * (len / 2)))).drop lr ++ (decodeU32PairSlice (bs0.drop (8 * (len / 2)))).drop rr)
  hfrontSort : List.Pairwise u32PairLe (front.map unpack64)
  hbackSort : List.Pairwise u32PairLe (back.map unpack64)
  hAFront : ∀ i < l, ∀ j, r ≤ j → j < len - len / 2 →
    u32PairLe (unpack64 (Arm64.word64OfBytesLE bs0 (8 * i))) (unpack64 (Arm64.word64OfBytesLE bs0 (8 * (len / 2 + j))))
  hBFront : ∀ j < r, ∀ i, l ≤ i → i < len / 2 →
    u32PairLt (unpack64 (Arm64.word64OfBytesLE bs0 (8 * (len / 2 + j)))) (unpack64 (Arm64.word64OfBytesLE bs0 (8 * i)))
  hABack : ∀ i, lr ≤ i → i < len / 2 → ∀ j < rr,
    u32PairLt (unpack64 (Arm64.word64OfBytesLE bs0 (8 * (len / 2 + j)))) (unpack64 (Arm64.word64OfBytesLE bs0 (8 * i)))
  hBBack : ∀ j, rr ≤ j → j < len - len / 2 → ∀ i < lr,
    u32PairLe (unpack64 (Arm64.word64OfBytesLE bs0 (8 * i))) (unpack64 (Arm64.word64OfBytesLE bs0 (8 * (len / 2 + j))))

/-- @[inv_witness MergeInv reachable]
    Initialize `MergeInv` at `k = 0` for `bidirectionalMergeLoop_ok`. -/
private theorem mergeInv_init {bs0 scr0 : List (BitVec 8)} {len : Nat}
    (hscrLen : scr0.length = 496) (hbsLen : bs0.length = 8 * len) :
    MergeInv bs0 len 0 0 0 (len / 2) (len - len / 2) [] [] scr0 :=
  ⟨hscrLen, rfl, rfl, by simp, by simp, rfl, by omega, Nat.zero_le _, Nat.le_refl _,
   Nat.zero_le _, Nat.le_refl _, by simp,
   by
     have h1 : (decodeU32PairSlice (bs0.take (8 * (len / 2)))).length = len / 2 := by
       rw [decodeU32PairSlice_length_div]; simp [hbsLen]; omega
     have h2 : (decodeU32PairSlice (bs0.drop (8 * (len / 2)))).length = len - len / 2 := by
       rw [decodeU32PairSlice_length_div]; simp [hbsLen]; omega
     rw [List.drop_eq_nil_iff.mpr (by omega), List.drop_eq_nil_iff.mpr (by omega)]; simp,
   List.Pairwise.nil, List.Pairwise.nil,
   fun _ h => False.elim (by omega), fun _ h => False.elim (by omega),
   fun _ h1 h2 => False.elim (by omega), fun _ h1 h2 => False.elim (by omega)⟩

private theorem mergeInv_step {bs0 : List (BitVec 8)} {len k l r lr rr : Nat}
    {front back : List (BitVec 64)} {scr : List (BitVec 8)}
    (hlen18 : 18 ≤ len) (hlen32 : len ≤ 32) (hbsLen : bs0.length = 8 * len) (hk : k < len / 2)
    (hsortA : List.Pairwise u32PairLe (decodeU32PairSlice (bs0.take (8 * (len / 2)))))
    (hsortB : List.Pairwise u32PairLe (decodeU32PairSlice (bs0.drop (8 * (len / 2)))))
    (hinv : MergeInv bs0 len k l r lr rr front back scr) :
    let wL := Arm64.word64OfBytesLE bs0 (8 * l)
    let wR := Arm64.word64OfBytesLE bs0 (8 * (len / 2 + r))
    let wLR := Arm64.word64OfBytesLE bs0 (8 * (lr - 1))
    let wRR := Arm64.word64OfBytesLE bs0 (8 * (len / 2 + (rr - 1)))
    let pickR := pairLt64 wR wL
    let pickLR := pairLt64 wRR wLR
    let wF := if pickR then wR else wL
    let wB := if pickLR then wLR else wRR
    let l' := l + if pickR then 0 else 1
    let r' := r + if pickR then 1 else 0
    let lr' := lr - if pickLR then 1 else 0
    let rr' := rr - if pickLR then 0 else 1
    let scr1 := writeBytesAt scr (232 + 8 * k) (Arm64.leBytes64 wF)
    let scr2 := writeBytesAt scr1 (232 + 8 * (len - 1 - k)) (Arm64.leBytes64 wB)
    MergeInv bs0 len (k + 1) l' r' lr' rr' (front ++ [wF]) (wB :: back) scr2 := by
  have hmid : len / 2 ≤ len := by omega
  have hlLt : l < len / 2 := by have h1 := hinv.hlrSum; omega
  have hrLt : r < len - len / 2 := by have h1 := hinv.hlrSum; omega
  have hlrPos : 1 ≤ lr := by have h1 := hinv.hrevSum; have h2 := hinv.hlrLe; have h3 := hinv.hrrLe; omega
  have hrrPos : 1 ≤ rr := by have h1 := hinv.hrevSum; have h2 := hinv.hlrLe; have h3 := hinv.hrrLe; omega
  have hAord : ∀ i1 i2, i1 ≤ i2 → i2 < len / 2 →
      u32PairLe (unpack64 (Arm64.word64OfBytesLE bs0 (8 * i1))) (unpack64 (Arm64.word64OfBytesLE bs0 (8 * i2))) := by
    intro i1 i2 h12 h2
    have := pairwise_getElem_le hsortA h12 (by simp [decodeU32PairSlice_length_div, hbsLen]; omega)
    rwa [decodeU32PairSlice_take_getElem hbsLen hmid (by omega), decodeU32PairSlice_take_getElem hbsLen hmid h2] at this
  have hBord : ∀ j1 j2, j1 ≤ j2 → j2 < len - len / 2 →
      u32PairLe (unpack64 (Arm64.word64OfBytesLE bs0 (8 * (len / 2 + j1))))
        (unpack64 (Arm64.word64OfBytesLE bs0 (8 * (len / 2 + j2)))) := by
    intro j1 j2 h12 h2
    have := pairwise_getElem_le hsortB h12 (by simp [decodeU32PairSlice_length_div, hbsLen]; omega)
    rwa [decodeU32PairSlice_drop_getElem hbsLen hmid (by omega), decodeU32PairSlice_drop_getElem hbsLen hmid h2] at this
  dsimp only
  let wL := Arm64.word64OfBytesLE bs0 (8 * l)
  let wR := Arm64.word64OfBytesLE bs0 (8 * (len / 2 + r))
  let wLR := Arm64.word64OfBytesLE bs0 (8 * (lr - 1))
  let wRR := Arm64.word64OfBytesLE bs0 (8 * (len / 2 + (rr - 1)))
  let pickR := pairLt64 wR wL
  let pickLR := pairLt64 wRR wLR
  let wF := if pickR then wR else wL
  let wB := if pickLR then wLR else wRR
  let l' := l + if pickR then 0 else 1
  let r' := r + if pickR then 1 else 0
  let lr' := lr - if pickLR then 1 else 0
  let rr' := rr - if pickLR then 0 else 1
  let scr1 := writeBytesAt scr (232 + 8 * k) (Arm64.leBytes64 wF)
  let scr2 := writeBytesAt scr1 (232 + 8 * (len - 1 - k)) (Arm64.leBytes64 wB)
  have hscr1Len : scr1.length = 496 := by dsimp only [scr1]; rw [writeBytesAt_length (by rw [hinv.hscrLen, leBytes64_len']; omega), hinv.hscrLen]
  have hscr2Len : scr2.length = 496 := by dsimp only [scr2]; rw [writeBytesAt_length (by rw [hscr1Len, leBytes64_len']; omega), hscr1Len]
  have hltGap : 232 + 8 * (k + 1) ≤ 232 + 8 * (len - 1 - k) := by omega
  have hfrontB : (scr2.drop 232).take (8 * (k + 1)) = (front ++ [wF]).flatMap Arm64.leBytes64 := by
    rw [drop_take_writeBytesAt_disj_left hltGap (by rw [hscr1Len, leBytes64_len']; omega),
      show 8 * (k + 1) = 8 * k + 8 by omega]
    rw [drop_take_writeBytesAt_append (by rw [hinv.hscrLen]; omega)
      (by rw [flatMap_leBytes64_length, hinv.hfrontLen]) hinv.hfrontBytes]
    simp [List.flatMap_append]
  have hbackB : (scr2.drop (232 + 8 * (len - (k + 1)))).take (8 * (k + 1)) = (wB :: back).flatMap Arm64.leBytes64 := by
    have hprev : (scr1.drop (232 + 8 * (len - 1 - k) + 8)).take (8 * k) = back.flatMap Arm64.leBytes64 := by
      rw [show 232 + 8 * (len - 1 - k) + 8 = 232 + 8 * (len - k) by omega]
      rw [drop_take_writeBytesAt_disj_right (by rw [leBytes64_len']; omega) (by rw [hinv.hscrLen, leBytes64_len']; omega)]
      exact hinv.hbackBytes
    rw [show 8 * (k + 1) = 8 + 8 * k by omega, show len - (k + 1) = len - 1 - k by omega]
    dsimp only [scr2]
    rw [drop_take_writeBytesAt_prepend (by rw [hscr1Len]; omega)
      (by rw [flatMap_leBytes64_length, hinv.hbackLen]) hprev]
    simp [List.flatMap_cons]
  have hll : l' ≤ lr' := Classical.byContradiction fun hbad => by
    have hlLe := hinv.hlLe; have hrLe := hinv.hrLe; have hlrLe := hinv.hlrLe; have hrrLe := hinv.hrrLe
    have hsum1 := hinv.hlrSum; have hsum2 := hinv.hrevSum
    have hcase : (l = lr ∧ pairLt64 wR wL = false) ∨ (l = lr ∧ pairLt64 wRR wLR = true) ∨
        (l + 1 = lr ∧ pairLt64 wR wL = false ∧ pairLt64 wRR wLR = true) := by
      dsimp only [l', lr', pickR, pickLR] at hbad
      cases hpr : pairLt64 wR wL <;> cases hpl : pairLt64 wRR wLR <;>
        simp only [hpr, hpl, Bool.false_eq_true, ↓reduceIte] at hbad
      · exact Or.inl ⟨by omega, rfl⟩
      · by_cases heq : l = lr
        · exact Or.inl ⟨heq, rfl⟩
        · exact Or.inr (Or.inr ⟨by omega, rfl, rfl⟩)
      · omega
      · exact Or.inr (Or.inl ⟨by omega, rfl⟩)
    rcases hcase with ⟨rfl, hpr⟩ | ⟨rfl, hpl⟩ | ⟨heq, hpr, hpl⟩
    · have hrlt : r < rr := by omega
      have h1 := hinv.hABack l (Nat.le_refl _) hlLt r hrlt
      have h2 := (pairLt64_eq_false_iff wR wL).mp hpr
      exact (u32PairLt_iff_not_le.mp h1) h2
    · have hrlt : r < rr := by omega
      have h1 := hinv.hAFront (l - 1) (by omega) r (Nat.le_refl _) hrLt
      have h2 := hBord r (rr - 1) (by omega) (by omega)
      have h3 := (pairLt64_eq_true_iff wRR wLR).mp hpl
      exact (u32PairLt_iff_not_le.mp h3) (u32PairLe_trans h1 h2)
    · have hrlt : r < rr := by omega
      have h1 := (pairLt64_eq_false_iff wR wL).mp hpr
      have h2 := (pairLt64_eq_true_iff wRR wLR).mp hpl
      have hw : wLR = wL := by simp [wLR, wL, show lr - 1 = l by omega]
      rw [hw] at h2
      have h3 := hBord r (rr - 1) (by omega) (by omega)
      exact (u32PairLt_iff_not_le.mp h2) (u32PairLe_trans h1 h3)
  have hrr : r' ≤ rr' := Classical.byContradiction fun hbad => by
    have hlLe := hinv.hlLe; have hrLe := hinv.hrLe; have hlrLe := hinv.hlrLe; have hrrLe := hinv.hrrLe
    have hsum1 := hinv.hlrSum; have hsum2 := hinv.hrevSum
    have hcase : (r = rr ∧ pairLt64 wR wL = true) ∨ (r = rr ∧ pairLt64 wRR wLR = false) ∨
        (r + 1 = rr ∧ pairLt64 wR wL = true ∧ pairLt64 wRR wLR = false) := by
      dsimp only [r', rr', pickR, pickLR] at hbad
      cases hpr : pairLt64 wR wL <;> cases hpl : pairLt64 wRR wLR <;>
        simp only [hpr, hpl, Bool.false_eq_true, ↓reduceIte] at hbad
      · exact Or.inr (Or.inl ⟨by omega, rfl⟩)
      · omega
      · by_cases heq : r = rr
        · exact Or.inl ⟨heq, rfl⟩
        · exact Or.inr (Or.inr ⟨by omega, rfl, rfl⟩)
      · exact Or.inl ⟨by omega, rfl⟩
    rcases hcase with ⟨rfl, hpr⟩ | ⟨rfl, hpl⟩ | ⟨heq, hpr, hpl⟩
    · have hllt : l < lr := by omega
      have h1 := hinv.hBBack r (Nat.le_refl _) hrLt l hllt
      have h2 := (pairLt64_eq_true_iff wR wL).mp hpr
      exact (u32PairLt_iff_not_le.mp h2) h1
    · have hllt : l < lr := by omega
      have h1 := hinv.hBFront (r - 1) (by omega) l (Nat.le_refl _) hlLt
      have h2 := hAord l (lr - 1) (by omega) (by omega)
      have h3 := (pairLt64_eq_false_iff wRR wLR).mp hpl
      exact (u32PairLt_iff_not_le.mp (u32PairLt_of_lt_of_le h1 h2)) h3
    · have hllt : l < lr := by omega
      have h1 := (pairLt64_eq_true_iff wR wL).mp hpr
      have h2 := (pairLt64_eq_false_iff wRR wLR).mp hpl
      have hw : wRR = wR := by simp [wRR, wR, show rr - 1 = r by omega]
      rw [hw] at h2
      have h3 := hAord l (lr - 1) (by omega) (by omega)
      exact (u32PairLt_iff_not_le.mp (u32PairLt_of_lt_of_le h1 h3)) h2
  have hfp : List.Perm ((front ++ [wF]).map unpack64)
      ((decodeU32PairSlice (bs0.take (8 * (len / 2)))).take l' ++
       (decodeU32PairSlice (bs0.drop (8 * (len / 2)))).take r') := by
    rw [List.map_append, List.map_singleton]
    have hAp := decodeU32PairSlice_take_getElem hbsLen hmid hlLt
    have hBp := decodeU32PairSlice_drop_getElem hbsLen hmid hrLt
    cases hpr : pairLt64 wR wL
    · simp only [wF, l', r', pickR, hpr, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp [decodeU32PairSlice_length_div, hbsLen]; omega),
          Option.toList_some, hAp]
      have h1 := hinv.hfrontPerm.append_right [unpack64 wL]
      have h2 : List.Perm
          (((decodeU32PairSlice (bs0.take (8 * (len / 2)))).take l ++
            (decodeU32PairSlice (bs0.drop (8 * (len / 2)))).take r) ++ [unpack64 wL])
          (((decodeU32PairSlice (bs0.take (8 * (len / 2)))).take l ++ [unpack64 wL]) ++
            (decodeU32PairSlice (bs0.drop (8 * (len / 2)))).take r) := by
        rw [List.append_assoc, List.append_assoc]
        exact List.Perm.append_left _ List.perm_append_comm
      exact h1.trans h2
    · simp only [wF, l', r', pickR, hpr, ↓reduceIte, Nat.add_zero]
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp [decodeU32PairSlice_length_div, hbsLen]; omega),
          Option.toList_some, hBp, ← List.append_assoc]
      exact hinv.hfrontPerm.append_right [unpack64 wR]
  have hbp : List.Perm ((wB :: back).map unpack64)
      ((decodeU32PairSlice (bs0.take (8 * (len / 2)))).drop lr' ++
       (decodeU32PairSlice (bs0.drop (8 * (len / 2)))).drop rr') := by
    have hlrLe := hinv.hlrLe
    have hrrLe := hinv.hrrLe
    rw [List.map_cons]
    have hAp := decodeU32PairSlice_take_getElem hbsLen hmid (by omega : lr - 1 < len / 2)
    have hBp := decodeU32PairSlice_drop_getElem hbsLen hmid (by omega : rr - 1 < len - len / 2)
    cases hpl : pairLt64 wRR wLR
    · simp only [wB, lr', rr', pickLR, hpl, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero]
      have hdrop := list_drop_eq_cons_getElem (l := decodeU32PairSlice (bs0.drop (8 * (len / 2)))) (i := rr - 1)
        (by simp [decodeU32PairSlice_length_div, hbsLen]; omega)
      rw [show rr - 1 + 1 = rr by omega, hBp] at hdrop
      rw [hdrop]
      exact (List.Perm.cons (unpack64 wRR) hinv.hbackPerm).trans List.perm_middle.symm
    · simp only [wB, lr', rr', pickLR, hpl, ↓reduceIte, Nat.sub_zero]
      have hdrop := list_drop_eq_cons_getElem (l := decodeU32PairSlice (bs0.take (8 * (len / 2)))) (i := lr - 1)
        (by simp [decodeU32PairSlice_length_div, hbsLen]; omega)
      rw [show lr - 1 + 1 = lr by omega, hAp] at hdrop
      rw [hdrop, List.cons_append]
      exact List.Perm.cons (unpack64 wLR) hinv.hbackPerm
  have hfs : List.Pairwise u32PairLe ((front ++ [wF]).map unpack64) := by
    rw [List.map_append, List.map_singleton]
    refine List.pairwise_append.mpr ⟨hinv.hfrontSort, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
    rw [List.mem_singleton] at hy; subst hy
    have hx' := hinv.hfrontPerm.mem_iff.mp hx
    rw [List.mem_append] at hx'
    have hxLeL : u32PairLe x (unpack64 wL) := by
      rcases hx' with hxA | hxB
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxA
        have hiL : i < l := by simp [decodeU32PairSlice_length_div, hbsLen] at hi; omega
        rw [List.getElem_take, decodeU32PairSlice_take_getElem hbsLen hmid (by omega)]
        exact hAord i l (by omega) hlLt
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hxB
        have hjR : j < r := by simp [decodeU32PairSlice_length_div, hbsLen] at hj; omega
        rw [List.getElem_take, decodeU32PairSlice_drop_getElem hbsLen hmid (by omega)]
        exact u32PairLe_of_lt (hinv.hBFront j hjR l (Nat.le_refl _) hlLt)
    have hxLeR : u32PairLe x (unpack64 wR) := by
      rcases hx' with hxA | hxB
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxA
        have hiL : i < l := by simp [decodeU32PairSlice_length_div, hbsLen] at hi; omega
        rw [List.getElem_take, decodeU32PairSlice_take_getElem hbsLen hmid (by omega)]
        exact hinv.hAFront i hiL r (Nat.le_refl _) hrLt
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hxB
        have hjR : j < r := by simp [decodeU32PairSlice_length_div, hbsLen] at hj; omega
        rw [List.getElem_take, decodeU32PairSlice_drop_getElem hbsLen hmid (by omega)]
        exact hBord j r (by omega) hrLt
    dsimp only [wF]
    cases hpr : pickR
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hxLeL
    · simp only [↓reduceIte]; exact hxLeR
  have hbs : List.Pairwise u32PairLe ((wB :: back).map unpack64) := by
    rw [List.map_cons, List.pairwise_cons]
    refine ⟨fun x hx => ?_, hinv.hbackSort⟩
    have hx' := hinv.hbackPerm.mem_iff.mp hx
    rw [List.mem_append] at hx'
    have hLRle : u32PairLe (unpack64 wLR) x := by
      rcases hx' with hxA | hxB
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxA
        have hiA : lr + i < len / 2 := by simp [decodeU32PairSlice_length_div, hbsLen] at hi; omega
        rw [List.getElem_drop, decodeU32PairSlice_take_getElem hbsLen hmid hiA]
        exact hAord (lr - 1) (lr + i) (by omega) hiA
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hxB
        have hjB : rr + j < len - len / 2 := by simp [decodeU32PairSlice_length_div, hbsLen] at hj; omega
        rw [List.getElem_drop, decodeU32PairSlice_drop_getElem hbsLen hmid hjB]
        exact hinv.hBBack (rr + j) (by omega) hjB (lr - 1) (by omega)
    have hRRle : u32PairLe (unpack64 wRR) x := by
      rcases hx' with hxA | hxB
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxA
        have hiA : lr + i < len / 2 := by simp [decodeU32PairSlice_length_div, hbsLen] at hi; omega
        rw [List.getElem_drop, decodeU32PairSlice_take_getElem hbsLen hmid hiA]
        exact u32PairLe_of_lt (hinv.hABack (lr + i) (by omega) hiA (rr - 1) (by omega))
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hxB
        have hjB : rr + j < len - len / 2 := by simp [decodeU32PairSlice_length_div, hbsLen] at hj; omega
        rw [List.getElem_drop, decodeU32PairSlice_drop_getElem hbsLen hmid hjB]
        exact hBord (rr - 1) (rr + j) (by omega) hjB
    dsimp only [wB]
    cases hpl : pickLR
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hRRle
    · simp only [↓reduceIte]; exact hLRle
  have hAF' : ∀ i < l', ∀ j, r' ≤ j → j < len - len / 2 →
      u32PairLe (unpack64 (Arm64.word64OfBytesLE bs0 (8 * i))) (unpack64 (Arm64.word64OfBytesLE bs0 (8 * (len / 2 + j)))) := by
    intro i hi j hj1 hj2
    cases hpr : pairLt64 wR wL
    · simp only [l', r', pickR, hpr, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hi hj1
      by_cases hil : i < l
      · exact hinv.hAFront i hil j hj1 hj2
      · have hieq : i = l := by omega
        subst hieq
        exact u32PairLe_trans ((pairLt64_eq_false_iff wR wL).mp hpr) (hBord r j hj1 hj2)
    · simp only [l', r', pickR, hpr, ↓reduceIte, Nat.add_zero] at hi hj1
      exact hinv.hAFront i hi j (by omega) hj2
  have hBF' : ∀ j < r', ∀ i, l' ≤ i → i < len / 2 →
      u32PairLt (unpack64 (Arm64.word64OfBytesLE bs0 (8 * (len / 2 + j)))) (unpack64 (Arm64.word64OfBytesLE bs0 (8 * i))) := by
    intro j hj i hi1 hi2
    cases hpr : pairLt64 wR wL
    · simp only [l', r', pickR, hpr, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hj hi1
      exact hinv.hBFront j hj i (by omega) hi2
    · simp only [l', r', pickR, hpr, ↓reduceIte, Nat.add_zero] at hj hi1
      by_cases hjr : j < r
      · exact hinv.hBFront j hjr i hi1 hi2
      · have hjeq : j = r := by omega
        subst hjeq
        exact u32PairLt_of_lt_of_le ((pairLt64_eq_true_iff wR wL).mp hpr) (hAord l i hi1 hi2)
  have hAB' : ∀ i, lr' ≤ i → i < len / 2 → ∀ j < rr',
      u32PairLt (unpack64 (Arm64.word64OfBytesLE bs0 (8 * (len / 2 + j)))) (unpack64 (Arm64.word64OfBytesLE bs0 (8 * i))) := by
    intro i hi1 hi2 j hj
    cases hpl : pairLt64 wRR wLR
    · simp only [lr', rr', pickLR, hpl, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero] at hi1 hj
      exact hinv.hABack i hi1 hi2 j (by omega)
    · simp only [lr', rr', pickLR, hpl, ↓reduceIte, Nat.sub_zero] at hi1 hj
      by_cases hil : lr ≤ i
      · exact hinv.hABack i hil hi2 j hj
      · have hieq : i = lr - 1 := by omega
        subst hieq
        have hrrLe := hinv.hrrLe
        exact u32PairLt_of_le_of_lt (hBord j (rr - 1) (by omega) (by omega)) ((pairLt64_eq_true_iff wRR wLR).mp hpl)
  have hBB' : ∀ j, rr' ≤ j → j < len - len / 2 → ∀ i < lr',
      u32PairLe (unpack64 (Arm64.word64OfBytesLE bs0 (8 * i))) (unpack64 (Arm64.word64OfBytesLE bs0 (8 * (len / 2 + j)))) := by
    intro j hj1 hj2 i hi
    cases hpl : pairLt64 wRR wLR
    · simp only [lr', rr', pickLR, hpl, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero] at hj1 hi
      by_cases hjr : rr ≤ j
      · exact hinv.hBBack j hjr hj2 i hi
      · have hjeq : j = rr - 1 := by omega
        subst hjeq
        have hlrLe := hinv.hlrLe
        exact u32PairLe_trans (hAord i (lr - 1) (by omega) (by omega)) ((pairLt64_eq_false_iff wRR wLR).mp hpl)
    · simp only [lr', rr', pickLR, hpl, ↓reduceIte, Nat.sub_zero] at hj1 hi
      exact hinv.hBBack j hj1 hj2 i (by omega)
  refine ⟨hscr2Len, by simp [hinv.hfrontLen], by simp [hinv.hbackLen], hfrontB, hbackB,
    by have h1 := hinv.hlrSum; cases h : pairLt64 wR wL <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega,
    by have h1 := hinv.hrevSum; have h2 := hinv.hlrLe; have h3 := hinv.hrrLe; cases h : pairLt64 wRR wLR <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega,
    hll, by have h1 := hinv.hlrLe; cases h : pairLt64 wRR wLR <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega,
    hrr, by have h1 := hinv.hrrLe; cases h : pairLt64 wRR wLR <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega,
    hfp, hbp, hfs, hbs, hAF', hBF', hAB', hBB'⟩

private theorem mergeInv_finish_even {bs0 : List (BitVec 8)} {len l r lr rr : Nat}
    {front back : List (BitVec 64)} {scr : List (BitVec 8)}
    (heven : len % 2 = 0) (hbsLen : bs0.length = 8 * len)
    (hsortA : List.Pairwise u32PairLe (decodeU32PairSlice (bs0.take (8 * (len / 2)))))
    (hsortB : List.Pairwise u32PairLe (decodeU32PairSlice (bs0.drop (8 * (len / 2)))))
    (hinv : MergeInv bs0 len (len / 2) l r lr rr front back scr) :
    l = lr ∧ r = rr ∧
    (scr.drop 232).take (8 * len) = (front ++ back).flatMap Arm64.leBytes64 ∧
    List.Perm (decodeU32PairSlice ((front ++ back).flatMap Arm64.leBytes64)) (decodeU32PairSlice bs0) ∧
    List.Pairwise u32PairLe (decodeU32PairSlice ((front ++ back).flatMap Arm64.leBytes64)) := by
  have hlrLe := hinv.hlrLe
  have hrrLe := hinv.hrrLe
  have hlEq : l = lr := by have h1 := hinv.hlrSum; have h2 := hinv.hrevSum; have h3 := hinv.hlLe; have h4 := hinv.hrLe; omega
  have hrEq : r = rr := by have h1 := hinv.hlrSum; have h2 := hinv.hrevSum; have h3 := hinv.hlLe; have h4 := hinv.hrLe; omega
  have hmid : len / 2 ≤ len := by omega
  have hbytes : (scr.drop 232).take (8 * len) = (front ++ back).flatMap Arm64.leBytes64 := by
    rw [show 8 * len = 8 * (len / 2) + 8 * (len / 2) by omega, List.take_add, List.drop_drop,
        hinv.hfrontBytes]
    have hb := hinv.hbackBytes; rw [show len - len / 2 = len / 2 by omega] at hb
    rw [hb, List.flatMap_append]
  have hperm : List.Perm ((front ++ back).map unpack64) (decodeU32PairSlice bs0) := by
    rw [List.map_append]
    have hp := hinv.hfrontPerm.append hinv.hbackPerm
    rw [← hlEq, ← hrEq] at hp
    have hA : (decodeU32PairSlice (bs0.take (8 * (len / 2)))).take l ++
        (decodeU32PairSlice (bs0.take (8 * (len / 2)))).drop l =
        decodeU32PairSlice (bs0.take (8 * (len / 2))) := List.take_append_drop ..
    have hB : (decodeU32PairSlice (bs0.drop (8 * (len / 2)))).take r ++
        (decodeU32PairSlice (bs0.drop (8 * (len / 2)))).drop r =
        decodeU32PairSlice (bs0.drop (8 * (len / 2))) := List.take_append_drop ..
    have hAB : decodeU32PairSlice (bs0.take (8 * (len / 2))) ++ decodeU32PairSlice (bs0.drop (8 * (len / 2))) =
        decodeU32PairSlice bs0 := by
      rw [← decodeU32PairSlice_append _ _ (by simp [hbsLen]), List.take_append_drop]
    have hrearr : List.Perm
        (((decodeU32PairSlice (bs0.take (8 * (len / 2)))).take l ++ (decodeU32PairSlice (bs0.drop (8 * (len / 2)))).take r) ++
         ((decodeU32PairSlice (bs0.take (8 * (len / 2)))).drop l ++ (decodeU32PairSlice (bs0.drop (8 * (len / 2)))).drop r))
        (((decodeU32PairSlice (bs0.take (8 * (len / 2)))).take l ++ (decodeU32PairSlice (bs0.take (8 * (len / 2)))).drop l) ++
         ((decodeU32PairSlice (bs0.drop (8 * (len / 2)))).take r ++ (decodeU32PairSlice (bs0.drop (8 * (len / 2)))).drop r)) := by
      simp only [List.append_assoc]
      refine List.Perm.append_left _ ?_
      have h1 : List.Perm
          ((decodeU32PairSlice (bs0.drop (8 * (len / 2)))).take r ++
           ((decodeU32PairSlice (bs0.take (8 * (len / 2)))).drop l ++ (decodeU32PairSlice (bs0.drop (8 * (len / 2)))).drop r))
          (((decodeU32PairSlice (bs0.drop (8 * (len / 2)))).take r ++ (decodeU32PairSlice (bs0.take (8 * (len / 2)))).drop l) ++
           (decodeU32PairSlice (bs0.drop (8 * (len / 2)))).drop r) := by rw [List.append_assoc]
      exact h1.trans ((List.perm_append_comm.append_right _).trans (by rw [List.append_assoc]))
    exact (hp.trans hrearr).trans (by rw [hA, hB, hAB])
  have hsort : List.Pairwise u32PairLe ((front ++ back).map unpack64) := by
    rw [List.map_append]
    refine List.pairwise_append.mpr ⟨hinv.hfrontSort, hinv.hbackSort, fun x hx y hy => ?_⟩
    have hx' := hinv.hfrontPerm.mem_iff.mp hx
    have hy' := hinv.hbackPerm.mem_iff.mp hy
    rw [← hlEq, ← hrEq] at hy'
    rw [List.mem_append] at hx' hy'
    rcases hx' with hxA | hxB <;> rcases hy' with hyA | hyB
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxA
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hyA
      have hi' : i < l := by simp [decodeU32PairSlice_length_div, hbsLen] at hi; omega
      have hj' : l + j < len / 2 := by simp [decodeU32PairSlice_length_div, hbsLen] at hj; omega
      rw [List.getElem_take, List.getElem_drop]
      exact pairwise_getElem_le hsortA (by omega) (by simp [decodeU32PairSlice_length_div, hbsLen]; omega)
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxA
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hyB
      have hi' : i < l := by simp [decodeU32PairSlice_length_div, hbsLen] at hi; omega
      have hj' : r + j < len - len / 2 := by simp [decodeU32PairSlice_length_div, hbsLen] at hj; omega
      rw [List.getElem_take, List.getElem_drop, decodeU32PairSlice_take_getElem hbsLen hmid (by omega),
          decodeU32PairSlice_drop_getElem hbsLen hmid hj']
      exact hinv.hAFront i hi' (r + j) (by omega) hj'
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hxB
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hyA
      have hj' : j < r := by simp [decodeU32PairSlice_length_div, hbsLen] at hj; omega
      have hi' : l + i < len / 2 := by simp [decodeU32PairSlice_length_div, hbsLen] at hi; omega
      rw [List.getElem_take, List.getElem_drop, decodeU32PairSlice_drop_getElem hbsLen hmid (by omega),
          decodeU32PairSlice_take_getElem hbsLen hmid hi']
      exact u32PairLe_of_lt (hinv.hBFront j hj' (l + i) (by omega) hi')
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxB
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hyB
      have hi' : i < r := by simp [decodeU32PairSlice_length_div, hbsLen] at hi; omega
      have hj' : r + j < len - len / 2 := by simp [decodeU32PairSlice_length_div, hbsLen] at hj; omega
      rw [List.getElem_take, List.getElem_drop]
      exact pairwise_getElem_le hsortB (by omega) (by simp [decodeU32PairSlice_length_div, hbsLen]; omega)
  refine ⟨hlEq, hrEq, hbytes, ?_, ?_⟩
  · rw [decodeU32PairSlice_flatMap_leBytes64]; exact hperm
  · rw [decodeU32PairSlice_flatMap_leBytes64]; exact hsort

private theorem mergeInv_finish_odd {bs0 : List (BitVec 8)} {len l r lr rr : Nat}
    {front back : List (BitVec 64)} {scr : List (BitVec 8)}
    (hlen32 : len ≤ 32) (hodd : len % 2 = 1) (hbsLen : bs0.length = 8 * len)
    (hsortA : List.Pairwise u32PairLe (decodeU32PairSlice (bs0.take (8 * (len / 2)))))
    (hsortB : List.Pairwise u32PairLe (decodeU32PairSlice (bs0.drop (8 * (len / 2)))))
    (hinv : MergeInv bs0 len (len / 2) l r lr rr front back scr) :
    let wM := if l < lr then Arm64.word64OfBytesLE bs0 (8 * l) else Arm64.word64OfBytesLE bs0 (8 * (len / 2 + r))
    let scr' := writeBytesAt scr (232 + 8 * (len / 2)) (Arm64.leBytes64 wM)
    let out := front ++ [wM] ++ back
    ((l + 1 = lr ∧ r = rr) ∨ (l = lr ∧ r + 1 = rr)) ∧
    scr'.length = 496 ∧
    (scr'.drop 232).take (8 * len) = out.flatMap Arm64.leBytes64 ∧
    List.Perm (decodeU32PairSlice (out.flatMap Arm64.leBytes64)) (decodeU32PairSlice bs0) ∧
    List.Pairwise u32PairLe (decodeU32PairSlice (out.flatMap Arm64.leBytes64)) := by
  have hmid : len / 2 ≤ len := by omega
  have hlrLe := hinv.hlrLe
  have hrrLe := hinv.hrrLe
  have hgap : (l + 1 = lr ∧ r = rr) ∨ (l = lr ∧ r + 1 = rr) := by
    have h1 := hinv.hlrSum; have h2 := hinv.hrevSum; have h3 := hinv.hlLe; have h4 := hinv.hrLe; omega
  dsimp only
  let wM := if l < lr then Arm64.word64OfBytesLE bs0 (8 * l) else Arm64.word64OfBytesLE bs0 (8 * (len / 2 + r))
  let scr' := writeBytesAt scr (232 + 8 * (len / 2)) (Arm64.leBytes64 wM)
  let out := front ++ [wM] ++ back
  have hscr'Len : scr'.length = 496 := by dsimp only [scr']; rw [writeBytesAt_length (by rw [hinv.hscrLen, leBytes64_len']; omega), hinv.hscrLen]
  have hbytes : (scr'.drop 232).take (8 * len) = out.flatMap Arm64.leBytes64 := by
    rw [show 8 * len = (8 * (len / 2) + 8) + 8 * (len / 2) by omega, List.take_add, List.drop_drop]
    have hL : (scr'.drop 232).take (8 * (len / 2) + 8) = (front ++ [wM]).flatMap Arm64.leBytes64 := by
      dsimp only [scr']
      rw [drop_take_writeBytesAt_append (by rw [hinv.hscrLen]; omega)
          (by rw [flatMap_leBytes64_length, hinv.hfrontLen]) hinv.hfrontBytes, List.flatMap_append]
      rfl
    have hR : (scr'.drop (232 + (8 * (len / 2) + 8))).take (8 * (len / 2)) = back.flatMap Arm64.leBytes64 := by
      dsimp only [scr']
      rw [drop_take_writeBytesAt_disj_right (by rw [leBytes64_len']; omega) (by rw [hinv.hscrLen, leBytes64_len']; omega),
          show 232 + (8 * (len / 2) + 8) = 232 + 8 * (len - len / 2) by omega]
      exact hinv.hbackBytes
    rw [hL, hR]; simp [out, List.flatMap_append]
  have hAB : decodeU32PairSlice (bs0.take (8 * (len / 2))) ++ decodeU32PairSlice (bs0.drop (8 * (len / 2))) =
      decodeU32PairSlice bs0 := by
    rw [← decodeU32PairSlice_append _ _ (by simp [hbsLen]), List.take_append_drop]
  have hperm : List.Perm (out.map unpack64) (decodeU32PairSlice bs0) := by
    dsimp only [out]; simp only [List.map_append, List.map_singleton]
    rcases hgap with ⟨hll, rfl⟩ | ⟨rfl, hrr⟩
    · have hlLt : l < len / 2 := by have := hinv.hlrLe; omega
      have hwM : wM = Arm64.word64OfBytesLE bs0 (8 * l) := by simp [wM, show l < lr by omega]
      rw [hwM]
      have hAdrop : (decodeU32PairSlice (bs0.take (8 * (len / 2)))).drop l =
          unpack64 (Arm64.word64OfBytesLE bs0 (8 * l)) :: (decodeU32PairSlice (bs0.take (8 * (len / 2)))).drop lr := by
        have h := list_drop_eq_cons_getElem (l := decodeU32PairSlice (bs0.take (8 * (len / 2)))) (i := l)
          (by simp [decodeU32PairSlice_length_div, hbsLen]; omega)
        rwa [hll, decodeU32PairSlice_take_getElem hbsLen hmid hlLt] at h
      have hA : (decodeU32PairSlice (bs0.take (8 * (len / 2)))).take l ++
          (unpack64 (Arm64.word64OfBytesLE bs0 (8 * l)) :: (decodeU32PairSlice (bs0.take (8 * (len / 2)))).drop lr) =
          decodeU32PairSlice (bs0.take (8 * (len / 2))) := by rw [← hAdrop, List.take_append_drop]
      have hB : (decodeU32PairSlice (bs0.drop (8 * (len / 2)))).take r ++
          (decodeU32PairSlice (bs0.drop (8 * (len / 2)))).drop r =
          decodeU32PairSlice (bs0.drop (8 * (len / 2))) := List.take_append_drop ..
      have hp1 := (hinv.hfrontPerm.append_right [unpack64 (Arm64.word64OfBytesLE bs0 (8 * l))]).append hinv.hbackPerm
      have hp2 : List.Perm
          (((decodeU32PairSlice (bs0.take (8 * (len / 2)))).take l ++ (decodeU32PairSlice (bs0.drop (8 * (len / 2)))).take r) ++
           [unpack64 (Arm64.word64OfBytesLE bs0 (8 * l))] ++
           ((decodeU32PairSlice (bs0.take (8 * (len / 2)))).drop lr ++ (decodeU32PairSlice (bs0.drop (8 * (len / 2)))).drop r))
          (((decodeU32PairSlice (bs0.take (8 * (len / 2)))).take l ++
            (unpack64 (Arm64.word64OfBytesLE bs0 (8 * l)) :: (decodeU32PairSlice (bs0.take (8 * (len / 2)))).drop lr)) ++
           ((decodeU32PairSlice (bs0.drop (8 * (len / 2)))).take r ++ (decodeU32PairSlice (bs0.drop (8 * (len / 2)))).drop r)) := by
        simp only [List.append_assoc, List.singleton_append]
        refine List.Perm.append_left _ ?_
        have h1 : List.Perm
            ((decodeU32PairSlice (bs0.drop (8 * (len / 2)))).take r ++
             (unpack64 (Arm64.word64OfBytesLE bs0 (8 * l)) ::
              ((decodeU32PairSlice (bs0.take (8 * (len / 2)))).drop lr ++ (decodeU32PairSlice (bs0.drop (8 * (len / 2)))).drop r)))
            (unpack64 (Arm64.word64OfBytesLE bs0 (8 * l)) ::
             ((decodeU32PairSlice (bs0.drop (8 * (len / 2)))).take r ++
              ((decodeU32PairSlice (bs0.take (8 * (len / 2)))).drop lr ++ (decodeU32PairSlice (bs0.drop (8 * (len / 2)))).drop r))) :=
          List.perm_middle
        refine h1.trans (List.Perm.cons _ ?_)
        have h2 : List.Perm
            ((decodeU32PairSlice (bs0.drop (8 * (len / 2)))).take r ++
             ((decodeU32PairSlice (bs0.take (8 * (len / 2)))).drop lr ++ (decodeU32PairSlice (bs0.drop (8 * (len / 2)))).drop r))
            (((decodeU32PairSlice (bs0.drop (8 * (len / 2)))).take r ++ (decodeU32PairSlice (bs0.take (8 * (len / 2)))).drop lr) ++
             (decodeU32PairSlice (bs0.drop (8 * (len / 2)))).drop r) := by rw [List.append_assoc]
        exact h2.trans ((List.perm_append_comm.append_right _).trans (List.Perm.of_eq (List.append_assoc ..)))
      exact (hp1.trans hp2).trans (by rw [hA, hB, hAB])
    · have hrLt : r < len - len / 2 := by have := hinv.hrrLe; omega
      have hwM : wM = Arm64.word64OfBytesLE bs0 (8 * (len / 2 + r)) := by simp [wM]
      rw [hwM]
      have hBdrop : (decodeU32PairSlice (bs0.drop (8 * (len / 2)))).drop r =
          unpack64 (Arm64.word64OfBytesLE bs0 (8 * (len / 2 + r))) :: (decodeU32PairSlice (bs0.drop (8 * (len / 2)))).drop rr := by
        have h := list_drop_eq_cons_getElem (l := decodeU32PairSlice (bs0.drop (8 * (len / 2)))) (i := r)
          (by simp [decodeU32PairSlice_length_div, hbsLen]; omega)
        rwa [hrr, decodeU32PairSlice_drop_getElem hbsLen hmid hrLt] at h
      have hA : (decodeU32PairSlice (bs0.take (8 * (len / 2)))).take l ++
          (decodeU32PairSlice (bs0.take (8 * (len / 2)))).drop l =
          decodeU32PairSlice (bs0.take (8 * (len / 2))) := List.take_append_drop ..
      have hB : (decodeU32PairSlice (bs0.drop (8 * (len / 2)))).take r ++
          (unpack64 (Arm64.word64OfBytesLE bs0 (8 * (len / 2 + r))) :: (decodeU32PairSlice (bs0.drop (8 * (len / 2)))).drop rr) =
          decodeU32PairSlice (bs0.drop (8 * (len / 2))) := by rw [← hBdrop, List.take_append_drop]
      have hp1 := (hinv.hfrontPerm.append_right [unpack64 (Arm64.word64OfBytesLE bs0 (8 * (len / 2 + r)))]).append hinv.hbackPerm
      have hp2 : List.Perm
          (((decodeU32PairSlice (bs0.take (8 * (len / 2)))).take l ++ (decodeU32PairSlice (bs0.drop (8 * (len / 2)))).take r) ++
           [unpack64 (Arm64.word64OfBytesLE bs0 (8 * (len / 2 + r)))] ++
           ((decodeU32PairSlice (bs0.take (8 * (len / 2)))).drop l ++ (decodeU32PairSlice (bs0.drop (8 * (len / 2)))).drop rr))
          (((decodeU32PairSlice (bs0.take (8 * (len / 2)))).take l ++ (decodeU32PairSlice (bs0.take (8 * (len / 2)))).drop l) ++
           ((decodeU32PairSlice (bs0.drop (8 * (len / 2)))).take r ++
            (unpack64 (Arm64.word64OfBytesLE bs0 (8 * (len / 2 + r))) :: (decodeU32PairSlice (bs0.drop (8 * (len / 2)))).drop rr))) := by
        simp only [List.append_assoc, List.singleton_append]
        refine List.Perm.append_left _ ?_
        have h1 : List.Perm
            ((decodeU32PairSlice (bs0.drop (8 * (len / 2)))).take r ++
             (unpack64 (Arm64.word64OfBytesLE bs0 (8 * (len / 2 + r))) ::
              ((decodeU32PairSlice (bs0.take (8 * (len / 2)))).drop l ++ (decodeU32PairSlice (bs0.drop (8 * (len / 2)))).drop rr)))
            ((decodeU32PairSlice (bs0.drop (8 * (len / 2)))).take r ++
             ((decodeU32PairSlice (bs0.take (8 * (len / 2)))).drop l ++
              (unpack64 (Arm64.word64OfBytesLE bs0 (8 * (len / 2 + r))) :: (decodeU32PairSlice (bs0.drop (8 * (len / 2)))).drop rr))) :=
          List.Perm.append_left _ List.perm_middle.symm
        refine h1.trans ?_
        have h2 : List.Perm
            ((decodeU32PairSlice (bs0.drop (8 * (len / 2)))).take r ++
             ((decodeU32PairSlice (bs0.take (8 * (len / 2)))).drop l ++
              (unpack64 (Arm64.word64OfBytesLE bs0 (8 * (len / 2 + r))) :: (decodeU32PairSlice (bs0.drop (8 * (len / 2)))).drop rr)))
            (((decodeU32PairSlice (bs0.drop (8 * (len / 2)))).take r ++ (decodeU32PairSlice (bs0.take (8 * (len / 2)))).drop l) ++
             (unpack64 (Arm64.word64OfBytesLE bs0 (8 * (len / 2 + r))) :: (decodeU32PairSlice (bs0.drop (8 * (len / 2)))).drop rr)) := by
          rw [List.append_assoc]
        exact h2.trans ((List.perm_append_comm.append_right _).trans (List.Perm.of_eq (List.append_assoc ..)))
      exact (hp1.trans hp2).trans (by rw [hA, hB, hAB])
  have hsort : List.Pairwise u32PairLe (out.map unpack64) := by
    dsimp only [out]; simp only [List.map_append, List.map_singleton]
    have hfrontLeMid : ∀ x ∈ front.map unpack64, u32PairLe x (unpack64 wM) := by
      intro x hx
      have hx' := hinv.hfrontPerm.mem_iff.mp hx; rw [List.mem_append] at hx'
      rcases hgap with ⟨hll, _⟩ | ⟨rfl, hrr⟩
      · have hlLt : l < len / 2 := by have := hinv.hlrLe; omega
        rw [show wM = Arm64.word64OfBytesLE bs0 (8 * l) by simp [wM, show l < lr by omega]]
        rcases hx' with hxA | hxB
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxA
          have hi' : i < l := by simp [decodeU32PairSlice_length_div, hbsLen] at hi; omega
          rw [List.getElem_take, ← decodeU32PairSlice_take_getElem hbsLen hmid hlLt]
          exact pairwise_getElem_le hsortA (by omega) (by simp [decodeU32PairSlice_length_div, hbsLen]; omega)
        · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hxB
          have hj' : j < r := by simp [decodeU32PairSlice_length_div, hbsLen] at hj; omega
          rw [List.getElem_take, decodeU32PairSlice_drop_getElem hbsLen hmid (by omega)]
          exact u32PairLe_of_lt (hinv.hBFront j hj' l (Nat.le_refl _) hlLt)
      · have hrLt : r < len - len / 2 := by have := hinv.hrrLe; omega
        rw [show wM = Arm64.word64OfBytesLE bs0 (8 * (len / 2 + r)) by simp [wM]]
        rcases hx' with hxA | hxB
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxA
          have hi' : i < l := by simp [decodeU32PairSlice_length_div, hbsLen] at hi; omega
          rw [List.getElem_take, decodeU32PairSlice_take_getElem hbsLen hmid (by omega)]
          exact hinv.hAFront i hi' r (Nat.le_refl _) hrLt
        · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hxB
          have hj' : j < r := by simp [decodeU32PairSlice_length_div, hbsLen] at hj; omega
          rw [List.getElem_take, ← decodeU32PairSlice_drop_getElem hbsLen hmid hrLt]
          exact pairwise_getElem_le hsortB (by omega) (by simp [decodeU32PairSlice_length_div, hbsLen]; omega)
    have hmidLeBack : ∀ y ∈ back.map unpack64, u32PairLe (unpack64 wM) y := by
      intro y hy
      have hy' := hinv.hbackPerm.mem_iff.mp hy; rw [List.mem_append] at hy'
      rcases hgap with ⟨hll, rfl⟩ | ⟨rfl, hrr⟩
      · have hlLt : l < len / 2 := by have := hinv.hlrLe; omega
        rw [show wM = Arm64.word64OfBytesLE bs0 (8 * l) by simp [wM, show l < lr by omega]]
        rcases hy' with hyA | hyB
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hyA
          have hi' : lr + i < len / 2 := by simp [decodeU32PairSlice_length_div, hbsLen] at hi; omega
          rw [List.getElem_drop, ← decodeU32PairSlice_take_getElem hbsLen hmid hlLt]
          exact pairwise_getElem_le hsortA (by omega) (by simp [decodeU32PairSlice_length_div, hbsLen]; omega)
        · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hyB
          have hj' : r + j < len - len / 2 := by simp [decodeU32PairSlice_length_div, hbsLen] at hj; omega
          rw [List.getElem_drop, decodeU32PairSlice_drop_getElem hbsLen hmid hj']
          exact hinv.hBBack (r + j) (by omega) hj' l (by omega)
      · have hrLt : r < len - len / 2 := by have := hinv.hrrLe; omega
        rw [show wM = Arm64.word64OfBytesLE bs0 (8 * (len / 2 + r)) by simp [wM]]
        rcases hy' with hyA | hyB
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hyA
          have hi' : l + i < len / 2 := by simp [decodeU32PairSlice_length_div, hbsLen] at hi; omega
          rw [List.getElem_drop, decodeU32PairSlice_take_getElem hbsLen hmid hi']
          exact u32PairLe_of_lt (hinv.hABack (l + i) (by omega) hi' r (by omega))
        · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hyB
          have hj' : rr + j < len - len / 2 := by simp [decodeU32PairSlice_length_div, hbsLen] at hj; omega
          rw [List.getElem_drop, ← decodeU32PairSlice_drop_getElem hbsLen hmid hrLt]
          exact pairwise_getElem_le hsortB (by omega) (by simp [decodeU32PairSlice_length_div, hbsLen]; omega)
    refine List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨hinv.hfrontSort, List.pairwise_singleton _ _,
      fun x hx y hy => by rw [List.mem_singleton] at hy; subst hy; exact hfrontLeMid x hx⟩, hinv.hbackSort, fun x hx y hy => ?_⟩
    rw [List.mem_append, List.mem_singleton] at hx
    rcases hx with hxF | rfl
    · exact u32PairLe_trans (hfrontLeMid x hxF) (hmidLeBack y hy)
    · exact hmidLeBack y hy
  refine ⟨hgap, hscr'Len, hbytes, ?_, ?_⟩
  · rw [decodeU32PairSlice_flatMap_leBytes64]; exact hperm
  · rw [decodeU32PairSlice_flatMap_leBytes64]; exact hsort

/-- Bidirectional merge loop (`blk 113..122` → `blk 123`) in Tier-1 `BufReaches`.
Stops at `blk 123` right before the `memcpy` call with the merged sorted bytes staged at `ab 0 + 232`. -/
public theorem bidirectionalMergeLoop_ok
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {vBase v0 v1 : BitVec 64} {len : Nat} {scr0 bs0 : List (BitVec 8)}
    {Stop : StepOutcome → BufMem → Prop}
    (hlen18 : 18 ≤ len) (hlen32 : len ≤ 32)
    (hscrLen : scr0.length = 496) (hbsLen : bs0.length = 8 * len)
    (hvb : vBase.toNat + 8 * len ≤ 2 ^ 64)
    (hsortA : List.Pairwise u32PairLe (decodeU32PairSlice (bs0.take (8 * (len / 2)))))
    (hsortB : List.Pairwise u32PairLe (decodeU32PairSlice (bs0.drop (8 * (len / 2)))))
    (h123 : ∀ scr' outBs, scr'.length = 496 → outBs.length = 8 * len →
      (scr'.drop 232).take (8 * len) = outBs →
      List.Perm (decodeU32PairSlice outBs) (decodeU32PairSlice bs0) →
      List.Pairwise u32PairLe (decodeU32PairSlice outBs) →
      BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) symAddr ab tls Stop 123
        [.int .w64 (BitVec.ofNat 64 (8 * len)), .int .w64 vBase] []
        [BufCell.init (ab 0) .full scr', BufCell.init vBase .full bs0]) :
    BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) symAddr ab tls Stop 113
      [.int .w64 v0, .int .w64 v1, .int .w64 (BitVec.ofNat 64 len), .int .w64 vBase,
       .int .w64 (BitVec.ofNat 64 (len / 2)), .int .w64 (vBase + BitVec.ofNat 64 (8 * (len / 2)))]
      [] [BufCell.init (ab 0) .full scr0, BufCell.init vBase .full bs0] := by
  let mid := len / 2
  have hmidLe : mid ≤ len := by omega
  -- B113 -> B115
  buf_enter; buf_pure
  rw [bv_ofNat_shl3 (by omega),
    show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
    bv_sub_ofNat_eq (by omega : 8 ≤ 8 * len) (by omega : 8 * len < 2 ^ 64)]
  have hinv0 : MergeInv bs0 len 0 0 0 mid (len - mid) [] [] scr0 :=
    mergeInv_init hscrLen hbsLen
  -- B121 -> B122 -> B123 bounds-check epilogue
  have h121 : ∀ scr' outBs (p0 p1 : BitVec 64) (lF rF lrF rrF : Nat),
      scr'.length = 496 → outBs.length = 8 * len →
      (scr'.drop 232).take (8 * len) = outBs →
      List.Perm (decodeU32PairSlice outBs) (decodeU32PairSlice bs0) →
      List.Pairwise u32PairLe (decodeU32PairSlice outBs) →
      lF = lrF → rF = rrF → lrF ≤ mid → rrF ≤ len - mid →
      BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) symAddr ab tls Stop 121
        [.int .w64 p0, .int .w64 p1, .int .w64 (BitVec.ofNat 64 (8 * len)), .int .w64 vBase,
         .int .w64 (vBase + BitVec.ofNat 64 (8 * lF)),
         .int .w64 (vBase + BitVec.ofNat 64 (8 * (mid + rF))),
         .int .w64 (vBase + BitVec.ofNat 64 (8 * (mid + rrF)) - 8#64),
         .int .w64 (vBase + BitVec.ofNat 64 (8 * lrF))] []
        [BufCell.init (ab 0) .full scr', BufCell.init vBase .full bs0] := by
    intro scr' outBs p0 p1 lF rF lrF rrF hscr' hout hbytes hperm hsort hlEq hrEq hlr hrr
    buf_enter; buf_pure
    rw [hlEq]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    buf_enter; buf_pure
    rw [hrEq]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    exact h123 scr' outBs hscr' hout hbytes hperm hsort
  -- Loop B115..B118, B114 by induction on `rem = mid - k`
  have hloop : ∀ rem k l r lr rr front back scr (p0 p1 : BitVec 64),
      k + rem = mid → 1 ≤ rem → MergeInv bs0 len k l r lr rr front back scr →
      BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) symAddr ab tls Stop 115
        [.int .w64 p0, .int .w64 p1, .int .w64 (BitVec.ofNat 64 (8 * len)),
         .int .w64 (BitVec.ofNat 64 len), .int .w64 vBase,
         .int .w64 (vBase + BitVec.ofNat 64 (8 * l)),
         .int .w64 (BitVec.ofNat 64 mid),
         .int .w64 (vBase + BitVec.ofNat 64 (8 * (mid + r))),
         .int .w64 (BitVec.ofNat 64 k),
         .int .w64 (vBase + BitVec.ofNat 64 (8 * (mid + rr)) - 8#64),
         .int .w64 (BitVec.ofNat 64 (8 * (len - 1 - k))),
         .int .w64 (vBase + BitVec.ofNat 64 (8 * lr) - 8#64),
         .int .w64 (ab 0 + BitVec.ofNat 64 232)] []
        [BufCell.init (ab 0) .full scr, BufCell.init vBase .full bs0] := by
    intro rem
    induction rem with
    | zero => intro _ _ _ _ _ _ _ _ _ _ _ h1; omega
    | succ rem' ih =>
      intro k l r lr rr front back scr p0 p1 hsum _ hinv
      have hkLt : k < mid := by omega
      have hlLt : l < mid := by have h1 := hinv.hlrSum; omega
      have hrLt : r < len - mid := by have h1 := hinv.hlrSum; omega
      have hlrPos : 1 ≤ lr := by have h1 := hinv.hrevSum; have h2 := hinv.hlrLe; have h3 := hinv.hrrLe; omega
      have hrrPos : 1 ≤ rr := by have h1 := hinv.hrevSum; have h2 := hinv.hlrLe; have h3 := hinv.hrrLe; omega
      let wL := Arm64.word64OfBytesLE bs0 (8 * l)
      let wR := Arm64.word64OfBytesLE bs0 (8 * (mid + r))
      let wLR := Arm64.word64OfBytesLE bs0 (8 * (lr - 1))
      let wRR := Arm64.word64OfBytesLE bs0 (8 * (mid + (rr - 1)))
      let pickR := pairLt64 wR wL
      let pickLR := pairLt64 wRR wLR
      let wF := if pickR then wR else wL
      let wB := if pickLR then wLR else wRR
      let l' := l + if pickR then 0 else 1
      let r' := r + if pickR then 1 else 0
      let lr' := lr - if pickLR then 1 else 0
      let rr' := rr - if pickLR then 0 else 1
      let scr1 := writeBytesAt scr (232 + 8 * k) (Arm64.leBytes64 wF)
      let scr2 := writeBytesAt scr1 (232 + 8 * (len - 1 - k)) (Arm64.leBytes64 wB)
      have hscr1Len : scr1.length = 496 := by dsimp only [scr1]; rw [writeBytesAt_length (by rw [hinv.hscrLen, leBytes64_len']; omega), hinv.hscrLen]
      -- Shared continuation at B114 (after front step wrote wF and back comparison finished)
      have h114 : ∀ (bBack : Bool),
          ((if bBack = true then (0#32 : BitVec 32) else 1#32) = (if pickLR then 1#32 else 0#32)) →
          BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) symAddr ab tls Stop 114
            [.int .w64 p0, .int .w64 p1, .int .w64 (BitVec.ofNat 64 (8 * len)),
             .int .w64 (BitVec.ofNat 64 len), .int .w64 vBase,
             .int .w64 (vBase + BitVec.ofNat 64 (8 * l)),
             .int .w64 (BitVec.ofNat 64 mid),
             .int .w64 (vBase + BitVec.ofNat 64 (8 * (mid + r))),
             .int .w64 (BitVec.ofNat 64 k),
             .bool bBack,
             .int .w64 (vBase + BitVec.ofNat 64 (8 * (mid + rr)) - 8#64),
             .int .w64 (BitVec.ofNat 64 (8 * (len - 1 - k))),
             .int .w64 (vBase + BitVec.ofNat 64 (8 * lr) - 8#64),
             .int .w64 (ab 0 + BitVec.ofNat 64 232),
             .int .w64 ((if pickR then (1#32 : BitVec 32) else 0#32).zeroExtend 64)] []
            [BufCell.init (ab 0) .full scr1, BufCell.init vBase .full bs0] := by
        intro bBack hbBack
        buf_enter; buf_pure
        rw [hbBack, bv_xor1_bool]
        have hpickLR_ne0 : ((if pickLR then (1#32 : BitVec 32) else 0#32) != 0#32) = pickLR := by
          cases pickLR <;> decide
        rw [hpickLR_ne0, bv_zext32_shl3_bool, bv_zext32_shl3_bool, bv_zext32_shl3_bool,
            bv_ashr63_shl63_bool]
        have hLoadBackAddr : (if pickLR = true then vBase + BitVec.ofNat 64 (8 * lr) - 8#64
            else vBase + BitVec.ofNat 64 (8 * (mid + rr)) - 8#64) =
            vBase + BitVec.ofNat 64 (if pickLR then 8 * (lr - 1) else 8 * (mid + (rr - 1))) := by
          cases pickLR <;> (simp only [Bool.false_eq_true, ↓reduceIte]; rw [bv_sub_ofNat _ (by omega)]; congr 2; omega)
        refine buf_step_load_at 1 (by exact hLoadBackAddr) rfl
          (BufCell.read_init_w64 _ _ _ _ (by rw [hbsLen]; omega) (by rw [hbsLen]; have := hinv.hlrLe; have := hinv.hrrLe; split <;> omega)) ?_
        have hwbEq : Arm64.word64OfBytesLE bs0 (if pickLR then 8 * (lr - 1) else 8 * (mid + (rr - 1))) = wB := by
          cases h : pickLR <;> simp [wB, wLR, wRR, h]
        rw [hwbEq]
        buf_pure
        rw [bv_shl3_neg1_or_0]
        refine buf_step_store_at 0 (by rw [show (232#64 : BitVec 64) = BitVec.ofNat 64 232 from rfl, bv_add_ofNat] : ab 0 + 232#64 + BitVec.ofNat 64 (8 * (len - 1 - k)) = ab 0 + BitVec.ofNat 64 (232 + 8 * (len - 1 - k)))
          (rfl : envGet _ _ = .int .w64 wB) rfl
          (BufCell.write_init_at _ _ _ _ _ (by rw [hscr1Len]; omega) (by rw [hscr1Len, MemW.bytes]; omega)) ?_
        dsimp only [BufMem.replaceAt, List.take, List.drop, List.cons_append, List.nil_append]
        buf_pure
        have hscr2Eq : updateBytes scr1 (232 + 8 * (len - 1 - k)) (Val.encodeLE .w64 (.int .w64 wB)) = scr2 := rfl
        rw [hscr2Eq]
        have hinv' := mergeInv_step hlen18 hlen32 hbsLen hkLt hsortA hsortB hinv
        have hStepPtrs :
            vBase + BitVec.ofNat 64 (8 * l) + BitVec.ofNat 64 (8 * if (!pickR) = true then 1 else 0) =
              vBase + BitVec.ofNat 64 (8 * l') ∧
            vBase + BitVec.ofNat 64 (8 * (mid + r)) + BitVec.ofNat 64 (8 * if pickR = true then 1 else 0) =
              vBase + BitVec.ofNat 64 (8 * (mid + r')) ∧
            vBase + BitVec.ofNat 64 (8 * lr) - 8#64 + (if pickLR = true then 0xfffffffffffffff8#64 else 0#64) =
              vBase + BitVec.ofNat 64 (8 * lr') - 8#64 ∧
            vBase + BitVec.ofNat 64 (8 * (mid + rr)) - 8#64 + BitVec.ofNat 64 (8 * if pickLR = true then 1 else 0) - 8#64 =
              vBase + BitVec.ofNat 64 (8 * (mid + rr')) - 8#64 ∧
            BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · rw [bv_add_ofNat]; congr 2; dsimp only [l']; cases pickR <;> simp; omega
          · rw [bv_add_ofNat]; congr 2; dsimp only [r']; cases pickR <;> simp; omega
          · cases hpl : pickLR
            · simp only [lr', pickLR, hpl, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero, BitVec.add_zero]
            · simp only [lr', pickLR, hpl, ↓reduceIte]
              have hEq : BitVec.ofNat 64 (8 * lr) = BitVec.ofNat 64 (8 * (lr - 1)) + 8#64 := by
                rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]; congr 1; omega
              rw [hEq]; bv_solve
          · cases hpl : pickLR
            · simp only [rr', pickLR, hpl, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, BitVec.add_zero]
              have hEq : BitVec.ofNat 64 (8 * (mid + rr)) = BitVec.ofNat 64 (8 * (mid + (rr - 1))) + 8#64 := by
                rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]; congr 1; omega
              rw [hEq]; bv_solve
            · simp only [rr', pickLR, hpl, ↓reduceIte, Nat.sub_zero, Nat.mul_one]
              rw [show BitVec.ofNat 64 8 = 8#64 from rfl]; bv_solve
          · rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
        rcases hStepPtrs with ⟨hpL, hpR, hpLR, hpRR, hk1⟩
        rw [hpL, hpR, hpLR, hpRR, hk1]
        have hcmp : (BitVec.ofNat 64 mid == BitVec.ofNat 64 (k + 1)) = decide (rem' = 0) := by
          by_cases hr0 : rem' = 0
          · simp [show k + 1 = mid by omega, hr0]
          · have hne : BitVec.ofNat 64 mid ≠ BitVec.ofNat 64 (k + 1) := fun heq => by
              have := congrArg BitVec.toNat heq
              simp [Nat.mod_eq_of_lt (by omega : mid < 2 ^ 64), Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64)] at this; omega
            simp [beq_eq_false_iff_ne.mpr hne, hr0]
        rw [hcmp]
        cases rem' with
        | zero =>
          simp only [decide_true, ↓reduceIte]
          have hkMid : k + 1 = mid := by omega
          rw [hkMid] at hinv'
          -- B119: even/odd check
          buf_enter; buf_pure
          rw [bv_and1_eq0 len (by omega)]
          by_cases heven : len % 2 = 0
          · simp only [heven, decide_true, ↓reduceIte]
            obtain ⟨hlEq, hrEq, hbytes, hperm, hsort⟩ := mergeInv_finish_even heven hbsLen hsortA hsortB hinv'
            exact h121 scr2 ((front ++ [wF] ++ (wB :: back)).flatMap Arm64.leBytes64) p0 p1 l' r' lr' rr'
              hinv'.hscrLen (by rw [flatMap_leBytes64_length]; simp [hinv.hfrontLen, hinv.hbackLen]; omega)
              hbytes hperm hsort hlEq hrEq hinv'.hlrLe hinv'.hrrLe
          · have hodd : len % 2 = 1 := by omega
            simp only [heven, decide_false, Bool.false_eq_true, ↓reduceIte]
            -- B120: write middle element for odd len
            buf_enter; buf_pure
            obtain ⟨hgap, hscr3Len, hbytes, hperm, hsort⟩ := mergeInv_finish_odd hlen32 hodd hbsLen hsortA hsortB hinv'
            have hl'Le : l' ≤ lr' := hinv'.hlLe
            have hlr'Le : lr' ≤ mid := hinv'.hlrLe
            have hrr'Le : rr' ≤ len - mid := hinv'.hrrLe
            have hgap' : (l' + 1 = lr' ∧ r' = rr') ∨ (l' = lr' ∧ r' + 1 = rr') := hgap
            have hultL : (vBase + BitVec.ofNat 64 (8 * l')).ult (vBase + BitVec.ofNat 64 (8 * lr')) = decide (l' < lr') := by
              rw [bv_add_ult_of_noWrap (by omega) (by omega)]
              by_cases h : l' < lr' <;> simp [h] <;> omega
            have huleL : (vBase + BitVec.ofNat 64 (8 * lr')).ule (vBase + BitVec.ofNat 64 (8 * l')) = decide (lr' ≤ l') := by
              rw [bv_add_ule_of_noWrap (by omega) (by omega)]
              by_cases h : lr' ≤ l' <;> simp [h] <;> omega
            rw [hultL, huleL]
            have hLoadMidAddr : (if decide (l' < lr') = true then vBase + BitVec.ofNat 64 (8 * l')
                else vBase + BitVec.ofNat 64 (8 * (mid + r'))) =
                vBase + BitVec.ofNat 64 (if l' < lr' then 8 * l' else 8 * (mid + r')) := by
              by_cases h : l' < lr' <;> simp [h]
            refine buf_step_load_at 1 (addr := vBase + BitVec.ofNat 64 (if l' < lr' then 8 * l' else 8 * (mid + r')))
              (by exact hLoadMidAddr) rfl
              (BufCell.read_init_w64 _ _ _ _ (by rw [hbsLen]; omega) (by rw [hbsLen]; rcases hgap' with ⟨_, _⟩ | ⟨_, _⟩ <;> (split <;> omega))) ?_
            buf_pure
            have hStoreMidAddr : ab 0 + BitVec.ofNat 64 232 + (BitVec.ofNat 64 (k + 1) <<< 3) =
                ab 0 + BitVec.ofNat 64 (232 + 8 * mid) := by
              rw [hkMid, bv_ofNat_shl3 (by omega), bv_add_ofNat]
            refine buf_step_store_at 0 (addr := ab 0 + BitVec.ofNat 64 (232 + 8 * mid))
              (by exact hStoreMidAddr) (rfl : envGet _ _ = .int .w64 _) rfl
              (BufCell.write_init_at _ _ _ _ _ (by rw [hinv'.hscrLen]; omega) (by rw [hinv'.hscrLen, MemW.bytes]; omega)) ?_
            dsimp only [BufMem.replaceAt, List.take, List.drop, List.cons_append, List.nil_append]
            buf_pure
            have hwMEq : Arm64.word64OfBytesLE bs0 (if l' < lr' then 8 * l' else 8 * (mid + r')) =
                if l' < lr' then Arm64.word64OfBytesLE bs0 (8 * l') else Arm64.word64OfBytesLE bs0 (8 * (mid + r')) := by
              split <;> rfl
            rw [updateBytes_eq_writeBytesAt, hwMEq]
            have hStepM :
                vBase + BitVec.ofNat 64 (8 * l') +
                  (((if decide (lr' ≤ l') = true then (0#32 : BitVec 32) else 1#32).zeroExtend 64) <<< 3) =
                  vBase + BitVec.ofNat 64 (8 * lr') ∧
                vBase + BitVec.ofNat 64 (8 * (mid + r')) +
                  (((if decide (l' < lr') = true then (0#32 : BitVec 32) else 1#32).zeroExtend 64) <<< 3) =
                  vBase + BitVec.ofNat 64 (8 * (mid + rr')) := by
              rcases hgap' with ⟨hll, hrr⟩ | ⟨hll, hrr⟩
              · simp only [show ¬ (lr' ≤ l') by omega, show l' < lr' by omega, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
                constructor
                · rw [show ((1#32 : BitVec 32).zeroExtend 64 <<< 3) = BitVec.ofNat 64 8 from rfl, bv_add_ofNat]; congr 2; omega
                · rw [hrr, show ((0#32 : BitVec 32).zeroExtend 64 <<< 3) = 0#64 from rfl, BitVec.add_zero]
              · simp only [show lr' ≤ l' by omega, show ¬ (l' < lr') by omega, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
                constructor
                · rw [hll, show ((0#32 : BitVec 32).zeroExtend 64 <<< 3) = 0#64 from rfl, BitVec.add_zero]
                · rw [show ((1#32 : BitVec 32).zeroExtend 64 <<< 3) = BitVec.ofNat 64 8 from rfl, bv_add_ofNat]; congr 2; omega
            rw [hStepM.1, hStepM.2]
            exact h121 _ _ p0 p1 lr' rr' lr' rr' hscr3Len
              (by rw [flatMap_leBytes64_length]; simp [hinv.hfrontLen, hinv.hbackLen]; omega)
              hbytes hperm hsort rfl rfl hinv'.hlrLe hinv'.hrrLe
        | succ rem'' =>
          simp only [Nat.succ_ne_zero, decide_false, Bool.false_eq_true, ↓reduceIte]
          rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
              bv_sub_ofNat_eq (by omega : 8 ≤ 8 * (len - 1 - k)) (by omega),
              show 8 * (len - 1 - k) - 8 = 8 * (len - 1 - (k + 1)) by omega]
          exact ih (k + 1) l' r' lr' rr' (front ++ [wF]) (wB :: back) scr2 p0 p1 (by omega) (by omega) hinv'
      -- Shared continuation at B117 (after front comparison finished)
      have h117 : ∀ (bFront : Bool),
          ((if bFront = true then (0#32 : BitVec 32) else 1#32) = (if pickR then 1#32 else 0#32)) →
          BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) symAddr ab tls Stop 117
            [.int .w64 p0, .int .w64 p1, .int .w64 (BitVec.ofNat 64 (8 * len)),
             .int .w64 (BitVec.ofNat 64 len), .int .w64 vBase,
             .int .w64 (vBase + BitVec.ofNat 64 (8 * l)),
             .int .w64 (BitVec.ofNat 64 mid),
             .int .w64 (vBase + BitVec.ofNat 64 (8 * (mid + r))),
             .int .w64 (BitVec.ofNat 64 k),
             .bool bFront,
             .int .w64 (vBase + BitVec.ofNat 64 (8 * (mid + rr)) - 8#64),
             .int .w64 (BitVec.ofNat 64 (8 * (len - 1 - k))),
             .int .w64 (vBase + BitVec.ofNat 64 (8 * lr) - 8#64),
             .int .w64 (ab 0 + BitVec.ofNat 64 232)] []
            [BufCell.init (ab 0) .full scr, BufCell.init vBase .full bs0] := by
        intro bFront hbFront
        buf_enter; buf_pure
        rw [hbFront]
        -- Load wRR.lo and wLR.lo for back comparison
        refine buf_step_load_at 1 (by rw [bv_sub_ofNat _ (by omega)]; congr 2; omega : vBase + BitVec.ofNat 64 (8 * (mid + rr)) - 8#64 = vBase + BitVec.ofNat 64 (8 * (mid + (rr - 1)))) rfl
          (BufCell.read_init_w32 _ _ _ _ (by rw [hbsLen]; omega) (by rw [hbsLen]; have := hinv.hrrLe; omega)) ?_
        try buf_pure
        refine buf_step_load_at 1 (by rw [bv_sub_ofNat _ (by omega)]; congr 2; omega : vBase + BitVec.ofNat 64 (8 * lr) - 8#64 = vBase + BitVec.ofNat 64 (8 * (lr - 1))) rfl
          (BufCell.read_init_w32 _ _ _ _ (by rw [hbsLen]; omega) (by rw [hbsLen]; have := hinv.hlrLe; omega)) ?_
        buf_pure
        have hpickR_ne0 : ((if pickR then (1#32 : BitVec 32) else 0#32) != 0#32) = pickR := by
          cases pickR <;> decide
        rw [hpickR_ne0]
        have hLoadFrontAddr : (if pickR = true then vBase + BitVec.ofNat 64 (8 * (mid + r))
            else vBase + BitVec.ofNat 64 (8 * l)) =
            vBase + BitVec.ofNat 64 (if pickR then 8 * (mid + r) else 8 * l) := by
          cases pickR <;> rfl
        refine buf_step_load_at 1 (by exact hLoadFrontAddr) rfl
          (BufCell.read_init_w64 _ _ _ _ (by rw [hbsLen]; omega) (by rw [hbsLen]; split <;> omega)) ?_
        have hwfEq : Arm64.word64OfBytesLE bs0 (if pickR then 8 * (mid + r) else 8 * l) = wF := by
          cases h : pickR <;> simp [wF, wL, wR, h]
        rw [hwfEq]
        buf_pure
        have hStoreFrontAddr : ab 0 + BitVec.ofNat 64 232 + (BitVec.ofNat 64 k <<< 3) =
            ab 0 + BitVec.ofNat 64 (232 + 8 * k) := by
          rw [bv_ofNat_shl3 (by omega), bv_add_ofNat]
        refine buf_step_store_at 0 (by exact hStoreFrontAddr) (rfl : envGet _ _ = .int .w64 wF) rfl
          (BufCell.write_init_at _ _ _ _ _ (by rw [hinv.hscrLen]; omega) (by rw [hinv.hscrLen, MemW.bytes]; omega)) ?_
        dsimp only [BufMem.replaceAt, List.take, List.drop, List.cons_append, List.nil_append]
        buf_pure
        rw [updateBytes_eq_writeBytesAt, word32OfBytesLE_eq_truncate_word64, word32OfBytesLE_eq_truncate_word64]
        by_cases hloB : wRR.truncate 32 = wLR.truncate 32
        · have hneB : (wRR.truncate 32 != wLR.truncate 32) = false := by simp [hloB]
          simp only [show Arm64.word64OfBytesLE bs0 (8 * (mid + (rr - 1))) = wRR from rfl,
            show Arm64.word64OfBytesLE bs0 (8 * (lr - 1)) = wLR from rfl, hneB, Bool.false_eq_true, ↓reduceIte]
          -- B118: compare wRR.hi vs wLR.hi
          buf_enter; buf_pure
          refine buf_step_load_at 1 (by rw [bv_sub_ofNat _ (by omega), show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv_add_ofNat]; congr 2; omega : vBase + BitVec.ofNat 64 (8 * (mid + rr)) - 8#64 + 4#64 = vBase + BitVec.ofNat 64 (8 * (mid + (rr - 1)) + 4)) rfl
            (BufCell.read_init_w32 _ _ _ _ (by rw [hbsLen]; omega) (by rw [hbsLen]; have := hinv.hrrLe; omega)) ?_
          buf_pure
          refine buf_step_load_at 1 (by rw [bv_sub_ofNat _ (by omega), show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv_add_ofNat]; congr 2; omega : vBase + BitVec.ofNat 64 (8 * lr) - 8#64 + 4#64 = vBase + BitVec.ofNat 64 (8 * (lr - 1) + 4)) rfl
            (BufCell.read_init_w32 _ _ _ _ (by rw [hbsLen]; omega) (by rw [hbsLen]; have := hinv.hlrLe; omega)) ?_
          buf_pure
          rw [word32OfBytesLE_hi_eq_shr_word64, word32OfBytesLE_hi_eq_shr_word64]
          exact h114 _ (ule_sub_select_of_lo_eq wRR wLR hloB)
        · have hneB : (wRR.truncate 32 != wLR.truncate 32) = true := by simp [hloB]
          simp only [show Arm64.word64OfBytesLE bs0 (8 * (mid + (rr - 1))) = wRR from rfl,
            show Arm64.word64OfBytesLE bs0 (8 * (lr - 1)) = wLR from rfl, hneB, ↓reduceIte]
          exact h114 _ (ule_sub_select_of_lo_ne wRR wLR hloB)
      -- B115: compare wR.lo vs wL.lo
      buf_enter; try buf_pure
      refine buf_step_load_at 1 rfl rfl (BufCell.read_init_w32 _ _ _ _ (by rw [hbsLen]; omega) (by rw [hbsLen]; omega)) ?_
      try buf_pure
      refine buf_step_load_at 1 rfl rfl (BufCell.read_init_w32 _ _ _ _ (by rw [hbsLen]; omega) (by rw [hbsLen]; omega)) ?_
      buf_pure
      rw [word32OfBytesLE_eq_truncate_word64, word32OfBytesLE_eq_truncate_word64]
      by_cases hloF : wR.truncate 32 = wL.truncate 32
      · have hneF : (wR.truncate 32 != wL.truncate 32) = false := by simp [hloF]
        simp only [show Arm64.word64OfBytesLE bs0 (8 * (mid + r)) = wR from rfl,
          show Arm64.word64OfBytesLE bs0 (8 * l) = wL from rfl, hneF, Bool.false_eq_true, ↓reduceIte]
        -- B116: compare wR.hi vs wL.hi
        buf_enter; buf_pure
        refine buf_step_load_at 1 (by rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv_add_ofNat] : vBase + BitVec.ofNat 64 (8 * (mid + r)) + 4#64 = vBase + BitVec.ofNat 64 (8 * (mid + r) + 4)) rfl
          (BufCell.read_init_w32 _ _ _ _ (by rw [hbsLen]; omega) (by rw [hbsLen]; omega)) ?_
        buf_pure
        refine buf_step_load_at 1 (by rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv_add_ofNat] : vBase + BitVec.ofNat 64 (8 * l) + 4#64 = vBase + BitVec.ofNat 64 (8 * l + 4)) rfl
          (BufCell.read_init_w32 _ _ _ _ (by rw [hbsLen]; omega) (by rw [hbsLen]; omega)) ?_
        buf_pure
        rw [word32OfBytesLE_hi_eq_shr_word64, word32OfBytesLE_hi_eq_shr_word64]
        exact h117 _ (ule_sub_select_of_lo_eq wR wL hloF)
      · have hneF : (wR.truncate 32 != wL.truncate 32) = true := by simp [hloF]
        simp only [show Arm64.word64OfBytesLE bs0 (8 * (mid + r)) = wR from rfl,
          show Arm64.word64OfBytesLE bs0 (8 * l) = wL from rfl, hneF, ↓reduceIte]
        exact h117 _ (ule_sub_select_of_lo_ne wR wL hloF)
  have hStart := hloop mid 0 0 0 mid (len - mid) [] [] scr0 v0 v1 (by omega) (by omega) hinv0
  rw [show vBase + BitVec.ofNat 64 (8 * len - 8) = vBase + BitVec.ofNat 64 (8 * len) - 8#64 by
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, bv_sub_ofNat _ (by omega)]]
  simpa [mid, show mid + 0 = mid by omega, show mid + (len - mid) = len by omega,
    show len - 1 - 0 = len - 1 by omega, show 8 * (len - 1) = 8 * len - 8 by omega] using hStart


/-! ## Section 3: Pivot Selection (`blk 72..80`) & Ancestor Check (`blk 82..84, 92`) in Tier-1 `BufReaches` -/

/-- Pivot selection (`blk 72` → `blk 81` if `64 ≤ len`, or inline median3 `blk 73..80` → `blk 82` if `33 ≤ len < 64`). -/
public theorem choosePivotBuf_ok
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {vBase isLess lim ancPtr : BitVec 64} {len : Nat} {scr0 bs0 : List (BitVec 8)}
    {Stop : StepOutcome → BufMem → Prop}
    (hlen33 : 33 ≤ len) (h8len : 8 * len < 2 ^ 64)
    (_hscrLen : scr0.length = 496) (hbsLen : bs0.length = 8 * len)
    (h81 : 64 ≤ len →
      BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) symAddr ab tls Stop 81
        [.int .w64 (vBase + BitVec.ofNat 64 (8 * (4 * (len / 8)))),
         .int .w64 (vBase + BitVec.ofNat 64 (8 * (7 * (len / 8)))),
         .int .w64 (BitVec.ofNat 64 (len / 8)),
         .int .w64 (BitVec.ofNat 64 len), .int .w64 vBase, .int .w64 isLess, .int .w64 lim,
         .int .w64 ancPtr, .int .w64 56#64, .int .w64 (ab 0 + BitVec.ofNat 64 232)] []
        [BufCell.init (ab 0) .full scr0, BufCell.init vBase .full bs0])
    (h82 : ∀ pivIdx p1, pivIdx < len →
      BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) symAddr ab tls Stop 82
        [.int .w64 (vBase + BitVec.ofNat 64 (8 * pivIdx)), .int .w64 p1,
         .int .w64 (BitVec.ofNat 64 len), .int .w64 vBase, .int .w64 isLess, .int .w64 lim,
         .int .w64 ancPtr, .int .w64 56#64, .int .w64 (ab 0 + BitVec.ofNat 64 232)] []
        [BufCell.init (ab 0) .full scr0, BufCell.init vBase .full bs0]) :
    BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) symAddr ab tls Stop 72
      [.int .w64 (BitVec.ofNat 64 len), .int .w64 vBase, .int .w64 isLess, .int .w64 lim,
       .int .w64 ancPtr, .int .w64 56#64, .int .w64 (ab 0 + BitVec.ofNat 64 232)] []
      [BufCell.init (ab 0) .full scr0, BufCell.init vBase .full bs0] := by
  let step := len / 8
  have h4s : 4 * step < len := by omega
  have h7s : 7 * step < len := by omega
  buf_enter; buf_pure
  rw [bv_ofNat_shr3 (by omega), bv_ofNat_mul56 (by omega), bv_ofNat_shl5 (by omega)]
  have hge64 : (64#64 : BitVec 64).ule (BitVec.ofNat 64 len) = decide (64 ≤ len) := by
    rw [BitVec.ule_eq_decide]; simp [Nat.mod_eq_of_lt (by omega : len < 2 ^ 64)]
  rw [hge64]
  by_cases h64 : 64 ≤ len
  · simp only [h64, decide_true, ↓reduceIte]
    exact h81 h64
  · simp only [h64, decide_false, Bool.false_eq_true, ↓reduceIte]
    -- Inline median3 (B73..B80): merge universally over comparison Bool at B80, B77, B75!
    have h80 : ∀ xab (b : Bool),
        BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) symAddr ab tls Stop 80
          [.int .w64 (vBase + BitVec.ofNat 64 (8 * (4 * step))),
           .int .w64 (vBase + BitVec.ofNat 64 (8 * (7 * step))),
           .int .w64 (BitVec.ofNat 64 len), .int .w64 vBase, .int .w64 isLess, .int .w64 lim,
           .int .w64 ancPtr, .int .w64 56#64, .int .w64 (ab 0 + BitVec.ofNat 64 232),
           .bool b, .int .w64 xab] []
          [BufCell.init (ab 0) .full scr0, BufCell.init vBase .full bs0] := by
      intro xab b
      buf_enter; buf_pure
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        split
        · exact h82 (7 * step) _ h7s
        · exact h82 (4 * step) _ h4s
      · simp only [↓reduceIte]
        split
        · exact h82 (7 * step) _ h7s
        · exact h82 (4 * step) _ h4s
    have h77 : ∀ (a0 b0 c0 : BitVec 64) (b : Bool) (xab : BitVec 64),
        BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) symAddr ab tls Stop 77
          [.int .w64 (vBase + BitVec.ofNat 64 (8 * (4 * step))),
           .int .w64 (vBase + BitVec.ofNat 64 (8 * (7 * step))),
           .int .w64 (BitVec.ofNat 64 len), .int .w64 vBase, .int .w64 isLess, .int .w64 lim,
           .int .w64 ancPtr, .int .w64 56#64, .int .w64 (ab 0 + BitVec.ofNat 64 232),
           .int .w64 b0, .bool b, .int .w64 c0, .int .w64 xab] []
          [BufCell.init (ab 0) .full scr0, BufCell.init vBase .full bs0] := by
      intro a0 b0 c0 b xab
      buf_enter; buf_pure
      have h78 : BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) symAddr ab tls Stop 78
          [.int .w64 (vBase + BitVec.ofNat 64 (8 * (4 * step))),
           .int .w64 (vBase + BitVec.ofNat 64 (8 * (7 * step))),
           .int .w64 (BitVec.ofNat 64 len), .int .w64 vBase, .int .w64 isLess, .int .w64 lim,
           .int .w64 ancPtr, .int .w64 56#64, .int .w64 (ab 0 + BitVec.ofNat 64 232),
           .int .w64 b0, .int .w64 c0, .int .w64 xab] []
          [BufCell.init (ab 0) .full scr0, BufCell.init vBase .full bs0] := by
        buf_enter; buf_pure
        split
        · exact h80 xab _
        · buf_enter; buf_pure
          refine buf_step_load_at 1 (by rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv_add_ofNat] : vBase + BitVec.ofNat 64 (8 * (4 * step)) + 4#64 = vBase + BitVec.ofNat 64 (8 * (4 * step) + 4)) rfl
            (BufCell.read_init_w32 _ _ _ _ (by rw [hbsLen]; omega) (by rw [hbsLen]; omega)) ?_
          buf_pure
          refine buf_step_load_at 1 (by rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv_add_ofNat] : vBase + BitVec.ofNat 64 (8 * (7 * step)) + 4#64 = vBase + BitVec.ofNat 64 (8 * (7 * step) + 4)) rfl
            (BufCell.read_init_w32 _ _ _ _ (by rw [hbsLen]; omega) (by rw [hbsLen]; omega)) ?_
          buf_pure
          exact h80 xab _
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        split
        · have h0 := h82 0 (vBase + BitVec.ofNat 64 (8 * (4 * step))) (by omega); simpa using h0
        · exact h78
      · simp only [↓reduceIte]
        split
        · have h0 := h82 0 (vBase + BitVec.ofNat 64 (8 * (4 * step))) (by omega); simpa using h0
        · exact h78
    have h75 : ∀ a0 b0 (b : Bool),
        BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) symAddr ab tls Stop 75
          [.int .w64 (vBase + BitVec.ofNat 64 (8 * (4 * step))),
           .int .w64 (vBase + BitVec.ofNat 64 (8 * (7 * step))),
           .int .w64 (BitVec.ofNat 64 len), .int .w64 vBase, .int .w64 isLess, .int .w64 lim,
           .int .w64 ancPtr, .int .w64 56#64, .int .w64 (ab 0 + BitVec.ofNat 64 232),
           .int .w64 a0, .int .w64 b0, .bool b] []
          [BufCell.init (ab 0) .full scr0, BufCell.init vBase .full bs0] := by
      intro a0 b0 b
      buf_enter; try buf_pure
      refine buf_step_load_at 1 rfl rfl (BufCell.read_init_w32 _ _ _ _ (by rw [hbsLen]; omega) (by rw [hbsLen]; omega)) ?_
      buf_pure
      split
      · exact h77 a0 b0 _ _ _
      · buf_enter; buf_pure
        refine buf_step_load_at 1 (by rfl : vBase + 4#64 = vBase + BitVec.ofNat 64 4) rfl
          (BufCell.read_init_w32 _ _ _ _ (by rw [hbsLen]; omega) (by rw [hbsLen]; omega)) ?_
        buf_pure
        refine buf_step_load_at 1 (by rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv_add_ofNat] : vBase + BitVec.ofNat 64 (8 * (7 * step)) + 4#64 = vBase + BitVec.ofNat 64 (8 * (7 * step) + 4)) rfl
          (BufCell.read_init_w32 _ _ _ _ (by rw [hbsLen]; omega) (by rw [hbsLen]; omega)) ?_
        buf_pure
        exact h77 a0 b0 _ _ _
    -- B73 -> B75 (or B74 -> B75)
    buf_enter; try buf_pure
    refine buf_step_load_at 1 (by simp : vBase = vBase + BitVec.ofNat 64 0) rfl
      (BufCell.read_init_w32 _ _ _ _ (by rw [hbsLen]; omega) (by rw [hbsLen]; omega)) ?_
    try buf_pure
    refine buf_step_load_at 1 rfl rfl (BufCell.read_init_w32 _ _ _ _ (by rw [hbsLen]; omega) (by rw [hbsLen]; omega)) ?_
    buf_pure
    split
    · exact h75 _ _ _
    · buf_enter; buf_pure
      refine buf_step_load_at 1 (by rfl : vBase + 4#64 = vBase + BitVec.ofNat 64 4) rfl
        (BufCell.read_init_w32 _ _ _ _ (by rw [hbsLen]; omega) (by rw [hbsLen]; omega)) ?_
      buf_pure
      refine buf_step_load_at 1 (by rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv_add_ofNat] : vBase + BitVec.ofNat 64 (8 * (4 * step)) + 4#64 = vBase + BitVec.ofNat 64 (8 * (4 * step) + 4)) rfl
        (BufCell.read_init_w32 _ _ _ _ (by rw [hbsLen]; omega) (by rw [hbsLen]; omega)) ?_
      buf_pure
      exact h75 _ _ _

@[expose] public def ancOwnU32 : PairAncPivot → SepProp
  | none => emp
  | some (ap, dq, abs) => ptsTo ap dq abs

@[expose] public def ancPtrU32 : PairAncPivot → BitVec 64
  | none => 0#64
  | some (ap, _, _) => ap

@[expose] public def ancValidU32 (anc : PairAncPivot) (bs : List (BitVec 8)) : Prop :=
  match anc with
  | none => True
  | some (ap, _, abs) =>
    ap ≠ 0#64 ∧ abs.length = 8 ∧ ∀ x ∈ decodeU32PairSlice bs, u32PairLe (decodeU32PairAt abs 0) x

@[expose] public def ancBufCells (anc : PairAncPivot) : BufMem :=
  match anc with
  | none => []
  | some (ap, dq, abs) => [BufCell.init ap dq abs]

/-- Ancestor check (`blk 82..84, 92` → `blk 85` equal-elements partition or `blk 93` normal partition) in `BufReaches`. -/
public theorem ancCheckBuf_ok
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {vBase isLess p1 : BitVec 64} {len limit pivIdx : Nat}
    {anc : PairAncPivot} {scr0 bs0 : List (BitVec 8)}
    {Stop : StepOutcome → BufMem → Prop}
    (hlim1 : 1 ≤ limit) (hlim32 : limit < 2 ^ 32) (h8len : 8 * len < 2 ^ 64) (hpiv : pivIdx < len)
    (_hscrLen : scr0.length = 496) (hbsLen : bs0.length = 8 * len) (hanc : ancValidU32 anc bs0)
    (h85 : (∀ x ∈ decodeU32PairSlice bs0, u32PairLe (decodeU32PairAt bs0 pivIdx) x) →
      BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) symAddr ab tls Stop 85
        [.int .w64 (vBase + BitVec.ofNat 64 (8 * pivIdx)), .int .w64 p1,
         .int .w64 (BitVec.ofNat 64 len), .int .w64 vBase, .int .w64 isLess,
         .int .w64 (BitVec.ofNat 64 (limit - 1)), .int .w64 56#64, .int .w64 (ab 0 + BitVec.ofNat 64 232),
         .int .w64 (vBase + BitVec.ofNat 64 (8 * pivIdx))] []
        ([BufCell.init (ab 0) .full scr0, BufCell.init vBase .full bs0] ++ ancBufCells anc))
    (h93 :
      BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) symAddr ab tls Stop 93
        [.int .w64 (BitVec.ofNat 64 len), .int .w64 vBase, .int .w64 isLess,
         .int .w64 (BitVec.ofNat 64 (limit - 1)), .int .w64 (ancPtrU32 anc),
         .int .w64 56#64, .int .w64 (ab 0 + BitVec.ofNat 64 232),
         .int .w64 (BitVec.ofNat 64 (8 * pivIdx))] []
        ([BufCell.init (ab 0) .full scr0, BufCell.init vBase .full bs0] ++ ancBufCells anc)) :
    BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) symAddr ab tls Stop 82
      [.int .w64 (vBase + BitVec.ofNat 64 (8 * pivIdx)), .int .w64 p1,
       .int .w64 (BitVec.ofNat 64 len), .int .w64 vBase, .int .w64 isLess,
       .int .w64 (BitVec.ofNat 64 limit), .int .w64 (ancPtrU32 anc),
       .int .w64 56#64, .int .w64 (ab 0 + BitVec.ofNat 64 232)] []
      ([BufCell.init (ab 0) .full scr0, BufCell.init vBase .full bs0] ++ ancBufCells anc) := by
  buf_enter; buf_pure
  rw [bv_trunc32_sub1_zext64 hlim1 hlim32, bv_add_sub_cancel]
  cases anc with
  | none =>
    simp only [ancPtrU32, beq_self_eq_true, ↓reduceIte]
    exact h93
  | some p =>
    rcases p with ⟨ap, dq, abs⟩
    rcases hanc with ⟨hapNe, habsLen, hancLe⟩
    simp only [ancPtrU32, ancBufCells, beq_eq_false_iff_ne.mpr hapNe, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append] at h85 h93 ⊢
    have hpivMem : decodeU32PairAt bs0 pivIdx ∈ decodeU32PairSlice bs0 := by
      have hlenD : (decodeU32PairSlice bs0).length = len := by simp [decodeU32PairSlice_length_div, hbsLen]
      rw [← decodeU32PairSlice_getElem_at bs0 pivIdx (by omega)]
      exact List.getElem_mem (by omega)
    have hlePiv : u32PairLe (decodeU32PairAt abs 0) (decodeU32PairAt bs0 pivIdx) := hancLe _ hpivMem
    -- B83: load anc.lo (cell 2) and piv.lo (cell 1)
    buf_enter; try buf_pure
    refine buf_step_load_at 2 (by simp : ap = ap + BitVec.ofNat 64 0) rfl
      (BufCell.read_init_w32 _ _ _ _ (by omega) (by rw [habsLen]; omega)) ?_
    try buf_pure
    refine buf_step_load_at 1 rfl rfl (BufCell.read_init_w32 _ _ _ _ (by omega) (by rw [hbsLen]; omega)) ?_
    try buf_pure
    by_cases h0eq : Arm64.word32OfBytesLE abs 0 = Arm64.word32OfBytesLE bs0 (8 * pivIdx)
    · have hne0 : (Arm64.word32OfBytesLE abs 0 != Arm64.word32OfBytesLE bs0 (8 * pivIdx)) = false := by
        simp [h0eq]
      simp only [hne0, Bool.false_eq_true, ↓reduceIte]
      -- B84: load anc.hi (cell 2 + 4) and piv.hi (cell 1 + 4)
      buf_enter; buf_pure
      refine buf_step_load_at 2 (by rfl : ap + 4#64 = ap + BitVec.ofNat 64 4) rfl
        (BufCell.read_init_w32 _ _ _ _ (by omega) (by rw [habsLen]; omega)) ?_
      buf_pure
      refine buf_step_load_at 1 (by rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv_add_ofNat] : vBase + BitVec.ofNat 64 (8 * pivIdx) + 4#64 = vBase + BitVec.ofNat 64 (8 * pivIdx + 4)) rfl
        (BufCell.read_init_w32 _ _ _ _ (by omega) (by rw [hbsLen]; omega)) ?_
      buf_pure
      rw [BitVec.ult_eq_decide]
      by_cases h1lt : (Arm64.word32OfBytesLE abs 4).toNat < (Arm64.word32OfBytesLE bs0 (8 * pivIdx + 4)).toNat
      · simp only [h1lt, decide_true, ↓reduceIte]
        exact h93
      · simp only [h1lt, decide_false, Bool.false_eq_true, ↓reduceIte]
        have h1eq : Arm64.word32OfBytesLE abs 4 = Arm64.word32OfBytesLE bs0 (8 * pivIdx + 4) := by
          simp only [u32PairLe, decodeU32PairAt, Nat.mul_zero, Nat.zero_add] at hlePiv
          rcases hlePiv with hlt0 | ⟨_, hle1⟩
          · rw [h0eq] at hlt0; omega
          · apply BitVec.eq_of_toNat_eq; omega
        have hpivEqAnc : decodeU32PairAt bs0 pivIdx = decodeU32PairAt abs 0 := by
          simp only [decodeU32PairAt, Nat.mul_zero, Nat.zero_add, h0eq, h1eq]
        exact h85 (by rw [hpivEqAnc]; exact hancLe)
    · have hne0 : (Arm64.word32OfBytesLE abs 0 != Arm64.word32OfBytesLE bs0 (8 * pivIdx)) = true := by
        simp [h0eq]
      simp only [hne0, ↓reduceIte]
      -- B92: branch on uge (lo_anc >= lo_piv) — impossible since anc <= piv and lo_anc != lo_piv
      buf_enter; try buf_pure
      rw [BitVec.ule_eq_decide]
      have h0lt : (Arm64.word32OfBytesLE abs 0).toNat < (Arm64.word32OfBytesLE bs0 (8 * pivIdx)).toNat := by
        simp only [u32PairLe, decodeU32PairAt, Nat.mul_zero] at hlePiv
        rcases hlePiv with hlt0 | ⟨heq0, _⟩
        · exact hlt0
        · exact absurd heq0 h0eq
      simp only [show ¬ ((Arm64.word32OfBytesLE bs0 (8 * pivIdx)).toNat ≤ (Arm64.word32OfBytesLE abs 0).toNat) by omega,
        decide_false, Bool.false_eq_true, ↓reduceIte]
      exact h93


end VerifiedLibraries.RustStd.Sort.QuicksortU32U32
