/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Sort.DriftsortDefs
public import VerifiedLibraries.RustStd.Proofs.Sort.DriftsortScalarAtoms
import ProofLib.Arm64.V5
import VerifiedLibraries.RustStd.Proofs.Sort.DriftsortV5Helpers
import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortV5Helpers
import VerifiedLibraries.RustStd.Generated.Sort.Sort8StableU32Decomp

/-!
# ProofLib V5 Machine-Code Proof for Rust 1.98.1 `sort8_stable<u32 / char>`

Tier-1 (`BufReaches` with `Mem2RegPlan.empty`) proof of
`core::slice::sort::shared::smallsort::sort8_stable<u32 / char>` (`151` insns, `0` allocas,
`1` dead reloc to `panic_on_ord_violation` pruned by `v4_dead_offsets = [0x250]`):
1. Branchless 4-element stable sorting network (`sort4NetIdx`) on `src[0..4]` into `scratch[0..4]`.
2. Branchless 4-element stable sorting network (`sort4NetIdx`) on `src[4..8]` into `scratch[4..8]`.
3. Four forward + four backward bidirectional branchless merge steps (`fwdMerge` / `bwdMerge`)
   from `scratch[0..8]` into `dst[0..8]`.
4. Pointer-equality guards discharged unconditionally by `bidirectional_merge_even`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.Sort

open AtomSep AtomSep.ABI AtomSep.ABI.V2 AtomSep.ObjLink AsmCore.Process
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.RustStd.Pure VerifiedLibraries.RustStd.Pure.Driftsort
open VerifiedLibraries.RustStd.Generated.Sort.Sort8StableU32Decomp

/-! ## 1. Pure & Bitvector Helpers -/

private theorem sort8StableU32_cc_eq : sort8StableU32_cc = aapcs64CallConv 3 0 0 0 false := by
  decide

private theorem sort8StableU32_stack_eq :
    sort8StableU32_hints.frameSize + sort8StableU32_hints.maxCalleeStack = 0 := rfl

private theorem exists_u32ListBytes_of_length : ∀ (n : Nat) (bs : List (BitVec 8)),
    bs.length = 4 * n → ∃ ws : List (BitVec 32), ws.length = n ∧ u32ListBytes ws = bs
  | 0, bs, hlen => ⟨[], rfl, by cases bs <;> simp_all [u32ListBytes]⟩
  | n + 1, bs, hlen => by
    have ⟨ws, hwsLen, hwsEq⟩ :=
      exists_u32ListBytes_of_length n (bs.drop 4) (by rw [List.length_drop]; omega)
    refine ⟨AsmCore.word32OfBytesLE bs 0 :: ws, by simp [hwsLen], ?_⟩
    rw [u32ListBytes_cons, hwsEq]
    have h4 := AtomSep.Pure.leBytes32_word32OfBytesLE (xs := bs) (off := 0) (by omega)
    simp only [List.drop_zero] at h4
    change AsmCore.leBytes32 (AsmCore.word32OfBytesLE bs 0) ++ bs.drop 4 = bs
    rw [h4, List.take_append_drop]

private theorem bv32_ult_iff (x y : BitVec 32) : x.ult y = decide (x.toNat < y.toNat) := by
  simp [BitVec.ult]

private theorem bv32_ule_eq_not_ult (a b : BitVec 32) : a.ule b = !b.ult a := by
  simp only [BitVec.ule, BitVec.ult]
  by_cases h : a.toNat ≤ b.toNat <;> simp [h, show (b.toNat < a.toNat) ↔ ¬ (a.toNat ≤ b.toNat) by omega]

private theorem bv32_max_hi_eq (a b : BitVec 32) :
    (if b.ult a then a else b) = (if a.toNat < b.toNat then b else a) := by
  rw [bv32_ult_iff]
  by_cases hlt : a.toNat < b.toNat
  · have hnot : ¬ (b.toNat < a.toNat) := by omega
    simp [hlt, hnot]
  · by_cases hgt : b.toNat < a.toNat
    · simp [hlt, hgt]
    · have heq : a = b := BitVec.eq_of_toNat_eq (by omega)
      simp [heq]

private theorem bv64_add_stride4_add (base : BitVec 64) (i j : Nat) :
    base + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 (4 * j) =
      base + BitVec.ofNat 64 (4 * (i + j)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 1; congr 1; omega

private theorem bv64_add_csetm_stride4 (base : BitVec 64) (k : Nat) (c : Bool) (hk : 1 ≤ k) :
    base + BitVec.ofNat 64 (4 * k) + ((if c then 0xffffffffffffffff#64 else 0#64) <<< 2) =
      base + BitVec.ofNat 64 (4 * (k - if c then 1 else 0)) := by
  cases c
  · simp
  · simp only [↓reduceIte]
    have h1 : (0xffffffffffffffff#64 <<< 2) = -4#64 := by decide
    have hsub : BitVec.ofNat 64 (4 * k) + -4#64 = BitVec.ofNat 64 (4 * (k - 1)) := by
      have hkEq : 4 * k = 4 * (k - 1) + 4 := by omega
      rw [hkEq, BitVec.ofNat_add]
      have h0 : (4#64 : BitVec 64) + -4#64 = 0#64 := by decide
      rw [BitVec.add_assoc, h0, BitVec.add_zero]
    rw [h1, BitVec.add_assoc, hsub]

private theorem bv64_add_csetm_stride4_plus4 (base : BitVec 64) (k : Nat) (c : Bool) (hk : 1 ≤ k) :
    base + BitVec.ofNat 64 (4 * (k - 1)) + ((if c then 0xffffffffffffffff#64 else 0#64) <<< 2) + 4#64 =
      base + BitVec.ofNat 64 (4 * (k - if c then 1 else 0)) := by
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_zero]
    have h0 : (0#64 <<< 2) = 0#64 := by decide
    rw [h0, BitVec.add_zero, BitVec.add_assoc]
    congr 1
    have hkEq : 4 * k = 4 * (k - 1) + 4 := by omega
    rw [hkEq, BitVec.ofNat_add]
  · simp only [↓reduceIte]
    have h1 : (0xffffffffffffffff#64 <<< 2) = -4#64 := by decide
    rw [h1, BitVec.add_assoc, BitVec.add_assoc]
    have h0 : (-4#64 : BitVec 64) + 4#64 = 0#64 := by decide
    rw [h0, BitVec.add_zero]

private theorem bv64_ite_addr4 (c : Bool) (base : BitVec 64) (i j : Nat) :
    (if c = true then base + BitVec.ofNat 64 (4 * i) else base + BitVec.ofNat 64 (4 * j)) =
      base + BitVec.ofNat 64 (4 * (if c then i else j)) := by
  cases c <;> rfl

private theorem bv64_ite_ofNat32 (c : Bool) (i j : Nat) :
    (if c = true then BitVec.ofNat 64 i else BitVec.ofNat 64 j) =
      BitVec.ofNat 64 (if c then i else j) := by
  cases c <;> rfl

private theorem bv32_zext_ule_01 (a b : BitVec 32) :
    BitVec.zeroExtend 64 (if a.ule b = true then 0#32 else 1#32) =
      BitVec.ofNat 64 (if b.ult a then 1 else 0) := by
  rw [bv32_ule_eq_not_ult]; cases b.ult a <;> decide

private theorem bv32_zext_ult_01 (a b : BitVec 32) :
    BitVec.zeroExtend 64 (if b.ult a = true then 0#32 else 1#32) =
      BitVec.ofNat 64 (if !b.ult a then 1 else 0) := by
  cases b.ult a <;> decide

private theorem bv32_ule_23 (a b : BitVec 32) :
    (if a.ule b = true then 2#64 else 3#64) =
      BitVec.ofNat 64 (if b.ult a then 3 else 2) := by
  rw [bv32_ule_eq_not_ult]; cases b.ult a <;> decide

private theorem bv32_ult_23 (a b : BitVec 32) :
    (if b.ult a = true then 2#64 else 3#64) =
      BitVec.ofNat 64 (if !b.ult a then 3 else 2) := by
  cases b.ult a <;> decide

private theorem bv32_add_cset_ule (base : BitVec 64) (i : Nat) (a b : BitVec 32) :
    base + BitVec.ofNat 64 (4 * i) +
      (BitVec.zeroExtend 64 (if a.ule b = true then 0#32 else 1#32) <<< 2) =
      base + BitVec.ofNat 64 (4 * (i + if b.ult a then 1 else 0)) := by
  rw [bv32_zext_ule_01, bv64_ofNat_shl2 (by split <;> omega), bv64_add_stride4_add]

private theorem bv32_add_cset_ult (base : BitVec 64) (i : Nat) (a b : BitVec 32) :
    base + BitVec.ofNat 64 (4 * i) +
      (BitVec.zeroExtend 64 (if b.ult a = true then 0#32 else 1#32) <<< 2) =
      base + BitVec.ofNat 64 (4 * (i + if !b.ult a then 1 else 0)) := by
  rw [bv32_zext_ult_01, bv64_ofNat_shl2 (by split <;> omega), bv64_add_stride4_add]

private theorem bv32_add_cset_not_ule (base : BitVec 64) (i : Nat) (a b : BitVec 32) :
    base + BitVec.ofNat 64 (4 * i) +
      (BitVec.zeroExtend 64 (if (!a.ule b) = true then 0#32 else 1#32) <<< 2) =
      base + BitVec.ofNat 64 (4 * (i + if !b.ult a then 1 else 0)) := by
  rw [bv32_ule_eq_not_ult, Bool.not_not]
  exact bv32_add_cset_ult base i a b

private theorem bv32_csetm_ule (base : BitVec 64) (k : Nat) (a b : BitVec 32) (hk : 1 ≤ k) :
    base + BitVec.ofNat 64 (4 * k) +
      ((if b.ult a = true then 0#64 else 0xffffffffffffffff#64) <<< 2) =
      base + BitVec.ofNat 64 (4 * (k - if !b.ult a then 1 else 0)) := by
  have h := bv64_add_csetm_stride4 base k (!b.ult a) hk
  cases hc : b.ult a <;> simp only [hc, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> exact h

private theorem bv32_csetm_ult (base : BitVec 64) (k : Nat) (a b : BitVec 32) (hk : 1 ≤ k) :
    base + BitVec.ofNat 64 (4 * k) +
      ((if a.ule b = true then 0#64 else 0xffffffffffffffff#64) <<< 2) =
      base + BitVec.ofNat 64 (4 * (k - if b.ult a then 1 else 0)) := by
  rw [bv32_ule_eq_not_ult]
  have h := bv64_add_csetm_stride4 base k (b.ult a) hk
  cases hc : b.ult a <;> simp only [hc, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> exact h

private theorem bv32_csetm_ult_plus4 (base : BitVec 64) (k : Nat) (a b : BitVec 32) (hk : 1 ≤ k) :
    base + BitVec.ofNat 64 (4 * (k - 1)) +
      ((if a.ule b = true then 0#64 else 0xffffffffffffffff#64) <<< 2) + 4#64 =
      base + BitVec.ofNat 64 (4 * (k - if b.ult a then 1 else 0)) := by
  rw [bv32_ule_eq_not_ult]
  have h := bv64_add_csetm_stride4_plus4 base k (b.ult a) hk
  cases hc : b.ult a <;> simp only [hc, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> exact h

private theorem bv32_csetm_ule_plus4 (base : BitVec 64) (k : Nat) (a b : BitVec 32) (hk : 1 ≤ k) :
    base + BitVec.ofNat 64 (4 * (k - 1)) +
      ((if b.ult a = true then 0#64 else 0xffffffffffffffff#64) <<< 2) + 4#64 =
      base + BitVec.ofNat 64 (4 * (k - if !b.ult a then 1 else 0)) := by
  have h := bv64_add_csetm_stride4_plus4 base k (!b.ult a) hk
  cases hc : b.ult a <;> simp only [hc, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> exact h

private theorem ite_lt4_u32 {c : Bool} {i j : Nat} (hi : i < 4) (hj : j < 4) :
    (if c then i else j) < 4 := by
  cases c <;> assumption

private def get4ValU32 {α : Type} (a0 a1 a2 a3 : α) (i : Nat) : α :=
  match i with | 0 => a0 | 1 => a1 | 2 => a2 | _ => a3

private theorem get4At_eq_u32 (xs : List (BitVec 32)) (off : Nat) (hoff : off + 4 ≤ xs.length)
    (i : Nat) (hi : i < 4) :
    xs[off + i]'(by omega) =
      get4ValU32 (xs[off]'(by omega)) (xs[off + 1]'(by omega))
        (xs[off + 2]'(by omega)) (xs[off + 3]'(by omega)) i := by
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | n + 4 => omega

private theorem sort4_net_list_eq_u32 (xs : List (BitVec 32)) (off : Nat) (hoff : off + 4 ≤ xs.length)
    (b01 : Bool) (hb01 : b01 = (xs[off + 1]'(by omega)).ult (xs[off]'(by omega)))
    (b23 : Bool) (hb23 : b23 = (xs[off + 3]'(by omega)).ult (xs[off + 2]'(by omega)))
    (i_hi01 i_lo01 i_hi23 i_lo23 : Nat)
    (h_hi01 : i_hi01 = if !b01 then 1 else 0) (h_lo01 : i_lo01 = if b01 then 1 else 0)
    (h_hi23 : i_hi23 = if !b23 then 3 else 2) (h_lo23 : i_lo23 = if b23 then 3 else 2)
    (h_lo01_lt : i_lo01 < 4) (h_hi01_lt : i_hi01 < 4)
    (h_lo23_lt : i_lo23 < 4) (h_hi23_lt : i_hi23 < 4)
    (p0 p1 p2 p3 : BitVec 32)
    (hp0 : p0 = xs[off + i_lo01]'(by omega)) (hp1 : p1 = xs[off + i_hi01]'(by omega))
    (hp2 : p2 = xs[off + i_lo23]'(by omega)) (hp3 : p3 = xs[off + i_hi23]'(by omega))
    (b_hi b_lo : Bool) (hb_hi : b_hi = p3.ult p1) (hb_lo : b_lo = p2.ult p0)
    (i_x4 i_m1 i_x8 i_m2 i_s3 : Nat)
    (h_x4 : i_x4 = if b_hi then i_lo23 else i_hi01)
    (h_m1 : i_m1 = if b_lo then i_lo01 else i_x4)
    (h_x8 : i_x8 = if b_lo then i_hi01 else i_lo23)
    (h_m2 : i_m2 = if b_hi then i_hi23 else i_x8)
    (h_s3 : i_s3 = if b_hi then i_hi01 else i_hi23)
    (h_m1_lt : i_m1 < 4) (h_m2_lt : i_m2 < 4) (h_s3_lt : i_s3 < 4)
    (m1 m2 : BitVec 32) (hm1 : m1 = xs[off + i_m1]'(by omega)) (hm2 : m2 = xs[off + i_m2]'(by omega))
    (b_mid : Bool) (hb_mid : b_mid = m2.ult m1)
    (i_s1 i_s2 : Nat)
    (h_s1 : i_s1 = if b_mid then i_m2 else i_m1)
    (h_s2 : i_s2 = if b_mid then i_m1 else i_m2)
    (h_s1_lt : i_s1 < 4) (h_s2_lt : i_s2 < 4) :
    [if b_lo then p2 else p0,
     xs[off + i_s1]'(by omega),
     xs[off + i_s2]'(by omega),
     xs[off + i_s3]'(by omega)] =
      sort4NetIdx BitVec.toNat (xs[off]'(by omega)) (xs[off + 1]'(by omega))
        (xs[off + 2]'(by omega)) (xs[off + 3]'(by omega)) := by
  have hs1 : xs[off + i_s1]'(by omega) = if b_mid then m2 else m1 := by
    subst h_s1 hm1 hm2; cases b_mid <;> rfl
  have hs2 : xs[off + i_s2]'(by omega) = if b_mid then m1 else m2 := by
    subst h_s2 hm1 hm2; cases b_mid <;> rfl
  have hs3 : xs[off + i_s3]'(by omega) = if b_hi then p1 else p3 := by
    subst h_s3 hp1 hp3; cases b_hi <;> rfl
  rw [hs1, hs2, hs3]
  have hp0' : p0 = get4ValU32 (xs[off]'(by omega)) (xs[off + 1]'(by omega)) (xs[off + 2]'(by omega)) (xs[off + 3]'(by omega)) i_lo01 := by
    rw [hp0]; exact get4At_eq_u32 xs off hoff i_lo01 h_lo01_lt
  have hp1' : p1 = get4ValU32 (xs[off]'(by omega)) (xs[off + 1]'(by omega)) (xs[off + 2]'(by omega)) (xs[off + 3]'(by omega)) i_hi01 := by
    rw [hp1]; exact get4At_eq_u32 xs off hoff i_hi01 h_hi01_lt
  have hp2' : p2 = get4ValU32 (xs[off]'(by omega)) (xs[off + 1]'(by omega)) (xs[off + 2]'(by omega)) (xs[off + 3]'(by omega)) i_lo23 := by
    rw [hp2]; exact get4At_eq_u32 xs off hoff i_lo23 h_lo23_lt
  have hp3' : p3 = get4ValU32 (xs[off]'(by omega)) (xs[off + 1]'(by omega)) (xs[off + 2]'(by omega)) (xs[off + 3]'(by omega)) i_hi23 := by
    rw [hp3]; exact get4At_eq_u32 xs off hoff i_hi23 h_hi23_lt
  have hm1' : m1 = get4ValU32 (xs[off]'(by omega)) (xs[off + 1]'(by omega)) (xs[off + 2]'(by omega)) (xs[off + 3]'(by omega)) i_m1 := by
    rw [hm1]; exact get4At_eq_u32 xs off hoff i_m1 h_m1_lt
  have hm2' : m2 = get4ValU32 (xs[off]'(by omega)) (xs[off + 1]'(by omega)) (xs[off + 2]'(by omega)) (xs[off + 3]'(by omega)) i_m2 := by
    rw [hm2]; exact get4At_eq_u32 xs off hoff i_m2 h_m2_lt
  rw [hb_mid, hm1', hm2', h_m1, h_m2, h_x4, h_x8, hb_hi, hb_lo, hp0', hp1', hp2', hp3',
      h_hi01, h_lo01, h_hi23, h_lo23, hb01, hb23]
  dsimp only [sort4NetIdx, get4ValU32]
  simp only [bv32_ult_iff]
  rfl

private theorem fwdMerge_step_bv32 (L R : List (BitVec 32))
    (hL : L.length = 4) (hR : R.length = 4) (k : Nat) (hk : k < 4) :
    let f := fwdMerge BitVec.toNat L R k
    ∃ (hfl : f.1 < 4) (hfr : f.2.1 < 4),
      let c := R[f.2.1]'(by omega) |>.ult (L[f.1]'(by omega))
      fwdMerge BitVec.toNat L R (k + 1) =
        (f.1 + (if !c then 1 else 0),
         f.2.1 + (if c then 1 else 0),
         f.2.2 ++ [if c then R[f.2.1]'(by omega) else L[f.1]'(by omega)]) := by
  have hspec := fwdMerge_spec (key := BitVec.toNat) L R k (by omega) (by omega)
  dsimp only at hspec ⊢
  have hfl : (fwdMerge BitVec.toNat L R k).1 < 4 := by omega
  have hfr : (fwdMerge BitVec.toNat L R k).2.1 < 4 := by omega
  refine ⟨hfl, hfr, ?_⟩
  dsimp only [fwdMerge]
  rw [List.getElem?_eq_getElem (by omega : (fwdMerge BitVec.toNat L R k).1 < L.length),
      List.getElem?_eq_getElem (by omega : (fwdMerge BitVec.toNat L R k).2.1 < R.length)]
  simp only [bv32_ult_iff]
  by_cases hlt : (R[(fwdMerge BitVec.toNat L R k).2.1]'(by omega)).toNat <
      (L[(fwdMerge BitVec.toNat L R k).1]'(by omega)).toNat <;> simp [hlt]

private theorem bwdMerge_step_bv32 (L R : List (BitVec 32))
    (hL : L.length = 4) (hR : R.length = 4)
    (hLs : SortedByKey BitVec.toNat L) (hRs : SortedByKey BitVec.toNat R)
    (k : Nat) (hk : k < 4) :
    let b := bwdMerge BitVec.toNat L R k
    ∃ (hbl1 : 1 ≤ b.1) (hbl4 : b.1 ≤ 4) (hbr1 : 1 ≤ b.2.1) (hbr4 : b.2.1 ≤ 4),
      let lv := L[b.1 - 1]'(by omega)
      let rv := R[b.2.1 - 1]'(by omega)
      let c := rv.ult lv
      bwdMerge BitVec.toNat L R (k + 1) =
        (b.1 - (if c then 1 else 0),
         b.2.1 - (if !c then 1 else 0),
         (if lv.ult rv then rv else lv) :: b.2.2) := by
  have hspec := bwdMerge_spec (key := BitVec.toNat) hLs hRs k (by omega) (by omega)
  dsimp only at hspec ⊢
  have hsplit := List.take_append_drop (L.length + R.length - k) (taggedMerge BitVec.toNat L R)
  have hbl4 : (bwdMerge BitVec.toNat L R k).1 ≤ 4 := by
    rw [hspec.1]
    have h1 := congrArg (List.countP isInl) hsplit
    rw [List.countP_append, taggedMerge_count_inl] at h1
    omega
  have hbr4 : (bwdMerge BitVec.toNat L R k).2.1 ≤ 4 := by
    rw [hspec.2.1]
    have h1 := congrArg (List.countP isInr) hsplit
    rw [List.countP_append, taggedMerge_count_inr] at h1
    omega
  have hsum : (bwdMerge BitVec.toNat L R k).1 + (bwdMerge BitVec.toNat L R k).2.1 = 8 - k := by
    have := hspec.2.2.2.1; omega
  have hbl1 : 1 ≤ (bwdMerge BitVec.toNat L R k).1 := by omega
  have hbr1 : 1 ≤ (bwdMerge BitVec.toNat L R k).2.1 := by omega
  refine ⟨hbl1, hbl4, hbr1, hbr4, ?_⟩
  dsimp only [bwdMerge]
  rw [List.getElem?_eq_getElem (by omega : (bwdMerge BitVec.toNat L R k).1 - 1 < L.length),
      List.getElem?_eq_getElem (by omega : (bwdMerge BitVec.toNat L R k).2.1 - 1 < R.length)]
  simp only [bv32_ult_iff]
  generalize L[(bwdMerge BitVec.toNat L R k).1 - 1]'(by omega) = lv
  generalize R[(bwdMerge BitVec.toNat L R k).2.1 - 1]'(by omega) = rv
  by_cases hlt : rv.toNat < lv.toNat
  · have hnot : ¬ (lv.toNat < rv.toNat) := by omega
    simp [hlt, hnot]
  · by_cases hgt : lv.toNat < rv.toNat
    · simp [hlt, hgt]
    · have heq : lv = rv := BitVec.eq_of_toNat_eq (by omega)
      simp [heq]

private theorem bufReaches_bind_u32
    {pfn : PromotedFn} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop₁ Stop₂ : StepOutcome → BufMem → Prop}
    {b : BlockId} {vs : List Val} {rs : RegEnv} {m : BufMem}
    (h1 : BufReaches pfn symAddr ab tls Stop₁ b vs rs m)
    (hRet : ∀ vals nrs m₁, Stop₁ (.ret vals nrs) m₁ → Stop₂ (.ret vals nrs) m₁)
    (hJump : ∀ nb nvs nrs m₁, Stop₁ (.jump nb nvs nrs) m₁ →
      BufReaches pfn symAddr ab tls Stop₂ nb nvs nrs m₁) :
    BufReaches pfn symAddr ab tls Stop₂ b vs rs m := by
  induction h1 with
  | done b vs rs m h => exact hJump b vs rs m h
  | stepMid b vs rs m Mid hStep hR _ ih =>
    exact .stepMid b vs rs m Mid hStep
      (fun vals nrs m₁ hm => hRet vals nrs m₁ (hR vals nrs m₁ hm)) ih

private theorem list_set8_eq_u32 {α : Type} (l : List α) (h : l.length = 8)
    (v0 v1 v2 v3 v4 v5 v6 v7 : α) :
    (((((((l.set 0 v0).set 1 v1).set 2 v2).set 3 v3).set 4 v4).set 5 v5).set 6 v6).set 7 v7 =
      [v0, v1, v2, v3, v4, v5, v6, v7] := by
  rcases l with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp_all

private theorem list_set6_get45_u32 {α : Type} (l : List α) (h : l.length = 8)
    (v0 v1 v2 v3 v4 v5 : α) (j : Nat) (hj : j < 2) :
    ((((((l.set 0 v0).set 1 v1).set 2 v2).set 3 v3).set 4 v4).set 5 v5)[4 + j]'(by simp [h]; omega) =
      if j = 0 then v4 else v5 := by
  rcases l with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · cases j with
    | zero => rfl
    | succ j' =>
      cases j' with
      | zero => rfl
      | succ _ => omega
  · simp at h

private theorem list_set8_dst_eq_u32 {α : Type} (l : List α) (h : l.length = 8)
    (d0 d1 d2 d3 d4 d5 d6 d7 : α) :
    (((((((l.set 0 d0).set 1 d1).set 6 d6).set 7 d7).set 2 d2).set 3 d3).set 4 d4).set 5 d5 =
      [d0, d1, d2, d3, d4, d5, d6, d7] := by
  rcases l with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp_all

private theorem list_append4_left_u32 {α : Type} (L R : List α) (hL : L.length = 4)
    {i : Nat} (hi : i < 4) : (L ++ R)[i]'(by rw [List.length_append]; omega) = L[i]'(by omega) :=
  List.getElem_append_left (by omega)

private theorem list_append4_right_u32 {α : Type} (L R : List α) (hL : L.length = 4)
    {j : Nat} (hj : j < R.length) :
    (L ++ R)[4 + j]'(by rw [List.length_append]; omega) = R[j]'hj := by
  rw [List.getElem_append_right (by omega)]
  congr 1; omega

private theorem list8_split_u32 {α : Type} (xs : List α) (h : xs.length = 8) :
    xs = [xs[0]'(by omega), xs[1]'(by omega), xs[2]'(by omega), xs[3]'(by omega)] ++
         [xs[4]'(by omega), xs[5]'(by omega), xs[6]'(by omega), xs[7]'(by omega)] := by
  apply List.ext_getElem (by simp [h])
  intro i hi _
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
  | n + 8 => omega

private theorem leBytes64_bvInsertBits_32_32 (lo hi : BitVec 32) :
    Arm64.leBytes64 (bvInsertBits 32 32 (BitVec.zeroExtend 64 lo) (BitVec.zeroExtend 64 hi)) =
      Arm64.leBytes32 lo ++ Arm64.leBytes32 hi := by
  let v := bvInsertBits 32 32 (BitVec.zeroExtend 64 lo) (BitVec.zeroExtend 64 hi)
  have hbit : ∀ k (hk : k < 64), v.getLsbD k = if k < 32 then lo.getLsbD k else hi.getLsbD (k - 32) := by
    intro k hk
    dsimp only [v]
    rw [bvInsertBits_getLsbD 32 32 _ _ hk]
    by_cases h32 : k < 32
    · have hnot : ¬ (32 ≤ k) := by omega
      simp [h32, hnot, BitVec.zeroExtend, hk]
    · have hge : 32 ≤ k ∧ k < 32 + 32 := by omega
      simp [h32, hge, BitVec.zeroExtend, show k - 32 < 32 by omega, show k - 32 < 64 by omega]
  simp only [Arm64.leBytes64, Arm64.leBytes32, AsmCore.leBytes64, AsmCore.leBytes32,
    List.cons_append, List.nil_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and]
    rw [hbit _ (by omega)]
    simp [show ¬ (32 + k < 32) by omega,
          show ¬ (40 + k < 32) by omega, show ¬ (48 + k < 32) by omega,
          show ¬ (56 + k < 32) by omega, show 8 + k < 32 by omega,
          show 16 + k < 32 by omega, show 24 + k < 32 by omega,
          show k < 32 by omega, show 40 + k - 32 = 8 + k by omega,
          show 48 + k - 32 = 16 + k by omega, show 56 + k - 32 = 24 + k by omega]

private theorem updateBytes_append_four (bs b1 b2 : List (BitVec 8)) (off : Nat)
    (hb1 : b1.length = 4) (hfit : off + 4 + b2.length ≤ bs.length) :
    updateBytes bs off (b1 ++ b2) = updateBytes (updateBytes bs off b1) (off + 4) b2 := by
  unfold updateBytes
  have htake : (bs.take off ++ b1 ++ bs.drop (off + b1.length)).take (off + 4) = bs.take off ++ b1 := by
    have hl : (bs.take off ++ b1).length = off + 4 := by
      simp [List.length_take, hb1]; omega
    exact List.take_left' hl
  have hdrop : (bs.take off ++ b1 ++ bs.drop (off + b1.length)).drop (off + 4 + b2.length) =
      bs.drop (off + (b1 ++ b2).length) := by
    rw [List.length_append, hb1, List.drop_append]
    have hl : (bs.take off ++ b1).length = off + 4 := by
      simp [List.length_take, hb1]; omega
    rw [hl, List.drop_eq_nil_of_le (by omega), List.nil_append, List.drop_drop]
    congr 1; omega
  rw [htake, hdrop]
  simp only [List.append_assoc]

private theorem bufCell_write_u32List_pair_addr (base addr : BitVec 64) (xs : List (BitVec 32))
    {i : Nat} (lo hi : BitVec 32)
    (hAddr : addr = base + BitVec.ofNat 64 (4 * i))
    (hi1 : i + 1 < xs.length) (hBound : 4 * xs.length ≤ 2 ^ 64) :
    (BufCell.init base .full (u32ListBytes xs)).write addr .w64
      (.int .w64 (bvInsertBits 32 32 (BitVec.zeroExtend 64 lo) (BitVec.zeroExtend 64 hi))) =
      some [BufCell.init base .full (u32ListBytes ((xs.set i lo).set (i + 1) hi))] := by
  subst hAddr
  unfold BufCell.write
  have hlen : (u32ListBytes xs).length = 4 * xs.length := u32ListBytes_length xs
  have hoff : ((base + BitVec.ofNat 64 (4 * i)) - base).toNat = 4 * i :=
    bv64_sub_base_stride_mul base (by omega)
  simp only [hoff, MemW.bytes, hlen]
  have hcond : 4 * xs.length ≤ 2 ^ 64 ∧ 4 * i + 8 ≤ 4 * xs.length := ⟨hBound, by omega⟩
  simp only [hcond, and_self, ↓reduceIte, val_encodeLE_w64, leBytes64_bvInsertBits_32_32]
  rw [updateBytes_append_four (u32ListBytes xs) (Arm64.leBytes32 lo) (Arm64.leBytes32 hi) (4 * i)
      rfl (by rw [hlen]; change 4 * i + 4 + 4 ≤ 4 * xs.length; omega)]
  rw [updateBytes_u32ListBytes xs (by omega) lo,
      show 4 * i + 4 = 4 * (i + 1) by omega,
      updateBytes_u32ListBytes (xs.set i lo) (by simp; omega) hi]

/-! ## 2. Per-Block Pure `BufReaches` Execution Proofs -/

/-- Block 0: sorts `src[0..4]` into `scratch[0..4]` and computes the index network for `src[4..8]`,
    branching into Block 1. -/
private theorem sort8StableU32_blk0_reaches
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (src dst scratch : BitVec 64) (dq : Dfrac)
    (xs ds0 sc0 : List (BitVec 32))
    (hxs : xs.length = 8) (hsc0 : sc0.length = 8) :
    ∃ (s0 s1 s2 s3 r0 : BitVec 32) (j_m1 j_m2 j_s3 : Nat)
      (hj_m1 : j_m1 < 4) (hj_m2 : j_m2 < 4) (hj_s3 : j_s3 < 4),
      [s0, s1, s2, s3] =
        sort4NetIdx BitVec.toNat (xs[0]'(by omega)) (xs[1]'(by omega))
          (xs[2]'(by omega)) (xs[3]'(by omega)) ∧
      (let n1 := xs[4 + j_m1]'(by omega)
       let n2 := xs[4 + j_m2]'(by omega)
       let c_mid := n2.ult n1
       [r0, if c_mid then n2 else n1, if c_mid then n1 else n2, xs[4 + j_s3]'(by omega)] =
         sort4NetIdx BitVec.toNat (xs[4]'(by omega)) (xs[5]'(by omega))
           (xs[6]'(by omega)) (xs[7]'(by omega))) ∧
      BufReaches (promoteFn sort8StableU32_l2 Mem2RegPlan.empty) symAddr ab 0#64
        (fun out m' =>
          out = .jump 1
            [.int .w64 (src + BitVec.ofNat 64 (4 * 4)),
             .int .w64 dst,
             .int .w64 scratch,
             .int .w64 (BitVec.zeroExtend 64 s0),
             .int .w64 (BitVec.zeroExtend 64 s3),
             .int .w64 (scratch + 12#64),
             .int .w64 (BitVec.ofNat 64 j_m2),
             .int .w64 (src + BitVec.ofNat 64 (4 * (4 + j_m1))),
             .int .w64 (src + BitVec.ofNat 64 (4 * (4 + j_s3))),
             .int .w64 (BitVec.zeroExtend 64 r0),
             .int .w64 scratch] [] ∧
          m' = [.init src dq (u32ListBytes xs),
                .init dst .full (u32ListBytes ds0),
                .init scratch .full (u32ListBytes ((((sc0.set 0 s0).set 1 s1).set 2 s2).set 3 s3))])
        sort8StableU32_l2.entry
        [.int .w64 src, .int .w64 dst, .int .w64 scratch]
        (initRegs Mem2RegPlan.empty)
        [.init src dq (u32ListBytes xs),
         .init dst .full (u32ListBytes ds0),
         .init scratch .full (u32ListBytes sc0)] := by
  have hBxs : 4 * xs.length ≤ 2 ^ 64 := by omega
  have hBsc0 : 4 * sc0.length ≤ 2 ^ 64 := by omega
  let b01 := (xs[1]'(by omega)).ult (xs[0]'(by omega))
  let i_hi01 : Nat := if !b01 then 1 else 0
  let i_lo01 : Nat := if b01 then 1 else 0
  let b23 := (xs[3]'(by omega)).ult (xs[2]'(by omega))
  let i_hi23 : Nat := if !b23 then 3 else 2
  let i_lo23 : Nat := if b23 then 3 else 2
  have h_hi01_lt : i_hi01 < 4 := ite_lt4_u32 (by omega) (by omega)
  have h_lo01_lt : i_lo01 < 4 := ite_lt4_u32 (by omega) (by omega)
  have h_hi23_lt : i_hi23 < 4 := ite_lt4_u32 (by omega) (by omega)
  have h_lo23_lt : i_lo23 < 4 := ite_lt4_u32 (by omega) (by omega)
  let p0 := xs[i_lo01]'(by omega)
  let p1 := xs[i_hi01]'(by omega)
  let p2 := xs[i_lo23]'(by omega)
  let p3 := xs[i_hi23]'(by omega)
  let b_hi := p3.ult p1
  let b_lo := p2.ult p0
  let i_x4 : Nat := if b_hi then i_lo23 else i_hi01
  let i_m1 : Nat := if b_lo then i_lo01 else i_x4
  let i_x8 : Nat := if b_lo then i_hi01 else i_lo23
  let i_m2 : Nat := if b_hi then i_hi23 else i_x8
  let i_s3 : Nat := if b_hi then i_hi01 else i_hi23
  have h_x4_lt : i_x4 < 4 := ite_lt4_u32 h_lo23_lt h_hi01_lt
  have h_m1_lt : i_m1 < 4 := ite_lt4_u32 h_lo01_lt h_x4_lt
  have h_x8_lt : i_x8 < 4 := ite_lt4_u32 h_hi01_lt h_lo23_lt
  have h_m2_lt : i_m2 < 4 := ite_lt4_u32 h_hi23_lt h_x8_lt
  have h_s3_lt : i_s3 < 4 := ite_lt4_u32 h_hi01_lt h_hi23_lt
  let s0 := if b_lo then p2 else p0
  let m1 := xs[i_m1]'(by omega)
  let m2 := xs[i_m2]'(by omega)
  let b_mid := m2.ult m1
  let i_s1 : Nat := if b_mid then i_m2 else i_m1
  let i_s2 : Nat := if b_mid then i_m1 else i_m2
  have h_s1_lt : i_s1 < 4 := ite_lt4_u32 h_m2_lt h_m1_lt
  have h_s2_lt : i_s2 < 4 := ite_lt4_u32 h_m1_lt h_m2_lt
  let s1 := xs[i_s1]'(by omega)
  let s2 := xs[i_s2]'(by omega)
  let s3 := xs[i_s3]'(by omega)
  let c01 := (xs[5]'(by omega)).ult (xs[4]'(by omega))
  let j_hi01 : Nat := if !c01 then 1 else 0
  let j_lo01 : Nat := if c01 then 1 else 0
  let c23 := (xs[7]'(by omega)).ult (xs[6]'(by omega))
  let j_hi23 : Nat := if !c23 then 3 else 2
  let j_lo23 : Nat := if c23 then 3 else 2
  have hj_hi01_lt : j_hi01 < 4 := ite_lt4_u32 (by omega) (by omega)
  have hj_lo01_lt : j_lo01 < 4 := ite_lt4_u32 (by omega) (by omega)
  have hj_hi23_lt : j_hi23 < 4 := ite_lt4_u32 (by omega) (by omega)
  have hj_lo23_lt : j_lo23 < 4 := ite_lt4_u32 (by omega) (by omega)
  let q0 := xs[4 + j_lo01]'(by omega)
  let q1 := xs[4 + j_hi01]'(by omega)
  let q2 := xs[4 + j_lo23]'(by omega)
  let q3 := xs[4 + j_hi23]'(by omega)
  let c_hi := q3.ult q1
  let c_lo := q2.ult q0
  let j_x4 : Nat := if c_hi then j_lo23 else j_hi01
  let j_m1 : Nat := if c_lo then j_lo01 else j_x4
  let j_x8 : Nat := if c_lo then j_hi01 else j_lo23
  let j_m2 : Nat := if c_hi then j_hi23 else j_x8
  let j_s3 : Nat := if c_hi then j_hi01 else j_hi23
  have hj_x4_lt : j_x4 < 4 := ite_lt4_u32 hj_lo23_lt hj_hi01_lt
  have hj_m1_lt : j_m1 < 4 := ite_lt4_u32 hj_lo01_lt hj_x4_lt
  have hj_x8_lt : j_x8 < 4 := ite_lt4_u32 hj_hi01_lt hj_lo23_lt
  have hj_m2_lt : j_m2 < 4 := ite_lt4_u32 hj_hi23_lt hj_x8_lt
  have hj_s3_lt : j_s3 < 4 := ite_lt4_u32 hj_hi01_lt hj_hi23_lt
  let r0 := if c_lo then q2 else q0
  refine ⟨s0, s1, s2, s3, r0, j_m1, j_m2, j_s3, hj_m1_lt, hj_m2_lt, hj_s3_lt, ?_, ?_, ?_⟩
  · have hEq := sort4_net_list_eq_u32 xs 0 (by omega) b01 rfl b23 rfl i_hi01 i_lo01 i_hi23 i_lo23
      rfl rfl rfl rfl h_lo01_lt h_hi01_lt h_lo23_lt h_hi23_lt
      p0 p1 p2 p3 (by simp [p0]) (by simp [p1]) (by simp [p2]) (by simp [p3])
      b_hi b_lo rfl rfl i_x4 i_m1 i_x8 i_m2 i_s3
      rfl rfl rfl rfl rfl h_m1_lt h_m2_lt h_s3_lt m1 m2 (by simp [m1]) (by simp [m2])
      b_mid rfl i_s1 i_s2 rfl rfl h_s1_lt h_s2_lt
    simpa [s0, s1, s2, s3] using hEq
  · dsimp only
    let n1 := xs[4 + j_m1]'(by omega)
    let n2 := xs[4 + j_m2]'(by omega)
    let c_mid := n2.ult n1
    let j_s1 : Nat := if c_mid then j_m2 else j_m1
    let j_s2 : Nat := if c_mid then j_m1 else j_m2
    have hj_s1_lt : j_s1 < 4 := ite_lt4_u32 hj_m2_lt hj_m1_lt
    have hj_s2_lt : j_s2 < 4 := ite_lt4_u32 hj_m1_lt hj_m2_lt
    have h1 : (if c_mid then n2 else n1) = xs[4 + j_s1]'(by omega) := by
      dsimp only [j_s1, n1, n2]; split <;> rfl
    have h2 : (if c_mid then n1 else n2) = xs[4 + j_s2]'(by omega) := by
      dsimp only [j_s2, n1, n2]; split <;> rfl
    rw [h1, h2]
    exact sort4_net_list_eq_u32 xs 4 (by omega) c01 rfl c23 rfl j_hi01 j_lo01 j_hi23 j_lo23
      rfl rfl rfl rfl hj_lo01_lt hj_hi01_lt hj_lo23_lt hj_hi23_lt
      q0 q1 q2 q3 rfl rfl rfl rfl c_hi c_lo rfl rfl j_x4 j_m1 j_x8 j_m2 j_s3
      rfl rfl rfl rfl rfl hj_m1_lt hj_m2_lt hj_s3_lt n1 n2 rfl rfl c_mid rfl j_s1 j_s2
      rfl rfl hj_s1_lt hj_s2_lt
  · buf_enter
    buf_load 0
    · exact bufCell_read_u32List_addr src src dq xs (i := 0) (by simp) (by omega) hBxs
    buf_pure 2
    buf_load 0
    · exact bufCell_read_u32List_addr src _ dq xs (i := 1) (by simp) (by omega) hBxs
    buf_pure 2
    buf_load 0
    · exact bufCell_read_u32List_addr src _ dq xs (i := 2) (by simp) (by omega) hBxs
    buf_pure 2
    buf_load 0
    · exact bufCell_read_u32List_addr src _ dq xs (i := 3) rfl (by omega) hBxs
    buf_pure 31
    rw [bv32_zext_ule_01, bv32_zext_ult_01, bv32_ule_23, bv32_ult_23]
    change BufFuncMReaches _ (evalPromotedOps _ _ _ _ _ _ _) _
    rw [bv64_ofNat_shl2 (by omega : 4 * i_lo01 < 2 ^ 64),
        bv64_ofNat_shl2 (by omega : 4 * i_hi01 < 2 ^ 64),
        bv64_ofNat_shl2 (by omega : 4 * i_hi23 < 2 ^ 64)]
    buf_load 0
    · exact bufCell_read_u32List_addr src _ dq xs (i := i_lo01) rfl (by omega) hBxs
    buf_pure 3
    rw [bv64_ofNat_shl2 (by omega : 4 * i_lo23 < 2 ^ 64)]
    buf_load 0
    · exact bufCell_read_u32List_addr src _ dq xs (i := i_lo23) rfl (by omega) hBxs
    buf_load 0
    · exact bufCell_read_u32List_addr src _ dq xs (i := i_hi01) rfl (by omega) hBxs
    buf_load 0
    · exact bufCell_read_u32List_addr src _ dq xs (i := i_hi23) rfl (by omega) hBxs
    buf_pure 22
    rw [bv64_ite_ofNat32 b_hi i_lo23 i_hi01,
        bv64_ite_addr4 b_hi src i_hi01 i_hi23,
        bv64_ite_ofNat32 b_lo i_lo01 i_x4,
        bv64_ite_ofNat32 b_lo i_hi01 i_lo23,
        bv64_ite_ofNat32 b_hi i_hi23 i_x8,
        bv64_ofNat_shl2 (by omega : 4 * i_m1 < 2 ^ 64),
        bv64_ofNat_shl2 (by omega : 4 * i_m2 < 2 ^ 64)]
    buf_load 0
    · exact bufCell_read_u32List_addr src _ dq xs (i := i_m1) rfl (by omega) hBxs
    buf_load 0
    · exact bufCell_read_u32List_addr src _ dq xs (i := i_m2) rfl (by omega) hBxs
    buf_store 2
    · exact bufCell_write_u32List_addr scratch scratch sc0 s0 (i := 0) (by simp) (by omega) hBsc0
    buf_pure 8
    rw [bv64_ite_addr4 b_mid src i_m2 i_m1, bv64_ite_addr4 b_mid src i_m1 i_m2]
    buf_load 0
    · exact bufCell_read_u32List_addr src _ dq xs (i := i_s1) rfl (by omega) hBxs
    buf_pure 4
    buf_store 2
    · exact bufCell_write_u32List_addr scratch _ _ s1 (i := 1) (by simp) (by simp; omega) (by simp; omega)
    buf_load 0
    · exact bufCell_read_u32List_addr src _ dq xs (i := i_s2) rfl (by omega) hBxs
    buf_pure 4
    buf_store 2
    · exact bufCell_write_u32List_addr scratch _ _ s2 (i := 2) (by simp) (by simp; omega) (by simp; omega)
    buf_load 0
    · exact bufCell_read_u32List_addr src _ dq xs (i := i_s3) rfl (by omega) hBxs
    buf_pure 4
    buf_store 2
    · exact bufCell_write_u32List_addr scratch _ _ s3 (i := 3) (by simp) (by simp; omega) (by simp; omega)
    buf_pure 4
    buf_load 0
    · exact bufCell_read_u32List_addr src _ dq xs (i := 4) rfl (by omega) hBxs
    buf_pure 4
    buf_load 0
    · exact bufCell_read_u32List_addr src _ dq xs (i := 5) rfl (by omega) hBxs
    buf_pure 4
    buf_load 0
    · exact bufCell_read_u32List_addr src _ dq xs (i := 6) rfl (by omega) hBxs
    buf_pure 4
    buf_load 0
    · exact bufCell_read_u32List_addr src _ dq xs (i := 7) rfl (by omega) hBxs
    buf_pure 30
    rw [bv32_zext_ule_01, bv32_zext_ult_01, bv32_ule_23, bv32_ult_23]
    change BufFuncMReaches _ (evalPromotedOps _ _ _ _ _ _ _) _
    rw [bv64_ofNat_shl2 (by omega : 4 * j_lo01 < 2 ^ 64),
        bv64_ofNat_shl2 (by omega : 4 * j_hi01 < 2 ^ 64),
        bv64_ofNat_shl2 (by omega : 4 * j_hi23 < 2 ^ 64),
        show src + 16#64 = src + BitVec.ofNat 64 (4 * 4) from rfl,
        bv64_add_stride4_add src 4 j_lo01,
        bv64_add_stride4_add src 4 j_hi01,
        bv64_add_stride4_add src 4 j_hi23]
    buf_load 0
    · exact bufCell_read_u32List_addr src _ dq xs (i := 4 + j_lo01) rfl (by omega) hBxs
    buf_pure 4
    rw [bv64_ofNat_shl2 (by omega : 4 * j_lo23 < 2 ^ 64),
        bv64_add_stride4_add src 4 j_lo23]
    buf_load 0
    · exact bufCell_read_u32List_addr src _ dq xs (i := 4 + j_lo23) rfl (by omega) hBxs
    buf_load 0
    · exact bufCell_read_u32List_addr src _ dq xs (i := 4 + j_hi01) rfl (by omega) hBxs
    buf_load 0
    · exact bufCell_read_u32List_addr src _ dq xs (i := 4 + j_hi23) rfl (by omega) hBxs
    buf_pure 25
    rw [bv64_ite_ofNat32 c_hi j_lo23 j_hi01,
        bv64_ite_addr4 c_hi src (4 + j_hi01) (4 + j_hi23),
        bv64_ite_ofNat32 c_lo j_lo01 j_x4,
        bv64_ite_ofNat32 c_lo j_hi01 j_lo23,
        bv64_ite_ofNat32 c_hi j_hi23 j_x8,
        bv64_ofNat_shl2 (by omega : 4 * j_m1 < 2 ^ 64),
        bv64_add_stride4_add src 4 j_m1]
    have hjs3 : (if c_hi = true then 4 + j_hi01 else 4 + j_hi23) = 4 + j_s3 := by
      dsimp only [j_s3]; cases c_hi <;> rfl
    rw [hjs3]
    buf_br
    exact BufReaches.done _ _ _ _ ⟨rfl, rfl⟩

/-- Block 2..4: writes `dst[2..5]`, discharges both pointer-equality guards via
    `bidirectional_merge_even`, and returns. -/
private theorem sort8StableU32_blk2_reaches
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (src dst scratch : BitVec 64) (dq : Dfrac)
    (xs ds0 L R : List (BitVec 32))
    (hds0 : ds0.length = 8) (hL : L.length = 4) (hR : R.length = 4)
    (hLs : SortedByKey BitVec.toNat L) (hRs : SortedByKey BitVec.toNat R)
    (fL3 fR3 bL3 bR3 : Nat)
    (hfL3 : fL3 < 4) (hfR3 : fR3 < 4)
    (hbL3 : 1 ≤ bL3) (hbL3_le : bL3 ≤ 4) (hbR3 : 1 ≤ bR3) (hbR3_le : bR3 ≤ 4)
    (d0 d1 d2 d5 d6 d7 : BitVec 32)
    (hF3 : fwdMerge BitVec.toNat L R 3 = (fL3, fR3, [d0, d1, d2]))
    (hB3 : bwdMerge BitVec.toNat L R 3 = (bL3, bR3, [d5, d6, d7])) :
    BufReaches (promoteFn sort8StableU32_l2 Mem2RegPlan.empty) symAddr ab 0#64
      (fun out m' =>
        (∃ nrs, out = .ret [] nrs) ∧
        m' = [.init src dq (u32ListBytes xs),
              .init dst .full (u32ListBytes (stableMerge BitVec.toNat L R)),
              .init scratch .full (u32ListBytes (L ++ R))])
      2
      [.int .w64 (BitVec.zeroExtend 64 (L[bL3 - 1]'(by omega))),
       .int .w64 dst,
       .int .w64 (scratch + BitVec.ofNat 64 (4 * (4 + fR3))),
       .int .w64 (scratch + BitVec.ofNat 64 (4 * (4 + (bR3 - 1)))),
       .int .w64 (scratch + BitVec.ofNat 64 (4 * fL3)),
       .int .w64 (scratch + BitVec.ofNat 64 (4 * (bL3 - 1))),
       .int .w64 (BitVec.zeroExtend 64 d5),
       .int .w64 (BitVec.zeroExtend 64 (R[fR3]'(by omega))),
       .int .w64 (BitVec.zeroExtend 64 (L[fL3]'(by omega))),
       .int .w64 (BitVec.zeroExtend 64 d2),
       .int .w64 (BitVec.zeroExtend 64 (R[bR3 - 1]'(by omega))),
       .bool ((L[fL3]'(by omega)).ule (R[fR3]'(by omega)))]
      []
      [.init src dq (u32ListBytes xs),
       .init dst .full (u32ListBytes ((((ds0.set 0 d0).set 1 d1).set 6 d6).set 7 d7)),
       .init scratch .full (u32ListBytes (L ++ R))] := by
  let f3c := (R[fR3]'(by omega)).ult (L[fL3]'(by omega))
  let fR4 : Nat := fR3 + if f3c then 1 else 0
  let fL4 : Nat := fL3 + if !f3c then 1 else 0
  let b3c := (R[bR3 - 1]'(by omega)).ult (L[bL3 - 1]'(by omega))
  let bR4 : Nat := bR3 - if !b3c then 1 else 0
  let bL4 : Nat := bL3 - if b3c then 1 else 0
  let d3 := if f3c then R[fR3]'(by omega) else L[fL3]'(by omega)
  let d4 := if (L[bL3 - 1]'(by omega)).ult (R[bR3 - 1]'(by omega))
            then R[bR3 - 1]'(by omega) else L[bL3 - 1]'(by omega)
  have hF4 : fwdMerge BitVec.toNat L R 4 = (fL4, fR4, [d0, d1, d2, d3]) := by
    have ⟨_, _, h⟩ := fwdMerge_step_bv32 L R hL hR 3 (by omega)
    simpa only [hF3, fL4, fR4, f3c, d3, List.cons_append, List.nil_append] using h
  have hB4 : bwdMerge BitVec.toNat L R 4 = (bL4, bR4, [d4, d5, d6, d7]) := by
    have ⟨_, _, _, _, h⟩ := bwdMerge_step_bv32 L R hL hR hLs hRs 3 (by omega)
    simpa only [hB3, bL4, bR4, b3c, d4] using h
  have hBi := bidirectional_merge_even (key := BitVec.toNat) hLs hRs (by omega)
  dsimp only at hBi
  rw [hL, hF4, hB4] at hBi
  rcases hBi with ⟨hL_eq, hR_eq, hMerge_eq⟩
  dsimp only at hL_eq hR_eq hMerge_eq
  buf_enter
  buf_pure 60
  have hNotUle : (!((L[fL3]'(by omega)).ule (R[fR3]'(by omega)))) = f3c := by
    rw [bv32_ule_eq_not_ult, Bool.not_not]
  rw [bv32_add_cset_not_ule scratch fL3 (L[fL3]'(by omega)) (R[fR3]'(by omega)),
      hNotUle]
  buf_store 1
  · exact bufCell_write_u32List_pair_addr dst _ _ d2 d3 (i := 2) rfl (by simp; omega) (by simp; omega)
  buf_pure 15
  buf_store 1
  · exact bufCell_write_u32List_pair_addr dst _ _ d4 d5 (i := 4) rfl (by simp; omega) (by simp; omega)
  rw [list_set8_dst_eq_u32 ds0 hds0 d0 d1 d2 d3 d4 d5 d6 d7]
  rw [bv32_csetm_ult_plus4 scratch bL3 (L[bL3 - 1]'(by omega)) (R[bR3 - 1]'(by omega)) hbL3]
  have hEqL : scratch + BitVec.ofNat 64 (4 * (fL3 + if (!f3c) = true then 1 else 0)) =
      scratch + BitVec.ofNat 64 (4 * (bL3 - if b3c = true then 1 else 0)) := by
    exact congrArg (fun k => scratch + BitVec.ofNat 64 (4 * k)) hL_eq
  rw [hEqL, bne_self_eq_false]
  buf_branch
  · exfalso; rename_i hF; exact Bool.false_ne_true hF
  · buf_enter
    buf_pure 20
    rw [bv32_add_cset_ule scratch (4 + fR3) (L[fL3]'(by omega)) (R[fR3]'(by omega)),
        show 4 + fR3 + (if f3c = true then 1 else 0) = 4 + fR4 by dsimp only [fR4]; omega,
        show 4 + (bR3 - 1) = (4 + bR3) - 1 by omega,
        bv32_csetm_ule_plus4 scratch (4 + bR3) (L[bL3 - 1]'(by omega)) (R[bR3 - 1]'(by omega)) (by omega),
        show 4 + bR3 - (if (!b3c) = true then 1 else 0) = 4 + bR4 by dsimp only [bR4]; split <;> omega]
    have hEqR : scratch + BitVec.ofNat 64 (4 * (4 + fR4)) =
        scratch + BitVec.ofNat 64 (4 * (4 + bR4)) := by
      exact congrArg (fun k => scratch + BitVec.ofNat 64 (4 * (4 + k))) hR_eq
    rw [hEqR, bne_self_eq_false]
    buf_branch
    · exfalso; rename_i hF; exact Bool.false_ne_true hF
    · buf_enter
      buf_ret
      refine ⟨⟨_, rfl⟩, ?_⟩
      simp only [List.cons_append, List.nil_append]
      rw [show [d0, d1, d2, d3, d4, d5, d6, d7] = [d0, d1, d2, d3] ++ [d4, d5, d6, d7] from rfl,
          hMerge_eq]

/-- Block 1: finishes `sort4` on `src[4..8]` into `scratch[4..8]`, runs merge steps 0..2,
    and delegates Block 2..4 to `sort8StableU32_blk2_reaches`. -/
private theorem sort8StableU32_blk1_reaches
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (src dst scratch : BitVec 64) (dq : Dfrac)
    (xs ds0 sc0 : List (BitVec 32))
    (hxs : xs.length = 8) (hds0 : ds0.length = 8) (hsc0 : sc0.length = 8)
    (s0 s1 s2 s3 r0 : BitVec 32) (j_m1 j_m2 j_s3 : Nat)
    (hj_m1 : j_m1 < 4) (hj_m2 : j_m2 < 4) (hj_s3 : j_s3 < 4)
    (hLs : SortedByKey BitVec.toNat [s0, s1, s2, s3])
    (hRs : let n1 := xs[4 + j_m1]'(by omega)
           let n2 := xs[4 + j_m2]'(by omega)
           let c_mid := n2.ult n1
           SortedByKey BitVec.toNat [r0, if c_mid then n2 else n1, if c_mid then n1 else n2, xs[4 + j_s3]'(by omega)]) :
    let n1 := xs[4 + j_m1]'(by omega)
    let n2 := xs[4 + j_m2]'(by omega)
    let c_mid := n2.ult n1
    let L : List (BitVec 32) := [s0, s1, s2, s3]
    let R : List (BitVec 32) := [r0, if c_mid then n2 else n1, if c_mid then n1 else n2, xs[4 + j_s3]'(by omega)]
    BufReaches (promoteFn sort8StableU32_l2 Mem2RegPlan.empty) symAddr ab 0#64
      (fun out m' =>
        (∃ nrs, out = .ret [] nrs) ∧
        m' = [.init src dq (u32ListBytes xs),
              .init dst .full (u32ListBytes (stableMerge BitVec.toNat L R)),
              .init scratch .full (u32ListBytes (L ++ R))])
      1
      [.int .w64 (src + BitVec.ofNat 64 (4 * 4)),
       .int .w64 dst,
       .int .w64 scratch,
       .int .w64 (BitVec.zeroExtend 64 s0),
       .int .w64 (BitVec.zeroExtend 64 s3),
       .int .w64 (scratch + 12#64),
       .int .w64 (BitVec.ofNat 64 j_m2),
       .int .w64 (src + BitVec.ofNat 64 (4 * (4 + j_m1))),
       .int .w64 (src + BitVec.ofNat 64 (4 * (4 + j_s3))),
       .int .w64 (BitVec.zeroExtend 64 r0),
       .int .w64 scratch]
      []
      [.init src dq (u32ListBytes xs),
       .init dst .full (u32ListBytes ds0),
       .init scratch .full (u32ListBytes ((((sc0.set 0 s0).set 1 s1).set 2 s2).set 3 s3))] := by
  dsimp only at hRs ⊢
  have hBxs : 4 * xs.length ≤ 2 ^ 64 := by omega
  have hBsc : 4 * ((((sc0.set 0 s0).set 1 s1).set 2 s2).set 3 s3).length ≤ 2 ^ 64 := by simp; omega
  let n1 := xs[4 + j_m1]'(by omega)
  let n2 := xs[4 + j_m2]'(by omega)
  let c_mid := n2.ult n1
  let j_s1 : Nat := if c_mid then j_m2 else j_m1
  let j_s2 : Nat := if c_mid then j_m1 else j_m2
  have hj_s1 : j_s1 < 4 := ite_lt4_u32 hj_m2 hj_m1
  have hj_s2 : j_s2 < 4 := ite_lt4_u32 hj_m1 hj_m2
  have h_r1 : xs[4 + j_s1]'(by omega) = if c_mid then n2 else n1 := by
    dsimp only [j_s1, n1, n2]; split <;> rfl
  have h_r2 : xs[4 + j_s2]'(by omega) = if c_mid then n1 else n2 := by
    dsimp only [j_s2, n1, n2]; split <;> rfl
  let r1 := xs[4 + j_s1]'(by omega)
  let r2 := xs[4 + j_s2]'(by omega)
  let r3 := xs[4 + j_s3]'(by omega)
  have hRs' : SortedByKey BitVec.toNat [r0, r1, r2, r3] := by
    simpa only [r1, r2, r3, h_r1, h_r2] using hRs
  rw [← h_r1, ← h_r2]
  buf_enter
  buf_pure 4
  rw [bv64_ofNat_shl2 (by omega : 4 * j_m2 < 2 ^ 64),
      bv64_add_stride4_add src 4 j_m2]
  buf_load 0
  · exact bufCell_read_u32List_addr src _ dq xs (i := 4 + j_m1) rfl (by omega) hBxs
  buf_load 0
  · exact bufCell_read_u32List_addr src _ dq xs (i := 4 + j_m2) rfl (by omega) hBxs
  buf_pure 15
  rw [bv64_ite_addr4 c_mid src (4 + j_m2) (4 + j_m1),
      bv64_ite_addr4 c_mid src (4 + j_m1) (4 + j_m2)]
  have hjs1_eq : (if c_mid = true then 4 + j_m2 else 4 + j_m1) = 4 + j_s1 := by
    dsimp only [j_s1]; split <;> rfl
  have hjs2_eq : (if c_mid = true then 4 + j_m1 else 4 + j_m2) = 4 + j_s2 := by
    dsimp only [j_s2]; split <;> rfl
  rw [hjs1_eq, hjs2_eq]
  buf_store 2
  · exact bufCell_write_u32List_addr scratch _ _ r0 (i := 4) rfl (by simp; omega) hBsc
  buf_load 0
  · exact bufCell_read_u32List_addr src _ dq xs (i := 4 + j_s1) rfl (by omega) hBxs
  buf_pure 25
  let f0c := r0.ult s0
  let fR1 : Nat := if f0c then 1 else 0
  let fL1 : Nat := if !f0c then 1 else 0
  have hfR1_lt : fR1 < 2 := by dsimp only [fR1]; split <;> omega
  have hfL1_lt : fL1 < 2 := by dsimp only [fL1]; split <;> omega
  rw [bv32_zext_ule_01 s0 r0,
      bv64_ofNat_shl2 (by omega : 4 * fR1 < 2 ^ 64),
      show scratch + 16#64 = scratch + BitVec.ofNat 64 (4 * 4) from rfl,
      bv64_add_stride4_add scratch 4 fR1]
  buf_store 2
  · exact bufCell_write_u32List_addr scratch _ _ r1 (i := 5) rfl (by simp; omega) (by simp; omega)
  buf_load 0
  · exact bufCell_read_u32List_addr src _ dq xs (i := 4 + j_s2) rfl (by omega) hBxs
  buf_load 2
  · exact bufCell_read_u32List_addr scratch _ .full _ (i := 4 + fR1) rfl (by simp; omega) (by simp; omega)
  rw [list_set6_get45_u32 sc0 hsc0 s0 s1 s2 s3 r0 r1 fR1 hfR1_lt]
  buf_pure 12
  buf_store 2
  · exact bufCell_write_u32List_addr scratch _ _ r2 (i := 6) rfl (by simp; omega) (by simp; omega)
  buf_load 0
  · exact bufCell_read_u32List_addr src _ dq xs (i := 4 + j_s3) rfl (by omega) hBxs
  buf_pure 25
  rw [bv32_zext_ult_01 s0 r0,
      bv64_ofNat_shl2 (by omega : 4 * fL1 < 2 ^ 64)]
  buf_store 2
  · exact bufCell_write_u32List_addr scratch _ _ r3 (i := 7) rfl (by simp; omega) (by simp; omega)
  rw [list_set8_eq_u32 sc0 hsc0 s0 s1 s2 s3 r0 r1 r2 r3]
  let L : List (BitVec 32) := [s0, s1, s2, s3]
  let R : List (BitVec 32) := [r0, r1, r2, r3]
  have hBsc8 : 4 * (L ++ R).length ≤ 2 ^ 64 := by simp [L, R]
  have hBds0 : 4 * ds0.length ≤ 2 ^ 64 := by omega
  have hScEq : [s0, s1, s2, s3, r0, r1, r2, r3] = L ++ R := rfl
  rw [hScEq]
  buf_load 2
  · exact bufCell_read_u32List_addr scratch _ .full (L ++ R) (i := fL1) rfl (by simp [L, R]; omega) hBsc8
  rw [list_append4_left_u32 L R rfl (by omega)]
  buf_pure 12
  let b0c := r3.ult s3
  let bR1 : Nat := 4 - if !b0c then 1 else 0
  let bL1 : Nat := 4 - if b0c then 1 else 0
  have hbR1_ge : 3 ≤ bR1 := by dsimp only [bR1]; split <;> omega
  have hbR1_le : bR1 ≤ 4 := by dsimp only [bR1]; split <;> omega
  have hbL1_ge : 3 ≤ bL1 := by dsimp only [bL1]; split <;> omega
  have hbL1_le : bL1 ≤ 4 := by dsimp only [bL1]; split <;> omega
  rw [show scratch + 28#64 = scratch + BitVec.ofNat 64 (4 * 7) from rfl,
      show scratch + 12#64 = scratch + BitVec.ofNat 64 (4 * 3) from rfl,
      bv32_csetm_ule scratch 7 s3 r3 (by omega),
      bv32_csetm_ult scratch 3 s3 r3 (by omega)]
  have hbR1_idx : 7 - (if (!b0c) = true then 1 else 0) = 4 + (bR1 - 1) := by
    dsimp only [bR1]; split <;> omega
  have hbL1_idx : 3 - (if b0c = true then 1 else 0) = bL1 - 1 := by
    dsimp only [bL1]; split <;> omega
  rw [hbR1_idx, hbL1_idx]
  buf_load 2
  · exact bufCell_read_u32List_addr scratch _ .full (L ++ R) (i := 4 + (bR1 - 1)) rfl (by simp [L, R]; omega) hBsc8
  rw [list_append4_right_u32 L R rfl (by simp [R]; omega)]
  buf_load 2
  · exact bufCell_read_u32List_addr scratch _ .full (L ++ R) (i := bL1 - 1) rfl (by simp [L, R]; omega) hBsc8
  rw [list_append4_left_u32 L R rfl (by omega)]
  have hRfR1 : (if fR1 = 0 then r0 else r1) = R[fR1]'(by simp [R]; omega) := by
    dsimp only [fR1, R]; split <;> rfl
  rw [hRfR1]
  buf_pure 35
  let f1c := (R[fR1]'(by simp [R]; omega)).ult (L[fL1]'(by simp [L]; omega))
  let fR2 : Nat := fR1 + if f1c then 1 else 0
  let fL2 : Nat := fL1 + if !f1c then 1 else 0
  have hfR2_lt : fR2 < 3 := by dsimp only [fR2]; split <;> omega
  have hfL2_lt : fL2 < 3 := by dsimp only [fL2]; split <;> omega
  rw [bv32_add_cset_ule scratch (4 + fR1) (L[fL1]'(by simp [L]; omega)) (R[fR1]'(by simp [R]; omega)),
      bv32_add_cset_ult scratch fL1 (L[fL1]'(by simp [L]; omega)) (R[fR1]'(by simp [R]; omega)),
      show 4 + fR1 + (if f1c = true then 1 else 0) = 4 + fR2 by dsimp only [fR2]; omega]
  buf_store 1
  · exact bufCell_write_u32List_pair_addr dst dst ds0 _ _ (i := 0) (by simp) (by omega) hBds0
  buf_load 2
  · exact bufCell_read_u32List_addr scratch _ .full (L ++ R) (i := 4 + fR2) rfl (by simp [L, R]; omega) hBsc8
  rw [list_append4_right_u32 L R rfl (by simp [R]; omega)]
  buf_pure 10
  let b1c := (R[bR1 - 1]'(by simp [R]; omega)).ult (L[bL1 - 1]'(by simp [L]; omega))
  let bR2 : Nat := bR1 - if !b1c then 1 else 0
  let bL2 : Nat := bL1 - if b1c then 1 else 0
  have hbR2_ge : 2 ≤ bR2 := by dsimp only [bR2, bR1]; split <;> split <;> omega
  have hbR2_le : bR2 ≤ 4 := by dsimp only [bR2, bR1]; split <;> split <;> omega
  have hbL2_ge : 2 ≤ bL2 := by dsimp only [bL2, bL1]; split <;> split <;> omega
  have hbL2_le : bL2 ≤ 4 := by dsimp only [bL2, bL1]; split <;> split <;> omega
  rw [bv32_csetm_ule scratch (4 + (bR1 - 1)) (L[bL1 - 1]'(by simp [L]; omega)) (R[bR1 - 1]'(by simp [R]; omega)) (by omega),
      bv32_csetm_ult scratch (bL1 - 1) (L[bL1 - 1]'(by simp [L]; omega)) (R[bR1 - 1]'(by simp [R]; omega)) (by omega)]
  have hbR2_idx : 4 + (bR1 - 1) - (if (!b1c) = true then 1 else 0) = 4 + (bR2 - 1) := by
    dsimp only [bR2]; split <;> omega
  have hbL2_idx : bL1 - 1 - (if b1c = true then 1 else 0) = bL2 - 1 := by
    dsimp only [bL2]; split <;> omega
  rw [hbR2_idx, hbL2_idx]
  buf_load 2
  · exact bufCell_read_u32List_addr scratch _ .full (L ++ R) (i := fL2) rfl (by simp [L, R]; omega) hBsc8
  rw [list_append4_left_u32 L R rfl (by omega)]
  buf_pure 4
  buf_load 2
  · exact bufCell_read_u32List_addr scratch _ .full (L ++ R) (i := 4 + (bR2 - 1)) rfl (by simp [L, R]; omega) hBsc8
  rw [list_append4_right_u32 L R rfl (by simp [R]; omega)]
  buf_load 2
  · exact bufCell_read_u32List_addr scratch _ .full (L ++ R) (i := bL2 - 1) rfl (by simp [L, R]; omega) hBsc8
  rw [list_append4_left_u32 L R rfl (by omega)]
  buf_pure 45
  let f2c := (R[fR2]'(by simp [R]; omega)).ult (L[fL2]'(by simp [L]; omega))
  let fR3 : Nat := fR2 + if f2c then 1 else 0
  let fL3 : Nat := fL2 + if !f2c then 1 else 0
  have hfR3_lt : fR3 < 4 := by dsimp only [fR3]; split <;> omega
  have hfL3_lt : fL3 < 4 := by dsimp only [fL3]; split <;> omega
  rw [bv32_add_cset_ule scratch (4 + fR2) (L[fL2]'(by simp [L]; omega)) (R[fR2]'(by simp [R]; omega)),
      bv32_add_cset_ult scratch fL2 (L[fL2]'(by simp [L]; omega)) (R[fR2]'(by simp [R]; omega)),
      show 4 + fR2 + (if f2c = true then 1 else 0) = 4 + fR3 by dsimp only [fR3]; omega]
  buf_store 1
  · exact bufCell_write_u32List_pair_addr dst _ _ _ _ (i := 6) rfl (by simp; omega) (by simp; omega)
  let b2c := (R[bR2 - 1]'(by simp [R]; omega)).ult (L[bL2 - 1]'(by simp [L]; omega))
  let bR3 : Nat := bR2 - if !b2c then 1 else 0
  let bL3 : Nat := bL2 - if b2c then 1 else 0
  have hbR3_ge : 1 ≤ bR3 := by dsimp only [bR3]; split <;> omega
  have hbR3_le : bR3 ≤ 4 := by dsimp only [bR3]; split <;> omega
  have hbL3_ge : 1 ≤ bL3 := by dsimp only [bL3]; split <;> omega
  have hbL3_le : bL3 ≤ 4 := by dsimp only [bL3]; split <;> omega
  rw [bv32_csetm_ule scratch (4 + (bR2 - 1)) (L[bL2 - 1]'(by simp [L]; omega)) (R[bR2 - 1]'(by simp [R]; omega)) (by omega),
      bv32_csetm_ult scratch (bL2 - 1) (L[bL2 - 1]'(by simp [L]; omega)) (R[bR2 - 1]'(by simp [R]; omega)) (by omega)]
  have hbR3_idx : 4 + (bR2 - 1) - (if (!b2c) = true then 1 else 0) = 4 + (bR3 - 1) := by
    dsimp only [bR3]; split <;> omega
  have hbL3_idx : bL2 - 1 - (if b2c = true then 1 else 0) = bL3 - 1 := by
    dsimp only [bL3]; split <;> omega
  rw [hbR3_idx, hbL3_idx]
  buf_load 2
  · exact bufCell_read_u32List_addr scratch _ .full (L ++ R) (i := 4 + fR3) rfl (by simp [L, R]; omega) hBsc8
  rw [list_append4_right_u32 L R rfl (by simp [R]; omega)]
  buf_pure 1
  buf_load 2
  · exact bufCell_read_u32List_addr scratch _ .full (L ++ R) (i := fL3) rfl (by simp [L, R]; omega) hBsc8
  rw [list_append4_left_u32 L R rfl (by omega)]
  buf_pure 4
  buf_load 2
  · exact bufCell_read_u32List_addr scratch _ .full (L ++ R) (i := 4 + (bR3 - 1)) rfl (by simp [L, R]; omega) hBsc8
  rw [list_append4_right_u32 L R rfl (by simp [R]; omega)]
  buf_pure 1
  buf_load 2
  · exact bufCell_read_u32List_addr scratch _ .full (L ++ R) (i := bL3 - 1) rfl (by simp [L, R]; omega) hBsc8
  rw [list_append4_left_u32 L R rfl (by omega)]
  buf_pure 2
  buf_br
  let d0 := if f0c then r0 else s0
  let d1 := if f1c then R[fR1]'(by simp [R]; omega) else L[fL1]'(by simp [L]; omega)
  let d2 := if f2c then R[fR2]'(by simp [R]; omega) else L[fL2]'(by simp [L]; omega)
  let d7 := if s3.ult r3 then r3 else s3
  let d6 := if (L[bL1 - 1]'(by simp [L]; omega)).ult (R[bR1 - 1]'(by simp [R]; omega))
            then R[bR1 - 1]'(by simp [R]; omega) else L[bL1 - 1]'(by simp [L]; omega)
  let d5 := if (L[bL2 - 1]'(by simp [L]; omega)).ult (R[bR2 - 1]'(by simp [R]; omega))
            then R[bR2 - 1]'(by simp [R]; omega) else L[bL2 - 1]'(by simp [L]; omega)
  have hF0 : fwdMerge BitVec.toNat L R 0 = (0, 0, []) := rfl
  have hF1 : fwdMerge BitVec.toNat L R 1 = (fL1, fR1, [d0]) := by
    have ⟨_, _, h⟩ := fwdMerge_step_bv32 L R rfl rfl 0 (by omega)
    simpa only [hF0, fL1, fR1, f0c, d0, L, R, Nat.zero_add, List.getElem_cons_zero, List.nil_append] using h
  have hF2 : fwdMerge BitVec.toNat L R 2 = (fL2, fR2, [d0, d1]) := by
    have ⟨_, _, h⟩ := fwdMerge_step_bv32 L R rfl rfl 1 (by omega)
    simpa only [hF1, fL2, fR2, f1c, d1, List.cons_append, List.nil_append] using h
  have hF3 : fwdMerge BitVec.toNat L R 3 = (fL3, fR3, [d0, d1, d2]) := by
    have ⟨_, _, h⟩ := fwdMerge_step_bv32 L R rfl rfl 2 (by omega)
    simpa only [hF2, fL3, fR3, f2c, d2, List.cons_append, List.nil_append] using h
  have hB0 : bwdMerge BitVec.toNat L R 0 = (4, 4, []) := rfl
  have hB1 : bwdMerge BitVec.toNat L R 1 = (bL1, bR1, [d7]) := by
    have ⟨_, _, _, _, h⟩ := bwdMerge_step_bv32 L R rfl rfl hLs hRs' 0 (by omega)
    simpa only [hB0, bL1, bR1, b0c, d7, L, R, List.getElem_cons_succ, List.getElem_cons_zero] using h
  have hB2 : bwdMerge BitVec.toNat L R 2 = (bL2, bR2, [d6, d7]) := by
    have ⟨_, _, _, _, h⟩ := bwdMerge_step_bv32 L R rfl rfl hLs hRs' 1 (by omega)
    simpa only [hB1, bL2, bR2, b1c, d6] using h
  have hB3 : bwdMerge BitVec.toNat L R 3 = (bL3, bR3, [d5, d6, d7]) := by
    have ⟨_, _, _, _, h⟩ := bwdMerge_step_bv32 L R rfl rfl hLs hRs' 2 (by omega)
    simpa only [hB2, bL3, bR3, b2c, d5] using h
  simp only [List.cons_append, List.nil_append]
  exact sort8StableU32_blk2_reaches symAddr ab src dst scratch dq xs ds0 L R hds0 rfl rfl hLs hRs'
    fL3 fR3 bL3 bR3 hfL3_lt hfR3_lt hbL3_ge hbL3_le hbR3_ge hbR3_le d0 d1 d2 d5 d6 d7 hF3 hB3

private theorem sort8StableU32_bufReaches
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (src dst scratch : BitVec 64) (dq : Dfrac)
    (xs ds0 sc0 : List (BitVec 32))
    (hxs : xs.length = 8) (hds0 : ds0.length = 8) (hsc0 : sc0.length = 8) :
    ∃ (ys scFinal : List (BitVec 32)),
      StableSortedByKey BitVec.toNat xs ys ∧
      scFinal.length = 8 ∧
      BufReaches (promoteFn sort8StableU32_l2 Mem2RegPlan.empty) symAddr ab 0#64
        (fun out m' =>
          (∃ nrs, out = .ret [] nrs) ∧
          m' = [.init src dq (u32ListBytes xs),
                .init dst .full (u32ListBytes ys),
                .init scratch .full (u32ListBytes scFinal)])
        sort8StableU32_l2.entry
        [.int .w64 src, .int .w64 dst, .int .w64 scratch]
        (initRegs Mem2RegPlan.empty)
        [.init src dq (u32ListBytes xs),
         .init dst .full (u32ListBytes ds0),
         .init scratch .full (u32ListBytes sc0)] := by
  rcases sort8StableU32_blk0_reaches symAddr ab src dst scratch dq xs ds0 sc0 hxs hsc0 with
    ⟨s0, s1, s2, s3, r0, j_m1, j_m2, j_s3, hj_m1, hj_m2, hj_s3, hL_net, hR_net, hBlk0⟩
  dsimp only at hR_net
  let L : List (BitVec 32) := [s0, s1, s2, s3]
  let n1 := xs[4 + j_m1]'(by omega)
  let n2 := xs[4 + j_m2]'(by omega)
  let c_mid := n2.ult n1
  let R : List (BitVec 32) := [r0, if c_mid then n2 else n1, if c_mid then n1 else n2, xs[4 + j_s3]'(by omega)]
  have hL_stab : StableSortedByKey BitVec.toNat
      [xs[0]'(by omega), xs[1]'(by omega), xs[2]'(by omega), xs[3]'(by omega)] L := by
    rw [show L = sort4NetIdx BitVec.toNat (xs[0]'(by omega)) (xs[1]'(by omega))
          (xs[2]'(by omega)) (xs[3]'(by omega)) from hL_net]
    exact StableSortedByKey.of_sort4NetIdx _ _ _ _
  have hR_stab : StableSortedByKey BitVec.toNat
      [xs[4]'(by omega), xs[5]'(by omega), xs[6]'(by omega), xs[7]'(by omega)] R := by
    rw [show R = sort4NetIdx BitVec.toNat (xs[4]'(by omega)) (xs[5]'(by omega))
          (xs[6]'(by omega)) (xs[7]'(by omega)) from hR_net]
    exact StableSortedByKey.of_sort4NetIdx _ _ _ _
  have hSort : StableSortedByKey BitVec.toNat xs (stableMerge BitVec.toNat L R) := by
    rw [list8_split_u32 xs hxs]
    exact StableSortedByKey.of_stableMerge hL_stab hR_stab
  have hBlk1 := sort8StableU32_blk1_reaches symAddr ab src dst scratch dq xs ds0 sc0 hxs hds0 hsc0
    s0 s1 s2 s3 r0 j_m1 j_m2 j_s3 hj_m1 hj_m2 hj_s3 hL_stab.2.1 hR_stab.2.1
  refine ⟨stableMerge BitVec.toNat L R, L ++ R, hSort, by simp [L, R], ?_⟩
  refine bufReaches_bind_u32 hBlk0 (fun _ _ _ h => nomatch h.1) ?_
  intro nb nvs nrs m₁ ⟨hJ, hm⟩
  cases hJ; subst hm
  exact hBlk1

/-! ## 3. Public Machine-Level Contracts (`FnSpecAt` & `AbiCallOk`) -/

/-- Machine-level V2 `FnSpecAt` contract for canonical `sort8StableU32CanonAtom`. -/
public theorem ruststd_sort8_stable_u32_canon_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (dq : Dfrac) (xs : List (BitVec 32))
    (hCode : ctx ⊢ CodeAtomLoaded sort8StableU32CanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded sort8StableU32CanonAtom pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr sort8StableU32CanonAtom.id)
      (sort8StableU32Spec dq xs) := by
  let ext := Arm64EnvCtx.empty (fun _ => pl.atomAddr sort8StableU32CanonAtom.id) sort8StableU32_ccTable
  have hLookup : ext.callConvs.lookup 0 = some (aapcs64CallConv 3 0 0 0 false) := by
    change sort8StableU32_ccTable.lookup 0 = some (aapcs64CallConv 3 0 0 0 false)
    decide
  have hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd → envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig)
          (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c → callConvToCallSig? c 0 .sysv = some sig' →
        envCtx.calls s cId sp → ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit (ext.symAddr 0) ctx envCtx
        (aapcs64CallConv 3 0 0 0 false) 0 .sysv sort8StableU32_l2 := by
    intro envCtx _ _ _ _
    have h := sort8StableU32_lowerSound onExit pl ctx envCtx hCode hVen
    rwa [sort8StableU32_cc_eq, sort8StableU32_stack_eq] at h
  refine fnSpecAt_of_callSpec_singleMidFn_noTpidr (ext := ext) (stackOf := fun _ => 0)
    (sym := 0) (ccId := 0) (nArgs := 3) (nRets := 0) (sn := sort8StableStackNeed)
    (fun _ _ _ _ _ h => False.elim h) hLookup rfl (Nat.le_refl 0) hLower ?_
  intro args
  dsimp only [V4CallSpec.ofCallSpecExact, Bridges.mkV4GprSpec, sort8StableU32Spec, CallSpec.fn3_void]
  refine Bridges.matchGprList_elim3
    (Q := fun a => wpProgCall arm64V4Arch .erased
      (MidProg.add MidProg.empty 0 { fn := sort8StableU32_l2, cc := 0 }) ext
      { tlsBase := 0#64 } (fun o _ => onExit o) 0 0 a
      (fun rets => Bridges.matchGprList 3 a fun xs_1 => Bridges.matchGprList 0 rets fun _ =>
        ∃ₛ ys : List (BitVec 32),
          ⌜StableSortedByKey BitVec.toNat xs ys⌝ ∗
          ptsTo (CallSpec.a64 (xs_1.map AbiVal.gpr) 0) dq (u32ListBytes xs) ∗
          ptsTo (CallSpec.a64 (xs_1.map AbiVal.gpr) 1) .full (u32ListBytes ys) ∗
          ptsToUninit (CallSpec.a64 (xs_1.map AbiVal.gpr) 2) 32))
    fun src dst scratch => ?_
  dsimp only [List.map, CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
  refine pure_sepConj_elim_left fun hxs => ?_
  ipm enter as [hSrc, hDst, hSc]
  ipm update exists bsDst, [pure hbsDst, hDst] from hyp hDst
  ipm update exists bsSc, [pure hbsSc, hSc] from hyp hSc
  ipm exit
  rcases exists_u32ListBytes_of_length 8 bsDst hbsDst with ⟨ds0, hds0, hEqDst⟩
  rcases exists_u32ListBytes_of_length 8 bsSc hbsSc with ⟨sc0, hsc0, hEqSc⟩
  rw [← hEqDst, ← hEqSc]
  have hFnLookup : (MidProg.add MidProg.empty 0 { fn := sort8StableU32_l2, cc := 0 }).fns 0 =
      some { fn := sort8StableU32_l2, cc := 0 } := rfl
  refine wpProgCall_of_bufReaches (A := arm64V4Arch) (cfg := { tlsBase := 0#64 })
    (rets := []) (raw := BufRawSem.empty) Mem2RegPlan.empty
    hFnLookup rfl (checkMem2Reg_empty sort8StableU32_l2) ?_
  intro ab _
  rcases sort8StableU32_bufReaches ext.symAddr ab src dst scratch dq xs ds0 sc0
    hxs hds0 hsc0 with ⟨ys, scFinal, hSort, hScLen, hReach⟩
  refine ⟨[.init src dq (u32ListBytes xs),
           .init dst .full (u32ListBytes ds0),
           .init scratch .full (u32ListBytes sc0)],
          [.init src dq (u32ListBytes xs),
           .init dst .full (u32ListBytes ys),
           .init scratch .full (u32ListBytes scFinal)],
          emp, ?_, hReach, ?_⟩
  · have hKept : planKeptRes arm64V4Arch.logic sort8StableU32_l2.allocas Mem2RegPlan.empty ab = emp := rfl
    rw [hKept]
    simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]
    change (□ emp ∗ (ptsTo src dq (u32ListBytes xs) ∗ ptsTo dst .full (u32ListBytes ds0)) ∗
      ptsTo scratch .full (u32ListBytes sc0)) ∗ emp ⊢
      (ptsTo src dq (u32ListBytes xs) ∗ ptsTo dst .full (u32ListBytes ds0) ∗
        ptsTo scratch .full (u32ListBytes sc0) ∗ emp) ∗ emp
    refine Entails.trans (sepConj_mono (sepConj_mono (pers_elim emp) (Entails.refl _)) (Entails.refl _)) ?_
    sep_perm
  · have hKept : planKeptRes arm64V4Arch.logic sort8StableU32_l2.allocas Mem2RegPlan.empty ab = emp := rfl
    rw [hKept]
    simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, Bridges.matchGprList]
    dsimp only [List.map, CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
    change (ptsTo src dq (u32ListBytes xs) ∗ ptsTo dst .full (u32ListBytes ys) ∗
      ptsTo scratch .full (u32ListBytes scFinal) ∗ emp) ∗ emp ⊢
      |==> (emp ∗ ∃ₛ y : List (BitVec 32), ⌜StableSortedByKey BitVec.toNat xs y⌝ ∗
        ptsTo src dq (u32ListBytes xs) ∗ ptsTo dst .full (u32ListBytes y) ∗
        ptsToUninit scratch 32)
    have hScUninit : ptsTo scratch .full (u32ListBytes scFinal) ⊢ |==> ptsToUninit scratch 32 := by
      simpa [hScLen] using ptsTo_u32List_to_uninit scratch scFinal
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo src dq (u32ListBytes xs) ∗ ptsTo dst .full (u32ListBytes ys)) ∗
        ptsTo scratch .full (u32ListBytes scFinal)) ?_
    refine Entails.trans (sepConj_mono (bupd_intro _) hScUninit) ?_
    refine Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)
    refine Entails.trans (by sep_perm : _ ⊢
      emp ∗ (ptsTo src dq (u32ListBytes xs) ∗ ptsTo dst .full (u32ListBytes ys) ∗
        ptsToUninit scratch 32)) ?_
    refine sepConj_mono (Entails.refl emp) ?_
    exact Entails.trans (pure_sepConj_intro_left hSort (Entails.refl _))
      (sepExists_intro (fun y => ⌜StableSortedByKey BitVec.toNat xs y⌝ ∗
        ptsTo src dq (u32ListBytes xs) ∗ ptsTo dst .full (u32ListBytes y) ∗
        ptsToUninit scratch 32) ys)

/-- Machine-level V2 `FnSpecAt` contract for any ELF `CodeAtom` matching `isSort8StableU32Atom`. -/
public theorem ruststd_sort8_stable_u32_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (t : Sort8StableTargets) (dq : Dfrac) (xs : List (BitVec 32))
    (hMatch : isSort8StableU32Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id) (sort8StableU32Spec dq xs) := by
  let pl' := driftPullPlacementTarget pl canonSort8StableU32AtomId atom.id t.symMap
  have hCode' : ctx ⊢ CodeAtomLoaded sort8StableU32CanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_isSort8StableU32Atom hMatch)
  have hVen' : ctx ⊢ AtomVeneersLoaded sort8StableU32CanonAtom pl' :=
    Entails.trans hVen (atomVeneersLoaded_of_isSort8StableU32Atom hMatch)
  have hRes := ruststd_sort8_stable_u32_canon_fnSpecAt (onExit := onExit) (pl := pl')
    dq xs hCode' hVen'
  have hAddr : pl'.atomAddr sort8StableU32CanonAtom.id = pl.atomAddr atom.id := by
    exact driftPullPlacementTarget_atomAddr_self pl canonSort8StableU32AtomId atom.id t.symMap
  rwa [hAddr] at hRes

/-- V1 `AbiCallOk` wrapper for any ELF `CodeAtom` matching `isSort8StableU32Atom`. -/
public theorem ruststd_sort8_stable_u32_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (t : Sort8StableTargets) (dq : Dfrac) (xs : List (BitVec 32))
    (hMatch : isSort8StableU32Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (sort8StableU32Spec dq xs).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt_exact rfl
    (ruststd_sort8_stable_u32_fnSpecAt atom t dq xs hMatch hCode hVen)

end VerifiedLibraries.RustStd.Sort
